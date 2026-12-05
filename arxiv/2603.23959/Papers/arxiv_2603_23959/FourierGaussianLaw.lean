module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natesh S. Pillai, "Microergodicity implies
   orthogonality of Matérn fields on bounded domains in $\mathbb{R}^4$", arXiv:2603.23959,
   https://arxiv.org/abs/2603.23959v1. Original paper copyright (c) 2026 Natesh S. Pillai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23959.LocalizedFourier
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Disjointed
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Complex Gaussianity of Localized Fourier Coefficients

Formalization of the joint complex Gaussian law (`HasGaussianLaw`) of localized Fourier
coefficients under `maternPathLaw` and the specialization of `cov_formulas_matern` to
`maternPathLaw` (Section 5 of Natesh S. Pillai, *"Microergodicity implies orthogonality of Matérn
fields on bounded domains in $\mathbb{R}^4$"*, `arXiv:2603.23959`).

## Main declarations

* `Papers.arxiv_2603_23959.hasGaussianLaw_integral_continuous`: for a bounded domain `D ⊆ ℝ⁴`,
  positive Matérn parameters `(σ, α, ν)`, and continuous weight `ψ : closure D → ℝ`, the path
  integral `f ↦ ∫ t : closure D, ψ t * f t` has a Gaussian law under `maternPathLaw`, has zero
  expectation, and belongs to `L²(maternPathLaw)`.
* `Papers.arxiv_2603_23959.hasGaussianLaw_localizedFourierCoeff_pair`: joint complex Gaussian
  law of `(localizedFourierCoeff D χ k, localizedFourierCoeff D χ ℓ)` under `maternPathLaw`.
* `Papers.arxiv_2603_23959.hasGaussianLaw_localizedFourierCoeff`: marginal complex Gaussian law
  of `localizedFourierCoeff D χ k` under `maternPathLaw`.
* `Papers.arxiv_2603_23959.cov_formulas_maternPathLaw`: specialization of `cov_formulas_matern`
  to `maternPathLaw`.

## Source correspondence

* `Maternd4.tex`: Section 5 (`\label{eq:Xk-def}`, line 1291, and
  `\label{lem:cov-formulas}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open ComplexConjugate Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Real Topology

namespace Papers.arxiv_2603_23959

local notation "E4" => EuclideanSpace ℝ (Fin 4)

attribute [local instance] Measure.Subtype.measureSpace

/-! ### Auxiliary measurability, integrability, and compact partition lemmas -/

section ContinuousPathIntegral

private lemma isFiniteMeasure_closure {D : Set E4} (hD : Bornology.IsBounded D) :
    IsFiniteMeasure (volume : Measure (closure D)) :=
  ⟨by rw [Measure.Subtype.volume_univ isClosed_closure.measurableSet.nullMeasurableSet]
      exact hD.isCompact_closure.measure_lt_top⟩

private def pathIntegralCLM {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    {ψ : K → ℝ} (hψ : Continuous ψ) : C(K, ℝ) →L[ℝ] ℝ :=
  let ψC : C(K, ℝ) := ⟨ψ, hψ⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t : K, ψ t * f t ∂μ
      map_add' := fun f g ↦ by
        simp only [ContinuousMap.coe_add, Pi.add_apply, mul_add]
        exact integral_add
          ((hψ.mul f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((hψ.mul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun _ ↦ by ring) }
    (‖ψC‖ * μ.real univ) fun f ↦ by
      change ‖∫ t : K, ψ t * f t ∂μ‖ ≤ (‖ψC‖ * μ.real univ) * ‖f‖
      refine (norm_integral_le_integral_norm _).trans <|
        (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const (‖ψC‖ * ‖f‖)) (.of_forall fun t ↦ ?_)).trans_eq ?_
      · dsimp only; rw [norm_mul]
        exact mul_le_mul (ψC.norm_coe_le_norm t) (f.norm_coe_le_norm t)
          (norm_nonneg _) (norm_nonneg _)
      · rw [integral_const, smul_eq_mul]; ring

private lemma lintegral_eval_sq_maternPathLaw {D : Set E4} (hD : Bornology.IsBounded D)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) (t : closure D) :
    (∫⁻ f : C(closure D, ℝ), ENNReal.ofReal (f t * f t)
        ∂(maternPathLaw D hD σ α ν hσ hα hν)) = ENNReal.ofReal (σ ^ 2) := by
  let P := maternPathLaw D hD σ α ν hσ hα hν
  have ht2 : MemLp (fun f : C(closure D, ℝ) ↦ f t) 2 P :=
    ((isGaussianProcess_eval_maternPathLaw D hD σ α ν hσ hα hν).hasGaussianLaw_eval t).memLp_two
  have hint : Integrable (fun f : C(closure D, ℝ) ↦ f t * f t) P := ht2.integrable_mul ht2
  have hint_eq : ∫ f : C(closure D, ℝ), f t * f t ∂P = σ ^ 2 := by
    have hcov := covariance_eq_sub ht2 ht2
    rw [covariance_eval_maternPathLaw D hD σ α ν hσ hα hν t t,
      integral_eval_maternPathLaw D hD σ α ν hσ hα hν t, mul_zero, sub_zero,
      maternCov_self] at hcov
    exact hcov.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun f ↦ mul_self_nonneg (f t)),
    hint_eq]

private lemma lintegral_ofReal_mul_eval_sq_add {D : Set E4}
    (P : Measure C(closure D, ℝ)) {g₁ g₂ : C(closure D, ℝ) → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hn₁ : ∀ f, 0 ≤ g₁ f) (hn₂ : ∀ f, 0 ≤ g₂ f) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi₁ : (∫⁻ f, ENNReal.ofReal (g₁ f) ∂P) = ENNReal.ofReal a)
    (hi₂ : (∫⁻ f, ENNReal.ofReal (g₂ f) ∂P) = ENNReal.ofReal b) (w : ℝ) :
    (∫⁻ f : C(closure D, ℝ), ENNReal.ofReal w * ENNReal.ofReal (g₁ f + g₂ f) ∂P) =
      ENNReal.ofReal w * ENNReal.ofReal (a + b) := by
  have hm1 : Measurable fun f : C(closure D, ℝ) ↦ ENNReal.ofReal (g₁ f) :=
    ENNReal.continuous_ofReal.measurable.comp hg₁.measurable
  have hm12 : Measurable fun f : C(closure D, ℝ) ↦ ENNReal.ofReal (g₁ f + g₂ f) :=
    ENNReal.continuous_ofReal.measurable.comp (hg₁.add hg₂).measurable
  rw [lintegral_const_mul _ hm12,
    show (fun f ↦ ENNReal.ofReal (g₁ f + g₂ f)) =
      fun f ↦ ENNReal.ofReal (g₁ f) + ENNReal.ofReal (g₂ f) from
      funext fun f ↦ ENNReal.ofReal_add (hn₁ f) (hn₂ f),
    lintegral_add_left hm1, hi₁, hi₂, ← ENNReal.ofReal_add ha hb]

private lemma integrable_psi_eval_prod {D : Set E4} (hD : Bornology.IsBounded D)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    {ψ : closure D → ℝ} (hψ : Continuous ψ) :
    Integrable (uncurry fun (f : C(closure D, ℝ)) (t : closure D) ↦ ψ t * f t)
      ((maternPathLaw D hD σ α ν hσ hα hν).prod volume) := by
  have : CompactSpace (closure D) := compactSpace_closure_of_isBounded hD
  have : IsFiniteMeasure (volume : Measure (closure D)) := isFiniteMeasure_closure hD
  let P := maternPathLaw D hD σ α ν hσ hα hν
  let ψC : C(closure D, ℝ) := ⟨ψ, hψ⟩
  refine ⟨((hψ.comp continuous_snd).mul continuous_eval).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hdom_meas : Measurable fun p : C(closure D, ℝ) × closure D ↦
      ENNReal.ofReal ‖ψC‖ * ENNReal.ofReal (p.1 p.2 * p.1 p.2 + 1) :=
    (ENNReal.continuous_ofReal.comp continuous_const).measurable.mul
      (ENNReal.continuous_ofReal.measurable.comp
        ((continuous_eval.mul continuous_eval).add (continuous_const (y := (1 : ℝ)))).measurable)
  calc ∫⁻ p : C(closure D, ℝ) × closure D, ‖ψ p.2 * p.1 p.2‖ₑ ∂(P.prod volume)
      ≤ ∫⁻ p : C(closure D, ℝ) × closure D,
          ENNReal.ofReal ‖ψC‖ * ENNReal.ofReal (p.1 p.2 * p.1 p.2 + 1) ∂(P.prod volume) :=
        lintegral_mono fun p ↦ by
          rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _), norm_mul,
            ← ENNReal.ofReal_mul (norm_nonneg ψC)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul (ψC.norm_coe_le_norm p.2) ?_
            (norm_nonneg _) (norm_nonneg ψC))
          rw [Real.norm_eq_abs]; nlinarith [sq_abs (p.1 p.2), sq_nonneg (|p.1 p.2| - 1)]
    _ = ∫⁻ t : closure D, ∫⁻ f : C(closure D, ℝ),
          ENNReal.ofReal ‖ψC‖ * ENNReal.ofReal (f t * f t + 1) ∂P ∂volume :=
        lintegral_prod_symm _ hdom_meas.aemeasurable
    _ < ⊤ := by
      have hsub (t : closure D) :
          (∫⁻ f : C(closure D, ℝ),
              ENNReal.ofReal ‖ψC‖ * ENNReal.ofReal (f t * f t + 1) ∂P) =
            ENNReal.ofReal ‖ψC‖ * ENNReal.ofReal (σ ^ 2 + 1) :=
        lintegral_ofReal_mul_eval_sq_add P
          ((continuous_eval_const t).mul (continuous_eval_const t)) continuous_const
          (fun f ↦ mul_self_nonneg (f t)) (fun _ ↦ zero_le_one) (sq_nonneg σ) zero_le_one
          (lintegral_eval_sq_maternPathLaw hD hσ hα hν t)
          (by rw [lintegral_const, measure_univ, mul_one]) ‖ψC‖
      simp_rw [hsub]; rw [lintegral_const]
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        (measure_lt_top volume univ)

private lemma integrable_psi_eval_prod2 {D : Set E4} (hD : Bornology.IsBounded D)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    {ψ₁ ψ₂ : closure D → ℝ} (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) :
    Integrable (uncurry fun (f : C(closure D, ℝ)) (ts : closure D × closure D) ↦
      (ψ₁ ts.1 * f ts.1) * (ψ₂ ts.2 * f ts.2))
      ((maternPathLaw D hD σ α ν hσ hα hν).prod (volume.prod volume)) := by
  have : CompactSpace (closure D) := compactSpace_closure_of_isBounded hD
  have : IsFiniteMeasure (volume : Measure (closure D)) := isFiniteMeasure_closure hD
  let P := maternPathLaw D hD σ α ν hσ hα hν
  let ψC₁ : C(closure D, ℝ) := ⟨ψ₁, hψ₁⟩
  let ψC₂ : C(closure D, ℝ) := ⟨ψ₂, hψ₂⟩
  have hev1 : Continuous fun p : C(closure D, ℝ) × (closure D × closure D) ↦ p.1 p.2.1 :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hev2 : Continuous fun p : C(closure D, ℝ) × (closure D × closure D) ↦ p.1 p.2.2 :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  refine ⟨((((hψ₁.comp (continuous_fst.comp continuous_snd)).mul hev1).mul
    ((hψ₂.comp (continuous_snd.comp continuous_snd)).mul hev2))).measurable.aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let M : ℝ := ‖ψC₁‖ * ‖ψC₂‖
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hdom_meas : Measurable fun p : C(closure D, ℝ) × (closure D × closure D) ↦
      ENNReal.ofReal M * ENNReal.ofReal (p.1 p.2.1 * p.1 p.2.1 + p.1 p.2.2 * p.1 p.2.2) :=
    (ENNReal.continuous_ofReal.comp continuous_const).measurable.mul
      (ENNReal.continuous_ofReal.measurable.comp ((hev1.mul hev1).add (hev2.mul hev2)).measurable)
  calc ∫⁻ p : C(closure D, ℝ) × (closure D × closure D),
          ‖(ψ₁ p.2.1 * p.1 p.2.1) * (ψ₂ p.2.2 * p.1 p.2.2)‖ₑ ∂(P.prod (volume.prod volume))
      ≤ ∫⁻ p : C(closure D, ℝ) × (closure D × closure D),
          ENNReal.ofReal M * ENNReal.ofReal (p.1 p.2.1 * p.1 p.2.1 + p.1 p.2.2 * p.1 p.2.2)
          ∂(P.prod (volume.prod volume)) :=
        lintegral_mono fun p ↦ by
          rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _), ← ENNReal.ofReal_mul hM]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, norm_mul, norm_mul,
            show (‖ψ₁ p.2.1‖ * ‖p.1 p.2.1‖) * (‖ψ₂ p.2.2‖ * ‖p.1 p.2.2‖) =
              (‖ψ₁ p.2.1‖ * ‖ψ₂ p.2.2‖) * (‖p.1 p.2.1‖ * ‖p.1 p.2.2‖) by ring]
          refine mul_le_mul
            (mul_le_mul (ψC₁.norm_coe_le_norm p.2.1) (ψC₂.norm_coe_le_norm p.2.2)
              (norm_nonneg _) (norm_nonneg _))
            ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          nlinarith [sq_abs (p.1 p.2.1), sq_abs (p.1 p.2.2),
            sq_nonneg (|p.1 p.2.1| - |p.1 p.2.2|)]
    _ = ∫⁻ ts : closure D × closure D, ∫⁻ f : C(closure D, ℝ),
          ENNReal.ofReal M * ENNReal.ofReal (f ts.1 * f ts.1 + f ts.2 * f ts.2) ∂P
          ∂(volume.prod volume) :=
        lintegral_prod_symm _ hdom_meas.aemeasurable
    _ < ⊤ := by
      have hsub (ts : closure D × closure D) :
          (∫⁻ f : C(closure D, ℝ),
              ENNReal.ofReal M * ENNReal.ofReal (f ts.1 * f ts.1 + f ts.2 * f ts.2) ∂P) =
            ENNReal.ofReal M * ENNReal.ofReal (σ ^ 2 + σ ^ 2) :=
        lintegral_ofReal_mul_eval_sq_add P
          ((continuous_eval_const ts.1).mul (continuous_eval_const ts.1))
          ((continuous_eval_const ts.2).mul (continuous_eval_const ts.2))
          (fun f ↦ mul_self_nonneg (f ts.1)) (fun f ↦ mul_self_nonneg (f ts.2))
          (sq_nonneg σ) (sq_nonneg σ) (lintegral_eval_sq_maternPathLaw hD hσ hα hν ts.1)
          (lintegral_eval_sq_maternPathLaw hD hσ hα hν ts.2) M
      simp_rw [hsub]; rw [lintegral_const]
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        (measure_lt_top (volume.prod volume) univ)

private lemma exists_disjoint_ball_partition {K : Type*} [PseudoMetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (c : Fin m → K) (E : Fin m → Set K),
      (∀ i, MeasurableSet (E i)) ∧ Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = univ ∧ ∀ i, ∀ x ∈ E i, dist x (c i) < r := by
  obtain ⟨S, _, hcover⟩ := isCompact_univ.elim_nhds_subcover (fun x : K ↦ Metric.ball x r)
    fun x _ ↦ Metric.ball_mem_nhds x hr
  let e : S ≃ Fin S.card := S.equivFin
  let c : Fin S.card → K := fun i ↦ (e.symm i).1
  let B : Fin S.card → Set K := fun i ↦ Metric.ball (c i) r
  have hB_meas : ∀ i, MeasurableSet (B i) := fun _ ↦ Metric.isOpen_ball.measurableSet
  have hB_univ : (⋃ i, B i) = univ := univ_subset_iff.mp fun x hx ↦ by
    obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion.mpr ⟨e ⟨y, hyS⟩, by simpa [B, c] using hxy⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, c, B, hB_meas, fun i ↦ Fin.elim0 i, hB_univ, fun i ↦ Fin.elim0 i⟩
  · have : NeZero S.card := ⟨Finset.card_ne_zero.mpr hSne⟩
    refine ⟨S.card, c, disjointed B,
      fun i ↦ disjointedRec (fun _ j ht ↦ ht.diff (hB_meas j)) (hB_meas i),
      disjoint_disjointed B, (iUnion_disjointed (f := B)).trans hB_univ,
      fun i _ hx ↦ Metric.mem_ball.mp (disjointed_subset B i hx)⟩

private lemma riemannSum_eq_integral {K : Type*} [MeasurableSpace K] {μ : Measure K}
    [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] {E : ι → Set K}
    (hE_meas : ∀ i, MeasurableSet (E i)) (a : ι → ℝ) :
    (∑ i : ι, μ.real (E i) * a i) =
      ∫ x : K, (∑ i : ι, (E i).indicator (fun _ ↦ a i) x) ∂μ := by
  rw [integral_finsetSum _ fun i _ ↦ (integrable_const (a i)).indicator (hE_meas i)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_indicator (hE_meas i), setIntegral_const, smul_eq_mul]

private lemma stepFun_apply_of_mem {K : Type*} {ι : Type*} [Fintype ι] {E : ι → Set K}
    (hE_disj : Pairwise (Disjoint on E)) (a : ι → ℝ) {i : ι} {x : K} (hx : x ∈ E i) :
    (∑ j : ι, (E j).indicator (fun _ ↦ a j) x) = a i := by
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hx _
  · exact fun j _ hji ↦ indicator_of_notMem (Set.disjoint_left.mp (hE_disj hji.symm) hx) _
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma stepFun2_apply_of_mem {K : Type*} {ι : Type*} [Fintype ι] {E : ι → Set K}
    (hE_disj : Pairwise (Disjoint on E)) (b : ι → ι → ℝ) {i j : ι} {ts : K × K}
    (hi : ts.1 ∈ E i) (hj : ts.2 ∈ E j) :
    (∑ i' : ι, ∑ j' : ι, (E i' ×ˢ E j').indicator (fun _ ↦ b i' j') ts) = b i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · exact indicator_of_mem (mem_prod.mpr ⟨hi, hj⟩) _
    · exact fun j' _ hjj' ↦ indicator_of_notMem
        (fun hmem ↦ Set.disjoint_left.mp (hE_disj hjj'.symm) hj (mem_prod.mp hmem).2) _
    · exact fun hj_abs ↦ absurd (Finset.mem_univ j) hj_abs
  · exact fun i' _ hii' ↦ Finset.sum_eq_zero fun j' _ ↦ indicator_of_notMem
      (fun hmem ↦ Set.disjoint_left.mp (hE_disj hii'.symm) hi (mem_prod.mp hmem).1) _
  · exact fun hi_abs ↦ absurd (Finset.mem_univ i) hi_abs

private lemma norm_maternCorrelation_le_one {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (h : E4) :
    ‖Real.maternCorrelation ν α h‖ ≤ 1 := by
  have hinv := (integral_cexp_inner_mul_maternSpectralDensity4 1 hα hν h).symm
  simp only [one_pow, one_mul, Complex.ofReal_one] at hinv
  have hnorm_c : ‖(Real.maternCorrelation ν α h : ℂ)‖ ≤ 1 := by
    rw [hinv, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ((2 * π) ^ 4)⁻¹)]
    calc ((2 * π) ^ 4)⁻¹ *
          ‖∫ ξ : E4, Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) *
            (maternSpectralDensity4 1 α ν ξ : ℂ)‖
        ≤ ((2 * π) ^ 4)⁻¹ *
          ∫ ξ : E4, ‖Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) *
            (maternSpectralDensity4 1 α ν ξ : ℂ)‖ := by
          gcongr; exact norm_integral_le_integral_norm _
      _ = ((2 * π) ^ 4)⁻¹ * ∫ ξ : E4, maternSpectralDensity4 1 α ν ξ := by
          congr 1; refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (maternSpectralDensity4_pos zero_lt_one hα hν ξ).le]
      _ = 1 := by
          rw [integral_maternSpectralDensity4 1 hα hν, one_pow, mul_one,
            inv_mul_cancel₀ (by positivity)]
  simpa only [Complex.norm_real] using hnorm_c

/-- Under `maternPathLaw D hD σ α ν hσ hα hν`, the continuous-weight path integral
`f ↦ ∫ t : closure D, ψ t * f t` has a Gaussian law, zero expectation, and finite second
moment. -/
theorem hasGaussianLaw_integral_continuous
    {D : Set E4} (hD : Bornology.IsBounded D)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    {ψ : closure D → ℝ} (hψ : Continuous ψ) :
    HasGaussianLaw (fun f : C(closure D, ℝ) ↦ ∫ t : closure D, ψ t * f t)
        (maternPathLaw D hD σ α ν hσ hα hν) ∧
      ∫ f : C(closure D, ℝ), (∫ t : closure D, ψ t * f t)
        ∂(maternPathLaw D hD σ α ν hσ hα hν) = 0 ∧
      MemLp (fun f : C(closure D, ℝ) ↦ ∫ t : closure D, ψ t * f t) 2
        (maternPathLaw D hD σ α ν hσ hα hν) := by
  have : CompactSpace (closure D) := compactSpace_closure_of_isBounded hD
  have : IsFiniteMeasure (volume : Measure (closure D)) := isFiniteMeasure_closure hD
  set P := maternPathLaw D hD σ α ν hσ hα hν
  let I : C(closure D, ℝ) → ℝ := fun f ↦ ∫ t : closure D, ψ t * f t
  have hI_meas : Measurable I := (pathIntegralCLM volume hψ).continuous.measurable
  have hmean : ∫ f : C(closure D, ℝ), I f ∂P = 0 := by
    dsimp only [I]; rw [integral_integral_swap (integrable_psi_eval_prod hD hσ hα hν hψ)]
    refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
    change ∫ f : C(closure D, ℝ), ψ t * f t ∂P = 0
    rw [integral_const_mul, integral_eval_maternPathLaw D hD σ α ν hσ hα hν t, mul_zero]
  have hprod2 : Integrable (uncurry fun (f : C(closure D, ℝ)) (ts : closure D × closure D) ↦
      (ψ ts.1 * f ts.1) * (ψ ts.2 * f ts.2)) (P.prod (volume.prod volume)) :=
    integrable_psi_eval_prod2 hD hσ hα hν hψ hψ
  have hI_sq_eq : ∀ f : C(closure D, ℝ), I f ^ 2 =
      ∫ ts : closure D × closure D, (ψ ts.1 * f ts.1) * (ψ ts.2 * f ts.2)
        ∂(volume.prod volume) := fun f ↦ by
    rw [sq]; exact (integral_prod_mul (fun t : closure D ↦ ψ t * f t)
      (fun s : closure D ↦ ψ s * f s)).symm
  have hmemLp : MemLp I 2 P := (memLp_two_iff_integrable_sq hI_meas.aestronglyMeasurable).mpr
    (by simp_rw [hI_sq_eq]; exact hprod2.integral_prod_left)
  have hcov_ker_cont : Continuous (fun ts : closure D × closure D ↦
      ψ ts.1 * ψ ts.2 * maternCov σ α ν ts.1.1 ts.2.1) := by
    simp_rw [maternCov_def]
    exact ((hψ.comp continuous_fst).mul (hψ.comp continuous_snd)).mul
      (continuous_const.mul ((Real.continuous_maternCorrelation hν hα).comp
        ((continuous_subtype_val.comp continuous_snd).sub
          (continuous_subtype_val.comp continuous_fst))))
  have hvar_I : Var[I; P] =
      ∫ ts : closure D × closure D, ψ ts.1 * ψ ts.2 * maternCov σ α ν ts.1.1 ts.2.1
        ∂(volume.prod volume) := by
    rw [variance_of_integral_eq_zero hI_meas.aemeasurable hmean]
    simp_rw [hI_sq_eq]; rw [integral_integral_swap hprod2]
    refine integral_congr_ae (.of_forall fun ts ↦ ?_)
    have hgp := isGaussianProcess_eval_maternPathLaw D hD σ α ν hσ hα hν
    have hc : ∫ f : C(closure D, ℝ), f ts.1 * f ts.2 ∂P = maternCov σ α ν ts.1.1 ts.2.1 := by
      have h := covariance_eq_sub (hgp.hasGaussianLaw_eval ts.1).memLp_two
        (hgp.hasGaussianLaw_eval ts.2).memLp_two
      rw [covariance_eval_maternPathLaw, integral_eval_maternPathLaw,
        integral_eval_maternPathLaw, mul_zero, sub_zero] at h
      exact h.symm
    calc ∫ f : C(closure D, ℝ), (ψ ts.1 * f ts.1) * (ψ ts.2 * f ts.2) ∂P
        = ∫ f : C(closure D, ℝ), (ψ ts.1 * ψ ts.2) * (f ts.1 * f ts.2) ∂P :=
          integral_congr_ae (.of_forall fun _ ↦ by ring)
      _ = (ψ ts.1 * ψ ts.2) * ∫ f : C(closure D, ℝ), f ts.1 * f ts.2 ∂P := integral_const_mul _ _
      _ = ψ ts.1 * ψ ts.2 * maternCov σ α ν ts.1.1 ts.2.1 := by rw [hc]
  choose m c E hE_meas hE_disj hE_univ hE_dist using fun n : ℕ ↦
    exists_disjoint_ball_partition (K := closure D)
      (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))
  let S : ℕ → C(closure D, ℝ) → ℝ := fun n f ↦
    ∑ i : Fin (m n), volume.real (E n i) * ψ (c n i) * f (c n i)
  have hS_gauss : ∀ n : ℕ, HasGaussianLaw (S n) P := fun n ↦ by
    let gp := ((isGaussianProcess_eval_maternPathLaw D hD σ α ν hσ hα hν).comp_right (c n)).smul
      (fun i : Fin (m n) ↦ volume.real (E n i) * ψ (c n i))
    simpa only [S, gp, smul_eq_mul, Function.comp_apply] using
      gp.hasGaussianLaw_fun_sum (I := Finset.univ)
  have hS_mean : ∀ n : ℕ, ∫ f : C(closure D, ℝ), S n f ∂P = 0 := fun n ↦ by
    dsimp only [S]
    rw [integral_finsetSum _ fun i _ ↦
      (((isGaussianProcess_eval_maternPathLaw D hD σ α ν hσ hα hν).hasGaussianLaw_eval
        (c n i)).integrable.const_mul _)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, integral_eval_maternPathLaw, mul_zero]
  have hS_tendsto : ∀ f : C(closure D, ℝ), Tendsto (fun n ↦ S n f) atTop (𝓝 (I f)) := fun f ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    have huc : UniformContinuous (fun t : closure D ↦ ψ t * f t) :=
      CompactSpace.uniformContinuous_of_continuous (hψ.mul f.continuous)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc
      (ε / (2 * (volume.real (univ : Set (closure D)) + 1))) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmesh : ((n : ℝ) + 1)⁻¹ < δ :=
      (inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt (by simpa only [one_div] using hN)
    let g : closure D → ℝ := fun t ↦
      ∑ i : Fin (m n), (E n i).indicator (fun _ ↦ ψ (c n i) * f (c n i)) t
    have hSn_eq : S n f = ∫ t : closure D, g t := by
      simpa only [S, g, mul_assoc] using
        riemannSum_eq_integral (μ := volume) (hE_meas n) (fun i ↦ ψ (c n i) * f (c n i))
    have hg_int : Integrable g := integrable_finsetSum _ fun i _ ↦
      (integrable_const (ψ (c n i) * f (c n i))).indicator (hE_meas n i)
    have hf_int : Integrable (fun t : closure D ↦ ψ t * f t) :=
      (hψ.mul f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [Real.dist_eq, hSn_eq]
    change |((∫ t : closure D, g t) - ∫ t : closure D, ψ t * f t)| < ε
    rw [← integral_sub hg_int hf_int, ← Real.norm_eq_abs]
    set V : ℝ := volume.real (univ : Set (closure D))
    have hV_nn : 0 ≤ V := measureReal_nonneg
    have hpt : ∀ t : closure D, ‖g t - ψ t * f t‖ ≤ ε / (2 * (V + 1)) := fun t ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (by rw [hE_univ n]; exact mem_univ t)
      have hgt : g t = ψ (c n i) * f (c n i) :=
        stepFun_apply_of_mem (hE_disj n) (fun j ↦ ψ (c n j) * f (c n j)) hi
      rw [hgt, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
      exact (hδ ((hE_dist n i t hi).trans hmesh)).le
    calc ‖∫ t : closure D, (g t - ψ t * f t)‖
        ≤ ∫ t : closure D, ‖g t - ψ t * f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _t : closure D, (ε / (2 * (V + 1))) :=
          integral_mono (hg_int.sub hf_int).norm (integrable_const _) hpt
      _ = V * (ε / (2 * (V + 1))) := by rw [integral_const, smul_eq_mul]
      _ ≤ (V + 1) * (ε / (2 * (V + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [show V + 1 ≠ 0 by positivity]
      _ < ε := half_lt_self hε
  have hS_var_tendsto : Tendsto (fun n ↦ Var[S n; P]) atTop (𝓝 (Var[I; P])) := by
    let stepCov : ℕ → closure D × closure D → ℝ := fun n ts ↦
      ∑ i : Fin (m n), ∑ j : Fin (m n),
        (E n i ×ˢ E n j).indicator
          (fun _ ↦ ψ (c n i) * ψ (c n j) * maternCov σ α ν (c n i).1 (c n j).1) ts
    have hS_var_eq : ∀ n : ℕ, Var[S n; P] =
        ∫ ts : closure D × closure D, stepCov n ts ∂(volume.prod volume) := fun n ↦ by
      have hmem_i : ∀ i : Fin (m n),
          MemLp (fun f : C(closure D, ℝ) ↦ volume.real (E n i) * ψ (c n i) * f (c n i)) 2 P :=
        fun i ↦ by
          simpa only [mul_assoc] using
            (((isGaussianProcess_eval_maternPathLaw D hD σ α ν hσ hα hν).hasGaussianLaw_eval
              (c n i)).memLp_two.const_mul (volume.real (E n i) * ψ (c n i)))
      rw [variance_fun_sum hmem_i]
      have hcov_ij : ∀ i j : Fin (m n),
          cov[fun f : C(closure D, ℝ) ↦ volume.real (E n i) * ψ (c n i) * f (c n i),
              fun f : C(closure D, ℝ) ↦ volume.real (E n j) * ψ (c n j) * f (c n j); P] =
            (volume.real (E n i) * volume.real (E n j)) *
              (ψ (c n i) * ψ (c n j) * maternCov σ α ν (c n i).1 (c n j).1) := fun i j ↦ by
        rw [covariance_const_mul_left, covariance_const_mul_right, covariance_eval_maternPathLaw]
        ring
      simp_rw [hcov_ij]; dsimp only [stepCov]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (integrable_const _).indicator ((hE_meas n i).prod (hE_meas n j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_const _).indicator ((hE_meas n i).prod (hE_meas n j))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_indicator ((hE_meas n i).prod (hE_meas n j)), setIntegral_const, smul_eq_mul]
      congr 1; simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    simp_rw [hS_var_eq, hvar_I]
    let ψC : C(closure D, ℝ) := ⟨ψ, hψ⟩
    refine tendsto_integral_of_dominated_convergence
      (fun _ : closure D × closure D ↦ ‖ψC‖ ^ 2 * σ ^ 2)
      (fun n ↦ (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (integrable_const _).indicator ((hE_meas n i).prod (hE_meas n j))).1)
      (integrable_const _) (fun n ↦ .of_forall fun ts ↦ ?_) (.of_forall fun ts ↦ ?_)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (by rw [hE_univ n]; exact mem_univ ts.1)
      obtain ⟨j, hj⟩ := mem_iUnion.mp (by rw [hE_univ n]; exact mem_univ ts.2)
      have hval : stepCov n ts =
          ψ (c n i) * ψ (c n j) * maternCov σ α ν (c n i).1 (c n j).1 :=
        stepFun2_apply_of_mem (hE_disj n)
          (fun i' j' ↦ ψ (c n i') * ψ (c n j') * maternCov σ α ν (c n i').1 (c n j').1) hi hj
      rw [hval, norm_mul, norm_mul, maternCov_def, norm_mul, Real.norm_of_nonneg (sq_nonneg σ)]
      calc ‖ψ (c n i)‖ * ‖ψ (c n j)‖ *
            (σ ^ 2 * ‖Real.maternCorrelation ν α ((c n j).1 - (c n i).1)‖)
          ≤ ‖ψC‖ * ‖ψC‖ * (σ ^ 2 * 1) :=
            mul_le_mul
              (mul_le_mul (ψC.norm_coe_le_norm _) (ψC.norm_coe_le_norm _)
                (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (norm_maternCorrelation_le_one hα hν _) (sq_nonneg σ))
              (by positivity) (by positivity)
        _ = ‖ψC‖ ^ 2 * σ ^ 2 := by ring
    · have hpt_tend : ∀ x : closure D, Tendsto (fun n : ℕ ↦
          c n (Classical.choose (mem_iUnion.mp (by rw [hE_univ n]; exact mem_univ x))))
          atTop (𝓝 x) := fun x ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hx := Classical.choose_spec (mem_iUnion.mp (by rw [hE_univ n]; exact mem_univ x))
        have hle : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)
            (by exact_mod_cast Nat.add_le_add_right hn 1)
        rw [dist_comm]
        exact (hE_dist n _ x hx).trans (hle.trans_lt (by simpa only [one_div] using hN))
      refine (hcov_ker_cont.tendsto ts |>.comp
        ((hpt_tend ts.1).prodMk_nhds (hpt_tend ts.2))).congr fun n ↦ ?_
      have hi := Classical.choose_spec (mem_iUnion.mp (by rw [hE_univ n]; exact mem_univ ts.1))
      have hj := Classical.choose_spec (mem_iUnion.mp (by rw [hE_univ n]; exact mem_univ ts.2))
      exact (stepFun2_apply_of_mem (hE_disj n)
        (fun i' j' ↦ ψ (c n i') * ψ (c n j') * maternCov σ α ν (c n i').1 (c n j').1) hi hj).symm
  have hgauss_I : HasGaussianLaw I P := by
    rw [hasGaussianLaw_iff_charFun_map_eq hI_meas.aemeasurable]
    intro u
    have hlhs : Tendsto (fun n ↦ charFun (P.map (S n)) u) atTop (𝓝 (charFun (P.map I) u)) := by
      have hmap_S : ∀ n, charFun (P.map (S n)) u =
          ∫ f : C(closure D, ℝ), Complex.exp ((u : ℂ) * (S n f : ℂ) * Complex.I) ∂P := fun n ↦ by
        rw [charFun_apply_real, integral_map (hS_gauss n).aemeasurable (by fun_prop)]
      have hmap_I : charFun (P.map I) u =
          ∫ f : C(closure D, ℝ), Complex.exp ((u : ℂ) * (I f : ℂ) * Complex.I) ∂P := by
        rw [charFun_apply_real, integral_map hI_meas.aemeasurable (by fun_prop)]
      simp_rw [hmap_S, hmap_I]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ by have := (hS_gauss n).aemeasurable; fun_prop) (integrable_const 1)
        (fun n ↦ .of_forall fun f ↦ by
          rw [show (u : ℂ) * (S n f : ℂ) * Complex.I = ((u * S n f : ℝ) : ℂ) * Complex.I by
            push_cast; rfl, Complex.norm_exp_ofReal_mul_I])
        (.of_forall fun f ↦ (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const)).continuousAt.tendsto.comp (hS_tendsto f))
    have hcf_zero_mean : ∀ {Z : C(closure D, ℝ) → ℝ}, ∫ f, Z f ∂P = 0 →
        Complex.exp ((P[fun f ↦ ⟪u, Z f⟫_ℝ] : ℝ) * Complex.I -
          Var[fun f ↦ ⟪u, Z f⟫_ℝ; P] / 2) =
        Complex.exp (-(((u ^ 2 * Var[Z; P]) / 2 : ℝ) : ℂ)) := fun {Z} hZ0 ↦ by
      have hm_Z : P[fun f ↦ ⟪u, Z f⟫_ℝ] = 0 := by
        simp_rw [RCLike.inner_apply, conj_trivial, mul_comm (Z _) u]
        rw [integral_const_mul, hZ0, mul_zero]
      have hv_Z : Var[fun f ↦ ⟪u, Z f⟫_ℝ; P] = u ^ 2 * Var[Z; P] := by
        simp_rw [RCLike.inner_apply, conj_trivial, mul_comm (Z _) u]
        exact variance_const_mul u Z P
      rw [hm_Z, hv_Z]; push_cast; ring_nf
    have hrhs : Tendsto (fun n ↦ charFun (P.map (S n)) u) atTop
        (𝓝 (Complex.exp ((P[fun f ↦ ⟪u, I f⟫_ℝ] : ℝ) * Complex.I -
          Var[fun f ↦ ⟪u, I f⟫_ℝ; P] / 2))) := by
      have hSn_cf : ∀ n, charFun (P.map (S n)) u =
          Complex.exp (-(((u ^ 2 * Var[S n; P]) / 2 : ℝ) : ℂ)) := fun n ↦
        ((hS_gauss n).charFun_map_eq u).trans (hcf_zero_mean (hS_mean n))
      simp_rw [hSn_cf, hcf_zero_mean hmean]
      exact (Complex.continuous_exp.comp (continuous_neg.comp
        (Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).div_const 2)))).continuousAt.tendsto.comp
        hS_var_tendsto
    exact tendsto_nhds_unique hlhs hrhs
  exact ⟨hgauss_I, hmean, hmemLp⟩

/-! ### Joint and marginal complex Gaussianity of localized Fourier coefficients -/

/-- Joint complex Gaussian law (`HasGaussianLaw`) of any pair
`(localizedFourierCoeff D χ k, localizedFourierCoeff D χ ℓ)` under `maternPathLaw`. -/
theorem hasGaussianLaw_localizedFourierCoeff_pair
    {D : Set E4} (hD : Bornology.IsBounded D) {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) (k ℓ : Fin 4 → ℕ) :
    HasGaussianLaw (fun f : C(closure D, ℝ) ↦
      (localizedFourierCoeff D χ k f, localizedFourierCoeff D χ ℓ f))
      (maternPathLaw D hD σ α ν hσ hα hν) := by
  have : CompactSpace (closure D) := compactSpace_closure_of_isBounded hD
  have : IsFiniteMeasure (volume : Measure (closure D)) := isFiniteMeasure_closure hD
  set P := maternPathLaw D hD σ α ν hσ hα hν
  let X : C(closure D, ℝ) → ℂ × ℂ :=
    fun f ↦ (localizedFourierCoeff D χ k f, localizedFourierCoeff D χ ℓ f)
  have hX_eq : X = fun f ↦ (localizedFourierCLM D hχ k f, localizedFourierCLM D hχ ℓ f) := by
    ext f <;> simp [X]
  have hX_cont : Continuous X := hX_eq ▸
    ((localizedFourierCLM D hχ k).continuous.prodMk (localizedFourierCLM D hχ ℓ).continuous)
  change HasGaussianLaw X P
  rw [hasGaussianLaw_iff_charFunDual_map_eq hX_cont.measurable.aemeasurable]
  intro L
  let φ : (Fin 4 → ℕ) → closure D → ℂ := fun m t ↦
    (χ t.1 : ℂ) * Complex.exp (-(⟪kVec m, t.1⟫_ℝ : ℂ) * Complex.I)
  have hφ_cont : ∀ m : Fin 4 → ℕ, Continuous (φ m) := fun _ ↦
    (Complex.continuous_ofReal.comp (hχ.continuous.comp continuous_subtype_val)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_subtype_val)).neg.mul continuous_const))
  let ψ : closure D → ℝ := fun t ↦ L (φ k t, φ ℓ t)
  have hψ_cont : Continuous ψ := L.continuous.comp ((hφ_cont k).prodMk (hφ_cont ℓ))
  let I : C(closure D, ℝ) → ℝ := fun f ↦ ∫ t : closure D, ψ t * f t
  have hLX_eq : (L ∘ X) = I := by
    ext f
    simp only [Function.comp_apply, X, I, localizedFourierCoeff_def]
    have hint_m : ∀ m : Fin 4 → ℕ, Integrable (fun t : closure D ↦ φ m t * (f t : ℂ)) := fun m ↦
      ((hφ_cont m).mul (Complex.continuous_ofReal.comp f.continuous))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    let L₁ : ℂ →L[ℝ] ℝ := L.comp (.inl ℝ ℂ ℂ)
    let L₂ : ℂ →L[ℝ] ℝ := L.comp (.inr ℝ ℂ ℂ)
    have hsplit : L (∫ t : closure D, φ k t * (f t : ℂ), ∫ t : closure D, φ ℓ t * (f t : ℂ)) =
        L₁ (∫ t : closure D, φ k t * (f t : ℂ)) +
          L₂ (∫ t : closure D, φ ℓ t * (f t : ℂ)) := by
      simpa [L₁, L₂] using (ContinuousLinearMap.comp_inl_add_comp_inr L
        (∫ t : closure D, φ k t * (f t : ℂ), ∫ t : closure D, φ ℓ t * (f t : ℂ))).symm
    rw [show (∫ t : closure D,
          (χ t.1 : ℂ) * Complex.exp (-(⟪kVec k, t.1⟫_ℝ : ℂ) * Complex.I) * (f t : ℂ)) =
        ∫ t : closure D, φ k t * (f t : ℂ) from rfl,
      show (∫ t : closure D,
          (χ t.1 : ℂ) * Complex.exp (-(⟪kVec ℓ, t.1⟫_ℝ : ℂ) * Complex.I) * (f t : ℂ)) =
        ∫ t : closure D, φ ℓ t * (f t : ℂ) from rfl,
      hsplit, ← L₁.integral_comp_comm (hint_m k), ← L₂.integral_comp_comm (hint_m ℓ),
      ← integral_add (L₁.integrable_comp (hint_m k)) (L₂.integrable_comp (hint_m ℓ))]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply, ψ]
    have hsmul : ∀ m : Fin 4 → ℕ, φ m t * (f t : ℂ) = f t • φ m t := fun m ↦ by
      rw [Complex.real_smul, mul_comm]
    rw [hsmul k, hsmul ℓ, L₁.map_smul, L₂.map_smul, smul_eq_mul, smul_eq_mul, ← mul_add, mul_comm]
    exact congrArg (· * f t) (ContinuousLinearMap.comp_inl_add_comp_inr L (φ k t, φ ℓ t))
  have hI_gauss : HasGaussianLaw I P := (hasGaussianLaw_integral_continuous hD hσ hα hν hψ_cont).1
  have hcf := hI_gauss.charFun_map_eq 1
  rw [charFunDual_apply, integral_map hX_cont.measurable.aemeasurable (by fun_prop)]
  rw [charFun_apply_real, integral_map hI_gauss.aemeasurable (by fun_prop)] at hcf
  simp only [RCLike.inner_apply, conj_trivial, mul_one, Complex.ofReal_one, one_mul] at hcf
  have hcongr_lhs :
      (∫ f : C(closure D, ℝ), Complex.exp ((L (X f) : ℂ) * Complex.I) ∂P) =
      ∫ f : C(closure D, ℝ), Complex.exp ((I f : ℂ) * Complex.I) ∂P :=
    integral_congr_ae (.of_forall fun f ↦ by
      dsimp only
      have hf := congrFun hLX_eq f
      dsimp only [Function.comp_apply] at hf
      rw [hf])
  rw [hcongr_lhs, hcf, hLX_eq]

/-- Marginal complex Gaussian law (`HasGaussianLaw`) of `localizedFourierCoeff D χ k` under
`maternPathLaw`. -/
theorem hasGaussianLaw_localizedFourierCoeff
    {D : Set E4} (hD : Bornology.IsBounded D) {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) (k : Fin 4 → ℕ) :
    HasGaussianLaw (localizedFourierCoeff D χ k) (maternPathLaw D hD σ α ν hσ hα hν) :=
  (hasGaussianLaw_localizedFourierCoeff_pair hD hχ hσ hα hν k k).fst

/-- Specialization of `cov_formulas_matern` to `maternPathLaw D hD σ α ν hσ hα hν`. -/
theorem cov_formulas_maternPathLaw
    {D : Set E4} (hD : Bornology.IsBounded D) {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    (∀ k : Fin 4 → ℕ,
      ∫ f : C(closure D, ℝ), localizedFourierCoeff D χ k f
        ∂(maternPathLaw D hD σ α ν hσ hα hν) = 0) ∧
    (∀ k ℓ : Fin 4 → ℕ, ∫ f : C(closure D, ℝ),
      localizedFourierCoeff D χ k f * star (localizedFourierCoeff D χ ℓ f)
        ∂(maternPathLaw D hD σ α ν hσ hα hν) = maternSigma χ σ α ν k ℓ) ∧
    (∀ k ℓ : Fin 4 → ℕ, ∫ f : C(closure D, ℝ),
      localizedFourierCoeff D χ k f * localizedFourierCoeff D χ ℓ f
        ∂(maternPathLaw D hD σ α ν hσ hα hν) = maternPi χ σ α ν k ℓ) ∧
    (∀ k : Fin 4 → ℕ, ∫ f : C(closure D, ℝ), ‖localizedFourierCoeff D χ k f‖ ^ 2
        ∂(maternPathLaw D hD σ α ν hσ hα hν) = maternDiagVar χ σ α ν k) :=
  cov_formulas_matern hD hχ hσ hα hν (maternPathLaw D hD σ α ν hσ hα hν)
    (integral_eval_maternPathLaw D hD σ α ν hσ hα hν)
    (fun s t ↦ by rw [covariance_eval_maternPathLaw, maternCov_def])

end ContinuousPathIntegral

end Papers.arxiv_2603_23959

end
