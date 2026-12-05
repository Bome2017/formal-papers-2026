module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bumsu Park, Chanho Park, Youngmok Park,
   Namyoon Lee, "PrismQuant: Rate-Distortion-Optimal Vector Quantization for Gaussian-Mixture
   Sources", arXiv:2605.15507 (v1), https://arxiv.org/abs/2605.15507v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Papers.arxiv_2605_15507.Defs
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Order.Disjointed
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Gaussian-Mixture Source Model, $L^1$ Density Universality, and Entropy Sandwich

This module formalizes the Gaussian-mixture source model, the $L^1$
universality of finite Gaussian mixtures for probability densities on $\mathbb{R}^d$, and the
differential-entropy decomposition and sandwich bounds of `arXiv:2605.15507v1`:

1. **Gaussian-mixture source model**:
   - `isProbabilityDensity_multivariateGaussianPDFReal` and
     `isProbabilityDensity_multivariateGaussianMixturePDFReal` establishing that single multivariate
     Gaussian densities and finite Gaussian-mixture densities with positive-definite component
     covariances satisfy `InformationTheory.IsProbabilityDensity`.
   - `multivariateGaussianPDFReal_smul_one_eq_heatKernel` identifying the isotropic multivariate
     Gaussian density $\mathcal{N}(x; m, 2t I)$ with the Euclidean heat kernel
     `TauCeti.heatKernel t (x - m)` for $t > 0$.
2. **$L^1$ universality of Gaussian mixtures**:
   - `exists_multivariateGaussianMixturePDFReal_l1_approx`: for any Lebesgue probability density
     $f : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota \to \mathbb{R}$ (in particular any continuous
     integrable probability density) and any $\varepsilon > 0$, there exist $K > 0$, weights
     $p \in \mathrm{StdSimplex}\,\mathbb{R}_{\ge 0}\,(\mathrm{Fin}\,K)$, means
     $\mu : \mathrm{Fin}\,K \to \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$, and positive-definite
     covariances $R : \mathrm{Fin}\,K \to \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$ such that
     $\int |f(x) - p_K(x)|\,dx < \varepsilon$.
3. **Entropy decomposition and sandwich bounds**:
   - `componentDiffEntropyBits_eq_multivariateDiffEntropy` and `condDiffEntropyBits_eq_sum`,
     proving translation invariance of the component differential entropies in the means $\mu_c$.
   - `integrable_multivariateGaussianPDFReal_mul_logb_mixture` and
     `integrable_multivariateGaussianMixturePDFReal_mul_logb`, proving Lebesgue integrability of
     the component-versus-mixture and unconditional mixture log-density integrands.
   - `mixtureDiffEntropyBits_eq_cond_add_mutualInfo`,
     `mixtureComponentMutualInfoBits_eq_sum_klDiv`, `mixtureComponentMutualInfoBits_nonneg`,
     `mixtureComponentMutualInfoBits_le_priorEntropyBits`, and
     `condDiffEntropyBits_le_mixtureDiffEntropyBits_and_le_add_priorEntropyBits`, establishing
     $h(X) = h(X \mid C) + I(X; C)$, $0 \le I(X; C) \le H(C)$, and
     $h(X \mid C) \le h(X) \le h(X \mid C) + H(C)$, together with canonical bridges
     `multivariateDiffEntropy_multivariateGaussianMixtureMeasure` and
     `mutualInfo_augmentedSourceMeasure`.

## Main declarations

- `Papers.arxiv_2605_15507.isProbabilityDensity_multivariateGaussianPDFReal`,
  `Papers.arxiv_2605_15507.isProbabilityDensity_multivariateGaussianMixturePDFReal`,
  `Papers.arxiv_2605_15507.multivariateGaussianPDFReal_smul_one_eq_heatKernel`
- `Papers.arxiv_2605_15507.exists_multivariateGaussianMixturePDFReal_l1_approx`
- `Papers.arxiv_2605_15507.componentDiffEntropyBits_eq_multivariateDiffEntropy`,
  `Papers.arxiv_2605_15507.condDiffEntropyBits_eq_sum`,
  `Papers.arxiv_2605_15507.integrable_multivariateGaussianPDFReal_mul_logb_mixture`,
  `Papers.arxiv_2605_15507.integrable_multivariateGaussianMixturePDFReal_mul_logb`,
  `Papers.arxiv_2605_15507.mixtureDiffEntropyBits_eq_cond_add_mutualInfo`,
  `Papers.arxiv_2605_15507.mixtureComponentMutualInfoBits_eq_sum_klDiv`,
  `Papers.arxiv_2605_15507.mixtureComponentMutualInfoBits_nonneg`,
  `Papers.arxiv_2605_15507.mixtureComponentMutualInfoBits_le_priorEntropyBits`,
  `condDiffEntropyBits_le_mixtureDiffEntropyBits_and_le_add_priorEntropyBits`,
  `Papers.arxiv_2605_15507.multivariateDiffEntropy_multivariateGaussianMixtureMeasure`,
  `Papers.arxiv_2605_15507.mutualInfo_augmentedSourceMeasure`

## Source correspondence

- `arXiv:2605.15507v1`, Section 1 and Section 3.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_15507

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Convolution ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Gaussian-mixture density properties and heat-kernel representation -/

section MixtureDensity

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise upper bound on a nondegenerate multivariate Gaussian density by its value at the
mean: $\mathcal{N}(x; m, S) \le (2\pi)^{-|\iota|/2} (\det S)^{-1/2}$. -/
theorem multivariateGaussianPDFReal_le_peak (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  rw [multivariateGaussianPDFReal_def]; set z : EuclideanSpace ℝ ι := x - m
  have hquad : 0 ≤ ⟪z, S⁻¹.toEuclideanLin z⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      star_trivial, dotProduct_comm]
    simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg z.ofLp
  have hexp : Real.exp (-⟪z, S⁻¹.toEuclideanLin z⟫ / 2) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  exact mul_le_of_le_one_right
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)) hexp

/-- Every multivariate Gaussian density with positive-definite covariance matrix $S$ is a Lebesgue
probability density on `EuclideanSpace ℝ ι`. -/
theorem isProbabilityDensity_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsProbabilityDensity (multivariateGaussianPDFReal m S) := by
  have hae : (fun x ↦ ((multivariateGaussian m S).rnDeriv volume x).toReal) =ᵐ[volume]
      multivariateGaussianPDFReal m S := by
    filter_upwards [rnDeriv_multivariateGaussian hS m] with x hx
    rw [hx, toReal_multivariateGaussianPDF]
  have hmass : ∫ x, multivariateGaussianPDFReal m S x = 1 := by
    rw [← integral_congr_ae hae,
      Measure.integral_toReal_rnDeriv (multivariateGaussian_absolutelyContinuous_volume m hS),
      probReal_univ]
  exact ⟨multivariateGaussianPDFReal_nonneg m S, Measure.integrable_toReal_rnDeriv.congr hae, hmass⟩

/-- Every multivariate Gaussian-mixture density whose positive-weight components have
positive-definite covariance matrices is a Lebesgue probability density on
`EuclideanSpace ℝ ι`. -/
theorem isProbabilityDensity_multivariateGaussianMixturePDFReal [Fintype κ]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, 0 < p.weights c → (R c).PosDef) :
    IsProbabilityDensity (multivariateGaussianMixturePDFReal p μ R) := by
  have hac : multivariateGaussianMixtureMeasure p μ R ≪ volume := by
    rw [multivariateGaussianMixtureMeasure_eq_withDensity hR]
    exact withDensity_absolutelyContinuous _ _
  have hae : (fun x ↦ ((multivariateGaussianMixtureMeasure p μ R).rnDeriv volume x).toReal)
      =ᵐ[volume] multivariateGaussianMixturePDFReal p μ R := by
    filter_upwards [rnDeriv_multivariateGaussianMixtureMeasure p μ R] with x hx
    rw [hx, toReal_multivariateGaussianMixturePDF]
  have hmass : ∫ x, multivariateGaussianMixturePDFReal p μ R x = 1 := by
    rw [← integral_congr_ae hae, Measure.integral_toReal_rnDeriv hac, probReal_univ]
  exact ⟨multivariateGaussianMixturePDFReal_nonneg p μ R,
    Measure.integrable_toReal_rnDeriv.congr hae, hmass⟩

/-- For $t > 0$, the isotropic multivariate Gaussian density with mean $m$ and covariance
$(2t) I$ coincides pointwise with the shifted Euclidean heat kernel
$\mathrm{heatKernel}\,t\,(x - m)$. -/
theorem multivariateGaussianPDFReal_smul_one_eq_heatKernel {t : ℝ} (ht : 0 < t)
    (m x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m ((2 * t) • (1 : Matrix ι ι ℝ)) x =
      TauCeti.heatKernel t (x - m) := by
  have h2t : 0 < 2 * t := by positivity
  have hinv : ((2 * t) • (1 : Matrix ι ι ℝ))⁻¹ = (2 * t)⁻¹ • (1 : Matrix ι ι ℝ) :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ h2t.ne', one_smul, mul_one])
  have hdet : ((2 * t) • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2) =
      (2 * t) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, ← Real.rpow_natCast (2 * t) (Fintype.card ι),
      ← Real.rpow_mul h2t.le]; congr 1; ring
  have hquad : ⟪x - m, ((2 * t) • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m)⟫ =
      (2 * t)⁻¹ * ‖x - m‖ ^ 2 := by
    rw [hinv, LinearEquiv.map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_smul_right, real_inner_self_eq_norm_sq]
  rw [multivariateGaussianPDFReal_def, TauCeti.heatKernel_apply, finrank_euclideanSpace]
  dsimp only; rw [hdet, hquad, ← Real.mul_rpow (by positivity) h2t.le]
  congr 1 <;> (congr 1; ring)

end MixtureDensity

/-! ### 2. Universality of Gaussian mixtures in $L^1$ -/

section Universality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma approx_bochner_integral_by_simplex [Finite ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {τ : EuclideanSpace ℝ ι → V} (hτ_cont : Continuous τ) (hτ_norm : ∀ y, ‖τ y‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (_ : 0 < K) (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ ι),
      ‖∫ y, τ y ∂P - ∑ c : Fin K, (p.weights c : ℝ) • τ (μ c)‖ < δ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hε4 : 0 < δ / 4 := by positivity
  have hε2 : 0 < δ / 2 := by positivity
  obtain ⟨B, -, hB_comp, _, hBc_lt⟩ :=
    MeasurableSet.exists_isCompact_isClosed_sdiff_lt (μ := P) MeasurableSet.univ
      (measure_ne_top P _) (ENNReal.ofReal_pos.mpr hε4).ne'
  rw [← compl_eq_univ_sdiff] at hBc_lt
  have hBc_real : P.real Bᶜ < δ / 4 := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hε4.le]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr hBc_lt
  let U : EuclideanSpace ℝ ι → Set (EuclideanSpace ℝ ι) := fun x ↦ {y | ‖τ y - τ x‖ < δ / 2}
  have hU_open (x : EuclideanSpace ℝ ι) : IsOpen (U x) :=
    isOpen_lt ((hτ_cont.sub continuous_const).norm) continuous_const
  obtain ⟨s, hs_cov⟩ := hB_comp.elim_finite_subcover U hU_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by simp [U, hε2]⟩
  let e : Fin s.card ≃ s := s.equivFin.symm
  let K : ℕ := s.card + 1
  let C : Fin K → Set (EuclideanSpace ℝ ι) := Fin.lastCases Set.univ fun j ↦ U (e j).1
  let μ : Fin K → EuclideanSpace ℝ ι := Fin.lastCases 0 fun j ↦ (e j).1
  let A : Fin K → Set (EuclideanSpace ℝ ι) := disjointed C
  have hC_meas (c : Fin K) : MeasurableSet (C c) :=
    Fin.lastCases (by simp [C]) (fun j ↦ by simp [C, (hU_open (e j).1).measurableSet]) c
  have hA_meas (c : Fin K) : MeasurableSet (A c) :=
    disjointedRec (fun t j ht ↦ ht.diff (hC_meas j)) (hC_meas c)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed C
  have hA_union : (⋃ c : Fin K, A c) = Set.univ := by
    rw [iUnion_disjointed]
    have hlast : C (Fin.last s.card) = Set.univ := by simp [C]
    exact Set.eq_univ_of_univ_subset (hlast ▸ Set.subset_iUnion C (Fin.last s.card))
  have hA_last_sub : A (Fin.last s.card) ⊆ Bᶜ := fun y hy hyB ↦ by
    dsimp only [A] at hy; rw [disjointed_eq_inter_compl] at hy
    rcases Set.mem_iUnion₂.mp (hs_cov hyB) with ⟨x, hxs, hyx⟩
    let j : Fin s.card := e.symm ⟨x, hxs⟩
    have hy_not : y ∉ C j.castSucc := by
      simpa using Set.mem_iInter₂.mp hy.2 j.castSucc (Fin.castSucc_lt_last j)
    exact hy_not (by simpa [C, j] using hyx)
  let p : StdSimplex ℝ≥0 (Fin K) :=
    { weights := Finsupp.equivFunOnFinite.symm fun c ↦ (P (A c)).toNNReal
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]; simp only [Finsupp.coe_equivFunOnFinite_symm]
        apply ENNReal.coe_injective; push_cast
        simp only [ENNReal.coe_toNNReal (measure_ne_top P _)]
        rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun i _ ↦ hA_meas i)]
        simp [hA_union] }
  have hp_weight (c : Fin K) : (p.weights c : ℝ) = P.real (A c) := rfl
  have hτ_int : Integrable τ P :=
    Integrable.of_bound hτ_cont.aestronglyMeasurable 1 (ae_of_all _ hτ_norm)
  have hsum_real : ∑ c : Fin K, P.real (A c) = 1 := by
    rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun i _ ↦ hA_meas i)]
    simp [hA_union]
  have hdecomp : ∫ y, τ y ∂P - ∑ c : Fin K, (p.weights c : ℝ) • τ (μ c) =
      ∑ c : Fin K, ∫ y in A c, (τ y - τ (μ c)) ∂P := by
    have hint_union : ∫ y, τ y ∂P = ∑ c : Fin K, ∫ y in A c, τ y ∂P := by
      simpa [hA_union] using integral_biUnion_finset Finset.univ (fun c _ ↦ hA_meas c)
        (fun i _ j _ hij ↦ hA_disj hij) (fun c _ ↦ hτ_int.integrableOn)
    rw [hint_union, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hp_weight, ← setIntegral_const (μ := P) (s := A c) (τ (μ c)),
      ← integral_sub hτ_int.integrableOn (integrableOn_const (by finiteness))]
  have hbound_cast (j : Fin s.card) :
      ‖∫ y in A j.castSucc, (τ y - τ (μ j.castSucc)) ∂P‖ ≤ (δ / 2) * P.real (A j.castSucc) := by
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) fun y hy ↦ ?_
    have hyU : y ∈ U (e j).1 := by simpa [C] using disjointed_subset C j.castSucc hy
    have hμj : μ j.castSucc = (e j).1 := by simp [μ]
    rw [hμj]; exact (hyU : ‖τ y - τ (e j).1‖ < δ / 2).le
  have hbound_last : ‖∫ y in A (Fin.last s.card), (τ y - τ (μ (Fin.last s.card))) ∂P‖ ≤
      2 * P.real (A (Fin.last s.card)) :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) fun y _ ↦
      (norm_sub_le _ _).trans ((add_le_add (hτ_norm y) (hτ_norm _)).trans_eq (by ring))
  refine ⟨K, Nat.succ_pos _, p, μ, ?_⟩; rw [hdecomp]
  calc ‖∑ c : Fin K, ∫ y in A c, (τ y - τ (μ c)) ∂P‖
      ≤ ∑ c : Fin K, ‖∫ y in A c, (τ y - τ (μ c)) ∂P‖ := norm_sum_le _ _
    _ = (∑ j : Fin s.card, ‖∫ y in A j.castSucc, (τ y - τ (μ j.castSucc)) ∂P‖) +
          ‖∫ y in A (Fin.last s.card), (τ y - τ (μ (Fin.last s.card))) ∂P‖ :=
        Fin.sum_univ_castSucc _
    _ ≤ (∑ j : Fin s.card, (δ / 2) * P.real (A j.castSucc)) + 2 * P.real (A (Fin.last s.card)) :=
        add_le_add (Finset.sum_le_sum fun j _ ↦ hbound_cast j) hbound_last
    _ ≤ (δ / 2) * (∑ c : Fin K, P.real (A c)) + 2 * P.real Bᶜ := by
        rw [← Finset.mul_sum, Fin.sum_univ_castSucc (fun c : Fin K ↦ P.real (A c)), mul_add]
        have h1 : 0 ≤ (δ / 2) * P.real (A (Fin.last s.card)) :=
          mul_nonneg hε2.le measureReal_nonneg
        have h2 : P.real (A (Fin.last s.card)) ≤ P.real Bᶜ :=
          measureReal_mono hA_last_sub (measure_ne_top P _)
        linarith
    _ < (δ / 2) * 1 + 2 * (δ / 4) := by rw [hsum_real]; linarith
    _ = δ := by ring

/-- Universality of Gaussian mixtures in $L^1$: for any Lebesgue probability
density $f : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota \to \mathbb{R}$ and any $\varepsilon > 0$,
there exist a positive number of components $K$, a prior
$p \in \mathrm{StdSimplex}\,\mathbb{R}_{\ge 0}\,(\mathrm{Fin}\,K)$, component means
$\mu : \mathrm{Fin}\,K \to \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$, and positive-definite
component covariances $R : \mathrm{Fin}\,K \to \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$ such
that $\int |f(x) - \mathrm{multivariateGaussianMixturePDFReal}\,p\,\mu\,R\,x|\,dx <
\varepsilon$. -/
theorem exists_multivariateGaussianMixturePDFReal_l1_approx
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsProbabilityDensity f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : 0 < K) (p : StdSimplex ℝ≥0 (Fin K))
      (μ : Fin K → EuclideanSpace ℝ ι) (R : Fin K → Matrix ι ι ℝ),
      (∀ c, (R c).PosDef) ∧
        ∫ x, |f x - multivariateGaussianMixturePDFReal p μ R x| < ε := by
  have hmem : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf.integrable
  have htend := TauCeti.tendsto_convolutionLp_heatKernel ENNReal.one_ne_top (hmem.toLp f)
  obtain ⟨t, ht_dist, ht_pos⟩ :=
    ((Metric.tendsto_nhds.mp htend (ε / 2) (half_pos hε)).and self_mem_nhdsWithin).exists
  change 0 < t at ht_pos; rw [dist_eq_norm] at ht_dist
  have hKt_int : Integrable (TauCeti.heatKernel t : EuclideanSpace ℝ ι → ℝ) volume :=
    TauCeti.integrable_heatKernel ht_pos
  have hKt : MemLp (TauCeti.heatKernel t : EuclideanSpace ℝ ι → ℝ) 1 volume :=
    TauCeti.memLp_heatKernel ht_pos
  let τ : EuclideanSpace ℝ ι → Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ ι)) :=
    fun y ↦ volume.translateLp 1 (-y) (hKt.toLp (TauCeti.heatKernel t))
  have hconv_eq :
      TauCeti.convolutionLp ENNReal.one_ne_top (TauCeti.heatKernel t) volume (hmem.toLp f) =
        ∫ y, f y • τ y ∂volume := by
    have hswap :
        TauCeti.convolutionLp ENNReal.one_ne_top (TauCeti.heatKernel t) volume (hmem.toLp f) =
          TauCeti.convolutionLp ENNReal.one_ne_top f volume (hKt.toLp (TauCeti.heatKernel t)) := by
      apply Lp.ext
      filter_upwards [TauCeti.convolutionLp_ae_eq_convolution ENNReal.one_ne_top hKt_int hmem,
        TauCeti.convolutionLp_ae_eq_convolution ENNReal.one_ne_top hf.integrable hKt]
        with x hx₁ hx₂
      rw [hx₁, hx₂, convolution_lsmul_swap, convolution_lsmul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])
    rw [hswap, TauCeti.convolutionLp_apply ENNReal.one_ne_top hf.integrable]
  let P : Measure (EuclideanSpace ℝ ι) := volume.withDensity fun y ↦ ENNReal.ofReal (f y)
  have _ : IsProbabilityMeasure P := hf.isProbabilityMeasure_withDensity
  have hP_int : ∫ y, τ y ∂P = ∫ y, f y • τ y ∂volume := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hf.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hf.nonneg y)]
  have hτ_cont : Continuous τ :=
    (Measure.continuous_translateLp ENNReal.one_ne_top
      (hKt.toLp (TauCeti.heatKernel t))).comp continuous_neg
  have hKt_norm : ‖hKt.toLp (TauCeti.heatKernel t)‖ = 1 := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun x ↦ ‖(hKt.toLp (TauCeti.heatKernel t)) x‖) =ᵐ[volume]
        TauCeti.heatKernel t := by
      filter_upwards [hKt.coeFn_toLp] with x hx
      rw [hx, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht_pos x).le]
    rw [integral_congr_ae hae, TauCeti.integral_heatKernel ht_pos]
  have hτ_norm (y : EuclideanSpace ℝ ι) : ‖τ y‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map, hKt_norm]
  obtain ⟨K, hK_pos, p, μ, happrox⟩ :=
    approx_bochner_integral_by_simplex P hτ_cont hτ_norm (half_pos hε)
  let R : Fin K → Matrix ι ι ℝ := fun _ ↦ (2 * t) • (1 : Matrix ι ι ℝ)
  have hR_pd (c : Fin K) : (R c).PosDef := Matrix.PosDef.one.smul (by positivity : 0 < 2 * t)
  have hae_sum : ⇑(∑ c : Fin K, (p.weights c : ℝ) • τ (μ c)) =ᵐ[volume]
      multivariateGaussianMixturePDFReal p μ R := by
    have h1 (s : Finset (Fin K)) : ⇑(∑ c ∈ s, (p.weights c : ℝ) • τ (μ c)) =ᵐ[volume]
        fun x ↦ ∑ c ∈ s, ((p.weights c : ℝ) • τ (μ c)) x := by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℝ 1 (volume : Measure (EuclideanSpace ℝ ι))] with x hx
        exact hx
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add ((p.weights a : ℝ) • τ (μ a))
          (∑ c ∈ s, (p.weights c : ℝ) • τ (μ c)), ih] with x hx₁ hx₂
        rw [hx₁, Pi.add_apply, hx₂, Finset.sum_insert ha]
    have h2 : ∀ c : Fin K, ⇑((p.weights c : ℝ) • τ (μ c)) =ᵐ[volume]
        fun x ↦ (p.weights c : ℝ) * multivariateGaussianPDFReal (μ c) (R c) x := fun c ↦ by
      filter_upwards [Lp.coeFn_smul (p.weights c : ℝ) (τ (μ c)),
        hKt.coeFn_translateLp_toLp (-μ c)] with x hx₁ hx₂
      rw [hx₁, Pi.smul_apply, hx₂, smul_eq_mul, ← sub_eq_add_neg,
        ← multivariateGaussianPDFReal_smul_one_eq_heatKernel ht_pos (μ c) x]
    filter_upwards [h1 Finset.univ, eventually_all.mpr h2] with x hx₁ hx₂
    rw [hx₁, multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun c _ ↦ hR_pd c)]
    exact Finset.sum_congr rfl fun c _ ↦ hx₂ c
  have hnorm_l1 : ∫ x, |f x - multivariateGaussianMixturePDFReal p μ R x| =
      ‖hmem.toLp f - ∑ c : Fin K, (p.weights c : ℝ) • τ (μ c)‖ := by
    rw [L1.norm_eq_integral_norm]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hmem.toLp f) (∑ c : Fin K, (p.weights c : ℝ) • τ (μ c)),
      hmem.coeFn_toLp, hae_sum] with x hx₁ hx₂ hx₃
    rw [hx₁, Pi.sub_apply, hx₂, hx₃, Real.norm_eq_abs]
  refine ⟨K, hK_pos, p, μ, R, hR_pd, ?_⟩; rw [hnorm_l1]
  calc ‖hmem.toLp f - ∑ c : Fin K, (p.weights c : ℝ) • τ (μ c)‖
      ≤ ‖TauCeti.convolutionLp ENNReal.one_ne_top (TauCeti.heatKernel t) volume (hmem.toLp f) -
          hmem.toLp f‖ +
        ‖∫ y, τ y ∂P - ∑ c : Fin K, (p.weights c : ℝ) • τ (μ c)‖ := by
        rw [norm_sub_rev (TauCeti.convolutionLp _ _ _ _) (hmem.toLp f), hP_int, ← hconv_eq]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ht_dist happrox
    _ = ε := add_halves ε

end Universality

/-! ### 3. Entropy decomposition and sandwich bounds -/

section EntropySandwich

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- For a positive-definite covariance matrix $R_c$ and any mean vector $\mu_c$, the Lebesgue
differential entropy `multivariateDiffEntropy (multivariateGaussian μ_c R_c)` (in nats) equals
$\ln 2 \cdot \mathrm{componentDiffEntropyBits}\,R_c$, confirming translation invariance in
$\mu_c$. -/
theorem componentDiffEntropyBits_eq_multivariateDiffEntropy
    (μ_c : EuclideanSpace ℝ ι) {R_c : Matrix ι ι ℝ} (hR : R_c.PosDef) :
    multivariateDiffEntropy (multivariateGaussian μ_c R_c) =
      ((Real.log 2 * componentDiffEntropyBits R_c : ℝ) : EReal) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [multivariateDiffEntropy_multivariateGaussian_eq_half_log μ_c hR, componentDiffEntropyBits_def,
    Real.logb]; congr 1; field_simp [hlog2]

/-- The conditional differential entropy $h(X \mid C)$ is the prior-weighted sum of the
per-component Gaussian differential entropies. -/
theorem condDiffEntropyBits_eq_sum (p : StdSimplex ℝ≥0 κ) (R : κ → Matrix ι ι ℝ) :
    condDiffEntropyBits p R = ∑ c : κ, (p.weights c : ℝ) * componentDiffEntropyBits (R c) := by
  rw [condDiffEntropyBits_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [componentDiffEntropyBits_def]; ring

private lemma integrable_and_integral_multivariateGaussianPDFReal_mul_log
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun x ↦
      multivariateGaussianPDFReal m S x * Real.log (multivariateGaussianPDFReal m S x)) volume ∧
    ∫ x, multivariateGaussianPDFReal m S x * Real.log (multivariateGaussianPDFReal m S x) =
      -(2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det)) := by
  have hac := multivariateGaussian_absolutelyContinuous_volume m hS
  have hboltz : TauCeti.boltzmannEntropy volume (multivariateGaussian m S) =
      ((-(2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det)) : ℝ) : EReal) := by
    simpa [multivariateDiffEntropy_def, relDiffEntropy_def] using
      congrArg Neg.neg (multivariateDiffEntropy_multivariateGaussian_eq_half_log m hS)
  have hrn_int : Integrable (fun x ↦
      ((multivariateGaussian m S).rnDeriv volume x).toReal *
        Real.log ((multivariateGaussian m S).rnDeriv volume x).toReal) volume :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac).mpr
      (by rw [hboltz]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)
  have hae : (fun x ↦ ((multivariateGaussian m S).rnDeriv volume x).toReal *
        Real.log ((multivariateGaussian m S).rnDeriv volume x).toReal) =ᵐ[volume]
      fun x ↦ multivariateGaussianPDFReal m S x * Real.log (multivariateGaussianPDFReal m S x) := by
    filter_upwards [rnDeriv_multivariateGaussian hS m] with x hx
    rw [hx, toReal_multivariateGaussianPDF]
  refine ⟨hrn_int.congr hae, ?_⟩
  have hval := (TauCeti.boltzmannEntropy_of_integrable hac hrn_int).symm.trans hboltz
  rw [integral_congr_ae hae, EReal.coe_eq_coe_iff] at hval; exact hval

/-- For a positive-definite covariance matrix $S$, the base-2 Gaussian log-density integrand
$x \mapsto \mathcal{N}(x; m, S) \log_2 \mathcal{N}(x; m, S)$ is Lebesgue integrable and its
negated integral equals `componentDiffEntropyBits S`. -/
theorem integrable_and_neg_integral_multivariateGaussianPDFReal_mul_logb
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun x ↦
      multivariateGaussianPDFReal m S x *
        Real.logb 2 (multivariateGaussianPDFReal m S x)) volume ∧
    -∫ x, multivariateGaussianPDFReal m S x *
      Real.logb 2 (multivariateGaussianPDFReal m S x) = componentDiffEntropyBits S := by
  obtain ⟨hint, hval⟩ := integrable_and_integral_multivariateGaussianPDFReal_mul_log m hS
  have hrew : (fun x ↦
      multivariateGaussianPDFReal m S x * Real.logb 2 (multivariateGaussianPDFReal m S x)) =
      fun x ↦ (Real.log 2)⁻¹ *
        (multivariateGaussianPDFReal m S x * Real.log (multivariateGaussianPDFReal m S x)) :=
    funext fun x ↦ by rw [Real.logb]; ring
  rw [hrew]; refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, hval, componentDiffEntropyBits_def, Real.logb]; ring

/-- Pointwise upper bound on the Gaussian-mixture density when all positive-weight components have
positive-definite covariance matrices. -/
theorem multivariateGaussianMixturePDFReal_le_sum_peak (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, 0 < p.weights c → (R c).PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianMixturePDFReal p μ R x ≤
      ∑ d : κ, (p.weights d : ℝ) *
        ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (R d).det ^ (-(1 : ℝ) / 2)) := by
  rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef hR]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rcases (p.nonneg d).eq_or_lt with hd0 | hd_pos
  · have h0 : (p.weights d : ℝ) = 0 := by exact_mod_cast hd0.symm
    simp [h0]
  · exact mul_le_mul_of_nonneg_left
      (multivariateGaussianPDFReal_le_peak (μ d) (hR d hd_pos) x) (NNReal.coe_nonneg _)

/-- Pointwise lower bound on the Gaussian-mixture density by any individual positive-definite
component term $\pi_c\,\mathcal{N}(x; \mu_c, R_c)$. -/
theorem mul_multivariateGaussianPDFReal_le_mixture (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ} {c : κ} (hRc : (R c).PosDef)
    (x : EuclideanSpace ℝ ι) :
    (p.weights c : ℝ) * multivariateGaussianPDFReal (μ c) (R c) x ≤
      multivariateGaussianMixturePDFReal p μ R x := by
  classical
  rw [multivariateGaussianMixturePDFReal_def]
  exact Finset.single_le_sum
    (fun d _ ↦ mul_nonneg (NNReal.coe_nonneg _) (multivariateGaussianPDFReal_nonneg _ _ _))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hRc⟩)

/-- For any positive-weight component $c$ with positive-definite covariance $R_c$, the cross-entropy
integrand $x \mapsto \mathcal{N}(x; \mu_c, R_c) \log_2 p_X(x)$ is Lebesgue integrable. -/
theorem integrable_multivariateGaussianPDFReal_mul_logb_mixture
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    {c : κ} (hc : 0 < p.weights c) (hRc : (R c).PosDef) :
    Integrable (fun x ↦
      multivariateGaussianPDFReal (μ c) (R c) x *
        Real.logb 2 (multivariateGaussianMixturePDFReal p μ R x)) volume := by
  classical
  set M : ℝ := ∑ d with (R d).PosDef, (p.weights d : ℝ) *
    ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (R d).det ^ (-(1 : ℝ) / 2))
  have hfc_pdf := isProbabilityDensity_multivariateGaussianPDFReal (μ c) hRc
  obtain ⟨hfc_log, -⟩ := integrable_and_neg_integral_multivariateGaussianPDFReal_mul_logb (μ c) hRc
  have hwc_pos : (0 : ℝ) < p.weights c := by exact_mod_cast hc
  have hdom : Integrable (fun x ↦
      (|Real.logb 2 (p.weights c : ℝ)| + |Real.logb 2 M|) *
        multivariateGaussianPDFReal (μ c) (R c) x +
      ‖multivariateGaussianPDFReal (μ c) (R c) x *
        Real.logb 2 (multivariateGaussianPDFReal (μ c) (R c) x)‖) volume :=
    (hfc_pdf.integrable.const_mul _).add hfc_log.norm
  have hmeas : AEStronglyMeasurable (fun x ↦
      multivariateGaussianPDFReal (μ c) (R c) x *
        Real.logb 2 (multivariateGaussianMixturePDFReal p μ R x)) volume :=
    ((measurable_multivariateGaussianPDFReal (μ c) (R c)).mul
      ((measurable_multivariateGaussianMixturePDFReal p μ R).log.div_const
        (Real.log 2))).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  set fc := multivariateGaussianPDFReal (μ c) (R c) x
  set fX := multivariateGaussianMixturePDFReal p μ R x
  have hfc_pos : 0 < fc := multivariateGaussianPDFReal_pos hRc.det_pos (μ c) x
  have hlow : (p.weights c : ℝ) * fc ≤ fX := mul_multivariateGaussianPDFReal_le_mixture p μ hRc x
  have hhigh : fX ≤ M := by
    dsimp only [fX, M]; rw [multivariateGaussianMixturePDFReal_def]
    refine Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left
      (multivariateGaussianPDFReal_le_peak (μ d) (Finset.mem_filter.mp hd).2 x)
      (NNReal.coe_nonneg _)
  have hfX_pos : 0 < fX := lt_of_lt_of_le (mul_pos hwc_pos hfc_pos) hlow
  have hM_pos : 0 < M := lt_of_lt_of_le hfX_pos hhigh
  have hlog_low : Real.logb 2 ((p.weights c : ℝ) * fc) ≤ Real.logb 2 fX :=
    (Real.logb_le_logb one_lt_two (mul_pos hwc_pos hfc_pos) hfX_pos).mpr hlow
  have hlog_high : Real.logb 2 fX ≤ Real.logb 2 M :=
    (Real.logb_le_logb one_lt_two hfX_pos hM_pos).mpr hhigh
  have habs_log : |Real.logb 2 fX| ≤
      |Real.logb 2 (p.weights c : ℝ)| + |Real.logb 2 M| + |Real.logb 2 fc| := by
    rw [Real.logb_mul hwc_pos.ne' hfc_pos.ne'] at hlog_low
    have h1 := le_abs_self (Real.logb 2 (p.weights c : ℝ))
    have h2 := neg_abs_le (Real.logb 2 (p.weights c : ℝ))
    have h3 := le_abs_self (Real.logb 2 fc)
    have h4 := neg_abs_le (Real.logb 2 fc)
    have h5 := le_abs_self (Real.logb 2 M)
    have h6 := neg_abs_le (Real.logb 2 M)
    rcases abs_cases (Real.logb 2 fX) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hfc_pos]
  nlinarith [mul_le_mul_of_nonneg_left habs_log hfc_pos.le]

/-- When all positive-weight components have positive-definite covariance matrices, the mixture
differential-entropy integrand $x \mapsto p_X(x) \log_2 p_X(x)$ is Lebesgue integrable. -/
theorem integrable_multivariateGaussianMixturePDFReal_mul_logb
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, 0 < p.weights c → (R c).PosDef) :
    Integrable (fun x ↦
      multivariateGaussianMixturePDFReal p μ R x *
        Real.logb 2 (multivariateGaussianMixturePDFReal p μ R x)) volume := by
  have hterm (c : κ) : Integrable (fun x ↦
      (p.weights c : ℝ) * (multivariateGaussianPDFReal (μ c) (R c) x *
        Real.logb 2 (multivariateGaussianMixturePDFReal p μ R x))) volume := by
    rcases (p.nonneg c).eq_or_lt with hc0 | hc_pos
    · have h0 : (p.weights c : ℝ) = 0 := by exact_mod_cast hc0.symm
      simp [h0]
    · exact (integrable_multivariateGaussianPDFReal_mul_logb_mixture p μ hc_pos
        (hR c hc_pos)).const_mul _
  have hrew : (fun x ↦
      multivariateGaussianMixturePDFReal p μ R x *
        Real.logb 2 (multivariateGaussianMixturePDFReal p μ R x)) =
      fun x ↦ ∑ c : κ, (p.weights c : ℝ) * (multivariateGaussianPDFReal (μ c) (R c) x *
        Real.logb 2 (multivariateGaussianMixturePDFReal p μ R x)) := funext fun x ↦ by
    rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef hR, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ mul_assoc _ _ _
  rw [hrew]; exact integrable_finsetSum Finset.univ fun c _ ↦ hterm c

/-- Entropy decomposition for Gaussian-mixture sources:
$h(X) = h(X \mid C) + I(X; C)$ when all component covariances are positive definite. -/
theorem mixtureDiffEntropyBits_eq_cond_add_mutualInfo
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) :
    mixtureDiffEntropyBits p μ R =
      condDiffEntropyBits p R + mixtureComponentMutualInfoBits p μ R := by
  have hR' : ∀ c, 0 < p.weights c → (R c).PosDef := fun c _ ↦ hR c
  have hterm (c : κ) :
      (p.weights c : ℝ) * (∫ x, multivariateGaussianPDFReal (μ c) (R c) x *
        Real.logb 2 (multivariateGaussianPDFReal (μ c) (R c) x /
          multivariateGaussianMixturePDFReal p μ R x)) =
        -(p.weights c : ℝ) * componentDiffEntropyBits (R c) -
          ∫ x, (p.weights c : ℝ) * (multivariateGaussianPDFReal (μ c) (R c) x *
            Real.logb 2 (multivariateGaussianMixturePDFReal p μ R x)) := by
    rcases (p.nonneg c).eq_or_lt with hc0 | hc_pos
    · have h0 : (p.weights c : ℝ) = 0 := by exact_mod_cast hc0.symm
      simp [h0]
    · obtain ⟨hint_c, hval_c⟩ :=
        integrable_and_neg_integral_multivariateGaussianPDFReal_mul_logb (μ c) (hR c)
      have hval_c' : ∫ x, multivariateGaussianPDFReal (μ c) (R c) x *
          Real.logb 2 (multivariateGaussianPDFReal (μ c) (R c) x) =
          -componentDiffEntropyBits (R c) := by linarith
      have hint_mix := integrable_multivariateGaussianPDFReal_mul_logb_mixture p μ hc_pos (hR c)
      have hdiv : (fun x ↦ multivariateGaussianPDFReal (μ c) (R c) x *
          Real.logb 2 (multivariateGaussianPDFReal (μ c) (R c) x /
            multivariateGaussianMixturePDFReal p μ R x)) =
          fun x ↦ multivariateGaussianPDFReal (μ c) (R c) x *
            Real.logb 2 (multivariateGaussianPDFReal (μ c) (R c) x) -
            multivariateGaussianPDFReal (μ c) (R c) x *
              Real.logb 2 (multivariateGaussianMixturePDFReal p μ R x) := funext fun x ↦ by
        have hfc_pos : 0 < multivariateGaussianPDFReal (μ c) (R c) x :=
          multivariateGaussianPDFReal_pos (hR c).det_pos (μ c) x
        have hfX_pos : 0 < multivariateGaussianMixturePDFReal p μ R x :=
          multivariateGaussianMixturePDFReal_pos ⟨c, hc_pos, hR c⟩ x
        rw [Real.logb_div hfc_pos.ne' hfX_pos.ne', mul_sub]
      rw [hdiv, integral_sub hint_c hint_mix, hval_c', mul_sub, ← integral_const_mul]; ring
  have hsum_mix :
      (∑ c : κ, ∫ x, (p.weights c : ℝ) * (multivariateGaussianPDFReal (μ c) (R c) x *
        Real.logb 2 (multivariateGaussianMixturePDFReal p μ R x))) =
        -mixtureDiffEntropyBits p μ R := by
    rw [← integral_finsetSum Finset.univ fun c _ ↦ by
      rcases (p.nonneg c).eq_or_lt with hc0 | hc_pos
      · have h0 : (p.weights c : ℝ) = 0 := by exact_mod_cast hc0.symm
        simp [h0]
      · exact (integrable_multivariateGaussianPDFReal_mul_logb_mixture p μ hc_pos
          (hR c)).const_mul _]
    rw [mixtureDiffEntropyBits_def, neg_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef hR', Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ (mul_assoc _ _ _).symm
  rw [mixtureComponentMutualInfoBits_def]; simp_rw [hterm]
  rw [Finset.sum_sub_distrib, hsum_mix, condDiffEntropyBits_eq_sum]
  have hcond_neg : (∑ c : κ, -(p.weights c : ℝ) * componentDiffEntropyBits (R c)) =
      -∑ c : κ, (p.weights c : ℝ) * componentDiffEntropyBits (R c) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hcond_neg]; ring

/-- Expression of the mixture-component mutual information $I(X; C)$ in bits as the prior-weighted
average of the Kullback–Leibler divergences $D_{\mathrm{KL}}(\mathcal{N}(\mu_c, R_c) \,\|\, p_X)$
divided by $\ln 2$. -/
theorem mixtureComponentMutualInfoBits_eq_sum_klDiv
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) :
    mixtureComponentMutualInfoBits p μ R =
      (Real.log 2)⁻¹ * ∑ c : κ, (p.weights c : ℝ) *
        (klDiv (multivariateGaussian (μ c) (R c))
          (multivariateGaussianMixtureMeasure p μ R)).toReal := by
  have hR' : ∀ c, 0 < p.weights c → (R c).PosDef := fun c _ ↦ hR c
  rw [mixtureComponentMutualInfoBits_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rcases (p.nonneg c).eq_or_lt with hc0 | hc_pos
  · have h0 : (p.weights c : ℝ) = 0 := by exact_mod_cast hc0.symm
    simp [h0]
  · let Pc := multivariateGaussian (μ c) (R c)
    let Q := multivariateGaussianMixtureMeasure p μ R
    have hPc_ac : Pc ≪ volume := multivariateGaussian_absolutelyContinuous_volume (μ c) (hR c)
    have hQ_ac : Q ≪ volume := by
      dsimp only [Q]; rw [multivariateGaussianMixtureMeasure_eq_withDensity hR']
      exact withDensity_absolutelyContinuous _ _
    have hvol_ac_Q : volume ≪ Q := by
      dsimp only [Q]; rw [multivariateGaussianMixtureMeasure_eq_withDensity hR',
        funext (multivariateGaussianMixturePDF_eq_ofReal p μ R)]
      exact absolutelyContinuous_withDensity_ofReal
        (measurable_multivariateGaussianMixturePDFReal p μ R).aemeasurable
        (ae_of_all _ (multivariateGaussianMixturePDFReal_pos ⟨c, hc_pos, hR c⟩))
    have hPc_ac_Q : Pc ≪ Q := hPc_ac.trans hvol_ac_Q
    have hllr_vol : llr Pc Q =ᵐ[volume] fun x ↦
        Real.log (multivariateGaussianPDFReal (μ c) (R c) x /
          multivariateGaussianMixturePDFReal p μ R x) := by
      filter_upwards [hvol_ac_Q.ae_le (Measure.rnDeriv_eq_div hPc_ac hQ_ac),
        rnDeriv_multivariateGaussian (hR c) (μ c),
        rnDeriv_multivariateGaussianMixtureMeasure p μ R] with x hdiv h₁ h₂
      rw [llr, hdiv, h₁, h₂, ENNReal.toReal_div, toReal_multivariateGaussianPDF,
        toReal_multivariateGaussianMixturePDF]
    have hkl : (klDiv Pc Q).toReal =
        ∫ x, multivariateGaussianPDFReal (μ c) (R c) x *
          Real.log (multivariateGaussianPDFReal (μ c) (R c) x /
            multivariateGaussianMixturePDFReal p μ R x) := by
      rw [toReal_klDiv_of_measure_eq hPc_ac_Q (by simp [Pc, Q]),
        integral_congr_ae (hPc_ac.ae_le hllr_vol)]
      dsimp only [Pc]; rw [multivariateGaussian_eq_withDensity (hR c),
        integral_withDensity_eq_integral_toReal_smul
          (measurable_multivariateGaussianPDF (μ c) (R c))
          (ae_of_all _ fun _ ↦ multivariateGaussianPDF_lt_top _ _ _)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [toReal_multivariateGaussianPDF, smul_eq_mul]
    have hlogb : ∫ x, multivariateGaussianPDFReal (μ c) (R c) x *
        Real.logb 2 (multivariateGaussianPDFReal (μ c) (R c) x /
          multivariateGaussianMixturePDFReal p μ R x) =
        (Real.log 2)⁻¹ * (klDiv Pc Q).toReal := by
      rw [hkl, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [Real.logb]; ring
    rw [hlogb]; ring

/-- Nonnegativity of the component-observation mutual information $I(X; C) \ge 0$. -/
theorem mixtureComponentMutualInfoBits_nonneg
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) :
    0 ≤ mixtureComponentMutualInfoBits p μ R := by
  rw [mixtureComponentMutualInfoBits_eq_sum_klDiv p μ hR]
  refine mul_nonneg (inv_nonneg.mpr (Real.log_pos one_lt_two).le) ?_
  exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg

/-- Upper bound $I(X; C) \le H(C)$ on the mixture-component mutual information by the discrete
component prior entropy. -/
theorem mixtureComponentMutualInfoBits_le_priorEntropyBits
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) :
    mixtureComponentMutualInfoBits p μ R ≤ priorEntropyBits p := by
  rw [mixtureComponentMutualInfoBits_def, priorEntropyBits_def]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rcases (p.nonneg c).eq_or_lt with hc0 | hc_pos
  · have h0 : (p.weights c : ℝ) = 0 := by exact_mod_cast hc0.symm
    simp [h0]
  · have hwc_pos : (0 : ℝ) < p.weights c := by exact_mod_cast hc_pos
    have hfc_pdf := isProbabilityDensity_multivariateGaussianPDFReal (μ c) (hR c)
    obtain ⟨hint_c, -⟩ :=
      integrable_and_neg_integral_multivariateGaussianPDFReal_mul_logb (μ c) (hR c)
    have hint_mix := integrable_multivariateGaussianPDFReal_mul_logb_mixture p μ hc_pos (hR c)
    have hint_div : Integrable (fun x ↦ multivariateGaussianPDFReal (μ c) (R c) x *
        Real.logb 2 (multivariateGaussianPDFReal (μ c) (R c) x /
          multivariateGaussianMixturePDFReal p μ R x)) volume := by
      refine (hint_c.sub hint_mix).congr (ae_of_all _ fun x ↦ ?_)
      have hfc_pos : 0 < multivariateGaussianPDFReal (μ c) (R c) x :=
        multivariateGaussianPDFReal_pos (hR c).det_pos (μ c) x
      have hfX_pos : 0 < multivariateGaussianMixturePDFReal p μ R x :=
        multivariateGaussianMixturePDFReal_pos ⟨c, hc_pos, hR c⟩ x
      dsimp only [Pi.sub_apply]; rw [← mul_sub, ← Real.logb_div hfc_pos.ne' hfX_pos.ne']
    have hint_le : ∫ x, multivariateGaussianPDFReal (μ c) (R c) x *
        Real.logb 2 (multivariateGaussianPDFReal (μ c) (R c) x /
          multivariateGaussianMixturePDFReal p μ R x) ≤
        ∫ x, multivariateGaussianPDFReal (μ c) (R c) x * (-Real.logb 2 (p.weights c : ℝ)) := by
      refine integral_mono hint_div (hfc_pdf.integrable.mul_const _) fun x ↦ ?_
      set fc := multivariateGaussianPDFReal (μ c) (R c) x
      set fX := multivariateGaussianMixturePDFReal p μ R x
      have hfc_pos : 0 < fc := multivariateGaussianPDFReal_pos (hR c).det_pos (μ c) x
      have hlow : (p.weights c : ℝ) * fc ≤ fX :=
        mul_multivariateGaussianPDFReal_le_mixture p μ (hR c) x
      have hfX_pos : 0 < fX := lt_of_lt_of_le (mul_pos hwc_pos hfc_pos) hlow
      have hquot : fc / fX ≤ (p.weights c : ℝ)⁻¹ := by
        rw [div_le_iff₀ hfX_pos]
        calc fc = (p.weights c : ℝ)⁻¹ * ((p.weights c : ℝ) * fc) := by
              rw [inv_mul_cancel_left₀ hwc_pos.ne']
          _ ≤ (p.weights c : ℝ)⁻¹ * fX :=
              mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hwc_pos.le)
      have hlog_le : Real.logb 2 (fc / fX) ≤ -Real.logb 2 (p.weights c : ℝ) := by
        rw [← Real.logb_inv]
        exact (Real.logb_le_logb one_lt_two (div_pos hfc_pos hfX_pos)
          (inv_pos.mpr hwc_pos)).mpr hquot
      exact mul_le_mul_of_nonneg_left hlog_le hfc_pos.le
    rw [integral_mul_const, hfc_pdf.integral_eq_one, one_mul] at hint_le
    nlinarith [mul_le_mul_of_nonneg_left hint_le hwc_pos.le]

/-- Gaussian-mixture differential-entropy sandwich: $h(X \mid C) \le h(X) \le h(X \mid C) +
H(C)$ when all component
covariances are positive definite. -/
theorem condDiffEntropyBits_le_mixtureDiffEntropyBits_and_le_add_priorEntropyBits
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) :
    condDiffEntropyBits p R ≤ mixtureDiffEntropyBits p μ R ∧
      mixtureDiffEntropyBits p μ R ≤ condDiffEntropyBits p R + priorEntropyBits p := by
  have hdecomp := mixtureDiffEntropyBits_eq_cond_add_mutualInfo p μ hR
  have hnn := mixtureComponentMutualInfoBits_nonneg p μ hR
  have hle := mixtureComponentMutualInfoBits_le_priorEntropyBits p μ hR
  exact ⟨by linarith, by linarith⟩

/-- Canonical bridge identifying the Lebesgue differential entropy
`multivariateDiffEntropy (multivariateGaussianMixtureMeasure p μ R)` (in nats) with
`Real.log 2 * mixtureDiffEntropyBits p μ R`. -/
theorem multivariateDiffEntropy_multivariateGaussianMixtureMeasure
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, 0 < p.weights c → (R c).PosDef) :
    multivariateDiffEntropy (multivariateGaussianMixtureMeasure p μ R) =
      ((Real.log 2 * mixtureDiffEntropyBits p μ R : ℝ) : EReal) := by
  let Q := multivariateGaussianMixtureMeasure p μ R
  have hQ_ac : Q ≪ volume := by
    dsimp only [Q]; rw [multivariateGaussianMixtureMeasure_eq_withDensity hR]
    exact withDensity_absolutelyContinuous _ _
  have hae : (fun x ↦ (Q.rnDeriv volume x).toReal * Real.log (Q.rnDeriv volume x).toReal) =ᵐ[
      volume]
      fun x ↦ Real.log 2 * (multivariateGaussianMixturePDFReal p μ R x *
        Real.logb 2 (multivariateGaussianMixturePDFReal p μ R x)) := by
    filter_upwards [rnDeriv_multivariateGaussianMixtureMeasure p μ R] with x hx
    rw [hx, toReal_multivariateGaussianMixturePDF, Real.logb]
    field_simp [(Real.log_pos one_lt_two).ne']
  have hint_logb := integrable_multivariateGaussianMixturePDFReal_mul_logb p μ hR
  have hrn_int : Integrable (fun x ↦
      (Q.rnDeriv volume x).toReal * Real.log (Q.rnDeriv volume x).toReal) volume :=
    (hint_logb.const_mul (Real.log 2)).congr hae.symm
  have hboltz := TauCeti.boltzmannEntropy_of_integrable hQ_ac hrn_int
  rw [integral_congr_ae hae, integral_const_mul] at hboltz
  rw [multivariateDiffEntropy_def, relDiffEntropy_def, hboltz, mixtureDiffEntropyBits_def]
  norm_cast; ring

/-- Canonical bridge identifying `mutualInfo (augmentedSourceMeasure p μ R)` (in nats) with
`ENNReal.ofReal (Real.log 2 * mixtureComponentMutualInfoBits p μ R)`. -/
theorem mutualInfo_augmentedSourceMeasure [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) :
    mutualInfo (augmentedSourceMeasure p μ R) =
      ENNReal.ofReal (Real.log 2 * mixtureComponentMutualInfoBits p μ R) := by
  have hR' : ∀ c, 0 < p.weights c → (R c).PosDef := fun c _ ↦ hR c
  let κSrc : Kernel κ (EuclideanSpace ℝ ι) :=
    Kernel.ofFunOfCountable fun c ↦ multivariateGaussian (μ c) (R c)
  have _ : IsMarkovKernel κSrc :=
    ⟨fun c ↦ by change IsProbabilityMeasure (multivariateGaussian (μ c) (R c)); infer_instance⟩
  let P := augmentedSourceMeasure p μ R
  let Q := multivariateGaussianMixtureMeasure p μ R
  have hP_eq : P = (categoricalMeasure p) ⊗ₘ κSrc := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.compProd_apply hs, augmentedSourceMeasure_apply p μ R hs, categoricalMeasure_def,
      ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hs)]
    rfl
  have hprod_eq : P.fst.prod P.snd = (categoricalMeasure p) ⊗ₘ Kernel.const κ Q := by
    rw [fst_augmentedSourceMeasure, snd_augmentedSourceMeasure, Measure.compProd_const]
  have hkl : mutualInfo P =
      ∑ c : κ, (p.weights c : ℝ≥0∞) * klDiv (multivariateGaussian (μ c) (R c)) Q := by
    have hm_kl : Measurable fun c ↦ klDiv (κSrc c) (Kernel.const κ Q c) :=
      Kernel.measurable_klDiv (κ := κSrc) (η := Kernel.const κ Q)
    rw [mutualInfo_def, hprod_eq, hP_eq, TauCeti.klDiv_compProd_right, categoricalMeasure_def,
      ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ hm_kl]
    rfl
  have hkl_fin : ∀ c : κ, 0 < p.weights c →
      klDiv (multivariateGaussian (μ c) (R c)) Q ≠ ∞ := fun c hc_pos ↦ by
    let Pc := multivariateGaussian (μ c) (R c)
    have hPc_ac : Pc ≪ volume := multivariateGaussian_absolutelyContinuous_volume (μ c) (hR c)
    have hQ_ac : Q ≪ volume := by
      dsimp only [Q]; rw [multivariateGaussianMixtureMeasure_eq_withDensity hR']
      exact withDensity_absolutelyContinuous _ _
    have hvol_ac_Q : volume ≪ Q := by
      dsimp only [Q]; rw [multivariateGaussianMixtureMeasure_eq_withDensity hR',
        funext (multivariateGaussianMixturePDF_eq_ofReal p μ R)]
      exact absolutelyContinuous_withDensity_ofReal
        (measurable_multivariateGaussianMixturePDFReal p μ R).aemeasurable
        (ae_of_all _ (multivariateGaussianMixturePDFReal_pos ⟨c, hc_pos, hR c⟩))
    have hPc_ac_Q : Pc ≪ Q := hPc_ac.trans hvol_ac_Q
    have hllr_vol : llr Pc Q =ᵐ[volume] fun x ↦
        Real.log (multivariateGaussianPDFReal (μ c) (R c) x /
          multivariateGaussianMixturePDFReal p μ R x) := by
      filter_upwards [hvol_ac_Q.ae_le (Measure.rnDeriv_eq_div hPc_ac hQ_ac),
        rnDeriv_multivariateGaussian (hR c) (μ c),
        rnDeriv_multivariateGaussianMixtureMeasure p μ R] with x hdiv h₁ h₂
      rw [llr, hdiv, h₁, h₂, ENNReal.toReal_div, toReal_multivariateGaussianPDF,
        toReal_multivariateGaussianMixturePDF]
    obtain ⟨hint_c, -⟩ :=
      integrable_and_neg_integral_multivariateGaussianPDFReal_mul_logb (μ c) (hR c)
    have hint_mix := integrable_multivariateGaussianPDFReal_mul_logb_mixture p μ hc_pos (hR c)
    have hint_div : Integrable (fun x ↦ multivariateGaussianPDFReal (μ c) (R c) x *
        Real.log (multivariateGaussianPDFReal (μ c) (R c) x /
          multivariateGaussianMixturePDFReal p μ R x)) volume := by
      refine ((hint_c.sub hint_mix).const_mul (Real.log 2)).congr (ae_of_all _ fun x ↦ ?_)
      have hfc_pos : 0 < multivariateGaussianPDFReal (μ c) (R c) x :=
        multivariateGaussianPDFReal_pos (hR c).det_pos (μ c) x
      have hfX_pos : 0 < multivariateGaussianMixturePDFReal p μ R x :=
        multivariateGaussianMixturePDFReal_pos ⟨c, hc_pos, hR c⟩ x
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, ← Real.logb_div hfc_pos.ne' hfX_pos.ne', Real.logb]
      field_simp [(Real.log_pos one_lt_two).ne']
    have hint_llr : Integrable (llr Pc Q) Pc := by
      have hwd : Pc = volume.withDensity (multivariateGaussianPDF (μ c) (R c)) :=
        multivariateGaussian_eq_withDensity (hR c) (μ c)
      have hint_wd :
          Integrable (llr Pc Q) (volume.withDensity (multivariateGaussianPDF (μ c) (R c))) := by
        rw [integrable_withDensity_iff (measurable_multivariateGaussianPDF (μ c) (R c))
          (ae_of_all _ fun x ↦ multivariateGaussianPDF_lt_top (μ c) (R c) x)]
        refine hint_div.congr ?_
        filter_upwards [hllr_vol] with x hx
        rw [hx, toReal_multivariateGaussianPDF, mul_comm]
      exact hwd ▸ hint_wd
    exact klDiv_ne_top hPc_ac_Q hint_llr
  rw [hkl, mixtureComponentMutualInfoBits_eq_sum_klDiv p μ hR]
  have hterm_eq : ∀ c : κ,
      (p.weights c : ℝ≥0∞) * klDiv (multivariateGaussian (μ c) (R c)) Q =
        ENNReal.ofReal ((p.weights c : ℝ) *
          (klDiv (multivariateGaussian (μ c) (R c)) Q).toReal) := fun c ↦ by
    rcases (p.nonneg c).eq_or_lt with hc0 | hc_pos
    · have h0 : p.weights c = 0 := hc0.symm
      simp [h0]
    · nth_rw 1 [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_toReal (hkl_fin c hc_pos)]
      rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  simp_rw [hterm_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _)
    ENNReal.toReal_nonneg]
  dsimp only [Q]
  congr 1; field_simp [(Real.log_pos one_lt_two).ne']

end EntropySandwich

end Papers.arxiv_2605_15507
