module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.MarginalStability
public import PaperLib.Statistics.Asymptotic.DeltaMethod
public import PaperLib.Probability.Concentration.GaussianCovariance
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Asymptotic Normality and Exact Rate

This module formalizes the Gaussian scale norm moment bounds (`lem:gauss-scale`), Borel
measurability of the entropic OT solution maps, and the central limit theorem and exact
`O_P(\sqrt{T/n})` / `\Theta_P(\sqrt{T/n})` rate for the entropic graphical OT estimator
(`thm:clt`, `eq:clt`, `eq:rate`) from Section 4.2 and Appendix A.5 of
*Graphical Modeling from Marginal Information via Optimal Transport* (`arXiv:2610.40070v1`).
The Wishart asymptotic covariance operator specialization appears in `AsymptoticWishart`.

## Main declarations

* `measurable_jointSolMap`, `measurable_marginalSolMap`, `measurable_graphSolMap`: Borel
  measurability of the entropic OT solution maps.
* `gaussScale_norm_bounds`: dimension-free first-moment norm bounds
  `\sqrt{(2/\pi) \mathrm{tr}(K)} \le \mathbb{E}\|Z\| \le \sqrt{\mathrm{tr}(K)}` (`lem:gauss-scale`).
* `graphSolMap_clt`, `trace_covarianceOperator_clt_bounds`, `graphSolMap_rate`: delta-method
  CLT, asymptotic variance trace comparison, and exact rate in probability
  (`thm:clt`, `eq:clt`, `eq:rate`).

## Source correspondence

* Section 4.2 (`multimargins_main.tex:468-486`): `thm:clt`, `eq:clt`, `eq:rate`.
* Appendix A.5 (`appendix.tex:520-546, 573-598`): `lem:gauss-scale`, proof of `thm:clt`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_40070

open Matrix Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace MatrixOrder ENNReal NNReal Papers.arxiv_2610_40070

public section

/-! ### Borel Measurability of Solution Maps -/

/-- Scoped Borel `MeasurableSpace` instance on symmetric matrices `SymMat n`. -/
noncomputable scoped instance instMeasurableSpaceSymMat
    (n : Type*) [Fintype n] : MeasurableSpace (SymMat n) :=
  borel (SymMat n)

/-- Scoped `BorelSpace` instance on symmetric matrices `SymMat n`. -/
scoped instance instBorelSpaceSymMat
    (n : Type*) [Fintype n] : BorelSpace (SymMat n) := ⟨rfl⟩

/-- Scoped Borel `MeasurableSpace` instance on graph weight tuples `WeightTuple p d`. -/
noncomputable scoped instance instMeasurableSpaceWeightTuple
    (p d : ℕ) : MeasurableSpace (WeightTuple p d) :=
  borel (WeightTuple p d)

/-- Scoped `BorelSpace` instance on graph weight tuples `WeightTuple p d`. -/
scoped instance instBorelSpaceWeightTuple
    (p d : ℕ) : BorelSpace (WeightTuple p d) := ⟨rfl⟩

private lemma measurable_of_continuousOn_open_zero_compl {E F : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [Zero F]
    {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf_cont : ContinuousOn f U) (hf_zero : ∀ x ∉ U, f x = 0) :
    Measurable f := by
  refine measurable_of_isOpen fun s hs ↦ ?_
  have hsplit : f ⁻¹' s = (U ∩ f ⁻¹' s) ∪ (Uᶜ ∩ f ⁻¹' s) := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hopen : IsOpen (U ∩ f ⁻¹' s) := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hxU, hxs⟩
      have hca : ContinuousAt f x := (hf_cont x hxU).continuousAt (hU.mem_nhds hxU)
      exact Filter.inter_mem (hU.mem_nhds hxU) (hca.preimage_mem_nhds (hs.mem_nhds hxs))
    exact hopen.measurableSet
  · by_cases h0 : (0 : F) ∈ s
    · have heq : Uᶜ ∩ f ⁻¹' s = Uᶜ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, and_iff_left_iff_imp]
        intro hxU
        simpa [hf_zero x hxU] using h0
      rw [heq]
      exact hU.measurableSet.compl
    · have heq : Uᶜ ∩ f ⁻¹' s = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hxU hfx
        rw [hf_zero x hxU] at hfx
        exact h0 hfx
      rw [heq]
      exact MeasurableSet.empty

/-- Borel measurability of `jointSolMap p d ε` on `SymTuple p d × WeightTuple p d`. -/
theorem measurable_jointSolMap {p d : ℕ} {ε : ℝ} :
    Measurable (jointSolMap p d ε) := by
  by_cases hε : 0 < ε
  · refine measurable_of_continuousOn_open_zero_compl
      ((isOpen_posDefDomain p d).prod isOpen_univ)
      (contDiffOn_jointSolMap hε).continuousOn fun x hx ↦ ?_
    refine jointSolMap_of_not ?_
    rintro ⟨-, hS⟩
    exact hx ⟨hS, trivial⟩
  · have h0 : jointSolMap p d ε = fun _ ↦ 0 :=
      funext fun x ↦ jointSolMap_of_not fun ⟨h, _⟩ ↦ hε h
    rw [h0]
    exact measurable_const

/-- Borel measurability of `S ↦ jointSolMap p d ε (S, w)` for fixed weights `w`. -/
theorem measurable_marginalSolMap {p d : ℕ} (w : WeightTuple p d) {ε : ℝ} :
    Measurable (fun S ↦ jointSolMap p d ε (S, w)) :=
  measurable_jointSolMap.comp (measurable_id.prodMk measurable_const)

/-- Borel measurability of `graphSolMap G d ε` on `SymTuple p d`. -/
theorem measurable_graphSolMap {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) {ε : ℝ} :
    Measurable (graphSolMap G d ε) := by
  have heq : graphSolMap G d ε = fun S ↦ jointSolMap p d ε (S, defaultGraphWeights G d) :=
    funext (graphSolMap_def G d ε)
  rw [heq]
  exact measurable_marginalSolMap (defaultGraphWeights G d)

/-! ### Gaussian Scale Norm Bounds (`lem:gauss-scale`) -/

private lemma covarianceOperator_inner_of_mean_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsGaussian μ] (hμ0 : μ[id] = 0) (u v : E) :
    ⟪covarianceOperator μ u, v⟫ = covarianceBilin μ u v := by
  rw [covarianceBilin_apply IsGaussian.memLp_two_id u v, hμ0]
  simp_rw [sub_zero]
  exact covarianceOperator_inner IsGaussian.memLp_two_id u v

/-- **Gaussian scale norm bounds** (`lem:gauss-scale`, `appendix.tex:520-546`): for any centered
Gaussian random vector `Z ~ N(0, K)` taking values in a finite-dimensional real inner-product
space `E`,
`\sqrt{(2/\pi) \mathrm{tr}(K)} \le \mathbb{E}\|Z\| \le \sqrt{\mathrm{tr}(K)}`. -/
theorem gaussScale_norm_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure E} [IsGaussian μ] (hμ0 : μ[id] = 0)
    {Z : Ω → E} (hZ : HasLaw Z μ P) :
    Real.sqrt ((2 / Real.pi) * LinearMap.trace ℝ E (covarianceOperator μ).toLinearMap) ≤
        ∫ ω, ‖Z ω‖ ∂P ∧
      ∫ ω, ‖Z ω‖ ∂P ≤ Real.sqrt (LinearMap.trace ℝ E (covarianceOperator μ).toLinearMap) := by
  let n : ℕ := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin n) ℝ E := stdOrthonormalBasis ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr
  let eCLM : E →L[ℝ] EuclideanSpace ℝ (Fin n) := e.toLinearIsometry.toContinuousLinearMap
  let K : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis (covarianceOperator μ).toLinearMap
  have hK : K.PosSemidef :=
    (LinearMap.posSemidef_toMatrix_iff b).mpr ProbabilityTheory.isPositive_covarianceOperator
  have hK_tr : K.trace = LinearMap.trace ℝ E (covarianceOperator μ).toLinearMap :=
    (LinearMap.trace_eq_matrix_trace ℝ b.toBasis (covarianceOperator μ).toLinearMap).symm
  have he_adj (x : EuclideanSpace ℝ (Fin n)) : eCLM.adjoint x = e.symm x := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, e z⟫ = ⟪e.symm x, z⟫
    rw [← e.inner_map_map (e.symm x) z, e.apply_symm_apply]
  have hmap : μ.map eCLM = multivariateGaussian 0 K := by
    refine ProbabilityTheory.IsGaussian.ext ?_ ?_
    · rw [integral_id_multivariateGaussian']
      change ∫ x, x ∂(μ.map eCLM) = 0
      rw [eCLM.integral_id_map IsGaussian.integrable_id]
      change eCLM (∫ x, id x ∂μ) = 0
      rw [hμ0, map_zero]
    · ext x y
      have hcov_map : covarianceBilin (μ.map eCLM) x y =
          covarianceBilin μ (eCLM.adjoint x) (eCLM.adjoint y) :=
        covarianceBilin_map IsGaussian.memLp_two_id eCLM x y
      rw [hcov_map, he_adj x, he_adj y,
        ← covarianceOperator_inner_of_mean_zero hμ0, covarianceBilin_multivariateGaussian hK]
      have hx : e.symm x = ∑ i : Fin n, x.ofLp i • b i := (b.sum_repr_symm x).symm
      have hy : e.symm y = ∑ j : Fin n, y.ofLp j • b j := (b.sum_repr_symm y).symm
      have hsym : ⟪covarianceOperator μ (e.symm x), e.symm y⟫ =
          ⟪e.symm x, covarianceOperator μ (e.symm y)⟫ :=
        (ProbabilityTheory.isPositive_covarianceOperator (μ := μ)).isSymmetric
          (e.symm x) (e.symm y)
      rw [hsym, hx, hy, map_sum, sum_inner]
      simp_rw [map_smul, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hKij : ⟪b i, covarianceOperator μ (b j)⟫ = K i j := by
        simp only [K, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          ContinuousLinearMap.coe_coe, b.coe_toBasis_repr_apply, b.repr_apply_apply]
      rw [hKij]
      ring
  have hZ' : HasLaw (eCLM ∘ Z) (multivariateGaussian 0 K) P := by
    refine ⟨eCLM.measurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable eCLM.measurable.aemeasurable hZ.aemeasurable,
      hZ.map_eq, hmap]
  have hint_eq : ∫ ω, ‖Z ω‖ ∂P = ∫ ω, ‖(eCLM ∘ Z) ω‖ ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change ‖Z ω‖ = ‖e (Z ω)‖
    exact (e.norm_map (Z ω)).symm
  rw [hint_eq, ← hK_tr]
  exact ⟨sqrt_two_div_pi_mul_trace_le_integral_norm_multivariateGaussian hK hZ',
    integral_norm_multivariateGaussian_le_sqrt_trace hK hZ'⟩

/-! ### Central Limit Theorem and Exact Rate (`thm:clt`, `eq:clt`, `eq:rate`) -/

private lemma nullSingletonClass_of_isGaussian_covarianceOperator_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsGaussian μ] (hμ0 : μ[id] = 0) (hΓ : covarianceOperator μ ≠ 0) :
    NullSingletonClass μ := by
  refine IsGaussian.nullSingletonClass fun x hμx ↦ hΓ ?_
  have hx0 : x = 0 := by
    have hint : μ[id] = x := by rw [hμx]; simp
    exact hint.symm.trans hμ0
  subst hx0
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [covarianceOperator_inner IsGaussian.memLp_two_id u v, hμx,
    integral_dirac' (fun z : E ↦ ⟪u, z⟫ * ⟪v, z⟫) 0 (by fun_prop : Continuous _).stronglyMeasurable]
  simp

private lemma covarianceOperator_map_clm {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} [IsGaussian μ] (L : E →L[ℝ] F) :
    covarianceOperator (μ.map L) = L ∘L covarianceOperator μ ∘L L.adjoint := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [covarianceOperator_inner IsGaussian.memLp_two_id u v,
    integral_map L.measurable.aemeasurable (by fun_prop)]
  simp_rw [← L.adjoint_inner_left]
  rw [← covarianceOperator_inner IsGaussian.memLp_two_id (L.adjoint u) (L.adjoint v)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- **Central limit theorem for entropic graphical OT** (`thm:clt`, `eq:clt`,
`multimargins_main.tex:468-476`, `appendix.tex:573-587`). -/
theorem graphSolMap_clt {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (d : ℕ)
    {Sstar : SymTuple p d} {ε : ℝ} (hε : 0 < ε) (hSstar : Sstar ∈ SymTuple.posDefDomain p d)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Shat : ∀ n, Ω n → SymTuple p d} (hShat_meas : ∀ n, AEMeasurable (Shat n) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure (SymTuple p d)} [IsGaussian μ] (hμ0 : μ[id] = 0)
    {Y : Ω' → SymTuple p d} (hY : HasLaw Y μ P')
    (hdist : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (Shat n ω - Sstar))
      atTop Y P P') :
    let D := marginalDeriv (defaultGraphWeights G d) Sstar ε
    TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) •
          (graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar))
        atTop (fun ω' ↦ D (Y ω')) P P' ∧
      IsGaussian (P'.map (fun ω' ↦ D (Y ω'))) ∧
      (P'.map (fun ω' ↦ D (Y ω')))[id] = 0 ∧
      covarianceOperator (P'.map (fun ω' ↦ D (Y ω'))) =
        D ∘L covarianceOperator μ ∘L D.adjoint ∧
      Tendsto (fun n ↦ P n {ω | Shat n ω ∈ SymTuple.posDefDomain p d}) atTop (𝓝 1) := by
  intro D
  have ha : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hclt := MeasureTheory.tendstoInDistribution_smul_fderiv_of_hasFDerivAt ha hShat_meas
    (measurable_graphSolMap G d) (hasFDerivAt_graphSolMap G d hε hSstar) hdist
  have hmap_eq : P'.map (fun ω' ↦ D (Y ω')) = μ.map D := by
    change P'.map (D ∘ Y) = μ.map D
    rw [← AEMeasurable.map_map_of_aemeasurable D.measurable.aemeasurable hY.aemeasurable, hY.map_eq]
  have hgauss : IsGaussian (P'.map (fun ω' ↦ D (Y ω'))) := by
    rw [hmap_eq]; infer_instance
  have hmean : (P'.map (fun ω' ↦ D (Y ω')))[id] = 0 := by
    rw [hmap_eq]
    change ∫ x, x ∂(μ.map D) = 0
    rw [D.integral_id_map IsGaussian.integrable_id]
    change D (∫ x, id x ∂μ) = 0
    rw [hμ0, map_zero]
  have hcov : covarianceOperator (P'.map (fun ω' ↦ D (Y ω'))) =
      D ∘L covarianceOperator μ ∘L D.adjoint := by
    rw [hmap_eq, covarianceOperator_map_clm D]
  have hdom : Tendsto (fun n ↦ P n {ω | Shat n ω ∈ SymTuple.posDefDomain p d}) atTop (𝓝 1) := by
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_posDefDomain p d) Sstar hSstar
    have hcomp_zero :
        Tendsto (fun n ↦ P n {ω | Shat n ω ∉ SymTuple.posDefDomain p d}) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds ENNReal.zero_ne_top]
      intro η hη
      have hη_real_pos : 0 < (min η 1).toReal :=
        ENNReal.toReal_pos (lt_min hη zero_lt_one).ne'
          (lt_of_le_of_lt (min_le_right η 1) ENNReal.one_lt_top).ne
      obtain ⟨M, hM_pos, hev⟩ :=
        MeasureTheory.tendstoInDistribution_norm_tight hdist (half_pos hη_real_pos)
      have hle_half : ENNReal.ofReal ((min η 1).toReal / 2) < η := by
        have hlt1 :
            ENNReal.ofReal ((min η 1).toReal / 2) < ENNReal.ofReal (min η 1).toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hη_real_pos).mpr (half_lt_self hη_real_pos)
        rw [ENNReal.ofReal_toReal
          (lt_of_le_of_lt (min_le_right η 1) ENNReal.one_lt_top).ne] at hlt1
        exact hlt1.trans_le (min_le_left η 1)
      filter_upwards [hev, ha.eventually (eventually_gt_atTop (M / r))] with n hn han
      have hsub : {ω | Shat n ω ∉ SymTuple.posDefDomain p d} ⊆
          {ω | M < ‖Real.sqrt (n : ℝ) • (Shat n ω - Sstar)‖} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hle_dist : r ≤ ‖Shat n ω - Sstar‖ := by
          by_contra! hlt
          exact hω (hr_sub (by rwa [Metric.mem_ball, dist_eq_norm]))
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := (div_pos hM_pos hr_pos).trans han
        rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
        exact ((div_lt_iff₀ hr_pos).mp han).trans_le
          (mul_le_mul_of_nonneg_left hle_dist hsqrt_pos.le)
      rw [zero_tsub, zero_add, Set.mem_Icc]
      exact ⟨zero_le, ((measure_mono hsub).trans hn).trans hle_half.le⟩
    have hEq (n : ℕ) : P n {ω | Shat n ω ∈ SymTuple.posDefDomain p d} =
        1 - P n {ω | Shat n ω ∉ SymTuple.posDefDomain p d} := by
      have hnull : NullMeasurableSet {ω | Shat n ω ∈ SymTuple.posDefDomain p d} (P n) :=
        (hShat_meas n).nullMeasurable (isOpen_posDefDomain p d).measurableSet
      have hsum := measure_add_measure_compl₀ hnull
      rw [measure_univ] at hsum
      have hcompl : {ω | Shat n ω ∈ SymTuple.posDefDomain p d}ᶜ =
          {ω | Shat n ω ∉ SymTuple.posDefDomain p d} := rfl
      rw [hcompl] at hsum
      exact (ENNReal.sub_eq_of_eq_add (measure_ne_top (P n) _) hsum.symm).symm
    simp_rw [hEq]
    have htoReal : Tendsto (fun n ↦ (P n {ω | Shat n ω ∉ SymTuple.posDefDomain p d}).toReal)
        atTop (𝓝 0) := by
      simpa only [ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hcomp_zero
    have hsub1 : Tendsto (fun n ↦ 1 - (P n {ω | Shat n ω ∉ SymTuple.posDefDomain p d}).toReal)
        atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub htoReal
    have hofReal := ENNReal.tendsto_ofReal hsub1
    rw [ENNReal.ofReal_one] at hofReal
    refine hofReal.congr fun n ↦ ?_
    have hle1 : P n {ω | Shat n ω ∉ SymTuple.posDefDomain p d} ≤ 1 := prob_le_one
    rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (lt_of_le_of_lt hle1 ENNReal.one_lt_top).ne]
  exact ⟨hclt, hgauss, hmean, hcov, hdom⟩

private lemma posSemidef_trace_mul_nonneg_local {n : Type*} [Fintype n]
    {P Q : Matrix n n ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  classical
  have hmul : P * Q = P * (CFC.sqrt Q * (CFC.sqrt Q)ᵀ) := by rw [hQ.sqrt_mul_transpose_sqrt]
  rw [hmul, ← Matrix.mul_assoc, Matrix.trace_mul_comm (P * CFC.sqrt Q) (CFC.sqrt Q)ᵀ,
    ← Matrix.mul_assoc, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (hP.conjTranspose_mul_mul_same (CFC.sqrt Q)).trace_nonneg

private lemma trace_pos_of_posSemidef_ne_zero {n : Type*} [Fintype n]
    {K : Matrix n n ℝ} (hK : K.PosSemidef) (hKne : K ≠ 0) :
    0 < K.trace := by
  classical
  refine lt_of_le_of_ne hK.trace_nonneg (Ne.symm fun htr0 ↦ hKne ?_)
  have hsq : K = CFC.sqrt K * (CFC.sqrt K)ᵀ := hK.sqrt_mul_transpose_sqrt.symm
  have hfrob : frobNormSq (CFC.sqrt K) = K.trace := by
    rw [frobNormSq_def, frobInner_def, ← hsq]
  rw [htr0, frobNormSq_eq_zero_iff] at hfrob
  rw [hsq, hfrob, Matrix.zero_mul]

/-- Asymptotic covariance trace comparison `0 < \mathrm{tr}(\Gamma) \le T \le \|d\varphi\|^2
\mathrm{tr}(\Gamma)` (`thm:clt`, `eq:rate`, `appendix.tex:595-598`). -/
theorem trace_covarianceOperator_clt_bounds {p : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (d : ℕ) {Sstar : SymTuple p d} {ε : ℝ}
    (hε : 0 < ε) (hSstar : Sstar ∈ SymTuple.posDefDomain p d)
    {μ : Measure (SymTuple p d)} (hΓ_ne : covarianceOperator μ ≠ 0) :
    let D := marginalDeriv (defaultGraphWeights G d) Sstar ε
    let trΓ := LinearMap.trace ℝ (SymTuple p d) (covarianceOperator μ).toLinearMap
    let T := LinearMap.trace ℝ (SymMat (Fin p × Fin d))
      (D ∘L covarianceOperator μ ∘L D.adjoint).toLinearMap
    0 < trΓ ∧ trΓ ≤ T ∧ T ≤ ‖D‖ ^ 2 * trΓ ∧ 0 < T := by
  intro D trΓ T
  let m : ℕ := Module.finrank ℝ (SymTuple p d)
  let b : OrthonormalBasis (Fin m) ℝ (SymTuple p d) := stdOrthonormalBasis ℝ (SymTuple p d)
  let K : Matrix (Fin m) (Fin m) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis (covarianceOperator μ).toLinearMap
  let M : Matrix (Fin m) (Fin m) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis (D.adjoint ∘L D).toLinearMap
  have hK : K.PosSemidef :=
    (LinearMap.posSemidef_toMatrix_iff b).mpr ProbabilityTheory.isPositive_covarianceOperator
  have hK_ne : K ≠ 0 := by
    intro h0
    apply hΓ_ne
    ext1 x
    have hlin0 : (covarianceOperator μ).toLinearMap = 0 :=
      (LinearMap.toMatrix b.toBasis b.toBasis).injective (h0.trans (map_zero _).symm)
    exact congrArg (fun f : SymTuple p d →ₗ[ℝ] SymTuple p d ↦ f x) hlin0
  have htrΓ_eq : trΓ = K.trace :=
    LinearMap.trace_eq_matrix_trace ℝ b.toBasis (covarianceOperator μ).toLinearMap
  have htrΓ_pos : 0 < trΓ := by
    rw [htrΓ_eq]
    exact trace_pos_of_posSemidef_ne_zero hK hK_ne
  have hT_eq : T = (K * M).trace := by
    have hcomm : T = LinearMap.trace ℝ (SymTuple p d)
        ((covarianceOperator μ).toLinearMap ∘ₗ (D.adjoint ∘L D).toLinearMap) := by
      have hc := LinearMap.trace_comp_comm'
        D.toLinearMap ((covarianceOperator μ).toLinearMap ∘ₗ D.adjoint.toLinearMap)
      exact hc.symm
    rw [hcomm, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, LinearMap.toMatrix_comp _ b.toBasis]
  have hM_low : (M - 1).PosSemidef := by
    have hpos : ((D.adjoint ∘L D).toLinearMap - LinearMap.id).IsPositive := by
      refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
      · simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right,
          ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
      · simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply, LinearMap.id_apply, inner_sub_left,
          ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, RCLike.re_to_real,
          sub_nonneg]
        exact sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg (D x)])
          (norm_le_marginalDeriv (defaultGraphWeights G d) hε hSstar x)
    have hmat : M - 1 = LinearMap.toMatrix b.toBasis b.toBasis
        ((D.adjoint ∘L D).toLinearMap - LinearMap.id) := by
      rw [map_sub, LinearMap.toMatrix_id]
    rw [hmat]
    exact (LinearMap.posSemidef_toMatrix_iff b).mpr hpos
  have hM_up : (‖D‖ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - M).PosSemidef := by
    have hpos : (‖D‖ ^ 2 • LinearMap.id - (D.adjoint ∘L D).toLinearMap).IsPositive := by
      refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, inner_sub_left,
          inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, inner_sub_left,
          inner_smul_left, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
          RCLike.re_to_real, sub_nonneg]
        have hop : ‖D x‖ ≤ ‖D‖ * ‖x‖ := D.le_opNorm x
        calc ‖D x‖ ^ 2 ≤ (‖D‖ * ‖x‖) ^ 2 :=
              sq_le_sq'
                (by linarith [norm_nonneg (D x), mul_nonneg (norm_nonneg D) (norm_nonneg x)]) hop
          _ = ‖D‖ ^ 2 * ‖x‖ ^ 2 := by ring
    have hmat : ‖D‖ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - M =
        LinearMap.toMatrix b.toBasis b.toBasis
          (‖D‖ ^ 2 • LinearMap.id - (D.adjoint ∘L D).toLinearMap) := by
      rw [map_sub, map_smul, LinearMap.toMatrix_id]
    rw [hmat]
    exact (LinearMap.posSemidef_toMatrix_iff b).mpr hpos
  have hlow_tr : trΓ ≤ T := by
    have h0 := posSemidef_trace_mul_nonneg_local hK hM_low
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, sub_nonneg, ← htrΓ_eq, ← hT_eq] at h0
    exact h0
  have hup_tr : T ≤ ‖D‖ ^ 2 * trΓ := by
    have h0 := posSemidef_trace_mul_nonneg_local hK hM_up
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg, ← htrΓ_eq, ← hT_eq] at h0
    exact h0
  exact ⟨htrΓ_pos, hlow_tr, hup_tr, lt_of_lt_of_le htrΓ_pos hlow_tr⟩

/-- **Exact rate in probability and Gaussian norm moment bounds** (`thm:clt`, `eq:rate`,
`multimargins_main.tex:477-486`, `appendix.tex:588-598`). -/
theorem graphSolMap_rate {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (d : ℕ)
    {Sstar : SymTuple p d} {ε : ℝ} (hε : 0 < ε) (hSstar : Sstar ∈ SymTuple.posDefDomain p d)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Shat : ∀ n, Ω n → SymTuple p d} (hShat_meas : ∀ n, AEMeasurable (Shat n) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure (SymTuple p d)} [IsGaussian μ] (hμ0 : μ[id] = 0)
    (hΓ_ne : covarianceOperator μ ≠ 0)
    {Y : Ω' → SymTuple p d} (hY : HasLaw Y μ P')
    (hdist : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (Shat n ω - Sstar))
      atTop Y P P') :
    let D := marginalDeriv (defaultGraphWeights G d) Sstar ε
    let trΓ := LinearMap.trace ℝ (SymTuple p d) (covarianceOperator μ).toLinearMap
    let T := LinearMap.trace ℝ (SymMat (Fin p × Fin d))
      (D ∘L covarianceOperator μ ∘L D.adjoint).toLinearMap
    0 < trΓ ∧ trΓ ≤ T ∧ T ≤ ‖D‖ ^ 2 * trΓ ∧ 0 < T ∧
      Real.sqrt ((2 / Real.pi) * T) ≤ ∫ ω', ‖D (Y ω')‖ ∂P' ∧
      ∫ ω', ‖D (Y ω')‖ ∂P' ≤ Real.sqrt T ∧
      (∀ δ : ℝ, 0 < δ → ∃ M > 0, ∀ᶠ n in atTop,
        P n {ω | M * Real.sqrt (T / (n : ℝ)) <
          ‖graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar‖} ≤ ENNReal.ofReal δ) ∧
      (∀ δ : ℝ, 0 < δ → ∃ c > 0,
        1 - ENNReal.ofReal δ ≤ atTop.liminf fun n ↦
          P n {ω | c * Real.sqrt (T / (n : ℝ)) <
            ‖graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar‖}) := by
  intro D trΓ T
  obtain ⟨htrΓ_pos, htr_low, htr_up, hT_pos⟩ :=
    trace_covarianceOperator_clt_bounds G d hε hSstar hΓ_ne
  obtain ⟨hclt, hgauss, hmean, hcov, -⟩ :=
    graphSolMap_clt G d hε hSstar hShat_meas hμ0 hY hdist
  let μZ : Measure (SymMat (Fin p × Fin d)) := P'.map (fun ω' ↦ D (Y ω'))
  have hZ_law : HasLaw (fun ω' ↦ D (Y ω')) μZ P' :=
    ⟨D.measurable.comp_aemeasurable hY.aemeasurable, rfl⟩
  have hscale := gaussScale_norm_bounds (μ := μZ) hmean hZ_law
  have hT_eq : LinearMap.trace ℝ (SymMat (Fin p × Fin d)) (covarianceOperator μZ).toLinearMap = T :=
    by rw [show covarianceOperator μZ = D ∘L covarianceOperator μ ∘L D.adjoint from hcov]
  rw [hT_eq] at hscale
  let W : ∀ n, Ω n → SymMat (Fin p × Fin d) := fun n ω ↦
    (1 / Real.sqrt T) • (Real.sqrt (n : ℝ) •
      (graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar))
  have hW : TendstoInDistribution W atTop (fun ω' ↦ (1 / Real.sqrt T) • D (Y ω')) P P' :=
    hclt.continuous_comp (continuous_const_smul (1 / Real.sqrt T))
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hnorm_iff (k : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω n) :
      k < ‖W n ω‖ ↔
        k * Real.sqrt (T / (n : ℝ)) <
          ‖graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar‖ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsqrt_div : Real.sqrt (T / (n : ℝ)) = Real.sqrt T / Real.sqrt (n : ℝ) :=
      Real.sqrt_div hT_pos.le (n : ℝ)
    have hnormW : ‖W n ω‖ =
        ‖graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar‖ / Real.sqrt (T / (n : ℝ)) := by
      dsimp only [W]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg hsqrtn_pos.le, hsqrt_div]
      field_simp [hsqrtT_pos.ne', hsqrtn_pos.ne']
    rw [hnormW, lt_div_iff₀ (Real.sqrt_pos.mpr (div_pos hT_pos hn_pos))]
  have htight : ∀ δ : ℝ, 0 < δ → ∃ M > 0, ∀ᶠ n in atTop,
      P n {ω | M * Real.sqrt (T / (n : ℝ)) <
        ‖graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar‖} ≤ ENNReal.ofReal δ := by
    intro δ hδ
    obtain ⟨M, hM_pos, hev⟩ := MeasureTheory.tendstoInDistribution_norm_tight hW hδ
    refine ⟨M, hM_pos, ?_⟩
    filter_upwards [hev, eventually_ge_atTop 1] with n hn_tight hn1
    have hset : {ω | M * Real.sqrt (T / (n : ℝ)) <
          ‖graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar‖} =
        {ω | M < ‖W n ω‖} := by
      ext ω; exact (hnorm_iff M hn1 ω).symm
    rwa [hset]
  have hZ_ne : ∀ᵐ ω' ∂P', (1 / Real.sqrt T) • D (Y ω') ≠ 0 := by
    have hnull_μ : NullSingletonClass μ :=
      nullSingletonClass_of_isGaussian_covarianceOperator_ne_zero hμ0 hΓ_ne
    have hY_zero : P' {ω' | Y ω' = 0} = 0 := by
      have hmap0 : (P'.map Y) {0} = 0 := by rw [hY.map_eq, measure_singleton]
      rwa [Measure.map_apply_of_aemeasurable hY.aemeasurable (measurableSet_singleton 0)] at hmap0
    have hY_ne : ∀ᵐ ω' ∂P', Y ω' ≠ 0 := by
      rw [ae_iff]
      simpa only [Set.compl_def, Set.mem_ofPred_eq, not_not] using hY_zero
    filter_upwards [hY_ne] with ω' hω'
    intro h0
    apply hω'
    have hD0 : D (Y ω') = 0 := by
      rcases smul_eq_zero.mp h0 with hinv | hD0
      · exact absurd hinv (one_div_ne_zero hsqrtT_pos.ne')
      · exact hD0
    have hdiag := diagCLM_comp_marginalDeriv (defaultGraphWeights G d) hε hSstar (Y ω')
    change SymMat.diagCLM (D (Y ω')) = Y ω' at hdiag
    rw [hD0, map_zero] at hdiag
    exact hdiag.symm
  have hnot_van : ∀ δ : ℝ, 0 < δ → ∃ c > 0,
      1 - ENNReal.ofReal δ ≤ atTop.liminf fun n ↦
        P n {ω | c * Real.sqrt (T / (n : ℝ)) <
          ‖graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar‖} := by
    intro δ hδ
    obtain ⟨c, hc_pos, hc⟩ := MeasureTheory.tendstoInDistribution_norm_not_vanishing hW hZ_ne hδ
    refine ⟨c, hc_pos, ?_⟩
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hδ.le]
    refine hc.trans_eq (Filter.liminf_congr ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn1
    congr 1; ext ω; exact hnorm_iff c hn1 ω
  exact ⟨htrΓ_pos, htr_low, htr_up, hT_pos, hscale.1, hscale.2, htight, hnot_van⟩

end

end Papers.arxiv_2610_40070
