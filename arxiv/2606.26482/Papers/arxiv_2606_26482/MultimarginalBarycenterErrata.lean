module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26482.MultimarginalBarycenterMixtures

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Free vs. Mixture-Restricted Barycenter Erratum and Concrete `Fin 2` Witness

Formalizes Erratum 2 (free vs. mixture-restricted barycenter in Theorem 4.6, Section 4.2 of Luo
and Zhang, `arXiv:2606.26482v1`) and a concrete `Fin 2` non-vacuity witness under standard Lean
axioms inside `namespace Papers.«arxiv-2606.26482»`.

- **Main declarations**: `erratum_multimarginal_free_vs_mixture_barycenter`,
  `multimarginal_dirac_fin_two_witness`.
- **Source correspondence**: `ex_article_my.tex`
  (`\label{thm:multimarginal equivalent}`, `\label{eq:barycenter mixture}`, lines 843–856).
  Lines 848–852 state the mixture formula for unrestricted barycenters;
  `erratum_multimarginal_free_vs_mixture_barycenter` exhibits a 1D Gaussian mixture pair where the
  mixture-restricted barycenter `νB` is strictly beaten by a non-mixture measure `ν_free`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

/-! ### 0. Local Private Helpers -/

section LocalHelpers

private abbrev phiSq : ℝ → ℝ := fun t ↦ t ^ 2
private abbrev tauHalf : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private abbrev Tmid {ι : Type*} : (Fin 2 → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι :=
  fun z ↦ (1 / 2 : ℝ) • (z 0 + z 1)

private lemma phi_sq_isMatkowskiMinkowski : Real.IsMatkowskiMinkowski phiSq :=
  erratum_multimarginal_any_minimizer_sparsity.2.1
private lemma tauHalf_isWeightVec : IsWeightVec tauHalf :=
  erratum_multimarginal_any_minimizer_sparsity.2.2.2.1

private lemma measurable_phi_edist_comp {α X : Type*} [MeasurableSpace α] [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {f g : α → X} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ Real.applyENNReal φ (edist (f a) (g a)) :=
  (Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).measurable.comp (hf.edist hg)

private lemma phiTransportCost_le_map_pair {α X : Type*} [MeasurableSpace α] [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {μ ν : Measure X} {γ : Measure α} {f g : α → X}
    (hf : Measurable f) (hg : Measurable g) (h1 : γ.map f = μ) (h2 : γ.map g = ν) :
    phiTransportCost φ μ ν ≤ ∫⁻ a, Real.applyENNReal φ (edist (f a) (g a)) ∂γ := by
  have hmp := hf.prodMk hg
  rw [phiTransportCost_def]
  exact (iInf₂_le (γ.map fun a ↦ (f a, g a))
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hmp]; exact h1,
     by rw [Measure.snd, Measure.map_map measurable_snd hmp]; exact h2⟩).trans_eq
    (lintegral_map (measurable_phi_edist_comp hφ measurable_fst measurable_snd) hmp)

private lemma phi_multiPhiWassersteinDist_nonneg {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} (τ : Fin K → ℝ)
    (T : (Fin K → X) → X) (ν : Fin K → Measure X) :
    0 ≤ φ (multiPhiWassersteinDist φ τ T ν) :=
  hφ.bijOn.mapsTo (by rw [multiPhiWassersteinDist_def]; exact ENNReal.toReal_nonneg)

private def finTwoProdEquivPi : (Fin 2 × Fin 2) ≃ (∀ _ : Fin 2, Fin 2) where
  toFun p k := match k with | 0 => p.1 | 1 => p.2
  invFun j := (j 0, j 1)
  left_inv _ := rfl
  right_inv j := by ext k; fin_cases k <;> rfl

private lemma isDiscreteMultiCoupling_diag {p : Fin 2 → ℝ} (hp : ∀ i, 0 ≤ p i) :
    IsDiscreteMultiCoupling (fun _ : Fin 2 ↦ p)
      (fun j : ∀ _ : Fin 2, Fin 2 ↦ if j 0 = j 1 then p (j 0) else 0) := by
  rw [isDiscreteMultiCoupling_iff_sum]
  refine ⟨fun j ↦ by split_ifs <;> [exact hp (j 0); exact le_rfl], fun k jk ↦ ?_⟩
  rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ jk)]
  · simp
  · intro j hj hne; have hjk := (Finset.mem_filter.mp hj).2
    simp [show j 0 ≠ j 1 from fun heq ↦ hne (funext fun r ↦ by
      fin_cases r <;> fin_cases k <;>
        first | exact hjk | exact heq.trans hjk | exact heq.symm.trans hjk)]
  · exact fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

private lemma isProbabilityMeasure_half_add_half {X : Type*} [MeasurableSpace X]
    (m₀ m₁ : Measure X) [IsProbabilityMeasure m₀] [IsProbabilityMeasure m₁] :
    IsProbabilityMeasure (ENNReal.ofReal (1 / 2) • m₀ + ENNReal.ofReal (1 / 2) • m₁) := ⟨by
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 :=
  Fin.cases (Or.inl rfl) (fun j ↦ Fin.cases (Or.inr rfl) (fun k ↦ k.elim0) j) i

private lemma midpoint_isUniqueContinuousBarycenterMap {ι : Type*} [Fintype ι] :
    IsUniqueContinuousBarycenterMap phiSq tauHalf (Tmid (ι := ι)) := by
  have hident (z : Fin 2 → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
      barycenterPointObj phiSq tauHalf z y =
        barycenterPointObj phiSq tauHalf z (Tmid z) + ‖y - Tmid z‖ ^ 2 := by
    simp only [barycenterPointObj_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, dist_eq_norm, phiSq, tauHalf]
    rw [show y - z 0 = (y - Tmid z) + (Tmid z - z 0) by abel,
      show y - z 1 = (y - Tmid z) + (Tmid z - z 1) by abel, norm_add_sq_real, norm_add_sq_real]
    have : ⟪y - Tmid z, Tmid z - z 0⟫_ℝ + ⟪y - Tmid z, Tmid z - z 1⟫_ℝ = 0 := by
      rw [← inner_add_right,
        show (Tmid z - z 0) + (Tmid z - z 1) = 0 by ext i; simp [Tmid]; ring, inner_zero_right]
    linarith
  rw [isUniqueContinuousBarycenterMap_iff]
  refine ⟨by fun_prop, fun z y ↦ by rw [hident z y]; linarith [sq_nonneg ‖y - Tmid z‖],
    fun z y hy ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [hy (Tmid z), hident z y]) (sq_nonneg _))))⟩

private lemma midpoint_isBorelBarycenterMap {ι : Type*} [Fintype ι] :
    IsBorelBarycenterMap phiSq tauHalf (Tmid (ι := ι)) :=
  have hu := (isUniqueContinuousBarycenterMap_iff _ _ _).mp
    (midpoint_isUniqueContinuousBarycenterMap (ι := ι))
  (isBorelBarycenterMap_iff _ _ _).mpr ⟨hu.1.measurable, hu.2.1⟩

private lemma barycenterMapCost_midpoint_eq {ι : Type*} [Fintype ι]
    (z : Fin 2 → EuclideanSpace ℝ ι) :
    barycenterMapCost phiSq tauHalf Tmid z =
      ENNReal.ofReal ((1 / 4 : ℝ) * dist (z 0) (z 1) ^ 2) := by
  rw [barycenterMapCost_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, edist_dist,
    Real.applyENNReal_ofReal _ dist_nonneg, phiSq, tauHalf]
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show z 0 - Tmid z = (1 / 2 : ℝ) • (z 0 - z 1) by ext i; simp [Tmid]; ring,
    show z 1 - Tmid z = (-(1 / 2 : ℝ)) • (z 0 - z 1) by ext i; simp [Tmid]; ring,
    norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by norm_num), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma measurable_barycenterMapCost_midpoint {ι : Type*} [Fintype ι] :
    Measurable (barycenterMapCost phiSq tauHalf (Tmid (ι := ι))) := by
  rw [show barycenterMapCost phiSq tauHalf Tmid =
      fun z : Fin 2 → EuclideanSpace ℝ ι ↦ ENNReal.ofReal ((1 / 4 : ℝ) * dist (z 0) (z 1) ^ 2) from
    funext barycenterMapCost_midpoint_eq]
  fun_prop

private lemma dirac_finTwo_multi_eval {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℝ ι) :
    multiPhiWassersteinDist phiSq tauHalf Tmid ![Measure.dirac a, Measure.dirac b] ^ 2 =
        (1 / 4 : ℝ) * dist a b ^ 2 ∧
      TauCeti.Measure.IsMultiCoupling (Measure.dirac ![a, b]) ![Measure.dirac a, Measure.dirac b] ∧
      ∫⁻ x, barycenterMapCost phiSq tauHalf Tmid x ∂Measure.dirac ![a, b] =
        multiPhiTransportCost phiSq tauHalf Tmid ![Measure.dirac a, Measure.dirac b] := by
  have hmc : TauCeti.Measure.IsMultiCoupling (Measure.dirac ![a, b])
      ![Measure.dirac a, Measure.dirac b] := ⟨fun k ↦ by
    rw [Measure.map_dirac' (measurable_pi_apply k)]; fin_cases k <;> rfl⟩
  have hint : ∫⁻ x, barycenterMapCost phiSq tauHalf Tmid x ∂Measure.dirac ![a, b] =
      ENNReal.ofReal ((1 / 4 : ℝ) * dist a b ^ 2) := by
    rw [lintegral_dirac' _ measurable_barycenterMapCost_midpoint, barycenterMapCost_midpoint_eq]
    rfl
  have hcost : multiPhiTransportCost phiSq tauHalf Tmid ![Measure.dirac a, Measure.dirac b] =
      ENNReal.ofReal ((1 / 4 : ℝ) * dist a b ^ 2) := by
    rw [multiPhiTransportCost_def]
    refine le_antisymm ((iInf₂_le (Measure.dirac ![a, b]) hmc).trans_eq hint)
      (le_iInf₂ fun γ hγ ↦ ?_)
    have : IsProbabilityMeasure (![Measure.dirac a, Measure.dirac b] 0) :=
      inferInstanceAs (IsProbabilityMeasure (Measure.dirac a))
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
    have hcompl : γ ({![a, b]}ᶜ) = 0 := le_antisymm (by
      have hsub : ({![a, b]}ᶜ : Set (Fin 2 → EuclideanSpace ℝ ι)) ⊆
          (Function.eval 0 ⁻¹' ({a}ᶜ)) ∪ (Function.eval 1 ⁻¹' ({b}ᶜ)) := fun z hz ↦ by
        by_contra hnot; rw [mem_union, not_or] at hnot
        exact hz (funext fun k ↦ by
          fin_cases k <;> [exact of_not_not hnot.1; exact of_not_not hnot.2])
      refine ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq ?_
      rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _).compl,
        ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _).compl,
        hγ.marginal_eq 0, hγ.marginal_eq 1]; simp) zero_le
    have hγeq : γ = Measure.dirac ![a, b] := by
      ext s hs; rw [Measure.dirac_apply' _ hs]; by_cases hx : ![a, b] ∈ s
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        have hcs : γ sᶜ = 0 := measure_mono_null (t := {![a, b]}ᶜ)
          (fun z hz hzx ↦ hz ((Set.mem_singleton_iff.mp hzx).symm ▸ hx)) hcompl
        have h1 := measure_add_measure_compl (μ := γ) hs; rwa [measure_univ, hcs, add_zero] at h1
      · rw [Set.indicator_of_notMem hx]
        exact measure_mono_null (t := {![a, b]}ᶜ)
          (fun z hzs hzx ↦ hx (Set.mem_singleton_iff.mp hzx ▸ hzs)) hcompl
    rw [hγeq, hint]
  have h1 := multiPhiTransportCost_eq_applyENNReal phi_sq_isMatkowskiMinkowski tauHalf_isWeightVec
    midpoint_isBorelBarycenterMap (μ := ![Measure.dirac a, Measure.dirac b]) (fun k ↦ by
      fin_cases k <;> exact hasFinitePhiMoment_dirac phi_sq_isMatkowskiMinkowski _)
  rw [hcost] at h1
  exact ⟨((ENNReal.ofReal_eq_ofReal_iff (by positivity)
    (phi_multiPhiWassersteinDist_nonneg phi_sq_isMatkowskiMinkowski _ _ _)).mp h1).symm,
    hmc, hint.trans hcost.symm⟩

private lemma dist_sq_toLp2 (a b c d : ℝ) :
    dist (WithLp.toLp 2 (![a, b] : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 (![c, d] : Fin 2 → ℝ)) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma dirac_hasFinitePhiMoment_sq {ι : Type*} [Fintype ι] :
    ∀ m ∈ Set.range (Measure.dirac : EuclideanSpace ℝ ι → _), HasFinitePhiMoment phiSq m := by
  rintro m ⟨x, rfl⟩; exact hasFinitePhiMoment_dirac phi_sq_isMatkowskiMinkowski x

end LocalHelpers

/-! ### 1. Erratum 2 Counterexample: Free vs. Mixture-Restricted Barycenter -/

section ErratumFreeVsMixtureBarycenter

private abbrev e1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
private abbrev S0_e2 : Matrix (Fin 1) (Fin 1) ℝ := (1 / 100 : ℝ) • 1
private abbrev SB_e2 : Matrix (Fin 1) (Fin 1) ℝ := (121 / 400 : ℝ) • 1
private abbrev A_e2 : Set (Measure (EuclideanSpace ℝ (Fin 1))) :=
  {m | ∃ (μ₀ : EuclideanSpace ℝ (Fin 1)) (S : Matrix (Fin 1) (Fin 1) ℝ),
    S.PosDef ∧ m = multivariateGaussian μ₀ S}
private abbrev nu0_e2 : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal (1 / 2) • multivariateGaussian (e1 (-100)) S0_e2 +
    ENNReal.ofReal (1 / 2) • multivariateGaussian (e1 100) S0_e2
private abbrev nu1_e2 : Measure (EuclideanSpace ℝ (Fin 1)) :=
  multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
private abbrev nuB_e2 : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal (1 / 2) • multivariateGaussian (e1 (-50)) SB_e2 +
    ENNReal.ofReal (1 / 2) • multivariateGaussian (e1 50) SB_e2

private lemma measurable_e1_eval0 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable

private lemma dist_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
    Real.sqrt_sq (abs_nonneg _)]; rfl

private lemma map_eval0_nu1_e2 :
    nu1_e2.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = gaussianReal 0 1 := by
  simpa [nu1_e2] using (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 1))) (i := 0) Matrix.PosDef.one.posSemidef).map_eq

private lemma le_integral_abs_gaussianReal (a : ℝ) (v : ℝ≥0) : a ≤ ∫ r, |r| ∂gaussianReal a v :=
  (ProbabilityTheory.integral_id_gaussianReal (μ := a) (v := v)).symm.trans_le
    (integral_mono ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl)
      (TauCeti.Probability.integrable_abs_gaussianReal a v) le_abs_self)

private lemma sqrt_two_div_pi_lt_one : Real.sqrt (2 / Real.pi) < 1 :=
  (Real.sqrt_lt' zero_lt_one).mpr
    (by rw [one_pow]; exact (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))

private lemma lintegral_nu1_quad (a b c d : ℝ)
    (hnn : ∀ r : ℝ, 0 ≤ a + b * r + c * |r| + d * r ^ 2) :
    ∫⁻ w : EuclideanSpace ℝ (Fin 1),
        ENNReal.ofReal (a + b * w 0 + c * |w 0| + d * (w 0) ^ 2) ∂nu1_e2 =
      ENNReal.ofReal (a + c * Real.sqrt (2 / Real.pi) + d) := by
  have hid : Integrable (fun r : ℝ ↦ r) (gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have hsq : Integrable (fun r : ℝ ↦ r ^ 2) (gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have h1 : Integrable (fun r : ℝ ↦ a + b * r) (gaussianReal 0 1) :=
    (integrable_const a).add (hid.const_mul b)
  have h2 : Integrable (fun r : ℝ ↦ a + b * r + c * |r|) (gaussianReal 0 1) :=
    h1.add (habs.const_mul c)
  have h3 : Integrable (fun r : ℝ ↦ a + b * r + c * |r| + d * r ^ 2) (gaussianReal 0 1) :=
    h2.add (hsq.const_mul d)
  rw [← lintegral_map (f := fun r : ℝ ↦ ENNReal.ofReal (a + b * r + c * |r| + d * r ^ 2))
      (by fun_prop) measurable_e1_eval0, map_eval0_nu1_e2,
    ← ofReal_integral_eq_lintegral_ofReal h3 (Filter.Eventually.of_forall hnn)]
  congr 1
  rw [integral_add h2 (hsq.const_mul d), integral_add h1 (habs.const_mul c),
    integral_add (integrable_const a) (hid.const_mul b), integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    ProbabilityTheory.integral_id_gaussianReal, TauCeti.Probability.integral_abs_gaussianReal,
    TauCeti.Probability.integral_sq_gaussianReal]; norm_num

private lemma hasFinitePhiMoment_sq_multivariateGaussian_fin1 (m : EuclideanSpace ℝ (Fin 1))
    {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosSemidef) :
    HasFinitePhiMoment phiSq (multivariateGaussian m S) := by
  rw [hasFinitePhiMoment_iff]; refine ⟨inferInstance, 0, ?_⟩
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian (μ := m) (i := 0) hS
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin 1),
      Real.applyENNReal phiSq (edist x 0) = ENNReal.ofReal ((x 0) ^ 2) from fun x ↦ by
    rw [edist_dist, dist_fin1, Real.applyENNReal_ofReal _ (abs_nonneg _), PiLp.zero_apply,
      sub_zero, phiSq, sq_abs]]
  have hint : Integrable (fun r : ℝ ↦ r ^ 2) (gaussianReal (m 0) (S 0 0).toNNReal) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  rw [← lintegral_map (f := fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) (by fun_prop) measurable_e1_eval0,
    hmp.map_eq, ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

private lemma integral_abs_sub_le_fourth_moment (a : ℝ) (ha : 0 < a) (v : ℝ≥0) :
    ∫ x, |x| ∂gaussianReal a v ≤ a + 3 * (v : ℝ) ^ 2 / a ^ 3 := by
  have hsub : ∀ x : ℝ, |x| ≤ x + (x - a) ^ 4 / a ^ 3 := fun x ↦ by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]; linarith [show 0 ≤ (x - a) ^ 4 / a ^ 3 by positivity]
    · push Not at hx; rw [abs_of_neg hx]; have : 0 < -x := by linarith
      have hdiff : (x - a) ^ 4 - (-2 * x) * a ^ 3 =
          x ^ 4 + 4 * (-x) ^ 3 * a + 6 * x ^ 2 * a ^ 2 + 2 * (-x) * a ^ 3 + a ^ 4 := by ring
      have : -2 * x ≤ (x - a) ^ 4 / a ^ 3 := (le_div_iff₀ (by positivity : 0 < a ^ 3)).mpr
        (by linarith [show 0 ≤ (x - a) ^ 4 - (-2 * x) * a ^ 3 by rw [hdiff]; positivity])
      linarith
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal a v) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have hint4 : Integrable (fun x : ℝ ↦ (x - a) ^ 4 / a ^ 3) (gaussianReal a v) :=
    (show Integrable (fun x : ℝ ↦ (x - a) ^ 4) (gaussianReal a v) by
      simpa [Real.norm_eq_abs, abs_pow, Even.pow_abs (by decide : Even 4)] using
        ((ProbabilityTheory.memLp_id_gaussianReal (μ := a) (v := v) 4).sub
          (memLp_const a)).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).div_const (a ^ 3)
  refine (integral_mono (f := fun x ↦ |x|) (g := fun x ↦ x + (x - a) ^ 4 / a ^ 3)
    (TauCeti.Probability.integrable_abs_gaussianReal a v) (hint_id.add hint4) hsub).trans_eq ?_
  rw [integral_add hint_id hint4, integral_div, ProbabilityTheory.integral_id_gaussianReal,
    TauCeti.Probability.integral_sub_pow_four_gaussianReal]

private lemma integral_abs_symm_mix (a : ℝ) {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosSemidef) :
    let μ := ENNReal.ofReal (1 / 2) • multivariateGaussian (e1 (-a)) S +
      ENNReal.ofReal (1 / 2) • multivariateGaussian (e1 a) S
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) μ ∧
      ∫ x, |x 0| ∂μ = ∫ r, |r| ∂gaussianReal a (S 0 0).toNNReal := by
  intro μ
  have hmp (m : ℝ) := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := e1 m) (i := 0) hS
  have hg (m : ℝ) : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|)
      (multivariateGaussian (e1 m) S) :=
    ((hmp m).integrable_comp continuous_abs.aestronglyMeasurable).2
      (TauCeti.Probability.integrable_abs_gaussianReal _ _)
  have h1 := (hg (-a)).smul_measure (c := ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top
  have h2 := (hg a).smul_measure (c := ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top
  have heq (m : ℝ) : ∫ x, |x 0| ∂multivariateGaussian (e1 m) S =
      ∫ r, |r| ∂gaussianReal m (S 0 0).toNNReal := by
    rw [← (hmp m).map_eq, integral_map measurable_e1_eval0.aemeasurable
      continuous_abs.aestronglyMeasurable]
  have hneg : ∫ r, |r| ∂gaussianReal (-a) (S 0 0).toNNReal =
      ∫ r, |r| ∂gaussianReal a (S 0 0).toNNReal := by
    rw [← ProbabilityTheory.gaussianReal_map_neg,
      integral_map measurable_neg.aemeasurable continuous_abs.aestronglyMeasurable]
    simp_rw [abs_neg]
  refine ⟨h1.add_measure h2, ?_⟩
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_ofReal (by norm_num), heq (-a), heq a, hneg]; ring

private lemma phiTransportCost_ge_of_linear_abs {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ₀] (h0 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) μ₀)
    (h1 : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0|) μ₁) (c : ℝ) :
    ENNReal.ofReal (2 * c * ((∫ x, |x 0| ∂μ₀) - ∫ y, |y 0| ∂μ₁) - c ^ 2) ≤
      phiTransportCost phiSq μ₀ μ₁ := by
  let X := EuclideanSpace ℝ (Fin 1)
  rw [phiTransportCost_def]; refine le_iInf₂ fun π hπ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let g : X × X → ℝ := fun z ↦ (-c ^ 2) + (2 * c) * |z.1 0| + (-2 * c) * |z.2 0|
  have hg_le (z : X × X) : g z ≤ dist z.1 z.2 ^ 2 := by
    rw [dist_fin1, sq_abs]
    have : z.1 0 * z.2 0 ≤ |z.1 0| * |z.2 0| := by rw [← abs_mul]; exact le_abs_self _
    dsimp only [g]; nlinarith [sq_abs (z.1 0), sq_abs (z.2 0), sq_nonneg (|z.1 0| - |z.2 0| - c)]
  have h0_pi : Integrable (fun z : X × X ↦ |z.1 0|) π :=
    (hπ.measurePreserving_fst.integrable_comp h0.aestronglyMeasurable).2 h0
  have h1_pi : Integrable (fun z : X × X ↦ |z.2 0|) π :=
    (hπ.measurePreserving_snd.integrable_comp h1.aestronglyMeasurable).2 h1
  have hp : Integrable (fun z : X × X ↦ (-c ^ 2) + 2 * c * |z.1 0|) π :=
    (integrable_const _).add (h0_pi.const_mul _)
  have hg_int : Integrable g π := hp.add (h1_pi.const_mul (-2 * c))
  have hg_eval : ∫ z, g z ∂π = 2 * c * ((∫ x, |x 0| ∂μ₀) - ∫ y, |y 0| ∂μ₁) - c ^ 2 := by
    change ∫ z, ((-c ^ 2) + 2 * c * |z.1 0| + -2 * c * |z.2 0|) ∂π = _
    rw [integral_add hp (h1_pi.const_mul _), integral_add (integrable_const _) (h0_pi.const_mul _),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul, integral_const_mul,
      hπ.integral_comp_fst h0.aestronglyMeasurable, hπ.integral_comp_snd h1.aestronglyMeasurable]
    ring
  rw [← hg_eval]
  refine (ENNReal.ofReal_le_ofReal (integral_mono hg_int (hg_int.sup (integrable_const 0))
    fun _ ↦ le_max_left _ _)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hg_int.sup (integrable_const 0))
    (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)]
  refine lintegral_mono fun z ↦ ?_
  rw [edist_dist, Real.applyENNReal_ofReal _ dist_nonneg]
  exact ENNReal.ofReal_le_ofReal (max_le (hg_le z) (sq_nonneg _))

private lemma gaussian_fin1_w2_sq (s : ℝ) (hs : s ^ 2 = 1) :
    phiTransportCost phiSq (multivariateGaussian (e1 (100 * s)) S0_e2) nu1_e2 =
      ENNReal.ofReal (10000 + 81 / 100) := by
  have hS₀_psd : S0_e2.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [phiTransportCost_def, show (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      Real.applyENNReal phiSq (edist z.1 z.2)) = fun z ↦ edist z.1 z.2 ^ (2 : ℝ) from
    funext fun z ↦ by
      rw [edist_dist, Real.applyENNReal_ofReal _ dist_nonneg,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two],
    ← h2, ← wassersteinEDist_rpow_eq_iInf_lintegral (by norm_num) (by norm_num), h2,
    wassersteinEDist_two_multivariateGaussian_rpow_two_eq hS₀_psd Matrix.PosDef.one.posSemidef]
  congr 1
  have hnorm : ‖e1 (100 * s) - 0‖ ^ 2 = 10000 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    change (100 * s) ^ 2 = 10000; nlinarith
  have hsqrt0 : CFC.sqrt S0_e2 = (1 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    (CFC.sqrt_eq_iff S0_e2 _ hS₀_psd.nonneg (Matrix.PosSemidef.one.smul (by norm_num)).nonneg).mpr
      (by simp [S0_e2, smul_smul]; norm_num)
  rw [hnorm, show CFC.sqrt S0_e2 * (1 : Matrix (Fin 1) (Fin 1) ℝ) * CFC.sqrt S0_e2 = S0_e2 by
    rw [hsqrt0]; simp [S0_e2, smul_smul]; norm_num, hsqrt0]
  simp [S0_e2, Matrix.trace]; norm_num

private lemma gaussian_fin1_atom_opt (s : ℝ) (hs : s ^ 2 = 1) :
    let γ : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
      nu1_e2.map (fun w ↦ ![e1 (100 * s) + (1 / 10 : ℝ) • w, w])
    TauCeti.Measure.IsMultiCoupling γ ![multivariateGaussian (e1 (100 * s)) S0_e2, nu1_e2] ∧
      γ.map Tmid = multivariateGaussian (e1 (50 * s)) SB_e2 ∧
      multiPhiTransportCost phiSq tauHalf Tmid
          ![multivariateGaussian (e1 (100 * s)) S0_e2, nu1_e2] =
        ENNReal.ofReal ((1 / 4 : ℝ) * (10000 + 81 / 100)) ∧
      ∫⁻ x, barycenterMapCost phiSq tauHalf Tmid x ∂γ =
        multiPhiTransportCost phiSq tauHalf Tmid
          ![multivariateGaussian (e1 (100 * s)) S0_e2, nu1_e2] := by
  intro γ
  have hS₁_psd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  have hT_m : Measurable (Tmid (ι := Fin 1)) :=
    ((isBorelBarycenterMap_iff _ _ _).mp midpoint_isBorelBarycenterMap).1
  let fMap : EuclideanSpace ℝ (Fin 1) → (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
    fun w ↦ ![e1 (100 * s) + (1 / 10 : ℝ) • w, w]
  have hm_f : Measurable fMap := measurable_pi_iff.mpr fun k ↦ by
    fin_cases k
    exacts [(by fun_prop : Measurable fun w : EuclideanSpace ℝ (Fin 1) ↦
      e1 (100 * s) + (1 / 10 : ℝ) • w), measurable_id]
  have hcoup : TauCeti.Measure.IsMultiCoupling γ
      ![multivariateGaussian (e1 (100 * s)) S0_e2, nu1_e2] := ⟨fun k ↦ by
    dsimp only [γ]; rw [Measure.map_map (measurable_pi_apply k) hm_f]; fin_cases k
    · change nu1_e2.map (fun w : EuclideanSpace ℝ (Fin 1) ↦ e1 (100 * s) + (1 / 10 : ℝ) • w) =
        multivariateGaussian (e1 (100 * s)) S0_e2
      rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS₁_psd, smul_zero, add_zero,
        show ((1 / 10 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = S0_e2 by dsimp [S0_e2]; norm_num]
    · exact Measure.map_id⟩
  have hmapT : γ.map Tmid = multivariateGaussian (e1 (50 * s)) SB_e2 := by
    dsimp only [γ]
    rw [Measure.map_map hT_m hm_f,
      show Tmid ∘ fMap = fun w : EuclideanSpace ℝ (Fin 1) ↦ e1 (50 * s) + (11 / 20 : ℝ) • w by
        ext w i; fin_cases i
        change (1 / 2 : ℝ) * (100 * s + (1 / 10 : ℝ) * w 0 + w 0) = 50 * s + (11 / 20 : ℝ) * w 0
        ring,
      TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS₁_psd, smul_zero, add_zero,
      show ((11 / 20 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = SB_e2 by dsimp [SB_e2]; norm_num]
  have hm1 : Measurable fun x : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
      Real.applyENNReal phiSq (edist (x 0) (x 1)) :=
    measurable_phi_edist_comp phi_sq_isMatkowskiMinkowski
      (measurable_pi_apply (0 : Fin 2)) (measurable_pi_apply (1 : Fin 2))
  have hcost_eq (γ' : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1))) :
      ∫⁻ x, barycenterMapCost phiSq tauHalf Tmid x ∂γ' =
        ENNReal.ofReal (1 / 4) * ∫⁻ x, Real.applyENNReal phiSq (edist (x 0) (x 1)) ∂γ' := by
    rw [← lintegral_const_mul _ hm1]
    exact lintegral_congr fun x ↦ by
      rw [barycenterMapCost_midpoint_eq, edist_dist, Real.applyENNReal_ofReal _ dist_nonneg,
        ENNReal.ofReal_mul (by norm_num)]
  have hga_cost : ∫⁻ x, Real.applyENNReal phiSq (edist (x 0) (x 1)) ∂γ =
      ENNReal.ofReal (10000 + 81 / 100) := by
    dsimp only [γ]; rw [lintegral_map hm1 hm_f]
    simp_rw [show ∀ w : EuclideanSpace ℝ (Fin 1),
        Real.applyENNReal phiSq (edist (fMap w 0) (fMap w 1)) = ENNReal.ofReal ((100 * s) ^ 2 +
          (-180 * s) * w 0 + 0 * |w 0| + (81 / 100 : ℝ) * (w 0) ^ 2) from fun w ↦ by
      rw [edist_dist, dist_fin1, Real.applyENNReal_ofReal _ (abs_nonneg _), phiSq, sq_abs]
      congr 1; change ((100 * s + (1 / 10 : ℝ) * w 0) - w 0) ^ 2 = _; ring]
    rw [lintegral_nu1_quad _ _ _ _ fun r ↦ by nlinarith [sq_nonneg (100 * s - (9 / 10 : ℝ) * r)]]
    congr 1; nlinarith
  have hopt_eq : ∫⁻ x, barycenterMapCost phiSq tauHalf Tmid x ∂γ =
      multiPhiTransportCost phiSq tauHalf Tmid
        ![multivariateGaussian (e1 (100 * s)) S0_e2, nu1_e2] := by
    rw [multiPhiTransportCost_def]
    refine le_antisymm (le_iInf₂ fun γ' hγ' ↦ ?_) (iInf₂_le γ hcoup)
    rw [hcost_eq, hcost_eq, hga_cost, ← gaussian_fin1_w2_sq s hs]; gcongr
    exact phiTransportCost_le_map_pair phi_sq_isMatkowskiMinkowski
      (measurable_pi_apply 0) (measurable_pi_apply 1) (hγ'.marginal_eq 0) (hγ'.marginal_eq 1)
  exact ⟨hcoup, hmapT, by rw [← hopt_eq, hcost_eq, hga_cost, ENNReal.ofReal_mul (by norm_num)],
    hopt_eq⟩

private lemma erratum2_nuB_isMixtureBarycenter :
    IsMixturePhiWassersteinBarycenter A_e2 phiSq tauHalf ![nu0_e2, nu1_e2] nuB_e2 := by
  have hA : ∀ m ∈ A_e2, HasFinitePhiMoment phiSq m := by
    rintro m ⟨m₀, S, hS, rfl⟩
    exact hasFinitePhiMoment_sq_multivariateGaussian_fin1 m₀ hS.posSemidef
  have hS₀_pd : S0_e2.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 100)
  have hSB_pd : SB_e2.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 121 / 400)
  let lam : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let μ0 : Fin 2 → A_e2 := ![⟨multivariateGaussian (e1 (-100)) S0_e2, ⟨_, _, hS₀_pd, rfl⟩⟩,
    ⟨multivariateGaussian (e1 100) S0_e2, ⟨_, _, hS₀_pd, rfl⟩⟩]
  let μ : ∀ _ : Fin 2, Fin 2 → A_e2 := ![μ0, fun _ ↦ ⟨nu1_e2, ⟨_, _, Matrix.PosDef.one, rfl⟩⟩]
  have hlam : ∀ k : Fin 2, IsWeightVec (lam k) := fun _ ↦
    ⟨fun _ ↦ by norm_num [lam], by norm_num [lam, Fin.sum_univ_two]⟩
  have hν_repr (k : Fin 2) :
      ![nu0_e2, nu1_e2] k = ∑ jk : Fin 2, ENNReal.ofReal (lam k jk) • (μ k jk).1 := by
    fin_cases k
    · simp [nu0_e2, lam, μ, μ0, Fin.sum_univ_two]
    · change nu1_e2 = ∑ jk : Fin 2, ENNReal.ofReal (1 / 2) • nu1_e2
      rw [Fin.sum_univ_two, ← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  let νM : Fin 2 → mixtureFamily A_e2 := fun k ↦ ⟨![nu0_e2, nu1_e2] k, mem_mixtureFamily_iff.mpr
    ⟨2, inferInstance, fun jk ↦ (μ k jk).1, lam k, fun jk ↦ (μ k jk).2, hlam k, hν_repr k⟩⟩
  let w_star : (∀ _ : Fin 2, Fin 2) → ℝ := fun j ↦ if j 0 = j 1 then 1 / 2 else 0
  have hw_star : IsDiscreteMultiCoupling lam w_star :=
    isDiscreteMultiCoupling_diag (p := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) fun _ ↦ by norm_num
  let sgn : Fin 2 → ℝ := ![-1, 1]
  have hsgn2 (i : Fin 2) : sgn i ^ 2 = 1 := by fin_cases i <;> norm_num [sgn]
  let γ_atom : (∀ _ : Fin 2, Fin 2) → Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)) := fun j ↦
    nu1_e2.map (fun w ↦ ![e1 (100 * sgn (j 0)) + (1 / 10 : ℝ) • w, w])
  have htuple (j : ∀ _ : Fin 2, Fin 2) : (fun k : Fin 2 ↦ (μ k (j k)).1) =
      ![multivariateGaussian (e1 (100 * sgn (j 0))) S0_e2, nu1_e2] := by
    funext k; fin_cases k
    · rcases fin_two_eq_zero_or_one (j 0) with h0 | h0 <;> simp [h0, μ, μ0, sgn]
    · rfl
  have hphi_const (j : ∀ _ : Fin 2, Fin 2) :
      phiSq (multiPhiWassersteinDist phiSq tauHalf Tmid (fun k ↦ (μ k (j k)).1)) =
        (1 / 4 : ℝ) * (10000 + 81 / 100) := by
    have h1 := multiPhiTransportCost_eq_applyENNReal phi_sq_isMatkowskiMinkowski
      tauHalf_isWeightVec midpoint_isBorelBarycenterMap fun k ↦ hA _ (μ k (j k)).2
    rw [htuple j, (gaussian_fin1_atom_opt (sgn (j 0)) (hsgn2 (j 0))).2.2.1] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff (by norm_num)
      (phi_multiPhiWassersteinDist_nonneg phi_sq_isMatkowskiMinkowski _ _ _)).mp
        (htuple j ▸ h1)).symm
  have hw_min : IsMinOn (discreteMultiMixtureObj phiSq tauHalf Tmid (fun k jk ↦ (μ k jk).1))
      {w' | IsDiscreteMultiCoupling lam w'} w_star := fun w' hw' ↦ by
    change discreteMultiMixtureObj phiSq tauHalf Tmid _ w_star ≤ _
    rw [discreteMultiMixtureObj_def, discreteMultiMixtureObj_def]
    simp_rw [hphi_const, ← Finset.sum_mul,
      isDiscreteMultiCoupling_sum_eq_one hlam hw_star, isDiscreteMultiCoupling_sum_eq_one hlam hw']
    exact le_rfl
  have hmix := isMixturePhiWassersteinBarycenter_map_borelBarycenter
    isIdentifiableMixtureFamily_multivariateGaussian_posDef phi_sq_isMatkowskiMinkowski hA
    tauHalf_isWeightVec midpoint_isBorelBarycenterMap (ν := νM) (γ_atom := γ_atom) hlam hν_repr
    hw_star hw_min
    (fun j ↦ by rw [htuple j]; exact (gaussian_fin1_atom_opt (sgn (j 0)) (hsgn2 (j 0))).1)
    (fun j ↦ by rw [htuple j]; exact (gaussian_fin1_atom_opt (sgn (j 0)) (hsgn2 (j 0))).2.2.2)
    (fun j ↦ by
      rw [(gaussian_fin1_atom_opt (sgn (j 0)) (hsgn2 (j 0))).2.1]; exact ⟨_, _, hSB_pd, rfl⟩)
  have hνB_eq : (∑ j : ∀ _ : Fin 2, Fin 2, ENNReal.ofReal (w_star j) • (γ_atom j).map Tmid) =
      nuB_e2 := by
    have hmap (j : ∀ _ : Fin 2, Fin 2) :
        (γ_atom j).map Tmid = multivariateGaussian (e1 (50 * sgn (j 0))) SB_e2 :=
      (gaussian_fin1_atom_opt (sgn (j 0)) (hsgn2 (j 0))).2.1
    simp_rw [hmap]; rw [← finTwoProdEquivPi.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp [w_star, finTwoProdEquivPi, sgn, nuB_e2]
  exact hνB_eq ▸ hmix.2.2.1

private lemma erratum2_free_upper_bound :
    ∃ ν_free : Measure (EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure ν_free ∧
      ∑ k : Fin 2, ENNReal.ofReal (tauHalf k) * phiTransportCost phiSq (![nu0_e2, nu1_e2] k) ν_free
        ≤ ENNReal.ofReal (2500 + 101 / 400 - 50 * Real.sqrt (2 / Real.pi)) := by
  let X := EuclideanSpace ℝ (Fin 1)
  have hS₁_psd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  have hT_m : Measurable (Tmid (ι := Fin 1)) :=
    ((isBorelBarycenterMap_iff _ _ _).mp midpoint_isBorelBarycenterMap).1
  have : IsProbabilityMeasure (![nu0_e2, nu1_e2] 0) := isProbabilityMeasure_half_add_half _ _
  let g_plus : X → (Fin 2 → X) := fun w ↦ ![e1 100 + (1 / 10 : ℝ) • w, e1 |w 0|]
  let g_minus : X → (Fin 2 → X) := fun w ↦ ![e1 (-100) + (1 / 10 : ℝ) • w, e1 (-|w 0|)]
  have hm_a : Measurable fun w : X ↦ |w 0| := continuous_abs.measurable.comp measurable_e1_eval0
  have hm_pa : Measurable fun w : X ↦ e1 |w 0| := (by fun_prop : Measurable e1).comp hm_a
  have hm_na : Measurable fun w : X ↦ e1 (-|w 0|) := (by fun_prop : Measurable e1).comp hm_a.neg
  have hm_gp : Measurable g_plus := measurable_pi_iff.mpr fun k ↦ by
    fin_cases k; exacts [(by fun_prop : Measurable fun w : X ↦ e1 100 + (1 / 10 : ℝ) • w), hm_pa]
  have hm_gm : Measurable g_minus := measurable_pi_iff.mpr fun k ↦ by
    fin_cases k
    exacts [(by fun_prop : Measurable fun w : X ↦ e1 (-100) + (1 / 10 : ℝ) • w), hm_na]
  let γ_free : Measure (Fin 2 → X) :=
    ENNReal.ofReal (1 / 2) • nu1_e2.map g_minus + ENNReal.ofReal (1 / 2) • nu1_e2.map g_plus
  have hγ_free_coup : TauCeti.Measure.IsMultiCoupling γ_free ![nu0_e2, nu1_e2] := ⟨fun k ↦ by
    dsimp only [γ_free]
    rw [Measure.map_add _ _ (measurable_pi_apply k),
      Measure.map_smul _ (measurable_pi_apply k).aemeasurable,
      Measure.map_smul _ (measurable_pi_apply k).aemeasurable,
      Measure.map_map (measurable_pi_apply k) hm_gm, Measure.map_map (measurable_pi_apply k) hm_gp]
    fin_cases k
    · change ENNReal.ofReal (1 / 2) • nu1_e2.map (fun w : X ↦ e1 (-100) + (1 / 10 : ℝ) • w) +
          ENNReal.ofReal (1 / 2) • nu1_e2.map (fun w : X ↦ e1 100 + (1 / 10 : ℝ) • w) = nu0_e2
      rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS₁_psd,
        TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS₁_psd]
      simp_rw [smul_zero, add_zero,
        show ((1 / 10 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = S0_e2 by dsimp [S0_e2]; norm_num]
    · change ENNReal.ofReal (1 / 2) • nu1_e2.map (fun w : X ↦ e1 (-|w 0|)) +
          ENNReal.ofReal (1 / 2) • nu1_e2.map (fun w : X ↦ e1 |w 0|) = nu1_e2
      ext s hs
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply hm_na hs,
        Measure.map_apply hm_pa hs, ← mul_add, ← lintegral_indicator_one (hm_na hs),
        ← lintegral_indicator_one (hm_pa hs),
        ← lintegral_add_left (measurable_one.indicator (hm_na hs))]
      simp_rw [show ∀ w : X,
          Set.indicator ((fun x : X ↦ e1 (-|x 0|)) ⁻¹' s) (1 : X → ℝ≥0∞) w +
            Set.indicator ((fun x : X ↦ e1 |x 0|) ⁻¹' s) 1 w =
            Set.indicator s 1 w + Set.indicator ((fun x : X ↦ -x) ⁻¹' s) 1 w from fun w ↦ by
        classical
        have hw : e1 (w 0) = w := by ext i; fin_cases i; rfl
        have hwn : e1 (-(w 0)) = -w := by ext i; fin_cases i; rfl
        simp only [Set.indicator_apply, Set.mem_preimage]
        by_cases h0 : 0 ≤ w 0
        · rw [abs_of_nonneg h0, hw, hwn, add_comm]
        · push Not at h0; rw [abs_of_neg h0, neg_neg, hw, hwn]]
      rw [lintegral_add_left (measurable_one.indicator hs), lintegral_indicator_one hs,
        lintegral_indicator_one (measurable_neg hs), ← Measure.map_apply measurable_neg hs,
        show nu1_e2.map (fun x : X ↦ -x) = nu1_e2 by
          simpa [nu1_e2] using TauCeti.Probability.map_add_smul_multivariateGaussian
            (0 : X) hS₁_psd (0 : X) (-1 : ℝ),
        mul_add, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  refine ⟨γ_free.map Tmid, (Measure.isProbabilityMeasure_map_iff hT_m.aemeasurable).mpr
    (hγ_free_coup.isProbabilityMeasure 0), ?_⟩
  have h1 : ∑ k : Fin 2, ENNReal.ofReal (tauHalf k) *
        phiTransportCost phiSq (![nu0_e2, nu1_e2] k) (γ_free.map Tmid) ≤
      ∫⁻ x, barycenterMapCost phiSq tauHalf Tmid x ∂γ_free := by
    have hm_k (k : Fin 2) :=
      measurable_phi_edist_comp phi_sq_isMatkowskiMinkowski (measurable_pi_apply k) hT_m
    simp_rw [barycenterMapCost_def]
    rw [lintegral_finsetSum Finset.univ fun k _ ↦ (hm_k k).const_mul _]
    refine Finset.sum_le_sum fun k _ ↦ ?_; rw [lintegral_const_mul _ (hm_k k)]; gcongr
    exact phiTransportCost_le_map_pair phi_sq_isMatkowskiMinkowski (measurable_pi_apply k) hT_m
      (hγ_free_coup.marginal_eq k) rfl
  refine h1.trans_eq ?_
  have hm1 : Measurable fun w : X ↦ barycenterMapCost phiSq tauHalf Tmid (g_minus w) :=
    measurable_barycenterMapCost_midpoint.comp hm_gm
  dsimp only [γ_free]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
    smul_eq_mul, ← mul_add, lintegral_map measurable_barycenterMapCost_midpoint hm_gm,
    lintegral_map measurable_barycenterMapCost_midpoint hm_gp, ← lintegral_add_left hm1]
  simp_rw [show ∀ w : X,
      barycenterMapCost phiSq tauHalf Tmid (g_minus w) +
        barycenterMapCost phiSq tauHalf Tmid (g_plus w) =
        ENNReal.ofReal (5000 + 0 * w 0 + (-100 : ℝ) * |w 0| + (101 / 200 : ℝ) * (w 0) ^ 2) from
    fun w ↦ by
      rw [barycenterMapCost_midpoint_eq, barycenterMapCost_midpoint_eq, dist_fin1, dist_fin1,
        sq_abs, sq_abs, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      change (1 / 4 : ℝ) * ((-100 + (1 / 10 : ℝ) * w 0) - (-|w 0|)) ^ 2 +
        (1 / 4 : ℝ) * ((100 + (1 / 10 : ℝ) * w 0) - |w 0|) ^ 2 = _
      nlinarith [sq_abs (w 0)]]
  rw [lintegral_nu1_quad _ _ _ _ fun r ↦ by
    nlinarith [sq_abs r, sq_nonneg (100 - |r|), sq_nonneg r], ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private lemma erratum2_nuB_lower_bound :
    ENNReal.ofReal (2500 + 1 / Real.pi - 1 / 200 - 50 * Real.sqrt (2 / Real.pi)) ≤
      ∑ k : Fin 2, ENNReal.ofReal (tauHalf k) *
        phiTransportCost phiSq (![nu0_e2, nu1_e2] k) nuB_e2 := by
  have : IsProbabilityMeasure nu0_e2 := isProbabilityMeasure_half_add_half _ _
  have : IsProbabilityMeasure nuB_e2 := isProbabilityMeasure_half_add_half _ _
  obtain ⟨hint_ν₀, hI₀⟩ := integral_abs_symm_mix 100 (S := S0_e2)
    (Matrix.PosSemidef.one.smul (by norm_num))
  obtain ⟨hint_νB, hIB⟩ := integral_abs_symm_mix 50 (S := SB_e2)
    (Matrix.PosSemidef.one.smul (by norm_num))
  have hint_ν₁ : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) nu1_e2 :=
    ((ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 1))) (i := 0) Matrix.PosDef.one.posSemidef).integrable_comp
      continuous_abs.aestronglyMeasurable).2 (TauCeti.Probability.integrable_abs_gaussianReal _ _)
  have hI₁ : ∫ x, |x 0| ∂nu1_e2 = Real.sqrt (2 / Real.pi) := by
    rw [← integral_map measurable_e1_eval0.aemeasurable continuous_abs.aestronglyMeasurable,
      map_eval0_nu1_e2, TauCeti.Probability.integral_abs_gaussianReal]; norm_num
  have hIB_le : ∫ x, |x 0| ∂nuB_e2 ≤ 50 + 1 / 10000 := by
    rw [hIB]; have hle := integral_abs_sub_le_fourth_moment 50 (by norm_num) (SB_e2 0 0).toNNReal
    rw [show ((SB_e2 0 0).toNNReal : ℝ) = 121 / 400 by simp [SB_e2]; norm_num] at hle; linarith
  have hW0_lb := (ENNReal.ofReal_le_ofReal (show 2500 - 1 / 100 ≤ _ by
    linarith [hI₀.symm ▸ le_integral_abs_gaussianReal 100 (S0_e2 0 0).toNNReal])).trans
    (phiTransportCost_ge_of_linear_abs hint_ν₀ hint_νB 50)
  have hW1_lb := (ENNReal.ofReal_le_ofReal (show (50 - Real.sqrt (2 / Real.pi)) ^ 2 ≤ _ by
    rw [hI₁]; nlinarith [sqrt_two_div_pi_lt_one,
      hIB.symm ▸ le_integral_abs_gaussianReal 50 (SB_e2 0 0).toNNReal])).trans
    (phiTransportCost_ge_of_linear_abs hint_ν₁ hint_νB (Real.sqrt (2 / Real.pi) - 50))
  rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, tauHalf]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hW0_lb zero_le)
    (mul_le_mul_of_nonneg_left hW1_lb zero_le))
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [sub_sq, Real.sq_sqrt (div_nonneg zero_le_two Real.pi_pos.le)]; ring

/-- Counterexample to free vs. mixture-restricted barycenter equivalence: on
`EuclideanSpace ℝ (Fin 1)` with `A` the family of nondegenerate 1-dimensional Gaussians, `K = 2`,
`τ = ![1/2, 1/2]`, `φ t = t ^ 2`, and `T z = (1/2) • (z 0 + z 1)`, let
`ν₀ = (1/2) N(-100, 1/100) + (1/2) N(100, 1/100)` and `ν₁ = N(0, 1)`. The mixture barycenter
formula produces `ν_B = (1/2) N(-50, (11/20)^2) + (1/2) N(50, (11/20)^2)`, which is a
mixture-restricted barycenter (`IsMixturePhiWassersteinBarycenter`), yet there exists a non-mixture
probability measure `ν_free` attaining a strictly smaller free `W₂` barycenter objective, so
`¬ IsPhiWassersteinBarycenter φ τ ![ν₀, ν₁] ν_B`. -/
theorem erratum_multimarginal_free_vs_mixture_barycenter :
    let X := EuclideanSpace ℝ (Fin 1)
    let e1 : ℝ → X := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
    let A : Set (Measure X) :=
      {m | ∃ (μ₀ : X) (S : Matrix (Fin 1) (Fin 1) ℝ), S.PosDef ∧ m = multivariateGaussian μ₀ S}
    let φ : ℝ → ℝ := fun t ↦ t ^ 2
    let τ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let T : (Fin 2 → X) → X := fun z ↦ (1 / 2 : ℝ) • (z 0 + z 1)
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let SB : Matrix (Fin 1) (Fin 1) ℝ := (121 / 400 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let ν₀ : Measure X := ENNReal.ofReal (1 / 2) • multivariateGaussian (e1 (-100)) S₀ +
      ENNReal.ofReal (1 / 2) • multivariateGaussian (e1 100) S₀
    let ν₁ : Measure X := multivariateGaussian 0 S₁
    let νB : Measure X := ENNReal.ofReal (1 / 2) • multivariateGaussian (e1 (-50)) SB +
      ENNReal.ofReal (1 / 2) • multivariateGaussian (e1 50) SB
    IsIdentifiableMixtureFamily A ∧ Real.IsMatkowskiMinkowski φ ∧
      (∀ m ∈ A, HasFinitePhiMoment φ m) ∧ IsWeightVec τ ∧
      IsUniqueContinuousBarycenterMap φ τ T ∧
      IsMixturePhiWassersteinBarycenter A φ τ ![ν₀, ν₁] νB ∧
      (∃ ν_free : Measure X, IsProbabilityMeasure ν_free ∧
        ∑ k : Fin 2, ENNReal.ofReal (τ k) * phiTransportCost φ (![ν₀, ν₁] k) ν_free <
          ∑ k : Fin 2, ENNReal.ofReal (τ k) * phiTransportCost φ (![ν₀, ν₁] k) νB) ∧
      ¬ IsPhiWassersteinBarycenter φ τ ![ν₀, ν₁] νB := by
  intro X e1' A φ τ T S₀ S₁ SB ν₀ ν₁ νB
  obtain ⟨ν_free, hprob_free, hfree_ub⟩ := erratum2_free_upper_bound
  have hstrict : ∑ k : Fin 2, ENNReal.ofReal (τ k) * phiTransportCost φ (![ν₀, ν₁] k) ν_free <
      ∑ k : Fin 2, ENNReal.ofReal (τ k) * phiTransportCost φ (![ν₀, ν₁] k) νB :=
    lt_of_le_of_lt hfree_ub (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff
      (by nlinarith [sqrt_two_div_pi_lt_one, div_pos one_pos Real.pi_pos])).mpr (by
        have : (103 / 400 : ℝ) < 1 / Real.pi :=
          (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])
        linarith)) erratum2_nuB_lower_bound)
  exact ⟨isIdentifiableMixtureFamily_multivariateGaussian_posDef, phi_sq_isMatkowskiMinkowski,
    by rintro m ⟨m₀, S, hS, rfl⟩
       exact hasFinitePhiMoment_sq_multivariateGaussian_fin1 m₀ hS.posSemidef,
    tauHalf_isWeightVec, midpoint_isUniqueContinuousBarycenterMap,
    erratum2_nuB_isMixtureBarycenter, ⟨ν_free, hprob_free, hstrict⟩,
    fun hfree ↦ not_le_of_gt hstrict
      (((isPhiWassersteinBarycenter_iff _ _ _ _).mp hfree).2 ν_free hprob_free)⟩

end ErratumFreeVsMixtureBarycenter

/-! ### 2. Concrete `Fin 2` Non-Vacuity Witness -/

section ConcreteWitness

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `K = 2`, `φ x = x ^ 2`,
`τ = ![1/2, 1/2]`, `T z = (1/2) • (z 0 + z 1)`, and non-uniform Dirac mixtures
`ν₀ = (1/3) δ_{(0,0)} + (2/3) δ_{(2,0)}` and `ν₁ = (1/3) δ_{(0,2)} + (2/3) δ_{(2,2)}`: the
diagonal multi-coupling has sparse support cardinality `2 ≤ 3`, attains the exact multimarginal
mixture cost `1`, and pushes forward to the mixture-restricted barycenter
`νB = (1/3) δ_{(0,1)} + (2/3) δ_{(2,1)}`. -/
theorem multimarginal_dirac_fin_two_witness :
    let X := EuclideanSpace ℝ (Fin 2)
    let A : Set (Measure X) := Set.range Measure.dirac
    let φ : ℝ → ℝ := fun t ↦ t ^ 2
    let τ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let T : (Fin 2 → X) → X := fun z ↦ (1 / 2 : ℝ) • (z 0 + z 1)
    let p0 : X := WithLp.toLp 2 ![0, 0]
    let p1 : X := WithLp.toLp 2 ![2, 0]
    let q0 : X := WithLp.toLp 2 ![0, 2]
    let q1 : X := WithLp.toLp 2 ![2, 2]
    let b0 : X := WithLp.toLp 2 ![0, 1]
    let b1 : X := WithLp.toLp 2 ![2, 1]
    let lam : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ ↦ ![1 / 3, 2 / 3]
    let ν₀ : Measure X := ENNReal.ofReal (1 / 3) • Measure.dirac p0 +
      ENNReal.ofReal (2 / 3) • Measure.dirac p1
    let ν₁ : Measure X := ENNReal.ofReal (1 / 3) • Measure.dirac q0 +
      ENNReal.ofReal (2 / 3) • Measure.dirac q1
    let νB : Measure X := ENNReal.ofReal (1 / 3) • Measure.dirac b0 +
      ENNReal.ofReal (2 / 3) • Measure.dirac b1
    let w_diag : (∀ _ : Fin 2, Fin 2) → ℝ := fun j ↦ if j 0 = j 1 then lam 0 (j 0) else 0
    IsIdentifiableMixtureFamily A ∧ Real.IsMatkowskiMinkowski φ ∧
      (∀ m ∈ A, HasFinitePhiMoment φ m) ∧ IsWeightVec τ ∧
      IsUniqueContinuousBarycenterMap φ τ T ∧ IsDiscreteMultiCoupling lam w_diag ∧
      (Finset.univ.filter (fun j ↦ w_diag j ≠ 0)).card = 2 ∧
      admissibleMultiMixtureCost A φ τ T ![ν₀, ν₁] = 1 ∧
      IsMixturePhiWassersteinBarycenter A φ τ ![ν₀, ν₁] νB := by
  intro X A φ τ T p0 p1 q0 q1 b0 b1 lam ν₀ ν₁ νB w_diag
  have hT_m : Measurable T := ((isBorelBarycenterMap_iff φ τ T).mp midpoint_isBorelBarycenterMap).1
  have hp : ∀ k : Fin 2, IsPosWeightVec (lam k) := fun k ↦ (isPosWeightVec_iff (lam k)).mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [lam], by norm_num [lam, Fin.sum_univ_two]⟩
  let pts : Fin 2 → Fin 2 → X := ![![p0, p1], ![q0, q1]]
  let μ : ∀ _ : Fin 2, Fin 2 → A := fun k jk ↦ ⟨Measure.dirac (pts k jk), ⟨pts k jk, rfl⟩⟩
  have hν_repr (k : Fin 2) :
      ![ν₀, ν₁] k = ∑ jk : Fin 2, ENNReal.ofReal (lam k jk) • (μ k jk).1 := by
    fin_cases k <;> simp [ν₀, ν₁, lam, μ, pts, Fin.sum_univ_two]
  let νM : Fin 2 → mixtureFamily A := fun k ↦ ⟨![ν₀, ν₁] k, mem_mixtureFamily_iff.mpr
    ⟨2, inferInstance, fun jk ↦ (μ k jk).1, lam k, fun jk ↦ (μ k jk).2, (hp k).isWeightVec,
      hν_repr k⟩⟩
  have hw_diag : IsDiscreteMultiCoupling lam w_diag :=
    isDiscreteMultiCoupling_diag (p := ![1 / 3, 2 / 3]) fun i ↦ (hp 0).isWeightVec.nonneg i
  have htuple (j : ∀ _ : Fin 2, Fin 2) : (fun k : Fin 2 ↦ (μ k (j k)).1) =
      ![Measure.dirac (pts 0 (j 0)), Measure.dirac (pts 1 (j 1))] := by
    funext k; fin_cases k <;> rfl
  have hphi_atom (j : ∀ _ : Fin 2, Fin 2) :
      φ (multiPhiWassersteinDist φ τ T (fun k ↦ (μ k (j k)).1)) = if j 0 = j 1 then 1 else 2 := by
    rw [htuple j]; change multiPhiWassersteinDist phiSq tauHalf Tmid _ ^ 2 = _
    rw [(dirac_finTwo_multi_eval (pts 0 (j 0)) (pts 1 (j 1))).1]
    rcases fin_two_eq_zero_or_one (j 0) with h0 | h0 <;>
      rcases fin_two_eq_zero_or_one (j 1) with h1 | h1 <;>
      simp only [h0, h1, pts, p0, p1, q0, q1, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        rw [dist_sq_toLp2] <;> norm_num
  have hobj_diag : discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w_diag = 1 := by
    rw [discreteMultiMixtureObj_def]
    simp_rw [show ∀ j : ∀ _ : Fin 2, Fin 2,
      w_diag j * φ (multiPhiWassersteinDist φ τ T (fun k ↦ (μ k (j k)).1)) = w_diag j from
      fun j ↦ by rw [hphi_atom j]; dsimp only [w_diag]; split_ifs <;> ring]
    exact isDiscreteMultiCoupling_sum_eq_one (fun k ↦ (hp k).isWeightVec) hw_diag
  have hw_min : IsMinOn (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1))
      {w' | IsDiscreteMultiCoupling lam w'} w_diag := fun w' hw' ↦ by
    change discreteMultiMixtureObj φ τ T _ w_diag ≤ discreteMultiMixtureObj φ τ T _ w'
    rw [hobj_diag, discreteMultiMixtureObj_def,
      ← isDiscreteMultiCoupling_sum_eq_one (fun k ↦ (hp k).isWeightVec) hw']
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hphi_atom j]; nth_rw 1 [← mul_one (w' j)]
    exact mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
      (((isDiscreteMultiCoupling_iff_sum lam w').mp hw').1 j)
  let γ_atom : (∀ _ : Fin 2, Fin 2) → Measure (Fin 2 → X) :=
    fun j ↦ Measure.dirac ![pts 0 (j 0), pts 1 (j 1)]
  have hmix := isMixturePhiWassersteinBarycenter_map_borelBarycenter
    isIdentifiableMixtureFamily_dirac phi_sq_isMatkowskiMinkowski dirac_hasFinitePhiMoment_sq
    tauHalf_isWeightVec midpoint_isBorelBarycenterMap (ν := νM) (γ_atom := γ_atom)
    (fun k ↦ (hp k).isWeightVec) hν_repr hw_diag hw_min
    (fun j ↦ by rw [htuple j]; exact (dirac_finTwo_multi_eval _ _).2.1)
    (fun j ↦ by rw [htuple j]; exact (dirac_finTwo_multi_eval _ _).2.2)
    (fun j ↦ by rw [Measure.map_dirac' hT_m]; exact ⟨_, rfl⟩)
  have hνB_eq : (∑ j : ∀ _ : Fin 2, Fin 2, ENNReal.ofReal (w_diag j) • (γ_atom j).map T) = νB := by
    have hmap (j : ∀ _ : Fin 2, Fin 2) : (γ_atom j).map T =
        Measure.dirac (T ![pts 0 (j 0), pts 1 (j 1)]) := Measure.map_dirac' hT_m _
    simp_rw [hmap]; rw [← finTwoProdEquivPi.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hT00 : T ![p0, q0] = b0 := by
      ext i; fin_cases i <;>
        [change (1 / 2 : ℝ) * (0 + 0) = 0; change (1 / 2 : ℝ) * (0 + 2) = 1] <;> norm_num
    have hT11 : T ![p1, q1] = b1 := by
      ext i; fin_cases i <;>
        [change (1 / 2 : ℝ) * (2 + 2) = 2; change (1 / 2 : ℝ) * (0 + 2) = 1] <;> norm_num
    simp [w_diag, finTwoProdEquivPi, lam, pts, hT00, hT11, νB]
  have hcost_eq : admissibleMultiMixtureCost A φ τ T ![ν₀, ν₁] = 1 := by
    change admissibleMultiMixtureCost A φ τ T (fun k ↦ (νM k).1) = 1
    have hinf : sInf ((discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1)) ''
        {w' | IsDiscreteMultiCoupling lam w'}) = 1 :=
      le_antisymm (csInf_le ⟨1, by rintro _ ⟨w', hw', rfl⟩; exact hobj_diag ▸ hw_min hw'⟩
        ⟨w_diag, hw_diag, hobj_diag⟩) (le_csInf ⟨1, ⟨w_diag, hw_diag, hobj_diag⟩⟩
        (by rintro _ ⟨w', hw', rfl⟩; exact hobj_diag ▸ hw_min hw'))
    rw [admissibleMultiMixtureCost_eq_ofReal_phi_discrete isIdentifiableMixtureFamily_dirac
        phi_sq_isMatkowskiMinkowski dirac_hasFinitePhiMoment_sq tauHalf_isWeightVec
        midpoint_isBorelBarycenterMap νM (fun k ↦ (hp k).isWeightVec) hν_repr,
      discreteMultiMixtureDist_def, Real.apply_invNonneg phi_sq_isMatkowskiMinkowski.bijOn
        (hinf.symm ▸ zero_le_one), hinf, ENNReal.ofReal_one]
  have hcard : (Finset.univ.filter (fun j : ∀ _ : Fin 2, Fin 2 ↦ w_diag j ≠ 0)).card = 2 := by
    rw [show Finset.univ.filter (fun j : ∀ _ : Fin 2, Fin 2 ↦ w_diag j ≠ 0) =
        {fun _ ↦ 0, fun _ ↦ 1} by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, w_diag]
      refine ⟨fun hne ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp [lam]⟩
      have heq : j 0 = j 1 := by by_contra h; exact hne (by simp [h])
      rcases fin_two_eq_zero_or_one (j 0) with h0 | h0
      · exact Or.inl (funext fun k ↦ by fin_cases k <;> [exact h0; exact heq.symm.trans h0])
      · exact Or.inr (funext fun k ↦ by fin_cases k <;> [exact h0; exact heq.symm.trans h0]),
      Finset.card_pair]; exact fun h ↦ absurd (congrFun h 0) (by decide)
  exact ⟨isIdentifiableMixtureFamily_dirac, phi_sq_isMatkowskiMinkowski,
    dirac_hasFinitePhiMoment_sq, tauHalf_isWeightVec, midpoint_isUniqueContinuousBarycenterMap,
    hw_diag, hcard, hcost_eq, hνB_eq ▸ hmix.2.2.1⟩

end ConcreteWitness

end Papers.arxiv_2606_26482

end
