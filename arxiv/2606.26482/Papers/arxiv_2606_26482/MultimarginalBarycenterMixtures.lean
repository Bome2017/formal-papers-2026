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

public import Papers.arxiv_2606_26482.MultimarginalEquivalence

import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.MatkowskiMinkowski.Generators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2606_26482.TwoMarginalEquivalence
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Sparsity of Multimarginal Mixture Minimizers and Mixture-Restricted Barycenters

Formalizes Parts 3–4 of Theorem 4.6 (Section 4.2) of Luo and Zhang (*Minkowski-Type Wasserstein
Metrics and Barycenters for Location-Scale Mixtures with Application to Domain Adaptation*,
`arXiv:2606.26482v1`), together with the counterexample to the literal any-minimizer sparsity claim
in Theorem 4.6, under standard Lean axioms inside `namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Sparse optimal multi-couplings**: `exists_sparse_isMinOn_discreteMultiObj`,
  `exists_sparse_admissibleMultiMixture_minimizer`.
- **Erratum 1 (any-minimizer sparsity)**: `erratum_multimarginal_any_minimizer_sparsity`.
- **Mixture-restricted barycenters**: `IsMixturePhiWassersteinBarycenter`,
  `isMixturePhiWassersteinBarycenter_def`, `isMixturePhiWassersteinBarycenter_iff`,
  `map_borelBarycenter_mixture_eq`, `admissibleMultiMixtureCost_le_sum_admissibleMixtureCost`,
  `isMixturePhiWassersteinBarycenter_map_borelBarycenter`,
  `exists_mixtureBarycenter_decomp_of_isMixturePhiWassersteinBarycenter`.

## Source correspondence & errata

- `ex_article_my.tex` (`arXiv:2606.26482v1`), Section 4.2
  (`\label{thm:multimarginal equivalent}`, `\label{eq:barycenter mixture}`, lines 843–856).
- Erratum 1 (line 847): the literal statement asserts *any* minimizer has at most `∑ J_k - K + 1`
  nonzeros; `erratum_multimarginal_any_minimizer_sparsity` refutes this (`4 > 3` nonzeros on `ℝ²`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

/-! ### 0. Shared Private Helpers -/

section SharedHelpers

private abbrev phiSq : ℝ → ℝ := fun t ↦ t ^ 2
private abbrev tauHalf : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private abbrev Tmid {ι : Type*} : (Fin 2 → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι :=
  fun z ↦ (1 / 2 : ℝ) • (z 0 + z 1)

private lemma phi_sq_isMatkowskiMinkowski : Real.IsMatkowskiMinkowski phiSq := by
  convert Real.isMatkowskiMinkowski_rpow (by norm_num : (1 : ℝ) ≤ 2) using 2; norm_num

private lemma tauHalf_isWeightVec : IsWeightVec tauHalf :=
  ⟨fun i ↦ by fin_cases i <;> norm_num [tauHalf], by norm_num [tauHalf]⟩

private lemma measurable_phi_edist {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) :
    Measurable fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2) :=
  ((Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).comp continuous_edist).measurable

private lemma measurable_phi_edist_comp {α X : Type*} [MeasurableSpace α] [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {f g : α → X} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ Real.applyENNReal φ (edist (f a) (g a)) :=
  (Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).measurable.comp (hf.edist hg)

private lemma sum_pi_eq_sum_filter {α : Type*} [AddCommMonoid α] {K : ℕ} {J : Fin K → ℕ}
    (k : Fin K) (f : (∀ r, Fin (J r)) → α) :
    (∑ j : ∀ r, Fin (J r), f j) =
      ∑ jk : Fin (J k), ∑ j ∈ Finset.univ.filter (fun j : ∀ r, Fin (J r) ↦ j k = jk), f j := by
  classical
  conv_lhs =>
    rw [show (Finset.univ : Finset (∀ r, Fin (J r))) =
        Finset.univ.biUnion (fun jk : Fin (J k) ↦ Finset.univ.filter fun j ↦ j k = jk) by
      ext j; simp]
  exact Finset.sum_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun j ha hb ↦
    hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

private lemma sum_pi_smul_of_marg {β : Type*} [AddCommMonoid β] [Module ℝ≥0∞ β] {K : ℕ}
    {J : Fin K → ℕ} (k : Fin K) {W : (∀ r, Fin (J r)) → ℝ} (hW : ∀ j, 0 ≤ W j)
    {u : Fin (J k) → ℝ}
    (hm : ∀ jk, (∑ j ∈ Finset.univ.filter (fun j : ∀ r, Fin (J r) ↦ j k = jk), W j) = u jk)
    (g : Fin (J k) → β) :
    (∑ j : ∀ r, Fin (J r), ENNReal.ofReal (W j) • g (j k)) =
      ∑ jk : Fin (J k), ENNReal.ofReal (u jk) • g jk := by
  classical
  rw [sum_pi_eq_sum_filter k]
  refine Finset.sum_congr rfl fun jk _ ↦ ?_
  rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]), ← Finset.sum_smul,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hW j, hm jk]

private lemma continuous_discreteMultiMixtureObj' {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X)
    {J : Fin K → ℕ} (μ : ∀ k, Fin (J k) → Measure X) :
    Continuous (discreteMultiMixtureObj φ τ T μ) := by
  rw [show discreteMultiMixtureObj φ τ T μ = fun w : (∀ k, Fin (J k)) → ℝ ↦
      ∑ j : ∀ k, Fin (J k), w j * φ (multiPhiWassersteinDist φ τ T (fun k ↦ μ k (j k))) from
    funext fun w ↦ discreteMultiMixtureObj_def φ τ T μ w]
  exact continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).mul continuous_const

private lemma phi_multiPhiWassersteinDist_nonneg {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} (τ : Fin K → ℝ)
    (T : (Fin K → X) → X) (ν : Fin K → Measure X) :
    0 ≤ φ (multiPhiWassersteinDist φ τ T ν) := by
  apply hφ.bijOn.mapsTo; rw [multiPhiWassersteinDist_def]; exact ENNReal.toReal_nonneg

private lemma admissibleMultiMixtureCost_eq_ofReal_discreteObj_of_isMinOn {X : Type*}
    [MetricSpace X] [ProperSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set (Measure X)} (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {K : ℕ} [NeZero K]
    {τ : Fin K → ℝ} (hτ : IsWeightVec τ) {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T)
    {ν : Fin K → mixtureFamily A} {J : Fin K → ℕ} {lam : ∀ k, Fin (J k) → ℝ}
    (hlam : ∀ k, IsWeightVec (lam k)) {μ : ∀ k, Fin (J k) → A}
    (hν : ∀ k, (ν k).1 = ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1)
    {w : (∀ k, Fin (J k)) → ℝ} (hw : IsDiscreteMultiCoupling lam w)
    (hw_min : IsMinOn (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1))
      {w' | IsDiscreteMultiCoupling lam w'} w) :
    admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1) =
      ENNReal.ofReal (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w) := by
  have hcomp := (isCompact_setOf_isDiscreteMultiCoupling lam hlam).image
    (continuous_discreteMultiMixtureObj' φ τ T (fun k jk ↦ (μ k jk).1))
  have hs_nn : 0 ≤ sInf ((discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1)) ''
      {w' | IsDiscreteMultiCoupling lam w'}) := Real.sInf_nonneg (by
    rintro _ ⟨v, hv, rfl⟩; rw [discreteMultiMixtureObj_def]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (((isDiscreteMultiCoupling_iff_sum lam v).mp hv).1 j)
        (phi_multiPhiWassersteinDist_nonneg hφ τ T _))
  have hinf_eq : discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w =
      sInf ((discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1)) ''
        {w' | IsDiscreteMultiCoupling lam w'}) :=
    le_antisymm (le_csInf ⟨_, ⟨w, hw, rfl⟩⟩ (by rintro _ ⟨w', hw', rfl⟩; exact hw_min hw'))
      (csInf_le hcomp.bddBelow ⟨w, hw, rfl⟩)
  rw [admissibleMultiMixtureCost_eq_ofReal_phi_discrete hId hφ hA hτ hT ν hlam hν,
    discreteMultiMixtureDist_def, Real.apply_invNonneg hφ.bijOn hs_nn, ← hinf_eq]

private lemma ofReal_barycenterPointObj {X : Type*} [MetricSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    (x : Fin K → X) (y : X) :
    ENNReal.ofReal (barycenterPointObj φ τ x y) =
      ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (x k)) := by
  rw [barycenterPointObj_apply, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    mul_nonneg (hτ.nonneg k) (hφ.bijOn.mapsTo dist_nonneg)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ENNReal.ofReal_mul (hτ.nonneg k), edist_dist, Real.applyENNReal_ofReal φ dist_nonneg]

private lemma dirac_eq_dirac_imp {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {a b : X} (h : Measure.dirac a = Measure.dirac b) : a = b := by
  have h1 := congrArg (fun m : Measure X ↦ m {a}) h
  simp only [Measure.dirac_apply' _ (measurableSet_singleton a),
    Set.indicator_of_mem (Set.mem_singleton a), Pi.one_apply] at h1
  by_contra hne
  rw [Set.indicator_of_notMem (show b ∉ ({a} : Set X) from fun hb ↦ hne hb.symm)] at h1
  exact one_ne_zero h1

private lemma isPhiWassersteinBarycenter_of_eq_multiPhiTransportCost {X : Type*} [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T) {μ : Fin K → Measure X}
    [∀ k, IsProbabilityMeasure (μ k)] {γ : Measure (Fin K → X)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    (hopt : ∫⁻ x, barycenterMapCost φ τ T x ∂γ = multiPhiTransportCost φ τ T μ) :
    IsPhiWassersteinBarycenter φ τ μ (γ.map T) :=
  (isPhiWassersteinBarycenter_map_borelBarycenter hφ hτ hγ (fun γ' hγ' ↦ by
    change barycenterMultiCost φ τ γ ≤ barycenterMultiCost φ τ γ'
    rw [← lintegral_barycenterMapCost_eq_barycenterMultiCost hφ hτ hT γ,
      ← lintegral_barycenterMapCost_eq_barycenterMultiCost hφ hτ hT γ', hopt,
      multiPhiTransportCost_def]
    exact iInf₂_le γ' hγ') hT).1

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma midpoint_isUniqueContinuousBarycenterMap {ι : Type*} [Fintype ι] :
    IsUniqueContinuousBarycenterMap phiSq tauHalf (Tmid (ι := ι)) := by
  have hident (z : Fin 2 → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
      barycenterPointObj phiSq tauHalf z y =
        barycenterPointObj phiSq tauHalf z (Tmid z) + ‖y - Tmid z‖ ^ 2 := by
    simp only [barycenterPointObj_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, dist_eq_norm, phiSq, tauHalf]
    rw [show y - z 0 = (y - Tmid z) + (Tmid z - z 0) by abel,
      show y - z 1 = (y - Tmid z) + (Tmid z - z 1) by abel, norm_add_sq_real, norm_add_sq_real]
    have hlin : ⟪y - Tmid z, Tmid z - z 0⟫_ℝ + ⟪y - Tmid z, Tmid z - z 1⟫_ℝ = 0 := by
      rw [← inner_add_right,
        show (Tmid z - z 0) + (Tmid z - z 1) = 0 by ext i; simp [Tmid]; ring, inner_zero_right]
    linarith
  rw [isUniqueContinuousBarycenterMap_iff]
  refine ⟨by fun_prop, fun z y ↦ by rw [hident z y]; linarith [sq_nonneg ‖y - Tmid z‖],
    fun z y hy ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [hy (Tmid z), hident z y]) (sq_nonneg _))))⟩

private lemma midpoint_isBorelBarycenterMap {ι : Type*} [Fintype ι] :
    IsBorelBarycenterMap phiSq tauHalf (Tmid (ι := ι)) := by
  have hu := (isUniqueContinuousBarycenterMap_iff _ _ _).mp
    (midpoint_isUniqueContinuousBarycenterMap (ι := ι))
  exact (isBorelBarycenterMap_iff _ _ _).mpr ⟨hu.1.measurable, hu.2.1⟩

private lemma barycenterMapCost_midpoint_eq {ι : Type*} [Fintype ι]
    (z : Fin 2 → EuclideanSpace ℝ ι) :
    barycenterMapCost phiSq tauHalf Tmid z =
      ENNReal.ofReal ((1 / 4 : ℝ) * dist (z 0) (z 1) ^ 2) := by
  rw [barycenterMapCost_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, edist_dist,
    Real.applyENNReal_ofReal _ dist_nonneg, phiSq, tauHalf]
  have hd0 : dist (z 0) (Tmid z) = (1 / 2 : ℝ) * dist (z 0) (z 1) := by
    rw [dist_eq_norm, dist_eq_norm,
      show z 0 - Tmid z = (1 / 2 : ℝ) • (z 0 - z 1) by ext i; simp [Tmid]; ring,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hd1 : dist (z 1) (Tmid z) = (1 / 2 : ℝ) * dist (z 0) (z 1) := by
    rw [dist_eq_norm, dist_eq_norm,
      show z 1 - Tmid z = (-(1 / 2 : ℝ)) • (z 0 - z 1) by ext i; simp [Tmid]; ring,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
  rw [hd0, hd1, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma measurable_barycenterMapCost_midpoint {ι : Type*} [Fintype ι] :
    Measurable (barycenterMapCost phiSq tauHalf (Tmid (ι := ι))) := by
  rw [show barycenterMapCost phiSq tauHalf Tmid =
      fun z : Fin 2 → EuclideanSpace ℝ ι ↦ ENNReal.ofReal ((1 / 4 : ℝ) * dist (z 0) (z 1) ^ 2) from
    funext barycenterMapCost_midpoint_eq]
  fun_prop

private lemma isMultiCoupling_dirac_finTwo_eq {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : Fin 2 → X) {γ : Measure (Fin 2 → X)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ (fun k ↦ Measure.dirac (x k))) :
    γ = Measure.dirac x := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  have hcompl : γ ({x}ᶜ) = 0 := le_antisymm (by
    have hsub : ({x}ᶜ : Set (Fin 2 → X)) ⊆
        (Function.eval 0 ⁻¹' ({x 0}ᶜ)) ∪ (Function.eval 1 ⁻¹' ({x 1}ᶜ)) := fun z hz ↦ by
      by_contra hnot; rw [mem_union, not_or] at hnot
      exact hz (by ext k; fin_cases k <;> [exact of_not_not hnot.1; exact of_not_not hnot.2])
    calc γ ({x}ᶜ) ≤ γ (Function.eval 0 ⁻¹' ({x 0}ᶜ)) + γ (Function.eval 1 ⁻¹' ({x 1}ᶜ)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = (γ.map (Function.eval 0)) ({x 0}ᶜ) + (γ.map (Function.eval 1)) ({x 1}ᶜ) := by
          rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _).compl,
            Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _).compl]
      _ = 0 := by
          rw [hγ.marginal_eq 0, hγ.marginal_eq 1,
            Measure.dirac_apply' _ (measurableSet_singleton _).compl,
            Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp) zero_le
  ext s hs; rw [Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s
  · have hcs : γ sᶜ = 0 := measure_mono_null (t := {x}ᶜ)
      (fun z hz hzx ↦ hz ((Set.mem_singleton_iff.mp hzx).symm ▸ hx)) hcompl
    have huniv : γ s + γ sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
    rw [Set.indicator_of_mem hx, Pi.one_apply]; rwa [hcs, add_zero] at huniv
  · rw [Set.indicator_of_notMem hx]
    exact measure_mono_null (t := {x}ᶜ)
      (fun z hzs hzx ↦ hx (Set.mem_singleton_iff.mp hzx ▸ hzs)) hcompl

private lemma dirac_finTwo_multi_eval {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℝ ι) :
    multiPhiTransportCost phiSq tauHalf Tmid ![Measure.dirac a, Measure.dirac b] =
        ENNReal.ofReal ((1 / 4 : ℝ) * dist a b ^ 2) ∧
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
    rw [isMultiCoupling_dirac_finTwo_eq ![a, b] (γ := γ)
      ⟨fun k ↦ by rw [hγ.marginal_eq k]; fin_cases k <;> rfl⟩, hint]
  have h1 := multiPhiTransportCost_eq_applyENNReal phi_sq_isMatkowskiMinkowski tauHalf_isWeightVec
    midpoint_isBorelBarycenterMap (μ := ![Measure.dirac a, Measure.dirac b]) (fun k ↦ by
      fin_cases k <;> exact hasFinitePhiMoment_dirac phi_sq_isMatkowskiMinkowski _)
  rw [hcost] at h1
  exact ⟨hcost, ((ENNReal.ofReal_eq_ofReal_iff (by positivity)
    (phi_multiPhiWassersteinDist_nonneg phi_sq_isMatkowskiMinkowski _ _ _)).mp h1).symm,
    hmc, hint.trans hcost.symm⟩

private lemma dist_sq_toLp2 (a b c d : ℝ) :
    dist (WithLp.toLp 2 (![a, b] : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 (![c, d] : Fin 2 → ℝ)) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma dirac_hasFinitePhiMoment_sq {ι : Type*} [Fintype ι] :
    ∀ m ∈ Set.range (Measure.dirac : EuclideanSpace ℝ ι → _), HasFinitePhiMoment phiSq m := by
  rintro m ⟨x, rfl⟩; exact hasFinitePhiMoment_dirac phi_sq_isMatkowskiMinkowski x

end SharedHelpers

/-! ### 1. Sparsity of Optimal Discrete and Admissible Multi-Couplings -/

section SparseMinimizers

private lemma card_reduced_sigma {K : ℕ} [NeZero K] {J : Fin K → ℕ} (z : ∀ k : Fin K, Fin (J k)) :
    Fintype.card {p : Σ k : Fin K, Fin (J k) // p.1 = 0 ∨ p.2 ≠ z p.1} =
      (∑ k : Fin K, J k) - K + 1 := by
  classical
  let P : (Σ k : Fin K, Fin (J k)) → Prop := fun p ↦ p.1 = 0 ∨ p.2 ≠ z p.1
  change Fintype.card {p : Σ k : Fin K, Fin (J k) // P p} = (∑ k : Fin K, J k) - K + 1
  have hle := Fintype.card_subtype_le P; have hce := Fintype.card_subtype_compl P
  have heq : {p : Σ k : Fin K, Fin (J k) // ¬ P p} ≃ {k : Fin K // k ≠ 0} :=
    { toFun := fun p ↦ ⟨p.1.1, fun hk ↦ p.2 (Or.inl hk)⟩
      invFun := fun k ↦ ⟨⟨k.1, z k.1⟩, fun h ↦ h.elim k.2 fun hne ↦ hne rfl⟩
      left_inv := fun ⟨⟨k, jk⟩, hp⟩ ↦ by
        have hjk : jk = z k := by by_contra hne; exact hp (Or.inr hne)
        subst hjk; rfl
      right_inv := fun _ ↦ rfl }
  have hcc : Fintype.card {p : Σ k : Fin K, Fin (J k) // ¬ P p} = K - 1 := by
    rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_fin]
    have : Fintype.card {k : Fin K // k = 0} = 1 := by simp
    omega
  have htot : Fintype.card (Σ k : Fin K, Fin (J k)) = ∑ k : Fin K, J k := by
    simp [Fintype.card_sigma, Fintype.card_fin]
  have hge : K ≤ ∑ k : Fin K, J k :=
    (by simp : K = ∑ _k : Fin K, 1).trans_le (Finset.sum_le_sum fun k _ ↦ Fin.pos (z k))
  have hKp : 1 ≤ K := Nat.pos_of_ne_zero (NeZero.ne K)
  omega

private lemma exists_nonzero_zero_marginals_on_support {K : ℕ} [NeZero K] {J : Fin K → ℕ}
    (z : ∀ k : Fin K, Fin (J k)) {S : Finset (∀ k, Fin (J k))}
    (hcard : (∑ k : Fin K, J k) - K + 1 < S.card) :
    ∃ u : (∀ k, Fin (J k)) → ℝ, u ≠ 0 ∧ (∀ j, j ∉ S → u j = 0) ∧
      ∀ (k : Fin K) (jk : Fin (J k)),
        (∑ j ∈ Finset.univ.filter (fun j : ∀ m, Fin (J m) ↦ j k = jk), u j) = 0 := by
  classical
  let R := {p : Σ k : Fin K, Fin (J k) // p.1 = 0 ∨ p.2 ≠ z p.1}
  let M : (S → ℝ) →ₗ[ℝ] (R → ℝ) :=
    { toFun := fun v p ↦ ∑ j ∈ Finset.univ.filter (fun j : S ↦ j.1 p.1.1 = p.1.2), v j
      map_add' := fun _ _ ↦ by ext p; simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext p; simp [Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker M) := by
    have := LinearMap.finrank_range_add_finrank_ker M
    have := Submodule.finrank_le (LinearMap.range M)
    have : Module.finrank ℝ (R → ℝ) < Module.finrank ℝ (S → ℝ) := by
      rw [Module.finrank_pi, Module.finrank_pi, card_reduced_sigma z, Fintype.card_coe]
      exact hcard
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker M)
    (fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos)
  let u : (∀ k, Fin (J k)) → ℝ := fun j ↦ if h : j ∈ S then v ⟨j, h⟩ else 0
  have hu_out : ∀ j, j ∉ S → u j = 0 := fun j hj ↦ by simp [u, hj]
  have hker_eval (k : Fin K) (jk : Fin (J k)) (hR : k = 0 ∨ jk ≠ z k) :
      (∑ j ∈ Finset.univ.filter (fun j : ∀ m, Fin (J m) ↦ j k = jk), u j) = 0 := by
    calc (∑ j ∈ Finset.univ.filter (fun j : ∀ m, Fin (J m) ↦ j k = jk), u j)
        = ∑ j ∈ S.filter (fun j : ∀ m, Fin (J m) ↦ j k = jk), u j :=
            (Finset.sum_subset (fun j hj ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
              (fun j hj hnot ↦ hu_out j fun hjS ↦ hnot
                (Finset.mem_filter.mpr ⟨hjS, (Finset.mem_filter.mp hj).2⟩))).symm
      _ = ∑ j ∈ Finset.univ.filter (fun j : S ↦ j.1 k = jk), v j :=
            Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).1⟩)
              (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
              (fun j hj ↦ by simp [u, (Finset.mem_filter.mp hj).1])
      _ = 0 := congrFun (LinearMap.mem_ker.mp hv_ker) ⟨⟨k, jk⟩, hR⟩
  refine ⟨u, fun hu0 ↦ hv_ne (by ext ⟨j, hj⟩; simpa [u, hj] using congrFun hu0 j), hu_out,
    fun k jk ↦ ?_⟩
  by_cases hR : k = 0 ∨ jk ≠ z k
  · exact hker_eval k jk hR
  · push Not at hR
    have hsum : (∑ i : Fin (J k), ∑ j ∈ Finset.univ.filter (fun j : ∀ m, Fin (J m) ↦ j k = i),
        u j) = 0 := by
      rw [← sum_pi_eq_sum_filter k u, sum_pi_eq_sum_filter (0 : Fin K) u]
      exact Finset.sum_eq_zero fun j0 _ ↦ hker_eval 0 j0 (Or.inl rfl)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jk), Finset.sum_eq_zero fun i hi ↦
      hker_eval k i (Or.inr fun heq ↦ (Finset.mem_erase.mp hi).1 (heq.trans hR.2.symm)),
      add_zero] at hsum
    exact hsum

/-- Existence of a sparse optimal discrete multi-coupling: any linear objective over the discrete
multimarginal transportation polytope `{w | IsDiscreteMultiCoupling lam w}` attains its minimum at
a point with at most `(∑ k, J k) - K + 1` nonzero entries. -/
theorem exists_sparse_isMinOn_discreteMultiObj {K : ℕ} [NeZero K] {J : Fin K → ℕ}
    {lam : ∀ k, Fin (J k) → ℝ} (hlam : ∀ k, IsWeightVec (lam k))
    (c : (∀ k, Fin (J k)) → ℝ) :
    ∃ w : (∀ k, Fin (J k)) → ℝ,
      IsDiscreteMultiCoupling lam w ∧
      IsMinOn (fun w' ↦ ∑ j, w' j * c j) {w' | IsDiscreteMultiCoupling lam w'} w ∧
      (Finset.univ.filter (fun j ↦ w j ≠ 0)).card ≤ (∑ k, J k) - K + 1 := by
  classical
  let obj : ((∀ k, Fin (J k)) → ℝ) → ℝ := fun w ↦ ∑ j, w j * c j
  let P : Set ((∀ k, Fin (J k)) → ℝ) := {w | IsDiscreteMultiCoupling lam w}
  obtain ⟨w₀, hw₀P, hw₀_min⟩ := (isCompact_setOf_isDiscreteMultiCoupling lam hlam).exists_isMinOn
    ⟨_, isDiscreteMultiCoupling_product lam hlam⟩
    (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_apply j).mul continuous_const).continuousOn
  let N : Set ℕ :=
    {n | ∃ w ∈ P, IsMinOn obj P w ∧ (Finset.univ.filter (fun j ↦ w j ≠ 0)).card = n}
  have hN_ne : N.Nonempty := ⟨_, w₀, hw₀P, hw₀_min, rfl⟩
  obtain ⟨w, hwP, hw_min, hw_card⟩ := Nat.find_spec hN_ne
  refine ⟨w, hwP, hw_min, ?_⟩
  by_contra hgt; push Not at hgt
  let S : Finset (∀ k, Fin (J k)) := Finset.univ.filter (fun j ↦ w j ≠ 0)
  obtain ⟨u, hu_ne, hu_out, hu_marg⟩ := exists_nonzero_zero_marginals_on_support
    (fun k ↦ ⟨0, Fin.pos_iff_nonempty.mpr (hlam k).nonempty⟩) hgt
  have hw_pos : ∀ j ∈ S, 0 < w j := fun j hj ↦ lt_of_le_of_ne
    (((isDiscreteMultiCoupling_iff_sum lam w).mp hwP).1 j) (Ne.symm (Finset.mem_filter.mp hj).2)
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : ∀ j, w j = 0 := fun j ↦ by
      by_contra hne
      exact Finset.notMem_empty j (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    linarith [isDiscreteMultiCoupling_sum_eq_one hlam hwP,
      Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ hz j]
  have hPert (t : ℝ) (ht : ∀ j ∈ S, 0 ≤ w j + t * u j) : w + t • u ∈ P := by
    change IsDiscreteMultiCoupling lam (w + t • u); rw [isDiscreteMultiCoupling_iff_sum]
    refine ⟨fun j ↦ ?_, fun k jk ↦ ?_⟩
    · by_cases hj : j ∈ S
      · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ht j hj
      · have hw0 : w j = 0 := by
          by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [Pi.add_apply, Pi.smul_apply, hw0, hu_out j hj]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hu_marg k jk, mul_zero, add_zero]
      exact ((isDiscreteMultiCoupling_iff_sum lam w).mp hwP).2 k jk
  have hlin (t : ℝ) : obj (w + t • u) = obj w + t * obj u := by
    simp only [obj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  have hobj_u : obj u = 0 := by
    obtain ⟨j_min, hj_min, hmin_eq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (S.image w) (hS_ne.image _))
    obtain ⟨j_max, _, hmax_eq⟩ :=
      Finset.mem_image.mp (Finset.max'_mem (S.image fun j ↦ |u j|) (hS_ne.image _))
    let ε : ℝ := w j_min / (|u j_max| + 1)
    have hε_pos : 0 < ε := div_pos (hw_pos j_min hj_min) (by linarith [abs_nonneg (u j_max)])
    have hbound (j : ∀ k, Fin (J k)) (hj : j ∈ S) : ε * |u j| ≤ w j := by
      have h1 : |u j| ≤ |u j_max| :=
        hmax_eq ▸ Finset.le_max' (S.image fun i ↦ |u i|) _ (Finset.mem_image_of_mem _ hj)
      have h2 : w j_min ≤ w j :=
        hmin_eq ▸ Finset.min'_le (S.image w) _ (Finset.mem_image_of_mem _ hj)
      have h3 : ε * (|u j_max| + 1) = w j_min :=
        div_mul_cancel₀ (w j_min) (by linarith [abs_nonneg (u j_max)])
      nlinarith
    have h1 : obj w ≤ obj (w + ε • u) :=
      hw_min (hPert ε fun j hj ↦ by nlinarith [hbound j hj, neg_abs_le (u j)])
    have h2 : obj w ≤ obj (w + (-ε) • u) :=
      hw_min (hPert (-ε) fun j hj ↦ by nlinarith [hbound j hj, le_abs_self (u j)])
    rw [hlin ε] at h1; rw [hlin (-ε)] at h2; nlinarith
  let Sneg : Finset (∀ k, Fin (J k)) := S.filter (fun j ↦ u j < 0)
  have hSneg_ne : Sneg.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hu_nn : ∀ j, 0 ≤ u j := fun j ↦ by
      by_cases hj : j ∈ S
      · by_contra hlt; push Not at hlt
        exact Finset.notMem_empty j (h ▸ Finset.mem_filter.mpr ⟨hj, hlt⟩)
      · rw [hu_out j hj]
    have htot : ∑ j : ∀ m, Fin (J m), u j = 0 := by
      rw [sum_pi_eq_sum_filter (0 : Fin K) u]; exact Finset.sum_eq_zero fun j0 _ ↦ hu_marg 0 j0
    apply hu_ne; ext j
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hu_nn i).mp htot j (Finset.mem_univ j)
  obtain ⟨j₀, hj₀_neg, ht_eq⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Sneg.image fun j ↦ -w j / u j) (hSneg_ne.image _))
  have ⟨hj₀S, huj₀⟩ := Finset.mem_filter.mp hj₀_neg
  let t : ℝ := -w j₀ / u j₀
  have ht_pos : 0 < t := div_pos_of_neg_of_neg (neg_lt_zero.mpr (hw_pos j₀ hj₀S)) huj₀
  let w' : (∀ k, Fin (J k)) → ℝ := w + t • u
  have hw'P : w' ∈ P := hPert t fun j hj ↦ by
    by_cases hneg : u j < 0
    · have ht_le : t ≤ -w j / u j := by
        dsimp only [t]; rw [ht_eq]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj, hneg⟩))
      linarith [(le_div_iff_of_neg hneg).mp ht_le]
    · push Not at hneg; nlinarith [hw_pos j hj]
  have hw'_min : IsMinOn obj P w' := fun v hv ↦ by
    change obj w' ≤ obj v
    rw [show obj w' = obj w + t * obj u from hlin t, hobj_u, mul_zero, add_zero]; exact hw_min hv
  have hsub : Finset.univ.filter (fun j ↦ w' j ≠ 0) ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ by
      by_contra hnot
      have hw0 : w j = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      exact (Finset.mem_filter.mp hj).2
        (by simp [w', Pi.add_apply, Pi.smul_apply, hw0, hu_out j hnot]),
      fun heq ↦ (Finset.mem_filter.mp (show j₀ ∈ Finset.univ.filter (fun j ↦ w' j ≠ 0) from
        heq ▸ hj₀S)).2 (by
        change w j₀ + (-w j₀ / u j₀) * u j₀ = 0; rw [div_mul_cancel₀ _ huj₀.ne, add_neg_cancel])⟩
  exact Nat.find_min hN_ne (hw_card ▸ Finset.card_lt_card hsub) ⟨w', hw'P, hw'_min, rfl⟩

/-- Existence of a sparse optimal admissible multimarginal mixture coupling
`γ = ∑ j, ENNReal.ofReal (w j) • γ_atom j` whose discrete mixing tensor `w` has at most
`(∑ k, J k) - K + 1` nonzero entries. -/
theorem exists_sparse_admissibleMultiMixture_minimizer {X : Type*} [MetricSpace X]
    [ProperSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T)
    {ν : Fin K → mixtureFamily A} {J : Fin K → ℕ}
    {lam : ∀ k, Fin (J k) → ℝ} (hlam : ∀ k, IsWeightVec (lam k)) {μ : ∀ k, Fin (J k) → A}
    (hν : ∀ k, (ν k).1 = ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1) :
    ∃ (w : (∀ k, Fin (J k)) → ℝ) (γ_atom : (∀ k, Fin (J k)) → Measure (Fin K → X)),
      IsDiscreteMultiCoupling lam w ∧
      IsMinOn (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1))
        {w' | IsDiscreteMultiCoupling lam w'} w ∧
      (Finset.univ.filter (fun j ↦ w j ≠ 0)).card ≤ (∑ k, J k) - K + 1 ∧
      (∀ j, TauCeti.Measure.IsMultiCoupling (γ_atom j) (fun k ↦ (μ k (j k)).1) ∧
        ∫⁻ x, barycenterMapCost φ τ T x ∂(γ_atom j) =
          multiPhiTransportCost φ τ T (fun k ↦ (μ k (j k)).1)) ∧
      let γ := ∑ j, ENNReal.ofReal (w j) • γ_atom j
      γ ∈ mixtureFamily (atomMultiCouplings K A) ∧
      TauCeti.Measure.IsMultiCoupling γ (fun k ↦ (ν k).1) ∧
      ∫⁻ x, barycenterMapCost φ τ T x ∂γ =
        admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1) := by
  classical
  have (k : Fin K) (jk : Fin (J k)) : IsProbabilityMeasure (μ k jk).1 :=
    ((hasFinitePhiMoment_iff φ _).mp (hA _ (μ k jk).2)).1
  obtain ⟨w, hw, hw_min, hcard⟩ := exists_sparse_isMinOn_discreteMultiObj hlam
    (fun j : ∀ k, Fin (J k) ↦ φ (multiPhiWassersteinDist φ τ T (fun k ↦ (μ k (j k)).1)))
  have hw_min' : IsMinOn (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1))
      {w' | IsDiscreteMultiCoupling lam w'} w := fun w' hw' ↦ by
    change discreteMultiMixtureObj φ τ T _ w ≤ discreteMultiMixtureObj φ τ T _ w'
    rw [discreteMultiMixtureObj_def, discreteMultiMixtureObj_def]; exact hw_min hw'
  choose γ_atom hγ_coup hγ_opt _ using fun j : ∀ k, Fin (J k) ↦
    exists_optimal_multiPhi hφ hτ hT (fun k ↦ (μ k (j k)).1)
  exact ⟨w, γ_atom, hw, hw_min', hcard, fun j ↦ ⟨hγ_coup j, hγ_opt j⟩,
    (mem_argmin_admissibleMultiMixtureCost_iff hId hφ hA hτ hT hlam hν
      (∑ j, ENNReal.ofReal (w j) • γ_atom j)).mpr
        ⟨w, γ_atom, hw, hw_min', fun j ↦ ⟨hγ_coup j, hγ_opt j⟩, rfl⟩⟩

end SparseMinimizers

/-! ### 2. Erratum 1 Counterexample: Non-Sparse Minimizer on `EuclideanSpace ℝ (Fin 2)` -/

section ErratumAnyMinimizerSparsity

/-- Counterexample to universal sparsity of minimizers: on `EuclideanSpace ℝ (Fin 2)` with
`K = 2`, `J = ![2, 2]`, `φ t = t ^ 2`, `τ = ![1/2, 1/2]`, `T z = (1/2) • (z 0 + z 1)`, and uniform
two-point Dirac mixtures on `{(-1,0), (1,0)}` and `{(0,-1), (0,1)}`, every discrete coupling
attains the minimal objective `1 / 2`. Consequently, the uniform product coupling `w_unif j = 1 / 4`
minimizes both the discrete and admissible mixture problems yet has `4` nonzero entries, strictly
exceeding `(∑ k, J k) - K + 1 = 3`. -/
theorem erratum_multimarginal_any_minimizer_sparsity :
    let X := EuclideanSpace ℝ (Fin 2)
    let A : Set (Measure X) := Set.range Measure.dirac
    let φ : ℝ → ℝ := fun t ↦ t ^ 2
    let τ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let T : (Fin 2 → X) → X := fun z ↦ (1 / 2 : ℝ) • (z 0 + z 1)
    let pts : Fin 2 → Fin 2 → X :=
      ![![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0]],
        ![WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![0, 1]]]
    let μ : ∀ _ : Fin 2, Fin 2 → A := fun k jk ↦ ⟨Measure.dirac (pts k jk), ⟨pts k jk, rfl⟩⟩
    let lam : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let ν : Fin 2 → Measure X :=
      fun k ↦ ∑ jk : Fin 2, ENNReal.ofReal (lam k jk) • (μ k jk).1
    let w_unif : (∀ _ : Fin 2, Fin 2) → ℝ := fun _ ↦ 1 / 4
    let γ_atom : (∀ _ : Fin 2, Fin 2) → Measure (Fin 2 → X) :=
      fun j ↦ Measure.dirac (fun k ↦ pts k (j k))
    let γ_unif : Measure (Fin 2 → X) := ∑ j, ENNReal.ofReal (w_unif j) • γ_atom j
    IsIdentifiableMixtureFamily A ∧ Real.IsMatkowskiMinkowski φ ∧
      (∀ m ∈ A, HasFinitePhiMoment φ m) ∧ IsWeightVec τ ∧
      IsUniqueContinuousBarycenterMap φ τ T ∧ (∀ k, IsPosWeightVec (lam k)) ∧
      (∀ k, Function.Injective (fun jk ↦ (μ k jk).1)) ∧ IsDiscreteMultiCoupling lam w_unif ∧
      IsMinOn (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1))
        {w' | IsDiscreteMultiCoupling lam w'} w_unif ∧
      γ_unif ∈ mixtureFamily (atomMultiCouplings 2 A) ∧
      TauCeti.Measure.IsMultiCoupling γ_unif ν ∧
      (∫⁻ x, barycenterMapCost φ τ T x ∂γ_unif) = admissibleMultiMixtureCost A φ τ T ν ∧
      (Finset.univ.filter (fun j ↦ w_unif j ≠ 0)).card = 4 ∧
      (∑ _k : Fin 2, (2 : ℕ)) - 2 + 1 = 3 ∧
      (∑ _k : Fin 2, (2 : ℕ)) - 2 + 1 < (Finset.univ.filter (fun j ↦ w_unif j ≠ 0)).card := by
  intro X A φ τ T pts μ lam ν w_unif γ_atom γ_unif
  have hp : ∀ k : Fin 2, IsPosWeightVec (lam k) := fun k ↦
    (isPosWeightVec_iff (lam k)).mpr
      ⟨fun _ ↦ by norm_num [lam], by norm_num [lam, Fin.sum_univ_two]⟩
  have hinj : ∀ k : Fin 2, Function.Injective (fun jk ↦ (μ k jk).1) := fun k a b hab ↦ by
    have hpt := dirac_eq_dirac_imp hab
    fin_cases k <;> fin_cases a <;> fin_cases b <;> first | rfl | exfalso
    · have h0 := congrArg (fun x : X ↦ x 0) hpt; simp [pts] at h0; linarith
    · have h0 := congrArg (fun x : X ↦ x 0) hpt; simp [pts] at h0; linarith
    · have h1 := congrArg (fun x : X ↦ x 1) hpt; simp [pts] at h1; linarith
    · have h1 := congrArg (fun x : X ↦ x 1) hpt; simp [pts] at h1; linarith
  have htuple (j : ∀ _ : Fin 2, Fin 2) :
      (fun k : Fin 2 ↦ (μ k (j k)).1) =
        ![Measure.dirac (pts 0 (j 0)), Measure.dirac (pts 1 (j 1))] := by
    funext k; fin_cases k <;> rfl
  have hphi_atom (j : ∀ _ : Fin 2, Fin 2) :
      φ (multiPhiWassersteinDist φ τ T (fun k ↦ (μ k (j k)).1)) = 1 / 2 := by
    rw [htuple j]; change multiPhiWassersteinDist phiSq tauHalf Tmid _ ^ 2 = 1 / 2
    rw [(dirac_finTwo_multi_eval (pts 0 (j 0)) (pts 1 (j 1))).2.1]
    rcases fin_two_eq_zero_or_one (j 0) with h0 | h0 <;>
      rcases fin_two_eq_zero_or_one (j 1) with h1 | h1 <;>
      simp only [h0, h1, pts, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      rw [dist_sq_toLp2] <;> norm_num
  have hw_coup : IsDiscreteMultiCoupling lam w_unif := by
    rw [show w_unif = fun j : ∀ _ : Fin 2, Fin 2 ↦ ∏ k : Fin 2, lam k (j k) by
      ext j; simp [w_unif, lam]; norm_num]
    exact isDiscreteMultiCoupling_product lam fun k ↦ (hp k).isWeightVec
  have hobj_const (w' : (∀ _ : Fin 2, Fin 2) → ℝ) (hw' : IsDiscreteMultiCoupling lam w') :
      discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w' = 1 / 2 := by
    rw [discreteMultiMixtureObj_def]
    simp_rw [hphi_atom, ← Finset.sum_mul,
      isDiscreteMultiCoupling_sum_eq_one (fun k ↦ (hp k).isWeightVec) hw', one_mul]
  have hw_min : IsMinOn (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1))
      {w' | IsDiscreteMultiCoupling lam w'} w_unif := fun w' hw' ↦ by
    change discreteMultiMixtureObj φ τ T _ w_unif ≤ discreteMultiMixtureObj φ τ T _ w'
    rw [hobj_const w_unif hw_coup, hobj_const w' hw']
  let νM : Fin 2 → mixtureFamily A := fun k ↦
    ⟨ν k, mem_mixtureFamily_iff.mpr
      ⟨2, inferInstance, fun jk ↦ (μ k jk).1, lam k, fun jk ↦ (μ k jk).2, (hp k).isWeightVec, rfl⟩⟩
  have harg := (mem_argmin_admissibleMultiMixtureCost_iff isIdentifiableMixtureFamily_dirac
    phi_sq_isMatkowskiMinkowski dirac_hasFinitePhiMoment_sq tauHalf_isWeightVec
    midpoint_isBorelBarycenterMap (ν := νM) (fun k ↦ (hp k).isWeightVec)
    (fun _ ↦ rfl) γ_unif).mpr
      ⟨w_unif, γ_atom, hw_coup, hw_min, fun j ↦ by
        have hev := dirac_finTwo_multi_eval (pts 0 (j 0)) (pts 1 (j 1))
        rw [show γ_atom j = Measure.dirac ![pts 0 (j 0), pts 1 (j 1)] by
          dsimp only [γ_atom]; congr 1; ext k; fin_cases k <;> rfl, htuple j]
        exact ⟨hev.2.2.1, hev.2.2.2⟩, rfl⟩
  have hcard : (Finset.univ.filter (fun j : ∀ _ : Fin 2, Fin 2 ↦ w_unif j ≠ 0)).card = 4 := by
    rw [show Finset.univ.filter (fun j : ∀ _ : Fin 2, Fin 2 ↦ w_unif j ≠ 0) = Finset.univ by
      ext j; simp [w_unif], Finset.card_univ, Fintype.card_pi]; norm_num
  have h3 : (∑ _k : Fin 2, (2 : ℕ)) - 2 + 1 = 3 := by decide
  exact ⟨isIdentifiableMixtureFamily_dirac, phi_sq_isMatkowskiMinkowski,
    dirac_hasFinitePhiMoment_sq, tauHalf_isWeightVec, midpoint_isUniqueContinuousBarycenterMap,
    hp, hinj, hw_coup, hw_min, harg.1, harg.2.1, harg.2.2, hcard, h3, by rw [h3, hcard]; decide⟩

end ErratumAnyMinimizerSparsity

/-! ### 3. Mixture-Restricted Barycenters and Barycenter Mixture Formula -/

section MixtureBarycenters

/-- `ν` is a **mixture-restricted $\varphi$-Wasserstein barycenter** of `μ : Fin K → Measure X`
over an atom dictionary `A` with weights `τ` if `ν ∈ mixtureFamily A` and `ν` minimizes the
weighted mixture-restricted transport cost `∑ k, τ k * admissibleMixtureCost A φ (μ k) ν'` over
all `ν' ∈ mixtureFamily A`. -/
def IsMixturePhiWassersteinBarycenter {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (A : Set (Measure X)) (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ)
    (μ : Fin K → Measure X) (ν : Measure X) : Prop :=
  ν ∈ mixtureFamily A ∧
    ∀ ν' ∈ mixtureFamily A,
      ∑ k, ENNReal.ofReal (τ k) * admissibleMixtureCost A φ (μ k) ν ≤
        ∑ k, ENNReal.ofReal (τ k) * admissibleMixtureCost A φ (μ k) ν'

theorem isMixturePhiWassersteinBarycenter_def {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] (A : Set (Measure X)) (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ)
    (μ : Fin K → Measure X) (ν : Measure X) :
    IsMixturePhiWassersteinBarycenter A φ τ μ ν =
      (ν ∈ mixtureFamily A ∧
        ∀ ν' ∈ mixtureFamily A,
          ∑ k, ENNReal.ofReal (τ k) * admissibleMixtureCost A φ (μ k) ν ≤
            ∑ k, ENNReal.ofReal (τ k) * admissibleMixtureCost A φ (μ k) ν') := by rfl

@[simp, grind =]
theorem isMixturePhiWassersteinBarycenter_iff {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] (A : Set (Measure X)) (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ)
    (μ : Fin K → Measure X) (ν : Measure X) :
    IsMixturePhiWassersteinBarycenter A φ τ μ ν ↔
      ν ∈ mixtureFamily A ∧
        ∀ ν' ∈ mixtureFamily A,
          ∑ k, ENNReal.ofReal (τ k) * admissibleMixtureCost A φ (μ k) ν ≤
            ∑ k, ENNReal.ofReal (τ k) * admissibleMixtureCost A φ (μ k) ν' := by rfl

/-- Pushforward of a finite weighted mixture of multimarginal couplings under a measurable
barycenter map `T` distributes linearly over the mixture components. -/
theorem map_borelBarycenter_mixture_eq {ι X : Type*} [MeasurableSpace X] {K : ℕ}
    {T : (Fin K → X) → X} (hT : Measurable T) (s : Finset ι) (w : ι → ℝ)
    (γ : ι → Measure (Fin K → X)) :
    (∑ j ∈ s, ENNReal.ofReal (w j) • γ j).map T =
      ∑ j ∈ s, ENNReal.ofReal (w j) • (γ j).map T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Measure.map_add _ _ hT,
      Measure.map_smul _ hT.aemeasurable, ih]

private lemma exists_glue_admissibleMixtureCost {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {K : ℕ}
    (ν : Fin K → mixtureFamily A) (ν' : mixtureFamily A) :
    ∃ Γ : Measure (X × (Fin K → X)),
      Γ.fst = ν'.1 ∧ Γ.snd ∈ mixtureFamily (atomMultiCouplings K A) ∧
      TauCeti.Measure.IsMultiCoupling Γ.snd (fun k ↦ (ν k).1) ∧
      ∀ k : Fin K, (∫⁻ q, Real.applyENNReal φ (edist q.1 (q.2 k)) ∂Γ) =
        admissibleMixtureCost A φ (ν k).1 ν'.1 := by
  classical
  have hprobA : ∀ μ ∈ A, IsProbabilityMeasure μ := fun μ hμ ↦
    ((hasFinitePhiMoment_iff φ μ).mp (hA μ hμ)).1
  obtain ⟨J, hJ, lam, μ, hp, hinj, hν⟩ := exists_multi_posInjRepr ν
  obtain ⟨M, hM, α, b, hp_α, hinj_b, hν'⟩ := exists_posInjRepr_of_mem_mixtureFamily ν'
  choose π hπ_adm _ _ hπ_cost using fun k : Fin K ↦
    exists_isMinOn_admissibleMixtureCost hId hφ hA (ν k) ν'
  choose u π_atom hu hπ_atom_coup _ hπ_eq using fun k : Fin K ↦
    exists_coupling_decomposition_of_mem_mixtureFamily hId hφ hprobA
      (hp k) (hinj k) (hν k) hp_α hinj_b hν' (hπ_adm k).1 (hπ_adm k).2
  have (m : Fin M) : IsProbabilityMeasure (b m).1 := hprobA _ (b m).2
  choose Γ_jm hΓ_fst hΓ_k using fun (m : Fin M) (j : ∀ k, Fin (J k)) ↦
    Measure.exists_glue_pi_of_fst_eq fun k ↦ (hπ_atom_coup k (j k) m).swap.fst_eq
  let W : Fin M → (∀ k, Fin (J k)) → ℝ := fun m j ↦ α m * ∏ k, (u k (j k) m / α m)
  have hW_nn (m : Fin M) (j : ∀ k, Fin (J k)) : 0 ≤ W m j := mul_nonneg (hp_α.pos m).le
    (Finset.prod_nonneg fun k _ ↦ div_nonneg ((hu k).nonneg (j k) m) (hp_α.pos m).le)
  have hW_sum_j (m : Fin M) : (∑ j : ∀ k, Fin (J k), W m j) = α m := by
    dsimp only [W]; rw [← Finset.mul_sum, ← Fintype.prod_sum fun k jk ↦ u k jk m / α m,
      Finset.prod_eq_one fun k _ ↦ by
        rw [← Finset.sum_div, (hu k).sum_fst m, div_self (hp_α.pos m).ne'], mul_one]
  have hW_marg (k : Fin K) (jk : Fin (J k)) (m : Fin M) :
      (∑ j ∈ Finset.univ.filter (fun j : ∀ r, Fin (J r) ↦ j k = jk), W m j) = u k jk m := by
    let e : (∀ r : {r : Fin K // r ≠ k}, Fin (J r.1)) ≃ {j : ∀ r, Fin (J r) // j k = jk} :=
      { toFun := fun f ↦ ⟨fun r ↦ if h : r = k then h ▸ jk else f ⟨r, h⟩, by simp⟩
        invFun := fun j r ↦ j.1 r.1
        left_inv := fun f ↦ by ext r; simp [r.2]
        right_inv := fun j ↦ Subtype.ext (funext fun r ↦ by
          dsimp only; split_ifs with h
          · subst h; exact j.2.symm
          · rfl) }
    rw [Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))),
      ← e.sum_comp fun j : {j : ∀ r, Fin (J r) // j k = jk} ↦ W m j.1]
    have hterm (f : ∀ r : {r : Fin K // r ≠ k}, Fin (J r.1)) :
        W m (e f).1 = u k jk m * ∏ r : {r : Fin K // r ≠ k}, (u r.1 (f r) m / α m) := by
      dsimp only [W]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        show u k ((e f).1 k) m / α m = u k jk m / α m by simp [e],
        show (∏ r ∈ Finset.univ.erase k, u r ((e f).1 r) m / α m) =
            ∏ r : {r : Fin K // r ≠ k}, (u r.1 (f r) m / α m) by
          rw [Finset.prod_subtype (Finset.univ.erase k) (fun r ↦ Finset.mem_erase.trans
            (and_iff_left (Finset.mem_univ r))) (fun r ↦ u r ((e f).1 r) m / α m)]
          exact Finset.prod_congr rfl fun r _ ↦ by simp [e, r.2],
        ← mul_assoc, mul_div_cancel₀ _ (hp_α.pos m).ne']
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Fintype.prod_sum fun (r : {r : Fin K // r ≠ k}) (jr : Fin (J r.1)) ↦ u r.1 jr m / α m,
      Finset.prod_eq_one fun r _ ↦ by
        rw [← Finset.sum_div, (hu r.1).sum_fst m, div_self (hp_α.pos m).ne'], mul_one]
  let Γ : Measure (X × (Fin K → X)) :=
    ∑ m : Fin M, ∑ j : ∀ k, Fin (J k), ENNReal.ofReal (W m j) • Γ_jm m j
  have hΓ_jm_coup (m : Fin M) (j : ∀ k, Fin (J k)) :
      TauCeti.Measure.IsMultiCoupling (Γ_jm m j).snd (fun k ↦ (μ k (j k)).1) := ⟨fun k ↦ by
    have hmc := Measure.map_map (μ := Γ_jm m j) measurable_snd
      (measurable_id.prodMap (measurable_pi_apply k))
    rw [Measure.snd, Measure.map_map (measurable_pi_apply k) measurable_snd,
      show ((Function.eval k : (Fin K → X) → X) ∘ Prod.snd) =
        Prod.snd ∘ Prod.map (id : X → X) (Function.eval k) from rfl,
      ← hmc, hΓ_k m j k, Measure.map_map measurable_snd measurable_swap]
    exact (hπ_atom_coup k (j k) m).fst_eq⟩
  have hΓ_fst_eq : Γ.fst = ν'.1 := by
    dsimp only [Γ]; rw [fst_finset_sum]
    simp_rw [fst_finset_sum, fst_smul, hΓ_fst, ← Finset.sum_smul,
      ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hW_nn _ j, hW_sum_j]; exact hν'.symm
  have hΓ_snd_mix : Γ.snd ∈ mixtureFamily (atomMultiCouplings K A) := by
    dsimp only [Γ]; rw [snd_finset_sum]; simp_rw [snd_finset_sum, snd_smul]
    have : Nonempty (Fin M × (∀ k, Fin (J k))) :=
      ⟨⟨⟨0, NeZero.pos M⟩, fun k ↦ ⟨0, NeZero.pos (J k)⟩⟩⟩
    let e := (Fintype.equivFin (Fin M × (∀ k, Fin (J k)))).symm
    exact mem_mixtureFamily_iff.mpr
      ⟨_, ⟨Fintype.card_ne_zero⟩, fun i ↦ (Γ_jm (e i).1 (e i).2).snd, fun i ↦ W (e i).1 (e i).2,
        fun i ↦ mem_atomMultiCouplings_iff.mpr
          ⟨fun k ↦ (μ k ((e i).2 k)).1, fun k ↦ (μ k ((e i).2 k)).2, hΓ_jm_coup (e i).1 (e i).2⟩,
        ⟨fun i ↦ hW_nn _ _, by
          rw [e.sum_comp (fun p : Fin M × (∀ k, Fin (J k)) ↦ W p.1 p.2), Fintype.sum_prod_type]
          simp_rw [hW_sum_j, hp_α.sum_eq_one]⟩, by
        rw [e.sum_comp (fun p : Fin M × (∀ k, Fin (J k)) ↦
          ENNReal.ofReal (W p.1 p.2) • (Γ_jm p.1 p.2).snd), Fintype.sum_prod_type]⟩
  have hΓ_snd_coup : TauCeti.Measure.IsMultiCoupling Γ.snd (fun k ↦ (ν k).1) := ⟨fun k ↦ by
    dsimp only [Γ]; rw [snd_finset_sum]
    simp_rw [snd_finset_sum, snd_smul]; rw [map_eval_finset_sum]
    simp_rw [map_eval_finset_sum, map_eval_smul, fun m j ↦ (hΓ_jm_coup m j).marginal_eq k,
      fun m ↦ sum_pi_smul_of_marg k (hW_nn m) (fun jk ↦ hW_marg k jk m) (fun jk ↦ (μ k jk).1)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ (hu k).nonneg _ m,
      (hu k).sum_snd]; exact (hν k).symm⟩
  refine ⟨Γ, hΓ_fst_eq, hΓ_snd_mix, hΓ_snd_coup, fun k ↦ ?_⟩
  have hcell (m : Fin M) (j : ∀ r, Fin (J r)) :
      (∫⁻ q, Real.applyENNReal φ (edist q.1 (q.2 k)) ∂Γ_jm m j) =
        ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂π_atom k (j k) m := by
    have hmi := lintegral_map (μ := Γ_jm m j) (measurable_phi_edist hφ)
      (measurable_id.prodMap (measurable_pi_apply k))
    dsimp only [Prod.map, id] at hmi
    rw [← hmi, hΓ_k m j k, lintegral_map (measurable_phi_edist hφ) measurable_swap]
    exact lintegral_congr fun z ↦ by simp only [Prod.swap, edist_comm]
  dsimp only [Γ]
  simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, hcell,
    fun m ↦ sum_pi_smul_of_marg k (hW_nn m) (fun jk ↦ hW_marg k jk m)
      (fun jk ↦ ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂π_atom k jk m)]
  rw [Finset.sum_comm, ← hπ_cost k, hπ_eq k]
  simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure]

/-- The admissible multimarginal mixture cost bounds the weighted sum of pairwise admissible
mixture costs against every candidate mixture `ν' ∈ mixtureFamily A`. -/
theorem admissibleMultiMixtureCost_le_sum_admissibleMixtureCost {X : Type*} [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {K : ℕ} {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T)
    (ν : Fin K → mixtureFamily A) {ν' : Measure X} (hν' : ν' ∈ mixtureFamily A) :
    admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1) ≤
      ∑ k, ENNReal.ofReal (τ k) * admissibleMixtureCost A φ (ν k).1 ν' := by
  obtain ⟨Γ, _, hΓ_mix, hΓ_coup, hΓ_cost⟩ :=
    exists_glue_admissibleMixtureCost hId hφ hA ν ⟨ν', hν'⟩
  have hm₀ (k : Fin K) :
      Measurable fun q : X × (Fin K → X) ↦ Real.applyENNReal φ (edist q.1 (q.2 k)) :=
    measurable_phi_edist_comp hφ measurable_fst ((measurable_pi_apply k).comp measurable_snd)
  calc admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1)
      ≤ ∫⁻ x, barycenterMapCost φ τ T x ∂Γ.snd := by
          rw [admissibleMultiMixtureCost_def]; exact iInf₂_le Γ.snd ⟨hΓ_mix, hΓ_coup⟩
    _ = barycenterMultiCost φ τ Γ.snd :=
          lintegral_barycenterMapCost_eq_barycenterMultiCost hφ hτ hT Γ.snd
    _ ≤ ∫⁻ q, ⨅ y : X, ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (q.2 k)) ∂Γ := by
          rw [barycenterMultiCost_def]; exact lintegral_map_le _ measurable_snd.aemeasurable
    _ ≤ ∫⁻ q, ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist q.1 (q.2 k)) ∂Γ :=
          lintegral_mono fun q ↦ iInf_le _ q.1
    _ = ∑ k, ENNReal.ofReal (τ k) * admissibleMixtureCost A φ (ν k).1 ν' := by
          rw [lintegral_finsetSum Finset.univ fun k _ ↦ (hm₀ k).const_mul _]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [lintegral_const_mul _ (hm₀ k), hΓ_cost k]

private lemma sum_mul_admissibleMixtureCost_map_le {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)} {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ} {T : (Fin K → X) → X}
    (hT : Measurable T) {J : Fin K → ℕ} {lam : ∀ k, Fin (J k) → ℝ}
    (hlam : ∀ k, IsWeightVec (lam k)) {μ : ∀ k, Fin (J k) → A}
    {ν : Fin K → Measure X} (hν : ∀ k, ν k = ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1)
    {w : (∀ k, Fin (J k)) → ℝ} (hw : IsDiscreteMultiCoupling lam w)
    {γ_atom : (∀ k, Fin (J k)) → Measure (Fin K → X)}
    (hγ_coup : ∀ j, TauCeti.Measure.IsMultiCoupling (γ_atom j) (fun k ↦ (μ k (j k)).1))
    (hclosed : ∀ j, (γ_atom j).map T ∈ A) :
    let γ := ∑ j, ENNReal.ofReal (w j) • γ_atom j
    γ.map T ∈ mixtureFamily A ∧
      ∑ k, ENNReal.ofReal (τ k) * admissibleMixtureCost A φ (ν k) (γ.map T) ≤
        ∫⁻ x, barycenterMapCost φ τ T x ∂γ := by
  classical
  intro γ
  have (k : Fin K) : Nonempty (Fin (J k)) := (hlam k).nonempty
  let e := (Fintype.equivFin (∀ k, Fin (J k))).symm
  have hwnn : ∀ j, 0 ≤ w j := ((isDiscreteMultiCoupling_iff_sum lam w).mp hw).1
  have hwsum : ∑ j, w j = 1 := isDiscreteMultiCoupling_sum_eq_one hlam hw
  have hmap_eq : γ.map T = ∑ j, ENNReal.ofReal (w j) • (γ_atom j).map T :=
    map_borelBarycenter_mixture_eq hT Finset.univ w γ_atom
  refine ⟨hmap_eq ▸ mem_mixtureFamily_iff.mpr
    ⟨_, ⟨Fintype.card_ne_zero⟩, fun i ↦ (γ_atom (e i)).map T, fun i ↦ w (e i),
      fun i ↦ hclosed (e i), ⟨fun i ↦ hwnn (e i), by rw [e.sum_comp w]; exact hwsum⟩,
      (e.sum_comp fun j ↦ ENNReal.ofReal (w j) • (γ_atom j).map T).symm⟩, ?_⟩
  have hed (k : Fin K) := measurable_phi_edist_comp hφ (measurable_pi_apply k) hT
  have hcost_expand : (∫⁻ x, barycenterMapCost φ τ T x ∂γ) =
      ∑ k, ENNReal.ofReal (τ k) * ∫⁻ x, Real.applyENNReal φ (edist (x k) (T x)) ∂γ := by
    simp_rw [barycenterMapCost_def]
    rw [lintegral_finsetSum Finset.univ fun k _ ↦ (hed k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ lintegral_const_mul _ (hed k)
  rw [hcost_expand]; refine Finset.sum_le_sum fun k _ ↦ ?_; gcongr
  let pair : (Fin K → X) → X × X := fun x ↦ (x k, T x)
  have hm_pair : Measurable pair := (measurable_pi_apply k).prodMk hT
  let ζ : Measure (X × X) := ∑ j, ENNReal.ofReal (w j) • (γ_atom j).map pair
  have hζ_atom (j : ∀ r, Fin (J r)) :
      IsCoupling ((γ_atom j).map pair) (μ k (j k)).1 ((γ_atom j).map T) := ⟨by
    rw [Measure.fst, Measure.map_map measurable_fst hm_pair]; exact (hγ_coup j).marginal_eq k, by
    rw [Measure.snd, Measure.map_map measurable_snd hm_pair]; rfl⟩
  have hζ_mix : ζ ∈ mixtureFamily (atomCouplings A) := mem_mixtureFamily_iff.mpr
    ⟨_, ⟨Fintype.card_ne_zero⟩, fun i ↦ (γ_atom (e i)).map pair, fun i ↦ w (e i),
      fun i ↦ mem_atomCouplings_iff.mpr
        ⟨(μ k (e i k)).1, (μ k (e i k)).2, (γ_atom (e i)).map T, hclosed (e i), hζ_atom (e i)⟩,
      ⟨fun i ↦ hwnn (e i), by rw [e.sum_comp w]; exact hwsum⟩,
      (e.sum_comp fun j ↦ ENNReal.ofReal (w j) • (γ_atom j).map pair).symm⟩
  have hζ_coup : IsCoupling ζ (ν k) (γ.map T) := ⟨by
    dsimp only [ζ]; rw [fst_finset_sum]; simp_rw [fst_smul, fun j ↦ (hζ_atom j).fst_eq]
    rw [sum_pi_smul_of_marg k hwnn (((isDiscreteMultiCoupling_iff_sum lam w).mp hw).2 k)
      (fun jk ↦ (μ k jk).1), ← hν k], by
    dsimp only [ζ]; rw [snd_finset_sum, hmap_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [snd_smul, (hζ_atom j).snd_eq]⟩
  rw [admissibleMixtureCost_def]
  refine (iInf₂_le ζ ⟨hζ_mix, hζ_coup⟩).trans_eq ?_
  dsimp only [ζ, γ]; simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [lintegral_map (measurable_phi_edist hφ) hm_pair]

/-- Forward mixture barycenter theorem: if `w` minimizes `discreteMultiMixtureObj`, each `γ_atom j`
is an optimal multi-coupling of `(μ k (j k))_k` whose barycenter pushforward `(γ_atom j).map T`
lies in `A`, and `γ = ∑ j, ENNReal.ofReal (w j) • γ_atom j`, then
`γ.map T = ∑ j, ENNReal.ofReal (w j) • (γ_atom j).map T` is a mixture-restricted
$\varphi$-Wasserstein barycenter of `ν` with exact cost equal to `admissibleMultiMixtureCost`. -/
theorem isMixturePhiWassersteinBarycenter_map_borelBarycenter {X : Type*} [MetricSpace X]
    [ProperSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T)
    {ν : Fin K → mixtureFamily A} {J : Fin K → ℕ} {lam : ∀ k, Fin (J k) → ℝ}
    (hlam : ∀ k, IsWeightVec (lam k)) {μ : ∀ k, Fin (J k) → A}
    (hν : ∀ k, (ν k).1 = ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1)
    {w : (∀ k, Fin (J k)) → ℝ} (hw : IsDiscreteMultiCoupling lam w)
    (hw_min : IsMinOn (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1))
      {w' | IsDiscreteMultiCoupling lam w'} w)
    {γ_atom : (∀ k, Fin (J k)) → Measure (Fin K → X)}
    (hγ_coup : ∀ j, TauCeti.Measure.IsMultiCoupling (γ_atom j) (fun k ↦ (μ k (j k)).1))
    (hγ_opt : ∀ j, ∫⁻ x, barycenterMapCost φ τ T x ∂(γ_atom j) =
      multiPhiTransportCost φ τ T (fun k ↦ (μ k (j k)).1))
    (hclosed : ∀ j, (γ_atom j).map T ∈ A) :
    let γ := ∑ j, ENNReal.ofReal (w j) • γ_atom j
    let νB := ∑ j, ENNReal.ofReal (w j) • (γ_atom j).map T
    γ.map T = νB ∧
      (∀ j, IsPhiWassersteinBarycenter φ τ (fun k ↦ (μ k (j k)).1) ((γ_atom j).map T)) ∧
      IsMixturePhiWassersteinBarycenter A φ τ (fun k ↦ (ν k).1) νB ∧
      ∑ k, ENNReal.ofReal (τ k) * admissibleMixtureCost A φ (ν k).1 νB =
        admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1) := by
  intro γ νB
  have hTm : Measurable T := ((isBorelBarycenterMap_iff φ τ T).mp hT).1
  have (k : Fin K) (jk : Fin (J k)) : IsProbabilityMeasure (μ k jk).1 :=
    ((hasFinitePhiMoment_iff φ _).mp (hA _ (μ k jk).2)).1
  have hmap_eq : γ.map T = νB := map_borelBarycenter_mixture_eq hTm Finset.univ w γ_atom
  have hwnn : ∀ j, 0 ≤ w j := ((isDiscreteMultiCoupling_iff_sum lam w).mp hw).1
  have hcost_γ : (∫⁻ x, barycenterMapCost φ τ T x ∂γ) =
      admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1) := by
    rw [admissibleMultiMixtureCost_eq_ofReal_discreteObj_of_isMinOn hId hφ hA hτ hT hlam hν hw
        hw_min, discreteMultiMixtureObj_def,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        mul_nonneg (hwnn j) (phi_multiPhiWassersteinDist_nonneg hφ τ T _)]
    dsimp only [γ]
    simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul, hγ_opt]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [multiPhiTransportCost_eq_applyENNReal hφ hτ hT fun k ↦ hA _ (μ k (j k)).2,
        ENNReal.ofReal_mul (hwnn j)]
  obtain ⟨hmix_B, hle_cost⟩ :=
    sum_mul_admissibleMixtureCost_map_le hφ hTm hlam hν hw hγ_coup hclosed
  rw [hmap_eq] at hmix_B hle_cost; rw [hcost_γ] at hle_cost
  refine ⟨hmap_eq, fun j ↦ isPhiWassersteinBarycenter_of_eq_multiPhiTransportCost hφ hτ hT
      (hγ_coup j) (hγ_opt j),
    ⟨hmix_B, fun ν' hν' ↦ hle_cost.trans
      (admissibleMultiMixtureCost_le_sum_admissibleMixtureCost hId hφ hA hτ hT ν hν')⟩,
    le_antisymm hle_cost
      (admissibleMultiMixtureCost_le_sum_admissibleMixtureCost hId hφ hA hτ hT ν hmix_B)⟩

/-- Converse mixture barycenter decomposition: under `IsUniqueContinuousBarycenterMap φ τ T` and
closure of `A` under atom-tuple barycenters, every mixture-restricted $\varphi$-Wasserstein
barycenter `νB` of `ν` decomposes as `νB = ∑ j, ENNReal.ofReal (w j) • (γ_atom j).map T` for an
optimal discrete multi-coupling `w` and optimal atom multi-couplings `γ_atom j` whose pushforwards
are $\varphi$-Wasserstein barycenters of the atom tuples `(μ k (j k))_k`. -/
theorem exists_mixtureBarycenter_decomp_of_isMixturePhiWassersteinBarycenter {X : Type*}
    [MetricSpace X] [ProperSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set (Measure X)} (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {K : ℕ} [NeZero K]
    {τ : Fin K → ℝ} (hτ : IsWeightVec τ) {T : (Fin K → X) → X}
    (hT : IsUniqueContinuousBarycenterMap φ τ T)
    (hA_closed : ∀ μ_atom : Fin K → A, ∃ γ : Measure (Fin K → X),
      TauCeti.Measure.IsMultiCoupling γ (fun k ↦ (μ_atom k).1) ∧
      ∫⁻ x, barycenterMapCost φ τ T x ∂γ = multiPhiTransportCost φ τ T (fun k ↦ (μ_atom k).1) ∧
      γ.map T ∈ A)
    {ν : Fin K → mixtureFamily A} {J : Fin K → ℕ}
    {lam : ∀ k, Fin (J k) → ℝ} (hlam : ∀ k, IsWeightVec (lam k)) {μ : ∀ k, Fin (J k) → A}
    (hν : ∀ k, (ν k).1 = ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1)
    {νB : Measure X} (hνB : IsMixturePhiWassersteinBarycenter A φ τ (fun k ↦ (ν k).1) νB) :
    ∃ (w : (∀ k, Fin (J k)) → ℝ) (γ_atom : (∀ k, Fin (J k)) → Measure (Fin K → X)),
      IsDiscreteMultiCoupling lam w ∧
      IsMinOn (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1))
        {w' | IsDiscreteMultiCoupling lam w'} w ∧
      (∀ j, TauCeti.Measure.IsMultiCoupling (γ_atom j) (fun k ↦ (μ k (j k)).1) ∧
        ∫⁻ x, barycenterMapCost φ τ T x ∂(γ_atom j) =
          multiPhiTransportCost φ τ T (fun k ↦ (μ k (j k)).1) ∧
        IsPhiWassersteinBarycenter φ τ (fun k ↦ (μ k (j k)).1) ((γ_atom j).map T)) ∧
      νB = ∑ j, ENNReal.ofReal (w j) • (γ_atom j).map T := by
  have hTu := (isUniqueContinuousBarycenterMap_iff φ τ T).mp hT
  have hT_borel : IsBorelBarycenterMap φ τ T :=
    (isBorelBarycenterMap_iff φ τ T).mpr ⟨hTu.1.measurable, hTu.2.1⟩
  have (k : Fin K) (jk : Fin (J k)) : IsProbabilityMeasure (μ k jk).1 :=
    ((hasFinitePhiMoment_iff φ _).mp (hA _ (μ k jk).2)).1
  obtain ⟨w₀, hw₀, hw₀_min, _⟩ :=
    exists_isMinOn_discreteMultiObj φ τ T lam hlam (fun k jk ↦ (μ k jk).1)
  choose γ₀ hγ₀_coup hγ₀_opt hγ₀_mem using fun j : ∀ k, Fin (J k) ↦ hA_closed (fun k ↦ μ k (j k))
  have hb₀ := isMixturePhiWassersteinBarycenter_map_borelBarycenter hId hφ hA hτ hT_borel
    hlam hν hw₀ hw₀_min hγ₀_coup hγ₀_opt hγ₀_mem
  obtain ⟨Γ, hΓ_fst, hΓ_mix, hΓ_coup, hΓ_cost⟩ :=
    exists_glue_admissibleMixtureCost hId hφ hA ν ⟨νB, hνB.1⟩
  have hm₀ (k : Fin K) :
      Measurable fun q : X × (Fin K → X) ↦ Real.applyENNReal φ (edist q.1 (q.2 k)) :=
    measurable_phi_edist_comp hφ measurable_fst ((measurable_pi_apply k).comp measurable_snd)
  let f : X × (Fin K → X) → ℝ≥0∞ :=
    fun q ↦ ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist q.1 (q.2 k))
  let c : (Fin K → X) → ℝ≥0∞ := barycenterMapCost φ τ T
  have hf_meas : Measurable f := Finset.measurable_sum Finset.univ fun k _ ↦ (hm₀ k).const_mul _
  have hc_meas : Measurable c := by
    rw [show c = fun x : Fin K → X ↦
        ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist (x k) (T x)) from
      funext fun x ↦ barycenterMapCost_def φ τ T x]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_phi_edist_comp hφ (measurable_pi_apply k) hTu.1.measurable).const_mul _
  have hΓf : ∫⁻ q, f q ∂Γ = ∑ k, ENNReal.ofReal (τ k) * admissibleMixtureCost A φ (ν k).1 νB := by
    rw [lintegral_finsetSum Finset.univ fun k _ ↦ (hm₀ k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [lintegral_const_mul _ (hm₀ k), hΓ_cost k]
  have hle_b0 : ∑ k, ENNReal.ofReal (τ k) * admissibleMixtureCost A φ (ν k).1 νB ≤
      admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1) := hb₀.2.2.2 ▸ hνB.2 _ hb₀.2.2.1.1
  have hfin : ∫⁻ q, f q ∂Γ ≠ ⊤ := by
    rw [hΓf]; refine (hle_b0.trans_lt ?_).ne
    rw [admissibleMultiMixtureCost_eq_ofReal_phi_discrete hId hφ hA hτ hT_borel ν hlam hν]
    exact ENNReal.ofReal_lt_top
  have hcf (q : X × (Fin K → X)) : c q.2 ≤ f q := by
    dsimp only [c, f]; rw [barycenterMapCost_def]; simp_rw [edist_comm (q.2 _) (T q.2)]
    rw [← ofReal_barycenterPointObj hφ hτ q.2 (T q.2), ← ofReal_barycenterPointObj hφ hτ q.2 q.1]
    exact ENNReal.ofReal_le_ofReal (hTu.2.1 q.2 q.1)
  have hΓc : ∫⁻ q, c q.2 ∂Γ = ∫⁻ x, barycenterMapCost φ τ T x ∂Γ.snd :=
    (lintegral_map hc_meas measurable_snd).symm
  have hle_f_c : ∫⁻ q, f q ∂Γ ≤ ∫⁻ q, c q.2 ∂Γ := by
    rw [hΓf, hΓc]; exact hle_b0.trans
      (by rw [admissibleMultiMixtureCost_def]; exact iInf₂_le Γ.snd ⟨hΓ_mix, hΓ_coup⟩)
  have hae : (fun q : X × (Fin K → X) ↦ c q.2) =ᵐ[Γ] f :=
    ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hcf)
      (ne_top_of_le_ne_top hfin (lintegral_mono hcf)) hf_meas.aemeasurable hle_f_c
  have h_ae_eq : (fun q : X × (Fin K → X) ↦ q.1) =ᵐ[Γ] fun q ↦ T q.2 := by
    filter_upwards [hae] with q hq
    refine hTu.2.2 q.2 q.1 fun z ↦ ?_
    have hof : ENNReal.ofReal (barycenterPointObj φ τ q.2 q.1) =
        ENNReal.ofReal (barycenterPointObj φ τ q.2 (T q.2)) := by
      rw [ofReal_barycenterPointObj hφ hτ q.2 q.1, ofReal_barycenterPointObj hφ hτ q.2 (T q.2)]
      exact (by simpa only [c, barycenterMapCost_def, edist_comm] using hq :
        (∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist (T q.2) (q.2 k))) = f q).symm
    have hnn (y : X) : 0 ≤ barycenterPointObj φ τ q.2 y := by
      rw [barycenterPointObj_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hτ.nonneg k) (hφ.bijOn.mapsTo dist_nonneg)
    have heq := (ENNReal.ofReal_eq_ofReal_iff (hnn q.1) (hnn (T q.2))).mp hof
    linarith [hTu.2.1 q.2 z]
  have hΓ_opt : ∫⁻ x, barycenterMapCost φ τ T x ∂Γ.snd =
      admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1) :=
    le_antisymm (by rw [← hΓc, ← le_antisymm hle_f_c (lintegral_mono hcf), hΓf]; exact hle_b0)
      (by rw [admissibleMultiMixtureCost_def]; exact iInf₂_le Γ.snd ⟨hΓ_mix, hΓ_coup⟩)
  obtain ⟨w, γ_atom, hw, hw_min, hγ_opt, hΓ_eq⟩ :=
    (mem_argmin_admissibleMultiMixtureCost_iff hId hφ hA hτ hT_borel hlam hν Γ.snd).mp
      ⟨hΓ_mix, hΓ_coup, hΓ_opt⟩
  refine ⟨w, γ_atom, hw, hw_min, fun j ↦ ⟨(hγ_opt j).1, (hγ_opt j).2,
      isPhiWassersteinBarycenter_of_eq_multiPhiTransportCost hφ hτ hT_borel
        (hγ_opt j).1 (hγ_opt j).2⟩, ?_⟩
  calc νB = Γ.map Prod.fst := hΓ_fst.symm
    _ = Γ.map (T ∘ Prod.snd) := Measure.map_congr h_ae_eq
    _ = Γ.snd.map T := (Measure.map_map hTu.1.measurable measurable_snd).symm
    _ = ∑ j, ENNReal.ofReal (w j) • (γ_atom j).map T := by
          rw [hΓ_eq]; exact map_borelBarycenter_mixture_eq hTu.1.measurable Finset.univ w γ_atom

end MixtureBarycenters

end Papers.arxiv_2606_26482

end
