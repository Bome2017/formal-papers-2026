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

public import Papers.arxiv_2606_26482.MultimarginalDecomposition

import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.MatkowskiMinkowski.Generators

/-!
# Multimarginal Mixture Equivalence and Minimizer Decomposition

This module formalizes the main equivalence `MW = W` and minimizer characterization in Theorem 4.6
(Section 4.2) of Luo and Zhang (*Minkowski-Type Wasserstein Metrics and Barycenters for
Location-Scale Mixtures with Application to Domain Adaptation*, `arXiv:2606.26482v1`), all proved
under standard Lean axioms inside `namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Main equivalence and minimizer characterization (Theorem 4.6, Parts 1–2)**:
  `Papers.«arxiv-2606.26482».admissibleMultiMixtureDist_eq_discreteMultiMixtureDist`,
  `Papers.«arxiv-2606.26482».admissibleMultiMixtureCost_eq_ofReal_phi_discrete`,
  `Papers.«arxiv-2606.26482».mem_argmin_admissibleMultiMixtureCost_iff`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`),
  Section 4.2 (`\label{thm:multimarginal equivalent}`, `\label{eq:multimarginal mixture distance}`,
  `\label{eq:multimarginal mixture solution}`, lines 819–856).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Representation Independence and Equivalence `MW = W` -/

section MultiEquivalence

private lemma continuous_discreteMultiMixtureObj {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X)
    {J : Fin K → ℕ} (μ : ∀ k, Fin (J k) → Measure X) :
    Continuous (discreteMultiMixtureObj φ τ T μ) := by
  have heq : discreteMultiMixtureObj φ τ T μ = fun w : (∀ k, Fin (J k)) → ℝ ↦
      ∑ j : ∀ k, Fin (J k), w j * φ (multiPhiWassersteinDist φ τ T (fun k ↦ μ k (j k))) := by
    ext w; rw [discreteMultiMixtureObj_def]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).mul continuous_const

private lemma phi_multiPhi_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} (τ : Fin K → ℝ)
    (T : (Fin K → X) → X) (ν' : Fin K → Measure X) :
    0 ≤ φ (multiPhiWassersteinDist φ τ T ν') := by
  apply hφ.bijOn.mapsTo
  rw [multiPhiWassersteinDist_def]
  exact ENNReal.toReal_nonneg

private lemma discreteMultiMixtureObj_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} (τ : Fin K → ℝ)
    (T : (Fin K → X) → X) {J : Fin K → ℕ} {lam : ∀ k, Fin (J k) → ℝ}
    (μ : ∀ k, Fin (J k) → Measure X) {v : (∀ k, Fin (J k)) → ℝ}
    (hv : IsDiscreteMultiCoupling lam v) :
    0 ≤ discreteMultiMixtureObj φ τ T μ v := by
  rw [discreteMultiMixtureObj_def]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (((isDiscreteMultiCoupling_iff_sum lam v).mp hv).1 j) (phi_multiPhi_nonneg hφ τ T _)

private lemma sInf_discreteMultiMixtureObj_nonneg {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} (τ : Fin K → ℝ)
    (T : (Fin K → X) → X) {J : Fin K → ℕ} (lam : ∀ k, Fin (J k) → ℝ)
    (μ : ∀ k, Fin (J k) → Measure X) :
    0 ≤ sInf ((discreteMultiMixtureObj φ τ T μ) '' {v | IsDiscreteMultiCoupling lam v}) :=
  Real.sInf_nonneg <| by rintro _ ⟨v, hv, rfl⟩; exact discreteMultiMixtureObj_nonneg hφ τ T μ hv

private lemma isCompact_discreteMultiMixtureObj {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (φ : ℝ → ℝ) {K : ℕ} [NeZero K] (τ : Fin K → ℝ) (T : (Fin K → X) → X)
    {J : Fin K → ℕ} {lam : ∀ k, Fin (J k) → ℝ} (hlam : ∀ k, IsWeightVec (lam k))
    (μ : ∀ k, Fin (J k) → Measure X) :
    IsCompact ((discreteMultiMixtureObj φ τ T μ) '' {v | IsDiscreteMultiCoupling lam v}) :=
  (isCompact_setOf_isDiscreteMultiCoupling lam hlam).image
    (continuous_discreteMultiMixtureObj φ τ T μ)

private lemma discreteMultiMixtureDist_le_admissibleMultiMixtureDist {X : Type*} [MetricSpace X]
    [ProperSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T)
    {J : Fin K → ℕ} {lam : ∀ k, Fin (J k) → ℝ} (hp : ∀ k, IsPosWeightVec (lam k))
    {μ : ∀ k, Fin (J k) → A} (hinj : ∀ k, Function.Injective (fun jk ↦ (μ k jk).1))
    {ν : Fin K → Measure X} (hν : ∀ k, ν k = ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1) :
    discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1) ≤
      admissibleMultiMixtureDist A φ τ T ν := by
  have hprobA : ∀ μ ∈ A, IsProbabilityMeasure μ := fun μ hμ ↦
    ((hasFinitePhiMoment_iff φ μ).mp (hA μ hμ)).1
  have hcost_lb :
      ENNReal.ofReal (φ (discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1))) ≤
        admissibleMultiMixtureCost A φ τ T ν := by
    rw [admissibleMultiMixtureCost_def]
    refine le_iInf₂ fun γ ⟨hγ_mix, hγ_coup⟩ ↦ ?_
    obtain ⟨w', γ', hw', hγ'_coup, _, hγ_eq⟩ :=
      exists_multiCoupling_decomposition hId hφ hprobA hτ hT hp hinj hν hγ_mix hγ_coup
    have hw'_nn := ((isDiscreteMultiCoupling_iff_sum lam w').mp hw').1
    have hcomp := isCompact_discreteMultiMixtureObj φ τ T (fun k ↦ (hp k).isWeightVec)
      (fun k jk ↦ (μ k jk).1)
    have hs_nn := sInf_discreteMultiMixtureObj_nonneg hφ τ T lam (fun k jk ↦ (μ k jk).1)
    have hs_le : sInf ((discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1)) ''
        {w | IsDiscreteMultiCoupling lam w}) ≤
        discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w' :=
      csInf_le hcomp.bddBelow ⟨w', hw', rfl⟩
    have hphi_le : φ (discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1)) ≤
        discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w' := by
      rw [discreteMultiMixtureDist_def, Real.apply_invNonneg hφ.bijOn hs_nn]
      exact hs_le
    calc ENNReal.ofReal (φ (discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1)))
        ≤ ENNReal.ofReal (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w') :=
          ENNReal.ofReal_le_ofReal hphi_le
      _ = ∑ j, ENNReal.ofReal (w' j) *
            ENNReal.ofReal (φ (multiPhiWassersteinDist φ τ T (fun k ↦ (μ k (j k)).1))) := by
          rw [discreteMultiMixtureObj_def,
            ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hw'_nn j)
              (phi_multiPhi_nonneg hφ τ T _)]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [ENNReal.ofReal_mul (hw'_nn j)]
      _ ≤ ∑ j, ENNReal.ofReal (w' j) * ∫⁻ x, barycenterMapCost φ τ T x ∂(γ' j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          gcongr
          rw [← multiPhiTransportCost_eq_applyENNReal hφ hτ hT fun k ↦ hA _ (μ k (j k)).2,
            multiPhiTransportCost_def]
          exact iInf₂_le (γ' j) (hγ'_coup j)
      _ = ∫⁻ x, barycenterMapCost φ τ T x ∂γ := by
          conv_rhs => rw [hγ_eq]
          simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
  have hinv_le := Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hcost_lb
  have hd_nn : 0 ≤ discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1) := by
    rw [discreteMultiMixtureDist_def]
    exact Real.invNonneg_nonneg hφ.bijOn _
  rw [Real.invENNReal_ofReal φ (hφ.bijOn.mapsTo hd_nn),
    Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn hd_nn] at hinv_le
  have hprob_atom (k : Fin K) (jk : Fin (J k)) : IsProbabilityMeasure (μ k jk).1 :=
    hprobA _ (μ k jk).2
  obtain ⟨w_ex, hw_ex, _, _⟩ := exists_isMinOn_discreteMultiObj φ τ T lam
    (fun k ↦ (hp k).isWeightVec) (fun k jk ↦ (μ k jk).1)
  choose γ_atom hγ_coup hγ_opt _ using fun j : ∀ k, Fin (J k) ↦
    exists_optimal_multiPhi hφ hτ hT (fun k ↦ (μ k (j k)).1)
  have hlt_adm : admissibleMultiMixtureCost A φ τ T ν < ⊤ := by
    have hmc : TauCeti.Measure.IsMultiCoupling (∑ j, ENNReal.ofReal (w_ex j) • γ_atom j) ν := by
      have h' := isMultiCoupling_sum_smul hw_ex (μ := fun k jk ↦ (μ k jk).1) hγ_coup
      rwa [show (fun k ↦ ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1) = ν from
        funext fun k ↦ (hν k).symm] at h'
    have hmem : (∑ j, ENNReal.ofReal (w_ex j) • γ_atom j) ∈
        mixtureFamily (atomMultiCouplings K A) ∧
        TauCeti.Measure.IsMultiCoupling (∑ j, ENNReal.ofReal (w_ex j) • γ_atom j) ν :=
      ⟨mixtureFamily_mono (optimalAtomMultiCouplings_subset φ τ T A)
        (mem_mixtureFamily_optimalAtomMultiCouplings (fun k ↦ (hp k).isWeightVec) hw_ex
          hγ_coup hγ_opt), hmc⟩
    have hfin_int :
        (∫⁻ x, barycenterMapCost φ τ T x ∂(∑ j, ENNReal.ofReal (w_ex j) • γ_atom j)) < ⊤ := by
      simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul, hγ_opt]
      exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (multiPhiTransportCost_lt_top hφ hτ hT fun k ↦ hA _ (μ k (j k)).2)
    rw [admissibleMultiMixtureCost_def]
    exact (iInf₂_le (∑ j, ENNReal.ofReal (w_ex j) • γ_atom j) hmem).trans_lt hfin_int
  have hfin : Real.invENNReal φ (admissibleMultiMixtureCost A φ τ T ν) < ⊤ :=
    invENNReal_lt_top_iff.mpr hlt_adm
  rw [admissibleMultiMixtureDist_def, ← ENNReal.toReal_ofReal hd_nn]
  exact ENNReal.toReal_mono hfin.ne hinv_le

private lemma admissibleMultiMixtureDist_le_discreteMultiMixtureDist {X : Type*} [MetricSpace X]
    [ProperSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ)
    {K : ℕ} [NeZero K] {τ : Fin K → ℝ} (hτ : IsWeightVec τ) {T : (Fin K → X) → X}
    (hT : IsBorelBarycenterMap φ τ T) {J : Fin K → ℕ} {lam : ∀ k, Fin (J k) → ℝ}
    (hlam : ∀ k, IsWeightVec (lam k)) {μ : ∀ k, Fin (J k) → A}
    {ν : Fin K → Measure X} (hν : ∀ k, ν k = ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1) :
    admissibleMultiMixtureDist A φ τ T ν ≤
      discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1) := by
  have hprobA : ∀ μ ∈ A, IsProbabilityMeasure μ := fun μ hμ ↦
    ((hasFinitePhiMoment_iff φ μ).mp (hA μ hμ)).1
  have hprob_atom (k : Fin K) (jk : Fin (J k)) : IsProbabilityMeasure (μ k jk).1 :=
    hprobA _ (μ k jk).2
  obtain ⟨w, hw, _, hinf⟩ :=
    exists_isMinOn_discreteMultiObj φ τ T lam hlam (fun k jk ↦ (μ k jk).1)
  choose γ_atom hγ_coup hγ_opt _ using fun j : ∀ k, Fin (J k) ↦
    exists_optimal_multiPhi hφ hτ hT (fun k ↦ (μ k (j k)).1)
  let γ_mix : Measure (Fin K → X) := ∑ j, ENNReal.ofReal (w j) • γ_atom j
  have hmix_opt : γ_mix ∈ mixtureFamily (optimalAtomMultiCouplings φ τ T A) :=
    mem_mixtureFamily_optimalAtomMultiCouplings hlam hw hγ_coup hγ_opt
  have hmix_coup : TauCeti.Measure.IsMultiCoupling γ_mix ν := by
    have h' := isMultiCoupling_sum_smul hw (μ := fun k jk ↦ (μ k jk).1) hγ_coup
    rwa [show (fun k ↦ ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1) = ν from
      funext fun k ↦ (hν k).symm] at h'
  have hwnn := ((isDiscreteMultiCoupling_iff_sum lam w).mp hw).1
  have hphi_nn (ν' : Fin K → Measure X) : 0 ≤ φ (multiPhiWassersteinDist φ τ T ν') := by
    apply hφ.bijOn.mapsTo
    rw [multiPhiWassersteinDist_def]
    exact ENNReal.toReal_nonneg
  have hcost_γ :
      (∫⁻ x, barycenterMapCost φ τ T x ∂γ_mix) =
        ENNReal.ofReal (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w) := by
    dsimp only [γ_mix]
    rw [discreteMultiMixtureObj_def]
    simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul, hγ_opt]
    have hterm (j : ∀ k, Fin (J k)) :
        ENNReal.ofReal (w j) * multiPhiTransportCost φ τ T (fun k ↦ (μ k (j k)).1) =
          ENNReal.ofReal (w j * φ (multiPhiWassersteinDist φ τ T (fun k ↦ (μ k (j k)).1))) := by
      rw [multiPhiTransportCost_eq_applyENNReal hφ hτ hT fun k ↦ hA _ (μ k (j k)).2,
        ENNReal.ofReal_mul (hwnn j)]
    simp_rw [hterm]
    exact (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hwnn j) (hphi_nn _)).symm
  have hcost_le :
      admissibleMultiMixtureCost A φ τ T ν ≤
        ENNReal.ofReal (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w) := by
    rw [admissibleMultiMixtureCost_def, ← hcost_γ]
    exact iInf₂_le γ_mix ⟨mixtureFamily_mono (optimalAtomMultiCouplings_subset φ τ T A) hmix_opt,
      hmix_coup⟩
  have hinv_le := Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hcost_le
  have hobj_nn : 0 ≤ discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w := by
    rw [discreteMultiMixtureObj_def]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hwnn j) (hphi_nn _)
  rw [Real.invENNReal_ofReal φ hobj_nn] at hinv_le
  rw [admissibleMultiMixtureDist_def, discreteMultiMixtureDist_def, ← hinf]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinv_le).trans_eq
    (ENNReal.toReal_ofReal (Real.invNonneg_nonneg hφ.bijOn _))

private lemma exists_surj_posInj_map {Ω : Type*} [MeasurableSpace Ω] {A : Set (Measure Ω)}
    (hId : IsIdentifiableMixtureFamily A) {K : ℕ} {J J₀ : Fin K → ℕ}
    {lam : ∀ k, Fin (J k) → ℝ} (hlam : ∀ k, IsWeightVec (lam k)) {μ : ∀ k, Fin (J k) → A}
    {lam₀ : ∀ k, Fin (J₀ k) → ℝ} (hp₀ : ∀ k, IsPosWeightVec (lam₀ k))
    {μ₀ : ∀ k, Fin (J₀ k) → A} (hinj₀ : ∀ k, Function.Injective (fun jk ↦ (μ₀ k jk).1))
    (hmix : ∀ k, (∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1) =
      ∑ jk₀, ENNReal.ofReal (lam₀ k jk₀) • (μ₀ k jk₀).1) :
    ∃ (J' : Fin K → ℕ) (_ : ∀ k, NeZero (J' k)) (lam' : ∀ k, Fin (J' k) → ℝ)
      (μ' : ∀ k, Fin (J' k) → A) (ι : ∀ k, Fin (J' k) → Fin (J k))
      (f : ∀ k, Fin (J' k) → Fin (J₀ k)),
      (∀ k, IsPosWeightVec (lam' k)) ∧
      (∀ k, Function.Injective (ι k)) ∧
      (∀ k i, μ k (ι k i) = μ' k i) ∧
      (∀ k i, (μ' k i).1 = (μ₀ k (f k i)).1) ∧
      (∀ k jk₀, (∑ i ∈ Finset.univ.filter (fun i ↦ f k i = jk₀), lam' k i) = lam₀ k jk₀) ∧
      (∀ k jk, (∑ i ∈ Finset.univ.filter (fun i ↦ ι k i = jk), lam' k i) = lam k jk) := by
  classical
  let P (k : Fin K) : Type := {jk : Fin (J k) // 0 < lam k jk}
  have hPne (k : Fin K) : Nonempty (P k) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hz : ∀ jk, lam k jk = 0 := fun jk ↦ le_antisymm
      (not_lt.mp fun hpos ↦ h.false ⟨jk, hpos⟩) ((hlam k).nonneg jk)
    linarith [(hlam k).sum_eq_one, Finset.sum_eq_zero (s := Finset.univ) fun jk _ ↦ hz jk]
  let J' : Fin K → ℕ := fun k ↦ Fintype.card (P k)
  have hJ' (k : Fin K) : NeZero (J' k) := ⟨have := hPne k; Fintype.card_pos.ne'⟩
  let e (k : Fin K) : Fin (J' k) ≃ P k := (Fintype.equivFin (P k)).symm
  let ι : ∀ k, Fin (J' k) → Fin (J k) := fun k i ↦ (e k i).1
  let lam' : ∀ k, Fin (J' k) → ℝ := fun k i ↦ lam k (ι k i)
  let μ' : ∀ k, Fin (J' k) → A := fun k i ↦ μ k (ι k i)
  have hp' (k : Fin K) : IsPosWeightVec (lam' k) := by
    rw [isPosWeightVec_iff]
    refine ⟨fun i ↦ (e k i).2, ?_⟩
    change (∑ i, lam k (e k i).1) = 1
    rw [e k |>.sum_comp fun p : P k ↦ lam k p.1]
    have hs : (∑ p : P k, lam k p.1) =
        ∑ jk ∈ Finset.univ.filter (fun jk ↦ 0 < lam k jk), lam k jk :=
      (Finset.sum_subtype (Finset.univ.filter fun jk ↦ 0 < lam k jk)
        (fun jk ↦ by simp) (fun jk ↦ lam k jk)).symm
    have hzero : (∑ jk ∈ Finset.univ.filter (fun jk ↦ ¬ 0 < lam k jk), lam k jk) = 0 :=
      Finset.sum_eq_zero fun jk hjk ↦
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hjk).2) ((hlam k).nonneg jk)
    rw [hs]
    calc (∑ jk ∈ Finset.univ.filter (fun jk ↦ 0 < lam k jk), lam k jk)
        = (∑ jk ∈ Finset.univ.filter (fun jk ↦ 0 < lam k jk), lam k jk) +
            ∑ jk ∈ Finset.univ.filter (fun jk ↦ ¬ 0 < lam k jk), lam k jk := by
          rw [hzero, add_zero]
      _ = ∑ jk : Fin (J k), lam k jk :=
          Finset.sum_filter_add_sum_filter_not Finset.univ (fun jk ↦ 0 < lam k jk) (lam k)
      _ = 1 := (hlam k).sum_eq_one
  have hsum_eq (k : Fin K) : (∑ i : Fin (J' k), ENNReal.ofReal (lam' k i) • (μ' k i).1) =
      ∑ jk₀, ENNReal.ofReal (lam₀ k jk₀) • (μ₀ k jk₀).1 := by
    rw [← hmix k]
    change (∑ i, ENNReal.ofReal (lam k (e k i).1) • (μ k (e k i).1).1) = _
    rw [e k |>.sum_comp fun p : P k ↦ ENNReal.ofReal (lam k p.1) • (μ k p.1).1,
      ← Finset.sum_subtype (Finset.univ.filter fun jk ↦ 0 < lam k jk)
        (fun jk ↦ by simp) (fun jk ↦ ENNReal.ofReal (lam k jk) • (μ k jk).1),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun jk ↦ 0 < lam k jk)
        fun jk ↦ ENNReal.ofReal (lam k jk) • (μ k jk).1]
    have hzero :
        (∑ jk ∈ Finset.univ.filter (fun jk ↦ ¬ 0 < lam k jk),
          ENNReal.ofReal (lam k jk) • (μ k jk).1) = 0 :=
      Finset.sum_eq_zero fun jk hjk ↦ by
        have hz : lam k jk ≤ 0 := not_lt.mp (Finset.mem_filter.mp hjk).2
        simp [ENNReal.ofReal_of_nonpos hz]
    rw [hzero, add_zero]
  choose f hf_eq hf_sum using fun k ↦
    exists_map_of_sum_smul_eq_posInj hId (hp' k) (hp₀ k) (hinj₀ k) (hsum_eq k)
  refine ⟨J', hJ', lam', μ', ι, f, hp', fun k ↦ Subtype.val_injective.comp (e k).injective,
    fun _ _ ↦ rfl, fun k i ↦ congrArg Subtype.val (hf_eq k i), hf_sum, fun k jk ↦ ?_⟩
  by_cases hpos : 0 < lam k jk
  · let i₀ : Fin (J' k) := (e k).symm ⟨jk, hpos⟩
    have hi₀ : ι k i₀ = jk := by simp [ι, i₀]
    rw [Finset.sum_eq_single i₀]
    · simp [lam', hi₀]
    · intro i hi hne
      exfalso
      have hii : ι k i = jk := (Finset.mem_filter.mp hi).2
      have : e k i = e k i₀ := Subtype.ext (hii.trans hi₀.symm)
      exact hne ((e k).injective this)
    · simp [hi₀]
  · have hz : lam k jk = 0 := le_antisymm (not_lt.mp hpos) ((hlam k).nonneg jk)
    rw [hz]
    exact Finset.sum_eq_zero fun i hi ↦ by
      exfalso
      have h1 := (e k i).2
      rw [show (e k i).1 = jk from (Finset.mem_filter.mp hi).2] at h1
      exact hpos h1

private lemma lift_discreteMultiCoupling_of_posInj {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {A : Set (Measure X)} (hId : IsIdentifiableMixtureFamily A)
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X)
    {J J₀ : Fin K → ℕ} {lam : ∀ k, Fin (J k) → ℝ} (hlam : ∀ k, IsWeightVec (lam k))
    {μ : ∀ k, Fin (J k) → A} {lam₀ : ∀ k, Fin (J₀ k) → ℝ} (hp₀ : ∀ k, IsPosWeightVec (lam₀ k))
    {μ₀ : ∀ k, Fin (J₀ k) → A} (hinj₀ : ∀ k, Function.Injective (fun jk ↦ (μ₀ k jk).1))
    (hmix : ∀ k, (∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1) =
      ∑ jk₀, ENNReal.ofReal (lam₀ k jk₀) • (μ₀ k jk₀).1)
    {w₀ : (∀ k, Fin (J₀ k)) → ℝ} (hw₀ : IsDiscreteMultiCoupling lam₀ w₀) :
    ∃ (J' : Fin K → ℕ) (_ : ∀ k, NeZero (J' k)) (ι : ∀ k, Fin (J' k) → Fin (J k))
      (f : ∀ k, Fin (J' k) → Fin (J₀ k)) (w' : (∀ k, Fin (J' k)) → ℝ)
      (w : (∀ k, Fin (J k)) → ℝ),
      (∀ k, Function.Injective (ι k)) ∧
      (∀ i, 0 ≤ w' i) ∧
      (∀ (i : ∀ k, Fin (J' k)) (k : Fin K), (μ k (ι k (i k))).1 = (μ₀ k (f k (i k))).1) ∧
      (∀ j, w j =
        ∑ i ∈ Finset.univ.filter (fun i : ∀ k, Fin (J' k) ↦ (fun k ↦ ι k (i k)) = j), w' i) ∧
      (∀ j₀, (∑ i ∈ Finset.univ.filter (fun i : ∀ k, Fin (J' k) ↦ (fun k ↦ f k (i k)) = j₀),
        w' i) = w₀ j₀) ∧
      IsDiscreteMultiCoupling lam w ∧
      discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w =
        discreteMultiMixtureObj φ τ T (fun k jk₀ ↦ (μ₀ k jk₀).1) w₀ := by
  classical
  obtain ⟨J', hJ', lam', μ', ι, f, hp', hι_inj, hμ'_eq, hf_eq, hf_sum, hι_sum⟩ :=
    exists_surj_posInj_map hId hlam hp₀ hinj₀ hmix
  let denom : (∀ k, Fin (J₀ k)) → ℝ := fun j₀ ↦ ∏ k, lam₀ k (j₀ k)
  have hden_pos (j₀ : ∀ k, Fin (J₀ k)) : 0 < denom j₀ :=
    Finset.prod_pos fun k _ ↦ (hp₀ k).pos (j₀ k)
  let w' : (∀ k, Fin (J' k)) → ℝ := fun i ↦
    w₀ (fun k ↦ f k (i k)) * (∏ k, lam' k (i k)) / denom (fun k ↦ f k (i k))
  let w : (∀ k, Fin (J k)) → ℝ := fun j ↦
    ∑ i ∈ Finset.univ.filter (fun i : ∀ k, Fin (J' k) ↦ (fun k ↦ ι k (i k)) = j), w' i
  have hw₀_nn := ((isDiscreteMultiCoupling_iff_sum lam₀ w₀).mp hw₀).1
  have hw'_nn : ∀ i, 0 ≤ w' i := fun i ↦
    div_nonneg (mul_nonneg (hw₀_nn _) (Finset.prod_nonneg fun k _ ↦ ((hp' k).pos (i k)).le))
      (hden_pos _).le
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hw'_nn i
  have hw'_marg (k : Fin K) (ik : Fin (J' k)) :
      (∑ i ∈ Finset.univ.filter (fun i : ∀ m, Fin (J' m) ↦ i k = ik), w' i) = lam' k ik := by
    let e : (∀ m : {m : Fin K // m ≠ k}, Fin (J' m.1)) ≃
        {i : ∀ m, Fin (J' m) // i k = ik} :=
      { toFun := fun g ↦ ⟨fun m ↦ if h : m = k then h ▸ ik else g ⟨m, h⟩, by simp⟩
        invFun := fun i m ↦ i.1 m.1
        left_inv := fun g ↦ by ext m; simp [m.2]
        right_inv := fun i ↦ by
          ext m
          by_cases h : m = k
          · subst h; simp [i.2]
          · simp [h] }
    rw [Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))),
      ← e.sum_comp (fun i : {i : ∀ m, Fin (J' m) // i k = ik} ↦ w' i.1)]
    let P_rest := fun j₀ : ∀ m : {m : Fin K // m ≠ k}, Fin (J₀ m.1) ↦
      Fintype.piFinset fun m : {m : Fin K // m ≠ k} ↦
        Finset.univ.filter fun im : Fin (J' m.1) ↦ f m.1 im = j₀ m
    have hpart_u :
        (Finset.univ : Finset (∀ m : {m : Fin K // m ≠ k}, Fin (J' m.1))) =
          Finset.univ.biUnion P_rest := by
      ext u
      simp only [P_rest, Finset.mem_univ, Finset.mem_biUnion, Fintype.mem_piFinset,
        Finset.mem_filter, true_and, true_iff]
      exact ⟨fun m ↦ f m.1 (u m), fun _ ↦ rfl⟩
    have hdisj_u :
        (↑(Finset.univ : Finset (∀ m : {m : Fin K // m ≠ k}, Fin (J₀ m.1))) :
            Set (∀ m : {m : Fin K // m ≠ k}, Fin (J₀ m.1))).PairwiseDisjoint P_rest := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro u ha hb
      exact hab (funext fun m ↦
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha m)).2.symm.trans
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hb m)).2)
    rw [hpart_u, Finset.sum_biUnion hdisj_u]
    let liftJ (j_r : ∀ m : {m : Fin K // m ≠ k}, Fin (J₀ m.1)) : ∀ m : Fin K, Fin (J₀ m) :=
      fun m ↦ if h : m = k then h ▸ f k ik else j_r ⟨m, h⟩
    have hterm_r (j_r : ∀ m : {m : Fin K // m ≠ k}, Fin (J₀ m.1)) :
        (∑ u ∈ P_rest j_r, w' (e u).1) =
          w₀ (liftJ j_r) * (lam' k ik / lam₀ k (f k ik)) := by
      have hu_prod : ∀ u ∈ P_rest j_r,
          w' (e u).1 =
            (w₀ (liftJ j_r) * (lam' k ik / lam₀ k (f k ik))) *
              ∏ m : {m : Fin K // m ≠ k}, (lam' m.1 (u m) / lam₀ m.1 (j_r m)) := by
        intro u hu
        have hf_eq_vec : (fun m ↦ f m ((e u).1 m)) = liftJ j_r := funext fun m ↦ by
          by_cases hm : m = k
          · subst hm; simp [e, liftJ]
          · simp [e, liftJ, hm,
              (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu ⟨m, hm⟩)).2]
        have hden_eq : (∏ k_1, lam₀ k_1 (f k_1 ((e u).1 k_1))) = ∏ m, lam₀ m (liftJ j_r m) :=
          Finset.prod_congr rfl fun m _ ↦ by rw [congrFun hf_eq_vec m]
        dsimp only [w', denom]
        rw [hf_eq_vec, hden_eq]
        have hnum : (∏ m : Fin K, lam' m ((e u).1 m)) =
            lam' k ik * ∏ m : {m : Fin K // m ≠ k}, lam' m.1 (u m) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          refine congr_arg₂ (· * ·) (by simp [e]) ?_
          have hp : (∏ m ∈ Finset.univ.erase k, lam' m ((e u).1 m)) =
              ∏ m : {m : Fin K // m ≠ k}, lam' m.1 ((e u).1 m.1) := by
            rw [← Finset.prod_subtype (Finset.univ.erase k) (fun m ↦ Finset.mem_erase.trans
              (and_iff_left (Finset.mem_univ m))) (fun m ↦ lam' m ((e u).1 m))]
          rw [hp]
          exact Finset.prod_congr rfl fun m _ ↦ by simp [e, m.2]
        have hden : (∏ m : Fin K, lam₀ m (liftJ j_r m)) =
            lam₀ k (f k ik) * ∏ m : {m : Fin K // m ≠ k}, lam₀ m.1 (j_r m) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          refine congr_arg₂ (· * ·) (by simp [liftJ]) ?_
          have hp : (∏ m ∈ Finset.univ.erase k, lam₀ m (liftJ j_r m)) =
              ∏ m : {m : Fin K // m ≠ k}, lam₀ m.1 (liftJ j_r m.1) := by
            rw [← Finset.prod_subtype (Finset.univ.erase k) (fun m ↦ Finset.mem_erase.trans
              (and_iff_left (Finset.mem_univ m))) (fun m ↦ lam₀ m (liftJ j_r m))]
          rw [hp]
          exact Finset.prod_congr rfl fun m _ ↦ by simp [liftJ, m.2]
        rw [hnum, hden, Finset.prod_div_distrib]
        ring
      rw [Finset.sum_congr rfl hu_prod, ← Finset.mul_sum]
      have hprod_sum :
          (∑ u ∈ P_rest j_r, ∏ m : {m : Fin K // m ≠ k}, lam' m.1 (u m) / lam₀ m.1 (j_r m)) =
            1 := by
        have hp :
            (∑ u ∈ P_rest j_r, ∏ m : {m : Fin K // m ≠ k}, lam' m.1 (u m) / lam₀ m.1 (j_r m)) =
              ∏ m : {m : Fin K // m ≠ k},
                ∑ im ∈ Finset.univ.filter (fun im : Fin (J' m.1) ↦ f m.1 im = j_r m),
                  lam' m.1 im / lam₀ m.1 (j_r m) :=
          (Finset.prod_univ_sum
            (fun m : {m : Fin K // m ≠ k} ↦
              Finset.univ.filter (fun im : Fin (J' m.1) ↦ f m.1 im = j_r m))
            (fun m im ↦ lam' m.1 im / lam₀ m.1 (j_r m))).symm
        rw [hp]
        refine Finset.prod_eq_one fun m _ ↦ ?_
        rw [← Finset.sum_div, hf_sum m.1 (j_r m), div_self ((hp₀ m.1).pos _).ne']
      rw [hprod_sum, mul_one]
    simp_rw [hterm_r, ← Finset.sum_mul]
    let eJ : (∀ m : {m : Fin K // m ≠ k}, Fin (J₀ m.1)) ≃
        {j₀ : ∀ m, Fin (J₀ m) // j₀ k = f k ik} :=
      { toFun := fun j_r ↦ ⟨liftJ j_r, by simp [liftJ]⟩
        invFun := fun j₀ m ↦ j₀.1 m.1
        left_inv := fun j_r ↦ by ext m; simp [liftJ, m.2]
        right_inv := fun j₀ ↦ by
          ext m
          by_cases h : m = k
          · subst h; simp [liftJ, j₀.2]
          · simp [liftJ, h] }
    have heJ_sum : (∑ i : ∀ m : {m : Fin K // m ≠ k}, Fin (J₀ m.1), w₀ (liftJ i)) =
        ∑ j₀ ∈ Finset.univ.filter (fun j₀ : ∀ m, Fin (J₀ m) ↦ j₀ k = f k ik), w₀ j₀ := by
      have hs : (∑ i : ∀ m : {m : Fin K // m ≠ k}, Fin (J₀ m.1), w₀ (liftJ i)) =
          ∑ j₀ : {j₀ : ∀ m, Fin (J₀ m) // j₀ k = f k ik}, w₀ j₀.1 :=
        eJ.sum_comp fun j₀ : {j₀ : ∀ m, Fin (J₀ m) // j₀ k = f k ik} ↦ w₀ j₀.1
      rw [hs, ← Finset.sum_subtype _
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
    rw [heJ_sum, ((isDiscreteMultiCoupling_iff_sum lam₀ w₀).mp hw₀).2 k (f k ik),
      mul_div_cancel₀ _ ((hp₀ k).pos _).ne']
  have hw : IsDiscreteMultiCoupling lam w := by
    rw [isDiscreteMultiCoupling_iff_sum]
    refine ⟨hw_nn, fun k jk ↦ ?_⟩
    dsimp only [w]
    have hdisj_j :
        (↑(Finset.univ.filter (fun j : ∀ m, Fin (J m) ↦ j k = jk)) :
            Set (∀ m, Fin (J m))).PairwiseDisjoint
          (fun j ↦ Finset.univ.filter fun i : ∀ m, Fin (J' m) ↦ (fun m ↦ ι m (i m)) = j) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    rw [← Finset.sum_biUnion hdisj_j]
    have hbiUnion_eq :
        (Finset.univ.filter (fun j : ∀ m, Fin (J m) ↦ j k = jk)).biUnion
            (fun j ↦ Finset.univ.filter fun i : ∀ m, Fin (J' m) ↦ (fun m ↦ ι m (i m)) = j) =
          (Finset.univ.filter (fun ik : Fin (J' k) ↦ ι k ik = jk)).biUnion
            (fun ik ↦ Finset.univ.filter fun i : ∀ m, Fin (J' m) ↦ i k = ik) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hjk, hij⟩ ↦ ⟨i k, by rw [← hjk, ← hij], rfl⟩,
        fun ⟨ik, hik, h1⟩ ↦ ⟨fun m ↦ ι m (i m), by simp [h1, hik], rfl⟩⟩
    have hdisj_ik :
        (↑(Finset.univ.filter (fun ik : Fin (J' k) ↦ ι k ik = jk)) :
            Set (Fin (J' k))).PairwiseDisjoint
          (fun ik ↦ Finset.univ.filter fun i : ∀ m, Fin (J' m) ↦ i k = ik) := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro i ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    rw [hbiUnion_eq, Finset.sum_biUnion hdisj_ik]
    simp_rw [hw'_marg k]
    exact hι_sum k jk
  have hfiber (j₀ : ∀ k, Fin (J₀ k)) :
      (∑ i ∈ Finset.univ.filter (fun i : ∀ m, Fin (J' m) ↦ (fun m ↦ f m (i m)) = j₀),
        w' i) = w₀ j₀ := by
    have hprod :
        Finset.univ.filter (fun i : ∀ m, Fin (J' m) ↦ (fun m ↦ f m (i m)) = j₀) =
          Fintype.piFinset fun k ↦ Finset.univ.filter fun ik ↦ f k ik = j₀ k := by
      ext i; simp [funext_iff]
    rw [hprod]
    have hconst : ∀ i ∈ Fintype.piFinset (fun k ↦ Finset.univ.filter fun ik ↦ f k ik = j₀ k),
        w' i = (w₀ j₀ / denom j₀) * ∏ k, lam' k (i k) := fun i hi ↦ by
      have heq : (fun k ↦ f k (i k)) = j₀ := funext fun k ↦
        (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hi) k)).2
      dsimp only [w']
      rw [heq]
      ring
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
    have hp :
        (∑ i ∈ Fintype.piFinset (fun k ↦ Finset.univ.filter fun ik ↦ f k ik = j₀ k),
            ∏ k, lam' k (i k)) =
          ∏ k, ∑ ik ∈ Finset.univ.filter (fun ik ↦ f k ik = j₀ k), lam' k ik :=
      (Finset.prod_univ_sum
        (fun k ↦ Finset.univ.filter (fun ik ↦ f k ik = j₀ k))
        (fun k ik ↦ lam' k ik)).symm
    rw [hp]
    have hden_eq : (∏ k, ∑ ik ∈ Finset.univ.filter (fun ik ↦ f k ik = j₀ k), lam' k ik) =
        denom j₀ :=
      Finset.prod_congr rfl fun k _ ↦ hf_sum k (j₀ k)
    rw [hden_eq, div_mul_cancel₀ _ (hden_pos j₀).ne']
  have hobj_eq :
      discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w =
        discreteMultiMixtureObj φ τ T (fun k jk₀ ↦ (μ₀ k jk₀).1) w₀ := by
    rw [discreteMultiMixtureObj_def, discreteMultiMixtureObj_def]
    dsimp only [w]
    simp_rw [Finset.sum_mul]
    have hdisj_j :
        (↑(Finset.univ : Finset (∀ m, Fin (J m))) : Set (∀ m, Fin (J m))).PairwiseDisjoint
          (fun j ↦ Finset.univ.filter fun i : ∀ m, Fin (J' m) ↦ (fun m ↦ ι m (i m)) = j) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    have hterms : ∀ j : ∀ m, Fin (J m),
        (∑ i ∈ Finset.univ.filter (fun i : ∀ m, Fin (J' m) ↦ (fun m ↦ ι m (i m)) = j),
          w' i * φ (multiPhiWassersteinDist φ τ T (fun k ↦ (μ k (j k)).1))) =
          ∑ i ∈ Finset.univ.filter (fun i : ∀ m, Fin (J' m) ↦ (fun m ↦ ι m (i m)) = j),
            w' i * φ (multiPhiWassersteinDist φ τ T (fun k ↦ (μ₀ k (f k (i k))).1)) := by
      intro j
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have heq : (fun k ↦ (μ k (j k)).1) = fun k ↦ (μ₀ k (f k (i k))).1 := funext fun k ↦ by
        rw [← congrFun (Finset.mem_filter.mp hi).2 k, hμ'_eq k (i k), hf_eq k (i k)]
      rw [heq]
    simp_rw [hterms]
    rw [← Finset.sum_biUnion hdisj_j]
    have huniv :
        (Finset.univ : Finset (∀ m, Fin (J m))).biUnion
            (fun j ↦ Finset.univ.filter fun i : ∀ m, Fin (J' m) ↦ (fun m ↦ ι m (i m)) = j) =
          Finset.univ := by
      ext i; simp
    rw [huniv]
    have hpart_j₀ :
        (Finset.univ : Finset (∀ m, Fin (J' m))) =
          (Finset.univ : Finset (∀ m, Fin (J₀ m))).biUnion
            fun j₀ ↦ Finset.univ.filter fun i : ∀ m, Fin (J' m) ↦ (fun m ↦ f m (i m)) = j₀ := by
      ext i; simp
    have hdisj_j₀ :
        (↑(Finset.univ : Finset (∀ m, Fin (J₀ m))) : Set (∀ m, Fin (J₀ m))).PairwiseDisjoint
          (fun j₀ ↦ Finset.univ.filter fun i : ∀ m, Fin (J' m) ↦ (fun m ↦ f m (i m)) = j₀) := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro i ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    rw [hpart_j₀, Finset.sum_biUnion hdisj_j₀]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    have hterms₀ :
        ∀ i ∈ Finset.univ.filter (fun i : ∀ m, Fin (J' m) ↦ (fun m ↦ f m (i m)) = j₀),
          w' i * φ (multiPhiWassersteinDist φ τ T (fun k ↦ (μ₀ k (f k (i k))).1)) =
            w' i * φ (multiPhiWassersteinDist φ τ T (fun k ↦ (μ₀ k (j₀ k)).1)) := fun i hi ↦ by
      rw [show (fun k ↦ (μ₀ k (f k (i k))).1) = fun k ↦ (μ₀ k (j₀ k)).1 from funext fun k ↦ by
        rw [congrFun (Finset.mem_filter.mp hi).2 k]]
    rw [Finset.sum_congr rfl hterms₀, ← Finset.sum_mul, hfiber j₀]
  exact ⟨J', hJ', ι, f, w', w, hι_inj, hw'_nn, fun i k ↦ by rw [hμ'_eq k (i k), hf_eq k (i k)],
    fun _ ↦ rfl, hfiber, hw, hobj_eq⟩

private lemma discreteMultiMixtureDist_le_posInj {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {A : Set (Measure X)} (hId : IsIdentifiableMixtureFamily A)
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ)
    {K : ℕ} [NeZero K] {τ : Fin K → ℝ} {T : (Fin K → X) → X}
    {J J₀ : Fin K → ℕ} {lam : ∀ k, Fin (J k) → ℝ} (hlam : ∀ k, IsWeightVec (lam k))
    {μ : ∀ k, Fin (J k) → A} {lam₀ : ∀ k, Fin (J₀ k) → ℝ} (hp₀ : ∀ k, IsPosWeightVec (lam₀ k))
    {μ₀ : ∀ k, Fin (J₀ k) → A} (hinj₀ : ∀ k, Function.Injective (fun jk ↦ (μ₀ k jk).1))
    (hmix : ∀ k, (∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1) =
      ∑ jk₀, ENNReal.ofReal (lam₀ k jk₀) • (μ₀ k jk₀).1) :
    discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1) ≤
      discreteMultiMixtureDist φ τ T lam₀ (fun k jk₀ ↦ (μ₀ k jk₀).1) := by
  classical
  have hprobA : ∀ μ ∈ A, IsProbabilityMeasure μ := fun μ hμ ↦
    ((hasFinitePhiMoment_iff φ μ).mp (hA μ hμ)).1
  have hprob₀ (k : Fin K) (jk₀ : Fin (J₀ k)) : IsProbabilityMeasure (μ₀ k jk₀).1 :=
    hprobA _ (μ₀ k jk₀).2
  obtain ⟨w₀, hw₀, _, hinf₀⟩ := exists_isMinOn_discreteMultiObj φ τ T lam₀
    (fun k ↦ (hp₀ k).isWeightVec) (fun k jk₀ ↦ (μ₀ k jk₀).1)
  obtain ⟨_, _, _, _, _, w, _, _, _, _, _, hw, hobj_eq⟩ :=
    lift_discreteMultiCoupling_of_posInj hId φ τ T hlam hp₀ hinj₀ hmix hw₀
  have hcomp := isCompact_discreteMultiMixtureObj φ τ T hlam (fun k jk ↦ (μ k jk).1)
  have hs_nn := sInf_discreteMultiMixtureObj_nonneg hφ τ T lam (fun k jk ↦ (μ k jk).1)
  have hnn₀ := discreteMultiMixtureObj_nonneg hφ τ T (fun k jk₀ ↦ (μ₀ k jk₀).1) hw₀
  rw [discreteMultiMixtureDist_def, discreteMultiMixtureDist_def, ← hinf₀, ← hobj_eq]
  exact hφ.monotoneOn_invNonneg hs_nn (hobj_eq ▸ hnn₀)
    (csInf_le hcomp.bddBelow ⟨w, hw, rfl⟩)

/-- **Theorem 4.6 (Part 1, equivalence `MW = W` and exact cost formula)**: under
`IsIdentifiableMixtureFamily A`, `HasFinitePhiMoment φ` on `A`, and `IsBorelBarycenterMap φ τ T`,
for every tuple of finite mixtures `ν k = ∑ jk, lam k jk • μ k jk`, `admissibleMultiMixtureDist`
equals `discreteMultiMixtureDist`. -/
theorem admissibleMultiMixtureDist_eq_discreteMultiMixtureDist {X : Type*} [MetricSpace X]
    [ProperSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T)
    (ν : Fin K → mixtureFamily A) {J : Fin K → ℕ} {lam : ∀ k, Fin (J k) → ℝ}
    (hlam : ∀ k, IsWeightVec (lam k)) {μ : ∀ k, Fin (J k) → A}
    (hν : ∀ k, (ν k).1 = ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1) :
    admissibleMultiMixtureDist A φ τ T (fun k ↦ (ν k).1) =
      discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1) := by
  obtain ⟨J₀, _, lam₀, μ₀, hp₀, hinj₀, hν₀⟩ := exists_multi_posInjRepr ν
  have h1 := admissibleMultiMixtureDist_le_discreteMultiMixtureDist hφ hA hτ hT hlam hν
  have h2 := discreteMultiMixtureDist_le_admissibleMultiMixtureDist hId hφ hA hτ hT hp₀ hinj₀ hν₀
  have h3 := discreteMultiMixtureDist_le_posInj hId hφ hA (τ := τ) (T := T) hlam hp₀ hinj₀
    (fun k ↦ (hν k).symm.trans (hν₀ k))
  exact le_antisymm h1 (h3.trans h2)

/-- Exact evaluation of `admissibleMultiMixtureCost` via `discreteMultiMixtureDist`. -/
theorem admissibleMultiMixtureCost_eq_ofReal_phi_discrete {X : Type*} [MetricSpace X]
    [ProperSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T)
    (ν : Fin K → mixtureFamily A) {J : Fin K → ℕ} {lam : ∀ k, Fin (J k) → ℝ}
    (hlam : ∀ k, IsWeightVec (lam k)) {μ : ∀ k, Fin (J k) → A}
    (hν : ∀ k, (ν k).1 = ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1) :
    admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1) =
      ENNReal.ofReal (φ (discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1))) := by
  have hprobA : ∀ μ ∈ A, IsProbabilityMeasure μ := fun μ hμ ↦
    ((hasFinitePhiMoment_iff φ μ).mp (hA μ hμ)).1
  have hprob (k : Fin K) (jk : Fin (J k)) : IsProbabilityMeasure (μ k jk).1 :=
    hprobA _ (μ k jk).2
  have heq := admissibleMultiMixtureDist_eq_discreteMultiMixtureDist hId hφ hA hτ hT ν hlam hν
  obtain ⟨w, hw, _, _⟩ := exists_isMinOn_discreteMultiObj φ τ T lam hlam (fun k jk ↦ (μ k jk).1)
  choose γ_atom hγ_coup hγ_opt _ using fun j : ∀ k, Fin (J k) ↦
    exists_optimal_multiPhi hφ hτ hT (fun k ↦ (μ k (j k)).1)
  have hlt : admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1) < ⊤ := by
    have hmc : TauCeti.Measure.IsMultiCoupling (∑ j, ENNReal.ofReal (w j) • γ_atom j)
        (fun k ↦ (ν k).1) := by
      have h' := isMultiCoupling_sum_smul hw (μ := fun k jk ↦ (μ k jk).1) hγ_coup
      rwa [show (fun k ↦ ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1) =
        fun k ↦ (ν k).1 from funext fun k ↦ (hν k).symm] at h'
    have hmem : (∑ j, ENNReal.ofReal (w j) • γ_atom j) ∈
        mixtureFamily (atomMultiCouplings K A) ∧
        TauCeti.Measure.IsMultiCoupling (∑ j, ENNReal.ofReal (w j) • γ_atom j)
          (fun k ↦ (ν k).1) :=
      ⟨mixtureFamily_mono (optimalAtomMultiCouplings_subset φ τ T A)
        (mem_mixtureFamily_optimalAtomMultiCouplings hlam hw hγ_coup hγ_opt), hmc⟩
    have hfin_int :
        (∫⁻ x, barycenterMapCost φ τ T x ∂(∑ j, ENNReal.ofReal (w j) • γ_atom j)) < ⊤ := by
      simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul, hγ_opt]
      exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (multiPhiTransportCost_lt_top hφ hτ hT fun k ↦ hA _ (μ k (j k)).2)
    rw [admissibleMultiMixtureCost_def]
    exact (iInf₂_le (∑ j, ENNReal.ofReal (w j) • γ_atom j) hmem).trans_lt hfin_int
  have hinv_lt : Real.invENNReal φ (admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1)) < ⊤ :=
    invENNReal_lt_top_iff.mpr hlt
  have hnn : 0 ≤ admissibleMultiMixtureDist A φ τ T (fun k ↦ (ν k).1) := by
    rw [admissibleMultiMixtureDist_def]
    exact ENNReal.toReal_nonneg
  calc admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1)
      = Real.applyENNReal φ
          (Real.invENNReal φ (admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1))) :=
          (applyENNReal_invENNReal hφ _).symm
    _ = Real.applyENNReal φ
          (ENNReal.ofReal (admissibleMultiMixtureDist A φ τ T (fun k ↦ (ν k).1))) := by
          rw [admissibleMultiMixtureDist_def, ENNReal.ofReal_toReal hinv_lt.ne]
    _ = ENNReal.ofReal (φ (admissibleMultiMixtureDist A φ τ T (fun k ↦ (ν k).1))) :=
          Real.applyENNReal_ofReal φ hnn
    _ = ENNReal.ofReal (φ (discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1))) := by
          rw [heq]

private lemma mem_argmin_admissibleMultiMixtureCost_of_posInj {X : Type*} [MetricSpace X]
    [ProperSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T)
    (ν : Fin K → mixtureFamily A) {J : Fin K → ℕ}
    {lam : ∀ k, Fin (J k) → ℝ} (hp : ∀ k, IsPosWeightVec (lam k))
    {μ : ∀ k, Fin (J k) → A} (hinj : ∀ k, Function.Injective (fun jk ↦ (μ k jk).1))
    (hν : ∀ k, (ν k).1 = ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1)
    {γ : Measure (Fin K → X)}
    (hγ : γ ∈ mixtureFamily (atomMultiCouplings K A) ∧
      TauCeti.Measure.IsMultiCoupling γ (fun k ↦ (ν k).1) ∧
      ∫⁻ x, barycenterMapCost φ τ T x ∂γ =
        admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1)) :
    ∃ (w : (∀ k, Fin (J k)) → ℝ) (γ_atom : (∀ k, Fin (J k)) → Measure (Fin K → X)),
      IsDiscreteMultiCoupling lam w ∧
      IsMinOn (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1))
        {w' | IsDiscreteMultiCoupling lam w'} w ∧
      (∀ j, TauCeti.Measure.IsMultiCoupling (γ_atom j) (fun k ↦ (μ k (j k)).1) ∧
        ∫⁻ x, barycenterMapCost φ τ T x ∂(γ_atom j) =
          multiPhiTransportCost φ τ T (fun k ↦ (μ k (j k)).1)) ∧
      γ = ∑ j, ENNReal.ofReal (w j) • γ_atom j := by
  have hprobA : ∀ μ ∈ A, IsProbabilityMeasure μ := fun μ hμ ↦
    ((hasFinitePhiMoment_iff φ μ).mp (hA μ hμ)).1
  have hprob (k : Fin K) (jk : Fin (J k)) : IsProbabilityMeasure (μ k jk).1 :=
    hprobA _ (μ k jk).2
  have hcost_eq := admissibleMultiMixtureCost_eq_ofReal_phi_discrete hId hφ hA hτ hT ν
    (fun k ↦ (hp k).isWeightVec) hν
  have hcomp := isCompact_discreteMultiMixtureObj φ τ T (fun k ↦ (hp k).isWeightVec)
    (fun k jk ↦ (μ k jk).1)
  have hs_nn := sInf_discreteMultiMixtureObj_nonneg hφ τ T lam (fun k jk ↦ (μ k jk).1)
  rcases hγ with ⟨hγ_mix, hγ_coup, hγ_opt⟩
  obtain ⟨w, γ_atom, hw, hγ_atom_coup, hγ_atom_w0, rfl⟩ :=
    exists_multiCoupling_decomposition hId hφ hprobA hτ hT hp hinj hν hγ_mix hγ_coup
  have hwnn := ((isDiscreteMultiCoupling_iff_sum lam w).mp hw).1
  have hphi_inf :
      φ (discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1)) =
        sInf ((discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1)) ''
          {w' | IsDiscreteMultiCoupling lam w'}) := by
    rw [discreteMultiMixtureDist_def, Real.apply_invNonneg hφ.bijOn hs_nn]
  have hobj_ge :
      sInf ((discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1)) ''
          {w' | IsDiscreteMultiCoupling lam w'}) ≤
        discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w :=
    csInf_le hcomp.bddBelow ⟨w, hw, rfl⟩
  let f : (∀ k, Fin (J k)) → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal (w j) *
      ENNReal.ofReal (φ (multiPhiWassersteinDist φ τ T (fun k ↦ (μ k (j k)).1)))
  let g : (∀ k, Fin (J k)) → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal (w j) * ∫⁻ x, barycenterMapCost φ τ T x ∂(γ_atom j)
  have hfg_le (j : ∀ k, Fin (J k)) : f j ≤ g j := by
    dsimp only [f, g]
    gcongr
    rw [← multiPhiTransportCost_eq_applyENNReal hφ hτ hT fun k ↦ hA _ (μ k (j k)).2,
      multiPhiTransportCost_def]
    exact iInf₂_le (γ_atom j) (hγ_atom_coup j)
  have hf_sum : ∑ j, f j =
      ENNReal.ofReal (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w) := by
    rw [discreteMultiMixtureObj_def,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hwnn j) (phi_multiPhi_nonneg hφ τ T _)]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; rw [ENNReal.ofReal_mul (hwnn j)]
  have hg_sum : ∑ j, g j =
      ENNReal.ofReal (sInf ((discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1)) ''
        {w' | IsDiscreteMultiCoupling lam w'})) := by
    calc ∑ j, g j
        = ∫⁻ x, barycenterMapCost φ τ T x ∂(∑ j, ENNReal.ofReal (w j) • γ_atom j) := by
            simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul, g]
      _ = admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1) := hγ_opt
      _ = ENNReal.ofReal (sInf ((discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1)) ''
            {w' | IsDiscreteMultiCoupling lam w'})) := by rw [hcost_eq, hphi_inf]
  have hsum_eq : ∑ j, f j = ∑ j, g j := by
    refine le_antisymm (Finset.sum_le_sum fun j _ ↦ hfg_le j) ?_
    rw [hf_sum, hg_sum]
    exact ENNReal.ofReal_le_ofReal hobj_ge
  have hobj_eq : discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w =
      sInf ((discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1)) ''
        {w' | IsDiscreteMultiCoupling lam w'}) := by
    have hof :
        ENNReal.ofReal (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w) =
          ENNReal.ofReal (sInf ((discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1)) ''
            {w' | IsDiscreteMultiCoupling lam w'})) :=
      hf_sum.symm.trans (hsum_eq.trans hg_sum)
    have hobj_nn := discreteMultiMixtureObj_nonneg hφ τ T (fun k jk ↦ (μ k jk).1) hw
    exact (ENNReal.ofReal_eq_ofReal_iff hobj_nn hs_nn).mp hof
  have hw_min : IsMinOn (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1))
      {w' | IsDiscreteMultiCoupling lam w'} w := fun w' hw' ↦ by
    change discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w ≤
      discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w'
    rw [hobj_eq]
    exact csInf_le hcomp.bddBelow ⟨w', hw', rfl⟩
  have hg_ne_top : ∀ j, g j ≠ ⊤ := fun j ↦ by
    have hle : g j ≤ ∑ j', g j' := Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    exact ne_top_of_le_ne_top (hg_sum ▸ ENNReal.ofReal_ne_top) hle
  have hf_ne_top : ∀ j, f j ≠ ⊤ := fun j ↦ ne_top_of_le_ne_top (hg_ne_top j) (hfg_le j)
  have hterm_eq (j : ∀ k, Fin (J k)) : f j = g j := by
    have hreal_eq : ∀ j' ∈ (Finset.univ : Finset (∀ k, Fin (J k))),
        (f j').toReal = (g j').toReal :=
      (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun j' _ ↦ ENNReal.toReal_mono (hg_ne_top j') (hfg_le j'))).mp (by
          rw [← ENNReal.toReal_sum (fun j' _ ↦ hf_ne_top j'),
            ← ENNReal.toReal_sum (fun j' _ ↦ hg_ne_top j'), hsum_eq])
    rw [← ENNReal.ofReal_toReal (hf_ne_top j), ← ENNReal.ofReal_toReal (hg_ne_top j),
      hreal_eq j (Finset.mem_univ j)]
  refine ⟨w, γ_atom, hw, hw_min, fun j ↦ ⟨hγ_atom_coup j, ?_⟩, rfl⟩
  by_cases hw0 : w j = 0
  · exact hγ_atom_w0 j hw0
  · have hw_pos : 0 < w j := lt_of_le_of_ne (hwnn j) (Ne.symm hw0)
    have he0 : ENNReal.ofReal (w j) ≠ 0 := (ENNReal.ofReal_pos.mpr hw_pos).ne'
    have hj := hterm_eq j
    dsimp only [f, g] at hj
    rw [← multiPhiTransportCost_eq_applyENNReal hφ hτ hT fun k ↦ hA _ (μ k (j k)).2] at hj
    exact ((ENNReal.mul_right_inj he0 ENNReal.ofReal_ne_top).mp hj).symm

/-- **Theorem 4.6 (Part 2, minimizer characterization `eq:multimarginal mixture solution`)**:
under `IsIdentifiableMixtureFamily A`, `HasFinitePhiMoment φ` on `A`, `IsBorelBarycenterMap φ τ T`,
and arbitrary finite mixture representations `(lam, μ)` of `ν`, an admissible mixture coupling
`γ ∈ 𝓜Π_K(A) ∩ Π(ν)` minimizes the multimarginal transport cost iff `γ = ∑ j, w j • γ_atom j`
for an optimal discrete multi-coupling `w` and optimal atom multi-couplings `γ_atom j`. -/
theorem mem_argmin_admissibleMultiMixtureCost_iff {X : Type*} [MetricSpace X] [ProperSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T)
    {ν : Fin K → mixtureFamily A} {J : Fin K → ℕ}
    {lam : ∀ k, Fin (J k) → ℝ} (hlam : ∀ k, IsWeightVec (lam k)) {μ : ∀ k, Fin (J k) → A}
    (hν : ∀ k, (ν k).1 = ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1)
    (γ : Measure (Fin K → X)) :
    (γ ∈ mixtureFamily (atomMultiCouplings K A) ∧
        TauCeti.Measure.IsMultiCoupling γ (fun k ↦ (ν k).1) ∧
        ∫⁻ x, barycenterMapCost φ τ T x ∂γ =
          admissibleMultiMixtureCost A φ τ T (fun k ↦ (ν k).1)) ↔
      ∃ (w : (∀ k, Fin (J k)) → ℝ) (γ_atom : (∀ k, Fin (J k)) → Measure (Fin K → X)),
        IsDiscreteMultiCoupling lam w ∧
        IsMinOn (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1))
          {w' | IsDiscreteMultiCoupling lam w'} w ∧
        (∀ j, TauCeti.Measure.IsMultiCoupling (γ_atom j) (fun k ↦ (μ k (j k)).1) ∧
          ∫⁻ x, barycenterMapCost φ τ T x ∂(γ_atom j) =
            multiPhiTransportCost φ τ T (fun k ↦ (μ k (j k)).1)) ∧
        γ = ∑ j, ENNReal.ofReal (w j) • γ_atom j := by
  classical
  have hprobA : ∀ μ ∈ A, IsProbabilityMeasure μ := fun μ hμ ↦
    ((hasFinitePhiMoment_iff φ μ).mp (hA μ hμ)).1
  have hprob (k : Fin K) (jk : Fin (J k)) : IsProbabilityMeasure (μ k jk).1 :=
    hprobA _ (μ k jk).2
  have hcost_eq := admissibleMultiMixtureCost_eq_ofReal_phi_discrete hId hφ hA hτ hT ν hlam hν
  have hcomp := isCompact_discreteMultiMixtureObj φ τ T hlam (fun k jk ↦ (μ k jk).1)
  have hs_nn := sInf_discreteMultiMixtureObj_nonneg hφ τ T lam (fun k jk ↦ (μ k jk).1)
  constructor
  · intro hγ
    obtain ⟨J₀, _, lam₀, μ₀, hp₀, hinj₀, hν₀⟩ := exists_multi_posInjRepr ν
    obtain ⟨w₀, γ₀_atom, hw₀, hw₀_min, hγ₀_opt, hγ_eq⟩ :=
      mem_argmin_admissibleMultiMixtureCost_of_posInj hId hφ hA hτ hT ν hp₀ hinj₀ hν₀ hγ
    obtain ⟨J', hJ', ι, f, w', w, hι_inj, hw'_nn, hμ_eq, hw_def, hfiber, hw, hobj_eq⟩ :=
      lift_discreteMultiCoupling_of_posInj hId φ τ T hlam hp₀ hinj₀
        (fun k ↦ (hν k).symm.trans (hν₀ k)) hw₀
    have hw_min : IsMinOn (discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1))
        {v | IsDiscreteMultiCoupling lam v} w := by
      have hprob₀ (k : Fin K) (jk₀ : Fin (J₀ k)) : IsProbabilityMeasure (μ₀ k jk₀).1 :=
        hprobA _ (μ₀ k jk₀).2
      have hcomp₀ := isCompact_discreteMultiMixtureObj φ τ T (fun k ↦ (hp₀ k).isWeightVec)
        (fun k jk₀ ↦ (μ₀ k jk₀).1)
      have hs₀_nn := sInf_discreteMultiMixtureObj_nonneg hφ τ T lam₀ (fun k jk₀ ↦ (μ₀ k jk₀).1)
      have hinf₀_eq : discreteMultiMixtureObj φ τ T (fun k jk₀ ↦ (μ₀ k jk₀).1) w₀ =
          sInf ((discreteMultiMixtureObj φ τ T (fun k jk₀ ↦ (μ₀ k jk₀).1)) ''
            {v | IsDiscreteMultiCoupling lam₀ v}) :=
        le_antisymm (le_csInf ⟨_, ⟨w₀, hw₀, rfl⟩⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hw₀_min hv))
          (csInf_le hcomp₀.bddBelow ⟨w₀, hw₀, rfl⟩)
      have hdist_eq :
          discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1) =
            discreteMultiMixtureDist φ τ T lam₀ (fun k jk₀ ↦ (μ₀ k jk₀).1) := by
        rw [← admissibleMultiMixtureDist_eq_discreteMultiMixtureDist hId hφ hA hτ hT ν hlam hν,
          admissibleMultiMixtureDist_eq_discreteMultiMixtureDist hId hφ hA hτ hT ν
            (fun k ↦ (hp₀ k).isWeightVec) hν₀]
      have hs_eq :
          sInf ((discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1)) ''
              {v | IsDiscreteMultiCoupling lam v}) =
            sInf ((discreteMultiMixtureObj φ τ T (fun k jk₀ ↦ (μ₀ k jk₀).1)) ''
              {v | IsDiscreteMultiCoupling lam₀ v}) := by
        rw [← Real.apply_invNonneg hφ.bijOn hs_nn, ← Real.apply_invNonneg hφ.bijOn hs₀_nn,
          ← discreteMultiMixtureDist_def, ← discreteMultiMixtureDist_def, hdist_eq]
      intro v hv
      change discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w ≤
        discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) v
      rw [hobj_eq, hinf₀_eq, ← hs_eq]
      exact csInf_le hcomp.bddBelow ⟨v, hv, rfl⟩
    choose γ_fb hγ_fb_coup hγ_fb_opt _ using fun j : ∀ k, Fin (J k) ↦
      exists_optimal_multiPhi hφ hτ hT (fun k ↦ (μ k (j k)).1)
    let Φ : (∀ k, Fin (J' k)) → (∀ k, Fin (J k)) := fun i k ↦ ι k (i k)
    have hΦ_inj : Function.Injective Φ := fun i₁ i₂ h ↦ funext fun k ↦ hι_inj k (congrFun h k)
    let γ_atom : (∀ k, Fin (J k)) → Measure (Fin K → X) := fun j ↦
      if h : ∃ i, Φ i = j then γ₀_atom (fun k ↦ f k (h.choose k)) else γ_fb j
    refine ⟨w, γ_atom, hw, hw_min, fun j ↦ ?_, ?_⟩
    · dsimp only [γ_atom]
      split_ifs with h
      · have h_eq : (fun k ↦ (μ k (j k)).1) = fun k ↦ (μ₀ k (f k (h.choose k))).1 :=
          funext fun k ↦ by rw [← congrFun h.choose_spec k, hμ_eq]
        simpa [h_eq] using hγ₀_opt (fun k ↦ f k (h.choose k))
      · exact ⟨hγ_fb_coup j, hγ_fb_opt j⟩
    · have hw_img (i : ∀ k, Fin (J' k)) : w (Φ i) = w' i := by
        rw [hw_def (Φ i)]
        refine (Finset.sum_eq_single i (fun i' hi' hne ↦ by
          exfalso; exact hne (hΦ_inj (Finset.mem_filter.mp hi').2)) (fun hi ↦ by
          exfalso; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))).trans rfl
      have hγ_img (i : ∀ k, Fin (J' k)) : γ_atom (Φ i) = γ₀_atom (fun k ↦ f k (i k)) := by
        have h_ex : ∃ i', Φ i' = Φ i := ⟨i, rfl⟩
        dsimp only [γ_atom]
        rw [dite_eq_left_of_eq_true (eq_true h_ex), hΦ_inj h_ex.choose_spec]
      have hw_zero_off : ∀ j ∉ Finset.univ.image Φ,
          ENNReal.ofReal (w j) • γ_atom j = 0 := fun j hj ↦ by
        have hf_empty : Finset.univ.filter (fun i : ∀ k, Fin (J' k) ↦ Φ i = j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩)
        rw [hw_def j, hf_empty, Finset.sum_empty, ENNReal.ofReal_zero, zero_smul]
      have hsum_j :
          (∑ j : ∀ k, Fin (J k), ENNReal.ofReal (w j) • γ_atom j) =
            ∑ i : ∀ k, Fin (J' k), ENNReal.ofReal (w' i) • γ₀_atom (fun k ↦ f k (i k)) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image Φ)) fun j _ hj ↦
            hw_zero_off j hj,
          Finset.sum_image fun i₁ _ i₂ _ h ↦ hΦ_inj h]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_img i, hγ_img i]
      have hpart :
          (Finset.univ : Finset (∀ k, Fin (J' k))) =
            (Finset.univ : Finset (∀ k, Fin (J₀ k))).biUnion
              fun j₀ ↦ Finset.univ.filter fun i : ∀ k, Fin (J' k) ↦ (fun k ↦ f k (i k)) = j₀ := by
        ext i; simp
      have hdisj :
          (↑(Finset.univ : Finset (∀ k, Fin (J₀ k))) : Set (∀ k, Fin (J₀ k))).PairwiseDisjoint
            fun j₀ ↦ Finset.univ.filter fun i : ∀ k, Fin (J' k) ↦ (fun k ↦ f k (i k)) = j₀ := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro i ha hb
        exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      rw [hγ_eq, hsum_j, hpart, Finset.sum_biUnion hdisj]
      symm
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      have hterms :
          ∀ i ∈ Finset.univ.filter (fun i : ∀ k, Fin (J' k) ↦ (fun k ↦ f k (i k)) = j₀),
            ENNReal.ofReal (w' i) • γ₀_atom (fun k ↦ f k (i k)) =
              ENNReal.ofReal (w' i) • γ₀_atom j₀ := fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hterms, ← Finset.sum_smul,
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw'_nn i), hfiber j₀]
  · rintro ⟨w, γ_atom, hw, hw_min, hγ_opt, rfl⟩
    have hwnn := ((isDiscreteMultiCoupling_iff_sum lam w).mp hw).1
    have hmix_mem : (∑ j, ENNReal.ofReal (w j) • γ_atom j) ∈
        mixtureFamily (atomMultiCouplings K A) :=
      mixtureFamily_mono (optimalAtomMultiCouplings_subset φ τ T A)
        (mem_mixtureFamily_optimalAtomMultiCouplings hlam hw
          (fun j ↦ (hγ_opt j).1) (fun j ↦ (hγ_opt j).2))
    have hmix_coup : TauCeti.Measure.IsMultiCoupling (∑ j, ENNReal.ofReal (w j) • γ_atom j)
        (fun k ↦ (ν k).1) := by
      have h' := isMultiCoupling_sum_smul hw (μ := fun k jk ↦ (μ k jk).1) (fun j ↦ (hγ_opt j).1)
      rwa [show (fun k ↦ ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1) =
        fun k ↦ (ν k).1 from funext fun k ↦ (hν k).symm] at h'
    refine ⟨hmix_mem, hmix_coup, ?_⟩
    have hterm_int (j : ∀ k, Fin (J k)) :
        ∫⁻ x, barycenterMapCost φ τ T x ∂(γ_atom j) =
          ENNReal.ofReal (φ (multiPhiWassersteinDist φ τ T (fun k ↦ (μ k (j k)).1))) :=
      (hγ_opt j).2.trans
        (multiPhiTransportCost_eq_applyENNReal hφ hτ hT fun k ↦ hA _ (μ k (j k)).2)
    simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul, hterm_int]
    have hobj_eq : discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w =
        φ (discreteMultiMixtureDist φ τ T lam (fun k jk ↦ (μ k jk).1)) := by
      have hinf_eq : discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1) w =
          sInf ((discreteMultiMixtureObj φ τ T (fun k jk ↦ (μ k jk).1)) ''
            {w' | IsDiscreteMultiCoupling lam w'}) :=
        le_antisymm (le_csInf ⟨_, ⟨w, hw, rfl⟩⟩ (by rintro _ ⟨w', hw', rfl⟩; exact hw_min hw'))
          (csInf_le hcomp.bddBelow ⟨w, hw, rfl⟩)
      rw [discreteMultiMixtureDist_def, Real.apply_invNonneg hφ.bijOn hs_nn, hinf_eq]
    rw [hcost_eq, ← hobj_eq, discreteMultiMixtureObj_def,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hwnn j) (phi_multiPhi_nonneg hφ τ T _)]
    exact Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_mul (hwnn j)).symm

end MultiEquivalence

end Papers.arxiv_2606_26482

end
