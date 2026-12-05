module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03429.MCMEvidence
import Mathlib.Tactic.FinCases

/-!
# IMCM Optimization, Finite-$N$ Evidence Discrepancy, State-Space Embedding, and Applications

This module formalizes the algorithmic, model-comparison, and applied data-analysis results from
Sections 6.1.2, 6.3, and 6.4 of Aaron De Clercq, Merijn Moody, and Clélia de Mulatier,
*"Modeling Discrete Data with High-Order Vector Potts Models"* (`arXiv:2606.03429v1`).

## Main declarations

* `empiricalPMF`, `datasetEntropy_eq_pmfShannonEntropyReal`: bridges `datasetEntropy` with
  `InformationTheory.pmfShannonEntropyReal` from `PaperLib.InformationTheory.Entropy.Shannon`.
* `operatorProjDataset`, `operatorEntropy`, `operatorEntropy_neg`, `operatorEntropy_smul_unit`,
  `iccEvidence_operatorProjDataset_neg`, `iccEvidence_operatorProjDataset_smul_unit`:
  1-variable projected datasets, operator Shannon entropy, and invariance of operator entropy and
  rank-1 ICC evidence under negation and unit rescaling.
* `rankOneICC`, `basisIMCMParts`, `basisIMCM`, `basisIMCM_isIMCM`,
  `basisIMCM_maxLikelihood_eq`, `mcmEvidence_basisIMCM_eq`, `basisIMCM_complexity_eq`,
  `imcm_complexity_eq`, `imcm_gaugeEquivalent_and_complexity_eq`: canonical rank-$n$ IMCM induced
  by a basis of $n$ independent operators, closed-form IMCM maximum likelihood and log-likelihood
  `eq:max-likelihood:IMCM`, and equal complexity across all rank-$n$ IMCMs.
* `imcm_max_evidence_ne_max_likelihood_counterexample`: finite-$N$ counterexample refuting the
  paper's claim (`3_MCM.tex:965-966`) that among IMCMs in the same equivalence class, the model
  with largest evidence is also the one with largest maximum likelihood.
* `embedColor`, `embedColorState`, `embedDataset`, `log_mcmEvidence_fixedPartition_eq`,
  `gamma_div_gamma_add_strictAnti`, `log_mcmEvidence_embed_sub_eq`,
  `log_mcmEvidence_embed_strict_lt`, `log_mcmEvidence_embed_diff_eq_of_rank_multiset`:
  closed-form log-evidence `eq:log:evidence:MCM`, strict monotonicity of the complexity penalty
  under state-space embeddings $q_1 < q_2$, and equal log-evidence shifts for identical block-size
  multisets.
* `fixedBasis_mcmEvidence_perm_invariance`, `pairwiseSymmetricOp_colorDot_eq_zero_iff`:
  invariance of fixed-basis MCM evidence under coordinate-wise color permutations and
  characterization of the pairwise agreement operator $\boldsymbol{\mu}_{ij} = (1, q - 1)$.

## Source correspondence

* Section 6.1.2 (`eq:max-likelihood:IMCM`, `3_MCM.tex:969-1017`): `empiricalPMF`,
  `datasetEntropy_eq_pmfShannonEntropyReal`, `operatorProjDataset`, `operatorEntropy`,
  `operatorEntropy_neg`, `operatorEntropy_smul_unit`, `rankOneICC`, `basisIMCM`,
  `basisIMCM_maxLikelihood_eq`, `basisIMCM_complexity_eq`, `imcm_complexity_eq`.
* Section 6.3 (`eq:log:evidence:MCM`, `3_MCM.tex:1127-1188`): `embedColor`,
  `log_mcmEvidence_fixedPartition_eq`, `gamma_div_gamma_add_strictAnti`,
  `log_mcmEvidence_embed_sub_eq`, `log_mcmEvidence_embed_strict_lt`,
  `log_mcmEvidence_embed_diff_eq_of_rank_multiset`, `pairwiseSymmetricOp_colorDot_eq_zero_iff`.
* Sections 6.3.1 & 6.4 (`3_MCM.tex:1095, 1311`): `fixedBasis_mcmEvidence_perm_invariance`.

## Formalization Notes

* In Section 6.1.2 (`3_MCM.tex:965-966`), the paper states that because all IMCMs with $n$ ICCs
  belong to the same equivalence class, the model with the largest evidence among them is also the
  one that has the largest maximum likelihood. This holds only asymptotically as $N \to \infty$
  when all states are observed and fails at finite $N$: for $q = 3$, $n = 2$, $N = 11$,
  `imcm_max_evidence_ne_max_likelihood_counterexample` constructs an explicit dataset
  $\boldsymbol{D}$ and two gauge-equivalent rank-2 IMCMs $\mathcal{M}_1, \mathcal{M}_2$ of equal
  rank, operator count, and geometric complexity such that $\mathcal{M}_2$ has strictly larger
  maximum likelihood (and attains strictly larger likelihood than any parameter vector on
  $\mathcal{M}_1$), yet $\mathcal{M}_1$ has strictly larger exact Bayesian evidence.
-/

public section

open scoped BigOperators Matrix
open InformationTheory TauCeti.Probability

namespace Papers.arxiv_2606_03429

/-! ### Section 6.1.2: Empirical PMF, operator entropy, and IMCM maximum likelihood -/

/-- Empirical probability mass function on `ColorState q r` associated to a nonempty dataset
`D : Fin N → ColorState q r` (`0 < N`), constructed via `PMF.ofFintype`. -/
noncomputable def empiricalPMF {q r N : ℕ} [NeZero q] (hN : 0 < N)
    (D : Fin N → ColorState q r) : PMF (ColorState q r) :=
  PMF.ofFintype (fun ν ↦ ENNReal.ofReal (empiricalProb D ν)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ν _ ↦ empiricalProb_nonneg D ν),
      sum_empiricalProb hN D, ENNReal.ofReal_one])

theorem empiricalPMF_def {q r N : ℕ} [NeZero q] (hN : 0 < N) (D : Fin N → ColorState q r) :
    empiricalPMF hN D =
      PMF.ofFintype (fun ν ↦ ENNReal.ofReal (empiricalProb D ν)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun ν _ ↦ empiricalProb_nonneg D ν),
          sum_empiricalProb hN D, ENNReal.ofReal_one]) := by rfl

@[simp] theorem empiricalPMF_apply {q r N : ℕ} [NeZero q] (hN : 0 < N)
    (D : Fin N → ColorState q r) (ν : ColorState q r) :
    empiricalPMF hN D ν = ENNReal.ofReal (empiricalProb D ν) := by
  rw [empiricalPMF_def, PMF.ofFintype_apply]

/-- Identification of `datasetEntropy D` with `InformationTheory.pmfShannonEntropyReal` applied to
`empiricalPMF hN D`. -/
theorem datasetEntropy_eq_pmfShannonEntropyReal {q r N : ℕ} [NeZero q] (hN : 0 < N)
    (D : Fin N → ColorState q r) :
    datasetEntropy D = pmfShannonEntropyReal (empiricalPMF hN D) := by
  rw [datasetEntropy_def, pmfShannonEntropyReal_def, Real.negMulLog_def]
  simp only [empiricalPMF_apply, neg_mul, Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [ENNReal.toReal_ofReal (empiricalProb_nonneg D ν)]

/-- The 1-variable dataset $\boldsymbol{D}_{\boldsymbol{\mu}}$ recording the scalar projection
$\alpha_i \cdot \boldsymbol{\mu} \in \mathbb{Z}/q\mathbb{Z}$ for each datapoint $i \in
\mathrm{Fin}\,N$ (Section 6.1.2). -/
def operatorProjDataset {q n N : ℕ} (μ : InteractionVec q n) (D : Fin N → ColorState q n) :
    Fin N → ColorState q 1 :=
  fun i _ ↦ colorDot (D i) μ

theorem operatorProjDataset_def {q n N : ℕ} (μ : InteractionVec q n)
    (D : Fin N → ColorState q n) :
    operatorProjDataset μ D = fun i _ ↦ colorDot (D i) μ := by rfl

@[simp] theorem operatorProjDataset_apply {q n N : ℕ} (μ : InteractionVec q n)
    (D : Fin N → ColorState q n) (i : Fin N) (j : Fin 1) :
    operatorProjDataset μ D i j = colorDot (D i) μ := by rfl

/-- The empirical Shannon entropy $S_{\boldsymbol{D}}[\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})]
= S(\boldsymbol{D}_{\boldsymbol{\mu}})$ of a single interaction vector $\boldsymbol{\mu}$ in
dataset $\boldsymbol{D}$ (Section 6.1.2, Eq. `eq:max-likelihood:IMCM`). -/
noncomputable def operatorEntropy {q n N : ℕ} [NeZero q] (μ : InteractionVec q n)
    (D : Fin N → ColorState q n) : ℝ :=
  datasetEntropy (operatorProjDataset μ D)

theorem operatorEntropy_def {q n N : ℕ} [NeZero q] (μ : InteractionVec q n)
    (D : Fin N → ColorState q n) :
    operatorEntropy μ D = datasetEntropy (operatorProjDataset μ D) := by rfl

private def colorStateOneUnitEquiv {q : ℕ} (u : (ZMod q)ˣ) :
    ColorState q 1 ≃ ColorState q 1 where
  toFun x _ := (u : ZMod q) * x 0
  invFun x _ := (↑u⁻¹ : ZMod q) * x 0
  left_inv x := by
    ext j
    fin_cases j
    dsimp only
    rw [← mul_assoc, Units.inv_mul, one_mul]
    rfl
  right_inv x := by
    ext j
    fin_cases j
    dsimp only
    rw [← mul_assoc, Units.mul_inv, one_mul]
    rfl

private lemma operatorProjDataset_smul_unit_eq {q n N : ℕ} (u : (ZMod q)ˣ)
    (μ : InteractionVec q n) (D : Fin N → ColorState q n) :
    operatorProjDataset ((u : ZMod q) • μ) D =
      fun i ↦ colorStateOneUnitEquiv u (operatorProjDataset μ D i) := by
  ext i j
  rw [operatorProjDataset_apply, colorDot_smul_right]
  rfl

/-- Invariance of operator entropy under rescaling $\boldsymbol{\mu} \mapsto u\boldsymbol{\mu}$
by a unit $u \in (\mathbb{Z}/q\mathbb{Z})^\times$ (`3_MCM.tex:1012-1017`). -/
theorem operatorEntropy_smul_unit {q n N : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (μ : InteractionVec q n) (D : Fin N → ColorState q n) :
    operatorEntropy ((u : ZMod q) • μ) D = operatorEntropy μ D := by
  rw [operatorEntropy_def, operatorEntropy_def, operatorProjDataset_smul_unit_eq,
    datasetEntropy_comp_equiv]

/-- Invariance of operator entropy under conjugation $\boldsymbol{\mu} \mapsto -\boldsymbol{\mu}$
(`3_MCM.tex:1006-1008`). -/
theorem operatorEntropy_neg {q n N : ℕ} [NeZero q] (μ : InteractionVec q n)
    (D : Fin N → ColorState q n) :
    operatorEntropy (-μ) D = operatorEntropy μ D := by
  have hneg : -μ = ((-1 : (ZMod q)ˣ) : ZMod q) • μ := by simp
  rw [hneg]
  exact operatorEntropy_smul_unit (-1 : (ZMod q)ˣ) μ D

/-- Invariance of rank-1 ICC evidence under unit rescaling $\boldsymbol{\mu} \mapsto
u\boldsymbol{\mu}$ (`3_MCM.tex:1012-1017`). -/
theorem iccEvidence_operatorProjDataset_smul_unit {q n N : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (μ : InteractionVec q n) (D : Fin N → ColorState q n) :
    iccEvidence (operatorProjDataset ((u : ZMod q) • μ) D) =
      iccEvidence (operatorProjDataset μ D) := by
  rw [operatorProjDataset_smul_unit_eq, iccEvidence_comp_equiv rfl]

/-- Invariance of rank-1 ICC evidence under conjugation $\boldsymbol{\mu} \mapsto
-\boldsymbol{\mu}$. -/
theorem iccEvidence_operatorProjDataset_neg {q n N : ℕ} [NeZero q] (μ : InteractionVec q n)
    (D : Fin N → ColorState q n) :
    iccEvidence (operatorProjDataset (-μ) D) = iccEvidence (operatorProjDataset μ D) := by
  have hneg : -μ = ((-1 : (ZMod q)ˣ) : ZMod q) • μ := by simp
  rw [hneg]
  exact iccEvidence_operatorProjDataset_smul_unit (-1 : (ZMod q)ˣ) μ D

/-- The rank-1 ICC generated by a single interaction vector $\boldsymbol{\mu}$: all nonzero
$\mathbb{Z}/q\mathbb{Z}$-multiples of $\boldsymbol{\mu}$. -/
def rankOneICC {q n : ℕ} [NeZero q] (μ : InteractionVec q n) : Finset (InteractionVec q n) :=
  (Finset.univ.image fun c : ZMod q ↦ c • μ).erase 0

theorem rankOneICC_def {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    rankOneICC μ = (Finset.univ.image fun c : ZMod q ↦ c • μ).erase 0 := by rfl

@[simp] theorem mem_rankOneICC_iff {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n) :
    ν ∈ rankOneICC μ ↔ ν ≠ 0 ∧ ∃ c : ZMod q, c • μ = ν := by
  rw [rankOneICC_def, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨h0, c, _, rfl⟩; exact ⟨h0, c, rfl⟩
  · rintro ⟨h0, c, rfl⟩; exact ⟨h0, c, Finset.mem_univ c, rfl⟩

theorem rankOneICC_eq_span {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    (rankOneICC μ : Set (InteractionVec q n)) =
      {v | v ∈ Submodule.span (ZMod q) ({μ} : Set (InteractionVec q n)) ∧ v ≠ 0} := by
  ext v
  simp only [Finset.mem_coe, mem_rankOneICC_iff, Set.mem_ofPred_eq, Submodule.mem_span_singleton]
  tauto

/-- Rescaling an operator by a unit $u \in (\mathbb{Z}/q\mathbb{Z})^\times$ leaves its generated
$\mathbb{Z}/q\mathbb{Z}$-submodule unchanged (`3_MCM.tex:1012-1017`). -/
theorem span_singleton_smul_unit {q n : ℕ} (u : (ZMod q)ˣ) (μ : InteractionVec q n) :
    Submodule.span (ZMod q) {((u : ZMod q) • μ)} = Submodule.span (ZMod q) {μ} := by
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.smul_mem _ (u : ZMod q) (Submodule.subset_span (Set.mem_singleton μ))
  · rw [Submodule.span_singleton_le_iff_mem]
    have hmem : ((u : ZMod q) • μ) ∈ Submodule.span (ZMod q) {((u : ZMod q) • μ)} :=
      Submodule.subset_span (Set.mem_singleton _)
    have hsm := Submodule.smul_mem _ (↑u⁻¹ : ZMod q) hmem
    rwa [smul_smul, Units.inv_mul, one_smul] at hsm

/-- Negating an operator leaves its generated $\mathbb{Z}/q\mathbb{Z}$-submodule unchanged. -/
theorem span_singleton_neg {q n : ℕ} (μ : InteractionVec q n) :
    Submodule.span (ZMod q) {-μ} = Submodule.span (ZMod q) {μ} := by
  have h : -μ = ((-1 : (ZMod q)ˣ) : ZMod q) • μ := by simp
  rw [h]
  exact span_singleton_smul_unit (-1 : (ZMod q)ˣ) μ

/-- Rescaling an operator by a unit $u \in (\mathbb{Z}/q\mathbb{Z})^\times$ generates the exact
same rank-1 ICC (`3_MCM.tex:1012-1017`). -/
theorem rankOneICC_smul_unit {q n : ℕ} [NeZero q] (u : (ZMod q)ˣ) (μ : InteractionVec q n) :
    rankOneICC ((u : ZMod q) • μ) = rankOneICC μ := by
  ext ν
  simp only [mem_rankOneICC_iff]
  constructor
  · rintro ⟨h0, c, rfl⟩; exact ⟨h0, c * u, by rw [mul_smul]⟩
  · rintro ⟨h0, c, rfl⟩
    exact ⟨h0, c * ↑u⁻¹, by rw [smul_smul, mul_assoc, Units.inv_mul, mul_one]⟩

/-- Conjugate operators $\boldsymbol{\mu}$ and $-\boldsymbol{\mu}$ generate the exact same rank-1
ICC (`3_MCM.tex:1006-1008`). -/
theorem rankOneICC_neg {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    rankOneICC (-μ) = rankOneICC μ := by
  have h : -μ = ((-1 : (ZMod q)ˣ) : ZMod q) • μ := by simp
  rw [h]
  exact rankOneICC_smul_unit (-1 : (ZMod q)ˣ) μ

theorem gtModel_rankOneICC {q n : ℕ} [NeZero q] (T : GaugeTransform q n)
    (μ : InteractionVec q n) :
    gtModel T (rankOneICC μ) = rankOneICC (gtOpVec T μ) := by
  ext ν
  rw [mem_gtModel_iff, mem_rankOneICC_iff, mem_rankOneICC_iff]
  constructor
  · rintro ⟨hinv0, c, hc⟩
    refine ⟨fun h0 ↦ hinv0 (by rw [h0, gtOpVec_zero]), c, ?_⟩
    have h1 := congrArg (gtOpVec T) hc
    rwa [gtOpVec_smul, gtOpVec_gtOpVec_inv] at h1
  · rintro ⟨h0, c, rfl⟩
    refine ⟨fun hinv0 ↦ h0 ?_, c, by rw [gtOpVec_smul, gtOpVec_inv_gtOpVec]⟩
    have h1 := congrArg (gtOpVec T) hinv0
    rwa [gtOpVec_gtOpVec_inv, gtOpVec_zero] at h1

theorem rankOneICC_single {q n : ℕ} [NeZero q] (a : Fin n) :
    rankOneICC (Pi.single a (1 : ZMod q)) = completeBlock ({a} : Finset (Fin n)) := by
  ext ν
  rw [mem_rankOneICC_iff, mem_completeBlock_iff]
  constructor
  · rintro ⟨h0, c, rfl⟩
    refine ⟨h0, fun i hi ↦ ?_⟩
    rw [Finset.mem_singleton]
    by_contra hia
    exact hi (by simp [Pi.single_eq_of_ne hia])
  · rintro ⟨h0, hsupp⟩
    refine ⟨h0, ν a, ?_⟩
    ext i
    by_cases hia : i = a
    · subst hia; simp
    · have hi0 : ν i = 0 := by by_contra hne; exact hia (Finset.mem_singleton.mp (hsupp i hne))
      simp [hi0, Pi.single_eq_of_ne hia]

theorem isCompleteComponent_rankOneICC {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {μ : InteractionVec q n} (hμ : LinearIndependent (ZMod q) ![μ]) :
    IsCompleteComponent (rankOneICC μ) ∧
      modelRank (rankOneICC μ) = 1 ∧
      (rankOneICC μ).card = q - 1 := by
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hμ0 : μ ≠ 0 := hμ.ne_zero 0
  have hsing : ({μ} : Finset (InteractionVec q n)) ⊆ rankOneICC μ := by
    intro v hv
    rw [Finset.mem_singleton.mp hv, mem_rankOneICC_iff]
    exact ⟨hμ0, 1, one_smul _ _⟩
  have hli : IsIndependentOpSet ({μ} : Finset (InteractionVec q n)) := by
    rw [IsIndependentOpSet_def]
    let e : ({μ} : Finset (InteractionVec q n)) ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ⟨μ, Finset.mem_singleton_self μ⟩
        left_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm
        right_inv := fun i ↦ by fin_cases i; rfl }
    have hcomp : (fun x : ({μ} : Finset (InteractionVec q n)) ↦ (x : InteractionVec q n)) =
        (![μ] : Fin 1 → InteractionVec q n) ∘ e := by
      ext x j
      exact congrFun (Finset.mem_singleton.mp x.2) j
    rw [hcomp]
    exact hμ.comp e e.injective
  have hspan : (rankOneICC μ : Set (InteractionVec q n)) =
      {v | v ∈ Submodule.span (ZMod q) (({μ} : Finset (InteractionVec q n)) :
        Set (InteractionVec q n)) ∧ v ≠ 0} := by
    simpa only [Finset.coe_singleton] using rankOneICC_eq_span μ
  have hcomp : IsCompleteComponent (rankOneICC μ) := by
    rw [IsCompleteComponent_def]
    exact ⟨{μ}, hsing, hli, hspan⟩
  have hdim : modelDim (rankOneICC μ) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [modelDim_def]
      refine Nat.sInf_le ⟨{μ}, hli, ?_, Finset.card_singleton μ⟩
      intro v hv
      change v ∈ (rankOneICC μ : Set (InteractionVec q n)) at hv
      rw [hspan] at hv
      exact hv.1
    · have h1 := modelRank_le_modelDim hq (rankOneICC μ)
      have h2 : 1 ≤ modelRank (rankOneICC μ) := by
        rw [modelRank_def]
        refine le_csSup ⟨(rankOneICC μ).card,
          by rintro k ⟨S, hSM, _, rfl⟩; exact Finset.card_le_card hSM⟩
          ⟨{μ}, hsing, hli, Finset.card_singleton μ⟩
      omega
  have hrk : modelRank (rankOneICC μ) = 1 := by
    rw [← hcomp.modelDim_eq_modelRank hq, hdim]
  have hcard : (rankOneICC μ).card = q - 1 := by
    rw [hcomp.card_eq_q_pow_rank_sub_one hq, hrk, pow_one]
  exact ⟨hcomp, hrk, hcard⟩

/-- The family of rank-1 ICCs generated by an $n$-tuple of interaction vectors
$\boldsymbol{b} = (\boldsymbol{\mu}_1, \dots, \boldsymbol{\mu}_n)$. -/
def basisIMCMParts {q n : ℕ} [NeZero q] (b : Fin n → InteractionVec q n) :
    Finset (Finset (InteractionVec q n)) :=
  Finset.univ.image fun a : Fin n ↦ rankOneICC (b a)

theorem basisIMCMParts_def {q n : ℕ} [NeZero q] (b : Fin n → InteractionVec q n) :
    basisIMCMParts b = Finset.univ.image fun a : Fin n ↦ rankOneICC (b a) := by rfl

/-- The canonical rank-$n$ IMCM $\mathcal{M}_{\mathrm{imcm}}(\boldsymbol{b}) = \bigcup_{a=1}^n
(\mathbb{Z}/q\mathbb{Z} \cdot \boldsymbol{\mu}_a \setminus \{\boldsymbol{0}\})$ induced by a
basis $\boldsymbol{b}$ of $n$ independent operators (Section 6.1.2). -/
def basisIMCM {q n : ℕ} [NeZero q] (b : Fin n → InteractionVec q n) :
    Finset (InteractionVec q n) :=
  (basisIMCMParts b).biUnion id

theorem basisIMCM_def {q n : ℕ} [NeZero q] (b : Fin n → InteractionVec q n) :
    basisIMCM b = (basisIMCMParts b).biUnion id := by rfl

theorem basisIMCMParts_smul_units {q n : ℕ} [NeZero q] (u : Fin n → (ZMod q)ˣ)
    (b : Fin n → InteractionVec q n) :
    basisIMCMParts (fun a ↦ (u a : ZMod q) • b a) = basisIMCMParts b := by
  ext C
  simp only [basisIMCMParts_def, Finset.mem_image, Finset.mem_univ, true_and,
    rankOneICC_smul_unit]

theorem basisIMCM_smul_units {q n : ℕ} [NeZero q] (u : Fin n → (ZMod q)ˣ)
    (b : Fin n → InteractionVec q n) :
    basisIMCM (fun a ↦ (u a : ZMod q) • b a) = basisIMCM b := by
  rw [basisIMCM_def, basisIMCM_def, basisIMCMParts_smul_units]

private lemma basisIMCM_preferredBasis_aux {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {b : Fin n → InteractionVec q n} (hb : LinearIndependent (ZMod q) b) :
    ∃ T : GaugeTransform q n,
      (∀ a : Fin n, gtOpVec T (b a) = Pi.single a 1) ∧
      Function.Injective (fun a : Fin n ↦ rankOneICC (b a)) ∧
      IsMCMPartition (basisIMCMParts b) ∧
      modelRank (basisIMCM b) = n ∧
      ∀ C ∈ basisIMCMParts b, modelRank C = 1 := by
  classical
  rcases exists_gaugeTransform_map_to_coords hq hb Function.injective_id with ⟨T, hT⟩
  have hT' : ∀ a : Fin n, gtOpVec T (b a) = Pi.single a 1 := fun a ↦ by
    simpa only [id_eq] using hT a
  have hgt_a : ∀ a : Fin n, gtModel T (rankOneICC (b a)) =
      completeBlock ({a} : Finset (Fin n)) := fun a ↦ by
    rw [gtModel_rankOneICC, hT' a, rankOneICC_single]
  have hdisj_sing : (Set.univ : Set (Fin n)).PairwiseDisjoint (fun a : Fin n ↦ ({a} : Finset _)) :=
    fun a _ c _ hac ↦ Finset.disjoint_singleton.mpr hac
  have hne_sing : ∀ a : Fin n, ({a} : Finset (Fin n)).Nonempty := fun a ↦
    Finset.singleton_nonempty a
  have hcb := isMCMPartition_completeBlocks (q := q) hq (fun a : Fin n ↦ ({a} : Finset _))
    hdisj_sing hne_sing
  have hinj_r : Function.Injective (fun a : Fin n ↦ rankOneICC (b a)) := by
    intro a c hac
    apply hcb.1
    dsimp only
    dsimp only at hac
    rw [← hgt_a a, ← hgt_a c, hac]
  have hparts_img : basisIMCMParts b =
      (Finset.univ.image fun a : Fin n ↦ completeBlock (q := q) {a}).image (gtModel T⁻¹) := by
    rw [Finset.image_image, basisIMCMParts_def]
    refine Finset.image_congr fun a _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [← hgt_a a, gtModel_inv_gtModel]
  have hgt_mcm := hcb.2.1.gtModel T⁻¹
  rw [← hparts_img] at hgt_mcm
  have hrank_M : modelRank (basisIMCM b) = n := by
    rw [basisIMCM_def, hgt_mcm.2.1, modelRank_gtModel, hcb.2.2.1]
    simp
  have hrk1 : ∀ C ∈ basisIMCMParts b, modelRank C = 1 := by
    intro C hC
    rcases Finset.mem_image.mp (basisIMCMParts_def b ▸ hC) with ⟨a, _, rfl⟩
    have hinv : rankOneICC (b a) = gtModel T⁻¹ (completeBlock (q := q) {a}) := by
      rw [← hgt_a a, gtModel_inv_gtModel]
    rw [hinv, modelRank_gtModel, modelRank_completeBlock hq]
    exact Finset.card_singleton a
  exact ⟨T, hT', hinj_r, hgt_mcm.1, hrank_M, hrk1⟩

/-- Every linearly independent $n$-tuple $\boldsymbol{b}$ induces a genuine rank-$n$ IMCM
`basisIMCM b` (`3_MCM.tex:966-968`). -/
theorem basisIMCM_isIMCM {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {b : Fin n → InteractionVec q n} (hb : LinearIndependent (ZMod q) b) :
    IsIMCM (basisIMCM b) ∧ IsMCMPartition (basisIMCMParts b) ∧
      modelRank (basisIMCM b) = n := by
  rcases basisIMCM_preferredBasis_aux hq hb with ⟨_, _, _, hparts, hrank, hrk1⟩
  exact ⟨(IsIMCM_def _).mpr ⟨basisIMCMParts b, hparts, basisIMCM_def b ▸ rfl, hrk1⟩,
    hparts, hrank⟩

private def colorStateSingletonEquiv {q n : ℕ} (a : Fin n) :
    ColorState q ({a} : Finset (Fin n)).card ≃ ColorState q 1 where
  toFun x _ := x ⟨0, by rw [Finset.card_singleton]; exact Nat.zero_lt_one⟩
  invFun y _ := y 0
  left_inv x := by
    ext i
    have hcard : ({a} : Finset (Fin n)).card = 1 := Finset.card_singleton a
    have hi : i = ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩ := by
      ext
      have hlt : i.1 < 1 := hcard ▸ i.isLt
      omega
    rw [hi]
  right_inv y := by ext j; fin_cases j; rfl

private lemma reducedDataset_singleton_eq {q n N : ℕ}
    {T : GaugeTransform q n} {b : Fin n → InteractionVec q n}
    (hT : ∀ a : Fin n, gtOpVec T (b a) = Pi.single a 1)
    (D : Fin N → ColorState q n) (a : Fin n) :
    operatorProjDataset (b a) D =
      fun i ↦ colorStateSingletonEquiv a (reducedDataset T {a} D i) := by
  ext i j
  rw [operatorProjDataset_apply]
  change colorDot (D i) (b a) =
    (reducedDataset T {a} D i) ⟨0, by rw [Finset.card_singleton]; exact Nat.zero_lt_one⟩
  rw [reducedDataset_def]
  dsimp only
  rw [coordRestrict_apply]
  have hmem : ({a} : Finset (Fin n)).orderEmbOfFin rfl
      ⟨0, by rw [Finset.card_singleton]; exact Nat.zero_lt_one⟩ ∈ ({a} : Finset (Fin n)) :=
    Finset.orderEmbOfFin_mem _ _ _
  rw [Finset.mem_singleton.mp hmem]
  calc colorDot (D i) (b a)
      = colorDot (gtColor T (D i)) (gtOpVec T (b a)) :=
          (colorDot_gtColor_gtOpVec T (D i) (b a)).symm
    _ = colorDot (gtColor T (D i)) (Pi.single a 1) := by rw [hT a]
    _ = gtColor T (D i) a := by rw [colorDot_single_right, mul_one]

/-- Maximum-likelihood bound and closed-form log-likelihood for an IMCM generated by a spin basis
$\boldsymbol{b} = (\boldsymbol{\mu}_1, \dots, \boldsymbol{\mu}_n)$ (`3_MCM.tex:969-980`,
Eq. `eq:max-likelihood:IMCM`):
$\log P(\boldsymbol{D} \mid \hat{\boldsymbol{g}}, \mathcal{M}_{\mathrm{imcm}}) = -N \sum_{a=1}^n
S_{\boldsymbol{D}}[\alpha'_a]$. -/
theorem basisIMCM_maxLikelihood_eq {q n N : ℕ} [NeZero q] (hq : 2 ≤ q) (hN : 0 < N)
    {b : Fin n → InteractionVec q n} (hb : LinearIndependent (ZMod q) b)
    {g : InteractionVec q n → ℂ} (hg : IsConjugateParam g) (D : Fin N → ColorState q n) :
    let mleVal := ∏ a : Fin n, ∏ ν : ColorState q 1,
      (empiricalProb (operatorProjDataset (b a) D) ν) ^
        datasetStateCount (operatorProjDataset (b a) D) ν
    datasetLikelihood (basisIMCM b) g D ≤ mleVal ∧
      Real.log mleVal = -(N : ℝ) * ∑ a : Fin n, operatorEntropy (b a) D := by
  classical
  rcases basisIMCM_preferredBasis_aux hq hb with ⟨T, hT, hinj_r, hparts, hrank, hrk1⟩
  let block : Finset (InteractionVec q n) → Finset (Fin n) := fun C ↦
    if h : ∃ a : Fin n, rankOneICC (b a) = C then {Classical.choose h} else ∅
  have hblock_a : ∀ a : Fin n, block (rankOneICC (b a)) = {a} := fun a ↦ by
    dsimp only [block]
    have hex : ∃ c : Fin n, rankOneICC (b c) = rankOneICC (b a) := ⟨a, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), hinj_r (Classical.choose_spec hex)]
  have hdisj : (basisIMCMParts b : Set (Finset (InteractionVec q n))).PairwiseDisjoint block := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp (basisIMCMParts_def b ▸ Finset.mem_coe.mp hC₁) with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp (basisIMCMParts_def b ▸ Finset.mem_coe.mp hC₂) with ⟨a₂, _, rfl⟩
    have ha : a₁ ≠ a₂ := fun h ↦ hne (congrArg (fun x ↦ rankOneICC (b x)) h)
    rw [Function.onFun, hblock_a a₁, hblock_a a₂]
    exact Finset.disjoint_singleton.mpr ha
  have hblock : ∀ C ∈ basisIMCMParts b,
      (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C) := by
    intro C hC
    rcases Finset.mem_image.mp (basisIMCMParts_def b ▸ hC) with ⟨a, _, rfl⟩
    rw [hblock_a a, Finset.card_singleton, hrk1 _ hC, gtModel_rankOneICC, hT a, rankOneICC_single]
    exact ⟨rfl, rfl⟩
  have hmle := preferredBasis_mcm_maxLikelihood_eq hq hN hparts hdisj hblock hg D
  let hePart : Fin n ≃ basisIMCMParts b :=
    Equiv.ofBijective (fun a ↦ ⟨rankOneICC (b a), Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      ⟨fun a₁ a₂ h ↦ hinj_r (congrArg Subtype.val h), fun ⟨C, hC⟩ ↦ by
        rcases Finset.mem_image.mp (basisIMCMParts_def b ▸ hC) with ⟨a, _, rfl⟩
        exact ⟨a, rfl⟩⟩
  have hprod_eq :
      (∏ C : basisIMCMParts b, ∏ ν : ColorState q (block C.1).card,
        (empiricalProb (reducedDataset T (block C.1) D) ν) ^
          datasetStateCount (reducedDataset T (block C.1) D) ν) =
      ∏ a : Fin n, ∏ ν : ColorState q 1,
        (empiricalProb (operatorProjDataset (b a) D) ν) ^
          datasetStateCount (operatorProjDataset (b a) D) ν := by
    rw [← Equiv.prod_comp hePart]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    let he_a := colorStateSingletonEquiv (q := q) a
    have hred : operatorProjDataset (b a) D =
        fun i ↦ he_a (reducedDataset T {a} D i) :=
      reducedDataset_singleton_eq hT D a
    have hba : block (hePart a).1 = {a} := hblock_a a
    rw [hba, ← Equiv.prod_comp he_a]
    refine Finset.prod_congr rfl fun ν _ ↦ ?_
    have hcnt : datasetStateCount (operatorProjDataset (b a) D) (he_a ν) =
        datasetStateCount (reducedDataset T {a} D) ν := by
      rw [hred, datasetStateCount_def, datasetStateCount_def]
      congr 1; ext i
      simp [he_a.injective.eq_iff]
    rw [empiricalProb_def, empiricalProb_def, hcnt]
  have hpref_one :
      (1 / (q : ℝ) ^ (N * (n - modelRank ((basisIMCMParts b).biUnion id)))) = 1 := by
    rw [← basisIMCM_def, hrank, Nat.sub_self, mul_zero, pow_zero, div_one]
  have hsub_zero : ((n - modelRank ((basisIMCMParts b).biUnion id) : ℕ) : ℝ) = 0 := by
    rw [← basisIMCM_def, hrank, Nat.sub_self, Nat.cast_zero]
  have hsum_ent :
      (∑ C : basisIMCMParts b, datasetEntropy (reducedDataset T (block C.1) D)) =
        ∑ a : Fin n, operatorEntropy (b a) D := by
    rw [← Equiv.sum_comp hePart]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hba : block (hePart a).1 = {a} := hblock_a a
    rw [hba, operatorEntropy_def, reducedDataset_singleton_eq hT D a, datasetEntropy_comp_equiv]
  intro mleVal
  dsimp only [mleVal]
  rw [← hprod_eq]
  rcases hmle with ⟨hle, hlog⟩
  refine ⟨?_, ?_⟩
  · rw [hpref_one, one_mul] at hle
    rwa [basisIMCM_def]
  · rw [← one_mul (∏ C : basisIMCMParts b, _), ← hpref_one, hlog, hsub_zero, mul_zero,
      zero_mul, zero_sub, hsum_ent, neg_mul]

/-- Exact MCM evidence of a basis-induced rank-$n$ IMCM equals the product of the 1-variable ICC
evidences of its basis operators:
$P(\boldsymbol{D} \mid \mathcal{M}_{\mathrm{imcm}}(\boldsymbol{b})) =
\prod_{a=1}^n P(\boldsymbol{D}_{\boldsymbol{\mu}_a} \mid \mathcal{M}_{\mathrm{icc}})$. -/
theorem mcmEvidence_basisIMCM_eq {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    {b : Fin n → InteractionVec q n} (hb : LinearIndependent (ZMod q) b)
    (D : Fin N → ColorState q n) :
    mcmEvidence hq (basisIMCM b) D =
      ∏ a : Fin n, iccEvidence (operatorProjDataset (b a) D) := by
  classical
  rcases basisIMCM_preferredBasis_aux hq hb with ⟨T, hT, hinj_r, hparts, hrank, hrk1⟩
  let block : Finset (InteractionVec q n) → Finset (Fin n) := fun C ↦
    if h : ∃ a : Fin n, rankOneICC (b a) = C then {Classical.choose h} else ∅
  have hblock_a : ∀ a : Fin n, block (rankOneICC (b a)) = {a} := fun a ↦ by
    dsimp only [block]
    have hex : ∃ c : Fin n, rankOneICC (b c) = rankOneICC (b a) := ⟨a, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), hinj_r (Classical.choose_spec hex)]
  have hblock : ∀ C ∈ basisIMCMParts b,
      (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C) := by
    intro C hC
    rcases Finset.mem_image.mp (basisIMCMParts_def b ▸ hC) with ⟨a, _, rfl⟩
    rw [hblock_a a, Finset.card_singleton, hrk1 _ hC, gtModel_rankOneICC, hT a, rankOneICC_single]
    exact ⟨rfl, rfl⟩
  rw [mcmEvidence_eq_preferredBasis hq hparts (basisIMCM_def b).symm hblock D,
    preferredBasisMCMEvidence_def, ← basisIMCM_def, hrank, Nat.sub_self, mul_zero, pow_zero,
    div_one, one_mul, basisIMCMParts_def, Finset.prod_image (fun a _ c _ h ↦ hinj_r h)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [hblock_a a, reducedDataset_singleton_eq hT D a]
  exact (iccEvidence_comp_equiv (Finset.card_singleton a) (colorStateSingletonEquiv a)
    (reducedDataset T {a} D)).symm

/-- Every rank-$n$ IMCM partition has $n$ ICCs, $n(q - 1)$ operators, and geometric complexity
$n \cdot c_{\mathrm{icc}}(q, 1)$. -/
theorem imcm_complexity_eq {q n : ℕ} (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts)
    (h1 : ∀ C ∈ parts, modelRank C = 1) (hrank : modelRank (parts.biUnion id) = n) :
    parts.card = n ∧
      (parts.biUnion id).card = n * (q - 1) ∧
      mcmComplexity q parts = (n : ℝ) * iccComplexity q 1 := by
  have hparts_card : parts.card = n := by
    have hr := (hparts.modelRank_eq_sum_and_dim hq).1
    rw [hrank, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one] at hr
    exact hr.symm
  have hcard : (parts.biUnion id).card = n * (q - 1) := by
    rw [hparts.card_eq_sum hq]
    have hsum : (∑ C ∈ parts, (q ^ modelRank C - 1)) = ∑ _C ∈ parts, (q - 1) :=
      Finset.sum_congr rfl fun C hC ↦ by rw [h1 C hC, pow_one]
    rw [hsum, Finset.sum_const, smul_eq_mul, hparts_card]
  have hcomp : mcmComplexity q parts = (n : ℝ) * iccComplexity q 1 := by
    rw [mcmComplexity_def]
    have hsum : (∑ C ∈ parts, iccComplexity q (modelRank C)) =
        ∑ _C ∈ parts, iccComplexity q 1 :=
      Finset.sum_congr rfl fun C hC ↦ by rw [h1 C hC]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hparts_card]
  exact ⟨hparts_card, hcard, hcomp⟩

/-- For any basis $\boldsymbol{b}$ of $n$ independent operators, `basisIMCM b` has $n(q - 1)$
operators, rank $n$, and geometric complexity $n \cdot c_{\mathrm{icc}}(q, 1)$. -/
theorem basisIMCM_complexity_eq {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {b : Fin n → InteractionVec q n} (hb : LinearIndependent (ZMod q) b) :
    (basisIMCM b).card = n * (q - 1) ∧
      modelRank (basisIMCM b) = n ∧
      mcmComplexity q (basisIMCMParts b) = (n : ℝ) * iccComplexity q 1 := by
  rcases basisIMCM_preferredBasis_aux hq hb with ⟨_, _, _, hparts, hrank, hrk1⟩
  have himcm := imcm_complexity_eq hq hparts hrk1 (basisIMCM_def b ▸ hrank)
  exact ⟨basisIMCM_def b ▸ himcm.2.1, hrank, himcm.2.2⟩

/-- All rank-$n$ IMCMs lie in the same gauge-equivalence class and have identical operator count
$n(q - 1)$ (`3_MCM.tex:965-966`). -/
theorem imcm_gaugeEquivalent_and_complexity_eq {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {M₁ M₂ : Finset (InteractionVec q n)}
    (h1 : IsIMCM M₁) (hr1 : modelRank M₁ = n)
    (h2 : IsIMCM M₂) (hr2 : modelRank M₂ = n) :
    IsGaugeEquivalent M₁ M₂ ∧ M₁.card = M₂.card ∧ M₁.card = n * (q - 1) := by
  classical
  rcases (IsIMCM_def M₁).mp h1 with ⟨p₁, hp₁, hu₁, hrk₁⟩
  rcases (IsIMCM_def M₂).mp h2 with ⟨p₂, hp₂, hu₂, hrk₂⟩
  have hc₁ := imcm_complexity_eq hq hp₁ hrk₁ (hu₁ ▸ hr1)
  have hc₂ := imcm_complexity_eq hq hp₂ hrk₂ (hu₂ ▸ hr2)
  have hmult : ∀ k, mcmRankMult p₁ k = mcmRankMult p₂ k := fun k ↦ by
    rw [mcmRankMult_def, mcmRankMult_def]
    by_cases hk : k = 1
    · subst hk
      have hf₁ : p₁.filter (fun C ↦ modelRank C = 1) = p₁ :=
        Finset.filter_true_of_mem fun C hC ↦ hrk₁ C hC
      have hf₂ : p₂.filter (fun C ↦ modelRank C = 1) = p₂ :=
        Finset.filter_true_of_mem fun C hC ↦ hrk₂ C hC
      rw [hf₁, hf₂, hc₁.1, hc₂.1]
    · have hf₁ : p₁.filter (fun C ↦ modelRank C = k) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun C hC ↦ by rw [hrk₁ C hC]; exact Ne.symm hk
      have hf₂ : p₂.filter (fun C ↦ modelRank C = k) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun C hC ↦ by rw [hrk₂ C hC]; exact Ne.symm hk
      rw [hf₁, hf₂]
  have hge := hp₁.isGaugeEquivalent_of_mcmRankMult_eq hq hp₂ hmult
  rw [hu₁, hu₂] at hge
  refine ⟨hge, ?_, hu₁ ▸ hc₁.2.1⟩
  rw [← hu₁, ← hu₂, hc₁.2.1, hc₂.2.1]

/-! ### Erratum #7: Finite-$N$ counterexample to exact evidence = ML equivalence for IMCMs -/

private lemma prod_colorState_three_one {α : Type*} [CommMonoid α] (f : ColorState 3 1 → α) :
    (∏ ν : ColorState 3 1, f ν) = f (fun _ ↦ 0) * f (fun _ ↦ 1) * f (fun _ ↦ 2) := by
  let e : Fin 3 ≃ ColorState 3 1 :=
    { toFun := fun k _ ↦ (k.1 : ZMod 3)
      invFun := fun ν ↦ ⟨(ν 0).val, ZMod.val_lt (ν 0)⟩
      left_inv := fun k ↦ by fin_cases k <;> decide
      right_inv := fun ν ↦ by
        ext j
        fin_cases j
        exact ZMod.natCast_zmod_val (ν 0) }
  have h0 : e 0 = fun _ ↦ 0 := by ext j; fin_cases j; rfl
  have h1 : e 1 = fun _ ↦ 1 := by ext j; fin_cases j; rfl
  have h2 : e 2 = fun _ ↦ 2 := by ext j; fin_cases j; decide
  rw [← Equiv.prod_comp e, Fin.prod_univ_three, h0, h1, h2]

private lemma sum_colorState_three_one_ne {α : Type*} [AddCommMonoid α]
    (f : {ν : ColorState 3 1 // ν ≠ 0} → α) :
    (∑ ν : {ν : ColorState 3 1 // ν ≠ 0}, f ν) =
      f ⟨fun _ ↦ 1, fun h ↦ by have := congrFun h 0; revert this; decide⟩ +
      f ⟨fun _ ↦ 2, fun h ↦ by have := congrFun h 0; revert this; decide⟩ := by
  let h1 : (fun _ : Fin 1 ↦ (1 : ZMod 3)) ≠ 0 := fun h ↦ by
    have := congrFun h 0; revert this; decide
  let h2 : (fun _ : Fin 1 ↦ (2 : ZMod 3)) ≠ 0 := fun h ↦ by
    have := congrFun h 0; revert this; decide
  have hcases : ∀ c : ZMod 3, c ≠ 0 → c = 1 ∨ c = 2 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  let e : Fin 2 ≃ {ν : ColorState 3 1 // ν ≠ 0} :=
    { toFun := fun i ↦ if i = 0 then ⟨fun _ ↦ 1, h1⟩ else ⟨fun _ ↦ 2, h2⟩
      invFun := fun ν ↦ if ν.1 0 = 1 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun ⟨ν, hν⟩ ↦ by
        have h0 : ν 0 ≠ 0 := fun hz ↦ hν (by ext j; fin_cases j; exact hz)
        rcases hcases (ν 0) h0 with hc | hc
        · apply Subtype.ext; ext j; fin_cases j; simp [hc]
        · apply Subtype.ext; ext j; fin_cases j; simp [hc, h21] }
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]
  rfl

private lemma counterexample_bases_linearIndependent :
    let b₁ : Fin 2 → InteractionVec 3 2 := ![![1, 0], ![0, 1]]
    let b₂ : Fin 2 → InteractionVec 3 2 := ![![1, 1], ![0, 1]]
    LinearIndependent (ZMod 3) b₁ ∧ LinearIndependent (ZMod 3) b₂ := by
  intro b₁ b₂
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  refine ⟨fun c hc i ↦ ?_, fun c hc i ↦ ?_⟩
  · have h0 : (∑ j : Fin 2, c j • b₁ j) 0 = 0 := congrFun hc 0
    have h1 : (∑ j : Fin 2, c j • b₁ j) 1 = 0 := congrFun hc 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, b₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    fin_cases i
    · change c 0 = 0; linear_combination h0
    · change c 1 = 0; linear_combination h1
  · have h0 : (∑ j : Fin 2, c j • b₂ j) 0 = 0 := congrFun hc 0
    have h1 : (∑ j : Fin 2, c j • b₂ j) 1 = 0 := congrFun hc 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, b₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    fin_cases i
    · change c 0 = 0; linear_combination h0
    · change c 1 = 0; linear_combination h1 - h0

private lemma counterexample_counts :
    let D : Fin 11 → ColorState 3 2 := fun i ↦
      if i.1 < 8 then ![0, 0]
      else if i.1 = 8 then ![0, 1]
      else if i.1 = 9 then ![1, 0]
      else ![2, 2]
    (datasetStateCount (operatorProjDataset ![1, 0] D) (fun _ ↦ 0) = 9 ∧
     datasetStateCount (operatorProjDataset ![1, 0] D) (fun _ ↦ 1) = 1 ∧
     datasetStateCount (operatorProjDataset ![1, 0] D) (fun _ ↦ 2) = 1) ∧
    (datasetStateCount (operatorProjDataset ![0, 1] D) (fun _ ↦ 0) = 9 ∧
     datasetStateCount (operatorProjDataset ![0, 1] D) (fun _ ↦ 1) = 1 ∧
     datasetStateCount (operatorProjDataset ![0, 1] D) (fun _ ↦ 2) = 1) ∧
    (datasetStateCount (operatorProjDataset ![1, 1] D) (fun _ ↦ 0) = 8 ∧
     datasetStateCount (operatorProjDataset ![1, 1] D) (fun _ ↦ 1) = 3 ∧
     datasetStateCount (operatorProjDataset ![1, 1] D) (fun _ ↦ 2) = 0) := by
  intro D
  simp only [datasetStateCount_def, operatorProjDataset_def, colorDot_def]
  refine ⟨⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩⟩

private lemma colorStateSingletonEquiv_zero {q n : ℕ} (a : Fin n) :
    colorStateSingletonEquiv (q := q) a 0 = 0 := by
  ext j; rfl

private lemma datasetLikelihood_singleton_eq_iccLikelihood {q n N : ℕ} [NeZero q]
    {T : GaugeTransform q n} {b : Fin n → InteractionVec q n}
    (hT : ∀ a : Fin n, gtOpVec T (b a) = Pi.single a 1)
    (D : Fin N → ColorState q n) (a : Fin n) (g : InteractionVec q n → ℂ)
    (g₀ : iccParamSet q 1) (η₀ : {ν : ColorState q 1 // ν ≠ 0} → ℝ)
    (hchart : (iccParamEquivChart q 1 g₀).1 = η₀)
    (hsub : ∀ ν : InteractionVec q ({a} : Finset (Fin n)).card,
      subModelParam ({a} : Finset (Fin n)) g ν =
        g₀.1 (colorStateSingletonEquiv a ν)) :
    datasetLikelihood (Finset.univ.erase 0) (subModelParam ({a} : Finset (Fin n)) g)
        (reducedDataset T ({a} : Finset (Fin n)) D) =
      iccLikelihood (operatorProjDataset (b a) D) η₀ := by
  let e := colorStateSingletonEquiv (q := q) a
  have hcard : ({a} : Finset (Fin n)).card = 1 := Finset.card_singleton a
  let i0 : Fin ({a} : Finset (Fin n)).card := ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩
  have hdot : ∀ α ν : ColorState q ({a} : Finset (Fin n)).card,
      colorDot (e α) (e ν) = colorDot α ν := fun α ν ↦ by
    rw [colorDot_def, colorDot_def, Fin.sum_univ_one]
    have hsum : (∑ j : Fin ({a} : Finset (Fin n)).card, α j * ν j) = α i0 * ν i0 := by
      rw [Finset.sum_eq_single i0]
      · intro j _ hj
        exfalso; apply hj; ext
        have hlt : j.1 < 1 := hcard ▸ j.isLt
        omega
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hsum]
    rfl
  have hspin : ∀ ν α : ColorState q ({a} : Finset (Fin n)).card,
      spinOp (e ν) (e α) = spinOp ν α := fun ν α ↦ by
    rw [spinOp_def, spinOp_def, hdot]
  have he_zero : e 0 = 0 := colorStateSingletonEquiv_zero a
  have henergy : ∀ α : ColorState q ({a} : Finset (Fin n)).card,
      realEnergy (Finset.univ.erase 0) g₀.1 (e α) =
        realEnergy (Finset.univ.erase 0) (subModelParam ({a} : Finset (Fin n)) g) α := fun α ↦ by
    rw [realEnergy_def, realEnergy_def, complexEnergy_def, complexEnergy_def]
    congr 1
    symm
    refine Finset.sum_bij (fun ν _ ↦ e ν) ?_ ?_ ?_ ?_
    · intro ν hν
      rw [Finset.mem_erase] at hν ⊢
      exact ⟨fun h0 ↦ hν.1 (e.injective (h0.trans he_zero.symm)), Finset.mem_univ _⟩
    · intro ν₁ _ ν₂ _ h; exact e.injective h
    · intro μ hμ
      rw [Finset.mem_erase] at hμ
      refine ⟨e.symm μ, Finset.mem_erase.mpr ⟨fun h0 ↦ hμ.1 ?_, Finset.mem_univ _⟩,
        e.apply_symm_apply μ⟩
      calc μ = e (e.symm μ) := (e.apply_symm_apply μ).symm
        _ = e 0 := by rw [h0]
        _ = 0 := he_zero
    · intro ν _
      rw [hsub ν, hspin ν α]
  have hZ : realPartitionFunction (Finset.univ.erase 0) g₀.1 =
      realPartitionFunction (Finset.univ.erase 0) (subModelParam ({a} : Finset (Fin n)) g) := by
    rw [realPartitionFunction_def, realPartitionFunction_def, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun α _ ↦ congrArg Real.exp (henergy α)
  rw [datasetLikelihood_def, iccLikelihood_def, reducedDataset_singleton_eq hT D a]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hr := realSpinModelProb_eq_iccProb_of_equiv g₀ (e (reducedDataset T {a} D i))
  rw [hchart] at hr
  rw [← hr, realSpinModelProb_def, realSpinModelProb_def,
    henergy (reducedDataset T {a} D i), hZ]

/-- **Erratum #7 (`3_MCM.tex:965-966`)**: finite-$N$ counterexample to the paper's claim that
among IMCMs with $n$ ICCs (which all lie in the same equivalence class), the model with the largest
evidence also has the largest maximum likelihood.

For $q = 3$, $n = 2$, $N = 11$, and dataset $\boldsymbol{D}$ with counts $8 \times (0, 0)$,
$1 \times (0, 1)$, $1 \times (1, 0)$, $1 \times (2, 2)$, the two basis-induced rank-2 IMCMs
$\mathcal{M}_1 = \mathcal{M}_{\mathrm{imcm}}(\{(1, 0), (0, 1)\})$ and
$\mathcal{M}_2 = \mathcal{M}_{\mathrm{imcm}}(\{(1, 1), (0, 1)\})$ belong to the same equivalence
class (with equal rank $2$, operator count $4$, and geometric complexity), $\mathcal{M}_2$ has
strictly larger maximum likelihood (and attains strictly larger likelihood than every parameter
vector on $\mathcal{M}_1$), yet $\mathcal{M}_1$ has strictly larger exact Bayesian evidence
(ratio $17/15 > 1$). -/
theorem imcm_max_evidence_ne_max_likelihood_counterexample :
    let D : Fin 11 → ColorState 3 2 := fun i ↦
      if i.1 < 8 then ![0, 0]
      else if i.1 = 8 then ![0, 1]
      else if i.1 = 9 then ![1, 0]
      else ![2, 2]
    let b₁ : Fin 2 → InteractionVec 3 2 := ![![1, 0], ![0, 1]]
    let b₂ : Fin 2 → InteractionVec 3 2 := ![![1, 1], ![0, 1]]
    let M₁ := basisIMCM b₁
    let M₂ := basisIMCM b₂
    let maxLik₁ := ∏ a : Fin 2, ∏ ν : ColorState 3 1,
      (empiricalProb (operatorProjDataset (b₁ a) D) ν) ^
        datasetStateCount (operatorProjDataset (b₁ a) D) ν
    let maxLik₂ := ∏ a : Fin 2, ∏ ν : ColorState 3 1,
      (empiricalProb (operatorProjDataset (b₂ a) D) ν) ^
        datasetStateCount (operatorProjDataset (b₂ a) D) ν
    LinearIndependent (ZMod 3) b₁ ∧
      LinearIndependent (ZMod 3) b₂ ∧
      IsIMCM M₁ ∧ IsIMCM M₂ ∧ IsGaugeEquivalent M₁ M₂ ∧
      M₁.card = M₂.card ∧ modelRank M₁ = modelRank M₂ ∧
      mcmComplexity 3 (basisIMCMParts b₁) = mcmComplexity 3 (basisIMCMParts b₂) ∧
      maxLik₁ < maxLik₂ ∧
      Real.log maxLik₁ < Real.log maxLik₂ ∧
      (∃ g₂ : InteractionVec 3 2 → ℂ, IsConjugateParam g₂ ∧
        ∀ g₁ : InteractionVec 3 2 → ℂ, IsConjugateParam g₁ →
          datasetLikelihood M₁ g₁ D < datasetLikelihood M₂ g₂ D) ∧
      mcmEvidence (by norm_num) M₂ D < mcmEvidence (by norm_num) M₁ D := by
  intro D b₁ b₂ M₁ M₂ maxLik₁ maxLik₂
  have hb1 : LinearIndependent (ZMod 3) b₁ := counterexample_bases_linearIndependent.1
  have hb2 : LinearIndependent (ZMod 3) b₂ := counterexample_bases_linearIndependent.2
  have hm1 := basisIMCM_isIMCM (by norm_num) hb1
  have hm2 := basisIMCM_isIMCM (by norm_num) hb2
  have hc1 := basisIMCM_complexity_eq (by norm_num) hb1
  have hc2 := basisIMCM_complexity_eq (by norm_num) hb2
  have hge := imcm_gaugeEquivalent_and_complexity_eq (by norm_num) hm1.1 hm1.2.2 hm2.1 hm2.2.2
  have hcnt :
      (datasetStateCount (operatorProjDataset ![1, 0] D) (fun _ ↦ 0) = 9 ∧
       datasetStateCount (operatorProjDataset ![1, 0] D) (fun _ ↦ 1) = 1 ∧
       datasetStateCount (operatorProjDataset ![1, 0] D) (fun _ ↦ 2) = 1) ∧
      (datasetStateCount (operatorProjDataset ![0, 1] D) (fun _ ↦ 0) = 9 ∧
       datasetStateCount (operatorProjDataset ![0, 1] D) (fun _ ↦ 1) = 1 ∧
       datasetStateCount (operatorProjDataset ![0, 1] D) (fun _ ↦ 2) = 1) ∧
      (datasetStateCount (operatorProjDataset ![1, 1] D) (fun _ ↦ 0) = 8 ∧
       datasetStateCount (operatorProjDataset ![1, 1] D) (fun _ ↦ 1) = 3 ∧
       datasetStateCount (operatorProjDataset ![1, 1] D) (fun _ ↦ 2) = 0) :=
    counterexample_counts
  have hb10 : b₁ 0 = ![1, 0] := rfl
  have hb11 : b₁ 1 = ![0, 1] := rfl
  have hb20 : b₂ 0 = ![1, 1] := rfl
  have hb21 : b₂ 1 = ![0, 1] := rfl
  have hml1_eq : maxLik₁ =
      ((9 / 11 : ℝ) ^ 9 * (1 / 11 : ℝ) ^ 1 * (1 / 11 : ℝ) ^ 1) *
        ((9 / 11 : ℝ) ^ 9 * (1 / 11 : ℝ) ^ 1 * (1 / 11 : ℝ) ^ 1) := by
    dsimp only [maxLik₁]
    rw [Fin.prod_univ_two, prod_colorState_three_one, prod_colorState_three_one, hb10, hb11]
    simp only [empiricalProb_def]
    rw [hcnt.1.1, hcnt.1.2.1, hcnt.1.2.2, hcnt.2.1.1, hcnt.2.1.2.1, hcnt.2.1.2.2]
    norm_num
  have hml2_eq : maxLik₂ =
      ((8 / 11 : ℝ) ^ 8 * (3 / 11 : ℝ) ^ 3 * (0 / 11 : ℝ) ^ 0) *
        ((9 / 11 : ℝ) ^ 9 * (1 / 11 : ℝ) ^ 1 * (1 / 11 : ℝ) ^ 1) := by
    dsimp only [maxLik₂]
    rw [Fin.prod_univ_two, prod_colorState_three_one, prod_colorState_three_one, hb20, hb21]
    simp only [empiricalProb_def]
    rw [hcnt.2.2.1, hcnt.2.2.2.1, hcnt.2.2.2.2, hcnt.2.1.1, hcnt.2.1.2.1, hcnt.2.1.2.2]
    norm_num
  have hml_lt : maxLik₁ < maxLik₂ := by rw [hml1_eq, hml2_eq]; norm_num
  have hml1_pos : 0 < maxLik₁ := by rw [hml1_eq]; norm_num
  have hlog_lt : Real.log maxLik₁ < Real.log maxLik₂ := Real.log_lt_log hml1_pos hml_lt
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have hex_g2 : ∃ g₂ : InteractionVec 3 2 → ℂ, IsConjugateParam g₂ ∧
      ∀ g₁ : InteractionVec 3 2 → ℂ, IsConjugateParam g₁ →
        datasetLikelihood M₁ g₁ D < datasetLikelihood M₂ g₂ D := by
    classical
    rcases basisIMCM_preferredBasis_aux (by norm_num : 2 ≤ 3) hb2 with
      ⟨T, hT, hinj_r, hparts, hrank, hrk1⟩
    let block : Finset (InteractionVec 3 2) → Finset (Fin 2) := fun C ↦
      if h : ∃ a : Fin 2, rankOneICC (b₂ a) = C then {Classical.choose h} else ∅
    have hblock_a : ∀ a : Fin 2, block (rankOneICC (b₂ a)) = {a} := fun a ↦ by
      dsimp only [block]
      have hex : ∃ c : Fin 2, rankOneICC (b₂ c) = rankOneICC (b₂ a) := ⟨a, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex), hinj_r (Classical.choose_spec hex)]
    have hdisj :
        (basisIMCMParts b₂ : Set (Finset (InteractionVec 3 2))).PairwiseDisjoint block := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp (basisIMCMParts_def b₂ ▸ Finset.mem_coe.mp hC₁) with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp (basisIMCMParts_def b₂ ▸ Finset.mem_coe.mp hC₂) with ⟨a₂, _, rfl⟩
      have ha : a₁ ≠ a₂ := fun h ↦ hne (congrArg (fun x ↦ rankOneICC (b₂ x)) h)
      rw [Function.onFun, hblock_a a₁, hblock_a a₂]
      exact Finset.disjoint_singleton.mpr ha
    have hblock : ∀ C ∈ basisIMCMParts b₂,
        (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C) := by
      intro C hC
      rcases Finset.mem_image.mp (basisIMCMParts_def b₂ ▸ hC) with ⟨a, _, rfl⟩
      rw [hblock_a a, Finset.card_singleton, hrk1 _ hC, gtModel_rankOneICC, hT a, rankOneICC_single]
      exact ⟨rfl, rfl⟩
    let η₀ : {ν : ColorState 3 1 // ν ≠ 0} → ℝ := fun ν ↦ if ν.1 0 = 1 then 27 / 100 else 1 / 100
    let η₁ : {ν : ColorState 3 1 // ν ≠ 0} → ℝ := fun _ ↦ 1 / 11
    have hη₀ : η₀ ∈ dirichletChartRegion (0 : ColorState 3 1) := by
      rw [mem_dirichletChartRegion_iff]
      refine ⟨fun ν ↦ by dsimp only [η₀]; split_ifs <;> norm_num, ?_⟩
      rw [sum_colorState_three_one_ne]
      dsimp only [η₀]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h21)]
      norm_num
    have hη₁ : η₁ ∈ dirichletChartRegion (0 : ColorState 3 1) := by
      rw [mem_dirichletChartRegion_iff]
      refine ⟨fun _ ↦ by norm_num, ?_⟩
      rw [sum_colorState_three_one_ne]
      dsimp only [η₁]
      norm_num
    let g₀' := (iccParamEquivChart 3 1).symm ⟨η₀, hη₀⟩
    let g₁' := (iccParamEquivChart 3 1).symm ⟨η₁, hη₁⟩
    let g' : InteractionVec 3 2 → ℂ := fun μ ↦
      if μ = 0 then 0
      else if μ 1 = 0 then g₀'.1 (coordRestrict ({0} : Finset (Fin 2)) μ)
      else if μ 0 = 0 then g₁'.1 (coordRestrict ({1} : Finset (Fin 2)) μ)
      else 0
    have hg₀'_prop := (mem_iccParamSet_iff g₀'.1).mp g₀'.2
    have hg₁'_prop := (mem_iccParamSet_iff g₁'.1).mp g₁'.2
    have hg' : IsConjugateParam g' := by
      rw [IsConjugateParam_def]
      intro μ
      by_cases h0 : μ = 0
      · subst h0; simp [g']
      · have hn0 : -μ ≠ 0 := neg_ne_zero.mpr h0
        by_cases h1 : μ 1 = 0
        · have hn1 : (-μ) 1 = 0 := by simp [h1]
          have hcr : coordRestrict ({0} : Finset (Fin 2)) (-μ) =
              -coordRestrict ({0} : Finset (Fin 2)) μ := by
            ext j; simp [coordRestrict_apply]
          simp only [g', h0, hn0, h1, hn1, ↓reduceIte, hcr]
          exact (IsConjugateParam_def _).mp hg₀'_prop.2 _
        · have hn1 : (-μ) 1 ≠ 0 := by simp [h1]
          by_cases h2 : μ 0 = 0
          · have hn2 : (-μ) 0 = 0 := by simp [h2]
            have hcr : coordRestrict ({1} : Finset (Fin 2)) (-μ) =
                -coordRestrict ({1} : Finset (Fin 2)) μ := by
              ext j; simp [coordRestrict_apply]
            simp only [g', h0, hn0, h1, hn1, h2, hn2, ↓reduceIte, hcr]
            exact (IsConjugateParam_def _).mp hg₁'_prop.2 _
          · simp [g', h0, hn0, h1, h2]
    let g₂ := gtParam T⁻¹ g'
    refine ⟨g₂, hg'.gtParam T⁻¹, fun g₁ hg₁ ↦ ?_⟩
    have hlik_le := (basisIMCM_maxLikelihood_eq (by norm_num) (by norm_num : 0 < 11) hb1 hg₁ D).1
    have hgt_param : gtParam T g₂ = g' := by
      dsimp only [g₂]; rw [← gtParam_mul, inv_mul_cancel, gtParam_one]
    have hsub0 : ∀ ν : InteractionVec 3 ({0} : Finset (Fin 2)).card,
        subModelParam ({0} : Finset (Fin 2)) (gtParam T g₂) ν =
          g₀'.1 (colorStateSingletonEquiv 0 ν) := fun ν ↦ by
      rw [hgt_param, subModelParam_def]
      dsimp only
      by_cases hν : ν = 0
      · subst hν
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), colorStateSingletonEquiv_zero, hg₀'_prop.1]
      · have hne0 : coordEmbed ({0} : Finset (Fin 2)) ν ≠ 0 := fun h ↦
          hν (coordEmbed_injective _ (h.trans (coordEmbed_zero _).symm))
        have h10 : (coordEmbed ({0} : Finset (Fin 2)) ν) 1 = 0 :=
          coordEmbed_apply_of_notMem _ ν (by decide)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hν)]
        simp only [g', hne0, h10, ↓reduceIte, coordRestrict_coordEmbed]
        have hcard0 : ({0} : Finset (Fin 2)).card = 1 := Finset.card_singleton 0
        have hveq : (fun j : Fin 1 ↦ ν ⟨j.1, by rw [hcard0]; exact j.isLt⟩) =
            colorStateSingletonEquiv 0 ν := by
          ext j; fin_cases j; rfl
        rw [← hveq]
        rfl
    have hsub1 : ∀ ν : InteractionVec 3 ({1} : Finset (Fin 2)).card,
        subModelParam ({1} : Finset (Fin 2)) (gtParam T g₂) ν =
          g₁'.1 (colorStateSingletonEquiv 1 ν) := fun ν ↦ by
      rw [hgt_param, subModelParam_def]
      dsimp only
      by_cases hν : ν = 0
      · subst hν
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), colorStateSingletonEquiv_zero, hg₁'_prop.1]
      · have hne0 : coordEmbed ({1} : Finset (Fin 2)) ν ≠ 0 := fun h ↦
          hν (coordEmbed_injective _ (h.trans (coordEmbed_zero _).symm))
        have h00 : (coordEmbed ({1} : Finset (Fin 2)) ν) 0 = 0 :=
          coordEmbed_apply_of_notMem _ ν (by decide)
        have h1ne : (coordEmbed ({1} : Finset (Fin 2)) ν) 1 ≠ 0 := by
          intro h10
          apply hne0
          ext j; fin_cases j <;> [exact h00; exact h10]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hν)]
        simp only [g', hne0, h1ne, h00, ↓reduceIte, coordRestrict_coordEmbed]
        have hcard1 : ({1} : Finset (Fin 2)).card = 1 := Finset.card_singleton 1
        have hveq : (fun j : Fin 1 ↦ ν ⟨j.1, by rw [hcard1]; exact j.isLt⟩) =
            colorStateSingletonEquiv 1 ν := by
          ext j; fin_cases j; rfl
        rw [← hveq]
        rfl
    have hlik2_eq : datasetLikelihood M₂ g₂ D =
        iccLikelihood (operatorProjDataset (b₂ 0) D) η₀ *
          iccLikelihood (operatorProjDataset (b₂ 1) D) η₁ := by
      have hm := preferredBasis_mcm_likelihood_eq (by norm_num : 2 ≤ 3) hparts hdisj hblock g₂ D
      rw [← basisIMCM_def] at hm
      rw [hm, hrank, Nat.sub_self, mul_zero, pow_zero, div_one, one_mul]
      let hePart : Fin 2 ≃ basisIMCMParts b₂ :=
        Equiv.ofBijective
          (fun a ↦ ⟨rankOneICC (b₂ a), Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
          ⟨fun a₁ a₂ h ↦ hinj_r (congrArg Subtype.val h), fun ⟨C, hC⟩ ↦ by
            rcases Finset.mem_image.mp (basisIMCMParts_def b₂ ▸ hC) with ⟨a, _, rfl⟩
            exact ⟨a, rfl⟩⟩
      rw [← Equiv.prod_comp hePart, Fin.prod_univ_two]
      have hba0 : block (hePart 0).1 = {0} := hblock_a 0
      have hba1 : block (hePart 1).1 = {1} := hblock_a 1
      rw [hba0, hba1,
        datasetLikelihood_singleton_eq_iccLikelihood hT D 0 (gtParam T g₂) g₀' η₀
          (congrArg Subtype.val ((iccParamEquivChart 3 1).apply_symm_apply ⟨η₀, hη₀⟩)) hsub0,
        datasetLikelihood_singleton_eq_iccLikelihood hT D 1 (gtParam T g₂) g₁' η₁
          (congrArg Subtype.val ((iccParamEquivChart 3 1).apply_symm_apply ⟨η₁, hη₁⟩)) hsub1]
    have hη0_eval : iccLikelihood (operatorProjDataset (b₂ 0) D) η₀ =
        (72 / 100 : ℝ) ^ 8 * (27 / 100 : ℝ) ^ 3 * (1 / 100 : ℝ) ^ 0 := by
      rw [iccLikelihood_eq_prod_counts, prod_colorState_three_one, hb20,
        hcnt.2.2.1, hcnt.2.2.2.1, hcnt.2.2.2.2]
      have h0 : iccProb η₀ (fun _ ↦ 0) = 72 / 100 := by
        change iccProb η₀ 0 = 72 / 100
        rw [iccProb_apply_zero, sum_colorState_three_one_ne]
        dsimp only [η₀]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h21)]
        norm_num
      have h1 : iccProb η₀ (fun _ ↦ 1) = 27 / 100 := by
        rw [iccProb_apply_of_ne _ (fun h ↦ by have := congrFun h 0; revert this; decide)]
        dsimp only [η₀]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
      have h2 : iccProb η₀ (fun _ ↦ 2) = 1 / 100 := by
        rw [iccProb_apply_of_ne _ (fun h ↦ by have := congrFun h 0; revert this; decide)]
        dsimp only [η₀]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h h21)
      rw [h0, h1, h2]
    have hη1_eval : iccLikelihood (operatorProjDataset (b₂ 1) D) η₁ =
        (9 / 11 : ℝ) ^ 9 * (1 / 11 : ℝ) ^ 1 * (1 / 11 : ℝ) ^ 1 := by
      rw [iccLikelihood_eq_prod_counts, prod_colorState_three_one, hb21,
        hcnt.2.1.1, hcnt.2.1.2.1, hcnt.2.1.2.2]
      have h0 : iccProb η₁ (fun _ ↦ 0) = 9 / 11 := by
        change iccProb η₁ 0 = 9 / 11
        rw [iccProb_apply_zero, sum_colorState_three_one_ne]
        dsimp only [η₁]; norm_num
      have h1 : iccProb η₁ (fun _ ↦ 1) = 1 / 11 := by
        rw [iccProb_apply_of_ne _ (fun h ↦ by have := congrFun h 0; revert this; decide)]
      have h2 : iccProb η₁ (fun _ ↦ 2) = 1 / 11 := by
        rw [iccProb_apply_of_ne _ (fun h ↦ by have := congrFun h 0; revert this; decide)]
      rw [h0, h1, h2]
    have hcmp : maxLik₁ < datasetLikelihood M₂ g₂ D := by
      rw [hml1_eq, hlik2_eq, hη0_eval, hη1_eval]; norm_num
    exact lt_of_le_of_lt hlik_le hcmp
  have hev_lt : mcmEvidence (by norm_num) M₂ D < mcmEvidence (by norm_num) M₁ D := by
    rw [mcmEvidence_basisIMCM_eq (by norm_num) hb1 D,
      mcmEvidence_basisIMCM_eq (by norm_num) hb2 D, Fin.prod_univ_two, Fin.prod_univ_two,
      hb10, hb11, hb20, hb21]
    refine mul_lt_mul_of_pos_right ?_ (iccEvidence_pos _)
    rw [iccEvidence_def, iccEvidence_def, prod_colorState_three_one, prod_colorState_three_one,
      hcnt.1.1, hcnt.1.2.1, hcnt.1.2.2, hcnt.2.2.1, hcnt.2.2.2.1, hcnt.2.2.2.2]
    have hg9 : Real.Gamma ((9 : ℝ) + 1 / 2) = (17 / 2 : ℝ) * Real.Gamma ((8 : ℝ) + 1 / 2) := by
      rw [show (9 : ℝ) + 1 / 2 = ((8 : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one (by norm_num)]
      norm_num
    have hg1 : Real.Gamma ((1 : ℝ) + 1 / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
      rw [show (1 : ℝ) + 1 / 2 = (1 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num)]
    have hg3 : Real.Gamma ((3 : ℝ) + 1 / 2) = (15 / 8 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
      rw [show (3 : ℝ) + 1 / 2 = ((2 : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one (by norm_num),
        show (2 : ℝ) + 1 / 2 = ((1 : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one (by norm_num), hg1]
      ring
    have hpref_pos : 0 < Real.Gamma ((3 ^ 1 : ℝ) / 2) / Real.Gamma ((11 : ℝ) + (3 ^ 1 : ℝ) / 2) :=
      div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
    have hg8_pos : 0 < Real.Gamma ((8 : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hghalf_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    refine mul_lt_mul_of_pos_left ?_ hpref_pos
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add]
    have hL : (Real.Gamma (8 + 1 / 2) / Real.sqrt Real.pi) *
          (Real.Gamma (3 + 1 / 2) / Real.sqrt Real.pi) *
          (Real.Gamma (1 / 2) / Real.sqrt Real.pi) =
        (15 / 8 : ℝ) * (Real.Gamma (8 + 1 / 2) * Real.Gamma (1 / 2) * Real.Gamma (1 / 2) /
          (Real.sqrt Real.pi) ^ 3) := by rw [hg3]; ring
    have hR : (Real.Gamma (9 + 1 / 2) / Real.sqrt Real.pi) *
          (Real.Gamma (1 + 1 / 2) / Real.sqrt Real.pi) *
          (Real.Gamma (1 + 1 / 2) / Real.sqrt Real.pi) =
        (17 / 8 : ℝ) * (Real.Gamma (8 + 1 / 2) * Real.Gamma (1 / 2) * Real.Gamma (1 / 2) /
          (Real.sqrt Real.pi) ^ 3) := by rw [hg9, hg1]; ring
    rw [hL, hR]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact ⟨hb1, hb2, hm1.1, hm2.1, hge.1, hge.2.1, by rw [hm1.2.2, hm2.2.2],
    by rw [hc1.2.2, hc2.2.2], hml_lt, hlog_lt, hex_g2, hev_lt⟩

/-! ### Section 6.3: State-space embedding and complexity penalty monotonicity -/

/-- Canonical embedding of color values $\mathbb{Z}/q_1\mathbb{Z} \hookrightarrow
\mathbb{Z}/q_2\mathbb{Z}$ for $0 < q_1 \le q_2$ (`3_MCM.tex:1127-1130`). -/
def embedColor {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂) (x : ZMod q₁) : ZMod q₂ :=
  ((Fin.castLE hle ⟨x.val, by have : NeZero q₁ := ⟨hq₁.ne'⟩; exact ZMod.val_lt x⟩).val :
    ZMod q₂)

theorem embedColor_def {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂) (x : ZMod q₁) :
    embedColor hq₁ hle x = (x.val : ZMod q₂) := by rfl

theorem embedColor_injective {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂) :
    Function.Injective (embedColor hq₁ hle) := by
  have : NeZero q₁ := ⟨hq₁.ne'⟩
  have : NeZero q₂ := ⟨by omega⟩
  intro x y hxy
  rw [embedColor_def, embedColor_def] at hxy
  have hval := congrArg ZMod.val hxy
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt x) hle),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt y) hle)] at hval
  exact ZMod.val_injective q₁ hval

/-- Coordinatewise embedding of $q_1$-state configurations into $q_2$-state configurations. -/
def embedColorState {q₁ q₂ n : ℕ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂) (α : ColorState q₁ n) :
    ColorState q₂ n :=
  fun j ↦ embedColor hq₁ hle (α j)

theorem embedColorState_def {q₁ q₂ n : ℕ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂)
    (α : ColorState q₁ n) :
    embedColorState hq₁ hle α = fun j ↦ embedColor hq₁ hle (α j) := by rfl

@[simp] theorem embedColorState_apply {q₁ q₂ n : ℕ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂)
    (α : ColorState q₁ n) (j : Fin n) :
    embedColorState hq₁ hle α j = embedColor hq₁ hle (α j) := by rfl

theorem embedColorState_injective {q₁ q₂ n : ℕ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂) :
    Function.Injective (embedColorState (n := n) hq₁ hle) := by
  intro α β h
  ext j
  exact embedColor_injective hq₁ hle (congrFun h j)

/-- Embedding of an $N$-sample $q_1$-state dataset into $(\mathbb{Z}/q_2\mathbb{Z})^n$ for
$0 < q_1 \le q_2$ (`3_MCM.tex:1127-1130`). -/
def embedDataset {q₁ q₂ n N : ℕ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂)
    (D : Fin N → ColorState q₁ n) : Fin N → ColorState q₂ n :=
  fun i ↦ embedColorState hq₁ hle (D i)

theorem embedDataset_def {q₁ q₂ n N : ℕ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂)
    (D : Fin N → ColorState q₁ n) :
    embedDataset hq₁ hle D = fun i ↦ embedColorState hq₁ hle (D i) := by rfl

@[simp] theorem embedDataset_apply {q₁ q₂ n N : ℕ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂)
    (D : Fin N → ColorState q₁ n) (i : Fin N) :
    embedDataset hq₁ hle D i = embedColorState hq₁ hle (D i) := by rfl

private lemma fixedBasisMCM_univ_preferredBasis {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    let parts := P.parts.image (completeBlock (q := q))
    let block : Finset (InteractionVec q n) → Finset (Fin n) := fun C ↦
      if h : ∃ A ∈ P.parts, completeBlock (q := q) A = C then Classical.choose h else ∅
    IsMCMPartition parts ∧
      parts.biUnion id = fixedBasisMCMToMCM q ⟨Finset.univ, P⟩ ∧
      modelRank (fixedBasisMCMToMCM q ⟨Finset.univ, P⟩) = n ∧
      Function.Injective (fun A : P.parts ↦ completeBlock (q := q) A.1) ∧
      ∀ A ∈ P.parts, block (completeBlock (q := q) A) = A ∧
        ((block (completeBlock (q := q) A)).card = modelRank (completeBlock (q := q) A) ∧
          gtModel (1 : GaugeTransform q n) (completeBlock (q := q) A) =
            completeBlock (block (completeBlock (q := q) A))) := by
  classical
  have hdisj : (Set.univ : Set P.parts).PairwiseDisjoint (fun A : P.parts ↦ A.1) :=
    fun A₁ _ A₂ _ hne ↦ P.supIndep.pairwiseDisjoint A₁.2 A₂.2 (fun h ↦ hne (Subtype.ext h))
  have hne : ∀ A : P.parts, A.1.Nonempty := fun A ↦ P.nonempty_of_mem_parts A.2
  have hcb := isMCMPartition_completeBlocks (q := q) hq (fun A : P.parts ↦ A.1) hdisj hne
  have himg : (Finset.univ.image fun A : P.parts ↦ completeBlock (q := q) A.1) =
      P.parts.image (completeBlock (q := q)) := by
    ext C; simp
  have hunion : (P.parts.image (completeBlock (q := q))).biUnion id =
      fixedBasisMCMToMCM q ⟨Finset.univ, P⟩ := by
    ext v; simp [fixedBasisMCMToMCM_def]
  have hsum_card : (∑ A : P.parts, A.1.card) = n := by
    rw [Finset.sum_coe_sort P.parts Finset.card, P.sum_card_parts, Finset.card_univ,
      Fintype.card_fin]
  have hrank : modelRank (fixedBasisMCMToMCM q ⟨Finset.univ, P⟩) = n := by
    rw [← hunion, ← himg, hcb.2.2.1, hsum_card]
  have hmcm : IsMCMPartition (P.parts.image (completeBlock (q := q))) := by
    rw [← himg]; exact hcb.2.1
  intro parts block
  refine ⟨hmcm, hunion, hrank, hcb.1, fun A hA ↦ ?_⟩
  have hex : ∃ B ∈ P.parts, completeBlock (q := q) B = completeBlock (q := q) A :=
    ⟨A, hA, rfl⟩
  have hch_mem : Classical.choose hex ∈ P.parts := (Classical.choose_spec hex).1
  have hch_eq : completeBlock (q := q) (Classical.choose hex) = completeBlock (q := q) A :=
    (Classical.choose_spec hex).2
  have hblk_eq : block (completeBlock (q := q) A) = A := by
    dsimp only [block]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg Subtype.val
      (hcb.1 (a₁ := ⟨Classical.choose hex, hch_mem⟩) (a₂ := ⟨A, hA⟩) hch_eq)
  refine ⟨hblk_eq, ?_, ?_⟩
  · rw [hblk_eq, modelRank_completeBlock hq]
  · rw [hblk_eq, gtModel_one]

/-- Closed-form log-evidence for a fixed-basis rank-$n$ MCM (`3_MCM.tex:1135-1142`,
Eq. `eq:log:evidence:MCM`):
$\log P(\boldsymbol{D} \mid \mathcal{M}) = \sum_{a \in \mathcal{A}} \left[
\log\frac{\Gamma(q^{r_a}/2)}{\Gamma(N + q^{r_a}/2)} +
\sum_{\boldsymbol{\alpha}_a \in \boldsymbol{D}_a}
\log\frac{\Gamma(k_{\boldsymbol{\alpha}_a}(\boldsymbol{D}_a) + 1/2)}{\sqrt{\pi}} \right]$. -/
theorem log_mcmEvidence_fixedPartition_eq {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (D : Fin N → ColorState q n) :
    Real.log (mcmEvidence hq (fixedBasisMCMToMCM q ⟨Finset.univ, P⟩) D) =
      ∑ A ∈ P.parts,
        (Real.log (Real.Gamma ((q : ℝ) ^ A.card / 2) /
            Real.Gamma ((N : ℝ) + (q : ℝ) ^ A.card / 2)) +
          ∑ ν ∈ Finset.image (reducedDataset 1 A D) Finset.univ,
            Real.log (Real.Gamma ((datasetStateCount (reducedDataset 1 A D) ν : ℝ) + 1 / 2) /
              Real.sqrt Real.pi)) := by
  classical
  have haux := fixedBasisMCM_univ_preferredBasis (q := q) hq P
  dsimp only at haux
  let parts := P.parts.image (completeBlock (q := q))
  let block : Finset (InteractionVec q n) → Finset (Fin n) := fun C ↦
    if h : ∃ A ∈ P.parts, completeBlock (q := q) A = C then Classical.choose h else ∅
  have hblock : ∀ C ∈ parts,
      (block C).card = modelRank C ∧ gtModel (1 : GaugeTransform q n) C = completeBlock (block C) :=
    fun C hC ↦ by
      rcases Finset.mem_image.mp hC with ⟨A, hA, rfl⟩
      exact (haux.2.2.2.2 A hA).2
  rw [mcmEvidence_eq_preferredBasis hq haux.1 haux.2.1 hblock D,
    preferredBasisMCMEvidence_def, haux.2.1, haux.2.2.1, Nat.sub_self, mul_zero, pow_zero,
    div_one, one_mul]
  have hinj_on : Set.InjOn (completeBlock (q := q)) P.parts := fun A₁ hA₁ A₂ hA₂ heq ↦
    congrArg Subtype.val (haux.2.2.2.1 (a₁ := ⟨A₁, hA₁⟩) (a₂ := ⟨A₂, hA₂⟩) heq)
  rw [Finset.prod_image hinj_on,
    Real.log_prod (fun A _ ↦ (iccEvidence_pos _).ne')]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hblkA : block (completeBlock (q := q) A) = A := (haux.2.2.2.2 A hA).1
  rw [hblkA, iccEvidence_eq_prod_observed]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqr_pos : (0 : ℝ) < (q : ℝ) ^ A.card / 2 := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) + (q : ℝ) ^ A.card / 2 := by positivity
  have hterm_pos : ∀ ν : ColorState q A.card,
      0 < Real.Gamma ((datasetStateCount (reducedDataset 1 A D) ν : ℝ) + 1 / 2) /
        Real.sqrt Real.pi := fun ν ↦
    div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.sqrt_pos.mpr Real.pi_pos)
  rw [Real.log_mul (div_pos (Real.Gamma_pos_of_pos hqr_pos) (Real.Gamma_pos_of_pos hN_pos)).ne'
      (Finset.prod_pos fun ν _ ↦ hterm_pos ν).ne',
    Real.log_prod (fun ν _ ↦ (hterm_pos ν).ne')]

/-- Strict anti-monotonicity of the complexity Gamma ratio
$x \mapsto \Gamma(x) / \Gamma(N + x)$ on $(0, \infty)$ for every $N \ge 1$
(`3_MCM.tex:1154`). -/
theorem gamma_div_gamma_add_strictAnti {N : ℕ} (hN : 0 < N) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    Real.Gamma b / Real.Gamma ((N : ℝ) + b) < Real.Gamma a / Real.Gamma ((N : ℝ) + a) := by
  have hb : 0 < b := lt_trans ha hab
  have hN1 : 1 ≤ N := hN
  induction N, hN1 using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, add_comm 1 a, add_comm 1 b,
      Real.Gamma_add_one ha.ne', Real.Gamma_add_one hb.ne']
    have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hgb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    rw [show Real.Gamma a / (a * Real.Gamma a) = a⁻¹ by field_simp [hga],
      show Real.Gamma b / (b * Real.Gamma b) = b⁻¹ by field_simp [hgb]]
    exact inv_strictAnti₀ ha hab
  | succ k hk ih =>
    have ha_pos : (0 : ℝ) < (k : ℝ) + a := by positivity
    have hb_pos : (0 : ℝ) < (k : ℝ) + b := by positivity
    have hadd_a : ((k + 1 : ℕ) : ℝ) + a = ((k : ℝ) + a) + 1 := by push_cast; ring
    have hadd_b : ((k + 1 : ℕ) : ℝ) + b = ((k : ℝ) + b) + 1 := by push_cast; ring
    rw [hadd_a, hadd_b, Real.Gamma_add_one ha_pos.ne', Real.Gamma_add_one hb_pos.ne']
    have hinv_lt : ((k : ℝ) + b)⁻¹ < ((k : ℝ) + a)⁻¹ := inv_strictAnti₀ ha_pos (by linarith)
    have hinv_pos : 0 < ((k : ℝ) + b)⁻¹ := inv_pos.mpr hb_pos
    have hgb_pos : 0 < Real.Gamma b / Real.Gamma ((k : ℝ) + b) :=
      div_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hb_pos)
    have hgb_nz : Real.Gamma ((k : ℝ) + b) ≠ 0 := (Real.Gamma_pos_of_pos hb_pos).ne'
    have hga_nz : Real.Gamma ((k : ℝ) + a) ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
    rw [show Real.Gamma b / (((k : ℝ) + b) * Real.Gamma ((k : ℝ) + b)) =
          (Real.Gamma b / Real.Gamma ((k : ℝ) + b)) * ((k : ℝ) + b)⁻¹ by
          field_simp [hb_pos.ne', hgb_nz],
        show Real.Gamma a / (((k : ℝ) + a) * Real.Gamma ((k : ℝ) + a)) =
          (Real.Gamma a / Real.Gamma ((k : ℝ) + a)) * ((k : ℝ) + a)⁻¹ by
          field_simp [ha_pos.ne', hga_nz]]
    exact mul_lt_mul'' (ih hk) hinv_lt hgb_pos.le hinv_pos.le

private lemma reducedDataset_one_embedDataset_eq {q₁ q₂ n N : ℕ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂)
    (A : Finset (Fin n)) (D : Fin N → ColorState q₁ n) :
    reducedDataset 1 A (embedDataset hq₁ hle D) =
      fun i ↦ embedColorState hq₁ hle (reducedDataset 1 A D i) := by
  ext i j
  rw [reducedDataset_def, reducedDataset_def]
  dsimp only
  rw [embedColorState_apply, coordRestrict_apply, coordRestrict_apply, gtColor_one, gtColor_one,
    embedDataset_apply, embedColorState_apply]

/-- Difference of log-evidences under embedding a $q_1$-state dataset into
$(\mathbb{Z}/q_2\mathbb{Z})^n$ equals the exact difference of complexity penalty sums
(`3_MCM.tex:1153-1155`). -/
theorem log_mcmEvidence_embed_sub_eq {q₁ q₂ n N : ℕ} [NeZero q₁] [NeZero q₂]
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hle : q₁ ≤ q₂)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (D : Fin N → ColorState q₁ n) :
    Real.log (mcmEvidence hq₂ (fixedBasisMCMToMCM q₂ ⟨Finset.univ, P⟩)
        (embedDataset (Nat.zero_lt_of_ne_zero (NeZero.ne q₁)) hle D)) -
      Real.log (mcmEvidence hq₁ (fixedBasisMCMToMCM q₁ ⟨Finset.univ, P⟩) D) =
      ∑ A ∈ P.parts,
        (Real.log (Real.Gamma ((q₂ : ℝ) ^ A.card / 2) /
            Real.Gamma ((N : ℝ) + (q₂ : ℝ) ^ A.card / 2)) -
          Real.log (Real.Gamma ((q₁ : ℝ) ^ A.card / 2) /
            Real.Gamma ((N : ℝ) + (q₁ : ℝ) ^ A.card / 2))) := by
  have hq₁_pos : 0 < q₁ := Nat.zero_lt_of_ne_zero (NeZero.ne q₁)
  rw [log_mcmEvidence_fixedPartition_eq hq₂ P (embedDataset hq₁_pos hle D),
    log_mcmEvidence_fixedPartition_eq hq₁ P D, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  let eA : ColorState q₁ A.card → ColorState q₂ A.card := embedColorState hq₁_pos hle
  have heA : Function.Injective eA := embedColorState_injective hq₁_pos hle
  have hred : reducedDataset 1 A (embedDataset hq₁_pos hle D) =
      fun i ↦ eA (reducedDataset 1 A D i) :=
    reducedDataset_one_embedDataset_eq hq₁_pos hle A D
  have himg : Finset.image (reducedDataset 1 A (embedDataset hq₁_pos hle D)) Finset.univ =
      (Finset.image (reducedDataset 1 A D) Finset.univ).image eA := by
    rw [hred, Finset.image_image]
    rfl
  have hsum_obs :
      (∑ ν ∈ Finset.image (reducedDataset 1 A (embedDataset hq₁_pos hle D)) Finset.univ,
        Real.log (Real.Gamma ((datasetStateCount
            (reducedDataset 1 A (embedDataset hq₁_pos hle D)) ν : ℝ) + 1 / 2) /
          Real.sqrt Real.pi)) =
      ∑ ν ∈ Finset.image (reducedDataset 1 A D) Finset.univ,
        Real.log (Real.Gamma ((datasetStateCount (reducedDataset 1 A D) ν : ℝ) + 1 / 2) /
          Real.sqrt Real.pi) := by
    rw [himg, Finset.sum_image (fun ν₁ _ ν₂ _ h ↦ heA h)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hcnt : datasetStateCount (reducedDataset 1 A (embedDataset hq₁_pos hle D)) (eA ν) =
        datasetStateCount (reducedDataset 1 A D) ν := by
      rw [hred, datasetStateCount_def, datasetStateCount_def]
      congr 1; ext i; simp [heA.eq_iff]
    rw [hcnt]
  rw [hsum_obs]
  ring

/-- Strict monotonicity of the fixed-partition MCM log-evidence under embedding into strictly
larger state spaces $2 \le q_1 < q_2$ when $N > 0$ and $n > 0$ (`3_MCM.tex:1153-1155`, Fig. 6
Bottom shaded $(x = y)$-bound). -/
theorem log_mcmEvidence_embed_strict_lt {q₁ q₂ n N : ℕ} [NeZero q₁] [NeZero q₂]
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hlt : q₁ < q₂) (hN : 0 < N) (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (D : Fin N → ColorState q₁ n) :
    Real.log (mcmEvidence hq₂ (fixedBasisMCMToMCM q₂ ⟨Finset.univ, P⟩)
        (embedDataset (Nat.zero_lt_of_ne_zero (NeZero.ne q₁)) hlt.le D)) <
      Real.log (mcmEvidence hq₁ (fixedBasisMCMToMCM q₁ ⟨Finset.univ, P⟩) D) := by
  have hsub := log_mcmEvidence_embed_sub_eq hq₁ hq₂ hlt.le P D
  suffices hneg :
      (∑ A ∈ P.parts,
        (Real.log (Real.Gamma ((q₂ : ℝ) ^ A.card / 2) /
            Real.Gamma ((N : ℝ) + (q₂ : ℝ) ^ A.card / 2)) -
          Real.log (Real.Gamma ((q₁ : ℝ) ^ A.card / 2) /
            Real.Gamma ((N : ℝ) + (q₁ : ℝ) ^ A.card / 2)))) < 0 by
    linarith
  have hPne : P.parts.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hs := P.sum_card_parts
    rw [hEmp, Finset.sum_empty, Finset.card_univ, Fintype.card_fin] at hs
    omega
  have hzero : (0 : ℝ) = ∑ _A ∈ P.parts, (0 : ℝ) := by simp
  rw [hzero]
  refine Finset.sum_lt_sum_of_nonempty hPne fun A hA ↦ ?_
  have hAcard : A.card ≠ 0 := (P.nonempty_of_mem_parts hA).card_pos.ne'
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by positivity
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by positivity
  have hpow_lt : (q₁ : ℝ) ^ A.card < (q₂ : ℝ) ^ A.card :=
    pow_lt_pow_left₀ (by exact_mod_cast hlt) hq1_pos.le hAcard
  have ha : (0 : ℝ) < (q₁ : ℝ) ^ A.card / 2 := by positivity
  have hab : (q₁ : ℝ) ^ A.card / 2 < (q₂ : ℝ) ^ A.card / 2 := by linarith
  have hgamma_lt := gamma_div_gamma_add_strictAnti hN ha hab
  have hr2_pos : 0 < Real.Gamma ((q₂ : ℝ) ^ A.card / 2) /
      Real.Gamma ((N : ℝ) + (q₂ : ℝ) ^ A.card / 2) :=
    div_pos (Real.Gamma_pos_of_pos (lt_trans ha hab)) (Real.Gamma_pos_of_pos (by positivity))
  have hlog_lt : Real.log (Real.Gamma ((q₂ : ℝ) ^ A.card / 2) /
        Real.Gamma ((N : ℝ) + (q₂ : ℝ) ^ A.card / 2)) <
      Real.log (Real.Gamma ((q₁ : ℝ) ^ A.card / 2) /
        Real.Gamma ((N : ℝ) + (q₁ : ℝ) ^ A.card / 2)) :=
    Real.log_lt_log hr2_pos hgamma_lt
  linarith

/-- Any two fixed-basis partitions $P_1, P_2$ having the same multiset of ICC block sizes incur
the exact same embedding log-evidence shift when changing $q_1 \le q_2$ (`3_MCM.tex:1162-1166`,
parallel diagonals in Fig. 6 Bottom). -/
theorem log_mcmEvidence_embed_diff_eq_of_rank_multiset {q₁ q₂ n N : ℕ} [NeZero q₁] [NeZero q₂]
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hle : q₁ ≤ q₂)
    {P₁ P₂ : Finpartition (Finset.univ : Finset (Fin n))}
    (hmult : P₁.parts.val.map Finset.card = P₂.parts.val.map Finset.card)
    (D : Fin N → ColorState q₁ n) :
    Real.log (mcmEvidence hq₂ (fixedBasisMCMToMCM q₂ ⟨Finset.univ, P₁⟩)
        (embedDataset (Nat.zero_lt_of_ne_zero (NeZero.ne q₁)) hle D)) -
      Real.log (mcmEvidence hq₁ (fixedBasisMCMToMCM q₁ ⟨Finset.univ, P₁⟩) D) =
    Real.log (mcmEvidence hq₂ (fixedBasisMCMToMCM q₂ ⟨Finset.univ, P₂⟩)
        (embedDataset (Nat.zero_lt_of_ne_zero (NeZero.ne q₁)) hle D)) -
      Real.log (mcmEvidence hq₁ (fixedBasisMCMToMCM q₁ ⟨Finset.univ, P₂⟩) D) := by
  rw [log_mcmEvidence_embed_sub_eq hq₁ hq₂ hle P₁ D,
    log_mcmEvidence_embed_sub_eq hq₁ hq₂ hle P₂ D]
  let f : ℕ → ℝ := fun r ↦
    Real.log (Real.Gamma ((q₂ : ℝ) ^ r / 2) / Real.Gamma ((N : ℝ) + (q₂ : ℝ) ^ r / 2)) -
      Real.log (Real.Gamma ((q₁ : ℝ) ^ r / 2) / Real.Gamma ((N : ℝ) + (q₁ : ℝ) ^ r / 2))
  have hmap : ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
      (∑ A ∈ P.parts, f A.card) = ((P.parts.val.map Finset.card).map f).sum := fun P ↦ by
    rw [Finset.sum_eq_multiset_sum, Multiset.map_map]; rfl
  change (∑ A ∈ P₁.parts, f A.card) = ∑ A ∈ P₂.parts, f A.card
  rw [hmap P₁, hmap P₂, hmult]

/-! ### Sections 6.3.1 & 6.4: Color-permutation invariance and pairwise agreement operator -/

/-- Coordinate-wise permutations of the discrete state labels $\alpha_j \mapsto \sigma_j(\alpha_j)$
leave the exact Bayesian evidence of every fixed-basis MCM strictly invariant
(`3_MCM.tex:1095, 1311`). -/
theorem fixedBasis_mcmEvidence_perm_invariance {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    (P : FixedBasisMCM n) (σ : Fin n → Equiv.Perm (ZMod q))
    (D : Fin N → ColorState q n) :
    let D' : Fin N → ColorState q n := fun i j ↦ σ j (D i j)
    mcmEvidence hq (fixedBasisMCMToMCM q P) D' =
      mcmEvidence hq (fixedBasisMCMToMCM q P) D := by
  classical
  intro D'
  have hdisj : (Set.univ : Set P.2.parts).PairwiseDisjoint (fun A : P.2.parts ↦ A.1) :=
    fun A₁ _ A₂ _ hne ↦ P.2.supIndep.pairwiseDisjoint A₁.2 A₂.2 (fun h ↦ hne (Subtype.ext h))
  have hne : ∀ A : P.2.parts, A.1.Nonempty := fun A ↦ P.2.nonempty_of_mem_parts A.2
  have hcb := isMCMPartition_completeBlocks (q := q) hq (fun A : P.2.parts ↦ A.1) hdisj hne
  let parts := P.2.parts.image (completeBlock (q := q))
  have himg : (Finset.univ.image fun A : P.2.parts ↦ completeBlock (q := q) A.1) = parts := by
    ext C; simp [parts]
  have hmcm : IsMCMPartition parts := by rw [← himg]; exact hcb.2.1
  have hunion : parts.biUnion id = fixedBasisMCMToMCM q P := by
    ext v; simp [parts, fixedBasisMCMToMCM_def]
  let block : Finset (InteractionVec q n) → Finset (Fin n) := fun C ↦
    if h : ∃ A ∈ P.2.parts, completeBlock (q := q) A = C then Classical.choose h else ∅
  have hblock : ∀ C ∈ parts,
      (block C).card = modelRank C ∧ gtModel (1 : GaugeTransform q n) C = completeBlock (block C) :=
    fun C hC ↦ by
      rcases Finset.mem_image.mp hC with ⟨A, hA, rfl⟩
      have hex : ∃ B ∈ P.2.parts, completeBlock (q := q) B = completeBlock (q := q) A :=
        ⟨A, hA, rfl⟩
      have hch_mem : Classical.choose hex ∈ P.2.parts := (Classical.choose_spec hex).1
      have hch_eq : completeBlock (q := q) (Classical.choose hex) = completeBlock (q := q) A :=
        (Classical.choose_spec hex).2
      have hblk_eq : block (completeBlock (q := q) A) = A := by
        dsimp only [block]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact congrArg Subtype.val
          (hcb.1 (a₁ := ⟨Classical.choose hex, hch_mem⟩) (a₂ := ⟨A, hA⟩) hch_eq)
      rw [hblk_eq, modelRank_completeBlock hq, gtModel_one]
      exact ⟨rfl, rfl⟩
  rw [mcmEvidence_eq_preferredBasis hq hmcm hunion hblock D',
    mcmEvidence_eq_preferredBasis hq hmcm hunion hblock D,
    preferredBasisMCMEvidence_def, preferredBasisMCMEvidence_def]
  congr 1
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  let A := block C
  let eA : ColorState q A.card ≃ ColorState q A.card :=
    Equiv.piCongrRight fun j ↦ σ (A.orderEmbOfFin rfl j)
  have hred : reducedDataset 1 A D' = fun i ↦ eA (reducedDataset 1 A D i) := by
    ext i j
    rw [reducedDataset_def, reducedDataset_def]
    change coordRestrict A (gtColor 1 (D' i)) j =
      σ (A.orderEmbOfFin rfl j) (coordRestrict A (gtColor 1 (D i)) j)
    rw [coordRestrict_apply, coordRestrict_apply, gtColor_one, gtColor_one]
  rw [hred]
  exact iccEvidence_comp_equiv rfl eA (reducedDataset 1 A D)

/-- Pairwise symmetric voting/agreement characterization (`3_MCM.tex:1180-1196`): for any
$q \ge 2$, the planar Potts pairwise interaction vector $\boldsymbol{\mu}_{ij} = \boldsymbol{e}_i +
(q - 1)\boldsymbol{e}_j = \boldsymbol{e}_i - \boldsymbol{e}_j$ vanishes on a configuration
$\boldsymbol{\alpha}$ if and only if $\alpha_i = \alpha_j$. -/
theorem pairwiseSymmetricOp_colorDot_eq_zero_iff {q n : ℕ} [NeZero q]
    (i j : Fin n) (α : ColorState q n) :
    (α i = α j ↔ colorDot α (pairwiseInteractionVec i j) = 0) ∧
      ((-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q)) := by
  refine ⟨?_, ?_⟩
  · rw [colorDot_pairwiseInteractionVec, sub_eq_zero]
  · have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have h1 : ((q - 1 : ℕ) : ZMod q) + 1 = 0 := by
      have := congrArg (Nat.cast : ℕ → ZMod q) (Nat.sub_add_cancel hq)
      push_cast at this
      simpa using this
    exact (eq_neg_of_add_eq_zero_left h1).symm

end Papers.arxiv_2606_03429
