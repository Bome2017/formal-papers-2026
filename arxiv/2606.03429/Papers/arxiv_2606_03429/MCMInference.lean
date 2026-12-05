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

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2606_03429.MCMFactorization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Likelihood Factorization, Maximum Likelihood, and Fisher Information of MCMs

This module formalizes the likelihood factorization, maximum-likelihood estimation via
Kullback–Leibler divergence, and Fisher Information Matrix (FIM) determinant theory from
Section 5.3 (`sec:MCM:inference`, Eqs. `eq:likelihoodMCM`–`eq:Entropy:ICC`) and Appendices D.6 and
D.8 (`app:eq:MCM:detFIM`–`app:eq:detFIM`, `app:eq:likelihood`) of Aaron De Clercq, Merijn Moody,
and Clélia de Mulatier, *"Modeling Discrete Data with High-Order Vector Potts Models"*
(`arXiv:2606.03429v1`). Riemannian volume, geometric complexity, Jeffreys' prior, model evidence,
and asymptotic MDL expansions are formalized in `MCMEvidence.lean`.

## Main declarations

* `datasetLikelihood`, `reducedDataset`, `sum_datasetStateCount`,
  `preferredBasis_mcm_likelihood_eq`, `iccLikelihood`, `iccLikelihood_eq_prod_counts`: MCM
  likelihood factorization over ICCs (Eq. `eq:likelihoodMCM`) and ICC simplex likelihood
  $\prod_{\boldsymbol{\nu}} \eta_{\boldsymbol{\nu}}^{k_{\boldsymbol{\nu}}}$
  (Eqs. `MCM:likelihood:ICC`, `app:eq:likelihood`).
* `datasetEntropy`, `shannonEntropy_eq_pmfShannonEntropyReal`,
  `iccLogLikelihood_eq_neg_entropy_sub_kl`, `iccLikelihood_le_mle`,
  `iccLikelihood_mle_attained`, `preferredBasis_mcm_maxLikelihood_eq`: empirical probability
  maximum-likelihood estimates (`eq:max-likelihood:parameters`), KL-divergence optimality via
  `InformationTheory.discreteKLDiv`, and closed-form MCM maximum likelihood and log-likelihood
  (`ppty:max-log-L`, Eqs. `eq:max-likelihoodMCM`–`eq:Entropy:ICC`).
* `iccFIM`, `neg_expect_deriv_deriv_log_iccProb_eq_iccFIM`, `det_iccFIM`,
  `spinModelFIM_completeBlock_union_offDiag_zero`, `det_blockDiagMatrix`: Fisher Information Matrix
  of an ICC in simplex coordinates (`app:def:FIM`, `app:result:FIM`), exact determinant
  $\det \boldsymbol{I}(\boldsymbol{\eta}) = \prod_{\boldsymbol{\mu}} \eta_{\boldsymbol{\mu}}^{-1}$
  via the matrix determinant lemma (`app:eq:detFIM`), and block-diagonal MCM FIM structure
  (`app:eq:MCM:detFIM`).

## Source correspondence

* Section 5.3 (`eq:likelihoodMCM`, `MCM:likelihood:ICC`, `eq:max-likelihood:parameters`,
  `ppty:max-log-L`, `eq:max-likelihoodMCM`–`eq:Entropy:ICC`) & Appendix D.8 (`app:eq:likelihood`):
  `datasetLikelihood`, `reducedDataset`, `preferredBasis_mcm_likelihood_eq`, `iccLikelihood`,
  `iccLikelihood_eq_prod_counts`, `datasetEntropy`, `iccLogLikelihood_eq_neg_entropy_sub_kl`,
  `iccLikelihood_le_mle`, `iccLikelihood_mle_attained`, `preferredBasis_mcm_maxLikelihood_eq`.
* Appendix D.6 (`app:eq:MCM:detFIM`, `app:def:FIM`, `app:result:FIM`, `app:eq:detFIM`):
  `iccFIM`, `neg_expect_deriv_deriv_log_iccProb_eq_iccFIM`, `det_iccFIM`,
  `spinModelFIM_completeBlock_union_offDiag_zero`, `det_blockDiagMatrix`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open TauCeti.Probability InformationTheory

namespace Papers.arxiv_2606_03429

/-! ### Section 5.3 & Appendix D.8: Likelihood factorization and MLE -/

/-- Likelihood $P(\boldsymbol{D} \mid \boldsymbol{g}, \mathcal{M}) = \prod_{i=1}^N
p(\boldsymbol{\alpha}^{(i)} \mid \boldsymbol{g}, \mathcal{M})$ of an $N$-sample dataset under a
conjugate-symmetric $q$-state spin model. -/
noncomputable def datasetLikelihood {q n N : ℕ} [NeZero q]
    (M : Finset (InteractionVec q n)) (g : InteractionVec q n → ℂ)
    (D : Fin N → ColorState q n) : ℝ :=
  ∏ i : Fin N, realSpinModelProb M g (D i)

theorem datasetLikelihood_def {q n N : ℕ} [NeZero q]
    (M : Finset (InteractionVec q n)) (g : InteractionVec q n → ℂ)
    (D : Fin N → ColorState q n) :
    datasetLikelihood M g D = ∏ i : Fin N, realSpinModelProb M g (D i) := by
  rfl

/-- Reduced dataset $\boldsymbol{D}'_A = \boldsymbol{B}_A(\boldsymbol{D})$ obtained by gauge
transforming $\boldsymbol{D}$ by $T$ and restricting each datapoint to coordinates $A$. -/
def reducedDataset {q n N : ℕ} (T : GaugeTransform q n) (A : Finset (Fin n))
    (D : Fin N → ColorState q n) : Fin N → ColorState q A.card :=
  fun i ↦ coordRestrict A (gtColor T (D i))

theorem reducedDataset_def {q n N : ℕ} (T : GaugeTransform q n) (A : Finset (Fin n))
    (D : Fin N → ColorState q n) :
    reducedDataset T A D = fun i ↦ coordRestrict A (gtColor T (D i)) := by
  rfl

@[simp] theorem sum_datasetStateCount {q n N : ℕ} [NeZero q] (D : Fin N → ColorState q n) :
    (∑ α : ColorState q n, datasetStateCount D α) = N := by
  classical
  simp_rw [datasetStateCount_def]
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      D i ∈ (Finset.univ : Finset (ColorState q n)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_univ, Fintype.card_fin]

theorem sum_empiricalProb {q n N : ℕ} [NeZero q] (hN : 0 < N) (D : Fin N → ColorState q n) :
    (∑ α : ColorState q n, empiricalProb D α) = 1 := by
  simp_rw [empiricalProb_def, ← Finset.sum_div]
  have hsum : (∑ α : ColorState q n, (datasetStateCount D α : ℝ)) = (N : ℝ) := by
    exact_mod_cast sum_datasetStateCount D
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hN.ne')]

theorem empiricalProb_nonneg {q n N : ℕ} (D : Fin N → ColorState q n) (α : ColorState q n) :
    0 ≤ empiricalProb D α := by
  rw [empiricalProb_def]; positivity

private lemma empiricalProb_pos_of_ne_zero {q n N : ℕ} (hN : 0 < N)
    (D : Fin N → ColorState q n) {α : ColorState q n} (hk : datasetStateCount D α ≠ 0) :
    0 < empiricalProb D α := by
  rw [empiricalProb_def]
  exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) (Nat.cast_pos.mpr hN)

/-- Grouping a product over datapoints $i \in \mathrm{Fin}\,N$ by distinct states $\boldsymbol{\nu}$
with exponent `datasetStateCount D ν`. -/
theorem prod_dataset_eq_prod_stateCount {q r N : ℕ} [NeZero q] (D : Fin N → ColorState q r)
    (f : ColorState q r → ℝ) :
    (∏ i : Fin N, f (D i)) = ∏ ν : ColorState q r, (f ν) ^ datasetStateCount D ν := by
  classical
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      D i ∈ (Finset.univ : Finset (ColorState q r)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  rw [Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
    Finset.prod_const, datasetStateCount_def]

/-- Likelihood factorization of an MCM in a preferred basis (Section 5.3, Eq. `eq:likelihoodMCM`):
$P(\boldsymbol{D} \mid \boldsymbol{g}, \mathcal{M}) = q^{-N(n - r)}
\prod_{C \in \mathrm{parts}} P_C(\boldsymbol{D}'_C \mid \boldsymbol{g}'_C, \mathcal{M}'_C)$. -/
theorem preferredBasis_mcm_likelihood_eq {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts)
    {T : GaugeTransform q n} {block : Finset (InteractionVec q n) → Finset (Fin n)}
    (hdisj : (parts : Set (Finset (InteractionVec q n))).PairwiseDisjoint block)
    (hblock : ∀ C ∈ parts, (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C))
    (g : InteractionVec q n → ℂ) (D : Fin N → ColorState q n) :
    datasetLikelihood (parts.biUnion id) g D =
      (1 / (q : ℝ) ^ (N * (n - modelRank (parts.biUnion id)))) *
        ∏ C : parts, datasetLikelihood (Finset.univ.erase 0)
          (subModelParam (block C.1) (gtParam T g))
          (reducedDataset T (block C.1) D) := by
  rw [datasetLikelihood_def]
  simp_rw [preferredBasis_mcm_prob_factorization hq hparts hdisj hblock g]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow,
    ← pow_mul, mul_comm (n - modelRank (parts.biUnion id)) N, Finset.prod_comm]
  rfl

/-- Likelihood $P(\boldsymbol{D} \mid \boldsymbol{\eta}, \mathcal{M}_{\mathrm{icc}}) =
\prod_{i=1}^N p(\boldsymbol{\alpha}^{(i)} \mid \boldsymbol{\eta}, \mathcal{M}_{\mathrm{icc}})$ of a
rank-$r$ ICC in simplex parametrization (Appendix D.7, Eq. `app:eq:likelihood`). -/
noncomputable def iccLikelihood {q r N : ℕ} [NeZero q]
    (D : Fin N → ColorState q r) (η : {ν : ColorState q r // ν ≠ 0} → ℝ) : ℝ :=
  ∏ i : Fin N, iccProb η (D i)

theorem iccLikelihood_def {q r N : ℕ} [NeZero q]
    (D : Fin N → ColorState q r) (η : {ν : ColorState q r // ν ≠ 0} → ℝ) :
    iccLikelihood D η = ∏ i : Fin N, iccProb η (D i) := by
  rfl

/-- State-count product form of the ICC likelihood (Section 5.3 Eq. `MCM:likelihood:ICC`,
Appendix D.7 Eq. `app:eq:likelihood`): $P(\boldsymbol{D} \mid \boldsymbol{\eta},
\mathcal{M}_{\mathrm{icc}}) = \prod_{\boldsymbol{\nu} \in (\mathbb{Z}/q\mathbb{Z})^r}
\eta_{\boldsymbol{\nu}}^{k_{\boldsymbol{\nu}}(\boldsymbol{D})}$. -/
theorem iccLikelihood_eq_prod_counts {q r N : ℕ} [NeZero q]
    (D : Fin N → ColorState q r) (η : {ν : ColorState q r // ν ≠ 0} → ℝ) :
    iccLikelihood D η = ∏ ν : ColorState q r, (iccProb η ν) ^ datasetStateCount D ν :=
  prod_dataset_eq_prod_stateCount D (iccProb η)

/-- Empirical Shannon entropy
$S(\boldsymbol{D}) = -\sum_{\boldsymbol{\nu}} \frac{k_{\boldsymbol{\nu}}}{N}
\log\frac{k_{\boldsymbol{\nu}}}{N}$ of a discrete dataset (Section 5.3, Eq. `eq:Entropy:ICC`). -/
noncomputable def datasetEntropy {q r N : ℕ} [NeZero q] (D : Fin N → ColorState q r) : ℝ :=
  -∑ ν : ColorState q r, empiricalProb D ν * Real.log (empiricalProb D ν)

theorem datasetEntropy_def {q r N : ℕ} [NeZero q] (D : Fin N → ColorState q r) :
    datasetEntropy D = -∑ ν : ColorState q r, empiricalProb D ν * Real.log (empiricalProb D ν) := by
  rfl

/-- Compatibility between `shannonEntropy` and `InformationTheory.pmfShannonEntropyReal` on any
probability mass function on a finite type. -/
theorem shannonEntropy_eq_pmfShannonEntropyReal {ι : Type*} [Fintype ι] (p : PMF ι) :
    shannonEntropy (fun x ↦ (p x).toReal) = pmfShannonEntropyReal p := by
  rw [shannonEntropy_def, pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Real.negMulLog]

/-- Decomposition of the ICC log-likelihood into empirical entropy and Kullback–Leibler divergence
(`InformationTheory.discreteKLDiv`):
$\log P(\boldsymbol{D} \mid \boldsymbol{\eta}, \mathcal{M}_{\mathrm{icc}}) =
-N\bigl(S(\boldsymbol{D}) + D_{\mathrm{KL}}(\hat{p}_{\boldsymbol{D}} \parallel
p_{\boldsymbol{\eta}})\bigr)$ (Section 5.3, paragraph following Property `ppty:max-log-L`). -/
theorem iccLogLikelihood_eq_neg_entropy_sub_kl {q r N : ℕ} [NeZero q] (hN : 0 < N)
    (D : Fin N → ColorState q r) {η : {ν : ColorState q r // ν ≠ 0} → ℝ}
    (hη : η ∈ dirichletChartRegion (0 : ColorState q r)) :
    Real.log (iccLikelihood D η) =
      -(N : ℝ) * (datasetEntropy D + discreteKLDiv (empiricalProb D) (iccProb η)) := by
  have hpos : ∀ ν : ColorState q r, 0 < iccProb η ν := iccProb_pos hη
  rw [iccLikelihood_eq_prod_counts,
    Real.log_prod (fun ν _ ↦ pow_ne_zero _ (hpos ν).ne')]
  simp_rw [Real.log_pow]
  rw [datasetEntropy_def, discreteKLDiv_def]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ ν : ColorState q r,
      (datasetStateCount D ν : ℝ) * Real.log (iccProb η ν) =
        -(N : ℝ) * (-(empiricalProb D ν * Real.log (empiricalProb D ν)) +
          if empiricalProb D ν = 0 then 0
          else empiricalProb D ν * Real.log (empiricalProb D ν / iccProb η ν)) := by
    intro ν
    by_cases hk : datasetStateCount D ν = 0
    · have hp0 : empiricalProb D ν = 0 := by simp [empiricalProb_def, hk]
      simp [hk, hp0]
    · have hp_pos : 0 < empiricalProb D ν := empiricalProb_pos_of_ne_zero hN D hk
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_pos.ne',
        Real.log_div hp_pos.ne' (hpos ν).ne']
      have hcnt : (datasetStateCount D ν : ℝ) = (N : ℝ) * empiricalProb D ν := by
        rw [empiricalProb_def]; field_simp [hNne]
      rw [hcnt]
      ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- Maximum-likelihood optimality of the empirical probabilities
$\hat{\eta}_{\boldsymbol{\nu}} = k_{\boldsymbol{\nu}}(\boldsymbol{D}) / N$
(`eq:max-likelihood:parameters`, `ppty:max-log-L`): for every $\boldsymbol{\eta}$ in the open
simplex, the ICC likelihood is bounded above by
$\prod_{\boldsymbol{\nu}} (k_{\boldsymbol{\nu}} / N)^{k_{\boldsymbol{\nu}}}$, with equality
attained whenever $k_{\boldsymbol{\nu}} > 0$ for all $\boldsymbol{\nu}$ at
$\hat{\eta}_{\boldsymbol{\nu}} = k_{\boldsymbol{\nu}} / N$. -/
theorem iccLikelihood_le_mle {q r N : ℕ} [NeZero q] (hN : 0 < N)
    (D : Fin N → ColorState q r) {η : {ν : ColorState q r // ν ≠ 0} → ℝ}
    (hη : η ∈ dirichletChartRegion (0 : ColorState q r)) :
    iccLikelihood D η ≤
      ∏ ν : ColorState q r, (empiricalProb D ν) ^ datasetStateCount D ν := by
  have hpos_lik : 0 < iccLikelihood D η := by
    rw [iccLikelihood_def]
    exact Finset.prod_pos fun i _ ↦ iccProb_pos hη (D i)
  have hpos_mle : 0 < ∏ ν : ColorState q r, (empiricalProb D ν) ^ datasetStateCount D ν := by
    refine Finset.prod_pos fun ν _ ↦ ?_
    by_cases hk : datasetStateCount D ν = 0
    · simp [hk]
    · exact pow_pos (empiricalProb_pos_of_ne_zero hN D hk) _
  have hlog_mle : Real.log (∏ ν : ColorState q r, (empiricalProb D ν) ^ datasetStateCount D ν) =
      -(N : ℝ) * datasetEntropy D := by
    rw [Real.log_prod (fun ν _ ↦ by
      by_cases hk : datasetStateCount D ν = 0
      · simp [hk]
      · exact pow_ne_zero _ (empiricalProb_pos_of_ne_zero hN D hk).ne')]
    simp_rw [Real.log_pow]
    rw [datasetEntropy_def]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hterm : ∀ ν : ColorState q r,
        (datasetStateCount D ν : ℝ) * Real.log (empiricalProb D ν) =
          (N : ℝ) * (empiricalProb D ν * Real.log (empiricalProb D ν)) := fun ν ↦ by
      have hcnt : (datasetStateCount D ν : ℝ) = (N : ℝ) * empiricalProb D ν := by
        rw [empiricalProb_def]; field_simp [hNne]
      rw [hcnt, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  have hkl_nn : 0 ≤ discreteKLDiv (empiricalProb D) (iccProb η) :=
    discreteKLDiv_nonneg (empiricalProb_nonneg D) (fun ν ↦ (iccProb_pos hη ν).le)
      (sum_empiricalProb hN D) (sum_iccProb η)
      (fun ν h0 ↦ absurd h0 (iccProb_pos hη ν).ne')
  have hlog_le : Real.log (iccLikelihood D η) ≤
      Real.log (∏ ν : ColorState q r, (empiricalProb D ν) ^ datasetStateCount D ν) := by
    rw [iccLogLikelihood_eq_neg_entropy_sub_kl hN D hη, hlog_mle]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    nlinarith
  rwa [Real.log_le_log_iff hpos_lik hpos_mle] at hlog_le

/-- Attainment of the ICC maximum likelihood at
$\hat{\eta}_{\boldsymbol{\nu}} = k_{\boldsymbol{\nu}} / N$ when every state is observed
(`eq:max-likelihood:parameters`). -/
theorem iccLikelihood_mle_attained {q r N : ℕ} [NeZero q] (hN : 0 < N)
    (D : Fin N → ColorState q r) (hobs : ∀ ν : ColorState q r, 0 < datasetStateCount D ν) :
    let η_hat : {ν : ColorState q r // ν ≠ 0} → ℝ := fun ν ↦ empiricalProb D ν.1
    η_hat ∈ dirichletChartRegion (0 : ColorState q r) ∧
      iccProb η_hat = empiricalProb D ∧
      iccLikelihood D η_hat =
        ∏ ν : ColorState q r, (empiricalProb D ν) ^ datasetStateCount D ν := by
  intro η_hat
  have hp_pos : ∀ ν : ColorState q r, 0 < empiricalProb D ν := fun ν ↦
    empiricalProb_pos_of_ne_zero hN D (hobs ν).ne'
  have hmem : η_hat ∈ dirichletChartRegion (0 : ColorState q r) := by
    rw [mem_dirichletChartRegion_iff]
    refine ⟨fun ν ↦ hp_pos ν.1, ?_⟩
    have hsum := sum_empiricalProb hN D
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : ColorState q r)] at hsum
    have h0 := hp_pos 0
    dsimp [η_hat]
    linarith
  have hprob : iccProb η_hat = empiricalProb D := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      rw [iccProb_apply_zero]
      have hsum := sum_empiricalProb hN D
      rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : ColorState q r)] at hsum
      dsimp [η_hat]
      linarith
    · rw [iccProb_apply_of_ne _ hν]
  refine ⟨hmem, hprob, ?_⟩
  rw [iccLikelihood_eq_prod_counts, hprob]

/-- Closed-form maximum likelihood and maximum log-likelihood of an MCM in a preferred basis
(`ppty:max-log-L`, Eqs. `eq:max-likelihoodMCM` and `eq:max-log-likelihoodMCM`):
every MCM likelihood is bounded above by
$q^{-N(n - r)} \prod_{C \in \mathrm{parts}} \prod_{\boldsymbol{\nu}}
(k_{\boldsymbol{\nu}}(\boldsymbol{D}'_C) / N)^{k_{\boldsymbol{\nu}}(\boldsymbol{D}'_C)}$, whose
logarithm equals $-N(n - r)\log q - N \sum_{C \in \mathrm{parts}} S(\boldsymbol{D}'_C)$. -/
theorem preferredBasis_mcm_maxLikelihood_eq {q n N : ℕ} [NeZero q] (hq : 2 ≤ q) (hN : 0 < N)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts)
    {T : GaugeTransform q n} {block : Finset (InteractionVec q n) → Finset (Fin n)}
    (hdisj : (parts : Set (Finset (InteractionVec q n))).PairwiseDisjoint block)
    (hblock : ∀ C ∈ parts, (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C))
    {g : InteractionVec q n → ℂ} (hg : IsConjugateParam g) (D : Fin N → ColorState q n) :
    let mleVal := (1 / (q : ℝ) ^ (N * (n - modelRank (parts.biUnion id)))) *
      ∏ C : parts, ∏ ν : ColorState q (block C.1).card,
        (empiricalProb (reducedDataset T (block C.1) D) ν) ^
          datasetStateCount (reducedDataset T (block C.1) D) ν
    datasetLikelihood (parts.biUnion id) g D ≤ mleVal ∧
      Real.log mleVal =
        -(N : ℝ) * ((n - modelRank (parts.biUnion id) : ℕ) : ℝ) * Real.log (q : ℝ) -
          (N : ℝ) * ∑ C : parts, datasetEntropy (reducedDataset T (block C.1) D) := by
  intro mleVal
  refine ⟨?_, ?_⟩
  · rw [preferredBasis_mcm_likelihood_eq hq hparts hdisj hblock g D]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.prod_le_prod₀
      (fun C _ ↦ by
        rw [datasetLikelihood_def]
        exact Finset.prod_nonneg fun i _ ↦ (realSpinModelProb_pos _ _ _).le)
      (fun C _ ↦ by
        let gC : {x // x ∈ iccParamSet q (block C.1).card} :=
          ⟨subModelParam (block C.1) (gtParam T g),
            (mem_iccParamSet_iff _).mpr ⟨subModelParam_zero _ _, (hg.gtParam T).subModelParam _⟩⟩
        let ηC := iccParamEquivChart q (block C.1).card gC
        have hlik_eq : datasetLikelihood (Finset.univ.erase 0) gC.1
            (reducedDataset T (block C.1) D) =
            iccLikelihood (reducedDataset T (block C.1) D) ηC.1 := by
          rw [datasetLikelihood_def, iccLikelihood_def]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact realSpinModelProb_eq_iccProb_of_equiv gC _
        rw [hlik_eq]
        exact iccLikelihood_le_mle hN (reducedDataset T (block C.1) D) ηC.2)
  · dsimp [mleVal]
    have hq_pos : (0 : ℝ) < q := by positivity
    have hprod_pos : ∀ C : parts, 0 < ∏ ν : ColorState q (block C.1).card,
        (empiricalProb (reducedDataset T (block C.1) D) ν) ^
          datasetStateCount (reducedDataset T (block C.1) D) ν := fun C ↦ by
      refine Finset.prod_pos fun ν _ ↦ ?_
      by_cases hk : datasetStateCount (reducedDataset T (block C.1) D) ν = 0
      · simp [hk]
      · exact pow_pos (empiricalProb_pos_of_ne_zero hN (reducedDataset T (block C.1) D) hk) _
    rw [Real.log_mul (by positivity) (Finset.prod_pos fun C _ ↦ hprod_pos C).ne',
      one_div, Real.log_inv, Real.log_pow,
      Real.log_prod (fun C _ ↦ (hprod_pos C).ne')]
    have hC_log : ∀ C : parts,
        Real.log (∏ ν : ColorState q (block C.1).card,
          (empiricalProb (reducedDataset T (block C.1) D) ν) ^
            datasetStateCount (reducedDataset T (block C.1) D) ν) =
          -(N : ℝ) * datasetEntropy (reducedDataset T (block C.1) D) := fun C ↦ by
      rw [Real.log_prod (fun ν _ ↦ by
        by_cases hk : datasetStateCount (reducedDataset T (block C.1) D) ν = 0
        · simp [hk]
        · exact pow_ne_zero _
            (empiricalProb_pos_of_ne_zero hN (reducedDataset T (block C.1) D) hk).ne')]
      simp_rw [Real.log_pow]
      rw [datasetEntropy_def]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hterm : ∀ ν : ColorState q (block C.1).card,
          (datasetStateCount (reducedDataset T (block C.1) D) ν : ℝ) *
              Real.log (empiricalProb (reducedDataset T (block C.1) D) ν) =
            (N : ℝ) * (empiricalProb (reducedDataset T (block C.1) D) ν *
              Real.log (empiricalProb (reducedDataset T (block C.1) D) ν)) := fun ν ↦ by
        have hcnt : (datasetStateCount (reducedDataset T (block C.1) D) ν : ℝ) =
            (N : ℝ) * empiricalProb (reducedDataset T (block C.1) D) ν := by
          rw [empiricalProb_def]; field_simp [hNne]
        rw [hcnt, mul_assoc]
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    simp_rw [hC_log, ← Finset.mul_sum]
    push_cast
    ring

/-! ### Appendix D.6: Fisher Information Matrix of an ICC and determinant (`app:eq:detFIM`) -/

/-- Closed-form $(q^r - 1) \times (q^r - 1)$ Fisher Information Matrix of a rank-$r$ ICC in simplex
coordinates (Appendix D.6, Eq. `app:result:FIM`):
$I_{\boldsymbol{\mu}, \boldsymbol{\nu}}(\boldsymbol{\eta}) =
\frac{\delta_{\boldsymbol{\mu}, \boldsymbol{\nu}}}{\eta_{\boldsymbol{\mu}}} +
\frac{1}{\eta_{\boldsymbol{0}}}$. -/
noncomputable def iccFIM {q r : ℕ} [NeZero q]
    (η : {ν : ColorState q r // ν ≠ 0} → ℝ) :
    Matrix {ν : ColorState q r // ν ≠ 0} {ν : ColorState q r // ν ≠ 0} ℝ :=
  Matrix.of fun μ ν ↦ (if μ = ν then (η μ)⁻¹ else 0) + (iccProb η 0)⁻¹

theorem iccFIM_def {q r : ℕ} [NeZero q]
    (η : {ν : ColorState q r // ν ≠ 0} → ℝ) (μ ν : {ν : ColorState q r // ν ≠ 0}) :
    iccFIM η μ ν = (if μ = ν then (η μ)⁻¹ else 0) + (iccProb η 0)⁻¹ := by
  rfl

/-- Derivation of `iccFIM` from the negative expected second partial derivative of
$\log p(\boldsymbol{\alpha} \mid \boldsymbol{\eta}, \mathcal{M}_{\mathrm{icc}})$
(Appendix D.6, Eqs. `app:def:FIM`–`app:result:FIM`). -/
theorem neg_expect_deriv_deriv_log_iccProb_eq_iccFIM {q r : ℕ} [NeZero q]
    {η : {ν : ColorState q r // ν ≠ 0} → ℝ}
    (hη : η ∈ dirichletChartRegion (0 : ColorState q r))
    (μ ν : {ν : ColorState q r // ν ≠ 0}) :
    -(∑ α : ColorState q r, iccProb η α *
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        Real.log (iccProb (η + t • Pi.single μ 1 + s • Pi.single ν 1) α)) 0) 0) =
      iccFIM η μ ν := by
  classical
  have hprob_line : ∀ (η' : {κ : ColorState q r // κ ≠ 0} → ℝ) (s : ℝ) (α : ColorState q r),
      iccProb (η' + s • Pi.single ν 1) α =
        iccProb η' α + s * (if α = ν.1 then 1 else if α = 0 then -1 else 0) := by
    intro η' s α
    by_cases hα0 : α = 0
    · subst hα0
      have hν0 : (0 : ColorState q r) ≠ ν.1 := ν.2.symm
      rw [iccProb_apply_zero, iccProb_apply_zero]
      simp only [hν0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsing : (∑ i : {κ : ColorState q r // κ ≠ 0}, Pi.single ν (1 : ℝ) i) = 1 := by
        rw [Finset.sum_eq_single ν (fun i _ hi ↦ Pi.single_eq_of_ne hi _)
          (fun h ↦ absurd (Finset.mem_univ ν) h), Pi.single_eq_same]
      rw [hsing]
      ring
    · rw [iccProb_apply_of_ne _ hα0, iccProb_apply_of_ne _ hα0]
      simp only [hα0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hαν : α = ν.1
      · have hsub : (⟨α, hα0⟩ : {κ : ColorState q r // κ ≠ 0}) = ν := Subtype.ext hαν
        rw [hsub, Pi.single_eq_same]; simp [hαν]
      · have hsub : (⟨α, hα0⟩ : {κ : ColorState q r // κ ≠ 0}) ≠ ν :=
          fun h ↦ hαν (congrArg Subtype.val h)
        rw [Pi.single_eq_of_ne hsub]; simp [hαν]
  have hprob_line_μ : ∀ (t : ℝ) (α : ColorState q r),
      iccProb (η + t • Pi.single μ 1) α =
        iccProb η α + t * (if α = μ.1 then 1 else if α = 0 then -1 else 0) := by
    intro t α
    by_cases hα0 : α = 0
    · subst hα0
      have hμ0 : (0 : ColorState q r) ≠ μ.1 := μ.2.symm
      rw [iccProb_apply_zero, iccProb_apply_zero]
      simp only [hμ0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsing : (∑ i : {κ : ColorState q r // κ ≠ 0}, Pi.single μ (1 : ℝ) i) = 1 := by
        rw [Finset.sum_eq_single μ (fun i _ hi ↦ Pi.single_eq_of_ne hi _)
          (fun h ↦ absurd (Finset.mem_univ μ) h), Pi.single_eq_same]
      rw [hsing]
      ring
    · rw [iccProb_apply_of_ne _ hα0, iccProb_apply_of_ne _ hα0]
      simp only [hα0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hαμ : α = μ.1
      · have hsub : (⟨α, hα0⟩ : {κ : ColorState q r // κ ≠ 0}) = μ := Subtype.ext hαμ
        rw [hsub, Pi.single_eq_same]; simp [hαμ]
      · have hsub : (⟨α, hα0⟩ : {κ : ColorState q r // κ ≠ 0}) ≠ μ :=
          fun h ↦ hαμ (congrArg Subtype.val h)
        rw [Pi.single_eq_of_ne hsub]; simp [hαμ]
  have h2deriv : ∀ α : ColorState q r,
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        Real.log (iccProb (η + t • Pi.single μ 1 + s • Pi.single ν 1) α)) 0) 0 =
        -((if α = μ.1 then (1 : ℝ) else if α = 0 then -1 else 0) *
          (if α = ν.1 then (1 : ℝ) else if α = 0 then -1 else 0)) / (iccProb η α) ^ 2 := by
    intro α
    let cμ : ℝ := if α = μ.1 then 1 else if α = 0 then -1 else 0
    let cν : ℝ := if α = ν.1 then 1 else if α = 0 then -1 else 0
    have hp0 : 0 < iccProb η α := iccProb_pos hη α
    have hinner : ∀ t : ℝ, iccProb η α + t * cμ ≠ 0 →
        deriv (fun s : ℝ ↦
          Real.log (iccProb (η + t • Pi.single μ 1 + s • Pi.single ν 1) α)) 0 =
          cν / (iccProb η α + t * cμ) := by
      intro t ht0
      have hfun : (fun s : ℝ ↦
          Real.log (iccProb (η + t • Pi.single μ 1 + s • Pi.single ν 1) α)) =
          fun s : ℝ ↦ Real.log ((iccProb η α + t * cμ) + s * cν) := by
        ext s; rw [hprob_line, hprob_line_μ]
      rw [hfun]
      have hd1 : HasDerivAt (fun s : ℝ ↦ (iccProb η α + t * cμ) + s * cν) cν 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const cν).const_add (iccProb η α + t * cμ) |>.congr_deriv
          (by ring)
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log ((iccProb η α + t * cμ) + s * cν))
          (cν / ((iccProb η α + t * cμ) + 0 * cν)) 0 := hd1.log (by simpa using ht0)
      simpa using hlog.deriv
    have hev : (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        Real.log (iccProb (η + t • Pi.single μ 1 + s • Pi.single ν 1) α)) 0) =ᶠ[nhds 0]
        (fun t : ℝ ↦ cν / (iccProb η α + t * cμ)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ iccProb η α + t * cμ) 0 := by fun_prop
      filter_upwards [hcont.eventually_ne (by simpa using hp0.ne')] with t ht
      exact hinner t ht
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hd2 : HasDerivAt (fun t : ℝ ↦ iccProb η α + t * cμ) cμ 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const cμ).const_add (iccProb η α) |>.congr_deriv (by ring)
    have hinv : HasDerivAt (fun t : ℝ ↦ cν * (iccProb η α + t * cμ)⁻¹)
        (cν * (-cμ / (iccProb η α + 0 * cμ) ^ 2)) 0 :=
      (hd2.inv (by simpa using hp0.ne')).const_mul cν
    have hdiv_eq : (fun t : ℝ ↦ cν / (iccProb η α + t * cμ)) =
        fun t : ℝ ↦ cν * (iccProb η α + t * cμ)⁻¹ := by ext t; rw [div_eq_mul_inv]
    rw [hdiv_eq, hinv.deriv]
    ring
  simp_rw [h2deriv]
  have hterm : ∀ α : ColorState q r,
      iccProb η α * (-((if α = μ.1 then (1 : ℝ) else if α = 0 then -1 else 0) *
        (if α = ν.1 then (1 : ℝ) else if α = 0 then -1 else 0)) / (iccProb η α) ^ 2) =
        -((if α = μ.1 then (1 : ℝ) else if α = 0 then -1 else 0) *
          (if α = ν.1 then (1 : ℝ) else if α = 0 then -1 else 0)) / iccProb η α := by
    intro α
    have hp_ne : iccProb η α ≠ 0 := (iccProb_pos hη α).ne'
    field_simp [hp_ne]
  simp_rw [hterm, neg_div, Finset.sum_neg_distrib, neg_neg]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : ColorState q r), iccFIM_def]
  have h0_term : ((if (0 : ColorState q r) = μ.1 then (1 : ℝ)
      else if (0 : ColorState q r) = 0 then -1 else 0) *
      (if (0 : ColorState q r) = ν.1 then (1 : ℝ)
      else if (0 : ColorState q r) = 0 then -1 else 0)) / iccProb η 0 = (iccProb η 0)⁻¹ := by
    have hμ0 : (0 : ColorState q r) ≠ μ.1 := μ.2.symm
    have hν0 : (0 : ColorState q r) ≠ ν.1 := ν.2.symm
    simp [hμ0, hν0]
  rw [h0_term, add_comm]
  congr 1
  by_cases hμν : μ = ν
  · subst hμν
    rw [Finset.sum_eq_single μ]
    · simp [iccProb_apply_of_ne η μ.2]
    · intro κ _ hκμ
      have hne : κ.1 ≠ μ.1 := fun h ↦ hκμ (Subtype.ext h)
      simp [hne, κ.2]
    · intro h; exact absurd (Finset.mem_univ μ) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμν, Finset.sum_eq_zero]
    intro κ _
    by_cases hκμ : κ.1 = μ.1
    · have hκeq : κ = μ := Subtype.ext hκμ
      subst hκeq
      have hne : κ.1 ≠ ν.1 := fun h ↦ hμν (Subtype.ext h)
      simp [hne, κ.2]
    · simp [hκμ, κ.2]

/-- Matrix determinant of the ICC Fisher Information Matrix (Appendix D.6, Eq. `app:eq:detFIM`):
$\det \boldsymbol{I}(\boldsymbol{\eta}) = \prod_{\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^r}
\frac{1}{\eta_{\boldsymbol{\mu}}}$, proved via the matrix determinant lemma
`Matrix.det_add_replicateCol_mul_replicateRow`. -/
theorem det_iccFIM {q r : ℕ} [NeZero q]
    {η : {ν : ColorState q r // ν ≠ 0} → ℝ}
    (hη : η ∈ dirichletChartRegion (0 : ColorState q r)) :
    (iccFIM η).det = ∏ α : ColorState q r, (iccProb η α)⁻¹ := by
  classical
  let Dmat : Matrix {ν : ColorState q r // ν ≠ 0} {ν : ColorState q r // ν ≠ 0} ℝ :=
    Matrix.diagonal fun μ ↦ (η μ)⁻¹
  let uVec : {ν : ColorState q r // ν ≠ 0} → ℝ := fun _ ↦ 1
  let vVec : {ν : ColorState q r // ν ≠ 0} → ℝ := fun _ ↦ (iccProb η 0)⁻¹
  have hdecomp : iccFIM η =
      Dmat + Matrix.replicateCol Unit uVec * Matrix.replicateRow Unit vVec := by
    ext μ ν
    simp [iccFIM_def, Dmat, uVec, vVec, Matrix.diagonal_apply, Matrix.mul_apply]
  have hη_pos : ∀ μ : {ν : ColorState q r // ν ≠ 0}, 0 < η μ :=
    (mem_dirichletChartRegion_iff.mp hη).1
  have hη0_pos : 0 < iccProb η 0 := iccProb_pos hη 0
  have hdetD : Dmat.det = ∏ μ : {ν : ColorState q r // ν ≠ 0}, (η μ)⁻¹ :=
    Matrix.det_diagonal
  have hunitD : IsUnit Dmat.det := by
    rw [hdetD]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun μ _ ↦ inv_ne_zero (hη_pos μ).ne')
  have hDinv : Dmat⁻¹ = Matrix.diagonal η := by
    apply Matrix.inv_eq_right_inv
    ext μ ν
    by_cases h : μ = ν
    · subst h; simp [Dmat, inv_mul_cancel₀ (hη_pos μ).ne']
    · simp [Dmat, h]
  rw [hdecomp, Matrix.det_add_replicateCol_mul_replicateRow hunitD uVec vVec, hdetD, hDinv]
  have h1x1 : (1 + Matrix.replicateRow Unit vVec * Matrix.diagonal η *
      Matrix.replicateCol Unit uVec).det =
      1 + (iccProb η 0)⁻¹ * ∑ μ : {ν : ColorState q r // ν ≠ 0}, η μ := by
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.replicateRow_apply, Matrix.diagonal_apply, Matrix.replicateCol_apply, uVec, vVec,
      mul_one]
    have hdiag_sum : (∑ x : {ν : ColorState q r // ν ≠ 0},
        ∑ x_1 : {ν : ColorState q r // ν ≠ 0},
          (iccProb η 0)⁻¹ * if x_1 = x then η x_1 else 0) =
        (iccProb η 0)⁻¹ * ∑ x : {ν : ColorState q r // ν ≠ 0}, η x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx])
        (fun hx ↦ absurd (Finset.mem_univ x) hx)]
      simp
    exact congrArg (1 + ·) hdiag_sum
  rw [h1x1]
  have hsum1 : 1 + (iccProb η 0)⁻¹ * (∑ μ : {ν : ColorState q r // ν ≠ 0}, η μ) =
      (iccProb η 0)⁻¹ := by
    have h0eq : iccProb η 0 = 1 - ∑ μ : {ν : ColorState q r // ν ≠ 0}, η μ :=
      iccProb_apply_zero η
    have h0ne : iccProb η 0 ≠ 0 := hη0_pos.ne'
    field_simp [h0ne]
    linarith
  rw [hsum1, Fintype.prod_eq_mul_prod_subtype_ne _ (0 : ColorState q r), mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [iccProb_apply_of_ne η μ.2]

/-- Off-diagonal vanishing of the spin-model Fisher Information Matrix across distinct ICC blocks
of an MCM in a preferred basis (Appendix D.6, paragraph preceding Eq. `app:eq:MCM:detFIM`). -/
theorem spinModelFIM_completeBlock_union_offDiag_zero {q n : ℕ} [NeZero q]
    {ι : Type*} [Fintype ι] (A : ι → Finset (Fin n))
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint A)
    {g : InteractionVec q n → ℂ}
    (hg_closed : IsConjugateClosed (Finset.univ.biUnion fun i ↦ completeBlock (q := q) (A i)))
    (hg : IsConjugateParam g) {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    {μ₁ μ₂ : InteractionVec q n}
    (hμ₁ : μ₁ ∈ completeBlock (A i₁)) (hμ₂ : μ₂ ∈ completeBlock (A i₂)) :
    spinModelFIM (Finset.univ.biUnion fun i ↦ completeBlock (q := q) (A i)) g μ₁ μ₂ = 0 := by
  classical
  let M := Finset.univ.biUnion fun i ↦ completeBlock (q := q) (A i)
  have hZ : partitionFunction M g ≠ 0 := by
    rw [partitionFunction_eq_realPartitionFunction hg_closed hg]
    exact Complex.ofReal_ne_zero.mpr (realPartitionFunction_pos M g).ne'
  rw [spinModelFIM_eq_moment_mul_sub hZ]
  have hprob_C : ∀ α : ColorState q n,
      spinModelProb M g α = ((1 / (q : ℝ) ^ (n - ∑ i : ι, (A i).card)) *
        ∏ i : ι, realSpinModelProb (Finset.univ.erase 0) (subModelParam (A i) g)
          (coordRestrict (A i) α) : ℝ) := fun α ↦ by
    rw [spinModelProb_eq_realSpinModelProb hg_closed hg α,
      realSpinModelProb_completeBlock_union_eq A hdisj g α]
  rcases (mem_completeBlock_iff (A i₁) μ₁).mp hμ₁ with ⟨_, hs₁⟩
  rcases (mem_completeBlock_iff (A i₂) μ₂).mp hμ₂ with ⟨_, hs₂⟩
  let ν₁ := coordRestrict (A i₁) μ₁
  let ν₂ := coordRestrict (A i₂) μ₂
  have hμ₁_eq : μ₁ = coordEmbed (A i₁) ν₁ := (coordEmbed_coordRestrict_of_supp (A i₁) hs₁).symm
  have hμ₂_eq : μ₂ = coordEmbed (A i₂) ν₂ := (coordEmbed_coordRestrict_of_supp (A i₂) hs₂).symm
  let e := disjointBlocksStateEquiv (q := q) A hdisj
  have he_fst : ∀ (α : ColorState q n) (i : ι), (e α).1 i = coordRestrict (A i) α := fun α i ↦
    disjointBlocksStateEquiv_fst A hdisj α i
  let P_sub : ∀ i : ι, ColorState q (A i).card → ℂ := fun i x ↦
    (realSpinModelProb (Finset.univ.erase 0) (subModelParam (A i) g) x : ℂ)
  have hsum_P_sub : ∀ i : ι, (∑ x : ColorState q (A i).card, P_sub i x) = 1 := fun i ↦ by
    dsimp [P_sub]; rw [← Complex.ofReal_sum, sum_realSpinModelProb, Complex.ofReal_one]
  have hcard_bi : (Finset.univ.biUnion A).card = ∑ i : ι, (A i).card :=
    Finset.card_biUnion fun a _ b _ hab ↦ hdisj (Set.mem_univ a) (Set.mem_univ b) hab
  have hcard_sdiff : (Finset.univ \ Finset.univ.biUnion A).card = n - ∑ i : ι, (A i).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard_bi]
  have hmoment_single : ∀ (i₀ : ι) (ν : InteractionVec q (A i₀).card),
      spinMoment (spinModelProb M g) (coordEmbed (A i₀) ν) =
        ∑ x : ColorState q (A i₀).card, P_sub i₀ x * spinOp ν x := by
    intro i₀ ν
    let f : ∀ i : ι, ColorState q (A i).card → ℂ := fun i x ↦
      if h : i = i₀ then P_sub i₀ (h ▸ x) * spinOp ν (h ▸ x) else P_sub i x
    have hf_prod : ∀ u : (∀ i : ι, ColorState q (A i).card),
        (∏ i : ι, f i (u i)) =
          (∏ i : ι, P_sub i (u i)) * spinOp ν (u i₀) := fun u ↦ by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (u i)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ P_sub i (u i)) (Finset.mem_univ i₀)]
      have hf0 : f i₀ (u i₀) = P_sub i₀ (u i₀) * spinOp ν (u i₀) := by simp [f]
      have hf_rest : ∏ i ∈ Finset.univ.erase i₀, f i (u i) =
          ∏ i ∈ Finset.univ.erase i₀, P_sub i (u i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [f, hne_i]
      rw [hf0, hf_rest]
      ring
    rw [spinMoment_def, ensembleAvg_def, ← Equiv.sum_comp e.symm]
    have ht : ∀ p, spinModelProb M g (e.symm p) * spinOp (coordEmbed (A i₀) ν) (e.symm p) =
        ((1 / (q : ℂ) ^ (n - ∑ i : ι, (A i).card)) * ∏ i : ι, f i (p.1 i)) := by
      intro p
      rw [hprob_C (e.symm p), spinOp_coordEmbed]
      have hcr : ∀ i : ι, coordRestrict (A i) (e.symm p) = p.1 i := fun i ↦ by
        rw [← he_fst (e.symm p) i, e.apply_symm_apply]
      simp_rw [hcr]
      push_cast
      rw [hf_prod]
      ring
    simp_rw [ht]
    rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_coe, hcard_sdiff, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hq_ne : (q : ℂ) ^ (n - ∑ i : ι, (A i).card) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
    rw [← mul_assoc, Nat.cast_pow, mul_one_div_cancel hq_ne, one_mul, ← Fintype.prod_sum]
    rw [Finset.prod_eq_single i₀]
    · simp [f]
    · intro i _ hi
      have hfi : ∀ x, f i x = P_sub i x := fun x ↦ by simp [f, hi]
      simp_rw [hfi]
      exact hsum_P_sub i
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hmoment_pair :
      (∑ α : ColorState q n, spinModelProb M g α *
        (spinOp (coordEmbed (A i₁) ν₁) α * spinOp (coordEmbed (A i₂) ν₂) α)) =
        (∑ x : ColorState q (A i₁).card, P_sub i₁ x * spinOp ν₁ x) *
          (∑ y : ColorState q (A i₂).card, P_sub i₂ y * spinOp ν₂ y) := by
    let f : ∀ i : ι, ColorState q (A i).card → ℂ := fun i x ↦
      if h1 : i = i₁ then P_sub i₁ (h1 ▸ x) * spinOp ν₁ (h1 ▸ x)
      else if h2 : i = i₂ then P_sub i₂ (h2 ▸ x) * spinOp ν₂ (h2 ▸ x)
      else P_sub i x
    have hf_prod : ∀ u : (∀ i : ι, ColorState q (A i).card),
        (∏ i : ι, f i (u i)) =
          (∏ i : ι, P_sub i (u i)) * (spinOp ν₁ (u i₁) * spinOp ν₂ (u i₂)) := fun u ↦ by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (u i)) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ f i (u i))
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ P_sub i (u i)) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ P_sub i (u i))
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
      have hf1 : f i₁ (u i₁) = P_sub i₁ (u i₁) * spinOp ν₁ (u i₁) := by simp [f]
      have hf2 : f i₂ (u i₂) = P_sub i₂ (u i₂) * spinOp ν₂ (u i₂) := by simp [f, hne.symm]
      have hf_rest : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, f i (u i) =
          ∏ i ∈ (Finset.univ.erase i₁).erase i₂, P_sub i (u i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi₂ : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hi₁ : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [f, hi₁, hi₂]
      rw [hf1, hf2, hf_rest]
      ring
    rw [← Equiv.sum_comp e.symm]
    have ht : ∀ p, spinModelProb M g (e.symm p) *
        (spinOp (coordEmbed (A i₁) ν₁) (e.symm p) *
          spinOp (coordEmbed (A i₂) ν₂) (e.symm p)) =
        ((1 / (q : ℂ) ^ (n - ∑ i : ι, (A i).card)) * ∏ i : ι, f i (p.1 i)) := by
      intro p
      rw [hprob_C (e.symm p), spinOp_coordEmbed, spinOp_coordEmbed]
      have hcr : ∀ i : ι, coordRestrict (A i) (e.symm p) = p.1 i := fun i ↦ by
        rw [← he_fst (e.symm p) i, e.apply_symm_apply]
      simp_rw [hcr]
      push_cast
      rw [hf_prod]
      ring
    simp_rw [ht]
    rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_coe, hcard_sdiff, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hq_ne : (q : ℂ) ^ (n - ∑ i : ι, (A i).card) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
    rw [← mul_assoc, Nat.cast_pow, mul_one_div_cancel hq_ne, one_mul, ← Fintype.prod_sum]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
    have hf1_sum : (∑ x, f i₁ x) = ∑ x, P_sub i₁ x * spinOp ν₁ x := by simp [f]
    have hf2_sum : (∑ y, f i₂ y) = ∑ y, P_sub i₂ y * spinOp ν₂ y := by simp [f, hne.symm]
    have hrest : (∏ i ∈ (Finset.univ.erase i₁).erase i₂, ∑ x : ColorState q (A i).card, f i x) =
        1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi₂ : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have hi₁ : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hfi : ∀ x, f i x = P_sub i x := fun x ↦ by simp [f, hi₁, hi₂]
      simp_rw [hfi]
      exact hsum_P_sub i
    rw [hf1_sum, hf2_sum, hrest, mul_one]
  rw [hμ₁_eq, hμ₂_eq, hmoment_pair, hmoment_single i₁ ν₁, hmoment_single i₂ ν₂, sub_self]

/-- Determinant factorization of a block-diagonal matrix over a finite index family
(Appendix D.6, Eq. `app:eq:MCM:detFIM`):
$\det \mathrm{blockDiag}(B) = \prod_{a \in \mathcal{A}} \det B_a$. -/
theorem det_blockDiagMatrix {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (B : ∀ i : ι, Matrix (κ i) (κ i) R) :
    (Matrix.of fun (p q : Σ i : ι, κ i) ↦
      if h : p.1 = q.1 then B p.1 p.2 (h ▸ q.2) else 0).det =
      ∏ i : ι, (B i).det := by
  classical
  let P : Finset ι → Prop := fun s ↦
    ∀ [Fintype s],
      (Matrix.of fun (p q : Σ i : s, κ i.1) ↦
        if h : p.1 = q.1 then B p.1.1 p.2 ((congrArg Subtype.val h) ▸ q.2) else 0).det =
        ∏ i ∈ s, (B i).det
  have hP : P Finset.univ := by
    refine Finset.induction_on (motive := P) Finset.univ ?_ ?_
    · intro _
      have _ : IsEmpty (Σ i : (∅ : Finset ι), κ i.1) := ⟨fun p ↦ Finset.notMem_empty p.1.1 p.1.2⟩
      simp
    · intro a s ha ih _
      let eSum : (κ a ⊕ Σ i : s, κ i.1) ≃ Σ i : (insert a s : Finset ι), κ i.1 :=
        { toFun := Sum.elim
            (fun x ↦ ⟨⟨a, Finset.mem_insert_self a s⟩, x⟩)
            (fun p ↦ ⟨⟨p.1.1, Finset.mem_insert_of_mem p.1.2⟩, p.2⟩)
          invFun := fun p ↦
            if h : p.1.1 = a then Sum.inl (h ▸ p.2)
            else Sum.inr ⟨⟨p.1.1, (Finset.mem_insert.mp p.1.2).resolve_left h⟩, p.2⟩
          left_inv := by
            rintro (x | ⟨⟨i, hi⟩, y⟩)
            · simp
            · have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
              simp [hia]
          right_inv := fun ⟨⟨i, hi⟩, x⟩ ↦ by
            by_cases hia : i = a
            · subst hia; simp
            · simp [hia] }
      let M_ins : Matrix (Σ i : (insert a s : Finset ι), κ i.1)
          (Σ i : (insert a s : Finset ι), κ i.1) R :=
        Matrix.of fun p q ↦
          if h : p.1 = q.1 then B p.1.1 p.2 ((congrArg Subtype.val h) ▸ q.2) else 0
      let M_rest : Matrix (Σ i : s, κ i.1) (Σ i : s, κ i.1) R :=
        Matrix.of fun p q ↦
          if h : p.1 = q.1 then B p.1.1 p.2 ((congrArg Subtype.val h) ▸ q.2) else 0
      have hsubmatrix : Matrix.submatrix M_ins eSum eSum =
          Matrix.fromBlocks (B a) 0 0 M_rest := by
        ext (x | ⟨⟨i, hi⟩, x⟩) (y | ⟨⟨j, hj⟩, y⟩)
        · simp [M_ins, eSum]
        · have haj : a ≠ j := fun h ↦ ha (h ▸ hj)
          have hsub : (⟨a, Finset.mem_insert_self a s⟩ : (insert a s : Finset ι)) ≠
              ⟨j, Finset.mem_insert_of_mem hj⟩ := fun h ↦ haj (congrArg Subtype.val h)
          simp [M_ins, eSum, hsub]
        · have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
          have hsub : (⟨i, Finset.mem_insert_of_mem hi⟩ : (insert a s : Finset ι)) ≠
              ⟨a, Finset.mem_insert_self a s⟩ := fun h ↦ hia (congrArg Subtype.val h)
          simp [M_ins, eSum, hsub]
        · dsimp [M_ins, M_rest, eSum, Matrix.fromBlocks]
          by_cases hij : i = j
          · subst hij; simp
          · have hsub1 : (⟨i, Finset.mem_insert_of_mem hi⟩ : (insert a s : Finset ι)) ≠
                ⟨j, Finset.mem_insert_of_mem hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
            have hsub2 : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
            simp [hsub1, hsub2]
      have hdet_eq : M_ins.det = (Matrix.submatrix M_ins eSum eSum).det :=
        (Matrix.det_submatrix_equiv_self eSum M_ins).symm
      rw [hdet_eq, hsubmatrix, Matrix.det_fromBlocks_zero₁₂, ih, Finset.prod_insert ha]
  let eUniv : (Σ i : (Finset.univ : Finset ι), κ i.1) ≃ Σ i : ι, κ i :=
    { toFun := fun p ↦ ⟨p.1.1, p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, Finset.mem_univ p.1⟩, p.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let M_all := Matrix.of fun (p q : Σ i : ι, κ i) ↦
    if h : p.1 = q.1 then B p.1 p.2 (h ▸ q.2) else 0
  have hsub_all : Matrix.submatrix M_all eUniv eUniv =
      Matrix.of fun (p q : Σ i : (Finset.univ : Finset ι), κ i.1) ↦
        if h : p.1 = q.1 then B p.1.1 p.2 ((congrArg Subtype.val h) ▸ q.2) else 0 := by
    ext ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, y⟩
    dsimp [M_all, eUniv]
    by_cases hij : i = j
    · subst hij; simp
    · have hsub : (⟨i, hi⟩ : (Finset.univ : Finset ι)) ≠ ⟨j, hj⟩ :=
        fun h ↦ hij (congrArg Subtype.val h)
      simp [hij, hsub]
  rw [← Matrix.det_submatrix_equiv_self eUniv M_all, hsub_all, hP]

end Papers.arxiv_2606_03429
