module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "Noisy Nonreciprocal
   Pairwise Comparisons: Scale Variation, Noise Calibration, and Admissible Ranking Regions",
   arXiv:2604.04588 (v1), https://arxiv.org/abs/2604.04588. Original paper copyright (c) 2026
   Jean-Pierre Magnot, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2604_04588.FiniteSampleMoments

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Ranking-Region Probabilities and Gaussian Uncertainty Calibration

Formalizes the geometry of strict ranking regions on the centered hyperplane, the positive
semidefiniteness criterion and Gaussian uncertainty law `U^* ~ N_H(\widehat u, \widehat\Sigma_u)`,
the partition and summary-event probability formulas over the `n!` ranking regions, the comparison
with brutal reciprocal projection (central-region diffusivity under scale inflation), and the
simulation design and distributional summary functionals for `arXiv:2604.04588v1`
(`main_19_.tex`, Sections 5.2--5.5, 5.8, and 6.2--6.5).

## Main declarations

* `Papers.«arxiv-2604.04588».measurableSet_rankingRegion`,
  `Papers.«arxiv-2604.04588».pairwise_disjoint_rankingRegion`,
  `Papers.«arxiv-2604.04588».centralRankingPerm`,
  `Papers.«arxiv-2604.04588».mem_rankingRegion_centralRankingPerm`,
  `Papers.«arxiv-2604.04588».existsUnique_rankingRegion_of_injective`,
  `Papers.«arxiv-2604.04588».iUnion_rankingRegion_eq`,
  `Papers.«arxiv-2604.04588».topRankedEvent_inter_injective`,
  `Papers.«arxiv-2604.04588».topKEvent_inter_injective`,
  `Papers.«arxiv-2604.04588».pairwisePrecedenceEvent_inter_injective`: strict ranking regions
  (`\label{eq:rankingregioncorr}`) and tie-free summary-event decompositions.
* `Papers.«arxiv-2604.04588».centeredProjectionCov_eq_zeroSumCovMatrix`,
  `Papers.«arxiv-2604.04588».posSemidef_centeredProjectionCov_iff`,
  `Papers.«arxiv-2604.04588».posSemidef_popRankingCov`,
  `Papers.«arxiv-2604.04588».posSemidef_sigmaHatU_iff`,
  `Papers.«arxiv-2604.04588».posSemidef_sigmaHatU_of_symmRowSumMean_eq_zero`,
  `Papers.«arxiv-2604.04588».not_posSemidef_sigmaHatU_counterexample`,
  `Papers.«arxiv-2604.04588».ae_mem_centeredEuclideanSubmodule_gaussianRankingLaw`,
  `Papers.«arxiv-2604.04588».integral_eval_gaussianRankingLaw`,
  `Papers.«arxiv-2604.04588».covMatrix_gaussianRankingLaw`,
  `Papers.«arxiv-2604.04588».map_sub_gaussianRankingLaw`: positive-semidefiniteness criterion for
  `\widehat\Sigma_u` (`\label{eq:Sigmahatcorr}`) and Gaussian law properties
  (`\label{eq:gaussianucorr}`).
* `Papers.«arxiv-2604.04588».ae_injective_gaussianRankingLaw`,
  `Papers.«arxiv-2604.04588».sum_rankingRegionProb_eq_one_of_pos`,
  `Papers.«arxiv-2604.04588».sum_rankingRegionProb_eq_one_of_zero`,
  `Papers.«arxiv-2604.04588».topRankedProb_eq_sum`,
  `Papers.«arxiv-2604.04588».topKProb_eq_sum`,
  `Papers.«arxiv-2604.04588».pairwisePrecedenceProb_eq_sum`,
  `Papers.«arxiv-2604.04588».pairwisePrecedenceProb_eq_gaussianReal_Ioi`: sum-to-one over the `n!`
  ranking regions (`\label{eq:pregioncorr}`) and summary event probabilities.
* `Papers.«arxiv-2604.04588».one_sub_rhoBrutal_mul_sigmaSqBrutal_eq`,
  `Papers.«arxiv-2604.04588».calibratedRegionProb`,
  `Papers.«arxiv-2604.04588».calibratedRegionProb_strictAnti_in_scale`,
  `Papers.«arxiv-2604.04588».calibratedRegionProb_brutal_lt_structured`,
  `Papers.«arxiv-2604.04588».equispacedScores`,
  `Papers.«arxiv-2604.04588».rankingGap_equispacedScores`,
  `Papers.«arxiv-2604.04588».rankingRegionEntropy`,
  `Papers.«arxiv-2604.04588».rankingRegionTVDist`: brutal vs structured covariance comparison,
  central-region diffusivity monotonicity, equispaced scores, entropy, and total variation distance.

## Source correspondence

* `main_19_.tex` (`arXiv:2604.04588v1`), Sections 5.2--5.5, 5.8, and
  6.2--6.5.

## Formalization notes

* Section 5.3 (`main_19_.tex` lines 1034--1076): the plug-in covariance matrix `\widehat\Sigma_u`
  is positive semidefinite for `n ≥ 2` if and only if `(1 - \widehat\rho)\widehat\sigma^2 ≥ 0`;
  when `\bar r ≠ 0`, `\widehat\rho` can exceed `1` (`posSemidef_sigmaHatU_iff`,
  `not_posSemidef_sigmaHatU_counterexample`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2604_04588

/-! ### Strict Ranking Regions and Tie-Free Event Decompositions (Section 5.2) -/

section RankingRegionGeometry

variable {ι : Type*} [Fintype ι]

private lemma measurableSet_centeredEuclideanSubmodule :
    MeasurableSet (centeredEuclideanSubmodule ι : Set (EuclideanSpace ℝ ι)) := by
  have hset : (centeredEuclideanSubmodule ι : Set (EuclideanSpace ℝ ι)) =
      {v : EuclideanSpace ℝ ι | ∑ i : ι, v i = 0} := by
    ext v; exact mem_centeredEuclideanSubmodule v
  rw [hset]
  have hcont : Continuous (fun v : EuclideanSpace ℝ ι ↦ ∑ i : ι, v i) := by fun_prop
  exact (isClosed_eq hcont continuous_const).measurableSet

/-- Every strict ranking region `rankingRegion perm` is Borel measurable in
`EuclideanSpace ℝ ι`. -/
theorem measurableSet_rankingRegion (perm : Fin (Fintype.card ι) ≃ ι) :
    MeasurableSet (rankingRegion perm) := by
  have hdecomp : rankingRegion perm =
      (centeredEuclideanSubmodule ι : Set (EuclideanSpace ℝ ι)) ∩
        ⋂ (a : Fin (Fintype.card ι)) (b : Fin (Fintype.card ι)) (_ : a < b),
          {v : EuclideanSpace ℝ ι | v (perm b) < v (perm a)} := by
    ext v
    simp only [mem_rankingRegion, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_iInter,
      Set.mem_ofPred_eq, StrictAnti, Function.comp_apply]
  rw [hdecomp]
  refine measurableSet_centeredEuclideanSubmodule.inter
    (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦ ?_)
  exact (isOpen_lt (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) (perm b))
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) (perm a))).measurableSet

/-- Distinct strict orderings `p₁ ≠ p₂` define disjoint ranking regions. -/
theorem pairwise_disjoint_rankingRegion :
    Pairwise fun p₁ p₂ : Fin (Fintype.card ι) ≃ ι ↦
      Disjoint (rankingRegion p₁) (rankingRegion p₂) := by
  intro p₁ p₂ hp
  refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hp ?_
  rw [mem_rankingRegion] at hv₁ hv₂
  let f : Fin (Fintype.card ι) → ℝ := v ∘ p₁
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := p₂.trans p₁.symm
  have hσ_eq : f ∘ σ = v ∘ p₂ := by ext k; simp [f, σ]
  have hσ_anti : Antitone (f ∘ σ) := hσ_eq ▸ hv₂.2.antitone
  have huniq : f ∘ σ = f ∘ Equiv.refl (Fin (Fintype.card ι)) :=
    Tuple.unique_antitone hσ_anti hv₁.2.antitone
  ext k
  have hk : σ k = k := hv₁.2.injective (congrFun huniq k)
  simp only [σ, Equiv.trans_apply] at hk
  exact (p₁.symm_apply_eq.mp hk).symm

/-- Canonical decreasing ordering permutation `Fin (Fintype.card ι) ≃ ι` induced by a score vector
`u : ι → ℝ` via `Tuple.sortDesc`. -/
def centralRankingPerm (u : ι → ℝ) : Fin (Fintype.card ι) ≃ ι :=
  (Tuple.sortDesc (u ∘ (Fintype.equivFin ι).symm)).trans (Fintype.equivFin ι).symm

/-- Definitional unfolding of `centralRankingPerm`. -/
theorem centralRankingPerm_def (u : ι → ℝ) :
    centralRankingPerm u =
      (Tuple.sortDesc (u ∘ (Fintype.equivFin ι).symm)).trans (Fintype.equivFin ι).symm := by
  rfl

/-- Composing `u` with `centralRankingPerm u` yields `decreasingScores u`. -/
@[simp]
theorem comp_centralRankingPerm_eq_decreasingScores (u : ι → ℝ) :
    u ∘ centralRankingPerm u = decreasingScores u := by
  rw [decreasingScores_def, centralRankingPerm_def]
  rfl

/-- Coordinates of `u` along `centralRankingPerm u` are non-increasing. -/
theorem antitone_comp_centralRankingPerm (u : ι → ℝ) :
    Antitone (u ∘ centralRankingPerm u) := by
  rw [comp_centralRankingPerm_eq_decreasingScores]
  exact decreasingScores_antitone u

/-- Any centered score vector `u` with pairwise distinct coordinates lies in the strict ranking
region `rankingRegion (centralRankingPerm u)`. -/
theorem mem_rankingRegion_centralRankingPerm {u : ι → ℝ} (hu : IsCentered u)
    (hinj : Function.Injective u) :
    WithLp.toLp 2 u ∈ rankingRegion (centralRankingPerm u) := by
  rw [mem_rankingRegion, mem_centeredEuclideanSubmodule]
  refine ⟨(isCentered_iff u).mp hu, fun a b hab ↦ lt_of_le_of_ne
    (antitone_comp_centralRankingPerm u hab.le) fun heq ↦
      hab.ne' ((centralRankingPerm u).injective (hinj heq))⟩

/-- Any centered score vector `u` with positive ranking separation `0 < rankingGap u` lies in
`rankingRegion (centralRankingPerm u)`. -/
theorem mem_rankingRegion_centralRankingPerm_of_rankingGap_pos {u : ι → ℝ} (hu : IsCentered u)
    (hgap : 0 < rankingGap u) :
    WithLp.toLp 2 u ∈ rankingRegion (centralRankingPerm u) :=
  mem_rankingRegion_centralRankingPerm hu ((rankingGap_pos_iff_injective u).mp hgap).2

private lemma mem_central_of_centered_injective {v : EuclideanSpace ℝ ι}
    (hv : v ∈ centeredEuclideanSubmodule ι) (hinj : Function.Injective v) :
    v ∈ rankingRegion (centralRankingPerm v) :=
  mem_rankingRegion_centralRankingPerm
    ((isCentered_iff (v : ι → ℝ)).mpr ((mem_centeredEuclideanSubmodule v).mp hv)) hinj

private lemma injective_of_mem_rankingRegion {perm : Fin (Fintype.card ι) ≃ ι}
    {v : EuclideanSpace ℝ ι} (hv : v ∈ rankingRegion perm) :
    Function.Injective v := by
  rw [mem_rankingRegion] at hv
  intro i j hij
  have hcomp : (v ∘ perm) (perm.symm i) = (v ∘ perm) (perm.symm j) := by
    simpa only [Function.comp_apply, perm.apply_symm_apply] using hij
  exact perm.symm.injective (hv.2.injective hcomp)

/-- Every centered tie-free vector `v : EuclideanSpace ℝ ι` belongs to a unique strict ranking
region `rankingRegion perm`. -/
theorem existsUnique_rankingRegion_of_injective {v : EuclideanSpace ℝ ι}
    (hv : v ∈ centeredEuclideanSubmodule ι) (hinj : Function.Injective v) :
    ∃! perm : Fin (Fintype.card ι) ≃ ι, v ∈ rankingRegion perm := by
  have hv0 := mem_central_of_centered_injective hv hinj
  refine ⟨centralRankingPerm v, hv0, fun perm hperm ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_rankingRegion hne) hperm hv0

/-- The union of all `n!` strict ranking regions equals the set of centered, injective (tie-free)
score vectors in `EuclideanSpace ℝ ι`. -/
theorem iUnion_rankingRegion_eq :
    (⋃ perm : Fin (Fintype.card ι) ≃ ι, rankingRegion perm) =
      {v : EuclideanSpace ℝ ι | v ∈ centeredEuclideanSubmodule ι ∧ Function.Injective v} := by
  ext v
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨perm, hv⟩ ↦ ⟨((mem_rankingRegion perm v).mp hv).1,
      injective_of_mem_rankingRegion hv⟩,
    fun ⟨hv, hinj⟩ ↦ ⟨centralRankingPerm v, mem_central_of_centered_injective hv hinj⟩⟩

/-- On tie-free vectors, `topRankedEvent i` decomposes into the union of `rankingRegion perm` over
all orderings placing `i` first (`perm ⟨0, hcard⟩ = i`). -/
theorem topRankedEvent_inter_injective (hcard : 0 < Fintype.card ι) (i : ι) :
    topRankedEvent i ∩ {v : EuclideanSpace ℝ ι | Function.Injective v} =
      ⋃ (perm : Fin (Fintype.card ι) ≃ ι) (_ : perm ⟨0, hcard⟩ = i), rankingRegion perm := by
  ext v
  simp only [Set.mem_inter_iff, mem_topRankedEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
  refine ⟨fun ⟨⟨hv_cent, htop⟩, hinj⟩ ↦ ?_, fun ⟨perm, h0, hv⟩ ↦ ?_⟩
  · have hv_reg := mem_central_of_centered_injective hv_cent hinj
    refine ⟨centralRankingPerm v, ?_, hv_reg⟩
    by_contra hne
    have hlt := htop (centralRankingPerm v ⟨0, hcard⟩) hne
    have hle_idx : (⟨0, hcard⟩ : Fin (Fintype.card ι)) ≤ (centralRankingPerm v).symm i :=
      Fin.mk_le_mk.mpr (Nat.zero_le _)
    have hge : v i ≤ v (centralRankingPerm v ⟨0, hcard⟩) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        ((mem_rankingRegion _ v).mp hv_reg).2.antitone hle_idx
    exact hlt.not_ge hge
  · refine ⟨⟨((mem_rankingRegion perm v).mp hv).1, fun j hj ↦ ?_⟩,
      injective_of_mem_rankingRegion hv⟩
    have hne_idx : perm.symm j ≠ ⟨0, hcard⟩ := fun heq ↦
      hj (by rw [← perm.apply_symm_apply j, heq, h0])
    have hpos_idx : (⟨0, hcard⟩ : Fin (Fintype.card ι)) < perm.symm j :=
      Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun hz ↦ hne_idx (Fin.ext hz))
    simpa only [Function.comp_apply, perm.apply_symm_apply, h0] using
      ((mem_rankingRegion perm v).mp hv).2 hpos_idx

private lemma card_strictSuperior_of_mem_rankingRegion {perm : Fin (Fintype.card ι) ≃ ι}
    {v : EuclideanSpace ℝ ι} (hv : v ∈ rankingRegion perm) (i : ι) :
    (Finset.univ.filter fun j : ι ↦ v i < v j).card = (perm.symm i : ℕ) := by
  classical
  have hanti : StrictAnti (v ∘ perm) := ((mem_rankingRegion perm v).mp hv).2
  let a : Fin (Fintype.card ι) := perm.symm i
  have hbij : (Finset.univ.filter fun j : ι ↦ v i < v j).card = (Finset.Iio a).card := by
    refine Finset.card_bij (fun j _ ↦ perm.symm j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ perm.symm.injective h) (fun b hb ↦ ?_)
    · rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra hnot
      have hge : v j ≤ v i := by
        simpa only [Function.comp_apply, a, perm.apply_symm_apply] using
          hanti.antitone (not_lt.mp hnot)
      exact hj.2.not_ge hge
    · rw [Finset.mem_Iio] at hb
      refine ⟨perm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, perm.symm_apply_apply b⟩
      simpa only [Function.comp_apply, a, perm.apply_symm_apply] using hanti hb
  have hmap := congrArg Finset.card (Fin.map_valEmbedding_Iio a)
  rw [Finset.card_map, Nat.card_Iio] at hmap
  exact hbij.trans hmap

/-- On tie-free vectors, `topKEvent k i` decomposes into the union of `rankingRegion perm` over
all orderings placing `i` in the top `k` positions (`(perm.symm i : ℕ) < k`). -/
theorem topKEvent_inter_injective (k : ℕ) (i : ι) :
    topKEvent k i ∩ {v : EuclideanSpace ℝ ι | Function.Injective v} =
      ⋃ (perm : Fin (Fintype.card ι) ≃ ι) (_ : (perm.symm i : ℕ) < k), rankingRegion perm := by
  ext v
  simp only [Set.mem_inter_iff, mem_topKEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
  refine ⟨fun ⟨⟨hv_cent, hcard_lt⟩, hinj⟩ ↦ ?_, fun ⟨perm, hlt, hv⟩ ↦ ?_⟩
  · have hv_reg := mem_central_of_centered_injective hv_cent hinj
    exact ⟨centralRankingPerm v,
      by rwa [← card_strictSuperior_of_mem_rankingRegion hv_reg i], hv_reg⟩
  · exact ⟨⟨((mem_rankingRegion perm v).mp hv).1,
      by rwa [card_strictSuperior_of_mem_rankingRegion hv i]⟩,
      injective_of_mem_rankingRegion hv⟩

/-- On tie-free vectors, `pairwisePrecedenceEvent i j` decomposes into the union of
`rankingRegion perm` over all orderings ranking `i` ahead of `j` (`perm.symm i < perm.symm j`). -/
theorem pairwisePrecedenceEvent_inter_injective (i j : ι) :
    pairwisePrecedenceEvent i j ∩ {v : EuclideanSpace ℝ ι | Function.Injective v} =
      ⋃ (perm : Fin (Fintype.card ι) ≃ ι) (_ : perm.symm i < perm.symm j), rankingRegion perm := by
  ext v
  simp only [Set.mem_inter_iff, mem_pairwisePrecedenceEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
  refine ⟨fun ⟨⟨hv_cent, hji⟩, hinj⟩ ↦ ?_, fun ⟨perm, hij_idx, hv⟩ ↦ ?_⟩
  · have hv_reg := mem_central_of_centered_injective hv_cent hinj
    refine ⟨centralRankingPerm v, ?_, hv_reg⟩
    by_contra hnot
    have hge : v i ≤ v j := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        ((mem_rankingRegion _ v).mp hv_reg).2.antitone (not_lt.mp hnot)
    exact hji.not_ge hge
  · refine ⟨⟨((mem_rankingRegion perm v).mp hv).1, ?_⟩, injective_of_mem_rankingRegion hv⟩
    simpa only [Function.comp_apply, perm.apply_symm_apply] using
      ((mem_rankingRegion perm v).mp hv).2 hij_idx

end RankingRegionGeometry

/-! ### Centered Projection Covariance, PSD Criterion, and Gaussian Law (Section 5.3) -/

section CenteredGaussianLaw

/-- The centered projection covariance matrix `c (I - \frac{1}{n} J)` is symmetric. -/
theorem isSymm_centeredProjectionCov (ι : Type*) [Fintype ι] [DecidableEq ι] (c : ℝ) :
    (centeredProjectionCov ι c).IsSymm := by
  ext i j; simp [centeredProjectionCov_apply, eq_comm]

/-- Idempotence `(I - \frac{1}{n} J)^2 = I - \frac{1}{n} J` for nonempty `ι`. -/
theorem centeredProjectionCov_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hcard : 0 < Fintype.card ι) :
    centeredProjectionCov ι 1 * centeredProjectionCov ι 1 = centeredProjectionCov ι 1 := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  ext i j
  simp only [Matrix.mul_apply, centeredProjectionCov_apply, one_mul]
  have hterm : ∀ k : ι,
      ((if i = k then (1 : ℝ) else 0) - n⁻¹) * ((if k = j then (1 : ℝ) else 0) - n⁻¹) =
        (if k = i then (if i = j then (1 : ℝ) else 0) else 0) -
          (if k = i then n⁻¹ else 0) - (if k = j then n⁻¹ else 0) + n⁻¹ ^ 2 := by
    intro k
    rcases eq_or_ne k i with rfl | hik
    · rcases eq_or_ne k j with rfl | hkj
      · simp; ring
      · simp [hkj]; ring
    · rcases eq_or_ne k j with rfl | hkj
      · simp [hik, Ne.symm hik]; ring
      · simp [hik, Ne.symm hik, hkj]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  change (if i = j then (1 : ℝ) else 0) - n⁻¹ - n⁻¹ + n * n⁻¹ ^ 2 =
    (if i = j then (1 : ℝ) else 0) - n⁻¹
  field_simp [hn]
  ring

/-- Bridge from `centeredProjectionCov ι c` to `ProbabilityTheory.zeroSumCovMatrix` when
`1 < Fintype.card ι` and `0 ≤ c`. -/
theorem centeredProjectionCov_eq_zeroSumCovMatrix (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hcard : 1 < Fintype.card ι) {c : ℝ} (hc : 0 ≤ c) :
    centeredProjectionCov ι c =
      ProbabilityTheory.zeroSumCovMatrix ι
        √(c * ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < n - 1 := by
    have h1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hcard
    linarith
  have hsq : √(c * (n - 1) / n) ^ 2 = c * (n - 1) / n :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hc hn1_pos.le) hn_pos.le)
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [centeredProjectionCov_apply, ↓reduceIte, zeroSumCovMatrix_apply_same, hsq]
    change c * (1 - n⁻¹) = c * (n - 1) / n
    field_simp [hn_pos.ne']
  · simp only [centeredProjectionCov_apply, hij, ↓reduceIte, zeroSumCovMatrix_apply_ne _ hij, hsq]
    change c * (0 - n⁻¹) = -(c * (n - 1) / n) / (n - 1)
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring

/-- For `1 < Fintype.card ι`, `centeredProjectionCov ι c` is positive semidefinite if and only if
`0 ≤ c`. -/
theorem posSemidef_centeredProjectionCov_iff (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hcard : 1 < Fintype.card ι) (c : ℝ) :
    (centeredProjectionCov ι c).PosSemidef ↔ 0 ≤ c := by
  refine ⟨fun hpsd ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨i₀, i₁, hne⟩ := Fintype.exists_pair_of_one_lt_card hcard
    let x : ι → ℝ := Pi.single i₀ 1 - Pi.single i₁ 1
    have hx_sum : ∑ j : ι, x j = 0 := by simp [x, Finset.sum_sub_distrib]
    have hmul : ∀ k : ι, (centeredProjectionCov ι c *ᵥ x) k = c * x k := by
      intro k
      simp only [mulVec, dotProduct, centeredProjectionCov_apply, mul_assoc]
      rw [← Finset.mul_sum]
      have hexp : ∑ j : ι, ((if k = j then (1 : ℝ) else 0) - (Fintype.card ι : ℝ)⁻¹) * x j =
          x k - (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j := by
        simp_rw [sub_mul, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hexp, hx_sum, mul_zero, sub_zero]
    have hquad : star x ⬝ᵥ (centeredProjectionCov ι c *ᵥ x) = c * ∑ k : ι, x k ^ 2 := by
      simp only [star_trivial, dotProduct, hmul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hnonneg := hpsd.dotProduct_mulVec_nonneg x
    rw [hquad] at hnonneg
    have hxi₀ : x i₀ = 1 := by simp [x, Pi.single_eq_of_ne hne]
    have hx_sq_pos : 0 < ∑ k : ι, x k ^ 2 :=
      Finset.sum_pos' (fun k _ ↦ sq_nonneg (x k))
        ⟨i₀, Finset.mem_univ i₀, by rw [hxi₀]; norm_num⟩
    exact nonneg_of_mul_nonneg_left hnonneg hx_sq_pos
  · rw [centeredProjectionCov_eq_zeroSumCovMatrix ι hcard hc]
    exact ProbabilityTheory.posSemidef_zeroSumCovMatrix _

/-- The population ranking covariance `popRankingCov ι σ ρ` is positive semidefinite whenever
`1 < Fintype.card ι` and `ρ ≤ 1`. -/
theorem posSemidef_popRankingCov (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hcard : 1 < Fintype.card ι) (σ : ℝ) {ρ : ℝ} (hρ : ρ ≤ 1) :
    (popRankingCov ι σ ρ).PosSemidef := by
  rw [popRankingCov_def, posSemidef_centeredProjectionCov_iff ι hcard]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hρ) (sq_nonneg σ))
    (mul_nonneg zero_le_two (Nat.cast_nonneg _))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact positive-semidefiniteness characterization of `\widehat\Sigma_u`
(`\label{eq:Sigmahatcorr}`) for `1 < Fintype.card ι`:
`(sigmaHatU X).PosSemidef ↔ 0 ≤ (1 - rhoHat X) * sigmaSqHat X`. -/
theorem posSemidef_sigmaHatU_iff (hcard : 1 < Fintype.card ι) (X : Matrix ι ι ℝ) :
    (sigmaHatU X).PosSemidef ↔ 0 ≤ (1 - rhoHat X) * sigmaSqHat X := by
  rw [sigmaHatU_def, posSemidef_centeredProjectionCov_iff ι hcard]
  have h2n : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) :=
    mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega))
  exact ⟨fun h ↦ by
      have hmul := mul_nonneg h h2n.le
      rwa [div_mul_cancel₀ _ h2n.ne'] at hmul,
    fun h ↦ div_nonneg h h2n.le⟩

/-- Whenever `\bar r(H(X)) = 0` and `2 < Fintype.card ι`, `\widehat\Sigma_u` is unconditionally
positive semidefinite. -/
theorem posSemidef_sigmaHatU_of_symmRowSumMean_eq_zero (hcard : 2 < Fintype.card ι)
    {X : Matrix ι ι ℝ} (hrbar : symmRowSumMean (symmPart X) = 0) :
    (sigmaHatU X).PosSemidef :=
  (posSemidef_sigmaHatU_iff (by omega) X).mpr
    (one_sub_rhoHat_mul_sigmaSqHat_nonneg_of_symmRowSumMean_eq_zero hcard hrbar)

omit [Fintype ι] [DecidableEq ι] in
/-- Section 5.3 erratum counterexample on `Fin 4`: for `X_{ij} = 1 - δ_{ij}`,
`(1 - \widehat\rho)\widehat\sigma^2 = -4/3 < 0`, so `\widehat\Sigma_u` is not positive
semidefinite. -/
theorem not_posSemidef_sigmaHatU_counterexample :
    let X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    (∀ i : Fin 4, X i i = 0) ∧ ¬ (sigmaHatU X).PosSemidef := by
  intro X
  have hc := rhoHat_gt_one_counterexample
  dsimp only at hc
  refine ⟨hc.1, fun hpsd ↦ ?_⟩
  have hnonneg := (posSemidef_sigmaHatU_iff (by decide) X).mp hpsd
  linarith [hc.2.2.2.2.2]

/-- Representation of `multivariateGaussian m (centeredProjectionCov ι c)` as a translated
`ProbabilityTheory.zeroSumGaussian` when `1 < Fintype.card ι` and `0 ≤ c`. -/
theorem multivariateGaussian_centeredProjectionCov_eq_map (hcard : 1 < Fintype.card ι)
    (m : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 ≤ c) :
    multivariateGaussian m (centeredProjectionCov ι c) =
      (ProbabilityTheory.zeroSumGaussian ι
        √(c * ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ))).map (fun z ↦ m + z) := by
  set σ : ℝ := √(c * ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ))
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) (ProbabilityTheory.posSemidef_zeroSumCovMatrix (ι := ι) σ) m 1
  simp only [one_smul, smul_zero, add_zero, one_pow] at hmap
  rw [ProbabilityTheory.zeroSumGaussian_def, hmap,
    centeredProjectionCov_eq_zeroSumCovMatrix ι hcard hc]

/-- Under `0 ≤ (1 - rhoHat X) * sigmaSqHat X` and `1 < Fintype.card ι`, `gaussianRankingLaw X`
is supported almost surely on the centered hyperplane `\mathcal H` (`\label{eq:gaussianucorr}`). -/
theorem ae_mem_centeredEuclideanSubmodule_gaussianRankingLaw (hcard : 1 < Fintype.card ι)
    {X : Matrix ι ι ℝ} (hpsd : 0 ≤ (1 - rhoHat X) * sigmaSqHat X) :
    ∀ᵐ v ∂gaussianRankingLaw X, v ∈ centeredEuclideanSubmodule ι := by
  let c : ℝ := ((1 - rhoHat X) * sigmaSqHat X) / (2 * (Fintype.card ι : ℝ))
  have hc : 0 ≤ c := div_nonneg hpsd (mul_nonneg zero_le_two (Nat.cast_nonneg _))
  rw [gaussianRankingLaw_def, sigmaHatU_def,
    multivariateGaussian_centeredProjectionCov_eq_map hcard (WithLp.toLp 2 (uHat X)) hc]
  refine (ae_map_iff (by fun_prop) measurableSet_centeredEuclideanSubmodule).mpr ?_
  refine (ProbabilityTheory.ae_sum_eq_zero_zeroSumGaussian hcard
    √(c * ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ))).mono fun z hz ↦ ?_
  simp only [PiLp.add_apply, Finset.sum_add_distrib, sum_uHat_eq_zero X, hz, add_zero]

/-- Coordinate expectation `\mathbb E[U^*_i] = \widehat u_i` under `gaussianRankingLaw X`. -/
theorem integral_eval_gaussianRankingLaw (X : Matrix ι ι ℝ) (i : ι) :
    ∫ v, v i ∂gaussianRankingLaw X = uHat X i := by
  rw [gaussianRankingLaw_def]
  exact TauCeti.Probability.integral_eval_multivariateGaussian
    (WithLp.toLp 2 (uHat X)) (sigmaHatU X) i

/-- Covariance matrix `\mathrm{Cov}(U^*) = \widehat\Sigma_u` under `gaussianRankingLaw X` when
`0 ≤ (1 - rhoHat X) * sigmaSqHat X` and `1 < Fintype.card ι`. -/
theorem covMatrix_gaussianRankingLaw (hcard : 1 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hpsd : 0 ≤ (1 - rhoHat X) * sigmaSqHat X) :
    TauCeti.covMatrix (gaussianRankingLaw X) = sigmaHatU X := by
  rw [gaussianRankingLaw_def]
  exact TauCeti.Probability.covMatrix_multivariateGaussian
    (WithLp.toLp 2 (uHat X)) ((posSemidef_sigmaHatU_iff hcard X).mpr hpsd)

/-- Pairwise score-difference marginal under `gaussianRankingLaw X`: for `i ≠ j`, `U^*_i - U^*_j`
has law `\mathcal N(\widehat u_i - \widehat u_j, (1 - \widehat\rho)\widehat\sigma^2 / n)`. -/
theorem map_sub_gaussianRankingLaw (hcard : 1 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hpsd : 0 ≤ (1 - rhoHat X) * sigmaSqHat X) {i j : ι} (hij : i ≠ j) :
    (gaussianRankingLaw X).map (fun v : EuclideanSpace ℝ ι ↦ v i - v j) =
      gaussianReal (uHat X i - uHat X j)
        (((1 - rhoHat X) * sigmaSqHat X) / (Fintype.card ι : ℝ)).toNNReal := by
  let n : ℝ := (Fintype.card ι : ℝ)
  let c : ℝ := ((1 - rhoHat X) * sigmaSqHat X) / (2 * n)
  let σ : ℝ := √(c * (n - 1) / n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < n - 1 := by
    have h1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hcard
    linarith
  have hc : 0 ≤ c := div_nonneg hpsd (mul_nonneg zero_le_two hn_pos.le)
  let q : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun k : ι ↦ (if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0)
  have hinner : ∀ v : EuclideanSpace ℝ ι, ⟪q, v⟫ = v i - v j := by
    intro v
    simp only [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hexp : ∀ k : ι,
        v k * ((if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0)) =
          (if k = i then v k else 0) - (if k = j then v k else 0) := by
      intro k
      rcases eq_or_ne k i with rfl | hki
      · rcases eq_or_ne k j with rfl | hkj
        · simp
        · simp [hkj]
      · rcases eq_or_ne k j with rfl | hkj
        · simp [hki]
        · simp [hki, hkj]
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfn : (fun v : EuclideanSpace ℝ ι ↦ v i - v j) = fun v ↦ ⟪q, v⟫ :=
    funext fun v ↦ (hinner v).symm
  have hq_sum : ∑ k : ι, q k = 0 := by simp [q, Finset.sum_sub_distrib]
  have hq_sq : ∑ k : ι, q k ^ 2 = 2 := by
    have hterm : ∀ k : ι,
        q k ^ 2 = (if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0) := by
      intro k
      rcases eq_or_ne k i with rfl | hki
      · simp [q, hij]
      · rcases eq_or_ne k j with rfl | hkj
        · simp [q, hki]
        · simp [q, hki, hkj]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hcov_eq : sigmaHatU X = ProbabilityTheory.zeroSumCovMatrix ι σ := by
    rw [sigmaHatU_def]
    exact centeredProjectionCov_eq_zeroSumCovMatrix ι hcard hc
  have hσ_sq : σ ^ 2 = c * (n - 1) / n :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hc hn1_pos.le) hn_pos.le)
  have hvar : ⟪q, (sigmaHatU X).toEuclideanLin q⟫ = ((1 - rhoHat X) * sigmaSqHat X) / n := by
    rw [hcov_eq, ProbabilityTheory.inner_toEuclideanLin_zeroSumCovMatrix hcard σ q, hq_sq, hq_sum,
      hσ_sq]
    change ((((1 - rhoHat X) * sigmaSqHat X) / (2 * n) * (n - 1) / n) / (n - 1)) *
        (n * 2 - 0 ^ 2) =
      ((1 - rhoHat X) * sigmaSqHat X) / n
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian
    (WithLp.toLp 2 (uHat X)) q ((posSemidef_sigmaHatU_iff hcard X).mpr hpsd)
  rw [← gaussianRankingLaw_def, ← hfn, hinner (WithLp.toLp 2 (uHat X)), PiLp.toLp_apply,
    PiLp.toLp_apply, hvar] at hmap
  exact hmap

end CenteredGaussianLaw

/-! ### Ranking-Region Probabilities, Sum-to-One, and Summary Events (Sections 5.4--5.5) -/

section RankingRegionProbabilities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `gaussianRankingLaw X` is always a probability measure. -/
instance isProbabilityMeasure_gaussianRankingLaw (X : Matrix ι ι ℝ) :
    IsProbabilityMeasure (gaussianRankingLaw X) := by
  rw [gaussianRankingLaw_def]; infer_instance

/-- Every ranking-region probability `rankingRegionProb X perm` is nonnegative. -/
theorem rankingRegionProb_nonneg (X : Matrix ι ι ℝ) (perm : Fin (Fintype.card ι) ≃ ι) :
    0 ≤ rankingRegionProb X perm :=
  measureReal_nonneg

/-- Every ranking-region probability `rankingRegionProb X perm` is at most `1`. -/
theorem rankingRegionProb_le_one (X : Matrix ι ι ℝ) (perm : Fin (Fintype.card ι) ≃ ι) :
    rankingRegionProb X perm ≤ 1 := by
  rw [rankingRegionProb_def, Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma sum_rankingRegionProb_finset (X : Matrix ι ι ℝ)
    (s : Finset (Fin (Fintype.card ι) ≃ ι)) :
    ∑ perm ∈ s, rankingRegionProb X perm =
      (gaussianRankingLaw X).real (⋃ perm ∈ s, rankingRegion perm) := by
  have hdisj : Set.PairwiseDisjoint (s : Set (Fin (Fintype.card ι) ≃ ι)) rankingRegion :=
    fun p₁ _ p₂ _ hp ↦ pairwise_disjoint_rankingRegion hp
  have hmeas : ∀ perm ∈ s, MeasurableSet (rankingRegion perm) :=
    fun perm _ ↦ measurableSet_rankingRegion perm
  have hbu := measure_biUnion_finset hdisj hmeas (μ := gaussianRankingLaw X)
  simp only [Measure.real, rankingRegionProb_def, hbu]
  exact (ENNReal.toReal_sum fun perm _ ↦ measure_ne_top _ _).symm

/-- When `(1 - \widehat\rho)\widehat\sigma^2 > 0` and `1 < Fintype.card ι`, each pairwise tie
hyperplane `{v | v i = v j}` (`i ≠ j`) has `gaussianRankingLaw X`-measure zero. -/
theorem measure_eq_coord_eq_zero (hcard : 1 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hpos : 0 < (1 - rhoHat X) * sigmaSqHat X) {i j : ι} (hij : i ≠ j) :
    gaussianRankingLaw X {v : EuclideanSpace ℝ ι | v i = v j} = 0 := by
  have hpre : {v : EuclideanSpace ℝ ι | v i = v j} =
      (fun v : EuclideanSpace ℝ ι ↦ v i - v j) ⁻¹' {(0 : ℝ)} := by ext v; simp [sub_eq_zero]
  have hmeas_sub : Measurable (fun v : EuclideanSpace ℝ ι ↦ v i - v j) := by fun_prop
  rw [hpre, ← Measure.map_apply hmeas_sub (measurableSet_singleton 0),
    map_sub_gaussianRankingLaw hcard hpos.le hij]
  have hv_pos : 0 < ((1 - rhoHat X) * sigmaSqHat X) / (Fintype.card ι : ℝ) :=
    div_pos hpos (Nat.cast_pos.mpr (by omega))
  have hv_ne : (((1 - rhoHat X) * sigmaSqHat X) / (Fintype.card ι : ℝ)).toNNReal ≠ 0 :=
    fun hz ↦ by linarith [Real.toNNReal_eq_zero.mp hz]
  have _ : NullSingletonClass
      (gaussianReal (uHat X i - uHat X j)
        (((1 - rhoHat X) * sigmaSqHat X) / (Fintype.card ι : ℝ)).toNNReal) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv_ne
  exact measure_singleton (0 : ℝ)

/-- When `(1 - \widehat\rho)\widehat\sigma^2 > 0` and `1 < Fintype.card ι`, draws from
`gaussianRankingLaw X` have pairwise distinct coordinates almost surely. -/
theorem ae_injective_gaussianRankingLaw (hcard : 1 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hpos : 0 < (1 - rhoHat X) * sigmaSqHat X) :
    ∀ᵐ (v : EuclideanSpace ℝ ι) ∂gaussianRankingLaw X, Function.Injective v := by
  rw [ae_iff]
  have hset : {v : EuclideanSpace ℝ ι | ¬ Function.Injective v} =
      ⋃ (i : ι) (j : ι) (_ : i ≠ j), {v : EuclideanSpace ℝ ι | v i = v j} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Function.not_injective_iff]
    exact ⟨fun ⟨a, b, heq, hne⟩ ↦ ⟨a, b, hne, heq⟩,
      fun ⟨a, b, hne, heq⟩ ↦ ⟨a, b, heq, hne⟩⟩
  rw [hset]
  exact measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
    measure_iUnion_null fun hij ↦ measure_eq_coord_eq_zero hcard hpos hij

private lemma measureReal_inter_injective_eq (hcard : 1 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hpos : 0 < (1 - rhoHat X) * sigmaSqHat X) (E : Set (EuclideanSpace ℝ ι)) :
    (gaussianRankingLaw X).real E =
      (gaussianRankingLaw X).real (E ∩ {v : EuclideanSpace ℝ ι | Function.Injective v}) := by
  have hae : (E ∩ {v : EuclideanSpace ℝ ι | Function.Injective v}) =ᵐ[gaussianRankingLaw X] E :=
    (ae_injective_gaussianRankingLaw hcard hpos).mono fun _ hv ↦ and_iff_left hv
  simp only [Measure.real, measure_congr hae]

/-- In the non-degenerate Gaussian regime `0 < (1 - \widehat\rho)\widehat\sigma^2` and
`1 < Fintype.card ι`, the probabilities `rankingRegionProb X perm` over all `n!` strict orderings
sum to `1` (`\label{eq:pregioncorr}`). -/
theorem sum_rankingRegionProb_eq_one_of_pos (hcard : 1 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hpos : 0 < (1 - rhoHat X) * sigmaSqHat X) :
    ∑ perm : Fin (Fintype.card ι) ≃ ι, rankingRegionProb X perm = 1 := by
  rw [sum_rankingRegionProb_finset X Finset.univ]
  have huniv : (⋃ perm ∈ (Finset.univ : Finset (Fin (Fintype.card ι) ≃ ι)),
      rankingRegion perm) = ⋃ perm : Fin (Fintype.card ι) ≃ ι, rankingRegion perm := by simp
  rw [huniv, iUnion_rankingRegion_eq]
  have hae : {v : EuclideanSpace ℝ ι | v ∈ centeredEuclideanSubmodule ι ∧ Function.Injective v}
      =ᵐ[gaussianRankingLaw X] Set.univ :=
    ((ae_mem_centeredEuclideanSubmodule_gaussianRankingLaw hcard hpos.le).and
      (ae_injective_gaussianRankingLaw hcard hpos)).mono fun _ hv ↦
        ⟨fun _ ↦ trivial, fun _ ↦ hv⟩
  simp only [Measure.real, measure_congr hae, measure_univ, ENNReal.toReal_one]

/-- In the noiseless limit `(1 - \widehat\rho)\widehat\sigma^2 = 0` with tie-free central scores
`0 < rankingGap (uHat X)`, `gaussianRankingLaw X` is a Dirac point mass at `uHat X`, so the
ranking-region probabilities still sum to `1`. -/
theorem sum_rankingRegionProb_eq_one_of_zero {X : Matrix ι ι ℝ}
    (hzero : (1 - rhoHat X) * sigmaSqHat X = 0) (hgap : 0 < rankingGap (uHat X)) :
    ∑ perm : Fin (Fintype.card ι) ≃ ι, rankingRegionProb X perm = 1 := by
  have hcov0 : sigmaHatU X = 0 := by ext i j; simp [sigmaHatU_apply, hzero]
  have hdirac : gaussianRankingLaw X = Measure.dirac (WithLp.toLp 2 (uHat X)) := by
    rw [gaussianRankingLaw_def, hcov0, TauCeti.Probability.multivariateGaussian_zero_right]
  let p₀ := centralRankingPerm (uHat X)
  have hmem0 : WithLp.toLp 2 (uHat X) ∈ rankingRegion p₀ :=
    mem_rankingRegion_centralRankingPerm_of_rankingGap_pos (sum_uHat_eq_zero X) hgap
  rw [Finset.sum_eq_single p₀]
  · simp [rankingRegionProb_def, hdirac, Measure.real,
      Measure.dirac_apply' _ (measurableSet_rankingRegion p₀), Set.indicator_of_mem hmem0]
  · intro perm _ hne
    have hnot : WithLp.toLp 2 (uHat X) ∉ rankingRegion perm :=
      Set.disjoint_left.mp (pairwise_disjoint_rankingRegion hne.symm) hmem0
    simp [rankingRegionProb_def, hdirac, Measure.real,
      Measure.dirac_apply' _ (measurableSet_rankingRegion perm), Set.indicator_of_notMem hnot]
  · exact fun hnot ↦ (hnot (Finset.mem_univ p₀)).elim

/-- Summary-event decomposition of `topRankedProb X i` as the sum of `rankingRegionProb X perm`
over all strict orderings ranking `i` first. -/
theorem topRankedProb_eq_sum (hcard : 1 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hpos : 0 < (1 - rhoHat X) * sigmaSqHat X) (i : ι) :
    topRankedProb X i =
      ∑ perm : Fin (Fintype.card ι) ≃ ι,
        if perm ⟨0, by omega⟩ = i then rankingRegionProb X perm else 0 := by
  rw [topRankedProb_def, measureReal_inter_injective_eq hcard hpos,
    topRankedEvent_inter_injective (by omega) i, ← Finset.sum_filter,
    sum_rankingRegionProb_finset]
  congr 1; ext v; simp

/-- Summary-event decomposition of `topKProb X k i` as the sum of `rankingRegionProb X perm`
over all strict orderings placing `i` in the top `k` positions. -/
theorem topKProb_eq_sum (hcard : 1 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hpos : 0 < (1 - rhoHat X) * sigmaSqHat X) (k : ℕ) (i : ι) :
    topKProb X k i =
      ∑ perm : Fin (Fintype.card ι) ≃ ι,
        if (perm.symm i : ℕ) < k then rankingRegionProb X perm else 0 := by
  rw [topKProb_def, measureReal_inter_injective_eq hcard hpos, topKEvent_inter_injective k i,
    ← Finset.sum_filter, sum_rankingRegionProb_finset]
  congr 1; ext v; simp

/-- Summary-event decomposition of `pairwisePrecedenceProb X i j` as the sum of
`rankingRegionProb X perm` over all strict orderings ranking `i` ahead of `j`. -/
theorem pairwisePrecedenceProb_eq_sum (hcard : 1 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hpos : 0 < (1 - rhoHat X) * sigmaSqHat X) (i j : ι) :
    pairwisePrecedenceProb X i j =
      ∑ perm : Fin (Fintype.card ι) ≃ ι,
        if perm.symm i < perm.symm j then rankingRegionProb X perm else 0 := by
  rw [pairwisePrecedenceProb_def, measureReal_inter_injective_eq hcard hpos,
    pairwisePrecedenceEvent_inter_injective i j, ← Finset.sum_filter,
    sum_rankingRegionProb_finset]
  congr 1; ext v; simp

/-- Closed-form univariate Gaussian expression for `pairwisePrecedenceProb X i j` (`i ≠ j`) when
`0 ≤ (1 - rhoHat X) * sigmaSqHat X` and `1 < Fintype.card ι`. -/
theorem pairwisePrecedenceProb_eq_gaussianReal_Ioi (hcard : 1 < Fintype.card ι)
    {X : Matrix ι ι ℝ} (hpsd : 0 ≤ (1 - rhoHat X) * sigmaSqHat X) {i j : ι} (hij : i ≠ j) :
    pairwisePrecedenceProb X i j =
      (gaussianReal (uHat X i - uHat X j)
        (((1 - rhoHat X) * sigmaSqHat X) / (Fintype.card ι : ℝ)).toNNReal).real (Set.Ioi 0) := by
  have hae : pairwisePrecedenceEvent i j =ᵐ[gaussianRankingLaw X]
      ((fun v : EuclideanSpace ℝ ι ↦ v i - v j) ⁻¹' Set.Ioi (0 : ℝ)) :=
    (ae_mem_centeredEuclideanSubmodule_gaussianRankingLaw hcard hpsd).mono fun _ hv ↦
      ⟨fun h ↦ sub_pos.mpr h.2, fun h ↦ ⟨hv, sub_pos.mp h⟩⟩
  have hmeas : Measurable (fun v : EuclideanSpace ℝ ι ↦ v i - v j) := by fun_prop
  rw [pairwisePrecedenceProb_def, Measure.real, measure_congr hae,
    ← Measure.map_apply hmeas measurableSet_Ioi, map_sub_gaussianRankingLaw hcard hpsd hij,
    ← Measure.real_def]

end RankingRegionProbabilities

/-! ### Brutal Projection Comparison, Scale Diffusivity, and Simulation Quantities
  (Sections 5.8 and 6.2--6.5) -/

section BrutalDiffusivityAndSimulation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact relationship between the brutal covariance numerator
`(1 - \widehat\rho_\sharp)\widehat\sigma_\sharp^2` and `(1 - \widehat\rho)\widehat\sigma^2`
for `2 < Fintype.card ι`. -/
theorem one_sub_rhoBrutal_mul_sigmaSqBrutal_eq (hcard : 2 < Fintype.card ι)
    (X : Matrix ι ι ℝ) :
    (1 - rhoBrutal X) * sigmaSqBrutal X =
      (1 - rhoHat X) * sigmaSqHat X +
        (4 * (4 - (Fintype.card ι : ℝ)) /
          (3 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) *
          ∑ i : ι, sHat X i ^ 2 := by
  have hbrut_id : (1 - rhoBrutal X) * sigmaSqBrutal X =
      (2 / 3 : ℝ) * IC2 (brutalResidualMatrix X) - (1 / 2 : ℝ) * IR2 (brutalResidualMatrix X) := by
    rw [rhoBrutal_def, sigmaSqBrutal_def]
    by_cases hIC : IC2 (brutalResidualMatrix X) = 0
    · rw [hIC, IR2_eq_zero_of_IC2_eq_zero hcard hIC]; ring
    · field_simp [hIC]; ring
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : n - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
    linarith
  rw [hbrut_id, IC2_brutalResidualMatrix hcard X, IR2_brutalResidualMatrix hcard X,
    one_sub_rhoHat_mul_sigmaSqHat hcard X]
  set sSq : ℝ := ∑ i : ι, sHat X i ^ 2
  change (2 / 3 : ℝ) * (IC2 (residualMatrix X) + (4 / n) * sSq) -
      (1 / 2 : ℝ) * (IR2 (residualMatrix X) + (8 * (n - 2) / (n * (n - 1))) * sSq) =
    ((2 / 3 : ℝ) * IC2 (residualMatrix X) - (1 / 2 : ℝ) * IR2 (residualMatrix X)) +
      (4 * (4 - n) / (3 * n * (n - 1))) * sSq
  field_simp [hn, hn1]
  ring

/-- Ranking-region probability assigned to `rankingRegion perm` by a centered-hyperplane Gaussian
law with mean `u` and projection covariance `centeredProjectionCov ι c`. -/
def calibratedRegionProb (u : EuclideanSpace ℝ ι) (c : ℝ)
    (perm : Fin (Fintype.card ι) ≃ ι) : ℝ :=
  (multivariateGaussian u (centeredProjectionCov ι c)).real (rankingRegion perm)

/-- Definitional unfolding of `calibratedRegionProb`. -/
theorem calibratedRegionProb_def (u : EuclideanSpace ℝ ι) (c : ℝ)
    (perm : Fin (Fintype.card ι) ≃ ι) :
    calibratedRegionProb u c perm =
      (multivariateGaussian u (centeredProjectionCov ι c)).real (rankingRegion perm) := by
  rfl

/-- `rankingRegionProb X perm` is `calibratedRegionProb` at mean `uHat X` and scale
`((1 - rhoHat X) * sigmaSqHat X) / (2 * Fintype.card ι)`. -/
theorem rankingRegionProb_eq_calibratedRegionProb (X : Matrix ι ι ℝ)
    (perm : Fin (Fintype.card ι) ≃ ι) :
    rankingRegionProb X perm =
      calibratedRegionProb (WithLp.toLp 2 (uHat X))
        (((1 - rhoHat X) * sigmaSqHat X) / (2 * (Fintype.card ι : ℝ))) perm := by
  rw [rankingRegionProb_def, gaussianRankingLaw_def, sigmaHatU_def, calibratedRegionProb_def]

private lemma centeredProjectionCov_smul_one (c : ℝ) :
    c • centeredProjectionCov ι 1 = centeredProjectionCov ι c := by
  ext i j; simp [centeredProjectionCov_apply]

private lemma stdCenteredGaussian_eq_map_pi (hcard : 0 < Fintype.card ι) :
    multivariateGaussian (0 : EuclideanSpace ℝ ι) (centeredProjectionCov ι 1) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (fun x : ι → ℝ ↦ (centeredProjectionCov ι 1).toEuclideanLin (WithLp.toLp 2 x)) := by
  let L := centeredProjectionCov ι 1
  have hpi : multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    simpa only [PiLp.zero_apply] using
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ ι)
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) (Matrix.PosSemidef.one (n := ι) (R := ℝ)) L 0
  have hL_prod : L * 1 * L.transpose = L := by
    rw [Matrix.mul_one, (isSymm_centeredProjectionCov ι 1).eq]
    exact centeredProjectionCov_mul_self ι hcard
  simp only [map_zero, add_zero, hL_prod] at haff
  rw [← haff, hpi, Measure.map_map]
  · rfl
  · exact L.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  · exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable

/-- Sections 5.8 and 6.5 diffusivity monotonicity: when `u ∈ rankingRegion perm` and
`1 < Fintype.card ι`, increasing the centered projection covariance scale from `c₁ ≥ 0` to
`c₂ > c₁` strictly decreases the probability of `rankingRegion perm`. -/
theorem calibratedRegionProb_strictAnti_in_scale (hcard : 1 < Fintype.card ι)
    {perm : Fin (Fintype.card ι) ≃ ι} {u : EuclideanSpace ℝ ι} (hu : u ∈ rankingRegion perm)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hlt : c₁ < c₂) :
    calibratedRegionProb u c₂ perm < calibratedRegionProb u c₁ perm := by
  let s₁ : ℝ := √c₁
  let s₂ : ℝ := √c₂
  have hc₂_pos : 0 < c₂ := lt_of_le_of_lt hc₁ hlt
  have hs₁_nonneg : 0 ≤ s₁ := Real.sqrt_nonneg c₁
  have hs₁_lt_s₂ : s₁ < s₂ := Real.sqrt_lt_sqrt hc₁ hlt
  have hs₂_pos : 0 < s₂ := lt_of_le_of_lt hs₁_nonneg hs₁_lt_s₂
  let Z_law : Measure (EuclideanSpace ℝ ι) :=
    multivariateGaussian 0 (centeredProjectionCov ι 1)
  have hpsd1 : (centeredProjectionCov ι 1).PosSemidef :=
    (posSemidef_centeredProjectionCov_iff ι hcard 1).mpr zero_le_one
  have hlaw : ∀ {c : ℝ} (hc : 0 ≤ c),
      multivariateGaussian u (centeredProjectionCov ι c) =
        Z_law.map (fun z ↦ u + √c • z) := by
    intro c hc
    have hm := TauCeti.Probability.map_add_smul_multivariateGaussian 0 hpsd1 u √c
    simp only [smul_zero, add_zero, Real.sq_sqrt hc, centeredProjectionCov_smul_one] at hm
    exact hm.symm
  let S₁ : Set (EuclideanSpace ℝ ι) := (fun z ↦ u + s₁ • z) ⁻¹' rankingRegion perm
  let S₂ : Set (EuclideanSpace ℝ ι) := (fun z ↦ u + s₂ • z) ⁻¹' rankingRegion perm
  have hS₁_meas : MeasurableSet S₁ := (measurableSet_rankingRegion perm).preimage (by fun_prop)
  have hS₂_meas : MeasurableSet S₂ := (measurableSet_rankingRegion perm).preimage (by fun_prop)
  have hp₁ : calibratedRegionProb u c₁ perm = Z_law.real S₁ := by
    rw [calibratedRegionProb_def, hlaw hc₁, Measure.real,
      Measure.map_apply (by fun_prop) (measurableSet_rankingRegion perm), ← Measure.real_def]
  have hp₂ : calibratedRegionProb u c₂ perm = Z_law.real S₂ := by
    rw [calibratedRegionProb_def, hlaw hc₂_pos.le, Measure.real,
      Measure.map_apply (by fun_prop) (measurableSet_rankingRegion perm), ← Measure.real_def]
  have hu_mem := (mem_rankingRegion perm u).mp hu
  have hsub : S₂ ⊆ S₁ := by
    intro z hz
    let α : ℝ := 1 - s₁ / s₂
    let β : ℝ := s₁ / s₂
    have hα_pos : 0 < α := sub_pos.mpr ((div_lt_one hs₂_pos).mpr hs₁_lt_s₂)
    have hβ_nonneg : 0 ≤ β := div_nonneg hs₁_nonneg hs₂_pos.le
    have hcomb : u + s₁ • z = α • u + β • (u + s₂ • z) := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α, β]
      field_simp [hs₂_pos.ne']; ring
    change u + s₁ • z ∈ rankingRegion perm
    rw [hcomb, mem_rankingRegion]
    have hz_mem := (mem_rankingRegion perm (u + s₂ • z)).mp hz
    refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ α hu_mem.1)
      (Submodule.smul_mem _ β hz_mem.1), fun a b hab ↦ ?_⟩
    have h1 : α * u (perm b) < α * u (perm a) := mul_lt_mul_of_pos_left (hu_mem.2 hab) hα_pos
    have h2 : β * (u + s₂ • z) (perm b) ≤ β * (u + s₂ • z) (perm a) :=
      mul_le_mul_of_nonneg_left (hz_mem.2 hab).le hβ_nonneg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
    simp only [Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hgap_pos : Z_law (S₁ \ S₂) ≠ 0 := by
    let f : (ι → ℝ) → EuclideanSpace ℝ ι :=
      fun x ↦ (centeredProjectionCov ι 1).toEuclideanLin (WithLp.toLp 2 x)
    have hf_cont : Continuous f :=
      (centeredProjectionCov ι 1).toEuclideanLin.toContinuousLinearMap.continuous.comp
        (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))
    have hf_apply : ∀ (x : ι → ℝ) (i : ι),
        f x i = x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j := by
      intro x i
      have hmul : (f x).ofLp = centeredProjectionCov ι 1 *ᵥ x := by
        simp [f, Matrix.toLin'_apply]
      have hi := congrFun hmul i
      simp only [mulVec, dotProduct, centeredProjectionCov_apply, one_mul, sub_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hi
      exact hi
    have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf_cent : ∀ x : ι → ℝ, f x ∈ centeredEuclideanSubmodule ι := by
      intro x
      rw [mem_centeredEuclideanSubmodule]
      simp_rw [hf_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn_ne]; ring
    let i₀ : Fin (Fintype.card ι) := ⟨0, by omega⟩
    let i₁ : Fin (Fintype.card ι) := ⟨1, by omega⟩
    have hi₀₁ : i₀ < i₁ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
    let U_open : Set (EuclideanSpace ℝ ι) :=
      (⋂ (a : Fin (Fintype.card ι)) (b : Fin (Fintype.card ι)) (_ : a < b),
        {z : EuclideanSpace ℝ ι | (u + s₁ • z) (perm b) < (u + s₁ • z) (perm a)}) ∩
        {z : EuclideanSpace ℝ ι | (u + s₂ • z) (perm i₀) < (u + s₂ • z) (perm i₁)}
    have hU_isOpen : IsOpen U_open :=
      (isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (by fun_prop))
    have hU_sub : f ⁻¹' U_open ⊆ f ⁻¹' (S₁ \ S₂) := by
      rintro x ⟨hstrict, hflip⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hstrict hflip
      refine ⟨?_, fun hz2 ↦ hflip.not_gt (((mem_rankingRegion perm _).mp hz2).2 hi₀₁)⟩
      change u + s₁ • f x ∈ rankingRegion perm
      rw [mem_rankingRegion]
      exact ⟨Submodule.add_mem _ hu_mem.1 (Submodule.smul_mem _ s₁ (hf_cent x)),
        fun a b hab ↦ hstrict a b hab⟩
    let t : ℝ := ((s₁ + s₂) / 2)⁻¹
    have hs_sum_pos : 0 < s₁ + s₂ := by linarith
    let x₀ : ι → ℝ := fun i ↦ -(t * u i)
    have hfx₀ : f x₀ = -(t • u) := by
      have hu_sum : ∑ j : ι, u j = 0 := (mem_centeredEuclideanSubmodule u).mp hu_mem.1
      have hx₀_sum : ∑ j : ι, x₀ j = 0 := by
        simp only [x₀, Finset.sum_neg_distrib, ← Finset.mul_sum, hu_sum, mul_zero, neg_zero]
      ext i; rw [hf_apply, hx₀_sum, mul_zero, sub_zero]; simp [x₀]
    have hx₀_mem : x₀ ∈ f ⁻¹' U_open := by
      have h1_pos : 0 < 1 - s₁ * t := by
        dsimp only [t]; rw [inv_div]
        have hc1 : 1 - s₁ * (2 / (s₁ + s₂)) = (s₂ - s₁) / (s₁ + s₂) := by
          field_simp [hs_sum_pos.ne']; ring
        rw [hc1]; exact div_pos (sub_pos.mpr hs₁_lt_s₂) hs_sum_pos
      have h2_neg : 1 - s₂ * t < 0 := by
        dsimp only [t]; rw [inv_div]
        have hc2 : 1 - s₂ * (2 / (s₁ + s₂)) = (s₁ - s₂) / (s₁ + s₂) := by
          field_simp [hs_sum_pos.ne']; ring
        rw [hc2]; exact div_neg_of_neg_of_pos (sub_neg.mpr hs₁_lt_s₂) hs_sum_pos
      have hlin : ∀ (s : ℝ) (k : ι), (u + s • -(t • u)) k = (1 - s * t) * u k := fun s k ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro a b hab
        change (u + s₁ • f x₀) (perm b) < (u + s₁ • f x₀) (perm a)
        rw [hfx₀, hlin, hlin]
        exact mul_lt_mul_of_pos_left (hu_mem.2 hab) h1_pos
      · change (u + s₂ • f x₀) (perm i₀) < (u + s₂ • f x₀) (perm i₁)
        rw [hfx₀, hlin, hlin]
        exact mul_lt_mul_of_neg_left (hu_mem.2 hi₀₁) h2_neg
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.isOpen_iff.mp (hU_isOpen.preimage hf_cont) x₀ hx₀_mem
    let B : Set (ι → ℝ) := Set.univ.pi fun i ↦ Set.Ioo (x₀ i - δ) (x₀ i + δ)
    have hB_sub : B ⊆ f ⁻¹' (S₁ \ S₂) := by
      refine Set.Subset.trans (fun x hx ↦ hball ?_) hU_sub
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ_pos]
      intro i
      have hxi := Set.mem_Ioo.mp (hx i (Set.mem_univ i))
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_lt_iff]
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    let μ_pi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    have hZ_eq : Z_law = μ_pi.map f := stdCenteredGaussian_eq_map_pi (by omega)
    rw [hZ_eq, Measure.map_apply hf_cont.measurable (hS₁_meas.diff hS₂_meas)]
    have hB_meas_ne : μ_pi B ≠ 0 := by
      rw [Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.mpr fun i _ hzero_i ↦ ?_
      have hvol0 : volume (Set.Ioo (x₀ i - δ) (x₀ i + δ)) = 0 :=
        ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero_i
      rw [Real.volume_Ioo] at hvol0
      exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < (x₀ i + δ) - (x₀ i - δ))).ne' hvol0
    exact fun hzero_pre ↦ hB_meas_ne (measure_mono_null hB_sub hzero_pre)
  rw [hp₁, hp₂]
  have hunion : S₂ ∪ (S₁ \ S₂) = S₁ := Set.union_sdiff_cancel hsub
  have hmeas_add : Z_law S₁ = Z_law S₂ + Z_law (S₁ \ S₂) := by
    conv_lhs => rw [← hunion]
    exact measure_union disjoint_sdiff_self_right (hS₁_meas.diff hS₂_meas)
  have hreal_add : Z_law.real S₁ = Z_law.real S₂ + Z_law.real (S₁ \ S₂) := by
    simp only [Measure.real, hmeas_add]
    exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
  have hgap_real_pos : 0 < Z_law.real (S₁ \ S₂) :=
    ENNReal.toReal_pos hgap_pos (measure_ne_top _ _)
  linarith

/-- Whenever `\widehat s ≠ 0`, `2 < Fintype.card ι`, and `\widehat u ∈ rankingRegion perm`,
replacing `sigmaSqHat X` by `sigmaSqBrutal X` at any fixed opposite-pair correlation parameter
`ρ < 1` strictly reduces the central ranking-region probability. -/
theorem calibratedRegionProb_brutal_lt_structured (hcard : 2 < Fintype.card ι)
    {X : Matrix ι ι ℝ} {perm : Fin (Fintype.card ι) ≃ ι}
    (hu : WithLp.toLp 2 (uHat X) ∈ rankingRegion perm) (hs : sHat X ≠ 0) {ρ : ℝ} (hρ : ρ < 1) :
    calibratedRegionProb (WithLp.toLp 2 (uHat X))
        (((1 - ρ) * sigmaSqBrutal X) / (2 * (Fintype.card ι : ℝ))) perm <
      calibratedRegionProb (WithLp.toLp 2 (uHat X))
        (((1 - ρ) * sigmaSqHat X) / (2 * (Fintype.card ι : ℝ))) perm := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have h2n : 0 < 2 * (Fintype.card ι : ℝ) :=
    mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega))
  have hc₁ : 0 ≤ ((1 - ρ) * sigmaSqHat X) / (2 * (Fintype.card ι : ℝ)) :=
    div_nonneg (mul_nonneg h1ρ.le (sigmaSqHat_nonneg X)) h2n.le
  have hlt : ((1 - ρ) * sigmaSqHat X) / (2 * (Fintype.card ι : ℝ)) <
      ((1 - ρ) * sigmaSqBrutal X) / (2 * (Fintype.card ι : ℝ)) :=
    div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (sigmaSqHat_lt_sigmaSqBrutal hcard hs) h1ρ) h2n
  exact calibratedRegionProb_strictAnti_in_scale (by omega) hu hc₁ hlt

/-- Section 6.2 equispaced centered latent score vector `u_i = c ((n - 1) / 2 - i)` on `Fin n`
(0-indexed form of `main_19_.tex` line 1270). -/
def equispacedScores (n : ℕ) (c : ℝ) : Fin n → ℝ :=
  fun i ↦ c * (((n : ℝ) - 1) / 2 - (i : ℝ))

/-- Definitional unfolding of `equispacedScores`. -/
theorem equispacedScores_def (n : ℕ) (c : ℝ) :
    equispacedScores n c = fun i : Fin n ↦ c * (((n : ℝ) - 1) / 2 - (i : ℝ)) := by
  rfl

/-- Coordinatewise evaluation of `equispacedScores`. -/
@[simp, grind =]
theorem equispacedScores_apply (n : ℕ) (c : ℝ) (i : Fin n) :
    equispacedScores n c i = c * (((n : ℝ) - 1) / 2 - (i : ℝ)) := by
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `equispacedScores n c` is centered (`\sum_{i=0}^{n-1} u_i = 0`) for every `n : ℕ` and
`c : ℝ`. -/
theorem isCentered_equispacedScores (n : ℕ) (c : ℝ) :
    IsCentered (equispacedScores n c) := by
  rw [isCentered_iff]
  simp only [equispacedScores_apply, ← Finset.mul_sum]
  let f : Fin n → ℝ := fun i ↦ ((n : ℝ) - 1) / 2 - (i : ℝ)
  have hrev : ∀ i : Fin n, f (Fin.revPerm i) = -f i := by
    intro i
    have hval : ((Fin.revPerm i : ℕ) : ℝ) = (n : ℝ) - 1 - (i : ℝ) := by
      have hi : (i : ℕ) + 1 ≤ n := i.isLt
      have hnat : (Fin.revPerm i : ℕ) = n - ((i : ℕ) + 1) := rfl
      rw [hnat, Nat.cast_sub hi]; push_cast; ring
    dsimp only [f]; rw [hval]; ring
  have hsum : ∑ i : Fin n, f i = -∑ i : Fin n, f i := by
    conv_lhs => rw [← Equiv.sum_comp Fin.revPerm f]
    simp_rw [hrev, Finset.sum_neg_distrib]
  have hf0 : ∑ i : Fin n, f i = 0 := by linarith
  rw [hf0, mul_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- For `0 < c`, `equispacedScores n c` is strictly decreasing. -/
theorem strictAnti_equispacedScores {n : ℕ} {c : ℝ} (hc : 0 < c) :
    StrictAnti (equispacedScores n c) := by
  intro a b hab
  simp only [equispacedScores_apply]
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  exact mul_lt_mul_of_pos_left (by linarith) hc

omit [Fintype ι] [DecidableEq ι] in
/-- For `1 < n` and `0 ≤ c`, the ranking gap of `equispacedScores n c` equals `c`. -/
theorem rankingGap_equispacedScores {n : ℕ} (hn : 1 < n) {c : ℝ} (hc : 0 ≤ c) :
    rankingGap (equispacedScores n c) = c := by
  have hanti : Antitone (equispacedScores n c) := fun a b hab ↦ by
    simp only [equispacedScores_apply]
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    exact mul_le_mul_of_nonneg_left (by linarith) hc
  have hcard : 1 < Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  rw [rankingGap_def, dite_eq_left hcard]
  have hdiff : ∀ k : Fin (Fintype.card (Fin n) - 1),
      decreasingScores (equispacedScores n c) ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ -
        decreasingScores (equispacedScores n c) ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = c := by
    intro k
    rw [decreasingScores_of_antitone hanti, decreasingScores_of_antitone hanti]
    simp only [Fin.cast_mk, equispacedScores_apply, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hdiff]
  exact le_antisymm
    (Finset.inf'_le _ (Finset.mem_univ ⟨0, Nat.sub_pos_of_lt hcard⟩))
    (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)

/-- Section 6.4 Shannon entropy `-\sum_{\mathcal R} \widehat{\mathbb P}(\mathcal R)
\log \widehat{\mathbb P}(\mathcal R)` of the estimated ranking-region distribution. -/
def rankingRegionEntropy (X : Matrix ι ι ℝ) : ℝ :=
  ∑ perm : Fin (Fintype.card ι) ≃ ι, Real.negMulLog (rankingRegionProb X perm)

/-- Definitional unfolding of `rankingRegionEntropy`. -/
theorem rankingRegionEntropy_def (X : Matrix ι ι ℝ) :
    rankingRegionEntropy X =
      ∑ perm : Fin (Fintype.card ι) ≃ ι, Real.negMulLog (rankingRegionProb X perm) := by
  rfl

/-- `rankingRegionEntropy X` is always nonnegative. -/
theorem rankingRegionEntropy_nonneg (X : Matrix ι ι ℝ) :
    0 ≤ rankingRegionEntropy X :=
  Finset.sum_nonneg fun perm _ ↦
    Real.negMulLog_nonneg (rankingRegionProb_nonneg X perm) (rankingRegionProb_le_one X perm)

/-- In the noiseless limit `(1 - \widehat\rho)\widehat\sigma^2 = 0`, the ranking-region entropy
vanishes. -/
theorem rankingRegionEntropy_eq_zero_of_zero {X : Matrix ι ι ℝ}
    (hzero : (1 - rhoHat X) * sigmaSqHat X = 0) :
    rankingRegionEntropy X = 0 := by
  have hcov0 : sigmaHatU X = 0 := by ext i j; simp [sigmaHatU_apply, hzero]
  have hdirac : gaussianRankingLaw X = Measure.dirac (WithLp.toLp 2 (uHat X)) := by
    rw [gaussianRankingLaw_def, hcov0, TauCeti.Probability.multivariateGaussian_zero_right]
  rw [rankingRegionEntropy_def]
  refine Finset.sum_eq_zero fun perm _ ↦ ?_
  by_cases hmem : WithLp.toLp 2 (uHat X) ∈ rankingRegion perm
  · simp [rankingRegionProb_def, hdirac, Measure.real,
      Measure.dirac_apply' _ (measurableSet_rankingRegion perm), Set.indicator_of_mem hmem]
  · simp [rankingRegionProb_def, hdirac, Measure.real,
      Measure.dirac_apply' _ (measurableSet_rankingRegion perm), Set.indicator_of_notMem hmem]

omit [Fintype ι] [DecidableEq ι] in
/-- Section 6.4 total variation distance `\frac{1}{2} \sum_a |p(a) - q(a)|` between two discrete
distributions on a finite set `α`. -/
def rankingRegionTVDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |p a - q a|

omit [Fintype ι] [DecidableEq ι] in
/-- Definitional unfolding of `rankingRegionTVDist`. -/
theorem rankingRegionTVDist_def {α : Type*} [Fintype α] (p q : α → ℝ) :
    rankingRegionTVDist p q = (1 / 2 : ℝ) * ∑ a : α, |p a - q a| := by
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Nonnegativity of `rankingRegionTVDist`. -/
theorem rankingRegionTVDist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) :
    0 ≤ rankingRegionTVDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦ abs_nonneg (p a - q a))

omit [Fintype ι] [DecidableEq ι] in
/-- `rankingRegionTVDist p p = 0`. -/
@[simp]
theorem rankingRegionTVDist_self {α : Type*} [Fintype α] (p : α → ℝ) :
    rankingRegionTVDist p p = 0 := by
  simp [rankingRegionTVDist_def]

omit [Fintype ι] [DecidableEq ι] in
/-- Symmetry `rankingRegionTVDist p q = rankingRegionTVDist q p`. -/
theorem rankingRegionTVDist_comm {α : Type*} [Fintype α] (p q : α → ℝ) :
    rankingRegionTVDist p q = rankingRegionTVDist q p := by
  simp only [rankingRegionTVDist_def]
  exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ abs_sub_comm (p a) (q a))

omit [Fintype ι] [DecidableEq ι] in
/-- Triangle inequality for `rankingRegionTVDist`. -/
theorem rankingRegionTVDist_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    rankingRegionTVDist p r ≤ rankingRegionTVDist p q + rankingRegionTVDist q r := by
  simp only [rankingRegionTVDist_def, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ ↦ abs_sub_le (p a) (q a) (r a)) (by norm_num)

omit [Fintype ι] [DecidableEq ι] in
/-- Upper bound `rankingRegionTVDist p q ≤ 1` for discrete probability mass functions. -/
theorem rankingRegionTVDist_le_one {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a : α, 0 ≤ p a) (hq : ∀ a : α, 0 ≤ q a)
    (hsum_p : ∑ a : α, p a = 1) (hsum_q : ∑ a : α, q a = 1) :
    rankingRegionTVDist p q ≤ 1 := by
  rw [rankingRegionTVDist_def]
  have hsum_le : ∑ a : α, |p a - q a| ≤ ∑ a : α, (p a + q a) :=
    Finset.sum_le_sum fun a _ ↦ abs_le.mpr ⟨by linarith [hp a, hq a], by linarith [hp a, hq a]⟩
  rw [Finset.sum_add_distrib, hsum_p, hsum_q] at hsum_le
  linarith

end BrutalDiffusivityAndSimulation

end Papers.arxiv_2604_04588
