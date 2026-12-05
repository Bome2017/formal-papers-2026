module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Richardson, "When Is a Graph a
   Covariance? Bayesian Residual Propagation under Covariance Uncertainty", arXiv:2610.04989,
   https://arxiv.org/abs/2610.04989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Papers.arxiv_2610_04989.PairwiseRegret

/-!
# Propagation Regret Controls Pairwise Ranking Disagreement

This module formalizes the pointwise misordering decomposition, distribution-free Chebyshev
ranking bound, and Gaussian tail ranking bound from Section 2 and Supplement Section S1.4 of
Robert Richardson, *When Is a Graph a Covariance? Bayesian Residual Propagation under Covariance
Uncertainty* (`arXiv:2610.04989v1`), building on `Papers.«arxiv-2610.04989».PairwiseRegret`.

For every constant $t > 0$, pointwise in the draw $\omega$,
$$\#\{\text{misordered}\} \le \#\{(i, j) : g_{ij} < t\} + \#\{(i, j) : |p_{ij}| \ge t\}.$$
Taking expectations yields the distribution-free bound
$$\mathbb{E}\,\#\{\text{misordered}\} \le \mathbb{E}\,\#\{g_{ij} < t\} +
  \frac{|U|\,\mathcal{R}(C)}{t^2},$$
and under joint Gaussianity of $z_S$,
$$\mathbb{E}\,\#\{\text{misordered}\} \le \mathbb{E}\,\#\{g_{ij} < t\} +
  \sum_{i < j} 2\,\Phi(-t / \sigma_{ij}),$$
with each $\sigma_{ij} = 0$ summand taken to be $0$.

## Main declarations

* `postPropScore_sub_eq_add_pairPerturb`, `abs_pairPerturb_ge_oracleScoreGap_of_sign_ne`,
  `card_misordered_le`: pointwise misordering bound for every draw.
* `integral_card_misordered_le_chebyshev`, `measureReal_abs_ge_of_hasLaw_gaussianReal`,
  `hasLaw_pairPerturb_of_hasGaussianLaw`, `hasGaussianLaw_obsResidual_of_toLp`,
  `integral_card_misordered_le_gaussian`: Chebyshev and Gaussian tail ranking bounds (with the
  $\sigma_{ij} = 0$ convention).
* `exists_three_node_gaussian_ranking_witness`: intended-domain non-vacuity witness on three
  vertices.

## Source correspondence

* Section 2 ranking remark (lines 181–190) and Supplement S1.4 (`Regret controls ranking`, lines
  1046–1091) of `arXiv:2610.04989v1`: all definitions and theorems in Sections 1–3.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_04989

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix MatrixOrder NNReal ProbabilityTheory

/-! ### 1. Pointwise Misordering Decomposition -/

section Decomposition

private lemma abs_ge_abs_of_sign_add_ne {d p : ℝ} (hne : Real.sign (d + p) ≠ Real.sign d) :
    |d| ≤ |p| := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · rw [Real.sign_of_neg hd] at hne
    have hnonneg : 0 ≤ d + p := by by_contra hneg; exact hne (Real.sign_of_neg (not_le.mp hneg))
    rw [abs_of_neg hd]; linarith [le_abs_self p]
  · simp
  · rw [Real.sign_of_pos hd] at hne
    have hnonpos : d + p ≤ 0 := by by_contra hpos; exact hne (Real.sign_of_pos (not_le.mp hpos))
    rw [abs_of_pos hd]; linarith [neg_le_abs p]

variable {Ω V : Type*} [Fintype V] [DecidableEq V]

/-- Deterministic gap-difference identity:
$\mu_i(C) - \mu_j(C) = (\mu_i(C^\star) - \mu_j(C^\star)) + p_{ij}$. -/
theorem postPropScore_sub_eq_add_pairPerturb (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ)
    (m r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ) (C : Matrix ↥(Sᶜ) ↥S ℝ) (ω : Ω) (i j : ↥(Sᶜ)) :
    postPropScore m r ε C ω i - postPropScore m r ε C ω j =
      (postPropScore m r ε (optLinearPropMatrix M S σ) ω i -
        postPropScore m r ε (optLinearPropMatrix M S σ) ω j) +
        pairPerturb M S σ r ε C ω i j := by
  simp only [postPropScore_apply, pairPerturb_def]
  have hsum : (∑ a : ↥S, C i a * obsResidual S r ε ω a) -
        ∑ a : ↥S, C j a * obsResidual S r ε ω a =
      ((∑ a : ↥S, optLinearPropMatrix M S σ i a * obsResidual S r ε ω a) -
        ∑ a : ↥S, optLinearPropMatrix M S σ j a * obsResidual S r ε ω a) +
      ∑ a : ↥S, (C i a - optLinearPropMatrix M S σ i a -
        (C j a - optLinearPropMatrix M S σ j a)) * obsResidual S r ε ω a := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  linarith

/-- Any sign disagreement between $\mu_i(C) - \mu_j(C)$ and $\mu_i(C^\star) - \mu_j(C^\star)$
forces $|p_{ij}| \ge g_{ij}$. -/
theorem abs_pairPerturb_ge_oracleScoreGap_of_sign_ne {M : Matrix V V ℝ} {S : Finset V} {σ : ℝ}
    {m r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ} {C : Matrix ↥(Sᶜ) ↥S ℝ} {ω : Ω} {i j : ↥(Sᶜ)}
    (hmis : IsMisorderedScore
      (postPropScore m r ε (optLinearPropMatrix M S σ) ω i)
      (postPropScore m r ε (optLinearPropMatrix M S σ) ω j)
      (postPropScore m r ε C ω i) (postPropScore m r ε C ω j)) :
    oracleScoreGap M S σ m r ε ω i j ≤ |pairPerturb M S σ r ε C ω i j| := by
  rw [isMisorderedScore_iff, postPropScore_sub_eq_add_pairPerturb M S σ m r ε C ω i j] at hmis
  exact abs_ge_abs_of_sign_add_ne hmis

/-- **Pointwise misordering decomposition**: for every $t \in \mathbb{R}$ and every draw $\omega$,
$\#\{\text{misordered}\} \le \#\{(i, j) : g_{ij} < t\} + \#\{(i, j) : |p_{ij}| \ge t\}$. -/
theorem card_misordered_le (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) [LinearOrder ↥(Sᶜ)]
    (m r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ) (C : Matrix ↥(Sᶜ) ↥S ℝ) (ω : Ω) (t : ℝ) :
    (misorderedPairs M S σ m r ε C ω).card ≤
      (smallGapPairs M S σ m r ε ω t).card + (largePerturbPairs M S σ r ε C ω t).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro p hp; rw [Finset.mem_union, mem_smallGapPairs, mem_largePerturbPairs]
  rw [mem_misorderedPairs] at hp
  rcases lt_or_ge (oracleScoreGap M S σ m r ε ω p.1 p.2) t with hlt | hge
  · exact Or.inl ⟨hp.1, hlt⟩
  · exact Or.inr ⟨hp.1, hge.trans (abs_pairPerturb_ge_oracleScoreGap_of_sign_ne hp.2)⟩

end Decomposition

/-! ### 2. Distribution-Free Chebyshev and Gaussian Tail Ranking Bounds -/

section RankingBounds

private lemma measurable_realSign : Measurable Real.sign :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma integrable_indicator_one_of_nullMeasurableSet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {s : Set Ω} (hs : NullMeasurableSet s P) :
    Integrable (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω) P := by
  refine Integrable.of_mem_Icc (0 : ℝ) 1
    ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator₀ hs).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases h : ω ∈ s <;> simp [h]

private lemma integral_indicator_one_of_nullMeasurableSet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {s : Set Ω} (hs : NullMeasurableSet s P) :
    ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real s := by
  have hae : s.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
      (toMeasurable P s).indicator (fun _ ↦ (1 : ℝ)) :=
    indicator_ae_eq_of_ae_eq_set hs.toMeasurable_ae_eq.symm
  rw [integral_congr_ae hae]
  change ∫ ω, (toMeasurable P s).indicator 1 ω ∂P = P.real s
  rw [integral_indicator_one (measurableSet_toMeasurable P s), measureReal_def,
    measure_toMeasurable, ← measureReal_def]

private lemma integrable_card_filter_pairs {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [Fintype V] [DecidableEq V]
    {S : Finset V} [LinearOrder ↥(Sᶜ)] {Q : ↥(Sᶜ) × ↥(Sᶜ) → Ω → Prop}
    (hQ : ∀ p ∈ unrevealedPairs S, NullMeasurableSet {ω | Q p ω} P) :
    Integrable (fun ω ↦
      ((@Finset.filter _ (fun p ↦ Q p ω) (Classical.decPred _) (unrevealedPairs S)).card : ℝ)) P ∧
      ∫ ω, ((@Finset.filter _ (fun p ↦ Q p ω)
          (Classical.decPred _) (unrevealedPairs S)).card : ℝ) ∂P =
        ∑ p ∈ unrevealedPairs S, P.real {ω | Q p ω} := by
  classical
  have hcast :
      (fun ω ↦ ((@Finset.filter _ (fun p ↦ Q p ω) (Classical.decPred _)
          (unrevealedPairs S)).card : ℝ)) =
        fun ω ↦ ∑ p ∈ unrevealedPairs S, ({ω' | Q p ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω; rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [Set.indicator_apply]
  rw [hcast]
  refine ⟨integrable_finsetSum (unrevealedPairs S) fun p hp ↦
      integrable_indicator_one_of_nullMeasurableSet (hQ p hp), ?_⟩
  rw [integral_finsetSum (unrevealedPairs S) fun p hp ↦
    integrable_indicator_one_of_nullMeasurableSet (hQ p hp)]
  exact Finset.sum_congr rfl fun p hp ↦ integral_indicator_one_of_nullMeasurableSet (hQ p hp)

private lemma aestronglyMeasurable_postPropScore {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype V] [DecidableEq V] {S : Finset V}
    {m r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    (hm : ∀ i : ↥(Sᶜ), AEStronglyMeasurable (fun ω ↦ m ω i) P)
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 P) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 P)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (i : ↥(Sᶜ)) :
    AEStronglyMeasurable (fun ω ↦ postPropScore m r ε C ω i) P := by
  simp_rw [postPropScore_apply]
  exact (hm i).add (Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ ↦
    (memLp_obsResidual hr_lp hε_lp a).aestronglyMeasurable.const_mul (C i a))

private lemma integral_card_misordered_le_sum_tail {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [Fintype V] [DecidableEq V]
    {S : Finset V} [LinearOrder ↥(Sᶜ)] {M : Matrix V V ℝ} {σ : ℝ}
    {m r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    (hm : ∀ i : ↥(Sᶜ), AEStronglyMeasurable (fun ω ↦ m ω i) P)
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 P) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 P)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (t : ℝ) :
    ∫ ω, ((misorderedPairs M S σ m r ε C ω).card : ℝ) ∂P ≤
      (∫ ω, ((smallGapPairs M S σ m r ε ω t).card : ℝ) ∂P) +
        ∑ p ∈ unrevealedPairs S, P.real {ω | t ≤ |pairPerturb M S σ r ε C ω p.1 p.2|} := by
  have hmis_nm : ∀ p ∈ unrevealedPairs S, NullMeasurableSet {ω | IsMisorderedScore
      (postPropScore m r ε (optLinearPropMatrix M S σ) ω p.1)
      (postPropScore m r ε (optLinearPropMatrix M S σ) ω p.2)
      (postPropScore m r ε C ω p.1) (postPropScore m r ε C ω p.2)} P := fun p _ ↦ by
    have h1 := (measurable_realSign.comp_aemeasurable
      ((aestronglyMeasurable_postPropScore hm hr_lp hε_lp C p.1).sub
        (aestronglyMeasurable_postPropScore hm hr_lp hε_lp C p.2)).aemeasurable
      ).aestronglyMeasurable
    have h2 := (measurable_realSign.comp_aemeasurable
      ((aestronglyMeasurable_postPropScore hm hr_lp hε_lp (optLinearPropMatrix M S σ) p.1).sub
        (aestronglyMeasurable_postPropScore hm hr_lp hε_lp (optLinearPropMatrix M S σ) p.2)
        ).aemeasurable).aestronglyMeasurable
    exact (h1.nullMeasurableSet_eq_fun h2).compl
  have hgap_nm : ∀ p ∈ unrevealedPairs S,
      NullMeasurableSet {ω | oracleScoreGap M S σ m r ε ω p.1 p.2 < t} P := fun p _ ↦ by
    have hg : AEStronglyMeasurable (fun ω ↦ oracleScoreGap M S σ m r ε ω p.1 p.2) P := by
      simp_rw [oracleScoreGap_def]
      exact continuous_abs.comp_aestronglyMeasurable
        ((aestronglyMeasurable_postPropScore hm hr_lp hε_lp (optLinearPropMatrix M S σ) p.1).sub
          (aestronglyMeasurable_postPropScore hm hr_lp hε_lp (optLinearPropMatrix M S σ) p.2))
    exact hg.aemeasurable.nullMeasurable measurableSet_Iio
  have hpert_nm : ∀ p ∈ unrevealedPairs S,
      NullMeasurableSet {ω | t ≤ |pairPerturb M S σ r ε C ω p.1 p.2|} P := fun p _ ↦
    (continuous_abs.comp_aestronglyMeasurable (memLp_pairPerturb M σ hr_lp hε_lp C p.1 p.2
      ).aestronglyMeasurable).aemeasurable.nullMeasurable measurableSet_Ici
  have hmis_int : Integrable (fun ω ↦ ((misorderedPairs M S σ m r ε C ω).card : ℝ)) P := by
    simpa only [misorderedPairs_def] using (integrable_card_filter_pairs hmis_nm).1
  have hgap_int : Integrable (fun ω ↦ ((smallGapPairs M S σ m r ε ω t).card : ℝ)) P := by
    simpa only [smallGapPairs_def] using (integrable_card_filter_pairs hgap_nm).1
  have hpert_info : Integrable (fun ω ↦ ((largePerturbPairs M S σ r ε C ω t).card : ℝ)) P ∧
      ∫ ω, ((largePerturbPairs M S σ r ε C ω t).card : ℝ) ∂P =
        ∑ p ∈ unrevealedPairs S, P.real {ω | t ≤ |pairPerturb M S σ r ε C ω p.1 p.2|} := by
    simpa only [largePerturbPairs_def] using integrable_card_filter_pairs hpert_nm
  rw [← hpert_info.2, ← integral_add hgap_int hpert_info.1]
  refine integral_mono hmis_int (hgap_int.add hpert_info.1) fun ω ↦ ?_
  exact_mod_cast card_misordered_le M S σ m r ε C ω t

/-- **Distribution-free Chebyshev ranking bound**: under centred square-integrable residuals,
independent zero-mean spherical noise, and $V_S \succ 0$, for every constant $t > 0$,
$\mathbb{E}\,\#\{\text{misordered}\} \le \mathbb{E}\,\#\{g_{ij} < t\} +
|U|\,\mathcal{R}(C)/t^2$. -/
theorem integral_card_misordered_le_chebyshev {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V] [DecidableEq V]
    {S : Finset V} [LinearOrder ↥(Sᶜ)] {m r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ} {σ : ℝ}
    (hm : ∀ i : ↥(Sᶜ), AEStronglyMeasurable (fun ω ↦ m ω i) P)
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 P) (hr_mean : ∀ v, ∫ ω, r ω v ∂P = 0)
    (h_indep : IndepFun r ε P) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 P)
    (hε_mean : ∀ a, ∫ ω, ε ω a ∂P = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂P = if a = b then σ ^ 2 else 0)
    (hVS : (obsDispersionMatrix (residualCovMatrix r P) S σ).PosDef)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ ω, ((misorderedPairs (residualCovMatrix r P) S σ m r ε C ω).card : ℝ) ∂P ≤
      (∫ ω, ((smallGapPairs (residualCovMatrix r P) S σ m r ε ω t).card : ℝ) ∂P) +
        (Fintype.card ↥(Sᶜ) : ℝ) * linearPropRegret (residualCovMatrix r P) S σ C / t ^ 2 := by
  let M := residualCovMatrix r P
  refine (integral_card_misordered_le_sum_tail hm hr_lp hε_lp C t).trans (add_le_add le_rfl ?_)
  have hcheb : ∀ p ∈ unrevealedPairs S, P.real {ω | t ≤ |pairPerturb M S σ r ε C ω p.1 p.2|} ≤
      pairPerturbStdSq M S σ C p.1 p.2 / t ^ 2 := fun p _ ↦ by
    have hX_mean : ∫ ω, pairPerturb M S σ r ε C ω p.1 p.2 ∂P = 0 :=
      integral_pairPerturb_eq_zero M σ hr_lp hr_mean hε_lp hε_mean C p.1 p.2
    have hX_var : Var[fun ω ↦ pairPerturb M S σ r ε C ω p.1 p.2; P] =
        pairPerturbStdSq M S σ C p.1 p.2 :=
      variance_pairPerturb_eq hr_lp hr_mean h_indep hε_lp hε_mean hε_cov C p.1 p.2
    have hmeas := ProbabilityTheory.meas_ge_le_variance_div_sq
      (memLp_pairPerturb M σ hr_lp hε_lp C p.1 p.2) ht
    simp_rw [hX_mean, sub_zero] at hmeas
    rw [hX_var] at hmeas
    exact ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (pairPerturbStdSq_nonneg M S σ C p.1 p.2) (sq_nonneg t)) hmeas
  calc (∑ p ∈ unrevealedPairs S, P.real {ω | t ≤ |pairPerturb M S σ r ε C ω p.1 p.2|})
      ≤ ∑ p ∈ unrevealedPairs S, pairPerturbStdSq M S σ C p.1 p.2 / t ^ 2 :=
        Finset.sum_le_sum hcheb
    _ = (∑ p ∈ unrevealedPairs S, pairPerturbStdSq M S σ C p.1 p.2) / t ^ 2 :=
        (Finset.sum_div _ _ _).symm
    _ ≤ (Fintype.card ↥(Sᶜ) : ℝ) * linearPropRegret M S σ C / t ^ 2 :=
        div_le_div_of_nonneg_right
          (pairPerturbStdSq_sum_le (isSymm_residualCovMatrix r P) hVS C) (sq_nonneg t)

/-- Exact two-sided tail probability of a centred real Gaussian random variable
$X \sim \mathcal{N}(0, v)$ for $t > 0$, including the Dirac boundary $v = 0$. -/
theorem measureReal_abs_ge_of_hasLaw_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    {t : ℝ} (ht : 0 < t) : P.real {ω | t ≤ |X ω|} = gaussianTwoTail t (v : ℝ) := by
  have hpre : {ω | t ≤ |X ω|} = {ω | (fun y : ℝ ↦ y ∈ Set.Iic (-t) ∪ Set.Ici t) (X ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs', or_comm]
  rw [hpre, hX.measureReal_eq (p := fun y : ℝ ↦ y ∈ Set.Iic (-t) ∪ Set.Ici t)
    (measurableSet_Iic.union measurableSet_Ici)]
  change (gaussianReal 0 v).real (Set.Iic (-t) ∪ Set.Ici t) = gaussianTwoTail t (v : ℝ)
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, NNReal.coe_zero, gaussianTwoTail_zero]
    have h0 : (0 : ℝ) ∉ Set.Iic (-t) ∪ Set.Ici t := by
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le]; exact ⟨by linarith, ht⟩
    rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_Iic.union measurableSet_Ici),
      Set.indicator_of_notMem h0]
    simp
  · have hdisj : Disjoint (Set.Iic (-t)) (Set.Ici t) := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Set.mem_Iic] at hx1; simp only [Set.mem_Ici] at hx2; linarith
    rw [measureReal_union hdisj measurableSet_Ici,
      gaussianTwoTail_of_ne_zero t (NNReal.coe_ne_zero.mpr hv)]
    have hleft : (gaussianReal 0 v).real (Set.Iic (-t)) =
        ProbabilityTheory.gaussianQ (t / Real.sqrt (v : ℝ)) := by
      rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv (-t),
        ProbabilityTheory.gaussianQ_eq_cdf_neg, sub_zero, neg_div]
    have hright : (gaussianReal 0 v).real (Set.Ici t) =
        ProbabilityTheory.gaussianQ (t / Real.sqrt (v : ℝ)) := by
      have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal (μ := 0) hv
      have hsing : (gaussianReal 0 v).real {t} = 0 := by simp [measureReal_def]
      have hsplit : Set.Ici t = ({t} : Set ℝ) ∪ Set.Ioi t := by
        ext x; simp [le_iff_eq_or_lt]
      rw [hsplit, measureReal_union (Set.disjoint_singleton_left.mpr (by simp))
          measurableSet_Ioi (measure_ne_top _ _) (measure_ne_top _ _),
        hsing, zero_add,
        TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv t,
        ProbabilityTheory.gaussianQ_eq_cdf_neg, zero_sub, neg_div]
    rw [hleft, hright, two_mul]

/-- Under joint Gaussianity of $z_S$, centred residuals, and independent zero-mean spherical
noise, each pairwise perturbation $p_{ij}$ has law $\mathcal{N}(0, \sigma_{ij}^2)$. -/
theorem hasLaw_pairPerturb_of_hasGaussianLaw {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype V] [DecidableEq V] {S : Finset V}
    {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ} {σ : ℝ}
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 P) (hr_mean : ∀ v, ∫ ω, r ω v ∂P = 0)
    (h_indep : IndepFun r ε P) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 P)
    (hε_mean : ∀ a, ∫ ω, ε ω a ∂P = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂P = if a = b then σ ^ 2 else 0)
    (hz : HasGaussianLaw (obsResidual S r ε) P) (C : Matrix ↥(Sᶜ) ↥S ℝ) (i j : ↥(Sᶜ)) :
    HasLaw (fun ω ↦ pairPerturb (residualCovMatrix r P) S σ r ε C ω i j)
      (gaussianReal 0 (pairPerturbStdSq (residualCovMatrix r P) S σ C i j).toNNReal) P := by
  have : IsProbabilityMeasure P := hz.isProbabilityMeasure
  let M := residualCovMatrix r P
  let L : (↥S → ℝ) →L[ℝ] ℝ := ∑ a : ↥S,
    (C i a - optLinearPropMatrix M S σ i a - (C j a - optLinearPropMatrix M S σ j a)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥S ↦ ℝ) a
  have hp_eq : (fun ω ↦ L (obsResidual S r ε ω)) = fun ω ↦ pairPerturb M S σ r ε C ω i j := by
    ext ω; simp [L, pairPerturb_def, M, mul_comm]
  have hp_gauss : HasGaussianLaw (fun ω ↦ pairPerturb M S σ r ε C ω i j) P := by
    rw [← hp_eq]; exact hz.map_fun L
  refine ⟨hp_gauss.aemeasurable, ?_⟩
  rw [hp_gauss.map_eq_gaussianReal,
    integral_pairPerturb_eq_zero M σ hr_lp hr_mean hε_lp hε_mean C i j,
    variance_pairPerturb_eq hr_lp hr_mean h_indep hε_lp hε_mean hε_cov C i j]

/-- Conversion helper from `WithLp.toLp 2`-valued `HasGaussianLaw` of observed residuals to
`HasGaussianLaw (obsResidual S r ε) P`. -/
theorem hasGaussianLaw_obsResidual_of_toLp {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    (hz : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (obsResidual S r ε ω)) P) :
    HasGaussianLaw (obsResidual S r ε) P :=
  hz.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↥S ↦ ℝ))

/-- **Gaussian tail ranking bound**: when the observed residual vector $z_S$ is jointly Gaussian
under the setting of the propagation identity, for every constant $t > 0$,
$\mathbb{E}\,\#\{\text{misordered}\} \le \mathbb{E}\,\#\{g_{ij} < t\} +
\sum_{i < j} 2\,\Phi(-t / \sigma_{ij})$, with each $\sigma_{ij} = 0$ summand taken to be $0$. -/
theorem integral_card_misordered_le_gaussian {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype V] [DecidableEq V] {S : Finset V} [LinearOrder ↥(Sᶜ)]
    {m r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ} {σ : ℝ}
    (hm : ∀ i : ↥(Sᶜ), AEStronglyMeasurable (fun ω ↦ m ω i) P)
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 P) (hr_mean : ∀ v, ∫ ω, r ω v ∂P = 0)
    (h_indep : IndepFun r ε P) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 P)
    (hε_mean : ∀ a, ∫ ω, ε ω a ∂P = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂P = if a = b then σ ^ 2 else 0)
    (hz : HasGaussianLaw (obsResidual S r ε) P) (C : Matrix ↥(Sᶜ) ↥S ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ ω, ((misorderedPairs (residualCovMatrix r P) S σ m r ε C ω).card : ℝ) ∂P ≤
      (∫ ω, ((smallGapPairs (residualCovMatrix r P) S σ m r ε ω t).card : ℝ) ∂P) +
        ∑ p ∈ unrevealedPairs S,
          gaussianTwoTail t (pairPerturbStdSq (residualCovMatrix r P) S σ C p.1 p.2) := by
  have : IsProbabilityMeasure P := hz.isProbabilityMeasure
  refine (integral_card_misordered_le_sum_tail hm hr_lp hε_lp C t).trans
    (add_le_add le_rfl (le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_)))
  have hlaw := hasLaw_pairPerturb_of_hasGaussianLaw hr_lp hr_mean h_indep hε_lp hε_mean hε_cov hz C
    p.1 p.2
  rw [measureReal_abs_ge_of_hasLaw_gaussianReal hlaw ht,
    Real.coe_toNNReal _ (pairPerturbStdSq_nonneg _ S σ C p.1 p.2)]

end RankingBounds

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness on three vertices (`S = {0}`, `U = {1, 2}`) with jointly Gaussian
centred residuals, independent Gaussian observation noise ($\sigma = 1$), suboptimal linear update
$C = 0 \neq C^\star$, strictly positive $\sigma_{12}^2 = 2 > 0$, strictly positive regret, and
non-vacuous verification of both the Chebyshev and Gaussian ranking bounds. -/
theorem exists_three_node_gaussian_ranking_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (m r : Ω → Fin 3 → ℝ) (ε : Ω → ↥({0} : Finset (Fin 3)) → ℝ)
      (C : Matrix ↥(({0} : Finset (Fin 3))ᶜ) ↥({0} : Finset (Fin 3)) ℝ),
      (∀ i : ↥(({0} : Finset (Fin 3))ᶜ), AEStronglyMeasurable (fun ω ↦ m ω i) P) ∧
      (∀ v, MemLp (fun ω ↦ r ω v) 2 P) ∧ (∀ v, ∫ ω, r ω v ∂P = 0) ∧ IndepFun r ε P ∧
      (∀ a, MemLp (fun ω ↦ ε ω a) 2 P) ∧ (∀ a, ∫ ω, ε ω a ∂P = 0) ∧
      (∀ a b : ↥({0} : Finset (Fin 3)),
        ∫ ω, ε ω a * ε ω b ∂P = if a = b then (1 : ℝ) ^ 2 else 0) ∧
      HasGaussianLaw (obsResidual ({0} : Finset (Fin 3)) r ε) P ∧
      (obsDispersionMatrix (residualCovMatrix r P) ({0} : Finset (Fin 3)) 1).PosDef ∧
      C ≠ optLinearPropMatrix (residualCovMatrix r P) ({0} : Finset (Fin 3)) 1 ∧
      0 < pairPerturbStdSq (residualCovMatrix r P) ({0} : Finset (Fin 3)) 1 C
        ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
      0 < linearPropRegret (residualCovMatrix r P) ({0} : Finset (Fin 3)) 1 C ∧
      (∫ ω, ((misorderedPairs (residualCovMatrix r P) ({0} : Finset (Fin 3)) 1 m r ε C ω).card :
        ℝ) ∂P ≤ (∫ ω, ((smallGapPairs (residualCovMatrix r P) ({0} : Finset (Fin 3)) 1 m r ε ω
          1).card : ℝ) ∂P) + (Fintype.card ↥(({0} : Finset (Fin 3))ᶜ) : ℝ) *
            linearPropRegret (residualCovMatrix r P) ({0} : Finset (Fin 3)) 1 C / (1 : ℝ) ^ 2) ∧
      (∫ ω, ((misorderedPairs (residualCovMatrix r P) ({0} : Finset (Fin 3)) 1 m r ε C ω).card :
        ℝ) ∂P ≤ (∫ ω, ((smallGapPairs (residualCovMatrix r P) ({0} : Finset (Fin 3)) 1 m r ε ω
          1).card : ℝ) ∂P) + ∑ p ∈ unrevealedPairs ({0} : Finset (Fin 3)),
            gaussianTwoTail 1
              (pairPerturbStdSq (residualCovMatrix r P) ({0} : Finset (Fin 3)) 1 C p.1 p.2)) := by
  let S : Finset (Fin 3) := {0}
  let g01 : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℝ × ℝ) := g01.prod g01
  let m : ℝ × ℝ → Fin 3 → ℝ := fun _ i ↦ if i = 1 then 1 else 0
  let r0 : ℝ → Fin 3 → ℝ := fun x i ↦ if i = 2 then -x else x
  let e0 : ℝ → ↥S → ℝ := fun y _ ↦ y
  let r : ℝ × ℝ → Fin 3 → ℝ := fun ω ↦ r0 ω.1
  let ε : ℝ × ℝ → ↥S → ℝ := fun ω ↦ e0 ω.2
  let C : Matrix ↥(Sᶜ) ↥S ℝ := 0
  have hfst_mp : MeasurePreserving Prod.fst P g01 := measurePreserving_fst
  have hsnd_mp : MeasurePreserving Prod.snd P g01 := measurePreserving_snd
  have hid_lp : MemLp (id : ℝ → ℝ) 2 g01 := memLp_id_gaussianReal 2
  have hfst_lp : MemLp (fun ω : ℝ × ℝ ↦ ω.1) 2 P := hid_lp.comp_measurePreserving hfst_mp
  have hsnd_lp : MemLp (fun ω : ℝ × ℝ ↦ ω.2) 2 P := hid_lp.comp_measurePreserving hsnd_mp
  have hint_mp : ∀ (f : ℝ × ℝ → ℝ), MeasurePreserving f P g01 → ∀ (g : ℝ → ℝ),
      Continuous g → ∫ ω, g (f ω) ∂P = ∫ x, g x ∂g01 := fun f hf g hg ↦ by
    rw [← integral_map hf.aemeasurable (hf.map_eq ▸ hg.aestronglyMeasurable), hf.map_eq]
  have hfst_mean : ∫ ω : ℝ × ℝ, ω.1 ∂P = 0 := by
    change ∫ ω : ℝ × ℝ, id ω.1 ∂P = 0
    rw [hint_mp Prod.fst hfst_mp id continuous_id]; exact integral_id_gaussianReal
  have hsnd_mean : ∫ ω : ℝ × ℝ, ω.2 ∂P = 0 := by
    change ∫ ω : ℝ × ℝ, id ω.2 ∂P = 0
    rw [hint_mp Prod.snd hsnd_mp id continuous_id]; exact integral_id_gaussianReal
  have hsq : ∀ (f : ℝ × ℝ → ℝ), MeasurePreserving f P g01 → ∫ ω, f ω * f ω ∂P = 1 := fun f hf ↦ by
    have hvar : Var[id; g01] = 1 := variance_id_gaussianReal
    rw [variance_of_integral_eq_zero measurable_id.aemeasurable integral_id_gaussianReal] at hvar
    have hmul : (fun ω : ℝ × ℝ ↦ f ω * f ω) = fun ω ↦ (f ω) ^ 2 := by ext ω; ring
    rw [hmul, hint_mp f hf (fun x : ℝ ↦ x ^ 2) (continuous_pow 2)]
    change ∫ x : ℝ, (id x) ^ 2 ∂g01 = 1
    exact hvar
  have hfst_sq : ∫ ω : ℝ × ℝ, ω.1 * ω.1 ∂P = 1 := hsq Prod.fst hfst_mp
  have hsnd_sq : ∫ ω : ℝ × ℝ, ω.2 * ω.2 ∂P = (1 : ℝ) ^ 2 := by
    simpa [one_pow] using hsq Prod.snd hsnd_mp
  have hm_meas : ∀ i : ↥(Sᶜ), AEStronglyMeasurable (fun ω ↦ m ω i) P :=
    fun _ ↦ aestronglyMeasurable_const
  have hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 P := fun v ↦ by
    fin_cases v <;> [exact hfst_lp; exact hfst_lp; exact hfst_lp.neg]
  have hr_mean : ∀ v, ∫ ω, r ω v ∂P = 0 := fun v ↦ by
    fin_cases v
    · exact hfst_mean
    · exact hfst_mean
    · change ∫ ω : ℝ × ℝ, -ω.1 ∂P = 0; rw [integral_neg, hfst_mean, neg_zero]
  have hr0_meas : Measurable r0 :=
    measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact measurable_id; exact measurable_id;
      exact measurable_neg]
  have he0_meas : Measurable e0 := measurable_pi_iff.mpr fun _ ↦ measurable_id
  have h_indep : IndepFun r ε P := indepFun_prod hr0_meas he0_meas
  have hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 P := fun _ ↦ hsnd_lp
  have hε_mean : ∀ a, ∫ ω, ε ω a ∂P = 0 := fun _ ↦ hsnd_mean
  have hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂P = if a = b then (1 : ℝ) ^ 2 else 0 := by
    intro a b; rcases Subsingleton.elim a b with rfl; simp [ε, e0, hsnd_sq]
  have hz : HasGaussianLaw (obsResidual S r ε) P := by
    let L : (ℝ × ℝ) →L[ℝ] (↥S → ℝ) := ContinuousLinearMap.pi fun _ : ↥S ↦
      ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
    have hcomp : (fun ω : ℝ × ℝ ↦ L ω) = obsResidual S r ε := by
      ext ω a; have ha : a.1 = 0 := Finset.mem_singleton.mp a.2
      simp [L, obsResidual_apply, r, r0, ε, e0, ha]
    rw [← hcomp]; exact (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun L
  have hVS : (obsDispersionMatrix (residualCovMatrix r P) S 1).PosDef :=
    posDef_obsDispersionMatrix_of_ne_zero (posSemidef_residualCovMatrix hr_lp) S one_ne_zero
  let a₀ : ↥S := ⟨0, Finset.mem_singleton_self 0⟩
  let i₁ : ↥(Sᶜ) := ⟨1, by decide⟩
  let i₂ : ↥(Sᶜ) := ⟨2, by decide⟩
  have hcov00 : residualCovMatrix r P 0 0 = 1 := by
    rw [residualCovMatrix_eq_secondMoment_of_mean_zero hr_mean]; simpa [r, r0] using hfst_sq
  have hcov10 : residualCovMatrix r P 1 0 = 1 := by
    rw [residualCovMatrix_eq_secondMoment_of_mean_zero hr_mean]; simpa [r, r0] using hfst_sq
  have hcov20 : residualCovMatrix r P 2 0 = -1 := by
    rw [residualCovMatrix_eq_secondMoment_of_mean_zero hr_mean]
    simp [r, r0, integral_neg, hfst_sq]
  have hopt1 : optLinearPropMatrix (residualCovMatrix r P) S 1 i₁ a₀ = 1 / 2 := by
    rw [optLinearPropMatrix_singleton_apply, optSingleRevealCoeff_def, hcov10, hcov00]; norm_num
  have hopt2 : optLinearPropMatrix (residualCovMatrix r P) S 1 i₂ a₀ = -1 / 2 := by
    rw [optLinearPropMatrix_singleton_apply, optSingleRevealCoeff_def, hcov20, hcov00]; norm_num
  have hC_ne : C ≠ optLinearPropMatrix (residualCovMatrix r P) S 1 := fun h ↦ by
    have he := congrFun (congrFun h i₁) a₀
    change (0 : Matrix ↥(Sᶜ) ↥S ℝ) i₁ a₀ = _ at he
    rw [Matrix.zero_apply, hopt1] at he; norm_num at he
  have hsig_pos : 0 < pairPerturbStdSq (residualCovMatrix r P) S 1 C i₁ i₂ := by
    rw [pairPerturbStdSq_eq_quadraticForm hVS.posSemidef C i₁ i₂, Fintype.sum_unique,
      Fintype.sum_unique, Subsingleton.elim (default : ↥S) a₀, obsDispersionMatrix_apply,
      ite_eq_left rfl, hcov00, hopt1, hopt2]
    change 0 < ((0 : Matrix ↥(Sᶜ) ↥S ℝ) i₁ a₀ - 1 / 2 -
        ((0 : Matrix ↥(Sᶜ) ↥S ℝ) i₂ a₀ - -1 / 2)) * (1 + 1 ^ 2) *
        ((0 : Matrix ↥(Sᶜ) ↥S ℝ) i₁ a₀ - 1 / 2 - ((0 : Matrix ↥(Sᶜ) ↥S ℝ) i₂ a₀ - -1 / 2))
    simp only [Matrix.zero_apply]; norm_num
  exact ⟨ℝ × ℝ, inferInstance, P, inferInstance, m, r, ε, C,
    hm_meas, hr_lp, hr_mean, h_indep, hε_lp, hε_mean, hε_cov, hz, hVS, hC_ne, hsig_pos,
    linearPropRegret_zero_pos_of_opt_ne_zero (isSymm_residualCovMatrix r P) hVS hC_ne.symm,
    integral_card_misordered_le_chebyshev hm_meas hr_lp hr_mean h_indep
      hε_lp hε_mean hε_cov hVS C zero_lt_one,
    integral_card_misordered_le_gaussian hm_meas hr_lp hr_mean h_indep
      hε_lp hε_mean hε_cov hz C zero_lt_one⟩

end NonVacuity

end Papers.arxiv_2610_04989
