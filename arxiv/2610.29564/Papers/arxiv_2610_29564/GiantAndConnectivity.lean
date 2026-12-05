module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29564.ConnectivityThreshold
public import Papers.arxiv_2610_29564.DetachedComponents
public import Papers.arxiv_2610_29564.GiantFunctionalConvergence
public import Papers.arxiv_2610_29564.PointProcessXi
public import Papers.arxiv_2610_29564.WeakHubsAndComponents

import PaperLib.Probability.ExtremeValue.MaxStability
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Moments.Variance
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Random Giant Component Size and Absence of Sharp Connectivity Threshold

This module formalizes the conditional non-connection probabilities $\hat{p}_i(\mathbf{W})$ to the
$\delta$-core $\mathcal{W}_\delta$, their concentration around
$|\widebar{\mathcal{W}}_\delta^{\mathrm c}| / n$ and $F(\Pi_n)$, convergence in distribution
$|\widebar{\mathcal{W}}_\delta| / n \xrightarrow{d} 1 - \Xi$, Theorem 3
($|\mathcal{C}_{\max}| / n \xrightarrow{d} 1 - \Xi$ and $\mathbb{E}[\Xi] = \xi_\lambda$), and
Theorem 4 ($\mathbb{P}(\mathbb{G}_n(\alpha, \varepsilon_n)\text{ is connected}) \to
1 - e^{-\lambda}$) in the infinite-mean regime $\alpha \in (0, 1)$ under standard Lean axioms.

## Main declarations

- **Conditional non-connection probabilities $\hat{p}_i(\mathbf{W})$ (Definition 3.13)**:
  `Papers.arxiv_2610_29564.condNotWeakHubNeighProb`,
  `Papers.arxiv_2610_29564.condNotWeakHubNeighProb_def`,
  `Papers.arxiv_2610_29564.condNotWeakHubNeighProb_nonneg`,
  `Papers.arxiv_2610_29564.condNotWeakHubNeighProb_le_one`,
  `Papers.arxiv_2610_29564.measurable_condNotWeakHubNeighProb`,
  `Papers.arxiv_2610_29564.condNotWeakHubNeighProb_eq_psiFunctional`,
  `Papers.arxiv_2610_29564.condNotWeakHubNeighProb_fst_eq`.
- **Concentration and weak convergence of $|\widebar{\mathcal{W}}_\delta| / n$ (Lemmas 3.14–3.16)**:
  `tendsto_prob_abs_compl_closedWeakHubs_sub_avg_ge`,
  `tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge_of_tendsto`,
  `tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge_modelLaw_of_tendsto`,
  `tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge`,
  `tendstoInDistribution_compl_closedWeakHubs_div_of_tendsto`,
  `tendstoInDistribution_compl_closedWeakHubs_div`,
  `tendstoInDistribution_card_closedWeakHubs_div_of_tendsto`,
  `tendstoInDistribution_card_closedWeakHubs_div`.
- **Random giant component size (Theorem 3) and no sharp connectivity threshold (Theorem 4)**:
  `integral_xiRV_eq_xiConst_upperIncompleteGamma`,
  `tendstoInDistribution_largestComponentCard_div_of_tendsto`,
  `tendstoInDistribution_largestComponentCard_div`,
  `tendstoInDistribution_largestComponentCard_div_graphLaw`,
  `tendsto_connected_of_rpow_mul_tendsto`,
  `tendsto_connected_infinite_mean`,
  `tendsto_graphLaw_connected_infinite_mean`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 3.4 (`\label{proofgiantsize}`, lines 1522–1652):
  - Definition 3.13 (`\label{hatp}`, lines 1526–1531): `condNotWeakHubNeighProb`,
    `condNotWeakHubNeighProb_def`, `condNotWeakHubNeighProb_nonneg`,
    `condNotWeakHubNeighProb_le_one`, `measurable_condNotWeakHubNeighProb`,
    `condNotWeakHubNeighProb_eq_psiFunctional`, `condNotWeakHubNeighProb_fst_eq`.
  - Lemma 3.14 (`\label{lemmaA}`, lines 1534–1559):
    `tendsto_prob_abs_compl_closedWeakHubs_sub_avg_ge`.
  - Lemma 3.15 (`\label{lemmaB}`, lines 1561–1611):
    `tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge_of_tendsto`,
    `tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge_modelLaw_of_tendsto`,
    `tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge`.
  - Lemma 3.16 (`\label{lemmaginatsize}`, lines 1615–1652):
    `tendstoInDistribution_compl_closedWeakHubs_div_of_tendsto`,
    `tendstoInDistribution_compl_closedWeakHubs_div`,
    `tendstoInDistribution_card_closedWeakHubs_div_of_tendsto`,
    `tendstoInDistribution_card_closedWeakHubs_div`.
- Section 1.2.2 & Section 3.5 (`\label{finallyherethetheorem}`, Theorem 3 `\label{thm:giantsize}`,
  lines 700–711 & 1657–1685):
  `integral_xiRV_eq_xiConst_upperIncompleteGamma`,
  `tendstoInDistribution_largestComponentCard_div_of_tendsto`,
  `tendstoInDistribution_largestComponentCard_div`,
  `tendstoInDistribution_largestComponentCard_div_graphLaw`.
- Section 1.2.2 & Section 4 (`\label{sec:nosharp}`, Theorem 4 `\label{thm:nosharp}`,
  lines 723–728 & 1690–1750):
  `tendsto_connected_of_rpow_mul_tendsto`, `tendsto_connected_infinite_mean`,
  `tendsto_graphLaw_connected_infinite_mean`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Measure ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal Finset ProbabilityTheory Topology

namespace Papers.arxiv_2610_29564

/-! ### 1. Conditional non-connection probabilities $\hat{p}_i(\mathbf{W})$ (Definition 3.13) -/

/-- Conditional probability $\hat{p}_i(\mathbf{W}) = \mathbf{1}(i \notin \mathcal{W}_\delta)
\prod_{j \in \mathcal{W}_\delta} (1 - \min(\varepsilon W_i W_j, 1))$ that vertex $i$ has no edge
to $\mathcal{W}_\delta$ given vertex weights $\mathbf{W}$ (Definition 3.13). -/
def condNotWeakHubNeighProb (n : ℕ) (α δ ε : ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ weakHubsWeight n α δ w then 0
    else ∏ j ∈ weakHubsWeight n α δ w, (1 - (edgeProbUnit ε (w i) (w j) : ℝ))

/-- Definitional unfolding of `condNotWeakHubNeighProb`. -/
theorem condNotWeakHubNeighProb_def (n : ℕ) (α δ ε : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    condNotWeakHubNeighProb n α δ ε w i =
      if i ∈ weakHubsWeight n α δ w then 0
      else ∏ j ∈ weakHubsWeight n α δ w, (1 - (edgeProbUnit ε (w i) (w j) : ℝ)) := rfl

/-- Nonnegativity of `condNotWeakHubNeighProb`. -/
theorem condNotWeakHubNeighProb_nonneg (n : ℕ) (α δ ε : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    0 ≤ condNotWeakHubNeighProb n α δ ε w i := by
  rw [condNotWeakHubNeighProb_def]
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (edgeProbUnit ε (w i) (w j)).2.2

/-- Upper bound `condNotWeakHubNeighProb ≤ 1`. -/
theorem condNotWeakHubNeighProb_le_one (n : ℕ) (α δ ε : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    condNotWeakHubNeighProb n α δ ε w i ≤ 1 := by
  rw [condNotWeakHubNeighProb_def]
  split_ifs
  · exact zero_le_one
  · exact Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (edgeProbUnit ε (w i) (w j)).2.2)
      (fun j _ ↦ sub_le_self 1 (edgeProbUnit ε (w i) (w j)).2.1)

/-- Measurability of `w ↦ condNotWeakHubNeighProb n α δ ε w i`. -/
@[fun_prop]
theorem measurable_condNotWeakHubNeighProb (n : ℕ) (α δ ε : ℝ) (i : Fin n) :
    Measurable (fun w : Fin n → ℝ ↦ condNotWeakHubNeighProb n α δ ε w i) := by
  classical
  have heq : (fun w : Fin n → ℝ ↦ condNotWeakHubNeighProb n α δ ε w i) =
      fun w ↦ if (n : ℝ) ^ ((1 - δ) / α) < w i then 0
        else ∏ j : Fin n, if (n : ℝ) ^ ((1 - δ) / α) < w j then
          1 - (edgeProbUnit ε (w i) (w j) : ℝ) else 1 := by
    ext w
    rw [condNotWeakHubNeighProb_def]
    by_cases hi : i ∈ weakHubsWeight n α δ w
    · have hlt : (n : ℝ) ^ ((1 - δ) / α) < w i := mem_weakHubsWeight_iff.mp hi
      rw [ite_eq_left hi, ite_eq_left hlt]
    · have hlt : ¬ (n : ℝ) ^ ((1 - δ) / α) < w i := fun h ↦ hi (mem_weakHubsWeight_iff.mpr h)
      rw [ite_eq_right hi, ite_eq_right hlt, weakHubsWeight_def, Finset.prod_filter]
  rw [heq]
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
    measurable_const ?_
  refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j)) ?_
    measurable_const
  have hp : Measurable (fun w : Fin n → ℝ ↦ edgeProbUnit ε (w i) (w j)) := by
    change Measurable (Function.uncurry (edgeProbUnit ε) ∘ fun w : Fin n → ℝ ↦ (w i, w j))
    exact (measurable_uncurry_edgeProbUnit ε).comp
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  exact measurable_const.sub hp.subtype_val

/-- For $i \notin \mathcal{W}_\delta(w)$, $\hat{p}_i(w) = \psi_{w_i}(\Pi_n(w))$ (eq. `(1573)`). -/
theorem condNotWeakHubNeighProb_eq_psiFunctional {n : ℕ} {α δ ε : ℝ} (hε : 0 < ε)
    {w : Fin n → ℝ} (hw : ∀ j : Fin n, 0 < w j) {i : Fin n}
    (hi : i ∉ weakHubsWeight n α δ w) :
    condNotWeakHubNeighProb n α δ ε w i =
      psiFunctional (w i) (empiricalHubWeightMeasure n α δ ε w) := by
  rw [condNotWeakHubNeighProb_def, ite_eq_right hi,
    psiFunctional_empiricalHubWeightMeasure hε (hw i) (fun j _ ↦ hw j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [coe_edgeProbUnit_of_nonneg hε.le (hw i).le (hw j).le]
  congr 2; ring

/-- Sample-space identity $\hat{p}_i(\omega.1) = \mathbf{1}(i \notin \mathcal{W}_\delta(\omega))
\psi_{W_i(\omega)}(\Pi_n(\omega))$ for positive vertex weights. -/
theorem condNotWeakHubNeighProb_fst_eq {n : ℕ} {α δ ε : ℝ} (hε : 0 < ε)
    {ω : SampleSpace n} (hw : ∀ j : Fin n, 0 < ω.1 j) (i : Fin n) :
    condNotWeakHubNeighProb n α δ ε ω.1 i =
      if i ∈ weakHubs n α δ ω then 0
      else psiFunctional (ω.1 i) (empiricalHubMeasure n α δ ε ω) := by
  rw [← weakHubsWeight_fst n α δ ω, empiricalHubMeasure_eq_weightMeasure]
  by_cases hi : i ∈ weakHubsWeight n α δ ω.1
  · rw [condNotWeakHubNeighProb_def, ite_eq_left hi, ite_eq_left hi]
  · rw [ite_eq_right hi, condNotWeakHubNeighProb_eq_psiFunctional hε hw hi]

private lemma condNotWeakHubNeighProb_eq_psiFunctional_subset {n : ℕ} {α δ ε : ℝ} (hε : 0 < ε)
    {w : Fin n → ℝ} (hw : ∀ j : Fin n, 0 < w j) {T : Finset (Fin n)}
    (hT : ∀ k ∈ T, k ∉ weakHubsWeight n α δ w) {i : Fin n} (hi : i ∈ T) :
    condNotWeakHubNeighProb n α δ ε w i =
      psiFunctional (w i) (empiricalHubSubsetMeasure n (Finset.univ \ T) α δ ε w) := by
  rw [condNotWeakHubNeighProb_eq_psiFunctional hε hw (hT i hi),
    empiricalHubWeightMeasure_eq_subset_sdiff T α δ ε]
  intro k hkT hgt
  exact hT k hkT (mem_weakHubsWeight_iff.mpr hgt)

/-! ### 2. Conditional variance concentration of $|\widebar{\mathcal{W}}_\delta^{\mathrm c}| / n$
(Lemma 3.14) -/

private lemma sum_sq_eq_sum_diag_add_offDiag {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) ^ 2 =
      (∑ i : Fin n, f i ^ 2) +
        ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, f x.1 * f x.2 := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
      (fun x : Fin n × Fin n ↦ x.1 = x.2)]
  congr 1
  · rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  · congr 1
    ext x
    rw [Finset.mem_filter, Finset.mem_offDiag]
    simp

private noncomputable def notClosedWeakHubInd (n : ℕ) (α δ : ℝ) (w : Fin n → ℝ) (i : Fin n)
    (G : SimpleGraph (Fin n)) : ℝ :=
  if i ∈ closedWeakHubs n α δ (w, G) then 0 else 1

private lemma notClosedWeakHubInd_sq {n : ℕ} {α δ : ℝ} {w : Fin n → ℝ} {i : Fin n}
    {G : SimpleGraph (Fin n)} :
    notClosedWeakHubInd n α δ w i G ^ 2 = notClosedWeakHubInd n α δ w i G := by
  dsimp only [notClosedWeakHubInd]; split_ifs <;> norm_num

private lemma sum_notClosedWeakHubInd_eq_card_compl {n : ℕ} {α δ : ℝ} {w : Fin n → ℝ}
    {G : SimpleGraph (Fin n)} :
    ∑ i : Fin n, notClosedWeakHubInd n α δ w i G =
      ((closedWeakHubs n α δ (w, G))ᶜ.card : ℝ) := by
  classical
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ∉ closedWeakHubs n α δ (w, G)) =
      (closedWeakHubs n α δ (w, G))ᶜ := by ext i; simp
  rw [← hfilt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [notClosedWeakHubInd]
  by_cases hi : i ∈ closedWeakHubs n α δ (w, G) <;> simp [hi]

private lemma integral_notClosedWeakHubInd_graphKernel {n : ℕ} {α δ ε : ℝ}
    {w : Fin n → ℝ} {i : Fin n} :
    ∫ G, notClosedWeakHubInd n α δ w i G ∂graphKernel n ε w =
      condNotWeakHubNeighProb n α δ ε w i := by
  classical
  let W := weakHubsWeight n α δ w
  by_cases hi : i ∈ W
  · have hzero : ∀ G : SimpleGraph (Fin n), notClosedWeakHubInd n α δ w i G = 0 := fun G ↦ by
      dsimp only [notClosedWeakHubInd]
      have hmem : i ∈ closedWeakHubs n α δ (w, G) :=
        mem_closedWeakHubs_iff.mpr (Or.inl (by simpa [W, weakHubsWeight_fst] using hi))
      rw [ite_eq_left hmem]
    simp_rw [hzero]
    rw [integral_zero, condNotWeakHubNeighProb_def, ite_eq_left hi]
  · let B : Finset (Sym2 (Fin n)) := W.image (fun j ↦ s(i, j))
    have hinj : ∀ j₁ ∈ W, ∀ j₂ ∈ W, (s(i, j₁) : Sym2 (Fin n)) = s(i, j₂) → j₁ = j₂ := by
      intro j₁ hj₁ j₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, hj₁i⟩
      · rfl
      · exact (hi (hj₁i ▸ hj₁)).elim
    have hB_nd : ∀ e ∈ B, ¬ e.IsDiag := fun e he ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      exact Sym2.mk_isDiag_iff.not.mpr fun hij ↦ hi (hij ▸ hj)
    have hset : {G : SimpleGraph (Fin n) | i ∉ closedWeakHubs n α δ (w, G)} =
        {G : SimpleGraph (Fin n) | (∀ e ∈ (∅ : Finset (Sym2 (Fin n))), e ∈ G.edgeSet) ∧
          ∀ e ∈ B, e ∉ G.edgeSet} := by
      ext G
      simp only [Set.mem_ofPred_eq, mem_closedWeakHubs_iff, not_or, not_exists,
        not_and, Finset.notMem_empty, IsEmpty.forall_iff, B, Finset.forall_mem_image,
        SimpleGraph.mem_edgeSet]
      refine ⟨fun ⟨_, h⟩ ↦ ⟨fun _ ↦ trivial, fun x hx ↦
          h x (by simpa [W, weakHubsWeight_fst] using hx)⟩,
        fun h ↦ ⟨by simpa [W, weakHubsWeight_fst] using hi,
          fun x hx ↦ h.2 (by simpa [W, weakHubsWeight_fst] using hx)⟩⟩
    have hind : (fun G : SimpleGraph (Fin n) ↦ notClosedWeakHubInd n α δ w i G) =
        ({G : SimpleGraph (Fin n) | i ∉ closedWeakHubs n α δ (w, G)}).indicator
          (1 : SimpleGraph (Fin n) → ℝ) := by
      ext G; dsimp only [notClosedWeakHubInd]
      by_cases h : i ∈ closedWeakHubs n α δ (w, G)
      · simp only [h, ↓reduceIte, Set.mem_ofPred_eq, not_true_eq_false, not_false_eq_true,
          Set.indicator_of_notMem]
      · simp only [h, ↓reduceIte, Set.mem_ofPred_eq, not_false_eq_true, Set.indicator_of_mem,
          Pi.one_apply]
    have hprod_nn : 0 ≤ ∏ e ∈ B,
        ((1 : ℝ) - sym2EdgeProb (edgeProbUnit ε) (edgeProbUnit_symm ε) w e) :=
      Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (unitInterval.le_one _)
    rw [hind, integral_indicator_one (Set.toFinite _).measurableSet, hset, graphKernel_apply,
      measureReal_def, SimpleGraph.inhomogeneousRandomMeasure_cylinder _ (by simp) hB_nd (by simp),
      Finset.prod_empty, one_mul, ENNReal.toReal_ofReal hprod_nn, Finset.prod_image hinj,
      condNotWeakHubNeighProb_def, ite_eq_right hi]
    rfl

private lemma integral_mul_notClosedWeakHubInd_graphKernel {n : ℕ} {α δ ε : ℝ}
    {w : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) :
    ∫ G, notClosedWeakHubInd n α δ w i G * notClosedWeakHubInd n α δ w j G ∂graphKernel n ε w =
      condNotWeakHubNeighProb n α δ ε w i * condNotWeakHubNeighProb n α δ ε w j := by
  classical
  let W := weakHubsWeight n α δ w
  by_cases hi : i ∈ W
  · have hzero : ∀ G : SimpleGraph (Fin n),
        notClosedWeakHubInd n α δ w i G * notClosedWeakHubInd n α δ w j G = 0 := fun G ↦ by
      dsimp only [notClosedWeakHubInd]
      have hmem : i ∈ closedWeakHubs n α δ (w, G) :=
        mem_closedWeakHubs_iff.mpr (Or.inl (by simpa [W, weakHubsWeight_fst] using hi))
      rw [ite_eq_left hmem, zero_mul]
    simp_rw [hzero]
    rw [integral_zero, condNotWeakHubNeighProb_def, ite_eq_left hi, zero_mul]
  · by_cases hj : j ∈ W
    · have hzero : ∀ G : SimpleGraph (Fin n),
          notClosedWeakHubInd n α δ w i G * notClosedWeakHubInd n α δ w j G = 0 := fun G ↦ by
        dsimp only [notClosedWeakHubInd]
        have hmem : j ∈ closedWeakHubs n α δ (w, G) :=
          mem_closedWeakHubs_iff.mpr (Or.inl (by simpa [W, weakHubsWeight_fst] using hj))
        rw [ite_eq_left hmem, mul_zero]
      simp_rw [hzero]
      rw [integral_zero, condNotWeakHubNeighProb_def, condNotWeakHubNeighProb_def,
        ite_eq_left hj, mul_zero]
    · let Bi : Finset (Sym2 (Fin n)) := W.image (fun k ↦ s(i, k))
      let Bj : Finset (Sym2 (Fin n)) := W.image (fun k ↦ s(j, k))
      have hinj_i : ∀ k₁ ∈ W, ∀ k₂ ∈ W, (s(i, k₁) : Sym2 (Fin n)) = s(i, k₂) → k₁ = k₂ := by
        intro k₁ hk₁ k₂ _ h
        rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, hk₁i⟩
        · rfl
        · exact (hi (hk₁i ▸ hk₁)).elim
      have hinj_j : ∀ k₁ ∈ W, ∀ k₂ ∈ W, (s(j, k₁) : Sym2 (Fin n)) = s(j, k₂) → k₁ = k₂ := by
        intro k₁ hk₁ k₂ _ h
        rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, hk₁j⟩
        · rfl
        · exact (hj (hk₁j ▸ hk₁)).elim
      have hdisj : Disjoint Bi Bj := Finset.disjoint_left.mpr fun e hei hej ↦ by
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hei
        obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hej
        rcases Sym2.eq_iff.mp heq with ⟨hji, _⟩ | ⟨_, hk₂i⟩
        · exact hij hji.symm
        · exact hi (hk₂i ▸ hk₂)
      have hB_nd : ∀ e ∈ Bi ∪ Bj, ¬ e.IsDiag := fun e he ↦ by
        rcases Finset.mem_union.mp he with hei | hej
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hei
          exact Sym2.mk_isDiag_iff.not.mpr fun hik ↦ hi (hik ▸ hk)
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hej
          exact Sym2.mk_isDiag_iff.not.mpr fun hjk ↦ hj (hjk ▸ hk)
      have hset : {G : SimpleGraph (Fin n) |
            i ∉ closedWeakHubs n α δ (w, G) ∧ j ∉ closedWeakHubs n α δ (w, G)} =
          {G : SimpleGraph (Fin n) | (∀ e ∈ (∅ : Finset (Sym2 (Fin n))), e ∈ G.edgeSet) ∧
            ∀ e ∈ Bi ∪ Bj, e ∉ G.edgeSet} := by
        ext G
        simp only [Set.mem_ofPred_eq, mem_closedWeakHubs_iff, not_or,
          not_exists, not_and, Finset.notMem_empty, IsEmpty.forall_iff, Finset.mem_union]
        refine ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨fun _ ↦ trivial, fun e he ↦ ?_⟩, fun h ↦ ?_⟩
        · rcases he with hei | hej
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hei
            exact h1 k hk
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hej
            exact h2 k hk
        · refine ⟨⟨hi, fun k hk hadj ↦ ?_⟩, ⟨hj, fun k hk hadj ↦ ?_⟩⟩
          · have hkW : k ∈ W := by simpa [W, weakHubsWeight_fst] using hk
            exact h.2 s(i, k) (Or.inl (Finset.mem_image_of_mem (fun k ↦ s(i, k)) hkW)) hadj
          · have hkW : k ∈ W := by simpa [W, weakHubsWeight_fst] using hk
            exact h.2 s(j, k) (Or.inr (Finset.mem_image_of_mem (fun k ↦ s(j, k)) hkW)) hadj
      have hind : (fun G : SimpleGraph (Fin n) ↦
            notClosedWeakHubInd n α δ w i G * notClosedWeakHubInd n α δ w j G) =
          ({G : SimpleGraph (Fin n) |
            i ∉ closedWeakHubs n α δ (w, G) ∧ j ∉ closedWeakHubs n α δ (w, G)}).indicator
            (1 : SimpleGraph (Fin n) → ℝ) := by
        ext G; dsimp only [notClosedWeakHubInd]
        by_cases h1 : i ∈ closedWeakHubs n α δ (w, G) <;>
          by_cases h2 : j ∈ closedWeakHubs n α δ (w, G)
        · simp only [h1, h2, ↓reduceIte, mul_zero, Set.mem_ofPred_eq, not_true_eq_false, and_self,
            not_false_eq_true, Set.indicator_of_notMem]
        · simp only [h1, h2, ↓reduceIte, zero_mul, Set.mem_ofPred_eq, not_true_eq_false,
            false_and, not_false_eq_true, Set.indicator_of_notMem]
        · simp only [h1, h2, ↓reduceIte, mul_zero, Set.mem_ofPred_eq, not_false_eq_true,
            not_true_eq_false, and_false, Set.indicator_of_notMem]
        · simp only [h1, h2, ↓reduceIte, mul_one, Set.mem_ofPred_eq, not_false_eq_true, and_self,
            Set.indicator_of_mem, Pi.one_apply]
      rw [hind, integral_indicator_one (Set.toFinite _).measurableSet, hset, graphKernel_apply,
        measureReal_def,
        SimpleGraph.inhomogeneousRandomMeasure_cylinder _ (by simp) hB_nd (by simp),
        Finset.prod_empty, one_mul,
        ENNReal.toReal_ofReal
          (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (sym2EdgeProb _ _ w e).2.2),
        Finset.prod_union hdisj, Finset.prod_image hinj_i, Finset.prod_image hinj_j,
        condNotWeakHubNeighProb_def, condNotWeakHubNeighProb_def, ite_eq_right hi, ite_eq_right hj]
      rfl

private lemma integrable_finset_sum_of_integrable {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_of_integrable {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_of_integrable s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma cond_sq_diff_compl_closedWeakHubs_le {n : ℕ} (hn : 1 ≤ n) (α δ ε : ℝ)
    (w : Fin n → ℝ) :
    (∫ G, ((((closedWeakHubs n α δ (w, G))ᶜ.card : ℝ) / (n : ℝ)) -
        ((∑ i : Fin n, condNotWeakHubNeighProb n α δ ε w i) / (n : ℝ))) ^ 2
      ∂graphKernel n ε w) ≤ 1 / (n : ℝ) := by
  let p := condNotWeakHubNeighProb n α δ ε w
  let Y : Fin n → SimpleGraph (Fin n) → ℝ := notClosedWeakHubInd n α δ w
  have hint_fn (f : SimpleGraph (Fin n) → ℝ) : Integrable f (graphKernel n ε w) :=
    Integrable.of_finite
  have hrewrite : ∀ G : SimpleGraph (Fin n),
      ((((closedWeakHubs n α δ (w, G))ᶜ.card : ℝ) / (n : ℝ)) -
        ((∑ i : Fin n, p i) / (n : ℝ))) ^ 2 =
      ((1 : ℝ) / (n : ℝ) ^ 2) *
        ((∑ i : Fin n, (Y i G - p i)) ^ 2) := fun G ↦ by
    rw [← sum_notClosedWeakHubInd_eq_card_compl]
    change (((∑ i : Fin n, Y i G) / (n : ℝ)) - ((∑ i : Fin n, p i) / (n : ℝ))) ^ 2 = _
    rw [← sub_div, ← Finset.sum_sub_distrib, div_pow]
    ring
  have hexpand : ∀ G : SimpleGraph (Fin n),
      (∑ i : Fin n, (Y i G - p i)) ^ 2 =
        (∑ i : Fin n, (Y i G - 2 * p i * Y i G + p i ^ 2)) +
          ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag,
            (Y x.1 G * Y x.2 G - p x.1 * Y x.2 G - p x.2 * Y x.1 G + p x.1 * p x.2) := fun G ↦ by
    rw [sum_sq_eq_sum_diag_add_offDiag]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun x _ ↦ ?_)
    · have hsq : Y i G * Y i G = Y i G := by simpa [sq] using notClosedWeakHubInd_sq
      calc (Y i G - p i) ^ 2
          = Y i G * Y i G - 2 * p i * Y i G + p i ^ 2 := by ring
        _ = Y i G - 2 * p i * Y i G + p i ^ 2 := by rw [hsq]
    · ring
  have htot : ∀ G : SimpleGraph (Fin n),
      ((((closedWeakHubs n α δ (w, G))ᶜ.card : ℝ) / (n : ℝ)) -
        ((∑ i : Fin n, condNotWeakHubNeighProb n α δ ε w i) / (n : ℝ))) ^ 2 =
      ((1 : ℝ) / (n : ℝ) ^ 2) *
        ((∑ i : Fin n, (Y i G - 2 * p i * Y i G + p i ^ 2)) +
          ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag,
            (Y x.1 G * Y x.2 G - p x.1 * Y x.2 G - p x.2 * Y x.1 G + p x.1 * p x.2)) := fun G ↦
    (hrewrite G).trans (congrArg _ (hexpand G))
  simp_rw [htot]
  have hdiag_eval : ∀ i : Fin n,
      (∫ G, (Y i G - 2 * p i * Y i G + p i ^ 2) ∂graphKernel n ε w) = p i * (1 - p i) := fun i ↦ by
    have h1 := integral_sub (hint_fn (Y i)) (hint_fn (fun G ↦ 2 * p i * Y i G))
    have h2 := integral_add ((hint_fn (Y i)).sub (hint_fn (fun G ↦ 2 * p i * Y i G)))
      (hint_fn (fun _ ↦ p i ^ 2))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [h2, h1, integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_notClosedWeakHubInd_graphKernel]
    change p i - 2 * p i * p i + p i ^ 2 = p i * (1 - p i)
    ring
  have hoff_eval : ∀ x ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (∫ G, (Y x.1 G * Y x.2 G - p x.1 * Y x.2 G - p x.2 * Y x.1 G + p x.1 * p x.2)
        ∂graphKernel n ε w) = 0 := fun x hx ↦ by
    have hne : x.1 ≠ x.2 := (Finset.mem_offDiag.mp hx).2.2
    have h1 := integral_sub (hint_fn (fun G ↦ Y x.1 G * Y x.2 G))
      (hint_fn (fun G ↦ p x.1 * Y x.2 G))
    have h2 := integral_sub
      ((hint_fn (fun G ↦ Y x.1 G * Y x.2 G)).sub (hint_fn (fun G ↦ p x.1 * Y x.2 G)))
      (hint_fn (fun G ↦ p x.2 * Y x.1 G))
    have h3 := integral_add
      (((hint_fn (fun G ↦ Y x.1 G * Y x.2 G)).sub (hint_fn (fun G ↦ p x.1 * Y x.2 G))).sub
        (hint_fn (fun G ↦ p x.2 * Y x.1 G)))
      (hint_fn (fun _ ↦ p x.1 * p x.2))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
    rw [h3, h2, h1, integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_mul_notClosedWeakHubInd_graphKernel hne,
      integral_notClosedWeakHubInd_graphKernel, integral_notClosedWeakHubInd_graphKernel]
    change p x.1 * p x.2 - p x.1 * p x.2 - p x.2 * p x.1 + p x.1 * p x.2 = 0
    ring
  rw [integral_const_mul,
    integral_add (hint_fn _) (hint_fn _),
    integral_finset_sum_of_integrable _ _ (fun i _ ↦ hint_fn _),
    integral_finset_sum_of_integrable _ _ (fun x _ ↦ hint_fn _),
    Finset.sum_congr rfl (fun i _ ↦ hdiag_eval i),
    Finset.sum_eq_zero hoff_eval, add_zero]
  have hsum_le : ∑ i : Fin n, p i * (1 - p i) ≤ (n : ℝ) := by
    calc ∑ i : Fin n, p i * (1 - p i)
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [condNotWeakHubNeighProb_nonneg n α δ ε w i,
            condNotWeakHubNeighProb_le_one n α δ ε w i]
      _ = (n : ℝ) := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, p i * (1 - p i)
      ≤ (1 / (n : ℝ) ^ 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']

private lemma integrable_of_bound_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f μ :=
  Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf x).1]; exact (hf x).2)

private lemma unit_mul_le_one {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : a * b ≤ 1 := by
  nlinarith

private lemma measureReal_abs_ge_le_integral_sq_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : Ω → ℝ} (hm : Measurable d)
    (hd : ∀ x, 0 ≤ d x ^ 2 ∧ d x ^ 2 ≤ 1) {η : ℝ} (hη : 0 < η) :
    μ.real {x | η ≤ |d x|} ≤ (∫ x, d x ^ 2 ∂μ) / η ^ 2 := by
  have hint := integrable_of_bound_one μ (hm.pow_const 2) hd
  have hsub : {x | η ≤ |d x|} ⊆ {x | η ^ 2 ≤ d x ^ 2} := fun x hx ↦
    (sq_le_sq₀ hη.le (abs_nonneg _)).mpr hx |>.trans_eq (sq_abs _)
  exact (measureReal_mono hsub).trans ((le_div_iff₀' (sq_pos_of_pos hη)).mpr
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint (η ^ 2)))

/-- **Lemma 3.14**: For any $\alpha, \delta \in \mathbb{R}$, sequence
$\varepsilon : \mathbb{N} \to \mathbb{R}$, and $\eta > 0$,
$\mathbb{P}(||\widebar{\mathcal{W}}_\delta^{\mathrm c}| / n -
\frac{1}{n}\sum_{i=1}^n \hat{p}_i(\mathbf{W})| \ge \eta) \to 0$. -/
theorem tendsto_prob_abs_compl_closedWeakHubs_sub_avg_ge (α δ : ℝ)
    (ε : ℕ → ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real
        {ω : SampleSpace n | η ≤
          |(((closedWeakHubs n α δ ω)ᶜ.card : ℝ) / (n : ℝ)) -
            ((∑ i : Fin n, condNotWeakHubNeighProb n α δ (ε n) ω.1 i) / (n : ℝ))|})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * η ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hη))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  let d : SampleSpace n → ℝ := fun ω ↦
    (((closedWeakHubs n α δ ω)ᶜ.card : ℝ) / (n : ℝ)) -
      ((∑ i : Fin n, condNotWeakHubNeighProb n α δ (ε n) ω.1 i) / (n : ℝ))
  have hm_compl : Measurable (fun ω : SampleSpace n ↦ ((closedWeakHubs n α δ ω)ᶜ.card : ℝ)) := by
    have hcard : (fun ω : SampleSpace n ↦ ((closedWeakHubs n α δ ω)ᶜ.card : ℝ)) =
        fun ω ↦ (n : ℝ) - ((closedWeakHubs n α δ ω).card : ℝ) := by
      ext ω
      rw [Finset.card_compl, Fintype.card_fin,
        Nat.cast_sub (by simpa using (closedWeakHubs n α δ ω).card_le_univ)]
    rw [hcard]
    exact measurable_const.sub
      ((Measurable.of_discrete (f := Nat.cast)).comp (measurable_card_closedWeakHubs n α δ))
  have hm_d : Measurable d := (hm_compl.div_const _).sub
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_condNotWeakHubNeighProb n α δ (ε n) i).div_const _).comp measurable_fst)
  have hd_sq : ∀ ω : SampleSpace n, 0 ≤ d ω ^ 2 ∧ d ω ^ 2 ≤ 1 := fun ω ↦ by
    refine ⟨sq_nonneg _, ?_⟩
    have h1 : 0 ≤ (((closedWeakHubs n α δ ω)ᶜ.card : ℝ) / (n : ℝ)) ∧
        (((closedWeakHubs n α δ ω)ᶜ.card : ℝ) / (n : ℝ)) ≤ 1 :=
      ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hn)).mpr
        (by exact_mod_cast (by simpa using (closedWeakHubs n α δ ω)ᶜ.card_le_univ :
          (closedWeakHubs n α δ ω)ᶜ.card ≤ n))⟩
    have h2 : 0 ≤ ((∑ i : Fin n, condNotWeakHubNeighProb n α δ (ε n) ω.1 i) / (n : ℝ)) ∧
        ((∑ i : Fin n, condNotWeakHubNeighProb n α δ (ε n) ω.1 i) / (n : ℝ)) ≤ 1 :=
      ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦
          condNotWeakHubNeighProb_nonneg n α δ (ε n) ω.1 i) (Nat.cast_nonneg n),
        (div_le_one (Nat.cast_pos.mpr hn)).mpr
          ((Finset.sum_le_sum fun i _ ↦ condNotWeakHubNeighProb_le_one n α δ (ε n) ω.1 i).trans_eq
            (by simp))⟩
    have hd1 : -1 ≤ d ω ∧ d ω ≤ 1 := ⟨by linarith, by linarith⟩
    nlinarith
  have hint_bound : ∫ ω, d ω ^ 2 ∂modelLaw n α (ε n) ≤ 1 / (n : ℝ) := by
    rw [integral_modelLaw n α (ε n) (integrable_of_bound_one _ (hm_d.pow_const 2) hd_sq)]
    have hinner_int := integrable_of_bound_one (weightLaw n α)
      ((hm_d.pow_const 2).stronglyMeasurable.integral_kernel_prod_right.measurable) fun w ↦
        ⟨integral_nonneg fun _ ↦ sq_nonneg _,
          (integral_mono (μ := graphKernel n (ε n) w) Integrable.of_finite (integrable_const 1)
            fun G ↦ (hd_sq (w, G)).2).trans_eq (by simp)⟩
    exact (integral_mono hinner_int (integrable_const _) fun w ↦
      cond_sq_diff_compl_closedWeakHubs_le hn α δ (ε n) w).trans_eq (by simp)
  exact (measureReal_abs_ge_le_integral_sq_div _ hm_d hd_sq hη).trans
    ((div_le_div_of_nonneg_right hint_bound (sq_nonneg η)).trans_eq (div_div 1 (n : ℝ) (η ^ 2)))

/-! ### 3. $L^2$ concentration of $\frac{1}{n}\sum_{i=1}^n \hat{p}_i(\mathbf{W}) - F(\Pi_n)$
(Lemma 3.15) -/

private lemma weakHubsWeight_comp_perm {n : ℕ} (α δ : ℝ) (τ : Equiv.Perm (Fin n))
    (w : Fin n → ℝ) (i : Fin n) :
    i ∈ weakHubsWeight n α δ (w ∘ τ) ↔ τ i ∈ weakHubsWeight n α δ w := by
  simp [mem_weakHubsWeight_iff]

private lemma condNotWeakHubNeighProb_comp_perm {n : ℕ} (α δ ε : ℝ) (τ : Equiv.Perm (Fin n))
    (w : Fin n → ℝ) (i : Fin n) :
    condNotWeakHubNeighProb n α δ ε (w ∘ τ) i = condNotWeakHubNeighProb n α δ ε w (τ i) := by
  rw [condNotWeakHubNeighProb_def, condNotWeakHubNeighProb_def]
  by_cases hi : i ∈ weakHubsWeight n α δ (w ∘ τ)
  · have hτi : τ i ∈ weakHubsWeight n α δ w := (weakHubsWeight_comp_perm α δ τ w i).mp hi
    rw [ite_eq_left hi, ite_eq_left hτi]
  · have hτi : τ i ∉ weakHubsWeight n α δ w :=
      fun h ↦ hi ((weakHubsWeight_comp_perm α δ τ w i).mpr h)
    rw [ite_eq_right hi, ite_eq_right hτi]
    refine Finset.prod_bij (fun j _ ↦ τ j)
      (fun j hj ↦ (weakHubsWeight_comp_perm α δ τ w j).mp hj)
      (fun _ _ _ _ h ↦ τ.injective h)
      (fun k hk ↦ ⟨τ.symm k, (weakHubsWeight_comp_perm α δ τ w (τ.symm k)).mpr (by simpa using hk),
        by simp⟩)
      (fun _ _ ↦ rfl)

private lemma empiricalHubWeightMeasure_comp_perm {n : ℕ} (α δ ε : ℝ) (τ : Equiv.Perm (Fin n))
    (w : Fin n → ℝ) :
    empiricalHubWeightMeasure n α δ ε (w ∘ τ) = empiricalHubWeightMeasure n α δ ε w := by
  rw [empiricalHubWeightMeasure_def, empiricalHubWeightMeasure_def]
  refine Finset.sum_bij (fun j _ ↦ τ j)
    (fun j hj ↦ (weakHubsWeight_comp_perm α δ τ w j).mp hj)
    (fun _ _ _ _ h ↦ τ.injective h)
    (fun k hk ↦ ⟨τ.symm k, (weakHubsWeight_comp_perm α δ τ w (τ.symm k)).mpr (by simpa using hk),
      by simp⟩)
    (fun _ _ ↦ rfl)

private lemma integral_comp_perm_weightLaw {n : ℕ} (α : ℝ) (τ : Equiv.Perm (Fin n))
    (g : (Fin n → ℝ) → ℝ) :
    (∫ w, g (w ∘ τ) ∂weightLaw n α) = ∫ w, g w ∂weightLaw n α := by
  have mp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ.symm)
      (weightLaw n α) (weightLaw n α) := by
    simpa [weightLaw_def] using measurePreserving_piCongrLeft
      (α := fun _ : Fin n ↦ ℝ) (fun _ : Fin n ↦ paretoLaw α) τ.symm
  rw [← mp.integral_comp' g]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ.symm) w = w ∘ τ := by
    ext j; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
  dsimp only; rw [hfun]

private lemma integral_sq_avg_sub_giantComp_expand {n : ℕ} (hn : 2 ≤ n) (α δ ε : ℝ) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let p := condNotWeakHubNeighProb n α δ ε
    let F : (Fin n → ℝ) → ℝ := fun w ↦
      giantCompFunctional α (empiricalHubWeightMeasure n α δ ε w)
    (∫ w, (((∑ i : Fin n, p w i) / (n : ℝ)) - F w) ^ 2 ∂weightLaw n α) =
      (1 / (n : ℝ)) * (∫ w, p w i₀ ^ 2 ∂weightLaw n α) +
        (((n : ℝ) - 1) / (n : ℝ)) * (∫ w, p w i₀ * p w i₁ ∂weightLaw n α) -
        2 * (∫ w, p w i₀ * F w ∂weightLaw n α) +
        (∫ w, F w ^ 2 ∂weightLaw n α) := by
  intro i₀ i₁ p F
  have hm_p (i : Fin n) : Measurable (fun w : Fin n → ℝ ↦ p w i) :=
    measurable_condNotWeakHubNeighProb n α δ ε i
  have hm_F : Measurable F :=
    (measurable_giantCompFunctional α).comp (measurable_empiricalHubWeightMeasure n α δ ε)
  have hb_p (i : Fin n) (w : Fin n → ℝ) : 0 ≤ p w i ∧ p w i ≤ 1 :=
    ⟨condNotWeakHubNeighProb_nonneg n α δ ε w i, condNotWeakHubNeighProb_le_one n α δ ε w i⟩
  have hb_F (w : Fin n → ℝ) : 0 ≤ F w ∧ F w ≤ 1 :=
    giantCompFunctional_bounds α (empiricalHubWeightMeasure n α δ ε w)
  have hexp : ∀ w : Fin n → ℝ,
      (((∑ i : Fin n, p w i) / (n : ℝ)) - F w) ^ 2 =
        ((1 / (n : ℝ) ^ 2) * (∑ i : Fin n, p w i ^ 2) +
          (1 / (n : ℝ) ^ 2) * (∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, p w x.1 * p w x.2) -
          (2 / (n : ℝ)) * (∑ i : Fin n, p w i * F w)) + F w ^ 2 := fun w ↦ by
    calc (((∑ i : Fin n, p w i) / (n : ℝ)) - F w) ^ 2
        = ((∑ i : Fin n, p w i) ^ 2) / (n : ℝ) ^ 2 -
            (2 / (n : ℝ)) * ((∑ i : Fin n, p w i) * F w) + F w ^ 2 := by ring
      _ = (1 / (n : ℝ) ^ 2) * ((∑ i : Fin n, p w i ^ 2) +
            ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, p w x.1 * p w x.2) -
            (2 / (n : ℝ)) * (∑ i : Fin n, p w i * F w) + F w ^ 2 := by
          rw [sum_sq_eq_sum_diag_add_offDiag, Finset.sum_mul]; ring
      _ = _ := by ring
  simp_rw [hexp]
  have hf1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun w : Fin n → ℝ ↦ p w i ^ 2) (weightLaw n α) := fun i _ ↦
    integrable_of_bound_one _ ((hm_p i).pow_const 2) fun w ↦
      ⟨sq_nonneg _, pow_le_one₀ (hb_p i w).1 (hb_p i w).2⟩
  have hf2 : ∀ x ∈ (Finset.univ : Finset (Fin n)).offDiag,
      Integrable (fun w : Fin n → ℝ ↦ p w x.1 * p w x.2) (weightLaw n α) := fun x _ ↦
    integrable_of_bound_one _ ((hm_p x.1).mul (hm_p x.2)) fun w ↦
      ⟨mul_nonneg (hb_p x.1 w).1 (hb_p x.2 w).1,
        unit_mul_le_one (hb_p x.1 w) (hb_p x.2 w)⟩
  have hf3 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun w : Fin n → ℝ ↦ p w i * F w) (weightLaw n α) := fun i _ ↦
    integrable_of_bound_one _ ((hm_p i).mul hm_F) fun w ↦
      ⟨mul_nonneg (hb_p i w).1 (hb_F w).1,
        unit_mul_le_one (hb_p i w) (hb_F w)⟩
  have hint_t1 := (integrable_finset_sum_of_integrable _ _ hf1).const_mul (1 / (n : ℝ) ^ 2)
  have hint_t2 := (integrable_finset_sum_of_integrable _ _ hf2).const_mul (1 / (n : ℝ) ^ 2)
  have hint_t3 := (integrable_finset_sum_of_integrable _ _ hf3).const_mul (2 / (n : ℝ))
  have hint_t4 : Integrable (fun w : Fin n → ℝ ↦ F w ^ 2) (weightLaw n α) :=
    integrable_of_bound_one _ (hm_F.pow_const 2) fun w ↦
      ⟨sq_nonneg _, pow_le_one₀ (hb_F w).1 (hb_F w).2⟩
  have hint_12 : Integrable (fun w : Fin n → ℝ ↦
      (1 / (n : ℝ) ^ 2) * (∑ i : Fin n, p w i ^ 2) +
        (1 / (n : ℝ) ^ 2) * (∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, p w x.1 * p w x.2))
      (weightLaw n α) := hint_t1.add hint_t2
  have hint_123 : Integrable (fun w : Fin n → ℝ ↦
      (1 / (n : ℝ) ^ 2) * (∑ i : Fin n, p w i ^ 2) +
        (1 / (n : ℝ) ^ 2) * (∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, p w x.1 * p w x.2) -
        (2 / (n : ℝ)) * (∑ i : Fin n, p w i * F w))
      (weightLaw n α) := hint_12.sub hint_t3
  rw [integral_add hint_123 hint_t4, integral_sub hint_12 hint_t3, integral_add hint_t1 hint_t2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finset_sum_of_integrable Finset.univ (fun i w ↦ p w i ^ 2) hf1,
    integral_finset_sum_of_integrable (Finset.univ : Finset (Fin n)).offDiag
      (fun x w ↦ p w x.1 * p w x.2) hf2,
    integral_finset_sum_of_integrable Finset.univ (fun i w ↦ p w i * F w) hf3]
  have hsym_sq (i : Fin n) :
      (∫ w, p w i ^ 2 ∂weightLaw n α) = ∫ w, p w i₀ ^ 2 ∂weightLaw n α := by
    rw [← integral_comp_perm_weightLaw α (Equiv.swap i i₀) (fun w ↦ p w i ^ 2)]
    simp [p, condNotWeakHubNeighProb_comp_perm]
  have hsym_F (i : Fin n) :
      (∫ w, p w i * F w ∂weightLaw n α) = ∫ w, p w i₀ * F w ∂weightLaw n α := by
    rw [← integral_comp_perm_weightLaw α (Equiv.swap i i₀) (fun w ↦ p w i * F w)]
    simp [p, F, condNotWeakHubNeighProb_comp_perm, empiricalHubWeightMeasure_comp_perm]
  have hsym_pair : ∀ x ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (∫ w, p w x.1 * p w x.2 ∂weightLaw n α) = ∫ w, p w i₀ * p w i₁ ∂weightLaw n α := fun x hx ↦ by
    have hxne : x.1 ≠ x.2 := (Finset.mem_offDiag.mp hx).2.2
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    let τ₁ := Equiv.swap i₀ x.1
    have hτ₁_0 : τ₁ i₀ = x.1 := Equiv.swap_apply_left i₀ x.1
    have hτ₁_1_ne : τ₁ i₁ ≠ x.1 := fun heq ↦ h01 (τ₁.injective (hτ₁_0.trans heq.symm))
    let τ := τ₁.trans (Equiv.swap (τ₁ i₁) x.2)
    have hτ0 : τ i₀ = x.1 := by
      simp [τ, hτ₁_0, Equiv.swap_apply_of_ne_of_ne hτ₁_1_ne.symm hxne]
    have hτ1 : τ i₁ = x.2 := by simp [τ]
    rw [← integral_comp_perm_weightLaw α τ (fun w ↦ p w i₀ * p w i₁)]
    simp [p, condNotWeakHubNeighProb_comp_perm, hτ0, hτ1]
  simp_rw [hsym_sq, hsym_F]
  rw [Finset.sum_congr rfl hsym_pair, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hoff_cast : ((n * n - n : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]; ring
  rw [hoff_cast]; field_simp [hn_pos.ne']

private lemma decoupled_one_point_integral {n : ℕ} (hn : 1 ≤ n) (α δ ε : ℝ) :
    let i₀ : Fin n := ⟨0, hn⟩
    let emp₁ := empiricalHubSubsetMeasure n (Finset.univ \ {i₀}) α δ ε
    (∫ w, psiFunctional (w i₀) (emp₁ w) * giantCompFunctional α (emp₁ w) ∂weightLaw n α) =
      ∫ w, giantCompFunctional α (emp₁ w) ^ 2 ∂weightLaw n α := by
  intro i₀ emp₁
  let T₁ : Finset (Fin n) := {i₀}
  have hind_w : IndepFun (fun w : Fin n → ℝ ↦ w i₀) emp₁ (weightLaw n α) :=
    (indepFun_empiricalHubSubsetMeasure_restrict n
      (Finset.sdiff_disjoint : Disjoint (Finset.univ \ T₁) T₁) α δ ε).symm.comp
      (measurable_pi_apply (⟨i₀, Finset.mem_singleton_self i₀⟩ : T₁)) measurable_id
  let ν₁ : Measure PPPSpace := (weightLaw n α).map emp₁
  have hν₁ : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_empiricalHubSubsetMeasure n _ α δ ε).aemeasurable).mpr inferInstance
  have hmap_prod : (weightLaw n α).map (fun w : Fin n → ℝ ↦ (w i₀, emp₁ w)) =
      (paretoLaw α).prod ν₁ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i₀).aemeasurable
      (measurable_empiricalHubSubsetMeasure n _ α δ ε).aemeasurable).mp hind_w,
      (hasLaw_eval_weightLaw n α i₀).map_eq]
  have hm_prod : Measurable (fun p : ℝ × PPPSpace ↦
      psiFunctional p.1 p.2 * giantCompFunctional α p.2) :=
    measurable_psiFunctional_uncurried.mul ((measurable_giantCompFunctional α).comp measurable_snd)
  have hint_prod : Integrable (fun p : ℝ × PPPSpace ↦
      psiFunctional p.1 p.2 * giantCompFunctional α p.2) ((paretoLaw α).prod ν₁) :=
    integrable_of_bound_one _ hm_prod fun ⟨u, μ⟩ ↦
      ⟨mul_nonneg (psiFunctional_bounds u μ).1 (giantCompFunctional_bounds α μ).1,
        unit_mul_le_one (psiFunctional_bounds u μ) (giantCompFunctional_bounds α μ)⟩
  rw [show (∫ w, psiFunctional (w i₀) (emp₁ w) * giantCompFunctional α (emp₁ w) ∂weightLaw n α) =
        ∫ p : ℝ × PPPSpace, psiFunctional p.1 p.2 * giantCompFunctional α p.2
          ∂((paretoLaw α).prod ν₁) by
      rw [← hmap_prod, integral_map ((measurable_pi_apply i₀).prodMk
          (measurable_empiricalHubSubsetMeasure n _ α δ ε)).aemeasurable
        hm_prod.aestronglyMeasurable],
    integral_prod _ hint_prod, integral_integral_swap hint_prod]
  simp_rw [integral_mul_const, paretoLaw_def, ← giantCompFunctional_def, ← sq]
  exact integral_map (measurable_empiricalHubSubsetMeasure n _ α δ ε).aemeasurable
    ((measurable_giantCompFunctional α).pow_const 2).aestronglyMeasurable

private lemma decoupled_two_point_integral {n : ℕ} (hn : 2 ≤ n) (α δ ε : ℝ) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let emp₂ := empiricalHubSubsetMeasure n (Finset.univ \ {i₀, i₁}) α δ ε
    (∫ w, psiFunctional (w i₀) (emp₂ w) * psiFunctional (w i₁) (emp₂ w) ∂weightLaw n α) =
      ∫ w, giantCompFunctional α (emp₂ w) ^ 2 ∂weightLaw n α := by
  intro i₀ i₁ emp₂
  let T₂ : Finset (Fin n) := {i₀, i₁}
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hind_w : IndepFun (fun w : Fin n → ℝ ↦ (w i₀, w i₁)) emp₂ (weightLaw n α) :=
    (indepFun_empiricalHubSubsetMeasure_restrict n
      (Finset.sdiff_disjoint : Disjoint (Finset.univ \ T₂) T₂) α δ ε).symm.comp
      ((measurable_pi_apply (⟨i₀, by simp [T₂]⟩ : T₂)).prodMk
        (measurable_pi_apply (⟨i₁, by simp [T₂]⟩ : T₂))) measurable_id
  let ν₂ : Measure PPPSpace := (weightLaw n α).map emp₂
  have hν₂ : IsProbabilityMeasure ν₂ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_empiricalHubSubsetMeasure n _ α δ ε).aemeasurable).mpr inferInstance
  have hmap_all : (weightLaw n α).map (fun w : Fin n → ℝ ↦ ((w i₀, w i₁), emp₂ w)) =
      ((paretoLaw α).prod (paretoLaw α)).prod ν₂ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
      ((measurable_pi_apply i₀).prodMk (measurable_pi_apply i₁)).aemeasurable
      (measurable_empiricalHubSubsetMeasure n _ α δ ε).aemeasurable).mp hind_w,
      (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i₀).aemeasurable
        (measurable_pi_apply i₁).aemeasurable).mp ((iIndepFun_eval_weightLaw n α).indepFun h01),
      (hasLaw_eval_weightLaw n α i₀).map_eq, (hasLaw_eval_weightLaw n α i₁).map_eq]
  let g : (ℝ × ℝ) × PPPSpace → ℝ := fun p ↦ psiFunctional p.1.1 p.2 * psiFunctional p.1.2 p.2
  have hm_g : Measurable g := by fun_prop
  have hint_g : Integrable g (((paretoLaw α).prod (paretoLaw α)).prod ν₂) :=
    integrable_of_bound_one _ hm_g fun ⟨⟨u₀, u₁⟩, μ⟩ ↦
      ⟨mul_nonneg (psiFunctional_bounds u₀ μ).1 (psiFunctional_bounds u₁ μ).1,
        unit_mul_le_one (psiFunctional_bounds u₀ μ) (psiFunctional_bounds u₁ μ)⟩
  rw [show (∫ w, psiFunctional (w i₀) (emp₂ w) * psiFunctional (w i₁) (emp₂ w) ∂weightLaw n α) =
        ∫ p, g p ∂(((paretoLaw α).prod (paretoLaw α)).prod ν₂) by
      rw [← hmap_all, integral_map (((measurable_pi_apply i₀).prodMk
          (measurable_pi_apply i₁)).prodMk
        (measurable_empiricalHubSubsetMeasure n _ α δ ε)).aemeasurable hm_g.aestronglyMeasurable],
    integral_prod _ hint_g, integral_integral_swap hint_g]
  have hinner : ∀ μ : PPPSpace,
      (∫ u : ℝ × ℝ, psiFunctional u.1 μ * psiFunctional u.2 μ
        ∂((paretoLaw α).prod (paretoLaw α))) = giantCompFunctional α μ ^ 2 := fun μ ↦ by
    have hm_u : Measurable (fun u : ℝ × ℝ ↦ psiFunctional u.1 μ * psiFunctional u.2 μ) := by
      fun_prop
    have hint_u := integrable_of_bound_one ((paretoLaw α).prod (paretoLaw α)) hm_u fun ⟨u₀, u₁⟩ ↦
      ⟨mul_nonneg (psiFunctional_bounds u₀ μ).1 (psiFunctional_bounds u₁ μ).1,
        unit_mul_le_one (psiFunctional_bounds u₀ μ) (psiFunctional_bounds u₁ μ)⟩
    rw [integral_prod _ hint_u]
    simp_rw [integral_const_mul, integral_mul_const, paretoLaw_def, ← giantCompFunctional_def, ← sq]
  rw [integral_congr_ae (ae_of_all _ fun μ ↦ hinner μ)]
  exact integral_map (measurable_empiricalHubSubsetMeasure n _ α δ ε).aemeasurable
    ((measurable_giantCompFunctional α).pow_const 2).aestronglyMeasurable

private lemma abs_integral_sub_sub_le {n : ℕ} (α : ℝ)
    {a b c d bd : (Fin n → ℝ) → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (ha_b : ∀ w, |a w| ≤ 1) (hb_b : ∀ w, |b w| ≤ 1)
    (hc_b : ∀ w, |c w| ≤ 1) (hd_b : ∀ w, |d w| ≤ 1)
    (hdec : (∫ w, b w ∂weightLaw n α) = ∫ w, c w ∂weightLaw n α)
    (hbd_int : Integrable bd (weightLaw n α))
    (hae : ∀ᵐ w ∂weightLaw n α, |(a w - b w) + (c w - d w)| ≤ bd w) :
    |∫ w, a w ∂weightLaw n α - ∫ w, d w ∂weightLaw n α| ≤ ∫ w, bd w ∂weightLaw n α := by
  have hint {g : (Fin n → ℝ) → ℝ} (hm : Measurable g) (hg : ∀ w, |g w| ≤ 1) :
      Integrable g (weightLaw n α) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hg w)
  have hia := hint ha ha_b
  have hib := hint hb hb_b
  have hic := hint hc hc_b
  have hid := hint hd hd_b
  have hrew : (∫ w, a w ∂weightLaw n α) - (∫ w, d w ∂weightLaw n α) =
      ∫ w, ((a w - b w) + (c w - d w)) ∂weightLaw n α := by
    have h1 := integral_sub hia hib
    have h2 := integral_sub hic hid
    have h3 := integral_add (hia.sub hib) (hic.sub hid)
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
    linarith [hdec]
  calc |∫ w, a w ∂weightLaw n α - ∫ w, d w ∂weightLaw n α|
      = |∫ w, ((a w - b w) + (c w - d w)) ∂weightLaw n α| := by rw [hrew]
    _ ≤ ∫ w, |(a w - b w) + (c w - d w)| ∂weightLaw n α := abs_integral_le_integral_abs
    _ ≤ ∫ w, bd w ∂weightLaw n α :=
        integral_mono_ae ((hia.sub hib).add (hic.sub hid)).abs hbd_int hae

private lemma l2_avg_sub_giantComp_le {n : ℕ} (hn : 2 ≤ n) {α δ ε : ℝ}
    (hα : 0 < α) (hδ₁ : δ ≤ 1) (hε : 0 < ε) :
    (∫ w, (((∑ i : Fin n, condNotWeakHubNeighProb n α δ ε w i) / (n : ℝ)) -
        giantCompFunctional α (empiricalHubWeightMeasure n α δ ε w)) ^ 2 ∂weightLaw n α) ≤
      1 / (n : ℝ) + 14 * (n : ℝ) ^ (δ - 1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let p := condNotWeakHubNeighProb n α δ ε
  let empN := empiricalHubWeightMeasure n α δ ε
  let emp₁ := empiricalHubSubsetMeasure n (Finset.univ \ {i₀}) α δ ε
  let emp₂ := empiricalHubSubsetMeasure n (Finset.univ \ {i₀, i₁}) α δ ε
  let F : PPPSpace → ℝ := giantCompFunctional α
  let q : ℝ := (n : ℝ) ^ (δ - 1)
  let E0 := {w' : Fin n → ℝ | i₀ ∈ weakHubsWeight n α δ w'}
  let E1 := {w' : Fin n → ℝ | i₁ ∈ weakHubsWeight n α δ w'}
  have hq_prob (i : Fin n) :
      (weightLaw n α).real {w : Fin n → ℝ | i ∈ weakHubsWeight n α δ w} = q := by
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_one
    have hthr : 1 ≤ (n : ℝ) ^ ((1 - δ) / α) :=
      Real.one_le_rpow hn_one (div_nonneg (sub_nonneg.mpr hδ₁) hα.le)
    rw [show {w : Fin n → ℝ | i ∈ weakHubsWeight n α δ w} =
          (fun w : Fin n → ℝ ↦ w i) ⁻¹' Ioi ((n : ℝ) ^ ((1 - δ) / α)) by ext w; simp,
      ← map_measureReal_apply (measurable_pi_apply i) measurableSet_Ioi,
      (hasLaw_eval_weightLaw n α i).map_eq, paretoLaw_real_Ioi hα hthr,
      ← Real.rpow_mul hn_pos.le]
    dsimp only [q]; congr 1; field_simp [hα.ne']; ring
  have hm_hub (i : Fin n) : MeasurableSet {w : Fin n → ℝ | i ∈ weakHubsWeight n α δ w} := by
    rw [show {w : Fin n → ℝ | i ∈ weakHubsWeight n α δ w} =
      {w | (n : ℝ) ^ ((1 - δ) / α) < w i} by ext w; simp]
    exact measurableSet_lt measurable_const (measurable_pi_apply i)
  have hm_p (i : Fin n) : Measurable (fun w : Fin n → ℝ ↦ p w i) :=
    measurable_condNotWeakHubNeighProb n α δ ε i
  have hm_empN : Measurable empN := measurable_empiricalHubWeightMeasure n α δ ε
  have hm_emp₁ : Measurable emp₁ := measurable_empiricalHubSubsetMeasure n _ α δ ε
  have hm_emp₂ : Measurable emp₂ := measurable_empiricalHubSubsetMeasure n _ α δ ε
  have hm_F : Measurable F := measurable_giantCompFunctional α
  have hm_psi (i : Fin n) (emps : (Fin n → ℝ) → PPPSpace) (hemps : Measurable emps) :
      Measurable (fun w : Fin n → ℝ ↦ psiFunctional (w i) (emps w)) :=
    measurable_psiFunctional_uncurried.comp ((measurable_pi_apply i).prodMk hemps)
  have hb_unit {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : |a * b| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hb_p (i : Fin n) (w : Fin n → ℝ) : 0 ≤ p w i ∧ p w i ≤ 1 :=
    ⟨condNotWeakHubNeighProb_nonneg n α δ ε w i, condNotWeakHubNeighProb_le_one n α δ ε w i⟩
  have hb_F (emps : (Fin n → ℝ) → PPPSpace) (w : Fin n → ℝ) : 0 ≤ F (emps w) ∧ F (emps w) ≤ 1 :=
    giantCompFunctional_bounds α (emps w)
  have hb_Fsq (emps : (Fin n → ℝ) → PPPSpace) (w : Fin n → ℝ) : |F (emps w) ^ 2| ≤ 1 := by
    simpa [sq] using hb_unit (hb_F emps w) (hb_F emps w)
  have h_one_pt_err :
      |∫ w, p w i₀ * F (empN w) ∂weightLaw n α - ∫ w, F (empN w) ^ 2 ∂weightLaw n α| ≤ 4 * q := by
    calc |∫ w, p w i₀ * F (empN w) ∂weightLaw n α - ∫ w, F (empN w) ^ 2 ∂weightLaw n α|
        ≤ ∫ w, E0.indicator (fun _ ↦ (4 : ℝ)) w ∂weightLaw n α := by
          refine abs_integral_sub_sub_le α ((hm_p i₀).mul (hm_F.comp hm_empN))
            ((hm_psi i₀ emp₁ hm_emp₁).mul (hm_F.comp hm_emp₁))
            ((hm_F.comp hm_emp₁).pow_const 2) ((hm_F.comp hm_empN).pow_const 2)
            (fun w ↦ hb_unit (hb_p i₀ w) (hb_F empN w))
            (fun w ↦ hb_unit (psiFunctional_bounds (w i₀) (emp₁ w)) (hb_F emp₁ w))
            (hb_Fsq emp₁) (hb_Fsq empN)
            (decoupled_one_point_integral (by omega : 1 ≤ n) α δ ε)
            ((integrable_const (4 : ℝ)).indicator (hm_hub i₀)) ?_
          filter_upwards [ae_forall_one_le_weightLaw n α] with w hw
          simp only [Pi.mul_apply, Function.comp_apply]
          by_cases hi₀ : w ∈ E0
          · rw [Set.indicator_of_mem (s := E0) hi₀]
            have := hb_unit (hb_p i₀ w) (hb_F empN w)
            have := hb_unit (psiFunctional_bounds (w i₀) (emp₁ w)) (hb_F emp₁ w)
            have := hb_Fsq emp₁ w; have := hb_Fsq empN w
            rw [abs_le] at *; constructor <;> linarith
          · rw [Set.indicator_of_notMem (s := E0) hi₀]
            have hempEq : empN w = emp₁ w :=
              empiricalHubWeightMeasure_eq_subset_sdiff {i₀} α δ ε fun k hk hgt ↦ by
                rw [Finset.mem_singleton] at hk; subst hk
                exact hi₀ (mem_weakHubsWeight_iff.mpr hgt)
            have hpeq : p w i₀ = psiFunctional (w i₀) (emp₁ w) :=
              condNotWeakHubNeighProb_eq_psiFunctional_subset hε
                (fun j ↦ zero_lt_one.trans_le (hw j))
                (fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; exact hi₀)
                (Finset.mem_singleton_self i₀)
            simp [hempEq, hpeq]
      _ = 4 * q := by
          rw [integral_indicator (hm_hub i₀), setIntegral_const, smul_eq_mul, hq_prob i₀, mul_comm]
  have h_two_pt_err :
      |∫ w, p w i₀ * p w i₁ ∂weightLaw n α - ∫ w, F (empN w) ^ 2 ∂weightLaw n α| ≤ 6 * q := by
    calc |∫ w, p w i₀ * p w i₁ ∂weightLaw n α - ∫ w, F (empN w) ^ 2 ∂weightLaw n α|
        ≤ ∫ w, (E0.indicator (fun _ ↦ (3 : ℝ)) w + E1.indicator (fun _ ↦ (3 : ℝ)) w)
            ∂weightLaw n α := by
          refine abs_integral_sub_sub_le α ((hm_p i₀).mul (hm_p i₁))
            ((hm_psi i₀ emp₂ hm_emp₂).mul (hm_psi i₁ emp₂ hm_emp₂))
            ((hm_F.comp hm_emp₂).pow_const 2) ((hm_F.comp hm_empN).pow_const 2)
            (fun w ↦ hb_unit (hb_p i₀ w) (hb_p i₁ w))
            (fun w ↦ hb_unit (psiFunctional_bounds (w i₀) (emp₂ w))
              (psiFunctional_bounds (w i₁) (emp₂ w)))
            (hb_Fsq emp₂) (hb_Fsq empN)
            (decoupled_two_point_integral hn α δ ε)
            (((integrable_const (3 : ℝ)).indicator (hm_hub i₀)).add
              ((integrable_const (3 : ℝ)).indicator (hm_hub i₁))) ?_
          filter_upwards [ae_forall_one_le_weightLaw n α] with w hw
          simp only [Pi.mul_apply, Function.comp_apply]
          have h3bound :
              |(p w i₀ * p w i₁ - psiFunctional (w i₀) (emp₂ w) * psiFunctional (w i₁) (emp₂ w)) +
                (F (emp₂ w) ^ 2 - F (empN w) ^ 2)| ≤ 3 := by
            have hp01 : 0 ≤ p w i₀ * p w i₁ ∧ p w i₀ * p w i₁ ≤ 1 :=
              ⟨mul_nonneg (hb_p i₀ w).1 (hb_p i₁ w).1,
                unit_mul_le_one (hb_p i₀ w) (hb_p i₁ w)⟩
            have hpsi01 : 0 ≤ psiFunctional (w i₀) (emp₂ w) * psiFunctional (w i₁) (emp₂ w) ∧
                psiFunctional (w i₀) (emp₂ w) * psiFunctional (w i₁) (emp₂ w) ≤ 1 :=
              ⟨mul_nonneg (psiFunctional_bounds (w i₀) (emp₂ w)).1
                  (psiFunctional_bounds (w i₁) (emp₂ w)).1,
                unit_mul_le_one (psiFunctional_bounds (w i₀) (emp₂ w))
                  (psiFunctional_bounds (w i₁) (emp₂ w))⟩
            have hF2 : 0 ≤ F (emp₂ w) ^ 2 ∧ F (emp₂ w) ^ 2 ≤ 1 :=
              ⟨sq_nonneg _, pow_le_one₀ (hb_F emp₂ w).1 (hb_F emp₂ w).2⟩
            have hFN : 0 ≤ F (empN w) ^ 2 ∧ F (empN w) ^ 2 ≤ 1 :=
              ⟨sq_nonneg _, pow_le_one₀ (hb_F empN w).1 (hb_F empN w).2⟩
            rw [abs_le]; constructor <;> linarith
          by_cases hi₀ : w ∈ E0
          · have h1_nn : 0 ≤ E1.indicator (fun _ ↦ (3 : ℝ)) w :=
              Set.indicator_nonneg (fun _ _ ↦ by norm_num) w
            rw [Set.indicator_of_mem (s := E0) hi₀, abs_le]
            rw [abs_le] at h3bound
            constructor <;> linarith
          · by_cases hi₁ : w ∈ E1
            · rw [Set.indicator_of_notMem (s := E0) hi₀, Set.indicator_of_mem (s := E1) hi₁,
                zero_add]
              exact h3bound
            · rw [Set.indicator_of_notMem (s := E0) hi₀, Set.indicator_of_notMem (s := E1) hi₁,
                add_zero]
              have hT : ∀ k ∈ ({i₀, i₁} : Finset (Fin n)), k ∉ weakHubsWeight n α δ w := by
                intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl
                · exact hi₀
                · exact hi₁
              have hempEq : empN w = emp₂ w :=
                empiricalHubWeightMeasure_eq_subset_sdiff {i₀, i₁} α δ ε fun k hk hgt ↦
                  hT k hk (mem_weakHubsWeight_iff.mpr hgt)
              have hp0 : p w i₀ = psiFunctional (w i₀) (emp₂ w) :=
                condNotWeakHubNeighProb_eq_psiFunctional_subset hε
                  (fun j ↦ zero_lt_one.trans_le (hw j)) hT (by simp)
              have hp1 : p w i₁ = psiFunctional (w i₁) (emp₂ w) :=
                condNotWeakHubNeighProb_eq_psiFunctional_subset hε
                  (fun j ↦ zero_lt_one.trans_le (hw j)) hT (by simp)
              simp [hempEq, hp0, hp1]
      _ = 6 * q := by
          rw [integral_add ((integrable_const (3 : ℝ)).indicator (hm_hub i₀))
            ((integrable_const (3 : ℝ)).indicator (hm_hub i₁)),
            integral_indicator (hm_hub i₀), integral_indicator (hm_hub i₁),
            setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
            hq_prob i₀, hq_prob i₁]; ring
  rw [integral_sq_avg_sub_giantComp_expand hn α δ ε]
  have hp0_sq_le : (∫ w, p w i₀ ^ 2 ∂weightLaw n α) ≤ 1 :=
    (integral_mono (integrable_of_bound_one _ ((hm_p i₀).pow_const 2) fun w ↦
        ⟨sq_nonneg _, pow_le_one₀ (hb_p i₀ w).1 (hb_p i₀ w).2⟩)
      (integrable_const 1) fun w ↦ pow_le_one₀ (hb_p i₀ w).1 (hb_p i₀ w).2).trans_eq (by simp)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoef_le : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
  have h1 : (1 / (n : ℝ)) * (∫ w, p w i₀ ^ 2 ∂weightLaw n α) ≤ 1 / (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hp0_sq_le (by positivity)).trans_eq (mul_one _)
  have h2 : (((n : ℝ) - 1) / (n : ℝ)) * (∫ w, p w i₀ * p w i₁ ∂weightLaw n α) ≤
      (∫ w, F (empN w) ^ 2 ∂weightLaw n α) + 6 * q := by
    have hle1 := mul_le_of_le_one_left
      (integral_nonneg (μ := weightLaw n α) fun w ↦ mul_nonneg (hb_p i₀ w).1 (hb_p i₁ w).1)
      hcoef_le
    linarith [(le_abs_self _).trans h_two_pt_err]
  have h3 : (∫ w, F (empN w) ^ 2 ∂weightLaw n α) - 4 * q ≤
      ∫ w, p w i₀ * F (empN w) ∂weightLaw n α := by linarith [neg_le_of_abs_le h_one_pt_err]
  change (1 / (n : ℝ)) * (∫ w, p w i₀ ^ 2 ∂weightLaw n α) +
      (((n : ℝ) - 1) / (n : ℝ)) * (∫ w, p w i₀ * p w i₁ ∂weightLaw n α) -
      2 * (∫ w, p w i₀ * F (empN w) ∂weightLaw n α) +
      (∫ w, F (empN w) ^ 2 ∂weightLaw n α) ≤ 1 / (n : ℝ) + 14 * q
  linarith [h1, h2, h3]

/-- **Lemma 3.15 (`\label{lemmaB}`, weight-space form)**: For $\alpha > 0$, $\delta \in (0, 1)$,
any sequence $\varepsilon_n > 0$ eventually, and $\eta > 0$,
$\mathbb{P}(|\frac{1}{n}\sum_{i=1}^n \hat{p}_i(\mathbf{W}) - F(\Pi_n(\mathbf{W}))| \ge \eta) \to 0$.
-/
theorem tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge_of_tendsto
    {α δ : ℝ} (hα₀ : 0 < α) (hδ₁ : δ < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (weightLaw n α).real
        {w : Fin n → ℝ | η ≤
          |((∑ i : Fin n, condNotWeakHubNeighProb n α δ (ε n) w i) / (n : ℝ)) -
            giantCompFunctional α (empiricalHubWeightMeasure n α δ (ε n) w)|})
      atTop (𝓝 0) := by
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) + 14 * (n : ℝ) ^ (δ - 1)) / η ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (δ - 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hδ₁)).comp tendsto_natCast_atTop_atTop).congr
        fun n ↦ by dsimp only [Function.comp_apply]; rw [neg_sub]
    simpa using (h1.add (h2.const_mul 14)).div_const (η ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop 2, hε_pos] with n hn hεn
  let d : (Fin n → ℝ) → ℝ := fun w ↦
    ((∑ i : Fin n, condNotWeakHubNeighProb n α δ (ε n) w i) / (n : ℝ)) -
      giantCompFunctional α (empiricalHubWeightMeasure n α δ (ε n) w)
  have hm_d : Measurable d :=
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_condNotWeakHubNeighProb n α δ (ε n) i).div_const _).sub
      ((measurable_giantCompFunctional α).comp (measurable_empiricalHubWeightMeasure n α δ (ε n)))
  have hd_sq : ∀ w : Fin n → ℝ, 0 ≤ d w ^ 2 ∧ d w ^ 2 ≤ 1 := fun w ↦ by
    refine ⟨sq_nonneg _, ?_⟩
    have h1 : 0 ≤ (∑ i : Fin n, condNotWeakHubNeighProb n α δ (ε n) w i) / (n : ℝ) ∧
        (∑ i : Fin n, condNotWeakHubNeighProb n α δ (ε n) w i) / (n : ℝ) ≤ 1 :=
      ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦
          condNotWeakHubNeighProb_nonneg n α δ (ε n) w i) (Nat.cast_nonneg n),
        (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
          ((Finset.sum_le_sum fun i _ ↦ condNotWeakHubNeighProb_le_one n α δ (ε n) w i).trans_eq
            (by simp))⟩
    have h2 := giantCompFunctional_bounds α (empiricalHubWeightMeasure n α δ (ε n) w)
    have hd1 : -1 ≤ d w ∧ d w ≤ 1 := ⟨by linarith, by linarith⟩
    nlinarith
  exact (measureReal_abs_ge_le_integral_sq_div _ hm_d hd_sq hη).trans
    (div_le_div_of_nonneg_right (l2_avg_sub_giantComp_le hn hα₀ hδ₁.le hεn) (sq_nonneg η))

/-- **Lemma 3.15 (`\label{lemmaB}`, sample-space form)**. -/
theorem tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge_modelLaw_of_tendsto
    {α δ : ℝ} (hα₀ : 0 < α) (hδ₁ : δ < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real
        {ω : SampleSpace n | η ≤
          |((∑ i : Fin n, condNotWeakHubNeighProb n α δ (ε n) ω.1 i) / (n : ℝ)) -
            giantCompFunctional α (empiricalHubMeasure n α δ (ε n) ω)|})
      atTop (𝓝 0) := by
  refine (tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge_of_tendsto
    hα₀ hδ₁ hε_pos hη).congr fun n ↦ ?_
  have hm : MeasurableSet {w : Fin n → ℝ | η ≤
      |((∑ i : Fin n, condNotWeakHubNeighProb n α δ (ε n) w i) / (n : ℝ)) -
        giantCompFunctional α (empiricalHubWeightMeasure n α δ (ε n) w)|} :=
    measurableSet_le measurable_const (((Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_condNotWeakHubNeighProb n α δ (ε n) i).div_const _).sub
      ((measurable_giantCompFunctional α).comp
        (measurable_empiricalHubWeightMeasure n α δ (ε n)))).norm
  rw [← map_fst_modelLaw n α (ε n), map_measureReal_apply measurable_fst hm]; congr 1

/-- **Lemma 3.15**: under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge
    {α δ lam : ℝ} (hα₀ : 0 < α) (hδ₁ : δ < 1) (hlam : 0 < lam)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (canonicalEps α lam n)).real
        {ω : SampleSpace n | η ≤
          |((∑ i : Fin n, condNotWeakHubNeighProb n α δ (canonicalEps α lam n) ω.1 i) / (n : ℝ)) -
            giantCompFunctional α (empiricalHubMeasure n α δ (canonicalEps α lam n) ω)|})
      atTop (𝓝 0) :=
  tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge_modelLaw_of_tendsto
    hα₀ hδ₁ (Eventually.of_forall (canonicalEps_pos α hlam)) hη

/-! ### 4. Slutsky bridge and weak convergence of $|\widebar{\mathcal{W}}_\delta| / n$
(Lemma 3.16) -/

private lemma tendstoInDistribution_of_prob_sub_ge_tendsto_zero
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X Y : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X atTop Z μ μ')
    (hXY : ∀ η > 0, Tendsto (fun n : ℕ ↦ (μ n).real {ω | η ≤ |Y n ω - X n ω|}) atTop (𝓝 0))
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) :
    TendstoInDistribution Y atTop Z μ μ' := by
  have hZ : AEMeasurable Z μ' := hXZ.aemeasurable_limit
  have hX : ∀ n, AEMeasurable (X n) (μ n) := hXZ.forall_aemeasurable
  let P_n : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(μ n).map (Y n), (Measure.isProbabilityMeasure_map_iff (hY n)).mpr inferInstance⟩
  let P : ProbabilityMeasure ℝ :=
    ⟨μ'.map Z, (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance⟩
  refine ⟨hY, hZ, ?_⟩
  change Tendsto P_n atTop (𝓝 P)
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  obtain rfl | hL := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip
    specialize hF_lip 0
    simp only [← hF_lip, P_n, P, ProbabilityMeasure.coe_mk, integral_const, smul_eq_mul]
    simp
  simp_rw [P_n, P, ProbabilityMeasure.coe_mk, Metric.tendsto_nhds, Real.dist_eq]
  suffices ∀ ε > 0, ∀ᶠ n in atTop,
      |∫ x, F x ∂((μ n).map (Y n)) - ∫ x, F x ∂(μ'.map Z)| < L * ε by
    intro ε hε; convert! this (ε / L) (by positivity); field_simp
  intro ε hε
  have h_le (n : ℕ) : |∫ x, F x ∂((μ n).map (Y n)) - ∫ x, F x ∂(μ'.map Z)| ≤
      L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ |Y n ω - X n ω|} +
        |∫ x, F x ∂((μ n).map (X n)) - ∫ x, F x ∂(μ'.map Z)| := by
    let X' : Ω n → ℝ := (hX n).mk (X n)
    let Y' : Ω n → ℝ := (hY n).mk (Y n)
    have hX'_meas : Measurable X' := (hX n).measurable_mk
    have hY'_meas : Measurable Y' := (hY n).measurable_mk
    have hset_eq : (μ n).real {ω | ε / 2 ≤ |Y n ω - X n ω|} =
        (μ n).real {ω | ε / 2 ≤ |Y' ω - X' ω|} :=
      measureReal_congr (by
        filter_upwards [(hY n).ae_eq_mk, (hX n).ae_eq_mk] with ω h1 h2; simp [h1, h2, X', Y'])
    rw [Measure.map_congr (hY n).ae_eq_mk, Measure.map_congr (hX n).ae_eq_mk, hset_eq]
    refine (abs_sub_le (∫ x, F x ∂((μ n).map Y')) (∫ x, F x ∂((μ n).map X'))
      (∫ x, F x ∂(μ'.map Z))).trans ?_
    gcongr
    have hint_F (W : Ω n → ℝ) (hW : Measurable W) : Integrable (fun ω ↦ F (W ω)) (μ n) := by
      refine Integrable.of_bound (hF_cont.measurable.comp hW).aestronglyMeasurable
        (|F 0| + M) (ae_of_all _ fun ω ↦ ?_)
      have h1 := hF_bounded (W ω) 0; rw [Real.dist_eq] at h1
      rw [Real.norm_eq_abs, ← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (W ω)) (F 0)).trans h1
    have h_int_Y := hint_F Y' hY'_meas; have h_int_X := hint_F X' hX'_meas
    have h_int_sub : Integrable (fun ω ↦ |F (Y' ω) - F (X' ω)|) (μ n) := (h_int_Y.sub h_int_X).abs
    have hset_le (S : Set (Ω n)) (hS : MeasurableSet S) (C : ℝ)
        (hC : ∀ ω ∈ S, |F (Y' ω) - F (X' ω)| ≤ C) :
        ∫ ω in S, |F (Y' ω) - F (X' ω)| ∂(μ n) ≤ C * (μ n).real S :=
      (setIntegral_mono_on h_int_sub.integrableOn (integrableOn_const (by simp)) hS hC).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    rw [integral_map hY'_meas.aemeasurable hF_cont.aestronglyMeasurable,
      integral_map hX'_meas.aemeasurable hF_cont.aestronglyMeasurable,
      ← integral_sub h_int_Y h_int_X]
    have hm_lt : MeasurableSet {ω | |Y' ω - X' ω| < ε / 2} :=
      measurableSet_lt (hY'_meas.sub hX'_meas).norm measurable_const
    calc |∫ ω, (F (Y' ω) - F (X' ω)) ∂(μ n)|
        ≤ ∫ ω, |F (Y' ω) - F (X' ω)| ∂(μ n) := abs_integral_le_integral_abs
      _ = ∫ ω in {ω | |Y' ω - X' ω| < ε / 2}, |F (Y' ω) - F (X' ω)| ∂(μ n) +
            ∫ ω in {ω | ε / 2 ≤ |Y' ω - X' ω|}, |F (Y' ω) - F (X' ω)| ∂(μ n) := by
          symm; simp_rw [← not_lt]; exact integral_add_compl hm_lt h_int_sub
      _ ≤ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ |Y' ω - X' ω|} :=
          add_le_add
            ((hset_le _ hm_lt ((L : ℝ) * (ε / 2)) fun ω (hω : |Y' ω - X' ω| < ε / 2) ↦ by
              have hlip := hF_lip.dist_le_mul (Y' ω) (X' ω); rw [Real.dist_eq, Real.dist_eq] at hlip
              exact hlip.trans (mul_le_mul_of_nonneg_left hω.le L.coe_nonneg)).trans
              (mul_le_of_le_one_right (by positivity) measureReal_le_one))
            (hset_le _ (measurableSet_le measurable_const (hY'_meas.sub hX'_meas).norm) M
              fun ω _ ↦ by simpa [Real.dist_eq] using hF_bounded (Y' ω) (X' ω))
  have hM_nn : 0 ≤ M := le_trans dist_nonneg (hF_bounded 0 0)
  have h1 : ∀ᶠ n in atTop, M * (μ n).real {ω | ε / 2 ≤ |Y n ω - X n ω|} < L * ε / 4 := by
    have ht := (hXY (ε / 2) (half_pos hε)).const_mul M; rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds (by positivity))
  have h2 : ∀ᶠ n in atTop,
      |∫ x, F x ∂((μ n).map (X n)) - ∫ x, F x ∂(μ'.map Z)| < L * ε / 4 := by
    have ht := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hXZ.tendsto)
      F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
    simpa only [ProbabilityMeasure.coe_mk, Real.dist_eq] using
      (Metric.tendsto_nhds.mp ht) (L * ε / 4) (by positivity)
  filter_upwards [h1, h2] with n hn1 hn2
  have hL2 : (L : ℝ) * (ε / 2) = L * ε / 2 := by ring
  linarith [h_le n]

private lemma tendsto_natCast_mul_canonicalEps_rpow_gc {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (canonicalEps α lam n) ^ α) atTop (𝓝 lam) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [canonicalEps_rpow_alpha hα hlam hn, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- **Lemma 3.16 (`\label{lemmaginatsize}`, complement form)**: For $\alpha \in (0, 1)$,
$\lambda > 0$, $\delta \in (0, 1)$, and $n \varepsilon_n^\alpha \to \lambda$ with
$\varepsilon_n > 0$ eventually,
$|\widebar{\mathcal{W}}_\delta^{\mathrm c}| / n \xrightarrow{d} \Xi$. -/
theorem tendstoInDistribution_compl_closedWeakHubs_div_of_tendsto {α lam δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦ ((closedWeakHubs n α δ ω)ᶜ.card : ℝ) / (n : ℝ))
      atTop (xiRV α) (fun n ↦ modelLaw n α (ε n))
      (pppLaw α lam : Measure PPPSpace) := by
  have hm_avg (n : ℕ) : Measurable
      (fun ω : SampleSpace n ↦
        (∑ i : Fin n, condNotWeakHubNeighProb n α δ (ε n) ω.1 i) / (n : ℝ)) :=
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_condNotWeakHubNeighProb n α δ (ε n) i).div_const _).comp measurable_fst
  have hm_compl (n : ℕ) : Measurable
      (fun ω : SampleSpace n ↦ ((closedWeakHubs n α δ ω)ᶜ.card : ℝ) / (n : ℝ)) := by
    have hcard : (fun ω : SampleSpace n ↦ ((closedWeakHubs n α δ ω)ᶜ.card : ℝ) / (n : ℝ)) =
        fun ω ↦ ((n : ℝ) - ((closedWeakHubs n α δ ω).card : ℝ)) / (n : ℝ) := by
      ext ω
      rw [Finset.card_compl, Fintype.card_fin,
        Nat.cast_sub (by simpa using (closedWeakHubs n α δ ω).card_le_univ)]
    rw [hcard]
    exact (measurable_const.sub ((Measurable.of_discrete (f := Nat.cast)).comp
      (measurable_card_closedWeakHubs n α δ))).div_const _
  have hstep1 : TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦
        (∑ i : Fin n, condNotWeakHubNeighProb n α δ (ε n) ω.1 i) / (n : ℝ))
      atTop (xiRV α) (fun n ↦ modelLaw n α (ε n))
      (pppLaw α lam : Measure PPPSpace) :=
    tendstoInDistribution_of_prob_sub_ge_tendsto_zero
      (tendstoInDistribution_giantCompFunctional_of_tendsto hα0 hα1 hlam hδ0 hε_pos hε_lim)
      (fun η hη ↦
        tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge_modelLaw_of_tendsto
          hα0 hδ1 hε_pos hη)
      (fun n ↦ (hm_avg n).aemeasurable)
  exact tendstoInDistribution_of_prob_sub_ge_tendsto_zero hstep1
    (fun η hη ↦ tendsto_prob_abs_compl_closedWeakHubs_sub_avg_ge α δ ε hη)
    (fun n ↦ (hm_compl n).aemeasurable)

/-- **Lemma 3.16 (`\label{lemmaginatsize}`, complement form under canonical scaling)**. -/
theorem tendstoInDistribution_compl_closedWeakHubs_div {α lam δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦
        ((closedWeakHubs n α δ ω)ᶜ.card : ℝ) / (n : ℝ))
      atTop (xiRV α) (fun n ↦ modelLaw n α (canonicalEps α lam n))
      (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_compl_closedWeakHubs_div_of_tendsto hα0 hα1 hlam hδ0 hδ1
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_natCast_mul_canonicalEps_rpow_gc hα0 hlam)

/-- **Lemma 3.16**: For $\alpha \in (0, 1)$, $\lambda > 0$,
$\delta \in (0, 1)$, and $n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually,
$|\widebar{\mathcal{W}}_\delta| / n \xrightarrow{d} 1 - \Xi$. -/
theorem tendstoInDistribution_card_closedWeakHubs_div_of_tendsto {α lam δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦ ((closedWeakHubs n α δ ω).card : ℝ) / (n : ℝ))
      atTop (fun μ : PPPSpace ↦ 1 - xiRV α μ) (fun n ↦ modelLaw n α (ε n))
      (pppLaw α lam : Measure PPPSpace) := by
  have hcomp := (tendstoInDistribution_compl_closedWeakHubs_div_of_tendsto
    hα0 hα1 hlam hδ0 hδ1 hε_pos hε_lim).continuous_comp
    (g := fun x : ℝ ↦ 1 - x) (continuous_const.sub continuous_id)
  refine ⟨fun n ↦ (((Measurable.of_discrete (f := Nat.cast)).comp
      (measurable_card_closedWeakHubs n α δ)).div_const _).aemeasurable,
    hcomp.aemeasurable_limit, hcomp.tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine ProbabilityMeasure.toMeasure_injective ?_
  have hfun : (fun ω : SampleSpace n ↦ ((closedWeakHubs n α δ ω).card : ℝ) / (n : ℝ)) =
      ((fun x : ℝ ↦ 1 - x) ∘ fun ω : SampleSpace n ↦
        ((closedWeakHubs n α δ ω)ᶜ.card : ℝ) / (n : ℝ)) := by
    ext ω; dsimp only [Function.comp_apply]
    have hsum : ((closedWeakHubs n α δ ω).card : ℝ) + ((closedWeakHubs n α δ ω)ᶜ.card : ℝ) =
        (n : ℝ) := by
      exact_mod_cast
        (Finset.card_add_card_compl (closedWeakHubs n α δ ω)).trans (Fintype.card_fin n)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]; linarith
  simp only [ProbabilityMeasure.coe_mk, hfun]

/-- **Lemma 3.16** under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendstoInDistribution_card_closedWeakHubs_div {α lam δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦ ((closedWeakHubs n α δ ω).card : ℝ) / (n : ℝ))
      atTop (fun μ : PPPSpace ↦ 1 - xiRV α μ) (fun n ↦ modelLaw n α (canonicalEps α lam n))
      (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_card_closedWeakHubs_div_of_tendsto hα0 hα1 hlam hδ0 hδ1
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_natCast_mul_canonicalEps_rpow_gc hα0 hlam)

/-! ### 5. Random giant component size and expectation of $\Xi$ (Theorem 3, Section 1.2.2 &
Section 3.5) -/

/-- Exact expectation formula $\mathbb{E}[\Xi] = \frac{\lambda}{1 - \alpha}
\Gamma\!\left(-1, \frac{\lambda}{1 - \alpha}\right)$ for $\alpha \in (0, 1)$ and
$\lambda > 0$ (Section 1.2.2 line 711 & Section 3.5 line 1682). -/
theorem integral_xiRV_eq_xiConst_upperIncompleteGamma {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    ∫ μ : PPPSpace, xiRV α μ ∂(pppLaw α lam : Measure PPPSpace) =
      (lam / (1 - α)) * upperIncompleteGamma (-1) (lam / (1 - α)) := by
  simp_rw [xiRV_def]
  rw [integral_giantCompFunctional_pppLaw hα0 hα1 hlam, ← paretoLaw_of_pos hα0, ← xiConst_def,
    xiConst_eq_upperIncompleteGamma hα0 hα1 hlam]

/-- **Theorem 3**: For $\alpha \in (0, 1)$, $\lambda > 0$, and
$n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually,
$|\mathcal{C}_{\max}| / n \xrightarrow{d} 1 - \Xi$. -/
theorem tendstoInDistribution_largestComponentCard_div_of_tendsto {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦ (largestComponentCard ω.2 : ℝ) / (n : ℝ))
      atTop (fun μ : PPPSpace ↦ 1 - xiRV α μ) (fun n ↦ modelLaw n α (ε n))
      (pppLaw α lam : Measure PPPSpace) := by
  have hm_lc (n : ℕ) : Measurable
      (fun ω : SampleSpace n ↦ (largestComponentCard ω.2 : ℝ) / (n : ℝ)) :=
    ((Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦
      (largestComponentCard G : ℝ))).comp measurable_snd).div_const _
  refine tendstoInDistribution_of_prob_sub_ge_tendsto_zero
    (tendstoInDistribution_card_closedWeakHubs_div_of_tendsto (δ := 1 / 4)
      hα0 hα1 hlam (by norm_num) (by norm_num) hε_pos hε_lim)
    (fun η hη ↦ ?_) (fun n ↦ (hm_lc n).aemeasurable)
  simpa only [sub_div] using tendsto_prob_abs_largestComponent_sub_closedWeakHubs_ge_of_tendsto
    hα0 hα1 (by norm_num) (by norm_num) hlam hε_pos hε_lim hη

/-- **Theorem 3** under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendstoInDistribution_largestComponentCard_div {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦ (largestComponentCard ω.2 : ℝ) / (n : ℝ))
      atTop (fun μ : PPPSpace ↦ 1 - xiRV α μ) (fun n ↦ modelLaw n α (canonicalEps α lam n))
      (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_largestComponentCard_div_of_tendsto hα0 hα1 hlam
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_natCast_mul_canonicalEps_rpow_gc hα0 hlam)

/-- **Theorem 3** on the marginal graph law `graphLaw`. -/
theorem tendstoInDistribution_largestComponentCard_div_graphLaw {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun G : SimpleGraph (Fin n) ↦ (largestComponentCard G : ℝ) / (n : ℝ))
      atTop (fun μ : PPPSpace ↦ 1 - xiRV α μ) (fun n ↦ graphLaw n α (canonicalEps α lam n))
      (pppLaw α lam : Measure PPPSpace) := by
  have h := tendstoInDistribution_largestComponentCard_div hα0 hα1 hlam
  have hm (n : ℕ) : Measurable
      (fun G : SimpleGraph (Fin n) ↦ (largestComponentCard G : ℝ) / (n : ℝ)) :=
    (Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦
      (largestComponentCard G : ℝ))).div_const _
  refine ⟨fun n ↦ (hm n).aemeasurable, h.aemeasurable_limit, ?_⟩
  refine h.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  simp only [ProbabilityMeasure.coe_mk, graphLaw_def, Measure.map_map (hm n) measurable_snd]
  rfl

/-! ### 6. Absence of a sharp connectivity threshold in the infinite-mean regime
(Theorem 4, Section 1.2.2 & Section 4) -/

/-- **Theorem 4**: For $\alpha \in (0, 1)$, $\lambda > 0$, and
$n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually,
$\mathbb{P}(\mathbb{G}_n(\alpha, \varepsilon_n) \text{ is connected}) \to 1 - e^{-\lambda}$. -/
theorem tendsto_connected_of_rpow_mul_tendsto {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected})
      atTop (𝓝 (1 - Real.exp (-lam))) := by
  let L : ℝ := 1 - Real.exp (-lam)
  let p : ℕ → ℝ := fun n ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected}
  let q : ℕ → ℝ := fun n ↦
    (modelLaw n α (ε n)).real {ω : SampleSpace n | (coreHubs n (ε n) ω).Nonempty}
  have hε_rpow_zero : Tendsto (fun n : ℕ ↦ (ε n) ^ α) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (ε n) ^ α) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using hε_lim.div_atTop tendsto_natCast_atTop_atTop
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have hε_le_one : ∀ᶠ n in atTop, ε n ≤ 1 := by
    filter_upwards [hε_pos, hε_rpow_zero.eventually (gt_mem_nhds zero_lt_one)] with n hεn hlt
    by_contra hgt; push Not at hgt; linarith [Real.one_lt_rpow hgt hα0]
  have hzero_lim : Tendsto (fun n : ℕ ↦
      (modelLaw n α (ε n)).real {ω : SampleSpace n | (coreHubs n (ε n) ω).card = 0})
      atTop (𝓝 (Real.exp (-lam))) := by
    have hp_mem : ∀ᶠ n in atTop, 1 - (ε n) ^ α ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [hε_pos, hε_le_one] with n hεn hle1
      exact ⟨sub_nonneg.mpr (Real.rpow_le_one hεn.le hle1 hα0.le),
        sub_le_self 1 (Real.rpow_nonneg hεn.le α)⟩
    have hpow : Tendsto (fun n : ℕ ↦ (1 - (ε n) ^ α) ^ n) atTop (𝓝 (Real.exp (-lam))) :=
      (ProbabilityTheory.tendsto_pow_exp_neg_iff_tendsto_mul_one_sub hp_mem).mpr
        (by simpa [sub_sub_self] using hε_lim)
    refine hpow.congr' ?_
    filter_upwards [hε_pos, hε_le_one] with n hεn hle1
    exact (modelLaw_real_card_coreHubs_eq_zero hα0 hεn hle1).symm
  have hq_lim : Tendsto q atTop (𝓝 L) := by
    have hcompl : q = fun n ↦ 1 -
        (modelLaw n α (ε n)).real {ω : SampleSpace n | (coreHubs n (ε n) ω).card = 0} := by
      ext n
      have hm : MeasurableSet {ω : SampleSpace n | (coreHubs n (ε n) ω).card = 0} :=
        (measurable_card_coreHubs n (ε n)) (measurableSet_singleton 0)
      have hset : {ω : SampleSpace n | (coreHubs n (ε n) ω).Nonempty} =
          ({ω : SampleSpace n | (coreHubs n (ε n) ω).card = 0})ᶜ := by
        ext ω
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
          Finset.nonempty_iff_ne_empty, ne_eq, Finset.card_eq_zero]
      dsimp only [q]; rw [hset, measureReal_compl hm, probReal_univ]
    rw [hcompl]; exact tendsto_const_nhds.sub hzero_lim
  have hqp : ∀ᶠ n in atTop, q n ≤ p n := by
    filter_upwards [eventually_ge_atTop 1, hε_pos] with n hn hεn
    have hb := coreHubs_nonempty_le_diam_le_two_le_connected hn (α := α) hεn
    exact hb.1.trans hb.2
  let Y : (n : ℕ) → SampleSpace n → ℝ := fun n ω ↦
    1 - (largestComponentCard ω.2 : ℝ) / (n : ℝ)
  have hY_meas (n : ℕ) : Measurable (Y n) :=
    measurable_const.sub (((Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦
      (largestComponentCard G : ℝ))).comp measurable_snd).div_const _)
  have hcomp := (tendstoInDistribution_largestComponentCard_div_of_tendsto
    hα0 hα1 hlam hε_pos hε_lim).continuous_comp
    (g := fun x : ℝ ↦ 1 - x) (continuous_const.sub continuous_id)
  have hZ_eq : ((fun x : ℝ ↦ 1 - x) ∘ fun μ : PPPSpace ↦ 1 - xiRV α μ) = xiRV α := by
    ext μ; dsimp only [Function.comp_apply]; ring
  have hxi_aem : AEMeasurable (xiRV α) (pppLaw α lam : Measure PPPSpace) :=
    hZ_eq ▸ hcomp.aemeasurable_limit
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(modelLaw n α (ε n)).map (Y n),
      (Measure.isProbabilityMeasure_map_iff (hY_meas n).aemeasurable).mpr inferInstance⟩
  let μ : ProbabilityMeasure ℝ := ⟨(pppLaw α lam : Measure PPPSpace).map (xiRV α),
    (Measure.isProbabilityMeasure_map_iff hxi_aem).mpr inferInstance⟩
  have hlim_eq : (⟨(pppLaw α lam : Measure PPPSpace).map
      ((fun x : ℝ ↦ 1 - x) ∘ fun μ : PPPSpace ↦ 1 - xiRV α μ),
      (Measure.isProbabilityMeasure_map_iff hcomp.aemeasurable_limit).mpr inferInstance⟩ :
      ProbabilityMeasure ℝ) = μ := ProbabilityMeasure.toMeasure_injective (by simp [μ, hZ_eq])
  have hμ_tendsto : Tendsto μs atTop (𝓝 μ) := hlim_eq ▸ hcomp.tendsto
  have hμs_eq : ∀ᶠ n in atTop, ((μs n) ({0} : Set ℝ) : ℝ) = p n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hset : Y n ⁻¹' ({0} : Set ℝ) = {ω : SampleSpace n | ω.2.Connected} := by
      ext ω; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq, Y, sub_eq_zero,
        eq_comm (a := (1 : ℝ)), div_eq_one_iff_eq hn_ne, Nat.cast_inj,
        largestComponentCard_eq_iff_connected hn ω.2]
    change ((modelLaw n α (ε n)).map (Y n)).real {0} = p n
    rw [map_measureReal_apply (hY_meas n) (measurableSet_singleton 0), hset]
  have hμ_eq : ((μ ({0} : Set ℝ) : ℝ)) = L := by
    have hm_xi : Measurable (xiRV α) := by
      have heq : xiRV α = giantCompFunctional α := funext (xiRV_def α)
      rw [heq]; exact measurable_giantCompFunctional α
    have hpre : xiRV α ⁻¹' ({0} : Set ℝ) = {ν : PPPSpace | giantCompFunctional α ν = 0} := by
      ext ν; change xiRV α ν = 0 ↔ giantCompFunctional α ν = 0; rw [xiRV_def]
    change ((pppLaw α lam : Measure PPPSpace).map (xiRV α)).real {0} = L
    rw [map_measureReal_apply hm_xi (measurableSet_singleton 0), hpre,
      measureReal_giantCompFunctional_eq_zero hα0 hα1 hlam]
  rw [Metric.tendsto_nhds]
  intro r hr
  have hL_nn : 0 ≤ L := by
    dsimp only [L]; linarith [Real.exp_le_one_iff.mpr (by linarith : -lam ≤ 0)]
  let c : ℝ≥0 := Real.toNNReal (L + r)
  have hc_real : (c : ℝ) = L + r := Real.coe_toNNReal (L + r) (by linarith)
  have hμ_lt_c : (μ : Measure ℝ) ({0} : Set ℝ) < (c : ENNReal) := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_lt_coe]
    exact NNReal.coe_lt_coe.mp (by rw [hμ_eq, hc_real]; linarith)
  have hnn := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    hμ_tendsto (isClosed_singleton (x := (0 : ℝ)))
  have hub_ev : ∀ᶠ n in atTop, p n < L + r := by
    filter_upwards [hμs_eq, eventually_lt_of_limsup_lt (hnn.trans_lt hμ_lt_c)] with n hpn hlt
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_lt_coe] at hlt
    rw [← hpn, ← hc_real]; exact NNReal.coe_lt_coe.mpr hlt
  have hlb_ev : ∀ᶠ n in atTop, L - r < p n := by
    filter_upwards [(Metric.tendsto_nhds.mp hq_lim) r hr, hqp] with n hq hle
    rw [Real.dist_eq, abs_lt] at hq; linarith
  filter_upwards [hlb_ev, hub_ev] with n hlb hub
  rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

/-- **Theorem 4** under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_connected_infinite_mean {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real {ω : SampleSpace n | ω.2.Connected})
      atTop (𝓝 (1 - Real.exp (-lam))) :=
  tendsto_connected_of_rpow_mul_tendsto hα0 hα1 hlam
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_natCast_mul_canonicalEps_rpow_gc hα0 hlam)

/-- **Theorem 4** on the marginal graph law `graphLaw`. -/
theorem tendsto_graphLaw_connected_infinite_mean {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        (graphLaw n α (canonicalEps α lam n)).real {G : SimpleGraph (Fin n) | G.Connected})
      atTop (𝓝 (1 - Real.exp (-lam))) := by
  refine (tendsto_connected_infinite_mean hα0 hα1 hlam).congr fun n ↦ ?_
  rw [graphLaw_def, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]; rfl

end Papers.arxiv_2610_29564
