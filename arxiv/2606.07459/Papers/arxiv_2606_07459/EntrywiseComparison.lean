module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Steier, "Adjacency Spectral Radius
   Under Laplacian Sparsification: Deterministic and Probabilistic Bounds", arXiv:2606.07459,
   https://arxiv.org/abs/2606.07459. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07459.DeterministicBounds
public import Papers.arxiv_2606_07459.MatrixBernstein
public import Papers.arxiv_2606_07459.RandomGraphSpectra

import Mathlib.Probability.Independence.Integration

/-!
# Entry-Wise Sparsification and Matched-Edge-Budget Comparison

Comparison with symmetric entry-wise sparsification (`\label{sec:comparison}`:
`\label{prop:am}`) of Joshua Steier, *Adjacency Spectral Radius Under Laplacian
Sparsification: Deterministic and Probabilistic Bounds* (`arXiv:2606.07459`), formalized in Lean
under standard Lean axioms.

## Main declarations
- **Entry-wise sparsification**: `entrywiseRetentionProb`,
  `entrywiseSampleMeasure`, `entrywiseSparsifier`, `integral_card_supportGraph_entrywiseSparsifier`,
  `integral_entrywiseSparsifier_networkAdjMatrix`,
  `entrywiseSparsifier_not_isLaplacianSparsifier_probReal_ge`,
  `entrywiseSparsifier_isLaplacianSparsifier_of_eq_card_probReal_eq_one`,
  `completeGraph_fin_three_entrywise_eq_card_preserves_laplacian`,
  `not_isLaplacianSparsifier_entrywiseSparsifier_of_isTree`, `entrywiseSampleTerm`,
  `sum_entrywiseSampleTerm_eq_perturbationMatrix`, `sum_integral_sq_entrywiseSampleTerm_eq`,
  `entrywiseSparsifier_opNorm_perturbation_probReal_le`,
  `entrywiseSparsifier_opNorm_perturbation_probReal_ge`, `entrywiseSparsifier_simplified_regime`.
- **Matched-budget comparison**:
  `two_mul_card_edgeFinsetClassical_le_card_mul_maxDegreeNat`, `matchedEntrywiseParam`,
  `matchedEntrywiseParam_bounds_and_density`, `comparison_at_matched_edge_budget`,
  `delocalized_first_order_to_bernstein_ratio`, `connected_completeGraph`,
  `completeGraph_fin_512_matched_comparison_benchmark`.

## Source correspondence
- `\label{sec:comparison}`, `\label{prop:am}`: `entrywiseRetentionProb`,
  `entrywiseSampleMeasure`, `entrywiseSparsifier`,
  `integral_card_supportGraph_entrywiseSparsifier`,
  `integral_entrywiseSparsifier_networkAdjMatrix`,
  `entrywiseSparsifier_not_isLaplacianSparsifier_probReal_ge`,
  `entrywiseSparsifier_isLaplacianSparsifier_of_eq_card_probReal_eq_one`,
  `completeGraph_fin_three_entrywise_eq_card_preserves_laplacian`,
  `not_isLaplacianSparsifier_entrywiseSparsifier_of_isTree`, `entrywiseSampleTerm`,
  `sum_entrywiseSampleTerm_eq_perturbationMatrix`, `sum_integral_sq_entrywiseSampleTerm_eq`,
  `entrywiseSparsifier_opNorm_perturbation_probReal_le`,
  `entrywiseSparsifier_opNorm_perturbation_probReal_ge`, `entrywiseSparsifier_simplified_regime`.
- `\label{prop:comparison}`: `two_mul_card_edgeFinsetClassical_le_card_mul_maxDegreeNat`,
  `matchedEntrywiseParam`, `matchedEntrywiseParam_bounds_and_density`,
  `comparison_at_matched_edge_budget`, `delocalized_first_order_to_bernstein_ratio`,
  `connected_completeGraph`, `completeGraph_fin_512_matched_comparison_benchmark`.

## Formalization Notes
In `\label{prop:am}` (`arXiv:2606.07459`, `revised31326.tex`, lines 1431 and 1441–1442), the
statement allows $1 \le s \le n$ and asserts unconditionally that the entry-wise sparsifier $H$
*"does not preserve the Laplacian in the $(1 \pm \varepsilon)$ sense."* At the upper boundary
$s = n$ ($p = 1$, rescaling factor $n / s = 1$), every edge of $G$ is retained with probability $1$
and unit conductance, so `entrywiseSparsifier` agrees almost surely (and deterministically at
`fun _ ↦ true`) with `G.resistorNetwork 1` and preserves the $(1 \pm \varepsilon)$-Laplacian
condition with probability $1$ for every $\varepsilon \ge 0$
(`entrywiseSparsifier_isLaplacianSparsifier_of_eq_card_probReal_eq_one`, witnessed on $K_3$ at
$s = 3$, $\varepsilon = 1 / 2$ by
`completeGraph_fin_three_entrywise_eq_card_preserves_laplacian`). The positive-probability failure
guarantee holds on the strict upper-boundary regime $0 < s < n$
(`entrywiseSparsifier_not_isLaplacianSparsifier_probReal_ge`).
-/

public section

open ElectricalNetwork Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_07459

/-! ### 1. Symmetric Entry-Wise Graph Sparsification (after Achlioptas–McSherry) -/

/-- Edge-retention probability $p = s / |V| \in [0, 1]$ for symmetric entry-wise sparsification
with parameter $0 \le s \le |V|$. -/
noncomputable def entrywiseRetentionProb (V : Type*) [Fintype V] {s : ℝ} (hs0 : 0 ≤ s)
    (hsn : s ≤ (Fintype.card V : ℝ)) : unitInterval :=
  ⟨s / (Fintype.card V : ℝ), div_nonneg hs0 (Nat.cast_nonneg _), by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · simp [h0]
    · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr hsn⟩

theorem entrywiseRetentionProb_def (V : Type*) [Fintype V] {s : ℝ} (hs0 : 0 ≤ s)
    (hsn : s ≤ (Fintype.card V : ℝ)) :
    (entrywiseRetentionProb V hs0 hsn : ℝ) = s / (Fintype.card V : ℝ) := by rfl

@[simp, grind =] theorem coe_entrywiseRetentionProb (V : Type*) [Fintype V] {s : ℝ} (hs0 : 0 ≤ s)
    (hsn : s ≤ (Fintype.card V : ℝ)) :
    ((entrywiseRetentionProb V hs0 hsn : unitInterval) : ℝ) = s / (Fintype.card V : ℝ) := by rfl

section EntrywiseSparsification

variable {V : Type*} [Fintype V]

/-- Product Bernoulli probability measure on `GraphEdge G → Bool` retaining each edge of `G`
independently with probability $p = s / |V|$. -/
noncomputable def entrywiseSampleMeasure (G : SimpleGraph V) {s : ℝ} (hs0 : 0 ≤ s)
    (hsn : s ≤ (Fintype.card V : ℝ)) : Measure (GraphEdge G → Bool) :=
  Measure.pi fun _ : GraphEdge G ↦
    (bernoulliUnitPMF (entrywiseRetentionProb V hs0 hsn)).toMeasure

theorem entrywiseSampleMeasure_def (G : SimpleGraph V) {s : ℝ} (hs0 : 0 ≤ s)
    (hsn : s ≤ (Fintype.card V : ℝ)) :
    entrywiseSampleMeasure G hs0 hsn =
      Measure.pi fun _ : GraphEdge G ↦
        (bernoulliUnitPMF (entrywiseRetentionProb V hs0 hsn)).toMeasure := by rfl

/-- `entrywiseSampleMeasure G hs0 hsn` is a probability measure. -/
instance instIsProbabilityMeasureEntrywiseSampleMeasure (G : SimpleGraph V) {s : ℝ} (hs0 : 0 ≤ s)
    (hsn : s ≤ (Fintype.card V : ℝ)) :
    IsProbabilityMeasure (entrywiseSampleMeasure G hs0 hsn) := by
  rw [entrywiseSampleMeasure_def]; infer_instance

/-- Symmetric entry-wise sparsifier assigning rescaled conductance $|V| / s$ to each retained edge
of `G` (`ω e = true`) and `0` otherwise. -/
noncomputable def entrywiseSparsifier (G : SimpleGraph V) {s : ℝ} (hs0 : 0 < s)
    (ω : GraphEdge G → Bool) : ResistorNetwork V where
  conductance u v :=
    let _ := Classical.decRel G.Adj
    if h : G.Adj u v then
      if ω ⟨s(u, v), mem_edgeFinsetClassical.mpr h⟩ then (Fintype.card V : ℝ) / s else 0
    else 0
  conductance_symm u v := by
    classical
    by_cases hadj : G.Adj u v
    · have heq : (⟨s(u, v), mem_edgeFinsetClassical.mpr hadj⟩ : GraphEdge G) =
          ⟨s(v, u), mem_edgeFinsetClassical.mpr hadj.symm⟩ := GraphEdge.ext Sym2.eq_swap
      simp [hadj, hadj.symm, heq]
    · simp [hadj, show ¬ G.Adj v u from fun h ↦ hadj h.symm]
  conductance_self v := by simp
  conductance_nonneg u v := by
    classical
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceDIte]; split_ifs
      exacts [div_nonneg (Nat.cast_nonneg _) hs0.le, le_rfl]
    · simp [hadj]

@[simp, grind =] theorem entrywiseSparsifier_conductance_of_adj {G : SimpleGraph V} {s : ℝ}
    (hs0 : 0 < s) (ω : GraphEdge G → Bool) {u v : V} (hadj : G.Adj u v) :
    (entrywiseSparsifier G hs0 ω).conductance u v =
      if ω ⟨s(u, v), mem_edgeFinsetClassical.mpr hadj⟩ then (Fintype.card V : ℝ) / s else 0 := by
  classical
  change (if h : G.Adj u v then
    if ω ⟨s(u, v), mem_edgeFinsetClassical.mpr h⟩ then _ else 0 else 0) = _
  simp [hadj]

@[simp, grind =] theorem entrywiseSparsifier_conductance_of_not_adj {G : SimpleGraph V} {s : ℝ}
    (hs0 : 0 < s) (ω : GraphEdge G → Bool) {u v : V} (hnadj : ¬ G.Adj u v) :
    (entrywiseSparsifier G hs0 ω).conductance u v = 0 := by
  classical
  change (if h : G.Adj u v then
    if ω ⟨s(u, v), mem_edgeFinsetClassical.mpr h⟩ then (Fintype.card V : ℝ) / s else 0 else 0) = 0
  simp [hnadj]

private lemma integral_eval_entrywiseSampleMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (G : SimpleGraph V) {s : ℝ} (hs0 : 0 ≤ s)
    (hsn : s ≤ (Fintype.card V : ℝ)) (e : GraphEdge G) (g : Bool → E) :
    ∫ ω : GraphEdge G → Bool, g (ω e) ∂(entrywiseSampleMeasure G hs0 hsn) =
      (s / (Fintype.card V : ℝ)) • g true + (1 - s / (Fintype.card V : ℝ)) • g false := by
  have hmp := measurePreserving_eval
    (fun _ : GraphEdge G ↦
      (bernoulliUnitPMF (entrywiseRetentionProb V hs0 hsn)).toMeasure) e
  have heval : ∫ ω : GraphEdge G → Bool, g (ω e) ∂(entrywiseSampleMeasure G hs0 hsn) =
      ∫ b, g b ∂(bernoulliUnitPMF (entrywiseRetentionProb V hs0 hsn)).toMeasure := by
    rw [entrywiseSampleMeasure_def]; conv_rhs => rw [← hmp.map_eq]
    exact (integral_map (measurable_pi_apply e).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable).symm
  rw [heval, integral_bernoulliUnitPMF, coe_entrywiseRetentionProb]

/-- Expected retained edge count of `entrywiseSparsifier G hs0 ω` for $0 < s \le |V|$:
$\mathbb{E}[|E(H)|] = |E(G)| \cdot (s / |V|)$. -/
theorem integral_card_supportGraph_entrywiseSparsifier (G : SimpleGraph V) {s : ℝ} (hs0 : 0 < s)
    (hsn : s ≤ (Fintype.card V : ℝ)) :
    ∫ ω, ((edgeFinsetClassical (entrywiseSparsifier G hs0 ω).supportGraph).card : ℝ)
        ∂(entrywiseSampleMeasure G hs0.le hsn) =
      ((edgeFinsetClassical G).card : ℝ) * (s / (Fintype.card V : ℝ)) := by
  classical
  have hns_pos : 0 < (Fintype.card V : ℝ) / s := div_pos (hs0.trans_le hsn) hs0
  have hcard_eq : ∀ ω : GraphEdge G → Bool,
      ((edgeFinsetClassical (entrywiseSparsifier G hs0 ω).supportGraph).card : ℝ) =
        ∑ e : GraphEdge G, if ω e then (1 : ℝ) else 0 := fun ω ↦ by
    have hset : edgeFinsetClassical (entrywiseSparsifier G hs0 ω).supportGraph =
        (Finset.univ.filter fun e : GraphEdge G ↦ ω e = true).map
          ⟨GraphEdge.val, fun _ _ h ↦ GraphEdge.ext h⟩ := by
      ext e₀; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      induction e₀ using Sym2.ind with
      | _ u v =>
        rw [mem_edgeFinsetClassical, SimpleGraph.mem_edgeSet, ResistorNetwork.supportGraph_adj]
        by_cases hadj : G.Adj u v
        · rw [entrywiseSparsifier_conductance_of_adj hs0 ω hadj]
          refine ⟨fun hpos ↦ ⟨⟨s(u, v), mem_edgeFinsetClassical.mpr hadj⟩,
            Bool.eq_true_of_not_eq_false fun hf ↦ by simp [hf] at hpos, rfl⟩, ?_⟩
          rintro ⟨e, hb, heq⟩; change e.val = s(u, v) at heq
          rw [show (⟨s(u, v), mem_edgeFinsetClassical.mpr hadj⟩ : GraphEdge G) = e from
            GraphEdge.ext heq.symm, hb]; simp [hns_pos]
        · rw [entrywiseSparsifier_conductance_of_not_adj hs0 ω hadj]
          exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun ⟨e, _, heq⟩ ↦ by
            change e.val = s(u, v) at heq
            exact False.elim (hadj (mem_edgeFinsetClassical.mp (heq ▸ e.property)))⟩
    rw [hset, Finset.card_map, ← Finset.sum_boole]
  simp_rw [hcard_eq, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ e : GraphEdge G,
      ∫ ω, (if ω e then (1 : ℝ) else 0) ∂(entrywiseSampleMeasure G hs0.le hsn) =
        s / (Fintype.card V : ℝ) := fun e ↦ by
    rw [integral_eval_entrywiseSampleMeasure G hs0.le hsn e (fun b ↦ if b then (1 : ℝ) else 0)]
    simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, GraphEdge.card_eq G, nsmul_eq_mul]

/-- Unbiasedness $\mathbb{E}[A_H] = A_G$ of symmetric entry-wise graph sparsification. -/
theorem integral_entrywiseSparsifier_networkAdjMatrix [DecidableEq V] (G : SimpleGraph V) {s : ℝ}
    (hs0 : 0 < s) (hsn : s ≤ (Fintype.card V : ℝ)) :
    ∫ ω, networkAdjMatrix (entrywiseSparsifier G hs0 ω) ∂(entrywiseSampleMeasure G hs0.le hsn) =
      adjMatrixReal G := by
  have hn_pos : 0 < (Fintype.card V : ℝ) := hs0.trans_le hsn
  ext u v
  let ev : Matrix V V ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M u v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine (ev.integral_comp_comm Integrable.of_finite).symm.trans ?_
  simp_rw [show ∀ ω, ev (networkAdjMatrix (entrywiseSparsifier G hs0 ω)) =
    (entrywiseSparsifier G hs0 ω).conductance u v from fun _ ↦ networkAdjMatrix_apply _ u v]
  by_cases hadj : G.Adj u v
  · simp_rw [entrywiseSparsifier_conductance_of_adj hs0 _ hadj, adjMatrixReal_apply_of_adj hadj]
    rw [integral_eval_entrywiseSampleMeasure G hs0.le hsn
      ⟨s(u, v), mem_edgeFinsetClassical.mpr hadj⟩
      (fun b ↦ if b then (Fintype.card V : ℝ) / s else 0)]
    simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_zero, add_zero]
    field_simp [hs0.ne', hn_pos.ne']
  · simp_rw [entrywiseSparsifier_conductance_of_not_adj hs0 _ hadj,
      adjMatrixReal_apply_of_not_adj hadj]; simp

/-- **Failure of $(1 \pm \varepsilon)$-Laplacian preservation under entry-wise sparsification**:
for any graph `G` with at least one edge, $0 < s < |V|$, and $\varepsilon < 1$, entry-wise
sparsification fails to be a $(1 \pm \varepsilon)$-Laplacian sparsifier with probability at least
$(1 - s / |V|)^{|E(G)|} > 0$. -/
theorem entrywiseSparsifier_not_isLaplacianSparsifier_probReal_ge {G : SimpleGraph V}
    (hedge : ∃ u v : V, G.Adj u v) {s ε : ℝ} (hs0 : 0 < s) (hsn : s < (Fintype.card V : ℝ))
    (hε1 : ε < 1) :
    0 < (1 - s / (Fintype.card V : ℝ)) ^ (edgeFinsetClassical G).card ∧
      (1 - s / (Fintype.card V : ℝ)) ^ (edgeFinsetClassical G).card ≤
        (entrywiseSampleMeasure G hs0.le hsn.le).real
          {ω | ¬ IsLaplacianSparsifier G (entrywiseSparsifier G hs0 ω) ε} := by
  obtain ⟨u₀, v₀, hadj₀⟩ := hedge
  have h1sub_pos : 0 < 1 - s / (Fintype.card V : ℝ) :=
    sub_pos.mpr ((div_lt_one (hs0.trans hsn)).mpr hsn)
  refine ⟨pow_pos h1sub_pos _, ?_⟩
  let ω₀ : GraphEdge G → Bool := fun _ ↦ false
  have hnot_sp : ¬ IsLaplacianSparsifier G (entrywiseSparsifier G hs0 ω₀) ε := fun hsp ↦ by
    have hdeg_lo := (degree_bounds_of_isLaplacianSparsifier hsp u₀).1
    have hdegH : networkDegree (entrywiseSparsifier G hs0 ω₀) u₀ = 0 := by
      rw [networkDegree_def]; refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw : G.Adj u₀ w <;> simp [ω₀, hw]
    have hdegG_pos : 0 < (degreeNat G u₀ : ℝ) := by
      classical rw [degreeNat_eq]; exact Nat.cast_pos.mpr hadj₀.degree_pos_left
    rw [hdegH] at hdeg_lo; nlinarith
  refine le_trans ?_ (measureReal_mono fun _ hω ↦ Set.mem_singleton_iff.mp hω ▸ hnot_sp)
  have hsing : ({ω₀} : Set (GraphEdge G → Bool)) = Set.univ.pi fun _ ↦ {false} := by
    ext ω; simp [ω₀, funext_iff]
  have hfalse : (bernoulliUnitPMF (entrywiseRetentionProb V hs0.le hsn.le)).toMeasure {false} =
      ENNReal.ofReal (1 - s / (Fintype.card V : ℝ)) := by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      bernoulliUnitPMF_apply_false, coe_entrywiseRetentionProb]
  rw [measureReal_def, hsing, entrywiseSampleMeasure_def, Measure.pi_pi]
  simp_rw [hfalse, Finset.prod_const, Finset.card_univ, GraphEdge.card_eq G]
  rw [← ENNReal.ofReal_pow h1sub_pos.le, ENNReal.toReal_ofReal (pow_nonneg h1sub_pos.le _)]

/-- At the upper parameter boundary $s = |V|$, the all-retained configuration `fun _ ↦ true`
recovers `G.resistorNetwork 1`. -/
theorem entrywiseSparsifier_allTrue_eq_resistorNetwork_one [Nonempty V] (G : SimpleGraph V)
    {s : ℝ} (hs0 : 0 < s) (hs_eq : s = (Fintype.card V : ℝ)) :
    entrywiseSparsifier G hs0 (fun _ ↦ true) = G.resistorNetwork 1 := by
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  ext u v; by_cases hadj : G.Adj u v
  · rw [entrywiseSparsifier_conductance_of_adj hs0 _ hadj,
      resistorNetwork_one_conductance_of_adj hadj]
    simp only [↓reduceIte]; rw [hs_eq, div_self hn_pos.ne']
  · rw [entrywiseSparsifier_conductance_of_not_adj hs0 _ hadj,
      resistorNetwork_one_conductance_of_not_adj hadj]

private lemma isLaplacianSparsifier_resistorNetwork_one (G : SimpleGraph V) {ε : ℝ}
    (hε0 : 0 ≤ ε) : IsLaplacianSparsifier G (G.resistorNetwork 1) ε := by
  have hsc : (G.resistorNetwork 1).scale 1 zero_le_one = G.resistorNetwork 1 := by ext; simp
  exact hsc ▸ isLaplacianSparsifier_scale_resistorNetwork_one G zero_le_one (by linarith)
    (by linarith)

/-- **Upper-boundary $(s = |V|)$ Laplacian preservation under entry-wise sparsification**: at
$s = |V|$ ($p = 1$) on a nonempty finite vertex set, every edge of `G` is retained with
probability $1$ and unit conductance, so `entrywiseSparsifier` is a
$(1 \pm \varepsilon)$-Laplacian sparsifier with probability $1$ for every $\varepsilon \ge 0$. -/
theorem entrywiseSparsifier_isLaplacianSparsifier_of_eq_card_probReal_eq_one [Nonempty V]
    (G : SimpleGraph V) {s ε : ℝ} (hs0 : 0 < s) (hsn : s ≤ (Fintype.card V : ℝ))
    (hs_eq : s = (Fintype.card V : ℝ)) (hε0 : 0 ≤ ε) :
    (entrywiseSampleMeasure G hs0.le hsn).real
      {ω | IsLaplacianSparsifier G (entrywiseSparsifier G hs0 ω) ε} = 1 := by
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let ω₁ : GraphEdge G → Bool := fun _ ↦ true
  have hsp_true : IsLaplacianSparsifier G (entrywiseSparsifier G hs0 ω₁) ε :=
    (entrywiseSparsifier_allTrue_eq_resistorNetwork_one G hs0 hs_eq).symm ▸
      isLaplacianSparsifier_resistorNetwork_one G hε0
  have hsing : ({ω₁} : Set (GraphEdge G → Bool)) = Set.univ.pi fun _ ↦ {true} := by
    ext ω; simp [ω₁, funext_iff]
  have htrue : (bernoulliUnitPMF (entrywiseRetentionProb V hs0.le hsn)).toMeasure {true} = 1 := by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      bernoulliUnitPMF_apply_true, coe_entrywiseRetentionProb, hs_eq, div_self hn_pos.ne',
      ENNReal.ofReal_one]
  have hmeas_one : (entrywiseSampleMeasure G hs0.le hsn).real {ω₁} = 1 := by
    rw [measureReal_def, hsing, entrywiseSampleMeasure_def, Measure.pi_pi]; simp [htrue]
  exact le_antisymm measureReal_le_one
    (hmeas_one ▸ measureReal_mono fun _ hω ↦ Set.mem_singleton_iff.mp hω ▸ hsp_true)

/-- **Concrete `\label{prop:am}` boundary witness on $K_3$ at $s = n = 3$**: for
`G = SimpleGraph.completeGraph (Fin 3)`, $s = 3 = |V|$, and $\varepsilon = 1 / 2 \in (0, 1)$, all
parameter hypotheses of `\label{prop:am}` hold, yet `entrywiseSparsifier` recovers
`G.resistorNetwork 1` at `fun _ ↦ true` and preserves the $(1 \pm \varepsilon)$-Laplacian
condition with probability $1$ (and failure probability $0$). -/
theorem completeGraph_fin_three_entrywise_eq_card_preserves_laplacian :
    let G : SimpleGraph (Fin 3) := SimpleGraph.completeGraph (Fin 3)
    let s : ℝ := 3
    let ε : ℝ := 1 / 2
    1 ≤ s ∧ s = (Fintype.card (Fin 3) : ℝ) ∧ G.Connected ∧ (∃ u v : Fin 3, G.Adj u v) ∧
      0 ≤ ε ∧ ε < 1 ∧
      ∃ (hs0 : 0 < s) (hsn : s ≤ (Fintype.card (Fin 3) : ℝ)),
        IsLaplacianSparsifier G (entrywiseSparsifier G hs0 (fun _ ↦ true)) ε ∧
        (entrywiseSampleMeasure G hs0.le hsn).real
          {ω | IsLaplacianSparsifier G (entrywiseSparsifier G hs0 ω) ε} = 1 ∧
        (entrywiseSampleMeasure G hs0.le hsn).real
          {ω | ¬ IsLaplacianSparsifier G (entrywiseSparsifier G hs0 ω) ε} = 0 := by
  intro G s ε
  have hs0 : 0 < s := by norm_num [s]
  have hs_eq : s = (Fintype.card (Fin 3) : ℝ) := by simp [s]
  have hε0 : 0 ≤ ε := by norm_num [ε]
  have hprob1 := entrywiseSparsifier_isLaplacianSparsifier_of_eq_card_probReal_eq_one
    G hs0 hs_eq.le hs_eq hε0
  have hprob0 : (entrywiseSampleMeasure G hs0.le hs_eq.le).real
      {ω | ¬ IsLaplacianSparsifier G (entrywiseSparsifier G hs0 ω) ε} = 0 := by
    rw [show {ω | ¬ IsLaplacianSparsifier G (entrywiseSparsifier G hs0 ω) ε} =
        ({ω | IsLaplacianSparsifier G (entrywiseSparsifier G hs0 ω) ε})ᶜ from rfl,
      measureReal_compl MeasurableSet.of_discrete, probReal_univ, hprob1, sub_self]
  exact ⟨by norm_num [s], hs_eq, SimpleGraph.connected_top, ⟨0, 1, by decide⟩, hε0,
    by norm_num [ε], hs0, hs_eq.le, (entrywiseSparsifier_allTrue_eq_resistorNetwork_one G hs0
      hs_eq).symm ▸ isLaplacianSparsifier_resistorNetwork_one G hε0, hprob1, hprob0⟩

/-- **Deterministic failure on trees in the sparse regime**: on any nontrivial tree `T`, whenever
$\varepsilon < 1$ and $0 < s < |V| / (1 + \varepsilon)$, *no* realization of `entrywiseSparsifier`
is a $(1 \pm \varepsilon)$-Laplacian sparsifier of `T`. -/
theorem not_isLaplacianSparsifier_entrywiseSparsifier_of_isTree [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) {s ε : ℝ} (hs0 : 0 < s) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hsparse : s < (Fintype.card V : ℝ) / (1 + ε)) (ω : GraphEdge T → Bool) :
    ¬ IsLaplacianSparsifier T (entrywiseSparsifier T hs0 ω) ε := by
  intro hsp
  have hrew := (isTree_isLaplacianSparsifier_iff_isReweightingSparsifier hT).mp hsp
  obtain ⟨u₀⟩ := hT.connected.nonempty; obtain ⟨v₀, huv_ne⟩ := exists_ne u₀
  obtain ⟨w⟩ := hT.connected u₀ v₀
  cases w with
  | nil => exact huv_ne.symm rfl
  | @cons _ b _ hadj _ =>
    obtain ⟨hlo, hhi⟩ := ((isReweightingSparsifier_iff T _ ε).mp hrew).2 u₀ b hadj
    rw [entrywiseSparsifier_conductance_of_adj hs0 ω hadj] at hlo hhi
    cases hb : ω ⟨s(u₀, b), mem_edgeFinsetClassical.mpr hadj⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hlo; linarith
    · simp only [hb, ↓reduceIte] at hhi
      have hm := (lt_div_iff₀ (by linarith : 0 < 1 + ε)).mp hsparse
      linarith [(lt_div_iff₀ hs0).mpr (by linarith : (1 + ε) * s < (Fintype.card V : ℝ))]

/-- Single-edge centered matrix summand
$Z_e(\omega) = (\mathbf{1}_{\omega(e)} \frac{|V|}{s} - 1) P_e$ for symmetric entry-wise
sparsification. -/
noncomputable def entrywiseSampleTerm (G : SimpleGraph V) (s : ℝ)
    (ω : GraphEdge G → Bool) (e : GraphEdge G) : Matrix V V ℝ :=
  ((if ω e then (Fintype.card V : ℝ) / s else 0) - 1) • edgeAdjMatrix e.val
theorem entrywiseSampleTerm_def (G : SimpleGraph V) (s : ℝ)
    (ω : GraphEdge G → Bool) (e : GraphEdge G) :
    entrywiseSampleTerm G s ω e =
      ((if ω e then (Fintype.card V : ℝ) / s else 0) - 1) • edgeAdjMatrix e.val := by rfl
@[simp, grind =] theorem entrywiseSampleTerm_apply (G : SimpleGraph V) (s : ℝ)
    (ω : GraphEdge G → Bool) (e : GraphEdge G) (u v : V) :
    entrywiseSampleTerm G s ω e u v =
      ((if ω e then (Fintype.card V : ℝ) / s else 0) - 1) * edgeAdjMatrix e.val u v := by rfl

/-- Sum decomposition $\sum_{e \in E(G)} Z_e(\omega) = A_H - A_G$. -/
theorem sum_entrywiseSampleTerm_eq_perturbationMatrix (G : SimpleGraph V) {s : ℝ} (hs0 : 0 < s)
    (ω : GraphEdge G → Bool) :
    ∑ e : GraphEdge G, entrywiseSampleTerm G s ω e =
      perturbationMatrix G (entrywiseSparsifier G hs0 ω) := by
  classical
  ext i j; rw [Matrix.sum_apply, perturbationMatrix_apply]
  simp_rw [entrywiseSampleTerm_apply, sub_mul, one_mul]; rw [Finset.sum_sub_distrib]
  rw [show ∑ e : GraphEdge G, edgeAdjMatrix e.val i j = adjMatrixReal G i j by
    rw [← Matrix.sum_apply, GraphEdge.sum_eq_sum_edgeFinsetClassical G edgeAdjMatrix,
      sum_edgeAdjMatrix_eq_adjMatrixReal]]
  congr 1; by_cases hadj : G.Adj i j
  · let e₀ : GraphEdge G := ⟨s(i, j), mem_edgeFinsetClassical.mpr hadj⟩
    rw [entrywiseSparsifier_conductance_of_adj hs0 ω hadj, Finset.sum_eq_single e₀]
    · simp [e₀, edgeAdjMatrix_apply, G.ne_of_adj hadj]
    · intro e _ hne
      simp [edgeAdjMatrix_apply, show s(i, j) ≠ e.val from fun h ↦ hne (GraphEdge.ext h.symm)]
    · exact fun hnot ↦ absurd (Finset.mem_univ e₀) hnot
  · rw [entrywiseSparsifier_conductance_of_not_adj hs0 ω hadj]
    exact Finset.sum_eq_zero fun e _ ↦ by
      simp [edgeAdjMatrix_apply,
        show s(i, j) ≠ e.val from fun h ↦ hadj (mem_edgeFinsetClassical.mp (h ▸ e.property))]

/-- Mutual independence of the edge summands `e ↦ entrywiseSampleTerm G s · e`. -/
theorem iIndepFun_entrywiseSampleTerm (G : SimpleGraph V) {s : ℝ} (hs0 : 0 ≤ s)
    (hsn : s ≤ (Fintype.card V : ℝ)) :
    iIndepFun (fun e ω ↦ entrywiseSampleTerm G s ω e) (entrywiseSampleMeasure G hs0 hsn) :=
  entrywiseSampleMeasure_def G hs0 hsn ▸ (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
    (fun (e : GraphEdge G) (b : Bool) ↦
      ((if b then (Fintype.card V : ℝ) / s else 0) - 1) • edgeAdjMatrix e.val)
    (fun _ ↦ measurable_of_finite _)

/-- Matrix-valued centering $\mathbb{E}[Z_e] = 0$ of `entrywiseSampleTerm`. -/
theorem integral_entrywiseSampleTerm_eq_zero [DecidableEq V] (G : SimpleGraph V) {s : ℝ}
    (hs0 : 0 < s) (hsn : s ≤ (Fintype.card V : ℝ)) (e : GraphEdge G) :
    ∫ ω, entrywiseSampleTerm G s ω e ∂(entrywiseSampleMeasure G hs0.le hsn) = 0 := by
  have hn_pos : 0 < (Fintype.card V : ℝ) := hs0.trans_le hsn
  have heval := integral_eval_entrywiseSampleMeasure G hs0.le hsn e
    (fun b ↦ ((if b then (Fintype.card V : ℝ) / s else 0) - 1) • edgeAdjMatrix e.val)
  change ∫ ω, entrywiseSampleTerm G s ω e ∂(entrywiseSampleMeasure G hs0.le hsn) = _ at heval
  rw [heval]; simp only [↓reduceIte, Bool.false_eq_true, zero_sub, smul_smul, ← add_smul]
  rw [show (s / (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) / s - 1) +
      (1 - s / (Fintype.card V : ℝ)) * (-1) = 0 by
    field_simp [hs0.ne', hn_pos.ne']; ring, zero_smul]

/-- Operator-norm bound $\|Z_e(\omega)\| \le |V| / s$ for $0 < s \le |V|$. -/
theorem opNorm_entrywiseSampleTerm_le [DecidableEq V] (G : SimpleGraph V) {s : ℝ} (hs0 : 0 < s)
    (hsn : s ≤ (Fintype.card V : ℝ)) (ω : GraphEdge G → Bool) (e : GraphEdge G) :
    ‖entrywiseSampleTerm G s ω e‖ ≤ (Fintype.card V : ℝ) / s := by
  have h1le : 1 ≤ (Fintype.card V : ℝ) / s := (one_le_div hs0).mpr hsn
  rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with
  | _ u v =>
    rw [entrywiseSampleTerm_def, norm_smul,
      opNorm_edgeAdjMatrix_of_adj (mem_edgeFinsetClassical.mp he₀), mul_one, Real.norm_eq_abs]
    cases ω ⟨s(u, v), he₀⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_one]; exact h1le
    · simp only [↓reduceIte, abs_of_nonneg (sub_nonneg.mpr h1le)]; linarith

private lemma sum_sq_edgeAdjMatrix_eq_degMatrixReal [DecidableEq V] (G : SimpleGraph V) :
    ∑ e ∈ edgeFinsetClassical G, (edgeAdjMatrix e) ^ 2 = degMatrixReal G := by
  classical
  ext i j; rw [Matrix.sum_apply, degMatrixReal_eq, SimpleGraph.degMatrix]
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq]
    have hdiag : ∀ e : Sym2 V, ((edgeAdjMatrix e) ^ 2) i i = ∑ k : V, edgeAdjMatrix e i k :=
      fun e ↦ by
        rw [sq, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(isSymm_edgeAdjMatrix e).apply i k, edgeAdjMatrix_apply]; split_ifs <;> ring
    have hcol : ∀ k : V, ∑ e ∈ edgeFinsetClassical G, edgeAdjMatrix e i k = adjMatrixReal G i k :=
      fun k ↦ by rw [← Matrix.sum_apply, sum_edgeAdjMatrix_eq_adjMatrixReal]
    simp_rw [hdiag]; rw [Finset.sum_comm]
    simp_rw [hcol, adjMatrixReal_eq, SimpleGraph.adjMatrix_apply, G.degree_eq_sum_if_adj]
  · rw [Matrix.diagonal_apply_ne _ hij]; refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (mem_edgeFinsetClassical.mp he)
      rw [sq_edgeAdjMatrix_of_ne huv, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply,
        ite_eq_right_iff.mpr (by rintro ⟨rfl, rfl⟩; exact absurd rfl hij),
        ite_eq_right_iff.mpr (by rintro ⟨rfl, rfl⟩; exact absurd rfl hij), add_zero]

/-- Exact matrix variance identity $\sum_{e \in E(G)} \mathbb{E}[Z_e^2] = (|V| / s - 1) D_G$. -/
theorem sum_integral_sq_entrywiseSampleTerm_eq [DecidableEq V] (G : SimpleGraph V) {s : ℝ}
    (hs0 : 0 < s) (hsn : s ≤ (Fintype.card V : ℝ)) :
    ∑ e : GraphEdge G,
        ∫ ω, (entrywiseSampleTerm G s ω e) ^ 2 ∂(entrywiseSampleMeasure G hs0.le hsn) =
      ((Fintype.card V : ℝ) / s - 1) • degMatrixReal G := by
  have hn_pos : 0 < (Fintype.card V : ℝ) := hs0.trans_le hsn
  have hterm : ∀ e : GraphEdge G,
      ∫ ω, (entrywiseSampleTerm G s ω e) ^ 2 ∂(entrywiseSampleMeasure G hs0.le hsn) =
        ((Fintype.card V : ℝ) / s - 1) • (edgeAdjMatrix e.val) ^ 2 := fun e ↦ by
    have heval := integral_eval_entrywiseSampleMeasure G hs0.le hsn e
      (fun b ↦ (((if b then (Fintype.card V : ℝ) / s else 0) - 1) • edgeAdjMatrix e.val) ^ 2)
    change ∫ ω, (entrywiseSampleTerm G s ω e) ^ 2 ∂(entrywiseSampleMeasure G hs0.le hsn) = _
      at heval
    rw [heval]
    simp only [↓reduceIte, Bool.false_eq_true, zero_sub, smul_pow, smul_smul, ← add_smul]
    congr 1; field_simp [hs0.ne', hn_pos.ne']; ring
  simp_rw [hterm, ← Finset.smul_sum,
    GraphEdge.sum_eq_sum_edgeFinsetClassical G (fun e ↦ (edgeAdjMatrix e) ^ 2),
    sum_sq_edgeAdjMatrix_eq_degMatrixReal]

/-- Loewner matrix variance bound
$\sum_{e \in E(G)} \mathbb{E}[Z_e^2] \preceq \frac{|V| \Delta(G)}{s} I$. -/
theorem sum_integral_sq_entrywiseSampleTerm_le [DecidableEq V] (G : SimpleGraph V) {s : ℝ}
    (hs0 : 0 < s) (hsn : s ≤ (Fintype.card V : ℝ)) :
    ∑ e : GraphEdge G,
        ∫ ω, (entrywiseSampleTerm G s ω e) ^ 2 ∂(entrywiseSampleMeasure G hs0.le hsn) ≤
      ((Fintype.card V : ℝ) * (maxDegreeNat G : ℝ) / s) • (1 : Matrix V V ℝ) := by
  classical
  rw [sum_integral_sq_entrywiseSampleTerm_eq G hs0 hsn, Matrix.le_iff]
  have hsub : ((Fintype.card V : ℝ) * (maxDegreeNat G : ℝ) / s) • (1 : Matrix V V ℝ) -
      ((Fintype.card V : ℝ) / s - 1) • degMatrixReal G =
      Matrix.diagonal fun v : V ↦ (Fintype.card V : ℝ) * (maxDegreeNat G : ℝ) / s -
        ((Fintype.card V : ℝ) / s - 1) * (degreeNat G v : ℝ) := by
    ext i j; rw [degMatrixReal_eq, SimpleGraph.degMatrix]
    by_cases hij : i = j <;> [subst hij; skip] <;> simp [degreeNat_eq, *]
  rw [hsub]; refine Matrix.PosSemidef.diagonal fun v ↦ sub_nonneg.mpr ?_
  have h1 := mul_le_mul_of_nonneg_right (sub_le_self ((Fintype.card V : ℝ) / s) zero_le_one)
    (Nat.cast_nonneg (degreeNat G v))
  have h2 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (degreeNat_le_maxDegreeNat G v))
    (by positivity : 0 ≤ (Fintype.card V : ℝ) / s)
  linarith [show (Fintype.card V : ℝ) / s * (maxDegreeNat G : ℝ) =
    (Fintype.card V : ℝ) * (maxDegreeNat G : ℝ) / s by ring]

/-- **Entry-wise sparsification Matrix Bernstein tail bound**: for any graph `G` on
$n = |V| \ge 2$ vertices and $0 < s \le n$,
$\mathbb{P}(\|A_H - A_G\|_2 \ge 4 (\sqrt{n \Delta \log n / s} + n \log n / s)) \le 2 / n$. -/
theorem entrywiseSparsifier_opNorm_perturbation_ge_probReal_le [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) {s : ℝ} (hs0 : 0 < s) (hsn : s ≤ (Fintype.card V : ℝ)) :
    (entrywiseSampleMeasure G hs0.le hsn).real
      {ω | 4 * (Real.sqrt ((Fintype.card V : ℝ) * (maxDegreeNat G : ℝ) *
          Real.log (Fintype.card V : ℝ) / s) +
        (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / s) ≤
      ‖perturbationMatrix G (entrywiseSparsifier G hs0 ω)‖} ≤ 2 / (Fintype.card V : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ); set Δ : ℝ := (maxDegreeNat G : ℝ)
  have hn2 : 2 ≤ n := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  set B : ℝ := n / s; set σ_sq : ℝ := n * Δ / s
  set t : ℝ := 4 * (Real.sqrt (n * Δ * Real.log n / s) + n * Real.log n / s)
  have hσ_nn : 0 ≤ σ_sq := by dsimp [σ_sq, Δ]; positivity
  have ht_pos : 0 < t := by dsimp [t, Δ]; positivity
  have hmb := probReal_opNorm_sum_ge_le_two_mul_card_mul_exp
    (s_idx := (Finset.univ : Finset (GraphEdge G)))
    (iIndepFun_entrywiseSampleTerm G hs0.le hsn)
    (fun e ↦ (measurable_of_finite (fun ω ↦ entrywiseSampleTerm G s ω e)).aemeasurable)
    (div_pos hn_pos hs0).le hσ_nn ht_pos.le
    (fun e _ ↦ Filter.Eventually.of_forall fun ω ↦ (isSymm_edgeAdjMatrix e.val).smul _)
    (fun e _ ↦ integral_entrywiseSampleTerm_eq_zero G hs0 hsn e)
    (fun e _ ↦ Filter.Eventually.of_forall fun ω ↦ opNorm_entrywiseSampleTerm_le G hs0 hsn ω e)
    (sum_integral_sq_entrywiseSampleTerm_le G hs0 hsn)
  have hset : {ω | t ≤ ‖∑ e ∈ (Finset.univ : Finset (GraphEdge G)),
      entrywiseSampleTerm G s ω e‖} =
      {ω | t ≤ ‖perturbationMatrix G (entrywiseSparsifier G hs0 ω)‖} := by
    ext ω; simp only [Set.mem_ofPred_eq, sum_entrywiseSampleTerm_eq_perturbationMatrix G hs0 ω]
  rw [hset] at hmb; refine hmb.trans ?_
  have ht_ge1 : 4 * Real.sqrt (σ_sq * Real.log n) ≤ t := by
    dsimp [t, σ_sq]; rw [show n * Δ / s * Real.log n = n * Δ * Real.log n / s by ring]
    linarith [show 0 ≤ n * Real.log n / s by positivity]
  have ht_ge2 : 4 * B * Real.log n ≤ t := by
    dsimp [t, B]; rw [mul_assoc, div_mul_eq_mul_div]
    linarith [Real.sqrt_nonneg (n * Δ * Real.log n / s)]
  have hsq1 : 4 * σ_sq * Real.log n ≤ t ^ 2 / 4 := by
    have hm := pow_le_pow_left₀ (by positivity) ht_ge1 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hσ_nn hlog_pos.le)] at hm; linarith
  have hsq2 : B * t * Real.log n ≤ t ^ 2 / 4 := by nlinarith
  have h2log : 2 * Real.log n ≤ (t ^ 2 / 2) / (σ_sq + B * t / 3) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_nonneg hσ_nn hlog_pos.le, show 0 ≤ B * t * Real.log n by positivity]
  have hexp : Real.exp (-(t ^ 2 / 2) / (σ_sq + B * t / 3)) ≤ (n ^ 2)⁻¹ :=
    (Real.exp_le_exp.mpr
      (by rw [neg_div, Real.log_inv, Real.log_pow]; push_cast; linarith)).trans_eq
      (Real.exp_log (inv_pos.mpr (sq_pos_of_pos hn_pos)))
  calc 2 * (Fintype.card V : ℝ) * Real.exp (-(t ^ 2 / 2) / (σ_sq + B * t / 3))
      ≤ 2 * n * (n ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 / n := by field_simp [hn_pos.ne']

/-- Strict upper-tail corollary of `entrywiseSparsifier_opNorm_perturbation_ge_probReal_le`. -/
theorem entrywiseSparsifier_opNorm_perturbation_probReal_le [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) {s : ℝ} (hs0 : 0 < s) (hsn : s ≤ (Fintype.card V : ℝ)) :
    (entrywiseSampleMeasure G hs0.le hsn).real
      {ω | 4 * (Real.sqrt ((Fintype.card V : ℝ) * (maxDegreeNat G : ℝ) *
          Real.log (Fintype.card V : ℝ) / s) +
        (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / s) <
      ‖perturbationMatrix G (entrywiseSparsifier G hs0 ω)‖} ≤ 2 / (Fintype.card V : ℝ) :=
  (measureReal_mono fun _ hω ↦ by rw [Set.mem_ofPred_eq] at hω ⊢; exact le_of_lt hω).trans
    (entrywiseSparsifier_opNorm_perturbation_ge_probReal_le G hs0 hsn)

/-- **High-probability operator-norm bound for entry-wise sparsification**: with probability at
least $1 - 2 / |V|$,
$\|A_H - A_G\|_2 \le 4 (\sqrt{|V| \Delta(G) \log |V| / s} + |V| \log |V| / s)$. -/
theorem entrywiseSparsifier_opNorm_perturbation_probReal_ge [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) {s : ℝ} (hs0 : 0 < s) (hsn : s ≤ (Fintype.card V : ℝ)) :
    1 - 2 / (Fintype.card V : ℝ) ≤ (entrywiseSampleMeasure G hs0.le hsn).real
      {ω | ‖perturbationMatrix G (entrywiseSparsifier G hs0 ω)‖ ≤
        4 * (Real.sqrt ((Fintype.card V : ℝ) * (maxDegreeNat G : ℝ) *
            Real.log (Fintype.card V : ℝ) / s) +
          (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / s)} := by
  set t : ℝ := 4 * (Real.sqrt ((Fintype.card V : ℝ) * (maxDegreeNat G : ℝ) *
      Real.log (Fintype.card V : ℝ) / s) +
    (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / s)
  have hbad : (entrywiseSampleMeasure G hs0.le hsn).real
      {ω | t < ‖perturbationMatrix G (entrywiseSparsifier G hs0 ω)‖} ≤
      2 / (Fintype.card V : ℝ) := entrywiseSparsifier_opNorm_perturbation_probReal_le G hs0 hsn
  have hcompl : ({ω | ‖perturbationMatrix G (entrywiseSparsifier G hs0 ω)‖ ≤ t})ᶜ =
      {ω | t < ‖perturbationMatrix G (entrywiseSparsifier G hs0 ω)‖} := by ext ω; simp [not_le]
  rw [← hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hbad; linarith

/-- **Simplified first-term-dominant regime for entry-wise sparsification**: if
$c_s |V| \log |V| / \Delta(G) \le s \le |V|$ with $c_s > 0$ and $\Delta(G) > 0$, then
$\Delta(G) \ge c_s \log |V|$ and $\|A_H - A_G\|_2 \le 4 (1 + 1 / \sqrt{c_s})
\sqrt{|V| \Delta(G) \log |V| / s}$ with probability at least $1 - 2 / |V|$. -/
theorem entrywiseSparsifier_simplified_regime [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    (hΔ_pos : 0 < maxDegreeNat G) {c_s s : ℝ} (hcs : 0 < c_s) (hs0 : 0 < s)
    (hs_lo :
      c_s * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (maxDegreeNat G : ℝ) ≤ s)
    (hsn : s ≤ (Fintype.card V : ℝ)) :
    c_s * Real.log (Fintype.card V : ℝ) ≤ (maxDegreeNat G : ℝ) ∧
      1 - 2 / (Fintype.card V : ℝ) ≤ (entrywiseSampleMeasure G hs0.le hsn).real
        {ω | ‖perturbationMatrix G (entrywiseSparsifier G hs0 ω)‖ ≤
          4 * (1 + 1 / Real.sqrt c_s) *
            Real.sqrt ((Fintype.card V : ℝ) * (maxDegreeNat G : ℝ) *
              Real.log (Fintype.card V : ℝ) / s)} := by
  set n : ℝ := (Fintype.card V : ℝ); set Δ : ℝ := (maxDegreeNat G : ℝ)
  have hn2 : 2 ≤ n := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hΔr_pos : 0 < Δ := Nat.cast_pos.mpr hΔ_pos
  have hcs_Δ : c_s * n * Real.log n ≤ s * Δ := (div_le_iff₀ hΔr_pos).mp hs_lo
  have hdens : c_s * Real.log n ≤ Δ := le_of_mul_le_mul_right
    (by nlinarith [mul_le_mul_of_nonneg_right hsn hΔr_pos.le] : c_s * Real.log n * n ≤ Δ * n)
    hn_pos
  refine ⟨hdens, ?_⟩
  have hdom : n * Real.log n / s ≤ (1 / Real.sqrt c_s) * Real.sqrt (n * Δ * Real.log n / s) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, div_pow, one_pow]
    rw [Real.sq_sqrt hcs.le, Real.sq_sqrt (show 0 ≤ n * Δ * Real.log n / s by positivity),
      div_le_iff₀ (sq_pos_of_pos hs0),
      show 1 / c_s * (n * Δ * Real.log n / s) * s ^ 2 = n * Real.log n * (s * Δ / c_s) by
        field_simp [hcs.ne', hs0.ne'],
      show n ^ 2 * Real.log n ^ 2 = (n * Real.log n) * (n * Real.log n) by ring]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hcs).mpr (by linarith)) (by positivity)
  refine (entrywiseSparsifier_opNorm_perturbation_probReal_ge G hs0 hsn).trans
    (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  linarith [show 4 * (Real.sqrt (n * Δ * Real.log n / s) +
      (1 / Real.sqrt c_s) * Real.sqrt (n * Δ * Real.log n / s)) =
    4 * (1 + 1 / Real.sqrt c_s) * Real.sqrt (n * Δ * Real.log n / s) by ring]

end EntrywiseSparsification

/-! ### 2. Matched Edge-Budget Comparison of Spielman–Srivastava and Entry-Wise Sparsification -/

section Comparison
variable {V : Type*} [Fintype V]
/-- Handshaking upper bound $2 |E(G)| \le |V| \Delta(G)$ on the edge count of any finite simple
graph `G`. -/
theorem two_mul_card_edgeFinsetClassical_le_card_mul_maxDegreeNat (G : SimpleGraph V) :
    2 * (edgeFinsetClassical G).card ≤ Fintype.card V * maxDegreeNat G := by
  classical
  rw [edgeFinsetClassical_eq, maxDegreeNat_eq, ← G.sum_degrees_eq_twice_card_edges]
  exact (Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
/-- Entry-wise sparsification parameter $s = |V| q / |E(G)|$ matching the expected retained edge
count $|E(G)| \cdot (s / |V|)$ to a given Spielman–Srivastava sample budget `q`. -/
noncomputable def matchedEntrywiseParam (G : SimpleGraph V) (q : ℕ) : ℝ :=
  (Fintype.card V : ℝ) * (q : ℝ) / ((edgeFinsetClassical G).card : ℝ)
theorem matchedEntrywiseParam_def (G : SimpleGraph V) (q : ℕ) :
    matchedEntrywiseParam G q =
      (Fintype.card V : ℝ) * (q : ℝ) / ((edgeFinsetClassical G).card : ℝ) := by rfl

private lemma two_mul_le_matchedEntrywiseParam [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c ε : ℝ} (hε0 : 0 < ε) (hm_pos : 0 < ((edgeFinsetClassical G).card : ℝ))
    {q : ℕ}
    (hq_lo : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    2 * c * ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) /
      ((maxDegreeNat G : ℝ) * ε ^ 2)) ≤ matchedEntrywiseParam G q := by
  set n : ℝ := (Fintype.card V : ℝ); set Δ : ℝ := (maxDegreeNat G : ℝ)
  set m : ℝ := ((edgeFinsetClassical G).card : ℝ)
  have hΔ_pos : 0 < Δ := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
  have hm_hi : 2 * m ≤ n * Δ := by
    dsimp [m, n, Δ]; exact_mod_cast two_mul_card_edgeFinsetClassical_le_card_mul_maxDegreeNat G
  rw [matchedEntrywiseParam_def,
    show 2 * c * (n * Real.log n / (Δ * ε ^ 2)) = 2 * c * n * Real.log n / (Δ * ε ^ 2) by ring,
    div_le_div_iff₀ (by positivity) hm_pos]
  have hq1 : c * n * Real.log n ≤ (q : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hq_lo
  nlinarith [mul_le_mul_of_nonneg_right hq1 hm_pos.le,
    mul_le_mul_of_nonneg_left hm_hi (by positivity : 0 ≤ (q : ℝ) * ε ^ 2)]

/-- **Matched-budget parameter scaling and density requirement**: for a dense graph `G` with
$c_m n \Delta \le m$ ($c_m > 0$) and $c n \log n / \varepsilon^2 \le q \le
c_q n \log n / \varepsilon^2$, $s = n q / m$ satisfies $2 c n \log n / (\Delta \varepsilon^2)
\le s \le (c_q / c_m) n \log n / (\Delta \varepsilon^2)$, and $s \le n$ when
$\Delta \varepsilon^2 \ge (c_q / c_m) \log n$. -/
theorem matchedEntrywiseParam_bounds_and_density [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c_m c c_q ε : ℝ} (hcm : 0 < c_m) (hc : 0 < c) (hε0 : 0 < ε)
    (hdense : c_m * (Fintype.card V : ℝ) * (maxDegreeNat G : ℝ) ≤
      ((edgeFinsetClassical G).card : ℝ))
    {q : ℕ} (hq_lo : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ))
    (hq_hi : (q : ℝ) ≤ c_q * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2) :
    let n : ℝ := (Fintype.card V : ℝ); let Δ : ℝ := (maxDegreeNat G : ℝ)
    2 * c * (n * Real.log n / (Δ * ε ^ 2)) ≤ matchedEntrywiseParam G q ∧
      matchedEntrywiseParam G q ≤ (c_q / c_m) * (n * Real.log n / (Δ * ε ^ 2)) ∧
      ((c_q / c_m) * Real.log n ≤ Δ * ε ^ 2 → matchedEntrywiseParam G q ≤ n) := by
  intro n Δ; set m : ℝ := ((edgeFinsetClassical G).card : ℝ)
  have hn2 : 2 ≤ n := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hΔ_pos : 0 < Δ := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hdense
  have hhi : matchedEntrywiseParam G q ≤ (c_q / c_m) * (n * Real.log n / (Δ * ε ^ 2)) := by
    rw [matchedEntrywiseParam_def, show (c_q / c_m) * (n * Real.log n / (Δ * ε ^ 2)) =
      c_q * n * Real.log n / (c_m * Δ * ε ^ 2) by ring, div_le_div_iff₀ hm_pos (by positivity)]
    have hq2 : (q : ℝ) * ε ^ 2 ≤ c_q * n * Real.log n := (le_div_iff₀ (sq_pos_of_pos hε0)).mp hq_hi
    nlinarith [mul_le_mul hdense hq2 (by positivity) hm_pos.le]
  refine ⟨two_mul_le_matchedEntrywiseParam hG hε0 hm_pos hq_lo, hhi, fun hdens_cond ↦ ?_⟩
  have hcq_pos : 0 < c_q := by
    have hle := (div_le_div_iff_of_pos_right (sq_pos_of_pos hε0)).mp (hq_lo.trans hq_hi)
    nlinarith [mul_pos hn_pos hlog_pos]
  have hdiv1 : n * Real.log n / (Δ * ε ^ 2) ≤ n * (c_m / c_q) := by
    rw [div_le_iff₀ (by positivity)]
    have hm1 : c_q * Real.log n ≤ c_m * (Δ * ε ^ 2) := by
      have hm0 := mul_le_mul_of_nonneg_left hdens_cond hcm.le
      rwa [show c_m * (c_q / c_m * Real.log n) = c_q * Real.log n by field_simp [hcm.ne']] at hm0
    have hmul := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ n / c_q)
    rwa [show n / c_q * (c_q * Real.log n) = n * Real.log n by field_simp [hcq_pos.ne'],
      show n / c_q * (c_m * (Δ * ε ^ 2)) = n * (c_m / c_q) * (Δ * ε ^ 2) by ring] at hmul
  exact (hhi.trans (mul_le_mul_of_nonneg_left hdiv1 (by positivity))).trans_eq
    (by field_simp [hcq_pos.ne', hcm.ne'])

/-- **Head-to-head comparison at equal expected edge budget**: for connected `G` on
$n = |V| \ge 2$ vertices, $c \ge 6$, $\varepsilon \in (0, 1 / 2]$, and budget
$c n \log n / \varepsilon^2 \le q \le |E(G)|$, setting $s = n q / |E(G)|$:
1. Entry-wise sparsification has expected edge count *exactly* `q` (`0 < s ≤ n`).
2. Under `ssSampleMeasure hG q`, with probability $\ge 1 - 2 / n - 2 n^{-1/2}$, `ssSparsifier`
   is a $(1 \pm \varepsilon)$-Laplacian sparsifier with
   $\|A_H - A_G\|_2 \le 2 \varepsilon \Delta / \sqrt{c}$.
3. Under `entrywiseSampleMeasure`, with probability $\ge 1 - 2 / n$, `entrywiseSparsifier`
   gives $\|A_H - A_G\|_2 \le 4 (1 / \sqrt{2 c} + \varepsilon / (2 c)) \varepsilon \Delta$,
   and for $q < |E(G)|$ fails $(1 \pm \varepsilon)$-Laplacian preservation with positive
   probability. -/
theorem comparison_at_matched_edge_budget [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c ε : ℝ} (hc : 6 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {q : ℕ}
    (hq_lo : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ))
    (hq_le_m : (q : ℝ) ≤ ((edgeFinsetClassical G).card : ℝ)) :
    ∃ (hs0 : 0 < matchedEntrywiseParam G q)
      (hsn : matchedEntrywiseParam G q ≤ (Fintype.card V : ℝ)),
      ∫ ω, ((edgeFinsetClassical (entrywiseSparsifier G hs0 ω).supportGraph).card : ℝ)
          ∂(entrywiseSampleMeasure G hs0.le hsn) = (q : ℝ) ∧
      1 - 2 / (Fintype.card V : ℝ) - 2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (ssSampleMeasure hG q).real
          {ω | IsLaplacianSparsifier G (ssSparsifier hG ω) ε ∧
            ‖perturbationMatrix G (ssSparsifier hG ω)‖ ≤
              2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c} ∧
      1 - 2 / (Fintype.card V : ℝ) ≤
        (entrywiseSampleMeasure G hs0.le hsn).real
          {ω | ‖perturbationMatrix G (entrywiseSparsifier G hs0 ω)‖ ≤
            4 * (1 / Real.sqrt (2 * c) + ε / (2 * c)) * (ε * (maxDegreeNat G : ℝ))} ∧
      ((q : ℝ) < ((edgeFinsetClassical G).card : ℝ) →
        0 < (entrywiseSampleMeasure G hs0.le hsn).real
          {ω | ¬ IsLaplacianSparsifier G (entrywiseSparsifier G hs0 ω) ε}) := by
  set n : ℝ := (Fintype.card V : ℝ); set Δ : ℝ := (maxDegreeNat G : ℝ)
  set m : ℝ := ((edgeFinsetClassical G).card : ℝ); set s : ℝ := matchedEntrywiseParam G q
  have hn2 : 2 ≤ n := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hΔ_pos : 0 < Δ := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
  have hm_pos : 0 < m := (lt_of_lt_of_le (by positivity) hq_lo).trans_le hq_le_m
  have hm_ne : ((edgeFinsetClassical G).card : ℝ) ≠ 0 := hm_pos.ne'
  have hs0 : 0 < s := by
    dsimp [s]; rw [matchedEntrywiseParam_def]; exact div_pos (mul_pos hn_pos
      (lt_of_lt_of_le (by positivity) hq_lo)) hm_pos
  have hsn : s ≤ n := by
    dsimp [s]; rw [matchedEntrywiseParam_def, div_le_iff₀ hm_pos]
    exact mul_le_mul_of_nonneg_left hq_le_m hn_pos.le
  refine ⟨hs0, hsn, ?_, ?_, ?_, ?_⟩
  · rw [integral_card_supportGraph_entrywiseSparsifier G hs0 hsn]
    dsimp [s]; rw [matchedEntrywiseParam_def]; field_simp [hm_ne, hn_pos.ne']
  · have hss_lap := spielman_srivastava_probReal_ge_of_ge_six_mul hG hε0 (by linarith)
      (le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc hn_pos.le) hlog_pos.le) (sq_nonneg ε)) hq_lo)
    have hss_norm := ssSparsifier_opNorm_perturbation_probReal_ge_of_budget_le hG (by linarith)
      hε0 hε hq_lo
    set A₁ : Set (Fin q → GraphEdge G) := {ω | IsLaplacianSparsifier G (ssSparsifier hG ω) ε}
    set A₂ : Set (Fin q → GraphEdge G) :=
      {ω | ‖perturbationMatrix G (ssSparsifier hG ω)‖ ≤ 2 * ε * Δ / Real.sqrt c}
    have hunion : (ssSampleMeasure hG q).real (A₁ ∩ A₂)ᶜ ≤ 2 / n + 2 * n ^ (-(1 / 2 : ℝ)) := by
      rw [Set.compl_inter]; refine (measureReal_union_le A₁ᶜ A₂ᶜ).trans (add_le_add ?_ ?_) <;>
        [rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ];
         rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]] <;> linarith
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hunion
    change 1 - 2 / n - 2 * n ^ (-(1 / 2 : ℝ)) ≤ (ssSampleMeasure hG q).real (A₁ ∩ A₂); linarith
  · have hs_ge := two_mul_le_matchedEntrywiseParam hG hε0 hm_pos hq_lo
    have hratio : n * Real.log n / s ≤ Δ * ε ^ 2 / (2 * c) := by
      rw [div_le_div_iff₀ hs0 (by positivity)]
      linarith [(div_le_iff₀ (by positivity : 0 < Δ * ε ^ 2)).mp
        (by simpa [mul_div_assoc] using hs_ge : 2 * c * (n * Real.log n) / (Δ * ε ^ 2) ≤ s)]
    have h1 : n * Δ * Real.log n / s ≤ (ε * Δ) ^ 2 / (2 * c) := by
      rw [show n * Δ * Real.log n / s = Δ * (n * Real.log n / s) by ring,
        show (ε * Δ) ^ 2 / (2 * c) = Δ * (Δ * ε ^ 2 / (2 * c)) by ring]
      exact mul_le_mul_of_nonneg_left hratio hΔ_pos.le
    have hterm1 : Real.sqrt (n * Δ * Real.log n / s) ≤ (1 / Real.sqrt (2 * c)) * (ε * Δ) :=
      (Real.sqrt_le_sqrt h1).trans_eq
        (by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring)
    have hterm2 : n * Real.log n / s ≤ (ε / (2 * c)) * (ε * Δ) := hratio.trans_eq (by ring)
    refine (entrywiseSparsifier_opNorm_perturbation_probReal_ge G hs0 hsn).trans
      (measureReal_mono fun ω hω ↦ ?_); rw [Set.mem_ofPred_eq] at hω ⊢; linarith
  · intro hq_lt_m
    have hs_lt_n : s < n := by
      dsimp [s]; rw [matchedEntrywiseParam_def, div_lt_iff₀ hm_pos]
      exact mul_lt_mul_of_pos_left hq_lt_m hn_pos
    obtain ⟨u₀⟩ := hG.nonempty; obtain ⟨v₀, huv_ne⟩ := exists_ne u₀; obtain ⟨w⟩ := hG u₀ v₀
    cases w with
    | nil => exact absurd rfl huv_ne.symm
    | @cons _ b _ hadj _ =>
      have hfail := entrywiseSparsifier_not_isLaplacianSparsifier_probReal_ge
        ⟨u₀, b, hadj⟩ hs0 hs_lt_n (by linarith : ε < 1)
      exact hfail.1.trans_le hfail.2

/-- **Sub-operator-norm eigenvalue improvement factor $\sqrt{\log n / n}$**: for positive
$c, \varepsilon, \Delta$ and $n \ge 1$, the ratio of the delocalized Spielman–Srivastava term
$C_1 \varepsilon \Delta \sqrt{\log n} / \sqrt{c n}$ to the Matrix Bernstein bound
$2 \varepsilon \Delta / \sqrt{c}$ equals $(C_1 / 2) \sqrt{\log n / n}$. -/
theorem delocalized_first_order_to_bernstein_ratio {C₁ c ε Δ n : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hΔ : 0 < Δ) (hn : 1 ≤ n) :
    (C₁ * ε * Δ * Real.sqrt (Real.log n) / Real.sqrt (c * n)) / (2 * ε * Δ / Real.sqrt c) =
      (C₁ / 2) * Real.sqrt (Real.log n / n) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (zero_lt_one.trans_le hn)
  rw [Real.sqrt_mul hc.le, Real.sqrt_div (Real.log_nonneg hn)]
  field_simp [hsc.ne', hsn.ne', hε.ne', hΔ.ne']

/-- Every complete graph on a nonempty vertex type is connected. -/
theorem connected_completeGraph {W : Type*} [Nonempty W] :
    (SimpleGraph.completeGraph W).Connected :=
  ⟨fun u v ↦ by by_cases h : u = v; exacts [h ▸ .refl _, SimpleGraph.Adj.reachable h]⟩

/-- **Non-vacuous intended-domain benchmark on `SimpleGraph.completeGraph (Fin 512)`**: at
$c = 6$, $\varepsilon = 1 / 2$, $q = \lceil 6 \cdot 512 \log 512 / (1 / 2)^2 \rceil$, we have
$q < |E(K_{512})| = 130816$ with SS success probability $> 3 / 4$, while entry-wise
sparsification at equal expected edges fails $(1 \pm 1 / 2)$-Laplacian preservation with
positive probability. -/
theorem completeGraph_fin_512_matched_comparison_benchmark :
    let G : SimpleGraph (Fin 512) := SimpleGraph.completeGraph (Fin 512)
    let hG : G.Connected := connected_completeGraph
    let q : ℕ := ssSampleBudget 6 512 (1 / 2)
    (q : ℝ) < ((edgeFinsetClassical G).card : ℝ) ∧
      ∃ (hs0 : 0 < matchedEntrywiseParam G q)
        (hsn : matchedEntrywiseParam G q ≤ (Fintype.card (Fin 512) : ℝ)),
        ∫ ω, ((edgeFinsetClassical (entrywiseSparsifier G hs0 ω).supportGraph).card : ℝ)
            ∂(entrywiseSampleMeasure G hs0.le hsn) = (q : ℝ) ∧
        (3 / 4 : ℝ) < (ssSampleMeasure hG q).real
          {ω | IsLaplacianSparsifier G (ssSparsifier hG ω) (1 / 2) ∧
            ‖perturbationMatrix G (ssSparsifier hG ω)‖ ≤
              2 * (1 / 2 : ℝ) * (maxDegreeNat G : ℝ) / Real.sqrt 6} ∧
        0 < (entrywiseSampleMeasure G hs0.le hsn).real
          {ω | ¬ IsLaplacianSparsifier G (entrywiseSparsifier G hs0 ω) (1 / 2)} := by
  intro G hG q
  have hnt : Nontrivial (Fin 512) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide⟩⟩
  have hcard_edges : (edgeFinsetClassical G).card = 130816 := by
    rw [edgeFinsetClassical_eq]; have h2 := G.sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin 512, G.degree v = 511 := fun v ↦ by simp [G]
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2; omega
  have hlog2_lt_one : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hlog512_lt : Real.log 512 < 9 := by
    rw [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
  have hq_le_nat : q ≤ 110592 := by
    dsimp [q]; rw [ssSampleBudget_def]; refine Nat.ceil_le.mpr ?_
    rw [show 6 * ((512 : ℕ) : ℝ) * Real.log (512 : ℕ) / (1 / 2 : ℝ) ^ 2 = 12288 * Real.log 512 by
      push_cast; ring]; push_cast; linarith
  have hq_lt_m : (q : ℝ) < ((edgeFinsetClassical G).card : ℝ) := by
    rw [hcard_edges]; have : (q : ℝ) ≤ 110592 := by exact_mod_cast hq_le_nat
    push_cast; linarith
  have hbud : 6 * (Fintype.card (Fin 512) : ℝ) * Real.log (Fintype.card (Fin 512) : ℝ) /
      (1 / 2 : ℝ) ^ 2 ≤ (q : ℝ) := by rw [Fintype.card_fin]; exact le_ssSampleBudget 6 512 (1 / 2)
  obtain ⟨hs0, hsn, hedge_eq, hss_prob, _, ham_fail⟩ :=
    @comparison_at_matched_edge_budget (Fin 512) _ _ hnt G hG 6 (1 / 2) le_rfl (by norm_num)
      le_rfl q hbud hq_lt_m.le
  refine ⟨hq_lt_m, hs0, hsn, hedge_eq, ?_, ham_fail hq_lt_m⟩
  have hrpow_le : (512 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 16 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 16)
      ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num : (16 : ℝ) ^ 2 ≤ 512))
  rw [Fintype.card_fin] at hss_prob; push_cast at hss_prob; linarith
end Comparison
end Papers.arxiv_2606_07459
