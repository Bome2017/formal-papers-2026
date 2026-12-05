module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import Papers.arxiv_2609_20961.GraphSubsets

/-!
# Monotonicity of Initial and Final Segments of Independence Sequences

Formalization of the extension-counting method for the initial increasing segment on finite forests
and the final decreasing segment on finite bipartite graphs:

1. One-vertex extension count $e(J) = |V(G) \setminus N[J]|$ and the double-counting identity
   $(k + 1) i_{k + 1}(G) = \sum_{J \in \mathcal{I}_k(G)} e(J)$.
2. Rooted degree polynomial $D_T$ and companion polynomial $E_T$ on a rooted tree $(T, r)$, their
   simultaneous branch recurrences, coefficientwise nonnegativity, and the resulting upper bound
   $\mathbb{E} \sum_{v \in J} d_F(v) \le 2k$ on uniformly chosen size-$k$ independent sets of a
   finite forest $F$.
3. Monotonicity of the prefix $i_0(F) \le i_1(F) \le \dots \le i_{\lceil n / 4 \rceil}(F)$ for
   every nonempty finite forest $F$ on $n$ vertices, and antitonicity of the tail
   $i_{\lceil (2\alpha - 1) / 3 \rceil}(F) \ge \dots \ge i_\alpha(F)$ for every finite bipartite
   graph $F$ with independence number $\alpha = \alpha(F)$.

## Main declarations

- `Papers.arxiv_2609_20961.indepFinsetsOfCard`, `Papers.arxiv_2609_20961.vertexDegree`,
  `Papers.arxiv_2609_20961.indepExtensions`,
  `Papers.arxiv_2609_20961.mul_indepSetCount_succ_eq_sum_extensions`: fixed-cardinality
  independent sets, decidability-free vertex degree, one-vertex extension count, and the extension
  double-counting identity.
- `Papers.arxiv_2609_20961.degreePolynomial`,
  `Papers.arxiv_2609_20961.companionDegreePolynomial`,
  `Papers.arxiv_2609_20961.branchVerts`, `Papers.arxiv_2609_20961.branchSubtree`,
  `Papers.arxiv_2609_20961.branchRoot`,
  `Papers.arxiv_2609_20961.degreePolynomial_tree_eq`,
  `Papers.arxiv_2609_20961.companionDegreePolynomial_tree_eq`: rooted tree polynomials $D_T$ and
  $E_T$ and their simultaneous child-subtree recurrences.
- `Papers.arxiv_2609_20961.degreePolynomial_coeff_nonneg`,
  `Papers.arxiv_2609_20961.companionDegreePolynomial_coeff_nonneg`,
  `Papers.arxiv_2609_20961.acyclic_sum_vertexDegree_indepSets_le`,
  `Papers.arxiv_2609_20961.acyclic_avg_degree_indepSets_le`: coefficientwise nonnegativity of
  $D_T$ and $E_T$ and the $2k$ average degree bound on forests.
- `Papers.arxiv_2609_20961.acyclic_indepSetCount_mono_prefix`,
  `Papers.arxiv_2609_20961.bipartite_mul_indepSetCount_succ_le`,
  `Papers.arxiv_2609_20961.bipartite_indepSetCount_anti_tail`: monotonicity of initial segments
  on nonempty forests and final segments on bipartite graphs.

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 8, Equation , Lemma 8.1 (,
  Equations , , ,
  , ), and Proposition 8.2 (,
  Equations  and ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open Polynomial SimpleGraph

/-! ### 1. Fixed-Cardinality Independent Sets, Degrees, and Extension Double Counting -/

section Extensions

variable {V : Type*} [Fintype V]

/-- Finset of independent sets of `G` having cardinality `k`. -/
noncomputable def indepFinsetsOfCard (G : SimpleGraph V) (k : ℕ) : Finset (Finset V) :=
  G.indepFinsets.filter fun J ↦ J.card = k

lemma indepFinsetsOfCard_def (G : SimpleGraph V) (k : ℕ) :
    indepFinsetsOfCard G k = G.indepFinsets.filter fun J ↦ J.card = k := by rfl

@[simp]
lemma mem_indepFinsetsOfCard {G : SimpleGraph V} {k : ℕ} {J : Finset V} :
    J ∈ indepFinsetsOfCard G k ↔ G.IsIndepSet (J : Set V) ∧ J.card = k := by
  rw [indepFinsetsOfCard_def, Finset.mem_filter, G.mem_indepFinsets]

/-- The cardinality of `indepFinsetsOfCard G k` equals `G.indepSetCount k`. -/
@[simp]
theorem card_indepFinsetsOfCard (G : SimpleGraph V) (k : ℕ) :
    (indepFinsetsOfCard G k).card = G.indepSetCount k := by
  classical
  rw [indepFinsetsOfCard_def, G.indepSetCount_eq_card_indepSetFinset]
  congr 1; ext J; simp [mem_indepSetFinset_iff, isNIndepSet_iff]

/-- Degree of vertex `v` in a finite simple graph `G`, defined without decidability hypotheses on
adjacency as the cardinality of its neighbor set. -/
noncomputable def vertexDegree (G : SimpleGraph V) (v : V) : ℕ :=
  (setToFinset (G.neighborSet v)).card

lemma vertexDegree_def (G : SimpleGraph V) (v : V) :
    vertexDegree G v = (setToFinset (G.neighborSet v)).card := by rfl

/-- When adjacency on `G` is decidable, `vertexDegree G v` agrees with `G.degree v`. -/
theorem vertexDegree_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexDegree G v = G.degree v := by
  rw [vertexDegree_def, ← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [mem_setToFinset]

/-- Number of one-vertex extensions $e(J) = |V(G) \setminus N[J]|$ of a vertex finset `J` in `G`. -/
noncomputable def indepExtensions (G : SimpleGraph V) (J : Finset V) : ℕ :=
  (setToFinset ((G.setClosedNeighborSet (J : Set V))ᶜ)).card

lemma indepExtensions_def (G : SimpleGraph V) (J : Finset V) :
    indepExtensions G J = (setToFinset ((G.setClosedNeighborSet (J : Set V))ᶜ)).card := by rfl

/-- Double-counting identity for nested independent sets of sizes `k` and `k + 1`:
$(k + 1) i_{k + 1}(G) = \sum_{J \in \mathcal{I}_k(G)} e(J)$. -/
theorem mul_indepSetCount_succ_eq_sum_extensions (G : SimpleGraph V) (k : ℕ) :
    (k + 1) * G.indepSetCount (k + 1) = ∑ J ∈ indepFinsetsOfCard G k, indepExtensions G J := by
  classical
  let S₁ : Finset (Σ _ : Finset V, V) := (indepFinsetsOfCard G (k + 1)).sigma fun I ↦ I
  let S₂ : Finset (Σ _ : Finset V, V) :=
    (indepFinsetsOfCard G k).sigma fun J ↦ setToFinset ((G.setClosedNeighborSet (J : Set V))ᶜ)
  have hcard₁ : S₁.card = (k + 1) * G.indepSetCount (k + 1) := by
    rw [Finset.card_sigma]
    have hconst : ∀ I ∈ indepFinsetsOfCard G (k + 1), I.card = k + 1 :=
      fun I hI ↦ (mem_indepFinsetsOfCard.mp hI).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_indepFinsetsOfCard, smul_eq_mul,
      mul_comm]
  have hcard₂ : S₂.card = ∑ J ∈ indepFinsetsOfCard G k, indepExtensions G J :=
    Finset.card_sigma _ _
  rw [← hcard₁, ← hcard₂]
  refine Finset.card_nbij' (fun p ↦ ⟨p.1.erase p.2, p.2⟩) (fun q ↦ ⟨insert q.2 q.1, q.2⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
  · rcases Finset.mem_sigma.mp hp with ⟨hpI, hpv⟩
    obtain ⟨hIind, hIcard⟩ := mem_indepFinsetsOfCard.mp hpI
    dsimp only
    rw [Finset.mem_coe, Finset.mem_sigma, mem_indepFinsetsOfCard, mem_setToFinset,
      Set.mem_compl_iff, G.mem_setClosedNeighborSet]
    refine ⟨⟨hIind.mono fun x hx ↦ Finset.mem_of_mem_erase hx, ?_⟩, ?_⟩
    · have h := Finset.card_erase_add_one hpv
      dsimp only
      omega
    · rintro (hmem | ⟨u, hu, hadj⟩)
      · exact Finset.notMem_erase p.2 p.1 hmem
      · exact hIind (Finset.mem_of_mem_erase hu) hpv (Finset.ne_of_mem_erase hu) hadj
  · rcases Finset.mem_sigma.mp hq with ⟨hqJ, hqv⟩
    obtain ⟨hJind, hJcard⟩ := mem_indepFinsetsOfCard.mp hqJ
    rw [mem_setToFinset, Set.mem_compl_iff, G.mem_setClosedNeighborSet, not_or, not_exists] at hqv
    obtain ⟨hvnotJ, hvnoadj⟩ := hqv
    have hvnotJ' : q.2 ∉ q.1 := hvnotJ
    dsimp only
    rw [Finset.mem_coe, Finset.mem_sigma, mem_indepFinsetsOfCard]
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self q.2 q.1⟩
    · intro x hx y hy hxy hadj
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxJ <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyJ
      · exact hxy rfl
      · exact hvnoadj y ⟨hyJ, hadj.symm⟩
      · exact hvnoadj x ⟨hxJ, hadj⟩
      · exact hJind hxJ hyJ hxy hadj
    · rw [Finset.card_insert_of_notMem hvnotJ', hJcard]
  · rcases Finset.mem_sigma.mp hp with ⟨_, hpv⟩
    exact Sigma.ext (Finset.insert_erase hpv) (heq_of_eq rfl)
  · rcases Finset.mem_sigma.mp hq with ⟨_, hqv⟩
    rw [mem_setToFinset, Set.mem_compl_iff, G.mem_setClosedNeighborSet, not_or] at hqv
    exact Sigma.ext (Finset.erase_insert (show q.2 ∉ q.1 from hqv.1)) (heq_of_eq rfl)

end Extensions

/-! ### 2. Additive Generating-Function Helpers on Disjoint Subsets -/

section GeneratingHelpers

private noncomputable def induceSubEquiv {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    {I : Finset ↥U // I ∈ (G.induce (U : Set V)).indepFinsets} ≃
      {K : Finset V // K ∈ indepFinsetsIn G U} where
  toFun I := ⟨I.1.map ⟨Subtype.val, Subtype.val_injective⟩, by
    rw [mem_indepFinsetsIn]
    refine ⟨fun x hx y hy hxy hadj ↦ ?_, fun x hx ↦ ?_⟩
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨x₀, hx₀, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨y₀, hy₀, rfl⟩
      exact ((G.induce (U : Set V)).mem_indepFinsets I.1).mp I.2 hx₀ hy₀
        (fun h ↦ hxy (congrArg Subtype.val h)) hadj
    · rcases Finset.mem_map.mp hx with ⟨x₀, _, rfl⟩; exact x₀.2⟩
  invFun K := ⟨by classical exact Finset.univ.filter fun u : ↥U ↦ u.1 ∈ K.1, by
    classical
    have hK := (mem_indepFinsetsIn.mp K.2).1
    rw [(G.induce (U : Set V)).mem_indepFinsets]
    intro x hx y hy hxy hadj
    exact hK (by simpa using hx) (by simpa using hy) (Subtype.val_injective.ne hxy) hadj⟩
  left_inv I := by classical apply Subtype.ext; ext u; simp
  right_inv K := by
    classical
    have hsub := (mem_indepFinsetsIn.mp K.2).2
    apply Subtype.ext; ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, hu, hvu⟩ ↦ hvu ▸ hu, fun hv ↦ ⟨⟨v, hsub hv⟩, hv, rfl⟩⟩

private lemma sum_indepFinsetsIn_eq_induce {V α : Type*} [AddCommMonoid α] (G : SimpleGraph V)
    (U : Finset V) (f : Finset V → α) :
    ∑ K ∈ indepFinsetsIn G U, f K =
      ∑ I ∈ (G.induce (U : Set V)).indepFinsets,
        f (I.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [← Finset.sum_coe_sort (indepFinsetsIn G U),
    ← Finset.sum_coe_sort (G.induce (U : Set V)).indepFinsets]
  exact (Fintype.sum_equiv (induceSubEquiv G U) _ _ fun _ ↦ rfl).symm

private lemma indepFinsetsIn_compl_singleton_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    indepFinsetsIn G (setToFinset ({v}ᶜ : Set V)) =
      G.indepFinsets.filter fun J : Finset V ↦ v ∉ J := by
  ext J
  simp only [mem_indepFinsetsIn, coe_setToFinset, Finset.mem_filter, G.mem_indepFinsets]
  exact and_congr_right fun _ ↦ by simp [Set.subset_def]

private lemma indepFinsetsIn_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (u : V) :
    indepFinsetsIn G (U.erase u) = (indepFinsetsIn G U).filter fun K ↦ u ∉ K := by
  ext K
  simp only [mem_indepFinsetsIn, Finset.mem_filter, Finset.coe_erase, Set.mem_sdiff,
    Set.mem_singleton_iff, Set.subset_def, Finset.mem_coe]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun x hx ↦ (h2 x hx).1⟩, fun hu ↦ (h2 u hu).2 rfl⟩,
    fun ⟨⟨h1, h2⟩, hu⟩ ↦ ⟨h1, fun x hx ↦ ⟨h2 x hx, fun hxu ↦ hu (hxu ▸ hx)⟩⟩⟩

private lemma independencePolynomial_deleteVertex_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    (deleteVertex G v).independencePolynomial =
      ∑ J ∈ G.indepFinsets with v ∉ J, (X : ℤ[X]) ^ J.card := by
  rw [independencePolynomial_induce_finset, indepFinsetsIn_compl_singleton_eq]

private lemma independencePolynomial_induce_erase_eq_deleteVertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (u₀ : ↥U) :
    (G.induce ((U.erase u₀.1 : Finset V) : Set V)).independencePolynomial =
      (deleteVertex (G.induce (U : Set V)) u₀).independencePolynomial := by
  classical
  rw [independencePolynomial_induce_finset, independencePolynomial_deleteVertex_eq_filter,
    indepFinsetsIn_erase, Finset.sum_filter, Finset.sum_filter, sum_indepFinsetsIn_eq_induce]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hu : u₀ ∈ I <;> simp [hu]

private lemma sum_inter_biUnion_eq {V ι α : Type*} [DecidableEq V] [AddCommMonoid α]
    {s : Finset ι} {U : ι → Finset V} (hdisj : (s : Set ι).PairwiseDisjoint U)
    {J : Finset V} (hsub : J ⊆ s.biUnion U) (f : V → α) :
    (J.card = ∑ i ∈ s, (J ∩ U i).card) ∧
      (∑ v ∈ J, f v = ∑ i ∈ s, ∑ v ∈ J ∩ U i, f v) := by
  classical
  have hJbi : s.biUnion (fun i ↦ J ∩ U i) = J := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx,
      fun hx ↦ let ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (hsub hx); ⟨i, hi, hx, hxi⟩⟩
  have hJdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ J ∩ U i) :=
    fun i hi j hj hij ↦ (hdisj hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← hJbi, Finset.card_biUnion hJdisj]
  · conv_lhs => rw [← hJbi, Finset.sum_biUnion hJdisj]

private lemma sum_additive_weight_biUnion_eq {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) (s : Finset ι) (U : ι → Finset V)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (hnoadj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, ¬ G.Adj u w)
    (w : ι → Finset V → ℤ) :
    (∑ J ∈ indepFinsetsIn G (s.biUnion U),
        C (∑ i ∈ s, w i (J ∩ U i)) * (X : ℤ[X]) ^ J.card) =
      ∑ i ∈ s,
        (∑ K ∈ indepFinsetsIn G (U i), C (w i K) * (X : ℤ[X]) ^ K.card) *
          ∏ j ∈ s.erase i, (G.induce (U j : Set V)).independencePolynomial := by
  have hswap : (∑ J ∈ indepFinsetsIn G (s.biUnion U),
      C (∑ i ∈ s, w i (J ∩ U i)) * (X : ℤ[X]) ^ J.card) =
      ∑ i ∈ s, ∑ J ∈ indepFinsetsIn G (s.biUnion U),
        C (w i (J ∩ U i)) * (X : ℤ[X]) ^ J.card := by
    simp_rw [map_sum, Finset.sum_mul]; exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  let A := U i
  let B := (s.erase i).biUnion U
  have hbi : s.biUnion U = A ∪ B := by rw [← Finset.insert_erase hi, Finset.biUnion_insert]
  have hdisj_er : ((s.erase i : Finset ι) : Set ι).PairwiseDisjoint U :=
    hdisj.subset (Finset.erase_subset i s)
  have hnoadj_er : ∀ j₁ ∈ s.erase i, ∀ j₂ ∈ s.erase i, j₁ ≠ j₂ →
      ∀ u ∈ U j₁, ∀ v ∈ U j₂, ¬ G.Adj u v :=
    fun j₁ hj₁ j₂ hj₂ hne ↦
      hnoadj j₁ (Finset.mem_of_mem_erase hj₁) j₂ (Finset.mem_of_mem_erase hj₂) hne
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    exact hdisj hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  have hAB_noadj : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := fun u hu v hv ↦ by
    rcases Finset.mem_biUnion.mp hv with ⟨j, hj, hvj⟩
    exact hnoadj i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm u hu v hvj
  rw [hbi, ← independencePolynomial_biUnion_eq_prod G (s.erase i) U hdisj_er hnoadj_er,
    independencePolynomial_induce_finset G B, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun J ↦ (J ∩ A, J ∩ B)) (fun p ↦ p.1 ∪ p.2)
    (fun J hJ ↦ ?_) (fun p hp ↦ ?_) (fun J hJ ↦ ?_) (fun p hp ↦ ?_) (fun J hJ ↦ ?_)
  · have hJi := (mem_indepFinsetsIn.mp hJ).1
    exact Finset.mem_product.mpr ⟨mem_indepFinsetsIn.mpr
      ⟨hJi.mono fun x hx ↦ (Finset.mem_inter.mp hx).1, fun x hx ↦ (Finset.mem_inter.mp hx).2⟩,
      mem_indepFinsetsIn.mpr
      ⟨hJi.mono fun x hx ↦ (Finset.mem_inter.mp hx).1, fun x hx ↦ (Finset.mem_inter.mp hx).2⟩⟩
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    obtain ⟨h1i, h1s⟩ := mem_indepFinsetsIn.mp hp1
    obtain ⟨h2i, h2s⟩ := mem_indepFinsetsIn.mp hp2
    refine mem_indepFinsetsIn.mpr ⟨fun x hx y hy hxy hadj ↦ ?_, fun x hx ↦ ?_⟩
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx1 | hx2 <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hy1 | hy2
      · exact h1i hx1 hy1 hxy hadj
      · exact hAB_noadj x (h1s hx1) y (h2s hy2) hadj
      · exact hAB_noadj y (h1s hy1) x (h2s hx2) hadj.symm
      · exact h2i hx2 hy2 hxy hadj
    · exact (Finset.mem_union.mp hx).elim
        (fun hx1 ↦ Finset.mem_coe.mpr (Finset.mem_union_left B (h1s hx1)))
        (fun hx2 ↦ Finset.mem_coe.mpr (Finset.mem_union_right A (h2s hx2)))
  · have hsub : J ⊆ A ∪ B := Finset.coe_subset.mp (mem_indepFinsetsIn.mp hJ).2
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (Finset.mem_union.mp (hsub hx)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hsub1 : p.1 ⊆ A := Finset.coe_subset.mp (mem_indepFinsetsIn.mp hp1).2
    have hsub2 : p.2 ⊆ B := Finset.coe_subset.mp (mem_indepFinsetsIn.mp hp2).2
    have hdisj1 : Disjoint p.2 A := (hAB_disj.mono_right hsub2).symm
    have hdisj2 : Disjoint p.1 B := hAB_disj.mono_left hsub1
    ext x <;> simp only [Finset.mem_inter, Finset.mem_union]
    · exact ⟨fun ⟨hx, hxA⟩ ↦ hx.resolve_right (Finset.disjoint_left.mp hdisj1 · hxA),
        fun hx ↦ ⟨Or.inl hx, hsub1 hx⟩⟩
    · exact ⟨fun ⟨hx, hxB⟩ ↦ hx.resolve_left (Finset.disjoint_left.mp hdisj2 · hxB),
        fun hx ↦ ⟨Or.inr hx, hsub2 hx⟩⟩
  · have hsub : J ⊆ A ∪ B := Finset.coe_subset.mp (mem_indepFinsetsIn.mp hJ).2
    have hunion : (J ∩ A) ∪ (J ∩ B) = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hx ↦ (Finset.mem_union.mp (hsub hx)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
    have hdisjJ : Disjoint (J ∩ A) (J ∩ B) :=
      hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [mul_assoc, ← pow_add, ← Finset.card_union_of_disjoint hdisjJ, hunion]

private lemma sum_mul_prod_erase_sub_prod_sub {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (a b : ι → R) :
    (∑ i ∈ s, a i * ∏ j ∈ s.erase i, (b j + a j)) -
        ((∏ i ∈ s, (b i + a i)) - ∏ i ∈ s, b i) =
      ∑ S ∈ s.powerset with 2 ≤ S.card,
        ((S.card - 1 : ℕ) : R) * (∏ i ∈ S, a i) * ∏ j ∈ s \ S, b j := by
  have hexp_all : ∏ i ∈ s, (b i + a i) =
      ∑ S ∈ s.powerset, (∏ i ∈ S, a i) * ∏ j ∈ s \ S, b j := by
    simpa [add_comm] using Finset.prod_add a b s
  have hexp_one : ∀ i ∈ s, a i * ∏ j ∈ s.erase i, (b j + a j) =
      ∑ S ∈ s.powerset with i ∈ S, (∏ j ∈ S, a j) * ∏ k ∈ s \ S, b k := by
    intro i hi
    have hpr : ∏ j ∈ s.erase i, (b j + a j) =
        ∑ T ∈ (s.erase i).powerset, (∏ j ∈ T, a j) * ∏ k ∈ s.erase i \ T, b k := by
      simpa [add_comm] using Finset.prod_add a b (s.erase i)
    rw [hpr, Finset.mul_sum]
    refine Finset.sum_nbij' (fun T ↦ insert i T) (fun S ↦ S.erase i)
      (fun T hT ↦ ?_) (fun S hS ↦ ?_) (fun T hT ↦ ?_) (fun S hS ↦ ?_) (fun T hT ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset hi ((Finset.mem_powerset.mp hT).trans (Finset.erase_subset i s)),
        Finset.mem_insert_self i T⟩
    · exact Finset.mem_powerset.mpr
        (Finset.erase_subset_erase i (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1))
    · exact Finset.erase_insert fun h ↦ Finset.notMem_erase i s (Finset.mem_powerset.mp hT h)
    · exact Finset.insert_erase (Finset.mem_filter.mp hS).2
    · have hiT : i ∉ T := fun h ↦ Finset.notMem_erase i s (Finset.mem_powerset.mp hT h)
      have hsdiff : s.erase i \ T = s \ insert i T := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
      rw [← mul_assoc, ← Finset.prod_insert hiT, hsdiff]
  have hsum_count : (∑ i ∈ s, a i * ∏ j ∈ s.erase i, (b j + a j)) =
      ∑ S ∈ s.powerset, (S.card : R) * ((∏ j ∈ S, a j) * ∏ k ∈ s \ S, b k) := by
    rw [Finset.sum_congr rfl hexp_one]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS), Finset.sum_const, nsmul_eq_mul]
  have hempty : (∅ : Finset ι) ∈ s.powerset := Finset.empty_mem_powerset s
  have hprod_b : ∏ i ∈ s, b i = (∏ i ∈ (∅ : Finset ι), a i) * ∏ j ∈ s \ ∅, b j := by simp
  have h1 := (Finset.sum_erase_add s.powerset
    (fun S ↦ (S.card : R) * ((∏ j ∈ S, a j) * ∏ k ∈ s \ S, b k)) hempty).symm
  have h2 := (Finset.sum_erase_add s.powerset
    (fun S ↦ (∏ i ∈ S, a i) * ∏ j ∈ s \ S, b j) hempty).symm
  have h3 := (Finset.sum_erase_add s.powerset
    (fun S ↦ if 2 ≤ S.card then
      ((S.card - 1 : ℕ) : R) * (∏ i ∈ S, a i) * ∏ j ∈ s \ S, b j else 0) hempty).symm
  have hzero : (if 2 ≤ (∅ : Finset ι).card then
      (((∅ : Finset ι).card - 1 : ℕ) : R) * (∏ i ∈ (∅ : Finset ι), a i) *
        ∏ j ∈ s \ ∅, b j else 0) = 0 := by simp
  rw [hsum_count, hexp_all, hprod_b, h1, h2, Finset.sum_filter, h3, hzero, add_zero]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, add_sub_cancel_right,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSpos : 1 ≤ S.card :=
    Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
  by_cases h2c : 2 ≤ S.card
  · simp only [h2c, ↓reduceIte, Nat.cast_sub hSpos, Nat.cast_one]; ring
  · have h1c : S.card = 1 := by omega
    simp [h1c]

end GeneratingHelpers

/-! ### 3. Rooted Degree Polynomials $D_T$ and $E_T$, Recurrences, and Forest Bound -/

section DegreePolynomial

/-- Rooted degree polynomial
$D_T(x) = \sum_{J \in \mathcal{I}(T)}
(2|J| - \sum_{v \in J} d_T(v) - 2 \mathbf{1}_{r \in J}) x^{|J|}$
of a finite simple graph `T` rooted at `r`. -/
noncomputable def degreePolynomial {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V) :
    Polynomial ℤ := by
  classical
  exact ∑ J ∈ T.indepFinsets,
    C (2 * (J.card : ℤ) - (∑ v ∈ J, (vertexDegree T v : ℤ)) - if r ∈ J then 2 else 0) * X ^ J.card

/-- Companion rooted degree polynomial
$E_T(x) = \sum_{J \in \mathcal{I}(T), r \notin J} (2|J| - \sum_{v \in J} d_T(v) - 1) x^{|J|} +
Z_{T - N[r]}(x)$ of a finite simple graph `T` rooted at `r`. -/
noncomputable def companionDegreePolynomial {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V) :
    Polynomial ℤ := by
  classical
  exact (∑ J ∈ T.indepFinsets with r ∉ J,
      C (2 * (J.card : ℤ) - (∑ v ∈ J, (vertexDegree T v : ℤ)) - 1) * X ^ J.card) +
    (deleteClosedNhbd T r).independencePolynomial

lemma degreePolynomial_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) (r : V) :
    degreePolynomial T r =
      ∑ J ∈ T.indepFinsets,
        C (2 * (J.card : ℤ) - (∑ v ∈ J, (vertexDegree T v : ℤ)) - if r ∈ J then 2 else 0) *
          X ^ J.card := by
  unfold degreePolynomial
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  by_cases hr : r ∈ J <;> simp [hr]

lemma companionDegreePolynomial_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (r : V) :
    companionDegreePolynomial T r =
      (∑ J ∈ T.indepFinsets with r ∉ J,
        C (2 * (J.card : ℤ) - (∑ v ∈ J, (vertexDegree T v : ℤ)) - 1) * X ^ J.card) +
        (deleteClosedNhbd T r).independencePolynomial := by
  unfold companionDegreePolynomial
  congr 1
  exact Finset.sum_congr (by ext J; simp) fun _ _ ↦ rfl

/-- Vertex finset of the branch of `T` on the side of `i` away from `r`. -/
noncomputable def branchVerts {V : Type*} [Fintype V] (T : SimpleGraph V) (r i : V) : Finset V :=
  setToFinset (T.bridgeReachSet i r)

lemma branchVerts_def {V : Type*} [Fintype V] (T : SimpleGraph V) (r i : V) :
    branchVerts T r i = setToFinset (T.bridgeReachSet i r) := by rfl

/-- Child subtree $T_i$ induced on `branchVerts T r i`. -/
noncomputable abbrev branchSubtree {V : Type*} [Fintype V] (T : SimpleGraph V) (r i : V) :
    SimpleGraph ↥(branchVerts T r i) :=
  T.induce (branchVerts T r i : Set V)

/-- Distinguished root $r_i = i$ of `branchSubtree T r i`. -/
noncomputable def branchRoot {V : Type*} [Fintype V] (T : SimpleGraph V) (r i : V) :
    ↥(branchVerts T r i) :=
  ⟨i, mem_setToFinset.mpr (T.self_mem_bridgeReachSet i r)⟩

@[simp]
lemma coe_branchRoot {V : Type*} [Fintype V] (T : SimpleGraph V) (r i : V) :
    ((branchRoot T r i : ↥(branchVerts T r i)) : V) = i := by rfl

private lemma branchVerts_pairwiseDisjoint {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    ((setToFinset (T.neighborSet r) : Finset V) : Set V).PairwiseDisjoint (branchVerts T r) := by
  intro i hi j hj hij
  rw [Function.onFun, ← Finset.disjoint_coe, branchVerts_def, branchVerts_def, coe_setToFinset,
    coe_setToFinset]
  exact hT.pairwise_disjoint_bridgeReachSet_neighborSet r
    (i := ⟨i, by simpa [mem_setToFinset] using hi⟩)
    (j := ⟨j, by simpa [mem_setToFinset] using hj⟩) (fun h ↦ hij (congrArg Subtype.val h))

private lemma branchVerts_noadj {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    ∀ i ∈ setToFinset (T.neighborSet r), ∀ j ∈ setToFinset (T.neighborSet r), i ≠ j →
      ∀ u ∈ branchVerts T r i, ∀ w ∈ branchVerts T r j, ¬ T.Adj u w := by
  intro i hi j hj hij u hu w hw hadj
  have h2 := (hT.dist_eq_two_of_mem_bridgeReachSet_neighbor (mem_setToFinset.mp hi)
    (mem_setToFinset.mp hj) hij).2 u (mem_setToFinset.mp hu) w (mem_setToFinset.mp hw)
  have h1 : T.dist u w = 1 := dist_eq_one_iff_adj.mpr hadj
  omega

private lemma biUnion_branchVerts {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    (setToFinset (T.neighborSet r)).biUnion (branchVerts T r) = setToFinset ({r}ᶜ : Set V) := by
  ext v
  simp only [Finset.mem_biUnion, mem_setToFinset, mem_neighborSet, branchVerts_def]
  simpa [Set.mem_iUnion, mem_neighborSet] using
    Set.ext_iff.mp (hT.biUnion_bridgeReachSet_neighborSet r) v

private lemma adj_root_of_mem_branchVerts_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r i u : V} (hi : i ∈ setToFinset (T.neighborSet r))
    (hu : u ∈ branchVerts T r i) :
    T.Adj r u ↔ u = i := by
  refine ⟨fun hru ↦ ?_, fun h ↦ h ▸ mem_setToFinset.mp hi⟩
  by_contra hui
  have hdisj := branchVerts_pairwiseDisjoint hT r hi (mem_setToFinset.mpr hru) (Ne.symm hui)
  exact Finset.disjoint_left.mp hdisj hu (mem_setToFinset.mpr (T.self_mem_bridgeReachSet u r))

private lemma biUnion_branchVerts_erase {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    (setToFinset (T.neighborSet r)).biUnion (fun i ↦ (branchVerts T r i).erase i) =
      setToFinset ((T.closedNeighborSet r)ᶜ) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_erase, mem_setToFinset, Set.mem_compl_iff,
    T.closedNeighborSet_def, Set.mem_insert_iff, mem_neighborSet]
  refine ⟨?_, fun hnot ↦ ?_⟩
  · rintro ⟨i, hri, hvi, hvbr⟩
    have hvr : v ≠ r := by
      rintro rfl
      exact (hT.isBridge_of_adj hri).notMem_bridgeReachSet_swap (mem_setToFinset.mp hvbr)
    exact not_or.mpr ⟨hvr, fun hrv ↦
      hvi ((adj_root_of_mem_branchVerts_iff hT (mem_setToFinset.mpr hri) hvbr).mp hrv)⟩
  · obtain ⟨hvr, hnadj⟩ := not_or.mp hnot
    have hmem : v ∈ setToFinset ({r}ᶜ : Set V) := mem_setToFinset.mpr hvr
    rw [← biUnion_branchVerts hT r, Finset.mem_biUnion] at hmem
    obtain ⟨i, hi, hvbr⟩ := hmem
    exact ⟨i, mem_setToFinset.mp hi, fun hvi ↦ hnadj (hvi ▸ mem_setToFinset.mp hi), hvbr⟩

private lemma vertexDegree_branchVerts_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r i : V} (hi : i ∈ setToFinset (T.neighborSet r))
    (v : ↥(branchVerts T r i)) :
    (vertexDegree T v.1 : ℤ) =
      (vertexDegree (branchSubtree T r i) v : ℤ) + if v = branchRoot T r i then 1 else 0 := by
  have hri : T.Adj r i := mem_setToFinset.mp hi
  have hr_not_in : r ∉ branchVerts T r i := fun hr ↦
    (hT.isBridge_of_adj hri).notMem_bridgeReachSet_swap (mem_setToFinset.mp hr)
  let emb : ↥(branchVerts T r i) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S_sub := (setToFinset ((branchSubtree T r i).neighborSet v)).map emb
  have hcard_sub : S_sub.card = vertexDegree (branchSubtree T r i) v := Finset.card_map emb
  have hmem_sub : ∀ w : V, w ∈ S_sub ↔ w ∈ branchVerts T r i ∧ T.Adj v.1 w := fun w ↦ by
    simp only [S_sub, Finset.mem_map, mem_setToFinset, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, huv, hwu⟩ ↦ hwu ▸ ⟨u.2, huv⟩, fun ⟨hw, huv⟩ ↦ ⟨⟨w, hw⟩, huv, rfl⟩⟩
  have hother : ∀ w : V, T.Adj v.1 w → w ≠ r → w ∈ branchVerts T r i := fun w hvw hwr ↦ by
    have hmem : w ∈ setToFinset ({r}ᶜ : Set V) := mem_setToFinset.mpr hwr
    rw [← biUnion_branchVerts hT r, Finset.mem_biUnion] at hmem
    obtain ⟨j, hj, hwj⟩ := hmem
    by_cases hji : j = i
    · exact hji ▸ hwj
    · exact (branchVerts_noadj hT r i hi j hj (Ne.symm hji) v.1 v.2 w hwj hvw).elim
  by_cases hvr : v = branchRoot T r i
  · have hvi : v.1 = i := congrArg Subtype.val hvr
    have hset : setToFinset (T.neighborSet v.1) = insert r S_sub := by
      ext w; rw [Finset.mem_insert, hmem_sub, mem_setToFinset, mem_neighborSet]
      refine ⟨fun hvw ↦ if hwr : w = r then Or.inl hwr else Or.inr ⟨hother w hvw hwr, hvw⟩, ?_⟩
      rintro (rfl | h2)
      · rw [hvi]; exact hri.symm
      · exact h2.2
    have hr_not_S : r ∉ S_sub := fun hr ↦ hr_not_in ((hmem_sub r).mp hr).1
    rw [vertexDegree_def, hset, Finset.card_insert_of_notMem hr_not_S, hcard_sub]; simp [hvr]
  · have hvi : v.1 ≠ i := fun h ↦ hvr (Subtype.ext h)
    have hset : setToFinset (T.neighborSet v.1) = S_sub := by
      ext w; rw [hmem_sub, mem_setToFinset, mem_neighborSet]
      refine ⟨fun hvw ↦ ⟨hother w hvw ?_, hvw⟩, And.right⟩
      rintro rfl; exact hvi ((adj_root_of_mem_branchVerts_iff hT hi v.2).mp hvw.symm)
    rw [vertexDegree_def, hset, hcard_sub]; simp [hvr]

private lemma absent_part_degreePolynomial {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    (∑ J ∈ T.indepFinsets with r ∉ J,
        C (2 * (J.card : ℤ) - ∑ v ∈ J, (vertexDegree T v : ℤ)) * X ^ J.card) =
      ∑ i ∈ setToFinset (T.neighborSet r),
        (degreePolynomial (branchSubtree T r i) (branchRoot T r i) +
            (branchSubtree T r i).independencePolynomial -
            (deleteVertex (branchSubtree T r i) (branchRoot T r i)).independencePolynomial) *
          ∏ j ∈ (setToFinset (T.neighborSet r)).erase i,
            (branchSubtree T r j).independencePolynomial := by
  let N := setToFinset (T.neighborSet r)
  let U := branchVerts T r
  have hfilt : (T.indepFinsets.filter fun J : Finset V ↦ r ∉ J) =
      indepFinsetsIn T (N.biUnion U) := by
    rw [biUnion_branchVerts hT r, indepFinsetsIn_compl_singleton_eq]
  rw [hfilt]
  have hcongr : (∑ J ∈ indepFinsetsIn T (N.biUnion U),
        C (2 * (J.card : ℤ) - ∑ v ∈ J, (vertexDegree T v : ℤ)) * X ^ J.card) =
      ∑ J ∈ indepFinsetsIn T (N.biUnion U),
        C (∑ i ∈ N, (2 * ((J ∩ U i).card : ℤ) - ∑ v ∈ J ∩ U i, (vertexDegree T v : ℤ))) *
          X ^ J.card := by
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    obtain ⟨hcard, hdeg⟩ := sum_inter_biUnion_eq (branchVerts_pairwiseDisjoint hT r)
      (Finset.coe_subset.mp (mem_indepFinsetsIn.mp hJ).2) (fun v ↦ (vertexDegree T v : ℤ))
    have hcard' : (J.card : ℤ) = ∑ i ∈ N, ((J ∩ U i).card : ℤ) := by exact_mod_cast hcard
    rw [hcard', hdeg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hfact := sum_additive_weight_biUnion_eq T N U (branchVerts_pairwiseDisjoint hT r)
    (branchVerts_noadj hT r) (fun _ K ↦ 2 * (K.card : ℤ) - ∑ v ∈ K, (vertexDegree T v : ℤ))
  rw [hcongr, hfact]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  rw [sum_indepFinsetsIn_eq_induce, degreePolynomial_eq_sum,
    (branchSubtree T r i).independencePolynomial_def, independencePolynomial_deleteVertex_eq_filter]
  have hdiff : ((∑ I ∈ (branchSubtree T r i).indepFinsets, (X : ℤ[X]) ^ I.card) -
        ∑ I ∈ (branchSubtree T r i).indepFinsets with branchRoot T r i ∉ I,
          (X : ℤ[X]) ^ I.card) =
      ∑ I ∈ (branchSubtree T r i).indepFinsets,
        C (if branchRoot T r i ∈ I then (1 : ℤ) else 0) * X ^ I.card := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hr : branchRoot T r i ∈ I <;> simp [hr]
  rw [add_sub_assoc, hdiff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.card_map, Finset.sum_map, ← add_mul, ← map_add]
  congr 2
  have hdeg_sum : (∑ x ∈ I, (vertexDegree T
      ((⟨Subtype.val, Subtype.val_injective⟩ : ↥(branchVerts T r i) ↪ V) x) : ℤ)) =
      (∑ v ∈ I, (vertexDegree (branchSubtree T r i) v : ℤ)) +
        if branchRoot T r i ∈ I then 1 else 0 := by
    have hpt : ∀ v ∈ I, (vertexDegree T
        ((⟨Subtype.val, Subtype.val_injective⟩ : ↥(branchVerts T r i) ↪ V) v) : ℤ) =
        (vertexDegree (branchSubtree T r i) v : ℤ) + if v = branchRoot T r i then 1 else 0 :=
      fun v _ ↦ vertexDegree_branchVerts_eq hT hi v
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1; by_cases hmem : branchRoot T r i ∈ I <;> simp [hmem]
  have hfinal : 2 * (I.card : ℤ) - (∑ x ∈ I, (vertexDegree T
      ((⟨Subtype.val, Subtype.val_injective⟩ : ↥(branchVerts T r i) ↪ V) x) : ℤ)) =
      (2 * (I.card : ℤ) - (∑ v ∈ I, (vertexDegree (branchSubtree T r i) v : ℤ)) -
        if branchRoot T r i ∈ I then 2 else 0) +
        if branchRoot T r i ∈ I then 1 else 0 := by
    rw [hdeg_sum]
    by_cases hmem : branchRoot T r i ∈ I
    · simp [hmem]; ring
    · simp [hmem]
  exact hfinal

private lemma occupied_part_degreePolynomial {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    (∑ J ∈ T.indepFinsets with r ∈ J,
        C (2 * (J.card : ℤ) - (∑ v ∈ J, (vertexDegree T v : ℤ)) - 2) * X ^ J.card) =
      X * (∑ i ∈ setToFinset (T.neighborSet r),
        companionDegreePolynomial (branchSubtree T r i) (branchRoot T r i) *
          ∏ j ∈ (setToFinset (T.neighborSet r)).erase i,
            (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial) -
      ∑ i ∈ setToFinset (T.neighborSet r),
        ((branchSubtree T r i).independencePolynomial -
            (deleteVertex (branchSubtree T r i) (branchRoot T r i)).independencePolynomial) *
          ∏ j ∈ (setToFinset (T.neighborSet r)).erase i,
            (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial := by
  let N := setToFinset (T.neighborSet r)
  let U' : V → Finset V := fun i ↦ (branchVerts T r i).erase i
  have hU'_disj : (N : Set V).PairwiseDisjoint U' :=
    fun i hi j hj hij ↦ (branchVerts_pairwiseDisjoint hT r hi hj hij).mono
      (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hU'_noadj : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → ∀ u ∈ U' i, ∀ w ∈ U' j, ¬ T.Adj u w :=
    fun i hi j hj hij u hu w hw ↦
      branchVerts_noadj hT r i hi j hj hij u (Finset.mem_of_mem_erase hu)
        w (Finset.mem_of_mem_erase hw)
  have hbi := biUnion_branchVerts_erase hT r
  have hmaps : ∀ J ∈ T.indepFinsets.filter (fun J : Finset V ↦ r ∈ J),
      J.erase r ∈ indepFinsetsIn T (N.biUnion U') := by
    intro J hJ
    obtain ⟨hJmem, hrJ⟩ := Finset.mem_filter.mp hJ
    have hJind := (T.mem_indepFinsets J).mp hJmem
    rw [hbi, mem_indepFinsetsIn, coe_setToFinset]
    refine ⟨hJind.mono fun x hx ↦ Finset.mem_of_mem_erase hx, fun x hx hmem ↦ ?_⟩
    have hx' : x ∈ J.erase r := hx
    rw [T.closedNeighborSet_def, Set.mem_insert_iff, mem_neighborSet] at hmem
    exact hmem.elim (fun hxr ↦ Finset.notMem_erase r J (hxr ▸ hx'))
      (hJind hrJ (Finset.mem_of_mem_erase hx') (Finset.ne_of_mem_erase hx').symm)
  have hbij : (∑ J ∈ T.indepFinsets with r ∈ J,
        C (2 * (J.card : ℤ) - (∑ v ∈ J, (vertexDegree T v : ℤ)) - 2) * X ^ J.card) =
      X * ∑ K ∈ indepFinsetsIn T (N.biUnion U'),
        C (∑ i ∈ N, (2 * ((K ∩ U' i).card : ℤ) - (∑ v ∈ K ∩ U' i, (vertexDegree T v : ℤ)) - 1)) *
          X ^ K.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun J ↦ J.erase r) (fun K ↦ insert r K) hmaps
      (fun K hK ↦ ?_) (fun J hJ ↦ Finset.insert_erase (Finset.mem_filter.mp hJ).2)
      (fun K hK ↦ ?_) (fun J hJ ↦ ?_)
    · rw [hbi, mem_indepFinsetsIn, coe_setToFinset] at hK
      obtain ⟨hKind, hKsub⟩ := hK
      rw [Finset.mem_filter, T.mem_indepFinsets]
      refine ⟨fun x hx y hy hxy hadj ↦ ?_, Finset.mem_insert_self r K⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxK <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyK
      · exact hxy rfl
      · exact hKsub hyK (by rw [T.closedNeighborSet_def]; exact Or.inr hadj)
      · exact hKsub hxK (by rw [T.closedNeighborSet_def]; exact Or.inr hadj.symm)
      · exact hKind hxK hyK hxy hadj
    · rw [hbi, mem_indepFinsetsIn, coe_setToFinset] at hK
      exact Finset.erase_insert fun hr ↦ hK.2 hr (by simp [T.closedNeighborSet_def])
    · have hrJ : r ∈ J := (Finset.mem_filter.mp hJ).2
      let K := J.erase r
      obtain ⟨hKcard_nat, hKdeg⟩ := sum_inter_biUnion_eq hU'_disj
        (Finset.coe_subset.mp (mem_indepFinsetsIn.mp (hmaps J hJ)).2)
        (fun v ↦ (vertexDegree T v : ℤ))
      have hKcard : (K.card : ℤ) = ∑ i ∈ N, ((K ∩ U' i).card : ℤ) := by exact_mod_cast hKcard_nat
      have hJcard : (J.card : ℤ) = (K.card : ℤ) + 1 := by
        exact_mod_cast (Finset.card_erase_add_one hrJ).symm
      have hJdeg : (∑ v ∈ J, (vertexDegree T v : ℤ)) =
          (N.card : ℤ) + ∑ v ∈ K, (vertexDegree T v : ℤ) := by
        conv_lhs => rw [← Finset.insert_erase hrJ]
        rw [Finset.sum_insert (Finset.notMem_erase r J), vertexDegree_def]
      have hrhs : ∑ i ∈ N, (2 * ((K ∩ U' i).card : ℤ) -
            (∑ v ∈ K ∩ U' i, (vertexDegree T v : ℤ)) - 1) =
          2 * (∑ i ∈ N, ((K ∩ U' i).card : ℤ)) -
            (∑ i ∈ N, ∑ v ∈ K ∩ U' i, (vertexDegree T v : ℤ)) - (N.card : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      have hw_eq : 2 * (J.card : ℤ) - (∑ v ∈ J, (vertexDegree T v : ℤ)) - 2 =
          ∑ i ∈ N, (2 * ((K ∩ U' i).card : ℤ) -
            (∑ v ∈ K ∩ U' i, (vertexDegree T v : ℤ)) - 1) := by
        rw [hrhs, ← hKcard, ← hKdeg, hJcard, hJdeg]; ring
      have hpow : (X : ℤ[X]) ^ J.card = X * X ^ K.card := by
        rw [← Finset.card_erase_add_one hrJ, pow_succ']
      rw [hw_eq, hpow]; ring
  have hfact := sum_additive_weight_biUnion_eq T N U' hU'_disj hU'_noadj
    (fun _ K₀ ↦ 2 * (K₀.card : ℤ) - (∑ v ∈ K₀, (vertexDegree T v : ℤ)) - 1)
  rw [hbij, hfact, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hprod_eq : (∏ j ∈ N.erase i, (T.induce (U' j : Set V)).independencePolynomial) =
      ∏ j ∈ N.erase i,
        (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial :=
    Finset.prod_congr rfl fun j _ ↦
      independencePolynomial_induce_erase_eq_deleteVertex T (branchVerts T r j) (branchRoot T r j)
  have hterm_eq : (∑ K ∈ indepFinsetsIn T (U' i),
        C (2 * (K.card : ℤ) - (∑ v ∈ K, (vertexDegree T v : ℤ)) - 1) * (X : ℤ[X]) ^ K.card) =
      companionDegreePolynomial (branchSubtree T r i) (branchRoot T r i) -
        (deleteClosedNhbd (branchSubtree T r i) (branchRoot T r i)).independencePolynomial := by
    rw [companionDegreePolynomial_eq_sum, add_sub_cancel_right, indepFinsetsIn_erase,
      Finset.sum_filter, Finset.sum_filter, sum_indepFinsetsIn_eq_induce]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hmem : i ∈ I.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ branchRoot T r i ∈ I := by
      rw [Finset.mem_map]
      exact ⟨fun ⟨u, hu, hui⟩ ↦ (Subtype.ext hui : u = branchRoot T r i) ▸ hu,
        fun h ↦ ⟨branchRoot T r i, h, rfl⟩⟩
    by_cases hr : branchRoot T r i ∈ I
    · simp [hmem, hr]
    · simp only [hmem, hr, not_false_eq_true, ↓reduceIte, Finset.card_map, Finset.sum_map]
      congr 2
      have hdeg : (∑ v ∈ I, (vertexDegree T
          ((⟨Subtype.val, Subtype.val_injective⟩ : ↥(branchVerts T r i) ↪ V) v) : ℤ)) =
          ∑ v ∈ I, (vertexDegree (branchSubtree T r i) v : ℤ) :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hne : v ≠ branchRoot T r i := fun h ↦ hr (h ▸ hv)
          have hpt := vertexDegree_branchVerts_eq hT hi v
          simp only [hne, ↓reduceIte, add_zero] at hpt
          exact hpt
      exact congrArg (fun s : ℤ ↦ 2 * (I.card : ℤ) - s - 1) hdeg
  have hX_Z : X *
      (deleteClosedNhbd (branchSubtree T r i) (branchRoot T r i)).independencePolynomial =
      (branchSubtree T r i).independencePolynomial -
        (deleteVertex (branchSubtree T r i) (branchRoot T r i)).independencePolynomial := by
    rw [independencePolynomial_eq_deleteVertex_add (branchSubtree T r i) (branchRoot T r i)]; ring
  rw [hprod_eq, hterm_eq]
  rw [← mul_assoc]
  calc
    X * (companionDegreePolynomial (branchSubtree T r i) (branchRoot T r i) -
        (deleteClosedNhbd (branchSubtree T r i) (branchRoot T r i)).independencePolynomial) *
        ∏ j ∈ N.erase i,
          (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial
      = X * companionDegreePolynomial (branchSubtree T r i) (branchRoot T r i) *
          ∏ j ∈ N.erase i,
            (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial -
        (X * (deleteClosedNhbd (branchSubtree T r i) (branchRoot T r i)).independencePolynomial) *
          ∏ j ∈ N.erase i,
            (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial := by
        ring
    _ = X * companionDegreePolynomial (branchSubtree T r i) (branchRoot T r i) *
          ∏ j ∈ N.erase i,
            (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial -
        ((branchSubtree T r i).independencePolynomial -
            (deleteVertex (branchSubtree T r i) (branchRoot T r i)).independencePolynomial) *
          ∏ j ∈ N.erase i,
            (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial := by
        rw [hX_Z]
    _ = X * (companionDegreePolynomial (branchSubtree T r i) (branchRoot T r i) *
          ∏ j ∈ N.erase i,
            (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial) -
        ((branchSubtree T r i).independencePolynomial -
            (deleteVertex (branchSubtree T r i) (branchRoot T r i)).independencePolynomial) *
          ∏ j ∈ N.erase i,
            (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial := by
        ring

/-- Recurrence for the rooted degree polynomial $D_T$ of a tree `T` in terms of the polynomials
$D_{T_i}$, $E_{T_i}$, $Z_{T_i}$, and $Z_{T_i - r_i}$ of its child subtrees at root `r`. -/
theorem degreePolynomial_tree_eq {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    degreePolynomial T r =
      (∑ i ∈ setToFinset (T.neighborSet r),
        degreePolynomial (branchSubtree T r i) (branchRoot T r i) *
          ∏ j ∈ (setToFinset (T.neighborSet r)).erase i,
            (branchSubtree T r j).independencePolynomial) +
      (∑ i ∈ setToFinset (T.neighborSet r),
        ((branchSubtree T r i).independencePolynomial -
            (deleteVertex (branchSubtree T r i) (branchRoot T r i)).independencePolynomial) *
          ((∏ j ∈ (setToFinset (T.neighborSet r)).erase i,
              (branchSubtree T r j).independencePolynomial) -
            ∏ j ∈ (setToFinset (T.neighborSet r)).erase i,
              (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial)) +
      X * ∑ i ∈ setToFinset (T.neighborSet r),
        companionDegreePolynomial (branchSubtree T r i) (branchRoot T r i) *
          ∏ j ∈ (setToFinset (T.neighborSet r)).erase i,
            (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial := by
  have hsplit : degreePolynomial T r =
      (∑ J ∈ T.indepFinsets with r ∉ J,
        C (2 * (J.card : ℤ) - ∑ v ∈ J, (vertexDegree T v : ℤ)) * X ^ J.card) +
      (∑ J ∈ T.indepFinsets with r ∈ J,
        C (2 * (J.card : ℤ) - (∑ v ∈ J, (vertexDegree T v : ℤ)) - 2) * X ^ J.card) := by
    rw [degreePolynomial_eq_sum,
      ← Finset.sum_filter_add_sum_filter_not T.indepFinsets (fun J ↦ r ∉ J)]
    congr 1
    · exact Finset.sum_congr rfl fun J hJ ↦ by simp [(Finset.mem_filter.mp hJ).2]
    · have hnot : (T.indepFinsets.filter fun J ↦ ¬ r ∉ J) =
          T.indepFinsets.filter fun J ↦ r ∈ J := by ext J; simp
      rw [hnot]; exact Finset.sum_congr rfl fun J hJ ↦ by simp [(Finset.mem_filter.mp hJ).2]
  rw [hsplit, absent_part_degreePolynomial hT r, occupied_part_degreePolynomial hT r]
  have hlin : ∀ (s : Finset V) (d a p q : V → ℤ[X]) (y : ℤ[X]),
      (∑ i ∈ s, (d i + a i) * p i) + (y - ∑ i ∈ s, a i * q i) =
        (∑ i ∈ s, d i * p i) + (∑ i ∈ s, a i * (p i - q i)) + y := fun s d a p q y ↦ by
    have h1 : (∑ i ∈ s, (d i + a i) * p i) =
        (∑ i ∈ s, d i * p i) + ∑ i ∈ s, a i * p i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
    have h2 : (∑ i ∈ s, a i * (p i - q i)) =
        (∑ i ∈ s, a i * p i) - ∑ i ∈ s, a i * q i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
    rw [h1, h2]; ring
  simpa [add_sub_assoc] using hlin (setToFinset (T.neighborSet r))
    (fun i ↦ degreePolynomial (branchSubtree T r i) (branchRoot T r i))
    (fun i ↦ (branchSubtree T r i).independencePolynomial -
      (deleteVertex (branchSubtree T r i) (branchRoot T r i)).independencePolynomial)
    (fun i ↦ ∏ j ∈ (setToFinset (T.neighborSet r)).erase i,
      (branchSubtree T r j).independencePolynomial)
    (fun i ↦ ∏ j ∈ (setToFinset (T.neighborSet r)).erase i,
      (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial)
    (X * ∑ i ∈ setToFinset (T.neighborSet r),
      companionDegreePolynomial (branchSubtree T r i) (branchRoot T r i) *
        ∏ j ∈ (setToFinset (T.neighborSet r)).erase i,
          (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial)

/-- Recurrence for the companion degree polynomial $E_T$ of a tree `T` in terms of the polynomials
$D_{T_i}$, $Z_{T_i}$, and $Z_{T_i - r_i}$ of its child subtrees at root `r`. -/
theorem companionDegreePolynomial_tree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    companionDegreePolynomial T r =
      (∑ i ∈ setToFinset (T.neighborSet r),
        degreePolynomial (branchSubtree T r i) (branchRoot T r i) *
          ∏ j ∈ (setToFinset (T.neighborSet r)).erase i,
            (branchSubtree T r j).independencePolynomial) +
      ∑ S ∈ (setToFinset (T.neighborSet r)).powerset with 2 ≤ S.card,
        ((S.card - 1 : ℕ) : ℤ[X]) *
          (∏ i ∈ S,
            ((branchSubtree T r i).independencePolynomial -
              (deleteVertex (branchSubtree T r i) (branchRoot T r i)).independencePolynomial)) *
          ∏ j ∈ setToFinset (T.neighborSet r) \ S,
            (deleteVertex (branchSubtree T r j) (branchRoot T r j)).independencePolynomial := by
  let N := setToFinset (T.neighborSet r)
  let a : V → ℤ[X] := fun i ↦ (branchSubtree T r i).independencePolynomial -
    (deleteVertex (branchSubtree T r i) (branchRoot T r i)).independencePolynomial
  let b : V → ℤ[X] := fun i ↦
    (deleteVertex (branchSubtree T r i) (branchRoot T r i)).independencePolynomial
  have hba : ∀ i, b i + a i = (branchSubtree T r i).independencePolynomial :=
    fun i ↦ by dsimp [a, b]; ring
  have hZdel : (deleteVertex T r).independencePolynomial = ∏ i ∈ N, (b i + a i) := by
    have hbi := biUnion_branchVerts hT r
    have heq : (deleteVertex T r).independencePolynomial =
        (T.induce ((N.biUnion (branchVerts T r) : Finset V) : Set V)).independencePolynomial := by
      rw [independencePolynomial_induce_finset, ← hbi, ← independencePolynomial_induce_finset]
    rw [heq, independencePolynomial_biUnion_eq_prod T N (branchVerts T r)
      (branchVerts_pairwiseDisjoint hT r) (branchVerts_noadj hT r)]
    exact Finset.prod_congr rfl fun i _ ↦ (hba i).symm
  have hZnhbd : (deleteClosedNhbd T r).independencePolynomial = ∏ i ∈ N, b i := by
    let U' : V → Finset V := fun i ↦ (branchVerts T r i).erase i
    have hbi := biUnion_branchVerts_erase hT r
    have hU'_disj : (N : Set V).PairwiseDisjoint U' :=
      fun i hi j hj hij ↦ (branchVerts_pairwiseDisjoint hT r hi hj hij).mono
        (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hU'_noadj : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → ∀ u ∈ U' i, ∀ w ∈ U' j, ¬ T.Adj u w :=
      fun i hi j hj hij u hu w hw ↦
        branchVerts_noadj hT r i hi j hj hij u (Finset.mem_of_mem_erase hu)
          w (Finset.mem_of_mem_erase hw)
    have heq : (deleteClosedNhbd T r).independencePolynomial =
        (T.induce ((N.biUnion U' : Finset V) : Set V)).independencePolynomial := by
      rw [independencePolynomial_induce_finset, ← hbi, ← independencePolynomial_induce_finset]
    rw [heq, independencePolynomial_biUnion_eq_prod T N U' hU'_disj hU'_noadj]
    exact Finset.prod_congr rfl fun i _ ↦
      independencePolynomial_induce_erase_eq_deleteVertex T (branchVerts T r i) (branchRoot T r i)
  have hsplit : (∑ J ∈ T.indepFinsets with r ∉ J,
        C (2 * (J.card : ℤ) - (∑ v ∈ J, (vertexDegree T v : ℤ)) - 1) * X ^ J.card) =
      (∑ J ∈ T.indepFinsets with r ∉ J,
        C (2 * (J.card : ℤ) - ∑ v ∈ J, (vertexDegree T v : ℤ)) * X ^ J.card) -
      (deleteVertex T r).independencePolynomial := by
    rw [independencePolynomial_deleteVertex_eq_filter, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [map_sub, map_one, sub_mul, one_mul]
  rw [companionDegreePolynomial_eq_sum, hsplit, absent_part_degreePolynomial hT r, hZdel, hZnhbd]
  have hsum_split : (∑ i ∈ N, (degreePolynomial (branchSubtree T r i) (branchRoot T r i) + a i) *
        ∏ j ∈ N.erase i, (branchSubtree T r j).independencePolynomial) =
      (∑ i ∈ N, degreePolynomial (branchSubtree T r i) (branchRoot T r i) *
        ∏ j ∈ N.erase i, (branchSubtree T r j).independencePolynomial) +
      ∑ i ∈ N, a i * ∏ j ∈ N.erase i, (b j + a j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp : (∏ j ∈ N.erase i, (branchSubtree T r j).independencePolynomial) =
        ∏ j ∈ N.erase i, (b j + a j) := Finset.prod_congr rfl fun j _ ↦ (hba j).symm
    rw [add_mul, hp]
  have hd_a : ∀ i, degreePolynomial (branchSubtree T r i) (branchRoot T r i) +
      (branchSubtree T r i).independencePolynomial -
      (deleteVertex (branchSubtree T r i) (branchRoot T r i)).independencePolynomial =
      degreePolynomial (branchSubtree T r i) (branchRoot T r i) + a i :=
    fun i ↦ by dsimp [a]; ring
  simp_rw [hd_a]
  rw [hsum_split, ← sum_mul_prod_erase_sub_prod_sub N a b]; ring

private def PolyCoeffNonneg (p : Polynomial ℤ) : Prop := ∀ k : ℕ, 0 ≤ p.coeff k

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coeff_add, ih]

private lemma polyCoeffNonneg_one : PolyCoeffNonneg 1 := fun k ↦ by
  rw [coeff_one]; split_ifs <;> norm_num

private lemma polyCoeffNonneg_X : PolyCoeffNonneg X := fun k ↦ by
  rw [coeff_X]; split_ifs <;> norm_num

private lemma polyCoeffNonneg_natCast (n : ℕ) : PolyCoeffNonneg (n : ℤ[X]) := fun k ↦ by
  rw [coeff_natCast_ite]; split_ifs <;> omega

private lemma PolyCoeffNonneg.add {p q : ℤ[X]} (hp : PolyCoeffNonneg p) (hq : PolyCoeffNonneg q) :
    PolyCoeffNonneg (p + q) :=
  fun k ↦ by rw [coeff_add]; exact add_nonneg (hp k) (hq k)

private lemma PolyCoeffNonneg.mul {p q : ℤ[X]} (hp : PolyCoeffNonneg p) (hq : PolyCoeffNonneg q) :
    PolyCoeffNonneg (p * q) :=
  fun k ↦ by rw [coeff_mul]; exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

private lemma polyCoeffNonneg_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (hf : ∀ i ∈ s, PolyCoeffNonneg (f i)) : PolyCoeffNonneg (∑ i ∈ s, f i) :=
  fun k ↦ by rw [coeff_finset_sum]; exact Finset.sum_nonneg fun i hi ↦ hf i hi k

private lemma polyCoeffNonneg_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (hf : ∀ i ∈ s, PolyCoeffNonneg (f i)) : PolyCoeffNonneg (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using polyCoeffNonneg_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma polyCoeffNonneg_independencePolynomial {W : Type*} [Fintype W] (G : SimpleGraph W) :
    PolyCoeffNonneg G.independencePolynomial := by
  rw [G.independencePolynomial_def]
  refine polyCoeffNonneg_sum G.indepFinsets _ fun J _ k ↦ ?_
  by_cases hk : k = J.card <;> simp [hk]

private lemma polyCoeffNonneg_independencePolynomial_sub_deleteVertex {W : Type*} [Fintype W]
    (G : SimpleGraph W) (v : W) :
    PolyCoeffNonneg (G.independencePolynomial - (deleteVertex G v).independencePolynomial) := by
  have heq : G.independencePolynomial - (deleteVertex G v).independencePolynomial =
      X * (deleteClosedNhbd G v).independencePolynomial := by
    rw [independencePolynomial_eq_deleteVertex_add G v]; ring
  rw [heq]; exact polyCoeffNonneg_X.mul (polyCoeffNonneg_independencePolynomial _)

private lemma polyCoeffNonneg_prod_sub_prod {ι : Type*} (s : Finset ι) (f g : ι → ℤ[X])
    (hg : ∀ i ∈ s, PolyCoeffNonneg (g i)) (hdiff : ∀ i ∈ s, PolyCoeffNonneg (f i - g i)) :
    PolyCoeffNonneg ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => intro k; simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hsplit : f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
        (f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) := by ring
    rw [hsplit]
    have hf : ∀ j ∈ s, PolyCoeffNonneg (f j) := fun j hj ↦ by
      have hj' : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hfj : f j = g j + (f j - g j) := by ring
      rw [hfj]; exact (hg j hj').add (hdiff j hj')
    exact ((hdiff i (Finset.mem_insert_self i s)).mul (polyCoeffNonneg_prod s f hf)).add
      ((hg i (Finset.mem_insert_self i s)).mul
        (ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hdiff j (Finset.mem_insert_of_mem hj))))

private theorem degree_and_companion_coeff_nonneg.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    PolyCoeffNonneg (degreePolynomial T r) ∧
      PolyCoeffNonneg (companionDegreePolynomial T r) := by
  let P : ℕ → Prop := fun n ↦
    ∀ (W : Type u) [Fintype W] (H : SimpleGraph W), H.IsTree → Fintype.card W = n →
      ∀ x : W, PolyCoeffNonneg (degreePolynomial H x) ∧
        PolyCoeffNonneg (companionDegreePolynomial H x)
  suffices hall : ∀ n : ℕ, P n from hall (Fintype.card V) V T hT rfl r
  intro n
  refine Nat.strong_induction_on n fun n ih W _ H hH hcard x ↦ ?_
  classical
  have hchild : ∀ i ∈ setToFinset (H.neighborSet x),
      PolyCoeffNonneg (degreePolynomial (branchSubtree H x i) (branchRoot H x i)) ∧
        PolyCoeffNonneg (companionDegreePolynomial (branchSubtree H x i) (branchRoot H x i)) := by
    intro i hi
    have hxi : H.Adj x i := mem_setToFinset.mp hi
    have htree_set : (H.induce (H.bridgeReachSet i x)).IsTree :=
      hH.isTree_induce_bridgeReachSet i x
    have hiso : branchSubtree H x i ≃g H.induce (H.bridgeReachSet i x) :=
      { toFun := fun v ↦ ⟨v.1, mem_setToFinset.mp v.2⟩
        invFun := fun v ↦ ⟨v.1, mem_setToFinset.mpr v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have htree : (branchSubtree H x i).IsTree :=
      ⟨{ preconnected := fun a b ↦ by
           have hr := (htree_set.connected (hiso a) (hiso b)).map hiso.symm.toHom
           simpa using hr
         nonempty := ⟨branchRoot H x i⟩ },
        hH.isAcyclic.comap (Embedding.induce (G := H) (branchVerts H x i : Set W)).toHom
          (Embedding.induce (G := H) (branchVerts H x i : Set W)).injective⟩
    have hx_not : x ∉ branchVerts H x i := fun hx ↦
      (hH.isBridge_of_adj hxi).notMem_bridgeReachSet_swap (mem_setToFinset.mp hx)
    have hssub : branchVerts H x i ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq ↦ hx_not (heq ▸ Finset.mem_univ x)⟩
    have hlt : Fintype.card ↥(branchVerts H x i) < n := by
      rw [Fintype.card_coe, ← hcard, ← Finset.card_univ]
      exact Finset.card_lt_card hssub
    exact ih _ hlt ↥(branchVerts H x i) (branchSubtree H x i) htree rfl (branchRoot H x i)
  refine ⟨?_, ?_⟩
  · rw [degreePolynomial_tree_eq hH x]
    refine ((polyCoeffNonneg_sum _ _ fun i hi ↦ ?_).add
      (polyCoeffNonneg_sum _ _ fun _ _ ↦ ?_)).add
      (polyCoeffNonneg_X.mul (polyCoeffNonneg_sum _ _ fun i hi ↦ ?_))
    · exact (hchild i hi).1.mul (polyCoeffNonneg_prod _ _ fun _ _ ↦
        polyCoeffNonneg_independencePolynomial _)
    · exact (polyCoeffNonneg_independencePolynomial_sub_deleteVertex _ _).mul
        (polyCoeffNonneg_prod_sub_prod _ _ _
          (fun _ _ ↦ polyCoeffNonneg_independencePolynomial _)
          (fun _ _ ↦ polyCoeffNonneg_independencePolynomial_sub_deleteVertex _ _))
    · exact (hchild i hi).2.mul (polyCoeffNonneg_prod _ _ fun _ _ ↦
        polyCoeffNonneg_independencePolynomial _)
  · rw [companionDegreePolynomial_tree_eq hH x]
    refine (polyCoeffNonneg_sum _ _ fun i hi ↦ ?_).add
      (polyCoeffNonneg_sum _ _ fun _ _ ↦ ?_)
    · exact (hchild i hi).1.mul (polyCoeffNonneg_prod _ _ fun _ _ ↦
        polyCoeffNonneg_independencePolynomial _)
    · exact ((polyCoeffNonneg_natCast _).mul
        (polyCoeffNonneg_prod _ _ fun _ _ ↦
          polyCoeffNonneg_independencePolynomial_sub_deleteVertex _ _)).mul
        (polyCoeffNonneg_prod _ _ fun _ _ ↦ polyCoeffNonneg_independencePolynomial _)

/-- For every finite tree `T` rooted at `r`, the polynomial $D_T$ has nonnegative coefficients. -/
theorem degreePolynomial_coeff_nonneg {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (k : ℕ) :
    0 ≤ (degreePolynomial T r).coeff k :=
  (degree_and_companion_coeff_nonneg hT r).1 k

/-- For every finite tree `T` rooted at `r`, the companion polynomial $E_T$ has nonnegative
coefficients. -/
theorem companionDegreePolynomial_coeff_nonneg {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (k : ℕ) :
    0 ≤ (companionDegreePolynomial T r).coeff k :=
  (degree_and_companion_coeff_nonneg hT r).2 k

/-- In any finite forest `F`, summing vertex degrees across all independent sets of size `k` yields
at most $2 k i_k(F)$. -/
theorem acyclic_sum_vertexDegree_indepSets_le {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (k : ℕ) :
    (∑ J ∈ indepFinsetsOfCard F k, ∑ v ∈ J, vertexDegree F v) ≤ 2 * k * F.indepSetCount k := by
  classical
  let compSet : F.ConnectedComponent → Finset V := fun c ↦ setToFinset c.supp
  let compRoot : (c : F.ConnectedComponent) → ↥(compSet c) :=
    fun c ↦ ⟨c.nonempty_supp.some, mem_setToFinset.mpr c.nonempty_supp.some_mem⟩
  have hdisj : ((Finset.univ : Finset F.ConnectedComponent) : Set F.ConnectedComponent)
      |>.PairwiseDisjoint compSet := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (((c₁.mem_supp_iff v).mp (mem_setToFinset.mp hv₁)).symm.trans
      ((c₂.mem_supp_iff v).mp (mem_setToFinset.mp hv₂)))
  have hnoadj : ∀ c₁ ∈ (Finset.univ : Finset F.ConnectedComponent),
      ∀ c₂ ∈ (Finset.univ : Finset F.ConnectedComponent), c₁ ≠ c₂ →
      ∀ u ∈ compSet c₁, ∀ w ∈ compSet c₂, ¬ F.Adj u w := by
    intro c₁ _ c₂ _ hne u hu w hw hadj
    have hc₁ := (c₁.mem_supp_iff u).mp (mem_setToFinset.mp hu)
    have hc₂ := (c₂.mem_supp_iff w).mp (mem_setToFinset.mp hw)
    exact hne (hc₁.symm.trans ((ConnectedComponent.sound hadj.reachable).trans hc₂))
  have hbi : (Finset.univ : Finset F.ConnectedComponent).biUnion compSet = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compSet, mem_setToFinset,
      ConnectedComponent.mem_supp_iff, iff_true]
    exact ⟨F.connectedComponentMk v, rfl⟩
  have htree : ∀ c : F.ConnectedComponent, (F.induce (compSet c : Set V)).IsTree := fun c ↦ by
    have hpre : (F.induce (compSet c : Set V)).Preconnected := fun a b ↦ by
      have ha := (c.mem_supp_iff a.1).mp (mem_setToFinset.mp a.2)
      have hb := (c.mem_supp_iff b.1).mp (mem_setToFinset.mp b.2)
      obtain ⟨p⟩ := ConnectedComponent.exact (ha.trans hb.symm)
      exact ⟨p.induce (compSet c : Set V) fun z hz ↦
        mem_setToFinset.mpr ((c.mem_supp_iff z).mpr
          ((ConnectedComponent.sound (p.takeUntil z hz).reachable).symm.trans ha))⟩
    exact ⟨{ preconnected := hpre, nonempty := ⟨compRoot c⟩ },
      hF.comap (Embedding.induce (G := F) (compSet c : Set V)).toHom
        (Embedding.induce (G := F) (compSet c : Set V)).injective⟩
  have hdeg_comp : ∀ (c : F.ConnectedComponent) (v : ↥(compSet c)),
      vertexDegree F v.1 = vertexDegree (F.induce (compSet c : Set V)) v := fun c v ↦ by
    let emb : ↥(compSet c) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hset : setToFinset (F.neighborSet v.1) =
        (setToFinset ((F.induce (compSet c : Set V)).neighborSet v)).map emb := by
      ext w
      simp only [Finset.mem_map, mem_setToFinset, mem_neighborSet, emb, Function.Embedding.coeFn_mk]
      refine ⟨fun hvw ↦ ?_, fun ⟨u, huv, hwu⟩ ↦ hwu ▸ huv⟩
      have hvc := (c.mem_supp_iff v.1).mp (mem_setToFinset.mp v.2)
      have hwc : w ∈ compSet c := mem_setToFinset.mpr ((c.mem_supp_iff w).mpr
        ((ConnectedComponent.sound hvw.symm.reachable).trans hvc))
      exact ⟨⟨w, hwc⟩, hvw, rfl⟩
    rw [vertexDegree_def, vertexDegree_def, hset, Finset.card_map]
  let P_forest : ℤ[X] :=
    ∑ c : F.ConnectedComponent,
      degreePolynomial (F.induce (compSet c : Set V)) (compRoot c) *
        ∏ c' ∈ (Finset.univ : Finset F.ConnectedComponent).erase c,
          (F.induce (compSet c' : Set V)).independencePolynomial
  have hP_nonneg : 0 ≤ P_forest.coeff k :=
    polyCoeffNonneg_sum _ _ (fun c _ ↦
      (degree_and_companion_coeff_nonneg (htree c) (compRoot c)).1.mul
        (polyCoeffNonneg_prod _ _ fun _ _ ↦ polyCoeffNonneg_independencePolynomial _)) k
  let w : F.ConnectedComponent → Finset V → ℤ := fun c K ↦
    2 * (K.card : ℤ) - (∑ v ∈ K, (vertexDegree F v : ℤ)) -
      if (compRoot c : V) ∈ K then 2 else 0
  have hP_eq : P_forest =
      ∑ J ∈ F.indepFinsets, C (∑ c : F.ConnectedComponent, w c (J ∩ compSet c)) * X ^ J.card := by
    have hind_univ : indepFinsetsIn F Finset.univ = F.indepFinsets := by
      ext J; simp [mem_indepFinsetsIn, F.mem_indepFinsets]
    rw [← hind_univ, ← hbi, sum_additive_weight_biUnion_eq F Finset.univ compSet hdisj hnoadj w]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    rw [sum_indepFinsetsIn_eq_induce, degreePolynomial_eq_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hmem : (compRoot c : V) ∈ I.map ⟨Subtype.val, Subtype.val_injective⟩ ↔
        compRoot c ∈ I := by simp
    simp only [w, Finset.card_map, Finset.sum_map, hmem, Function.Embedding.coeFn_mk]
    congr 2
    have hsum_deg : (∑ v ∈ I, (vertexDegree F v.1 : ℤ)) =
        ∑ v ∈ I, (vertexDegree (F.induce (compSet c : Set V)) v : ℤ) :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hdeg_comp c v]
    rw [← hsum_deg]
  have hcoeff : P_forest.coeff k =
      ∑ J ∈ indepFinsetsOfCard F k, ∑ c : F.ConnectedComponent, w c (J ∩ compSet c) := by
    rw [hP_eq, coeff_finset_sum, indepFinsetsOfCard_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hJ : J.card = k
    · simp [hJ]
    · simp [hJ, Ne.symm hJ]
  have hcoeff_le : (∑ J ∈ indepFinsetsOfCard F k,
        ∑ c : F.ConnectedComponent, w c (J ∩ compSet c)) ≤
      ∑ J ∈ indepFinsetsOfCard F k, (2 * (k : ℤ) - ∑ v ∈ J, (vertexDegree F v : ℤ)) := by
    refine Finset.sum_le_sum fun J hJ ↦ ?_
    have hJk : J.card = k := (mem_indepFinsetsOfCard.mp hJ).2
    have hsubJ : J ⊆ (Finset.univ : Finset F.ConnectedComponent).biUnion compSet := by
      rw [hbi]; exact Finset.subset_univ J
    obtain ⟨hcard_nat, hdeg⟩ :=
      sum_inter_biUnion_eq hdisj hsubJ (fun v ↦ (vertexDegree F v : ℤ))
    have hcard : ∑ c : F.ConnectedComponent, ((J ∩ compSet c).card : ℤ) = (k : ℤ) := by
      exact_mod_cast hcard_nat.symm.trans hJk
    have hind_nonneg : 0 ≤ ∑ c : F.ConnectedComponent,
        (if (compRoot c : V) ∈ J ∩ compSet c then (2 : ℤ) else 0) :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega
    have hexp : (∑ c : F.ConnectedComponent, w c (J ∩ compSet c)) =
        2 * (k : ℤ) - (∑ v ∈ J, (vertexDegree F v : ℤ)) -
          ∑ c : F.ConnectedComponent,
            (if (compRoot c : V) ∈ J ∩ compSet c then (2 : ℤ) else 0) := by
      dsimp [w]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard, hdeg]
    linarith
  have hsum_nonneg : 0 ≤ ∑ J ∈ indepFinsetsOfCard F k,
      (2 * (k : ℤ) - ∑ v ∈ J, (vertexDegree F v : ℤ)) := by
    linarith [hP_nonneg, hcoeff, hcoeff_le]
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_indepFinsetsOfCard,
    nsmul_eq_mul] at hsum_nonneg
  have hint : (((∑ J ∈ indepFinsetsOfCard F k, ∑ v ∈ J, vertexDegree F v : ℕ) : ℤ)) ≤
      ((2 * k * F.indepSetCount k : ℕ) : ℤ) := by
    push_cast; linarith
  exact Int.ofNat_le.mp hint

/-- For any finite forest `F` and $0 \le k \le \alpha(F)$, the average degree sum over uniformly
chosen independent sets of size `k` is at most $2k$. -/
theorem acyclic_avg_degree_indepSets_le {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) {k : ℕ} (hk : k ≤ F.indepNum) :
    (∑ J ∈ indepFinsetsOfCard F k, (∑ v ∈ J, (vertexDegree F v : ℝ))) /
      (F.indepSetCount k : ℝ) ≤ 2 * (k : ℝ) := by
  have hpos : (0 : ℝ) < (F.indepSetCount k : ℝ) :=
    Nat.cast_pos.mpr (indepSetCount_pos_of_le_indepNum F hk)
  rw [div_le_iff₀ hpos]
  exact_mod_cast acyclic_sum_vertexDegree_indepSets_le hF k

end DegreePolynomial

/-! ### 4. Monotone Initial Segment on Forests and Antitone Final Segment on Bipartite Graphs -/

section MonotoneEnds

private lemma card_le_indepExtensions_add_card_add_sum_vertexDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Finset V) :
    Fintype.card V ≤ indepExtensions G J + J.card + ∑ v ∈ J, vertexDegree G v := by
  classical
  let closedSet := setToFinset (G.setClosedNeighborSet (J : Set V))
  have hpart : indepExtensions G J + closedSet.card = Fintype.card V := by
    have hdisj : Disjoint (setToFinset ((G.setClosedNeighborSet (J : Set V))ᶜ)) closedSet :=
      Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ (mem_setToFinset.mp hv₁) (mem_setToFinset.mp hv₂)
    have hunion : setToFinset ((G.setClosedNeighborSet (J : Set V))ᶜ) ∪ closedSet =
        Finset.univ := by
      ext v
      simp only [closedSet, Finset.mem_union, mem_setToFinset, Set.mem_compl_iff, Finset.mem_univ,
        iff_true]
      exact (em _).symm
    rw [indepExtensions_def, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hclosed_sub : closedSet ⊆ J ∪ J.biUnion (fun v ↦ setToFinset (G.neighborSet v)) := by
    intro u hu
    rw [Finset.mem_union, Finset.mem_biUnion]
    exact ((G.mem_setClosedNeighborSet (J : Set V) u).mp (mem_setToFinset.mp hu)).imp id
      fun ⟨v, hvJ, hadj⟩ ↦ ⟨v, hvJ, mem_setToFinset.mpr hadj⟩
  have hclosed_le : closedSet.card ≤ J.card + ∑ v ∈ J, vertexDegree G v :=
    (Finset.card_le_card hclosed_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le J.card))
  omega

/-- Every nonempty finite forest `F` on `n` vertices has nondecreasing independence counts up to
$\lceil n / 4 \rceil$: $i_0(F) \le i_1(F) \le \dots \le i_{\lceil n / 4 \rceil}(F)$. -/
theorem acyclic_indepSetCount_mono_prefix {V : Type*} [Fintype V] [Nonempty V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ ⌈(Fintype.card V : ℝ) / 4⌉₊) :
    F.indepSetCount i ≤ F.indepSetCount j := by
  have hstep : ∀ k : ℕ, k + 1 ≤ ⌈(Fintype.card V : ℝ) / 4⌉₊ →
      F.indepSetCount k ≤ F.indepSetCount (k + 1) := by
    intro k hk
    have h4k : 4 * k + 1 ≤ Fintype.card V := by
      rcases Nat.eq_zero_or_pos k with rfl | _
      · simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := V))
      · have hlt_real : (k : ℝ) < (Fintype.card V : ℝ) / 4 := Nat.lt_ceil.mp hk
        have h4k_real : (4 * k : ℝ) < (Fintype.card V : ℝ) := by linarith
        have hlt_nat : 4 * k < Fintype.card V := by exact_mod_cast h4k_real
        omega
    have hsum_card : Fintype.card V * F.indepSetCount k ≤
        (k + 1) * F.indepSetCount (k + 1) + k * F.indepSetCount k +
          ∑ J ∈ indepFinsetsOfCard F k, ∑ v ∈ J, vertexDegree F v := by
      have hpt : ∀ J ∈ indepFinsetsOfCard F k,
          Fintype.card V ≤ indepExtensions F J + k + ∑ v ∈ J, vertexDegree F v := fun J hJ ↦ by
        simpa [(mem_indepFinsetsOfCard.mp hJ).2] using
          card_le_indepExtensions_add_card_add_sum_vertexDegree F J
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_const, card_indepFinsetsOfCard, smul_eq_mul, mul_comm,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        card_indepFinsetsOfCard, smul_eq_mul, mul_comm (F.indepSetCount k) k,
        ← mul_indepSetCount_succ_eq_sum_extensions] at hsum
      exact hsum
    have hdeg := acyclic_sum_vertexDegree_indepSets_le hF k
    have hmul_n : (4 * k + 1) * F.indepSetCount k ≤ Fintype.card V * F.indepSetCount k :=
      Nat.mul_le_mul_right _ h4k
    have h4k_expand : (4 * k + 1) * F.indepSetCount k =
        (k + 1) * F.indepSetCount k + k * F.indepSetCount k + 2 * k * F.indepSetCount k := by ring
    have hcomb : (k + 1) * F.indepSetCount k ≤ (k + 1) * F.indepSetCount (k + 1) := by omega
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.succ_pos k)
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (hstep m hj)

/-- In any finite bipartite graph `F` with independence number $\alpha = \alpha(F)$, the consecutive
independence counts satisfy $(k + 1) i_{k + 1}(F) \le 2 (\alpha - k) i_k(F)$. -/
theorem bipartite_mul_indepSetCount_succ_le {V : Type*} [Finite V] {F : SimpleGraph V}
    (hF : F.IsBipartite) (k : ℕ) :
    (k + 1) * F.indepSetCount (k + 1) ≤ 2 * (F.indepNum - k) * F.indepSetCount k := by
  classical
  cases nonempty_fintype V
  have hext_le : ∀ J ∈ indepFinsetsOfCard F k, indepExtensions F J ≤ 2 * (F.indepNum - k) := by
    intro J hJ
    obtain ⟨hJind, hJk⟩ := mem_indepFinsetsOfCard.mp hJ
    let U := setToFinset ((F.setClosedNeighborSet (J : Set V))ᶜ)
    let F' := F.induce (U : Set V)
    have hF'_bip : F'.IsBipartite :=
      let ⟨c⟩ := hF; ⟨c.comp (Embedding.induce (G := F) (U : Set V)).toHom⟩
    have hcard_eq : Fintype.card ↥(U : Set V) = indepExtensions F J :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)).trans
        (Fintype.card_coe U)
    have hcard_U : indepExtensions F J ≤ 2 * F'.indepNum :=
      hcard_eq ▸ bipartite_card_le_two_mul_indepNum hF'_bip
    obtain ⟨S, hS⟩ := F'.exists_isNIndepSet_indepNum
    let S' := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS'sub : (S' : Set V) ⊆ (F.setClosedNeighborSet (J : Set V))ᶜ := fun x hx ↦ by
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨u, _, rfl⟩
      exact mem_setToFinset.mp u.2
    have hdisj : Disjoint J S' := Finset.disjoint_left.mpr fun x hxJ hxS ↦
      hS'sub hxS ((F.mem_setClosedNeighborSet (J : Set V) x).mpr (Or.inl hxJ))
    have hunion_ind : F.IsIndepSet ((J ∪ S' : Finset V) : Set V) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxJ | hxS <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyJ | hyS
      · exact hJind hxJ hyJ hxy hadj
      · exact hS'sub hyS ((F.mem_setClosedNeighborSet (J : Set V) y).mpr (Or.inr ⟨x, hxJ, hadj⟩))
      · exact hS'sub hxS
          ((F.mem_setClosedNeighborSet (J : Set V) x).mpr (Or.inr ⟨y, hyJ, hadj.symm⟩))
      · rcases Finset.mem_map.mp hxS with ⟨u, huS, rfl⟩
        rcases Finset.mem_map.mp hyS with ⟨w, hwS, rfl⟩
        exact hS.isIndepSet huS hwS (fun h ↦ hxy (congrArg Subtype.val h)) hadj
    have halpha : k + F'.indepNum ≤ F.indepNum := by
      have hle := hunion_ind.card_le_indepNum
      rwa [Finset.card_union_of_disjoint hdisj, hJk, Finset.card_map, hS.card_eq] at hle
    omega
  rw [mul_indepSetCount_succ_eq_sum_extensions]
  calc
    ∑ J ∈ indepFinsetsOfCard F k, indepExtensions F J
      ≤ ∑ _J ∈ indepFinsetsOfCard F k, 2 * (F.indepNum - k) := Finset.sum_le_sum hext_le
    _ = 2 * (F.indepNum - k) * F.indepSetCount k := by
        rw [Finset.sum_const, card_indepFinsetsOfCard, smul_eq_mul, mul_comm]

/-- Every finite bipartite graph `F` with independence number $\alpha = \alpha(F)$ has
nonincreasing independence counts from $\lceil (2\alpha - 1) / 3 \rceil$ through $\alpha$:
$i_{\lceil (2\alpha - 1) / 3 \rceil}(F) \ge \dots \ge i_\alpha(F)$. -/
theorem bipartite_indepSetCount_anti_tail {V : Type*} [Finite V]
    {F : SimpleGraph V} (hF : F.IsBipartite) {i j : ℕ}
    (hi : ⌈(2 * (F.indepNum : ℝ) - 1) / 3⌉₊ ≤ i) (hij : i ≤ j)
    (hj : j ≤ F.indepNum) :
    F.indepSetCount j ≤ F.indepSetCount i := by
  have hstep : ∀ k : ℕ, ⌈(2 * (F.indepNum : ℝ) - 1) / 3⌉₊ ≤ k → k + 1 ≤ F.indepNum →
      F.indepSetCount (k + 1) ≤ F.indepSetCount k := by
    intro k hk₁ hk₂
    have hceil_le : (2 * (F.indepNum : ℝ) - 1) / 3 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hk₁)
    have hreal : (2 * (F.indepNum - k : ℕ) : ℝ) ≤ (k + 1 : ℕ) := by
      have hk_le : k ≤ F.indepNum := by omega
      push_cast [Nat.cast_sub hk_le]; linarith
    have hnat : 2 * (F.indepNum - k) ≤ k + 1 := by exact_mod_cast hreal
    have hmul := (bipartite_mul_indepSetCount_succ_le hF k).trans
      (Nat.mul_le_mul_right (F.indepSetCount k) hnat)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (hstep m (hi.trans hm) hj).trans (ih (Nat.le_of_succ_le hj))

end MonotoneEnds

end Papers.arxiv_2609_20961
