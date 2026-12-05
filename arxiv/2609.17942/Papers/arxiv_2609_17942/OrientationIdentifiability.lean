module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sambit Mishra, Urbashi Mitra, "On the
   Identifiability of Mixed Ordinal and Exponential Family Causal DAGs under Linear Parametric
   Models", arXiv:2609.17942 (v1), https://arxiv.org/abs/2609.17942v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17942.MultivariateIdentifiability

/-!
# Full Orientation-Space Identifiability and Isolated-Edge Non-Identifiability Converses

This module formalizes full orientation-space identifiability across all acyclic orientations
$\mathcal{O}(\mathcal{G}_u)$ of a bipartite mixed ordinal-exponential skeleton (Theorem 5 &
Appendix A.9) and the multivariate non-identifiability converses for isolated mixed edges
(Theorem 6 & Appendix A.10) from `arXiv:2609.17942v1` under standard Lean axioms:

1. **Causal minimality, disagreeing-edge lemma, and orientation-space identifiability**:
   causal minimality of every edge `exists_nodeCond_ne_of_adj`, the topological disagreeing-edge
   non-descendant lemma `exists_disagreeing_edge_nonDescendants` (Peters et al. 2014,
   Proposition 29(i) in DAG form), the set `acyclicOrientations` ($\mathcal{O}(\mathcal{G}_u)$),
   and full orientation-space identifiability `not_jointDist_eq_of_ne_orientation`,
   `not_jointDist_eq_of_mem_acyclicOrientations`, and
   `isMultivariateEdgeIdentifiable_of_ne_orientation` (plus `encard` / `ncard` variants).
2. **Multivariate non-identifiability converses for isolated mixed edges**:
   acyclicity preservation `isAcyclic_reverseArc_of_isolated`, the bivariate-to-multivariate
   lifting construction `not_isMultivariateEdgeIdentifiable_of_isolated_of_exists_coincident_bivar`,
   and the two-point support and two-category converses
   `not_isMultivariateEdgeIdentifiable_of_isolated_two_points`,
   `not_isMultivariateEdgeIdentifiable_of_isolated_support_eq_pair`,
   `not_isMultivariateEdgeIdentifiable_of_isolated_two_categories`,
   `not_isMultivariateEdgeIdentifiable_of_isolated`, and
   `not_isMultivariateEdgeIdentifiable_of_isolated_encard`.

## Main declarations

- `Papers.arxiv_2609_17942.exists_nodeCond_ne_of_adj`,
  `Papers.arxiv_2609_17942.exists_disagreeing_edge_nonDescendants`,
  `Papers.arxiv_2609_17942.acyclicOrientations`,
  `Papers.arxiv_2609_17942.not_jointDist_eq_of_ne_orientation`,
  `Papers.arxiv_2609_17942.not_jointDist_eq_of_mem_acyclicOrientations`,
  `Papers.arxiv_2609_17942.isMultivariateEdgeIdentifiable_of_ne_orientation`,
  `Papers.arxiv_2609_17942.isMultivariateEdgeIdentifiable_of_ne_orientation_encard`,
  `Papers.arxiv_2609_17942.isMultivariateEdgeIdentifiable_of_ne_orientation_ncard`
- `Papers.arxiv_2609_17942.isAcyclic_reverseArc_of_isolated`,
  `Papers.arxiv_2609_17942.not_isMultivariateEdgeIdentifiable_of_isolated_two_points`,
  `Papers.arxiv_2609_17942.not_isMultivariateEdgeIdentifiable_of_isolated_support_eq_pair`,
  `Papers.arxiv_2609_17942.not_isMultivariateEdgeIdentifiable_of_isolated_two_categories`,
  `Papers.arxiv_2609_17942.not_isMultivariateEdgeIdentifiable_of_isolated`,
  `Papers.arxiv_2609_17942.not_isMultivariateEdgeIdentifiable_of_isolated_encard`

## Source correspondence

- `bare_jrnl_0.tex` (`arXiv:2609.17942v1`):
  - Section 3.3, Theorem 5, and Appendix A.9
    (`\label{app:proof_orient_id}`, `\label{eq:p_eq_min_or}`–`\label{eq:p_eq_pair_gp_or}`):
    `exists_nodeCond_ne_of_adj`, `exists_disagreeing_edge_nonDescendants`, `acyclicOrientations`,
    `not_jointDist_eq_of_ne_orientation`, `not_jointDist_eq_of_mem_acyclicOrientations`,
    `isMultivariateEdgeIdentifiable_of_ne_orientation`.
  - Section 3.3, Theorem 6, and Appendix A.10
    (`\label{app:proof_multivariate_converse}`,
    `\label{eq:p_eq_split_mvc}`–`\label{eq:p_eq_pair_eq_mvc}`, line 1656):
    `isAcyclic_reverseArc_of_isolated`,
    `not_isMultivariateEdgeIdentifiable_of_isolated_of_exists_coincident_bivar`,
    `not_isMultivariateEdgeIdentifiable_of_isolated_two_points`,
    `not_isMultivariateEdgeIdentifiable_of_isolated_two_categories`,
    `not_isMultivariateEdgeIdentifiable_of_isolated`,
    `not_isMultivariateEdgeIdentifiable_of_isolated_encard`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Relation
open scoped BigOperators

namespace Papers.arxiv_2609_17942

/-! ### 1. Causal Minimality, Disagreeing-Edge Lemma, and Orientation Identifiability -/

section OrientationSpaceIdentifiability
variable {V : Type*}

/-- The set $\mathcal{O}(\mathcal{G}_u)$ of acyclic orientations of an undirected skeleton
`G : SimpleGraph V`. -/
def acyclicOrientations (G : SimpleGraph V) : Set (Digraph V) :=
  {D | D.IsOrientationOf G ∧ D.IsAcyclic}

/-- Definitional unfolding of `acyclicOrientations`. -/
lemma acyclicOrientations_def (G : SimpleGraph V) :
    acyclicOrientations G = {D | D.IsOrientationOf G ∧ D.IsAcyclic} := rfl

/-- Membership characterization for `acyclicOrientations`. -/
@[simp, grind =] theorem mem_acyclicOrientations_iff {G : SimpleGraph V} {D : Digraph V} :
    D ∈ acyclicOrientations G ↔ D.IsOrientationOf G ∧ D.IsAcyclic := .rfl

/-- Causal minimality of every multivariate mixed ordinal-exponential LPM
`M : MultivariateLPM F D`: for every directed edge `D.Adj l k` and any base configuration
$x \in F.\mathrm{jointSupport}$, there exist two parent values
$v_1, v_2 \in F.\mathrm{nodeSupport}\ l$ with $v_1 \ne v_2$ and an observation
$y \in F.\mathrm{nodeSupport}\ k$ at which the conditional laws of $X_k$ given its parents differ.
-/
theorem exists_nodeCond_ne_of_adj [Fintype V] [DecidableEq V] {F : MultivariateNodeFamily V}
    {D : Digraph V} (M : MultivariateLPM F D) {l k : V} (hadj : D.Adj l k) (x : V → ℝ) :
    ∃ v₁ ∈ F.nodeSupport l, ∃ v₂ ∈ F.nodeSupport l, ∃ y ∈ F.nodeSupport k,
      v₁ ≠ v₂ ∧
      M.nodeCond k (Function.update (Function.update x l v₁) k y) ≠
        M.nodeCond k (Function.update (Function.update x l v₂) k y) := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := F.two_distinct_mem_nodeSupport l
  have hpa_ne : (D.inNeighborSet k).Nonempty := ⟨l, Digraph.mem_inNeighborSet_iff.mpr hadj⟩
  have hw_ne : M.weight l k ≠ 0 := M.isWeightedAdj.ne_zero_of_adj hadj
  let z₁ : ℝ := linearPredictor D M.weight k (Function.update x l v₁)
  let z₂ : ℝ := linearPredictor D M.weight k (Function.update x l v₂)
  have hlin_y : ∀ (v y : ℝ),
      linearPredictor D M.weight k (Function.update (Function.update x l v) k y) =
        linearPredictor D M.weight k (Function.update x l v) := fun v y ↦
    linearPredictor_congr fun p hp ↦ Function.update_of_ne
      (M.isAcyclic.isLoopless.ne_of_adj (Digraph.mem_inNeighborSet_iff.mp hp)) _ _
  have hz_ne : z₁ ≠ z₂ := fun heq ↦ by
    have h1 := linearPredictor_update_update M.isAcyclic M.isWeightedAdj (a := l) (b := k) x v₁ 0
    have h2 := linearPredictor_update_update M.isAcyclic M.isWeightedAdj (a := l) (b := k) x v₂ 0
    rw [hlin_y v₁ 0] at h1; rw [hlin_y v₂ 0] at h2
    exact hv12 (mul_left_cancel₀ hw_ne (by dsimp only [z₁, z₂] at heq; linarith))
  cases hk : F.isOrdinal k
  · by_contra! hall
    have hprop : ∀ y ∈ (F.expFamily k).support,
        (F.expFamily k).condDensity z₁ y = 1 * (F.expFamily k).condDensity z₂ y := fun y hy ↦ by
      have heq := hall v₁ hv₁ v₂ hv₂ y (by rwa [F.nodeSupport_of_not_isOrdinal hk]) hv12
      rw [M.nodeCond_of_not_isOrdinal_of_inNeighborSet_nonempty hk hpa_ne,
        M.nodeCond_of_not_isOrdinal_of_inNeighborSet_nonempty hk hpa_ne,
        hlin_y v₁ y, hlin_y v₂ y, Function.update_self, Function.update_self] at heq
      simpa [z₁, z₂] using heq
    exact hz_ne ((F.expFamily k).isStrictlyMonotone_link.injective
      (expFamily_condDensity_eq_of_proportional (F.expFamily k) zero_lt_one hprop).1)
  · have hs : 2 ≤ F.numCategories k := F.two_le_numCategories k hk
    have h1_mem : (1 : ℝ) ∈ F.nodeSupport k := by
      simpa using F.natCast_mem_nodeSupport_of_isOrdinal hk (m := 1)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    refine ⟨v₁, hv₁, v₂, hv₂, 1, h1_mem, hv12, ?_⟩
    rw [M.nodeCond_of_isOrdinal_of_inNeighborSet_nonempty hk hpa_ne,
      M.nodeCond_of_isOrdinal_of_inNeighborSet_nonempty hk hpa_ne,
      hlin_y v₁ 1, hlin_y v₂ 1, Function.update_self, Function.update_self,
      natCategory_one, orderedLogitProb_one hs, orderedLogitProb_one hs]
    intro hsig; have harg := Real.sigmoid_injective hsig
    exact hz_ne (by dsimp only [z₁, z₂]; linarith)

/-- Disagreeing-edge non-descendant lemma: for any two distinct acyclic orientations `D₁` and `D₂`
of a common undirected skeleton `G : SimpleGraph V` on a finite vertex type `V`, there exist
vertices $a, b \in V$ such that $b \to a$ in $D_1$, $a \to b$ in $D_2$, and every vertex
$c \in (D_1.\mathrm{inNeighborSet}\ a \setminus \{b\}) \cup (D_2.\mathrm{inNeighborSet}\ b \setminus
\{a\})$ is both a non-descendant of $a$ in $D_1$ other than $b$ and a non-descendant of $b$ in
$D_2$ other than $a$. -/
theorem exists_disagreeing_edge_nonDescendants [Finite V] {G : SimpleGraph V}
    {D₁ D₂ : Digraph V} (hO₁ : D₁.IsOrientationOf G) (hO₂ : D₂.IsOrientationOf G)
    (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic) (hne : D₁ ≠ D₂) :
    ∃ a b : V, D₁.Adj b a ∧ D₂.Adj a b ∧
      ∀ c ∈ (D₁.inNeighborSet a \ {b}) ∪ (D₂.inNeighborSet b \ {a}),
        c ∈ D₁.nonDescendants a \ {b} ∧ c ∈ D₂.nonDescendants b \ {a} := by
  classical
  cases nonempty_fintype V
  obtain ⟨σ₁, hσ₁⟩ := hD₁.exists_isTopologicalOrdering
  obtain ⟨σ₂, hσ₂⟩ := hD₂.exists_isTopologicalOrdering
  have hlt₁ := hD₁.isTopologicalOrdering_iff_adj_imp_lt.mp hσ₁
  have hlt₂ := hD₂.isTopologicalOrdering_iff_adj_imp_lt.mp hσ₂
  have htrans₁ : ∀ ⦃u v : V⦄, TransGen D₁.Adj u v → σ₁.symm u < σ₁.symm v := by
    intro u v huv; induction huv with
    | single hadj => exact hlt₁ hadj
    | tail _ hadj ih => exact ih.trans (hlt₁ hadj)
  have htrans₂ : ∀ ⦃u v : V⦄, TransGen D₂.Adj u v → σ₂.symm u < σ₂.symm v := by
    intro u v huv; induction huv with
    | single hadj => exact hlt₂ hadj
    | tail _ hadj ih => exact ih.trans (hlt₂ hadj)
  let S : Finset (V × V) := Finset.univ.filter fun p ↦ D₁.Adj p.1 p.2 ∧ D₂.Adj p.2 p.1
  have hS_ne : S.Nonempty := by
    by_contra hS_emp; apply hne; ext u v
    by_cases huv₁ : D₁.Adj u v
    · rcases hO₂.adj_or_adj_of_adj (hO₁.adj_of_adj huv₁) with huv₂ | hvu₂
      · exact iff_of_true huv₁ huv₂
      · exact (hS_emp ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₁, hvu₂⟩⟩).elim
    · by_cases huv₂ : D₂.Adj u v
      · rcases hO₁.adj_or_adj_of_adj (hO₂.adj_of_adj huv₂) with huv₁' | hvu₁
        · exact (huv₁ huv₁').elim
        · exact (hS_emp ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu₁, huv₂⟩⟩).elim
      · exact iff_of_false huv₁ huv₂
  let Φ : V × V → ℕ := fun p ↦ (σ₁.symm p.2).val + (σ₂.symm p.1).val
  obtain ⟨⟨b, a⟩, hba_mem, hmax⟩ := S.exists_max_image Φ hS_ne
  rcases (Finset.mem_filter.mp hba_mem).2 with ⟨hba₁, hab₂⟩
  refine ⟨a, b, hba₁, hab₂, fun c hc ↦ ?_⟩
  rcases hc with ⟨hca₁, hcb⟩ | ⟨hcb₂, hca⟩
  · have hca₁_adj : D₁.Adj c a := Digraph.mem_inNeighborSet_iff.mp hca₁
    have hcb' : c ≠ b := Set.mem_singleton_iff.not.mp hcb
    have hca' : c ≠ a := hD₁.isLoopless.ne_of_adj hca₁_adj
    refine ⟨⟨hD₁.inNeighborSet_subset_nonDescendants a hca₁, hcb⟩, ⟨fun hbc_reach ↦ ?_, hca'⟩⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hbc_reach with rfl | hbc_trans
    · exact hcb' rfl
    · have hac₂ : D₂.Adj a c := (hO₂.adj_or_adj_of_adj (hO₁.adj_of_adj hca₁_adj)).resolve_left
        fun hca₂ ↦ hD₂.not_transGen_self a ((TransGen.head hab₂ hbc_trans).tail hca₂)
      have hle := hmax (c, a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca₁_adj, hac₂⟩)
      have hlt : (σ₂.symm b).val < (σ₂.symm c).val := htrans₂ hbc_trans
      dsimp only [Φ] at hle; omega
  · have hcb₂_adj : D₂.Adj c b := Digraph.mem_inNeighborSet_iff.mp hcb₂
    have hca' : c ≠ a := Set.mem_singleton_iff.not.mp hca
    have hcb' : c ≠ b := hD₂.isLoopless.ne_of_adj hcb₂_adj
    refine ⟨⟨fun hac_reach ↦ ?_, hcb'⟩, ⟨hD₂.inNeighborSet_subset_nonDescendants b hcb₂, hca⟩⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hac_reach with rfl | hac_trans
    · exact hca' rfl
    · have hbc₁ : D₁.Adj b c := (hO₁.adj_or_adj_of_adj (hO₂.adj_of_adj hcb₂_adj)).resolve_left
        fun hcb₁ ↦ hD₁.not_transGen_self b ((TransGen.head hba₁ hac_trans).tail hcb₁)
      have hle := hmax (b, c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc₁, hcb₂_adj⟩)
      have hlt : (σ₁.symm a).val < (σ₁.symm c).val := htrans₁ hac_trans
      dsimp only [Φ] at hle; omega

/-- Separable factorization of `M.nodeCond k (update (update x₀ i va) j vb)` at any node
$k \notin \{i, j\}$ that does not have both $i$ and $j$ as parents:
`M.nodeCond k (update (update x₀ i va) j vb) * M.nodeCond k x₀ =
M.nodeCond k (update x₀ i va) * M.nodeCond k (update x₀ j vb)`. -/
private lemma nodeCond_update_update_mul_base [Fintype V] [DecidableEq V]
    {F : MultivariateNodeFamily V} {D : Digraph V} (M : MultivariateLPM F D) {i j k : V}
    (hki : k ≠ i) (hkj : k ≠ j) (hno_both : i ∈ D.inNeighborSet k → j ∉ D.inNeighborSet k)
    (x₀ : V → ℝ) (va vb : ℝ) :
    M.nodeCond k (Function.update (Function.update x₀ i va) j vb) * M.nodeCond k x₀ =
      M.nodeCond k (Function.update x₀ i va) * M.nodeCond k (Function.update x₀ j vb) := by
  by_cases hik : i ∈ D.inNeighborSet k
  · have hjk : j ∉ D.inNeighborSet k := hno_both hik
    rw [M.nodeCond_congr k (Function.update_of_ne hkj _ _) fun p hp ↦
        Function.update_of_ne (by rintro rfl; exact hjk hp) _ _,
      M.nodeCond_congr k (Function.update_of_ne hkj _ _) fun p hp ↦
        Function.update_of_ne (by rintro rfl; exact hjk hp) _ _]
  · have h1 : M.nodeCond k (Function.update (Function.update x₀ i va) j vb) =
        M.nodeCond k (Function.update x₀ j vb) := by
      refine M.nodeCond_congr k ?_ fun p hp ↦ ?_
      · rw [Function.update_of_ne hkj, Function.update_of_ne hki, Function.update_of_ne hkj]
      · by_cases hpj : p = j
        · subst hpj; simp
        · rw [Function.update_of_ne hpj, Function.update_of_ne (by rintro rfl; exact hik hp),
            Function.update_of_ne hpj]
    rw [h1, M.nodeCond_congr k (Function.update_of_ne hki _ _) fun p hp ↦
      Function.update_of_ne (by rintro rfl; exact hik hp) _ _, mul_comm]

/-- On a bipartite skeleton `G` whose edges join ordinal nodes to exponential-family nodes, if
`D₁` and `D₂` are orientations of `G` with `D₁.Adj i j` and `D₂.Adj j i` where `i` is ordinal
(`3 ≤ F.numCategories i`) and `j` is exponential-family (with at least $3$ distinct support
points), no `M₁ : MultivariateLPM F D₁` and `M₂ : MultivariateLPM F D₂` can induce identical joint
distributions on `F.jointSupport`. -/
private lemma not_jointDist_eq_of_bipartite_disagreeing_arc [Fintype V] {G : SimpleGraph V}
    {F : MultivariateNodeFamily V} {D₁ D₂ : Digraph V} {i j : V}
    (hBip : ∀ ⦃u v : V⦄, G.Adj u v → F.isOrdinal u ≠ F.isOrdinal v)
    (hO₁ : D₁.IsOrientationOf G) (hO₂ : D₂.IsOrientationOf G)
    (hadj₁ : D₁.Adj i j) (hadj₂ : D₂.Adj j i)
    (hi : F.isOrdinal i = true) (hj : F.isOrdinal j = false)
    (hs : 3 ≤ F.numCategories i)
    (hY : ∃ y₁ ∈ (F.expFamily j).support, ∃ y₂ ∈ (F.expFamily j).support,
      ∃ y₃ ∈ (F.expFamily j).support, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃)
    (M₁ : MultivariateLPM F D₁) (M₂ : MultivariateLPM F D₂) :
    ¬ (∀ x ∈ F.jointSupport, M₁.jointDist x = M₂.jointDist x) := by
  classical
  intro hJ
  have hij : i ≠ j := M₁.isAcyclic.isLoopless.ne_of_adj hadj₁
  obtain ⟨x₀, hx₀⟩ := F.nonempty_jointSupport
  let xPair : ℕ → ℝ → V → ℝ := fun u y ↦ Function.update (Function.update x₀ i (u : ℝ)) j y
  have hxPair_mem : ∀ {u : ℕ}, u ∈ Finset.Icc 1 (F.numCategories i) →
      ∀ {y : ℝ}, y ∈ (F.expFamily j).support → xPair u y ∈ F.jointSupport :=
    fun {_} hu {_} hy ↦
      F.update_mem_jointSupport
        (F.update_mem_jointSupport hx₀ i (F.natCast_mem_nodeSupport_of_isOrdinal hi hu)) j
        (by rwa [F.nodeSupport_of_not_isOrdinal hj])
  have hno_both : ∀ {D : Digraph V}, D.IsOrientationOf G →
      ∀ k : V, i ∈ D.inNeighborSet k → j ∉ D.inNeighborSet k := by
    intro D hO k hik hjk
    have hne_ord := hBip (hO.adj_of_adj (Digraph.mem_inNeighborSet_iff.mp hik))
    have hk_ord : F.isOrdinal k = false := by
      rw [hi] at hne_ord; cases h : F.isOrdinal k <;> [rfl; exact (hne_ord (by simp [h])).elim]
    exact hBip (hO.adj_of_adj (Digraph.mem_inNeighborSet_iff.mp hjk)) (by rw [hj, hk_ord])
  let Rest : Finset V := (Finset.univ.erase i).erase j
  have hi_univ : i ∈ (Finset.univ : Finset V) := Finset.mem_univ i
  have hj_erase : j ∈ (Finset.univ : Finset V).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  let R₁ : ℝ := ∏ k ∈ Rest, M₁.nodeCond k x₀
  let R₂ : ℝ := ∏ k ∈ Rest, M₂.nodeCond k x₀
  have hR₁_pos : 0 < R₁ := Finset.prod_pos fun k _ ↦ M₁.nodeCond_pos k (hx₀ k)
  have hR₂_pos : 0 < R₂ := Finset.prod_pos fun k _ ↦ M₂.nodeCond_pos k (hx₀ k)
  let A₁ : ℕ → ℝ := fun u ↦ ∏ k ∈ Rest, M₁.nodeCond k (Function.update x₀ i (u : ℝ))
  let A₂ : ℕ → ℝ := fun u ↦ ∏ k ∈ Rest, M₂.nodeCond k (Function.update x₀ i (u : ℝ))
  let B₁ : ℝ → ℝ := fun y ↦ ∏ k ∈ Rest, M₁.nodeCond k (Function.update x₀ j y)
  let B₂ : ℝ → ℝ := fun y ↦ ∏ k ∈ Rest, M₂.nodeCond k (Function.update x₀ j y)
  have hA₁_pos : ∀ {u : ℕ}, u ∈ Finset.Icc 1 (F.numCategories i) → 0 < A₁ u := fun {u} hu ↦
    Finset.prod_pos fun k _ ↦ M₁.nodeCond_pos k
      ((F.update_mem_jointSupport hx₀ i (F.natCast_mem_nodeSupport_of_isOrdinal hi hu)) k)
  have hA₂_pos : ∀ {u : ℕ}, u ∈ Finset.Icc 1 (F.numCategories i) → 0 < A₂ u := fun {u} hu ↦
    Finset.prod_pos fun k _ ↦ M₂.nodeCond_pos k
      ((F.update_mem_jointSupport hx₀ i (F.natCast_mem_nodeSupport_of_isOrdinal hi hu)) k)
  have hB₁_pos : ∀ {y : ℝ}, y ∈ (F.expFamily j).support → 0 < B₁ y := fun {y} hy ↦
    Finset.prod_pos fun k _ ↦ M₁.nodeCond_pos k
      ((F.update_mem_jointSupport hx₀ j (by rwa [F.nodeSupport_of_not_isOrdinal hj])) k)
  have hRest_prod₁ : ∀ (u : ℕ) (y : ℝ),
      (∏ k ∈ Rest, M₁.nodeCond k (xPair u y)) * R₁ = A₁ u * B₁ y := fun u y ↦ by
    dsimp only [R₁, A₁, B₁, xPair]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_erase.mp hk with ⟨hkj, hk'⟩
    exact nodeCond_update_update_mul_base M₁ (Finset.mem_erase.mp hk').1 hkj (hno_both hO₁ k) x₀ _ _
  have hRest_prod₂ : ∀ (u : ℕ) (y : ℝ),
      (∏ k ∈ Rest, M₂.nodeCond k (xPair u y)) * R₂ = A₂ u * B₂ y := fun u y ↦ by
    dsimp only [R₂, A₂, B₂, xPair]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_erase.mp hk with ⟨hkj, hk'⟩
    exact nodeCond_update_update_mul_base M₂ (Finset.mem_erase.mp hk').1 hkj (hno_both hO₂ k) x₀ _ _
  let gB : ℝ := linearPredictor D₁ M₁.weight j (Function.update x₀ i 0)
  let E_tilde : OneParamExpFamily := shiftedExpFamily (F.expFamily j) gB
  let hA : ℝ := linearPredictor D₂ M₂.weight i (Function.update x₀ j 0)
  let γ_tilde : ℕ → ℝ := shiftedCutpoints (M₂.ordCutpoints i) hA
  have hpa_i₂ : (D₂.inNeighborSet i).Nonempty := ⟨j, Digraph.mem_inNeighborSet_iff.mpr hadj₂⟩
  have hY_tilde : ∃ y₁ ∈ E_tilde.support, ∃ y₂ ∈ E_tilde.support,
      ∃ y₃ ∈ E_tilde.support, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ := by
    dsimp only [E_tilde]; rwa [shiftedExpFamily_support]
  refine not_bivar_proportional_of_three_le (E := E_tilde) hs
    ((M₂.isOrdered_ordCutpoints i hi hpa_i₂).shiftedCutpoints hA)
    (M₁.isWeightedAdj.ne_zero_of_adj hadj₁) (M₂.isWeightedAdj.ne_zero_of_adj hadj₂) hY_tilde
    (d := fun u ↦ M₁.nodeCond i (Function.update x₀ i (u : ℝ)) * A₁ u * R₂ / A₂ u)
    (fun u hu ↦ div_pos
      (mul_pos (mul_pos ((M₁.isCategoricalDist_nodeCond_update hi x₀).pos hu) (hA₁_pos hu))
        hR₂_pos) (hA₂_pos hu))
    (c := fun y ↦ M₂.nodeCond j (Function.update x₀ j y) * B₂ y * R₁ / B₁ y)
    (fun u hu y hy ↦ ?_)
  have hy_orig : y ∈ (F.expFamily j).support := by
    dsimp only [E_tilde] at hy; rwa [shiftedExpFamily_support] at hy
  have hJ_eq := hJ (xPair u y) (hxPair_mem hu hy_orig)
  rw [M₁.jointDist_def, M₂.jointDist_def,
    ← Finset.mul_prod_erase Finset.univ _ hi_univ,
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_erase,
    ← Finset.mul_prod_erase Finset.univ _ hi_univ,
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_erase] at hJ_eq
  change M₁.nodeCond i (xPair u y) *
        (M₁.nodeCond j (xPair u y) * ∏ k ∈ Rest, M₁.nodeCond k (xPair u y)) =
      M₂.nodeCond i (xPair u y) *
        (M₂.nodeCond j (xPair u y) * ∏ k ∈ Rest, M₂.nodeCond k (xPair u y)) at hJ_eq
  obtain ⟨hcond_i₁, hcond_j₁, hcond_j₂, hcond_i₂⟩ :=
    endpoint_nodeCond_eq M₁ M₂ hadj₁ hadj₂ hi hj x₀ u y
  rw [hcond_i₁, hcond_j₁, hcond_j₂, hcond_i₂] at hJ_eq
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff (hA₂_pos hu).ne' (hB₁_pos hy_orig).ne']
  have hmul :
      M₁.nodeCond i (Function.update x₀ i (u : ℝ)) *
        E_tilde.condDensity (M₁.weight i j * (u : ℝ)) y *
        ((∏ k ∈ Rest, M₁.nodeCond k (xPair u y)) * R₁) * R₂ =
      orderedLogitCondProb (F.numCategories i) γ_tilde (M₂.weight j i) y u *
        M₂.nodeCond j (Function.update x₀ j y) *
        ((∏ k ∈ Rest, M₂.nodeCond k (xPair u y)) * R₂) * R₁ := by
    dsimp only [E_tilde, gB, γ_tilde, hA]; linear_combination R₁ * R₂ * hJ_eq
  rw [hRest_prod₁ u y, hRest_prod₂ u y] at hmul; linarith

/-- Full orientation-space identifiability on a bipartite mixed ordinal-exponential skeleton: if
every edge of `G : SimpleGraph V` joins an ordinal node to an exponential-family node, every
ordinal node has at least three categories (`3 ≤ F.numCategories k`), and every exponential-family
node has at least three distinct points in `(F.expFamily k).support`, then for any two distinct
orientations `D₁ ≠ D₂` of `G`, no `M₁ : MultivariateLPM F D₁` and `M₂ : MultivariateLPM F D₂`
induce the same joint distribution on `F.jointSupport`. -/
theorem not_jointDist_eq_of_ne_orientation [Fintype V] {G : SimpleGraph V}
    {F : MultivariateNodeFamily V} {D₁ D₂ : Digraph V}
    (hBip : ∀ ⦃u v : V⦄, G.Adj u v → F.isOrdinal u ≠ F.isOrdinal v)
    (hO₁ : D₁.IsOrientationOf G) (hO₂ : D₂.IsOrientationOf G) (hne : D₁ ≠ D₂)
    (hs : ∀ k : V, F.isOrdinal k = true → 3 ≤ F.numCategories k)
    (hY : ∀ k : V, F.isOrdinal k = false →
      ∃ y₁ ∈ (F.expFamily k).support, ∃ y₂ ∈ (F.expFamily k).support,
        ∃ y₃ ∈ (F.expFamily k).support, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃)
    (M₁ : MultivariateLPM F D₁) (M₂ : MultivariateLPM F D₂) :
    ¬ (∀ x ∈ F.jointSupport, M₁.jointDist x = M₂.jointDist x) := by
  obtain ⟨a, b, hba₁, hab₂, -⟩ :=
    exists_disagreeing_edge_nonDescendants hO₁ hO₂ M₁.isAcyclic M₂.isAcyclic hne
  have hne_ord : F.isOrdinal b ≠ F.isOrdinal a := hBip (hO₁.adj_of_adj hba₁)
  cases hb : F.isOrdinal b
  · have ha : F.isOrdinal a = true := by
      cases h : F.isOrdinal a <;> [exact (hne_ord (by rw [hb, h])).elim; rfl]
    exact fun hJ ↦ not_jointDist_eq_of_bipartite_disagreeing_arc hBip hO₂ hO₁ hab₂ hba₁ ha hb
      (hs a ha) (hY b hb) M₂ M₁ fun x hx ↦ (hJ x hx).symm
  · have ha : F.isOrdinal a = false := by
      cases h : F.isOrdinal a <;> [rfl; exact (hne_ord (by rw [hb, h])).elim]
    exact not_jointDist_eq_of_bipartite_disagreeing_arc hBip hO₁ hO₂ hba₁ hab₂ hb ha
      (hs b hb) (hY a ha) M₁ M₂

/-- Full orientation-space identifiability phrased directly over the acyclic orientation space
`acyclicOrientations G` ($\mathcal{O}(\mathcal{G}_u)$). -/
theorem not_jointDist_eq_of_mem_acyclicOrientations [Fintype V] {G : SimpleGraph V}
    {F : MultivariateNodeFamily V} {D₁ D₂ : Digraph V}
    (hBip : ∀ ⦃u v : V⦄, G.Adj u v → F.isOrdinal u ≠ F.isOrdinal v)
    (hD₁ : D₁ ∈ acyclicOrientations G) (hD₂ : D₂ ∈ acyclicOrientations G) (hne : D₁ ≠ D₂)
    (hs : ∀ k : V, F.isOrdinal k = true → 3 ≤ F.numCategories k)
    (hY : ∀ k : V, F.isOrdinal k = false →
      ∃ y₁ ∈ (F.expFamily k).support, ∃ y₂ ∈ (F.expFamily k).support,
        ∃ y₃ ∈ (F.expFamily k).support, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃)
    (M₁ : MultivariateLPM F D₁) (M₂ : MultivariateLPM F D₂) :
    ¬ (∀ x ∈ F.jointSupport, M₁.jointDist x = M₂.jointDist x) :=
  not_jointDist_eq_of_ne_orientation hBip hD₁.1 hD₂.1 hne hs hY M₁ M₂

/-- Model-set formulation of full orientation-space identifiability on a bipartite mixed
ordinal-exponential skeleton `G`: any two distinct orientations `D₁ ≠ D₂` of `G` satisfy
`IsMultivariateEdgeIdentifiable F D₁ D₂`. -/
theorem isMultivariateEdgeIdentifiable_of_ne_orientation [Fintype V] {G : SimpleGraph V}
    {F : MultivariateNodeFamily V} {D₁ D₂ : Digraph V}
    (hBip : ∀ ⦃u v : V⦄, G.Adj u v → F.isOrdinal u ≠ F.isOrdinal v)
    (hO₁ : D₁.IsOrientationOf G) (hO₂ : D₂.IsOrientationOf G) (hne : D₁ ≠ D₂)
    (hs : ∀ k : V, F.isOrdinal k = true → 3 ≤ F.numCategories k)
    (hY : ∀ k : V, F.isOrdinal k = false →
      ∃ y₁ ∈ (F.expFamily k).support, ∃ y₂ ∈ (F.expFamily k).support,
        ∃ y₃ ∈ (F.expFamily k).support, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃) :
    IsMultivariateEdgeIdentifiable F D₁ D₂ :=
  isMultivariateEdgeIdentifiable_iff_forall_lpm.mpr
    (not_jointDist_eq_of_ne_orientation hBip hO₁ hO₂ hne hs hY)

/-- Variant of `isMultivariateEdgeIdentifiable_of_ne_orientation` assuming
`3 ≤ (F.expFamily k).support.encard` for every exponential-family node `k`. -/
theorem isMultivariateEdgeIdentifiable_of_ne_orientation_encard [Fintype V] {G : SimpleGraph V}
    {F : MultivariateNodeFamily V} {D₁ D₂ : Digraph V}
    (hBip : ∀ ⦃u v : V⦄, G.Adj u v → F.isOrdinal u ≠ F.isOrdinal v)
    (hO₁ : D₁.IsOrientationOf G) (hO₂ : D₂.IsOrientationOf G) (hne : D₁ ≠ D₂)
    (hs : ∀ k : V, F.isOrdinal k = true → 3 ≤ F.numCategories k)
    (hY : ∀ k : V, F.isOrdinal k = false → 3 ≤ (F.expFamily k).support.encard) :
    IsMultivariateEdgeIdentifiable F D₁ D₂ := by
  refine isMultivariateEdgeIdentifiable_of_ne_orientation hBip hO₁ hO₂ hne hs fun k hk ↦ ?_
  obtain ⟨t, htY, ht3⟩ := Set.exists_subset_encard_eq (hY k hk)
  obtain ⟨y₁, y₂, y₃, h12, h13, h23, rfl⟩ := Set.encard_eq_three.mp ht3
  exact ⟨y₁, htY (by simp), y₂, htY (by simp), y₃, htY (by simp), h12, h13, h23⟩

/-- Variant of `isMultivariateEdgeIdentifiable_of_ne_orientation` assuming
`3 ≤ (F.expFamily k).support.ncard` for every exponential-family node `k`. -/
theorem isMultivariateEdgeIdentifiable_of_ne_orientation_ncard [Fintype V] {G : SimpleGraph V}
    {F : MultivariateNodeFamily V} {D₁ D₂ : Digraph V}
    (hBip : ∀ ⦃u v : V⦄, G.Adj u v → F.isOrdinal u ≠ F.isOrdinal v)
    (hO₁ : D₁.IsOrientationOf G) (hO₂ : D₂.IsOrientationOf G) (hne : D₁ ≠ D₂)
    (hs : ∀ k : V, F.isOrdinal k = true → 3 ≤ F.numCategories k)
    (hY : ∀ k : V, F.isOrdinal k = false → 3 ≤ (F.expFamily k).support.ncard) :
    IsMultivariateEdgeIdentifiable F D₁ D₂ := by
  refine isMultivariateEdgeIdentifiable_of_ne_orientation_encard hBip hO₁ hO₂ hne hs fun k hk ↦ ?_
  have hcard := hY k hk
  have hfin : (F.expFamily k).support.Finite := Set.finite_of_ncard_pos (by omega)
  rw [← hfin.cast_ncard_eq]; exact Nat.cast_le.mpr hcard

end OrientationSpaceIdentifiability

/-! ### 2. Multivariate Non-Identifiability Converses for Isolated Mixed Edges -/

section MultivariateNonIdentifiabilityConverses
variable {V : Type*}

/-- If `D₁` is an acyclic digraph with arc `D₁.Adj i j` and `i` has no neighbors in
`D₁.toSimpleGraphInclusive` other than `j`, then reversing `(i, j)` preserves acyclicity:
`(D₁.reverseArc i j).IsAcyclic`. -/
theorem isAcyclic_reverseArc_of_isolated {D₁ : Digraph V} {i j : V}
    (hD₁ : D₁.IsAcyclic) (hadj : D₁.Adj i j)
    (hiso_i : ∀ k : V, k ≠ j → ¬ D₁.toSimpleGraphInclusive.Adj i k) :
    (D₁.reverseArc i j).IsAcyclic := by
  have hij : i ≠ j := hD₁.isLoopless.ne_of_adj hadj
  have hno_out_i : ∀ k : V, ¬ (D₁.reverseArc i j).Adj i k := by
    intro k; rw [Digraph.reverseArc_adj]
    rintro (⟨⟨_, rfl⟩ | ⟨rfl, _⟩, hki⟩ | ⟨hnot, hik⟩)
    · exact hD₁.isOriented.not_adj_symm hadj hki
    · exact hij rfl
    · exact hiso_i k (fun h ↦ hnot (.inl ⟨rfl, h⟩)) ⟨hD₁.isLoopless.ne_of_adj hik, .inl hik⟩
  have hlift : ∀ {u v : V},
      TransGen (D₁.reverseArc i j).Adj u v → u ≠ i → v ≠ i → TransGen D₁.Adj u v := by
    intro u v huv; induction huv with
    | @single b hab =>
      intro hui hbi; rw [Digraph.reverseArc_adj] at hab
      rcases hab with ⟨⟨rfl, _⟩ | ⟨_, rfl⟩, _⟩ | ⟨_, hab₁⟩
      exacts [(hui rfl).elim, (hbi rfl).elim, .single hab₁]
    | @tail b c _ hbc ih =>
      intro hui hci
      have hbi : b ≠ i := fun h ↦ hno_out_i c (h ▸ hbc)
      have hbc₁ : D₁.Adj b c := by
        rw [Digraph.reverseArc_adj] at hbc
        rcases hbc with ⟨⟨rfl, _⟩ | ⟨_, rfl⟩, _⟩ | ⟨_, hbc₁⟩
        exacts [(hbi rfl).elim, (hci rfl).elim, hbc₁]
      exact (ih hui hbi).tail hbc₁
  intro v hvv
  have hvi : v ≠ i := by
    rintro rfl; obtain ⟨w, hiw, -⟩ := TransGen.head'_iff.mp hvv; exact hno_out_i w hiw
  exact hD₁.not_transGen_self v (hlift hvv hvi hvi)

/-- Canonical strictly ordered cutpoint sequence $\gamma_m = m$ satisfying
`IsOrderedCutpoints s (fun m : ℕ ↦ (m : ℝ))` for every $s \ge 2$. -/
private lemma isOrderedCutpoints_natCast {s : ℕ} (hs : 2 ≤ s) :
    IsOrderedCutpoints s (fun m : ℕ ↦ (m : ℝ)) :=
  ⟨hs, fun _ _ _ _ hab ↦ Nat.cast_lt.mpr hab⟩

/-- Canonical uniform categorical distribution $\pi_x = 1 / s$ satisfying
`IsCategoricalDist s (fun _ ↦ 1 / (s : ℝ))` for every $s \ge 2$. -/
private lemma isCategoricalDist_const_inv {s : ℕ} (hs : 2 ≤ s) :
    IsCategoricalDist s (fun _ ↦ 1 / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  refine ⟨hs, fun _ _ ↦ div_pos zero_lt_one hs_pos, ?_⟩
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one_div_cancel hs_pos.ne']

/-- Isolated-edge bivariate-to-multivariate lifting lemma: if `D₁` is an acyclic causal DAG with
directed edge `D₁.Adj i j` joining an ordinal node `i` to an exponential-family node `j`, neither
`i` nor `j` is adjacent in `D₁.toSimpleGraphInclusive` to any vertex other than the other endpoint,
and there exist a forward bivariate model `Mfwd` and a reverse bivariate model `Mrev` inducing
identical joint distributions on $\{1, \dots, s_i\} \times \mathcal{X}_j$, then
`¬ IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j)`. -/
theorem not_isMultivariateEdgeIdentifiable_of_isolated_of_exists_coincident_bivar [Fintype V]
    (F : MultivariateNodeFamily V) (D₁ : Digraph V) {i j : V}
    (hD₁ : D₁.IsAcyclic) (hadj : D₁.Adj i j)
    (hi : F.isOrdinal i = true) (hj : F.isOrdinal j = false)
    (hiso_i : ∀ k : V, k ≠ j → ¬ D₁.toSimpleGraphInclusive.Adj i k)
    (hiso_j : ∀ k : V, k ≠ i → ¬ D₁.toSimpleGraphInclusive.Adj j k)
    (Mfwd : ForwardBivarModel (F.numCategories i) (F.expFamily j))
    (Mrev : ReverseBivarModel (F.numCategories i) (F.expFamily j).support
      (F.expFamily j).domMeasure)
    (hcoin : ∀ u ∈ Finset.Icc 1 (F.numCategories i), ∀ y ∈ (F.expFamily j).support,
      Mfwd.jointDist u y = Mrev.jointDist u y) :
    ¬ IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j) := by
  classical
  have hij : i ≠ j := hD₁.isLoopless.ne_of_adj hadj
  have hD₂ : (D₁.reverseArc i j).IsAcyclic := isAcyclic_reverseArc_of_isolated hD₁ hadj hiso_i
  have hadj₂ : (D₁.reverseArc i j).Adj j i := (D₁.reverseArc_adj_right_left i j).mpr hadj
  have hno_adj_i : ∀ k : V, k ≠ j → ¬ D₁.Adj i k ∧ ¬ D₁.Adj k i := fun k hkj ↦
    ⟨fun hik ↦ hiso_i k hkj ⟨hD₁.isLoopless.ne_of_adj hik, .inl hik⟩,
      fun hki ↦ hiso_i k hkj ⟨(hD₁.isLoopless.ne_of_adj hki).symm, .inr hki⟩⟩
  have hno_adj_j : ∀ k : V, k ≠ i → ¬ D₁.Adj j k ∧ ¬ D₁.Adj k j := fun k hki ↦
    ⟨fun hjk ↦ hiso_j k hki ⟨hD₁.isLoopless.ne_of_adj hjk, .inl hjk⟩,
      fun hkj ↦ hiso_j k hki ⟨(hD₁.isLoopless.ne_of_adj hkj).symm, .inr hkj⟩⟩
  have hpa_i₁ : D₁.inNeighborSet i = ∅ := by
    ext k; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
    by_cases hkj : k = j
    · subst hkj; exact hD₁.isOriented.not_adj_symm hadj
    · exact (hno_adj_i k hkj).2
  have hpa_j₁ : D₁.inNeighborSet j = {i} := by
    ext k; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hkj ↦ by_contra fun hki ↦ (hno_adj_j k hki).2 hkj, fun h ↦ h ▸ hadj⟩
  have hpa_j₂ : (D₁.reverseArc i j).inNeighborSet j = ∅ := by
    ext k; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
    rw [Digraph.reverseArc_adj]; rintro (⟨⟨rfl, _⟩ | ⟨_, rfl⟩, hjk⟩ | ⟨hnot, hkj⟩)
    · exact hD₁.isOriented.not_adj_symm hadj hjk
    · exact hij rfl
    · exact (hno_adj_j k (fun h ↦ hnot (.inl ⟨h, rfl⟩))).2 hkj
  have hpa_i₂ : (D₁.reverseArc i j).inNeighborSet i = {j} := by
    ext k; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hki ↦ by_contra fun hkj ↦ ?_, fun h ↦ h ▸ hadj₂⟩
    rw [Digraph.reverseArc_adj] at hki
    rcases hki with ⟨⟨rfl, rfl⟩ | ⟨rfl, _⟩, _⟩ | ⟨_, hki₁⟩
    exacts [hij rfl, hkj rfl, (hno_adj_i k hkj).2 hki₁]
  let W₁ : V → V → ℝ := fun u v ↦
    if u = i ∧ v = j then Mfwd.weight else if D₁.Adj u v then 1 else 0
  have hW₁ : IsWeightedAdjMatrix D₁ W₁ := fun u v ↦ by
    dsimp only [W₁]; split_ifs with huv_ij huv
    · rcases huv_ij with ⟨rfl, rfl⟩; exact ⟨fun h ↦ (h hadj).elim, fun _ ↦ Mfwd.weight_ne_zero⟩
    · exact ⟨fun h ↦ (h huv).elim, fun _ ↦ one_ne_zero⟩
    · exact ⟨fun _ ↦ rfl, fun h ↦ (huv h).elim⟩
  let W₂ : V → V → ℝ := fun u v ↦
    if u = j ∧ v = i then Mrev.weight else if (D₁.reverseArc i j).Adj u v then 1 else 0
  have hW₂ : IsWeightedAdjMatrix (D₁.reverseArc i j) W₂ := fun u v ↦ by
    dsimp only [W₂]; split_ifs with huv_ji huv
    · rcases huv_ji with ⟨rfl, rfl⟩; exact ⟨fun h ↦ (h hadj₂).elim, fun _ ↦ Mrev.weight_ne_zero⟩
    · exact ⟨fun h ↦ (h huv).elim, fun _ ↦ one_ne_zero⟩
    · exact ⟨fun _ ↦ rfl, fun h ↦ (huv h).elim⟩
  let ordRoot : V → ℕ → ℝ := fun k ↦
    if k = i then Mfwd.marginalX else fun _ ↦ 1 / (F.numCategories k : ℝ)
  have hcat_root : ∀ k : V, F.isOrdinal k = true →
      IsCategoricalDist (F.numCategories k) (ordRoot k) := fun k hk ↦ by
    dsimp only [ordRoot]; split_ifs with hki
    · subst hki; exact Mfwd.isCategorical_marginalX
    · exact isCategoricalDist_const_inv (F.two_le_numCategories k hk)
  let ordCut : V → ℕ → ℝ := fun k ↦ if k = i then Mrev.cutpoints else fun m ↦ (m : ℝ)
  have hord_cut : ∀ k : V, F.isOrdinal k = true →
      IsOrderedCutpoints (F.numCategories k) (ordCut k) := fun k hk ↦ by
    dsimp only [ordCut]; split_ifs with hki
    · subst hki; exact Mrev.isOrdered_cutpoints
    · exact isOrderedCutpoints_natCast (F.two_le_numCategories k hk)
  let expRoot : V → ℝ → ℝ := fun k ↦
    if k = j then Mrev.marginalY else (F.expFamily k).condDensity 0
  have hexp_root : ∀ k : V,
      IsProbDensityOn (F.expFamily k).support (F.expFamily k).domMeasure (expRoot k) :=
    fun k ↦ by
      dsimp only [expRoot]; split_ifs with hkj
      · subst hkj; exact Mrev.isProbDensity_marginalY
      · exact (F.expFamily k).isProbDensityOn_condDensity 0
  let M₁ : MultivariateLPM F D₁ :=
    ⟨hD₁, W₁, hW₁, ordRoot, fun k hk _ ↦ hcat_root k hk, ordCut, fun k hk _ ↦ hord_cut k hk,
      expRoot, fun k _ _ ↦ hexp_root k⟩
  let M₂ : MultivariateLPM F (D₁.reverseArc i j) :=
    ⟨hD₂, W₂, hW₂, ordRoot, fun k hk _ ↦ hcat_root k hk, ordCut, fun k hk _ ↦ hord_cut k hk,
      expRoot, fun k _ _ ↦ hexp_root k⟩
  rw [isMultivariateEdgeIdentifiable_iff_forall_lpm]; push Not
  refine ⟨M₁, M₂, fun x hx ↦ ?_⟩
  let Rest : Finset V := (Finset.univ.erase i).erase j
  have hi_univ : i ∈ (Finset.univ : Finset V) := Finset.mem_univ i
  have hj_erase : j ∈ (Finset.univ : Finset V).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [M₁.jointDist_def, M₂.jointDist_def,
    ← Finset.mul_prod_erase Finset.univ _ hi_univ,
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_erase,
    ← Finset.mul_prod_erase Finset.univ _ hi_univ,
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_erase,
    ← mul_assoc, ← mul_assoc]
  congr 1
  · obtain ⟨hu_mem, hu_cast⟩ := F.natCategory_mem_Icc_of_mem_nodeSupport hi (hx i)
    have hy_mem : x j ∈ (F.expFamily j).support := by
      have hxj := hx j; rwa [F.nodeSupport_of_not_isOrdinal hj] at hxj
    have hM₁_i : M₁.nodeCond i x = Mfwd.marginalX (natCategory (x i)) := by
      rw [M₁.nodeCond_of_isOrdinal_of_inNeighborSet_eq_empty hi hpa_i₁]
      dsimp only [M₁, ordRoot]; rw [ite_eq_left rfl]
    have hM₁_j : M₁.nodeCond j x = Mfwd.condY (natCategory (x i)) (x j) := by
      rw [M₁.nodeCond_of_not_isOrdinal_of_inNeighborSet_nonempty hj (by rw [hpa_j₁]; simp),
        linearPredictor_eq_single_of_inNeighborSet_eq_singleton W₁ hpa_j₁ x, Mfwd.condY_def]
      dsimp only [W₁]; rw [ite_eq_left ⟨rfl, rfl⟩, ← hu_cast, natCategory_natCast]
    have hM₂_i : M₂.nodeCond i x = Mrev.condX (natCategory (x i)) (x j) := by
      rw [M₂.nodeCond_of_isOrdinal_of_inNeighborSet_nonempty hi (by rw [hpa_i₂]; simp),
        linearPredictor_eq_single_of_inNeighborSet_eq_singleton W₂ hpa_i₂ x,
        Mrev.condX_def, orderedLogitCondProb_def]
      dsimp only [M₂, W₂, ordCut]; rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩]
    have hM₂_j : M₂.nodeCond j x = Mrev.marginalY (x j) := by
      rw [M₂.nodeCond_of_not_isOrdinal_of_inNeighborSet_eq_empty hj hpa_j₂]
      dsimp only [M₂, expRoot]; rw [ite_eq_left rfl]
    rw [hM₁_i, hM₁_j, hM₂_i, hM₂_j, ← Mfwd.jointDist_def, mul_comm (Mrev.condX _ _),
      ← Mrev.jointDist_def]
    exact hcoin (natCategory (x i)) hu_mem (x j) hy_mem
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_erase.mp hk with ⟨hkj, hk'⟩
    have hki : k ≠ i := (Finset.mem_erase.mp hk').1
    have hpa_k : (D₁.reverseArc i j).inNeighborSet k = D₁.inNeighborSet k :=
      inNeighborSet_reverseArc_of_ne hki hkj
    have hlin_k : linearPredictor (D₁.reverseArc i j) W₂ k x = linearPredictor D₁ W₁ k x := by
      rw [linearPredictor_def, linearPredictor_def, hpa_k]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs with hp
      · have hp_adj₁ : D₁.Adj p k := Digraph.mem_inNeighborSet_iff.mp hp
        have hp_adj₂ : (D₁.reverseArc i j).Adj p k := by
          rw [← Digraph.mem_inNeighborSet_iff, hpa_k]; exact hp
        have hnot_ji : ¬ (p = j ∧ k = i) := fun h ↦ hki h.2
        have hnot_ij : ¬ (p = i ∧ k = j) := fun h ↦ hkj h.2
        dsimp only [W₁, W₂]; split_ifs; rfl
      · rfl
    rw [M₁.nodeCond_def, M₂.nodeCond_def]
    dsimp only [M₁, M₂]
    rw [hpa_k, hlin_k]

/-- Multivariate two-point support non-identifiability converse for an isolated mixed edge:
if `D₁` is an acyclic causal DAG with isolated edge `D₁.Adj i j` joining an ordinal node `i` with
`3 ≤ F.numCategories i` to an exponential-family node `j` with two-point support
`(F.expFamily j).support = {y₁, y₂}` ($y_1 < y_2$), affine sufficient statistic
`IsAffineOn (F.expFamily j).support (F.expFamily j).suffStat`, and canonical link
`(F.expFamily j).link = id`, then `¬ IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j)`. -/
theorem not_isMultivariateEdgeIdentifiable_of_isolated_two_points [Fintype V]
    (F : MultivariateNodeFamily V) (D₁ : Digraph V) {i j : V} {y₁ y₂ : ℝ}
    (hD₁ : D₁.IsAcyclic) (hadj : D₁.Adj i j)
    (hi : F.isOrdinal i = true) (hj : F.isOrdinal j = false)
    (hiso_i : ∀ k : V, k ≠ j → ¬ D₁.toSimpleGraphInclusive.Adj i k)
    (hiso_j : ∀ k : V, k ≠ i → ¬ D₁.toSimpleGraphInclusive.Adj j k)
    (hs : 3 ≤ F.numCategories i) (hsupp : (F.expFamily j).support = {y₁, y₂}) (hy : y₁ < y₂)
    (haff : IsAffineOn (F.expFamily j).support (F.expFamily j).suffStat)
    (hlink : (F.expFamily j).link = id) :
    ¬ IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j) := by
  rcases haff with ⟨c₁, c₀, hc₁, hT⟩
  obtain ⟨a, b, hab, Mfwd, Mrev, _, hcoin⟩ :=
    exists_continuum_coincident_models_of_two_point_support hs hsupp hy hc₁ hT hlink 1 one_ne_zero
  let t : ℝ := (a + b) / 2
  have ht : t ∈ Set.Ioo a b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  exact not_isMultivariateEdgeIdentifiable_of_isolated_of_exists_coincident_bivar
    F D₁ hD₁ hadj hi hj hiso_i hiso_j (Mfwd t) (Mrev t) (hcoin t ht).2

/-- Since every minimal sufficient statistic of a `OneParamExpFamily` is automatically affine on a
two-point support `{y₁, y₂}`, an isolated edge `D₁.Adj i j` between an ordinal node `i`
(`3 ≤ F.numCategories i`) and a two-point exponential-family node `j` under the canonical link
`(F.expFamily j).link = id` is never distributionally identifiable. -/
theorem not_isMultivariateEdgeIdentifiable_of_isolated_support_eq_pair [Fintype V]
    (F : MultivariateNodeFamily V) (D₁ : Digraph V) {i j : V} {y₁ y₂ : ℝ}
    (hD₁ : D₁.IsAcyclic) (hadj : D₁.Adj i j)
    (hi : F.isOrdinal i = true) (hj : F.isOrdinal j = false)
    (hiso_i : ∀ k : V, k ≠ j → ¬ D₁.toSimpleGraphInclusive.Adj i k)
    (hiso_j : ∀ k : V, k ≠ i → ¬ D₁.toSimpleGraphInclusive.Adj j k)
    (hs : 3 ≤ F.numCategories i) (hsupp : (F.expFamily j).support = {y₁, y₂}) (hy : y₁ < y₂)
    (hlink : (F.expFamily j).link = id) :
    ¬ IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j) :=
  not_isMultivariateEdgeIdentifiable_of_isolated_two_points F D₁ hD₁ hadj hi hj hiso_i hiso_j
    hs hsupp hy ((F.expFamily j).isAffineOn_of_support_eq_pair hsupp) hlink

/-- Multivariate two-category non-identifiability converse for an isolated mixed edge:
if `D₁` is an acyclic causal DAG with isolated edge `D₁.Adj i j` joining a binary ordinal node `i`
(`F.numCategories i = 2`) to an exponential-family node `j` whose sufficient statistic is affine on
its support (`IsAffineOn (F.expFamily j).support (F.expFamily j).suffStat`), then
`¬ IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j)`. -/
theorem not_isMultivariateEdgeIdentifiable_of_isolated_two_categories [Fintype V]
    (F : MultivariateNodeFamily V) (D₁ : Digraph V) {i j : V}
    (hD₁ : D₁.IsAcyclic) (hadj : D₁.Adj i j)
    (hi : F.isOrdinal i = true) (hj : F.isOrdinal j = false)
    (hiso_i : ∀ k : V, k ≠ j → ¬ D₁.toSimpleGraphInclusive.Adj i k)
    (hiso_j : ∀ k : V, k ≠ i → ¬ D₁.toSimpleGraphInclusive.Adj j k)
    (hs : F.numCategories i = 2)
    (haff : IsAffineOn (F.expFamily j).support (F.expFamily j).suffStat) :
    ¬ IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j) := by
  let Mfwd2 : ForwardBivarModel 2 (F.expFamily j) :=
    ⟨fun _ ↦ 1 / (2 : ℝ), isCategoricalDist_const_inv le_rfl, 1, one_ne_zero⟩
  obtain ⟨Mrev2, hcoin2⟩ :=
    exists_matching_reverseBivarModel_two_categories_of_isAffineOn haff Mfwd2
  let Mfwd : ForwardBivarModel (F.numCategories i) (F.expFamily j) :=
    ⟨Mfwd2.marginalX, hs.symm ▸ Mfwd2.isCategorical_marginalX, Mfwd2.weight, Mfwd2.weight_ne_zero⟩
  let Mrev : ReverseBivarModel (F.numCategories i) (F.expFamily j).support
      (F.expFamily j).domMeasure :=
    ⟨Mrev2.marginalY, Mrev2.isProbDensity_marginalY, Mrev2.cutpoints,
      hs.symm ▸ Mrev2.isOrdered_cutpoints, Mrev2.weight, Mrev2.weight_ne_zero⟩
  have hcoin : ∀ u ∈ Finset.Icc 1 (F.numCategories i), ∀ y ∈ (F.expFamily j).support,
      Mfwd.jointDist u y = Mrev.jointDist u y := fun u hu y hy ↦ by
    rw [hs] at hu
    have h := hcoin2 u hu y hy
    rw [Mfwd2.jointDist_def, Mfwd2.condY_def, Mrev2.jointDist_def, Mrev2.condX_def,
      orderedLogitCondProb_def] at h
    rw [Mfwd.jointDist_def, Mfwd.condY_def, Mrev.jointDist_def, Mrev.condX_def,
      orderedLogitCondProb_def]
    dsimp only [Mfwd, Mrev, Mfwd2] at h ⊢
    rwa [hs]
  exact not_isMultivariateEdgeIdentifiable_of_isolated_of_exists_coincident_bivar
    F D₁ hD₁ hadj hi hj hiso_i hiso_j Mfwd Mrev hcoin

/-- Combined multivariate non-identifiability converse for an isolated mixed edge `D₁.Adj i j`
joining an ordinal node `i` to an exponential-family node `j`: if either
(1) `(F.expFamily j).support = {y₁, y₂}` with $y_1 < y_2$,
`IsAffineOn (F.expFamily j).support (F.expFamily j).suffStat`, and `(F.expFamily j).link = id`, or
(2) `F.numCategories i = 2` and `IsAffineOn (F.expFamily j).support (F.expFamily j).suffStat`, then
the direction of the edge `(i, j)` is not distributionally identifiable
(`¬ IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j)`). -/
theorem not_isMultivariateEdgeIdentifiable_of_isolated [Fintype V]
    (F : MultivariateNodeFamily V) (D₁ : Digraph V) {i j : V}
    (hD₁ : D₁.IsAcyclic) (hadj : D₁.Adj i j)
    (hi : F.isOrdinal i = true) (hj : F.isOrdinal j = false)
    (hiso_i : ∀ k : V, k ≠ j → ¬ D₁.toSimpleGraphInclusive.Adj i k)
    (hiso_j : ∀ k : V, k ≠ i → ¬ D₁.toSimpleGraphInclusive.Adj j k)
    (hregime :
      ((F.expFamily j).link = id ∧
        IsAffineOn (F.expFamily j).support (F.expFamily j).suffStat ∧
        ∃ y₁ y₂ : ℝ, y₁ < y₂ ∧ (F.expFamily j).support = {y₁, y₂}) ∨
      (F.numCategories i = 2 ∧
        IsAffineOn (F.expFamily j).support (F.expFamily j).suffStat)) :
    ¬ IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j) := by
  rcases hregime with ⟨hlink, haff, y₁, y₂, hy, hsupp⟩ | ⟨hs, haff⟩
  · rcases eq_or_lt_of_le (F.two_le_numCategories i hi) with hs2 | hs3
    · exact not_isMultivariateEdgeIdentifiable_of_isolated_two_categories F D₁ hD₁ hadj hi hj
        hiso_i hiso_j hs2.symm haff
    · exact not_isMultivariateEdgeIdentifiable_of_isolated_two_points F D₁ hD₁ hadj hi hj
        hiso_i hiso_j hs3 hsupp hy haff hlink
  · exact not_isMultivariateEdgeIdentifiable_of_isolated_two_categories F D₁ hD₁ hadj hi hj
      hiso_i hiso_j hs haff

/-- Cardinality-phrased variant of `not_isMultivariateEdgeIdentifiable_of_isolated` expressing the
two-point support condition via `(F.expFamily j).support.encard = 2`. -/
theorem not_isMultivariateEdgeIdentifiable_of_isolated_encard [Fintype V]
    (F : MultivariateNodeFamily V) (D₁ : Digraph V) {i j : V}
    (hD₁ : D₁.IsAcyclic) (hadj : D₁.Adj i j)
    (hi : F.isOrdinal i = true) (hj : F.isOrdinal j = false)
    (hiso_i : ∀ k : V, k ≠ j → ¬ D₁.toSimpleGraphInclusive.Adj i k)
    (hiso_j : ∀ k : V, k ≠ i → ¬ D₁.toSimpleGraphInclusive.Adj j k)
    (hregime :
      ((F.expFamily j).support.encard = 2 ∧
        IsAffineOn (F.expFamily j).support (F.expFamily j).suffStat ∧
        (F.expFamily j).link = id) ∨
      (F.numCategories i = 2 ∧
        IsAffineOn (F.expFamily j).support (F.expFamily j).suffStat)) :
    ¬ IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j) := by
  refine not_isMultivariateEdgeIdentifiable_of_isolated F D₁ hD₁ hadj hi hj hiso_i hiso_j ?_
  rcases hregime with ⟨henc, haff, hlink⟩ | htwo
  · obtain ⟨a, b, hab, hsupp⟩ := Set.encard_eq_two.mp henc
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact .inl ⟨hlink, haff, a, b, hlt, hsupp⟩
    · exact .inl ⟨hlink, haff, b, a, hgt, hsupp.trans (Set.pair_comm a b)⟩
  · exact .inr htwo

end MultivariateNonIdentifiabilityConverses

end Papers.arxiv_2609_17942
