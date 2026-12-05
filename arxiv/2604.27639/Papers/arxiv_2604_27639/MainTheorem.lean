module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pach, "How large part of a graph can
   be covered by the neighborhoods of k vertices?", arXiv:2604.27639,
   https://arxiv.org/abs/2604.27639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Papers.arxiv_2604_27639.Calculus

/-!
# Neighborhood Coverage Lower Bound and Regular $k = 2$ Averaging Estimate

This module formalizes the neighborhood-union functional `neighborUnion`, the extremal coverage
number `maxNeighborUnionCard` ($h(G)$), the regular $k = 2$ complement averaging estimate, the
maximum-degree vertex split and degree-sum inequality, and
the main theorem (`\label{main}`, including trivial boundary cases $k = 1$, $c = 0$, and $c = 1$)
of János Pach, *"How large part of a graph can be covered by the neighborhoods of $k$ vertices?"*
(`arXiv:2604.27639`, dated `2026-04-30`):

1. **Degree comparisons, neighborhood unions, and $h(G)$**:
   `averageDegree_le_maxDegree` ($\overline{d}(G) \le \Delta(G)$), `averageDegree_lt_card`
   ($\overline{d}(G) < n$), `neighborUnion G u` ($\bigcup_{i=0}^{k-1} N(u_i)$), and
   `maxNeighborUnionCard G k` ($h(G)$), bridged to `SimpleGraph.finsetNeighborFinset` and
   `SimpleGraph.setNeighborSet`.
2. **Regular $k = 2$ complement averaging (`\label{eq0}`, lines 108–116)**:
   exact unordered-pair double counting over `Finset.powersetCard 2` on the graph complement `Gᶜ`
   yielding a non-asymptotic pair `{u₁, u₂}` with
   $|N_{G^c}(u_1) \cap N_{G^c}(u_2)| \le (1 - c)^2 n$ and hence
   $|N(u_1) \cup N(u_2)| \ge (1 - (1 - c)^2) n - 2$.
3. **Double-counting vertex split and Theorem 1**:
   choosing a maximum-degree vertex $u_0$ with neighborhood $S = N(u_0)$ and $T = V \setminus S$,
   proving $\sum_{u \in V} |N(u) \cap T| = \sum_{u \in T} d(u) \ge (c - s^2) n^2$, averaging over
   $(k - 1)$-tuples in $V$, and combining with `pachF_ge_min_pachG_sqrt` to prove
   $\min\{(1 - (1 - c)^k) n,\, \sqrt{c}\, n\} \le |N(u_0) \cup \cdots \cup N(u_{k-1})|$ (plus the
   strictly weaker literal parenthesization $(1 - (1 - c))^k n = c^k n$).

## Main declarations

- `Papers.arxiv_2604_27639.averageDegree_le_maxDegree`,
  `Papers.arxiv_2604_27639.averageDegree_lt_card`,
  `Papers.arxiv_2604_27639.neighborUnion`,
  `Papers.arxiv_2604_27639.maxNeighborUnionCard`:
  degree inequalities, $k$-tuple neighborhood union, and maximum coverage size $h(G)$.
- `Papers.arxiv_2604_27639.card_neighborUnion_pair_add_compl_inter_ge`,
  `Papers.arxiv_2604_27639.sum_powersetCard_two_inter_neighborFinset`,
  `Papers.arxiv_2604_27639.sum_powersetCard_two_inter_compl_eq_of_isRegular`,
  `Papers.arxiv_2604_27639.exists_pair_card_inter_compl_le_of_isRegular`,
  `Papers.arxiv_2604_27639.exists_pair_neighborUnion_ge_of_isRegular`:
  regular $k = 2$ complement double-counting and coverage bound.
- `Papers.arxiv_2604_27639.sum_card_inter_eq_sum_degree`,
  `Papers.arxiv_2604_27639.sum_degree_sdiff_neighborFinset_eq_sub`,
  `Papers.arxiv_2604_27639.sum_degree_sdiff_neighborFinset_ge`,
  `Papers.arxiv_2604_27639.sum_card_neighborUnion_sdiff`:
  maximum-degree neighborhood split degree-sum identities and expected-coverage identity.
- `Papers.arxiv_2604_27639.exists_neighborUnion_ge_of_le_averageDegree`,
  `Papers.arxiv_2604_27639.exists_neighborUnion_ge`,
  `Papers.arxiv_2604_27639.exists_neighborUnion_ge_one`,
  `Papers.arxiv_2604_27639.exists_neighborUnion_ge_zero`,
  `Papers.arxiv_2604_27639.le_maxNeighborUnionCard_of_le_averageDegree`,
  `Papers.arxiv_2604_27639.exists_neighborUnion_ge_literal_main`:
  Theorem 1 and its $k = 1$, $c = 0$, $h(G)$, and literal-display forms.

## Source correspondence

Corresponds to `GriffithsProblem.tex` (`arXiv:2604.27639`):
- Section 1 setup (lines 78–82): `averageDegree_le_maxDegree`, `neighborUnion`,
  `maxNeighborUnionCard`.
- Theorem 1 (`\label{main}`, lines 92–100) and boundary remarks (line 105):
  `exists_neighborUnion_ge_of_le_averageDegree`, `exists_neighborUnion_ge`,
  `exists_neighborUnion_ge_one`, `exists_neighborUnion_ge_zero`, `averageDegree_lt_card`,
  `le_maxNeighborUnionCard_of_le_averageDegree`, `exists_neighborUnion_ge_literal_main`.
- Regular $k = 2$ remark (`\label{eq0}`, lines 108–116):
  `card_neighborUnion_pair_add_compl_inter_ge`, `sum_powersetCard_two_inter_neighborFinset`,
  `sum_powersetCard_two_inter_compl_eq_of_isRegular`,
  `exists_pair_card_inter_compl_le_of_isRegular`,
  `exists_pair_neighborUnion_ge_of_isRegular`.
- Section 2 proof (`\label{eq1}`, lines 123–198):
  `sum_card_inter_eq_sum_degree`, `sum_degree_sdiff_neighborFinset_eq_sub`,
  `sum_degree_sdiff_neighborFinset_ge`, `sum_card_neighborUnion_sdiff`.

## Formalization Notes

Line 98 of `GriffithsProblem.tex` displays `(1-(1-c))^k n` in place of `(1-(1-c)^k) n` (which
appears in the abstract, line 196, line 201, and Lemma 2). Both the intended bound
`exists_neighborUnion_ge` and the weaker literal parenthesization
`exists_neighborUnion_ge_literal_main` are proved below; see `Papers/arxiv_2604_27639/Errata.lean`
and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_27639

open SimpleGraph
open scoped Finset

/-! ### 1. Degree comparisons, neighborhood unions, and extremal coverage number `h(G)` -/

section NeighborUnion

variable {V : Type*}

/-- In any finite nonempty simple graph `G`, the average degree is at most the maximum degree. -/
theorem averageDegree_le_maxDegree [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.averageDegree ≤ (G.maxDegree : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [averageDegree_eq_sum_degrees_div, div_le_iff₀ hn_pos]
  calc ∑ v : V, (G.degree v : ℝ)
      ≤ ∑ _v : V, (G.maxDegree : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ by exact_mod_cast G.degree_le_maxDegree v
    _ = (G.maxDegree : ℝ) * (Fintype.card V : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- In any finite nonempty simple graph `G` on `n` vertices, the average degree is strictly less
than `n`. In particular, no nonempty finite simple graph has average degree equal to `1 * n`. -/
theorem averageDegree_lt_card [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.averageDegree < (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [averageDegree_eq_sum_degrees_div, div_lt_iff₀ hn_pos]
  have hsum_lt : ∑ v : V, G.degree v < Fintype.card V * Fintype.card V := by
    calc ∑ v : V, G.degree v
        ≤ ∑ _v : V, (Fintype.card V - 1) :=
          Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
      _ = Fintype.card V * (Fintype.card V - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ < Fintype.card V * Fintype.card V :=
          Nat.mul_lt_mul_of_pos_left (Nat.sub_lt Fintype.card_pos zero_lt_one) Fintype.card_pos
  exact_mod_cast hsum_lt

/-- The union $\bigcup_{i=0}^{k-1} N(u_i)$ of the open neighborhoods of a $k$-tuple
`u : Fin k → V` in a finite simple graph `G`. -/
noncomputable def neighborUnion [Fintype V] (G : SimpleGraph V) {k : ℕ} (u : Fin k → V) :
    Finset V := by
  classical exact Finset.univ.biUnion fun i ↦ G.neighborFinset (u i)

/-- Definitional expansion of `neighborUnion`. -/
theorem neighborUnion_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (u : Fin k → V) :
    neighborUnion G u = Finset.univ.biUnion fun i ↦ G.neighborFinset (u i) := by
  ext x
  simp only [neighborUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_neighborFinset]

/-- Membership criterion for `neighborUnion`. -/
@[simp, grind =]
theorem mem_neighborUnion [Fintype V] (G : SimpleGraph V) {k : ℕ} (u : Fin k → V) (x : V) :
    x ∈ neighborUnion G u ↔ ∃ i : Fin k, G.Adj (u i) x := by
  classical simp [neighborUnion]

/-- Set-level union characterization of `neighborUnion`. -/
@[simp, norm_cast]
theorem coe_neighborUnion [Fintype V] (G : SimpleGraph V) {k : ℕ} (u : Fin k → V) :
    (neighborUnion G u : Set V) = ⋃ i : Fin k, G.neighborSet (u i) := by
  ext x
  simp

/-- Bridge between `neighborUnion` and `SimpleGraph.finsetNeighborFinset`. -/
theorem neighborUnion_eq_finsetNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (u : Fin k → V) :
    neighborUnion G u = G.finsetNeighborFinset (Finset.univ.image u) := by
  ext x
  simp

/-- Bridge between `neighborUnion` and `SimpleGraph.setNeighborSet`. -/
theorem coe_neighborUnion_eq_setNeighborSet [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (u : Fin k → V) :
    (neighborUnion G u : Set V) = G.setNeighborSet (Set.range u) := by
  ext x
  simp

/-- A `0`-tuple has empty neighborhood union. -/
@[simp]
theorem neighborUnion_zero [Fintype V] (G : SimpleGraph V) (u : Fin 0 → V) :
    neighborUnion G u = ∅ := by
  ext x
  simp

/-- A `1`-tuple `fun _ ↦ v` has neighborhood union equal to `G.neighborFinset v`. -/
@[simp]
theorem neighborUnion_const_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    neighborUnion G (fun _ : Fin 1 ↦ v) = G.neighborFinset v := by
  ext x
  simp

/-- Decomposing `neighborUnion G (Fin.cons u₀ u')` into `G.neighborFinset u₀ ∪ neighborUnion G u'`.
-/
theorem neighborUnion_cons [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (u₀ : V) (u' : Fin k → V) :
    neighborUnion G (Fin.cons u₀ u') = G.neighborFinset u₀ ∪ neighborUnion G u' := by
  ext x
  simp only [mem_neighborUnion, Finset.mem_union, mem_neighborFinset, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ]

/-- Degree-sum upper bound on the size of a neighborhood union. -/
theorem card_neighborUnion_le_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (u : Fin k → V) :
    #(neighborUnion G u) ≤ ∑ i : Fin k, G.degree (u i) := by
  classical
  rw [neighborUnion_def]
  exact (Finset.card_biUnion_le).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ G.card_neighborFinset_eq_degree (u i))

/-- The largest neighborhood-union cardinality attainable by a `k`-tuple of vertices in `G`. -/
noncomputable def maxNeighborUnionCard [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ u : Fin k → V, #(neighborUnion G u) = m}

/-- Definitional expansion of `maxNeighborUnionCard`. -/
theorem maxNeighborUnionCard_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    maxNeighborUnionCard G k = sSup {m : ℕ | ∃ u : Fin k → V, #(neighborUnion G u) = m} := by
  rfl

private lemma bddAbove_neighborUnion_cards [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {m : ℕ | ∃ u : Fin k → V, #(neighborUnion G u) = m} :=
  ⟨Fintype.card V, fun _ ⟨u, hu⟩ ↦ hu ▸ (neighborUnion G u).card_le_univ⟩

/-- Every `k`-tuple's neighborhood union has cardinality at most `maxNeighborUnionCard G k`. -/
theorem card_neighborUnion_le_maxNeighborUnionCard [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (u : Fin k → V) :
    #(neighborUnion G u) ≤ maxNeighborUnionCard G k :=
  le_csSup (bddAbove_neighborUnion_cards G k) ⟨u, rfl⟩

/-- When `k = 0` or `V` is nonempty, `maxNeighborUnionCard G k` is attained by some `k`-tuple. -/
theorem exists_neighborUnion_card_eq_maxNeighborUnionCard [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hkV : k = 0 ∨ Nonempty V) :
    ∃ u : Fin k → V, #(neighborUnion G u) = maxNeighborUnionCard G k := by
  have hne : {m : ℕ | ∃ u : Fin k → V, #(neighborUnion G u) = m}.Nonempty := by
    rcases hkV with rfl | hV
    · exact ⟨0, Fin.elim0, by simp⟩
    · obtain ⟨v⟩ := hV
      exact ⟨#(neighborUnion G (fun _ ↦ v)), fun _ ↦ v, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_neighborUnion_cards G k)

/-- Lower-bound characterization of `maxNeighborUnionCard`. -/
theorem le_maxNeighborUnionCard_iff [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hkV : k = 0 ∨ Nonempty V) (m : ℕ) :
    m ≤ maxNeighborUnionCard G k ↔ ∃ u : Fin k → V, m ≤ #(neighborUnion G u) := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ hu.trans (card_neighborUnion_le_maxNeighborUnionCard G u)⟩
  obtain ⟨u, hu⟩ := exists_neighborUnion_card_eq_maxNeighborUnionCard G hkV
  exact ⟨u, hu ▸ h⟩

/-- Upper-bound characterization of `maxNeighborUnionCard`. -/
theorem maxNeighborUnionCard_le_iff [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hkV : k = 0 ∨ Nonempty V) (m : ℕ) :
    maxNeighborUnionCard G k ≤ m ↔ ∀ u : Fin k → V, #(neighborUnion G u) ≤ m := by
  refine ⟨fun h u ↦ (card_neighborUnion_le_maxNeighborUnionCard G u).trans h, fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_neighborUnion_card_eq_maxNeighborUnionCard G hkV
  exact hu ▸ h u

end NeighborUnion

/-! ### 2. Regular `k = 2` complement averaging bound -/

section RegularCaseK2

variable {V : Type*}

/-- Complement neighborhood-intersection bound for two vertices `u₁, u₂`:
$|N(u_1) \cup N(u_2)| \ge n - 2 - |N_{G^c}(u_1) \cap N_{G^c}(u_2)|$. -/
theorem card_neighborUnion_pair_add_compl_inter_ge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel Gᶜ.Adj] (u₁ u₂ : V) :
    Fintype.card V ≤
      #(neighborUnion G ![u₁, u₂]) + 2 + #(Gᶜ.neighborFinset u₁ ∩ Gᶜ.neighborFinset u₂) := by
  have hcov : (Finset.univ : Finset V) ⊆
      neighborUnion G ![u₁, u₂] ∪ ({u₁, u₂} ∪ (Gᶜ.neighborFinset u₁ ∩ Gᶜ.neighborFinset u₂)) := by
    intro v _
    by_cases hv₁ : v = u₁
    · simp [hv₁]
    by_cases hv₂ : v = u₂
    · simp [hv₂]
    classical
    by_cases ha₁ : G.Adj u₁ v
    · refine Finset.mem_union_left _ ?_
      rw [mem_neighborUnion]
      exact ⟨0, by simpa using ha₁⟩
    by_cases ha₂ : G.Adj u₂ v
    · refine Finset.mem_union_left _ ?_
      rw [mem_neighborUnion]
      exact ⟨1, by simpa using ha₂⟩
    refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
    simp only [Finset.mem_inter, mem_neighborFinset, compl_adj]
    exact ⟨⟨Ne.symm hv₁, ha₁⟩, ⟨Ne.symm hv₂, ha₂⟩⟩
  have hle : Fintype.card V ≤ #(neighborUnion G ![u₁, u₂]) +
      #({u₁, u₂} ∪ (Gᶜ.neighborFinset u₁ ∩ Gᶜ.neighborFinset u₂)) := by
    calc Fintype.card V = #(Finset.univ : Finset V) := Finset.card_univ.symm
      _ ≤ #(neighborUnion G ![u₁, u₂] ∪
            ({u₁, u₂} ∪ (Gᶜ.neighborFinset u₁ ∩ Gᶜ.neighborFinset u₂))) := Finset.card_le_card hcov
      _ ≤ _ := Finset.card_union_le _ _
  have hle2 : #({u₁, u₂} ∪ (Gᶜ.neighborFinset u₁ ∩ Gᶜ.neighborFinset u₂)) ≤
      2 + #(Gᶜ.neighborFinset u₁ ∩ Gᶜ.neighborFinset u₂) := by
    have h12 : #({u₁, u₂} : Finset V) ≤ 2 := Finset.card_le_two
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right h12 _)
  omega

/-- Exact double-counting identity over unordered pairs of distinct vertices:
$\sum_{\{u_1, u_2\}} |N_H(u_1) \cap N_H(u_2)| = \sum_{v \in V} \binom{d_H(v)}{2}$. -/
theorem sum_powersetCard_two_inter_neighborFinset [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ p ∈ (Finset.univ : Finset V).powersetCard 2,
        #(Finset.univ.filter fun v : V ↦ ∀ u ∈ p, H.Adj u v) =
      ∑ v : V, (H.degree v).choose 2 := by
  have hswap : ∀ p : Finset V,
      #(Finset.univ.filter fun v : V ↦ ∀ u ∈ p, H.Adj u v) =
        ∑ v : V, if ∀ u ∈ p, H.Adj u v then 1 else 0 := fun p ↦ by
    rw [Finset.card_filter]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hfilt : ((Finset.univ : Finset V).powersetCard 2).filter (fun p ↦ ∀ u ∈ p, H.Adj u v) =
      (H.neighborFinset v).powersetCard 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, mem_neighborFinset]
    exact ⟨fun ⟨⟨_, hp2⟩, hadj⟩ ↦ ⟨fun u hu ↦ H.adj_symm (hadj u hu), hp2⟩,
      fun ⟨hsub, hp2⟩ ↦ ⟨⟨fun _ _ ↦ Finset.mem_univ _, hp2⟩, fun u hu ↦ H.adj_symm (hsub hu)⟩⟩
  rw [← Finset.card_filter, hfilt, Finset.card_powersetCard, H.card_neighborFinset_eq_degree]

/-- For a $d$-regular graph `G` on `n` vertices, the sum of complement common-neighbor counts over
all unordered pairs equals $n \binom{n - 1 - d}{2}$. -/
theorem sum_powersetCard_two_inter_compl_eq_of_isRegular [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    ∑ p ∈ (Finset.univ : Finset V).powersetCard 2,
        #(Finset.univ.filter fun v : V ↦ ∀ u ∈ p, Gᶜ.Adj u v) =
      Fintype.card V * (Fintype.card V - 1 - d).choose 2 := by
  rw [sum_powersetCard_two_inter_neighborFinset Gᶜ]
  have hcreg := hreg.compl
  have hdeg : ∀ v : V, (Gᶜ.degree v).choose 2 = (Fintype.card V - 1 - d).choose 2 := fun v ↦ by
    have hdv : Gᶜ.degree v = Fintype.card V - 1 - d := by convert hcreg v
    rw [hdv]
  rw [Finset.sum_congr rfl fun v _ ↦ hdeg v, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma common_pair_filter_eq_inter [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {u₁ u₂ : V} :
    (Finset.univ.filter fun v : V ↦ ∀ u ∈ ({u₁, u₂} : Finset V), H.Adj u v) =
      H.neighborFinset u₁ ∩ H.neighborFinset u₂ := by
  ext v
  simp

private lemma regular_choose_two_ineq {n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ n - 1) :
    (n * (n - 1 - d).choose 2 : ℝ) * (n : ℝ) ≤
      (n.choose 2 : ℝ) * ((n : ℝ) - (d : ℝ)) ^ 2 := by
  have h2 : (n * (n - 1 - d).choose 2 * n : ℕ) ≤ n.choose 2 * (n - d) ^ 2 := by
    have hn_choose : n.choose 2 * 2 = n * (n - 1) := Nat.choose_two_right n ▸ by
      have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      exact Nat.div_mul_cancel hdiv
    have hc_choose : (n - 1 - d).choose 2 * 2 = (n - 1 - d) * (n - 1 - d - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n - 1 - d)).two_dvd
    zify [hd, show 1 ≤ n by omega, show d ≤ n by omega] at hn_choose ⊢
    set m : ℤ := (n : ℤ) - (d : ℤ)
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ (n : ℤ) := by omega
    have h1 : 2 * ((n : ℤ) * ((n - 1 - d).choose 2 : ℤ) * (n : ℤ)) =
        (n : ℤ) * (n : ℤ) * ((m - 1) * (m - 2)) := by
      have hcast : ((n - 1 - d).choose 2 : ℤ) * 2 = (m - 1) * (m - 2) := by
        by_cases hm2 : 2 ≤ n - 1 - d
        · have hsub1 : ((n - 1 - d : ℕ) : ℤ) = m - 1 := by omega
          have hsub2 : ((n - 1 - d - 1 : ℕ) : ℤ) = m - 2 := by omega
          have hz : ((n - 1 - d).choose 2 * 2 : ℤ) =
              ((n - 1 - d : ℕ) : ℤ) * ((n - 1 - d - 1 : ℕ) : ℤ) := by exact_mod_cast hc_choose
          rw [hz, hsub1, hsub2]
        · have hlt : n - 1 - d < 2 := by omega
          have hch0 : (n - 1 - d).choose 2 = 0 := Nat.choose_eq_zero_of_lt hlt
          have hmz : m = 1 ∨ m = 2 := by omega
          rcases hmz with hm_eq | hm_eq <;> simp [hch0, hm_eq]
      nlinarith
    have h2' : 2 * ((n.choose 2 : ℤ) * m ^ 2) = (n : ℤ) * ((n : ℤ) - 1) * m ^ 2 := by
      nlinarith
    have hquad : 2 * (n : ℤ) ≤ m * (3 * (n : ℤ) - m) := by nlinarith
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := by omega
    have hdiff : 2 * ((n.choose 2 : ℤ) * m ^ 2) -
        2 * ((n : ℤ) * ((n - 1 - d).choose 2 : ℤ) * (n : ℤ)) =
        (n : ℤ) * (m * (3 * (n : ℤ) - m) - 2 * (n : ℤ)) := by
      rw [h1, h2']; ring
    have hnonneg : 0 ≤ (n : ℤ) * (m * (3 * (n : ℤ) - m) - 2 * (n : ℤ)) :=
      mul_nonneg hn0 (sub_nonneg.mpr hquad)
    omega
  have hcast : ((n * (n - 1 - d).choose 2 * n : ℕ) : ℝ) ≤ ((n.choose 2 * (n - d) ^ 2 : ℕ) : ℝ) :=
    by exact_mod_cast h2
  push_cast [show d ≤ n by omega] at hcast
  exact hcast

/-- In any $d$-regular graph `G` on $n \ge 2$ vertices with $d = cn$, there exist distinct vertices
$u_1 \ne u_2$ satisfying $|N_{G^c}(u_1) \cap N_{G^c}(u_2)| \le (1 - c)^2 n$. -/
theorem exists_pair_card_inter_compl_le_of_isRegular [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hV : 2 ≤ Fintype.card V)
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {c : ℝ} (hc : (d : ℝ) = c * (Fintype.card V : ℝ)) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧
      (#(Gᶜ.neighborFinset u₁ ∩ Gᶜ.neighborFinset u₂) : ℝ) ≤
        (1 - c) ^ 2 * (Fintype.card V : ℝ) := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_lt : d < n := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    rw [← hreg v]
    exact G.degree_lt_card_verts v
  have hd_le : d ≤ n - 1 := by omega
  have hpairs_pos : 0 < ((Finset.univ : Finset V).powersetCard 2).card := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hV
  have hpairs_ne : ((Finset.univ : Finset V).powersetCard 2).Nonempty :=
    Finset.card_pos.mp hpairs_pos
  have hsum := sum_powersetCard_two_inter_compl_eq_of_isRegular hreg
  have hsum_cast :
      (∑ p ∈ (Finset.univ : Finset V).powersetCard 2,
          (#(Finset.univ.filter fun v : V ↦ ∀ u ∈ p, Gᶜ.Adj u v) : ℝ)) ≤
        ∑ _p ∈ (Finset.univ : Finset V).powersetCard 2, ((1 - c) ^ 2 * (n : ℝ)) := by
    have hlhs :
        (∑ p ∈ (Finset.univ : Finset V).powersetCard 2,
            (#(Finset.univ.filter fun v : V ↦ ∀ u ∈ p, Gᶜ.Adj u v) : ℝ)) =
          ((n * (n - 1 - d).choose 2 : ℕ) : ℝ) := by
      exact_mod_cast hsum
    have hrhs :
        (∑ _p ∈ (Finset.univ : Finset V).powersetCard 2, ((1 - c) ^ 2 * (n : ℝ))) =
          (n.choose 2 : ℝ) * ((1 - c) ^ 2 * (n : ℝ)) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
    rw [hlhs, hrhs]
    have hmul := regular_choose_two_ineq hV hd_le
    have hsub_eq : (1 - c) ^ 2 * (n : ℝ) * (n : ℝ) = ((n : ℝ) - (d : ℝ)) ^ 2 := by
      rw [hc]; ring
    have hle' : ((n * (n - 1 - d).choose 2 : ℕ) : ℝ) * (n : ℝ) ≤
        ((n.choose 2 : ℝ) * ((1 - c) ^ 2 * (n : ℝ))) * (n : ℝ) := by
      calc ((n * (n - 1 - d).choose 2 : ℕ) : ℝ) * (n : ℝ)
          ≤ (n.choose 2 : ℝ) * ((n : ℝ) - (d : ℝ)) ^ 2 := by exact_mod_cast hmul
        _ = ((n.choose 2 : ℝ) * ((1 - c) ^ 2 * (n : ℝ))) * (n : ℝ) := by
            rw [← hsub_eq]; ring
    exact le_of_mul_le_mul_right hle' hn_pos
  obtain ⟨p, hp_mem, hp_le⟩ := Finset.exists_le_of_sum_le hpairs_ne hsum_cast
  have hp_card : p.card = 2 := (Finset.mem_powersetCard.mp hp_mem).2
  obtain ⟨u₁, u₂, hne, rfl⟩ := Finset.card_eq_two.mp hp_card
  refine ⟨u₁, u₂, hne, ?_⟩
  rw [← common_pair_filter_eq_inter]
  exact hp_le

/-- If `G` is $d$-regular on $n \ge 2$ vertices with $d = cn$, then there exist distinct vertices
$u_1 \ne u_2$ with $|N(u_1) \cup N(u_2)| \ge (1 - (1 - c)^2) n - 2$. -/
theorem exists_pair_neighborUnion_ge_of_isRegular [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {c : ℝ} (hc : (d : ℝ) = c * (Fintype.card V : ℝ)) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧
      (1 - (1 - c) ^ 2) * (Fintype.card V : ℝ) - 2 ≤ (#(neighborUnion G ![u₁, u₂]) : ℝ) := by
  classical
  obtain ⟨u₁, u₂, hne, hinter⟩ := exists_pair_card_inter_compl_le_of_isRegular hV hreg hc
  have hcov : (Fintype.card V : ℝ) ≤
      (#(neighborUnion G ![u₁, u₂]) : ℝ) + 2 +
        (#(Gᶜ.neighborFinset u₁ ∩ Gᶜ.neighborFinset u₂) : ℝ) := by
    exact_mod_cast card_neighborUnion_pair_add_compl_inter_ge G u₁ u₂
  refine ⟨u₁, u₂, hne, ?_⟩
  linarith

end RegularCaseK2

/-! ### 3. Maximum-degree neighborhood split and main neighborhood-coverage lower bound -/

section MainTheorem

variable {V : Type*}

/-- Double-counting incidence identity for any vertex subset `A : Finset V`:
$\sum_{u \in V} |N(u) \cap A| = \sum_{w \in A} d(w)$. -/
theorem sum_card_inter_eq_sum_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    ∑ u : V, #(G.neighborFinset u ∩ A) = ∑ w ∈ A, G.degree w := by
  have hterm : ∀ u : V, #(G.neighborFinset u ∩ A) =
      ∑ w ∈ A, if G.Adj u w then 1 else 0 := fun u ↦ by
    rw [Finset.inter_comm, ← Finset.card_filter]
    congr 1
    ext w
    simp [Finset.mem_filter, mem_neighborFinset]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.card_filter, ← G.card_neighborFinset_eq_degree w]
  congr 1
  ext u
  simp [G.adj_comm]

/-- For a graph with average degree `c * n` and any vertex `u₀` with `S = N(u₀)` and
`T = V \ S`, the degree sum on `T` equals `c * n^2 - ∑_{u ∈ V} |N(u) ∩ S|`. -/
theorem sum_degree_sdiff_neighborFinset_eq_sub [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u₀ : V) {c : ℝ}
    (havg : G.averageDegree = c * (Fintype.card V : ℝ)) :
    ∑ u ∈ Finset.univ \ G.neighborFinset u₀, (G.degree u : ℝ) =
      c * (Fintype.card V : ℝ) ^ 2 -
        ∑ u : V, (#(G.neighborFinset u ∩ G.neighborFinset u₀) : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ)
  set S : Finset V := G.neighborFinset u₀
  set T : Finset V := Finset.univ \ S
  have hsplit : ∑ w ∈ T, G.degree w + ∑ w ∈ S, G.degree w = ∑ w : V, G.degree w := by
    rw [add_comm]
    exact Finset.sum_add_sum_compl S fun w ↦ G.degree w
  have hS_eq : ∑ u : V, (#(G.neighborFinset u ∩ S) : ℝ) = ∑ w ∈ S, (G.degree w : ℝ) := by
    exact_mod_cast sum_card_inter_eq_sum_degree G S
  have hsum_deg : c * n ^ 2 = ∑ w : V, (G.degree w : ℝ) := by
    calc c * n ^ 2 = (c * n) * n := by ring
      _ = G.averageDegree * n := by rw [havg]
      _ = ∑ w : V, (G.degree w : ℝ) := G.averageDegree_mul_card_eq_sum_degrees
  have hsplit_real :
      ∑ w ∈ T, (G.degree w : ℝ) + ∑ w ∈ S, (G.degree w : ℝ) = ∑ w : V, (G.degree w : ℝ) := by
    exact_mod_cast hsplit
  linarith

/-- Double-counting degree-sum lower bound outside a maximum-degree neighborhood:
choosing a vertex `u₀` of maximum degree `d(u₀) = s * n` and setting `S = N(u₀)`, `T = V \ S`,
for any finite nonempty graph with `c * n ≤ G.averageDegree` we have
`(c - s ^ 2) * n ^ 2 ≤ ∑ u ∈ T, G.degree u`. -/
theorem sum_degree_sdiff_neighborFinset_ge [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u₀ : V} (hu₀ : ∀ v : V, G.degree v ≤ G.degree u₀)
    {c : ℝ} (havg : c * (Fintype.card V : ℝ) ≤ G.averageDegree) :
    (c - ((G.degree u₀ : ℝ) / (Fintype.card V : ℝ)) ^ 2) * (Fintype.card V : ℝ) ^ 2 ≤
      ∑ u ∈ Finset.univ \ G.neighborFinset u₀, (G.degree u : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set S : Finset V := G.neighborFinset u₀
  set T : Finset V := Finset.univ \ S
  have hS_card : S.card = G.degree u₀ := G.card_neighborFinset_eq_degree u₀
  have hS_bound : ∑ u : V, #(G.neighborFinset u ∩ S) ≤ G.degree u₀ ^ 2 := by
    rw [sum_card_inter_eq_sum_degree]
    calc ∑ w ∈ S, G.degree w
        ≤ ∑ _w ∈ S, G.degree u₀ := Finset.sum_le_sum fun w _ ↦ hu₀ w
      _ = S.card * G.degree u₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ = G.degree u₀ ^ 2 := by rw [hS_card, sq]
  have hS_eq := sum_card_inter_eq_sum_degree G S
  have hsplit : ∑ w ∈ T, G.degree w + ∑ w ∈ S, G.degree w = ∑ w : V, G.degree w := by
    rw [add_comm]
    exact Finset.sum_add_sum_compl S fun w ↦ G.degree w
  have hsum_deg : c * n ^ 2 ≤ ∑ w : V, (G.degree w : ℝ) := by
    calc c * n ^ 2 = (c * n) * n := by ring
      _ ≤ G.averageDegree * n := mul_le_mul_of_nonneg_right havg hn_pos.le
      _ = ∑ w : V, (G.degree w : ℝ) := G.averageDegree_mul_card_eq_sum_degrees
  have hS_real : ∑ w ∈ S, (G.degree w : ℝ) ≤ (G.degree u₀ : ℝ) ^ 2 := by
    exact_mod_cast (hS_eq ▸ hS_bound)
  have hsplit_real :
      ∑ w ∈ T, (G.degree w : ℝ) + ∑ w ∈ S, (G.degree w : ℝ) = ∑ w : V, (G.degree w : ℝ) := by
    exact_mod_cast hsplit
  have hsq : (((G.degree u₀ : ℝ) / n) ^ 2) * n ^ 2 = (G.degree u₀ : ℝ) ^ 2 := by
    field_simp [hn_pos.ne']
  calc (c - ((G.degree u₀ : ℝ) / n) ^ 2) * n ^ 2
      = c * n ^ 2 - (G.degree u₀ : ℝ) ^ 2 := by rw [sub_mul, hsq]
    _ ≤ ∑ w : V, (G.degree w : ℝ) - ∑ w ∈ S, (G.degree w : ℝ) := by linarith
    _ = ∑ w ∈ T, (G.degree w : ℝ) := by linarith

private lemma card_tuples_avoiding [Fintype V] [DecidableEq V] (A : Finset V) (m : ℕ) :
    #(Finset.univ.filter fun f : Fin m → V ↦ ∀ j : Fin m, f j ∈ A) = (#A) ^ m := by
  let e : (Fin m → A) ↪ (Fin m → V) :=
    ⟨fun g j ↦ (g j).1, fun g₁ g₂ h ↦ funext fun j ↦ Subtype.ext (congrFun h j)⟩
  have hmap : (Finset.univ : Finset (Fin m → A)).map e =
      Finset.univ.filter fun f : Fin m → V ↦ ∀ j : Fin m, f j ∈ A := by
    ext f
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e]
    exact ⟨fun ⟨g, hg⟩ j ↦ hg ▸ (g j).2,
      fun hf ↦ ⟨fun j ↦ ⟨f j, hf j⟩, rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin]

private lemma card_tuples_hitting_neighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (w : V) :
    (#(Finset.univ.filter fun u' : Fin m → V ↦ w ∈ neighborUnion G u') : ℝ) =
      (Fintype.card V : ℝ) ^ m *
        pachConcaveFn (m + 1) ((G.degree w : ℝ) / (Fintype.card V : ℝ)) := by
  have hcompl : (Finset.univ.filter fun u' : Fin m → V ↦ w ∉ neighborUnion G u') =
      Finset.univ.filter fun u' : Fin m → V ↦
        ∀ j : Fin m, u' j ∈ (Finset.univ \ G.neighborFinset w) := by
    ext u'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborUnion, not_exists,
      Finset.mem_sdiff, mem_neighborFinset, G.adj_comm]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m → V)))
    (p := fun u' : Fin m → V ↦ w ∈ neighborUnion G u')
  have htot : (Finset.univ : Finset (Fin m → V)).card = Fintype.card V ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have havoid : #(Finset.univ.filter fun u' : Fin m → V ↦ w ∉ neighborUnion G u') =
      (Fintype.card V - G.degree w) ^ m := by
    rw [hcompl, card_tuples_avoiding, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, G.card_neighborFinset_eq_degree]
  have hdeg_le : G.degree w ≤ Fintype.card V := (G.degree_lt_card_verts w).le
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (G.degree_lt_card_verts w))
  have hcast :
      (#(Finset.univ.filter fun u' : Fin m → V ↦ w ∈ neighborUnion G u') : ℝ) =
        (Fintype.card V : ℝ) ^ m - ((Fintype.card V : ℝ) - (G.degree w : ℝ)) ^ m := by
    have hnat : #(Finset.univ.filter fun u' : Fin m → V ↦ w ∈ neighborUnion G u') =
        Fintype.card V ^ m - (Fintype.card V - G.degree w) ^ m := by omega
    have hpow_le : (Fintype.card V - G.degree w) ^ m ≤ Fintype.card V ^ m :=
      Nat.pow_le_pow_left (Nat.sub_le _ _) m
    rw [hnat, Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hdeg_le]
  rw [hcast, pachConcaveFn_def, Nat.add_sub_cancel]
  have h1sub : (Fintype.card V : ℝ) * (1 - (G.degree w : ℝ) / (Fintype.card V : ℝ)) =
      (Fintype.card V : ℝ) - (G.degree w : ℝ) := by
    field_simp [hn_pos.ne']
  rw [← h1sub, mul_pow]
  ring

/-- Exact expected-sum identity over `m`-tuples for vertices covered inside `T`:
$\sum_{u' : \mathrm{Fin}\,m \to V} |(N(u'_0)\cup\cdots\cup N(u'_{m-1}))\cap T| =
n^m \sum_{w \in T} f_{m+1}(d(w)/n)$. -/
theorem sum_card_neighborUnion_sdiff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (m : ℕ) :
    (∑ u' : Fin m → V, (#(neighborUnion G u' ∩ T) : ℝ)) =
      (Fintype.card V : ℝ) ^ m *
        ∑ w ∈ T, pachConcaveFn (m + 1) ((G.degree w : ℝ) / (Fintype.card V : ℝ)) := by
  have hterm : ∀ u' : Fin m → V,
      (#(neighborUnion G u' ∩ T) : ℝ) =
        ∑ w ∈ T, if w ∈ neighborUnion G u' then (1 : ℝ) else 0 := fun u' ↦ by
    have hnat : #(neighborUnion G u' ∩ T) =
        ∑ w ∈ T, if w ∈ neighborUnion G u' then 1 else 0 := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hnat
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcnt : (∑ u' : Fin m → V, if w ∈ neighborUnion G u' then (1 : ℝ) else 0) =
      (#(Finset.univ.filter fun u' : Fin m → V ↦ w ∈ neighborUnion G u') : ℝ) := by
    have hnat : (∑ u' : Fin m → V, if w ∈ neighborUnion G u' then 1 else 0) =
        #(Finset.univ.filter fun u' : Fin m → V ↦ w ∈ neighborUnion G u') :=
      (Finset.card_filter _ _).symm
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hcast
    exact hcast
  rw [hcnt, card_tuples_hitting_neighborFinset]

/-- Neighborhood-coverage lower bound (inequality average-degree version covering `k ≥ 1` and
`c ≥ 0`): for any finite nonempty simple graph `G` on `n` vertices satisfying
`c * n ≤ G.averageDegree` (which automatically implies `c < 1`), there exists a `k`-tuple
`u : Fin k → V` whose neighborhoods cover at least `min ((1 - (1 - c) ^ k) * n) (√c * n)`
vertices. -/
theorem exists_neighborUnion_ge_of_le_averageDegree [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc0 : 0 ≤ c)
    (havg : c * (Fintype.card V : ℝ) ≤ G.averageDegree) :
    ∃ u : Fin k → V,
      min ((1 - (1 - c) ^ k) * (Fintype.card V : ℝ))
          (Real.sqrt c * (Fintype.card V : ℝ)) ≤
        (#(neighborUnion G u) : ℝ) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  rcases hc0.eq_or_lt with rfl | hc_pos
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨fun _ ↦ v₀, ?_⟩
    simp only [sub_zero, one_pow, sub_self, zero_mul, Real.sqrt_zero, min_self]
    exact Nat.cast_nonneg _
  have hc_lt1 : c < 1 := by
    have hlt := lt_of_le_of_lt havg (averageDegree_lt_card G)
    nlinarith
  obtain ⟨u₀, hu₀_max⟩ := G.exists_maximal_degree_vertex
  have hu₀_ge : ∀ v : V, G.degree v ≤ G.degree u₀ := fun v ↦
    hu₀_max ▸ G.degree_le_maxDegree v
  set s : ℝ := (G.degree u₀ : ℝ) / n
  have hs_le_one : s ≤ 1 := by
    have hlt : G.degree u₀ < Fintype.card V := G.degree_lt_card_verts u₀
    refine (div_le_one hn_pos).mpr ?_
    dsimp only [n]
    exact_mod_cast hlt.le
  have havg_le_deg : G.averageDegree ≤ (G.degree u₀ : ℝ) :=
    (averageDegree_le_maxDegree G).trans_eq (by rw [hu₀_max])
  have hsc : c ≤ s := (le_div_iff₀ hn_pos).mpr (havg.trans havg_le_deg)
  have hs_pos : 0 < s := lt_of_lt_of_le hc_pos hsc
  by_cases hsqrt : Real.sqrt c ≤ s
  · refine ⟨fun _ ↦ u₀, ?_⟩
    have hcov : Real.sqrt c * n ≤ (#(neighborUnion G (fun _ : Fin k ↦ u₀)) : ℝ) := by
      have hsub : G.neighborFinset u₀ ⊆ neighborUnion G (fun _ : Fin k ↦ u₀) := by
        intro w hw
        rw [mem_neighborUnion]
        exact ⟨⟨0, hk⟩, (mem_neighborFinset G u₀ w).mp hw⟩
      calc Real.sqrt c * n ≤ s * n := mul_le_mul_of_nonneg_right hsqrt hn_pos.le
        _ = (G.degree u₀ : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
        _ = (#(G.neighborFinset u₀) : ℝ) := by rw [G.card_neighborFinset_eq_degree u₀]
        _ ≤ (#(neighborUnion G (fun _ : Fin k ↦ u₀)) : ℝ) :=
            by exact_mod_cast Finset.card_le_card hsub
    exact (min_le_right _ _).trans hcov
  · have hs_lt_sqrt : s < Real.sqrt c := lt_of_not_ge hsqrt
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨fun _ ↦ u₀, ?_⟩
      calc min ((1 - (1 - c) ^ 1) * n) (Real.sqrt c * n)
          ≤ (1 - (1 - c) ^ 1) * n := min_le_left _ _
        _ = c * n := by ring
        _ ≤ s * n := mul_le_mul_of_nonneg_right hsc hn_pos.le
        _ = (G.degree u₀ : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
        _ = (#(G.neighborFinset u₀) : ℝ) := by rw [G.card_neighborFinset_eq_degree u₀]
        _ = (#(neighborUnion G (fun _ : Fin 1 ↦ u₀)) : ℝ) := by rw [neighborUnion_const_one]
    have hk2 : 2 ≤ k := by omega
    set S : Finset V := G.neighborFinset u₀
    set T : Finset V := Finset.univ \ S
    have hS_card : S.card = G.degree u₀ := G.card_neighborFinset_eq_degree u₀
    have heq1 : (c - s ^ 2) * n ^ 2 ≤ ∑ w ∈ T, (G.degree w : ℝ) :=
      sum_degree_sdiff_neighborFinset_ge G hu₀_ge havg
    have hconc : ∀ w ∈ T,
        (pachConcaveFn k s / s) * ((G.degree w : ℝ) / n) ≤
          pachConcaveFn k ((G.degree w : ℝ) / n) := fun w _ ↦
      mul_pachConcaveFn_le k (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        (div_le_div_of_nonneg_right (by exact_mod_cast hu₀_ge w) hn_pos.le)
        hs_pos hs_le_one
    have hsum_T : (pachConcaveFn k s / s) * ((c - s ^ 2) * n) ≤
        ∑ w ∈ T, pachConcaveFn k ((G.degree w : ℝ) / n) := by
      have hfactor : (pachConcaveFn k s / s) * ((c - s ^ 2) * n) ≤
          (pachConcaveFn k s / s) * ((∑ w ∈ T, (G.degree w : ℝ)) / n) := by
        refine mul_le_mul_of_nonneg_left ?_
          (div_nonneg (pachConcaveFn_nonneg k hs_pos.le hs_le_one) hs_pos.le)
        rw [le_div_iff₀ hn_pos]
        calc ((c - s ^ 2) * n) * n = (c - s ^ 2) * n ^ 2 := by ring
          _ ≤ ∑ w ∈ T, (G.degree w : ℝ) := heq1
      calc (pachConcaveFn k s / s) * ((c - s ^ 2) * n)
          ≤ (pachConcaveFn k s / s) * ((∑ w ∈ T, (G.degree w : ℝ)) / n) := hfactor
        _ = ∑ w ∈ T, (pachConcaveFn k s / s) * ((G.degree w : ℝ) / n) := by
            rw [Finset.sum_div, Finset.mul_sum]
        _ ≤ ∑ w ∈ T, pachConcaveFn k ((G.degree w : ℝ) / n) := Finset.sum_le_sum hconc
    have hk_eq : (k - 1) + 1 = k := by omega
    have hsum_tuples :
        n ^ (k - 1) * ((pachConcaveFn k s / s) * ((c - s ^ 2) * n)) ≤
          ∑ u' : Fin (k - 1) → V, (#(neighborUnion G u' ∩ T) : ℝ) := by
      rw [sum_card_neighborUnion_sdiff, hk_eq]
      exact mul_le_mul_of_nonneg_left hsum_T (pow_nonneg hn_pos.le _)
    have hsum_const :
        (∑ _u' : Fin (k - 1) → V, ((pachConcaveFn k s / s) * ((c - s ^ 2) * n))) =
          n ^ (k - 1) * ((pachConcaveFn k s / s) * ((c - s ^ 2) * n)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow]
    rw [← hsum_const] at hsum_tuples
    obtain ⟨u', _, hu'_ge⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_tuples
    let u : Fin k → V := (Fin.cons u₀ u') ∘ Fin.cast hk_eq.symm
    refine ⟨u, ?_⟩
    have hcard_u : #(neighborUnion G u) = #(neighborUnion G (Fin.cons u₀ u')) := by
      congr 1
      ext x
      simp only [mem_neighborUnion, Function.comp_apply, u]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hk_eq.symm i, hi⟩,
        fun ⟨j, hj⟩ ↦ ⟨Fin.cast hk_eq j, by simpa using hj⟩⟩
    have hdisj : Disjoint S (neighborUnion G u' ∩ T) := by
      rw [Finset.disjoint_left]
      intro w hwS hwT
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwT).2).2 hwS
    have hsub : S ∪ (neighborUnion G u' ∩ T) ⊆ neighborUnion G (Fin.cons u₀ u') := by
      rw [neighborUnion_cons]
      exact Finset.union_subset Finset.subset_union_left
        (Finset.inter_subset_left.trans Finset.subset_union_right)
    have hcard_ge :
        (S.card : ℝ) + (#(neighborUnion G u' ∩ T) : ℝ) ≤ (#(neighborUnion G u) : ℝ) := by
      rw [hcard_u]
      exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)
    have hS_real : (S.card : ℝ) = s * n := by
      rw [hS_card]
      exact (div_mul_cancel₀ _ hn_pos.ne').symm
    have hF_le : pachF k c s * n ≤ (#(neighborUnion G u) : ℝ) := by
      calc pachF k c s * n
          = s * n + (pachConcaveFn k s / s) * ((c - s ^ 2) * n) := by
              rw [pachF_def, pachConcaveFn_def]; ring
        _ ≤ (S.card : ℝ) + (#(neighborUnion G u' ∩ T) : ℝ) := by
            rw [hS_real]; exact add_le_add_right hu'_ge _
        _ ≤ (#(neighborUnion G u) : ℝ) := hcard_ge
    have hlem2 := pachF_ge_min_pachG_sqrt hk2 hc_pos hc_lt1 hsc hs_lt_sqrt.le
    calc min ((1 - (1 - c) ^ k) * n) (Real.sqrt c * n)
        = min (pachG k c) (Real.sqrt c) * n := by
            rw [min_mul_of_nonneg _ _ hn_pos.le, pachG_def]
      _ ≤ pachF k c s * n := mul_le_mul_of_nonneg_right hlem2 hn_pos.le
      _ ≤ (#(neighborUnion G u) : ℝ) := hF_le

private lemma averageDegree_eq_mul_card_bounds [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : ℝ} (havg : G.averageDegree = c * (Fintype.card V : ℝ)) :
    0 ≤ c ∧ c < 1 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h0 : 0 ≤ c := by
    have hnn : 0 ≤ G.averageDegree := G.averageDegree_nonneg
    rw [havg] at hnn
    exact nonneg_of_mul_nonneg_left hnn hn_pos
  have h1 : c < 1 := by
    have hlt := averageDegree_lt_card G
    rw [havg] at hlt
    nlinarith
  exact ⟨h0, h1⟩

/-- Main neighborhood-coverage theorem: for `2 ≤ k` and a nonempty finite simple graph `G` on `n`
vertices with average degree `c * n` (automatically implying `0 ≤ c < 1`), there exist `k` vertices
`u₀, ..., u_{k-1}` whose neighborhoods cover at least `min ((1 - (1 - c) ^ k) * n) (√c * n)`
vertices. -/
theorem exists_neighborUnion_ge [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (havg : G.averageDegree = c * (Fintype.card V : ℝ)) :
    ∃ u : Fin k → V,
      min ((1 - (1 - c) ^ k) * (Fintype.card V : ℝ))
          (Real.sqrt c * (Fintype.card V : ℝ)) ≤
        (#(neighborUnion G u) : ℝ) :=
  exists_neighborUnion_ge_of_le_averageDegree G (by omega)
    (averageDegree_eq_mul_card_bounds G havg).1 havg.symm.le

/-- Trivial `k = 1` boundary case: for any nonempty finite simple graph `G` with average degree
`c * n`, a single vertex covers at least `min ((1 - (1 - c) ^ 1) * n) (√c * n)` vertices. -/
theorem exists_neighborUnion_ge_one [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : ℝ} (havg : G.averageDegree = c * (Fintype.card V : ℝ)) :
    ∃ u : Fin 1 → V,
      min ((1 - (1 - c) ^ 1) * (Fintype.card V : ℝ))
          (Real.sqrt c * (Fintype.card V : ℝ)) ≤
        (#(neighborUnion G u) : ℝ) :=
  exists_neighborUnion_ge_of_le_averageDegree G le_rfl
    (averageDegree_eq_mul_card_bounds G havg).1 havg.symm.le

/-- Trivial `c = 0` boundary case: for any `k ≥ 1` and nonempty finite simple graph `G`, the
coverage bound at `c = 0` holds unconditionally. -/
theorem exists_neighborUnion_ge_zero [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ u : Fin k → V,
      min ((1 - (1 - (0 : ℝ)) ^ k) * (Fintype.card V : ℝ))
          (Real.sqrt 0 * (Fintype.card V : ℝ)) ≤
        (#(neighborUnion G u) : ℝ) := by
  classical
  exact exists_neighborUnion_ge_of_le_averageDegree G hk le_rfl
    (by simpa using G.averageDegree_nonneg)

/-- Lower bound on `maxNeighborUnionCard G k` under `c * n ≤ G.averageDegree` for `k ≥ 1` and
`0 ≤ c`. -/
theorem le_maxNeighborUnionCard_of_le_averageDegree [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc0 : 0 ≤ c)
    (havg : c * (Fintype.card V : ℝ) ≤ G.averageDegree) :
    min ((1 - (1 - c) ^ k) * (Fintype.card V : ℝ))
        (Real.sqrt c * (Fintype.card V : ℝ)) ≤
      (maxNeighborUnionCard G k : ℝ) := by
  obtain ⟨u, hu⟩ := exists_neighborUnion_ge_of_le_averageDegree G hk hc0 havg
  exact hu.trans (Nat.cast_le.mpr (card_neighborUnion_le_maxNeighborUnionCard G u))

private lemma one_sub_one_sub_pow_le {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 - (1 - c)) ^ k ≤ 1 - (1 - c) ^ k := by
  have h1c0 : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have h1c1 : 1 - c ≤ 1 := by linarith
  have hk_ne : k ≠ 0 := by omega
  have hpow1 : c ^ k ≤ c := pow_le_of_le_one hc0 hc1 hk_ne
  have hpow2 : (1 - c) ^ k ≤ 1 - c := pow_le_of_le_one h1c0 h1c1 hk_ne
  calc (1 - (1 - c)) ^ k = c ^ k := by ring
    _ ≤ 1 - (1 - c) ^ k := by linarith

/-- Corollary with the weaker parenthesization `(1 - (1 - c)) ^ k * n = c ^ k * n`, implied by
`exists_neighborUnion_ge` since `c ^ k ≤ 1 - (1 - c) ^ k` on `[0, 1]` for `k ≥ 1`. -/
theorem exists_neighborUnion_ge_literal_main [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (havg : G.averageDegree = c * (Fintype.card V : ℝ)) :
    ∃ u : Fin k → V,
      min ((1 - (1 - c)) ^ k * (Fintype.card V : ℝ))
          (Real.sqrt c * (Fintype.card V : ℝ)) ≤
        (#(neighborUnion G u) : ℝ) := by
  obtain ⟨hc0, hc1⟩ := averageDegree_eq_mul_card_bounds G havg
  obtain ⟨u, hu⟩ := exists_neighborUnion_ge G hk havg
  refine ⟨u, le_trans ?_ hu⟩
  exact min_le_min_right _
    (mul_le_mul_of_nonneg_right (one_sub_one_sub_pow_le (by omega) hc0 hc1.le) (Nat.cast_nonneg _))

end MainTheorem

end Papers.arxiv_2604_27639
