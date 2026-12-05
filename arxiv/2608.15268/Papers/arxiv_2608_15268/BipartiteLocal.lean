module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Vu, "V-numbers of symbolic powers of
   cover ideals of graphs", arXiv:2608.15268, https://arxiv.org/abs/2608.15268. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2608_15268.Criterion

/-!
# Local V-Numbers of Bipartite Graphs, Paths, and Even Cycles

This module formalizes Section 2.3 of `vNumberSymbolic.tex` (`arXiv:2608.15268`): the bipartite
almost-cover decomposition (`lem_decomp1`), the linearity theorem for local $v$-numbers of symbolic
powers of cover ideals of bipartite graphs (`thm_local_bipartite`), the general graph formulas for
$v_P(J(G))$ (`lem_v_1`) and $\gamma_{1,P}(G)$ (`lem_gamma_1`), and the resulting global
$v$-number formulas for path graphs $P_n$ ($n \ge 2$) and even cycles $C_{2m}$ ($m \ge 2$).

## Main declarations

* `Papers.«arxiv-2608.15268».exists_isTCover_isPAlmostCover_of_isBipartite`,
  `Papers.«arxiv-2608.15268».exists_isPTightCover_isPAlmostCover_of_isBipartite`:
  bipartite $P$-almost $(t+1)$-cover decomposition (`lem_decomp1`).
* `Papers.«arxiv-2608.15268».localVNumber_coverIdeal_minimalSymbolicPow_of_isBipartite`:
  exact linearity $v_P(J(G)^{(t)}) = v_P(J(G)) + (t - 1)\gamma_{1,P}(G)$ for bipartite graphs
  (`thm_local_bipartite`).
* `Papers.«arxiv-2608.15268».two_add_ncard_inter_neighborSet_le`,
  `Papers.«arxiv-2608.15268».localVNumber_coverIdeal_eq_ncard_add_vertexCoverNum`,
  `Papers.«arxiv-2608.15268».localVNumber_coverIdeal_eq_degree_add_vertexCoverNum`:
  formula for $v_P(J(G))$ (`lem_v_1`).
* `Papers.«arxiv-2608.15268».gamma_one_eq_min_ncard_add_vertexCoverNum`,
  `Papers.«arxiv-2608.15268».gamma_one_eq_min_degree_add_vertexCoverNum`:
  formula for $\gamma_{1,P}(G)$ (`lem_gamma_1`).
* `Papers.«arxiv-2608.15268».isBipartite_pathGraph`,
  `Papers.«arxiv-2608.15268».vertexCoverNum_pathGraph`,
  `Papers.«arxiv-2608.15268».vNumber_minimalSymbolicPow_coverIdeal_pathGraph`:
  bipartiteness, vertex cover number, and global $v$-numbers of path graphs.
* `Papers.«arxiv-2608.15268».isBipartite_even_cycleGraph`,
  `Papers.«arxiv-2608.15268».vNumber_minimalSymbolicPow_coverIdeal_even_cycleGraph`:
  bipartiteness and global $v$-numbers of even cycle graphs.

## Source correspondence

* `vNumberSymbolic.tex:291-322` (Lemma `lem_decomp1`):
  `exists_isTCover_isPAlmostCover_of_isBipartite`,
  `exists_isPTightCover_isPAlmostCover_of_isBipartite`.
* `vNumberSymbolic.tex:150-153, 324-331` (Theorem `thm_local_bipartite`):
  `localVNumber_coverIdeal_minimalSymbolicPow_of_isBipartite`.
* `vNumberSymbolic.tex:335-344` (Lemma `lem_v_1`):
  `two_add_ncard_inter_neighborSet_le`,
  `localVNumber_coverIdeal_eq_ncard_add_vertexCoverNum`,
  `localVNumber_coverIdeal_eq_degree_add_vertexCoverNum`.
* `vNumberSymbolic.tex:346-357` (Lemma `lem_gamma_1`):
  `gamma_one_eq_min_ncard_add_vertexCoverNum`,
  `gamma_one_eq_min_degree_add_vertexCoverNum`.
* `vNumberSymbolic.tex:359-385` (Path Graph Corollary):
  `isBipartite_pathGraph`, `vertexCoverNum_pathGraph`,
  `vNumber_minimalSymbolicPow_coverIdeal_pathGraph`.
* `vNumberSymbolic.tex:387-400` (Even Cycle Corollary):
  `isBipartite_even_cycleGraph`,
  `vNumber_minimalSymbolicPow_coverIdeal_even_cycleGraph`.
-/

public section

namespace Papers.arxiv_2608_15268

/-! ### 1. Bipartite almost-cover decomposition (Lemma `lem_decomp1`) -/

section BipartiteDecomp

private lemma exists_isTCover_isPAlmostCover_of_isBipartiteWith {V : Type*} {G : SimpleGraph V}
    {U W : Set V} (hUW : G.IsBipartiteWith U W) {i j : V} (hiU : i ∈ U) (hjW : j ∈ W)
    {t : ℕ} (ht : 1 ≤ t) {c : V → ℕ} (hc : IsPAlmostCover G i j (t + 1) c) :
    ∃ a b : V → ℕ, IsTCover G 1 b ∧ IsPAlmostCover G i j t a ∧ c = a + b := by
  classical
  rw [isPAlmostCover_iff] at hc
  let r : ℕ := if c i = 0 then t + 1 else 1
  have hr_ge : 1 ≤ r := by
    dsimp [r]
    split_ifs <;> omega
  have hr_le : r ≤ t + 1 := by
    dsimp [r]
    split_ifs <;> omega
  have hr_ne : r ≠ c i + 1 := by
    dsimp [r]
    split_ifs with h0
    · omega
    · omega
  let b : V → ℕ := fun v ↦
    if v ∈ U then (if r ≤ c v then 1 else 0)
    else if v ∈ W then (if t + 2 - r ≤ c v then 1 else 0)
    else 0
  let a : V → ℕ := fun v ↦ c v - b v
  have hj_notU : j ∉ U := Set.disjoint_right.mp hUW.disjoint hjW
  have hble : ∀ v : V, b v ≤ c v := by
    intro v
    dsimp [b]
    split_ifs <;> omega
  have hbi_eq : b i = if r ≤ c i then 1 else 0 := by simp [b, hiU]
  have hbj_eq : b j = if t + 2 - r ≤ c j then 1 else 0 := by simp [b, hj_notU, hjW]
  have hbij : b i + b j = 1 := by
    have hcij : c i + c j = t := by
      have := hc.1
      omega
    rw [hbi_eq, hbj_eq]
    split_ifs with h1 h2 <;> omega
  have hb_side : ∀ {u v : V}, G.Adj u v → u ∈ U → v ∈ W → 1 ≤ b u + b v := by
    intro u v hadj huU hvW
    have hv_notU : v ∉ U := Set.disjoint_right.mp hUW.disjoint hvW
    by_contra! hzero
    have hbu0 : b u = 0 := by omega
    have hbv0 : b v = 0 := by omega
    have hcu : c u ≤ r - 1 := by
      simp only [b, huU, ↓reduceIte] at hbu0
      split_ifs at hbu0 with hle
      omega
    have hcv : c v ≤ t + 1 - r := by
      simp only [b, hv_notU, ↓reduceIte, hvW] at hbv0
      split_ifs at hbv0 with hle
      omega
    by_cases hpair : s(u, v) = s(i, j)
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := hc.1
        dsimp [r] at hcu hcv
        split_ifs at hcu hcv <;> omega
      · exact absurd hjW (Set.disjoint_left.mp hUW.disjoint huU)
    · have hge := hc.2 hadj hpair
      omega
  have hb_cov : IsTCover G 1 b := by
    rw [isTCover_iff]
    intro u v hadj
    rcases hUW.mem_of_adj hadj with ⟨huU, hvW⟩ | ⟨huW, hvU⟩
    · exact hb_side hadj huU hvW
    · rw [add_comm]
      exact hb_side hadj.symm hvU huW
  have ha_side : ∀ {u v : V}, G.Adj u v → s(u, v) ≠ s(i, j) → u ∈ U → v ∈ W → t ≤ a u + a v := by
    intro u v hadj hne huU hvW
    have hv_notU : v ∉ U := Set.disjoint_right.mp hUW.disjoint hvW
    have hge := hc.2 hadj hne
    have hbu_le := hble u
    have hbv_le := hble v
    have hbu_le1 : b u ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have hbv_le1 : b v ≤ 1 := by dsimp [b]; split_ifs <;> omega
    by_cases hboth : b u + b v = 2
    · have hbu1 : b u = 1 := by omega
      have hbv1 : b v = 1 := by omega
      have hcu : r ≤ c u := by
        simp only [b, huU, ↓reduceIte] at hbu1
        split_ifs at hbu1 with hle
        exact hle
      have hcv : t + 2 - r ≤ c v := by
        simp only [b, hv_notU, ↓reduceIte, hvW] at hbv1
        split_ifs at hbv1 with hle
        exact hle
      dsimp [a]
      omega
    · have hle1 : b u + b v ≤ 1 := by omega
      dsimp [a]
      omega
  refine ⟨a, b, hb_cov, isPAlmostCover_iff.mpr ⟨?_, fun u v hadj hne ↦ ?_⟩, ?_⟩
  · dsimp [a]
    have hbi_le := hble i
    have hbj_le := hble j
    have hcij := hc.1
    omega
  · rcases hUW.mem_of_adj hadj with ⟨huU, hvW⟩ | ⟨huW, hvU⟩
    · exact ha_side hadj hne huU hvW
    · rw [add_comm]
      exact ha_side hadj.symm (by simpa [Sym2.eq_swap] using hne) hvU huW
  · ext v
    dsimp [a]
    have hv := hble v
    omega

/-- **Lemma `lem_decomp1` (`vNumberSymbolic.tex:291-293`)**.
For a bipartite graph `G`, an edge `G.Adj i j`, and `t ≥ 1`, every $P$-almost `(t + 1)`-cover `c`
decomposes as `c = a + b` where `b` is a `1`-cover and `a` is a $P$-almost `t`-cover. -/
theorem exists_isTCover_isPAlmostCover_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.IsBipartite) {i j : V} (hij : G.Adj i j) {t : ℕ} (ht : 1 ≤ t) {c : V → ℕ}
    (hc : IsPAlmostCover G i j (t + 1) c) :
    ∃ a b : V → ℕ, IsTCover G 1 b ∧ IsPAlmostCover G i j t a ∧ c = a + b := by
  obtain ⟨U, W, hUW⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hG
  rcases hUW.mem_of_adj hij with ⟨hiU, hjW⟩ | ⟨hiW, hjU⟩
  · exact exists_isTCover_isPAlmostCover_of_isBipartiteWith hUW hiU hjW ht hc
  · exact exists_isTCover_isPAlmostCover_of_isBipartiteWith hUW.symm hiW hjU ht hc

/-- Strengthening of `lem_decomp1`: the `1`-cover `b` in the decomposition of a $P$-almost
`(t + 1)`-cover is automatically $P$-tight (`b i + b j = 1`). -/
theorem exists_isPTightCover_isPAlmostCover_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.IsBipartite) {i j : V} (hij : G.Adj i j) {t : ℕ} (ht : 1 ≤ t) {c : V → ℕ}
    (hc : IsPAlmostCover G i j (t + 1) c) :
    ∃ a b : V → ℕ, IsPTightCover G i j 1 b ∧ IsPAlmostCover G i j t a ∧ c = a + b := by
  obtain ⟨a, b, hb, ha, hsum⟩ :=
    exists_isTCover_isPAlmostCover_of_isBipartite hG hij ht hc
  refine ⟨a, b, isPTightCover_iff.mpr ⟨hb, ?_⟩, ha, hsum⟩
  have h1 := (isPAlmostCover_iff.mp hc).1
  have h2 := (isPAlmostCover_iff.mp ha).1
  have hbi : c i = a i + b i := congrFun hsum i
  have hbj : c j = a j + b j := congrFun hsum j
  omega

end BipartiteDecomp

/-! ### 2. Linearity of bipartite local v-numbers (Theorem `thm_local_bipartite`) -/

section LocalBipartite

private lemma localVNumber_coverIdeal_minimalSymbolicPow_succ_of_isBipartite {V k : Type*}
    [Field k] [Fintype V] {G : SimpleGraph V} (hG : G.IsBipartite) {i j : V} (hij : G.Adj i j)
    {t : ℕ} (ht : 1 ≤ t) :
    localVNumber ((G.coverIdeal k).minimalSymbolicPow (t + 1))
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) =
      localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) + (gamma 1 G i j : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, hasum⟩ := exists_isPAlmostCover_sum_eq_localVNumber (k := k) G hij ht
    obtain ⟨b, hb, hbsum⟩ := exists_isPTightCover_sum_eq_gamma (G := G) hij.ne 1
    have hab := ha.add_isPTightCover ht hb
    have hle := localVNumber_coverIdeal_symbolicPow_le_of_isPAlmostCover (k := k) G hij
      (by omega : 1 ≤ t + 1) hab
    have hsum_eq : (∑ v : V, (a + b) v) = (∑ v : V, a v) + (∑ v : V, b v) := by
      simp [Pi.add_apply, Finset.sum_add_distrib]
    rw [hsum_eq, Nat.cast_add, hasum, hbsum] at hle
    exact hle
  · obtain ⟨c, hc, hcsum⟩ :=
      exists_isPAlmostCover_sum_eq_localVNumber (k := k) G hij (by omega : 1 ≤ t + 1)
    obtain ⟨a, b, hb, ha, hcab⟩ :=
      exists_isPTightCover_isPAlmostCover_of_isBipartite hG hij ht hc
    have hla := localVNumber_coverIdeal_symbolicPow_le_of_isPAlmostCover (k := k) G hij ht ha
    have hgb : (gamma 1 G i j : ℕ∞) ≤ ((∑ v : V, b v : ℕ) : ℕ∞) :=
      Nat.cast_le.mpr (gamma_le_of_isPTightCover hb)
    have hsum_eq : (∑ v : V, c v) = (∑ v : V, a v) + (∑ v : V, b v) := by
      rw [hcab]
      simp [Pi.add_apply, Finset.sum_add_distrib]
    calc
      localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
            (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) + (gamma 1 G i j : ℕ∞)
          ≤ ((∑ v : V, a v : ℕ) : ℕ∞) + ((∑ v : V, b v : ℕ) : ℕ∞) := add_le_add hla hgb
      _ = ((∑ v : V, c v : ℕ) : ℕ∞) := by rw [← Nat.cast_add, ← hsum_eq]
      _ = localVNumber ((G.coverIdeal k).minimalSymbolicPow (t + 1))
            (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) := hcsum

/-- **Theorem `thm_local_bipartite` (`vNumberSymbolic.tex:150-153, 324-331`)**.
For a bipartite simple graph `G` on a finite vertex type `V`, an edge `G.Adj i j`, and `t ≥ 1`,
the local $v$-number of the `t`-th symbolic power `(G.coverIdeal k).minimalSymbolicPow t` at the
edge prime `coordVarIdeal k {i, j}` is `localVNumber (G.coverIdeal k) (coordVarIdeal k {i, j}) +
(t - 1) * gamma 1 G i j`. -/
theorem localVNumber_coverIdeal_minimalSymbolicPow_of_isBipartite {V k : Type*} [Field k]
    [Fintype V] {G : SimpleGraph V} (hG : G.IsBipartite) {i j : V} (hij : G.Adj i j)
    {t : ℕ} (ht : 1 ≤ t) :
    localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) =
      localVNumber (G.coverIdeal k) (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) +
        (((t - 1) * gamma 1 G i j : ℕ) : ℕ∞) := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [minimalSymbolicPow_one_coverIdeal, Nat.sub_self, zero_mul, Nat.cast_zero, add_zero]
  | succ t ht ih =>
    rw [localVNumber_coverIdeal_minimalSymbolicPow_succ_of_isBipartite hG hij ht, ih]
    have hsub : t + 1 - 1 = (t - 1) + 1 := by omega
    rw [hsub, add_mul, one_mul, Nat.cast_add, add_assoc]

end LocalBipartite

/-! ### 3. Formulas for v_P(J(G)) and gamma_{1, P}(G) (Lemmas `lem_v_1` and `lem_gamma_1`) -/

section BaseFormulas

private lemma setClosedNeighborSet_pair_eq_union {V : Type*} {G : SimpleGraph V} {i j : V}
    (hij : G.Adj i j) :
    G.setClosedNeighborSet ({i, j} : Set V) = G.neighborSet i ∪ G.neighborSet j := by
  ext u
  simp only [SimpleGraph.mem_setClosedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_union, SimpleGraph.mem_neighborSet]
  constructor
  · rintro ((rfl | rfl) | ⟨v, (rfl | rfl), hadj⟩)
    · exact Or.inr hij.symm
    · exact Or.inl hij
    · exact Or.inl hadj
    · exact Or.inr hadj
  · rintro (hadj | hadj)
    · exact Or.inr ⟨i, Or.inl rfl, hadj⟩
    · exact Or.inr ⟨j, Or.inr rfl, hadj⟩

private lemma pair_subset_union_neighborSet {V : Type*} {G : SimpleGraph V} {i j : V}
    (hij : G.Adj i j) :
    ({i, j} : Set V) ⊆ G.neighborSet i ∪ G.neighborSet j := by
  intro u hu
  rcases hu with rfl | rfl
  · exact Or.inr hij.symm
  · exact Or.inl hij

/-- Non-truncation bound for `lem_v_1`: for any edge `G.Adj i j` of a finite graph `G`,
`2 + (G.neighborSet i ∩ G.neighborSet j).ncard ≤ (G.neighborSet i).ncard + (G.neighborSet j).ncard`.
-/
theorem two_add_ncard_inter_neighborSet_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {i j : V} (hij : G.Adj i j) :
    2 + (G.neighborSet i ∩ G.neighborSet j).ncard ≤
      (G.neighborSet i).ncard + (G.neighborSet j).ncard := by
  have hunion := Set.ncard_union_add_ncard_inter (G.neighborSet i) (G.neighborSet j)
    (Set.toFinite _) (Set.toFinite _)
  have hsub := Set.ncard_le_ncard (pair_subset_union_neighborSet hij) (Set.toFinite _)
  rw [Set.ncard_pair hij.ne] at hsub
  omega

private lemma sum_ite_mem_eq_ncard {V : Type*} [Fintype V] (S : Set V) :
    (∑ v : V, let _ := Classical.dec (v ∈ S); if v ∈ S then (1 : ℕ) else 0) = S.ncard := by
  classical
  have hcard : (∑ v : V, if v ∈ S then (1 : ℕ) else 0) = (Finset.univ.filter (· ∈ S)).card := by
    simp [Finset.sum_boole]
  rw [hcard, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

private lemma ncard_compl_set_add_vertexCover_le {V : Type*} [Fintype V]
    {S T : Set V} (hST : S ⊆ T) {a : V → ℕ} (haS : ∀ v ∈ S, 1 ≤ a v)
    {C : Set (Tᶜ : Set V)} (hC : ∀ x ∈ C, 1 ≤ a x.1) :
    S.ncard + C.ncard ≤ ∑ v : V, a v := by
  classical
  let C' : Set V := Subtype.val '' C
  have hC'_ncard : C'.ncard = C.ncard := Set.ncard_image_of_injective C Subtype.val_injective
  have hdisj : Disjoint S C' := by
    rw [Set.disjoint_left]
    rintro v hvS ⟨x, _, rfl⟩
    exact x.2 (hST hvS)
  have hunion : (S ∪ C').ncard = S.ncard + C.ncard := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hC'_ncard]
  have hle_sum : (S ∪ C').ncard ≤ ∑ v : V, a v := by
    rw [← sum_ite_mem_eq_ncard (S ∪ C')]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs with hv
    · rcases hv with hvS | ⟨x, hxC, rfl⟩
      · exact haS v hvS
      · exact hC x hxC
    · exact Nat.zero_le _
  omega

/-- **Lemma `lem_v_1` (`vNumberSymbolic.tex:335-340`)** (cardinality form without `DecidableRel`):
for any finite graph `G` and edge `G.Adj i j`, `localVNumber (G.coverIdeal k) (coordVarIdeal k
{i, j})` equals `(G.neighborSet i).ncard + (G.neighborSet j).ncard - 2 - (G.neighborSet i ∩
G.neighborSet j).ncard` plus `(G.induce (G.setClosedNeighborSet {i, j})ᶜ).vertexCoverNum`. -/
theorem localVNumber_coverIdeal_eq_ncard_add_vertexCoverNum {V k : Type*} [Field k] [Finite V]
    {G : SimpleGraph V} {i j : V} (hij : G.Adj i j) :
    localVNumber (G.coverIdeal k) (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) =
      (((G.neighborSet i).ncard + (G.neighborSet j).ncard - 2 -
        (G.neighborSet i ∩ G.neighborSet j).ncard : ℕ) : ℕ∞) +
        (G.induce (G.setClosedNeighborSet ({i, j} : Set V))ᶜ).vertexCoverNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let T : Set V := G.setClosedNeighborSet ({i, j} : Set V)
  let S₁ : Set V := T \ {i, j}
  have hT_eq : T = G.neighborSet i ∪ G.neighborSet j := setClosedNeighborSet_pair_eq_union hij
  have hS₁_ncard : S₁.ncard = (G.neighborSet i).ncard + (G.neighborSet j).ncard - 2 -
      (G.neighborSet i ∩ G.neighborSet j).ncard := by
    have hunion := Set.ncard_union_add_ncard_inter (G.neighborSet i) (G.neighborSet j)
      (Set.toFinite _) (Set.toFinite _)
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset (hT_eq ▸ pair_subset_union_neighborSet hij)
      (Set.toFinite T)
    rw [Set.ncard_pair hij.ne, hT_eq] at hdiff
    have hsum : (T \ {i, j}).ncard + (2 + (G.neighborSet i ∩ G.neighborSet j).ncard) =
        (G.neighborSet i).ncard + (G.neighborSet j).ncard := by
      rw [← add_assoc, hT_eq, hdiff, hunion]
    change (T \ {i, j}).ncard = _
    rw [Nat.sub_sub]
    exact eq_tsub_of_add_eq hsum
  rw [← hS₁_ncard, ← minimalSymbolicPow_one_coverIdeal G]
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC_card, hC_vc⟩ := (G.induce (Tᶜ : Set V)).vertexCoverNum_exists
    have hC_nat : C.encard = (C.ncard : ℕ∞) := (Set.toFinite C).cast_ncard_eq.symm
    let C' : Set V := Subtype.val '' C
    let a : V → ℕ := fun v ↦ if v ∈ S₁ ∨ v ∈ C' then 1 else 0
    have ha_cov : IsPAlmostCover G i j 1 a := by
      refine isPAlmostCover_iff.mpr ⟨?_, fun u v hadj hne ↦ ?_⟩
      · have hiT : i ∈ T := by simp [T]
        have hjT : j ∈ T := by simp [T]
        have hi_notS₁ : i ∉ S₁ := fun h ↦ h.2 (Set.mem_insert i {j})
        have hj_notS₁ : j ∉ S₁ := fun h ↦ h.2 (Set.mem_insert_of_mem i rfl)
        have hi_notC' : i ∉ C' := fun ⟨x, _, hx⟩ ↦ x.2 (hx ▸ hiT)
        have hj_notC' : j ∉ C' := fun ⟨x, _, hx⟩ ↦ x.2 (hx ▸ hjT)
        simp [a, hi_notS₁, hj_notS₁, hi_notC', hj_notC']
      · by_cases hu_pair : u ∈ ({i, j} : Set V)
        · have hvT : v ∈ T :=
            (SimpleGraph.mem_setClosedNeighborSet G {i, j} v).mpr (Or.inr ⟨u, hu_pair, hadj⟩)
          have hvS₁ : v ∈ S₁ := by
            refine ⟨hvT, fun hv_pair ↦ hne ?_⟩
            rcases hu_pair with rfl | rfl <;> rcases hv_pair with rfl | rfl
            · exact (hadj.ne rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hadj.ne rfl).elim
          have hav : a v = 1 := by simp [a, hvS₁]
          omega
        · by_cases hv_pair : v ∈ ({i, j} : Set V)
          · have huT : u ∈ T :=
              (SimpleGraph.mem_setClosedNeighborSet G {i, j} u).mpr
                (Or.inr ⟨v, hv_pair, hadj.symm⟩)
            have huS₁ : u ∈ S₁ := ⟨huT, hu_pair⟩
            have hau : a u = 1 := by simp [a, huS₁]
            omega
          · by_cases huT : u ∈ T
            · have huS₁ : u ∈ S₁ := ⟨huT, hu_pair⟩
              have hau : a u = 1 := by simp [a, huS₁]
              omega
            · by_cases hvT : v ∈ T
              · have hvS₁ : v ∈ S₁ := ⟨hvT, hv_pair⟩
                have hav : a v = 1 := by simp [a, hvS₁]
                omega
              · have hadj' : (G.induce (Tᶜ : Set V)).Adj ⟨u, huT⟩ ⟨v, hvT⟩ := hadj
                rcases hC_vc hadj' with huC | hvC
                · have huC' : u ∈ C' := ⟨⟨u, huT⟩, huC, rfl⟩
                  have hau : a u = 1 := by simp [a, huC']
                  omega
                · have hvC' : v ∈ C' := ⟨⟨v, hvT⟩, hvC, rfl⟩
                  have hav : a v = 1 := by simp [a, hvC']
                  omega
    have hdisj : Disjoint S₁ C' := by
      rw [Set.disjoint_left]
      rintro v hvS₁ ⟨x, _, rfl⟩
      exact x.2 hvS₁.1
    have hsum_a : (∑ v : V, a v) = S₁.ncard + C.ncard := by
      have h1 : (∑ v : V, a v) = (S₁ ∪ C').ncard := by
        simpa [a] using sum_ite_mem_eq_ncard (S₁ ∪ C')
      rw [h1, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective C Subtype.val_injective]
    have hle := localVNumber_coverIdeal_symbolicPow_le_of_isPAlmostCover (k := k) G hij
      (le_refl 1) ha_cov
    rw [hsum_a, Nat.cast_add, ← hC_nat, hC_card] at hle
    exact hle
  · obtain ⟨a, ha, hasum⟩ := exists_isPAlmostCover_sum_eq_localVNumber (k := k) G hij (le_refl 1)
    rw [← hasum]
    rw [isPAlmostCover_iff] at ha
    have hai : a i = 0 := by have := ha.1; omega
    have haj : a j = 0 := by have := ha.1; omega
    have haS₁ : ∀ v ∈ S₁, 1 ≤ a v := by
      intro v hv
      have hv_ne_i : v ≠ i := fun h ↦ hv.2 (Or.inl h)
      have hv_ne_j : v ≠ j := fun h ↦ hv.2 (Or.inr h)
      have hvT : v ∈ G.neighborSet i ∪ G.neighborSet j := hT_eq ▸ hv.1
      rcases hvT with hvi | hvj
      · have hne : s(i, v) ≠ s(i, j) := by
          intro hpair
          rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact hv_ne_j rfl
          · exact hij.ne h1
        have hge := ha.2 hvi hne
        omega
      · have hne : s(j, v) ≠ s(i, j) := by
          intro hpair
          rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact hij.ne h1.symm
          · exact hv_ne_i rfl
        have hge := ha.2 hvj hne
        omega
    let C : Set (Tᶜ : Set V) := { x : (Tᶜ : Set V) | 1 ≤ a x.1 }
    have hC_vc : (G.induce (Tᶜ : Set V)).IsVertexCover C := by
      intro x y hadj
      change G.Adj x.1 y.1 at hadj
      have hx_pair : x.1 ∉ ({i, j} : Set V) := by
        have hiT : i ∈ T := (SimpleGraph.mem_setClosedNeighborSet G {i, j} i).mpr
          (Or.inl (Set.mem_insert i {j}))
        have hjT : j ∈ T := (SimpleGraph.mem_setClosedNeighborSet G {i, j} j).mpr
          (Or.inl (Set.mem_insert_of_mem i rfl))
        intro hxmem
        rcases Set.mem_insert_iff.mp hxmem with hxi | hxj
        · exact x.2 (by rw [hxi]; exact hiT)
        · rw [Set.mem_singleton_iff] at hxj
          exact x.2 (by rw [hxj]; exact hjT)
      have hne : s(x.1, y.1) ≠ s(i, j) := by
        intro hpair
        rcases Sym2.eq_iff.mp hpair with ⟨hxi, _⟩ | ⟨hxj, _⟩
        · exact hx_pair (Or.inl hxi)
        · exact hx_pair (Set.mem_insert_of_mem i hxj)
      have hge := ha.2 hadj hne
      change 1 ≤ a x.1 ∨ 1 ≤ a y.1
      omega
    have hC_nat : C.encard = (C.ncard : ℕ∞) := (Set.toFinite C).cast_ncard_eq.symm
    have hvc_le : (G.induce (Tᶜ : Set V)).vertexCoverNum ≤ (C.ncard : ℕ∞) := by
      rw [← hC_nat]
      exact hC_vc.vertexCoverNum_le
    have hsum_ge : S₁.ncard + C.ncard ≤ ∑ v : V, a v :=
      ncard_compl_set_add_vertexCover_le Set.sdiff_subset haS₁ fun x hx ↦ hx
    exact (add_le_add_right hvc_le (S₁.ncard : ℕ∞)).trans
      (by rw [← Nat.cast_add]; exact Nat.cast_le.mpr hsum_ge)

/-- **Lemma `lem_v_1` (`vNumberSymbolic.tex:335-340`)** (degree form with `[DecidableRel G.Adj]`):
for any finite decidable graph `G` and edge `G.Adj i j`, `localVNumber (G.coverIdeal k)
(coordVarIdeal k {i, j})` equals `G.degree i + G.degree j - 2 - (G.neighborSet i ∩
G.neighborSet j).ncard` plus `(G.induce (G.setClosedNeighborSet {i, j})ᶜ).vertexCoverNum`. -/
theorem localVNumber_coverIdeal_eq_degree_add_vertexCoverNum {V k : Type*} [Field k] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {i j : V} (hij : G.Adj i j) :
    localVNumber (G.coverIdeal k) (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) =
      ((G.degree i + G.degree j - 2 - (G.neighborSet i ∩ G.neighborSet j).ncard : ℕ) : ℕ∞) +
        (G.induce (G.setClosedNeighborSet ({i, j} : Set V))ᶜ).vertexCoverNum := by
  simpa only [SimpleGraph.ncard_neighborSet] using
    localVNumber_coverIdeal_eq_ncard_add_vertexCoverNum (k := k) hij

private lemma sInf_isTCover_zero_one_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {i j : V}
    (hij : G.Adj i j) :
    ((sInf { s : ℕ | ∃ b : V → ℕ,
        IsTCover G 1 b ∧ b i = 0 ∧ b j = 1 ∧ (∑ v : V, b v) = s } : ℕ) : ℕ∞) =
      ((G.neighborSet i).ncard : ℕ∞) + (G.induce (G.closedNeighborSet i)ᶜ).vertexCoverNum := by
  classical
  let S : Set ℕ := { s : ℕ | ∃ b : V → ℕ,
    IsTCover G 1 b ∧ b i = 0 ∧ b j = 1 ∧ (∑ v : V, b v) = s }
  have hS_ne : S.Nonempty := by
    let b₀ : V → ℕ := fun v ↦ if v = i then 0 else 1
    refine ⟨∑ v : V, b₀ v, b₀, ?_, by simp [b₀], by simp [b₀, hij.ne.symm], rfl⟩
    rw [isTCover_iff]
    intro u v hadj
    by_cases hu : u = i
    · subst hu
      simp [b₀, hadj.ne.symm]
    · simp [b₀, hu]
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC_card, hC_vc⟩ :=
      (G.induce ((G.closedNeighborSet i)ᶜ : Set V)).vertexCoverNum_exists
    have hC_nat : C.encard = (C.ncard : ℕ∞) := (Set.toFinite C).cast_ncard_eq.symm
    let C' : Set V := Subtype.val '' C
    let b : V → ℕ := fun v ↦ if v ∈ G.neighborSet i ∨ v ∈ C' then 1 else 0
    have hbi : b i = 0 := by
      have hi_notC' : i ∉ C' := fun ⟨x, _, hx⟩ ↦ (hx ▸ x.2) (G.self_mem_closedNeighborSet i)
      simp [b, hi_notC']
    have hbj : b j = 1 := by
      have hjN : j ∈ G.neighborSet i := hij
      simp only [b, show j ∈ G.neighborSet i ∨ j ∈ C' from Or.inl hjN, ↓reduceIte]
    have hb_cov : IsTCover G 1 b := by
      rw [isTCover_iff]
      intro u v hadj
      by_cases huN : u ∈ G.neighborSet i
      · have hbu : b u = 1 := by
          simp only [b, show u ∈ G.neighborSet i ∨ u ∈ C' from Or.inl huN, ↓reduceIte]
        omega
      · by_cases hvN : v ∈ G.neighborSet i
        · have hbv : b v = 1 := by
            simp only [b, show v ∈ G.neighborSet i ∨ v ∈ C' from Or.inl hvN, ↓reduceIte]
          omega
        · by_cases hui : u = i
          · rw [hui] at hadj
            exact absurd hadj hvN
          · by_cases hvi : v = i
            · rw [hvi] at hadj
              exact absurd hadj.symm huN
            · have huC : u ∈ (G.closedNeighborSet i)ᶜ := by
                rw [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, not_or]
                exact ⟨hui, huN⟩
              have hvC : v ∈ (G.closedNeighborSet i)ᶜ := by
                rw [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, not_or]
                exact ⟨hvi, hvN⟩
              have hadj' : (G.induce ((G.closedNeighborSet i)ᶜ : Set V)).Adj
                  ⟨u, huC⟩ ⟨v, hvC⟩ := hadj
              rcases hC_vc hadj' with hu_mem | hv_mem
              · have huC' : u ∈ C' := ⟨⟨u, huC⟩, hu_mem, rfl⟩
                have hbu : b u = 1 := by
                  simp only [b, show u ∈ G.neighborSet i ∨ u ∈ C' from Or.inr huC', ↓reduceIte]
                omega
              · have hvC' : v ∈ C' := ⟨⟨v, hvC⟩, hv_mem, rfl⟩
                have hbv : b v = 1 := by
                  simp only [b, show v ∈ G.neighborSet i ∨ v ∈ C' from Or.inr hvC', ↓reduceIte]
                omega
    have hdisj : Disjoint (G.neighborSet i) C' := by
      rw [Set.disjoint_left]
      rintro v hvN ⟨x, _, rfl⟩
      exact x.2 (G.neighborSet_subset_closedNeighborSet i hvN)
    have hsum_b : (∑ v : V, b v) = (G.neighborSet i).ncard + C.ncard := by
      have h1 : (∑ v : V, b v) = (G.neighborSet i ∪ C').ncard := by
        simpa [b] using sum_ite_mem_eq_ncard (G.neighborSet i ∪ C')
      rw [h1, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective C Subtype.val_injective]
    have hsle : sInf S ≤ (G.neighborSet i).ncard + C.ncard := by
      rw [← hsum_b]
      exact Nat.sInf_le ⟨b, hb_cov, hbi, hbj, rfl⟩
    calc
      ((sInf S : ℕ) : ℕ∞) ≤ (((G.neighborSet i).ncard + C.ncard : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr hsle
      _ = ((G.neighborSet i).ncard : ℕ∞) + (G.induce (G.closedNeighborSet i)ᶜ).vertexCoverNum := by
        rw [Nat.cast_add, ← hC_nat, hC_card]
  · obtain ⟨b, hb_cov, hbi, _, hbsum⟩ := Nat.sInf_mem hS_ne
    rw [isTCover_iff] at hb_cov
    have hbN : ∀ u ∈ G.neighborSet i, 1 ≤ b u := by
      intro u hu
      have := hb_cov hu
      omega
    let C : Set ((G.closedNeighborSet i)ᶜ : Set V) := { x | 1 ≤ b x.1 }
    have hC_vc : (G.induce ((G.closedNeighborSet i)ᶜ : Set V)).IsVertexCover C := by
      intro x y hadj
      change G.Adj x.1 y.1 at hadj
      have := hb_cov hadj
      change 1 ≤ b x.1 ∨ 1 ≤ b y.1
      omega
    have hC_nat : C.encard = (C.ncard : ℕ∞) := (Set.toFinite C).cast_ncard_eq.symm
    have hvc_le :
        (G.induce ((G.closedNeighborSet i)ᶜ : Set V)).vertexCoverNum ≤ (C.ncard : ℕ∞) := by
      rw [← hC_nat]
      exact hC_vc.vertexCoverNum_le
    have hsum_ge : (G.neighborSet i).ncard + C.ncard ≤ ∑ v : V, b v :=
      ncard_compl_set_add_vertexCover_le (G.neighborSet_subset_closedNeighborSet i)
        (fun u hu ↦ hbN u hu) fun _ hx ↦ hx
    have hge : (G.neighborSet i).ncard + C.ncard ≤ sInf S := hbsum ▸ hsum_ge
    calc
      ((G.neighborSet i).ncard : ℕ∞) + (G.induce (G.closedNeighborSet i)ᶜ).vertexCoverNum
          ≤ ((G.neighborSet i).ncard : ℕ∞) + (C.ncard : ℕ∞) := add_le_add_right hvc_le _
      _ = (((G.neighborSet i).ncard + C.ncard : ℕ) : ℕ∞) := by rw [Nat.cast_add]
      _ ≤ ((sInf S : ℕ) : ℕ∞) := Nat.cast_le.mpr hge

/-- **Lemma `lem_gamma_1` (`vNumberSymbolic.tex:346-350`)** (cardinality form without
`DecidableRel`): for any finite graph `G` and edge `G.Adj i j`, `gamma 1 G i j` equals the
minimum of `(G.neighborSet i).ncard + (G.induce (G.closedNeighborSet i)ᶜ).vertexCoverNum` and
`(G.neighborSet j).ncard + (G.induce (G.closedNeighborSet j)ᶜ).vertexCoverNum`. -/
theorem gamma_one_eq_min_ncard_add_vertexCoverNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    {i j : V} (hij : G.Adj i j) :
    ((gamma 1 G i j : ℕ) : ℕ∞) =
      min (((G.neighborSet i).ncard : ℕ∞) +
            (G.induce (G.closedNeighborSet i)ᶜ).vertexCoverNum)
          (((G.neighborSet j).ncard : ℕ∞) +
            (G.induce (G.closedNeighborSet j)ᶜ).vertexCoverNum) := by
  classical
  let S₁ : Set ℕ := { s : ℕ | ∃ b : V → ℕ,
    IsTCover G 1 b ∧ b i = 0 ∧ b j = 1 ∧ (∑ v : V, b v) = s }
  let S₂ : Set ℕ := { s : ℕ | ∃ b : V → ℕ,
    IsTCover G 1 b ∧ b j = 0 ∧ b i = 1 ∧ (∑ v : V, b v) = s }
  have hS₁_ne : S₁.Nonempty := by
    let b₀ : V → ℕ := fun v ↦ if v = i then 0 else 1
    refine ⟨∑ v : V, b₀ v, b₀, isTCover_iff.mpr fun u v hadj ↦ ?_, by simp [b₀],
      by simp [b₀, hij.ne.symm], rfl⟩
    by_cases hu : u = i
    · subst hu; simp [b₀, hadj.ne.symm]
    · simp [b₀, hu]
  have hS₂_ne : S₂.Nonempty := by
    let b₀ : V → ℕ := fun v ↦ if v = j then 0 else 1
    refine ⟨∑ v : V, b₀ v, b₀, isTCover_iff.mpr fun u v hadj ↦ ?_, by simp [b₀],
      by simp [b₀, hij.ne], rfl⟩
    by_cases hu : u = j
    · subst hu; simp [b₀, hadj.ne.symm]
    · simp [b₀, hu]
  have hgamma_eq : gamma 1 G i j = min (sInf S₁) (sInf S₂) := by
    refine le_antisymm ?_ ?_
    · rw [le_min_iff]
      constructor
      · obtain ⟨b, hbcov, hbi, hbj, hsum⟩ := Nat.sInf_mem hS₁_ne
        have htight : IsPTightCover G i j 1 b :=
          isPTightCover_iff.mpr ⟨hbcov, by omega⟩
        exact hsum ▸ gamma_le_of_isPTightCover htight
      · obtain ⟨b, hbcov, hbj, hbi, hsum⟩ := Nat.sInf_mem hS₂_ne
        have htight : IsPTightCover G i j 1 b :=
          isPTightCover_iff.mpr ⟨hbcov, by omega⟩
        exact hsum ▸ gamma_le_of_isPTightCover htight
    · obtain ⟨b, hbtight, hsum⟩ := exists_isPTightCover_sum_eq_gamma (G := G) hij.ne 1
      rw [isPTightCover_iff] at hbtight
      have hcases : (b i = 0 ∧ b j = 1) ∨ (b j = 0 ∧ b i = 1) := by omega
      rcases hcases with ⟨hbi, hbj⟩ | ⟨hbj, hbi⟩
      · exact (min_le_left _ _).trans (hsum ▸ Nat.sInf_le ⟨b, hbtight.1, hbi, hbj, rfl⟩)
      · exact (min_le_right _ _).trans (hsum ▸ Nat.sInf_le ⟨b, hbtight.1, hbj, hbi, rfl⟩)
  rw [hgamma_eq, (Nat.mono_cast (α := ℕ∞)).map_min, sInf_isTCover_zero_one_eq hij,
    sInf_isTCover_zero_one_eq hij.symm]

/-- **Lemma `lem_gamma_1` (`vNumberSymbolic.tex:346-350`)** (degree form with
`[DecidableRel G.Adj]`): for any finite decidable graph `G` and edge `G.Adj i j`, `gamma 1 G i j`
equals the minimum of `G.degree i + (G.induce (G.closedNeighborSet i)ᶜ).vertexCoverNum` and
`G.degree j + (G.induce (G.closedNeighborSet j)ᶜ).vertexCoverNum`. -/
theorem gamma_one_eq_min_degree_add_vertexCoverNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {i j : V} (hij : G.Adj i j) :
    ((gamma 1 G i j : ℕ) : ℕ∞) =
      min ((G.degree i : ℕ∞) + (G.induce (G.closedNeighborSet i)ᶜ).vertexCoverNum)
          ((G.degree j : ℕ∞) + (G.induce (G.closedNeighborSet j)ᶜ).vertexCoverNum) := by
  simpa only [SimpleGraph.ncard_neighborSet] using
    gamma_one_eq_min_ncard_add_vertexCoverNum hij

end BaseFormulas

/-! ### 4. Path Graph Corollary (`vNumberSymbolic.tex:359-364`) -/

section PathGraph

/-- The path graph `SimpleGraph.pathGraph n` is bipartite for all `n : ℕ`. -/
theorem isBipartite_pathGraph (n : ℕ) : (SimpleGraph.pathGraph n).IsBipartite := by
  refine SimpleGraph.IsBipartiteWith.isBipartite
    (s := { v : Fin n | v.val % 2 = 0 }) (t := { v : Fin n | v.val % 2 = 1 }) ?_
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v hv0 hv1
    change v.val % 2 = 0 at hv0
    change v.val % 2 = 1 at hv1
    omega
  · intro u v hadj
    rw [SimpleGraph.pathGraph_adj] at hadj
    change (u.val % 2 = 0 ∧ v.val % 2 = 1) ∨ (u.val % 2 = 1 ∧ v.val % 2 = 0)
    omega

/-- The vertex cover number of the path graph `SimpleGraph.pathGraph n` equals `⌊n / 2⌋`. -/
theorem vertexCoverNum_pathGraph (n : ℕ) :
    (SimpleGraph.pathGraph n).vertexCoverNum = ((n / 2 : ℕ) : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · let S : Set (Fin n) := { v : Fin n | v.val % 2 = 1 }
    have hS_vc : (SimpleGraph.pathGraph n).IsVertexCover S := by
      intro u v hadj
      rw [SimpleGraph.pathGraph_adj] at hadj
      change u.val % 2 = 1 ∨ v.val % 2 = 1
      omega
    let e : Fin (n / 2) ≃ S :=
      { toFun := fun m ↦ ⟨⟨2 * m.val + 1, by omega⟩, by simp [S]⟩
        invFun := fun x ↦ ⟨x.1.val / 2, by
          have hx : x.1.val % 2 = 1 := x.2
          omega⟩
        left_inv := fun m ↦ by ext; simp; omega
        right_inv := fun x ↦ by
          ext
          have hx : x.1.val % 2 = 1 := x.2
          dsimp
          omega }
    have hS_card : S.encard = ((n / 2 : ℕ) : ℕ∞) := by
      rw [← ENat.card_coe_set_eq S, ← ENat.card_congr e, ENat.card_eq_coe_natCard, Nat.card_fin]
    exact hS_card ▸ hS_vc.vertexCoverNum_le
  · obtain ⟨C, hC_card, hC_vc⟩ := (SimpleGraph.pathGraph n).vertexCoverNum_exists
    let f : Fin (n / 2) → C := fun m ↦
      let u : Fin n := ⟨2 * m.val, by omega⟩
      let v : Fin n := ⟨2 * m.val + 1, by omega⟩
      if hu : u ∈ C then ⟨u, hu⟩
      else ⟨v, (hC_vc (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))).resolve_left hu⟩
    have hf_inj : Function.Injective f := by
      intro m₁ m₂ hm
      have hval : (f m₁).1.val = (f m₂).1.val := congrArg (fun x ↦ x.1.val) hm
      have h1 : (f m₁).1.val / 2 = m₁.val := by
        dsimp [f]
        split_ifs <;> (dsimp; omega)
      have h2 : (f m₂).1.val / 2 = m₂.val := by
        dsimp [f]
        split_ifs <;> (dsimp; omega)
      ext
      omega
    have hle : ((n / 2 : ℕ) : ℕ∞) ≤ C.encard := by
      have hcard := ENat.card_le_card_of_injective hf_inj
      rw [ENat.card_coe_set_eq C, ENat.card_eq_coe_natCard, Nat.card_fin] at hcard
      exact hcard
    exact hC_card ▸ hle

private lemma vertexCoverNum_induce_split {V : Type*} {G : SimpleGraph V}
    (S₁ S₂ : Set V) (hdisj : Disjoint S₁ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    (G.induce (S₁ ∪ S₂)).vertexCoverNum =
      (G.induce S₁).vertexCoverNum + (G.induce S₂).vertexCoverNum := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨C₁, hC₁_card, hC₁_vc⟩ := (G.induce S₁).vertexCoverNum_exists
    obtain ⟨C₂, hC₂_card, hC₂_vc⟩ := (G.induce S₂).vertexCoverNum_exists
    let C : Set (S₁ ∪ S₂ : Set V) :=
      { x | (∃ hx : x.1 ∈ S₁, (⟨x.1, hx⟩ : S₁) ∈ C₁) ∨
            (∃ hx : x.1 ∈ S₂, (⟨x.1, hx⟩ : S₂) ∈ C₂) }
    have hC_vc : (G.induce (S₁ ∪ S₂)).IsVertexCover C := by
      intro x y hadj
      rcases x.2 with hx1 | hx2 <;> rcases y.2 with hy1 | hy2
      · rcases hC₁_vc (show (G.induce S₁).Adj ⟨x.1, hx1⟩ ⟨y.1, hy1⟩ from hadj) with hxC | hyC
        · exact Or.inl (Or.inl ⟨hx1, hxC⟩)
        · exact Or.inr (Or.inl ⟨hy1, hyC⟩)
      · exact absurd hadj (hno x.1 hx1 y.1 hy2)
      · exact absurd hadj.symm (hno y.1 hy1 x.1 hx2)
      · rcases hC₂_vc (show (G.induce S₂).Adj ⟨x.1, hx2⟩ ⟨y.1, hy2⟩ from hadj) with hxC | hyC
        · exact Or.inl (Or.inr ⟨hx2, hxC⟩)
        · exact Or.inr (Or.inr ⟨hy2, hyC⟩)
    let f₁ : C₁ → (S₁ ∪ S₂ : Set V) := fun x ↦ ⟨x.1.1, Or.inl x.1.2⟩
    let f₂ : C₂ → (S₁ ∪ S₂ : Set V) := fun x ↦ ⟨x.1.1, Or.inr x.1.2⟩
    have hsub : C ⊆ Set.range f₁ ∪ Set.range f₂ := by
      rintro x (⟨hx1, hxC⟩ | ⟨hx2, hxC⟩)
      · exact Or.inl ⟨⟨⟨x.1, hx1⟩, hxC⟩, rfl⟩
      · exact Or.inr ⟨⟨⟨x.1, hx2⟩, hxC⟩, rfl⟩
    have hC_encard : C.encard ≤ C₁.encard + C₂.encard := by
      calc
        C.encard ≤ (Set.range f₁ ∪ Set.range f₂).encard := Set.encard_le_encard hsub
        _ ≤ (Set.range f₁).encard + (Set.range f₂).encard := Set.encard_union_le _ _
        _ ≤ C₁.encard + C₂.encard := by
          gcongr
          · calc
              (Set.range f₁).encard = (f₁ '' Set.univ).encard := by rw [Set.image_univ]
              _ ≤ (Set.univ : Set C₁).encard := Set.encard_image_le f₁ _
              _ = C₁.encard := by simp [ENat.card_coe_set_eq]
          · calc
              (Set.range f₂).encard = (f₂ '' Set.univ).encard := by rw [Set.image_univ]
              _ ≤ (Set.univ : Set C₂).encard := Set.encard_image_le f₂ _
              _ = C₂.encard := by simp [ENat.card_coe_set_eq]
    exact hC_vc.vertexCoverNum_le.trans (hC₁_card ▸ hC₂_card ▸ hC_encard)
  · obtain ⟨C, hC_card, hC_vc⟩ := (G.induce (S₁ ∪ S₂)).vertexCoverNum_exists
    let C₁ : Set S₁ := { x | (⟨x.1, Or.inl x.2⟩ : (S₁ ∪ S₂ : Set V)) ∈ C }
    let C₂ : Set S₂ := { x | (⟨x.1, Or.inr x.2⟩ : (S₁ ∪ S₂ : Set V)) ∈ C }
    have hC₁_vc : (G.induce S₁).IsVertexCover C₁ := by
      intro x y hadj
      exact hC_vc (show (G.induce (S₁ ∪ S₂)).Adj ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩ from hadj)
    have hC₂_vc : (G.induce S₂).IsVertexCover C₂ := by
      intro x y hadj
      exact hC_vc (show (G.induce (S₁ ∪ S₂)).Adj ⟨x.1, Or.inr x.2⟩ ⟨y.1, Or.inr y.2⟩ from hadj)
    let g₁ : C₁ → C := fun x ↦ ⟨⟨x.1.1, Or.inl x.1.2⟩, x.2⟩
    let g₂ : C₂ → C := fun x ↦ ⟨⟨x.1.1, Or.inr x.1.2⟩, x.2⟩
    have hg₁_inj : Function.Injective g₁ := fun x y h ↦ by
      ext; exact congrArg (fun z ↦ z.1.1) h
    have hg₂_inj : Function.Injective g₂ := fun x y h ↦ by
      ext; exact congrArg (fun z ↦ z.1.1) h
    have hdisj_range : Disjoint (Set.range g₁) (Set.range g₂) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have hxy : x.1.1 = y.1.1 := (congrArg (fun z ↦ z.1.1) hy).symm
      exact Set.disjoint_left.mp hdisj x.1.2 (hxy ▸ y.1.2)
    have hsum_card : C₁.encard + C₂.encard ≤ C.encard := by
      have h1 : C₁.encard = (Set.range g₁).encard := by
        rw [← ENat.card_coe_set_eq C₁, ← Set.encard_univ,
          ← Function.Injective.encard_image hg₁_inj, Set.image_univ]
      have h2 : C₂.encard = (Set.range g₂).encard := by
        rw [← ENat.card_coe_set_eq C₂, ← Set.encard_univ,
          ← Function.Injective.encard_image hg₂_inj, Set.image_univ]
      rw [h1, h2, ← Set.encard_union_eq hdisj_range]
      rw [← ENat.card_coe_set_eq C, ← Set.encard_univ]
      exact Set.encard_le_encard (Set.subset_univ _)
    exact (add_le_add hC₁_vc.vertexCoverNum_le hC₂_vc.vertexCoverNum_le).trans
      (hC_card ▸ hsum_card)

private def pathGraphPrefixIso (n a : ℕ) (ha : a ≤ n) :
    SimpleGraph.pathGraph a ≃g
      (SimpleGraph.pathGraph n).induce { x : Fin n | x.val < a } where
  toFun k := ⟨⟨k.val, by omega⟩, k.isLt⟩
  invFun x := ⟨x.1.val, x.2⟩
  left_inv k := by ext; rfl
  right_inv x := by ext; rfl
  map_rel_iff' := by
    intro u v
    simp [SimpleGraph.pathGraph_adj]

private def pathGraphSuffixIso (n b : ℕ) (hb : b ≤ n) :
    SimpleGraph.pathGraph (n - b) ≃g
      (SimpleGraph.pathGraph n).induce { x : Fin n | b ≤ x.val } where
  toFun k := ⟨⟨k.val + b, by omega⟩, by simp⟩
  invFun x := ⟨x.1.val - b, by have hx : b ≤ x.1.val := x.2; omega⟩
  left_inv k := by ext; simp
  right_inv x := by ext; have hx : b ≤ x.1.val := x.2; simp; omega
  map_rel_iff' := by
    intro u v
    simp only [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]
    dsimp
    omega

private lemma vertexCoverNum_induce_pathGraph_interval_compl {n a b : ℕ} (hab : a < b)
    (hb : b ≤ n) :
    ((SimpleGraph.pathGraph n).induce
      ({ x : Fin n | x.val < a } ∪ { x : Fin n | b ≤ x.val })).vertexCoverNum =
      ((a / 2 + (n - b) / 2 : ℕ) : ℕ∞) := by
  have ha : a ≤ n := (le_of_lt hab).trans hb
  have hdisj : Disjoint { x : Fin n | x.val < a } { x : Fin n | b ≤ x.val } := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    change x.val < a at hx1
    change b ≤ x.val at hx2
    omega
  have hno : ∀ u ∈ { x : Fin n | x.val < a }, ∀ v ∈ { x : Fin n | b ≤ x.val },
      ¬ (SimpleGraph.pathGraph n).Adj u v := by
    intro u hu v hv hadj
    change u.val < a at hu
    change b ≤ v.val at hv
    rw [SimpleGraph.pathGraph_adj] at hadj
    omega
  rw [vertexCoverNum_induce_split _ _ hdisj hno,
    ← SimpleGraph.vertexCoverNum_congr (pathGraphPrefixIso n a ha),
    ← SimpleGraph.vertexCoverNum_congr (pathGraphSuffixIso n b hb),
    vertexCoverNum_pathGraph, vertexCoverNum_pathGraph, Nat.cast_add]

private lemma pathGraph_closedNeighborSet_compl (n : ℕ) (u : Fin n) :
    ((SimpleGraph.pathGraph n).closedNeighborSet u)ᶜ =
      { x : Fin n | x.val < u.val - 1 } ∪ { x : Fin n | min (u.val + 2) n ≤ x.val } := by
  have hu := u.isLt
  ext x
  have hx := x.isLt
  simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, SimpleGraph.pathGraph_adj,
    Set.mem_union, Set.mem_ofPred_eq]
  omega

private lemma pathGraph_setClosedNeighborSet_pair_compl {n : ℕ} {u v : Fin n}
    (huv : u.val + 1 = v.val) :
    ((SimpleGraph.pathGraph n).setClosedNeighborSet ({u, v} : Set (Fin n)))ᶜ =
      { x : Fin n | x.val < u.val - 1 } ∪ { x : Fin n | min (u.val + 3) n ≤ x.val } := by
  have hu := u.isLt
  have hv := v.isLt
  have hmem : ∀ x : Fin n,
      x ∈ (SimpleGraph.pathGraph n).setClosedNeighborSet ({u, v} : Set (Fin n)) ↔
        x = u ∨ x = v ∨ (SimpleGraph.pathGraph n).Adj u x ∨ (SimpleGraph.pathGraph n).Adj v x := by
    intro x
    simp only [SimpleGraph.mem_setClosedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl) | ⟨y, (rfl | rfl), hadj⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl hadj))
      · exact Or.inr (Or.inr (Or.inr hadj))
    · rintro (rfl | rfl | hadj | hadj)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨u, Or.inl rfl, hadj⟩
      · exact Or.inr ⟨v, Or.inr rfl, hadj⟩
  ext x
  have hx := x.isLt
  rw [Set.mem_compl_iff, hmem x]
  simp only [SimpleGraph.pathGraph_adj, Set.mem_union, Set.mem_ofPred_eq, Fin.ext_iff]
  omega

private lemma ncard_neighborSet_pathGraph {n : ℕ} (u : Fin n) :
    ((SimpleGraph.pathGraph n).neighborSet u).ncard =
      (if 0 < u.val then 1 else 0) + (if u.val + 1 < n then 1 else 0) := by
  classical
  have hu := u.isLt
  have hset : (SimpleGraph.pathGraph n).neighborSet u =
      (if h1 : 0 < u.val then {⟨u.val - 1, by omega⟩} else ∅) ∪
      (if h2 : u.val + 1 < n then {⟨u.val + 1, by omega⟩} else ∅) := by
    ext x
    have hx := x.isLt
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj, Set.mem_union]
    split_ifs with h1 h2
    · simp only [Set.mem_singleton_iff, Fin.ext_iff]
      omega
    · simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false, Fin.ext_iff]
      omega
    · simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff, false_or, Fin.ext_iff]
      omega
    · simp only [Set.mem_empty_iff_false, or_self, iff_false]
      omega
  rw [hset]
  split_ifs with h1 h2
  · have hne : (⟨u.val - 1, by omega⟩ : Fin n) ≠ ⟨u.val + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [Set.union_singleton, Set.ncard_pair hne.symm]
  · simp
  · simp
  · simp

private lemma gamma_one_pathGraph {n : ℕ} {u v : Fin n}
    (hadj : (SimpleGraph.pathGraph n).Adj u v) :
    gamma 1 (SimpleGraph.pathGraph n) u v = n / 2 := by
  have branch_eq : ∀ w : Fin n,
      (((SimpleGraph.pathGraph n).neighborSet w).ncard : ℕ∞) +
          ((SimpleGraph.pathGraph n).induce
            ((SimpleGraph.pathGraph n).closedNeighborSet w)ᶜ).vertexCoverNum =
        (((w.val + 1) / 2 + (n - w.val) / 2 : ℕ) : ℕ∞) := by
    intro w
    have hw := w.isLt
    rw [pathGraph_closedNeighborSet_compl n w,
      vertexCoverNum_induce_pathGraph_interval_compl (by omega) (by omega),
      ncard_neighborSet_pathGraph w, ← Nat.cast_add]
    congr 1
    split_ifs with h1 h2 <;> omega
  have hcast : ((gamma 1 (SimpleGraph.pathGraph n) u v : ℕ) : ℕ∞) = ((n / 2 : ℕ) : ℕ∞) := by
    rw [gamma_one_eq_min_ncard_add_vertexCoverNum hadj, branch_eq u, branch_eq v]
    have hmin_nat :
        min ((u.val + 1) / 2 + (n - u.val) / 2) ((v.val + 1) / 2 + (n - v.val) / 2) = n / 2 := by
      have hu := u.isLt
      have hv := v.isLt
      rw [SimpleGraph.pathGraph_adj] at hadj
      rcases hadj with h | h <;> omega
    rw [← (Nat.mono_cast (α := ℕ∞)).map_min, hmin_nat]
  exact Nat.cast_injective hcast

private lemma localVNumber_coverIdeal_pathGraph_ge {k : Type*} [Field k] {n : ℕ} {u v : Fin n}
    (hadj : (SimpleGraph.pathGraph n).Adj u v) :
    (((n - 1) / 2 : ℕ) : ℕ∞) ≤
      localVNumber ((SimpleGraph.pathGraph n).coverIdeal k)
        (MvPolynomial.coordVarIdeal k ({u, v} : Set (Fin n))) := by
  have step : ∀ {x y : Fin n}, x.val + 1 = y.val →
      (((n - 1) / 2 : ℕ) : ℕ∞) ≤
        localVNumber ((SimpleGraph.pathGraph n).coverIdeal k)
          (MvPolynomial.coordVarIdeal k ({x, y} : Set (Fin n))) := by
    intro x y hxy
    have hx := x.isLt
    have hy := y.isLt
    have hadj' : (SimpleGraph.pathGraph n).Adj x y := SimpleGraph.pathGraph_adj.mpr (Or.inl hxy)
    rw [localVNumber_coverIdeal_eq_ncard_add_vertexCoverNum (k := k) hadj',
      pathGraph_setClosedNeighborSet_pair_compl hxy,
      vertexCoverNum_induce_pathGraph_interval_compl (by omega) (by omega),
      ncard_neighborSet_pathGraph x, ncard_neighborSet_pathGraph y]
    have hinter : ((SimpleGraph.pathGraph n).neighborSet x ∩
        (SimpleGraph.pathGraph n).neighborSet y).ncard = 0 := by
      rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      intro w ⟨hwx, hwy⟩
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj] at hwx hwy
      omega
    rw [hinter, ← Nat.cast_add]
    refine Nat.cast_le.mpr ?_
    split_ifs with hx1 hx2 hy1 hy2 <;> omega
  rw [SimpleGraph.pathGraph_adj] at hadj
  rcases hadj with h | h
  · exact step h
  · rw [Set.pair_comm u v]
    exact step h

private lemma localVNumber_coverIdeal_pathGraph_zero_one {k : Type*} [Field k] {n : ℕ}
    (hn : 2 ≤ n) :
    localVNumber ((SimpleGraph.pathGraph n).coverIdeal k)
        (MvPolynomial.coordVarIdeal k ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n))) =
      (((n - 1) / 2 : ℕ) : ℕ∞) := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u.val + 1 = v.val := rfl
  have hadj : (SimpleGraph.pathGraph n).Adj u v := SimpleGraph.pathGraph_adj.mpr (Or.inl huv)
  rw [localVNumber_coverIdeal_eq_ncard_add_vertexCoverNum (k := k) hadj,
    pathGraph_setClosedNeighborSet_pair_compl huv,
    vertexCoverNum_induce_pathGraph_interval_compl (by omega) (by omega),
    ncard_neighborSet_pathGraph u, ncard_neighborSet_pathGraph v]
  have hinter : ((SimpleGraph.pathGraph n).neighborSet u ∩
      (SimpleGraph.pathGraph n).neighborSet v).ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    intro w ⟨hwu, hwv⟩
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj] at hwu hwv
    omega
  rw [hinter, ← Nat.cast_add]
  congr 1
  dsimp [u, v]
  split_ifs with h1 <;> omega

/-- **Path Graph Corollary (`vNumberSymbolic.tex:359-364`)**.
For `n ≥ 2` and `t ≥ 1`, the global $v$-number of the `t`-th symbolic power of the cover ideal
of the path graph `SimpleGraph.pathGraph n` is `⌊(n - 1) / 2⌋ + (t - 1) * ⌊n / 2⌋`. -/
theorem vNumber_minimalSymbolicPow_coverIdeal_pathGraph {k : Type*} [Field k] {n : ℕ}
    (hn : 2 ≤ n) {t : ℕ} (ht : 1 ≤ t) :
    vNumber (((SimpleGraph.pathGraph n).coverIdeal k).minimalSymbolicPow t) =
      (((n - 1) / 2 + (t - 1) * (n / 2) : ℕ) : ℕ∞) := by
  let u₀ : Fin n := ⟨0, by omega⟩
  let v₀ : Fin n := ⟨1, by omega⟩
  have hadj₀ : (SimpleGraph.pathGraph n).Adj u₀ v₀ := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  refine le_antisymm ?_ ?_
  · have hP₀_ass : MvPolynomial.coordVarIdeal k ({u₀, v₀} : Set (Fin n)) ∈
        (((SimpleGraph.pathGraph n).coverIdeal k).minimalSymbolicPow t).associatedPrimes := by
      rw [associatedPrimes_minimalSymbolicPow_coverIdeal _ ht, associatedPrimes_coverIdeal]
      exact ⟨u₀, v₀, hadj₀, rfl⟩
    have hle := vNumber_le_localVNumber hP₀_ass
    rw [localVNumber_coverIdeal_minimalSymbolicPow_of_isBipartite (isBipartite_pathGraph n)
      hadj₀ ht, localVNumber_coverIdeal_pathGraph_zero_one hn, gamma_one_pathGraph hadj₀,
      ← Nat.cast_add] at hle
    exact hle
  · rw [le_vNumber_iff]
    intro P hP
    rw [associatedPrimes_minimalSymbolicPow_coverIdeal _ ht, associatedPrimes_coverIdeal] at hP
    obtain ⟨u, v, hadj, rfl⟩ := hP
    rw [localVNumber_coverIdeal_minimalSymbolicPow_of_isBipartite (isBipartite_pathGraph n)
      hadj ht, gamma_one_pathGraph hadj, Nat.cast_add]
    exact add_le_add (localVNumber_coverIdeal_pathGraph_ge (k := k) hadj) le_rfl

end PathGraph

/-! ### 5. Even Cycle Corollary (`vNumberSymbolic.tex:387-392`) -/

section EvenCycle

/-- Every even cycle graph `SimpleGraph.cycleGraph (2 * m)` is bipartite. -/
theorem isBipartite_even_cycleGraph (m : ℕ) : (SimpleGraph.cycleGraph (2 * m)).IsBipartite := by
  rcases m with _ | m
  · simpa [SimpleGraph.cycleGraph_zero_eq_bot] using SimpleGraph.IsBipartite.bot (Fin 0)
  · refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := { v : Fin (2 * (m + 1)) | v.val % 2 = 0 })
      (t := { v : Fin (2 * (m + 1)) | v.val % 2 = 1 }) ?_
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v hv0 hv1
      change v.val % 2 = 0 at hv0
      change v.val % 2 = 1 at hv1
      omega
    · intro u v hadj
      rw [SimpleGraph.cycleGraph_adj'] at hadj
      have hdvd : 2 ∣ 2 * (m + 1) := dvd_mul_right 2 (m + 1)
      have hstep : ∀ {x y : Fin (2 * (m + 1))}, (x - y).val = 1 → x.val % 2 ≠ y.val % 2 := by
        intro x y hxy
        have h1 : (1 : Fin (2 * (m + 1))).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have hsum : x = y + 1 := sub_eq_iff_eq_add'.mp (Fin.ext (by rw [hxy, h1]))
        rw [hsum, Fin.val_add, h1, Nat.mod_mod_of_dvd _ hdvd]
        omega
      change (u.val % 2 = 0 ∧ v.val % 2 = 1) ∨ (u.val % 2 = 1 ∧ v.val % 2 = 0)
      rcases hadj with h | h
      · have := hstep h; omega
      · have := hstep h; omega

private lemma evenCycle_val_one {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m) :
    (1 : Fin (2 * m)).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

private lemma evenCycle_val_two {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m) :
    (2 : Fin (2 * m)).val = 2 := by
  rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]

private lemma evenCycle_val_three {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m) :
    (3 : Fin (2 * m)).val = 3 := by
  rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]

private lemma evenCycle_val_neg_one {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m) :
    (-1 : Fin (2 * m)).val = 2 * m - 1 := by
  have h1ne : (1 : Fin (2 * m)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, evenCycle_val_one hm] at hv
    omega
  rw [Fin.val_neg, evenCycle_val_one hm]
  split_ifs with h0
  · exact absurd h0 h1ne
  · rfl

private lemma evenCycle_adj_iff {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m) {u v : Fin (2 * m)} :
    (SimpleGraph.cycleGraph (2 * m)).Adj u v ↔ u = v + 1 ∨ v = u + 1 := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 := evenCycle_val_one hm
  constructor
  · rintro (h | h)
    · exact Or.inl (sub_eq_iff_eq_add'.mp (Fin.ext (by rw [h, h1])))
    · exact Or.inr (sub_eq_iff_eq_add'.mp (Fin.ext (by rw [h, h1])))
  · rintro (rfl | rfl)
    · left; rw [add_sub_cancel_left, h1]
    · right; rw [add_sub_cancel_left, h1]

private lemma evenCycle_neighborSet_eq {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m) (u : Fin (2 * m)) :
    (SimpleGraph.cycleGraph (2 * m)).neighborSet u = {u - 1, u + 1} := by
  ext v
  simp only [SimpleGraph.mem_neighborSet, evenCycle_adj_iff hm, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl (by abel)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl (by abel)
    · exact Or.inr rfl

private lemma evenCycle_ncard_neighborSet {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m)
    (u : Fin (2 * m)) :
    ((SimpleGraph.cycleGraph (2 * m)).neighborSet u).ncard = 2 := by
  rw [evenCycle_neighborSet_eq hm u, Set.ncard_pair]
  intro h
  have h11 : (2 : Fin (2 * m)) = 1 + 1 := Fin.ext (by
    rw [Fin.val_add, evenCycle_val_two hm, evenCycle_val_one hm, Nat.mod_eq_of_lt (by omega)])
  have h2 : (2 : Fin (2 * m)) = 0 := by
    calc
      (2 : Fin (2 * m)) = (u + 1) - (u - 1) := by rw [h11]; abel
      _ = 0 := sub_eq_zero.mpr h.symm
  have hv := congrArg Fin.val h2
  rw [Fin.val_zero, evenCycle_val_two hm] at hv
  omega

private lemma evenCycle_inter_neighborSet_eq_zero {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m)
    (u : Fin (2 * m)) :
    ((SimpleGraph.cycleGraph (2 * m)).neighborSet u ∩
      (SimpleGraph.cycleGraph (2 * m)).neighborSet (u + 1)).ncard = 0 := by
  rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  intro w ⟨hw1, hw2⟩
  rw [evenCycle_neighborSet_eq hm u] at hw1
  rw [evenCycle_neighborSet_eq hm (u + 1)] at hw2
  have h1 : (1 : Fin (2 * m)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h
    rw [Fin.val_zero, evenCycle_val_one hm] at hv; omega
  have h3 : (3 : Fin (2 * m)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h
    rw [Fin.val_zero, evenCycle_val_three hm] at hv; omega
  have h111 : (3 : Fin (2 * m)) = 1 + 1 + 1 := Fin.ext (by
    rw [Fin.val_add, Fin.val_add, evenCycle_val_three hm, evenCycle_val_one hm,
      Nat.mod_eq_of_lt (by omega : 1 + 1 < 2 * m), Nat.mod_eq_of_lt (by omega)])
  rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
  · apply h1
    calc (1 : Fin (2 * m)) = (u + 1 - 1) - (u - 1) := by abel
    _ = 0 := by rw [← h, sub_self]
  · apply h3
    calc (3 : Fin (2 * m)) = (u + 1 + 1) - (u - 1) := by rw [h111]; abel
    _ = 0 := sub_eq_zero.mpr h.symm
  · apply h1
    calc (1 : Fin (2 * m)) = (u + 1) - (u + 1 - 1) := by abel
    _ = 0 := by rw [← h, sub_self]
  · apply h1
    calc (1 : Fin (2 * m)) = (u + 1 + 1) - (u + 1) := by abel
    _ = 0 := sub_eq_zero.mpr h.symm

private lemma evenCycle_mem_closedNeighborSet_iff {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m)
    (u x : Fin (2 * m)) :
    x ∈ ((SimpleGraph.cycleGraph (2 * m)).closedNeighborSet u)ᶜ ↔
      2 ≤ (x - u).val ∧ (x - u).val ≤ 2 * m - 2 := by
  rw [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, evenCycle_adj_iff hm]
  have hlt := (x - u).isLt
  have h0 : x = u ↔ (x - u).val = 0 := ⟨fun h ↦ by simp [h], fun h ↦ sub_eq_zero.mp (Fin.ext h)⟩
  have h1 : x = u + 1 ↔ (x - u).val = 1 := by
    constructor
    · rintro rfl; rw [add_sub_cancel_left, evenCycle_val_one hm]
    · intro h
      have heq : x - u = 1 := Fin.ext (by rw [h, evenCycle_val_one hm])
      exact eq_add_of_sub_eq' heq
  have hm1 : u = x + 1 ↔ (x - u).val = 2 * m - 1 := by
    constructor
    · rintro rfl
      have hneg : x - (x + 1) = (-1 : Fin (2 * m)) := by abel
      rw [hneg, evenCycle_val_neg_one hm]
    · intro h
      have heq : x - u = -1 := Fin.ext (by rw [h, evenCycle_val_neg_one hm])
      have hx : x = u + (-1) := eq_add_of_sub_eq' heq
      rw [hx]
      abel
  rw [h0, h1, hm1]
  omega

private lemma evenCycle_mem_setClosedNeighborSet_pair_iff {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m)
    (u x : Fin (2 * m)) :
    x ∈ ((SimpleGraph.cycleGraph (2 * m)).setClosedNeighborSet
        ({u, u + 1} : Set (Fin (2 * m))))ᶜ ↔
      3 ≤ (x - u).val ∧ (x - u).val ≤ 2 * m - 2 := by
  have heq : (SimpleGraph.cycleGraph (2 * m)).setClosedNeighborSet
      ({u, u + 1} : Set (Fin (2 * m))) =
      (SimpleGraph.cycleGraph (2 * m)).closedNeighborSet u ∪
      (SimpleGraph.cycleGraph (2 * m)).closedNeighborSet (u + 1) := by
    rw [SimpleGraph.setClosedNeighborSet_eq_biUnion_closedNeighborSet]
    ext y
    simp
  rw [heq, Set.compl_union, Set.mem_inter_iff, evenCycle_mem_closedNeighborSet_iff hm u x,
    evenCycle_mem_closedNeighborSet_iff hm (u + 1) x]
  have hxlt := (x - u).isLt
  have hrel : (x - (u + 1)).val = if (x - u).val = 0 then 2 * m - 1 else (x - u).val - 1 := by
    have hsub : x - (u + 1) = (x - u) - 1 := by abel
    rw [hsub]
    split_ifs with h0
    · have hz : x - u = 0 := Fin.ext h0
      rw [hz, zero_sub, evenCycle_val_neg_one hm]
    · rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne h0)]
  rw [hrel]
  split_ifs <;> omega

private def evenCycleComplSingleIso {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m) (u : Fin (2 * m)) :
    SimpleGraph.pathGraph (2 * m - 3) ≃g
      (SimpleGraph.cycleGraph (2 * m)).induce
        ((SimpleGraph.cycleGraph (2 * m)).closedNeighborSet u)ᶜ where
  toFun k := ⟨u + ⟨k.val + 2, by omega⟩, by
    rw [evenCycle_mem_closedNeighborSet_iff hm u, add_sub_cancel_left]
    change 2 ≤ k.val + 2 ∧ k.val + 2 ≤ 2 * m - 2
    omega⟩
  invFun x := ⟨(x.1 - u).val - 2, by
    have hx := (evenCycle_mem_closedNeighborSet_iff hm u x.1).mp x.2
    omega⟩
  left_inv k := by
    ext
    dsimp
    rw [add_sub_cancel_left]
    change (k.val + 2) - 2 = k.val
    omega
  right_inv x := by
    ext
    have hx := (evenCycle_mem_closedNeighborSet_iff hm u x.1).mp x.2
    have hval : (⟨(x.1 - u).val - 2 + 2, by omega⟩ : Fin (2 * m)) = x.1 - u := by
      ext
      change (x.1 - u).val - 2 + 2 = (x.1 - u).val
      omega
    dsimp
    rw [hval]
    exact congrArg Fin.val (by abel : u + (x.1 - u) = x.1)
  map_rel_iff' := by
    intro k₁ k₂
    simp only [SimpleGraph.induce_adj, evenCycle_adj_iff hm, SimpleGraph.pathGraph_adj]
    dsimp
    have hstep : ∀ a b : Fin (2 * m - 3),
        u + ⟨a.val + 2, by omega⟩ = u + ⟨b.val + 2, by omega⟩ + 1 ↔ b.val + 1 = a.val := by
      intro a b
      constructor
      · intro h
        have h' : (⟨a.val + 2, by omega⟩ : Fin (2 * m)) = ⟨b.val + 2, by omega⟩ + 1 :=
          add_left_cancel (a := u) (by rw [← add_assoc]; exact h)
        have hv := congrArg Fin.val h'
        rw [Fin.val_add, evenCycle_val_one hm] at hv
        change a.val + 2 = (b.val + 2 + 1) % (2 * m) at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · intro h
        have h' : (⟨a.val + 2, by omega⟩ : Fin (2 * m)) = ⟨b.val + 2, by omega⟩ + 1 := by
          ext
          change a.val + 2 = ((b.val + 2) + (1 : Fin (2 * m)).val) % (2 * m)
          rw [evenCycle_val_one hm, Nat.mod_eq_of_lt (by omega)]
          omega
        calc
          u + ⟨a.val + 2, by omega⟩ = u + (⟨b.val + 2, by omega⟩ + 1) := by rw [h']
          _ = u + ⟨b.val + 2, by omega⟩ + 1 := by abel
    rw [hstep k₁ k₂, hstep k₂ k₁, or_comm]

private def evenCycleComplPairIso {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m) (u : Fin (2 * m)) :
    SimpleGraph.pathGraph (2 * m - 4) ≃g
      (SimpleGraph.cycleGraph (2 * m)).induce
        ((SimpleGraph.cycleGraph (2 * m)).setClosedNeighborSet
          ({u, u + 1} : Set (Fin (2 * m))))ᶜ where
  toFun k := ⟨u + ⟨k.val + 3, by omega⟩, by
    rw [evenCycle_mem_setClosedNeighborSet_pair_iff hm u, add_sub_cancel_left]
    change 3 ≤ k.val + 3 ∧ k.val + 3 ≤ 2 * m - 2
    omega⟩
  invFun x := ⟨(x.1 - u).val - 3, by
    have hx := (evenCycle_mem_setClosedNeighborSet_pair_iff hm u x.1).mp x.2
    omega⟩
  left_inv k := by
    ext
    dsimp
    rw [add_sub_cancel_left]
    change (k.val + 3) - 3 = k.val
    omega
  right_inv x := by
    ext
    have hx := (evenCycle_mem_setClosedNeighborSet_pair_iff hm u x.1).mp x.2
    have hval : (⟨(x.1 - u).val - 3 + 3, by omega⟩ : Fin (2 * m)) = x.1 - u := by
      ext
      change (x.1 - u).val - 3 + 3 = (x.1 - u).val
      omega
    dsimp
    rw [hval]
    exact congrArg Fin.val (by abel : u + (x.1 - u) = x.1)
  map_rel_iff' := by
    intro k₁ k₂
    simp only [SimpleGraph.induce_adj, evenCycle_adj_iff hm, SimpleGraph.pathGraph_adj]
    dsimp
    have hstep : ∀ a b : Fin (2 * m - 4),
        u + ⟨a.val + 3, by omega⟩ = u + ⟨b.val + 3, by omega⟩ + 1 ↔ b.val + 1 = a.val := by
      intro a b
      constructor
      · intro h
        have h' : (⟨a.val + 3, by omega⟩ : Fin (2 * m)) = ⟨b.val + 3, by omega⟩ + 1 :=
          add_left_cancel (a := u) (by rw [← add_assoc]; exact h)
        have hv := congrArg Fin.val h'
        rw [Fin.val_add, evenCycle_val_one hm] at hv
        change a.val + 3 = (b.val + 3 + 1) % (2 * m) at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · intro h
        have h' : (⟨a.val + 3, by omega⟩ : Fin (2 * m)) = ⟨b.val + 3, by omega⟩ + 1 := by
          ext
          change a.val + 3 = ((b.val + 3) + (1 : Fin (2 * m)).val) % (2 * m)
          rw [evenCycle_val_one hm, Nat.mod_eq_of_lt (by omega)]
          omega
        calc
          u + ⟨a.val + 3, by omega⟩ = u + (⟨b.val + 3, by omega⟩ + 1) := by rw [h']
          _ = u + ⟨b.val + 3, by omega⟩ + 1 := by abel
    rw [hstep k₁ k₂, hstep k₂ k₁, or_comm]

private lemma gamma_one_even_cycleGraph {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m) {u v : Fin (2 * m)}
    (hadj : (SimpleGraph.cycleGraph (2 * m)).Adj u v) :
    gamma 1 (SimpleGraph.cycleGraph (2 * m)) u v = m := by
  have branch_eq : ∀ w : Fin (2 * m),
      (((SimpleGraph.cycleGraph (2 * m)).neighborSet w).ncard : ℕ∞) +
          ((SimpleGraph.cycleGraph (2 * m)).induce
            ((SimpleGraph.cycleGraph (2 * m)).closedNeighborSet w)ᶜ).vertexCoverNum =
        (m : ℕ∞) := by
    intro w
    rw [evenCycle_ncard_neighborSet hm w,
      ← SimpleGraph.vertexCoverNum_congr (evenCycleComplSingleIso hm w),
      vertexCoverNum_pathGraph, ← Nat.cast_add]
    congr 1
    omega
  have hcast : ((gamma 1 (SimpleGraph.cycleGraph (2 * m)) u v : ℕ) : ℕ∞) = (m : ℕ∞) := by
    rw [gamma_one_eq_min_ncard_add_vertexCoverNum hadj, branch_eq u, branch_eq v, min_self]
  exact Nat.cast_injective hcast

private lemma localVNumber_coverIdeal_even_cycleGraph {k : Type*} [Field k] {m : ℕ}
    [NeZero (2 * m)] (hm : 2 ≤ m) {u v : Fin (2 * m)}
    (hadj : (SimpleGraph.cycleGraph (2 * m)).Adj u v) :
    localVNumber ((SimpleGraph.cycleGraph (2 * m)).coverIdeal k)
        (MvPolynomial.coordVarIdeal k ({u, v} : Set (Fin (2 * m)))) = (m : ℕ∞) := by
  have step : ∀ x : Fin (2 * m),
      localVNumber ((SimpleGraph.cycleGraph (2 * m)).coverIdeal k)
          (MvPolynomial.coordVarIdeal k ({x, x + 1} : Set (Fin (2 * m)))) = (m : ℕ∞) := by
    intro x
    have hadj' : (SimpleGraph.cycleGraph (2 * m)).Adj x (x + 1) :=
      (evenCycle_adj_iff hm).mpr (Or.inr rfl)
    rw [localVNumber_coverIdeal_eq_ncard_add_vertexCoverNum (k := k) hadj',
      evenCycle_ncard_neighborSet hm x, evenCycle_ncard_neighborSet hm (x + 1),
      evenCycle_inter_neighborSet_eq_zero hm x,
      ← SimpleGraph.vertexCoverNum_congr (evenCycleComplPairIso hm x),
      vertexCoverNum_pathGraph, ← Nat.cast_add]
    congr 1
    omega
  rw [evenCycle_adj_iff hm] at hadj
  rcases hadj with rfl | rfl
  · rw [Set.pair_comm (v + 1) v]
    exact step v
  · exact step u

/-- **Even Cycle Corollary (`vNumberSymbolic.tex:387-392`)**.
For `m ≥ 2` and `t ≥ 1`, the global $v$-number of the `t`-th symbolic power of the cover ideal
of the even cycle graph `SimpleGraph.cycleGraph (2 * m)` equals `t * m`. -/
theorem vNumber_minimalSymbolicPow_coverIdeal_even_cycleGraph {k : Type*} [Field k] {m : ℕ}
    (hm : 2 ≤ m) {t : ℕ} (ht : 1 ≤ t) :
    vNumber (((SimpleGraph.cycleGraph (2 * m)).coverIdeal k).minimalSymbolicPow t) =
      ((t * m : ℕ) : ℕ∞) := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  have hadj₀ : (SimpleGraph.cycleGraph (2 * m)).Adj (0 : Fin (2 * m)) 1 :=
    (evenCycle_adj_iff hm).mpr (Or.inr (by simp))
  have hlocal : ∀ {u v : Fin (2 * m)}, (SimpleGraph.cycleGraph (2 * m)).Adj u v →
      localVNumber (((SimpleGraph.cycleGraph (2 * m)).coverIdeal k).minimalSymbolicPow t)
        (MvPolynomial.coordVarIdeal k ({u, v} : Set (Fin (2 * m)))) = ((t * m : ℕ) : ℕ∞) := by
    intro u v hadj
    rw [localVNumber_coverIdeal_minimalSymbolicPow_of_isBipartite
      (isBipartite_even_cycleGraph m) hadj ht,
      localVNumber_coverIdeal_even_cycleGraph hm hadj, gamma_one_even_cycleGraph hm hadj,
      ← Nat.cast_add]
    congr 1
    have hmul : m + (t - 1) * m = t * m := by
      have : t = 1 + (t - 1) := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    exact hmul
  refine le_antisymm ?_ ?_
  · have hP₀_ass : MvPolynomial.coordVarIdeal k ({(0 : Fin (2 * m)), 1} : Set (Fin (2 * m))) ∈
        (((SimpleGraph.cycleGraph (2 * m)).coverIdeal k).minimalSymbolicPow
          t).associatedPrimes := by
      rw [associatedPrimes_minimalSymbolicPow_coverIdeal _ ht, associatedPrimes_coverIdeal]
      exact ⟨0, 1, hadj₀, rfl⟩
    exact (vNumber_le_localVNumber hP₀_ass).trans_eq (hlocal hadj₀)
  · rw [le_vNumber_iff]
    intro P hP
    rw [associatedPrimes_minimalSymbolicPow_coverIdeal _ ht, associatedPrimes_coverIdeal] at hP
    obtain ⟨u, v, hadj, rfl⟩ := hP
    exact (hlocal hadj).ge

end EvenCycle

end Papers.arxiv_2608_15268

end
