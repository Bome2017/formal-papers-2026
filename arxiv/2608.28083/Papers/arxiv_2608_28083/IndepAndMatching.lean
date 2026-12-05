module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Rinaldo, Francesco Romeo,
   "Diagonal F-threshold of binomial edge ideals", arXiv:2608.28083,
   https://arxiv.org/abs/2608.28083. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.28083/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2608_28083.Cycles

import PaperLib.Combinatorics.InfiniteMatching.KonigDuality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Independent Sets, Subgraphs, Matchings, and Bipartite Graphs for Binomial Edge Ideals

This module develops in Lean with standard axioms the combinatorial bounds and exact formulas for
the diagonal $F$-threshold $c_G(\mathfrak{m})$ of binomial edge ideals in terms of independent
sets, subgraphs, matchings, and bipartiteness:
- Independent-set rigidity of `BinomEquiv` (`BinomEquiv.eq_of_isIndepSet`) and the independent-set
  lower bound $c_G(\mathfrak{m}) \ge 2|A|$ (`two_mul_card_mul_pred_le_diagNu_of_isIndepSet`,
  `two_mul_card_le_diagFThreshold_of_isIndepSet`, `two_mul_indepNum_le_diagFThreshold`).
- Exact diagonal $F$-threshold of edgeless graphs (`diagNu_bot`, `diagFThreshold_bot`) and the
  subgraph upper bound $c_G(\mathfrak{m}) \le c_H(\mathfrak{m}') + 2(|V(G)| - |V(H)|)$ across
  injective graph homomorphisms, embeddings, `SimpleGraph.Copy`, `SimpleGraph.Subgraph`, induced
  subgraphs, and spanning subgraphs (`diagNu_le_subgraph`, `diagFThreshold_le_subgraph`,
  `diagFThreshold_le_induce`, `diagFThreshold_le_of_injective_hom`).
- The matching number `matchingNum` of a finite simple graph, the exact formula
  $c_G(\mathfrak{m}) = |V(G)|$ for graphs admitting a perfect matching
  (`diagNu_of_exists_isPerfectMatching`, `diagFThreshold_of_exists_isPerfectMatching`), and the
  general matching upper bound $c_G(\mathfrak{m}) \le 2(|V(G)| - \mathrm{m}(G))$
  (`diagNu_le_two_mul_card_sub_matchingNum`, `diagFThreshold_le_two_mul_card_sub_matchingNum`).
- Gallai's complementation identity, König's identity $\alpha(G) = |V(G)| - \mathrm{m}(G)$ for
  finite bipartite graphs (`indepNum_eq_card_sub_matchingNum_of_isBipartite`), and the exact
  bipartite diagonal $F$-threshold formula $c_G(\mathfrak{m}) = 2\alpha(G)$
  (`diagNu_bipartite`, `diagFThreshold_bipartite`).
- Complete formulas for all cycle graphs $C_n$ ($n \ge 3$) and path graphs $P_n$
  (`diagNu_cycleGraph`, `diagFThreshold_cycleGraph`, `diagNu_pathGraph`,
  `diagFThreshold_pathGraph`).

## Main declarations

- `Papers.«arxiv-2608.28083».BinomEquiv.eq_of_isIndepSet`,
  `Papers.«arxiv-2608.28083».two_mul_card_mul_pred_le_diagNu_of_isIndepSet`,
  `Papers.«arxiv-2608.28083».two_mul_card_le_diagFThreshold_of_isIndepSet`,
  `Papers.«arxiv-2608.28083».two_mul_indepNum_mul_pred_le_diagNu`,
  `Papers.«arxiv-2608.28083».two_mul_indepNum_le_diagFThreshold`.
- `Papers.«arxiv-2608.28083».diagNu_bot`, `Papers.«arxiv-2608.28083».diagFThreshold_bot`,
  `Papers.«arxiv-2608.28083».diagNu_le_of_injective_hom`,
  `Papers.«arxiv-2608.28083».diagFThreshold_le_of_injective_hom`,
  `Papers.«arxiv-2608.28083».diagNu_le_subgraph`,
  `Papers.«arxiv-2608.28083».diagFThreshold_le_subgraph`,
  `Papers.«arxiv-2608.28083».diagNu_le_induce`,
  `Papers.«arxiv-2608.28083».diagFThreshold_le_induce`.
- `Papers.«arxiv-2608.28083».matchingNum`,
  `Papers.«arxiv-2608.28083».exists_isMatching_matchingNum`,
  `Papers.«arxiv-2608.28083».diagNu_of_exists_isPerfectMatching`,
  `Papers.«arxiv-2608.28083».diagFThreshold_of_exists_isPerfectMatching`,
  `Papers.«arxiv-2608.28083».diagNu_le_two_mul_card_sub_matchingNum`,
  `Papers.«arxiv-2608.28083».diagFThreshold_le_two_mul_card_sub_matchingNum`.
- `Papers.«arxiv-2608.28083».indepNum_eq_card_sub_matchingNum_of_isBipartite`,
  `Papers.«arxiv-2608.28083».diagNu_bipartite`,
  `Papers.«arxiv-2608.28083».diagFThreshold_bipartite`.
- `Papers.«arxiv-2608.28083».diagNu_cycleGraph`,
  `Papers.«arxiv-2608.28083».diagFThreshold_cycleGraph`,
  `Papers.«arxiv-2608.28083».diagNu_pathGraph`,
  `Papers.«arxiv-2608.28083».diagFThreshold_pathGraph`.

## Source correspondence

- `IndMatch.tex` (lines 3–9, `\label{lem:independentset}`):
  `two_mul_card_mul_pred_le_diagNu_of_isIndepSet`,
  `two_mul_card_le_diagFThreshold_of_isIndepSet`,
  `two_mul_card_le_diagFThreshold_of_maximal_isIndepSet`,
  `two_mul_indepNum_le_diagFThreshold`.
- `IndMatch.tex` (lines 11–32, `\label{lem:subgraph}`):
  `diagNu_bot`, `diagFThreshold_bot`, `diagNu_le_of_injective_hom`,
  `diagFThreshold_le_of_injective_hom`, `diagNu_le_subgraph`, `diagFThreshold_le_subgraph`,
  `diagNu_le_induce`, `diagFThreshold_le_induce`.
- `IndMatch.tex` (lines 33–50, `\label{prop:pm}`):
  `diagNu_of_isPerfectMatching`, `diagFThreshold_of_isPerfectMatching`,
  `diagNu_of_exists_isPerfectMatching`, `diagFThreshold_of_exists_isPerfectMatching`.
- `IndMatch.tex` (lines 53–62, `\label{cor:matchingbound}`):
  `matchingNum`, `diagNu_le_two_mul_card_sub_matchingNum`,
  `diagFThreshold_le_two_mul_card_sub_matchingNum`.
- `IndMatch.tex` (lines 64–74, `\label{the:bipartite}`):
  `indepNum_eq_card_sub_matchingNum_of_isBipartite`, `diagNu_bipartite`,
  `diagFThreshold_bipartite`, `diagFThreshold_bipartite_matchingNum`.
- `IndMatch.tex` (lines 76–79, `\label{rem:nearlyperfectmatchings}`):
  `diagNu_cycleGraph`, `diagFThreshold_cycleGraph`, `indepNum_pathGraph`,
  `two_mul_indepNum_pathGraph_of_odd`, `diagNu_pathGraph`, `diagFThreshold_pathGraph`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_28083

/-! ### 1. Asymptotic Comparison Helpers and Independent-Set Lower Bounds -/

section IndependentSets

private theorem tendsto_nat_mul_pred_div_atTop (c : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ ((c * (k - 1) : ℕ) : ℝ) / (k : ℝ))
      Filter.atTop (nhds (c : ℝ)) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ (c : ℝ) * (1 - 1 / (k : ℝ)))
      Filter.atTop (nhds ((c : ℝ) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      tendsto_natCast_atTop_atTop))
  rw [sub_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
  field_simp [hk0]

/-- Lower-bound transfer from `diagNu` to `diagFThreshold`: if `c * (k - 1) ≤ diagNu G K k` for
all `1 ≤ k`, then `(c : ℝ) ≤ diagFThreshold G K`. -/
theorem le_diagFThreshold_of_le_diagNu {V : Type*} [Finite V] (G : SimpleGraph V) (K : Type*)
    [CommRing K] [Nontrivial K] {c : ℕ}
    (h : ∀ {k : ℕ}, 1 ≤ k → c * (k - 1) ≤ diagNu G K k) :
    (c : ℝ) ≤ diagFThreshold G K := by
  refine le_of_tendsto_of_tendsto (tendsto_nat_mul_pred_div_atTop c)
    (tendsto_diagFThreshold G K) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
  exact_mod_cast h hk

/-- Upper-bound transfer from `diagNu` to `diagFThreshold`: if `diagNu G K k ≤ c * (k - 1)` for
all `1 ≤ k`, then `diagFThreshold G K ≤ (c : ℝ)`. -/
theorem diagFThreshold_le_of_diagNu_le {V : Type*} [Finite V] (G : SimpleGraph V) (K : Type*)
    [CommRing K] [Nontrivial K] {c : ℕ}
    (h : ∀ {k : ℕ}, 1 ≤ k → diagNu G K k ≤ c * (k - 1)) :
    diagFThreshold G K ≤ (c : ℝ) := by
  refine le_of_tendsto_of_tendsto (tendsto_diagFThreshold G K)
    (tendsto_nat_mul_pred_div_atTop c) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
  exact_mod_cast h hk

/-- Every single $2 \times 2$ binomial exchange step `BinomStep G d d'` occurs along an edge whose
endpoints both belong to the vertex support `monomialVerts d`. -/
theorem BinomStep.exists_adj_mem_monomialVerts {V : Type*} {G : SimpleGraph V}
    {d d' : (V ⊕ V) →₀ ℕ} (h : BinomStep G d d') :
    ∃ i j : V, G.Adj i j ∧ i ∈ monomialVerts d ∧ j ∈ monomialVerts d := by
  rcases h with ⟨i, j, m, hadj, rfl, -⟩
  refine ⟨i, j, hadj, ?_, ?_⟩
  · rw [mem_monomialVerts_iff]; left
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
  · rw [mem_monomialVerts_iff]; right
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega

/-- No `BinomStep` applies to a multidegree whose vertex support is contained in an independent set
of `G`. -/
theorem not_binomStep_of_isIndepSet {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hA : G.IsIndepSet A) {d d' : (V ⊕ V) →₀ ℕ} (hsupp : monomialVerts d ⊆ A) :
    ¬ BinomStep G d d' := by
  intro hstep
  obtain ⟨i, j, hadj, hi, hj⟩ := hstep.exists_adj_mem_monomialVerts
  exact hA (hsupp hi) (hsupp hj) (G.ne_of_adj hadj) hadj

/-- If the vertex support `monomialVerts d` is contained in an independent set `A` of `G`, then the
`BinomEquiv G` equivalence class of `d` is a singleton: `BinomEquiv G d d'` implies `d = d'`. -/
theorem BinomEquiv.eq_of_isIndepSet {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hA : G.IsIndepSet A) {d d' : (V ⊕ V) →₀ ℕ} (h : BinomEquiv G d d')
    (hsupp : monomialVerts d ⊆ A) : d = d' := by
  induction h with
  | rel _ _ hab => exact False.elim (not_binomStep_of_isIndepSet hA hsupp hab)
  | refl _ => rfl
  | symm a b hab ih =>
    exact (ih ((BinomEquiv.monomialVerts_eq hab).symm ▸ hsupp)).symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    have hab := ih₁ hsupp
    exact hab.trans (ih₂ (hab ▸ hsupp))

/-- Independent-set lower bound on `diagNu`: for any independent set `A : Set V` of `G` and any
`1 ≤ k`, $2 |A| (k - 1) \le v_G(k)$. -/
theorem two_mul_card_mul_pred_le_diagNu_of_isIndepSet {V : Type*} [Finite V] (G : SimpleGraph V)
    (K : Type*) [CommRing K] [Nontrivial K] {A : Set V} (hA : G.IsIndepSet A) {k : ℕ}
    (hk : 1 ≤ k) :
    2 * A.ncard * (k - 1) ≤ diagNu G K k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [le_diagNu_iff G K hk, varsMaximalIdeal_pow_le_iff]
  push Not
  let row : V → ℕ := fun v ↦ if v ∈ A then k - 1 else 0
  let d : (V ⊕ V) →₀ ℕ := exponentOfMatrix (Matrix.of ![row, row])
  have hd_inl : ∀ v : V, d (Sum.inl v) = row v := fun _ ↦ rfl
  have hd_inr : ∀ v : V, d (Sum.inr v) = row v := fun _ ↦ rfl
  have hrow_sum : (∑ v : V, row v) = A.ncard * (k - 1) := by
    have h1 : (∑ v : V, row v) = ∑ v ∈ A.toFinset, (k - 1) := by
      dsimp only [row]; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
    rw [h1, Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card' A]
  have hdeg : d.degree = 2 * A.ncard * (k - 1) := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
    simp only [hd_inl, hd_inr, hrow_sum]; ring
  have hsupp : monomialVerts d ⊆ A := by
    intro v hv
    rw [mem_monomialVerts_iff, hd_inl, hd_inr] at hv
    dsimp only [row] at hv
    by_contra hvA; simp [hvA] at hv
  refine ⟨d, hdeg.ge, ?_⟩
  rw [monomial_mem_sup_binomialEdgeIdeal_iff]
  rintro ⟨d', hdd', z, hz⟩
  have heq : d = d' := hdd'.eq_of_isIndepSet hA hsupp
  subst heq
  rcases z with v | v <;> { rw [show d _ = row v from rfl] at hz; dsimp only [row] at hz
                            split_ifs at hz <;> omega }

/-- Independent-set lower bound on the diagonal $F$-threshold: for any independent set `A : Set V`
of `G`, $2 |A| \le c_G(\mathfrak{m})$. -/
theorem two_mul_card_le_diagFThreshold_of_isIndepSet {V : Type*} [Finite V] (G : SimpleGraph V)
    (K : Type*) [CommRing K] [Nontrivial K] {A : Set V} (hA : G.IsIndepSet A) :
    (2 * A.ncard : ℝ) ≤ diagFThreshold G K := by
  have h := le_diagFThreshold_of_le_diagNu G K
    (fun hk ↦ two_mul_card_mul_pred_le_diagNu_of_isIndepSet G K hA hk)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

/-- `Finset` specialization of `two_mul_card_mul_pred_le_diagNu_of_isIndepSet`. -/
theorem two_mul_finsetCard_mul_pred_le_diagNu_of_isIndepSet {V : Type*} [Finite V]
    (G : SimpleGraph V) (K : Type*) [CommRing K] [Nontrivial K] {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) {k : ℕ} (hk : 1 ≤ k) :
    2 * A.card * (k - 1) ≤ diagNu G K k := by
  simpa only [Set.ncard_coe_finset] using
    two_mul_card_mul_pred_le_diagNu_of_isIndepSet G K hA hk

/-- `Finset` specialization of `two_mul_card_le_diagFThreshold_of_isIndepSet`. -/
theorem two_mul_finsetCard_le_diagFThreshold_of_isIndepSet {V : Type*} [Finite V]
    (G : SimpleGraph V) (K : Type*) [CommRing K] [Nontrivial K] {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) :
    (2 * A.card : ℝ) ≤ diagFThreshold G K := by
  simpa only [Set.ncard_coe_finset] using
    two_mul_card_le_diagFThreshold_of_isIndepSet G K hA

/-- Maximal independent set lower bound on the diagonal $F$-threshold: if `A : Set V` is a maximal
independent set of `G`, then $2 |A| \le c_G(\mathfrak{m})$. -/
theorem two_mul_card_le_diagFThreshold_of_maximal_isIndepSet {V : Type*} [Finite V]
    (G : SimpleGraph V) (K : Type*) [CommRing K] [Nontrivial K] {A : Set V}
    (hA : Maximal G.IsIndepSet A) :
    (2 * A.ncard : ℝ) ≤ diagFThreshold G K :=
  two_mul_card_le_diagFThreshold_of_isIndepSet G K hA.prop

/-- Lower bound on `diagNu` in terms of the independence number `G.indepNum`:
$2 \alpha(G) (k - 1) \le v_G(k)$ for every `1 ≤ k`. -/
theorem two_mul_indepNum_mul_pred_le_diagNu {V : Type*} [Finite V] (G : SimpleGraph V)
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    2 * G.indepNum * (k - 1) ≤ diagNu G K k := by
  obtain ⟨A, hA⟩ := G.exists_isNIndepSet_indepNum
  rw [← hA.card_eq]
  exact two_mul_finsetCard_mul_pred_le_diagNu_of_isIndepSet G K hA.isIndepSet hk

/-- Lower bound on `diagFThreshold` in terms of the independence number `G.indepNum`:
$2 \alpha(G) \le c_G(\mathfrak{m})$. -/
theorem two_mul_indepNum_le_diagFThreshold {V : Type*} [Finite V] (G : SimpleGraph V)
    (K : Type*) [CommRing K] [Nontrivial K] :
    (2 * G.indepNum : ℝ) ≤ diagFThreshold G K := by
  have h := le_diagFThreshold_of_le_diagNu G K
    (fun hk ↦ two_mul_indepNum_mul_pred_le_diagNu G K hk)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

end IndependentSets

/-! ### 2. Edgeless Graphs and Subgraph Upper Bounds -/

section SubgraphBounds

/-- Exact $v$-function of the edgeless graph `⊥ : SimpleGraph W`:
$v_{\perp}(k) = 2 |W| (k - 1)$ for every `1 ≤ k`. -/
@[simp]
theorem diagNu_bot {W : Type*} [Fintype W] (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ}
    (hk : 1 ≤ k) :
    diagNu (⊥ : SimpleGraph W) K k = 2 * Fintype.card W * (k - 1) := by
  refine le_antisymm (diagNu_le_two_mul_card (⊥ : SimpleGraph W) K hk) ?_
  have hind : (⊥ : SimpleGraph W).IsIndepSet Set.univ := fun _ _ _ _ _ h ↦ h
  have hle := two_mul_card_mul_pred_le_diagNu_of_isIndepSet (⊥ : SimpleGraph W) K hind hk
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at hle

/-- Exact diagonal $F$-threshold of the edgeless graph `⊥ : SimpleGraph W`:
$c_{\perp}(\mathfrak{m}) = 2 |W|$. -/
@[simp]
theorem diagFThreshold_bot {W : Type*} [Fintype W] (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold (⊥ : SimpleGraph W) K = 2 * (Fintype.card W : ℝ) := by
  have h := diagFThreshold_eq_of_diagNu_eq (⊥ : SimpleGraph W) K (fun hk ↦ diagNu_bot K hk)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

private noncomputable def mapIsoSumBotCompl {V W : Type*} (H : SimpleGraph W) (emb : W ↪ V) :
    (H ⊕g (⊥ : SimpleGraph {v : V // v ∉ Set.range emb})) ≃g H.map emb :=
  let e : W ⊕ {v : V // v ∉ Set.range emb} ≃ V :=
    Equiv.ofBijective (Sum.elim emb Subtype.val) ⟨by
      rintro (w₁ | ⟨v₁, hv₁⟩) (w₂ | ⟨v₂, hv₂⟩) h
      · exact congrArg Sum.inl (emb.injective h)
      · exact False.elim (hv₂ ⟨w₁, h⟩)
      · exact False.elim (hv₁ ⟨w₂, h.symm⟩)
      · exact congrArg Sum.inr (Subtype.ext h),
      fun v ↦ by
        classical
        by_cases hv : v ∈ Set.range emb
        · obtain ⟨w, rfl⟩ := hv; exact ⟨Sum.inl w, rfl⟩
        · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩⟩
  { e with
    map_rel_iff' := by
      rintro (w₁ | ⟨u₁, hu₁⟩) (w₂ | ⟨u₂, hu₂⟩)
      · change (H.map emb).Adj (emb w₁) (emb w₂) ↔
          (H ⊕g (⊥ : SimpleGraph {v : V // v ∉ Set.range emb})).Adj (Sum.inl w₁) (Sum.inl w₂)
        rw [SimpleGraph.sum_adj_inl, SimpleGraph.map_adj_apply]
      · change (H.map emb).Adj (emb w₁) u₂ ↔
          (H ⊕g (⊥ : SimpleGraph {v : V // v ∉ Set.range emb})).Adj (Sum.inl w₁) (Sum.inr ⟨u₂, hu₂⟩)
        rw [SimpleGraph.map_adj]
        exact ⟨fun ⟨_, b, _, _, hb⟩ ↦ False.elim (hu₂ ⟨b, hb⟩), fun h ↦ by simp at h⟩
      · change (H.map emb).Adj u₁ (emb w₂) ↔
          (H ⊕g (⊥ : SimpleGraph {v : V // v ∉ Set.range emb})).Adj (Sum.inr ⟨u₁, hu₁⟩) (Sum.inl w₂)
        rw [SimpleGraph.map_adj]
        exact ⟨fun ⟨a, _, _, ha, _⟩ ↦ False.elim (hu₁ ⟨a, ha⟩), fun h ↦ by simp at h⟩
      · change (H.map emb).Adj u₁ u₂ ↔
          (H ⊕g (⊥ : SimpleGraph {v : V // v ∉ Set.range emb})).Adj
            (Sum.inr ⟨u₁, hu₁⟩) (Sum.inr ⟨u₂, hu₂⟩)
        rw [SimpleGraph.sum_adj_inr, SimpleGraph.bot_adj, SimpleGraph.map_adj, iff_false]
        rintro ⟨a, _, _, ha, _⟩
        exact hu₁ ⟨a, ha⟩ }

/-- Subgraph upper bound on `diagNu` along an injective graph homomorphism `f : H →g G`:
$v_G(k) \le v_H(k) + 2 (|V| - |W|) (k - 1)$ for every `1 ≤ k`. -/
theorem diagNu_le_of_injective_hom {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H →g G) (hf : Function.Injective f) (K : Type*) [CommRing K]
    [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ diagNu H K k + 2 * (Fintype.card V - Fintype.card W) * (k - 1) := by
  classical
  let emb : W ↪ V := ⟨f, hf⟩
  have hle : H.map emb ≤ G := by
    rintro u v ⟨-, a, b, hab, rfl, rfl⟩
    exact f.map_adj hab
  let iso := mapIsoSumBotCompl H emb
  have hcard_sum :
      Fintype.card W + Fintype.card {v : V // v ∉ Set.range emb} = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr iso.toEquiv
  have hcard_compl :
      Fintype.card {v : V // v ∉ Set.range emb} = Fintype.card V - Fintype.card W := by omega
  calc
    diagNu G K k ≤ diagNu (H.map emb) K k := diagNu_anti K hle hk
    _ = diagNu (H ⊕g (⊥ : SimpleGraph {v : V // v ∉ Set.range emb})) K k :=
      (Iso.diagNu_eq iso K k).symm
    _ = diagNu H K k + diagNu (⊥ : SimpleGraph {v : V // v ∉ Set.range emb}) K k :=
      diagNu_sum H _ K hk
    _ = diagNu H K k + 2 * (Fintype.card V - Fintype.card W) * (k - 1) := by
      rw [diagNu_bot K hk, hcard_compl]

/-- Subgraph upper bound on `diagFThreshold` along an injective graph homomorphism `f : H →g G`:
$c_G(\mathfrak{m}) \le c_H(\mathfrak{m}') + 2 (|V| - |W|)$. -/
theorem diagFThreshold_le_of_injective_hom {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : H →g G) (hf : Function.Injective f) (K : Type*)
    [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤
      diagFThreshold H K + 2 * ((Fintype.card V : ℝ) - (Fintype.card W : ℝ)) := by
  classical
  let emb : W ↪ V := ⟨f, hf⟩
  have hle : H.map emb ≤ G := by
    rintro u v ⟨-, a, b, hab, rfl, rfl⟩
    exact f.map_adj hab
  let iso := mapIsoSumBotCompl H emb
  have hcard_sum :
      Fintype.card W + Fintype.card {v : V // v ∉ Set.range emb} = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr iso.toEquiv
  have hcard_le : Fintype.card W ≤ Fintype.card V := by omega
  have hcard_compl :
      (Fintype.card {v : V // v ∉ Set.range emb} : ℝ) =
        (Fintype.card V : ℝ) - (Fintype.card W : ℝ) := by
    have hnat : Fintype.card {v : V // v ∉ Set.range emb} = Fintype.card V - Fintype.card W := by
      omega
    rw [hnat, Nat.cast_sub hcard_le]
  calc
    diagFThreshold G K ≤ diagFThreshold (H.map emb) K := diagFThreshold_anti K hle
    _ = diagFThreshold (H ⊕g (⊥ : SimpleGraph {v : V // v ∉ Set.range emb})) K :=
      (Iso.diagFThreshold_eq iso K).symm
    _ = diagFThreshold H K + diagFThreshold (⊥ : SimpleGraph {v : V // v ∉ Set.range emb}) K :=
      diagFThreshold_sum H _ K
    _ = diagFThreshold H K + 2 * ((Fintype.card V : ℝ) - (Fintype.card W : ℝ)) := by
      rw [diagFThreshold_bot K, hcard_compl]

/-- Subgraph upper bound on `diagNu` for `f : SimpleGraph.Copy H G`. -/
theorem diagNu_le_of_copy {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : SimpleGraph.Copy H G) (K : Type*) [CommRing K] [Nontrivial K]
    {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ diagNu H K k + 2 * (Fintype.card V - Fintype.card W) * (k - 1) :=
  diagNu_le_of_injective_hom f.toHom f.injective K hk

/-- Subgraph upper bound on `diagFThreshold` for `f : SimpleGraph.Copy H G`. -/
theorem diagFThreshold_le_of_copy {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : SimpleGraph.Copy H G) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤
      diagFThreshold H K + 2 * ((Fintype.card V : ℝ) - (Fintype.card W : ℝ)) :=
  diagFThreshold_le_of_injective_hom f.toHom f.injective K

/-- Subgraph upper bound on `diagNu` when `SimpleGraph.IsContained H G`. -/
theorem diagNu_le_of_isContained {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : SimpleGraph.IsContained H G) (K : Type*) [CommRing K] [Nontrivial K]
    {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ diagNu H K k + 2 * (Fintype.card V - Fintype.card W) * (k - 1) := by
  obtain ⟨f⟩ := h
  exact diagNu_le_of_copy f K hk

/-- Subgraph upper bound on `diagFThreshold` when `SimpleGraph.IsContained H G`. -/
theorem diagFThreshold_le_of_isContained {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : SimpleGraph.IsContained H G) (K : Type*) [CommRing K]
    [Nontrivial K] :
    diagFThreshold G K ≤
      diagFThreshold H K + 2 * ((Fintype.card V : ℝ) - (Fintype.card W : ℝ)) := by
  obtain ⟨f⟩ := h
  exact diagFThreshold_le_of_copy f K

/-- Subgraph upper bound on `diagNu` along a graph embedding `f : H ↪g G`. -/
theorem diagNu_le_of_embedding {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H ↪g G) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ}
    (hk : 1 ≤ k) :
    diagNu G K k ≤ diagNu H K k + 2 * (Fintype.card V - Fintype.card W) * (k - 1) :=
  diagNu_le_of_injective_hom f.toHom f.injective K hk

/-- Subgraph upper bound on `diagFThreshold` along a graph embedding `f : H ↪g G`. -/
theorem diagFThreshold_le_of_embedding {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H ↪g G) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤
      diagFThreshold H K + 2 * ((Fintype.card V : ℝ) - (Fintype.card W : ℝ)) :=
  diagFThreshold_le_of_injective_hom f.toHom f.injective K

/-- Subgraph upper bound on `diagNu` for any `H : G.Subgraph` (with `[Fintype H.verts]`):
$v_G(k) \le v_H(k) + 2 (|V| - |V(H)|) (k - 1)$ for `1 ≤ k`. -/
theorem diagNu_le_subgraph_card {V : Type*} [Fintype V] {G : SimpleGraph V} (H : G.Subgraph)
    [Fintype H.verts] (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ diagNu H.coe K k + 2 * (Fintype.card V - Fintype.card H.verts) * (k - 1) :=
  diagNu_le_of_injective_hom H.hom H.hom_injective K hk

/-- Subgraph upper bound on `diagFThreshold` for any `H : G.Subgraph` (with `[Fintype H.verts]`):
$c_G(\mathfrak{m}) \le c_H(\mathfrak{m}') + 2 (|V| - |V(H)|)$. -/
theorem diagFThreshold_le_subgraph_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) [Fintype H.verts] (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤
      diagFThreshold H.coe K + 2 * ((Fintype.card V : ℝ) - (Fintype.card H.verts : ℝ)) :=
  diagFThreshold_le_of_injective_hom H.hom H.hom_injective K

/-- Subgraph upper bound on `diagNu` for any `H : G.Subgraph` using `Nat.card H.verts` (requiring
no decidability assumptions on `H.verts`). -/
theorem diagNu_le_subgraph {V : Type*} [Fintype V] {G : SimpleGraph V} (H : G.Subgraph)
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ diagNu H.coe K k + 2 * (Fintype.card V - Nat.card H.verts) * (k - 1) := by
  classical
  let _ : Fintype H.verts := Fintype.ofFinite H.verts
  simpa only [Nat.card_eq_fintype_card] using diagNu_le_subgraph_card H K hk

/-- Subgraph upper bound on `diagFThreshold` for any `H : G.Subgraph` using `Nat.card H.verts`
(requiring no decidability assumptions on `H.verts`). -/
theorem diagFThreshold_le_subgraph {V : Type*} [Fintype V] {G : SimpleGraph V} (H : G.Subgraph)
    (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤
      diagFThreshold H.coe K + 2 * ((Fintype.card V : ℝ) - (Nat.card H.verts : ℝ)) := by
  classical
  let _ : Fintype H.verts := Fintype.ofFinite H.verts
  simpa only [Nat.card_eq_fintype_card] using diagFThreshold_le_subgraph_card H K

/-- Subgraph upper bound on `diagNu` for any `H : G.Subgraph` using `H.verts.ncard`. -/
theorem diagNu_le_subgraph_ncard {V : Type*} [Fintype V] {G : SimpleGraph V} (H : G.Subgraph)
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ diagNu H.coe K k + 2 * (Fintype.card V - H.verts.ncard) * (k - 1) := by
  rw [← Nat.card_coe_set_eq]
  exact diagNu_le_subgraph H K hk

/-- Subgraph upper bound on `diagFThreshold` for any `H : G.Subgraph` using `H.verts.ncard`. -/
theorem diagFThreshold_le_subgraph_ncard {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤
      diagFThreshold H.coe K + 2 * ((Fintype.card V : ℝ) - (H.verts.ncard : ℝ)) := by
  rw [← Nat.card_coe_set_eq]
  exact diagFThreshold_le_subgraph H K

/-- Induced-subgraph upper bound on `diagNu` for `s : Set V` (with `[Fintype s]`):
$v_G(k) \le v_{G[s]}(k) + 2 (|V| - |s|) (k - 1)$ for `1 ≤ k`. -/
theorem diagNu_le_induce_card {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Set V) [Fintype s]
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ diagNu (G.induce s) K k + 2 * (Fintype.card V - Fintype.card s) * (k - 1) :=
  diagNu_le_of_embedding (SimpleGraph.Embedding.induce s) K hk

/-- Induced-subgraph upper bound on `diagFThreshold` for `s : Set V` (with `[Fintype s]`):
$c_G(\mathfrak{m}) \le c_{G[s]}(\mathfrak{m}') + 2 (|V| - |s|)$. -/
theorem diagFThreshold_le_induce_card {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Set V)
    [Fintype s] (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤
      diagFThreshold (G.induce s) K + 2 * ((Fintype.card V : ℝ) - (Fintype.card s : ℝ)) :=
  diagFThreshold_le_of_embedding (SimpleGraph.Embedding.induce s) K

/-- Induced-subgraph upper bound on `diagNu` for `s : Set V` using `s.ncard`. -/
theorem diagNu_le_induce {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Set V) (K : Type*)
    [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ diagNu (G.induce s) K k + 2 * (Fintype.card V - s.ncard) * (k - 1) := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact diagNu_le_induce_card G s K hk

/-- Induced-subgraph upper bound on `diagFThreshold` for `s : Set V` using `s.ncard`. -/
theorem diagFThreshold_le_induce {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Set V)
    (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤
      diagFThreshold (G.induce s) K + 2 * ((Fintype.card V : ℝ) - (s.ncard : ℝ)) := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact diagFThreshold_le_induce_card G s K

/-- Induced-subgraph upper bound on `diagNu` for `s : Finset V`. -/
theorem diagNu_le_induce_finset {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V)
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ diagNu (G.induce (s : Set V)) K k + 2 * (Fintype.card V - s.card) * (k - 1) := by
  simpa only [Set.ncard_coe_finset] using diagNu_le_induce G (s : Set V) K hk

/-- Induced-subgraph upper bound on `diagFThreshold` for `s : Finset V`. -/
theorem diagFThreshold_le_induce_finset {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V)
    (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤
      diagFThreshold (G.induce (s : Set V)) K + 2 * ((Fintype.card V : ℝ) - (s.card : ℝ)) := by
  simpa only [Set.ncard_coe_finset] using diagFThreshold_le_induce G (s : Set V) K

/-- Spanning-subgraph monotonicity of `diagNu` for `H : G.Subgraph` with `H.IsSpanning`. -/
theorem diagNu_le_of_isSpanning {V : Type*} [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    (hH : H.IsSpanning) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ diagNu H.coe K k := by
  let _ : Fintype V := Fintype.ofFinite V
  have hle := diagNu_le_subgraph H K hk
  have hcard : Nat.card H.verts = Fintype.card V := by
    rw [hH.verts_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
  simpa [hcard] using hle

/-- Spanning-subgraph monotonicity of `diagFThreshold` for `H : G.Subgraph` with `H.IsSpanning`. -/
theorem diagFThreshold_le_of_isSpanning {V : Type*} [Finite V] {G : SimpleGraph V}
    {H : G.Subgraph} (hH : H.IsSpanning) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤ diagFThreshold H.coe K := by
  let _ : Fintype V := Fintype.ofFinite V
  have hle := diagFThreshold_le_subgraph H K
  have hcard : Nat.card H.verts = Fintype.card V := by
    rw [hH.verts_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
  simpa [hcard] using hle

end SubgraphBounds

/-! ### 3. Matching Number, Perfect Matchings, and Matching Upper Bound -/

section Matchings

/-- The matching number $\mathrm{m}(G)$ of a finite simple graph `G`: the maximum edge cardinality
of a matching `M : G.Subgraph`. -/
@[expose] noncomputable def matchingNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m}

/-- Definitional formula for `matchingNum`. -/
theorem matchingNum_def {V : Type*} (G : SimpleGraph V) :
    matchingNum G = sSup {m : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m} := rfl

private theorem card_fiber_toEdge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M : G.Subgraph} [Fintype M.verts] (hM : M.IsMatching) (e : M.edgeSet) :
    (Finset.univ.filter (fun x : M.verts ↦ hM.toEdge x = e)).card = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.Subgraph.mem_edgeSet] at he
    have hpre := hM.toEdge_preimage_singleton he
    have hfin : Finset.univ.filter (fun x : M.verts ↦ hM.toEdge x = ⟨s(u, v), he⟩) =
        ({⟨u, he.fst_mem⟩, ⟨v, he.snd_mem⟩} : Finset M.verts) := by
      ext x
      have hx := Set.ext_iff.mp hpre x
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff] using hx
    have hne : (⟨u, he.fst_mem⟩ : M.verts) ≠ ⟨v, he.snd_mem⟩ :=
      fun h ↦ (M.adj_sub he).ne (congrArg Subtype.val h)
    rw [hfin, Finset.card_pair hne]

/-- In a finite graph `G`, the vertex support of any matching `M : G.Subgraph` has cardinality
twice its edge cardinality: `M.verts.ncard = 2 * M.edgeSet.ncard`. -/
theorem verts_ncard_eq_two_mul_edgeSet_ncard_of_isMatching {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  let _ : Fintype M.verts := Fintype.ofFinite M.verts
  let _ : Fintype M.edgeSet := Fintype.ofFinite M.edgeSet
  have hfib : Fintype.card M.verts = 2 * Fintype.card M.edgeSet := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise
        (f := hM.toEdge) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hsum : (∑ e ∈ (Finset.univ : Finset M.edgeSet),
        (Finset.univ.filter (fun x : M.verts ↦ hM.toEdge x = e)).card) =
        ∑ _e ∈ (Finset.univ : Finset M.edgeSet), 2 :=
      Finset.sum_congr rfl fun e _ ↦ card_fiber_toEdge hM e
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [← Nat.card_coe_set_eq M.verts, Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq M.edgeSet, Nat.card_eq_fintype_card, hfib]

/-- Every matching `M` in a finite graph `G` satisfies `2 * M.edgeSet.ncard ≤ Fintype.card V`. -/
theorem two_mul_edgeSet_ncard_le_card_of_isMatching {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    2 * M.edgeSet.ncard ≤ Fintype.card V := by
  rw [← verts_ncard_eq_two_mul_edgeSet_ncard_of_isMatching hM]
  exact (Set.ncard_le_ncard (Set.subset_univ M.verts)).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- Nonemptiness of the defining set of `matchingNum G` (witnessed by `⊥ : G.Subgraph`). -/
theorem matchingNumSet_nonempty {V : Type*} (G : SimpleGraph V) :
    {m : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m}.Nonempty :=
  ⟨0, ⊥, fun _ hv ↦ False.elim hv, by simp⟩

/-- Boundedness above of the defining set of `matchingNum G` by `Nat.card V / 2`. -/
theorem matchingNumSet_bddAbove {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m} := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V / 2, ?_⟩
  rintro m ⟨M, hM, rfl⟩
  have h2 := two_mul_edgeSet_ncard_le_card_of_isMatching hM
  omega

/-- Every matching `M` in `G` has at most `matchingNum G` edges. -/
theorem edgeSet_ncard_le_matchingNum {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ matchingNum G :=
  le_csSup (matchingNumSet_bddAbove G) ⟨M, hM, rfl⟩

/-- Attainment of `matchingNum G`: every finite simple graph `G` admits a maximum matching `M` with
`M.edgeSet.ncard = matchingNum G` and `M.verts.ncard = 2 * matchingNum G`. -/
theorem exists_isMatching_matchingNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph,
      M.IsMatching ∧ M.edgeSet.ncard = matchingNum G ∧ M.verts.ncard = 2 * matchingNum G := by
  obtain ⟨M, hM, hcard⟩ := Nat.sSup_mem (matchingNumSet_nonempty G) (matchingNumSet_bddAbove G)
  have hcard' : M.edgeSet.ncard = matchingNum G := hcard
  exact ⟨M, hM, hcard', by rw [verts_ncard_eq_two_mul_edgeSet_ncard_of_isMatching hM, hcard']⟩

/-- Equivalence of `matchingNum G` with `Finset.sup` over the finite subtype of matchings of `G`. -/
theorem matchingNum_eq_finsetSup {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype {M : G.Subgraph // M.IsMatching}] :
    matchingNum G =
      (Finset.univ : Finset {M : G.Subgraph // M.IsMatching}).sup
        (fun M ↦ M.1.edgeSet.ncard) := by
  refine le_antisymm ?_ (Finset.sup_le fun M _ ↦ edgeSet_ncard_le_matchingNum M.2)
  obtain ⟨M, hM, hcard, -⟩ := exists_isMatching_matchingNum G
  rw [← hcard]
  exact Finset.le_sup (f := fun N : {M : G.Subgraph // M.IsMatching} ↦ N.1.edgeSet.ncard)
    (Finset.mem_univ ⟨M, hM⟩)

/-- Equivalence of `matchingNum G` with `Finset.sup` over `Finset.univ.filter Subgraph.IsMatching`
when decidability instances are available. -/
theorem matchingNum_eq_finsetSup_filter {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred (SimpleGraph.Subgraph.IsMatching (G := G))] :
    matchingNum G =
      (Finset.univ.filter (SimpleGraph.Subgraph.IsMatching (G := G))).sup
        (fun M ↦ M.edgeSet.ncard) := by
  refine le_antisymm ?_
    (Finset.sup_le fun M hM ↦ edgeSet_ncard_le_matchingNum (Finset.mem_filter.mp hM).2)
  obtain ⟨M, hM, hcard, -⟩ := exists_isMatching_matchingNum G
  rw [← hcard]
  exact Finset.le_sup (f := fun N : G.Subgraph ↦ N.edgeSet.ncard)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩)

/-- Twice the matching number of `G` is at most `Fintype.card V`. -/
theorem two_mul_matchingNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    2 * matchingNum G ≤ Fintype.card V := by
  obtain ⟨M, hM, hcard, -⟩ := exists_isMatching_matchingNum G
  rw [← hcard]
  exact two_mul_edgeSet_ncard_le_card_of_isMatching hM

/-- The matching number of `G` is at most `Fintype.card V / 2`. -/
theorem matchingNum_le_card_div_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    matchingNum G ≤ Fintype.card V / 2 := by
  have h := two_mul_matchingNum_le_card G; omega

/-- The matching number of `G` is at most `Fintype.card V`. -/
theorem matchingNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    matchingNum G ≤ Fintype.card V := by
  have h := two_mul_matchingNum_le_card G; omega

/-- Subgraph monotonicity of `matchingNum`: if `H ≤ G`, then `matchingNum H ≤ matchingNum G`. -/
theorem matchingNum_mono {V : Type*} [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    matchingNum H ≤ matchingNum G := by
  obtain ⟨M, hM, hcard, -⟩ := exists_isMatching_matchingNum H
  have heq : (M.map (SimpleGraph.Hom.ofLE hHG)).edgeSet = M.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v => simp
  rw [← hcard, ← heq]
  exact edgeSet_ncard_le_matchingNum (hM.map_ofLE hHG)

/-- The matching number of the edgeless graph `⊥` is `0`. -/
@[simp]
theorem matchingNum_bot (V : Type*) : matchingNum (⊥ : SimpleGraph V) = 0 := by
  rw [matchingNum_def]
  refine le_antisymm (csSup_le (matchingNumSet_nonempty _) fun m hm ↦ ?_) (Nat.zero_le _)
  rcases hm with ⟨M, -, rfl⟩
  have hemp : M.edgeSet = ∅ := by
    ext e; induction e using Sym2.ind with | _ u v => exact ⟨fun h ↦ M.adj_sub h, False.elim⟩
  simp [hemp]

/-- If `M` is a perfect matching of `G`, then `2 * M.edgeSet.ncard = Fintype.card V` and
`M.edgeSet.ncard = matchingNum G = Fintype.card V / 2`. -/
theorem edgeSet_ncard_eq_matchingNum_of_isPerfectMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    2 * M.edgeSet.ncard = Fintype.card V ∧
      M.edgeSet.ncard = matchingNum G ∧
      matchingNum G = Fintype.card V / 2 := by
  have h2 : 2 * M.edgeSet.ncard = Fintype.card V := by
    rw [← verts_ncard_eq_two_mul_edgeSet_ncard_of_isMatching hM.1, hM.2.verts_eq_univ,
      Set.ncard_univ, Nat.card_eq_fintype_card]
  have hle1 : M.edgeSet.ncard ≤ matchingNum G := edgeSet_ncard_le_matchingNum hM.1
  have hle2 : 2 * matchingNum G ≤ Fintype.card V := two_mul_matchingNum_le_card G
  refine ⟨h2, by omega, by omega⟩

/-- Exact $v$-function of a finite graph admitting a perfect matching `M`:
$v_G(k) = |V| (k - 1)$ for every `1 ≤ k`. -/
theorem diagNu_of_isPerfectMatching {V : Type*} [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = Fintype.card V * (k - 1) := by
  classical
  refine le_antisymm ?_ (card_mul_pred_le_diagNu G K hk)
  rw [diagNu_le_iff G K hk, varsMaximalIdeal_pow_le_iff]
  intro d hd
  let _ : Fintype M.edgeSet := Fintype.ofFinite M.edgeSet
  let toE : V → M.edgeSet := fun v ↦ hM.1.toEdge ⟨v, hM.2 v⟩
  let col : V → ℕ := fun v ↦ d (Sum.inl v) + d (Sum.inr v)
  have hfib_eq : ∀ u v : V, (huv : M.Adj u v) →
      Finset.univ.filter (fun x : V ↦ toE x = ⟨s(u, v), huv⟩) = ({u, v} : Finset V) := by
    intro u v huv
    have hpre := hM.1.toEdge_preimage_singleton huv
    ext x
    have hx := Set.ext_iff.mp hpre ⟨x, hM.2 x⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, toE, Set.mem_preimage,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Subtype.mk.injEq] using hx
  have hfib_card : ∀ e : M.edgeSet, (Finset.univ.filter (fun x : V ↦ toE x = e)).card = 2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.Subgraph.mem_edgeSet] at he
      rw [hfib_eq u v he, Finset.card_pair (M.adj_sub he).ne]
  have hcard_V : Fintype.card V = ∑ _e ∈ (Finset.univ : Finset M.edgeSet), 2 := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise
        (f := toE) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun e _ ↦ hfib_card e
  have hdeg_sum :
      (∑ e ∈ (Finset.univ : Finset M.edgeSet),
        ∑ x ∈ Finset.univ.filter (fun x : V ↦ toE x = e), col x) = d.degree := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), Finsupp.degree_eq_sum,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hlt :
      (∑ _e ∈ (Finset.univ : Finset M.edgeSet), 2 * (k - 1)) <
        ∑ e ∈ (Finset.univ : Finset M.edgeSet),
          ∑ x ∈ Finset.univ.filter (fun x : V ↦ toE x = e), col x := by
    rw [← Finset.sum_mul, ← hcard_V, hdeg_sum]; omega
  obtain ⟨⟨e, he⟩, -, he_lt⟩ := Finset.exists_lt_of_sum_lt hlt
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.Subgraph.mem_edgeSet] at he
    rw [hfib_eq u v he, Finset.sum_pair (M.adj_sub he).ne] at he_lt
    dsimp only [col] at he_lt
    exact monomial_mem_of_edge_sum_ge K (M.adj_sub he) d k (by omega)

/-- Exact diagonal $F$-threshold of a finite graph admitting a perfect matching `M`:
$c_G(\mathfrak{m}) = |V|$. -/
theorem diagFThreshold_of_isPerfectMatching {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = (Fintype.card V : ℝ) :=
  diagFThreshold_eq_of_diagNu_eq G K (fun hk ↦ diagNu_of_isPerfectMatching hM K hk)

/-- Exact $v$-function of a finite graph with a perfect matching (`∃ M, M.IsPerfectMatching`):
$v_G(k) = |V| (k - 1)$ for every `1 ≤ k`. -/
theorem diagNu_of_exists_isPerfectMatching {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hpm : ∃ M : G.Subgraph, M.IsPerfectMatching) (K : Type*) [CommRing K] [Nontrivial K]
    {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = Fintype.card V * (k - 1) := by
  obtain ⟨M, hM⟩ := hpm
  exact diagNu_of_isPerfectMatching hM K hk

/-- Exact diagonal $F$-threshold of a finite graph with a perfect matching
(`∃ M, M.IsPerfectMatching`): $c_G(\mathfrak{m}) = |V|$. -/
theorem diagFThreshold_of_exists_isPerfectMatching {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hpm : ∃ M : G.Subgraph, M.IsPerfectMatching) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = (Fintype.card V : ℝ) := by
  obtain ⟨M, hM⟩ := hpm
  exact diagFThreshold_of_isPerfectMatching hM K

private theorem isPerfectMatching_top_coe_of_isMatching {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    (⊤ : M.coe.Subgraph).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  rintro ⟨v, hv⟩
  obtain ⟨w, hvw, huniq⟩ := hM hv
  refine ⟨⟨w, M.edge_vert hvw.symm⟩, by simp [hvw], ?_⟩
  rintro ⟨y, _⟩ hvy
  simp only [SimpleGraph.Subgraph.top_adj, SimpleGraph.Subgraph.coe_adj] at hvy
  exact Subtype.ext (huniq y hvy)

/-- For any matching `M : G.Subgraph` in a finite graph `G` and any `1 ≤ k`,
`diagNu G K k ≤ 2 * (Fintype.card V - M.edgeSet.ncard) * (k - 1)`. -/
theorem diagNu_le_two_mul_card_sub_edgeSet_ncard_of_isMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) (K : Type*) [CommRing K]
    [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ 2 * (Fintype.card V - M.edgeSet.ncard) * (k - 1) := by
  classical
  let _ : Fintype M.verts := Fintype.ofFinite M.verts
  have hM_nu : diagNu M.coe K k = Fintype.card M.verts * (k - 1) :=
    diagNu_of_isPerfectMatching (isPerfectMatching_top_coe_of_isMatching hM) K hk
  have hverts : Fintype.card M.verts = 2 * M.edgeSet.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact verts_ncard_eq_two_mul_edgeSet_ncard_of_isMatching hM
  have h2le : 2 * M.edgeSet.ncard ≤ Fintype.card V :=
    two_mul_edgeSet_ncard_le_card_of_isMatching hM
  have hsub := diagNu_le_subgraph_card M K hk
  rw [hM_nu, hverts] at hsub
  have harith : 2 * M.edgeSet.ncard + 2 * (Fintype.card V - 2 * M.edgeSet.ncard) =
      2 * (Fintype.card V - M.edgeSet.ncard) := by omega
  exact hsub.trans_eq (by rw [← add_mul, harith])

/-- For any matching `M : G.Subgraph` in a finite graph `G`,
`diagFThreshold G K ≤ 2 * ((Fintype.card V : ℝ) - (M.edgeSet.ncard : ℝ))`. -/
theorem diagFThreshold_le_two_mul_card_sub_edgeSet_ncard_of_isMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) (K : Type*) [CommRing K]
    [Nontrivial K] :
    diagFThreshold G K ≤ 2 * ((Fintype.card V : ℝ) - (M.edgeSet.ncard : ℝ)) := by
  have hle := diagFThreshold_le_of_diagNu_le G K
    (fun hk ↦ diagNu_le_two_mul_card_sub_edgeSet_ncard_of_isMatching hM K hk)
  have hcard : M.edgeSet.ncard ≤ Fintype.card V := by
    have h2 := two_mul_edgeSet_ncard_le_card_of_isMatching hM; omega
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hcard] using hle

/-- Matching upper bound on `diagNu`: for every finite graph `G` and `1 ≤ k`,
$v_G(k) \le 2 (|V| - \mathrm{m}(G)) (k - 1)$. -/
theorem diagNu_le_two_mul_card_sub_matchingNum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ 2 * (Fintype.card V - matchingNum G) * (k - 1) := by
  obtain ⟨M, hM, hcard, -⟩ := exists_isMatching_matchingNum G
  rw [← hcard]
  exact diagNu_le_two_mul_card_sub_edgeSet_ncard_of_isMatching hM K hk

/-- Matching upper bound on the diagonal $F$-threshold: for every finite graph `G`,
$c_G(\mathfrak{m}) \le 2 (|V| - \mathrm{m}(G))$. -/
theorem diagFThreshold_le_two_mul_card_sub_matchingNum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤ 2 * ((Fintype.card V : ℝ) - (matchingNum G : ℝ)) := by
  obtain ⟨M, hM, hcard, -⟩ := exists_isMatching_matchingNum G
  rw [← hcard]
  exact diagFThreshold_le_two_mul_card_sub_edgeSet_ncard_of_isMatching hM K

end Matchings

/-! ### 4. Gallai's Identity, König's Theorem, and Bipartite Graphs -/

section BipartiteGraphs

/-- Upper bound `G.indepNum ≤ Fintype.card V` for any finite graph `G`. -/
theorem indepNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.indepNum ≤ Fintype.card V := by
  rw [← G.cliqueNum_compl, ← Nat.card_eq_fintype_card]
  exact Gᶜ.cliqueNum_le_natCard

/-- Gallai's complementation identity in `ℕ∞`: for any finite simple graph `G`,
`G.vertexCoverNum = ((Fintype.card V - G.indepNum : ℕ) : ℕ∞)`. -/
theorem vertexCoverNum_eq_card_sub_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum = ((Fintype.card V - G.indepNum : ℕ) : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA⟩ := G.exists_isNIndepSet_indepNum
    have hcov : G.IsVertexCover (A : Set V)ᶜ :=
      SimpleGraph.isVertexCover_compl.mpr hA.isIndepSet
    have henc : ((A : Set V)ᶜ).encard = ((Fintype.card V - G.indepNum : ℕ) : ℕ∞) := by
      have hcoe : ((Aᶜ : Finset V) : Set V) = (A : Set V)ᶜ := Finset.coe_compl A
      rw [← hcoe, ← (Set.toFinite ((Aᶜ : Finset V) : Set V)).cast_ncard_eq,
        Set.ncard_coe_finset, Finset.card_compl, hA.card_eq]
    exact hcov.vertexCoverNum_le.trans_eq henc
  · obtain ⟨C, hC_eq, hC⟩ := G.vertexCoverNum_exists
    have hind : G.IsIndepSet (Cᶜ.toFinset : Set V) := by
      rw [Set.coe_toFinset]
      exact SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr hC
    have hle_ind : Cᶜ.toFinset.card ≤ G.indepNum := hind.card_le_indepNum
    have hcompl_card : C.toFinset.card + Cᶜ.toFinset.card = Fintype.card V := by
      rw [Set.toFinset_compl, Finset.card_compl]
      exact Nat.add_sub_of_le (Finset.card_le_univ _)
    have hsub_le : Fintype.card V - G.indepNum ≤ C.toFinset.card := by omega
    have henc : C.encard = (C.toFinset.card : ℕ∞) := by
      rw [← (Set.toFinite C).cast_ncard_eq, Set.ncard_eq_toFinset_card' C]
    rw [← hC_eq, henc]
    exact Nat.cast_le.mpr hsub_le

/-- Gallai's complementation identity in `ℕ`: `G.indepNum + G.vertexCoverNum.toNat = Fintype.card V`
for every finite simple graph `G`. -/
theorem indepNum_add_toNat_vertexCoverNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.indepNum + G.vertexCoverNum.toNat = Fintype.card V := by
  rw [vertexCoverNum_eq_card_sub_indepNum, ENat.toNat_natCast]
  have hle := indepNum_le_card G
  omega

/-- Weak matching–cover bound in `ℕ`: `matchingNum G ≤ G.vertexCoverNum.toNat` for any finite
graph `G`. -/
theorem matchingNum_le_toNat_vertexCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    matchingNum G ≤ G.vertexCoverNum.toNat := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨M, hM, hcard, -⟩ := exists_isMatching_matchingNum G
  have henc := hM.encard_edgeSet_le_vertexCoverNum
  rw [← (Set.toFinite M.edgeSet).cast_ncard_eq, hcard,
    vertexCoverNum_eq_card_sub_indepNum] at henc
  rw [vertexCoverNum_eq_card_sub_indepNum, ENat.toNat_natCast]
  exact Nat.cast_le.mp henc

/-- König's matching–vertex-cover theorem in `ℕ∞` for finite bipartite graphs: if `G.IsBipartite`,
then `G.vertexCoverNum = (matchingNum G : ℕ∞)`. -/
theorem vertexCoverNum_eq_matchingNum_of_isBipartite {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    G.vertexCoverNum = (matchingNum G : ℕ∞) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨M, _, hM, hmax, -, -, htau⟩ := hG.exists_maximum_isMatching_vertexCoverNum
  obtain ⟨M₀, hM₀, hcard₀, -⟩ := exists_isMatching_matchingNum G
  have hle₁ : M.edgeSet.ncard ≤ matchingNum G := edgeSet_ncard_le_matchingNum hM
  have hle₂ : matchingNum G ≤ M.edgeSet.ncard := by
    have henc : (M₀.edgeSet.ncard : ℕ∞) ≤ (M.edgeSet.ncard : ℕ∞) := by
      rw [(Set.toFinite M₀.edgeSet).cast_ncard_eq, (Set.toFinite M.edgeSet).cast_ncard_eq]
      exact hmax M₀ hM₀
    rw [← hcard₀]
    exact Nat.cast_le.mp henc
  rw [htau, ← (Set.toFinite M.edgeSet).cast_ncard_eq, le_antisymm hle₁ hle₂]

/-- König's identity for finite bipartite graphs (additive form): if `G.IsBipartite`, then
`G.indepNum + matchingNum G = Fintype.card V`. -/
theorem indepNum_add_matchingNum_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    G.indepNum + matchingNum G = Fintype.card V := by
  have hgal := indepNum_add_toNat_vertexCoverNum G
  rw [vertexCoverNum_eq_matchingNum_of_isBipartite hG, ENat.toNat_natCast] at hgal
  exact hgal

/-- König's identity for finite bipartite graphs: if `G.IsBipartite`, then
$\alpha(G) = |V| - \mathrm{m}(G)$. -/
theorem indepNum_eq_card_sub_matchingNum_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    G.indepNum = Fintype.card V - matchingNum G := by
  have h := indepNum_add_matchingNum_of_isBipartite hG
  omega

/-- Exact $v$-function of a finite bipartite graph `G`:
$v_G(k) = 2 \alpha(G) (k - 1)$ for every `1 ≤ k`. -/
theorem diagNu_bipartite {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsBipartite)
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = 2 * G.indepNum * (k - 1) := by
  let _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ (two_mul_indepNum_mul_pred_le_diagNu G K hk)
  rw [indepNum_eq_card_sub_matchingNum_of_isBipartite hG]
  exact diagNu_le_two_mul_card_sub_matchingNum G K hk

/-- Exact $v$-function of a finite bipartite graph `G` in terms of `matchingNum G`:
$v_G(k) = 2 (|V| - \mathrm{m}(G)) (k - 1)$ for every `1 ≤ k`. -/
theorem diagNu_bipartite_matchingNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = 2 * (Fintype.card V - matchingNum G) * (k - 1) := by
  rw [diagNu_bipartite hG K hk, indepNum_eq_card_sub_matchingNum_of_isBipartite hG]

/-- Exact diagonal $F$-threshold of a finite bipartite graph `G`:
$c_G(\mathfrak{m}) = 2 \alpha(G)$. -/
theorem diagFThreshold_bipartite {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsBipartite)
    (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = (2 * G.indepNum : ℝ) := by
  have h := diagFThreshold_eq_of_diagNu_eq G K (fun hk ↦ diagNu_bipartite hG K hk)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

/-- Exact diagonal $F$-threshold of a finite bipartite graph `G` in terms of `matchingNum G`:
$c_G(\mathfrak{m}) = 2 (|V| - \mathrm{m}(G))$. -/
theorem diagFThreshold_bipartite_matchingNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = 2 * ((Fintype.card V : ℝ) - (matchingNum G : ℝ)) := by
  rw [diagFThreshold_bipartite hG K, indepNum_eq_card_sub_matchingNum_of_isBipartite hG,
    Nat.cast_sub (matchingNum_le_card G)]

end BipartiteGraphs

/-! ### 5. Exact Diagonal $F$-Thresholds of Cycles and Paths -/

section CyclesAndPaths

/-- Every path graph `SimpleGraph.pathGraph n` is bipartite. -/
theorem isBipartite_pathGraph (n : ℕ) : (SimpleGraph.pathGraph n).IsBipartite := by
  refine ⟨⟨fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩, fun {u v} huv heq ↦ ?_⟩⟩
  have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
  rcases SimpleGraph.pathGraph_adj.mp huv with h | h <;> omega

/-- Every even cycle graph `SimpleGraph.cycleGraph n` (`Even n`) is bipartite. -/
theorem isBipartite_cycleGraph_of_even {n : ℕ} (heven : Even n) :
    (SimpleGraph.cycleGraph n).IsBipartite := by
  obtain ⟨m, rfl⟩ := heven
  rcases m with _ | m
  · rw [Nat.add_zero, SimpleGraph.cycleGraph_zero_eq_bot]
    exact SimpleGraph.IsBipartite.bot (Fin 0)
  · refine ⟨⟨fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩, fun {u v} huv heq ↦ ?_⟩⟩
    have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
    have hstep : ∀ a b : Fin ((m + 1) + (m + 1)), (a - b).val = 1 → a.val % 2 ≠ b.val % 2 := by
      intro a b h
      rcases le_or_gt b a with hle | hlt
      · rw [Fin.sub_val_of_le hle] at h; omega
      · rw [Fin.coe_sub_iff_lt.mpr hlt] at h
        have ha := a.isLt; have hb := b.isLt; omega
    rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
    · exact hstep u v h hmod
    · exact hstep v u h hmod.symm

/-- Every even path graph `SimpleGraph.pathGraph n` (`Even n`) admits a perfect matching. -/
theorem exists_isPerfectMatching_pathGraph_of_even {n : ℕ} (heven : Even n) :
    ∃ M : (SimpleGraph.pathGraph n).Subgraph, M.IsPerfectMatching := by
  obtain ⟨m, rfl⟩ := heven
  let mate : Fin (m + m) → Fin (m + m) := fun v ↦
    ⟨if v.val % 2 = 0 then v.val + 1 else v.val - 1, by have hv := v.isLt; split_ifs <;> omega⟩
  have hmate_inv : ∀ v : Fin (m + m), mate (mate v) = v := fun v ↦ by
    ext; dsimp only [mate]; have hv := v.isLt; split_ifs <;> omega
  have hmate_adj : ∀ v : Fin (m + m), (SimpleGraph.pathGraph (m + m)).Adj v (mate v) := fun v ↦ by
    rw [SimpleGraph.pathGraph_adj]; dsimp only [mate]; have hv := v.isLt; split_ifs <;> omega
  refine ⟨{
    verts := Set.univ
    Adj := fun u v ↦ v = mate u
    adj_sub := fun {u v} huv ↦ huv ▸ hmate_adj u
    edge_vert := fun _ ↦ Set.mem_univ _
    symm := ⟨fun u v huv ↦ by rw [huv, hmate_inv]⟩ }, ?_⟩
  exact ⟨fun v _ ↦ ⟨mate v, rfl, fun _ hy ↦ hy⟩, fun _ ↦ Set.mem_univ _⟩

/-- Every even cycle graph `SimpleGraph.cycleGraph n` (`Even n`) admits a perfect matching. -/
theorem exists_isPerfectMatching_cycleGraph_of_even {n : ℕ} (heven : Even n) :
    ∃ M : (SimpleGraph.cycleGraph n).Subgraph, M.IsPerfectMatching := by
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_pathGraph_of_even heven
  refine ⟨M.map (SimpleGraph.Hom.ofLE SimpleGraph.pathGraph_le_cycleGraph),
    hM.1.map_ofLE SimpleGraph.pathGraph_le_cycleGraph, fun v ↦ ?_⟩
  simp [hM.2 v]

/-- Independence number of an even cycle graph `SimpleGraph.cycleGraph n` (`Even n`):
`(SimpleGraph.cycleGraph n).indepNum = n / 2`. -/
theorem indepNum_cycleGraph_of_even {n : ℕ} (heven : Even n) :
    (SimpleGraph.cycleGraph n).indepNum = n / 2 := by
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_cycleGraph_of_even heven
  have hmatch : matchingNum (SimpleGraph.cycleGraph n) = n / 2 := by
    simpa only [Fintype.card_fin] using (edgeSet_ncard_eq_matchingNum_of_isPerfectMatching hM).2.2
  rw [indepNum_eq_card_sub_matchingNum_of_isBipartite (isBipartite_cycleGraph_of_even heven),
    Fintype.card_fin, hmatch]
  obtain ⟨m, rfl⟩ := heven
  omega

/-- Exact $v$-function of an even cycle `SimpleGraph.cycleGraph n` (`Even n`, `1 ≤ k`):
$v_{C_n}(k) = n (k - 1)$. -/
theorem diagNu_cycleGraph_of_even {n : ℕ} (heven : Even n) (K : Type*) [CommRing K]
    [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu (SimpleGraph.cycleGraph n) K k = n * (k - 1) := by
  rw [diagNu_bipartite (isBipartite_cycleGraph_of_even heven) K hk,
    indepNum_cycleGraph_of_even heven]
  obtain ⟨m, rfl⟩ := heven
  have hdiv : 2 * ((m + m) / 2) = m + m := by omega
  rw [hdiv]

/-- Exact diagonal $F$-threshold of an even cycle `SimpleGraph.cycleGraph n` (`Even n`):
$c_{C_n}(\mathfrak{m}) = n$. -/
theorem diagFThreshold_cycleGraph_of_even {n : ℕ} (heven : Even n) (K : Type*) [CommRing K]
    [Nontrivial K] :
    diagFThreshold (SimpleGraph.cycleGraph n) K = (n : ℝ) :=
  diagFThreshold_eq_of_diagNu_eq (SimpleGraph.cycleGraph n) K
    (fun hk ↦ diagNu_cycleGraph_of_even heven K hk)

/-- Exact $v$-function of any cycle graph `SimpleGraph.cycleGraph n` for `3 ≤ n` and `1 ≤ k`:
$v_{C_n}(k) = n (k - 1)$. -/
theorem diagNu_cycleGraph {n : ℕ} (hn : 3 ≤ n) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ}
    (hk : 1 ≤ k) :
    diagNu (SimpleGraph.cycleGraph n) K k = n * (k - 1) := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact diagNu_cycleGraph_of_even heven K hk
  · exact diagNu_odd_cycle hn hodd K hk

/-- Exact diagonal $F$-threshold of any cycle graph `SimpleGraph.cycleGraph n` for `3 ≤ n`:
$c_{C_n}(\mathfrak{m}) = n$. -/
theorem diagFThreshold_cycleGraph {n : ℕ} (hn : 3 ≤ n) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold (SimpleGraph.cycleGraph n) K = (n : ℝ) := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact diagFThreshold_cycleGraph_of_even heven K
  · exact diagFThreshold_odd_cycle hn hodd K

/-- Exact matching number of the path graph `SimpleGraph.pathGraph n` for every `n : ℕ`:
`matchingNum (SimpleGraph.pathGraph n) = n / 2`. -/
@[simp]
theorem matchingNum_pathGraph (n : ℕ) : matchingNum (SimpleGraph.pathGraph n) = n / 2 := by
  refine le_antisymm ?_ ?_
  · simpa only [Fintype.card_fin] using matchingNum_le_card_div_two (SimpleGraph.pathGraph n)
  · rcases Nat.even_or_odd n with heven | ⟨m, rfl⟩
    · obtain ⟨M, hM⟩ := exists_isPerfectMatching_pathGraph_of_even heven
      have h := (edgeSet_ncard_eq_matchingNum_of_isPerfectMatching hM).2.2
      rw [Fintype.card_fin] at h
      exact h.ge
    · obtain ⟨M₀, hM₀⟩ := exists_isPerfectMatching_pathGraph_of_even (even_two_mul m)
      let emb : SimpleGraph.pathGraph (2 * m) →g SimpleGraph.pathGraph (2 * m + 1) :=
        { toFun := Fin.castLE (by omega)
          map_rel' := fun hab ↦ by
            simpa only [SimpleGraph.pathGraph_adj, Fin.val_castLE] using hab }
      have hinj : Function.Injective emb := Fin.castLE_injective (by omega)
      let M : (SimpleGraph.pathGraph (2 * m + 1)).Subgraph := M₀.map emb
      have hM : M.IsMatching := hM₀.1.map emb hinj
      have hverts : M.verts.ncard = 2 * m := by
        have hv : M.verts = Set.range emb := by simp [M, hM₀.2.verts_eq_univ]
        rw [hv, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hedge : M.edgeSet.ncard = m := by
        have h2 := verts_ncard_eq_two_mul_edgeSet_ncard_of_isMatching hM; omega
      have hle := edgeSet_ncard_le_matchingNum hM
      omega

/-- Exact independence number of the path graph `SimpleGraph.pathGraph n` for every `n : ℕ`:
`(SimpleGraph.pathGraph n).indepNum = (n + 1) / 2`. -/
theorem indepNum_pathGraph (n : ℕ) : (SimpleGraph.pathGraph n).indepNum = (n + 1) / 2 := by
  rw [indepNum_eq_card_sub_matchingNum_of_isBipartite (isBipartite_pathGraph n),
    Fintype.card_fin, matchingNum_pathGraph]
  omega

/-- Independence number of an even path graph `SimpleGraph.pathGraph n` (`Even n`):
`(SimpleGraph.pathGraph n).indepNum = n / 2`. -/
theorem indepNum_pathGraph_of_even {n : ℕ} (heven : Even n) :
    (SimpleGraph.pathGraph n).indepNum = n / 2 := by
  rw [indepNum_pathGraph]
  obtain ⟨m, rfl⟩ := heven
  omega

/-- Exact doubled independence number of an odd path graph `SimpleGraph.pathGraph n` (`Odd n`):
`2 * (SimpleGraph.pathGraph n).indepNum = n + 1`. -/
theorem two_mul_indepNum_pathGraph_of_odd {n : ℕ} (hodd : Odd n) :
    2 * (SimpleGraph.pathGraph n).indepNum = n + 1 := by
  rw [indepNum_pathGraph]
  obtain ⟨m, rfl⟩ := hodd
  omega

/-- Exact $v$-function of an even path graph `SimpleGraph.pathGraph n` (`Even n`, `1 ≤ k`):
$v_{P_n}(k) = n (k - 1)$. -/
theorem diagNu_pathGraph_of_even {n : ℕ} (heven : Even n) (K : Type*) [CommRing K] [Nontrivial K]
    {k : ℕ} (hk : 1 ≤ k) :
    diagNu (SimpleGraph.pathGraph n) K k = n * (k - 1) :=
  diagNu_of_exists_isPerfectMatching (SimpleGraph.pathGraph n)
    (exists_isPerfectMatching_pathGraph_of_even heven) K hk |>.trans (by rw [Fintype.card_fin])

/-- Exact diagonal $F$-threshold of an even path graph `SimpleGraph.pathGraph n` (`Even n`):
$c_{P_n}(\mathfrak{m}) = n$. -/
theorem diagFThreshold_pathGraph_of_even {n : ℕ} (heven : Even n) (K : Type*) [CommRing K]
    [Nontrivial K] :
    diagFThreshold (SimpleGraph.pathGraph n) K = (n : ℝ) :=
  diagFThreshold_eq_of_diagNu_eq (SimpleGraph.pathGraph n) K
    (fun hk ↦ diagNu_pathGraph_of_even heven K hk)

/-- Exact $v$-function of an odd path graph `SimpleGraph.pathGraph n` (`Odd n`, `1 ≤ k`):
$v_{P_n}(k) = (n + 1) (k - 1)$. -/
theorem diagNu_pathGraph_of_odd {n : ℕ} (hodd : Odd n) (K : Type*) [CommRing K] [Nontrivial K]
    {k : ℕ} (hk : 1 ≤ k) :
    diagNu (SimpleGraph.pathGraph n) K k = (n + 1) * (k - 1) := by
  rw [diagNu_bipartite (isBipartite_pathGraph n) K hk, two_mul_indepNum_pathGraph_of_odd hodd]

/-- Exact diagonal $F$-threshold of an odd path graph `SimpleGraph.pathGraph n` (`Odd n`):
$c_{P_n}(\mathfrak{m}) = n + 1$. -/
theorem diagFThreshold_pathGraph_of_odd {n : ℕ} (hodd : Odd n) (K : Type*) [CommRing K]
    [Nontrivial K] :
    diagFThreshold (SimpleGraph.pathGraph n) K = ((n + 1 : ℕ) : ℝ) :=
  diagFThreshold_eq_of_diagNu_eq (SimpleGraph.pathGraph n) K
    (fun hk ↦ diagNu_pathGraph_of_odd hodd K hk)

/-- Unified exact $v$-function of the path graph `SimpleGraph.pathGraph n` for `1 ≤ k`:
`diagNu (SimpleGraph.pathGraph n) K k = (if Even n then n else n + 1) * (k - 1)`. -/
theorem diagNu_pathGraph (n : ℕ) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu (SimpleGraph.pathGraph n) K k = (if Even n then n else n + 1) * (k - 1) := by
  split_ifs with heven
  · exact diagNu_pathGraph_of_even heven K hk
  · exact diagNu_pathGraph_of_odd (Nat.not_even_iff_odd.mp heven) K hk

/-- Unified exact diagonal $F$-threshold of the path graph `SimpleGraph.pathGraph n`:
$c_{P_n}(\mathfrak{m}) = n$ if $n$ is even and $n + 1$ if $n$ is odd. -/
theorem diagFThreshold_pathGraph (n : ℕ) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold (SimpleGraph.pathGraph n) K = if Even n then (n : ℝ) else (n + 1 : ℝ) := by
  split_ifs with heven
  · exact diagFThreshold_pathGraph_of_even heven K
  · rw [diagFThreshold_pathGraph_of_odd (Nat.not_even_iff_odd.mp heven) K,
      Nat.cast_add, Nat.cast_one]

end CyclesAndPaths

end Papers.arxiv_2608_28083
