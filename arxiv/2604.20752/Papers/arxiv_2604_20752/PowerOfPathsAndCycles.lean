module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtas, Magda Dettlaff, Hanna
   Furmanczyk, Aleksandra Laskowska, "Majority C-coloring of graphs", arXiv:2604.20752,
   https://arxiv.org/abs/2604.20752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CyclePower
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.VertexSpan.Metric
public import PaperLib.Probability.Independence.DependencyGraph
public import Papers.arxiv_2604_20752.Basic
public import Papers.arxiv_2604_20752.BasicGraphClasses
public import Papers.arxiv_2604_20752.BoundsAndEdgeDeletion

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Majority C-Coloring of Powers of Paths and Cycles

This module formalizes exact formulas for the majority $C$-chromatic number
$\overline{\chi}_{\geqslant}(G)$ on distance powers of paths $P_n^k$ and cycles $C_n^k$,
together with the single-edge deletion corollary for complete graphs $K_n - e$, from Section 3.1
of Csilla Bujtás, Magda Dettlaff, Hanna Furmańczyk, and Aleksandra Laskowska,
*"Majority C-coloring of graphs"* (`arXiv:2604.20752`).

## Main declarations

- `pathGraph_graphPower_adj_iff`, `pathGraph_graphPower_eq_top`,
  `majorityCChromaticNum_pathGraph_graphPower_of_le`:
  metric characterization of `(pathGraph n).graphPower k` and completeness
  $\overline{\chi}_{\geqslant}(P_n^k) = 1$ for $1 \le n \le k + 1$.
- `pathGraphRevIso`, `pathGraph_graphPower_color_eq_succ`,
  `pathGraph_graphPower_color_rev_eq_succ`, `pathGraph_graphPower_color_eq_succ_right`:
  path reversal automorphism and boundary color agreement (`claim:0`) at both ends of $P_n^k$.
- `le_majorityCChromaticNum_pathGraph_graphPower`, `majorityCChromaticNum_pathGraph_graphPower`,
  `majorityCChromaticNum_pathGraph_graphPower_of_ge`:
  $\overline{\chi}_{\geqslant}(P_n^k) = \lfloor n / (k + 1) \rfloor$ for $k \ge 1$ and
  $n \ge k + 2$ (`thm:power-paths`), and unified for $n \ge k + 1$.
- `pathGraph_graphPower_sub_two_eq_top_deleteEdge`, `pathGraphPowerSubTwoIsoTopDeleteEdge`,
  `majorityCChromaticNum_top_deleteEdge`:
  isomorphism $P_n^{n-2} \cong K_n - e$ ($n \ge 3$) and
  $\overline{\chi}_{\geqslant}(K_n - e) = 1$ for $n \ge 3$, $2$ for $n = 2$ (`cor:Kn-e`).
- `majorityCChromaticNum_cycleGraph_graphPower`,
  `majorityCChromaticNum_cycleGraph_graphPower_of_ge`:
  $\overline{\chi}_{\geqslant}(C_n^k) = \lfloor n / (k + 1) \rfloor$ for $k \ge 1$, $n \ge 3$,
  $n \ge 2k + 1$ (`prop:cycle-k`), and unified for $n \ge k + 1$.

## Source correspondence

Corresponds to Section 3.1 (lines 449–620) of `arXiv:2604.20752`:
- Small-order path powers (line 450): `pathGraph_graphPower_adj_iff`,
  `pathGraph_graphPower_eq_top`, `majorityCChromaticNum_pathGraph_graphPower_of_le`.
- Endpoint color agreement (`claim:0`, lines 464–475): `pathGraph_graphPower_color_eq_succ`,
  `pathGraph_graphPower_color_rev_eq_succ`, `pathGraph_graphPower_color_eq_succ_right`.
- Powers of paths (`thm:power-paths`, lines 452–487):
  `majorityCChromaticNum_pathGraph_graphPower`,
  `majorityCChromaticNum_pathGraph_graphPower_of_ge`.
- Complete graph minus one edge (`cor:Kn-e`, lines 536–547):
  `pathGraph_graphPower_sub_two_eq_top_deleteEdge`, `pathGraphPowerSubTwoIsoTopDeleteEdge`,
  `majorityCChromaticNum_top_deleteEdge`.
- Powers of cycles (`prop:cycle-k`, lines 587–595):
  `majorityCChromaticNum_cycleGraph_graphPower`,
  `majorityCChromaticNum_cycleGraph_graphPower_of_ge`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph

/-! ### Metric Characterization, Reversal, and Small-Order Powers of Paths -/

section PathPowerBasics

/-- Adjacency in `(pathGraph n).graphPower k` holds if and only if `u ≠ v` and
`Nat.dist u.val v.val ≤ k`. -/
theorem pathGraph_graphPower_adj_iff {n k : ℕ} {u v : Fin n} :
    ((pathGraph n).graphPower k).Adj u v ↔ u ≠ v ∧ Nat.dist u.val v.val ≤ k := by
  rw [graphPower_adj, ← (preconnected_pathGraph n u v).coe_dist_eq_edist,
    dist_pathGraph_eq_natDist, Nat.cast_le]

/-- When `n ≤ k + 1`, the `k`-th distance power of `pathGraph n` is the complete graph `⊤`. -/
theorem pathGraph_graphPower_eq_top {n k : ℕ} (hn : n ≤ k + 1) :
    (pathGraph n).graphPower k = ⊤ := by
  ext u v
  rw [pathGraph_graphPower_adj_iff, top_adj]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have hu := u.isLt
  have hv := v.isLt
  rw [Nat.dist]
  omega

/-- For `1 ≤ n` and `n ≤ k + 1`, the `k`-th distance power of `pathGraph n` has majority
$C$-chromatic number `1`. -/
theorem majorityCChromaticNum_pathGraph_graphPower_of_le {n k : ℕ} (hn1 : 1 ≤ n)
    (hnk : n ≤ k + 1) :
    majorityCChromaticNum ((pathGraph n).graphPower k) = 1 := by
  rw [pathGraph_graphPower_eq_top hnk, majorityCChromaticNum_completeGraph_fin hn1]

/-- Vertex-reversal automorphism `i ↦ ⟨n - 1 - i.val, _⟩` of `pathGraph n`. -/
def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, pathGraph_adj]
    omega

/-- Forward evaluation of `pathGraphRevIso`. -/
@[simp, grind =]
theorem pathGraphRevIso_apply (n : ℕ) (i : Fin n) :
    pathGraphRevIso n i = ⟨n - 1 - i.val, by omega⟩ := rfl

/-- The reversal automorphism `pathGraphRevIso n` is an involution. -/
@[simp, grind =]
theorem pathGraphRevIso_symm (n : ℕ) :
    (pathGraphRevIso n).symm = pathGraphRevIso n := rfl

private lemma isMajorityCColoring_of_degree_le {V : Type*}
    {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)] {α : Type*} [DecidableEq α]
    {φ : V → α}
    (h : ∀ v : V, G.degree v ≤ 2 * #{u ∈ G.neighborFinset v | φ u = φ v}) :
    IsMajorityCColoring G φ := by
  intro v
  have h1 : (G.neighborSet v).ncard = G.degree v := SimpleGraph.ncard_neighborSet G v
  have h2 : (G.neighborSet v ∩ {u : V | φ u = φ v}).ncard =
      #{u ∈ G.neighborFinset v | φ u = φ v} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [h1, h2]
  exact h v

private lemma card_filter_neighborFinset_ge_of_degree {V : Type*}
    {G : SimpleGraph V} {α : Type*} [DecidableEq α] {φ : V → α}
    (hφ : IsMajorityCColoring G φ) (v : V) {d : ℕ} [Fintype (G.neighborSet v)]
    (hdeg : G.degree v = d) :
    (d + 1) / 2 ≤ #{u ∈ G.neighborFinset v | φ u = φ v} := by
  have h1 : (G.neighborSet v).ncard = d := (SimpleGraph.ncard_neighborSet G v).trans hdeg
  have h2 : (G.neighborSet v ∩ {u : V | φ u = φ v}).ncard =
      #{u ∈ G.neighborFinset v | φ u = φ v} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  have hmaj := hφ v
  omega

private lemma card_colorClass_ge_of_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} {α : Type*} [DecidableEq α] {φ : V → α}
    (hφ : IsMajorityCColoring G φ) (v : V) {d : ℕ} [Fintype (G.neighborSet v)]
    (hdeg : G.degree v = d) :
    (d + 1) / 2 + 1 ≤ #{u : V | φ u = φ v} := by
  classical
  have hfilt := card_filter_neighborFinset_ge_of_degree hφ v hdeg
  have hsub : insert v {u ∈ G.neighborFinset v | φ u = φ v} ⊆
      Finset.univ.filter fun u : V ↦ φ u = φ v := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simp
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu').2⟩
  have hv_notMem : v ∉ {u ∈ G.neighborFinset v | φ u = φ v} := fun hm ↦
    G.notMem_neighborFinset_self v (Finset.mem_filter.mp hm).1
  have hcard : #{u ∈ G.neighborFinset v | φ u = φ v} + 1 ≤ #{u : V | φ u = φ v} := by
    rw [← Finset.card_insert_of_notMem hv_notMem]
    exact Finset.card_le_card hsub
  omega

private lemma degree_pathGraph_graphPower_le {n k : ℕ} (v : Fin n) :
    ((pathGraph n).graphPower k).degree v ≤ 2 * k := by
  let L := ((pathGraph n).graphPower k).neighborFinset v |>.filter fun u : Fin n ↦ u.val < v.val
  let R := ((pathGraph n).graphPower k).neighborFinset v |>.filter fun u : Fin n ↦ v.val < u.val
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro u huL huR
    have h1 := (Finset.mem_filter.mp huL).2
    have h2 := (Finset.mem_filter.mp huR).2
    omega
  have hunion : L ∪ R = ((pathGraph n).graphPower k).neighborFinset v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, L, R]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : u ≠ v := (((SimpleGraph.mem_neighborFinset _ _ _).mp h).ne).symm
      have hval_ne : u.val ≠ v.val := fun heq ↦ hne (Fin.ext heq)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hL : #L ≤ k := by
    have hcard : #L ≤ #(Finset.Icc 1 k) := by
      refine Finset.card_le_card_of_injOn (fun u ↦ v.val - u.val) ?_ ?_
      · intro u hu
        obtain ⟨hadj, hlt⟩ := Finset.mem_filter.mp hu
        rw [SimpleGraph.mem_neighborFinset, pathGraph_graphPower_adj_iff] at hadj
        rw [Finset.mem_coe, Finset.mem_Icc]
        rw [Nat.dist] at hadj
        dsimp
        omega
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        dsimp at heq
        exact Fin.ext (by omega)
    simpa [Nat.card_Icc] using hcard
  have hR : #R ≤ k := by
    have hcard : #R ≤ #(Finset.Icc 1 k) := by
      refine Finset.card_le_card_of_injOn (fun u ↦ u.val - v.val) ?_ ?_
      · intro u hu
        obtain ⟨hadj, hgt⟩ := Finset.mem_filter.mp hu
        rw [SimpleGraph.mem_neighborFinset, pathGraph_graphPower_adj_iff] at hadj
        rw [Finset.mem_coe, Finset.mem_Icc]
        rw [Nat.dist] at hadj
        dsimp
        omega
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        dsimp at heq
        exact Fin.ext (by omega)
    simpa [Nat.card_Icc] using hcard
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hunion, Finset.card_union_of_disjoint hdisj]
  omega

private lemma degree_pathGraph_graphPower_of_le_left {n k : ℕ} {v : Fin n}
    (hv1 : v.val ≤ k) (hv2 : v.val + k < n) :
    ((pathGraph n).graphPower k).degree v = v.val + k := by
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.val ≤ v.val + k
  have hS_card : #S = v.val + k + 1 := by
    have hbij : #S = #(Finset.range (v.val + k + 1)) := by
      refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_range]
        have hu_le := (Finset.mem_filter.mp hu).2
        omega
      · intro u₁ _ u₂ _ h
        exact Fin.ext h
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hins : insert v (((pathGraph n).graphPower k).neighborFinset v) = S := by
    ext u
    simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, pathGraph_graphPower_adj_iff,
      Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro (rfl | ⟨_, hdist⟩)
      · omega
      · rw [Nat.dist] at hdist
        omega
    · intro hle
      by_cases huv : u = v
      · exact Or.inl huv
      · refine Or.inr ⟨Ne.symm huv, ?_⟩
        rw [Nat.dist]
        omega
  have hv_notMem : v ∉ ((pathGraph n).graphPower k).neighborFinset v :=
    ((pathGraph n).graphPower k).notMem_neighborFinset_self v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : #(((pathGraph n).graphPower k).neighborFinset v) + 1 = v.val + k + 1 := by
    rw [← Finset.card_insert_of_notMem hv_notMem, hins, hS_card]
  omega

private lemma degree_pathGraph_graphPower_mid {n k : ℕ} {v : Fin n}
    (hv1 : k ≤ v.val) (hv2 : v.val + k < n) :
    ((pathGraph n).graphPower k).degree v = 2 * k := by
  let L := ((pathGraph n).graphPower k).neighborFinset v |>.filter fun u : Fin n ↦ u.val < v.val
  let R := ((pathGraph n).graphPower k).neighborFinset v |>.filter fun u : Fin n ↦ v.val < u.val
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro u huL huR
    have h1 := (Finset.mem_filter.mp huL).2
    have h2 := (Finset.mem_filter.mp huR).2
    omega
  have hunion : L ∪ R = ((pathGraph n).graphPower k).neighborFinset v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, L, R]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : u ≠ v := (((SimpleGraph.mem_neighborFinset _ _ _).mp h).ne).symm
      have hval_ne : u.val ≠ v.val := fun heq ↦ hne (Fin.ext heq)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hL : #L = k := by
    have hbij : #L = #(Finset.Icc 1 k) := by
      refine Finset.card_bij (fun u _ ↦ v.val - u.val) ?_ ?_ ?_
      · intro u hu
        obtain ⟨hadj, hlt⟩ := Finset.mem_filter.mp hu
        rw [SimpleGraph.mem_neighborFinset, pathGraph_graphPower_adj_iff] at hadj
        rw [Finset.mem_Icc]
        rw [Nat.dist] at hadj
        omega
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        exact Fin.ext (by omega)
      · intro d hd
        rw [Finset.mem_Icc] at hd
        refine ⟨⟨v.val - d, by omega⟩, Finset.mem_filter.mpr ⟨?_, by dsimp; omega⟩, by dsimp; omega⟩
        rw [SimpleGraph.mem_neighborFinset, pathGraph_graphPower_adj_iff]
        refine ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega, ?_⟩
        rw [Nat.dist]
        dsimp
        omega
    simpa [Nat.card_Icc] using hbij
  have hR : #R = k := by
    have hbij : #R = #(Finset.Icc 1 k) := by
      refine Finset.card_bij (fun u _ ↦ u.val - v.val) ?_ ?_ ?_
      · intro u hu
        obtain ⟨hadj, hgt⟩ := Finset.mem_filter.mp hu
        rw [SimpleGraph.mem_neighborFinset, pathGraph_graphPower_adj_iff] at hadj
        rw [Finset.mem_Icc]
        rw [Nat.dist] at hadj
        omega
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        exact Fin.ext (by omega)
      · intro d hd
        rw [Finset.mem_Icc] at hd
        refine ⟨⟨v.val + d, by omega⟩, Finset.mem_filter.mpr ⟨?_, by dsimp; omega⟩, by dsimp; omega⟩
        rw [SimpleGraph.mem_neighborFinset, pathGraph_graphPower_adj_iff]
        refine ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega, ?_⟩
        rw [Nat.dist]
        dsimp
        omega
    simpa [Nat.card_Icc] using hbij
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hunion, Finset.card_union_of_disjoint hdisj,
    hL, hR]
  omega

private lemma isUniversal_pathGraph_graphPower {n k : ℕ} {v : Fin n}
    (hv1 : v.val ≤ k) (hv2 : n ≤ v.val + k + 1) :
    ((pathGraph n).graphPower k).IsUniversal v := by
  intro u huv
  rw [pathGraph_graphPower_adj_iff]
  refine ⟨huv, ?_⟩
  have hu := u.isLt
  rw [Nat.dist]
  omega

private lemma degree_pathGraph_graphPower_universal {n k : ℕ} {v : Fin n}
    (hv1 : v.val ≤ k) (hv2 : n ≤ v.val + k + 1) :
    ((pathGraph n).graphPower k).degree v = n - 1 := by
  have huniv := isUniversal_pathGraph_graphPower hv1 hv2
  have hset : ((pathGraph n).graphPower k).neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.ne.symm, fun h ↦ huniv h.symm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]

end PathPowerBasics

/-! ### Boundary Color Agreement (`claim:0`) -/

section ClaimZero

/-- Left-endpoint color agreement in any majority $C$-coloring of `(pathGraph n).graphPower k`:
if `1 ≤ k`, `i < k`, and `i + k + 2 ≤ n`, then vertices `i` and `i + 1` share the same color. -/
theorem pathGraph_graphPower_color_eq_succ {n k : ℕ} {α : Type*}
    (hk : 1 ≤ k) {φ : Fin n → α} (hφ : IsMajorityCColoring ((pathGraph n).graphPower k) φ)
    {i : ℕ} (hi1 : i < k) (hi2 : i + k + 2 ≤ n) :
    φ ⟨i, by omega⟩ = φ ⟨i + 1, by omega⟩ := by
  classical
  by_contra hne
  let u : Fin n := ⟨i, by omega⟩
  let v : Fin n := ⟨i + 1, by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ w.val ≤ i + k + 1
  have hS_card : #S = i + k + 2 := by
    have hbij : #S = #(Finset.range (i + k + 2)) := by
      refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_range]
        have hw_le := (Finset.mem_filter.mp hw).2
        omega
      · intro w₁ _ w₂ _ h
        exact Fin.ext h
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hdeg_u : ((pathGraph n).graphPower k).degree u = i + k :=
    degree_pathGraph_graphPower_of_le_left (n := n) (k := k) (v := u) (by dsimp [u]; omega)
      (by dsimp [u]; omega)
  have hdeg_v : ((pathGraph n).graphPower k).degree v = i + k + 1 :=
    (degree_pathGraph_graphPower_of_le_left (n := n) (k := k) (v := v) (by dsimp [v]; omega)
      (by dsimp [v]; omega)).trans (by dsimp [v]; omega)
  have hmaj_u := card_filter_neighborFinset_ge_of_degree hφ u hdeg_u
  have hmaj_v := card_filter_neighborFinset_ge_of_degree hφ v hdeg_v
  have hu_sub : insert u {w ∈ ((pathGraph n).graphPower k).neighborFinset u | φ w = φ u} ⊆
      {w ∈ S | φ w = φ u} := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [u]; omega⟩,
        rfl⟩
    · obtain ⟨hadj, hcol⟩ := Finset.mem_filter.mp hw'
      rw [SimpleGraph.mem_neighborFinset, pathGraph_graphPower_adj_iff] at hadj
      rw [Nat.dist] at hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (by dsimp [u] at hadj; omega)⟩, hcol⟩
  have hv_sub : insert v {w ∈ ((pathGraph n).graphPower k).neighborFinset v | φ w = φ v} ⊆
      {w ∈ S | φ w = φ v} := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [v]; omega⟩,
        rfl⟩
    · obtain ⟨hadj, hcol⟩ := Finset.mem_filter.mp hw'
      rw [SimpleGraph.mem_neighborFinset, pathGraph_graphPower_adj_iff] at hadj
      rw [Nat.dist] at hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (by dsimp [v] at hadj; omega)⟩, hcol⟩
  have hu_notMem : u ∉ {w ∈ ((pathGraph n).graphPower k).neighborFinset u | φ w = φ u} :=
    fun h ↦ ((pathGraph n).graphPower k).notMem_neighborFinset_self u (Finset.mem_filter.mp h).1
  have hv_notMem : v ∉ {w ∈ ((pathGraph n).graphPower k).neighborFinset v | φ w = φ v} :=
    fun h ↦ ((pathGraph n).graphPower k).notMem_neighborFinset_self v (Finset.mem_filter.mp h).1
  have hcard_u : (i + k + 1) / 2 + 1 ≤ #{w ∈ S | φ w = φ u} := by
    have h1 := Finset.card_le_card hu_sub
    rw [Finset.card_insert_of_notMem hu_notMem] at h1
    omega
  have hcard_v : (i + k + 2) / 2 + 1 ≤ #{w ∈ S | φ w = φ v} := by
    have h1 := Finset.card_le_card hv_sub
    rw [Finset.card_insert_of_notMem hv_notMem] at h1
    omega
  have hdisj : Disjoint {w ∈ S | φ w = φ u} {w ∈ S | φ w = φ v} := by
    rw [Finset.disjoint_left]
    intro w hwu hwv
    exact hne ((Finset.mem_filter.mp hwu).2.symm.trans (Finset.mem_filter.mp hwv).2)
  have hsum_le : #{w ∈ S | φ w = φ u} + #{w ∈ S | φ w = φ v} ≤ #S := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  omega

/-- Reversed right-endpoint color agreement in any majority $C$-coloring of
`(pathGraph n).graphPower k`, derived via the reversal automorphism `pathGraphRevIso n`. -/
theorem pathGraph_graphPower_color_rev_eq_succ {n k : ℕ} {α : Type*}
    (hk : 1 ≤ k) {φ : Fin n → α} (hφ : IsMajorityCColoring ((pathGraph n).graphPower k) φ)
    {i : ℕ} (hi1 : i < k) (hi2 : i + k + 2 ≤ n) :
    φ ⟨n - 1 - i, by omega⟩ = φ ⟨n - 1 - (i + 1), by omega⟩ := by
  have hφ' : IsMajorityCColoring ((pathGraph n).graphPower k)
      (φ ∘ (pathGraphRevIso n).graphPower k) :=
    hφ.comp_iso ((pathGraphRevIso n).graphPower k)
  simpa [Iso.graphPower_apply, pathGraphRevIso_apply] using
    pathGraph_graphPower_color_eq_succ hk hφ' hi1 hi2

/-- Right-endpoint color agreement in any majority $C$-coloring of `(pathGraph n).graphPower k`
indexed from the left: if `1 ≤ k`, `k ≤ j`, `j + 1 < n`, and `n ≤ j + k + 1`, then vertices `j`
and `j + 1` share the same color. -/
theorem pathGraph_graphPower_color_eq_succ_right {n k : ℕ} {α : Type*}
    (hk : 1 ≤ k) {φ : Fin n → α} (hφ : IsMajorityCColoring ((pathGraph n).graphPower k) φ)
    {j : ℕ} (hj1 : k ≤ j) (hj2 : j + 1 < n) (hj3 : n ≤ j + k + 1) :
    φ ⟨j, by omega⟩ = φ ⟨j + 1, by omega⟩ := by
  have hrev := pathGraph_graphPower_color_rev_eq_succ hk hφ (i := n - 2 - j)
    (by omega) (by omega)
  have heq1 : (⟨n - 1 - (n - 2 - j), by omega⟩ : Fin n) = ⟨j + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have heq2 : (⟨n - 1 - (n - 2 - j + 1), by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq1, heq2] at hrev
  exact hrev.symm

private lemma pathGraph_graphPower_color_eq_zero_of_le {n k : ℕ} {α : Type*}
    (hk : 1 ≤ k) {φ : Fin n → α} (hφ : IsMajorityCColoring ((pathGraph n).graphPower k) φ)
    {m : ℕ} (hm1 : m ≤ k) (hm2 : m + k + 1 ≤ n) :
    φ ⟨m, by omega⟩ = φ ⟨0, by omega⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep := pathGraph_graphPower_color_eq_succ hk hφ (i := m) (by omega) (by omega)
    exact hstep.symm.trans (ih (by omega) (by omega))

private lemma pathGraph_graphPower_color_eq_last_of_ge {n k : ℕ} {α : Type*}
    (hk : 1 ≤ k) {φ : Fin n → α} (hφ : IsMajorityCColoring ((pathGraph n).graphPower k) φ)
    {j : ℕ} (hj1 : n ≤ j + k + 1) (hj2 : k ≤ j) (hj3 : j < n) :
    φ ⟨j, by omega⟩ = φ ⟨n - 1, by omega⟩ := by
  have hφ' : IsMajorityCColoring ((pathGraph n).graphPower k)
      (φ ∘ (pathGraphRevIso n).graphPower k) :=
    hφ.comp_iso ((pathGraphRevIso n).graphPower k)
  have hzero := pathGraph_graphPower_color_eq_zero_of_le hk hφ' (m := n - 1 - j)
    (by omega) (by omega)
  simp only [Function.comp_apply, Iso.graphPower_apply, pathGraphRevIso_apply] at hzero
  have heq1 : (⟨n - 1 - (n - 1 - j), by omega⟩ : Fin n) = ⟨j, hj3⟩ := Fin.ext (by dsimp; omega)
  rwa [heq1] at hzero

end ClaimZero

/-! ### Block Coloring Construction for `P_n^k` and `C_n^k` -/

section BlockColoring

private def blockColoring (n k : ℕ) (hnk : k + 1 ≤ n) (i : Fin n) : Fin (n / (k + 1)) :=
  ⟨min (i.val / (k + 1)) (n / (k + 1) - 1),
    lt_of_le_of_lt (min_le_right _ _)
      (Nat.sub_lt (Nat.div_pos hnk (by omega : 0 < k + 1)) Nat.one_pos)⟩

private lemma blockColoring_surjective {n k : ℕ} (hnk : k + 1 ≤ n) :
    Function.Surjective (blockColoring n k hnk) := by
  intro c
  let q := n / (k + 1)
  have hc_lt : c.val + 1 ≤ q := c.isLt
  have hmul_le : (c.val + 1) * (k + 1) ≤ n :=
    (Nat.mul_le_mul_right (k + 1) hc_lt).trans (Nat.div_mul_le_self n (k + 1))
  have hi_lt : c.val * (k + 1) < n := by
    have : c.val * (k + 1) + (k + 1) = (c.val + 1) * (k + 1) := (Nat.succ_mul c.val (k + 1)).symm
    omega
  refine ⟨⟨c.val * (k + 1), hi_lt⟩, ?_⟩
  apply Fin.ext
  dsimp [blockColoring]
  rw [Nat.mul_div_left c.val (by omega : 0 < k + 1)]
  exact min_eq_left (Nat.le_sub_one_of_lt c.isLt)

private lemma card_filter_pathGraph_graphPower_blockColoring_ge {n k : ℕ} (hnk : k + 1 ≤ n)
    (v : Fin n) :
    k ≤ #{u ∈ ((pathGraph n).graphPower k).neighborFinset v |
      blockColoring n k hnk u = blockColoring n k hnk v} := by
  set q := n / (k + 1)
  have hq_pos : 0 < q := Nat.div_pos hnk (by omega : 0 < k + 1)
  have hq_mul : q * (k + 1) ≤ n := Nat.div_mul_le_self n (k + 1)
  set s := (blockColoring n k hnk v).val
  have hs_lt : s < q := (blockColoring n k hnk v).isLt
  let a : ℕ := s * (k + 1)
  let b : ℕ := if s + 1 < q then (s + 1) * (k + 1) - 1 else n - 1
  have hab_bounds : a ≤ v.val ∧ v.val ≤ b ∧ b < n ∧ a + k ≤ b := by
    by_cases hlt : s + 1 < q
    · have hs_def : min (v.val / (k + 1)) (q - 1) = s := rfl
      have hs_eq : v.val / (k + 1) = s := by omega
      have ha_le : a ≤ v.val := by
        simpa [a, hs_eq] using Nat.div_mul_le_self v.val (k + 1)
      have hv_lt : v.val < (s + 1) * (k + 1) :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mp (by omega)
      have hmul : (s + 1) * (k + 1) ≤ n :=
        (Nat.mul_le_mul_right (k + 1) (by omega : s + 1 ≤ q)).trans hq_mul
      have hsucc : (s + 1) * (k + 1) = s * (k + 1) + (k + 1) := Nat.succ_mul s (k + 1)
      simp only [b, hlt, ↓reduceIte]
      omega
    · have hs_eq : s = q - 1 := by omega
      have hs_def : min (v.val / (k + 1)) (q - 1) = s := rfl
      rw [hs_eq] at hs_def
      have hge : q - 1 ≤ v.val / (k + 1) := by omega
      have ha_le' : (q - 1) * (k + 1) ≤ v.val :=
        (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mp hge
      have ha_le : a ≤ v.val := by simpa [a, hs_eq] using ha_le'
      have hsucc : (q - 1) * (k + 1) + (k + 1) = q * (k + 1) := by
        calc (q - 1) * (k + 1) + (k + 1)
            = ((q - 1) + 1) * (k + 1) := (Nat.succ_mul (q - 1) (k + 1)).symm
          _ = q * (k + 1) := by rw [Nat.sub_add_cancel hq_pos]
      have hv_lt : v.val < n := v.isLt
      simp only [b, hlt, ↓reduceIte]
      have ha_eq : a = (q - 1) * (k + 1) := by simp [a, hs_eq]
      omega
  obtain ⟨ha_le, hv_le, hb_lt, hk_le⟩ := hab_bounds
  have hcol_eq : ∀ u : Fin n, a ≤ u.val → u.val ≤ b →
      blockColoring n k hnk u = blockColoring n k hnk v := by
    intro u hau hub
    apply Fin.ext
    change min (u.val / (k + 1)) (q - 1) = s
    by_cases hlt : s + 1 < q
    · simp only [b, hlt, ↓reduceIte] at hub
      have hpos : 1 ≤ (s + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos s) (by omega : 0 < k + 1)
      have h1 : s ≤ u.val / (k + 1) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr hau
      have h2 : u.val / (k + 1) < s + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mpr (by omega)
      omega
    · have hs_eq : s = q - 1 := by omega
      have h1 : q - 1 ≤ u.val / (k + 1) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr (by simpa [a, hs_eq] using hau)
      omega
  by_cases hright : v.val + k ≤ b
  · have hcard : #(Finset.Icc 1 k) ≤
        #{u ∈ ((pathGraph n).graphPower k).neighborFinset v |
          blockColoring n k hnk u = blockColoring n k hnk v} := by
      refine Finset.card_le_card_of_injOn (fun j ↦ ⟨min (v.val + j) (n - 1), by omega⟩) ?_ ?_
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_Icc] at hj
        have hmin : min (v.val + j) (n - 1) = v.val + j := min_eq_left (by omega)
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
          pathGraph_graphPower_adj_iff]
        refine ⟨⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega, ?_⟩,
          hcol_eq ⟨min (v.val + j) (n - 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
        rw [Nat.dist]
        dsimp
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
    simpa [Nat.card_Icc] using hcard
  · by_cases hleft : a + k ≤ v.val
    · have hcard : #(Finset.Icc 1 k) ≤
          #{u ∈ ((pathGraph n).graphPower k).neighborFinset v |
            blockColoring n k hnk u = blockColoring n k hnk v} := by
        refine Finset.card_le_card_of_injOn (fun j ↦ ⟨v.val - j, by omega⟩) ?_ ?_
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_Icc] at hj
          rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
            pathGraph_graphPower_adj_iff]
          refine ⟨⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega, ?_⟩,
            hcol_eq ⟨v.val - j, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
          rw [Nat.dist]
          dsimp
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
          have hv := congrArg Fin.val heq
          dsimp at hv
          omega
      simpa [Nat.card_Icc] using hcard
    · have hcard : #((Finset.Icc a b).erase v.val) ≤
          #{u ∈ ((pathGraph n).graphPower k).neighborFinset v |
            blockColoring n k hnk u = blockColoring n k hnk v} := by
        refine Finset.card_le_card_of_injOn (fun x ↦ ⟨min x (n - 1), by omega⟩) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hx
          obtain ⟨hxne, hax, hxb⟩ := hx
          have hmin : min x (n - 1) = x := min_eq_left (by omega)
          rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
            pathGraph_graphPower_adj_iff]
          refine ⟨⟨fun heq ↦ hxne (by have := congrArg Fin.val heq; dsimp at this; omega), ?_⟩,
            hcol_eq ⟨min x (n - 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
          rw [Nat.dist]
          dsimp
          omega
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hx₁ hx₂
          have hv := congrArg Fin.val heq
          dsimp at hv
          omega
      have herase : #((Finset.Icc a b).erase v.val) = b - a := by
        rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨ha_le, hv_le⟩), Nat.card_Icc]
        omega
      omega

private lemma isMajorityCKColoring_pathGraph_graphPower_blockColoring {n k : ℕ}
    (hnk : k + 1 ≤ n) :
    IsMajorityCKColoring ((pathGraph n).graphPower k) (n / (k + 1)) (blockColoring n k hnk) := by
  refine ⟨blockColoring_surjective hnk, isMajorityCColoring_of_degree_le fun v ↦ ?_⟩
  have hdeg := degree_pathGraph_graphPower_le (n := n) (k := k) v
  have hsame := card_filter_pathGraph_graphPower_blockColoring_ge hnk v
  omega

/-- Lower bound $\lfloor n / (k + 1) \rfloor \le \overline{\chi}_{\geqslant}(P_n^k)$ for
`k + 1 ≤ n`. -/
theorem le_majorityCChromaticNum_pathGraph_graphPower {n k : ℕ} (hnk : k + 1 ≤ n) :
    n / (k + 1) ≤ majorityCChromaticNum ((pathGraph n).graphPower k) :=
  (isMajorityCKColoring_pathGraph_graphPower_blockColoring hnk).le_majorityCChromaticNum

private lemma isMajorityCKColoring_cycleGraph_graphPower_blockColoring {n k : ℕ}
    (hnk : 2 * k + 1 ≤ n) :
    IsMajorityCKColoring ((cycleGraph n).graphPower k) (n / (k + 1))
      (blockColoring n k (by omega)) := by
  refine ⟨blockColoring_surjective (by omega), isMajorityCColoring_of_degree_le fun v ↦ ?_⟩
  have hdeg : ((cycleGraph n).graphPower k).degree v = 2 * k :=
    degree_cycleGraph_graphPower hnk v
  have hle : (pathGraph n).graphPower k ≤ (cycleGraph n).graphPower k :=
    graphPower_mono pathGraph_le_cycleGraph le_rfl
  have hsub : {u ∈ ((pathGraph n).graphPower k).neighborFinset v |
        blockColoring n k (by omega) u = blockColoring n k (by omega) v} ⊆
      {u ∈ ((cycleGraph n).graphPower k).neighborFinset v |
        blockColoring n k (by omega) u = blockColoring n k (by omega) v} := by
    intro u hu
    obtain ⟨hadj, hcol⟩ := Finset.mem_filter.mp hu
    rw [SimpleGraph.mem_neighborFinset] at hadj
    exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hle hadj), hcol⟩
  have hsame :=
    (card_filter_pathGraph_graphPower_blockColoring_ge (n := n) (k := k) (by omega) v).trans
      (Finset.card_le_card hsub)
  omega

end BlockColoring

/-! ### Exact Formula for Powers of Paths (`thm:power-paths`) -/

section PowerPaths

/-- For every `k ≥ 1` and `n ≥ k + 2`, the `k`-th distance power of `pathGraph n` satisfies
`majorityCChromaticNum ((pathGraph n).graphPower k) = n / (k + 1)`. -/
theorem majorityCChromaticNum_pathGraph_graphPower {n k : ℕ} (hk : 1 ≤ k) (hn : k + 2 ≤ n) :
    majorityCChromaticNum ((pathGraph n).graphPower k) = n / (k + 1) := by
  apply le_antisymm
  · by_cases hsplit : 2 * k + 2 ≤ n
    · rw [majorityCChromaticNum_le_iff]
      intro l φ hφ
      have hclass_ge : ∀ c : Fin l, k + 1 ≤ #{u : Fin n | φ u = c} := fun c ↦ by
        obtain ⟨v, rfl⟩ := hφ.1 c
        by_cases hv_left : v.val ≤ k
        · have hv0 : φ v = φ ⟨0, by omega⟩ :=
            pathGraph_graphPower_color_eq_zero_of_le hk hφ.2 (m := v.val) hv_left (by omega)
          let L : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.val ≤ k
          have hL_card : #L = k + 1 := by
            have hbij : #L = #(Finset.range (k + 1)) := by
              refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
              · intro u hu
                exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hu).2)
              · intro u₁ _ u₂ _ h
                exact Fin.ext h
              · intro m hm
                rw [Finset.mem_range] at hm
                exact ⟨⟨m, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
            rw [hbij, Finset.card_range]
          have hL_sub : L ⊆ Finset.univ.filter fun u : Fin n ↦ φ u = φ v := by
            intro u hu
            have hu_le : u.val ≤ k := (Finset.mem_filter.mp hu).2
            have hu0 : φ u = φ ⟨0, by omega⟩ :=
              pathGraph_graphPower_color_eq_zero_of_le hk hφ.2 (m := u.val) hu_le (by omega)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0.trans hv0.symm⟩
          exact hL_card ▸ Finset.card_le_card hL_sub
        · by_cases hv_right : n - 1 - k ≤ v.val
          · have hvn : φ v = φ ⟨n - 1, by omega⟩ :=
              pathGraph_graphPower_color_eq_last_of_ge hk hφ.2 (j := v.val)
                (by omega) (by omega) v.isLt
            let R : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ n - 1 - k ≤ u.val
            have hR_card : #R = k + 1 := by
              have hbij : #R = #(Finset.range (k + 1)) := by
                refine Finset.card_bij (fun u _ ↦ u.val - (n - 1 - k)) ?_ ?_ ?_
                · intro u hu
                  have := (Finset.mem_filter.mp hu).2
                  have := u.isLt
                  rw [Finset.mem_range]
                  omega
                · intro u₁ hu₁ u₂ hu₂ h
                  have h1 := (Finset.mem_filter.mp hu₁).2
                  have h2 := (Finset.mem_filter.mp hu₂).2
                  exact Fin.ext (by omega)
                · intro m hm
                  rw [Finset.mem_range] at hm
                  refine ⟨⟨(n - 1 - k) + m, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
              rw [hbij, Finset.card_range]
            have hR_sub : R ⊆ Finset.univ.filter fun u : Fin n ↦ φ u = φ v := by
              intro u hu
              have hu_ge : n - 1 - k ≤ u.val := (Finset.mem_filter.mp hu).2
              have hun : φ u = φ ⟨n - 1, by omega⟩ :=
                pathGraph_graphPower_color_eq_last_of_ge hk hφ.2 (j := u.val)
                  (by omega) (by omega) u.isLt
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hun.trans hvn.symm⟩
            exact hR_card ▸ Finset.card_le_card hR_sub
          · have hdeg : ((pathGraph n).graphPower k).degree v = 2 * k :=
              degree_pathGraph_graphPower_mid (n := n) (k := k) (v := v) (by omega) (by omega)
            have hge := card_colorClass_ge_of_degree hφ.2 v hdeg
            omega
      have hsum : ∑ c : Fin l, #{u : Fin n | φ u = c} = n := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        simp
      have hmul : l * (k + 1) ≤ n := by
        calc l * (k + 1)
            = ∑ _c : Fin l, (k + 1) := by simp
          _ ≤ ∑ c : Fin l, #{u : Fin n | φ u = c} := Finset.sum_le_sum fun c _ ↦ hclass_ge c
          _ = n := hsum
      exact (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr hmul
    · have hn_le : n ≤ 2 * k + 1 := by omega
      have hdiv_eq : n / (k + 1) = 1 := by
        apply le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mpr (by omega))
        · exact Nat.div_pos (by omega) (by omega : 0 < k + 1)
      rw [hdiv_eq, majorityCChromaticNum_le_iff]
      intro l φ hφ
      have hclass_ge : ∀ c : Fin l, n / 2 + 1 ≤ #{u : Fin n | φ u = c} := fun c ↦ by
        obtain ⟨v, rfl⟩ := hφ.1 c
        by_cases hv_left : v.val ≤ n - 1 - k
        · let w₁ : Fin n := ⟨n - 1 - k, by omega⟩
          have hv0 : φ v = φ ⟨0, by omega⟩ :=
            pathGraph_graphPower_color_eq_zero_of_le hk hφ.2 (m := v.val) (by omega) (by omega)
          have hw0 : φ w₁ = φ ⟨0, by omega⟩ :=
            pathGraph_graphPower_color_eq_zero_of_le hk hφ.2 (m := n - 1 - k)
              (by omega) (by omega)
          have hdeg : ((pathGraph n).graphPower k).degree w₁ = n - 1 :=
            degree_pathGraph_graphPower_universal (n := n) (k := k) (v := w₁)
              (by dsimp [w₁]; omega) (by dsimp [w₁]; omega)
          have hge := card_colorClass_ge_of_degree hφ.2 w₁ hdeg
          rw [hw0, ← hv0] at hge
          omega
        · by_cases hv_right : k ≤ v.val
          · let w₂ : Fin n := ⟨k, by omega⟩
            have hvn : φ v = φ ⟨n - 1, by omega⟩ :=
              pathGraph_graphPower_color_eq_last_of_ge hk hφ.2 (j := v.val)
                (by omega) hv_right v.isLt
            have hwn : φ w₂ = φ ⟨n - 1, by omega⟩ :=
              pathGraph_graphPower_color_eq_last_of_ge hk hφ.2 (j := k)
                (by omega) le_rfl (by omega)
            have hdeg : ((pathGraph n).graphPower k).degree w₂ = n - 1 :=
              degree_pathGraph_graphPower_universal (n := n) (k := k) (v := w₂)
                (by dsimp [w₂]; omega) (by dsimp [w₂]; omega)
            have hge := card_colorClass_ge_of_degree hφ.2 w₂ hdeg
            rw [hwn, ← hvn] at hge
            omega
          · have hdeg : ((pathGraph n).graphPower k).degree v = n - 1 :=
              degree_pathGraph_graphPower_universal (n := n) (k := k) (v := v)
                (by omega) (by omega)
            have hge := card_colorClass_ge_of_degree hφ.2 v hdeg
            omega
      by_contra hl
      have hl2 : 2 ≤ l := by omega
      have hsum : ∑ c : Fin l, #{u : Fin n | φ u = c} = n := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        simp
      have hmul : l * (n / 2 + 1) ≤ n := by
        calc l * (n / 2 + 1)
            = ∑ _c : Fin l, (n / 2 + 1) := by simp
          _ ≤ ∑ c : Fin l, #{u : Fin n | φ u = c} := Finset.sum_le_sum fun c _ ↦ hclass_ge c
          _ = n := hsum
      have h2le : 2 * (n / 2 + 1) ≤ l * (n / 2 + 1) := Nat.mul_le_mul_right _ hl2
      omega
  · exact le_majorityCChromaticNum_pathGraph_graphPower (by omega)

/-- Unified exact formula for all `k ≥ 1` and `n ≥ k + 1`:
`majorityCChromaticNum ((pathGraph n).graphPower k) = n / (k + 1)`. -/
theorem majorityCChromaticNum_pathGraph_graphPower_of_ge {n k : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    majorityCChromaticNum ((pathGraph n).graphPower k) = n / (k + 1) := by
  rcases eq_or_lt_of_le hn with heq | hlt
  · subst heq
    rw [majorityCChromaticNum_pathGraph_graphPower_of_le (by omega) le_rfl,
      Nat.div_self (Nat.succ_pos k)]
  · exact majorityCChromaticNum_pathGraph_graphPower hk hlt

end PowerPaths

/-! ### Complete Graph Minus One Edge (`cor:Kn-e`) -/

section CompleteDeleteEdge

/-- For `n ≥ 3`, `(pathGraph n).graphPower (n - 2)` equals
`(⊤ : SimpleGraph (Fin n)).deleteEdges {s(⟨0, _⟩, ⟨n - 1, _⟩)}`. -/
theorem pathGraph_graphPower_sub_two_eq_top_deleteEdge {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).graphPower (n - 2) =
      (⊤ : SimpleGraph (Fin n)).deleteEdges {s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)} := by
  ext u v
  rw [pathGraph_graphPower_adj_iff, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  have hu := u.isLt
  have hv := v.isLt
  rw [Nat.dist]
  constructor
  · rintro ⟨hne, hdist⟩
    refine ⟨hne, ?_⟩
    rintro (⟨hu0, hvn⟩ | ⟨hun, hv0⟩)
    · have hu_val : u.val = 0 := congrArg Fin.val hu0
      have hv_val : v.val = n - 1 := congrArg Fin.val hvn
      omega
    · have hu_val : u.val = n - 1 := congrArg Fin.val hun
      have hv_val : v.val = 0 := congrArg Fin.val hv0
      omega
  · rintro ⟨hne, hnot⟩
    refine ⟨hne, ?_⟩
    by_contra hgt
    have hval_ne : u.val ≠ v.val := fun heq ↦ hne (Fin.ext heq)
    apply hnot
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt'
    · exact Or.inl ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
    · exact Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩

/-- For `n ≥ 3`, `(pathGraph n).graphPower (n - 2)` is isomorphic to `K_n - e` on `Fin n`. -/
def pathGraphPowerSubTwoIsoTopDeleteEdge {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).graphPower (n - 2) ≃g
      (⊤ : SimpleGraph (Fin n)).deleteEdges {s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)} :=
  { Equiv.refl (Fin n) with
    map_rel_iff' := fun {u v} ↦ by
      rw [pathGraph_graphPower_sub_two_eq_top_deleteEdge hn]
      rfl }

private def topDeleteEdgeIso {V : Type*} [DecidableEq V] {u₁ v₁ u₂ v₂ : V}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    (⊤ : SimpleGraph V).deleteEdges {s(u₁, v₁)} ≃g
      (⊤ : SimpleGraph V).deleteEdges {s(u₂, v₂)} :=
  let σ₁ : Equiv.Perm V := Equiv.swap u₁ u₂
  let σ₂ : Equiv.Perm V := Equiv.swap (σ₁ v₁) v₂
  let σ : Equiv.Perm V := σ₁.trans σ₂
  have hσu : σ u₁ = u₂ := by
    dsimp [σ, σ₁, σ₂]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h ↦ h₁ (σ₁.injective (by rw [← h, Equiv.swap_apply_left]))
    · exact h₂
  have hσv : σ v₁ = v₂ := by
    dsimp [σ, σ₁, σ₂]
    rw [Equiv.swap_apply_left]
  { toEquiv := σ
    map_rel_iff' := fun {a b} ↦ by
      simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff,
        ne_eq, σ.injective.ne_iff]
      change (a ≠ b ∧ ¬ s(σ a, σ b) = s(u₂, v₂)) ↔ (a ≠ b ∧ ¬ s(a, b) = s(u₁, v₁))
      refine and_congr_right fun _ ↦ not_congr ?_
      rw [← hσu, ← hσv]
      exact ⟨fun h ↦ Sym2.map.injective σ.injective (by simpa [Sym2.map_mk] using h),
        fun h ↦ by
          have hm := congrArg (Sym2.map σ) h
          simpa [Sym2.map_mk] using hm⟩ }

private lemma majorityCChromaticNum_bot_eq_card {V : Type*} [Fintype V] :
    majorityCChromaticNum (⊥ : SimpleGraph V) = Fintype.card V := by
  classical
  apply le_antisymm (majorityCChromaticNum_le_card _)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hmaj : IsMajorityCColoring (⊥ : SimpleGraph V) e := by
    rw [isMajorityCColoring_iff_card]
    intro v
    simp
  exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨e.surjective, hmaj⟩

/-- Deleting a single edge from the complete graph $K_n$ (`n ≥ 2`) yields majority $C$-chromatic
number `2` when `n = 2`, and `1` when `n ≥ 3`. -/
theorem majorityCChromaticNum_top_deleteEdge {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    majorityCChromaticNum ((⊤ : SimpleGraph (Fin n)).deleteEdges {s(u, v)}) =
      if n = 2 then 2 else 1 := by
  split_ifs with hn2
  · subst hn2
    have hbot : (⊤ : SimpleGraph (Fin 2)).deleteEdges {s(u, v)} = ⊥ := by
      ext a b
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, SimpleGraph.bot_adj,
        Set.mem_singleton_iff, Sym2.eq_iff]
      refine iff_false_intro ?_
      rintro ⟨hab, hnot⟩
      apply hnot
      fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;> simp_all
    rw [hbot, majorityCChromaticNum_bot_eq_card, Fintype.card_fin]
  · have hn3 : 3 ≤ n := by omega
    let e₁ := pathGraphPowerSubTwoIsoTopDeleteEdge hn3
    let e₂ : (⊤ : SimpleGraph (Fin n)).deleteEdges {s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)} ≃g
        (⊤ : SimpleGraph (Fin n)).deleteEdges {s(u, v)} :=
      topDeleteEdgeIso (Fin.ne_of_val_ne (by dsimp; omega)) huv
    rw [← Iso.majorityCChromaticNum_eq (e₁.trans e₂),
      majorityCChromaticNum_pathGraph_graphPower (n := n) (k := n - 2) (by omega) (by omega)]
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
    · exact Nat.div_pos (by omega) (by omega)

end CompleteDeleteEdge

/-! ### Exact Formula for Powers of Cycles (`prop:cycle-k`) -/

section PowerCycles

/-- For `n ≥ 2 * k + 1`, the `k`-th distance power of `cycleGraph n` satisfies
`majorityCChromaticNum ((cycleGraph n).graphPower k) = n / (k + 1)`. -/
theorem majorityCChromaticNum_cycleGraph_graphPower {n k : ℕ} (hnk : 2 * k + 1 ≤ n) :
    majorityCChromaticNum ((cycleGraph n).graphPower k) = n / (k + 1) := by
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro l φ hφ
    have hclass_ge : ∀ c : Fin l, k + 1 ≤ #{u : Fin n | φ u = c} := fun c ↦ by
      obtain ⟨v, rfl⟩ := hφ.1 c
      have hdeg : ((cycleGraph n).graphPower k).degree v = 2 * k :=
        degree_cycleGraph_graphPower hnk v
      have hge := card_colorClass_ge_of_degree hφ.2 v hdeg
      omega
    have hsum : ∑ c : Fin l, #{u : Fin n | φ u = c} = n := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      simp
    have hmul : l * (k + 1) ≤ n := by
      calc l * (k + 1)
          = ∑ _c : Fin l, (k + 1) := by simp
        _ ≤ ∑ c : Fin l, #{u : Fin n | φ u = c} := Finset.sum_le_sum fun c _ ↦ hclass_ge c
        _ = n := hsum
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr hmul
  · exact (isMajorityCKColoring_cycleGraph_graphPower_blockColoring hnk).le_majorityCChromaticNum

/-- Unified exact formula for all `k ≥ 1`, `n ≥ 3`, and `n ≥ k + 1`:
`majorityCChromaticNum ((cycleGraph n).graphPower k) = n / (k + 1)`. -/
theorem majorityCChromaticNum_cycleGraph_graphPower_of_ge {n k : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (hnk : k + 1 ≤ n) :
    majorityCChromaticNum ((cycleGraph n).graphPower k) = n / (k + 1) := by
  rcases le_or_gt (2 * k + 1) n with hge | hlt
  · exact majorityCChromaticNum_cycleGraph_graphPower hge
  · have hhalf : n / 2 ≤ k := by omega
    rw [cycleGraph_graphPower_eq_top_of_half_le hhalf,
      majorityCChromaticNum_completeGraph_fin (by omega)]
    symm
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mpr (by omega))
    · exact Nat.div_pos hnk (by omega : 0 < k + 1)

end PowerCycles

/-! ### Non-Vacuity and Benchmark Evaluations -/

section Witnesses

/-- Exact majority $C$-chromatic number of $P_8^3$:
$\overline{\chi}_{\geqslant}(P_8^3) = \lfloor 8 / 4 \rfloor = 2$. -/
theorem majorityCChromaticNum_pathGraph_eight_cube :
    majorityCChromaticNum ((pathGraph 8).graphPower 3) = 2 := by
  simpa using majorityCChromaticNum_pathGraph_graphPower (n := 8) (k := 3) (by decide) (by decide)

/-- Exact majority $C$-chromatic number of $C_8^2$:
$\overline{\chi}_{\geqslant}(C_8^2) = \lfloor 8 / 3 \rfloor = 2$. -/
theorem majorityCChromaticNum_cycleGraph_eight_square :
    majorityCChromaticNum ((cycleGraph 8).graphPower 2) = 2 := by
  simpa using majorityCChromaticNum_cycleGraph_graphPower (n := 8) (k := 2) (by decide)

/-- Exact majority $C$-chromatic number of $K_4 - e$:
$\overline{\chi}_{\geqslant}(K_4 - e) = 1$. -/
theorem majorityCChromaticNum_top_four_deleteEdge :
    majorityCChromaticNum
      ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s((0 : Fin 4), (3 : Fin 4))}) = 1 := by
  simpa using majorityCChromaticNum_top_deleteEdge (n := 4) (by decide)
    (by decide : (0 : Fin 4) ≠ 3)

end Witnesses

end Papers.arxiv_2604_20752
