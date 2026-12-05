module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22636.Defs
public import Papers.arxiv_2606_22636.Main
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Optimization.IntegerProgramming.VertexCone
public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import PaperLib.Combinatorics.GraphMinor.GridForcing.GridSparsifier
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mihail–Vazirani Conjecture for Fixed-Margin `0/1`-Matrix Polytopes

This module formalizes Section 2's unweighted edge expansion definition and Corollary 2.4
(`cor:MV-fixed-margin`) of Weibo Fu, Qian Qin, and Guanyang Wang, *Spectral Gap for the Binary
Fixed-Margin Swap Chain* (`arXiv:2606.22636`):

1. **Unweighted edge boundary and edge expansion (`edgeBoundary`, `HasEdgeExpansionAtLeastOne`)**:
   equivalence with `SimpleGraph.edgeCutCount` and `SimpleGraph.edgeCut`, vacuity when
   `Nat.card V ≤ 1`, and monotonicity under graph embeddings / spanning subgraphs.
2. **Swap graph `G_sw` and small-dimension degeneracy**: `Subsingleton (FixedMarginSpace r c)` when
   `m < 2 ∨ n < 2`, uniqueness of the `(θ, φ)` swap pair for distinct adjacent matrices, exact
   off-diagonal evaluation of `nonLazySwapMatrix`, Dirichlet energy and variance of indicators,
   and `HasEdgeExpansionAtLeastOne (swapGraph r c)` via `spectralGap_lazySwapMatrix_ge`.
3. **Fixed-margin polytope `P_{r,c}` and its 1-skeleton**: polyhedrality (`Convex.IsPolytope`),
   exact identification of extreme points with `FixedMarginSpace r c`, construction of the
   1-skeleton `polytopeGraph`, and explicit exposed-edge functionals proving every swap edge is an
   exposed polytope edge of `P_{r,c}`.
4. **Main Corollary (`cor_MV_fixed_margin`) and non-vacuity**: unweighted edge expansion at least
   `1` for the graph of `P_{r,c}` (`cor_MV_fixed_margin`, `cor_MV_fixed_margin_edgeCutCount`,
   `cor_MV_fixed_margin_edgeCut`) and a concrete non-vacuity witness on `3 × 3` permutation
   matrices (`nonvacuity_mv_perm3`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_22636

open Finset Matrix ProbabilityTheory

/-! ## Section 1: Unweighted Edge Boundary and Edge Expansion -/

/-- The unweighted edge boundary `∂_G U = {{x, y} ∈ E(G) : x ∈ U, y ∉ U}` of a vertex subset
`U : Set V` in a simple graph `G`. -/
def edgeBoundary {V : Type*} (G : SimpleGraph V) (U : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ x ∈ U, ∃ y ∉ U, e = s(x, y)}

/-- Definitional equation for `edgeBoundary`. -/
theorem edgeBoundary_def {V : Type*} (G : SimpleGraph V) (U : Set V) :
    edgeBoundary G U = {e ∈ G.edgeSet | ∃ x ∈ U, ∃ y ∉ U, e = s(x, y)} := by
  rfl

/-- Membership characterization for `edgeBoundary`. -/
@[simp, grind =]
theorem mem_edgeBoundary_iff {V : Type*} {G : SimpleGraph V} {U : Set V} {e : Sym2 V} :
    e ∈ edgeBoundary G U ↔ e ∈ G.edgeSet ∧ ∃ x ∈ U, ∃ y ∉ U, e = s(x, y) :=
  Iff.rfl

/-- Endpoint characterization for membership of `s(u, v)` in `edgeBoundary G U`. -/
theorem mem_edgeBoundary_mk_iff {V : Type*} {G : SimpleGraph V} {U : Set V} {u v : V} :
    s(u, v) ∈ edgeBoundary G U ↔ G.Adj u v ∧ ((u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U)) := by
  rw [mem_edgeBoundary_iff, SimpleGraph.mem_edgeSet]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

private lemma edgeBoundary_eq_coe_edgeCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    edgeBoundary G (U : Set V) = ((G.edgeCut U : Finset (Sym2 V)) : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [Finset.mem_coe, SimpleGraph.mem_edgeCut, mem_edgeBoundary_mk_iff, Finset.mem_coe,
      Finset.mem_coe]

/-- The cardinality of `edgeBoundary G U` equals `(G.edgeCut U).card`. -/
theorem ncard_edgeBoundary_eq_edgeCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (edgeBoundary G (U : Set V)).ncard = (G.edgeCut U).card := by
  rw [edgeBoundary_eq_coe_edgeCut, Set.ncard_coe_finset]

/-- The cardinality of `edgeBoundary G U` equals `G.edgeCutCount U`. -/
theorem ncard_edgeBoundary_eq_edgeCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (edgeBoundary G (U : Set V)).ncard = G.edgeCutCount U := by
  rw [ncard_edgeBoundary_eq_edgeCut, G.edgeCutCount_eq_card_filter U]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact SimpleGraph.mem_edgeCut.mpr ⟨hp.2.2, Or.inl ⟨hp.1, hp.2.1⟩⟩
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp₁.1 hp₂.2.1
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeCut] at he
      rcases he with ⟨huv, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, huv⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hu, huv.symm⟩,
          Sym2.eq_swap⟩

/-- A graph `G` is finite and has unweighted edge expansion at least `1` if `|∂_G U| ≥ |U|` for
every finite subset `U` with `0 < |U| ≤ |V| / 2`. -/
def HasEdgeExpansionAtLeastOne {V : Type*} (G : SimpleGraph V) : Prop :=
  Finite V ∧
    ∀ U : Finset V, 0 < U.card → 2 * U.card ≤ Nat.card V →
      U.card ≤ (edgeBoundary G (U : Set V)).ncard

/-- Definitional equation for `HasEdgeExpansionAtLeastOne`. -/
theorem hasEdgeExpansionAtLeastOne_def {V : Type*} (G : SimpleGraph V) :
    HasEdgeExpansionAtLeastOne G =
      (Finite V ∧
        ∀ U : Finset V, 0 < U.card → 2 * U.card ≤ Nat.card V →
          U.card ≤ (edgeBoundary G (U : Set V)).ncard) := by
  rfl

/-- Real-division characterization of `HasEdgeExpansionAtLeastOne` matching `0 < |U| ≤ |V| / 2`. -/
theorem hasEdgeExpansionAtLeastOne_iff_real_div {V : Type*} (G : SimpleGraph V) :
    HasEdgeExpansionAtLeastOne G ↔
      Finite V ∧
        ∀ U : Finset V, 0 < U.card → (U.card : ℝ) ≤ (Nat.card V : ℝ) / 2 →
          U.card ≤ (edgeBoundary G (U : Set V)).ncard := by
  refine and_congr_right fun _ ↦ forall_congr' fun U ↦ imp_congr_right fun _ ↦ ?_
  have hle : (2 * U.card ≤ Nat.card V) ↔ ((U.card : ℝ) ≤ (Nat.card V : ℝ) / 2) := by
    constructor
    · intro h
      have h' : (2 : ℝ) * (U.card : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast h
      linarith
    · intro h
      have h' : (2 : ℝ) * (U.card : ℝ) ≤ (Nat.card V : ℝ) := by linarith
      exact_mod_cast h'
  exact imp_congr_left hle

/-- Characterization of `HasEdgeExpansionAtLeastOne` via `SimpleGraph.edgeCutCount`. -/
theorem hasEdgeExpansionAtLeastOne_iff_edgeCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasEdgeExpansionAtLeastOne G ↔
      ∀ U : Finset V, 0 < U.card → 2 * U.card ≤ Fintype.card V → U.card ≤ G.edgeCutCount U := by
  refine ⟨fun ⟨_, h⟩ U hpos hhalf ↦ ?_, fun h ↦ ⟨inferInstance, fun U hpos hhalf ↦ ?_⟩⟩
  · rw [← ncard_edgeBoundary_eq_edgeCutCount]
    exact h U hpos (by rw [Nat.card_eq_fintype_card]; exact hhalf)
  · rw [ncard_edgeBoundary_eq_edgeCutCount]
    exact h U hpos (by rw [← Nat.card_eq_fintype_card]; exact hhalf)

/-- Characterization of `HasEdgeExpansionAtLeastOne` via `SimpleGraph.edgeCut`. -/
theorem hasEdgeExpansionAtLeastOne_iff_edgeCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasEdgeExpansionAtLeastOne G ↔
      ∀ U : Finset V, 0 < U.card → 2 * U.card ≤ Fintype.card V → U.card ≤ (G.edgeCut U).card := by
  refine ⟨fun ⟨_, h⟩ U hpos hhalf ↦ ?_, fun h ↦ ⟨inferInstance, fun U hpos hhalf ↦ ?_⟩⟩
  · rw [← ncard_edgeBoundary_eq_edgeCut]
    exact h U hpos (by rw [Nat.card_eq_fintype_card]; exact hhalf)
  · rw [ncard_edgeBoundary_eq_edgeCut]
    exact h U hpos (by rw [← Nat.card_eq_fintype_card]; exact hhalf)

/-- Any finite graph on at most one vertex has edge expansion at least `1` vacuously. -/
theorem hasEdgeExpansionAtLeastOne_of_natCard_le_one {V : Type*} [Finite V] (G : SimpleGraph V)
    (hV : Nat.card V ≤ 1) : HasEdgeExpansionAtLeastOne G := by
  refine ⟨‹Finite V›, fun U hU_pos hU_half ↦ ?_⟩
  omega

/-- Unweighted edge expansion is monotone under bijective graph embeddings. -/
theorem hasEdgeExpansionAtLeastOne_mono {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : V ≃ W) (hf : ∀ x y : V, H.Adj x y → G.Adj (f x) (f y))
    (hH : HasEdgeExpansionAtLeastOne H) : HasEdgeExpansionAtLeastOne G := by
  rcases hH with ⟨hfinV, hH⟩
  have hfinW : Finite W := Finite.of_equiv V f
  refine ⟨hfinW, fun U hU_pos hU_half ↦ ?_⟩
  let U' : Finset V := U.map f.symm.toEmbedding
  have hU'_card : U'.card = U.card := Finset.card_map _
  have hU'_pos : 0 < U'.card := by omega
  have hV_eq : Nat.card V = Nat.card W := Nat.card_congr f
  have hU'_half : 2 * U'.card ≤ Nat.card V := by omega
  have hH_bd := hH U' hU'_pos hU'_half
  have hsub : Sym2.map f '' edgeBoundary H (U' : Set V) ⊆ edgeBoundary G (U : Set W) := by
    rintro _ ⟨e, he, rfl⟩
    rw [mem_edgeBoundary_iff] at he ⊢
    rcases he with ⟨hedge, x, hx, y, hy, rfl⟩
    rw [SimpleGraph.mem_edgeSet] at hedge
    have hfx : f x ∈ U := by
      simpa [U'] using hx
    have hfy : f y ∉ U := by
      simpa [U'] using hy
    refine ⟨?_, f x, hfx, f y, hfy, rfl⟩
    rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
    exact hf x y hedge
  have hfin : (edgeBoundary G (U : Set W)).Finite := Set.toFinite _
  have hncard : (edgeBoundary H (U' : Set V)).ncard ≤ (edgeBoundary G (U : Set W)).ncard := by
    calc
      (edgeBoundary H (U' : Set V)).ncard
          = (Sym2.map f '' edgeBoundary H (U' : Set V)).ncard :=
            (Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)).symm
      _ ≤ (edgeBoundary G (U : Set W)).ncard := Set.ncard_le_ncard hsub hfin
  omega

/-- Adding edges to a graph preserves `HasEdgeExpansionAtLeastOne`. -/
theorem hasEdgeExpansionAtLeastOne_le {V : Type*} {H G : SimpleGraph V}
    (hle : H ≤ G) (hH : HasEdgeExpansionAtLeastOne H) : HasEdgeExpansionAtLeastOne G :=
  hasEdgeExpansionAtLeastOne_mono (Equiv.refl V) (fun _ _ h ↦ hle h) hH

/-! ## Section 2: Swap Graph `G_sw` and Expansion via Spectral Gap -/

/-- When `m < 2` or `n < 2`, every matrix in `FixedMarginSpace r c` is uniquely determined by
the margins `(r, c)`. -/
theorem subsingleton_fixedMarginSpace_of_lt_two {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (h : m < 2 ∨ n < 2) : Subsingleton (FixedMarginSpace r c) := by
  refine ⟨fun X Y ↦ Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
  rcases h with hm | hn
  · have hm1 : m = 1 := by
      have hi : 0 < m := Fin.pos i
      omega
    subst hm1
    have hc := (X.2.2 j).trans (Y.2.2 j).symm
    simp only [colSum_apply, Fin.sum_univ_one] at hc
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    cases hX : X.1 0 j <;> cases hY : Y.1 0 j <;> simp [hX, hY] at hc ⊢
  · have hn1 : n = 1 := by
      have hj : 0 < n := Fin.pos j
      omega
    subst hn1
    have hr := (X.2.1 i).trans (Y.2.1 i).symm
    simp only [rowSum_apply, Fin.sum_univ_one] at hr
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    cases hX : X.1 i 0 <;> cases hY : Y.1 i 0 <;> simp [hX, hY] at hr ⊢

/-- The simple swap graph `G_sw` on `FixedMarginSpace r c`, where two distinct matrices are
adjacent iff they differ by a single `2 × 2` checkerboard swap. -/
def swapGraph {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) : SimpleGraph (FixedMarginSpace r c) where
  Adj X Y := X ≠ Y ∧ ∃ θ : IndexPair m, ∃ φ : IndexPair n, swapMove θ φ X = Y
  symm := ⟨by
    rintro X Y ⟨hne, θ, φ, h⟩
    exact ⟨hne.symm, θ, φ, (swapMove_eq_iff θ φ X Y).mp h⟩⟩
  loopless := ⟨by
    rintro X ⟨hne, _⟩
    exact hne rfl⟩

/-- Adjacency characterization for `swapGraph`. -/
@[simp, grind =]
theorem swapGraph_adj_iff {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {X Y : FixedMarginSpace r c} :
    (swapGraph r c).Adj X Y ↔ X ≠ Y ∧ ∃ θ : IndexPair m, ∃ φ : IndexPair n, swapMove θ φ X = Y :=
  Iff.rfl

/-- Scoped decidability instance for adjacency in `swapGraph`. -/
scoped instance instDecidableRelSwapGraphAdj {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    DecidableRel (swapGraph r c).Adj :=
  fun X Y ↦ decidable_of_iff
    (X ≠ Y ∧ ∃ θ : IndexPair m, ∃ φ : IndexPair n, swapMove θ φ X = Y)
    (swapGraph_adj_iff).symm

private lemma isSwitchableOnPairs_of_swapMove_ne {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {θ : IndexPair m} {φ : IndexPair n} {X Y : FixedMarginSpace r c}
    (hXY : X ≠ Y) (hswap : swapMove θ φ X = Y) :
    IsSwitchableOnPairs X.1 θ φ := by
  by_contra hnot
  apply hXY
  apply Subtype.ext
  ext i j
  rw [← hswap, swapMove_val, swapOnPairs_apply]
  simp [hnot]

private lemma mem_indexPair_iff_exists_ne_of_swapMove {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {θ : IndexPair m} {φ : IndexPair n} {X Y : FixedMarginSpace r c}
    (hXY : X ≠ Y) (hswap : swapMove θ φ X = Y) :
    (∀ i : Fin m, i ∈ θ.1 ↔ ∃ j : Fin n, Y.1 i j ≠ X.1 i j) ∧
      (∀ j : Fin n, j ∈ φ.1 ↔ ∃ i : Fin m, Y.1 i j ≠ X.1 i j) := by
  have hsw : IsSwitchableOnPairs X.1 θ φ := isSwitchableOnPairs_of_swapMove_ne hXY hswap
  have hθne : θ.1.Nonempty := Finset.card_pos.mp (by omega : 0 < θ.1.card)
  have hφne : φ.1.Nonempty := Finset.card_pos.mp (by omega : 0 < φ.1.card)
  refine ⟨fun i ↦ ⟨fun hi ↦ ?_, ?_⟩, fun j ↦ ⟨fun hj ↦ ?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hφne
    refine ⟨j, ?_⟩
    rw [← hswap, swapMove_val, swapOnPairs_apply]
    simp [hsw, hi, hj]
  · rintro ⟨j, hjne⟩
    by_contra hi
    apply hjne
    rw [← hswap, swapMove_val]
    exact swapOnPairs_eq_of_not_mem X.1 θ φ (Or.inl hi)
  · obtain ⟨i, hi⟩ := hθne
    refine ⟨i, ?_⟩
    rw [← hswap, swapMove_val, swapOnPairs_apply]
    simp [hsw, hi, hj]
  · rintro ⟨i, hine⟩
    by_contra hj
    apply hine
    rw [← hswap, swapMove_val]
    exact swapOnPairs_eq_of_not_mem X.1 θ φ (Or.inr hj)

/-- When `X ≠ Y` are adjacent in `swapGraph r c`, there is a unique pair `(θ, φ)` such that
`swapMove θ φ X = Y`. -/
theorem existsUnique_swapMove_of_ne {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {X Y : FixedMarginSpace r c} (hXY : X ≠ Y) (hadj : (swapGraph r c).Adj X Y) :
    ∃! p : IndexPair m × IndexPair n, swapMove p.1 p.2 X = Y := by
  rcases (swapGraph_adj_iff.mp hadj).2 with ⟨θ₀, φ₀, h₀⟩
  refine ⟨(θ₀, φ₀), h₀, ?_⟩
  rintro ⟨θ, φ⟩ h
  have h0_iff := mem_indexPair_iff_exists_ne_of_swapMove hXY h₀
  have h_iff := mem_indexPair_iff_exists_ne_of_swapMove hXY h
  ext1
  · apply Subtype.ext
    ext i
    exact (h_iff.1 i).trans (h0_iff.1 i).symm
  · apply Subtype.ext
    ext j
    exact (h_iff.2 j).trans (h0_iff.2 j).symm

/-- Off-diagonal entries of `nonLazySwapMatrix` equal `((m.choose 2) * (n.choose 2))⁻¹` on swap
edges and `0` otherwise. -/
theorem nonLazySwapMatrix_eq_of_ne {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    {X Y : FixedMarginSpace r c} (hXY : X ≠ Y) [Decidable ((swapGraph r c).Adj X Y)] :
    nonLazySwapMatrix r c X Y =
      if (swapGraph r c).Adj X Y then ((m.choose 2 : ℝ) * (n.choose 2 : ℝ))⁻¹ else 0 := by
  rw [nonLazySwapMatrix_apply]
  split_ifs with hadj
  · obtain ⟨⟨θ₀, φ₀⟩, h₀, huniq⟩ := existsUnique_swapMove_of_ne hXY hadj
    have hsum :
        ∑ θ : IndexPair m, ∑ φ : IndexPair n,
            (if swapMove θ φ X = Y then (1 : ℝ) else 0) = 1 := by
      have hcongr :
          ∑ θ : IndexPair m, ∑ φ : IndexPair n,
              (if swapMove θ φ X = Y then (1 : ℝ) else 0) =
            ∑ θ : IndexPair m, ∑ φ : IndexPair n,
              if θ = θ₀ ∧ φ = φ₀ then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
        have heq : swapMove θ φ X = Y ↔ θ = θ₀ ∧ φ = φ₀ := by
          constructor
          · intro h
            have hp := huniq (θ, φ) h
            exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
          · rintro ⟨rfl, rfl⟩
            exact h₀
        simp [heq]
      rw [hcongr]
      simp [ite_and]
    rw [hsum, mul_one]
  · have hzero :
        ∑ θ : IndexPair m, ∑ φ : IndexPair n,
            (if swapMove θ φ X = Y then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun θ _ ↦ Finset.sum_eq_zero fun φ _ ↦ ?_
      have hne : swapMove θ φ X ≠ Y := fun h ↦ hadj ⟨hXY, θ, φ, h⟩
      simp [hne]
    rw [hzero, mul_zero]

/-- The Dirichlet energy of the lazy swap chain is half that of the non-lazy swap chain. -/
theorem dirichletEnergy_lazySwapMatrix_eq_half_nonLazy {m n : ℕ} (r : Fin m → ℕ)
    (c : Fin n → ℕ) (f : FixedMarginSpace r c → ℝ) :
    (lazySwapMatrix r c).dirichletEnergy (uniformDist (FixedMarginSpace r c)) f =
      (1 / 2 : ℝ) *
        (nonLazySwapMatrix r c).dirichletEnergy (uniformDist (FixedMarginSpace r c)) f := by
  rw [Matrix.dirichletEnergy_def, Matrix.dirichletForm_def, Matrix.dirichletEnergy_def,
    Matrix.dirichletForm_def, lazySwapMatrix_def, Matrix.lazyChain_def, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec]
  have hsub :
      f - (1 / 2 : ℝ) • (f + nonLazySwapMatrix r c *ᵥ f) =
        (1 / 2 : ℝ) • (f - nonLazySwapMatrix r c *ᵥ f) := by
    ext X
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [hsub, l2Inner_comm, l2Inner_smul_left, l2Inner_comm]

/-- Dirichlet energy of an indicator function `1_U` for the non-lazy swap chain. -/
theorem dirichletEnergy_nonLazySwapMatrix_indicator {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (U : Finset (FixedMarginSpace r c)) :
    (nonLazySwapMatrix r c).dirichletEnergy (uniformDist (FixedMarginSpace r c))
        (Set.indicator (U : Set (FixedMarginSpace r c)) 1) =
      ((edgeBoundary (swapGraph r c) (U : Set (FixedMarginSpace r c))).ncard : ℝ) /
        ((m.choose 2 : ℝ) * (n.choose 2 : ℝ) * (Fintype.card (FixedMarginSpace r c) : ℝ)) := by
  classical
  have hstoch := isStochasticMatrix_nonLazySwapMatrix r c hm hn
  have hrev := isReversibleMeasure_nonLazySwapMatrix r c
  rw [Matrix.dirichletEnergy_indicator hstoch hrev (U : Set (FixedMarginSpace r c))]
  have hterm :
      ∑ X : FixedMarginSpace r c, ∑ Y : FixedMarginSpace r c,
          (if X ∈ (U : Set (FixedMarginSpace r c)) ∧ Y ∉ (U : Set (FixedMarginSpace r c)) then
            uniformDist (FixedMarginSpace r c) X * nonLazySwapMatrix r c X Y else 0) =
        ∑ X : FixedMarginSpace r c, ∑ Y : FixedMarginSpace r c,
          if X ∈ U ∧ Y ∉ U ∧ (swapGraph r c).Adj X Y then
            ((Fintype.card (FixedMarginSpace r c) : ℝ) *
              ((m.choose 2 : ℝ) * (n.choose 2 : ℝ)))⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hX : X ∈ U <;> by_cases hY : Y ∈ U
    · simp [hX, hY]
    · have hXY : X ≠ Y := fun h ↦ hY (h ▸ hX)
      simp only [Finset.mem_coe, hX, hY, not_false_eq_true, and_self, ↓reduceIte,
        uniformDist_apply, nonLazySwapMatrix_eq_of_ne r c hXY, true_and]
      split_ifs with hadj
      · simp only [mul_inv]
      · rw [mul_zero]
    · simp [hX, hY]
    · simp [hX, hY]
  rw [hterm, ← Fintype.sum_prod_type
    (fun p : FixedMarginSpace r c × FixedMarginSpace r c ↦
      if p.1 ∈ U ∧ p.2 ∉ U ∧ (swapGraph r c).Adj p.1 p.2 then
        ((Fintype.card (FixedMarginSpace r c) : ℝ) *
          ((m.choose 2 : ℝ) * (n.choose 2 : ℝ)))⁻¹ else 0)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← (swapGraph r c).edgeCutCount_eq_card_filter U, ← ncard_edgeBoundary_eq_edgeCutCount]
  ring

/-- Stationary variance of an indicator function `1_U` under `uniformDist (FixedMarginSpace r c)`.
-/
theorem l2Var_uniformDist_indicator {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (U : Finset (FixedMarginSpace r c)) :
    l2Var (uniformDist (FixedMarginSpace r c))
        (Set.indicator (U : Set (FixedMarginSpace r c)) 1) =
      ((U.card : ℝ) / (Fintype.card (FixedMarginSpace r c) : ℝ)) *
        (1 - (U.card : ℝ) / (Fintype.card (FixedMarginSpace r c) : ℝ)) := by
  rw [ProbabilityTheory.l2Var_indicator_finset]
  have hsum : ∑ X ∈ U, uniformDist (FixedMarginSpace r c) X =
      (U.card : ℝ) / (Fintype.card (FixedMarginSpace r c) : ℝ) := by
    simp [uniformDist_apply, div_eq_mul_inv]
  rw [hsum]

/-- The unweighted swap graph `swapGraph r c` has edge expansion at least `1` whenever
`FixedMarginSpace r c` is nonempty (`main.tex` L1220-1292). -/
theorem swapGraph_hasEdgeExpansionAtLeastOne {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] :
    HasEdgeExpansionAtLeastOne (swapGraph r c) := by
  by_cases hdim : m < 2 ∨ n < 2
  · have := subsingleton_fixedMarginSpace_of_lt_two (r := r) (c := c) hdim
    exact hasEdgeExpansionAtLeastOne_of_natCard_le_one (swapGraph r c)
      (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr this)
  · have hm : 2 ≤ m := by omega
    have hn : 2 ≤ n := by omega
    refine ⟨inferInstance, fun U hU_pos hU_half ↦ ?_⟩
    rw [Nat.card_eq_fintype_card] at hU_half
    set N : ℝ := (Fintype.card (FixedMarginSpace r c) : ℝ)
    set M : ℝ := (m.choose 2 : ℝ) * (n.choose 2 : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hm_pos : (0 : ℝ) < (m.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
    have hn_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
    have hM_pos : 0 < M := mul_pos hm_pos hn_pos
    let f : FixedMarginSpace r c → ℝ := Set.indicator (U : Set (FixedMarginSpace r c)) 1
    have hvar_nn : 0 ≤ l2Var (uniformDist (FixedMarginSpace r c)) f :=
      l2Var_nonneg (isProbDist_uniformDist (FixedMarginSpace r c)) f
    have hgap : M⁻¹ ≤ (lazySwapMatrix r c).spectralGap := by
      dsimp only [M]
      rw [mul_inv]
      exact spectralGap_lazySwapMatrix_ge r c hm hn
    have hpoincare := Matrix.spectralGap_mul_l2Var_le_dirichletEnergy
      (isStochasticMatrix_lazySwapMatrix r c hm hn)
      (isReversibleMeasure_lazySwapMatrix r c)
      (isProbDist_uniformDist (FixedMarginSpace r c))
      (uniformDist_pos (FixedMarginSpace r c)) f
    have h1 : M⁻¹ * l2Var (uniformDist (FixedMarginSpace r c)) f ≤
        (lazySwapMatrix r c).dirichletEnergy (uniformDist (FixedMarginSpace r c)) f :=
      (mul_le_mul_of_nonneg_right hgap hvar_nn).trans hpoincare
    rw [dirichletEnergy_lazySwapMatrix_eq_half_nonLazy] at h1
    have h2 : (2 / M) * l2Var (uniformDist (FixedMarginSpace r c)) f ≤
        (nonLazySwapMatrix r c).dirichletEnergy (uniformDist (FixedMarginSpace r c)) f := by
      rw [div_eq_mul_inv]
      linarith
    rw [l2Var_uniformDist_indicator, dirichletEnergy_nonLazySwapMatrix_indicator r c hm hn U] at h2
    change (2 / M) * ((U.card : ℝ) / N * (1 - (U.card : ℝ) / N)) ≤
      ((edgeBoundary (swapGraph r c) (U : Set (FixedMarginSpace r c))).ncard : ℝ) / (M * N) at h2
    have h3 : 2 * (U.card : ℝ) * (1 - (U.card : ℝ) / N) ≤
        ((edgeBoundary (swapGraph r c) (U : Set (FixedMarginSpace r c))).ncard : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h2 (mul_pos hM_pos hN_pos).le
      have hlhs : (2 / M) * ((U.card : ℝ) / N * (1 - (U.card : ℝ) / N)) * (M * N) =
          2 * (U.card : ℝ) * (1 - (U.card : ℝ) / N) := by
        field_simp [hM_pos.ne', hN_pos.ne']
      have hrhs :
          ((edgeBoundary (swapGraph r c) (U : Set (FixedMarginSpace r c))).ncard : ℝ) / (M * N) *
              (M * N) =
            ((edgeBoundary (swapGraph r c) (U : Set (FixedMarginSpace r c))).ncard : ℝ) := by
        field_simp [hM_pos.ne', hN_pos.ne']
      linarith
    have hU_le : 2 * (U.card : ℝ) ≤ N := by
      dsimp only [N]
      exact_mod_cast hU_half
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (U.card : ℝ) / N := by
      have hdiv : (U.card : ℝ) / N ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    have h4 : (U.card : ℝ) ≤ 2 * (U.card : ℝ) * (1 - (U.card : ℝ) / N) := by
      have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * (U.card : ℝ))
      linarith
    exact_mod_cast h4.trans h3

/-! ## Section 3: Fixed-Margin Polytope `P_{r,c}` and 1-Skeleton -/

/-- Entrywise embedding of an `m × n` Boolean matrix into `Matrix (Fin m) (Fin n) ℝ`. -/
def boolMatrixToReal {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if X i j then 1 else 0

/-- Definitional equation for `boolMatrixToReal`. -/
theorem boolMatrixToReal_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool) :
    boolMatrixToReal X = Matrix.of fun i j ↦ if X i j then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `boolMatrixToReal`. -/
@[simp]
theorem boolMatrixToReal_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    boolMatrixToReal X i j = if X i j then 1 else 0 := by
  rfl

/-- `boolMatrixToReal` is injective. -/
theorem boolMatrixToReal_injective {m n : ℕ} :
    Function.Injective (boolMatrixToReal (m := m) (n := n)) := by
  intro X Y hXY
  ext i j
  have hij := congrFun (congrFun hXY i) j
  simp only [boolMatrixToReal_apply] at hij
  cases hX : X i j <;> cases hY : Y i j <;> simp [hX, hY] at hij ⊢

/-- The fixed-margin `0/1`-matrix polytope `P_{r,c} = conv(Ω(r, c))` inside
`Matrix (Fin m) (Fin n) ℝ`. -/
def fixedMarginPolytope {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  convexHull ℝ (Set.range fun X : FixedMarginSpace r c ↦ boolMatrixToReal X.1)

/-- Definitional equation for `fixedMarginPolytope`. -/
theorem fixedMarginPolytope_def {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    fixedMarginPolytope r c =
      convexHull ℝ (Set.range fun X : FixedMarginSpace r c ↦ boolMatrixToReal X.1) := by
  rfl

/-- Every fixed-margin `0/1`-matrix polytope is a convex polytope in `Matrix (Fin m) (Fin n) ℝ`. -/
theorem isPolytope_fixedMarginPolytope {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    Convex.IsPolytope (fixedMarginPolytope r c) := by
  refine ⟨Finset.univ.image fun X : FixedMarginSpace r c ↦ boolMatrixToReal X.1, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, fixedMarginPolytope_def]

private lemma mem_fixedMarginPolytope_entry_bounds {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ fixedMarginPolytope r c) (i : Fin m) (j : Fin n) :
    0 ≤ Z i j ∧ Z i j ≤ 1 := by
  let box : Set (Matrix (Fin m) (Fin n) ℝ) := {W | ∀ i' j', 0 ≤ W i' j' ∧ W i' j' ≤ 1}
  have hbox_conv : Convex ℝ box := by
    intro W₁ hW₁ W₂ hW₂ a b ha hb hab i' j'
    obtain ⟨h₁0, h₁1⟩ := hW₁ i' j'
    obtain ⟨h₂0, h₂1⟩ := hW₂ i' j'
    refine ⟨?_, ?_⟩
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      positivity
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        a * W₁ i' j' + b * W₂ i' j' ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left h₁1 ha) (mul_le_mul_of_nonneg_left h₂1 hb)
        _ = 1 := by linarith
  have hgen : Set.range (fun X : FixedMarginSpace r c ↦ boolMatrixToReal X.1) ⊆ box := by
    rintro _ ⟨X, rfl⟩ i' j'
    cases h : X.1 i' j' <;> simp [h]
  exact convexHull_min hgen hbox_conv hZ i j

private lemma mem_fixedMarginPolytope_rowSum {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ fixedMarginPolytope r c) (i : Fin m) :
    ∑ j : Fin n, Z i j = (r i : ℝ) := by
  let S : Set (Matrix (Fin m) (Fin n) ℝ) := {W | ∀ i', ∑ j : Fin n, W i' j = (r i' : ℝ)}
  have hS_conv : Convex ℝ S := by
    intro W₁ hW₁ W₂ hW₂ a b ha hb hab i'
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hW₁ i', hW₂ i']
    calc
      a * (r i' : ℝ) + b * (r i' : ℝ) = (a + b) * (r i' : ℝ) := by ring
      _ = (r i' : ℝ) := by rw [hab, one_mul]
  have hgen : Set.range (fun X : FixedMarginSpace r c ↦ boolMatrixToReal X.1) ⊆ S := by
    rintro _ ⟨X, rfl⟩ i'
    have hr := X.2.1 i'
    rw [rowSum_apply] at hr
    have hcast : (∑ j : Fin n, boolMatrixToReal X.1 i' j) =
        ((∑ j : Fin n, if X.1 i' j then 1 else 0 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases h : X.1 i' j <;> simp [h]
    rw [hcast, hr]
  exact convexHull_min hgen hS_conv hZ i

private lemma mem_fixedMarginPolytope_colSum {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ fixedMarginPolytope r c) (j : Fin n) :
    ∑ i : Fin m, Z i j = (c j : ℝ) := by
  let S : Set (Matrix (Fin m) (Fin n) ℝ) := {W | ∀ j', ∑ i : Fin m, W i j' = (c j' : ℝ)}
  have hS_conv : Convex ℝ S := by
    intro W₁ hW₁ W₂ hW₂ a b ha hb hab j'
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hW₁ j', hW₂ j']
    calc
      a * (c j' : ℝ) + b * (c j' : ℝ) = (a + b) * (c j' : ℝ) := by ring
      _ = (c j' : ℝ) := by rw [hab, one_mul]
  have hgen : Set.range (fun X : FixedMarginSpace r c ↦ boolMatrixToReal X.1) ⊆ S := by
    rintro _ ⟨X, rfl⟩ j'
    have hc := X.2.2 j'
    rw [colSum_apply] at hc
    have hcast : (∑ i : Fin m, boolMatrixToReal X.1 i j') =
        ((∑ i : Fin m, if X.1 i j' then 1 else 0 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases h : X.1 i j' <;> simp [h]
    rw [hcast, hc]
  exact convexHull_min hgen hS_conv hZ j

/-- The extreme points of `fixedMarginPolytope r c` are precisely the embedded `0/1` matrices of
`FixedMarginSpace r c`. -/
theorem extremePoints_fixedMarginPolytope {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    (fixedMarginPolytope r c).extremePoints ℝ =
      Set.range (fun X : FixedMarginSpace r c ↦ boolMatrixToReal X.1) := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨X, rfl⟩
  refine ⟨subset_convexHull ℝ _ ⟨X, rfl⟩, fun Z₁ hZ₁ Z₂ hZ₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  ext i j
  have hZ₁_bd := mem_fixedMarginPolytope_entry_bounds hZ₁ i j
  have hZ₂_bd := mem_fixedMarginPolytope_entry_bounds hZ₂ i j
  have hij : a * Z₁ i j + b * Z₂ i j = boolMatrixToReal X.1 i j := by
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hcomb i) j
  cases hX : X.1 i j
  · simp only [boolMatrixToReal_apply, hX, Bool.false_eq_true, ↓reduceIte] at hij ⊢
    nlinarith [hZ₁_bd.1, hZ₂_bd.1]
  · simp only [boolMatrixToReal_apply, hX, ↓reduceIte] at hij ⊢
    nlinarith [hZ₁_bd.2, hZ₂_bd.2]

/-- Equivalence between `FixedMarginSpace r c` and the extreme points of `fixedMarginPolytope r c`.
-/
noncomputable def fixedMarginExtremePointEquiv {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    FixedMarginSpace r c ≃ ↥((fixedMarginPolytope r c).extremePoints ℝ) where
  toFun X := ⟨boolMatrixToReal X.1, (extremePoints_fixedMarginPolytope r c).symm ▸ ⟨X, rfl⟩⟩
  invFun u := Classical.choose ((extremePoints_fixedMarginPolytope r c).subset u.2)
  left_inv X := by
    have hmem : boolMatrixToReal X.1 ∈ (fixedMarginPolytope r c).extremePoints ℝ := by
      rw [extremePoints_fixedMarginPolytope]
      exact ⟨X, rfl⟩
    have hspec := Classical.choose_spec ((extremePoints_fixedMarginPolytope r c).subset hmem)
    exact Subtype.ext (boolMatrixToReal_injective hspec)
  right_inv u := by
    apply Subtype.ext
    exact Classical.choose_spec ((extremePoints_fixedMarginPolytope r c).subset u.2)

/-- Underlying matrix value of `fixedMarginExtremePointEquiv r c X`. -/
@[simp]
theorem coe_fixedMarginExtremePointEquiv {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (X : FixedMarginSpace r c) :
    ((fixedMarginExtremePointEquiv r c X :
        ↥((fixedMarginPolytope r c).extremePoints ℝ)) : Matrix (Fin m) (Fin n) ℝ) =
      boolMatrixToReal X.1 := by
  rfl

/-- The set of extreme points of `fixedMarginPolytope r c` is finite. -/
theorem finite_extremePoints_fixedMarginPolytope {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    ((fixedMarginPolytope r c).extremePoints ℝ).Finite :=
  Finite.of_equiv (FixedMarginSpace r c) (fixedMarginExtremePointEquiv r c)

/-- The cardinality of the extreme points of `fixedMarginPolytope r c` equals
`Fintype.card (FixedMarginSpace r c)`. -/
theorem natCard_extremePoints_fixedMarginPolytope {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    Nat.card ↥((fixedMarginPolytope r c).extremePoints ℝ) =
      Fintype.card (FixedMarginSpace r c) := by
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (fixedMarginExtremePointEquiv r c)).symm

/-- The 1-skeleton (vertex-edge graph) of a convex set / polytope `P`, with vertices
`P.extremePoints ℝ` and edges given by closed segments forming 1-dimensional extreme subsets of
`P`. -/
def polytopeGraph {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) :
    SimpleGraph ↥(P.extremePoints ℝ) where
  Adj u v := (u : E) ≠ (v : E) ∧ Optimization.IsPolytopeEdge P (segment ℝ (u : E) (v : E))
  symm := ⟨by
    rintro u v ⟨hne, hedge⟩
    refine ⟨hne.symm, ?_⟩
    rwa [segment_symm]⟩
  loopless := ⟨by
    rintro u ⟨hne, _⟩
    exact hne rfl⟩

/-- Adjacency characterization for `polytopeGraph`. -/
@[simp, grind =]
theorem polytopeGraph_adj_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}
    {u v : ↥(P.extremePoints ℝ)} :
    (polytopeGraph P).Adj u v ↔
      (u : E) ≠ (v : E) ∧ Optimization.IsPolytopeEdge P (segment ℝ (u : E) (v : E)) :=
  Iff.rfl

private noncomputable def swapExposingFunctional {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) Bool) : StrongDual ℝ (Matrix (Fin m) (Fin n) ℝ) :=
  let dPos : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun p ↦ X p.1 p.2 = true ∧ Y p.1 p.2 = true
  let dNeg : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun p ↦ X p.1 p.2 = false ∧ Y p.1 p.2 = false
  { toFun := fun Z ↦ (∑ p ∈ dPos, Z p.1 p.2) - (∑ p ∈ dNeg, Z p.1 p.2)
    map_add' := fun Z₁ Z₂ ↦ by
      simp only [Matrix.add_apply, Finset.sum_add_distrib]
      ring
    map_smul' := fun a Z ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
      ring
    cont := by
      refine Continuous.sub ?_ ?_
      · exact continuous_finsetSum _ fun p _ ↦ continuous_id.matrix_elem p.1 p.2
      · exact continuous_finsetSum _ fun p _ ↦ continuous_id.matrix_elem p.1 p.2 }

private lemma row_pair_sum_eq_of_eq_outside {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {X : FixedMarginSpace r c} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hZ : Z ∈ fixedMarginPolytope r c)
    {u v : Fin n} (huv : u ≠ v)
    (i : Fin m)
    (hrest : ∀ j : Fin n, j ≠ u → j ≠ v → Z i j = boolMatrixToReal X.1 i j) :
    Z i u + Z i v = boolMatrixToReal X.1 i u + boolMatrixToReal X.1 i v := by
  have hZsum := mem_fixedMarginPolytope_rowSum hZ i
  have hXsum := mem_fixedMarginPolytope_rowSum
    (subset_convexHull ℝ _ (⟨X, rfl⟩ : _ ∈ Set.range _)) i
  have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hsplit : ∀ W : Matrix (Fin m) (Fin n) ℝ,
      ∑ j : Fin n, W i j =
        W i u + W i v + ∑ j ∈ (Finset.univ.erase u).erase v, W i j := by
    intro W
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ hv_mem]
    ring
  rw [hsplit Z] at hZsum
  rw [hsplit (boolMatrixToReal X.1)] at hXsum
  have htail :
      ∑ j ∈ (Finset.univ.erase u).erase v, Z i j =
        ∑ j ∈ (Finset.univ.erase u).erase v, boolMatrixToReal X.1 i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
    have hju : j ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    exact hrest j hju hjv
  linarith

private lemma col_pair_sum_eq_of_eq_outside {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {X : FixedMarginSpace r c} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hZ : Z ∈ fixedMarginPolytope r c)
    {a b : Fin m} (hab : a ≠ b)
    (j : Fin n)
    (hrest : ∀ i : Fin m, i ≠ a → i ≠ b → Z i j = boolMatrixToReal X.1 i j) :
    Z a j + Z b j = boolMatrixToReal X.1 a j + boolMatrixToReal X.1 b j := by
  have hZsum := mem_fixedMarginPolytope_colSum hZ j
  have hXsum := mem_fixedMarginPolytope_colSum
    (subset_convexHull ℝ _ (⟨X, rfl⟩ : _ ∈ Set.range _)) j
  have hb_mem : b ∈ (Finset.univ : Finset (Fin m)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hsplit : ∀ W : Matrix (Fin m) (Fin n) ℝ,
      ∑ i : Fin m, W i j =
        W a j + W b j + ∑ i ∈ (Finset.univ.erase a).erase b, W i j := by
    intro W
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb_mem]
    ring
  rw [hsplit Z] at hZsum
  rw [hsplit (boolMatrixToReal X.1)] at hXsum
  have htail :
      ∑ i ∈ (Finset.univ.erase a).erase b, Z i j =
        ∑ i ∈ (Finset.univ.erase a).erase b, boolMatrixToReal X.1 i j := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    exact hrest i hia hib
  linarith

/-- Every edge of `swapGraph r c` embeds as an exposed closed segment in `fixedMarginPolytope r c`
(`main.tex` L1302-1332). -/
theorem isExposed_segment_of_swapAdj {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {X Y : FixedMarginSpace r c} (hadj : (swapGraph r c).Adj X Y) :
    IsExposed ℝ (fixedMarginPolytope r c)
      (segment ℝ (boolMatrixToReal X.1) (boolMatrixToReal Y.1)) := by
  rcases swapGraph_adj_iff.mp hadj with ⟨hXY, θ, φ, hswap⟩
  let dPos : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun p ↦ X.1 p.1 p.2 = true ∧ Y.1 p.1 p.2 = true
  let dNeg : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun p ↦ X.1 p.1 p.2 = false ∧ Y.1 p.1 p.2 = false
  let L : StrongDual ℝ (Matrix (Fin m) (Fin n) ℝ) := swapExposingFunctional X.1 Y.1
  have hL_eval : ∀ W : Matrix (Fin m) (Fin n) ℝ,
      L W = (∑ p ∈ dPos, W p.1 p.2) - (∑ p ∈ dNeg, W p.1 p.2) := fun _ ↦ rfl
  have hL_le : ∀ W ∈ fixedMarginPolytope r c, L W ≤ (dPos.card : ℝ) := by
    intro W hW
    rw [hL_eval]
    have hpos_le : ∑ p ∈ dPos, W p.1 p.2 ≤ (dPos.card : ℝ) := by
      calc
        ∑ p ∈ dPos, W p.1 p.2 ≤ ∑ _p ∈ dPos, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ (mem_fixedMarginPolytope_entry_bounds hW p.1 p.2).2
        _ = (dPos.card : ℝ) := by simp
    have hneg_ge : 0 ≤ ∑ p ∈ dNeg, W p.1 p.2 :=
      Finset.sum_nonneg fun p _ ↦ (mem_fixedMarginPolytope_entry_bounds hW p.1 p.2).1
    linarith
  have hLX : L (boolMatrixToReal X.1) = (dPos.card : ℝ) := by
    rw [hL_eval]
    have h1 : ∑ p ∈ dPos, boolMatrixToReal X.1 p.1 p.2 = (dPos.card : ℝ) := by
      have hterm : ∀ p ∈ dPos, boolMatrixToReal X.1 p.1 p.2 = 1 := fun p hp ↦ by
        simp [(Finset.mem_filter.mp hp).2.1]
      rw [Finset.sum_congr rfl hterm]
      simp
    have h2 : ∑ p ∈ dNeg, boolMatrixToReal X.1 p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp [(Finset.mem_filter.mp hp).2.1]
    rw [h1, h2, sub_zero]
  have hLY : L (boolMatrixToReal Y.1) = (dPos.card : ℝ) := by
    rw [hL_eval]
    have h1 : ∑ p ∈ dPos, boolMatrixToReal Y.1 p.1 p.2 = (dPos.card : ℝ) := by
      have hterm : ∀ p ∈ dPos, boolMatrixToReal Y.1 p.1 p.2 = 1 := fun p hp ↦ by
        simp [(Finset.mem_filter.mp hp).2.2]
      rw [Finset.sum_congr rfl hterm]
      simp
    have h2 : ∑ p ∈ dNeg, boolMatrixToReal Y.1 p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp [(Finset.mem_filter.mp hp).2.2]
    rw [h1, h2, sub_zero]
  have hX_mem : boolMatrixToReal X.1 ∈ fixedMarginPolytope r c :=
    subset_convexHull ℝ _ ⟨X, rfl⟩
  have hY_mem : boolMatrixToReal Y.1 ∈ fixedMarginPolytope r c :=
    subset_convexHull ℝ _ ⟨Y, rfl⟩
  have h_eq : L.toExposed (fixedMarginPolytope r c) =
      segment ℝ (boolMatrixToReal X.1) (boolMatrixToReal Y.1) := by
    ext Z
    rw [ContinuousLinearMap.toExposed, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hZ, hZmax⟩
      have hLZ_ge : (dPos.card : ℝ) ≤ L Z := by
        simpa [hLX] using hZmax (boolMatrixToReal X.1) hX_mem
      have hLZ_eq : L Z = (dPos.card : ℝ) := le_antisymm (hL_le Z hZ) hLZ_ge
      rw [hL_eval] at hLZ_eq
      have hpos_le : ∑ p ∈ dPos, Z p.1 p.2 ≤ ∑ _p ∈ dPos, (1 : ℝ) :=
        Finset.sum_le_sum fun p _ ↦ (mem_fixedMarginPolytope_entry_bounds hZ p.1 p.2).2
      have hpos_eq1 : (∑ _p ∈ dPos, (1 : ℝ)) = (dPos.card : ℝ) := by simp
      have hneg_ge : 0 ≤ ∑ p ∈ dNeg, Z p.1 p.2 :=
        Finset.sum_nonneg fun p _ ↦ (mem_fixedMarginPolytope_entry_bounds hZ p.1 p.2).1
      have hpos_sum_eq : ∑ p ∈ dPos, Z p.1 p.2 = ∑ _p ∈ dPos, (1 : ℝ) := by linarith
      have hneg_sum_eq : ∑ p ∈ dNeg, Z p.1 p.2 = 0 := by linarith
      have hZ_pos : ∀ p ∈ dPos, Z p.1 p.2 = 1 :=
        (Finset.sum_eq_sum_iff_of_le fun p _ ↦
          (mem_fixedMarginPolytope_entry_bounds hZ p.1 p.2).2).mp hpos_sum_eq
      have hZ_neg : ∀ p ∈ dNeg, Z p.1 p.2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
          (mem_fixedMarginPolytope_entry_bounds hZ p.1 p.2).1).mp hneg_sum_eq
      have hsw : IsSwitchableOnPairs X.1 θ φ := isSwitchableOnPairs_of_swapMove_ne hXY hswap
      obtain ⟨a, b, hab, rfl⟩ := exists_eq_mkIndexPair θ
      obtain ⟨u, v, huv, rfl⟩ := exists_eq_mkIndexPair φ
      have hsw' : IsSwitchable X.1 a b u v :=
        (isSwitchableOnPairs_mkIndexPair_iff X.1 hab huv).mp hsw
      have hY_eq : Y.1 = swapBlockMatrix X.1 a b u v := by
        rw [← hswap, swapMove_val, swapOnPairs_mkIndexPair]
      have hout : ∀ (i : Fin m) (j : Fin n),
          (i ≠ a ∧ i ≠ b) ∨ (j ≠ u ∧ j ≠ v) → Z i j = boolMatrixToReal X.1 i j := by
        intro i j hij
        have hnot_mem : i ∉ (mkIndexPair hab).1 ∨ j ∉ (mkIndexPair huv).1 := by
          simpa [mkIndexPair_val] using hij
        have hYX : Y.1 i j = X.1 i j := by
          rw [← hswap, swapMove_val]
          exact swapOnPairs_eq_of_not_mem X.1 (mkIndexPair hab) (mkIndexPair huv) hnot_mem
        cases hXij : X.1 i j
        · have hp : (i, j) ∈ dNeg :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXij, hYX.trans hXij⟩
          simpa [boolMatrixToReal_apply, hXij] using hZ_neg (i, j) hp
        · have hp : (i, j) ∈ dPos :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXij, hYX.trans hXij⟩
          simpa [boolMatrixToReal_apply, hXij] using hZ_pos (i, j) hp
      have hra := row_pair_sum_eq_of_eq_outside hZ huv a fun j hju hjv ↦ hout a j (Or.inr ⟨hju,
        hjv⟩)
      have hrb := row_pair_sum_eq_of_eq_outside hZ huv b fun j hju hjv ↦ hout b j (Or.inr ⟨hju,
        hjv⟩)
      have hcu := col_pair_sum_eq_of_eq_outside hZ hab u fun i hia hib ↦ hout i u (Or.inl ⟨hia,
        hib⟩)
      have hcv := col_pair_sum_eq_of_eq_outside hZ hab v fun i hia hib ↦ hout i v (Or.inl ⟨hia,
        hib⟩)
      rcases (isSwitchable_iff X.1 a b u v).mp hsw' with ⟨_, _, hcase | hcase⟩
      · rcases hcase with ⟨hau, hav, hbu, hbv⟩
        have hZau_bd := mem_fixedMarginPolytope_entry_bounds hZ a u
        refine ⟨Z a u, 1 - Z a u, hZau_bd.1, sub_nonneg.mpr hZau_bd.2, add_sub_cancel _ _, ?_⟩
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hi : i = a ∨ i = b
        · by_cases hj : j = u ∨ j = v
          · have hYau : Y.1 a u = false := by simp [hY_eq, swapBlockMatrix_apply, hsw', hau]
            have hYav : Y.1 a v = true := by simp [hY_eq, swapBlockMatrix_apply, hsw', hav]
            have hYbu : Y.1 b u = true := by simp [hY_eq, swapBlockMatrix_apply, hsw', hbu]
            have hYbv : Y.1 b v = false := by simp [hY_eq, swapBlockMatrix_apply, hsw', hbv]
            simp only [boolMatrixToReal_apply, hau, hav, hbu, hbv, Bool.false_eq_true,
              ↓reduceIte] at hra hrb hcu hcv
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
              simp only [boolMatrixToReal_apply, hau, hav, hbu, hbv, hYau, hYav, hYbu, hYbv,
                Bool.false_eq_true, ↓reduceIte] <;> linarith
          · have hj' : j ≠ u ∧ j ≠ v := not_or.mp hj
            have hZij := hout i j (Or.inr hj')
            have hYij : Y.1 i j = X.1 i j := by
              rw [hY_eq]
              exact swapBlockMatrix_eq_of_not_mem X.1 a b u v (Or.inr (by simp [hj'.1, hj'.2]))
            have hBY : boolMatrixToReal Y.1 i j = boolMatrixToReal X.1 i j := by
              simp only [boolMatrixToReal_apply, hYij]
            rw [hBY, ← hZij]
            ring
        · have hi' : i ≠ a ∧ i ≠ b := not_or.mp hi
          have hZij := hout i j (Or.inl hi')
          have hYij : Y.1 i j = X.1 i j := by
            rw [hY_eq]
            exact swapBlockMatrix_eq_of_not_mem X.1 a b u v (Or.inl (by simp [hi'.1, hi'.2]))
          have hBY : boolMatrixToReal Y.1 i j = boolMatrixToReal X.1 i j := by
            simp only [boolMatrixToReal_apply, hYij]
          rw [hBY, ← hZij]
          ring
      · rcases hcase with ⟨hau, hav, hbu, hbv⟩
        have hZav_bd := mem_fixedMarginPolytope_entry_bounds hZ a v
        refine ⟨Z a v, 1 - Z a v, hZav_bd.1, sub_nonneg.mpr hZav_bd.2, add_sub_cancel _ _, ?_⟩
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hi : i = a ∨ i = b
        · by_cases hj : j = u ∨ j = v
          · have hYau : Y.1 a u = true := by simp [hY_eq, swapBlockMatrix_apply, hsw', hau]
            have hYav : Y.1 a v = false := by simp [hY_eq, swapBlockMatrix_apply, hsw', hav]
            have hYbu : Y.1 b u = false := by simp [hY_eq, swapBlockMatrix_apply, hsw', hbu]
            have hYbv : Y.1 b v = true := by simp [hY_eq, swapBlockMatrix_apply, hsw', hbv]
            simp only [boolMatrixToReal_apply, hau, hav, hbu, hbv, Bool.false_eq_true,
              ↓reduceIte] at hra hrb hcu hcv
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
              simp only [boolMatrixToReal_apply, hau, hav, hbu, hbv, hYau, hYav, hYbu, hYbv,
                Bool.false_eq_true, ↓reduceIte] <;> linarith
          · have hj' : j ≠ u ∧ j ≠ v := not_or.mp hj
            have hZij := hout i j (Or.inr hj')
            have hYij : Y.1 i j = X.1 i j := by
              rw [hY_eq]
              exact swapBlockMatrix_eq_of_not_mem X.1 a b u v (Or.inr (by simp [hj'.1, hj'.2]))
            have hBY : boolMatrixToReal Y.1 i j = boolMatrixToReal X.1 i j := by
              simp only [boolMatrixToReal_apply, hYij]
            rw [hBY, ← hZij]
            ring
        · have hi' : i ≠ a ∧ i ≠ b := not_or.mp hi
          have hZij := hout i j (Or.inl hi')
          have hYij : Y.1 i j = X.1 i j := by
            rw [hY_eq]
            exact swapBlockMatrix_eq_of_not_mem X.1 a b u v (Or.inl (by simp [hi'.1, hi'.2]))
          have hBY : boolMatrixToReal Y.1 i j = boolMatrixToReal X.1 i j := by
            simp only [boolMatrixToReal_apply, hYij]
          rw [hBY, ← hZij]
          ring
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      refine ⟨(convex_convexHull ℝ _).segment_subset hX_mem hY_mem ⟨s, t, hs, ht, hst, rfl⟩,
        fun W hW ↦ ?_⟩
      have hcomb : L (s • boolMatrixToReal X.1 + t • boolMatrixToReal Y.1) = (dPos.card : ℝ) := by
        rw [map_add, map_smul, map_smul, hLX, hLY, smul_eq_mul, smul_eq_mul]
        calc
          s * (dPos.card : ℝ) + t * (dPos.card : ℝ) = (s + t) * (dPos.card : ℝ) := by ring
          _ = (dPos.card : ℝ) := by rw [hst, one_mul]
      rw [hcomb]
      exact hL_le W hW
  rw [← h_eq]
  exact ContinuousLinearMap.toExposed.isExposed

/-- Every edge of `swapGraph r c` gives a 1-dimensional polytope edge of `fixedMarginPolytope r c`.
-/
theorem isPolytopeEdge_segment_of_swapAdj {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {X Y : FixedMarginSpace r c} (hadj : (swapGraph r c).Adj X Y) :
    Optimization.IsPolytopeEdge (fixedMarginPolytope r c)
      (segment ℝ (boolMatrixToReal X.1) (boolMatrixToReal Y.1)) := by
  have hXY : X ≠ Y := (swapGraph_adj_iff.mp hadj).1
  have hne : boolMatrixToReal Y.1 ≠ boolMatrixToReal X.1 := fun h ↦
    hXY.symm (Subtype.ext (boolMatrixToReal_injective h))
  exact Optimization.isPolytopeEdge_segment_of_isExtreme hne
    (isExposed_segment_of_swapAdj hadj).isExtreme

/-- Every adjacency in `swapGraph r c` pushes forward to an adjacency in
`polytopeGraph (fixedMarginPolytope r c)`. -/
theorem polytopeGraph_adj_of_swapGraph_adj {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {X Y : FixedMarginSpace r c} (hadj : (swapGraph r c).Adj X Y) :
    (polytopeGraph (fixedMarginPolytope r c)).Adj
      (fixedMarginExtremePointEquiv r c X) (fixedMarginExtremePointEquiv r c Y) := by
  have hXY : X ≠ Y := (swapGraph_adj_iff.mp hadj).1
  have hne :
      ((fixedMarginExtremePointEquiv r c X :
          ↥((fixedMarginPolytope r c).extremePoints ℝ)) : Matrix (Fin m) (Fin n) ℝ) ≠
        ((fixedMarginExtremePointEquiv r c Y :
          ↥((fixedMarginPolytope r c).extremePoints ℝ)) : Matrix (Fin m) (Fin n) ℝ) := by
    simp only [coe_fixedMarginExtremePointEquiv]
    exact fun h ↦ hXY (Subtype.ext (boolMatrixToReal_injective h))
  refine polytopeGraph_adj_iff.mpr ⟨hne, ?_⟩
  simpa only [coe_fixedMarginExtremePointEquiv] using isPolytopeEdge_segment_of_swapAdj hadj

/-! ## Section 4: Corollary `cor:MV-fixed-margin` and Non-Vacuity Witness -/

/-- **Corollary 2.4 (`cor:MV-fixed-margin`, Mihail–Vazirani for fixed-margin `0/1`-matrix
polytopes)**: for every feasible pair of margins `(r, c)`, the 1-skeleton graph of `P_{r,c}` has
unweighted edge expansion at least `1`. -/
theorem cor_MV_fixed_margin {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] :
    HasEdgeExpansionAtLeastOne (polytopeGraph (fixedMarginPolytope r c)) :=
  hasEdgeExpansionAtLeastOne_mono (fixedMarginExtremePointEquiv r c)
    (fun _ _ h ↦ polytopeGraph_adj_of_swapGraph_adj h)
    (swapGraph_hasEdgeExpansionAtLeastOne r c)

/-- Explicit `edgeCutCount` formulation of Corollary 2.4 (`cor:MV-fixed-margin`). -/
theorem cor_MV_fixed_margin_edgeCutCount {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)]
    [Fintype ↥((fixedMarginPolytope r c).extremePoints ℝ)]
    [DecidableEq ↥((fixedMarginPolytope r c).extremePoints ℝ)]
    [DecidableRel (polytopeGraph (fixedMarginPolytope r c)).Adj]
    (U : Finset ↥((fixedMarginPolytope r c).extremePoints ℝ))
    (hU_pos : 0 < U.card)
    (hU_half : 2 * U.card ≤ Fintype.card ↥((fixedMarginPolytope r c).extremePoints ℝ)) :
    U.card ≤ (polytopeGraph (fixedMarginPolytope r c)).edgeCutCount U :=
  (hasEdgeExpansionAtLeastOne_iff_edgeCutCount
    (polytopeGraph (fixedMarginPolytope r c))).mp
    (cor_MV_fixed_margin r c) U hU_pos hU_half

/-- Explicit `edgeCut` formulation of Corollary 2.4 (`cor:MV-fixed-margin`). -/
theorem cor_MV_fixed_margin_edgeCut {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)]
    [Fintype ↥((fixedMarginPolytope r c).extremePoints ℝ)]
    [DecidableEq ↥((fixedMarginPolytope r c).extremePoints ℝ)]
    [DecidableRel (polytopeGraph (fixedMarginPolytope r c)).Adj]
    (U : Finset ↥((fixedMarginPolytope r c).extremePoints ℝ))
    (hU_pos : 0 < U.card)
    (hU_half : 2 * U.card ≤ Fintype.card ↥((fixedMarginPolytope r c).extremePoints ℝ)) :
    U.card ≤ ((polytopeGraph (fixedMarginPolytope r c)).edgeCut U).card :=
  (hasEdgeExpansionAtLeastOne_iff_edgeCut
    (polytopeGraph (fixedMarginPolytope r c))).mp
    (cor_MV_fixed_margin r c) U hU_pos hU_half

private def perm3RowCol : Fin 3 → ℕ := fun _ ↦ 1

private def perm3MatId : FixedMarginSpace perm3RowCol perm3RowCol :=
  ⟨Matrix.of fun i j ↦ decide (i = j),
    fun i ↦ by rw [rowSum_apply]; fin_cases i <;> decide,
    fun j ↦ by rw [colSum_apply]; fin_cases j <;> decide⟩

private def perm3MatAnti : FixedMarginSpace perm3RowCol perm3RowCol :=
  ⟨Matrix.of fun i j ↦ decide (i.1 + j.1 = 2),
    fun i ↦ by rw [rowSum_apply]; fin_cases i <;> decide,
    fun j ↦ by rw [colSum_apply]; fin_cases j <;> decide⟩

private def perm3ToFixedMargin (σ : Equiv.Perm (Fin 3)) :
    FixedMarginSpace perm3RowCol perm3RowCol :=
  ⟨Matrix.of fun i j ↦ decide (σ i = j),
    fun i ↦ by
      rw [rowSum_apply]
      change ∑ j : Fin 3, (if decide (σ i = j) then 1 else 0) = 1
      simp only [decide_eq_true_eq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte],
    fun j ↦ by
      rw [colSum_apply]
      change ∑ i : Fin 3, (if decide (σ i = j) then 1 else 0) = 1
      have huniq : (∑ i : Fin 3, if σ i = j then 1 else 0) =
          if σ (σ.symm j) = j then 1 else 0 := by
        refine Finset.sum_eq_single (σ.symm j) ?_ ?_
        · intro i _ hi
          have hne : σ i ≠ j := fun h ↦ hi (σ.injective (h.trans (σ.apply_symm_apply j).symm))
          simp [hne]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      simpa [decide_eq_true_eq] using huniq⟩

private lemma fixedMargin_fin3_row_exists_unique
    (X : FixedMarginSpace perm3RowCol perm3RowCol) (i : Fin 3) :
    ∃! j : Fin 3, X.1 i j = true := by
  have hrow := X.2.1 i
  rw [rowSum_apply] at hrow
  have hcard : (Finset.univ.filter fun j : Fin 3 ↦ X.1 i j = true).card = 1 := by
    rw [Finset.card_filter]
    simpa [perm3RowCol] using hrow
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  refine ⟨j, ?_, fun j' hj' ↦ ?_⟩
  · have hmem : j ∈ Finset.univ.filter fun k : Fin 3 ↦ X.1 i k = true := by
      rw [hj]
      exact Finset.mem_singleton_self j
    exact (Finset.mem_filter.mp hmem).2
  · have hmem : j' ∈ Finset.univ.filter fun k : Fin 3 ↦ X.1 i k = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'⟩
    rw [hj, Finset.mem_singleton] at hmem
    exact hmem

private lemma fixedMargin_fin3_col_exists_unique
    (X : FixedMarginSpace perm3RowCol perm3RowCol) (j : Fin 3) :
    ∃! i : Fin 3, X.1 i j = true := by
  have hcol := X.2.2 j
  rw [colSum_apply] at hcol
  have hcard : (Finset.univ.filter fun i : Fin 3 ↦ X.1 i j = true).card = 1 := by
    rw [Finset.card_filter]
    simpa [perm3RowCol] using hcol
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, ?_, fun i' hi' ↦ ?_⟩
  · have hmem : i ∈ Finset.univ.filter fun k : Fin 3 ↦ X.1 k j = true := by
      rw [hi]
      exact Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp hmem).2
  · have hmem : i' ∈ Finset.univ.filter fun k : Fin 3 ↦ X.1 k j = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'⟩
    rw [hi, Finset.mem_singleton] at hmem
    exact hmem

private noncomputable def perm3EquivFixedMargin :
    Equiv.Perm (Fin 3) ≃ FixedMarginSpace perm3RowCol perm3RowCol where
  toFun := perm3ToFixedMargin
  invFun X :=
    { toFun := fun i ↦ (fixedMargin_fin3_row_exists_unique X i).choose
      invFun := fun j ↦ (fixedMargin_fin3_col_exists_unique X j).choose
      left_inv := fun i ↦ by
        set j := (fixedMargin_fin3_row_exists_unique X i).choose
        have hj : X.1 i j = true := (fixedMargin_fin3_row_exists_unique X i).choose_spec.1
        exact ((fixedMargin_fin3_col_exists_unique X j).choose_spec.2 i hj).symm
      right_inv := fun j ↦ by
        set i := (fixedMargin_fin3_col_exists_unique X j).choose
        have hi : X.1 i j = true := (fixedMargin_fin3_col_exists_unique X j).choose_spec.1
        exact ((fixedMargin_fin3_row_exists_unique X i).choose_spec.2 j hi).symm }
  left_inv σ := by
    refine Equiv.ext fun i ↦ ?_
    have hmem : (perm3ToFixedMargin σ).1 i (σ i) = true := by
      simp [perm3ToFixedMargin]
    exact ((fixedMargin_fin3_row_exists_unique (perm3ToFixedMargin σ) i).choose_spec.2 (σ i)
      hmem).symm
  right_inv X := by
    apply Subtype.ext
    ext i j
    simp only [perm3ToFixedMargin, Matrix.of_apply, Equiv.coe_fn_mk]
    have hspec := (fixedMargin_fin3_row_exists_unique X i).choose_spec
    by_cases h : (fixedMargin_fin3_row_exists_unique X i).choose = j
    · subst h
      simp [hspec.1]
    · have hne : X.1 i j ≠ true := fun ht ↦ h (hspec.2 j ht).symm
      cases hX : X.1 i j <;> simp [h, hX] at hne ⊢

/-- Non-vacuity witness for Corollary 2.4 (`cor:MV-fixed-margin`) on the `3 × 3` permutation
matrices (`r = c = (1, 1, 1)`): `FixedMarginSpace r c` is nontrivial, the fixed-margin polytope
has `6` extreme points, its 1-skeleton has unweighted edge expansion at least `1`, and the
explicit 2-element subset `{I, J}` satisfies `|∂ U| ≥ 2`. -/
theorem nonvacuity_mv_perm3 :
    let r : Fin 3 → ℕ := fun _ ↦ 1
    let c : Fin 3 → ℕ := fun _ ↦ 1
    Nontrivial (FixedMarginSpace r c) ∧
      Nat.card ((fixedMarginPolytope r c).extremePoints ℝ) = 6 ∧
      HasEdgeExpansionAtLeastOne (polytopeGraph (fixedMarginPolytope r c)) ∧
      ∃ U : Finset ↥((fixedMarginPolytope r c).extremePoints ℝ),
        U.card = 2 ∧ 2 * U.card ≤ 6 ∧
          2 ≤ (edgeBoundary (polytopeGraph (fixedMarginPolytope r c)) (U : Set _)).ncard := by
  intro r c
  have hne : perm3MatId ≠ perm3MatAnti := by
    intro h
    have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp [perm3MatId, perm3MatAnti] at h00
  have hnt : Nontrivial (FixedMarginSpace r c) := ⟨⟨perm3MatId, perm3MatAnti, hne⟩⟩
  have : Nonempty (FixedMarginSpace r c) := ⟨perm3MatId⟩
  have hcard_space : Fintype.card (FixedMarginSpace r c) = 6 := by
    change Fintype.card (FixedMarginSpace perm3RowCol perm3RowCol) = 6
    rw [← Fintype.card_congr perm3EquivFixedMargin, Fintype.card_perm, Fintype.card_fin]
    decide
  have hcard_ext : Nat.card ((fixedMarginPolytope r c).extremePoints ℝ) = 6 := by
    rw [natCard_extremePoints_fixedMarginPolytope r c, hcard_space]
  have hexp : HasEdgeExpansionAtLeastOne (polytopeGraph (fixedMarginPolytope r c)) :=
    cor_MV_fixed_margin r c
  let u₀ : ↥((fixedMarginPolytope r c).extremePoints ℝ) :=
    fixedMarginExtremePointEquiv r c perm3MatId
  let u₁ : ↥((fixedMarginPolytope r c).extremePoints ℝ) :=
    fixedMarginExtremePointEquiv r c perm3MatAnti
  have hu_ne : u₀ ≠ u₁ := fun h ↦ hne ((fixedMarginExtremePointEquiv r c).injective h)
  classical
  let U : Finset ↥((fixedMarginPolytope r c).extremePoints ℝ) := {u₀, u₁}
  have hU_card : U.card = 2 := Finset.card_pair hu_ne
  have hU_half : 2 * U.card ≤ 6 := by
    rw [hU_card]
    norm_num
  have hU_bd : 2 ≤ (edgeBoundary (polytopeGraph (fixedMarginPolytope r c)) (U : Set _)).ncard := by
    simpa [hU_card] using hexp.2 U (by omega) (by rw [hcard_ext]; exact hU_half)
  exact ⟨hnt, hcard_ext, hexp, ⟨U, hU_card, hU_half, hU_bd⟩⟩

end Papers.arxiv_2606_22636

end
