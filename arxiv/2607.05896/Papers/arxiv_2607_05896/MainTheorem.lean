module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Yang, "On the maximal anti-Ramsey
   problem of Burr, Erdős, Graham, and Sós for $P_4$", arXiv:2607.05896 (v1),
   https://arxiv.org/abs/2607.05896v1. Original paper copyright (c) 2026 Zixuan Yang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2607_05896.DenseCoreCount

/-!
# Rainbow-`P₄` Dense-Core Color Classes and Quadratic Maximal Anti-Ramsey Lower Bound

This module completes the formalization of Zixuan Yang, *On the maximal anti-Ramsey problem of Burr,
Erdős, Graham, and Sós for $P_4$* (`arXiv:2607.05896v1`), proving Claims 2 and 3, Lemma 1(i), the
combined Lemma 1, and the main quadratic lower bound Theorem 1 together with its positive
resolution of Problem 1 for all
`ε ≥ 1 / 2`:

1. **Dense-core restricted edge colorings**: `denseCoreEmbedding` (`F ↪g G`), `denseCoreColoring`
   (pullback of `c : G.EdgeLabeling α` to `F = denseCoreGraph G`), and `activeDenseCoreColors`
   (colors appearing on `E(F)`).
2. **Claim 2 and matching color classes**: for `70 ≤ Fintype.card V`, every vertex in
   `U = denseCoreVerts G` has `G`-degree strictly greater than `2`, so any two distinct adjacent
   edges in `F` of the same color extend to a non-rainbow copy of `P₄` in `G`; hence each color
   class restricted to `E(F)` is a matching (`SimpleGraph.IsMatchingSet`).
3. **Claim 3 and Lemma 1(i)**: no edge of `G` can join
   endpoints of two vertex-disjoint same-colored edges of `F` without forming a non-rainbow `P₄` in
   `G`; combined with Claim 2, every color class restricted to `E(F)` is an induced matching of `F`
   (`SimpleGraph.IsInducedMatching`), completing Lemma 1 (`dense_core_lemma`).
4. **Proof of Theorem 1 and Problem 1 for `ε ≥ 1 / 2`**:
   nonempty color classes on `E(F)` partition `E(F)` into induced matchings, forcing more than
   `n ^ 2 / 72` active colors on `E(F)` and hence `n ^ 2 / 72 < χ_S(G, P₄)` whenever
   `|E(Gᶜ)| ≤ n ^ (3 / 2)` and `1089 ≤ n`; for `ε ≥ 1 / 2`, every `n`-vertex graph with at least
   `n.choose 2 - ⌊n ^ (2 - ε)⌋₊` edges satisfies `|E(Gᶜ)| ≤ n ^ (3 / 2)`, yielding
   `n ^ 2 / 72 < χ_S(n, n.choose 2 - ⌊n ^ (2 - ε)⌋₊, P₄)`.
5. **Floor/subtraction totalization guards and intended-domain non-vacuity witness**: exact integer
   agreement of `n.choose 2 - ⌊n ^ (2 - ε)⌋₊` for `ε ≥ 1 / 2, n ≥ 6`, and a concrete non-complete
   `1089`-vertex graph at the critical threshold `ε = 1 / 2` jointly inhabiting all hypotheses.

## Main declarations

- **Dense-core coloring restriction**:
  `Papers.arxiv_2607_05896.denseCoreEmbedding`, `Papers.arxiv_2607_05896.denseCoreColoring`,
  `Papers.arxiv_2607_05896.edgeSet_labelGraph_denseCoreColoring_eq_preimage`,
  `Papers.arxiv_2607_05896.activeDenseCoreColors`.
- **Claims 2 & 3 and Lemma 1**:
  `Papers.arxiv_2607_05896.two_lt_ncard_neighborSet_of_mem_denseCoreVerts`,
  `Papers.arxiv_2607_05896.denseCore_adjacent_edges_ne_color`,
  `Papers.arxiv_2607_05896.isMatchingSet_edgeSet_labelGraph_denseCoreColoring`,
  `Papers.arxiv_2607_05896.denseCore_disjoint_same_color_not_adj`,
  `Papers.arxiv_2607_05896.isInducedMatching_edgeSet_labelGraph_denseCoreColoring`,
  `Papers.arxiv_2607_05896.dense_core_lemma`.
- **Main Theorem and Problem 1 resolution**:
  `Papers.arxiv_2607_05896.sq_div_72_lt_card_activeDenseCoreColors`,
  `Papers.arxiv_2607_05896.sq_div_72_lt_card_palette_of_isRainbowCopyColoring`,
  `Papers.arxiv_2607_05896.sq_div_72_lt_strongAntiRamseyNumber_of_ncard_compl_le`,
  `Papers.arxiv_2607_05896.floor_rpow_two_sub_le_choose_two`,
  `Papers.arxiv_2607_05896.cast_choose_two_sub_floor_eq_int_floor`,
  `Papers.arxiv_2607_05896.ncard_compl_edgeSet_le_rpow_three_div_two`,
  `Papers.arxiv_2607_05896.sq_div_72_lt_maxAntiRamseyNumber_pathGraph_four_of_le`,
  `Papers.arxiv_2607_05896.exists_sq_div_72_lt_maxAntiRamseyNumber_pathGraph_four`,
  `Papers.arxiv_2607_05896.hasQuadraticP4AntiRamseyBound_of_one_half_le`.
- **Intended-domain non-vacuity witness**:
  `Papers.arxiv_2607_05896.exists_noncomplete_graph_denseCore_witness`.

## Source correspondence

Corresponds to `p4_quadratic_lower_bound.tex` (`arXiv:2607.05896v1`):
- Section 2, `\label{c1}` (Claim 2, lines 270–286 & line 302):
  `Papers.arxiv_2607_05896.two_lt_ncard_neighborSet_of_mem_denseCoreVerts`,
  `Papers.arxiv_2607_05896.denseCore_adjacent_edges_ne_color`,
  `Papers.arxiv_2607_05896.isMatchingSet_edgeSet_labelGraph_denseCoreColoring`.
- Section 2, `\label{c2}` (Claim 3, lines 289–299):
  `Papers.arxiv_2607_05896.denseCore_disjoint_same_color_not_adj`.
- Section 2, `\label{lem:dense-core}` (Lemma 1(i) and combined Lemma 1, lines 220–229, 302–304):
  `Papers.arxiv_2607_05896.isInducedMatching_edgeSet_labelGraph_denseCoreColoring`,
  `Papers.arxiv_2607_05896.dense_core_lemma`.
- Section 1 `\label{thm:main}` (lines 196–203), `\label{prob:1.3}` (lines 186–194), and Section 2
  Proof of Theorem 1 (lines 427–447):
  `Papers.arxiv_2607_05896.sq_div_72_lt_card_activeDenseCoreColors`,
  `Papers.arxiv_2607_05896.sq_div_72_lt_card_palette_of_isRainbowCopyColoring`,
  `Papers.arxiv_2607_05896.sq_div_72_lt_strongAntiRamseyNumber_of_ncard_compl_le`,
  `Papers.arxiv_2607_05896.ncard_compl_edgeSet_le_rpow_three_div_two`,
  `Papers.arxiv_2607_05896.sq_div_72_lt_maxAntiRamseyNumber_pathGraph_four_of_le`,
  `Papers.arxiv_2607_05896.exists_sq_div_72_lt_maxAntiRamseyNumber_pathGraph_four`,
  `Papers.arxiv_2607_05896.hasQuadraticP4AntiRamseyBound_of_one_half_le`.

## Formalization Notes

None in Section 2 or Theorem 1; see `README.md#formalization-notes` for the Section 1
induced-matching note.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2607_05896

/-! ### 1. Dense-Core Restricted Edge Colorings and `P₄` Copy Construction -/

section DenseCoreColoring

/-- Canonical induced-subgraph embedding `denseCoreGraph G ↪g G` mapping `u` to `u.1`. -/
@[expose] def denseCoreEmbedding {V : Type*} [Fintype V] (G : SimpleGraph V) :
    denseCoreGraph G ↪g G where
  toFun := Subtype.val
  inj' := Subtype.coe_injective
  map_rel_iff' := fun {_ _} ↦ denseCoreGraph_adj.symm

lemma denseCoreEmbedding_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    denseCoreEmbedding G =
      { toFun := Subtype.val, inj' := Subtype.coe_injective,
        map_rel_iff' := fun {_ _} ↦ denseCoreGraph_adj.symm } := by
  rfl

@[simp, grind =]
theorem denseCoreEmbedding_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    (u : denseCoreVerts G) :
    denseCoreEmbedding G u = u.1 := by
  rfl

/-- Restriction of an edge coloring `c : G.EdgeLabeling α` to the dense-core subgraph
`denseCoreGraph G` via pullback along `denseCoreEmbedding G`. -/
def denseCoreColoring {V α : Type*} [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    (denseCoreGraph G).EdgeLabeling α :=
  c.pullback (denseCoreEmbedding G).toHom

lemma denseCoreColoring_def {V α : Type*} [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    denseCoreColoring G c = c.pullback (denseCoreEmbedding G).toHom := by
  rfl

@[simp, grind =]
theorem denseCoreColoring_apply {V α : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.EdgeLabeling α) (e : (denseCoreGraph G).edgeSet) :
    denseCoreColoring G c e =
      c ⟨Sym2.map Subtype.val e.1, (denseCoreEmbedding G).toHom.map_mem_edgeSet e.2⟩ := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ u v => rfl

/-- Characterization of the color-`k` edge set of `denseCoreColoring G c` on `denseCoreGraph G`. -/
theorem edgeSet_labelGraph_denseCoreColoring {V α : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.EdgeLabeling α) (k : α) :
    ((denseCoreColoring G c).labelGraph k).edgeSet =
      {e : Sym2 (denseCoreVerts G) |
        ∃ he : e ∈ (denseCoreGraph G).edgeSet, denseCoreColoring G c ⟨e, he⟩ = k} :=
  EdgeLabeling.edgeSet_labelGraph (denseCoreColoring G c) k

/-- The color-`k` edge set of `denseCoreColoring G c` coincides with the preimage of the color-`k`
edge set `(c.labelGraph k).edgeSet` of `G` under `Sym2.map Subtype.val`. -/
theorem edgeSet_labelGraph_denseCoreColoring_eq_preimage {V α : Type*} [Fintype V]
    {G : SimpleGraph V} (c : G.EdgeLabeling α) (k : α) :
    ((denseCoreColoring G c).labelGraph k).edgeSet =
      Sym2.map Subtype.val ⁻¹' (c.labelGraph k).edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp [EdgeLabeling.edgeSet_labelGraph, Sym2.map_mk]

private def mkPathFourCopy {V : Type*} {G : SimpleGraph V} (v₀ v₁ v₂ v₃ : V)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hadj01 : G.Adj v₀ v₁) (hadj12 : G.Adj v₁ v₂) (hadj23 : G.Adj v₂ v₃) :
    Copy (pathGraph 4) G := by
  let f : Fin 4 → V
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
    | 3 => v₃
  have hfinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  refine { toHom := { toFun := f, map_rel' := ?_ }, injective' := hfinj }
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [f, pathGraph_adj, hadj01.symm, hadj12.symm, hadj23.symm]

private lemma mkPathFourCopy_edge01 {V : Type*} {G : SimpleGraph V} (v₀ v₁ v₂ v₃ : V)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hadj01 : G.Adj v₀ v₁) (hadj12 : G.Adj v₁ v₂) (hadj23 : G.Adj v₂ v₃) :
    (mkPathFourCopy v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 hadj01 hadj12 hadj23).mapEdgeSet
        ⟨s(0, 1), by decide⟩ =
      ⟨s(v₀, v₁), hadj01⟩ :=
  Subtype.ext rfl

private lemma mkPathFourCopy_edge12 {V : Type*} {G : SimpleGraph V} (v₀ v₁ v₂ v₃ : V)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hadj01 : G.Adj v₀ v₁) (hadj12 : G.Adj v₁ v₂) (hadj23 : G.Adj v₂ v₃) :
    (mkPathFourCopy v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 hadj01 hadj12 hadj23).mapEdgeSet
        ⟨s(1, 2), by decide⟩ =
      ⟨s(v₁, v₂), hadj12⟩ :=
  Subtype.ext rfl

private lemma mkPathFourCopy_edge23 {V : Type*} {G : SimpleGraph V} (v₀ v₁ v₂ v₃ : V)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hadj01 : G.Adj v₀ v₁) (hadj12 : G.Adj v₁ v₂) (hadj23 : G.Adj v₂ v₃) :
    (mkPathFourCopy v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 hadj01 hadj12 hadj23).mapEdgeSet
        ⟨s(2, 3), by decide⟩ =
      ⟨s(v₂, v₃), hadj23⟩ :=
  Subtype.ext rfl

end DenseCoreColoring

/-! ### 2. Claims 2 and 3 and Lemma 1 -/

section DenseCoreColorClasses

private lemma ncard_neighborSet_add_ncard_compl_neighborSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard + (Gᶜ.neighborSet v).ncard = Fintype.card V - 1 := by
  classical
  have hdisj : Disjoint (G.neighborSet v) (Gᶜ.neighborSet v) := by
    rw [Set.disjoint_left]
    intro u hu huc
    simp only [mem_neighborSet, compl_adj] at hu huc
    exact huc.2 hu
  have hunion : G.neighborSet v ∪ Gᶜ.neighborSet v = ({v} : Set V)ᶜ := by
    ext u
    simp only [Set.mem_union, mem_neighborSet, compl_adj, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun huv ↦ huv.ne.symm) (fun ⟨hvu, _⟩ ↦ hvu.symm),
      fun huv ↦ if h : G.Adj v u then .inl h else .inr ⟨Ne.symm huv, h⟩⟩
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
  have hpart := Set.ncard_add_ncard_compl ({v} : Set V)
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hpart
  omega

/-- Degree bound in Claim 2: for `70 ≤ Fintype.card V`, every vertex
`y ∈ denseCoreVerts G` satisfies `2 < (G.neighborSet y).ncard` (`d_G(y) = n - 1 - d_H(y) > 2`). -/
theorem two_lt_ncard_neighborSet_of_mem_denseCoreVerts {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 70 ≤ Fintype.card V) {y : V} (hy : y ∈ denseCoreVerts G) :
    2 < (G.neighborSet y).ncard := by
  have hn_r : (70 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ)
  have hsum := ncard_neighborSet_add_ncard_compl_neighborSet G y
  have hsum_r :
      ((G.neighborSet y).ncard : ℝ) + ((Gᶜ.neighborSet y).ncard : ℝ) = n - 1 := by
    have h1 : 1 ≤ Fintype.card V := by omega
    have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one]
    exact (Nat.cast_add _ _).symm.trans ((congrArg Nat.cast hsum).trans hcast)
  have hdH : ((Gᶜ.neighborSet y).ncard : ℝ) ≤ 8 * Real.sqrt n := mem_denseCoreVerts_iff.mp hy
  have hsqrt_lt : 8 * Real.sqrt n < n - 3 := by
    have hsq_n : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (by positivity)
    have hdiff : (n - 3) ^ 2 - (8 * Real.sqrt n) ^ 2 = n * (n - 70) + 9 := by
      nlinarith [hsq_n]
    have hlt_sq : (8 * Real.sqrt n) ^ 2 < (n - 3) ^ 2 := by nlinarith
    have hpos_rhs : 0 ≤ n - 3 := by linarith
    have hpos_lhs : 0 ≤ 8 * Real.sqrt n := by positivity
    nlinarith [sq_lt_sq.mp hlt_sq, abs_of_nonneg hpos_lhs, abs_of_nonneg hpos_rhs]
  have hgt_r : (2 : ℝ) < ((G.neighborSet y).ncard : ℝ) := by linarith
  exact_mod_cast hgt_r

/-- Claim 2: for `70 ≤ Fintype.card V` and any rainbow-`P₄` coloring `c` of `G`, two
distinct adjacent edges `s(x, y)` and `s(x, z)` (`y ≠ z`) in `denseCoreGraph G` cannot have the same
color under `denseCoreColoring G c`. -/
theorem denseCore_adjacent_edges_ne_color {V α : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 70 ≤ Fintype.card V) {c : G.EdgeLabeling α}
    (hc : G.IsRainbowCopyColoring (pathGraph 4) c)
    {x y z : denseCoreVerts G} (hxy : (denseCoreGraph G).Adj x y)
    (hxz : (denseCoreGraph G).Adj x z) (hyz : y ≠ z) :
    denseCoreColoring G c ⟨s(x, y), hxy⟩ ≠ denseCoreColoring G c ⟨s(x, z), hxz⟩ := by
  classical
  intro hcol
  have hdeg : 2 < (G.neighborSet y.1).ncard :=
    two_lt_ncard_neighborSet_of_mem_denseCoreVerts hn y.2
  have hpair_le : ({x.1, z.1} : Set V).ncard ≤ 2 :=
    (Set.ncard_insert_le x.1 {z.1}).trans (by simp)
  obtain ⟨w, hwN, hw_not⟩ :=
    Set.exists_mem_notMem_of_ncard_lt_ncard (hpair_le.trans_lt hdeg)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw_not
  have hwy : G.Adj w y.1 := ((G.mem_neighborSet y.1 w).mp hwN).symm
  have hyx_G : G.Adj y.1 x.1 := (denseCoreGraph_adj.mp hxy).symm
  have hxz_G : G.Adj x.1 z.1 := denseCoreGraph_adj.mp hxz
  have hw_ne_y : w ≠ y.1 := hwy.ne
  have hy_ne_x : y.1 ≠ x.1 := hyx_G.ne
  have hy_ne_z : y.1 ≠ z.1 := Subtype.coe_ne_coe.mpr hyz
  have hx_ne_z : x.1 ≠ z.1 := hxz_G.ne
  let f := mkPathFourCopy w y.1 x.1 z.1 hw_ne_y hw_not.1 hw_not.2 hy_ne_x hy_ne_z hx_ne_z
    hwy hyx_G hxz_G
  have he12 : f.mapEdgeSet ⟨s(1, 2), by decide⟩ = ⟨s(x.1, y.1), hyx_G.symm⟩ := by
    rw [mkPathFourCopy_edge12]
    exact Subtype.ext Sym2.eq_swap
  have he23 : f.mapEdgeSet ⟨s(2, 3), by decide⟩ = ⟨s(x.1, z.1), hxz_G⟩ :=
    mkPathFourCopy_edge23 _ _ _ _ _ _ _ _ _ _ _ _ _
  have hcol_G : c ⟨s(x.1, y.1), hyx_G.symm⟩ = c ⟨s(x.1, z.1), hxz_G⟩ := by
    simpa [denseCoreColoring_apply, Sym2.map_mk] using hcol
  have hfeq : c (f.mapEdgeSet ⟨s(1, 2), by decide⟩) = c (f.mapEdgeSet ⟨s(2, 3), by decide⟩) := by
    rw [he12, he23]
    exact hcol_G
  have hinj := hc f hfeq
  exact (by decide : (⟨s(1, 2), by decide⟩ : (pathGraph 4).edgeSet) ≠ ⟨s(2, 3), by decide⟩) hinj

/-- Matching consequence of Claim 2 (`\label{c1}`, line 302): for `70 ≤ Fintype.card V` and any
rainbow-`P₄` coloring `c` of `G`, every color class restricted to `denseCoreGraph G` is a matching
(`SimpleGraph.IsMatchingSet`). -/
theorem isMatchingSet_edgeSet_labelGraph_denseCoreColoring {V α : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 70 ≤ Fintype.card V) {c : G.EdgeLabeling α}
    (hc : G.IsRainbowCopyColoring (pathGraph 4) c) (k : α) :
    (denseCoreGraph G).IsMatchingSet (((denseCoreColoring G c).labelGraph k).edgeSet) := by
  rw [isMatchingSet_iff]
  refine ⟨?_, ?_⟩
  · intro e he
    rw [edgeSet_labelGraph_denseCoreColoring] at he
    exact he.1
  · intro e₁ he₁ e₂ he₂ hne
    rw [edgeSet_labelGraph_denseCoreColoring] at he₁ he₂
    obtain ⟨he₁F, hc₁⟩ := he₁
    obtain ⟨he₂F, hc₂⟩ := he₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx₁
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx₂
    have hyz : y ≠ z := fun h ↦ hne (h ▸ rfl)
    exact denseCore_adjacent_edges_ne_color hn hc he₁F he₂F hyz (hc₁.trans hc₂.symm)

/-- Claim 3: under any rainbow-`P₄` coloring `c` of `G`, if two vertex-disjoint edges
`e₁, e₂` of `denseCoreGraph G` receive the same color under `denseCoreColoring G c`, then no edge of
`G` connects an endpoint of `e₁` to an endpoint of `e₂`. -/
theorem denseCore_disjoint_same_color_not_adj {V α : Type*} [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling α} (hc : G.IsRainbowCopyColoring (pathGraph 4) c)
    {e₁ e₂ : (denseCoreGraph G).edgeSet}
    (hdisj : Disjoint (e₁.1 : Set (denseCoreVerts G)) (e₂.1 : Set (denseCoreVerts G)))
    (hcol : denseCoreColoring G c e₁ = denseCoreColoring G c e₂)
    {u v : denseCoreVerts G} (hu : u ∈ e₁.1) (hv : v ∈ e₂.1) :
    ¬ G.Adj u.1 v.1 := by
  intro huv_G
  obtain ⟨a, ha_eq⟩ := Sym2.mem_iff_exists.mp hu
  obtain ⟨d, hd_eq⟩ := Sym2.mem_iff_exists.mp hv
  have he₁_eq : e₁.1 = s(a, u) := ha_eq.trans Sym2.eq_swap
  have he₂_eq : e₂.1 = s(v, d) := hd_eq
  have hau : (denseCoreGraph G).Adj a u := by
    have h := e₁.2
    rwa [he₁_eq, mem_edgeSet] at h
  have hvd : (denseCoreGraph G).Adj v d := by
    have h := e₂.2
    rwa [he₂_eq, mem_edgeSet] at h
  have ha_mem : a ∈ e₁.1 := he₁_eq ▸ Sym2.mem_mk_left a u
  have hd_mem : d ∈ e₂.1 := he₂_eq ▸ Sym2.mem_mk_right v d
  have hau_G : G.Adj a.1 u.1 := denseCoreGraph_adj.mp hau
  have hvd_G : G.Adj v.1 d.1 := denseCoreGraph_adj.mp hvd
  have ha_ne_u : a.1 ≠ u.1 := hau_G.ne
  have ha_ne_v : a.1 ≠ v.1 :=
    Subtype.coe_ne_coe.mpr fun h ↦ Set.disjoint_left.mp hdisj ha_mem (h ▸ hv)
  have ha_ne_d : a.1 ≠ d.1 :=
    Subtype.coe_ne_coe.mpr fun h ↦ Set.disjoint_left.mp hdisj ha_mem (h ▸ hd_mem)
  have hu_ne_v : u.1 ≠ v.1 := huv_G.ne
  have hu_ne_d : u.1 ≠ d.1 :=
    Subtype.coe_ne_coe.mpr fun h ↦ Set.disjoint_left.mp hdisj hu (h ▸ hd_mem)
  have hv_ne_d : v.1 ≠ d.1 := hvd_G.ne
  let f := mkPathFourCopy a.1 u.1 v.1 d.1 ha_ne_u ha_ne_v ha_ne_d hu_ne_v hu_ne_d hv_ne_d
    hau_G huv_G hvd_G
  have he01 : f.mapEdgeSet ⟨s(0, 1), by decide⟩ = ⟨s(a.1, u.1), hau_G⟩ :=
    mkPathFourCopy_edge01 _ _ _ _ _ _ _ _ _ _ _ _ _
  have he23 : f.mapEdgeSet ⟨s(2, 3), by decide⟩ = ⟨s(v.1, d.1), hvd_G⟩ :=
    mkPathFourCopy_edge23 _ _ _ _ _ _ _ _ _ _ _ _ _
  have he₁_sub : e₁ = ⟨s(a, u), hau⟩ := Subtype.ext he₁_eq
  have he₂_sub : e₂ = ⟨s(v, d), hvd⟩ := Subtype.ext he₂_eq
  have hcol_G : c ⟨s(a.1, u.1), hau_G⟩ = c ⟨s(v.1, d.1), hvd_G⟩ := by
    rw [he₁_sub, he₂_sub] at hcol
    simpa [denseCoreColoring_apply, Sym2.map_mk] using hcol
  have hfeq : c (f.mapEdgeSet ⟨s(0, 1), by decide⟩) = c (f.mapEdgeSet ⟨s(2, 3), by decide⟩) := by
    rw [he01, he23]
    exact hcol_G
  have hinj := hc f hfeq
  exact (by decide : (⟨s(0, 1), by decide⟩ : (pathGraph 4).edgeSet) ≠ ⟨s(2, 3), by decide⟩) hinj

/-- Lemma 1(i): for `70 ≤ Fintype.card V` and any rainbow-`P₄` coloring
`c` of `G`, every color class restricted to `denseCoreGraph G` is an induced matching in
`denseCoreGraph G`. -/
theorem isInducedMatching_edgeSet_labelGraph_denseCoreColoring {V α : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 70 ≤ Fintype.card V) {c : G.EdgeLabeling α}
    (hc : G.IsRainbowCopyColoring (pathGraph 4) c) (k : α) :
    (denseCoreGraph G).IsInducedMatching (((denseCoreColoring G c).labelGraph k).edgeSet) := by
  have hmatch := isMatchingSet_edgeSet_labelGraph_denseCoreColoring hn hc k
  rw [isMatchingSet_iff] at hmatch
  rw [isInducedMatching_iff]
  refine ⟨fun e he ↦ hmatch.1 he, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
  have hdisj := hmatch.2 he₁ he₂ hne
  have huv_ne : u ≠ v := fun h ↦ Set.disjoint_left.mp hdisj hu (h ▸ hv)
  rw [edgeSet_labelGraph_denseCoreColoring] at he₁ he₂
  obtain ⟨he₁F, hc₁⟩ := he₁
  obtain ⟨he₂F, hc₂⟩ := he₂
  refine ⟨huv_ne, fun hadj ↦ ?_⟩
  exact denseCore_disjoint_same_color_not_adj hc hdisj (hc₁.trans hc₂.symm) hu hv
    (denseCoreGraph_adj.mp hadj)

/-- Combined Lemma 1: there exists `n₀ : ℕ` (concretely `n₀ = 1089`) such
that for every `n`-vertex graph `G` with `n ≥ n₀` and `|E(Gᶜ)| ≤ n ^ (3 / 2)`, both (i) every color
class of any rainbow-`P₄` edge coloring of `G` restricts to an induced matching in
`F = denseCoreGraph G`, and (ii) any partition of `E(F)` into `q` induced matchings satisfies
`n ^ 2 / 72 < q`. -/
theorem dense_core_lemma.{u, v} :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V], n₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V),
        (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) →
        (∀ {α : Type v} (c : G.EdgeLabeling α),
          G.IsRainbowCopyColoring (pathGraph 4) c →
          ∀ k : α,
            (denseCoreGraph G).IsInducedMatching
              (((denseCoreColoring G c).labelGraph k).edgeSet)) ∧
        (∀ {q : ℕ} (M : Fin q → Set (Sym2 (denseCoreVerts G))),
          (∀ i, (denseCoreGraph G).IsInducedMatching (M i)) →
          Pairwise (Function.onFun Disjoint M) →
          (⋃ i, M i) = (denseCoreGraph G).edgeSet →
          (Fintype.card V : ℝ) ^ 2 / 72 < (q : ℝ)) := by
  refine ⟨1089, fun {V} _ hn G hH ↦ ⟨?_, ?_⟩⟩
  · intro α c hc k
    exact isInducedMatching_edgeSet_labelGraph_denseCoreColoring (by omega) hc k
  · intro q M hM hdisj hcov
    exact sq_div_72_lt_of_isInducedMatching_partition hn hH hM hdisj hcov

end DenseCoreColorClasses

/-! ### 3. Proof of Theorem 1 and Problem 1 -/

section MainTheorem

/-- The finite set of colors from a finite palette `α` that appear on at least one edge of the
dense-core subgraph `denseCoreGraph G` under `c : G.EdgeLabeling α`. -/
noncomputable def activeDenseCoreColors {V α : Type*} [Fintype V] [Fintype α] (G : SimpleGraph V)
    (c : G.EdgeLabeling α) : Finset α :=
  (Set.toFinite {k : α | (((denseCoreColoring G c).labelGraph k).edgeSet).Nonempty}).toFinset

lemma activeDenseCoreColors_def {V α : Type*} [Fintype V] [Fintype α] (G : SimpleGraph V)
    (c : G.EdgeLabeling α) :
    activeDenseCoreColors G c =
      (Set.toFinite
        {k : α | (((denseCoreColoring G c).labelGraph k).edgeSet).Nonempty}).toFinset := by
  rfl

@[simp, grind =]
theorem mem_activeDenseCoreColors_iff {V α : Type*} [Fintype V] [Fintype α] {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {k : α} :
    k ∈ activeDenseCoreColors G c ↔
      (((denseCoreColoring G c).labelGraph k).edgeSet).Nonempty := by
  rw [activeDenseCoreColors_def, Set.Finite.mem_toFinset]
  rfl

/-- Under `1089 ≤ Fintype.card V` and `|E(Gᶜ)| ≤ n ^ (3 / 2)`, the nonempty color classes of any
rainbow-`P₄` coloring `c : G.EdgeLabeling α` on `E(F)` partition `E(F)` into induced matchings,
forcing `#(activeDenseCoreColors G c) > n ^ 2 / 72`. -/
theorem sq_div_72_lt_card_activeDenseCoreColors {V α : Type*} [Fintype V] [Fintype α]
    {G : SimpleGraph V} (hn : 1089 ≤ Fintype.card V)
    (hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2))
    {c : G.EdgeLabeling α} (hc : G.IsRainbowCopyColoring (pathGraph 4) c) :
    (Fintype.card V : ℝ) ^ 2 / 72 < (#(activeDenseCoreColors G c) : ℝ) := by
  let A : Finset α := activeDenseCoreColors G c
  let φ : Fin #A ≃ A := A.equivFin.symm
  let M : Fin #A → Set (Sym2 (denseCoreVerts G)) :=
    fun i ↦ ((denseCoreColoring G c).labelGraph (φ i).1).edgeSet
  have hM : ∀ i, (denseCoreGraph G).IsInducedMatching (M i) :=
    fun i ↦ isInducedMatching_edgeSet_labelGraph_denseCoreColoring (by omega) hc (φ i).1
  have hdisj : Pairwise (Function.onFun Disjoint M) := by
    intro i j hne
    have hne_col : (φ i).1 ≠ (φ j).1 := fun h ↦ hne (φ.injective (Subtype.ext h))
    exact EdgeLabeling.pairwise_disjoint_edgeSet_labelGraph (denseCoreColoring G c) hne_col
  have hcov : (⋃ i, M i) = (denseCoreGraph G).edgeSet := by
    ext e
    simp only [Set.mem_iUnion, M]
    constructor
    · rintro ⟨i, he⟩
      exact (edgeSet_labelGraph_denseCoreColoring c (φ i).1 ▸ he).1
    · intro he
      let k : α := denseCoreColoring G c ⟨e, he⟩
      have hek : e ∈ ((denseCoreColoring G c).labelGraph k).edgeSet := by
        rw [edgeSet_labelGraph_denseCoreColoring]
        exact ⟨he, rfl⟩
      have hkA : k ∈ A := mem_activeDenseCoreColors_iff.mpr ⟨e, hek⟩
      exact ⟨φ.symm ⟨k, hkA⟩, by simpa [k] using hek⟩
  exact sq_div_72_lt_of_isInducedMatching_partition hn hH hM hdisj hcov

/-- Since the full palette `α` contains at least `#(activeDenseCoreColors G c)` colors, any finite
rainbow-`P₄` edge coloring `c : G.EdgeLabeling α` on `G` with `1089 ≤ Fintype.card V` and
`|E(Gᶜ)| ≤ n ^ (3 / 2)` satisfies `n ^ 2 / 72 < Fintype.card α`. -/
theorem sq_div_72_lt_card_palette_of_isRainbowCopyColoring {V α : Type*} [Fintype V] [Fintype α]
    {G : SimpleGraph V} (hn : 1089 ≤ Fintype.card V)
    (hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2))
    {c : G.EdgeLabeling α} (hc : G.IsRainbowCopyColoring (pathGraph 4) c) :
    (Fintype.card V : ℝ) ^ 2 / 72 < (Fintype.card α : ℝ) := by
  have hact := sq_div_72_lt_card_activeDenseCoreColors hn hH hc
  have hle : #(activeDenseCoreColors G c) ≤ Fintype.card α := Finset.card_le_univ _
  exact hact.trans_le (Nat.cast_le.mpr hle)

/-- For `1089 ≤ Fintype.card V` and `|E(Gᶜ)| ≤ n ^ (3 / 2)`, the strong anti-Ramsey number
`G.strongAntiRamseyNumber (pathGraph 4)` strictly exceeds `n ^ 2 / 72`. -/
theorem sq_div_72_lt_strongAntiRamseyNumber_of_ncard_compl_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 1089 ≤ Fintype.card V)
    (hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) :
    (Fintype.card V : ℝ) ^ 2 / 72 < (G.strongAntiRamseyNumber (pathGraph 4) : ℝ) := by
  obtain ⟨c, hc⟩ := isKAntiRamseyColorable_strongAntiRamseyNumber G (pathGraph 4)
  simpa using sq_div_72_lt_card_palette_of_isRainbowCopyColoring hn hH hc

/-- Guard against `ℕ`-subtraction truncation: for `1 / 2 ≤ ε` and `6 ≤ n`, one has
`⌊(n : ℝ) ^ (2 - ε)⌋₊ ≤ n.choose 2`. -/
theorem floor_rpow_two_sub_le_choose_two {ε : ℝ} (hε : (1 : ℝ) / 2 ≤ ε) {n : ℕ} (hn : 6 ≤ n) :
    ⌊(n : ℝ) ^ (2 - ε)⌋₊ ≤ n.choose 2 := by
  have hn_r : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hrpow_le : (n : ℝ) ^ (2 - ε) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hfloor_le : (⌊(n : ℝ) ^ (2 - ε)⌋₊ : ℝ) ≤ (n : ℝ) ^ (2 - ε) :=
    Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have h32_le : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ ((n.choose 2 : ℕ) : ℝ) := by
    have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [(by norm_num : ((3 : ℝ) / 2) = 1 + 1 / 2), Real.rpow_add (by positivity), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rcases n with _ | k
      · omega
      · have h2 : 2 * (k + 1).choose 2 = (k + 1) * k := by
          rw [Nat.choose_two_right, Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
        have h2r : (2 : ℝ) * ((k + 1).choose 2 : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
          exact_mod_cast h2
        push_cast at h2r ⊢
        linarith
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      have hdiff : (((n : ℝ) - 1) / 2) ^ 2 - (n : ℝ) = ((n : ℝ) * ((n : ℝ) - 6) + 1) / 4 := by
        ring
      nlinarith
    rw [hpow, hchoose]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ (n : ℝ))
    linarith
  exact_mod_cast (hfloor_le.trans hrpow_le).trans h32_le

/-- Exact integer agreement (zero `ℕ`-truncation or `Nat.floor` clamping): for `1 / 2 ≤ ε` and
`6 ≤ n`, the natural threshold `n.choose 2 - ⌊(n : ℝ) ^ (2 - ε)⌋₊` casts to the exact integer
difference `(n.choose 2 : ℤ) - ⌊(n : ℝ) ^ (2 - ε)⌋`. -/
theorem cast_choose_two_sub_floor_eq_int_floor {ε : ℝ} (hε : (1 : ℝ) / 2 ≤ ε) {n : ℕ}
    (hn : 6 ≤ n) :
    ((n.choose 2 - ⌊(n : ℝ) ^ (2 - ε)⌋₊ : ℕ) : ℤ) =
      (n.choose 2 : ℤ) - ⌊(n : ℝ) ^ (2 - ε)⌋ := by
  have hle := floor_rpow_two_sub_le_choose_two hε hn
  have hnonneg : 0 ≤ (n : ℝ) ^ (2 - ε) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hfl : (⌊(n : ℝ) ^ (2 - ε)⌋₊ : ℤ) = ⌊(n : ℝ) ^ (2 - ε)⌋ := by
    symm
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Nat.floor_le hnonneg,
      by exact_mod_cast Nat.lt_floor_add_one ((n : ℝ) ^ (2 - ε))⟩
  rw [Int.natCast_sub hle, hfl]

private lemma ncard_edgeSet_add_ncard_edgeSet_compl {W : Type*} [Fintype W] (H : SimpleGraph W) :
    H.edgeSet.ncard + Hᶜ.edgeSet.ncard = (Fintype.card W).choose 2 := by
  classical
  have hunion : H.edgeFinset ∪ Hᶜ.edgeFinset = (⊤ : SimpleGraph W).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      exact ⟨fun h ↦ h.elim H.ne_of_adj And.left,
        fun hne ↦ if h : H.Adj u v then .inl h else .inr ⟨hne, h⟩⟩
  rw [← H.coe_edgeFinset, ← Hᶜ.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset,
    ← Finset.card_union_of_disjoint (disjoint_edgeFinset.mpr disjoint_compl_right),
    hunion, card_edgeFinset_top_eq_card_choose_two]

/-- Complement edge bound in the proof of Theorem 1 (lines 430–437): if `1 / 2 ≤ ε`,
`1 ≤ Fintype.card V`, and `G` has at least `n.choose 2 - ⌊n ^ (2 - ε)⌋₊` edges, then
`|E(Gᶜ)| ≤ n ^ (3 / 2)`. -/
theorem ncard_compl_edgeSet_le_rpow_three_div_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ε : ℝ} (hε : (1 : ℝ) / 2 ≤ ε) (hn : 1 ≤ Fintype.card V)
    (hG : (Fintype.card V).choose 2 - ⌊(Fintype.card V : ℝ) ^ (2 - ε)⌋₊ ≤ G.edgeSet.ncard) :
    (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) := by
  have hsum := ncard_edgeSet_add_ncard_edgeSet_compl G
  have hcompl_le_floor : Gᶜ.edgeSet.ncard ≤ ⌊(Fintype.card V : ℝ) ^ (2 - ε)⌋₊ := by omega
  have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hfloor_le : (⌊(Fintype.card V : ℝ) ^ (2 - ε)⌋₊ : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 - ε) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hrpow_le : (Fintype.card V : ℝ) ^ (2 - ε) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  exact ((Nat.cast_le.mpr hcompl_le_floor).trans hfloor_le).trans hrpow_le

/-- Quantitative form of Theorem 1: for every `ε ≥ 1 / 2` and every
`n ≥ 1089`, `n ^ 2 / 72 < χ_S(n, n.choose 2 - ⌊n ^ (2 - ε)⌋₊, P₄)`. -/
theorem sq_div_72_lt_maxAntiRamseyNumber_pathGraph_four_of_le {ε : ℝ} (hε : (1 : ℝ) / 2 ≤ ε)
    {n : ℕ} (hn : 1089 ≤ n) :
    (n : ℝ) ^ 2 / 72 <
      (maxAntiRamseyNumber n (n.choose 2 - ⌊(n : ℝ) ^ (2 - ε)⌋₊) (pathGraph 4) : ℝ) := by
  obtain ⟨G, hGe, hGs⟩ :=
    exists_eq_maxAntiRamseyNumber (Nat.sub_le (n.choose 2) ⌊(n : ℝ) ^ (2 - ε)⌋₊) (pathGraph 4)
  rw [← hGs]
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card (Fin n) : ℝ) ^ ((3 : ℝ) / 2) := by
    apply ncard_compl_edgeSet_le_rpow_three_div_two hε
    · rw [hcard]; omega
    · rwa [hcard]
  have hlt := sq_div_72_lt_strongAntiRamseyNumber_of_ncard_compl_le
    (by rw [hcard]; exact hn) hH
  rwa [hcard] at hlt

/-- Theorem 1: for every fixed `ε ≥ 1 / 2`, there exists `n₀ : ℕ` such that
for every `n ≥ n₀`, `χ_S(n, n.choose 2 - ⌊n ^ (2 - ε)⌋₊, P₄) > n ^ 2 / 72`. -/
theorem exists_sq_div_72_lt_maxAntiRamseyNumber_pathGraph_four {ε : ℝ} (hε : (1 : ℝ) / 2 ≤ ε) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      (n : ℝ) ^ 2 / 72 <
        (maxAntiRamseyNumber n (n.choose 2 - ⌊(n : ℝ) ^ (2 - ε)⌋₊) (pathGraph 4) : ℝ) :=
  ⟨1089, fun _ hn ↦ sq_div_72_lt_maxAntiRamseyNumber_pathGraph_four_of_le hε hn⟩

/-- Positive resolution of Problem 1 of Burr, Erdős, Graham, and Sós in the
complementary regime `ε ≥ 1 / 2`: `HasQuadraticP4AntiRamseyBound ε` holds with explicit constant
`c = 1 / 72`. -/
theorem hasQuadraticP4AntiRamseyBound_of_one_half_le {ε : ℝ} (hε : (1 : ℝ) / 2 ≤ ε) :
    HasQuadraticP4AntiRamseyBound ε := by
  rw [hasQuadraticP4AntiRamseyBound_iff]
  refine ⟨1 / 72, by norm_num, 1089, fun n hn ↦ ?_⟩
  have h := sq_div_72_lt_maxAntiRamseyNumber_pathGraph_four_of_le hε hn
  linarith

end MainTheorem

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuity

/-- Intended-domain joint non-vacuity witness at the critical exponent `ε = 1 / 2` and threshold
`n = 1089`: `K₁₀₈₉` minus a single edge `G₀ = (fromEdgeSet {s(0, 1)})ᶜ` is a concrete non-complete,
non-empty simple graph on `Fin 1089` satisfying `G₀ ≠ ⊤`, `G₀ ≠ ⊥`, `G₀ᶜ.edgeSet.ncard = 1`,
`Nat.choose 1089 2 - ⌊1089 ^ (2 - 1 / 2)⌋₊ ≤ G₀.edgeSet.ncard`,
`1089 ^ 2 / 4 < (denseCoreGraph G₀).edgeSet.ncard`, and
`1089 ^ 2 / 72 < G₀.strongAntiRamseyNumber (pathGraph 4)`. -/
theorem exists_noncomplete_graph_denseCore_witness :
    ∃ G₀ : SimpleGraph (Fin 1089),
      G₀ ≠ ⊤ ∧ G₀ ≠ ⊥ ∧
      G₀ᶜ.edgeSet.ncard = 1 ∧
      Nat.choose 1089 2 - ⌊(1089 : ℝ) ^ (2 - (1 / 2 : ℝ))⌋₊ ≤ G₀.edgeSet.ncard ∧
      (1089 : ℝ) ^ 2 / 4 < ((denseCoreGraph G₀).edgeSet.ncard : ℝ) ∧
      (1089 : ℝ) ^ 2 / 72 < (G₀.strongAntiRamseyNumber (pathGraph 4) : ℝ) := by
  let e₀ : Sym2 (Fin 1089) := s((0 : Fin 1089), (1 : Fin 1089))
  let H₀ : SimpleGraph (Fin 1089) := SimpleGraph.fromEdgeSet {e₀}
  let G₀ : SimpleGraph (Fin 1089) := H₀ᶜ
  have h01_ne : (0 : Fin 1089) ≠ (1 : Fin 1089) := by
    intro h
    exact absurd (congrArg Fin.val h) (by omega)
  have h02_ne : (0 : Fin 1089) ≠ (2 : Fin 1089) := by
    intro h
    exact absurd (congrArg Fin.val h) (by omega)
  have h12_ne : (1 : Fin 1089) ≠ (2 : Fin 1089) := by
    intro h
    exact absurd (congrArg Fin.val h) (by omega)
  have he₀_not_diag : ¬ e₀.IsDiag := Sym2.mk_isDiag_iff.not.mpr h01_ne
  have hH₀_edges : H₀.edgeSet = {e₀} := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨And.left, fun hx ↦ ⟨hx, hx ▸ he₀_not_diag⟩⟩
  have hG₀c : G₀ᶜ = H₀ := compl_compl H₀
  have hncard_compl : G₀ᶜ.edgeSet.ncard = 1 := by
    rw [hG₀c, hH₀_edges, Set.ncard_singleton]
  have hne_top : G₀ ≠ ⊤ := by
    intro htop
    have hadj : G₀.Adj 0 1 := by
      rw [htop, top_adj]
      exact h01_ne
    rw [compl_adj] at hadj
    have hmem : e₀ ∈ H₀.edgeSet := by
      rw [hH₀_edges]
      exact Set.mem_singleton e₀
    exact hadj.2 hmem
  have hne_bot : G₀ ≠ ⊥ := by
    intro hbot
    have hadj02 : G₀.Adj 0 2 := by
      rw [compl_adj]
      refine ⟨h02_ne, fun h02H ↦ ?_⟩
      have hmem : s((0 : Fin 1089), (2 : Fin 1089)) ∈ H₀.edgeSet := h02H
      rw [hH₀_edges, Set.mem_singleton_iff] at hmem
      have h2mem : (2 : Fin 1089) ∈ e₀ := hmem ▸ Sym2.mem_mk_right 0 2
      rcases Sym2.mem_iff.mp h2mem with h20 | h21
      · exact h02_ne h20.symm
      · exact h12_ne h21.symm
    rw [hbot] at hadj02
    exact hadj02
  have hfloor_ge_one : 1 ≤ ⌊(1089 : ℝ) ^ (2 - (1 / 2 : ℝ))⌋₊ := by
    rw [Nat.one_le_floor_iff]
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1089)
      (by norm_num : (0 : ℝ) ≤ 2 - 1 / 2)
    simpa using hle
  have hsum := ncard_edgeSet_add_ncard_edgeSet_compl G₀
  rw [Fintype.card_fin, hncard_compl] at hsum
  have hedge_ge : Nat.choose 1089 2 - ⌊(1089 : ℝ) ^ (2 - (1 / 2 : ℝ))⌋₊ ≤ G₀.edgeSet.ncard := by
    omega
  have hH_le : (G₀ᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card (Fin 1089) : ℝ) ^ ((3 : ℝ) / 2) :=
    ncard_compl_edgeSet_le_rpow_three_div_two (by norm_num : (1 : ℝ) / 2 ≤ 1 / 2)
      (by rw [Fintype.card_fin]; omega) (by simpa [Fintype.card_fin] using hedge_ge)
  have hcore_gt := sq_div_four_lt_ncard_edgeSet_denseCoreGraph
    (by rw [Fintype.card_fin]) hH_le
  have hchi_gt := sq_div_72_lt_strongAntiRamseyNumber_of_ncard_compl_le
    (by rw [Fintype.card_fin]) hH_le
  rw [Fintype.card_fin] at hcore_gt hchi_gt
  exact ⟨G₀, hne_top, hne_bot, hncard_compl, hedge_ge, hcore_gt, hchi_gt⟩

end NonVacuity

end Papers.arxiv_2607_05896
