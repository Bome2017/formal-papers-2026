module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Xu, Mingdong Yang, "An Optimal
   Algorithm for Cardinality-Constrained Diameter Partitioning", arXiv:2605.03431,
   https://arxiv.org/abs/2605.03431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03431.Defs
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Section 1: Reduction to Bottleneck Tree 2-Coloring

Formalizes Section 1 (`sec:reduction`) of `arXiv:2605.03431` (*An Optimal Algorithm for
Cardinality-Constrained Diameter Partitioning* by Chao Xu and Mingdong Yang), together with
its dual for 2-MDCC (Section 3, `sec:euclidean`).

## Main results

* `IsMaxSpanningTree.le_of_mem_path_edges`: MST bottleneck property — every edge on the unique
  `u`–`v` path in a maximum spanning tree `T` has weight at least `w(uv)`.
* `partDiam_eq_max_diam_chi_treeMonoMax`: Equation (1) (`eq:decomp`) — for every 2-coloring `φ`,
  `diam(φ) = max { diam(χ), M(φ) }`.
* `admitsProperTwoColoring_complete_threshold_iff`: Lemma 1.1 (`lem:identity`) — `G_{>λ}` admits
  a proper 2-coloring of cardinality `c` iff `diam(χ) ≤ λ` and `T_{>λ}` admits a proper
  2-coloring of cardinality `c`.
* `optDiam_eq_max_diam_chi_optTreeBottleneck`: optimum diameter equals
  `max { diam(χ), M*(c) }`.
* `optTreeBottleneck_eq_bot_iff`, `exists_treeEdge_eq_optTreeBottleneck`: characterization of
  `M*(c)` as `-∞` when `T` admits a proper 2-coloring of cardinality `c`, and otherwise as the
  minimum tree-edge weight `λ` for which `T_{>λ}` admits one.
* `partDisp_eq_min_disp_chi_treeMonoMin`, `optDisp_eq_min_disp_chi_optTreeMaxMin`: exact dual
  reduction for 2-MDCC using a minimum spanning tree `T`.
-/

public section

namespace Papers.arxiv_2605_03431

section BottleneckAndParity

variable {V : Type*}

/-- **MST bottleneck property** (for maximum spanning trees): if `T` is a maximum spanning tree of
`(G, w)` on a finite vertex set, `G.Adj u v`, and `p` is a path from `u` to `v` in `T`, then
every edge `e` on `p` satisfies `w(uv) ≤ w(e)`. -/
theorem IsMaxSpanningTree.le_of_mem_path_edges [Finite V] {G T : SimpleGraph V}
    {w : Sym2 V → ℝ} (hT : IsMaxSpanningTree G w T) {u v : V} (hadj : G.Adj u v)
    {p : T.Walk u v} (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) :
    w s(u, v) ≤ w e := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_cases hmem : s(u, v) ∈ T.edgeSet
  · have hadjT : T.Adj u v := T.mem_edgeSet.mp hmem
    have hq : (SimpleGraph.Walk.cons hadjT .nil).IsPath := SimpleGraph.Walk.IsPath.cons
      SimpleGraph.Walk.IsPath.nil (by simp [hadjT.ne])
    have hpq : p = SimpleGraph.Walk.cons hadjT .nil :=
      (hT.1.2.existsUnique_path u v).unique hp hq
    rw [hpq] at he
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he
    rw [he]
  · let Tdel : SimpleGraph V := T.deleteEdges {e}
    let S : Finset V := Finset.univ.filter fun z => Tdel.Reachable u z
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩
    have hvS : v ∉ S := by
      intro hv
      obtain ⟨q⟩ := (Finset.mem_filter.mp hv).2
      let hqT : T.Walk u v := q.mapLe (SimpleGraph.deleteEdges_le _)
      have he_not_qT : e ∉ hqT.edges := by
        intro hmem_e
        have he_q : e ∈ q.edges := by
          simpa [hqT] using hmem_e
        have hsub : ∀ {a b : V} (r : Tdel.Walk a b), e ∉ r.edges := by
          intro a b r
          induction r with
          | nil => simp
          | @cons x y z hxy _ ih =>
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
            refine ⟨?_, ih⟩
            have hnot : s(x, y) ∉ ({e} : Set (Sym2 V)) := (SimpleGraph.deleteEdges_adj.mp hxy).2
            exact fun heq => hnot (heq ▸ Set.mem_singleton e)
        exact hsub q he_q
      have hpath_eq : (hqT.toPath : T.Walk u v) = p :=
        (hT.1.2.existsUnique_path u v).unique hqT.toPath.2 hp
      have he_in_toPath : e ∈ (hqT.toPath : T.Walk u v).edges := by
        rw [hpath_eq]
        exact he
      exact he_not_qT (SimpleGraph.Walk.edges_toPath_subset_edges hqT he_in_toPath)
    obtain ⟨e', hout', _, hST', hsum⟩ := hT.1.swap_edge huS hvS hadj hmem w
    have he'_eq : e' = e := by
      obtain ⟨he'T, x, hxS, y, hyS, rfl⟩ := hout'
      by_contra hne
      have hxyT : T.Adj x y := T.mem_edgeSet.mp he'T
      have hxyDel : Tdel.Adj x y :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hxyT, fun hmem_s => hne (Set.mem_singleton_iff.mp hmem_s)⟩
      have hrx : Tdel.Reachable u x := (Finset.mem_filter.mp hxS).2
      have hry : Tdel.Reachable u y := hrx.trans hxyDel.reachable
      exact hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry⟩)
    have hle_sum := hT.2 _ hST'
    rw [he'_eq] at hsum hle_sum
    linarith

/-- Dual MST bottleneck property (for minimum spanning trees): every edge on the unique `u`–`v`
path in a minimum spanning tree `T` has weight at most `w(uv)`. -/
theorem isMST_le_of_mem_path_edges [Finite V] {G T : SimpleGraph V} {w : Sym2 V → ℝ}
    (hT : G.IsMST w T) {u v : V} (hadj : G.Adj u v)
    {p : T.Walk u v} (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) :
    w e ≤ w s(u, v) := by
  have hmax : IsMaxSpanningTree G (fun e => -w e) T := by
    rw [isMaxSpanningTree_iff_isMST_neg]
    simpa using hT
  have h := hmax.le_of_mem_path_edges hadj hp he
  linarith

/-- Parity dichotomy along any walk in a properly 2-colored graph: if `χ` is a proper 2-coloring
of `T` and `(χ u = χ v)` differs from `(φ u = φ v)` along a walk `p : T.Walk u v`, then `p`
contains a `φ`-monochromatic edge of `T`. -/
theorem exists_mono_edge_of_walk {T : SimpleGraph V} {χ φ : V → Bool}
    (hχ : IsProperTwoColoring T χ) {u v : V} (p : T.Walk u v)
    (hpar : (χ u = χ v) ≠ (φ u = φ v)) :
    ∃ x y : V, T.Adj x y ∧ s(x, y) ∈ p.edges ∧ φ x = φ y := by
  induction p with
  | nil =>
    exact False.elim (hpar (propext ⟨fun _ => rfl, fun _ => rfl⟩))
  | @cons a b c hab p' ih =>
    by_cases hφab : φ a = φ b
    · exact ⟨a, b, hab, List.mem_cons_self, hφab⟩
    · have hχab : χ a ≠ χ b := hχ hab
      have hpar' : (χ b = χ c) ≠ (φ b = φ c) := by
        intro heq
        apply hpar
        cases h1 : χ a <;> cases h2 : χ b <;> cases h3 : χ c <;>
          cases h4 : φ a <;> cases h5 : φ b <;> cases h6 : φ c <;> simp_all
      obtain ⟨x, y, hxy, hmem, hφxy⟩ := ih hpar'
      exact ⟨x, y, hxy, List.mem_cons_of_mem _ hmem, hφxy⟩

end BottleneckAndParity

section MainReduction

variable {V : Type*}

/-- **Equation (1)** (`eq:decomp`, `arXiv:2605.03431` Section 1): for a maximum spanning tree `T`
of the complete weighted graph `(V, w)`, a proper 2-coloring `χ` of `T`, and any 2-coloring `φ`,
`diam(φ) = max { diam(χ), M(φ) }`. -/
theorem partDiam_eq_max_diam_chi_treeMonoMax [Fintype V] {w : Sym2 V → ℝ}
    {T : SimpleGraph V} (hT : IsMaxSpanningTree (⊤ : SimpleGraph V) w T)
    {χ : V → Bool} (hχ : IsProperTwoColoring T χ) (φ : V → Bool) :
    partDiam w φ = partDiam w χ ⊔ treeMonoMax T w φ := by
  apply le_antisymm
  · -- Upper bound: `diam(φ) ≤ max { diam(χ), M(φ) }`
    rw [partDiam_le_iff]
    intro u v huv hφuv
    by_cases hχuv : χ u = χ v
    · exact (le_partDiam huv hχuv).trans le_sup_left
    · obtain ⟨p, hp⟩ := hT.1.2.connected.exists_isPath u v
      have hpar : (χ u = χ v) ≠ (φ u = φ v) := by
        intro h
        exact hχuv (h.mpr hφuv)
      obtain ⟨x, y, hxy, hmem, hφxy⟩ := exists_mono_edge_of_walk hχ p hpar
      have hbot : w s(u, v) ≤ w s(x, y) := hT.le_of_mem_path_edges huv hp hmem
      exact (WithBot.coe_le_coe.mpr hbot).trans ((le_treeMonoMax hxy hφxy).trans le_sup_right)
  · -- Lower bound: `max { diam(χ), M(φ) } ≤ diam(φ)`
    refine sup_le ?_ ?_
    · rw [partDiam_le_iff]
      intro u v huv hχuv
      by_cases hφuv : φ u = φ v
      · exact le_partDiam huv hφuv
      · obtain ⟨p, hp⟩ := hT.1.2.connected.exists_isPath u v
        have hpar : (χ u = χ v) ≠ (φ u = φ v) := by
          intro h
          exact hφuv (h.mp hχuv)
        obtain ⟨x, y, hxy, hmem, hφxy⟩ := exists_mono_edge_of_walk hχ p hpar
        have hbot : w s(u, v) ≤ w s(x, y) := hT.le_of_mem_path_edges huv hp hmem
        exact (WithBot.coe_le_coe.mpr hbot).trans (le_partDiam hxy.ne hφxy)
    · rw [treeMonoMax_le_iff]
      intro u v hadj hφuv
      exact le_partDiam hadj.ne hφuv

/-- **Lemma 1.1** (`lem:identity`, `arXiv:2605.03431` Section 1): `G_{>λ}` admits a proper
2-coloring of cardinality `c` iff `diam(χ) ≤ λ` and `T_{>λ}` admits a proper 2-coloring of
cardinality `c`. -/
theorem admitsProperTwoColoring_complete_threshold_iff [Fintype V] {w : Sym2 V → ℝ}
    {T : SimpleGraph V} (hT : IsMaxSpanningTree (⊤ : SimpleGraph V) w T)
    {χ : V → Bool} (hχ : IsProperTwoColoring T χ) (lam : ℝ) (c : ℕ) :
    AdmitsProperTwoColoring (thresholdGraph (⊤ : SimpleGraph V) w lam) c ↔
      partDiam w χ ≤ (lam : WithBot ℝ) ∧
        AdmitsProperTwoColoring (thresholdGraph T w lam) c := by
  constructor
  · rintro ⟨φ, hφ, hc⟩
    have hdiam : partDiam w φ ≤ (lam : WithBot ℝ) :=
      (isProperTwoColoring_complete_thresholdGraph_iff w lam φ).mp hφ
    rw [partDiam_eq_max_diam_chi_treeMonoMax hT hχ φ, sup_le_iff] at hdiam
    exact ⟨hdiam.1, φ, (isProperTwoColoring_thresholdGraph_iff T w lam φ).mpr hdiam.2, hc⟩
  · rintro ⟨hχle, φ, hφ, hc⟩
    have hMle : treeMonoMax T w φ ≤ (lam : WithBot ℝ) :=
      (isProperTwoColoring_thresholdGraph_iff T w lam φ).mp hφ
    have hdiam : partDiam w φ ≤ (lam : WithBot ℝ) := by
      rw [partDiam_eq_max_diam_chi_treeMonoMax hT hχ φ]
      exact sup_le hχle hMle
    exact ⟨φ, (isProperTwoColoring_complete_thresholdGraph_iff w lam φ).mpr hdiam, hc⟩

/-- **Optimal diameter decomposition** (`arXiv:2605.03431`, Section 1): for every cardinality `c`,
the optimum diameter equals `max { diam(χ), M*(c) }`. -/
theorem optDiam_eq_max_diam_chi_optTreeBottleneck [Fintype V] {w : Sym2 V → ℝ}
    {T : SimpleGraph V} (hT : IsMaxSpanningTree (⊤ : SimpleGraph V) w T)
    {χ : V → Bool} (hχ : IsProperTwoColoring T χ) (c : ℕ) :
    optDiam w c = (partDiam w χ : WithTop (WithBot ℝ)) ⊔ optTreeBottleneck T w c := by
  apply le_antisymm
  · by_cases hc : c ≤ Fintype.card V
    · obtain ⟨φ, hφ, heq⟩ := exists_eq_optTreeBottleneck T w hc
      calc optDiam w c
          ≤ (partDiam w φ : WithTop (WithBot ℝ)) := optDiam_le_of_hasZeroCard hφ
        _ = (partDiam w χ : WithTop (WithBot ℝ)) ⊔ (treeMonoMax T w φ : WithTop (WithBot ℝ)) := by
            rw [partDiam_eq_max_diam_chi_treeMonoMax hT hχ φ]
            rfl
        _ = (partDiam w χ : WithTop (WithBot ℝ)) ⊔ optTreeBottleneck T w c := by rw [heq]
    · have htop : optTreeBottleneck T w c = ⊤ := by
        rw [← top_le_iff, le_optTreeBottleneck_iff]
        intro φ hφ
        exact False.elim (hc hφ.le_card)
      rw [htop, sup_top_eq]
      exact le_top
  · rw [le_optDiam_iff]
    intro φ hφ
    rw [partDiam_eq_max_diam_chi_treeMonoMax hT hχ φ]
    change (partDiam w χ : WithTop (WithBot ℝ)) ⊔ optTreeBottleneck T w c ≤
      (partDiam w χ : WithTop (WithBot ℝ)) ⊔ (treeMonoMax T w φ : WithTop (WithBot ℝ))
    exact sup_le_sup_left (optTreeBottleneck_le_of_hasZeroCard hφ) _

/-- `M*(c) = -∞` iff `T` itself admits a proper 2-coloring of cardinality `c`. -/
theorem optTreeBottleneck_eq_bot_iff [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ} {c : ℕ} :
    optTreeBottleneck T w c = ((⊥ : WithBot ℝ) : WithTop (WithBot ℝ)) ↔
      AdmitsProperTwoColoring T c := by
  constructor
  · intro h
    have hc : c ≤ Fintype.card V := by
      by_contra hgt
      have htop : optTreeBottleneck T w c = ⊤ := by
        rw [← top_le_iff, le_optTreeBottleneck_iff]
        intro φ hφ
        exact False.elim (hgt hφ.le_card)
      rw [htop] at h
      exact WithTop.top_ne_coe h
    obtain ⟨φ, hφ, heq⟩ := exists_eq_optTreeBottleneck T w hc
    rw [h] at heq
    have hbot : treeMonoMax T w φ = ⊥ := WithTop.coe_inj.mp heq
    exact ⟨φ, treeMonoMax_eq_bot_iff.mp hbot, hφ.toHasCard⟩
  · rintro ⟨φ, hφ, hc⟩
    apply le_antisymm
    · have hbot : treeMonoMax T w φ = ⊥ := treeMonoMax_eq_bot_iff.mpr hφ
      simpa [hbot] using optTreeBottleneck_le_of_hasCard (T := T) (w := w) hc
    · rw [le_optTreeBottleneck_iff]
      intro ψ _
      exact WithTop.coe_le_coe.mpr bot_le

/-- On a connected tree `T` with proper 2-coloring `χ`, `T` admits a proper 2-coloring of
cardinality `c` iff `χ` itself has cardinality `c` (i.e. `|χ⁻¹(0)| = c` or `|χ⁻¹(1)| = c`). -/
theorem admitsProperTwoColoring_tree_iff_hasCard [Fintype V] {T : SimpleGraph V}
    (hconn : T.Connected) {χ : V → Bool} (hχ : IsProperTwoColoring T χ) (c : ℕ) :
    AdmitsProperTwoColoring T c ↔ HasCard χ c := by
  constructor
  · rintro ⟨φ, hφ, hc⟩
    rcases eq_or_eq_flipColor_of_connected hconn hχ hφ with rfl | rfl
    · exact hc
    · exact (hasCard_flipColor_iff χ c).mp hc
  · intro hc
    exact ⟨χ, hχ, hc⟩

/-- When `c ≤ |V|` and `T` does not itself admit a proper 2-coloring of cardinality `c`, `M*(c)`
equals a tree-edge weight `λ = w(e)` that is the smallest threshold for which `T_{>λ}` admits a
proper 2-coloring of cardinality `c`. -/
theorem exists_treeEdge_eq_optTreeBottleneck [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}
    {c : ℕ} (hc : c ≤ Fintype.card V) (hnot : ¬ AdmitsProperTwoColoring T c) :
    ∃ u v : V, T.Adj u v ∧
      optTreeBottleneck T w c = ((w s(u, v) : WithBot ℝ) : WithTop (WithBot ℝ)) ∧
      AdmitsProperTwoColoring (thresholdGraph T w (w s(u, v))) c ∧
      ∀ lam : ℝ, AdmitsProperTwoColoring (thresholdGraph T w lam) c → w s(u, v) ≤ lam := by
  obtain ⟨φ, hφ, heq⟩ := exists_eq_optTreeBottleneck T w hc
  have hne : treeMonoMax T w φ ≠ ⊥ := by
    intro hbot
    exact hnot ⟨φ, treeMonoMax_eq_bot_iff.mp hbot, hφ.toHasCard⟩
  obtain ⟨u, v, hadj, _, hw⟩ := exists_eq_treeMonoMax hne
  have hopt : optTreeBottleneck T w c = ((w s(u, v) : WithBot ℝ) : WithTop (WithBot ℝ)) := by
    rw [← heq, ← hw]
  refine ⟨u, v, hadj, hopt, ?_, ?_⟩
  · rw [admitsProperTwoColoring_thresholdGraph_iff_optTreeBottleneck_le, hopt]
  · intro lam hlam
    rw [admitsProperTwoColoring_thresholdGraph_iff_optTreeBottleneck_le, hopt] at hlam
    exact WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hlam)

/-! ### Dual reduction for 2-MDCC (Section 3) -/

/-- **Dual Equation (1) for 2-MDCC**: for a minimum spanning tree `T` of `(⊤, w)` and proper
2-coloring `χ` of `T`, `disp(φ) = min { disp(χ), M_min(φ) }` for every 2-coloring `φ`. -/
theorem partDisp_eq_min_disp_chi_treeMonoMin [Fintype V] {w : Sym2 V → ℝ}
    {T : SimpleGraph V} (hT : (⊤ : SimpleGraph V).IsMST w T)
    {χ : V → Bool} (hχ : IsProperTwoColoring T χ) (φ : V → Bool) :
    partDisp w φ = partDisp w χ ⊓ treeMonoMin T w φ := by
  have hmax : IsMaxSpanningTree (⊤ : SimpleGraph V) (fun e => -w e) T := by
    rw [isMaxSpanningTree_iff_isMST_neg]
    simpa using hT
  have h := partDiam_eq_max_diam_chi_treeMonoMax hmax hχ φ
  rw [partDisp_eq_negWithBot_partDiam_neg, partDisp_eq_negWithBot_partDiam_neg,
    treeMonoMin_eq_negWithBot_treeMonoMax_neg, ← negWithBot_sup, h]

/-- **Dual optimal dispersion decomposition for 2-MDCC**: for a minimum spanning tree `T` of
`(⊤, w)` and proper 2-coloring `χ` of `T`, the optimal 2-MDCC value equals
`min { disp(χ), M_min*(c) }`. -/
theorem optDisp_eq_min_disp_chi_optTreeMaxMin [Fintype V] {w : Sym2 V → ℝ}
    {T : SimpleGraph V} (hT : (⊤ : SimpleGraph V).IsMST w T)
    {χ : V → Bool} (hχ : IsProperTwoColoring T χ) (c : ℕ) :
    optDisp w c = (partDisp w χ : WithBot (WithTop ℝ)) ⊓ optTreeMaxMin T w c := by
  have hmax : IsMaxSpanningTree (⊤ : SimpleGraph V) (fun e => -w e) T := by
    rw [isMaxSpanningTree_iff_isMST_neg]
    simpa using hT
  have h := optDiam_eq_max_diam_chi_optTreeBottleneck hmax hχ c
  rw [optDisp_eq_negWithTopWithBot_optDiam_neg,
    optTreeMaxMin_eq_negWithTopWithBot_optTreeBottleneck_neg,
    partDisp_eq_negWithBot_partDiam_neg]
  have hneg : negWithTopWithBot ((partDiam (fun e => -w e) χ : WithBot ℝ) : WithTop (WithBot ℝ)) =
      ((negWithBot (partDiam (fun e => -w e) χ) : WithTop ℝ) : WithBot (WithTop ℝ)) := rfl
  rw [← hneg, h]
  rcases le_total ((partDiam (fun e => -w e) χ : WithBot ℝ) : WithTop (WithBot ℝ))
      (optTreeBottleneck T (fun e => -w e) c) with hle | hle
  · rw [sup_eq_right.mpr hle, inf_eq_right.mpr (negWithTopWithBot_le_iff.mpr hle)]
  · rw [sup_eq_left.mpr hle, inf_eq_left.mpr (negWithTopWithBot_le_iff.mpr hle)]

end MainReduction

end Papers.arxiv_2605_03431
