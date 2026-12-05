module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Michel Habib, Fabien de
   Montgolfier, Renaud Torfs, "On the power of standard DFS and BFS", arXiv:2605.02387v1,
   https://arxiv.org/abs/2605.02387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.StructuralDecomposition.ModularDecomposition
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Papers.arxiv_2605_02387.UnitIntervalAlgo

import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Section 4.3 (Part 1): Modular Structure of Unit Interval Graphs

This module formalizes the modular-decomposition portion of Section 4.3 (`main.tex:943-1050`) of
Bui-Xuan–Habib–de Montgolfier–Torfs:

- **Theorem `\ref{Hsu}`** (`main.tex:950-952`, Hsu 1992):
  `isClique_or_isClique_neighborhood_of_isModule_c4_free`.
- **Claim (`main.tex:1029-1037`)**:
  `module_with_nonEdge_neighborhood_eq_compl_of_connected_c4_claw_free`.
- **Balanced complement of a bipartite chain graph** (`main.tex:958-961`,
  `IsBalancedComplBipartiteChain`) and **Lemma `\ref{chain-graph}`** (`main.tex:966-994`,
  `prime_module_of_twinFree_uig`).
- **Lemma `\ref{K1,3}`** (`main.tex:998-1017`): `exists_claw_of_subst_prime` and
  `no_consecutive_prime_nodes`.
- **Theorem `\ref{structural}`** (`main.tex:1022-1048`): canonical `ModularDecompTree` depth `≤ 4`
  for every finite UIG (`exists_modularDecompTree_depth_le_four`) plus a depth-4 tightness witness
  (`witness_uig_mdt_depth_four`).
-/

public section

namespace Papers.arxiv_2605_02387

open SimpleGraph

section ModularStructureOfUIG

variable {V : Type*}

/-- External neighborhood `N(M)` of a vertex subset `M` in `G`. -/
@[expose] def moduleNeighborhood (G : SimpleGraph V) (M : Set V) : Set V :=
  {x : V | x ∉ M ∧ ∃ m ∈ M, G.Adj x m}

/-- **Theorem `\ref{Hsu}`** (`main.tex:950-952`, Hsu 1992): if `M` is a module of a `C₄`-free
graph `G`, then either `M` is a clique or its external neighborhood `N(M)` is a clique. -/
theorem isClique_or_isClique_neighborhood_of_isModule_c4_free {G : SimpleGraph V}
    (hC4 : IsEmpty (cycleGraph 4 ↪g G)) {M : Set V} (hM : G.IsModule M) :
    G.IsClique M ∨ G.IsClique (moduleNeighborhood G M) := by
  by_contra h
  rw [not_or] at h
  have hM_nc : ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra hall; push Not at hall
    exact h.1 fun a ha b hb hab ↦ hall a ha b hb hab
  have hN_nc : ∃ x ∈ moduleNeighborhood G M, ∃ y ∈ moduleNeighborhood G M,
      x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hall; push Not at hall
    exact h.2 fun x hx y hy hxy ↦ hall x hx y hy hxy
  obtain ⟨a, ha, b, hb, hab, hnab⟩ := hM_nc
  obtain ⟨x, ⟨hxM, mx, hmx, hxmx⟩, y, ⟨hyM, my, hmy, hymy⟩, hxy, hnxy⟩ := hN_nc
  have hxa : G.Adj x a := (hM.adj_iff hxM hmx ha).mp hxmx
  have hxb : G.Adj x b := (hM.adj_iff hxM hmx hb).mp hxmx
  have hya : G.Adj y a := (hM.adj_iff hyM hmy ha).mp hymy
  have hyb : G.Adj y b := (hM.adj_iff hyM hmy hb).mp hymy
  have hnba : ¬ G.Adj b a := fun e ↦ hnab e.symm
  have hnyx : ¬ G.Adj y x := fun e ↦ hnxy e.symm
  exact hC4.false
    { toFun := fun | 0 => a | 1 => x | 2 => b | 3 => y
      inj' := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only at hij
        all_goals first | rfl | exact (hxa.ne hij.symm).elim | exact (hxa.ne hij).elim |
          exact (hab hij).elim | exact (hab hij.symm).elim | exact (hya.ne hij.symm).elim |
          exact (hya.ne hij).elim | exact (hxb.ne hij).elim | exact (hxb.ne hij.symm).elim |
          exact (hxy hij).elim | exact (hxy hij.symm).elim | exact (hyb.ne hij.symm).elim |
          exact (hyb.ne hij).elim
      map_rel_iff' := by
        intro i j
        fin_cases i <;> fin_cases j
        all_goals first
          | exact iff_of_false (G.loopless.irrefl _) (by decide)
          | exact iff_of_true hxa.symm (by decide) | exact iff_of_true hxa (by decide)
          | exact iff_of_true hxb (by decide) | exact iff_of_true hxb.symm (by decide)
          | exact iff_of_true hyb.symm (by decide) | exact iff_of_true hyb (by decide)
          | exact iff_of_true hya (by decide) | exact iff_of_true hya.symm (by decide)
          | exact iff_of_false hnab (by decide) | exact iff_of_false hnba (by decide)
          | exact iff_of_false hnxy (by decide) | exact iff_of_false hnyx (by decide) }

/-- **Claim (`main.tex:1029-1037`)**: in a connected `(C₄, K_{1,3})`-free graph `G`, if a module `M`
contains a non-edge, then `N(M) = Mᶜ`, `Mᶜ` is a clique, and every vertex outside `M` is adjacent to
every vertex of `M`. -/
theorem module_with_nonEdge_neighborhood_eq_compl_of_connected_c4_claw_free {G : SimpleGraph V}
    (hconn : G.Connected) (hC4 : IsEmpty (cycleGraph 4 ↪g G)) (hClaw : IsEmpty (clawGraph3 ↪g G))
    {M : Set V} (hM : G.IsModule M) {a b : V} (ha : a ∈ M) (hb : b ∈ M) (hab : a ≠ b)
    (hnab : ¬ G.Adj a b) :
    moduleNeighborhood G M = Mᶜ ∧ G.IsClique Mᶜ ∧ ∀ x ∉ M, ∀ m ∈ M, G.Adj x m := by
  have hM_not_clq : ¬ G.IsClique M := fun hcl ↦ hnab (hcl ha hb hab)
  have hN_clq : G.IsClique (moduleNeighborhood G M) :=
    (isClique_or_isClique_neighborhood_of_isModule_c4_free hC4 hM).resolve_left hM_not_clq
  have hN_eq : moduleNeighborhood G M = Mᶜ := by
    ext z
    constructor
    · intro hz; exact hz.1
    · intro hzM
      by_contra hzN
      let S : Set V := M ∪ moduleNeighborhood G M
      have haS : a ∈ S := Or.inl ha
      have hzS : z ∉ S := fun h ↦ h.elim hzM hzN
      obtain ⟨p⟩ := hconn a z
      have hex_exit : ∃ u ∈ S, ∃ w ∉ S, G.Adj u w := by
        have hstep : ∀ {x y : V} (q : G.Walk x y), x ∈ S → y ∉ S →
            ∃ u ∈ S, ∃ w ∉ S, G.Adj u w := by
          intro x y q
          induction q with
          | nil => intro h1 h2; exact (h2 h1).elim
          | @cons x1 y1 z1 hxy r ihr =>
            intro hx hz
            by_cases hy : y1 ∈ S
            · exact ihr hy hz
            · exact ⟨x1, hx, y1, hy, hxy⟩
        exact hstep p haS hzS
      obtain ⟨u, huS, w, hwS, huw⟩ := hex_exit
      have hwM : w ∉ M := fun h ↦ hwS (Or.inl h)
      have hwN : w ∉ moduleNeighborhood G M := fun h ↦ hwS (Or.inr h)
      have huN : u ∈ moduleNeighborhood G M := by
        rcases huS with huM | huN
        · exact (hwN ⟨hwM, u, huM, huw.symm⟩).elim
        · exact huN
      obtain ⟨huM, mu, hmu, humu⟩ := huN
      have hua : G.Adj u a := (hM.adj_iff huM hmu ha).mp humu
      have hub : G.Adj u b := (hM.adj_iff huM hmu hb).mp humu
      have hnwa : ¬ G.Adj w a := fun h ↦ hwN ⟨hwM, a, ha, h⟩
      have hnwb : ¬ G.Adj w b := fun h ↦ hwN ⟨hwM, b, hb, h⟩
      exact hClaw.false (clawEmbeddingOf huw hua hub hnwa hnwb hnab
        (fun e ↦ hwM (e ▸ ha)) (fun e ↦ hwM (e ▸ hb)) hab)
  refine ⟨hN_eq, hN_eq ▸ hN_clq, fun x hxM m hm ↦ ?_⟩
  obtain ⟨_, mx, hmx, hxmx⟩ : x ∈ moduleNeighborhood G M := hN_eq.symm ▸ hxM
  exact (hM.adj_iff hxM hmx hm).mp hxmx

/-- A *balanced complement of a bipartite chain graph* (`main.tex:958-961`): vertex set partitioned
into two cliques `A` and `B` of equal cardinality with no two independent edges between them. -/
def IsBalancedComplBipartiteChain (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, Disjoint A B ∧ A ∪ B = Set.univ ∧ Nat.card A = Nat.card B ∧
    G.IsClique A ∧ G.IsClique B ∧
    ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B,
      a1 ≠ a2 → b1 ≠ b2 → G.Adj a1 b1 → G.Adj a2 b2 → G.Adj a1 b2 ∨ G.Adj a2 b1

theorem isBalancedComplBipartiteChain_iff {G : SimpleGraph V} :
    IsBalancedComplBipartiteChain G ↔
      ∃ A B : Set V, Disjoint A B ∧ A ∪ B = Set.univ ∧ Nat.card A = Nat.card B ∧
        G.IsClique A ∧ G.IsClique B ∧
        ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B,
          a1 ≠ a2 → b1 ≠ b2 → G.Adj a1 b1 → G.Adj a2 b2 → G.Adj a1 b2 ∨ G.Adj a2 b1 :=
  Iff.rfl

/-- Equivalence with `IsBipartiteChain Gᶜ` having equal-size bipartition parts. -/
theorem isBalancedComplBipartiteChain_iff_compl_isBipartiteChain_balanced (G : SimpleGraph V) :
    IsBalancedComplBipartiteChain G ↔
      ∃ A B : Set V, IsNestedBipartition Gᶜ A B ∧ Nat.card A = Nat.card B := by
  constructor
  · rintro ⟨A, B, hdisj, hcov, hcard, hclA, hclB, hno2k2⟩
    refine ⟨A, B, isNestedBipartition_iff.mpr ⟨hdisj, hcov, ?_, ?_, ?_⟩, hcard⟩
    · intro u hu v hv _ hadj; exact hadj.2 (hclA hu hv hadj.1)
    · intro u hu v hv _ hadj; exact hadj.2 (hclB hu hv hadj.1)
    · intro u hu v hv
      by_contra hnot; push Not at hnot
      obtain ⟨b1, hub1, hnb1⟩ := Set.not_subset.mp hnot.1
      obtain ⟨b2, hvb2, hnb2⟩ := Set.not_subset.mp hnot.2
      have hb1B : b1 ∈ B := (Set.eq_univ_iff_forall.mp hcov b1).resolve_left
        fun hA ↦ hub1.2 (hclA hu hA hub1.1)
      have hb2B : b2 ∈ B := (Set.eq_univ_iff_forall.mp hcov b2).resolve_left
        fun hA ↦ hvb2.2 (hclA hv hA hvb2.1)
      have huv : u ≠ v := fun h ↦ hnb1 (h ▸ hub1)
      have hb12 : b1 ≠ b2 := fun h ↦ hnb2 (h ▸ hub1)
      have h1 : G.Adj u b2 := by
        by_contra hna; exact hnb2 ⟨fun h ↦ Set.disjoint_left.mp hdisj hu (h ▸ hb2B), hna⟩
      have h2 : G.Adj v b1 := by
        by_contra hna; exact hnb1 ⟨fun h ↦ Set.disjoint_left.mp hdisj hv (h ▸ hb1B), hna⟩
      rcases hno2k2 u hu v hv b2 hb2B b1 hb1B huv hb12.symm h1 h2 with h | h
      · exact hub1.2 h
      · exact hvb2.2 h
  · rintro ⟨A, B, hnest, hcard⟩
    obtain ⟨hdisj, hcov, hIA, hIB, hnested⟩ := isNestedBipartition_iff.mp hnest
    refine isBalancedComplBipartiteChain_iff.mpr ⟨A, B, hdisj, hcov, hcard, ?_, ?_, ?_⟩
    · intro u hu v hv huv; by_contra hna; exact hIA hu hv huv ⟨huv, hna⟩
    · intro u hu v hv huv; by_contra hna; exact hIB hu hv huv ⟨huv, hna⟩
    · intro a1 ha1 a2 ha2 b1 hb1 b2 hb2 _ _ h11 h22
      by_contra hnot; rw [not_or] at hnot
      have hne12 : a1 ≠ b2 := fun h ↦ Set.disjoint_left.mp hdisj ha1 (h ▸ hb2)
      have hne21 : a2 ≠ b1 := fun h ↦ Set.disjoint_left.mp hdisj ha2 (h ▸ hb1)
      rcases hnested a1 ha1 a2 ha2 with hsub | hsub
      · exact (hsub ⟨hne12, hnot.1⟩).2 h22
      · exact (hsub ⟨hne21, hnot.2⟩).2 h11

/-- **Lemma `\ref{chain-graph}`** (`main.tex:966-994`): let `G` be a connected finite UIG without
twins (`¬ G.HasTwinPair`), and let `M` be a nontrivial prime module of `G`. Then:
1. `G` is reduced to `M` plus a single universal vertex `u` (`Mᶜ = {u}`, `∀ m ∈ M, G.Adj u m`),
2. `G.induce M` is a balanced complement of a bipartite chain graph. -/
theorem prime_module_of_twinFree_uig [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hUIG : IsUnitIntervalGraph G) (hnotwin : ¬ G.HasTwinPair)
    {M : Set V} (hM : G.IsModule M) (hM_ne : M ≠ Set.univ) (hM_nt : M.Nontrivial)
    (hM_prime : (G.induce M).IsPrimeGraph) :
    (∃ u : V, Mᶜ = {u} ∧ ∀ m ∈ M, G.Adj u m) ∧ IsBalancedComplBipartiteChain (G.induce M) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have h25 := (tfae_isUnitIntervalGraph G).out 2 5
  obtain ⟨hchord, hClaw, _, _⟩ := h25.mp hUIG
  have hC4 : IsEmpty (cycleGraph 4 ↪g G) :=
    (SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hchord) 4 le_rfl
  -- Step 1: `3 ≤ Nat.card M` (if `|M| = 2`, its 2 elements are twins in `G`!).
  have hM_card3 : 3 ≤ Nat.card M := by
    by_contra hlt
    have h2 : Nat.card M = 2 := by
      have hgt1 : 1 < Nat.card M := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card_iff_nontrivial.mpr (Set.nontrivial_coe_sort.mpr hM_nt)
      omega
    exact hnotwin (hM.hasTwinPair_of_induce
      (SimpleGraph.hasTwinPair_of_card_eq_two (G.induce M) h2))
  obtain ⟨m0, hm0⟩ := hM_nt.nonempty
  obtain ⟨⟨m1, hm1⟩, hne01, hna01⟩ := hM_prime.exists_not_adj_of_three_le hM_card3 ⟨m0, hm0⟩
  have hne01' : m0 ≠ m1 := fun h ↦ hne01 (Subtype.ext h)
  -- Step 2: By Claim (`main.tex:1029`), `Mᶜ` is a clique universal to `M`, hence a singleton `{u}`!
  obtain ⟨_, hMc_clq, huniv⟩ :=
    module_with_nonEdge_neighborhood_eq_compl_of_connected_c4_claw_free hconn hC4 hClaw hM
      hm0 hm1 hne01' hna01
  have hMc_ne : (Mᶜ : Set V).Nonempty := Set.nonempty_compl.mpr hM_ne
  obtain ⟨u, hu⟩ := hMc_ne
  have hMc_eq : Mᶜ = {u} := by
    ext v
    constructor
    · intro hv
      by_contra hvu
      have htrue : G.IsTrueTwin u v := by
        refine ⟨hMc_clq hu hv (Ne.symm hvu), fun w hwu hwv ↦ ?_⟩
        by_cases hwM : w ∈ M
        · exact iff_of_true (huniv u hu w hwM) (huniv v hv w hwM)
        · exact iff_of_true (hMc_clq hu hwM hwu.symm) (hMc_clq hv hwM hwv.symm)
      exact hnotwin (SimpleGraph.HasTwinPair.of_isTrueTwin htrue)
    · intro h; rw [Set.mem_singleton_iff.mp h]; exact hu
  refine ⟨⟨u, hMc_eq, fun m hm ↦ huniv u hu m hm⟩, ?_⟩
  -- Step 3: Strict unit-interval realizer `p` of `G` partitions `M` into `L` (`< p u`) and `R`!
  have h13 := (tfae_uig_orderings G).out 1 3
  obtain ⟨σ, hLR⟩ := h13.mp hUIG
  obtain ⟨p0, hinc, hadj, hnadj⟩ := exists_strict_unit_realizer_of_isLeftRightOrdering hLR
  let p : V → ℝ := fun v ↦ p0 (σ.symm v)
  have hp_inj : Function.Injective p := fun x y hxy ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (σ.symm.injective.ne hne) with h | h
    · linarith [hinc h]
    · linarith [hinc h]
  have hp_adj_lt : ∀ x y : V, G.Adj x y → |p x - p y| < 1 := fun x y hxy ↦ by
    rcases lt_or_gt_of_ne (σ.symm.injective.ne hxy.ne) with h | h
    · have h1 := hadj h (by simpa using hxy); have h2 := hinc h
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have h1 := hadj h (by simpa using hxy.symm); have h2 := hinc h
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hp_nadj_gt : ∀ x y : V, x ≠ y → ¬ G.Adj x y → 1 < |p x - p y| := fun x y hne hna ↦ by
    rcases lt_or_gt_of_ne (σ.symm.injective.ne hne) with h | h
    · have h1 := hnadj h (by simpa using hna); have h2 := hinc h
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 := hnadj h (by simpa using fun e ↦ hna e.symm); have h2 := hinc h
      rw [abs_of_pos (by linarith)]; linarith
  have hp_adj_iff : ∀ x y : V, x ≠ y → (G.Adj x y ↔ |p x - p y| < 1) := fun x y hne ↦
    ⟨hp_adj_lt x y, fun hlt ↦ by by_contra hna; linarith [hp_nadj_gt x y hne hna]⟩
  let L : Finset M := Finset.univ.filter fun m : M ↦ p m.1 < p u
  let R : Finset M := Finset.univ.filter fun m : M ↦ p u < p m.1
  have hdisj : Disjoint L R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1 h2
  have hcov : L ∪ R = Finset.univ := by
    ext m
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hne : m.1 ≠ u := fun h ↦ hu (h ▸ m.2)
    exact lt_or_gt_of_ne (hp_inj.ne hne)
  have hclL : (G.induce M).IsClique (L : Set M) := by
    intro x hx y hy hxy
    simp only [L, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h1 := abs_lt.mp (hp_adj_lt u x.1 (huniv u hu x.1 x.2))
    have h2 := abs_lt.mp (hp_adj_lt u y.1 (huniv u hu y.1 y.2))
    exact (hp_adj_iff x.1 y.1 (Subtype.coe_ne_coe.mpr hxy)).mpr (abs_lt.mpr ⟨by linarith,
      by linarith⟩)
  have hclR : (G.induce M).IsClique (R : Set M) := by
    intro x hx y hy hxy
    simp only [R, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h1 := abs_lt.mp (hp_adj_lt u x.1 (huniv u hu x.1 x.2))
    have h2 := abs_lt.mp (hp_adj_lt u y.1 (huniv u hu y.1 y.2))
    exact (hp_adj_iff x.1 y.1 (Subtype.coe_ne_coe.mpr hxy)).mpr (abs_lt.mpr ⟨by linarith,
      by linarith⟩)
  have hno2k2 : ∀ a1 ∈ (L : Set M), ∀ a2 ∈ (L : Set M), ∀ b1 ∈ (R : Set M), ∀ b2 ∈ (R : Set M),
      a1 ≠ a2 → b1 ≠ b2 → (G.induce M).Adj a1 b1 → (G.induce M).Adj a2 b2 →
      (G.induce M).Adj a1 b2 ∨ (G.induce M).Adj a2 b1 := by
    intro a1 ha1 a2 ha2 b1 hb1 b2 hb2 _ _ h11 h22
    simp only [L, R, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha1 ha2 hb1 hb2
    have h1 := abs_lt.mp (hp_adj_lt a1.1 b1.1 h11)
    have h2 := abs_lt.mp (hp_adj_lt a2.1 b2.1 h22)
    by_cases hpa : p a1.1 ≤ p a2.1
    · right
      exact (hp_adj_iff a2.1 b1.1 (fun h ↦ by rw [h] at ha2; linarith)).mpr
        (abs_lt.mpr ⟨by linarith, by linarith⟩)
    · left
      exact (hp_adj_iff a1.1 b2.1 (fun h ↦ by rw [h] at ha1; linarith)).mpr
        (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hLR_card : L.card ≤ R.card := by
    have hex_f : ∀ x : M, x ∈ L → ∃ r ∈ R, ¬ G.Adj x.1 r.1 ∧
        ∀ y ∈ R, ¬ G.Adj x.1 y.1 → p r.1 ≤ p y.1 := by
      intro x hxL
      obtain ⟨y0, hne_xy0, hna_xy0⟩ := hM_prime.exists_not_adj_of_three_le hM_card3 x
      have hy0R : y0 ∈ R := by
        have hmem := Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ y0)
        exact hmem.resolve_left fun hy0L ↦ hna_xy0 (hclL hxL hy0L hne_xy0)
      let Sx := R.filter (fun y ↦ ¬ G.Adj x.1 y.1)
      have hSx_ne : Sx.Nonempty := ⟨y0, Finset.mem_filter.mpr ⟨hy0R, hna_xy0⟩⟩
      obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image Sx (fun y ↦ p y.1) hSx_ne
      obtain ⟨hrR, hnar⟩ := Finset.mem_filter.mp hr_mem
      exact ⟨r, hrR, hnar, fun y hyR hnay ↦ hr_min y (Finset.mem_filter.mpr ⟨hyR, hnay⟩)⟩
    choose f hfR hfna hfmin using hex_f
    refine Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ L then f x hx else ⟨m0, hm0⟩)
      (fun x hx ↦ by
        have hx' : x ∈ L := Finset.mem_coe.mp hx
        simp only [hx', ↓reduceDIte, Finset.mem_coe]
        exact hfR x hx') ?_
    intro x1 hx1 x2 hx2 hfeq
    have hx1' : x1 ∈ L := Finset.mem_coe.mp hx1
    have hx2' : x2 ∈ L := Finset.mem_coe.mp hx2
    simp only [hx1', hx2', ↓reduceDIte] at hfeq
    by_contra hne12
    have htwin_of_lt : ∀ a b : M, (haL : a ∈ L) → (hbL : b ∈ L) →
        p a.1 < p b.1 → f a haL = f b hbL → False := by
      intro a b haL hbL hlt hfab
      have htrue : G.IsTrueTwin a.1 b.1 := by
        have hab_ne : a.1 ≠ b.1 := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
        refine ⟨hclL haL hbL (fun h ↦ hab_ne (congrArg Subtype.val h)), fun w hwa hwb ↦ ?_⟩
        by_cases hwM : w ∈ M
        · let wm : M := ⟨w, hwM⟩
          rcases Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ wm) with hwL | hwR
          · exact iff_of_true (hclL haL hwL (fun h ↦ hwa (congrArg Subtype.val h).symm))
              (hclL hbL hwL (fun h ↦ hwb (congrArg Subtype.val h).symm))
          · have hpaL : p a.1 < p u := (Finset.mem_filter.mp haL).2
            have hpbL : p b.1 < p u := (Finset.mem_filter.mp hbL).2
            have hpwR : p u < p w := (Finset.mem_filter.mp hwR).2
            constructor
            · intro haw
              have h1 := abs_lt.mp (hp_adj_lt a.1 w haw)
              exact (hp_adj_iff b.1 w hwb.symm).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
            · intro hbw
              by_contra hnaw
              have hle1 : p (f a haL).1 ≤ p w := hfmin a haL wm hwR hnaw
              rw [hfab] at hle1
              have hgt1 : 1 < |p b.1 - p (f b hbL).1| :=
                hp_nadj_gt b.1 (f b hbL).1 (fun h ↦ by
                  have hfr : p u < p (f b hbL).1 := (Finset.mem_filter.mp (hfR b hbL)).2
                  rw [← h] at hfr; linarith) (hfna b hbL)
              have hfr : p u < p (f b hbL).1 := (Finset.mem_filter.mp (hfR b hbL)).2
              rw [abs_of_neg (by linarith)] at hgt1
              have hlt1 := abs_lt.mp (hp_adj_lt b.1 w hbw)
              linarith
        · have hwu : w = u := Set.mem_singleton_iff.mp (hMc_eq ▸ hwM)
          rw [hwu]
          exact iff_of_true (huniv u hu a.1 a.2).symm (huniv u hu b.1 b.2).symm
      exact hnotwin (SimpleGraph.HasTwinPair.of_isTrueTwin htrue)
    rcases lt_or_gt_of_ne (hp_inj.ne (Subtype.coe_ne_coe.mpr hne12)) with hlt | hgt
    · exact htwin_of_lt x1 x2 hx1' hx2' hlt hfeq
    · exact htwin_of_lt x2 x1 hx2' hx1' hgt hfeq.symm
  have hRL_card : R.card ≤ L.card := by
    have hex_g : ∀ y : M, y ∈ R → ∃ l ∈ L, ¬ G.Adj y.1 l.1 ∧
        ∀ x ∈ L, ¬ G.Adj y.1 x.1 → p x.1 ≤ p l.1 := by
      intro y hyR
      obtain ⟨x0, hne_yx0, hna_yx0⟩ := hM_prime.exists_not_adj_of_three_le hM_card3 y
      have hx0L : x0 ∈ L := by
        have hmem := Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ x0)
        exact hmem.resolve_right fun hx0R ↦ hna_yx0 (hclR hyR hx0R hne_yx0)
      let Sy := L.filter (fun x ↦ ¬ G.Adj y.1 x.1)
      have hSy_ne : Sy.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0L, hna_yx0⟩⟩
      obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_max_image Sy (fun x ↦ p x.1) hSy_ne
      obtain ⟨hlL, hnal⟩ := Finset.mem_filter.mp hl_mem
      exact ⟨l, hlL, hnal, fun x hxL hnax ↦ hl_max x (Finset.mem_filter.mpr ⟨hxL, hnax⟩)⟩
    choose g hgL hgna hgmax using hex_g
    refine Finset.card_le_card_of_injOn (fun y ↦ if hy : y ∈ R then g y hy else ⟨m0, hm0⟩)
      (fun y hy ↦ by
        have hy' : y ∈ R := Finset.mem_coe.mp hy
        simp only [hy', ↓reduceDIte, Finset.mem_coe]
        exact hgL y hy') ?_
    intro y1 hy1 y2 hy2 hgeq
    have hy1' : y1 ∈ R := Finset.mem_coe.mp hy1
    have hy2' : y2 ∈ R := Finset.mem_coe.mp hy2
    simp only [hy1', hy2', ↓reduceDIte] at hgeq
    by_contra hne12
    have htwin_of_lt : ∀ a b : M, (haR : a ∈ R) → (hbR : b ∈ R) →
        p a.1 < p b.1 → g a haR = g b hbR → False := by
      intro a b haR hbR hlt hgab
      have htrue : G.IsTrueTwin a.1 b.1 := by
        have hab_ne : a.1 ≠ b.1 := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
        refine ⟨hclR haR hbR (fun h ↦ hab_ne (congrArg Subtype.val h)), fun w hwa hwb ↦ ?_⟩
        by_cases hwM : w ∈ M
        · let wm : M := ⟨w, hwM⟩
          rcases Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ wm) with hwL | hwR
          · have hpaR : p u < p a.1 := (Finset.mem_filter.mp haR).2
            have hpbR : p u < p b.1 := (Finset.mem_filter.mp hbR).2
            have hpwL : p w < p u := (Finset.mem_filter.mp hwL).2
            constructor
            · intro haw
              by_contra hnbw
              have hle1 : p w ≤ p (g b hbR).1 := hgmax b hbR wm hwL hnbw
              rw [← hgab] at hle1
              have hgl : p (g a haR).1 < p u := (Finset.mem_filter.mp (hgL a haR)).2
              have hgt1 : 1 < |p a.1 - p (g a haR).1| :=
                hp_nadj_gt a.1 (g a haR).1 (fun h ↦ by rw [h] at hpaR; linarith) (hgna a haR)
              rw [abs_of_pos (by linarith)] at hgt1
              have hlt1 := abs_lt.mp (hp_adj_lt a.1 w haw)
              linarith
            · intro hbw
              have h1 := abs_lt.mp (hp_adj_lt b.1 w hbw)
              exact (hp_adj_iff a.1 w hwa.symm).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
          · exact iff_of_true (hclR haR hwR (fun h ↦ hwa (congrArg Subtype.val h).symm))
              (hclR hbR hwR (fun h ↦ hwb (congrArg Subtype.val h).symm))
        · have hwu : w = u := Set.mem_singleton_iff.mp (hMc_eq ▸ hwM)
          rw [hwu]
          exact iff_of_true (huniv u hu a.1 a.2).symm (huniv u hu b.1 b.2).symm
      exact hnotwin (SimpleGraph.HasTwinPair.of_isTrueTwin htrue)
    rcases lt_or_gt_of_ne (hp_inj.ne (Subtype.coe_ne_coe.mpr hne12)) with hlt | hgt
    · exact htwin_of_lt y1 y2 hy1' hy2' hlt hgeq
    · exact htwin_of_lt y2 y1 hy2' hy1' hgt hgeq.symm
  refine isBalancedComplBipartiteChain_iff.mpr ⟨(L : Set M), (R : Set M),
    Finset.disjoint_coe.mpr hdisj, by rw [← Finset.coe_union, hcov, Finset.coe_univ], ?_,
    hclL, hclR, hno2k2⟩
  have hnc : ∀ S : Finset M, Nat.card (S : Set M) = S.card := fun S ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp
  rw [hnc L, hnc R]
  exact le_antisymm hLR_card hRL_card

/-- **Lemma `\ref{K1,3}`** (`main.tex:998-1017`): substituting a finite prime graph `H'` (`≥ 3`
vertices) for any vertex `x` of a finite prime graph `H` (`≥ 3` vertices) always creates an induced
claw `K_{1,3}` (no two consecutive prime nodes can occur in the modular decomposition tree of a
`K_{1,3}`-free graph). -/
theorem exists_claw_of_subst_prime [Finite V] {W : V → Type*} {H : SimpleGraph V}
    (hV : 3 ≤ Nat.card V) (hH : H.IsPrimeGraph) (x : V) (Gs : (v : V) → SimpleGraph (W v))
    [Finite (W x)] (hWx : 3 ≤ Nat.card (W x)) (hHx : (Gs x).IsPrimeGraph)
    (hnonemp : ∀ v : V, Nonempty (W v)) :
    Nonempty (clawGraph3 ↪g H.subst Gs) := by
  classical
  have hconnH : H.Connected := hH.connected_of_three_le hV
  obtain ⟨z, hxz, hnxz⟩ := hH.exists_not_adj_of_three_le hV x
  obtain ⟨p, hp_len⟩ := (hconnH x z).exists_walk_length_eq_dist
  have hlen2 : 2 ≤ p.length := by
    have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hxz)
    by_contra hlt
    have h1 : p.length = 1 := by omega
    have hadj : H.Adj x z := by
      have := p.adj_getVert_succ (i := 0) (by omega)
      simpa [← h1] using this
    exact hnxz hadj
  cases p with
  | nil => simp at hlen2
  | @cons _ u1 _ hxu1 q1 =>
    cases q1 with
    | nil => simp at hlen2
    | @cons _ u2 _ hu12 q2 =>
      have hlen_eq : q2.length + 2 = H.dist x z := by simpa using hp_len
      have hnxu2 : ¬ H.Adj x u2 := by
        intro hadj
        have hd2 : H.dist x u2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have hdrop : H.dist u2 z ≤ q2.length := SimpleGraph.dist_le q2
        have htri := hconnH.dist_triangle (u := x) (v := u2) (w := z)
        omega
      have hxu2_ne : x ≠ u2 := by
        intro heq
        subst heq
        have := SimpleGraph.dist_le q2
        omega
      obtain ⟨w1⟩ := hnonemp x
      obtain ⟨w2, hw12, hnw12⟩ := hHx.exists_not_adj_of_three_le hWx w1
      obtain ⟨wu1⟩ := hnonemp u1
      obtain ⟨wu2⟩ := hnonemp u2
      refine ⟨clawEmbeddingOf (c := (⟨u1, wu1⟩ : Σ v, W v)) (x := ⟨u2, wu2⟩)
        (y := ⟨x, w1⟩) (z := ⟨x, w2⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · exact (SimpleGraph.subst_adj_mk_of_ne hu12.ne).mpr hu12
      · exact (SimpleGraph.subst_adj_mk_of_ne hxu1.ne.symm).mpr hxu1.symm
      · exact (SimpleGraph.subst_adj_mk_of_ne hxu1.ne.symm).mpr hxu1.symm
      · intro h; exact hnxu2 ((SimpleGraph.subst_adj_mk_of_ne hxu2_ne.symm).mp h).symm
      · intro h; exact hnxu2 ((SimpleGraph.subst_adj_mk_of_ne hxu2_ne.symm).mp h).symm
      · intro h; exact hnw12 (SimpleGraph.subst_adj_mk_same.mp h)
      · intro h; exact hxu2_ne (congrArg Sigma.fst h).symm
      · intro h; exact hxu2_ne (congrArg Sigma.fst h).symm
      · intro h; exact hw12 (eq_of_heq (Sigma.mk.inj h).2)

/-- Canonical modular decomposition node kinds (`main.tex:948`). -/
inductive MdtNodeKind
  | parallel
  | series
  | prime
  deriving DecidableEq

/-- Canonical Modular Decomposition Tree (`MDT`, `main.tex:948, 1022-1048`) of a finite simple
graph `G`: leaves are singletons (`depth = 0`), and internal nodes correspond to canonical
first-stage modular partitions (`parallel` with connected children, `series` with co-connected
children, or `prime` on `≥ 4` children). -/
inductive ModularDecompTree : ∀ {V : Type}, SimpleGraph V → Type 1
  | leaf {V : Type} (G : SimpleGraph V) (hsub : Subsingleton V) : ModularDecompTree G
  | node {V : Type} (G : SimpleGraph V) (kind : MdtNodeKind)
      (I : Type) [Fintype I] (P : I → Set V)
      (h2 : 2 ≤ Fintype.card I) (hP : G.IsModularPartition P)
      (hkind : match kind with
        | .parallel => G.modularQuotient P = ⊥ ∧ ∀ i : I, (G.induce (P i)).Connected
        | .series => G.modularQuotient P = ⊤ ∧ ∀ i : I, (G.induce (P i))ᶜ.Connected
        | .prime => (G.modularQuotient P).IsPrimeGraph ∧ 4 ≤ Fintype.card I)
      (children : ∀ i : I, ModularDecompTree (G.induce (P i))) :
      ModularDecompTree G

/-- Depth of a modular decomposition tree (leaf has depth `0`; internal node has
`1 + max_i depth(child i)`). -/
def ModularDecompTree.depth {V : Type} {G : SimpleGraph V} : ModularDecompTree G → ℕ
  | .leaf _ _ => 0
  | @ModularDecompTree.node _ _ _ I instI _ _ _ _ children =>
    let _ := instI
    1 + Finset.univ.sup fun i : I ↦ (children i).depth

/-- **Lemma `\ref{K1,3}` (MDT form)** (`main.tex:998-1017`): in any canonical MDT of a
`K_{1,3}`-free finite graph, no prime node can have a prime child. -/
theorem no_consecutive_prime_nodes {V : Type} {G : SimpleGraph V}
    (hClaw : IsEmpty (clawGraph3 ↪g G)) (T : ModularDecompTree G) :
    match T with
    | @ModularDecompTree.node _ _ .prime _ _ _ _ _ _ children =>
      ∀ i, match children i with
        | @ModularDecompTree.node _ _ .prime _ _ _ _ _ _ _ => False
        | _ => True
    | _ => True := by
  cases T with
  | leaf _ _ => trivial
  | node _ kind I P h2 hP hkind children =>
    cases kind with
    | parallel => trivial
    | series => trivial
    | prime =>
      intro i
      cases hc : children i with
      | leaf _ _ => trivial
      | node _ ckind J Q hc2 hcP hckind _ =>
        cases ckind with
        | parallel => trivial
        | series => trivial
        | prime =>
          classical
          have hI3 : 3 ≤ Nat.card I := by rw [Nat.card_eq_fintype_card]; omega
          have hJ3 : 3 ≤ Nat.card J := by rw [Nat.card_eq_fintype_card]; omega
          have hQ_conn := hkind.1.connected_of_three_le hI3
          obtain ⟨z, hiz, hniz⟩ := hkind.1.exists_not_adj_of_three_le hI3 i
          obtain ⟨p, hp_len⟩ := (hQ_conn i z).exists_walk_length_eq_dist
          have hlen2 : 2 ≤ p.length := by
            have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hiz)
            by_contra hlt
            have h1 : p.length = 1 := by omega
            exact hniz (by have := p.adj_getVert_succ (i := 0) (by omega); simpa [← h1] using this)
          cases p with
          | nil => simp at hlen2
          | @cons _ u1 _ hiu1 q1 =>
            cases q1 with
            | nil => simp at hlen2
            | @cons _ u2 _ hu12 q2 =>
              have hlen_eq : q2.length + 2 = (G.modularQuotient P).dist i z := by
                simpa using hp_len
              have hniu2 : ¬ (G.modularQuotient P).Adj i u2 := by
                intro hadj
                have hd2 : (G.modularQuotient P).dist i u2 = 1 :=
                  SimpleGraph.dist_eq_one_iff_adj.mpr hadj
                have hdu2z : (G.modularQuotient P).dist u2 z ≤ q2.length := SimpleGraph.dist_le q2
                have htri := hQ_conn.dist_triangle (u := i) (v := u2) (w := z)
                omega
              have hiu2_ne : i ≠ u2 := by
                intro heq
                subst heq
                have := SimpleGraph.dist_le q2
                omega
              have hJ_ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
              obtain ⟨j1⟩ := hJ_ne
              obtain ⟨j2, hj12, hnj12⟩ := hckind.1.exists_not_adj_of_three_le hJ3 j1
              obtain ⟨x1, hx1⟩ := hcP.nonempty j1
              obtain ⟨x2, hx2⟩ := hcP.nonempty j2
              obtain ⟨v1, hv1⟩ := hP.nonempty u1
              obtain ⟨v2, hv2⟩ := hP.nonempty u2
              have h12_nadj : ¬ G.Adj x1.1 x2.1 := fun hadj ↦
                hnj12 (SimpleGraph.modularQuotient_adj.mpr ⟨hj12, x1, hx1, x2, hx2, hadj⟩)
              have h12_ne : x1.1 ≠ x2.1 := fun h ↦
                Set.disjoint_left.mp (hcP.disjoint hj12) hx1 (Subtype.ext h ▸ hx2)
              have hv1x1 : G.Adj v1 x1.1 :=
                (hP.modularQuotient_adj_iff_forall hiu1.ne.symm).mp hiu1.symm v1 hv1 x1.1 x1.2
              have hv1x2 : G.Adj v1 x2.1 :=
                (hP.modularQuotient_adj_iff_forall hiu1.ne.symm).mp hiu1.symm v1 hv1 x2.1 x2.2
              have hv1v2 : G.Adj v1 v2 :=
                (hP.modularQuotient_adj_iff_forall hu12.ne).mp hu12 v1 hv1 v2 hv2
              have hnv2x1 : ¬ G.Adj v2 x1.1 := fun h ↦
                hniu2 (SimpleGraph.modularQuotient_adj.mpr ⟨hiu2_ne, x1.1, x1.2, v2, hv2, h.symm⟩)
              have hnv2x2 : ¬ G.Adj v2 x2.1 := fun h ↦
                hniu2 (SimpleGraph.modularQuotient_adj.mpr ⟨hiu2_ne, x2.1, x2.2, v2, hv2, h.symm⟩)
              have hv2x1_ne : v2 ≠ x1.1 := fun h ↦
                Set.disjoint_left.mp (hP.disjoint hiu2_ne) x1.2 (h ▸ hv2)
              have hv2x2_ne : v2 ≠ x2.1 := fun h ↦
                Set.disjoint_left.mp (hP.disjoint hiu2_ne) x2.2 (h ▸ hv2)
              exact hClaw.false (clawEmbeddingOf hv1v2 hv1x1 hv1x2 hnv2x1 hnv2x2 h12_nadj
                hv2x1_ne hv2x2_ne h12_ne)

/-- Every connected component of a graph induces a connected subgraph on its support. -/
private lemma connected_induce_supp {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent) :
    (G.induce c.supp).Connected := by
  have hne : Nonempty c.supp := let ⟨v, hv⟩ := c.nonempty_supp; ⟨⟨v, hv⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  have hr : G.Reachable a.1 b.1 :=
    ConnectedComponent.exact (by rw [a.2, b.2])
  obtain ⟨w⟩ := hr
  have hlift : ∀ {u v : V} (p : G.Walk u v) (hu : u ∈ c.supp) (hv : v ∈ c.supp),
      (G.induce c.supp).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v p
    induction p with
    | nil => intro hu hv; exact Reachable.rfl
    | @cons x y z hxy r ihr =>
      intro hx hz
      have hy : y ∈ c.supp := by
        change G.connectedComponentMk y = c
        rw [← hx]
        exact ConnectedComponent.sound hxy.symm.reachable
      exact (Adj.reachable (show (G.induce c.supp).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)).trans
        (ihr hy hz)
  exact hlift w a.2 b.2

/-- Any canonical MDT of a clique has depth `≤ 1`. -/
private lemma exists_mdt_clique_depth_le_one {V : Type} [Finite V] {G : SimpleGraph V}
    (hcl : G.IsClique (Set.univ : Set V)) :
    ∃ T : ModularDecompTree G, T.depth ≤ 1 := by
  classical
  by_cases hsub : Subsingleton V
  · exact ⟨ModularDecompTree.leaf G hsub, Nat.zero_le 1⟩
  · let _ : Fintype V := Fintype.ofFinite V
    have h2 : 2 ≤ Fintype.card V :=
      Fintype.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hsub)
    let P : V → Set V := fun v ↦ {v}
    have hP : G.IsModularPartition P :=
      ⟨fun v ↦ ⟨v, rfl⟩, fun u v huv ↦ Set.disjoint_singleton.mpr huv,
        by ext x; simp [P], fun v ↦ SimpleGraph.isModule_singleton G v⟩
    have hQ : G.modularQuotient P = ⊤ := by
      ext u v
      rw [SimpleGraph.modularQuotient_adj, SimpleGraph.top_adj]
      constructor
      · exact fun h ↦ h.1
      · intro huv; exact ⟨huv, u, rfl, v, rfl, hcl (Set.mem_univ u) (Set.mem_univ v) huv⟩
    have hfib : ∀ v : V, (G.induce (P v))ᶜ.Connected := fun v ↦
      ⟨fun a b ↦ by rw [Subsingleton.elim a b]⟩
    refine ⟨ModularDecompTree.node G .series V P h2 hP ⟨hQ, hfib⟩
      (fun v ↦ ModularDecompTree.leaf _ (by infer_instance)), ?_⟩
    simp [ModularDecompTree.depth]

/-- Any connected finite UIG admits a canonical MDT of depth `≤ 3`. -/
private lemma exists_mdt_connected_uig_depth_le_three {V : Type} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hUIG : IsUnitIntervalGraph G) :
    ∃ T : ModularDecompTree G, T.depth ≤ 3 := by
  classical
  have h25 := (tfae_isUnitIntervalGraph G).out 2 5
  obtain ⟨hchord, hClaw, _, _⟩ := h25.mp hUIG
  have hC4 : IsEmpty (cycleGraph 4 ↪g G) :=
    (SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hchord) 4 le_rfl
  by_cases hsub : Subsingleton V
  · exact ⟨ModularDecompTree.leaf G hsub, Nat.zero_le 3⟩
  · let _ : Fintype V := Fintype.ofFinite V
    have hcard2 : 2 ≤ Nat.card V := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hsub)
    have hprime_depth2 : ∀ {W : Type} [Finite W] {H : SimpleGraph W},
        H.Connected → Hᶜ.Connected → IsEmpty (cycleGraph 4 ↪g H) →
        IsEmpty (clawGraph3 ↪g H) → ∃ T : ModularDecompTree H, T.depth ≤ 2 := by
      intro W _ H hcH hcHc hC4H hClawH
      by_cases hsubW : Subsingleton W
      · exact ⟨ModularDecompTree.leaf H hsubW, Nat.zero_le 2⟩
      · let _ : Fintype W := Fintype.ofFinite W
        have hW2 : 2 ≤ Nat.card W := by
          rw [Nat.card_eq_fintype_card]
          exact Fintype.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hsubW)
        obtain ⟨I, instI, P, h2, hP, hcases, _⟩ :=
          SimpleGraph.exists_firstStage_modularDecomp (G := H) hW2
        have hprime_case : (H.modularQuotient P).IsPrimeGraph ∧ 4 ≤ Fintype.card I := by
          rcases hcases with ⟨hbot, _⟩ | ⟨htop, _⟩ | hp
          · exfalso
            have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
            obtain ⟨i1, i2, h12⟩ := exists_pair_ne I
            obtain ⟨w1, hw1⟩ := hP.nonempty i1
            obtain ⟨w2, hw2⟩ := hP.nonempty i2
            obtain ⟨walk⟩ := hcH w1 w2
            have hstep : ∀ {a b : W} (q : H.Walk a b), a ∈ P i1 → b ∉ P i1 →
                ∃ x ∈ P i1, ∃ y ∉ P i1, H.Adj x y := by
              intro a b q
              induction q with
              | nil => intro h1 h2; exact (h2 h1).elim
              | @cons x y z hxy r ihr =>
                intro hx hz
                exact if hy : y ∈ P i1 then ihr hy hz else ⟨x, hx, y, hy, hxy⟩
            obtain ⟨x, hx, y, hy, hxy⟩ :=
              hstep walk hw1 (Set.disjoint_right.mp (hP.disjoint h12) hw2)
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ y)
            have hij : i1 ≠ j := fun h ↦ hy (h ▸ hj)
            have hadjQ : (H.modularQuotient P).Adj i1 j :=
              SimpleGraph.modularQuotient_adj.mpr ⟨hij, x, hx, y, hj, hxy⟩
            rw [hbot] at hadjQ; exact hadjQ
          · exfalso
            have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
            obtain ⟨i1, i2, h12⟩ := exists_pair_ne I
            obtain ⟨w1, hw1⟩ := hP.nonempty i1
            obtain ⟨w2, hw2⟩ := hP.nonempty i2
            obtain ⟨walk⟩ := hcHc w1 w2
            have hstep : ∀ {a b : W} (q : Hᶜ.Walk a b), a ∈ P i1 → b ∉ P i1 →
                ∃ x ∈ P i1, ∃ y ∉ P i1, Hᶜ.Adj x y := by
              intro a b q
              induction q with
              | nil => intro h1 h2; exact (h2 h1).elim
              | @cons x y z hxy r ihr =>
                intro hx hz
                exact if hy : y ∈ P i1 then ihr hy hz else ⟨x, hx, y, hy, hxy⟩
            obtain ⟨x, hx, y, hy, hxy⟩ :=
              hstep walk hw1 (Set.disjoint_right.mp (hP.disjoint h12) hw2)
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ y)
            have hij : i1 ≠ j := fun h ↦ hy (h ▸ hj)
            have hadjQ : (H.modularQuotient P).Adj i1 j := by rw [htop]; exact hij
            exact hxy.2 ((hP.modularQuotient_adj_iff_forall hij).mp hadjQ x hx y hj)
          · exact hp
        have hfib_clq : ∀ i : I, (H.induce (P i)).IsClique (Set.univ : Set (P i)) := by
          intro i a _ b _ hab
          by_contra hnab
          obtain ⟨_, _, huniv⟩ :=
            module_with_nonEdge_neighborhood_eq_compl_of_connected_c4_claw_free
            hcH hC4H hClawH (hP.isModule i) a.2 b.2 (Subtype.coe_ne_coe.mpr hab) hnab
          have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨j, hij⟩ := exists_ne i
          obtain ⟨w, hw⟩ := hP.nonempty j
          have hw_not : w ∉ P i := Set.disjoint_left.mp (hP.disjoint hij) hw
          obtain ⟨walk⟩ := hcHc a.1 w
          have hstep : ∀ {x y : W} (q : Hᶜ.Walk x y), x ∈ P i → y ∉ P i →
              ∃ c ∈ P i, ∃ d ∉ P i, Hᶜ.Adj c d := by
            intro x y q
            induction q with
            | nil => intro h1 h2; exact (h2 h1).elim
            | @cons x1 y1 z1 hxy r ihr =>
              intro hx hz
              exact if hy : y1 ∈ P i then ihr hy hz else ⟨x1, hx, y1, hy, hxy⟩
          obtain ⟨c, hc, d, hd, hcd⟩ := hstep walk a.2 hw_not
          exact hcd.2 (huniv d hd c hc).symm
        have hch : ∀ i : I, ∃ T : ModularDecompTree (H.induce (P i)), T.depth ≤ 1 :=
          fun i ↦ exists_mdt_clique_depth_le_one (hfib_clq i)
        choose ch hch_le using hch
        refine ⟨ModularDecompTree.node H .prime I P h2 hP hprime_case ch, ?_⟩
        simp only [ModularDecompTree.depth]
        have hsup : Finset.univ.sup (fun i : I ↦ (ch i).depth) ≤ 1 :=
          Finset.sup_le fun i _ ↦ hch_le i
        omega
    by_cases hcc : Gᶜ.Connected
    · obtain ⟨T, hT⟩ := hprime_depth2 hconn hcc hC4 hClaw
      exact ⟨T, by omega⟩
    · obtain ⟨I, instI, P, h2, hP, hcases, _⟩ :=
        SimpleGraph.exists_firstStage_modularDecomp (G := G) hcard2
      have hseries : G.modularQuotient P = ⊤ ∧ ∀ i : I, (G.induce (P i))ᶜ.Connected := by
        rcases hcases with ⟨hbot, _⟩ | hs | ⟨hp, h4⟩
        · exfalso
          have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨i1, i2, h12⟩ := exists_pair_ne I
          obtain ⟨w1, hw1⟩ := hP.nonempty i1
          obtain ⟨w2, hw2⟩ := hP.nonempty i2
          obtain ⟨walk⟩ := hconn w1 w2
          have hstep : ∀ {a b : V} (q : G.Walk a b), a ∈ P i1 → b ∉ P i1 →
              ∃ x ∈ P i1, ∃ y ∉ P i1, G.Adj x y := by
            intro a b q
            induction q with
            | nil => intro h1 h2; exact (h2 h1).elim
            | @cons x y z hxy r ihr =>
              intro hx hz
              exact if hy : y ∈ P i1 then ihr hy hz else ⟨x, hx, y, hy, hxy⟩
          obtain ⟨x, hx, y, hy, hxy⟩ :=
            hstep walk hw1 (Set.disjoint_right.mp (hP.disjoint h12) hw2)
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ y)
          have hij : i1 ≠ j := fun h ↦ hy (h ▸ hj)
          have hadjQ : (G.modularQuotient P).Adj i1 j :=
            SimpleGraph.modularQuotient_adj.mpr ⟨hij, x, hx, y, hj, hxy⟩
          rw [hbot] at hadjQ; exact hadjQ
        · exact hs
        · exfalso
          have hI3 : 3 ≤ Nat.card I := by rw [Nat.card_eq_fintype_card]; omega
          have hQc := hp.connected_compl_of_three_le hI3
          have : Nonempty V := hconn.nonempty
          refine hcc ⟨fun a b ↦ ?_⟩
          obtain ⟨ia, hia⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ a)
          obtain ⟨ib, hib⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ b)
          have hlift : ∀ {i j : I} (q : (G.modularQuotient P)ᶜ.Walk i j),
              ∀ x ∈ P i, ∀ y ∈ P j, Gᶜ.Reachable x y := by
            intro i j q
            induction q with
            | @nil u =>
              intro x hx y hy
              obtain ⟨k, huk, hnuk⟩ := hp.exists_not_adj_of_three_le hI3 u
              obtain ⟨z, hz⟩ := hP.nonempty k
              have hxz : Gᶜ.Adj x z :=
                ⟨fun h ↦ Set.disjoint_left.mp (hP.disjoint huk) hx (h ▸ hz),
                 fun h ↦ hnuk (SimpleGraph.modularQuotient_adj.mpr ⟨huk, x, hx, z, hz, h⟩)⟩
              have hyz : Gᶜ.Adj y z :=
                ⟨fun h ↦ Set.disjoint_left.mp (hP.disjoint huk) hy (h ▸ hz),
                 fun h ↦ hnuk (SimpleGraph.modularQuotient_adj.mpr ⟨huk, y, hy, z, hz, h⟩)⟩
              exact hxz.reachable.trans hyz.symm.reachable
            | @cons i1 i2 i3 h12 r ihr =>
              intro x hx y hy
              obtain ⟨z, hz⟩ := hP.nonempty i2
              have hxz : Gᶜ.Adj x z :=
                ⟨fun h ↦ Set.disjoint_left.mp (hP.disjoint h12.1) hx (h ▸ hz),
                 fun h ↦ h12.2 (SimpleGraph.modularQuotient_adj.mpr ⟨h12.1, x, hx, z, hz, h⟩)⟩
              exact hxz.reachable.trans (ihr z hz y hy)
          obtain ⟨q⟩ := hQc ia ib
          exact hlift q a hia b hib
      have hchild_le2 : ∀ i : I, ∃ T : ModularDecompTree (G.induce (P i)), T.depth ≤ 2 := by
        intro i
        have hC4i : IsEmpty (cycleGraph 4 ↪g G.induce (P i)) :=
          ⟨fun f ↦ hC4.false ((SimpleGraph.Embedding.induce (P i)).comp f)⟩
        have hClawi : IsEmpty (clawGraph3 ↪g G.induce (P i)) :=
          ⟨fun f ↦ hClaw.false ((SimpleGraph.Embedding.induce (P i)).comp f)⟩
        by_cases hci : (G.induce (P i)).Connected
        · exact hprime_depth2 hci (hseries.2 i) hC4i hClawi
        · have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨j, hij⟩ := exists_ne i
          obtain ⟨u, hu⟩ := hP.nonempty j
          have hu_adj : ∀ m ∈ P i, G.Adj u m := fun m hm ↦
            (hP.modularQuotient_adj_iff_forall hij).mp (by rw [hseries.1]; exact hij) u hu m hm
          let H := G.induce (P i)
          let C := H.ConnectedComponent
          let _ : Fintype C := Fintype.ofFinite C
          let J : Type := Fin (Fintype.card C)
          let eJ : J ≃ C := (Fintype.equivFin C).symm
          let Q : J → Set (P i) := fun k ↦ (eJ k).supp
          have hQ0 : H.IsModularPartition (fun c : C ↦ c.supp) :=
            SimpleGraph.isModularPartition_connectedComponent H
          have hQ : H.IsModularPartition Q :=
            ⟨fun k ↦ hQ0.nonempty (eJ k), fun a b hab ↦ hQ0.disjoint (eJ.injective.ne hab),
              by ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q]
                 exact ⟨eJ.symm (H.connectedComponentMk x), by simp⟩,
              fun k ↦ hQ0.isModule (eJ k)⟩
          have hJ2 : 2 ≤ Fintype.card J := by
            obtain ⟨a, b, hnr⟩ : ∃ a b : P i, ¬ H.Reachable a b := by
              by_contra hall; push Not at hall
              have : Nonempty (P i) := let ⟨x, hx⟩ := hP.nonempty i; ⟨⟨x, hx⟩⟩
              exact hci ⟨hall⟩
            have hne_c : H.connectedComponentMk a ≠ H.connectedComponentMk b :=
              fun heq ↦ hnr (ConnectedComponent.exact heq)
            have hlt : 1 < Fintype.card C := Fintype.one_lt_card_iff.mpr ⟨_, _, hne_c⟩
            simpa [J] using Nat.succ_le_of_lt hlt
          have hQ_bot : H.modularQuotient Q = ⊥ := by
            ext k1 k2
            simp only [SimpleGraph.modularQuotient_adj, SimpleGraph.bot_adj, iff_false, not_and,
              not_exists]
            intro hne x hx y hy hxy
            have heq_c : eJ k1 = eJ k2 := by
              have h1 : H.connectedComponentMk x = eJ k1 := hx
              have h2 : H.connectedComponentMk y = eJ k2 := hy
              rw [← h1, ← h2]
              exact ConnectedComponent.sound hxy.reachable
            exact hne (eJ.injective heq_c)
          have hQ_conn : ∀ k : J, (H.induce (Q k)).Connected := fun k ↦
            connected_induce_supp H (eJ k)
          have hQ_clq : ∀ k : J, (H.induce (Q k)).IsClique (Set.univ : Set (Q k)) := by
            intro k a _ b _ hab
            by_contra hnab
            have hntJ : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
            obtain ⟨k', hkk'⟩ := exists_ne k
            obtain ⟨c, hc⟩ := hQ.nonempty k'
            have hnac : ¬ G.Adj a.1.1 c.1 := fun h ↦ by
              have : eJ k = eJ k' := by
                have h1 : H.connectedComponentMk a.1 = eJ k := a.2
                have h2 : H.connectedComponentMk c = eJ k' := hc
                rw [← h1, ← h2]
                exact ConnectedComponent.sound (show H.Adj a.1 c from h).reachable
              exact hkk' (eJ.injective this).symm
            have hnbc : ¬ G.Adj b.1.1 c.1 := fun h ↦ by
              have : eJ k = eJ k' := by
                have h1 : H.connectedComponentMk b.1 = eJ k := b.2
                have h2 : H.connectedComponentMk c = eJ k' := hc
                rw [← h1, ← h2]
                exact ConnectedComponent.sound (show H.Adj b.1 c from h).reachable
              exact hkk' (eJ.injective this).symm
            have ha_nec : a.1.1 ≠ c.1 := fun h ↦
              Set.disjoint_left.mp (hQ.disjoint hkk'.symm) a.2 (Subtype.ext h ▸ hc)
            have hb_nec : b.1.1 ≠ c.1 := fun h ↦
              Set.disjoint_left.mp (hQ.disjoint hkk'.symm) b.2 (Subtype.ext h ▸ hc)
            exact hClaw.false (clawEmbeddingOf (hu_adj a.1.1 a.1.2) (hu_adj b.1.1 b.1.2)
              (hu_adj c.1 c.2) hnab hnac hnbc
              (fun h ↦ hab (Subtype.ext (Subtype.ext h))) ha_nec hb_nec)
          have hch : ∀ k : J, ∃ T : ModularDecompTree (H.induce (Q k)), T.depth ≤ 1 :=
            fun k ↦ exists_mdt_clique_depth_le_one (hQ_clq k)
          choose ch hch_le using hch
          refine ⟨ModularDecompTree.node (G.induce (P i)) .parallel J Q hJ2 hQ ⟨hQ_bot, hQ_conn⟩ ch,
            ?_⟩
          simp only [ModularDecompTree.depth]
          have hsup : Finset.univ.sup (fun k : J ↦ (ch k).depth) ≤ 1 :=
            Finset.sup_le fun k _ ↦ hch_le k
          omega
      choose ch hch_le using hchild_le2
      refine ⟨ModularDecompTree.node G .series I P h2 hP hseries ch, ?_⟩
      simp only [ModularDecompTree.depth]
      have hsup : Finset.univ.sup (fun i : I ↦ (ch i).depth) ≤ 2 :=
        Finset.sup_le fun i _ ↦ hch_le i
      omega

/-- **Theorem `\ref{structural}`** (`main.tex:1022-1048`): every finite unit interval graph admits
a canonical modular decomposition tree of depth at most `4`. -/
theorem exists_modularDecompTree_depth_le_four {V : Type} [Finite V] {G : SimpleGraph V}
    (hUIG : IsUnitIntervalGraph G) :
    ∃ T : ModularDecompTree G, T.depth ≤ 4 := by
  classical
  by_cases hconn : G.Connected
  · obtain ⟨T, hT⟩ := exists_mdt_connected_uig_depth_le_three hconn hUIG
    exact ⟨T, by omega⟩
  · by_cases hsub : Subsingleton V
    · exact ⟨ModularDecompTree.leaf G hsub, Nat.zero_le 4⟩
    · let _ : Fintype V := Fintype.ofFinite V
      let C := G.ConnectedComponent
      let _ : Fintype C := Fintype.ofFinite C
      let I : Type := Fin (Fintype.card C)
      let eI : I ≃ C := (Fintype.equivFin C).symm
      let P : I → Set V := fun k ↦ (eI k).supp
      have hP0 := SimpleGraph.isModularPartition_connectedComponent G
      have hP : G.IsModularPartition P :=
        ⟨fun k ↦ hP0.nonempty (eI k), fun a b hab ↦ hP0.disjoint (eI.injective.ne hab),
          by ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P]
             exact ⟨eI.symm (G.connectedComponentMk x), by simp⟩,
          fun k ↦ hP0.isModule (eI k)⟩
      have h2 : 2 ≤ Fintype.card I := by
        obtain ⟨a, b, hnr⟩ : ∃ a b : V, ¬ G.Reachable a b := by
          by_contra hall; push Not at hall
          have : Nonempty V := (not_subsingleton_iff_nontrivial.mp hsub).to_nonempty
          exact hconn ⟨hall⟩
        have hne_c : G.connectedComponentMk a ≠ G.connectedComponentMk b :=
          fun heq ↦ hnr (ConnectedComponent.exact heq)
        have hlt : 1 < Fintype.card C := Fintype.one_lt_card_iff.mpr ⟨_, _, hne_c⟩
        simpa [I] using Nat.succ_le_of_lt hlt
      have hbot : G.modularQuotient P = ⊥ := by
        ext k1 k2
        simp only [SimpleGraph.modularQuotient_adj, SimpleGraph.bot_adj, iff_false, not_and,
          not_exists]
        intro hne x hx y hy hxy
        have heq_c : eI k1 = eI k2 := by
          have h1 : G.connectedComponentMk x = eI k1 := hx
          have h2 : G.connectedComponentMk y = eI k2 := hy
          rw [← h1, ← h2]; exact ConnectedComponent.sound hxy.reachable
        exact hne (eI.injective heq_c)
      have hconn_i : ∀ k : I, (G.induce (P k)).Connected := fun k ↦
        connected_induce_supp G (eI k)
      have hUIG_i : ∀ k : I, IsUnitIntervalGraph (G.induce (P k)) := fun k ↦ by
        obtain ⟨p, hp⟩ := isIndifferenceGraph_iff.mp
          (isUnitIntervalGraph_iff_isIndifferenceGraph.mp hUIG)
        exact isUnitIntervalGraph_iff_isIndifferenceGraph.mpr
          (isIndifferenceGraph_iff.mpr
            ⟨fun x ↦ p x.1, fun a b hab ↦ hp a.1 b.1 (Subtype.coe_ne_coe.mpr hab)⟩)
      have hch : ∀ k : I, ∃ T : ModularDecompTree (G.induce (P k)), T.depth ≤ 3 :=
        fun k ↦ exists_mdt_connected_uig_depth_le_three (hconn_i k) (hUIG_i k)
      choose ch hch_le using hch
      refine ⟨ModularDecompTree.node G .parallel I P h2 hP ⟨hbot, hconn_i⟩ ch, ?_⟩
      simp only [ModularDecompTree.depth]
      have hsup : Finset.univ.sup (fun k : I ↦ (ch k).depth) ≤ 3 :=
        Finset.sup_le fun k _ ↦ hch_le k
      omega

/-- Tightness witness for **Theorem `\ref{structural}`** (`main.tex:1045`, Figure 9): the 6-vertex
UIG `K₁ ⊕ (K₁.join (K₂ ⊕ K₂))` (realizer `![0, 0, 1, 2, 2, 5]`) has canonical MDT depth `= 4`
(`Parallel → Series → Parallel → Series → Leaf`). -/
theorem witness_uig_mdt_depth_four :
    ∃ (G : SimpleGraph (Fin 6)) (T : ModularDecompTree G),
      IsUnitIntervalGraph G ∧ T.depth = 4 := by
  let pos : Fin 6 → ℝ := ![0, 0, 1, 2, 2, 5]
  let G : SimpleGraph (Fin 6) :=
    { Adj := fun u v ↦ u ≠ v ∧ |pos u - pos v| ≤ 1
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [abs_sub_comm]; exact h⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hUIG : IsUnitIntervalGraph G := isUnitIntervalGraph_iff_isIndifferenceGraph.mpr
    (isIndifferenceGraph_iff.mpr ⟨pos, fun _ _ huv ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨huv, h⟩⟩⟩)
  have hG_adj : ∀ u v : Fin 6, G.Adj u v ↔
      u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (2 ≤ u.val ∧ u.val ≤ 4 ∧ 2 ≤ v.val ∧ v.val ≤ 4)) := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [G, pos] <;> norm_num
  let P1 : Fin 2 → Set (Fin 6) := fun | 0 => {v | v.val ≤ 4} | 1 => {5}
  have hP1 : G.IsModularPartition P1 := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact ⟨0, by decide⟩
      · exact ⟨5, rfl⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by simp [P1] at hx1 hx2; omega
      · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by simp [P1] at hx1 hx2; omega
      · exact (hij rfl).elim
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      fin_cases x
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, rfl⟩
    · fin_cases i
      · intro x hx u v hu hv
        have hx5 : x = 5 := by simp [P1] at hx; omega
        subst hx5
        simp only [hG_adj]; simp [P1] at hu hv; omega
      · exact SimpleGraph.isModule_singleton G 5
  have hQ1 : G.modularQuotient P1 = ⊥ := by
    ext i j
    simp only [SimpleGraph.modularQuotient_adj, SimpleGraph.bot_adj, iff_false, not_and,
      not_exists]
    intro hne x hx y hy hxy
    fin_cases i <;> fin_cases j
    · exact hne rfl
    · rw [hG_adj] at hxy; simp [P1] at hx hy; omega
    · rw [hG_adj] at hxy; simp [P1] at hx hy; omega
    · exact hne rfl
  have hC1_conn : ∀ i : Fin 2, (G.induce (P1 i)).Connected := by
    intro i; fin_cases i
    · refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨2, by decide⟩⟩⟩
      have hto : ∀ x : P1 0, (G.induce (P1 0)).Reachable ⟨2, by decide⟩ x := fun ⟨x, hx⟩ ↦ by
        by_cases hx2 : x = 2
        · subst hx2; exact Reachable.rfl
        · exact Adj.reachable ((hG_adj 2 x).mpr (by simp [P1] at hx; omega))
      exact (hto a).symm.trans (hto b)
    · exact ⟨fun a b ↦ by rw [Subsingleton.elim a b]⟩
  let G0 := G.induce (P1 0)
  let P2 : Fin 2 → Set (P1 0) := fun | 0 => {⟨2, by decide⟩} | 1 => {x | x.1 ≠ 2}
  have hP2 : G0.IsModularPartition P2 := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact ⟨⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨0, by decide⟩, by decide⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact Set.disjoint_left.mpr fun x h1 h2 ↦ h2 (congrArg Subtype.val h1)
      · exact Set.disjoint_left.mpr fun x h1 h2 ↦ h1 (congrArg Subtype.val h2)
      · exact (hij rfl).elim
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x.1 = 2
      · exact ⟨0, Subtype.ext hx⟩
      · exact ⟨1, hx⟩
    · fin_cases i
      · exact SimpleGraph.isModule_singleton G0 _
      · intro x hx u v hu hv
        have hx2 : x.1 = 2 := by simpa [P2] using hx
        have hu1 : u.1.val ≤ 4 := u.2
        have hu2 : u.1 ≠ 2 := hu
        have hv1 : v.1.val ≤ 4 := v.2
        have hv2 : v.1 ≠ 2 := hv
        have hxu : G0.Adj x u := (hG_adj x.1 u.1).mpr (by
          refine ⟨fun e ↦ hu2 (e.symm.trans hx2), ?_⟩
          have hxval : x.1.val = 2 := congrArg Fin.val hx2
          by_cases hle : u.1.val ≤ 2
          · exact Or.inl ⟨by omega, hle⟩
          · exact Or.inr ⟨by omega, by omega, by omega, hu1⟩)
        have hxv : G0.Adj x v := (hG_adj x.1 v.1).mpr (by
          refine ⟨fun e ↦ hv2 (e.symm.trans hx2), ?_⟩
          have hxval : x.1.val = 2 := congrArg Fin.val hx2
          by_cases hle : v.1.val ≤ 2
          · exact Or.inl ⟨by omega, hle⟩
          · exact Or.inr ⟨by omega, by omega, by omega, hv1⟩)
        exact iff_of_true hxu hxv
  have hQ2 : G0.modularQuotient P2 = ⊤ := by
    ext i j
    rw [SimpleGraph.modularQuotient_adj, SimpleGraph.top_adj]
    fin_cases i <;> fin_cases j
    · simp
    · refine iff_of_true ⟨by decide, ⟨2, by decide⟩, rfl, ⟨0, by decide⟩, by decide,
        (hG_adj 2 0).mpr (by decide)⟩ (by decide)
    · refine iff_of_true ⟨by decide, ⟨0, by decide⟩, by decide, ⟨2, by decide⟩, rfl,
        (hG_adj 0 2).mpr (by decide)⟩ (by decide)
    · simp
  have hC2_cc : ∀ i : Fin 2, (G0.induce (P2 i))ᶜ.Connected := by
    intro i; fin_cases i
    · exact ⟨fun a b ↦ by rw [Subsingleton.elim a b]⟩
    · let a0 : P2 1 := ⟨⟨0, by decide⟩, by decide⟩
      let a3 : P2 1 := ⟨⟨3, by decide⟩, by decide⟩
      refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨a0⟩⟩
      have h03 : (G0.induce (P2 1))ᶜ.Adj a0 a3 :=
        ⟨by decide, fun h ↦ by have := (hG_adj 0 3).mp h; omega⟩
      have hto : ∀ x : P2 1, (G0.induce (P2 1))ᶜ.Reachable a0 x := fun x ↦ by
        have hx1 : x.1.1.val ≤ 4 := x.1.2
        have hx2 : x.1.1 ≠ 2 := x.2
        have hx2v : x.1.1.val ≠ 2 := fun h ↦ hx2 (Fin.ext h)
        by_cases hle : x.1.1.val ≤ 1
        · have hx3 : (G0.induce (P2 1))ᶜ.Adj x a3 :=
            ⟨fun e ↦ by have := congrArg (fun t : P2 1 ↦ t.1.1.val) e; dsimp [a3] at this; omega,
             fun h ↦ by have := (hG_adj x.1.1 3).mp h; omega⟩
          exact h03.reachable.trans hx3.symm.reachable
        · have h0x : (G0.induce (P2 1))ᶜ.Adj a0 x :=
            ⟨fun e ↦ by have := congrArg (fun t : P2 1 ↦ t.1.1.val) e; dsimp [a0] at this; omega,
             fun h ↦ by have := (hG_adj 0 x.1.1).mp h; omega⟩
          exact h0x.reachable
      exact (hto a).symm.trans (hto b)
  let G1 := G0.induce (P2 1)
  let P3 : Fin 2 → Set (P2 1) := fun | 0 => {x | x.1.1.val ≤ 1} | 1 => {x | 3 ≤ x.1.1.val}
  have hP3 : G1.IsModularPartition P3 := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact ⟨⟨⟨0, by decide⟩, by decide⟩, by decide⟩
      · exact ⟨⟨⟨3, by decide⟩, by decide⟩, by decide⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by simp [P3] at h1 h2; omega
      · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by simp [P3] at h1 h2; omega
      · exact (hij rfl).elim
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx1 : x.1.1.val ≤ 4 := x.1.2
      have hx2 : x.1.1 ≠ 2 := x.2
      by_cases hle : x.1.1.val ≤ 1
      · exact ⟨0, hle⟩
      · exact ⟨1, by
          change 3 ≤ x.1.1.val; have : x.1.1.val ≠ 2 := fun h ↦ hx2 (Fin.ext h); omega⟩
    · fin_cases i
      · intro x hx u v hu hv
        have hx' : ¬ x.1.1.val ≤ 1 := hx
        have hu' : u.1.1.val ≤ 1 := hu
        have hv' : v.1.1.val ≤ 1 := hv
        have hx1 : x.1.1.val ≤ 4 := x.1.2
        have hx2v : x.1.1.val ≠ 2 := fun h ↦ x.2 (Fin.ext h)
        have hxu : ¬ G1.Adj x u := fun h ↦ by have := (hG_adj x.1.1 u.1.1).mp h; omega
        have hxv : ¬ G1.Adj x v := fun h ↦ by have := (hG_adj x.1.1 v.1.1).mp h; omega
        exact iff_of_false hxu hxv
      · intro x hx u v hu hv
        have hx' : ¬ 3 ≤ x.1.1.val := hx
        have hu' : 3 ≤ u.1.1.val := hu
        have hv' : 3 ≤ v.1.1.val := hv
        have hx1 : x.1.1.val ≤ 4 := x.1.2
        have hx2v : x.1.1.val ≠ 2 := fun h ↦ x.2 (Fin.ext h)
        have hxu : ¬ G1.Adj x u := fun h ↦ by have := (hG_adj x.1.1 u.1.1).mp h; omega
        have hxv : ¬ G1.Adj x v := fun h ↦ by have := (hG_adj x.1.1 v.1.1).mp h; omega
        exact iff_of_false hxu hxv
  have hQ3 : G1.modularQuotient P3 = ⊥ := by
    ext i j
    simp only [SimpleGraph.modularQuotient_adj, SimpleGraph.bot_adj, iff_false, not_and,
      not_exists]
    intro hne x hx y hy hxy
    fin_cases i <;> fin_cases j
    · exact hne rfl
    · have hx' : x.1.1.val ≤ 1 := hx
      have hy' : 3 ≤ y.1.1.val := hy
      have := (hG_adj x.1.1 y.1.1).mp hxy
      omega
    · have hx' : 3 ≤ x.1.1.val := hx
      have hy' : y.1.1.val ≤ 1 := hy
      have := (hG_adj x.1.1 y.1.1).mp hxy
      omega
    · exact hne rfl
  have hC3_conn : ∀ i : Fin 2, (G1.induce (P3 i)).Connected := by
    intro i; fin_cases i
    · refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨⟨⟨0, by decide⟩, by decide⟩,
      by decide⟩⟩⟩
      by_cases hab : a = b
      · rw [hab]
      · exact Adj.reachable ((hG_adj a.1.1.1 b.1.1.1).mpr (by
          have ha : a.1.1.1.val ≤ 1 := a.2
          have hb : b.1.1.1.val ≤ 1 := b.2
          exact ⟨fun e ↦ hab (Subtype.ext (Subtype.ext (Subtype.ext e))), Or.inl ⟨by omega,
            by omega⟩⟩))
    · refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨⟨⟨3, by decide⟩, by decide⟩,
      by decide⟩⟩⟩
      by_cases hab : a = b
      · rw [hab]
      · exact Adj.reachable ((hG_adj a.1.1.1 b.1.1.1).mpr (by
          have ha : 3 ≤ a.1.1.1.val := a.2
          have hb : 3 ≤ b.1.1.1.val := b.2
          have ha1 : a.1.1.1.val ≤ 4 := a.1.1.2
          have hb1 : b.1.1.1.val ≤ 4 := b.1.1.2
          exact ⟨fun e ↦ hab (Subtype.ext (Subtype.ext (Subtype.ext e))),
            Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩))
  have hcl_k2 : ∀ i : Fin 2, (G1.induce (P3 i)).IsClique (Set.univ : Set (P3 i)) ∧
      ¬ Subsingleton (P3 i) := by
    intro i; fin_cases i
    · refine ⟨fun a _ b _ hab ↦ (hG_adj a.1.1.1 b.1.1.1).mpr ?_, fun hsub ↦ ?_⟩
      · have ha : a.1.1.1.val ≤ 1 := a.2
        have hb : b.1.1.1.val ≤ 1 := b.2
        exact ⟨fun e ↦ hab (Subtype.ext (Subtype.ext (Subtype.ext e))), Or.inl ⟨by omega, by omega⟩⟩
      · have := hsub.elim (⟨⟨⟨0, by decide⟩, by decide⟩, by decide⟩ : P3 0)
          ⟨⟨⟨1, by decide⟩, by decide⟩, by decide⟩
        exact absurd (congrArg (fun t : P3 0 ↦ t.1.1.1) this) (by decide)
    · refine ⟨fun a _ b _ hab ↦ (hG_adj a.1.1.1 b.1.1.1).mpr ?_, fun hsub ↦ ?_⟩
      · have ha : 3 ≤ a.1.1.1.val := a.2
        have hb : 3 ≤ b.1.1.1.val := b.2
        have ha1 : a.1.1.1.val ≤ 4 := a.1.1.2
        have hb1 : b.1.1.1.val ≤ 4 := b.1.1.2
        exact ⟨fun e ↦ hab (Subtype.ext (Subtype.ext (Subtype.ext e))),
          Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩
      · have := hsub.elim (⟨⟨⟨3, by decide⟩, by decide⟩, by decide⟩ : P3 1)
          ⟨⟨⟨4, by decide⟩, by decide⟩, by decide⟩
        exact absurd (congrArg (fun t : P3 1 ↦ t.1.1.1) this) (by decide)
  have hT3 : ∀ i : Fin 2, ∃ T : ModularDecompTree (G1.induce (P3 i)), T.depth = 1 := by
    intro i
    obtain ⟨hcl, hnsub⟩ := hcl_k2 i
    let _ : Fintype (P3 i) := Fintype.ofFinite (P3 i)
    have h2 : 2 ≤ Fintype.card (P3 i) :=
      Fintype.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hnsub)
    let Pk : P3 i → Set (P3 i) := fun v ↦ {v}
    have hPk : (G1.induce (P3 i)).IsModularPartition Pk :=
      ⟨fun v ↦ ⟨v, rfl⟩, fun u v huv ↦ Set.disjoint_singleton.mpr huv,
        by ext x; simp [Pk], fun v ↦ SimpleGraph.isModule_singleton (G1.induce (P3 i)) v⟩
    have hQk : (G1.induce (P3 i)).modularQuotient Pk = ⊤ := by
      ext u v; rw [SimpleGraph.modularQuotient_adj, SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, u, rfl, v, rfl,
        hcl (Set.mem_univ u) (Set.mem_univ v) huv⟩⟩
    refine ⟨ModularDecompTree.node (G1.induce (P3 i)) .series (P3 i) Pk h2 hPk
      ⟨hQk, fun v ↦ ⟨fun a b ↦ by rw [Subsingleton.elim a b]⟩⟩
      (fun v ↦ ModularDecompTree.leaf _ (by infer_instance)), ?_⟩
    simp [ModularDecompTree.depth]
  obtain ⟨Tk0, hTk0⟩ := hT3 0
  obtain ⟨Tk1, hTk1⟩ := hT3 1
  let ch3 : ∀ i : Fin 2, ModularDecompTree (G1.induce (P3 i)) := fun
    | ⟨0, _⟩ => Tk0
    | ⟨1, _⟩ => Tk1
  let T3 : ModularDecompTree G1 :=
    ModularDecompTree.node G1 .parallel (Fin 2) P3 (by decide) hP3 ⟨hQ3, hC3_conn⟩ ch3
  have hT3_d : T3.depth = 2 := by
    simp only [T3, ModularDecompTree.depth]
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ (ch3 i).depth) = 1 := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ ↦ ?_
        fin_cases i
        · exact le_of_eq hTk0
        · exact le_of_eq hTk1
      · exact hTk0.symm.le.trans
          (Finset.le_sup (f := fun i : Fin 2 ↦ (ch3 i).depth) (Finset.mem_univ (0 : Fin 2)))
    omega
  let ch2 : ∀ i : Fin 2, ModularDecompTree (G0.induce (P2 i)) := fun
    | ⟨0, _⟩ => ModularDecompTree.leaf _ (by infer_instance)
    | ⟨1, _⟩ => T3
  let T2 : ModularDecompTree G0 :=
    ModularDecompTree.node G0 .series (Fin 2) P2 (by decide) hP2 ⟨hQ2, hC2_cc⟩ ch2
  have hT2_d : T2.depth = 3 := by
    simp only [T2, ModularDecompTree.depth]
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ (ch2 i).depth) = 2 := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ ↦ ?_
        fin_cases i
        · simp [ch2, ModularDecompTree.depth]
        · exact le_of_eq hT3_d
      · exact hT3_d.symm.le.trans
          (Finset.le_sup (f := fun i : Fin 2 ↦ (ch2 i).depth) (Finset.mem_univ (1 : Fin 2)))
    omega
  let ch1 : ∀ i : Fin 2, ModularDecompTree (G.induce (P1 i)) := fun
    | ⟨0, _⟩ => T2
    | ⟨1, _⟩ => ModularDecompTree.leaf _ (by infer_instance)
  let T1 : ModularDecompTree G :=
    ModularDecompTree.node G .parallel (Fin 2) P1 (by decide) hP1 ⟨hQ1, hC1_conn⟩ ch1
  have hT1_d : T1.depth = 4 := by
    simp only [T1, ModularDecompTree.depth]
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ (ch1 i).depth) = 3 := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ ↦ ?_
        fin_cases i
        · exact le_of_eq hT2_d
        · simp [ch1, ModularDecompTree.depth]
      · exact hT2_d.symm.le.trans
          (Finset.le_sup (f := fun i : Fin 2 ↦ (ch1 i).depth) (Finset.mem_univ (0 : Fin 2)))
    omega
  exact ⟨G, T1, hUIG, hT1_d⟩

end ModularStructureOfUIG

end Papers.arxiv_2605_02387
