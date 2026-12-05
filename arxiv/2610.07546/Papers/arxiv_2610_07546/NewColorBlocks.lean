module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacie Baumann, Mika Olufemi, Stafford
   Yerger, "Embedding equitable (s,p)-edge-colorings of $K_n$", arXiv:2610.07546,
   https://arxiv.org/abs/2610.07546. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07546.NewColorBipartite
public import Papers.arxiv_2610_07546.NewColorParity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle-Cover Block $G_4$ and $1$-Factor Block $G_5$

This module formalizes the colored multigraph building blocks $G_4$ (copies of Walecki
$(m - 1)$-cycles avoiding each $y_p \in \mathrm{ZMod}\,m$) and $G_5$ ($2t_1 + 1$ edge-disjoint
$1$-factors colored by old colors) on $\mathrm{ZMod}\,(2t_2 - 2t_1)$ in Subsection 3.3 of Stacie
Baumann, Mika Olufemi, and Stafford Yerger, *"Embedding equitable $(s,p)$-edge-colorings of
$K_n$"* (`arXiv:2610.07546v1`). All declarations in this module depend only on standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2610.07546».g4CycleFamily`, `Papers.«arxiv-2610.07546».G4Edge`,
  `Papers.«arxiv-2610.07546».g4Color`, `Papers.«arxiv-2610.07546».g4Graph`: Walecki $(m - 1)$-cycle
  copies block $G_4$, with exact pairwise multiplicity `g4Graph_edgeMultiplicity`, color degrees
  `g4Graph_colorDegree_inl` and `g4Graph_colorDegree_inr`, combined new-color identity
  `g2_add_g3_add_g4_colorDegree_inr`, and total degree `g4Graph_degree`.
* `Papers.«arxiv-2610.07546».g5FactorFamily`, `Papers.«arxiv-2610.07546».G5Edge`,
  `Papers.«arxiv-2610.07546».g5Color`, `Papers.«arxiv-2610.07546».g5Graph`: selected $1$-factors
  block $G_5$, with multiplicity bound `g5Graph_edgeMultiplicity_le`, color degrees
  `g5Graph_colorDegree_inl` and `g5Graph_colorDegree_inr`, and total degree `g5Graph_degree`.

## Source correspondence

Corresponds to `Paper-Arxiv.tex` Subsection 3.3 steps (iv) and (v)
in both parity cases (`L1455–1462` and `L1538–1542`).
-/

public section

open Set Function
open scoped Graph Sym2

namespace Papers.arxiv_2610_07546

/-! ### Indexed Simple-Graph Family Multigraph Helper -/

private def indexedSimpleGraph {V I : Type*} (H : I → SimpleGraph V) : Graph V (I × Sym2 V) where
  vertexSet := Set.univ
  edgeSet := {e | e.2 ∈ (H e.1).edgeSet}
  IsLink e x y := (H e.1).Adj x y ∧ e.2 = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ ⟨hadj, hs⟩ ↦ ⟨hadj.symm, hs.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases Sym2.eq_iff.mp (h₁.2.symm.trans h₂.2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl rfl, Or.inr rfl]
  edge_mem_iff_exists_isLink e := by
    rcases e with ⟨i, s⟩
    refine Sym2.inductionOn s fun x y ↦ ?_
    simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    exact ⟨fun h ↦ ⟨x, y, h, rfl⟩, fun ⟨u, v, hadj, hs⟩ ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hadj, hadj.symm]⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private instance instLooplessIndexedSimpleGraph {V I : Type*} (H : I → SimpleGraph V) :
    (indexedSimpleGraph H).Loopless where
  not_isLoopAt e x h := by
    rw [← Graph.isLink_self_iff] at h
    exact h.1.ne rfl

private theorem edgeMultiplicity_indexedSimpleGraph {V I : Type*} (H : I → SimpleGraph V)
    (x y : V) :
    (indexedSimpleGraph H).edgeMultiplicity x y = {i : I | (H i).Adj x y}.ncard := by
  rw [Graph.edgeMultiplicity_def]
  have hset : (indexedSimpleGraph H).linkEdgeSet x y =
      (fun i : I ↦ (i, s(x, y))) '' {i : I | (H i).Adj x y} := by
    ext ⟨i, s⟩
    simp only [Graph.mem_linkEdgeSet_iff, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
    exact ⟨fun ⟨hadj, hs⟩ ↦ ⟨i, hadj, rfl, hs.symm⟩,
      fun ⟨i', hadj, hi, hs⟩ ↦ by subst hi; exact ⟨hadj, hs.symm⟩⟩
  rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1)]

private theorem degree_fiber_indexedSimpleGraph {V I : Type*} [Finite I] [Finite V]
    (H : I → SimpleGraph V) (i : I) (x : V) :
    ((indexedSimpleGraph H).edgeColorSubgraph Prod.fst i).degree x =
      ((H i).neighborSet x).ncard := by
  have : Finite E(indexedSimpleGraph H) := Set.Finite.to_subtype (Set.toFinite _)
  let K := (indexedSimpleGraph H).edgeColorSubgraph Prod.fst i
  have hloop : K.loopSet x = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false, Graph.mem_loopSet]
    exact K.not_isLoopAt e x
  let f : (H i).neighborSet x → I × Sym2 V := fun y ↦ (i, s(x, y.1))
  have hinc : K.incidenceSet x = Set.range f := by
    ext ⟨i', s⟩
    simp only [K, Graph.incidenceSet_edgeColorSubgraph, Set.mem_inter_iff,
      Graph.mem_incidenceSet, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, f,
      Prod.mk.injEq]
    refine ⟨fun ⟨⟨y, hadj, hs⟩, hi⟩ ↦ ?_, fun ⟨⟨y, hy⟩, hi, hs⟩ ↦ ?_⟩
    · subst hi
      exact ⟨⟨y, hadj⟩, rfl, hs.symm⟩
    · subst hi
      exact ⟨⟨y, hy, hs.symm⟩, rfl⟩
  have hinj : Function.Injective f := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, _⟩ heq
    apply Subtype.ext
    have hs : s(x, y₁) = s(x, y₂) := (Prod.ext_iff.mp heq).2
    rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨_, hy₁x⟩
    · rfl
    · exact (hy₁.ne hy₁x.symm).elim
  rw [K.degree_eq_ncard_add_ncard_of_finite x, hloop, Set.ncard_empty, add_zero, hinc,
    Set.ncard_range_of_injective hinj, Nat.card_coe_set_eq]

private theorem degree_color_indexedSimpleGraph {V I γ : Type*} [Fintype I] [Finite V]
    [DecidableEq γ] (H : I → SimpleGraph V) (c : I → γ) (k : γ) (x : V) :
    ((indexedSimpleGraph H).edgeColorSubgraph (fun e ↦ c e.1) k).degree x =
      ∑ i : I, if c i = k then ((H i).neighborSet x).ncard else 0 := by
  have : Finite E(indexedSimpleGraph H) := Set.Finite.to_subtype (Set.toFinite _)
  let K := (indexedSimpleGraph H).edgeColorSubgraph (fun e ↦ c e.1) k
  rw [degree_eq_sum_edgeColorSubgraph K Prod.fst x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hci : c i = k
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hci).elim]
    have heq : K.edgeColorSubgraph Prod.fst i =
        (indexedSimpleGraph H).edgeColorSubgraph Prod.fst i := by
      apply Graph.ext (by simp [K]) fun e u v ↦ ?_
      simp only [K, Graph.edgeColorSubgraph_isLink]
      exact ⟨fun ⟨⟨hlink, _⟩, hi⟩ ↦ ⟨hlink, hi⟩,
        fun ⟨hlink, hi⟩ ↦ ⟨⟨hlink, by rw [hi, hci]⟩, hi⟩⟩
    rw [heq, degree_fiber_indexedSimpleGraph H i x]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hci h).elim]
    have heq : K.edgeColorSubgraph Prod.fst i = Graph.noEdge Set.univ (I × Sym2 V) := by
      apply Graph.ext (by simp [K]; rfl) fun e u v ↦ ?_
      simp only [K, Graph.edgeColorSubgraph_isLink, Graph.noEdge_isLink, iff_false]
      rintro ⟨⟨_, hc⟩, rfl⟩
      exact hci hc
    rw [heq, Graph.degree_noEdge]

/-! ### Block $G_4$: Walecki $(m - 1)$-Cycle Copies on $\mathrm{ZMod}\,m$ -/

/-- Selected Walecki $(m - 1)$-cycle family on `ZMod m` for $m \ge 4$ (`⊥` when $m < 4$). -/
noncomputable def g4CycleFamily (m : ℕ) : ZMod m → SimpleGraph (ZMod m) :=
  if hm : 4 ≤ m then
    have : NeZero m := ⟨by omega⟩
    Classical.choose
      (SimpleGraph.exists_doubleComplete_cycleDecomposition (V := ZMod m)
        (by rw [ZMod.card]; exact hm))
  else fun _ ↦ ⊥

/-- Unfolding characterization of `g4CycleFamily`. -/
theorem g4CycleFamily_def (m : ℕ) :
    g4CycleFamily m =
      if hm : 4 ≤ m then
        have : NeZero m := ⟨by omega⟩
        Classical.choose
          (SimpleGraph.exists_doubleComplete_cycleDecomposition (V := ZMod m)
            (by rw [ZMod.card]; exact hm))
      else fun _ ↦ ⊥ := by
  rfl

/-- Defining cycle-decomposition properties of `g4CycleFamily m` whenever $4 \le m$. -/
theorem g4CycleFamily_spec {m : ℕ} (hm : 4 ≤ m) :
    (∀ p : ZMod m, ∃ (u : ZMod m) (w : (g4CycleFamily m p).Walk u u),
      w.IsCycle ∧ w.length = m - 1 ∧
      (∀ q, q ∈ w.support ↔ q ≠ p) ∧
      ∀ x y, (g4CycleFamily m p).Adj x y ↔ s(x, y) ∈ w.edges) ∧
    (∀ p : ZMod m, (g4CycleFamily m p).neighborSet p = ∅) ∧
    (∀ p q : ZMod m, q ≠ p → ((g4CycleFamily m p).neighborSet q).encard = 2) ∧
    (∀ ⦃u v : ZMod m⦄, u ≠ v → {p : ZMod m | (g4CycleFamily m p).Adj u v}.ncard = 2) := by
  have : NeZero m := ⟨by omega⟩
  have hdef : g4CycleFamily m =
      Classical.choose
        (SimpleGraph.exists_doubleComplete_cycleDecomposition (V := ZMod m)
          (by rw [ZMod.card]; exact hm)) := by
    rw [g4CycleFamily_def]; split_ifs; rfl
  have hspec := Classical.choose_spec
    (SimpleGraph.exists_doubleComplete_cycleDecomposition (V := ZMod m)
      (by rw [ZMod.card]; exact hm))
  rw [← hdef, ZMod.card] at hspec
  exact hspec

/-- Edge index type for block $G_4$ on `ZMod (2 * t₂ - 2 * t₁)`. -/
abbrev G4Edge (t₁ t₂ b : ℕ) : Type :=
  (ZMod (2 * t₂ - 2 * t₁) × Fin (g4CycleCopies t₁ t₂ b)) × Sym2 (ZMod (2 * t₂ - 2 * t₁))

/-- Edge-coloring map of block $G_4$, assigning new color `.inr p` to every copy of the
$p$-avoiding $(m - 1)$-cycle. -/
def g4Color (t₁ t₂ b : ℕ) (e : G4Edge t₁ t₂ b) :
    Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁) :=
  .inr e.1.1

/-- Unfolding characterization of `g4Color`. -/
theorem g4Color_def (t₁ t₂ b : ℕ) :
    g4Color t₁ t₂ b = fun e : G4Edge t₁ t₂ b ↦
      (.inr e.1.1 : Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁)) := by
  rfl

/-- Evaluation of `g4Color` on an edge of $G_4$. -/
@[simp, grind =]
theorem g4Color_apply (t₁ t₂ b : ℕ) (e : G4Edge t₁ t₂ b) :
    g4Color t₁ t₂ b e = .inr e.1.1 := by
  rfl

/-- Multigraph block $G_4$ on `ZMod (2 * t₂ - 2 * t₁)` consisting of `g4CycleCopies t₁ t₂ b`
copies of each Walecki $(m - 1)$-cycle `g4CycleFamily m p` colored `.inr p`. -/
noncomputable def g4Graph (t₁ t₂ b : ℕ) :
    Graph (ZMod (2 * t₂ - 2 * t₁)) (G4Edge t₁ t₂ b) :=
  indexedSimpleGraph (fun idx : ZMod (2 * t₂ - 2 * t₁) × Fin (g4CycleCopies t₁ t₂ b) ↦
    g4CycleFamily (2 * t₂ - 2 * t₁) idx.1)

/-- Unfolding characterization of `g4Graph` vertex set. -/
theorem g4Graph_def (t₁ t₂ b : ℕ) : V(g4Graph t₁ t₂ b) = Set.univ := by
  rfl

/-- Vertex set of `g4Graph`. -/
@[simp, grind =]
theorem g4Graph_vertexSet (t₁ t₂ b : ℕ) : V(g4Graph t₁ t₂ b) = Set.univ := by
  rfl

/-- Block $G_4$ is loopless. -/
instance instLooplessG4Graph (t₁ t₂ b : ℕ) : (g4Graph t₁ t₂ b).Loopless :=
  instLooplessIndexedSimpleGraph _

/-- Loop set of `g4Graph` is empty at every vertex. -/
theorem g4Graph_loopSet (t₁ t₂ b : ℕ) (q : ZMod (2 * t₂ - 2 * t₁)) :
    (g4Graph t₁ t₂ b).loopSet q = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false, Graph.mem_loopSet]
  exact (g4Graph t₁ t₂ b).not_isLoopAt e q

/-- Finite edge-set instance for `g4Graph` when `NeZero (2 * t₂ - 2 * t₁)`. -/
instance instFiniteEdgeSetG4Graph (t₁ t₂ b : ℕ) [NeZero (2 * t₂ - 2 * t₁)] :
    Finite E(g4Graph t₁ t₂ b) :=
  Set.Finite.to_subtype (Set.toFinite _)

/-- Pairwise edge multiplicity of block $G_4$: every pair $q_1 \ne q_2$ in `ZMod m` has
exact multiplicity `2 * g4CycleCopies t₁ t₂ b`. -/
theorem g4Graph_edgeMultiplicity {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    {q₁ q₂ : ZMod (2 * t₂ - 2 * t₁)} (hq : q₁ ≠ q₂) :
    (g4Graph t₁ t₂ b).edgeMultiplicity q₁ q₂ = 2 * g4CycleCopies t₁ t₂ b := by
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  have hcard2 := (g4CycleFamily_spec hm).2.2.2 hq
  change (indexedSimpleGraph _).edgeMultiplicity q₁ q₂ = _
  rw [edgeMultiplicity_indexedSimpleGraph]
  have hprod : {idx : ZMod (2 * t₂ - 2 * t₁) × Fin (g4CycleCopies t₁ t₂ b) |
      (g4CycleFamily (2 * t₂ - 2 * t₁) idx.1).Adj q₁ q₂} =
      {p : ZMod (2 * t₂ - 2 * t₁) |
        (g4CycleFamily (2 * t₂ - 2 * t₁) p).Adj q₁ q₂} ×ˢ Set.univ := by
    ext ⟨p, k⟩
    simp
  rw [hprod, Set.ncard_prod, hcard2, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Old colors `.inl c` have degree `0` everywhere in `g4Graph`. -/
theorem g4Graph_colorDegree_inl (t₁ t₂ b : ℕ) [NeZero (2 * t₂ - 2 * t₁)]
    (c : Fin (2 * t₁ + 1)) (q : ZMod (2 * t₂ - 2 * t₁)) :
    ((g4Graph t₁ t₂ b).edgeColorSubgraph (g4Color t₁ t₂ b) (.inl c)).degree q = 0 := by
  let H : ZMod (2 * t₂ - 2 * t₁) × Fin (g4CycleCopies t₁ t₂ b) →
      SimpleGraph (ZMod (2 * t₂ - 2 * t₁)) :=
    fun idx ↦ g4CycleFamily (2 * t₂ - 2 * t₁) idx.1
  let col : ZMod (2 * t₂ - 2 * t₁) × Fin (g4CycleCopies t₁ t₂ b) →
      Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁) := fun idx ↦ .inr idx.1
  change ((indexedSimpleGraph H).edgeColorSubgraph (fun e ↦ col e.1) (.inl c)).degree q = 0
  rw [degree_color_indexedSimpleGraph H col]
  simp [col]

/-- Color-`.inr p` degree of `q` in block $G_4$: `0` when `q = p`, and
`2 * g4CycleCopies t₁ t₂ b` when `q ≠ p`. -/
theorem g4Graph_colorDegree_inr {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (p q : ZMod (2 * t₂ - 2 * t₁)) :
    ((g4Graph t₁ t₂ b).edgeColorSubgraph (g4Color t₁ t₂ b) (.inr p)).degree q =
      if q = p then 0 else 2 * g4CycleCopies t₁ t₂ b := by
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  have hspec := g4CycleFamily_spec hm
  have hncard : ((g4CycleFamily (2 * t₂ - 2 * t₁) p).neighborSet q).ncard =
      if q = p then 0 else 2 := by
    split_ifs with hqp
    · subst hqp
      rw [hspec.2.1 q, Set.ncard_empty]
    · rw [Set.ncard_def, hspec.2.2.1 p q hqp]
      rfl
  let H : ZMod (2 * t₂ - 2 * t₁) × Fin (g4CycleCopies t₁ t₂ b) →
      SimpleGraph (ZMod (2 * t₂ - 2 * t₁)) :=
    fun idx ↦ g4CycleFamily (2 * t₂ - 2 * t₁) idx.1
  let col : ZMod (2 * t₂ - 2 * t₁) × Fin (g4CycleCopies t₁ t₂ b) →
      Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁) := fun idx ↦ .inr idx.1
  change ((indexedSimpleGraph H).edgeColorSubgraph (fun e ↦ col e.1) (.inr p)).degree q = _
  rw [degree_color_indexedSimpleGraph H col, Fintype.sum_prod_type]
  simp only [col, Sum.inr.injEq]
  rw [Finset.sum_eq_single p
    (fun p' _ hp' ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ (hp' h).elim)
    (fun hp ↦ (hp (Finset.mem_univ p)).elim)]
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, H,
    hncard]
  split_ifs <;> ring

/-- **Combined $G_2 + G_3 + G_4$ new-color degree identity**: for every $p, q \in \mathrm{ZMod}\,m$,
the sum of the color-`.inr p` degrees at $y_q$ across $G_2, G_3, G_4$ is `0` if `q = p` and
$b^2$ if `q ≠ p`. -/
theorem g2_add_g3_add_g4_colorDegree_inr {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂)
    (ht₂₁ : t₂ < 4 * t₁) (hb : 3 ≤ b) (hb_odd : Odd b) (p q : ZMod (2 * t₂ - 2 * t₁)) :
    ((g2Graph (2 * t₁ * b + 1) (2 * t₂ - 2 * t₁) b).edgeColorSubgraph
        (g2Color (2 * t₁ * b + 1) (2 * t₁ + 1) (2 * t₂ - 2 * t₁) b) (.inr p)).degree (.inr q) +
      ((g3Graph t₁ t₂ b).edgeColorSubgraph (g3Color t₁ t₂ b) (.inr p)).degree q +
      ((g4Graph t₁ t₂ b).edgeColorSubgraph (g4Color t₁ t₂ b) (.inr p)).degree q =
      if q = p then 0 else b ^ 2 := by
  rw [g2_add_g3_colorDegree_inr ht₁₂ ht₂₁ hb hb_odd p q,
    g4Graph_colorDegree_inr ht₁₂ ht₂₁ p q, two_mul_g4CycleCopies ht₁₂ ht₂₁ hb hb_odd]
  split_ifs with hqp ha
  · rfl
  · have hle := (even_case_arith ht₁₂ ht₂₁ hb hb_odd ha).2.2.1
    omega
  · have ha_odd : Odd (divQuotientA t₁ t₂ b) := Nat.not_even_iff_odd.mp ha
    have hle := (odd_case_arith ht₁₂ ht₂₁ hb hb_odd ha_odd).2.2.1
    omega

/-- Total degree of block $G_4$ at every vertex `q : ZMod m`:
`2 * g4CycleCopies t₁ t₂ b * (2 * t₂ - 2 * t₁ - 1)`. -/
theorem g4Graph_degree {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (q : ZMod (2 * t₂ - 2 * t₁)) :
    (g4Graph t₁ t₂ b).degree q = 2 * g4CycleCopies t₁ t₂ b * (2 * t₂ - 2 * t₁ - 1) := by
  classical
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  rw [degree_eq_sum_edgeColorSubgraph (g4Graph t₁ t₂ b) (fun e ↦ e.1.1) q]
  have hsub : ∀ p : ZMod (2 * t₂ - 2 * t₁),
      (g4Graph t₁ t₂ b).edgeColorSubgraph (fun e ↦ e.1.1) p =
        (g4Graph t₁ t₂ b).edgeColorSubgraph (g4Color t₁ t₂ b) (.inr p) := by
    intro p
    apply Graph.ext (by simp) fun e x y ↦ by simp [Graph.edgeColorSubgraph_isLink, g4Color_apply]
  simp_rw [hsub, g4Graph_colorDegree_inr ht₁₂ ht₂₁ _ q, eq_comm (a := q)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q)]
  simp only [↓reduceIte, zero_add]
  have hcongr : ∀ p ∈ Finset.univ.erase q,
      (if p = q then 0 else 2 * g4CycleCopies t₁ t₂ b) = 2 * g4CycleCopies t₁ t₂ b := by
    intro p hp
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hp)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, ZMod.card, mul_comm]

/-! ### Block $G_5$: Selected $1$-Factors on $\mathrm{ZMod}\,m$ Colored by Old Colors -/

/-- Selected family of $s_1 = 2t_1 + 1$ edge-disjoint $1$-factors on `ZMod (2 * t₂ - 2 * t₁)`
when $2t_1 < t_2 < 4t_1$ (`⊥` outside that parameter range). -/
noncomputable def g5FactorFamily (t₁ t₂ : ℕ) :
    Fin (2 * t₁ + 1) → SimpleGraph (ZMod (2 * t₂ - 2 * t₁)) :=
  if h : (2 * t₂ - 2 * t₁) % 2 = 0 ∧ 4 ≤ 2 * t₂ - 2 * t₁ ∧
      2 * t₁ + 1 ≤ 2 * t₂ - 2 * t₁ - 1 then
    have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
    let F := Classical.choose
      (SimpleGraph.exists_isKFactorization_top_of_even_card (V := ZMod (2 * t₂ - 2 * t₁))
        (by rw [ZMod.card, Nat.even_iff]; exact h.1))
    fun k ↦ F (Fin.castLE (by rw [ZMod.card]; exact h.2.2) k)
  else fun _ ↦ ⊥

/-- Unfolding characterization of `g5FactorFamily`. -/
theorem g5FactorFamily_def (t₁ t₂ : ℕ) :
    g5FactorFamily t₁ t₂ =
      if h : (2 * t₂ - 2 * t₁) % 2 = 0 ∧ 4 ≤ 2 * t₂ - 2 * t₁ ∧
          2 * t₁ + 1 ≤ 2 * t₂ - 2 * t₁ - 1 then
        have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
        let F := Classical.choose
          (SimpleGraph.exists_isKFactorization_top_of_even_card (V := ZMod (2 * t₂ - 2 * t₁))
            (by rw [ZMod.card, Nat.even_iff]; exact h.1))
        fun k ↦ F (Fin.castLE (by rw [ZMod.card]; exact h.2.2) k)
      else fun _ ↦ ⊥ := by
  rfl

/-- Defining $1$-factor and pairwise-disjointness properties of `g5FactorFamily` when
$2t_1 < t_2 < 4t_1$. -/
theorem g5FactorFamily_spec {t₁ t₂ : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁) :
    (∀ k : Fin (2 * t₁ + 1),
      (⊤ : SimpleGraph (ZMod (2 * t₂ - 2 * t₁))).IsKFactor (g5FactorFamily t₁ t₂ k) 1) ∧
    Pairwise (fun k₁ k₂ ↦ Disjoint (g5FactorFamily t₁ t₂ k₁) (g5FactorFamily t₁ t₂ k₂)) := by
  have hall := even_m_and_four_le ht₁₂ ht₂₁
  have hmod : (2 * t₂ - 2 * t₁) % 2 = 0 := Nat.even_iff.mp hall.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  have hdef : g5FactorFamily t₁ t₂ =
      let F := Classical.choose
        (SimpleGraph.exists_isKFactorization_top_of_even_card (V := ZMod (2 * t₂ - 2 * t₁))
          (by rw [ZMod.card]; exact hall.1))
      fun k ↦ F (Fin.castLE (by rw [ZMod.card]; exact hall.2.2) k) := by
    rw [g5FactorFamily_def, dite_eq_left_of_eq_true (eq_true ⟨hmod, hall.2⟩)]
  have hF := Classical.choose_spec
    (SimpleGraph.exists_isKFactorization_top_of_even_card (V := ZMod (2 * t₂ - 2 * t₁))
      (by rw [ZMod.card]; exact hall.1))
  rw [hdef]
  refine ⟨fun k ↦ hF.isKFactor _, fun k₁ k₂ hne ↦ hF.pairwise_disjoint ?_⟩
  exact (Fin.castLE_injective _).ne hne

/-- Edge index type for block $G_5$ on `ZMod (2 * t₂ - 2 * t₁)`. -/
abbrev G5Edge (t₁ t₂ : ℕ) : Type :=
  Fin (2 * t₁ + 1) × Sym2 (ZMod (2 * t₂ - 2 * t₁))

/-- Edge-coloring map of block $G_5$, assigning old color `.inl k` to the $k$-th $1$-factor. -/
def g5Color (t₁ t₂ : ℕ) (e : G5Edge t₁ t₂) :
    Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁) :=
  .inl e.1

/-- Unfolding characterization of `g5Color`. -/
theorem g5Color_def (t₁ t₂ : ℕ) :
    g5Color t₁ t₂ = fun e : G5Edge t₁ t₂ ↦
      (.inl e.1 : Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁)) := by
  rfl

/-- Evaluation of `g5Color` on an edge of $G_5$. -/
@[simp, grind =]
theorem g5Color_apply (t₁ t₂ : ℕ) (e : G5Edge t₁ t₂) :
    g5Color t₁ t₂ e = .inl e.1 := by
  rfl

/-- Multigraph block $G_5$ on `ZMod (2 * t₂ - 2 * t₁)` formed from the $2t_1 + 1$ selected
edge-disjoint $1$-factors colored by `.inl k`. -/
noncomputable def g5Graph (t₁ t₂ : ℕ) :
    Graph (ZMod (2 * t₂ - 2 * t₁)) (G5Edge t₁ t₂) :=
  indexedSimpleGraph (g5FactorFamily t₁ t₂)

/-- Unfolding characterization of `g5Graph` vertex set. -/
theorem g5Graph_def (t₁ t₂ : ℕ) : V(g5Graph t₁ t₂) = Set.univ := by
  rfl

/-- Vertex set of `g5Graph`. -/
@[simp, grind =]
theorem g5Graph_vertexSet (t₁ t₂ : ℕ) : V(g5Graph t₁ t₂) = Set.univ := by
  rfl

/-- Block $G_5$ is loopless. -/
instance instLooplessG5Graph (t₁ t₂ : ℕ) : (g5Graph t₁ t₂).Loopless :=
  instLooplessIndexedSimpleGraph _

/-- Loop set of `g5Graph` is empty at every vertex. -/
theorem g5Graph_loopSet (t₁ t₂ : ℕ) (q : ZMod (2 * t₂ - 2 * t₁)) :
    (g5Graph t₁ t₂).loopSet q = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false, Graph.mem_loopSet]
  exact (g5Graph t₁ t₂).not_isLoopAt e q

/-- Finite edge-set instance for `g5Graph` when `NeZero (2 * t₂ - 2 * t₁)`. -/
instance instFiniteEdgeSetG5Graph (t₁ t₂ : ℕ) [NeZero (2 * t₂ - 2 * t₁)] :
    Finite E(g5Graph t₁ t₂) :=
  Set.Finite.to_subtype (Set.toFinite _)

/-- Pairwise edge multiplicity upper bound for block $G_5$: at most `1` edge between any
$q_1, q_2 \in \mathrm{ZMod}\,m$. -/
theorem g5Graph_edgeMultiplicity_le {t₁ t₂ : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (q₁ q₂ : ZMod (2 * t₂ - 2 * t₁)) :
    (g5Graph t₁ t₂).edgeMultiplicity q₁ q₂ ≤ 1 := by
  have hdisj := (g5FactorFamily_spec ht₁₂ ht₂₁).2
  change (indexedSimpleGraph _).edgeMultiplicity q₁ q₂ ≤ 1
  rw [edgeMultiplicity_indexedSimpleGraph]
  by_cases hne : ({k : Fin (2 * t₁ + 1) | (g5FactorFamily t₁ t₂ k).Adj q₁ q₂}).Nonempty
  · obtain ⟨k₀, hk₀⟩ := hne
    have hsub : {k : Fin (2 * t₁ + 1) | (g5FactorFamily t₁ t₂ k).Adj q₁ q₂} ⊆ {k₀} := by
      intro k hk
      rw [Set.mem_singleton_iff]
      by_contra hkk₀
      exact (hdisj hkk₀).le_bot ⟨hk, hk₀⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    omega

/-- In block $G_5$, every vertex `q` has degree `1` in each old color `.inl k`. -/
theorem g5Graph_colorDegree_inl {t₁ t₂ : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (k : Fin (2 * t₁ + 1)) (q : ZMod (2 * t₂ - 2 * t₁)) :
    ((g5Graph t₁ t₂).edgeColorSubgraph (g5Color t₁ t₂) (.inl k)).degree q = 1 := by
  have hm := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  have hfac := (g5FactorFamily_spec ht₁₂ ht₂₁).1 k
  have hncard : ((g5FactorFamily t₁ t₂ k).neighborSet q).ncard = 1 := by
    rw [Set.ncard_def, hfac.encard_neighborSet q]
    rfl
  change ((indexedSimpleGraph _).edgeColorSubgraph (fun e : G5Edge t₁ t₂ ↦ (.inl e.1 :
    Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁))) (.inl k)).degree q = 1
  rw [degree_color_indexedSimpleGraph]
  simp only [Sum.inl.injEq]
  rw [Finset.sum_eq_single k
    (fun k' _ hk' ↦ ite_eq_right_iff.mpr fun h ↦ (hk' h).elim)
    (fun hk ↦ (hk (Finset.mem_univ k)).elim),
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hncard]

/-- New colors `.inr p` have degree `0` everywhere in `g5Graph`. -/
theorem g5Graph_colorDegree_inr (t₁ t₂ : ℕ) [NeZero (2 * t₂ - 2 * t₁)]
    (p : ZMod (2 * t₂ - 2 * t₁)) (q : ZMod (2 * t₂ - 2 * t₁)) :
    ((g5Graph t₁ t₂).edgeColorSubgraph (g5Color t₁ t₂) (.inr p)).degree q = 0 := by
  change ((indexedSimpleGraph _).edgeColorSubgraph (fun e : G5Edge t₁ t₂ ↦ (.inl e.1 :
    Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁))) (.inr p)).degree q = 0
  rw [degree_color_indexedSimpleGraph]
  simp

/-- Total degree of block $G_5$ at every vertex `q : ZMod m`: `2 * t₁ + 1`. -/
theorem g5Graph_degree {t₁ t₂ : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (q : ZMod (2 * t₂ - 2 * t₁)) :
    (g5Graph t₁ t₂).degree q = 2 * t₁ + 1 := by
  have hm := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  rw [degree_eq_sum_edgeColorSubgraph (g5Graph t₁ t₂) Prod.fst q]
  have hsub : ∀ k : Fin (2 * t₁ + 1),
      (g5Graph t₁ t₂).edgeColorSubgraph Prod.fst k =
        (g5Graph t₁ t₂).edgeColorSubgraph (g5Color t₁ t₂) (.inl k) := by
    intro k
    apply Graph.ext (by simp) fun e x y ↦ by simp [Graph.edgeColorSubgraph_isLink, g5Color_apply]
  simp_rw [hsub, g5Graph_colorDegree_inl ht₁₂ ht₂₁ _ q, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

end Papers.arxiv_2610_07546
