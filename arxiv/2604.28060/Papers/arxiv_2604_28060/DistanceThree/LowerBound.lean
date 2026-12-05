module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen He, Nika Salia, Casey Tompkins, Xiutao
   Zhu, "Turán-Type Extremal Results for Distance-$k$ Graphs", arXiv:2604.28060,
   https://arxiv.org/abs/2604.28060. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.DistanceExtremal

import Mathlib.Tactic.Ring

/-!
# Triangle-Free Distance-Three Graphs: Lower-Bound Family and Uniqueness Counterexamples

Formalization under standard Lean axioms of the star-attachment lower-bound family for
triangle-free distance-$3$ graphs, the odd-order spider extremal construction, and the disproof of
the uniqueness assertion in the Tyomkyn–Uzzell double-broom conjecture for all $n \ge 5$ (in
particular for all $n \ge 9$).

## Main Results

- `starAttachmentGraph`: the graph obtained from a star with $m$ leaves by attaching $r$ outer
  vertices to the leaves via an assignment `f : Fin r → Fin m`, together with arbitrary edges
  `extra` among outer vertices sharing the same leaf neighbor.
- `distGraph_three_starAttachmentGraph_adj`: exact characterization of adjacency in the
  distance-$3$ graph of `starAttachmentGraph f extra`.
- `distGraph_three_starAttachmentGraph_cliqueFree` and
  `card_edgeFinset_distGraph_three_starAttachmentGraph`: the distance-$3$ graph is triangle-free
  (in fact bipartite) and has exactly `r * (m - 1)` edges.
- `card_edgeFinset_starAttachment_balanced`: choosing `m = n / 2` or `m = (n + 1) / 2` and
  `r = n - 1 - m` yields an `n`-vertex graph whose distance-$3$ graph has `(n - 2) ^ 2 / 4` edges.
- `card_isolated_distGraph_three_starAttachmentGraph_eq_one`: whenever `2 ≤ m` and `f` takes at
  least two distinct values, the star center is the unique isolated vertex of the distance-$3$
  graph.
- `spiderGraph`: the spider on `2 * t + 1` vertices with `t` legs of length $2$, whose
  distance-$3$ graph is $K_{t, t}$ minus a perfect matching plus one isolated vertex, and is not
  isomorphic to the distance-$3$ graph of the balanced double broom for `2 ≤ t`.
- `nonDoubleBroomExtremal`, `exists_extremal_distGraph_three_not_iso_doubleBroom`, and
  `not_tyomkynUzzellDoubleBroomConjecture`: extremal triangle-free distance-$3$ graphs on `n ≥ 5`
  vertices not isomorphic to `(balancedDoubleBroom 3 n).distGraph 3`, refuting
  `SimpleGraph.TyomkynUzzellDoubleBroomConjecture`.
- `lower_bound_distExtremalNumber_three`: unconditional lower bound
  `(n - 2) ^ 2 / 4 ≤ SimpleGraph.distExtremalNumber 3 n (⊤ : SimpleGraph (Fin 3))` for `2 ≤ n`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2604_28060

/-! ## Section 1: General Star-Attachment Family -/

/-- The star-attachment graph on `Unit ⊕ Fin m ⊕ Fin r`:
- `.inl ()` is the star center, adjacent to every leaf `.inr (.inl i)`;
- each outer vertex `.inr (.inr x)` is adjacent to its assigned leaf `.inr (.inl (f x))`;
- two outer vertices `.inr (.inr x)` and `.inr (.inr y)` are adjacent iff `f x = f y` and
  `extra.Adj x y`. -/
def starAttachmentGraph {m r : ℕ} (f : Fin r → Fin m) (extra : SimpleGraph (Fin r)) :
    SimpleGraph (Unit ⊕ Fin m ⊕ Fin r) where
  Adj u v :=
    match u, v with
    | .inl (), .inr (.inl _) => True
    | .inr (.inl _), .inl () => True
    | .inr (.inl i), .inr (.inr x) => f x = i
    | .inr (.inr x), .inr (.inl i) => f x = i
    | .inr (.inr x), .inr (.inr y) => f x = f y ∧ extra.Adj x y
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with ⟨⟩ | i | x <;> rcases v with ⟨⟩ | j | y <;>
      first | exact h | exact ⟨h.1.symm, extra.symm.symm _ _ h.2⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases u with ⟨⟩ | i | x
    · exact h
    · exact h
    · exact extra.loopless.irrefl x h.2⟩

/-- Definitional expansion of `starAttachmentGraph`. -/
theorem starAttachmentGraph_def {m r : ℕ} (f : Fin r → Fin m) (extra : SimpleGraph (Fin r)) :
    starAttachmentGraph f extra =
      { Adj := fun u v ↦
          match u, v with
          | .inl (), .inr (.inl _) => True
          | .inr (.inl _), .inl () => True
          | .inr (.inl i), .inr (.inr x) => f x = i
          | .inr (.inr x), .inr (.inl i) => f x = i
          | .inr (.inr x), .inr (.inr y) => f x = f y ∧ extra.Adj x y
          | _, _ => False
        symm := (starAttachmentGraph f extra).symm
        loopless := (starAttachmentGraph f extra).loopless } := rfl

/-- Adjacency characterization of `starAttachmentGraph`. -/
@[simp]
theorem starAttachmentGraph_adj {m r : ℕ} {f : Fin r → Fin m} {extra : SimpleGraph (Fin r)}
    {u v : Unit ⊕ Fin m ⊕ Fin r} :
    (starAttachmentGraph f extra).Adj u v ↔
      match u, v with
      | .inl (), .inr (.inl _) => True
      | .inr (.inl _), .inl () => True
      | .inr (.inl i), .inr (.inr x) => f x = i
      | .inr (.inr x), .inr (.inl i) => f x = i
      | .inr (.inr x), .inr (.inr y) => f x = f y ∧ extra.Adj x y
      | _, _ => False := Iff.rfl

/-! ### Distance Potentials and Exact Distance-Three Adjacency -/

private lemma edist_lt_three_of_adj_adj {V : Type*} {G : SimpleGraph V} {u w v : V}
    (h1 : G.Adj u w) (h2 : G.Adj w v) : G.edist u v < ((3 : ℕ) : ℕ∞) := by
  have he1 : G.edist u w = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr h1
  have he2 : G.edist w v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr h2
  calc G.edist u v ≤ G.edist u w + G.edist w v := SimpleGraph.edist_triangle
    _ = 1 + 1 := by rw [he1, he2]
    _ = ((2 : ℕ) : ℕ∞) := by norm_cast
    _ < ((3 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (by omega)

private lemma potential_walk {V : Type*} {G : SimpleGraph V} (φ : V → ℕ)
    (hφ : ∀ ⦃u v : V⦄, G.Adj u v → φ u ≤ φ v + 1 ∧ φ v ≤ φ u + 1)
    {u v : V} (p : G.Walk u v) :
    φ u ≤ φ v + p.length ∧ φ v ≤ φ u + p.length := by
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    have hstep := hφ hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- A 1-Lipschitz potential centered at leaf `i` for bounding distances from `.inr (.inl i)` to
outer vertices `.inr (.inr x)` with `f x ≠ i`. -/
private def leafPotential {m r : ℕ} (f : Fin r → Fin m) (i : Fin m) :
    Unit ⊕ Fin m ⊕ Fin r → ℕ
  | .inl () => 1
  | .inr (.inl j) => if j = i then 0 else 2
  | .inr (.inr x) => if f x = i then 1 else 3

private lemma leafPotential_adj {m r : ℕ} (f : Fin r → Fin m) (extra : SimpleGraph (Fin r))
    (i : Fin m) {u v : Unit ⊕ Fin m ⊕ Fin r} (h : (starAttachmentGraph f extra).Adj u v) :
    leafPotential f i u ≤ leafPotential f i v + 1 ∧
      leafPotential f i v ≤ leafPotential f i u + 1 := by
  rcases u with ⟨⟩ | j | x <;> rcases v with ⟨⟩ | k | y <;>
    simp only [starAttachmentGraph_adj, leafPotential] at h ⊢
  · split_ifs <;> omega
  · split_ifs <;> omega
  · subst h; split_ifs <;> omega
  · subst h; split_ifs <;> omega
  · rw [h.1]; omega

/-- A 1-Lipschitz potential separating outer vertices attached to leaf `i` from outer vertices
attached to leaves other than `i`. -/
private def outerPotential {m r : ℕ} (f : Fin r → Fin m) (i : Fin m) :
    Unit ⊕ Fin m ⊕ Fin r → ℕ
  | .inl () => 2
  | .inr (.inl j) => if j = i then 1 else 3
  | .inr (.inr x) => if f x = i then 0 else 4

private lemma outerPotential_adj {m r : ℕ} (f : Fin r → Fin m) (extra : SimpleGraph (Fin r))
    (i : Fin m) {u v : Unit ⊕ Fin m ⊕ Fin r} (h : (starAttachmentGraph f extra).Adj u v) :
    outerPotential f i u ≤ outerPotential f i v + 1 ∧
      outerPotential f i v ≤ outerPotential f i u + 1 := by
  rcases u with ⟨⟩ | j | x <;> rcases v with ⟨⟩ | k | y <;>
    simp only [starAttachmentGraph_adj, outerPotential] at h ⊢
  · split_ifs <;> omega
  · split_ifs <;> omega
  · subst h; split_ifs <;> omega
  · subst h; split_ifs <;> omega
  · rw [h.1]; omega

private lemma edist_starAttachment_leaf_outer_eq_three {m r : ℕ} (f : Fin r → Fin m)
    (extra : SimpleGraph (Fin r)) {i : Fin m} {x : Fin r} (hne : f x ≠ i) :
    (starAttachmentGraph f extra).edist (.inr (.inl i)) (.inr (.inr x)) = 3 := by
  have hle : (starAttachmentGraph f extra).edist (.inr (.inl i)) (.inr (.inr x)) ≤ 3 := by
    have h1 : (starAttachmentGraph f extra).edist (.inr (.inl i)) (.inl ()) = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr trivial
    have h2 : (starAttachmentGraph f extra).edist (.inl ()) (.inr (.inl (f x))) = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr trivial
    have h3 : (starAttachmentGraph f extra).edist (.inr (.inl (f x))) (.inr (.inr x)) = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr rfl
    calc (starAttachmentGraph f extra).edist (.inr (.inl i)) (.inr (.inr x))
        ≤ (starAttachmentGraph f extra).edist (.inr (.inl i)) (.inl ()) +
            (starAttachmentGraph f extra).edist (.inl ()) (.inr (.inr x)) :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + ((starAttachmentGraph f extra).edist (.inl ()) (.inr (.inl (f x))) +
            (starAttachmentGraph f extra).edist (.inr (.inl (f x))) (.inr (.inr x))) := by
          rw [h1]; gcongr; exact SimpleGraph.edist_triangle
      _ = 1 + (1 + 1) := by rw [h2, h3]
      _ = ((3 : ℕ) : ℕ∞) := by norm_cast
  refine le_antisymm hle ?_
  rw [SimpleGraph.edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨p, rfl⟩
  have hw := potential_walk (leafPotential f i) (fun _ _ h ↦ leafPotential_adj f extra i h) p
  simp only [leafPotential, ↓reduceIte] at hw
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)] at hw
  change ((3 : ℕ) : ℕ∞) ≤ (p.length : ℕ∞)
  exact Nat.cast_le.mpr (by omega)

private lemma edist_starAttachment_outer_outer_ne_three {m r : ℕ} (f : Fin r → Fin m)
    (extra : SimpleGraph (Fin r)) (x y : Fin r) :
    (starAttachmentGraph f extra).edist (.inr (.inr x)) (.inr (.inr y)) ≠ ((3 : ℕ) : ℕ∞) := by
  by_cases hxy : f x = f y
  · exact (edist_lt_three_of_adj_adj (w := .inr (.inl (f x))) (by simp) (by simp [hxy])).ne
  · have hge : ((4 : ℕ) : ℕ∞) ≤
        (starAttachmentGraph f extra).edist (.inr (.inr x)) (.inr (.inr y)) := by
      rw [SimpleGraph.edist_eq_sInf]
      refine le_sInf ?_
      rintro _ ⟨p, rfl⟩
      have hw :=
        potential_walk (outerPotential f (f x)) (fun _ _ h ↦ outerPotential_adj f extra (f x) h) p
      simp only [outerPotential, ↓reduceIte] at hw
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxy h.symm)] at hw
      exact Nat.cast_le.mpr (by omega)
    exact (lt_of_lt_of_le (Nat.cast_lt.mpr (show 3 < 4 by omega)) hge).ne'

/-- Exact adjacency characterization of `(starAttachmentGraph f extra).distGraph 3`: two vertices
are at distance `3` iff one is a leaf `.inr (.inl i)` and the other is an outer vertex
`.inr (.inr x)` not attached to `i` (i.e., `f x ≠ i`). -/
theorem distGraph_three_starAttachmentGraph_adj {m r : ℕ} (f : Fin r → Fin m)
    (extra : SimpleGraph (Fin r)) {u v : Unit ⊕ Fin m ⊕ Fin r} :
    ((starAttachmentGraph f extra).distGraph 3).Adj u v ↔
      match u, v with
      | .inr (.inl i), .inr (.inr x) => f x ≠ i
      | .inr (.inr x), .inr (.inl i) => f x ≠ i
      | _, _ => False := by
  simp only [SimpleGraph.distGraph_adj]
  rcases u with ⟨⟩ | i | x <;> rcases v with ⟨⟩ | j | y
  · simp
  · have h1 : (starAttachmentGraph f extra).edist (.inl ()) (.inr (.inl j)) = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr trivial
    simp [h1]
  · refine iff_false_intro fun h ↦ (edist_lt_three_of_adj_adj (w := .inr (.inl (f y)))
      (by simp) (by simp)).ne h.2
  · have h1 : (starAttachmentGraph f extra).edist (.inr (.inl i)) (.inl ()) = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr trivial
    simp [h1]
  · refine iff_false_intro fun h ↦ (edist_lt_three_of_adj_adj (w := .inl ())
      (by simp) (by simp)).ne h.2
  · by_cases h : f y = i
    · have h1 : (starAttachmentGraph f extra).edist (.inr (.inl i)) (.inr (.inr y)) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr h
      simp [h, h1]
    · simp [h, edist_starAttachment_leaf_outer_eq_three f extra h]
  · rw [SimpleGraph.edist_comm]
    refine iff_false_intro fun h ↦ (edist_lt_three_of_adj_adj (w := .inr (.inl (f x)))
      (by simp) (by simp)).ne h.2
  · rw [SimpleGraph.edist_comm]
    by_cases h : f x = j
    · have h1 : (starAttachmentGraph f extra).edist (.inr (.inl j)) (.inr (.inr x)) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr h
      simp [h, h1]
    · simp [h, edist_starAttachment_leaf_outer_eq_three f extra h]
  · exact iff_false_intro fun h ↦
      edist_starAttachment_outer_outer_ne_three f extra x y h.2

/-- `(starAttachmentGraph f extra).distGraph 3` is triangle-free (in fact bipartite between the
leaves and the outer vertices, with the star center isolated). -/
theorem distGraph_three_starAttachmentGraph_cliqueFree {m r : ℕ} (f : Fin r → Fin m)
    (extra : SimpleGraph (Fin r)) :
    ((starAttachmentGraph f extra).distGraph 3).CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hs.2
  have h1 : ((starAttachmentGraph f extra).distGraph 3).Adj u v := hs.1 (by simp) (by simp) huv
  have h2 : ((starAttachmentGraph f extra).distGraph 3).Adj u w := hs.1 (by simp) (by simp) huw
  have h3 : ((starAttachmentGraph f extra).distGraph 3).Adj v w := hs.1 (by simp) (by simp) hvw
  rw [distGraph_three_starAttachmentGraph_adj] at h1 h2 h3
  rcases u with ⟨⟩ | _ | _ <;> rcases v with ⟨⟩ | _ | _ <;> rcases w with ⟨⟩ | _ | _ <;>
    simp at h1 h2 h3

/-- `(starAttachmentGraph f extra).distGraph 3` has exactly `r * (m - 1)` edges, independently of
the assignment `f` and the intra-group edges `extra`. -/
theorem card_edgeFinset_distGraph_three_starAttachmentGraph {m r : ℕ} (f : Fin r → Fin m)
    (extra : SimpleGraph (Fin r))
    [DecidableRel ((starAttachmentGraph f extra).distGraph 3).Adj] :
    #((starAttachmentGraph f extra).distGraph 3).edgeFinset = r * (m - 1) := by
  classical
  let pairs : Finset (Σ _ : Fin r, Fin m) :=
    Finset.univ.sigma fun x : Fin r ↦ (Finset.univ : Finset (Fin m)).erase (f x)
  have hbij : #pairs = #((starAttachmentGraph f extra).distGraph 3).edgeFinset := by
    refine Finset.card_bij (fun p _ ↦ s(.inr (.inl p.2), .inr (.inr p.1))) ?_ ?_ ?_
    · intro p hp
      simp only [pairs, mem_sigma, mem_univ, mem_erase, and_true, true_and] at hp
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        distGraph_three_starAttachmentGraph_adj]
      exact hp.symm
    · intro p₁ _ p₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Sigma.ext (Sum.inr.inj (Sum.inr.inj h2))
          (heq_of_eq (Sum.inl.inj (Sum.inr.inj h1)))
      · cases Sum.inr.inj h1
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          distGraph_three_starAttachmentGraph_adj] at he
        rcases u with ⟨⟩ | i | x <;> rcases v with ⟨⟩ | j | y <;>
          first
          | exact False.elim he
          | exact ⟨⟨y, i⟩, by simp [pairs, Ne.symm he], rfl⟩
          | exact ⟨⟨x, j⟩, by simp [pairs, Ne.symm he], Sym2.eq_swap⟩
  have hpairs : #pairs = r * (m - 1) := by
    simp [pairs, Finset.card_erase_of_mem (Finset.mem_univ _)]
  exact hbij.symm.trans hpairs

/-- Balanced star-attachment arithmetic: for `2 ≤ n` and `m = n / 2` or `m = (n + 1) / 2`, setting
`r = n - 1 - m` gives `r * (m - 1) = (n - 2) ^ 2 / 4` and `1 + m + r = n`. -/
theorem card_edgeFinset_starAttachment_balanced_arith {n m : ℕ} (hn : 2 ≤ n)
    (hm : m = n / 2 ∨ m = (n + 1) / 2) :
    (n - 1 - m) * (m - 1) = (n - 2) ^ 2 / 4 ∧ 1 + m + (n - 1 - m) = n := by
  refine ⟨?_, by omega⟩
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hmq : m = q := by omega
    rw [hmq]
    have h1 : 2 * q - 1 - q = q - 1 := by omega
    have h2 : 2 * q - 2 = 2 * (q - 1) := by omega
    have h3 : (2 * (q - 1)) ^ 2 = 4 * ((q - 1) * (q - 1)) := by ring
    rw [h1, h2, h3, Nat.mul_div_right _ (by omega)]
  · rcases q with _ | q'
    · omega
    · rcases hm with rfl | rfl
      · have h1 : (2 * (q' + 1) + 1) / 2 = q' + 1 := by omega
        have h2 : 2 * (q' + 1) + 1 - 1 - (q' + 1) = q' + 1 := by omega
        have h3 : 2 * (q' + 1) + 1 - 2 = 2 * q' + 1 := by omega
        have h4 : (2 * q' + 1) ^ 2 = 4 * ((q' + 1) * q') + 1 := by ring
        rw [h1, h2, Nat.add_sub_cancel, h3, h4]
        omega
      · have h1 : (2 * (q' + 1) + 1 + 1) / 2 = q' + 2 := by omega
        have h2 : 2 * (q' + 1) + 1 - 1 - (q' + 2) = q' := by omega
        have h3 : 2 * (q' + 1) + 1 - 2 = 2 * q' + 1 := by omega
        have h4 : (2 * q' + 1) ^ 2 = 4 * (q' * (q' + 1)) + 1 := by ring
        rw [h1, h2, show q' + 2 - 1 = q' + 1 by omega, h3, h4]
        omega

/-- Every balanced star-attachment graph on `n ≥ 2` vertices (with `m = n / 2` or `m = (n + 1) / 2`
leaves and `r = n - 1 - m` outer vertices) has `(n - 2) ^ 2 / 4` edges in its distance-$3$ graph.
-/
theorem card_edgeFinset_starAttachment_balanced {n m : ℕ} (hn : 2 ≤ n)
    (hm : m = n / 2 ∨ m = (n + 1) / 2)
    (f : Fin (n - 1 - m) → Fin m) (extra : SimpleGraph (Fin (n - 1 - m)))
    [DecidableRel ((starAttachmentGraph f extra).distGraph 3).Adj] :
    #((starAttachmentGraph f extra).distGraph 3).edgeFinset = (n - 2) ^ 2 / 4 := by
  rw [card_edgeFinset_distGraph_three_starAttachmentGraph]
  exact (card_edgeFinset_starAttachment_balanced_arith hn hm).1

/-- Whenever `2 ≤ m` and `f` takes at least two distinct values, the star center `.inl ()` is the
unique isolated vertex of `(starAttachmentGraph f extra).distGraph 3`. -/
theorem isIsolated_distGraph_three_starAttachmentGraph_iff {m r : ℕ} (hm : 2 ≤ m)
    {f : Fin r → Fin m} (hf : ∃ x₁ x₂ : Fin r, f x₁ ≠ f x₂)
    (extra : SimpleGraph (Fin r)) {v : Unit ⊕ Fin m ⊕ Fin r} :
    ((starAttachmentGraph f extra).distGraph 3).IsIsolated v ↔ v = .inl () := by
  rcases v with ⟨⟩ | i | x
  · simp only [SimpleGraph.IsIsolated, iff_true]
    intro w hadj
    rw [distGraph_three_starAttachmentGraph_adj] at hadj
    rcases w with ⟨⟩ | _ | _ <;> exact hadj
  · simp only [SimpleGraph.IsIsolated, reduceCtorEq, iff_false]
    intro hiso
    obtain ⟨x₁, x₂, hne⟩ := hf
    by_cases h1 : f x₁ = i
    · have h2 : f x₂ ≠ i := fun h2 ↦ hne (h1.trans h2.symm)
      exact hiso (.inr (.inr x₂)) ((distGraph_three_starAttachmentGraph_adj f extra).mpr h2)
    · exact hiso (.inr (.inr x₁)) ((distGraph_three_starAttachmentGraph_adj f extra).mpr h1)
  · simp only [SimpleGraph.IsIsolated, reduceCtorEq, iff_false]
    intro hiso
    let j : Fin m := if (f x).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj : f x ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [j] at hval
      split_ifs at hval <;> simp only at hval <;> omega
    exact hiso (.inr (.inl j)) ((distGraph_three_starAttachmentGraph_adj f extra).mpr hj)

/-- Whenever `2 ≤ m` and `f` takes at least two distinct values,
`(starAttachmentGraph f extra).distGraph 3` has exactly `1` isolated vertex. -/
theorem card_isolated_distGraph_three_starAttachmentGraph_eq_one {m r : ℕ} (hm : 2 ≤ m)
    {f : Fin r → Fin m} (hf : ∃ x₁ x₂ : Fin r, f x₁ ≠ f x₂)
    (extra : SimpleGraph (Fin r))
    [DecidablePred ((starAttachmentGraph f extra).distGraph 3).IsIsolated] :
    #(Finset.univ.filter ((starAttachmentGraph f extra).distGraph 3).IsIsolated) = 1 := by
  have hfilt : Finset.univ.filter ((starAttachmentGraph f extra).distGraph 3).IsIsolated =
      {.inl ()} := by
    ext v
    simp [isIsolated_distGraph_three_starAttachmentGraph_iff hm hf extra]
  rw [hfilt, Finset.card_singleton]

private lemma card_isolated_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidablePred G.IsIsolated] [DecidablePred H.IsIsolated]
    (φ : G ≃g H) :
    #(Finset.univ.filter G.IsIsolated) = #(Finset.univ.filter H.IsIsolated) := by
  refine Finset.card_bij (fun v _ ↦ φ v) ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.IsIsolated] at hv ⊢
    intro w hadj
    exact hv (φ.symm w) ((φ.map_rel_iff.mp (by simpa using hadj)))
  · intro _ _ _ _ h
    exact φ.injective h
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.IsIsolated] at hw
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.IsIsolated]
    intro v hadj
    exact hw (φ v) (by simpa using φ.map_rel_iff.mpr hadj)

/-! ## Section 2: Spider Graph for Odd Orders -/

/-- The spider graph with `t` legs of length `2` (having `2 * t + 1` vertices): the star-attachment
graph with `m = r = t`, `f = id`, and no edges among outer vertices. -/
def spiderGraph (t : ℕ) : SimpleGraph (Unit ⊕ Fin t ⊕ Fin t) :=
  starAttachmentGraph (m := t) (r := t) id ⊥

/-- Definitional expansion of `spiderGraph`. -/
theorem spiderGraph_def (t : ℕ) :
    spiderGraph t = starAttachmentGraph (m := t) (r := t) id ⊥ := rfl

/-- The distance-$3$ graph of `spiderGraph t` is the complete bipartite graph $K_{t, t}$ minus a
perfect matching, together with one isolated vertex `.inl ()`. -/
theorem distGraph_three_spiderGraph_adj {t : ℕ} {u v : Unit ⊕ Fin t ⊕ Fin t} :
    ((spiderGraph t).distGraph 3).Adj u v ↔
      match u, v with
      | .inr (.inl i), .inr (.inr j) => j ≠ i
      | .inr (.inr j), .inr (.inl i) => j ≠ i
      | _, _ => False := by
  rcases u with ⟨⟩ | _ | _ <;> rcases v with ⟨⟩ | _ | _ <;>
    exact distGraph_three_starAttachmentGraph_adj id ⊥

/-- `(spiderGraph t).distGraph 3` is triangle-free. -/
theorem distGraph_three_spiderGraph_cliqueFree (t : ℕ) :
    ((spiderGraph t).distGraph 3).CliqueFree 3 :=
  distGraph_three_starAttachmentGraph_cliqueFree id ⊥

/-- `(spiderGraph t).distGraph 3` has `t * (t - 1)` edges. -/
theorem card_edgeFinset_distGraph_three_spiderGraph (t : ℕ)
    [inst : DecidableRel ((spiderGraph t).distGraph 3).Adj] :
    #((spiderGraph t).distGraph 3).edgeFinset = t * (t - 1) :=
  @card_edgeFinset_distGraph_three_starAttachmentGraph t t id ⊥ inst

/-- `(spiderGraph t).distGraph 3` attains the Turán-type distance-$3$ bound
`(2 * t + 1 - 2) ^ 2 / 4` on `2 * t + 1` vertices. -/
theorem card_edgeFinset_distGraph_three_spiderGraph_eq_div_four (t : ℕ)
    [DecidableRel ((spiderGraph t).distGraph 3).Adj] :
    #((spiderGraph t).distGraph 3).edgeFinset = (2 * t + 1 - 2) ^ 2 / 4 := by
  rw [card_edgeFinset_distGraph_three_spiderGraph]
  rcases t with _ | t'
  · simp
  · have h1 : 2 * (t' + 1) + 1 - 2 = 2 * t' + 1 := by omega
    have h2 : (2 * t' + 1) ^ 2 = 4 * ((t' + 1) * t') + 1 := by ring
    rw [h1, h2, Nat.add_sub_cancel]
    omega

/-- For `2 ≤ t`, `(spiderGraph t).distGraph 3` has exactly `1` isolated vertex. -/
theorem card_isolated_distGraph_three_spiderGraph {t : ℕ} (ht : 2 ≤ t)
    [inst : DecidablePred ((spiderGraph t).distGraph 3).IsIsolated] :
    #(Finset.univ.filter ((spiderGraph t).distGraph 3).IsIsolated) = 1 :=
  @card_isolated_distGraph_three_starAttachmentGraph_eq_one t t ht id
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩ ⊥ inst

/-- For `2 ≤ t`, the distance-$3$ graph of `spiderGraph t` is not isomorphic to the distance-$3$
graph of the balanced double broom on `2 * t + 1` vertices (having `1` versus `2` isolated
vertices). -/
theorem not_iso_distGraph_three_spiderGraph_balancedDoubleBroom {t : ℕ} (ht : 2 ≤ t) :
    IsEmpty ((spiderGraph t).distGraph 3 ≃g
      (SimpleGraph.balancedDoubleBroom 3 (2 * t + 1)).distGraph 3) := by
  classical
  refine ⟨fun φ ↦ ?_⟩
  have h1 : #(Finset.univ.filter ((spiderGraph t).distGraph 3).IsIsolated) = 1 :=
    card_isolated_distGraph_three_spiderGraph ht
  have h2 : #(Finset.univ.filter
      ((SimpleGraph.balancedDoubleBroom 3 (2 * t + 1)).distGraph 3).IsIsolated) = 2 := by
    rw [SimpleGraph.balancedDoubleBroom_def]
    exact SimpleGraph.card_isolated_distGraph_three_doubleBroom (by omega) (by omega)
  have heq := card_isolated_congr φ
  omega

/-! ## Section 3: Counterexample to Uniqueness in the Tyomkyn–Uzzell Conjecture -/

/-- The modular star-attachment graph on `1 + n / 2 + (n - 1 - n / 2)` vertices (which equals `n`
for `2 ≤ n`), assigning outer vertex `x` to leaf `x % (n / 2)` with no edges among outer vertices.
For odd `n = 2 * t + 1`, this coincides with `spiderGraph t`; for all `n ≥ 5`, its distance-$3$
graph is triangle-free with `(n - 2) ^ 2 / 4` edges and exactly `1` isolated vertex. -/
def nonDoubleBroomExtremal (n : ℕ) :
    SimpleGraph (Unit ⊕ Fin (n / 2) ⊕ Fin (n - 1 - n / 2)) :=
  starAttachmentGraph
    (fun x : Fin (n - 1 - n / 2) ↦ ⟨x.val % (n / 2), Nat.mod_lt x.val (by have := x.isLt; omega)⟩)
    ⊥

/-- Definitional expansion of `nonDoubleBroomExtremal`. -/
theorem nonDoubleBroomExtremal_def (n : ℕ) :
    nonDoubleBroomExtremal n =
      starAttachmentGraph
        (fun x : Fin (n - 1 - n / 2) ↦
          ⟨x.val % (n / 2), Nat.mod_lt x.val (by have := x.isLt; omega)⟩)
        ⊥ := rfl

private lemma card_nonDoubleBroomExtremal {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (Unit ⊕ Fin (n / 2) ⊕ Fin (n - 1 - n / 2)) = n := by
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- `(nonDoubleBroomExtremal n).distGraph 3` is triangle-free for every `n`. -/
theorem distGraph_three_nonDoubleBroomExtremal_cliqueFree (n : ℕ) :
    ((nonDoubleBroomExtremal n).distGraph 3).CliqueFree 3 :=
  distGraph_three_starAttachmentGraph_cliqueFree _ ⊥

/-- For `2 ≤ n`, `(nonDoubleBroomExtremal n).distGraph 3` has `(n - 2) ^ 2 / 4` edges. -/
theorem card_edgeFinset_distGraph_three_nonDoubleBroomExtremal {n : ℕ} (hn : 2 ≤ n)
    [inst : DecidableRel ((nonDoubleBroomExtremal n).distGraph 3).Adj] :
    #((nonDoubleBroomExtremal n).distGraph 3).edgeFinset = (n - 2) ^ 2 / 4 :=
  @card_edgeFinset_starAttachment_balanced n (n / 2) hn (Or.inl rfl) _ ⊥ inst

/-- For `5 ≤ n`, `(nonDoubleBroomExtremal n).distGraph 3` has exactly `1` isolated vertex. -/
theorem card_isolated_distGraph_three_nonDoubleBroomExtremal {n : ℕ} (hn : 5 ≤ n)
    [inst : DecidablePred ((nonDoubleBroomExtremal n).distGraph 3).IsIsolated] :
    #(Finset.univ.filter ((nonDoubleBroomExtremal n).distGraph 3).IsIsolated) = 1 := by
  refine @card_isolated_distGraph_three_starAttachmentGraph_eq_one
    (n / 2) (n - 1 - n / 2) (by omega) _ ?_ ⊥ inst
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  intro heq
  have hval := congrArg Fin.val heq
  simp only [Nat.zero_mod] at hval
  have hmod : 1 % (n / 2) = 1 := Nat.mod_eq_of_lt (by omega)
  omega

/-- For `5 ≤ n`, `(nonDoubleBroomExtremal n).distGraph 3` is not isomorphic to
`(SimpleGraph.balancedDoubleBroom 3 n).distGraph 3`. -/
theorem not_iso_distGraph_three_nonDoubleBroomExtremal_balancedDoubleBroom {n : ℕ} (hn : 5 ≤ n) :
    IsEmpty ((nonDoubleBroomExtremal n).distGraph 3 ≃g
      (SimpleGraph.balancedDoubleBroom 3 n).distGraph 3) := by
  classical
  refine ⟨fun φ ↦ ?_⟩
  have h1 : #(Finset.univ.filter ((nonDoubleBroomExtremal n).distGraph 3).IsIsolated) = 1 :=
    card_isolated_distGraph_three_nonDoubleBroomExtremal hn
  have h2 : #(Finset.univ.filter
      ((SimpleGraph.balancedDoubleBroom 3 n).distGraph 3).IsIsolated) = 2 := by
    rw [SimpleGraph.balancedDoubleBroom_def]
    exact SimpleGraph.card_isolated_distGraph_three_doubleBroom (by omega) (by omega)
  have heq := card_isolated_congr φ
  omega

/-- For every `n ≥ 5` (in particular for all `n ≥ 9`), there exists an `n`-vertex graph `G` on
`Fin n` whose distance-$3$ graph is triangle-free, has `(n - 2) ^ 2 / 4` edges, and is not
isomorphic to `(SimpleGraph.balancedDoubleBroom 3 n).distGraph 3`. -/
theorem exists_extremal_distGraph_three_not_iso_doubleBroom {n : ℕ} (hn : 5 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      (G.distGraph 3).CliqueFree 3 ∧
      (∀ [DecidableRel (G.distGraph 3).Adj],
        #(G.distGraph 3).edgeFinset = (n - 2) ^ 2 / 4) ∧
      IsEmpty (G.distGraph 3 ≃g (SimpleGraph.balancedDoubleBroom 3 n).distGraph 3) := by
  classical
  let e : (Unit ⊕ Fin (n / 2) ⊕ Fin (n - 1 - n / 2)) ≃ Fin n :=
    Fintype.equivOfCardEq (by rw [card_nonDoubleBroomExtremal (by omega), Fintype.card_fin])
  let G : SimpleGraph (Fin n) := (nonDoubleBroomExtremal n).map e.toEmbedding
  let iso : (nonDoubleBroomExtremal n).distGraph 3 ≃g G.distGraph 3 :=
    (SimpleGraph.Iso.map e (nonDoubleBroomExtremal n)).distGraph 3
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [SimpleGraph.cliqueFree_iff_free_top_fin]
    have hcf : (⊤ : SimpleGraph (Fin 3)).Free ((nonDoubleBroomExtremal n).distGraph 3) :=
      SimpleGraph.cliqueFree_iff_free_top_fin.mp
        (distGraph_three_nonDoubleBroomExtremal_cliqueFree n)
    exact (SimpleGraph.free_congr .refl iso).mp hcf
  · intro inst
    have hcard : #((nonDoubleBroomExtremal n).distGraph 3).edgeFinset =
        #(G.distGraph 3).edgeFinset := by
      convert SimpleGraph.Iso.card_edgeFinset_eq iso
    rw [← hcard]
    exact card_edgeFinset_distGraph_three_nonDoubleBroomExtremal (by omega)
  · refine ⟨fun φ ↦ ?_⟩
    exact (not_iso_distGraph_three_nonDoubleBroomExtremal_balancedDoubleBroom hn).false
      (iso.trans φ)

/-- Disproof of the Tyomkyn–Uzzell double-broom conjecture: at `k = 3` and `n = 9`, there exists a
`9`-vertex graph whose distance-$3$ graph is triangle-free with `(9 - 2) ^ 2 / 4 = 12` edges, yet
is not isomorphic to the distance-$3$ graph of the balanced double broom. -/
theorem not_tyomkynUzzellDoubleBroomConjecture :
    ¬ SimpleGraph.TyomkynUzzellDoubleBroomConjecture := by
  classical
  intro hconj
  obtain ⟨G, hcf, hcard, hnotiso⟩ := exists_extremal_distGraph_three_not_iso_doubleBroom (n := 9)
    (by omega)
  obtain ⟨_, heq⟩ := hconj 3 9 (by omega) (by omega) (by decide) G hcf
  have hne : Nonempty (G.distGraph 3 ≃g (SimpleGraph.balancedDoubleBroom 3 9).distGraph 3) :=
    heq (by simpa using hcard)
  exact hnotiso.false hne.some

/-- Unconditional distance-$3$ lower bound via the balanced star-attachment construction: for all
`2 ≤ n`, `(n - 2) ^ 2 / 4 ≤ SimpleGraph.distExtremalNumber 3 n (⊤ : SimpleGraph (Fin 3))`. -/
theorem lower_bound_distExtremalNumber_three {n : ℕ} (hn : 2 ≤ n) :
    (n - 2) ^ 2 / 4 ≤ SimpleGraph.distExtremalNumber 3 n (⊤ : SimpleGraph (Fin 3)) := by
  classical
  refine SimpleGraph.le_distExtremalNumber_of_exists (nonDoubleBroomExtremal n)
    (card_nonDoubleBroomExtremal hn) ?_
    (card_edgeFinset_distGraph_three_nonDoubleBroomExtremal hn).ge
  exact SimpleGraph.cliqueFree_iff_free_top_fin.mp
    (distGraph_three_nonDoubleBroomExtremal_cliqueFree n)

end Papers.arxiv_2604_28060
