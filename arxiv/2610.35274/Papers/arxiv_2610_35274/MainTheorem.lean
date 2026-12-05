module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elie Feinsilber, "Regular Graphs Without
   Isomorphic Bisections", arXiv:2610.35274, https://arxiv.org/abs/2610.35274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35274.CirculantGluing
public import Papers.arxiv_2610_35274.TwoLayer

import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Five-Regular Bridge Gluing and Main Theorem

This module completes the formalization of Elie Feinsilber's *Regular Graphs Without Isomorphic
Bisections* (`arXiv:2610.35274`):

* the `d = 5` bridge-gluing construction `fiveGluedGraph m` connecting `gadgetGraph 5` (`W_5`)
  and `twoLayerSubdiv m` (`H`) across the unique bridge edge `pw`;
* the unified quantitative order bound `2 * d ^ 2 + 200 ≤ n`;
* Theorem `thm:main` in both `Fin n` and canonical `Fintype` forms; and
* concrete intended-domain non-vacuity checks for `d = 5, 6, 7`.

All declarations compile under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-2610.35274».fiveGluedGraph`: bridge gluing of `gadgetGraph 5` and
  `twoLayerSubdiv m`, together with `fiveGluedGraph_def`, `fiveGluedGadgetIso`,
  `fiveGluedGraph_connected`, `fiveGluedGraph_isRegularOfDegree`, `fiveGluedGraph_isBridge`,
  `fiveGluedGraph_triangles_in_gadget`, `fiveGluedGraph_cycleGraph_four_in_gadget`,
  `not_isBisectable_fiveGluedGraph`, and `exists_connected_regular_not_isBisectable_of_five`.
* `exists_connected_regular_not_isBisectable_of_two_mul_sq_add_two_hundred_le`: unified
  quantitative theorem for all `d ≥ 5` and even `n ≥ 2 * d ^ 2 + 200`.
* `Papers.«arxiv-2610.35274».exists_even_order_connected_regular_not_isBisectable` and
  `Papers.«arxiv-2610.35274».exists_fintype_connected_regular_not_isBisectable`: headline
  existence theorems for all `d ≥ 5`.

## Source correspondence

Corresponds to `main.tex`:
* `d = 5` construction (L229–238): `fiveGluedGraph` and its structural properties.
* Unified order bound (L59–60, L240):
  `four_mul_add_eight_le_two_mul_sq_add_two_hundred`,
  `two_mul_sq_sub_add_three_le_two_mul_sq_add_two_hundred`,
  `two_hundred_eight_le_two_mul_sq_add_two_hundred`, and
  `exists_connected_regular_not_isBisectable_of_two_mul_sq_add_two_hundred_le`.
* Theorem `thm:main` (L55–57, L204–206):
  `exists_even_order_connected_regular_not_isBisectable` and
  `exists_fintype_connected_regular_not_isBisectable`.
-/

public section

namespace Papers.arxiv_2610_35274

open SimpleGraph

section FiveGluing

private lemma reachable_of_adj_imp {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : V → W) (hf : ∀ {x y : V}, H.Adj x y → G.Reachable (f x) (f y))
    {x y : V} (hr : H.Reachable x y) : G.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf hadj).trans ih

private lemma degree_sum_eq {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] (p : A ⊕ B) :
    G.degree p =
      (Finset.univ.filter (fun a : A ↦ G.Adj p (Sum.inl a))).card +
        (Finset.univ.filter (fun b : B ↦ G.Adj p (Sum.inr b))).card := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
    Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]

/-- The `5`-regular glued graph on `Fin (gadgetOrder 5) ⊕ ((ZMod m × Fin 2) ⊕ Unit)`: disjoint
union of `gadgetGraph 5` and `twoLayerSubdiv m`, joined by the single bridge edge connecting
`gadgetDistinguished 5` (`p`) to the subdivision hub `Sum.inr ()` (`w`). -/
def fiveGluedGraph (m : ℕ) :
    SimpleGraph (Fin (gadgetOrder 5) ⊕ ((ZMod m × Fin 2) ⊕ Unit)) where
  Adj p q :=
    match p, q with
    | Sum.inl a, Sum.inl b => (gadgetGraph 5).Adj a b
    | Sum.inl a, Sum.inr x => a = gadgetDistinguished 5 ∧ x = Sum.inr ()
    | Sum.inr x, Sum.inl a => a = gadgetDistinguished 5 ∧ x = Sum.inr ()
    | Sum.inr x, Sum.inr y => (twoLayerSubdiv m).Adj x y
  symm := ⟨fun p q h ↦ by
    rcases p with a | x <;> rcases q with b | y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun p h ↦ by
    rcases p with a | x
    · exact (gadgetGraph 5).loopless.irrefl a h
    · exact (twoLayerSubdiv m).loopless.irrefl x h⟩

/-- Definitional expansion of `fiveGluedGraph`. -/
theorem fiveGluedGraph_def (m : ℕ) :
    fiveGluedGraph m =
      { Adj := fun p q ↦
          match p, q with
          | Sum.inl a, Sum.inl b => (gadgetGraph 5).Adj a b
          | Sum.inl a, Sum.inr x => a = gadgetDistinguished 5 ∧ x = Sum.inr ()
          | Sum.inr x, Sum.inl a => a = gadgetDistinguished 5 ∧ x = Sum.inr ()
          | Sum.inr x, Sum.inr y => (twoLayerSubdiv m).Adj x y
        symm := ⟨fun p q h ↦ by
          rcases p with a | x <;> rcases q with b | y
          · exact h.symm
          · exact h
          · exact h
          · exact h.symm⟩
        loopless := ⟨fun p h ↦ by
          rcases p with a | x
          · exact (gadgetGraph 5).loopless.irrefl a h
          · exact (twoLayerSubdiv m).loopless.irrefl x h⟩ } := by
  rfl

/-- Adjacency inside the gadget part of `fiveGluedGraph`. -/
@[simp]
theorem fiveGluedGraph_adj_inl_inl {m : ℕ} {a b : Fin (gadgetOrder 5)} :
    (fiveGluedGraph m).Adj (Sum.inl a) (Sum.inl b) ↔ (gadgetGraph 5).Adj a b := by
  rfl

/-- Cross-part adjacency from `Fin (gadgetOrder 5)` to `(ZMod m × Fin 2) ⊕ Unit` in
`fiveGluedGraph`. -/
@[simp]
theorem fiveGluedGraph_adj_inl_inr {m : ℕ} {a : Fin (gadgetOrder 5)}
    {x : (ZMod m × Fin 2) ⊕ Unit} :
    (fiveGluedGraph m).Adj (Sum.inl a) (Sum.inr x) ↔
      a = gadgetDistinguished 5 ∧ x = Sum.inr () := by
  rfl

/-- Cross-part adjacency from `(ZMod m × Fin 2) ⊕ Unit` to `Fin (gadgetOrder 5)` in
`fiveGluedGraph`. -/
@[simp]
theorem fiveGluedGraph_adj_inr_inl {m : ℕ} {x : (ZMod m × Fin 2) ⊕ Unit}
    {a : Fin (gadgetOrder 5)} :
    (fiveGluedGraph m).Adj (Sum.inr x) (Sum.inl a) ↔
      a = gadgetDistinguished 5 ∧ x = Sum.inr () := by
  rfl

/-- Adjacency inside the subdivided two-layer part of `fiveGluedGraph`. -/
@[simp]
theorem fiveGluedGraph_adj_inr_inr {m : ℕ} {x y : (ZMod m × Fin 2) ⊕ Unit} :
    (fiveGluedGraph m).Adj (Sum.inr x) (Sum.inr y) ↔ (twoLayerSubdiv m).Adj x y := by
  rfl

/-- Computable decidability instance for adjacency in `fiveGluedGraph m`. -/
instance instDecidableRelFiveGluedGraph (m : ℕ) :
    DecidableRel (fiveGluedGraph m).Adj
  | Sum.inl _, Sum.inl _ => decidable_of_iff' _ fiveGluedGraph_adj_inl_inl
  | Sum.inl _, Sum.inr _ => decidable_of_iff' _ fiveGluedGraph_adj_inl_inr
  | Sum.inr _, Sum.inl _ => decidable_of_iff' _ fiveGluedGraph_adj_inr_inl
  | Sum.inr _, Sum.inr _ => decidable_of_iff' _ fiveGluedGraph_adj_inr_inr

/-- Canonical graph embedding of `gadgetGraph 5` into `fiveGluedGraph m` via `Sum.inl`. -/
def fiveGluedGadgetEmbedding (m : ℕ) : gadgetGraph 5 ↪g fiveGluedGraph m where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Application characterization for `fiveGluedGadgetEmbedding`. -/
@[simp]
theorem fiveGluedGadgetEmbedding_apply (m : ℕ) (a : Fin (gadgetOrder 5)) :
    fiveGluedGadgetEmbedding m a = Sum.inl a := by
  rfl

/-- The subgraph of `fiveGluedGraph m` induced by `Set.range Sum.inl` is isomorphic to
`gadgetGraph 5`. -/
noncomputable def fiveGluedGadgetIso (m : ℕ) :
    (fiveGluedGraph m).induce (Set.range Sum.inl) ≃g gadgetGraph 5 :=
  (fiveGluedGadgetEmbedding m).isoInduceRange.symm

/-- For `100 ≤ m`, `fiveGluedGraph m` is connected. -/
theorem fiveGluedGraph_connected {m : ℕ} (hm : 100 ≤ m) : (fiveGluedGraph m).Connected := by
  let G := fiveGluedGraph m
  have hgconn : (gadgetGraph 5).Connected := gadgetGraph_connected (by decide)
  have hsconn : (twoLayerSubdiv m).Connected := twoLayerSubdiv_connected hm
  have hreach_inl : ∀ a b : Fin (gadgetOrder 5), G.Reachable (Sum.inl a) (Sum.inl b) :=
    fun a b ↦ reachable_of_adj_imp Sum.inl (fun h ↦ (fiveGluedGraph_adj_inl_inl.mpr h).reachable)
      (hgconn.preconnected a b)
  have hreach_inr : ∀ x y : (ZMod m × Fin 2) ⊕ Unit, G.Reachable (Sum.inr x) (Sum.inr y) :=
    fun x y ↦ reachable_of_adj_imp Sum.inr (fun h ↦ (fiveGluedGraph_adj_inr_inr.mpr h).reachable)
      (hsconn.preconnected x y)
  have hadj_pw : G.Adj (Sum.inl (gadgetDistinguished 5)) (Sum.inr (Sum.inr ())) :=
    fiveGluedGraph_adj_inl_inr.mpr ⟨rfl, rfl⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl (gadgetDistinguished 5), ?_⟩
  rintro (a | x)
  · exact hreach_inl (gadgetDistinguished 5) a
  · exact hadj_pw.reachable.trans (hreach_inr (Sum.inr ()) x)

private lemma degree_fiveGluedGraph_inl {m : ℕ} [NeZero m] (a : Fin (gadgetOrder 5)) :
    (fiveGluedGraph m).degree (Sum.inl a) = 5 := by
  rw [degree_sum_eq]
  have h1 : (Finset.univ.filter
      (fun b ↦ (fiveGluedGraph m).Adj (Sum.inl a) (Sum.inl b))).card =
      (gadgetGraph 5).degree a := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    rfl
  rw [h1]
  by_cases ha : a = gadgetDistinguished 5
  · subst ha
    have h2 : Finset.univ.filter (fun x : (ZMod m × Fin 2) ⊕ Unit ↦
        (fiveGluedGraph m).Adj (Sum.inl (gadgetDistinguished 5)) (Sum.inr x)) = {Sum.inr ()} := by
      ext x
      simp
    rw [h2, Finset.card_singleton, degree_gadgetGraph_distinguished (by decide)]
  · have h2 : Finset.univ.filter (fun x : (ZMod m × Fin 2) ⊕ Unit ↦
        (fiveGluedGraph m).Adj (Sum.inl a) (Sum.inr x)) = ∅ := by
      ext x
      simp [ha]
    rw [h2, Finset.card_empty, add_zero,
      degree_gadgetGraph_eq_of_odd (by decide) (by decide) ha]

private lemma degree_fiveGluedGraph_inr {m : ℕ} [NeZero m] (hm : 100 ≤ m)
    (x : (ZMod m × Fin 2) ⊕ Unit) :
    (fiveGluedGraph m).degree (Sum.inr x) = 5 := by
  rw [degree_sum_eq]
  have h2 : (Finset.univ.filter
      (fun y ↦ (fiveGluedGraph m).Adj (Sum.inr x) (Sum.inr y))).card =
      (twoLayerSubdiv m).degree x := by
    rw [← card_neighborSet_eq_degree, ← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun y ↦ ⟨y.1, fiveGluedGraph_adj_inr_inr.mp (Finset.mem_filter.mp y.2).2⟩,
       fun y ↦ ⟨y.1,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fiveGluedGraph_adj_inr_inr.mpr y.2⟩⟩,
       fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [h2]
  cases x with
  | inl u =>
    have h1 : Finset.univ.filter (fun a : Fin (gadgetOrder 5) ↦
        (fiveGluedGraph m).Adj (Sum.inr (Sum.inl u)) (Sum.inl a)) = ∅ := by
      ext a
      simp
    rw [h1, Finset.card_empty, zero_add, twoLayerSubdiv_degree_inl hm u]
  | inr a =>
    cases a
    have h1 : Finset.univ.filter (fun b : Fin (gadgetOrder 5) ↦
        (fiveGluedGraph m).Adj (Sum.inr (Sum.inr ())) (Sum.inl b)) =
        {gadgetDistinguished 5} := by
      ext b
      simp
    rw [h1, Finset.card_singleton, twoLayerSubdiv_degree_inr hm]

/-- For `100 ≤ m`, `fiveGluedGraph m` is `5`-regular. -/
theorem fiveGluedGraph_isRegularOfDegree {m : ℕ} [NeZero m] (hm : 100 ≤ m) :
    (fiveGluedGraph m).IsRegularOfDegree 5 := by
  rintro (a | x)
  · exact degree_fiveGluedGraph_inl a
  · exact degree_fiveGluedGraph_inr hm x

private lemma fiveGluedGraph_isLeft_eq_of_adj_ne_bridge {m : ℕ}
    {x y : Fin (gadgetOrder 5) ⊕ ((ZMod m × Fin 2) ⊕ Unit)}
    (hadj : (fiveGluedGraph m).Adj x y)
    (hne : s(x, y) ≠ s(Sum.inl (gadgetDistinguished 5), Sum.inr (Sum.inr ()))) :
    x.isLeft = y.isLeft := by
  rcases x with a | x <;> rcases y with b | y
  · rfl
  · rw [fiveGluedGraph_adj_inl_inr] at hadj
    rcases hadj with ⟨rfl, rfl⟩
    exact absurd rfl hne
  · rw [fiveGluedGraph_adj_inr_inl] at hadj
    rcases hadj with ⟨rfl, rfl⟩
    exact absurd Sym2.eq_swap hne
  · rfl

/-- The cross-edge joining `Sum.inl (gadgetDistinguished 5)` to `Sum.inr (Sum.inr ())` is a
bridge of `fiveGluedGraph m`. -/
theorem fiveGluedGraph_isBridge (m : ℕ) :
    (fiveGluedGraph m).IsBridge
      s(Sum.inl (gadgetDistinguished 5), Sum.inr (Sum.inr ())) := by
  rw [SimpleGraph.isBridge_iff]
  intro hreach
  obtain ⟨w⟩ := hreach
  have hisLeft : ∀ {p q : Fin (gadgetOrder 5) ⊕ ((ZMod m × Fin 2) ⊕ Unit)},
      ((fiveGluedGraph m).deleteEdges
        {s(Sum.inl (gadgetDistinguished 5), Sum.inr (Sum.inr ()))}).Walk p q →
      p.isLeft = q.isLeft := by
    intro p q w'
    induction w' with
    | nil => rfl
    | cons hadj _ ih =>
      obtain ⟨h1, h2⟩ := SimpleGraph.deleteEdges_adj.mp hadj
      exact (fiveGluedGraph_isLeft_eq_of_adj_ne_bridge h1
        (Set.mem_singleton_iff.not.mp h2)).trans ih
  have heq := hisLeft w
  simp at heq

/-- Every triangle in `fiveGluedGraph m` (`100 ≤ m`) lies inside `Set.range Sum.inl`. -/
theorem fiveGluedGraph_triangles_in_gadget {m : ℕ} (hm : 100 ≤ m)
    (p₁ p₂ p₃ : Fin (gadgetOrder 5) ⊕ ((ZMod m × Fin 2) ⊕ Unit))
    (h12 : (fiveGluedGraph m).Adj p₁ p₂)
    (h23 : (fiveGluedGraph m).Adj p₂ p₃)
    (h31 : (fiveGluedGraph m).Adj p₃ p₁) :
    p₁ ∈ Set.range Sum.inl ∧ p₂ ∈ Set.range Sum.inl ∧ p₃ ∈ Set.range Sum.inl := by
  rcases p₁ with a₁ | x₁ <;> rcases p₂ with a₂ | x₂ <;> rcases p₃ with a₃ | x₃
  · exact ⟨⟨a₁, rfl⟩, ⟨a₂, rfl⟩, ⟨a₃, rfl⟩⟩
  · rw [fiveGluedGraph_adj_inl_inr] at h23
    rw [fiveGluedGraph_adj_inr_inl] at h31
    exact absurd (h31.1.trans h23.1.symm) (by simpa using h12.ne)
  · rw [fiveGluedGraph_adj_inl_inr] at h12
    rw [fiveGluedGraph_adj_inr_inl] at h23
    exact absurd (h12.1.trans h23.1.symm) (by simpa using h31.symm.ne)
  · rw [fiveGluedGraph_adj_inl_inr] at h12
    rw [fiveGluedGraph_adj_inr_inl] at h31
    exact absurd (h12.2.trans h31.2.symm) (by simpa using h23.ne)
  · rw [fiveGluedGraph_adj_inr_inl] at h12
    rw [fiveGluedGraph_adj_inl_inr] at h31
    exact absurd (h31.1.trans h12.1.symm) (by simpa using h23.symm.ne)
  · rw [fiveGluedGraph_adj_inr_inl] at h12
    rw [fiveGluedGraph_adj_inl_inr] at h23
    exact absurd (h12.2.trans h23.2.symm) (by simpa using h31.symm.ne)
  · rw [fiveGluedGraph_adj_inr_inl] at h23
    rw [fiveGluedGraph_adj_inl_inr] at h31
    exact absurd (h23.2.trans h31.2.symm) (by simpa using h12.symm.ne)
  · classical
    exfalso
    refine twoLayerSubdiv_cliqueFree_three hm {x₁, x₂, x₃} ?_
    rw [is3Clique_iff]
    exact ⟨x₁, x₂, x₃, fiveGluedGraph_adj_inr_inr.mp h12,
      (fiveGluedGraph_adj_inr_inr.mp h31).symm, fiveGluedGraph_adj_inr_inr.mp h23, rfl⟩

/-- Every induced `4`-cycle in `fiveGluedGraph m` (`100 ≤ m`) lies inside `Set.range Sum.inl`. -/
theorem fiveGluedGraph_cycleGraph_four_in_gadget {m : ℕ} (hm : 100 ≤ m)
    (f : cycleGraph 4 ↪g fiveGluedGraph m) :
    Set.range f ⊆ Set.range Sum.inl := by
  have h01 : (fiveGluedGraph m).Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
  have h12 : (fiveGluedGraph m).Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
  have h23 : (fiveGluedGraph m).Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
  have h30 : (fiveGluedGraph m).Adj (f 3) (f 0) := f.map_rel_iff.mpr (by decide)
  let c : (fiveGluedGraph m).Walk (f 0) (f 0) :=
    .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  have hc : c.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' (by simp [c]), by simp [c]⟩
  have hnot_mem :
      s(Sum.inl (gadgetDistinguished 5), Sum.inr (Sum.inr ())) ∉ c.edges :=
    (fiveGluedGraph_isBridge m).notMem_edges_of_isCycle hc
  have h01_ne : s(f 0, f 1) ≠ s(Sum.inl (gadgetDistinguished 5), Sum.inr (Sum.inr ())) :=
    fun heq ↦ hnot_mem (by simp [c, heq])
  have h12_ne : s(f 1, f 2) ≠ s(Sum.inl (gadgetDistinguished 5), Sum.inr (Sum.inr ())) :=
    fun heq ↦ hnot_mem (by simp [c, heq])
  have h23_ne : s(f 2, f 3) ≠ s(Sum.inl (gadgetDistinguished 5), Sum.inr (Sum.inr ())) :=
    fun heq ↦ hnot_mem (by simp [c, heq])
  have hl01 := fiveGluedGraph_isLeft_eq_of_adj_ne_bridge h01 h01_ne
  have hl12 := fiveGluedGraph_isLeft_eq_of_adj_ne_bridge h12 h12_ne
  have hl23 := fiveGluedGraph_isLeft_eq_of_adj_ne_bridge h23 h23_ne
  have hsame : ∀ i : Fin 4, (f i).isLeft = (f 0).isLeft := by
    intro i
    fin_cases i
    · rfl
    · exact hl01.symm
    · exact (hl01.trans hl12).symm
    · exact (hl01.trans (hl12.trans hl23)).symm
  cases hleft : (f 0).isLeft with
  | true =>
    rintro _ ⟨i, rfl⟩
    have hi := hsame i
    rw [hleft] at hi
    cases hfi : f i with
    | inl a => exact ⟨a, rfl⟩
    | inr x => simp [hfi] at hi
  | false =>
    exfalso
    have hinr : ∀ i : Fin 4, ∃ x, f i = Sum.inr x := by
      intro i
      cases hfi : f i with
      | inl a =>
        have hi := hsame i
        rw [hfi, hleft] at hi
        simp at hi
      | inr x => exact ⟨x, rfl⟩
    choose gFun hgFun using hinr
    let g : cycleGraph 4 ↪g twoLayerSubdiv m :=
      { toFun := gFun
        inj' := fun {i j} hij ↦ f.injective (by rw [hgFun i, hgFun j, hij])
        map_rel_iff' := fun {i j} ↦ by
          change (twoLayerSubdiv m).Adj (gFun i) (gFun j) ↔ (cycleGraph 4).Adj i j
          rw [← fiveGluedGraph_adj_inr_inr, ← hgFun i, ← hgFun j]
          exact f.map_rel_iff }
    exact (twoLayerSubdiv_isEmpty_cycleGraph_four hm).false g

/-- For `100 ≤ m`, `fiveGluedGraph m` is not bisectable. -/
theorem not_isBisectable_fiveGluedGraph {m : ℕ} (hm : 100 ≤ m) :
    ¬ IsBisectable (fiveGluedGraph m) :=
  not_isBisectable_of_gadget (by decide : 5 ≤ 5) ⟨fiveGluedGadgetIso m⟩
    (fiveGluedGraph_triangles_in_gadget hm)
    (fun _ f ↦ fiveGluedGraph_cycleGraph_four_in_gadget hm f)

/-- For `d = 5` and even `n ≥ 208`, there exists a connected `5`-regular non-bisectable simple
graph on `Fin n` (with decidable adjacency). -/
theorem exists_connected_regular_not_isBisectable_of_five
    {n : ℕ} (hn_even : Even n) (hn : 208 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 5 ∧ ¬ IsBisectable G := by
  let m := (n - 8) / 2
  obtain ⟨k, rfl⟩ := hn_even
  have hm : 100 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  have hcard : Fintype.card (Fin (gadgetOrder 5) ⊕ ((ZMod m × Fin 2) ⊕ Unit)) = k + k := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, ZMod.card,
      Fintype.card_fin, Fintype.card_unit, gadgetOrder_of_odd (by decide : Odd 5)]
    omega
  exact exists_overFin_connected_regular_not_isBisectable hcard
    (fiveGluedGraph_connected hm)
    (fiveGluedGraph_isRegularOfDegree hm)
    (not_isBisectable_fiveGluedGraph hm)

end FiveGluing

section MainTheorem

/-- Quantitative comparison for the even-degree order bound: `4 * d + 8 ≤ 2 * d ^ 2 + 200`. -/
theorem four_mul_add_eight_le_two_mul_sq_add_two_hundred (d : ℕ) :
    4 * d + 8 ≤ 2 * d ^ 2 + 200 := by
  zify
  nlinarith [sq_nonneg ((d : ℤ) - 1)]

/-- Quantitative comparison for the odd-degree order bound (`d ≥ 5`):
`2 * d ^ 2 - d + 3 ≤ 2 * d ^ 2 + 200`. -/
theorem two_mul_sq_sub_add_three_le_two_mul_sq_add_two_hundred {d : ℕ} (hd : 5 ≤ d) :
    2 * d ^ 2 - d + 3 ≤ 2 * d ^ 2 + 200 := by
  have hsq : 5 ≤ 2 * d ^ 2 := by nlinarith
  omega

/-- Quantitative comparison for the `d = 5` order bound (`d ≥ 5`): `208 ≤ 2 * d ^ 2 + 200`. -/
theorem two_hundred_eight_le_two_mul_sq_add_two_hundred {d : ℕ} (hd : 5 ≤ d) :
    208 ≤ 2 * d ^ 2 + 200 := by
  nlinarith

/-- For every `d ≥ 5` and every even `n ≥ 2 * d ^ 2 + 200`, there exists a connected `d`-regular
simple graph on `Fin n` (with decidable adjacency) that is not bisectable. -/
theorem exists_connected_regular_not_isBisectable_of_two_mul_sq_add_two_hundred_le
    {d n : ℕ} (hd : 5 ≤ d) (hn_even : Even n) (hn : 2 * d ^ 2 + 200 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree d ∧ ¬ IsBisectable G := by
  by_cases he : Even d
  · have hd6 : 6 ≤ d := by
      obtain ⟨k, rfl⟩ := he
      omega
    exact exists_connected_regular_not_isBisectable_of_even hd6 he
      ((four_mul_add_eight_le_two_mul_sq_add_two_hundred d).trans hn)
  · have ho : Odd d := Nat.not_even_iff_odd.mp he
    by_cases hd5 : d = 5
    · subst hd5
      exact exists_connected_regular_not_isBisectable_of_five hn_even
        ((two_hundred_eight_le_two_mul_sq_add_two_hundred hd).trans hn)
    · have hd7 : 7 ≤ d := by
        obtain ⟨k, rfl⟩ := ho
        omega
      exact exists_connected_regular_not_isBisectable_of_odd hd7 ho hn_even
        ((two_mul_sq_sub_add_three_le_two_mul_sq_add_two_hundred hd).trans hn)

/-- For every `d ≥ 5`, there exists an even `n` and a connected `d`-regular simple graph on
`Fin n` (with decidable adjacency) that is not bisectable. -/
theorem exists_even_order_connected_regular_not_isBisectable
    {d : ℕ} (hd : 5 ≤ d) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      Even n ∧ G.Connected ∧ G.IsRegularOfDegree d ∧ ¬ IsBisectable G := by
  have he : Even (2 * d ^ 2 + 200) := ⟨d ^ 2 + 100, by omega⟩
  obtain ⟨G, hdec, hconn, hreg, hnot⟩ :=
    exists_connected_regular_not_isBisectable_of_two_mul_sq_add_two_hundred_le hd he le_rfl
  exact ⟨2 * d ^ 2 + 200, G, hdec, he, hconn, hreg, hnot⟩

/-- For every `d ≥ 5`, there exists a finite connected `d`-regular simple graph of even order that
is not bisectable. -/
theorem exists_fintype_connected_regular_not_isBisectable
    {d : ℕ} (hd : 5 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Even (Fintype.card V) ∧ G.Connected ∧ G.IsRegularOfDegree d ∧ ¬ IsBisectable G := by
  obtain ⟨n, G, hdec, he, hconn, hreg, hnot⟩ :=
    exists_even_order_connected_regular_not_isBisectable hd
  exact ⟨Fin n, inferInstance, G, hdec, by simpa using he, hconn, hreg, hnot⟩

end MainTheorem

section NonVacuity

/-- Intended-domain non-vacuity check at `d = 5`, `n = 208` (`m = 100`): the bridge-glued graph
`fiveGluedGraph 100` has order `208`, is connected and `5`-regular, jointly satisfies all
hypotheses of `not_isBisectable_of_gadget`, and yields a `Fin 208` witness. -/
theorem nonvacuity_d5_order_208 :
    (Fintype.card (Fin (gadgetOrder 5) ⊕ ((ZMod 100 × Fin 2) ⊕ Unit)) = 208 ∧
      (fiveGluedGraph 100).Connected ∧
      (fiveGluedGraph 100).IsRegularOfDegree 5 ∧
      (fiveGluedGraph 100).IsBridge
        s(Sum.inl (gadgetDistinguished 5), Sum.inr (Sum.inr ())) ∧
      Nonempty ((fiveGluedGraph 100).induce (Set.range Sum.inl) ≃g gadgetGraph 5) ∧
      ¬ IsBisectable (fiveGluedGraph 100)) ∧
    ∃ (G : SimpleGraph (Fin 208)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 5 ∧ ¬ IsBisectable G := by
  refine ⟨⟨?_, fiveGluedGraph_connected (by decide), fiveGluedGraph_isRegularOfDegree (by decide),
    fiveGluedGraph_isBridge 100, ⟨fiveGluedGadgetIso 100⟩,
    not_isBisectable_fiveGluedGraph (by decide)⟩, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, ZMod.card,
      Fintype.card_fin, Fintype.card_unit, gadgetOrder_of_odd (by decide : Odd 5)]
  · exact exists_connected_regular_not_isBisectable_of_five ⟨104, rfl⟩ (by decide)

/-- Intended-domain non-vacuity check at `d = 6`, `n = 32` (`m = 25`): the even circulant-glued
graph `evenGluedGraph 6 25 _` has order `32`, is connected and `6`-regular, jointly satisfies all
hypotheses of `not_isBisectable_of_gadget`, and yields a `Fin 32` witness. -/
theorem nonvacuity_d6_order_32 :
    (Fintype.card (Fin (gadgetOrder 6) ⊕ ZMod 25) = 32 ∧
      (evenGluedGraph 6 25 (by decide)).Connected ∧
      (evenGluedGraph 6 25 (by decide)).IsRegularOfDegree 6 ∧
      Nonempty ((evenGluedGraph 6 25 (by decide)).induce (Set.range Sum.inl) ≃g gadgetGraph 6) ∧
      ¬ IsBisectable (evenGluedGraph 6 25 (by decide))) ∧
    ∃ (G : SimpleGraph (Fin 32)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 6 ∧ ¬ IsBisectable G := by
  refine ⟨⟨?_, evenGluedGraph_connected (by decide) (by decide),
    evenGluedGraph_isRegularOfDegree (by decide) (by decide) (by decide),
    ⟨evenGluedGadgetIso 6 25 (by decide)⟩,
    not_isBisectable_evenGluedGraph (by decide) (by decide)⟩, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, ZMod.card, gadgetOrder_of_even (by decide : Even 6)]
  · exact exists_connected_regular_not_isBisectable_of_even (by decide) (by decide) (by decide)

/-- Intended-domain non-vacuity check at `d = 7`, `n = 94` (`m = 84`): there exists an induced
matching `M` of size `3` such that `oddGluedGraph 7 84 M` has order `94`, is connected and
`7`-regular, jointly satisfies all hypotheses of `not_isBisectable_of_gadget`, and yields a
`Fin 94` witness. -/
theorem nonvacuity_d7_order_94 :
    (∃ M : Finset (Sym2 (ZMod 84)),
      M.card = 3 ∧
      Fintype.card (Fin (gadgetOrder 7) ⊕ Option (ZMod 84)) = 94 ∧
      (oddGluedGraph 7 84 M).Connected ∧
      (oddGluedGraph 7 84 M).IsRegularOfDegree 7 ∧
      Nonempty ((oddGluedGraph 7 84 M).induce (Set.range Sum.inl) ≃g gadgetGraph 7) ∧
      ¬ IsBisectable (oddGluedGraph 7 84 M)) ∧
    ∃ (G : SimpleGraph (Fin 94)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 7 ∧ ¬ IsBisectable G := by
  obtain ⟨M, hM_card, hM_edges, hM_disj⟩ :=
    oddCirculant_exists_inducedMatching (d := 7) (m := 84)
      (by decide) (by decide) ⟨42, rfl⟩ (by decide)
  have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : Fintype.card (Fin (gadgetOrder 7) ⊕ Option (ZMod 84)) = 94 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_option, ZMod.card,
      gadgetOrder_of_odd (by decide : Odd 7)]
  refine ⟨⟨M, hM_card, hcard,
    oddGluedGraph_connected (by decide) ⟨42, rfl⟩ (by decide) hM_ne,
    oddGluedGraph_isRegularOfDegree (by decide) (by decide) ⟨42, rfl⟩ (by decide)
      hM_card hM_edges hM_disj,
    ⟨oddGluedGadgetIso 7 84 M⟩,
    not_isBisectable_oddGluedGraph (by decide) ⟨42, rfl⟩ (by decide) hM_disj⟩, ?_⟩
  exact exists_connected_regular_not_isBisectable_of_odd
    (by decide) (by decide) ⟨47, rfl⟩ (by decide)

end NonVacuity

end Papers.arxiv_2610_35274
