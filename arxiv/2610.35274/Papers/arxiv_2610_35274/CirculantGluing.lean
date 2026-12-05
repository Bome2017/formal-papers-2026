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

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2610_35274.Circulant
public import Papers.arxiv_2610_35274.Defs
public import Papers.arxiv_2610_35274.Gadget

import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Linarith

/-!
# Circulant Gluing Constructions for Even `d ≥ 6` and Odd `d ≥ 7`

This module formalizes the even-degree (`d ≥ 6`, `4 * d + 8 ≤ n`) and odd-degree
(`d ≥ 7`, `Even n`, `2 * d ^ 2 - d + 3 ≤ n`) glued constructions in Theorem `thm:main` of
Elie Feinsilber's *Regular Graphs Without Isomorphic Bisections* (`arXiv:2610.35274`).

Both constructions attach the odd-order dense gadget `gadgetGraph d` (`W_d`) to a connected
triangle-free `d`-regular circulant graph so that every triangle of the resulting `d`-regular
connected graph lies inside the induced copy of `W_d`, invoke `not_isBisectable_of_gadget`, and
transport the resulting graph to `Fin n`.

All declarations compile under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-2610.35274».Iso.isRegularOfDegree_iff` and
  `Papers.«arxiv-2610.35274».exists_overFin_connected_regular_not_isBisectable`: isomorphism
  invariance of regularity and transport of finite connected regular non-bisectable graphs to
  `Fin n`.
* `Papers.«arxiv-2610.35274».evenGluedGraph`: the graph obtained from `gadgetGraph d` and the
  even-degree circulant graph on `ZMod m` by deleting one circulant edge and adding two cross
  edges, together with `evenGluedGraph_connected`, `evenGluedGraph_isRegularOfDegree`,
  `evenGluedGraph_triangles_in_gadget`, `not_isBisectable_evenGluedGraph`, and
  `exists_connected_regular_not_isBisectable_of_even`.
* `Papers.«arxiv-2610.35274».matchingEndpoints` and `Papers.«arxiv-2610.35274».oddGluedGraph`:
  the graph obtained from `gadgetGraph d`, a new hub vertex, and the odd-degree circulant graph on
  `ZMod m` with an induced matching `M` deleted, together with `oddGluedGraph_connected`,
  `oddGluedGraph_isRegularOfDegree`, `oddGluedGraph_triangles_in_gadget`,
  `not_isBisectable_oddGluedGraph`, and `exists_connected_regular_not_isBisectable_of_odd`.

## Source correspondence

Corresponds to `main.tex`:
* Even-degree case of `thm:main` (L209–216): `evenCirculantTarget`, `evenGluedGraph`,
  `evenGluedGadgetIso`, `evenGluedGraph_connected`, `evenGluedGraph_isRegularOfDegree`,
  `evenGluedGraph_triangles_in_gadget`, `not_isBisectable_evenGluedGraph`,
  `exists_connected_regular_not_isBisectable_of_even`.
* Odd-degree case of `thm:main` (L218–227): `matchingEndpoints`, `oddGluedGraph`,
  `oddGluedGadgetIso`, `oddGluedGraph_connected`, `oddGluedGraph_isRegularOfDegree`,
  `oddGluedGraph_triangles_in_gadget`, `not_isBisectable_oddGluedGraph`,
  `exists_connected_regular_not_isBisectable_of_odd`.
-/

public section

namespace Papers.arxiv_2610_35274

open SimpleGraph

section IsoTransfer

/-- Graph isomorphism preserves `d`-regularity. -/
theorem Iso.isRegularOfDegree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [LocallyFinite G] [LocallyFinite H] (f : G ≃g H) {d : ℕ} :
    G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d := by
  constructor
  · intro h y
    rw [← f.apply_symm_apply y, f.degree_eq, h (f.symm y)]
  · intro h x
    rw [← f.degree_eq x, h (f x)]

/-- Transporting a finite connected `d`-regular non-bisectable graph of cardinality `n` along
`SimpleGraph.overFinIso` produces a connected `d`-regular non-bisectable graph on `Fin n`. -/
theorem exists_overFin_connected_regular_not_isBisectable
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d n : ℕ} (hc : Fintype.card V = n)
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) (hnot : ¬ IsBisectable G) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.IsRegularOfDegree d ∧ ¬ IsBisectable H := by
  classical
  refine ⟨G.overFin hc, inferInstance, ?_, ?_, ?_⟩
  · exact (G.overFinIso hc).connected_iff.mp hconn
  · exact (Iso.isRegularOfDegree_iff (G.overFinIso hc)).mp hreg
  · exact fun h ↦ hnot ((Iso.isBisectable_iff (G.overFinIso hc)).mpr h)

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

private lemma degree_sum_option_eq {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph (A ⊕ Option B)) [DecidableRel G.Adj] (p : A ⊕ Option B) :
    G.degree p =
      (Finset.univ.filter (fun a : A ↦ G.Adj p (Sum.inl a))).card +
        ((if G.Adj p (Sum.inr none) then 1 else 0) +
          (Finset.univ.filter (fun b : B ↦ G.Adj p (Sum.inr (some b)))).card) := by
  rw [degree_sum_eq]
  congr 1
  rw [Finset.card_filter, Fintype.sum_option, ← Finset.card_filter]

end IsoTransfer

section EvenGluing

/-- The residue `m / 3 + 1` in `ZMod m`, paired with `0` to form the deleted circulant edge in
the even-degree gluing construction. -/
def evenCirculantTarget (m : ℕ) : ZMod m :=
  ((m / 3 + 1 : ℕ) : ZMod m)

/-- Definitional expansion of `evenCirculantTarget`. -/
theorem evenCirculantTarget_def (m : ℕ) :
    evenCirculantTarget m = ((m / 3 + 1 : ℕ) : ZMod m) := by
  rfl

private lemma evenCirculantTarget_mem {m d : ℕ} (hd : 2 ≤ d) :
    evenCirculantTarget m ∈ evenCirculantFinset m d := by
  rw [evenCirculantTarget_def, mem_evenCirculantFinset_iff]
  exact ⟨m / 3 + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl rfl⟩

private lemma zero_ne_evenCirculantTarget {m d : ℕ} (hd : 2 ≤ d) (hm : 3 * d + 7 ≤ m) :
    (0 : ZMod m) ≠ evenCirculantTarget m := by
  intro h
  have hmem : (0 : ZMod m) ∈ circulantMiddleInterval m := by
    rw [h]
    exact evenCirculantFinset_subset hm (evenCirculantTarget_mem hd)
  exact zero_notMem_circulantMiddleInterval (by omega) hmem

private lemma evenCirculant_adj_zero_target {m d : ℕ} (hd : 2 ≤ d) (hm : 3 * d + 7 ≤ m) :
    (circulantGraph (evenCirculantFinset m d : Set (ZMod m))).Adj 0 (evenCirculantTarget m) := by
  rw [circulantGraph_adj]
  refine ⟨zero_ne_evenCirculantTarget hd hm, Or.inr ?_⟩
  simpa using evenCirculantTarget_mem hd

/-- The even-degree glued graph on `Fin (gadgetOrder d) ⊕ ZMod m`: disjoint union of
`gadgetGraph d` and the even circulant graph with edge `{0, m / 3 + 1}` removed, joined by edges
from `gadgetDistinguished d` to `0` and from `gadgetSecond d hd` to `m / 3 + 1`. -/
def evenGluedGraph (d m : ℕ) (hd : 2 ≤ d) :
    SimpleGraph (Fin (gadgetOrder d) ⊕ ZMod m) where
  Adj p q :=
    match p, q with
    | Sum.inl a, Sum.inl b => (gadgetGraph d).Adj a b
    | Sum.inl a, Sum.inr z =>
        (a = gadgetDistinguished d ∧ z = 0) ∨
          (a = gadgetSecond d hd ∧ z = evenCirculantTarget m)
    | Sum.inr z, Sum.inl a =>
        (a = gadgetDistinguished d ∧ z = 0) ∨
          (a = gadgetSecond d hd ∧ z = evenCirculantTarget m)
    | Sum.inr z₁, Sum.inr z₂ =>
        (circulantGraph (evenCirculantFinset m d : Set (ZMod m))).Adj z₁ z₂ ∧
          s(z₁, z₂) ≠ s(0, evenCirculantTarget m)
  symm := ⟨fun p q h ↦ by
    rcases p with a | z₁ <;> rcases q with b | z₂
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, fun heq ↦ h.2 (Sym2.eq_swap.trans heq)⟩⟩
  loopless := ⟨fun p h ↦ by
    rcases p with a | z
    · exact (gadgetGraph d).loopless.irrefl a h
    · exact (circulantGraph _).loopless.irrefl z h.1⟩

/-- Adjacency inside the gadget part of `evenGluedGraph`. -/
@[simp]
theorem evenGluedGraph_adj_inl_inl {d m : ℕ} {hd : 2 ≤ d}
    {a b : Fin (gadgetOrder d)} :
    (evenGluedGraph d m hd).Adj (Sum.inl a) (Sum.inl b) ↔ (gadgetGraph d).Adj a b :=
  Iff.rfl

/-- Cross-part adjacency from `Fin (gadgetOrder d)` to `ZMod m` in `evenGluedGraph`. -/
@[simp]
theorem evenGluedGraph_adj_inl_inr {d m : ℕ} {hd : 2 ≤ d}
    {a : Fin (gadgetOrder d)} {z : ZMod m} :
    (evenGluedGraph d m hd).Adj (Sum.inl a) (Sum.inr z) ↔
      (a = gadgetDistinguished d ∧ z = 0) ∨
        (a = gadgetSecond d hd ∧ z = evenCirculantTarget m) :=
  Iff.rfl

/-- Cross-part adjacency from `ZMod m` to `Fin (gadgetOrder d)` in `evenGluedGraph`. -/
@[simp]
theorem evenGluedGraph_adj_inr_inl {d m : ℕ} {hd : 2 ≤ d}
    {z : ZMod m} {a : Fin (gadgetOrder d)} :
    (evenGluedGraph d m hd).Adj (Sum.inr z) (Sum.inl a) ↔
      (a = gadgetDistinguished d ∧ z = 0) ∨
        (a = gadgetSecond d hd ∧ z = evenCirculantTarget m) :=
  Iff.rfl

/-- Adjacency inside the circulant part of `evenGluedGraph`. -/
@[simp]
theorem evenGluedGraph_adj_inr_inr {d m : ℕ} {hd : 2 ≤ d} {z₁ z₂ : ZMod m} :
    (evenGluedGraph d m hd).Adj (Sum.inr z₁) (Sum.inr z₂) ↔
      (circulantGraph (evenCirculantFinset m d : Set (ZMod m))).Adj z₁ z₂ ∧
        s(z₁, z₂) ≠ s(0, evenCirculantTarget m) :=
  Iff.rfl

instance instDecidableRelEvenGluedGraph (d m : ℕ) (hd : 2 ≤ d) :
    DecidableRel (evenGluedGraph d m hd).Adj
  | Sum.inl _, Sum.inl _ => decidable_of_iff' _ evenGluedGraph_adj_inl_inl
  | Sum.inl _, Sum.inr _ => decidable_of_iff' _ evenGluedGraph_adj_inl_inr
  | Sum.inr _, Sum.inl _ => decidable_of_iff' _ evenGluedGraph_adj_inr_inl
  | Sum.inr _, Sum.inr _ => decidable_of_iff' _ evenGluedGraph_adj_inr_inr

/-- Canonical graph embedding of `gadgetGraph d` into `evenGluedGraph d m hd` via `Sum.inl`. -/
def evenGluedGadgetEmbedding (d m : ℕ) (hd : 2 ≤ d) :
    gadgetGraph d ↪g evenGluedGraph d m hd where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- The subgraph of `evenGluedGraph d m hd` induced by `Set.range Sum.inl` is isomorphic to
`gadgetGraph d`. -/
noncomputable def evenGluedGadgetIso (d m : ℕ) (hd : 2 ≤ d) :
    (evenGluedGraph d m hd).induce (Set.range Sum.inl) ≃g gadgetGraph d :=
  (evenGluedGadgetEmbedding d m hd).isoInduceRange.symm

/-- For `6 ≤ d` and `3 * d + 7 ≤ m`, `evenGluedGraph d m hd` is connected. -/
theorem evenGluedGraph_connected {d m : ℕ} (hd6 : 6 ≤ d) (hm : 3 * d + 7 ≤ m) :
    (evenGluedGraph d m (by omega)).Connected := by
  let hd : 2 ≤ d := by omega
  let G := evenGluedGraph d m hd
  let u := gadgetDistinguished d
  let v := gadgetSecond d hd
  let y := evenCirculantTarget m
  have hgconn : (gadgetGraph d).Connected := gadgetGraph_connected (by omega)
  have hreach_inl : ∀ a b : Fin (gadgetOrder d), G.Reachable (Sum.inl a) (Sum.inl b) :=
    fun a b ↦ reachable_of_adj_imp Sum.inl (fun h ↦ (evenGluedGraph_adj_inl_inl.mpr h).reachable)
      (hgconn.preconnected a b)
  have hadj_u0 : G.Adj (Sum.inl u) (Sum.inr 0) :=
    evenGluedGraph_adj_inl_inr.mpr (Or.inl ⟨rfl, rfl⟩)
  have hadj_vy : G.Adj (Sum.inl v) (Sum.inr y) :=
    evenGluedGraph_adj_inl_inr.mpr (Or.inr ⟨rfl, rfl⟩)
  have hreach_0y : G.Reachable (Sum.inr 0) (Sum.inr y) :=
    hadj_u0.symm.reachable.trans ((hreach_inl u v).trans hadj_vy.reachable)
  have hstep_C : ∀ {z₁ z₂ : ZMod m},
      (circulantGraph (evenCirculantFinset m d : Set (ZMod m))).Adj z₁ z₂ →
        G.Reachable (Sum.inr z₁) (Sum.inr z₂) := by
    intro z₁ z₂ hadj
    by_cases hne : s(z₁, z₂) = s(0, y)
    · rcases Sym2.eq_iff.mp hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach_0y
      · exact hreach_0y.symm
    · exact (evenGluedGraph_adj_inr_inr.mpr ⟨hadj, hne⟩).reachable
  have hcconn := evenCirculant_connected hd6 hm
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl u, ?_⟩
  rintro (a | z)
  · exact hreach_inl u a
  · exact hadj_u0.reachable.trans
      (reachable_of_adj_imp Sum.inr hstep_C (hcconn.preconnected 0 z))

private lemma degree_evenGluedGraph_inl {d m : ℕ} [NeZero m] (hd : 2 ≤ d) (he : Even d)
    (a : Fin (gadgetOrder d)) :
    (evenGluedGraph d m hd).degree (Sum.inl a) = d := by
  rw [degree_sum_eq]
  have h1 : (Finset.univ.filter (fun b ↦ (evenGluedGraph d m hd).Adj (Sum.inl a) (Sum.inl b))).card
      = (gadgetGraph d).degree a := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; rfl
  rw [h1]
  have hne10 : gadgetSecond d hd ≠ gadgetDistinguished d := gadgetSecond_ne_distinguished d hd
  by_cases ha0 : a = gadgetDistinguished d
  · subst ha0
    have h2 : Finset.univ.filter
        (fun z : ZMod m ↦ (evenGluedGraph d m hd).Adj (Sum.inl (gadgetDistinguished d)) (Sum.inr z))
        = {0} := by ext z; simp [hne10.symm]
    rw [h2, Finset.card_singleton, degree_gadgetGraph_distinguished hd]; omega
  · by_cases ha1 : a = gadgetSecond d hd
    · subst ha1
      have h2 : Finset.univ.filter
          (fun z : ZMod m ↦ (evenGluedGraph d m hd).Adj (Sum.inl (gadgetSecond d hd)) (Sum.inr z))
          = {evenCirculantTarget m} := by ext z; simp [hne10]
      rw [h2, Finset.card_singleton, degree_gadgetGraph_second_of_even hd he]; omega
    · have h2 : Finset.univ.filter
          (fun z : ZMod m ↦ (evenGluedGraph d m hd).Adj (Sum.inl a) (Sum.inr z)) = ∅ := by
        ext z; simp [ha0, ha1]
      rw [h2, Finset.card_empty, add_zero, degree_gadgetGraph_eq_of_even hd he ha0 ha1]

private lemma degree_evenGluedGraph_inr {d m : ℕ} [NeZero m] (hd : 2 ≤ d) (he : Even d)
    (hm : 3 * d + 7 ≤ m) (z : ZMod m) :
    (evenGluedGraph d m hd).degree (Sum.inr z) = d := by
  rw [degree_sum_eq]
  let C := circulantGraph (evenCirculantFinset m d : Set (ZMod m))
  let y := evenCirculantTarget m
  have h0y : (0 : ZMod m) ≠ y := zero_ne_evenCirculantTarget hd hm
  have hadj0y : C.Adj 0 y := evenCirculant_adj_zero_target hd hm
  have hcreg : C.IsRegularOfDegree d := evenCirculant_isRegularOfDegree he hm
  by_cases hz0 : z = 0
  · subst hz0
    have h1 : Finset.univ.filter (fun a ↦ (evenGluedGraph d m hd).Adj (Sum.inr 0) (Sum.inl a)) =
        {gadgetDistinguished d} := by ext a; simp [y, h0y]
    have h2 : Finset.univ.filter (fun w ↦ (evenGluedGraph d m hd).Adj (Sum.inr 0) (Sum.inr w)) =
        (C.neighborFinset 0).erase y := by
      ext w
      simp only [C, y, Finset.mem_filter, Finset.mem_univ, true_and, evenGluedGraph_adj_inr_inr,
        Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun ⟨hw, hne⟩ ↦ ⟨fun hwy ↦ hne (by rw [hwy]), hw⟩, fun ⟨hwy, hw⟩ ↦ ⟨hw, ?_⟩⟩
      rintro heq; rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h10, _⟩
      · exact hwy rfl
      · exact h0y h10
    have hy_mem : y ∈ C.neighborFinset 0 := (mem_neighborFinset C 0 y).mpr hadj0y
    have hdeg0 : C.degree 0 = d := hcreg 0
    rw [h1, h2, Finset.card_singleton, Finset.card_erase_of_mem hy_mem,
      card_neighborFinset_eq_degree, hdeg0]; omega
  · by_cases hzy : z = y
    · subst hzy
      have h1 : Finset.univ.filter (fun a ↦ (evenGluedGraph d m hd).Adj (Sum.inr y) (Sum.inl a)) =
          {gadgetSecond d hd} := by ext a; simp [y, h0y.symm]
      have h2 : Finset.univ.filter (fun w ↦ (evenGluedGraph d m hd).Adj (Sum.inr y) (Sum.inr w)) =
          (C.neighborFinset y).erase 0 := by
        ext w
        simp only [C, y, Finset.mem_filter, Finset.mem_univ, true_and, evenGluedGraph_adj_inr_inr,
          Finset.mem_erase, mem_neighborFinset]
        refine ⟨fun ⟨hw, hne⟩ ↦ ⟨fun hw0 ↦ hne (by rw [hw0]; exact Sym2.eq_swap), hw⟩,
          fun ⟨hw0, hw⟩ ↦ ⟨hw, ?_⟩⟩
        rintro heq; rcases Sym2.eq_iff.mp heq with ⟨hy0, _⟩ | ⟨_, rfl⟩
        · exact h0y hy0.symm
        · exact hw0 rfl
      have h0_mem : (0 : ZMod m) ∈ C.neighborFinset y :=
        (mem_neighborFinset C y 0).mpr hadj0y.symm
      have hdegy : C.degree y = d := hcreg y
      rw [h1, h2, Finset.card_singleton, Finset.card_erase_of_mem h0_mem,
        card_neighborFinset_eq_degree, hdegy]; omega
    · have h1 : Finset.univ.filter (fun a ↦ (evenGluedGraph d m hd).Adj (Sum.inr z) (Sum.inl a)) =
          ∅ := by ext a; simp [y, hz0, hzy]
      have h2 : Finset.univ.filter (fun w ↦ (evenGluedGraph d m hd).Adj (Sum.inr z) (Sum.inr w)) =
          C.neighborFinset z := by
        ext w
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, evenGluedGraph_adj_inr_inr,
          mem_neighborFinset, and_iff_left_iff_imp]
        rintro _ heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hz0 rfl
        · exact hzy rfl
      rw [h1, h2, Finset.card_empty, zero_add, card_neighborFinset_eq_degree, hcreg z]

/-- For `2 ≤ d`, `Even d`, and `3 * d + 7 ≤ m`, `evenGluedGraph d m hd` is `d`-regular. -/
theorem evenGluedGraph_isRegularOfDegree {d m : ℕ} [NeZero m] (hd : 2 ≤ d) (he : Even d)
    (hm : 3 * d + 7 ≤ m) :
    (evenGluedGraph d m hd).IsRegularOfDegree d := by
  rintro (a | z)
  · exact degree_evenGluedGraph_inl hd he a
  · exact degree_evenGluedGraph_inr hd he hm z

private lemma not_evenGluedGraph_common_neighbor {d m : ℕ} (hd : 2 ≤ d) (hm : 3 * d + 7 ≤ m)
    {a : Fin (gadgetOrder d)} {z : ZMod m}
    (hadj : (evenGluedGraph d m hd).Adj (Sum.inl a) (Sum.inr z))
    (q : Fin (gadgetOrder d) ⊕ ZMod m) :
    ¬ ((evenGluedGraph d m hd).Adj (Sum.inl a) q ∧
      (evenGluedGraph d m hd).Adj (Sum.inr z) q) := by
  have h0y : (0 : ZMod m) ≠ evenCirculantTarget m := zero_ne_evenCirculantTarget hd hm
  have hne10 : gadgetSecond d hd ≠ gadgetDistinguished d := gadgetSecond_ne_distinguished d hd
  rw [evenGluedGraph_adj_inl_inr] at hadj
  rintro ⟨h1, h2⟩
  cases q with
  | inl b =>
    rw [evenGluedGraph_adj_inl_inl] at h1
    rw [evenGluedGraph_adj_inr_inl] at h2
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, hzb⟩ | ⟨rfl, hzb⟩
    · exact h1.ne rfl
    · exact h0y hzb
    · exact h0y.symm hzb
    · exact h1.ne rfl
  | inr w =>
    rw [evenGluedGraph_adj_inl_inr] at h1
    rw [evenGluedGraph_adj_inr_inr] at h2
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h1 with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
    · exact h2.1.ne rfl
    · exact hne10.symm ha
    · exact hne10 ha
    · exact h2.1.ne rfl

/-- Every triangle in `evenGluedGraph d m hd` (`3 * d + 7 ≤ m`) is contained in the gadget vertex
set `Set.range Sum.inl`. -/
theorem evenGluedGraph_triangles_in_gadget {d m : ℕ} (hd : 2 ≤ d) (hm : 3 * d + 7 ≤ m)
    (p₁ p₂ p₃ : Fin (gadgetOrder d) ⊕ ZMod m)
    (h12 : (evenGluedGraph d m hd).Adj p₁ p₂)
    (h23 : (evenGluedGraph d m hd).Adj p₂ p₃)
    (h31 : (evenGluedGraph d m hd).Adj p₃ p₁) :
    p₁ ∈ Set.range Sum.inl ∧ p₂ ∈ Set.range Sum.inl ∧ p₃ ∈ Set.range Sum.inl := by
  rcases p₁ with a₁ | z₁
  · rcases p₂ with a₂ | z₂
    · rcases p₃ with a₃ | z₃
      · exact ⟨⟨a₁, rfl⟩, ⟨a₂, rfl⟩, ⟨a₃, rfl⟩⟩
      · exact (not_evenGluedGraph_common_neighbor hd hm h31.symm (Sum.inl a₂)
          ⟨h12, h23.symm⟩).elim
    · exact (not_evenGluedGraph_common_neighbor hd hm h12 p₃ ⟨h31.symm, h23⟩).elim
  · rcases p₂ with a₂ | z₂
    · exact (not_evenGluedGraph_common_neighbor hd hm h12.symm p₃ ⟨h23, h31.symm⟩).elim
    · rcases p₃ with a₃ | z₃
      · exact (not_evenGluedGraph_common_neighbor hd hm h31 (Sum.inr z₂) ⟨h23.symm, h12⟩).elim
      · classical
        exfalso
        refine evenCirculant_cliqueFree_three hm {z₁, z₂, z₃} ?_
        rw [is3Clique_iff]
        exact ⟨z₁, z₂, z₃, h12.1, h31.1.symm, h23.1, rfl⟩

/-- For `6 ≤ d` and `3 * d + 7 ≤ m`, `evenGluedGraph d m hd` is not bisectable. -/
theorem not_isBisectable_evenGluedGraph {d m : ℕ} (hd6 : 6 ≤ d) (hm : 3 * d + 7 ≤ m) :
    ¬ IsBisectable (evenGluedGraph d m (by omega)) :=
  not_isBisectable_of_gadget (by omega) ⟨evenGluedGadgetIso d m (by omega)⟩
    (evenGluedGraph_triangles_in_gadget (by omega) hm) (fun hd5 ↦ absurd hd5 (by omega))

/-- For even `d ≥ 6` and `4 * d + 8 ≤ n`, there exists a connected `d`-regular non-bisectable
simple graph on `Fin n` (with decidable adjacency). Note that `Even n` is not required for this
construction. -/
theorem exists_connected_regular_not_isBisectable_of_even
    {d n : ℕ} (hd : 6 ≤ d) (he : Even d) (hn : 4 * d + 8 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree d ∧ ¬ IsBisectable G := by
  let m := n - d - 1
  have hm : 3 * d + 7 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  have hcard : Fintype.card (Fin (gadgetOrder d) ⊕ ZMod m) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, ZMod.card, gadgetOrder_of_even he]
    omega
  exact exists_overFin_connected_regular_not_isBisectable hcard
    (evenGluedGraph_connected hd hm)
    (evenGluedGraph_isRegularOfDegree (by omega) he hm)
    (not_isBisectable_evenGluedGraph hd hm)

end EvenGluing

section OddGluing

/-- The finset of vertices in `ZMod m` incident to at least one edge of `M`. -/
def matchingEndpoints {m : ℕ} (M : Finset (Sym2 (ZMod m))) : Finset (ZMod m) :=
  M.biUnion Sym2.toFinset

/-- Definitional expansion of `matchingEndpoints`. -/
theorem matchingEndpoints_def {m : ℕ} (M : Finset (Sym2 (ZMod m))) :
    matchingEndpoints M = M.biUnion Sym2.toFinset := by
  rfl

/-- Membership characterization for `matchingEndpoints M`. -/
@[simp]
theorem mem_matchingEndpoints_iff {m : ℕ} {M : Finset (Sym2 (ZMod m))} {z : ZMod m} :
    z ∈ matchingEndpoints M ↔ ∃ e ∈ M, z ∈ e := by
  simp [matchingEndpoints]

private lemma card_matchingEndpoints {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m)}
    [DecidableRel G.Adj] {M : Finset (Sym2 (ZMod m))}
    (hM_edges : ∀ e ∈ M, e ∈ G.edgeFinset)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u ∈ e₁, ∀ v ∈ e₂, u ≠ v ∧ ¬ G.Adj u v) :
    (matchingEndpoints M).card = 2 * M.card := by
  have hpw : (M : Set (Sym2 (ZMod m))).PairwiseDisjoint Sym2.toFinset := fun e₁ he₁ e₂ he₂ hne ↦
    Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
      (hM_disj e₁ he₁ e₂ he₂ hne z (Sym2.mem_toFinset.mp hz₁)
        z (Sym2.mem_toFinset.mp hz₂)).1 rfl
  rw [matchingEndpoints_def, Finset.card_biUnion hpw]
  calc
    ∑ e ∈ M, e.toFinset.card = ∑ _ ∈ M, 2 :=
      Finset.sum_congr rfl fun e he ↦ G.card_toFinset_mem_edgeFinset ⟨e, hM_edges e he⟩
    _ = M.card * 2 := Finset.sum_const_nat fun _ _ ↦ rfl
    _ = 2 * M.card := Nat.mul_comm _ _

private lemma exists_partner_of_mem_matchingEndpoints {m : ℕ} [NeZero m]
    {G : SimpleGraph (ZMod m)} [DecidableRel G.Adj] {M : Finset (Sym2 (ZMod m))}
    (hM_edges : ∀ e ∈ M, e ∈ G.edgeFinset)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u ∈ e₁, ∀ v ∈ e₂, u ≠ v ∧ ¬ G.Adj u v)
    {z : ZMod m} (hz : z ∈ matchingEndpoints M) :
    ∃ z' : ZMod m, G.Adj z z' ∧ s(z, z') ∈ M ∧ ∀ w : ZMod m, s(z, w) ∈ M → w = z' := by
  obtain ⟨e, he, hze⟩ := mem_matchingEndpoints_iff.mp hz
  obtain ⟨a, b⟩ := e
  have hab : G.Adj a b := mem_edgeFinset.mp (hM_edges s(a, b) he)
  have hpartner : ∃ z' : ZMod m, G.Adj z z' ∧ s(z, z') ∈ M := by
    rcases Sym2.mem_iff.mp hze with rfl | rfl
    · exact ⟨b, hab, he⟩
    · exact ⟨a, hab.symm, by rwa [Sym2.eq_swap]⟩
  obtain ⟨z', hadj, hmem⟩ := hpartner
  refine ⟨z', hadj, hmem, fun w hw ↦ ?_⟩
  have heq : s(z, w) = s(z, z') := by
    by_contra hne
    exact (hM_disj s(z, w) hw s(z, z') hmem hne z (Sym2.mem_mk_left z w)
      z (Sym2.mem_mk_left z z')).1 rfl
  rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hzz', _⟩
  · rfl
  · exact absurd hzz' hadj.ne

/-- The odd-degree glued graph on `Fin (gadgetOrder d) ⊕ Option (ZMod m)`: disjoint union of
`gadgetGraph d`, a new hub vertex `Sum.inr none`, and the odd circulant graph on `ZMod m` with
an edge set `M` removed, where the hub is joined to `gadgetDistinguished d` and to every endpoint
in `matchingEndpoints M`. -/
def oddGluedGraph (d m : ℕ) (M : Finset (Sym2 (ZMod m))) :
    SimpleGraph (Fin (gadgetOrder d) ⊕ Option (ZMod m)) where
  Adj p q :=
    match p, q with
    | Sum.inl a, Sum.inl b => (gadgetGraph d).Adj a b
    | Sum.inl a, Sum.inr none => a = gadgetDistinguished d
    | Sum.inl _, Sum.inr (some _) => False
    | Sum.inr none, Sum.inl a => a = gadgetDistinguished d
    | Sum.inr (some _), Sum.inl _ => False
    | Sum.inr none, Sum.inr none => False
    | Sum.inr none, Sum.inr (some z) => z ∈ matchingEndpoints M
    | Sum.inr (some z), Sum.inr none => z ∈ matchingEndpoints M
    | Sum.inr (some z₁), Sum.inr (some z₂) =>
        (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Adj z₁ z₂ ∧ s(z₁, z₂) ∉ M
  symm := ⟨fun p q h ↦ by
    rcases p with a | (_ | z₁) <;> rcases q with b | (_ | z₂)
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, fun hmem ↦ h.2 (Sym2.eq_swap ▸ hmem)⟩⟩
  loopless := ⟨fun p h ↦ by
    rcases p with a | (_ | z)
    · exact (gadgetGraph d).loopless.irrefl a h
    · exact h
    · exact (circulantGraph _).loopless.irrefl z h.1⟩

/-- Adjacency inside the gadget part of `oddGluedGraph`. -/
@[simp]
theorem oddGluedGraph_adj_inl_inl {d m : ℕ} {M : Finset (Sym2 (ZMod m))}
    {a b : Fin (gadgetOrder d)} :
    (oddGluedGraph d m M).Adj (Sum.inl a) (Sum.inl b) ↔ (gadgetGraph d).Adj a b :=
  Iff.rfl

/-- Adjacency between the gadget part and the hub `Sum.inr none` in `oddGluedGraph`. -/
@[simp]
theorem oddGluedGraph_adj_inl_inr_none {d m : ℕ} {M : Finset (Sym2 (ZMod m))}
    {a : Fin (gadgetOrder d)} :
    (oddGluedGraph d m M).Adj (Sum.inl a) (Sum.inr none) ↔ a = gadgetDistinguished d :=
  Iff.rfl

/-- Adjacency between the hub `Sum.inr none` and the gadget part in `oddGluedGraph`. -/
@[simp]
theorem oddGluedGraph_adj_inr_none_inl {d m : ℕ} {M : Finset (Sym2 (ZMod m))}
    {a : Fin (gadgetOrder d)} :
    (oddGluedGraph d m M).Adj (Sum.inr none) (Sum.inl a) ↔ a = gadgetDistinguished d :=
  Iff.rfl

/-- No vertex of the gadget part is adjacent to a circulant vertex in `oddGluedGraph`. -/
@[simp]
theorem not_oddGluedGraph_adj_inl_inr_some {d m : ℕ} {M : Finset (Sym2 (ZMod m))}
    {a : Fin (gadgetOrder d)} {z : ZMod m} :
    ¬ (oddGluedGraph d m M).Adj (Sum.inl a) (Sum.inr (some z)) :=
  id

/-- No circulant vertex is adjacent to a vertex of the gadget part in `oddGluedGraph`. -/
@[simp]
theorem not_oddGluedGraph_adj_inr_some_inl {d m : ℕ} {M : Finset (Sym2 (ZMod m))}
    {z : ZMod m} {a : Fin (gadgetOrder d)} :
    ¬ (oddGluedGraph d m M).Adj (Sum.inr (some z)) (Sum.inl a) :=
  id

/-- Adjacency between the hub `Sum.inr none` and a circulant vertex in `oddGluedGraph`. -/
@[simp]
theorem oddGluedGraph_adj_inr_none_inr_some {d m : ℕ} {M : Finset (Sym2 (ZMod m))}
    {z : ZMod m} :
    (oddGluedGraph d m M).Adj (Sum.inr none) (Sum.inr (some z)) ↔ z ∈ matchingEndpoints M :=
  Iff.rfl

/-- Adjacency between a circulant vertex and the hub `Sum.inr none` in `oddGluedGraph`. -/
@[simp]
theorem oddGluedGraph_adj_inr_some_inr_none {d m : ℕ} {M : Finset (Sym2 (ZMod m))}
    {z : ZMod m} :
    (oddGluedGraph d m M).Adj (Sum.inr (some z)) (Sum.inr none) ↔ z ∈ matchingEndpoints M :=
  Iff.rfl

/-- Adjacency between two circulant vertices in `oddGluedGraph`. -/
@[simp]
theorem oddGluedGraph_adj_inr_some_inr_some {d m : ℕ} {M : Finset (Sym2 (ZMod m))}
    {z₁ z₂ : ZMod m} :
    (oddGluedGraph d m M).Adj (Sum.inr (some z₁)) (Sum.inr (some z₂)) ↔
      (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Adj z₁ z₂ ∧ s(z₁, z₂) ∉ M :=
  Iff.rfl

instance instDecidableRelOddGluedGraph (d m : ℕ) (M : Finset (Sym2 (ZMod m))) :
    DecidableRel (oddGluedGraph d m M).Adj
  | Sum.inl _, Sum.inl _ => decidable_of_iff' _ oddGluedGraph_adj_inl_inl
  | Sum.inl _, Sum.inr none => decidable_of_iff' _ oddGluedGraph_adj_inl_inr_none
  | Sum.inl _, Sum.inr (some _) => isFalse not_oddGluedGraph_adj_inl_inr_some
  | Sum.inr none, Sum.inl _ => decidable_of_iff' _ oddGluedGraph_adj_inr_none_inl
  | Sum.inr (some _), Sum.inl _ => isFalse not_oddGluedGraph_adj_inr_some_inl
  | Sum.inr none, Sum.inr none => isFalse ((oddGluedGraph d m M).loopless.irrefl _)
  | Sum.inr none, Sum.inr (some _) => decidable_of_iff' _ oddGluedGraph_adj_inr_none_inr_some
  | Sum.inr (some _), Sum.inr none => decidable_of_iff' _ oddGluedGraph_adj_inr_some_inr_none
  | Sum.inr (some _), Sum.inr (some _) => decidable_of_iff' _ oddGluedGraph_adj_inr_some_inr_some

/-- Canonical graph embedding of `gadgetGraph d` into `oddGluedGraph d m M` via `Sum.inl`. -/
def oddGluedGadgetEmbedding (d m : ℕ) (M : Finset (Sym2 (ZMod m))) :
    gadgetGraph d ↪g oddGluedGraph d m M where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- The subgraph of `oddGluedGraph d m M` induced by `Set.range Sum.inl` is isomorphic to
`gadgetGraph d`. -/
noncomputable def oddGluedGadgetIso (d m : ℕ) (M : Finset (Sym2 (ZMod m))) :
    (oddGluedGraph d m M).induce (Set.range Sum.inl) ≃g gadgetGraph d :=
  (oddGluedGadgetEmbedding d m M).isoInduceRange.symm

/-- For `7 ≤ d`, `Even m`, `2 * d * (d - 1) ≤ m`, and any nonempty `M`, `oddGluedGraph d m M` is
connected. -/
theorem oddGluedGraph_connected {d m : ℕ} (hd : 7 ≤ d) (hm_even : Even m)
    (hm : 2 * d * (d - 1) ≤ m) {M : Finset (Sym2 (ZMod m))} (hM_ne : M.Nonempty) :
    (oddGluedGraph d m M).Connected := by
  let G := oddGluedGraph d m M
  let p := gadgetDistinguished d
  have hgconn : (gadgetGraph d).Connected := gadgetGraph_connected (by omega)
  have hreach_inl : ∀ a b : Fin (gadgetOrder d), G.Reachable (Sum.inl a) (Sum.inl b) :=
    fun a b ↦ reachable_of_adj_imp Sum.inl (fun h ↦ (oddGluedGraph_adj_inl_inl.mpr h).reachable)
      (hgconn.preconnected a b)
  have hadj_pw : G.Adj (Sum.inl p) (Sum.inr none) := oddGluedGraph_adj_inl_inr_none.mpr rfl
  obtain ⟨e₀, he₀⟩ := hM_ne
  obtain ⟨z₀, z₁⟩ := e₀
  have hz₀ : z₀ ∈ matchingEndpoints M :=
    mem_matchingEndpoints_iff.mpr ⟨s(z₀, z₁), he₀, Sym2.mem_mk_left z₀ z₁⟩
  have hadj_wz₀ : G.Adj (Sum.inr none) (Sum.inr (some z₀)) :=
    oddGluedGraph_adj_inr_none_inr_some.mpr hz₀
  have hstep_C : ∀ {x y : ZMod m},
      (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Adj x y →
        G.Reachable (Sum.inr (some x)) (Sum.inr (some y)) := by
    intro x y hadj
    by_cases hmem : s(x, y) ∈ M
    · have hx : G.Adj (Sum.inr (some x)) (Sum.inr none) :=
        oddGluedGraph_adj_inr_some_inr_none.mpr
          (mem_matchingEndpoints_iff.mpr ⟨s(x, y), hmem, Sym2.mem_mk_left x y⟩)
      have hy : G.Adj (Sum.inr none) (Sum.inr (some y)) :=
        oddGluedGraph_adj_inr_none_inr_some.mpr
          (mem_matchingEndpoints_iff.mpr ⟨s(x, y), hmem, Sym2.mem_mk_right x y⟩)
      exact hx.reachable.trans hy.reachable
    · exact (oddGluedGraph_adj_inr_some_inr_some.mpr ⟨hadj, hmem⟩).reachable
  have hcconn := oddCirculant_connected hd hm_even hm
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl p, ?_⟩
  rintro (a | (_ | z))
  · exact hreach_inl p a
  · exact hadj_pw.reachable
  · exact hadj_pw.reachable.trans (hadj_wz₀.reachable.trans
      (reachable_of_adj_imp (fun x ↦ Sum.inr (some x)) hstep_C (hcconn.preconnected z₀ z)))

private lemma degree_oddGluedGraph_inl {d m : ℕ} [NeZero m] (hd : 3 ≤ d) (ho : Odd d)
    (M : Finset (Sym2 (ZMod m))) (a : Fin (gadgetOrder d)) :
    (oddGluedGraph d m M).degree (Sum.inl a) = d := by
  rw [degree_sum_option_eq]
  have h1 : (Finset.univ.filter (fun b ↦ (oddGluedGraph d m M).Adj (Sum.inl a) (Sum.inl b))).card =
      (gadgetGraph d).degree a := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; rfl
  have h3 : Finset.univ.filter
      (fun z ↦ (oddGluedGraph d m M).Adj (Sum.inl a) (Sum.inr (some z))) = ∅ := by ext z; simp
  rw [h1, h3, Finset.card_empty, add_zero]
  simp only [oddGluedGraph_adj_inl_inr_none]
  by_cases ha0 : a = gadgetDistinguished d
  · subst ha0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, degree_gadgetGraph_distinguished (by omega)]
    omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0, add_zero,
      degree_gadgetGraph_eq_of_odd hd ho ha0]

private lemma degree_oddGluedGraph_hub {d m : ℕ} [NeZero m] (ho : Odd d)
    {M : Finset (Sym2 (ZMod m))} (hM_card : M.card = (d - 1) / 2)
    (hM_edges : ∀ e ∈ M,
      e ∈ (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).edgeFinset)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u ∈ e₁, ∀ v ∈ e₂,
      u ≠ v ∧ ¬ (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Adj u v) :
    (oddGluedGraph d m M).degree (Sum.inr none) = d := by
  rw [degree_sum_option_eq]
  have h1 : Finset.univ.filter (fun a ↦ (oddGluedGraph d m M).Adj (Sum.inr none) (Sum.inl a)) =
      {gadgetDistinguished d} := by ext a; simp
  have h2 : ¬ (oddGluedGraph d m M).Adj (Sum.inr none) (Sum.inr none) :=
    (oddGluedGraph d m M).loopless.irrefl _
  have h3 : Finset.univ.filter
      (fun z ↦ (oddGluedGraph d m M).Adj (Sum.inr none) (Sum.inr (some z))) =
      matchingEndpoints M := by ext z; simp
  have hend_card : (matchingEndpoints M).card = d - 1 := by
    rw [card_matchingEndpoints hM_edges hM_disj, hM_card]
    obtain ⟨k, rfl⟩ := ho; omega
  rw [h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2, h3, Finset.card_singleton, zero_add, hend_card]
  obtain ⟨k, rfl⟩ := ho; omega

private lemma degree_oddGluedGraph_inr_some {d m : ℕ} [NeZero m] (hd : 7 ≤ d) (ho : Odd d)
    (hm_even : Even m) (hm : 2 * d * (d - 1) ≤ m) {M : Finset (Sym2 (ZMod m))}
    (hM_edges : ∀ e ∈ M,
      e ∈ (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).edgeFinset)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u ∈ e₁, ∀ v ∈ e₂,
      u ≠ v ∧ ¬ (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Adj u v)
    (z : ZMod m) :
    (oddGluedGraph d m M).degree (Sum.inr (some z)) = d := by
  rw [degree_sum_option_eq]
  let C := circulantGraph (oddCirculantFinset m d : Set (ZMod m))
  have hcreg : C.IsRegularOfDegree d := oddCirculant_isRegularOfDegree hd ho hm_even hm
  have h1 : Finset.univ.filter
      (fun a ↦ (oddGluedGraph d m M).Adj (Sum.inr (some z)) (Sum.inl a)) = ∅ := by ext a; simp
  rw [h1, Finset.card_empty, zero_add]
  simp only [oddGluedGraph_adj_inr_some_inr_none]
  by_cases hz : z ∈ matchingEndpoints M
  · obtain ⟨z', hadj, hmem, huniq⟩ := exists_partner_of_mem_matchingEndpoints hM_edges hM_disj hz
    have h3 : Finset.univ.filter
        (fun w ↦ (oddGluedGraph d m M).Adj (Sum.inr (some z)) (Sum.inr (some w))) =
        (C.neighborFinset z).erase z' := by
      ext w
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and,
        oddGluedGraph_adj_inr_some_inr_some, Finset.mem_erase, mem_neighborFinset]
      exact ⟨fun ⟨hw, hnot⟩ ↦ ⟨fun heq ↦ hnot (by rwa [heq]), hw⟩,
        fun ⟨hne, hw⟩ ↦ ⟨hw, fun hsw ↦ hne (huniq w hsw)⟩⟩
    have hz'_mem : z' ∈ C.neighborFinset z := (mem_neighborFinset C z z').mpr hadj
    have hdegz : C.degree z = d := hcreg z
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, h3, Finset.card_erase_of_mem hz'_mem,
      card_neighborFinset_eq_degree, hdegz]; omega
  · have h3 : Finset.univ.filter
        (fun w ↦ (oddGluedGraph d m M).Adj (Sum.inr (some z)) (Sum.inr (some w))) =
        C.neighborFinset z := by
      ext w
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and,
        oddGluedGraph_adj_inr_some_inr_some, mem_neighborFinset, and_iff_left_iff_imp]
      intro _ hsw
      exact hz (mem_matchingEndpoints_iff.mpr ⟨s(z, w), hsw, Sym2.mem_mk_left z w⟩)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, zero_add, h3, card_neighborFinset_eq_degree,
      hcreg z]

/-- When `7 ≤ d`, `Odd d`, `Even m`, `2 * d * (d - 1) ≤ m`, and `M` is an induced matching of
size `(d - 1) / 2` in the odd circulant graph, `oddGluedGraph d m M` is `d`-regular. -/
theorem oddGluedGraph_isRegularOfDegree {d m : ℕ} [NeZero m] (hd : 7 ≤ d) (ho : Odd d)
    (hm_even : Even m) (hm : 2 * d * (d - 1) ≤ m) {M : Finset (Sym2 (ZMod m))}
    (hM_card : M.card = (d - 1) / 2)
    (hM_edges : ∀ e ∈ M,
      e ∈ (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).edgeFinset)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u ∈ e₁, ∀ v ∈ e₂,
      u ≠ v ∧ ¬ (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Adj u v) :
    (oddGluedGraph d m M).IsRegularOfDegree d := by
  rintro (a | (_ | z))
  · exact degree_oddGluedGraph_inl (by omega) ho M a
  · exact degree_oddGluedGraph_hub ho hM_card hM_edges hM_disj
  · exact degree_oddGluedGraph_inr_some hd ho hm_even hm hM_edges hM_disj z

private lemma not_oddGluedGraph_hub_triangle {d m : ℕ} {M : Finset (Sym2 (ZMod m))}
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u ∈ e₁, ∀ v ∈ e₂,
      u ≠ v ∧ ¬ (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Adj u v)
    (q₁ q₂ : Fin (gadgetOrder d) ⊕ Option (ZMod m))
    (h1 : (oddGluedGraph d m M).Adj (Sum.inr none) q₁)
    (h2 : (oddGluedGraph d m M).Adj (Sum.inr none) q₂)
    (h12 : (oddGluedGraph d m M).Adj q₁ q₂) : False := by
  rcases q₁ with a₁ | (_ | z₁)
  · rw [oddGluedGraph_adj_inr_none_inl] at h1
    subst h1
    rcases q₂ with a₂ | (_ | z₂)
    · rw [oddGluedGraph_adj_inr_none_inl] at h2
      subst h2
      exact h12.ne rfl
    · exact (oddGluedGraph d m M).loopless.irrefl _ h2
    · exact not_oddGluedGraph_adj_inl_inr_some h12
  · exact (oddGluedGraph d m M).loopless.irrefl _ h1
  · rcases q₂ with a₂ | (_ | z₂)
    · exact not_oddGluedGraph_adj_inr_some_inl h12
    · exact (oddGluedGraph d m M).loopless.irrefl _ h2
    · rw [oddGluedGraph_adj_inr_none_inr_some, mem_matchingEndpoints_iff] at h1 h2
      rw [oddGluedGraph_adj_inr_some_inr_some] at h12
      obtain ⟨e₁, he₁, hz₁⟩ := h1
      obtain ⟨e₂, he₂, hz₂⟩ := h2
      by_cases heq : e₁ = e₂
      · subst heq
        obtain ⟨a, b⟩ := e₁
        have hneq : z₁ ≠ z₂ := h12.1.ne
        have hsym : s(z₁, z₂) = s(a, b) := by
          rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hz₂ with rfl | rfl
          · exact absurd rfl hneq
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hneq
        exact h12.2 (hsym ▸ he₁)
      · exact (hM_disj e₁ he₁ e₂ he₂ heq z₁ hz₁ z₂ hz₂).2 h12.1

/-- When `7 ≤ d`, `Even m`, `2 * d * (d - 1) ≤ m`, and `M` has pairwise disjoint non-adjacent
edges in the odd circulant graph, every triangle in `oddGluedGraph d m M` lies in
`Set.range Sum.inl`. -/
theorem oddGluedGraph_triangles_in_gadget {d m : ℕ} (hd : 7 ≤ d) (hm_even : Even m)
    (hm : 2 * d * (d - 1) ≤ m) {M : Finset (Sym2 (ZMod m))}
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u ∈ e₁, ∀ v ∈ e₂,
      u ≠ v ∧ ¬ (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Adj u v)
    (p₁ p₂ p₃ : Fin (gadgetOrder d) ⊕ Option (ZMod m))
    (h12 : (oddGluedGraph d m M).Adj p₁ p₂)
    (h23 : (oddGluedGraph d m M).Adj p₂ p₃)
    (h31 : (oddGluedGraph d m M).Adj p₃ p₁) :
    p₁ ∈ Set.range Sum.inl ∧ p₂ ∈ Set.range Sum.inl ∧ p₃ ∈ Set.range Sum.inl := by
  have hn1 : p₁ ≠ Sum.inr none := fun h ↦ by
    subst h
    exact not_oddGluedGraph_hub_triangle hM_disj p₂ p₃ h12 h31.symm h23
  have hn2 : p₂ ≠ Sum.inr none := fun h ↦ by
    subst h
    exact not_oddGluedGraph_hub_triangle hM_disj p₃ p₁ h23 h12.symm h31
  have hn3 : p₃ ≠ Sum.inr none := fun h ↦ by
    subst h
    exact not_oddGluedGraph_hub_triangle hM_disj p₁ p₂ h31 h23.symm h12
  rcases p₁ with a₁ | (_ | z₁)
  · rcases p₂ with a₂ | (_ | z₂)
    · rcases p₃ with a₃ | (_ | z₃)
      · exact ⟨⟨a₁, rfl⟩, ⟨a₂, rfl⟩, ⟨a₃, rfl⟩⟩
      · exact absurd rfl hn3
      · exact (not_oddGluedGraph_adj_inl_inr_some h23).elim
    · exact absurd rfl hn2
    · exact (not_oddGluedGraph_adj_inl_inr_some h12).elim
  · exact absurd rfl hn1
  · rcases p₂ with a₂ | (_ | z₂)
    · exact (not_oddGluedGraph_adj_inr_some_inl h12).elim
    · exact absurd rfl hn2
    · rcases p₃ with a₃ | (_ | z₃)
      · exact (not_oddGluedGraph_adj_inr_some_inl h23).elim
      · exact absurd rfl hn3
      · classical
        exfalso
        refine oddCirculant_cliqueFree_three hd hm_even hm {z₁, z₂, z₃} ?_
        rw [is3Clique_iff]
        exact ⟨z₁, z₂, z₃, h12.1, h31.1.symm, h23.1, rfl⟩

/-- Under the hypotheses of the odd-degree construction, `oddGluedGraph d m M` is not
bisectable. -/
theorem not_isBisectable_oddGluedGraph {d m : ℕ} (hd : 7 ≤ d) (hm_even : Even m)
    (hm : 2 * d * (d - 1) ≤ m) {M : Finset (Sym2 (ZMod m))}
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u ∈ e₁, ∀ v ∈ e₂,
      u ≠ v ∧ ¬ (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Adj u v) :
    ¬ IsBisectable (oddGluedGraph d m M) :=
  not_isBisectable_of_gadget (by omega) ⟨oddGluedGadgetIso d m M⟩
    (oddGluedGraph_triangles_in_gadget hd hm_even hm hM_disj)
    (fun hd5 ↦ absurd hd5 (by omega))

/-- For odd `d ≥ 7` and even `n` with `2 * d ^ 2 - d + 3 ≤ n`, there exists a connected
`d`-regular non-bisectable simple graph on `Fin n` (with decidable adjacency). -/
theorem exists_connected_regular_not_isBisectable_of_odd
    {d n : ℕ} (hd : 7 ≤ d) (ho : Odd d) (hn_even : Even n) (hn : 2 * d ^ 2 - d + 3 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree d ∧ ¬ IsBisectable G := by
  have hd_sq : 2 * d ≤ 2 * d ^ 2 := by nlinarith
  have hd_mul : 2 * d * (d - 1) + d + 3 = 2 * d ^ 2 - d + 3 := by
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_assoc, ← Nat.pow_two]
    omega
  let m := n - d - 3
  have hm : 2 * d * (d - 1) ≤ m := by omega
  have hm_pos : 0 < m := by
    have : 1 ≤ d - 1 := by omega
    have : 0 < 2 * d * (d - 1) := by positivity
    omega
  have hm_even : Even m := by
    obtain ⟨n₂, rfl⟩ := hn_even
    obtain ⟨d₂, rfl⟩ := ho
    exact ⟨n₂ - d₂ - 2, by omega⟩
  have : NeZero m := ⟨hm_pos.ne'⟩
  obtain ⟨M, hM_card, hM_edges, hM_disj⟩ :=
    oddCirculant_exists_inducedMatching hd ho hm_even hm
  have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : Fintype.card (Fin (gadgetOrder d) ⊕ Option (ZMod m)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_option, ZMod.card,
      gadgetOrder_of_odd ho]
    omega
  exact exists_overFin_connected_regular_not_isBisectable hcard
    (oddGluedGraph_connected hd hm_even hm hM_ne)
    (oddGluedGraph_isRegularOfDegree hd ho hm_even hm hM_card hM_edges hM_disj)
    (not_isBisectable_oddGluedGraph hd hm_even hm hM_disj)

end OddGluing

end Papers.arxiv_2610_35274
