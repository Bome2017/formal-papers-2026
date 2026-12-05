module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "Trees with maximum
   $\sigma$-irregularity under a prescribed maximum degree 6", arXiv:2602.01262,
   https://arxiv.org/abs/2602.01262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Papers.arxiv_2602_01262.Decomposition
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constructive Graph Operations and the Base Tree $TT^1_{\mathrm{opt}}(k)$

Subsection 4.2 of Milan Bašić, *Trees with maximum
$\sigma$-irregularity under a prescribed maximum degree 6* (`arXiv:2602.01262`): degree and
$\sigma$-irregularity shifts under canonical edge subdivision (`SimpleGraph.subdivideEdge`) and
four-pendant attachment (`subdivideAndAttachFour`), tree preservation, and the base minimizing
family $TT^1_{\mathrm{opt}}(k)$ (`tt1Opt`, Lemma 4.7 / `\label{lem:TT1opt-delta6}`) under
standard Lean axioms.

## Main declarations

* `SubdivideAttachFourVert`, `subdivideAndAttachFour`: four-pendant attachment on the subdivision
  vertex of `SimpleGraph.subdivideEdge` via `SimpleGraph.attachPendants`.
* `cast_sigmaIrregularity_subdivideEdge`, `cast_sigmaIrregularity_subdivideAndAttachFour`,
  `penalty_subdivideEdge_of_deg_two_six`, `penalty_subdivideAndAttachFour_of_deg_six`: exact
  $\sigma$-irregularity and penalty shifts.
* `tt1Opt`, `isMaxDegSixTree_tt1Opt`, `penalty_tt1Opt`: base family $TT^1_{\mathrm{opt}}(k)$
  with $P(TT^1_{\mathrm{opt}}(k)) = 0$ and $n_3 = 0$.
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2602_01262

/-! ### 1. Constructive Graph Operations (`SimpleGraph.subdivideEdge`, `subdivideAndAttachFour`) -/

section SubdivideOps
variable {V W : Type*}

theorem two_mul_sigma_real [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.sigmaIrregularity =
      ∑ x : V, ∑ y : V,
        if G.Adj x y then ((G.degree x : ℝ) - (G.degree y : ℝ)) ^ 2 else 0 := by
  classical
  rw [SimpleGraph.sigmaIrregularity_eq_sum_edgeFinset]
  let S : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
  have hS : (∑ x : V, ∑ y : V,
      if G.Adj x y then ((G.degree x : ℝ) - (G.degree y : ℝ)) ^ 2 else 0) =
      ∑ p ∈ S, ((G.degree p.1 : ℝ) - (G.degree p.2 : ℝ)) ^ 2 := by
    rw [Finset.sum_filter, ← Fintype.sum_prod_type']
  rw [hS, ← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V ↦ s(p.1, p.2))
      (t := G.edgeFinset) (fun p hp ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact G.mem_edgeFinset.mpr hp),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hfib : (S.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hne : (u, v) ≠ (v, u) := fun h ↦ huv.ne (Prod.mk.inj h).1
    rw [hfib, Finset.sum_pair hne, Sym2.lift_mk]
    dsimp only; ring

theorem deg_rat_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.degree x : ℚ) = ∑ y : V, if G.Adj x y then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
  congr 1; ext y; simp [mem_neighborFinset]

private theorem sum_ite_or2 [Fintype V] [DecidableEq V] {α : Type*} [AddCommMonoid α]
    {u v : V} (hne : u ≠ v) (f : V → α) :
    (∑ x : V, if x = u ∨ x = v then f x else 0) = f u + f v := by
  have h : ∀ x : V, (if x = u ∨ x = v then f x else 0) =
      (if x = u then f u else 0) + (if x = v then f v else 0) :=
    fun x ↦ by by_cases hx : x = u <;> by_cases hy : x = v <;> simp_all
  simp [h, Finset.sum_add_distrib]

theorem sum_adj_ne [Fintype V] [DecidableEq V] {α : Type*} [AddCommGroup α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) (g : V → V → α)
    (x : V) :
    (∑ y : V, if G.Adj x y ∧ s(x, y) ≠ s(u, v) then g x y else 0) =
      (∑ y : V, if G.Adj x y then g x y else 0) -
        (if x = u then g u v else 0) - (if x = v then g v u else 0) := by
  have hpt : ∀ y : V, (if G.Adj x y ∧ s(x, y) ≠ s(u, v) then g x y else 0) =
      (if G.Adj x y then g x y else 0) - (if x = u ∧ y = v then g u v else 0) -
        (if x = v ∧ y = u then g v u else 0) := fun y ↦ by
    by_cases h1 : x = u ∧ y = v
    · rcases h1 with ⟨rfl, rfl⟩; simp [hadj, hadj.ne]
    · by_cases h2 : x = v ∧ y = u
      · rcases h2 with ⟨rfl, rfl⟩; simp [hadj.symm, hadj.ne.symm, Sym2.eq_swap]
      · have hs : s(x, y) ≠ s(u, v) := fun h ↦ by
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          exact h.elim h1 h2
        by_cases ha : G.Adj x y <;> simp [ha, hs, h1, h2]
  simp_rw [hpt, Finset.sum_sub_distrib]
  have h1 : (∑ y : V, if x = u ∧ y = v then g u v else 0) = if x = u then g u v else 0 := by
    by_cases hx : x = u <;> simp [hx]
  have h2 : (∑ y : V, if x = v ∧ y = u then g v u else 0) = if x = v then g v u else 0 := by
    by_cases hx : x = v <;> simp [hx]
  rw [h1, h2]

private theorem isTree_attachPendants [Finite W] {B : SimpleGraph W} (hB : B.IsTree)
    (count : W → ℕ) : (B.attachPendants count).IsTree := by
  have hfin := Fintype.ofFinite W; classical
  have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hB.connected.nonempty
  have hcard := hB.card_edgeFinset
  rw [isTree_iff_connected_and_card, connected_attachPendants_iff, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_attachPendants,
    Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]; exact ⟨hB.connected, by omega⟩

theorem isTree_of_conn_deg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : G.Connected) (hs : ∑ v : V, G.degree v + 2 = 2 * Fintype.card V) : G.IsTree := by
  have hdeg := G.sum_degrees_eq_twice_card_edges
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  exact ⟨hc, by omega⟩

theorem isMaxDegSixTree_mk [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hle : ∀ v : V, G.degree v ≤ 6) (hex : ∃ v : V, G.degree v = 6) :
    IsMaxDegSixTree G := by
  obtain ⟨v₀, hv₀⟩ := hex; have hne : Nonempty V := ⟨v₀⟩
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  exact isMaxDegSixTree_iff.mpr ⟨hT, le_antisymm (hu ▸ hle u) (hv₀ ▸ G.degree_le_maxDegree v₀)⟩

theorem reach_map {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hs : ∀ {a b : V}, G.Adj a b → H.Reachable (f a) (f b)) {a b : V} (p : G.Walk a b) :
    H.Reachable (f a) (f b) := by
  induction p with | nil => rfl | cons h _ ih => exact (hs h).trans ih

theorem exists_iso_fin [Fintype W] (G : SimpleGraph W) {n : ℕ} (hc : Fintype.card W = n) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), Nonempty (T ≃g G) := by
  classical
  let eqv := (Fintype.equivFin W).trans (finCongr hc)
  exact ⟨G.map eqv.toEmbedding, inferInstance, ⟨(SimpleGraph.Iso.map eqv G).symm⟩⟩

/-- Scoped decidable adjacency for `SimpleGraph.subdivideEdge`. -/
scoped instance instDecidableRelSubdivideEdge [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) : DecidableRel (G.subdivideEdge e).Adj
  | Sum.inl x, Sum.inl y =>
      decidable_of_iff' _ (SimpleGraph.subdivideEdge_adj_inl_inl G e x y)
  | Sum.inl x, Sum.inr p =>
      decidable_of_iff' _ (SimpleGraph.subdivideEdge_adj_inl_inr G e x p)
  | Sum.inr p, Sum.inl y =>
      decidable_of_iff' _ (SimpleGraph.subdivideEdge_adj_inr_inl G e p y)
  | Sum.inr p, Sum.inr q =>
      isFalse (SimpleGraph.subdivideEdge_adj_inr_inr G e p q)

/-- Graph isomorphism induced on `SimpleGraph.subdivideEdge` by `e : G ≃g H`. -/
def subdivideEdgeCongr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    G.subdivideEdge s(u, v) ≃g H.subdivideEdge s(e u, e v) where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl Unit)
  map_rel_iff' := by
    rintro (a | ⟨⟩) (b | ⟨⟩) <;> simp [Sym2.eq, e.injective.eq_iff, e.map_adj_iff]

/-- Vertex type of `subdivideAndAttachFour G u v`: `V ⊕ Unit` together with four pendant
vertices attached to the subdivision vertex `Sum.inr ()`. -/
abbrev SubdivideAttachFourVert (V : Type*) : Type _ :=
  (V ⊕ Unit) ⊕ Σ w : V ⊕ Unit, Fin (Sum.elim (fun _ ↦ 0) (fun _ ↦ 4) w)

/-- Subdivide `{u, v}` in `G` and attach four pendant leaves to the subdivision vertex
`Sum.inl (Sum.inr ())` via `SimpleGraph.attachPendants`. -/
def subdivideAndAttachFour (G : SimpleGraph V) (u v : V) :
    SimpleGraph (SubdivideAttachFourVert V) :=
  (G.subdivideEdge s(u, v)).attachPendants (Sum.elim (fun _ ↦ 0) (fun _ ↦ 4))

theorem subdivideAndAttachFour_def (G : SimpleGraph V) (u v : V) :
    subdivideAndAttachFour G u v =
      (G.subdivideEdge s(u, v)).attachPendants (Sum.elim (fun _ ↦ 0) (fun _ ↦ 4)) := by
  rfl

@[simp] theorem subdivideAndAttachFour_adj_inl_inl (G : SimpleGraph V) (u v : V)
    (x y : V ⊕ Unit) :
    (subdivideAndAttachFour G u v).Adj (Sum.inl x) (Sum.inl y) ↔
      (G.subdivideEdge s(u, v)).Adj x y := by
  rfl

@[simp] theorem subdivideAttachFour_pendant_fst
    (p : Σ w : V ⊕ Unit, Fin (Sum.elim (fun _ ↦ 0) (fun _ ↦ 4) w)) :
    p.1 = Sum.inr () := by
  rcases p with ⟨x | ⟨⟩, i⟩
  · exact i.elim0
  · rfl

@[simp] theorem subdivideAndAttachFour_adj_inl_inr (G : SimpleGraph V) (u v : V)
    (x : V ⊕ Unit) (p : Σ w : V ⊕ Unit, Fin (Sum.elim (fun _ ↦ 0) (fun _ ↦ 4) w)) :
    (subdivideAndAttachFour G u v).Adj (Sum.inl x) (Sum.inr p) ↔ x = Sum.inr () := by
  change x = p.1 ↔ x = Sum.inr ()
  rw [subdivideAttachFour_pendant_fst p]

@[simp] theorem subdivideAndAttachFour_adj_inr_inl (G : SimpleGraph V) (u v : V)
    (p : Σ w : V ⊕ Unit, Fin (Sum.elim (fun _ ↦ 0) (fun _ ↦ 4) w)) (y : V ⊕ Unit) :
    (subdivideAndAttachFour G u v).Adj (Sum.inr p) (Sum.inl y) ↔ y = Sum.inr () := by
  change y = p.1 ↔ y = Sum.inr ()
  rw [subdivideAttachFour_pendant_fst p]

@[simp] theorem subdivideAndAttachFour_adj_inr_inr (G : SimpleGraph V) (u v : V)
    (p q : Σ w : V ⊕ Unit, Fin (Sum.elim (fun _ ↦ 0) (fun _ ↦ 4) w)) :
    (subdivideAndAttachFour G u v).Adj (Sum.inr p) (Sum.inr q) ↔ False := by
  rfl

/-- Decidable adjacency for `subdivideAndAttachFour`. -/
instance instDecidableRelSubdivideAndAttachFour [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : DecidableRel (subdivideAndAttachFour G u v).Adj := by
  rw [subdivideAndAttachFour_def]
  infer_instance

/-- Graph isomorphism induced on `subdivideAndAttachFour` by `e : G ≃g H`. -/
def subdivideAndAttachFourCongr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    subdivideAndAttachFour G u v ≃g subdivideAndAttachFour H (e u) (e v) :=
  SimpleGraph.attachPendantsCongr (subdivideEdgeCongr e u v) (by rintro (x | ⟨⟩) <;> rfl)

theorem card_subdivideAndAttachFour_verts [Fintype V] :
    Fintype.card (SubdivideAttachFourVert V) = Fintype.card V + 5 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const_zero, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    zero_add]

section FiniteSubdivide
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}

theorem degree_subdivideEdge_inr (hadj : G.Adj u v) :
    (G.subdivideEdge s(u, v)).degree (Sum.inr ()) = 2 := by
  refine Nat.cast_injective (R := ℚ) ?_
  rw [deg_rat_sum, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  simp [SimpleGraph.subdivideEdge_adj_inr_inl, Sym2.mem_iff, sum_ite_or2 hadj.ne]
  norm_num

theorem degree_subdivideEdge_inl (hadj : G.Adj u v) (x : V) :
    (G.subdivideEdge s(u, v)).degree (Sum.inl x) = G.degree x := by
  refine Nat.cast_injective (R := ℚ) ?_
  rw [deg_rat_sum, deg_rat_sum, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  simp only [SimpleGraph.subdivideEdge_adj_inl_inr, SimpleGraph.subdivideEdge_adj_inl_inl,
    Sym2.mem_iff]
  rw [sum_adj_ne hadj (fun _ _ ↦ 1)]
  have h : (if x = u ∨ x = v then (1 : ℚ) else 0) =
      (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
    by_cases hu : x = u <;> by_cases hv : x = v <;> simp_all [hadj.ne]
  linarith

theorem degree_subdivideAndAttachFour_inl_inl (hadj : G.Adj u v) (x : V) :
    (subdivideAndAttachFour G u v).degree (Sum.inl (Sum.inl x)) = G.degree x := by
  have h := SimpleGraph.degree_attachPendants_inl (G.subdivideEdge s(u, v))
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ 4)) (Sum.inl x)
  simp only [Sum.elim_inl, add_zero, degree_subdivideEdge_inl hadj] at h
  rw [← h, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1

theorem degree_subdivideAndAttachFour_inl_inr (hadj : G.Adj u v) :
    (subdivideAndAttachFour G u v).degree (Sum.inl (Sum.inr ())) = 6 := by
  have h := SimpleGraph.degree_attachPendants_inl (G.subdivideEdge s(u, v))
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ 4)) (Sum.inr ())
  simp only [Sum.elim_inr, degree_subdivideEdge_inr hadj] at h
  rw [← card_neighborFinset_eq_degree, show (6 : ℕ) = 2 + 4 by rfl, ← h,
    ← card_neighborFinset_eq_degree]
  congr 1

theorem degree_subdivideAndAttachFour_inr
    (p : Σ w : V ⊕ Unit, Fin (Sum.elim (fun _ ↦ 0) (fun _ ↦ 4) w)) :
    (subdivideAndAttachFour G u v).degree (Sum.inr p) = 1 := by
  have hs : (subdivideAndAttachFour G u v).neighborFinset (Sum.inr p) = {Sum.inl (Sum.inr ())} := by
    ext ((x | ⟨⟩) | q) <;> simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hs, Finset.card_singleton]

private theorem sum_sq_subdivide (hadj : G.Adj u v) :
    (∑ x : V, ∑ y : V, if G.Adj x y ∧ s(x, y) ≠ s(u, v) then
        ((G.degree x : ℝ) - (G.degree y : ℝ)) ^ 2 else 0) =
      2 * G.sigmaIrregularity - 2 * ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 := by
  simp_rw [sum_adj_ne hadj (fun x y ↦ ((G.degree x : ℝ) - (G.degree y : ℝ)) ^ 2),
    Finset.sum_sub_distrib]
  have h1 : (∑ x : V, if x = u then ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 else 0) =
      ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 := by simp
  have h2 : (∑ x : V, if x = v then ((G.degree v : ℝ) - (G.degree u : ℝ)) ^ 2 else 0) =
      ((G.degree v : ℝ) - (G.degree u : ℝ)) ^ 2 := by simp
  rw [h1, h2, ← two_mul_sigma_real G]; ring

/-- Exact $\sigma$-irregularity shift under edge subdivision. -/
theorem cast_sigmaIrregularity_subdivideEdge (hadj : G.Adj u v) :
    (G.subdivideEdge s(u, v)).sigmaIrregularity =
      G.sigmaIrregularity + ((G.degree u : ℝ) - 2) ^ 2 + ((G.degree v : ℝ) - 2) ^ 2 -
        ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 := by
  have hS := two_mul_sigma_real (G.subdivideEdge s(u, v))
  rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at hS
  simp_rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at hS
  simp only [SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inr,
    SimpleGraph.subdivideEdge_adj_inr_inl, SimpleGraph.subdivideEdge_adj_inr_inr, Sym2.mem_iff,
    ↓reduceIte, degree_subdivideEdge_inr hadj, degree_subdivideEdge_inl hadj,
    Nat.cast_ofNat, add_zero] at hS
  rw [sum_ite_or2 hadj.ne, Finset.sum_add_distrib, sum_ite_or2 hadj.ne,
    sum_sq_subdivide hadj] at hS
  linarith [hS, show (2 - (G.degree u : ℝ)) ^ 2 + (2 - (G.degree v : ℝ)) ^ 2 =
    ((G.degree u : ℝ) - 2) ^ 2 + ((G.degree v : ℝ) - 2) ^ 2 by ring]

/-- Universal $\sigma$-irregularity shift for subdividing `u ~ v` and attaching four leaves. -/
theorem cast_sigmaIrregularity_subdivideAndAttachFour (hadj : G.Adj u v) :
    (subdivideAndAttachFour G u v).sigmaIrregularity =
      G.sigmaIrregularity + 100 + ((G.degree u : ℝ) - 6) ^ 2 +
        ((G.degree v : ℝ) - 6) ^ 2 - ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 := by
  have hK := two_mul_sigma_real (subdivideAndAttachFour G u v)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
    Fintype.sum_sigma] at hK
  simp_rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), Fintype.sum_sigma] at hK
  simp only [subdivideAndAttachFour_adj_inl_inl, subdivideAndAttachFour_adj_inl_inr,
    subdivideAndAttachFour_adj_inr_inl, subdivideAndAttachFour_adj_inr_inr,
    SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inr,
    SimpleGraph.subdivideEdge_adj_inr_inl, SimpleGraph.subdivideEdge_adj_inr_inr,
    Sym2.mem_iff, reduceCtorEq, ↓reduceIte,
    degree_subdivideAndAttachFour_inl_inl hadj, degree_subdivideAndAttachFour_inl_inr hadj,
    degree_subdivideAndAttachFour_inr, Nat.cast_ofNat, Nat.cast_one,
    Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), nsmul_eq_mul, add_zero, zero_add] at hK
  simp only [Sum.elim_inl, Sum.elim_inr, Nat.cast_zero, Nat.cast_ofNat, zero_mul,
    Finset.sum_const_zero, zero_add] at hK
  rw [sum_ite_or2 hadj.ne, Finset.sum_add_distrib, sum_ite_or2 hadj.ne,
    sum_sq_subdivide hadj] at hK
  linarith [hK, show (6 - (G.degree u : ℝ)) ^ 2 + (6 - (G.degree v : ℝ)) ^ 2 =
    ((G.degree u : ℝ) - 6) ^ 2 + ((G.degree v : ℝ) - 6) ^ 2 by ring]

end FiniteSubdivide

theorem isTree_subdivideEdge [Finite V] {G : SimpleGraph V} (hG : G.IsTree) {u v : V}
    (hadj : G.Adj u v) : (G.subdivideEdge s(u, v)).IsTree := by
  have hfin := Fintype.ofFinite V; classical
  have hstep : ∀ {a b : V}, G.Adj a b → (G.subdivideEdge s(u, v)).Reachable (.inl a) (.inl b) :=
    fun {a b} hab ↦ by
      by_cases hne : s(a, b) = s(u, v)
      · rw [Sym2.eq_iff] at hne
        rcases hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (Adj.reachable (v := .inr ()) (by simp)).trans (Adj.reachable (by simp))
        · exact (Adj.reachable (v := .inr ()) (by simp)).trans (Adj.reachable (by simp))
      · exact Adj.reachable ⟨hab, hne⟩
  have hconn : (G.subdivideEdge s(u, v)).Connected := by
    have hne : Nonempty (V ⊕ Unit) := ⟨.inr ()⟩; refine ⟨fun x y ↦ ?_⟩
    suffices h0 : ∀ z : V ⊕ Unit, (G.subdivideEdge s(u, v)).Reachable (.inl u) z from
      (h0 x).symm.trans (h0 y)
    rintro (z | ⟨⟩) <;>
      [exact reach_map Sum.inl hstep (hG.connected u z).some; exact Adj.reachable (by simp)]
  refine isTree_of_conn_deg hconn ?_
  rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), Fintype.card_sum, Fintype.card_unit,
    degree_subdivideEdge_inr hadj]
  simp_rw [degree_subdivideEdge_inl hadj]
  have hdeg := G.sum_degrees_eq_twice_card_edges; have hcard := hG.card_edgeFinset
  have hne : Nonempty V := ⟨u⟩; have hpos := Fintype.card_pos (α := V); omega

theorem isTree_subdivideAndAttachFour [Finite V] {G : SimpleGraph V} (hG : G.IsTree) {u v : V}
    (hadj : G.Adj u v) : (subdivideAndAttachFour G u v).IsTree :=
  isTree_attachPendants (isTree_subdivideEdge hG hadj) _

section MaxDegSixSubdivide
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}

theorem isMaxDegSixTree_subdivideEdge (hG : IsMaxDegSixTree G) (hadj : G.Adj u v) :
    IsMaxDegSixTree (G.subdivideEdge s(u, v)) := by
  have hne : Nonempty V := ⟨u⟩; obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  refine isMaxDegSixTree_mk (isTree_subdivideEdge hG.isTree hadj) ?_
    ⟨Sum.inl w, by rw [degree_subdivideEdge_inl hadj, ← hw, hG.maxDegree_eq]⟩
  rintro (x | ⟨⟩)
  · rw [degree_subdivideEdge_inl hadj]; exact (hG.degree_mem_Icc x).2
  · rw [degree_subdivideEdge_inr hadj]; omega

theorem penalty_subdivideEdge_of_deg_two_six (hG : IsMaxDegSixTree G) (hadj : G.Adj u v)
    (hdeg : (G.degree u = 2 ∧ G.degree v = 6) ∨ (G.degree u = 6 ∧ G.degree v = 2)) :
    penalty (G.subdivideEdge s(u, v)) = penalty G + 22 := by
  have h1 := hG.cast_sigmaIrregularity_eq_baseConst_sub_penalty
  have h2 :=
    (isMaxDegSixTree_subdivideEdge hG hadj).cast_sigmaIrregularity_eq_baseConst_sub_penalty
  rw [baseConst_apply] at h1
  rw [Fintype.card_sum, Fintype.card_unit, baseConst_apply] at h2; push_cast at h1 h2
  have hsig : (G.subdivideEdge s(u, v)).sigmaIrregularity = G.sigmaIrregularity := by
    rw [cast_sigmaIrregularity_subdivideEdge hadj]
    rcases hdeg with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] <;> push_cast <;> ring
  exact_mod_cast
    (show (penalty (G.subdivideEdge s(u, v)) : ℝ) = (penalty G : ℝ) + 22 by linarith)

theorem isMaxDegSixTree_subdivideAndAttachFour (hG : IsMaxDegSixTree G) (hadj : G.Adj u v) :
    IsMaxDegSixTree (subdivideAndAttachFour G u v) := by
  refine isMaxDegSixTree_mk (isTree_subdivideAndAttachFour hG.isTree hadj) ?_
    ⟨Sum.inl (Sum.inr ()), degree_subdivideAndAttachFour_inl_inr hadj⟩
  rintro ((x | ⟨⟩) | p)
  · rw [degree_subdivideAndAttachFour_inl_inl hadj]; exact (hG.degree_mem_Icc x).2
  · rw [degree_subdivideAndAttachFour_inl_inr hadj]
  · rw [degree_subdivideAndAttachFour_inr]; omega

/-- Whenever `u` or `v` has degree `6`, `subdivideAndAttachFour` increases `penalty` by `10`. -/
theorem penalty_subdivideAndAttachFour_of_deg_six (hG : IsMaxDegSixTree G) (hadj : G.Adj u v)
    (hdeg : G.degree u = 6 ∨ G.degree v = 6) :
    penalty (subdivideAndAttachFour G u v) = penalty G + 10 := by
  have h1 := hG.cast_sigmaIrregularity_eq_baseConst_sub_penalty
  have h2 := (isMaxDegSixTree_subdivideAndAttachFour
    hG hadj).cast_sigmaIrregularity_eq_baseConst_sub_penalty
  rw [baseConst_apply] at h1; rw [card_subdivideAndAttachFour_verts, baseConst_apply] at h2
  push_cast at h1 h2
  have hsig : (subdivideAndAttachFour G u v).sigmaIrregularity = G.sigmaIrregularity + 100 := by
    rw [cast_sigmaIrregularity_subdivideAndAttachFour hadj]
    rcases hdeg with hu | hu <;> rw [hu] <;> push_cast <;> ring
  exact_mod_cast
    (show (penalty (subdivideAndAttachFour G u v) : ℝ) = (penalty G : ℝ) + 10 by linarith)

end MaxDegSixSubdivide
end SubdivideOps

/-! ### 2. Base Tree $TT^1_{\mathrm{opt}}(k)$ (`tt1Opt`) -/

/-- Number of attached pendant vertices at `v : Fin (2 * k + 1)` in $TT^1_{\mathrm{opt}}(k)$. -/
def tt1PendantCount (k : ℕ) (v : Fin (2 * k + 1)) : ℕ := if v.1 % 2 = 1 then 4 else 0
theorem tt1PendantCount_def (k : ℕ) (v : Fin (2 * k + 1)) :
    tt1PendantCount k v = if v.1 % 2 = 1 then 4 else 0 := by rfl
@[simp] theorem tt1PendantCount_apply (k : ℕ) (v : Fin (2 * k + 1)) :
    tt1PendantCount k v = if v.1 % 2 = 1 then 4 else 0 := by rfl
/-- Vertex type of $TT^1_{\mathrm{opt}}(k)$. -/
abbrev Tt1Vert (k : ℕ) : Type :=
  Fin (2 * k + 1) ⊕ Σ v : Fin (2 * k + 1), Fin (tt1PendantCount k v)
/-- The base minimizing tree $TT^1_{\mathrm{opt}}(k)$ on $6k + 1$ vertices. -/
def tt1Opt (k : ℕ) : SimpleGraph (Tt1Vert k) :=
  (pathGraph (2 * k + 1)).attachPendants (tt1PendantCount k)
theorem tt1Opt_def (k : ℕ) :
    tt1Opt k = (pathGraph (2 * k + 1)).attachPendants (tt1PendantCount k) := by rfl
/-- Decidable adjacency for `tt1Opt k`. -/
instance instDecidableRelTt1Opt (k : ℕ) : DecidableRel (tt1Opt k).Adj :=
  inferInstanceAs (DecidableRel ((pathGraph (2 * k + 1)).attachPendants (tt1PendantCount k)).Adj)
/-- The `1`-indexed vertex $v_i$ ($1 \le i \le 2k + 1$) on the spine $P_{2k+1}$. -/
def tt1PathVert (k i : ℕ) (hi : 1 ≤ i ∧ i ≤ 2 * k + 1) : Tt1Vert k := Sum.inl ⟨i - 1, by omega⟩
theorem tt1PathVert_def (k i : ℕ) (hi : 1 ≤ i ∧ i ≤ 2 * k + 1) :
    tt1PathVert k i hi = Sum.inl ⟨i - 1, by omega⟩ := by rfl
@[simp] theorem tt1PathVert_inj {k a b : ℕ} {ha : 1 ≤ a ∧ a ≤ 2 * k + 1}
    {hb : 1 ≤ b ∧ b ≤ 2 * k + 1} : tt1PathVert k a ha = tt1PathVert k b hb ↔ a = b := by
  simp only [tt1PathVert_def, Sum.inl.injEq, Fin.ext_iff]; omega

private theorem sum_tt1PendantCount (k : ℕ) :
    ∑ v : Fin (2 * k + 1), tt1PendantCount k v = 4 * k := by
  induction k with
  | zero => simp [tt1PendantCount]
  | succ m ih =>
    rw [show ∑ v : Fin (2 * (m + 1) + 1), tt1PendantCount (m + 1) v =
        ∑ v : Fin ((2 * m + 1 + 1) + 1), (if v.1 % 2 = 1 then 4 else 0) by rfl,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hsum : (∑ x : Fin (2 * m + 1), if x.1 % 2 = 1 then 4 else 0) = 4 * m := ih
    norm_num [hsum, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1 + 1) % 2 = 0 by omega]
    omega

theorem card_tt1Vert (k : ℕ) : Fintype.card (Tt1Vert k) = 6 * k + 1 := by
  dsimp only [Tt1Vert]; rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]; rw [sum_tt1PendantCount]; omega

private theorem deg_pathGraph {m : ℕ} (hm : 2 ≤ m) (v : Fin m) :
    (pathGraph m).degree v = if v.1 = 0 ∨ v.1 = m - 1 then 1 else 2 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hv0 : v.1 = 0
  · have hs : (pathGraph m).neighborFinset v = {⟨1, by omega⟩} := by
      ext ⟨_, _⟩; simp [mem_neighborFinset, pathGraph_adj, Fin.ext_iff, hv0]; omega
    simp [hv0, hs]
  · by_cases hvl : v.1 = m - 1
    · have hs : (pathGraph m).neighborFinset v = {⟨m - 2, by omega⟩} := by
        ext ⟨_, _⟩; simp [mem_neighborFinset, pathGraph_adj, Fin.ext_iff, hvl]; omega
      simp [hvl, hs]
    · have hs : (pathGraph m).neighborFinset v = {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
        ext ⟨_, _⟩
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff]; omega
      have hne : (⟨v.1 - 1, by omega⟩ : Fin m) ≠ ⟨v.1 + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp [hv0, hvl, hs, Finset.card_pair hne]

theorem isTree_tt1Opt (k : ℕ) : (tt1Opt k).IsTree :=
  isTree_attachPendants (isTree_pathGraph_add_one (2 * k)) _
theorem degree_tt1Opt_inr (k : ℕ) (p : Σ v : Fin (2 * k + 1), Fin (tt1PendantCount k v)) :
    (tt1Opt k).degree (Sum.inr p) = 1 := degree_attachPendants_inr _ _ p
theorem degree_tt1Opt_inl {k : ℕ} (hk : 1 ≤ k) (v : Fin (2 * k + 1)) :
    (tt1Opt k).degree (Sum.inl v) =
      if v.1 % 2 = 1 then 6 else if v.1 = 0 ∨ v.1 = 2 * k then 1 else 2 := by
  change ((pathGraph (2 * k + 1)).attachPendants (tt1PendantCount k)).degree (Sum.inl v) = _
  rw [degree_attachPendants_inl, deg_pathGraph (by omega) v, tt1PendantCount_apply]
  have hv := v.2; split_ifs <;> omega
theorem degree_tt1PathVert_even {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i ∧ i ≤ 2 * k + 1)
    (heven : Even i) : (tt1Opt k).degree (tt1PathVert k i hi) = 6 := by
  rw [tt1PathVert_def, degree_tt1Opt_inl hk]; rcases heven with ⟨r, rfl⟩; dsimp only
  split_ifs <;> omega
theorem degree_tt1PathVert_endpoint {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i ∧ i ≤ 2 * k + 1)
    (hend : i = 1 ∨ i = 2 * k + 1) : (tt1Opt k).degree (tt1PathVert k i hi) = 1 := by
  rw [tt1PathVert_def, degree_tt1Opt_inl hk]
  rcases hend with rfl | rfl <;> simp
theorem degree_tt1PathVert_odd_internal {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i ∧ i ≤ 2 * k + 1)
    (hodd : Odd i) (h3 : 3 ≤ i) (hub : i ≤ 2 * k - 1) :
    (tt1Opt k).degree (tt1PathVert k i hi) = 2 := by
  rw [tt1PathVert_def, degree_tt1Opt_inl hk]; rcases hodd with ⟨r, rfl⟩; dsimp only
  split_ifs <;> omega
theorem adj_tt1Opt_tt1PathVert {k i : ℕ} (hi : 1 ≤ i ∧ i + 1 ≤ 2 * k + 1) :
    (tt1Opt k).Adj (tt1PathVert k i ⟨hi.1, by omega⟩)
      (tt1PathVert k (i + 1) ⟨by omega, hi.2⟩) := by
  rw [tt1Opt_def, tt1PathVert_def, tt1PathVert_def, attachPendants_adj_inl_inl, pathGraph_adj]
  left; dsimp only; omega
theorem degree_tt1Opt_mem_one_two_six {k : ℕ} (hk : 1 ≤ k) (z : Tt1Vert k) :
    (tt1Opt k).degree z = 1 ∨ (tt1Opt k).degree z = 2 ∨ (tt1Opt k).degree z = 6 := by
  rcases z with v | p <;>
    [(rw [degree_tt1Opt_inl hk v]; split_ifs <;> omega); exact Or.inl (degree_tt1Opt_inr k p)]
theorem isMaxDegSixTree_tt1Opt {k : ℕ} (hk : 1 ≤ k) : IsMaxDegSixTree (tt1Opt k) :=
  isMaxDegSixTree_mk (isTree_tt1Opt k)
    (fun z ↦ by rcases degree_tt1Opt_mem_one_two_six hk z with h | h | h <;> omega)
    ⟨tt1PathVert k 2 ⟨by omega, by omega⟩, degree_tt1PathVert_even hk _ ⟨1, rfl⟩⟩

theorem adj_degree_pair_tt1Opt {k : ℕ} (hk : 1 ≤ k) {x y : Tt1Vert k}
    (hxy : (tt1Opt k).Adj x y) :
    s((tt1Opt k).degree x, (tt1Opt k).degree y) = s(1, 6) ∨
      s((tt1Opt k).degree x, (tt1Opt k).degree y) = s(2, 6) := by
  have hpendant : ∀ (u : Fin (2 * k + 1)) (p : Σ v, Fin (tt1PendantCount k v)),
      (tt1Opt k).Adj (Sum.inl u) (Sum.inr p) →
      s((tt1Opt k).degree (Sum.inl u), (tt1Opt k).degree (Sum.inr p)) = s(1, 6) := by
    rintro u ⟨v, j⟩ h; rw [tt1Opt_def, attachPendants_adj_inl_inr] at h; subst h
    have hpos : tt1PendantCount k u ≠ 0 := (Fin.pos j).ne'
    have hu : u.1 % 2 = 1 := by
      rw [tt1PendantCount_apply] at hpos; split_ifs at hpos with h1
      · exact h1
      · exact (hpos rfl).elim
    rw [degree_tt1Opt_inl hk u, degree_tt1Opt_inr]; simp [hu, Sym2.eq_swap]
  rcases x with u | p <;> rcases y with v | q
  · rw [tt1Opt_def, attachPendants_adj_inl_inl, pathGraph_adj] at hxy
    rw [degree_tt1Opt_inl hk u, degree_tt1Opt_inl hk v]
    have hpar : (u.1 % 2 = 1 ∧ v.1 % 2 ≠ 1) ∨ (u.1 % 2 ≠ 1 ∧ v.1 % 2 = 1) := by omega
    rcases hpar with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> split_ifs <;> first | contradiction | simp [Sym2.eq]
  · exact Or.inl (hpendant u q hxy)
  · left; rw [Sym2.eq_swap]; exact hpendant v p hxy.symm
  · rw [tt1Opt_def, attachPendants_adj_inr_inr] at hxy; exact hxy.elim

theorem adj_deg_six_tt1Opt {k : ℕ} (hk : 1 ≤ k) {x y : Tt1Vert k} (hxy : (tt1Opt k).Adj x y) :
    (tt1Opt k).degree x = 6 ∨ (tt1Opt k).degree y = 6 := by
  have hp := adj_degree_pair_tt1Opt hk hxy
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hp
  rcases hp with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩) <;> [right; left; right; left] <;> exact h

theorem degreeCount_three_tt1Opt {k : ℕ} (hk : 1 ≤ k) : (tt1Opt k).degreeCount 3 = 0 := by
  rw [SimpleGraph.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ hz; rcases degree_tt1Opt_mem_one_two_six hk z with h | h | h <;> omega

theorem penalty_tt1Opt {k : ℕ} (hk : 1 ≤ k) : penalty (tt1Opt k) = 0 := by
  rw [penalty_eq_zero_iff]; rintro ⟨a, b⟩ hp; rw [mem_penaltyPairs] at hp
  rw [SimpleGraph.edgeDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hm; induction e using Sym2.ind with | _ x y =>
    have hpair := adj_degree_pair_tt1Opt hk (mem_edgeFinset.mp he)
    change s((tt1Opt k).degree x, (tt1Opt k).degree y) = s(a, b) at hm; rw [hm] at hpair
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all

private lemma sigma_fin_ext {α : Type*} {f : α → ℕ} {a b : α} (hab : a = b)
    {i : Fin (f a)} {j : Fin (f b)} (hij : i.1 = j.1) :
    (⟨a, i⟩ : Σ x, Fin (f x)) = ⟨b, j⟩ := by
  subst hab; exact congrArg (Sigma.mk a) (Fin.ext hij)

/-- Spine-reversal automorphism of `tt1Opt k`. -/
def tt1OptReverseIso (k : ℕ) : tt1Opt k ≃g tt1Opt k :=
  let he := attachPendantsCongr (TauCeti.pathGraphRevIso (2 * k + 1)) fun v ↦ by
    rw [tt1PendantCount_apply, tt1PendantCount_apply, TauCeti.pathGraphRevIso_apply, Fin.val_rev]
    have := v.2; split_ifs <;> omega
  ⟨he.toEquiv, by rw [tt1Opt_def]; exact he.map_rel_iff'⟩

@[simp] theorem tt1OptReverseIso_tt1PathVert (k m : ℕ) (hm : 1 ≤ m ∧ m ≤ 2 * k + 1) :
    tt1OptReverseIso k (tt1PathVert k m hm) =
      tt1PathVert k (2 * k + 2 - m) ⟨by omega, by omega⟩ := by
  rw [tt1PathVert_def, tt1PathVert_def]
  exact congrArg Sum.inl
    (by rw [TauCeti.pathGraphRevIso_apply, Fin.ext_iff, Fin.val_rev]; dsimp only; omega)

theorem tt1OptReverseIso_inr (k : ℕ) (w : Fin (2 * k + 1)) (r : Fin (tt1PendantCount k w)) :
    tt1OptReverseIso k (Sum.inr ⟨w, r⟩) = Sum.inr ⟨w.rev, r.cast (by
      simp only [tt1PendantCount_apply, Fin.val_rev]; split_ifs <;> omega)⟩ :=
  congrArg Sum.inr (sigma_fin_ext (TauCeti.pathGraphRevIso_apply w) rfl)

private def swapLeafIso {U : Type*} [DecidableEq U] (G : SimpleGraph U) {a b c : U}
    (ha : ∀ z, G.Adj a z ↔ z = c) (hb : ∀ z, G.Adj b z ↔ z = c) : G ≃g G :=
  ⟨Equiv.swap a b, fun {x y} ↦ by
    have hc : Equiv.swap a b c = c := Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ G.irrefl ((ha a).mpr h.symm)) (fun h ↦ G.irrefl ((hb b).mpr h.symm))
    have hfw (x y) (h : G.Adj x y) : G.Adj (Equiv.swap a b x) (Equiv.swap a b y) := by
      rcases eq_or_ne x a with rfl | hxa; · rw [(ha y).mp h, hc]; simp [(hb c).mpr rfl]
      rcases eq_or_ne x b with rfl | hxb; · rw [(hb y).mp h, hc]; simp [(ha c).mpr rfl]
      rcases eq_or_ne y a with rfl | hya; · rw [(ha x).mp h.symm, hc]; simp [hb, adj_comm]
      rcases eq_or_ne y b with rfl | hyb; · rw [(hb x).mp h.symm, hc]; simp [ha, adj_comm]
      rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb]
    exact ⟨fun h ↦ by simpa using hfw _ _ h, hfw x y⟩⟩

/-- Automorphism of `tt1Opt k` swapping `tt1PathVert k 1 _` with a pendant leaf attached to
`tt1PathVert k 2 _`. -/
def tt1OptSwapLeftLeafIso {k : ℕ} (hk : 1 ≤ k) (j : Fin 4) : tt1Opt k ≃g tt1Opt k :=
  swapLeafIso (tt1Opt k) (a := tt1PathVert k 1 ⟨by omega, by omega⟩)
    (b := Sum.inr ⟨⟨1, by omega⟩, j.cast (by simp)⟩) (c := tt1PathVert k 2 ⟨by omega, by omega⟩)
    (by rintro (m | ⟨w, r⟩)
        · rw [tt1Opt_def, tt1PathVert_def, tt1PathVert_def, attachPendants_adj_inl_inl,
            pathGraph_adj, Sum.inl.injEq, Fin.ext_iff]; dsimp only; omega
        · simp only [tt1Opt_def, tt1PathVert_def, attachPendants_adj_inl_inr, reduceCtorEq,
            iff_false]; rintro rfl; exact absurd r.isLt (by simp))
    (by rintro (m | ⟨w, r⟩) <;> simp [tt1Opt_def, tt1PathVert_def])

@[simp] theorem tt1OptSwapLeftLeafIso_left {k : ℕ} (hk : 1 ≤ k) (j : Fin 4) :
    tt1OptSwapLeftLeafIso hk j (tt1PathVert k 1 ⟨by omega, by omega⟩) =
      Sum.inr ⟨⟨1, by omega⟩, j.cast (by simp)⟩ := by simp [tt1OptSwapLeftLeafIso, swapLeafIso]

@[simp] theorem tt1OptSwapLeftLeafIso_pendant {k : ℕ} (hk : 1 ≤ k) (j : Fin 4) :
    tt1OptSwapLeftLeafIso hk j (Sum.inr ⟨⟨1, by omega⟩, j.cast (by simp)⟩) =
      tt1PathVert k 1 ⟨by omega, by omega⟩ := by simp [tt1OptSwapLeftLeafIso, swapLeafIso]

end Papers.arxiv_2602_01262
