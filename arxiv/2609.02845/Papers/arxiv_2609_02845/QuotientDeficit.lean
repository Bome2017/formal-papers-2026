/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxue Hu, Jiangxu Kong, Yiqiao Wang,
   "Degeneracy bounds, stability, and a sharp gap for $B$-colorings", arXiv:2609.02845,
   https://arxiv.org/abs/2609.02845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02845.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Local Deficit Identity and the Weighted False-Twin Quotient

This module proves the local identity for the edge deficit $D(uv)$ on a $\Delta$-regular
simple graph, constructs the weighted false-twin quotient $(Q, w)$, proves its structural
properties, and establishes the quotient deficit formula and remainder decomposition, following
Xiaoxue Hu, Jiangxu Kong, and Yiqiao Wang, *Degeneracy bounds, stability, and a sharp gap for
$B$-colorings* (`arXiv:2609.02845`).

## Main declarations

- **Local identity**: `lem_local_identity`.
- **False-twin quotient**: `FalseTwinClass`, `quotientGraph`, `quotientGraphHom`, `classWeight`,
  `lem_quotient_properties`.
- **Quotient invariants and formulas**: `quotientEta`, `quotientEta_symm`, `one_le_quotientEta`,
  `quotientDeficit`, `quotientCommonEdgeCount`, `lem_quotient_formula`, `basic_D_bound`,
  `quotientRemainder`, `R_formula`.

## Source correspondence

Corresponds to
`Degeneracy_bounds_stability_and_a_sharp_gap_for_B-coloring.tex`
(within `\label{sec:clean}`):
- `\label{lem:local-identity}`: `lem_local_identity`.
- `\label{lem:quotient-properties}`: `lem_quotient_properties`.
- `\label{eq:eta-symmetric}`, `\label{eq:eta-positive}`: `quotientEta_symm`, `one_le_quotientEta`.
- `\label{lem:quotient-formula}`, `\label{eq:basic-D-bound}`: `lem_quotient_formula`,
  `basic_D_bound`.
- `\label{eq:R-def}`, `\label{eq:R-formula}`: `quotientRemainder`, `R_formula`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_02845

/-! ### 1. Local Identity for Edge Deficit -/
section LocalIdentity
variable {V : Type*}

private lemma sum_card_inter_eq_oppositeCount_add_induce [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    ∑ x ∈ G.neighborFinset u \ {v},
        (G.neighborFinset x ∩ (G.neighborFinset v \ {u})).card =
      oppositeCount G u v +
        #((G.induce (((G.neighborFinset u \ {v}) ∩
          (G.neighborFinset v \ {u}) : Finset V) : Set V)).edgeFinset) := by
  let A := G.neighborFinset u \ {v}
  let B := G.neighborFinset v \ {u}
  let T := A ∩ B
  let P : Finset (V × V) := (A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2
  have hsum : ∑ x ∈ A, (G.neighborFinset x ∩ B).card = P.card := by
    have hpair : ∀ x ∈ A, (G.neighborFinset x ∩ B).card = (B.filter (G.Adj x)).card := by
      intro x _; congr 1; ext y
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter]; exact and_comm
    rw [Finset.sum_congr rfl hpair]
    simp only [P, Finset.card_filter, Finset.sum_product]
  let Opp : Finset (Sym2 V) := (oppositeEdgesFinset G u v).image Subtype.val
  have hOpp_card : Opp.card = oppositeCount G u v := by
    rw [oppositeCount_def]; exact Finset.card_image_of_injective _ Subtype.val_injective
  have hmem_Opp : ∀ {e : Sym2 V},
      e ∈ Opp ↔ ∃ a ∈ A, ∃ b ∈ B, G.Adj a b ∧ e = s(a, b) := by
    intro e
    simp only [Opp, A, B, Finset.mem_image, mem_oppositeEdgesFinset, Subtype.exists,
      Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun ⟨e', he', ⟨a, b, hua, hav, hvb, hbu, heq⟩, he'e⟩ ↦
      ⟨a, ⟨hua, hav⟩, b, ⟨hvb, hbu⟩, (G.mem_edgeSet).mp (heq ▸ he'), he'e ▸ heq⟩,
      fun ⟨a, ⟨hua, hav⟩, b, ⟨hvb, hbu⟩, hab, heq⟩ ↦
      ⟨s(a, b), (G.mem_edgeSet).mpr hab, ⟨a, b, hua, hav, hvb, hbu, rfl⟩, heq.symm⟩⟩
  let ET : Finset (Sym2 V) := (G.induce (T : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  have hET_card : ET.card = #(G.induce (T : Set V)).edgeFinset :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hET_sub : ET ⊆ Opp := by
    intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he; rw [mem_edgeFinset] at he'
    induction e' using Sym2.ind with | _ x y =>
      exact hmem_Opp.mpr ⟨x.1, (Finset.mem_inter.mp x.2).1, y.1, (Finset.mem_inter.mp y.2).2,
        he', rfl⟩
  have hfib : P.card = ∑ e ∈ Opp, (P.filter fun p : V × V ↦ s(p.1, p.2) = e).card :=
    Finset.card_eq_sum_card_fiberwise fun p hp ↦ by
      have hp' := Finset.mem_filter.mp hp; have hprod := Finset.mem_product.mp hp'.1
      exact hmem_Opp.mpr ⟨p.1, hprod.1, p.2, hprod.2, hp'.2, rfl⟩
  have hfiber_card : ∀ e ∈ Opp,
      (P.filter fun p : V × V ↦ s(p.1, p.2) = e).card = 1 + if e ∈ ET then 1 else 0 := by
    intro e he
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := hmem_Opp.mp he
    have hpa : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    by_cases heT : s(a, b) ∈ ET
    · have hba : (b, a) ∈ P := by
        obtain ⟨e', _, heq⟩ := Finset.mem_image.mp heT
        have haT : a ∈ T := by
          obtain ⟨⟨x, hx⟩, _, hxa⟩ := Sym2.mem_map.mp (heq ▸ Sym2.mem_mk_left a b)
          exact hxa ▸ hx
        have hbT : b ∈ T := by
          obtain ⟨⟨y, hy⟩, _, hyb⟩ := Sym2.mem_map.mp (heq ▸ Sym2.mem_mk_right a b)
          exact hyb ▸ hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_inter.mp hbT).1, (Finset.mem_inter.mp haT).2⟩, hab.symm⟩
      have hset : P.filter (fun p : V × V ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        exact ⟨fun ⟨_, hxy⟩ ↦ Sym2.eq_iff.mp hxy, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          [exact ⟨hpa, rfl⟩; exact ⟨hba, Sym2.eq_swap⟩]⟩
      rw [hset, Finset.card_pair (fun h ↦ hab.ne (Prod.ext_iff.mp h).1),
        ite_eq_left_iff.mpr (fun h ↦ absurd heT h)]
    · have hset : P.filter (fun p : V × V ↦ s(p.1, p.2) = s(a, b)) = {(a, b)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff]
        refine ⟨fun ⟨hxyP, hxy⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ by subst hx hy; exact ⟨hpa, rfl⟩⟩
        rcases Sym2.eq_iff.mp hxy with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · exact ⟨hxa, hyb⟩
        · exfalso
          have hprod := Finset.mem_product.mp (Finset.mem_filter.mp hxyP).1
          have haT : a ∈ T := Finset.mem_inter.mpr ⟨ha, hya ▸ hprod.2⟩
          have hbT : b ∈ T := Finset.mem_inter.mpr ⟨hxb ▸ hprod.1, hb⟩
          have he' : s((⟨a, haT⟩ : (T : Set V)), ⟨b, hbT⟩) ∈
              (G.induce (T : Set V)).edgeFinset := mem_edgeFinset.mpr hab
          exact heT (Finset.mem_image.mpr ⟨_, he', rfl⟩)
      rw [hset, Finset.card_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h heT)]
  rw [hsum, hfib, Finset.sum_congr rfl hfiber_card, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
    Finset.inter_comm, Finset.inter_eq_left.mpr hET_sub, hOpp_card, hET_card]

/-- Local deficit identity on a $\Delta$-regular simple graph: for any adjacent `u` and `v`,
`edgeDeficit G Δ u v` equals `∑ x ∈ A, (G.neighborFinset x \ G.neighborFinset v).card` plus the
number of edges inside the common-neighbor set `T = A ∩ B`. -/
theorem lem_local_identity [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) {u v : V} (huv : G.Adj u v) :
    let A := G.neighborFinset u \ {v}
    let B := G.neighborFinset v \ {u}
    let T := A ∩ B
    edgeDeficit G Δ u v =
      ∑ x ∈ A, (G.neighborFinset x \ G.neighborFinset v).card +
        #(G.induce (T : Set V)).edgeFinset := by
  intro A B T
  have hΔ : 1 ≤ Δ := by
    have hpos : 0 < G.degree u := huv.degree_pos_left
    rwa [hreg u] at hpos
  have hAcard : A.card = Δ - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((mem_neighborFinset G u v).mpr huv)), Finset.card_singleton,
      card_neighborFinset_eq_degree, hreg u]
  have hterm : ∀ x ∈ A,
      (G.neighborFinset x \ G.neighborFinset v).card + (G.neighborFinset x ∩ B).card =
        Δ - 1 := by
    intro x hx
    have hux : G.Adj u x := (mem_neighborFinset G u x).mp (Finset.mem_sdiff.mp hx).1
    have hu_in_x : u ∈ G.neighborFinset x := (mem_neighborFinset G x u).mpr hux.symm
    have hu_in_v : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr huv.symm
    have hnv : G.neighborFinset v = insert u B := by
      ext z; simp only [B, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun hz ↦ by by_cases hzu : z = u <;> [exact Or.inl hzu; exact Or.inr ⟨hz, hzu⟩],
        by rintro (rfl | ⟨hz, _⟩) <;> [exact hu_in_v; exact hz]⟩
    have hinter : G.neighborFinset x ∩ G.neighborFinset v = insert u (G.neighborFinset x ∩ B) := by
      rw [hnv, Finset.inter_insert_of_mem hu_in_x]
    have hcard_inter : (G.neighborFinset x ∩ G.neighborFinset v).card =
        (G.neighborFinset x ∩ B).card + 1 := by
      rw [hinter, Finset.card_insert_of_notMem (by simp [B])]
    have hfull : (G.neighborFinset x \ G.neighborFinset v).card +
        (G.neighborFinset x ∩ G.neighborFinset v).card = Δ := by
      rw [Finset.card_sdiff_add_card_inter, card_neighborFinset_eq_degree, hreg x]
    omega
  have hsum_eq : ∑ x ∈ A, (G.neighborFinset x \ G.neighborFinset v).card +
      ∑ x ∈ A, (G.neighborFinset x ∩ B).card = (Δ - 1) ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      hAcard, sq]
  have hdc := sum_card_inter_eq_oppositeCount_add_induce G u v
  have hdef := oppositeCount_add_edgeDeficit huv (fun w ↦ (hreg w).le)
  dsimp only [A, B, T] at hsum_eq ⊢
  omega

end LocalIdentity

/-! ### 2. The False-Twin Quotient `(Q, w)` and Its Properties -/
section FalseTwinQuotient
variable {V : Type*}

/-- The vertex type of the false-twin quotient of `G`, whose elements are equivalence classes
under `falseTwinSetoid G`. -/
abbrev FalseTwinClass (G : SimpleGraph V) := Quotient (falseTwinSetoid G)

/-- Equality of false-twin classes in terms of `IsFalseTwin`. -/
theorem falseTwinClass_mk_eq_iff {G : SimpleGraph V} {x y : V} :
    (⟦x⟧ : FalseTwinClass G) = ⟦y⟧ ↔ IsFalseTwin G x y := by
  rw [Quotient.eq, falseTwinSetoid_iff]

/-- Swapping two false twins `x` and `y` induces a graph automorphism of `G`. -/
def falseTwinSwapIso [DecidableEq V] {G : SimpleGraph V} {x y : V} (h : IsFalseTwin G x y) :
    G ≃g G where
  toEquiv := Equiv.swap x y
  map_rel_iff' {a b} := by
    have hns : G.neighborSet x = G.neighborSet y := isFalseTwin_iff.mp h
    have hstep : ∀ u v, G.Adj u v → G.Adj (Equiv.swap x y u) (Equiv.swap x y v) := by
      intro u v huv
      by_cases hux : u = x
      · subst hux
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huv.ne'
          (fun hvy ↦ h.not_adj (by subst hvy; exact huv))]
        exact (mem_neighborSet G y v).mp (hns ▸ huv)
      · by_cases huy : u = y
        · subst huy
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
            (fun hvx ↦ h.not_adj (by subst hvx; exact huv.symm)) huv.ne']
          exact (mem_neighborSet G x v).mp (hns.symm ▸ huv)
        · by_cases hvx : v = x
          · subst hvx; rw [Equiv.swap_apply_of_ne_of_ne hux huy, Equiv.swap_apply_left]
            exact ((mem_neighborSet G y u).mp (hns ▸ huv.symm)).symm
          · by_cases hvy : v = y
            · subst hvy; rw [Equiv.swap_apply_of_ne_of_ne hux huy, Equiv.swap_apply_right]
              exact ((mem_neighborSet G x u).mp (hns.symm ▸ huv.symm)).symm
            · rwa [Equiv.swap_apply_of_ne_of_ne hux huy, Equiv.swap_apply_of_ne_of_ne hvx hvy]
    exact ⟨fun h' ↦ by simpa using hstep _ _ h', fun h' ↦ hstep a b h'⟩

@[simp]
theorem falseTwinSwapIso_apply [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (h : IsFalseTwin G x y) (z : V) : falseTwinSwapIso h z = Equiv.swap x y z := (rfl)

/-- The false-twin quotient graph `Q` of `G`: two classes are adjacent iff representatives of
them are adjacent in `G`. -/
def quotientGraph (G : SimpleGraph V) : SimpleGraph (FalseTwinClass G) where
  Adj := Quotient.lift₂ G.Adj fun x₁ y₁ x₂ y₂ hx hy ↦ propext <| by
    have h₁ : G.neighborSet x₁ = G.neighborSet x₂ :=
      isFalseTwin_iff.mp ((falseTwinSetoid_iff G x₁ x₂).mp hx)
    have h₂ : G.neighborSet y₁ = G.neighborSet y₂ :=
      isFalseTwin_iff.mp ((falseTwinSetoid_iff G y₁ y₂).mp hy)
    calc G.Adj x₁ y₁
        ↔ y₁ ∈ G.neighborSet x₁ := Iff.rfl
      _ ↔ y₁ ∈ G.neighborSet x₂ := by rw [h₁]
      _ ↔ x₂ ∈ G.neighborSet y₁ := G.adj_comm _ _
      _ ↔ x₂ ∈ G.neighborSet y₂ := by rw [h₂]
      _ ↔ G.Adj x₂ y₂ := G.adj_comm _ _
  symm := ⟨Quotient.ind₂ fun _ _ h ↦ h.symm⟩
  loopless := ⟨Quotient.ind fun x h ↦ G.loopless.irrefl x h⟩

/-- Adjacency of equivalence classes in `quotientGraph G` reduces to adjacency in `G`. -/
@[simp, grind =]
theorem quotientGraph_adj_mk {G : SimpleGraph V} {x y : V} :
    (quotientGraph G).Adj (⟦x⟧ : FalseTwinClass G) ⟦y⟧ ↔ G.Adj x y :=
  Iff.rfl

/-- Decidable adjacency on `G` induces decidable adjacency on `quotientGraph G`. -/
instance instDecidableRelQuotientGraphAdj {G : SimpleGraph V} [DecidableRel G.Adj] :
    DecidableRel (quotientGraph G).Adj := fun X Y ↦
  Quotient.recOnSubsingleton₂ X Y fun x y ↦ inferInstanceAs (Decidable (G.Adj x y))

/-- The canonical surjective graph homomorphism `G →g quotientGraph G`. -/
def quotientGraphHom (G : SimpleGraph V) : G →g quotientGraph G where
  toFun := Quotient.mk (falseTwinSetoid G)
  map_rel' h := quotientGraph_adj_mk.mpr h

@[simp]
theorem quotientGraphHom_apply (G : SimpleGraph V) (v : V) :
    quotientGraphHom G v = (⟦v⟧ : FalseTwinClass G) := (rfl)

/-- `quotientGraphHom G` is surjective. -/
theorem quotientGraphHom_surjective (G : SimpleGraph V) :
    Function.Surjective (quotientGraphHom G) :=
  Quotient.mk_surjective

/-- The weight `w(X) = |X|` of a false-twin class `X : FalseTwinClass G`. -/
noncomputable def classWeight (G : SimpleGraph V) [Fintype V] (X : FalseTwinClass G) : ℕ := by
  classical exact (Finset.univ.filter fun v : V ↦ (⟦v⟧ : FalseTwinClass G) = X).card

/-- Definitional expansion of `classWeight` for an arbitrary `DecidableEq` instance. -/
theorem classWeight_def (G : SimpleGraph V) [Fintype V] [DecidableEq (FalseTwinClass G)]
    (X : FalseTwinClass G) :
    classWeight G X = (Finset.univ.filter fun v : V ↦ (⟦v⟧ : FalseTwinClass G) = X).card := by
  classical rw [classWeight]; congr!

/-- Every false-twin class has positive weight (`1 ≤ classWeight G X`). -/
theorem classWeight_pos (G : SimpleGraph V) [Fintype V] (X : FalseTwinClass G) :
    1 ≤ classWeight G X := by
  classical
  rw [classWeight]
  exact Finset.card_pos.mpr ⟨X.out, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq X⟩⟩

/-- Vertices in the same false-twin class are nonadjacent. -/
theorem quotientGraph_not_adj_of_eq {G : SimpleGraph V} {x y : V}
    (h : (⟦x⟧ : FalseTwinClass G) = ⟦y⟧) : ¬ G.Adj x y :=
  (falseTwinClass_mk_eq_iff.mp h).not_adj

/-- Every vertex `X` of `quotientGraph G` has weighted degree `∑ Y ∈ N_Q(X), w(Y) = Δ` when
`G` is `Δ`-regular. -/
theorem sum_neighborFinset_classWeight_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) (X : FalseTwinClass G) :
    ∑ Y ∈ (quotientGraph G).neighborFinset X, classWeight G Y = Δ := by
  classical
  obtain ⟨u, rfl⟩ := Quotient.exists_rep X
  have hmaps : ∀ v ∈ G.neighborFinset u,
      (⟦v⟧ : FalseTwinClass G) ∈ (quotientGraph G).neighborFinset ⟦u⟧ := fun v hv ↦
    (mem_neighborFinset _ _ _).mpr (quotientGraph_adj_mk.mpr ((mem_neighborFinset G u v).mp hv))
  rw [← hreg u, ← card_neighborFinset_eq_degree,
    Finset.card_eq_sum_card_fiberwise (f := fun v : V ↦ (⟦v⟧ : FalseTwinClass G)) hmaps]
  refine Finset.sum_congr rfl fun Y hY ↦ ?_
  have hfib : (G.neighborFinset u).filter (fun v : V ↦ (⟦v⟧ : FalseTwinClass G) = Y) =
      Finset.univ.filter fun v : V ↦ (⟦v⟧ : FalseTwinClass G) = Y := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
    refine ⟨fun h ↦ h.2, fun hv ↦ ⟨?_, hv⟩⟩
    rw [← quotientGraph_adj_mk, hv]
    exact (mem_neighborFinset (quotientGraph G) ⟦u⟧ Y).mp hY
  rw [hfib, ← classWeight_def G Y]

/-- Distinct vertices of `quotientGraph G` have distinct neighbor finsets. -/
theorem quotientGraph_neighborFinset_ne_of_ne {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {P R : FalseTwinClass G} (hPR : P ≠ R) :
    (quotientGraph G).neighborFinset P ≠ (quotientGraph G).neighborFinset R := by
  intro heq
  obtain ⟨p, rfl⟩ := Quotient.exists_rep P
  obtain ⟨r, rfl⟩ := Quotient.exists_rep R
  apply hPR
  apply Quotient.sound
  change (falseTwinSetoid G).r p r
  rw [falseTwinSetoid_iff, isFalseTwin_iff]
  ext z
  change G.Adj p z ↔ G.Adj r z
  have hz : (⟦z⟧ : FalseTwinClass G) ∈ (quotientGraph G).neighborFinset ⟦p⟧ ↔
      (⟦z⟧ : FalseTwinClass G) ∈ (quotientGraph G).neighborFinset ⟦r⟧ := by
    rw [heq]
  simpa only [mem_neighborFinset, quotientGraph_adj_mk] using hz

/-- If `G` is nonbipartite, then `quotientGraph G` is nonbipartite. -/
theorem quotientGraph_not_isBipartite {G : SimpleGraph V} (hnb : ¬ G.IsBipartite) :
    ¬ (quotientGraph G).IsBipartite :=
  fun hbip ↦ hnb (hbip.of_hom (quotientGraphHom G))

/-- If `G` is connected, then `quotientGraph G` is connected. -/
theorem quotientGraph_connected {G : SimpleGraph V} (hconn : G.Connected) :
    (quotientGraph G).Connected :=
  hconn.map (quotientGraphHom G) (quotientGraphHom_surjective G)

/-- Bundled structural properties of the false-twin quotient `quotientGraph G`. -/
theorem lem_quotient_properties {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    (∀ x y : V, (⟦x⟧ : FalseTwinClass G) = ⟦y⟧ → ¬ G.Adj x y) ∧
    (∀ x y : V, (quotientGraph G).Adj (⟦x⟧ : FalseTwinClass G) ⟦y⟧ ↔ G.Adj x y) ∧
    (∀ X : FalseTwinClass G, ∑ Y ∈ (quotientGraph G).neighborFinset X, classWeight G Y = Δ) ∧
    (∀ P R : FalseTwinClass G, P ≠ R →
      (quotientGraph G).neighborFinset P ≠ (quotientGraph G).neighborFinset R) ∧
    ¬ (quotientGraph G).IsBipartite ∧
    (quotientGraph G).Connected :=
  ⟨fun _ _ h ↦ quotientGraph_not_adj_of_eq h, fun _ _ ↦ quotientGraph_adj_mk,
    sum_neighborFinset_classWeight_eq hreg, fun _ _ h ↦ quotientGraph_neighborFinset_ne_of_ne h,
    quotientGraph_not_isBipartite hnb, quotientGraph_connected hconn⟩

end FalseTwinQuotient

/-! ### 3. Quotient Invariants, Deficit Formula, and Remainder -/
section QuotientInvariants
variable {V W : Type*}

/-- The weighted neighborhood difference `η(P, R) = ∑ Z ∈ N_Q(P) \ N_Q(R), w(Z)` in
`quotientGraph G`. -/
noncomputable def quotientEta (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (P R : FalseTwinClass G) : ℕ :=
  ∑ Z ∈ (quotientGraph G).neighborFinset P \ (quotientGraph G).neighborFinset R, classWeight G Z

/-- Definitional expansion of `quotientEta`. -/
theorem quotientEta_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (P R : FalseTwinClass G) :
    quotientEta G P R =
      ∑ Z ∈ (quotientGraph G).neighborFinset P \ (quotientGraph G).neighborFinset R,
        classWeight G Z := (rfl)

@[simp]
theorem quotientEta_self (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (P : FalseTwinClass G) :
    quotientEta G P P = 0 := by
  simp [quotientEta_def]

/-- `quotientEta G P R` plus the total weight of common quotient neighbors equals `Δ`. -/
theorem quotientEta_add_sum_inter {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) (P R : FalseTwinClass G) :
    quotientEta G P R +
      ∑ Z ∈ (quotientGraph G).neighborFinset P ∩ (quotientGraph G).neighborFinset R,
        classWeight G Z = Δ := by
  rw [quotientEta_def, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
    Finset.sdiff_union_inter, sum_neighborFinset_classWeight_eq hreg P]

/-- Symmetry of the weighted neighborhood difference: `η(P, R) = η(R, P)`. -/
theorem quotientEta_symm {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) (P R : FalseTwinClass G) :
    quotientEta G P R = quotientEta G R P := by
  have h₁ := quotientEta_add_sum_inter hreg P R
  have h₂ := quotientEta_add_sum_inter hreg R P
  rw [Finset.inter_comm] at h₂
  omega

/-- Distinct vertices `P ≠ R` in the quotient of a regular graph satisfy `1 ≤ η(P, R)`. -/
theorem one_le_quotientEta {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) {P R : FalseTwinClass G} (hPR : P ≠ R) :
    1 ≤ quotientEta G P R := by
  by_contra! hzero
  have hsub : ∀ A B : FalseTwinClass G, quotientEta G A B = 0 →
      (quotientGraph G).neighborFinset A ⊆ (quotientGraph G).neighborFinset B := by
    intro A B h0 Z hZA
    rw [quotientEta_def, Finset.sum_eq_zero_iff] at h0
    by_contra hZB
    have hpos := classWeight_pos G Z
    have hz := h0 Z (Finset.mem_sdiff.mpr ⟨hZA, hZB⟩)
    omega
  have h0 : quotientEta G P R = 0 := by omega
  have h0' : quotientEta G R P = 0 := (quotientEta_symm hreg P R).symm.trans h0
  exact quotientGraph_neighborFinset_ne_of_ne hPR
    (Finset.Subset.antisymm (hsub P R h0) (hsub R P h0'))

/-- For any vertices `x, v`, `(G.neighborFinset x \ G.neighborFinset v).card` equals
`quotientEta G ⟦x⟧ ⟦v⟧`. -/
theorem card_sdiff_neighborFinset_eq_quotientEta {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] (x v : V) :
    (G.neighborFinset x \ G.neighborFinset v).card = quotientEta G ⟦x⟧ ⟦v⟧ := by
  have hmaps : ∀ z ∈ G.neighborFinset x \ G.neighborFinset v,
      (⟦z⟧ : FalseTwinClass G) ∈
        (quotientGraph G).neighborFinset ⟦x⟧ \ (quotientGraph G).neighborFinset ⟦v⟧ := by
    intro z hz
    obtain ⟨hzx, hzv⟩ := Finset.mem_sdiff.mp hz
    rw [Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset, quotientGraph_adj_mk,
      quotientGraph_adj_mk]
    exact ⟨(mem_neighborFinset G x z).mp hzx, fun h ↦ hzv ((mem_neighborFinset G v z).mpr h)⟩
  rw [quotientEta_def, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun Z hZ ↦ ?_
  have hfib : (G.neighborFinset x \ G.neighborFinset v).filter
        (fun z : V ↦ (⟦z⟧ : FalseTwinClass G) = Z) =
      Finset.univ.filter fun z : V ↦ (⟦z⟧ : FalseTwinClass G) = Z := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, mem_neighborFinset]
    refine ⟨fun h ↦ h.2, fun hz ↦ ⟨?_, hz⟩⟩
    rw [Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset] at hZ
    exact ⟨quotientGraph_adj_mk.mp (hz ▸ hZ.1), fun hvz ↦ hZ.2 (hz ▸ quotientGraph_adj_mk.mpr hvz)⟩
  rw [hfib, ← classWeight_def G Z]

/-- Graph isomorphisms preserve `oppositeCount`. -/
theorem oppositeCount_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (u v : V) :
    oppositeCount G u v = oppositeCount H (φ u) (φ v) := by
  rw [oppositeCount_def, oppositeCount_def]
  refine Finset.card_bij (fun e _ ↦ φ.mapEdgeSet e) ?_ ?_ ?_
  · intro f hf
    obtain ⟨a, b, hua, hav, hvb, hbu, hfeq⟩ := mem_oppositeEdgesFinset.mp hf
    refine mem_oppositeEdgesFinset.mpr ⟨φ a, φ b, φ.map_rel_iff.mpr hua,
      φ.injective.ne hav, φ.map_rel_iff.mpr hvb, φ.injective.ne hbu, ?_⟩
    simp [Iso.mapEdgeSet, Hom.mapEdgeSet, hfeq]
  · intro e₁ _ e₂ _ heq
    exact φ.mapEdgeSet.injective heq
  · intro f' hf'
    obtain ⟨a', b', hua', hav', hvb', hbu', hfeq'⟩ := mem_oppositeEdgesFinset.mp hf'
    refine ⟨φ.mapEdgeSet.symm f', mem_oppositeEdgesFinset.mpr
      ⟨φ.symm a', φ.symm b', by simpa using φ.symm.map_rel_iff.mpr hua',
        fun h ↦ hav' (by simpa using congrArg φ h),
        by simpa using φ.symm.map_rel_iff.mpr hvb',
        fun h ↦ hbu' (by simpa using congrArg φ h), ?_⟩, φ.mapEdgeSet.apply_symm_apply f'⟩
    simp [Iso.mapEdgeSet, Hom.mapEdgeSet, hfeq']

/-- Replacing a vertex by a false twin preserves `oppositeCount`. -/
theorem oppositeCount_eq_of_isFalseTwin_left {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {u₁ u₂ : V} (hu : IsFalseTwin G u₁ u₂) (v : V) :
    oppositeCount G u₁ v = oppositeCount G u₂ v := by
  classical
  by_cases hv : v = u₁ ∨ v = u₂
  · have h₁ : ¬ G.Adj u₁ v := by
      rcases hv with rfl | rfl <;> [exact G.loopless.irrefl _; exact hu.not_adj]
    have h₂ : ¬ G.Adj u₂ v := by
      rcases hv with rfl | rfl
      · exact fun h ↦ hu.not_adj h.symm
      · exact G.loopless.irrefl _
    have hns : G.neighborSet u₁ = G.neighborSet u₂ := isFalseTwin_iff.mp hu
    have hsame : oppositeEdgesFinset G u₁ v = oppositeEdgesFinset G u₂ v := by
      ext f
      simp only [mem_oppositeEdgesFinset]
      refine ⟨fun ⟨a, b, hua, hav, hvb, hbu, hf⟩ ↦ ?_,
        fun ⟨a, b, hua, hav, hvb, hbu, hf⟩ ↦ ?_⟩
      · refine ⟨a, b, (mem_neighborSet G u₂ a).mp (hns ▸ hua), hav, hvb, ?_, hf⟩
        rintro rfl; exact h₂ hvb.symm
      · refine ⟨a, b, (mem_neighborSet G u₁ a).mp (hns.symm ▸ hua), hav, hvb, ?_, hf⟩
        rintro rfl; exact h₁ hvb.symm
    simp only [oppositeCount_def, hsame]
  · push Not at hv
    have h := oppositeCount_eq_of_iso (falseTwinSwapIso hu) u₁ v
    simpa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv.1 hv.2] using h

/-- `edgeDeficit G Δ` is invariant under replacing either endpoint by a false twin. -/
theorem edgeDeficit_eq_of_isFalseTwin {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (Δ : ℕ) {u₁ v₁ u₂ v₂ : V} (hu : IsFalseTwin G u₁ u₂) (hv : IsFalseTwin G v₁ v₂) :
    edgeDeficit G Δ u₁ v₁ = edgeDeficit G Δ u₂ v₂ := by
  simp only [edgeDeficit_def]
  have h₁ := oppositeCount_eq_of_isFalseTwin_left hu v₁
  have h₂ : oppositeCount G u₂ v₁ = oppositeCount G u₂ v₂ := by
    rw [oppositeCount_symm, oppositeCount_eq_of_isFalseTwin_left hv u₂, oppositeCount_symm]
  rw [h₁, h₂]

/-- The well-defined edge deficit `D(X, Y)` on pairs of false-twin classes. -/
noncomputable def quotientDeficit (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (Δ : ℕ) (X Y : FalseTwinClass G) : ℕ :=
  Quotient.liftOn₂ X Y (edgeDeficit G Δ) fun _ _ _ _ hu hv ↦
    edgeDeficit_eq_of_isFalseTwin Δ ((falseTwinSetoid_iff G _ _).mp hu)
      ((falseTwinSetoid_iff G _ _).mp hv)

@[simp]
theorem quotientDeficit_mk (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (Δ : ℕ) (u v : V) :
    quotientDeficit G Δ ⟦u⟧ ⟦v⟧ = edgeDeficit G Δ u v := (rfl)

/-- Symmetry of `quotientDeficit`. -/
theorem quotientDeficit_symm (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (Δ : ℕ) (X Y : FalseTwinClass G) :
    quotientDeficit G Δ X Y = quotientDeficit G Δ Y X := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep X
  obtain ⟨v, rfl⟩ := Quotient.exists_rep Y
  exact edgeDeficit_symm G Δ u v

/-- The number `e_G(T_{XY})` of edges in `G` with both endpoints in the common neighborhood
`T_{XY} = N_G(u) ∩ N_G(v)` of representatives `u ∈ X` and `v ∈ Y`. -/
noncomputable def quotientCommonEdgeCount (G : SimpleGraph V)
    (X Y : FalseTwinClass G) : ℕ :=
  Quotient.liftOn₂ X Y (fun u v ↦ Nat.card (G.induce (G.commonNeighbors u v)).edgeSet)
    fun u₁ v₁ u₂ v₂ hu hv ↦ by
      have hset : G.commonNeighbors u₁ v₁ = G.commonNeighbors u₂ v₂ := by
        ext z; simp only [commonNeighbors, Set.mem_inter_iff]
        rw [isFalseTwin_iff.mp ((falseTwinSetoid_iff G u₁ u₂).mp hu),
          isFalseTwin_iff.mp ((falseTwinSetoid_iff G v₁ v₂).mp hv)]
      rw [hset]

@[simp]
theorem quotientCommonEdgeCount_mk (G : SimpleGraph V) (u v : V) :
    quotientCommonEdgeCount G ⟦u⟧ ⟦v⟧ =
      Nat.card (G.induce (G.commonNeighbors u v)).edgeSet := (rfl)

/-- For representatives `u, v : V`, `quotientCommonEdgeCount G ⟦u⟧ ⟦v⟧` equals the number of
edges in the subgraph induced by `T = (N_G(u) \ {v}) ∩ (N_G(v) \ {u})`. -/
theorem quotientCommonEdgeCount_mk_eq_induce_T (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] (u v : V) :
    let T := (G.neighborFinset u \ {v}) ∩ (G.neighborFinset v \ {u})
    quotientCommonEdgeCount G ⟦u⟧ ⟦v⟧ = #(G.induce (T : Set V)).edgeFinset := by
  intro T
  have hT : (T : Set V) = G.commonNeighbors u v := by
    ext z
    simp only [T, Finset.coe_inter, Finset.coe_sdiff, Finset.coe_singleton, Set.mem_inter_iff,
      Set.mem_sdiff, Set.mem_singleton_iff, mem_coe, mem_neighborFinset, commonNeighbors,
      mem_neighborSet]
    exact ⟨fun ⟨⟨huz, _⟩, ⟨hvz, _⟩⟩ ↦ ⟨huz, hvz⟩,
      fun ⟨huz, hvz⟩ ↦ ⟨⟨huz, hvz.ne'⟩, ⟨hvz, huz.ne'⟩⟩⟩
  rw [quotientCommonEdgeCount_mk, ← SimpleGraph.card_edgeSet]
  have hcard : Nat.card (G.induce (G.commonNeighbors u v)).edgeSet =
      Nat.card (G.induce (T : Set V)).edgeSet := by rw [hT]
  rw [hcard, Nat.card_eq_fintype_card]

/-- Symmetry of `quotientCommonEdgeCount`. -/
theorem quotientCommonEdgeCount_symm (G : SimpleGraph V) (X Y : FalseTwinClass G) :
    quotientCommonEdgeCount G X Y = quotientCommonEdgeCount G Y X := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep X
  obtain ⟨v, rfl⟩ := Quotient.exists_rep Y
  rw [quotientCommonEdgeCount_mk, quotientCommonEdgeCount_mk, commonNeighbors_symm]

/-- An adjacent pair of common neighbors of representatives `u ∈ X, v ∈ Y` witnesses
`0 < quotientCommonEdgeCount G X Y`. -/
theorem quotientCommonEdgeCount_pos_of_adj {G : SimpleGraph V} [Finite V]
    {u v a b : V} (ha : a ∈ G.commonNeighbors u v) (hb : b ∈ G.commonNeighbors u v)
    (hab : G.Adj a b) :
    0 < quotientCommonEdgeCount G ⟦u⟧ ⟦v⟧ := by
  rw [quotientCommonEdgeCount_mk, Nat.card_pos_iff]
  exact ⟨⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab⟩⟩, inferInstance⟩

/-- For an edge `XY` in `quotientGraph G`, the weights of neighbors of `X` other than `Y` plus
`w(Y)` equal `Δ`. -/
theorem sum_neighborFinset_sdiff_classWeight_eq {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ)
    {X Y : FalseTwinClass G} (hXY : (quotientGraph G).Adj X Y) :
    ∑ P ∈ (quotientGraph G).neighborFinset X \ {Y}, classWeight G P + classWeight G Y = Δ := by
  rw [← Finset.sum_singleton (f := classWeight G) Y,
    Finset.sum_sdiff (Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr hXY)),
    sum_neighborFinset_classWeight_eq hreg X]

/-- Quotient deficit formula: for every edge `XY` in `quotientGraph G`,
`quotientDeficit G Δ X Y = ∑ P ∈ N_Q(X) \ {Y}, classWeight G P * quotientEta G P Y +
quotientCommonEdgeCount G X Y`. -/
theorem lem_quotient_formula {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ)
    {X Y : FalseTwinClass G} (hXY : (quotientGraph G).Adj X Y) :
    quotientDeficit G Δ X Y =
      ∑ P ∈ (quotientGraph G).neighborFinset X \ {Y}, classWeight G P * quotientEta G P Y +
        quotientCommonEdgeCount G X Y := by
  classical
  obtain ⟨u, rfl⟩ := Quotient.exists_rep X
  obtain ⟨v, rfl⟩ := Quotient.exists_rep Y
  have hloc := lem_local_identity G hreg (quotientGraph_adj_mk.mp hXY)
  rw [quotientDeficit_mk, hloc, ← quotientCommonEdgeCount_mk_eq_induce_T G u v]
  congr 1
  let A := G.neighborFinset u \ {v}
  have hmaps : ∀ x ∈ A, (⟦x⟧ : FalseTwinClass G) ∈ (quotientGraph G).neighborFinset ⟦u⟧ :=
    fun x hx ↦ (mem_neighborFinset _ _ _).mpr
      (quotientGraph_adj_mk.mpr ((mem_neighborFinset G u x).mp (Finset.mem_sdiff.mp hx).1))
  have hcongr : ∑ x ∈ A, (G.neighborFinset x \ G.neighborFinset v).card =
      ∑ x ∈ A, quotientEta G ⟦x⟧ ⟦v⟧ :=
    Finset.sum_congr rfl fun x _ ↦ card_sdiff_neighborFinset_eq_quotientEta x v
  rw [hcongr, ← Finset.sum_fiberwise_of_maps_to hmaps (fun x ↦ quotientEta G ⟦x⟧ ⟦v⟧)]
  have hv_mem : (⟦v⟧ : FalseTwinClass G) ∈ (quotientGraph G).neighborFinset ⟦u⟧ :=
    (mem_neighborFinset _ _ _).mpr hXY
  have hzero : ∑ x ∈ A with (⟦x⟧ : FalseTwinClass G) = ⟦v⟧, quotientEta G ⟦x⟧ ⟦v⟧ = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, quotientEta_self]
  rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hv_mem)
    (f := fun P ↦ ∑ x ∈ A with (⟦x⟧ : FalseTwinClass G) = P, quotientEta G ⟦x⟧ ⟦v⟧),
    Finset.sum_singleton, hzero, add_zero]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  obtain ⟨hPu, hPv⟩ := Finset.mem_sdiff.mp hP
  have hfib_eq : (A.filter fun x ↦ (⟦x⟧ : FalseTwinClass G) = P) =
      Finset.univ.filter fun x : V ↦ (⟦x⟧ : FalseTwinClass G) = P := by
    ext x
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨⟨quotientGraph_adj_mk.mp
      (hx.symm ▸ (mem_neighborFinset _ _ _).mp hPu),
      fun hxv ↦ Finset.notMem_singleton.mp hPv ((hxv ▸ hx).symm)⟩, hx⟩⟩
  have hterm : ∑ x ∈ A with (⟦x⟧ : FalseTwinClass G) = P, quotientEta G ⟦x⟧ ⟦v⟧ =
      ∑ _x ∈ A.filter (fun x ↦ (⟦x⟧ : FalseTwinClass G) = P), quotientEta G P ⟦v⟧ :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hterm, hfib_eq, Finset.sum_const, smul_eq_mul, ← classWeight_def G P]

/-- The quotient remainder `R(X, Y) = ∑ P ∈ N_Q(X) \ {Y}, w(P) * (η(P, Y) - 1) + e_G(T_{XY})`
for an ordered pair `(X, Y)` of adjacent vertices in `quotientGraph G`. -/
noncomputable def quotientRemainder (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X Y : FalseTwinClass G) : ℕ :=
  ∑ P ∈ (quotientGraph G).neighborFinset X \ {Y}, classWeight G P * (quotientEta G P Y - 1) +
    quotientCommonEdgeCount G X Y

/-- Definitional expansion of `quotientRemainder`. -/
theorem quotientRemainder_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X Y : FalseTwinClass G) :
    quotientRemainder G X Y =
      ∑ P ∈ (quotientGraph G).neighborFinset X \ {Y},
        classWeight G P * (quotientEta G P Y - 1) + quotientCommonEdgeCount G X Y := (rfl)

/-- Remainder decomposition `D(X, Y) = Δ - w(Y) + R(X, Y)` for every edge `XY` in
`quotientGraph G`. -/
theorem R_formula {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ)
    {X Y : FalseTwinClass G} (hXY : (quotientGraph G).Adj X Y) :
    quotientDeficit G Δ X Y = Δ - classWeight G Y + quotientRemainder G X Y := by
  classical
  rw [lem_quotient_formula hreg hXY, quotientRemainder_def]
  have hdeg := sum_neighborFinset_sdiff_classWeight_eq hreg hXY
  have hterm : ∑ P ∈ (quotientGraph G).neighborFinset X \ {Y}, classWeight G P * quotientEta G P Y =
      ∑ P ∈ (quotientGraph G).neighborFinset X \ {Y}, classWeight G P +
        ∑ P ∈ (quotientGraph G).neighborFinset X \ {Y},
          classWeight G P * (quotientEta G P Y - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have h1 : 1 ≤ quotientEta G P Y :=
      one_le_quotientEta hreg (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hP).2)
    calc classWeight G P * quotientEta G P Y
        = classWeight G P * (1 + (quotientEta G P Y - 1)) := by congr 1; omega
      _ = classWeight G P + classWeight G P * (quotientEta G P Y - 1) := by rw [mul_add, mul_one]
  omega

/-- Basic lower bounds on `quotientDeficit G Δ X Y`: for any adjacent quotient classes `X, Y`,
`Δ - w(Y) ≤ D(X, Y)` and `Δ - w(X) ≤ D(X, Y)`. -/
theorem basic_D_bound {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ)
    {X Y : FalseTwinClass G} (hXY : (quotientGraph G).Adj X Y) :
    Δ - classWeight G Y ≤ quotientDeficit G Δ X Y ∧
      Δ - classWeight G X ≤ quotientDeficit G Δ X Y := by
  have h₁ := R_formula hreg hXY
  have h₂ := R_formula hreg hXY.symm
  rw [← quotientDeficit_symm G Δ X Y] at h₂
  omega

/-- Comparing `R(X, Y)` and `R(Y, X)` yields `R(X, Y) + w(X) = R(Y, X) + w(Y)`. -/
theorem quotientRemainder_add_symm {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ)
    {X Y : FalseTwinClass G} (hXY : (quotientGraph G).Adj X Y) :
    quotientRemainder G X Y + classWeight G X = quotientRemainder G Y X + classWeight G Y := by
  have h₁ := R_formula hreg hXY
  have h₂ := R_formula hreg hXY.symm
  rw [← quotientDeficit_symm G Δ X Y] at h₂
  have hwY := sum_neighborFinset_sdiff_classWeight_eq hreg hXY
  have hwX := sum_neighborFinset_sdiff_classWeight_eq hreg hXY.symm
  omega

/-- Characterization of `quotientRemainder G X Y = 0` on a quotient edge `XY`. -/
theorem quotientRemainder_eq_zero_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) (X Y : FalseTwinClass G) :
    quotientRemainder G X Y = 0 ↔
      quotientCommonEdgeCount G X Y = 0 ∧
        ∀ P ∈ (quotientGraph G).neighborFinset X \ {Y}, quotientEta G P Y = 1 := by
  rw [quotientRemainder_def]
  refine ⟨fun hzero ↦ ?_, fun ⟨hce0, heta⟩ ↦ ?_⟩
  · have hsum0 : ∑ P ∈ (quotientGraph G).neighborFinset X \ {Y},
        classWeight G P * (quotientEta G P Y - 1) = 0 := by omega
    refine ⟨by omega, fun P hP ↦ ?_⟩
    have hprod0 := (Finset.sum_eq_zero_iff.mp hsum0) P hP
    have hwpos := classWeight_pos G P
    have heta1 := one_le_quotientEta hreg (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hP).2)
    rcases Nat.mul_eq_zero.mp hprod0 with h | h <;> omega
  · have hsum0 : ∑ P ∈ (quotientGraph G).neighborFinset X \ {Y},
        classWeight G P * (quotientEta G P Y - 1) = 0 :=
      Finset.sum_eq_zero fun P hP ↦ by rw [heta P hP]; simp
    rw [hsum0, hce0]

end QuotientInvariants

end Papers.arxiv_2609_02845
