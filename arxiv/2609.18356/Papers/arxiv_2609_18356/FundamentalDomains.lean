module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Arz, "Pathology-Free Real-Space
   Renormalization Group Theory on an Inverse Limit Space", arXiv:2609.18356 (v1),
   https://arxiv.org/abs/2609.18356. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_18356.GraphCoverings

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fundamental Domains, Covering Degree, and Line-to-Cycle Example

This module formalizes Definition 1.3, Example 1.4 (`Ex1`), Proposition 1.5, and the existence of
fundamental domain partitions in Section 1.1 of Fabio Arz,
*Pathology-Free Real-Space Renormalization Group Theory on an Inverse Limit Space*
(`arXiv:2609.18356v1`).

## Main declarations

* `Papers.arxiv_2609_18356.FundamentalDomain` & `FundamentalDomainPartition`: connected subgraphs
  mapping bijectively onto `V(B)` and partitions of `G` into `b` vertex-disjoint fundamental
  domains (`Definition 1.3`, `Section 1.1`).
* `Papers.arxiv_2609_18356.proposition_1_5` & `card_vertexSet_eq_mul_of_covering`: every graph
  covering `π : G → B` between finite multigraphs with `B` connected has constant fiber cardinality
  `b ≥ 1`, so `|V(G)| = b |V(B)|` (`Proposition 1.5`).
* `Papers.arxiv_2609_18356.exists_fundamentalDomainPartition`: every degree-`b` covering of a
  finite connected multigraph admits a partition into `b` pairwise vertex-disjoint fundamental
  domains (`Section 1.1`, lines 270–275).
* `Papers.arxiv_2609_18356.example_1_4`: concrete covering `ℤ → ℤ/4ℤ` with fundamental domain
  `{0, 1, 2, 3}` and exact deck transformation set `4ℤ` (`Example 1.4` / `Ex1`).

## Source correspondence

* Section 1.1 (Definition 1.3, Example 1.4, Proposition 1.5, and fundamental domain partitions) in
  `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18356

open Set Function
open scoped Graph

section FundamentalDomains

universe u₁ v₁ u₂ v₂

/-- A fundamental domain `Q ≤ G` of a covering `π : G → B` (`Definition 1.3`): a connected
subgraph of `G` whose vertex set maps bijectively onto `V(B)` under `π_V`. -/
structure FundamentalDomain {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} (π : GraphHom G B) (Q : Graph α₁ β₁) : Prop where
  /-- `Q` is a subgraph of `G`. -/
  le : Q ≤ G
  /-- `Q` is connected. -/
  connected : Q.Connected
  /-- `π_V` restricts to a bijection `V(Q) → V(B)`. -/
  bijective_vertex :
    Bijective (fun x : V(Q) ↦ π.toVertex ⟨x.1, le.vertexSet_mono x.2⟩)

/-- Canonical vertex equivalence `V(Q) ≃ V(B)` induced by a fundamental domain `Q` of `π`. -/
noncomputable def FundamentalDomain.vertexEquiv {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂} {G : Graph α₁ β₁} {B : Graph α₂ β₂}
    {π : GraphHom G B} {Q : Graph α₁ β₁} (hQ : FundamentalDomain π Q) : V(Q) ≃ V(B) :=
  Equiv.ofBijective (fun x : V(Q) ↦ π.toVertex ⟨x.1, hQ.le.vertexSet_mono x.2⟩)
    hQ.bijective_vertex

@[simp]
theorem FundamentalDomain.vertexEquiv_apply {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂} {G : Graph α₁ β₁} {B : Graph α₂ β₂}
    {π : GraphHom G B} {Q : Graph α₁ β₁} (hQ : FundamentalDomain π Q) (x : V(Q)) :
    hQ.vertexEquiv x = π.toVertex ⟨x.1, hQ.le.vertexSet_mono x.2⟩ := by
  simp [FundamentalDomain.vertexEquiv]

@[simp]
theorem FundamentalDomain.toVertex_vertexEquiv_symm {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂} {G : Graph α₁ β₁} {B : Graph α₂ β₂}
    {π : GraphHom G B} {Q : Graph α₁ β₁} (hQ : FundamentalDomain π Q) (y : V(B)) :
    π.toVertex ⟨(hQ.vertexEquiv.symm y).1, hQ.le.vertexSet_mono (hQ.vertexEquiv.symm y).2⟩ = y := by
  have h := hQ.vertexEquiv.apply_symm_apply y
  rwa [FundamentalDomain.vertexEquiv_apply] at h

/-- A partition of `G` into `b` pairwise vertex-disjoint fundamental domains `Q_0, ..., Q_{b-1}`
covering `V(G)` (`Section 1.1`). -/
structure FundamentalDomainPartition {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} (π : GraphHom G B) (b : ℕ)
    (Q : Fin b → Graph α₁ β₁) : Prop where
  /-- Each piece is a fundamental domain. -/
  isFundamentalDomain : ∀ i : Fin b, FundamentalDomain π (Q i)
  /-- The vertex sets cover `V(G)`. -/
  iUnion_vertexSet : (⋃ i : Fin b, V(Q i)) = V(G)
  /-- Distinct fundamental domains are vertex-disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint V(Q i) V(Q j)

/-- Canonical decomposition `Fin b × V(B) ≃ V(G)` associated to a fundamental domain partition
`Q_0, ..., Q_{b-1}` of `π : G → B`. -/
noncomputable def FundamentalDomainPartition.pieceVertexEquiv
    {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} {b : ℕ}
    {Q : Fin b → Graph α₁ β₁} (hQ : FundamentalDomainPartition π b Q) :
    Fin b × V(B) ≃ V(G) :=
  Equiv.ofBijective
    (fun ⟨i, y⟩ ↦
      let u := (hQ.isFundamentalDomain i).vertexEquiv.symm y
      ⟨u.1, (hQ.isFundamentalDomain i).le.vertexSet_mono u.2⟩)
    (by
      refine ⟨?_, ?_⟩
      · rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ h
        have hval : ((hQ.isFundamentalDomain i₁).vertexEquiv.symm y₁).1 =
            ((hQ.isFundamentalDomain i₂).vertexEquiv.symm y₂).1 := congrArg Subtype.val h
        have hi : i₁ = i₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hQ.pairwise_disjoint hne)
            ((hQ.isFundamentalDomain i₁).vertexEquiv.symm y₁).2
            (hval ▸ ((hQ.isFundamentalDomain i₂).vertexEquiv.symm y₂).2)
        subst hi
        have hu : (hQ.isFundamentalDomain i₁).vertexEquiv.symm y₁ =
            (hQ.isFundamentalDomain i₁).vertexEquiv.symm y₂ := Subtype.ext hval
        exact Prod.ext rfl ((hQ.isFundamentalDomain i₁).vertexEquiv.symm.injective hu)
      · intro v
        have hv : v.1 ∈ ⋃ i : Fin b, V(Q i) := hQ.iUnion_vertexSet.symm ▸ v.2
        obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hv
        let u : V(Q i) := ⟨v.1, hvi⟩
        refine ⟨(i, (hQ.isFundamentalDomain i).vertexEquiv u), ?_⟩
        apply Subtype.ext
        have hsym := (hQ.isFundamentalDomain i).vertexEquiv.symm_apply_apply u
        exact congrArg (Subtype.val : V(Q i) → α₁) hsym)

@[simp]
theorem FundamentalDomainPartition.pieceVertexEquiv_apply
    {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} {b : ℕ}
    {Q : Fin b → Graph α₁ β₁} (hQ : FundamentalDomainPartition π b Q) (i : Fin b) (y : V(B)) :
    (hQ.pieceVertexEquiv (i, y)).1 = ((hQ.isFundamentalDomain i).vertexEquiv.symm y).1 := by
  simp [FundamentalDomainPartition.pieceVertexEquiv]

@[simp]
theorem FundamentalDomainPartition.toVertex_pieceVertexEquiv
    {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} {b : ℕ}
    {Q : Fin b → Graph α₁ β₁} (hQ : FundamentalDomainPartition π b Q) (i : Fin b) (y : V(B)) :
    π.toVertex (hQ.pieceVertexEquiv (i, y)) = y := by
  change π.toVertex ⟨((hQ.isFundamentalDomain i).vertexEquiv.symm y).1, _⟩ = y
  exact (hQ.isFundamentalDomain i).toVertex_vertexEquiv_symm y

/-! ### Proposition 1.5 and Existence of Fundamental Domain Partitions -/

section Proposition15

variable {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
variable {G : Graph α₁ β₁} {B : Graph α₂ β₂}

/-- Lift an edge `eB` linking `x ≠ y` in `B` along a covering `π : G → B` at any `u` over `x`
to an edge in `G` linking `u` to a vertex over `y`. -/
private noncomputable def liftEdgeToOther {π : GraphHom G B} (hπ : GraphCovering π)
    {x y : V(B)} {eB : β₂} (heB : B.IsLink eB x.1 y.1)
    (u : {u : V(G) // π.toVertex u = x}) :
    {p : E(G) × {v : V(G) // π.toVertex v = y} // G.IsLink p.1.1 u.1.1 p.2.1.1 ∧
      π.toEdge p.1 = ⟨eB, heB.edge_mem⟩} := by
  have hincB : eB ∈ B.incidenceSet (π.toVertex u.1).1 := by
    rw [Graph.mem_incidenceSet, u.2]
    exact heB.inc_left
  let pre := (hπ.edgeAtEquiv u.1).symm ⟨eB, hincB⟩
  have hincG : G.Inc pre.1 u.1.1 := pre.2
  let w : α₁ := hincG.other
  have hlinkG : G.IsLink pre.1 u.1.1 w := hincG.isLink_other
  have hπe : π.toEdge ⟨pre.1, hlinkG.edge_mem⟩ = ⟨eB, heB.edge_mem⟩ :=
    hπ.toEdge_edgeAtEquiv_symm u.1 ⟨eB, hincB⟩
  have hlinkB : B.IsLink eB x.1 (π.toVertex ⟨w, hlinkG.right_mem⟩).1 := by
    have hmap := π.map_isLink hlinkG
    rwa [hπe, u.2] at hmap
  have hwy : π.toVertex ⟨w, hlinkG.right_mem⟩ = y :=
    Subtype.ext (heB.right_unique hlinkB).symm
  exact ⟨(⟨pre.1, hlinkG.edge_mem⟩, ⟨⟨w, hlinkG.right_mem⟩, hwy⟩), hlinkG, hπe⟩

private lemma fiber_card_eq_of_isLink {π : GraphHom G B} (hπ : GraphCovering π)
    [Finite G.edgeSet] {x y : V(B)} {e₀ : β₂}
    (he₀ : B.IsLink e₀ x.1 y.1) :
    Nat.card {u : V(G) // π.toVertex u = x} = Nat.card {v : V(G) // π.toVertex v = y} := by
  by_cases hxy : x = y
  · subst hxy; rfl
  have _ : Finite E(B) := Finite.of_surjective π.toEdge hπ.surj_edge
  let F : Set E(B) := {e : E(B) | B.IsLink e.1 x.1 y.1}
  have hF_nonempty : F.Nonempty := ⟨⟨e₀, he₀.edge_mem⟩, he₀⟩
  let E_xy : Set E(G) := {e : E(G) | π.toEdge e ∈ F}
  let φ₁ : {u : V(G) // π.toVertex u = x} × F → E_xy := fun ⟨u, eB⟩ ↦
    let L := liftEdgeToOther hπ eB.2 u
    ⟨L.1.1, by
      change B.IsLink (π.toEdge L.1.1).1 x.1 y.1
      rw [L.2.2]
      exact eB.2⟩
  have hφ₁_bij : Bijective φ₁ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u₁, eB₁⟩ ⟨u₂, eB₂⟩ h
      have heG : (liftEdgeToOther hπ eB₁.2 u₁).1.1 = (liftEdgeToOther hπ eB₂.2 u₂).1.1 :=
        congrArg Subtype.val h
      have heB : eB₁ = eB₂ := by
        apply Subtype.ext
        have h1 := (liftEdgeToOther hπ eB₁.2 u₁).2.2
        have h2 := (liftEdgeToOther hπ eB₂.2 u₂).2.2
        calc eB₁.1 = π.toEdge (liftEdgeToOther hπ eB₁.2 u₁).1.1 := h1.symm
          _ = π.toEdge (liftEdgeToOther hπ eB₂.2 u₂).1.1 := by rw [heG]
          _ = eB₂.1 := h2
      subst heB
      have hu : u₁ = u₂ := by
        have hl₁ := (liftEdgeToOther hπ eB₁.2 u₁).2.1
        have hl₂ := (liftEdgeToOther hπ eB₁.2 u₂).2.1
        have heval : (liftEdgeToOther hπ eB₁.2 u₁).1.1.1 =
            (liftEdgeToOther hπ eB₁.2 u₂).1.1.1 := congrArg Subtype.val heG
        rw [← heval] at hl₂
        rcases hl₁.eq_and_eq_or_eq_and_eq hl₂ with ⟨hu12, _⟩ | ⟨hu1v, _⟩
        · exact Subtype.ext (Subtype.ext hu12)
        · exfalso
          have hv₂ := (liftEdgeToOther hπ eB₁.2 u₂).1.2.2
          have hx_eq_y : x = y := by
            calc x = π.toVertex u₁.1 := u₁.2.symm
              _ = π.toVertex (liftEdgeToOther hπ eB₁.2 u₂).1.2.1 := by
                  congr 1; exact Subtype.ext hu1v
              _ = y := hv₂
          exact hxy hx_eq_y
      subst hu; rfl
    · rintro ⟨e, heF⟩
      obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
      have hlinkB := π.map_isLink hab
      obtain ⟨u, hu, hlinkG⟩ : ∃ u : V(G), π.toVertex u = x ∧
          ∃ v : V(G), π.toVertex v = y ∧ G.IsLink e.1 u.1 v.1 := by
        rcases hlinkB.eq_and_eq_or_eq_and_eq heF with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨⟨a, hab.left_mem⟩, Subtype.ext ha, ⟨b, hab.right_mem⟩, Subtype.ext hb, hab⟩
        · exact ⟨⟨b, hab.right_mem⟩, Subtype.ext hb, ⟨a, hab.left_mem⟩, Subtype.ext ha, hab.symm⟩
      obtain ⟨v, _, hlinkuv⟩ := hlinkG
      refine ⟨(⟨u, hu⟩, ⟨π.toEdge e, heF⟩), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      have hL := (liftEdgeToOther hπ heF ⟨u, hu⟩).2
      have hinc₁ : G.Inc (liftEdgeToOther hπ heF ⟨u, hu⟩).1.1.1 u.1 := hL.1.inc_left
      have hinc₂ : G.Inc e.1 u.1 := hlinkuv.inc_left
      have hinj := (hπ.bijective_edgeAt u).1
      have heqAt : π.edgeAt u ⟨(liftEdgeToOther hπ heF ⟨u, hu⟩).1.1.1, hinc₁⟩ =
          π.edgeAt u ⟨e.1, hinc₂⟩ := by
        apply Subtype.ext
        change (π.toEdge (liftEdgeToOther hπ heF ⟨u, hu⟩).1.1 : β₂) = (π.toEdge e : β₂)
        exact congrArg Subtype.val hL.2
      exact congrArg (Subtype.val : G.incidenceSet u.1 → β₁) (hinj heqAt)
  let φ₂ : {v : V(G) // π.toVertex v = y} × F → E_xy := fun ⟨v, eB⟩ ↦
    let L := liftEdgeToOther hπ eB.2.symm v
    ⟨L.1.1, by
      change B.IsLink (π.toEdge L.1.1).1 x.1 y.1
      rw [L.2.2]
      exact eB.2⟩
  have hφ₂_bij : Bijective φ₂ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨v₁, eB₁⟩ ⟨v₂, eB₂⟩ h
      have heG : (liftEdgeToOther hπ eB₁.2.symm v₁).1.1 =
          (liftEdgeToOther hπ eB₂.2.symm v₂).1.1 := congrArg Subtype.val h
      have heB : eB₁ = eB₂ := by
        apply Subtype.ext
        have h1 := (liftEdgeToOther hπ eB₁.2.symm v₁).2.2
        have h2 := (liftEdgeToOther hπ eB₂.2.symm v₂).2.2
        calc eB₁.1 = π.toEdge (liftEdgeToOther hπ eB₁.2.symm v₁).1.1 := h1.symm
          _ = π.toEdge (liftEdgeToOther hπ eB₂.2.symm v₂).1.1 := by rw [heG]
          _ = eB₂.1 := h2
      subst heB
      have hv : v₁ = v₂ := by
        have hl₁ := (liftEdgeToOther hπ eB₁.2.symm v₁).2.1
        have hl₂ := (liftEdgeToOther hπ eB₁.2.symm v₂).2.1
        have heval : (liftEdgeToOther hπ eB₁.2.symm v₁).1.1.1 =
            (liftEdgeToOther hπ eB₁.2.symm v₂).1.1.1 := congrArg Subtype.val heG
        rw [← heval] at hl₂
        rcases hl₁.eq_and_eq_or_eq_and_eq hl₂ with ⟨hv12, _⟩ | ⟨hv1u, _⟩
        · exact Subtype.ext (Subtype.ext hv12)
        · exfalso
          have hu₂ := (liftEdgeToOther hπ eB₁.2.symm v₂).1.2.2
          have hy_eq_x : y = x := by
            calc y = π.toVertex v₁.1 := v₁.2.symm
              _ = π.toVertex (liftEdgeToOther hπ eB₁.2.symm v₂).1.2.1 := by
                  congr 1; exact Subtype.ext hv1u
              _ = x := hu₂
          exact hxy hy_eq_x.symm
      subst hv; rfl
    · rintro ⟨e, heF⟩
      obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
      have hlinkB := π.map_isLink hab
      obtain ⟨v, hv, hlinkG⟩ : ∃ v : V(G), π.toVertex v = y ∧
          ∃ u : V(G), π.toVertex u = x ∧ G.IsLink e.1 v.1 u.1 := by
        rcases hlinkB.eq_and_eq_or_eq_and_eq heF with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨⟨b, hab.right_mem⟩, Subtype.ext hb, ⟨a, hab.left_mem⟩, Subtype.ext ha, hab.symm⟩
        · exact ⟨⟨a, hab.left_mem⟩, Subtype.ext ha, ⟨b, hab.right_mem⟩, Subtype.ext hb, hab⟩
      obtain ⟨u, _, hlinkvu⟩ := hlinkG
      refine ⟨(⟨v, hv⟩, ⟨π.toEdge e, heF⟩), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      have hL := (liftEdgeToOther hπ heF.symm ⟨v, hv⟩).2
      have hinc₁ : G.Inc (liftEdgeToOther hπ heF.symm ⟨v, hv⟩).1.1.1 v.1 := hL.1.inc_left
      have hinc₂ : G.Inc e.1 v.1 := hlinkvu.inc_left
      have hinj := (hπ.bijective_edgeAt v).1
      have heqAt : π.edgeAt v ⟨(liftEdgeToOther hπ heF.symm ⟨v, hv⟩).1.1.1, hinc₁⟩ =
          π.edgeAt v ⟨e.1, hinc₂⟩ := by
        apply Subtype.ext
        change (π.toEdge (liftEdgeToOther hπ heF.symm ⟨v, hv⟩).1.1 : β₂) = (π.toEdge e : β₂)
        exact congrArg Subtype.val hL.2
      exact congrArg (Subtype.val : G.incidenceSet v.1 → β₁) (hinj heqAt)
  have hcard₁ : Nat.card ({u : V(G) // π.toVertex u = x} × F) = Nat.card E_xy :=
    Nat.card_congr (Equiv.ofBijective φ₁ hφ₁_bij)
  have hcard₂ : Nat.card ({v : V(G) // π.toVertex v = y} × F) = Nat.card E_xy :=
    Nat.card_congr (Equiv.ofBijective φ₂ hφ₂_bij)
  rw [Nat.card_prod] at hcard₁ hcard₂
  have hF_pos : 0 < Nat.card F := by
    have : Nonempty F := hF_nonempty.to_subtype
    exact Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hF_pos (hcard₁.trans hcard₂.symm)

/-- **Proposition 1.5**: Let `G, B` be finite multigraphs with `B` connected and `π : G → B` a
graph covering. Then there exists a constant degree `b ≥ 1` such that `|π_V⁻¹(x)| = b` for all
`x ∈ V(B)`. -/
theorem proposition_1_5 {π : GraphHom G B} (hπ : GraphCovering π) (hB : B.Connected)
    [Finite G.vertexSet] [Finite G.edgeSet] :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ x : V(B), Nat.card {u : V(G) // π.toVertex u = x} = b := by
  obtain ⟨x₀, hx₀⟩ := hB.nonempty
  refine ⟨Nat.card {u : V(G) // π.toVertex u = ⟨x₀, hx₀⟩}, ?_, fun x ↦ ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hπ.surj_vertex ⟨x₀, hx₀⟩
    have : Nonempty {u : V(G) // π.toVertex u = ⟨x₀, hx₀⟩} := ⟨⟨u₀, hu₀⟩⟩
    exact Nat.card_pos
  · obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (hB.reachable hx₀ x.2)
    suffices hwalk : ∀ {a c : α₂} (ha : a ∈ V(B)) (hc : c ∈ V(B)) (q : B.Walk a c),
        Nat.card {u : V(G) // π.toVertex u = ⟨c, hc⟩} =
          Nat.card {u : V(G) // π.toVertex u = ⟨a, ha⟩} from
      hwalk hx₀ x.2 p
    intro a c ha hc q
    induction q with
    | nil => rfl
    | cons e h q ih =>
      exact (ih h.right_mem hc).trans (fiber_card_eq_of_isLink hπ h).symm

/-- Total vertex cardinality of a finite connected-base covering of degree `b`. -/
theorem card_vertexSet_eq_mul_of_covering {π : GraphHom G B}
    [Finite G.vertexSet] [Finite B.vertexSet] {b : ℕ}
    (hb : ∀ x : V(B), Nat.card {u : V(G) // π.toVertex u = x} = b) :
    Nat.card V(G) = b * Nat.card V(B) := by
  classical
  have _ : Fintype V(B) := Fintype.ofFinite V(B)
  have hequiv : V(G) ≃ Σ x : V(B), {u : V(G) // π.toVertex u = x} :=
    (Equiv.sigmaFiberEquiv π.toVertex).symm
  rw [Nat.card_congr hequiv, Nat.card_sigma]
  simp [hb, mul_comm]

/-- Attach a vertex `v` to an existing vertex `u ∈ V(Q)` along an edge `e₀` of `G`. -/
private def addLeafSubgraph (Q G : Graph α₁ β₁) (u v : α₁) (e₀ : β₁)
    (hQ : Q ≤ G) (hu : u ∈ V(Q)) (hlink : G.IsLink e₀ u v) : Graph α₁ β₁ where
  vertexSet := insert v V(Q)
  edgeSet := insert e₀ E(Q)
  IsLink e a c := Q.IsLink e a c ∨ (e = e₀ ∧ G.IsLink e₀ a c)
  isLink_symm e _ := ⟨fun a c h ↦ by
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨rfl, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink e a c a' c' h₁ h₂ := by
    have h₁G : G.IsLink e a c := h₁.elim (fun h ↦ h.mono hQ) (fun ⟨he, h⟩ ↦ he ▸ h)
    have h₂G : G.IsLink e a' c' := h₂.elim (fun h ↦ h.mono hQ) (fun ⟨he, h⟩ ↦ he ▸ h)
    exact G.eq_or_eq_of_isLink_of_isLink h₁G h₂G
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun he ↦ ?_, fun ⟨a, c, h⟩ ↦ ?_⟩
    · rcases Set.mem_insert_iff.mp he with rfl | heQ
      · exact ⟨u, v, Or.inr ⟨rfl, hlink⟩⟩
      · obtain ⟨a, c, hac⟩ := Graph.exists_isLink_of_mem_edgeSet heQ
        exact ⟨a, c, Or.inl hac⟩
    · rcases h with h | ⟨rfl, _⟩
      · exact Set.mem_insert_of_mem _ h.edge_mem
      · exact Set.mem_insert _ _
  left_mem_of_isLink {e a c} h := by
    rcases h with h | ⟨rfl, h⟩
    · exact Set.mem_insert_of_mem _ h.left_mem
    · rcases hlink.eq_and_eq_or_eq_and_eq h with ⟨hua, _⟩ | ⟨_, hva⟩
      · exact hua ▸ Set.mem_insert_of_mem _ hu
      · exact hva ▸ Set.mem_insert v V(Q)

private lemma addLeafSubgraph_le {Q : Graph α₁ β₁} {u v : α₁} {e₀ : β₁}
    (hQ : Q ≤ G) (hu : u ∈ V(Q)) (hlink : G.IsLink e₀ u v) :
    addLeafSubgraph Q G u v e₀ hQ hu hlink ≤ G := by
  refine ⟨?_, ?_⟩
  · rintro z (rfl | hz)
    · exact hlink.right_mem
    · exact hQ.vertexSet_mono hz
  · rintro e a c (h | ⟨rfl, h⟩)
    · exact h.mono hQ
    · exact h

private lemma addLeafSubgraph_connected {Q : Graph α₁ β₁} {u v : α₁} {e₀ : β₁}
    (hQ : Q ≤ G) (hconn : Q.Connected) (hu : u ∈ V(Q)) (hlink : G.IsLink e₀ u v) :
    (addLeafSubgraph Q G u v e₀ hQ hu hlink).Connected := by
  let Q' := addLeafSubgraph Q G u v e₀ hQ hu hlink
  have hQQ' : Q ≤ Q' := ⟨fun _ hz ↦ Set.mem_insert_of_mem _ hz, fun _ _ _ h ↦ Or.inl h⟩
  have hlinkQ' : Q'.IsLink e₀ u v := Or.inr ⟨rfl, hlink⟩
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨v, Set.mem_insert _ _⟩, ?_⟩
  have hru : ∀ z ∈ V(Q'), Q'.Reachable u z := by
    rintro z (rfl | hz)
    · exact hlinkQ'.reachable
    · exact (hconn.reachable hu hz).mono hQQ'
  intro a c ha hc
  exact (hru a ha).symm.trans (hru c hc)

private lemma exists_boundary_isLink_of_walk {S : Set α₂} {a c : α₂}
    (ha : a ∈ S) (hc : c ∉ S) (p : B.Walk a c) :
    ∃ x ∈ S, ∃ y ∈ V(B) \ S, ∃ e : β₂, B.IsLink e x y := by
  induction p with
  | nil => exact (hc ha).elim
  | @cons w₁ w₂ w₃ e h q ih =>
    by_cases hw₂ : w₂ ∈ S
    · exact ih hw₂ hc
    · exact ⟨w₁, ha, w₂, ⟨h.right_mem, hw₂⟩, e, h⟩

/-- Partial lift state used in the inductive proof of `exists_fundamentalDomainPartition`. -/
private structure PartialDomainLift (π : GraphHom G B) (b : ℕ) (S : Set α₂)
    (Q : Fin b → Graph α₁ β₁) : Prop where
  sub_base : S ⊆ V(B)
  nonempty_base : S.Nonempty
  le_graph : ∀ i : Fin b, Q i ≤ G
  connected_piece : ∀ i : Fin b, (Q i).Connected
  proj_mem : ∀ (i : Fin b) (u : V(Q i)),
    (π.toVertex ⟨u.1, (le_graph i).vertexSet_mono u.2⟩).1 ∈ S
  bij_proj : ∀ i : Fin b,
    Bijective (fun u : V(Q i) ↦
      (⟨(π.toVertex ⟨u.1, (le_graph i).vertexSet_mono u.2⟩).1, proj_mem i u⟩ : S))
  disjoint_pieces : Pairwise fun i j ↦ Disjoint V(Q i) V(Q j)

/-- **Existence of Fundamental Domain Partitions (`Section 1.1`, lines 270–275)**: every graph
covering `π : G → B` of degree `b` between finite multigraphs with `B` connected admits a
partition of `G` into `b` pairwise vertex-disjoint fundamental domains `Q_0, ..., Q_{b-1}`. -/
theorem exists_fundamentalDomainPartition {π : GraphHom G B} (hπ : GraphCovering π)
    (hB : B.Connected) [Finite G.vertexSet] [Finite B.vertexSet] {b : ℕ}
    (hb : ∀ x : V(B), Nat.card {u : V(G) // π.toVertex u = x} = b) :
    ∃ Q : Fin b → Graph α₁ β₁, FundamentalDomainPartition π b Q := by
  classical
  have hVB_fin : B.vertexSet.Finite := Set.toFinite V(B)
  have hVG_fin : G.vertexSet.Finite := Set.toFinite V(G)
  obtain ⟨x₀, hx₀⟩ := hB.nonempty
  have hN_pos : 1 ≤ B.vertexSet.ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos hVB_fin).mpr ⟨x₀, hx₀⟩)
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ B.vertexSet.ncard →
      ∃ (S : Set α₂) (Q : Fin b → Graph α₁ β₁), S.ncard = m ∧ PartialDomainLift π b S Q := by
    intro m hm1
    induction m with
    | zero => omega
    | succ m ih =>
      intro hmle
      by_cases hm0 : m = 0
      · subst hm0
        have _ : Fintype {u : V(G) // π.toVertex u = ⟨x₀, hx₀⟩} :=
          Fintype.ofFinite {u : V(G) // π.toVertex u = ⟨x₀, hx₀⟩}
        have hfib_card : Fintype.card {u : V(G) // π.toVertex u = ⟨x₀, hx₀⟩} =
            Fintype.card (Fin b) := by
          rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hb ⟨x₀, hx₀⟩]
        let e₀ : Fin b ≃ {u : V(G) // π.toVertex u = ⟨x₀, hx₀⟩} :=
          (Fintype.equivOfCardEq hfib_card).symm
        let Q₀ : Fin b → Graph α₁ β₁ := fun i ↦ Graph.noEdge {(e₀ i).1.1} β₁
        have hQ₀_le : ∀ i, Q₀ i ≤ G := fun i ↦ by
          refine ⟨?_, fun _ _ _ h ↦ False.elim h⟩
          rintro z rfl
          exact (e₀ i).1.2
        have hQ₀_inS : ∀ i (u : V(Q₀ i)),
            (π.toVertex ⟨u.1, (hQ₀_le i).vertexSet_mono u.2⟩).1 ∈ ({x₀} : Set α₂) := by
          intro i ⟨u, hu⟩
          have hu' : u = (e₀ i).1.1 := by simpa [Q₀] using hu
          subst hu'
          have hπu : π.toVertex (e₀ i).1 = ⟨x₀, hx₀⟩ := (e₀ i).2
          exact Set.mem_singleton_iff.mpr (congrArg Subtype.val hπu)
        refine ⟨{x₀}, Q₀, Set.ncard_singleton x₀,
          ⟨Set.singleton_subset_iff.mpr hx₀, Set.singleton_nonempty x₀, hQ₀_le, ?_, hQ₀_inS,
            ?_, ?_⟩⟩
        · intro i
          exact Graph.connected_of_vertexSet_eq_singleton (x := (e₀ i).1.1) (by simp [Q₀])
        · intro i
          refine ⟨?_, ?_⟩
          · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ _
            have h1 : u₁ = (e₀ i).1.1 := by simpa [Q₀] using hu₁
            have h2 : u₂ = (e₀ i).1.1 := by simpa [Q₀] using hu₂
            exact Subtype.ext (h1.trans h2.symm)
          · rintro ⟨s, hs⟩
            have hs' : s = x₀ := Set.mem_singleton_iff.mp hs
            subst hs'
            refine ⟨⟨(e₀ i).1.1, by simp [Q₀]⟩, ?_⟩
            apply Subtype.ext
            exact congrArg (Subtype.val : V(B) → α₂) (e₀ i).2
        · intro i j hij
          rw [Set.disjoint_iff]
          rintro z ⟨hzi, hzj⟩
          have h1 : z = (e₀ i).1.1 := by simpa [Q₀] using hzi
          have h2 : z = (e₀ j).1.1 := by simpa [Q₀] using hzj
          have heq : e₀ i = e₀ j := Subtype.ext (Subtype.ext (h1.symm.trans h2))
          exact hij (e₀.injective heq)
      · have hm1' : 1 ≤ m := by omega
        obtain ⟨S, Q, hScard, hP⟩ := ih hm1' (by omega)
        have hSB := hP.sub_base
        have hSne := hP.nonempty_base
        have hQ_le := hP.le_graph
        have hQ_conn := hP.connected_piece
        have hQ_inS := hP.proj_mem
        have hQ_bij := hP.bij_proj
        have hQ_disj := hP.disjoint_pieces
        have hSnotVB : ¬ V(B) ⊆ S := by
          intro hsub
          have hle := Set.ncard_le_ncard hsub (hVB_fin.subset hSB)
          omega
        obtain ⟨z, hzB, hzS⟩ := Set.not_subset.mp hSnotVB
        obtain ⟨s₀, hs₀⟩ := hSne
        obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (hB.reachable (hSB hs₀) hzB)
        obtain ⟨x, hxS, y, ⟨hyB, hyS⟩, eB, heB⟩ := exists_boundary_isLink_of_walk hs₀ hzS p
        let uOf : ∀ i : Fin b, V(Q i) := fun i ↦
          (Equiv.ofBijective _ (hQ_bij i)).symm ⟨x, hxS⟩
        have huOf_proj : ∀ i : Fin b,
            π.toVertex ⟨(uOf i).1, (hQ_le i).vertexSet_mono (uOf i).2⟩ = ⟨x, hSB hxS⟩ := by
          intro i
          apply Subtype.ext
          have h := (Equiv.ofBijective _ (hQ_bij i)).apply_symm_apply ⟨x, hxS⟩
          exact congrArg (Subtype.val : S → α₂) h
        let liftOf : ∀ i : Fin b,
            {p : E(G) × {v : V(G) // π.toVertex v = ⟨y, hyB⟩} //
              G.IsLink p.1.1 (uOf i).1 p.2.1.1 ∧
                π.toEdge p.1 = ⟨eB, heB.edge_mem⟩} := fun i ↦
          liftEdgeToOther hπ heB ⟨⟨(uOf i).1, (hQ_le i).vertexSet_mono (uOf i).2⟩, huOf_proj i⟩
        let vOf : Fin b → V(G) := fun i ↦ (liftOf i).1.2.1
        have hvOf_proj : ∀ i : Fin b, π.toVertex (vOf i) = ⟨y, hyB⟩ :=
          fun i ↦ (liftOf i).1.2.2
        have hvOf_not_mem : ∀ i j : Fin b, (vOf i).1 ∉ V(Q j) := by
          intro i j hmem
          have hproj_in_S := hQ_inS j ⟨(vOf i).1, hmem⟩
          have heq : (⟨(vOf i).1, (hQ_le j).vertexSet_mono hmem⟩ : V(G)) = vOf i := rfl
          rw [heq, hvOf_proj i] at hproj_in_S
          exact hyS hproj_in_S
        have hvOf_inj : Injective vOf := by
          intro i j hij
          have hl_i : G.IsLink (liftOf i).1.1.1 (uOf i).1 (vOf i).1 := (liftOf i).2.1
          have hl_j : G.IsLink (liftOf j).1.1.1 (uOf j).1 (vOf j).1 := (liftOf j).2.1
          have he_i := (liftOf i).2.2
          have he_j := (liftOf j).2.2
          have hinc_i : G.Inc (liftOf i).1.1.1 (vOf i).1 := hl_i.inc_right
          have hinc_j : G.Inc (liftOf j).1.1.1 (vOf i).1 := by
            have hv_val : (vOf i).1 = (vOf j).1 := congrArg Subtype.val hij
            rw [hv_val]; exact hl_j.inc_right
          have hinj := (hπ.bijective_edgeAt (vOf i)).1
          have heqAt : π.edgeAt (vOf i) ⟨(liftOf i).1.1.1, hinc_i⟩ =
              π.edgeAt (vOf i) ⟨(liftOf j).1.1.1, hinc_j⟩ := by
            apply Subtype.ext
            have h1 : (π.toEdge (liftOf i).1.1 : β₂) = eB := congrArg Subtype.val he_i
            have h2 : (π.toEdge (liftOf j).1.1 : β₂) = eB := congrArg Subtype.val he_j
            exact h1.trans h2.symm
          have he_eq : (liftOf i).1.1.1 = (liftOf j).1.1.1 :=
            congrArg (Subtype.val : G.incidenceSet (vOf i).1 → β₁) (hinj heqAt)
          have hv_val : (vOf i).1 = (vOf j).1 := congrArg Subtype.val hij
          rw [← he_eq, ← hv_val] at hl_j
          have hu_eq : (uOf i).1 = (uOf j).1 := hl_i.left_unique hl_j
          by_contra hne
          exact Set.disjoint_left.mp (hQ_disj hne) (uOf i).2 (hu_eq ▸ (uOf j).2)
        let S' : Set α₂ := insert y S
        let Q' : Fin b → Graph α₁ β₁ := fun i ↦
          addLeafSubgraph (Q i) G (uOf i).1 (vOf i).1 (liftOf i).1.1.1
            (hQ_le i) (uOf i).2 (liftOf i).2.1
        have hQ'_le : ∀ i, Q' i ≤ G := fun i ↦
          addLeafSubgraph_le (hQ_le i) (uOf i).2 (liftOf i).2.1
        have hS'B : S' ⊆ V(B) := Set.insert_subset hyB hSB
        have hS'card : S'.ncard = m + 1 :=
          Set.ncard_insert_of_notMem hyS (hVB_fin.subset hSB) ▸ by omega
        have hQ'_inS : ∀ i (u : V(Q' i)),
            (π.toVertex ⟨u.1, (hQ'_le i).vertexSet_mono u.2⟩).1 ∈ S' := by
          intro i ⟨u, hu⟩
          rcases Set.mem_insert_iff.mp hu with rfl | huQ
          · have hvy : (⟨(vOf i).1, (hQ'_le i).vertexSet_mono
                (Set.mem_insert (vOf i).1 V(Q i))⟩ : V(G)) = vOf i := Subtype.ext rfl
            rw [hvy, hvOf_proj i]
            exact Set.mem_insert y S
          · exact Set.mem_insert_of_mem y (hQ_inS i ⟨u, huQ⟩)
        refine ⟨S', Q', hS'card, ⟨hS'B, ⟨y, Set.mem_insert y S⟩, hQ'_le,
          fun i ↦ addLeafSubgraph_connected (hQ_le i) (hQ_conn i) (uOf i).2 (liftOf i).2.1,
          hQ'_inS, ?_, ?_⟩⟩
        · intro i
          refine ⟨?_, ?_⟩
          · rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hproj
            have hp : (π.toVertex ⟨w₁, (hQ'_le i).vertexSet_mono hw₁⟩).1 =
                (π.toVertex ⟨w₂, (hQ'_le i).vertexSet_mono hw₂⟩).1 :=
              congrArg (Subtype.val : S' → α₂) hproj
            rcases Set.mem_insert_iff.mp hw₁ with hw₁v | hw₁Q <;>
            rcases Set.mem_insert_iff.mp hw₂ with hw₂v | hw₂Q
            · exact Subtype.ext (hw₁v.trans hw₂v.symm)
            · exfalso
              subst hw₁v
              have h1 : (π.toVertex ⟨(vOf i).1, _⟩).1 = y :=
                congrArg (Subtype.val : V(B) → α₂) (hvOf_proj i)
              rw [h1] at hp
              exact hyS (hp ▸ hQ_inS i ⟨w₂, hw₂Q⟩)
            · exfalso
              subst hw₂v
              have h2 : (π.toVertex ⟨(vOf i).1, _⟩).1 = y :=
                congrArg (Subtype.val : V(B) → α₂) (hvOf_proj i)
              rw [h2] at hp
              exact hyS (hp.symm ▸ hQ_inS i ⟨w₁, hw₁Q⟩)
            · have hinjQ := (hQ_bij i).1
              have hsub : (⟨(π.toVertex ⟨w₁, (hQ_le i).vertexSet_mono hw₁Q⟩).1,
                  hQ_inS i ⟨w₁, hw₁Q⟩⟩ : S) =
                  ⟨(π.toVertex ⟨w₂, (hQ_le i).vertexSet_mono hw₂Q⟩).1,
                  hQ_inS i ⟨w₂, hw₂Q⟩⟩ := Subtype.ext hp
              have hweq : (⟨w₁, hw₁Q⟩ : V(Q i)) = ⟨w₂, hw₂Q⟩ := hinjQ hsub
              exact Subtype.ext (congrArg (Subtype.val : V(Q i) → α₁) hweq)
          · rintro ⟨s, hs⟩
            rcases Set.mem_insert_iff.mp hs with rfl | hsS
            · refine ⟨⟨(vOf i).1, Set.mem_insert _ _⟩, ?_⟩
              apply Subtype.ext
              exact congrArg (Subtype.val : V(B) → α₂) (hvOf_proj i)
            · obtain ⟨⟨w, hw⟩, hws⟩ := (hQ_bij i).2 ⟨s, hsS⟩
              refine ⟨⟨w, Set.mem_insert_of_mem _ hw⟩, ?_⟩
              apply Subtype.ext
              exact congrArg (Subtype.val : S → α₂) hws
        · intro i j hij
          rw [Set.disjoint_iff]
          rintro z ⟨hzi, hzj⟩
          rcases Set.mem_insert_iff.mp hzi with rfl | hziQ <;>
          rcases Set.mem_insert_iff.mp hzj with hzv | hzjQ
          · exact hij (hvOf_inj (Subtype.ext hzv))
          · exact hvOf_not_mem i j hzjQ
          · exact hvOf_not_mem j i (hzv ▸ hziQ)
          · exact Set.disjoint_left.mp (hQ_disj hij) hziQ hzjQ
  obtain ⟨S, Q, hScard, hP⟩ := hind B.vertexSet.ncard hN_pos le_rfl
  have hSVB : S = V(B) := Set.eq_of_subset_of_ncard_le hP.sub_base (by omega) hVB_fin
  subst hSVB
  have hFD : ∀ i : Fin b, FundamentalDomain π (Q i) := fun i ↦
    { le := hP.le_graph i
      connected := hP.connected_piece i
      bijective_vertex := hP.bij_proj i }
  refine ⟨Q, hFD, ?_, hP.disjoint_pieces⟩
  have hsubU : (⋃ i : Fin b, V(Q i)) ⊆ V(G) :=
    Set.iUnion_subset fun i ↦ (hP.le_graph i).vertexSet_mono
  apply Set.eq_of_subset_of_ncard_le hsubU _ hVG_fin
  have hQi_ncard : ∀ i : Fin b, (V(Q i)).ncard = B.vertexSet.ncard := by
    intro i
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective _ (hFD i).bijective_vertex)
  have hfin_i : ∀ i : Fin b, (V(Q i)).Finite :=
    fun i ↦ hVG_fin.subset (hP.le_graph i).vertexSet_mono
  rw [Set.ncard_iUnion_of_finite hfin_i hP.disjoint_pieces, finsum_eq_sum_of_fintype]
  simp_rw [hQi_ncard]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Nat.card_coe_set_eq V(G), ← Nat.card_coe_set_eq V(B), card_vertexSet_eq_mul_of_covering hb]

end Proposition15

/-! ### Example 1.4: The Line Graph `ℤ` Covering the 4-Cycle `ℤ/4ℤ` -/

section Example14

/-- The infinite path multigraph on `ℤ` with `V = E = ℤ` and `φ_G(n) = {n, n + 1}`
(`Example 1.4`). -/
def intLineGraph : Graph ℤ ℤ where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = e ∧ y = e + 1) ∨ (x = e + 1 ∧ y = e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by omega
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e, e + 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩

/-- The 4-cycle multigraph on `ZMod 4` with `V = E = ZMod 4` and `φ_B([n]) = {[n], [n + 1]}`
(`Example 1.4`). -/
def zmod4CycleGraph : Graph (ZMod 4) (ZMod 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = e ∧ y = e + 1) ∨ (x = e + 1 ∧ y = e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> simp_all
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e, e + 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩

/-- The covering homomorphism `π : ℤ → ZMod 4` reducing vertices and edges modulo `4`
(`Example 1.4`). -/
def intToZMod4CoveringHom : GraphHom intLineGraph zmod4CycleGraph where
  toVertex x := ⟨(x.1 : ZMod 4), trivial⟩
  toEdge e := ⟨(e.1 : ZMod 4), trivial⟩
  map_isLink {e x y} h := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨rfl, by push_cast; rfl⟩
    · right; exact ⟨by push_cast; rfl, rfl⟩

/-- The fundamental domain `Q ≤ intLineGraph` with `V(Q) = {0, 1, 2, 3}` and `E(Q) = {0, 1, 2}`
(`Example 1.4`). -/
def intLineFundamentalSubgraph : Graph ℤ ℤ where
  vertexSet := {0, 1, 2, 3}
  edgeSet := {0, 1, 2}
  IsLink e x y := e ∈ ({0, 1, 2} : Set ℤ) ∧ intLineGraph.IsLink e x y
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, h.2.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    intLineGraph.eq_or_eq_of_isLink_of_isLink h₁.2 h₂.2
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun he ↦ ⟨e, e + 1, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  left_mem_of_isLink {e x y} h := by
    rcases h with ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢ <;> omega

/-- Translation by `4k` as an automorphism of `intLineGraph` (`Example 1.4`). -/
def intLineShiftIso (k : ℤ) : Graph.Iso intLineGraph intLineGraph where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨x.1 + 4 * k, trivial⟩
      invFun := fun x ↦ ⟨x.1 - 4 * k, trivial⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨e.1 + 4 * k, trivial⟩
      invFun := fun e ↦ ⟨e.1 - 4 * k, trivial⟩
      left_inv := fun e ↦ Subtype.ext (by simp)
      right_inv := fun e ↦ Subtype.ext (by simp) }
  map_isLink_iff e x y := by
    change ((x.1 + 4 * k = e.1 + 4 * k ∧ y.1 + 4 * k = e.1 + 4 * k + 1) ∨
        (x.1 + 4 * k = e.1 + 4 * k + 1 ∧ y.1 + 4 * k = e.1 + 4 * k)) ↔
      ((x.1 = e.1 ∧ y.1 = e.1 + 1) ∨ (x.1 = e.1 + 1 ∧ y.1 = e.1))
    omega

/-- **Example 1.4 (`Ex1`)**: `intToZMod4CoveringHom` is a graph covering,
`intLineFundamentalSubgraph` is a fundamental domain, and the set of deck transformations
`𝒟(π)` equals the set of `4ℤ`-translations `{intLineShiftIso k | k ∈ ℤ}`. -/
theorem example_1_4 :
    GraphCovering intToZMod4CoveringHom ∧
    FundamentalDomain intToZMod4CoveringHom intLineFundamentalSubgraph ∧
    deckTransformations intToZMod4CoveringHom = Set.range intLineShiftIso := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, _⟩
      refine ⟨⟨x.val, trivial⟩, Subtype.ext ?_⟩
      simp [intToZMod4CoveringHom]
    · rintro ⟨e, _⟩
      refine ⟨⟨e.val, trivial⟩, Subtype.ext ?_⟩
      simp [intToZMod4CoveringHom]
    · rintro ⟨x, hxV⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
        have heq : (e₁ : ZMod 4) = (e₂ : ZMod 4) :=
          congrArg (Subtype.val : zmod4CycleGraph.incidenceSet _ → ZMod 4) h
        apply Subtype.ext
        change e₁ = e₂
        rcases he₁ with ⟨y₁, ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩⟩ <;>
        rcases he₂ with ⟨y₂, ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩⟩
        · have hx1 : x = e₁ := h1a
          have hx2 : x = e₂ := h2a
          omega
        · exfalso
          have hx1 : x = e₁ := h1a
          have hx2 : x = e₂ + 1 := h2a
          have he21 : e₂ = e₁ - 1 := by omega
          have h10 : (1 : ZMod 4) = 0 := by
            have hcast : ((e₁ - e₂ : ℤ) : ZMod 4) = 0 := by push_cast; rw [heq]; ring
            have hdiff : e₁ - e₂ = 1 := by omega
            rwa [hdiff, Int.cast_one] at hcast
          exact absurd h10 (by decide)
        · exfalso
          have hx1 : x = e₁ + 1 := h1a
          have hx2 : x = e₂ := h2a
          have he21 : e₂ = e₁ + 1 := by omega
          have h10 : (1 : ZMod 4) = 0 := by
            have hcast : ((e₂ - e₁ : ℤ) : ZMod 4) = 0 := by push_cast; rw [heq]; ring
            have hdiff : e₂ - e₁ = 1 := by omega
            rwa [hdiff, Int.cast_one] at hcast
          exact absurd h10 (by decide)
        · have hx1 : x = e₁ + 1 := h1a
          have hx2 : x = e₂ + 1 := h2a
          omega
      · rintro ⟨eB, ⟨yB, hlink⟩⟩
        rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨⟨x, ⟨x + 1, Or.inl ⟨rfl, rfl⟩⟩⟩, Subtype.ext ?_⟩
          change (x : ZMod 4) = eB
          exact h1
        · refine ⟨⟨x - 1, ⟨x - 1, Or.inr ⟨by change x = x - 1 + 1; omega, rfl⟩⟩⟩, Subtype.ext ?_⟩
          change ((x - 1 : ℤ) : ZMod 4) = eB
          have h1' : (x : ZMod 4) = eB + 1 := h1
          push_cast
          exact sub_eq_of_eq_add h1'
  · refine ⟨⟨fun _ _ ↦ trivial, fun _ _ _ h ↦ h.2⟩, ?_, ?_⟩
    · rw [Graph.connected_iff_forall_reachable]
      have h0mem : (0 : ℤ) ∈ V(intLineFundamentalSubgraph) := by simp [intLineFundamentalSubgraph]
      have h1mem : (1 : ℤ) ∈ V(intLineFundamentalSubgraph) := by simp [intLineFundamentalSubgraph]
      have h2mem : (2 : ℤ) ∈ V(intLineFundamentalSubgraph) := by simp [intLineFundamentalSubgraph]
      have h3mem : (3 : ℤ) ∈ V(intLineFundamentalSubgraph) := by simp [intLineFundamentalSubgraph]
      have hl01 : intLineFundamentalSubgraph.IsLink 0 0 1 :=
        ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
      have hl12 : intLineFundamentalSubgraph.IsLink 1 1 2 :=
        ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
      have hl23 : intLineFundamentalSubgraph.IsLink 2 2 3 :=
        ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
      have hr0 : ∀ w ∈ V(intLineFundamentalSubgraph),
          intLineFundamentalSubgraph.Reachable 0 w := by
        intro w hw
        simp only [intLineFundamentalSubgraph, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact Graph.Reachable.refl h0mem
        · exact hl01.reachable
        · exact hl01.reachable.trans hl12.reachable
        · exact (hl01.reachable.trans hl12.reachable).trans hl23.reachable
      exact ⟨⟨0, h0mem⟩, fun u v hu hv ↦ (hr0 u hu).symm.trans (hr0 v hv)⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
        have hmod : (x : ZMod 4) = (y : ZMod 4) := congrArg Subtype.val h
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
        simp only [intLineFundamentalSubgraph, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        apply Subtype.ext
        rcases hx with rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl <;> omega
      · rintro ⟨z, _⟩
        have hzlt : z.val < 4 := ZMod.val_lt z
        have hmem : (z.val : ℤ) ∈ V(intLineFundamentalSubgraph) := by
          simp only [intLineFundamentalSubgraph, Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        refine ⟨⟨(z.val : ℤ), hmem⟩, Subtype.ext ?_⟩
        simp [intToZMod4CoveringHom]
  · ext h
    constructor
    · intro hh
      rw [mem_deckTransformations_iff] at hh
      let fv : ℤ → ℤ := fun n ↦ (h.vertexEquiv ⟨n, trivial⟩).1
      let fe : ℤ → ℤ := fun n ↦ (h.edgeEquiv ⟨n, trivial⟩).1
      have hmod_v : ∀ n : ℤ, (fv n : ZMod 4) = (n : ZMod 4) := by
        intro n
        have := congrArg (fun φ : GraphHom intLineGraph zmod4CycleGraph ↦
          (φ.toVertex ⟨n, trivial⟩).1) hh
        simpa [intToZMod4CoveringHom, fv] using this
      have hmod_e : ∀ n : ℤ, (fe n : ZMod 4) = (n : ZMod 4) := by
        intro n
        have := congrArg (fun φ : GraphHom intLineGraph zmod4CycleGraph ↦
          (φ.toEdge ⟨n, trivial⟩).1) hh
        simpa [intToZMod4CoveringHom, fe] using this
      have hstep : ∀ n : ℤ, fv n = fe n ∧ fv (n + 1) = fv n + 1 := by
        intro n
        have hlink : intLineGraph.IsLink n n (n + 1) := Or.inl ⟨rfl, rfl⟩
        have hmap := h.map_isLink hlink
        rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, by dsimp [fv, fe] at h1 h2 ⊢; omega⟩
        · exfalso
          have hcast : (fv n : ZMod 4) = (fe n : ZMod 4) + 1 := by
            have h1' : fv n = fe n + 1 := h1
            rw [h1']; push_cast; rfl
          rw [hmod_v n, hmod_e n] at hcast
          have h01 : (0 : ZMod 4) = 1 := by linear_combination hcast
          exact absurd h01 (by decide)
      have hfv_eq : ∀ n : ℤ, fv n = n + fv 0 := by
        intro n
        induction n using Int.induction_on with
        | zero => simp
        | succ m ih =>
          rw [(hstep m).2, ih]
          ring
        | pred m ih =>
          have hm := (hstep (-(m : ℤ) - 1)).2
          have hsimpl : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
          rw [hsimpl] at hm
          omega
      have hdvd : ((4 : ℕ) : ℤ) ∣ fv 0 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using hmod_v 0
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, ?_⟩
      ext ⟨n, _⟩
      · change ((intLineShiftIso k).vertexEquiv ⟨n, trivial⟩).1 = fv n
        simp [intLineShiftIso, hfv_eq n, hk]
      · change ((intLineShiftIso k).edgeEquiv ⟨n, trivial⟩).1 = fe n
        simp [intLineShiftIso, ← (hstep n).1, hfv_eq n, hk]
    · rintro ⟨k, rfl⟩
      rw [mem_deckTransformations_iff]
      have h4 : (4 : ZMod 4) = 0 := by decide
      ext ⟨n, _⟩ <;> simp [intToZMod4CoveringHom, intLineShiftIso, h4]

end Example14

end FundamentalDomains

end Papers.arxiv_2609_18356
