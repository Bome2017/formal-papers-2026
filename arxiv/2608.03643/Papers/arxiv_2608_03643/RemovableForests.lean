module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam D. W. Clay, Tibor Jordán, "Removable
   trees and matchings in $k$-connected and $k$-edge-connected graphs", arXiv:2608.03643v1,
   https://arxiv.org/abs/2608.03643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03643.RemovableTrees

/-!
# Section 3 (Part 2): Removable Forests with at Most Four Components (`arXiv:2608.03643v1`)

This module formalizes Section 3 (Part 2, lines 438–506) of Clay and Jordán,
*Removable trees and matchings in $k$-connected and $k$-edge-connected graphs*
(`arXiv:2608.03643v1`):

1. **Forest component decomposition, disjoint copy gluing, and bridge-edge addition**:
   splitting off a connected component `C` of an acyclic graph `F`, gluing copies on `C` and `Cᶜ`,
   and connecting two components of a forest by a bridge edge.
2. **Theorem 1.2 for $\omega \le 3$**:
   inductive proof for forests with $\omega \le 3$ connected components, including the reduction
   of isolated-vertex components and the bridge-edge reduction for $\omega = 3$.
3. **Theorem 1.2 for $\omega = 4$ and Conjecture 6.1 for
   $\omega \le 4$**:
   leaf removal $T - t$, greedy embedding rooted at $r'$, tight-case analysis via $F_k$ edge
   exchange (`IsMaximalForest.swap_edge` and Lemma 2.2), and verification of
   `RemovableForestVertexConjecture`, `RemovableForestEdgeConjecture`, and
   `RemovableForestConjecture` for $\omega \le 4$.
-/

public section

namespace Papers.arxiv_2608_03643

open Finset SimpleGraph

variable {V W : Type*}

/-! ### 1. Local Bi-Connectivity Certificates and Forest Decomposition Helpers -/

/-- A spanning subgraph `H ≤ G` is a **local `k`-bi-connectivity certificate** of `G` if it is
both a local `k`-connectivity certificate and a local `k`-edge-connectivity certificate of `G`
(Section 3, p. 8). -/
def IsLocalBiConnCert (G H : SimpleGraph V) (k : ℕ) : Prop :=
  IsLocalVertexConnCert G H k ∧ IsLocalEdgeConnCert G H k

@[simp]
theorem isLocalBiConnCert_iff {G H : SimpleGraph V} {k : ℕ} :
    IsLocalBiConnCert G H k ↔ IsLocalVertexConnCert G H k ∧ IsLocalEdgeConnCert G H k :=
  Iff.rfl

theorem IsLocalBiConnCert.refl (G : SimpleGraph V) (k : ℕ) :
    IsLocalBiConnCert G G k :=
  ⟨isLocalVertexConnCert_iff.mpr ⟨le_rfl, fun _ _ _ _ h ↦ h⟩,
   isLocalEdgeConnCert_iff.mpr ⟨le_rfl, fun _ _ _ _ h ↦ h⟩⟩

theorem IsLocalBiConnCert.le {G H : SimpleGraph V} {k : ℕ}
    (h : IsLocalBiConnCert G H k) : H ≤ G :=
  (isLocalVertexConnCert_iff.mp h.1).1

theorem IsLocalBiConnCert.trans {G H₁ H₂ : SimpleGraph V} {k : ℕ}
    (h₁ : IsLocalBiConnCert G H₁ k) (h₂ : IsLocalBiConnCert H₁ H₂ k) :
    IsLocalBiConnCert G H₂ k := by
  rcases isLocalVertexConnCert_iff.mp h₁.1 with ⟨h₁G, hv₁⟩
  rcases isLocalVertexConnCert_iff.mp h₂.1 with ⟨h₂₁, hv₂⟩
  rcases isLocalEdgeConnCert_iff.mp h₁.2 with ⟨_, he₁⟩
  rcases isLocalEdgeConnCert_iff.mp h₂.2 with ⟨_, he₂⟩
  exact ⟨isLocalVertexConnCert_iff.mpr ⟨h₂₁.trans h₁G, fun u v l hlk hG ↦
      hv₂ u v l hlk (hv₁ u v l hlk hG)⟩,
    isLocalEdgeConnCert_iff.mpr ⟨h₂₁.trans h₁G, fun u v l hlk hG ↦
      he₂ u v l hlk (he₁ u v l hlk hG)⟩⟩

theorem IsLocalBiConnCert.mono {G H₁ H₂ : SimpleGraph V} {k : ℕ}
    (h : IsLocalBiConnCert G H₁ k) (h₁₂ : H₁ ≤ H₂) (h₂G : H₂ ≤ G) :
    IsLocalBiConnCert G H₂ k :=
  ⟨h.1.mono h₁₂ h₂G, h.2.mono h₁₂ h₂G⟩

theorem IsLocalBiConnCert.isVertexConnected {G H : SimpleGraph V} {k : ℕ}
    (h : IsLocalBiConnCert G H k) (hG : G.IsVertexConnected k) :
    H.IsVertexConnected k :=
  h.1.isVertexConnected hG

theorem IsLocalBiConnCert.isEdgeConnected {G H : SimpleGraph V} {k : ℕ}
    (h : IsLocalBiConnCert G H k) (hG : G.IsEdgeConnected k) :
    H.IsEdgeConnected k :=
  h.2.isEdgeConnected hG

/-- Deleting edges whose endpoints all lie in `X : Finset V` leaves the degree of every vertex
`u ∉ X` unchanged. -/
theorem degree_deleteEdges_eq_of_notMem [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {E : Set (Sym2 V)}
    [DecidableRel (G.deleteEdges E).Adj] {X : Finset V}
    (hE : ∀ e ∈ E, ∀ z ∈ e, z ∈ X) {u : V} (hu : u ∉ X) :
    (G.deleteEdges E).degree u = G.degree u := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1; ext z
  simp only [mem_neighborFinset, deleteEdges_adj, and_iff_left_iff_imp]
  exact fun _ hmem ↦ hu (hE s(u, z) hmem u (Sym2.mem_mk_left u z))

/-- For any copy `f : H.Copy G`, every endpoint of every edge in `f.edgeSet` belongs to
`Finset.univ.image f`. -/
theorem mem_image_of_mem_copy_edgeSet [Fintype W] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : H.Copy G)
    {e : Sym2 V} (he : e ∈ f.edgeSet) {z : V} (hz : z ∈ e) :
    z ∈ Finset.univ.image f := by
  rcases he with ⟨e', _, rfl⟩
  rcases Sym2.mem_map.mp hz with ⟨w, _, rfl⟩
  exact mem_image_of_mem f (mem_univ w)

/-- For any copy `f : H.Copy G` with vertex image `X = Finset.univ.image f` and any `u ∉ X`,
`(G.deleteEdges f.edgeSet).degree u = G.degree u`. -/
theorem degree_deleteEdges_copy_eq_of_notMem [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : SimpleGraph W} (f : H.Copy G)
    [DecidableRel (G.deleteEdges f.edgeSet).Adj] {u : V}
    (hu : u ∉ Finset.univ.image f) :
    (G.deleteEdges f.edgeSet).degree u = G.degree u :=
  degree_deleteEdges_eq_of_notMem G (fun _ he _ hz ↦ mem_image_of_mem_copy_edgeSet f he hz) hu

/-- Suppose `W` is partitioned into `C : Finset W` and `Cᶜ` with no edges of `F` crossing between
`C` and `Cᶜ`. Given a copy `f₁ : (F.induce Cᶜ).Copy G` and a copy
`f₂ : (F.induce C).Copy (G.deleteEdges f₁.edgeSet)` avoiding `Finset.univ.image f₁`, they glue into
a copy `f : F.Copy G` such that `Finset.univ.image f = Finset.univ.image f₁ ∪ Finset.univ.image f₂`
and `G.deleteEdges f.edgeSet = (G.deleteEdges f₁.edgeSet).deleteEdges f₂.edgeSet`. -/
theorem glue_disjoint_induce_copies [Fintype W] [DecidableEq W] [DecidableEq V]
    {F : SimpleGraph W} {G : SimpleGraph V} {C : Finset W}
    (hcross : ∀ x ∈ C, ∀ y ∉ C, ¬ F.Adj x y)
    (f₁ : (F.induce ((Cᶜ : Finset W) : Set W)).Copy G)
    (f₂ : (F.induce (C : Set W)).Copy (G.deleteEdges f₁.edgeSet))
    (hdisj : ∀ x : ↥(C : Set W), f₂ x ∉ Finset.univ.image f₁) :
    ∃ f : F.Copy G,
      (∀ x : ↥((Cᶜ : Finset W) : Set W), f x.1 = f₁ x) ∧
      (∀ x : ↥(C : Set W), f x.1 = f₂ x) ∧
      Finset.univ.image f = Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∧
      G.deleteEdges f.edgeSet = (G.deleteEdges f₁.edgeSet).deleteEdges f₂.edgeSet := by
  let gFun : W → V := fun w ↦
    if hw : w ∈ C then f₂ ⟨w, hw⟩ else f₁ ⟨w, mem_compl.mpr hw⟩
  have hg_adj : ∀ {x y : W}, F.Adj x y → G.Adj (gFun x) (gFun y) := by
    intro x y hxy
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp only [gFun, hx, hy, ↓reduceDIte]
      exact (deleteEdges_le _ (f₂.toHom.map_rel
        (show (F.induce (C : Set W)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)))
    · exact absurd hxy (hcross x hx y hy)
    · exact absurd hxy.symm (hcross y hy x hx)
    · simp only [gFun, hx, hy, ↓reduceDIte]
      exact f₁.toHom.map_rel
        (show (F.induce ((Cᶜ : Finset W) : Set W)).Adj
          ⟨x, mem_compl.mpr hx⟩ ⟨y, mem_compl.mpr hy⟩ from hxy)
  have hg_inj : Function.Injective gFun := by
    intro x y hxy
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp only [gFun, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (f₂.injective hxy)
    · simp only [gFun, hx, hy, ↓reduceDIte] at hxy
      have hmem : f₁ ⟨y, mem_compl.mpr hy⟩ ∈ Finset.univ.image f₁ :=
        mem_image_of_mem f₁ (mem_univ (⟨y, mem_compl.mpr hy⟩ : ↥((Cᶜ : Finset W) : Set W)))
      exact absurd (hxy.symm ▸ hmem) (hdisj ⟨x, hx⟩)
    · simp only [gFun, hx, hy, ↓reduceDIte] at hxy
      have hmem : f₁ ⟨x, mem_compl.mpr hx⟩ ∈ Finset.univ.image f₁ :=
        mem_image_of_mem f₁ (mem_univ (⟨x, mem_compl.mpr hx⟩ : ↥((Cᶜ : Finset W) : Set W)))
      exact absurd (hxy ▸ hmem) (hdisj ⟨y, hy⟩)
    · simp only [gFun, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (f₁.injective hxy)
  let f : F.Copy G := ⟨⟨gFun, hg_adj⟩, hg_inj⟩
  have hf₁ : ∀ x : ↥((Cᶜ : Finset W) : Set W), f x.1 = f₁ x := fun x ↦ by
    have hx : x.1 ∉ C := mem_compl.mp x.2
    change gFun x.1 = f₁ x
    simp only [gFun, hx, ↓reduceDIte]
  have hf₂ : ∀ x : ↥(C : Set W), f x.1 = f₂ x := fun x ↦ by
    have hx : x.1 ∈ C := x.2
    change gFun x.1 = f₂ x
    simp only [gFun, hx, ↓reduceDIte]
  have himg : Finset.univ.image f = Finset.univ.image f₁ ∪ Finset.univ.image f₂ := by
    ext v
    simp only [mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      by_cases hw : w ∈ C
      · exact Or.inr ⟨⟨w, hw⟩, (hf₂ ⟨w, hw⟩).symm⟩
      · exact Or.inl ⟨⟨w, mem_compl.mpr hw⟩, (hf₁ ⟨w, mem_compl.mpr hw⟩).symm⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨x.1, hf₁ x⟩
      · exact ⟨x.1, hf₂ x⟩
  have hedge : f.edgeSet = f₁.edgeSet ∪ f₂.edgeSet := by
    ext e
    simp only [PaperLib.SimpleGraph.Copy.edgeSet_def, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.inductionOn with
      | _ x y =>
        change F.Adj x y at he'
        by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
        · right
          refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), he', ?_⟩
          change s(f₂ ⟨x, hx⟩, f₂ ⟨y, hy⟩) = s(f x, f y)
          rw [hf₂ ⟨x, hx⟩, hf₂ ⟨y, hy⟩]
        · exact absurd he' (hcross x hx y hy)
        · exact absurd he'.symm (hcross y hy x hx)
        · left
          refine ⟨s(⟨x, mem_compl.mpr hx⟩, ⟨y, mem_compl.mpr hy⟩), he', ?_⟩
          change s(f₁ ⟨x, mem_compl.mpr hx⟩, f₁ ⟨y, mem_compl.mpr hy⟩) = s(f x, f y)
          rw [hf₁ ⟨x, mem_compl.mpr hx⟩, hf₁ ⟨y, mem_compl.mpr hy⟩]
    · rintro (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩)
      · induction e₁ using Sym2.inductionOn with
        | _ x y =>
          refine ⟨s(x.1, y.1), he₁, ?_⟩
          change s(f x.1, f y.1) = s(f₁ x, f₁ y)
          rw [hf₁ x, hf₁ y]
      · induction e₂ using Sym2.inductionOn with
        | _ x y =>
          refine ⟨s(x.1, y.1), he₂, ?_⟩
          change s(f x.1, f y.1) = s(f₂ x, f₂ y)
          rw [hf₂ x, hf₂ y]
  refine ⟨f, hf₁, hf₂, himg, ?_⟩
  rw [hedge, deleteEdges_deleteEdges]

/-- For a connected component `c` of a finite acyclic graph `F`, let `C` be the vertex Finset of
`c`. Then:
1. `F.induce C` is a tree (`(F.induce C).IsTree`),
2. `F.induce Cᶜ` is acyclic (`(F.induce Cᶜ).IsAcyclic`),
3. no edge of `F` crosses between `C` and `Cᶜ`,
4. `#C + Fintype.card ↥(Cᶜ : Set W) = Fintype.card W`,
5. `Nat.card (F.induce Cᶜ).ConnectedComponent + 1 = Nat.card F.ConnectedComponent`. -/
theorem split_connectedComponent_of_isAcyclic [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} (hF : F.IsAcyclic) (c : F.ConnectedComponent) :
    ∃ C : Finset W,
      (∀ w : W, w ∈ C ↔ F.connectedComponentMk w = c) ∧
      (F.induce (C : Set W)).IsTree ∧
      (F.induce ((Cᶜ : Finset W) : Set W)).IsAcyclic ∧
      (∀ x ∈ C, ∀ y ∉ C, ¬ F.Adj x y) ∧
      #C + Fintype.card ↥((Cᶜ : Finset W) : Set W) = Fintype.card W ∧
      Nat.card (F.induce ((Cᶜ : Finset W) : Set W)).ConnectedComponent + 1 =
        Nat.card F.ConnectedComponent := by
  classical
  let C : Finset W := Finset.univ.filter fun w : W ↦ F.connectedComponentMk w = c
  have hmem_C : ∀ w : W, w ∈ C ↔ F.connectedComponentMk w = c := fun w ↦ by
    simp [C]
  have hcross : ∀ x ∈ C, ∀ y ∉ C, ¬ F.Adj x y := by
    intro x hx y hy hxy
    apply hy
    rw [hmem_C] at hx ⊢
    rw [← hx, ConnectedComponent.eq]
    exact hxy.symm.reachable
  have hTree_C : (F.induce (C : Set W)).IsTree := by
    obtain ⟨w₀, hw₀⟩ := c.exists_rep
    have hw₀C : w₀ ∈ C := (hmem_C w₀).mpr hw₀
    have : Nonempty ↥(C : Set W) := ⟨⟨w₀, hw₀C⟩⟩
    have hpre : (F.induce (C : Set W)).Preconnected := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have hreach : F.Reachable x y := ConnectedComponent.exact
        (((hmem_C x).mp hx).trans ((hmem_C y).mp hy).symm)
      obtain ⟨p⟩ := hreach
      have hp_mem : ∀ z ∈ p.support, z ∈ (C : Set W) := by
        intro z hz
        rw [mem_coe, hmem_C, ← (hmem_C x).mp hx, ConnectedComponent.eq]
        exact (p.takeUntil z hz).reachable.symm
      exact ⟨(p.induce (C : Set W) hp_mem).copy rfl rfl⟩
    exact ⟨⟨hpre⟩, hF.induce (C : Set W)⟩
  have hAcyc_compl : (F.induce ((Cᶜ : Finset W) : Set W)).IsAcyclic :=
    hF.induce ((Cᶜ : Finset W) : Set W)
  have hcard_verts : #C + Fintype.card ↥((Cᶜ : Finset W) : Set W) = Fintype.card W :=
    ((add_right_inj #C).mpr (Fintype.card_coe Cᶜ)).trans (card_add_card_compl C)
  have hcard_edges :
      (F.induce (C : Set W)).edgeSet.ncard +
        (F.induce ((Cᶜ : Finset W) : Set W)).edgeSet.ncard = F.edgeSet.ncard := by
    let φ₁ : Sym2 ↥(C : Set W) → Sym2 W := Sym2.map Subtype.val
    let φ₂ : Sym2 ↥((Cᶜ : Finset W) : Set W) → Sym2 W := Sym2.map Subtype.val
    have hinj₁ : Function.Injective φ₁ := Sym2.map.injective Subtype.val_injective
    have hinj₂ : Function.Injective φ₂ := Sym2.map.injective Subtype.val_injective
    have hunion : F.edgeSet =
        φ₁ '' (F.induce (C : Set W)).edgeSet ∪
          φ₂ '' (F.induce ((Cᶜ : Finset W) : Set W)).edgeSet := by
      ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [Set.mem_union, Set.mem_image, Sym2.exists, mem_edgeSet, φ₁, φ₂]
        constructor
        · intro hxy
          by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
          · exact Or.inl ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, rfl⟩
          · exact absurd hxy (hcross x hx y hy)
          · exact absurd hxy.symm (hcross y hy x hx)
          · exact Or.inr ⟨⟨x, mem_compl.mpr hx⟩, ⟨y, mem_compl.mpr hy⟩, hxy, rfl⟩
        · rintro (⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩)
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · exact hab.symm
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · exact hab.symm
    have hdisj : Disjoint (φ₁ '' (F.induce (C : Set W)).edgeSet)
        (φ₂ '' (F.induce ((Cᶜ : Finset W) : Set W)).edgeSet) := by
      rw [Set.disjoint_left]
      rintro _ ⟨e₁, _, rfl⟩ ⟨e₂, _, heq⟩
      induction e₁ using Sym2.inductionOn with
      | _ a b =>
        induction e₂ using Sym2.inductionOn with
        | _ x y =>
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (mem_compl.mp x.2) (h1 ▸ a.2)
          · exact (mem_compl.mp x.2) (h1 ▸ b.2)
    rw [hunion, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ hinj₁,
      Set.ncard_image_of_injective _ hinj₂]
  have hEuler_F := hF.ncard_edgeSet_add_card_connectedComponent
  have hEuler_C := hTree_C.ncard_edgeSet_add_one
  have hEuler_compl := hAcyc_compl.ncard_edgeSet_add_card_connectedComponent
  have hN_W : Nat.card W = Fintype.card W := Nat.card_eq_fintype_card
  have hN_C : Nat.card ↥(C : Set W) = #C := by simp
  have hN_compl : Nat.card ↥((Cᶜ : Finset W) : Set W) =
      Fintype.card ↥((Cᶜ : Finset W) : Set W) := Nat.card_eq_fintype_card
  refine ⟨C, hmem_C, hTree_C, hAcyc_compl, hcross, hcard_verts, ?_⟩
  omega

/-- Adding an edge `SimpleGraph.edge w₁ w₂` between two vertices `w₁, w₂` in different connected
components of a finite acyclic graph `F` produces an acyclic graph with one fewer connected
component. -/
theorem sup_edge_isAcyclic_and_card_connectedComponent [Finite W]
    {F : SimpleGraph W} (hF : F.IsAcyclic) {w₁ w₂ : W} (hnreach : ¬ F.Reachable w₁ w₂) :
    (F ⊔ SimpleGraph.edge w₁ w₂).IsAcyclic ∧
      Nat.card (F ⊔ SimpleGraph.edge w₁ w₂).ConnectedComponent + 1 =
        Nat.card F.ConnectedComponent := by
  have hAcyc : (F ⊔ SimpleGraph.edge w₁ w₂).IsAcyclic := hF.sup_edge_of_not_reachable hnreach
  refine ⟨hAcyc, ?_⟩
  have hne : w₁ ≠ w₂ := fun hEq ↦ hnreach (hEq ▸ Reachable.rfl)
  have hnot_adj : ¬ F.Adj w₁ w₂ := fun hadj ↦ hnreach hadj.reachable
  have hedge_set : (F ⊔ SimpleGraph.edge w₁ w₂).edgeSet = insert s(w₁, w₂) F.edgeSet := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [edgeSet_sup, Set.mem_union, mem_edgeSet, SimpleGraph.edge_adj,
        Set.mem_insert_iff, Sym2.eq_iff]
      constructor
      · rintro (hF_xy | ⟨hxy, _⟩)
        · exact Or.inr hF_xy
        · exact Or.inl hxy
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hF_xy)
        · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
        · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩
        · exact Or.inl hF_xy
  have hnotMem : s(w₁, w₂) ∉ F.edgeSet := hnot_adj
  have hncard : (F ⊔ SimpleGraph.edge w₁ w₂).edgeSet.ncard = F.edgeSet.ncard + 1 := by
    rw [hedge_set, Set.ncard_insert_of_notMem hnotMem]
  have hEuler₁ := hF.ncard_edgeSet_add_card_connectedComponent
  have hEuler₂ := hAcyc.ncard_edgeSet_add_card_connectedComponent
  omega

/-- Restricting a copy `f⁺ : (F ⊔ SimpleGraph.edge w₁ w₂).Copy G` (where `¬ F.Reachable w₁ w₂`) to
`F` yields a copy `f : F.Copy G` with the same vertex map such that `G.deleteEdges f⁺.edgeSet ≤
G.deleteEdges f.edgeSet` and `{f w₁, f w₂}` is a 2-clique in `G.deleteEdges f.edgeSet` contained
in `Finset.univ.image f`. -/
theorem restrict_copy_sup_edge [Fintype W] [DecidableEq V]
    {F : SimpleGraph W} {G : SimpleGraph V} {w₁ w₂ : W} (hnreach : ¬ F.Reachable w₁ w₂)
    (f_plus : (F ⊔ SimpleGraph.edge w₁ w₂).Copy G) :
    ∃ f : F.Copy G,
      (∀ w : W, f w = f_plus w) ∧
      Finset.univ.image f = Finset.univ.image f_plus ∧
      G.deleteEdges f_plus.edgeSet ≤ G.deleteEdges f.edgeSet ∧
      ({f w₁, f w₂} : Finset V) ⊆ Finset.univ.image f ∧
      (G.deleteEdges f.edgeSet).IsNClique 2 {f w₁, f w₂} := by
  have hne : w₁ ≠ w₂ := fun hEq ↦ hnreach (hEq ▸ Reachable.rfl)
  have hnot_adj : ¬ F.Adj w₁ w₂ := fun hadj ↦ hnreach hadj.reachable
  let f : F.Copy G :=
    ⟨⟨f_plus, fun h ↦ f_plus.toHom.map_rel (Or.inl h)⟩, f_plus.injective⟩
  have hsub_edge : f.edgeSet ⊆ f_plus.edgeSet :=
    Set.image_mono (edgeSet_mono le_sup_left)
  have hle_del : G.deleteEdges f_plus.edgeSet ≤ G.deleteEdges f.edgeSet :=
    deleteEdges_anti hsub_edge
  have hSX : ({f w₁, f w₂} : Finset V) ⊆ Finset.univ.image f := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz₂
    · exact mem_image_of_mem f (mem_univ w₁)
    · rw [mem_singleton.mp hz₂]
      exact mem_image_of_mem f (mem_univ w₂)
  have hadj_G : G.Adj (f w₁) (f w₂) :=
    f_plus.toHom.map_rel (Or.inr ((SimpleGraph.edge_adj w₁ w₂ w₁ w₂).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩))
  have hnot_in_f : s(f w₁, f w₂) ∉ f.edgeSet := by
    rw [PaperLib.SimpleGraph.Copy.mk_mem_edgeSet_iff]
    exact hnot_adj
  have hadj_del : (G.deleteEdges f.edgeSet).Adj (f w₁) (f w₂) :=
    deleteEdges_adj.mpr ⟨hadj_G, hnot_in_f⟩
  refine ⟨f, fun _ ↦ rfl, rfl, hle_del, hSX,
    ⟨by simpa using isClique_pair.mpr (fun _ ↦ hadj_del), card_pair hadj_del.ne⟩⟩

/-! ### 2. Theorem 1.2 for Forests with $\omega \le 3$ Connected Components -/

/-- Under `k + Fintype.card W - ω ≤ G.minDegree` and `ω ≤ k + 1` on a nonempty graph `G`, we have
`Fintype.card W ≤ Fintype.card V`. -/
theorem card_le_card_of_minDegree_bound [Fintype V] [Nonempty V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k ω : ℕ} (hω : ω ≤ k + 1)
    (hmin : k + Fintype.card W - ω ≤ G.minDegree) :
    Fintype.card W ≤ Fintype.card V := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hlt : G.minDegree < Fintype.card V :=
    (G.minDegree_le_degree u₀).trans_lt (G.degree_lt_card_verts u₀)
  omega

/-- **Isolated-component reduction**: if `c` is a connected component of `F` of size `#C = 1` and
`F.induce Cᶜ` admits a copy `f₁` in `G` with `IsLocalBiConnCert G (G.deleteEdges f₁.edgeSet) k`,
then `F` admits a copy `f` in `G` with `IsLocalBiConnCert G (G.deleteEdges f.edgeSet) k`
(Section 3, line 439, p. 7). -/
theorem exists_copy_forest_isLocalBiConnCert_of_isolated_comp [Fintype V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {F : SimpleGraph W} {k : ℕ}
    (hcard_le : Fintype.card W ≤ Fintype.card V)
    {C : Finset W} (hC_card : #C = 1) (hcross : ∀ x ∈ C, ∀ y ∉ C, ¬ F.Adj x y)
    (f₁ : (F.induce ((Cᶜ : Finset W) : Set W)).Copy G)
    (hcert₁ : IsLocalBiConnCert G (G.deleteEdges f₁.edgeSet) k) :
    ∃ f : F.Copy G, IsLocalBiConnCert G (G.deleteEdges f.edgeSet) k := by
  classical
  let X := Finset.univ.image f₁
  have hX_card : #X + 1 = Fintype.card W := by
    dsimp only [X]
    rw [card_image_of_injective _ (show Function.Injective ⇑f₁ from f₁.injective), card_univ]
    have hcompl : #C + Fintype.card ↥((Cᶜ : Finset W) : Set W) = Fintype.card W :=
      ((add_right_inj #C).mpr (Fintype.card_coe Cᶜ)).trans (card_add_card_compl C)
    omega
  have hX_ne : X ≠ Finset.univ := by
    intro hEq
    have := congrArg Finset.card hEq
    rw [card_univ] at this
    omega
  obtain ⟨v₀, hv₀⟩ := sdiff_nonempty.mpr fun h ↦
    hX_ne (eq_univ_iff_forall.mpr fun u ↦ h (mem_univ u))
  have hv₀_notX : v₀ ∉ X := (mem_sdiff.mp hv₀).2
  have hsub : Subsingleton ↥(C : Set W) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simpa using hC_card.le)
  let f₂ : (F.induce (C : Set W)).Copy (G.deleteEdges f₁.edgeSet) :=
    ⟨⟨fun _ ↦ v₀, fun {x y} hxy ↦ absurd (Subsingleton.elim x y) hxy.ne⟩,
      Function.injective_of_subsingleton _⟩
  have hf₂_edge : f₂.edgeSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.inductionOn with
    | _ x y => exact (F.induce (C : Set W)).loopless.irrefl x (Subsingleton.elim y x ▸ he)
  obtain ⟨f, _, _, _, hdel_eq⟩ :=
    glue_disjoint_induce_copies hcross f₁ f₂ (fun _ ↦ hv₀_notX)
  refine ⟨f, ?_⟩
  rw [hdel_eq, hf₂_edge, deleteEdges_empty]
  exact hcert₁

/-- **Case $\omega = 0$ of Theorem 1.2**: an empty forest embeds trivially into `G`. -/
theorem exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_zero [Finite W]
    (G : SimpleGraph V) (F : SimpleGraph W) (k : ℕ)
    (hω : Nat.card F.ConnectedComponent = 0) :
    ∃ f : F.Copy G, IsLocalBiConnCert G (G.deleteEdges f.edgeSet) k := by
  have : IsEmpty W := ⟨fun w ↦ by
    have hpos : 0 < Nat.card F.ConnectedComponent :=
      @Nat.card_pos _ ⟨F.connectedComponentMk w⟩ inferInstance
    omega⟩
  let f : F.Copy G :=
    ⟨⟨isEmptyElim, fun {x} ↦ isEmptyElim x⟩, fun x ↦ isEmptyElim x⟩
  have hf_edge : f.edgeSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨e, _, rfl⟩
    induction e using Sym2.inductionOn with
    | _ x _ => exact isEmptyElim x
  refine ⟨f, ?_⟩
  rw [hf_edge, deleteEdges_empty]
  exact IsLocalBiConnCert.refl G k

/-- **Case $\omega = 1$ of Theorem 1.2** (Section 3, line 444, p. 7): a 1-component forest is a
tree, so Theorem 3.2 applies directly. -/
theorem exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_one [Fintype V] [Nonempty V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W}
    (hF : F.IsAcyclic) {k : ℕ} (hω : Nat.card F.ConnectedComponent = 1)
    (hmin : k + Fintype.card W - 1 ≤ G.minDegree) :
    ∃ f : F.Copy G, IsLocalBiConnCert G (G.deleteEdges f.edgeSet) k := by
  have hTree : F.IsTree := ⟨SimpleGraph.card_connectedComponent_eq_one_iff.mp hω, hF⟩
  exact exists_copy_isLocalConnCert_deleteEdges hTree hmin

/-- **Case $\omega = 2$ of Theorem 1.2** (Section 3, lines 445–455, p. 7): for a 2-component forest
`F = T₁ ⊔ T₂` of order `m` with `1 ≤ k` and `k + m - 2 ≤ G.minDegree`, embed `T₁` via Theorem 3.2
(`X = ∅, q = 0`) and then `T₂` via Theorem 1.3 (`X = V(T₁'), q = 1`). -/
theorem exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_two [Fintype V] [Nonempty V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W}
    (hF : F.IsAcyclic) {k : ℕ} (hk : 1 ≤ k) (hω : Nat.card F.ConnectedComponent = 2)
    (hmin : k + Fintype.card W - 2 ≤ G.minDegree) :
    ∃ f : F.Copy G, IsLocalBiConnCert G (G.deleteEdges f.edgeSet) k := by
  classical
  have hcomp_ne : Nonempty F.ConnectedComponent :=
    ((Nat.card_pos_iff (α := F.ConnectedComponent)).mp (by omega)).1
  obtain ⟨c⟩ := hcomp_ne
  obtain ⟨C, _, hTree₂, hAcyc₁, hcross, hcard_verts, hcard_comp⟩ :=
    split_connectedComponent_of_isAcyclic hF c
  have hω₁ : Nat.card (F.induce ((Cᶜ : Finset W) : Set W)).ConnectedComponent = 1 := by omega
  have hTree₁ : (F.induce ((Cᶜ : Finset W) : Set W)).IsTree :=
    ⟨SimpleGraph.card_connectedComponent_eq_one_iff.mp hω₁, hAcyc₁⟩
  have := hTree₂.connected.nonempty
  have hC_pos : 1 ≤ #C := by simpa using (Fintype.card_pos : 1 ≤ Fintype.card ↥(C : Set W))
  have := hTree₁.connected.nonempty
  have hC_compl_pos : 1 ≤ Fintype.card ↥((Cᶜ : Finset W) : Set W) := Fintype.card_pos
  have hmin₁ : k + Fintype.card ↥((Cᶜ : Finset W) : Set W) - 1 ≤ G.minDegree := by omega
  obtain ⟨f₁, hcert₁⟩ :=
    exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_one hAcyc₁ hω₁ hmin₁
  let G₁ := G.deleteEdges f₁.edgeSet
  let X := Finset.univ.image f₁
  have hX_card : #X = Fintype.card ↥((Cᶜ : Finset W) : Set W) := by
    dsimp only [X]
    rw [card_image_of_injective _ (show Function.Injective ⇑f₁ from f₁.injective), card_univ]
  have hcard_le := card_le_card_of_minDegree_bound G (by omega : 2 ≤ k + 1) hmin
  have hX_ne : X ≠ Finset.univ := by
    intro hEq
    have := congrArg Finset.card hEq
    rw [card_univ] at this
    omega
  obtain ⟨x₀, hx₀⟩ : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨f₂, hf₂_notX, hcert₂_v, hcert₂_e⟩ :=
    exists_copy_avoiding_isLocalConnCert_deleteEdges (G := G₁) hTree₂ hX_ne
      (singleton_subset_iff.mpr hx₀) hk (isNClique_singleton.mpr rfl) (fun u hu ↦ by
        rw [degree_deleteEdges_copy_eq_of_notMem G f₁ hu]
        have hdu := hmin.trans (G.minDegree_le_degree u)
        have hC_eq : Fintype.card ↥(C : Set W) = #C := Fintype.card_coe C
        omega)
  obtain ⟨f, _, _, _, hdel_eq⟩ :=
    glue_disjoint_induce_copies hcross f₁ f₂ hf₂_notX
  refine ⟨f, ?_⟩
  rw [hdel_eq]
  exact hcert₁.trans ⟨hcert₂_v, hcert₂_e⟩

/-- If `Nat.card H.ConnectedComponent ≥ 2`, there exist two vertices `w₁, w₂` with
`¬ H.Reachable w₁ w₂`. -/
theorem exists_not_reachable_of_two_le_card_connectedComponent [Finite W]
    {H : SimpleGraph W} (h : 2 ≤ Nat.card H.ConnectedComponent) :
    ∃ w₁ w₂ : W, ¬ H.Reachable w₁ w₂ := by
  have : Nontrivial H.ConnectedComponent := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c₁, c₂, hne⟩ := exists_pair_ne H.ConnectedComponent
  obtain ⟨w₁, rfl⟩ := c₁.exists_rep
  obtain ⟨w₂, rfl⟩ := c₂.exists_rep
  exact ⟨w₁, w₂, fun hr ↦ hne (ConnectedComponent.eq.mpr hr)⟩

/-- **Case $\omega = 3$ of Theorem 1.2** (Section 3, lines 457–468, p. 7): for a 3-component forest
`F` of order `m` with `2 ≤ k` and `k + m - 3 ≤ G.minDegree`, either reduce an isolated vertex to
$\omega = 2$, or join `T₁` and `T₂` by a bridge edge `e`, embed `T₁₂` via Theorem 3.2, and embed
`T₃` in `G - E(T₁') - E(T₂')` via Theorem 1.3 with `q = 2` using the preserved edge `e'`. -/
theorem exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_three [Fintype V] [Nonempty V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W}
    (hF : F.IsAcyclic) {k : ℕ} (hk : 2 ≤ k) (hω : Nat.card F.ConnectedComponent = 3)
    (hmin : k + Fintype.card W - 3 ≤ G.minDegree) :
    ∃ f : F.Copy G, IsLocalBiConnCert G (G.deleteEdges f.edgeSet) k := by
  classical
  have hcard_le := card_le_card_of_minDegree_bound G (by omega : 3 ≤ k + 1) hmin
  by_cases hiso : ∃ c : F.ConnectedComponent,
      #(Finset.univ.filter fun w : W ↦ F.connectedComponentMk w = c) = 1
  · obtain ⟨c, hc_one⟩ := hiso
    obtain ⟨C, hmem_C, _, hAcyc₁, hcross, hcard_verts, hcard_comp⟩ :=
      split_connectedComponent_of_isAcyclic hF c
    have hC_eq : C = Finset.univ.filter fun w : W ↦ F.connectedComponentMk w = c := by
      ext w; simp [hmem_C]
    have hC_card : #C = 1 := hC_eq ▸ hc_one
    have hω₁ : Nat.card (F.induce ((Cᶜ : Finset W) : Set W)).ConnectedComponent = 2 := by omega
    have hmin₁ : k + Fintype.card ↥((Cᶜ : Finset W) : Set W) - 2 ≤ G.minDegree := by omega
    obtain ⟨f₁, hcert₁⟩ :=
      exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_two hAcyc₁ (by omega) hω₁ hmin₁
    exact exists_copy_forest_isLocalBiConnCert_of_isolated_comp hcard_le hC_card hcross f₁ hcert₁
  · push Not at hiso
    have hcomp_ne : Nonempty F.ConnectedComponent :=
      ((Nat.card_pos_iff (α := F.ConnectedComponent)).mp (by omega)).1
    obtain ⟨c⟩ := hcomp_ne
    obtain ⟨C, hmem_C, hTree₃, hAcyc₁₂, hcross, hcard_verts, hcard_comp⟩ :=
      split_connectedComponent_of_isAcyclic hF c
    have hC_eq : C = Finset.univ.filter fun w : W ↦ F.connectedComponentMk w = c := by
      ext w; simp [hmem_C]
    have := hTree₃.connected.nonempty
    have hC_pos : 1 ≤ #C := by simpa using (Fintype.card_pos : 1 ≤ Fintype.card ↥(C : Set W))
    have hC_ne_one : #C ≠ 1 := hC_eq ▸ hiso c
    have hC_ge_two : 2 ≤ #C := by omega
    have hω₁₂ : Nat.card (F.induce ((Cᶜ : Finset W) : Set W)).ConnectedComponent = 2 := by omega
    obtain ⟨w₁, w₂, hnreach⟩ :=
      exists_not_reachable_of_two_le_card_connectedComponent hω₁₂.ge
    obtain ⟨hAcyc_plus, hcomp_plus⟩ :=
      sup_edge_isAcyclic_and_card_connectedComponent hAcyc₁₂ hnreach
    have hω_plus : Nat.card ((F.induce ((Cᶜ : Finset W) : Set W)) ⊔
        SimpleGraph.edge w₁ w₂).ConnectedComponent = 1 := by omega
    have hmin_plus : k + Fintype.card ↥((Cᶜ : Finset W) : Set W) - 1 ≤ G.minDegree := by omega
    obtain ⟨f_plus, hcert_plus⟩ :=
      exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_one hAcyc_plus hω_plus hmin_plus
    obtain ⟨f₁₂, _, _, hle_del, hSX, hclique₂⟩ := restrict_copy_sup_edge hnreach f_plus
    let G₁ := G.deleteEdges f₁₂.edgeSet
    have hcert₁ : IsLocalBiConnCert G G₁ k := hcert_plus.mono hle_del (deleteEdges_le _)
    let X := Finset.univ.image f₁₂
    have hX_card : #X = Fintype.card ↥((Cᶜ : Finset W) : Set W) := by
      dsimp only [X]
      rw [card_image_of_injective _ (show Function.Injective ⇑f₁₂ from f₁₂.injective), card_univ]
    have hX_ne : X ≠ Finset.univ := by
      intro hEq
      have := congrArg Finset.card hEq
      rw [card_univ] at this
      omega
    obtain ⟨f₃, hf₃_notX, hcert₃_v, hcert₃_e⟩ :=
      exists_copy_avoiding_isLocalConnCert_deleteEdges (G := G₁) hTree₃ hX_ne hSX hk hclique₂
        (fun u hu ↦ by
          rw [degree_deleteEdges_copy_eq_of_notMem G f₁₂ hu]
          have hdu := hmin.trans (G.minDegree_le_degree u)
          have hC_card_coe : Fintype.card ↥(C : Set W) = #C := Fintype.card_coe C
          omega)
    obtain ⟨f, _, _, _, hdel_eq⟩ :=
      glue_disjoint_induce_copies hcross f₁₂ f₃ hf₃_notX
    refine ⟨f, ?_⟩
    rw [hdel_eq]
    exact hcert₁.trans ⟨hcert₃_v, hcert₃_e⟩

/-! ### 3. Case $\omega = 4$, Theorem 1.2, and Conjecture 6.1 for $\omega \le 4$ -/

/-- Any finite tree `T` of order at least `2` admits a leaf `t` and a vertex `r ∈ U := V(T) \ {t}`
such that `T.induce U` is a tree of order `Fintype.card W - 1`, `r` is the unique neighbor of `t`
in `U`, and `insert t U = Finset.univ` (Section 3, line 482, p. 8). -/
theorem exists_leaf_decomposition_of_isTree [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (hm : 2 ≤ Fintype.card W) :
    ∃ (U : Finset W) (r : W) (_ : r ∈ U) (t : W) (_ : t ∉ U),
      #U = Fintype.card W - 1 ∧
      (T.induce (U : Set W)).IsTree ∧
      T.Adj r t ∧
      (∀ u ∈ U, T.Adj u t → u = r) ∧
      insert t U = Finset.univ := by
  have hstep : ∀ d : ℕ, d + 1 ≤ Fintype.card W →
      ∃ U : Finset W, #U = d + 1 ∧ (T.induce (U : Set W)).Connected := by
    intro d
    induction d with
    | zero =>
      intro _
      obtain ⟨w₀⟩ := hT.connected.nonempty
      have : Subsingleton ↥(({w₀} : Finset W) : Set W) :=
        ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)⟩
      have : Nonempty ↥(({w₀} : Finset W) : Set W) := ⟨⟨w₀, mem_singleton_self w₀⟩⟩
      exact ⟨{w₀}, card_singleton w₀, Connected.of_subsingleton⟩
    | succ d ih =>
      intro hle
      obtain ⟨U, hU_card, hU_conn⟩ := ih (by omega)
      obtain ⟨_, _, s, hsU, _, _, hconn'⟩ :=
        exists_tree_extension_vertex hT hU_conn (by omega)
      exact ⟨insert s U, by rw [card_insert_of_notMem hsU, hU_card], hconn'⟩
  obtain ⟨U, hU_card, hU_conn⟩ := hstep (Fintype.card W - 2) (by omega)
  have hU_card' : #U = Fintype.card W - 1 := by omega
  have hTree_U : (T.induce (U : Set W)).IsTree := ⟨hU_conn, hT.isAcyclic.induce (U : Set W)⟩
  obtain ⟨r, hrU, t, htU, hrt, huniq, _⟩ :=
    exists_tree_extension_vertex hT hU_conn (by omega)
  have hU_univ : insert t U = Finset.univ :=
    eq_univ_of_card (insert t U) (by rw [card_insert_of_notMem htU, hU_card']; omega)
  exact ⟨U, r, hrU, t, htU, hU_card', hTree_U, hrt, huniq, hU_univ⟩

/-- Extending a copy `f₀ : (T.induce U).Copy H` by mapping a leaf `t ∉ U` (with unique neighbor
`r ∈ U` and `insert t U = Finset.univ`) to `u ∉ Finset.univ.image f₀` with `H.Adj (f₀ ⟨r, hr⟩) u`
produces a copy `f : T.Copy H` with `f w ∈ insert u (Finset.univ.image f₀)` and
`f.edgeSet ⊆ insert s(f₀ ⟨r, hr⟩, u) f₀.edgeSet`. -/
theorem extend_leaf_copy_of_insert_eq_univ [Fintype W] [DecidableEq W] [DecidableEq V]
    {T : SimpleGraph W} {H : SimpleGraph V} {U : Finset W} {r t : W}
    (hr : r ∈ U) (ht : t ∉ U) (huniq : ∀ w ∈ U, T.Adj w t → w = r)
    (hU_univ : insert t U = Finset.univ)
    (f₀ : (T.induce (U : Set W)).Copy H) {u : V}
    (hu_notU' : u ∉ Finset.univ.image f₀) (hadj_ru : H.Adj (f₀ ⟨r, hr⟩) u) :
    ∃ f : T.Copy H,
      (∀ w : W, f w ∈ insert u (Finset.univ.image f₀)) ∧
      f.edgeSet ⊆ insert s(f₀ ⟨r, hr⟩, u) f₀.edgeSet := by
  obtain ⟨f₁, hf₁_old, hf₁_t, hf₁_img⟩ :=
    extend_induce_copy hr ht huniq f₀ hu_notU' hadj_ru
  let toInduce : T.Copy (T.induce ((insert t U : Finset W) : Set W)) :=
    ⟨⟨fun w ↦ ⟨w, hU_univ ▸ mem_univ w⟩, fun h ↦ h⟩,
      fun a b h ↦ congrArg Subtype.val h⟩
  let f : T.Copy H := f₁.comp toInduce
  have hverts : ∀ w : W, f w ∈ insert u (Finset.univ.image f₀) := by
    intro w
    rw [← hf₁_img]
    exact mem_image_of_mem f₁
      (mem_univ (⟨w, hU_univ ▸ mem_univ w⟩ : ↥((insert t U : Finset W) : Set W)))
  have hedges : f.edgeSet ⊆ insert s(f₀ ⟨r, hr⟩, u) f₀.edgeSet := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      change T.Adj x y at he
      have hx_ins : x ∈ insert t U := hU_univ ▸ mem_univ x
      have hy_ins : y ∈ insert t U := hU_univ ▸ mem_univ y
      rcases mem_insert.mp hx_ins with hxt | hxU <;> rcases mem_insert.mp hy_ins with hyt | hyU
      · rw [hxt, hyt] at he
        exact absurd he (T.loopless.irrefl t)
      · have hyr : y = r := huniq y hyU (hxt ▸ he.symm)
        left
        have h1 : f₁ ⟨x, hx_ins⟩ = u := by
          rw [show (⟨x, hx_ins⟩ : ↥((insert t U : Finset W) : Set W)) =
            ⟨t, mem_insert_self t U⟩ from Subtype.ext hxt, hf₁_t]
        have h2 : f₁ ⟨y, hy_ins⟩ = f₀ ⟨r, hr⟩ := by
          rw [show (⟨y, hy_ins⟩ : ↥((insert t U : Finset W) : Set W)) =
            ⟨r, mem_insert_of_mem hr⟩ from Subtype.ext hyr, hf₁_old ⟨r, hr⟩]
        change s(f₁ ⟨x, hx_ins⟩, f₁ ⟨y, hy_ins⟩) = s(f₀ ⟨r, hr⟩, u)
        rw [h1, h2, Sym2.eq_swap]
      · have hxr : x = r := huniq x hxU (hyt ▸ he)
        left
        have h1 : f₁ ⟨x, hx_ins⟩ = f₀ ⟨r, hr⟩ := by
          rw [show (⟨x, hx_ins⟩ : ↥((insert t U : Finset W) : Set W)) =
            ⟨r, mem_insert_of_mem hr⟩ from Subtype.ext hxr, hf₁_old ⟨r, hr⟩]
        have h2 : f₁ ⟨y, hy_ins⟩ = u := by
          rw [show (⟨y, hy_ins⟩ : ↥((insert t U : Finset W) : Set W)) =
            ⟨t, mem_insert_self t U⟩ from Subtype.ext hyt, hf₁_t]
        change s(f₁ ⟨x, hx_ins⟩, f₁ ⟨y, hy_ins⟩) = s(f₀ ⟨r, hr⟩, u)
        rw [h1, h2]
      · right
        refine ⟨s(⟨x, hxU⟩, ⟨y, hyU⟩), he, ?_⟩
        change s(f₀ ⟨x, hxU⟩, f₀ ⟨y, hyU⟩) =
          s(f₁ ⟨x, mem_insert_of_mem hxU⟩, f₁ ⟨y, mem_insert_of_mem hyU⟩)
        rw [hf₁_old ⟨x, hxU⟩, hf₁_old ⟨y, hyU⟩]
  exact ⟨f, hverts, hedges⟩

/-- If `r < backDegree G v i`, then `v i` has a left neighbor `v j` (`j < i`) in
`iteratedOrderingForest G v r`. -/
theorem exists_left_neighbor_iteratedOrderingForest [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (r : ℕ) {i : Fin n}
    (hr : r < backDegree G v i) :
    ∃ j : Fin n, j < i ∧ (iteratedOrderingForest G v r).Adj (v j) (v i) := by
  classical
  let H := maResidualGraph G v r
  have hback : 0 < backDegree H v i := by
    rw [backDegree_maResidualGraph]; omega
  rw [backDegree_def, setDegree_prefixFinset_eq_card_filter] at hback
  let L := Finset.univ.filter fun j : Fin n ↦ j < i ∧ H.Adj (v j) (v i)
  have hLne : L.Nonempty := card_pos.mp hback
  let j := L.min' hLne
  rcases (mem_filter.mp (min'_mem L hLne)).2 with ⟨hji, hjadj⟩
  refine ⟨j, hji, ?_⟩
  rw [iteratedOrderingForest_def, orderingForest_adj_of_lt H v hji]
  exact ⟨hjadj, fun l hlj hladj ↦
    not_le_of_gt hlj (min'_le L l (mem_filter.mpr ⟨mem_univ _, hlj.trans hji, hladj⟩))⟩

/-- In `F₀ = (orderingForest H v).deleteEdges {s(r', u)}`, any simple path `p` from `a` to `b`
whose first step cannot go left proceeds strictly to the right at every step and enters `b ≠ a`
from a left neighbor `z` of `b` with `v.symm a ≤ v.symm z < v.symm b`. -/
private theorem walk_rightward_of_deleteEdges_orderingForest
    (H : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) {r' u : V}
    {a b : V} (p : ((orderingForest H v).deleteEdges {s(r', u)}).Walk a b) (hp : p.IsPath)
    (hstart : ∀ z, ((orderingForest H v).deleteEdges {s(r', u)}).Adj a z →
      z ∈ p.support → v.symm a < v.symm z) :
    a = b ∨ (v.symm a < v.symm b ∧
      ∃ z, v.symm a ≤ v.symm z ∧ v.symm z < v.symm b ∧ (orderingForest H v).Adj z b) := by
  classical
  induction p with
  | nil => exact Or.inl rfl
  | @cons a c b hadj q ih =>
    rcases (Walk.cons_isPath_iff hadj q).mp hp with ⟨hq_path, ha_notMem⟩
    have hac : v.symm a < v.symm c :=
      hstart c hadj (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ q.start_mem_support)
    have hnext : ∀ z, ((orderingForest H v).deleteEdges {s(r', u)}).Adj c z →
        z ∈ q.support → v.symm c < v.symm z := by
      intro z hcz hz_mem
      rcases lt_trichotomy (v.symm z) (v.symm c) with hlt | heq | hgt
      · have h1 : (orderingForest H v).Adj (v (v.symm a)) (v (v.symm c)) := by
          simpa using (deleteEdges_adj.mp hadj).1
        have h2 : (orderingForest H v).Adj (v (v.symm z)) (v (v.symm c)) := by
          simpa using (deleteEdges_adj.mp hcz).1.symm
        have hza : v.symm z = v.symm a :=
          orderingForest_left_neighbor_unique H v hlt hac h2 h1
        exact absurd (v.symm.injective hza ▸ hz_mem) ha_notMem
      · exact absurd (v.symm.injective heq) hcz.ne.symm
      · exact hgt
    rcases ih hq_path hnext with rfl | ⟨hcb, z, hcz, hzb, hadj_zb⟩
    · exact Or.inr ⟨hac, a, le_rfl, hac, (deleteEdges_adj.mp hadj).1⟩
    · exact Or.inr ⟨lt_trans hac hcb, z, le_trans hac.le hcz, hzb, hadj_zb⟩

/-- If `u` is a left neighbor of `r'` in `F_k = iteratedOrderingForest G' v (k - 1)` (`1 ≤ k`) and
`y₀ ≠ r'` satisfies `k ≤ setDegree G' y₀ (prefixFinset v (v.symm r').val)`, then `y₀` is not
reachable from `r'` in `F_k.deleteEdges {s(r', u)}` (Section 3, line 503, p. 8). -/
theorem not_reachable_deleteEdges_iteratedOrderingForest_of_setDegree_ge
    [Fintype V] [DecidableEq V] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {n : ℕ} (v : Fin n ≃ V) {k : ℕ} (hk : 1 ≤ k) {r' u y₀ : V}
    (hne : r' ≠ y₀) (hu_lt : v.symm u < v.symm r')
    (hru : (iteratedOrderingForest G' v (k - 1)).Adj r' u)
    (hdeg : k ≤ setDegree G' y₀ (prefixFinset v (v.symm r').val)) :
    ¬ ((iteratedOrderingForest G' v (k - 1)).deleteEdges {s(r', u)}).Reachable r' y₀ := by
  classical
  rw [iteratedOrderingForest_def] at hru ⊢
  let H := maResidualGraph G' v (k - 1)
  intro hreach
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hstart : ∀ z, ((orderingForest H v).deleteEdges {s(r', u)}).Adj r' z →
      z ∈ p.support → v.symm r' < v.symm z := by
    intro z hrz _
    rcases deleteEdges_adj.mp hrz with ⟨hrz_F, hne_edge⟩
    rcases lt_trichotomy (v.symm z) (v.symm r') with hlt | heq | hgt
    · have h1 : (orderingForest H v).Adj (v (v.symm z)) (v (v.symm r')) := by
        simpa using hrz_F.symm
      have h2 : (orderingForest H v).Adj (v (v.symm u)) (v (v.symm r')) := by
        simpa using hru.symm
      have hzu : z = u :=
        v.symm.injective (orderingForest_left_neighbor_unique H v hlt hu_lt h1 h2)
      exact absurd (hzu ▸ Set.mem_singleton s(r', u)) hne_edge
    · exact absurd (v.symm.injective heq) hrz.ne.symm
    · exact hgt
  rcases walk_rightward_of_deleteEdges_orderingForest H v p hp hstart with
    heq | ⟨_, z, hrz_le, hzy, hadj_zy⟩
  · exact hne heq
  · have hadj_iter : (iteratedOrderingForest G' v (k - 1)).Adj (v (v.symm z)) (v (v.symm y₀)) := by
      rw [iteratedOrderingForest_def]
      simpa using hadj_zy
    have hrk : leftNeighborRank G' v (v.symm y₀) (v.symm z) = k - 1 :=
      ((iteratedOrderingForest_adj_of_lt G' v (k - 1) hzy).mp hadj_iter).2
    rw [leftNeighborRank_eq_setDegree_prefixFinset, v.apply_symm_apply] at hrk
    have hsub : prefixFinset v (v.symm r').val ⊆ prefixFinset v (v.symm z).val := fun w hw ↦
      (mem_prefixFinset_iff v).mpr (lt_of_lt_of_le ((mem_prefixFinset_iff v).mp hw) hrz_le)
    have hle := setDegree_mono_set G' y₀ hsub
    omega

/-- **Case $\omega = 4$ of Theorem 1.2** (Section 3, lines 470–505, p. 8): for a 4-component forest
`F` of order `m` with `3 ≤ k` and `k + m - 4 ≤ G.minDegree`, either reduce an isolated component to
$\omega = 3$, or split off a tree component `T` of order `m' ≥ 2`, embed `F - V(T)` with a preserved
bridge edge `e' = x₁x₂` via $\omega = 2$, embed `T - t` with root `r` at the rightmost vertex `r'`
of `V \ X` via Theorem 1.3 (`q = 2`), and extend `T - t` to `T` either by a free neighbor of `r'`
in `maResidualGraph G' v k` or by swapping the `F_k`-left-neighbor edge `r'u` with `r'y₀` for a
third-component vertex `y₀ ∈ X \ {x₁, x₂}`. -/
theorem exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_four [Fintype V] [Nonempty V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W}
    (hF : F.IsAcyclic) {k : ℕ} (hk : 3 ≤ k) (hω : Nat.card F.ConnectedComponent = 4)
    (hmin : k + Fintype.card W - 4 ≤ G.minDegree) :
    ∃ f : F.Copy G, IsLocalBiConnCert G (G.deleteEdges f.edgeSet) k := by
  classical
  have hcard_le := card_le_card_of_minDegree_bound G (by omega : 4 ≤ k + 1) hmin
  by_cases hiso : ∃ c : F.ConnectedComponent,
      #(Finset.univ.filter fun w : W ↦ F.connectedComponentMk w = c) = 1
  · obtain ⟨c, hc_one⟩ := hiso
    obtain ⟨C, hmem_C, _, hAcyc₁, hcross, hcard_verts, hcard_comp⟩ :=
      split_connectedComponent_of_isAcyclic hF c
    have hC_eq : C = Finset.univ.filter fun w : W ↦ F.connectedComponentMk w = c := by
      ext w; simp [hmem_C]
    have hC_card : #C = 1 := hC_eq ▸ hc_one
    have hω₁ : Nat.card (F.induce ((Cᶜ : Finset W) : Set W)).ConnectedComponent = 3 := by omega
    have hmin₁ : k + Fintype.card ↥((Cᶜ : Finset W) : Set W) - 3 ≤ G.minDegree := by omega
    obtain ⟨f₁, hcert₁⟩ :=
      exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_three hAcyc₁ (by omega) hω₁ hmin₁
    exact exists_copy_forest_isLocalBiConnCert_of_isolated_comp hcard_le hC_card hcross f₁ hcert₁
  · push Not at hiso
    have hcomp_ne : Nonempty F.ConnectedComponent :=
      ((Nat.card_pos_iff (α := F.ConnectedComponent)).mp (by omega)).1
    obtain ⟨c⟩ := hcomp_ne
    obtain ⟨C, hmem_C, hTree₄, hAcyc₁₂₃, hcross, hcard_verts, hcard_comp⟩ :=
      split_connectedComponent_of_isAcyclic hF c
    have hC_eq : C = Finset.univ.filter fun w : W ↦ F.connectedComponentMk w = c := by
      ext w; simp [hmem_C]
    have := hTree₄.connected.nonempty
    have hC_pos : 1 ≤ #C := by simpa using (Fintype.card_pos : 1 ≤ Fintype.card ↥(C : Set W))
    have hC_ne_one : #C ≠ 1 := hC_eq ▸ hiso c
    have hC_ge_two : 2 ≤ #C := by omega
    let W₁₂₃ := ↥((Cᶜ : Finset W) : Set W)
    let F₁₂₃ : SimpleGraph W₁₂₃ := F.induce ((Cᶜ : Finset W) : Set W)
    have hω₁₂₃ : Nat.card F₁₂₃.ConnectedComponent = 3 := by
      change Nat.card (F.induce ((Cᶜ : Finset W) : Set W)).ConnectedComponent = 3
      omega
    have hcomp₃_ne : Nonempty F₁₂₃.ConnectedComponent :=
      ((Nat.card_pos_iff (α := F₁₂₃.ConnectedComponent)).mp (by omega)).1
    obtain ⟨c₃⟩ := hcomp₃_ne
    obtain ⟨C₃, _, hTree₃, _, hcross₃, _, hcard_comp₃⟩ :=
      split_connectedComponent_of_isAcyclic hAcyc₁₂₃ c₃
    obtain ⟨⟨w₀, hw₀⟩⟩ := hTree₃.connected.nonempty
    have hω₁₂ :
        Nat.card (F₁₂₃.induce ((C₃ᶜ : Finset W₁₂₃) : Set W₁₂₃)).ConnectedComponent = 2 := by
      change Nat.card (F₁₂₃.induce ((C₃ᶜ : Finset W₁₂₃) : Set W₁₂₃)).ConnectedComponent + 1 =
        Nat.card F₁₂₃.ConnectedComponent at hcard_comp₃
      omega
    obtain ⟨u₁, u₂, hnreach_ind⟩ :=
      exists_not_reachable_of_two_le_card_connectedComponent hω₁₂.ge
    let w₁ : W₁₂₃ := u₁.1
    let w₂ : W₁₂₃ := u₂.1
    have hw₁_not : w₁ ∉ C₃ := mem_compl.mp u₁.2
    have hw₂_not : w₂ ∉ C₃ := mem_compl.mp u₂.2
    have hnreach : ¬ F₁₂₃.Reachable w₁ w₂ := by
      rintro ⟨p⟩
      have hp_mem : ∀ z ∈ p.support, z ∈ ((C₃ᶜ : Finset W₁₂₃) : Set W₁₂₃) := by
        have hwalk :
            ∀ {a b : W₁₂₃} (q : F₁₂₃.Walk a b), a ∉ C₃ → ∀ z ∈ q.support, z ∉ C₃ := by
          intro a b q
          induction q with
          | nil =>
            intro ha z hz
            simpa [List.mem_singleton.mp hz] using ha
          | @cons a d b hadj q ih =>
            intro ha z hz
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz_q
            · exact ha
            · have hd_not : d ∉ C₃ := fun hd ↦ hcross₃ d hd a ha hadj.symm
              exact ih hd_not z hz_q
        intro z hz
        exact mem_coe.mpr (mem_compl.mpr (hwalk p hw₁_not z hz))
      exact hnreach_ind ⟨(p.induce ((C₃ᶜ : Finset W₁₂₃) : Set W₁₂₃) hp_mem).copy rfl rfl⟩
    obtain ⟨hAcyc_plus, hcomp_plus⟩ :=
      sup_edge_isAcyclic_and_card_connectedComponent hAcyc₁₂₃ hnreach
    have hω_plus : Nat.card (F₁₂₃ ⊔ SimpleGraph.edge w₁ w₂).ConnectedComponent = 2 := by
      change Nat.card (F₁₂₃ ⊔ SimpleGraph.edge w₁ w₂).ConnectedComponent + 1 =
        Nat.card F₁₂₃.ConnectedComponent at hcomp_plus
      omega
    have hmin_plus : k + Fintype.card W₁₂₃ - 2 ≤ G.minDegree := by
      change k + Fintype.card ↥((Cᶜ : Finset W) : Set W) - 2 ≤ G.minDegree
      omega
    obtain ⟨f_plus, hcert_plus⟩ :=
      exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_two hAcyc_plus (by omega) hω_plus
        hmin_plus
    obtain ⟨f₁₂₃, _, _, hle_del, hSX, hclique₂⟩ := restrict_copy_sup_edge hnreach f_plus
    let G' := G.deleteEdges f₁₂₃.edgeSet
    have hcert₁₂₃ : IsLocalBiConnCert G G' k := hcert_plus.mono hle_del (deleteEdges_le _)
    let X := Finset.univ.image f₁₂₃
    have hX_card : #X = Fintype.card W₁₂₃ := by
      dsimp only [X]
      rw [card_image_of_injective _ (show Function.Injective ⇑f₁₂₃ from f₁₂₃.injective), card_univ]
    have hX_ne : X ≠ Finset.univ := by
      intro hEq
      have := congrArg Finset.card hEq
      rw [card_univ] at this
      change #X = Fintype.card ↥((Cᶜ : Finset W) : Set W) at hX_card
      omega
    let S : Finset V := {f₁₂₃ w₁, f₁₂₃ w₂}
    have hS_card : #S = 2 := hclique₂.2
    let W₄ := ↥(C : Set W)
    let T₄ : SimpleGraph W₄ := F.induce (C : Set W)
    have hW₄_card : Fintype.card W₄ = #C := Fintype.card_coe C
    obtain ⟨U, r, hr, t, ht, hU_card, hTree_U, _, huniq_t, hU_univ⟩ :=
      exists_leaf_decomposition_of_isTree hTree₄ (by omega : 2 ≤ Fintype.card W₄)
    obtain ⟨v, hv, hpref_S⟩ := exists_isMAOrdering_extending_clique G' S hclique₂.1
    have h2n : 2 ≤ Fintype.card V := hS_card ▸ card_le_univ S
    have hpref₂ : prefixFinset v 2 = S := hS_card ▸ hpref_S
    have hpref_sub_X : prefixFinset v 2 ⊆ X := hpref₂.symm ▸ hSX
    obtain ⟨r', hr'_notX, hr'_right⟩ := exists_rightmost_notMem v hX_ne
    let j_r := v.symm r'
    have hr'_eq : v j_r = r' := v.apply_symm_apply r'
    have hU_card_coe : Fintype.card ↥(U : Set W₄) = #C - 1 := by
      have h1 : Fintype.card ↥(U : Set W₄) = #U := Fintype.card_coe U
      rw [h1, hU_card, hW₄_card]
    have hr'_deg_G' : G'.degree r' = G.degree r' :=
      degree_deleteEdges_copy_eq_of_notMem G f₁₂₃ hr'_notX
    have hr'_deg_min : k + Fintype.card W - 4 ≤ G'.degree r' := by
      rw [hr'_deg_G']
      exact hmin.trans (G.minDegree_le_degree r')
    have hdeg_r' : k + (Fintype.card ↥(U : Set W₄) - 1) + #X ≤ G'.degree r' + 2 := by
      change #X = Fintype.card ↥((Cᶜ : Finset W) : Set W) at hX_card
      omega
    obtain ⟨f₀, hfr₀, hdisj_U'X, _⟩ :=
      exists_rooted_copy_maResidualGraph hv k (by omega : 2 ≤ k) h2n hpref_sub_X hr'_notX
        hr'_right hTree_U ⟨r, hr⟩ hdeg_r'
    let f₀' : (T₄.induce (U : Set W₄)).Copy G' :=
      ⟨⟨f₀, fun h ↦ maResidualGraph_le G' v k (f₀.toHom.map_rel h)⟩, f₀.injective⟩
    have hfr₀' : f₀' ⟨r, hr⟩ = r' := hfr₀
    let U' := Finset.univ.image f₀'
    have hU'_card : #U' = #C - 1 := by
      dsimp only [U']
      rw [card_image_of_injective _ (show Function.Injective ⇑f₀' from f₀'.injective),
        card_univ, hU_card_coe]
    have hr'_mem_U' : r' ∈ U' := by
      rw [← hfr₀']
      exact mem_image_of_mem f₀' (mem_univ (⟨r, hr⟩ : ↥(U : Set W₄)))
    have hf₀'_sub_res : f₀'.edgeSet ⊆ (maResidualGraph G' v k).edgeSet := by
      rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.inductionOn with
      | _ a b => exact f₀.toHom.map_rel he
    let Free := (maResidualGraph G' v k).neighborFinset r' \ (U' ∪ X)
    by_cases hFree : Free.Nonempty
    · obtain ⟨u, hu_mem⟩ := hFree
      rcases mem_sdiff.mp hu_mem with ⟨hu_nbr, hu_not_UX⟩
      have hu_notU' : u ∉ U' := fun h ↦ hu_not_UX (mem_union_left _ h)
      have hu_notX : u ∉ X := fun h ↦ hu_not_UX (mem_union_right _ h)
      have hadj_res : (maResidualGraph G' v k).Adj r' u :=
        (mem_neighborFinset _ r' u).mp hu_nbr
      have hadj_G' : G'.Adj (f₀' ⟨r, hr⟩) u :=
        hfr₀' ▸ maResidualGraph_le G' v k hadj_res
      obtain ⟨f₄, hf₄_verts, hf₄_edges⟩ :=
        extend_leaf_copy_of_insert_eq_univ hr ht huniq_t hU_univ f₀' hu_notU' hadj_G'
      have hf₄_notX : ∀ x : W₄, f₄ x ∉ X := by
        intro x
        rcases mem_insert.mp (hf₄_verts x) with hxu | hxU'
        · exact hxu ▸ hu_notX
        · exact Finset.disjoint_left.mp hdisj_U'X hxU'
      have hf₄_sub_res : f₄.edgeSet ⊆ (maResidualGraph G' v k).edgeSet := by
        refine hf₄_edges.trans (Set.insert_subset ?_ hf₀'_sub_res)
        rw [hfr₀']
        exact hadj_res
      have hspan_le : maSpanningSubgraph G' v k ≤ G'.deleteEdges f₄.edgeSet :=
        maSpanningSubgraph_le_deleteEdges_of_subset_maResidualGraph G' v k hf₄_sub_res
      have hcert₄ : IsLocalBiConnCert G' (G'.deleteEdges f₄.edgeSet) k :=
        ⟨(isLocalVertexConnCert_maSpanningSubgraph hv k).mono hspan_le (deleteEdges_le _),
          (isLocalEdgeConnCert_maSpanningSubgraph hv k).mono hspan_le (deleteEdges_le _)⟩
      obtain ⟨f, _, _, _, hdel_eq⟩ :=
        glue_disjoint_induce_copies hcross f₁₂₃ f₄ hf₄_notX
      refine ⟨f, ?_⟩
      rw [hdel_eq]
      exact hcert₁₂₃.trans hcert₄
    · rw [not_nonempty_iff_eq_empty] at hFree
      let X' := X \ S
      have h2_le_X : 2 ≤ #X := hS_card ▸ card_le_card hSX
      have hX'_card : #X' = #X - 2 := by
        rw [card_sdiff_of_subset hSX, hS_card]
      let U'_0 := U'.erase r'
      have hU'_0_card : #U'_0 = #C - 2 := by
        rw [card_erase_of_mem hr'_mem_U', hU'_card]
        omega
      have h2_le_jr : 2 ≤ j_r.val := by
        by_contra! hlt
        exact hr'_notX (hpref_sub_X ((mem_prefixFinset_iff v).mpr hlt))
      have hright_in_X' : ∀ z : V, j_r < v.symm z → z ∈ X' := by
        intro z hlt
        have hzX : z ∈ X := by
          by_contra hz_notX
          exact not_le_of_gt hlt (hr'_right z hz_notX)
        have hz_notS : z ∉ S := by
          rw [← hpref₂, mem_prefixFinset_iff]
          have : j_r.val < (v.symm z).val := hlt
          omega
        exact mem_sdiff.mpr ⟨hzX, hz_notS⟩
      have hback_ge_k : k ≤ backDegree G' v j_r := by
        have hsub : G'.neighborFinset r' ⊆
            (G'.neighborFinset r' ∩ prefixFinset v j_r.val) ∪ X' := by
          intro z hz
          rcases lt_trichotomy (v.symm z) j_r with hlt | heq | hgt
          · exact mem_union_left _ (mem_inter.mpr ⟨hz, (mem_prefixFinset_iff v).mpr hlt⟩)
          · exact absurd (v.symm.injective heq ▸ (mem_neighborFinset G' r' z).mp hz)
              (G'.loopless.irrefl r')
          · exact mem_union_right _ (hright_in_X' z hgt)
        have hcard_le_sum : G'.degree r' ≤ backDegree G' v j_r + #X' := by
          rw [← card_neighborFinset_eq_degree, backDegree_def, setDegree_def, hr'_eq]
          exact (card_le_card hsub).trans (card_union_le _ _)
        change #X = Fintype.card ↥((Cᶜ : Finset W) : Set W) at hX_card
        omega
      obtain ⟨j_u, hju_lt, hadj_Fk_u⟩ :=
        exists_left_neighbor_iteratedOrderingForest G' v (k - 1)
          (by omega : k - 1 < backDegree G' v j_r)
      let u := v j_u
      have hu_lt : v.symm u < v.symm r' := by
        simpa [u, j_r] using hju_lt
      have hru_Fk : (iteratedOrderingForest G' v (k - 1)).Adj r' u := by
        rw [← hr'_eq]
        exact hadj_Fk_u.symm
      have hrk_u : leftNeighborRank G' v j_r j_u = k - 1 :=
        ((iteratedOrderingForest_adj_of_lt G' v (k - 1) hju_lt).mp hadj_Fk_u).2
      have hadj_G'_ru : G'.Adj r' u := by
        rw [← hr'_eq]
        exact ((iteratedOrderingForest_adj_of_lt G' v (k - 1) hju_lt).mp hadj_Fk_u).1.symm
      have hu_notS : u ∉ S := by
        rw [← hpref₂, mem_prefixFinset_iff]
        have hle := leftNeighborRank_le_val G' v j_r j_u
        have hju_eq : v.symm u = j_u := v.symm_apply_apply j_u
        rw [hju_eq]
        omega
      let L_lt := (maSpanningSubgraph G' v (k - 1)).neighborFinset r' ∩ prefixFinset v j_r.val
      have hL_lt_card : #L_lt ≤ k - 1 := by
        have h1 : #L_lt = backDegree (maSpanningSubgraph G' v (k - 1)) v j_r := by
          rw [backDegree_def, setDegree_def, hr'_eq]
        rw [h1, backDegree_maSpanningSubgraph]
        exact Nat.min_le_left (k - 1) _
      have hnbr_sub : G'.neighborFinset r' ⊆ X' ∪ U'_0 ∪ L_lt ∪ {u} := by
        intro z hz
        have hadj_rz : G'.Adj r' z := (mem_neighborFinset G' r' z).mp hz
        rcases lt_trichotomy (v.symm z) j_r with hlt | heq | hgt
        · have hadj_zr' : G'.Adj (v (v.symm z)) (v j_r) := by simpa [hr'_eq] using hadj_rz.symm
          rcases lt_trichotomy (leftNeighborRank G' v j_r (v.symm z)) (k - 1) with
            hrk_lt | hrk_eq | hrk_gt
          · have hspan : (maSpanningSubgraph G' v (k - 1)).Adj r' z := by
              have h := (maSpanningSubgraph_adj_of_lt G' v (k - 1) hlt).mpr ⟨hadj_zr', hrk_lt⟩
              simpa [hr'_eq] using h.symm
            exact mem_union_left _ (mem_union_right _
              (mem_inter.mpr ⟨(mem_neighborFinset _ r' z).mpr hspan,
                (mem_prefixFinset_iff v).mpr hlt⟩))
          · have hFk_z : (iteratedOrderingForest G' v (k - 1)).Adj (v (v.symm z)) (v j_r) :=
              (iteratedOrderingForest_adj_of_lt G' v (k - 1) hlt).mpr ⟨hadj_zr', hrk_eq⟩
            rw [iteratedOrderingForest_def] at hFk_z hadj_Fk_u
            have hzu : v.symm z = j_u :=
              orderingForest_left_neighbor_unique (maResidualGraph G' v (k - 1)) v hlt hju_lt
                hFk_z hadj_Fk_u
            have hzu' : z = u := by
              rw [← v.apply_symm_apply z, hzu]
            exact mem_union_right _ (mem_singleton.mpr hzu')
          · have hres_z : (maResidualGraph G' v k).Adj r' z := by
              have h := (maResidualGraph_adj_of_lt G' v k hlt).mpr ⟨hadj_zr', by omega⟩
              simpa [hr'_eq] using h.symm
            have hz_UX : z ∈ U' ∪ X := by
              by_contra hnot_UX
              have hz_free : z ∈ Free :=
                mem_sdiff.mpr ⟨(mem_neighborFinset _ r' z).mpr hres_z, hnot_UX⟩
              rw [hFree] at hz_free
              exact notMem_empty z hz_free
            have hz_ne_r' : z ≠ r' := hadj_rz.ne.symm
            have hz_notS : z ∉ S := by
              rw [← hpref₂, mem_prefixFinset_iff]
              have hle := leftNeighborRank_le_val G' v j_r (v.symm z)
              omega
            rcases mem_union.mp hz_UX with hzU' | hzX
            · exact mem_union_left _ (mem_union_left _
                (mem_union_right _ (mem_erase.mpr ⟨hz_ne_r', hzU'⟩)))
            · exact mem_union_left _ (mem_union_left _
                (mem_union_left _ (mem_sdiff.mpr ⟨hzX, hz_notS⟩)))
        · exact absurd (v.symm.injective heq ▸ hadj_rz) (G'.loopless.irrefl r')
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (hright_in_X' z hgt)))
      have hu_not_X'U'0 : u ∉ X' ∪ U'_0 := by
        intro hu_mem
        have hsub' : G'.neighborFinset r' ⊆ X' ∪ U'_0 ∪ L_lt := by
          intro z hz
          rcases mem_union.mp (hnbr_sub hz) with hz₁ | hzu
          · exact hz₁
          · rw [mem_singleton.mp hzu]
            exact mem_union_left _ hu_mem
        have h1 : #(G'.neighborFinset r') ≤ #(X' ∪ U'_0) + #L_lt :=
          (card_le_card hsub').trans (card_union_le _ _)
        have h2 : #(X' ∪ U'_0) ≤ #X' + #U'_0 := card_union_le _ _
        rw [card_neighborFinset_eq_degree] at h1
        change #X = Fintype.card ↥((Cᶜ : Finset W) : Set W) at hX_card
        omega
      have hu_notU' : u ∉ U' := by
        intro huU'
        have hu_ne_r' : u ≠ r' := hadj_G'_ru.ne.symm
        exact hu_not_X'U'0 (mem_union_right _ (mem_erase.mpr ⟨hu_ne_r', huU'⟩))
      have hu_notX : u ∉ X := by
        intro huX
        exact hu_not_X'U'0 (mem_union_left _ (mem_sdiff.mpr ⟨huX, hu_notS⟩))
      let y₀ : V := f₁₂₃ w₀
      have hy₀_X : y₀ ∈ X := mem_image_of_mem f₁₂₃ (mem_univ w₀)
      have hy₀_notS : y₀ ∉ S := by
        intro hyS
        rcases mem_insert.mp hyS with h1 | h2
        · exact hw₁_not (f₁₂₃.injective h1 ▸ hw₀)
        · exact hw₂_not (f₁₂₃.injective (mem_singleton.mp h2) ▸ hw₀)
      have hy₀_X' : y₀ ∈ X' := mem_sdiff.mpr ⟨hy₀_X, hy₀_notS⟩
      have hadj_G'_ry₀ : G'.Adj r' y₀ := by
        by_contra hnot_adj
        have hsub' : G'.neighborFinset r' ⊆ X'.erase y₀ ∪ U'_0 ∪ L_lt ∪ {u} := by
          intro z hz
          have hzy₀ : z ≠ y₀ := fun hEq ↦ hnot_adj (hEq ▸ (mem_neighborFinset G' r' z).mp hz)
          rcases mem_union.mp (hnbr_sub hz) with hz₁ | hzu
          · rcases mem_union.mp hz₁ with hz₂ | hzL
            · rcases mem_union.mp hz₂ with hzX' | hzU'
              · exact mem_union_left _ (mem_union_left _
                  (mem_union_left _ (mem_erase.mpr ⟨hzy₀, hzX'⟩)))
              · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hzU'))
            · exact mem_union_left _ (mem_union_right _ hzL)
          · exact mem_union_right _ hzu
        have h1 : #(G'.neighborFinset r') ≤ #(X'.erase y₀ ∪ U'_0 ∪ L_lt) + #{u} :=
          (card_le_card hsub').trans (card_union_le _ _)
        have h2 : #(X'.erase y₀ ∪ U'_0 ∪ L_lt) ≤ #(X'.erase y₀ ∪ U'_0) + #L_lt :=
          card_union_le _ _
        have h3 : #(X'.erase y₀ ∪ U'_0) ≤ #(X'.erase y₀) + #U'_0 := card_union_le _ _
        have h4 : #(X'.erase y₀) = #X' - 1 := card_erase_of_mem hy₀_X'
        have hX'_pos : 1 ≤ #X' := card_pos.mpr ⟨y₀, hy₀_X'⟩
        rw [card_neighborFinset_eq_degree, card_singleton] at h1
        change #X = Fintype.card ↥((Cᶜ : Finset W) : Set W) at hX_card
        omega
      have hy₀_not_L_lt : y₀ ∉ L_lt := by
        intro hyL
        have hsub' : G'.neighborFinset r' ⊆ X'.erase y₀ ∪ U'_0 ∪ L_lt ∪ {u} := by
          intro z hz
          rcases mem_union.mp (hnbr_sub hz) with hz₁ | hzu
          · rcases mem_union.mp hz₁ with hz₂ | hzL
            · rcases mem_union.mp hz₂ with hzX' | hzU'
              · by_cases hzy₀ : z = y₀
                · exact mem_union_left _ (mem_union_right _ (hzy₀ ▸ hyL))
                · exact mem_union_left _ (mem_union_left _
                    (mem_union_left _ (mem_erase.mpr ⟨hzy₀, hzX'⟩)))
              · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hzU'))
            · exact mem_union_left _ (mem_union_right _ hzL)
          · exact mem_union_right _ hzu
        have h1 : #(G'.neighborFinset r') ≤ #(X'.erase y₀ ∪ U'_0 ∪ L_lt) + #{u} :=
          (card_le_card hsub').trans (card_union_le _ _)
        have h2 : #(X'.erase y₀ ∪ U'_0 ∪ L_lt) ≤ #(X'.erase y₀ ∪ U'_0) + #L_lt :=
          card_union_le _ _
        have h3 : #(X'.erase y₀ ∪ U'_0) ≤ #(X'.erase y₀) + #U'_0 := card_union_le _ _
        have h4 : #(X'.erase y₀) = #X' - 1 := card_erase_of_mem hy₀_X'
        have hX'_pos : 1 ≤ #X' := card_pos.mpr ⟨y₀, hy₀_X'⟩
        rw [card_neighborFinset_eq_degree, card_singleton] at h1
        change #X = Fintype.card ↥((Cᶜ : Finset W) : Set W) at hX_card
        omega
      have hy₀_deg_left : k ≤ setDegree G' y₀ (prefixFinset v j_r.val) := by
        have hno_f_edge : ∀ z ∉ X', s(y₀, z) ∉ f₁₂₃.edgeSet := by
          intro z hz_notX' he
          have hzX : z ∈ X :=
            mem_image_of_mem_copy_edgeSet f₁₂₃ he (Sym2.mem_mk_right y₀ z)
          have hzS : z ∈ S := by
            by_contra hz_notS
            exact hz_notX' (mem_sdiff.mpr ⟨hzX, hz_notS⟩)
          rcases mem_insert.mp hzS with rfl | hz₂
          · exact hcross₃ w₀ hw₀ w₁ hw₁_not
              ((PaperLib.SimpleGraph.Copy.mk_mem_edgeSet_iff (f := f₁₂₃)).mp he)
          · rw [mem_singleton.mp hz₂] at he
            exact hcross₃ w₀ hw₀ w₂ hw₂_not
              ((PaperLib.SimpleGraph.Copy.mk_mem_edgeSet_iff (f := f₁₂₃)).mp he)
        have hsub_y₀ : G.neighborFinset y₀ ⊆
            X'.erase y₀ ∪ insert r' (G'.neighborFinset y₀ ∩ prefixFinset v j_r.val) := by
          intro z hz
          have hadj_yz : G.Adj y₀ z := (mem_neighborFinset G y₀ z).mp hz
          by_cases hzX' : z ∈ X'
          · exact mem_union_left _ (mem_erase.mpr ⟨hadj_yz.ne.symm, hzX'⟩)
          · have hadj_G'_yz : G'.Adj y₀ z :=
              deleteEdges_adj.mpr ⟨hadj_yz, hno_f_edge z hzX'⟩
            by_cases hzr' : z = r'
            · rw [hzr']
              exact mem_union_right _ (mem_insert_self r' _)
            · have hz_lt : (v.symm z).val < j_r.val := by
                by_contra! hge
                rcases eq_or_lt_of_le (Fin.le_def.mpr hge) with heq | hgt
                · exact hzr' (v.symm.injective heq.symm)
                · exact hzX' (hright_in_X' z hgt)
              exact mem_union_right _ (mem_insert_of_mem
                (mem_inter.mpr ⟨(mem_neighborFinset G' y₀ z).mpr hadj_G'_yz,
                  (mem_prefixFinset_iff v).mpr hz_lt⟩))
        have h1 : G.degree y₀ ≤ #(X'.erase y₀) +
            #(insert r' (G'.neighborFinset y₀ ∩ prefixFinset v j_r.val)) := by
          rw [← card_neighborFinset_eq_degree]
          exact (card_le_card hsub_y₀).trans (card_union_le _ _)
        have h2 : #(insert r' (G'.neighborFinset y₀ ∩ prefixFinset v j_r.val)) ≤
            setDegree G' y₀ (prefixFinset v j_r.val) + 1 := by
          rw [setDegree_def]
          exact card_insert_le _ _
        have h3 : #(X'.erase y₀) = #X' - 1 := card_erase_of_mem hy₀_X'
        have hX'_pos : 1 ≤ #X' := card_pos.mpr ⟨y₀, hy₀_X'⟩
        have hmin_y₀ := hmin.trans (G.minDegree_le_degree y₀)
        change #X = Fintype.card ↥((Cᶜ : Finset W) : Set W) at hX_card
        omega
      have hadj_res_ry₀ : (maResidualGraph G' v k).Adj r' y₀ := by
        rcases lt_trichotomy (v.symm y₀) j_r with hlt | heq | hgt
        · have hadj_y₀r' : G'.Adj (v (v.symm y₀)) (v j_r) := by
            simpa [hr'_eq] using hadj_G'_ry₀.symm
          have hrk_ge : k ≤ leftNeighborRank G' v j_r (v.symm y₀) := by
            by_contra! hrk_lt
            rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hrk_lt) with hlt_k1 | heq_k1
            · have hspan : (maSpanningSubgraph G' v (k - 1)).Adj r' y₀ := by
                have h := (maSpanningSubgraph_adj_of_lt G' v (k - 1) hlt).mpr ⟨hadj_y₀r', hlt_k1⟩
                simpa [hr'_eq] using h.symm
              exact hy₀_not_L_lt (mem_inter.mpr
                ⟨(mem_neighborFinset _ r' y₀).mpr hspan, (mem_prefixFinset_iff v).mpr hlt⟩)
            · have hFk_y₀ : (iteratedOrderingForest G' v (k - 1)).Adj (v (v.symm y₀)) (v j_r) :=
                (iteratedOrderingForest_adj_of_lt G' v (k - 1) hlt).mpr ⟨hadj_y₀r', heq_k1⟩
              rw [iteratedOrderingForest_def] at hFk_y₀ hadj_Fk_u
              have hy₀u : y₀ = u := by
                rw [← v.apply_symm_apply y₀,
                  orderingForest_left_neighbor_unique (maResidualGraph G' v (k - 1)) v hlt hju_lt
                    hFk_y₀ hadj_Fk_u]
              exact hu_notX (hy₀u ▸ hy₀_X)
          have h := (maResidualGraph_adj_of_lt G' v k hlt).mpr ⟨hadj_y₀r', hrk_ge⟩
          simpa [hr'_eq] using h.symm
        · exact absurd (v.symm.injective heq) hadj_G'_ry₀.ne.symm
        · have hadj_r'y₀ : G'.Adj (v j_r) (v (v.symm y₀)) := by
            simpa [hr'_eq] using hadj_G'_ry₀
          have hrk_ge : k ≤ leftNeighborRank G' v (v.symm y₀) j_r := by
            rw [leftNeighborRank_eq_setDegree_prefixFinset, v.apply_symm_apply]
            exact hy₀_deg_left
          have h := (maResidualGraph_adj_of_lt G' v k hgt).mpr ⟨hadj_r'y₀, hrk_ge⟩
          simpa [hr'_eq] using h
      have hadj_res_k1_ry₀ : (maResidualGraph G' v (k - 1)).Adj r' y₀ := by
        have h := hadj_res_ry₀
        conv at h => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), maResidualGraph_succ]
        exact h.1
      have hnreach_Fk :
          ¬ ((iteratedOrderingForest G' v (k - 1)).deleteEdges {s(r', u)}).Reachable r' y₀ :=
        not_reachable_deleteEdges_iteratedOrderingForest_of_setDegree_ge G' v
          (by omega : 1 ≤ k) hadj_G'_ry₀.ne hu_lt hru_Fk hy₀_deg_left
      let F_k' :=
        (iteratedOrderingForest G' v (k - 1)).deleteEdges {s(r', u)} ⊔ SimpleGraph.edge r' y₀
      have hMax' : IsMaximalForest (maResidualGraph G' v (k - 1)) F_k' :=
        (isMaximalForest_iteratedOrderingForest hv (k - 1)).swap_edge hru_Fk hadj_res_k1_ry₀
          hnreach_Fk
      have hFk'_le_G' : F_k' ≤ G' :=
        (isMaximalForest_iff.mp hMax').1.trans (maResidualGraph_le G' v (k - 1))
      obtain ⟨f₄, hf₄_verts, hf₄_edges⟩ :=
        extend_leaf_copy_of_insert_eq_univ hr ht huniq_t hU_univ f₀' hu_notU'
          (hfr₀' ▸ hadj_G'_ru)
      have hf₄_notX : ∀ x : W₄, f₄ x ∉ X := by
        intro x
        rcases mem_insert.mp (hf₄_verts x) with hxu | hxU'
        · exact hxu ▸ hu_notX
        · exact Finset.disjoint_left.mp hdisj_U'X hxU'
      have hdisj_span : Disjoint f₄.edgeSet (maSpanningSubgraph G' v (k - 1)).edgeSet := by
        rw [Set.disjoint_left]
        intro e he_f₄ he_span
        rcases hf₄_edges he_f₄ with he_ru | he_f₀'
        · rw [hfr₀'] at he_ru
          subst he_ru
          have hres_ru : (maResidualGraph G' v (k - 1)).Adj r' u := by
            have h := hru_Fk
            rw [iteratedOrderingForest_def] at h
            exact orderingForest_le _ v h
          exact SimpleGraph.disjoint_left.mp
            (disjoint_maResidualGraph_maSpanningSubgraph G' v (k - 1)) r' u hres_ru he_span
        · have hres_e : e ∈ (maResidualGraph G' v k).edgeSet := hf₀'_sub_res he_f₀'
          have hspan_k : e ∈ (maSpanningSubgraph G' v k).edgeSet := by
            have hle : maSpanningSubgraph G' v (k - 1) ≤ maSpanningSubgraph G' v k := by
              conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), maSpanningSubgraph_succ]
              exact le_sup_left
            exact edgeSet_mono hle he_span
          induction e using Sym2.inductionOn with
          | _ a b =>
            exact SimpleGraph.disjoint_left.mp
              (disjoint_maResidualGraph_maSpanningSubgraph G' v k) a b hres_e hspan_k
      have hdisj_Fk' : Disjoint f₄.edgeSet F_k'.edgeSet := by
        rw [Set.disjoint_left]
        intro e he_f₄ he_Fk'
        rcases hf₄_edges he_f₄ with he_ru | he_f₀'
        · rw [hfr₀'] at he_ru
          subst he_ru
          rcases he_Fk' with he_del | he_add
          · exact (deleteEdges_adj.mp he_del).2 (Set.mem_singleton s(r', u))
          · rcases (SimpleGraph.edge_adj r' y₀ r' u).mp he_add with ⟨⟨_, h1⟩ | ⟨h2, _⟩, _⟩
            · exact hu_notX (h1.symm ▸ hy₀_X)
            · exact hr'_notX (h2.symm ▸ hy₀_X)
        · induction e using Sym2.inductionOn with
          | _ a b =>
            rcases he_Fk' with he_del | he_add
            · have hres_e : s(a, b) ∈ (maResidualGraph G' v k).edgeSet := hf₀'_sub_res he_f₀'
              have hspan_k : s(a, b) ∈ (maSpanningSubgraph G' v k).edgeSet := by
                have hle : iteratedOrderingForest G' v (k - 1) ≤ maSpanningSubgraph G' v k := by
                  conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), maSpanningSubgraph_succ]
                  exact le_sup_right
                exact hle ((deleteEdges_adj.mp he_del).1)
              exact SimpleGraph.disjoint_left.mp
                (disjoint_maResidualGraph_maSpanningSubgraph G' v k) a b hres_e hspan_k
            · rcases (SimpleGraph.edge_adj r' y₀ a b).mp he_add with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
              · have hy₀_U' : y₀ ∈ U' :=
                  mem_image_of_mem_copy_edgeSet f₀' he_f₀' (Sym2.mem_mk_right a y₀)
                exact Finset.disjoint_left.mp hdisj_U'X hy₀_U' hy₀_X
              · have hy₀_U' : y₀ ∈ U' :=
                  mem_image_of_mem_copy_edgeSet f₀' he_f₀' (Sym2.mem_mk_left y₀ b)
                exact Finset.disjoint_left.mp hdisj_U'X hy₀_U' hy₀_X
      have hsup_le : maSpanningSubgraph G' v (k - 1) ⊔ F_k' ≤ G'.deleteEdges f₄.edgeSet :=
        maSpanningSubgraph_sup_le_deleteEdges G' v k hFk'_le_G' hdisj_span hdisj_Fk'
      have hcert₄ : IsLocalBiConnCert G' (G'.deleteEdges f₄.edgeSet) k :=
        ⟨(isLocalVertexConnCert_maSpanningSubgraph_sup_of_isMaximalForest hv (by omega) hMax').mono
            hsup_le (deleteEdges_le _),
          (isLocalEdgeConnCert_maSpanningSubgraph_sup_of_isMaximalForest hv (by omega) hMax').mono
            hsup_le (deleteEdges_le _)⟩
      obtain ⟨f, _, _, _, hdel_eq⟩ :=
        glue_disjoint_induce_copies hcross f₁₂₃ f₄ hf₄_notX
      refine ⟨f, ?_⟩
      rw [hdel_eq]
      exact hcert₁₂₃.trans hcert₄

/-- **Theorem 1.2 (Local $k$-(edge-)connectivity certificate version for $\omega \le 4$,
, Section 1 p. 2 & Section 3 pp. 7–8)**: if `F` is a forest of
order `m = Fintype.card W` with `ω = Nat.card F.ConnectedComponent ≤ 4` components, `ω ≤ k + 1`,
and `k + m - ω ≤ G.minDegree`, then `G` contains a copy `f : F.Copy G` such that
`G.deleteEdges f.edgeSet` is a local `k`-connectivity and local `k`-edge-connectivity certificate
of `G`. -/
theorem exists_copy_forest_isLocalBiConnCert_deleteEdges [Fintype V] [Nonempty V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W}
    (hF : F.IsAcyclic) {k : ℕ} (hω : Nat.card F.ConnectedComponent ≤ 4)
    (hk : Nat.card F.ConnectedComponent ≤ k + 1)
    (hmin : k + Fintype.card W - Nat.card F.ConnectedComponent ≤ G.minDegree) :
    ∃ f : F.Copy G, IsLocalBiConnCert G (G.deleteEdges f.edgeSet) k := by
  rcases (by omega : Nat.card F.ConnectedComponent = 0 ∨
      Nat.card F.ConnectedComponent = 1 ∨
      Nat.card F.ConnectedComponent = 2 ∨
      Nat.card F.ConnectedComponent = 3 ∨
      Nat.card F.ConnectedComponent = 4) with h0 | h1 | h2 | h3 | h4
  · exact exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_zero G F k h0
  · exact exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_one hF h1 (h1 ▸ hmin)
  · exact exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_two hF (by omega) h2 (h2 ▸ hmin)
  · exact exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_three hF (by omega) h3 (h3 ▸ hmin)
  · exact exists_copy_forest_isLocalBiConnCert_of_card_comp_eq_four hF (by omega) h4 (h4 ▸ hmin)

/-- **Theorem 1.2 (Vertex-connected version, , Section 1 p. 2 &
Section 3 pp. 7–8)**: if `G` is a `k`-connected graph, `F` is a forest of order
`m = Fintype.card W` with `ω = Nat.card F.ConnectedComponent ≤ 4` components, `ω ≤ k + 1`, and
`k + m - ω ≤ G.minDegree`, then `G` contains a subforest `f : F.Copy G` such that
`G.deleteEdges f.edgeSet` is `k`-connected. This unconditionally establishes the $\omega \le 4$
case of Conjecture 6.1 (`RemovableForestVertexConjecture`). -/
theorem exists_copy_forest_isVertexConnected_deleteEdges [Fintype V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W}
    (hF : F.IsAcyclic) {k : ℕ} (hG : G.IsVertexConnected k)
    (hω : Nat.card F.ConnectedComponent ≤ 4)
    (hk : Nat.card F.ConnectedComponent ≤ k + 1)
    (hmin : k + Fintype.card W - Nat.card F.ConnectedComponent ≤ G.minDegree) :
    ∃ f : F.Copy G, (G.deleteEdges f.edgeSet).IsVertexConnected k := by
  have := hG.nonempty
  obtain ⟨f, hcert⟩ := exists_copy_forest_isLocalBiConnCert_deleteEdges hF hω hk hmin
  exact ⟨f, hcert.isVertexConnected hG⟩

/-- **Theorem 1.2 (Edge-connected version, , Section 1 p. 2 &
Section 3 pp. 7–8)**: if `G` is a `k`-edge-connected graph (`Nonempty V`), `F` is a forest of
order `m = Fintype.card W` with `ω = Nat.card F.ConnectedComponent ≤ 4` components, `ω ≤ k + 1`,
and `k + m - ω ≤ G.minDegree`, then `G` contains a subforest `f : F.Copy G` such that
`G.deleteEdges f.edgeSet` is `k`-edge-connected. This unconditionally establishes the $\omega \le 4$
case of Conjecture 6.1 (`RemovableForestEdgeConjecture`). -/
theorem exists_copy_forest_isEdgeConnected_deleteEdges [Fintype V] [Nonempty V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W}
    (hF : F.IsAcyclic) {k : ℕ} (hG : G.IsEdgeConnected k)
    (hω : Nat.card F.ConnectedComponent ≤ 4)
    (hk : Nat.card F.ConnectedComponent ≤ k + 1)
    (hmin : k + Fintype.card W - Nat.card F.ConnectedComponent ≤ G.minDegree) :
    ∃ f : F.Copy G, (G.deleteEdges f.edgeSet).IsEdgeConnected k := by
  obtain ⟨f, hcert⟩ := exists_copy_forest_isLocalBiConnCert_deleteEdges hF hω hk hmin
  exact ⟨f, hcert.isEdgeConnected hG⟩

end Papers.arxiv_2608_03643
