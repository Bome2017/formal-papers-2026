module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Harlander, Maizie Quatrone, "Circuit
   Decomposition for Triangulations of Surfaces", arXiv:2609.02701v1,
   https://arxiv.org/abs/2609.02701v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Generation
public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Models
public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.SplitCore
public import Papers.arxiv_2609_02701.HomotopyAngle

import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.SteinitzSphere

/-!
# Combinatorial Simple Connectivity of 2-Sphere Triangulations and Vanishing of $\theta$

Elementary proof under standard Lean axioms that every combinatorial $2$-sphere triangulation `K`
(`AbstractSimplicialComplex.IsSphereTriangulation`) is combinatorially simply connected
(`SimpleGraph.IsRelSimplyConnected K.oneSkeleton (triangleCell K)`), and hence both its
combinatorial fundamental group $\pi_1(K, v_0)$ and abelianization $H_1(K)$ are trivial and the
angle homomorphism $\theta$ vanishes identically on every $3$-divisible oriented $2$-sphere
triangulation (the topological core of Corollary 1 of `arXiv:2609.02701`).

The proof follows Steinitz–Barnette corner-split generation of $2$-sphere triangulations from the
tetrahedral boundary $S^2_4$:

1. `sphereTetrahedron` is combinatorially simply connected (every pair of distinct vertices is an
   edge and every triple of distinct vertices spans a $2$-simplex).
2. `SimpleGraph.IsRelSimplyConnected K.oneSkeleton (triangleCell K)` is invariant under
   simplicial equivalence (`SimplicialEquiv`).
3. Corner splitting along a link arc preserves combinatorial simple connectivity via an explicit
   walk projection and homotopy lift between `M` and `M.cornerSplit u v₀ w₀ E₁`.
4. Induction along `IsGeneratedByCornerSplits` combined with
   `IsClosedSurfaceTriangulation.exists_irreducible_isGeneratedByCornerSplits` and
   `IsClosedSurfaceTriangulation.exists_equiv_sphereTetrahedron_of_irreducible` yields simple
   connectivity for every `IsSphereTriangulation`, and hence `thetaHom = 1`.

## Main declarations

- `isRelSimplyConnected_sphereTetrahedron`: combinatorial simple connectivity of $S^2_4$.
- `isRelSimplyConnected_of_simplicialEquiv`, `isRelSimplyConnected_iff_of_simplicialEquiv`:
  invariance of combinatorial simple connectivity under simplicial equivalences.
- `isRelSimplyConnected_cornerSplit`: preservation of combinatorial simple connectivity under
  corner splitting along a link arc.
- `isRelSimplyConnected_of_isGeneratedByCornerSplits`: preservation under finite corner-split
  generation.
- `isRelSimplyConnected_of_isSphereTriangulation`: every combinatorial $2$-sphere triangulation is
  combinatorially simply connected.
- `subsingleton_combPi1_of_isSphereTriangulation`,
  `subsingleton_abelianization_combPi1_of_isSphereTriangulation`,
  `closedWalkAngleMod3_eq_zero_of_isSphereTriangulation`,
  `thetaHom_eq_one_of_isSphereTriangulation`,
  `thetaAbelianizationHom_eq_one_of_isSphereTriangulation`: vanishing of $\pi_1$, $H_1$, and
  $\theta$ on $2$-sphere triangulations.

## Source correspondence

- Corollary 1 topological step ($H_1(S) = 0 \implies \theta = 0$,
  `main.tex`, lines 279--284):
  `isRelSimplyConnected_of_isSphereTriangulation`,
  `subsingleton_abelianization_combPi1_of_isSphereTriangulation`,
  `thetaHom_eq_one_of_isSphereTriangulation`,
  `thetaAbelianizationHom_eq_one_of_isSphereTriangulation`.
-/

public section

namespace Papers.arxiv_2609_02701

open AbstractSimplicialComplex SimpleGraph

/-! ### 1. Base Case: Combinatorial Simple Connectivity of $S^2_4$ -/

section TetrahedronBase

private lemma sphereTetrahedron_adj_of_ne {a b : Fin 4} (hab : a ≠ b) :
    sphereTetrahedron.oneSkeleton.Adj a b := by
  refine oneSkeleton_adj.mpr ⟨hab, ?_⟩
  rw [sphereTetrahedron_def, mem_standardSuccSimplexBoundary_iff]
  refine ⟨Finset.insert_nonempty a {b}, Finset.ssubset_univ_iff.mpr fun hu ↦ ?_⟩
  have hc := congrArg Finset.card hu
  rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin] at hc
  omega

private lemma sphereTetrahedron_mem_triple (a b c : Fin 4) :
    ({a, b, c} : Finset (Fin 4)) ∈ sphereTetrahedron := by
  rw [sphereTetrahedron_def, mem_standardSuccSimplexBoundary_iff]
  refine ⟨Finset.insert_nonempty a {b, c}, Finset.ssubset_univ_iff.mpr fun hu ↦ ?_⟩
  have hle : ({a, b, c} : Finset (Fin 4)).card ≤ 3 :=
    (Finset.card_insert_le a {b, c}).trans (Nat.succ_le_succ
      ((Finset.card_insert_le b {c}).trans (by simp)))
  rw [hu, Finset.card_univ, Fintype.card_fin] at hle
  omega

private def tetraCanon (a b : Fin 4) : sphereTetrahedron.oneSkeleton.Walk a b :=
  if h : a = b then h ▸ .nil else .cons (sphereTetrahedron_adj_of_ne h) .nil

private lemma tetraCanon_step (a : Fin 4) {x y : Fin 4}
    (hxy : sphereTetrahedron.oneSkeleton.Adj x y) :
    ((tetraCanon a x).append (.cons hxy .nil)).RelHomotopic (triangleCell sphereTetrahedron)
      (tetraCanon a y) := by
  by_cases hax : a = x
  · subst hax
    have hay : a ≠ y := hxy.ne
    simp only [tetraCanon, ↓reduceDIte, hay, Walk.nil_append]
    exact .refl _
  · by_cases hay : a = y
    · subst hay
      simp only [tetraCanon, hax, ↓reduceDIte]
      simpa [Walk.cons_append] using Walk.RelHomotopic.cancel_backtrack
        (C := triangleCell sphereTetrahedron) (.nil : sphereTetrahedron.oneSkeleton.Walk a a)
        (sphereTetrahedron_adj_of_ne hax) .nil
    · simp only [tetraCanon, hax, hay, ↓reduceDIte]
      exact (relHomotopic_reroute_triangle (.nil : sphereTetrahedron.oneSkeleton.Walk a a)
        (sphereTetrahedron_adj_of_ne hay) (sphereTetrahedron_adj_of_ne hax) hxy
        ⟨{a, y, x}, sphereTetrahedron_mem_triple a y x, by simp⟩ .nil).symm

private lemma tetraCanon_append_walk (a : Fin 4) {x y : Fin 4}
    (p : sphereTetrahedron.oneSkeleton.Walk x y) :
    ((tetraCanon a x).append p).RelHomotopic (triangleCell sphereTetrahedron) (tetraCanon a y) := by
  induction p with
  | nil => simpa using Walk.RelHomotopic.refl _
  | @cons x z y hxz q ih =>
    rw [show (tetraCanon a x).append (.cons hxz q) =
      ((tetraCanon a x).append (.cons hxz .nil)).append q by
      rw [← Walk.append_assoc]; rfl]
    exact ((tetraCanon_step a hxz).append_right q).trans ih

/-- The tetrahedral $2$-sphere triangulation $S^2_4$ is combinatorially simply connected. -/
theorem isRelSimplyConnected_sphereTetrahedron :
    SimpleGraph.IsRelSimplyConnected sphereTetrahedron.oneSkeleton
      (triangleCell sphereTetrahedron) := by
  have hconn : sphereTetrahedron.oneSkeleton.Connected :=
    (isSphereTriangulation_iff.mp
      isSphereTriangulation_sphereTetrahedron).1.isSurfaceTriangulation.oneSkeleton_connected
  refine isRelSimplyConnected_of_connected_basepoint _ _ hconn 0 fun w ↦ ?_
  simpa [tetraCanon] using tetraCanon_append_walk 0 w

end TetrahedronBase

/-! ### 2. Invariance under Simplicial Equivalence -/

section SimplicialEquivInvariance

/-- Combinatorial simple connectivity of `(K.oneSkeleton, triangleCell K)` transports along any
simplicial equivalence `K ≃ L`. -/
theorem isRelSimplyConnected_of_simplicialEquiv {ι κ : Type*}
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (hK : SimpleGraph.IsRelSimplyConnected K.oneSkeleton (triangleCell K)) :
    SimpleGraph.IsRelSimplyConnected L.oneSkeleton (triangleCell L) := by
  let eG : K.oneSkeleton ≃g L.oneSkeleton :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} ↦ oneSkeleton_adj_iff_of_simplicialEquiv e a b }
  refine hK.of_iso eG fun {v} c hc ↦ ?_
  obtain ⟨u, w, hvu, huw, hwv, ⟨σ, hσK, hσset⟩, rfl⟩ := triangleCell_iff.mp hc
  have hmem : σ.map e.toEquiv.toEmbedding ∈ L := (e.map_mem_iff σ).mpr hσK
  have hset : ((σ.map e.toEquiv.toEmbedding : Finset κ) : Set κ) = {e v, e u, e w} := by
    rw [Finset.coe_map, hσset]
    simp [Set.image_insert_eq]
  exact triangleCell.mk (eG.map_rel_iff.mpr hvu) (eG.map_rel_iff.mpr huw)
    (eG.map_rel_iff.mpr hwv) ⟨σ.map e.toEquiv.toEmbedding, hmem, hset⟩

/-- Simplicial equivalence preserves combinatorial simple connectivity bidirectionally. -/
theorem isRelSimplyConnected_iff_of_simplicialEquiv {ι κ : Type*}
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    SimpleGraph.IsRelSimplyConnected L.oneSkeleton (triangleCell L) ↔
      SimpleGraph.IsRelSimplyConnected K.oneSkeleton (triangleCell K) :=
  ⟨isRelSimplyConnected_of_simplicialEquiv e.symm, isRelSimplyConnected_of_simplicialEquiv e⟩

end SimplicialEquivInvariance

/-! ### 3. Preservation under Corner Splitting -/

section CornerSplitPreservation

private lemma eq_rec_walk_append {V : Type*} {G : SimpleGraph V} {x y z w : V}
    (h : x = y) (p : G.Walk y z) (q : G.Walk z w) :
    (h ▸ p).append q = h ▸ (p.append q) := by
  subst h; rfl

/-- Projection `Option α → α` collapsing the split vertex pair `{none, some v₀}` back to `v₀`. -/
private def splitProj {α : Type*} (v₀ : α) : Option α → α
  | none => v₀
  | some x => x

private lemma cornerSplit_adj_none_v {α : Type*} (M : AbstractSimplicialComplex α)
    (u v₀ w₀ : α) (E₁ : Set (Finset α)) :
    (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj none (some v₀) := by
  classical
  refine oneSkeleton_adj.mpr ⟨by simp, mem_cornerSplit_iff.mpr
    ⟨Finset.insert_nonempty _ _, Or.inr (Or.inl ?_)⟩⟩
  intro x hx
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl <;> simp

private lemma cornerSplit_adj_of_ne_v {α : Type*} {M : AbstractSimplicialComplex α}
    (hM : M.IsSurfaceTriangulation) {u v₀ w₀ : α} {E₁ : Set (Finset α)}
    {x y : α} (hxy : M.oneSkeleton.Adj x y) (hxv : x ≠ v₀) (hyv : y ≠ v₀) :
    (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj (some x) (some y) := by
  classical
  obtain ⟨hxyne, hpair⟩ := oneSkeleton_adj.mp hxy
  obtain ⟨τ, hτ, hsub, hcard⟩ := hM.isPure_two.exists_coface hpair
  refine oneSkeleton_adj.mpr ⟨by simp [hxyne], mem_cornerSplit_iff.mpr
    ⟨Finset.insert_nonempty _ _, ?_⟩⟩
  by_cases hvτ : v₀ ∈ τ
  · have her : τ.erase v₀ ∈ M.vertexLink v₀ := mem_vertexLink_iff.mpr
      ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvτ, hcard]; omega),
       Finset.notMem_erase v₀ τ, by rwa [Finset.insert_erase hvτ]⟩
    have herc : (τ.erase v₀).card = 2 := by rw [Finset.card_erase_of_mem hvτ, hcard]
    have hxτ : x ∈ τ.erase v₀ :=
      Finset.mem_erase.mpr ⟨hxv, hsub (Finset.mem_insert_self x {y})⟩
    have hyτ : y ∈ τ.erase v₀ :=
      Finset.mem_erase.mpr ⟨hyv, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
    by_cases h1 : τ.erase v₀ ∈ E₁
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨τ.erase v₀, h1, her, herc, fun z hz ↦ ?_⟩))))
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact Set.mem_insert_of_mem _ ⟨x, hxτ, rfl⟩
      · exact Set.mem_insert_of_mem _ ⟨y, hyτ, rfl⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨τ.erase v₀, h1, her, herc, fun z hz ↦ ?_⟩))))
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact Set.mem_insert_of_mem _ ⟨x, hxτ, rfl⟩
      · exact Set.mem_insert_of_mem _ ⟨y, hyτ, rfl⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨τ, hτ, hcard, hvτ, fun z hz ↦ ?_⟩)))
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨x, hsub (Finset.mem_insert_self x {y}), rfl⟩
    · exact ⟨y, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)), rfl⟩

private lemma cornerSplit_adj_none_of_not_adj_some {α : Type*} {M : AbstractSimplicialComplex α}
    (hM : M.IsSurfaceTriangulation) {u v₀ w₀ : α} {E₁ : Set (Finset α)}
    {y : α} (hvy : M.oneSkeleton.Adj v₀ y)
    (hnot : ¬ (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj (some v₀) (some y)) :
    (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj none (some y) := by
  classical
  obtain ⟨hvyne, hpair⟩ := oneSkeleton_adj.mp hvy
  obtain ⟨τ, hτ, hsub, hcard⟩ := hM.isPure_two.exists_coface hpair
  have hvτ : v₀ ∈ τ := hsub (Finset.mem_insert_self v₀ {y})
  have hyτ : y ∈ τ.erase v₀ := Finset.mem_erase.mpr
    ⟨hvyne.symm, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
  have her : τ.erase v₀ ∈ M.vertexLink v₀ := mem_vertexLink_iff.mpr
    ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvτ, hcard]; omega),
     Finset.notMem_erase v₀ τ, by rwa [Finset.insert_erase hvτ]⟩
  have herc : (τ.erase v₀).card = 2 := by rw [Finset.card_erase_of_mem hvτ, hcard]
  by_cases h1 : τ.erase v₀ ∈ E₁
  · refine oneSkeleton_adj.mpr ⟨by simp, mem_cornerSplit_iff.mpr ⟨Finset.insert_nonempty _ _,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨τ.erase v₀, h1, her, herc, fun z hz ↦ ?_⟩))))⟩⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨y, hyτ, rfl⟩
  · exfalso
    refine hnot (oneSkeleton_adj.mpr ⟨by simp [hvyne], mem_cornerSplit_iff.mpr
      ⟨Finset.insert_nonempty _ _,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨τ.erase v₀, h1, her, herc, fun z hz ↦ ?_⟩))))⟩⟩)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨y, hyτ, rfl⟩

private lemma cornerSplit_eq_v_of_not_adj_some {α : Type*} {M : AbstractSimplicialComplex α}
    (hM : M.IsSurfaceTriangulation) {u v₀ w₀ : α} {E₁ : Set (Finset α)}
    {x y : α} (hxy : M.oneSkeleton.Adj x y)
    (hnot : ¬ (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj (some x) (some y)) (hxv : x ≠ v₀) :
    y = v₀ := by
  by_contra hyv
  exact hnot (cornerSplit_adj_of_ne_v hM hxy hxv hyv)

private lemma cornerSplit_mem_none_v_of_both_adj {α : Type*} [DecidableEq α]
    {M : AbstractSimplicialComplex α} {u v₀ w₀ : α} {E₁ : Set (Finset α)}
    (harc : IsLinkArc (M.vertexLink v₀) u w₀ E₁) {y : α} (hyv : y ≠ v₀)
    (hny : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj none (some y))
    (hvy : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj (some v₀) (some y)) :
    ({none, some v₀, some y} : Finset (Option α)) ∈ M.cornerSplit u v₀ w₀ E₁ := by
  obtain ⟨-, -, L₁, L₂, -, -, -, -, hinter, hE₁, hunion, -⟩ := isLinkArc_iff.mp harc
  have hy_cases : y = u ∨ y = w₀ := by
    have h1 : y = u ∨ y = w₀ ∨ y ∈ L₁.vertices := by
      have hm := (oneSkeleton_adj.mp hny).2
      rcases (mem_cornerSplit_iff.mp hm).2 with hc1 | hsub | hsub | ⟨_, _, _, _, hsub⟩ |
        ⟨e, he1, _, _, hsub⟩ | ⟨_, _, _, _, hsub⟩
      · rw [Finset.card_pair (by simp)] at hc1; omega
      · have hy' : some y ∈ ({none, some v₀, some u} : Set (Option α)) := hsub (by simp)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq,
          false_or] at hy'
        exact Or.inl (hy'.resolve_left hyv)
      · have hy' : some y ∈ ({none, some v₀, some w₀} : Set (Option α)) := hsub (by simp)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq,
          false_or] at hy'
        exact Or.inr (Or.inl (hy'.resolve_left hyv))
      · obtain ⟨_, _, hcon⟩ := hsub (by simp : (none : Option α) ∈ _); simp at hcon
      · rcases hsub (by simp : (some y : Option α) ∈ _) with hcon | ⟨b, hb, hby⟩
        · simp at hcon
        · have hy_e : y ∈ e := Option.some_injective _ hby ▸ hb
          have heL₁ : e ∈ L₁.faces := (hE₁ ▸ he1).1
          exact Or.inr (Or.inr (PreAbstractSimplicialComplex.mem_vertices_of_mem heL₁ hy_e))
      · rcases hsub (by simp : (none : Option α) ∈ _) with hcon | ⟨_, _, hcon⟩ <;> simp at hcon
    have h2 : y = u ∨ y = w₀ ∨ y ∈ L₂.vertices := by
      have hm := (oneSkeleton_adj.mp hvy).2
      rcases (mem_cornerSplit_iff.mp hm).2 with hc1 | hsub | hsub | ⟨τ, _, _, hvτ, hsub⟩ |
        ⟨e, _, helk, _, hsub⟩ | ⟨e, hnot1, helk, hc2, hsub⟩
      · rw [Finset.card_pair (by simp [hyv.symm])] at hc1; omega
      · have hy' : some y ∈ ({none, some v₀, some u} : Set (Option α)) := hsub (by simp)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq,
          false_or] at hy'
        exact Or.inl (hy'.resolve_left hyv)
      · have hy' : some y ∈ ({none, some v₀, some w₀} : Set (Option α)) := hsub (by simp)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq,
          false_or] at hy'
        exact Or.inr (Or.inl (hy'.resolve_left hyv))
      · obtain ⟨b, hb, hbv⟩ := hsub (by simp : (some v₀ : Option α) ∈ _)
        exact (hvτ (Option.some_injective _ hbv ▸ hb)).elim
      · rcases hsub (by simp : (some v₀ : Option α) ∈ _) with hcon | ⟨b, hb, hbv⟩
        · simp at hcon
        · exact ((mem_vertexLink_iff.mp helk).2.1 (Option.some_injective _ hbv ▸ hb)).elim
      · rcases hsub (by simp : (some y : Option α) ∈ _) with hcon | ⟨b, hb, hby⟩
        · exact (hyv (Option.some_injective _ hcon)).elim
        · have hy_e : y ∈ e := Option.some_injective _ hby ▸ hb
          have heU : e ∈ {f ∈ L₁.faces | f.card = 2} ∪ {f ∈ L₂.faces | f.card = 2} :=
            hunion ▸ ⟨helk, hc2⟩
          have heL₂ : e ∈ L₂.faces := (heU.resolve_left (hE₁ ▸ hnot1)).1
          exact Or.inr (Or.inr (PreAbstractSimplicialComplex.mem_vertices_of_mem heL₂ hy_e))
    rcases h1 with rfl | rfl | hy1
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases h2 with rfl | rfl | hy2
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hm : y ∈ ({u, w₀} : Set α) := hinter ▸ Set.mem_inter hy1 hy2
        exact hm.elim Or.inl Or.inr
  rw [cornerSplit_eq_splitComplex, mem_splitComplex_none_v_t hyv]
  rcases hy_cases with rfl | rfl <;> simp

private lemma splitProj_adj {α : Type*} {M : AbstractSimplicialComplex α}
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} (harc : IsLinkArc (M.vertexLink v₀) u w₀ E₁)
    {a b : Option α} (hab : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj a b)
    (hne : splitProj v₀ a ≠ splitProj v₀ b) :
    M.oneSkeleton.Adj (splitProj v₀ a) (splitProj v₀ b) := by
  classical
  obtain ⟨_, hvu, hvw⟩ := isCorner_iff.mp harc.isCorner
  obtain ⟨habne, hpair⟩ := oneSkeleton_adj.mp hab
  have hproj_sub : ∀ {S : Finset α}, (∀ z ∈ ({a, b} : Finset (Option α)), splitProj v₀ z ∈ S) →
      ({splitProj v₀ a, splitProj v₀ b} : Finset α) ⊆ S := by
    intro S hS x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hS a (by simp)
    · exact hS b (by simp)
  rcases (mem_cornerSplit_iff.mp hpair).2 with hc1 | hsub | hsub | ⟨τ, hτ, _, _, hsub⟩ |
    ⟨e, _, helk, _, hsub⟩ | ⟨e, _, helk, _, hsub⟩
  · rw [Finset.card_pair habne] at hc1; omega
  · have hmem : ∀ z ∈ ({a, b} : Finset (Option α)), splitProj v₀ z = v₀ ∨ splitProj v₀ z = u := by
      intro z hz
      have hz' : z ∈ ({none, some v₀, some u} : Set (Option α)) := hsub (Finset.mem_coe.mpr hz)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
      rcases hz' with rfl | rfl | rfl <;> simp [splitProj]
    rcases hmem a (by simp) with ha | ha <;> rcases hmem b (by simp) with hb | hb
    · exact (hne (ha.trans hb.symm)).elim
    · rw [ha, hb]; exact hvu
    · rw [ha, hb]; exact hvu.symm
    · exact (hne (ha.trans hb.symm)).elim
  · have hmem : ∀ z ∈ ({a, b} : Finset (Option α)), splitProj v₀ z = v₀ ∨ splitProj v₀ z = w₀ := by
      intro z hz
      have hz' : z ∈ ({none, some v₀, some w₀} : Set (Option α)) := hsub (Finset.mem_coe.mpr hz)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
      rcases hz' with rfl | rfl | rfl <;> simp [splitProj]
    rcases hmem a (by simp) with ha | ha <;> rcases hmem b (by simp) with hb | hb
    · exact (hne (ha.trans hb.symm)).elim
    · rw [ha, hb]; exact hvw
    · rw [ha, hb]; exact hvw.symm
    · exact (hne (ha.trans hb.symm)).elim
  · refine oneSkeleton_adj.mpr ⟨hne, (M.isRelLowerSet_faces hτ).2 ?_ (Finset.insert_nonempty _ _)⟩
    refine hproj_sub fun z hz ↦ ?_
    obtain ⟨y, hy, rfl⟩ := hsub (Finset.mem_coe.mpr hz)
    exact hy
  · have hins : insert v₀ e ∈ M := (mem_vertexLink_iff.mp helk).2.2
    refine oneSkeleton_adj.mpr ⟨hne, (M.isRelLowerSet_faces hins).2 ?_ (Finset.insert_nonempty _ _)⟩
    refine hproj_sub fun z hz ↦ ?_
    rcases hsub (Finset.mem_coe.mpr hz) with rfl | ⟨y, hy, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hy
  · have hins : insert v₀ e ∈ M := (mem_vertexLink_iff.mp helk).2.2
    refine oneSkeleton_adj.mpr ⟨hne, (M.isRelLowerSet_faces hins).2 ?_ (Finset.insert_nonempty _ _)⟩
    refine hproj_sub fun z hz ↦ ?_
    rcases hsub (Finset.mem_coe.mpr hz) with rfl | ⟨y, hy, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hy

/-- Projection of a walk in `M.cornerSplit u v₀ w₀ E₁` to a walk in `M`. -/
private def splitProjWalk {α : Type*} [DecidableEq α] {M : AbstractSimplicialComplex α}
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} (harc : IsLinkArc (M.vertexLink v₀) u w₀ E₁) :
    ∀ {a b : Option α}, (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Walk a b →
      M.oneSkeleton.Walk (splitProj v₀ a) (splitProj v₀ b)
  | _, _, .nil => .nil
  | a, _, @Walk.cons _ _ _ c _ hab p =>
      if h : splitProj v₀ a = splitProj v₀ c then
        h ▸ splitProjWalk harc p
      else
        .cons (splitProj_adj harc hab h) (splitProjWalk harc p)

private lemma splitProjWalk_append {α : Type*} [DecidableEq α] {M : AbstractSimplicialComplex α}
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} (harc : IsLinkArc (M.vertexLink v₀) u w₀ E₁)
    {a b c : Option α} (p : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Walk a b)
    (q : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Walk b c) :
    splitProjWalk harc (p.append q) = (splitProjWalk harc p).append (splitProjWalk harc q) := by
  induction p with
  | nil => rfl
  | @cons a d b hab p' ih =>
    simp only [Walk.cons_append, splitProjWalk]
    split_ifs with h
    · rw [ih, eq_rec_walk_append h]
    · rw [ih]; rfl

/-- Lift of a single edge of `M` into `M.cornerSplit u v₀ w₀ E₁` (using `some v₀ → none → some y`
when the direct edge `{some v₀, some y}` is absent). -/
private noncomputable def splitLiftEdge {α : Type*}
    {M : AbstractSimplicialComplex α} (hM : M.IsSurfaceTriangulation)
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} {x y : α} (hxy : M.oneSkeleton.Adj x y) :
    (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Walk (some x) (some y) :=
  let _ := Classical.propDecidable
  if h : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj (some x) (some y) then
    .cons h .nil
  else if hx : x = v₀ then
    have h1 : M.oneSkeleton.Adj v₀ y := hx ▸ hxy
    have h2 : ¬ (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj (some v₀) (some y) :=
      fun h' ↦ h (by rw [hx]; exact h')
    have hny : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj none (some y) :=
      cornerSplit_adj_none_of_not_adj_some hM h1 h2
    (Walk.cons (cornerSplit_adj_none_v M u v₀ w₀ E₁).symm (.cons hny .nil)).copy
      (congrArg some hx.symm) rfl
  else
    have hy : y = v₀ := cornerSplit_eq_v_of_not_adj_some hM hxy h hx
    have h1 : M.oneSkeleton.Adj v₀ x := hy ▸ hxy.symm
    have h2 : ¬ (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj (some v₀) (some x) :=
      fun h' ↦ h (by rw [hy]; exact h'.symm)
    have hnx : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj none (some x) :=
      cornerSplit_adj_none_of_not_adj_some hM h1 h2
    (Walk.cons hnx.symm (.cons (cornerSplit_adj_none_v M u v₀ w₀ E₁) .nil)).copy rfl
      (congrArg some hy.symm)

private lemma splitLiftEdge_of_adj {α : Type*} {M : AbstractSimplicialComplex α}
    (hM : M.IsSurfaceTriangulation) {u v₀ w₀ : α} {E₁ : Set (Finset α)}
    {x y : α} (hxy : M.oneSkeleton.Adj x y)
    (h : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj (some x) (some y)) :
    splitLiftEdge hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) hxy = .cons h .nil := by
  simp only [splitLiftEdge, h, ↓reduceDIte]

private lemma splitLiftEdge_symm {α : Type*} {M : AbstractSimplicialComplex α}
    (hM : M.IsSurfaceTriangulation) {u v₀ w₀ : α} {E₁ : Set (Finset α)}
    {x y : α} (hxy : M.oneSkeleton.Adj x y) :
    splitLiftEdge hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) hxy.symm =
      (splitLiftEdge hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) hxy).reverse := by
  by_cases h : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj (some x) (some y)
  · simp only [splitLiftEdge, h, h.symm, ↓reduceDIte, Walk.reverse_cons, Walk.reverse_nil,
      Walk.nil_append]
  · have h' : ¬ (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj (some y) (some x) :=
      fun hs ↦ h hs.symm
    by_cases hx : x = v₀
    · subst hx
      have hy : y ≠ x := hxy.ne.symm
      simp only [splitLiftEdge, h, h', hy, ↓reduceDIte, Walk.copy_rfl_rfl, Walk.reverse_cons,
        Walk.reverse_nil, Walk.nil_append, Walk.cons_append]
    · have hy : y = v₀ := cornerSplit_eq_v_of_not_adj_some hM hxy h hx
      subst hy
      simp only [splitLiftEdge, h, h', hx, ↓reduceDIte, Walk.copy_rfl_rfl, Walk.reverse_cons,
        Walk.reverse_nil, Walk.nil_append, Walk.cons_append]

/-- Lift of a walk in `M` into `M.cornerSplit u v₀ w₀ E₁` by concatenating lifted edges. -/
private noncomputable def splitLiftWalk {α : Type*}
    {M : AbstractSimplicialComplex α} (hM : M.IsSurfaceTriangulation)
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} :
    ∀ {x y : α}, M.oneSkeleton.Walk x y →
      (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Walk (some x) (some y)
  | _, _, .nil => .nil
  | _, _, .cons h p =>
      (splitLiftEdge hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) h).append
        (splitLiftWalk hM p)

private lemma splitLiftWalk_append {α : Type*} {M : AbstractSimplicialComplex α}
    (hM : M.IsSurfaceTriangulation) {u v₀ w₀ : α} {E₁ : Set (Finset α)} {x y z : α}
    (p : M.oneSkeleton.Walk x y) (q : M.oneSkeleton.Walk y z) :
    splitLiftWalk hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) (p.append q) =
      (splitLiftWalk hM p).append (splitLiftWalk hM q) := by
  induction p with
  | nil => rfl
  | cons h p' ih => simp only [Walk.cons_append, splitLiftWalk, ih, Walk.append_assoc]

private lemma splitLiftEdge_v_homotopic_via_none {α : Type*}
    {M : AbstractSimplicialComplex α} (hM : M.IsSurfaceTriangulation)
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} (harc : IsLinkArc (M.vertexLink v₀) u w₀ E₁) {y : α}
    (hvy : M.oneSkeleton.Adj v₀ y)
    (hny : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj none (some y)) :
    (splitLiftEdge hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) hvy).RelHomotopic
      (triangleCell (M.cornerSplit u v₀ w₀ E₁))
      (.cons (cornerSplit_adj_none_v M u v₀ w₀ E₁).symm (.cons hny .nil)) := by
  classical
  by_cases h : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj (some v₀) (some y)
  · rw [splitLiftEdge_of_adj hM hvy h]
    have htri := cornerSplit_mem_none_v_of_both_adj harc hvy.ne.symm hny h
    exact relHomotopic_reroute_triangle
      (.nil : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Walk (some v₀) (some v₀))
      h (cornerSplit_adj_none_v M u v₀ w₀ E₁).symm hny
      ⟨{none, some v₀, some y}, htri, by ext z; simp; tauto⟩ .nil
  · simp only [splitLiftEdge, h, ↓reduceDIte, Walk.copy_rfl_rfl]
    exact .refl _

private lemma splitLiftEdge_to_v_homotopic_via_none {α : Type*}
    {M : AbstractSimplicialComplex α} (hM : M.IsSurfaceTriangulation)
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} (harc : IsLinkArc (M.vertexLink v₀) u w₀ E₁) {y : α}
    (hyv : M.oneSkeleton.Adj y v₀)
    (hny : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj none (some y)) :
    (splitLiftEdge hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) hyv).RelHomotopic
      (triangleCell (M.cornerSplit u v₀ w₀ E₁))
      (.cons hny.symm (.cons (cornerSplit_adj_none_v M u v₀ w₀ E₁) .nil)) := by
  have hrev := (splitLiftEdge_v_homotopic_via_none hM harc hyv.symm hny).reverse
  rw [← splitLiftEdge_symm hM hyv.symm] at hrev
  simpa using hrev

private lemma splitLift_triangle_at_v {α : Type*} [DecidableEq α]
    {M : AbstractSimplicialComplex α} (hM : M.IsSurfaceTriangulation)
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} (harc : IsLinkArc (M.vertexLink v₀) u w₀ E₁) {b d : α}
    (hvb : M.oneSkeleton.Adj v₀ b) (hbd : M.oneSkeleton.Adj b d) (hdv : M.oneSkeleton.Adj d v₀)
    (hmem : ({v₀, b, d} : Finset α) ∈ M) :
    ((splitLiftEdge hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) hvb).append
      ((splitLiftEdge hM hbd).append (splitLiftEdge hM hdv))).RelHomotopic
      (triangleCell (M.cornerSplit u v₀ w₀ E₁)) .nil := by
  let K' := M.cornerSplit u v₀ w₀ E₁
  have hbd' : K'.oneSkeleton.Adj (some b) (some d) :=
    cornerSplit_adj_of_ne_v hM hbd hvb.ne.symm hdv.ne
  rw [splitLiftEdge_of_adj hM hbd hbd']
  by_cases h1 : ({b, d} : Finset α) ∈ E₁
  · have htri : ({none, some b, some d} : Finset (Option α)) ∈ K' := by
      change ({none, some b, some d} : Finset (Option α)) ∈ M.cornerSplit u v₀ w₀ E₁
      rw [cornerSplit_eq_splitComplex, mem_splitComplex_none_xy hbd.ne hvb.ne hdv.ne.symm]
      exact ⟨h1, hmem⟩
    have hnb : K'.oneSkeleton.Adj none (some b) := oneSkeleton_adj.mpr ⟨by simp,
      (K'.isRelLowerSet_faces htri).2 (by intro x hx; simp at hx ⊢; tauto)
        (Finset.insert_nonempty _ _)⟩
    have hnd : K'.oneSkeleton.Adj none (some d) := oneSkeleton_adj.mpr ⟨by simp,
      (K'.isRelLowerSet_faces htri).2 (by intro x hx; simp at hx ⊢; tauto)
        (Finset.insert_nonempty _ _)⟩
    have hL1 := splitLiftEdge_v_homotopic_via_none hM harc hvb hnb
    have hL3 := splitLiftEdge_to_v_homotopic_via_none hM harc hdv hnd
    have hcomb := hL1.append
      ((Walk.RelHomotopic.refl (C := triangleCell K') (.cons hbd' .nil)).append hL3)
    refine hcomb.trans ?_
    let c : K'.oneSkeleton.Walk none none := .cons hnb (.cons hbd' (.cons hnd.symm .nil))
    have hc : triangleCell K' c := triangleCell_of_mem hnb hbd' hnd.symm htri
    let p : K'.oneSkeleton.Walk (some v₀) none :=
      .cons (cornerSplit_adj_none_v M u v₀ w₀ E₁).symm .nil
    simpa [p, c, Walk.cons_append] using Walk.relHomotopic_nil_of_conj_cell p hc
  · have htri : ({some v₀, some b, some d} : Finset (Option α)) ∈ K' := by
      change ({some v₀, some b, some d} : Finset (Option α)) ∈ M.cornerSplit u v₀ w₀ E₁
      rw [cornerSplit_eq_splitComplex, mem_splitComplex_v_xy hbd.ne hvb.ne hdv.ne.symm]
      exact ⟨h1, hmem⟩
    have hvb' : K'.oneSkeleton.Adj (some v₀) (some b) := oneSkeleton_adj.mpr ⟨by simp [hvb.ne],
      (K'.isRelLowerSet_faces htri).2 (by intro x hx; simp at hx ⊢; tauto)
        (Finset.insert_nonempty _ _)⟩
    have hdv' : K'.oneSkeleton.Adj (some d) (some v₀) := oneSkeleton_adj.mpr ⟨by simp [hdv.ne],
      (K'.isRelLowerSet_faces htri).2 (by intro x hx; simp at hx ⊢; tauto)
        (Finset.insert_nonempty _ _)⟩
    rw [splitLiftEdge_of_adj hM hvb hvb', splitLiftEdge_of_adj hM hdv hdv']
    exact Walk.relHomotopic_nil_of_cell (triangleCell_of_mem hvb' hbd' hdv' htri)

private lemma splitLiftWalk_triangleCell {α : Type*}
    {M : AbstractSimplicialComplex α} (hM : M.IsSurfaceTriangulation)
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} (harc : IsLinkArc (M.vertexLink v₀) u w₀ E₁)
    {a : α} {c : M.oneSkeleton.Walk a a} (hc : triangleCell M c) :
    (splitLiftWalk hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) c).RelHomotopic
      (triangleCell (M.cornerSplit u v₀ w₀ E₁)) .nil := by
  classical
  obtain ⟨b, d, hab, hbd, hda, ⟨σ, hσM, hσset⟩, rfl⟩ := triangleCell_iff.mp hc
  have hmem : ({a, b, d} : Finset α) ∈ M :=
    (Finset.coe_inj.mp (by simpa using hσset) : σ = {a, b, d}) ▸ hσM
  change ((splitLiftEdge hM hab).append
    ((splitLiftEdge hM hbd).append ((splitLiftEdge hM hda).append .nil))).RelHomotopic
    (triangleCell (M.cornerSplit u v₀ w₀ E₁)) .nil
  rw [Walk.append_nil]
  by_cases ha : a = v₀
  · subst ha; exact splitLift_triangle_at_v hM harc hab hbd hda hmem
  · by_cases hb : b = v₀
    · subst hb
      have hmem' : ({b, d, a} : Finset α) ∈ M :=
        (show ({b, d, a} : Finset α) = {a, b, d} by ext z; simp; tauto) ▸ hmem
      have hrot := splitLift_triangle_at_v hM harc hbd hda hab hmem'
      rw [Walk.append_assoc] at hrot
      exact Walk.relHomotopic_nil_of_append_swap hrot
    · by_cases hd : d = v₀
      · subst hd
        have hmem' : ({d, a, b} : Finset α) ∈ M :=
          (show ({d, a, b} : Finset α) = {a, b, d} by ext z; simp; tauto) ▸ hmem
        have hrot := splitLift_triangle_at_v hM harc hda hab hbd hmem'
        have hswap := Walk.relHomotopic_nil_of_append_swap hrot
        rwa [← Walk.append_assoc] at hswap
      · have hab' := cornerSplit_adj_of_ne_v hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) hab ha hb
        have hbd' := cornerSplit_adj_of_ne_v hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) hbd hb hd
        have hda' := cornerSplit_adj_of_ne_v hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) hda hd ha
        rw [splitLiftEdge_of_adj hM hab hab', splitLiftEdge_of_adj hM hbd hbd',
          splitLiftEdge_of_adj hM hda hda']
        have htri : ({some a, some b, some d} : Finset (Option α)) ∈ M.cornerSplit u v₀ w₀ E₁ := by
          rw [cornerSplit_eq_splitComplex,
            mem_splitComplex_xyz hab.ne hda.ne.symm hbd.ne (Ne.symm ha) (Ne.symm hb) (Ne.symm hd)]
          exact hmem
        exact Walk.relHomotopic_nil_of_cell (triangleCell_of_mem hab' hbd' hda' htri)

private lemma splitLiftWalk_relHomotopic {α : Type*}
    {M : AbstractSimplicialComplex α} (hM : M.IsSurfaceTriangulation)
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} (harc : IsLinkArc (M.vertexLink v₀) u w₀ E₁)
    {x y : α} {w₁ w₂ : M.oneSkeleton.Walk x y} (h : w₁.RelHomotopic (triangleCell M) w₂) :
    (splitLiftWalk hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) w₁).RelHomotopic
      (triangleCell (M.cornerSplit u v₀ w₀ E₁)) (splitLiftWalk hM w₂) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cancel_backtrack p hadj q =>
    rw [splitLiftWalk_append, splitLiftWalk_append]
    change ((splitLiftWalk hM p).append
      ((splitLiftEdge hM hadj).append
        ((splitLiftEdge hM hadj.symm).append (splitLiftWalk hM q)))).RelHomotopic _ _
    rw [splitLiftEdge_symm hM hadj, Walk.append_assoc (splitLiftEdge hM hadj)]
    have hself := Walk.RelHomotopic.self_append_reverse
      (C := triangleCell (M.cornerSplit u v₀ w₀ E₁))
      (splitLiftEdge hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁) hadj)
    simpa using (hself.append_right (splitLiftWalk hM q)).append_left (splitLiftWalk hM p)
  | cell p hc q =>
    rw [splitLiftWalk_append, splitLiftWalk_append, splitLiftWalk_append]
    have hcell := splitLiftWalk_triangleCell hM harc hc
    simpa using (hcell.append_right (splitLiftWalk hM q)).append_left (splitLiftWalk hM p)

/-- Canonical connecting walk from `a : Option α` to `some (splitProj v₀ a)` in the corner split. -/
private def splitToSome {α : Type*} (M : AbstractSimplicialComplex α) (u v₀ w₀ : α)
    (E₁ : Set (Finset α)) :
    ∀ a : Option α, (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Walk a (some (splitProj v₀ a))
  | none => .cons (cornerSplit_adj_none_v M u v₀ w₀ E₁) .nil
  | some _ => .nil

private lemma splitEdge_relHomotopic_lift_proj {α : Type*} [DecidableEq α]
    {M : AbstractSimplicialComplex α} (hM : M.IsSurfaceTriangulation)
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} (harc : IsLinkArc (M.vertexLink v₀) u w₀ E₁)
    {a b : Option α} (hab : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Adj a b) :
    (Walk.cons hab .nil).RelHomotopic (triangleCell (M.cornerSplit u v₀ w₀ E₁))
      ((splitToSome M u v₀ w₀ E₁ a).append
        ((splitLiftWalk hM (splitProjWalk harc (.cons hab .nil))).append
          (splitToSome M u v₀ w₀ E₁ b).reverse)) := by
  let K' := M.cornerSplit u v₀ w₀ E₁
  rcases a with _ | x <;> rcases b with _ | y
  · exact (K'.oneSkeleton.loopless.irrefl none hab).elim
  · by_cases hyv : y = v₀
    · subst hyv
      simp only [splitProj, splitToSome, splitProjWalk, ↓reduceDIte, splitLiftWalk,
        Walk.reverse_nil, Walk.append_nil]
      exact .refl _
    · have hne : v₀ ≠ y := Ne.symm hyv
      simp only [splitProj, splitToSome, splitProjWalk, hne, ↓reduceDIte, splitLiftWalk,
        Walk.reverse_nil, Walk.append_nil]
      have hvy : M.oneSkeleton.Adj v₀ y := splitProj_adj harc hab hne
      have hstep := (splitLiftEdge_v_homotopic_via_none hM harc hvy hab).append_left
        (.cons (cornerSplit_adj_none_v M u v₀ w₀ E₁) .nil)
      have hbt : ((Walk.cons (cornerSplit_adj_none_v M u v₀ w₀ E₁) .nil).append
          (.cons (cornerSplit_adj_none_v M u v₀ w₀ E₁).symm (.cons hab .nil))).RelHomotopic
          (triangleCell K') (.cons hab .nil) := by
        simpa [Walk.cons_append] using Walk.RelHomotopic.cancel_backtrack (C := triangleCell K')
          (.nil : K'.oneSkeleton.Walk none none)
          (cornerSplit_adj_none_v M u v₀ w₀ E₁) (.cons hab .nil)
      exact (hstep.trans hbt).symm
  · by_cases hxv : x = v₀
    · subst hxv
      simp only [splitProj, splitToSome, splitProjWalk, ↓reduceDIte, splitLiftWalk, Walk.nil_append,
        Walk.reverse_cons, Walk.reverse_nil]
      exact .refl _
    · simp only [splitProj, splitToSome, splitProjWalk, hxv, ↓reduceDIte, splitLiftWalk,
        Walk.nil_append, Walk.append_nil, Walk.reverse_cons, Walk.reverse_nil]
      have hxv_adj : M.oneSkeleton.Adj x v₀ := splitProj_adj harc hab hxv
      have hstep := (splitLiftEdge_to_v_homotopic_via_none hM harc hxv_adj hab.symm).append_right
        (.cons (cornerSplit_adj_none_v M u v₀ w₀ E₁).symm .nil)
      have hbt : ((Walk.cons hab (.cons (cornerSplit_adj_none_v M u v₀ w₀ E₁) .nil)).append
          (.cons (cornerSplit_adj_none_v M u v₀ w₀ E₁).symm .nil)).RelHomotopic
          (triangleCell K') (.cons hab .nil) := by
        simpa [Walk.cons_append] using Walk.RelHomotopic.cancel_backtrack (C := triangleCell K')
          (.cons hab .nil) (cornerSplit_adj_none_v M u v₀ w₀ E₁) .nil
      exact (hstep.trans hbt).symm
  · have hxy : x ≠ y := fun h ↦ hab.ne (congrArg some h)
    have hproj : splitProjWalk harc (Walk.cons hab .nil) =
        .cons (splitProj_adj harc hab hxy) .nil := by
      simp only [splitProjWalk, splitProj, hxy, ↓reduceDIte]
    rw [hproj]
    simp only [splitToSome, splitLiftWalk, Walk.append_nil]
    rw [splitLiftEdge_of_adj hM (splitProj_adj harc hab hxy) hab]
    exact .refl _

private lemma splitWalk_relHomotopic_lift_proj {α : Type*} [DecidableEq α]
    {M : AbstractSimplicialComplex α} (hM : M.IsSurfaceTriangulation)
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} (harc : IsLinkArc (M.vertexLink v₀) u w₀ E₁)
    {a b : Option α} (p : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Walk a b) :
    p.RelHomotopic (triangleCell (M.cornerSplit u v₀ w₀ E₁))
      ((splitToSome M u v₀ w₀ E₁ a).append
        ((splitLiftWalk hM (splitProjWalk harc p)).append
          (splitToSome M u v₀ w₀ E₁ b).reverse)) := by
  induction p with
  | nil =>
    simpa [splitProjWalk, splitLiftWalk] using
      (Walk.RelHomotopic.self_append_reverse (C := triangleCell (M.cornerSplit u v₀ w₀ E₁))
        (splitToSome M u v₀ w₀ E₁ _)).symm
  | @cons a c b hab q ih =>
    have heq : Walk.cons hab q = (Walk.cons hab .nil).append q := rfl
    have h1 := (splitEdge_relHomotopic_lift_proj hM harc hab).append ih
    rw [← heq] at h1
    refine h1.trans ?_
    have hmid : ((splitToSome M u v₀ w₀ E₁ c).reverse.append
        (splitToSome M u v₀ w₀ E₁ c)).RelHomotopic (triangleCell (M.cornerSplit u v₀ w₀ E₁)) .nil :=
      Walk.RelHomotopic.reverse_append_self (splitToSome M u v₀ w₀ E₁ c)
    have hcancel := ((hmid.append_right
      ((splitLiftWalk hM (splitProjWalk harc q)).append (splitToSome M u v₀ w₀ E₁ b).reverse))
      |>.append_left (splitLiftWalk hM (splitProjWalk harc (.cons hab .nil))))
      |>.append_left (splitToSome M u v₀ w₀ E₁ a)
    have hproj : splitLiftWalk hM (u := u) (v₀ := v₀) (w₀ := w₀) (E₁ := E₁)
        (splitProjWalk harc (.cons hab q)) =
        (splitLiftWalk hM (splitProjWalk harc (.cons hab .nil))).append
          (splitLiftWalk hM (splitProjWalk harc q)) := by
      rw [← splitLiftWalk_append, ← splitProjWalk_append]; rfl
    simpa only [Walk.append_assoc, Walk.nil_append, hproj] using hcancel

/-- Corner splitting a surface triangulation along a link arc preserves combinatorial simple
connectivity. -/
theorem isRelSimplyConnected_cornerSplit {α : Type*} {M : AbstractSimplicialComplex α}
    (hM : M.IsSurfaceTriangulation)
    (hMsc : SimpleGraph.IsRelSimplyConnected M.oneSkeleton (triangleCell M))
    {u v₀ w₀ : α} {E₁ : Set (Finset α)} (harc : IsLinkArc (M.vertexLink v₀) u w₀ E₁) :
    SimpleGraph.IsRelSimplyConnected (M.cornerSplit u v₀ w₀ E₁).oneSkeleton
      (triangleCell (M.cornerSplit u v₀ w₀ E₁)) := by
  classical
  have hconn : (M.cornerSplit u v₀ w₀ E₁).oneSkeleton.Connected := by
    rw [cornerSplit_eq_splitComplex]
    exact splitComplex_connected hM ⟨u, Set.mem_insert u {w₀}⟩
  refine isRelSimplyConnected_of_connected_basepoint _ _ hconn (some v₀) fun p ↦ ?_
  have h1 := splitWalk_relHomotopic_lift_proj hM harc p
  simp only [splitProj, splitToSome, Walk.reverse_nil, Walk.append_nil, Walk.nil_append] at h1
  have h2 : (splitLiftWalk hM (splitProjWalk harc p)).RelHomotopic
      (triangleCell (M.cornerSplit u v₀ w₀ E₁)) .nil :=
    splitLiftWalk_relHomotopic hM harc (hMsc.relHomotopic_nil (splitProjWalk harc p))
  exact h1.trans h2

end CornerSplitPreservation

/-! ### 4. Corner-Split Generation, $2$-Spheres, and Vanishing of $\theta$ -/

section SphereTheorem

/-- Combinatorial simple connectivity is preserved under finite corner-split generation from a
closed surface triangulation. -/
theorem isRelSimplyConnected_of_isGeneratedByCornerSplits {κ ι : Type*}
    {B : AbstractSimplicialComplex κ} {K : AbstractSimplicialComplex ι}
    (hgen : IsGeneratedByCornerSplits B K) (hB : B.IsClosedSurfaceTriangulation)
    (hBsc : SimpleGraph.IsRelSimplyConnected B.oneSkeleton (triangleCell B)) :
    SimpleGraph.IsRelSimplyConnected K.oneSkeleton (triangleCell K) := by
  induction hgen with
  | equiv hBK => exact isRelSimplyConnected_of_simplicialEquiv hBK.some hBsc
  | step hBM harc hMK ih =>
    have hM := hBM.isClosedSurfaceTriangulation hB
    exact isRelSimplyConnected_of_simplicialEquiv hMK.some
      (isRelSimplyConnected_cornerSplit hM.isSurfaceTriangulation ih harc)

/-- Every combinatorial $2$-sphere triangulation is combinatorially simply connected. -/
theorem isRelSimplyConnected_of_isSphereTriangulation {ι : Type*}
    {K : AbstractSimplicialComplex ι} (hS : K.IsSphereTriangulation) :
    SimpleGraph.IsRelSimplyConnected K.oneSkeleton (triangleCell K) := by
  obtain ⟨hclosed, -, hchi⟩ := isSphereTriangulation_iff.mp hS
  obtain ⟨κ, B, hB, hirrB, hchiB, -, hgen⟩ :=
    hclosed.exists_irreducible_isGeneratedByCornerSplits
  obtain ⟨e⟩ := hB.exists_equiv_sphereTetrahedron_of_irreducible (hchiB.trans hchi) hirrB
  have hBsc : SimpleGraph.IsRelSimplyConnected B.oneSkeleton (triangleCell B) :=
    isRelSimplyConnected_of_simplicialEquiv e.symm isRelSimplyConnected_sphereTetrahedron
  exact isRelSimplyConnected_of_isGeneratedByCornerSplits hgen hB hBsc

/-- The combinatorial fundamental group $\pi_1(K, v_0)$ of every $2$-sphere triangulation is
trivial. -/
theorem subsingleton_combPi1_of_isSphereTriangulation {ι : Type*}
    {K : AbstractSimplicialComplex ι} (hS : K.IsSphereTriangulation) (v₀ : ι) :
    Subsingleton (combPi1 K v₀) :=
  (isRelSimplyConnected_of_isSphereTriangulation hS).subsingleton_relFundamentalGroup v₀

/-- The combinatorial first homology $H_1(K) = \mathrm{Ab}(\pi_1(K, v_0))$ of every $2$-sphere
triangulation is trivial. -/
theorem subsingleton_abelianization_combPi1_of_isSphereTriangulation {ι : Type*}
    {K : AbstractSimplicialComplex ι} (hS : K.IsSphereTriangulation) (v₀ : ι) :
    Subsingleton (Group.Abelianization (combPi1 K v₀)) := by
  have _ : Subsingleton (combPi1 K v₀) := subsingleton_combPi1_of_isSphereTriangulation hS v₀
  have hid : MonoidHom.id (Group.Abelianization (combPi1 K v₀)) = 1 := by
    apply Group.Abelianization.hom_ext
    ext x
    rw [Subsingleton.elim x 1, map_one, map_one]
  exact ⟨fun a b ↦ (DFunLike.congr_fun hid a).trans (DFunLike.congr_fun hid b).symm⟩

/-- On every $3$-divisible oriented $2$-sphere triangulation, every closed edge path has interior
angle sum $0 \pmod 3$. -/
theorem closedWalkAngleMod3_eq_zero_of_isSphereTriangulation {ι : Type*}
    {K : AbstractSimplicialComplex ι} (hS : K.IsSphereTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {v₀ : ι} (p : K.oneSkeleton.Walk v₀ v₀) :
    closedWalkAngleMod3 K o p = 0 := by
  have hnull : p.RelHomotopic (triangleCell K) .nil :=
    (isRelSimplyConnected_of_isSphereTriangulation hS).relHomotopic_nil p
  rw [closedWalkAngleMod3_of_relHomotopic (isSphereTriangulation_iff.mp hS).1 hdiv ho hnull,
    closedWalkAngleMod3_nil]

/-- On every $3$-divisible oriented $2$-sphere triangulation, the angle homomorphism
$\theta \colon \pi_1(K, v_0) \to \mathbb{Z}/3\mathbb{Z}$ is trivial. -/
theorem thetaHom_eq_one_of_isSphereTriangulation {ι : Type*}
    {K : AbstractSimplicialComplex ι} (hS : K.IsSphereTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    (v₀ : ι) :
    thetaHom (isSphereTriangulation_iff.mp hS).1 hdiv ho v₀ = 1 :=
  (thetaHom_eq_one_iff (isSphereTriangulation_iff.mp hS).1 hdiv ho).mpr
    (closedWalkAngleMod3_eq_zero_of_isSphereTriangulation hS hdiv ho)

/-- On every $3$-divisible oriented $2$-sphere triangulation, the abelianized angle homomorphism
$\theta \colon H_1(K) \to \mathbb{Z}/3\mathbb{Z}$ is trivial. -/
theorem thetaAbelianizationHom_eq_one_of_isSphereTriangulation {ι : Type*}
    {K : AbstractSimplicialComplex ι} (hS : K.IsSphereTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    (v₀ : ι) :
    thetaAbelianizationHom (isSphereTriangulation_iff.mp hS).1 hdiv ho v₀ = 1 :=
  (thetaAbelianizationHom_eq_one_iff (isSphereTriangulation_iff.mp hS).1 hdiv ho).mpr
    (thetaHom_eq_one_of_isSphereTriangulation hS hdiv ho v₀)

end SphereTheorem

end Papers.arxiv_2609_02701
