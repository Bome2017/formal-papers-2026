module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoto Morikawa, "A novel mathematical model
   of protein interactions (2): The mathematics behind the model", arXiv:2608.29086,
   https://arxiv.org/abs/2608.29086. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29086.SingularityAnalysis
public import Papers.arxiv_2608_29086.FlowExamplesAndErrata

/-!
# Counterexamples to Literal Proposition `prop_defeq` Parts (1) and (3)

Companion errata module to `SingularityAnalysis.lean` and `FlowExamplesAndErrata.lean` establishing
the necessity of the hypotheses added in the repaired statements `proposition_defeq_part1` and
`proposition_defeq_part3` of Proposition `prop_defeq` (Section 3.2.8,
`manu2_Morikawa_2026.tex:2324–2343`):

1. **Literal Part (1) without `IsBoundaryNormal`** (`erratum_prop_defeq_part1_no_bd`):
   on `penroseSubmesh` covered by the $3$-patch vertex-connected finite covering `penroseCover`,
   the constant tangent cone `zeroCone = ⟨{(0, 0, 0)}, _⟩` yields a closed, consistent collective
   affine flow satisfying the full-index determining equation (`∀ i, i ∈ s`), while
   `penroseHole ∈ holesOf penroseSubmesh` is singular.
2. **Literal Part (3) without `IsBoundaryNormal`** (`erratum_prop_defeq_part3_no_bd`):
   on the $18$-triangle annulus `ring18Submesh` around the non-singular hexagon hole
   `hexAround ⟨0, 0⟩`, covered by the $6$-patch vertex-connected finite covering `ring18Cover`,
   the regular non-boundary-normal collective affine flow `ring18Flow` (obtained from
   `horizNormalFlow` by a $2$-triangle normal-edge swap) has monodromy $-3$ around
   `hexAround ⟨0, 0⟩` and therefore admits no flow-preserving closed cone lift, despite having zero
   singular holes.
3. **Literal Part (3) without `IsVertexConnected`** (`erratum_prop_defeq_part3_no_conn`):
   on the $18$-triangle hole-free U-shaped submesh `uShapeSubmesh`, covered by the $5$-patch
   finite covering `uShapeCover` whose patch `0` is the disconnected $2$-triangle submesh
   `{⟨0, 0, true⟩, ⟨2, 0, false⟩}`, the unique boundary-normal regular collective affine flow
   `uShapeFlow` admits no flow-preserving closed cone lift (any closed lift forces
   `heightZ (A' 0) ⟨2, 1⟩ = heightZ (A' 0) ⟨1, 1⟩ + 1`, violating `heightZ_sub_le`), even though
   `holesOf uShapeSubmesh = ∅`.

## Main declarations

* `isVertexConnected_of_subset_hexAround`
* `penroseCover`, `zeroCone`, `erratum_prop_defeq_part1_no_bd`
* `ring18Submesh`, `ring18Submesh_holes`, `ring18Cover`, `ring18Cones`,
  `erratum_prop_defeq_part3_no_bd`
* `uShapeSubmesh`, `uShapeSubmesh_isHoleFree`, `uShapeCover`, `uShapeCones`,
  `erratum_prop_defeq_part3_no_conn`
-/

@[expose] public section

namespace Papers.arxiv_2608_29086

/-! ### Shared Combinatorial Helpers -/

private def pdRowPos (t : FlatTriangle) : ℤ := 2 * t.x + if t.up then 1 else 0

private def pdStepRow (east : Bool) (t : FlatTriangle) : FlatTriangle :=
  match east, t.up with
  | true, true => ⟨t.x + 1, t.y, false⟩
  | true, false => ⟨t.x, t.y, true⟩
  | false, true => ⟨t.x, t.y, false⟩
  | false, false => ⟨t.x - 1, t.y, true⟩

private lemma pdStepRow_adj (east : Bool) (t : FlatTriangle) :
    dualGraph.Adj t (pdStepRow east t) := by
  rcases t with ⟨x, y, (_ | _)⟩ <;> cases east
  · simpa [pdStepRow, show x - 1 + 1 = x by omega] using (dualAdj_up_right (x - 1) y).symm
  · exact dualAdj_same_cell x y
  · exact (dualAdj_same_cell x y).symm
  · exact dualAdj_up_right x y

private lemma pdStepRow_iter (east : Bool) (t : FlatTriangle) (n : ℕ) :
    ((pdStepRow east)^[n] t).y = t.y ∧
      pdRowPos ((pdStepRow east)^[n] t) = pdRowPos t + if east then (n : ℤ) else -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : ∀ s : FlatTriangle, (pdStepRow east s).y = s.y ∧
        pdRowPos (pdStepRow east s) = pdRowPos s + if east then 1 else -1 := by
      rintro ⟨x, y, (_ | _)⟩ <;> cases east <;>
        exact ⟨rfl, by simp only [pdStepRow, pdRowPos, Bool.false_eq_true, ↓reduceIte]; omega⟩
    exact ⟨(h1 _).1.trans ih.1, by
      rw [(h1 _).2, ih.2]
      cases east <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one] <;>
        omega⟩

private lemma pd_infinite_dualComp_of_rowBounds {S : Submesh} (lo hi : ℤ → ℤ)
    (hS : ∀ t ∈ S, lo t.y ≤ pdRowPos t ∧ pdRowPos t ≤ hi t.y)
    {t : FlatTriangle} (ht : pdRowPos t < lo t.y ∨ hi t.y < pdRowPos t) :
    (dualCompIn Sᶜ t).Infinite := by
  have esc : ∀ (east : Bool),
      (∀ n : ℕ, (pdStepRow east)^[n] t ∉ S) → (dualCompIn Sᶜ t).Infinite := fun east hout ↦
    infinite_dualComp_of_ray (fun n ↦ (pdStepRow east)^[n] t) hout
      (fun n ↦ by rw [Function.iterate_succ_apply']; exact pdStepRow_adj east _)
      (fun a b hab ↦ by
        have hpos := congrArg pdRowPos hab
        rw [(pdStepRow_iter east t a).2, (pdStepRow_iter east t b).2] at hpos
        cases east <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos <;> omega)
  rcases ht with hlt | hgt
  · exact esc false fun n hm ↦ by
      have hb := hS _ hm; rw [(pdStepRow_iter false t n).1, (pdStepRow_iter false t n).2] at hb
      simp only [Bool.false_eq_true, ↓reduceIte] at hb; omega
  · exact esc true fun n hm ↦ by
      have hb := hS _ hm; rw [(pdStepRow_iter true t n).1, (pdStepRow_iter true t n).2] at hb
      simp only [↓reduceIte] at hb; omega

private def pdTriEdgeSpecs (t : FlatTriangle) : Fin 3 → FlatVertex × FlatVertex × FlatTriangle :=
  if t.up then
    ![(⟨t.x, t.y⟩, ⟨t.x + 1, t.y⟩, ⟨t.x, t.y - 1, false⟩),
      (⟨t.x + 1, t.y⟩, ⟨t.x + 1, t.y + 1⟩, ⟨t.x + 1, t.y, false⟩),
      (⟨t.x, t.y⟩, ⟨t.x + 1, t.y + 1⟩, ⟨t.x, t.y, false⟩)]
  else
    ![(⟨t.x, t.y⟩, ⟨t.x + 1, t.y + 1⟩, ⟨t.x, t.y, true⟩),
      (⟨t.x, t.y + 1⟩, ⟨t.x + 1, t.y + 1⟩, ⟨t.x, t.y + 1, true⟩),
      (⟨t.x, t.y⟩, ⟨t.x, t.y + 1⟩, ⟨t.x - 1, t.y, true⟩)]

private lemma pdTriEdgeSpec_isMeshEdge (t : FlatTriangle) (m : Fin 3) :
    IsMeshEdge (pdTriEdgeSpecs t m).1 (pdTriEdgeSpecs t m).2.1 := by
  rcases t with ⟨x, y, (_ | _)⟩ <;> fin_cases m <;> simp [pdTriEdgeSpecs, isMeshEdge_iff]

private def pdTriEdge (t : FlatTriangle) (m : Fin 3) : FlatEdge :=
  mkFlatEdge (pdTriEdgeSpec_isMeshEdge t m)

private lemma pdTriEdge_mem_edges (t : FlatTriangle) (m : Fin 3) : pdTriEdge t m ∈ t.edges := by
  rw [pdTriEdge, FlatTriangle.mem_edges_mk_iff]
  rcases t with ⟨x, y, (_ | _)⟩ <;> fin_cases m <;>
    simp [pdTriEdgeSpecs, FlatTriangle.mem_vertexSet_iff]

private lemma pd_mem_edges_iff_exists_triEdge (t : FlatTriangle) (e : FlatEdge) :
    e ∈ t.edges ↔ ∃ m : Fin 3, e = pdTriEdge t m := by
  refine ⟨fun he ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ pdTriEdge_mem_edges t m⟩
  rcases t with ⟨x, y, (_ | _)⟩
  · rw [FlatTriangle.edges_down] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    exacts [⟨0, FlatEdge.ext rfl⟩, ⟨1, FlatEdge.ext Sym2.eq_swap⟩, ⟨2, FlatEdge.ext Sym2.eq_swap⟩]
  · rw [FlatTriangle.edges_up] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    exacts [⟨0, FlatEdge.ext rfl⟩, ⟨1, FlatEdge.ext rfl⟩, ⟨2, FlatEdge.ext Sym2.eq_swap⟩]

private lemma pdTriEdge_otherTriangle (t : FlatTriangle) (m : Fin 3) :
    (pdTriEdge t m).otherTriangle t = (pdTriEdgeSpecs t m).2.2 := by
  symm; refine FlatEdge.eq_otherTriangle_of_mem_edges (pdTriEdge_mem_edges t m) ?_ ?_
  · rw [pdTriEdge, FlatTriangle.mem_edges_mk_iff]
    rcases t with ⟨x, y, (_ | _)⟩ <;> fin_cases m <;>
      simp [pdTriEdgeSpecs, FlatTriangle.mem_vertexSet_iff]
  · rcases t with ⟨x, y, (_ | _)⟩ <;> fin_cases m <;> simp [pdTriEdgeSpecs, FlatTriangle.mk.injEq]

private lemma pd_dualAdj_imp_exists_triEdgeSpec {t₁ t₂ : FlatTriangle} (h : dualGraph.Adj t₁ t₂) :
    ∃ m : Fin 3, (pdTriEdgeSpecs t₁ m).2.2 = t₂ := by
  rcases h with ⟨hne, e, he1, he2⟩
  rcases (pd_mem_edges_iff_exists_triEdge t₁ e).mp he1 with ⟨m, rfl⟩
  exact ⟨m, (pdTriEdge_otherTriangle t₁ m).symm.trans
    (FlatEdge.eq_otherTriangle_of_mem_edges he1 he2 hne).symm⟩

private lemma pd_cover_int_of_patches {M : Submesh} {I : Set ℤ} (S : I → Submesh)
    (hsub : ∀ i, S i ⊆ M)
    (hhex : ∀ v : FlatVertex, (hexAround v : Submesh) ⊆ M → ∃ i, (hexAround v : Submesh) ⊆ S i)
    (hdiam : ∀ t₁ t₂ : FlatTriangle, t₁ ∈ M → t₂ ∈ M → dualGraph.Adj t₁ t₂ →
      ∃ i, t₁ ∈ S i ∧ t₂ ∈ S i)
    (htri : ∀ t : FlatTriangle, t ∈ M → ∃ i, t ∈ S i) :
    geomInt M = ⋃ i : I, geomInt (S i) := by
  apply Set.Subset.antisymm
  · intro p hp
    rw [(hexDiamondTriCover M).cover_int] at hp
    rcases Set.mem_iUnion.mp hp with ⟨j, hj⟩; rcases j.2 with ⟨k, hk, hkeq⟩
    have hpatch : (hexDiamondTriCover M).S j = hexDiamondTriPatch k := by
      change hexDiamondTriPatch (hexDiamondTriKeyEquiv.symm j.1) = hexDiamondTriPatch k
      rw [← hkeq, Equiv.symm_apply_apply]
    rw [hpatch] at hj
    rcases k with v | ⟨t₁, t₂⟩ | t
    · rcases hhex v hk with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, geomInt_mono hi hj⟩
    · rcases hdiam t₁ t₂ hk.1 hk.2.1 hk.2.2 with ⟨i, h1, h2⟩
      exact Set.mem_iUnion.mpr ⟨i, geomInt_mono (by rintro s (rfl | rfl); exacts [h1, h2]) hj⟩
    · rcases htri t hk with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, geomInt_mono (by rintro s rfl; exact hi) hj⟩
  · intro p hp; rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
    exact geomInt_mono (hsub i) hi

private lemma pd_edge_of_mem_tri {t : FlatTriangle} {u v : FlatVertex}
    (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) (hne : u ≠ v) :
    IsMeshEdge u v := by
  rcases t with ⟨tx, ty, (_ | _)⟩ <;>
    simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte] at hu hv <;>
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact absurd rfl hne | simp [isMeshEdge_iff]

/-- Every subset of a $6$-triangle vertex star `hexAround v` is vertex-connected (any two vertices
are joined by a `MeshWalk` of length at most $2$ through `v`). -/
lemma isVertexConnected_of_subset_hexAround {v : FlatVertex} {S : Submesh}
    (hS : S ⊆ (hexAround v : Submesh)) : IsVertexConnected S := by
  intro u hu w hw
  rcases hu with ⟨t₁, ht₁, hut₁⟩
  rcases hw with ⟨t₂, ht₂, hwt₂⟩
  have hvt₁ : v ∈ t₁.vertexSet := mem_hexAround_iff.mp (hS ht₁)
  have hvt₂ : v ∈ t₂.vertexSet := mem_hexAround_iff.mp (hS ht₂)
  have hvS : v ∈ vertexSet S := ⟨t₁, ht₁, hvt₁⟩
  have hwS : w ∈ vertexSet S := ⟨t₂, ht₂, hwt₂⟩
  by_cases huv : u = v
  · subst huv
    by_cases hvw : u = w
    · subst hvw; exact ⟨MeshWalk.nil u hvS⟩
    · have he : IsMeshEdge u w := pd_edge_of_mem_tri hvt₂ hwt₂ hvw
      have hmem : mkFlatEdge he ∈ edgeSet S :=
        ⟨t₂, ht₂, (FlatTriangle.mem_edges_mk_iff he).mpr ⟨hvt₂, hwt₂⟩⟩
      exact ⟨MeshWalk.cons ⟨u, w, he, hmem⟩ (MeshWalk.nil w hwS)⟩
  · have he₁ : IsMeshEdge u v := pd_edge_of_mem_tri hut₁ hvt₁ huv
    have hmem₁ : mkFlatEdge he₁ ∈ edgeSet S :=
      ⟨t₁, ht₁, (FlatTriangle.mem_edges_mk_iff he₁).mpr ⟨hut₁, hvt₁⟩⟩
    by_cases hvw : v = w
    · subst hvw
      exact ⟨MeshWalk.cons ⟨u, v, he₁, hmem₁⟩ (MeshWalk.nil v hvS)⟩
    · have he₂ : IsMeshEdge v w := pd_edge_of_mem_tri hvt₂ hwt₂ hvw
      have hmem₂ : mkFlatEdge he₂ ∈ edgeSet S :=
        ⟨t₂, ht₂, (FlatTriangle.mem_edges_mk_iff he₂).mpr ⟨hvt₂, hwt₂⟩⟩
      exact ⟨MeshWalk.cons ⟨u, v, he₁, hmem₁⟩
        (MeshWalk.cons ⟨v, w, he₂, hmem₂⟩ (MeshWalk.nil w hwS))⟩

private lemma pd_heightZ_diff_of_affineFlow_eq {S : Submesh} {C₁ C₂ : TangentCone}
    (heq : affineFlow C₁ S = affineFlow C₂ S) {t : FlatTriangle} (ht : t ∈ S)
    {u v : FlatVertex} (he : IsMeshEdge u v) (hte : mkFlatEdge he ∈ t.edges) :
    heightZ C₁ v - heightZ C₁ u = heightZ C₂ v - heightZ C₂ u := by
  have h1 := vecFieldOfRegularFlow_affineFlow C₁ S
  have h2 := vecFieldOfRegularFlow_affineFlow C₂ S
  have hvf : vecFieldOfRegularFlow (affineFlow C₁ S) (affineFlow_isRegular C₁ S) =
      vecFieldOfRegularFlow (affineFlow C₂ S) (affineFlow_isRegular C₂ S) := by
    have : ∀ {Ψ₁ Ψ₂ : Flow S} (h : Ψ₁ = Ψ₂) (h₁ : Ψ₁.IsRegular) (h₂ : Ψ₂.IsRegular),
        vecFieldOfRegularFlow Ψ₁ h₁ = vecFieldOfRegularFlow Ψ₂ h₂ := by
      rintro _ _ rfl _ _; rfl
    exact this heq _ _
  let oe : OrientedEdge S := ⟨u, v, he, ⟨t, ht, hte⟩⟩
  let oeU : OrientedEdge fullMesh := ⟨u, v, he, ⟨t, Set.mem_univ t, hte⟩⟩
  have heval := congrArg (fun β : Cochain1 S ↦ β.eval oe) (h1.symm.trans (hvf.trans h2))
  have hL : (Cochain1.restrict (Set.subset_univ S) (vecFieldOfCone C₁)).eval oe =
      (vecFieldOfCone C₁).eval oeU :=
    Cochain1.restrict_eval (Set.subset_univ S) (vecFieldOfCone C₁) oe
  have hR : (Cochain1.restrict (Set.subset_univ S) (vecFieldOfCone C₂)).eval oe =
      (vecFieldOfCone C₂).eval oeU :=
    Cochain1.restrict_eval (Set.subset_univ S) (vecFieldOfCone C₂) oe
  rw [hL, hR, vecFieldOfCone_eval, vecFieldOfCone_eval] at heval
  change (v.x + heightZ C₁ v) + (v.y + heightZ C₁ v) + heightZ C₁ v -
      ((u.x + heightZ C₁ u) + (u.y + heightZ C₁ u) + heightZ C₁ u) =
    (v.x + heightZ C₂ v) + (v.y + heightZ C₂ v) + heightZ C₂ v -
      ((u.x + heightZ C₂ u) + (u.y + heightZ C₂ u) + heightZ C₂ u) at heval
  omega

private lemma pd_cone_eq_flow_on_finset (C : TangentCone) (F : Finset FlatTriangle)
    (N : FlatVertex → FlatVertex → Bool)
    (hdec : ∀ t ∈ F, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ C v) - (u.x + u.y + 3 * heightZ C u)| = 2)) =
        N u v)
    (Ψ : Flow (F : Submesh))
    (hΨ : ∀ t ∈ F, ∀ m : Fin 3,
      pdTriEdge t m ∈ Ψ.normalEdges ↔ N (pdTriEdgeSpecs t m).1 (pdTriEdgeSpecs t m).2.1 = true) :
    affineFlow C (F : Submesh) = Ψ := by
  apply Flow.ext; ext e
  constructor
  · intro he
    rcases he with ⟨heC, ⟨t, ht, het⟩⟩
    rcases (pd_mem_edges_iff_exists_triEdge t e).mp het with ⟨m, rfl⟩
    have h2 := (mem_flowOfCone_normalEdges_iff_heightZ C (pdTriEdgeSpec_isMeshEdge t m)).mp heC
    have hm := hdec t ht m
    exact (hΨ t ht m).mpr (by simpa [h2] using hm.symm)
  · intro he
    rcases Ψ.normalEdges_subset he with ⟨t, ht, het⟩
    rcases (pd_mem_edges_iff_exists_triEdge t e).mp het with ⟨m, rfl⟩
    have hN := (hΨ t ht m).mp he
    have hm := hdec t ht m
    have h2 : |((pdTriEdgeSpecs t m).2.1.x + (pdTriEdgeSpecs t m).2.1.y +
        3 * heightZ C (pdTriEdgeSpecs t m).2.1) -
        ((pdTriEdgeSpecs t m).1.x + (pdTriEdgeSpecs t m).1.y +
        3 * heightZ C (pdTriEdgeSpecs t m).1)| = 2 :=
      of_decide_eq_true (hm.trans hN)
    exact ⟨(mem_flowOfCone_normalEdges_iff_heightZ C (pdTriEdgeSpec_isMeshEdge t m)).mpr h2,
      ⟨t, ht, pdTriEdge_mem_edges t m⟩⟩

/-! ### Part A: Literal Proposition `prop_defeq` Part (1) without `IsBoundaryNormal` -/

/-- The trivial tangent cone generated by `{(0, 0, 0)}`. -/
def zeroCone : TangentCone where
  gens := {(0, 0, 0)}
  nonempty := by simp

/-- The $3$ punctured-star patches covering `penroseSubmesh`. -/
def penrosePatchFinset (n : ℤ) : Finset FlatTriangle :=
  if n = 0 then (hexAround ⟨0, 0⟩).erase ⟨0, 0, true⟩
  else if n = 1 then (hexAround ⟨1, 0⟩).erase ⟨0, 0, true⟩
  else (hexAround ⟨1, 1⟩).erase ⟨0, 0, true⟩

/-- Each patch of `penroseCover` is a subset of `penroseSubmesh`. -/
lemma penrosePatch_subset (n : ℤ) : (penrosePatchFinset n : Submesh) ⊆ penroseSubmesh := by
  intro t ht
  change t ∈ penroseTrisFinset
  have hdec : ∀ k : Fin 3, ∀ s ∈ penrosePatchFinset k.1, s ∈ penroseTrisFinset := by decide
  by_cases h0 : n = 0
  · subst h0; exact hdec 0 t ht
  · by_cases h1 : n = 1
    · subst h1; exact hdec 1 t ht
    · have : penrosePatchFinset n = penrosePatchFinset 2 := by
        simp [penrosePatchFinset, h0, h1]
      rw [this] at ht; exact hdec 2 t ht

/-- Finite $3$-patch vertex-connected open covering of `penroseSubmesh` using the punctured stars
around `(0, 0)`, `(1, 0)`, and `(1, 1)`. -/
def penroseCover : OpenCovering penroseSubmesh where
  I := ({0, 1, 2} : Set ℤ)
  S := fun i ↦ (penrosePatchFinset i.1 : Submesh)
  subset := fun i ↦ penrosePatch_subset i.1
  holeFree := fun i ↦ by
    by_cases h0 : i.1 = 0
    · refine isHoleFree_of_subset_hexAround (v := ⟨0, 0⟩) fun t ht ↦ ?_
      change t ∈ penrosePatchFinset i.1 at ht
      rw [penrosePatchFinset, ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at ht
      exact Finset.erase_subset _ _ ht
    · by_cases h1 : i.1 = 1
      · refine isHoleFree_of_subset_hexAround (v := ⟨1, 0⟩) fun t ht ↦ ?_
        change t ∈ penrosePatchFinset i.1 at ht
        rw [penrosePatchFinset, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h] at ht
        exact Finset.erase_subset _ _ ht
      · refine isHoleFree_of_subset_hexAround (v := ⟨1, 1⟩) fun t ht ↦ ?_
        change t ∈ penrosePatchFinset i.1 at ht
        rw [penrosePatchFinset, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1] at ht
        exact Finset.erase_subset _ _ ht
  cover_int := by
    refine pd_cover_int_of_patches
      (fun i : ({0, 1, 2} : Set ℤ) ↦ (penrosePatchFinset i.1 : Submesh))
      (fun i ↦ penrosePatch_subset i.1) ?_ ?_ ?_
    · intro v hv
      exfalso
      have hup : (⟨v.x, v.y, true⟩ : FlatTriangle) ∈ penroseTrisFinset :=
        hv (by simp [hexAround_def])
      have hdec : ∀ t ∈ penroseTrisFinset, t.up = true →
          ¬ (hexAround ⟨t.x, t.y⟩ ⊆ penroseTrisFinset) := by decide
      exact hdec ⟨v.x, v.y, true⟩ hup rfl (fun s hs ↦ hv hs)
    · intro t₁ t₂ h1 h2 hadj
      rcases pd_dualAdj_imp_exists_triEdgeSpec hadj with ⟨m, rfl⟩
      have hdec : ∀ s ∈ penroseTrisFinset, ∀ k : Fin 3,
          (pdTriEdgeSpecs s k).2.2 ∈ penroseTrisFinset →
          ∃ p : Fin 3, s ∈ penrosePatchFinset p.1 ∧
            (pdTriEdgeSpecs s k).2.2 ∈ penrosePatchFinset p.1 := by decide
      rcases hdec t₁ h1 m h2 with ⟨p, hp1, hp2⟩
      refine ⟨⟨p.1, ?_⟩, hp1, hp2⟩
      fin_cases p <;> simp
    · intro t ht
      have hdec : ∀ s ∈ penroseTrisFinset, ∃ p : Fin 3, s ∈ penrosePatchFinset p.1 := by decide
      rcases hdec t ht with ⟨p, hp⟩
      refine ⟨⟨p.1, ?_⟩, hp⟩
      fin_cases p <;> simp

private lemma penroseCover_vertexConnected (i : penroseCover.I) :
    IsVertexConnected (penroseCover.S i) := by
  by_cases h0 : i.1 = 0
  · refine isVertexConnected_of_subset_hexAround (v := ⟨0, 0⟩) fun t ht ↦ ?_
    change t ∈ penrosePatchFinset i.1 at ht
    rw [penrosePatchFinset, ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at ht
    exact Finset.erase_subset _ _ ht
  · by_cases h1 : i.1 = 1
    · refine isVertexConnected_of_subset_hexAround (v := ⟨1, 0⟩) fun t ht ↦ ?_
      change t ∈ penrosePatchFinset i.1 at ht
      rw [penrosePatchFinset, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
        ite_eq_left_iff.mpr fun h ↦ absurd h1 h] at ht
      exact Finset.erase_subset _ _ ht
    · refine isVertexConnected_of_subset_hexAround (v := ⟨1, 1⟩) fun t ht ↦ ?_
      change t ∈ penrosePatchFinset i.1 at ht
      rw [penrosePatchFinset, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1] at ht
      exact Finset.erase_subset _ _ ht

private def penroseCoverIdx : Finset penroseCover.I :=
  {⟨0, by simp [penroseCover]⟩, ⟨1, by simp [penroseCover]⟩, ⟨2, by simp [penroseCover]⟩}

/-- **Counterexample to literal Proposition `prop_defeq` Part (1) without `IsBoundaryNormal`**
(Section 3.2.8, `manu2_Morikawa_2026.tex:2324–2339`): on `penroseSubmesh` with the finite
vertex-connected covering `penroseCover`, the constant family `fun _ => zeroCone` is closed and
consistent and satisfies the full-index determining equation, yet `penroseHole ∈ holesOf M` is
singular. -/
theorem erratum_prop_defeq_part1_no_bd :
    ∃ (M : Submesh) (V : OpenCovering M) (s : Finset V.I) (hs : s.Nonempty)
      (A : V.I → TangentCone),
      (∀ i : V.I, i ∈ s) ∧
      (∀ i : V.I, IsVertexConnected (V.S i)) ∧
      IsClosedConeProd V (fun i ↦ restrictCone (A i) (V.S i)) ∧
      IsConsistentFlowFamily V (fun i ↦ affineFlow (A i) (V.S i)) ∧
      SatisfiesDeterminingEq V s hs A ∧
      ∃ U ∈ holesOf M, IsSingular U := by
  have hs_ne : penroseCoverIdx.Nonempty := ⟨⟨0, by simp [penroseCover]⟩, by simp [penroseCoverIdx]⟩
  have hmem_s : ∀ i : penroseCover.I, i ∈ penroseCoverIdx := by
    rintro ⟨n, hn⟩
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by simpa [penroseCover] using hn) with rfl | rfl | rfl <;>
      simp [penroseCoverIdx]
  let A : penroseCover.I → TangentCone := fun _ ↦ zeroCone
  have hclosed : IsClosedConeProd penroseCover (fun i ↦ restrictCone (A i) (penroseCover.S i)) :=
    (isClosedConeProd_iff_eq_on_inter penroseCover A).mpr fun _ _ _ _ ↦ rfl
  have hcons : IsConsistentFlowFamily penroseCover (fun i ↦ affineFlow (A i) (penroseCover.S i)) :=
    lemma_H_forward penroseCover A hclosed
  have hbi : TangentCone.biUnion penroseCoverIdx hs_ne A = zeroCone := by
    apply TangentCone.ext; ext q
    change q ∈ penroseCoverIdx.biUnion (fun i ↦ (A i).gens) ↔ q ∈ zeroCone.gens
    simp [A, zeroCone, penroseCoverIdx]
  have hdet : SatisfiesDeterminingEq penroseCover penroseCoverIdx hs_ne A := by
    rw [satisfiesDeterminingEq_iff, hbi]
    exact (collectiveFlow_unique penroseCover _ fun i ↦
      affineFlow_restrict (penroseCover.subset i) zeroCone).symm
  refine ⟨penroseSubmesh, penroseCover, penroseCoverIdx, hs_ne, A,
    hmem_s, penroseCover_vertexConnected, hclosed, hcons, hdet,
    penroseHole, ?_, penroseHole_isSingular⟩
  change penroseHole ∈ penroseLoop.holes
  rw [penroseLoop_holes]; exact rfl

/-! ### Part B: Literal Proposition `prop_defeq` Part (3) without `IsBoundaryNormal` -/

/-- The $6$ outer vertices of `hexAround ⟨0, 0⟩`. -/
def ring18Centers : Fin 6 → FlatVertex :=
  ![⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩]

/-- Finite set of $18$ triangles forming the ring around `hexAround ⟨0, 0⟩`. -/
def ring18Finset : Finset FlatTriangle :=
  (hexAround ⟨1, 0⟩ ∪ hexAround ⟨1, 1⟩ ∪ hexAround ⟨0, 1⟩ ∪
    hexAround ⟨-1, 0⟩ ∪ hexAround ⟨-1, -1⟩ ∪ hexAround ⟨0, -1⟩) \ hexAround ⟨0, 0⟩

/-- The $18$-triangle annulus surrounding the non-singular hexagon `hexAround ⟨0, 0⟩`. -/
def ring18Submesh : Submesh := (ring18Finset : Set FlatTriangle)

private def ring18RowLo (y : ℤ) : ℤ :=
  if y = -2 then -4 else if y = -1 then -4 else if y = 0 then -3 else if y = 1 then -1 else 1

private def ring18RowHi (y : ℤ) : ℤ :=
  if y = -2 then 0 else if y = -1 then 2 else if y = 0 then 3 else if y = 1 then 3 else 0

private lemma rowBounds_imp_mem_ring18_or_hex0 {t : FlatTriangle}
    (hb : ring18RowLo t.y ≤ pdRowPos t ∧ pdRowPos t ≤ ring18RowHi t.y) :
    t ∈ ring18Submesh ∨ t ∈ (hexAround ⟨0, 0⟩ : Submesh) := by
  rcases t with ⟨tx, ty, up⟩
  have hbox : -2 ≤ tx ∧ tx ≤ 1 ∧ -2 ≤ ty ∧ ty ≤ 1 := by
    have hp : 2 * tx ≤ pdRowPos ⟨tx, ty, up⟩ ∧ pdRowPos ⟨tx, ty, up⟩ ≤ 2 * tx + 1 := by
      cases up <;> simp [pdRowPos]
    simp only [ring18RowLo, ring18RowHi] at hb; split_ifs at hb <;> omega
  have hdec : ∀ (ix iy : Fin 4) (u : Bool),
      let s : FlatTriangle := ⟨(ix.1 : ℤ) - 2, (iy.1 : ℤ) - 2, u⟩
      (ring18RowLo s.y ≤ pdRowPos s ∧ pdRowPos s ≤ ring18RowHi s.y) →
      s ∈ ring18Finset ∨ s ∈ hexAround ⟨0, 0⟩ := by decide
  let ix : Fin 4 := ⟨(tx + 2).toNat, by omega⟩; let iy : Fin 4 := ⟨(ty + 2).toNat, by omega⟩
  have hix : (ix.1 : ℤ) - 2 = tx := by dsimp [ix]; omega
  have hiy : (iy.1 : ℤ) - 2 = ty := by dsimp [iy]; omega
  simpa [ring18Submesh, hix, hiy] using hdec ix iy up (by simpa [hix, hiy] using hb)

private lemma ring18_hex0_dualComp :
    dualCompIn ring18Submeshᶜ ⟨0, 0, true⟩ = (hexAround ⟨0, 0⟩ : Submesh) := by
  have hdisj : ∀ s ∈ hexAround ⟨0, 0⟩, s ∉ ring18Finset := by decide
  have hstep_in : ∀ s ∈ hexAround ⟨0, 0⟩, ∀ m : Fin 3,
      (pdTriEdgeSpecs s m).2.2 ∉ ring18Finset → (pdTriEdgeSpecs s m).2.2 ∈ hexAround ⟨0, 0⟩ := by
    decide
  ext t; constructor
  · rintro ⟨_, hreach⟩
    have hmem0 : (⟨0, 0, true⟩ : FlatTriangle) ∈ hexAround ⟨0, 0⟩ := by simp [hexAround_def]
    induction hreach with
    | refl => exact hmem0
    | @tail a b _ hab ih =>
      rcases hab with ⟨hanot, hbnot, hne, e, hea, heb⟩
      rcases pd_dualAdj_imp_exists_triEdgeSpec ⟨hne, e, hea, heb⟩ with ⟨m, hm⟩
      exact hm ▸ hstep_in a (ih hanot) m (hm.symm ▸ hbnot)
  · intro ht
    refine ⟨hdisj t ht, ?_⟩
    have h0 : (⟨0, 0, true⟩ : FlatTriangle) ∈ (hexLoop ⟨0, 0⟩).tris := by
      change (⟨0, 0, true⟩ : FlatTriangle) ∈ (hexAround ⟨0, 0⟩ : Submesh); simp [hexAround_def]
    have hconn := (hexLoop ⟨0, 0⟩).connected ⟨0, 0, true⟩ h0 t ht
    induction hconn with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      rcases hab with ⟨ha, hb, hne, e, hea, heb, _⟩
      exact Relation.ReflTransGen.tail (ih ha) ⟨hdisj a ha, hdisj b hb, hne, e, hea, heb⟩

/-- The unique bounded hole of `ring18Submesh` is the non-singular hexagon `hexAround ⟨0, 0⟩`. -/
lemma ring18Submesh_holes : holesOf ring18Submesh = {(hexAround ⟨0, 0⟩ : Submesh)} := by
  have hnot0 : (⟨0, 0, true⟩ : FlatTriangle) ∉ ring18Submesh := by
    change (⟨0, 0, true⟩ : FlatTriangle) ∉ ring18Finset; decide
  have hbd_dec : ∀ s ∈ ring18Finset,
      ring18RowLo s.y ≤ pdRowPos s ∧ pdRowPos s ≤ ring18RowHi s.y := by decide
  ext U; constructor
  · rintro ⟨hfin, t, htnot, rfl⟩
    by_cases ht : t ∈ (hexAround ⟨0, 0⟩ : Submesh)
    · have hsame : dualCompIn ring18Submeshᶜ t = dualCompIn ring18Submeshᶜ ⟨0, 0, true⟩ := by
        have hmem : t ∈ dualCompIn ring18Submeshᶜ ⟨0, 0, true⟩ := by
          rw [ring18_hex0_dualComp]; exact ht
        exact dualCompIn_eq_of_mem hmem
      rw [hsame, ring18_hex0_dualComp]; rfl
    · exfalso
      have hfail : ¬ (ring18RowLo t.y ≤ pdRowPos t ∧ pdRowPos t ≤ ring18RowHi t.y) := fun hb ↦
        (rowBounds_imp_mem_ring18_or_hex0 hb).elim htnot ht
      exact pd_infinite_dualComp_of_rowBounds (S := ring18Submesh) ring18RowLo ring18RowHi
        (fun s hs ↦ hbd_dec s hs) (by omega) hfin
  · rintro rfl
    exact ⟨(hexAround ⟨0, 0⟩).finite_toSet, ⟨0, 0, true⟩, hnot0, ring18_hex0_dualComp.symm⟩

private lemma hexAround_zero_not_singular : ¬ IsSingular (hexAround ⟨0, 0⟩ : Submesh) := by
  intro hsing
  apply hsing
  refine ⟨Set.subset_univ _, 1, Nat.one_pos, fun _ ↦ hexLoop ⟨0, 0⟩,
    fun _ ↦ hexLoop_isLoop ⟨0, 0⟩, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
  change (hexAround ⟨0, 0⟩ : Submesh) = ⋃ _ : Fin 1, (hexAround ⟨0, 0⟩ : Submesh)
  simp [Set.iUnion_const]

/-- The $6$ four-triangle vertex-star patches covering `ring18Submesh`. -/
def ring18PatchFinset (k : Fin 6) : Finset FlatTriangle :=
  hexAround (ring18Centers k) \ hexAround ⟨0, 0⟩

/-- Maps integer patch indices `0..5` into `Fin 6`. -/
def ring18Idx (n : ℤ) : Fin 6 :=
  ⟨n.toNat % 6, Nat.mod_lt _ (by decide)⟩

/-- Each patch of `ring18Cover` is a subset of `ring18Submesh`. -/
lemma ring18Patch_subset (k : Fin 6) :
    (ring18PatchFinset k : Submesh) ⊆ ring18Submesh := by
  intro t ht
  exact (show ∀ j : Fin 6, ∀ s ∈ ring18PatchFinset j, s ∈ ring18Finset by decide) k t ht

/-- Finite $6$-patch vertex-connected open covering of `ring18Submesh`. -/
def ring18Cover : OpenCovering ring18Submesh where
  I := ({0, 1, 2, 3, 4, 5} : Set ℤ)
  S := fun i ↦ (ring18PatchFinset (ring18Idx i.1) : Submesh)
  subset := fun i ↦ ring18Patch_subset (ring18Idx i.1)
  holeFree := fun i ↦ isHoleFree_of_subset_hexAround (v := ring18Centers (ring18Idx i.1))
    fun _ ht ↦ (Finset.mem_sdiff.mp ht).1
  cover_int := by
    refine pd_cover_int_of_patches
      (fun i : ({0, 1, 2, 3, 4, 5} : Set ℤ) ↦ (ring18PatchFinset (ring18Idx i.1) : Submesh))
      (fun i ↦ ring18Patch_subset (ring18Idx i.1)) ?_ ?_ ?_
    · intro v hv; exfalso
      have hup : (⟨v.x, v.y, true⟩ : FlatTriangle) ∈ ring18Finset :=
        hv (by simp [hexAround_def])
      have hdec : ∀ t ∈ ring18Finset, t.up = true →
          ¬ (hexAround ⟨t.x, t.y⟩ ⊆ ring18Finset) := by decide
      exact hdec ⟨v.x, v.y, true⟩ hup rfl (fun s hs ↦ hv hs)
    · intro t₁ t₂ h1 h2 hadj
      rcases pd_dualAdj_imp_exists_triEdgeSpec hadj with ⟨m, rfl⟩
      have hdec : ∀ s ∈ ring18Finset, ∀ m : Fin 3,
          (pdTriEdgeSpecs s m).2.2 ∈ ring18Finset →
          ∃ p : Fin 6, s ∈ ring18PatchFinset p ∧
            (pdTriEdgeSpecs s m).2.2 ∈ ring18PatchFinset p := by decide
      rcases hdec t₁ h1 m h2 with ⟨p, hp1, hp2⟩
      have hidx : ring18Idx (p.1 : ℤ) = p := by fin_cases p <;> decide
      refine ⟨⟨p.1, by fin_cases p <;> simp⟩, ?_, ?_⟩ <;> simpa [hidx]
    · intro t ht
      have hdec : ∀ s ∈ ring18Finset, ∃ p : Fin 6, s ∈ ring18PatchFinset p := by decide
      rcases hdec t ht with ⟨p, hp⟩
      have hidx : ring18Idx (p.1 : ℤ) = p := by fin_cases p <;> decide
      exact ⟨⟨p.1, by fin_cases p <;> simp⟩, by simpa [hidx]⟩

private def ring18NormalPred (u v : FlatVertex) : Bool :=
  let is1 := (u == ⟨0, 1⟩ && v == ⟨1, 1⟩) || (v == ⟨0, 1⟩ && u == ⟨1, 1⟩)
  let is2 := (u == ⟨0, 2⟩ && v == ⟨1, 2⟩) || (v == ⟨0, 2⟩ && u == ⟨1, 2⟩)
  let isDiag := (u == ⟨0, 1⟩ && v == ⟨1, 2⟩) || (v == ⟨0, 1⟩ && u == ⟨1, 2⟩)
  if isDiag then true else if is1 || is2 then false else u.y == v.y

private lemma ring18NormalPred_symm (u v : FlatVertex) :
    ring18NormalPred u v = ring18NormalPred v u := by
  have hy : (u.y == v.y) = (v.y == u.y) := by simp [eq_comm]
  simp only [ring18NormalPred, hy]
  rw [Bool.or_comm (u == ⟨0, 1⟩ && v == ⟨1, 2⟩), Bool.or_comm (u == ⟨0, 1⟩ && v == ⟨1, 1⟩),
    Bool.or_comm (u == ⟨0, 2⟩ && v == ⟨1, 2⟩)]

private def ring18Flow : Flow ring18Submesh where
  normalEdges := { e ∈ edgeSet ring18Submesh |
    ∃ u v : FlatVertex, ∃ h : IsMeshEdge u v, e = mkFlatEdge h ∧ ring18NormalPred u v = true }
  normalEdges_subset := fun _ h ↦ h.1

private lemma ring18Flow_mem_iff {t : FlatTriangle} (ht : t ∈ ring18Finset) (m : Fin 3) :
    pdTriEdge t m ∈ ring18Flow.normalEdges ↔
      ring18NormalPred (pdTriEdgeSpecs t m).1 (pdTriEdgeSpecs t m).2.1 = true := by
  constructor
  · rintro ⟨_, u, v, h, heq, hpred⟩
    have hp := congrArg FlatEdge.pair heq
    simp only [pdTriEdge, mkFlatEdge_pair, Sym2.eq_iff] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpred
    · rwa [ring18NormalPred_symm]
  · intro hpred
    exact ⟨⟨t, ht, pdTriEdge_mem_edges t m⟩, (pdTriEdgeSpecs t m).1, (pdTriEdgeSpecs t m).2.1,
      pdTriEdgeSpec_isMeshEdge t m, rfl, hpred⟩

/-- Explicit local tangent cones indexed by `Fin 6` realizing `ring18Flow` on each patch. -/
def ring18ConeOfIdx : Fin 6 → TangentCone
  | ⟨0, _⟩ => ⟨{(1, -1, -1), (1, -1, 0), (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 1, 0)}, by simp⟩
  | ⟨1, _⟩ => ⟨{(0, 1, 0), (1, 0, -1), (1, 0, 0), (1, 1, -1), (1, 1, 0), (1, 2, 0)}, by simp⟩
  | ⟨2, _⟩ => ⟨{(-1, 0, -1), (-1, 0, 0), (-1, 1, -1), (-1, 1, 0), (0, 0, -1), (0, 1, -1)}, by simp⟩
  | ⟨3, _⟩ => ⟨{(-1, -1, 0), (-1, 0, -1), (-1, 0, 0), (-1, 0, 1), (-1, 1, 0), (-1, 1, 1)}, by simp⟩
  | ⟨4, _⟩ => ⟨{(-1, -2, -1), (-1, -2, 0), (-1, -1, 0), (-1, -1, 1), (-1, 0, 0), (-1, 0, 1)},
      by simp⟩
  | ⟨5, _⟩ => ⟨{(-1, -3, -2), (-1, -3, -1), (-1, -2, -2), (-1, -2, -1), (-1, -2, 0), (-1, -1, 0)},
      by simp⟩

/-- Explicit local tangent cones on the $6$ patches of `ring18Cover` realizing `ring18Flow`. -/
def ring18Cones (i : ring18Cover.I) : TangentCone :=
  ring18ConeOfIdx (ring18Idx i.1)

private lemma ring18Cones_realize (i : ring18Cover.I) :
    affineFlow (ring18Cones i) (ring18Cover.S i) = ring18Flow.restrict (ring18Cover.S i) := by
  have hdec0 : ∀ t ∈ ring18PatchFinset 0, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ (ring18ConeOfIdx 0) v) -
        (u.x + u.y + 3 * heightZ (ring18ConeOfIdx 0) u)| = 2)) = ring18NormalPred u v := by decide
  have hdec1 : ∀ t ∈ ring18PatchFinset 1, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ (ring18ConeOfIdx 1) v) -
        (u.x + u.y + 3 * heightZ (ring18ConeOfIdx 1) u)| = 2)) = ring18NormalPred u v := by decide
  have hdec2 : ∀ t ∈ ring18PatchFinset 2, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ (ring18ConeOfIdx 2) v) -
        (u.x + u.y + 3 * heightZ (ring18ConeOfIdx 2) u)| = 2)) = ring18NormalPred u v := by decide
  have hdec3 : ∀ t ∈ ring18PatchFinset 3, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ (ring18ConeOfIdx 3) v) -
        (u.x + u.y + 3 * heightZ (ring18ConeOfIdx 3) u)| = 2)) = ring18NormalPred u v := by decide
  have hdec4 : ∀ t ∈ ring18PatchFinset 4, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ (ring18ConeOfIdx 4) v) -
        (u.x + u.y + 3 * heightZ (ring18ConeOfIdx 4) u)| = 2)) = ring18NormalPred u v := by decide
  have hdec5 : ∀ t ∈ ring18PatchFinset 5, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ (ring18ConeOfIdx 5) v) -
        (u.x + u.y + 3 * heightZ (ring18ConeOfIdx 5) u)| = 2)) = ring18NormalPred u v := by decide
  have hdec : ∀ j : Fin 6, ∀ t ∈ ring18PatchFinset j, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ (ring18ConeOfIdx j) v) -
        (u.x + u.y + 3 * heightZ (ring18ConeOfIdx j) u)| = 2)) = ring18NormalPred u v := fun j ↦ by
    fin_cases j
    exacts [hdec0, hdec1, hdec2, hdec3, hdec4, hdec5]
  refine pd_cone_eq_flow_on_finset (ring18ConeOfIdx (ring18Idx i.1))
    (ring18PatchFinset (ring18Idx i.1)) ring18NormalPred (hdec (ring18Idx i.1))
    (ring18Flow.restrict (ring18Cover.S i)) ?_
  intro t ht m
  rw [Flow.mem_restrict_normalEdges]
  exact ⟨fun h ↦ (ring18Flow_mem_iff (ring18Patch_subset (ring18Idx i.1) ht) m).mp h.1,
    fun h ↦ ⟨(ring18Flow_mem_iff (ring18Patch_subset (ring18Idx i.1) ht) m).mpr h,
      ⟨t, ht, pdTriEdge_mem_edges t m⟩⟩⟩

/-- **Counterexample to literal Proposition `prop_defeq` Part (3) without `IsBoundaryNormal`**
(Section 3.2.8, `manu2_Morikawa_2026.tex:2324–2342`): on `ring18Submesh` with the finite
vertex-connected covering `ring18Cover`, the consistent local affine flows `ring18Cones` admit no
flow-preserving closed cone lift, yet `holesOf ring18Submesh = {hexAround ⟨0, 0⟩}` has no singular
hole. -/
theorem erratum_prop_defeq_part3_no_bd :
    ∃ (M : Submesh) (V : OpenCovering M) (A : V.I → TangentCone),
      (∀ i : V.I, IsVertexConnected (V.S i)) ∧
      IsConsistentFlowFamily V (fun i ↦ affineFlow (A i) (V.S i)) ∧
      (¬ ∃ A' : V.I → TangentCone,
        (∀ i, affineFlow (A' i) (V.S i) = affineFlow (A i) (V.S i)) ∧
        IsClosedConeProd V (fun i ↦ restrictCone (A' i) (V.S i))) ∧
      (∀ U ∈ holesOf M, ¬ IsSingular U) := by
  have hcons : IsConsistentFlowFamily ring18Cover (fun i ↦ affineFlow (ring18Cones i)
      (ring18Cover.S i)) := fun i j ↦ by
    dsimp only
    rw [ring18Cones_realize i, ring18Cones_realize j]
    apply Flow.ext; ext e
    simp only [Flow.mem_restrict_normalEdges]
    exact ⟨fun ⟨⟨he, _⟩, h⟩ ↦ let ⟨t, ht, hte⟩ := h; ⟨⟨he, ⟨t, ht.2, hte⟩⟩, ⟨t, ht, hte⟩⟩,
      fun ⟨⟨he, _⟩, h⟩ ↦ let ⟨t, ht, hte⟩ := h; ⟨⟨he, ⟨t, ht.1, hte⟩⟩, ⟨t, ht, hte⟩⟩⟩
  refine ⟨ring18Submesh, ring18Cover, ring18Cones,
    fun i ↦ isVertexConnected_of_subset_hexAround (v := ring18Centers (ring18Idx i.1))
      fun _ ht ↦ (Finset.mem_sdiff.mp ht).1,
    hcons, ?_, ?_⟩
  · rintro ⟨A', hflow, hclosed⟩
    have hc := (isClosedConeProd_iff_eq_on_inter ring18Cover A').mp hclosed
    let i0 : ring18Cover.I := ⟨0, by simp [ring18Cover]⟩
    let i1 : ring18Cover.I := ⟨1, by simp [ring18Cover]⟩
    let i2 : ring18Cover.I := ⟨2, by simp [ring18Cover]⟩
    let i3 : ring18Cover.I := ⟨3, by simp [ring18Cover]⟩
    let i4 : ring18Cover.I := ⟨4, by simp [ring18Cover]⟩
    let i5 : ring18Cover.I := ⟨5, by simp [ring18Cover]⟩
    have diff_step : ∀ (i : ring18Cover.I) (t : FlatTriangle) (u v : FlatVertex)
        (ht : t ∈ ring18Cover.S i) (he : IsMeshEdge u v) (hte : mkFlatEdge he ∈ t.edges),
        heightZ (A' i) v - heightZ (A' i) u =
          heightZ (ring18Cones i) v - heightZ (ring18Cones i) u := fun i t u v ht he hte ↦
      pd_heightZ_diff_of_affineFlow_eq (hflow i) ht he hte
    have d0 : heightZ (A' i0) ⟨1, 1⟩ - heightZ (A' i0) ⟨1, 0⟩ = 0 :=
      (diff_step i0 ⟨1, 0, false⟩ ⟨1, 0⟩ ⟨1, 1⟩
        (show (⟨1, 0, false⟩ : FlatTriangle) ∈ ring18PatchFinset 0 by decide)
        (by simp [isMeshEdge_iff]) ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp))).trans
        (by decide)
    have d1 : heightZ (A' i1) ⟨0, 1⟩ - heightZ (A' i1) ⟨1, 1⟩ = 0 :=
      (diff_step i1 ⟨0, 1, true⟩ ⟨1, 1⟩ ⟨0, 1⟩
        (show (⟨0, 1, true⟩ : FlatTriangle) ∈ ring18PatchFinset 1 by decide)
        (by simp [isMeshEdge_iff]) ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp))).trans
        (by decide)
    have d2 : heightZ (A' i2) ⟨-1, 0⟩ - heightZ (A' i2) ⟨0, 1⟩ = 1 :=
      (diff_step i2 ⟨-1, 0, false⟩ ⟨0, 1⟩ ⟨-1, 0⟩
        (show (⟨-1, 0, false⟩ : FlatTriangle) ∈ ring18PatchFinset 2 by decide)
        (by simp [isMeshEdge_iff]) ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp))).trans
        (by decide)
    have d3 : heightZ (A' i3) ⟨-1, -1⟩ - heightZ (A' i3) ⟨-1, 0⟩ = 0 :=
      (diff_step i3 ⟨-2, -1, true⟩ ⟨-1, 0⟩ ⟨-1, -1⟩
        (show (⟨-2, -1, true⟩ : FlatTriangle) ∈ ring18PatchFinset 3 by decide)
        (by simp [isMeshEdge_iff]) ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp))).trans
        (by decide)
    have d4 : heightZ (A' i4) ⟨0, -1⟩ - heightZ (A' i4) ⟨-1, -1⟩ = -1 :=
      (diff_step i4 ⟨-1, -2, false⟩ ⟨-1, -1⟩ ⟨0, -1⟩
        (show (⟨-1, -2, false⟩ : FlatTriangle) ∈ ring18PatchFinset 4 by decide)
        (by simp [isMeshEdge_iff]) ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp))).trans
        (by decide)
    have d5 : heightZ (A' i5) ⟨1, 0⟩ - heightZ (A' i5) ⟨0, -1⟩ = -1 :=
      (diff_step i5 ⟨0, -1, true⟩ ⟨0, -1⟩ ⟨1, 0⟩
        (show (⟨0, -1, true⟩ : FlatTriangle) ∈ ring18PatchFinset 5 by decide)
        (by simp [isMeshEdge_iff]) ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp))).trans
        (by decide)
    have e01 : heightZ (A' i0) ⟨1, 1⟩ = heightZ (A' i1) ⟨1, 1⟩ :=
      hc i0 i1 ⟨1, 1⟩ ⟨⟨1, 0, false⟩,
        ⟨show (⟨1, 0, false⟩ : FlatTriangle) ∈ ring18PatchFinset 0 by decide,
          show (⟨1, 0, false⟩ : FlatTriangle) ∈ ring18PatchFinset 1 by decide⟩, by simp⟩
    have e12 : heightZ (A' i1) ⟨0, 1⟩ = heightZ (A' i2) ⟨0, 1⟩ :=
      hc i1 i2 ⟨0, 1⟩ ⟨⟨0, 1, true⟩,
        ⟨show (⟨0, 1, true⟩ : FlatTriangle) ∈ ring18PatchFinset 1 by decide,
          show (⟨0, 1, true⟩ : FlatTriangle) ∈ ring18PatchFinset 2 by decide⟩, by simp⟩
    have e23 : heightZ (A' i2) ⟨-1, 0⟩ = heightZ (A' i3) ⟨-1, 0⟩ :=
      hc i2 i3 ⟨-1, 0⟩ ⟨⟨-1, 0, false⟩,
        ⟨show (⟨-1, 0, false⟩ : FlatTriangle) ∈ ring18PatchFinset 2 by decide,
          show (⟨-1, 0, false⟩ : FlatTriangle) ∈ ring18PatchFinset 3 by decide⟩, by simp⟩
    have e34 : heightZ (A' i3) ⟨-1, -1⟩ = heightZ (A' i4) ⟨-1, -1⟩ :=
      hc i3 i4 ⟨-1, -1⟩ ⟨⟨-2, -1, true⟩,
        ⟨show (⟨-2, -1, true⟩ : FlatTriangle) ∈ ring18PatchFinset 3 by decide,
          show (⟨-2, -1, true⟩ : FlatTriangle) ∈ ring18PatchFinset 4 by decide⟩, by simp⟩
    have e45 : heightZ (A' i4) ⟨0, -1⟩ = heightZ (A' i5) ⟨0, -1⟩ :=
      hc i4 i5 ⟨0, -1⟩ ⟨⟨-1, -2, false⟩,
        ⟨show (⟨-1, -2, false⟩ : FlatTriangle) ∈ ring18PatchFinset 4 by decide,
          show (⟨-1, -2, false⟩ : FlatTriangle) ∈ ring18PatchFinset 5 by decide⟩, by simp⟩
    have e50 : heightZ (A' i5) ⟨1, 0⟩ = heightZ (A' i0) ⟨1, 0⟩ :=
      hc i5 i0 ⟨1, 0⟩ ⟨⟨0, -1, true⟩,
        ⟨show (⟨0, -1, true⟩ : FlatTriangle) ∈ ring18PatchFinset 5 by decide,
          show (⟨0, -1, true⟩ : FlatTriangle) ∈ ring18PatchFinset 0 by decide⟩, by simp⟩
    omega
  · intro U hU
    rw [ring18Submesh_holes, Set.mem_singleton_iff] at hU
    subst hU; exact hexAround_zero_not_singular

/-! ### Part C: Literal Proposition `prop_defeq` Part (3) without `IsVertexConnected` -/

/-- Finite set of $18$ triangles forming the hole-free U-shaped submesh. -/
def uShapeFinset : Finset FlatTriangle :=
  hexAround ⟨0, 0⟩ ∪ hexAround ⟨0, -1⟩ ∪ hexAround ⟨1, -1⟩ ∪ hexAround ⟨2, 0⟩

/-- The $18$-triangle hole-free U-shaped submesh formed by four overlapping hexagons around
`(0, 0)`, `(0, -1)`, `(1, -1)`, and `(2, 0)`. -/
def uShapeSubmesh : Submesh := (uShapeFinset : Set FlatTriangle)

private def uShapeRowLo (y : ℤ) : ℤ :=
  if y = -2 then -2 else if y = -1 then -2 else if y = 0 then -1 else 1

private def uShapeRowHi (y : ℤ) : ℤ :=
  if y = -2 then 2 else if y = -1 then 4 else if y = 0 then 5 else 0

private lemma rowBounds_imp_mem_uShape_or_gap {t : FlatTriangle}
    (hb : uShapeRowLo t.y ≤ pdRowPos t ∧ pdRowPos t ≤ uShapeRowHi t.y) :
    t ∈ uShapeSubmesh ∨ t = ⟨1, 0, false⟩ := by
  rcases t with ⟨tx, ty, up⟩
  have hbox : -1 ≤ tx ∧ tx ≤ 2 ∧ -2 ≤ ty ∧ ty ≤ 0 := by
    have hp : 2 * tx ≤ pdRowPos ⟨tx, ty, up⟩ ∧ pdRowPos ⟨tx, ty, up⟩ ≤ 2 * tx + 1 := by
      cases up <;> simp [pdRowPos]
    simp only [uShapeRowLo, uShapeRowHi] at hb; split_ifs at hb <;> omega
  have hdec : ∀ (ix : Fin 4) (iy : Fin 3) (u : Bool),
      let s : FlatTriangle := ⟨(ix.1 : ℤ) - 1, (iy.1 : ℤ) - 2, u⟩
      (uShapeRowLo s.y ≤ pdRowPos s ∧ pdRowPos s ≤ uShapeRowHi s.y) →
      s ∈ uShapeFinset ∨ s = ⟨1, 0, false⟩ := by decide
  let ix : Fin 4 := ⟨(tx + 1).toNat, by omega⟩; let iy : Fin 3 := ⟨(ty + 2).toNat, by omega⟩
  have hix : (ix.1 : ℤ) - 1 = tx := by dsimp [ix]; omega
  have hiy : (iy.1 : ℤ) - 2 = ty := by dsimp [iy]; omega
  simpa [uShapeSubmesh, hix, hiy] using hdec ix iy up (by simpa [hix, hiy] using hb)

/-- The U-shaped submesh `uShapeSubmesh` is hole-free (`holesOf uShapeSubmesh = ∅`). -/
lemma uShapeSubmesh_isHoleFree : IsHoleFree uShapeSubmesh := by
  have hbd_dec : ∀ s ∈ uShapeFinset,
      uShapeRowLo s.y ≤ pdRowPos s ∧ pdRowPos s ≤ uShapeRowHi s.y := by decide
  rw [isHoleFree_iff]; intro t ht
  by_cases hgap : t = ⟨1, 0, false⟩
  · subst hgap
    have hnot1 : (⟨1, 1, true⟩ : FlatTriangle) ∉ uShapeSubmesh := by
      change (⟨1, 1, true⟩ : FlatTriangle) ∉ uShapeFinset; decide
    have hinf : (dualCompIn uShapeSubmeshᶜ ⟨1, 1, true⟩).Infinite :=
      pd_infinite_dualComp_of_rowBounds (S := uShapeSubmesh) uShapeRowLo uShapeRowHi
        (fun s hs ↦ hbd_dec s hs) (by simp [uShapeRowLo, uShapeRowHi, pdRowPos])
    have hmem : (⟨1, 1, true⟩ : FlatTriangle) ∈ dualCompIn uShapeSubmeshᶜ ⟨1, 0, false⟩ :=
      ⟨hnot1, Relation.ReflTransGen.single ⟨ht, hnot1, dualAdj_down_up 1 0⟩⟩
    rwa [dualCompIn_eq_of_mem hmem] at hinf
  · have hfail : ¬ (uShapeRowLo t.y ≤ pdRowPos t ∧ pdRowPos t ≤ uShapeRowHi t.y) := fun hb ↦
      (rowBounds_imp_mem_uShape_or_gap hb).elim ht hgap
    exact pd_infinite_dualComp_of_rowBounds (S := uShapeSubmesh) uShapeRowLo uShapeRowHi
      (fun s hs ↦ hbd_dec s hs) (by omega)

/-- The $5$ patches covering `uShapeSubmesh`: patch `0` is disconnected (`{⟨0,0,true⟩,⟨2,0,false⟩}`)
and patches `1`–`4` are the four hexagons. -/
def uShapePatchFinset (n : ℤ) : Finset FlatTriangle :=
  if n = 0 then {⟨0, 0, true⟩, ⟨2, 0, false⟩}
  else if n = 1 then hexAround ⟨0, 0⟩
  else if n = 2 then hexAround ⟨0, -1⟩
  else if n = 3 then hexAround ⟨1, -1⟩
  else hexAround ⟨2, 0⟩

private lemma uShapePatch0_isHoleFree :
    IsHoleFree ({⟨0, 0, true⟩, ⟨2, 0, false⟩} : Submesh) := by
  let S : Submesh := {⟨0, 0, true⟩, ⟨2, 0, false⟩}
  let lo : ℤ → ℤ := fun y ↦ if y = 0 then 1 else 1
  let hi : ℤ → ℤ := fun y ↦ if y = 0 then 4 else 0
  have hS : ∀ s ∈ S, lo s.y ≤ pdRowPos s ∧ pdRowPos s ≤ hi s.y := by
    rintro s (rfl | rfl) <;> simp [lo, hi, pdRowPos]
  have hnot10f : (⟨1, 0, false⟩ : FlatTriangle) ∉ S := by simp [S]
  have hnot11t : (⟨1, 1, true⟩ : FlatTriangle) ∉ S := by simp [S]
  have hinf11 : (dualCompIn Sᶜ ⟨1, 1, true⟩).Infinite :=
    pd_infinite_dualComp_of_rowBounds lo hi hS (by simp [lo, hi, pdRowPos])
  have hmem10f : (⟨1, 1, true⟩ : FlatTriangle) ∈ dualCompIn Sᶜ ⟨1, 0, false⟩ :=
    ⟨hnot11t, Relation.ReflTransGen.single ⟨hnot10f, hnot11t, dualAdj_down_up 1 0⟩⟩
  have hinf10f : (dualCompIn Sᶜ ⟨1, 0, false⟩).Infinite := by
    rwa [dualCompIn_eq_of_mem hmem10f] at hinf11
  rw [isHoleFree_iff]; intro t ht
  by_cases h1 : t = ⟨1, 0, false⟩
  · subst h1; exact hinf10f
  · by_cases h2 : t = ⟨1, 0, true⟩
    · subst h2
      have hmem10t : (⟨1, 0, false⟩ : FlatTriangle) ∈ dualCompIn Sᶜ ⟨1, 0, true⟩ :=
        ⟨hnot10f, Relation.ReflTransGen.single ⟨ht, hnot10f, (dualAdj_same_cell 1 0).symm⟩⟩
      rwa [dualCompIn_eq_of_mem hmem10t] at hinf10f
    · refine pd_infinite_dualComp_of_rowBounds lo hi hS ?_
      rcases t with ⟨tx, ty, (_ | _)⟩ <;> simp only [lo, hi, pdRowPos, Bool.false_eq_true,
        ↓reduceIte] <;> split_ifs with hy
      · subst hy
        by_contra hnot; push Not at hnot
        have htx : tx = 1 ∨ tx = 2 := by omega
        rcases htx with rfl | rfl
        · exact h1 rfl
        · exact ht (Or.inr rfl)
      · omega
      · subst hy
        by_contra hnot; push Not at hnot
        have htx : tx = 0 ∨ tx = 1 := by omega
        rcases htx with rfl | rfl
        · exact ht (Or.inl rfl)
        · exact h2 rfl
      · omega

/-- Each patch of `uShapeCover` is a subset of `uShapeSubmesh`. -/
lemma uShapePatch_subset (n : ℤ) : (uShapePatchFinset n : Submesh) ⊆ uShapeSubmesh := by
  intro t ht
  change t ∈ uShapeFinset
  have hdec : ∀ k : Fin 5, ∀ s ∈ uShapePatchFinset k.1, s ∈ uShapeFinset := by decide
  by_cases h0 : n = 0
  · subst h0; exact hdec 0 t ht
  · by_cases h1 : n = 1
    · subst h1; exact hdec 1 t ht
    · by_cases h2 : n = 2
      · subst h2; exact hdec 2 t ht
      · by_cases h3 : n = 3
        · subst h3; exact hdec 3 t ht
        · have : uShapePatchFinset n = uShapePatchFinset 4 := by
            simp [uShapePatchFinset, h0, h1, h2, h3]
          rw [this] at ht; exact hdec 4 t ht

/-- Finite $5$-patch open covering of `uShapeSubmesh`: patches `1`–`4` are the four hexagons
`hexAround v`, and patch `0` is the disconnected $2$-triangle submesh
`{⟨0, 0, true⟩, ⟨2, 0, false⟩}`. -/
def uShapeCover : OpenCovering uShapeSubmesh where
  I := ({0, 1, 2, 3, 4} : Set ℤ)
  S := fun i ↦ (uShapePatchFinset i.1 : Submesh)
  subset := fun i ↦ uShapePatch_subset i.1
  holeFree := fun i ↦ by
    by_cases h0 : i.1 = 0
    · simpa [uShapePatchFinset, h0] using uShapePatch0_isHoleFree
    · by_cases h1 : i.1 = 1
      · simpa [uShapePatchFinset, h0, h1] using isHoleFree_hexAround ⟨0, 0⟩
      · by_cases h2 : i.1 = 2
        · simpa [uShapePatchFinset, h0, h1, h2] using isHoleFree_hexAround ⟨0, -1⟩
        · by_cases h3 : i.1 = 3
          · simpa [uShapePatchFinset, h0, h1, h2, h3] using isHoleFree_hexAround ⟨1, -1⟩
          · simpa [uShapePatchFinset, h0, h1, h2, h3] using isHoleFree_hexAround ⟨2, 0⟩
  cover_int := by
    refine pd_cover_int_of_patches
      (fun i : ({0, 1, 2, 3, 4} : Set ℤ) ↦ (uShapePatchFinset i.1 : Submesh))
      (fun i ↦ uShapePatch_subset i.1) ?_ ?_ ?_
    · intro v hv
      have hup : (⟨v.x, v.y, true⟩ : FlatTriangle) ∈ uShapeFinset :=
        hv (by simp [hexAround_def])
      have hdec : ∀ t ∈ uShapeFinset, t.up = true → hexAround ⟨t.x, t.y⟩ ⊆ uShapeFinset →
          ∃ p : Fin 5, hexAround ⟨t.x, t.y⟩ ⊆ uShapePatchFinset p.1 := by decide
      rcases hdec ⟨v.x, v.y, true⟩ hup rfl (fun s hs ↦ hv hs) with ⟨p, hp⟩
      exact ⟨⟨p.1, by fin_cases p <;> simp⟩, hp⟩
    · intro t₁ t₂ h1 h2 hadj
      rcases pd_dualAdj_imp_exists_triEdgeSpec hadj with ⟨m, rfl⟩
      have hdec : ∀ s ∈ uShapeFinset, ∀ m : Fin 3, (pdTriEdgeSpecs s m).2.2 ∈ uShapeFinset →
          ∃ p : Fin 5, s ∈ uShapePatchFinset p.1 ∧
            (pdTriEdgeSpecs s m).2.2 ∈ uShapePatchFinset p.1 := by decide
      rcases hdec t₁ h1 m h2 with ⟨p, hp1, hp2⟩
      exact ⟨⟨p.1, by fin_cases p <;> simp⟩, hp1, hp2⟩
    · intro t ht
      have hdec : ∀ s ∈ uShapeFinset, ∃ p : Fin 5, s ∈ uShapePatchFinset p.1 := by decide
      rcases hdec t ht with ⟨p, hp⟩
      exact ⟨⟨p.1, by fin_cases p <;> simp⟩, hp⟩

private def uShapeHeight (v : FlatVertex) : ℤ :=
  if v == ⟨-1, -2⟩ then 2
  else if v == ⟨-1, -1⟩ || v == ⟨0, -2⟩ || v == ⟨0, -1⟩ then 1
  else if v == ⟨1, 1⟩ || v == ⟨3, 1⟩ then -1
  else 0

private def uShapeNormalPred (u v : FlatVertex) : Bool :=
  decide (|(v.x + v.y + 3 * uShapeHeight v) - (u.x + u.y + 3 * uShapeHeight u)| = 2)

private lemma uShapeNormalPred_symm (u v : FlatVertex) :
    uShapeNormalPred u v = uShapeNormalPred v u := by
  simp only [uShapeNormalPred, abs_sub_comm]

private def uShapeFlow : Flow uShapeSubmesh where
  normalEdges := { e ∈ edgeSet uShapeSubmesh |
    ∃ u v : FlatVertex, ∃ h : IsMeshEdge u v, e = mkFlatEdge h ∧ uShapeNormalPred u v = true }
  normalEdges_subset := fun _ h ↦ h.1

private lemma uShapeFlow_mem_iff {t : FlatTriangle} (ht : t ∈ uShapeFinset) (m : Fin 3) :
    pdTriEdge t m ∈ uShapeFlow.normalEdges ↔
      uShapeNormalPred (pdTriEdgeSpecs t m).1 (pdTriEdgeSpecs t m).2.1 = true := by
  constructor
  · rintro ⟨_, u, v, h, heq, hpred⟩
    have hp := congrArg FlatEdge.pair heq
    simp only [pdTriEdge, mkFlatEdge_pair, Sym2.eq_iff] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpred
    · rwa [uShapeNormalPred_symm]
  · intro hpred
    exact ⟨⟨t, ht, pdTriEdge_mem_edges t m⟩, (pdTriEdgeSpecs t m).1, (pdTriEdgeSpecs t m).2.1,
      pdTriEdgeSpec_isMeshEdge t m, rfl, hpred⟩

private lemma uShapeFlow_isBoundaryNormal : uShapeFlow.IsBoundaryNormal := by
  have hdec : ∀ t ∈ uShapeFinset, ∀ m : Fin 3, (pdTriEdgeSpecs t m).2.2 ∉ uShapeFinset →
      uShapeNormalPred (pdTriEdgeSpecs t m).1 (pdTriEdgeSpecs t m).2.1 = true := by decide
  intro e he; rcases he with ⟨⟨t, ht, het⟩, t', ht'not, het'⟩
  rcases (pd_mem_edges_iff_exists_triEdge t e).mp het with ⟨m, rfl⟩
  have hnot : (pdTriEdgeSpecs t m).2.2 ∉ uShapeFinset := by
    have hne : t ≠ t' := fun h ↦ ht'not (h ▸ ht)
    have hother : t' = (pdTriEdgeSpecs t m).2.2 :=
      (FlatEdge.eq_otherTriangle_of_mem_edges het het' hne).trans (pdTriEdge_otherTriangle t m)
    exact hother ▸ ht'not
  exact (uShapeFlow_mem_iff ht m).mpr (hdec t ht m hnot)

/-- Explicit local tangent cones on the $5$ patches of `uShapeCover` realizing `uShapeFlow`. -/
def uShapeCones (i : uShapeCover.I) : TangentCone :=
  if i.1 = 0 then
    ⟨{(0, 0, -1), (0, 0, 0), (1, -1, -2), (1, -1, -1), (1, 0, -1), (1, 0, 0)}, by simp⟩
  else if i.1 = 1 then
    ⟨{(-1, 0, 0), (0, 0, -1), (0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 0, 1)}, by simp⟩
  else if i.1 = 2 then
    ⟨{(0, 0, 0), (0, 0, 1), (1, -1, 0), (1, -1, 1), (1, 0, 0), (1, 0, 1), (1, 0, 2)}, by simp⟩
  else if i.1 = 3 then
    ⟨{(1, -2, 0), (1, -1, 0), (1, -1, 1), (1, 0, 0), (1, 0, 1), (2, -1, 0), (2, 0, 0)}, by simp⟩
  else
    ⟨{(1, -1, 0), (1, 0, 0), (2, -1, 0), (2, 0, -1), (2, 0, 0), (2, 1, 0), (3, 0, 0)}, by simp⟩

private lemma uShapeCones_realize (i : uShapeCover.I) :
    affineFlow (uShapeCones i) (uShapeCover.S i) = uShapeFlow.restrict (uShapeCover.S i) := by
  have hdec0 : ∀ t ∈ uShapePatchFinset 0, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ (uShapeCones ⟨0, by simp [uShapeCover]⟩) v) -
        (u.x + u.y + 3 * heightZ (uShapeCones ⟨0, by simp [uShapeCover]⟩) u)| = 2)) =
        uShapeNormalPred u v := by decide
  have hdec1 : ∀ t ∈ uShapePatchFinset 1, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ (uShapeCones ⟨1, by simp [uShapeCover]⟩) v) -
        (u.x + u.y + 3 * heightZ (uShapeCones ⟨1, by simp [uShapeCover]⟩) u)| = 2)) =
        uShapeNormalPred u v := by decide
  have hdec2 : ∀ t ∈ uShapePatchFinset 2, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ (uShapeCones ⟨2, by simp [uShapeCover]⟩) v) -
        (u.x + u.y + 3 * heightZ (uShapeCones ⟨2, by simp [uShapeCover]⟩) u)| = 2)) =
        uShapeNormalPred u v := by decide
  have hdec3 : ∀ t ∈ uShapePatchFinset 3, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ (uShapeCones ⟨3, by simp [uShapeCover]⟩) v) -
        (u.x + u.y + 3 * heightZ (uShapeCones ⟨3, by simp [uShapeCover]⟩) u)| = 2)) =
        uShapeNormalPred u v := by decide
  have hdec4 : ∀ t ∈ uShapePatchFinset 4, ∀ m : Fin 3,
      let u := (pdTriEdgeSpecs t m).1; let v := (pdTriEdgeSpecs t m).2.1
      (decide (|(v.x + v.y + 3 * heightZ (uShapeCones ⟨4, by simp [uShapeCover]⟩) v) -
        (u.x + u.y + 3 * heightZ (uShapeCones ⟨4, by simp [uShapeCover]⟩) u)| = 2)) =
        uShapeNormalPred u v := by decide
  rcases i with ⟨n, hn⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by simpa [uShapeCover] using hn) with
    rfl | rfl | rfl | rfl | rfl
  · refine pd_cone_eq_flow_on_finset (uShapeCones ⟨0, hn⟩) (uShapePatchFinset 0)
      uShapeNormalPred hdec0 (uShapeFlow.restrict (uShapeCover.S ⟨0, hn⟩)) fun t ht m ↦ ?_
    rw [Flow.mem_restrict_normalEdges]
    exact ⟨fun h ↦ (uShapeFlow_mem_iff (uShapePatch_subset 0 ht) m).mp h.1,
      fun h ↦ ⟨(uShapeFlow_mem_iff (uShapePatch_subset 0 ht) m).mpr h,
        ⟨t, ht, pdTriEdge_mem_edges t m⟩⟩⟩
  · refine pd_cone_eq_flow_on_finset (uShapeCones ⟨1, hn⟩) (uShapePatchFinset 1)
      uShapeNormalPred hdec1 (uShapeFlow.restrict (uShapeCover.S ⟨1, hn⟩)) fun t ht m ↦ ?_
    rw [Flow.mem_restrict_normalEdges]
    exact ⟨fun h ↦ (uShapeFlow_mem_iff (uShapePatch_subset 1 ht) m).mp h.1,
      fun h ↦ ⟨(uShapeFlow_mem_iff (uShapePatch_subset 1 ht) m).mpr h,
        ⟨t, ht, pdTriEdge_mem_edges t m⟩⟩⟩
  · refine pd_cone_eq_flow_on_finset (uShapeCones ⟨2, hn⟩) (uShapePatchFinset 2)
      uShapeNormalPred hdec2 (uShapeFlow.restrict (uShapeCover.S ⟨2, hn⟩)) fun t ht m ↦ ?_
    rw [Flow.mem_restrict_normalEdges]
    exact ⟨fun h ↦ (uShapeFlow_mem_iff (uShapePatch_subset 2 ht) m).mp h.1,
      fun h ↦ ⟨(uShapeFlow_mem_iff (uShapePatch_subset 2 ht) m).mpr h,
        ⟨t, ht, pdTriEdge_mem_edges t m⟩⟩⟩
  · refine pd_cone_eq_flow_on_finset (uShapeCones ⟨3, hn⟩) (uShapePatchFinset 3)
      uShapeNormalPred hdec3 (uShapeFlow.restrict (uShapeCover.S ⟨3, hn⟩)) fun t ht m ↦ ?_
    rw [Flow.mem_restrict_normalEdges]
    exact ⟨fun h ↦ (uShapeFlow_mem_iff (uShapePatch_subset 3 ht) m).mp h.1,
      fun h ↦ ⟨(uShapeFlow_mem_iff (uShapePatch_subset 3 ht) m).mpr h,
        ⟨t, ht, pdTriEdge_mem_edges t m⟩⟩⟩
  · refine pd_cone_eq_flow_on_finset (uShapeCones ⟨4, hn⟩) (uShapePatchFinset 4)
      uShapeNormalPred hdec4 (uShapeFlow.restrict (uShapeCover.S ⟨4, hn⟩)) fun t ht m ↦ ?_
    rw [Flow.mem_restrict_normalEdges]
    exact ⟨fun h ↦ (uShapeFlow_mem_iff (uShapePatch_subset 4 ht) m).mp h.1,
      fun h ↦ ⟨(uShapeFlow_mem_iff (uShapePatch_subset 4 ht) m).mpr h,
        ⟨t, ht, pdTriEdge_mem_edges t m⟩⟩⟩

/-- **Counterexample to literal Proposition `prop_defeq` Part (3) without `IsVertexConnected`**
(Section 3.2.8, `manu2_Morikawa_2026.tex:2324–2342`): on the hole-free submesh `uShapeSubmesh`
with the finite covering `uShapeCover` (whose patch `0` is disconnected), the consistent family
`uShapeCones` generates a boundary-normal collective affine flow admitting no flow-preserving
closed cone lift, while `holesOf uShapeSubmesh = ∅`. -/
theorem erratum_prop_defeq_part3_no_conn :
    ∃ (M : Submesh) (V : OpenCovering M) (A : V.I → TangentCone),
      IsConsistentFlowFamily V (fun i ↦ affineFlow (A i) (V.S i)) ∧
      (collectiveAffineFlow V A).IsBoundaryNormal ∧
      (¬ ∃ A' : V.I → TangentCone,
        (∀ i, affineFlow (A' i) (V.S i) = affineFlow (A i) (V.S i)) ∧
        IsClosedConeProd V (fun i ↦ restrictCone (A' i) (V.S i))) ∧
      (∀ U ∈ holesOf M, ¬ IsSingular U) := by
  have hcons : IsConsistentFlowFamily uShapeCover
      (fun i ↦ affineFlow (uShapeCones i) (uShapeCover.S i)) := fun i j ↦ by
    dsimp only
    rw [uShapeCones_realize i, uShapeCones_realize j]
    apply Flow.ext; ext e
    simp only [Flow.mem_restrict_normalEdges]
    exact ⟨fun ⟨⟨he, _⟩, h⟩ ↦ let ⟨t, ht, hte⟩ := h; ⟨⟨he, ⟨t, ht.2, hte⟩⟩, ⟨t, ht, hte⟩⟩,
      fun ⟨⟨he, _⟩, h⟩ ↦ let ⟨t, ht, hte⟩ := h; ⟨⟨he, ⟨t, ht.1, hte⟩⟩, ⟨t, ht, hte⟩⟩⟩
  have hcol : collectiveAffineFlow uShapeCover uShapeCones = uShapeFlow :=
    (collectiveFlow_unique uShapeCover _ fun i ↦ (uShapeCones_realize i).symm).symm
  refine ⟨uShapeSubmesh, uShapeCover, uShapeCones, hcons, hcol ▸ uShapeFlow_isBoundaryNormal, ?_,
    fun U hU ↦ absurd (uShapeSubmesh_isHoleFree ▸ hU) (Set.notMem_empty U)⟩
  rintro ⟨A', hflow, hclosed⟩
  have hc := (isClosedConeProd_iff_eq_on_inter uShapeCover A').mp hclosed
  let i0 : uShapeCover.I := ⟨0, by simp [uShapeCover]⟩
  let i1 : uShapeCover.I := ⟨1, by simp [uShapeCover]⟩
  let i2 : uShapeCover.I := ⟨2, by simp [uShapeCover]⟩
  let i3 : uShapeCover.I := ⟨3, by simp [uShapeCover]⟩
  let i4 : uShapeCover.I := ⟨4, by simp [uShapeCover]⟩
  have step : ∀ (i : uShapeCover.I) (t : FlatTriangle) (u v : FlatVertex)
      (ht : t ∈ uShapeCover.S i) (he : IsMeshEdge u v) (hte : mkFlatEdge he ∈ t.edges),
      heightZ (A' i) v - heightZ (A' i) u =
        heightZ (uShapeCones i) v - heightZ (uShapeCones i) u := fun i t u v ht he hte ↦
    pd_heightZ_diff_of_affineFlow_eq (hflow i) ht he hte
  have e01 : heightZ (A' i0) ⟨1, 1⟩ = heightZ (A' i1) ⟨1, 1⟩ :=
    hc i0 i1 ⟨1, 1⟩ ⟨⟨0, 0, true⟩,
      ⟨show (⟨0, 0, true⟩ : FlatTriangle) ∈ uShapePatchFinset 0 by decide,
        show (⟨0, 0, true⟩ : FlatTriangle) ∈ uShapePatchFinset 1 by decide⟩, by simp⟩
  have d1a : heightZ (A' i1) ⟨0, 0⟩ - heightZ (A' i1) ⟨1, 1⟩ = 1 :=
    (step i1 ⟨0, 0, true⟩ ⟨1, 1⟩ ⟨0, 0⟩
      (show (⟨0, 0, true⟩ : FlatTriangle) ∈ uShapePatchFinset 1 by decide)
      (by simp [isMeshEdge_iff]) ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp))).trans
      (by decide)
  have d1b : heightZ (A' i1) ⟨0, -1⟩ - heightZ (A' i1) ⟨0, 0⟩ = 1 :=
    (step i1 ⟨0, -1, false⟩ ⟨0, 0⟩ ⟨0, -1⟩
      (show (⟨0, -1, false⟩ : FlatTriangle) ∈ uShapePatchFinset 1 by decide)
      (by simp [isMeshEdge_iff]) ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp))).trans
      (by decide)
  have e12 : heightZ (A' i1) ⟨0, -1⟩ = heightZ (A' i2) ⟨0, -1⟩ :=
    hc i1 i2 ⟨0, -1⟩ ⟨⟨0, -1, false⟩,
      ⟨show (⟨0, -1, false⟩ : FlatTriangle) ∈ uShapePatchFinset 1 by decide,
        show (⟨0, -1, false⟩ : FlatTriangle) ∈ uShapePatchFinset 2 by decide⟩, by simp⟩
  have d2 : heightZ (A' i2) ⟨1, -1⟩ - heightZ (A' i2) ⟨0, -1⟩ = -1 :=
    (step i2 ⟨0, -1, true⟩ ⟨0, -1⟩ ⟨1, -1⟩
      (show (⟨0, -1, true⟩ : FlatTriangle) ∈ uShapePatchFinset 2 by decide)
      (by simp [isMeshEdge_iff]) ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp))).trans
      (by decide)
  have e23 : heightZ (A' i2) ⟨1, -1⟩ = heightZ (A' i3) ⟨1, -1⟩ :=
    hc i2 i3 ⟨1, -1⟩ ⟨⟨0, -1, true⟩,
      ⟨show (⟨0, -1, true⟩ : FlatTriangle) ∈ uShapePatchFinset 2 by decide,
        show (⟨0, -1, true⟩ : FlatTriangle) ∈ uShapePatchFinset 3 by decide⟩, by simp⟩
  have d3 : heightZ (A' i3) ⟨2, 0⟩ - heightZ (A' i3) ⟨1, -1⟩ = 0 :=
    (step i3 ⟨1, -1, true⟩ ⟨1, -1⟩ ⟨2, 0⟩
      (show (⟨1, -1, true⟩ : FlatTriangle) ∈ uShapePatchFinset 3 by decide)
      (by simp [isMeshEdge_iff]) ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp))).trans
      (by decide)
  have e34 : heightZ (A' i3) ⟨2, 0⟩ = heightZ (A' i4) ⟨2, 0⟩ :=
    hc i3 i4 ⟨2, 0⟩ ⟨⟨1, -1, true⟩,
      ⟨show (⟨1, -1, true⟩ : FlatTriangle) ∈ uShapePatchFinset 3 by decide,
        show (⟨1, -1, true⟩ : FlatTriangle) ∈ uShapePatchFinset 4 by decide⟩, by simp⟩
  have d4 : heightZ (A' i4) ⟨2, 1⟩ - heightZ (A' i4) ⟨2, 0⟩ = 0 :=
    (step i4 ⟨2, 0, false⟩ ⟨2, 0⟩ ⟨2, 1⟩
      (show (⟨2, 0, false⟩ : FlatTriangle) ∈ uShapePatchFinset 4 by decide)
      (by simp [isMeshEdge_iff]) ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp))).trans
      (by decide)
  have e40 : heightZ (A' i4) ⟨2, 1⟩ = heightZ (A' i0) ⟨2, 1⟩ :=
    hc i4 i0 ⟨2, 1⟩ ⟨⟨2, 0, false⟩,
      ⟨show (⟨2, 0, false⟩ : FlatTriangle) ∈ uShapePatchFinset 4 by decide,
        show (⟨2, 0, false⟩ : FlatTriangle) ∈ uShapePatchFinset 0 by decide⟩, by simp⟩
  have hlip := heightZ_sub_le (A' i0) ⟨1, 1⟩ ⟨2, 1⟩
  dsimp only at hlip
  omega

end Papers.arxiv_2608_29086
