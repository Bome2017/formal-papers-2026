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

public import Papers.arxiv_2608_29086.ConeComplex

/-!
# Singularity Analysis of Loops and the Determining Equation

Formalizes the four-step singularity analysis pipeline of Section 3.2.8: passing from a loop
$L \in \mathrm{LOOP}(H_0)$ to a regular boundary-normal flow $\Psi_0 = \{L\} \in \mathrm{FLOW}(M)$,
the holes submesh $H = \bigcup \mathrm{HOLE}(M)$ satisfying $M \cup H = \mathrm{fillHoles}(M)$,
the determining equation
$\sum_{i \in I} \Psi(\mathrm{Cone}\, A_i, S_i) = \Psi_{\mathrm{Cone}\, \bigcup_{i \in s} A_i}|_M$
and its equivalent cohomological formulation $\beta = d^0(\alpha_{\mathrm{Cone}\, A}|_M)$,
Proposition `prop_defeq` Parts (1) and (3), loop/molecule specializations, and exactness of
canonical vector fields arising from closed cone-complex families on submeshes with
dual-connected vertex stars.

## Main declarations

* `flowOfLoop`, `flowOfLoop_isRegular`, `flowOfLoop_isBoundaryNormal`,
  `flowOfLoop_isCollectiveAffine`: Step 1–2 loop-to-flow construction and local affineness.
* `holesSubmesh`, `union_holesSubmesh_eq_fillHoles`, `geomRegion_union_holesSubmesh`: Step 3 holes
  submesh $H$ and extended region identity $|M \cup H| = |L|$.
* `SatisfiesDeterminingEq`, `eq_affineFlow_iff_vecField_eq_d0_potential`,
  `satisfiesDeterminingEq_iff_vecField_eq_d0`: Step 4 determining equation and potential-form
  equivalence.
* `no_singular_hole_of_isAffine`, `proposition_defeq_part1`, `isRegularLoop_of_determiningEq`,
  `isMolecule_of_determiningEq`: Proposition `prop_defeq` Part (1) and loop/molecule corollaries.
* `IsVertexConnected`, `exact_of_no_singular_hole`, `cohomologyClass_eq_zero_of_no_singular_hole`,
  `exists_singular_hole_of_not_exact`, `exists_closed_coneProd_of_isExact`,
  `proposition_defeq_part3`: hole-filling exactness, cone-complex lifting, and Proposition
  `prop_defeq` Part (3).
* `HasDualConnectedVertexStars`, `heightZ_eq_of_closed_of_dualAdj`,
  `heightZ_eq_of_closed_of_dualReachableIn_vertexStar`, `isExact_of_closed_coneProd`,
  `cohomologyClass_eq_zero_of_closed_coneProd`, `walkSum_closed_eq_zero_of_closed_coneProd`,
  `isExact_iff_exists_closed_coneProd`: height gluing and converse exactness from closed cone
  families.

## Source correspondence

* `manu2_Morikawa_2026.tex` (`arXiv:2608.29086`),
  Section 3.2.8 (Steps 1–4, Equation `eq_det`, and Proposition `prop_defeq` Parts (1) and (3)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29086

/-! ### Private Utility Helpers -/

private lemma vecFieldOfRegularFlow_congr {M : Submesh} {Ψ₁ Ψ₂ : Flow M}
    (h₁ : Ψ₁.IsRegular) (h₂ : Ψ₂.IsRegular) (heq : Ψ₁ = Ψ₂) :
    vecFieldOfRegularFlow Ψ₁ h₁ = vecFieldOfRegularFlow Ψ₂ h₂ := by
  subst heq; rfl

private lemma flowOfVecField_congr {M : Submesh} {β₁ β₂ : Cochain1 M}
    (h₁ : IsConsistentVecField β₁) (h₂ : IsConsistentVecField β₂) (heq : β₁ = β₂) :
    flowOfVecField β₁ h₁ = flowOfVecField β₂ h₂ := by
  subst heq; rfl

private lemma coordSum_surfaceVertex (C : TangentCone) (v : FlatVertex) :
    coordSum (surfaceVertex C v) = v.x + v.y + 3 * heightZ C v := by
  change (v.x + heightZ C v) + (v.y + heightZ C v) + heightZ C v = _
  omega

private lemma cochain0_eval_sub {M : Submesh} (α₁ α₂ : Cochain0 M) (v : FlatVertex)
    (hv : v ∈ vertexSet M) : (α₁ - α₂).eval v hv = α₁.eval v hv - α₂.eval v hv := rfl

private lemma vertexSet_mono {S M : Submesh} (hSM : S ⊆ M) : vertexSet S ⊆ vertexSet M := by
  rintro v ⟨t, ht, hvt⟩
  exact ⟨t, hSM ht, hvt⟩

private lemma edgeSet_mono {S M : Submesh} (hSM : S ⊆ M) : edgeSet S ⊆ edgeSet M := by
  rintro e ⟨t, ht, het⟩
  exact ⟨t, hSM ht, het⟩

private lemma vertex_mem_shared_edge_of_ne {t₁ t₂ : FlatTriangle} {e : FlatEdge}
    {v : FlatVertex} (hne : t₁ ≠ t₂) (he1 : e ∈ t₁.edges) (he2 : e ∈ t₂.edges)
    (hv1 : v ∈ t₁.vertexSet) (hv2 : v ∈ t₂.vertexSet) : v ∈ e.vertexSet := by
  by_contra hnot
  have hcard : 3 ≤ (t₁.vertexSet ∩ t₂.vertexSet).card := by
    have hle := Finset.card_le_card (Finset.insert_subset (Finset.mem_inter.mpr ⟨hv1, hv2⟩)
      (Finset.subset_inter (FlatTriangle.mem_edges_iff.mp he1)
        (FlatTriangle.mem_edges_iff.mp he2)))
    rwa [Finset.card_insert_of_notMem hnot, FlatEdge.card_vertexSet] at hle
  exact hne (FlatTriangle.vertexSet_inj
    ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [FlatTriangle.card_vertexSet]; exact hcard)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [FlatTriangle.card_vertexSet]; exact hcard))))

/-! ### Steps 1–4: Loop-to-Flow, Holes Submesh, and Determining Equation -/

/-- Step 1 (Section 3.2.8): The flow $\Psi_0 = \{L\} \in \mathrm{FLOW}(M)$ on the submesh
$M = \mathrm{Tri}(L)$ occupied by a trajectory `L` on `H₀`. -/
def flowOfLoop (L : Trajectory fullMesh) : Flow L.tris where
  normalEdges := L.normalEdges
  normalEdges_subset := L.normalEdges_subset

@[simp]
lemma flowOfLoop_normalEdges (L : Trajectory fullMesh) :
    (flowOfLoop L).normalEdges = L.normalEdges := rfl

/-- The flow induced by a loop `L` on its occupied submesh `L.tris` is regular. -/
lemma flowOfLoop_isRegular {L : Trajectory fullMesh} (hL : L.IsLoop) :
    (flowOfLoop L).IsRegular :=
  hL.2.1

/-- The flow induced by a loop `L` on its occupied submesh `L.tris` is boundary-normal. -/
lemma flowOfLoop_isBoundaryNormal {L : Trajectory fullMesh} (hL : L.IsLoop) :
    (flowOfLoop L).IsBoundaryNormal :=
  hL.2.2

/-- Step 2 (Section 3.2.8): The flow induced by a loop is a collective affine flow. -/
lemma flowOfLoop_isCollectiveAffine {L : Trajectory fullMesh} (hL : L.IsLoop) :
    IsCollectiveAffineFlow (flowOfLoop L) :=
  proposition_F (flowOfLoop L) (flowOfLoop_isRegular hL)

/-- Step 3 (Section 3.2.8): The submesh $H \subset H_0$ consisting of all triangles belonging to
bounded holes of `M`. -/
def holesSubmesh (M : Submesh) : Submesh :=
  ⋃₀ holesOf M

lemma mem_holesSubmesh_iff {M : Submesh} {t : FlatTriangle} :
    t ∈ holesSubmesh M ↔ ∃ U ∈ holesOf M, t ∈ U := Iff.rfl

/-- The union $M \cup H$ of a submesh with its holes submesh equals `fillHoles M`. -/
lemma union_holesSubmesh_eq_fillHoles (M : Submesh) :
    M ∪ holesSubmesh M = fillHoles M := by
  rw [holesSubmesh, Set.sUnion_eq_biUnion]
  rfl

/-- For any trajectory `L` on `H₀`, the geometric region $|M \cup H|$ equals the extended region
$|L|$. -/
lemma geomRegion_union_holesSubmesh (L : Trajectory fullMesh) :
    geomRegion (L.tris ∪ holesSubmesh L.tris) = L.extendedRegion := by
  rw [union_holesSubmesh_eq_fillHoles]
  rfl

/-- Step 4 (Section 3.2.8, Equation `eq_det`): The determining equation
$\sum_{i \in I} \Psi(\mathrm{Cone}\, A_i, S_i) = \Psi_{\mathrm{Cone}\, \bigcup_{i \in s} A_i}|_M$
for a collective affine flow on `M`. Taking `[Fintype V.I]` with `s = Finset.univ` (or
`∀ i : V.I, i ∈ s`) recovers the full-index union $\bigcup_{i \in I} A_i$; allowing any nonempty
finite subset `s : Finset V.I` strictly generalizes Part (1). -/
def SatisfiesDeterminingEq {M : Submesh} (V : OpenCovering M) (s : Finset V.I)
    (hs : s.Nonempty) (A : V.I → TangentCone) : Prop :=
  collectiveAffineFlow V A = affineFlow (TangentCone.biUnion s hs A) M

lemma satisfiesDeterminingEq_iff {M : Submesh} (V : OpenCovering M) (s : Finset V.I)
    (hs : s.Nonempty) (A : V.I → TangentCone) :
    SatisfiesDeterminingEq V s hs A ↔
      collectiveAffineFlow V A = affineFlow (TangentCone.biUnion s hs A) M := Iff.rfl

lemma isAffineFlow_of_determiningEq {M : Submesh} {V : OpenCovering M} {s : Finset V.I}
    {hs : s.Nonempty} {A : V.I → TangentCone} (hdet : SatisfiesDeterminingEq V s hs A) :
    IsAffineFlow (collectiveAffineFlow V A) :=
  ⟨TangentCone.biUnion s hs A, hdet⟩

/-- Step 4 (Section 3.2.8): A regular flow $\Psi_0 \in \mathrm{FLOW}(M)$ equals the affine flow
$\Psi_{\mathrm{Cone}\, A}|_M$ if and only if its canonical vector field $\beta_{\Psi_0}$ equals
$d^0(\alpha_{\mathrm{Cone}\, A}|_M)$. -/
lemma eq_affineFlow_iff_vecField_eq_d0_potential {M : Submesh} (Ψ₀ : Flow M)
    (hreg : Ψ₀.IsRegular) (C : TangentCone) :
    Ψ₀ = affineFlow C M ↔
      vecFieldOfRegularFlow Ψ₀ hreg =
        d0 M (Cochain0.restrict (Set.subset_univ M) (potentialOfCone C)) := by
  constructor
  · rintro rfl
    rw [vecFieldOfRegularFlow_affineFlow C M, vecFieldOfCone_restrict_eq_d0 C M]
  · intro h
    rw [← flowOfVecField_vecFieldOfRegularFlow Ψ₀ hreg,
      ← flowOfVecField_vecFieldOfRegularFlow (affineFlow C M) (affineFlow_isRegular C M)]
    exact flowOfVecField_congr _ _
      (h.trans ((vecFieldOfCone_restrict_eq_d0 C M).symm.trans
        (vecFieldOfRegularFlow_affineFlow C M).symm))

/-- Equivalent potential-coboundary formulation of the determining equation (`eq_det`) for a
consistent family of local affine flows. -/
lemma satisfiesDeterminingEq_iff_vecField_eq_d0 {M : Submesh} (V : OpenCovering M)
    (s : Finset V.I) (hs : s.Nonempty) (A : V.I → TangentCone)
    (hcons : IsConsistentFlowFamily V (fun i => affineFlow (A i) (V.S i))) :
    SatisfiesDeterminingEq V s hs A ↔
      vecFieldOfRegularFlow (collectiveAffineFlow V A)
        ((collectiveFlow_isRegular_iff V _ hcons).mpr
          fun i => affineFlow_isRegular (A i) (V.S i)) =
        d0 M (Cochain0.restrict (Set.subset_univ M)
          (potentialOfCone (TangentCone.biUnion s hs A))) :=
  eq_affineFlow_iff_vecField_eq_d0_potential (collectiveAffineFlow V A)
    ((collectiveFlow_isRegular_iff V _ hcons).mpr fun i => affineFlow_isRegular (A i) (V.S i))
    (TangentCone.biUnion s hs A)

/-! ### Hole Boundary Geometry and Proposition `prop_defeq` Part (1) -/

/-- Every boundary edge of a bounded hole $U \in \mathrm{HOLE}(M)$ is also a boundary edge of
`M`. -/
lemma boundaryEdges_hole_subset {M U : Submesh} (hU : U ∈ holesOf M) :
    boundaryEdges U ⊆ boundaryEdges M := by
  intro e he
  rcases (mem_boundaryEdges_iff.mp he) with ⟨heU, s, hsnotU, hes⟩
  rcases mem_edgeSet_iff.mp heU with ⟨t, htU, het⟩
  have hne : t ≠ s := fun h => hsnotU (h ▸ htU)
  have hs_eq : s = e.otherTriangle t := FlatEdge.eq_otherTriangle_of_mem_edges het hes hne
  have hsM : s ∈ M := hs_eq ▸ hole_otherTriangle_mem_of_notMem hU htU het (hs_eq ▸ hsnotU)
  exact mem_boundaryEdges_iff.mpr
    ⟨mem_edgeSet_iff.mpr ⟨s, hsM, hes⟩, t, hole_subset_compl hU htU, het⟩

/-- Distinct bounded holes of a submesh `M` have disjoint edge sets. -/
lemma edgeSet_disjoint_holes {M U₁ U₂ : Submesh} (h1 : U₁ ∈ holesOf M) (h2 : U₂ ∈ holesOf M)
    (hne : U₁ ≠ U₂) : Disjoint (edgeSet U₁) (edgeSet U₂) := by
  rw [Set.disjoint_left]
  intro e he1 he2
  rcases mem_edgeSet_iff.mp he1 with ⟨t₁, ht1, het1⟩
  rcases mem_edgeSet_iff.mp he2 with ⟨t₂, ht2, het2⟩
  have ht2not : t₂ ∉ U₁ := fun h => Set.disjoint_left.mp (holesOf_disjoint h1 h2 hne) h ht2
  have hne_t : t₁ ≠ t₂ := fun h => ht2not (h ▸ ht1)
  have ht2_eq : t₂ = e.otherTriangle t₁ := FlatEdge.eq_otherTriangle_of_mem_edges het1 het2 hne_t
  have ht2M : t₂ ∈ M := ht2_eq ▸ hole_otherTriangle_mem_of_notMem h1 ht1 het1 (ht2_eq ▸ ht2not)
  exact hole_subset_compl h2 ht2 ht2M

/-- Any edge shared by `M` and a bounded hole $U \in \mathrm{HOLE}(M)$ is a boundary edge of both
`M` and `U`. -/
lemma mem_boundaryEdges_of_mem_edgeSet_inter_hole {M U : Submesh} (hU : U ∈ holesOf M)
    {e : FlatEdge} (heM : e ∈ edgeSet M) (heU : e ∈ edgeSet U) :
    e ∈ boundaryEdges M ∧ e ∈ boundaryEdges U := by
  rcases mem_edgeSet_iff.mp heM with ⟨t₁, ht1M, het1⟩
  rcases mem_edgeSet_iff.mp heU with ⟨t₂, ht2U, het2⟩
  have ht2notM : t₂ ∉ M := hole_subset_compl hU ht2U
  have ht1notU : t₁ ∉ U := fun h => hole_subset_compl hU h ht1M
  exact ⟨mem_boundaryEdges_iff.mpr ⟨heM, t₂, ht2notM, het2⟩,
    mem_boundaryEdges_iff.mpr ⟨heU, t₁, ht1notU, het1⟩⟩

/-- Every boundary edge of the exterior `(fillHoles M)ᶜ` is a boundary edge of `M`. -/
lemma boundaryEdges_compl_fillHoles_subset (M : Submesh) :
    boundaryEdges (fillHoles M)ᶜ ⊆ boundaryEdges M := by
  intro e he
  rcases mem_boundaryEdges_iff.mp he with ⟨heOut, tIn, htIn_not, hetIn⟩
  rcases mem_edgeSet_iff.mp heOut with ⟨tOut, htOut, hetOut⟩
  have htIn_fill : tIn ∈ fillHoles M := not_not.mp htIn_not
  have hne : tIn ≠ tOut := fun h => htOut (h ▸ htIn_fill)
  have htOut_eq : tOut = e.otherTriangle tIn :=
    FlatEdge.eq_otherTriangle_of_mem_edges hetIn hetOut hne
  have htOut_notM : tOut ∉ M := fun h => htOut (subset_fillHoles M h)
  rcases htIn_fill with htInM | htInU
  · exact mem_boundaryEdges_iff.mpr ⟨mem_edgeSet_iff.mpr ⟨tIn, htInM, hetIn⟩, tOut, htOut_notM,
      hetOut⟩
  · rcases Set.mem_iUnion₂.mp htInU with ⟨U, hU, htInU'⟩
    have htOut_notU : tOut ∉ U := fun h =>
      htOut (Set.mem_union_right M (Set.mem_iUnion₂.mpr ⟨U, hU, h⟩))
    have htOutM : tOut ∈ M :=
      htOut_eq ▸ hole_otherTriangle_mem_of_notMem hU htInU' hetIn (htOut_eq ▸ htOut_notU)
    exact absurd htOutM htOut_notM

/-- Any boundary-normal affine flow on `M` induces a regular boundary-normal flow on every bounded
hole of `M`, so no bounded hole of `M` is singular. -/
lemma no_singular_hole_of_isAffine {M : Submesh} {Ψ₀ : Flow M}
    (hbd : Ψ₀.IsBoundaryNormal) (haff : IsAffineFlow Ψ₀) :
    ∀ U ∈ holesOf M, ¬ IsSingular U := by
  rcases haff with ⟨C, rfl⟩
  intro U hU hsing
  apply hsing
  refine (isLoopDecomposable_iff_exists_flow (Set.subset_univ U) hU.1 (hole_nonempty hU)).mpr ?_
  refine ⟨(flowOfCone C).restrict U, flowOfCone_restrict_isRegular C U, fun e he => ?_⟩
  have heM : e ∈ boundaryEdges M := boundaryEdges_hole_subset hU he
  have heC : e ∈ (flowOfCone C).normalEdges :=
    (Flow.mem_restrict_normalEdges (flowOfCone C) M).mp (hbd e heM) |>.1
  exact (Flow.mem_restrict_normalEdges (flowOfCone C) U).mpr ⟨heC, (mem_boundaryEdges_iff.mp he).1⟩

/-- **Repaired Proposition `prop_defeq` Part (1)** (Section 3.2.8): If a boundary-normal collective
affine flow satisfies the determining equation, then none of its bounded holes are singular.
(`IsBoundaryNormal` is necessary; see `erratum_prop_defeq_part1_no_bd` in
`PropDefeqErrata.lean`.) -/
theorem proposition_defeq_part1 {M : Submesh} (V : OpenCovering M) (s : Finset V.I)
    (hs : s.Nonempty) (A : V.I → TangentCone)
    (hbd : (collectiveAffineFlow V A).IsBoundaryNormal)
    (hdet : SatisfiesDeterminingEq V s hs A) :
    ∀ U ∈ holesOf M, ¬ IsSingular U :=
  no_singular_hole_of_isAffine hbd (isAffineFlow_of_determiningEq hdet)

/-- Full-index specialization of Repaired Proposition `prop_defeq` Part (1) over `[Fintype V.I]`
using `Finset.univ` (modeling $\bigcup_{i \in I} A_i$ verbatim). -/
theorem proposition_defeq_part1_univ {M : Submesh} (V : OpenCovering M)
    [Fintype V.I] [Nonempty V.I] (A : V.I → TangentCone)
    (hbd : (collectiveAffineFlow V A).IsBoundaryNormal)
    (hdet : SatisfiesDeterminingEq V Finset.univ Finset.univ_nonempty A) :
    ∀ U ∈ holesOf M, ¬ IsSingular U :=
  proposition_defeq_part1 V Finset.univ Finset.univ_nonempty A hbd hdet

/-- Loop specialization of Proposition `prop_defeq` Part (1): if the flow of a loop `L` on `H₀`
equals a collective affine flow satisfying the determining equation, then `L` is a regular loop. -/
lemma isRegularLoop_of_determiningEq {L : Trajectory fullMesh} (hL : L.IsLoop)
    (V : OpenCovering L.tris) (s : Finset V.I) (hs : s.Nonempty) (A : V.I → TangentCone)
    (hflow : flowOfLoop L = collectiveAffineFlow V A)
    (hdet : SatisfiesDeterminingEq V s hs A) :
    L.IsRegularLoop := by
  have hbd : (collectiveAffineFlow V A).IsBoundaryNormal :=
    hflow ▸ flowOfLoop_isBoundaryNormal hL
  have hns := proposition_defeq_part1 V s hs A hbd hdet
  refine ⟨⟨hL, fun U hU => not_not.mp (hns U hU)⟩, ?_⟩
  let C : TangentCone := TangentCone.biUnion s hs A
  have hLC : flowOfLoop L = affineFlow C L.tris := hflow.trans hdet
  refine ⟨(flowOfCone C).restrict L.extendedSubmeshᶜ,
    flowOfCone_restrict_isRegular C L.extendedSubmeshᶜ, fun e he => ?_⟩
  have heM : e ∈ boundaryEdges L.tris := boundaryEdges_compl_fillHoles_subset L.tris he
  have heN : e ∈ (affineFlow C L.tris).normalEdges := hLC ▸ flowOfLoop_isBoundaryNormal hL e heM
  exact (Flow.mem_restrict_normalEdges (flowOfCone C) L.extendedSubmeshᶜ).mpr
    ⟨((Flow.mem_restrict_normalEdges (flowOfCone C) L.tris).mp heN).1,
      (mem_boundaryEdges_iff.mp he).1⟩

/-- Molecule specialization of Proposition `prop_defeq` Part (1): a loop whose flow equals a
collective affine flow satisfying the determining equation is a molecule. -/
lemma isMolecule_of_determiningEq {L : Trajectory fullMesh} (hL : L.IsLoop)
    (V : OpenCovering L.tris) (s : Finset V.I) (hs : s.Nonempty)
    (A : V.I → TangentCone) (hflow : flowOfLoop L = collectiveAffineFlow V A)
    (hdet : SatisfiesDeterminingEq V s hs A) :
    L.IsMolecule :=
  ⟨(isRegularLoop_of_determiningEq hL V s hs A hflow hdet).1, hL.finite_extendedSubmesh⟩

/-! ### Exactness from Non-Singular Holes and Proposition `prop_defeq` Part (3) -/

/-- A submesh `S` is vertex-connected if any two vertices of `S` are joined by a directed
`MeshWalk` inside `S`. -/
def IsVertexConnected (S : Submesh) : Prop :=
  ∀ u ∈ vertexSet S, ∀ v ∈ vertexSet S, Nonempty (MeshWalk S u v)

/-- If a regular boundary-normal flow `Ψ₀` on `M` has no singular bounded holes, then it extends
to a regular flow on the hole-free submesh `fillHoles M`, and consequently its canonical vector
field `vecFieldOfRegularFlow Ψ₀ hreg` is exact. -/
lemma exact_of_no_singular_hole {M : Submesh} (Ψ₀ : Flow M)
    (hreg : Ψ₀.IsRegular) (hbd : Ψ₀.IsBoundaryNormal)
    (hns : ∀ U ∈ holesOf M, ¬ IsSingular U) :
    IsExact (vecFieldOfRegularFlow Ψ₀ hreg) := by
  have hex : ∀ U : holesOf M, ∃ Φ : Flow U.1, Φ.IsRegular ∧ Φ.IsBoundaryNormal := fun U =>
    (isLoopDecomposable_iff_exists_flow (Set.subset_univ U.1) U.2.1 (hole_nonempty U.2)).mp
      (not_not.mp (hns U.1 U.2))
  let Φ : ∀ U : holesOf M, Flow U.1 := fun U => (hex U).choose
  have hΦ_reg : ∀ U : holesOf M, (Φ U).IsRegular := fun U => (hex U).choose_spec.1
  have hΦ_bd : ∀ U : holesOf M, (Φ U).IsBoundaryNormal := fun U => (hex U).choose_spec.2
  have hU_sub : ∀ U : holesOf M, U.1 ⊆ fillHoles M := fun U t ht =>
    Set.mem_union_right M (Set.mem_iUnion₂.mpr ⟨U.1, U.2, ht⟩)
  let Ψext : Flow (fillHoles M) :=
    { normalEdges := Ψ₀.normalEdges ∪ ⋃ U : holesOf M, (Φ U).normalEdges
      normalEdges_subset := by
        rintro e (heM | heU)
        · exact edgeSet_mono (subset_fillHoles M) (Ψ₀.normalEdges_subset heM)
        · rcases Set.mem_iUnion.mp heU with ⟨U, heU'⟩
          exact edgeSet_mono (hU_sub U) ((Φ U).normalEdges_subset heU') }
  have hΨ_M : Ψext.restrict M = Ψ₀ := by
    refine Flow.ext <| Set.ext fun e => ?_
    rw [Flow.mem_restrict_normalEdges]
    constructor
    · rintro ⟨heM | heU, heEdgeM⟩
      · exact heM
      · rcases Set.mem_iUnion.mp heU with ⟨U, heU'⟩
        have hbdM := (mem_boundaryEdges_of_mem_edgeSet_inter_hole U.2 heEdgeM
          ((Φ U).normalEdges_subset heU')).1
        exact hbd e hbdM
    · intro heM
      exact ⟨Or.inl heM, Ψ₀.normalEdges_subset heM⟩
  have hΨ_U : ∀ U : holesOf M, Ψext.restrict U.1 = Φ U := by
    intro U
    refine Flow.ext <| Set.ext fun e => ?_
    rw [Flow.mem_restrict_normalEdges]
    constructor
    · rintro ⟨heM | heV, heEdgeU⟩
      · have hbdU := (mem_boundaryEdges_of_mem_edgeSet_inter_hole U.2
          (Ψ₀.normalEdges_subset heM) heEdgeU).2
        exact hΦ_bd U e hbdU
      · rcases Set.mem_iUnion.mp heV with ⟨V, heV'⟩
        by_cases hVU : V = U
        · subst hVU; exact heV'
        · exfalso
          exact Set.disjoint_left.mp
            (edgeSet_disjoint_holes V.2 U.2 fun h => hVU (Subtype.ext h))
            ((Φ V).normalEdges_subset heV') heEdgeU
    · intro heU
      exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨U, heU⟩), (Φ U).normalEdges_subset heU⟩
  have hΨ_reg : Ψext.IsRegular := by
    intro t ht
    rcases ht with htM | htU
    · refine (Ψext.restrict_isRegularTri htM).mp ?_
      rw [hΨ_M]
      exact hreg t htM
    · rcases Set.mem_iUnion₂.mp htU with ⟨U, hU, htU'⟩
      refine (Ψext.restrict_isRegularTri htU').mp ?_
      rw [hΨ_U ⟨U, hU⟩]
      exact hΦ_reg ⟨U, hU⟩ t htU'
  rcases isExact_of_isClosed_of_isHoleFree (isHoleFree_fillHoles M)
      (vecFieldOfRegularFlow_isClosed Ψext hΨ_reg) with ⟨αExt, hαExt⟩
  refine ⟨Cochain0.restrict (subset_fillHoles M) αExt, ?_⟩
  rw [← d0_restrict (subset_fillHoles M) αExt, hαExt,
    vecFieldOfRegularFlow_restrict (subset_fillHoles M) Ψext hΨ_reg]
  exact vecFieldOfRegularFlow_congr _ _ hΨ_M

/-- Cohomology vanishing for any regular boundary-normal flow with no singular holes. -/
lemma cohomologyClass_eq_zero_of_no_singular_hole {M : Submesh} (Ψ₀ : Flow M)
    (hreg : Ψ₀.IsRegular) (hbd : Ψ₀.IsBoundaryNormal)
    (hns : ∀ U ∈ holesOf M, ¬ IsSingular U) :
    cohomologyClass (vecFieldOfRegularFlow Ψ₀ hreg)
      (vecFieldOfRegularFlow_isClosed Ψ₀ hreg) = 0 :=
  (cohomologyClass_eq_zero_iff _).mpr (exact_of_no_singular_hole Ψ₀ hreg hbd hns)

/-- Contrapositive of `exact_of_no_singular_hole`: non-exactness of the canonical vector field of
a regular boundary-normal flow forces the existence of a singular bounded hole. -/
lemma exists_singular_hole_of_not_exact {M : Submesh} (Ψ₀ : Flow M)
    (hreg : Ψ₀.IsRegular) (hbd : Ψ₀.IsBoundaryNormal)
    (hnot : ¬ IsExact (vecFieldOfRegularFlow Ψ₀ hreg)) :
    ∃ U ∈ holesOf M, IsSingular U := by
  by_contra hnone
  push Not at hnone
  exact hnot (exact_of_no_singular_hole Ψ₀ hreg hbd hnone)

private def vertexWalkSetoid (M : Submesh) : Setoid (VertexOf M) where
  r u v := Nonempty (MeshWalk M u.1 v.1)
  iseqv :=
    ⟨fun u => ⟨.nil u.1 u.2⟩, fun ⟨w⟩ => ⟨walkReverse w⟩, fun ⟨w₁⟩ ⟨w₂⟩ => ⟨walkConcat w₁ w₂⟩⟩

private lemma eval_sub_coord_modEq_of_walk {M : Submesh} {Ψ : Flow M} (hreg : Ψ.IsRegular)
    {α : Cochain0 M} (hα : d0 M α = vecFieldOfRegularFlow Ψ hreg)
    {u v : FlatVertex} (w : MeshWalk M u v) :
    α.eval v w.end_mem - (v.x + v.y) ≡ α.eval u w.start_mem - (u.x + u.y) [ZMOD 3] := by
  induction w with
  | nil _ _ => exact Int.ModEq.rfl
  | cons e _ ih =>
    have hmod := vecFieldOfRegularFlow_mod_three Ψ hreg e
    rw [← hα, d0_eval] at hmod
    rcases Int.modEq_iff_dvd.mp hmod with ⟨k, hk⟩
    have hstep : α.eval e.v e.v_mem_vertexSet - (e.v.x + e.v.y) ≡
        α.eval e.u e.u_mem_vertexSet - (e.u.x + e.u.y) [ZMOD 3] :=
      Int.modEq_iff_dvd.mpr ⟨k, by omega⟩
    exact ih.trans hstep

/-- If the canonical vector field of a consistent collective affine flow over vertex-connected
patches is exact, then the local tangent cones can be diagonally shifted to form a closed family
in the cone complex without changing any local affine flow. -/
lemma exists_closed_coneProd_of_isExact {M : Submesh} (V : OpenCovering M)
    (hconn : ∀ i : V.I, IsVertexConnected (V.S i))
    (A : V.I → TangentCone)
    (hcons : IsConsistentFlowFamily V (fun i => affineFlow (A i) (V.S i)))
    (hexact : IsExact (vecFieldOfRegularFlow (collectiveAffineFlow V A)
      ((collectiveFlow_isRegular_iff V _ hcons).mpr
        fun i => affineFlow_isRegular (A i) (V.S i)))) :
    ∃ A' : V.I → TangentCone,
      (∀ i, affineFlow (A' i) (V.S i) = affineFlow (A i) (V.S i)) ∧
      IsClosedConeProd V (fun i => restrictCone (A' i) (V.S i)) := by
  let Ψ : Flow M := collectiveAffineFlow V A
  have hreg : Ψ.IsRegular :=
    (collectiveFlow_isRegular_iff V _ hcons).mpr fun i => affineFlow_isRegular (A i) (V.S i)
  rcases hexact with ⟨α, hα⟩
  let base : VertexOf M → VertexOf M := fun v => Quotient.out (Quotient.mk (vertexWalkSetoid M) v)
  have hreach : ∀ v : VertexOf M, Nonempty (MeshWalk M (base v).1 v.1) := fun v =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (vertexWalkSetoid M) v))
  let f : VertexOf M → ℤ := fun w => α.eval w.1 w.2 - (w.1.x + w.1.y)
  let c : VertexOf M → ℤ := fun v => f (base v)
  let α' : Cochain0 M := Cochain0.ofFun fun v => α.eval v.1 v.2 - c v
  have hd0α' : d0 M α' = vecFieldOfRegularFlow Ψ hreg := by
    rw [← hα]
    refine Cochain1.ext_eval fun e => ?_
    rw [d0_eval, d0_eval, Cochain0.ofFun_eval, Cochain0.ofFun_eval]
    have hbase : base ⟨e.u, e.u_mem_vertexSet⟩ = base ⟨e.v, e.v_mem_vertexSet⟩ :=
      congrArg Quotient.out
        (Quotient.sound (s := vertexWalkSetoid M) ⟨MeshWalk.single e⟩)
    have hc : c ⟨e.u, e.u_mem_vertexSet⟩ = c ⟨e.v, e.v_mem_vertexSet⟩ := congrArg f hbase
    dsimp only at hc ⊢
    omega
  have hdiv : ∀ v : VertexOf M, (3 : ℤ) ∣ (α'.eval v.1 v.2 - (v.1.x + v.1.y)) := by
    rintro ⟨v, hv⟩
    rcases hreach ⟨v, hv⟩ with ⟨w⟩
    rcases Int.modEq_iff_dvd.mp (eval_sub_coord_modEq_of_walk hreg hα w) with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    rw [Cochain0.ofFun_eval]
    dsimp only [c, f] at hq ⊢
    omega
  let hglob : VertexOf M → ℤ := fun v => (α'.eval v.1 v.2 - (v.1.x + v.1.y)) / 3
  have hhglob : ∀ v : VertexOf M, α'.eval v.1 v.2 = v.1.x + v.1.y + 3 * hglob v := by
    intro v
    rcases hdiv v with ⟨q, hq⟩
    dsimp only [hglob]
    omega
  have hconst : ∀ i : V.I, ∃ d : ℤ, ∀ (v : FlatVertex) (hv : v ∈ vertexSet (V.S i)),
      3 * (heightZ (A i) v - hglob ⟨v, vertexSet_mono (V.subset i) hv⟩) = d := by
    intro i
    have hsub_u : V.S i ⊆ fullMesh := Set.subset_univ (V.S i)
    let diff : Cochain0 (V.S i) :=
      Cochain0.restrict hsub_u (potentialOfCone (A i)) - Cochain0.restrict (V.subset i) α'
    have hdiff0 : d0 (V.S i) diff = 0 := by
      have h1 : d0 (V.S i) (Cochain0.restrict hsub_u (potentialOfCone (A i))) =
          vecFieldOfRegularFlow (affineFlow (A i) (V.S i)) (affineFlow_isRegular (A i) (V.S i)) :=
        (vecFieldOfCone_restrict_eq_d0 (A i) (V.S i)).symm.trans
          (vecFieldOfRegularFlow_affineFlow (A i) (V.S i)).symm
      rw [map_sub, h1, ← d0_restrict (V.subset i) α', hd0α',
        vecFieldOfRegularFlow_restrict (V.subset i) Ψ hreg]
      refine sub_eq_zero.mpr (vecFieldOfRegularFlow_congr _ _ ?_)
      exact (collectiveFlow_restrict V (fun j => affineFlow (A j) (V.S j)) hcons i).symm
    rcases (d0_eq_zero_iff_const_on_connected (hconn i) diff).mp hdiff0 with ⟨d, hd⟩
    refine ⟨d, fun v hv => ?_⟩
    have hv_eq := hd v hv
    rw [cochain0_eval_sub, Cochain0.restrict_eval hsub_u (potentialOfCone (A i)),
      Cochain0.restrict_eval, potentialOfCone_eval, coordSum_surfaceVertex,
      hhglob ⟨v, vertexSet_mono (V.subset i) hv⟩] at hv_eq
    dsimp only at hv_eq
    omega
  let A' : V.I → TangentCone := fun i => (A i).shift (-(hconst i).choose / 3)
  refine ⟨A', fun i => affineFlow_shift _ (A i) (V.S i),
    (isClosedConeProd_iff_eq_on_inter V A').mpr fun i j v hv => ?_⟩
  have hvi : v ∈ vertexSet (V.S i) := vertexSet_mono Set.inter_subset_left hv
  have hvj : v ∈ vertexSet (V.S j) := vertexSet_mono Set.inter_subset_right hv
  have hi := (hconst i).choose_spec v hvi
  have hj := (hconst j).choose_spec v hvj
  dsimp only [A']
  rw [heightZ_shift, heightZ_shift]
  omega

/-- **Repaired Proposition `prop_defeq` Part (3)** (Section 3.2.8): If a boundary-normal collective
affine flow over vertex-connected patches admits no flow-preserving closed lift in the cone complex,
then the submesh contains a singular bounded hole. (Both `IsBoundaryNormal` and `IsVertexConnected`
are necessary; see `erratum_prop_defeq_part3_no_bd` and `erratum_prop_defeq_part3_no_conn` in
`PropDefeqErrata.lean`.) -/
theorem proposition_defeq_part3 {M : Submesh} (V : OpenCovering M)
    (hconn : ∀ i : V.I, IsVertexConnected (V.S i))
    (A : V.I → TangentCone)
    (hcons : IsConsistentFlowFamily V (fun i => affineFlow (A i) (V.S i)))
    (hbd : (collectiveAffineFlow V A).IsBoundaryNormal)
    (hno : ¬ ∃ A' : V.I → TangentCone,
      (∀ i, affineFlow (A' i) (V.S i) = affineFlow (A i) (V.S i)) ∧
      IsClosedConeProd V (fun i => restrictCone (A' i) (V.S i))) :
    ∃ U ∈ holesOf M, IsSingular U := by
  by_contra hnone
  push Not at hnone
  have hreg : (collectiveAffineFlow V A).IsRegular :=
    (collectiveFlow_isRegular_iff V _ hcons).mpr fun i => affineFlow_isRegular (A i) (V.S i)
  exact hno (exists_closed_coneProd_of_isExact V hconn A hcons
    (exact_of_no_singular_hole (collectiveAffineFlow V A) hreg hbd hnone))

/-! ### Height Gluing and Converse Exactness from Closed Cone Products -/

/-- A submesh `M` has dual-connected vertex stars (no pinch vertices) if any two triangles of `M`
incident to a vertex `v` are connected by edge-adjacent triangles inside `vertexStar M v`. -/
def HasDualConnectedVertexStars (M : Submesh) : Prop :=
  ∀ v ∈ vertexSet M, ∀ t₁ ∈ vertexStar M v, ∀ t₂ ∈ vertexStar M v,
    dualReachableIn (vertexStar M v) t₁ t₂

/-- Across any two edge-adjacent triangles `t₁ ∈ V.S i` and `t₂ ∈ V.S j`, a closed family of
restricted tangent cones assigns the same `heightZ` on every endpoint of their shared edge. -/
lemma heightZ_eq_of_closed_of_dualAdj {M : Submesh} (V : OpenCovering M)
    (A : V.I → TangentCone)
    (hclosed : IsClosedConeProd V (fun i => restrictCone (A i) (V.S i)))
    {i j : V.I} {t₁ t₂ : FlatTriangle} {e : FlatEdge}
    (hne : t₁ ≠ t₂) (h1 : t₁ ∈ V.S i) (h2 : t₂ ∈ V.S j)
    (he1 : e ∈ t₁.edges) (he2 : e ∈ t₂.edges) {v : FlatVertex} (hv : v ∈ e.vertexSet) :
    heightZ (A i) v = heightZ (A j) v := by
  rcases V.exists_both_mem hne (V.subset i h1) (V.subset j h2) he1 he2 with ⟨k, ht1k, ht2k⟩
  have h_inter := (isClosedConeProd_iff_eq_on_inter V A).mp hclosed
  have h_ik : heightZ (A i) v = heightZ (A k) v :=
    h_inter i k v ⟨t₁, ⟨h1, ht1k⟩, FlatTriangle.mem_edges_iff.mp he1 hv⟩
  have h_kj : heightZ (A k) v = heightZ (A j) v :=
    h_inter k j v ⟨t₂, ⟨ht2k, h2⟩, FlatTriangle.mem_edges_iff.mp he2 hv⟩
  exact h_ik.trans h_kj

/-- Chaining `heightZ` equality across a dual-graph path inside `vertexStar M v`: if `t₁ ∈ V.S i`
and `t₂ ∈ V.S j` are dual-reachable in `vertexStar M v`, then any closed cone family assigns the
same height at `v` on patches `i` and `j`. -/
lemma heightZ_eq_of_closed_of_dualReachableIn_vertexStar {M : Submesh} (V : OpenCovering M)
    (A : V.I → TangentCone)
    (hclosed : IsClosedConeProd V (fun i => restrictCone (A i) (V.S i)))
    {v : FlatVertex} {t₁ t₂ : FlatTriangle} (hv1 : v ∈ t₁.vertexSet)
    (hreach : dualReachableIn (vertexStar M v) t₁ t₂)
    {i j : V.I} (h1 : t₁ ∈ V.S i) (h2 : t₂ ∈ V.S j) :
    heightZ (A i) v = heightZ (A j) v := by
  induction hreach generalizing j with
  | refl =>
    exact (isClosedConeProd_iff_eq_on_inter V A).mp hclosed i j v ⟨t₁, ⟨h1, h2⟩, hv1⟩
  | @tail a b _ hab ih =>
    rcases hab with ⟨ha_star, hb_star, hne, e, hea, heb⟩
    rcases V.exists_mem (mem_vertexStar_iff.mp ha_star).1 with ⟨k, hak⟩
    have hv_e : v ∈ e.vertexSet := vertex_mem_shared_edge_of_ne hne hea heb
      (mem_vertexStar_iff.mp ha_star).2 (mem_vertexStar_iff.mp hb_star).2
    exact (ih hak).trans (heightZ_eq_of_closed_of_dualAdj V A hclosed hne hak h2 hea heb hv_e)

/-- Converse exactness lemma: if a local tangent-cone family on an open covering of a submesh
without pinch vertices (`HasDualConnectedVertexStars M`) is closed in the cone complex, then the
canonical vector field of its collective affine flow is exact. -/
lemma isExact_of_closed_coneProd {M : Submesh} (V : OpenCovering M)
    (hstar : HasDualConnectedVertexStars M) (A : V.I → TangentCone)
    (hclosed : IsClosedConeProd V (fun i => restrictCone (A i) (V.S i))) :
    IsExact (vecFieldOfRegularFlow (collectiveAffineFlow V A)
      ((collectiveFlow_isRegular_iff V _ (lemma_H_forward V A hclosed)).mpr
        fun i => affineFlow_isRegular (A i) (V.S i))) := by
  have hcons := lemma_H_forward V A hclosed
  let Ψ : Flow M := collectiveAffineFlow V A
  have hreg : Ψ.IsRegular :=
    (collectiveFlow_isRegular_iff V _ hcons).mpr fun i => affineFlow_isRegular (A i) (V.S i)
  have hv_patch : ∀ v : VertexOf M, ∃ i : V.I, ∃ t ∈ V.S i, v.1 ∈ t.vertexSet := by
    intro v
    rcases mem_vertexSet_iff.mp v.2 with ⟨t, htM, hvt⟩
    rcases V.exists_mem htM with ⟨i, hti⟩
    exact ⟨i, t, hti, hvt⟩
  let pickI : VertexOf M → V.I := fun v => (hv_patch v).choose
  let α : Cochain0 M := Cochain0.ofFun fun v => coordSum (surfaceVertex (A (pickI v)) v.1)
  have hagree : ∀ (v : VertexOf M) (i : V.I) (t : FlatTriangle),
      t ∈ V.S i → v.1 ∈ t.vertexSet →
      α.eval v.1 v.2 = coordSum (surfaceVertex (A i) v.1) := by
    intro v i t hti hvt
    rcases (hv_patch v).choose_spec with ⟨t₀, ht₀i, hvt₀⟩
    have ht₀_star : t₀ ∈ vertexStar M v.1 :=
      mem_vertexStar_iff.mpr ⟨V.subset (pickI v) ht₀i, hvt₀⟩
    have ht_star : t ∈ vertexStar M v.1 := mem_vertexStar_iff.mpr ⟨V.subset i hti, hvt⟩
    have hreach := hstar v.1 v.2 t₀ ht₀_star t ht_star
    have hh := heightZ_eq_of_closed_of_dualReachableIn_vertexStar V A hclosed hvt₀ hreach ht₀i hti
    rw [Cochain0.ofFun_eval, coordSum_surfaceVertex, coordSum_surfaceVertex, hh]
  refine ⟨α, Cochain1.ext_eval fun e => ?_⟩
  rcases mem_edgeSet_iff.mp e.mem with ⟨t, htM, hte⟩
  rcases V.exists_mem htM with ⟨i, hti⟩
  have ⟨hut, hvt⟩ := (FlatTriangle.mem_edges_mk_iff e.isEdge).mp hte
  let ei : OrientedEdge (V.S i) := ⟨e.u, e.v, e.isEdge, mem_edgeSet_iff.mpr ⟨t, hti, hte⟩⟩
  have hrhs : (vecFieldOfRegularFlow Ψ hreg).eval e =
      coordSum (surfaceVertex (A i) e.v) - coordSum (surfaceVertex (A i) e.u) := by
    have hsub_u : V.S i ⊆ fullMesh := Set.subset_univ (V.S i)
    have h1 := Cochain1.restrict_eval (V.subset i) (vecFieldOfRegularFlow Ψ hreg) ei
    have hres : Ψ.restrict (V.S i) = affineFlow (A i) (V.S i) :=
      collectiveFlow_restrict V (fun j => affineFlow (A j) (V.S j)) hcons i
    have h2 : Cochain1.restrict (V.subset i) (vecFieldOfRegularFlow Ψ hreg) =
        Cochain1.restrict hsub_u (vecFieldOfCone (A i)) := by
      rw [vecFieldOfRegularFlow_restrict (V.subset i) Ψ hreg,
        vecFieldOfRegularFlow_congr _ (affineFlow_isRegular (A i) (V.S i)) hres,
        vecFieldOfRegularFlow_affineFlow (A i) (V.S i)]
      rfl
    have h3 : (Cochain1.restrict hsub_u (vecFieldOfCone (A i))).eval ei =
        coordSum (surfaceVertex (A i) e.v) - coordSum (surfaceVertex (A i) e.u) := by
      rw [Cochain1.restrict_eval hsub_u (vecFieldOfCone (A i)) ei, vecFieldOfCone_eval]
    exact h1.symm.trans ((congrArg (fun β : Cochain1 (V.S i) => β.eval ei) h2).trans h3)
  rw [d0_eval, hagree ⟨e.v, e.v_mem_vertexSet⟩ i t hti hvt,
    hagree ⟨e.u, e.u_mem_vertexSet⟩ i t hti hut, hrhs]

/-- On a submesh with dual-connected vertex stars, a closed cone family yields a vanishing first
cohomology class in `H^1(M)`. -/
lemma cohomologyClass_eq_zero_of_closed_coneProd {M : Submesh} (V : OpenCovering M)
    (hstar : HasDualConnectedVertexStars M) (A : V.I → TangentCone)
    (hclosed : IsClosedConeProd V (fun i => restrictCone (A i) (V.S i))) :
    cohomologyClass (vecFieldOfRegularFlow (collectiveAffineFlow V A)
        ((collectiveFlow_isRegular_iff V _ (lemma_H_forward V A hclosed)).mpr
          fun i => affineFlow_isRegular (A i) (V.S i)))
      (vecFieldOfRegularFlow_isClosed _ _) = 0 :=
  (cohomologyClass_eq_zero_iff _).mpr (isExact_of_closed_coneProd V hstar A hclosed)

/-- On a submesh with dual-connected vertex stars, the discrete line integral around any closed
walk of the canonical vector field of a closed cone family vanishes. -/
lemma walkSum_closed_eq_zero_of_closed_coneProd {M : Submesh} (V : OpenCovering M)
    (hstar : HasDualConnectedVertexStars M) (A : V.I → TangentCone)
    (hclosed : IsClosedConeProd V (fun i => restrictCone (A i) (V.S i)))
    {v₀ : FlatVertex} (w : MeshWalk M v₀ v₀) :
    walkSum (vecFieldOfRegularFlow (collectiveAffineFlow V A)
      ((collectiveFlow_isRegular_iff V _ (lemma_H_forward V A hclosed)).mpr
        fun i => affineFlow_isRegular (A i) (V.S i))) w = 0 := by
  rcases isExact_of_closed_coneProd V hstar A hclosed with ⟨α, hα⟩
  rw [← hα, walkSum_d0, sub_self]

/-- Characterization of exactness via the cone complex: on a submesh with dual-connected vertex
stars covered by vertex-connected patches, the canonical vector field of a consistent collective
affine flow is exact if and only if the local tangent cones can be replaced by a flow-preserving
closed family in the cone complex. -/
theorem isExact_iff_exists_closed_coneProd {M : Submesh} (V : OpenCovering M)
    (hconn : ∀ i : V.I, IsVertexConnected (V.S i))
    (hstar : HasDualConnectedVertexStars M)
    (A : V.I → TangentCone)
    (hcons : IsConsistentFlowFamily V (fun i => affineFlow (A i) (V.S i))) :
    IsExact (vecFieldOfRegularFlow (collectiveAffineFlow V A)
      ((collectiveFlow_isRegular_iff V _ hcons).mpr
        fun i => affineFlow_isRegular (A i) (V.S i))) ↔
    ∃ A' : V.I → TangentCone,
      (∀ i, affineFlow (A' i) (V.S i) = affineFlow (A i) (V.S i)) ∧
      IsClosedConeProd V (fun i => restrictCone (A' i) (V.S i)) := by
  refine ⟨exists_closed_coneProd_of_isExact V hconn A hcons, ?_⟩
  rintro ⟨A', hflow', hclosed'⟩
  have hflow_eq : collectiveAffineFlow V A' = collectiveAffineFlow V A := by
    have hfun : (fun i => affineFlow (A' i) (V.S i)) = (fun i => affineFlow (A i) (V.S i)) :=
      funext hflow'
    change collectiveFlow V (fun i => affineFlow (A' i) (V.S i)) =
      collectiveFlow V (fun i => affineFlow (A i) (V.S i))
    rw [hfun]
  have hveq :
      vecFieldOfRegularFlow (collectiveAffineFlow V A')
          ((collectiveFlow_isRegular_iff V _ (lemma_H_forward V A' hclosed')).mpr
            fun i => affineFlow_isRegular (A' i) (V.S i)) =
        vecFieldOfRegularFlow (collectiveAffineFlow V A)
          ((collectiveFlow_isRegular_iff V _ hcons).mpr
            fun i => affineFlow_isRegular (A i) (V.S i)) :=
    vecFieldOfRegularFlow_congr _ _ hflow_eq
  exact hveq ▸ isExact_of_closed_coneProd V hstar A' hclosed'

end Papers.arxiv_2608_29086
