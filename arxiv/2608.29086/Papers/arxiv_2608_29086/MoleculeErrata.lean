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

public import Papers.arxiv_2608_29086.MoleculeCategory

/-!
# Section 3.1.3 Counterexamples for Literal Molecule-Category Statements

Constructs explicit counterexamples on the genuine mesh and molecule carriers of Morikawa
(`arXiv:2608.29086`, Section 3.1.3) for three literal statements whose repaired versions are
proved in `MoleculeCategory.lean`:

1. **Literal Lemma `INT_RAT_Obj` and literal Claim 2 (`RAT_Obj`)**: the canonical hexagonal tiling
   `hexTilingA` satisfies `IsIntMol hexTilingA`, yet `¬ IsRatMol hexTilingA` because every
   molecule in `MolOnM0` has a finite extended submesh while `|A| = |M_0|` is infinite.
2. **Literal `SpecLiteral` and literal Unlabeled Lemma 4**: on the 7-hexagon, 42-triangle
   hole-free flower submesh `flowerSubmesh` centered at `(0, 0)`, we construct two distinct
   3-fold-symmetric single integral molecules `flowerMol1 ≠ flowerMol2` related by the $180^\circ$
   rotation `RigidMotion.neg` and sharing the exact same extended region. Consequently
   `IsRatMol ⟨{flowerMol1}⟩` holds while `SpecLiteral ⟨{flowerMol1}⟩ = ∅`, refuting the literal
   decomposition statement in terms of `SpecLiteral` (whereas the region-minimal spectrum `Spec`
   contains both `flowerMol1` and `flowerMol2`).

## Main declarations

* `hexTilingA_isIntMol`, `hexTilingA_not_isRatMol`, `erratum_INT_RAT_Obj_literal`,
  `erratum_claim2_literal`: counterexample to literal Lemma `INT_RAT_Obj` and literal Claim 2.
* `flowerCenters`, `flowerSubmeshFinset`, `flowerSubmesh`, `flowerSubmesh_card`,
  `flowerSubmesh_isHoleFree`: the 7-hexagon, 42-triangle hole-free flower submesh.
* `flowerInternalPairs`, `flowerInternalNormalEdges`, `flowerNormalEdges`, `flowerMol1`,
  `flowerMol1_isSingleIntMol`: explicit 42-triangle single integral molecule on `flowerSubmesh`.
* `flowerMol2`, `flowerMol2_extendedRegion`, `flowerMol2_isSingleIntMol`,
  `flowerMol2_ne_flowerMol1`: $180^\circ$-rotated partner with identical extended region.
* `flowerMol1_mem_cl`, `flowerMol2_mem_cl`, `flowerMol1_mem_spec`, `flowerMol2_mem_spec`,
  `erratum_specLiteral_empty`, `erratum_lemma4_literal`, `erratum_lemma4_literal_not_forall`:
  emptiness of `SpecLiteral ⟨{flowerMol1}⟩` and counterexample to literal Lemma 4.

## Source correspondence

* `manu2_Morikawa_2026.tex` (`arXiv:2608.29086`):
  * Section 3.1.3, Lemma `INT_RAT_Obj` (L846–848) and Claim 2 (`RAT_Obj`, L855–857),
  * Section 3.1.3, Definitions of minimal integral closure / `Spec(m)` and Unlabeled Lemma 4
    (L868–900).
-/

@[expose] public section

namespace Papers.arxiv_2608_29086

/-! ### Counterexample to Literal Lemma `INT_RAT_Obj` and Literal Claim 2 (`RAT_Obj`) -/

/-- The canonical hexagonal tiling $A$ is an integral molecule complex
($A \in \mathrm{INT}(\mathbf{Mol})$). -/
theorem hexTilingA_isIntMol : IsIntMol hexTilingA := molArrow_refl hexTilingA

/-- The infinite hexagonal tiling $A$ is not rational (`¬ IsRatMol hexTilingA`), because any
integral closure $\varphi \in \mathrm{MOL}(M_0)$ has a finite extended submesh whereas
$|A| = |M_0|$ covers all of `FlatTriangle`. -/
theorem hexTilingA_not_isRatMol : ¬ IsRatMol hexTilingA := by
  rintro ⟨φ, _, hpc⟩
  have hsub : hexTilingA.region ⊆ (MolComplex.mk {φ}).region :=
    region_subset_of_partConsistent_nonempty hpc
  rw [hexTilingA_region_eq_fullMesh, MolComplex.singleton_region] at hsub
  have huniv_sub : (Set.univ : Set FlatTriangle) ⊆ φ.1.extendedSubmesh := fun t _ =>
    barycenter_mem_geomRegion_iff.mp (hsub
      (barycenter_mem_geomRegion_iff.mpr (by rw [fullMesh_eq_univ]; trivial)))
  have hinj : Function.Injective (fun n : ℕ => (⟨(n : ℤ), 0, true⟩ : FlatTriangle)) :=
    fun _ _ hab => Int.ofNat.inj (congrArg FlatTriangle.x hab)
  exact ((Set.infinite_range_of_injective hinj).mono (Set.subset_univ _))
    (φ.2.2.subset huniv_sub)

/-- Counterexample to literal Lemma `INT_RAT_Obj` (Section 3.1.3, L846–848):
$\mathrm{INT}(\mathbf{Mol}) \not\subseteq \mathrm{RAT}(\mathbf{Mol})$ without restricting to
single (finite) integral molecules. -/
theorem erratum_INT_RAT_Obj_literal : ¬ (∀ m : MolComplex, IsIntMol m → IsRatMol m) :=
  fun h => hexTilingA_not_isRatMol (h hexTilingA hexTilingA_isIntMol)

/-- Counterexample to literal Claim 2 (`RAT_Obj`, Section 3.1.3, L855–857):
$\mathrm{RAT}(\mathbf{Mol}) \neq \mathrm{Obj}(\mathbf{Mol})$. -/
theorem erratum_claim2_literal : ¬ Claim2_RatEqObj :=
  fun h => hexTilingA_not_isRatMol (h hexTilingA)

/-! ### The 7-Hexagon, 42-Triangle Flower Submesh -/

/-- The seven hexagonal tiling centers forming the 7-hexagon flower centered at `(0, 0)`. -/
def flowerCenters : Finset FlatVertex :=
  {⟨0, 0⟩, ⟨2, 1⟩, ⟨1, 2⟩, ⟨-1, 1⟩, ⟨-2, -1⟩, ⟨-1, -2⟩, ⟨1, -1⟩}

/-- Every center in `flowerCenters` lies in the hexagonal tiling lattice
$x + y \equiv 0 \pmod 3$. -/
lemma flowerCenters_isTilingCenter : ∀ c ∈ flowerCenters, IsTilingCenter c := by
  intro c hc; rw [isTilingCenter_iff]; revert c hc; decide

/-- The finite 42-triangle submesh of the 7-hexagon flower centered at `(0, 0)`. -/
def flowerSubmeshFinset : Finset FlatTriangle := flowerCenters.biUnion hexAround

/-- The 7-hexagon flower submesh as a `Submesh`. -/
def flowerSubmesh : Submesh := (flowerSubmeshFinset : Set FlatTriangle)

/-- The 7-hexagon flower consists of exactly $7 \times 6 = 42$ distinct triangles. -/
lemma flowerSubmesh_card : flowerSubmeshFinset.card = 42 := by
  have hdisj : Set.PairwiseDisjoint (flowerCenters : Set FlatVertex) hexAround :=
    fun u hu v hv huv => hexAround_disjoint_of_tilingCenter
      (flowerCenters_isTilingCenter u hu) (flowerCenters_isTilingCenter v hv) huv
  have hcard7 : flowerCenters.card = 7 := by decide
  rw [flowerSubmeshFinset, Finset.card_biUnion hdisj]; simp [card_hexAround, hcard7]

private def rowPos (t : FlatTriangle) : ℤ := 2 * t.x + if t.up then 1 else 0

private def flowerRowLo (y : ℤ) : ℤ :=
  if y = -3 then -4 else if y = -2 then -6 else if y = -1 then -5
  else if y = 0 then -4 else if y = 1 then -3 else if y = 2 then 1 else 1

private def flowerRowHi (y : ℤ) : ℤ :=
  if y = -3 then -2 else if y = -2 then 2 else if y = -1 then 3
  else if y = 0 then 4 else if y = 1 then 5 else if y = 2 then 3 else 0

private def inFlowerBool (t : FlatTriangle) : Bool :=
  decide (flowerRowLo t.y ≤ rowPos t ∧ rowPos t ≤ flowerRowHi t.y)

private def flowerCycle : Fin 42 → FlatTriangle :=
  ![⟨0, 0, true⟩, ⟨0, -1, false⟩, ⟨0, -1, true⟩, ⟨1, -1, false⟩, ⟨1, -1, true⟩, ⟨1, -2, false⟩,
    ⟨0, -2, true⟩, ⟨0, -2, false⟩, ⟨-1, -2, true⟩, ⟨-1, -3, false⟩, ⟨-2, -3, true⟩, ⟨-2, -3, false⟩,
    ⟨-2, -2, true⟩, ⟨-1, -2, false⟩, ⟨-1, -1, true⟩, ⟨-1, -1, false⟩, ⟨-2, -1, true⟩,
    ⟨-2, -2, false⟩, ⟨-3, -2, true⟩, ⟨-3, -2, false⟩, ⟨-3, -1, true⟩, ⟨-2, -1, false⟩,
    ⟨-2, 0, true⟩, ⟨-2, 0, false⟩, ⟨-2, 1, true⟩, ⟨-1, 1, false⟩, ⟨-1, 1, true⟩, ⟨-1, 0, false⟩,
    ⟨-1, 0, true⟩, ⟨0, 0, false⟩, ⟨0, 1, true⟩, ⟨0, 1, false⟩, ⟨0, 2, true⟩, ⟨1, 2, false⟩,
    ⟨1, 2, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩, ⟨2, 0, false⟩,
    ⟨1, 0, true⟩, ⟨1, 0, false⟩]

private def flowerCentersList : List FlatVertex :=
  [⟨0, 0⟩, ⟨2, 1⟩, ⟨1, 2⟩, ⟨-1, 1⟩, ⟨-2, -1⟩, ⟨-1, -2⟩, ⟨1, -1⟩]

private lemma flowerCycle_mem_flowerSubmesh (i : Fin 42) : flowerCycle i ∈ flowerSubmesh := by
  have hdec : ∀ k : Fin 42,
      flowerCentersList.any (fun c => decide (c ∈ (flowerCycle k).vertexSet)) = true := by decide
  have hsub : ∀ v ∈ flowerCentersList, v ∈ flowerCenters := by decide
  rcases List.any_eq_true.mp (hdec i) with ⟨c, hcList, hcV⟩
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
    ⟨c, hsub c hcList, mem_hexAround_iff.mpr (of_decide_eq_true hcV)⟩)

private lemma mem_flowerSubmesh_imp_bounds {t : FlatTriangle} (ht : t ∈ flowerSubmesh) :
    flowerRowLo t.y ≤ rowPos t ∧ rowPos t ≤ flowerRowHi t.y := by
  rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp ht) with ⟨c, hc, htc⟩
  have hv : c ∈ t.vertexSet := mem_hexAround_iff.mp htc
  rcases t with ⟨tx, ty, up⟩
  simp only [flowerCenters, Finset.mem_insert, Finset.mem_singleton] at hc
  cases up <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
      FlatVertex.mk.injEq] at hv <;>
    simp only [flowerRowLo, flowerRowHi, rowPos, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> omega

private lemma bounds_imp_exists_flowerCycle {t : FlatTriangle}
    (hb : flowerRowLo t.y ≤ rowPos t ∧ rowPos t ≤ flowerRowHi t.y) :
    ∃ i : Fin 42, flowerCycle i = t := by
  rcases t with ⟨tx, ty, up⟩
  have hbounds : -3 ≤ tx ∧ tx ≤ 2 ∧ -3 ≤ ty ∧ ty ≤ 2 := by
    have hpos : 2 * tx ≤ rowPos ⟨tx, ty, up⟩ ∧ rowPos ⟨tx, ty, up⟩ ≤ 2 * tx + 1 := by
      cases up <;> simp [rowPos]
    simp only [flowerRowLo, flowerRowHi] at hb; split_ifs at hb <;> omega
  have hdec : ∀ (ix iy : Fin 6) (u : Bool),
      let s : FlatTriangle := ⟨(ix.val : ℤ) - 3, (iy.val : ℤ) - 3, u⟩
      (flowerRowLo s.y ≤ rowPos s ∧ rowPos s ≤ flowerRowHi s.y) →
      ∃ i : Fin 42, flowerCycle i = s := by decide
  let ix : Fin 6 := ⟨(tx + 3).toNat, by omega⟩
  let iy : Fin 6 := ⟨(ty + 3).toNat, by omega⟩
  have hix : (ix.val : ℤ) - 3 = tx := by dsimp [ix]; omega
  have hiy : (iy.val : ℤ) - 3 = ty := by dsimp [iy]; omega
  simpa [hix, hiy] using hdec ix iy up (by simpa [hix, hiy] using hb)

private lemma mem_flowerSubmesh_iff_bounds (t : FlatTriangle) :
    t ∈ flowerSubmesh ↔ flowerRowLo t.y ≤ rowPos t ∧ rowPos t ≤ flowerRowHi t.y :=
  ⟨mem_flowerSubmesh_imp_bounds, fun hb =>
    let ⟨i, hi⟩ := bounds_imp_exists_flowerCycle hb; hi ▸ flowerCycle_mem_flowerSubmesh i⟩

private lemma mem_flowerSubmesh_iff_bool (t : FlatTriangle) :
    t ∈ flowerSubmesh ↔ inFlowerBool t = true := by
  rw [mem_flowerSubmesh_iff_bounds, inFlowerBool, decide_eq_true_iff]

private lemma mem_flowerSubmesh_iff_cycle (t : FlatTriangle) :
    t ∈ flowerSubmesh ↔ ∃ i : Fin 42, flowerCycle i = t :=
  ⟨fun ht => bounds_imp_exists_flowerCycle (mem_flowerSubmesh_imp_bounds ht),
    fun ⟨i, hi⟩ => hi ▸ flowerCycle_mem_flowerSubmesh i⟩

private def stepEast (t : FlatTriangle) : FlatTriangle :=
  if t.up then ⟨t.x + 1, t.y, false⟩ else ⟨t.x, t.y, true⟩

private def stepWest (t : FlatTriangle) : FlatTriangle :=
  if t.up then ⟨t.x, t.y, false⟩ else ⟨t.x - 1, t.y, true⟩

private lemma stepEast_adj (t : FlatTriangle) : dualGraph.Adj t (stepEast t) := by
  rcases t with ⟨x, y, (_ | _)⟩
  · exact dualAdj_same_cell x y
  · exact dualAdj_up_right x y

private lemma stepWest_adj (t : FlatTriangle) : dualGraph.Adj t (stepWest t) := by
  rcases t with ⟨x, y, (_ | _)⟩
  · simpa [stepWest, show x - 1 + 1 = x by omega] using (dualAdj_up_right (x - 1) y).symm
  · exact (dualAdj_same_cell x y).symm

private lemma stepEast_iter (t : FlatTriangle) (n : ℕ) :
    (stepEast^[n] t).y = t.y ∧ rowPos (stepEast^[n] t) = rowPos t + n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : ∀ s : FlatTriangle, (stepEast s).y = s.y ∧ rowPos (stepEast s) = rowPos s + 1 := by
      rintro ⟨x, y, (_ | _)⟩
      · exact ⟨rfl, by simp [stepEast, rowPos]⟩
      · exact ⟨rfl, by simp [stepEast, rowPos]; omega⟩
    exact ⟨(h1 _).1.trans ih.1, by rw [(h1 _).2, ih.2]; push_cast; omega⟩

private lemma stepWest_iter (t : FlatTriangle) (n : ℕ) :
    (stepWest^[n] t).y = t.y ∧ rowPos (stepWest^[n] t) = rowPos t - n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : ∀ s : FlatTriangle, (stepWest s).y = s.y ∧ rowPos (stepWest s) = rowPos s - 1 := by
      rintro ⟨x, y, (_ | _)⟩
      · exact ⟨rfl, by simp [stepWest, rowPos]; omega⟩
      · exact ⟨rfl, by simp [stepWest, rowPos]⟩
    exact ⟨(h1 _).1.trans ih.1, by rw [(h1 _).2, ih.2]; push_cast; omega⟩

/-- The 7-hexagon flower submesh is hole-free: every complementary triangle escapes along either
an eastward or westward horizontal dual-graph ray. -/
lemma flowerSubmesh_isHoleFree : IsHoleFree flowerSubmesh := by
  rw [isHoleFree_iff]
  intro t ht
  have hnot := mt (mem_flowerSubmesh_iff_bounds t).mpr ht
  rcases (by omega : rowPos t < flowerRowLo t.y ∨ flowerRowHi t.y < rowPos t) with hlt | hgt
  · refine infinite_dualComp_of_ray (fun n => stepWest^[n] t) (fun n hmem => ?_)
      (fun n => by rw [Function.iterate_succ_apply']; exact stepWest_adj _)
      (fun a b hab => by
        have hpos := congrArg rowPos hab
        rw [(stepWest_iter t a).2, (stepWest_iter t b).2] at hpos; omega)
    have hb := (mem_flowerSubmesh_iff_bounds _).mp hmem
    rw [(stepWest_iter t n).1, (stepWest_iter t n).2] at hb; omega
  · refine infinite_dualComp_of_ray (fun n => stepEast^[n] t) (fun n hmem => ?_)
      (fun n => by rw [Function.iterate_succ_apply']; exact stepEast_adj _)
      (fun a b hab => by
        have hpos := congrArg rowPos hab
        rw [(stepEast_iter t a).2, (stepEast_iter t b).2] at hpos; omega)
    have hb := (mem_flowerSubmesh_iff_bounds _).mp hmem
    rw [(stepEast_iter t n).1, (stepEast_iter t n).2] at hb; omega

/-! ### The 42-Triangle Single Integral Molecule `flowerMol1` -/

/-- Endpoint pairs of the twelve internal normal edges of `flowerMol1`: three spokes at each
junction `(1, 1)`, `(-1, 0)`, `(0, -1)` and three outer seam edges at `(1, 0)`, `(0, 1)`,
`(-1, -1)`. -/
def flowerInternalPairs : List (FlatVertex × FlatVertex) :=
  [ (⟨0, 0⟩, ⟨1, 1⟩), (⟨1, 1⟩, ⟨2, 1⟩), (⟨1, 1⟩, ⟨1, 2⟩),
    (⟨-1, 0⟩, ⟨0, 0⟩), (⟨-2, -1⟩, ⟨-1, 0⟩), (⟨-1, 0⟩, ⟨-1, 1⟩),
    (⟨0, -1⟩, ⟨0, 0⟩), (⟨0, -1⟩, ⟨1, -1⟩), (⟨-1, -2⟩, ⟨0, -1⟩),
    (⟨1, 0⟩, ⟨2, 0⟩), (⟨0, 1⟩, ⟨0, 2⟩), (⟨-2, -2⟩, ⟨-1, -1⟩) ]

/-- The twelve internal normal edges of `flowerMol1`. -/
def flowerInternalNormalEdges : Set FlatEdge :=
  { e : FlatEdge | ∃ p ∈ flowerInternalPairs, e.pair = s(p.1, p.2) }

/-- The complete set of normal edges of `flowerMol1`: boundary edges plus the twelve internal
normal edges. -/
def flowerNormalEdges : Set FlatEdge := boundaryEdges flowerSubmesh ∪ flowerInternalNormalEdges

private def isInternalPair (u v : FlatVertex) : Bool :=
  decide ((u, v) ∈ flowerInternalPairs ∨ (v, u) ∈ flowerInternalPairs)

private lemma mkFlatEdge_mem_internal_iff {u v : FlatVertex} (h : IsMeshEdge u v) :
    mkFlatEdge h ∈ flowerInternalNormalEdges ↔ isInternalPair u v = true := by
  rw [flowerInternalNormalEdges, Set.mem_ofPred_eq, isInternalPair, decide_eq_true_iff]
  refine ⟨fun ⟨⟨a, b⟩, hab, heq⟩ => ?_, fun h => ?_⟩
  · rw [mkFlatEdge_pair, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hab
    · exact Or.inr hab
  · exact h.elim (fun huv => ⟨(u, v), huv, rfl⟩) (fun hvu => ⟨(v, u), hvu, Sym2.eq_swap⟩)

private def triEdgeSpecs (t : FlatTriangle) : Fin 3 → FlatVertex × FlatVertex × FlatTriangle :=
  if t.up then
    ![(⟨t.x, t.y⟩, ⟨t.x + 1, t.y⟩, ⟨t.x, t.y - 1, false⟩),
      (⟨t.x + 1, t.y⟩, ⟨t.x + 1, t.y + 1⟩, ⟨t.x + 1, t.y, false⟩),
      (⟨t.x, t.y⟩, ⟨t.x + 1, t.y + 1⟩, ⟨t.x, t.y, false⟩)]
  else
    ![(⟨t.x, t.y⟩, ⟨t.x + 1, t.y + 1⟩, ⟨t.x, t.y, true⟩),
      (⟨t.x, t.y + 1⟩, ⟨t.x + 1, t.y + 1⟩, ⟨t.x, t.y + 1, true⟩),
      (⟨t.x, t.y⟩, ⟨t.x, t.y + 1⟩, ⟨t.x - 1, t.y, true⟩)]

private lemma triEdgeSpec_isMeshEdge (t : FlatTriangle) (m : Fin 3) :
    IsMeshEdge (triEdgeSpecs t m).1 (triEdgeSpecs t m).2.1 := by
  rcases t with ⟨x, y, (_ | _)⟩ <;> fin_cases m <;> simp [triEdgeSpecs, isMeshEdge_iff]

private def triEdge (t : FlatTriangle) (m : Fin 3) : FlatEdge :=
  mkFlatEdge (triEdgeSpec_isMeshEdge t m)

private lemma triEdge_mem_edges (t : FlatTriangle) (m : Fin 3) : triEdge t m ∈ t.edges := by
  rw [triEdge, FlatTriangle.mem_edges_mk_iff]
  rcases t with ⟨x, y, (_ | _)⟩ <;> fin_cases m <;>
    simp [triEdgeSpecs, FlatTriangle.mem_vertexSet_iff]

private lemma mem_edges_iff_exists_triEdge (t : FlatTriangle) (e : FlatEdge) :
    e ∈ t.edges ↔ ∃ m : Fin 3, e = triEdge t m := by
  refine ⟨fun he => ?_, fun ⟨m, hm⟩ => hm ▸ triEdge_mem_edges t m⟩
  rcases t with ⟨x, y, (_ | _)⟩
  · rw [FlatTriangle.edges_down] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨0, FlatEdge.ext rfl⟩
    · exact ⟨1, FlatEdge.ext Sym2.eq_swap⟩
    · exact ⟨2, FlatEdge.ext Sym2.eq_swap⟩
  · rw [FlatTriangle.edges_up] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨0, FlatEdge.ext rfl⟩
    · exact ⟨1, FlatEdge.ext rfl⟩
    · exact ⟨2, FlatEdge.ext Sym2.eq_swap⟩

private lemma triEdge_otherTriangle (t : FlatTriangle) (m : Fin 3) :
    (triEdge t m).otherTriangle t = (triEdgeSpecs t m).2.2 := by
  symm
  refine FlatEdge.eq_otherTriangle_of_mem_edges (triEdge_mem_edges t m) ?_ ?_
  · rw [triEdge, FlatTriangle.mem_edges_mk_iff]
    rcases t with ⟨x, y, (_ | _)⟩ <;> fin_cases m <;>
      simp [triEdgeSpecs, FlatTriangle.mem_vertexSet_iff]
  · rcases t with ⟨x, y, (_ | _)⟩ <;> fin_cases m <;> simp [triEdgeSpecs, FlatTriangle.mk.injEq]

private lemma mem_boundaryEdges_of_mem_edges_iff {S : Submesh} {t : FlatTriangle}
    (ht : t ∈ S) {e : FlatEdge} (he : e ∈ t.edges) :
    e ∈ boundaryEdges S ↔ e.otherTriangle t ∉ S :=
  ⟨fun ⟨_, _, ht'not, het'⟩ hmem =>
      ht'not ((FlatEdge.eq_otherTriangle_of_mem_edges he het' fun h => ht'not (h ▸ ht)) ▸ hmem),
    fun hnot => ⟨⟨t, ht, he⟩, e.otherTriangle t, hnot, FlatEdge.mem_otherTriangle_edges he⟩⟩

private def isNormalSlot (t : FlatTriangle) (m : Fin 3) : Bool :=
  !inFlowerBool (triEdgeSpecs t m).2.2 ||
    isInternalPair (triEdgeSpecs t m).1 (triEdgeSpecs t m).2.1

private lemma triEdge_mem_flowerNormalEdges_iff {t : FlatTriangle} (ht : t ∈ flowerSubmesh)
    (m : Fin 3) : triEdge t m ∈ flowerNormalEdges ↔ isNormalSlot t m = true := by
  rw [flowerNormalEdges, Set.mem_union,
    mem_boundaryEdges_of_mem_edges_iff ht (triEdge_mem_edges t m),
    triEdge_otherTriangle, mem_flowerSubmesh_iff_bool,
    triEdge, mkFlatEdge_mem_internal_iff, isNormalSlot]
  cases inFlowerBool (triEdgeSpecs t m).2.2 <;> simp

/-- Every normal edge of `flowerMol1` belongs to `edgeSet flowerSubmesh`. -/
lemma flowerMol1_normalEdges_subset : flowerNormalEdges ⊆ edgeSet flowerSubmesh := by
  intro e he
  rcases he with hbd | ⟨p, hp, hep⟩
  · exact hbd.1
  · have hdec : ∀ q ∈ flowerInternalPairs, ∃ (i : Fin 42) (m : Fin 3),
        let s := triEdgeSpecs (flowerCycle i) m
        (s.1 = q.1 ∧ s.2.1 = q.2) ∨ (s.1 = q.2 ∧ s.2.1 = q.1) := by decide
    rcases hdec p hp with ⟨i, m, hmatch⟩
    have heq : e = triEdge (flowerCycle i) m := by
      apply FlatEdge.ext; rw [hep, triEdge, mkFlatEdge_pair, Sym2.eq_iff]
      exact hmatch.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩)
        (fun ⟨h1, h2⟩ => Or.inr ⟨h2.symm, h1.symm⟩)
    exact ⟨flowerCycle i, flowerCycle_mem_flowerSubmesh i, heq ▸ triEdge_mem_edges _ m⟩

/-- `flowerSubmesh` is nonempty. -/
lemma flowerSubmesh_nonempty : flowerSubmesh.Nonempty :=
  ⟨flowerCycle 0, flowerCycle_mem_flowerSubmesh 0⟩

/-- All 42 triangles of `flowerSubmesh` form a single connected trajectory across non-normal
shared edges. -/
lemma flowerSubmesh_connected :
    ∀ t₁ ∈ flowerSubmesh, ∀ t₂ ∈ flowerSubmesh,
      Relation.ReflTransGen
        (fun a b => a ∈ flowerSubmesh ∧ b ∈ flowerSubmesh ∧ a ≠ b ∧
          ∃ e : FlatEdge, e ∈ a.edges ∧ e ∈ b.edges ∧ e ∉ flowerNormalEdges) t₁ t₂ := by
  let R : FlatTriangle → FlatTriangle → Prop := fun a b =>
    a ∈ flowerSubmesh ∧ b ∈ flowerSubmesh ∧ a ≠ b ∧
    ∃ e : FlatEdge, e ∈ a.edges ∧ e ∈ b.edges ∧ e ∉ flowerNormalEdges
  have hstep_dec : ∀ i : Fin 42, ∃ m : Fin 3,
      (triEdgeSpecs (flowerCycle i) m).2.2 = flowerCycle (i + 1) ∧
      isNormalSlot (flowerCycle i) m = false := by decide
  have hstep : ∀ i : Fin 42, R (flowerCycle i) (flowerCycle (i + 1)) := fun i => by
    rcases hstep_dec i with ⟨m, hoth, hfalse⟩
    have ha := flowerCycle_mem_flowerSubmesh i
    have hea := triEdge_mem_edges (flowerCycle i) m
    have hoth' : (triEdge (flowerCycle i) m).otherTriangle (flowerCycle i) = flowerCycle (i + 1) :=
      by rw [triEdge_otherTriangle]; exact hoth
    refine ⟨ha, flowerCycle_mem_flowerSubmesh (i + 1),
      hoth' ▸ (FlatEdge.otherTriangle_ne hea).symm, triEdge (flowerCycle i) m, hea,
      hoth' ▸ FlatEdge.mem_otherTriangle_edges hea, ?_⟩
    rw [triEdge_mem_flowerNormalEdges_iff ha m, hfalse]; exact Bool.false_ne_true
  have hwalk : ∀ (a : Fin 42) (k : ℕ),
      Relation.ReflTransGen R (flowerCycle a)
        (flowerCycle ⟨(a.val + k) % 42, Nat.mod_lt _ (by decide)⟩) := by
    intro a k
    induction k with
    | zero =>
      have ha_eq : (⟨(a.val + 0) % 42, Nat.mod_lt _ (by decide)⟩ : Fin 42) = a := by
        ext; simp [Nat.mod_eq_of_lt a.isLt]
      rw [ha_eq]
    | succ m ih =>
      let cur : Fin 42 := ⟨(a.val + m) % 42, Nat.mod_lt _ (by decide)⟩
      have hnxt : (⟨(a.val + (m + 1)) % 42, Nat.mod_lt _ (by decide)⟩ : Fin 42) = cur + 1 := by
        ext; change (a.val + (m + 1)) % 42 = ((a.val + m) % 42 + 1) % 42; omega
      rw [hnxt]; exact Relation.ReflTransGen.tail ih (hstep cur)
  intro t₁ ht₁ t₂ ht₂
  rcases (mem_flowerSubmesh_iff_cycle t₁).mp ht₁ with ⟨i, rfl⟩
  rcases (mem_flowerSubmesh_iff_cycle t₂).mp ht₂ with ⟨j, rfl⟩
  let k : ℕ := (j.val + 42 - i.val) % 42
  have hkj : (⟨(i.val + k) % 42, Nat.mod_lt _ (by decide)⟩ : Fin 42) = j := by
    ext; change (i.val + (j.val + 42 - i.val) % 42) % 42 = j.val; omega
  simpa [hkj] using hwalk i k

/-- The underlying 42-triangle trajectory of `flowerMol1` on `fullMesh`. -/
def flowerTraj1 : Trajectory fullMesh where
  tris := flowerSubmesh
  tris_subset := Set.subset_univ _
  nonempty := flowerSubmesh_nonempty
  normalEdges := flowerNormalEdges
  normalEdges_subset := flowerMol1_normalEdges_subset
  connected := flowerSubmesh_connected

/-- `flowerTraj1` is a closed regular loop on `fullMesh`. -/
lemma flowerTraj1_isLoop : flowerTraj1.IsLoop := by
  refine ⟨flowerSubmeshFinset.finite_toSet, ?_, fun _ h => Or.inl h⟩
  intro t ht
  rcases (mem_flowerSubmesh_iff_cycle t).mp ht with ⟨i, rfl⟩
  have huniq_slot : ∀ k : Fin 42, ∃ m₀ : Fin 3,
      isNormalSlot (flowerCycle k) m₀ = true ∧
      ∀ m : Fin 3, isNormalSlot (flowerCycle k) m = true → m = m₀ := by decide
  rcases huniq_slot i with ⟨m₀, hm₀, huniq⟩
  refine ⟨triEdge (flowerCycle i) m₀,
    ⟨triEdge_mem_edges _ m₀, (triEdge_mem_flowerNormalEdges_iff ht m₀).mpr hm₀⟩, ?_⟩
  rintro e ⟨het, heN⟩
  rcases (mem_edges_iff_exists_triEdge _ e).mp het with ⟨m, rfl⟩
  rw [huniq m ((triEdge_mem_flowerNormalEdges_iff ht m).mp heN)]

/-- Because `flowerSubmesh` is hole-free, the extended submesh of `flowerTraj1` equals
`flowerSubmesh`. -/
lemma flowerTraj1_extendedSubmesh : flowerTraj1.extendedSubmesh = flowerSubmesh :=
  fillHoles_eq_self_of_isHoleFree flowerSubmesh_isHoleFree

/-- `flowerTraj1` is a molecule on `fullMesh` (zero holes and finite 42-triangle support). -/
lemma flowerTraj1_isMolecule : flowerTraj1.IsMolecule := by
  refine ⟨⟨flowerTraj1_isLoop, fun U hU => ?_⟩, ?_⟩
  · change U ∈ holesOf flowerSubmesh at hU
    rw [show holesOf flowerSubmesh = ∅ from flowerSubmesh_isHoleFree] at hU
    exact absurd hU (Set.notMem_empty _)
  · rw [flowerTraj1_extendedSubmesh]; exact flowerSubmeshFinset.finite_toSet

/-- The 42-triangle hole-free single integral molecule `flowerMol1` on the 7-hexagon flower. -/
def flowerMol1 : MolOnM0 := ⟨flowerTraj1, flowerTraj1_isMolecule⟩

/-- The 7-hexagon molecule complex partitioning `flowerSubmesh` into canonical tiling hexagons. -/
def flowerHexComplex : MolComplex := ⟨hexMol '' (flowerCenters : Set FlatVertex)⟩

private lemma flowerHexComplex_subset_hexTilingA :
    flowerHexComplex.toSet ⊆ hexTilingA.toSet := by
  rintro _ ⟨c, hc, rfl⟩; exact ⟨c, flowerCenters_isTilingCenter c hc, rfl⟩

private lemma flowerHexComplex_submesh : flowerHexComplex.submesh = flowerSubmesh := by
  ext t
  change (t ∈ ⋃ φ ∈ hexMol '' (flowerCenters : Set FlatVertex), φ.1.extendedSubmesh) ↔
    t ∈ flowerSubmeshFinset
  rw [Set.biUnion_image, flowerSubmeshFinset, Finset.mem_biUnion]
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
  refine ⟨fun ⟨c, hc, htc⟩ => ⟨c, hc, ?_⟩, fun ⟨c, hc, htc⟩ => ⟨c, hc, ?_⟩⟩
  · change t ∈ (hexLoop c).extendedSubmesh at htc; rwa [hexLoop_extendedSubmesh] at htc
  · change t ∈ (hexLoop c).extendedSubmesh; rwa [hexLoop_extendedSubmesh]

private lemma flowerHexComplex_region :
    flowerHexComplex.region = flowerMol1.1.extendedRegion := by
  rw [MolComplex.region_eq_geomRegion, flowerHexComplex_submesh]
  change geomRegion flowerSubmesh = geomRegion flowerTraj1.extendedSubmesh
  rw [flowerTraj1_extendedSubmesh]

/-- `flowerMol1` is a single integral molecule (`IsSingleIntMol flowerMol1`), supported on the
seven tiling hexagons of `flowerHexComplex`. -/
theorem flowerMol1_isSingleIntMol : IsSingleIntMol flowerMol1 := by
  rw [isSingleIntMol_iff]
  exact ⟨flowerHexComplex.toSet, flowerHexComplex_subset_hexTilingA,
    flowerHexComplex_region.symm⟩

/-! ### The $180^\circ$-Rotated Partner `flowerMol2` with Identical Extended Region -/

private lemma neg_onVertex (v : FlatVertex) : RigidMotion.neg.onVertex v = ⟨-v.x, -v.y⟩ := by
  have hg := congrArg toGrid2 (RigidMotion.neg.onVertex_toSpace3 v)
  change toGrid2 (RigidMotion.neg.onVertex v).toSpace3 = toGrid2 (-v.toSpace3) at hg
  rw [toGrid2_toSpace3, map_neg, toGrid2_toSpace3, Prod.neg_mk] at hg
  have hx : ((RigidMotion.neg.onVertex v).x : ℝ) = -(v.x : ℝ) := congrArg Prod.fst hg
  have hy : ((RigidMotion.neg.onVertex v).y : ℝ) = -(v.y : ℝ) := congrArg Prod.snd hg
  exact FlatVertex.ext (by exact_mod_cast hx) (by exact_mod_cast hy)

private lemma neg_onTriangle_mem_hexAround_iff (c : FlatVertex) (t : FlatTriangle) :
    RigidMotion.neg.onTriangle t ∈ hexAround ⟨-c.x, -c.y⟩ ↔ t ∈ hexAround c := by
  rw [mem_hexAround_iff, mem_hexAround_iff, RigidMotion.neg.onTriangle_vertexSet,
    ← neg_onVertex c, Finset.mem_image]
  exact ⟨fun ⟨w, hw, hweq⟩ => (RigidMotion.neg.onVertex.injective hweq) ▸ hw,
    fun hc => ⟨c, hc, rfl⟩⟩

private lemma neg_onSubmesh_flowerSubmesh :
    RigidMotion.neg.onSubmesh flowerSubmesh = flowerSubmesh := by
  have hneg_centers : ∀ c : FlatVertex,
      c ∈ flowerCenters → (⟨-c.x, -c.y⟩ : FlatVertex) ∈ flowerCenters := by decide
  ext x
  obtain ⟨t, rfl⟩ := RigidMotion.neg.onTriangle.surjective x
  rw [RigidMotion.neg.mem_onSubmesh_iff]
  change t ∈ flowerSubmeshFinset ↔ RigidMotion.neg.onTriangle t ∈ flowerSubmeshFinset
  simp only [flowerSubmeshFinset, Finset.mem_biUnion]
  refine ⟨fun ⟨c, hc, htc⟩ => ⟨⟨-c.x, -c.y⟩, hneg_centers c hc,
      (neg_onTriangle_mem_hexAround_iff c t).mpr htc⟩,
    fun ⟨c, hc, htc⟩ => ?_⟩
  have hcc : (⟨-(-c.x), -(-c.y)⟩ : FlatVertex) = c := by ext <;> simp
  exact ⟨⟨-c.x, -c.y⟩, hneg_centers c hc,
    (neg_onTriangle_mem_hexAround_iff ⟨-c.x, -c.y⟩ t).mp (by simpa [hcc] using htc)⟩

/-- The $180^\circ$-rotated partner molecule `flowerMol2 := RigidMotion.neg.onMol flowerMol1`. -/
noncomputable def flowerMol2 : MolOnM0 := RigidMotion.neg.onMol flowerMol1

/-- `flowerMol2` and `flowerMol1` occupy the exact same 42-triangle extended region. -/
theorem flowerMol2_extendedRegion :
    flowerMol2.1.extendedRegion = flowerMol1.1.extendedRegion := by
  have hsub : flowerMol2.1.extendedSubmesh = flowerMol1.1.extendedSubmesh := by
    change (RigidMotion.neg.onTrajectory flowerMol1.1).extendedSubmesh =
      flowerMol1.1.extendedSubmesh
    rw [RigidMotion.neg.onTrajectory_extendedSubmesh]
    change RigidMotion.neg.onSubmesh flowerTraj1.extendedSubmesh = flowerTraj1.extendedSubmesh
    rw [flowerTraj1_extendedSubmesh, neg_onSubmesh_flowerSubmesh]
  change geomRegion flowerMol2.1.extendedSubmesh = geomRegion flowerMol1.1.extendedSubmesh
  rw [hsub]

/-- `flowerMol2` is also a single integral molecule (`IsSingleIntMol flowerMol2`). -/
theorem flowerMol2_isSingleIntMol : IsSingleIntMol flowerMol2 := by
  rw [isSingleIntMol_iff, flowerMol2_extendedRegion]
  exact isSingleIntMol_iff.mp flowerMol1_isSingleIntMol

/-- `flowerMol2` and `flowerMol1` are distinct molecules: the edge `(0, 0)–(-1, -1)` is normal
in `flowerMol2` (as the image of `(0, 0)–(1, 1)` under negation) but non-normal in `flowerMol1`. -/
theorem flowerMol2_ne_flowerMol1 : flowerMol2 ≠ flowerMol1 := by
  intro heq
  let t0 : FlatTriangle := ⟨-1, -1, true⟩
  let ePos : FlatEdge := mkFlatEdge (u := ⟨0, 0⟩) (v := ⟨1, 1⟩) (by decide)
  let eNeg : FlatEdge := triEdge t0 2
  have hePos_mem : ePos ∈ flowerMol1.1.normalEdges :=
    Or.inr ((mkFlatEdge_mem_internal_iff _).mpr (by decide))
  have hmap : RigidMotion.neg.onEdge ePos = eNeg := by
    apply FlatEdge.ext_vertexSet
    dsimp only [ePos, eNeg, triEdge]
    rw [RigidMotion.neg.onEdge_vertexSet, FlatEdge.vertexSet_mk, FlatEdge.vertexSet_mk,
      Finset.image_insert, Finset.image_singleton, neg_onVertex, neg_onVertex]
    decide
  have heNeg_in1 : eNeg ∈ flowerMol1.1.normalEdges := by
    have heNeg_in2 : eNeg ∈ flowerMol2.1.normalEdges := ⟨ePos, hePos_mem, hmap⟩
    simpa [heq] using heNeg_in2
  have ht0 : t0 ∈ flowerSubmesh := (mem_flowerSubmesh_iff_bool t0).mpr (by decide)
  have htrue : isNormalSlot t0 2 = true := (triEdge_mem_flowerNormalEdges_iff ht0 2).mp heNeg_in1
  have hfalse : isNormalSlot t0 2 = false := by decide
  rw [hfalse] at htrue; exact Bool.false_ne_true htrue

/-! ### Counterexample to Literal `SpecLiteral` and Literal Unlabeled Lemma 4 -/

/-- `flowerMol1` belongs to its own integral closure `Cl({flowerMol1})`. -/
lemma flowerMol1_mem_cl : flowerMol1 ∈ integralClosure ⟨{flowerMol1}⟩ :=
  ⟨flowerMol1_isSingleIntMol, ⟨⟨{flowerMol1}⟩, ⟨molArrow_refl _, rfl⟩, molArrow_refl _⟩⟩

/-- `flowerMol2` also belongs to `Cl({flowerMol1})`, witnessed by the 7-hexagon partition
`flowerHexComplex ∈ PartConsistent ⟨{flowerMol2}⟩ ⟨{flowerMol1}⟩`. -/
lemma flowerMol2_mem_cl : flowerMol2 ∈ integralClosure ⟨{flowerMol1}⟩ := by
  refine ⟨flowerMol2_isSingleIntMol, ⟨flowerHexComplex, ⟨?_, ?_⟩, ?_⟩⟩
  · intro φ hφ
    rw [Set.mem_singleton_iff.mp hφ, flowerMol2_extendedRegion]
    exact ⟨flowerHexComplex.toSet, Set.Subset.rfl, flowerHexComplex_region.symm⟩
  · rw [MolComplex.singleton_region, flowerMol2_extendedRegion]; exact flowerHexComplex_region
  · intro φ hφ
    rw [Set.mem_singleton_iff.mp hφ]
    exact ⟨flowerHexComplex.toSet, Set.Subset.rfl, flowerHexComplex_region.symm⟩

/-- `flowerMol1` lies in the repaired region-minimal spectrum `Spec ⟨{flowerMol1}⟩`. -/
theorem flowerMol1_mem_spec : flowerMol1 ∈ Spec ⟨{flowerMol1}⟩ := by
  refine ⟨flowerMol1_mem_cl, fun φ' hφ' hsub => Set.Subset.antisymm hsub ?_⟩
  simpa [MolComplex.singleton_region] using region_subset_of_partConsistent_nonempty hφ'.2

/-- `flowerMol2` also lies in the repaired region-minimal spectrum `Spec ⟨{flowerMol1}⟩`. -/
theorem flowerMol2_mem_spec : flowerMol2 ∈ Spec ⟨{flowerMol1}⟩ := by
  refine ⟨flowerMol2_mem_cl, fun φ' hφ' hsub => ?_⟩
  have hsup : flowerMol1.1.extendedRegion ⊆ φ'.1.extendedRegion := by
    simpa [MolComplex.singleton_region] using region_subset_of_partConsistent_nonempty hφ'.2
  rw [flowerMol2_extendedRegion] at hsub ⊢; exact Set.Subset.antisymm hsub hsup

/-- Counterexample to literal minimality (`SpecLiteral`, Section 3.1.3, L868–900, L916, L997):
`⟨{flowerMol1}⟩` is rational, yet its literal spectrum `SpecLiteral ⟨{flowerMol1}⟩` is empty,
refuting the presupposition throughout Section 3.1.3 that every $m \in \mathrm{RAT}(\mathbf{Mol})$
has $\mathrm{Spec}(m) = \{\lambda_1, \ldots, \lambda_k\}$ with $k \in \mathbf{N}$ ($0 \notin
\mathbf{N}$ per L145). -/
theorem erratum_specLiteral_empty :
    IsRatMol ⟨{flowerMol1}⟩ ∧ SpecLiteral ⟨{flowerMol1}⟩ = ∅ := by
  refine ⟨⟨flowerMol1, flowerMol1_mem_cl⟩, Set.eq_empty_iff_forall_notMem.mpr fun φ hφ => ?_⟩
  have hsup : flowerMol1.1.extendedRegion ⊆ φ.1.extendedRegion := by
    simpa [MolComplex.singleton_region] using region_subset_of_partConsistent_nonempty hφ.1.2
  have h1 : flowerMol1 = φ := hφ.2 flowerMol1 flowerMol1_mem_cl hsup
  have h2 : flowerMol2 = φ :=
    hφ.2 flowerMol2 flowerMol2_mem_cl (flowerMol2_extendedRegion ▸ hsup)
  exact flowerMol2_ne_flowerMol1 (h2.trans h1.symm)

/-- Counterexample to unconditional decomposition over `SpecLiteral` (Section 3.1.3, L868–900):
because `SpecLiteral ⟨{flowerMol1}⟩ = ∅`, the $k \in \mathbf{N}$ ($k \ge 1$) presupposition of
Unlabeled Lemma 4 fails on `m = ⟨{flowerMol1}⟩ ∈ RAT(Mol)` and no `φ ∈ SpecLiteral m` can
decompose `flowerMol1 ∈ Cl(m)`. -/
theorem erratum_lemma4_literal :
    ∃ (m : MolComplex) (κ : MolOnM0),
      IsRatMol m ∧ κ ∈ integralClosure m ∧
      ∀ φ ∈ SpecLiteral m, ∀ b : MolComplex, IsIntMol b →
        κ.1.extendedRegion ≠ φ.1.extendedRegion ∪ b.region := by
  refine ⟨⟨{flowerMol1}⟩, flowerMol1, erratum_specLiteral_empty.1, flowerMol1_mem_cl,
    fun φ hφ => ?_⟩
  rw [erratum_specLiteral_empty.2] at hφ; exact absurd hφ (Set.notMem_empty _)

/-- Negated universal form of the Section 3.1.3 spectrum-decomposition conclusion under literal
`SpecLiteral` minimality. -/
theorem erratum_lemma4_literal_not_forall :
    ¬ (∀ m : MolComplex, IsRatMol m → ∀ κ ∈ integralClosure m,
      ∃ φ ∈ SpecLiteral m, ∃ b : MolComplex, IsIntMol b ∧
        κ.1.extendedRegion = φ.1.extendedRegion ∪ b.region) := by
  intro hall
  rcases erratum_lemma4_literal with ⟨m, κ, hm, hκ, hnone⟩
  rcases hall m hm κ hκ with ⟨φ, hφ, b, hb, heq⟩
  exact hnone φ hφ b hb heq

end Papers.arxiv_2608_29086
