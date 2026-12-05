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
# Section 3.2.8 Flow Examples, Penrose Stairs, and Determining-Equation Counterexample

Formalizes two concrete geometric examples on $H_0$ from Section 3.2.8 of Morikawa
(`arXiv:2608.29086`):

1. **Counterexample to Proposition `prop_defeq` Part (2)**: on the hole-free $12$-triangle union
   `twoHexSubmesh` of `hexAround ⟨0, 0⟩` and `hexAround ⟨2, 1⟩`, a $3$-patch open covering
   `twoHexCover` and a closed family `twoHexCones` yield a regular, boundary-normal collective
   affine flow failing the determining equation while `holesOf twoHexSubmesh = ∅`.
2. **Example Q (The Penrose stairs)**: the $12$-triangle loop `penroseLoop` enclosing the singular
   hole `penroseHole = {⟨0, 0, true⟩}` (Example `ex_20`, Example `example_Q`), its monodromy $-6$
   around `penroseInnerCycle`, nonzero class in $H^1(\mathrm{penroseSubmesh})$, non-affineness,
   and nonexistence of any closed local tangent-cone realization over any open covering.

## Main declarations

* `twoHexSubmesh`, `twoHexSubmesh_isHoleFree`, `twoHexCover`, `twoHexBaseCone`,
  `twoHexPerturbedCone`, `twoHexCones`, `twoHex_heightZ_eq_on_hex0`, `twoHexCones_isClosed`,
  `twoHexCones_isConsistent`, `twoHexCollectiveFlow_eq_base`, `twoHexCollectiveFlow_isRegular`,
  `twoHexCollectiveFlow_isBoundaryNormal`, `twoHexCoverIdxFinset`,
  `twoHexCollectiveFlow_ne_biUnion`, `erratum_prop_defeq_part2`.
* `penroseTrisFinset`, `penroseSubmesh`, `penroseHole`, `penroseLoop`, `penroseLoop_len₀`,
  `penroseLoop_isLoop`, `penroseLoop_holes`, `penroseHole_isSingular`, `penroseLoop_not_isMolecule`,
  `penroseFlow`, `penroseFlow_isRegular`, `penroseFlow_isBoundaryNormal`, `penroseVecField`,
  `penroseEdge1`, `penroseEdge2`, `penroseEdge3`, `penroseInnerCycle`, `penrose_monodromy`,
  `penrose_not_exact`, `penrose_cohomologyClass_ne_zero`, `penroseFlow_isCollectiveAffine`,
  `penroseFlow_not_isAffine`, `penrose_no_closed_coneProd`.

## Source correspondence

* `manu2_Morikawa_2026.tex` (`arXiv:2608.29086`):
  Section 3.2.2 (Example `ex_20`) and Section 3.2.8 (Proposition `prop_defeq` Part (2),
  Example `example_Q`).

## Formalization Notes

* In `arXiv:2608.29086`, Section 3.2.8, Proposition `prop_defeq` Part (2) asserts that failure of
  the determining equation for a closed family $\prod_{i \in I}(\mathrm{Cone}\, A_i, S_i)$ implies
  the presence of a singular hole. Adding a generator inactive on $S_i$ can alter
  $\mathrm{Cone}\, \bigcup_j A_j$ on a disjoint patch $S_k$ without breaking closedness on overlaps,
  yielding a counterexample with `holesOf M = ∅` (`erratum_prop_defeq_part2`).
-/

@[expose] public section

namespace Papers.arxiv_2608_29086

/-! ### Shared Combinatorial Helpers: Horizontal Dual Escape and Edge Indexing -/

private def rowPos (t : FlatTriangle) : ℤ := 2 * t.x + if t.up then 1 else 0

private def stepRow (east : Bool) (t : FlatTriangle) : FlatTriangle :=
  match east, t.up with
  | true, true => ⟨t.x + 1, t.y, false⟩
  | true, false => ⟨t.x, t.y, true⟩
  | false, true => ⟨t.x, t.y, false⟩
  | false, false => ⟨t.x - 1, t.y, true⟩

private lemma stepRow_adj (east : Bool) (t : FlatTriangle) :
    dualGraph.Adj t (stepRow east t) := by
  rcases t with ⟨x, y, (_ | _)⟩ <;> cases east
  · simpa [stepRow, show x - 1 + 1 = x by omega] using (dualAdj_up_right (x - 1) y).symm
  · exact dualAdj_same_cell x y
  · exact (dualAdj_same_cell x y).symm
  · exact dualAdj_up_right x y

private lemma stepRow_iter (east : Bool) (t : FlatTriangle) (n : ℕ) :
    ((stepRow east)^[n] t).y = t.y ∧
      rowPos ((stepRow east)^[n] t) = rowPos t + if east then (n : ℤ) else -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : ∀ s : FlatTriangle, (stepRow east s).y = s.y ∧
        rowPos (stepRow east s) = rowPos s + if east then 1 else -1 := by
      rintro ⟨x, y, (_ | _)⟩ <;> cases east <;>
        exact ⟨rfl, by simp only [stepRow, rowPos, Bool.false_eq_true, ↓reduceIte]; omega⟩
    exact ⟨(h1 _).1.trans ih.1, by
      rw [(h1 _).2, ih.2]
      cases east <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one] <;>
        omega⟩

private lemma infinite_dualComp_of_rowBounds {S : Submesh} (lo hi : ℤ → ℤ)
    (hS : ∀ t ∈ S, lo t.y ≤ rowPos t ∧ rowPos t ≤ hi t.y)
    {t : FlatTriangle} (ht : rowPos t < lo t.y ∨ hi t.y < rowPos t) :
    (dualCompIn Sᶜ t).Infinite := by
  have esc : ∀ (east : Bool),
      (∀ n : ℕ, (stepRow east)^[n] t ∉ S) → (dualCompIn Sᶜ t).Infinite := fun east hout ↦
    infinite_dualComp_of_ray (fun n ↦ (stepRow east)^[n] t) hout
      (fun n ↦ by rw [Function.iterate_succ_apply']; exact stepRow_adj east _)
      (fun a b hab ↦ by
        have hpos := congrArg rowPos hab
        rw [(stepRow_iter east t a).2, (stepRow_iter east t b).2] at hpos
        cases east <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos <;> omega)
  rcases ht with hlt | hgt
  · exact esc false fun n hm ↦ by
      have hb := hS _ hm; rw [(stepRow_iter false t n).1, (stepRow_iter false t n).2] at hb
      simp only [Bool.false_eq_true, ↓reduceIte] at hb; omega
  · exact esc true fun n hm ↦ by
      have hb := hS _ hm; rw [(stepRow_iter true t n).1, (stepRow_iter true t n).2] at hb
      simp only [↓reduceIte] at hb; omega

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
  refine ⟨fun he ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ triEdge_mem_edges t m⟩
  rcases t with ⟨x, y, (_ | _)⟩
  · rw [FlatTriangle.edges_down] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    exacts [⟨0, FlatEdge.ext rfl⟩, ⟨1, FlatEdge.ext Sym2.eq_swap⟩, ⟨2, FlatEdge.ext Sym2.eq_swap⟩]
  · rw [FlatTriangle.edges_up] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    exacts [⟨0, FlatEdge.ext rfl⟩, ⟨1, FlatEdge.ext rfl⟩, ⟨2, FlatEdge.ext Sym2.eq_swap⟩]

private lemma triEdge_otherTriangle (t : FlatTriangle) (m : Fin 3) :
    (triEdge t m).otherTriangle t = (triEdgeSpecs t m).2.2 := by
  symm; refine FlatEdge.eq_otherTriangle_of_mem_edges (triEdge_mem_edges t m) ?_ ?_
  · rw [triEdge, FlatTriangle.mem_edges_mk_iff]
    rcases t with ⟨x, y, (_ | _)⟩ <;> fin_cases m <;>
      simp [triEdgeSpecs, FlatTriangle.mem_vertexSet_iff]
  · rcases t with ⟨x, y, (_ | _)⟩ <;> fin_cases m <;> simp [triEdgeSpecs, FlatTriangle.mk.injEq]

private lemma dualAdj_imp_exists_triEdgeSpec {t₁ t₂ : FlatTriangle} (h : dualGraph.Adj t₁ t₂) :
    ∃ m : Fin 3, (triEdgeSpecs t₁ m).2.2 = t₂ := by
  rcases h with ⟨hne, e, he1, he2⟩
  rcases (mem_edges_iff_exists_triEdge t₁ e).mp he1 with ⟨m, rfl⟩
  exact ⟨m, (triEdge_otherTriangle t₁ m).symm.trans
    (FlatEdge.eq_otherTriangle_of_mem_edges he1 he2 hne).symm⟩

private lemma mem_boundaryEdges_of_mem_edges_iff {S : Submesh} {t : FlatTriangle}
    (ht : t ∈ S) {e : FlatEdge} (he : e ∈ t.edges) :
    e ∈ boundaryEdges S ↔ e.otherTriangle t ∉ S :=
  ⟨fun ⟨_, _, ht'not, het'⟩ hmem ↦
      ht'not ((FlatEdge.eq_otherTriangle_of_mem_edges he het' fun h ↦ ht'not (h ▸ ht)) ▸ hmem),
    fun hnot ↦ ⟨⟨t, ht, he⟩, e.otherTriangle t, hnot, FlatEdge.mem_otherTriangle_edges he⟩⟩

private lemma vecFieldOfRegularFlow_congr {M : Submesh} {Ψ₁ Ψ₂ : Flow M}
    (h : Ψ₁ = Ψ₂) (h₁ : Ψ₁.IsRegular) (h₂ : Ψ₂.IsRegular) :
    vecFieldOfRegularFlow Ψ₁ h₁ = vecFieldOfRegularFlow Ψ₂ h₂ := by subst h; rfl

/-! ### Part A: Counterexample to Proposition `prop_defeq` Part (2) -/

/-- The finite $12$-triangle union of `hexAround ⟨0, 0⟩` and `hexAround ⟨2, 1⟩`. -/
def twoHexSubmesh : Submesh := (hexAround ⟨0, 0⟩ : Submesh) ∪ (hexAround ⟨2, 1⟩ : Submesh)

private def twoHexFinset : Finset FlatTriangle := hexAround ⟨0, 0⟩ ∪ hexAround ⟨2, 1⟩

private lemma mem_twoHexSubmesh_iff_finset {t : FlatTriangle} :
    t ∈ twoHexSubmesh ↔ t ∈ twoHexFinset := by simp [twoHexSubmesh, twoHexFinset]

private def twoHexRowLo (y : ℤ) : ℤ :=
  if y = -1 then -2 else if y = 0 then -1 else if y = 1 then 3 else 1

private def twoHexRowHi (y : ℤ) : ℤ :=
  if y = -1 then 0 else if y = 0 then 4 else if y = 1 then 5 else 0

private lemma mem_twoHexSubmesh_iff_rowBounds (t : FlatTriangle) :
    t ∈ twoHexSubmesh ↔ twoHexRowLo t.y ≤ rowPos t ∧ rowPos t ≤ twoHexRowHi t.y := by
  constructor
  · intro ht
    exact (show ∀ s ∈ twoHexFinset, twoHexRowLo s.y ≤ rowPos s ∧ rowPos s ≤ twoHexRowHi s.y by
      decide) t (mem_twoHexSubmesh_iff_finset.mp ht)
  · intro hb; rcases t with ⟨tx, ty, up⟩
    have hbox : -1 ≤ tx ∧ tx ≤ 2 ∧ -1 ≤ ty ∧ ty ≤ 1 := by
      have hp : 2 * tx ≤ rowPos ⟨tx, ty, up⟩ ∧ rowPos ⟨tx, ty, up⟩ ≤ 2 * tx + 1 := by
        cases up <;> simp [rowPos]
      simp only [twoHexRowLo, twoHexRowHi] at hb; split_ifs at hb <;> omega
    have hdec : ∀ (ix : Fin 4) (iy : Fin 3) (u : Bool),
        let s : FlatTriangle := ⟨(ix.1 : ℤ) - 1, (iy.1 : ℤ) - 1, u⟩
        (twoHexRowLo s.y ≤ rowPos s ∧ rowPos s ≤ twoHexRowHi s.y) → s ∈ twoHexFinset := by decide
    let ix : Fin 4 := ⟨(tx + 1).toNat, by omega⟩; let iy : Fin 3 := ⟨(ty + 1).toNat, by omega⟩
    have hix : (ix.1 : ℤ) - 1 = tx := by dsimp [ix]; omega
    have hiy : (iy.1 : ℤ) - 1 = ty := by dsimp [iy]; omega
    exact mem_twoHexSubmesh_iff_finset.mpr
      (by simpa [hix, hiy] using hdec ix iy up (by simpa [hix, hiy] using hb))

/-- The two-hexagon submesh `twoHexSubmesh` is hole-free (`holesOf twoHexSubmesh = ∅`). -/
lemma twoHexSubmesh_isHoleFree : IsHoleFree twoHexSubmesh := by
  rw [isHoleFree_iff]; intro t ht
  have hnot := mt (mem_twoHexSubmesh_iff_rowBounds t).mpr ht
  exact infinite_dualComp_of_rowBounds twoHexRowLo twoHexRowHi
    (fun s hs ↦ (mem_twoHexSubmesh_iff_rowBounds s).mp hs) (by omega)

private lemma twoHex_hexAround_subset_iff {v : FlatVertex}
    (h : (hexAround v : Submesh) ⊆ twoHexSubmesh) : v = ⟨0, 0⟩ ∨ v = ⟨2, 1⟩ := by
  have hup : (⟨v.x, v.y, true⟩ : FlatTriangle) ∈ twoHexFinset :=
    mem_twoHexSubmesh_iff_finset.mp (h (by simp [hexAround_def]))
  have hdec : ∀ t ∈ twoHexFinset, t.up = true → hexAround ⟨t.x, t.y⟩ ⊆ twoHexFinset →
      (⟨t.x, t.y⟩ : FlatVertex) = ⟨0, 0⟩ ∨ (⟨t.x, t.y⟩ : FlatVertex) = ⟨2, 1⟩ := by decide
  exact hdec ⟨v.x, v.y, true⟩ hup rfl fun s hs ↦ mem_twoHexSubmesh_iff_finset.mp (h hs)

private lemma twoHex_cross_adj {t₁ t₂ : FlatTriangle}
    (h1 : t₁ ∈ hexAround ⟨0, 0⟩) (h2 : t₂ ∈ hexAround ⟨2, 1⟩) (hadj : dualGraph.Adj t₁ t₂) :
    t₁ = ⟨0, 0, true⟩ ∧ t₂ = ⟨1, 0, false⟩ :=
  (show ∀ s₁ ∈ hexAround ⟨0, 0⟩, ∀ s₂ ∈ hexAround ⟨2, 1⟩,
      (∃ m : Fin 3, (triEdgeSpecs s₁ m).2.2 = s₂) →
      s₁ = ⟨0, 0, true⟩ ∧ s₂ = ⟨1, 0, false⟩ by decide)
    t₁ h1 t₂ h2 (dualAdj_imp_exists_triEdgeSpec hadj)

private lemma twoHexPatch_subset (n : ℤ) :
    (if n = 0 then (hexAround ⟨0, 0⟩ : Submesh)
      else if n = 1 then (hexAround ⟨2, 1⟩ : Submesh)
      else ({⟨0, 0, true⟩, ⟨1, 0, false⟩} : Submesh)) ⊆ twoHexSubmesh := by
  split_ifs
  · exact Set.subset_union_left
  · exact Set.subset_union_right
  · rintro s (rfl | rfl)
    · exact Or.inl (by simp [hexAround_def])
    · exact Or.inr (by simp [hexAround_def])

/-- The $3$-patch open covering of `twoHexSubmesh`: patch `0` is `hexAround ⟨0, 0⟩`, patch `1` is
`hexAround ⟨2, 1⟩`, and patch `2` is `{⟨0, 0, true⟩, ⟨1, 0, false⟩}` across `(1, 0)–(1, 1)`. -/
def twoHexCover : OpenCovering twoHexSubmesh where
  I := ({0, 1, 2} : Set ℤ)
  S := fun i ↦
    if i.1 = 0 then (hexAround ⟨0, 0⟩ : Submesh)
    else if i.1 = 1 then (hexAround ⟨2, 1⟩ : Submesh)
    else ({⟨0, 0, true⟩, ⟨1, 0, false⟩} : Submesh)
  subset := fun i ↦ by exact twoHexPatch_subset i.1
  holeFree := fun i ↦ by
    split_ifs
    · exact isHoleFree_hexAround ⟨0, 0⟩
    · exact isHoleFree_hexAround ⟨2, 1⟩
    · refine isHoleFree_of_subset_hexAround (v := ⟨1, 0⟩) ?_
      rintro s (rfl | rfl) <;> simp [hexAround_def]
  cover_int := by
    apply Set.Subset.antisymm
    · intro p hp
      rw [(hexDiamondTriCover twoHexSubmesh).cover_int] at hp
      rcases Set.mem_iUnion.mp hp with ⟨j, hj⟩; rcases j.2 with ⟨k, hk, hkeq⟩
      have hpatch : (hexDiamondTriCover twoHexSubmesh).S j = hexDiamondTriPatch k := by
        change hexDiamondTriPatch (hexDiamondTriKeyEquiv.symm j.1) = hexDiamondTriPatch k
        rw [← hkeq, Equiv.symm_apply_apply]
      rw [hpatch] at hj
      rcases k with v | ⟨t₁, t₂⟩ | t
      · rcases twoHex_hexAround_subset_iff hk with rfl | rfl
        · exact Set.mem_iUnion.mpr ⟨⟨0, by simp⟩, hj⟩
        · exact Set.mem_iUnion.mpr ⟨⟨1, by simp⟩, hj⟩
      · rcases hk with ⟨ht₁, ht₂, hadj⟩
        rcases ht₁ with h10 | h11 <;> rcases ht₂ with h20 | h21
        · exact Set.mem_iUnion.mpr ⟨⟨0, by simp⟩,
            geomInt_mono (by rintro s (rfl | rfl); exacts [h10, h20]) hj⟩
        · rcases twoHex_cross_adj h10 h21 hadj with ⟨rfl, rfl⟩
          exact Set.mem_iUnion.mpr ⟨⟨2, by simp⟩, hj⟩
        · rcases twoHex_cross_adj h20 h11 hadj.symm with ⟨rfl, rfl⟩
          exact Set.mem_iUnion.mpr ⟨⟨2, by simp⟩,
            geomInt_mono (by rintro s (rfl | rfl); exacts [Or.inr rfl, Or.inl rfl]) hj⟩
        · exact Set.mem_iUnion.mpr ⟨⟨1, by simp⟩,
            geomInt_mono (by rintro s (rfl | rfl); exacts [h11, h21]) hj⟩
      · rcases hk with ht0 | ht1
        · exact Set.mem_iUnion.mpr ⟨⟨0, by simp⟩, geomInt_mono (by rintro s rfl; exact ht0) hj⟩
        · exact Set.mem_iUnion.mpr ⟨⟨1, by simp⟩, geomInt_mono (by rintro s rfl; exact ht1) hj⟩
    · intro p hp; rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
      exact geomInt_mono (twoHexPatch_subset i.1) hi

/-- Base tangent cone whose induced flow on `twoHexSubmesh` decomposes into `hexLoop ⟨0, 0⟩` and
`hexLoop ⟨2, 1⟩`. -/
def twoHexBaseCone : TangentCone where
  gens := {(0, 0, -1), (-1, 0, 0), (0, -1, 0), (1, 0, -2), (1, -1, -1)}
  nonempty := by simp

/-- Perturbed tangent cone adding `(1, -1, -2)` to `twoHexBaseCone`; it agrees with
`twoHexBaseCone` on `hexAround ⟨0, 0⟩` while changing the height at `(3, 1)`. -/
def twoHexPerturbedCone : TangentCone where
  gens := insert (1, -1, -2) twoHexBaseCone.gens
  nonempty := Finset.insert_nonempty _ _

/-- Local tangent-cone family on `twoHexCover`: `twoHexPerturbedCone` on patch `0` and
`twoHexBaseCone` on patches `1` and `2`. -/
def twoHexCones (i : twoHexCover.I) : TangentCone :=
  if i.1 = 0 then twoHexPerturbedCone else twoHexBaseCone

/-- `twoHexPerturbedCone` and `twoHexBaseCone` share identical heights on `hexAround ⟨0, 0⟩`. -/
lemma twoHex_heightZ_eq_on_hex0 :
    ∀ v ∈ vertexSet (hexAround ⟨0, 0⟩ : Submesh),
      heightZ twoHexPerturbedCone v = heightZ twoHexBaseCone v := by
  have hdec : ∀ t ∈ hexAround ⟨0, 0⟩, ∀ v ∈ t.vertexSet,
      heightZ twoHexPerturbedCone v = heightZ twoHexBaseCone v := by decide
  rintro v ⟨t, ht, hvt⟩; exact hdec t ht v hvt

/-- The restricted-cone family `(twoHexCones i, twoHexCover.S i)` is closed ($\delta^0 = 0$). -/
lemma twoHexCones_isClosed :
    IsClosedConeProd twoHexCover (fun i ↦ restrictCone (twoHexCones i) (twoHexCover.S i)) := by
  rw [isClosedConeProd_iff_eq_on_inter]
  intro i j v hv; rcases mem_vertexSet_iff.mp hv with ⟨t, ⟨hti, htj⟩, hvt⟩
  simp only [twoHexCones]
  split_ifs with hi hj hj'
  · rfl
  · exact twoHex_heightZ_eq_on_hex0 v ⟨t, by simpa [twoHexCover, hi] using hti, hvt⟩
  · exact (twoHex_heightZ_eq_on_hex0 v ⟨t, by simpa [twoHexCover, hj'] using htj, hvt⟩).symm
  · rfl

/-- By Lemma H, the local affine flows of `twoHexCones` are consistent on `twoHexCover`. -/
lemma twoHexCones_isConsistent :
    IsConsistentFlowFamily twoHexCover (fun i ↦ affineFlow (twoHexCones i) (twoHexCover.S i)) :=
  lemma_H_forward twoHexCover twoHexCones twoHexCones_isClosed

/-- The collective affine flow of `twoHexCones` equals `affineFlow twoHexBaseCone`. -/
lemma twoHexCollectiveFlow_eq_base :
    collectiveAffineFlow twoHexCover twoHexCones = affineFlow twoHexBaseCone twoHexSubmesh := by
  symm
  refine collectiveFlow_unique twoHexCover
    (fun i ↦ affineFlow (twoHexCones i) (twoHexCover.S i)) fun i ↦ ?_
  rw [affineFlow_restrict (twoHexCover.subset i)]; simp only [twoHexCones]
  split_ifs with hi
  · refine affineFlow_eq_of_restrictCone_eq ((restrictCone_eq_iff_heightZ _ _ _).mpr fun v hv ↦ ?_)
    exact (twoHex_heightZ_eq_on_hex0 v (by simpa [twoHexCover, hi] using hv)).symm
  · rfl

/-- The collective affine flow of `twoHexCones` is regular on `twoHexSubmesh`. -/
lemma twoHexCollectiveFlow_isRegular : (collectiveAffineFlow twoHexCover twoHexCones).IsRegular :=
  twoHexCollectiveFlow_eq_base ▸ affineFlow_isRegular twoHexBaseCone twoHexSubmesh

/-- The collective affine flow of `twoHexCones` is boundary-normal on `twoHexSubmesh`. -/
lemma twoHexCollectiveFlow_isBoundaryNormal :
    (collectiveAffineFlow twoHexCover twoHexCones).IsBoundaryNormal := by
  rw [twoHexCollectiveFlow_eq_base]
  have hdec : ∀ t ∈ twoHexFinset, ∀ m : Fin 3, (triEdgeSpecs t m).2.2 ∉ twoHexFinset →
      let u := (triEdgeSpecs t m).1; let v := (triEdgeSpecs t m).2.1
      |(v.x + v.y + 3 * heightZ twoHexBaseCone v) -
        (u.x + u.y + 3 * heightZ twoHexBaseCone u)| = 2 := by decide
  intro e he; rcases he with ⟨⟨t, ht, het⟩, t', ht'not, het'⟩
  rcases (mem_edges_iff_exists_triEdge t e).mp het with ⟨m, rfl⟩
  have hnot_other : (triEdgeSpecs t m).2.2 ∉ twoHexFinset := by
    rw [← mem_twoHexSubmesh_iff_finset, ← triEdge_otherTriangle t m]
    exact (mem_boundaryEdges_of_mem_edges_iff ht het).mp ⟨⟨t, ht, het⟩, t', ht'not, het'⟩
  exact ⟨(mem_flowOfCone_normalEdges_iff_heightZ twoHexBaseCone (triEdgeSpec_isMeshEdge t m)).mpr
    (hdec t (mem_twoHexSubmesh_iff_finset.mp ht) m hnot_other), ⟨t, ht, het⟩⟩

/-- Finite index set enumerating all three patches of `twoHexCover`. -/
def twoHexCoverIdxFinset : Finset twoHexCover.I :=
  {⟨0, by simp [twoHexCover]⟩, ⟨1, by simp [twoHexCover]⟩, ⟨2, by simp [twoHexCover]⟩}

lemma mem_twoHexCoverIdxFinset (i : twoHexCover.I) : i ∈ twoHexCoverIdxFinset := by
  rcases i with ⟨n, hn⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by simpa [twoHexCover] using hn) with rfl | rfl | rfl <;>
    simp [twoHexCoverIdxFinset]

lemma twoHexCoverIdxFinset_nonempty : twoHexCoverIdxFinset.Nonempty :=
  ⟨⟨0, by simp [twoHexCover]⟩, by simp [twoHexCoverIdxFinset]⟩

/-- The determining equation fails for `(twoHexCover, twoHexCones)` at `(2, 1)–(3, 1)`. -/
lemma twoHexCollectiveFlow_ne_biUnion :
    collectiveAffineFlow twoHexCover twoHexCones ≠
      affineFlow
        (TangentCone.biUnion twoHexCoverIdxFinset twoHexCoverIdxFinset_nonempty twoHexCones)
        twoHexSubmesh := by
  rw [twoHexCollectiveFlow_eq_base]; intro heq
  let h2131 : IsMeshEdge ⟨2, 1⟩ ⟨3, 1⟩ := by simp [isMeshEdge_iff]
  have he₀_mem : mkFlatEdge h2131 ∈ edgeSet twoHexSubmesh :=
    ⟨⟨2, 1, true⟩, Or.inr (by simp [hexAround_def]),
      (FlatTriangle.mem_edges_mk_iff h2131).mpr (by simp)⟩
  have hbi21 : heightZ (TangentCone.biUnion twoHexCoverIdxFinset twoHexCoverIdxFinset_nonempty
      twoHexCones) ⟨2, 1⟩ = -1 := by
    rw [heightZ_biUnion]
    simp [twoHexCoverIdxFinset, twoHexCones,
      show heightZ twoHexPerturbedCone ⟨2, 1⟩ = -1 by decide,
      show heightZ twoHexBaseCone ⟨2, 1⟩ = -1 by decide]
  have hbi31 : heightZ (TangentCone.biUnion twoHexCoverIdxFinset twoHexCoverIdxFinset_nonempty
      twoHexCones) ⟨3, 1⟩ = -2 := by
    rw [heightZ_biUnion]
    simp [twoHexCoverIdxFinset, twoHexCones,
      show heightZ twoHexPerturbedCone ⟨3, 1⟩ = -2 by decide,
      show heightZ twoHexBaseCone ⟨3, 1⟩ = -1 by decide]
  have hmem_rhs : mkFlatEdge h2131 ∈ (affineFlow (TangentCone.biUnion twoHexCoverIdxFinset
      twoHexCoverIdxFinset_nonempty twoHexCones) twoHexSubmesh).normalEdges :=
    ⟨(mem_flowOfCone_normalEdges_iff_heightZ _ h2131).mpr (by rw [hbi21, hbi31]; decide), he₀_mem⟩
  rw [← heq] at hmem_rhs
  have hbad := (mem_flowOfCone_normalEdges_iff_heightZ twoHexBaseCone h2131).mp hmem_rhs.1
  exact absurd hbad (by decide)

/-- **Counterexample to literal Proposition `prop_defeq` Part (2) (Section 3.2.8)**:
there exist a finite hole-free submesh `M`, finite open covering `V`, and closed family `A` of
local tangent cones whose regular boundary-normal collective affine flow fails the determining
equation while `M` has no singular holes (`holesOf M = ∅`). -/
theorem erratum_prop_defeq_part2 :
    ∃ (M : Submesh) (V : OpenCovering M) (s : Finset V.I) (hs : s.Nonempty)
      (A : V.I → TangentCone),
      (∀ i : V.I, i ∈ s) ∧
      IsClosedConeProd V (fun i ↦ restrictCone (A i) (V.S i)) ∧
      IsConsistentFlowFamily V (fun i ↦ affineFlow (A i) (V.S i)) ∧
      (collectiveAffineFlow V A).IsBoundaryNormal ∧
      collectiveAffineFlow V A ≠ affineFlow (TangentCone.biUnion s hs A) M ∧
      (∀ U ∈ holesOf M, ¬ IsSingular U) :=
  ⟨twoHexSubmesh, twoHexCover, twoHexCoverIdxFinset, twoHexCoverIdxFinset_nonempty, twoHexCones,
    mem_twoHexCoverIdxFinset, twoHexCones_isClosed, twoHexCones_isConsistent,
    twoHexCollectiveFlow_isBoundaryNormal, twoHexCollectiveFlow_ne_biUnion,
    fun U hU ↦ absurd (twoHexSubmesh_isHoleFree ▸ hU) (Set.notMem_empty U)⟩

/-! ### Part B: Example Q — The Penrose Stairs (Section 3.2.8 & Example 20) -/

/-- The finite set of $12$ flat triangles surrounding `⟨0, 0, true⟩`. -/
def penroseTrisFinset : Finset FlatTriangle :=
  (hexAround ⟨0, 0⟩ ∪ hexAround ⟨1, 0⟩ ∪ hexAround ⟨1, 1⟩).erase ⟨0, 0, true⟩

/-- The $12$-triangle annular submesh supporting the Penrose-stairs loop $L_3$. -/
def penroseSubmesh : Submesh := (penroseTrisFinset : Set FlatTriangle)

/-- The single-triangle singular hole $U_3 = \{\langle 0, 0, \mathrm{true}\rangle\}$. -/
def penroseHole : Submesh := ({⟨0, 0, true⟩} : Submesh)

private def penroseCycle : Fin 12 → FlatTriangle :=
  ![⟨0, -1, false⟩, ⟨0, -1, true⟩, ⟨1, -1, false⟩, ⟨1, 0, true⟩,
    ⟨1, 0, false⟩, ⟨1, 1, true⟩, ⟨1, 1, false⟩, ⟨0, 1, true⟩,
    ⟨0, 0, false⟩, ⟨-1, 0, true⟩, ⟨-1, -1, false⟩, ⟨-1, -1, true⟩]

private lemma penroseCycle_mem (k : Fin 12) : penroseCycle k ∈ penroseSubmesh :=
  (show ∀ i : Fin 12, penroseCycle i ∈ penroseTrisFinset by decide) k

/-- The $12$-triangle Penrose-stairs trajectory $L_3$ on $H_0$ (Example `ex_20` / `example_Q`). -/
def penroseLoop : Trajectory fullMesh where
  tris := penroseSubmesh
  tris_subset := Set.subset_univ _
  nonempty := ⟨⟨0, -1, false⟩, by
    change (⟨0, -1, false⟩ : FlatTriangle) ∈ penroseTrisFinset; decide⟩
  normalEdges := boundaryEdges penroseSubmesh
  normalEdges_subset := fun _ h ↦ h.1
  connected := by
    let R : FlatTriangle → FlatTriangle → Prop := fun a b ↦
      a ∈ penroseSubmesh ∧ b ∈ penroseSubmesh ∧ a ≠ b ∧
      ∃ e : FlatEdge, e ∈ a.edges ∧ e ∈ b.edges ∧ e ∉ boundaryEdges penroseSubmesh
    have hstep_dec : ∀ k : Fin 12, ∃ m : Fin 3, (triEdgeSpecs (penroseCycle k) m).2.2 =
        penroseCycle ⟨(k.1 + 1) % 12, Nat.mod_lt _ (by omega)⟩ := by decide
    have hstep : ∀ k : Fin 12,
        R (penroseCycle k) (penroseCycle ⟨(k.1 + 1) % 12, Nat.mod_lt _ (by omega)⟩) := fun k ↦ by
      rcases hstep_dec k with ⟨m, hm⟩
      have hoth := (triEdge_otherTriangle (penroseCycle k) m).trans hm
      refine ⟨penroseCycle_mem k, penroseCycle_mem _,
        hoth ▸ (FlatEdge.otherTriangle_ne (triEdge_mem_edges _ m)).symm,
        triEdge (penroseCycle k) m, triEdge_mem_edges _ m,
        hoth ▸ FlatEdge.mem_otherTriangle_edges (triEdge_mem_edges _ m), ?_⟩
      rw [mem_boundaryEdges_of_mem_edges_iff (S := penroseSubmesh)
        (penroseCycle_mem k) (triEdge_mem_edges _ m), hoth]
      exact not_not.mpr (penroseCycle_mem _)
    have hwalk : ∀ (k : Fin 12) (n : ℕ), Relation.ReflTransGen R (penroseCycle k)
        (penroseCycle ⟨(k.1 + n) % 12, Nat.mod_lt _ (by omega)⟩) := fun k n ↦ by
      induction n with
      | zero => rw [show (⟨(k.1 + 0) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = k from
          Fin.ext (by dsimp; omega)]
      | succ m ih =>
        exact Relation.ReflTransGen.tail ih
          ((show (⟨((k.1 + m) % 12 + 1) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) =
            ⟨(k.1 + (m + 1)) % 12, Nat.mod_lt _ (by omega)⟩ from Fin.ext (by dsimp; omega)) ▸
            hstep ⟨(k.1 + m) % 12, Nat.mod_lt _ (by omega)⟩)
    intro t₁ ht₁ t₂ ht₂
    have hex : ∀ s ∈ penroseTrisFinset, ∃ k : Fin 12, penroseCycle k = s := by decide
    rcases hex t₁ ht₁ with ⟨k₁, rfl⟩; rcases hex t₂ ht₂ with ⟨k₂, rfl⟩
    exact (show (⟨(k₁.1 + (k₂.1 + 12 - k₁.1) % 12) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) =
      k₂ from Fin.ext (by dsimp; omega)) ▸ hwalk k₁ ((k₂.1 + 12 - k₁.1) % 12)

/-- The Penrose-stairs loop $L_3$ has length $\mathrm{len}_0(L_3) = 12$. -/
lemma penroseLoop_len₀ : penroseLoop.len₀ = 12 := by
  have hcard : penroseTrisFinset.card = 12 := by decide
  change (penroseTrisFinset : Set FlatTriangle).encard = 12
  rw [Set.encard_coe_eq_coe_finsetCard, hcard]; rfl

/-- The trajectory `penroseLoop` is a loop on $H_0$. -/
lemma penroseLoop_isLoop : penroseLoop.IsLoop := by
  refine ⟨penroseTrisFinset.finite_toSet, ?_, fun _ h ↦ h⟩
  have hdec : ∀ t ∈ penroseTrisFinset, ∃ m₀ : Fin 3, (triEdgeSpecs t m₀).2.2 ∉ penroseTrisFinset ∧
      ∀ m : Fin 3, (triEdgeSpecs t m).2.2 ∉ penroseTrisFinset → m = m₀ := by decide
  intro t ht; have htS : t ∈ penroseSubmesh := ht
  rcases hdec t htS with ⟨m₀, hm₀, huniq⟩
  refine ⟨triEdge t m₀, ⟨triEdge_mem_edges t m₀, ?_⟩, ?_⟩
  · change triEdge t m₀ ∈ boundaryEdges penroseSubmesh
    rw [mem_boundaryEdges_of_mem_edges_iff htS (triEdge_mem_edges t m₀), triEdge_otherTriangle]
    exact hm₀
  · rintro e ⟨het, hebd⟩
    rcases (mem_edges_iff_exists_triEdge t e).mp het with ⟨m, rfl⟩
    change triEdge t m ∈ boundaryEdges penroseSubmesh at hebd
    rw [mem_boundaryEdges_of_mem_edges_iff htS (triEdge_mem_edges t m),
      triEdge_otherTriangle] at hebd
    rw [huniq m hebd]

private def penroseRowLo (y : ℤ) : ℤ :=
  if y = -1 then -2 else if y = 0 then -1 else if y = 1 then 1 else 1

private def penroseRowHi (y : ℤ) : ℤ :=
  if y = -1 then 2 else if y = 0 then 3 else if y = 1 then 3 else 0

private lemma rowBounds_imp_mem_penrose_or_hole {t : FlatTriangle}
    (hb : penroseRowLo t.y ≤ rowPos t ∧ rowPos t ≤ penroseRowHi t.y) :
    t ∈ penroseSubmesh ∨ t = ⟨0, 0, true⟩ := by
  rcases t with ⟨tx, ty, up⟩
  have hbox : -1 ≤ tx ∧ tx ≤ 1 ∧ -1 ≤ ty ∧ ty ≤ 1 := by
    have hp : 2 * tx ≤ rowPos ⟨tx, ty, up⟩ ∧ rowPos ⟨tx, ty, up⟩ ≤ 2 * tx + 1 := by
      cases up <;> simp [rowPos]
    simp only [penroseRowLo, penroseRowHi] at hb; split_ifs at hb <;> omega
  have hdec : ∀ (ix iy : Fin 3) (u : Bool),
      let s : FlatTriangle := ⟨(ix.1 : ℤ) - 1, (iy.1 : ℤ) - 1, u⟩
      (penroseRowLo s.y ≤ rowPos s ∧ rowPos s ≤ penroseRowHi s.y) →
      s ∈ penroseTrisFinset ∨ s = ⟨0, 0, true⟩ := by decide
  let ix : Fin 3 := ⟨(tx + 1).toNat, by omega⟩; let iy : Fin 3 := ⟨(ty + 1).toNat, by omega⟩
  have hix : (ix.1 : ℤ) - 1 = tx := by dsimp [ix]; omega
  have hiy : (iy.1 : ℤ) - 1 = ty := by dsimp [iy]; omega
  simpa [penroseSubmesh, hix, hiy] using hdec ix iy up (by simpa [hix, hiy] using hb)

private lemma penroseHole_dualComp :
    dualCompIn penroseSubmeshᶜ ⟨0, 0, true⟩ = penroseHole := by
  have hnot_hole : (⟨0, 0, true⟩ : FlatTriangle) ∉ penroseSubmesh := by
    change (⟨0, 0, true⟩ : FlatTriangle) ∉ penroseTrisFinset; decide
  ext t; constructor
  · rintro ⟨_, hreach⟩
    cases hreach using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head a b hab _ _ =>
      exfalso; rcases hab with ⟨_, hbnot, hne, e, hea, heb⟩
      rcases (mem_edges_iff_exists_triEdge ⟨0, 0, true⟩ e).mp hea with ⟨m, rfl⟩
      have hbeq := (FlatEdge.eq_otherTriangle_of_mem_edges (triEdge_mem_edges _ m) heb hne).trans
        (triEdge_otherTriangle _ m)
      exact hbnot (hbeq ▸ (show (triEdgeSpecs ⟨0, 0, true⟩ m).2.2 ∈ penroseTrisFinset by
        fin_cases m <;> decide))
  · rintro rfl; exact mem_dualCompIn_self hnot_hole

/-- The Penrose-stairs loop encloses the unique $1$-triangle hole `penroseHole`. -/
lemma penroseLoop_holes : penroseLoop.holes = {penroseHole} := by
  have hnot_hole : (⟨0, 0, true⟩ : FlatTriangle) ∉ penroseSubmesh := by
    change (⟨0, 0, true⟩ : FlatTriangle) ∉ penroseTrisFinset; decide
  have hbd_dec : ∀ s ∈ penroseTrisFinset,
      penroseRowLo s.y ≤ rowPos s ∧ rowPos s ≤ penroseRowHi s.y := by decide
  ext U; constructor
  · rintro ⟨hfin, t, htnot, rfl⟩
    by_cases ht : t = ⟨0, 0, true⟩
    · subst ht; exact penroseHole_dualComp
    · exfalso
      have hfail : ¬ (penroseRowLo t.y ≤ rowPos t ∧ rowPos t ≤ penroseRowHi t.y) := fun hb ↦
        (rowBounds_imp_mem_penrose_or_hole hb).elim htnot ht
      exact infinite_dualComp_of_rowBounds penroseRowLo penroseRowHi
        (fun s hs ↦ hbd_dec s hs) (by omega) hfin
  · rintro rfl; exact ⟨Set.finite_singleton _, ⟨0, 0, true⟩, hnot_hole, penroseHole_dualComp.symm⟩

/-- The single-triangle hole `penroseHole` is singular (not loop decomposable). -/
theorem penroseHole_isSingular : IsSingular penroseHole := by
  intro hdec
  rcases (isLoopDecomposable_iff_exists_flow (Set.subset_univ penroseHole)
    (Set.finite_singleton _) (Set.singleton_nonempty _)).mp hdec with ⟨Ψ, hreg, hbd⟩
  let t₀ : FlatTriangle := ⟨0, 0, true⟩
  let e₁ : FlatEdge := mkFlatEdge (u := ⟨0, 0⟩) (v := ⟨1, 0⟩) (by simp [isMeshEdge_iff])
  let e₂ : FlatEdge := mkFlatEdge (u := ⟨1, 0⟩) (v := ⟨1, 1⟩) (by simp [isMeshEdge_iff])
  have he₁t : e₁ ∈ t₀.edges := (FlatTriangle.mem_edges_mk_iff _).mpr (by simp [t₀])
  have he₂t : e₂ ∈ t₀.edges := (FlatTriangle.mem_edges_mk_iff _).mpr (by simp [t₀])
  have he₁bd : e₁ ∈ boundaryEdges penroseHole := ⟨⟨t₀, rfl, he₁t⟩, ⟨0, -1, false⟩,
    by simp [penroseHole], (FlatTriangle.mem_edges_mk_iff _).mpr (by simp)⟩
  have he₂bd : e₂ ∈ boundaryEdges penroseHole := ⟨⟨t₀, rfl, he₂t⟩, ⟨1, 0, false⟩,
    by simp [penroseHole], (FlatTriangle.mem_edges_mk_iff _).mpr (by simp)⟩
  have hp := congrArg FlatEdge.pair
    ((hreg t₀ rfl).unique ⟨he₁t, hbd e₁ he₁bd⟩ ⟨he₂t, hbd e₂ he₂bd⟩)
  simp only [e₁, e₂, mkFlatEdge_pair, Sym2.eq_iff, FlatVertex.ext_iff] at hp; omega

/-- Because `penroseHole` is singular, `penroseLoop` is not a molecule. -/
theorem penroseLoop_not_isMolecule : ¬ penroseLoop.IsMolecule := fun hmol ↦
  penroseHole_isSingular (hmol.1.2 penroseHole (by rw [penroseLoop_holes]; exact rfl))

/-- The flow on `penroseSubmesh` induced by `penroseLoop`. -/
def penroseFlow : Flow penroseSubmesh := ⟨penroseLoop.normalEdges, penroseLoop.normalEdges_subset⟩

/-- `penroseFlow` is regular on `penroseSubmesh`. -/
lemma penroseFlow_isRegular : penroseFlow.IsRegular := penroseLoop_isLoop.2.1

/-- `penroseFlow` is boundary-normal on `penroseSubmesh`. -/
lemma penroseFlow_isBoundaryNormal : penroseFlow.IsBoundaryNormal := penroseLoop_isLoop.2.2

/-- The canonical closed consistent vector field $\beta_{L_3} \in C^1(\mathrm{penroseSubmesh})$. -/
noncomputable def penroseVecField : Cochain1 penroseSubmesh :=
  vecFieldOfRegularFlow penroseFlow penroseFlow_isRegular

/-- First oriented edge `(0, 0) → (1, 0)` of the inner cycle around `penroseHole`. -/
def penroseEdge1 : OrientedEdge penroseSubmesh :=
  ⟨⟨0, 0⟩, ⟨1, 0⟩, by simp [isMeshEdge_iff],
    ⟨⟨0, -1, false⟩, by change (⟨0, -1, false⟩ : FlatTriangle) ∈ penroseTrisFinset; decide,
      (FlatTriangle.mem_edges_mk_iff _).mpr (by simp)⟩⟩

/-- Second oriented edge `(1, 0) → (1, 1)` of the inner cycle around `penroseHole`. -/
def penroseEdge2 : OrientedEdge penroseSubmesh :=
  ⟨⟨1, 0⟩, ⟨1, 1⟩, by simp [isMeshEdge_iff],
    ⟨⟨1, 0, false⟩, by change (⟨1, 0, false⟩ : FlatTriangle) ∈ penroseTrisFinset; decide,
      (FlatTriangle.mem_edges_mk_iff _).mpr (by simp)⟩⟩

/-- Third oriented edge `(1, 1) → (0, 0)` of the inner cycle around `penroseHole`. -/
def penroseEdge3 : OrientedEdge penroseSubmesh :=
  ⟨⟨1, 1⟩, ⟨0, 0⟩, by simp [isMeshEdge_iff],
    ⟨⟨0, 0, false⟩, by change (⟨0, 0, false⟩ : FlatTriangle) ∈ penroseTrisFinset; decide,
      (FlatTriangle.mem_edges_mk_iff _).mpr (by simp)⟩⟩

/-- Counterclockwise $3$-edge closed walk `(0, 0) → (1, 0) → (1, 1) → (0, 0)` around
`penroseHole`. -/
def penroseInnerCycle : MeshWalk penroseSubmesh ⟨0, 0⟩ ⟨0, 0⟩ :=
  .cons penroseEdge1 (.cons penroseEdge2 (.cons penroseEdge3
    (.nil ⟨0, 0⟩ ⟨⟨0, 0, false⟩,
      by change (⟨0, 0, false⟩ : FlatTriangle) ∈ penroseTrisFinset; decide, by simp⟩)))

private lemma penroseVecField_eval_of_normal {t : FlatTriangle} (ht : t ∈ penroseSubmesh)
    (e : OrientedEdge penroseSubmesh) (hte : mkFlatEdge e.isEdge ∈ t.edges)
    (hnorm : mkFlatEdge e.isEdge ∈ penroseFlow.normalEdges)
    (hmod1 : ((e.v.x + e.v.y) - (e.u.x + e.u.y)) % 3 = 1) :
    penroseVecField.eval e = -2 := by
  have h1 := vecFieldOfRegularFlow_absOnEdge_of_mem penroseFlow penroseFlow_isRegular ht hte hnorm
  rw [Cochain1.absOnEdge_mk] at h1
  change |penroseVecField.eval e| = 2 at h1
  have hmod := vecFieldOfRegularFlow_mod_three penroseFlow penroseFlow_isRegular e
  change penroseVecField.eval e % 3 = ((e.v.x + e.v.y) - (e.u.x + e.u.y)) % 3 at hmod
  rw [hmod1] at hmod
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h1 with h2 | hm2
  · rw [h2] at hmod; omega
  · exact hm2

/-- **Monodromy of the Penrose stairs**: integrating `penroseVecField` around
`penroseInnerCycle` yields $-6$. -/
theorem penrose_monodromy : walkSum penroseVecField penroseInnerCycle = -6 := by
  have hnot0 : (⟨0, 0, true⟩ : FlatTriangle) ∉ penroseSubmesh := by
    change (⟨0, 0, true⟩ : FlatTriangle) ∉ penroseTrisFinset; decide
  have evalE : ∀ {t : FlatTriangle} (_ : t ∈ penroseTrisFinset) (e : OrientedEdge penroseSubmesh),
      mkFlatEdge e.isEdge ∈ t.edges → mkFlatEdge e.isEdge ∈ (⟨0, 0, true⟩ : FlatTriangle).edges →
      ((e.v.x + e.v.y) - (e.u.x + e.u.y)) % 3 = 1 → penroseVecField.eval e = -2 :=
    fun ht e hte ht0 hmod ↦ penroseVecField_eval_of_normal ht e hte ⟨e.mem, _, hnot0, ht0⟩ hmod
  have h1 := evalE (t := ⟨0, -1, false⟩) (by decide) penroseEdge1
    ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp [penroseEdge1]))
    ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp [penroseEdge1])) (by decide)
  have h2 := evalE (t := ⟨1, 0, false⟩) (by decide) penroseEdge2
    ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp [penroseEdge2]))
    ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp [penroseEdge2])) (by decide)
  have h3 := evalE (t := ⟨0, 0, false⟩) (by decide) penroseEdge3
    ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp [penroseEdge3]))
    ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp [penroseEdge3])) (by decide)
  change penroseVecField.eval penroseEdge1 +
    (penroseVecField.eval penroseEdge2 + (penroseVecField.eval penroseEdge3 + 0)) = -6
  rw [h1, h2, h3]; rfl

/-- The Penrose-stairs vector field `penroseVecField` is not exact. -/
theorem penrose_not_exact : ¬ IsExact penroseVecField := by
  rintro ⟨α, hα⟩
  have h0 : walkSum penroseVecField penroseInnerCycle = 0 := by
    rw [← hα, walkSum_d0]; exact sub_self _
  linarith [penrose_monodromy]

/-- `penroseVecField` defines a nonzero cohomology class in $H^1(\mathrm{penroseSubmesh})$. -/
theorem penrose_cohomologyClass_ne_zero :
    cohomologyClass penroseVecField
      (vecFieldOfRegularFlow_isClosed penroseFlow penroseFlow_isRegular) ≠ 0 :=
  fun h ↦ penrose_not_exact ((cohomologyClass_eq_zero_iff (β := penroseVecField)
    (vecFieldOfRegularFlow_isClosed penroseFlow penroseFlow_isRegular)).mp h)

/-- By Proposition F, `penroseFlow` is a collective affine flow on `penroseSubmesh`. -/
lemma penroseFlow_isCollectiveAffine : IsCollectiveAffineFlow penroseFlow :=
  proposition_F penroseFlow penroseFlow_isRegular

/-- `penroseFlow` is not a global affine flow on `penroseSubmesh`. -/
theorem penroseFlow_not_isAffine : ¬ IsAffineFlow penroseFlow := by
  rintro ⟨C, hC⟩
  have heq : penroseVecField =
      Cochain1.restrict (Set.subset_univ penroseSubmesh) (vecFieldOfCone C) := by
    rw [penroseVecField, vecFieldOfRegularFlow_congr hC penroseFlow_isRegular
      (affineFlow_isRegular C penroseSubmesh), vecFieldOfRegularFlow_affineFlow]
  exact penrose_not_exact (heq ▸ vecFieldOfCone_restrict_isExact C penroseSubmesh)

private lemma heightZ_eq_of_closed_dualAdj {M : Submesh} {V : OpenCovering M}
    {A : V.I → TangentCone} (hclosed : IsClosedConeProd V (fun i ↦ restrictCone (A i) (V.S i)))
    {i j : V.I} {t₁ t₂ : FlatTriangle} {v : FlatVertex}
    (ht₁ : t₁ ∈ V.S i) (ht₂ : t₂ ∈ V.S j) (hadj : dualGraph.Adj t₁ t₂)
    (hv₁ : v ∈ t₁.vertexSet) (hv₂ : v ∈ t₂.vertexSet) :
    heightZ (A i) v = heightZ (A j) v := by
  rcases hadj with ⟨hne, e, he1, he2⟩
  rcases V.exists_both_mem hne (V.subset i ht₁) (V.subset j ht₂) he1 he2 with ⟨k, hk1, hk2⟩
  have hc := (isClosedConeProd_iff_eq_on_inter V A).mp hclosed
  exact (hc i k v ⟨t₁, ⟨ht₁, hk1⟩, hv₁⟩).trans (hc k j v ⟨t₂, ⟨hk2, ht₂⟩, hv₂⟩)

private lemma coordSum_surfaceVertex_chain5 {M : Submesh} {V : OpenCovering M}
    {A : V.I → TangentCone} (hclosed : IsClosedConeProd V (fun i ↦ restrictCone (A i) (V.S i)))
    (v : FlatVertex) {i₀ i₄ : V.I} {s₀ s₁ s₂ s₃ s₄ : FlatTriangle}
    (h0 : s₀ ∈ V.S i₀) (h1 : s₁ ∈ M) (h2 : s₂ ∈ M) (h3 : s₃ ∈ M) (h4 : s₄ ∈ V.S i₄)
    (a01 : dualGraph.Adj s₀ s₁) (a12 : dualGraph.Adj s₁ s₂)
    (a23 : dualGraph.Adj s₂ s₃) (a34 : dualGraph.Adj s₃ s₄)
    (v0 : v ∈ s₀.vertexSet) (v1 : v ∈ s₁.vertexSet) (v2 : v ∈ s₂.vertexSet)
    (v3 : v ∈ s₃.vertexSet) (v4 : v ∈ s₄.vertexSet) :
    coordSum (surfaceVertex (A i₀) v) = coordSum (surfaceVertex (A i₄) v) := by
  rcases V.exists_mem h1 with ⟨i₁, hi₁⟩; rcases V.exists_mem h2 with ⟨i₂, hi₂⟩
  rcases V.exists_mem h3 with ⟨i₃, hi₃⟩
  have hh : heightZ (A i₀) v = heightZ (A i₄) v :=
    (((heightZ_eq_of_closed_dualAdj hclosed h0 hi₁ a01 v0 v1).trans
      (heightZ_eq_of_closed_dualAdj hclosed hi₁ hi₂ a12 v1 v2)).trans
      (heightZ_eq_of_closed_dualAdj hclosed hi₂ hi₃ a23 v2 v3)).trans
      (heightZ_eq_of_closed_dualAdj hclosed hi₃ h4 a34 v3 v4)
  apply congrArg coordSum
  change (v.x + heightZ (A i₀) v, v.y + heightZ (A i₀) v, heightZ (A i₀) v) =
    (v.x + heightZ (A i₄) v, v.y + heightZ (A i₄) v, heightZ (A i₄) v)
  rw [hh]

private lemma penroseVecField_eval_eq_cone_diff {V : OpenCovering penroseSubmesh}
    {A : V.I → TangentCone}
    (hreal : ∀ i : V.I, penroseFlow.restrict (V.S i) = affineFlow (A i) (V.S i))
    {i : V.I} {t : FlatTriangle} (ht : t ∈ V.S i)
    (e : OrientedEdge penroseSubmesh) (hte : e.toFlatEdge ∈ t.edges) :
    penroseVecField.eval e =
      coordSum (surfaceVertex (A i) e.v) - coordSum (surfaceVertex (A i) e.u) := by
  let eS : OrientedEdge (V.S i) := ⟨e.u, e.v, e.isEdge, ⟨t, ht, hte⟩⟩
  let eU : OrientedEdge fullMesh := ⟨e.u, e.v, e.isEdge, ⟨t, Set.mem_univ t, hte⟩⟩
  calc penroseVecField.eval e
      = (Cochain1.restrict (V.subset i) penroseVecField).eval eS :=
        (Cochain1.restrict_eval (V.subset i) penroseVecField eS).symm
    _ = (vecFieldOfRegularFlow (penroseFlow.restrict (V.S i))
          (Flow.restrict_isRegular (V.subset i) penroseFlow_isRegular)).eval eS := by
        rw [penroseVecField, vecFieldOfRegularFlow_restrict]
    _ = (vecFieldOfRegularFlow (affineFlow (A i) (V.S i))
          (affineFlow_isRegular (A i) (V.S i))).eval eS := by
        rw [vecFieldOfRegularFlow_congr (hreal i)]
    _ = (Cochain1.restrict (Set.subset_univ (V.S i)) (vecFieldOfCone (A i))).eval eS := by
        rw [vecFieldOfRegularFlow_affineFlow]
    _ = (vecFieldOfCone (A i)).eval eU :=
        Cochain1.restrict_eval (Set.subset_univ (V.S i)) (vecFieldOfCone (A i)) eS
    _ = coordSum (surfaceVertex (A i) e.v) - coordSum (surfaceVertex (A i) e.u) :=
        vecFieldOfCone_eval (A i) eU

/-- **Example Q (No closed tangent-cone realization of the Penrose stairs)**:
for every open covering `V` of `penroseSubmesh` and every family `A : V.I → TangentCone` locally
realizing `penroseFlow`, the restricted-cone product `(A i, V.S i)` is not closed. -/
theorem penrose_no_closed_coneProd (V : OpenCovering penroseSubmesh) (A : V.I → TangentCone)
    (hreal : ∀ i : V.I, penroseFlow.restrict (V.S i) = affineFlow (A i) (V.S i)) :
    ¬ IsClosedConeProd V (fun i ↦ restrictCone (A i) (V.S i)) := by
  intro hclosed
  have hmem : ∀ t : FlatTriangle, t ∈ penroseTrisFinset → t ∈ penroseSubmesh := fun _ h ↦ h
  rcases V.exists_mem (hmem ⟨0, -1, false⟩ (by decide)) with ⟨i₁, hi₁⟩
  rcases V.exists_mem (hmem ⟨1, 0, false⟩ (by decide)) with ⟨i₂, hi₂⟩
  rcases V.exists_mem (hmem ⟨0, 0, false⟩ (by decide)) with ⟨i₃, hi₃⟩
  have he1 := penroseVecField_eval_eq_cone_diff hreal hi₁ penroseEdge1
    ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp [penroseEdge1]))
  have he2 := penroseVecField_eval_eq_cone_diff hreal hi₂ penroseEdge2
    ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp [penroseEdge2]))
  have he3 := penroseVecField_eval_eq_cone_diff hreal hi₃ penroseEdge3
    ((FlatTriangle.mem_edges_mk_iff _).mpr (by simp [penroseEdge3]))
  have hs00 := coordSum_surfaceVertex_chain5 hclosed ⟨0, 0⟩ hi₁
    (hmem ⟨-1, -1, true⟩ (by decide)) (hmem ⟨-1, -1, false⟩ (by decide))
    (hmem ⟨-1, 0, true⟩ (by decide)) hi₃ (dualAdj_up_right (-1) (-1)).symm
    (dualAdj_same_cell (-1) (-1)).symm (dualAdj_down_up (-1) (-1)) (dualAdj_up_right (-1) 0)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have hs10 := coordSum_surfaceVertex_chain5 hclosed ⟨1, 0⟩ hi₁
    (hmem ⟨0, -1, true⟩ (by decide)) (hmem ⟨1, -1, false⟩ (by decide))
    (hmem ⟨1, 0, true⟩ (by decide)) hi₂ (dualAdj_same_cell 0 (-1)) (dualAdj_up_right 0 (-1))
    (dualAdj_down_up 1 (-1)) (dualAdj_same_cell 1 0).symm
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have hs11 := coordSum_surfaceVertex_chain5 hclosed ⟨1, 1⟩ hi₂
    (hmem ⟨1, 1, true⟩ (by decide)) (hmem ⟨1, 1, false⟩ (by decide))
    (hmem ⟨0, 1, true⟩ (by decide)) hi₃ (dualAdj_down_up 1 0) (dualAdj_same_cell 1 1).symm
    (dualAdj_up_right 0 1).symm (dualAdj_down_up 0 0).symm
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have hmono := penrose_monodromy
  change penroseVecField.eval penroseEdge1 +
    (penroseVecField.eval penroseEdge2 + (penroseVecField.eval penroseEdge3 + 0)) = -6 at hmono
  change _ = coordSum (surfaceVertex (A i₁) ⟨1, 0⟩) - coordSum (surfaceVertex (A i₁) ⟨0, 0⟩) at he1
  change _ = coordSum (surfaceVertex (A i₂) ⟨1, 1⟩) - coordSum (surfaceVertex (A i₂) ⟨1, 0⟩) at he2
  change _ = coordSum (surfaceVertex (A i₃) ⟨0, 0⟩) - coordSum (surfaceVertex (A i₃) ⟨1, 1⟩) at he3
  omega

end Papers.arxiv_2608_29086
