module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 3-torus: a return-map and odometer view", arXiv:2603.24708,
   https://arxiv.org/abs/2603.24708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24708.OddCase
public import Papers.arxiv_2603_24708.M4Witness
public import Papers.arxiv_2603_24708.RouteEFormulas
public import Papers.arxiv_2603_24708.RouteESplice
public import Papers.arxiv_2603_24708.RouteEColor2

/-!
# Route E Even-Case Completion and Main Theorem for All $m \ge 3$

This module completes the formalization of SangHyun Park's paper *"Hamilton decompositions of the
directed 3-torus: a return-map and odometer view"* (`arXiv:2603.24708`), in Lean under standard
Lean axioms:

1. **Unified defect-set splice normal form**: packages the Color-2 `SpliceDecomposition` witness
   `routeET2_splice`, the flattened cyclic-order directed-cycle bridges
   `SpliceDecomposition.isDirectedCycle_cycle2` and `SpliceDecomposition.isDirectedCycle_cycle4`,
   and the unified splice-normal-form theorem `routeE_splice_normal_form` across all colors and
   congruence classes for even $m \ge 6$.
2. **Return-map single-cycle corollaries for `routeEDir m`**: transfers the closed-form single-cycle
   theorems for $R_2$, $R_1$ (Case I and Case II), and $R_0$ (Case I and Case II) directly to the
   actual $m$-step layer-zero return maps `returnMap ((routeEDir m).colorMap c) ...`.
3. **Route E even-case theorem ($m \ge 6$ even)**: deduces validity `(routeEDir m).IsColoring` from
   return-map bijectivity, constructs `routeEColoring`, lifts single-cyclicity from $P_0$ to the
   full vertex set $V = (\mathbb{Z}_m)^3$, and proves `routeE_even_main`.
4. **Main theorem for all $m \ge 3$**: combines the odd five-swap affine odometer construction, the
   finite witness at $m = 4$, and the even Route E construction for $m \ge 6$ to establish
   `main_all : HasDirectedHamiltonDecomp (d3Torus m)`, together with canonical transports to the
   Cayley digraph and Cartesian products of directed cycles, plus concrete intended-domain
   instantiations across all proof regimes ($m = 3, 4, 6, 8, 10, 16$).

## Main declarations

- `Papers.arxiv_2603_24708.routeET2_splice`
- `Papers.arxiv_2603_24708.SpliceDecomposition.isDirectedCycle_cycle2`
- `Papers.arxiv_2603_24708.SpliceDecomposition.isDirectedCycle_cycle4`
- `Papers.arxiv_2603_24708.routeE_splice_normal_form`
- `Papers.arxiv_2603_24708.routeEDir_returnMap_two_isSingleCycle`
- `Papers.arxiv_2603_24708.routeEDir_returnMap_one_isSingleCycle_caseI`
- `Papers.arxiv_2603_24708.routeEDir_returnMap_one_isSingleCycle_caseII`
- `Papers.arxiv_2603_24708.routeEDir_returnMap_one_isSingleCycle`
- `Papers.arxiv_2603_24708.routeEDir_returnMap_zero_isSingleCycle_caseI`
- `Papers.arxiv_2603_24708.routeEDir_returnMap_zero_isSingleCycle_caseII`
- `Papers.arxiv_2603_24708.routeEDir_returnMap_zero_isSingleCycle`
- `Papers.arxiv_2603_24708.routeEDir_returnMap_isSingleCycle`
- `Papers.arxiv_2603_24708.routeEDir_isColoring`
- `Papers.arxiv_2603_24708.routeEColoring`
- `Papers.arxiv_2603_24708.routeEColoring_isHamilton`
- `Papers.arxiv_2603_24708.routeEColoring_isHamiltonDecomp`
- `Papers.arxiv_2603_24708.routeEDir_colorMap_isSingleCycle`
- `Papers.arxiv_2603_24708.routeE_even_hasDirectedHamiltonDecomp`
- `Papers.arxiv_2603_24708.routeE_even_main`
- `Papers.arxiv_2603_24708.Coloring.toDirectionAssignment`
- `Papers.arxiv_2603_24708.exists_hamiltonDecomp_coloring`
- `Papers.arxiv_2603_24708.exists_hamiltonDecomp_directionAssignment`
- `Papers.arxiv_2603_24708.main_all`
- `Papers.arxiv_2603_24708.main_all_cayley`
- `Papers.arxiv_2603_24708.main_all_piCartesianSum`
- `Papers.arxiv_2603_24708.main_all_cartesianSum`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Section 1 and Section 6:
    `exists_hamiltonDecomp_coloring`, `exists_hamiltonDecomp_directionAssignment`, `main_all`,
    `main_all_cayley`, `main_all_piCartesianSum`, `main_all_cartesianSum`.
  - Section 4:
    `routeEDir_returnMap_two_isSingleCycle`, `routeEDir_isColoring`, `routeEColoring`,
    `routeEColoring_isHamilton`, `routeEColoring_isHamiltonDecomp`,
    `routeEDir_colorMap_isSingleCycle`, `routeE_even_hasDirectedHamiltonDecomp`, `routeE_even_main`.
  - Appendix C.5:
    `routeET2_splice`, `SpliceDecomposition.isDirectedCycle_cycle2`,
    `SpliceDecomposition.isDirectedCycle_cycle4`, `routeE_splice_normal_form`,
    `routeEDir_returnMap_one_isSingleCycle_caseI`, `routeEDir_returnMap_one_isSingleCycle_caseII`,
    `routeEDir_returnMap_one_isSingleCycle`, `routeEDir_returnMap_zero_isSingleCycle_caseI`,
    `routeEDir_returnMap_zero_isSingleCycle_caseII`, `routeEDir_returnMap_zero_isSingleCycle`,
    `routeEDir_returnMap_isSingleCycle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_24708

/-! ### 1. Color-2 Splice Decomposition and Unified Splice Normal Form -/

section SpliceNormalForm

/-- For `3 ≤ m`, the Color-2 lane first-return map `routeET2 m` admits a two-block splice
decomposition `SpliceDecomposition (spliceBlocks2 m) (routeET2 m) cycle2` with blocks `[0, 1]` and
`[m - 1, m - 2, ..., 2]`. -/
theorem routeET2_splice {m : ℕ} (hm : 3 ≤ m) :
    SpliceDecomposition (spliceBlocks2 m) (routeET2 m) cycle2 :=
  ⟨spliceBlocks2_ne_nil hm, spliceBlocks2_nodup hm, spliceBlocks2_disjoint hm,
    spliceBlocks2_cover hm, spliceBlocks2_step hm, spliceBlocks2_jump hm⟩

/-- Under `SpliceDecomposition F T cycle2`, the flattened two-block list
`(([0, 1] : List (Fin 2)).map F).flatten` (`F 0 ++ F 1`) is a directed cycle of `T`. -/
theorem SpliceDecomposition.isDirectedCycle_cycle2 {X : Type*} {F : Fin 2 → List X} {T : X → X}
    (h : SpliceDecomposition F T cycle2) :
    (⟨fun x y ↦ y = T x⟩ : Digraph X).IsDirectedCycle
      ((([0, 1] : List (Fin 2)).map F).flatten) := by
  have hC : (⟨fun j₁ j₂ ↦ j₂ = cycle2 j₁⟩ : Digraph (Fin 2)).IsDirectedCycle [0, 1] :=
    ⟨by decide, by decide, List.isChain_cons_cons.mpr ⟨by simp, List.isChain_singleton 1⟩, by simp⟩
  exact spliceGraph_cycle_blocks h.ne_nil h.nodup h.pairwise_disjoint h.step h.jump hC

/-- Under `SpliceDecomposition F T cycle4`, the flattened four-block list
`(([0, 1, 2, 3] : List (Fin 4)).map F).flatten` (`F 0 ++ F 1 ++ F 2 ++ F 3`) is a directed cycle
of `T`. -/
theorem SpliceDecomposition.isDirectedCycle_cycle4 {X : Type*} {F : Fin 4 → List X} {T : X → X}
    (h : SpliceDecomposition F T cycle4) :
    (⟨fun x y ↦ y = T x⟩ : Digraph X).IsDirectedCycle
      ((([0, 1, 2, 3] : List (Fin 4)).map F).flatten) := by
  have hC : (⟨fun j₁ j₂ ↦ j₂ = cycle4 j₁⟩ : Digraph (Fin 4)).IsDirectedCycle [0, 1, 2, 3] :=
    ⟨by decide, by decide, List.isChain_cons_cons.mpr ⟨by simp, List.isChain_cons_cons.mpr
      ⟨by simp, List.isChain_cons_cons.mpr ⟨by simp, List.isChain_singleton 3⟩⟩⟩, by simp⟩
  exact spliceGraph_cycle_blocks h.ne_nil h.nodup h.pairwise_disjoint h.step h.jump hC

/-- Unified defect-set splice normal form for all Route E induced lane first-return maps when
`6 ≤ m` and `Even m`: in every color and congruence regime, the lane map decomposes into ordered
arithmetic family-blocks spliced by a single-cycle permutation (`cycle2`, `cycle3`, or `cycle4`),
and is therefore a single `m`-cycle on `ZMod m`. -/
theorem routeE_splice_normal_form {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    (SpliceDecomposition (spliceBlocks2 m) (routeET2 m) cycle2 ∧
      IsSingleCycle (routeET2 m)) ∧
    ((m % 6 = 2 →
        SpliceDecomposition (spliceBlocksT1Mod2 m) (routeET1CaseI m) cycle3 ∧
          IsSingleCycle (routeET1CaseI m)) ∧
      (m % 6 = 0 →
        SpliceDecomposition (spliceBlocksT1Mod0 m) (routeET1CaseI m) cycle3 ∧
          IsSingleCycle (routeET1CaseI m)) ∧
      (m % 6 = 4 →
        SpliceDecomposition (spliceBlocksT1CaseII m) (routeET1CaseII m) cycle3 ∧
          IsSingleCycle (routeET1CaseII m))) ∧
    ((m % 6 ≠ 4 →
        SpliceDecomposition (spliceBlocksT0CaseI m) (routeET0CaseI m) cycle4 ∧
          IsSingleCycle (routeET0CaseI m)) ∧
      (m % 12 = 10 →
        SpliceDecomposition (spliceBlocksT0Mod10 m) (routeET0CaseII m) cycle4 ∧
          IsSingleCycle (routeET0CaseII m)) ∧
      (m % 12 = 4 →
        SpliceDecomposition (spliceBlocksT0Mod4 m) (routeET0CaseII m) cycle4 ∧
          IsSingleCycle (routeET0CaseII m))) :=
  ⟨⟨routeET2_splice (by omega), routeET2_isSingleCycle (by omega)⟩,
    ⟨fun hmod ↦ ⟨routeET1CaseI_splice_mod2 hm hmod, routeET1CaseI_isSingleCycle_mod2 hm hmod⟩,
      fun hmod ↦ ⟨routeET1CaseI_splice_mod0 hm hmod, routeET1CaseI_isSingleCycle_mod0 hm hmod⟩,
      fun hmod ↦ ⟨routeET1CaseII_splice hm hmod, routeET1CaseII_isSingleCycle hm hmod⟩⟩,
    ⟨fun _ ↦ ⟨routeET0CaseI_splice hm heven, routeET0CaseI_isSingleCycle hm heven⟩,
      fun hmod ↦
        ⟨routeET0CaseII_splice_mod10 hm hmod, routeET0CaseII_isSingleCycle_mod10 hm hmod⟩,
      fun hmod ↦
        ⟨routeET0CaseII_splice_mod4 hm hmod, routeET0CaseII_isSingleCycle_mod4 hm hmod⟩⟩⟩

end SpliceNormalForm

/-! ### 2. Return-Map Single-Cycle Corollaries on `routeEDir m` -/

section ReturnMapSingleCycle

/-- For every even `m ≥ 6`, the Color-2 layer-zero return map of `routeEDir m` is a single
`m²`-cycle on `ZMod m × ZMod m`. -/
theorem routeEDir_returnMap_two_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    IsSingleCycle (returnMap ((routeEDir m).colorMap 2) (layerS_colorMap (routeEDir m) 2)) := by
  rw [routeEDir_returnMap_two hm]
  exact routeER2Formula_isSingleCycle hm heven

/-- For every even `m ≥ 6` with `m % 6 ≠ 4` (Case I, `m ≡ 0, 2 (mod 6)`), the Color-1 layer-zero
return map of `routeEDir m` is a single `m²`-cycle on `ZMod m × ZMod m`. -/
theorem routeEDir_returnMap_one_isSingleCycle_caseI {m : ℕ} (hm : 6 ≤ m) (heven : Even m)
    (hmod : m % 6 ≠ 4) :
    IsSingleCycle (returnMap ((routeEDir m).colorMap 1) (layerS_colorMap (routeEDir m) 1)) := by
  rw [routeEDir_returnMap_one_caseI hm hmod]
  exact routeER1CaseI_isSingleCycle hm heven hmod

/-- For every `m ≥ 6` with `m % 6 = 4` (Case II), the Color-1 layer-zero return map of
`routeEDir m` is a single `m²`-cycle on `ZMod m × ZMod m`. -/
theorem routeEDir_returnMap_one_isSingleCycle_caseII {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    IsSingleCycle (returnMap ((routeEDir m).colorMap 1) (layerS_colorMap (routeEDir m) 1)) := by
  rw [routeEDir_returnMap_one_caseII hm hmod]
  exact routeER1CaseII_isSingleCycle hm hmod

/-- For every even `m ≥ 6`, the Color-1 layer-zero return map of `routeEDir m` is a single
`m²`-cycle on `ZMod m × ZMod m`. -/
theorem routeEDir_returnMap_one_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    IsSingleCycle (returnMap ((routeEDir m).colorMap 1) (layerS_colorMap (routeEDir m) 1)) := by
  by_cases hmod : m % 6 = 4
  · exact routeEDir_returnMap_one_isSingleCycle_caseII hm hmod
  · exact routeEDir_returnMap_one_isSingleCycle_caseI hm heven hmod

/-- For every even `m ≥ 6` with `m % 6 ≠ 4` (Case I, `m ≡ 0, 2 (mod 6)`), the Color-0 layer-zero
return map of `routeEDir m` is a single `m²`-cycle on `ZMod m × ZMod m`. -/
theorem routeEDir_returnMap_zero_isSingleCycle_caseI {m : ℕ} (hm : 6 ≤ m) (heven : Even m)
    (hmod : m % 6 ≠ 4) :
    IsSingleCycle (returnMap ((routeEDir m).colorMap 0) (layerS_colorMap (routeEDir m) 0)) := by
  rw [routeEDir_returnMap_zero_caseI hm hmod]
  exact routeER0CaseI_isSingleCycle hm heven

/-- For every `m ≥ 6` with `m % 6 = 4` (Case II), the Color-0 layer-zero return map of
`routeEDir m` is a single `m²`-cycle on `ZMod m × ZMod m`. -/
theorem routeEDir_returnMap_zero_isSingleCycle_caseII {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    IsSingleCycle (returnMap ((routeEDir m).colorMap 0) (layerS_colorMap (routeEDir m) 0)) := by
  rw [routeEDir_returnMap_zero_caseII hm hmod]
  exact routeER0CaseII_isSingleCycle hm hmod

/-- For every even `m ≥ 6`, the Color-0 layer-zero return map of `routeEDir m` is a single
`m²`-cycle on `ZMod m × ZMod m`. -/
theorem routeEDir_returnMap_zero_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    IsSingleCycle (returnMap ((routeEDir m).colorMap 0) (layerS_colorMap (routeEDir m) 0)) := by
  by_cases hmod : m % 6 = 4
  · exact routeEDir_returnMap_zero_isSingleCycle_caseII hm hmod
  · exact routeEDir_returnMap_zero_isSingleCycle_caseI hm heven hmod

/-- For every even `m ≥ 6` and every color `c : Fin 3`, the layer-zero return map of `routeEDir m`
is a single `m²`-cycle on `ZMod m × ZMod m`. -/
theorem routeEDir_returnMap_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) (c : Fin 3) :
    IsSingleCycle (returnMap ((routeEDir m).colorMap c) (layerS_colorMap (routeEDir m) c)) := by
  fin_cases c
  · exact routeEDir_returnMap_zero_isSingleCycle hm heven
  · exact routeEDir_returnMap_one_isSingleCycle hm heven
  · exact routeEDir_returnMap_two_isSingleCycle hm heven

end ReturnMapSingleCycle

/-! ### 3. Route E Theorem for Even `m ≥ 6` -/

section RouteEEvenMain

/-- For every even `m ≥ 6`, the Route E direction assignment `routeEDir m` defines a valid coloring
of `d3Torus m`, proved by lifting return-map bijectivity from `P₀` to `Vertex m`. -/
theorem routeEDir_isColoring {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    (routeEDir m).IsColoring :=
  DirectionAssignment.isColoring_of_returnMap_bijective (by omega) (routeEDir m)
    (fun c ↦ (routeEDir_returnMap_isSingleCycle hm heven c).bijective)

/-- The arc-coloring of `d3Torus m` induced by the Route E direction assignment `routeEDir m` for
even `m ≥ 6`. -/
noncomputable def routeEColoring {m : ℕ} (hm : 6 ≤ m) (heven : Even m) : Coloring m :=
  (routeEDir m).toColoring (routeEDir_isColoring hm heven)

/-- Definitional unfolding of `routeEColoring`. -/
lemma routeEColoring_def {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    routeEColoring hm heven = (routeEDir m).toColoring (routeEDir_isColoring hm heven) := by rfl

/-- Evaluating `(routeEColoring hm heven).perm c v` yields `(routeEDir m).colorMap c v`. -/
@[simp, grind =] theorem routeEColoring_perm {m : ℕ} (hm : 6 ≤ m) (heven : Even m) (c : Fin 3)
    (v : Vertex m) :
    (routeEColoring hm heven).perm c v = (routeEDir m).colorMap c v := by
  rw [routeEColoring_def, DirectionAssignment.toColoring_perm]

private lemma routeEColoring_returnMap_eq {m : ℕ} (hm : 6 ≤ m) (heven : Even m) (c : Fin 3) :
    returnMap ((routeEColoring hm heven).perm c)
      (layerS_coloring_perm (routeEColoring hm heven) c) =
      returnMap ((routeEDir m).colorMap c) (layerS_colorMap (routeEDir m) c) := by
  ext z : 1
  have hfun : ((routeEColoring hm heven).perm c : Vertex m → Vertex m) =
      (routeEDir m).colorMap c :=
    funext (routeEColoring_perm hm heven c)
  simp only [returnMap_eq, hfun]

/-- For every even `m ≥ 6` and every color `c : Fin 3`, color `c` of `routeEColoring hm heven` is a
single Hamilton cycle on `Vertex m`, lifted from single-cyclicity of the `m`-step return map on
`P₀`. -/
theorem routeEColoring_isHamilton {m : ℕ} (hm : 6 ≤ m) (heven : Even m) (c : Fin 3) :
    (routeEColoring hm heven).IsHamilton c := by
  have : NeZero m := ⟨by omega⟩
  rw [returnMap_isSingleCycle_iff, routeEColoring_returnMap_eq hm heven c]
  exact routeEDir_returnMap_isSingleCycle hm heven c

/-- For every even `m ≥ 6`, `routeEColoring hm heven` forms a Hamilton decomposition of
`d3Torus m`. -/
theorem routeEColoring_isHamiltonDecomp {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    (routeEColoring hm heven).IsHamiltonDecomp :=
  routeEColoring_isHamilton hm heven

/-- For every even `m ≥ 6` and every color `c : Fin 3`, the global color map
`(routeEDir m).colorMap c` is a single `m³`-cycle on `Vertex m`. -/
theorem routeEDir_colorMap_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) (c : Fin 3) :
    IsSingleCycle ((routeEDir m).colorMap c) := by
  have hfun : ((routeEColoring hm heven).perm c : Vertex m → Vertex m) =
      (routeEDir m).colorMap c :=
    funext (routeEColoring_perm hm heven c)
  rw [← hfun]
  exact routeEColoring_isHamilton hm heven c

/-- For every even `m ≥ 6`, the directed 3-torus `d3Torus m` admits a decomposition into three
directed Hamilton cycles via Route E. -/
theorem routeE_even_hasDirectedHamiltonDecomp {m : ℕ} [NeZero m] (hm : 6 ≤ m) (heven : Even m) :
    HasDirectedHamiltonDecomp (d3Torus m) :=
  (routeEColoring hm heven).hasDirectedHamiltonDecomp (by omega)
    (routeEColoring_isHamiltonDecomp hm heven)

/-- Combined Route E theorem for even `m ≥ 6`: `routeEDir m` is a valid coloring of `d3Torus m`,
each of its three color maps is a single cycle on `Vertex m`, and `d3Torus m` admits a directed
Hamilton decomposition. -/
theorem routeE_even_main {m : ℕ} [NeZero m] (hm : 6 ≤ m) (heven : Even m) :
    (routeEDir m).IsColoring ∧
      (∀ c : Fin 3, IsSingleCycle ((routeEDir m).colorMap c)) ∧
      HasDirectedHamiltonDecomp (d3Torus m) :=
  ⟨routeEDir_isColoring hm heven, routeEDir_colorMap_isSingleCycle hm heven,
    routeE_even_hasDirectedHamiltonDecomp hm heven⟩

end RouteEEvenMain

/-! ### 4. Completion for All `m ≥ 3` -/

section MainCompletion

private lemma coloringRawDir_bumpDir {m : ℕ} (C : Coloring m) (c : Fin 3) (v : Vertex m) :
    bumpDir (if C.perm c v = bumpI v then (0 : Fin 3)
      else if C.perm c v = bumpJ v then 1 else 2) v = C.perm c v := by
  have hmem : C.perm c v = bumpI v ∨ C.perm c v = bumpJ v ∨ C.perm c v = bumpK v := by
    have hr : C.perm c v ∈ ({bumpI v, bumpJ v, bumpK v} : Set (Vertex m)) := by
      rw [← C.range_eq v]
      exact ⟨c, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hr
  by_cases hI : C.perm c v = bumpI v
  · rw [ite_eq_left hI, bumpDir_zero, hI]
  · by_cases hJ : C.perm c v = bumpJ v
    · rw [ite_eq_right hI, ite_eq_left hJ, bumpDir_one, hJ]
    · rcases hmem with h | h | h
      · exact absurd h hI
      · exact absurd h hJ
      · rw [ite_eq_right hI, ite_eq_right hJ, bumpDir_two, h]

private lemma coloringRawDir_isDirectionAssignment {m : ℕ} (hm : 2 ≤ m) (C : Coloring m) :
    IsDirectionAssignment (fun c v ↦
      if C.perm c v = bumpI v then (0 : Fin 3)
      else if C.perm c v = bumpJ v then 1 else 2) := by
  intro v
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun c₁ c₂ hEq ↦ ?_, rfl⟩
  by_contra hne
  have hbump := congrArg (fun d ↦ bumpDir d v) hEq
  rw [coloringRawDir_bumpDir C c₁ v, coloringRawDir_bumpDir C c₂ v] at hbump
  exact C.perm_ne_of_ne hm hne v hbump

/-- Extract the unique `DirectionAssignment m` inducing a coloring `C : Coloring m` when `2 ≤ m`.
Since `{bumpI v, bumpJ v, bumpK v}` are distinct at every vertex `v` for `2 ≤ m`, each permutation
value `C.perm c v` determines a unique coordinate direction in `Fin 3`. -/
def Coloring.toDirectionAssignment {m : ℕ} (hm : 2 ≤ m) (C : Coloring m) : DirectionAssignment m :=
  DirectionAssignment.mk
    (fun c v ↦
      if C.perm c v = bumpI v then 0
      else if C.perm c v = bumpJ v then 1 else 2)
    (coloringRawDir_isDirectionAssignment hm C)

/-- Definitional unfolding of `(C.toDirectionAssignment hm).dir`. -/
lemma Coloring.toDirectionAssignment_def {m : ℕ} (hm : 2 ≤ m) (C : Coloring m) :
    (C.toDirectionAssignment hm).dir = fun c v ↦
      if C.perm c v = bumpI v then 0
      else if C.perm c v = bumpJ v then 1 else 2 := by
  ext c v
  rw [Coloring.toDirectionAssignment, DirectionAssignment.dir_mk]

/-- Evaluating `(C.toDirectionAssignment hm).dir c v` returns the coordinate direction stepped by
`C.perm c` at `v`. -/
theorem Coloring.toDirectionAssignment_dir {m : ℕ} (hm : 2 ≤ m) (C : Coloring m) (c : Fin 3)
    (v : Vertex m) :
    (C.toDirectionAssignment hm).dir c v =
      if C.perm c v = bumpI v then 0
      else if C.perm c v = bumpJ v then 1 else 2 :=
  congrFun₂ (C.toDirectionAssignment_def hm) c v

/-- For `2 ≤ m`, the color map of `C.toDirectionAssignment hm` coincides with `C.perm c`. -/
@[simp, grind =] theorem Coloring.toDirectionAssignment_colorMap {m : ℕ} (hm : 2 ≤ m)
    (C : Coloring m) (c : Fin 3) (v : Vertex m) :
    (C.toDirectionAssignment hm).colorMap c v = C.perm c v :=
  coloringRawDir_bumpDir C c v

/-- For `2 ≤ m`, the direction assignment `C.toDirectionAssignment hm` extracted from any coloring
`C` is a valid coloring. -/
theorem Coloring.toDirectionAssignment_isColoring {m : ℕ} (hm : 2 ≤ m) (C : Coloring m) :
    (C.toDirectionAssignment hm).IsColoring := by
  intro c
  have hfun : (C.toDirectionAssignment hm).colorMap c = C.perm c :=
    funext (C.toDirectionAssignment_colorMap hm c)
  rw [hfun]
  exact (C.perm c).bijective

/-- For every integer `m ≥ 3`, there exists an arc-coloring `C : Coloring m` whose three color
permutations are all single cycles on `Vertex m`. -/
theorem exists_hamiltonDecomp_coloring (m : ℕ) (hm : 3 ≤ m) :
    ∃ C : Coloring m, C.IsHamiltonDecomp := by
  rcases Nat.even_or_odd m with heven | hodd
  · by_cases hm4 : m = 4
    · subst hm4
      exact ⟨m4Coloring, m4Coloring_isHamiltonDecomp⟩
    · have hm6 : 6 ≤ m := by obtain ⟨k, rfl⟩ := heven; omega
      exact ⟨routeEColoring hm6 heven, routeEColoring_isHamiltonDecomp hm6 heven⟩
  · exact ⟨fiveSwapColoring m, fiveSwapColoring_isHamiltonDecomp m hm hodd⟩

/-- For every integer `m ≥ 3`, there exists a valid direction assignment `δ : DirectionAssignment m`
whose three induced color maps `δ.colorMap c` are all single cycles on `Vertex m`. -/
theorem exists_hamiltonDecomp_directionAssignment (m : ℕ) (hm : 3 ≤ m) :
    ∃ δ : DirectionAssignment m, δ.IsColoring ∧ ∀ c : Fin 3, IsSingleCycle (δ.colorMap c) := by
  rcases Nat.even_or_odd m with heven | hodd
  · by_cases hm4 : m = 4
    · subst hm4
      exact ⟨m4Dir, m4Dir_isColoring, m4Dir_colorMap_isSingleCycle⟩
    · have hm6 : 6 ≤ m := by obtain ⟨k, rfl⟩ := heven; omega
      exact ⟨routeEDir m, routeEDir_isColoring hm6 heven,
        routeEDir_colorMap_isSingleCycle hm6 heven⟩
  · refine ⟨(fiveSwapColoring m).toDirectionAssignment (by omega),
      (fiveSwapColoring m).toDirectionAssignment_isColoring (by omega), fun c ↦ ?_⟩
    have hfun : ((fiveSwapColoring m).toDirectionAssignment (by omega)).colorMap c =
        (fiveSwapColoring m).perm c :=
      funext ((fiveSwapColoring m).toDirectionAssignment_colorMap (by omega) c)
    rw [hfun]
    exact fiveSwapColoring_isHamiltonDecomp m hm hodd c

/-- For every integer `m ≥ 3`, the arc set of the directed 3-torus `d3Torus m` decomposes into
three pairwise arc-disjoint directed Hamilton cycles. -/
theorem main_all (m : ℕ) [NeZero m] (hm : 3 ≤ m) : HasDirectedHamiltonDecomp (d3Torus m) := by
  rcases Nat.even_or_odd m with heven | hodd
  · by_cases hm4 : m = 4
    · subst hm4
      convert m4_main
    · have hm6 : 6 ≤ m := by obtain ⟨k, rfl⟩ := heven; omega
      exact routeE_even_hasDirectedHamiltonDecomp hm6 heven
  · exact odd_hasDirectedHamiltonDecomp m hm hodd

/-- For every integer `m ≥ 3`, the Cayley digraph realization `d3TorusCayley m` of the directed
3-torus decomposes into three pairwise arc-disjoint directed Hamilton cycles. -/
theorem main_all_cayley (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    HasDirectedHamiltonDecomp (d3TorusCayley m) :=
  (HasDirectedHamiltonDecomp.iso_iff (d3TorusCayleyIso m)).mp (main_all m hm)

/-- For every integer `m ≥ 3`, the 3-fold indexed Cartesian sum
`Digraph.piCartesianSum (fun _ : Fin 3 ↦ Digraph.directedCycle m)` of directed `m`-cycles
decomposes into three pairwise arc-disjoint directed Hamilton cycles. -/
theorem main_all_piCartesianSum (m : ℕ) (hm : 3 ≤ m) :
    HasDirectedHamiltonDecomp
      (Digraph.piCartesianSum (fun _ : Fin 3 ↦ Digraph.directedCycle m)) := by
  have : NeZero m := ⟨by omega⟩
  exact (HasDirectedHamiltonDecomp.iso_iff (d3TorusCartesianIso m (by omega))).mp (main_all m hm)

/-- For every integer `m ≥ 3`, the iterated Cartesian sum
`(Digraph.directedCycle m).cartesianSum ((Digraph.directedCycle m).cartesianSum ...)` of three
directed `m`-cycles decomposes into three pairwise arc-disjoint directed Hamilton cycles. -/
theorem main_all_cartesianSum (m : ℕ) (hm : 3 ≤ m) :
    HasDirectedHamiltonDecomp
      ((Digraph.directedCycle m).cartesianSum
        ((Digraph.directedCycle m).cartesianSum (Digraph.directedCycle m))) := by
  have : NeZero m := ⟨by omega⟩
  exact (HasDirectedHamiltonDecomp.iso_iff (d3TorusCartesianSumIso m (by omega))).mp
    (main_all m hm)

/-- Concrete non-vacuity instantiation of `main_all` in the odd affine-odometer regime
(`m = 3`). -/
theorem d3Torus_hasDirectedHamiltonDecomp_three : HasDirectedHamiltonDecomp (d3Torus 3) :=
  main_all 3 (by decide)

/-- Concrete non-vacuity instantiation of `main_all` in the finite-witness regime (`m = 4`). -/
theorem d3Torus_hasDirectedHamiltonDecomp_four : HasDirectedHamiltonDecomp (d3Torus 4) :=
  main_all 4 (by decide)

/-- Concrete non-vacuity instantiation of `main_all` in the Route E Case I `m ≡ 0 (mod 6)` regime
(`m = 6`). -/
theorem d3Torus_hasDirectedHamiltonDecomp_six : HasDirectedHamiltonDecomp (d3Torus 6) :=
  main_all 6 (by decide)

/-- Concrete non-vacuity instantiation of `main_all` in the Route E Case I `m ≡ 2 (mod 6)` regime
(`m = 8`). -/
theorem d3Torus_hasDirectedHamiltonDecomp_eight : HasDirectedHamiltonDecomp (d3Torus 8) :=
  main_all 8 (by decide)

/-- Concrete non-vacuity instantiation of `main_all` in the Route E Case II `m ≡ 10 (mod 12)`
regime (`m = 10`). -/
theorem d3Torus_hasDirectedHamiltonDecomp_ten : HasDirectedHamiltonDecomp (d3Torus 10) :=
  main_all 10 (by decide)

/-- Concrete non-vacuity instantiation of `main_all` in the Route E Case II `m ≡ 4 (mod 12)`
regime (`m = 16`). -/
theorem d3Torus_hasDirectedHamiltonDecomp_sixteen : HasDirectedHamiltonDecomp (d3Torus 16) :=
  main_all 16 (by decide)

end MainCompletion

end Papers.arxiv_2603_24708
