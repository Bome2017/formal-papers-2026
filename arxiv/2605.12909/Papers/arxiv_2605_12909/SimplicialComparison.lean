module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vuong Bui, Hamid Reza Daneshpajouh, Roman
   Karasev, "The mapping index through the lens of the cross-index", arXiv:2605.12909,
   https://arxiv.org/abs/2605.12909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2605_12909.Defs
public import Papers.arxiv_2605_12909.HeightCompactness
public import Papers.arxiv_2605_12909.PosetJoin
public import Papers.arxiv_2605_12909.UnionDichotomy

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Realization

/-!
# Simplicial Approximation, Chromatic Gap, and Cross-Index Comparison (`arXiv:2605.12909`)

This module formalizes the barycentric-subdivision stabilization theory, the Schwarz topological
union bound, the graph-product chromatic gap between `sind` and `xind`, and the partition and
union comparison bounds between `xind` and `sind` from Sections 2.1, 3.2, and 4 of Vuong Bui,
Hamid Reza Daneshpajouh, and Roman Karasev, *"The mapping index through the lens of the
cross-index"* (`arXiv:2605.12909`), all proved under standard Lean axioms.

## Main declarations

* `IteratedFace`, `iteratedBarycentricSubdivision`,
  `iteratedBarycentricSubdivisionEquivariantHomeomorph`, `topInd_iteratedBarycentricSubdivision`,
  `barycentricIndexSeq`, `antitone_barycentricIndexSeq`, `topInd_le_barycentricIndexSeq`:
  `r`-fold barycentric subdivision of a `G`-simplicial complex and monotonicity of the alternating
  simplicial/cross-index sequence.
* `exists_barycentricSubdivision_xind_face_eq_topInd`,
  `exists_barycentricSubdivision_xind_eq_topInd`, `exists_barycentricIndexSeq_eq_topInd`:
  barycentric mesh shrinking and Lebesgue-number stabilization to `topInd`.
* `topInd_sup_le_of_finite`, `topInd_sup_le`: Schwarz union inequality for finite and arbitrary
  `G`-simplicial complexes deduced from the combinatorial face-poset union and cover bounds.
* `graphProductComplex`, `dimension_graphProductComplex_le_one`,
  `sind_graphProductComplex_le_iff_colorable`,
  `sind_graphProductComplex_add_one_eq_chromaticNumber`,
  `sind_graphProductComplex_completeGraph`, `xind_face_graphProductComplex_le_one`,
  `topInd_graphProductComplex_le_one`, `exists_free_complex_sind_eq_and_xind_face_le_one`,
  `exists_free_complex_sind_eq_and_dimension_le_one`:
  graph-product construction witnessing arbitrarily large gaps between `sind` and both `xind`
  and `dimension`.
* `sind_orderComplex_le_natCast_iff_partition`, `sind_orderComplex_eq_natCast_iff_partition`,
  `xind_eq_sind_of_card_eq_two`, `xind_eq_sind_zmod_two`, `xind_le_two_mul_sind`,
  `nat_ceil_half_xind_le_sind`: partition characterization of `sind (orderComplex P)` and exact
  group-order dichotomy comparing `xind G P` with `sind G (orderComplex P)`.

## Source correspondence

* `stabilmain.tex` §2.1 Prop 2.2 (`pro:Approximation`, lines 266–271) & §4 Eq. (4.1)
  (`equation:face-poset-barycentric`, lines 1184–1189):
  `barycentricIndexSeq`, `antitone_barycentricIndexSeq`,
  `exists_barycentricSubdivision_xind_face_eq_topInd`,
  `exists_barycentricSubdivision_xind_eq_topInd`, `exists_barycentricIndexSeq_eq_topInd`.
* `stabilmain.tex` §3.2 Cor 3.11 (lines 806–818): `topInd_sup_le_of_finite`, `topInd_sup_le`.
* `stabilmain.tex` §2.1 Prop 2.3 (`proposition:chromatic`, lines 284–294) & §2.2 Rem 2.9
  (lines 425–427): `graphProductComplex`, `dimension_graphProductComplex_le_one`,
  `sind_graphProductComplex_le_iff_colorable`,
  `sind_graphProductComplex_add_one_eq_chromaticNumber`,
  `sind_graphProductComplex_completeGraph`, `exists_free_complex_sind_eq_and_xind_face_le_one`,
  `exists_free_complex_sind_eq_and_dimension_le_one`.
* `stabilmain.tex` §2.1 Prop 2.4 (`proposition:partition-sind`, lines 298–325) & Cor 2.6
  (`cor: main result`, lines 341–388):
  `sind_orderComplex_le_natCast_iff_partition`, `sind_orderComplex_eq_natCast_iff_partition`,
  `xind_eq_sind_of_card_eq_two`, `xind_eq_sind_zmod_two`, `xind_le_two_mul_sind`,
  `nat_ceil_half_xind_le_sind`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_12909

open Function
open TauCeti.SetLike (Face)
open TauCeti.AbstractSimplicialComplex (orderComplex)

universe u v

/-! ### Iterated barycentric subdivision and sequence (4.1) -/

private noncomputable def iteratedSubdivisionPair {V : Type v}
    (K : AbstractSimplicialComplex V) : ℕ → Σ W : Type v, AbstractSimplicialComplex W
  | 0 => ⟨V, K⟩
  | r + 1 =>
      let p := iteratedSubdivisionPair K r
      ⟨Face p.2, p.2.barycentricSubdivision⟩

/-- Vertex type of the `r`-fold barycentric subdivision of an abstract simplicial complex `K`. -/
def IteratedFace (r : ℕ) {V : Type v} (K : AbstractSimplicialComplex V) : Type v :=
  (iteratedSubdivisionPair K r).1

/-- The `r`-fold barycentric subdivision `sd^r(K)` of an abstract simplicial complex `K`. -/
noncomputable def iteratedBarycentricSubdivision (r : ℕ) {V : Type v}
    (K : AbstractSimplicialComplex V) : AbstractSimplicialComplex (IteratedFace r K) :=
  (iteratedSubdivisionPair K r).2

private noncomputable def iteratedSubdivisionActionAux (G : Type*) [Group G] {V : Type v}
    [MulAction G V] (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] :
    (r : ℕ) → Σ' (m : MulAction G (IteratedFace r K)),
      @AbstractSimplicialComplex.IsSimplicialAction (IteratedFace r K)
        (iteratedBarycentricSubdivision r K) G _ m
  | 0 => by
      dsimp [IteratedFace, iteratedBarycentricSubdivision, iteratedSubdivisionPair]
      exact ⟨inferInstance, inferInstance⟩
  | r + 1 =>
      let prev := iteratedSubdivisionActionAux G K r
      by
        dsimp [IteratedFace, iteratedBarycentricSubdivision, iteratedSubdivisionPair]
        let _ : MulAction G (iteratedSubdivisionPair K r).1 := prev.1
        have _ : (iteratedSubdivisionPair K r).2.IsSimplicialAction G := prev.2
        exact ⟨(iteratedSubdivisionPair K r).2.faceMulAction G,
          AbstractSimplicialComplex.IsSimplicialAction.barycentricSubdivision⟩

/-- Induced scalar multiplication of `G` on `IteratedFace r K`. -/
noncomputable def iteratedFaceSMul {G : Type*} [Group G] {V : Type v} [MulAction G V]
    {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] (r : ℕ) :
    G → IteratedFace r K → IteratedFace r K :=
  (iteratedSubdivisionActionAux G K r).1.toSMul.smul

/-- Induced `G`-action on the vertex type `IteratedFace r K` of the `r`-fold barycentric
subdivision of a `G`-simplicial complex `K`. -/
noncomputable instance instMulActionIteratedFace {G : Type*} [Group G] {V : Type v}
    [MulAction G V] {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] (r : ℕ) :
    MulAction G (IteratedFace r K) where
  smul := iteratedFaceSMul r
  one_smul b := by exact (iteratedSubdivisionActionAux G K r).1.one_smul b
  mul_smul x y b := by exact (iteratedSubdivisionActionAux G K r).1.mul_smul x y b

/-- Induced simplicial `G`-action on the `r`-fold barycentric subdivision of a `G`-simplicial
complex `K`. -/
instance instIsSimplicialActionIteratedBarycentricSubdivision {G : Type*} [Group G] {V : Type v}
    [MulAction G V] {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] (r : ℕ) :
    (iteratedBarycentricSubdivision r K).IsSimplicialAction G := by
  exact (iteratedSubdivisionActionAux G K r).2

/-- Finiteness of the vertex type `IteratedFace r K` when `V` is finite. -/
theorem finite_iteratedFace (r : ℕ) {V : Type v} [Finite V] (K : AbstractSimplicialComplex V) :
    Finite (IteratedFace r K) := by
  induction r with
  | zero => exact ‹Finite V›
  | succ r _ =>
      let _ : Fintype (IteratedFace r K) := Fintype.ofFinite (IteratedFace r K)
      change Finite (Face (iteratedBarycentricSubdivision r K))
      exact Subtype.finite

/-- Finiteness instance on `IteratedFace r K` for a finite vertex type `V`. -/
instance instFiniteIteratedFace (r : ℕ) {V : Type v} [Finite V]
    (K : AbstractSimplicialComplex V) : Finite (IteratedFace r K) :=
  finite_iteratedFace r K

/-- Freeness of the induced `G`-action on `Face (iteratedBarycentricSubdivision r K)` whenever `G`
acts freely on `Face K`. -/
theorem isFreeAction_iteratedBarycentricSubdivision_face {G : Type*} [Group G] {V : Type v}
    [MulAction G V] {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] (r : ℕ)
    (hfree : IsFreeAction G (Face K)) :
    IsFreeAction G (Face (iteratedBarycentricSubdivision r K)) := by
  induction r with
  | zero => exact hfree
  | succ r ih =>
      intro g ρ hgρ
      let s : Finset (Face (iteratedBarycentricSubdivision r K)) := ρ.1
      have hρ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp ρ.2
      obtain ⟨τ₀, hτ₀_mem, hτ₀_min⟩ := s.exists_min_image (fun τ ↦ τ.1.card) hρ.1
      let gτ₀ : Face (iteratedBarycentricSubdivision r K) :=
        ((g • (τ₀ : IteratedFace (r + 1) K) : IteratedFace (r + 1) K) :
          Face (iteratedBarycentricSubdivision r K))
      have hgτ₀_mem : gτ₀ ∈ s := by
        have hm : (g • (τ₀ : IteratedFace (r + 1) K) : IteratedFace (r + 1) K) ∈ (g • ρ).1 :=
          Finset.mem_map_of_mem _ hτ₀_mem
        rwa [hgρ] at hm
      have hgτ₀_card : gτ₀.1.card ≤ τ₀.1.card := by
        have hval : gτ₀.1 = τ₀.1.map ⟨(g • ·), MulAction.injective g⟩ := rfl
        rw [hval, Finset.card_map]
      have hmin_le : τ₀.1.card ≤ gτ₀.1.card := hτ₀_min gτ₀ hgτ₀_mem
      have hτ₀_eq : g • τ₀ = τ₀ := by
        apply Subtype.ext
        change gτ₀.1 = τ₀.1
        rcases hρ.2 gτ₀ hgτ₀_mem τ₀ hτ₀_mem with hsub | hsup
        · exact Finset.eq_of_subset_of_card_le hsub hmin_le
        · exact (Finset.eq_of_subset_of_card_le hsup hgτ₀_card).symm
      exact ih hτ₀_eq

private noncomputable def stepBarycentricEquivariantHomeomorph (G : Type*) {W : Type*} [Group G]
    [MulAction G W] (L : AbstractSimplicialComplex W) [L.IsSimplicialAction G] :
    EquivariantHomeomorph G L.barycentricSubdivision.Realization L.Realization where
  toHomeomorph := L.barycentricSubdivisionRealizationHomeomorph
  map_smul' g x := by
    apply Subtype.ext
    change (L.barycentricSubdivisionRealizationHomeomorph (g • x) : W →₀ ℝ) =
      ((g • L.barycentricSubdivisionRealizationHomeomorph x : L.Realization) : W →₀ ℝ)
    rw [L.barycentricSubdivisionRealizationHomeomorph_apply,
      L.barycentricSubdivisionRealizationHomeomorph_apply, smul_realization_val,
      L.barycentricSubdivisionRealizationMap_val, L.barycentricSubdivisionRealizationMap_val,
      smul_realization_val, L.barycentricSubdivisionLinearMap_eq_linearCombination,
      Finsupp.linearCombination_mapDomain]
    have hcomp : L.faceBarycenter ∘ (g • · : Face L → Face L) =
        fun σ ↦ Finsupp.mapDomain (g • ·) (L.faceBarycenter σ) := by
      classical
      ext σ v
      have hmem : v ∈ (g • σ).1 ↔ g⁻¹ • v ∈ σ.1 := by
        simp only [coe_smul_face, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨u, hu, hgu⟩ ↦ by rw [← hgu, inv_smul_smul]; exact hu,
          fun h ↦ ⟨g⁻¹ • v, h, smul_inv_smul g v⟩⟩
      have hcard : (g • σ).1.card = σ.1.card := Finset.card_map _
      have hmap : Finsupp.mapDomain (g • ·) (L.faceBarycenter σ) v =
          L.faceBarycenter σ (g⁻¹ • v) := by
        conv_lhs => rw [← smul_inv_smul g v]
        exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ (g⁻¹ • v)
      simp only [Function.comp_apply, hmap, L.faceBarycenter_apply, hcard, hmem]
    rw [hcomp]
    let M : (W →₀ ℝ) →ₗ[ℝ] (W →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ (g • ·)
    change Finsupp.linearCombination ℝ (M ∘ L.faceBarycenter) x.1 =
      M (Finsupp.linearCombination ℝ L.faceBarycenter x.1)
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun σ _ ↦ (M.map_smul (x.1 σ) (L.faceBarycenter σ)).symm

/-- Canonical `G`-equivariant homeomorphism `|(iteratedBarycentricSubdivision r K)| ≃ₜ_G |K|`. -/
noncomputable def iteratedBarycentricSubdivisionEquivariantHomeomorph (G : Type*) [Group G]
    {V : Type v} [MulAction G V] (r : ℕ) (K : AbstractSimplicialComplex V)
    [K.IsSimplicialAction G] :
    EquivariantHomeomorph G (iteratedBarycentricSubdivision r K).Realization K.Realization :=
  match r with
  | 0 => EquivariantHomeomorph.refl G K.Realization
  | r + 1 =>
      (stepBarycentricEquivariantHomeomorph G
        (iteratedBarycentricSubdivision r K)).trans
        (iteratedBarycentricSubdivisionEquivariantHomeomorph G r K)

/-- Invariance of the equivariant topological index under `r`-fold barycentric subdivision. -/
@[simp]
theorem topInd_iteratedBarycentricSubdivision (G : Type*) [Group G] [TopologicalSpace G]
    {V : Type v} [MulAction G V] (r : ℕ) (K : AbstractSimplicialComplex V)
    [K.IsSimplicialAction G] :
    topInd G (iteratedBarycentricSubdivision r K) = topInd G K := by
  rw [topInd_def, topInd_def]
  exact EquivariantMap.topIndex_eq_of_equivariantHomeomorph
    (iteratedBarycentricSubdivisionEquivariantHomeomorph G r K)

/-- Alternating sequence of simplicial indices and face-poset cross-indices across iterated
barycentric subdivisions of `K`:
`sind K, xind (Face K), sind (sd K), xind (Face (sd K)), ...`. -/
noncomputable def barycentricIndexSeq (G : Type u) [Group G] {V : Type v} [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] (n : ℕ) : ℕ∞ :=
  if n % 2 = 0 then sind G (iteratedBarycentricSubdivision (n / 2) K)
  else xind G (Face (iteratedBarycentricSubdivision (n / 2) K))

theorem barycentricIndexSeq_def (G : Type u) [Group G] {V : Type v} [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] (n : ℕ) :
    barycentricIndexSeq G K n =
      if n % 2 = 0 then sind G (iteratedBarycentricSubdivision (n / 2) K)
      else xind G (Face (iteratedBarycentricSubdivision (n / 2) K)) := by
  simp only [barycentricIndexSeq]

@[simp]
theorem barycentricIndexSeq_two_mul (G : Type u) [Group G] {V : Type v} [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] (r : ℕ) :
    barycentricIndexSeq G K (2 * r) = sind G (iteratedBarycentricSubdivision r K) := by
  have hmod : (2 * r) % 2 = 0 := Nat.mul_mod_right 2 r
  simp only [barycentricIndexSeq, hmod, ↓reduceIte]
  have haux : ∀ k, k = r →
      sind G (iteratedBarycentricSubdivision k K) = sind G (iteratedBarycentricSubdivision r K) :=
    by rintro _ rfl; rfl
  exact haux (2 * r / 2) (by omega)

@[simp]
theorem barycentricIndexSeq_two_mul_add_one (G : Type u) [Group G] {V : Type v} [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] (r : ℕ) :
    barycentricIndexSeq G K (2 * r + 1) =
      xind G (Face (iteratedBarycentricSubdivision r K)) := by
  have hmod : ¬ (2 * r + 1) % 2 = 0 := by omega
  simp only [barycentricIndexSeq, hmod, ↓reduceIte]
  have haux : ∀ k, k = r →
      xind G (Face (iteratedBarycentricSubdivision k K)) =
        xind G (Face (iteratedBarycentricSubdivision r K)) :=
    by rintro _ rfl; rfl
  exact haux ((2 * r + 1) / 2) (by omega)

/-- The alternating barycentric subdivision sequence `barycentricIndexSeq G K` is nonincreasing. -/
theorem antitone_barycentricIndexSeq (G : Type u) [Group G] {V : Type v} [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] :
    Antitone (barycentricIndexSeq G K) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  by_cases h : n % 2 = 0
  · generalize hk : n / 2 = k
    have hn : n = 2 * k := by omega
    have hn1 : n + 1 = 2 * k + 1 := by omega
    rw [hn1, barycentricIndexSeq_two_mul_add_one, hn, barycentricIndexSeq_two_mul]
    exact xind_face_le_sind G (iteratedBarycentricSubdivision k K)
  · generalize hk : n / 2 = k
    have hn : n = 2 * k + 1 := by omega
    have hn1 : n + 1 = 2 * (k + 1) := by omega
    rw [hn1, barycentricIndexSeq_two_mul, hn, barycentricIndexSeq_two_mul_add_one]
    exact sind_barycentricSubdivision_le_xind_face G (iteratedBarycentricSubdivision k K)

/-- Every term of `barycentricIndexSeq G K` bounds `topInd G K` from above. -/
theorem topInd_le_barycentricIndexSeq (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {V : Type v} [MulAction G V] (K : AbstractSimplicialComplex V)
    [K.IsSimplicialAction G] (n : ℕ) :
    topInd G K ≤ barycentricIndexSeq G K n := by
  by_cases h : n % 2 = 0
  · generalize hk : n / 2 = k
    have hn : n = 2 * k := by omega
    rw [hn, barycentricIndexSeq_two_mul, ← topInd_iteratedBarycentricSubdivision G k K]
    exact topInd_le_sind G (iteratedBarycentricSubdivision k K)
  · generalize hk : n / 2 = k
    have hn : n = 2 * k + 1 := by omega
    rw [hn, barycentricIndexSeq_two_mul_add_one, ← topInd_iteratedBarycentricSubdivision G k K]
    exact topInd_le_xind_face G (iteratedBarycentricSubdivision k K)

/-! ### Barycentric mesh shrinking and stabilization -/

private noncomputable def iteratedSubdivisionLinearMap {V : Type v}
    (K : AbstractSimplicialComplex V) : (r : ℕ) → (IteratedFace r K →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ)
  | 0 => LinearMap.id
  | r + 1 =>
      (iteratedSubdivisionLinearMap K r).comp
        (AbstractSimplicialComplex.barycentricSubdivisionLinearMap
          (iteratedBarycentricSubdivision r K))

private lemma iteratedHomeomorph_val {G : Type*} [Group G] {V : Type v} [MulAction G V]
    (r : ℕ) (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G]
    (x : (iteratedBarycentricSubdivision r K).Realization) :
    (iteratedBarycentricSubdivisionEquivariantHomeomorph G r K x : V →₀ ℝ) =
      iteratedSubdivisionLinearMap K r x.1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      let L := iteratedBarycentricSubdivision r K
      let x' : L.barycentricSubdivision.Realization := x
      change (iteratedBarycentricSubdivisionEquivariantHomeomorph G r K
        (stepBarycentricEquivariantHomeomorph G L x') : V →₀ ℝ) =
        iteratedSubdivisionLinearMap K r (L.barycentricSubdivisionLinearMap x'.1)
      rw [ih]
      have hx : ((stepBarycentricEquivariantHomeomorph G L x' : L.Realization) :
          IteratedFace r K →₀ ℝ) = L.barycentricSubdivisionLinearMap x'.1 := by
        change (L.barycentricSubdivisionRealizationHomeomorph x' : IteratedFace r K →₀ ℝ) = _
        rw [L.barycentricSubdivisionRealizationHomeomorph_apply,
          L.barycentricSubdivisionRealizationMap_val]
      rw [hx]

private noncomputable def subdivVertexCoord {V : Type v} (K : AbstractSimplicialComplex V)
    (r : ℕ) (u : IteratedFace r K) : V → ℝ :=
  fun v ↦ iteratedSubdivisionLinearMap K r (Finsupp.single u 1) v

private lemma subdivVertexCoord_eq_homeomorph {G : Type*} [Group G] {V : Type v} [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] (r : ℕ) (u : IteratedFace r K) :
    subdivVertexCoord K r u =
      ((iteratedBarycentricSubdivisionEquivariantHomeomorph G r K
        ((iteratedBarycentricSubdivision r K).vertex u)).1 : V → ℝ) := by
  ext v
  rw [iteratedHomeomorph_val, AbstractSimplicialComplex.vertex_val]
  rfl

private lemma faceBarycenter_eq_sum_single {W : Type*} (L : AbstractSimplicialComplex W)
    (σ : Face L) :
    L.faceBarycenter σ = ∑ w ∈ σ.1, (σ.1.card : ℝ)⁻¹ • Finsupp.single w (1 : ℝ) := by
  classical
  ext v
  rw [L.faceBarycenter_apply, Finsupp.finsetSum_apply]
  by_cases hv : v ∈ σ.1
  · rw [Finset.sum_eq_single v]
    · simp [hv]
    · intro w _ hwv
      simp [hwv]
    · exact fun h ↦ False.elim (h hv)
  · simp only [hv, ↓reduceIte]
    refine Eq.symm (Finset.sum_eq_zero fun w hw ↦ ?_)
    have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
    simp [hwv]

private lemma subdivVertexCoord_succ {V : Type v} (K : AbstractSimplicialComplex V) (r : ℕ)
    (σ : Face (iteratedBarycentricSubdivision r K)) :
    subdivVertexCoord K (r + 1) σ =
      (σ.1.card : ℝ)⁻¹ • ∑ u ∈ σ.1, subdivVertexCoord K r u := by
  ext v
  let L := iteratedBarycentricSubdivision r K
  have hsingle : AbstractSimplicialComplex.barycentricSubdivisionLinearMap L
      (Finsupp.single σ 1) = L.faceBarycenter σ := by
    have hvtx := L.barycentricSubdivisionRealizationMap_vertex σ
    rwa [L.barycentricSubdivisionRealizationMap_val, L.barycentricSubdivision.vertex_val] at hvtx
  change iteratedSubdivisionLinearMap K r
      (AbstractSimplicialComplex.barycentricSubdivisionLinearMap L (Finsupp.single σ 1)) v =
    ((σ.1.card : ℝ)⁻¹ • ∑ u ∈ σ.1, subdivVertexCoord K r u) v
  rw [hsingle, faceBarycenter_eq_sum_single, map_sum, Finsupp.finsetSum_apply,
    Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_smul]
  rfl

private lemma norm_barycenter_sub_le_of_subset {W E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : W → E) {D : ℕ} {M : ℝ} (hM : 0 ≤ M) {σ τ : Finset W}
    (hσ_ne : σ.Nonempty) (hστ : σ ⊆ τ) (hτ_card : τ.card ≤ D)
    (hdiam : ∀ u ∈ τ, ∀ v ∈ τ, ‖φ u - φ v‖ ≤ M) :
    ‖(σ.card : ℝ)⁻¹ • (∑ u ∈ σ, φ u) - (τ.card : ℝ)⁻¹ • (∑ w ∈ τ, φ w)‖ ≤
      ((D : ℝ) / ((D : ℝ) + 1)) * M := by
  classical
  set k : ℕ := σ.card
  set l : ℕ := τ.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hσ_ne
  have hkl : k ≤ l := Finset.card_le_card hστ
  have hl_pos : 0 < l := hk_pos.trans_le hkl
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl_pos
  set bσ : E := (k : ℝ)⁻¹ • ∑ u ∈ σ, φ u
  set bτ : E := (l : ℝ)⁻¹ • ∑ w ∈ τ, φ w
  have hbσ_w : ∀ w ∈ τ, ‖bσ - φ w‖ ≤ M := fun w hw ↦ by
    have hsmul : (k : ℝ) • (bσ - φ w) = ∑ u ∈ σ, (φ u - φ w) := by
      dsimp only [bσ]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hkR.ne', one_smul, Finset.sum_sub_distrib,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    have hnorm : (k : ℝ) * ‖bσ - φ w‖ ≤ (k : ℝ) * M := by
      calc
        (k : ℝ) * ‖bσ - φ w‖ = ‖(k : ℝ) • (bσ - φ w)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hkR.le]
        _ = ‖∑ u ∈ σ, (φ u - φ w)‖ := by rw [hsmul]
        _ ≤ ∑ u ∈ σ, ‖φ u - φ w‖ := norm_sum_le _ _
        _ ≤ ∑ _u ∈ σ, M := Finset.sum_le_sum fun u hu ↦ hdiam u (hστ hu) w hw
        _ = (k : ℝ) * M := by simp [k]
    exact le_of_mul_le_mul_left hnorm hkR
  have hcard_sdiff : (τ \ σ).card + k = l := Finset.card_sdiff_add_card_eq_card hστ
  have hl_diff : (l : ℝ) • (bσ - bτ) = ∑ w ∈ τ \ σ, (bσ - φ w) := by
    have hsum_τ : ∑ w ∈ τ, φ w = (∑ w ∈ τ \ σ, φ w) + ∑ u ∈ σ, φ u :=
      (Finset.sum_sdiff hστ).symm
    have hl_bτ : (l : ℝ) • bτ = (∑ w ∈ τ \ σ, φ w) + ∑ u ∈ σ, φ u := by
      dsimp only [bτ]
      rw [smul_smul, mul_inv_cancel₀ hlR.ne', one_smul, hsum_τ]
    have hl_bσ : (l : ℝ) • bσ = ((τ \ σ).card : ℝ) • bσ + ∑ u ∈ σ, φ u := by
      have hcast : (l : ℝ) = ((τ \ σ).card : ℝ) + (k : ℝ) := by exact_mod_cast hcard_sdiff.symm
      have hk_bσ : (k : ℝ) • bσ = ∑ u ∈ σ, φ u := by
        dsimp only [bσ]
        rw [smul_smul, mul_inv_cancel₀ hkR.ne', one_smul]
      rw [hcast, add_smul, hk_bσ]
    rw [smul_sub, hl_bσ, hl_bτ, add_sub_add_right_eq_sub, Finset.sum_sub_distrib,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  have hnorm_l : (l : ℝ) * ‖bσ - bτ‖ ≤ ((τ \ σ).card : ℝ) * M := by
    calc
      (l : ℝ) * ‖bσ - bτ‖ = ‖(l : ℝ) • (bσ - bτ)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlR.le]
      _ = ‖∑ w ∈ τ \ σ, (bσ - φ w)‖ := by rw [hl_diff]
      _ ≤ ∑ w ∈ τ \ σ, ‖bσ - φ w‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ τ \ σ, M :=
          Finset.sum_le_sum fun w hw ↦ hbσ_w w (Finset.sdiff_subset hw)
      _ = ((τ \ σ).card : ℝ) * M := by simp
  have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hfrac : (((τ \ σ).card : ℝ) / (l : ℝ)) ≤ (D : ℝ) / ((D : ℝ) + 1) := by
    rw [div_le_div_iff₀ hlR hD1_pos]
    have hnat : (τ \ σ).card * (D + 1) ≤ D * l := by
      have hsdiff_le : (τ \ σ).card ≤ l - 1 := by omega
      calc
        (τ \ σ).card * (D + 1) ≤ (l - 1) * (D + 1) := Nat.mul_le_mul_right _ hsdiff_le
        _ ≤ D * l := by
          let l' : ℕ := l - 1
          have hl' : l = l' + 1 := (Nat.sub_add_cancel hl_pos).symm
          have hDl : l' + 1 ≤ D := hl' ▸ hτ_card
          change l' * (D + 1) ≤ D * l
          rw [hl']
          nlinarith
    exact_mod_cast hnat
  have hdiv : ‖bσ - bτ‖ ≤ (((τ \ σ).card : ℝ) / (l : ℝ)) * M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlR, mul_comm]
    exact hnorm_l
  exact hdiv.trans (mul_le_mul_of_nonneg_right hfrac hM)

private lemma card_face_iteratedBarycentricSubdivision_le {V : Type v} [Fintype V]
    (K : AbstractSimplicialComplex V) (r : ℕ) :
    ∀ σ ∈ iteratedBarycentricSubdivision r K, σ.card ≤ Fintype.card V := by
  induction r with
  | zero =>
      change ∀ σ ∈ K, σ.card ≤ Fintype.card V
      intro σ _
      exact σ.card_le_univ
  | succ r ih =>
      intro ρ hρ
      exact TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision ih hρ

private lemma norm_subdivVertexCoord_sub_le {V : Type v} [Fintype V]
    (K : AbstractSimplicialComplex V) (r : ℕ) :
    ∀ σ ∈ iteratedBarycentricSubdivision r K, ∀ u ∈ σ, ∀ v ∈ σ,
      ‖subdivVertexCoord K r u - subdivVertexCoord K r v‖ ≤
        2 * ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) + 1)) ^ r := by
  set D : ℝ := (Fintype.card V : ℝ)
  induction r with
  | zero =>
      intro σ _ u _ v _
      simp only [pow_zero, mul_one]
      have hsingle : ∀ w : V, ‖subdivVertexCoord K 0 w‖ ≤ 1 := fun w ↦ by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun z ↦ ?_
        change ‖(Finsupp.single w (1 : ℝ)) z‖ ≤ 1
        by_cases h : z = w <;> simp [h]
      exact (norm_sub_le _ _).trans (by linarith [hsingle u, hsingle v])
  | succ r ih =>
      intro ρ hρ σ hσ τ hτ
      have hM : 0 ≤ 2 * (D / (D + 1)) ^ r := by positivity
      have hcard := card_face_iteratedBarycentricSubdivision_le K r
      rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
          hρ hσ hτ with hστ | hτσ
      · have hb := norm_barycenter_sub_le_of_subset (subdivVertexCoord K r) hM
          ((iteratedBarycentricSubdivision r K).isRelLowerSet_faces σ.2).1 hστ (hcard τ.1 τ.2)
          (ih τ.1 τ.2)
        rw [← subdivVertexCoord_succ K r σ, ← subdivVertexCoord_succ K r τ] at hb
        calc
          ‖subdivVertexCoord K (r + 1) σ - subdivVertexCoord K (r + 1) τ‖
              ≤ (D / (D + 1)) * (2 * (D / (D + 1)) ^ r) := hb
          _ = 2 * (D / (D + 1)) ^ (r + 1) := by ring
      · have hb := norm_barycenter_sub_le_of_subset (subdivVertexCoord K r) hM
          ((iteratedBarycentricSubdivision r K).isRelLowerSet_faces τ.2).1 hτσ (hcard σ.1 σ.2)
          (ih σ.1 σ.2)
        rw [← subdivVertexCoord_succ K r τ, ← subdivVertexCoord_succ K r σ, norm_sub_rev] at hb
        calc
          ‖subdivVertexCoord K (r + 1) σ - subdivVertexCoord K (r + 1) τ‖
              ≤ (D / (D + 1)) * (2 * (D / (D + 1)) ^ r) := hb
          _ = 2 * (D / (D + 1)) ^ (r + 1) := by ring

private lemma norm_smul_realization_sub {G : Type*} [Group G] {V : Type v} [Fintype V]
    [MulAction G V] (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] (g : G)
    (x y : K.Realization) :
    ‖((g • x).1 : V → ℝ) - ((g • y).1 : V → ℝ)‖ = ‖(x.1 : V → ℝ) - (y.1 : V → ℝ)‖ := by
  have hle : ∀ (k : G) (a b : K.Realization),
      ‖((k • a).1 : V → ℝ) - ((k • b).1 : V → ℝ)‖ ≤ ‖(a.1 : V → ℝ) - (b.1 : V → ℝ)‖ := by
    intro k a b
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun v ↦ ?_
    have ha : ((k • a).1 : V → ℝ) v = a.1 (k⁻¹ • v) := by
      rw [smul_realization_val]
      conv_lhs => rw [← smul_inv_smul k v]
      exact Finsupp.mapDomain_apply_of_injective (MulAction.injective k) a.1 (k⁻¹ • v)
    have hb : ((k • b).1 : V → ℝ) v = b.1 (k⁻¹ • v) := by
      rw [smul_realization_val]
      conv_lhs => rw [← smul_inv_smul k v]
      exact Finsupp.mapDomain_apply_of_injective (MulAction.injective k) b.1 (k⁻¹ • v)
    change ‖((k • a).1 : V → ℝ) v - ((k • b).1 : V → ℝ) v‖ ≤ _
    rw [ha, hb]
    exact norm_le_pi_norm ((a.1 : V → ℝ) - (b.1 : V → ℝ)) (k⁻¹ • v)
  refine le_antisymm (hle g x y) ?_
  simpa using hle g⁻¹ (g • x) (g • y)

/-- For any finite `G`-simplicial complex `K` over a discrete group `G` such that `G` acts freely
on `Face K`, sufficiently many barycentric subdivisions bring `xind G (Face (sd^r K))` down to
`topInd G K`. -/
theorem exists_barycentricSubdivision_xind_face_eq_topInd (G : Type u) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] {V : Type v} [Finite V] [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G]
    (hfree : IsFreeAction G (Face K)) :
    ∃ r : ℕ, xind G (Face (iteratedBarycentricSubdivision r K)) = topInd G K := by
  classical
  rcases isEmpty_or_nonempty (Face K) with hempty | hne
  · refine ⟨0, ?_⟩
    have hemptyV : IsEmpty V := ⟨fun v ↦ hempty.false ⟨{v}, K.singleton_mem v⟩⟩
    have hemptyR : IsEmpty K.Realization := ⟨fun x ↦
      let ⟨v, _⟩ := (K.isRelLowerSet_faces (AbstractSimplicialComplex.support_mem K x)).1
      hemptyV.false v⟩
    have hx0 : xind G (Face K) = 0 :=
      xind_eq_zero_iff.mpr ⟨⟨⟨isEmptyElim, fun a ↦ hempty.elim a⟩, fun _ a ↦ hempty.elim a⟩⟩
    have ht0 : topInd G K = 0 :=
      topInd_eq_zero_iff.mpr ⟨EquivariantMap.ofIsEmpty G K.Realization G⟩
    change xind G (Face K) = topInd G K
    rw [hx0, ht0]
  · obtain ⟨σ₀⟩ := hne
    have hinjG : Function.Injective (fun g : G ↦ g • σ₀) := fun g₁ g₂ h ↦ by
      dsimp only at h
      have hfix : (g₁⁻¹ * g₂) • σ₀ = σ₀ := by rw [mul_smul, ← h, inv_smul_smul]
      exact inv_mul_eq_one.mp (hfree hfix)
    have _ : Finite (Face K) := finite_iteratedFace 1 K
    have _ : Finite G := Finite.of_injective _ hinjG
    rcases eq_top_or_lt_top (topInd G K) with htop | hlt
    · refine ⟨0, ?_⟩
      have hle := topInd_le_xind_face G K
      rw [htop, top_le_iff] at hle
      change xind G (Face K) = topInd G K
      rw [hle, htop]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne
      obtain ⟨f⟩ := (topInd_le_natCast_iff (K := K) m).mp hm.symm.le
      let _ : Fintype V := Fintype.ofFinite V
      have hfin_faces : K.faces.Finite := Set.toFinite K.faces
      let Y := Set.range (fun x : K.Realization ↦ (x.1 : V → ℝ))
      let e : K.Realization ≃ₜ Y := K.realizationHomeomorphRange hfin_faces
      have _ : CompactSpace Y := e.compactSpace
      let cover : CrossTarget G m → Set Y :=
        fun q ↦ (fun y : Y ↦ f (e.symm y)) ⁻¹' TopJoin.openStar m q.sign q.val
      have hopen : ∀ q, IsOpen (cover q) := fun q ↦
        (TopJoin.isOpen_openStar m q.sign q.val).preimage (f.continuous.comp e.symm.continuous)
      have hcov : (Set.univ : Set Y) ⊆ ⋃ q, cover q := fun y _ ↦ by
        have hmem : f (e.symm y) ∈ ⋃ (j : Fin (m + 1)) (a₀ : G), TopJoin.openStar m a₀ j := by
          rw [TopJoin.iUnion_openStar]
          trivial
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨g₀, hg₀⟩ := Set.mem_iUnion.mp hj
        exact Set.mem_iUnion.mpr ⟨⟨g₀, j⟩, hg₀⟩
      obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
      set D : ℝ := (Fintype.card V : ℝ)
      have hratio_nonneg : 0 ≤ D / (D + 1) := by positivity
      have hratio_lt : D / (D + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have htend : Filter.Tendsto (fun r : ℕ ↦ 2 * (D / (D + 1)) ^ (r + 1))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt).comp
          (Filter.tendsto_add_atTop_nat 1) |>.const_mul 2
      obtain ⟨r, hr⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
      let W := IteratedFace (r + 1) K
      let L := iteratedBarycentricSubdivision (r + 1) K
      have hfreeW : IsFreeAction G W := isFreeAction_iteratedBarycentricSubdivision_face r hfree
      let ptR : W → K.Realization :=
        fun u ↦ iteratedBarycentricSubdivisionEquivariantHomeomorph G (r + 1) K (L.vertex u)
      have hptR_smul : ∀ (g : G) (u : W), ptR (g • u) = g • ptR u := fun g u ↦ by
        dsimp only [ptR]
        rw [← smul_realization_vertex, EquivariantHomeomorph.map_smul]
      let ptY : W → Y := fun u ↦ e (ptR u)
      let orb : Setoid W := MulAction.orbitRel G W
      let rep : Quotient orb → W := Quotient.out
      have horb : ∀ u : W, ∃ g : G, g • rep (Quotient.mk orb u) = u := fun u ↦
        MulAction.mem_orbit_symm.mp (Quotient.exact (Quotient.out_eq' (Quotient.mk orb u)))
      let gOf : W → G := fun u ↦ Classical.choose (horb u)
      have hgOf_spec : ∀ u : W, gOf u • rep (Quotient.mk orb u) = u :=
        fun u ↦ Classical.choose_spec (horb u)
      have hgOf_smul : ∀ (k : G) (u : W), gOf (k • u) = k * gOf u := fun k u ↦ by
        have hq : Quotient.mk orb (k • u) = Quotient.mk orb u :=
          Quotient.sound (MulAction.mem_orbit u k)
        have h1 : gOf (k • u) • rep (Quotient.mk orb u) = k • u := by
          simpa [hq] using hgOf_spec (k • u)
        have h2 : (k * gOf u) • rep (Quotient.mk orb u) = k • u := by
          rw [mul_smul, hgOf_spec u]
        have hfix : ((gOf (k • u))⁻¹ * (k * gOf u)) • rep (Quotient.mk orb u) =
            rep (Quotient.mk orb u) :=
          calc
            ((gOf (k • u))⁻¹ * (k * gOf u)) • rep (Quotient.mk orb u)
                = (gOf (k • u))⁻¹ • ((k * gOf u) • rep (Quotient.mk orb u)) := mul_smul _ _ _
            _ = (gOf (k • u))⁻¹ • (gOf (k • u) • rep (Quotient.mk orb u)) := by rw [h2, h1]
            _ = rep (Quotient.mk orb u) := inv_smul_smul _ _
        exact inv_mul_eq_one.mp (hfreeW hfix)
      choose qRep hqRep using fun o : Quotient orb ↦ hleb (ptY (rep o)) trivial
      let Φfun : W → CrossTarget G m := fun u ↦ gOf u • qRep (Quotient.mk orb u)
      have hΦ_smul : ∀ (k : G) (u : W), Φfun (k • u) = k • Φfun u := fun k u ↦ by
        have hq : Quotient.mk orb (k • u) = Quotient.mk orb u :=
          Quotient.sound (MulAction.mem_orbit u k)
        dsimp only [Φfun]
        rw [hq, hgOf_smul, mul_smul]
      have hball_sub : ∀ u : W, Metric.ball (ptY u) δ ⊆ cover (Φfun u) := by
        intro u z hz
        let g := gOf u
        let u₀ := rep (Quotient.mk orb u)
        have hu : g • u₀ = u := hgOf_spec u
        let z' : Y := e (g⁻¹ • e.symm z)
        have hdist : dist z' (ptY u₀) < δ := by
          rw [K.dist_eq_norm_realizationHomeomorphRange_symm hfin_faces, e.symm_apply_apply,
            e.symm_apply_apply]
          have h1 := norm_smul_realization_sub K g (g⁻¹ • e.symm z) (ptR u₀)
          rw [smul_inv_smul, ← hptR_smul, hu] at h1
          have hd : dist z (ptY u) < δ := Metric.mem_ball.mp hz
          rw [K.dist_eq_norm_realizationHomeomorphRange_symm hfin_faces] at hd
          have hsymm_u : (K.realizationHomeomorphRange hfin_faces).symm (ptY u) = ptR u :=
            e.symm_apply_apply (ptR u)
          have hsymm_z : (K.realizationHomeomorphRange hfin_faces).symm z = e.symm z := rfl
          rw [hsymm_u, hsymm_z] at hd
          rwa [← h1]
        have hz' : f (g⁻¹ • e.symm z) ∈
            TopJoin.openStar m (qRep (Quotient.mk orb u)).sign
              (qRep (Quotient.mk orb u)).val := by
          have hm := hqRep (Quotient.mk orb u) hdist
          simpa [cover, z', e] using hm
        have hsm := TopJoin.smul_mem_openStar g hz'
        rw [← f.map_smul, smul_inv_smul] at hsm
        exact hsm
      let Φ : EquivariantSimplicialMap G L (orderComplex (CrossTarget G m)) :=
        { toFun := Φfun
          map_face' := fun τ hτ ↦ by
            have hEq : @Finset.image W (CrossTarget G m) (Classical.decEq _) Φfun τ =
                τ.image Φfun := by
              ext q; simp [@Finset.mem_image W (CrossTarget G m) (Classical.decEq _)]
            rw [hEq, mem_orderComplex_crossTarget_iff]
            refine ⟨(L.isRelLowerSet_faces hτ).1.image Φfun, fun a ha b hb hval ↦ ?_⟩
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
            have hdu : ptY u ∈ cover (Φfun u) := hball_sub u (Metric.mem_ball_self hδ_pos)
            have hdist_uv : dist (ptY u) (ptY v) < δ := by
              rw [K.dist_eq_norm_realizationHomeomorphRange_symm hfin_faces]
              have hsu : ((e.symm (ptY u)).1 : V → ℝ) = subdivVertexCoord K (r + 1) u := by
                rw [e.symm_apply_apply, subdivVertexCoord_eq_homeomorph (G := G)]
              have hsv : ((e.symm (ptY v)).1 : V → ℝ) = subdivVertexCoord K (r + 1) v := by
                rw [e.symm_apply_apply, subdivVertexCoord_eq_homeomorph (G := G)]
              rw [hsu, hsv]
              exact (norm_subdivVertexCoord_sub_le K (r + 1) τ hτ u hu v hv).trans_lt hr
            have hdv : ptY u ∈ cover (Φfun v) := hball_sub v hdist_uv
            change f (e.symm (ptY u)) ∈ TopJoin.openStar m (Φfun u).sign (Φfun u).val at hdu
            change f (e.symm (ptY u)) ∈ TopJoin.openStar m (Φfun v).sign (Φfun v).val at hdv
            rw [← hval] at hdv
            exact CrossTarget.ext (TopJoin.eq_of_mem_openStar hdu hdv) hval
          map_smul' := hΦ_smul }
      have hsind : sind G L ≤ (m : ℕ∞) := (sind_le_natCast_iff m).mpr ⟨Φ⟩
      refine ⟨r + 1, le_antisymm ?_ ?_⟩
      · exact (xind_face_le_sind G L).trans (hsind.trans_eq hm)
      · rw [← topInd_iteratedBarycentricSubdivision G (r + 1) K]
        exact topInd_le_xind_face G L

/-- For any finite free `G`-poset `P` over a discrete group `G`, there exists `r : ℕ` such that
`xind G (Face (iteratedBarycentricSubdivision r (orderComplex P))) = topInd G (orderComplex P)`. -/
theorem exists_barycentricSubdivision_xind_eq_topInd (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (P : Type v) [PartialOrder P] [Finite P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (hfree : IsFreeAction G P) :
    ∃ r : ℕ,
      xind G (Face (iteratedBarycentricSubdivision r (orderComplex P))) =
        topInd G (orderComplex P) :=
  exists_barycentricSubdivision_xind_face_eq_topInd G (orderComplex P)
    (isFreeAction_orderComplex_face hfree)

/-- Stabilization of the alternating barycentric subdivision sequence to `topInd G K` for any
finite `G`-simplicial complex `K` with free action on `Face K`. -/
theorem exists_barycentricIndexSeq_eq_topInd (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {V : Type v} [Finite V] [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G]
    (hfree : IsFreeAction G (Face K)) :
    ∃ N : ℕ, ∀ n ≥ N, barycentricIndexSeq G K n = topInd G K := by
  obtain ⟨r, hr⟩ := exists_barycentricSubdivision_xind_face_eq_topInd G K hfree
  refine ⟨2 * r + 1, fun n hn ↦ le_antisymm ?_ (topInd_le_barycentricIndexSeq G K n)⟩
  calc
    barycentricIndexSeq G K n ≤ barycentricIndexSeq G K (2 * r + 1) :=
      antitone_barycentricIndexSeq G K hn
    _ = xind G (Face (iteratedBarycentricSubdivision r K)) :=
      barycentricIndexSeq_two_mul_add_one G K r
    _ = topInd G K := hr

/-! ### Schwarz topological union inequality via barycentric subdivision -/

private lemma mem_iteratedSubdivision_succ_iff' {V : Type v} (K : AbstractSimplicialComplex V)
    (r : ℕ) {ρ : Finset (Face (iteratedBarycentricSubdivision r K))} :
    ρ ∈ iteratedBarycentricSubdivision (r + 1) K ↔
      ρ.Nonempty ∧ ∀ σ ∈ ρ, ∀ τ ∈ ρ,
        (σ : Finset (IteratedFace r K)) ⊆ τ ∨ (τ : Finset (IteratedFace r K)) ⊆ σ :=
  TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'

private structure IteratedSubcomplexLift (G : Type*) [Group G] {V : Type v} [MulAction G V]
    (K X : AbstractSimplicialComplex V) [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction X G] (r : ℕ) where
  toFun : IteratedFace r K → IteratedFace r X
  inj : Function.Injective toFun
  map_smul : ∀ (g : G) (u : IteratedFace r K), toFun (g • u) = g • toFun u
  map_face : ∀ ⦃σ : Finset (IteratedFace r K)⦄,
    σ ∈ iteratedBarycentricSubdivision r K →
      σ.map ⟨toFun, inj⟩ ∈ iteratedBarycentricSubdivision r X

private noncomputable def iteratedSubcomplexLift (G : Type*) [Group G] {V : Type v} [MulAction G V]
    {K X : AbstractSimplicialComplex V} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction X G] (h : K ≤ X) :
    (r : ℕ) → IteratedSubcomplexLift G K X r
  | 0 =>
      { toFun := fun v ↦ v
        inj := fun _ _ hv ↦ hv
        map_smul := fun _ _ ↦ rfl
        map_face := fun σ hσ ↦ by
          dsimp only [IteratedFace, iteratedBarycentricSubdivision,
            iteratedSubdivisionPair] at σ hσ ⊢
          change σ.map (Function.Embedding.refl V) ∈ X
          rw [Finset.map_refl]
          exact h hσ }
  | r + 1 =>
      let prev := iteratedSubcomplexLift G h r
      let f : Face (iteratedBarycentricSubdivision r K) →
          Face (iteratedBarycentricSubdivision r X) :=
        fun τ ↦ ⟨τ.1.map ⟨prev.toFun, prev.inj⟩, prev.map_face τ.2⟩
      have hfinj : Function.Injective f := fun τ₁ τ₂ hτ ↦
        Subtype.ext (Finset.map_injective ⟨prev.toFun, prev.inj⟩ (congrArg Subtype.val hτ))
      { toFun := f
        inj := hfinj
        map_smul := fun g τ ↦ by
          let s : Finset (IteratedFace r K) := (τ : Face (iteratedBarycentricSubdivision r K)).1
          let eK : IteratedFace r K ↪ IteratedFace r K := ⟨(g • ·), MulAction.injective g⟩
          let eX : IteratedFace r X ↪ IteratedFace r X := ⟨(g • ·), MulAction.injective g⟩
          let ep : IteratedFace r K ↪ IteratedFace r X := ⟨prev.toFun, prev.inj⟩
          have hemb : eK.trans ep = ep.trans eX :=
            Function.Embedding.ext fun u ↦ prev.map_smul g u
          have hval : (s.map eK).map ep = (s.map ep).map eX := by
            rw [Finset.map_map, Finset.map_map, hemb]
          exact Subtype.ext hval
        map_face := fun ρ hρ ↦ by
          have hρ' := (mem_iteratedSubdivision_succ_iff' K r).mp hρ
          refine (mem_iteratedSubdivision_succ_iff' X r).mpr ⟨hρ'.1.map, fun a ha b hb ↦ ?_⟩
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨τ, hτ, rfl⟩ := Finset.mem_map.mp hb
          exact (hρ'.2 σ hσ τ hτ).imp (Finset.map_subset_map.mpr ·)
            (Finset.map_subset_map.mpr ·) }

private noncomputable def liftedFaceMap (G : Type*) [Group G] {V : Type v} [MulAction G V]
    {K X : AbstractSimplicialComplex V} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction X G] (h : K ≤ X) (r : ℕ) :
    Face (iteratedBarycentricSubdivision r K) → Face (iteratedBarycentricSubdivision r X) :=
  (iteratedSubcomplexLift G h (r + 1)).toFun

private noncomputable def liftedFaceSubposet (G : Type*) [Group G] {V : Type v} [MulAction G V]
    {K X : AbstractSimplicialComplex V} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction X G] (h : K ≤ X) (r : ℕ) :
    SubMulAction G (Face (iteratedBarycentricSubdivision r X)) where
  carrier := Set.range (liftedFaceMap G h r)
  smul_mem' := by
    rintro g _ ⟨σ, rfl⟩
    refine ⟨g • σ, Subtype.ext ?_⟩
    exact congrArg Subtype.val ((iteratedSubcomplexLift G h (r + 1)).map_smul g σ)

private noncomputable def liftedFaceSubposetIso (G : Type*) [Group G] {V : Type v} [MulAction G V]
    {K X : AbstractSimplicialComplex V} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction X G] (h : K ≤ X) (r : ℕ) :
    EquivariantOrderIso G (Face (iteratedBarycentricSubdivision r K))
      (liftedFaceSubposet G h r) where
  toOrderIso :=
    { toFun := fun σ ↦ ⟨liftedFaceMap G h r σ, ⟨σ, rfl⟩⟩
      invFun := fun τ ↦ Classical.choose τ.2
      left_inv := fun σ ↦
        (iteratedSubcomplexLift G h (r + 1)).inj
          (Classical.choose_spec (⟨σ, rfl⟩ : liftedFaceMap G h r σ ∈ Set.range _))
      right_inv := fun τ ↦ Subtype.ext (Classical.choose_spec τ.2)
      map_rel_iff' := fun {σ₁ σ₂} ↦ by
        change (σ₁.1.map ⟨(iteratedSubcomplexLift G h r).toFun,
            (iteratedSubcomplexLift G h r).inj⟩) ⊆
          (σ₂.1.map ⟨(iteratedSubcomplexLift G h r).toFun,
            (iteratedSubcomplexLift G h r).inj⟩) ↔ σ₁.1 ⊆ σ₂.1
        exact Finset.map_subset_map }
  map_smul' g σ := Subtype.ext (Subtype.ext
    (congrArg Subtype.val ((iteratedSubcomplexLift G h (r + 1)).map_smul g σ)))

private lemma mem_liftedFaceSubposet_zero_iff (G : Type*) [Group G] {V : Type v} [MulAction G V]
    {K X : AbstractSimplicialComplex V} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction X G] (h : K ≤ X)
    (σ : Face (iteratedBarycentricSubdivision 0 X)) :
    σ ∈ liftedFaceSubposet G h 0 ↔ σ.1 ∈ K := by
  dsimp only [IteratedFace, iteratedBarycentricSubdivision, iteratedSubdivisionPair,
    liftedFaceSubposet, liftedFaceMap, iteratedSubcomplexLift] at σ ⊢
  constructor
  · rintro ⟨τ, rfl⟩
    change (τ.1 : Finset V).map (Function.Embedding.refl V) ∈ K
    rw [Finset.map_refl]
    exact τ.2
  · intro hK
    refine ⟨⟨σ.1, hK⟩, Subtype.ext ?_⟩
    exact Finset.map_refl

private lemma mem_liftedFaceSubposet_succ_iff (G : Type*) [Group G] {V : Type v} [MulAction G V]
    {K X : AbstractSimplicialComplex V} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction X G] (h : K ≤ X) (r : ℕ)
    (θ : Face (iteratedBarycentricSubdivision (r + 1) X)) :
    θ ∈ liftedFaceSubposet G h (r + 1) ↔
      ∀ u ∈ θ.1, u ∈ liftedFaceSubposet G h r := by
  classical
  let emb : Face (iteratedBarycentricSubdivision r K) ↪
      Face (iteratedBarycentricSubdivision r X) :=
    ⟨liftedFaceMap G h r, (iteratedSubcomplexLift G h (r + 1)).inj⟩
  let s : Finset (Face (iteratedBarycentricSubdivision r X)) := θ.1
  constructor
  · rintro ⟨ρ, rfl⟩ u hu
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu
    exact ⟨a, rfl⟩
  · intro hall
    let ρ₀ : Finset (Face (iteratedBarycentricSubdivision r K)) :=
      s.preimage emb emb.injective.injOn
    have hmap : ρ₀.map emb = s := by
      ext u
      rw [Finset.mem_map]
      refine ⟨fun ⟨a, ha, hau⟩ ↦ hau ▸ Finset.mem_preimage.mp ha, fun hu ↦ ?_⟩
      obtain ⟨a, ha⟩ := hall u hu
      have ha_emb : emb a = u := ha
      exact ⟨a, Finset.mem_preimage.mpr (ha_emb.symm ▸ hu), ha_emb⟩
    have hθ := (mem_iteratedSubdivision_succ_iff' X r).mp θ.2
    have hρ₀_mem : ρ₀ ∈ iteratedBarycentricSubdivision (r + 1) K := by
      refine (mem_iteratedSubdivision_succ_iff' K r).mpr ⟨?_, fun a ha b hb ↦ ?_⟩
      · obtain ⟨u, hu⟩ := hθ.1
        obtain ⟨a, ha⟩ := hall u hu
        have ha_emb : emb a = u := ha
        exact ⟨a, Finset.mem_preimage.mpr (ha_emb.symm ▸ hu)⟩
      · have ha' : emb a ∈ s := Finset.mem_preimage.mp ha
        have hb' : emb b ∈ s := Finset.mem_preimage.mp hb
        have hrel : (emb a).1 ⊆ (emb b).1 ∨ (emb b).1 ⊆ (emb a).1 := hθ.2 (emb a) ha' (emb b) hb'
        exact hrel.imp (Finset.map_subset_map.mp ·) (Finset.map_subset_map.mp ·)
    exact ⟨⟨ρ₀, hρ₀_mem⟩, Subtype.ext hmap⟩

private lemma isLowerSet_liftedFaceSubposet (G : Type*) [Group G] {V : Type v} [MulAction G V]
    {K X : AbstractSimplicialComplex V} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction X G] (h : K ≤ X) (r : ℕ) :
    IsLowerSet (liftedFaceSubposet G h r : Set (Face (iteratedBarycentricSubdivision r X))) := by
  cases r with
  | zero =>
      intro a b hba ha
      rw [SetLike.mem_coe, mem_liftedFaceSubposet_zero_iff] at ha ⊢
      exact (K.isRelLowerSet_faces ha).2 hba (X.isRelLowerSet_faces b.2).1
  | succ r =>
      intro a b hba ha
      rw [SetLike.mem_coe, mem_liftedFaceSubposet_succ_iff] at ha ⊢
      exact fun u hu ↦ ha u (hba hu)

private lemma liftedFaceSubposet_sup_eq_top (G : Type*) [Group G] {V : Type v} [MulAction G V]
    (K L : AbstractSimplicialComplex V)
    [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction L G] (r : ℕ) :
    liftedFaceSubposet G (le_sup_left : K ≤ K ⊔ L) r ⊔
        liftedFaceSubposet G (le_sup_right : L ≤ K ⊔ L) r = ⊤ := by
  induction r with
  | zero =>
      refine SetLike.ext fun σ ↦ iff_true_intro ?_
      change σ ∈ liftedFaceSubposet G le_sup_left 0 ∨ σ ∈ liftedFaceSubposet G le_sup_right 0
      rw [mem_liftedFaceSubposet_zero_iff, mem_liftedFaceSubposet_zero_iff]
      exact σ.2
  | succ r ih =>
      refine SetLike.ext fun θ ↦ iff_true_intro ?_
      change θ ∈ liftedFaceSubposet G le_sup_left (r + 1) ∨
        θ ∈ liftedFaceSubposet G le_sup_right (r + 1)
      rw [mem_liftedFaceSubposet_succ_iff, mem_liftedFaceSubposet_succ_iff]
      let s : Finset (Face (iteratedBarycentricSubdivision r (K ⊔ L))) := θ.1
      have hθ := (mem_iteratedSubdivision_succ_iff' (K ⊔ L) r).mp θ.2
      obtain ⟨m, hm_mem, hm_max⟩ := s.exists_max_image (fun u ↦ u.1.card) hθ.1
      have hle_m : ∀ u ∈ s, u ≤ m := fun u hu ↦ by
        rcases hθ.2 u hu m hm_mem with h | h
        · exact h
        · exact (Finset.eq_of_subset_of_card_le h (hm_max u hu)).symm.subset
      have hm_cov : m ∈ liftedFaceSubposet G (le_sup_left : K ≤ K ⊔ L) r ⊔
          liftedFaceSubposet G (le_sup_right : L ≤ K ⊔ L) r := ih ▸ trivial
      rcases hm_cov with hmK | hmL
      · exact Or.inl fun u hu ↦
          isLowerSet_liftedFaceSubposet G (le_sup_left : K ≤ K ⊔ L) r (hle_m u hu) hmK
      · exact Or.inr fun u hu ↦
          isLowerSet_liftedFaceSubposet G (le_sup_right : L ≤ K ⊔ L) r (hle_m u hu) hmL

/-- Schwarz topological union inequality for finite free `G`-simplicial complexes over discrete
groups `G`: `topInd G (K ⊔ L) ≤ topInd G K + topInd G L + 1`. -/
theorem topInd_sup_le_of_finite (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {V : Type v} [Finite V] [MulAction G V] (K L : AbstractSimplicialComplex V)
    [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction L G]
    (hfree : IsFreeAction G (Face (K ⊔ L))) :
    topInd G (K ⊔ L) ≤ topInd G K + topInd G L + 1 := by
  have hfreeK : IsFreeAction G (Face K) := fun g σ hgσ ↦
    hfree (x := ⟨σ.1, Or.inl σ.2⟩) (Subtype.ext (congrArg (Subtype.val : Face K → Finset V) hgσ))
  have hfreeL : IsFreeAction G (Face L) := fun g σ hgσ ↦
    hfree (x := ⟨σ.1, Or.inr σ.2⟩) (Subtype.ext (congrArg (Subtype.val : Face L → Finset V) hgσ))
  obtain ⟨rX, hrX⟩ := exists_barycentricSubdivision_xind_face_eq_topInd G (K ⊔ L) hfree
  obtain ⟨rK, hrK⟩ := exists_barycentricSubdivision_xind_face_eq_topInd G K hfreeK
  obtain ⟨rL, hrL⟩ := exists_barycentricSubdivision_xind_face_eq_topInd G L hfreeL
  let r : ℕ := max rX (max rK rL)
  have hstab : ∀ (M : AbstractSimplicialComplex V) [M.IsSimplicialAction G] {r₀ : ℕ},
      r₀ ≤ r → xind G (Face (iteratedBarycentricSubdivision r₀ M)) = topInd G M →
        xind G (Face (iteratedBarycentricSubdivision r M)) = topInd G M := by
    intro M _ r₀ hr₀ heq
    refine le_antisymm ?_ ?_
    · have hanti := antitone_barycentricIndexSeq G M (show 2 * r₀ + 1 ≤ 2 * r + 1 by omega)
      simpa [heq] using hanti
    · simpa using topInd_le_barycentricIndexSeq G M (2 * r + 1)
  have hX := hstab (K ⊔ L) (le_max_left _ _) hrX
  have hK := hstab K ((le_max_left _ _).trans (le_max_right _ _)) hrK
  have hL := hstab L ((le_max_right _ _).trans (le_max_right _ _)) hrL
  have hunion := xind_union_le_of_isLowerSet (liftedFaceSubposet_sup_eq_top G K L r)
    (isLowerSet_liftedFaceSubposet G (le_sup_left : K ≤ K ⊔ L) r)
  rw [← xind_congr (liftedFaceSubposetIso G (le_sup_left : K ≤ K ⊔ L) r),
    ← xind_congr (liftedFaceSubposetIso G (le_sup_right : L ≤ K ⊔ L) r), hX, hK, hL] at hunion
  exact hunion

/-- Unrestricted Schwarz topological union inequality for arbitrary (not necessarily finite)
`G`-simplicial complexes over discrete groups `G`:
`topInd G (K ⊔ L) ≤ topInd G K + topInd G L + 1`. -/
theorem topInd_sup_le (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {V : Type v} [MulAction G V] (K L : AbstractSimplicialComplex V)
    [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction L G] :
    topInd G (K ⊔ L) ≤ topInd G K + topInd G L + 1 := by
  have hSub : ∀ {W : Type v} [MulAction G W] (A B : AbstractSimplicialComplex W)
      [A.IsSimplicialAction G] [B.IsSimplicialAction G], A = B → topInd G A = topInd G B := by
    rintro W _ A _ iA iB rfl
    exact Subsingleton.elim iA iB ▸ rfl
  have hsd : ∀ (M : AbstractSimplicialComplex V) [M.IsSimplicialAction G],
      topInd G (orderComplex (Face M)) = topInd G M := fun M _ ↦ by
    have heq : M.barycentricSubdivision = orderComplex (Face M) :=
      TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision_eq_orderComplex
        M.toPreAbstractSimplicialComplex
    exact (hSub (orderComplex (Face M)) M.barycentricSubdivision heq.symm).trans
      (topInd_barycentricSubdivision G M)
  rw [← hsd (K ⊔ L), ← hsd K, ← hsd L]
  have hcov := topInd_orderComplex_le_of_cover (G := G) (faceSubposetOfLe_sup_eq_top G K L)
  have hK : topInd G (orderComplex (faceSubposetOfLe G (le_sup_left : K ≤ K ⊔ L))) =
      topInd G (orderComplex (Face K)) :=
    le_antisymm
      (topInd_mono (EquivariantSimplicialMap.ofOrderHom
        (faceSubposetOfLeIso G (le_sup_left : K ≤ K ⊔ L)).toEquivariantOrderHom))
      (topInd_mono (EquivariantSimplicialMap.ofOrderHom
        (faceSubposetOfLeIso G (le_sup_left : K ≤ K ⊔ L)).symm.toEquivariantOrderHom))
  have hL : topInd G (orderComplex (faceSubposetOfLe G (le_sup_right : L ≤ K ⊔ L))) =
      topInd G (orderComplex (Face L)) :=
    le_antisymm
      (topInd_mono (EquivariantSimplicialMap.ofOrderHom
        (faceSubposetOfLeIso G (le_sup_right : L ≤ K ⊔ L)).toEquivariantOrderHom))
      (topInd_mono (EquivariantSimplicialMap.ofOrderHom
        (faceSubposetOfLeIso G (le_sup_right : L ≤ K ⊔ L)).symm.toEquivariantOrderHom))
  rwa [hK, hL] at hcov

/-! ### Graph-product complex and the chromatic gap between `sind` and `xind` -/

/-- Scoped left-translation `G`-action `g • (w, h) = (w, g * h)` on `W × G`. -/
scoped instance instProdRightTranslationMulAction {W G : Type*} [Monoid G] :
    MulAction G (W × G) where
  smul g x := (x.1, g * x.2)
  one_smul x := Prod.ext rfl (one_mul x.2)
  mul_smul g₁ g₂ x := Prod.ext rfl (mul_assoc g₁ g₂ x.2)

@[simp]
theorem prodRightTranslation_smul_fst {W G : Type*} [Monoid G] (g : G) (x : W × G) :
    (g • x).1 = x.1 :=
  rfl

@[simp]
theorem prodRightTranslation_smul_snd {W G : Type*} [Monoid G] (g : G) (x : W × G) :
    (g • x).2 = g * x.2 :=
  rfl

/-- One-dimensional abstract simplicial complex `Γ × G` on `W × G` whose edges connect `(u, h₁)`
and `(v, h₂)` whenever `Γ.Adj u v`. -/
def graphProductComplex {W : Type*} (Γ : SimpleGraph W) (G : Type*) :
    AbstractSimplicialComplex (W × G) where
  faces := { σ : Finset (W × G) |
    σ.Nonempty ∧ σ.card ≤ 2 ∧ ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → Γ.Adj x.1 y.1 }
  isRelLowerSet_faces := by
    rintro σ ⟨hσ_ne, hσ_card, hσ_adj⟩
    exact ⟨hσ_ne, fun τ hτ_sub hτ_ne ↦
      ⟨hτ_ne, (Finset.card_le_card hτ_sub).trans hσ_card,
        fun x hx y hy hxy ↦ hσ_adj x (hτ_sub hx) y (hτ_sub hy) hxy⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp, fun x hx y hy hxy ↦
    False.elim (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))⟩

@[simp]
theorem mem_graphProductComplex_iff {W : Type*} {Γ : SimpleGraph W} {G : Type*}
    {σ : Finset (W × G)} :
    σ ∈ graphProductComplex Γ G ↔
      σ.Nonempty ∧ σ.card ≤ 2 ∧ ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → Γ.Adj x.1 y.1 :=
  Iff.rfl

/-- Simplicial `G`-action on `graphProductComplex Γ G` by left translation on the `G`-coordinate. -/
instance instIsSimplicialActionGraphProductComplex {W : Type*} (Γ : SimpleGraph W) (G : Type*)
    [Group G] : (graphProductComplex Γ G).IsSimplicialAction G where
  smul_mem g σ hσ := by
    rw [mem_graphProductComplex_iff] at hσ ⊢
    refine ⟨hσ.1.map, by simpa using hσ.2.1, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
    exact hσ.2.2 x₀ hx₀ y₀ hy₀ fun heq ↦ hxy (congrArg (g • ·) heq)

/-- Freeness of the induced `G`-action on `Face (graphProductComplex Γ G)`. -/
theorem isFreeAction_graphProductComplex_face {W : Type*} (Γ : SimpleGraph W) (G : Type*)
    [Group G] : IsFreeAction G (Face (graphProductComplex Γ G)) := by
  intro g σ hgσ
  have hσ := mem_graphProductComplex_iff.mp σ.2
  obtain ⟨x, hx⟩ := hσ.1
  have hgx : g • x ∈ σ.1 := by
    have hm : g • x ∈ (g • σ).1 := Finset.mem_map_of_mem _ hx
    rwa [hgσ] at hm
  have heq : g • x = x := by
    by_contra hne
    exact Γ.loopless.irrefl x.1 (hσ.2.2 (g • x) hgx x hx hne)
  exact mul_right_cancel ((congrArg Prod.snd heq).trans (one_mul x.2).symm)

/-- Characterization of `sind G (graphProductComplex Γ G) ≤ m` by `(m + 1)`-colorability of `Γ`
for any nontrivial group `G`. -/
theorem sind_graphProductComplex_le_iff_colorable {W : Type*} (Γ : SimpleGraph W) (G : Type*)
    [Group G] [Nontrivial G] (m : ℕ) :
    sind G (graphProductComplex Γ G) ≤ (m : ℕ∞) ↔ Γ.Colorable (m + 1) := by
  classical
  rw [sind_le_natCast_iff]
  constructor
  · rintro ⟨Φ⟩
    refine ⟨SimpleGraph.Coloring.mk (fun w ↦ (Φ (w, 1)).val) ?_⟩
    intro u v hadj hval
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    let g₁ : G := (Φ (u, 1)).sign
    let g₂ : G := (Φ (v, 1)).sign
    let h : G := x * g₁ * g₂⁻¹
    have hvh_eq : (v, h) = h • ((v, 1) : W × G) := Prod.ext rfl (mul_one h).symm
    have hΦ_vh : Φ (v, h) = ⟨x * g₁, (Φ (u, 1)).val⟩ := by
      rw [hvh_eq, Φ.map_smul]
      ext
      · change h * g₂ = x * g₁
        simp [h, mul_assoc]
      · simp [hval]
    have hΦ_u1 : Φ (u, 1) = ⟨g₁, (Φ (u, 1)).val⟩ := CrossTarget.ext rfl rfl
    let σ : Finset (W × G) := {(u, 1), (v, h)}
    have hσ : σ ∈ graphProductComplex Γ G := by
      rw [mem_graphProductComplex_iff]
      refine ⟨Finset.insert_nonempty _ _, Finset.card_le_two, fun a ha b hb hab ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (hab rfl)
      · rw [Finset.mem_singleton.mp hb']
        exact hadj
      · rw [Finset.mem_singleton.mp ha']
        exact hadj.symm
      · exact False.elim (hab ((Finset.mem_singleton.mp ha').trans
          (Finset.mem_singleton.mp hb').symm))
    have hinj := (mem_orderComplex_crossTarget_iff.mp (Φ.image_mem hσ)).2
    have heq : Φ (v, h) = Φ (u, 1) := hinj
      (Finset.mem_image_of_mem Φ (by simp [σ]))
      (Finset.mem_image_of_mem Φ (by simp [σ]))
      (by rw [hΦ_vh, hΦ_u1])
    rw [hΦ_vh, hΦ_u1] at heq
    have hsign : x * g₁ = 1 * g₁ := by simpa using congrArg CrossTarget.sign heq
    exact hx (mul_right_cancel hsign)
  · rintro ⟨C⟩
    refine ⟨{
      toFun := fun p ↦ ⟨p.2, C p.1⟩
      map_face' := fun σ hσ ↦ by
        have hEq : @Finset.image (W × G) (CrossTarget G m) (Classical.decEq _)
            (fun p : W × G ↦ (⟨p.2, C p.1⟩ : CrossTarget G m)) σ =
            σ.image (fun p : W × G ↦ (⟨p.2, C p.1⟩ : CrossTarget G m)) := by
          ext q; simp [@Finset.mem_image (W × G) (CrossTarget G m) (Classical.decEq _)]
        rw [hEq, mem_orderComplex_crossTarget_iff]
        have hσ' := mem_graphProductComplex_iff.mp hσ
        refine ⟨hσ'.1.image _, fun a ha b hb hval ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        by_cases hxy : x = y
        · rw [hxy]
        · exact False.elim (C.valid (hσ'.2.2 x hx y hy hxy) hval)
      map_smul' := fun g p ↦ rfl }⟩

/-- Exact formula `sind G (graphProductComplex Γ G) + 1 = Γ.chromaticNumber` for any nonempty
graph `Γ` and nontrivial group `G`. -/
theorem sind_graphProductComplex_add_one_eq_chromaticNumber {W : Type*} [Nonempty W]
    (Γ : SimpleGraph W) (G : Type*) [Group G] [Nontrivial G] :
    sind G (graphProductComplex Γ G) + 1 = Γ.chromaticNumber := by
  rcases eq_top_or_lt_top Γ.chromaticNumber with htop | hlt
  · have hsind_top : sind G (graphProductComplex Γ G) = ⊤ := by
      by_contra hne
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      have hcol : Γ.Colorable (m + 1) :=
        (sind_graphProductComplex_le_iff_colorable Γ G m).mp hm.symm.le
      have hle := hcol.chromaticNumber_le
      simp [htop] at hle
    rw [hsind_top, top_add, htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    have hcol_k : Γ.Colorable k := SimpleGraph.chromaticNumber_le_iff_colorable.mp hk.symm.le
    have hk_pos : 0 < k := by
      have hpos : 0 < Γ.chromaticNumber := hcol_k.chromaticNumber_pos
      rwa [← hk, Nat.cast_pos] at hpos
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    have hsind_eq : sind G (graphProductComplex Γ G) = (m : ℕ∞) := by
      refine le_antisymm ((sind_graphProductComplex_le_iff_colorable Γ G m).mpr hcol_k) ?_
      rw [sind_def]
      refine le_iInf₂ fun l hl ↦ Nat.cast_le.mpr ?_
      have hcol_l : Γ.Colorable (l + 1) :=
        (sind_graphProductComplex_le_iff_colorable Γ G l).mp ((sind_le_natCast_iff l).mpr hl)
      have hle : ((m + 1 : ℕ) : ℕ∞) ≤ ((l + 1 : ℕ) : ℕ∞) := hk.trans_le hcol_l.chromaticNumber_le
      exact Nat.succ_le_succ_iff.mp (Nat.cast_le.mp hle)
    rw [hsind_eq, ← hk]
    rfl

/-- On the complete graph `K_{n+1}`, `sind G (graphProductComplex (K_{n+1}) G) = n` for any
nontrivial group `G`. -/
@[simp]
theorem sind_graphProductComplex_completeGraph (G : Type*) [Group G] [Nontrivial G] (n : ℕ) :
    sind G (graphProductComplex (SimpleGraph.completeGraph (Fin (n + 1))) G) = (n : ℕ∞) := by
  have hchr := sind_graphProductComplex_add_one_eq_chromaticNumber
    (SimpleGraph.completeGraph (Fin (n + 1))) G
  rw [SimpleGraph.completeGraph_eq_top, SimpleGraph.chromaticNumber_top, Fintype.card_fin] at hchr
  have hne : sind G (graphProductComplex (⊤ : SimpleGraph (Fin (n + 1))) G) ≠ ⊤ := fun htop ↦ by
    rw [htop, top_add] at hchr
    simp only [Nat.cast_add, Nat.cast_one] at hchr
    rw [← Nat.cast_one, ← Nat.cast_add] at hchr
    exact (ENat.natCast_lt_top (n + 1)).ne hchr.symm
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  rw [SimpleGraph.completeGraph_eq_top, ← hk]
  rw [← hk, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at hchr
  congr 1
  omega

/-- The face poset of `graphProductComplex Γ G` has height at most `1`. -/
theorem posetHeight_face_graphProductComplex_le_one {W : Type*} (Γ : SimpleGraph W) (G : Type*) :
    posetHeight (Face (graphProductComplex Γ G)) ≤ 1 := by
  refine posetHeight_le_iff.mpr fun s ↦ ?_
  have hlen : s.length ≤ 1 := by
    by_contra hgt
    let i₀ : Fin (s.length + 1) := ⟨0, by omega⟩
    let i₁ : Fin (s.length + 1) := ⟨1, by omega⟩
    let i₂ : Fin (s.length + 1) := ⟨2, by omega⟩
    have h01 : (s i₀).1 ⊂ (s i₁).1 := s.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have h12 : (s i₁).1 ⊂ (s i₂).1 := s.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hc0 : 1 ≤ (s i₀).1.card := Finset.card_pos.mpr (s i₀).2.1
    have hc01 : (s i₀).1.card < (s i₁).1.card := Finset.card_lt_card h01
    have hc12 : (s i₁).1.card < (s i₂).1.card := Finset.card_lt_card h12
    have hc2 : (s i₂).1.card ≤ 2 := (s i₂).2.2.1
    omega
  exact_mod_cast hlen

/-- The face poset of `graphProductComplex Γ G` has cross-index at most `1`. -/
theorem xind_face_graphProductComplex_le_one {W : Type*} (Γ : SimpleGraph W) (G : Type*)
    [Group G] : xind G (Face (graphProductComplex Γ G)) ≤ 1 :=
  (xind_le_posetHeight (isFreeAction_graphProductComplex_face Γ G)).trans
    (posetHeight_face_graphProductComplex_le_one Γ G)

/-- The geometric realization of `graphProductComplex Γ G` has equivariant topological index at
most `1`. -/
theorem topInd_graphProductComplex_le_one {W : Type*} (Γ : SimpleGraph W) (G : Type u)
    [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    topInd G (graphProductComplex Γ G) ≤ 1 :=
  (topInd_le_xind_face G (graphProductComplex Γ G)).trans
    (xind_face_graphProductComplex_le_one Γ G)

/-- Every simplex of `graphProductComplex Γ G` has dimension at most `1`. -/
theorem dimension_graphProductComplex_le_one {W : Type*} (Γ : SimpleGraph W) (G : Type*) :
    (graphProductComplex Γ G).dimension ≤ (1 : WithBot ℕ∞) := by
  rw [AbstractSimplicialComplex.dimension_le_iff]
  intro σ hσ
  exact_mod_cast Nat.sub_le_sub_right (mem_graphProductComplex_iff.mp hσ).2.1 1

/-- For every nontrivial group `G` and `n : ℕ`, there exists a free `G`-simplicial complex `K`
satisfying `sind G K = n` while `xind G (Face K) ≤ 1`. -/
theorem exists_free_complex_sind_eq_and_xind_face_le_one (G : Type u) [Group G] [Nontrivial G]
    (n : ℕ) :
    ∃ (V : Type u) (_ : MulAction G V) (K : AbstractSimplicialComplex V)
      (_ : K.IsSimplicialAction G),
      IsFreeAction G (Face K) ∧ sind G K = (n : ℕ∞) ∧ xind G (Face K) ≤ 1 :=
  ⟨Fin (n + 1) × G, inferInstance,
    graphProductComplex (SimpleGraph.completeGraph (Fin (n + 1))) G, inferInstance,
    isFreeAction_graphProductComplex_face _ G,
    sind_graphProductComplex_completeGraph G n,
    xind_face_graphProductComplex_le_one _ G⟩

/-- For every nontrivial group `G` and `n : ℕ`, there exists a free `G`-simplicial complex `K`
of dimension at most `1` satisfying `sind G K = n` (exceeding `dim K` whenever `2 ≤ n`). -/
theorem exists_free_complex_sind_eq_and_dimension_le_one (G : Type u) [Group G] [Nontrivial G]
    (n : ℕ) :
    ∃ (V : Type u) (_ : MulAction G V) (K : AbstractSimplicialComplex V)
      (_ : K.IsSimplicialAction G),
      IsFreeAction G (Face K) ∧ sind G K = (n : ℕ∞) ∧ K.dimension ≤ (1 : WithBot ℕ∞) :=
  ⟨Fin (n + 1) × G, inferInstance,
    graphProductComplex (SimpleGraph.completeGraph (Fin (n + 1))) G, inferInstance,
    isFreeAction_graphProductComplex_face _ G,
    sind_graphProductComplex_completeGraph G n,
    dimension_graphProductComplex_le_one _ G⟩

/-! ### Partition characterization of `sind (orderComplex P)` and comparison with `xind P` -/

private lemma disjoint_subMulAction_iff' {G P : Type*} [SMul G P] {A B : SubMulAction G P} :
    Disjoint A B ↔ ∀ x : P, ¬ (x ∈ A ∧ x ∈ B) := by
  rw [disjoint_iff]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ SetLike.ext fun x ↦ ⟨fun hx ↦ (h x hx).elim, False.elim⟩⟩
  have hbot : x ∈ (⊥ : SubMulAction G P) := h ▸ hx
  exact hbot

/-- Threshold partition characterization of `sind G (orderComplex P)`:
`sind G (orderComplex P) ≤ m` holds iff `P` admits a pairwise-disjoint `G`-invariant partition
`A_0 ⊔ ... ⊔ A_m = ⊤` into blocks of cross-index `0`. -/
theorem sind_orderComplex_le_natCast_iff_partition (G P : Type*) [Preorder P] [Group G]
    [MulAction G P] (m : ℕ) :
    sind G (orderComplex P) ≤ (m : ℕ∞) ↔
      ∃ A : Fin (m + 1) → SubMulAction G P,
        (⨆ i, A i) = ⊤ ∧ Pairwise (Disjoint on A) ∧ ∀ i, xind G (A i) = 0 := by
  classical
  refine ⟨fun hle ↦ ?_, fun ⟨A, hcov, hdisj, hx0⟩ ↦ ?_⟩
  · obtain ⟨Φ⟩ := (sind_le_natCast_iff m).mp hle
    let A : Fin (m + 1) → SubMulAction G P := fun i ↦
      { carrier := { p : P | (Φ p).val = i }
        smul_mem' := fun g p hp ↦ by
          change (Φ (g • p)).val = i
          rw [Φ.map_smul, CrossTarget.smul_val]
          exact hp }
    refine ⟨A, SetLike.ext fun p ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp only [SubMulAction.mem_iSup]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(Φ p).val, rfl⟩⟩
    · rw [Function.onFun, disjoint_subMulAction_iff']
      exact fun p ⟨hpi, hpj⟩ ↦ hij (hpi.symm.trans hpj)
    · refine xind_eq_zero_iff_exists_constSign.mpr
        ⟨fun p ↦ (Φ p.1).sign, fun x y hxy ↦ ?_, fun g x ↦ ?_⟩
      · have hmem : ({x.1, y.1} : Finset P) ∈ orderComplex P :=
          (TauCeti.AbstractSimplicialComplex.pair_mem_orderComplex_iff x.1 y.1).mpr (Or.inl hxy)
        have hinj := (mem_orderComplex_crossTarget_iff.mp (Φ.image_mem hmem)).2
        have hval_eq : (Φ x.1).val = (Φ y.1).val := x.2.trans y.2.symm
        exact congrArg CrossTarget.sign (hinj
          (Finset.mem_image_of_mem Φ (by simp))
          (Finset.mem_image_of_mem Φ (by simp)) hval_eq)
      · change (Φ (g • x.1)).sign = g • (Φ x.1).sign
        rw [Φ.map_smul, CrossTarget.smul_sign]
  · have hs : ∀ i, ∃ s : A i → G, (∀ ⦃x y : A i⦄, x ≤ y → s x = s y) ∧
        ∀ (g : G) (x : A i), s (g • x) = g • s x :=
      fun i ↦ xind_eq_zero_iff_exists_constSign.mp (hx0 i)
    choose s hs_const hs_smul using hs
    have hex_i : ∀ p : P, ∃ i : Fin (m + 1), p ∈ A i :=
      fun p ↦ SubMulAction.mem_iSup.mp (hcov ▸ trivial : p ∈ ⨆ i, A i)
    let idx : P → Fin (m + 1) := fun p ↦ Classical.choose (hex_i p)
    have hidx_mem : ∀ p : P, p ∈ A (idx p) := fun p ↦ Classical.choose_spec (hex_i p)
    have hidx_uniq : ∀ {p : P} {i : Fin (m + 1)}, p ∈ A i → idx p = i := fun {p i} hpi ↦ by
      by_contra hne
      exact disjoint_subMulAction_iff'.mp (hdisj hne) p ⟨hidx_mem p, hpi⟩
    have hidx_smul : ∀ (g : G) (p : P), idx (g • p) = idx p := fun g p ↦
      hidx_uniq ((A (idx p)).smul_mem g (hidx_mem p))
    have hs_congr : ∀ {i j : Fin (m + 1)} (hij : i = j) {p : P}
        (hpi : p ∈ A i) (hpj : p ∈ A j), s i ⟨p, hpi⟩ = s j ⟨p, hpj⟩ := by
      rintro i _ rfl p hpi hpj; rfl
    let Φfun : P → CrossTarget G m := fun p ↦ ⟨s (idx p) ⟨p, hidx_mem p⟩, idx p⟩
    refine (sind_le_natCast_iff m).mpr ⟨{
      toFun := Φfun
      map_face' := fun σ hσ ↦ by
        have hEq : @Finset.image P (CrossTarget G m) (Classical.decEq _) Φfun σ =
            σ.image Φfun := by
          ext q; simp [@Finset.mem_image P (CrossTarget G m) (Classical.decEq _)]
        rw [hEq, mem_orderComplex_crossTarget_iff]
        have hσ_ne := (TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp hσ).1
        refine ⟨hσ_ne.image Φfun, fun a ha b hb hval ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        change idx x = idx y at hval
        have hy_mem : y ∈ A (idx x) := hval ▸ hidx_mem y
        have hsign : s (idx x) ⟨x, hidx_mem x⟩ = s (idx y) ⟨y, hidx_mem y⟩ := by
          have h1 : s (idx x) ⟨x, hidx_mem x⟩ = s (idx x) ⟨y, hy_mem⟩ := by
            rcases TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hσ hx hy with
              hle | hge
            · exact hs_const (idx x) hle
            · exact (hs_const (idx x) hge).symm
          exact h1.trans (hs_congr hval hy_mem (hidx_mem y))
        exact CrossTarget.ext hsign hval
      map_smul' := fun g p ↦ by
        have heq := hidx_smul g p
        have hgp_mem : g • p ∈ A (idx p) := (A (idx p)).smul_mem g (hidx_mem p)
        exact CrossTarget.ext
          ((hs_congr heq (hidx_mem (g • p)) hgp_mem).trans (hs_smul (idx p) g ⟨p, hidx_mem p⟩))
          heq }⟩

/-- Exact partition characterization of `sind G (orderComplex P) = m`: `m` is the smallest
nonnegative integer admitting a `G`-invariant partition `A_0 ⊔ ... ⊔ A_m = ⊤` into cross-index-`0`
blocks. -/
theorem sind_orderComplex_eq_natCast_iff_partition (G P : Type*) [Preorder P] [Group G]
    [MulAction G P] (m : ℕ) :
    sind G (orderComplex P) = (m : ℕ∞) ↔
      (∃ A : Fin (m + 1) → SubMulAction G P,
        (⨆ i, A i) = ⊤ ∧ Pairwise (Disjoint on A) ∧ ∀ i, xind G (A i) = 0) ∧
        ∀ k < m, ¬ ∃ B : Fin (k + 1) → SubMulAction G P,
          (⨆ i, B i) = ⊤ ∧ Pairwise (Disjoint on B) ∧ ∀ i, xind G (B i) = 0 := by
  have hen : sind G (orderComplex P) = (m : ℕ∞) ↔
      sind G (orderComplex P) ≤ (m : ℕ∞) ∧
        ∀ k < m, ¬ sind G (orderComplex P) ≤ (k : ℕ∞) := by
    refine ⟨fun h ↦ ⟨h.le, fun k hk hle ↦ hk.not_ge (Nat.cast_le.mp (h ▸ hle))⟩,
      fun ⟨hle, hmin⟩ ↦ ?_⟩
    by_cases htop : sind G (orderComplex P) = ⊤
    · simp [htop] at hle
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn] at hle hmin ⊢
    rcases eq_or_lt_of_le (Nat.cast_le.mp hle) with rfl | hlt
    · rfl
    · exact False.elim (hmin n hlt le_rfl)
  rw [hen, sind_orderComplex_le_natCast_iff_partition G P m]
  refine and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ ?_
  rw [sind_orderComplex_le_natCast_iff_partition G P k]

private def restrictSubMulAction' {G P : Type*} [SMul G P] (Q A : SubMulAction G P) :
    SubMulAction G Q where
  carrier := { x : Q | x.1 ∈ A }
  smul_mem' g _ hx := A.smul_mem g hx

private def restrictSubMulActionIso' {G P : Type*} [Preorder P] [SMul G P]
    {Q A : SubMulAction G P} (h : A ≤ Q) :
    EquivariantOrderIso G (restrictSubMulAction' Q A) A where
  toOrderIso :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, h x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  map_smul' _ _ := rfl

private lemma xind_iSup_zero_blocks_le {G : Type*} {P : Type v} [Preorder P] [Group G]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] (c : ℕ)
    (hstep : ∀ {Q : Type v} [Preorder Q] [MulAction G Q] [CovariantClass G Q (· • ·) (· ≤ ·)]
      {X Y : SubMulAction G Q}, X ⊔ Y = ⊤ → xind G Y = 0 → xind G Q ≤ xind G X + (c : ℕ∞))
    {m : ℕ} (A : Fin (m + 1) → SubMulAction G P) (hcov : (⨆ i, A i) = ⊤)
    (hx0 : ∀ i, xind G (A i) = 0) :
    xind G P ≤ (c : ℕ∞) * (m : ℕ∞) := by
  have hrec : ∀ (k : ℕ) (hk : k ≤ m),
      xind G (⨆ j : Fin (k + 1), A ⟨j.1, by omega⟩ : SubMulAction G P) ≤
        (c : ℕ∞) * (k : ℕ∞) := by
    intro k hk
    induction k with
    | zero =>
        have h0 : (⨆ j : Fin 1, A ⟨j.1, by omega⟩) = A 0 := by
          refine SetLike.ext fun x ↦ ?_
          simp only [SubMulAction.mem_iSup]
          refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hx ↦ ⟨0, hx⟩⟩
          have hj0 : (⟨j.1, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (Subsingleton.elim j 0 ▸ rfl)
          exact hj0 ▸ hj
        rw [h0, hx0 0]
        simp
    | succ k ih =>
        let prev : SubMulAction G P := ⨆ j : Fin (k + 1), A ⟨j.1, by omega⟩
        let next : SubMulAction G P := A ⟨k + 1, by omega⟩
        have hsup_eq : (⨆ j : Fin (k + 2), A ⟨j.1, by omega⟩) = prev ⊔ next := by
          refine SetLike.ext fun x ↦ ?_
          change (x ∈ ⨆ j : Fin (k + 2), A ⟨j.1, by omega⟩) ↔ x ∈ prev ∨ x ∈ next
          simp only [prev, next, SubMulAction.mem_iSup]
          constructor
          · rintro ⟨j, hj⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hlt | heq
            · exact Or.inl ⟨⟨j.1, hlt⟩, hj⟩
            · exact Or.inr (by convert hj using 2; exact Fin.ext heq.symm)
          · rintro (⟨j, hj⟩ | hnext)
            · exact ⟨j.castSucc, hj⟩
            · exact ⟨Fin.last (k + 1), hnext⟩
        have hcov_sub : restrictSubMulAction' (prev ⊔ next) prev ⊔
            restrictSubMulAction' (prev ⊔ next) next = ⊤ :=
          SetLike.ext fun x ↦ iff_true_intro x.2
        have hnext0 : xind G (restrictSubMulAction' (prev ⊔ next) next) = 0 := by
          rw [xind_congr (restrictSubMulActionIso' le_sup_right), hx0 ⟨k + 1, by omega⟩]
        have hprev_eq : xind G (restrictSubMulAction' (prev ⊔ next) prev) = xind G prev :=
          xind_congr (restrictSubMulActionIso' le_sup_left)
        have hle := hstep hcov_sub hnext0
        rw [hprev_eq, ← hsup_eq] at hle
        calc
          xind G ↥(⨆ j : Fin (k + 2), A ⟨j.1, by omega⟩) ≤ xind G prev + (c : ℕ∞) := hle
          _ ≤ (c : ℕ∞) * (k : ℕ∞) + (c : ℕ∞) := add_le_add (ih (by omega)) le_rfl
          _ = (c : ℕ∞) * ((k + 1 : ℕ) : ℕ∞) := by
              rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hfinal := hrec m le_rfl
  have htop_eq : (⨆ j : Fin (m + 1), A ⟨j.1, by omega⟩) = ⊤ := hcov
  rwa [htop_eq, xind_subMulAction_top] at hfinal

/-- For any group `G` with `ENat.card G = 2`, the cross-index of a `G`-poset `P` coincides with
the simplicial index `sind G (orderComplex P)`. -/
theorem xind_eq_sind_of_card_eq_two {G : Type*} {P : Type v} [Preorder P] [Group G]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] (hG : ENat.card G = 2) :
    xind G P = sind G (orderComplex P) := by
  refine le_antisymm ?_ (sind_orderComplex_le_xind G P)
  rcases eq_top_or_lt_top (sind G (orderComplex P)) with htop | hlt
  · rw [htop]
    exact le_top
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    obtain ⟨A, hcov, _, hx0⟩ :=
      (sind_orderComplex_le_natCast_iff_partition G P m).mp hm.symm.le
    have hle := xind_iSup_zero_blocks_le 1
      (fun hcov' hY0 ↦ by
        have h1 := xind_union_le_of_card_eq_two hG hcov'
        simpa [hY0] using h1) A hcov hx0
    have h1 : ((1 : ℕ) : ℕ∞) = 1 := rfl
    rwa [h1, one_mul, hm] at hle

/-- Over `Multiplicative (ZMod 2)`, `xind (Multiplicative (ZMod 2)) P` equals
`sind (Multiplicative (ZMod 2)) (orderComplex P)`. -/
theorem xind_eq_sind_zmod_two (P : Type*) [Preorder P] [MulAction (Multiplicative (ZMod 2)) P]
    [CovariantClass (Multiplicative (ZMod 2)) P (· • ·) (· ≤ ·)] :
    xind (Multiplicative (ZMod 2)) P = sind (Multiplicative (ZMod 2)) (orderComplex P) := by
  have hcard : ENat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [ENat.card_congr Multiplicative.toAdd, ENat.card_eq_coe_fintype_card, ZMod.card]
    rfl
  exact xind_eq_sind_of_card_eq_two hcard

/-- General upper bound `xind G P ≤ 2 * sind G (orderComplex P)` for every `G`-poset `P`. -/
theorem xind_le_two_mul_sind (G : Type*) (P : Type v) [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] :
    xind G P ≤ 2 * sind G (orderComplex P) := by
  rcases eq_top_or_lt_top (sind G (orderComplex P)) with htop | hlt
  · rw [htop, ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0)]
    exact le_top
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    obtain ⟨A, hcov, _, hx0⟩ :=
      (sind_orderComplex_le_natCast_iff_partition G P m).mp hm.symm.le
    have hle := xind_iSup_zero_blocks_le 2
      (fun hcov' hY0 ↦ by
        have h1 := xind_union_le_two_mul hcov'
        simpa [hY0] using h1) A hcov hx0
    have h2 : ((2 : ℕ) : ℕ∞) = 2 := rfl
    rwa [h2, hm] at hle

/-- Two-sided sandwich `⌈k / 2⌉ ≤ sind G (orderComplex P) ≤ xind G P` when `xind G P = k`. -/
theorem nat_ceil_half_xind_le_sind {G : Type*} {P : Type v} [Preorder P] [Group G]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] {k : ℕ}
    (hx : xind G P = (k : ℕ∞)) :
    (((k + 1) / 2 : ℕ) : ℕ∞) ≤ sind G (orderComplex P) ∧
      sind G (orderComplex P) ≤ xind G P := by
  have hsind_le : sind G (orderComplex P) ≤ xind G P := sind_orderComplex_le_xind G P
  refine ⟨?_, hsind_le⟩
  have hsind_ne : sind G (orderComplex P) ≠ ⊤ := fun htop ↦ by
    simp [htop, hx] at hsind_le
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hsind_ne
  have h2m : (k : ℕ∞) ≤ ((2 * m : ℕ) : ℕ∞) := by
    have hle := xind_le_two_mul_sind G P
    rwa [hx, ← hm, ← Nat.cast_two, ← Nat.cast_mul] at hle
  have hkm : k ≤ 2 * m := Nat.cast_le.mp h2m
  rw [← hm]
  exact Nat.cast_le.mpr (by omega)

/-- Equivalence `sind G (orderComplex P) = ⊤ ↔ xind G P = ⊤` for any `G`-poset `P`. -/
theorem sind_orderComplex_eq_top_iff_xind_eq_top (G : Type*) (P : Type v) [Preorder P] [Group G]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] :
    sind G (orderComplex P) = ⊤ ↔ xind G P = ⊤ := by
  refine ⟨fun htop ↦ top_le_iff.mp (htop ▸ sind_orderComplex_le_xind G P), fun htop ↦ ?_⟩
  have hle := xind_le_two_mul_sind G P
  rw [htop, top_le_iff] at hle
  by_contra hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hm, ← Nat.cast_two, ← Nat.cast_mul] at hle
  exact (ENat.natCast_lt_top (2 * m)).ne hle

end Papers.arxiv_2605_12909
