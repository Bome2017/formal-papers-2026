module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Narayanan, Tamon Stephen, "A note
   on the exact partition polytope of Frieze and Teng", arXiv:2605.26505,
   https://arxiv.org/abs/2605.26505. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26505.Polytope
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# 1-Skeleton Graph and Vertex Degree of $\mathcal{H}$-Polytopes

Formalization of the 1-skeleton graph (`skeletonAdj`, `skeletonGraph`) of an $\mathcal{H}$-polytope
`GeomHPolytope F d`, characterization of edges via common active constraints, and the equivalence
between simplicity (every vertex lying on $d$ facets) and $d$-regularity of the 1-skeleton.

## Main declarations

- `skeletonAdj`, `skeletonGraph`, `instFintypeSkeletonNeighborSet`: 1-skeleton adjacency, simple
  graph on `polytopeVertices P`, and finiteness of vertex neighborhoods.
- `skeletonAdj_iff_faceSet_eq_segment`, `skeletonAdj_of_finrank_faceSet_eq_one`: edge
  characterizations via active constraint intersections and 1-dimensional faces.
- `skeletonGraph_degree_eq_of_card_activeFacets_eq`,
  `card_activeFacets_eq_of_skeletonGraph_degree_le`,
  `skeletonGraph_degree_eq_iff_card_activeFacets_eq`: at any vertex whose active constraints are
  irredundant facets of a bounded full-dimensional $\mathcal{H}$-polytope, vertex degree in
  `skeletonGraph P` equals $d$ if and only if $d$ constraints are active.
- `skeletonGraph_degree_eq_polytopeDim_of_isSimpleHPolytope`,
  `isSimpleHPolytope_iff_forall_skeletonGraph_degree_eq`: equivalence between `IsSimpleHPolytope P`
  and $\mathrm{polytopeDim}(P)$-regularity of `skeletonGraph P`.

## Source correspondence

- `main_1_.tex` (`arXiv:2605.26505v1`): Section 2 (line 152) and
  Section 3.1 (line 501).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_26505

section Skeleton

variable {F : Type*} {d : ℕ}

/-- Adjacency in the 1-skeleton of `P`: `u` and `v` are distinct vertices whose closed segment
is an extreme subset (1-dimensional face) of `P.carrier`. -/
def skeletonAdj (P : GeomHPolytope F d) (u v : Fin d → ℝ) : Prop :=
  u ∈ polytopeVertices P ∧ v ∈ polytopeVertices P ∧ u ≠ v ∧ IsExtreme ℝ P.carrier (segment ℝ u v)

lemma skeletonAdj_def (P : GeomHPolytope F d) (u v : Fin d → ℝ) :
    skeletonAdj P u v =
      (u ∈ polytopeVertices P ∧ v ∈ polytopeVertices P ∧ u ≠ v ∧
        IsExtreme ℝ P.carrier (segment ℝ u v)) := by rfl

@[simp, grind =]
lemma skeletonAdj_iff {P : GeomHPolytope F d} {u v : Fin d → ℝ} :
    skeletonAdj P u v ↔
      u ∈ polytopeVertices P ∧ v ∈ polytopeVertices P ∧ u ≠ v ∧
        IsExtreme ℝ P.carrier (segment ℝ u v) := Iff.rfl

/-- The 1-skeleton simple graph on the vertices of an $\mathcal{H}$-polytope `P`. -/
def skeletonGraph (P : GeomHPolytope F d) : SimpleGraph (polytopeVertices P) where
  Adj u v := skeletonAdj P u.1 v.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, by rw [segment_symm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

@[simp, grind =]
lemma skeletonGraph_adj {P : GeomHPolytope F d} {u v : polytopeVertices P} :
    (skeletonGraph P).Adj u v ↔ skeletonAdj P u.1 v.1 := Iff.rfl

/-- Every vertex neighbor set in `skeletonGraph P` is finite when `F` is finite. -/
noncomputable instance instFintypeSkeletonNeighborSet [Fintype F] (P : GeomHPolytope F d)
    (v : polytopeVertices P) : Fintype ((skeletonGraph P).neighborSet v) := by
  classical
  exact Fintype.ofFinite _

private lemma activeFacets_midpoint_eq_inter [Fintype F] [DecidableEq F] {P : GeomHPolytope F d}
    {u v : Fin d → ℝ} (hu : u ∈ P.carrier) (hv : v ∈ P.carrier) :
    P.activeFacets ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) =
      P.activeFacets u ∩ P.activeFacets v := by
  ext f
  simp only [GeomHPolytope.mem_activeFacets_iff, Finset.mem_inter, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have h1 := GeomHPolytope.mem_carrier_iff.mp hu f
  have h2 := GeomHPolytope.mem_carrier_iff.mp hv f
  constructor
  · intro h
    refine ⟨by linarith, by linarith⟩
  · rintro ⟨hfu, hfv⟩
    linarith

private lemma faceSet_eq_segment_of_isExtreme [Fintype F] [DecidableEq F] {P : GeomHPolytope F d}
    {u v : Fin d → ℝ} (hu : u ∈ polytopeVertices P) (hv : v ∈ polytopeVertices P)
    (hext : IsExtreme ℝ P.carrier (segment ℝ u v)) :
    P.faceSet (P.activeFacets u ∩ P.activeFacets v) = segment ℝ u v := by
  have huP : u ∈ P.carrier := (mem_polytopeVertices_iff.mp hu).1
  have hvP : v ∈ P.carrier := (mem_polytopeVertices_iff.mp hv).1
  have hfinF : Finite F := Finite.of_fintype F
  refine Set.Subset.antisymm (fun y hy ↦ ?_) ?_
  · have hyP : y ∈ P.carrier := P.faceSet_subset_carrier _ hy
    set m : Fin d → ℝ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hmP : m ∈ P.carrier :=
      P.convex_carrier huP hvP (by norm_num) (by norm_num) (by norm_num)
    have hm_seg : m ∈ segment ℝ u v :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_act : P.activeFacets m = P.activeFacets u ∩ P.activeFacets v :=
      activeFacets_midpoint_eq_inter huP hvP
    set w : Fin d → ℝ := y - m
    have hw_act : ∀ f ∈ P.activeFacets m, P.normal f ⬝ᵥ w = 0 := fun f hf ↦ by
      rw [hm_act] at hf
      have hfu : P.normal f ⬝ᵥ u = P.bound f :=
        GeomHPolytope.mem_activeFacets_iff.mp (Finset.mem_inter.mp hf).1
      have hfv : P.normal f ⬝ᵥ v = P.bound f :=
        GeomHPolytope.mem_activeFacets_iff.mp (Finset.mem_inter.mp hf).2
      have hfy : P.normal f ⬝ᵥ y = P.bound f := (GeomHPolytope.mem_faceSet_iff.mp hy).2 f hf
      simp only [w, m, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hfy, hfu, hfv]
      ring
    have hslack : ∀ f ∉ P.activeFacets m, P.normal f ⬝ᵥ m < P.bound f := fun f hf ↦
      (GeomHPolytope.mem_carrier_iff.mp hmP f).lt_of_ne fun heq ↦
        hf (GeomHPolytope.mem_activeFacets_iff.mpr heq)
    obtain ⟨t, ht, hslack'⟩ := exists_slack_step P m w (P.activeFacets m) hslack
    have hmtP : m - t • w ∈ P.carrier := by
      rw [GeomHPolytope.mem_carrier_iff]
      intro f
      by_cases hfm : f ∈ P.activeFacets m
      · rw [dotProduct_sub, dotProduct_smul, hw_act f hfm, smul_eq_mul, mul_zero, sub_zero]
        exact GeomHPolytope.mem_carrier_iff.mp hmP f
      · exact (hslack' f hfm).le
    have hopen : m ∈ openSegment ℝ (m - t • w) y := by
      refine ⟨1 / (1 + t), t / (1 + t), by positivity, by positivity, by field_simp, ?_⟩
      ext i
      simp only [w, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    exact hext.right_mem_of_mem_openSegment hmtP hyP hm_seg hopen
  · have hus : u ∈ P.faceSet (P.activeFacets u ∩ P.activeFacets v) :=
      GeomHPolytope.mem_faceSet_iff.mpr
        ⟨huP, fun f hf ↦ GeomHPolytope.mem_activeFacets_iff.mp (Finset.mem_inter.mp hf).1⟩
    have hvs : v ∈ P.faceSet (P.activeFacets u ∩ P.activeFacets v) :=
      GeomHPolytope.mem_faceSet_iff.mpr
        ⟨hvP, fun f hf ↦ GeomHPolytope.mem_activeFacets_iff.mp (Finset.mem_inter.mp hf).2⟩
    exact (P.convex_faceSet _).segment_subset hus hvs

/-- Two distinct vertices `u, v` of `P` are adjacent in the 1-skeleton if and only if the face
defined by their common active constraints equals `segment ℝ u v`. -/
theorem skeletonAdj_iff_faceSet_eq_segment [Fintype F] [DecidableEq F] {P : GeomHPolytope F d}
    {u v : Fin d → ℝ} :
    skeletonAdj P u v ↔
      u ∈ polytopeVertices P ∧ v ∈ polytopeVertices P ∧ u ≠ v ∧
        P.faceSet (P.activeFacets u ∩ P.activeFacets v) = segment ℝ u v := by
  refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun hext ↦ faceSet_eq_segment_of_isExtreme hu hv hext, fun hface ↦ ?_⟩
  rw [← hface]
  exact isExtreme_faceSet P _

/-- If `u ≠ v` are vertices of `P` and the face `P.faceSet (P.activeFacets u ∩ P.activeFacets v)`
has affine dimension `1`, then `u` and `v` are adjacent in `skeletonGraph P`. -/
theorem skeletonAdj_of_finrank_faceSet_eq_one [Fintype F] [DecidableEq F] {P : GeomHPolytope F d}
    {u v : Fin d → ℝ} (hu : u ∈ polytopeVertices P) (hv : v ∈ polytopeVertices P) (huv : u ≠ v)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (P.faceSet (P.activeFacets u ∩ P.activeFacets v))) = 1) :
    skeletonAdj P u v := by
  have huP : u ∈ P.carrier := (mem_polytopeVertices_iff.mp hu).1
  have hvP : v ∈ P.carrier := (mem_polytopeVertices_iff.mp hv).1
  have hus : u ∈ P.faceSet (P.activeFacets u ∩ P.activeFacets v) :=
    GeomHPolytope.mem_faceSet_iff.mpr
      ⟨huP, fun f hf ↦ GeomHPolytope.mem_activeFacets_iff.mp (Finset.mem_inter.mp hf).1⟩
  have hvs : v ∈ P.faceSet (P.activeFacets u ∩ P.activeFacets v) :=
    GeomHPolytope.mem_faceSet_iff.mpr
      ⟨hvP, fun f hf ↦ GeomHPolytope.mem_activeFacets_iff.mp (Finset.mem_inter.mp hf).2⟩
  rw [skeletonAdj_iff_faceSet_eq_segment]
  refine ⟨hu, hv, huv, Set.Subset.antisymm (fun y hy ↦ ?_)
    ((P.convex_faceSet _).segment_subset hus hvs)⟩
  have hyP : y ∈ P.carrier := P.faceSet_subset_carrier _ hy
  have hvu0 : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hvu_mem : v - u ∈ vectorSpan ℝ (P.faceSet (P.activeFacets u ∩ P.activeFacets v)) :=
    vsub_mem_vectorSpan ℝ hvs hus
  have hspan_vu : Submodule.span ℝ {v - u} =
      vectorSpan ℝ (P.faceSet (P.activeFacets u ∩ P.activeFacets v)) :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvu_mem))
      (by rw [finrank_span_singleton hvu0, hdim])
  have hyu_mem : y - u ∈ Submodule.span ℝ {v - u} := by
    rw [hspan_vu]; exact vsub_mem_vectorSpan ℝ hy hus
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hyu_mem
  have hy_eq : y = (1 - t) • u + t • v := by
    ext i
    have hti := congr_fun ht i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hti ⊢
    linarith
  have ht0 : 0 ≤ t := by
    by_contra! htneg
    have h1t : 0 < 1 - t := by linarith
    have hnt : 0 < -t := neg_pos.mpr htneg
    have hu_open : u ∈ openSegment ℝ v y := by
      refine ⟨(-t) / (1 - t), 1 / (1 - t), by positivity, by positivity, ?_, ?_⟩
      · rw [← add_div, neg_add_eq_sub, div_self h1t.ne']
      · ext i
        rw [hy_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
    exact huv
      ((mem_extremePoints_iff_left.mp (mem_polytopeVertices_iff_mem_extremePoints.mp hu)).2
        v hvP y hyP hu_open).symm
  have ht1 : t ≤ 1 := by
    by_contra! htgt
    have htpos : 0 < t := by linarith
    have hv_open : v ∈ openSegment ℝ u y := by
      refine ⟨(t - 1) / t, 1 / t, by positivity, by positivity, ?_, ?_⟩
      · rw [← add_div, sub_add_cancel, div_self htpos.ne']
      · ext i
        rw [hy_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
    exact huv
      ((mem_extremePoints_iff_left.mp (mem_polytopeVertices_iff_mem_extremePoints.mp hv)).2
        u huP y hyP hv_open)
  exact ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, hy_eq.symm⟩

private lemma eq_of_segment_eq_left_polytope {x u v : Fin d → ℝ}
    (hux : u ≠ x) (hseg : segment ℝ x u = segment ℝ x v) : u = v := by
  have hu_mem : u ∈ segment ℝ x v := hseg ▸ right_mem_segment ℝ x u
  have hv_mem : v ∈ segment ℝ x u := hseg.symm ▸ right_mem_segment ℝ x v
  obtain ⟨a₁, b₁, _, hb₁, hab₁, huv⟩ := hu_mem
  obtain ⟨a₂, b₂, _, hb₂, hab₂, hvu⟩ := hv_mem
  have huv_sub : u - x = b₁ • (v - x) := by
    rw [← huv, show a₁ = 1 - b₁ by linarith, sub_smul, one_smul, smul_sub]
    abel
  have hvu_sub : v - x = b₂ • (u - x) := by
    rw [← hvu, show a₂ = 1 - b₂ by linarith, sub_smul, one_smul, smul_sub]
    abel
  have hmul_sub : (1 - b₁ * b₂) • (u - x) = 0 := by
    rw [sub_smul, one_smul, mul_smul, ← hvu_sub, ← huv_sub, sub_self]
  have h1 : 1 - b₁ * b₂ = 0 := (smul_eq_zero.mp hmul_sub).resolve_right (sub_ne_zero.mpr hux)
  have hb1_le : b₁ ≤ 1 := by linarith
  have hb2_le : b₂ ≤ 1 := by linarith
  have hb1_eq : b₁ = 1 := by nlinarith
  rw [hb1_eq, one_smul] at huv_sub
  exact sub_left_inj.mp huv_sub

/-- At any vertex `v` of a bounded $\mathcal{H}$-polytope `P` with exactly `d` active constraints,
`v` is adjacent to exactly `d` edges in `skeletonGraph P`. -/
theorem skeletonGraph_degree_eq_of_card_activeFacets_eq [Fintype F]
    {P : GeomHPolytope F d} (hbdd : Bornology.IsBounded P.carrier)
    {v : Fin d → ℝ} (hv : v ∈ polytopeVertices P) (hcard : (P.activeFacets v).card = d) :
    (skeletonGraph P).degree ⟨v, hv⟩ = d := by
  classical
  have hfinF : Finite F := Finite.of_fintype F
  have hvP : v ∈ P.carrier := (mem_polytopeVertices_iff.mp hv).1
  have hker := (mem_polytopeVertices_iff.mp hv).2
  have hli := linearIndependent_activeFacets_of_card_eq hv hcard
  have hspan : Submodule.span ℝ (Set.range fun g : P.activeFacets v ↦ P.normal g.1) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard, Module.finrank_fin_fun]
  let b : Module.Basis (P.activeFacets v) ℝ (Fin d → ℝ) := Module.Basis.mk hli hspan.ge
  let dualVec : P.activeFacets v → (Fin d → ℝ) :=
    fun f i ↦ b.coord f (Pi.single i 1)
  have hdual : ∀ f g : P.activeFacets v,
      P.normal g.1 ⬝ᵥ dualVec f = if g = f then 1 else 0 := by
    intro f g
    have hx : P.normal g.1 = ∑ i : Fin d, P.normal g.1 i • Pi.single i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hdot : P.normal g.1 ⬝ᵥ dualVec f = b.coord f (P.normal g.1) := by
      conv_rhs => rw [hx, map_sum]
      simp [dualVec, dotProduct, smul_eq_mul]
    rw [hdot, show P.normal g.1 = b g by simp [b], b.coord_apply, b.repr_self,
      Finsupp.single_apply]
  have hdual_ne : ∀ f : P.activeFacets v, dualVec f ≠ 0 := fun f hz ↦ by
    have h1 := hdual f f
    rw [hz, dotProduct_zero] at h1
    simp at h1
  have hslack : ∀ g ∉ P.activeFacets v, P.normal g ⬝ᵥ v < P.bound g := fun g hg ↦
    (GeomHPolytope.mem_carrier_iff.mp hvP g).lt_of_ne fun heq ↦
      hg (GeomHPolytope.mem_activeFacets_iff.mpr heq)
  let raySet : P.activeFacets v → Set ℝ :=
    fun f ↦ {t : ℝ | 0 ≤ t ∧ v - t • dualVec f ∈ P.carrier}
  have hray_closed : ∀ f, IsClosed (raySet f) := fun f ↦
    isClosed_le continuous_const continuous_id |>.inter <|
      P.isClosed_carrier.preimage (continuous_const.sub (continuous_id.smul continuous_const))
  have hray_bdd : ∀ f, BddAbove (raySet f) := fun f ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hpos : 0 < ‖dualVec f‖ := norm_pos_iff.mpr (hdual_ne f)
    refine ⟨(|R| + ‖v‖) / ‖dualVec f‖, fun t ht ↦ ?_⟩
    have htri : ‖t • dualVec f‖ ≤ ‖v‖ + ‖v - t • dualVec f‖ := by
      simpa [sub_sub_cancel] using norm_sub_le v (v - t • dualVec f)
    rw [norm_smul, Real.norm_of_nonneg ht.1] at htri
    have hmem := hR _ ht.2
    rw [le_div_iff₀ hpos]
    linarith [le_abs_self R]
  have hray_pos : ∀ f, ∃ t₀ > 0, t₀ ∈ raySet f := fun f ↦ by
    obtain ⟨t₀, ht₀, hslack'⟩ := exists_slack_step P v (dualVec f) (P.activeFacets v) hslack
    refine ⟨t₀, ht₀, ht₀.le, GeomHPolytope.mem_carrier_iff.mpr fun g ↦ ?_⟩
    by_cases hg : g ∈ P.activeFacets v
    · rw [dotProduct_sub, dotProduct_smul, hdual f ⟨g, hg⟩, smul_eq_mul,
        GeomHPolytope.mem_activeFacets_iff.mp hg]
      split_ifs <;> linarith
    · exact (hslack' g hg).le
  let tmax : P.activeFacets v → ℝ := fun f ↦ sSup (raySet f)
  let wVec : P.activeFacets v → (Fin d → ℝ) := fun f ↦ v - tmax f • dualVec f
  have htmax_mem : ∀ f, 0 < tmax f ∧ wVec f ∈ P.carrier := fun f ↦ by
    obtain ⟨t₀, ht₀_pos, ht₀_mem⟩ := hray_pos f
    have hcsup : tmax f ∈ raySet f :=
      (hray_closed f).csSup_mem ⟨t₀, ht₀_mem⟩ (hray_bdd f)
    exact ⟨lt_of_lt_of_le ht₀_pos (le_csSup (hray_bdd f) ht₀_mem), hcsup.2⟩
  have hface_eq : ∀ f : P.activeFacets v,
      P.faceSet ((P.activeFacets v).erase f.1) = segment ℝ v (wVec f) := fun f ↦ by
    have hvF : v ∈ P.faceSet ((P.activeFacets v).erase f.1) :=
      GeomHPolytope.mem_faceSet_iff.mpr ⟨hvP, fun g hg ↦
        GeomHPolytope.mem_activeFacets_iff.mp (Finset.mem_of_mem_erase hg)⟩
    have hwF : wVec f ∈ P.faceSet ((P.activeFacets v).erase f.1) := by
      refine GeomHPolytope.mem_faceSet_iff.mpr ⟨(htmax_mem f).2, fun g hg ↦ ?_⟩
      obtain ⟨hg_ne, hg_act⟩ := Finset.mem_erase.mp hg
      have hgf : (⟨g, hg_act⟩ : P.activeFacets v) ≠ f := fun h ↦ hg_ne (congr_arg Subtype.val h)
      rw [dotProduct_sub, dotProduct_smul, hdual f ⟨g, hg_act⟩, smul_eq_mul,
        GeomHPolytope.mem_activeFacets_iff.mp hg_act]
      simp [hgf]
    refine Set.Subset.antisymm (fun y hy ↦ ?_) ((P.convex_faceSet _).segment_subset hvF hwF)
    obtain ⟨hyP, hy_act⟩ := GeomHPolytope.mem_faceSet_iff.mp hy
    set t : ℝ := P.normal f.1 ⬝ᵥ (v - y)
    have ht_nn : 0 ≤ t := by
      dsimp only [t]
      rw [dotProduct_sub, GeomHPolytope.mem_activeFacets_iff.mp f.2]
      linarith [GeomHPolytope.mem_carrier_iff.mp hyP f.1]
    have hvy : v - y = t • dualVec f := by
      refine sub_eq_zero.mp (hker (v - y - t • dualVec f) fun g hg ↦ ?_)
      rw [dotProduct_sub, dotProduct_smul, hdual f ⟨g, hg⟩, smul_eq_mul]
      by_cases hgf : (⟨g, hg⟩ : P.activeFacets v) = f
      · subst hgf; simp [t]
      · simp only [hgf, ↓reduceIte, mul_zero, sub_zero, dotProduct_sub]
        have hg_er : g ∈ (P.activeFacets v).erase f.1 :=
          Finset.mem_erase.mpr ⟨fun h ↦ hgf (Subtype.ext h), hg⟩
        rw [GeomHPolytope.mem_activeFacets_iff.mp hg, hy_act g hg_er, sub_self]
    have hy_eq : y = v - t • dualVec f := by
      ext i
      have hi := congr_fun hvy i
      simp only [Pi.sub_apply, Pi.smul_apply] at hi ⊢
      linarith
    have ht_le : t ≤ tmax f :=
      le_csSup (hray_bdd f) ⟨ht_nn, hy_eq ▸ hyP⟩
    have hT_pos : 0 < tmax f := (htmax_mem f).1
    refine ⟨1 - t / tmax f, t / tmax f, sub_nonneg.mpr ((div_le_one hT_pos).mpr ht_le),
      div_nonneg ht_nn hT_pos.le, sub_add_cancel _ _, ?_⟩
    ext i
    rw [hy_eq]
    simp only [wVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hT_pos.ne']
    ring
  have hw_adj : ∀ f : P.activeFacets v, skeletonAdj P v (wVec f) := fun f ↦ by
    have hT_pos : 0 < tmax f := (htmax_mem f).1
    have hvw_ne : v ≠ wVec f := fun heq ↦ by
      have h0 : tmax f • dualVec f = 0 := by
        ext i
        have hi := congr_fun heq i
        simp only [wVec, Pi.sub_apply] at hi
        simpa using sub_eq_zero.mpr hi.symm
      exact (smul_eq_zero.mp h0).elim hT_pos.ne' (hdual_ne f)
    have hext_face : IsExtreme ℝ P.carrier (segment ℝ v (wVec f)) := by
      rw [← hface_eq f]
      exact isExtreme_faceSet P _
    have hw_vert : wVec f ∈ polytopeVertices P := by
      refine mem_polytopeVertices_iff_mem_extremePoints.mpr ⟨(htmax_mem f).2,
        fun x₁ hx₁ x₂ hx₂ hopen ↦ ?_⟩
      have hx₁_seg : x₁ ∈ segment ℝ v (wVec f) :=
        hext_face.left_mem_of_mem_openSegment hx₁ hx₂ (right_mem_segment ℝ v (wVec f)) hopen
      have hx₂_seg : x₂ ∈ segment ℝ v (wVec f) :=
        hext_face.right_mem_of_mem_openSegment hx₁ hx₂ (right_mem_segment ℝ v (wVec f)) hopen
      obtain ⟨a₁, b₁, _, _, hab₁, hx₁_eq⟩ := hx₁_seg
      obtain ⟨a₂, b₂, _, _, hab₂, hx₂_eq⟩ := hx₂_seg
      obtain ⟨c₁, c₂, hc₁, hc₂, hcc, hw_eq⟩ := hopen
      have hff : P.normal f.1 ⬝ᵥ dualVec f = 1 := by simpa using hdual f f
      have h1 : P.normal f.1 ⬝ᵥ x₁ = P.bound f.1 - b₁ * tmax f := by
        rw [← hx₁_eq, dotProduct_add, dotProduct_smul, dotProduct_smul,
          show wVec f = v - tmax f • dualVec f from rfl, dotProduct_sub, dotProduct_smul,
          hff, GeomHPolytope.mem_activeFacets_iff.mp f.2, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        linear_combination P.bound f.1 * hab₁
      have h2 : P.normal f.1 ⬝ᵥ x₂ = P.bound f.1 - b₂ * tmax f := by
        rw [← hx₂_eq, dotProduct_add, dotProduct_smul, dotProduct_smul,
          show wVec f = v - tmax f • dualVec f from rfl, dotProduct_sub, dotProduct_smul,
          hff, GeomHPolytope.mem_activeFacets_iff.mp f.2, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        linear_combination P.bound f.1 * hab₂
      have hw_dot : P.normal f.1 ⬝ᵥ wVec f = P.bound f.1 - tmax f := by
        simp only [wVec, dotProduct_sub, dotProduct_smul, hff,
          GeomHPolytope.mem_activeFacets_iff.mp f.2, smul_eq_mul, mul_one]
      have hcomb_dot : P.normal f.1 ⬝ᵥ (c₁ • x₁ + c₂ • x₂) = P.normal f.1 ⬝ᵥ wVec f :=
        congr_arg (P.normal f.1 ⬝ᵥ ·) hw_eq
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        h1, h2, hw_dot] at hcomb_dot
      have hb₁_le : b₁ ≤ 1 := by linarith
      have hb₂_le : b₂ ≤ 1 := by linarith
      have hb_comb : c₁ * (1 - b₁) + c₂ * (1 - b₂) = 0 := by
        have hmul : (c₁ * (1 - b₁) + c₂ * (1 - b₂)) * tmax f = 0 := by
          linear_combination hcomb_dot - (P.bound f.1 - tmax f) * hcc
        exact (mul_eq_zero.mp hmul).resolve_right hT_pos.ne'
      have hb₁_eq : b₁ = 1 := by
        have hnn₁ : 0 ≤ c₁ * (1 - b₁) := mul_nonneg hc₁.le (by linarith)
        have hnn₂ : 0 ≤ c₂ * (1 - b₂) := mul_nonneg hc₂.le (by linarith)
        have hz₁ : c₁ * (1 - b₁) = 0 := by linarith
        linarith [(mul_eq_zero.mp hz₁).resolve_left hc₁.ne']
      have ha₁_eq : a₁ = 0 := by linarith
      rw [← hx₁_eq, ha₁_eq, hb₁_eq, zero_smul, one_smul, zero_add]
    exact ⟨hv, hw_vert, hvw_ne, hext_face⟩
  let toNbr : P.activeFacets v → (skeletonGraph P).neighborSet ⟨v, hv⟩ :=
    fun f ↦ ⟨⟨wVec f, (hw_adj f).2.1⟩, hw_adj f⟩
  have hbij : Function.Bijective toNbr := by
    refine ⟨fun f₁ f₂ heq ↦ ?_, fun ⟨⟨u, hu_vert⟩, hadj⟩ ↦ ?_⟩
    · by_contra hne
      have hw_eq : wVec f₁ = wVec f₂ := congr_arg (fun z ↦ z.1.1) heq
      have hdot₁ : P.normal f₁.1 ⬝ᵥ wVec f₁ = P.bound f₁.1 - tmax f₁ := by
        simp only [wVec, dotProduct_sub, dotProduct_smul, hdual f₁ f₁, ↓reduceIte,
          GeomHPolytope.mem_activeFacets_iff.mp f₁.2, smul_eq_mul, mul_one]
      have hdot₂ : P.normal f₁.1 ⬝ᵥ wVec f₂ = P.bound f₁.1 := by
        have hd12 : P.normal f₁.1 ⬝ᵥ dualVec f₂ = 0 := by simpa [hne] using hdual f₂ f₁
        simp only [wVec, dotProduct_sub, dotProduct_smul, hd12,
          GeomHPolytope.mem_activeFacets_iff.mp f₁.2, smul_eq_mul, mul_zero, sub_zero]
      rw [hw_eq, hdot₂] at hdot₁
      linarith [(htmax_mem f₁).1]
    · obtain ⟨_, _, hvu, hseg⟩ := skeletonAdj_iff_faceSet_eq_segment.mp hadj
      set τ := P.activeFacets v ∩ P.activeFacets u
      have hτ_sub : τ ⊆ P.activeFacets v := Finset.inter_subset_left
      have hτ_ne : τ ≠ P.activeFacets v := fun hτ_eq ↦ hvu <| by
        refine sub_eq_zero.mp (hker (v - u) fun g hg ↦ ?_)
        have hgu : g ∈ P.activeFacets u := (Finset.mem_inter.mp (hτ_eq ▸ hg)).2
        rw [dotProduct_sub, GeomHPolytope.mem_activeFacets_iff.mp hg,
          GeomHPolytope.mem_activeFacets_iff.mp hgu, sub_self]
      obtain ⟨f₁, hf₁_v, hf₁_not⟩ :=
        Finset.not_subset.mp fun h ↦ hτ_ne (Finset.Subset.antisymm hτ_sub h)
      have huniq : ∀ f₂ ∈ P.activeFacets v, f₂ ∉ τ → f₂ = f₁ := by
        intro f₂ hf₂_v hf₂_not
        by_contra hf₂_ne
        let F₁ : P.activeFacets v := ⟨f₁, hf₁_v⟩
        let F₂ : P.activeFacets v := ⟨f₂, hf₂_v⟩
        have hF_ne : F₂ ≠ F₁ := fun h ↦ hf₂_ne (congr_arg Subtype.val h)
        have hsub₁ : τ ⊆ (P.activeFacets v).erase f₁ :=
          fun g hg ↦ Finset.mem_erase.mpr ⟨fun h ↦ hf₁_not (h ▸ hg), hτ_sub hg⟩
        have hsub₂ : τ ⊆ (P.activeFacets v).erase f₂ :=
          fun g hg ↦ Finset.mem_erase.mpr ⟨fun h ↦ hf₂_not (h ▸ hg), hτ_sub hg⟩
        have hw₁_seg : wVec F₁ ∈ segment ℝ v u :=
          hseg ▸ P.faceSet_anti hsub₁ (hface_eq F₁ ▸ right_mem_segment ℝ v (wVec F₁))
        have hw₂_seg : wVec F₂ ∈ segment ℝ v u :=
          hseg ▸ P.faceSet_anti hsub₂ (hface_eq F₂ ▸ right_mem_segment ℝ v (wVec F₂))
        obtain ⟨a₁, s₁, _, _, hab₁, hw₁_eq⟩ := hw₁_seg
        obtain ⟨a₂, s₂, _, _, hab₂, hw₂_eq⟩ := hw₂_seg
        have hd₁ : wVec F₁ - v = s₁ • (u - v) := by
          rw [← hw₁_eq, show a₁ = 1 - s₁ by linarith, sub_smul, one_smul, smul_sub]; abel
        have hd₂ : wVec F₂ - v = s₂ • (u - v) := by
          rw [← hw₂_eq, show a₂ = 1 - s₂ by linarith, sub_smul, one_smul, smul_sub]; abel
        have hd11 : P.normal f₁ ⬝ᵥ dualVec F₁ = 1 := by simpa using hdual F₁ F₁
        have hd21 : P.normal f₂ ⬝ᵥ dualVec F₁ = 0 := by simpa [hF_ne] using hdual F₁ F₂
        have hd22 : P.normal f₂ ⬝ᵥ dualVec F₂ = 1 := by simpa using hdual F₂ F₂
        have hp₁₁ : P.normal f₁ ⬝ᵥ (wVec F₁ - v) = -tmax F₁ := by
          simp only [wVec, sub_sub_cancel_left, dotProduct_neg, dotProduct_smul, hd11,
            smul_eq_mul, mul_one]
        have hp₂₁ : P.normal f₂ ⬝ᵥ (wVec F₁ - v) = 0 := by
          simp only [wVec, sub_sub_cancel_left, dotProduct_neg, dotProduct_smul, hd21,
            smul_eq_mul, mul_zero, neg_zero]
        have hp₂₂ : P.normal f₂ ⬝ᵥ (wVec F₂ - v) = -tmax F₂ := by
          simp only [wVec, sub_sub_cancel_left, dotProduct_neg, dotProduct_smul, hd22,
            smul_eq_mul, mul_one]
        have eq11 : -tmax F₁ = s₁ * (P.normal f₁ ⬝ᵥ (u - v)) := by
          rw [← hp₁₁, hd₁, dotProduct_smul, smul_eq_mul]
        have eq21 : 0 = s₁ * (P.normal f₂ ⬝ᵥ (u - v)) := by
          rw [← hp₂₁, hd₁, dotProduct_smul, smul_eq_mul]
        have eq22 : -tmax F₂ = s₂ * (P.normal f₂ ⬝ᵥ (u - v)) := by
          rw [← hp₂₂, hd₂, dotProduct_smul, smul_eq_mul]
        have hs₁_ne : s₁ ≠ 0 := fun hs0 ↦ by rw [hs0, zero_mul] at eq11; linarith [(htmax_mem F₁).1]
        have hu₂_zero : P.normal f₂ ⬝ᵥ (u - v) = 0 := (mul_eq_zero.mp eq21.symm).resolve_left hs₁_ne
        rw [hu₂_zero, mul_zero] at eq22
        linarith [(htmax_mem F₂).1]
      have hτ_er : τ = (P.activeFacets v).erase f₁ := by
        refine Finset.Subset.antisymm
          (fun g hg ↦ Finset.mem_erase.mpr ⟨fun h ↦ hf₁_not (h ▸ hg), hτ_sub hg⟩)
          (fun g hg ↦ ?_)
        obtain ⟨hg_ne, hg_v⟩ := Finset.mem_erase.mp hg
        by_contra hg_not
        exact hg_ne (huniq g hg_v hg_not)
      let F₁ : P.activeFacets v := ⟨f₁, hf₁_v⟩
      have hseg_eq : segment ℝ v (wVec F₁) = segment ℝ v u := by
        rw [← hface_eq F₁, ← hτ_er, hseg]
      have hw_eq_u : wVec F₁ = u :=
        eq_of_segment_eq_left_polytope (hw_adj F₁).2.2.1.symm hseg_eq
      refine ⟨F₁, ?_⟩
      ext1; ext1
      exact hw_eq_u
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_of_bijective hbij,
    Fintype.card_coe, hcard]

/-- In a bounded simple $\mathcal{H}$-polytope with nonempty strict interior, every vertex has
degree `polytopeDim P` in `skeletonGraph P`. -/
theorem skeletonGraph_degree_eq_polytopeDim_of_isSimpleHPolytope [Fintype F]
    {P : GeomHPolytope F d} (hbdd : Bornology.IsBounded P.carrier)
    (hint : P.strictInterior.Nonempty) (hsimp : IsSimpleHPolytope P)
    (v : polytopeVertices P) :
    (skeletonGraph P).degree v = polytopeDim P := by
  have hfinF : Finite F := Finite.of_fintype F
  have hdim : polytopeDim P = d := polytopeDim_eq_of_strictInterior_nonempty P hint
  have hcard : (P.activeFacets v.1).card = d := (isSimpleHPolytope_iff.mp hsimp v.1 v.2).trans hdim
  exact (skeletonGraph_degree_eq_of_card_activeFacets_eq hbdd v.2 hcard).trans hdim.symm

private lemma activeFacets_sum_dot_sub_nonneg [Fintype F] {P : GeomHPolytope F d}
    {v x : Fin d → ℝ} (hx : x ∈ P.carrier) :
    0 ≤ (∑ f ∈ P.activeFacets v, P.normal f) ⬝ᵥ (v - x) := by
  rw [sum_dotProduct]
  refine Finset.sum_nonneg fun f hf ↦ ?_
  rw [dotProduct_sub, GeomHPolytope.mem_activeFacets_iff.mp hf]
  linarith [GeomHPolytope.mem_carrier_iff.mp hx f]

private lemma activeFacets_sum_dot_sub_pos [Fintype F] {P : GeomHPolytope F d}
    {v x : Fin d → ℝ} (hv : v ∈ polytopeVertices P) (hx : x ∈ P.carrier) (hne : x ≠ v) :
    0 < (∑ f ∈ P.activeFacets v, P.normal f) ⬝ᵥ (v - x) := by
  refine (activeFacets_sum_dot_sub_nonneg hx).lt_of_ne' fun hzero ↦ hne ?_
  rw [sum_dotProduct] at hzero
  have hterm : ∀ f ∈ P.activeFacets v, P.normal f ⬝ᵥ (v - x) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun f hf ↦ by
      rw [dotProduct_sub, GeomHPolytope.mem_activeFacets_iff.mp hf]
      linarith [GeomHPolytope.mem_carrier_iff.mp hx f]).mp hzero
  have hvx : v - x = 0 := (mem_polytopeVertices_iff.mp hv).2 (v - x) hterm
  exact (sub_eq_zero.mp hvx).symm

private lemma exists_cone_slice_eps [Fintype F] {P : GeomHPolytope F d}
    {v : Fin d → ℝ} (hv : v ∈ polytopeVertices P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin d → ℝ,
      (∀ f ∈ P.activeFacets v, P.normal f ⬝ᵥ w ≤ 0) →
      (∑ f ∈ P.activeFacets v, P.normal f) ⬝ᵥ (-w) = ε →
      v + w ∈ P.carrier ∧ ∀ g ∉ P.activeFacets v, P.normal g ⬝ᵥ (v + w) < P.bound g := by
  classical
  obtain ⟨hvP, hker⟩ := mem_polytopeVertices_iff.mp hv
  let L : (Fin d → ℝ) →ₗ[ℝ] (P.activeFacets v → ℝ) :=
    { toFun := fun w f ↦ P.normal f.1 ⬝ᵥ w
      map_add' := fun x y ↦ by ext f; simp [dotProduct_add]
      map_smul' := fun c x ↦ by ext f; simp [dotProduct_smul] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    exact hker w fun f hf ↦ congr_fun (LinearMap.mem_ker.mp hw) ⟨f, hf⟩
  let e := LinearEquiv.ofInjective L hinj
  let M := e.symm.toLinearMap.toContinuousLinearMap
  have hw_norm : ∀ (r : ℝ) (w : Fin d → ℝ), 0 ≤ r →
      (∀ f ∈ P.activeFacets v, P.normal f ⬝ᵥ w ≤ 0) →
      (∑ f ∈ P.activeFacets v, P.normal f) ⬝ᵥ (-w) = r → ‖w‖ ≤ ‖M‖ * r := by
    intro r w hr hfw hsum
    have hew : ‖w‖ ≤ ‖M‖ * ‖L w‖ := by simpa [M, e] using M.le_opNorm (e w)
    have hLw : ‖L w‖ ≤ r := by
      rw [pi_norm_le_iff_of_nonneg hr]
      intro f
      have hfn : P.normal f.1 ⬝ᵥ w ≤ 0 := hfw f.1 f.2
      have hle_sum : -(P.normal f.1 ⬝ᵥ w) ≤ ∑ g ∈ P.activeFacets v, -(P.normal g ⬝ᵥ w) :=
        Finset.single_le_sum (f := fun g ↦ -(P.normal g ⬝ᵥ w))
          (fun g hg ↦ neg_nonneg.mpr (hfw g hg)) f.2
      have hsum_eq : ∑ g ∈ P.activeFacets v, -(P.normal g ⬝ᵥ w) = r := by
        rw [← hsum, sum_dotProduct]
        exact Finset.sum_congr rfl fun g _ ↦ (dotProduct_neg _ _).symm
      change ‖P.normal f.1 ⬝ᵥ w‖ ≤ r
      rw [Real.norm_eq_abs, abs_of_nonpos hfn]
      linarith
    exact hew.trans (mul_le_mul_of_nonneg_left hLw (norm_nonneg M))
  have hdot_le : ∀ (g : F) (w : Fin d → ℝ),
      |P.normal g ⬝ᵥ w| ≤ (∑ i : Fin d, |P.normal g i|) * ‖w‖ := fun g w ↦ by
    calc |P.normal g ⬝ᵥ w| = |∑ i : Fin d, P.normal g i * w i| := rfl
      _ ≤ ∑ i : Fin d, |P.normal g i * w i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |P.normal g i| * ‖w i‖ := by simp_rw [abs_mul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin d, |P.normal g i| * ‖w‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) (abs_nonneg _)
      _ = (∑ i : Fin d, |P.normal g i|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
  have hcarrier_of_slack : ∀ (w : Fin d → ℝ),
      (∀ f ∈ P.activeFacets v, P.normal f ⬝ᵥ w ≤ 0) →
      (∀ g ∉ P.activeFacets v, P.normal g ⬝ᵥ (v + w) < P.bound g) →
      v + w ∈ P.carrier := fun w hfw hsl ↦ by
    rw [GeomHPolytope.mem_carrier_iff]
    intro g
    by_cases hg : g ∈ P.activeFacets v
    · rw [dotProduct_add, GeomHPolytope.mem_activeFacets_iff.mp hg]
      linarith [hfw g hg]
    · exact (hsl g hg).le
  by_cases hc : (Finset.univ \ P.activeFacets v).Nonempty
  · set N : ℝ := ∑ g : F, ∑ i : Fin d, |P.normal g i|
    have hN_nn : 0 ≤ N :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    set K : ℝ := N * ‖M‖ + 1
    have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hN_nn (norm_nonneg M)) one_pos
    set δ : ℝ := (Finset.univ \ P.activeFacets v).inf' hc fun g ↦ P.bound g - P.normal g ⬝ᵥ v
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hc).mpr fun g hg ↦ sub_pos.mpr <|
      (GeomHPolytope.mem_carrier_iff.mp hvP g).lt_of_ne fun heq ↦
        (Finset.mem_sdiff.mp hg).2 (GeomHPolytope.mem_activeFacets_iff.mpr heq)
    set ε : ℝ := δ / (2 * K)
    have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
    refine ⟨ε, hε_pos, fun w hfw hsum ↦ ?_⟩
    have hslack : ∀ g ∉ P.activeFacets v, P.normal g ⬝ᵥ (v + w) < P.bound g := fun g hg ↦ by
      have hgδ : δ ≤ P.bound g - P.normal g ⬝ᵥ v :=
        Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hg⟩)
      have hwn : ‖w‖ ≤ ‖M‖ * ε := hw_norm ε w hε_pos.le hfw hsum
      have hgN : ∑ i : Fin d, |P.normal g i| ≤ N :=
        Finset.single_le_sum (f := fun g' : F ↦ ∑ i : Fin d, |P.normal g' i|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ g)
      have habs : |P.normal g ⬝ᵥ w| ≤ (N * ‖M‖) * ε := by
        calc |P.normal g ⬝ᵥ w| ≤ (∑ i : Fin d, |P.normal g i|) * ‖w‖ := hdot_le g w
          _ ≤ N * (‖M‖ * ε) := mul_le_mul hgN hwn (norm_nonneg w) hN_nn
          _ = (N * ‖M‖) * ε := (mul_assoc _ _ _).symm
      have hlt_Kε : (N * ‖M‖) * ε < K * ε :=
        mul_lt_mul_of_pos_right (by dsimp only [K]; linarith) hε_pos
      have hKε : K * ε = δ / 2 := by dsimp only [ε]; field_simp
      rw [dotProduct_add]
      linarith [le_abs_self (P.normal g ⬝ᵥ w)]
    exact ⟨hcarrier_of_slack w hfw hslack, hslack⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hc
    refine ⟨1, one_pos, fun w hfw _ ↦ ?_⟩
    have hslack : ∀ g ∉ P.activeFacets v, P.normal g ⬝ᵥ (v + w) < P.bound g := fun g hg ↦ by
      have hmem : g ∈ Finset.univ \ P.activeFacets v :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hg⟩
      rw [hc] at hmem
      exact absurd hmem (Finset.notMem_empty g)
    exact ⟨hcarrier_of_slack w hfw hslack, hslack⟩

private lemma ray_scale_mem_slice [Fintype F] {P : GeomHPolytope F d}
    {v y : Fin d → ℝ} (hv : v ∈ polytopeVertices P) {ε : ℝ} (hε : 0 < ε)
    (hcone : ∀ w : Fin d → ℝ,
      (∀ f ∈ P.activeFacets v, P.normal f ⬝ᵥ w ≤ 0) →
      (∑ f ∈ P.activeFacets v, P.normal f) ⬝ᵥ (-w) = ε →
      v + w ∈ P.carrier ∧ ∀ g ∉ P.activeFacets v, P.normal g ⬝ᵥ (v + w) < P.bound g)
    (hy : y ∈ P.carrier) (hyv : y ≠ v) :
    ∃ s : ℝ, 0 < s ∧ v + s • (y - v) ∈ P.carrier ∧
      (∑ f ∈ P.activeFacets v, P.normal f) ⬝ᵥ (v - (v + s • (y - v))) = ε := by
  have hpos : 0 < (∑ f ∈ P.activeFacets v, P.normal f) ⬝ᵥ (v - y) :=
    activeFacets_sum_dot_sub_pos hv hy hyv
  set s := ε / ((∑ f ∈ P.activeFacets v, P.normal f) ⬝ᵥ (v - y))
  have hs : 0 < s := div_pos hε hpos
  have hfw : ∀ f ∈ P.activeFacets v, P.normal f ⬝ᵥ (s • (y - v)) ≤ 0 := fun f hf ↦ by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, GeomHPolytope.mem_activeFacets_iff.mp hf]
    exact mul_nonpos_of_nonneg_of_nonpos hs.le
      (sub_nonpos.mpr (GeomHPolytope.mem_carrier_iff.mp hy f))
  have hsum : (∑ f ∈ P.activeFacets v, P.normal f) ⬝ᵥ (-(s • (y - v))) = ε := by
    have hneg : -(s • (y - v)) = s • (v - y) := by rw [← smul_neg, neg_sub]
    rw [hneg, dotProduct_smul, smul_eq_mul]
    exact div_mul_cancel₀ ε hpos.ne'
  refine ⟨s, hs, (hcone (s • (y - v)) hfw hsum).1, ?_⟩
  rw [sub_add_cancel_left]
  exact hsum

private lemma exists_weights_sub_of_mem_convexHull {S : Finset (Fin d → ℝ)}
    {v y : Fin d → ℝ} (hy : y ∈ convexHull ℝ (S : Set (Fin d → ℝ))) :
    ∃ w : (Fin d → ℝ) → ℝ, (∀ q ∈ S, 0 ≤ w q) ∧ ∑ q ∈ S, w q = 1 ∧
      y - v = ∑ q ∈ S, w q • (q - v) := by
  rw [Finset.convexHull_eq] at hy
  obtain ⟨w, hw_nn, hw_sum, hcm⟩ := hy
  rw [Finset.centerMass_eq_of_sum_1 _ id hw_sum] at hcm
  refine ⟨w, hw_nn, hw_sum, ?_⟩
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
  simpa using congr_arg (· - v) hcm.symm

private lemma exists_weights_filter_of_dot_eq_zero [Fintype F]
    {P : GeomHPolytope F d} {S : Finset (Fin d → ℝ)}
    (hS : ∀ q ∈ S, q ∈ P.carrier) {v y : Fin d → ℝ} {f : F} (hf : f ∈ P.activeFacets v)
    (hy : y ∈ convexHull ℝ (S : Set (Fin d → ℝ))) (hyf : P.normal f ⬝ᵥ (y - v) = 0) :
    ∃ w : (Fin d → ℝ) → ℝ,
      y - v = ∑ q ∈ S.filter (fun q ↦ P.normal f ⬝ᵥ (q - v) = 0), w q • (q - v) := by
  obtain ⟨w, hw_nn, _, hy_sub⟩ := exists_weights_sub_of_mem_convexHull hy
  have hqn : ∀ q ∈ S, P.normal f ⬝ᵥ (q - v) ≤ 0 := fun q hq ↦ by
    rw [dotProduct_sub, GeomHPolytope.mem_activeFacets_iff.mp hf]
    linarith [GeomHPolytope.mem_carrier_iff.mp (hS q hq) f]
  have hsum0 : ∑ q ∈ S, w q * -(P.normal f ⬝ᵥ (q - v)) = 0 := by
    have hdot := congr_arg (P.normal f ⬝ᵥ ·) hy_sub
    rw [hyf, dotProduct_sum] at hdot
    have h1 : ∑ q ∈ S, w q * (P.normal f ⬝ᵥ (q - v)) = 0 := by
      simpa [dotProduct_smul, smul_eq_mul] using hdot.symm
    calc ∑ q ∈ S, w q * -(P.normal f ⬝ᵥ (q - v))
        = -(∑ q ∈ S, w q * (P.normal f ⬝ᵥ (q - v))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun q _ ↦ mul_neg (w q) _
      _ = 0 := by rw [h1, neg_zero]
  have hzero : ∀ q ∈ S, w q * -(P.normal f ⬝ᵥ (q - v)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
      mul_nonneg (hw_nn q hq) (neg_nonneg.mpr (hqn q hq))).mp hsum0
  refine ⟨w, ?_⟩
  rw [hy_sub, ← Finset.sum_filter_add_sum_filter_not S (fun q ↦ P.normal f ⬝ᵥ (q - v) = 0)]
  suffices ∑ q ∈ S.filter (fun q ↦ ¬P.normal f ⬝ᵥ (q - v) = 0), w q • (q - v) = 0 by
    rw [this, add_zero]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  obtain ⟨hqS, hq_ne⟩ := Finset.mem_filter.mp hq
  have hw0 : w q = 0 :=
    (mul_eq_zero.mp (hzero q hqS)).resolve_right (neg_ne_zero.mpr hq_ne)
  rw [hw0, zero_smul]

private lemma exists_finset_extremePoints_slice [Fintype F]
    {P : GeomHPolytope F d} (hbdd : Bornology.IsBounded P.carrier)
    {v : Fin d → ℝ} (hv : v ∈ polytopeVertices P) {ε : ℝ} (hε : 0 < ε)
    (hcone : ∀ w : Fin d → ℝ,
      (∀ f ∈ P.activeFacets v, P.normal f ⬝ᵥ w ≤ 0) →
      (∑ f ∈ P.activeFacets v, P.normal f) ⬝ᵥ (-w) = ε →
      v + w ∈ P.carrier ∧ ∀ g ∉ P.activeFacets v, P.normal g ⬝ᵥ (v + w) < P.bound g) :
    ∃ S : Finset (Fin d → ℝ),
      (∀ q ∈ S, q ∈ P.carrier) ∧
      {x ∈ P.carrier | (∑ f ∈ P.activeFacets v, P.normal f) ⬝ᵥ (v - x) = ε} =
        convexHull ℝ (S : Set (Fin d → ℝ)) ∧
      S.card ≤ (skeletonGraph P).degree ⟨v, hv⟩ := by
  classical
  have hfinF : Finite F := Finite.of_fintype F
  have hvP : v ∈ P.carrier := (mem_polytopeVertices_iff.mp hv).1
  set a : Fin d → ℝ := ∑ f ∈ P.activeFacets v, P.normal f
  set Q : Set (Fin d → ℝ) := {x ∈ P.carrier | a ⬝ᵥ (v - x) = ε}
  have hcont_a : Continuous (fun x : Fin d → ℝ ↦ a ⬝ᵥ (v - x)) := by
    let la : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ a ⬝ᵥ x
        map_add' := fun x y ↦ dotProduct_add a x y
        map_smul' := fun c x ↦ by simp [dotProduct_smul] }
    exact la.continuous_of_finiteDimensional.comp (continuous_const.sub continuous_id)
  have hQ_closed : IsClosed Q :=
    P.isClosed_carrier.inter (isClosed_eq hcont_a continuous_const)
  have hQ_comp : IsCompact Q :=
    Metric.isCompact_of_isClosed_isBounded hQ_closed (hbdd.subset fun _ hx ↦ hx.1)
  have hQ_conv : Convex ℝ Q := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hcc
    refine ⟨P.convex_carrier hx.1 hy.1 hc₁ hc₂ hcc, ?_⟩
    have hvsub : v - (c₁ • x + c₂ • y) = c₁ • (v - x) + c₂ • (v - y) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination v i * hcc.symm
    rw [hvsub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hx.2, hy.2]
    linear_combination ε * hcc
  have hQ_act : ∀ q ∈ Q, P.activeFacets q ⊆ P.activeFacets v := fun q hq g hg ↦ by
    by_contra hgn
    have hfw : ∀ f ∈ P.activeFacets v, P.normal f ⬝ᵥ (q - v) ≤ 0 := fun f hf ↦ by
      rw [dotProduct_sub, GeomHPolytope.mem_activeFacets_iff.mp hf]
      linarith [GeomHPolytope.mem_carrier_iff.mp hq.1 f]
    have hsum : a ⬝ᵥ -(q - v) = ε := by rw [neg_sub]; exact hq.2
    have hsl := (hcone (q - v) hfw hsum).2 g hgn
    rw [add_sub_cancel] at hsl
    exact hsl.ne (GeomHPolytope.mem_activeFacets_iff.mp hg)
  let E : Set (Fin d → ℝ) := Set.extremePoints ℝ Q
  have hq_ne : ∀ q : E, q.1 ≠ v := fun q heq ↦ by
    have hqa : a ⬝ᵥ (v - q.1) = ε := q.2.1.2
    rw [heq, sub_self, dotProduct_zero] at hqa
    exact hε.ne hqa
  have hq_ker : ∀ q : E, ∀ z : Fin d → ℝ,
      (∀ f ∈ P.activeFacets q.1, P.normal f ⬝ᵥ z = 0) → a ⬝ᵥ z = 0 → z = 0 := by
    intro q z hzf haz
    have hslack_q : ∀ g ∉ P.activeFacets q.1, P.normal g ⬝ᵥ q.1 < P.bound g := fun g hg ↦
      (GeomHPolytope.mem_carrier_iff.mp q.2.1.1 g).lt_of_ne fun heq ↦
        hg (GeomHPolytope.mem_activeFacets_iff.mpr heq)
    obtain ⟨t₁, ht₁, hs₁⟩ := exists_slack_step P q.1 z (P.activeFacets q.1) hslack_q
    obtain ⟨t₂, ht₂, hs₂⟩ := exists_slack_step P q.1 (-z) (P.activeFacets q.1) hslack_q
    have hm₁ : q.1 - t₁ • z ∈ Q := by
      refine ⟨GeomHPolytope.mem_carrier_iff.mpr fun g ↦ ?_, ?_⟩
      · by_cases hg : g ∈ P.activeFacets q.1
        · rw [dotProduct_sub, dotProduct_smul, hzf g hg, smul_eq_mul, mul_zero, sub_zero]
          exact GeomHPolytope.mem_carrier_iff.mp q.2.1.1 g
        · exact (hs₁ g hg).le
      · have hsub : v - (q.1 - t₁ • z) = (v - q.1) + t₁ • z := by abel
        rw [hsub, dotProduct_add, dotProduct_smul, haz, smul_eq_mul, mul_zero, add_zero]
        exact q.2.1.2
    have hm₂ : q.1 - t₂ • (-z) ∈ Q := by
      refine ⟨GeomHPolytope.mem_carrier_iff.mpr fun g ↦ ?_, ?_⟩
      · by_cases hg : g ∈ P.activeFacets q.1
        · rw [dotProduct_sub, dotProduct_smul, dotProduct_neg, hzf g hg, neg_zero, smul_eq_mul,
            mul_zero, sub_zero]
          exact GeomHPolytope.mem_carrier_iff.mp q.2.1.1 g
        · exact (hs₂ g hg).le
      · have hsub : v - (q.1 - t₂ • (-z)) = (v - q.1) - t₂ • z := by
          rw [smul_neg, sub_neg_eq_add]; abel
        rw [hsub, dotProduct_sub, dotProduct_smul, haz, smul_eq_mul, mul_zero, sub_zero]
        exact q.2.1.2
    have hopen : q.1 ∈ openSegment ℝ (q.1 - t₁ • z) (q.1 - t₂ • (-z)) := by
      refine ⟨t₂ / (t₁ + t₂), t₁ / (t₁ + t₂), by positivity, by positivity, ?_, ?_⟩
      · rw [← add_div, add_comm t₂ t₁, div_self (by positivity)]
      · ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        field_simp
        ring
    have heq := (mem_extremePoints_iff_left.mp q.2).2 _ hm₁ _ hm₂ hopen
    exact (smul_eq_zero.mp (sub_eq_self.mp heq)).resolve_left ht₁.ne'
  have hface_ray : ∀ (q : E) {y : Fin d → ℝ}, y ∈ P.faceSet (P.activeFacets q.1) →
      y = v + ((a ⬝ᵥ (v - y)) / ε) • (q.1 - v) := by
    intro q y hy
    obtain ⟨hyP, hy_act⟩ := GeomHPolytope.mem_faceSet_iff.mp hy
    set c : ℝ := (a ⬝ᵥ (v - y)) / ε
    have hz0 : (v - y) - c • (v - q.1) = 0 := by
      refine hq_ker q _ (fun f hf ↦ ?_) ?_
      · have hfv : f ∈ P.activeFacets v := hQ_act q.1 q.2.1 hf
        rw [dotProduct_sub, dotProduct_smul, dotProduct_sub, dotProduct_sub,
          GeomHPolytope.mem_activeFacets_iff.mp hfv, hy_act f hf,
          GeomHPolytope.mem_activeFacets_iff.mp hf, sub_self, smul_eq_mul, mul_zero, sub_zero]
      · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, q.2.1.2, div_mul_cancel₀ _ hε.ne',
          sub_self]
    ext i
    have hi := congr_fun hz0 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  let raySet : E → Set ℝ := fun q ↦ {t : ℝ | 0 ≤ t ∧ v + t • (q.1 - v) ∈ P.carrier}
  have hray_closed : ∀ q : E, IsClosed (raySet q) := fun q ↦
    isClosed_le continuous_const continuous_id |>.inter <|
      P.isClosed_carrier.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hray_bdd : ∀ q : E, BddAbove (raySet q) := fun q ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hqv : 0 < ‖q.1 - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq_ne q))
    refine ⟨(|R| + ‖v‖) / ‖q.1 - v‖, fun t ht ↦ ?_⟩
    have htri : ‖t • (q.1 - v)‖ ≤ ‖v + t • (q.1 - v)‖ + ‖v‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (v + t • (q.1 - v)) v
    rw [norm_smul, Real.norm_of_nonneg ht.1] at htri
    have hmem := hR _ ht.2
    rw [le_div_iff₀ hqv]
    linarith [le_abs_self R]
  have hray_one : ∀ q : E, (1 : ℝ) ∈ raySet q := fun q ↦
    ⟨zero_le_one, by simpa [one_smul] using q.2.1.1⟩
  let tmax : E → ℝ := fun q ↦ sSup (raySet q)
  let uVec : E → (Fin d → ℝ) := fun q ↦ v + tmax q • (q.1 - v)
  have htmax_mem : ∀ q : E, 0 < tmax q ∧ uVec q ∈ P.carrier := fun q ↦ by
    have hcsup : tmax q ∈ raySet q :=
      (hray_closed q).csSup_mem ⟨1, hray_one q⟩ (hray_bdd q)
    exact ⟨lt_of_lt_of_le one_pos (le_csSup (hray_bdd q) (hray_one q)), hcsup.2⟩
  have hface_seg : ∀ q : E,
      P.faceSet (P.activeFacets q.1) = segment ℝ v (uVec q) := fun q ↦ by
    have hvF : v ∈ P.faceSet (P.activeFacets q.1) :=
      GeomHPolytope.mem_faceSet_iff.mpr ⟨hvP, fun f hf ↦
        GeomHPolytope.mem_activeFacets_iff.mp (hQ_act q.1 q.2.1 hf)⟩
    have huF : uVec q ∈ P.faceSet (P.activeFacets q.1) := by
      refine GeomHPolytope.mem_faceSet_iff.mpr ⟨(htmax_mem q).2, fun f hf ↦ ?_⟩
      have hfv : f ∈ P.activeFacets v := hQ_act q.1 q.2.1 hf
      simp only [uVec, dotProduct_add, dotProduct_smul, dotProduct_sub,
        GeomHPolytope.mem_activeFacets_iff.mp hf, GeomHPolytope.mem_activeFacets_iff.mp hfv,
        sub_self, smul_eq_mul, mul_zero, add_zero]
    refine Set.Subset.antisymm (fun y hy ↦ ?_) ((P.convex_faceSet _).segment_subset hvF huF)
    have hyP : y ∈ P.carrier := P.faceSet_subset_carrier _ hy
    set c : ℝ := (a ⬝ᵥ (v - y)) / ε
    have hc_nn : 0 ≤ c := div_nonneg (activeFacets_sum_dot_sub_nonneg hyP) hε.le
    have hy_eq : y = v + c • (q.1 - v) := hface_ray q hy
    have hc_le : c ≤ tmax q := le_csSup (hray_bdd q) ⟨hc_nn, hy_eq ▸ hyP⟩
    have hT_pos : 0 < tmax q := (htmax_mem q).1
    refine ⟨1 - c / tmax q, c / tmax q, sub_nonneg.mpr ((div_le_one hT_pos).mpr hc_le),
      div_nonneg hc_nn hT_pos.le, sub_add_cancel _ _, ?_⟩
    ext i
    rw [hy_eq]
    simp only [uVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hT_pos.ne']
    ring
  have hu_dot : ∀ q : E, a ⬝ᵥ (v - uVec q) = tmax q * ε := fun q ↦ by
    have hsub : v - uVec q = tmax q • (v - q.1) := by
      simp only [uVec, sub_add_cancel_left, ← smul_neg, neg_sub]
    rw [hsub, dotProduct_smul, smul_eq_mul, q.2.1.2]
  have hu_adj : ∀ q : E, skeletonAdj P v (uVec q) := fun q ↦ by
    have hT_pos : 0 < tmax q := (htmax_mem q).1
    have hvu_ne : v ≠ uVec q := fun heq ↦ by
      have h0 := hu_dot q
      rw [← heq, sub_self, dotProduct_zero] at h0
      exact (mul_pos hT_pos hε).ne h0
    have hext : IsExtreme ℝ P.carrier (segment ℝ v (uVec q)) := by
      rw [← hface_seg q]
      exact isExtreme_faceSet P _
    have hu_vert : uVec q ∈ polytopeVertices P := by
      refine mem_polytopeVertices_iff_mem_extremePoints.mpr ⟨(htmax_mem q).2,
        fun x₁ hx₁ x₂ hx₂ hopen ↦ ?_⟩
      have hx₁_seg : x₁ ∈ segment ℝ v (uVec q) :=
        hext.left_mem_of_mem_openSegment hx₁ hx₂ (right_mem_segment ℝ v (uVec q)) hopen
      have hx₂_seg : x₂ ∈ segment ℝ v (uVec q) :=
        hext.right_mem_of_mem_openSegment hx₁ hx₂ (right_mem_segment ℝ v (uVec q)) hopen
      obtain ⟨a₁, b₁, _, _, hab₁, hx₁_eq⟩ := hx₁_seg
      obtain ⟨a₂, b₂, _, _, hab₂, hx₂_eq⟩ := hx₂_seg
      obtain ⟨c₁, c₂, hc₁, hc₂, hcc, hu_eq⟩ := hopen
      have hpos_u : 0 < tmax q * ε := mul_pos hT_pos hε
      have hseg_dot : ∀ {x : Fin d → ℝ} {s₁ s₂ : ℝ}, s₁ + s₂ = 1 →
          s₁ • v + s₂ • uVec q = x → a ⬝ᵥ (v - x) = s₂ * (tmax q * ε) := by
        intro x s₁ s₂ hs hx_eq
        have hvx : v - x = s₂ • (v - uVec q) := by
          rw [← hx_eq, show s₁ = 1 - s₂ by linarith, sub_smul, one_smul, smul_sub]
          abel
        rw [hvx, dotProduct_smul, smul_eq_mul, hu_dot q]
      have hd₁ := hseg_dot hab₁ hx₁_eq
      have hd₂ := hseg_dot hab₂ hx₂_eq
      have hcomb : a ⬝ᵥ (v - (c₁ • x₁ + c₂ • x₂)) = a ⬝ᵥ (v - uVec q) :=
        congr_arg (fun z ↦ a ⬝ᵥ (v - z)) hu_eq
      have hvcomb : v - (c₁ • x₁ + c₂ • x₂) = c₁ • (v - x₁) + c₂ • (v - x₂) := by
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination v i * hcc.symm
      rw [hvcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hd₁, hd₂, hu_dot q] at hcomb
      have hb₁_le : b₁ ≤ 1 := by linarith
      have hb₂_le : b₂ ≤ 1 := by linarith
      have hb_comb : c₁ * (1 - b₁) + c₂ * (1 - b₂) = 0 := by
        have hmul : (c₁ * (1 - b₁) + c₂ * (1 - b₂)) * (tmax q * ε) = 0 := by
          linear_combination (tmax q * ε) * hcc - hcomb
        exact (mul_eq_zero.mp hmul).resolve_right hpos_u.ne'
      have hb₁_eq : b₁ = 1 := by
        have hnn₁ : 0 ≤ c₁ * (1 - b₁) := mul_nonneg hc₁.le (by linarith)
        have hnn₂ : 0 ≤ c₂ * (1 - b₂) := mul_nonneg hc₂.le (by linarith)
        have hz₁ : c₁ * (1 - b₁) = 0 := by linarith
        linarith [(mul_eq_zero.mp hz₁).resolve_left hc₁.ne']
      have ha₁_eq : a₁ = 0 := by linarith
      rw [← hx₁_eq, ha₁_eq, hb₁_eq, zero_smul, one_smul, zero_add]
    exact ⟨hv, hu_vert, hvu_ne, hext⟩
  let toNbr : E → (skeletonGraph P).neighborSet ⟨v, hv⟩ :=
    fun q ↦ ⟨⟨uVec q, (hu_adj q).2.1⟩, hu_adj q⟩
  have hinj_nbr : Function.Injective toNbr := by
    intro q₁ q₂ heq
    have hu_eq : uVec q₁ = uVec q₂ := congr_arg (fun z ↦ z.1.1) heq
    have ht_eq : tmax q₁ = tmax q₂ := by
      have hd := hu_dot q₁
      rw [hu_eq, hu_dot q₂] at hd
      exact mul_right_cancel₀ hε.ne' hd.symm
    have hsmul_eq : tmax q₁ • (q₁.1 - v) = tmax q₁ • (q₂.1 - v) := by
      have h1 : uVec q₁ - v = tmax q₁ • (q₁.1 - v) := add_sub_cancel_left _ _
      have h2 : uVec q₂ - v = tmax q₁ • (q₂.1 - v) := by
        dsimp only [uVec]
        rw [← ht_eq, add_sub_cancel_left]
      rw [← h1, hu_eq, h2]
    have hsub_eq : q₁.1 - v = q₂.1 - v :=
      smul_right_injective _ (htmax_mem q₁).1.ne' hsmul_eq
    ext1
    exact sub_left_inj.mp hsub_eq
  let fE : Fintype E := Fintype.ofInjective toNbr hinj_nbr
  let S : Finset (Fin d → ℝ) := fE.elems.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_coe : (S : Set (Fin d → ℝ)) = E := by
    ext x
    simp only [S, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨q, _, hq⟩ ↦ hq ▸ q.2, fun hx ↦ ⟨⟨x, hx⟩, fE.complete _, rfl⟩⟩
  refine ⟨S, fun q hq ↦ ?_, ?_, ?_⟩
  · have hqE : q ∈ E := hS_coe ▸ Finset.mem_coe.mpr hq
    exact hqE.1.1
  · have hcl := closure_convexHull_extremePoints hQ_comp hQ_conv
    change closure (convexHull ℝ E) = Q at hcl
    rw [← hS_coe, (S.finite_toSet.isClosed_convexHull ℝ).closure_eq] at hcl
    exact hcl.symm
  · calc S.card = @Fintype.card E fE := Finset.card_map _
      _ ≤ Fintype.card ((skeletonGraph P).neighborSet ⟨v, hv⟩) :=
          @Fintype.card_le_of_injective E _ fE _ toNbr hinj_nbr
      _ = (skeletonGraph P).degree ⟨v, hv⟩ := SimpleGraph.card_neighborSet_eq_degree _ _

/-- If `P` is a bounded $\mathcal{H}$-polytope with nonempty strict interior and `v` is a vertex
whose active constraints are all irredundant facets of `P`, then
`(skeletonGraph P).degree ⟨v, hv⟩ ≤ d` forces `(P.activeFacets v).card = d`. -/
theorem card_activeFacets_eq_of_skeletonGraph_degree_le [Fintype F]
    {P : GeomHPolytope F d} (hbdd : Bornology.IsBounded P.carrier)
    (hint : P.strictInterior.Nonempty) {v : Fin d → ℝ} (hv : v ∈ polytopeVertices P)
    (hirr : ∀ f ∈ P.activeFacets v, IsIrredundantFacet P f)
    (hdeg : (skeletonGraph P).degree ⟨v, hv⟩ ≤ d) :
    (P.activeFacets v).card = d := by
  classical
  have hfinF : Finite F := Finite.of_fintype F
  have hge : d ≤ (P.activeFacets v).card := dim_le_card_activeFacets_of_mem_polytopeVertices hv
  by_contra hne_card
  have hlt : d < (P.activeFacets v).card := lt_of_le_of_ne hge (Ne.symm hne_card)
  obtain ⟨x₀, hx₀⟩ := hint
  have hx₀P : x₀ ∈ P.carrier := P.strictInterior_subset_carrier hx₀
  have hd_pos : 0 < d := by
    by_contra! hd0
    have hd_zero : d = 0 := Nat.eq_zero_of_le_zero hd0
    subst hd_zero
    obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hlt)
    have hvx₀ : v = x₀ := by ext i; exact Fin.elim0 i
    have h1 := GeomHPolytope.mem_activeFacets_iff.mp hf₀
    have h2 := GeomHPolytope.mem_strictInterior_iff.mp hx₀ f₀
    rw [hvx₀] at h1
    linarith
  have hcard_ge_two : 2 ≤ (P.activeFacets v).card := by omega
  obtain ⟨ε, hε, hcone⟩ := exists_cone_slice_eps hv
  obtain ⟨S, hS_P, hQ_conv, hS_card_deg⟩ := exists_finset_extremePoints_slice hbdd hv hε hcone
  have hS_le_d : S.card ≤ d := hS_card_deg.trans hdeg
  let Sf : F → Finset (Fin d → ℝ) := fun f ↦ S.filter (fun q ↦ P.normal f ⬝ᵥ (q - v) = 0)
  have hSf_lt : ∀ f ∈ P.activeFacets v, (Sf f).card < S.card := fun f hf ↦ by
    have hx₀_lt : P.normal f ⬝ᵥ x₀ < P.normal f ⬝ᵥ v := by
      rw [GeomHPolytope.mem_activeFacets_iff.mp hf]
      exact GeomHPolytope.mem_strictInterior_iff.mp hx₀ f
    have hx₀v : x₀ ≠ v := fun heq ↦ by rw [heq] at hx₀_lt; exact lt_irrefl _ hx₀_lt
    obtain ⟨s₀, hs₀, hy₀P, hy₀a⟩ := ray_scale_mem_slice hv hε hcone hx₀P hx₀v
    set y₀ : Fin d → ℝ := v + s₀ • (x₀ - v)
    have hy₀Q : y₀ ∈ convexHull ℝ (S : Set (Fin d → ℝ)) := hQ_conv.subset ⟨hy₀P, hy₀a⟩
    have hy₀_neg : P.normal f ⬝ᵥ (y₀ - v) < 0 := by
      rw [show y₀ - v = s₀ • (x₀ - v) from add_sub_cancel_left _ _, dotProduct_smul, smul_eq_mul,
        dotProduct_sub]
      exact mul_neg_of_pos_of_neg hs₀ (sub_neg.mpr hx₀_lt)
    obtain ⟨w, _, _, hy₀_sub⟩ := exists_weights_sub_of_mem_convexHull hy₀Q
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hz : P.normal f ⬝ᵥ (y₀ - v) = 0 := by
      rw [hy₀_sub, dotProduct_sum]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hqf : q ∈ Sf f := heq.symm ▸ hq
      rw [dotProduct_smul, (Finset.mem_filter.mp hqf).2, smul_eq_mul, mul_zero]
    exact hy₀_neg.ne hz
  have hSf_ge : ∀ f ∈ P.activeFacets v, d - 1 ≤ (Sf f).card := fun f hf ↦ by
    obtain ⟨xf, hxfP, hxf_act⟩ := isIrredundantFacet_iff.mp (hirr f hf)
    have hxf_eq : P.normal f ⬝ᵥ xf = P.bound f :=
      GeomHPolytope.mem_activeFacets_iff.mp (hxf_act ▸ Finset.mem_singleton_self f)
    have hxf_ne_v : xf ≠ v := fun heq ↦ by
      have hc1 : (P.activeFacets xf).card = 1 := by rw [hxf_act, Finset.card_singleton]
      rw [heq] at hc1
      omega
    let imgSf : Finset (Fin d → ℝ) := (Sf f).image (· - v)
    let Wf : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (imgSf : Set (Fin d → ℝ))
    have hmem_Wf : ∀ z ∈ P.carrier, z ≠ v → P.normal f ⬝ᵥ (z - v) = 0 → z - v ∈ Wf := by
      intro z hzP hzv hzf
      obtain ⟨sz, hsz, hyzP, hyza⟩ := ray_scale_mem_slice hv hε hcone hzP hzv
      set yz : Fin d → ℝ := v + sz • (z - v)
      have hyzQ : yz ∈ convexHull ℝ (S : Set (Fin d → ℝ)) := hQ_conv.subset ⟨hyzP, hyza⟩
      have hyzf : P.normal f ⬝ᵥ (yz - v) = 0 := by
        rw [show yz - v = sz • (z - v) from add_sub_cancel_left _ _, dotProduct_smul, hzf,
          smul_eq_mul, mul_zero]
      obtain ⟨w, hyz_sum⟩ := exists_weights_filter_of_dot_eq_zero hS_P hf hyzQ hyzf
      have hyz_mem : yz - v ∈ Wf := by
        rw [hyz_sum]
        exact Submodule.sum_mem _ fun q hq ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq)))
      have hsmul : sz⁻¹ • (yz - v) ∈ Wf := Submodule.smul_mem _ sz⁻¹ hyz_mem
      rwa [show yz - v = sz • (z - v) from add_sub_cancel_left _ _, smul_smul,
        inv_mul_cancel₀ hsz.ne', one_smul] at hsmul
    have hxf_mem : xf - v ∈ Wf := hmem_Wf xf hxfP hxf_ne_v <| by
      rw [dotProduct_sub, hxf_eq, GeomHPolytope.mem_activeFacets_iff.mp hf, sub_self]
    let φf : Module.Dual ℝ (Fin d → ℝ) :=
      { toFun := fun z ↦ P.normal f ⬝ᵥ z
        map_add' := fun x y ↦ dotProduct_add _ x y
        map_smul' := fun c x ↦ by simp [dotProduct_smul] }
    have hφf_ne : φf ≠ 0 := fun hz ↦ by
      have h0 : P.normal f ⬝ᵥ (x₀ - v) = 0 := congr_fun (congr_arg DFunLike.coe hz) (x₀ - v)
      rw [dotProduct_sub, GeomHPolytope.mem_activeFacets_iff.mp hf] at h0
      linarith [GeomHPolytope.mem_strictInterior_iff.mp hx₀ f]
    have hker_dim : Module.finrank ℝ (LinearMap.ker φf) + 1 = d := by
      simpa [Module.finrank_fin_fun] using Module.Dual.finrank_ker_add_one_of_ne_zero hφf_ne
    have hker_le : LinearMap.ker φf ≤ Wf := by
      intro u hu
      have hfu : P.normal f ⬝ᵥ u = 0 := LinearMap.mem_ker.mp hu
      have hslack_xf : ∀ g ∉ ({f} : Finset F), P.normal g ⬝ᵥ xf < P.bound g := fun g hg ↦
        (GeomHPolytope.mem_carrier_iff.mp hxfP g).lt_of_ne fun heq ↦
          hg (hxf_act ▸ GeomHPolytope.mem_activeFacets_iff.mpr heq)
      obtain ⟨t, ht, hslack_t⟩ := exists_slack_step P xf u {f} hslack_xf
      set x' : Fin d → ℝ := xf - t • u
      have hx'P : x' ∈ P.carrier := by
        rw [GeomHPolytope.mem_carrier_iff]
        intro g
        by_cases hgf : g ∈ ({f} : Finset F)
        · rw [Finset.mem_singleton.mp hgf]
          simp only [x', dotProduct_sub, dotProduct_smul, hfu, smul_eq_mul, mul_zero, sub_zero,
            hxf_eq, le_refl]
        · exact (hslack_t g hgf).le
      have hx'f : P.normal f ⬝ᵥ (x' - v) = 0 := by
        simp only [x', sub_right_comm, dotProduct_sub, dotProduct_smul, hxf_eq,
          GeomHPolytope.mem_activeFacets_iff.mp hf, hfu, smul_eq_mul, mul_zero, sub_self]
      by_cases hx'v : x' = v
      · have htu : t • u = xf - v := by
          ext i
          have hi := congr_fun hx'v i
          simp only [x', Pi.sub_apply] at hi ⊢
          linarith
        have hsmul : t⁻¹ • (xf - v) ∈ Wf := Submodule.smul_mem _ t⁻¹ hxf_mem
        rwa [← htu, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hsmul
      · have hx'_mem : x' - v ∈ Wf := hmem_Wf x' hx'P hx'v hx'f
        have htu : t • u = (xf - v) - (x' - v) := by simp [x']
        have htu_mem : t • u ∈ Wf := htu ▸ Submodule.sub_mem _ hxf_mem hx'_mem
        have hsmul : t⁻¹ • (t • u) ∈ Wf := Submodule.smul_mem _ t⁻¹ htu_mem
        rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hsmul
    have h1 : Module.finrank ℝ (LinearMap.ker φf) ≤ Module.finrank ℝ Wf :=
      Submodule.finrank_mono hker_le
    have h2 : Module.finrank ℝ Wf ≤ imgSf.card := finrank_span_finset_le_card imgSf
    have h3 : imgSf.card ≤ (Sf f).card := Finset.card_image_le
    omega
  have hsdiff_one : ∀ f ∈ P.activeFacets v, (S \ Sf f).card = 1 := fun f hf ↦ by
    have hsub_Sf : Sf f ⊆ S := Finset.filter_subset _ S
    have hadd := Finset.card_sdiff_add_card_eq_card hsub_Sf
    have hlt_f := hSf_lt f hf
    have hge_f := hSf_ge f hf
    omega
  let qf : P.activeFacets v → Fin d → ℝ :=
    fun f ↦ (Finset.card_eq_one.mp (hsdiff_one f.1 f.2)).choose
  have hqf_eq : ∀ f : P.activeFacets v, S \ Sf f.1 = {qf f} :=
    fun f ↦ (Finset.card_eq_one.mp (hsdiff_one f.1 f.2)).choose_spec
  have hqf_mem : ∀ f : P.activeFacets v, qf f ∈ S := fun f ↦
    (Finset.mem_sdiff.mp (hqf_eq f ▸ Finset.mem_singleton_self (qf f))).1
  let miss : P.activeFacets v → S := fun f ↦ ⟨qf f, hqf_mem f⟩
  have hinj_miss : Function.Injective miss := by
    intro f₁ f₂ heq
    by_contra hne
    have hf_ne : f₂.1 ≠ f₁.1 := fun h ↦ hne (Subtype.ext h.symm)
    have hsdiff_eq : S \ Sf f₁.1 = S \ Sf f₂.1 := by
      rw [hqf_eq f₁, hqf_eq f₂, Subtype.mk.inj heq]
    have hSf_sub : Sf f₁.1 ⊆ Sf f₂.1 := fun q hq ↦ by
      have hqS : q ∈ S := Finset.mem_of_mem_filter q hq
      by_contra hqn
      have hmem : q ∈ S \ Sf f₂.1 := Finset.mem_sdiff.mpr ⟨hqS, hqn⟩
      rw [← hsdiff_eq] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 hq
    obtain ⟨xf₁, hxf₁P, hxf₁_act⟩ := isIrredundantFacet_iff.mp (hirr f₁.1 f₁.2)
    have hxf₁_ne_v : xf₁ ≠ v := fun hv_eq ↦ by
      have hc1 : (P.activeFacets xf₁).card = 1 := by rw [hxf₁_act, Finset.card_singleton]
      rw [hv_eq] at hc1
      omega
    obtain ⟨s₁, hs₁, hy₁P, hy₁a⟩ := ray_scale_mem_slice hv hε hcone hxf₁P hxf₁_ne_v
    set y₁ : Fin d → ℝ := v + s₁ • (xf₁ - v)
    have hy₁Q : y₁ ∈ convexHull ℝ (S : Set (Fin d → ℝ)) := hQ_conv.subset ⟨hy₁P, hy₁a⟩
    have hy₁_f1 : P.normal f₁.1 ⬝ᵥ (y₁ - v) = 0 := by
      have h1 : P.normal f₁.1 ⬝ᵥ xf₁ = P.bound f₁.1 :=
        GeomHPolytope.mem_activeFacets_iff.mp (hxf₁_act ▸ Finset.mem_singleton_self f₁.1)
      rw [show y₁ - v = s₁ • (xf₁ - v) from add_sub_cancel_left _ _, dotProduct_smul,
        dotProduct_sub, h1, GeomHPolytope.mem_activeFacets_iff.mp f₁.2, sub_self, smul_eq_mul,
        mul_zero]
    have hy₁_f2 : P.normal f₂.1 ⬝ᵥ (y₁ - v) < 0 := by
      have hf₂_not : f₂.1 ∉ P.activeFacets xf₁ := by
        rw [hxf₁_act, Finset.mem_singleton]
        exact hf_ne
      have hlt₂ : P.normal f₂.1 ⬝ᵥ xf₁ < P.bound f₂.1 :=
        (GeomHPolytope.mem_carrier_iff.mp hxf₁P f₂.1).lt_of_ne fun h ↦
          hf₂_not (GeomHPolytope.mem_activeFacets_iff.mpr h)
      rw [show y₁ - v = s₁ • (xf₁ - v) from add_sub_cancel_left _ _, dotProduct_smul, smul_eq_mul,
        dotProduct_sub, GeomHPolytope.mem_activeFacets_iff.mp f₂.2]
      exact mul_neg_of_pos_of_neg hs₁ (sub_neg.mpr hlt₂)
    obtain ⟨w, hy₁_sum⟩ := exists_weights_filter_of_dot_eq_zero hS_P f₁.2 hy₁Q hy₁_f1
    have hz₂ : P.normal f₂.1 ⬝ᵥ (y₁ - v) = 0 := by
      rw [hy₁_sum, dotProduct_sum]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hq₂ : q ∈ Sf f₂.1 := hSf_sub hq
      rw [dotProduct_smul, (Finset.mem_filter.mp hq₂).2, smul_eq_mul, mul_zero]
    exact hy₁_f2.ne hz₂
  have hcard_le_S : (P.activeFacets v).card ≤ S.card := by
    rw [← Fintype.card_coe (P.activeFacets v), ← Fintype.card_coe S]
    exact Fintype.card_le_of_injective miss hinj_miss
  omega

/-- At any vertex `v` of a bounded $\mathcal{H}$-polytope `P` with nonempty strict interior whose
active constraints at `v` are irredundant facets, `v` has degree `d` in `skeletonGraph P` if and
only if exactly `d` constraints of `P` are active at `v`. -/
theorem skeletonGraph_degree_eq_iff_card_activeFacets_eq [Fintype F]
    {P : GeomHPolytope F d} (hbdd : Bornology.IsBounded P.carrier)
    (hint : P.strictInterior.Nonempty) {v : Fin d → ℝ} (hv : v ∈ polytopeVertices P)
    (hirr : ∀ f ∈ P.activeFacets v, IsIrredundantFacet P f) :
    (skeletonGraph P).degree ⟨v, hv⟩ = d ↔ (P.activeFacets v).card = d :=
  ⟨fun hdeg ↦ card_activeFacets_eq_of_skeletonGraph_degree_le hbdd hint hv hirr hdeg.le,
    skeletonGraph_degree_eq_of_card_activeFacets_eq hbdd hv⟩

/-- A bounded irredundant $\mathcal{H}$-polytope `P` with nonempty strict interior is simple if
and only if every vertex has degree `polytopeDim P` in `skeletonGraph P`. -/
theorem isSimpleHPolytope_iff_forall_skeletonGraph_degree_eq [Fintype F]
    {P : GeomHPolytope F d} (hbdd : Bornology.IsBounded P.carrier)
    (hint : P.strictInterior.Nonempty) (hirr : ∀ f : F, IsIrredundantFacet P f) :
    IsSimpleHPolytope P ↔ ∀ v : polytopeVertices P, (skeletonGraph P).degree v = polytopeDim P := by
  have hfinF : Finite F := Finite.of_fintype F
  have hdim : polytopeDim P = d := polytopeDim_eq_of_strictInterior_nonempty P hint
  refine ⟨skeletonGraph_degree_eq_polytopeDim_of_isSimpleHPolytope hbdd hint, fun hdeg ↦ ?_⟩
  rw [isSimpleHPolytope_iff]
  intro v hv
  rw [hdim]
  refine (skeletonGraph_degree_eq_iff_card_activeFacets_eq hbdd hint hv
    (fun f _ ↦ hirr f)).mp ?_
  exact (hdeg ⟨v, hv⟩).trans hdim

end Skeleton

end Papers.arxiv_2605_26505
