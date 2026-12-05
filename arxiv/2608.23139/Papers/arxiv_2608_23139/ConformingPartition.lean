module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "The longest-edge bisection
   algorithm may produce degenerating tetrahedra", arXiv:2608.23139,
   https://arxiv.org/abs/2608.23139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.RedGreenRefinement
public import Papers.arxiv_2608_23139.Family
public import Papers.arxiv_2608_23139.OppositeEdgeRule
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conforming Edge Bisection and Partition Sequence

Formalizes the conforming simplicial partition construction from Sections 4 and 5 of Sergey
Korotov, *"The longest-edge bisection algorithm may produce degenerating tetrahedra"*
(`arXiv:2608.23139`).

## Main declarations

* **Conforming edge bisection and waiting phase**:
  `Papers.arxiv_2608_23139.bisectComplex`,
  `Papers.arxiv_2608_23139.bisectComplex_space_eq`,
  `Papers.arxiv_2608_23139.bisectComplex_isSubdivision`,
  `Papers.arxiv_2608_23139.bisectComplex_faces_finite`,
  `Papers.arxiv_2608_23139.complexMaxEdgeLength`,
  `Papers.arxiv_2608_23139.IsGlobalLongestEdgeBisectionStep`,
  `Papers.arxiv_2608_23139.IsGlobalLongestEdgeBisectionStepGt`,
  `Papers.arxiv_2608_23139.exists_globalLongestEdge_waiting_chain`.
* **Conforming partition sequence**:
  `Papers.arxiv_2608_23139.complexOfSimplex`,
  `Papers.arxiv_2608_23139.exists_next_conforming_partition`,
  `Papers.arxiv_2608_23139.partitionSeq`,
  `Papers.arxiv_2608_23139.partitionSeq_zero`,
  `Papers.arxiv_2608_23139.partitionSeq_space`,
  `Papers.arxiv_2608_23139.partitionSeq_isSubdivision_zero`,
  `Papers.arxiv_2608_23139.partitionSeq_step_transGen`,
  `Papers.arxiv_2608_23139.partitionSeq_pure_tetrahedral`,
  `Papers.arxiv_2608_23139.bisectOrbit_mem_facets_partitionSeq`,
  `Papers.arxiv_2608_23139.exists_congruent_familyE_mem_facets_partitionSeq`,
  `Papers.arxiv_2608_23139.exists_congruent_familyO_mem_facets_partitionSeq`.

## Source correspondence

* Sections 4 and 5 (`main.tex`): `bisectComplex`, `complexMaxEdgeLength`,
  `IsGlobalLongestEdgeBisectionStep`, `exists_globalLongestEdge_waiting_chain`,
  `exists_next_conforming_partition`, `partitionSeq`, `bisectOrbit_mem_facets_partitionSeq`,
  `exists_congruent_familyE_mem_facets_partitionSeq`,
  `exists_congruent_familyO_mem_facets_partitionSeq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_23139

local notation "Euc3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Conforming Edge Bisection on Geometric Simplicial Complexes -/

section EdgeBisection

private lemma midpoint_ne_left {E : Type*} [AddCommGroup E] [Module ℝ E] {u v : E}
    (huv : u ≠ v) : midpoint ℝ u v ≠ u := fun h ↦ by
  have h1 : midpoint ℝ u v -ᵥ u = 0 := by rw [h, vsub_self]
  rw [midpoint_vsub_left, invOf_eq_inv, smul_eq_zero] at h1
  rcases h1 with h2 | hvu; exacts [by norm_num at h2, huv (vsub_eq_zero_iff_eq.mp hvu).symm]

private lemma midpoint_ne_right {E : Type*} [AddCommGroup E] [Module ℝ E] {u v : E}
    (huv : u ≠ v) : midpoint ℝ u v ≠ v := by rw [midpoint_comm]; exact midpoint_ne_left huv.symm

private lemma sum_t_split_uv {E M : Type*} [DecidableEq E] [AddCommMonoid M]
    {t : Finset E} {u v : E} (huv : u ≠ v) (hu : u ∈ t) (hv : v ∈ t) (g : E → M) :
    ∑ z ∈ t, g z = g u + g v + ∑ z ∈ (t.erase u).erase v, g z := by
  rw [← Finset.add_sum_erase t g hu,
    ← Finset.add_sum_erase (t.erase u) g (Finset.mem_erase.mpr ⟨huv.symm, hv⟩), add_assoc]

private lemma sum_insert_erase_split_uv {E M : Type*} [DecidableEq E] [AddCommMonoid M]
    {t : Finset E} {u v m : E} (huv : u ≠ v) (hv : v ∈ t) (hm : m ∉ t) (g : E → M) :
    ∑ z ∈ insert m (t.erase u), g z = g m + g v + ∑ z ∈ (t.erase u).erase v, g z := by
  rw [Finset.sum_insert (fun h ↦ hm (Finset.erase_subset u t h)),
    ← Finset.add_sum_erase (t.erase u) g (Finset.mem_erase.mpr ⟨huv.symm, hv⟩), add_assoc]

private lemma exists_subset_facet_of_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} (hfin : K.faces.Finite) {s : Finset E}
    (hs : s ∈ K.faces) : ∃ r ∈ K.facets, s ⊆ r := by
  classical
  let A : Finset (Finset E) := hfin.toFinset.filter (fun r ↦ s ⊆ r)
  obtain ⟨r, hrA, hrmax⟩ := A.exists_max_image Finset.card
    ⟨s, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hs, Finset.Subset.rfl⟩⟩
  rw [Finset.mem_filter, hfin.mem_toFinset] at hrA
  refine ⟨r, (Geometry.SimplicialComplex.mem_facets).mpr ⟨hrA.1, fun t ht hrt ↦ ?_⟩, hrA.2⟩
  exact Finset.eq_of_subset_of_card_le hrt
    (hrmax t (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ht, hrA.2.trans hrt⟩))

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Face predicate for conforming bisection of a simplicial complex `K` along edge `{u, v}`. -/
def BisectComplexFace (K : Geometry.SimplicialComplex ℝ E) (u v : E) (s : Finset E) : Prop :=
  (s ∈ K.faces ∧ ¬ ({u, v} : Finset E) ⊆ s) ∨
    (s.Nonempty ∧ ∃ t ∈ K.faces, ({u, v} : Finset E) ⊆ t ∧
      (s ⊆ insert (midpoint ℝ u v) (t.erase u) ∨
        s ⊆ insert (midpoint ℝ u v) (t.erase v)))

theorem bisectComplexFace_def (K : Geometry.SimplicialComplex ℝ E) (u v : E) (s : Finset E) :
    BisectComplexFace K u v s =
      ((s ∈ K.faces ∧ ¬ ({u, v} : Finset E) ⊆ s) ∨
        (s.Nonempty ∧ ∃ t ∈ K.faces, ({u, v} : Finset E) ⊆ t ∧
          (s ⊆ insert (midpoint ℝ u v) (t.erase u) ∨
            s ⊆ insert (midpoint ℝ u v) (t.erase v)))) := rfl

private lemma midpoint_notMem_vertices {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) :
    midpoint ℝ u v ∉ K.vertices := by
  rw [← Geometry.SimplicialComplex.edgeMidpoint_pair huv_ne]
  exact Geometry.SimplicialComplex.edgeMidpoint_notMem_vertices huv_face (Finset.card_pair huv_ne)

private lemma midpoint_notMem_of_mem_faces {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) {t : Finset E}
    (ht : t ∈ K.faces) : midpoint ℝ u v ∉ t := fun hm ↦
  midpoint_notMem_vertices huv_ne huv_face
    (K.down_closed ht (Finset.singleton_subset_iff.mpr hm) (Finset.singleton_nonempty _))

private lemma affineIndependent_insert_midpoint_erase {K : Geometry.SimplicialComplex ℝ E}
    {t : Finset E} (ht : t ∈ K.faces) {u v : E} (huv_ne : u ≠ v)
    (huv_face : ({u, v} : Finset E) ∈ K.faces) (hu : u ∈ t) (hv : v ∈ t) :
    AffineIndependent ℝ ((↑) : (insert (midpoint ℝ u v) (t.erase u) : Finset E) → E) := by
  set m := midpoint ℝ u v; have hm_not := midpoint_notMem_of_mem_faces huv_ne huv_face ht
  by_contra hnot
  obtain ⟨f, hf_vec, hf_sum, x, hxS, hfx⟩ :=
    exists_nontrivial_relation_sum_zero_of_not_affine_ind hnot
  let w : E → ℝ := fun z ↦ if z = u then f m / 2 else if z = v then f v + f m / 2 else f z
  have hw_t_eq : ∀ z ∈ (t.erase u).erase v, w z = f z := fun z hz ↦ by
    have hzu := (Finset.mem_erase.mp (Finset.erase_subset v _ hz)).1
    have hzv := (Finset.mem_erase.mp hz).1; dsimp [w]; split_ifs <;> tauto
  have hwu : w u = f m / 2 := by dsimp [w]; split_ifs <;> tauto
  have hwv : w v = f v + f m / 2 := by dsimp [w]; split_ifs <;> tauto
  have hw_sum : ∑ z ∈ t, w z = 0 := by
    rw [sum_t_split_uv huv_ne hu hv w, Finset.sum_congr rfl hw_t_eq, hwu, hwv]
    rw [sum_insert_erase_split_uv huv_ne hv hm_not f] at hf_sum; linarith
  have hw_vec : ∑ z ∈ t, w z • z = 0 := by
    rw [sum_t_split_uv huv_ne hu hv (fun z ↦ w z • z),
      Finset.sum_congr rfl fun z hz ↦ by rw [hw_t_eq z hz], hwu, hwv]
    rw [sum_insert_erase_split_uv huv_ne hv hm_not (fun z ↦ f z • z)] at hf_vec
    have hmid_smul : f m • m = (f m / 2) • u + (f m / 2) • v := by
      have hm_def : m = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by
        simp only [m, midpoint_eq_smul_add, invOf_eq_inv, one_div, smul_add]
      rw [hm_def, smul_add, smul_smul, smul_smul]; ring_nf
    rw [← hf_vec, hmid_smul, add_smul]; abel
  have hw0 := (K.indep ht).eq_zero_of_sum_eq_zero_subtype hw_sum hw_vec
  have hfm0 : f m = 0 := by have h := hw0 u hu; rw [hwu] at h; linarith
  have hfv0 : f v = 0 := by have h := hw0 v hv; rw [hwv, hfm0] at h; linarith
  rcases Finset.mem_insert.mp hxS with rfl | hxe
  · exact hfx hfm0
  · by_cases hxv : x = v
    · subst hxv; exact hfx hfv0
    · have hx0 := hw0 x (Finset.erase_subset u t hxe)
      rw [hw_t_eq x (Finset.mem_erase.mpr ⟨hxv, hxe⟩)] at hx0; exact hfx hx0

private lemma bisectComplexFace_barycentric_half {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces)
    {s t : Finset E} (ht : t ∈ K.faces) (huv_t : ({u, v} : Finset E) ⊆ t)
    (hsub_u : s ⊆ insert (midpoint ℝ u v) (t.erase u))
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    x ∈ convexHull ℝ (t : Set E) ∧ K.nodalP1Basis u x ≤ K.nodalP1Basis v x ∧
      (∀ z : E, z ≠ u → z ≠ v → z ≠ midpoint ℝ u v → 0 < K.nodalP1Basis z x → z ∈ s) ∧
      (0 < K.nodalP1Basis u x → midpoint ℝ u v ∈ s) ∧
      (K.nodalP1Basis u x < K.nodalP1Basis v x → v ∈ s) := by
  set m := midpoint ℝ u v
  obtain ⟨mu, hmu0, hmu1, hmux⟩ := Finset.mem_convexHull'.mp hx
  let mu' : E → ℝ := fun z ↦ if z ∈ s then mu z else 0
  have hmu'0 : ∀ z, 0 ≤ mu' z := fun z ↦ by
    dsimp [mu']; split_ifs with hz; exacts [hmu0 z hz, le_rfl]
  have hmu'in : ∀ z ∈ s, mu' z = mu z := fun z hz ↦ by simp [mu', hz]
  have hmu'out : ∀ z ∉ s, mu' z = 0 := fun z hz ↦ by simp [mu', hz]
  have hmu'1 : ∑ z ∈ insert m (t.erase u), mu' z = 1 :=
    (Finset.sum_subset hsub_u fun z _ hz ↦ hmu'out z hz).symm.trans
      ((Finset.sum_congr rfl hmu'in).trans hmu1)
  have hmu'x : ∑ z ∈ insert m (t.erase u), mu' z • z = x :=
    ((Finset.sum_subset hsub_u (f := fun z ↦ mu' z • z)
      fun z _ hz ↦ by rw [hmu'out z hz, zero_smul]).symm).trans
      ((Finset.sum_congr rfl fun z hz ↦ congrArg (· • z) (hmu'in z hz)).trans hmux)
  have hu_t : u ∈ t := huv_t (by simp); have hv_t : v ∈ t := huv_t (by simp)
  have hm_not : m ∉ t := midpoint_notMem_of_mem_faces huv_ne huv_face ht
  have hs_sub_mt := hsub_u.trans (Finset.insert_subset_insert m (Finset.erase_subset u t))
  have hm_mem_hull : m ∈ convexHull ℝ (t : Set E) := by
    refine convexHull_mono (Finset.coe_subset.mpr huv_t) ?_
    dsimp only [m]; rw [← Geometry.SimplicialComplex.edgeMidpoint_pair huv_ne]
    exact Geometry.SimplicialComplex.edgeMidpoint_mem_convexHull
      (E := E) (Finset.card_pair huv_ne)
  have hxt : x ∈ convexHull ℝ (t : Set E) := by
    refine (convexHull_min ?_ (convex_convexHull ℝ (t : Set E))) hx
    intro y hy; rcases Finset.mem_insert.mp (hs_sub_mt (Finset.mem_coe.mp hy)) with rfl | hyt
    exacts [hm_mem_hull, subset_convexHull ℝ _ hyt]
  let w : E → ℝ := fun z ↦
    if z = u then mu' m / 2 else if z = v then mu' v + mu' m / 2 else if z = m then 0 else mu' z
  have hw_out : ∀ z ∉ t, w z = 0 := fun z hzt ↦ by
    have hzu : z ≠ u := fun h ↦ hzt (h ▸ hu_t); have hzv : z ≠ v := fun h ↦ hzt (h ▸ hv_t)
    by_cases hzm : z = m
    · subst hzm; dsimp [w]; split_ifs <;> tauto
    · have hzs : z ∉ s := fun hzs ↦ by
        rcases Finset.mem_insert.mp (hs_sub_mt hzs) with rfl | hz'
        exacts [hzm rfl, hzt hz']
      dsimp [w]; rw [hmu'out z hzs]; split_ifs <;> tauto
  have hw_t_eq : ∀ z ∈ (t.erase u).erase v, w z = mu' z := fun z hz ↦ by
    have hzu := (Finset.mem_erase.mp (Finset.erase_subset v _ hz)).1
    have hzv := (Finset.mem_erase.mp hz).1
    have hzm : z ≠ m := fun h ↦ hm_not (h ▸ Finset.erase_subset u t (Finset.erase_subset v _ hz))
    dsimp [w]; split_ifs <;> tauto
  have hwu : w u = mu' m / 2 := by dsimp [w]; split_ifs <;> tauto
  have hwv : w v = mu' v + mu' m / 2 := by dsimp [w]; split_ifs <;> tauto
  have hw1 : ∑ z ∈ t, w z = 1 := by
    rw [sum_t_split_uv huv_ne hu_t hv_t w, Finset.sum_congr rfl hw_t_eq, hwu, hwv]
    rw [sum_insert_erase_split_uv huv_ne hv_t hm_not mu'] at hmu'1; linarith
  have hwx : ∑ z ∈ t, w z • z = x := by
    rw [sum_t_split_uv huv_ne hu_t hv_t (fun z ↦ w z • z),
      Finset.sum_congr rfl fun z hz ↦ by rw [hw_t_eq z hz], hwu, hwv]
    rw [sum_insert_erase_split_uv huv_ne hv_t hm_not (fun z ↦ mu' z • z)] at hmu'x
    have hmid_smul : (mu' m) • m = (mu' m / 2) • u + (mu' m / 2) • v := by
      have hm_def : m = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by
        simp only [m, midpoint_eq_smul_add, invOf_eq_inv, one_div, smul_add]
      rw [hm_def, smul_add, smul_smul, smul_smul]; ring_nf
    rw [← hmu'x, hmid_smul, add_smul]; abel
  have hlam_eq := K.nodalP1Basis_eq_of_mem_convexHull ht hxt hw_out hw1 hwx
  have hlam_u : K.nodalP1Basis u x = mu' m / 2 := by rw [hlam_eq u, hwu]
  have hlam_v : K.nodalP1Basis v x = mu' v + mu' m / 2 := by rw [hlam_eq v, hwv]
  refine ⟨hxt, by linarith [hmu'0 v], fun z hzu hzv hzm hz ↦ ?_, fun hu_pos ↦ ?_, fun huv ↦ ?_⟩
  · have hz_eq : K.nodalP1Basis z x = mu' z := by rw [hlam_eq z]; dsimp [w]; split_ifs <;> tauto
    by_contra hzs; rw [hz_eq, hmu'out z hzs] at hz; linarith
  · by_contra hms; rw [hlam_u, hmu'out m hms] at hu_pos; linarith
  · have hv_pos : 0 < mu' v := by linarith
    by_contra hvs; rw [hmu'out v hvs] at hv_pos; linarith

private lemma bisectComplexFace_barycentric {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) {s : Finset E}
    (hs : BisectComplexFace K u v s) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    x ∈ K.space ∧
      (∃ t ∈ K.faces, x ∈ convexHull ℝ (t : Set E) ∧ s ⊆ insert (midpoint ℝ u v) t) ∧
      (∀ z : E, z ≠ u → z ≠ v → z ≠ midpoint ℝ u v → 0 < K.nodalP1Basis z x → z ∈ s) ∧
      (0 < K.nodalP1Basis u x → 0 < K.nodalP1Basis v x → midpoint ℝ u v ∈ s) ∧
      (K.nodalP1Basis v x < K.nodalP1Basis u x → u ∈ s) ∧
      (K.nodalP1Basis u x < K.nodalP1Basis v x → v ∈ s) := by
  have hlam_nn : ∀ z, 0 ≤ K.nodalP1Basis z x := fun z ↦ K.nodalP1Basis_nonneg z x
  rcases hs with ⟨hsK, hnot_uv⟩ | ⟨_, t, ht, huv_t, hsub⟩
  · obtain ⟨mu, _, hmu1, hmux⟩ := Finset.mem_convexHull'.mp hx
    let mu' : E → ℝ := fun z ↦ if z ∈ s then mu z else 0
    have hmu'in : ∀ z ∈ s, mu' z = mu z := fun z hz ↦ by simp [mu', hz]
    have hmu'out : ∀ z ∉ s, mu' z = 0 := fun z hz ↦ by simp [mu', hz]
    have hlam_eq := K.nodalP1Basis_eq_of_mem_convexHull hsK hx hmu'out
      ((Finset.sum_congr rfl hmu'in).trans hmu1)
      ((Finset.sum_congr rfl fun z hz ↦ congrArg (· • z) (hmu'in z hz)).trans hmux)
    have hmem : ∀ z, 0 < K.nodalP1Basis z x → z ∈ s := fun z hz ↦ by
      by_contra hzs; rw [hlam_eq z, hmu'out z hzs] at hz; linarith
    refine ⟨K.convexHull_subset_space hsK hx, ⟨s, hsK, hx, Finset.subset_insert _ _⟩,
      fun z _ _ _ hz ↦ hmem z hz, fun hu hv ↦ (hnot_uv (Finset.insert_subset_iff.mpr
        ⟨hmem u hu, Finset.singleton_subset_iff.mpr (hmem v hv)⟩)).elim,
      fun hvu ↦ hmem u ((hlam_nn v).trans_lt hvu), fun huv ↦ hmem v ((hlam_nn u).trans_lt huv)⟩
  · rcases hsub with hsub_u | hsub_v
    · obtain ⟨hxt, hle, hother, hm_u, hv⟩ :=
        bisectComplexFace_barycentric_half huv_ne huv_face ht huv_t hsub_u hx
      exact ⟨K.convexHull_subset_space ht hxt,
        ⟨t, ht, hxt, hsub_u.trans (Finset.insert_subset_insert _ (Finset.erase_subset _ _))⟩,
        hother, fun hu _ ↦ hm_u hu, fun hvu ↦ by linarith, hv⟩
    · have huv_face' : ({v, u} : Finset E) ∈ K.faces := by rwa [Finset.pair_comm]
      have huv_t' : ({v, u} : Finset E) ⊆ t := by rwa [Finset.pair_comm]
      have hsub_v' : s ⊆ insert (midpoint ℝ v u) (t.erase v) := by rwa [midpoint_comm]
      obtain ⟨hxt, hle, hother, hm_v, hu⟩ :=
        bisectComplexFace_barycentric_half huv_ne.symm huv_face' ht huv_t' hsub_v' hx
      exact ⟨K.convexHull_subset_space ht hxt,
        ⟨t, ht, hxt, hsub_v.trans (Finset.insert_subset_insert _ (Finset.erase_subset _ _))⟩,
        fun z hzu hzv hzm ↦ hother z hzv hzu (by rwa [midpoint_comm] at hzm),
        fun _ hv ↦ by rw [midpoint_comm]; exact hm_v hv, hu, fun huv ↦ by linarith⟩

private noncomputable def bisectWeights (K : Geometry.SimplicialComplex ℝ E)
    (u v x z : E) : ℝ :=
  let cmin := min (K.nodalP1Basis u x) (K.nodalP1Basis v x)
  if z = midpoint ℝ u v then 2 * cmin
  else if z = u then K.nodalP1Basis u x - cmin
  else if z = v then K.nodalP1Basis v x - cmin
  else K.nodalP1Basis z x

private lemma bisectWeights_midpoint (K : Geometry.SimplicialComplex ℝ E) (u v x : E) :
    bisectWeights K u v x (midpoint ℝ u v) =
      2 * min (K.nodalP1Basis u x) (K.nodalP1Basis v x) := by simp [bisectWeights]

private lemma bisectWeights_left (K : Geometry.SimplicialComplex ℝ E) {u v : E} (huv : u ≠ v)
    (x : E) :
    bisectWeights K u v x u =
      K.nodalP1Basis u x - min (K.nodalP1Basis u x) (K.nodalP1Basis v x) := by
  simp [bisectWeights, (midpoint_ne_left huv).symm]

private lemma bisectWeights_right (K : Geometry.SimplicialComplex ℝ E) {u v : E} (huv : u ≠ v)
    (x : E) :
    bisectWeights K u v x v =
      K.nodalP1Basis v x - min (K.nodalP1Basis u x) (K.nodalP1Basis v x) := by
  simp [bisectWeights, (midpoint_ne_right huv).symm, huv.symm]

private lemma bisectWeights_other (K : Geometry.SimplicialComplex ℝ E) {u v z : E}
    (hzm : z ≠ midpoint ℝ u v) (hzu : z ≠ u) (hzv : z ≠ v) (x : E) :
    bisectWeights K u v x z = K.nodalP1Basis z x := by
  simp [bisectWeights, hzm, hzu, hzv]

private lemma bisectWeights_nonneg (K : Geometry.SimplicialComplex ℝ E) (u v x z : E) :
    0 ≤ bisectWeights K u v x z := by
  dsimp [bisectWeights]; split_ifs
  · exact mul_nonneg (by norm_num) (le_min (K.nodalP1Basis_nonneg u x) (K.nodalP1Basis_nonneg v x))
  · exact sub_nonneg.mpr (min_le_left _ _)
  · exact sub_nonneg.mpr (min_le_right _ _)
  · exact K.nodalP1Basis_nonneg z x

private lemma bisectWeights_repr {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) {t : Finset E}
    (ht : t ∈ K.faces) {x : E} (hxt : x ∈ convexHull ℝ (t : Set E)) :
    let T0 := insert (midpoint ℝ u v) (insert u (insert v t))
    ∑ z ∈ T0, bisectWeights K u v x z = 1 ∧
      ∑ z ∈ T0, bisectWeights K u v x z • z = x := by
  set m := midpoint ℝ u v; set cmin := min (K.nodalP1Basis u x) (K.nodalP1Basis v x)
  let nu := bisectWeights K u v x; let S_uvt := insert u (insert v t)
  have hm_not : m ∉ t := midpoint_notMem_of_mem_faces huv_ne huv_face ht
  have hm_not_uvt : m ∉ S_uvt := by
    simp only [S_uvt, Finset.mem_insert, not_or]
    exact ⟨midpoint_ne_left huv_ne, midpoint_ne_right huv_ne, hm_not⟩
  have hlam_out : ∀ z ∉ t, K.nodalP1Basis z x = 0 := fun z hzt ↦
    K.nodalP1Basis_of_notMem_face ht hxt hzt
  have hsub_t : t ⊆ S_uvt := (Finset.subset_insert v t).trans (Finset.subset_insert u _)
  have hlam1_uvt : ∑ z ∈ S_uvt, K.nodalP1Basis z x = 1 :=
    (Finset.sum_subset hsub_t fun z _ hzt ↦ hlam_out z hzt).symm.trans
      (K.sum_nodalP1Basis_on_face ht hxt)
  have hlamx_uvt : ∑ z ∈ S_uvt, K.nodalP1Basis z x • z = x :=
    ((Finset.sum_subset hsub_t (f := fun z ↦ K.nodalP1Basis z x • z)
      fun z _ hzt ↦ by rw [hlam_out z hzt, zero_smul]).symm).trans
      (K.sum_nodalP1Basis_smul_on_face ht hxt)
  have hu_mem : u ∈ S_uvt := Finset.mem_insert_self _ _
  have hv_mem : v ∈ S_uvt := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hnu_rest : ∀ z ∈ (S_uvt.erase u).erase v, nu z = K.nodalP1Basis z x := fun z hz ↦
    bisectWeights_other K (fun h ↦ hm_not_uvt (by
      dsimp only [m]; rw [← h]; exact Finset.erase_subset u _ (Finset.erase_subset v _ hz)))
      (Finset.mem_erase.mp (Finset.erase_subset v _ hz)).1 (Finset.mem_erase.mp hz).1 x
  have hnum : nu m = 2 * cmin := bisectWeights_midpoint K u v x
  have hnuu : nu u = K.nodalP1Basis u x - cmin := bisectWeights_left K huv_ne x
  have hnuv : nu v = K.nodalP1Basis v x - cmin := bisectWeights_right K huv_ne x
  refine ⟨?_, ?_⟩
  · change ∑ z ∈ insert m S_uvt, nu z = 1
    rw [Finset.sum_insert hm_not_uvt, sum_t_split_uv huv_ne hu_mem hv_mem nu,
      Finset.sum_congr rfl hnu_rest, hnum, hnuu, hnuv]
    rw [sum_t_split_uv huv_ne hu_mem hv_mem (fun z ↦ K.nodalP1Basis z x)] at hlam1_uvt; linarith
  · change ∑ z ∈ insert m S_uvt, nu z • z = x
    have hmid_comb : (2 * cmin) • m + (K.nodalP1Basis u x - cmin) • u +
        (K.nodalP1Basis v x - cmin) • v = K.nodalP1Basis u x • u + K.nodalP1Basis v x • v := by
      have hm_def : m = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by
        simp only [m, midpoint_eq_smul_add, invOf_eq_inv, one_div, smul_add]
      rw [hm_def, smul_add, smul_smul, smul_smul, sub_smul, sub_smul,
        show (2 * cmin) * (1 / 2 : ℝ) = cmin by ring]; abel
    calc ∑ z ∈ insert m S_uvt, nu z • z
        = nu m • m + (nu u • u + nu v • v + ∑ z ∈ (S_uvt.erase u).erase v, nu z • z) := by
          rw [Finset.sum_insert hm_not_uvt, sum_t_split_uv huv_ne hu_mem hv_mem (fun z ↦ nu z • z)]
      _ = ((2 * cmin) • m + (K.nodalP1Basis u x - cmin) • u + (K.nodalP1Basis v x - cmin) • v) +
            ∑ z ∈ (S_uvt.erase u).erase v, K.nodalP1Basis z x • z := by
          rw [hnum, hnuu, hnuv, Finset.sum_congr rfl fun z hz ↦ by rw [hnu_rest z hz]]; abel
      _ = K.nodalP1Basis u x • u + K.nodalP1Basis v x • v +
            ∑ z ∈ (S_uvt.erase u).erase v, K.nodalP1Basis z x • z := by rw [hmid_comb]
      _ = ∑ z ∈ S_uvt, K.nodalP1Basis z x • z :=
          (sum_t_split_uv huv_ne hu_mem hv_mem (fun z ↦ K.nodalP1Basis z x • z)).symm
      _ = x := hlamx_uvt

private lemma mem_convexHull_of_bisectWeights_zero {K : Geometry.SimplicialComplex ℝ E}
    {u v : E} (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces)
    {t F : Finset E} (ht : t ∈ K.faces) {x : E} (hxt : x ∈ convexHull ℝ (t : Set E))
    (hsub : F ⊆ insert (midpoint ℝ u v) (insert u (insert v t)))
    (hzero : ∀ z ∈ insert (midpoint ℝ u v) (insert u (insert v t)),
      z ∉ F → bisectWeights K u v x z = 0) :
    x ∈ convexHull ℝ (F : Set E) := by
  obtain ⟨h1, hx⟩ := bisectWeights_repr huv_ne huv_face ht hxt
  have hFx : ∑ z ∈ F, bisectWeights K u v x z • z = x :=
    (Finset.sum_subset hsub (f := fun z ↦ bisectWeights K u v x z • z)
      fun z hzT hzF ↦ by rw [hzero z hzT hzF, zero_smul]).trans hx
  rw [← hFx]
  exact (convex_convexHull ℝ (F : Set E)).sum_mem (fun z _ ↦ bisectWeights_nonneg K u v x z)
    ((Finset.sum_subset hsub hzero).trans h1)
    (fun z hz ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hz))

/-- **Conforming edge bisection of a geometric simplicial complex `K` along an edge `{u, v}`**:
every simplex of `K` containing `{u, v}` is bisected into two half-simplices sharing the midpoint
`midpoint ℝ u v`, while every simplex not containing `{u, v}` is preserved intact. -/
noncomputable def bisectComplex (K : Geometry.SimplicialComplex ℝ E) {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s : Finset E | BisectComplexFace K u v s}
  isRelLowerSet_faces := by
    intro s hs; refine ⟨?_, fun s' hss' hs'ne ↦ ?_⟩
    · rcases hs with ⟨hsK, -⟩ | ⟨hsne, -⟩; exacts [K.nonempty_of_mem_faces hsK, hsne]
    · rcases hs with ⟨hsK, hnot⟩ | ⟨-, t, ht, huv_t, hsub⟩
      · exact Or.inl ⟨K.down_closed hsK hss' hs'ne, fun h ↦ hnot (h.trans hss')⟩
      · refine Or.inr ⟨hs'ne, t, ht, huv_t, ?_⟩
        rcases hsub with h | h; exacts [Or.inl (hss'.trans h), Or.inr (hss'.trans h)]
  indep := by
    intro s hs
    rcases hs with ⟨hsK, -⟩ | ⟨-, t, ht, huv_t, hsub⟩
    · exact K.indep hsK
    · have hu : u ∈ t := huv_t (by simp); have hv : v ∈ t := huv_t (by simp)
      rcases hsub with h | h
      · exact (affineIndependent_insert_midpoint_erase ht huv_ne huv_face hu hv).mono
          (Finset.coe_subset.mpr h)
      · have huv_face' : ({v, u} : Finset E) ∈ K.faces := by rwa [Finset.pair_comm]
        have h' := affineIndependent_insert_midpoint_erase ht huv_ne.symm huv_face' hv hu
        rw [midpoint_comm] at h'; exact h'.mono (Finset.coe_subset.mpr h)
  inter_subset_convexHull := by
    intro s₁ s₂ hs₁ hs₂ x ⟨hx₁, hx₂⟩
    obtain ⟨_, ⟨t, ht, hxt, _⟩, h1_other, h1_m, h1_u, h1_v⟩ :=
      bisectComplexFace_barycentric huv_ne huv_face hs₁ hx₁
    obtain ⟨_, _, h2_other, h2_m, h2_u, h2_v⟩ :=
      bisectComplexFace_barycentric huv_ne huv_face hs₂ hx₂
    let F : Finset E := (insert (midpoint ℝ u v) (insert u (insert v t))).filter
      (fun z ↦ 0 < bisectWeights K u v x z)
    have hF_sub : F ⊆ s₁ ∩ s₂ := by
      intro z hz; have hz_pos : 0 < bisectWeights K u v x z := (Finset.mem_filter.mp hz).2
      refine Finset.mem_inter.mpr ?_
      by_cases hzm : z = midpoint ℝ u v
      · rw [hzm, bisectWeights_midpoint] at hz_pos
        have hpos : 0 < min (K.nodalP1Basis u x) (K.nodalP1Basis v x) := by linarith
        rw [hzm]; exact ⟨h1_m (hpos.trans_le (min_le_left _ _))
          (hpos.trans_le (min_le_right _ _)), h2_m (hpos.trans_le (min_le_left _ _))
          (hpos.trans_le (min_le_right _ _))⟩
      · by_cases hzu : z = u
        · rw [hzu, bisectWeights_left K huv_ne] at hz_pos
          have hvu : K.nodalP1Basis v x < K.nodalP1Basis u x := by
            rcases min_cases (K.nodalP1Basis u x) (K.nodalP1Basis v x) <;> linarith
          rw [hzu]; exact ⟨h1_u hvu, h2_u hvu⟩
        · by_cases hzv : z = v
          · rw [hzv, bisectWeights_right K huv_ne] at hz_pos
            have huv : K.nodalP1Basis u x < K.nodalP1Basis v x := by
              rcases min_cases (K.nodalP1Basis u x) (K.nodalP1Basis v x) <;> linarith
            rw [hzv]; exact ⟨h1_v huv, h2_v huv⟩
          · rw [bisectWeights_other K hzm hzu hzv] at hz_pos
            exact ⟨h1_other z hzu hzv hzm hz_pos, h2_other z hzu hzv hzm hz_pos⟩
    have hF_mem : x ∈ convexHull ℝ (F : Set E) :=
      mem_convexHull_of_bisectWeights_zero huv_ne huv_face ht hxt (Finset.filter_subset _ _)
        fun z hzT hzF ↦ by
          simp only [F, Finset.mem_filter] at hzF
          exact le_antisymm (not_lt.mp fun h ↦ hzF ⟨hzT, h⟩) (bisectWeights_nonneg K u v x z)
    refine convexHull_mono ?_ hF_mem
    rw [← Finset.coe_inter]; exact Finset.coe_subset.mpr hF_sub

@[simp, grind =]
theorem mem_bisectComplex_faces_iff {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) {s : Finset E} :
    s ∈ (bisectComplex K huv_ne huv_face).faces ↔ BisectComplexFace K u v s :=
  Iff.rfl

private lemma mem_convexHull_insert_midpoint_erase_of_le {K : Geometry.SimplicialComplex ℝ E}
    {u v : E} (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces)
    {t : Finset E} (ht : t ∈ K.faces) (huv_t : ({u, v} : Finset E) ⊆ t) {x : E}
    (hxt : x ∈ convexHull ℝ (t : Set E)) (hle : K.nodalP1Basis u x ≤ K.nodalP1Basis v x) :
    x ∈ convexHull ℝ ((insert (midpoint ℝ u v) (t.erase u) : Finset E) : Set E) := by
  refine mem_convexHull_of_bisectWeights_zero huv_ne huv_face ht hxt
    (Finset.insert_subset_insert _ ((Finset.erase_subset u t).trans
      ((Finset.subset_insert v t).trans (Finset.subset_insert u _)))) fun z _ hz ↦ ?_
  have hzm : z ≠ midpoint ℝ u v := fun h ↦ hz (h ▸ Finset.mem_insert_self _ _)
  by_cases hzu : z = u
  · rw [hzu, bisectWeights_left K huv_ne, min_eq_left hle, sub_self]
  · have hzt : z ∉ t := fun hzt ↦
      hz (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzu, hzt⟩))
    have hzv : z ≠ v := fun h ↦ hzt (h ▸ huv_t (by simp))
    rw [bisectWeights_other K hzm hzu hzv, K.nodalP1Basis_of_notMem_face ht hxt hzt]

/-- Edge bisection preserves the underlying polyhedral space `K.space`. -/
theorem bisectComplex_space_eq {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) :
    (bisectComplex K huv_ne huv_face).space = K.space := by
  ext x; rw [Geometry.SimplicialComplex.mem_space_iff, Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨_, ⟨t, ht, hxt, _⟩, _⟩ := bisectComplexFace_barycentric huv_ne huv_face hs hxs
    exact ⟨t, ht, hxt⟩
  · rintro ⟨t, ht, hxt⟩
    by_cases huv_t : ({u, v} : Finset E) ⊆ t
    · rcases le_total (K.nodalP1Basis u x) (K.nodalP1Basis v x) with hle | hle
      · exact ⟨insert (midpoint ℝ u v) (t.erase u),
          Or.inr ⟨Finset.insert_nonempty _ _, t, ht, huv_t, Or.inl Finset.Subset.rfl⟩,
          mem_convexHull_insert_midpoint_erase_of_le huv_ne huv_face ht huv_t hxt hle⟩
      · have huv_face' : ({v, u} : Finset E) ∈ K.faces := by rwa [Finset.pair_comm]
        have huv_t' : ({v, u} : Finset E) ⊆ t := by rwa [Finset.pair_comm]
        refine ⟨insert (midpoint ℝ u v) (t.erase v),
          Or.inr ⟨Finset.insert_nonempty _ _, t, ht, huv_t, Or.inr Finset.Subset.rfl⟩, ?_⟩
        rw [midpoint_comm]
        exact mem_convexHull_insert_midpoint_erase_of_le huv_ne.symm huv_face' ht huv_t' hxt hle
    · exact ⟨t, Or.inl ⟨ht, huv_t⟩, hxt⟩

/-- `bisectComplex K huv_ne huv_face` is a genuine simplicial subdivision of `K`. -/
theorem bisectComplex_isSubdivision {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) :
    (bisectComplex K huv_ne huv_face).IsSubdivision K := by
  refine ⟨bisectComplex_space_eq huv_ne huv_face, fun s hs ↦ ?_⟩
  rcases hs with ⟨hsK, -⟩ | ⟨-, t, ht, huv_t, hsub⟩
  · exact ⟨s, hsK, subset_rfl⟩
  · refine ⟨t, ht, convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ (t : Set E))⟩
    have hm_mem : midpoint ℝ u v ∈ convexHull ℝ (t : Set E) := by
      refine convexHull_mono (Finset.coe_subset.mpr huv_t) ?_
      rw [← Geometry.SimplicialComplex.edgeMidpoint_pair huv_ne]
      exact Geometry.SimplicialComplex.edgeMidpoint_mem_convexHull
        (E := E) (Finset.card_pair huv_ne)
    have hy' : y ∈ insert (midpoint ℝ u v) t := by
      rcases hsub with h | h
      · exact Finset.insert_subset_insert _ (Finset.erase_subset u t) (h (Finset.mem_coe.mp hy))
      · exact Finset.insert_subset_insert _ (Finset.erase_subset v t) (h (Finset.mem_coe.mp hy))
    rcases Finset.mem_insert.mp hy' with rfl | hyt; exacts [hm_mem, subset_convexHull ℝ _ hyt]

/-- Edge bisection preserves finiteness of the face set. -/
theorem bisectComplex_faces_finite {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) (hfin : K.faces.Finite) :
    (bisectComplex K huv_ne huv_face).faces.Finite := by
  classical
  set m := midpoint ℝ u v; let F := hfin.toFinset
  let U := F ∪ F.image (fun t ↦ insert m (t.erase u)) ∪ F.image (fun t ↦ insert m (t.erase v))
  refine (U.biUnion Finset.powerset).finite_toSet.subset fun s hs ↦ ?_
  rw [Finset.mem_coe, Finset.mem_biUnion]
  rcases hs with ⟨hsK, -⟩ | ⟨-, t, ht, -, hsub⟩
  · exact ⟨s, Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hsK)),
      Finset.mem_powerset.mpr Finset.Subset.rfl⟩
  · rcases hsub with h | h
    · exact ⟨insert m (t.erase u), Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr ht))), Finset.mem_powerset.mpr h⟩
    · exact ⟨insert m (t.erase v), Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (hfin.mem_toFinset.mpr ht)), Finset.mem_powerset.mpr h⟩

/-- The bisected edge `{u, v}` is removed from the faces of `bisectComplex`. -/
theorem notMem_bisectComplex_faces_pair {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) :
    ({u, v} : Finset E) ∉ (bisectComplex K huv_ne huv_face).faces := by
  rintro (⟨-, hnot⟩ | ⟨-, t, -, -, hsub⟩)
  · exact hnot Finset.Subset.rfl
  · rcases hsub with h | h
    · rcases Finset.mem_insert.mp (h (by simp : u ∈ ({u, v} : Finset E))) with hum | hue
      exacts [midpoint_ne_left huv_ne hum.symm, Finset.notMem_erase u t hue]
    · rcases Finset.mem_insert.mp (h (by simp : v ∈ ({u, v} : Finset E))) with hvm | hve
      exacts [midpoint_ne_right huv_ne hvm.symm, Finset.notMem_erase v t hve]

/-- Every face of `K` not containing `{u, v}` remains a face of `bisectComplex`. -/
theorem mem_bisectComplex_faces_of_not_subset {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) {s : Finset E}
    (hs : s ∈ K.faces) (hnot : ¬ ({u, v} : Finset E) ⊆ s) :
    s ∈ (bisectComplex K huv_ne huv_face).faces := Or.inl ⟨hs, hnot⟩

/-- Every facet of `K` not containing `{u, v}` remains a facet of `bisectComplex`. -/
theorem mem_bisectComplex_facets_of_not_subset {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) {t : Finset E}
    (ht : t ∈ K.facets) (hnot : ¬ ({u, v} : Finset E) ⊆ t) :
    t ∈ (bisectComplex K huv_ne huv_face).facets := by
  rw [Geometry.SimplicialComplex.mem_facets] at ht ⊢
  refine ⟨Or.inl ⟨ht.1, hnot⟩, fun s hs hts ↦ ?_⟩
  rcases hs with ⟨hsK, -⟩ | ⟨-, r, hrK, huv_r, hsub⟩
  · exact ht.2 s hsK hts
  · exfalso
    have hm_not : midpoint ℝ u v ∉ t := midpoint_notMem_of_mem_faces huv_ne huv_face ht.1
    have htr : t ⊆ r := fun z hzt ↦ by
      have hzm : z ≠ midpoint ℝ u v := fun h ↦ hm_not (h ▸ hzt)
      rcases hsub with h | h <;> rcases Finset.mem_insert.mp (h (hts hzt)) with rfl | hzr
      exacts [(hzm rfl).elim, Finset.erase_subset u r hzr,
        (hzm rfl).elim, Finset.erase_subset v r hzr]
    rw [← ht.2 r hrK htr] at huv_r; exact hnot huv_r

/-- Bisecting `{u, v}` splits every facet `t` containing `{u, v}` into two facets sharing the
midpoint, namely `insert (midpoint ℝ u v) (t.erase u)` and `insert (midpoint ℝ u v) (t.erase v)`. -/
theorem insert_midpoint_erase_left_mem_facets {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) {t : Finset E}
    (ht : t ∈ K.facets) (huv_t : ({u, v} : Finset E) ⊆ t) :
    insert (midpoint ℝ u v) (t.erase u) ∈ (bisectComplex K huv_ne huv_face).facets := by
  rw [Geometry.SimplicialComplex.mem_facets] at ht ⊢
  refine ⟨Or.inr ⟨Finset.insert_nonempty _ _, t, ht.1, huv_t, Or.inl Finset.Subset.rfl⟩,
    fun s hs hsub ↦ ?_⟩
  have hv_mem : v ∈ insert (midpoint ℝ u v) (t.erase u) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv_ne.symm, huv_t (by simp)⟩)
  rcases hs with ⟨hsK, -⟩ | ⟨-, r, hrK, huv_r, hsr⟩
  · exact (midpoint_notMem_of_mem_faces huv_ne huv_face hsK
      (hsub (Finset.mem_insert_self _ _))).elim
  · rcases hsr with hsr_u | hsr_v
    · have htr : t ⊆ r := fun z hzt ↦ by
        by_cases hzu : z = u
        · subst hzu; exact huv_r (by simp)
        · rcases Finset.mem_insert.mp (hsr_u (hsub (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hzu, hzt⟩)))) with rfl | hzr
          exacts [(midpoint_notMem_of_mem_faces huv_ne huv_face ht.1 hzt).elim,
            Finset.erase_subset u r hzr]
      rw [← ht.2 r hrK htr] at hsr_u; exact Finset.Subset.antisymm hsub hsr_u
    · exfalso; rcases Finset.mem_insert.mp (hsr_v (hsub hv_mem)) with hvm | hvr
      exacts [midpoint_ne_right huv_ne hvm.symm, Finset.notMem_erase v r hvr]

/-- Bisecting `{u, v}` splits every facet `t` containing `{u, v}` into a second facet
`insert (midpoint ℝ u v) (t.erase v)` sharing the midpoint. -/
theorem insert_midpoint_erase_right_mem_facets {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) {t : Finset E}
    (ht : t ∈ K.facets) (huv_t : ({u, v} : Finset E) ⊆ t) :
    insert (midpoint ℝ u v) (t.erase v) ∈ (bisectComplex K huv_ne huv_face).facets := by
  have huv_face' : ({v, u} : Finset E) ∈ K.faces := by rwa [Finset.pair_comm]
  have huv_t' : ({v, u} : Finset E) ⊆ t := by rwa [Finset.pair_comm]
  have h := insert_midpoint_erase_left_mem_facets huv_ne.symm huv_face' ht huv_t'
  have hcm : (bisectComplex K huv_ne huv_face).facets =
      (bisectComplex K huv_ne.symm huv_face').facets := by
    congr 1; ext s; simp only [mem_bisectComplex_faces_iff, BisectComplexFace]
    rw [Finset.pair_comm v u, midpoint_comm v u]
    exact or_congr_right (and_congr_right fun _ ↦
      exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_comm)
  rwa [hcm, midpoint_comm]

/-- Pure `d`-dimensionality (`∀ s ∈ K.facets, s.card = d + 1`) is preserved by edge bisection on
finite complexes. -/
theorem bisectComplex_facets_card {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) (hfin : K.faces.Finite)
    {n : ℕ} (hpure : ∀ s ∈ K.facets, s.card = n) :
    ∀ s ∈ (bisectComplex K huv_ne huv_face).facets, s.card = n := by
  intro s hs; rw [Geometry.SimplicialComplex.mem_facets] at hs
  rcases hs.1 with ⟨hsK, hnot⟩ | ⟨-, t, htK, huv_t, hsub⟩
  · obtain ⟨r, hr_fac, hsr⟩ := exists_subset_facet_of_finite hfin hsK
    have hnot_r : ¬ ({u, v} : Finset E) ⊆ r := fun huv_r ↦ by
      have hm_not := midpoint_notMem_of_mem_faces huv_ne huv_face hsK
      have hcontra : ∀ {w : E}, w ∉ s → w ∈ ({u, v} : Finset E) →
          insert (midpoint ℝ u v) (r.erase w) ∈ (bisectComplex K huv_ne huv_face).faces →
          False := fun {w} hws _ hmem ↦ hm_not ((hs.2 _ hmem fun z hzs ↦
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hws (h ▸ hzs), hsr hzs⟩)) ▸
              Finset.mem_insert_self _ _)
      by_cases hus : u ∈ s
      · exact hcontra (fun hvs ↦ hnot (Finset.insert_subset_iff.mpr ⟨hus,
          Finset.singleton_subset_iff.mpr hvs⟩)) (by simp)
          (Or.inr ⟨Finset.insert_nonempty _ _, r, hr_fac.1, huv_r, Or.inr Finset.Subset.rfl⟩)
      · exact hcontra hus (by simp)
          (Or.inr ⟨Finset.insert_nonempty _ _, r, hr_fac.1, huv_r, Or.inl Finset.Subset.rfl⟩)
    rw [hs.2 r (mem_bisectComplex_facets_of_not_subset huv_ne huv_face hr_fac hnot_r).1 hsr]
    exact hpure r hr_fac
  · obtain ⟨r, hr_fac, htr⟩ := exists_subset_facet_of_finite hfin htK
    have huv_r := huv_t.trans htr
    have hm_not_r := midpoint_notMem_of_mem_faces huv_ne huv_face hr_fac.1
    have hcard : ∀ {w : E}, w ∈ ({u, v} : Finset E) →
        insert (midpoint ℝ u v) (r.erase w) ∈ (bisectComplex K huv_ne huv_face).facets →
        s ⊆ insert (midpoint ℝ u v) (r.erase w) → s.card = n := fun {w} hw hfac hsw ↦ by
      rw [hs.2 _ hfac.1 hsw, Finset.card_insert_of_notMem (fun hm ↦ hm_not_r
        (Finset.erase_subset w r hm)), Finset.card_erase_add_one (huv_r hw)]
      exact hpure r hr_fac
    rcases hsub with h | h
    · exact hcard (by simp) (insert_midpoint_erase_left_mem_facets huv_ne huv_face hr_fac huv_r)
        (h.trans (Finset.insert_subset_insert _ (Finset.erase_subset_erase _ htr)))
    · exact hcard (by simp) (insert_midpoint_erase_right_mem_facets huv_ne huv_face hr_fac huv_r)
        (h.trans (Finset.insert_subset_insert _ (Finset.erase_subset_erase _ htr)))

/-- Structural classification of all `1`-faces (edges) of `bisectComplex K huv_ne huv_face`. -/
theorem bisectComplex_edge_cases {K : Geometry.SimplicialComplex ℝ E} {u v : E}
    (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset E) ∈ K.faces) {e : Finset E}
    (hef : e ∈ (bisectComplex K huv_ne huv_face).faces) (hec : e.card = 2) :
    (e ∈ K.faces ∧ e ≠ {u, v}) ∨ e = {midpoint ℝ u v, u} ∨ e = {midpoint ℝ u v, v} ∨
      ∃ z : E, z ≠ u ∧ z ≠ v ∧ ({u, v, z} : Finset E) ∈ K.faces ∧
        e = {midpoint ℝ u v, z} := by
  set m := midpoint ℝ u v
  rcases hef with ⟨heK, hnot⟩ | ⟨-, t, htK, huv_t, hsub⟩
  · exact Or.inl ⟨heK, fun heq ↦ hnot (by rw [heq])⟩
  · have hmem_t : ∀ z ∈ e, z ≠ m → z ∈ t := fun z hze hzm ↦ by
      rcases hsub with h | h <;> rcases Finset.mem_insert.mp (h hze) with rfl | hzr
      exacts [(hzm rfl).elim, Finset.erase_subset u t hzr,
        (hzm rfl).elim, Finset.erase_subset v t hzr]
    by_cases hm : m ∈ e
    · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hm, hec])
      have hz_mem : z ∈ e.erase m := by rw [hz_eq]; exact Finset.mem_singleton_self z
      have hzt := hmem_t z (Finset.erase_subset m e hz_mem) (Finset.mem_erase.mp hz_mem).1
      have he_eq : e = {m, z} := by rw [← Finset.insert_erase hm, hz_eq]
      by_cases hzu : z = u; · subst hzu; exact Or.inr (Or.inl he_eq)
      · by_cases hzv : z = v; · subst hzv; exact Or.inr (Or.inr (Or.inl he_eq))
        · refine Or.inr (Or.inr (Or.inr ⟨z, hzu, hzv, K.down_closed htK (fun w hw ↦ ?_)
              (Finset.insert_nonempty _ _), he_eq⟩))
          rcases Finset.mem_insert.mp hw with rfl | hw'; · exact huv_t (by simp)
          · rcases Finset.mem_insert.mp hw' with rfl | hw''
            exacts [huv_t (by simp), (Finset.mem_singleton.mp hw'') ▸ hzt]
    · refine Or.inl ⟨K.down_closed htK (fun z hze ↦ hmem_t z hze (fun h ↦ hm (h ▸ hze)))
          (Finset.card_pos.mp (by omega)), fun heq ↦ ?_⟩
      rcases hsub with h | h
      · rcases Finset.mem_insert.mp (h (by rw [heq]; simp : u ∈ e)) with hum | hue
        exacts [midpoint_ne_left huv_ne hum.symm, Finset.notMem_erase u t hue]
      · rcases Finset.mem_insert.mp (h (by rw [heq]; simp : v ∈ e)) with hvm | hve
        exacts [midpoint_ne_right huv_ne hvm.symm, Finset.notMem_erase v t hve]

end EdgeBisection

/-! ### 2. Global Longest-Edge Bisection and the Finite Waiting Phase -/

section GlobalLongestEdge

/-- Maximum edge length among all `1`-faces of a geometric simplicial complex `K` in `ℝ³`
(defaulting to `0` when `K` has no edges). -/
noncomputable def complexMaxEdgeLength (K : Geometry.SimplicialComplex ℝ Euc3) : ℝ :=
  sSup {d : ℝ | d = 0 ∨ ∃ u v : Euc3, u ≠ v ∧ ({u, v} : Finset Euc3) ∈ K.faces ∧ d = dist u v}

theorem complexMaxEdgeLength_def (K : Geometry.SimplicialComplex ℝ Euc3) :
    complexMaxEdgeLength K =
      sSup {d : ℝ | d = 0 ∨ ∃ u v : Euc3, u ≠ v ∧ ({u, v} : Finset Euc3) ∈ K.faces ∧
        d = dist u v} := rfl

private noncomputable def complexEdges (K : Geometry.SimplicialComplex ℝ Euc3)
    (hfin : K.faces.Finite) : Finset (Finset Euc3) := by
  classical exact hfin.toFinset.filter (fun e ↦ e.card = 2)

private lemma mem_complexEdges_iff {K : Geometry.SimplicialComplex ℝ Euc3}
    (hfin : K.faces.Finite) {e : Finset Euc3} :
    e ∈ complexEdges K hfin ↔ e ∈ K.faces ∧ e.card = 2 := by
  classical simp [complexEdges, hfin.mem_toFinset]

private lemma diam_pair_euc3 (u v : Euc3) : Metric.diam ({u, v} : Set Euc3) = dist u v :=
  Metric.diam_pair

private lemma sqrt_three_div_two_pos : 0 < Real.sqrt 3 / 2 := by positivity

private lemma sqrt_three_div_two_lt_one : Real.sqrt 3 / 2 < 1 := by
  have hsqrt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith

/-- The set of edge lengths (augmented with `0`) of a finite complex is bounded above. -/
theorem complexMaxEdgeLength_bddAbove {K : Geometry.SimplicialComplex ℝ Euc3}
    (hfin : K.faces.Finite) :
    BddAbove {d : ℝ | d = 0 ∨ ∃ u v : Euc3, u ≠ v ∧ ({u, v} : Finset Euc3) ∈ K.faces ∧
      d = dist u v} := by
  classical
  let D : Finset ℝ :=
    insert 0 ((complexEdges K hfin).image (fun e : Finset Euc3 ↦ Metric.diam (e : Set Euc3)))
  refine D.bddAbove.mono fun d hd ↦ ?_
  rcases hd with rfl | ⟨u, v, huv, huv_f, rfl⟩
  · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  · refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨{u, v},
      (mem_complexEdges_iff hfin).mpr ⟨huv_f, Finset.card_pair huv⟩, ?_⟩))
    simp [diam_pair_euc3]

/-- The maximum edge length of a finite complex is nonnegative. -/
theorem complexMaxEdgeLength_nonneg {K : Geometry.SimplicialComplex ℝ Euc3}
    (hfin : K.faces.Finite) : 0 ≤ complexMaxEdgeLength K :=
  le_csSup (complexMaxEdgeLength_bddAbove hfin) (Or.inl rfl)

/-- Every edge `{u, v}` in a finite complex `K` has length at most `complexMaxEdgeLength K`. -/
theorem dist_le_complexMaxEdgeLength {K : Geometry.SimplicialComplex ℝ Euc3}
    (hfin : K.faces.Finite) {u v : Euc3} (huv_f : ({u, v} : Finset Euc3) ∈ K.faces) :
    dist u v ≤ complexMaxEdgeLength K := by
  by_cases huv : u = v
  · subst huv; rw [dist_self]; exact complexMaxEdgeLength_nonneg hfin
  · exact le_csSup (complexMaxEdgeLength_bddAbove hfin) (Or.inr ⟨u, v, huv, huv_f, rfl⟩)

/-- Characterization of `complexMaxEdgeLength K ≤ M` for `0 ≤ M` on a finite complex `K`. -/
theorem complexMaxEdgeLength_le_iff {K : Geometry.SimplicialComplex ℝ Euc3}
    (hfin : K.faces.Finite) {M : ℝ} (hM : 0 ≤ M) :
    complexMaxEdgeLength K ≤ M ↔
      ∀ u v : Euc3, u ≠ v → ({u, v} : Finset Euc3) ∈ K.faces → dist u v ≤ M := by
  refine ⟨fun h u v _ huv_f ↦ (dist_le_complexMaxEdgeLength hfin huv_f).trans h, fun h ↦ ?_⟩
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro d (rfl | ⟨u, v, huv, huv_f, rfl⟩); exacts [hM, h u v huv huv_f]

/-- Any simplex `S` whose vertex finset is a face of `K` satisfies
`S.maxEdgeLength ≤ complexMaxEdgeLength K`. -/
theorem simplex_maxEdgeLength_le_complexMaxEdgeLength {K : Geometry.SimplicialComplex ℝ Euc3}
    (hfin : K.faces.Finite) {d : ℕ} (S : Affine.Simplex ℝ Euc3 d)
    (hS : Finset.univ.image S.points ∈ K.faces) :
    S.maxEdgeLength ≤ complexMaxEdgeLength K := by
  rw [Affine.Simplex.maxEdgeLength_def, Affine.Simplex.vertexMaxEdgeLength_le_iff]
  intro i j
  refine dist_le_complexMaxEdgeLength hfin (K.down_closed hS ?_ (Finset.insert_nonempty _ _))
  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxj
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · rw [Finset.mem_singleton.mp hxj]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- Whenever `0 < complexMaxEdgeLength K` on a finite complex `K`, some edge `{u, v} ∈ K.faces`
(`u ≠ v`) attains `dist u v = complexMaxEdgeLength K`. -/
theorem exists_edge_eq_complexMaxEdgeLength {K : Geometry.SimplicialComplex ℝ Euc3}
    (hfin : K.faces.Finite) (hpos : 0 < complexMaxEdgeLength K) :
    ∃ u v : Euc3, u ≠ v ∧ ({u, v} : Finset Euc3) ∈ K.faces ∧
      dist u v = complexMaxEdgeLength K := by
  classical
  have hne : (complexEdges K hfin).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hle : complexMaxEdgeLength K ≤ 0 := by
      rw [complexMaxEdgeLength_le_iff hfin le_rfl]
      intro u v huv huv_f
      have hm := (mem_complexEdges_iff hfin).mpr ⟨huv_f, Finset.card_pair huv⟩
      rw [h] at hm; exact (Finset.notMem_empty _ hm).elim
    linarith
  obtain ⟨e, he_mem, he_max⟩ :=
    (complexEdges K hfin).exists_max_image (fun e ↦ Metric.diam (e : Set Euc3)) hne
  obtain ⟨hef, hec⟩ := (mem_complexEdges_iff hfin).mp he_mem
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hec
  refine ⟨u, v, huv, hef, le_antisymm (dist_le_complexMaxEdgeLength hfin hef) ?_⟩
  rw [complexMaxEdgeLength_le_iff hfin dist_nonneg]; intro x y hxy hxy_f
  have hle := he_max {x, y} ((mem_complexEdges_iff hfin).mpr ⟨hxy_f, Finset.card_pair hxy⟩)
  simpa [diam_pair_euc3] using hle

/-- One global longest-edge bisection step `K ⟶ K'` in `ℝ³`: `K'` is obtained by conforming edge
bisection of `K` along an edge `{u, v}` attaining `complexMaxEdgeLength K`. -/
def IsGlobalLongestEdgeBisectionStep (K K' : Geometry.SimplicialComplex ℝ Euc3) : Prop :=
  ∃ (u v : Euc3) (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset Euc3) ∈ K.faces),
    dist u v = complexMaxEdgeLength K ∧ K' = bisectComplex K huv_ne huv_face

theorem isGlobalLongestEdgeBisectionStep_def (K K' : Geometry.SimplicialComplex ℝ Euc3) :
    IsGlobalLongestEdgeBisectionStep K K' =
      (∃ (u v : Euc3) (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset Euc3) ∈ K.faces),
        dist u v = complexMaxEdgeLength K ∧ K' = bisectComplex K huv_ne huv_face) := rfl

/-- Restricted global longest-edge bisection step bisecting an edge strictly longer than `L`. -/
def IsGlobalLongestEdgeBisectionStepGt (L : ℝ) (K K' : Geometry.SimplicialComplex ℝ Euc3) :
    Prop :=
  ∃ (u v : Euc3) (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset Euc3) ∈ K.faces),
    L < dist u v ∧ dist u v = complexMaxEdgeLength K ∧ K' = bisectComplex K huv_ne huv_face

theorem isGlobalLongestEdgeBisectionStepGt_def (L : ℝ) (K K' : Geometry.SimplicialComplex ℝ Euc3) :
    IsGlobalLongestEdgeBisectionStepGt L K K' =
      (∃ (u v : Euc3) (huv_ne : u ≠ v) (huv_face : ({u, v} : Finset Euc3) ∈ K.faces),
        L < dist u v ∧ dist u v = complexMaxEdgeLength K ∧
          K' = bisectComplex K huv_ne huv_face) := rfl

/-- Forget the lower edge-length threshold `L` from `IsGlobalLongestEdgeBisectionStepGt`. -/
theorem IsGlobalLongestEdgeBisectionStepGt.toStep {L : ℝ}
    {K K' : Geometry.SimplicialComplex ℝ Euc3} (h : IsGlobalLongestEdgeBisectionStepGt L K K') :
    IsGlobalLongestEdgeBisectionStep K K' := by
  rcases h with ⟨u, v, huv_ne, huv_face, -, hlen, rfl⟩; exact ⟨u, v, huv_ne, huv_face, hlen, rfl⟩

/-- A global longest-edge bisection step yields a simplicial subdivision of the complex. -/
theorem IsGlobalLongestEdgeBisectionStep.isSubdivision
    {K K' : Geometry.SimplicialComplex ℝ Euc3} (h : IsGlobalLongestEdgeBisectionStep K K') :
    K'.IsSubdivision K := by
  rcases h with ⟨u, v, huv_ne, huv_face, -, rfl⟩; exact bisectComplex_isSubdivision huv_ne huv_face

/-- A global longest-edge bisection step preserves finiteness of the face set. -/
theorem IsGlobalLongestEdgeBisectionStep.faces_finite
    {K K' : Geometry.SimplicialComplex ℝ Euc3} (h : IsGlobalLongestEdgeBisectionStep K K')
    (hfin : K.faces.Finite) : K'.faces.Finite := by
  rcases h with ⟨u, v, huv_ne, huv_face, -, rfl⟩
  exact bisectComplex_faces_finite huv_ne huv_face hfin

/-- A global longest-edge bisection step preserves uniform facet cardinality on finite complexes. -/
theorem IsGlobalLongestEdgeBisectionStep.facets_card
    {K K' : Geometry.SimplicialComplex ℝ Euc3} (h : IsGlobalLongestEdgeBisectionStep K K')
    (hfin : K.faces.Finite) {n : ℕ} (hpure : ∀ s ∈ K.facets, s.card = n) :
    ∀ s ∈ K'.facets, s.card = n := by
  rcases h with ⟨u, v, huv_ne, huv_face, -, rfl⟩
  exact bisectComplex_facets_card huv_ne huv_face hfin hpure

/-- Any finite sequence of zero or more global longest-edge bisection steps yields a subdivision.
-/
theorem reflTransGen_isGlobalLongestEdgeBisectionStep_isSubdivision
    {K K' : Geometry.SimplicialComplex ℝ Euc3}
    (h : Relation.ReflTransGen IsGlobalLongestEdgeBisectionStep K K') :
    K'.IsSubdivision K := by
  induction h with
  | refl => exact Geometry.SimplicialComplex.IsSubdivision.refl K
  | tail _ hstep ih => exact hstep.isSubdivision.trans ih

/-- Any nonempty finite sequence of global longest-edge bisection steps yields a subdivision. -/
theorem transGen_isGlobalLongestEdgeBisectionStep_isSubdivision
    {K K' : Geometry.SimplicialComplex ℝ Euc3}
    (h : Relation.TransGen IsGlobalLongestEdgeBisectionStep K K') : K'.IsSubdivision K :=
  reflTransGen_isGlobalLongestEdgeBisectionStep_isSubdivision h.to_reflTransGen

/-- Any facet whose vertex pairwise distances are all at most `L` is preserved by an
`IsGlobalLongestEdgeBisectionStepGt L` step. -/
theorem IsGlobalLongestEdgeBisectionStepGt.preserve_facet
    {L : ℝ} {K K' : Geometry.SimplicialComplex ℝ Euc3}
    (h : IsGlobalLongestEdgeBisectionStepGt L K K') {t : Finset Euc3} (ht : t ∈ K.facets)
    (hd : ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ L) : t ∈ K'.facets := by
  rcases h with ⟨u, v, huv_ne, huv_face, hgt, -, rfl⟩
  refine mem_bisectComplex_facets_of_not_subset huv_ne huv_face ht fun huv_t ↦ ?_
  have hle := hd u (huv_t (by simp)) v (huv_t (by simp)); linarith

/-- Bisecting a globally longest edge `{u, v}` removes `{u, v}`, creates no edge longer than
`(√3 / 2) * complexMaxEdgeLength K`, and does not increase `complexMaxEdgeLength`. -/
theorem bisectComplex_longest_edge_shrinks {K : Geometry.SimplicialComplex ℝ Euc3}
    (hfin : K.faces.Finite) {u v : Euc3} (huv_ne : u ≠ v)
    (huv_face : ({u, v} : Finset Euc3) ∈ K.faces) (hlen : dist u v = complexMaxEdgeLength K) :
    let K' := bisectComplex K huv_ne huv_face
    complexMaxEdgeLength K' ≤ complexMaxEdgeLength K ∧
      ∀ e ∈ K'.faces, e.card = 2 → (Real.sqrt 3 / 2) * complexMaxEdgeLength K <
          Metric.diam (e : Set Euc3) →
        e ∈ K.faces ∧ e ≠ {u, v} := by
  intro K'; have hfin' := bisectComplex_faces_finite huv_ne huv_face hfin
  have hc_nn := complexMaxEdgeLength_nonneg hfin
  have hnew_le : ∀ e ∈ K'.faces, e.card = 2 → (e ∈ K.faces ∧ e ≠ {u, v}) ∨
      Metric.diam (e : Set Euc3) ≤ (Real.sqrt 3 / 2) * complexMaxEdgeLength K := by
    intro e hef hec
    rcases bisectComplex_edge_cases huv_ne huv_face hef hec with
      ⟨heK, hne⟩ | rfl | rfl | ⟨z, _, _, huz_f, rfl⟩
    · exact Or.inl ⟨heK, hne⟩
    · refine Or.inr ?_; simp only [Finset.coe_insert, Finset.coe_singleton, diam_pair_euc3]
      exact dist_left_midpoint_le_sqrt_three_div_two_mul hc_nn hlen
    · refine Or.inr ?_; simp only [Finset.coe_insert, Finset.coe_singleton, diam_pair_euc3]
      exact dist_midpoint_right_le_sqrt_three_div_two_mul hc_nn hlen
    · refine Or.inr ?_; simp only [Finset.coe_insert, Finset.coe_singleton, diam_pair_euc3]
      have hsub : ∀ w : Euc3, ({z, w} : Finset Euc3) ⊆ {u, v, z} → dist z w ≤
          complexMaxEdgeLength K := fun w hw ↦
        dist_le_complexMaxEdgeLength hfin (K.down_closed huz_f hw (Finset.insert_nonempty _ _))
      exact dist_midpoint_le_sqrt_three_div_two_mul hc_nn hlen
        (hsub u (by intro a ha; simp at ha ⊢; tauto))
        (hsub v (by intro a ha; simp at ha ⊢; tauto))
  refine ⟨?_, fun e hef hec hgt ↦ ?_⟩
  · rw [complexMaxEdgeLength_le_iff hfin' hc_nn]; intro x y hxy hxy_f
    rcases hnew_le {x, y} hxy_f (Finset.card_pair hxy) with ⟨hxy_K, _⟩ | hle
    · exact dist_le_complexMaxEdgeLength hfin hxy_K
    · have hdiam : Metric.diam (({x, y} : Finset Euc3) : Set Euc3) = dist x y := by
        simp [diam_pair_euc3]
      rw [hdiam] at hle; exact hle.trans (mul_le_of_le_one_left hc_nn sqrt_three_div_two_lt_one.le)
  · rcases hnew_le e hef hec with h | hle; exacts [h, by exfalso; linarith]

private noncomputable def longEdges (K : Geometry.SimplicialComplex ℝ Euc3)
    (hfin : K.faces.Finite) (thr : ℝ) : Finset (Finset Euc3) := by
  classical exact (complexEdges K hfin).filter (fun e ↦ thr < Metric.diam (e : Set Euc3))

private lemma mem_longEdges_iff {K : Geometry.SimplicialComplex ℝ Euc3}
    (hfin : K.faces.Finite) {thr : ℝ} {e : Finset Euc3} :
    e ∈ longEdges K hfin thr ↔ e ∈ K.faces ∧ e.card = 2 ∧ thr < Metric.diam (e : Set Euc3) := by
  classical simp [longEdges, mem_complexEdges_iff, and_assoc]

private lemma exists_globalLongestEdge_round_aux (m : ℕ) :
    ∀ (K : Geometry.SimplicialComplex ℝ Euc3) (hfin : K.faces.Finite) {thr c : ℝ},
      0 < thr → complexMaxEdgeLength K ≤ c →
      (longEdges K hfin (max thr ((Real.sqrt 3 / 2) * c))).card = m →
      ∃ K' : Geometry.SimplicialComplex ℝ Euc3,
        K'.faces.Finite ∧
        Relation.ReflTransGen (IsGlobalLongestEdgeBisectionStepGt thr) K K' ∧
        complexMaxEdgeLength K' ≤ max thr ((Real.sqrt 3 / 2) * c) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K hfin thr c hthr hle_c hm; set M := max thr ((Real.sqrt 3 / 2) * c)
    by_cases hdone : complexMaxEdgeLength K ≤ M
    · exact ⟨K, hfin, Relation.ReflTransGen.refl, hdone⟩
    · have hM_lt := lt_of_not_ge hdone
      obtain ⟨u, v, huv_ne, huv_f, hlen⟩ := exists_edge_eq_complexMaxEdgeLength hfin
        ((lt_of_lt_of_le hthr (le_max_left _ _)).trans hM_lt)
      let K1 := bisectComplex K huv_ne huv_f
      have hfin1 := bisectComplex_faces_finite huv_ne huv_f hfin
      obtain ⟨hle_K, hshrink⟩ := bisectComplex_longest_edge_shrinks hfin huv_ne huv_f hlen
      have hsub : longEdges K1 hfin1 M ⊂ longEdges K hfin M := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨{u, v}, (mem_longEdges_iff hfin).mpr ⟨huv_f, Finset.card_pair huv_ne, ?_⟩,
            fun hm1 ↦ notMem_bisectComplex_faces_pair huv_ne huv_f
              ((mem_longEdges_iff hfin1).mp hm1).1⟩
          simpa [diam_pair_euc3, hlen] using hM_lt
        · intro e he; obtain ⟨he1, hec, hdiam⟩ := (mem_longEdges_iff hfin1).mp he
          have hr_lt : (Real.sqrt 3 / 2) * complexMaxEdgeLength K < Metric.diam (e : Set Euc3) := by
            have h1 := mul_le_mul_of_nonneg_left hle_c sqrt_three_div_two_pos.le
            have h2 : (Real.sqrt 3 / 2) * c ≤ M := le_max_right _ _; linarith
          exact (mem_longEdges_iff hfin).mpr ⟨(hshrink e he1 hec hr_lt).1, hec, hdiam⟩
      obtain ⟨K', hfin', hchain, hmax'⟩ := ih (longEdges K1 hfin1 M).card
        (hm ▸ Finset.card_lt_card hsub) K1 hfin1 hthr (hle_K.trans hle_c) rfl
      exact ⟨K', hfin', Relation.ReflTransGen.head
        ⟨u, v, huv_ne, huv_f, hlen ▸ (le_max_left _ _).trans_lt hM_lt, hlen, rfl⟩ hchain, hmax'⟩

/-- **Finite waiting-phase termination theorem**: starting from any finite complex `K` in `ℝ³`
and any target edge threshold `L > 0`, finitely many global longest-edge bisection steps strictly
longer than `L` terminate at a subdivision `K'` with `complexMaxEdgeLength K' ≤ L` while preserving
every facet of `K` whose diameter is at most `L`. -/
theorem exists_globalLongestEdge_waiting_chain (K : Geometry.SimplicialComplex ℝ Euc3)
    (hfin : K.faces.Finite) {L : ℝ} (hL : 0 < L) :
    ∃ K' : Geometry.SimplicialComplex ℝ Euc3,
      K'.faces.Finite ∧
      Relation.ReflTransGen (IsGlobalLongestEdgeBisectionStepGt L) K K' ∧
      complexMaxEdgeLength K' ≤ L ∧
      (∀ t ∈ K.facets, (∀ x ∈ t, ∀ y ∈ t, dist x y ≤ L) → t ∈ K'.facets) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (Real.sqrt 3 / 2) ^ k * complexMaxEdgeLength K ≤ L := by
    have hc_pos := add_pos_of_pos_of_nonneg one_pos (complexMaxEdgeLength_nonneg hfin)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hL hc_pos) sqrt_three_div_two_lt_one
    exact ⟨k, (mul_le_mul_of_nonneg_left (show complexMaxEdgeLength K ≤ 1 + complexMaxEdgeLength K
      by linarith) (pow_nonneg sqrt_three_div_two_pos.le k)).trans ((lt_div_iff₀ hc_pos).mp hk).le⟩
  have hrec : ∀ n : ℕ, ∀ K₀ : Geometry.SimplicialComplex ℝ Euc3, K₀.faces.Finite →
      (Real.sqrt 3 / 2) ^ n * complexMaxEdgeLength K₀ ≤ L →
      ∃ K' : Geometry.SimplicialComplex ℝ Euc3, K'.faces.Finite ∧
        Relation.ReflTransGen (IsGlobalLongestEdgeBisectionStepGt L) K₀ K' ∧
        complexMaxEdgeLength K' ≤ L := by
    intro n; induction n with
    | zero =>
      intro K₀ hfin₀ h0; rw [pow_zero, one_mul] at h0
      exact ⟨K₀, hfin₀, Relation.ReflTransGen.refl, h0⟩
    | succ n ihn =>
      intro K₀ hfin₀ hn
      obtain ⟨K1, hfin1, hch1, hmax1⟩ := exists_globalLongestEdge_round_aux
        (longEdges K₀ hfin₀ (max L ((Real.sqrt 3 / 2) * complexMaxEdgeLength K₀))).card
        K₀ hfin₀ hL le_rfl rfl
      obtain ⟨K', hfin', hch2, hmax'⟩ := ihn K1 hfin1 (by
        refine (mul_le_mul_of_nonneg_left hmax1 (pow_nonneg sqrt_three_div_two_pos.le n)).trans ?_
        rcases le_total L ((Real.sqrt 3 / 2) * complexMaxEdgeLength K₀) with hmax | hmax
        · rw [max_eq_right hmax, ← mul_assoc, ← pow_succ]; exact hn
        · rw [max_eq_left hmax]; exact mul_le_of_le_one_left hL.le
            (pow_le_one₀ sqrt_three_div_two_pos.le sqrt_three_div_two_lt_one.le))
      exact ⟨K', hfin', hch1.trans hch2, hmax'⟩
  obtain ⟨K', hfin', hchain, hmax'⟩ := hrec k K hfin hk
  refine ⟨K', hfin', hchain, hmax', fun t ht htd ↦ ?_⟩
  clear hfin' hmax'; induction hchain with
  | refl => exact ht
  | tail _ hstep ih => exact hstep.preserve_facet ih htd

end GlobalLongestEdge

/-! ### 3. Conforming Partitions Containing All Orbit Tetrahedra `E_k` and `O_k` -/

section ConformingPartitions

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The single-simplex geometric simplicial complex generated by an `n`-simplex `T`. -/
noncomputable def complexOfSimplex {n : ℕ} (T : Affine.Simplex ℝ E n) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s : Finset E | s.Nonempty ∧ s ⊆ Finset.univ.image T.points}
  isRelLowerSet_faces := by
    intro s ⟨hsne, hs_sub⟩; exact ⟨hsne, fun _ hts htne ↦ ⟨htne, hts.trans hs_sub⟩⟩
  indep := by
    intro s ⟨_, hs_sub⟩
    exact (T.independent.range.mono (by simp)).mono (Finset.coe_subset.mpr hs_sub)
  inter_subset_convexHull := by
    rintro s₁ s₂ ⟨_, hs₁⟩ ⟨_, hs₂⟩
    exact ((T.independent.range.mono (by simp)).convexHull_inter hs₁ hs₂).superset

@[simp, grind =]
theorem mem_complexOfSimplex_faces_iff {n : ℕ} (T : Affine.Simplex ℝ E n) {s : Finset E} :
    s ∈ (complexOfSimplex T).faces ↔ s.Nonempty ∧ s ⊆ Finset.univ.image T.points := Iff.rfl

/-- The face set of `complexOfSimplex T` is finite. -/
theorem complexOfSimplex_faces_finite {n : ℕ} (T : Affine.Simplex ℝ E n) :
    (complexOfSimplex T).faces.Finite :=
  (Finset.univ.image T.points).powerset.finite_toSet.subset fun _ hs ↦
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr hs.2)

/-- The polyhedral space of `complexOfSimplex T` is `T.closedSimplex`. -/
theorem complexOfSimplex_space {n : ℕ} (T : Affine.Simplex ℝ E n) :
    (complexOfSimplex T).space = T.closedSimplex := by
  rw [Affine.Simplex.closedSimplex_def]; ext x; rw [Geometry.SimplicialComplex.mem_space_iff]
  have hr : (Finset.univ.image T.points : Set E) = Set.range T.points := by simp
  exact ⟨fun ⟨_, ⟨_, hs⟩, hxs⟩ ↦ hr ▸ convexHull_mono (Finset.coe_subset.mpr hs) hxs,
    fun hx ↦ ⟨Finset.univ.image T.points, ⟨Finset.univ_nonempty.image _, Finset.Subset.rfl⟩,
      hr.symm ▸ hx⟩⟩

/-- The unique facet of `complexOfSimplex T` is the vertex finset of `T`. -/
theorem complexOfSimplex_facets {n : ℕ} (T : Affine.Simplex ℝ E n) :
    (complexOfSimplex T).facets = {Finset.univ.image T.points} := by
  ext s
  rw [Set.mem_singleton_iff, Geometry.SimplicialComplex.mem_facets, mem_complexOfSimplex_faces_iff]
  constructor
  · rintro ⟨⟨_, hs⟩, hmax⟩; exact hmax _ ⟨Finset.univ_nonempty.image _, Finset.Subset.rfl⟩ hs
  · rintro rfl
    exact ⟨⟨Finset.univ_nonempty.image _, Finset.Subset.rfl⟩,
      fun _ ⟨_, ht⟩ hst ↦ Finset.Subset.antisymm hst ht⟩

/-- Every facet of `complexOfSimplex T` has cardinality `n + 1`. -/
theorem complexOfSimplex_facets_card {n : ℕ} (T : Affine.Simplex ℝ E n) :
    ∀ s ∈ (complexOfSimplex T).facets, s.card = n + 1 := by
  intro s hs; rw [complexOfSimplex_facets, Set.mem_singleton_iff] at hs; subst hs
  rw [Finset.card_image_of_injective _ T.independent.injective, Finset.card_univ, Fintype.card_fin]

end

private lemma reflTransGen_isGlobalLongestEdgeBisectionStep_finite_and_card
    {K K' : Geometry.SimplicialComplex ℝ Euc3}
    (h : Relation.ReflTransGen IsGlobalLongestEdgeBisectionStep K K')
    (hfin : K.faces.Finite) {n : ℕ} (hpure : ∀ s ∈ K.facets, s.card = n) :
    K'.faces.Finite ∧ ∀ s ∈ K'.facets, s.card = n := by
  induction h with
  | refl => exact ⟨hfin, hpure⟩
  | tail _ hstep ih => exact ⟨hstep.faces_finite ih.1, hstep.facets_card ih.1 ih.2⟩

private lemma transGen_of_reflTransGen_step {α : Type*} {r : α → α → Prop} {a b c : α}
    (h : Relation.ReflTransGen r a b) (hab : r b c) : Relation.TransGen r a c := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | htr
  exacts [Relation.TransGen.single hab, Relation.TransGen.tail htr hab]

/-- Single orbit-step partition update: given a finite pure tetrahedral complex `K` containing
`T₁` as a facet and a longest-edge bisection step `T₁ ⟶ T₂`, executing a finite waiting phase of
global longest-edge bisections followed by one global longest-edge bisection produces a finite pure
tetrahedral subdivision `K'` containing `T₂` as a facet. -/
theorem exists_next_conforming_partition
    (K : Geometry.SimplicialComplex ℝ Euc3) (hfin : K.faces.Finite)
    (hpure : ∀ s ∈ K.facets, s.card = 4) {T₁ T₂ : Affine.Simplex ℝ Euc3 3}
    (hT₁ : Finset.univ.image T₁.points ∈ K.facets)
    (hstep : IsLongestEdgeBisectionStep T₁ T₂) :
    ∃ K' : Geometry.SimplicialComplex ℝ Euc3,
      K'.faces.Finite ∧
      (∀ s ∈ K'.facets, s.card = 4) ∧
      Relation.TransGen IsGlobalLongestEdgeBisectionStep K K' ∧
      Finset.univ.image T₂.points ∈ K'.facets := by
  classical
  obtain ⟨K_wait, hfin_wait, hchain_gt, hmax_wait, hpres_wait⟩ :=
    exists_globalLongestEdge_waiting_chain K hfin T₁.maxEdgeLength_pos
  have hchain_step : Relation.ReflTransGen IsGlobalLongestEdgeBisectionStep K K_wait := by
    clear hfin_wait hmax_wait hpres_wait; induction hchain_gt with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih hstep.toStep
  have hpure_wait :=
    (reflTransGen_isGlobalLongestEdgeBisectionStep_finite_and_card hchain_step hfin hpure).2
  have hT₁_wait : Finset.univ.image T₁.points ∈ K_wait.facets := by
    refine hpres_wait _ hT₁ fun x hx y hy ↦ ?_
    obtain ⟨ix, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨iy, -, rfl⟩ := Finset.mem_image.mp hy
    exact T₁.dist_points_le_maxEdgeLength ix iy
  rcases hstep with ⟨i, j, e, hij, hlen, he⟩
  let u := T₁.points i; let v := T₁.points j
  have huv_ne : u ≠ v := T₁.independent.injective.ne hij
  have huv_sub : ({u, v} : Finset Euc3) ⊆ Finset.univ.image T₁.points := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · rw [Finset.mem_singleton.mp hxv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have huv_face := K_wait.down_closed hT₁_wait.1 huv_sub (Finset.insert_nonempty _ _)
  have hlen_wait : dist u v = complexMaxEdgeLength K_wait :=
    le_antisymm (dist_le_complexMaxEdgeLength hfin_wait huv_face) (hlen.symm ▸ hmax_wait)
  have hT₂_eq : Finset.univ.image T₂.points =
      insert (midpoint ℝ u v) ((Finset.univ.image T₁.points).erase u) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨m, rfl⟩; have hm := he (e.symm m); rw [Equiv.apply_symm_apply] at hm
      by_cases hmi : e.symm m = i
      · exact Or.inl (by simp [hm, hmi, u, v])
      · refine Or.inr ⟨fun h ↦ hmi (T₁.independent.injective ?_), e.symm m, ?_⟩
        · simp only [hm, hmi, ↓reduceIte] at h; exact h
        · simp [hm, hmi]
    · rintro (rfl | ⟨hxu, k, rfl⟩)
      · exact ⟨e i, by simpa using he i⟩
      · exact ⟨e k, by have hki : k ≠ i := fun h ↦ hxu (by rw [h]); simpa [hki] using he k⟩
  exact ⟨bisectComplex K_wait huv_ne huv_face, bisectComplex_faces_finite huv_ne huv_face hfin_wait,
    bisectComplex_facets_card huv_ne huv_face hfin_wait hpure_wait,
    transGen_of_reflTransGen_step hchain_step ⟨u, v, huv_ne, huv_face, hlen_wait, rfl⟩,
    hT₂_eq ▸ insert_midpoint_erase_left_mem_facets huv_ne huv_face hT₁_wait huv_sub⟩

/-- Bundled inductive state used to define `partitionSeq` coherently across levels. -/
noncomputable def partitionSeqAux :
    (n : ℕ) →
      { K : Geometry.SimplicialComplex ℝ Euc3 //
        K.faces.Finite ∧ (∀ s ∈ K.facets, s.card = 4) ∧
          K.IsSubdivision (complexOfSimplex (familyE zero_lt_one)) ∧
          Finset.univ.image (bisectOrbit n).points ∈ K.facets }
  | 0 => ⟨complexOfSimplex (familyE zero_lt_one), complexOfSimplex_faces_finite _,
      complexOfSimplex_facets_card _, Geometry.SimplicialComplex.IsSubdivision.refl _,
      by rw [bisectOrbit_zero, complexOfSimplex_facets]; exact Set.mem_singleton _⟩
  | n + 1 =>
    let prev := partitionSeqAux n
    let hex := exists_next_conforming_partition prev.1 prev.2.1 prev.2.2.1 prev.2.2.2.2
      (bisectOrbit_step n)
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1,
      (transGen_isGlobalLongestEdgeBisectionStep_isSubdivision hex.choose_spec.2.2.1).trans
        prev.2.2.2.1, hex.choose_spec.2.2.2⟩

/-- Inductive sequence `K_0, K_1, K_2, ...` of conforming face-to-face tetrahedral subdivisions of
`E(1)` generated by the global longest-edge bisection algorithm (scheduling waiting phases before
each tie-breaking choice). -/
noncomputable def partitionSeq (n : ℕ) : Geometry.SimplicialComplex ℝ Euc3 := (partitionSeqAux n).1

theorem partitionSeq_def (n : ℕ) : partitionSeq n = (partitionSeqAux n).1 := rfl

/-- The initial partition `partitionSeq 0` is the single-simplex complex of `E(1)`. -/
theorem partitionSeq_zero : partitionSeq 0 = complexOfSimplex (familyE zero_lt_one) := rfl

/-- Every partition `partitionSeq n` has finitely many faces. -/
theorem partitionSeq_faces_finite (n : ℕ) : (partitionSeq n).faces.Finite := (partitionSeqAux n).2.1

/-- Every partition `partitionSeq n` is pure tetrahedral (every facet has cardinality `4`). -/
theorem partitionSeq_pure_tetrahedral (n : ℕ) : ∀ s ∈ (partitionSeq n).facets, s.card = 4 :=
  (partitionSeqAux n).2.2.1

/-- Every partition `partitionSeq n` is a simplicial subdivision of `partitionSeq 0`. -/
theorem partitionSeq_isSubdivision_zero (n : ℕ) :
    (partitionSeq n).IsSubdivision (partitionSeq 0) := (partitionSeqAux n).2.2.2.1

/-- Every partition `partitionSeq n` covers the closed tetrahedron `E(1)`. -/
theorem partitionSeq_space (n : ℕ) :
    (partitionSeq n).space = (familyE zero_lt_one).closedSimplex := by
  rw [(partitionSeq_isSubdivision_zero n).space_eq, partitionSeq_zero, complexOfSimplex_space]

/-- Each partition step `partitionSeq n ⟶⁺ partitionSeq (n + 1)` consists of one or more global
longest-edge bisection steps. -/
theorem partitionSeq_step_transGen (n : ℕ) :
    Relation.TransGen IsGlobalLongestEdgeBisectionStep (partitionSeq n) (partitionSeq (n + 1)) := by
  change Relation.TransGen IsGlobalLongestEdgeBisectionStep (partitionSeqAux n).1
    (exists_next_conforming_partition (partitionSeqAux n).1 (partitionSeqAux n).2.1
      (partitionSeqAux n).2.2.1 (partitionSeqAux n).2.2.2.2 (bisectOrbit_step n)).choose
  exact (exists_next_conforming_partition (partitionSeqAux n).1 (partitionSeqAux n).2.1
    (partitionSeqAux n).2.2.1 (partitionSeqAux n).2.2.2.2 (bisectOrbit_step n)).choose_spec.2.2.1

/-- Each partition `partitionSeq (n + 1)` is a simplicial subdivision of `partitionSeq n`. -/
theorem partitionSeq_isSubdivision_step (n : ℕ) :
    (partitionSeq (n + 1)).IsSubdivision (partitionSeq n) :=
  transGen_isGlobalLongestEdgeBisectionStep_isSubdivision (partitionSeq_step_transGen n)

/-- Every orbit tetrahedron `bisectOrbit n` occurs as a maximal `3`-simplex facet of the
conforming partition `partitionSeq n` of `E(1)`. -/
theorem bisectOrbit_mem_facets_partitionSeq (n : ℕ) :
    Finset.univ.image (bisectOrbit n).points ∈ (partitionSeq n).facets :=
  (partitionSeqAux n).2.2.2.2

/-- Every tetrahedron `E_k = E(2^{-k})` appears (up to Euclidean congruence) as a maximal
`3`-simplex facet of the conforming partition `partitionSeq (2 * k)`. -/
theorem exists_congruent_familyE_mem_facets_partitionSeq (k : ℕ) :
    ∃ (S : Affine.Simplex ℝ Euc3 3) (f : Euc3 ≃ᵃⁱ[ℝ] Euc3),
      Finset.univ.image S.points ∈ (partitionSeq (2 * k)).facets ∧
        S = (familyE (aSeq_pos k)).map f.toAffineMap f.injective :=
  ⟨bisectOrbit (2 * k), orbitIso k, bisectOrbit_mem_facets_partitionSeq (2 * k), bisectOrbit_even k⟩

/-- Every tetrahedron `O_k = O(2^{-k})` appears (up to Euclidean congruence) as a maximal
`3`-simplex facet of the conforming partition `partitionSeq (2 * k + 1)`. -/
theorem exists_congruent_familyO_mem_facets_partitionSeq (k : ℕ) :
    ∃ (S : Affine.Simplex ℝ Euc3 3) (f : Euc3 ≃ᵃⁱ[ℝ] Euc3),
      Finset.univ.image S.points ∈ (partitionSeq (2 * k + 1)).facets ∧
        S = (familyO (aSeq_pos k)).map f.toAffineMap f.injective :=
  ⟨bisectOrbit (2 * k + 1), orbitIso k, bisectOrbit_mem_facets_partitionSeq (2 * k + 1),
    bisectOrbit_odd k⟩

end ConformingPartitions

end Papers.arxiv_2608_23139
