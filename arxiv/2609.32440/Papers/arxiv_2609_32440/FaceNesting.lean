module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Deza, David Mart\u00ednez-Rubio, Javier
   Pe\u00f1a, Elias Wirth, "Facial distance and diameter", arXiv:2609.32440,
   https://arxiv.org/abs/2609.32440. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32440.Defs

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Geometry.Convex.Polytope.FacetIntersection

/-!
# Face-Nesting Lemma and Inductive Face-Nesting Chain

Formalization of Section 2 of Deza, Mart\'inez-Rubio, Pe\~na, and Wirth,
*Facial distance and diameter* (`arXiv:2609.32440`):

- `faceDim`: signed face dimension $\dim(F) \in \mathbb{Z}$ with $\dim(\emptyset) = -1$ and
  $\dim(F) = \mathrm{affineDim}(F)$ for $F \ne \emptyset$.
- `exists_face_nesting_pair_of_empty` and `exists_face_nesting_pair`: the face-nesting step
  (Lemma 2.1), producing distinct vertices $a, b \in \mathrm{vert}(U)$ and faces
  $f_a, f_b, h_a, h_b$ of $U$ with $L \subsetneq f_a \subseteq h_b \subsetneq U$ and
  $L \subsetneq f_b \subseteq h_a \subsetneq U$.
- `minVertexDist`: minimum pairwise Euclidean distance $\rho(U)$ between distinct extreme points
  of $U$, with positivity and attainment on polytopes of dimension at least $1$.
- `exists_face_nesting_chain`: the inductive $t$-step face-nesting chain (,
  Section 2), selecting $2t$ pairwise distinct vertices $p_0, \dots, p_{t-1} \in L$ and
  $q_0, \dots, q_{t-1} \notin U_t$ via the parallelogram identity so that
  $\|\sum_{r=0}^{t-1} (p_r - q_r)\|^2 \le \sum_{r=0}^{t-1} \|p_r - q_r\|^2$.

## Main declarations

- `Papers.arxiv_2609_32440.faceDim`, `faceDim_def`, `faceDim_empty`, `faceDim_of_nonempty`,
  `faceDim_singleton`, `faceDim_mono`, `faceDim_lt_of_ssubset`
- `Papers.arxiv_2609_32440.exists_face_nesting_pair_of_empty`,
  `Papers.arxiv_2609_32440.exists_face_nesting_pair`
- `Papers.arxiv_2609_32440.minVertexDist`, `minVertexDist_def`, `minVertexDist_nonneg`,
  `minVertexDist_le_dist`, `exists_extremePoints_dist_eq_minVertexDist`, `minVertexDist_pos`
- `Papers.arxiv_2609_32440.exists_face_nesting_chain`

## Source correspondence

- `facial-distance-diameterArXiv.tex` (, lines 124–165):
  `faceDim`, `exists_face_nesting_pair_of_empty`, `exists_face_nesting_pair`.
- `facial-distance-diameterArXiv.tex` (, lines 167–189, 227–232):
  `minVertexDist`, `exists_face_nesting_chain`.

## Formalization Notes

None. All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

open Set Finset Metric
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_32440

/-! ### Signed face dimension -/

section FaceDim

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Signed face dimension $\dim(F) \in \mathbb{Z}$, defined as $-1$ when $F = \emptyset$ and
`Convex.affineDim F` when $F \ne \emptyset$. -/
noncomputable def faceDim (F : Set E) : ℤ :=
  if F = ∅ then -1 else (Convex.affineDim F : ℤ)

theorem faceDim_def (F : Set E) :
    faceDim F = if F = ∅ then -1 else (Convex.affineDim F : ℤ) := rfl

@[simp]
theorem faceDim_empty : faceDim (∅ : Set E) = -1 := by
  simp [faceDim]

theorem faceDim_of_nonempty {F : Set E} (hF : F.Nonempty) :
    faceDim F = (Convex.affineDim F : ℤ) := by
  simp [faceDim, hF.ne_empty]

@[simp]
theorem faceDim_singleton (x : E) : faceDim ({x} : Set E) = 0 := by
  simp [faceDim]

theorem faceDim_mono [FiniteDimensional ℝ E] {F G : Set E} (hFG : F ⊆ G) :
    faceDim F ≤ faceDim G := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rcases G.eq_empty_or_nonempty with rfl | hGne
    · exact le_rfl
    · rw [faceDim_empty, faceDim_of_nonempty hGne]
      omega
  · have hGne : G.Nonempty := hFne.mono hFG
    rw [faceDim_of_nonempty hFne, faceDim_of_nonempty hGne]
    exact Nat.cast_le.mpr (Convex.affineDim_mono hFG)

/-- Strict monotonicity of `faceDim` along strict inclusions of faces of a convex polytope. -/
theorem faceDim_lt_of_ssubset {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [FiniteDimensional ℝ F'] {U F G : Set F'} (hU : Convex.IsPolytope U)
    (hF : Convex.IsFace U F) (hG : Convex.IsFace U G) (hFG : F ⊂ G) :
    faceDim F < faceDim G := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · have hGne : G.Nonempty := Set.nonempty_iff_ne_empty.mpr hFG.ne.symm
    rw [faceDim_empty, faceDim_of_nonempty hGne]
    omega
  · have hGne : G.Nonempty := hFne.mono hFG.subset
    rw [faceDim_of_nonempty hFne, faceDim_of_nonempty hGne]
    have hFG_face : Convex.IsFace G F := hF.mono hG.subset hFG.subset
    have hlt := Convex.affineDim_lt_of_isFace_ne (hG.convex hU.convex) hFG_face hFne hFG.ne
    exact Nat.cast_lt.mpr hlt

end FaceDim

/-! ### Face-nesting pair lemma (Lemma 2.1) -/

section FaceNestingPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_two_extremePoints {U : Set E} (hU : Convex.IsPolytope U)
    (hdim : 1 ≤ Convex.affineDim U) :
    ∃ a ∈ U.extremePoints ℝ, ∃ b ∈ U.extremePoints ℝ, a ≠ b := by
  have hnot_sub : ¬ (U.extremePoints ℝ).Subsingleton := by
    intro hsub
    have hU_sub : U.Subsingleton := by
      intro x hx y hy
      rcases (U.extremePoints ℝ).eq_empty_or_nonempty with hemp | ⟨z, hz⟩
      · rw [hU.convexHull_extremePoints, hemp, convexHull_empty] at hx
        exact hx.elim
      · have hEq : U.extremePoints ℝ = {z} :=
          Subset.antisymm (fun w hw ↦ mem_singleton_iff.mpr (hsub hw hz))
            (singleton_subset_iff.mpr hz)
        rw [hU.convexHull_extremePoints, hEq, convexHull_singleton] at hx hy
        exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
    rw [Convex.affineDim_eq_zero_iff_subsingleton.mpr hU_sub] at hdim
    omega
  exact Set.not_subsingleton_iff.mp hnot_sub

omit [FiniteDimensional ℝ E] in
private lemma exists_extremePoint_mem_sdiff {U F G : Set E} (hU : Convex.IsPolytope U)
    (hF : Convex.IsFace U F) (hG : Convex.IsFace U G) (hFG : F ⊂ G) :
    ∃ a ∈ U.extremePoints ℝ, a ∈ G \ F := by
  by_contra hnone
  push Not at hnone
  have hsub : U.extremePoints ℝ ∩ G ⊆ F := fun x ⟨hxU, hxG⟩ ↦
    by_contra fun hxF ↦ hnone x hxU ⟨hxG, hxF⟩
  have hG_eq : G = convexHull ℝ (U.extremePoints ℝ ∩ G) :=
    hG.eq_convexHull_extremePoints hU
  have hGF : G ⊆ F := by
    rw [hG_eq]
    exact convexHull_min hsub (hF.convex hU.convex)
  exact hFG.not_subset hGF

/-- The $L = \emptyset$ case of the face-nesting lemma (Lemma 2.1): for any convex polytope $U$
with $\dim U \ge 1$ and any two distinct extreme points $a, b \in \mathrm{vert}(U)$, setting
$f_a = \{a\}$ and $f_b = \{b\}$, there exist facets $h_a, h_b$ of $U$ separating $a$ and $b$. -/
theorem exists_face_nesting_pair_of_empty {U : Set E} (hU : Convex.IsPolytope U)
    (hdim : 1 ≤ Convex.affineDim U) {a b : E}
    (ha : a ∈ U.extremePoints ℝ) (hb : b ∈ U.extremePoints ℝ) (hab : a ≠ b) :
    ∃ f_a f_b h_a h_b : Set E,
      Convex.IsFace U f_a ∧ Convex.IsFace U f_b ∧
      Convex.IsFace U h_a ∧ Convex.IsFace U h_b ∧
      f_a = {a} ∧ f_b = {b} ∧
      f_a ⊆ h_b ∧ h_b ⊂ U ∧ f_b ⊆ h_a ∧ h_a ⊂ U ∧
      a ∈ f_a \ h_a ∧ b ∈ f_b \ h_b ∧
      faceDim f_a = 0 ∧ faceDim f_b = 0 ∧
      faceDim h_a = faceDim U - 1 ∧ faceDim h_b = faceDim U - 1 := by
  have hf_a : Convex.IsFace U ({a} : Set E) :=
    (hU.isFace_iff_isExtreme (convex_singleton a)).mpr (isExtreme_singleton.mpr ha)
  have hf_b : Convex.IsFace U ({b} : Set E) :=
    (hU.isFace_iff_isExtreme (convex_singleton b)).mpr (isExtreme_singleton.mpr hb)
  obtain ⟨h_a, hh_a_fac, hb_ha, ha_not_ha⟩ :=
    Convex.exists_isFacet_mem_notMem_of_mem_extremePoints hU hb ha hab.symm
  obtain ⟨h_b, hh_b_fac, ha_hb, hb_not_hb⟩ :=
    Convex.exists_isFacet_mem_notMem_of_mem_extremePoints hU ha hb hab
  have hUne : U.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Convex.affineDim_empty] at hdim
    omega
  have hdim_U : faceDim U = (Convex.affineDim U : ℤ) := faceDim_of_nonempty hUne
  have hdim_ha : faceDim h_a = faceDim U - 1 := by
    rw [faceDim_of_nonempty hh_a_fac.2.1, hdim_U]
    have := hh_a_fac.2.2.2
    omega
  have hdim_hb : faceDim h_b = faceDim U - 1 := by
    rw [faceDim_of_nonempty hh_b_fac.2.1, hdim_U]
    have := hh_b_fac.2.2.2
    omega
  exact ⟨{a}, {b}, h_a, h_b, hf_a, hf_b, hh_a_fac.1, hh_b_fac.1, rfl, rfl,
    singleton_subset_iff.mpr ha_hb, hh_b_fac.1.subset.ssubset_of_ne hh_b_fac.2.2.1,
    singleton_subset_iff.mpr hb_ha, hh_a_fac.1.subset.ssubset_of_ne hh_a_fac.2.2.1,
    ⟨mem_singleton a, ha_not_ha⟩, ⟨mem_singleton b, hb_not_hb⟩,
    faceDim_singleton a, faceDim_singleton b, hdim_ha, hdim_hb⟩

/-- **Face-nesting lemma** (Lemma 2.1): if $L \subseteq U$ is a face of a convex polytope $U$
with $\dim U - \dim L \ge 2$, then there exist distinct extreme points $a, b \in \mathrm{vert}(U)$
and faces $f_a, f_b, h_a, h_b$ of $U$ with $L \subsetneq f_a \subseteq h_b \subsetneq U$ and
$L \subsetneq f_b \subseteq h_a \subsetneq U$, $a \in f_a \setminus h_a$,
$b \in f_b \setminus h_b$, $\dim(f_a) = \dim(f_b) = \dim(L) + 1$, and
$\dim(h_a) = \dim(h_b) = \dim(U) - 1$. -/
theorem exists_face_nesting_pair {U L : Set E} (hU : Convex.IsPolytope U)
    (hL : Convex.IsFace U L) (hdim : 2 ≤ faceDim U - faceDim L) :
    ∃ (a b : E) (f_a f_b h_a h_b : Set E),
      a ∈ U.extremePoints ℝ ∧ b ∈ U.extremePoints ℝ ∧ a ≠ b ∧
      Convex.IsFace U f_a ∧ Convex.IsFace U f_b ∧
      Convex.IsFace U h_a ∧ Convex.IsFace U h_b ∧
      L ⊂ f_a ∧ f_a ⊆ h_b ∧ h_b ⊂ U ∧
      L ⊂ f_b ∧ f_b ⊆ h_a ∧ h_a ⊂ U ∧
      a ∈ f_a \ h_a ∧ b ∈ f_b \ h_b ∧
      faceDim f_a = faceDim L + 1 ∧ faceDim f_b = faceDim L + 1 ∧
      faceDim h_a = faceDim U - 1 ∧ faceDim h_b = faceDim U - 1 := by
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · rw [faceDim_empty] at hdim
    have hUne : U.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, faceDim_empty] at hdim
      omega
    rw [faceDim_of_nonempty hUne] at hdim
    have hdimU : 1 ≤ Convex.affineDim U := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := exists_two_extremePoints hU hdimU
    obtain ⟨f_a, f_b, h_a, h_b, hf_a, hf_b, hh_a, hh_b, _, _, hfa_hb, hhb_U, hfb_ha, hha_U,
      ha_diff, hb_diff, hdim_fa, hdim_fb, hdim_ha, hdim_hb⟩ :=
      exists_face_nesting_pair_of_empty hU hdimU ha hb hab
    refine ⟨a, b, f_a, f_b, h_a, h_b, ha, hb, hab, hf_a, hf_b, hh_a, hh_b,
      (Set.empty_subset _).ssubset_of_ne (Set.nonempty_of_mem ha_diff.1).ne_empty.symm,
      hfa_hb, hhb_U,
      (Set.empty_subset _).ssubset_of_ne (Set.nonempty_of_mem hb_diff.1).ne_empty.symm,
      hfb_ha, hha_U, ha_diff, hb_diff, ?_, ?_, hdim_ha, hdim_hb⟩
    · simp [hdim_fa]
    · simp [hdim_fb]
  · have hUne : U.Nonempty := hLne.mono hL.subset
    set k : ℕ := Convex.affineDim L
    set m : ℕ := Convex.affineDim U
    have hdimL : faceDim L = (k : ℤ) := faceDim_of_nonempty hLne
    have hdimU : faceDim U = (m : ℤ) := faceDim_of_nonempty hUne
    have hkm : k + 2 ≤ m := by
      rw [hdimU, hdimL] at hdim
      omega
    obtain ⟨f_a, hL_fa_sub, hf_a_kface⟩ :=
      Convex.exists_isKFace_succ_of_isKFace hU ⟨hL, hLne, rfl⟩ (by omega)
    rw [Convex.isKFace_iff] at hf_a_kface
    obtain ⟨hf_a_face, hf_a_ne, hf_a_dim⟩ := hf_a_kface
    have hL_fa : L ⊂ f_a := hL_fa_sub.ssubset_of_ne fun hEq ↦ by
      have : Convex.affineDim L = Convex.affineDim f_a := congrArg Convex.affineDim hEq
      omega
    have hfa_U : f_a ⊂ U := hf_a_face.subset.ssubset_of_ne fun hEq ↦ by
      have : Convex.affineDim f_a = Convex.affineDim U := congrArg Convex.affineDim hEq
      omega
    obtain ⟨a, ha_ext, ha_fa, ha_not_L⟩ := exists_extremePoint_mem_sdiff hU hL hf_a_face hL_fa
    have hL_ne_U : L ≠ U := (hL_fa.trans hfa_U).ne
    have hL_inter := hL.eq_sInter_facets hU hLne hL_ne_U
    obtain ⟨h_a, ⟨hh_a_fac, hL_ha_sub⟩, ha_not_ha⟩ :
        ∃ H : Set E, (Convex.IsFacet U H ∧ L ⊆ H) ∧ a ∉ H := by
      by_contra hnone
      push Not at hnone
      apply ha_not_L
      rw [hL_inter]
      exact fun H hH ↦ hnone H hH
    have hh_a_poly : Convex.IsPolytope h_a := hU.of_isFace hh_a_fac.1
    have hL_in_ha : Convex.IsFace h_a L := hL.mono hh_a_fac.1.subset hL_ha_sub
    have hha_dim : Convex.affineDim h_a + 1 = m := hh_a_fac.2.2.2
    obtain ⟨f_b, hL_fb_sub, hf_b_kface⟩ :=
      Convex.exists_isKFace_succ_of_isKFace hh_a_poly ⟨hL_in_ha, hLne, rfl⟩ (by omega)
    rw [Convex.isKFace_iff] at hf_b_kface
    obtain ⟨hf_b_ha_face, hf_b_ne, hf_b_dim⟩ := hf_b_kface
    have hf_b_face : Convex.IsFace U f_b := hh_a_fac.1.trans hU hf_b_ha_face
    have hL_fb : L ⊂ f_b := hL_fb_sub.ssubset_of_ne fun hEq ↦ by
      have : Convex.affineDim L = Convex.affineDim f_b := congrArg Convex.affineDim hEq
      omega
    obtain ⟨b, hb_ext, hb_fb, hb_not_L⟩ := exists_extremePoint_mem_sdiff hU hL hf_b_face hL_fb
    have hb_not_fa : b ∉ f_a := by
      intro hb_fa
      let I : Set E := f_a ∩ f_b
      have hI_face : Convex.IsFace U I := hf_a_face.inter hf_b_face
      have hLI : L ⊂ I := (subset_inter hL_fa_sub hL_fb_sub).ssubset_of_ne fun hEq ↦
        hb_not_L (hEq ▸ ⟨hb_fa, hb_fb⟩)
      have hlt_LI : faceDim L < faceDim I := faceDim_lt_of_ssubset hU hL hI_face hLI
      have hdim_I : faceDim I = faceDim f_a := by
        have hle := faceDim_mono (inter_subset_left : I ⊆ f_a)
        rw [faceDim_of_nonempty hf_a_ne, hf_a_dim] at hle ⊢
        dsimp only [I] at hlt_LI ⊢
        omega
      have hI_eq_fa : I = f_a := by
        by_contra hne
        have hlt := faceDim_lt_of_ssubset hU hI_face hf_a_face (inter_subset_left.ssubset_of_ne hne)
        dsimp only [I] at hdim_I hlt
        omega
      have ha_in_fb : a ∈ f_b := (hI_eq_fa.symm ▸ ha_fa).2
      exact ha_not_ha (hf_b_ha_face.subset ha_in_fb)
    have hab : a ≠ b := fun hEq ↦ hb_not_fa (hEq ▸ ha_fa)
    have hfa_inter := hf_a_face.eq_sInter_facets hU hf_a_ne hfa_U.ne
    obtain ⟨h_b, ⟨hh_b_fac, hfa_hb_sub⟩, hb_not_hb⟩ :
        ∃ H : Set E, (Convex.IsFacet U H ∧ f_a ⊆ H) ∧ b ∉ H := by
      by_contra hnone
      push Not at hnone
      apply hb_not_fa
      rw [hfa_inter]
      exact fun H hH ↦ hnone H hH
    have hdim_fa : faceDim f_a = faceDim L + 1 := by
      rw [faceDim_of_nonempty hf_a_ne, hf_a_dim, hdimL]
      omega
    have hdim_fb : faceDim f_b = faceDim L + 1 := by
      rw [faceDim_of_nonempty hf_b_ne, hf_b_dim, hdimL]
      omega
    have hdim_ha : faceDim h_a = faceDim U - 1 := by
      rw [faceDim_of_nonempty hh_a_fac.2.1, hdimU]
      omega
    have hdim_hb : faceDim h_b = faceDim U - 1 := by
      rw [faceDim_of_nonempty hh_b_fac.2.1, hdimU]
      have := hh_b_fac.2.2.2
      omega
    exact ⟨a, b, f_a, f_b, h_a, h_b, ha_ext, hb_ext, hab,
      hf_a_face, hf_b_face, hh_a_fac.1, hh_b_fac.1,
      hL_fa, hfa_hb_sub, hh_b_fac.1.subset.ssubset_of_ne hh_b_fac.2.2.1,
      hL_fb, hf_b_ha_face.subset, hh_a_fac.1.subset.ssubset_of_ne hh_a_fac.2.2.1,
      ⟨ha_fa, ha_not_ha⟩, ⟨hb_fb, hb_not_hb⟩,
      hdim_fa, hdim_fb, hdim_ha, hdim_hb⟩

end FaceNestingPair

/-! ### Minimum vertex distance and inductive face-nesting chain -/

section FaceNestingChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Minimum pairwise Euclidean distance
$\rho(U) = \min\{\|u - v\| : u, v \in \mathrm{vert}(U),\, u \ne v\}$ between distinct extreme
points of $U$ (defaulting to `0` if $U$ has fewer than two extreme points). -/
noncomputable def minVertexDist (U : Set E) : ℝ :=
  sInf {d : ℝ | ∃ u ∈ U.extremePoints ℝ, ∃ v ∈ U.extremePoints ℝ, u ≠ v ∧ d = dist u v}

omit [FiniteDimensional ℝ E] in
theorem minVertexDist_def (U : Set E) :
    minVertexDist U =
      sInf {d : ℝ | ∃ u ∈ U.extremePoints ℝ, ∃ v ∈ U.extremePoints ℝ, u ≠ v ∧ d = dist u v} :=
  rfl

omit [FiniteDimensional ℝ E] in
theorem minVertexDist_nonneg (U : Set E) : 0 ≤ minVertexDist U := by
  rw [minVertexDist_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg

omit [FiniteDimensional ℝ E] in
theorem minVertexDist_le_dist {U : Set E} {u v : E}
    (hu : u ∈ U.extremePoints ℝ) (hv : v ∈ U.extremePoints ℝ) (huv : u ≠ v) :
    minVertexDist U ≤ dist u v := by
  rw [minVertexDist_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg⟩ ⟨u, hu, v, hv, huv, rfl⟩

/-- Attainment of `minVertexDist U` by a pair of distinct extreme points of a polytope $U$ with
$\dim U \ge 1$. -/
theorem exists_extremePoints_dist_eq_minVertexDist {U : Set E} (hU : Convex.IsPolytope U)
    (hdim : 1 ≤ Convex.affineDim U) :
    ∃ u ∈ U.extremePoints ℝ, ∃ v ∈ U.extremePoints ℝ,
      u ≠ v ∧ dist u v = minVertexDist U := by
  classical
  have hVfin : (U.extremePoints ℝ).Finite := hU.extremePoints_finite
  let V : Finset E := hVfin.toFinset
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := exists_two_extremePoints hU hdim
  let pairs : Finset (E × E) := (V ×ˢ V).filter (fun p ↦ p.1 ≠ p.2)
  have hpne : pairs.Nonempty := ⟨(u₀, v₀), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hVfin.mem_toFinset.mpr hu₀, hVfin.mem_toFinset.mpr hv₀⟩, huv₀⟩⟩
  obtain ⟨⟨u, v⟩, huv_mem, hmin⟩ :=
    Finset.exists_min_image pairs (fun p ↦ dist p.1 p.2) hpne
  have huv_prod := (Finset.mem_filter.mp huv_mem).1
  have huv_ne : u ≠ v := (Finset.mem_filter.mp huv_mem).2
  have hu_ext : u ∈ U.extremePoints ℝ :=
    hVfin.mem_toFinset.mp (Finset.mem_product.mp huv_prod).1
  have hv_ext : v ∈ U.extremePoints ℝ :=
    hVfin.mem_toFinset.mp (Finset.mem_product.mp huv_prod).2
  refine ⟨u, hu_ext, v, hv_ext, huv_ne, le_antisymm ?_ (minVertexDist_le_dist hu_ext hv_ext huv_ne)⟩
  rw [minVertexDist_def]
  refine le_csInf ⟨dist u₀ v₀, u₀, hu₀, v₀, hv₀, huv₀, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  exact hmin (x, y) (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hVfin.mem_toFinset.mpr hx, hVfin.mem_toFinset.mpr hy⟩, hxy⟩)

theorem minVertexDist_pos {U : Set E} (hU : Convex.IsPolytope U)
    (hdim : 1 ≤ Convex.affineDim U) : 0 < minVertexDist U := by
  obtain ⟨u, _, v, _, huv, heq⟩ := exists_extremePoints_dist_eq_minVertexDist hU hdim
  rw [← heq]
  exact dist_pos.mpr huv

omit [FiniteDimensional ℝ E] in
private lemma parallelogram_choice (s d : E) :
    ‖s + d‖ ^ 2 ≤ ‖s‖ ^ 2 + ‖d‖ ^ 2 ∨ ‖s - d‖ ^ 2 ≤ ‖s‖ ^ 2 + ‖d‖ ^ 2 := by
  have hadd : ‖s + d‖ ^ 2 = ‖s‖ ^ 2 + 2 * ⟪s, d⟫ + ‖d‖ ^ 2 := norm_add_sq_real s d
  have hsub : ‖s - d‖ ^ 2 = ‖s‖ ^ 2 - 2 * ⟪s, d⟫ + ‖d‖ ^ 2 := norm_sub_sq_real s d
  by_cases h : ⟪s, d⟫ ≤ 0
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- **Inductive face-nesting chain** (, Section 2): for any convex polytope $U$
of affine dimension $m \ge 1$ and any $t \in \mathbb{N}$ with $2t \le m + 1$, there exist faces
$L \subseteq U_t$ of $U$ and $2t$ pairwise distinct vertices $p_0, \dots, p_{t-1} \in L$ and
$q_0, \dots, q_{t-1} \notin U_t$ satisfying $\dim(L) = t - 1$, $\dim(U_t) = m - t$,
$\|p_0 - q_0\| = \rho(U)$ (when $t > 0$), $\rho(U) \le \|p_r - q_r\| \le \mathrm{diam}(U)$,
and $\|\sum_{r=0}^{t-1} (p_r - q_r)\|^2 \le \sum_{r=0}^{t-1} \|p_r - q_r\|^2$. -/
theorem exists_face_nesting_chain {U : Set E} (hU : Convex.IsPolytope U)
    (hm : 1 ≤ Convex.affineDim U) {t : ℕ} (ht : 2 * t ≤ Convex.affineDim U + 1) :
    ∃ (L U_t : Set E) (p q : Fin t → E),
      Convex.IsFace U L ∧ Convex.IsFace U U_t ∧
      L ⊆ U_t ∧
      faceDim L = (t : ℤ) - 1 ∧
      faceDim U_t = (Convex.affineDim U : ℤ) - (t : ℤ) ∧
      (t = 0 → L = ∅ ∧ U_t = U) ∧
      (0 < t → L.Nonempty ∧ U_t.Nonempty) ∧
      (∀ r : Fin t, p r ∈ U.extremePoints ℝ ∧ p r ∈ L) ∧
      (∀ r : Fin t, q r ∈ U.extremePoints ℝ ∧ q r ∉ U_t) ∧
      Function.Injective p ∧
      Function.Injective q ∧
      (∀ r₁ r₂ : Fin t, p r₁ ≠ q r₂) ∧
      (∀ ht0 : 0 < t, dist (p ⟨0, ht0⟩) (q ⟨0, ht0⟩) = minVertexDist U) ∧
      (∀ r : Fin t, minVertexDist U ≤ dist (p r) (q r) ∧ dist (p r) (q r) ≤ Metric.diam U) ∧
      ‖∑ r : Fin t, (p r - q r)‖ ^ 2 ≤ ∑ r : Fin t, ‖p r - q r‖ ^ 2 := by
  induction t with
  | zero =>
    have hUne : U.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Convex.affineDim_empty] at hm
      omega
    refine ⟨∅, U, Fin.elim0, Fin.elim0,
      Convex.isFace_empty U, Convex.isFace_self U, empty_subset U,
      faceDim_empty, by rw [faceDim_of_nonempty hUne]; omega,
      fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ by omega,
      fun r ↦ r.elim0, fun r ↦ r.elim0,
      fun r ↦ r.elim0, fun r ↦ r.elim0, fun r₁ ↦ r₁.elim0,
      fun ht0 ↦ by omega, fun r ↦ r.elim0, by simp⟩
  | succ t ih =>
    obtain ⟨L, U_t, p, q, hL_face, hUt_face, hLUt, hdim_L, hdim_Ut, hzero, hpos,
      hp_mem, hq_mem, hp_inj, hq_inj, hpq_ne, hdist0, hdist_bounds, hnorm_sq⟩ :=
      ih (by omega)
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · obtain ⟨hL_eq, hUt_eq⟩ := hzero rfl
      obtain ⟨a, ha, b, hb, hab, hdist_ab⟩ := exists_extremePoints_dist_eq_minVertexDist hU hm
      obtain ⟨f_a, f_b, h_a, h_b, hf_a, hf_b, hh_a, hh_b, hfa_eq, _, hfa_hb, hhb_U, _, _,
        ha_diff, hb_diff, hdim_fa, _, _, hdim_hb⟩ :=
        exists_face_nesting_pair_of_empty hU hm ha hb hab
      have ha_fa : a ∈ f_a := ha_diff.1
      have ha_hb : a ∈ h_b := hfa_hb ha_fa
      have hb_not_hb : b ∉ h_b := hb_diff.2
      have hUne : U.Nonempty := ⟨a, extremePoints_subset ha⟩
      refine ⟨f_a, h_b, fun _ ↦ a, fun _ ↦ b,
        hf_a, hh_b, hfa_hb,
        by rw [hdim_fa]; norm_num,
        by rw [hdim_hb, faceDim_of_nonempty hUne]; omega,
        fun h ↦ by omega,
        fun _ ↦ ⟨⟨a, ha_fa⟩, ⟨a, ha_hb⟩⟩,
        fun _ ↦ ⟨ha, ha_fa⟩,
        fun _ ↦ ⟨hb, hb_not_hb⟩,
        fun r₁ r₂ _ ↦ by ext; omega,
        fun r₁ r₂ _ ↦ by ext; omega,
        fun _ _ ↦ hab,
        fun _ ↦ hdist_ab,
        fun _ ↦ ⟨minVertexDist_le_dist ha hb hab,
          Metric.dist_le_diam_of_mem hU.isCompact.isBounded
            (extremePoints_subset ha) (extremePoints_subset hb)⟩,
        by simp⟩
    · have hUt_poly : Convex.IsPolytope U_t := hU.of_isFace hUt_face
      have hL_in_Ut : Convex.IsFace U_t L := hL_face.mono hUt_face.subset hLUt
      have hgap : 2 ≤ faceDim U_t - faceDim L := by
        rw [hdim_Ut, hdim_L]
        omega
      obtain ⟨a, b, f_a, f_b, h_a, h_b, ha_ext_Ut, hb_ext_Ut, hab,
        hf_a_Ut, hf_b_Ut, hh_a_Ut, hh_b_Ut,
        hL_fa, hfa_hb, hhb_Ut, hL_fb, hfb_ha, hha_Ut,
        ha_diff, hb_diff, hdim_fa, hdim_fb, hdim_ha, hdim_hb⟩ :=
        exists_face_nesting_pair hUt_poly hL_in_Ut hgap
      have ha_U : a ∈ U.extremePoints ℝ ∧ a ∈ U_t := by
        rwa [hUt_face.extremePoints_eq] at ha_ext_Ut
      have hb_U : b ∈ U.extremePoints ℝ ∧ b ∈ U_t := by
        rwa [hUt_face.extremePoints_eq] at hb_ext_Ut
      let s : E := ∑ r : Fin t, (p r - q r)
      let d : E := a - b
      obtain ⟨L', U', a', b', hL'_face, hU'_face, hL_L', hL'_U', hU'_Ut,
        ha'_ext, ha'_Ut, ha'_L', ha'_not_L, hb'_ext, hb'_Ut, hb'_not_U',
        hdim_L', hdim_U', hstep_norm⟩ :
        ∃ (L' U' : Set E) (a' b' : E),
          Convex.IsFace U L' ∧ Convex.IsFace U U' ∧
          L ⊆ L' ∧ L' ⊆ U' ∧ U' ⊆ U_t ∧
          a' ∈ U.extremePoints ℝ ∧ a' ∈ U_t ∧ a' ∈ L' ∧ a' ∉ L ∧
          b' ∈ U.extremePoints ℝ ∧ b' ∈ U_t ∧ b' ∉ U' ∧
          faceDim L' = ((t + 1 : ℕ) : ℤ) - 1 ∧
          faceDim U' = (Convex.affineDim U : ℤ) - ((t + 1 : ℕ) : ℤ) ∧
          ‖s + (a' - b')‖ ^ 2 ≤ ‖s‖ ^ 2 + ‖a' - b'‖ ^ 2 := by
        rcases parallelogram_choice s d with hplus | hminus
        · refine ⟨f_a, h_b, a, b,
            hUt_face.trans hU hf_a_Ut, hUt_face.trans hU hh_b_Ut,
            hL_fa.subset, hfa_hb, hhb_Ut.subset,
            ha_U.1, ha_U.2, ha_diff.1, fun haL ↦ ha_diff.2 (hfb_ha (hL_fb.subset haL)),
            hb_U.1, hb_U.2, hb_diff.2,
            by rw [hdim_fa, hdim_L]; omega,
            by rw [hdim_hb, hdim_Ut]; omega,
            hplus⟩
        · refine ⟨f_b, h_a, b, a,
            hUt_face.trans hU hf_b_Ut, hUt_face.trans hU hh_a_Ut,
            hL_fb.subset, hfb_ha, hha_Ut.subset,
            hb_U.1, hb_U.2, hb_diff.1, fun hbL ↦ hb_diff.2 (hfa_hb (hL_fa.subset hbL)),
            ha_U.1, ha_U.2, ha_diff.2,
            by rw [hdim_fb, hdim_L]; omega,
            by rw [hdim_ha, hdim_Ut]; omega,
            ?_⟩
          have hsub_eq : s + (b - a) = s - d := by
            dsimp [d]
            abel
          have hnorm_ba : ‖b - a‖ = ‖d‖ := norm_sub_rev b a
          rw [hsub_eq, hnorm_ba]
          exact hminus
      have hab' : a' ≠ b' := fun hEq ↦ hb'_not_U' (hEq ▸ hL'_U' ha'_L')
      let p' : Fin (t + 1) → E := Fin.snoc p a'
      let q' : Fin (t + 1) → E := Fin.snoc q b'
      have hp'_mem : ∀ r : Fin (t + 1), p' r ∈ U.extremePoints ℝ ∧ p' r ∈ L' := by
        intro r
        refine Fin.lastCases ?_ (fun i ↦ ?_) r
        · simp only [p', Fin.snoc_last]
          exact ⟨ha'_ext, ha'_L'⟩
        · simp only [p', Fin.snoc_castSucc]
          exact ⟨(hp_mem i).1, hL_L' (hp_mem i).2⟩
      have hq'_mem : ∀ r : Fin (t + 1), q' r ∈ U.extremePoints ℝ ∧ q' r ∉ U' := by
        intro r
        refine Fin.lastCases ?_ (fun i ↦ ?_) r
        · simp only [q', Fin.snoc_last]
          exact ⟨hb'_ext, hb'_not_U'⟩
        · simp only [q', Fin.snoc_castSucc]
          exact ⟨(hq_mem i).1, fun hmem ↦ (hq_mem i).2 (hU'_Ut hmem)⟩
      have hp'_inj : Function.Injective p' := by
        intro r₁ r₂ hEq
        revert hEq
        refine Fin.lastCases ?_ (fun i₁ ↦ ?_) r₁
        · refine Fin.lastCases (fun _ ↦ rfl) (fun i₂ hEq' ↦ False.elim ?_) r₂
          simp only [p', Fin.snoc_last, Fin.snoc_castSucc] at hEq'
          exact ha'_not_L (hEq' ▸ (hp_mem i₂).2)
        · refine Fin.lastCases (fun hEq' ↦ False.elim ?_) (fun i₂ hEq' ↦ ?_) r₂
          · simp only [p', Fin.snoc_last, Fin.snoc_castSucc] at hEq'
            exact ha'_not_L (hEq' ▸ (hp_mem i₁).2)
          · simp only [p', Fin.snoc_castSucc] at hEq'
            exact congrArg Fin.castSucc (hp_inj hEq')
      have hq'_inj : Function.Injective q' := by
        intro r₁ r₂ hEq
        revert hEq
        refine Fin.lastCases ?_ (fun i₁ ↦ ?_) r₁
        · refine Fin.lastCases (fun _ ↦ rfl) (fun i₂ hEq' ↦ False.elim ?_) r₂
          simp only [q', Fin.snoc_last, Fin.snoc_castSucc] at hEq'
          exact (hq_mem i₂).2 (hEq' ▸ hb'_Ut)
        · refine Fin.lastCases (fun hEq' ↦ False.elim ?_) (fun i₂ hEq' ↦ ?_) r₂
          · simp only [q', Fin.snoc_last, Fin.snoc_castSucc] at hEq'
            exact (hq_mem i₁).2 (hEq' ▸ hb'_Ut)
          · simp only [q', Fin.snoc_castSucc] at hEq'
            exact congrArg Fin.castSucc (hq_inj hEq')
      have hpq'_ne : ∀ r₁ r₂ : Fin (t + 1), p' r₁ ≠ q' r₂ := fun r₁ r₂ hEq ↦
        (hq'_mem r₂).2 (hEq ▸ hL'_U' (hp'_mem r₁).2)
      have hdist0' : ∀ ht0 : 0 < t + 1,
          dist (p' ⟨0, ht0⟩) (q' ⟨0, ht0⟩) = minVertexDist U := by
        intro ht0
        have h0_eq : (⟨0, ht0⟩ : Fin (t + 1)) = (⟨0, ht_pos⟩ : Fin t).castSucc := rfl
        rw [h0_eq]
        simp only [p', q', Fin.snoc_castSucc]
        exact hdist0 ht_pos
      have hdist_bounds' : ∀ r : Fin (t + 1),
          minVertexDist U ≤ dist (p' r) (q' r) ∧ dist (p' r) (q' r) ≤ Metric.diam U := by
        intro r
        refine Fin.lastCases ?_ (fun i ↦ ?_) r
        · simp only [p', q', Fin.snoc_last]
          exact ⟨minVertexDist_le_dist ha'_ext hb'_ext hab',
            Metric.dist_le_diam_of_mem hU.isCompact.isBounded
              (extremePoints_subset ha'_ext) (extremePoints_subset hb'_ext)⟩
        · simp only [p', q', Fin.snoc_castSucc]
          exact hdist_bounds i
      have hnorm_sq' :
          ‖∑ r : Fin (t + 1), (p' r - q' r)‖ ^ 2 ≤ ∑ r : Fin (t + 1), ‖p' r - q' r‖ ^ 2 := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [p', q', Fin.snoc_castSucc, Fin.snoc_last]
        change ‖s + (a' - b')‖ ^ 2 ≤ (∑ r : Fin t, ‖p r - q r‖ ^ 2) + ‖a' - b'‖ ^ 2
        linarith
      exact ⟨L', U', p', q', hL'_face, hU'_face, hL'_U', hdim_L', hdim_U',
        fun h ↦ by omega,
        fun _ ↦ ⟨⟨a', ha'_L'⟩, ⟨a', hL'_U' ha'_L'⟩⟩,
        hp'_mem, hq'_mem, hp'_inj, hq'_inj, hpq'_ne, hdist0', hdist_bounds', hnorm_sq'⟩

end FaceNestingChain

end Papers.arxiv_2609_32440
