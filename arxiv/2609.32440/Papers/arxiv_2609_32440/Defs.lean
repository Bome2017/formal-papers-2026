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

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.IsotropicConvex.Isotropic
public import Mathlib.Topology.MetricSpace.Bounded

import PaperLib.Geometry.Convex.Polytope.NormalCone
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Facial Distance, Local Facial Distance, Diameter, and Regular Simplices

Core definitions and metric/simplex lemmas for Deza, Mart\'inez-Rubio, Pe\~na, and Wirth,
*Facial distance and diameter* (`arXiv:2609.32440`, Section 1 & Section 2):

- `setDist`: infimum distance $\mathrm{dist}(A, B) = \inf_{x \in A, y \in B} \|x - y\|$
  between two sets in a normed space, with attainment on nonempty compact sets.
- `facialDistance`: the facial distance $\Phi(P) = \min_{F \in \mathcal{F}}
  \mathrm{dist}(F, \mathrm{conv}(\mathrm{vert}(P) \setminus F))$ of $P$.
- `localFacialDistance`: the local facial distance $\Phi(F, P) = \min_{G \in \mathcal{F},\,
  G \subseteq F} \mathrm{dist}(G, \mathrm{conv}(\mathrm{vert}(P) \setminus G))$
  for a face $F$ of $P$.
- `IsRegularKSimplex`: a $d$-dimensional regular simplex in a Euclidean space $E$, bridging to
  `Convex.IsRegularSimplex` when $d = \dim_{\mathbb{R}} E$.

## Main declarations

- `Papers.arxiv_2609_32440.setDist`, `setDist_nonneg`, `setDist_le_dist`, `le_setDist`,
  `setDist_comm`, `exists_dist_eq_setDist`
- `Papers.arxiv_2609_32440.facialDistance`, `facialDistance_nonneg`, `facialDistance_le`,
  `facialDistance_le_dist`, `exists_properFace_facialDistance`, `facialDistance_pos`
- `Papers.arxiv_2609_32440.localFacialDistance`, `localFacialDistance_nonneg`,
  `localFacialDistance_le`, `localFacialDistance_self`
- `Papers.arxiv_2609_32440.IsRegularKSimplex`, `isRegularSimplex_iff_isRegularKSimplex`

## Source correspondence

- `facial-distance-diameterArXiv.tex` (, lines 99–119):
  `setDist`, `facialDistance`, `IsRegularKSimplex`.
- `facial-distance-diameterArXiv.tex` (, lines 336–342):
  `localFacialDistance`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Metric
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_32440

/-! ### Set distance -/

section SetDist

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Distance $\mathrm{dist}(A, B) = \inf \{\|x - y\| : x \in A,\, y \in B\}$ between two
subsets of a seminormed group (defaulting to `0` when either set is empty). -/
noncomputable def setDist (A B : Set E) : ℝ :=
  sInf {d : ℝ | ∃ x ∈ A, ∃ y ∈ B, d = dist x y}

theorem setDist_def (A B : Set E) :
    setDist A B = sInf {d : ℝ | ∃ x ∈ A, ∃ y ∈ B, d = dist x y} := rfl

theorem setDist_nonneg (A B : Set E) : 0 ≤ setDist A B := by
  rw [setDist_def]
  exact Real.sInf_nonneg fun d ⟨_, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg

theorem setDist_le_dist {A B : Set E} {x y : E} (hx : x ∈ A) (hy : y ∈ B) :
    setDist A B ≤ dist x y := by
  rw [setDist_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg⟩ ⟨x, hx, y, hy, rfl⟩

theorem le_setDist {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ}
    (hr : ∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y) : r ≤ setDist A B := by
  obtain ⟨x₀, hx₀⟩ := hA; obtain ⟨y₀, hy₀⟩ := hB
  rw [setDist_def]
  refine le_csInf ⟨dist x₀ y₀, x₀, hx₀, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact hr x hx y hy

theorem setDist_comm (A B : Set E) : setDist A B = setDist B A := by
  rw [setDist_def, setDist_def]
  congr 1; ext d
  exact ⟨fun ⟨x, hx, y, hy, hd⟩ ↦ ⟨y, hy, x, hx, hd.trans (dist_comm x y)⟩,
    fun ⟨y, hy, x, hx, hd⟩ ↦ ⟨x, hx, y, hy, hd.trans (dist_comm y x)⟩⟩

/-- Two nonempty compact subsets of a normed space attain their infimum distance. -/
theorem exists_dist_eq_setDist {F : Type*} [NormedAddCommGroup F] {A B : Set F}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, dist x y = setDist A B := by
  have hAB : IsCompact (A ×ˢ B) := hA.prod hB
  have hABne : (A ×ˢ B).Nonempty := hAne.prod hBne
  have hcont : ContinuousOn (fun p : F × F ↦ dist p.1 p.2) (A ×ˢ B) :=
    continuous_dist.continuousOn
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := hAB.exists_isMinOn hABne hcont
  refine ⟨x₀, hx₀, y₀, hy₀, le_antisymm ?_ (setDist_le_dist hx₀ hy₀)⟩
  exact le_setDist hAne hBne fun x hx y hy ↦ hmin (Set.mk_mem_prod hx hy)

end SetDist

/-! ### Facial distance and local facial distance -/

section FacialDistance

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **facial distance** (pyramidal width) of a polytope $P \subseteq E$:
$$\Phi(P) = \min_{F \in \mathcal{F}}
  \mathrm{dist}\bigl(F, \mathrm{conv}(\mathrm{vert}(P) \setminus F)\bigr),$$
where $\mathcal{F}$ is the set of proper faces of $P$ (excluding $\emptyset$ and $P$). -/
noncomputable def facialDistance (P : Set E) : ℝ :=
  sInf {d : ℝ | ∃ F : Set E, Convex.IsFace P F ∧ F.Nonempty ∧ F ≠ P ∧
    d = setDist F (convexHull ℝ (P.extremePoints ℝ \ F))}

theorem facialDistance_def (P : Set E) :
    facialDistance P = sInf {d : ℝ | ∃ F : Set E, Convex.IsFace P F ∧ F.Nonempty ∧ F ≠ P ∧
      d = setDist F (convexHull ℝ (P.extremePoints ℝ \ F))} := rfl

theorem facialDistance_nonneg (P : Set E) : 0 ≤ facialDistance P := by
  rw [facialDistance_def]
  exact Real.sInf_nonneg fun d ⟨_, _, _, _, hd⟩ ↦ hd ▸ setDist_nonneg _ _

theorem facialDistance_le {P F : Set E} (hF : Convex.IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) :
    facialDistance P ≤ setDist F (convexHull ℝ (P.extremePoints ℝ \ F)) := by
  rw [facialDistance_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, _, hd⟩ ↦ hd ▸ setDist_nonneg _ _⟩ ⟨F, hF, hFne, hFP, rfl⟩

theorem facialDistance_le_dist {P F : Set E} (hF : Convex.IsFace P F) (hFne : F.Nonempty)
    (hFP : F ≠ P) {x y : E} (hx : x ∈ F) (hy : y ∈ convexHull ℝ (P.extremePoints ℝ \ F)) :
    facialDistance P ≤ dist x y :=
  (facialDistance_le hF hFne hFP).trans (setDist_le_dist hx hy)

/-- The **local facial distance** $\Phi(F, P)$ of a subset $F$ relative to a polytope $P$:
$$\Phi(F, P) = \min_{G \in \mathcal{F},\, G \subseteq F}
  \mathrm{dist}\bigl(G, \mathrm{conv}(\mathrm{vert}(P) \setminus G)\bigr).$$ -/
noncomputable def localFacialDistance (F P : Set E) : ℝ :=
  sInf {d : ℝ | ∃ G : Set E, Convex.IsFace P G ∧ G.Nonempty ∧ G ≠ P ∧ G ⊆ F ∧
    d = setDist G (convexHull ℝ (P.extremePoints ℝ \ G))}

theorem localFacialDistance_def (F P : Set E) :
    localFacialDistance F P = sInf {d : ℝ | ∃ G : Set E, Convex.IsFace P G ∧ G.Nonempty ∧
      G ≠ P ∧ G ⊆ F ∧ d = setDist G (convexHull ℝ (P.extremePoints ℝ \ G))} := rfl

theorem localFacialDistance_nonneg (F P : Set E) : 0 ≤ localFacialDistance F P := by
  rw [localFacialDistance_def]
  exact Real.sInf_nonneg fun d ⟨_, _, _, _, _, hd⟩ ↦ hd ▸ setDist_nonneg _ _

theorem localFacialDistance_le {F G P : Set E} (hG : Convex.IsFace P G) (hGne : G.Nonempty)
    (hGP : G ≠ P) (hGF : G ⊆ F) :
    localFacialDistance F P ≤ setDist G (convexHull ℝ (P.extremePoints ℝ \ G)) := by
  rw [localFacialDistance_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, _, _, hd⟩ ↦ hd ▸ setDist_nonneg _ _⟩
    ⟨G, hG, hGne, hGP, hGF, rfl⟩

@[simp]
theorem localFacialDistance_self (P : Set E) : localFacialDistance P P = facialDistance P := by
  rw [localFacialDistance_def, facialDistance_def]
  congr 1; ext d
  exact ⟨fun ⟨G, hG, hGne, hGP, _, hd⟩ ↦ ⟨G, hG, hGne, hGP, hd⟩,
    fun ⟨G, hG, hGne, hGP, hd⟩ ↦ ⟨G, hG, hGne, hGP, hG.subset, hd⟩⟩

end FacialDistance

section FacialDistanceNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a convex polytope $P$ of affine dimension at least $1$, there exists a proper face $F$
attaining $\Phi(P)$. -/
theorem exists_properFace_facialDistance {P : Set E} (hP : Convex.IsPolytope P)
    (hdim : 1 ≤ Convex.affineDim P) :
    ∃ F : Set E, Convex.IsFace P F ∧ F.Nonempty ∧ F ≠ P ∧
      facialDistance P = setDist F (convexHull ℝ (P.extremePoints ℝ \ F)) := by
  classical
  have hPne : P.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Convex.affineDim_empty] at hdim; omega
  have hVne : (P.extremePoints ℝ).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hPeq := hP.convexHull_extremePoints
    rw [hemp, convexHull_empty] at hPeq
    exact hPne.ne_empty hPeq
  obtain ⟨v₀, hv₀⟩ := hVne
  have hv₀_face : Convex.IsFace P {v₀} :=
    (hP.isFace_iff_isExtreme (convex_singleton v₀)).mpr (isExtreme_singleton.mpr hv₀)
  have hv₀_ne_P : ({v₀} : Set E) ≠ P := fun hEq ↦ by
    rw [← hEq, Convex.affineDim_singleton] at hdim; omega
  let S : Set (Set E) := {F : Set E | Convex.IsFace P F ∧ F.Nonempty ∧ F ≠ P}
  have hSfin : S.Finite := hP.finite_faces.subset fun _ h ↦ h.1
  have hSne : hSfin.toFinset.Nonempty :=
    ⟨{v₀}, hSfin.mem_toFinset.mpr ⟨hv₀_face, singleton_nonempty v₀, hv₀_ne_P⟩⟩
  let f : Set E → ℝ := fun F ↦ setDist F (convexHull ℝ (P.extremePoints ℝ \ F))
  obtain ⟨F₀, hF₀_mem, hF₀min⟩ := Finset.exists_min_image hSfin.toFinset f hSne
  have hF₀S : F₀ ∈ S := hSfin.mem_toFinset.mp hF₀_mem
  refine ⟨F₀, hF₀S.1, hF₀S.2.1, hF₀S.2.2,
    le_antisymm (facialDistance_le hF₀S.1 hF₀S.2.1 hF₀S.2.2) ?_⟩
  rw [facialDistance_def]
  refine le_csInf ⟨f {v₀}, {v₀}, hv₀_face, singleton_nonempty v₀, hv₀_ne_P, rfl⟩ ?_
  rintro _ ⟨F, hF, hFne, hFP, rfl⟩
  exact hF₀min F (hSfin.mem_toFinset.mpr ⟨hF, hFne, hFP⟩)

omit [FiniteDimensional ℝ E] in
private lemma subset_face_of_mem_convexHull_finset {P F : Set E} (hP : Convex ℝ P)
    (hF : Convex.IsFace P F) {s : Finset E} (hsP : ∀ v ∈ s, v ∈ P)
    {w : E → ℝ} (hw_pos : ∀ v ∈ s, 0 < w v) (hw_sum : ∑ v ∈ s, w v = 1)
    (hmem : ∑ v ∈ s, w v • v ∈ F) : ∀ v ∈ s, v ∈ F := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at hw_sum hmem
    have hwa_pos : 0 < w a := hw_pos a (Finset.mem_insert_self a t)
    rcases t.eq_empty_or_nonempty with rfl | htne
    · simp only [Finset.sum_empty, add_zero] at hw_sum hmem
      rw [hw_sum, one_smul] at hmem
      intro v hv
      rcases Finset.mem_singleton.mp hv with rfl
      exact hmem
    · let r : ℝ := 1 - w a
      have hr_eq : ∑ v ∈ t, w v = r := by dsimp [r]; linarith
      have hr_pos : 0 < r := by
        rw [← hr_eq]
        exact Finset.sum_pos (fun v hv ↦ hw_pos v (Finset.mem_insert_of_mem hv)) htne
      have hwa_lt1 : w a < 1 := by linarith
      let y : E := ∑ v ∈ t, (w v / r) • v
      have hyP : y ∈ P := by
        refine hP.sum_mem (fun v hv ↦ div_nonneg (hw_pos v (Finset.mem_insert_of_mem hv)).le
          hr_pos.le) ?_ (fun v hv ↦ hsP v (Finset.mem_insert_of_mem hv))
        rw [← Finset.sum_div, hr_eq, div_self hr_pos.ne']
      have haP : a ∈ P := hsP a (Finset.mem_insert_self a t)
      have hcomb : (1 - w a) • y + w a • a ∈ F := by
        have heq : (1 - w a) • y + w a • a = w a • a + ∑ v ∈ t, w v • v := by
          rw [add_comm]; congr 1
          dsimp [y, r]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']
        rwa [heq]
      have haF : a ∈ F := hF.mem_right_of_open_combo hyP haP ⟨hwa_pos, hwa_lt1⟩ hcomb
      have hyF : y ∈ F := hF.mem_left_of_open_combo hyP haP ⟨hwa_pos, hwa_lt1⟩ hcomb
      have htF : ∀ v ∈ t, v ∈ F := ih
        (fun v hv ↦ hsP v (Finset.mem_insert_of_mem hv))
        (fun v hv ↦ div_pos (hw_pos v (Finset.mem_insert_of_mem hv)) hr_pos)
        (by rw [← Finset.sum_div, hr_eq, div_self hr_pos.ne']) hyF
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvt
      · exact haF
      · exact htF v hvt

theorem facialDistance_pos {P : Set E} (hP : Convex.IsPolytope P)
    (hdim : 1 ≤ Convex.affineDim P) : 0 < facialDistance P := by
  classical
  obtain ⟨F, hF, hFne, hFP, hPhi⟩ := exists_properFace_facialDistance hP hdim
  rw [hPhi]
  have hVdiff_ne : (P.extremePoints ℝ \ F).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hPsub : P ⊆ F := by
      rw [hP.convexHull_extremePoints]
      exact convexHull_min hemp (hF.convex hP.convex)
    exact hFP (Subset.antisymm hF.subset hPsub)
  have hVdiff_fin : (P.extremePoints ℝ \ F).Finite := hP.extremePoints_finite.sdiff
  have hconv_cpt : IsCompact (convexHull ℝ (P.extremePoints ℝ \ F)) :=
    hVdiff_fin.isCompact_convexHull ℝ
  have hF_cpt : IsCompact F := (hP.of_isFace hF).isCompact
  obtain ⟨x, hxF, y, hyC, hdist⟩ :=
    exists_dist_eq_setDist hF_cpt hFne hconv_cpt hVdiff_ne.convexHull
  rw [← hdist, dist_pos]
  intro hxy; subst hxy
  rcases Finset.mem_convexHull'.mp (by rwa [← hVdiff_fin.coe_toFinset] at hyC) with
    ⟨f, hf_nn, hf_sum, hf_eq⟩
  set S₀ : Finset E := hVdiff_fin.toFinset
  have hS₀_sub : ∀ v ∈ S₀, v ∈ P.extremePoints ℝ \ F := fun v hv ↦ hVdiff_fin.mem_toFinset.mp hv
  set S₁ : Finset E := S₀.filter (fun v : E ↦ (0 : ℝ) < f v)
  have hS₁_sum : ∑ v ∈ S₁, f v = 1 := by
    rw [← hf_sum]
    exact Finset.sum_filter_of_ne fun v hvS₀ hne ↦ by_contra fun hnot ↦ hne <| by
      have hle : f v ≤ 0 := not_lt.mp hnot
      exact le_antisymm hle (hf_nn v hvS₀)
  have hS₁_eq : ∑ v ∈ S₁, f v • v = x := by
    rw [← hf_eq]
    exact Finset.sum_filter_of_ne fun v hvS₀ hne ↦ by_contra fun hnot ↦ hne <| by
      have hle : f v ≤ 0 := not_lt.mp hnot
      rw [le_antisymm hle (hf_nn v hvS₀), zero_smul]
  have hS₁_ne : S₁.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hS₁_sum
  obtain ⟨v₀, hv₀S₁⟩ := hS₁_ne
  have hv₀S₀ : v₀ ∈ S₀ := (Finset.mem_filter.mp (hv₀S₁ : v₀ ∈ S₁)).1
  have hv₀F : v₀ ∈ F := subset_face_of_mem_convexHull_finset hP.convex hF
    (fun v hv ↦ extremePoints_subset (hS₀_sub v (Finset.mem_filter.mp (hv : v ∈ S₁)).1).1)
    (fun v hv ↦ (Finset.mem_filter.mp (hv : v ∈ S₁)).2) hS₁_sum (hS₁_eq ▸ hxF) v₀ hv₀S₁
  exact (hS₀_sub v₀ hv₀S₀).2 hv₀F

end FacialDistanceNormed

/-! ### Regular $d$-simplices -/

section RegularSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset $S \subseteq E$ is a **$d$-dimensional regular simplex** if it is the closed simplex
of an `Affine.Simplex ℝ E d` whose vertices have equal positive pairwise distances. -/
def IsRegularKSimplex (d : ℕ) (S : Set E) : Prop :=
  ∃ s : Affine.Simplex ℝ E d, ∃ ℓ : ℝ, 0 < ℓ ∧ S = s.closedSimplex ∧
    ∀ i j, i ≠ j → dist (s.points i) (s.points j) = ℓ

theorem isRegularKSimplex_def (d : ℕ) (S : Set E) :
    IsRegularKSimplex d S = (∃ s : Affine.Simplex ℝ E d, ∃ ℓ : ℝ, 0 < ℓ ∧ S = s.closedSimplex ∧
      ∀ i j, i ≠ j → dist (s.points i) (s.points j) = ℓ) := rfl

@[simp, grind =]
theorem isRegularKSimplex_iff {d : ℕ} {S : Set E} :
    IsRegularKSimplex d S ↔ ∃ s : Affine.Simplex ℝ E d, ∃ ℓ : ℝ, 0 < ℓ ∧ S = s.closedSimplex ∧
      ∀ i j, i ≠ j → dist (s.points i) (s.points j) = ℓ := Iff.rfl

/-- Bridge to `Convex.IsRegularSimplex` when `d = Module.finrank ℝ E`. -/
theorem isRegularSimplex_iff_isRegularKSimplex {S : Set E} :
    Convex.IsRegularSimplex S ↔ IsRegularKSimplex (Module.finrank ℝ E) S := Iff.rfl

end RegularSimplex

end Papers.arxiv_2609_32440
