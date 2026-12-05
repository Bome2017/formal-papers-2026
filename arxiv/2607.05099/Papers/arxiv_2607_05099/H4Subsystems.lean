module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Jun Ge and Zixiang Xu,
   "The sharp asymptotic density of zero-sum-free spherical sets", arXiv:2607.05099 (v2),
   https://arxiv.org/abs/2607.05099v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2607_05099.H4Counts
public import Papers.arxiv_2607_05099.RootConfigA

/-!
# $A_4$-Subsystems of the $H_4$ Line System and Incidence Matrix Identities

Formalizes $A_4$-subsystems $\mathcal{C}$ of the $60$-line $H_4$ configuration $\mathcal{L}$,
their induced triangular graph structure $T(5)$ (`johnsonGraph (Fin 5) 2`), complement Petersen
graph (`petersenGraph`) and strongly regular parameters `(10, 6, 3, 4)`, the classification of all
`10` $A_4$-subsystems through $L_0$ via the `10` triangles in $\mathcal{N}_0(L_0)$, and parts
`(i)` and `(iii)` of `\label{lem:H4-line-incidence}` (`|\mathcal{C}| = 60`, degree `10`, pair
counts `(10, 3, 2, 0, 0)`, and $B B^\top = (-A_\Gamma^3 + 25 A_\Gamma^2 + 80 A_\Gamma) / 36$)
for Hong-Jun Ge and Zixiang Xu, *The sharp asymptotic density of zero-sum-free spherical sets*
(`arXiv:2607.05099v2`).

## Main declarations

* `Papers.arxiv_2607_05099.IsA4Subsystem`,
  `Papers.arxiv_2607_05099.rootsOfLineSet`,
  `Papers.arxiv_2607_05099.IsA4LineSubsystem`,
  `Papers.arxiv_2607_05099.a4Subsystems`,
  `Papers.arxiv_2607_05099.a4LineSubsystems`: canonical definitions of $A_4$-subsystems on
  `Set (Fin 60)` and `Set h4Lines`.
* `Papers.arxiv_2607_05099.petersenIsoKneser`,
  `Papers.arxiv_2607_05099.isA4Subsystem_induce_iso_johnsonGraph`,
  `Papers.arxiv_2607_05099.isA4LineSubsystem_induce_iso_johnsonGraph`,
  `Papers.arxiv_2607_05099.isA4Subsystem_induce_compl_iso_petersen`,
  `Papers.arxiv_2607_05099.isA4Subsystem_induce_isSRGWith`: structural isomorphism
  $\Gamma[C] \simeq T(5)$, complement Petersen graph, and strong regularity `(10, 6, 3, 4)`.
* `Papers.arxiv_2607_05099.n0Set`, `Papers.arxiv_2607_05099.n0Triangles`,
  `Papers.arxiv_2607_05099.rExt`, `Papers.arxiv_2607_05099.c0Ext`,
  `Papers.arxiv_2607_05099.isA4Subsystem_c0Ext`,
  `Papers.arxiv_2607_05099.eq_c0Ext_of_isA4Subsystem_zero`: explicit construction and uniqueness
  of the `10` $A_4$-subsystems containing $L_0$.
* `Papers.arxiv_2607_05099.a4SubsystemsFinset`,
  `Papers.arxiv_2607_05099.a4SubsystemsFinset_card`,
  `Papers.arxiv_2607_05099.ncard_a4Subsystems`,
  `Papers.arxiv_2607_05099.ncard_a4LineSubsystems`,
  `Papers.arxiv_2607_05099.card_a4Subsystems_mem_eq_ten`,
  `Papers.arxiv_2607_05099.card_a4Subsystems_pair_eq`,
  `Papers.arxiv_2607_05099.a4IncidenceMatrix`,
  `Papers.arxiv_2607_05099.a4LineIncidenceMatrix`,
  `Papers.arxiv_2607_05099.a4IncidenceMatrix_mul_transpose`,
  `Papers.arxiv_2607_05099.a4LineIncidenceMatrix_mul_transpose`:
  `\label{lem:app-H4-A4-incidences}` and `\label{lem:H4-line-incidence}(i),(iii)`.

## Source correspondence

* `v2v2.tex` (`arXiv:2607.05099v2`):
  - Section 3 ($A_4$-subsystems, $T(5)$, `\label{lem:H4-line-incidence}(i),(iii)`) and Appendix A.3
    (`\label{lem:app-H4-A4-incidences}`, `(eq:H4-N0-triangles)`, `(eq:H4-extension-count)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_05099

open Finset Matrix Metric Set SimpleGraph
open scoped InnerProductSpace

/-! ### 1. $A_4$-Subsystems and Induced $T(5)$ / Petersen / SRG Structure -/

section A4Definitions

/-- Union of all antipodal root lines `L.1` for `L ∈ S : Set h4Lines`. -/
noncomputable def rootsOfLineSet (S : Set h4Lines) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⋃ L ∈ S, L.1

/-- Definitional unfolding of `rootsOfLineSet`. -/
theorem rootsOfLineSet_def (S : Set h4Lines) :
    rootsOfLineSet S = ⋃ L ∈ S, L.1 := by
  rfl

/-- Pulling back `rootsOfLineSet` along `h4LineEquiv '' C` recovers `rootsOfLines C`. -/
@[simp]
theorem rootsOfLineSet_image_h4LineEquiv (C : Set (Fin 60)) :
    rootsOfLineSet (h4LineEquiv '' C) = rootsOfLines C := by
  rw [rootsOfLineSet_def, rootsOfLines_def]
  ext x
  constructor
  · intro hx
    obtain ⟨L, ⟨i, hiC, rfl⟩, hxL⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hiC, by simpa using hxL⟩
  · intro hx
    obtain ⟨i, hiC, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨h4LineEquiv i, mem_image_of_mem _ hiC, by simpa using hxi⟩

/-- A subset `C ⊆ Fin 60` is an $A_4$-subsystem (`IsA4Subsystem C`) if `C.ncard = 10` and the `20`
roots `rootsOfLines C` on the lines of `C` are isometric to `rootConfigA 5` ($\mathcal{V}_5$). -/
def IsA4Subsystem (C : Set (Fin 60)) : Prop :=
  C.ncard = 10 ∧ Nonempty (↥(rootsOfLines C) ≃ᵢ ↥(rootConfigA 5))

/-- Definitional unfolding of `IsA4Subsystem`. -/
theorem isA4Subsystem_def (C : Set (Fin 60)) :
    IsA4Subsystem C =
      (C.ncard = 10 ∧ Nonempty (↥(rootsOfLines C) ≃ᵢ ↥(rootConfigA 5))) := by
  rfl

/-- Logical characterization of `IsA4Subsystem`. -/
theorem isA4Subsystem_iff {C : Set (Fin 60)} :
    IsA4Subsystem C ↔ C.ncard = 10 ∧ Nonempty (↥(rootsOfLines C) ≃ᵢ ↥(rootConfigA 5)) :=
  Iff.rfl

/-- A subset `S ⊆ h4Lines` is an $A_4$-subsystem (`IsA4LineSubsystem S`) if `S.ncard = 10` and the
`20` roots `rootsOfLineSet S` are isometric to `rootConfigA 5`. -/
def IsA4LineSubsystem (S : Set h4Lines) : Prop :=
  S.ncard = 10 ∧ Nonempty (↥(rootsOfLineSet S) ≃ᵢ ↥(rootConfigA 5))

/-- Definitional unfolding of `IsA4LineSubsystem`. -/
theorem isA4LineSubsystem_def (S : Set h4Lines) :
    IsA4LineSubsystem S =
      (S.ncard = 10 ∧ Nonempty (↥(rootsOfLineSet S) ≃ᵢ ↥(rootConfigA 5))) := by
  rfl

/-- Equivalence between `IsA4LineSubsystem` and `IsA4Subsystem` along `h4LineEquiv`. -/
@[simp]
theorem isA4LineSubsystem_image_h4LineEquiv_iff (C : Set (Fin 60)) :
    IsA4LineSubsystem (h4LineEquiv '' C) ↔ IsA4Subsystem C := by
  rw [IsA4LineSubsystem, IsA4Subsystem, Set.ncard_image_of_injective C h4LineEquiv.injective,
    rootsOfLineSet_image_h4LineEquiv]

/-- Equivalence between `IsA4LineSubsystem S` and `IsA4Subsystem (h4LineEquiv ⁻¹' S)`. -/
theorem isA4LineSubsystem_iff_preimage (S : Set h4Lines) :
    IsA4LineSubsystem S ↔ IsA4Subsystem (h4LineEquiv ⁻¹' S) := by
  have himg : h4LineEquiv '' (h4LineEquiv ⁻¹' S) = S :=
    Set.image_preimage_eq S h4LineEquiv.surjective
  conv_lhs => rw [← himg]
  exact isA4LineSubsystem_image_h4LineEquiv_iff (h4LineEquiv ⁻¹' S)

/-- The family $\mathcal{C}$ of all $A_4$-subsystems of `Fin 60`. -/
def a4Subsystems : Set (Set (Fin 60)) :=
  { C | IsA4Subsystem C }

/-- Membership in `a4Subsystems`. -/
@[simp]
theorem mem_a4Subsystems {C : Set (Fin 60)} : C ∈ a4Subsystems ↔ IsA4Subsystem C :=
  Iff.rfl

/-- The family $\mathcal{C}$ of all $A_4$-subsystems of `h4Lines`. -/
def a4LineSubsystems : Set (Set h4Lines) :=
  { S | IsA4LineSubsystem S }

/-- Membership in `a4LineSubsystems`. -/
@[simp]
theorem mem_a4LineSubsystems {S : Set h4Lines} : S ∈ a4LineSubsystems ↔ IsA4LineSubsystem S :=
  Iff.rfl

private lemma mem_h4Line_sphereIsometryEquiv (g : H4Symm) {i : Fin 60}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ h4Line i) :
    g.toEquiv.sphereIsometryEquiv 1 x ∈ h4Line (g.perm i) := by
  have hcoe : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      g.toEquiv.sphereIsometryEquiv 1 y = Convex.toHomeomorphSphere g.toEquiv y := fun y ↦
    Subtype.ext (by simp [Convex.toHomeomorphSphere_apply])
  rw [hcoe, mem_h4Line_iff]
  rcases mem_h4Line_iff.mp hx with rfl | rfl
  · exact g.map_lineVec i
  · have hneg : Convex.toHomeomorphSphere g.toEquiv (-lineVec i) =
        -Convex.toHomeomorphSphere g.toEquiv (lineVec i) :=
      Subtype.ext (by simp [Convex.toHomeomorphSphere_apply])
    rw [hneg]
    rcases g.map_lineVec i with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, neg_neg])

private lemma image_rootsOfLines_sphereIsometryEquiv (g : H4Symm) (C : Set (Fin 60)) :
    g.toEquiv.sphereIsometryEquiv 1 '' rootsOfLines C = rootsOfLines (g.perm '' C) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hiC, hxi⟩ := mem_rootsOfLines.mp hx
    have hx' : x ∈ h4Line i := mem_h4Line_iff.mpr hxi
    exact mem_rootsOfLines.mpr ⟨g.perm i, mem_image_of_mem _ hiC,
      mem_h4Line_iff.mp (mem_h4Line_sphereIsometryEquiv g hx')⟩
  · intro hy
    obtain ⟨j, ⟨i, hiC, rfl⟩, hyj⟩ := mem_rootsOfLines.mp hy
    let x := (g.toEquiv.sphereIsometryEquiv 1).symm y
    have hy_line : y ∈ h4Line (g.perm i) := mem_h4Line_iff.mpr hyj
    have hx_line : x ∈ h4Line i := by
      have hsymm := mem_h4Line_sphereIsometryEquiv g.symm hy_line
      rw [H4Symm.symm_perm, g.perm.symm_apply_apply] at hsymm
      have heq_x : g.symm.toEquiv.sphereIsometryEquiv 1 y = x := by
        apply Subtype.ext
        simp [x]
      rwa [heq_x] at hsymm
    exact ⟨x, mem_rootsOfLines.mpr ⟨i, hiC, mem_h4Line_iff.mp hx_line⟩,
      (g.toEquiv.sphereIsometryEquiv 1).apply_symm_apply y⟩

/-- `H4Symm` preserves `IsA4Subsystem`. -/
theorem isA4Subsystem_perm_iff (g : H4Symm) (C : Set (Fin 60)) :
    IsA4Subsystem (g.perm '' C) ↔ IsA4Subsystem C := by
  have hiso : ↥(rootsOfLines C) ≃ᵢ ↥(rootsOfLines (g.perm '' C)) :=
    let e := g.toEquiv.sphereIsometryEquiv 1
    { toFun := fun x ↦ ⟨e x.1, by
        rw [← image_rootsOfLines_sphereIsometryEquiv g C]
        exact mem_image_of_mem _ x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        have hy : y.1 ∈ e '' rootsOfLines C := by
          rw [image_rootsOfLines_sphereIsometryEquiv g C]
          exact y.2
        rcases hy with ⟨x, hx, hxy⟩
        have hx' : e.symm y.1 = x := by rw [← hxy, e.symm_apply_apply]
        rwa [hx']⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ e.dist_eq x.1 y.1 }
  rw [IsA4Subsystem, IsA4Subsystem, Set.ncard_image_of_injective C g.perm.injective]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨φ⟩ ↦ ⟨hiso.trans φ⟩, fun ⟨φ⟩ ↦ ⟨hiso.symm.trans φ⟩⟩

private lemma inner_eq_one_sub_dist_sq_div_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x, y⟫_ℝ = 1 - dist x y ^ 2 / 2 := by
  have hsq : dist x y ^ 2 = 2 - 2 * ⟪x, y⟫_ℝ := by
    rw [dist_eq_norm, norm_sub_sq_real, hx, hy]
    ring
  linarith

private lemma neg_iff_inner_eq_neg_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    x = -y ↔ ⟪x, y⟫_ℝ = -1 := by
  constructor
  · rintro rfl
    rw [inner_neg_left, real_inner_self_eq_norm_sq, hy]
    norm_num
  · intro h
    have hnorm : ‖x + y‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hx, hy, h]
      norm_num
    have h0 : x + y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact eq_neg_of_add_eq_zero_left h0

private lemma abs_inner_rootVecA_of_ne {a₁ b₁ a₂ b₂ : Fin 5} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (hne : ({a₁, b₁} : Finset (Fin 5)) ≠ {a₂, b₂}) :
    ((({a₁, b₁} : Finset (Fin 5)) ∩ {a₂, b₂}).card = 1 ∧
        |⟪rootVecA a₁ b₁, rootVecA a₂ b₂⟫_ℝ| = 1 / 2) ∨
      ((({a₁, b₁} : Finset (Fin 5)) ∩ {a₂, b₂}).card = 0 ∧
        |⟪rootVecA a₁ b₁, rootVecA a₂ b₂⟫_ℝ| = 0) := by
  let numZ (u₁ v₁ u₂ v₂ : Fin 5) : ℤ :=
    (if u₁ = u₂ then 1 else 0) - (if u₁ = v₂ then 1 else 0) -
      (if v₁ = u₂ then 1 else 0) + (if v₁ = v₂ then 1 else 0)
  have hcard : ∀ u₁ v₁ u₂ v₂ : Fin 5, u₁ ≠ v₁ → u₂ ≠ v₂ →
      ({u₁, v₁} : Finset (Fin 5)) ≠ {u₂, v₂} →
      ((({u₁, v₁} : Finset (Fin 5)) ∩ {u₂, v₂}).card = 1 ∧
          (numZ u₁ v₁ u₂ v₂ = 1 ∨ numZ u₁ v₁ u₂ v₂ = -1)) ∨
        ((({u₁, v₁} : Finset (Fin 5)) ∩ {u₂, v₂}).card = 0 ∧ numZ u₁ v₁ u₂ v₂ = 0) := by
    decide
  have hcast : ⟪rootVecA a₁ b₁, rootVecA a₂ b₂⟫_ℝ = (numZ a₁ b₁ a₂ b₂ : ℝ) / 2 := by
    rw [inner_rootVecA]
    simp only [numZ, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
  rcases hcard a₁ b₁ a₂ b₂ h₁ h₂ hne with ⟨hc1, hz1 | hz_1⟩ | ⟨hc0, hz0⟩
  · left
    exact ⟨hc1, by rw [hcast, hz1]; norm_num⟩
  · left
    exact ⟨hc1, by rw [hcast, hz_1]; norm_num⟩
  · right
    exact ⟨hc0, by rw [hcast, hz0]; norm_num⟩

private lemma isometryEquiv_preserve_inner {C : Set (Fin 60)}
    (φ : ↥(rootsOfLines C) ≃ᵢ ↥(rootConfigA 5)) (x y : ↥(rootsOfLines C)) :
    ⟪(φ x : EuclideanSpace ℝ (Fin 5)), (φ y : EuclideanSpace ℝ (Fin 5))⟫_ℝ =
      ⟪(x.1 : EuclideanSpace ℝ (Fin 4)), (y.1 : EuclideanSpace ℝ (Fin 4))⟫_ℝ := by
  have hx1 : ‖(x.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.2
  have hy1 : ‖(y.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.mp y.1.2
  obtain ⟨ax, bx, haxbx, hvecx⟩ := mem_rootConfigA.mp (φ x).2
  obtain ⟨ay, by_, hayby, hvecy⟩ := mem_rootConfigA.mp (φ y).2
  have hpx1 : ‖(φ x : EuclideanSpace ℝ (Fin 5))‖ = 1 := by
    rw [← hvecx, norm_rootVecA haxbx]
  have hpy1 : ‖(φ y : EuclideanSpace ℝ (Fin 5))‖ = 1 := by
    rw [← hvecy, norm_rootVecA hayby]
  have hd : dist (φ x) (φ y) = dist x y := φ.dist_eq x y
  have hd_coe :
      dist (φ x : EuclideanSpace ℝ (Fin 5)) (φ y : EuclideanSpace ℝ (Fin 5)) =
        dist (x.1 : EuclideanSpace ℝ (Fin 4)) (y.1 : EuclideanSpace ℝ (Fin 4)) := by
    simpa [Subtype.dist_eq] using hd
  rw [inner_eq_one_sub_dist_sq_div_two hpx1 hpy1,
    inner_eq_one_sub_dist_sq_div_two hx1 hy1, hd_coe]

/-- **Structural graph isomorphism for $A_4$-subsystems**: for any `IsA4Subsystem C`, the induced
subgraph `h4Graph.induce C` is isomorphic to the triangular graph `T(5)` =
`johnsonGraph (Fin 5) 2`. -/
theorem isA4Subsystem_induce_iso_johnsonGraph {C : Set (Fin 60)} (hC : IsA4Subsystem C) :
    Nonempty (h4Graph.induce C ≃g johnsonGraph (Fin 5) 2) := by
  classical
  rcases hC with ⟨hcard, ⟨φ⟩⟩
  let toRoot (i : C) : ↥(rootsOfLines C) :=
    ⟨lineVec i.1, mem_rootsOfLines.mpr ⟨i.1, i.2, Or.inl rfl⟩⟩
  let pairOf (i : C) : {s : Finset (Fin 5) // s.card = 2} :=
    let hmem := mem_rootConfigA.mp (φ (toRoot i)).2
    ⟨{hmem.choose, hmem.choose_spec.choose},
      Finset.card_pair hmem.choose_spec.choose_spec.1⟩
  have pairOf_spec (i : C) :
      ∃ a b : Fin 5, ∃ hab : a ≠ b,
        (φ (toRoot i) : EuclideanSpace ℝ (Fin 5)) = rootVecA a b ∧
          (pairOf i).1 = {a, b} := by
    let hmem := mem_rootConfigA.mp (φ (toRoot i)).2
    exact ⟨hmem.choose, hmem.choose_spec.choose, hmem.choose_spec.choose_spec.1,
      hmem.choose_spec.choose_spec.2.symm, rfl⟩
  have hpair_inj : Function.Injective pairOf := by
    intro i j hij
    obtain ⟨ai, bi, hiab, hvi, hpi⟩ := pairOf_spec i
    obtain ⟨aj, bj, hjab, hvj, hpj⟩ := pairOf_spec j
    have hset : ({ai, bi} : Finset (Fin 5)) = {aj, bj} := by
      rw [← hpi, ← hpj, congrArg Subtype.val hij]
    have hai_mem : ai ∈ ({aj, bj} : Finset (Fin 5)) := hset ▸ (by simp)
    have hbi_mem : bi ∈ ({aj, bj} : Finset (Fin 5)) := hset ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hai_mem hbi_mem
    rcases hai_mem with rfl | rfl <;> rcases hbi_mem with rfl | rfl
    · exact absurd rfl hiab
    · have hφeq : φ (toRoot i) = φ (toRoot j) := Subtype.ext (hvi.trans hvj.symm)
      have hreq := φ.injective hφeq
      exact Subtype.ext (lineVec_injective (congrArg Subtype.val hreq))
    · have hinner_root :
          ⟪(φ (toRoot i) : EuclideanSpace ℝ (Fin 5)),
            (φ (toRoot j) : EuclideanSpace ℝ (Fin 5))⟫_ℝ = -1 := by
        rw [hvi, hvj, ← rootVecA_neg, inner_neg_left, real_inner_self_eq_norm_sq,
          norm_rootVecA hjab]
        norm_num
      rw [isometryEquiv_preserve_inner φ (toRoot i) (toRoot j)] at hinner_root
      have hneg := (neg_iff_inner_eq_neg_one
        (mem_sphere_zero_iff_norm.mp (lineVec i.1).2)
        (mem_sphere_zero_iff_norm.mp (lineVec j.1).2)).mpr hinner_root
      exact absurd (Subtype.ext hneg) (lineVec_ne_neg i.1 j.1)
    · exact absurd rfl hiab
  let _ : Fintype C := C.toFinite.fintype
  have hcard_eq : Fintype.card C = Fintype.card {s : Finset (Fin 5) // s.card = 2} := by
    rw [SimpleGraph.card_finset_card_eq, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      hcard]
    decide
  let e : C ≃ {s : Finset (Fin 5) // s.card = 2} :=
    Equiv.ofBijective pairOf ((Fintype.bijective_iff_injective_and_card pairOf).mpr
      ⟨hpair_inj, hcard_eq⟩)
  refine ⟨⟨e, fun {i j} ↦ ?_⟩⟩
  change (johnsonGraph (Fin 5) 2).Adj (pairOf i) (pairOf j) ↔ h4Graph.Adj i.1 j.1
  rw [johnsonGraph_adj, h4Graph_adj_iff]
  by_cases hij : i = j
  · subst hij
    simp [(pairOf i).2]
  · obtain ⟨ai, bi, hiab, hvi, hpi⟩ := pairOf_spec i
    obtain ⟨aj, bj, hjab, hvj, hpj⟩ := pairOf_spec j
    have hset_ne : ({ai, bi} : Finset (Fin 5)) ≠ {aj, bj} := by
      rw [← hpi, ← hpj]
      intro heq
      exact hij (hpair_inj (Subtype.ext heq))
    have hinner_eq :
        lineAbsInner i.1 j.1 = |⟪rootVecA ai bi, rootVecA aj bj⟫_ℝ| := by
      rw [← hvi, ← hvj, isometryEquiv_preserve_inner φ (toRoot i) (toRoot j), lineAbsInner_def]
    have hval : ((pairOf i).1 ∩ (pairOf j).1).card + 1 = 2 ↔
        (({ai, bi} : Finset (Fin 5)) ∩ {aj, bj}).card = 1 := by
      rw [hpi, hpj]
      omega
    rw [hval, hinner_eq]
    have hne1 : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    rcases abs_inner_rootVecA_of_ne hiab hjab hset_ne with ⟨hc1, hi1⟩ | ⟨hc0, hi0⟩
    · simp [hc1, hi1, hne1]
    · rw [hc0, hi0]
      norm_num

/-- Line-graph version of `isA4Subsystem_induce_iso_johnsonGraph` on `h4Lines`. -/
theorem isA4LineSubsystem_induce_iso_johnsonGraph {S : Set h4Lines} (hS : IsA4LineSubsystem S) :
    Nonempty (h4LineGraph.induce S ≃g johnsonGraph (Fin 5) 2) := by
  let C : Set (Fin 60) := h4LineEquiv ⁻¹' S
  have hC : IsA4Subsystem C := (isA4LineSubsystem_iff_preimage S).mp hS
  obtain ⟨φ⟩ := isA4Subsystem_induce_iso_johnsonGraph hC
  let ψ : h4LineGraph.induce S ≃g h4Graph.induce C :=
    { toEquiv :=
        { toFun := fun ⟨L, hL⟩ ↦ ⟨h4LineEquiv.symm L, by simp [C, hL]⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨h4LineEquiv i, by simpa [C] using hi⟩
          left_inv := fun ⟨L, _⟩ ↦ Subtype.ext (h4LineEquiv.apply_symm_apply L)
          right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (h4LineEquiv.symm_apply_apply i) }
      map_rel_iff' := fun {a b} ↦ by
        change h4Graph.Adj (h4LineEquiv.symm a.1) (h4LineEquiv.symm b.1) ↔
          h4LineGraph.Adj a.1 b.1
        rw [← h4GraphIsoLineGraph_symm_apply, ← h4GraphIsoLineGraph_symm_apply]
        exact h4GraphIsoLineGraph.symm.map_rel_iff }
  exact ⟨ψ.trans φ⟩

/-- Inside an $A_4$-subsystem `C`, any two distinct non-adjacent lines are orthogonal (`stratum =
.sZero`). -/
theorem isA4Subsystem_stratum_sZero_of_not_adj {C : Set (Fin 60)} (hC : IsA4Subsystem C)
    {i j : Fin 60} (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) (hnadj : ¬ h4Graph.Adj i j) :
    stratum i j = .sZero := by
  rcases hC with ⟨-, ⟨φ⟩⟩
  let toRoot (k : Fin 60) (hk : k ∈ C) : ↥(rootsOfLines C) :=
    ⟨lineVec k, mem_rootsOfLines.mpr ⟨k, hk, Or.inl rfl⟩⟩
  obtain ⟨ai, bi, hiab, hvi⟩ := mem_rootConfigA.mp (φ (toRoot i hi)).2
  obtain ⟨aj, bj, hjab, hvj⟩ := mem_rootConfigA.mp (φ (toRoot j hj)).2
  have hinner_eq : lineAbsInner i j = |⟪rootVecA ai bi, rootVecA aj bj⟫_ℝ| := by
    rw [hvi, hvj, isometryEquiv_preserve_inner φ (toRoot i hi) (toRoot j hj), lineAbsInner_def]
  have hne_half : lineAbsInner i j ≠ 1 / 2 := fun h ↦ hnadj ((h4Graph_adj_iff i j).mpr ⟨hij, h⟩)
  have hne_set : ({ai, bi} : Finset (Fin 5)) ≠ {aj, bj} := by
    intro hset
    have hai_mem : ai ∈ ({aj, bj} : Finset (Fin 5)) := hset ▸ (by simp)
    have hbi_mem : bi ∈ ({aj, bj} : Finset (Fin 5)) := hset ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hai_mem hbi_mem
    rcases hai_mem with rfl | rfl <;> rcases hbi_mem with rfl | rfl
    · exact absurd rfl hiab
    · have hreq :=
        φ.injective (Subtype.ext (hvi.symm.trans hvj) : φ (toRoot i hi) = φ (toRoot j hj))
      exact hij (lineVec_injective (congrArg Subtype.val hreq))
    · have hinner_root :
          ⟪(φ (toRoot i hi) : EuclideanSpace ℝ (Fin 5)),
            (φ (toRoot j hj) : EuclideanSpace ℝ (Fin 5))⟫_ℝ = -1 := by
        rw [← hvi, ← hvj, ← rootVecA_neg, inner_neg_left, real_inner_self_eq_norm_sq,
          norm_rootVecA hjab]
        norm_num
      rw [isometryEquiv_preserve_inner φ (toRoot i hi) (toRoot j hj)] at hinner_root
      have hneg := (neg_iff_inner_eq_neg_one
        (mem_sphere_zero_iff_norm.mp (lineVec i).2)
        (mem_sphere_zero_iff_norm.mp (lineVec j).2)).mpr hinner_root
      exact lineVec_ne_neg i j (Subtype.ext hneg)
    · exact absurd rfl hiab
  have hzero : lineAbsInner i j = 0 := by
    rw [hinner_eq]
    rcases abs_inner_rootVecA_of_ne hiab hjab hne_set with ⟨_, h12⟩ | ⟨_, h0⟩
    · exact absurd (hinner_eq.trans h12) hne_half
    · exact h0
  rw [lineAbsInner_eq_stratum_val, ← H4Stratum.val_sZero, H4Stratum.val_inj] at hzero
  exact hzero

private def petToKneserFun (x : Fin 5 × Bool) : {s : Finset (Fin 5) // s.card = 2} :=
  if x.2 then
    ⟨{2 * x.1 + 2, 2 * x.1 + 4}, by
      have hc : ∀ i : Fin 5, ({2 * i + 2, 2 * i + 4} : Finset (Fin 5)).card = 2 := by decide
      exact hc x.1⟩
  else
    ⟨{2 * x.1, 2 * x.1 + 1}, by
      have hc : ∀ i : Fin 5, ({2 * i, 2 * i + 1} : Finset (Fin 5)).card = 2 := by decide
      exact hc x.1⟩

private lemma petToKneserFun_injective : Function.Injective petToKneserFun := by
  decide

private lemma petToKneserFun_adj :
    ∀ x y : Fin 5 × Bool,
      (kneserGraph (Fin 5) 2).Adj (petToKneserFun x) (petToKneserFun y) ↔
        petersenGraph.Adj x y := by
  decide

/-- Explicit graph isomorphism `petersenGraph ≃g kneserGraph (Fin 5) 2`. -/
noncomputable def petersenIsoKneser : petersenGraph ≃g kneserGraph (Fin 5) 2 where
  toEquiv := Equiv.ofBijective petToKneserFun
    ((Fintype.bijective_iff_injective_and_card petToKneserFun).mpr
      ⟨petToKneserFun_injective, by
        rw [SimpleGraph.card_finset_card_eq, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool]
        decide⟩)
  map_rel_iff' := petToKneserFun_adj _ _

/-- For any `IsA4Subsystem C`, the complement of `h4Graph.induce C` is isomorphic to
`petersenGraph`. -/
theorem isA4Subsystem_induce_compl_iso_petersen {C : Set (Fin 60)} (hC : IsA4Subsystem C) :
    Nonempty ((h4Graph.induce C)ᶜ ≃g petersenGraph) := by
  classical
  obtain ⟨φ⟩ := isA4Subsystem_induce_iso_johnsonGraph hC
  let φc : (h4Graph.induce C)ᶜ ≃g (johnsonGraph (Fin 5) 2)ᶜ :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simp only [SimpleGraph.compl_adj, ne_eq]
        exact and_congr φ.toEquiv.injective.ne_iff φ.map_rel_iff.not }
  rw [compl_johnsonGraph_two] at φc
  exact ⟨φc.trans petersenIsoKneser.symm⟩

private lemma johnsonGraph_fin_five_two_isSRGWith :
    (johnsonGraph (Fin 5) 2).IsSRGWith 10 6 3 4 := by
  refine ⟨by rw [SimpleGraph.card_finset_card_eq, Fintype.card_fin]; decide, ?_, ?_, ?_⟩
  · intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    revert u
    decide
  · intro u v huv
    rw [← SimpleGraph.card_neighborFinset_inter_eq_card_commonNeighbors]
    revert u v huv
    decide
  · intro u v hne hnadj
    rw [← SimpleGraph.card_neighborFinset_inter_eq_card_commonNeighbors]
    revert u v hne hnadj
    decide

/-- For any `IsA4Subsystem C`, `h4Graph.induce C` is strongly regular with parameters
`(10, 6, 3, 4)`. -/
theorem isA4Subsystem_induce_isSRGWith {C : Set (Fin 60)} (hC : IsA4Subsystem C) :
    let _ : Fintype C := C.toFinite.fintype
    (h4Graph.induce C).IsSRGWith 10 6 3 4 := by
  intro _
  obtain ⟨φ⟩ := isA4Subsystem_induce_iso_johnsonGraph hC
  exact (φ.isSRGWith_iff (v := 10) (k := 6) (l := 3) (μ := 4)).mpr
    johnsonGraph_fin_five_two_isSRGWith

end A4Definitions

/-! ### 2. Orthogonal Neighborhood Triangles and Explicit $A_4$-Subsystems through $L_0$ -/

section N0TrianglesAndC0

/-- The `15` lines in $\mathcal{N}_0(L_0)$ orthogonal to line `0` (`L_0 = ⟨(1, 0, 0, 0)⟩`). -/
@[expose] def n0Set : Finset (Fin 60) :=
  Finset.univ.filter fun j : Fin 60 ↦ stratum 0 j = .sZero

/-- Exact list of the `15` indices in `n0Set`. -/
@[expose] def n0List : List (Fin 60) :=
  [1, 2, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]

/-- Cardinality `n0Set.card = 15`. -/
theorem n0Set_card : n0Set.card = 15 :=
  stratumCount_eq 0 .sZero

private lemma n0List_mem_iff (x : Fin 60) : x ∈ n0List ↔ x ∈ n0Set := by
  revert x
  decide

/-- The `10` edge-disjoint triangles $Q_1, \dots, Q_{10}$ in $\Gamma[\mathcal{N}_0(L_0)]$
(`\eqref{eq:H4-N0-triangles}`). -/
@[expose] def n0Triangles : Fin 10 → Finset (Fin 60)
  | 0 => {1, 12, 15}
  | 1 => {1, 13, 14}
  | 2 => {2, 16, 19}
  | 3 => {2, 17, 18}
  | 4 => {3, 20, 23}
  | 5 => {3, 21, 22}
  | 6 => {12, 17, 23}
  | 7 => {13, 19, 20}
  | 8 => {15, 16, 21}
  | 9 => {14, 18, 22}

/-- Injectivity of `n0Triangles : Fin 10 → Finset (Fin 60)`. -/
theorem n0Triangles_injective : Function.Injective n0Triangles := by
  decide

/-- Every `n0Triangles k` has cardinality `3`. -/
theorem n0Triangles_card (k : Fin 10) : (n0Triangles k).card = 3 := by
  revert k
  decide

/-- Every `n0Triangles k` is contained in `n0Set`. -/
theorem n0Triangles_subset_n0Set (k : Fin 10) : n0Triangles k ⊆ n0Set := by
  revert k
  decide

/-- Every `n0Triangles k` forms a triangle (`h4Graph.IsClique`). -/
theorem n0Triangles_isClique (k : Fin 10) :
    h4Graph.IsClique (n0Triangles k : Set (Fin 60)) := by
  have hc : ∀ k : Fin 10, ∀ a ∈ n0Triangles k, ∀ b ∈ n0Triangles k,
      a ≠ b → stratum a b = .sHalf := by
    decide
  intro a ha b hb hab
  rw [h4Graph_def]
  exact hc k a ha b hb hab

private lemma n0_triangle_through_one :
    ∀ a ∈ n0List, ∀ b ∈ n0List,
      stratum 1 a = .sHalf → stratum 1 b = .sHalf → stratum a b = .sHalf →
        ({1, a, b} : Finset (Fin 60)) = n0Triangles 0 ∨
          ({1, a, b} : Finset (Fin 60)) = n0Triangles 1 := by
  decide

private lemma h3Gen_perm_n0Triangles :
    ∀ (g : H3Gen) (k : Fin 10),
      ∃ k' : Fin 10, (n0Triangles k).image g.permFun = n0Triangles k' := by
  decide

private lemma evalH3Perm_n0Triangles (w : List H3Gen) (k : Fin 10) :
    ∃ k' : Fin 10, (n0Triangles k).image (evalH3Perm w) = n0Triangles k' := by
  induction w generalizing k with
  | nil => exact ⟨k, Finset.image_id⟩
  | cons g gs ih =>
    obtain ⟨k₁, hk₁⟩ := h3Gen_perm_n0Triangles g k
    obtain ⟨k₂, hk₂⟩ := ih k₁
    refine ⟨k₂, ?_⟩
    have hcomp : ∀ x : Fin 60, evalH3Perm (g :: gs) x = evalH3Perm gs (g.permFun x) :=
      fun _ ↦ rfl
    rw [← hk₂, ← hk₁]
    ext y
    simp [hcomp]

/-- Every `3`-clique `Q ⊆ n0Set` in `h4Graph` is one of the `10` triangles `n0Triangles k`. -/
theorem exists_n0Triangle_of_isClique_n0Set {Q : Finset (Fin 60)} (hQ3 : Q.card = 3)
    (hQn0 : Q ⊆ n0Set) (hQcl : h4Graph.IsClique (Q : Set (Fin 60))) :
    ∃ k : Fin 10, Q = n0Triangles k := by
  obtain ⟨x, hxQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  have hx0 : stratum 0 x = .sZero := (Finset.mem_filter.mp (hQn0 hxQ)).2
  let w := h3WordList[x.1]'(by exact x.2)
  let g := evalH3Word w
  have hg0 : g.perm 0 = 0 := by rw [evalH3Word_perm]; exact evalH3Perm_fix_zero w
  have hg1 : g.perm 1 = x := by
    rw [evalH3Word_perm]
    have hrep := evalH3Perm_h3WordList x
    rwa [hx0] at hrep
  let Q' : Finset (Fin 60) := Q.image g.symm.perm
  have h1Q' : 1 ∈ Q' := by
    refine Finset.mem_image.mpr ⟨x, hxQ, ?_⟩
    rw [H4Symm.symm_perm, ← hg1, g.perm.symm_apply_apply]
  have hQ'3 : Q'.card = 3 := Finset.card_image_of_injective Q g.symm.perm.injective |>.trans hQ3
  have hQ'n0 : Q' ⊆ n0Set := by
    intro y hy
    obtain ⟨z, hzQ, rfl⟩ := Finset.mem_image.mp hy
    have hz0 : stratum 0 z = .sZero := (Finset.mem_filter.mp (hQn0 hzQ)).2
    simp only [n0Set, Finset.mem_filter, Finset.mem_univ, true_and, H4Symm.symm_perm]
    calc stratum 0 (g.perm.symm z)
        = stratum (g.perm 0) (g.perm (g.perm.symm z)) := (g.stratum_perm 0 (g.perm.symm z)).symm
      _ = stratum 0 z := by rw [hg0, g.perm.apply_symm_apply]
      _ = .sZero := hz0
  have hQ'cl : h4Graph.IsClique (Q' : Set (Fin 60)) := by
    intro u hu v hv huv
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
    have hne : u₀ ≠ v₀ := fun heq ↦ huv (congrArg g.symm.perm heq)
    exact (g.symm.h4Graph_adj_perm u₀ v₀).mpr (hQcl hu₀ hv₀ hne)
  have hcard_erase : (Q'.erase 1).card = 2 := by
    rw [Finset.card_erase_of_mem h1Q', hQ'3]
  obtain ⟨a, b, hab, hQ'er⟩ := Finset.card_eq_two.mp hcard_erase
  have haQ' : a ∈ Q' := Finset.mem_of_mem_erase (by rw [hQ'er]; simp)
  have hbQ' : b ∈ Q' := Finset.mem_of_mem_erase (by rw [hQ'er]; simp)
  have ha1 : a ≠ 1 := by
    have : a ∈ Q'.erase 1 := by rw [hQ'er]; simp
    exact (Finset.mem_erase.mp this).1
  have hb1 : b ≠ 1 := by
    have : b ∈ Q'.erase 1 := by rw [hQ'er]; simp
    exact (Finset.mem_erase.mp this).1
  have hQ'eq : Q' = {1, a, b} := by
    rw [← Finset.insert_erase h1Q', hQ'er]
  have h1a : stratum 1 a = .sHalf := by
    rw [← h4Graph_def]; exact hQ'cl h1Q' haQ' ha1.symm
  have h1b : stratum 1 b = .sHalf := by
    rw [← h4Graph_def]; exact hQ'cl h1Q' hbQ' hb1.symm
  have hab_adj : stratum a b = .sHalf := by
    rw [← h4Graph_def]; exact hQ'cl haQ' hbQ' hab
  have h01 : Q' = n0Triangles 0 ∨ Q' = n0Triangles 1 := by
    rw [hQ'eq]
    exact n0_triangle_through_one a ((n0List_mem_iff a).mpr (hQ'n0 haQ'))
      b ((n0List_mem_iff b).mpr (hQ'n0 hbQ')) h1a h1b hab_adj
  have hQimg : Q = Q'.image g.perm := by
    ext z
    simp only [Q', Finset.mem_image, H4Symm.symm_perm]
    exact ⟨fun hz ↦ ⟨g.perm.symm z, ⟨z, hz, rfl⟩, g.perm.apply_symm_apply z⟩,
      by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; rwa [g.perm.apply_symm_apply]⟩
  have hQimg_perm : Q = Q'.image (evalH3Perm w) := by
    rw [hQimg]
    refine Finset.image_congr fun y _ ↦ evalH3Word_perm w y
  rcases h01 with h0 | h1
  · rw [h0] at hQimg_perm
    obtain ⟨k', hk'⟩ := evalH3Perm_n0Triangles w 0
    exact ⟨k', hQimg_perm.trans hk'⟩
  · rw [h1] at hQimg_perm
    obtain ⟨k', hk'⟩ := evalH3Perm_n0Triangles w 1
    exact ⟨k', hQimg_perm.trans hk'⟩

/-- The extension neighborhood $R(Q) = \{u \sim L_0 : |N_\Gamma(u) \cap Q| = 2\}$ for a triangle
`Q ⊆ Fin 60`. -/
@[expose] def rExt (Q : Finset (Fin 60)) : Finset (Fin 60) :=
  Finset.univ.filter fun u : Fin 60 ↦
    stratum 0 u = .sHalf ∧ (Q.filter fun w ↦ stratum u w = .sHalf).card = 2

/-- Membership characterization for `rExt Q`. -/
theorem mem_rExt_iff {Q : Finset (Fin 60)} {u : Fin 60} :
    u ∈ rExt Q ↔ h4Graph.Adj 0 u ∧ (Q.filter fun w ↦ h4Graph.Adj u w).card = 2 := by
  simp [rExt, h4Graph_def]

/-- Equivariance of `rExt` under `H4Symm` fixing `0`. -/
theorem rExt_image_perm (g : H4Symm) (hg0 : g.perm 0 = 0) (Q : Finset (Fin 60)) :
    (rExt Q).image g.perm = rExt (Q.image g.perm) := by
  ext v
  simp only [Finset.mem_image, mem_rExt_iff]
  constructor
  · rintro ⟨u, ⟨hu0, huc⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have h := (g.h4Graph_adj_perm 0 u).mpr hu0
      rwa [hg0] at h
    · rw [← huc]
      refine Finset.card_bij (fun w _ ↦ g.perm.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_image] at hw ⊢
        rcases hw with ⟨⟨w₀, hw₀, rfl⟩, hadj⟩
        rw [g.perm.symm_apply_apply]
        exact ⟨hw₀, (g.h4Graph_adj_perm u w₀).mp hadj⟩
      · intro a _ b _ h; exact g.perm.symm.injective h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_image] at hw ⊢
        exact ⟨g.perm w, ⟨⟨w, hw.1, rfl⟩, (g.h4Graph_adj_perm u w).mpr hw.2⟩,
          g.perm.symm_apply_apply w⟩
  · rintro ⟨hv0, hvc⟩
    refine ⟨g.perm.symm v, ⟨?_, ?_⟩, g.perm.apply_symm_apply v⟩
    · have h := (g.h4Graph_adj_perm 0 (g.perm.symm v)).mp
        (by rwa [hg0, g.perm.apply_symm_apply])
      exact h
    · rw [← hvc]
      refine Finset.card_bij (fun w _ ↦ g.perm w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_image] at hw ⊢
        refine ⟨⟨w, hw.1, rfl⟩, ?_⟩
        have h := (g.h4Graph_adj_perm (g.perm.symm v) w).mpr hw.2
        rwa [g.perm.apply_symm_apply] at h
      · intro a _ b _ h; exact g.perm.injective h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_image] at hw ⊢
        rcases hw with ⟨⟨w₀, hw₀, rfl⟩, hadj⟩
        refine ⟨w₀, ⟨hw₀, ?_⟩, rfl⟩
        have h := (g.h4Graph_adj_perm (g.perm.symm v) w₀).mp
          (by rwa [g.perm.apply_symm_apply])
        exact h

/-- Explicit `10`-line extension $C(Q_k) = \{0\} \cup Q_k \cup R(Q_k)$ containing `0`. -/
@[expose] def c0Ext (k : Fin 10) : Finset (Fin 60) :=
  insert 0 (n0Triangles k ∪ rExt (n0Triangles k))

/-- Extension neighbor-count distribution `(2, 12, 6, 0)` from `\eqref{eq:H4-extension-count}`. -/
theorem rExt_extension_counts (k : Fin 10) :
    let cnt (r : ℕ) := (Finset.univ.filter fun u : Fin 60 ↦
      stratum 0 u = .sHalf ∧ (n0Triangles k |>.filter fun w ↦ stratum u w = .sHalf).card = r).card
    cnt 0 = 2 ∧ cnt 1 = 12 ∧ cnt 2 = 6 ∧ cnt 3 = 0 := by
  revert k
  decide

/-- Exact cardinality `(c0Ext k).card = 10` for all `k : Fin 10`. -/
theorem c0Ext_card (k : Fin 10) : (c0Ext k).card = 10 := by
  revert k
  decide

/-- Intersecting `c0Ext k` with `n0Set` recovers `n0Triangles k`. -/
theorem c0Ext_inter_n0Set (k : Fin 10) : c0Ext k ∩ n0Set = n0Triangles k := by
  revert k
  decide

/-- Injectivity of `c0Ext : Fin 10 → Finset (Fin 60)`. -/
theorem c0Ext_injective : Function.Injective c0Ext := by
  intro k₁ k₂ h
  have hinter : c0Ext k₁ ∩ n0Set = c0Ext k₂ ∩ n0Set := by rw [h]
  rw [c0Ext_inter_n0Set, c0Ext_inter_n0Set] at hinter
  exact n0Triangles_injective hinter

/-- `c0Ext 0` vertices for constructing the explicit $A_4$ simple-root isometry. -/
@[expose] def c1VertZ : Fin 5 → Fin 4 → ZPhi
  | 0 => 0
  | 1 => lineRepZ 0
  | 2 => lineRepZ 0 - lineRepZ 5
  | 3 => lineRepZ 0 - lineRepZ 5 + lineRepZ 1
  | 4 => lineRepZ 0 - lineRepZ 5 + lineRepZ 1 - lineRepZ 15

private lemma dotZPhi_c1VertZ (a b : Fin 5) :
    dotZPhi (c1VertZ a) (c1VertZ b) =
      if a = 0 ∨ b = 0 then 0 else if a = b then 4 else 2 := by
  revert a b
  decide

private lemma c1VertZ_sub_mem (a b : Fin 5) (hab : a ≠ b) :
    ∃ (i : Fin 60) (s : Bool), i ∈ c0Ext 0 ∧
      c1VertZ b - c1VertZ a = if s then lineRepZ i else -lineRepZ i := by
  have hc : ∀ a b : Fin 5, a ≠ b →
      ∃ p : Fin 60 × Bool, p.1 ∈ c0Ext 0 ∧
        c1VertZ b - c1VertZ a = if p.2 then lineRepZ p.1 else -lineRepZ p.1 := by
    have hall : ∀ a b : Fin 5, a ≠ b →
        let idx := ((findLineZ (c1VertZ b - c1VertZ a)).map Prod.fst).getD 0
        let sgn := ((findLineZ (c1VertZ b - c1VertZ a)).map Prod.snd).getD true
        idx ∈ c0Ext 0 ∧ c1VertZ b - c1VertZ a = if sgn then lineRepZ idx else -lineRepZ idx := by
      decide
    intro a b hab
    exact ⟨(_, _), hall a b hab⟩
  obtain ⟨⟨i, s⟩, hi, heq⟩ := hc a b hab
  exact ⟨i, s, hi, heq⟩

private lemma inner_c1VertZ (a b : Fin 5) :
    ⟪zphiVecToHalfSpace (c1VertZ a), zphiVecToHalfSpace (c1VertZ b)⟫_ℝ =
      (if a = 0 ∨ b = 0 then 0 else if a = b then 1 else 1 / 2) := by
  rw [inner_zphiVecToHalfSpace, dotZPhi_c1VertZ a b]
  split_ifs
  · simp
  · rw [show zphiToReal (4 : ZPhi) = 4 from map_ofNat zphiToReal 4]; norm_num
  · rw [show zphiToReal (2 : ZPhi) = 2 from map_ofNat zphiToReal 2]; norm_num

private lemma inner_c1VertZ_sub {i j k l : Fin 5} :
    ⟪zphiVecToHalfSpace (c1VertZ j - c1VertZ i),
        zphiVecToHalfSpace (c1VertZ l - c1VertZ k)⟫_ℝ =
      ⟪rootVecA i j, rootVecA k l⟫_ℝ := by
  rw [zphiVecToHalfSpace_sub, zphiVecToHalfSpace_sub, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_c1VertZ, inner_c1VertZ, inner_c1VertZ, inner_c1VertZ, inner_rootVecA]
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
    by_cases hk0 : k = 0 <;> by_cases hl0 : l = 0 <;>
    by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;>
    by_cases hij : i = j <;> by_cases hkl : k = l <;>
    simp_all <;> norm_num

/-- `c0Ext 0` is an $A_4$-subsystem via the explicit simple-root embedding of `rootConfigA 5`. -/
theorem isA4Subsystem_c0Ext_zero : IsA4Subsystem (c0Ext 0 : Set (Fin 60)) := by
  classical
  refine ⟨by rw [Set.ncard_coe_finset, c0Ext_card], ?_⟩
  have hpair (u : ↥(rootConfigA 5)) :
      ∃ p : Fin 5 × Fin 5, p.1 ≠ p.2 ∧ rootVecA p.1 p.2 = u.1 := by
    obtain ⟨i, j, hij, h⟩ := mem_rootConfigA.mp u.2
    exact ⟨(i, j), hij, h⟩
  let toFunVal (u : ↥(rootConfigA 5)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    let p := (hpair u).choose
    ⟨zphiVecToHalfSpace (c1VertZ p.2 - c1VertZ p.1), by
      rw [mem_sphere_zero_iff_norm]
      have hp := (hpair u).choose_spec
      have hsq : ‖zphiVecToHalfSpace (c1VertZ p.2 - c1VertZ p.1)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_c1VertZ_sub, real_inner_self_eq_norm_sq,
          norm_rootVecA hp.1, one_pow]
      nlinarith [norm_nonneg (zphiVecToHalfSpace (c1VertZ p.2 - c1VertZ p.1))]⟩
  have toFunVal_eq (u : ↥(rootConfigA 5)) (i j : Fin 5) (hij : i ≠ j)
      (h : rootVecA i j = u.1) :
      (toFunVal u : EuclideanSpace ℝ (Fin 4)) = zphiVecToHalfSpace (c1VertZ j - c1VertZ i) := by
    have hp := (hpair u).choose_spec
    have heq := (rootVecA_eq_rootVecA_iff hp.1 hij).mp (hp.2.trans h.symm)
    change zphiVecToHalfSpace (c1VertZ (hpair u).choose.2 - c1VertZ (hpair u).choose.1) = _
    rw [heq.1, heq.2]
  let toFun (u : ↥(rootConfigA 5)) : ↥(rootsOfLines (c0Ext 0 : Set (Fin 60))) :=
    ⟨toFunVal u, by
      have hp := (hpair u).choose_spec
      obtain ⟨idx, s, hidx, heq⟩ := c1VertZ_sub_mem _ _ hp.1
      refine mem_rootsOfLines.mpr ⟨idx, hidx, ?_⟩
      cases s
      · right; apply Subtype.ext
        simp only [coe_neg_sphere, coe_lineVec, toFunVal, heq, Bool.false_eq_true, ↓reduceIte,
          zphiVecToHalfSpace_neg]
      · left; apply Subtype.ext
        simp only [coe_lineVec, toFunVal, heq, ↓reduceIte]⟩
  have hisom : Isometry toFun := Isometry.of_dist_eq fun u v ↦ by
    obtain ⟨iu, ju, hiu, hu⟩ := mem_rootConfigA.mp u.2
    obtain ⟨iv, jv, hiv, hv⟩ := mem_rootConfigA.mp v.2
    change dist (toFunVal u : EuclideanSpace ℝ (Fin 4)) (toFunVal v : EuclideanSpace ℝ (Fin 4)) =
      dist u.1 v.1
    rw [toFunVal_eq u iu ju hiu hu, toFunVal_eq v iv jv hiv hv, ← hu, ← hv, dist_eq_norm,
      dist_eq_norm]
    have hsq : ‖zphiVecToHalfSpace (c1VertZ ju - c1VertZ iu) -
          zphiVecToHalfSpace (c1VertZ jv - c1VertZ iv)‖ ^ 2 =
        ‖rootVecA iu ju - rootVecA iv jv‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_c1VertZ_sub, inner_c1VertZ_sub, inner_c1VertZ_sub]
    nlinarith [norm_nonneg (zphiVecToHalfSpace (c1VertZ ju - c1VertZ iu) -
        zphiVecToHalfSpace (c1VertZ jv - c1VertZ iv)),
      norm_nonneg (rootVecA iu ju - rootVecA iv jv)]
  let _ : Fintype ↥(rootConfigA 5) := (finite_rootConfigA 5).fintype
  let _ : Fintype ↥(rootsOfLines (c0Ext 0 : Set (Fin 60))) :=
    (finite_rootsOfLines _).fintype
  have hcard :
      Fintype.card ↥(rootConfigA 5) = Fintype.card ↥(rootsOfLines (c0Ext 0 : Set (Fin 60))) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, ncard_rootConfigA, ncard_rootsOfLines_finset, c0Ext_card]
  have hbij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hisom.injective, hcard⟩
  let iso : ↥(rootConfigA 5) ≃ᵢ ↥(rootsOfLines (c0Ext 0 : Set (Fin 60))) :=
    { toEquiv := Equiv.ofBijective toFun hbij
      isometry_toFun := hisom }
  exact ⟨iso.symm⟩

private def h3TriangleWord : Fin 10 → List H3Gen
  | 0 => []
  | 1 => [.flip2]
  | 2 => [.alt1]
  | 3 => [.alt1, .flip1]
  | 4 => [.alt2]
  | 5 => [.alt2, .flip1]
  | 6 => [.alt1, .r3, .alt1]
  | 7 => [.alt1, .r3]
  | 8 => [.flip2, .r3]
  | 9 => [.alt1, .r3, .flip1]

private lemma evalH3Perm_h3TriangleWord :
    ∀ k : Fin 10, (n0Triangles 0).image (evalH3Perm (h3TriangleWord k)) = n0Triangles k := by
  decide

/-- Every `c0Ext k` (`k : Fin 10`) is an $A_4$-subsystem. -/
theorem isA4Subsystem_c0Ext (k : Fin 10) : IsA4Subsystem (c0Ext k : Set (Fin 60)) := by
  let w := h3TriangleWord k
  let g := evalH3Word w
  have hg0 : g.perm 0 = 0 := by rw [evalH3Word_perm]; exact evalH3Perm_fix_zero w
  have htri : (n0Triangles 0).image g.perm = n0Triangles k := by
    rw [← evalH3Perm_h3TriangleWord k]
    exact Finset.image_congr fun y _ ↦ evalH3Word_perm w y
  have heq : (c0Ext 0).image g.perm = c0Ext k := by
    simp only [c0Ext, Finset.image_insert, Finset.image_union, hg0, htri,
      rExt_image_perm g hg0]
  have hperm := (isA4Subsystem_perm_iff g (c0Ext 0 : Set (Fin 60))).mpr isA4Subsystem_c0Ext_zero
  rwa [← Finset.coe_image, heq] at hperm

end N0TrianglesAndC0

/-! ### 3. Full Family Classification, Pair Incidences, and $B B^\top$ Identity -/

section IncidencesAndMatrix

private lemma johnsonGraph_disjoint_three_clique (a : {s : Finset (Fin 5) // s.card = 2}) :
    let Q := Finset.univ.filter fun b : {s : Finset (Fin 5) // s.card = 2} ↦
      b ≠ a ∧ ¬ (johnsonGraph (Fin 5) 2).Adj a b
    Q.card = 3 ∧
      (∀ b ∈ Q, ∀ c ∈ Q, b ≠ c → (johnsonGraph (Fin 5) 2).Adj b c) ∧
      ∀ u : {s : Finset (Fin 5) // s.card = 2}, (johnsonGraph (Fin 5) 2).Adj a u →
        (Q.filter fun w ↦ (johnsonGraph (Fin 5) 2).Adj u w).card = 2 := by
  revert a
  decide

/-- Converse classification through line `0`: every $A_4$-subsystem containing `0` equals `c0Ext k`
for a unique `k : Fin 10`. -/
theorem eq_c0Ext_of_isA4Subsystem_zero {C : Set (Fin 60)} (hC : IsA4Subsystem C) (h0 : 0 ∈ C) :
    ∃! k : Fin 10, C = (c0Ext k : Set (Fin 60)) := by
  classical
  obtain ⟨φ⟩ := isA4Subsystem_induce_iso_johnsonGraph hC
  let C_fin : Finset (Fin 60) := C.toFinite.toFinset
  have hC_fin : (C_fin : Set (Fin 60)) = C := C.toFinite.coe_toFinset
  have hC_card : C_fin.card = 10 := by rw [← Set.ncard_coe_finset, hC_fin]; exact hC.1
  let a₀ : {s : Finset (Fin 5) // s.card = 2} := φ ⟨0, h0⟩
  let QJ := Finset.univ.filter fun b : {s : Finset (Fin 5) // s.card = 2} ↦
    b ≠ a₀ ∧ ¬ (johnsonGraph (Fin 5) 2).Adj a₀ b
  obtain ⟨hQJ_card, hQJ_cl, hQJ_ext⟩ := johnsonGraph_disjoint_three_clique a₀
  let Q : Finset (Fin 60) := QJ.image fun b ↦ (φ.symm b).1
  have hinj_sub : Function.Injective (fun b ↦ (φ.symm b).1) :=
    fun _ _ h ↦ φ.symm.injective (Subtype.ext h)
  have hQ_card : Q.card = 3 := (Finset.card_image_of_injective QJ hinj_sub).trans hQJ_card
  have hQ_sub_C : ∀ q ∈ Q, q ∈ C := by
    intro q hq
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hq
    exact (φ.symm b).2
  have hQ_sub_n0 : Q ⊆ n0Set := by
    intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    have hb_spec := (Finset.mem_filter.mp hb).2
    have hne : (φ.symm b).1 ≠ 0 := fun h0eq ↦ by
      have hsub : φ.symm b = ⟨0, h0⟩ := Subtype.ext h0eq
      have hb_eq : b = a₀ := by
        calc b = φ (φ.symm b) := (φ.apply_symm_apply b).symm
          _ = φ ⟨0, h0⟩ := congrArg φ hsub
          _ = a₀ := rfl
      exact hb_spec.1 hb_eq
    have hnadj : ¬ h4Graph.Adj 0 (φ.symm b).1 := by
      intro hadj
      have hadj' : (h4Graph.induce C).Adj ⟨0, h0⟩ (φ.symm b) := hadj
      rw [← φ.map_rel_iff, φ.apply_symm_apply] at hadj'
      exact hb_spec.2 hadj'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isA4Subsystem_stratum_sZero_of_not_adj hC h0 (φ.symm b).2 hne.symm hnadj⟩
  have hQ_cl : h4Graph.IsClique (Q : Set (Fin 60)) := by
    intro u hu v hv huv
    obtain ⟨bu, hbu, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨bv, hbv, rfl⟩ := Finset.mem_image.mp hv
    have hb_ne : bu ≠ bv := fun heq ↦ huv (by subst heq; rfl)
    have hadj_j : (johnsonGraph (Fin 5) 2).Adj bu bv := hQJ_cl bu hbu bv hbv hb_ne
    have hadj_c : (h4Graph.induce C).Adj (φ.symm bu) (φ.symm bv) :=
      φ.symm.map_rel_iff.mpr hadj_j
    exact hadj_c
  obtain ⟨k, hkQ⟩ := exists_n0Triangle_of_isClique_n0Set hQ_card hQ_sub_n0 hQ_cl
  have hC_sub_ext : C_fin ⊆ c0Ext k := by
    intro u hu
    have huC : u ∈ C := hC_fin ▸ Finset.mem_coe.mpr hu
    by_cases hu0 : u = 0
    · subst hu0; exact Finset.mem_insert_self 0 _
    · by_cases huQ : u ∈ Q
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hkQ ▸ huQ))
      · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
        rw [← hkQ, mem_rExt_iff]
        have hu_phi_ne : φ ⟨u, huC⟩ ≠ a₀ := fun heq ↦ hu0 <| by
          have := φ.injective heq
          exact congrArg Subtype.val this
        have hadj_a0 : (johnsonGraph (Fin 5) 2).Adj a₀ (φ ⟨u, huC⟩) := by
          by_contra hnadj
          have hu_in_QJ : φ ⟨u, huC⟩ ∈ QJ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_phi_ne, hnadj⟩
          apply huQ
          refine Finset.mem_image.mpr ⟨φ ⟨u, huC⟩, hu_in_QJ, ?_⟩
          simp
        refine ⟨?_, ?_⟩
        · exact φ.map_rel_iff.mp hadj_a0
        · rw [← hQJ_ext (φ ⟨u, huC⟩) hadj_a0]
          refine Finset.card_bij
            (fun w hw ↦ φ ⟨w, hQ_sub_C w (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
          · intro w hw
            obtain ⟨hwQ, hadj⟩ := Finset.mem_filter.mp hw
            obtain ⟨b, hb, hbw⟩ := Finset.mem_image.mp hwQ
            have hsub : (⟨w, hQ_sub_C w hwQ⟩ : C) = φ.symm b := Subtype.ext hbw.symm
            have hφw : φ ⟨w, hQ_sub_C w hwQ⟩ = b := by rw [hsub, φ.apply_symm_apply]
            rw [hφw]
            refine Finset.mem_filter.mpr ⟨hb, ?_⟩
            have hadj_c : (h4Graph.induce C).Adj ⟨u, huC⟩ ⟨w, hQ_sub_C w hwQ⟩ := hadj
            rw [← φ.map_rel_iff, hφw] at hadj_c
            exact hadj_c
          · intro w₁ _ w₂ _ hweq
            exact congrArg Subtype.val (φ.injective hweq)
          · intro b hb
            obtain ⟨hbQJ, hadj_j⟩ := Finset.mem_filter.mp hb
            have hbq : (φ.symm b).1 ∈ Q := Finset.mem_image_of_mem _ hbQJ
            have hadj_uw : h4Graph.Adj u (φ.symm b).1 := by
              have hb' : (h4Graph.induce C).Adj ⟨u, huC⟩ (φ.symm b) := by
                rw [← φ.map_rel_iff, φ.apply_symm_apply]
                exact hadj_j
              exact hb'
            refine ⟨(φ.symm b).1, Finset.mem_filter.mpr ⟨hbq, hadj_uw⟩, ?_⟩
            have : (⟨(φ.symm b).1, hQ_sub_C _ hbq⟩ : C) = φ.symm b := Subtype.ext rfl
            rw [this, φ.apply_symm_apply]
  have hC_eq_ext : C_fin = c0Ext k :=
    Finset.eq_of_subset_of_card_le hC_sub_ext (by rw [hC_card, c0Ext_card])
  refine ⟨k, by rw [← hC_fin, hC_eq_ext], fun k' hk' ↦ ?_⟩
  have hfin : c0Ext k' = c0Ext k := Finset.coe_injective (by rw [← hk', ← hC_fin, hC_eq_ext])
  exact c0Ext_injective hfin

/-- Finite `Finset (Finset (Fin 60))` of all $A_4$-subsystems (`|\mathcal{C}| = 60`). -/
noncomputable def a4SubsystemsFinset : Finset (Finset (Fin 60)) :=
  by classical exact { C : Finset (Fin 60) | IsA4Subsystem (C : Set (Fin 60)) }.toFinite.toFinset

/-- Membership characterization for `a4SubsystemsFinset`. -/
@[simp]
theorem mem_a4SubsystemsFinset {C : Finset (Fin 60)} :
    C ∈ a4SubsystemsFinset ↔ IsA4Subsystem (C : Set (Fin 60)) := by
  classical
  simp [a4SubsystemsFinset]

/-- Exact characterization of `{C ∈ a4SubsystemsFinset | 0 ∈ C}` as the `10` sets `c0Ext k`. -/
theorem filter_zero_mem_a4SubsystemsFinset :
    (a4SubsystemsFinset.filter fun C ↦ (0 : Fin 60) ∈ C) = Finset.univ.image c0Ext := by
  ext C
  simp only [Finset.mem_filter, mem_a4SubsystemsFinset, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hC, h0⟩
    obtain ⟨k, hk, -⟩ := eq_c0Ext_of_isA4Subsystem_zero hC h0
    exact ⟨k, Finset.coe_injective hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨isA4Subsystem_c0Ext k, Finset.mem_insert_self 0 _⟩

/-- Number of $A_4$-subsystems containing `0` equals `10`. -/
theorem card_a4Subsystems_zero_mem :
    (a4SubsystemsFinset.filter fun C ↦ (0 : Fin 60) ∈ C).card = 10 := by
  rw [filter_zero_mem_a4SubsystemsFinset, Finset.card_image_of_injective _ c0Ext_injective,
    Finset.card_fin]

/-- For every line `i : Fin 60`, the number of $A_4$-subsystems containing `i` equals `10`
(`\label{lem:app-H4-A4-incidences}(ii)`, `\label{lem:H4-line-incidence}(i)`). -/
theorem card_a4Subsystems_mem_eq_ten (i : Fin 60) :
    (a4SubsystemsFinset.filter fun C ↦ i ∈ C).card = 10 := by
  obtain ⟨g, hg⟩ := exists_h4Symm_apply_zero i
  rw [← card_a4Subsystems_zero_mem]
  refine Finset.card_bij (fun C _ ↦ C.image g.perm.symm) ?_ ?_ ?_
  · intro C hC
    simp only [Finset.mem_filter, mem_a4SubsystemsFinset] at hC ⊢
    refine ⟨?_, Finset.mem_image.mpr ⟨i, hC.2, by rw [← hg, g.perm.symm_apply_apply]⟩⟩
    have hp := (isA4Subsystem_perm_iff g.symm (C : Set (Fin 60))).mpr hC.1
    simpa [H4Symm.symm_perm, Finset.coe_image] using hp
  · intro C₁ _ C₂ _ heq
    exact Finset.image_injective g.perm.symm.injective heq
  · intro C hC
    simp only [Finset.mem_filter, mem_a4SubsystemsFinset] at hC
    refine ⟨C.image g.perm, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_a4SubsystemsFinset]
      refine ⟨?_, Finset.mem_image.mpr ⟨0, hC.2, hg⟩⟩
      have hp := (isA4Subsystem_perm_iff g (C : Set (Fin 60))).mpr hC.1
      simpa [Finset.coe_image] using hp
    · ext x
      simp

/-- Every `C ∈ a4SubsystemsFinset` has cardinality `10`. -/
theorem card_eq_ten_of_mem_a4SubsystemsFinset {C : Finset (Fin 60)}
    (hC : C ∈ a4SubsystemsFinset) : C.card = 10 := by
  rw [mem_a4SubsystemsFinset] at hC
  simpa [Set.ncard_coe_finset] using hC.1

/-- Total number of $A_4$-subsystems equals `60` (`\label{lem:app-H4-A4-incidences}(i)`,
`\label{lem:H4-line-incidence}(i)`). -/
theorem a4SubsystemsFinset_card : a4SubsystemsFinset.card = 60 := by
  have hdc :
      ∑ C ∈ a4SubsystemsFinset, C.card =
        ∑ i : Fin 60, (a4SubsystemsFinset.filter fun C ↦ i ∈ C).card := by
    calc ∑ C ∈ a4SubsystemsFinset, C.card
        = ∑ C ∈ a4SubsystemsFinset, ∑ i : Fin 60, if i ∈ C then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
      _ = ∑ i : Fin 60, ∑ C ∈ a4SubsystemsFinset, if i ∈ C then (1 : ℕ) else 0 :=
          Finset.sum_comm
      _ = ∑ i : Fin 60, (a4SubsystemsFinset.filter fun C ↦ i ∈ C).card := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have lhs : ∑ C ∈ a4SubsystemsFinset, C.card = 10 * a4SubsystemsFinset.card := by
    rw [Finset.sum_congr rfl fun C hC ↦ card_eq_ten_of_mem_a4SubsystemsFinset hC,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have rhs : ∑ i : Fin 60, (a4SubsystemsFinset.filter fun C ↦ i ∈ C).card = 60 * 10 := by
    rw [Finset.sum_congr rfl fun i _ ↦ card_a4Subsystems_mem_eq_ten i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Set-cardinality form: `a4Subsystems.ncard = 60`. -/
@[simp]
theorem ncard_a4Subsystems : a4Subsystems.ncard = 60 := by
  classical
  have himg :
      ((↑) : Finset (Fin 60) → Set (Fin 60)) ''
          (a4SubsystemsFinset : Set (Finset (Fin 60))) =
        a4Subsystems := by
    ext C
    simp only [Set.mem_image, Finset.mem_coe, mem_a4SubsystemsFinset, mem_a4Subsystems]
    constructor
    · rintro ⟨F, hF, rfl⟩; exact hF
    · intro hC
      refine ⟨C.toFinite.toFinset, ?_, C.toFinite.coe_toFinset⟩
      rwa [C.toFinite.coe_toFinset]
  rw [← himg, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
    a4SubsystemsFinset_card]

/-- Line-family cardinality: `a4LineSubsystems.ncard = 60` (`|\mathcal{C}| = 60`). -/
@[simp]
theorem ncard_a4LineSubsystems : a4LineSubsystems.ncard = 60 := by
  have himg : (fun C : Set (Fin 60) ↦ h4LineEquiv '' C) '' a4Subsystems = a4LineSubsystems := by
    ext S
    simp only [Set.mem_image, mem_a4Subsystems, mem_a4LineSubsystems]
    constructor
    · rintro ⟨C, hC, rfl⟩; exact (isA4LineSubsystem_image_h4LineEquiv_iff C).mpr hC
    · intro hS
      refine ⟨h4LineEquiv ⁻¹' S, (isA4LineSubsystem_iff_preimage S).mp hS,
        Set.image_preimage_eq S h4LineEquiv.surjective⟩
  rw [← himg, Set.ncard_image_of_injective _ (Set.image_injective.mpr h4LineEquiv.injective),
    ncard_a4Subsystems]

/-- Every line `L : h4Lines` belongs to exact `10` $A_4$-subsystems
(`\label{lem:H4-line-incidence}(i)`). -/
theorem ncard_a4LineSubsystems_mem_eq_ten (L : h4Lines) :
    { S ∈ a4LineSubsystems | L ∈ S }.ncard = 10 := by
  classical
  let i := h4LineEquiv.symm L
  have himg :
      (fun C : Finset (Fin 60) ↦ h4LineEquiv '' (C : Set (Fin 60))) ''
          ((a4SubsystemsFinset.filter fun C ↦ i ∈ C) : Set (Finset (Fin 60))) =
        { S ∈ a4LineSubsystems | L ∈ S } := by
    ext S
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, mem_a4SubsystemsFinset,
      Set.mem_ofPred, mem_a4LineSubsystems]
    constructor
    · rintro ⟨C, ⟨hC, hiC⟩, rfl⟩
      exact ⟨(isA4LineSubsystem_image_h4LineEquiv_iff (C : Set (Fin 60))).mpr hC,
        ⟨i, hiC, h4LineEquiv.apply_symm_apply L⟩⟩
    · rintro ⟨hS, hLS⟩
      let C := (h4LineEquiv ⁻¹' S).toFinite.toFinset
      have hC_set : (C : Set (Fin 60)) = h4LineEquiv ⁻¹' S :=
        (h4LineEquiv ⁻¹' S).toFinite.coe_toFinset
      refine ⟨C, ⟨?_, ?_⟩, ?_⟩
      · rw [hC_set]; exact (isA4LineSubsystem_iff_preimage S).mp hS
      · rw [← Finset.mem_coe, hC_set, Set.mem_preimage, h4LineEquiv.apply_symm_apply L]
        exact hLS
      · rw [hC_set]; exact Set.image_preimage_eq S h4LineEquiv.surjective
  have hinj : Function.Injective (fun C : Finset (Fin 60) ↦ h4LineEquiv '' (C : Set (Fin 60))) :=
    (Set.image_injective.mpr h4LineEquiv.injective).comp Finset.coe_injective
  rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
    card_a4Subsystems_mem_eq_ten i]

/-- Pair-incidence values `(10, 3, 2, 0, 0)` from `\eqref{eq:app-H4-A4-pair-table}`. -/
@[expose] def a4PairCount : H4Stratum → ℕ
  | .s1 => 10
  | .sHalf => 3
  | .sZero => 2
  | .sPhiInvHalf => 0
  | .sPhiHalf => 0

private lemma a4PairCount_zero_stratumRep (s : H4Stratum) :
    (Finset.univ.filter fun k : Fin 10 ↦ stratumRep s ∈ c0Ext k).card = a4PairCount s := by
  cases s <;> decide

/-- **Pair-incidence table (`\label{lem:app-H4-A4-incidences}(iii)`)**: for any two lines
`i, j : Fin 60`, the number of $A_4$-subsystems containing both `i` and `j` equals
`a4PairCount (stratum i j)`. -/
theorem card_a4Subsystems_pair_eq (i j : Fin 60) :
    (a4SubsystemsFinset.filter fun C ↦ i ∈ C ∧ j ∈ C).card = a4PairCount (stratum i j) := by
  let r := stratumRep (stratum i j)
  have hst : stratum 0 r = stratum i j := stratum_zero_stratumRep (stratum i j)
  obtain ⟨g, hg0, hgj⟩ := exists_h4Symm_pair hst
  have hzero :
      (a4SubsystemsFinset.filter fun C ↦ (0 : Fin 60) ∈ C ∧ r ∈ C).card =
        a4PairCount (stratum i j) := by
    have heq :
        (a4SubsystemsFinset.filter fun C ↦ (0 : Fin 60) ∈ C ∧ r ∈ C) =
          (Finset.univ.filter fun k : Fin 10 ↦ r ∈ c0Ext k).image c0Ext := by
      ext C
      simp only [Finset.mem_filter, mem_a4SubsystemsFinset, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hC, h0, hs⟩
        obtain ⟨k, hk, -⟩ := eq_c0Ext_of_isA4Subsystem_zero hC h0
        have hC_eq : C = c0Ext k := Finset.coe_injective hk
        subst hC_eq
        exact ⟨k, hs, rfl⟩
      · rintro ⟨k, hs, rfl⟩
        exact ⟨isA4Subsystem_c0Ext k, Finset.mem_insert_self 0 _, hs⟩
    rw [heq, Finset.card_image_of_injective _ c0Ext_injective, a4PairCount_zero_stratumRep]
  rw [← hzero]
  refine Finset.card_bij (fun C _ ↦ C.image g.perm.symm) ?_ ?_ ?_
  · intro C hC
    obtain ⟨hCa4, hiC, hjC⟩ := Finset.mem_filter.mp hC
    have hp := (isA4Subsystem_perm_iff g.symm (C : Set (Fin 60))).mpr
      (mem_a4SubsystemsFinset.mp hCa4)
    refine Finset.mem_filter.mpr ⟨mem_a4SubsystemsFinset.mpr ?_, ?_, ?_⟩
    · simpa [H4Symm.symm_perm, Finset.coe_image] using hp
    · exact Finset.mem_image.mpr ⟨i, hiC, by
        calc g.perm.symm i = g.perm.symm (g.perm 0) := by rw [hg0]
          _ = 0 := g.perm.symm_apply_apply 0⟩
    · exact Finset.mem_image.mpr ⟨j, hjC, by
        calc g.perm.symm j = g.perm.symm (g.perm r) := by rw [hgj]
          _ = r := g.perm.symm_apply_apply r⟩
  · intro C₁ _ C₂ _ heq
    exact Finset.image_injective g.perm.symm.injective heq
  · intro C hC
    obtain ⟨hCa4, h0C, hrC⟩ := Finset.mem_filter.mp hC
    have hp := (isA4Subsystem_perm_iff g (C : Set (Fin 60))).mpr
      (mem_a4SubsystemsFinset.mp hCa4)
    refine ⟨C.image g.perm, Finset.mem_filter.mpr ⟨mem_a4SubsystemsFinset.mpr ?_, ?_, ?_⟩, ?_⟩
    · simpa [Finset.coe_image] using hp
    · exact Finset.mem_image.mpr ⟨0, h0C, hg0⟩
    · exact Finset.mem_image.mpr ⟨r, hrC, hgj⟩
    · ext x
      simp

/-- The `Fin 60 × ↥a4SubsystemsFinset` line-$A_4$-subsystem incidence matrix $B$. -/
noncomputable def a4IncidenceMatrix : Matrix (Fin 60) a4SubsystemsFinset ℝ :=
  Matrix.of fun i C ↦ if i ∈ C.1 then (1 : ℝ) else 0

/-- Entry evaluation of `a4IncidenceMatrix`. -/
@[simp]
theorem a4IncidenceMatrix_apply (i : Fin 60) (C : a4SubsystemsFinset) :
    a4IncidenceMatrix i C = if i ∈ C.1 then (1 : ℝ) else 0 := by
  rfl

/-- The `h4Lines × ↥a4LineSubsystems` line-$A_4$-subsystem incidence matrix $B$. -/
noncomputable def a4LineIncidenceMatrix : Matrix h4Lines a4LineSubsystems ℝ :=
  Matrix.of fun L S ↦ by classical exact if L ∈ S.1 then (1 : ℝ) else 0

/-- Entry evaluation of `a4LineIncidenceMatrix`. -/
@[simp]
theorem a4LineIncidenceMatrix_apply (L : h4Lines) (S : a4LineSubsystems) :
    a4LineIncidenceMatrix L S = (by classical exact if L ∈ S.1 then (1 : ℝ) else 0) := by
  rfl

/-- Every entry `(B * Bᵀ) i j` equals `a4PairCount (stratum i j)`. -/
theorem a4IncidenceMatrix_mul_transpose_apply (i j : Fin 60) :
    (a4IncidenceMatrix * a4IncidenceMatrixᵀ) i j = (a4PairCount (stratum i j) : ℝ) := by
  classical
  rw [Matrix.mul_apply]
  have hterm : ∀ C ∈ (Finset.univ : Finset a4SubsystemsFinset),
      a4IncidenceMatrix i C * a4IncidenceMatrixᵀ C j =
        if i ∈ C.1 ∧ j ∈ C.1 then (1 : ℝ) else 0 := by
    intro C _
    simp only [Matrix.transpose_apply, a4IncidenceMatrix_apply]
    by_cases hi : i ∈ C.1 <;> by_cases hj : j ∈ C.1 <;> simp [hi, hj]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← card_a4Subsystems_pair_eq i j]
  congr 1
  refine Finset.card_bij (fun (C : a4SubsystemsFinset) _ ↦ C.1) ?_ ?_ ?_
  · intro C hC
    obtain ⟨_, hi, hj⟩ := Finset.mem_filter.mp hC
    exact Finset.mem_filter.mpr ⟨C.2, hi, hj⟩
  · intro C₁ _ C₂ _ h
    exact Subtype.ext h
  · intro C hC
    obtain ⟨hCm, hi, hj⟩ := Finset.mem_filter.mp hC
    exact ⟨⟨C, hCm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩, rfl⟩

/-- **Incidence matrix identity (`\label{lem:H4-line-incidence}(iii)`)**:
`B * Bᵀ = ((1 : ℝ) / 36) • (-A^3 + 25•A^2 + 80•A)`. -/
theorem a4IncidenceMatrix_mul_transpose :
    let A : Matrix (Fin 60) (Fin 60) ℝ := h4Graph.adjMatrix ℝ
    a4IncidenceMatrix * a4IncidenceMatrixᵀ =
      ((1 : ℝ) / 36) • (-A ^ 3 + (25 : ℝ) • A ^ 2 + (80 : ℝ) • A) := by
  intro A
  ext i j
  rw [a4IncidenceMatrix_mul_transpose_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul, A,
    h4Graph_adjMatrix_pow_three_apply, h4Graph_adjMatrix_sq_apply, adjMatrix_apply, h4Graph_def]
  cases stratum i j <;> simp [a4PairCount] <;> norm_num

/-- Equivalence identifying `a4SubsystemsFinset` with `a4LineSubsystems` via `h4LineEquiv`. -/
noncomputable def a4SubsystemsEquivLineSubsystems :
    a4SubsystemsFinset ≃ a4LineSubsystems where
  toFun C := ⟨h4LineEquiv '' (C.1 : Set (Fin 60)),
    mem_a4LineSubsystems.mpr <|
      (isA4LineSubsystem_image_h4LineEquiv_iff (C.1 : Set (Fin 60))).mpr
        (mem_a4SubsystemsFinset.mp C.2)⟩
  invFun S := ⟨(h4LineEquiv ⁻¹' S.1).toFinite.toFinset, by
    rw [mem_a4SubsystemsFinset, Set.Finite.coe_toFinset]
    exact (isA4LineSubsystem_iff_preimage S.1).mp (mem_a4LineSubsystems.mp S.2)⟩
  left_inv C := by
    apply Subtype.ext
    ext i
    simp
  right_inv S := by
    apply Subtype.ext
    change h4LineEquiv '' (((h4LineEquiv ⁻¹' S.1).toFinite.toFinset : Finset (Fin 60)) :
      Set (Fin 60)) = S.1
    rw [Set.Finite.coe_toFinset]
    exact Set.image_preimage_eq S.1 h4LineEquiv.surjective

/-- Canonical `Fintype` instance on `a4LineSubsystems` transferred along
`a4SubsystemsEquivLineSubsystems`. -/
noncomputable instance instFintypeA4LineSubsystems : Fintype a4LineSubsystems :=
  Fintype.ofEquiv a4SubsystemsFinset a4SubsystemsEquivLineSubsystems

/-- **Incidence matrix identity on `h4Lines × a4LineSubsystems`
(`\label{lem:H4-line-incidence}(iii)`)**. -/
theorem a4LineIncidenceMatrix_mul_transpose :
    let A : Matrix h4Lines h4Lines ℝ := h4LineGraph.adjMatrix ℝ
    a4LineIncidenceMatrix * a4LineIncidenceMatrixᵀ =
      ((1 : ℝ) / 36) • (-A ^ 3 + (25 : ℝ) • A ^ 2 + (80 : ℝ) • A) := by
  intro A
  let φ := Matrix.reindexAlgEquiv ℝ ℝ h4GraphIsoLineGraph.toEquiv
  have hB : a4LineIncidenceMatrix =
      a4IncidenceMatrix.reindex h4GraphIsoLineGraph.toEquiv a4SubsystemsEquivLineSubsystems := by
    ext L S
    classical
    simp only [a4LineIncidenceMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      a4IncidenceMatrix_apply, h4GraphIsoLineGraph_toEquiv]
    have hmem : h4LineEquiv.symm L ∈ (a4SubsystemsEquivLineSubsystems.symm S).1 ↔ L ∈ S.1 := by
      simp [a4SubsystemsEquivLineSubsystems]
    simp [hmem]
  have hBBT : a4LineIncidenceMatrix * a4LineIncidenceMatrixᵀ =
      φ (a4IncidenceMatrix * a4IncidenceMatrixᵀ) := by
    rw [hB]
    ext L M
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact Equiv.sum_comp a4SubsystemsEquivLineSubsystems.symm fun C ↦
      a4IncidenceMatrix (h4GraphIsoLineGraph.toEquiv.symm L) C *
        a4IncidenceMatrix (h4GraphIsoLineGraph.toEquiv.symm M) C
  have hA : A = φ (h4Graph.adjMatrix ℝ) := by
    change A = (h4Graph.adjMatrix ℝ).reindex h4GraphIsoLineGraph.toEquiv
      h4GraphIsoLineGraph.toEquiv
    exact (h4GraphIsoLineGraph.reindex_adjMatrix ℝ).symm
  rw [hBBT, hA]
  have hzero := congrArg φ a4IncidenceMatrix_mul_transpose
  simpa only [map_smul, map_add, map_neg, map_pow] using hzero

end IncidencesAndMatrix

end Papers.arxiv_2607_05099
