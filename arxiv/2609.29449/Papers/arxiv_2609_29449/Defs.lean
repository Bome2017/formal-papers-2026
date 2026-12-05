module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Gehrunger, "Linear crossing families
   via dual levels", arXiv:2609.29449, https://arxiv.org/abs/2609.29449. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.CrossingFamily
public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.AvoidanceDefect
public import PaperLib.Geometry.Convex.PolyhedralCutting.PlanarBand
public import PaperLib.Geometry.Euclidean.OrderType.Defs

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Generic Position, Side Tests, and Perturbation Preparation

This module sets up joining segments, orientation-sign side tests (`lem:side-tests`), the
generic-position coordinate predicate `IsGenericallyPrepared`, and the rotation, translation, and
perturbation lemma `exists_genericallyPrepared_perturbation` (`lem:generic-position`) from
Section 3 of Tim Gehrunger's paper "Linear crossing families via dual levels"
(`arXiv:2609.29449`), proven unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_29449.joiningSegments`: unordered joining segments between `A` and `B`,
  with `_def`, `@[simp, grind =]` membership, and cardinality formulas.
* `Papers.arxiv_2609_29449.sideTest_convexHull`,
  `Papers.arxiv_2609_29449.sideTest_crossing`: line-hull and crossing characterizations via
  `stdPlaneOrientation.areaForm` (`lem:side-tests`).
* `Papers.arxiv_2609_29449.IsGenericallyPrepared`: coordinate preparation predicate requiring
  `A ⊂ {x < 0}`, `B ⊂ {x > 0}`, general position of `A ∪ B`, distinct first coordinates, and
  no two distinct spanned lines parallel.
* `Papers.arxiv_2609_29449.exists_genericallyPrepared_perturbation`: orientation-preserving rigid
  motion `T` separating `A` and `B` together with arbitrarily `ε`-close generically prepared
  perturbations `A', B'` preserving separation, orientation signs, `avoidanceDefect`, and
  `AreCrossingSegments` (`lem:generic-position`).
-/

public section

namespace Papers.arxiv_2609_29449

open EuclideanGeometry
open scoped EuclideanGeometry
open PaperLib

/-! ### 1. Joining Segments and General-Position Bridges -/

section JoiningSegments

/-- The finite set of unordered joining segments `s(a, b)` with `a ∈ A` and `b ∈ B`. -/
noncomputable def joiningSegments (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  @Finset.image _ _ (Classical.decEq _) (fun p ↦ s(p.1, p.2)) (A ×ˢ B)

/-- Definitional unfolding of `joiningSegments`. -/
theorem joiningSegments_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    joiningSegments A B =
      @Finset.image _ _ (Classical.decEq _) (fun p ↦ s(p.1, p.2)) (A ×ˢ B) := by
  rfl

/-- Membership characterization for `joiningSegments`. -/
@[simp, grind =]
theorem mem_joiningSegments_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ joiningSegments A B ↔ ∃ a ∈ A, ∃ b ∈ B, e = s(a, b) := by
  classical
  rw [joiningSegments_def]
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h.symm⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h.symm⟩⟩

/-- When `A` and `B` are disjoint, no joining segment is a diagonal pair. -/
theorem not_isDiag_of_mem_joiningSegments {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint A B) {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ joiningSegments A B) : ¬ e.IsDiag := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_joiningSegments_iff.mp he
  intro hdiag
  rw [Sym2.mk_isDiag_iff] at hdiag
  exact Finset.disjoint_left.mp hdisj ha (hdiag ▸ hb)

/-- When `A` and `B` are disjoint, `joiningSegments A B` has cardinality `A.card * B.card`. -/
theorem card_joiningSegments_of_disjoint {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint A B) : (joiningSegments A B).card = A.card * B.card := by
  rw [← Finset.card_product A B]
  refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
  · intro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    exact mem_joiningSegments_iff.mpr ⟨a, hab.1, b, hab.2, rfl⟩
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    rw [Finset.mem_product] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₂.2 (Finset.disjoint_left.mp hdisj h₁.1)
  · intro e he
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_joiningSegments_iff.mp he
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- Every endpoint of a segment in `joiningSegments A B` belongs to `A ∪ B`. -/
theorem mem_union_of_mem_joiningSegments {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ joiningSegments A B)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ e) : x ∈ A ∪ B := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_joiningSegments_iff.mp he
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact Finset.mem_union_left B ha
  · exact Finset.mem_union_right A hb

end JoiningSegments

section GeneralPositionBridges

private lemma affineIndependent_three_of_isInGeneralPositionSet
    {X : Finset (EuclideanSpace ℝ (Fin 2))} (hX : EuclideanSpace.IsInGeneralPositionSet X)
    {p q z : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ X) (hq : q ∈ X) (hz : z ∈ X)
    (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z) :
    AffineIndependent ℝ ![p, q, z] := by
  classical
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := {p, q, z}
  have hsX : s ⊆ X := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hp
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hq
      · rw [Finset.mem_singleton.mp hw]; exact hz
  have hscard : s.card ≤ 2 + 1 := Finset.card_le_three.trans (by decide)
  have haff := (EuclideanSpace.isInGeneralPositionSet_iff.mp hX) s hsX hscard
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p, q, z]
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [v]
  let emb : Fin 3 ↪ s :=
    ⟨fun i ↦ ⟨v i, by fin_cases i <;> simp [s, v]⟩,
      fun i j hij ↦ hv_inj (congrArg Subtype.val hij)⟩
  simpa [show ((↑) : s → EuclideanSpace ℝ (Fin 2)) ∘ emb = v by
    ext i k; fin_cases i <;> rfl] using haff.comp_embedding emb

/-- Any three distinct points in a general-position finite planar set are not collinear. -/
theorem not_collinear_of_isInGeneralPositionSet {X : Finset (EuclideanSpace ℝ (Fin 2))}
    (hX : EuclideanSpace.IsInGeneralPositionSet X) {p q z : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ X) (hq : q ∈ X) (hz : z ∈ X) (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z) :
    ¬ Collinear ℝ ({p, q, z} : Set (EuclideanSpace ℝ (Fin 2))) :=
  (affineIndependent_iff_not_collinear_set (k := ℝ)).mp
    (affineIndependent_three_of_isInGeneralPositionSet hX hp hq hz hpq hpz hqz)

/-- Any three distinct points in a general-position finite planar set have nonzero orientation
area form. -/
theorem areaForm_ne_zero_of_isInGeneralPositionSet {X : Finset (EuclideanSpace ℝ (Fin 2))}
    (hX : EuclideanSpace.IsInGeneralPositionSet X) {p q z : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ X) (hq : q ∈ X) (hz : z ∈ X) (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z) :
    stdPlaneOrientation.areaForm (q -ᵥ p) (z -ᵥ p) ≠ 0 :=
  (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent p q z).mpr
    (affineIndependent_three_of_isInGeneralPositionSet hX hp hq hz hpq hpz hqz)

/-- In a general-position finite planar set `X`, no third point `z ∈ X \ {p, q}` lies on the
supporting line through distinct `p, q ∈ X`. -/
theorem not_mem_affineSpan_of_isInGeneralPositionSet {X : Finset (EuclideanSpace ℝ (Fin 2))}
    (hX : EuclideanSpace.IsInGeneralPositionSet X) {p q z : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ X) (hq : q ∈ X) (hz : z ∈ X) (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z) :
    z ∉ affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hmem
  have hcol : Collinear ℝ ({p, q, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [show ({p, q, z} : Set (EuclideanSpace ℝ (Fin 2))) = insert z {p, q} by
      ext w; simp [or_comm, or_left_comm]]
    exact collinear_insert_of_mem_affineSpan_pair hmem
  exact not_collinear_of_isInGeneralPositionSet hX hp hq hz hpq hpz hqz hcol

end GeneralPositionBridges

/-! ### 2. Side Tests (`lem:side-tests`) -/

section SideTests

/-- First side test: for distinct `p, q ∈ X` in a general-position set `X` and `Y ⊆ X \ {p, q}`,
the supporting line through `p, q` meets `convexHull ℝ Y` if and only if `Y` contains points
strictly on both sides of the directed line from `p` to `q`. -/
theorem sideTest_convexHull {X : Finset (EuclideanSpace ℝ (Fin 2))}
    (hX : EuclideanSpace.IsInGeneralPositionSet X) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q)
    {Y : Finset (EuclideanSpace ℝ (Fin 2))} (hY : Y ⊆ X) (hpY : p ∉ Y) (hqY : q ∉ Y) :
    EuclideanGeometry.lineMeetsConvexHull p q Y ↔
      ∃ y₁ ∈ Y, ∃ y₂ ∈ Y,
        stdPlaneOrientation.areaForm (q -ᵥ p) (y₁ -ᵥ p) *
          stdPlaneOrientation.areaForm (q -ᵥ p) (y₂ -ᵥ p) < 0 := by
  refine EuclideanGeometry.lineMeetsConvexHull_iff_exists_opposite_sides hpq fun y hy ↦ ?_
  exact not_mem_affineSpan_of_isInGeneralPositionSet hX hp hq (hY hy) hpq
    (fun h ↦ hpY (h ▸ hy)) (fun h ↦ hqY (h ▸ hy))

/-- Second side test: two segments `(a, b)` and `(c, d)` cross in their relative interiors if and
only if the endpoints of each segment lie strictly on opposite sides of the supporting line of
the other. -/
theorem sideTest_crossing {a b c d : EuclideanSpace ℝ (Fin 2)} :
    EuclideanGeometry.AreCrossingSegments a b c d ↔
      stdPlaneOrientation.areaForm (b -ᵥ a) (c -ᵥ a) *
          stdPlaneOrientation.areaForm (b -ᵥ a) (d -ᵥ a) < 0 ∧
        stdPlaneOrientation.areaForm (d -ᵥ c) (a -ᵥ c) *
            stdPlaneOrientation.areaForm (d -ᵥ c) (b -ᵥ c) < 0 :=
  EuclideanGeometry.areCrossingSegments_iff_areaForm_mul_neg

end SideTests

/-! ### 3. Generically Prepared Configurations and Perturbation (`lem:generic-position`) -/

section GenericPreparation

/-- A pair `(A, B)` of finite planar point sets is **generically prepared** if `A` lies strictly
to the left of the vertical axis, `B` lies strictly to the right of the vertical axis, `A ∪ B` is
in general position, all first coordinates in `A ∪ B` are distinct, and no two distinct lines
spanned by pairs in `A ∪ B` are parallel. -/
structure IsGenericallyPrepared (A B : Finset (EuclideanSpace ℝ (Fin 2))) : Prop where
  /-- Every point of `A` has strictly negative first coordinate. -/
  left_neg : ∀ a ∈ A, a 0 < 0
  /-- Every point of `B` has strictly positive first coordinate. -/
  right_pos : ∀ b ∈ B, 0 < b 0
  /-- The combined set `A ∪ B` is in affine general position. -/
  generalPosition : EuclideanSpace.IsInGeneralPositionSet (A ∪ B)
  /-- All points of `A ∪ B` have pairwise distinct first coordinates. -/
  distinct_fst : ∀ p ∈ A ∪ B, ∀ q ∈ A ∪ B, p 0 = q 0 → p = q
  /-- No two distinct lines spanned by pairs of points in `A ∪ B` are parallel. -/
  nonParallel : ∀ p₁ ∈ A ∪ B, ∀ p₂ ∈ A ∪ B, ∀ q₁ ∈ A ∪ B, ∀ q₂ ∈ A ∪ B,
    p₁ ≠ p₂ → q₁ ≠ q₂ → ({p₁, p₂} : Finset (EuclideanSpace ℝ (Fin 2))) ≠ {q₁, q₂} →
      (p₂ 1 - p₁ 1) * (q₂ 0 - q₁ 0) ≠ (q₂ 1 - q₁ 1) * (p₂ 0 - p₁ 0)

/-- Definitional expansion of `IsGenericallyPrepared`. -/
theorem isGenericallyPrepared_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsGenericallyPrepared A B ↔
      (∀ a ∈ A, a 0 < 0) ∧
      (∀ b ∈ B, 0 < b 0) ∧
      EuclideanSpace.IsInGeneralPositionSet (A ∪ B) ∧
      (∀ p ∈ A ∪ B, ∀ q ∈ A ∪ B, p 0 = q 0 → p = q) ∧
      (∀ p₁ ∈ A ∪ B, ∀ p₂ ∈ A ∪ B, ∀ q₁ ∈ A ∪ B, ∀ q₂ ∈ A ∪ B,
        p₁ ≠ p₂ → q₁ ≠ q₂ → ({p₁, p₂} : Finset (EuclideanSpace ℝ (Fin 2))) ≠ {q₁, q₂} →
          (p₂ 1 - p₁ 1) * (q₂ 0 - q₁ 0) ≠ (q₂ 1 - q₁ 1) * (p₂ 0 - p₁ 0)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- Structural characterization of `IsGenericallyPrepared`. -/
@[simp, grind =]
theorem isGenericallyPrepared_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsGenericallyPrepared A B ↔
      (∀ a ∈ A, a 0 < 0) ∧
      (∀ b ∈ B, 0 < b 0) ∧
      EuclideanSpace.IsInGeneralPositionSet (A ∪ B) ∧
      (∀ p ∈ A ∪ B, ∀ q ∈ A ∪ B, p 0 = q 0 → p = q) ∧
      (∀ p₁ ∈ A ∪ B, ∀ p₂ ∈ A ∪ B, ∀ q₁ ∈ A ∪ B, ∀ q₂ ∈ A ∪ B,
        p₁ ≠ p₂ → q₁ ≠ q₂ → ({p₁, p₂} : Finset (EuclideanSpace ℝ (Fin 2))) ≠ {q₁, q₂} →
          (p₂ 1 - p₁ 1) * (q₂ 0 - q₁ 0) ≠ (q₂ 1 - q₁ 1) * (p₂ 0 - p₁ 0)) :=
  isGenericallyPrepared_def A B

/-- Any generically prepared pair `(A, B)` is separated by the vertical axis. -/
theorem IsGenericallyPrepared.areSeparatedSets {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsGenericallyPrepared A B) : EuclideanGeometry.AreSeparatedSets A B :=
  EuclideanGeometry.areSeparatedSets_of_first_coord_lt fun a ha b hb ↦
    (h.left_neg a ha).trans (h.right_pos b hb)

/-- Any generically prepared pair `(A, B)` is disjoint. -/
theorem IsGenericallyPrepared.disjoint {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsGenericallyPrepared A B) : Disjoint A B :=
  h.areSeparatedSets.disjoint

private noncomputable def rigidPlaneMotion (u v c : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let L₀ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ !₂[u * z 0 + v * z 1, -v * z 0 + u * z 1]
      invFun := fun w ↦ !₂[u * w 0 - v * w 1, v * w 0 + u * w 1]
      left_inv := fun z ↦ by
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;>
          first | linear_combination z 0 * huv | linear_combination z 1 * huv
      right_inv := fun w ↦ by
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;>
          first | linear_combination w 0 * huv | linear_combination w 1 * huv
      map_add' := fun z w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r z ↦ by ext i; fin_cases i <;> simp <;> ring }
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ⟨L₀, fun z ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [L₀, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (z 0 ^ 2 + z 1 ^ 2) * huv⟩
  L.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ (!₂[-c, 0] : EuclideanSpace ℝ (Fin 2)))

private lemma rigidPlaneMotion_apply_zero (u v c : ℝ) (huv : u ^ 2 + v ^ 2 = 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (rigidPlaneMotion u v c huv z) 0 = u * z 0 + v * z 1 - c := by
  simp [rigidPlaneMotion, sub_eq_add_neg]

private lemma areaForm_rigidPlaneMotion (u v c : ℝ) (huv : u ^ 2 + v ^ 2 = 1)
    (x y z : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm
        (rigidPlaneMotion u v c huv y -ᵥ rigidPlaneMotion u v c huv x)
        (rigidPlaneMotion u v c huv z -ᵥ rigidPlaneMotion u v c huv x) =
      stdPlaneOrientation.areaForm (y -ᵥ x) (z -ᵥ x) := by
  simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply,
    rigidPlaneMotion, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    LinearIsometryEquiv.coe_mk, vadd_eq_add, PiLp.add_apply, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination
    ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) * huv

private lemma exists_axisSeparated_rigidMotion {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsep : EuclideanGeometry.AreSeparatedSets A B) :
    ∃ T : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ a ∈ A, (T a) 0 < 0) ∧ (∀ b ∈ B, 0 < (T b) 0) ∧
      (∀ x y z : EuclideanSpace ℝ (Fin 2),
        stdPlaneOrientation.areaForm (T y -ᵥ T x) (T z -ᵥ T x) =
          stdPlaneOrientation.areaForm (y -ᵥ x) (z -ᵥ x)) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · refine ⟨rigidPlaneMotion 1 0 0 (by norm_num), ?_, ?_,
        areaForm_rigidPlaneMotion 1 0 0 (by norm_num)⟩ <;> simp
    · let m : ℝ := (B.image fun b : EuclideanSpace ℝ (Fin 2) ↦ b 0).min'
        (Finset.image_nonempty.mpr hBne)
      refine ⟨rigidPlaneMotion 1 0 (m - 1) (by norm_num), by simp, fun b hb ↦ ?_,
        areaForm_rigidPlaneMotion 1 0 (m - 1) (by norm_num)⟩
      rw [rigidPlaneMotion_apply_zero]
      have hm : m ≤ b 0 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb)
      linarith
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · let M : ℝ := (A.image fun a : EuclideanSpace ℝ (Fin 2) ↦ a 0).max'
        (Finset.image_nonempty.mpr hAne)
      refine ⟨rigidPlaneMotion 1 0 (M + 1) (by norm_num), fun a ha ↦ ?_, by simp,
        areaForm_rigidPlaneMotion 1 0 (M + 1) (by norm_num)⟩
      rw [rigidPlaneMotion_apply_zero]
      have hM : a 0 ≤ M :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ha)
      linarith
    · have hdisj := EuclideanGeometry.areSeparatedSets_iff.mp hsep
      obtain ⟨(f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))), u, v, hu, huv, hv⟩ :=
        geometric_hahn_banach_compact_closed
          (convex_convexHull ℝ _) (A.finite_toSet.isCompact_convexHull ℝ)
          (convex_convexHull ℝ _) ((B.finite_toSet.isCompact_convexHull ℝ).isClosed) hdisj
      let α : ℝ := f !₂[1, 0]
      let β : ℝ := f !₂[0, 1]
      have hf_eq : ∀ z : EuclideanSpace ℝ (Fin 2), f z = α * z 0 + β * z 1 := fun z ↦ by
        have hz : z = z 0 • !₂[1, 0] + z 1 • !₂[0, 1] := by
          ext i; fin_cases i <;> simp
        calc f z = f (z 0 • !₂[1, 0] + z 1 • !₂[0, 1]) := congrArg f hz
          _ = z 0 * α + z 1 * β := by simp [α, β, map_add, map_smul, smul_eq_mul]
          _ = α * z 0 + β * z 1 := by ring
      have hαβ : 0 < α ^ 2 + β ^ 2 := by
        obtain ⟨a₀, ha₀⟩ := hAne; obtain ⟨b₀, hb₀⟩ := hBne
        have ha₀' := hu a₀ (subset_convexHull ℝ _ (Finset.mem_coe.mpr ha₀))
        have hb₀' := hv b₀ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hb₀))
        have hne : α ≠ 0 ∨ β ≠ 0 := by
          by_contra h0; push Not at h0
          have hfa : f a₀ = 0 := by rw [hf_eq, h0.1, h0.2]; ring
          have hfb : f b₀ = 0 := by rw [hf_eq, h0.1, h0.2]; ring
          linarith
        rcases hne with hα | hβ
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hα) (sq_nonneg β)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg α) (sq_pos_of_ne_zero hβ)
      let r : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hαβ
      have hr2 : r ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt hαβ.le
      let u₀ : ℝ := α / r
      let v₀ : ℝ := β / r
      have huv₀ : u₀ ^ 2 + v₀ ^ 2 = 1 := by
        dsimp [u₀, v₀]; field_simp; linear_combination -hr2
      let c : ℝ := (u + v) / (2 * r)
      refine ⟨rigidPlaneMotion u₀ v₀ c huv₀, fun a ha ↦ ?_, fun b hb ↦ ?_,
        areaForm_rigidPlaneMotion u₀ v₀ c huv₀⟩
      · have ha' := hu a (subset_convexHull ℝ _ (Finset.mem_coe.mpr ha))
        rw [rigidPlaneMotion_apply_zero]
        have heq : u₀ * a 0 + v₀ * a 1 - c = (f a - (u + v) / 2) / r := by
          rw [hf_eq]; dsimp [u₀, v₀, c]; field_simp
        rw [heq]
        exact div_neg_of_neg_of_pos (by linarith) hr
      · have hb' := hv b (subset_convexHull ℝ _ (Finset.mem_coe.mpr hb))
        rw [rigidPlaneMotion_apply_zero]
        have heq : u₀ * b 0 + v₀ * b 1 - c = (f b - (u + v) / 2) / r := by
          rw [hf_eq]; dsimp [u₀, v₀, c]; field_simp
        rw [heq]
        exact div_pos (by linarith) hr

private noncomputable def quadRoots (a b c : ℝ) : Finset ℝ := by
  classical
  let d := b ^ 2 - 4 * a * c
  exact insert ((-b + Real.sqrt d) / (2 * a)) {(-b - Real.sqrt d) / (2 * a)}

private lemma mem_quadRoots_of_eq_zero {a b c t : ℝ} (ha : a ≠ 0)
    (ht : a * t ^ 2 + b * t + c = 0) : t ∈ quadRoots a b c := by
  classical
  have hsq : (2 * a * t + b) ^ 2 = b ^ 2 - 4 * a * c := by
    linear_combination 4 * a * ht
  have hd : 0 ≤ b ^ 2 - 4 * a * c := hsq ▸ sq_nonneg (2 * a * t + b)
  have hsq' : (2 * a * t + b) ^ 2 = (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 := by
    rw [Real.sq_sqrt hd, hsq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
  · have ht_eq : t = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
      field_simp; linarith
    rw [ht_eq, quadRoots]
    exact Finset.mem_insert_self _ _
  · have ht_eq : t = (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
      field_simp; linarith
    rw [ht_eq, quadRoots]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private lemma exists_pos_lt_notMem_finset (bad : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < η ∧ t ∉ bad := by
  classical
  let f : ℕ → ℝ := fun n ↦ η / ((n : ℝ) + 2)
  have hf_inj : Function.Injective f := fun n₁ n₂ h ↦ by
    dsimp [f] at h
    have h1 : (0 : ℝ) < (n₁ : ℝ) + 2 := by positivity
    have h2 : (0 : ℝ) < (n₂ : ℝ) + 2 := by positivity
    have heq := (div_eq_div_iff h1.ne' h2.ne').mp h
    have hcast : (n₁ : ℝ) = (n₂ : ℝ) := by nlinarith
    exact Nat.cast_injective hcast
  let S : Finset ℝ := (Finset.range (bad.card + 1)).image f
  have hlt : bad.card < S.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨t, htS, htbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rcases Finset.mem_image.mp htS with ⟨n, _, rfl⟩
  refine ⟨f n, div_pos hη (by positivity), ?_, htbad⟩
  exact div_lt_self hη (by linarith [show (0 : ℝ) ≤ n by positivity])

private lemma real_sign_eq_of_abs_sub_lt {x y : ℝ} (h : |x - y| < |y|) :
    Real.sign x = Real.sign y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [abs_of_neg hy] at h
    have hx : x < 0 := by linarith [(abs_lt.mp h).2]
    rw [Real.sign_of_neg hx, Real.sign_of_neg hy]
  · rw [sub_zero, abs_zero] at h
    exact absurd h (not_lt_of_ge (abs_nonneg x))
  · rw [abs_of_pos hy] at h
    have hx : 0 < x := by linarith [(abs_lt.mp h).1]
    rw [Real.sign_of_pos hx, Real.sign_of_pos hy]

private lemma areaForm_update_linear_quad {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (idx i j l : Fin N) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ α β : ℝ, ∀ t : ℝ,
      let p' := Function.update p idx (p idx + !₂[t, t ^ 2])
      stdPlaneOrientation.areaForm (p' j -ᵥ p' i) (p' l -ᵥ p' i) -
        stdPlaneOrientation.areaForm (p j -ᵥ p i) (p l -ᵥ p i) = α * t + β * t ^ 2 := by
  by_cases hi : i = idx
  · subst hi
    refine ⟨p j 1 - p l 1, p l 0 - p j 0, fun t ↦ ?_⟩
    simp only [Function.update_self, Function.update_of_ne hij.symm,
      Function.update_of_ne hil.symm, stdPlaneOrientation_areaForm_apply, vsub_eq_sub,
      PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · by_cases hj : j = idx
    · subst hj
      refine ⟨p l 1 - p i 1, p i 0 - p l 0, fun t ↦ ?_⟩
      simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hjl.symm,
        stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · by_cases hl : l = idx
      · subst hl
        refine ⟨p i 1 - p j 1, p j 0 - p i 0, fun t ↦ ?_⟩
        simp only [Function.update_self, Function.update_of_ne hi, Function.update_of_ne hj,
          stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · refine ⟨0, 0, fun t ↦ ?_⟩
        simp [Function.update_of_ne hi, Function.update_of_ne hj, Function.update_of_ne hl]

private lemma areaForm_ne_zero_of_inGeneralPosition {N : ℕ}
    {p : Fin N → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition p)
    {i j l : Fin N} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    stdPlaneOrientation.areaForm (p j -ᵥ p i) (p l -ᵥ p i) ≠ 0 := by
  classical
  have haff := hp.affineIndependent (s := ({i, j, l} : Finset (Fin N)))
    (Finset.card_le_three.trans (by decide))
  let v : Fin 3 → Fin N := ![i, j, l]
  have hv_inj : Function.Injective v := fun a b h ↦ by
    match a, b with
    | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
    | 0, 1 => exact absurd h hij | 1, 0 => exact absurd h hij.symm
    | 0, 2 => exact absurd h hil | 2, 0 => exact absurd h hil.symm
    | 1, 2 => exact absurd h hjl | 2, 1 => exact absurd h hjl.symm
  let emb : Fin 3 ↪ ({i, j, l} : Finset (Fin N)) :=
    ⟨fun m ↦ ⟨v m, by fin_cases m <;> simp [v]⟩,
      fun a b h ↦ hv_inj (congrArg Subtype.val h)⟩
  rw [stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
  simpa [show ((fun a : ({i, j, l} : Finset (Fin N)) ↦ p a.1) ∘ emb) = ![p i, p j, p l] by
    ext a; fin_cases a <;> rfl] using haff.comp_embedding emb

private lemma exists_perturbation_fin_prefix {N : ℕ}
    (p₀ : Fin N → EuclideanSpace ℝ (Fin 2)) (hgp₀ : EuclideanSpace.InGeneralPosition p₀)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ k : ℕ, k ≤ N → ∃ p : Fin N → EuclideanSpace ℝ (Fin 2),
      Function.Injective p ∧
      (∀ i : Fin N, (p₀ i 0 < 0 → p i 0 < 0) ∧ (0 < p₀ i 0 → 0 < p i 0)) ∧
      (∀ i j l : Fin N,
        Real.sign (stdPlaneOrientation.areaForm (p j -ᵥ p i) (p l -ᵥ p i)) =
          Real.sign (stdPlaneOrientation.areaForm (p₀ j -ᵥ p₀ i) (p₀ l -ᵥ p₀ i))) ∧
      (∀ i j : Fin N, i.val < k → j.val < k → p i 0 = p j 0 → i = j) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin N, i₁.val < k → i₂.val < k → j₁.val < k → j₂.val < k →
        i₁ ≠ i₂ → j₁ ≠ j₂ → ({i₁, i₂} : Finset (Fin N)) ≠ {j₁, j₂} →
          (p i₂ 1 - p i₁ 1) * (p j₂ 0 - p j₁ 0) ≠ (p j₂ 1 - p j₁ 1) * (p i₂ 0 - p i₁ 0)) ∧
      (∀ i : Fin N, k ≤ i.val → p i = p₀ i) ∧
      (∀ i : Fin N, dist (p i) (p₀ i) < δ) := by
  classical
  intro k hk
  induction k with
  | zero =>
    refine ⟨p₀, hgp₀.injective (by decide), fun _ ↦ ⟨id, id⟩, fun _ _ _ ↦ rfl,
      fun i _ hi ↦ by omega, fun _ _ _ _ hi ↦ by omega, fun _ _ ↦ rfl, fun _ ↦ ?_⟩
    rw [dist_self]
    exact hδ
  | succ k ih =>
    obtain ⟨p, hp_inj, hp_sgn, hp_area, hp_fst, hp_par, hp_unmoved, hp_dist⟩ :=
      ih (Nat.le_of_succ_le hk)
    let idx : Fin N := ⟨k, hk⟩
    have htri_nz : ∀ i j l : Fin N, i ≠ j → i ≠ l → j ≠ l →
        stdPlaneOrientation.areaForm (p j -ᵥ p i) (p l -ᵥ p i) ≠ 0 := by
      intro i j l hij hil hjl hz
      have hnz₀ := areaForm_ne_zero_of_inGeneralPosition hgp₀ hij hil hjl
      have hs := hp_area i j l
      rw [hz, Real.sign_zero] at hs
      rcases lt_or_gt_of_ne hnz₀ with hlt | hgt
      · rw [Real.sign_of_neg hlt] at hs; norm_num at hs
      · rw [Real.sign_of_pos hgt] at hs; norm_num at hs
    let triBound : Fin N × Fin N × Fin N → ℝ := fun q ↦
      if hq : q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 then
        let αβ := areaForm_update_linear_quad p idx q.1 q.2.1 q.2.2 hq.1 hq.2.1 hq.2.2
        |stdPlaneOrientation.areaForm (p q.2.1 -ᵥ p q.1) (p q.2.2 -ᵥ p q.1)| /
          (|αβ.choose| + |αβ.choose_spec.choose| + 1)
      else 1
    have htriBound_pos : ∀ q : Fin N × Fin N × Fin N, 0 < triBound q := fun q ↦ by
      dsimp [triBound]
      split_ifs with hq
      · exact div_pos (abs_pos.mpr (htri_nz q.1 q.2.1 q.2.2 hq.1 hq.2.1 hq.2.2)) (by positivity)
      · exact zero_lt_one
    let η_sgn : ℝ := if p idx 0 < 0 then -p idx 0 else 1
    have hη_sgn : 0 < η_sgn := by
      dsimp [η_sgn]; split_ifs with h <;> linarith
    let bounds : Finset ℝ :=
      insert (1 : ℝ) (insert (δ / 2) (insert η_sgn (Finset.univ.image triBound)))
    have hbounds_ne : bounds.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    let η : ℝ := bounds.min' hbounds_ne
    have hη_pos : 0 < η := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact zero_lt_one
      · rcases Finset.mem_insert.mp hr with rfl | hr
        · exact half_pos hδ
        · rcases Finset.mem_insert.mp hr with rfl | hr
          · exact hη_sgn
          · rcases Finset.mem_image.mp hr with ⟨q, _, rfl⟩
            exact htriBound_pos q
    have hη_le_one : η ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hη_le_half : η ≤ δ / 2 :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hη_le_sgn : η ≤ η_sgn :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _)))
    have hη_le_tri : ∀ q : Fin N × Fin N × Fin N, η ≤ triBound q := fun q ↦
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ q)))))
    let badFst : Finset ℝ := Finset.univ.image fun j : Fin N ↦ p j 0 - p idx 0
    let badPar : Finset ℝ :=
      ((Finset.univ.filter fun q : Fin N × Fin N × Fin N ↦
        q.1.val < k ∧ q.2.1.val < k ∧ q.2.2.val < k ∧ q.2.1 ≠ q.2.2)).biUnion fun q ↦
          let dx := p q.2.2 0 - p q.2.1 0
          let dy := p q.2.2 1 - p q.2.1 1
          quadRoots dx (-dy) (dy * (p q.1 0 - p idx 0) - dx * (p q.1 1 - p idx 1))
    obtain ⟨t, ht_pos, ht_lt, ht_not⟩ := exists_pos_lt_notMem_finset (badFst ∪ badPar) hη_pos
    have ht_notFst : t ∉ badFst := fun h ↦ ht_not (Finset.mem_union_left _ h)
    have ht_notPar : t ∉ badPar := fun h ↦ ht_not (Finset.mem_union_right _ h)
    have ht_le_one : t ≤ 1 := (ht_lt.trans_le hη_le_one).le
    let p' : Fin N → EuclideanSpace ℝ (Fin 2) := Function.update p idx (p idx + !₂[t, t ^ 2])
    have hp'_fst_idx : ∀ j : Fin N, j ≠ idx → p' idx 0 ≠ p' j 0 := fun j hj h ↦ by
      rw [show p' idx 0 = p idx 0 + t by simp [p'],
        show p' j 0 = p j 0 by simp [p', Function.update_of_ne hj]] at h
      exact ht_notFst (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by linarith⟩)
    have hp'_area : ∀ i j l : Fin N,
        Real.sign (stdPlaneOrientation.areaForm (p' j -ᵥ p' i) (p' l -ᵥ p' i)) =
          Real.sign (stdPlaneOrientation.areaForm (p₀ j -ᵥ p₀ i) (p₀ l -ᵥ p₀ i)) := by
      intro i j l
      rw [← hp_area i j l]
      by_cases hdist : i ≠ j ∧ i ≠ l ∧ j ≠ l
      · have hle := ht_lt.trans_le (hη_le_tri (i, j, l))
        dsimp [triBound] at hle
        split_ifs at hle with hq
        · set αβ := areaForm_update_linear_quad p idx i j l hdist.1 hdist.2.1 hdist.2.2
          set α := αβ.choose
          set β := αβ.choose_spec.choose
          have heq := αβ.choose_spec.choose_spec t
          change stdPlaneOrientation.areaForm (p' j -ᵥ p' i) (p' l -ᵥ p' i) -
            stdPlaneOrientation.areaForm (p j -ᵥ p i) (p l -ᵥ p i) = α * t + β * t ^ 2 at heq
          have habs_lt : |stdPlaneOrientation.areaForm (p' j -ᵥ p' i) (p' l -ᵥ p' i) -
              stdPlaneOrientation.areaForm (p j -ᵥ p i) (p l -ᵥ p i)| <
              |stdPlaneOrientation.areaForm (p j -ᵥ p i) (p l -ᵥ p i)| := by
            rw [heq]
            have hden : (0 : ℝ) < |α| + |β| + 1 := by positivity
            have hmul : t * (|α| + |β| + 1) <
                |stdPlaneOrientation.areaForm (p j -ᵥ p i) (p l -ᵥ p i)| :=
              (lt_div_iff₀ hden).mp hle
            have ht2 : t ^ 2 ≤ t := by nlinarith
            calc |α * t + β * t ^ 2|
                ≤ |α * t| + |β * t ^ 2| := abs_add_le _ _
              _ = |α| * t + |β| * t ^ 2 := by
                  rw [abs_mul, abs_mul, abs_of_pos ht_pos, abs_of_nonneg (sq_nonneg t)]
              _ ≤ |α| * t + |β| * t := by gcongr
              _ < t * (|α| + |β| + 1) := by linarith
              _ < _ := hmul
          exact real_sign_eq_of_abs_sub_lt habs_lt
        · exact absurd hdist hq
      · simp only [not_and_or, not_not] at hdist
        rcases hdist with rfl | rfl | rfl
        · simp only [vsub_self, map_zero, LinearMap.zero_apply, Real.sign_zero]
        · simp only [vsub_self, map_zero, Real.sign_zero]
        · simp only [stdPlaneOrientation.areaForm_apply_self, Real.sign_zero]
    refine ⟨p', ?_, ?_, hp'_area, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a = idx <;> by_cases hb : b = idx
      · rw [ha, hb]
      · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hab)
          (ha ▸ hp'_fst_idx b hb)
      · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hab.symm)
          (hb ▸ hp'_fst_idx a ha)
      · simp only [p', Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact hp_inj hab
    · intro i
      by_cases hi : i = idx
      · subst hi
        have hlt_sgn : t < η_sgn := ht_lt.trans_le hη_le_sgn
        simp only [p', Function.update_self, PiLp.add_apply, Matrix.cons_val_zero]
        refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
        · have hidx_neg : p idx 0 < 0 := (hp_sgn idx).1 hneg
          have hη_eq : η_sgn = -p idx 0 := ite_eq_left_iff.mpr fun h ↦ absurd hidx_neg h
          linarith
        · have hidx_pos : 0 < p idx 0 := (hp_sgn idx).2 hpos
          linarith
      · simp only [p', Function.update_of_ne hi]
        exact hp_sgn i
    · intro i j hi hj heq
      by_cases hi' : i = idx <;> by_cases hj' : j = idx
      · rw [hi', hj']
      · exact absurd (hi' ▸ heq) (hp'_fst_idx j hj')
      · exact absurd (hj' ▸ heq.symm) (hp'_fst_idx i hi')
      · have hi_lt : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi)
          fun h ↦ hi' (Fin.ext h)
        have hj_lt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj)
          fun h ↦ hj' (Fin.ext h)
        simp only [p', Function.update_of_ne hi', Function.update_of_ne hj'] at heq
        exact hp_fst i j hi_lt hj_lt heq
    · intro i₁ i₂ j₁ j₂ hi₁ hi₂ hj₁ hj₂ h12 h34 hset heq
      have hnot_both : ∀ a b : Fin N, a ≠ idx → b ≠ idx → a ≠ b →
          (p' a 1 - p' idx 1) * (p' b 0 - p' idx 0) =
            (p' b 1 - p' idx 1) * (p' a 0 - p' idx 0) → False := by
        intro a b ha hb hab hdet
        have hnz₀ := areaForm_ne_zero_of_inGeneralPosition hgp₀ ha.symm hb.symm hab
        have hnz' : stdPlaneOrientation.areaForm (p' a -ᵥ p' idx) (p' b -ᵥ p' idx) ≠ 0 := by
          intro hz
          have hs := hp'_area idx a b
          rw [hz, Real.sign_zero] at hs
          rcases lt_or_gt_of_ne hnz₀ with hlt | hgt
          · rw [Real.sign_of_neg hlt] at hs; norm_num at hs
          · rw [Real.sign_of_pos hgt] at hs; norm_num at hs
        apply hnz'
        simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]
        linarith
      have hnot_one : ∀ a j₁' j₂' : Fin N, a.val < k → j₁'.val < k → j₂'.val < k → j₁' ≠ j₂' →
          (p' a 1 - p' idx 1) * (p' j₂' 0 - p' j₁' 0) =
            (p' j₂' 1 - p' j₁' 1) * (p' a 0 - p' idx 0) → False := by
        intro a j₁' j₂' ha hj₁' hj₂' hjne heq'
        have ha_ne : a ≠ idx := fun h ↦ by subst h; simp [idx] at ha
        have hj1_ne : j₁' ≠ idx := fun h ↦ by subst h; simp [idx] at hj₁'
        have hj2_ne : j₂' ≠ idx := fun h ↦ by subst h; simp [idx] at hj₂'
        simp only [p', Function.update_self, Function.update_of_ne ha_ne,
          Function.update_of_ne hj1_ne, Function.update_of_ne hj2_ne, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] at heq'
        have hdx : p j₂' 0 - p j₁' 0 ≠ 0 := fun h0 ↦
          hjne (hp_fst j₁' j₂' hj₁' hj₂' (sub_eq_zero.mp h0).symm)
        have hquad : (p j₂' 0 - p j₁' 0) * t ^ 2 + (-(p j₂' 1 - p j₁' 1)) * t +
            ((p j₂' 1 - p j₁' 1) * (p a 0 - p idx 0) -
              (p j₂' 0 - p j₁' 0) * (p a 1 - p idx 1)) = 0 := by
          linear_combination -heq'
        have hmem_bad : t ∈ badPar := Finset.mem_biUnion.mpr ⟨(a, j₁', j₂'),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hj₁', hj₂', hjne⟩,
          mem_quadRoots_of_eq_zero hdx hquad⟩
        exact ht_notPar hmem_bad
      by_cases h_i : i₁ = idx ∨ i₂ = idx <;> by_cases h_j : j₁ = idx ∨ j₂ = idx
      · rcases h_i with rfl | rfl <;> rcases h_j with rfl | rfl
        · exact hnot_both i₂ j₂ h12.symm h34.symm (fun h ↦ hset (by rw [h])) heq
        · exact hnot_both i₂ j₁ h12.symm h34 (fun h ↦ hset (by rw [h, Finset.pair_comm]))
            (by linear_combination -heq)
        · exact hnot_both i₁ j₂ h12 h34.symm (fun h ↦ hset (by rw [h, Finset.pair_comm]))
            (by linear_combination -heq)
        · exact hnot_both i₁ j₁ h12 h34 (fun h ↦ hset (by rw [h]))
            (by linear_combination heq)
      · push Not at h_j
        have hj₁' : j₁.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₁)
          fun h ↦ h_j.1 (Fin.ext h)
        have hj₂' : j₂.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₂)
          fun h ↦ h_j.2 (Fin.ext h)
        rcases h_i with rfl | rfl
        · have hi₂' : i₂.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi₂)
            fun h ↦ h12.symm (Fin.ext h)
          exact hnot_one i₂ j₁ j₂ hi₂' hj₁' hj₂' h34 heq
        · have hi₁' : i₁.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi₁)
            fun h ↦ h12 (Fin.ext h)
          exact hnot_one i₁ j₁ j₂ hi₁' hj₁' hj₂' h34 (by linear_combination -heq)
      · push Not at h_i
        have hi₁' : i₁.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi₁)
          fun h ↦ h_i.1 (Fin.ext h)
        have hi₂' : i₂.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi₂)
          fun h ↦ h_i.2 (Fin.ext h)
        rcases h_j with rfl | rfl
        · have hj₂' : j₂.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₂)
            fun h ↦ h34.symm (Fin.ext h)
          exact hnot_one j₂ i₁ i₂ hj₂' hi₁' hi₂' h12 heq.symm
        · have hj₁' : j₁.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₁)
            fun h ↦ h34 (Fin.ext h)
          exact hnot_one j₁ i₁ i₂ hj₁' hi₁' hi₂' h12 (by linear_combination -heq.symm)
      · push Not at h_i h_j
        have hi₁' : i₁.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi₁)
          fun h ↦ h_i.1 (Fin.ext h)
        have hi₂' : i₂.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi₂)
          fun h ↦ h_i.2 (Fin.ext h)
        have hj₁' : j₁.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₁)
          fun h ↦ h_j.1 (Fin.ext h)
        have hj₂' : j₂.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₂)
          fun h ↦ h_j.2 (Fin.ext h)
        simp only [p', Function.update_of_ne h_i.1, Function.update_of_ne h_i.2,
          Function.update_of_ne h_j.1, Function.update_of_ne h_j.2] at heq
        exact hp_par i₁ i₂ j₁ j₂ hi₁' hi₂' hj₁' hj₂' h12 h34 hset heq
    · intro i hi
      have hne : i ≠ idx := fun h ↦ by subst h; simp [idx] at hi
      simp only [p', Function.update_of_ne hne]
      exact hp_unmoved i (Nat.le_of_succ_le hi)
    · intro i
      by_cases hi : i = idx
      · subst hi
        have hp_eq : p idx = p₀ idx := hp_unmoved idx le_rfl
        have hp'_eq : p' idx = p₀ idx + !₂[t, t ^ 2] := by
          simp only [p', Function.update_self, hp_eq]
        have hdist_eq : dist (p' idx) (p₀ idx) =
            ‖(!₂[t, t ^ 2] : EuclideanSpace ℝ (Fin 2))‖ := by
          rw [hp'_eq, dist_eq_norm, add_sub_cancel_left]
        have hnorm_sq : ‖(!₂[t, t ^ 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 < (2 * t) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          have ht2 : t ^ 2 ≤ 1 := by nlinarith
          calc t ^ 2 + (t ^ 2) ^ 2
              = t ^ 2 + t ^ 2 * t ^ 2 := by ring
            _ ≤ t ^ 2 + t ^ 2 * 1 := by gcongr
            _ = 2 * t ^ 2 := by ring
            _ < 4 * t ^ 2 := by linarith [sq_pos_of_pos ht_pos]
            _ = (2 * t) ^ 2 := by ring
        have hnorm_lt : ‖(!₂[t, t ^ 2] : EuclideanSpace ℝ (Fin 2))‖ < 2 * t :=
          (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
        have hlt_half : t < δ / 2 := ht_lt.trans_le hη_le_half
        linarith
      · simp only [p', Function.update_of_ne hi]
        exact hp_dist i

private lemma real_sign_mul_eq_of_sign_eq {a b c d : ℝ}
    (hac : Real.sign a = Real.sign c) (hbd : Real.sign b = Real.sign d) :
    (a * b < 0 ↔ c * d < 0) := by
  have htri : ∀ x y : ℝ, Real.sign x = Real.sign y →
      (x = 0 ↔ y = 0) ∧ (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := fun x y h ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [hx, hy, hx.ne, hy.ne, hx.not_gt, hy.not_gt]
    · rw [Real.sign_of_neg hx, Real.sign_zero] at h; linarith
    · rw [Real.sign_of_neg hx, Real.sign_of_pos hy] at h; linarith
    · rw [Real.sign_zero, Real.sign_of_neg hy] at h; linarith
    · simp
    · rw [Real.sign_zero, Real.sign_of_pos hy] at h; linarith
    · rw [Real.sign_of_pos hx, Real.sign_of_neg hy] at h; linarith
    · rw [Real.sign_of_pos hx, Real.sign_zero] at h; linarith
    · simp [hx, hy, hx.ne', hy.ne', not_lt_of_gt hx, not_lt_of_gt hy]
  obtain ⟨_, ha_pos, ha_neg⟩ := htri a c hac
  obtain ⟨_, hb_pos, hb_neg⟩ := htri b d hbd
  simp only [mul_neg_iff, ha_pos, ha_neg, hb_pos, hb_neg]

/-- Generic-position perturbation lemma: given separated planar sets `A` and `B` whose union is in
general position, there exists an orientation-preserving rigid motion `T` such that for every
`ε > 0` there exist `ε`-close generically prepared sets `A'` and `B'` together with bijections
`eA : A ≃ A'`, `eB : B ≃ B'`, and `e : ↥(A ∪ B) ≃ ↥(A' ∪ B')` preserving separation, all triple
orientation signs, the avoidance defect `avoidanceDefect A B`, and all proper crossing relations
between segments. -/
theorem exists_genericallyPrepared_perturbation
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsep : EuclideanGeometry.AreSeparatedSets A B)
    (hgp : EuclideanSpace.IsInGeneralPositionSet (A ∪ B)) :
    ∃ T : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ x y z : EuclideanSpace ℝ (Fin 2),
        stdPlaneOrientation.areaForm (T y -ᵥ T x) (T z -ᵥ T x) =
          stdPlaneOrientation.areaForm (y -ᵥ x) (z -ᵥ x)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (A' B' : Finset (EuclideanSpace ℝ (Fin 2))) (eA : A ≃ A') (eB : B ≃ B')
          (e : ↥(A ∪ B) ≃ ↥(A' ∪ B')),
          (∀ x : ↥(A ∪ B), dist (e x).1 (T x.1) < ε) ∧
          (∀ a : A, (e ⟨a.1, Finset.mem_union_left B a.2⟩).1 = (eA a).1) ∧
          (∀ b : B, (e ⟨b.1, Finset.mem_union_right A b.2⟩).1 = (eB b).1) ∧
          IsGenericallyPrepared A' B' ∧
          EuclideanGeometry.AreSeparatedSets A' B' ∧
          EuclideanGeometry.avoidanceDefect A' B' = EuclideanGeometry.avoidanceDefect A B ∧
          (∀ x₁ x₂ x₃ : ↥(A ∪ B),
            Real.sign (stdPlaneOrientation.areaForm (x₂.1 -ᵥ x₁.1) (x₃.1 -ᵥ x₁.1)) =
              Real.sign (stdPlaneOrientation.areaForm
                ((e x₂).1 -ᵥ (e x₁).1) ((e x₃).1 -ᵥ (e x₁).1))) ∧
          (∀ x₁ x₂ x₃ x₄ : ↥(A ∪ B),
            EuclideanGeometry.AreCrossingSegments x₁.1 x₂.1 x₃.1 x₄.1 ↔
              EuclideanGeometry.AreCrossingSegments (e x₁).1 (e x₂).1 (e x₃).1 (e x₄).1) := by
  classical
  obtain ⟨T, hTA, hTB, hTarea⟩ := exists_axisSeparated_rigidMotion hsep
  let embT : EuclideanSpace ℝ (Fin 2) ↪ EuclideanSpace ℝ (Fin 2) :=
    T.toAffineEquiv.toEquiv.toEmbedding
  let A₀ : Finset (EuclideanSpace ℝ (Fin 2)) := A.map embT
  let B₀ : Finset (EuclideanSpace ℝ (Fin 2)) := B.map embT
  have hAB₀_eq : A₀ ∪ B₀ = (A ∪ B).map embT := by
    ext x; simp only [A₀, B₀, Finset.mem_union, Finset.mem_map]
    exact ⟨by rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> exact ⟨_, by simp [*], rfl⟩,
      fun ⟨a, ha, hx⟩ ↦ ha.elim (fun h ↦ Or.inl ⟨a, h, hx⟩) (fun h ↦ Or.inr ⟨a, h, hx⟩)⟩
  have hgp₀ : EuclideanSpace.IsInGeneralPositionSet (A₀ ∪ B₀) := by
    rw [hAB₀_eq]
    exact (EuclideanSpace.isInGeneralPositionSet_map_affineEquiv_iff
      T.toAffineEquiv (A ∪ B)).mpr hgp
  have hA₀_neg : ∀ x ∈ A₀, x 0 < 0 := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩; exact hTA a ha
  have hB₀_pos : ∀ x ∈ B₀, 0 < x 0 := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩; exact hTB b hb
  let N : ℕ := (A₀ ∪ B₀).card
  let e₀ : Fin N ≃ ↥(A₀ ∪ B₀) := (A₀ ∪ B₀).equivFin.symm
  let p₀ : Fin N → EuclideanSpace ℝ (Fin 2) := fun i ↦ (e₀ i).1
  have hp₀_gp : EuclideanSpace.InGeneralPosition p₀ :=
    (EuclideanSpace.isInGeneralPositionSet_iff_inGeneralPosition (A₀ ∪ B₀) e₀).mp hgp₀
  refine ⟨T, hTarea, ?_⟩
  intro ε hε
  obtain ⟨p, hp_inj, hp_sgn, hp_area, hp_fst, hp_par, _, hp_dist⟩ :=
    exists_perturbation_fin_prefix p₀ hp₀_gp ε hε N le_rfl
  let A' : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (Finset.univ.filter fun i : Fin N ↦ (e₀ i).1 ∈ A₀).image p
  let B' : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (Finset.univ.filter fun i : Fin N ↦ (e₀ i).1 ∈ B₀).image p
  have hAB'_eq : A' ∪ B' = Finset.univ.image p := by
    ext z; simp only [A', B', Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      rcases Finset.mem_union.mp (e₀ i).2 with h | h
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr ⟨i, h, rfl⟩
  have hAB'_card : (A' ∪ B').card = N := by
    rw [hAB'_eq, Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  have hprep : IsGenericallyPrepared A' B' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a' ha'
      rcases Finset.mem_image.mp ha' with ⟨i, hi, rfl⟩
      exact (hp_sgn i).1 (hA₀_neg _ (Finset.mem_filter.mp hi).2)
    · intro b' hb'
      rcases Finset.mem_image.mp hb' with ⟨i, hi, rfl⟩
      exact (hp_sgn i).2 (hB₀_pos _ (Finset.mem_filter.mp hi).2)
    · have hp_gp : EuclideanSpace.InGeneralPosition p := by
        rw [EuclideanSpace.inGeneralPosition_iff]
        intro s hscard
        by_cases hs1 : s.card ≤ 1
        · have : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hs1)
          exact affineIndependent_of_subsingleton ℝ _
        · by_cases hs2 : s.card = 2
          · obtain ⟨e₂⟩ := Fintype.truncEquivFinOfCardEq
              (show Fintype.card s = 2 by simpa using hs2)
            rw [← affineIndependent_equiv e₂.symm]
            let a := (e₂.symm 0).1; let b := (e₂.symm 1).1
            have hab : a ≠ b := fun h ↦
              (by decide : (0 : Fin 2) ≠ 1) (e₂.symm.injective (Subtype.ext h))
            rw [show ((fun i : s ↦ p i.1) ∘ e₂.symm) = ![p a, p b] by ext m; fin_cases m <;> rfl]
            exact affineIndependent_of_ne ℝ (hp_inj.ne hab)
          · have hs3 : s.card = 3 := by omega
            obtain ⟨e₃⟩ := Fintype.truncEquivFinOfCardEq
              (show Fintype.card s = 3 by simpa using hs3)
            rw [← affineIndependent_equiv e₃.symm]
            let a := (e₃.symm 0).1; let b := (e₃.symm 1).1; let c := (e₃.symm 2).1
            have he := Subtype.val_injective.comp e₃.symm.injective
            have hab : a ≠ b := he.ne (by decide)
            have hac : a ≠ c := he.ne (by decide)
            have hbc : b ≠ c := he.ne (by decide)
            rw [show ((fun i : s ↦ p i.1) ∘ e₃.symm) = ![p a, p b, p c] by
              ext m; fin_cases m <;> rfl,
              ← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
            have hnz₀ := areaForm_ne_zero_of_inGeneralPosition hp₀_gp hab hac hbc
            have hsgn := hp_area a b c
            intro hz
            rw [hz, Real.sign_zero] at hsgn
            rcases lt_or_gt_of_ne hnz₀ with hlt | hgt
            · rw [Real.sign_of_neg hlt] at hsgn; norm_num at hsgn
            · rw [Real.sign_of_pos hgt] at hsgn; norm_num at hsgn
      let eP : Fin (A' ∪ B').card ≃ ↥(A' ∪ B') :=
        (Fin.castOrderIso hAB'_card).toEquiv.trans
          { toFun := fun i ↦ ⟨p i, by
              rw [hAB'_eq]; exact Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
            invFun := fun z ↦ (Finset.mem_image.mp (by rw [← hAB'_eq]; exact z.2)).choose
            left_inv := fun i ↦ hp_inj
              (Finset.mem_image.mp (show p i ∈ Finset.univ.image p from
                Finset.mem_image_of_mem p (Finset.mem_univ i))).choose_spec.2
            right_inv := fun z ↦ Subtype.ext
              (Finset.mem_image.mp (by rw [← hAB'_eq]; exact z.2)).choose_spec.2 }
      exact (EuclideanSpace.isInGeneralPositionSet_iff_inGeneralPosition (A' ∪ B') eP).mpr
        (hp_gp.comp_injective (Fin.castOrderIso hAB'_card).injective)
    · intro x hx y hy hxy
      rw [hAB'_eq] at hx hy
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact congrArg p (hp_fst i j i.isLt j.isLt hxy)
    · intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hxne hyne hset
      rw [hAB'_eq] at hx₁ hx₂ hy₁ hy₂
      rcases Finset.mem_image.mp hx₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨i₂, _, rfl⟩
      rcases Finset.mem_image.mp hy₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨j₂, _, rfl⟩
      have hi_ne : i₁ ≠ i₂ := fun h ↦ hxne (congrArg p h)
      have hj_ne : j₁ ≠ j₂ := fun h ↦ hyne (congrArg p h)
      have hset_i : ({i₁, i₂} : Finset (Fin N)) ≠ {j₁, j₂} := fun h ↦ hset (by
        have himg : ({p i₁, p i₂} : Finset _) = ({i₁, i₂} : Finset (Fin N)).image p := by
          ext z; simp
        have hjmg : ({p j₁, p j₂} : Finset _) = ({j₁, j₂} : Finset (Fin N)).image p := by
          ext z; simp
        rw [himg, hjmg, h])
      exact hp_par i₁ i₂ j₁ j₂ i₁.isLt i₂.isLt j₁.isLt j₂.isLt hi_ne hj_ne hset_i
  let idxOf : ↥(A ∪ B) → Fin N := fun x ↦
    e₀.symm ⟨T x.1, hAB₀_eq ▸ Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  have hidxOf_inj : Function.Injective idxOf := fun x y h ↦
    Subtype.ext (T.injective (congrArg Subtype.val (e₀.symm.injective h)))
  have hp_idxOf : ∀ x : ↥(A ∪ B), p (idxOf x) ∈ A' ∪ B' := fun x ↦
    hAB'_eq ▸ Finset.mem_image_of_mem p (Finset.mem_univ _)
  have hmemA_iff : ∀ x : ↥(A ∪ B), p (idxOf x) ∈ A' ↔ x.1 ∈ A := fun x ↦ by
    have hp₀_eq : (e₀ (idxOf x)).1 = T x.1 := by simp [idxOf]
    constructor
    · intro hxA'
      rcases Finset.mem_image.mp hxA' with ⟨i, hi, hi_eq⟩
      have hid : i = idxOf x := hp_inj hi_eq
      have hTAx : T x.1 ∈ A₀ := by
        rw [← hp₀_eq, ← hid]
        exact (Finset.mem_filter.mp hi).2
      rcases Finset.mem_map.mp hTAx with ⟨a, ha, ha_eq⟩
      exact (T.injective ha_eq) ▸ ha
    · intro hxA
      exact Finset.mem_image.mpr ⟨idxOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hp₀_eq ▸ Finset.mem_map.mpr ⟨x.1, hxA, rfl⟩⟩, rfl⟩
  have hmemB_iff : ∀ x : ↥(A ∪ B), p (idxOf x) ∈ B' ↔ x.1 ∈ B := fun x ↦ by
    have hp₀_eq : (e₀ (idxOf x)).1 = T x.1 := by simp [idxOf]
    constructor
    · intro hxB'
      rcases Finset.mem_image.mp hxB' with ⟨i, hi, hi_eq⟩
      have hid : i = idxOf x := hp_inj hi_eq
      have hTBx : T x.1 ∈ B₀ := by
        rw [← hp₀_eq, ← hid]
        exact (Finset.mem_filter.mp hi).2
      rcases Finset.mem_map.mp hTBx with ⟨b, hb, hb_eq⟩
      exact (T.injective hb_eq) ▸ hb
    · intro hxB
      exact Finset.mem_image.mpr ⟨idxOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hp₀_eq ▸ Finset.mem_map.mpr ⟨x.1, hxB, rfl⟩⟩, rfl⟩
  let f_e : ↥(A ∪ B) → ↥(A' ∪ B') := fun x ↦ ⟨p (idxOf x), hp_idxOf x⟩
  have hf_e_inj : Function.Injective f_e := fun x y h ↦
    hidxOf_inj (hp_inj (congrArg Subtype.val h))
  have hf_e_surj : Function.Surjective f_e := fun ⟨z, hz⟩ ↦ by
    rw [hAB'_eq] at hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    have hi₀ : (e₀ i).1 ∈ (A ∪ B).map embT := hAB₀_eq ▸ (e₀ i).2
    rcases Finset.mem_map.mp hi₀ with ⟨x, hx, hx_eq⟩
    refine ⟨⟨x, hx⟩, Subtype.ext (congrArg p ?_)⟩
    change e₀.symm ⟨T x, _⟩ = i
    apply e₀.symm_apply_eq.mpr
    exact Subtype.ext hx_eq
  let e : ↥(A ∪ B) ≃ ↥(A' ∪ B') := Equiv.ofBijective f_e ⟨hf_e_inj, hf_e_surj⟩
  have he_val : ∀ x : ↥(A ∪ B), (e x).1 = p (idxOf x) := fun _ ↦ rfl
  let eA : A ≃ A' :=
    { toFun := fun a ↦ ⟨(e ⟨a.1, Finset.mem_union_left B a.2⟩).1,
        (hmemA_iff ⟨a.1, Finset.mem_union_left B a.2⟩).mpr a.2⟩
      invFun := fun a' ↦
        ⟨(e.symm ⟨a'.1, Finset.mem_union_left B' a'.2⟩).1, by
          have hmem := (hmemA_iff (e.symm ⟨a'.1, Finset.mem_union_left B' a'.2⟩)).mp
          have heq : (e (e.symm ⟨a'.1, Finset.mem_union_left B' a'.2⟩)).1 = a'.1 :=
            congrArg Subtype.val (e.apply_symm_apply _)
          rw [← he_val, heq] at hmem
          exact hmem a'.2⟩
      left_inv := fun a ↦ Subtype.ext <| congrArg Subtype.val <| by
        simp
      right_inv := fun a' ↦ Subtype.ext <| congrArg Subtype.val <| by
        simp }
  let eB : B ≃ B' :=
    { toFun := fun b ↦ ⟨(e ⟨b.1, Finset.mem_union_right A b.2⟩).1,
        (hmemB_iff ⟨b.1, Finset.mem_union_right A b.2⟩).mpr b.2⟩
      invFun := fun b' ↦
        ⟨(e.symm ⟨b'.1, Finset.mem_union_right A' b'.2⟩).1, by
          have hmem := (hmemB_iff (e.symm ⟨b'.1, Finset.mem_union_right A' b'.2⟩)).mp
          have heq : (e (e.symm ⟨b'.1, Finset.mem_union_right A' b'.2⟩)).1 = b'.1 :=
            congrArg Subtype.val (e.apply_symm_apply _)
          rw [← he_val, heq] at hmem
          exact hmem b'.2⟩
      left_inv := fun b ↦ Subtype.ext <| congrArg Subtype.val <| by
        simp
      right_inv := fun b' ↦ Subtype.ext <| congrArg Subtype.val <| by
        simp }
  have hp0 : ∀ x : ↥(A ∪ B), p₀ (idxOf x) = T x.1 := fun x ↦ by
    simp [p₀, idxOf]
  have he_sign : ∀ x₁ x₂ x₃ : ↥(A ∪ B),
      Real.sign (stdPlaneOrientation.areaForm (x₂.1 -ᵥ x₁.1) (x₃.1 -ᵥ x₁.1)) =
        Real.sign (stdPlaneOrientation.areaForm ((e x₂).1 -ᵥ (e x₁).1) ((e x₃).1 -ᵥ (e x₁).1)) :=
    fun x₁ x₂ x₃ ↦ by
      have harea_eq := hp_area (idxOf x₁) (idxOf x₂) (idxOf x₃)
      rw [← he_val x₁, ← he_val x₂, ← he_val x₃, hp0 x₁, hp0 x₂, hp0 x₃, hTarea] at harea_eq
      exact harea_eq.symm
  refine ⟨A', B', eA, eB, e, fun x ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl, hprep,
    hprep.areSeparatedSets, ?_, he_sign, ?_⟩
  · rw [he_val x, ← hp0 x]
    exact hp_dist (idxOf x)
  · refine (EuclideanGeometry.avoidanceDefect_eq_of_same_areaForm_sign eA eB ?_ ?_).symm
    · intro a₁ a₂ b
      exact he_sign ⟨a₁.1, Finset.mem_union_left B a₁.2⟩
        ⟨a₂.1, Finset.mem_union_left B a₂.2⟩ ⟨b.1, Finset.mem_union_right A b.2⟩
    · intro b₁ b₂ a
      exact he_sign ⟨b₁.1, Finset.mem_union_right A b₁.2⟩
        ⟨b₂.1, Finset.mem_union_right A b₂.2⟩ ⟨a.1, Finset.mem_union_left B a.2⟩
  · intro x₁ x₂ x₃ x₄
    rw [sideTest_crossing, sideTest_crossing]
    exact and_congr
      (real_sign_mul_eq_of_sign_eq (he_sign x₁ x₂ x₃) (he_sign x₁ x₂ x₄))
      (real_sign_mul_eq_of_sign_eq (he_sign x₃ x₄ x₁) (he_sign x₃ x₄ x₂))

end GenericPreparation

end Papers.arxiv_2609_29449
