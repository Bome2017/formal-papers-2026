module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Richter-Gebert, "An almost trivial
   observation about the icosahedron", arXiv:2603.19827, https://arxiv.org/abs/2603.19827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.Regular.Basic
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.LinearAlgebra.Projectivization.AffineChart

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projectivization.Independence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CrossProduct

/-!
# Planar Pentagram Map, Homotheties, and Regular Pentagonal Configurations

Projective planar geometry (`ℙ ℝ (Fin 3 → ℝ)`), join and meet via `crossProduct`, the pentagram
map `P` on planar pentagons (`Polygon (EuclideanSpace ℝ (Fin 2)) 5`), homothety equivalence `~`,
and canonical regular pentagons and regular star pentagrams.

## Main declarations

* `toProj2`, `collinear_iff_det_eq_zero`, `mem_joinLine_toProj2_iff_collinear`: affine-to-projective
  planar embedding and determinant/cross-product characterization of collinearity and join lines.
* `NoThreeCollinearPoly`, `IsPentagramImage`, `IsPentagramImage.eq_of_noThreeCollinear`,
  `isPentagramImage_map_affineEquiv_iff`: the pentagram map `P` and its affine invariance.
* `IsHomothetic`, `homothetyAffineEquiv`, `isHomothetic_map_affineEquiv_iff`: homothety
  equivalence `~` between planar pentagons (nonzero scaling and translation).
* `IsAffineImagePoly`, `basis2AffineEquiv`: affine equivalence of planar pentagons and 2D affine
  frame normalization.
* `regularPentagon`, `regularPentagram`, `normPentagonPos`, `normPentagonNeg`: canonical regular
  pentagon and regular star pentagram together with their affine-normalized golden-ratio models.

## Source correspondence

* `Kepler.tex`, Section 3 (`Kepler.tex:278-280`), Section 4
  (`Kepler.tex:317-363`), Section 5 (`Kepler.tex:375-380`).
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2603_19827

/-! ### 1. Planar Projective Embedding, Cross-Product Join, and Collinearity -/

/-- Embeds `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) into `ℙ ℝ (Fin 3 → ℝ)` via `[x₀, x₁, 1]`. -/
noncomputable def toProj2 (x : EuclideanSpace ℝ (Fin 2)) : ℙ ℝ (Fin 3 → ℝ) :=
  (Projectivization.affineChart (2 : Fin 3)).symm x.ofLp

theorem toProj2_def (x : EuclideanSpace ℝ (Fin 2)) :
    toProj2 x = (Projectivization.affineChart (2 : Fin 3)).symm x.ofLp := by rfl

/-- Homogeneous vector `![x 0, x 1, 1]` of a point `x : EuclideanSpace ℝ (Fin 2)`. -/
def homVec2 (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![x 0, x 1, 1]

theorem homVec2_def (x : EuclideanSpace ℝ (Fin 2)) : homVec2 x = ![x 0, x 1, 1] := by rfl

@[simp]
theorem homVec2_zero (x : EuclideanSpace ℝ (Fin 2)) : homVec2 x 0 = x 0 := by rfl

@[simp]
theorem homVec2_one (x : EuclideanSpace ℝ (Fin 2)) : homVec2 x 1 = x 1 := by rfl

@[simp]
theorem homVec2_two (x : EuclideanSpace ℝ (Fin 2)) : homVec2 x 2 = 1 := by rfl

theorem homVec2_ne_zero (x : EuclideanSpace ℝ (Fin 2)) : homVec2 x ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  simp at h2

/-- `toProj2` sends `x` to `Projectivization.mk ℝ (homVec2 x) (homVec2_ne_zero x)`. -/
theorem toProj2_eq_mk (x : EuclideanSpace ℝ (Fin 2)) :
    toProj2 x = Projectivization.mk ℝ (homVec2 x) (homVec2_ne_zero x) := by
  rw [toProj2_def, Projectivization.affineChart_symm_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- `toProj2` is injective. -/
theorem toProj2_injective : Function.Injective toProj2 := by
  intro x y h
  have h' : Projectivization.affineChart (2 : Fin 3) (toProj2 x) =
      Projectivization.affineChart (2 : Fin 3) (toProj2 y) := congrArg _ h
  have hx : x.ofLp ∈ (Projectivization.affineChart (K := ℝ) (2 : Fin 3)).target := by
    rw [Projectivization.affineChart_target]; trivial
  have hy : y.ofLp ∈ (Projectivization.affineChart (K := ℝ) (2 : Fin 3)).target := by
    rw [Projectivization.affineChart_target]; trivial
  simp only [toProj2_def] at h'
  rw [(Projectivization.affineChart (2 : Fin 3)).right_inv hx,
    (Projectivization.affineChart (2 : Fin 3)).right_inv hy] at h'
  ext i
  exact congrFun h' i

/-- Three points in `ℝ²` are collinear if and only if the `3 × 3` determinant of their homogeneous
coordinates `![x 0, x 1, 1]` vanishes. -/
theorem collinear_iff_det_eq_zero (a b c : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      Matrix.det (Matrix.of ![homVec2 a, homVec2 b, homVec2 c]) = 0 := by
  have hdet_eq : Matrix.det (Matrix.of ![homVec2 a, homVec2 b, homVec2 c]) =
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
    simp [Matrix.det_fin_three]
    ring
  rw [hdet_eq, collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨p₀, v, hv⟩
    obtain ⟨ra, ha⟩ := hv a (by simp)
    obtain ⟨rb, hb⟩ := hv b (by simp)
    obtain ⟨rc, hc⟩ := hv c (by simp)
    have ha0 : a 0 = ra * v 0 + p₀ 0 := by
      simpa [vadd_eq_add] using congrFun (congrArg WithLp.ofLp ha) 0
    have ha1 : a 1 = ra * v 1 + p₀ 1 := by
      simpa [vadd_eq_add] using congrFun (congrArg WithLp.ofLp ha) 1
    have hb0 : b 0 = rb * v 0 + p₀ 0 := by
      simpa [vadd_eq_add] using congrFun (congrArg WithLp.ofLp hb) 0
    have hb1 : b 1 = rb * v 1 + p₀ 1 := by
      simpa [vadd_eq_add] using congrFun (congrArg WithLp.ofLp hb) 1
    have hc0 : c 0 = rc * v 0 + p₀ 0 := by
      simpa [vadd_eq_add] using congrFun (congrArg WithLp.ofLp hc) 0
    have hc1 : c 1 = rc * v 1 + p₀ 1 := by
      simpa [vadd_eq_add] using congrFun (congrArg WithLp.ofLp hc) 1
    rw [ha0, ha1, hb0, hb1, hc0, hc1]
    ring
  · intro hdet
    by_cases hab : b = a
    · refine ⟨a, c - a, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp <;> subst p
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hab]⟩
      · exact ⟨1, by simp⟩
    · have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hab
        rw [PiLp.ext_iff, Fin.forall_fin_two]
        exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
      refine ⟨a, b - a, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp <;> subst p
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · rcases hne with h0 | h1
        · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
          rw [PiLp.ext_iff, Fin.forall_fin_two]
          refine ⟨?_, ?_⟩
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [h0]
            ring
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [h0]
            linarith [hdet]
        · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
          rw [PiLp.ext_iff, Fin.forall_fin_two]
          refine ⟨?_, ?_⟩
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [h1]
            linarith [hdet]
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [h1]
            ring

private lemma collinear_image_affineEquiv_iff
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    Collinear ℝ (e '' s) ↔ Collinear ℝ s := by
  have imp (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      {t : Set (EuclideanSpace ℝ (Fin 2))} (ht : Collinear ℝ t) : Collinear ℝ (f '' t) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd] at ht ⊢
    obtain ⟨p₀, v, hv⟩ := ht
    refine ⟨f p₀, f.linear v, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨r, rfl⟩ := hv p hp
    exact ⟨r, by rw [f.map_vadd, LinearEquiv.map_smul]⟩
  refine ⟨fun h ↦ ?_, imp e⟩
  have h' := imp e.symm h
  rwa [Set.image_image, show (fun x ↦ e.symm (e x)) = id by ext x; simp, Set.image_id] at h'

/-- A point `Projectivization.mk ℝ w hw` lies on `joinLine (mk ℝ u hu) (mk ℝ v hv)` (for distinct
projective points) if and only if `w ⬝ᵥ (u ⨯₃ v) = 0`. -/
theorem mk_mem_joinLine_iff_dot_cross {u v w : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv) :
    Projectivization.mk ℝ w hw ∈
        Projectivization.joinLine (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) ↔
      w ⬝ᵥ (u ⨯₃ v) = 0 := by
  have hli : LinearIndependent ℝ ![u, v] := by
    rwa [← Projectivization.independent_mk_iff_LinearIndependent hu hv,
      Projectivization.independent_pair_iff_ne]
  rw [← Projectivization.Subspace.mem_submodule_iff _ hw, Projectivization.submodule_joinLine,
    Projectivization.submodule_mk, Projectivization.submodule_mk,
    ← Submodule.span_union, Set.singleton_union]
  exact (TauCeti.triple_product_eq_zero_iff_mem_span_pair hli).symm

/-- `toProj2 x` lies on `joinLine (toProj2 a) (toProj2 b)` (for `a ≠ b`) iff `a, b, x` are
collinear. -/
theorem mem_joinLine_toProj2_iff_collinear {a b x : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    toProj2 x ∈ Projectivization.joinLine (toProj2 a) (toProj2 b) ↔
      Collinear ℝ ({a, b, x} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hpa : toProj2 a = Projectivization.mk ℝ (homVec2 a) (homVec2_ne_zero a) := toProj2_eq_mk a
  have hpb : toProj2 b = Projectivization.mk ℝ (homVec2 b) (homVec2_ne_zero b) := toProj2_eq_mk b
  have hpx : toProj2 x = Projectivization.mk ℝ (homVec2 x) (homVec2_ne_zero x) := toProj2_eq_mk x
  have hpab : Projectivization.mk ℝ (homVec2 a) (homVec2_ne_zero a) ≠
      Projectivization.mk ℝ (homVec2 b) (homVec2_ne_zero b) := by
    intro h
    exact hab (toProj2_injective (by rw [hpa, hpb, h]))
  have htp : homVec2 x ⬝ᵥ (homVec2 a ⨯₃ homVec2 b) =
      (Matrix.of ![homVec2 a, homVec2 b, homVec2 x]).det := by
    rw [triple_product_permutation, triple_product_eq_det]; rfl
  rw [hpa, hpb, hpx, mk_mem_joinLine_iff_dot_cross _ _ _ hpab, collinear_iff_det_eq_zero, htp]

/-- `toProj2 x` lies on the degenerate join `joinLine (toProj2 a) (toProj2 a)` iff `x = a`. -/
theorem mem_joinLine_toProj2_self_iff (a x : EuclideanSpace ℝ (Fin 2)) :
    toProj2 x ∈ Projectivization.joinLine (toProj2 a) (toProj2 a) ↔ x = a := by
  rw [toProj2_eq_mk x, toProj2_eq_mk a,
    ← Projectivization.Subspace.mem_submodule_iff _ (homVec2_ne_zero x),
    Projectivization.submodule_joinLine, sup_idem, Projectivization.submodule_mk,
    ← Projectivization.mk_eq_mk_iff_mem_span (homVec2_ne_zero x) (homVec2_ne_zero a),
    ← toProj2_eq_mk x, ← toProj2_eq_mk a, toProj2_injective.eq_iff]

/-- Membership in `joinLine (toProj2 a) (toProj2 b)` is preserved by affine equivalences of `ℝ²`. -/
theorem mem_joinLine_toProj2_map_affineEquiv_iff
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (a b c : EuclideanSpace ℝ (Fin 2)) :
    toProj2 (e c) ∈ Projectivization.joinLine (toProj2 (e a)) (toProj2 (e b)) ↔
      toProj2 c ∈ Projectivization.joinLine (toProj2 a) (toProj2 b) := by
  by_cases hab : a = b
  · subst hab
    rw [mem_joinLine_toProj2_self_iff, mem_joinLine_toProj2_self_iff, e.injective.eq_iff]
  · rw [mem_joinLine_toProj2_iff_collinear (e.injective.ne hab),
      mem_joinLine_toProj2_iff_collinear hab]
    have himg : ({e a, e b, e c} : Set (EuclideanSpace ℝ (Fin 2))) =
        e '' ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext z; simp
    rw [himg, collinear_image_affineEquiv_iff]

/-- A vector `w ≠ 0` orthogonal to two linearly independent vectors `l₁, l₂ : Fin 3 → ℝ` defines
the projective point `mk ℝ (l₁ ⨯₃ l₂) _`. -/
theorem mk_eq_cross_of_dot_eq_zero {l₁ l₂ w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hl : l₁ ⨯₃ l₂ ≠ 0) (h1 : w ⬝ᵥ l₁ = 0) (h2 : w ⬝ᵥ l₂ = 0) :
    Projectivization.mk ℝ w hw = Projectivization.mk ℝ (l₁ ⨯₃ l₂) hl := by
  have hcross : (l₁ ⨯₃ l₂) ⨯₃ w = 0 := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm l₁ w, h1, dotProduct_comm l₂ w, h2,
      zero_smul, zero_smul, sub_self]
  have hnotli : ¬ LinearIndependent ℝ ![l₁ ⨯₃ l₂, w] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent]
    simp [hcross]
  rw [← Projectivization.independent_mk_iff_LinearIndependent hl hw,
    Projectivization.independent_pair_iff_ne] at hnotli
  push Not at hnotli
  exact hnotli.symm

/-! ### 2. The Pentagram Map `P` -/

/-- No three vertices of a planar pentagon are collinear. -/
def NoThreeCollinearPoly (X : Polygon (EuclideanSpace ℝ (Fin 2)) 5) : Prop :=
  ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
    ¬ Collinear ℝ ({X i, X j, X k} : Set (EuclideanSpace ℝ (Fin 2)))

theorem noThreeCollinearPoly_iff (X : Polygon (EuclideanSpace ℝ (Fin 2)) 5) :
    NoThreeCollinearPoly X ↔ ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      ¬ Collinear ℝ ({X i, X j, X k} : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

/-- All vertices of a pentagon satisfying `NoThreeCollinearPoly` are pairwise distinct. -/
theorem NoThreeCollinearPoly.injective {X : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hX : NoThreeCollinearPoly X) : Function.Injective X := by
  intro i j hij
  by_contra hne
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 5, k ≠ i ∧ k ≠ j := by
    clear hij hX X
    decide +revert
  apply hX i j k hne hki.symm hkj.symm
  rw [hij]
  simpa only [Set.pair_eq_singleton, Set.insert_eq_of_mem (Set.mem_insert _ _)] using
    collinear_pair ℝ (X j) (X k)

/-- `NoThreeCollinearPoly` is invariant under affine equivalences. -/
theorem noThreeCollinearPoly_map_iff {X : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    NoThreeCollinearPoly (X.map e) ↔ NoThreeCollinearPoly X := by
  simp only [NoThreeCollinearPoly, Polygon.map_apply]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun k ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  have himg : ({e (X i), e (X j), e (X k)} : Set (EuclideanSpace ℝ (Fin 2))) =
      e '' ({X i, X j, X k} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext z; simp
  rw [himg, collinear_image_affineEquiv_iff]

/-- `Q` is the pentagram map image `P(X)` of `X` (`Kepler.tex:321`): for each `i : Fin 5`,
`Q i` lies on the intersection of the diagonals `(X (i + 1) ∨ X (i + 3))` and
`(X (i + 4) ∨ X (i + 2))`. -/
def IsPentagramImage (X Q : Polygon (EuclideanSpace ℝ (Fin 2)) 5) : Prop :=
  ∀ i : Fin 5,
    toProj2 (Q i) ∈ Projectivization.joinLine (toProj2 (X (i + 1))) (toProj2 (X (i + 3))) ∧
    toProj2 (Q i) ∈ Projectivization.joinLine (toProj2 (X (i + 4))) (toProj2 (X (i + 2)))

theorem isPentagramImage_iff (X Q : Polygon (EuclideanSpace ℝ (Fin 2)) 5) :
    IsPentagramImage X Q ↔ ∀ i : Fin 5,
      toProj2 (Q i) ∈ Projectivization.joinLine (toProj2 (X (i + 1))) (toProj2 (X (i + 3))) ∧
      toProj2 (Q i) ∈ Projectivization.joinLine (toProj2 (X (i + 4))) (toProj2 (X (i + 2))) := by
  rfl

private lemma fin5_diag_ne (i : Fin 5) :
    i + 1 ≠ i + 3 ∧ i + 4 ≠ i + 2 ∧ i + 1 ≠ i + 4 ∧ i + 3 ≠ i + 4 := by
  decide +revert

/-- Under `NoThreeCollinearPoly X`, the pentagram image `Q` of `X` is uniquely determined. -/
theorem IsPentagramImage.eq_of_noThreeCollinear {X Q₁ Q₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hX : NoThreeCollinearPoly X) (hQ₁ : IsPentagramImage X Q₁) (hQ₂ : IsPentagramImage X Q₂) :
    Q₁ = Q₂ := by
  apply Polygon.ext
  intro i
  have hinj := hX.injective
  obtain ⟨hi13_idx, hi42_idx, hi14_idx, hi34_idx⟩ := fin5_diag_ne i
  have hi13 : X (i + 1) ≠ X (i + 3) := hinj.ne hi13_idx
  have hi42 : X (i + 4) ≠ X (i + 2) := hinj.ne hi42_idx
  have h1 := (hQ₁ i).1
  have h2 := (hQ₁ i).2
  have g1 := (hQ₂ i).1
  have g2 := (hQ₂ i).2
  have hmk13 : Projectivization.mk ℝ (homVec2 (X (i + 1))) (homVec2_ne_zero _) ≠
      Projectivization.mk ℝ (homVec2 (X (i + 3))) (homVec2_ne_zero _) := by
    intro he; exact hi13 (toProj2_injective (by rw [toProj2_eq_mk, toProj2_eq_mk, he]))
  have hmk42 : Projectivization.mk ℝ (homVec2 (X (i + 4))) (homVec2_ne_zero _) ≠
      Projectivization.mk ℝ (homVec2 (X (i + 2))) (homVec2_ne_zero _) := by
    intro he; exact hi42 (toProj2_injective (by rw [toProj2_eq_mk, toProj2_eq_mk, he]))
  rw [toProj2_eq_mk, toProj2_eq_mk, toProj2_eq_mk,
    mk_mem_joinLine_iff_dot_cross _ _ _ hmk13] at h1 g1
  rw [toProj2_eq_mk, toProj2_eq_mk, toProj2_eq_mk,
    mk_mem_joinLine_iff_dot_cross _ _ _ hmk42] at h2 g2
  have hl1_ne : homVec2 (X (i + 1)) ⨯₃ homVec2 (X (i + 3)) ≠ 0 := by
    rw [crossProduct_ne_zero_iff_linearIndependent,
      ← Projectivization.independent_mk_iff_LinearIndependent
        (homVec2_ne_zero _) (homVec2_ne_zero _),
      Projectivization.independent_pair_iff_ne]
    exact hmk13
  have hl2_ne : homVec2 (X (i + 4)) ⨯₃ homVec2 (X (i + 2)) ≠ 0 := by
    rw [crossProduct_ne_zero_iff_linearIndependent,
      ← Projectivization.independent_mk_iff_LinearIndependent
        (homVec2_ne_zero _) (homVec2_ne_zero _),
      Projectivization.independent_pair_iff_ne]
    exact hmk42
  have hlne : (homVec2 (X (i + 1)) ⨯₃ homVec2 (X (i + 3))) ⨯₃
      (homVec2 (X (i + 4)) ⨯₃ homVec2 (X (i + 2))) ≠ 0 := by
    rw [crossProduct_ne_zero_iff_linearIndependent]
    by_contra hnot
    rw [← Projectivization.independent_mk_iff_LinearIndependent hl1_ne hl2_ne,
      Projectivization.independent_pair_iff_ne] at hnot
    push Not at hnot
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 hnot
    have hdot : homVec2 (X (i + 4)) ⬝ᵥ (homVec2 (X (i + 1)) ⨯₃ homVec2 (X (i + 3))) = 0 := by
      rw [← hc, dotProduct_smul, dot_self_cross, smul_zero]
    have hcol :
        Collinear ℝ ({X (i + 1), X (i + 3), X (i + 4)} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have htp : homVec2 (X (i + 4)) ⬝ᵥ (homVec2 (X (i + 1)) ⨯₃ homVec2 (X (i + 3))) =
          (Matrix.of ![homVec2 (X (i + 1)), homVec2 (X (i + 3)), homVec2 (X (i + 4))]).det := by
        rw [triple_product_permutation, triple_product_eq_det]; rfl
      rw [collinear_iff_det_eq_zero, ← htp]
      exact hdot
    exact hX (i + 1) (i + 3) (i + 4) hi13_idx hi14_idx hi34_idx hcol
  have hmk1 := mk_eq_cross_of_dot_eq_zero (homVec2_ne_zero (Q₁ i)) hlne h1 h2
  have hmk2 := mk_eq_cross_of_dot_eq_zero (homVec2_ne_zero (Q₂ i)) hlne g1 g2
  exact toProj2_injective (by rw [toProj2_eq_mk, toProj2_eq_mk, hmk1, hmk2])

/-- Affine equivalences preserve `IsPentagramImage`. -/
theorem isPentagramImage_map_affineEquiv_iff {X Q : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsPentagramImage (X.map e) (Q.map e) ↔ IsPentagramImage X Q := by
  simp only [IsPentagramImage, Polygon.map_apply, mem_joinLine_toProj2_map_affineEquiv_iff]

/-! ### 3. Homothety Equivalence `~` and Affine Polygon Equivalence -/

/-- Planar homothety `x ↦ c • x + v` (`c ≠ 0`) packaged as an affine equivalence of `ℝ²`. -/
noncomputable def homothetyAffineEquiv {c : ℝ} (hc : c ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := c • x + v
  invFun y := c⁻¹ • (y - v)
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ hc]
  right_inv y := by simp [smul_smul, mul_inv_cancel₀ hc]
  linear := Units.mk0 c hc • LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  map_vadd' p u := by
    change c • (u + p) + v = (Units.mk0 c hc • LinearEquiv.refl ℝ _) u + (c • p + v)
    simp only [LinearEquiv.smul_apply, LinearEquiv.refl_apply, Units.val_mk0, smul_add]
    abel

@[simp]
theorem homothetyAffineEquiv_apply {c : ℝ} (hc : c ≠ 0) (v x : EuclideanSpace ℝ (Fin 2)) :
    homothetyAffineEquiv hc v x = c • x + v := by rfl

@[simp]
theorem homothetyAffineEquiv_symm_apply {c : ℝ} (hc : c ≠ 0) (v y : EuclideanSpace ℝ (Fin 2)) :
    (homothetyAffineEquiv hc v).symm y = c⁻¹ • (y - v) := by rfl

/-- `Y` is homothetic to `X` (`Y ~ X`, `Kepler.tex:188, 323`): `Y` arises from `X` by nonzero
scaling and translation `x ↦ c • x + v` (`c ≠ 0`). -/
def IsHomothetic (Y X : Polygon (EuclideanSpace ℝ (Fin 2)) 5) : Prop :=
  ∃ (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)), c ≠ 0 ∧ ∀ i : Fin 5, Y i = c • X i + v

theorem isHomothetic_iff (Y X : Polygon (EuclideanSpace ℝ (Fin 2)) 5) :
    IsHomothetic Y X ↔
      ∃ (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)), c ≠ 0 ∧ ∀ i : Fin 5, Y i = c • X i + v := by rfl

theorem IsHomothetic.refl (X : Polygon (EuclideanSpace ℝ (Fin 2)) 5) : IsHomothetic X X :=
  ⟨1, 0, one_ne_zero, fun i ↦ by simp⟩

theorem IsHomothetic.symm {Y X : Polygon (EuclideanSpace ℝ (Fin 2)) 5} (h : IsHomothetic Y X) :
    IsHomothetic X Y := by
  obtain ⟨c, v, hc, hYX⟩ := h
  refine ⟨c⁻¹, -(c⁻¹ • v), inv_ne_zero hc, fun i ↦ ?_⟩
  rw [hYX i, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
  abel

theorem IsHomothetic.trans {Z Y X : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hZY : IsHomothetic Z Y) (hYX : IsHomothetic Y X) : IsHomothetic Z X := by
  obtain ⟨c₁, v₁, hc₁, h1⟩ := hZY
  obtain ⟨c₂, v₂, hc₂, h2⟩ := hYX
  refine ⟨c₁ * c₂, c₁ • v₂ + v₁, mul_ne_zero hc₁ hc₂, fun i ↦ ?_⟩
  rw [h1 i, h2 i, smul_add, smul_smul, add_assoc]

/-- Conjugating by any affine equivalence of `ℝ²` preserves `IsHomothetic`, because scalar
multiplications lie in the center of `GL(2, ℝ)`. -/
theorem isHomothetic_map_affineEquiv_iff {Y X : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsHomothetic (Y.map e) (X.map e) ↔ IsHomothetic Y X := by
  have hdecomp (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (p : EuclideanSpace ℝ (Fin 2)) : f p = f.linear p + f 0 := by
    have hp : p = p +ᵥ (0 : EuclideanSpace ℝ (Fin 2)) := by rw [vadd_eq_add, add_zero]
    conv_lhs => rw [hp]
    rw [f.map_vadd, vadd_eq_add]
  have imp (g : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      {A B : Polygon (EuclideanSpace ℝ (Fin 2)) 5} (hAB : IsHomothetic A B) :
      IsHomothetic (A.map g) (B.map g) := by
    obtain ⟨c, v, hc, h⟩ := hAB
    refine ⟨c, g.linear v + (1 - c) • g 0, hc, fun i ↦ ?_⟩
    rw [Polygon.map_apply, Polygon.map_apply, h i, hdecomp g (c • B i + v), hdecomp g (B i),
      map_add, map_smul]
    module
  refine ⟨fun h ↦ ?_, imp e⟩
  have h' := imp e.symm h
  have hY : (Y.map e).map e.symm = Y := by
    rw [Polygon.ext_iff]; intro i; rw [Polygon.map_apply, Polygon.map_apply, e.symm_apply_apply]
  have hX : (X.map e).map e.symm = X := by
    rw [Polygon.ext_iff]; intro i; rw [Polygon.map_apply, Polygon.map_apply, e.symm_apply_apply]
  rwa [hY, hX] at h'

/-- Two planar pentagons are affinely equivalent if an affine equivalence of `ℝ²` sends one to the
other. -/
def IsAffineImagePoly (X Y : Polygon (EuclideanSpace ℝ (Fin 2)) 5) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2), X = Y.map e

theorem isAffineImagePoly_iff (X Y : Polygon (EuclideanSpace ℝ (Fin 2)) 5) :
    IsAffineImagePoly X Y ↔
      ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2), X = Y.map e := by rfl

theorem IsAffineImagePoly.refl (X : Polygon (EuclideanSpace ℝ (Fin 2)) 5) :
    IsAffineImagePoly X X :=
  ⟨AffineEquiv.refl ℝ _, by rw [Polygon.ext_iff]; intro i; simp⟩

theorem IsAffineImagePoly.symm {X Y : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (h : IsAffineImagePoly X Y) : IsAffineImagePoly Y X := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e.symm, by
    rw [Polygon.ext_iff]; intro i; rw [Polygon.map_apply, Polygon.map_apply, e.symm_apply_apply]⟩

theorem IsAffineImagePoly.trans {X Y Z : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hXY : IsAffineImagePoly X Y) (hYZ : IsAffineImagePoly Y Z) : IsAffineImagePoly X Z := by
  obtain ⟨e₁, rfl⟩ := hXY
  obtain ⟨e₂, rfl⟩ := hYZ
  exact ⟨e₂.trans e₁, by rw [Polygon.ext_iff]; intro i; simp⟩

/-- Explicit affine equivalence of `ℝ²` sending `(0, 0) ↦ p₀`, `(1, 0) ↦ p₀ + u₁`, and
`(0, 1) ↦ p₀ + u₄` for linearly independent `u₁, u₄ : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def basis2AffineEquiv (p₀ u₁ u₄ : EuclideanSpace ℝ (Fin 2))
    (hd : u₁ 0 * u₄ 1 - u₁ 1 * u₄ 0 ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := by
  let d : ℝ := u₁ 0 * u₄ 1 - u₁ 1 * u₄ 0
  have hd0 : d ≠ 0 := hd
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ y 0 • u₁ + y 1 • u₄
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_smul, smul_add]
      invFun := fun x ↦ !₂[(u₄ 1 * x 0 - u₄ 0 * x 1) / d, (-u₁ 1 * x 0 + u₁ 0 * x 1) / d]
      left_inv := fun y ↦ by
        rw [PiLp.ext_iff, Fin.forall_fin_two]
        refine ⟨?_, ?_⟩ <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul] <;>
          (rw [div_eq_iff hd0]; dsimp only [d]; ring)
      right_inv := fun x ↦ by
        rw [PiLp.ext_iff, Fin.forall_fin_two]
        refine ⟨?_, ?_⟩ <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;>
          (rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd0]
           dsimp only [d]; ring) }
  exact
    { toFun := fun y ↦ p₀ + L y
      invFun := fun x ↦ L.symm (x - p₀)
      left_inv := fun y ↦ by simp
      right_inv := fun x ↦ by simp
      linear := L
      map_vadd' := fun p v ↦ by
        change p₀ + L (v + p) = L v + (p₀ + L p)
        rw [map_add]
        abel }

@[simp]
theorem basis2AffineEquiv_apply (p₀ u₁ u₄ : EuclideanSpace ℝ (Fin 2))
    (hd : u₁ 0 * u₄ 1 - u₁ 1 * u₄ 0 ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    basis2AffineEquiv p₀ u₁ u₄ hd y = p₀ + (y 0 • u₁ + y 1 • u₄) := by rfl

/-! ### 4. Canonical Regular Pentagon, Regular Star Pentagram, and Normalized Models -/

/-- Canonical unit regular pentagon in `ℝ²` (`Polygon.regular 5 0 1 0`). -/
noncomputable def regularPentagon : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  Polygon.regular 5 0 1 0

theorem regularPentagon_def : regularPentagon = Polygon.regular 5 0 1 0 := by rfl

theorem regularPentagon_apply_zero (k : Fin 5) :
    regularPentagon k 0 = Real.cos (2 * Real.pi * (k : ℕ) / 5) := by
  simp [regularPentagon_def]

theorem regularPentagon_apply_one (k : Fin 5) :
    regularPentagon k 1 = Real.sin (2 * Real.pi * (k : ℕ) / 5) := by
  simp [regularPentagon_def]

local instance instFactFinrankEuclideanFin2 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- `regularPentagon` is a regular 5-gon in the standard planar orientation. -/
theorem isRegular_regularPentagon :
    regularPentagon.IsRegular EuclideanGeometry.stdPlaneOrientation := by
  rw [regularPentagon_def]
  exact Polygon.isRegular_regular 5 0 zero_le_one 0

/-- `regularPentagon` is equilateral. -/
theorem isEquilateral_regularPentagon : regularPentagon.IsEquilateral := by
  rw [regularPentagon_def]
  exact Polygon.isEquilateral_regular 5 0 1 0

/-- Canonical unit regular star pentagram in `ℝ²`, stepping by `2 * k` around the unit circle
(`Kepler.tex:278-280`). -/
noncomputable def regularPentagram : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨fun k ↦ Polygon.regular 5 0 1 0 (2 * k)⟩

theorem regularPentagram_def :
    regularPentagram = ⟨fun k ↦ Polygon.regular 5 0 1 0 (2 * k)⟩ := by rfl

@[simp]
theorem regularPentagram_apply (k : Fin 5) :
    regularPentagram k = regularPentagon (2 * k) := by rfl

/-- Normalized affine model of the regular pentagon with affine basis `(0, 0), (1, 0), (0, 1)` at
indices `0, 1, 4` and remaining vertices `(φ, 1), (1, φ)`. -/
noncomputable def normPentagonPos : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[Real.goldenRatio, 1], !₂[1, Real.goldenRatio], !₂[0, 1]]⟩

@[simp] theorem normPentagonPos_zero : normPentagonPos 0 = !₂[0, 0] := by rfl
@[simp] theorem normPentagonPos_one : normPentagonPos 1 = !₂[1, 0] := by rfl
@[simp] theorem normPentagonPos_two : normPentagonPos 2 = !₂[Real.goldenRatio, 1] := by rfl
@[simp] theorem normPentagonPos_three : normPentagonPos 3 = !₂[1, Real.goldenRatio] := by rfl
@[simp] theorem normPentagonPos_four : normPentagonPos 4 = !₂[0, 1] := by rfl

/-- Normalized affine model of the regular star pentagram with affine basis `(0, 0), (1, 0), (0, 1)`
at indices `0, 1, 4` and remaining vertices `(1 - φ, 1), (1, 1 - φ)` (`ψ = Real.goldenConj`). -/
noncomputable def normPentagonNeg : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[Real.goldenConj, 1], !₂[1, Real.goldenConj], !₂[0, 1]]⟩

@[simp] theorem normPentagonNeg_zero : normPentagonNeg 0 = !₂[0, 0] := by rfl
@[simp] theorem normPentagonNeg_one : normPentagonNeg 1 = !₂[1, 0] := by rfl
@[simp] theorem normPentagonNeg_two : normPentagonNeg 2 = !₂[Real.goldenConj, 1] := by rfl
@[simp] theorem normPentagonNeg_three : normPentagonNeg 3 = !₂[1, Real.goldenConj] := by rfl
@[simp] theorem normPentagonNeg_four : normPentagonNeg 4 = !₂[0, 1] := by rfl

private lemma cos_two_pi_div_five_eq : Real.cos (2 * Real.pi / 5) = (√5 - 1) / 4 := by
  have h : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma cos_four_pi_div_five_eq : Real.cos (4 * Real.pi / 5) = -(√5 + 1) / 4 := by
  have h : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
  rw [h, Real.cos_two_mul, cos_two_pi_div_five_eq]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma sin_four_pi_div_five_eq :
    Real.sin (4 * Real.pi / 5) = (√5 - 1) / 2 * Real.sin (2 * Real.pi / 5) := by
  have h : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
  rw [h, Real.sin_two_mul, cos_two_pi_div_five_eq]
  ring

private lemma sin_two_pi_div_five_pos : 0 < Real.sin (2 * Real.pi / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma regPent_zero : regularPentagon 0 = !₂[1, 0] := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  simp [regularPentagon_apply_zero, regularPentagon_apply_one]

private lemma regPent_one :
    regularPentagon 1 = !₂[(√5 - 1) / 4, Real.sin (2 * Real.pi / 5)] := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  simp [regularPentagon_apply_zero, regularPentagon_apply_one, cos_two_pi_div_five_eq]

private lemma regPent_two :
    regularPentagon 2 =
      !₂[-(√5 + 1) / 4, (√5 - 1) / 2 * Real.sin (2 * Real.pi / 5)] := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  simp only [regularPentagon_apply_zero, regularPentagon_apply_one, Fin.val_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (2 * Real.pi * (2 : ℕ) / 5 : ℝ) = 4 * Real.pi / 5 by push_cast; ring,
    cos_four_pi_div_five_eq, sin_four_pi_div_five_eq]
  exact ⟨rfl, rfl⟩

private lemma regPent_three :
    regularPentagon 3 =
      !₂[-(√5 + 1) / 4, -((√5 - 1) / 2 * Real.sin (2 * Real.pi / 5))] := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  simp only [regularPentagon_apply_zero, regularPentagon_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change Real.cos (2 * Real.pi * (3 : ℕ) / 5) = -(√5 + 1) / 4 ∧
    Real.sin (2 * Real.pi * (3 : ℕ) / 5) = -((√5 - 1) / 2 * Real.sin (2 * Real.pi / 5))
  rw [show (2 * Real.pi * (3 : ℕ) / 5 : ℝ) = 2 * Real.pi - 4 * Real.pi / 5 by push_cast; ring,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, cos_four_pi_div_five_eq, sin_four_pi_div_five_eq]
  exact ⟨rfl, rfl⟩

private lemma regPent_four :
    regularPentagon 4 = !₂[(√5 - 1) / 4, -Real.sin (2 * Real.pi / 5)] := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  simp only [regularPentagon_apply_zero, regularPentagon_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change Real.cos (2 * Real.pi * (4 : ℕ) / 5) = (√5 - 1) / 4 ∧
    Real.sin (2 * Real.pi * (4 : ℕ) / 5) = -Real.sin (2 * Real.pi / 5)
  rw [show (2 * Real.pi * (4 : ℕ) / 5 : ℝ) = 2 * Real.pi - 2 * Real.pi / 5 by push_cast; ring,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, cos_two_pi_div_five_eq]
  exact ⟨rfl, rfl⟩

private lemma regularPentagon_det_one_four_ne_zero :
    (regularPentagon 1 - regularPentagon 0) 0 * (regularPentagon 4 - regularPentagon 0) 1 -
      (regularPentagon 1 - regularPentagon 0) 1 * (regularPentagon 4 - regularPentagon 0) 0 ≠
        0 := by
  rw [regPent_zero, regPent_one, regPent_four]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs := sin_two_pi_div_five_pos
  have h5lt : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

private lemma regularPentagon_vec_two :
    regularPentagon 2 - regularPentagon 0 =
      Real.goldenRatio • (regularPentagon 1 - regularPentagon 0) +
        (regularPentagon 4 - regularPentagon 0) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [regPent_zero, regPent_one, regPent_two, regPent_four, PiLp.ext_iff, Fin.forall_fin_two]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.goldenRatio]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma regularPentagon_vec_three :
    regularPentagon 3 - regularPentagon 0 =
      (regularPentagon 1 - regularPentagon 0) +
        Real.goldenRatio • (regularPentagon 4 - regularPentagon 0) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [regPent_zero, regPent_one, regPent_three, regPent_four, PiLp.ext_iff, Fin.forall_fin_two]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.goldenRatio]
  exact ⟨by nlinarith, by nlinarith⟩

/-- `normPentagonPos` is an affine image of `regularPentagon`. -/
theorem isAffineImagePoly_normPentagonPos_regularPentagon :
    IsAffineImagePoly normPentagonPos regularPentagon := by
  apply IsAffineImagePoly.symm
  set p₀ := regularPentagon 0
  set u₁ := regularPentagon 1 - p₀
  set u₄ := regularPentagon 4 - p₀
  refine ⟨basis2AffineEquiv p₀ u₁ u₄ regularPentagon_det_one_four_ne_zero, ?_⟩
  rw [Polygon.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  refine ⟨by simp [p₀], ⟨by simp [p₀, u₁], ⟨?_, ⟨?_, by simp [p₀, u₄]⟩⟩⟩⟩
  · change regularPentagon 2 = (normPentagonPos.map (basis2AffineEquiv p₀ u₁ u₄ _)) 2
    simp only [Polygon.map_apply, normPentagonPos_two, basis2AffineEquiv_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    rw [← regularPentagon_vec_two]
    abel
  · change regularPentagon 3 = (normPentagonPos.map (basis2AffineEquiv p₀ u₁ u₄ _)) 3
    simp only [Polygon.map_apply, normPentagonPos_three, basis2AffineEquiv_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    rw [← regularPentagon_vec_three]
    abel

/-- `normPentagonNeg` is an affine image of `regularPentagram`. -/
theorem isAffineImagePoly_normPentagonNeg_regularPentagram :
    IsAffineImagePoly normPentagonNeg regularPentagram := by
  apply IsAffineImagePoly.symm
  set p₀ := regularPentagram 0
  set w₁ := regularPentagram 1 - p₀
  set w₄ := regularPentagram 4 - p₀
  set u₁ := regularPentagon 1 - regularPentagon 0
  set u₄ := regularPentagon 4 - regularPentagon 0
  have hw1 : w₁ = Real.goldenRatio • u₁ + u₄ := by
    simpa [w₁, p₀, u₁, u₄, show (2 * (1 : Fin 5) : Fin 5) = 2 by decide] using
      regularPentagon_vec_two
  have hw4 : w₄ = u₁ + Real.goldenRatio • u₄ := by
    simpa [w₄, p₀, u₁, u₄, show (2 * (4 : Fin 5) : Fin 5) = 3 by decide] using
      regularPentagon_vec_three
  have hd : w₁ 0 * w₄ 1 - w₁ 1 * w₄ 0 ≠ 0 := by
    have hrel : w₁ 0 * w₄ 1 - w₁ 1 * w₄ 0 =
        (Real.goldenRatio ^ 2 - 1) * (u₁ 0 * u₄ 1 - u₁ 1 * u₄ 0) := by
      simp only [hw1, hw4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hrel, Real.goldenRatio_sq]
    exact mul_ne_zero (by linarith [Real.goldenRatio_pos]) regularPentagon_det_one_four_ne_zero
  have hmul : Real.goldenConj * Real.goldenRatio = -1 := Real.goldenConj_mul_goldenRatio
  have hadd : Real.goldenConj + Real.goldenRatio = 1 := by
    rw [Real.goldenConj, Real.goldenRatio]; ring
  have hw2 : regularPentagram 2 - p₀ = Real.goldenConj • w₁ + w₄ := by
    have h2 : regularPentagram 2 - p₀ = u₄ := by
      simp [p₀, u₄, show (2 * (2 : Fin 5) : Fin 5) = 4 by decide]
    rw [h2, hw1, hw4, smul_add, smul_smul, hmul]
    rw [PiLp.ext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · linear_combination -u₄ 0 * hadd
    · linear_combination -u₄ 1 * hadd
  have hw3 : regularPentagram 3 - p₀ = w₁ + Real.goldenConj • w₄ := by
    have h3 : regularPentagram 3 - p₀ = u₁ := by
      simp [p₀, u₁, show (2 * (3 : Fin 5) : Fin 5) = 1 by decide]
    rw [h3, hw1, hw4, smul_add, smul_smul, hmul]
    rw [PiLp.ext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · linear_combination -u₁ 0 * hadd
    · linear_combination -u₁ 1 * hadd
  refine ⟨basis2AffineEquiv p₀ w₁ w₄ hd, ?_⟩
  rw [Polygon.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  refine ⟨by simp [p₀], ⟨by simp [p₀, w₁], ⟨?_, ⟨?_, by simp [p₀, w₄]⟩⟩⟩⟩
  · change regularPentagram 2 = (normPentagonNeg.map (basis2AffineEquiv p₀ w₁ w₄ hd)) 2
    simp only [Polygon.map_apply, normPentagonNeg_two, basis2AffineEquiv_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    rw [← hw2]
    abel
  · change regularPentagram 3 = (normPentagonNeg.map (basis2AffineEquiv p₀ w₁ w₄ hd)) 3
    simp only [Polygon.map_apply, normPentagonNeg_three, basis2AffineEquiv_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    rw [← hw3]
    abel

end Papers.arxiv_2603_19827

end
