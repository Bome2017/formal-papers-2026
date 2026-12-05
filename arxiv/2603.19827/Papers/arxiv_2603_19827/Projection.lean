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

public import Papers.arxiv_2603_19827.Configuration
public import Papers.arxiv_2603_19827.PentagramMap

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective Invariance, Parallel Normalization, and Central Projections to the Pentagram Map

Projective invariance under `PGL(4, ℝ)`, normalization moving `A ∩ B` to infinity (`A = {z = 0}`,
`B = {z = 1}`), central projections through `o0` and `u0`, and Theorem 3 (`P²(X) ~ X`) from Jürgen
Richter-Gebert's *An almost trivial observation about the icosahedron* (`arXiv:2603.19827`).

## Main declarations

* `finrank_span_homVec3_image`, `ProjectivelyEquiv.*`, `projectivelyEquiv_comp_affineEquiv`.
* `IsHorizontalNormalized`, `upperPentagon`, `lowerPentagon`, `not_mem_over_inter_under`,
  `exists_horizontalNormalized_of_realization`, `exists_parallel_planes_of_realization`.
* `projThroughO0`, `projThroughU0`, `iterated_pentagram_homothetic_of_horizontalNormalized`,
  `iterated_pentagram_homothetic_of_parallel`.

## Source correspondence

* `Kepler.tex`, Section 4 (`Kepler.tex:293-328`, Theorem 3).
-/

public section

open scoped Affine LinearAlgebra.Projectivization MatrixGroups InnerProductSpace Matrix

namespace Papers.arxiv_2603_19827

local notation "Vec3" => EuclideanSpace ℝ (Fin 3)
local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
private abbrev InPentagon (m : Fin 12) (w : IcoVertex) : Prop := ∃ j, pentagonTuple m j = w

/-! ### 1. Projective Invariance under `ProjectivelyEquiv` -/

private def embedVec3 : Vec3 →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v 0, v 1, v 2, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
private lemma embedVec3_injective : Function.Injective embedVec3 := fun _ _ huv ↦ by
  rw [PiLp.ext_iff]; intro i; fin_cases i
  · exact congrFun huv 0
  · exact congrFun huv 1
  · exact congrFun huv 2
private lemma homVec3_sub_eq_embedVec3 (x y : Vec3) :
    homVec3 x - homVec3 y = embedVec3 (x -ᵥ y) := by
  ext i; fin_cases i <;> simp [embedVec3, vsub_eq_sub]
private lemma span_homVec3_eq_sup {S : Set Vec3} {x₀ : Vec3} (hx₀ : x₀ ∈ S) :
    Submodule.span ℝ (homVec3 '' S) =
      (ℝ ∙ homVec3 x₀) ⊔ Submodule.map embedVec3 (vectorSpan ℝ S) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [show homVec3 x = homVec3 x₀ + embedVec3 (x -ᵥ x₀) by
      rw [← homVec3_sub_eq_embedVec3, add_sub_cancel]]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (vsub_mem_vectorSpan ℝ hx hx₀)))
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨x₀, hx₀, rfl⟩)
  · rw [vectorSpan_def, Submodule.map_span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [← homVec3_sub_eq_embedVec3]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      (Submodule.subset_span ⟨y, hy, rfl⟩)
/-- For any nonempty `S ⊆ ℝ³`, `finrank (span (homVec3 '' S)) = finrank (vectorSpan ℝ S) + 1`. -/
theorem finrank_span_homVec3_image {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S.Nonempty) :
    Module.finrank ℝ (Submodule.span ℝ (homVec3 '' S)) =
      Module.finrank ℝ (vectorSpan ℝ S) + 1 := by
  obtain ⟨x₀, hx₀⟩ := hS; set W := Submodule.map embedVec3 (vectorSpan ℝ S)
  have hdisj : Disjoint (ℝ ∙ homVec3 x₀) W := by
    rw [Submodule.disjoint_def]; intro z hz1 hz2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz1
    obtain ⟨_, _, hu⟩ := Submodule.mem_map.mp hz2
    simp [show c = 0 by simpa [embedVec3] using (congrFun hu 3).symm]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ homVec3 x₀) W
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton (homVec3_ne_zero x₀)] at hsup
  have hW :=
    (Submodule.equivMapOfInjective embedVec3 embedVec3_injective (vectorSpan ℝ S)).finrank_eq.symm
  rw [span_homVec3_eq_sup hx₀, hsup, hW, add_comm]
private lemma mem_affineSpan_iff_finrank_insert {S : Set Vec3} (hS : S.Nonempty) (x : Vec3) :
    x ∈ affineSpan ℝ S ↔
      Module.finrank ℝ (vectorSpan ℝ (insert x S)) = Module.finrank ℝ (vectorSpan ℝ S) := by
  obtain ⟨x₀, hx₀⟩ := hS
  refine ⟨fun hx ↦ by rw [vectorSpan_insert_eq_vectorSpan hx], fun hrank ↦ ?_⟩
  have heq := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ (Set.subset_insert _ _))
    hrank.symm
  have hmem : x -ᵥ x₀ ∈ (affineSpan ℝ S).direction := by
    rw [direction_affineSpan, heq]
    exact vsub_mem_vectorSpan ℝ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hx₀)
  simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem (subset_affineSpan ℝ S hx₀)
private lemma mem_affineSpan_of_homVec3_mem_span {S : Set Vec3} (hS : S.Nonempty) {x : Vec3}
    (hx : homVec3 x ∈ Submodule.span ℝ (homVec3 '' S)) : x ∈ affineSpan ℝ S := by
  have hspan : Submodule.span ℝ (homVec3 '' insert x S) = Submodule.span ℝ (homVec3 '' S) := by
    rw [Set.image_insert_eq]
    exact le_antisymm (Submodule.span_le.mpr (Set.insert_subset hx Submodule.subset_span))
      (Submodule.span_mono (Set.subset_insert _ _))
  have hrank : Module.finrank ℝ (Submodule.span ℝ (homVec3 '' insert x S)) =
      Module.finrank ℝ (Submodule.span ℝ (homVec3 '' S)) := by rw [hspan]
  rw [finrank_span_homVec3_image (Set.insert_nonempty x S), finrank_span_homVec3_image hS] at hrank
  exact (mem_affineSpan_iff_finrank_insert hS x).mpr (Nat.add_right_cancel hrank)
private lemma exists_pgl_of_linearEquiv (T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) :
    ∃ g : PGL(4, ℝ), ∀ (v : Fin 4 → ℝ) (hv : v ≠ 0), g • Projectivization.mk ℝ v hv =
      Projectivization.mk ℝ (T v) (map_zero T ▸ T.injective.ne hv) := by
  let M : GL (Fin 4) ℝ :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv T)
  have hMv (v : Fin 4 → ℝ) : M • v = T v :=
    show (Matrix.GeneralLinearGroup.toLin M : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) v = T v by simp [M]
  refine ⟨Matrix.ProjGenLinGroup.mk M, fun v hv ↦ ?_⟩
  rw [Projectivization.PGL.mk_smul_mk]
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by rw [one_smul, hMv]⟩
/-- Projectively equivalent configurations have equal `vectorSpan` rank on every vertex subset. -/
theorem ProjectivelyEquiv.finrank_vectorSpan_image_eq {p q : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hpq : ProjectivelyEquiv p q) (s : Set IcoVertex) :
    Module.finrank ℝ (vectorSpan ℝ (p '' s)) = Module.finrank ℝ (vectorSpan ℝ (q '' s)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Set.image_empty, Set.image_empty]
  obtain ⟨g, hg⟩ := (projectivelyEquiv_def p q).mp hpq
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  let T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := DistribMulAction.toLinearEquiv ℝ (Fin 4 → ℝ) M
  have hT_unit (v : IcoVertex) : ∃ c : ℝˣ, T (homVec3 (p v)) = c • homVec3 (q v) := by
    have hv := hg v; rw [toProj3_eq_mk, toProj3_eq_mk, Projectivization.PGL.mk_smul_mk] at hv
    exact (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mp hv |>.imp fun _ hc ↦ hc.symm
  have hmap : Submodule.map T.toLinearMap (Submodule.span ℝ (homVec3 '' (p '' s))) =
      Submodule.span ℝ (homVec3 '' (q '' s)) := by
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨c, hc⟩ := hT_unit v; change T (homVec3 (p v)) ∈ _; rw [hc, Units.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q v, ⟨v, hv, rfl⟩, rfl⟩)
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; obtain ⟨c, hc⟩ := hT_unit v
      have hq : homVec3 (q v) = (c⁻¹ : ℝˣ) • T.toLinearMap (homVec3 (p v)) := by
        change homVec3 (q v) = (c⁻¹ : ℝˣ) • T (homVec3 (p v)); rw [hc, inv_smul_smul]
      rw [hq, Units.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩)
  have hrank : Module.finrank ℝ (Submodule.span ℝ (homVec3 '' (p '' s))) =
      Module.finrank ℝ (Submodule.span ℝ (homVec3 '' (q '' s))) := by
    rw [← hmap]; exact (Submodule.equivMapOfInjective T.toLinearMap T.injective _).finrank_eq
  rw [finrank_span_homVec3_image (hs.image p), finrank_span_homVec3_image (hs.image q)] at hrank
  omega
/-- Projectively equivalent configurations preserve collinearity of every vertex subset. -/
theorem ProjectivelyEquiv.collinear_image_iff {p q : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hpq : ProjectivelyEquiv p q) (s : Set IcoVertex) :
    Collinear ℝ (p '' s) ↔ Collinear ℝ (q '' s) := by
  rw [collinear_iff_finrank_le_one, collinear_iff_finrank_le_one,
    hpq.finrank_vectorSpan_image_eq s]
/-- Projectively equivalent configurations preserve coplanarity of every vertex subset. -/
theorem ProjectivelyEquiv.coplanar_image_iff {p q : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hpq : ProjectivelyEquiv p q) (s : Set IcoVertex) :
    Coplanar ℝ (p '' s) ↔ Coplanar ℝ (q '' s) := by
  rw [coplanar_iff_finrank_le_two, coplanar_iff_finrank_le_two,
    hpq.finrank_vectorSpan_image_eq s]
/-- `IsCoplanarRealization` is invariant under projective equivalence. -/
theorem ProjectivelyEquiv.isCoplanarRealization_iff {p q : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hpq : ProjectivelyEquiv p q) : IsCoplanarRealization p ↔ IsCoplanarRealization q := by
  rw [Papers.arxiv_2603_19827.isCoplanarRealization_iff,
    Papers.arxiv_2603_19827.isCoplanarRealization_iff]
  exact forall_congr' fun k ↦ by
    rw [Set.range_comp p, Set.range_comp q]; exact hpq.coplanar_image_iff _
private lemma projectivelyEquiv_isNondegenerate {p q : IcoVertex → Vec3}
    (hpq : ProjectivelyEquiv p q) (hp : IsNondegenerate p) : IsNondegenerate q := by
  have hover_ne : (Set.range IcoVertex.overRing).Nonempty := ⟨.o1, 0, rfl⟩
  have hunder_ne : (Set.range IcoVertex.underRing).Nonempty := ⟨.u1, 0, rfl⟩
  have mem_iff {s : Set IcoVertex} (hs : s.Nonempty) (v : IcoVertex) :
      p v ∈ affineSpan ℝ (p '' s) ↔ q v ∈ affineSpan ℝ (q '' s) := by
    rw [mem_affineSpan_iff_finrank_insert (hs.image p),
      mem_affineSpan_iff_finrank_insert (hs.image q), ← Set.image_insert_eq, ← Set.image_insert_eq,
      hpq.finrank_vectorSpan_image_eq, hpq.finrank_vectorSpan_image_eq]
  refine
    { planes_ne := fun heq ↦ hp.planes_ne <| le_antisymm
        (affineSpan_le.mpr <| by
          rintro _ ⟨v, hv, rfl⟩
          exact (mem_iff hunder_ne v).mpr (heq ▸ subset_affineSpan ℝ _ ⟨v, hv, rfl⟩))
        (affineSpan_le.mpr <| by
          rintro _ ⟨v, hv, rfl⟩
          exact (mem_iff hover_ne v).mpr (heq.symm ▸ subset_affineSpan ℝ _ ⟨v, hv, rfl⟩))
      o0_notMem_over := mt (mem_iff hover_ne .o0).mpr hp.o0_notMem_over
      o0_notMem_under := mt (mem_iff hunder_ne .o0).mpr hp.o0_notMem_under
      u0_notMem_over := mt (mem_iff hover_ne .u0).mpr hp.u0_notMem_over
      u0_notMem_under := mt (mem_iff hunder_ne .u0).mpr hp.u0_notMem_under
      not_collinear_triple := fun a b c hab hac hbc hcol ↦
        hp.not_collinear_triple a b c hab hac hbc <| by
          have himg (f : IcoVertex → Vec3) : ({f a, f b, f c} : Set _) = f '' {a, b, c} := by
            ext; simp
          rwa [himg p, hpq.collinear_image_iff, ← himg q] }
/-- `IsNondegenerate` is invariant under projective equivalence. -/
theorem ProjectivelyEquiv.isNondegenerate_iff {p q : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hpq : ProjectivelyEquiv p q) : IsNondegenerate p ↔ IsNondegenerate q :=
  ⟨projectivelyEquiv_isNondegenerate hpq,
    projectivelyEquiv_isNondegenerate (projectivelyEquiv_symm hpq)⟩
private def projHom3 : (Fin 4 → ℝ) →ₗ[ℝ] Vec3 where
  toFun u := !₂[u 0, u 1, u 2]
  map_add' _ _ := by rw [PiLp.ext_iff]; intro i; fin_cases i <;> rfl
  map_smul' _ _ := by rw [PiLp.ext_iff]; intro i; fin_cases i <;> rfl
/-- Post-composing with any affine equivalence of `ℝ³` yields a projectively equivalent tuple. -/
theorem projectivelyEquiv_comp_affineEquiv (p : IcoVertex → EuclideanSpace ℝ (Fin 3))
    (e : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ProjectivelyEquiv p (e ∘ p) := by
  let F := embedVec3.comp (e.linear.toLinearMap.comp projHom3 +
    LinearMap.smulRight (LinearMap.proj (3 : Fin 4)) (e 0)) +
    LinearMap.smulRight (LinearMap.proj (3 : Fin 4)) ![0, 0, 0, 1]
  have hF_inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    have hu3 : u 3 = 0 := by simpa [F, embedVec3] using congrFun hu 3
    have h0 : embedVec3 (e.linear (projHom3 u)) = embedVec3 0 := by simpa [F, hu3] using hu
    have hp0 : projHom3 u = 0 :=
      e.linear.injective ((embedVec3_injective h0).trans (map_zero e.linear).symm)
    ext i; fin_cases i
    · exact congrArg (fun x : Vec3 ↦ x 0) hp0
    · exact congrArg (fun x : Vec3 ↦ x 1) hp0
    · exact congrArg (fun x : Vec3 ↦ x 2) hp0
    · exact hu3
  let T := LinearEquiv.ofBijective F ⟨hF_inj, LinearMap.injective_iff_surjective.mp hF_inj⟩
  obtain ⟨g, hg⟩ := exists_pgl_of_linearEquiv T
  rw [projectivelyEquiv_def]; refine ⟨g, fun v ↦ ?_⟩
  have hex : T (homVec3 (p v)) = homVec3 (e (p v)) := by
    have hdecomp : e.linear (p v) + e 0 = e (p v) := by
      simpa [vadd_eq_add] using (e.map_vadd (0 : Vec3) (p v)).symm
    have hx3 : projHom3 (homVec3 (p v)) = p v := by
      rw [PiLp.ext_iff]; intro i; fin_cases i <;> simp [projHom3]
    change embedVec3 (e.linear (projHom3 (homVec3 (p v))) + (homVec3 (p v) 3) • e 0) +
      (homVec3 (p v) 3) • ![0, 0, 0, 1] = homVec3 (e (p v))
    rw [hx3, homVec3_three, one_smul, one_smul, hdecomp]; ext i; fin_cases i <;> simp [embedVec3]
  rw [toProj3_eq_mk, hg, Function.comp_apply, toProj3_eq_mk]
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by rw [one_smul, hex]⟩

/-! ### 2. Moving `A ∩ B` to Infinity and Horizontal Normalization -/

/-- `overRing` lies in `{z = 0}` and `underRing` lies in `{z = 1}`. -/
def IsHorizontalNormalized (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ k : Fin 5, p (IcoVertex.overRing k) 2 = 0) ∧ (∀ k : Fin 5, p (IcoVertex.underRing k) 2 = 1)
theorem isHorizontalNormalized_iff (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) :
    IsHorizontalNormalized p ↔ (∀ k : Fin 5, p (IcoVertex.overRing k) 2 = 0) ∧
      (∀ k : Fin 5, p (IcoVertex.underRing k) 2 = 1) := by rfl

/-- Planar pentagon in `ℝ²` formed by the `(x, y)`-coordinates of `IcoVertex.overRing`. -/
def upperPentagon (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨fun k ↦ !₂[p (IcoVertex.overRing k) 0, p (IcoVertex.overRing k) 1]⟩
theorem upperPentagon_apply (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) (k : Fin 5) :
    upperPentagon p k = !₂[p (IcoVertex.overRing k) 0, p (IcoVertex.overRing k) 1] := by rfl
/-- Planar pentagon in `ℝ²` formed by the `(x, y)`-coordinates of `IcoVertex.underRing`. -/
def lowerPentagon (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨fun k ↦ !₂[p (IcoVertex.underRing k) 0, p (IcoVertex.underRing k) 1]⟩
theorem lowerPentagon_apply (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) (k : Fin 5) :
    lowerPentagon p k = !₂[p (IcoVertex.underRing k) 0, p (IcoVertex.underRing k) 1] := by rfl

private lemma coplanar_overRing {p : IcoVertex → Vec3} (hc : IsCoplanarRealization p) :
    Coplanar ℝ (p '' Set.range IcoVertex.overRing) := by
  refine ((isCoplanarRealization_iff p).mp hc 0).subset ?_
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by fin_cases k <;> rfl⟩
private lemma coplanar_underRing {p : IcoVertex → Vec3} (hc : IsCoplanarRealization p) :
    Coplanar ℝ (p '' Set.range IcoVertex.underRing) := by
  refine ((isCoplanarRealization_iff p).mp hc 11).subset ?_
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨![4, 3, 2, 1, 0] k, by fin_cases k <;> rfl⟩
private lemma affineSpan_triple_eq_of_coplanar {p : IcoVertex → Vec3} (hnd : IsNondegenerate p)
    {S : Set Vec3} (hS : Coplanar ℝ S) {a b c : IcoVertex} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : p a ∈ affineSpan ℝ S) (hb : p b ∈ affineSpan ℝ S) (hc : p c ∈ affineSpan ℝ S) :
    affineSpan ℝ ({p a, p b, p c} : Set Vec3) = affineSpan ℝ S := by
  have hle : affineSpan ℝ ({p a, p b, p c} : Set _) ≤ affineSpan ℝ S :=
    affineSpan_le.mpr (by rintro x (rfl | rfl | rfl) <;> assumption)
  have hgt1 : 1 < Module.finrank ℝ (vectorSpan ℝ ({p a, p b, p c} : Set _)) := by
    by_contra hle1
    exact hnd.not_collinear_triple a b c hab hac hbc (collinear_iff_finrank_le_one.mpr (by omega))
  have hrank_S : Module.finrank ℝ (affineSpan ℝ S).direction ≤ 2 :=
    direction_affineSpan ℝ S ▸ hS.finrank_le_two
  have hdir_le := Submodule.finrank_mono (AffineSubspace.direction_le hle)
  have hdir_eq : (affineSpan ℝ ({p a, p b, p c} : Set _)).direction =
      (affineSpan ℝ S).direction := by
    refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
    rw [direction_affineSpan] at hdir_le ⊢; omega
  exact AffineSubspace.ext_of_direction_eq hdir_eq ⟨p a, subset_affineSpan ℝ _ (by simp), ha⟩
private lemma overRing_pentagon_witness (k : Fin 5) :
    let m : Fin 12 := ![6, 6, 7, 8, 9] k; let i₁ := ![4, 4, 0, 1, 2] k; let i₂ := ![2, 2, 3, 4, 0] k
    IcoVertex.overRing k ≠ IcoVertex.underRing i₁ ∧ IcoVertex.overRing k ≠ IcoVertex.underRing i₂ ∧
      IcoVertex.underRing i₁ ≠ IcoVertex.underRing i₂ ∧ InPentagon m (IcoVertex.overRing k) ∧
      InPentagon m (IcoVertex.underRing i₁) ∧ InPentagon m (IcoVertex.underRing i₂) ∧
      InPentagon m .u0 := by decide +revert
private lemma underRing_pentagon_witness (k : Fin 5) :
    let m : Fin 12 := ![3, 4, 1, 1, 2] k; let i₁ := ![1, 2, 4, 4, 0] k; let i₂ := ![3, 4, 1, 1, 2] k
    IcoVertex.underRing k ≠ IcoVertex.overRing i₁ ∧ IcoVertex.underRing k ≠ IcoVertex.overRing i₂ ∧
      IcoVertex.overRing i₁ ≠ IcoVertex.overRing i₂ ∧ InPentagon m (IcoVertex.underRing k) ∧
      InPentagon m (IcoVertex.overRing i₁) ∧ InPentagon m (IcoVertex.overRing i₂) ∧
      InPentagon m .o0 := by decide +revert
private lemma icoVertex_cases (v : IcoVertex) :
    v = .o0 ∨ v = .u0 ∨ (∃ k, IcoVertex.overRing k = v) ∨ (∃ k, IcoVertex.underRing k = v) := by
  decide +revert

/-- In any non-degenerate coplanar realization of `D`, no vertex lies in `A ∩ B`. -/
theorem not_mem_over_inter_under {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) (v : IcoVertex) :
    p v ∉ affineSpan ℝ (p '' Set.range IcoVertex.overRing) ⊓
      affineSpan ℝ (p '' Set.range IcoVertex.underRing) := by
  rintro ⟨hA, hB⟩
  have step {S : Set Vec3} (hS : Coplanar ℝ S) (m : Fin 12) {a b c pole : IcoVertex}
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (haS : p a ∈ affineSpan ℝ S) (hbS : p b ∈ affineSpan ℝ S) (hcS : p c ∈ affineSpan ℝ S)
      (haP : InPentagon m a) (hbP : InPentagon m b) (hcP : InPentagon m c)
      (hpP : InPentagon m pole) : p pole ∈ affineSpan ℝ S := by
    have memP {w} : InPentagon m w → p w ∈ affineSpan ℝ (Set.range (p ∘ pentagonTuple m)) :=
      fun ⟨j, hj⟩ ↦ hj ▸ subset_affineSpan ℝ _ ⟨j, rfl⟩
    rw [← affineSpan_triple_eq_of_coplanar hnd hS hab hac hbc haS hbS hcS,
      affineSpan_triple_eq_of_coplanar hnd ((isCoplanarRealization_iff p).mp hc m) hab hac hbc
        (memP haP) (memP hbP) (memP hcP)]
    exact memP hpP
  have mR {r : Fin 5 → IcoVertex} (i : Fin 5) : p (r i) ∈ affineSpan ℝ (p '' Set.range r) :=
    subset_affineSpan ℝ _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rcases icoVertex_cases v with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact hnd.o0_notMem_over hA
  · exact hnd.u0_notMem_over hA
  · obtain ⟨h1, h2, h3, p1, p2, p3, pp⟩ := overRing_pentagon_witness k
    exact hnd.u0_notMem_under (step (coplanar_underRing hc) _ h1 h2 h3 hB (mR _) (mR _) p1 p2 p3 pp)
  · obtain ⟨h1, h2, h3, p1, p2, p3, pp⟩ := underRing_pentagon_witness k
    exact hnd.o0_notMem_over (step (coplanar_overRing hc) _ h1 h2 h3 hA (mR _) (mR _) p1 p2 p3 pp)

private lemma finrank_vectorSpan_ring {p : IcoVertex → Vec3} (hnd : IsNondegenerate p)
    {ring : Fin 5 → IcoVertex} (hring : Function.Injective ring)
    (hcopl : Coplanar ℝ (p '' Set.range ring)) :
    Module.finrank ℝ (vectorSpan ℝ (p '' Set.range ring)) = 2 := by
  have hsub : ({p (ring 0), p (ring 1), p (ring 2)} : Set _) ⊆ p '' Set.range ring := by
    rintro x (rfl | rfl | rfl) <;> exact ⟨_, ⟨_, rfl⟩, rfl⟩
  have hgt1 :
      1 < Module.finrank ℝ (vectorSpan ℝ ({p (ring 0), p (ring 1), p (ring 2)} : Set _)) := by
    by_contra hle1
    exact hnd.not_collinear_triple (ring 0) (ring 1) (ring 2)
      (hring.ne (by decide)) (hring.ne (by decide)) (hring.ne (by decide))
      (collinear_iff_finrank_le_one.mpr (by omega))
  have hmono := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  have hle2 := hcopl.finrank_le_two; omega
private noncomputable def kerForm (V : Submodule ℝ (Fin 4 → ℝ))
    (hV : Module.finrank ℝ V = 3) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  (LinearEquiv.ofFinrankEq ((Fin 4 → ℝ) ⧸ V) ℝ (by
    have h := Submodule.finrank_quotient_add_finrank V
    rw [hV, Module.finrank_fin_fun] at h; rw [Module.finrank_self]; omega)).toLinearMap.comp V.mkQ
private lemma kerForm_eq_zero_iff (V : Submodule ℝ (Fin 4 → ℝ)) (hV : Module.finrank ℝ V = 3)
    (w : Fin 4 → ℝ) : kerForm V hV w = 0 ↔ w ∈ V := by simp [kerForm, Submodule.Quotient.mk_eq_zero]

/-- Every non-degenerate coplanar realization of `D` is projectively equivalent to a horizontally
normalized one (`overRing` in `{z = 0}`, `underRing` in `{z = 1}`). -/
theorem exists_horizontalNormalized_of_realization {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) :
    ∃ p' : IcoVertex → EuclideanSpace ℝ (Fin 3),
      ProjectivelyEquiv p p' ∧ IsCoplanarRealization p' ∧ IsNondegenerate p' ∧
      IsHorizontalNormalized p' := by
  classical
  set SA := p '' Set.range IcoVertex.overRing; set SB := p '' Set.range IcoVertex.underRing
  have hSA_ne : SA.Nonempty := ⟨p .o1, .o1, ⟨0, rfl⟩, rfl⟩
  have hSB_ne : SB.Nonempty := ⟨p .u1, .u1, ⟨0, rfl⟩, rfl⟩
  set VA := Submodule.span ℝ (homVec3 '' SA); set VB := Submodule.span ℝ (homVec3 '' SB)
  have hVA_rank : Module.finrank ℝ VA = 3 := by
    rw [finrank_span_homVec3_image hSA_ne, finrank_vectorSpan_ring hnd (by decide)
      (coplanar_overRing hc)]
  have hVB_rank : Module.finrank ℝ VB = 3 := by
    rw [finrank_span_homVec3_image hSB_ne, finrank_vectorSpan_ring hnd (by decide)
      (coplanar_underRing hc)]
  let φA := kerForm VA hVA_rank; let φB := kerForm VB hVB_rank
  obtain ⟨t, ht_notMem⟩ := Infinite.exists_notMem_finset
    (insert 0 (Finset.univ.image fun v : IcoVertex ↦ -φA (homVec3 (p v)) / φB (homVec3 (p v))))
  let ψ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := φA + t • φB
  have hψ_ne (v : IcoVertex) : ψ (homVec3 (p v)) ≠ 0 := fun h0 ↦ by
    simp only [ψ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    by_cases hb : φB (homVec3 (p v)) = 0
    · rw [hb, mul_zero, add_zero] at h0
      exact not_mem_over_inter_under hc hnd v
        ⟨mem_affineSpan_of_homVec3_mem_span hSA_ne ((kerForm_eq_zero_iff VA hVA_rank _).mp h0),
          mem_affineSpan_of_homVec3_mem_span hSB_ne ((kerForm_eq_zero_iff VB hVB_rank _).mp hb)⟩
    · exact ht_notMem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, by rw [div_eq_iff hb]; linarith⟩))
  let F₂ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w ↦ ![φA w, ψ w]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have ha0 : φA (homVec3 (p .o1)) = 0 :=
    (kerForm_eq_zero_iff VA hVA_rank _).mpr (Submodule.subset_span ⟨_, ⟨.o1, ⟨0, rfl⟩, rfl⟩, rfl⟩)
  have hb0 : φB (homVec3 (p .u1)) = 0 :=
    (kerForm_eq_zero_iff VB hVB_rank _).mpr (Submodule.subset_span ⟨_, ⟨.u1, ⟨0, rfl⟩, rfl⟩, rfl⟩)
  have hψu1 : ψ (homVec3 (p .u1)) = φA (homVec3 (p .u1)) := by simp [ψ, hb0]
  have hcA : ψ (homVec3 (p .o1)) ≠ 0 := hψ_ne .o1
  have hcB : φA (homVec3 (p .u1)) ≠ 0 := hψu1 ▸ hψ_ne .u1
  have hF₂_surj : Function.Surjective F₂ := fun y ↦
    ⟨(y 0 / φA (homVec3 (p .u1))) • homVec3 (p .u1) +
      ((y 1 - y 0) / ψ (homVec3 (p .o1))) • homVec3 (p .o1), by
      ext i; fin_cases i
      · change φA _ = y 0
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha0, mul_zero, add_zero,
          div_mul_cancel₀ _ hcB]
      · change ψ _ = y 1
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hψu1, div_mul_cancel₀ _ hcB,
          div_mul_cancel₀ _ hcA]; ring⟩
  have hK₂_rank : Module.finrank ℝ (LinearMap.ker F₂) = Module.finrank ℝ (Fin 2 → ℝ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker F₂
    rw [LinearMap.range_eq_top.mpr hF₂_surj, finrank_top] at hrn
    simp only [Module.finrank_fin_fun] at hrn ⊢; omega
  let eK : LinearMap.ker F₂ ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofFinrankEq _ _ hK₂_rank
  obtain ⟨gK, hgK⟩ := LinearMap.exists_extend eK.toLinearMap
  let T_lin : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun w ↦ ![gK w 0, gK w 1, φA w, ψ w]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have hT_inj : Function.Injective T_lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; rw [LinearMap.mem_ker] at hw
    have hwK : w ∈ LinearMap.ker F₂ := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i
      · exact congrFun hw 2
      · exact congrFun hw 3
    have heK_w : eK ⟨w, hwK⟩ = 0 := by
      have hgw : gK w = eK ⟨w, hwK⟩ := DFunLike.congr_fun hgK ⟨w, hwK⟩
      rw [← hgw]; ext i; fin_cases i
      · exact congrFun hw 0
      · exact congrFun hw 1
    exact congrArg Subtype.val (eK.injective (heK_w.trans (map_zero eK).symm))
  let T := LinearEquiv.ofBijective T_lin ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
  have hT_apply (w : Fin 4 → ℝ) : T w = T_lin w := rfl
  obtain ⟨g, hg⟩ := exists_pgl_of_linearEquiv T
  let p' : IcoVertex → Vec3 := fun v ↦
    !₂[T (homVec3 (p v)) 0 / ψ (homVec3 (p v)), T (homVec3 (p v)) 1 / ψ (homVec3 (p v)),
       φA (homVec3 (p v)) / ψ (homVec3 (p v))]
  have hpq : ProjectivelyEquiv p p' := by
    rw [projectivelyEquiv_def]; refine ⟨g, fun v ↦ ?_⟩; rw [toProj3_eq_mk, hg, toProj3_eq_mk]
    refine (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr
      ⟨Units.mk0 (ψ (homVec3 (p v))) (hψ_ne v), ?_⟩
    ext i; fin_cases i <;>
      simp [hT_apply, T_lin, p', Units.smul_def, smul_eq_mul, mul_div_cancel₀ _ (hψ_ne v)]
  refine ⟨p', hpq, hpq.isCoplanarRealization_iff.mp hc, hpq.isNondegenerate_iff.mp hnd, ?_, ?_⟩
  · intro k
    have h0 : φA (homVec3 (p (IcoVertex.overRing k))) = 0 :=
      (kerForm_eq_zero_iff VA hVA_rank _).mpr (Submodule.subset_span ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩)
    simp [p', h0]
  · intro k; set w := homVec3 (p (IcoVertex.underRing k))
    have h0 : φB w = 0 :=
      (kerForm_eq_zero_iff VB hVB_rank w).mpr (Submodule.subset_span ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩)
    have hψ_eq : ψ w = φA w := by simp [ψ, h0]
    have hne : φA w ≠ 0 := hψ_eq ▸ hψ_ne (IcoVertex.underRing k)
    simp [p', w, hψ_eq, div_self hne]

private def zCoordLinear : Vec3 →ₗ[ℝ] ℝ where
  toFun v := v 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private lemma finrank_ker_zCoordLinear : Module.finrank ℝ (LinearMap.ker zCoordLinear) = 2 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker zCoordLinear
  have hsurj : Function.Surjective zCoordLinear := fun r ↦ ⟨!₂[0, 0, r], rfl⟩
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    finrank_euclideanSpace_fin] at hrn; omega
private lemma vectorSpan_ring_eq_ker_zCoordLinear {p : IcoVertex → Vec3} (hnd : IsNondegenerate p)
    {ring : Fin 5 → IcoVertex} (hring : Function.Injective ring) {c : ℝ}
    (hz : ∀ k : Fin 5, p (ring k) 2 = c) :
    vectorSpan ℝ (p '' Set.range ring) = LinearMap.ker zCoordLinear := by
  have hle : vectorSpan ℝ (p '' Set.range ring) ≤ LinearMap.ker zCoordLinear := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, _, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
    change (p (ring i) - p (ring j)) 2 = 0; simp [hz i, hz j]
  have hcopl : Coplanar ℝ (p '' Set.range ring) := coplanar_iff_finrank_le_two.mpr
    ((Submodule.finrank_mono hle).trans (by rw [finrank_ker_zCoordLinear]))
  exact Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_vectorSpan_ring hnd hring hcopl, finrank_ker_zCoordLinear])
private lemma mem_affineSpan_ring_iff_z_eq {p : IcoVertex → Vec3} (hnd : IsNondegenerate p)
    {ring : Fin 5 → IcoVertex} (hring : Function.Injective ring) {c : ℝ}
    (hz : ∀ k : Fin 5, p (ring k) 2 = c) (x : Vec3) :
    x ∈ affineSpan ℝ (p '' Set.range ring) ↔ x 2 = c := by
  have hp₀ : p (ring 0) ∈ affineSpan ℝ (p '' Set.range ring) :=
    subset_affineSpan ℝ _ ⟨_, ⟨0, rfl⟩, rfl⟩
  rw [← AffineSubspace.vsub_left_mem_direction_iff_mem hp₀, direction_affineSpan,
    vectorSpan_ring_eq_ker_zCoordLinear hnd hring hz, LinearMap.mem_ker]
  change p (ring 0) 2 - x 2 = 0 ↔ x 2 = c; rw [hz 0, sub_eq_zero, eq_comm]

/-- Every non-degenerate coplanar realization of `D` is projectively equivalent to one in which
`A` and `B` are parallel planes. -/
theorem exists_parallel_planes_of_realization {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) :
    ∃ p' : IcoVertex → EuclideanSpace ℝ (Fin 3),
      ProjectivelyEquiv p p' ∧ IsCoplanarRealization p' ∧ IsNondegenerate p' ∧
      affineSpan ℝ (p' '' Set.range IcoVertex.overRing) ∥
        affineSpan ℝ (p' '' Set.range IcoVertex.underRing) := by
  obtain ⟨p', hpq, hc', hnd', hh'⟩ := exists_horizontalNormalized_of_realization hc hnd
  refine ⟨p', hpq, hc', hnd', ?_⟩
  rw [AffineSubspace.affineSpan_parallel_iff_vectorSpan_eq_and_eq_empty_iff_eq_empty,
    vectorSpan_ring_eq_ker_zCoordLinear hnd' (by decide) hh'.1,
    vectorSpan_ring_eq_ker_zCoordLinear hnd' (by decide) hh'.2]
  have hne1 : (p' '' Set.range IcoVertex.overRing).Nonempty := ⟨p' .o1, .o1, ⟨0, rfl⟩, rfl⟩
  have hne2 : (p' '' Set.range IcoVertex.underRing).Nonempty := ⟨p' .u1, .u1, ⟨0, rfl⟩, rfl⟩
  exact ⟨rfl, by simp [hne1.ne_empty, hne2.ne_empty]⟩

/-! ### 3. Central Projections and Iterated Pentagram Homothety -/

private lemma collinear_image_affineMap {P₁ P₂ V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]
    (f : P₁ →ᵃ[ℝ] P₂) {s : Set P₁} (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hs ⊢
  obtain ⟨p₀, v, hv⟩ := hs; refine ⟨f p₀, f.linear v, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨r, rfl⟩ := hv x hx
  exact ⟨r, by rw [f.map_vadd, LinearMap.map_smul]⟩

private def projXYLinear : Vec3 →ₗ[ℝ] Vec2 where
  toFun x := !₂[x 0, x 1]
  map_add' _ _ := by rw [PiLp.ext_iff]; intro i; fin_cases i <;> rfl
  map_smul' _ _ := by rw [PiLp.ext_iff]; intro i; fin_cases i <;> rfl
private lemma noThreeCollinearPoly_of_ring {p : IcoVertex → Vec3} (hnd : IsNondegenerate p)
    {ring : Fin 5 → IcoVertex} (hring : Function.Injective ring) {c : ℝ}
    (hz : ∀ k : Fin 5, p (ring k) 2 = c) :
    NoThreeCollinearPoly ⟨fun k ↦ projXYLinear (p (ring k))⟩ := by
  rw [noThreeCollinearPoly_iff]; intro i j k hij hik hjk hcol
  let ι23 : Vec2 →ₗ[ℝ] Vec3 :=
    { toFun := fun u ↦ !₂[u 0, u 1, 0]
      map_add' := fun _ _ ↦ by rw [PiLp.ext_iff]; intro m; fin_cases m <;> simp
      map_smul' := fun _ _ ↦ by rw [PiLp.ext_iff]; intro m; fin_cases m <;> simp }
  let f := (AffineEquiv.vaddConst ℝ (!₂[0, 0, c] : Vec3)).toAffineMap.comp ι23.toAffineMap
  have hf_ring (m : Fin 5) : f (projXYLinear (p (ring m))) = p (ring m) := by
    rw [PiLp.ext_iff]; intro idx; fin_cases idx <;> simp [f, ι23, projXYLinear, hz m]
  have himg : f '' ({projXYLinear (p (ring i)), projXYLinear (p (ring j)),
      projXYLinear (p (ring k))} : Set _) = {p (ring i), p (ring j), p (ring k)} := by
    ext; simp [hf_ring]
  exact hnd.not_collinear_triple _ _ _ (hring.ne hij) (hring.ne hik) (hring.ne hjk)
    (himg ▸ collinear_image_affineMap f hcol)
/-- No three vertices of `upperPentagon p` are collinear. -/
theorem noThreeCollinearPoly_upperPentagon {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p) :
    NoThreeCollinearPoly (upperPentagon p) := noThreeCollinearPoly_of_ring hnd (by decide) hh.1
/-- No three vertices of `lowerPentagon p` are collinear. -/
theorem noThreeCollinearPoly_lowerPentagon {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p) :
    NoThreeCollinearPoly (lowerPentagon p) := noThreeCollinearPoly_of_ring hnd (by decide) hh.2
/-- In a horizontally normalized non-degenerate configuration, `p .o0 2 ≠ 0`. -/
theorem o0_z_ne_zero {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p) : p .o0 2 ≠ 0 :=
  fun h ↦ hnd.o0_notMem_over ((mem_affineSpan_ring_iff_z_eq hnd (by decide) hh.1 _).mpr h)
/-- In a horizontally normalized non-degenerate configuration, `p .o0 2 ≠ 1`. -/
theorem o0_z_ne_one {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p) : p .o0 2 ≠ 1 :=
  fun h ↦ hnd.o0_notMem_under ((mem_affineSpan_ring_iff_z_eq hnd (by decide) hh.2 _).mpr h)
/-- In a horizontally normalized non-degenerate configuration, `p .u0 2 ≠ 0`. -/
theorem u0_z_ne_zero {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p) : p .u0 2 ≠ 0 :=
  fun h ↦ hnd.u0_notMem_over ((mem_affineSpan_ring_iff_z_eq hnd (by decide) hh.1 _).mpr h)
/-- In a horizontally normalized non-degenerate configuration, `p .u0 2 ≠ 1`. -/
theorem u0_z_ne_one {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p) : p .u0 2 ≠ 1 :=
  fun h ↦ hnd.u0_notMem_under ((mem_affineSpan_ring_iff_z_eq hnd (by decide) hh.2 _).mpr h)

/-- Central projection of `lowerPentagon p` (`{z = 1}`) onto `{z = 0}` through `p .o0`. -/
noncomputable def projThroughO0 (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨fun k ↦ (p .o0 2 / (p .o0 2 - 1)) • lowerPentagon p k +
    (-1 / (p .o0 2 - 1)) • !₂[p .o0 0, p .o0 1]⟩
theorem projThroughO0_apply (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) (k : Fin 5) :
    projThroughO0 p k = (p .o0 2 / (p .o0 2 - 1)) • lowerPentagon p k +
      (-1 / (p .o0 2 - 1)) • !₂[p .o0 0, p .o0 1] := by rfl
/-- `projThroughO0 p` is homothetic to `lowerPentagon p`. -/
theorem isHomothetic_projThroughO0_lowerPentagon {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p) :
    IsHomothetic (projThroughO0 p) (lowerPentagon p) :=
  (isHomothetic_iff _ _).mpr ⟨p .o0 2 / (p .o0 2 - 1), (-1 / (p .o0 2 - 1)) • !₂[p .o0 0, p .o0 1],
    div_ne_zero (o0_z_ne_zero hnd hh) (sub_ne_zero.mpr (o0_z_ne_one hnd hh)),
    fun i ↦ projThroughO0_apply p i⟩

/-- Central projection of `upperPentagon p` (`{z = 0}`) onto `{z = 1}` through `p .u0`. -/
noncomputable def projThroughU0 (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨fun k ↦ ((p .u0 2 - 1) / p .u0 2) • upperPentagon p k +
    (1 / p .u0 2) • !₂[p .u0 0, p .u0 1]⟩
theorem projThroughU0_apply (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) (k : Fin 5) :
    projThroughU0 p k = ((p .u0 2 - 1) / p .u0 2) • upperPentagon p k +
      (1 / p .u0 2) • !₂[p .u0 0, p .u0 1] := by rfl
/-- `projThroughU0 p` is homothetic to `upperPentagon p`. -/
theorem isHomothetic_projThroughU0_upperPentagon {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p) :
    IsHomothetic (projThroughU0 p) (upperPentagon p) :=
  (isHomothetic_iff _ _).mpr ⟨(p .u0 2 - 1) / p .u0 2, (1 / p .u0 2) • !₂[p .u0 0, p .u0 1],
    div_ne_zero (sub_ne_zero.mpr (u0_z_ne_one hnd hh)) (u0_z_ne_zero hnd hh),
    fun i ↦ projThroughU0_apply p i⟩

private lemma centralProj_mem_joinLine {p : IcoVertex → Vec3} (hc : IsCoplanarRealization p)
    (hnd : IsNondegenerate p) {dstRing : Fin 5 → IcoVertex} (hdst : Function.Injective dstRing)
    {c_src c_dst : ℝ} (hz_dst : ∀ j : Fin 5, p (dstRing j) 2 = c_dst) {pole src : IcoVertex}
    (hz_src : p src 2 = c_src) (hpole_z : p pole 2 ≠ c_src)
    (hpole_not : p pole ∉ affineSpan ℝ (p '' Set.range dstRing)) {q2 : Vec2}
    (hq2 : q2 = ((p pole 2 - c_dst) / (p pole 2 - c_src)) • projXYLinear (p src) +
      ((c_dst - c_src) / (p pole 2 - c_src)) • projXYLinear (p pole))
    (k : Fin 12) {m n : Fin 5} (hmn : m ≠ n) (hpoleP : InPentagon k pole)
    (hsrcP : InPentagon k src) (hmP : InPentagon k (dstRing m)) (hnP : InPentagon k (dstRing n)) :
    toProj2 q2 ∈ Projectivization.joinLine
      (toProj2 (projXYLinear (p (dstRing m)))) (toProj2 (projXYLinear (p (dstRing n)))) := by
  rw [mem_joinLine_toProj2_iff_collinear
    ((noThreeCollinearPoly_of_ring hnd hdst hz_dst).injective.ne hmn)]
  have hden : p pole 2 - c_src ≠ 0 := sub_ne_zero.mpr hpole_z
  set r := (p pole 2 - c_dst) / (p pole 2 - c_src); set q₃ := r • (p src -ᵥ p pole) +ᵥ p pole
  have hq_z : q₃ 2 = c_dst := by
    simp only [q₃, r, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, hz_src]; field_simp [hden]; ring
  have hq_xy : projXYLinear q₃ = q2 := by
    rw [hq2, PiLp.ext_iff, Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;>
      (simp only [q₃, r, projXYLinear, LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]; field_simp [hden]; ring)
  set D := affineSpan ℝ (p '' Set.range dstRing)
  set H := affineSpan ℝ (Set.range (p ∘ pentagonTuple k))
  have memH {w} : InPentagon k w → p w ∈ H := fun ⟨idx, hidx⟩ ↦
    hidx ▸ subset_affineSpan ℝ _ ⟨idx, rfl⟩
  have hD_rank : Module.finrank ℝ D.direction = 2 := by
    rw [direction_affineSpan, vectorSpan_ring_eq_ker_zCoordLinear hnd hdst hz_dst,
      finrank_ker_zCoordLinear]
  have hH_rank : Module.finrank ℝ H.direction ≤ 2 := by
    rw [direction_affineSpan]; exact ((isCoplanarRealization_iff p).mp hc k).finrank_le_two
  have hmD : p (dstRing m) ∈ D := subset_affineSpan ℝ _ ⟨_, ⟨m, rfl⟩, rfl⟩
  have hnD : p (dstRing n) ∈ D := subset_affineSpan ℝ _ ⟨_, ⟨n, rfl⟩, rfl⟩
  have hqD : q₃ ∈ D := (mem_affineSpan_ring_iff_z_eq hnd hdst hz_dst q₃).mpr hq_z
  have hqH : q₃ ∈ H := H.smul_vsub_vadd_mem' r (memH hsrcP) (memH hpoleP) (memH hpoleP)
  have hlt : (D ⊓ H).direction < D.direction := by
    refine lt_of_le_of_ne (AffineSubspace.direction_le inf_le_left) fun heq ↦ ?_
    have hDH : D ⊓ H = D :=
      AffineSubspace.ext_of_direction_eq heq ⟨p (dstRing m), ⟨hmD, memH hmP⟩, hmD⟩
    have hle : D ≤ H := hDH ▸ inf_le_right
    have hdir_le := Submodule.finrank_mono (AffineSubspace.direction_le hle)
    have hdir_eq : D.direction = H.direction :=
      Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by omega)
    have hDEqH : D = H := AffineSubspace.ext_of_direction_eq hdir_eq ⟨p (dstRing m), hmD, memH hmP⟩
    exact hpole_not (hDEqH.symm ▸ memH hpoleP)
  have hinf_lt := Submodule.finrank_lt_finrank_of_lt hlt
  have hsub : ({p (dstRing m), p (dstRing n), q₃} : Set _) ⊆ (D ⊓ H : Set _) := by
    rintro z (rfl | rfl | rfl)
    · exact ⟨hmD, memH hmP⟩
    · exact ⟨hnD, memH hnP⟩
    · exact ⟨hqD, hqH⟩
  have hspan_le :
      vectorSpan ℝ ({p (dstRing m), p (dstRing n), q₃} : Set _) ≤ (D ⊓ H).direction := by
    rw [← direction_affineSpan]; exact AffineSubspace.direction_le (affineSpan_le.mpr hsub)
  have hspan_rank := Submodule.finrank_mono hspan_le
  have hcol3 : Collinear ℝ ({p (dstRing m), p (dstRing n), q₃} : Set _) :=
    collinear_iff_finrank_le_one.mpr (by omega)
  have himg : projXYLinear.toAffineMap '' ({p (dstRing m), p (dstRing n), q₃} : Set _) =
      {projXYLinear (p (dstRing m)), projXYLinear (p (dstRing n)), q2} := by ext; simp [hq_xy]
  exact himg ▸ collinear_image_affineMap projXYLinear.toAffineMap hcol3
private lemma o0_diag_witness (i : Fin 5) :
    let k₁ : Fin 12 := ![3, 4, 5, 1, 2] i; let k₂ : Fin 12 := ![4, 5, 1, 2, 3] i
    (i + 1 ≠ i + 3 ∧ InPentagon k₁ .o0 ∧ InPentagon k₁ (IcoVertex.underRing i) ∧
      InPentagon k₁ (IcoVertex.overRing (i + 1)) ∧ InPentagon k₁ (IcoVertex.overRing (i + 3))) ∧
    (i + 4 ≠ i + 2 ∧ InPentagon k₂ .o0 ∧ InPentagon k₂ (IcoVertex.underRing i) ∧
      InPentagon k₂ (IcoVertex.overRing (i + 4)) ∧
      InPentagon k₂ (IcoVertex.overRing (i + 2))) := by decide +revert
/-- Centrally projecting `lowerPentagon p` through `p .o0` gives the pentagram image of
`upperPentagon p`. -/
theorem isPentagramImage_upperPentagon_projThroughO0 {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p) :
    IsPentagramImage (upperPentagon p) (projThroughO0 p) := by
  rw [isPentagramImage_iff]; intro i
  have hq2 : projThroughO0 p i =
      ((p .o0 2 - 0) / (p .o0 2 - 1)) • projXYLinear (p (IcoVertex.underRing i)) +
        ((0 - 1) / (p .o0 2 - 1)) • projXYLinear (p .o0) := by
    simp [projThroughO0_apply, lowerPentagon_apply, projXYLinear]
  obtain ⟨⟨hn1, po1, pu1, pm1, pn1⟩, ⟨hn2, po2, pu2, pm2, pn2⟩⟩ := o0_diag_witness i
  exact ⟨centralProj_mem_joinLine hc hnd (by decide) hh.1 (hh.2 i) (o0_z_ne_one hnd hh)
      hnd.o0_notMem_over hq2 _ hn1 po1 pu1 pm1 pn1,
    centralProj_mem_joinLine hc hnd (by decide) hh.1 (hh.2 i) (o0_z_ne_one hnd hh)
      hnd.o0_notMem_over hq2 _ hn2 po2 pu2 pm2 pn2⟩
private lemma u0_diag_witness (i : Fin 5) :
    let k₁ : Fin 12 := ![10, 6, 7, 8, 9] i; let k₂ : Fin 12 := ![6, 7, 8, 9, 10] i
    (i + 1 ≠ i + 3 ∧ InPentagon k₁ .u0 ∧ InPentagon k₁ (IcoVertex.overRing i) ∧
      InPentagon k₁ (IcoVertex.underRing (i + 1)) ∧ InPentagon k₁ (IcoVertex.underRing (i + 3))) ∧
    (i + 4 ≠ i + 2 ∧ InPentagon k₂ .u0 ∧ InPentagon k₂ (IcoVertex.overRing i) ∧
      InPentagon k₂ (IcoVertex.underRing (i + 4)) ∧
      InPentagon k₂ (IcoVertex.underRing (i + 2))) := by decide +revert
/-- Centrally projecting `upperPentagon p` through `p .u0` gives the pentagram image of
`lowerPentagon p`. -/
theorem isPentagramImage_lowerPentagon_projThroughU0 {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p) :
    IsPentagramImage (lowerPentagon p) (projThroughU0 p) := by
  rw [isPentagramImage_iff]; intro i
  have hq2 : projThroughU0 p i =
      ((p .u0 2 - 1) / (p .u0 2 - 0)) • projXYLinear (p (IcoVertex.overRing i)) +
        ((1 - 0) / (p .u0 2 - 0)) • projXYLinear (p .u0) := by
    simp [projThroughU0_apply, upperPentagon_apply, projXYLinear]
  obtain ⟨⟨hn1, po1, pu1, pm1, pn1⟩, ⟨hn2, po2, pu2, pm2, pn2⟩⟩ := u0_diag_witness i
  exact ⟨centralProj_mem_joinLine hc hnd (by decide) hh.2 (hh.1 i) (u0_z_ne_zero hnd hh)
      hnd.u0_notMem_under hq2 _ hn1 po1 pu1 pm1 pn1,
    centralProj_mem_joinLine hc hnd (by decide) hh.2 (hh.1 i) (u0_z_ne_zero hnd hh)
      hnd.u0_notMem_under hq2 _ hn2 po2 pu2 pm2 pn2⟩

/-- For any horizontally normalized non-degenerate coplanar realization of `D`, `P²(X) ~ X`. -/
theorem iterated_pentagram_homothetic_of_horizontalNormalized
    {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p) :
    ∃ Q R : Polygon (EuclideanSpace ℝ (Fin 2)) 5, IsPentagramImage (upperPentagon p) Q ∧
      IsPentagramImage Q R ∧ IsHomothetic R (upperPentagon p) := by
  set Q := projThroughO0 p
  obtain ⟨c, v, hc0, hQ_eq⟩ :=
    (isHomothetic_iff _ _).mp (isHomothetic_projThroughO0_lowerPentagon hnd hh)
  let e := homothetyAffineEquiv hc0 v
  have hQ_map : Q = (lowerPentagon p).map e := Polygon.ext fun i ↦ by
    rw [Polygon.map_apply, homothetyAffineEquiv_apply]; exact hQ_eq i
  let R := (projThroughU0 p).map e
  have hR : IsPentagramImage Q R := hQ_map ▸ (isPentagramImage_map_affineEquiv_iff e).mpr
    (isPentagramImage_lowerPentagon_projThroughU0 hc hnd hh)
  have hR_proj : IsHomothetic R (projThroughU0 p) := (isHomothetic_iff _ _).mpr
    ⟨c, v, hc0, fun i ↦ by rw [Polygon.map_apply, homothetyAffineEquiv_apply]⟩
  exact ⟨Q, R, isPentagramImage_upperPentagon_projThroughO0 hc hnd hh, hR,
    hR_proj.trans (isHomothetic_projThroughU0_upperPentagon hnd hh)⟩

/-- Coordinate-free parallel-planes form of `P²(X) ~ X` (Theorem 3). -/
theorem iterated_pentagram_homothetic_of_parallel {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p)
    (hpar : affineSpan ℝ (p '' Set.range IcoVertex.overRing) ∥
      affineSpan ℝ (p '' Set.range IcoVertex.underRing))
    {ι : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)} (hι_inj : Function.Injective ι)
    (hι_range : Set.range ι = affineSpan ℝ (p '' Set.range IcoVertex.overRing))
    {X : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hX : ∀ k : Fin 5, ι (X k) = p (IcoVertex.overRing k)) :
    NoThreeCollinearPoly X ∧ ∃ Q R : Polygon (EuclideanSpace ℝ (Fin 2)) 5,
      IsPentagramImage X Q ∧ IsPentagramImage Q R ∧ IsHomothetic R X := by
  set A := affineSpan ℝ (p '' Set.range IcoVertex.overRing)
  set B := affineSpan ℝ (p '' Set.range IcoVertex.underRing)
  set a₀ := ι 0; set b₀ := p .u1; set d := b₀ -ᵥ a₀
  have ha₀ : a₀ ∈ A := SetLike.mem_coe.mp (hι_range ▸ ⟨0, rfl⟩)
  have hb₀ : b₀ ∈ B := subset_affineSpan ℝ _ ⟨.u1, ⟨0, rfl⟩, rfl⟩
  have hb₀_notA : b₀ ∉ A := fun hbA ↦
    hnd.planes_ne (AffineSubspace.ext_of_direction_eq hpar.direction_eq ⟨b₀, hbA, hb₀⟩)
  have hd_notA : d ∉ A.direction := fun hdA ↦
    hb₀_notA (by simpa [d, vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdA ha₀)
  have hι_decomp (u : Vec2) : ι u = ι.linear u + a₀ := by
    simpa [vadd_eq_add] using ι.map_vadd (0 : Vec2) u
  have hι_lin_inj : Function.Injective ι.linear := fun u v huv ↦
    hι_inj (by rw [hι_decomp u, hι_decomp v, huv])
  have hrange_lin : LinearMap.range ι.linear = A.direction := by
    ext w; rw [LinearMap.mem_range, ← AffineSubspace.vadd_mem_iff_mem_direction w ha₀,
      ← SetLike.mem_coe, ← hι_range, Set.mem_range]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, by rw [hι_decomp u, hu, vadd_eq_add]⟩,
      fun ⟨u, hu⟩ ↦ ⟨u, add_right_cancel (by rwa [hι_decomp u, vadd_eq_add] at hu)⟩⟩
  let L : Vec3 →ₗ[ℝ] Vec3 := ι.linear.comp projXYLinear + LinearMap.smulRight zCoordLinear d
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy; rw [LinearMap.mem_ker] at hy
    change ι.linear (projXYLinear y) + y 2 • d = 0 at hy
    have hz : y 2 = 0 := by
      by_contra hz0
      have hmem : y 2 • d ∈ A.direction := hrange_lin ▸
        ⟨-projXYLinear y, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hy).symm⟩
      exact hd_notA (by simpa [inv_smul_smul₀ hz0] using A.direction.smul_mem (y 2)⁻¹ hmem)
    rw [hz, zero_smul, add_zero] at hy
    have hxy0 : projXYLinear y = 0 := hι_lin_inj (hy.trans (map_zero ι.linear).symm)
    rw [PiLp.ext_iff]; intro i; fin_cases i
    · exact congrArg (fun u : Vec2 ↦ u 0) hxy0
    · exact congrArg (fun u : Vec2 ↦ u 1) hxy0
    · exact hz
  let L_equiv := LinearEquiv.ofBijective L ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  have hL_apply (y : Vec3) : L_equiv y = L y := rfl
  let E : Vec3 ≃ᵃ[ℝ] Vec3 := L_equiv.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ a₀)
  have hE_vec (u : Vec2) (z : ℝ) : E !₂[u 0, u 1, z] = ι.linear u + z • d + a₀ := by
    have hxy : projXYLinear !₂[u 0, u 1, z] = u := by
      rw [PiLp.ext_iff, Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
    have hE_y : E !₂[u 0, u 1, z] = L !₂[u 0, u 1, z] + a₀ := by
      simp [E, hL_apply, vadd_eq_add, add_comm]
    rw [hE_y]; change (ι.linear (projXYLinear !₂[u 0, u 1, z]) + z • d) + a₀ = _; rw [hxy]
  set p' := E.symm ∘ p
  have hpq : ProjectivelyEquiv p p' :=
    projectivelyEquiv_symm ((show E ∘ p' = p by ext v : 1; simp [p']) ▸
      projectivelyEquiv_comp_affineEquiv p' E)
  have hp'_over (k : Fin 5) : p' (IcoVertex.overRing k) = !₂[(X k) 0, (X k) 1, 0] := by
    have hE : E !₂[(X k) 0, (X k) 1, 0] = p (IcoVertex.overRing k) := by
      rw [hE_vec, zero_smul, add_zero, ← hι_decomp, hX k]
    simpa only [p', Function.comp_apply, ← hE] using E.symm_apply_apply _
  have hh' : IsHorizontalNormalized p' := by
    refine ⟨fun k ↦ by simp [hp'_over k], fun k ↦ ?_⟩
    obtain ⟨u, hu⟩ : p (IcoVertex.underRing k) -ᵥ b₀ ∈ LinearMap.range ι.linear := by
      rw [hrange_lin, hpar.direction_eq]
      exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨_, ⟨k, rfl⟩, rfl⟩) hb₀
    have hE : E !₂[u 0, u 1, 1] = p (IcoVertex.underRing k) := by
      rw [hE_vec, one_smul, hu]; simp only [d, vsub_eq_sub]; abel
    simp [show p' (IcoVertex.underRing k) = !₂[u 0, u 1, 1] by
      simpa only [p', Function.comp_apply, ← hE] using E.symm_apply_apply _]
  have hupper_eq : upperPentagon p' = X := Polygon.ext fun k ↦ by
    rw [upperPentagon_apply, hp'_over k, PiLp.ext_iff, Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
  rw [← hupper_eq]
  exact ⟨noThreeCollinearPoly_upperPentagon (hpq.isNondegenerate_iff.mp hnd) hh',
    iterated_pentagram_homothetic_of_horizontalNormalized
      (hpq.isCoplanarRealization_iff.mp hc) (hpq.isNondegenerate_iff.mp hnd) hh'⟩

end Papers.arxiv_2603_19827

end
