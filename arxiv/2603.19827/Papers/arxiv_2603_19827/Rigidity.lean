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

public import Papers.arxiv_2603_19827.CanonicalIcosahedron
public import Papers.arxiv_2603_19827.PentagramRigidity
public import Papers.arxiv_2603_19827.Projection

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projective Rigidity of the Icosahedral Configuration and Kepler–Poinsot Polyhedra

Projective inequivalence of `stdIco` (`G`) and `stellatedIco` (`G*`), 3D horizontal uniqueness,
Theorem 1 (projective classification of non-degenerate coplanar realizations of `D`), Theorem 2
(the two-point realization space `RealizationSpace` of the great dodecahedron and star-pentagram
face regularity of `G*`), and the un-normalized counterexample to literal Theorem 3.

## Main declarations

* `not_projectivelyEquiv_stdIco_stellatedIco`,
  `projectivelyEquiv_of_horizontalNormalized_eq_upperPentagon`,
  `realization_projectivelyEquiv_stdIco_or_stellatedIco`,
  `exists_projectivelyEquiv_canonical_vertexSet`, `ProjectivelyEquiv.isMatroidRealization_iff`,
  `matroidRealization_projectivelyEquiv_stdIco_or_stellatedIco`,
  `isNondegenerate_iff_isMatroidRealization_of_coplanar`: Theorem 1 (`Kepler.tex:239-263`).
* `Realization`, `realizationSetoid`, `RealizationSpace`, `greatDodecahedronPt`,
  `smallStellatedDodecahedronPt`, `greatDodecahedronPt_ne_smallStellatedDodecahedronPt`,
  `realizationSpace_eq_great_or_smallStellated`, `card_realizationSpace`,
  `dist_sq_greatDodecahedron_face_edge`, `dist_sq_smallStellated_face_edge`,
  `cos_angle_smallStellated_face_corner`: Theorem 2 & Section 3 (`Kepler.tex:278-290`).
* `unnormalizedIco`, `projectivelyEquiv_stdIco_unnormalizedIco`,
  `isCoplanarRealization_unnormalizedIco`, `isNondegenerate_unnormalizedIco`,
  `isMatroidRealization_unnormalizedIco`, `not_iterated_pentagram_homothetic_unnormalizedIco`,
  `not_parallel_planes_unnormalizedIco`: Theorem 3 normalization erratum (`Kepler.tex:325-328`).

## Source correspondence

* `Kepler.tex` (`arXiv:2603.19827v1`), Section 2 (Theorem 1),
  Section 3 (Theorem 2), and Section 4 (Theorem 3).
-/

public section

open scoped Affine InnerProductSpace LinearAlgebra.Projectivization Matrix MatrixGroups

namespace Papers.arxiv_2603_19827

local notation "Vec3" => EuclideanSpace ℝ (Fin 3)
local notation "Vec2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Projective Inequivalence of `stdIco` and `stellatedIco` -/

private lemma goldenConj_sq_eq : Real.goldenConj ^ 2 = Real.goldenConj + 1 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Real.goldenConj]; nlinarith

private lemma projectivelyEquiv_of_linearEquiv {p q : IcoVertex → Vec3}
    (T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
    (hT : ∀ v : IcoVertex, ∃ c : ℝ, c ≠ 0 ∧ T (homVec3 (p v)) = c • homVec3 (q v)) :
    ProjectivelyEquiv p q := by
  let M : GL (Fin 4) ℝ :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv T)
  have hMv (w : Fin 4 → ℝ) : M • w = T w :=
    show (Matrix.GeneralLinearGroup.toLin M : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) w = T w by simp [M]
  rw [projectivelyEquiv_def]; refine ⟨Matrix.ProjGenLinGroup.mk M, fun v ↦ ?_⟩
  obtain ⟨c, hc, hv⟩ := hT v; rw [toProj3_eq_mk, toProj3_eq_mk, Projectivization.PGL.mk_smul_mk]
  exact (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr
    ⟨Units.mk0 c hc, by rw [hMv, hv, Units.smul_def, Units.val_mk0]⟩

/-- The canonical regular icosahedron realization `stdIco` (`G`) and its permuted realization
`stellatedIco` (`G*`) are not projectively equivalent under `PGL(4, ℝ)`. -/
theorem not_projectivelyEquiv_stdIco_stellatedIco : ¬ ProjectivelyEquiv stdIco stellatedIco := by
  intro h
  have hg1 : ProjectivelyEquiv goldenIco stdIco :=
    (funext goldenToStdEquiv_goldenIco : goldenToStdEquiv.toAffineEquiv ∘ goldenIco = stdIco) ▸
      projectivelyEquiv_comp_affineEquiv goldenIco goldenToStdEquiv.toAffineEquiv
  have hg2 : ProjectivelyEquiv stellatedIco (goldenIco ∘ IcoVertex.trans) :=
    projectivelyEquiv_symm ((funext fun v ↦ goldenToStdEquiv_goldenIco v.trans :
      goldenToStdEquiv.toAffineEquiv ∘ (goldenIco ∘ IcoVertex.trans) = stellatedIco) ▸
      projectivelyEquiv_comp_affineEquiv _ goldenToStdEquiv.toAffineEquiv)
  obtain ⟨g, hg⟩ := (projectivelyEquiv_def _ _).mp
    (projectivelyEquiv_trans hg1 (projectivelyEquiv_trans h hg2))
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  let T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := DistribMulAction.toLinearEquiv ℝ (Fin 4 → ℝ) M
  have hT (v : IcoVertex) :
      ∃ c : ℝ, c ≠ 0 ∧ T (homVec3 (goldenIco v)) = c • homVec3 (goldenIco v.trans) := by
    have hv := hg v; rw [toProj3_eq_mk, toProj3_eq_mk, Projectivization.PGL.mk_smul_mk] at hv
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mp hv; exact ⟨u, u.ne_zero, hu.symm⟩
  obtain ⟨c₁, _, hc₁⟩ := hT .o1; obtain ⟨c₂, _, hc₂⟩ := hT .o2; obtain ⟨c₃, _, hc₃⟩ := hT .o3
  obtain ⟨c₄, _, hc₄⟩ := hT .o4; obtain ⟨c₅, hc₅_ne, hc₅⟩ := hT .o5
  have hφsq := Real.goldenRatio_sq; have hφpos := Real.goldenRatio_pos
  set u₁ := homVec3 !₂[0, -1, Real.goldenRatio]; set u₂ := homVec3 !₂[Real.goldenRatio, 0, 1]
  set u₃ := homVec3 !₂[1, Real.goldenRatio, 0]; set u₄ := homVec3 !₂[-1, Real.goldenRatio, 0]
  set u₅ := homVec3 !₂[-Real.goldenRatio, 0, 1]; set w₁ := homVec3 (-!₂[0, -1, Real.goldenRatio])
  set w₂ := homVec3 (-!₂[1, Real.goldenRatio, 0]); set w₃ := homVec3 (-!₂[-Real.goldenRatio, 0, 1])
  set w₄ := homVec3 (-!₂[Real.goldenRatio, 0, 1]); set w₅ := homVec3 (-!₂[-1, Real.goldenRatio, 0])
  change T u₁ = c₁ • w₁ at hc₁; change T u₂ = c₂ • w₂ at hc₂; change T u₃ = c₃ • w₃ at hc₃
  change T u₄ = c₄ • w₄ at hc₄; change T u₅ = c₅ • w₅ at hc₅
  have hu₃ : u₃ = -Real.goldenRatio • u₁ + Real.goldenRatio • u₂ + u₅ := by
    ext i; fin_cases i <;> simp [u₁, u₂, u₃, u₅, homVec3_def] <;> nlinarith [hφsq]
  have hu₄ : u₄ = -Real.goldenRatio • u₁ + u₂ + Real.goldenRatio • u₅ := by
    ext i; fin_cases i <;> simp [u₁, u₂, u₄, u₅, homVec3_def] <;> nlinarith [hφsq]
  have hT₃ : c₃ • w₃ = -(Real.goldenRatio • (c₁ • w₁)) + Real.goldenRatio • (c₂ • w₂) + c₅ • w₅ :=
    by simpa [map_add, map_neg, map_smul, hc₁, hc₂, hc₃, hc₅] using congrArg T hu₃
  have hT₄ : c₄ • w₄ = -(Real.goldenRatio • (c₁ • w₁)) + c₂ • w₂ + Real.goldenRatio • (c₅ • w₅) :=
    by simpa [map_add, map_neg, map_smul, hc₁, hc₂, hc₄, hc₅] using congrArg T hu₄
  have h3_0 := congrFun hT₃ 0; have h3_1 := congrFun hT₃ 1; have h3_2 := congrFun hT₃ 2
  have h4_0 := congrFun hT₄ 0; have h4_2 := congrFun hT₄ 2
  simp only [w₁, w₂, w₃, w₄, w₅, homVec3_def, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, neg_neg, neg_zero, mul_zero, mul_one, mul_neg,
    add_zero, zero_add] at h3_0 h3_1 h3_2 h4_0 h4_2
  generalize Real.goldenRatio = φ at hφsq hφpos h3_0 h3_1 h3_2 h4_0 h4_2
  have hc₃₄ : c₃ = c₄ := by linarith
  have hc₂₅ : c₂ = c₅ := (sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination -h3_0 - h4_0 + φ * hc₃₄ : (φ + 1) * (c₅ - c₂) = 0)).resolve_left
    (by linarith))).symm
  have hpoly : (φ ^ 4 + φ ^ 3 + φ - 1) * c₅ = 0 := by
    linear_combination h3_0 + φ * h3_2 + φ ^ 2 * h3_1 - (φ + φ ^ 4) * hc₂₅
  exact hc₅_ne ((mul_eq_zero.mp hpoly).resolve_left
    (by nlinarith [hφsq, hφpos] : 0 < φ ^ 4 + φ ^ 3 + φ - 1).ne')

/-! ### 2. Horizontal Uniqueness and Theorem 1 (`Kepler.tex:239-263`) -/

private def shearZLinearEquiv (a b : ℝ) : Vec3 ≃ₗ[ℝ] Vec3 where
  toFun y := !₂[y 0 - a * y 2, y 1 - b * y 2, y 2]
  invFun y := !₂[y 0 + a * y 2, y 1 + b * y 2, y 2]
  map_add' x y := by rw [PiLp.ext_iff]; intro i; fin_cases i <;> simp <;> ring
  map_smul' r x := by rw [PiLp.ext_iff]; intro i; fin_cases i <;> simp <;> ring
  left_inv y := by rw [PiLp.ext_iff]; intro i; fin_cases i <;> simp
  right_inv y := by rw [PiLp.ext_iff]; intro i; fin_cases i <;> simp
private lemma exists_sheared_horizontalNormalized {p : IcoVertex → Vec3}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p) :
    ∃ p' : IcoVertex → Vec3, ProjectivelyEquiv p p' ∧ IsCoplanarRealization p' ∧
      IsNondegenerate p' ∧ IsHorizontalNormalized p' ∧ upperPentagon p' = upperPentagon p ∧
      p' .o0 0 = 0 ∧ p' .o0 1 = 0 := by
  have hzo := o0_z_ne_zero hnd hh; have hh_in := (isHorizontalNormalized_iff p).mp hh
  let e := (shearZLinearEquiv (p .o0 0 / p .o0 2) (p .o0 1 / p .o0 2)).toAffineEquiv
  let p' : IcoVertex → Vec3 := e ∘ p
  have hpq : ProjectivelyEquiv p p' := projectivelyEquiv_comp_affineEquiv p e
  have hup : upperPentagon p' = upperPentagon p := Polygon.ext fun k ↦ by
    rw [upperPentagon_apply, upperPentagon_apply, PiLp.ext_iff, Fin.forall_fin_two]
    simp [p', e, shearZLinearEquiv, hh_in.1 k]
  exact ⟨p', hpq, hpq.isCoplanarRealization_iff.mp hc, hpq.isNondegenerate_iff.mp hnd,
    (isHorizontalNormalized_iff p').mpr ⟨hh_in.1, hh_in.2⟩, hup,
    by simp [p', e, shearZLinearEquiv, div_mul_cancel₀ _ hzo],
    by simp [p', e, shearZLinearEquiv, div_mul_cancel₀ _ hzo]⟩
private noncomputable def zScaleHomEquiv {α : ℝ} (hα : α ≠ 0) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun w := ![w 0, w 1, α * w 2, (α - 1) * w 2 + w 3]
  invFun w := ![w 0, w 1, α⁻¹ * w 2, (α⁻¹ - 1) * w 2 + w 3]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  left_inv w := by ext i; fin_cases i <;> simp [hα]; linear_combination w 2 * mul_inv_cancel₀ hα
  right_inv w := by ext i; fin_cases i <;> simp [hα]; linear_combination w 2 * mul_inv_cancel₀ hα
private lemma zScaleHomEquiv_vec3 {α : ℝ} (hα : α ≠ 0) (x₀ x₁ x₂ y₀ y₁ y₂ c : ℝ)
    (h0 : x₀ = c * y₀) (h1 : x₁ = c * y₁) (h2 : α * x₂ = c * y₂) (h3 : (α - 1) * x₂ + 1 = c) :
    zScaleHomEquiv hα (homVec3 !₂[x₀, x₁, x₂]) = c • homVec3 !₂[y₀, y₁, y₂] := by
  ext i; fin_cases i <;> simp [zScaleHomEquiv, h0, h1, h2, h3]

private lemma sheared_coords_of_model {p : IcoVertex → Vec3}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) (hh : IsHorizontalNormalized p)
    (ho0 : p .o0 0 = 0) (ho1 : p .o0 1 = 0)
    {X₀ Q₀ R₀ : Polygon Vec2 5} {t : ℝ} (hX₀_nc : NoThreeCollinearPoly X₀)
    (hX₀_0 : X₀ 0 = !₂[0, 0]) (hX₀_1 : X₀ 1 = !₂[1, 0])
    (hQ₀ : IsPentagramImage X₀ Q₀) (hR₀ : IsPentagramImage Q₀ R₀)
    (hR₀_eq : ∀ i, R₀ i = (5 - 3 * t) • X₀ i + !₂[t - 1, t - 1]) (hup : upperPentagon p = X₀) :
    ∃ z_o z_u s : ℝ, z_o ≠ 0 ∧ z_o - 1 ≠ 0 ∧ s ≠ 0 ∧ s * z_o = z_o - 1 ∧ z_u ≠ 0 ∧
      (∀ k : Fin 5, p (IcoVertex.overRing k) = !₂[X₀ k 0, X₀ k 1, 0]) ∧
      (∀ k : Fin 5, p (IcoVertex.underRing k) = !₂[s * Q₀ k 0, s * Q₀ k 1, 1]) ∧
      p .o0 = !₂[0, 0, z_o] ∧ p .u0 = !₂[z_u * (s * (t - 1)), z_u * (s * (t - 1)), z_u] ∧
      z_u * (1 - s * (5 - 3 * t)) = 1 := by
  have hzo0 := o0_z_ne_zero hnd hh; have hzo1 := sub_ne_zero.mpr (o0_z_ne_one hnd hh)
  have hs := div_ne_zero hzo1 hzo0; have hzu0 := u0_z_ne_zero hnd hh
  have hh_in := (isHorizontalNormalized_iff p).mp hh
  have hover (k : Fin 5) : p (IcoVertex.overRing k) = !₂[X₀ k 0, X₀ k 1, 0] := by
    have hk := congrArg (fun P : Polygon Vec2 5 ↦ P k) hup
    rw [upperPentagon_apply, PiLp.ext_iff, Fin.forall_fin_two] at hk
    rw [PiLp.ext_iff]; intro i; fin_cases i; exacts [hk.1, hk.2, hh_in.1 k]
  have hprojO : projThroughO0 p = Q₀ :=
    IsPentagramImage.unique hX₀_nc (hup ▸ isPentagramImage_upperPentagon_projThroughO0 hc hnd hh)
      hQ₀
  have hlow_poly : lowerPentagon p = Q₀.map (homothetyAffineEquiv hs 0) := Polygon.ext fun k ↦ by
    have hk := congrArg (fun P : Polygon Vec2 5 ↦ P k) hprojO
    rw [projThroughO0_apply, ho0, ho1] at hk
    rw [Polygon.map_apply, homothetyAffineEquiv_apply, add_zero, ← hk, PiLp.ext_iff,
      Fin.forall_fin_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero]
    exact ⟨by field_simp [hzo0, hzo1], by field_simp [hzo0, hzo1]⟩
  have hunder (k : Fin 5) : p (IcoVertex.underRing k) =
      !₂[(p .o0 2 - 1) / p .o0 2 * Q₀ k 0, (p .o0 2 - 1) / p .o0 2 * Q₀ k 1, 1] := by
    have hk := congrArg (fun P : Polygon Vec2 5 ↦ P k) hlow_poly
    rw [lowerPentagon_apply, Polygon.map_apply, homothetyAffineEquiv_apply, add_zero,
      PiLp.ext_iff, Fin.forall_fin_two] at hk
    rw [PiLp.ext_iff]; intro i; fin_cases i; exacts [hk.1, hk.2, hh_in.2 k]
  have hprojU : projThroughU0 p = R₀.map (homothetyAffineEquiv hs 0) :=
    IsPentagramImage.unique (noThreeCollinearPoly_lowerPentagon hnd hh)
      (isPentagramImage_lowerPentagon_projThroughU0 hc hnd hh)
      (hlow_poly ▸ (isPentagramImage_map_affineEquiv_iff _).mpr hR₀)
  have hu_at0 := congrArg (fun P : Polygon Vec2 5 ↦ P 0) hprojU
  rw [projThroughU0_apply, hup, hX₀_0, Polygon.map_apply, homothetyAffineEquiv_apply, add_zero,
    hR₀_eq 0, hX₀_0, PiLp.ext_iff, Fin.forall_fin_two] at hu_at0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, zero_add, one_div, inv_mul_eq_iff_eq_mul₀ hzu0] at hu_at0
  have hu_at1 := congrArg (fun P : Polygon Vec2 5 ↦ P 1 0) hprojU
  rw [projThroughU0_apply, hup, hX₀_1, Polygon.map_apply, homothetyAffineEquiv_apply, add_zero,
    hR₀_eq 1, hX₀_1] at hu_at1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one,
    hu_at0.1, one_div, inv_mul_cancel_left₀ hzu0] at hu_at1
  have hzu_rel : p .u0 2 * (1 - (p .o0 2 - 1) / p .o0 2 * (5 - 3 * t)) = 1 := by
    generalize (p .o0 2 - 1) / p .o0 2 = s₀ at hu_at1 ⊢
    have hdiv : (p .u0 2 - 1) / p .u0 2 = s₀ * (5 - 3 * t) := by linear_combination hu_at1
    rw [div_eq_iff hzu0] at hdiv; linear_combination hdiv
  refine ⟨p .o0 2, p .u0 2, (p .o0 2 - 1) / p .o0 2, hzo0, hzo1, hs,
    div_mul_cancel₀ _ hzo0, hzu0, hover, hunder, ?_, ?_, hzu_rel⟩
  · rw [PiLp.ext_iff]; intro i; fin_cases i; exacts [ho0, ho1, rfl]
  · rw [PiLp.ext_iff]; intro i; fin_cases i; exacts [hu_at0.1, hu_at0.2, rfl]

/-- Two horizontally normalized non-degenerate coplanar realizations sharing the same normalized
upper pentagon (`normPentagonPos` or `normPentagonNeg`) are projectively equivalent. -/
theorem projectivelyEquiv_of_horizontalNormalized_eq_upperPentagon
    {p q : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hcp : IsCoplanarRealization p) (hndp : IsNondegenerate p) (hhp : IsHorizontalNormalized p)
    (hcq : IsCoplanarRealization q) (hndq : IsNondegenerate q) (hhq : IsHorizontalNormalized q)
    (hup : upperPentagon p = normPentagonPos ∨ upperPentagon p = normPentagonNeg)
    (hpq : upperPentagon p = upperPentagon q) : ProjectivelyEquiv p q := by
  obtain ⟨p', hpp', hcp', hndp', hhp', hupp', hp'0, hp'1⟩ :=
    exists_sheared_horizontalNormalized hcp hndp hhp
  obtain ⟨q', hqq', hcq', hndq', hhq', hupq', hq'0, hq'1⟩ :=
    exists_sheared_horizontalNormalized hcq hndq hhq
  suffices hmid : ProjectivelyEquiv p' q' from
    projectivelyEquiv_trans hpp' (projectivelyEquiv_trans hmid (projectivelyEquiv_symm hqq'))
  obtain ⟨X₀, Q₀, R₀, t, hX₀_nc, hX₀_0, hX₀_1, hQ₀, hR₀, hR₀_eq, hupX⟩ :
      ∃ X₀ Q₀ R₀ t, NoThreeCollinearPoly X₀ ∧ X₀ 0 = !₂[0, 0] ∧ X₀ 1 = !₂[1, 0] ∧
        IsPentagramImage X₀ Q₀ ∧ IsPentagramImage Q₀ R₀ ∧
        (∀ i, R₀ i = (5 - 3 * t) • X₀ i + !₂[t - 1, t - 1]) ∧ upperPentagon p = X₀ := by
    rcases hup with hpos | hneg
    · exact ⟨normPentagonPos, pentagramPos, iteratedPentagramPos, Real.goldenRatio,
        noThreeCollinearPoly_normPentagonPos, normPentagonPos_zero, normPentagonPos_one,
        iterated_pentagram_normPentagonPos_spec.1, iterated_pentagram_normPentagonPos_spec.2.1,
        iteratedPentagramPos_apply, hpos⟩
    · exact ⟨normPentagonNeg, pentagramNeg, iteratedPentagramNeg, Real.goldenConj,
        noThreeCollinearPoly_normPentagonNeg, normPentagonNeg_zero, normPentagonNeg_one,
        iterated_pentagram_normPentagonNeg_spec.1, iterated_pentagram_normPentagonNeg_spec.2.1,
        iteratedPentagramNeg_apply, hneg⟩
  obtain ⟨z_o, z_u, s_p, hzo0, hzo1, hsp_ne, hsp_zo, hzu0, hover_p, hunder_p, ho0_p, hu0_p,
    hzu_rel⟩ := sheared_coords_of_model hcp' hndp' hhp' hp'0 hp'1 hX₀_nc hX₀_0 hX₀_1 hQ₀ hR₀
      hR₀_eq (hupp'.trans hupX)
  obtain ⟨z'_o, z'_u, s_q, hzo'0, hzo'1, hsq_ne, hsq_zo', hzu'0, hover_q, hunder_q, ho0_q, hu0_q,
    hzu'_rel⟩ := sheared_coords_of_model hcq' hndq' hhq' hq'0 hq'1 hX₀_nc hX₀_0 hX₀_1 hQ₀ hR₀
      hR₀_eq (hupq'.trans (hpq.symm.trans hupX))
  obtain ⟨α, hα, hα_sq⟩ : ∃ α : ℝ, α ≠ 0 ∧ α * s_q = s_p :=
    ⟨s_p / s_q, div_ne_zero hsp_ne hsq_ne, div_mul_cancel₀ s_p hsq_ne⟩
  refine projectivelyEquiv_of_linearEquiv (zScaleHomEquiv hα) fun v ↦ ?_
  have hv_cases : v = .o0 ∨ v = .u0 ∨ (∃ k, IcoVertex.overRing k = v) ∨
      (∃ k, IcoVertex.underRing k = v) := by decide +revert
  rcases hv_cases with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨c_o, hco_ne, hco_mul⟩ : ∃ c_o : ℝ, c_o ≠ 0 ∧ c_o * (z'_o - 1) = z_o - 1 :=
      ⟨(z_o - 1) / (z'_o - 1), div_ne_zero hzo1 hzo'1, div_mul_cancel₀ _ hzo'1⟩
    have hα_zo : α * z_o = c_o * z'_o := mul_left_cancel₀ hsq_ne <| by
      linear_combination z_o * hα_sq + hsp_zo - hco_mul - c_o * hsq_zo'
    exact ⟨c_o, hco_ne, ho0_p ▸ ho0_q ▸ zScaleHomEquiv_vec3 hα 0 0 z_o 0 0 z'_o c_o (by ring)
      (by ring) hα_zo (by linear_combination hα_zo + hco_mul)⟩
  · obtain ⟨c_u, hcu_ne, hcu_mul⟩ : ∃ c_u : ℝ, c_u ≠ 0 ∧ c_u * z'_u = α * z_u :=
      ⟨α * z_u / z'_u, div_ne_zero (mul_ne_zero hα hzu0) hzu'0, div_mul_cancel₀ _ hzu'0⟩
    have hxy : z_u * (s_p * (t - 1)) = c_u * (z'_u * (s_q * (t - 1))) := by
      linear_combination -z_u * (t - 1) * hα_sq - s_q * (t - 1) * hcu_mul
    exact ⟨c_u, hcu_ne, hu0_p ▸ hu0_q ▸ zScaleHomEquiv_vec3 hα _ _ z_u _ _ z'_u c_u hxy hxy
      hcu_mul.symm (by linear_combination -hzu_rel + z_u * (5 - 3 * t) * hα_sq -
        (1 - s_q * (5 - 3 * t)) * hcu_mul + c_u * hzu'_rel)⟩
  · exact ⟨1, one_ne_zero, hover_p k ▸ hover_q k ▸ zScaleHomEquiv_vec3 hα _ _ 0 _ _ 0 1
      (by ring) (by ring) (by ring) (by ring)⟩
  · exact ⟨α, hα, hunder_p k ▸ hunder_q k ▸ zScaleHomEquiv_vec3 hα _ _ 1 _ _ 1 α
      (by linear_combination -Q₀ k 0 * hα_sq) (by linear_combination -Q₀ k 1 * hα_sq)
      (by ring) (by ring)⟩

private lemma vec2_eta (v : Vec2) : (!₂[v 0, v 1] : Vec2) = v := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]; exact ⟨rfl, rfl⟩

private noncomputable def liftPlanarAffineEquiv (e : Vec2 ≃ᵃ[ℝ] Vec2) : Vec3 ≃ᵃ[ℝ] Vec3 :=
  let L : Vec3 ≃ₗ[ℝ] Vec3 :=
    { toFun := fun y ↦ !₂[e.linear !₂[y 0, y 1] 0, e.linear !₂[y 0, y 1] 1, y 2]
      invFun := fun y ↦ !₂[e.linear.symm !₂[y 0, y 1] 0, e.linear.symm !₂[y 0, y 1] 1, y 2]
      map_add' := fun x y ↦ by
        have hxy : (!₂[x 0 + y 0, x 1 + y 1] : Vec2) = !₂[x 0, x 1] + !₂[y 0, y 1] := by
          rw [PiLp.ext_iff, Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
        rw [PiLp.ext_iff]; intro i; fin_cases i <;> simp [hxy, map_add]
      map_smul' := fun r x ↦ by
        have hrx : (!₂[r * x 0, r * x 1] : Vec2) = r • !₂[x 0, x 1] := by
          rw [PiLp.ext_iff, Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
        rw [PiLp.ext_iff]; intro i; fin_cases i <;> simp [hrx]
      left_inv := fun y ↦ by rw [PiLp.ext_iff]; intro i; fin_cases i <;> simp [vec2_eta]
      right_inv := fun y ↦ by rw [PiLp.ext_iff]; intro i; fin_cases i <;> simp [vec2_eta] }
  L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (!₂[e 0 0, e 0 1, 0] : Vec3))
private lemma liftPlanarAffineEquiv_xy_and_z (e : Vec2 ≃ᵃ[ℝ] Vec2) (y : Vec3) :
    !₂[liftPlanarAffineEquiv e y 0, liftPlanarAffineEquiv e y 1] = e !₂[y 0, y 1] ∧
      liftPlanarAffineEquiv e y 2 = y 2 := by
  have hdecomp : e !₂[y 0, y 1] = e.linear !₂[y 0, y 1] + e 0 := by
    simpa [vadd_eq_add] using e.map_vadd (0 : Vec2) !₂[y 0, y 1]
  refine ⟨?_, by simp [liftPlanarAffineEquiv, vadd_eq_add]⟩
  rw [hdecomp, PiLp.ext_iff, Fin.forall_fin_two]
  exact ⟨by simp [liftPlanarAffineEquiv, vadd_eq_add], by simp [liftPlanarAffineEquiv, vadd_eq_add]⟩
private lemma exists_normalized_upperPentagon_of_realization {p : IcoVertex → Vec3}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) :
    ∃ p' : IcoVertex → Vec3, ProjectivelyEquiv p p' ∧ IsCoplanarRealization p' ∧
      IsNondegenerate p' ∧ IsHorizontalNormalized p' ∧
      (upperPentagon p' = normPentagonPos ∨ upperPentagon p' = normPentagonNeg) := by
  obtain ⟨p₁, hp₁, hc₁, hnd₁, hh₁⟩ := exists_horizontalNormalized_of_realization hc hnd
  set X := upperPentagon p₁
  have hd : (X 1 - X 0) 0 * (X 4 - X 0) 1 - (X 1 - X 0) 1 * (X 4 - X 0) 0 ≠ 0 := by
    have hnc := (noThreeCollinearPoly_iff X).mp (noThreeCollinearPoly_upperPentagon hnd₁ hh₁)
      0 1 4 (by decide) (by decide) (by decide)
    rw [collinear_iff_det_eq_zero] at hnc; intro h0; apply hnc
    simp only [Matrix.det_fin_three, homVec2_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    simp only [PiLp.sub_apply] at h0; linear_combination h0
  let e₂ : Vec2 ≃ᵃ[ℝ] Vec2 := (basis2AffineEquiv (X 0) (X 1 - X 0) (X 4 - X 0) hd).symm
  let p₂ : IcoVertex → Vec3 := liftPlanarAffineEquiv e₂ ∘ p₁
  have hp₁₂ := projectivelyEquiv_comp_affineEquiv p₁ (liftPlanarAffineEquiv e₂)
  have hc₂ := hp₁₂.isCoplanarRealization_iff.mp hc₁; have hnd₂ := hp₁₂.isNondegenerate_iff.mp hnd₁
  have hh₁_in := (isHorizontalNormalized_iff p₁).mp hh₁
  have hh₂ : IsHorizontalNormalized p₂ := (isHorizontalNormalized_iff p₂).mpr
    ⟨fun k ↦ (liftPlanarAffineEquiv_xy_and_z e₂ _).2.trans (hh₁_in.1 k),
     fun k ↦ (liftPlanarAffineEquiv_xy_and_z e₂ _).2.trans (hh₁_in.2 k)⟩
  have hup_map : upperPentagon p₂ = X.map e₂ := Polygon.ext fun k ↦ by
    rw [upperPentagon_apply, Polygon.map_apply, upperPentagon_apply]
    exact (liftPlanarAffineEquiv_xy_and_z e₂ (p₁ (IcoVertex.overRing k))).1
  obtain ⟨Q, R, hQ, hR, hHom⟩ := iterated_pentagram_homothetic_of_horizontalNormalized hc₂ hnd₂ hh₂
  refine ⟨p₂, projectivelyEquiv_trans hp₁ hp₁₂, hc₂, hnd₂, hh₂,
    eq_normPentagonPos_or_normPentagonNeg_of_normalized
      (noThreeCollinearPoly_upperPentagon hnd₂ hh₂)
      (by rw [hup_map, Polygon.map_apply]; exact (AffineEquiv.symm_apply_eq _).mpr (by simp))
      (by rw [hup_map, Polygon.map_apply]; exact (AffineEquiv.symm_apply_eq _).mpr (by simp))
      (by rw [hup_map, Polygon.map_apply]; exact (AffineEquiv.symm_apply_eq _).mpr (by simp))
      hQ hR hHom⟩

/-- **Theorem 1** (`Kepler.tex:239-260`): every 12-point configuration in `ℝ³` satisfying all
12 pentagon coplanarities in `D` and the non-degeneracy assumptions `ND` is projectively equivalent
to `stdIco` or to `stellatedIco`, and not to both. -/
theorem realization_projectivelyEquiv_stdIco_or_stellatedIco
    {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) :
    (ProjectivelyEquiv p stdIco ∧ ¬ ProjectivelyEquiv p stellatedIco) ∨
      (ProjectivelyEquiv p stellatedIco ∧ ¬ ProjectivelyEquiv p stdIco) := by
  obtain ⟨p', hp', hcp', hndp', hhp', hupp'⟩ :=
    exists_normalized_upperPentagon_of_realization hc hnd
  obtain ⟨s₁, hs₁, hcs₁, hnds₁, hhs₁, hups₁⟩ := exists_normalized_upperPentagon_of_realization
    isCoplanarRealization_stdIco isNondegenerate_stdIco
  obtain ⟨s₂, hs₂, hcs₂, hnds₂, hhs₂, hups₂⟩ := exists_normalized_upperPentagon_of_realization
    isCoplanarRealization_stellatedIco isNondegenerate_stellatedIco
  have hne_s : upperPentagon s₁ ≠ upperPentagon s₂ := fun heq ↦
    not_projectivelyEquiv_stdIco_stellatedIco <| projectivelyEquiv_trans hs₁ <|
      projectivelyEquiv_trans (projectivelyEquiv_of_horizontalNormalized_eq_upperPentagon
        hcs₁ hnds₁ hhs₁ hcs₂ hnds₂ hhs₂ hups₁ heq) (projectivelyEquiv_symm hs₂)
  have hmatch : upperPentagon p' = upperPentagon s₁ ∨ upperPentagon p' = upperPentagon s₂ := by
    rcases hupp' with h | h <;> rcases hups₁ with h1 | h1 <;> rcases hups₂ with h2 | h2 <;>
      simp_all
  rcases hmatch with hm1 | hm2
  · have hp_std : ProjectivelyEquiv p stdIco := projectivelyEquiv_trans hp' <|
      projectivelyEquiv_trans (projectivelyEquiv_of_horizontalNormalized_eq_upperPentagon
        hcp' hndp' hhp' hcs₁ hnds₁ hhs₁ hupp' hm1) (projectivelyEquiv_symm hs₁)
    exact Or.inl ⟨hp_std, fun hp_stel ↦ not_projectivelyEquiv_stdIco_stellatedIco
      (projectivelyEquiv_trans (projectivelyEquiv_symm hp_std) hp_stel)⟩
  · have hp_stel : ProjectivelyEquiv p stellatedIco := projectivelyEquiv_trans hp' <|
      projectivelyEquiv_trans (projectivelyEquiv_of_horizontalNormalized_eq_upperPentagon
        hcp' hndp' hhp' hcs₂ hnds₂ hhs₂ hupp' hm2) (projectivelyEquiv_symm hs₂)
    exact Or.inr ⟨hp_stel, fun hp_std ↦ not_projectivelyEquiv_stdIco_stellatedIco
      (projectivelyEquiv_trans (projectivelyEquiv_symm hp_std) hp_stel)⟩

/-- Vertex-set form of **Theorem 1** (`Kepler.tex:242-259`): every non-degenerate coplanar
realization of `D` is projectively equivalent to a realization `p'` whose vertex set equals
`Set.range stdIco` and which equals either `stdIco` or `stellatedIco = stdIco ∘ IcoVertex.trans`. -/
theorem exists_projectivelyEquiv_canonical_vertexSet
    {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) :
    ∃ p' : IcoVertex → EuclideanSpace ℝ (Fin 3),
      ProjectivelyEquiv p p' ∧ Set.range p' = Set.range stdIco ∧
        (p' = stdIco ∨ p' = stellatedIco) := by
  rcases realization_projectivelyEquiv_stdIco_or_stellatedIco hc hnd with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact ⟨stdIco, h1, rfl, Or.inl rfl⟩
  · exact ⟨stellatedIco, h2, range_stellatedIco, Or.inr rfl⟩

/-- `IsMatroidRealization` is invariant under projective equivalence (`PGL(4, ℝ)`). -/
theorem ProjectivelyEquiv.isMatroidRealization_iff
    {p q : IcoVertex → EuclideanSpace ℝ (Fin 3)} (hpq : ProjectivelyEquiv p q) :
    IsMatroidRealization p ↔ IsMatroidRealization q := by
  rw [Papers.arxiv_2603_19827.isMatroidRealization_iff,
    Papers.arxiv_2603_19827.isMatroidRealization_iff]
  exact and_congr
    (forall_congr' fun s ↦ imp_congr_right fun _ ↦ not_congr (hpq.coplanar_image_iff s))
    (forall_congr' fun s ↦ imp_congr_right fun _ ↦ not_congr (hpq.collinear_image_iff s))

/-- Matroid-realization form of **Theorem 1** (`Kepler.tex:239-263`). -/
theorem matroidRealization_projectivelyEquiv_stdIco_or_stellatedIco
    {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoplanarRealization p) (hm : IsMatroidRealization p) :
    (ProjectivelyEquiv p stdIco ∧ ¬ ProjectivelyEquiv p stellatedIco) ∨
      (ProjectivelyEquiv p stellatedIco ∧ ¬ ProjectivelyEquiv p stdIco) :=
  realization_projectivelyEquiv_stdIco_or_stellatedIco hc (hm.isNondegenerate hc)

/-- For any coplanar realization `p` of `D`, `IsNondegenerate p` is equivalent to
`IsMatroidRealization p`. -/
theorem isNondegenerate_iff_isMatroidRealization_of_coplanar
    {p : IcoVertex → EuclideanSpace ℝ (Fin 3)} (hc : IsCoplanarRealization p) :
    IsNondegenerate p ↔ IsMatroidRealization p := by
  refine ⟨fun hnd ↦ ?_, fun hm ↦ hm.isNondegenerate hc⟩
  rcases realization_projectivelyEquiv_stdIco_or_stellatedIco hc hnd with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact h1.isMatroidRealization_iff.mpr isMatroidRealization_stdIco
  · exact h2.isMatroidRealization_iff.mpr isMatroidRealization_stellatedIco

/-! ### 3. Theorem 2 (`RealizationSpace`) and Star-Pentagram Regularity (`Kepler.tex:278-290`) -/

/-- A non-degenerate coplanar realization of the icosahedral configuration `D` in `ℝ³`. -/
abbrev Realization : Type :=
  { p : IcoVertex → EuclideanSpace ℝ (Fin 3) // IsCoplanarRealization p ∧ IsNondegenerate p }

/-- Setoid on `Realization` identifying projectively equivalent realizations under `PGL(4, ℝ)`. -/
def realizationSetoid : Setoid Realization where
  r p q := ProjectivelyEquiv p.1 q.1
  iseqv := ⟨fun p ↦ projectivelyEquiv_refl p.1, fun h ↦ projectivelyEquiv_symm h,
    fun h1 h2 ↦ projectivelyEquiv_trans h1 h2⟩

/-- Realization space of the great dodecahedron modulo `PGL(4, ℝ)` (`Kepler.tex:285-290`). -/
abbrev RealizationSpace : Type := Quotient realizationSetoid

/-- Point in `RealizationSpace` representing the great dodecahedron `G` (`stdIco`). -/
noncomputable def greatDodecahedronPt : RealizationSpace :=
  Quotient.mk realizationSetoid ⟨stdIco, isCoplanarRealization_stdIco, isNondegenerate_stdIco⟩

/-- Point in `RealizationSpace` representing the small stellated dodecahedron `G*`
(`stellatedIco`). -/
noncomputable def smallStellatedDodecahedronPt : RealizationSpace :=
  Quotient.mk realizationSetoid
    ⟨stellatedIco, isCoplanarRealization_stellatedIco, isNondegenerate_stellatedIco⟩

/-- `greatDodecahedronPt` and `smallStellatedDodecahedronPt` are distinct in `RealizationSpace`. -/
theorem greatDodecahedronPt_ne_smallStellatedDodecahedronPt :
    greatDodecahedronPt ≠ smallStellatedDodecahedronPt := fun h ↦
  not_projectivelyEquiv_stdIco_stellatedIco (Quotient.exact h)

/-- **Theorem 2** (`Kepler.tex:287-290`): every point of `RealizationSpace` is either the great
dodecahedron `G` or the small stellated dodecahedron `G*`. -/
theorem realizationSpace_eq_great_or_smallStellated (x : RealizationSpace) :
    x = greatDodecahedronPt ∨ x = smallStellatedDodecahedronPt := by
  induction x using Quotient.ind with | _ p =>
  rcases realization_projectivelyEquiv_stdIco_or_stellatedIco p.2.1 p.2.2 with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact Or.inl (Quotient.sound h1)
  · exact Or.inr (Quotient.sound h2)

/-- **Theorem 2** (cardinality form, `Kepler.tex:287-290`): `RealizationSpace` has size `2`. -/
theorem card_realizationSpace : Nat.card RealizationSpace = 2 := by
  classical
  refine (Nat.card_congr {
    toFun := fun x ↦ decide (x = greatDodecahedronPt)
    invFun := fun b ↦ if b then greatDodecahedronPt else smallStellatedDodecahedronPt
    left_inv := fun x ↦ by
      rcases realizationSpace_eq_great_or_smallStellated x with rfl | rfl <;>
        simp [greatDodecahedronPt_ne_smallStellatedDodecahedronPt.symm]
    right_inv := fun b ↦ by
      cases b <;> simp [greatDodecahedronPt_ne_smallStellatedDodecahedronPt.symm] }).trans
    (by simp)

private lemma inner_stdIco_of_adj_pub {u v : IcoVertex}
    (huv : SimpleGraph.icosahedronGraph.Adj (toIcoGraphVertex u) (toIcoGraphVertex v)) :
    ⟪stdIco u, stdIco v⟫_ℝ = 1 / √5 := by
  have hd := dist_sq_stdIco_of_adj huv
  rw [dist_eq_norm, norm_sub_sq_real, norm_stdIco, norm_stdIco] at hd; linear_combination -hd / 2
private lemma stellated_face_adj_anti (k : Fin 12) (i : Fin 5) :
    SimpleGraph.icosahedronGraph.Adj (toIcoGraphVertex (pentagonTuple k i).trans.antipode)
      (toIcoGraphVertex (pentagonTuple k (i + 1)).trans) := by revert k i; decide
private lemma stellated_face_adj_skip (k : Fin 12) (i : Fin 5) :
    SimpleGraph.icosahedronGraph.Adj (toIcoGraphVertex (pentagonTuple k (i - 1)).trans)
      (toIcoGraphVertex (pentagonTuple k (i + 1)).trans) := by revert k i; decide
private lemma inner_stellatedIco_edge (k : Fin 12) (i : Fin 5) :
    ⟪stellatedIco (pentagonTuple k i), stellatedIco (pentagonTuple k (i + 1))⟫_ℝ = -1 / √5 := by
  have ha := inner_stdIco_of_adj_pub (stellated_face_adj_anti k i)
  rw [stdIco_antipode, inner_neg_left, ← stellatedIco_apply, ← stellatedIco_apply] at ha
  linear_combination -ha

/-- Every face edge of the great dodecahedron `stdIco` (`G`) has squared length `2 - 2 / √5`
(`Kepler.tex:278`). -/
theorem dist_sq_greatDodecahedron_face_edge (k : Fin 12) (i : Fin 5) :
    dist (stdIco (pentagonTuple k i)) (stdIco (pentagonTuple k (i + 1))) ^ 2 = 2 - 2 / √5 :=
  dist_sq_stdIco_of_adj (pentagonTuple_edge_adj k i)

/-- Every face edge of the small stellated dodecahedron `stellatedIco` (`G*`) has squared length
`2 + 2 / √5` (`Kepler.tex:279`). -/
theorem dist_sq_smallStellated_face_edge (k : Fin 12) (i : Fin 5) :
    dist (stellatedIco (pentagonTuple k i)) (stellatedIco (pentagonTuple k (i + 1))) ^ 2 =
      2 + 2 / √5 := by
  rw [dist_eq_norm, norm_sub_sq_real, inner_stellatedIco_edge, stellatedIco_apply,
    stellatedIco_apply, norm_stdIco, norm_stdIco]; ring

/-- Inner-product law for every star-pentagram face corner of `stellatedIco` (`G*`), proving all
12 star-pentagram faces have equal edge length `√(2 + 2 / √5)` and identical `36° = π / 5` corner
angles (`Kepler.tex:279`). -/
theorem cos_angle_smallStellated_face_corner (k : Fin 12) (i : Fin 5) :
    ⟪stellatedIco (pentagonTuple k (i - 1)) - stellatedIco (pentagonTuple k i),
      stellatedIco (pentagonTuple k (i + 1)) - stellatedIco (pentagonTuple k i)⟫_ℝ =
      (2 + 2 / √5) * Real.cos (Real.pi / 5) := by
  have h1 : ⟪stellatedIco (pentagonTuple k (i - 1)), stellatedIco (pentagonTuple k i)⟫_ℝ =
      -1 / √5 := by simpa [sub_add_cancel i 1] using inner_stellatedIco_edge k (i - 1)
  have h3 : ⟪stellatedIco (pentagonTuple k (i - 1)), stellatedIco (pentagonTuple k (i + 1))⟫_ℝ =
      1 / √5 := by
    simpa [stellatedIco_apply] using inner_stdIco_of_adj_pub (stellated_face_adj_skip k i)
  have h0 : ⟪stellatedIco (pentagonTuple k i), stellatedIco (pentagonTuple k i)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, stellatedIco_apply, norm_stdIco, one_pow]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h3, h1, inner_stellatedIco_edge k i, h0,
    Real.cos_pi_div_five]
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  field_simp [h5ne]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

/-! ### 4. Un-normalized Realization Counterexample to Literal Theorem 3 (`Kepler.tex:325-328`) -/

/-- Non-degenerate coplanar realization of `D` projectively equivalent to `stdIco` whose upper and
lower pentagonal planes are not parallel (`Kepler.tex:325-328`). -/
noncomputable def unnormalizedIco (v : IcoVertex) : EuclideanSpace ℝ (Fin 3) :=
  (1 / (10 + goldenIco v 0)) • goldenIco v
theorem unnormalizedIco_apply (v : IcoVertex) :
    unnormalizedIco v = (1 / (10 + goldenIco v 0)) • goldenIco v := by rfl
private lemma ten_add_goldenIco_zero_ne_zero (v : IcoVertex) : 10 + goldenIco v 0 ≠ 0 := by
  have h5lt : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hφ_lt : Real.goldenRatio < 2 := by rw [Real.goldenRatio]; linarith
  have hφ_pos := Real.goldenRatio_pos; cases v with
  | o0 | o1 => change 10 + (0 : ℝ) ≠ 0; linarith
  | u0 | u1 => change 10 + -(0 : ℝ) ≠ 0; linarith
  | o2 => change 10 + Real.goldenRatio ≠ 0; linarith
  | o5 | u2 => change 10 + -Real.goldenRatio ≠ 0; linarith
  | o3 => change 10 + (1 : ℝ) ≠ 0; linarith
  | o4 | u3 => change 10 + -(1 : ℝ) ≠ 0; linarith
  | u4 => change 10 + -(-1 : ℝ) ≠ 0; linarith
  | u5 => change 10 + - -Real.goldenRatio ≠ 0; linarith

/-- `stdIco` and `unnormalizedIco` are projectively equivalent under `PGL(4, ℝ)`. -/
theorem projectivelyEquiv_stdIco_unnormalizedIco : ProjectivelyEquiv stdIco unnormalizedIco := by
  have hg1 : ProjectivelyEquiv stdIco goldenIco := projectivelyEquiv_symm
    ((funext goldenToStdEquiv_goldenIco : goldenToStdEquiv.toAffineEquiv ∘ goldenIco = stdIco) ▸
      projectivelyEquiv_comp_affineEquiv goldenIco goldenToStdEquiv.toAffineEquiv)
  let T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun w ↦ ![w 0, w 1, w 2, w 0 + 10 * w 3]
      invFun := fun w ↦ ![w 0, w 1, w 2, (w 3 - w 0) / 10]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp; ring
      left_inv := fun w ↦ by ext i; fin_cases i <;> simp
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp; ring }
  refine projectivelyEquiv_trans hg1 (projectivelyEquiv_of_linearEquiv T fun v ↦ ?_)
  have hc := ten_add_goldenIco_zero_ne_zero v; refine ⟨10 + goldenIco v 0, hc, ?_⟩
  ext i; fin_cases i <;> simp [T, unnormalizedIco_apply, homVec3_def, mul_inv_cancel_left₀ hc]; ring

/-- `unnormalizedIco` satisfies all 12 pentagon coplanarities in `D`. -/
theorem isCoplanarRealization_unnormalizedIco : IsCoplanarRealization unnormalizedIco :=
  projectivelyEquiv_stdIco_unnormalizedIco.isCoplanarRealization_iff.mp isCoplanarRealization_stdIco

/-- `unnormalizedIco` satisfies the non-degeneracy conditions `IsNondegenerate`. -/
theorem isNondegenerate_unnormalizedIco : IsNondegenerate unnormalizedIco :=
  projectivelyEquiv_stdIco_unnormalizedIco.isNondegenerate_iff.mp isNondegenerate_stdIco

/-- `unnormalizedIco` satisfies the full matroid non-degeneracy condition `IsMatroidRealization`. -/
theorem isMatroidRealization_unnormalizedIco : IsMatroidRealization unnormalizedIco :=
  projectivelyEquiv_stdIco_unnormalizedIco.isMatroidRealization_iff.mp isMatroidRealization_stdIco

/-- Without the standing parallel-planes normalization `A ∥ B` (`Kepler.tex:297-298`), the upper
pentagon `X = (o1, ..., o5)` of `unnormalizedIco` does not satisfy `P²(X) ~ X` under any planar
affine parameterization `ι : ℝ² →ᵃ[ℝ] ℝ³` (`Kepler.tex:325-328`). -/
theorem not_iterated_pentagram_homothetic_unnormalizedIco
    (ι : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    {X : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hX : ∀ k : Fin 5, ι (X k) = unnormalizedIco (IcoVertex.overRing k)) :
    ¬ ∃ Q R : Polygon (EuclideanSpace ℝ (Fin 2)) 5,
      IsPentagramImage X Q ∧ IsPentagramImage Q R ∧ IsHomothetic R X := by
  rintro ⟨Q, R, hQ, hR, hHom⟩
  have hnc : NoThreeCollinearPoly X := by
    rw [noThreeCollinearPoly_iff]; intro i j k hij hik hjk hcol
    have himg : ι '' ({X i, X j, X k} : Set Vec2) =
        {unnormalizedIco (IcoVertex.overRing i), unnormalizedIco (IcoVertex.overRing j),
          unnormalizedIco (IcoVertex.overRing k)} := by ext; simp [hX]
    have hcol3 : Collinear ℝ (ι '' ({X i, X j, X k} : Set Vec2)) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
      obtain ⟨p₀, v, hv⟩ := hcol; refine ⟨ι p₀, ι.linear v, fun _ ⟨x, hx, hux⟩ ↦ ?_⟩
      obtain ⟨r, rfl⟩ := hv x hx; exact ⟨r, hux ▸ by rw [ι.map_vadd, LinearMap.map_smul]⟩
    have hinj : Function.Injective IcoVertex.overRing := by decide
    exact isNondegenerate_unnormalizedIco.not_collinear_triple _ _ _
      (hinj.ne hij) (hinj.ne hik) (hinj.ne hjk) (himg ▸ hcol3)
  obtain ⟨Y, t, ht_sq, hY_diff, hXY⟩ : ∃ (Y : Polygon Vec2 5) (t : ℝ),
      t ^ 2 = t + 1 ∧ Y 2 - Y 3 = (t - 1) • (Y 1 - Y 4) ∧ IsAffineImagePoly X Y := by
    rcases pentagon_affineImage_of_iterated_pentagram_homothetic hnc hQ hR hHom with h1 | h2
    · exact ⟨normPentagonPos, Real.goldenRatio, Real.goldenRatio_sq,
        by rw [PiLp.ext_iff, Fin.forall_fin_two]; simp,
        h1.trans isAffineImagePoly_normPentagonPos_regularPentagon.symm⟩
    · exact ⟨normPentagonNeg, Real.goldenConj, goldenConj_sq_eq,
        by rw [PiLp.ext_iff, Fin.forall_fin_two]; simp,
        h2.trans isAffineImagePoly_normPentagonNeg_regularPentagram.symm⟩
  obtain ⟨e, rfl⟩ := (isAffineImagePoly_iff _ _).mp hXY
  let f : Vec2 →ᵃ[ℝ] Vec3 := ι.comp e.toAffineMap
  have hf_sub (i j : Fin 5) :
      unnormalizedIco (IcoVertex.overRing i) - unnormalizedIco (IcoVertex.overRing j) =
        f.linear (Y i - Y j) := by
    rw [← hX i, ← hX j, Polygon.map_apply, Polygon.map_apply]
    exact (f.linear_apply_vsub (Y i) (Y j)).symm
  have h3d : unnormalizedIco .o3 - unnormalizedIco .o4 =
      (t - 1) • (unnormalizedIco .o2 - unnormalizedIco .o5) := by
    change unnormalizedIco (IcoVertex.overRing 2) - unnormalizedIco (IcoVertex.overRing 3) =
      (t - 1) • (unnormalizedIco (IcoVertex.overRing 1) - unnormalizedIco (IcoVertex.overRing 4))
    rw [hf_sub 2 3, hf_sub 1 4, hY_diff, map_smul]
  have hz2 := congrArg (fun v : Vec3 ↦ v 2) h3d
  change (1 / (10 + (1 : ℝ))) * 0 - (1 / (10 + (-1 : ℝ))) * 0 =
    (t - 1) * ((1 / (10 + Real.goldenRatio)) * 1 - (1 / (10 + -Real.goldenRatio)) * 1) at hz2
  simp only [mul_zero, sub_zero, one_div, mul_one] at hz2
  have hinv_ne : (10 + Real.goldenRatio)⁻¹ - (10 + -Real.goldenRatio)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ by linarith [inv_inj.mp heq, Real.goldenRatio_pos]
  rw [(by linarith [(mul_eq_zero.mp hz2.symm).resolve_right hinv_ne] : t = 1)] at ht_sq
  norm_num at ht_sq

/-- In `unnormalizedIco`, the upper and lower pentagonal planes `A` and `B` are not parallel. -/
theorem not_parallel_planes_unnormalizedIco :
    ¬ (affineSpan ℝ (unnormalizedIco '' Set.range IcoVertex.overRing) ∥
      affineSpan ℝ (unnormalizedIco '' Set.range IcoVertex.underRing)) := by
  intro hpar; set S := unnormalizedIco '' Set.range IcoVertex.overRing; set A := affineSpan ℝ S
  have hA_copl : Coplanar ℝ S :=
    ((isCoplanarRealization_iff unnormalizedIco).mp isCoplanarRealization_unnormalizedIco 0).subset
      (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by fin_cases k <;> rfl⟩)
  have hsub3 : ({unnormalizedIco .o1, unnormalizedIco .o2, unnormalizedIco .o3} : Set Vec3) ⊆ S :=
    by rintro x (rfl | rfl | rfl); exacts [⟨.o1, ⟨0, rfl⟩, rfl⟩, ⟨.o2, ⟨1, rfl⟩, rfl⟩,
      ⟨.o3, ⟨2, rfl⟩, rfl⟩]
  have hgt1 : 1 < Module.finrank ℝ
      (vectorSpan ℝ ({unnormalizedIco .o1, unnormalizedIco .o2, unnormalizedIco .o3} : Set _)) := by
    by_contra hle1; exact isNondegenerate_unnormalizedIco.not_collinear_triple .o1 .o2 .o3
      (by decide) (by decide) (by decide) (collinear_iff_finrank_le_one.mpr (by omega))
  have hA_rank : Module.finrank ℝ A.direction = Module.finrank ℝ Vec2 := by
    have := Submodule.finrank_mono (vectorSpan_mono ℝ hsub3); have := hA_copl.finrank_le_two
    rw [direction_affineSpan, finrank_euclideanSpace_fin]; omega
  let eA : A.direction ≃ₗ[ℝ] Vec2 := LinearEquiv.ofFinrankEq A.direction Vec2 hA_rank
  set p₀ := unnormalizedIco .o1; have hp₀ : p₀ ∈ A := subset_affineSpan ℝ S ⟨.o1, ⟨0, rfl⟩, rfl⟩
  let ι : Vec2 →ᵃ[ℝ] Vec3 := (AffineEquiv.vaddConst ℝ p₀).toAffineMap.comp
    (A.direction.subtype.comp eA.symm.toLinearMap).toAffineMap
  have hι_apply (u : Vec2) : ι u = (eA.symm u : Vec3) +ᵥ p₀ := rfl
  have hι_inj : Function.Injective ι := fun u v huv ↦
    eA.symm.injective (Subtype.ext (vadd_right_cancel p₀ huv))
  have hι_range : Set.range ι = A := by
    ext x; rw [Set.mem_range, SetLike.mem_coe]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ AffineSubspace.vadd_mem_of_mem_direction (eA.symm u).2 hp₀,
      fun hx ↦ ⟨eA ⟨x -ᵥ p₀, AffineSubspace.vsub_mem_direction hx hp₀⟩, by simp [hι_apply]⟩⟩
  let X : Polygon Vec2 5 := ⟨fun k ↦ eA ⟨unnormalizedIco (IcoVertex.overRing k) -ᵥ p₀,
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S ⟨_, ⟨k, rfl⟩, rfl⟩) hp₀⟩⟩
  have hX (k : Fin 5) : ι (X k) = unnormalizedIco (IcoVertex.overRing k) := by simp [X, hι_apply]
  exact not_iterated_pentagram_homothetic_unnormalizedIco ι hX
    (iterated_pentagram_homothetic_of_parallel isCoplanarRealization_unnormalizedIco
      isNondegenerate_unnormalizedIco hpar hι_inj hι_range hX).2

end Papers.arxiv_2603_19827

end
