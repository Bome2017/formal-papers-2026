module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, Wei Wang, "A Boundary
   Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703,
   https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, and Wei Wang,
"A Boundary Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703 (v1),
https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 Zhengyu Wu, Jun Liu,
and Wei Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2602_23703/README.md.
-/

public import Papers.arxiv_2602_23703.ElasticBetti
public import TauCeti.Analysis.Green.Jordan

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Curve.Circle.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.Topology.JordanCurve.Path

/-!
# Linear Elastic Dirichlet BVP Linearity and Uniqueness on Bounded Jordan Domains

Well-posedness, $\mathbb{R}$-linearity (homogeneity and superposition), and classical uniqueness of
the plane-strain linear elasticity Dirichlet boundary value problem $L^T c(E, \nu) L u = 0$ on
$D$, $u = u_b$ on $\partial D$ (Eq. (1)) from Sections 1, 2, and 6 of Zhengyu Wu, Jun Liu, and
Wei Wang, *"A Boundary Integral-based Neural Operator for Mesh Deformation"* (`arXiv:2602.23703v1`),
via `TauCeti.Green.green_ac_flux_jordan`.

## Main declarations

* `Papers.arxiv_2602_23703.IsClassicalElasticDirichletSolution`,
  `Papers.arxiv_2602_23703.IsClassicalElasticDirichletSolution.smul`,
  `Papers.arxiv_2602_23703.IsClassicalElasticDirichletSolution.add`,
  `Papers.arxiv_2602_23703.IsClassicalElasticDirichletSolution.linear_combination`.
* `Papers.arxiv_2602_23703.planarComplexEquiv`,
  `Papers.arxiv_2602_23703.planarJordanInterior`,
  `Papers.arxiv_2602_23703.planar_green_ac_flux_jordan`.
* `Papers.arxiv_2602_23703.eq_zero_on_closure_of_planeStrainVoigtOp_eq_zero`,
  `Papers.arxiv_2602_23703.eqOn_closedBall_planarAffineDisplacement_of_dirichletSolution`,
  and Jordan-domain Dirichlet BVP uniqueness.

## Source correspondence

* Section 1 (line 97, unique determination by boundary conditions), Section 2 (Eq. (1)), and
  Section 6 (Eq. (14), line 239) of `arXiv:2602.23703v1`:
  `IsClassicalElasticDirichletSolution`,
  `eqOn_closure_planarJordanInterior_of_isClassicalElasticDirichletSolution`,
  `eqOn_closedBall_planarAffineDisplacement_of_dirichletSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_23703

open Bornology Filter Matrix MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Classical Dirichlet BVP Linearity -/

/-- Classical solution predicate for $L^T c(E, \nu) L u = 0$ on `D`, $u = u_b$ on `frontier D`. -/
def IsClassicalElasticDirichletSolution (E ν : ℝ) (D : Set ℝ²) (u u_b : ℝ² → ℝ²) : Prop :=
  (∀ x ∈ D, planeStrainElasticOp E ν u x = 0) ∧ (∀ y ∈ frontier D, u y = u_b y)
/-- Unfolds `IsClassicalElasticDirichletSolution`. -/
theorem isClassicalElasticDirichletSolution_def (E ν : ℝ) (D : Set ℝ²) (u u_b : ℝ² → ℝ²) :
    IsClassicalElasticDirichletSolution E ν D u u_b ↔
      (∀ x ∈ D, planeStrainElasticOp E ν u x = 0) ∧ (∀ y ∈ frontier D, u y = u_b y) := Iff.rfl
@[simp, grind =] theorem isClassicalElasticDirichletSolution_iff (E ν : ℝ) (D : Set ℝ²)
    (u u_b : ℝ² → ℝ²) :
    IsClassicalElasticDirichletSolution E ν D u u_b ↔
      (∀ x ∈ D, planeStrainElasticOp E ν u x = 0) ∧ (∀ y ∈ frontier D, u y = u_b y) := Iff.rfl
/-- Zero displacement solves the homogeneous Dirichlet BVP with zero boundary data. -/
theorem isClassicalElasticDirichletSolution_zero (E ν : ℝ) (D : Set ℝ²) :
    IsClassicalElasticDirichletSolution E ν D 0 0 :=
  ⟨fun x _ ↦ planeStrainElasticOp_zero E ν x, fun _ _ ↦ rfl⟩
/-- Homogeneity (scale invariance) of classical Dirichlet solutions under scalar multiplication. -/
theorem IsClassicalElasticDirichletSolution.smul {E ν : ℝ} {D : Set ℝ²} {u u_b : ℝ² → ℝ²}
    (h : IsClassicalElasticDirichletSolution E ν D u u_b) (k : ℝ) :
    IsClassicalElasticDirichletSolution E ν D (k • u) (k • u_b) :=
  ⟨fun x hx ↦ by simp [h.1 x hx], fun y hy ↦ by simp [h.2 y hy]⟩
/-- Negation invariance of `IsClassicalElasticDirichletSolution`. -/
theorem IsClassicalElasticDirichletSolution.neg {E ν : ℝ} {D : Set ℝ²} {u u_b : ℝ² → ℝ²}
    (h : IsClassicalElasticDirichletSolution E ν D u u_b) :
    IsClassicalElasticDirichletSolution E ν D (-u) (-u_b) := by simpa using h.smul (-1)
/-- Superposition (additivity) of classical $C^2$ Dirichlet solutions on `D`. -/
theorem IsClassicalElasticDirichletSolution.add {E ν : ℝ} {D : Set ℝ²}
    {u₁ u₂ u_b₁ u_b₂ : ℝ² → ℝ²} (h₁ : IsClassicalElasticDirichletSolution E ν D u₁ u_b₁)
    (h₂ : IsClassicalElasticDirichletSolution E ν D u₂ u_b₂)
    (hu₁ : ∀ x ∈ D, ContDiffAt ℝ 2 u₁ x) (hu₂ : ∀ x ∈ D, ContDiffAt ℝ 2 u₂ x) :
    IsClassicalElasticDirichletSolution E ν D (u₁ + u₂) (u_b₁ + u_b₂) :=
  ⟨fun x hx ↦ by
     rw [planeStrainElasticOp_add (hu₁ x hx) (hu₂ x hx), h₁.1 x hx, h₂.1 x hx, add_zero],
   fun y hy ↦ by simp [h₁.2 y hy, h₂.2 y hy]⟩
/-- Difference of two classical $C^2$ Dirichlet solutions solves the difference boundary problem. -/
theorem IsClassicalElasticDirichletSolution.sub {E ν : ℝ} {D : Set ℝ²}
    {u₁ u₂ u_b₁ u_b₂ : ℝ² → ℝ²} (h₁ : IsClassicalElasticDirichletSolution E ν D u₁ u_b₁)
    (h₂ : IsClassicalElasticDirichletSolution E ν D u₂ u_b₂)
    (hu₁ : ∀ x ∈ D, ContDiffAt ℝ 2 u₁ x) (hu₂ : ∀ x ∈ D, ContDiffAt ℝ 2 u₂ x) :
    IsClassicalElasticDirichletSolution E ν D (u₁ - u₂) (u_b₁ - u_b₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg hu₁ (fun x hx ↦ (hu₂ x hx).neg)
/-- General $\mathbb{R}$-linear superposition $a u_1 + b u_2$ of classical $C^2$ solutions. -/
theorem IsClassicalElasticDirichletSolution.linear_combination {E ν : ℝ} {D : Set ℝ²}
    {u₁ u₂ u_b₁ u_b₂ : ℝ² → ℝ²} (h₁ : IsClassicalElasticDirichletSolution E ν D u₁ u_b₁)
    (h₂ : IsClassicalElasticDirichletSolution E ν D u₂ u_b₂)
    (hu₁ : ∀ x ∈ D, ContDiffAt ℝ 2 u₁ x) (hu₂ : ∀ x ∈ D, ContDiffAt ℝ 2 u₂ x) (a b : ℝ) :
    IsClassicalElasticDirichletSolution E ν D (a • u₁ + b • u₂) (a • u_b₁ + b • u_b₂) :=
  (h₁.smul a).add (h₂.smul b) (fun x hx ↦ (hu₁ x hx).const_smul a)
    (fun x hx ↦ (hu₂ x hx).const_smul b)

/-! ### Section 2: Planar Jordan Domains and Flux–Divergence Green Theorem -/

private def planarComplexLinearEquiv : ℝ² ≃ₗ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' c x := by apply Complex.ext <;> simp
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl

/-- Canonical real-linear isometric equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
def planarComplexEquiv : ℝ² ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := planarComplexLinearEquiv
  norm_map' x := by
    change ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Complex.sq_norm, Complex.normSq_mk, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
@[simp, grind =] theorem planarComplexEquiv_re (x : ℝ²) : (planarComplexEquiv x).re = x 0 := by rfl
@[simp, grind =] theorem planarComplexEquiv_im (x : ℝ²) : (planarComplexEquiv x).im = x 1 := by rfl
@[simp, grind =] theorem planarComplexEquiv_symm_zero_apply (z : ℂ) :
    planarComplexEquiv.symm z 0 = z.re := by rfl
@[simp, grind =] theorem planarComplexEquiv_symm_one_apply (z : ℂ) :
    planarComplexEquiv.symm z 1 = z.im := by rfl
private lemma planarComplexEquiv_symm_one : planarComplexEquiv.symm 1 = planarRealBasis 0 := by
  ext i; fin_cases i <;> simp
private lemma planarComplexEquiv_symm_I :
    planarComplexEquiv.symm Complex.I = planarRealBasis 1 := by ext i; fin_cases i <;> simp

/-- Bounded planar Jordan interior in `ℝ²` enclosed by `γ : ℝ → ℂ` on `[a, b]`. -/
def planarJordanInterior (γ : ℝ → ℂ) (a b : ℝ) : Set ℝ² :=
  planarComplexEquiv ⁻¹' (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))
/-- Unfolds `planarJordanInterior`. -/
theorem planarJordanInterior_def (γ : ℝ → ℂ) (a b : ℝ) :
    planarJordanInterior γ a b =
      planarComplexEquiv ⁻¹' (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) := by rfl

private lemma isJordanCurve_trace {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) : TauCeti.IsJordanCurve (γ '' uIcc a b) := by
  rw [uIcc_of_le hab.le]
  exact TauCeti.isJordanCurve_image_Icc hab (uIcc_of_le hab.le ▸ hγ.continuousOn) hclosed hinj

/-- For any AC curve `γ` on `[a, b]`, `planarJordanInterior γ a b` is open and bounded in `ℝ²`. -/
theorem isOpen_and_isBounded_planarJordanInterior {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IsOpen (planarJordanInterior γ a b) ∧ IsBounded (planarJordanInterior γ a b) := by
  have hK : IsCompact (γ '' uIcc a b) := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  refine ⟨(IsClosed.isOpen_filledHull_sdiff hK.isClosed).preimage planarComplexEquiv.continuous, ?_⟩
  have hbdd : IsBounded (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :=
    (TauCeti.isBounded_filledHull.mpr hK.isBounded).subset sdiff_subset
  have himg : planarJordanInterior γ a b =
      planarComplexEquiv.symm '' (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) := by
    ext x; exact ⟨fun hx ↦ ⟨planarComplexEquiv x, hx, planarComplexEquiv.symm_apply_apply x⟩,
      fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa [planarJordanInterior_def] using hz⟩
  rw [himg]; exact planarComplexEquiv.symm.lipschitzWith.isBounded_image hbdd

/-- Frontier and closure of `planarJordanInterior γ a b` for a simple closed AC curve `γ`. -/
theorem frontier_and_closure_planarJordanInterior {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) :
    frontier (planarJordanInterior γ a b) = planarComplexEquiv ⁻¹' (γ '' uIcc a b) ∧
      closure (planarJordanInterior γ a b) =
        planarComplexEquiv ⁻¹' TauCeti.filledHull (γ '' uIcc a b) := by
  have hJ := isJordanCurve_trace hab hγ hclosed hinj
  refine ⟨?_, ?_⟩
  · change frontier (planarComplexEquiv.toHomeomorph ⁻¹' _) = _
    rw [← Homeomorph.preimage_frontier, hJ.frontier_filledHull_sdiff]; rfl
  · change closure (planarComplexEquiv.toHomeomorph ⁻¹' _) = _
    rw [← Homeomorph.preimage_closure, hJ.closure_filledHull_sdiff]; rfl

/-- **Euclidean-plane flux-divergence Green theorem** on `planarJordanInterior γ a b` for a simple
closed AC curve `γ` and $C^1$ field `F` on open `U ⊇ closure (planarJordanInterior γ a b)`. -/
theorem planar_green_ac_flux_jordan {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℝ²} {F : ℝ² → ℝ²}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hU : IsOpen U)
    (hsub : closure (planarJordanInterior γ a b) ⊆ U) (hF : ContDiffOn ℝ 1 F U) :
    IntervalIntegrable
        (fun t ↦ F (planarComplexEquiv.symm (γ t)) 0 * (deriv γ t).im -
          F (planarComplexEquiv.symm (γ t)) 1 * (deriv γ t).re) volume a b ∧
      IntegrableOn (planarRealVecDiv F) (planarJordanInterior γ a b) ∧
      (∫ t in a..b, F (planarComplexEquiv.symm (γ t)) 0 * (deriv γ t).im -
          F (planarComplexEquiv.symm (γ t)) 1 * (deriv γ t).re) =
        (TauCeti.Contour.jordanSign γ a b : ℝ) *
          ∫ x in planarJordanInterior γ a b, planarRealVecDiv F x := by
  let Uℂ : Set ℂ := planarComplexEquiv.symm ⁻¹' U
  have hUℂ : IsOpen Uℂ := hU.preimage planarComplexEquiv.symm.continuous
  have hcl := (frontier_and_closure_planarJordanInterior hab hγ hclosed hinj).2
  have hreg : TauCeti.filledHull (γ '' uIcc a b) ⊆ Uℂ := fun z hz ↦ hsub (by rw [hcl]; exact hz)
  let X : ℂ → ℝ := fun z ↦ F (planarComplexEquiv.symm z) 0
  let Y : ℂ → ℝ := fun z ↦ F (planarComplexEquiv.symm z) 1
  have hX : ContDiffOn ℝ 1 X Uℂ :=
    ((EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn hF).comp
      planarComplexEquiv.symm.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hY : ContDiffOn ℝ 1 Y Uℂ :=
    ((EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn hF).comp
      planarComplexEquiv.symm.contDiff.contDiffOn (fun _ hz ↦ hz)
  obtain ⟨hii, hintℂ, heqℂ⟩ :=
    TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj hUℂ hreg hX hY
  have hdiv (z : ℂ) : fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I =
      planarRealVecDiv F (planarComplexEquiv.symm z) := by
    have hcomp (i : Fin 2) : fderiv ℝ (fun w : ℂ ↦ F (planarComplexEquiv.symm w) i) z =
        (fderiv ℝ (fun x ↦ F x i) (planarComplexEquiv.symm z)).comp
          planarComplexEquiv.symm.toContinuousLinearMap := by
      change fderiv ℝ ((fun x ↦ F x i) ∘ planarComplexEquiv.symm.toContinuousLinearEquiv) z = _
      exact ContinuousLinearEquiv.comp_right_fderiv
        (f := fun x ↦ F x i) planarComplexEquiv.symm.toContinuousLinearEquiv
    rw [show X = fun w ↦ F (planarComplexEquiv.symm w) 0 from rfl,
      show Y = fun w ↦ F (planarComplexEquiv.symm w) 1 from rfl, hcomp 0, hcomp 1,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (fun x ↦ F x 0) (planarComplexEquiv.symm z) (planarComplexEquiv.symm 1) +
      fderiv ℝ (fun x ↦ F x 1) (planarComplexEquiv.symm z) (planarComplexEquiv.symm Complex.I) = _
    rw [planarComplexEquiv_symm_one, planarComplexEquiv_symm_I, planarRealVecDiv_def,
      planarRealPartial_def, planarRealPartial_def]
  simp_rw [hdiv] at hintℂ heqℂ
  have hmp := planarComplexEquiv.measurePreserving
  have hemb := planarComplexEquiv.toMeasurableEquiv.measurableEmbedding
  have hint_real : IntegrableOn (planarRealVecDiv F) (planarJordanInterior γ a b) := by
    simpa [Function.comp_def, planarJordanInterior_def] using
      (hmp.integrableOn_comp_preimage hemb).mpr hintℂ
  have hset_eq : (∫ x in planarJordanInterior γ a b, planarRealVecDiv F x) =
      ∫ z in TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
        planarRealVecDiv F (planarComplexEquiv.symm z) := by
    simpa [planarJordanInterior_def] using hmp.setIntegral_preimage_emb hemb
      (fun z ↦ planarRealVecDiv F (planarComplexEquiv.symm z))
      (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))
  exact ⟨hii, hint_real, heqℂ.trans (by rw [hset_eq])⟩

/-! ### Section 3: Uniqueness of Classical Elastic Dirichlet Solutions -/

/-- **Zero-strain boundary-value vanishing theorem**: on any bounded open planar set `D`, if `w` is
continuous on `closure D`, differentiable on `D`, satisfies `planeStrainVoigtOp w = 0` on `D`, and
vanishes on `frontier D`, then `w` vanishes throughout `closure D`. -/
theorem eq_zero_on_closure_of_planeStrainVoigtOp_eq_zero {D : Set ℝ²} {w : ℝ² → ℝ²}
    (hD_open : IsOpen D) (hD_bdd : IsBounded D) (hw_cont : ContinuousOn w (closure D))
    (hw_diff : ∀ x ∈ D, DifferentiableAt ℝ w x) (hLw : ∀ x ∈ D, planeStrainVoigtOp w x = 0)
    (hbdy : ∀ y ∈ frontier D, w y = 0) : ∀ x ∈ closure D, w x = 0 := by
  have hwD : ∀ x ∈ D, w x = 0 := by
    intro x hx; obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall x
    have hR0 : 0 ≤ R := (dist_nonneg (x := x) (y := x)).trans (mem_closedBall.mp (hR hx))
    ext i; simp only [PiLp.zero_apply]
    let φ : ℝ → ℝ² := fun t ↦ x + t • planarRealBasis i
    have hφ_cont : Continuous φ := by fun_prop
    let B : Set ℝ := {t : ℝ | 0 ≤ t ∧ φ t ∉ D}
    have hB_closed : IsClosed B := isClosed_Ici.inter (hD_open.preimage hφ_cont).isClosed_compl
    have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1⟩
    have hB_ne : B.Nonempty := ⟨R + 1, by linarith, fun hmem ↦ by
      have hd := mem_closedBall.mp (hR hmem)
      rw [dist_eq_norm, show φ (R + 1) - x = (R + 1) • planarRealBasis i by simp [φ],
        norm_smul, norm_planarRealBasis, mul_one, Real.norm_of_nonneg (by linarith)] at hd
      linarith⟩
    set t₀ := sInf B
    have ht₀_mem : t₀ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have ht₀_pos : 0 < t₀ := by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hD_open.preimage hφ_cont) 0 (by simpa [φ])
      have hle : δ / 2 ≤ t₀ := le_csInf hB_ne fun t ht ↦ by
        by_contra hlt; push Not at hlt
        exact ht.2 (hball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith))
      linarith
    have hIco_in_D : ∀ t ∈ Ico 0 t₀, φ t ∈ D := fun t ht ↦ by
      by_contra hnot; exact not_lt_of_ge (csInf_le hB_bdd ⟨ht.1, hnot⟩) ht.2
    have hφt₀_cl : φ t₀ ∈ closure D := by
      have ht₀_cl : t₀ ∈ closure (Ico 0 t₀) := by
        rw [closure_Ico ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩
      exact closure_mono (image_subset_iff.mpr hIco_in_D)
        (image_closure_subset_closure_image hφ_cont ⟨t₀, ht₀_cl, rfl⟩)
    have hφt₀_fr : φ t₀ ∈ frontier D := by
      rw [frontier, hD_open.interior_eq]; exact ⟨hφt₀_cl, ht₀_mem.2⟩
    let g : ℝ → ℝ := fun t ↦ w (φ t) i
    have hg_cont : ContinuousOn g (Icc 0 t₀) := by
      have hmaps : MapsTo φ (Icc 0 t₀) (closure D) := fun t ht ↦
        (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸ hφt₀_cl)
          (fun hlt ↦ subset_closure (hIco_in_D t ⟨ht.1, hlt⟩))
      exact ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.comp_continuousOn
        hw_cont).comp hφ_cont.continuousOn hmaps
    have hg_deriv : ∀ t ∈ Ioo 0 t₀, HasDerivAt g 0 t := fun t ht ↦ by
      have hφt_D : φ t ∈ D := hIco_in_D t ⟨ht.1.le, ht.2⟩
      have hφ_deriv : HasDerivAt φ (0 + (1 : ℝ) • planarRealBasis i) t :=
        (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const (planarRealBasis i))
      rw [zero_add, one_smul] at hφ_deriv
      have hcomp :=
        (differentiableAt_planarCoord (hw_diff (φ t) hφt_D) i).hasFDerivAt.comp_hasDerivAt t
          hφ_deriv
      have hpart : fderiv ℝ (fun y ↦ w y i) (φ t) (planarRealBasis i) = 0 := by
        rw [← planarRealPartial_def]; fin_cases i
        · simpa [planeStrainVoigtOp_zero_apply] using congr_fun (hLw (φ t) hφt_D) 0
        · simpa [planeStrainVoigtOp_one_apply] using congr_fun (hLw (φ t) hφt_D) 1
      rw [hpart] at hcomp; exact hcomp
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht₀_pos hg_cont hg_deriv
    have hslope := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht₀_pos.ne')
    have hgt₀ : g t₀ = 0 := by simp [g, hbdy (φ t₀) hφt₀_fr]
    have hg0 : g 0 = w x i := by simp [g, φ]
    linarith
  intro x hx; by_cases hxD : x ∈ D
  · exact hwD x hxD
  · exact hbdy x ⟨hx, by rwa [hD_open.interior_eq]⟩

/-- **Classical Dirichlet BVP Uniqueness on Bounded Jordan Domains**: for any simple closed AC curve
`γ` (`a < b`, `γ a = γ b`, `InjOn γ (Ico a b)`), physical moduli `0 < E`, `-1 < ν`, `ν < 1 / 2`, and
two classical $C^2$ solutions `u₁, u₂` on an open `U ⊇ closure (planarJordanInterior γ a b)` sharing
boundary data `u_b`, we have `u₁ x = u₂ x` for all `x ∈ closure (planarJordanInterior γ a b)`. -/
theorem eqOn_closure_planarJordanInterior_of_isClassicalElasticDirichletSolution
    {γ : ℝ → ℂ} {a b E ν : ℝ} {U : Set ℝ²} {u₁ u₂ u_b : ℝ² → ℝ²}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hE : 0 < E) (hν₁ : -1 < ν) (hν₂ : ν < 1 / 2)
    (hU : IsOpen U) (hsub : closure (planarJordanInterior γ a b) ⊆ U)
    (hu₁ : ContDiffOn ℝ 2 u₁ U) (hu₂ : ContDiffOn ℝ 2 u₂ U)
    (hsol₁ : IsClassicalElasticDirichletSolution E ν (planarJordanInterior γ a b) u₁ u_b)
    (hsol₂ : IsClassicalElasticDirichletSolution E ν (planarJordanInterior γ a b) u₂ u_b) :
    EqOn u₁ u₂ (closure (planarJordanInterior γ a b)) := by
  set D := planarJordanInterior γ a b
  obtain ⟨hD_open, hD_bdd⟩ := isOpen_and_isBounded_planarJordanInterior hγ
  obtain ⟨hfr, _⟩ := frontier_and_closure_planarJordanInterior hab hγ hclosed hinj
  have h1 : 1 + ν ≠ 0 := by linarith
  have h2 : 1 - 2 * ν ≠ 0 := by linarith
  let w := u₁ - u₂
  have hwU : ContDiffOn ℝ 2 w U := hu₁.sub hu₂
  have hw_at : ∀ x ∈ U, ContDiffAt ℝ 2 w x := fun x hx ↦ hwU.contDiffAt (hU.mem_nhds hx)
  have hsolw : IsClassicalElasticDirichletSolution E ν D w 0 := by
    simpa [w] using hsol₁.sub hsol₂
      (fun x hx ↦ hu₁.contDiffAt (hU.mem_nhds (hsub (subset_closure hx))))
      (fun x hx ↦ hu₂.contDiffAt (hU.mem_nhds (hsub (subset_closure hx))))
  let F : ℝ² → ℝ² := fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν w y) (w y)
  have hF_c1 : ContDiffOn ℝ 1 F U := by
    have hw_c1 (j : Fin 2) : ContDiffOn ℝ 1 (fun y ↦ w y j) U :=
      (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn (hwU.of_le (by norm_num))
    have hp_c1 (k j : Fin 2) : ContDiffOn ℝ 1 (planarRealPartial k (fun y ↦ w y j)) U := by
      rw [show planarRealPartial k (fun y ↦ w y j) =
          fun y ↦ fderiv ℝ (fun z ↦ w z j) y (planarRealBasis k) from
        funext fun y ↦ planarRealPartial_def k _ y]
      exact (ContinuousLinearMap.apply ℝ ℝ (planarRealBasis k)).contDiff.comp_contDiffOn
        (((EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn hwU).fderiv_of_isOpen hU
          (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
    have hs_c1 (m : Fin 3) : ContDiffOn ℝ 1 (fun y ↦ planeStrainVoigtStress E ν w y m) U := by
      have hm : (fun y ↦ planeStrainVoigtStress E ν w y m) = fun y ↦
          planeStrainConstitutiveMatrix E ν m 0 * planarRealPartial 0 (fun z ↦ w z 0) y +
          planeStrainConstitutiveMatrix E ν m 1 * planarRealPartial 1 (fun z ↦ w z 1) y +
          planeStrainConstitutiveMatrix E ν m 2 *
            (planarRealPartial 1 (fun z ↦ w z 0) y + planarRealPartial 0 (fun z ↦ w z 1) y) := by
        ext y; simp [planeStrainVoigtStress_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          add_assoc]
      rw [hm]; exact ((contDiffOn_const.mul (hp_c1 0 0)).add (contDiffOn_const.mul (hp_c1 1 1))).add
        (contDiffOn_const.mul ((hp_c1 1 0).add (hp_c1 0 1)))
    have hF0 : ContDiffOn ℝ 1 (fun y ↦ F y 0) U := by
      rw [show (fun y ↦ F y 0) = _ from stressVecMul_zero_eq h1 h2 w w]
      exact ((hs_c1 0).mul (hw_c1 0)).add ((hs_c1 2).mul (hw_c1 1))
    have hF1 : ContDiffOn ℝ 1 (fun y ↦ F y 1) U := by
      rw [show (fun y ↦ F y 1) = _ from stressVecMul_one_eq h1 h2 w w]
      exact ((hs_c1 2).mul (hw_c1 0)).add ((hs_c1 1).mul (hw_c1 1))
    rw [show F = fun y ↦ F y 0 • planarRealBasis 0 + F y 1 • planarRealBasis 1 from
      funext fun y ↦ eq_planarRealBasis_sum (F y)]
    exact (hF0.smul contDiffOn_const).add (hF1.smul contDiffOn_const)
  obtain ⟨_, hint_div, hflux⟩ := planar_green_ac_flux_jordan hab hγ hclosed hinj hU hsub hF_c1
  have hbdy_int : (∫ t in a..b, F (planarComplexEquiv.symm (γ t)) 0 * (deriv γ t).im -
      F (planarComplexEquiv.symm (γ t)) 1 * (deriv γ t).re) = 0 := by
    have hzero_on : EqOn (fun t ↦ F (planarComplexEquiv.symm (γ t)) 0 * (deriv γ t).im -
        F (planarComplexEquiv.symm (γ t)) 1 * (deriv γ t).re) (fun _ ↦ 0) (uIcc a b) :=
      fun t ht ↦ by
        have hw0 : w (planarComplexEquiv.symm (γ t)) = 0 :=
          hsolw.2 _ (by rw [hfr]; exact ⟨t, ht, planarComplexEquiv.apply_symm_apply (γ t)⟩)
        dsimp only; simp [F, hw0]
    rw [intervalIntegral.integral_congr hzero_on, intervalIntegral.integral_zero]
  rw [hbdy_int] at hflux
  have hsign_ne : (TauCeti.Contour.jordanSign γ a b : ℝ) ≠ 0 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hs | hs <;> simp [hs]
  have hint_zero := (mul_eq_zero.mp hflux.symm).resolve_left hsign_ne
  let q : ℝ² → ℝ := fun x ↦
    dotProduct (planeStrainVoigtOp w x)
      ((planeStrainConstitutiveMatrix E ν).mulVec (planeStrainVoigtOp w x))
  have hdiv_eq_q : ∀ x ∈ D, planarRealVecDiv F x = q x := fun x hx ↦ by
    have hxU : x ∈ U := hsub (subset_closure hx)
    rw [planarRealVecDiv_stressVecMul_eq_firstBetti (hw_at x hxU)
      ((hw_at x hxU).of_le (by norm_num)) h1 h2, hsolw.1 x hx, inner_zero_left, zero_add]
  have hpd := posDef_planeStrainConstitutiveMatrix hE hν₁ hν₂
  have hq_nonneg : ∀ x ∈ D, 0 ≤ q x := fun x _ ↦ by
    simpa [q] using hpd.posSemidef.dotProduct_mulVec_nonneg (planeStrainVoigtOp w x)
  have hq_int : IntegrableOn q D := hint_div.congr_fun hdiv_eq_q hD_open.measurableSet
  have hq_int_zero : (∫ x in D, q x) = 0 := by
    rw [← setIntegral_congr_fun hD_open.measurableSet hdiv_eq_q]; exact hint_zero
  have hq_ae := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem hD_open.measurableSet hq_nonneg) hq_int).mp hq_int_zero
  have hdiv_cont : ContinuousOn (planarRealVecDiv F) U := by
    have hp (k : Fin 2) : ContinuousOn (planarRealPartial k (fun y ↦ F y k)) U := by
      rw [show planarRealPartial k (fun y ↦ F y k) =
          fun y ↦ fderiv ℝ (fun z ↦ F z k) y (planarRealBasis k) from
        funext fun y ↦ planarRealPartial_def k _ y]
      exact (ContinuousLinearMap.apply ℝ ℝ (planarRealBasis k)).continuous.comp_continuousOn
        (((EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn
          hF_c1).continuousOn_fderiv_of_isOpen hU le_rfl)
    rw [show planarRealVecDiv F =
        fun y ↦ planarRealPartial 0 (fun z ↦ F z 0) y + planarRealPartial 1 (fun z ↦ F z 1) y from
      funext fun y ↦ planarRealVecDiv_def F y]
    exact (hp 0).add (hp 1)
  have hq_cont : ContinuousOn q D :=
    (hdiv_cont.mono (subset_closure.trans hsub)).congr fun x hx ↦ (hdiv_eq_q x hx).symm
  have hq_zero_on_D : ∀ x ∈ D, q x = 0 := by
    intro x hx; by_contra hne
    have hev := Filter.inter_mem (hD_open.mem_nhds hx)
      ((hq_cont.continuousAt (hD_open.mem_nhds hx)).eventually_ne hne)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hnull := measure_mono_null (fun y hy ↦ (hball y hy).2) (ae_iff.mp hq_ae)
    rw [Measure.restrict_apply isOpen_ball.measurableSet,
      inter_eq_self_of_subset_left (fun y hy ↦ (hball y hy).1)] at hnull
    exact (Metric.measure_ball_pos volume x hr).ne' hnull
  have hLw_zero : ∀ x ∈ D, planeStrainVoigtOp w x = 0 := fun x hx ↦ by
    by_contra hne
    have hpos : 0 < q x := by simpa [q] using hpd.dotProduct_mulVec_pos hne
    linarith [hq_zero_on_D x hx]
  have hw_cl := eq_zero_on_closure_of_planeStrainVoigtOp_eq_zero hD_open hD_bdd
    (hwU.continuousOn.mono hsub)
    (fun x hx ↦ (hw_at x (hsub (subset_closure hx))).differentiableAt (by norm_num))
    hLw_zero hsolw.2
  exact fun x hx ↦ sub_eq_zero.mp (hw_cl x hx)

/-- Euclidean-plane Jordan interior of `circleMap (planarComplexEquiv x₀) R` (`R > 0`) equals
`Metric.ball x₀ R`. -/
theorem planarJordanInterior_circleMap (x₀ : ℝ²) {R : ℝ} (hR : 0 < R) :
    planarJordanInterior (circleMap (planarComplexEquiv x₀) R) 0 (2 * Real.pi) = ball x₀ R := by
  ext x
  simp only [planarJordanInterior_def, mem_preimage, Complex.image_circleMap_uIcc, abs_of_pos hR,
    TauCeti.filledHull_sphere _ hR.le, Set.mem_sdiff, mem_closedBall, mem_sphere, mem_ball,
    dist_eq_norm, ← planarComplexEquiv.norm_map, ← map_sub]
  exact lt_iff_le_and_ne.symm

/-- Uniqueness of classical $C^2$ plane-strain Dirichlet solutions matching affine boundary
displacements on `Metric.ball x₀ R` (`R > 0`) at $(E, \nu) = (2000, 3/10)$. -/
theorem eqOn_closedBall_planarAffineDisplacement_of_dirichletSolution
    {x₀ : ℝ²} {R : ℝ} (hR : 0 < R) {U : Set ℝ²} (hU : IsOpen U) (hsub : closedBall x₀ R ⊆ U)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (x_c b : ℝ²) {u : ℝ² → ℝ²} (hu : ContDiffOn ℝ 2 u U)
    (hsol : IsClassicalElasticDirichletSolution 2000 (3 / 10) (ball x₀ R) u
      (planarAffineDisplacement M x_c b)) :
    EqOn u (planarAffineDisplacement M x_c b) (closedBall x₀ R) := by
  let γ := circleMap (planarComplexEquiv x₀) R
  have hD := planarJordanInterior_circleMap x₀ hR
  have hcl : closure (planarJordanInterior γ 0 (2 * Real.pi)) = closedBall x₀ R := by
    rw [hD, closure_ball x₀ hR.ne']
  have hclosed : γ 0 = γ (2 * Real.pi) := by
    simpa [γ] using (periodic_circleMap (planarComplexEquiv x₀) R 0).symm
  have hsol_aff : IsClassicalElasticDirichletSolution 2000 (3 / 10) (ball x₀ R)
      (planarAffineDisplacement M x_c b) (planarAffineDisplacement M x_c b) :=
    ⟨fun x _ ↦ planeStrainElasticOp_planarAffineDisplacement 2000 (3 / 10) M x_c b x,
     fun _ _ ↦ rfl⟩
  rw [← hcl]
  exact eqOn_closure_planarJordanInterior_of_isClassicalElasticDirichletSolution
    Real.two_pi_pos (TauCeti.absolutelyContinuousOnInterval_circleMap _ R 0 (2 * Real.pi))
    hclosed (injOn_circleMap_of_abs_sub_le' hR.ne' (by simp))
    (by norm_num) (by norm_num) (by norm_num) hU (hcl.symm ▸ hsub) hu
    (contDiff_planarAffineDisplacement M x_c b).contDiffOn
    (hD.symm ▸ hsol) (hD.symm ▸ hsol_aff)

end Papers.arxiv_2602_23703
