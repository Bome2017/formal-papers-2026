module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suyoung Choi, Tao Gong, "On Sections of
   Quotient maps by Isometries", arXiv:2609.26452, https://arxiv.org/abs/2609.26452. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ProjectiveRoundMetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2609_26452.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Topology.Algebra.GroupAction.FreeLocus

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homeomorph.Lemmas
import Papers.arxiv_2609_26452.FreeLocusAndTransitivity
import TauCeti.Geometry.Diffeomorphism.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Examples: Planar Isometric Quotients and the Non-Dissecting Reflection on `ℝP²`

Formalization of the three examples in Suyoung Choi and Tao Gong,
*On Sections of Quotient maps by Isometries* (`arXiv:2609.26452`):
1. `ℝ² / SO(2) ≃ₜ [0, ∞) × {0}` via strict fundamental domain `D₁ = {x | 0 ≤ x 0 ∧ x 1 = 0}`.
2. `ℝ² / (O(1) × O(1)) ≃ₜ [0, ∞) × [0, ∞)` via `D₂ = {x | 0 ≤ x 0 ∧ 0 ≤ x 1}`.
3. Example 6: `ℤˣ` reflection on `TauCeti.WithMetric (roundMetric 2)` has
   `G = W`, `M^r = L ∪ {[e₀]}` (`L ≃ₜ ℝP¹`), and connected free locus, so no section exists.

## Main declarations

* Intro Example 1: `so2FundamentalDomain`, `so2FundamentalDomainHomeomorph`,
  `so2_isStrictFundamentalDomain`, `so2_hasContinuousSection`, `so2QuotientHomeomorph`
* Intro Example 2: `o1ProdO1FundamentalDomain`, `o1ProdO1FundamentalDomainHomeomorph`,
  `o1ProdO1_isStrictFundamentalDomain`, `o1ProdO1_hasContinuousSection`,
  `o1ProdO1QuotientHomeomorph`
* Example 6: `sphereBasisVec`, `rp2FixedLine`, `rp2_isIsometricRiemannianAction`,
  `rp2_faithfulSMul`, `rp2_fixedBy_neg_one`, `rp2_disjoint_fixedLine_isolated`,
  `rp2FixedLineHomeomorph`, `rp2_isClosed_fixedLine`, `rp2_isReflectionOver_neg_one`,
  `rp2_isGeneratedByReflections`, `rp2_connectedSpace_freeLocus`,
  `rp2_withMetric_not_hasContinuousSection`, `rp2_not_hasContinuousSection`

## Source correspondence

* `main.tex`,  (lines 60–64):
  Intro Examples 1 and 2 (`so2_*`, `o1ProdO1_*`).
* `main.tex`,  (lines 213–219):
  Example 6 (`rp2_*`).

## Formalization Notes

None.
-/

public section

open Bundle Function Manifold Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2609_26452

namespace Examples

/-- The linear reflection `(x₀, x₁, x₂) ↦ (-x₀, x₁, x₂)` across `x₀ = 0` in `ℝ³`. -/
@[expose] def reflFst3 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  EuclideanGeometry.hyperplaneReflection (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)

private lemma reflFst3_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    reflFst3 v i = if i = 0 then -v 0 else v i := by
  have he₀ : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  rw [reflFst3, EuclideanGeometry.hyperplaneReflection_apply, he₀]
  simp only [EuclideanSpace.inner_single_left]; fin_cases i <;> simp; ring

/-- The reflection on `S²` induced by `reflFst3`. -/
@[expose] def sphereRefl :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  LinearIsometryEquiv.unitSphereEquiv reflFst3

private lemma sphereRefl_apply_coord
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 3) :
    (sphereRefl x : EuclideanSpace ℝ (Fin 3)) i = if i = 0 then -(x : _).1 0 else (x : _).1 i := by
  change (LinearIsometryEquiv.unitSphereEquiv reflFst3 x : EuclideanSpace ℝ (Fin 3)) i = _
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, reflFst3_apply]

private lemma sphereRefl_neg (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereRefl (-x) = -sphereRefl x := by
  ext i; rw [sphereRefl_apply_coord]
  change (if i = 0 then -(-(x : _).1 0) else -(x : _).1 i) = -(sphereRefl x : _).1 i
  rw [sphereRefl_apply_coord]; split_ifs <;> ring

/-- The reflection on `ℝP²` descended from `sphereRefl : S² → S²`. -/
@[expose] def rp2Refl : TauCeti.RealProjectiveSpace 2 → TauCeti.RealProjectiveSpace 2 :=
  TauCeti.RealProjectiveSpace.lift 2 (fun x ↦ TauCeti.RealProjectiveSpace.mk 2 (sphereRefl x))
    fun x ↦ by rw [sphereRefl_neg, TauCeti.RealProjectiveSpace.mk_neg]

private lemma rp2Refl_mk (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    rp2Refl (TauCeti.RealProjectiveSpace.mk 2 x) =
      TauCeti.RealProjectiveSpace.mk 2 (sphereRefl x) :=
  TauCeti.RealProjectiveSpace.lift_mk 2 _ _ x

private lemma rp2Refl_involutive : Function.Involutive rp2Refl := fun p ↦ by
  induction p using TauCeti.RealProjectiveSpace.inductionOn with | h x =>
  rw [rp2Refl_mk, rp2Refl_mk]; congr 1; apply Subtype.ext
  simp only [sphereRefl, LinearIsometryEquiv.coe_unitSphereEquiv_apply, reflFst3]
  exact EuclideanGeometry.hyperplaneReflection_involutive _ (by simp) x.1

/-- Scoped coordinatewise action of `O(1) × O(1)` on `ℝ²`. -/
scoped instance instMulActionO1ProdO1EuclideanTwo :
    MulAction (Matrix.orthogonalGroup (Fin 1) ℝ × Matrix.orthogonalGroup (Fin 1) ℝ)
      (EuclideanSpace ℝ (Fin 2)) where
  smul g x := !₂[g.1.1 0 0 * x 0, g.2.1 0 0 * x 1]
  one_smul x := by
    change !₂[(1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * x 0,
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * x 1] = x; ext i; fin_cases i <;> simp
  mul_smul g₁ g₂ x := by
    change !₂[(g₁.1.1 * g₂.1.1) 0 0 * x 0, (g₁.2.1 * g₂.2.1) 0 0 * x 1] =
      !₂[g₁.1.1 0 0 * (g₂.1.1 0 0 * x 0), g₁.2.1 0 0 * (g₂.2.1 0 0 * x 1)]
    ext i; fin_cases i <;> simp [Matrix.mul_apply, mul_assoc]

/-- Scoped reflection action of `ℤˣ` on `TauCeti.RealProjectiveSpace 2`. -/
scoped instance instMulActionIntUnitsRP2 : MulAction ℤˣ (TauCeti.RealProjectiveSpace 2) where
  smul u p := if u = 1 then p else rp2Refl p
  one_smul p := by change (if (1 : ℤˣ) = 1 then p else rp2Refl p) = p; simp
  mul_smul u₁ u₂ p := by
    change (if u₁ * u₂ = 1 then p else rp2Refl p) = if u₁ = 1 then (if u₂ = 1 then p else rp2Refl p)
      else rp2Refl (if u₂ = 1 then p else rp2Refl p)
    rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or u₂ with rfl | rfl <;> simp [rp2Refl_involutive p]

/-- Scoped reflection action of `ℤˣ` on `TauCeti.WithMetric (roundMetric 2)`. -/
scoped instance instMulActionIntUnitsRP2WithMetric :
    MulAction ℤˣ (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric 2)) where
  smul u y := TauCeti.WithMetric.toWithMetric _ (u • y.ofWithMetric)
  one_smul y := TauCeti.WithMetric.ofWithMetric_injective (by
    change (TauCeti.WithMetric.toWithMetric _ ((1 : ℤˣ) • y.ofWithMetric)).ofWithMetric = _
    rw [TauCeti.WithMetric.ofWithMetric_toWithMetric, one_smul])
  mul_smul u₁ u₂ y := TauCeti.WithMetric.ofWithMetric_injective (by
    change (TauCeti.WithMetric.toWithMetric _ ((u₁ * u₂) • y.ofWithMetric)).ofWithMetric =
      (TauCeti.WithMetric.toWithMetric _ (u₁ • (TauCeti.WithMetric.toWithMetric _
        (u₂ • y.ofWithMetric)).ofWithMetric)).ofWithMetric; simp only [mul_smul])

end Examples

open scoped Examples

private lemma norm_sq_two (x : EuclideanSpace ℝ (Fin 2)) : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
  simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm

private lemma norm_sq_three (x : EuclideanSpace ℝ (Fin 3)) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
  simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc] using
    (EuclideanSpace.norm_sq_eq x).symm

private lemma norm_eq_one_of_sq_eq_one {E : Type*} [SeminormedAddCommGroup E] {v : E}
    (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 :=
  (sq_eq_one_iff.1 h).resolve_right (by linarith [norm_nonneg v])

/-! ### 1. Introductory Example 1: `ℝ² / SO(2) ≃ₜ [0, ∞) × {0}` -/

section IntroExample1

/-- The strict fundamental domain `D₁ = [0, ∞) × {0} ⊆ ℝ²` for the `SO(2)`-action on `ℝ²`. -/
@[expose] def so2FundamentalDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 = 0}

/-- Definitional formula for `so2FundamentalDomain`. -/
theorem so2FundamentalDomain_def :
    so2FundamentalDomain = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 = 0} := rfl

@[simp] theorem mem_so2FundamentalDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ so2FundamentalDomain ↔ 0 ≤ x 0 ∧ x 1 = 0 := Iff.rfl

private lemma so2_smul_eq (A : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    A • x = Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨A.1, A.prop.1⟩ x :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨A.1, A.prop.1⟩ x).symm

private lemma exists_so2_smul_eq_norm_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ A : Matrix.specialOrthogonalGroup (Fin 2) ℝ, A • x = !₂[‖x‖, 0] := by
  by_cases hx : x = 0; · refine ⟨1, ?_⟩; subst hx; ext i; fin_cases i <;> simp
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  let r := ‖x‖; let c := x 0 / r; let s := x 1 / r
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => c | 0, 1 => s | 1, 0 => -s | 1, 1 => c
  have hsq : x 0 ^ 2 + x 1 ^ 2 = r ^ 2 := norm_sq_two x
  have hM : M ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    refine ⟨rfl, by change s = -(-s); ring, ?_⟩
    change c ^ 2 + s ^ 2 = 1; dsimp only [c, s]
    rw [div_pow, div_pow, ← add_div, hsq, div_self (pow_ne_zero 2 hr.ne')]
  refine ⟨⟨M, hM⟩, ?_⟩; rw [so2_smul_eq, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  ext i; fin_cases i
  · change Matrix.mulVec M x.ofLp 0 = r; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change c * x 0 + s * x 1 = r; dsimp only [c, s]
    calc (x 0 / r) * x 0 + (x 1 / r) * x 1 = (x 0 ^ 2 + x 1 ^ 2) / r := by ring
      _ = r := by rw [hsq, sq, mul_div_cancel_right₀ _ hr.ne']
  · change Matrix.mulVec M x.ofLp 1 = 0; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (-s) * x 0 + c * x 1 = 0; dsimp only [c, s]; ring

/-- The strict fundamental domain `D₁` is homeomorphic to `[0, ∞) × {0}`. -/
@[expose] def so2FundamentalDomainHomeomorph :
    so2FundamentalDomain ≃ₜ (Set.Ici (0 : ℝ) × ({0} : Set ℝ)) where
  toFun x := (⟨x.1 0, x.2.1⟩, ⟨0, rfl⟩)
  invFun p := ⟨!₂[p.1.1, 0], p.1.2, rfl⟩
  left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (by ext i; fin_cases i <;> [rfl; exact hx.2.symm])
  right_inv := fun ⟨⟨_, _⟩, ⟨_, hz⟩⟩ ↦ by ext <;> [rfl; exact hz.symm]
  continuous_toFun :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      continuous_const
  continuous_invFun := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
    fin_cases i; exacts [continuous_subtype_val.comp continuous_fst,
      continuous_const])).subtype_mk _

@[simp] theorem so2FundamentalDomainHomeomorph_apply (x : so2FundamentalDomain) :
    so2FundamentalDomainHomeomorph x = (⟨x.1 0, x.2.1⟩, ⟨0, rfl⟩) := rfl

@[simp] theorem so2FundamentalDomainHomeomorph_symm_apply (p : Set.Ici (0 : ℝ) × ({0} : Set ℝ)) :
    (so2FundamentalDomainHomeomorph.symm p : EuclideanSpace ℝ (Fin 2)) = !₂[p.1.1, 0] := rfl

private def so2DomainEquivQuotient :
    so2FundamentalDomain ≃ₜ MulAction.orbitRel.Quotient (Matrix.specialOrthogonalGroup (Fin 2) ℝ)
      (EuclideanSpace ℝ (Fin 2)) where
  toFun x := orbitProj (Matrix.specialOrthogonalGroup (Fin 2) ℝ) x.1
  invFun := Quotient.lift
    (fun x ↦ so2FundamentalDomainHomeomorph.symm (⟨‖x‖, norm_nonneg x⟩, ⟨0, rfl⟩))
    fun a b hab ↦ by
      obtain ⟨A, rfl⟩ : ∃ A : Matrix.specialOrthogonalGroup (Fin 2) ℝ, A • b = a := hab
      have hn : ‖A • b‖ = ‖b‖ := by
        rw [so2_smul_eq]
        exact (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨A.1, A.prop.1⟩).norm_map b
      simp [hn]
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 := by rw [← norm_sq_two x, hx.2]; ring
    have hn : ‖x‖ = x 0 := (sq_eq_sq₀ (norm_nonneg x) hx.1).mp hsq
    ext i; fin_cases i; exacts [by simp [hn], by simp [hx.2]])
  right_inv q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨A, hA⟩ := exists_so2_smul_eq_norm_zero x; exact Quotient.sound ⟨A, hA⟩
  continuous_toFun := continuous_quotient_mk'.comp continuous_subtype_val
  continuous_invFun := (so2FundamentalDomainHomeomorph.symm.continuous.comp
    ((continuous_norm.subtype_mk _).prodMk continuous_const)).quotient_lift _

/-- `D₁ = [0, ∞) × {0}` is a strict fundamental domain for `SO(2)` acting on `ℝ²`. -/
theorem so2_isStrictFundamentalDomain :
    IsStrictFundamentalDomain (Matrix.specialOrthogonalGroup (Fin 2) ℝ) so2FundamentalDomain :=
  ⟨so2DomainEquivQuotient, fun _ ↦ rfl⟩

/-- The orbit projection `ℝ² → ℝ² / SO(2)` admits a continuous section. -/
theorem so2_hasContinuousSection :
    HasContinuousSection (Matrix.specialOrthogonalGroup (Fin 2) ℝ) (EuclideanSpace ℝ (Fin 2)) :=
  so2_isStrictFundamentalDomain.hasContinuousSection

/-- Explicit homeomorphism `ℝ² / SO(2) ≃ₜ [0, ∞) × {0}`. -/
def so2QuotientHomeomorph :
    MulAction.orbitRel.Quotient (Matrix.specialOrthogonalGroup (Fin 2) ℝ)
      (EuclideanSpace ℝ (Fin 2)) ≃ₜ (Set.Ici (0 : ℝ) × ({0} : Set ℝ)) :=
  so2DomainEquivQuotient.symm.trans so2FundamentalDomainHomeomorph

@[simp] theorem so2QuotientHomeomorph_apply (x : EuclideanSpace ℝ (Fin 2)) : so2QuotientHomeomorph
    (orbitProj (Matrix.specialOrthogonalGroup (Fin 2) ℝ) x) = (⟨‖x‖, norm_nonneg x⟩, ⟨0, rfl⟩) :=
  so2FundamentalDomainHomeomorph.apply_symm_apply _

end IntroExample1

/-! ### 2. Introductory Example 2: `ℝ² / (O(1) × O(1)) ≃ₜ [0, ∞) × [0, ∞)` -/

section IntroExample2

/-- The strict fundamental domain `D₂ = [0, ∞) × [0, ∞) ⊆ ℝ²` for `O(1) × O(1)` acting on `ℝ²`. -/
@[expose] def o1ProdO1FundamentalDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1}

/-- Definitional formula for `o1ProdO1FundamentalDomain`. -/
theorem o1ProdO1FundamentalDomain_def :
    o1ProdO1FundamentalDomain = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} := rfl

@[simp] theorem mem_o1ProdO1FundamentalDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ o1ProdO1FundamentalDomain ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := Iff.rfl

private lemma o1ProdO1_smul_apply
    (g : Matrix.orthogonalGroup (Fin 1) ℝ × Matrix.orthogonalGroup (Fin 1) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : g • x = !₂[g.1.1 0 0 * x 0, g.2.1 0 0 * x 1] := rfl

private lemma abs_o1_entry (A : Matrix.orthogonalGroup (Fin 1) ℝ) : |A.1 0 0| = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 1) ℝ).1 A.2) 0) 0
  rw [Matrix.mul_apply, Fintype.sum_unique] at h
  rcases sq_eq_one_iff.1 (by simpa [sq] using h) with h1 | h1 <;> simp [h1]

private lemma exists_o1ProdO1_smul_eq_abs (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ g : Matrix.orthogonalGroup (Fin 1) ℝ × Matrix.orthogonalGroup (Fin 1) ℝ,
      g • x = !₂[|x 0|, |x 1|] := by
  let neg : Matrix.orthogonalGroup (Fin 1) ℝ :=
    ⟨Matrix.of fun _ _ ↦ (-1 : ℝ), (Matrix.mem_orthogonalGroup_iff (Fin 1) ℝ).2 (by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])⟩
  let A := if 0 ≤ x 0 then (1 : Matrix.orthogonalGroup (Fin 1) ℝ) else neg
  let B := if 0 ≤ x 1 then (1 : Matrix.orthogonalGroup (Fin 1) ℝ) else neg
  refine ⟨(A, B), ?_⟩; rw [o1ProdO1_smul_apply]; ext i; fin_cases i
  · dsimp only [A]; split_ifs with h0
    exacts [by simp [abs_of_nonneg h0], by simp [neg, abs_of_neg (lt_of_not_ge h0)]]
  · dsimp only [B]; split_ifs with h1
    exacts [by simp [abs_of_nonneg h1], by simp [neg, abs_of_neg (lt_of_not_ge h1)]]

/-- The strict fundamental domain `D₂` is homeomorphic to `[0, ∞) × [0, ∞)`. -/
@[expose] def o1ProdO1FundamentalDomainHomeomorph :
    o1ProdO1FundamentalDomain ≃ₜ (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) where
  toFun x := (⟨x.1 0, x.2.1⟩, ⟨x.1 1, x.2.2⟩)
  invFun p := ⟨!₂[p.1.1, p.2.1], p.1.2, p.2.2⟩
  left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> rfl
  continuous_toFun :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
    fin_cases i; exacts [continuous_subtype_val.comp continuous_fst,
      continuous_subtype_val.comp continuous_snd])).subtype_mk _

@[simp] theorem o1ProdO1FundamentalDomainHomeomorph_apply (x : o1ProdO1FundamentalDomain) :
    o1ProdO1FundamentalDomainHomeomorph x = (⟨x.1 0, x.2.1⟩, ⟨x.1 1, x.2.2⟩) := rfl

@[simp] theorem o1ProdO1FundamentalDomainHomeomorph_symm_apply
    (p : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) :
    (o1ProdO1FundamentalDomainHomeomorph.symm p : EuclideanSpace ℝ (Fin 2)) = !₂[p.1.1, p.2.1] :=
  rfl

private def o1DomainEquivQuotient :
    o1ProdO1FundamentalDomain ≃ₜ MulAction.orbitRel.Quotient
      (Matrix.orthogonalGroup (Fin 1) ℝ × Matrix.orthogonalGroup (Fin 1) ℝ)
      (EuclideanSpace ℝ (Fin 2)) where
  toFun x := orbitProj (Matrix.orthogonalGroup (Fin 1) ℝ × Matrix.orthogonalGroup (Fin 1) ℝ) x.1
  invFun := Quotient.lift (fun x ↦ o1ProdO1FundamentalDomainHomeomorph.symm
      (⟨|x 0|, abs_nonneg _⟩, ⟨|x 1|, abs_nonneg _⟩)) fun a b hab ↦ by
    obtain ⟨g, rfl⟩ :
        ∃ g : Matrix.orthogonalGroup (Fin 1) ℝ × Matrix.orthogonalGroup (Fin 1) ℝ, g • b = a := hab
    ext i; fin_cases i
    · change |((g • b) 0)| = |b 0|; rw [o1ProdO1_smul_apply]; simp [abs_mul, abs_o1_entry g.1]
    · change |((g • b) 1)| = |b 1|; rw [o1ProdO1_smul_apply]; simp [abs_mul, abs_o1_entry g.2]
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
    ext i; fin_cases i; exacts [by simp [abs_of_nonneg hx.1], by simp [abs_of_nonneg hx.2]])
  right_inv q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨g, hg⟩ := exists_o1ProdO1_smul_eq_abs x; exact Quotient.sound ⟨g, hg⟩
  continuous_toFun := continuous_quotient_mk'.comp continuous_subtype_val
  continuous_invFun := (o1ProdO1FundamentalDomainHomeomorph.symm.continuous.comp
    (((continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).subtype_mk _).prodMk
      ((continuous_abs.comp
        (EuclideanSpace.proj (1 : Fin 2)).continuous).subtype_mk _))).quotient_lift _

/-- `D₂ = [0, ∞) × [0, ∞)` is a strict fundamental domain for `O(1) × O(1)` acting on `ℝ²`. -/
theorem o1ProdO1_isStrictFundamentalDomain : IsStrictFundamentalDomain
    (Matrix.orthogonalGroup (Fin 1) ℝ × Matrix.orthogonalGroup (Fin 1) ℝ)
    o1ProdO1FundamentalDomain := ⟨o1DomainEquivQuotient, fun _ ↦ rfl⟩

/-- The orbit projection `ℝ² → ℝ² / (O(1) × O(1))` admits a continuous section. -/
theorem o1ProdO1_hasContinuousSection : HasContinuousSection
    (Matrix.orthogonalGroup (Fin 1) ℝ × Matrix.orthogonalGroup (Fin 1) ℝ)
    (EuclideanSpace ℝ (Fin 2)) := o1ProdO1_isStrictFundamentalDomain.hasContinuousSection

/-- Explicit homeomorphism `ℝ² / (O(1) × O(1)) ≃ₜ [0, ∞) × [0, ∞)`. -/
def o1ProdO1QuotientHomeomorph : MulAction.orbitRel.Quotient
    (Matrix.orthogonalGroup (Fin 1) ℝ × Matrix.orthogonalGroup (Fin 1) ℝ)
    (EuclideanSpace ℝ (Fin 2)) ≃ₜ (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) :=
  o1DomainEquivQuotient.symm.trans o1ProdO1FundamentalDomainHomeomorph

@[simp] theorem o1ProdO1QuotientHomeomorph_apply (x : EuclideanSpace ℝ (Fin 2)) :
    o1ProdO1QuotientHomeomorph
      (orbitProj (Matrix.orthogonalGroup (Fin 1) ℝ × Matrix.orthogonalGroup (Fin 1) ℝ) x) =
      (⟨|x 0|, abs_nonneg _⟩, ⟨|x 1|, abs_nonneg _⟩) :=
  o1ProdO1FundamentalDomainHomeomorph.apply_symm_apply _

end IntroExample2

/-! ### 3. Example 6: Reflection on `ℝP²` Without a Continuous Section -/

section Example6RP2

open Examples (reflFst3 reflFst3_apply sphereRefl sphereRefl_apply_coord rp2Refl rp2Refl_mk)
open TauCeti (WithMetric freeLocus mem_freeLocus)
open TauCeti.RealProjectiveSpace (roundMetric projWithMetric projWithMetric_def projWithMetric_neg
  projWithMetric_eq_projWithMetric_iff surjective_projWithMetric isCoveringMap_projWithMetric
  isLocalDiffeomorph_projWithMetric isLocalRiemannianIsometry_projWithMetric)

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The `i`-th standard basis vector as a point of `S²`. -/
@[expose] def sphereBasisVec (i : Fin 3) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-- The projective line `L = {[v] ∈ ℝP² | v₀ = 0}` fixed by the reflection `(-1 : ℤˣ)`. -/
@[expose] def rp2FixedLine : Set (WithMetric (roundMetric 2)) :=
  {y | ∃ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, v.1 0 = 0 ∧ projWithMetric 2 v = y}

/-- Definitional formula for `rp2FixedLine`. -/
theorem rp2FixedLine_def : rp2FixedLine =
    {y | ∃ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      v.1 0 = 0 ∧ projWithMetric 2 v = y} := rfl

private lemma neg_one_smul_projWithMetric (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (-1 : ℤˣ) • projWithMetric 2 x = projWithMetric 2 (sphereRefl x) := by
  change WithMetric.toWithMetric _ (if (-1 : ℤˣ) = 1 then _ else rp2Refl _) = _
  simp [show (-1 : ℤˣ) ≠ 1 by decide, rp2Refl_mk, projWithMetric_def]

private lemma exists_localInverse_neg_one (y : WithMetric (roundMetric 2)) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      let σ := (isLocalDiffeomorph_projWithMetric 2 x).localInverse
      projWithMetric 2 ∘ σ =ᶠ[𝓝 y] id ∧
        (fun z : WithMetric (roundMetric 2) ↦ (-1 : ℤˣ) • z) =ᶠ[𝓝 y]
          projWithMetric 2 ∘ sphereRefl ∘ σ ∧ ContMDiffAt (𝓡 2) (𝓡 2) ∞ σ y := by
  obtain ⟨x, hx⟩ := surjective_projWithMetric 2 y
  have hloc := isLocalDiffeomorph_projWithMetric 2 x
  have hσ_ev : projWithMetric 2 ∘ hloc.localInverse =ᶠ[𝓝 y] id :=
    hx ▸ hloc.localInverse_eventuallyEq_right
  refine ⟨x, hσ_ev, ?_, (hx ▸ hloc.contMDiffAt_localInverse).of_le le_top⟩
  filter_upwards [hσ_ev] with z hz
  exact (congrArg ((-1 : ℤˣ) • ·) hz).symm.trans (neg_one_smul_projWithMetric _)

/-- The `ℤˣ`-action on `TauCeti.WithMetric (roundMetric 2)` is by smooth isometries. -/
theorem rp2_isIsometricRiemannianAction :
    IsIsometricRiemannianAction (𝓡 2) ℤˣ (WithMetric (roundMetric 2)) := by
  refine ⟨fun u ↦ ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨.refl (𝓡 2) _, fun y ↦ by rw [TauCeti.RiemannianIsometry.refl_apply, one_smul]⟩
  · let proj := projWithMetric 2
    let R_iso := LinearIsometryEquiv.unitSphereRiemannianIsometry (n := 2) (k := 2) reflFst3
    let R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _ := R_iso
    have hR_eq : R = sphereRefl := LinearIsometryEquiv.coe_unitSphereRiemannianIsometry reflFst3
    let f : WithMetric (roundMetric 2) → WithMetric (roundMetric 2) := fun y ↦ (-1 : ℤˣ) • y
    have hloc_proj := isLocalDiffeomorph_projWithMetric 2
    have hiso_proj := isLocalRiemannianIsometry_projWithMetric 2
    have hf_cmd : ContMDiff (𝓡 2) (𝓡 2) ∞ f := fun y ↦ by
      obtain ⟨x, _, hf_ev, hσ_cmd⟩ := exists_localInverse_neg_one y
      let σ := (hloc_proj x).localInverse; rw [← hR_eq] at hf_ev
      exact (((hloc_proj.contMDiff.of_le le_top) (R (σ y))).comp y
        ((R_iso.toDiffeomorph.contMDiff (σ y)).comp y hσ_cmd)).congr_of_eventuallyEq hf_ev
    have hf_inv : Function.Involutive f := fun y ↦ by dsimp only [f]; rw [← mul_smul]; simp
    let Φ_diff : Diffeomorph (𝓡 2) (𝓡 2) _ _ ∞ := ⟨⟨f, f, hf_inv, hf_inv⟩, hf_cmd, hf_cmd⟩
    have congr_pt : ∀ {a b : WithMetric (roundMetric 2)} (_ : a = b)
        (u₁ : TangentSpace (𝓡 2) a) (u₂ : TangentSpace (𝓡 2) b)
        (_ : (u₁ : EuclideanSpace ℝ (Fin 2)) = u₂) (v₁ : TangentSpace (𝓡 2) a)
        (v₂ : TangentSpace (𝓡 2) b) (_ : (v₁ : EuclideanSpace ℝ (Fin 2)) = v₂),
        inner ℝ u₁ v₁ = inner ℝ u₂ v₂ := by
      rintro a _ rfl u₁ u₂ hu v₁ v₂ hv; obtain rfl : u₁ = u₂ := hu; obtain rfl : v₁ = v₂ := hv; rfl
    refine ⟨{ toDiffeomorph := Φ_diff, inner_mfderiv' := fun y v w ↦ ?_ }, fun _ ↦ rfl⟩
    obtain ⟨x, hσ_ev, hf_ev, hσ_cmd⟩ := exists_localInverse_neg_one y
    let σ := (hloc_proj x).localInverse; rw [← hR_eq] at hf_ev
    have hσ_md := hσ_cmd.mdifferentiableAt (by simp); have hR_md := R_iso.mdifferentiableAt (σ y)
    let v₀ := mfderiv (𝓡 2) (𝓡 2) σ y v; let w₀ := mfderiv (𝓡 2) (𝓡 2) σ y w
    have hinv_act (z : TangentSpace (𝓡 2) y) : (mfderiv (𝓡 2) (𝓡 2) proj (σ y)
        (mfderiv (𝓡 2) (𝓡 2) σ y z) : EuclideanSpace ℝ (Fin 2)) = z := by
      have h1 := congrArg (fun L : TangentSpace (𝓡 2) y →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ L z)
        (hσ_ev.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 2))
      rwa [mfderiv_comp y (hiso_proj.mdifferentiableAt (σ y)) hσ_md, mfderiv_id] at h1
    have hfor_act (z : TangentSpace (𝓡 2) y) : (mfderiv (𝓡 2) (𝓡 2) Φ_diff y z :
        EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡 2) (𝓡 2) proj (R (σ y))
          (mfderiv (𝓡 2) (𝓡 2) R (σ y) (mfderiv (𝓡 2) (𝓡 2) σ y z)) :=
      (congrArg (fun L : TangentSpace (𝓡 2) y →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ L z)
        (hf_ev.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 2))).trans
        ((DFunLike.congr_fun (mfderiv_comp y (hiso_proj.mdifferentiableAt (R (σ y)))
          (hR_md.comp y hσ_md)) z).trans
          (congrArg _ (DFunLike.congr_fun (mfderiv_comp y hR_md hσ_md) z)))
    calc inner ℝ (mfderiv (𝓡 2) (𝓡 2) Φ_diff y v) (mfderiv (𝓡 2) (𝓡 2) Φ_diff y w)
        = inner ℝ (mfderiv (𝓡 2) (𝓡 2) proj (R (σ y)) (mfderiv (𝓡 2) (𝓡 2) R (σ y) v₀))
            (mfderiv (𝓡 2) (𝓡 2) proj (R (σ y)) (mfderiv (𝓡 2) (𝓡 2) R (σ y) w₀)) :=
          congr_pt hf_ev.eq_of_nhds _ _ (hfor_act v) _ _ (hfor_act w)
      _ = inner ℝ v₀ w₀ :=
          (hiso_proj.inner_mfderiv (R (σ y)) _ _).trans (R_iso.inner_mfderiv (σ y) v₀ w₀)
      _ = inner ℝ v w := (hiso_proj.inner_mfderiv (σ y) v₀ w₀).symm.trans
          (congr_pt hσ_ev.eq_of_nhds _ _ (hinv_act v) _ _ (hinv_act w))

private lemma mem_fixedBy_neg_one_sphere_iff (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    projWithMetric 2 v ∈ MulAction.fixedBy (WithMetric (roundMetric 2)) (-1 : ℤˣ) ↔
      v.1 0 = 0 ∨ (v.1 1 = 0 ∧ v.1 2 = 0) := by
  rw [MulAction.mem_fixedBy, neg_one_smul_projWithMetric, projWithMetric_eq_projWithMetric_iff]
  constructor
  · rintro (h | h)
    · have h0 := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p.1 0) h
      rw [sphereRefl_apply_coord] at h0; simp only [↓reduceIte] at h0; exact Or.inl (by linarith)
    · have h1 := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p.1 1) h
      have h2 := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p.1 2) h
      rw [sphereRefl_apply_coord] at h1 h2
      change v.1 1 = -(v.1 1) at h1; change v.1 2 = -(v.1 2) at h2
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (h0 | ⟨h1, h2⟩)
    · left; ext i; rw [sphereRefl_apply_coord]; fin_cases i <;> simp [h0]
    · right; ext i; rw [sphereRefl_apply_coord]; fin_cases i
      exacts [rfl, by change v.1 1 = -(v.1 1); linarith, by change v.1 2 = -(v.1 2); linarith]

/-- The `ℤˣ`-action on `TauCeti.WithMetric (roundMetric 2)` is faithful. -/
theorem rp2_faithfulSMul : FaithfulSMul ℤˣ (WithMetric (roundMetric 2)) := by
  refine ⟨fun {u₁ u₂} h ↦ ?_⟩
  let v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨!₂[3 / 5, 4 / 5, 0],
    mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_sq_eq_one (by rw [← norm_sq_three]; norm_num))⟩
  have hne : (-1 : ℤˣ) • projWithMetric 2 v₀ ≠ projWithMetric 2 v₀ := fun hfix ↦ by
    rcases (mem_fixedBy_neg_one_sphere_iff v₀).1 (MulAction.mem_fixedBy.2 hfix) with h | ⟨h, _⟩
    exacts [by change (3 / 5 : ℝ) = 0 at h; norm_num at h,
      by change (4 / 5 : ℝ) = 0 at h; norm_num at h]
  have hrel : (u₁ * u₂⁻¹) • projWithMetric 2 v₀ = projWithMetric 2 v₀ := by
    rw [mul_smul, h (u₂⁻¹ • projWithMetric 2 v₀), ← mul_smul, mul_inv_cancel, one_smul]
  rcases Int.units_eq_one_or (u₁ * u₂⁻¹) with heq | heq
  exacts [mul_inv_eq_one.1 heq, absurd (heq ▸ hrel) hne]

/-- The fixed-point set of `-1 : ℤˣ` on `ℝP²` is `rp2FixedLine ∪ {[e₀]}`. -/
theorem rp2_fixedBy_neg_one :
    MulAction.fixedBy (WithMetric (roundMetric 2)) (-1 : ℤˣ) =
      rp2FixedLine ∪ {projWithMetric 2 (sphereBasisVec 0)} := by
  ext y; obtain ⟨v, rfl⟩ := surjective_projWithMetric 2 y
  rw [mem_fixedBy_neg_one_sphere_iff, mem_union, mem_singleton_iff,
    projWithMetric_eq_projWithMetric_iff]
  constructor
  · rintro (h0 | ⟨h1, h2⟩)
    · exact Or.inl ⟨v, h0, rfl⟩
    · have hsq : v.1 0 ^ 2 = 1 := by
        have h := norm_sq_three v.1; rw [mem_sphere_zero_iff_norm.1 v.2, one_pow, h1, h2] at h
        linarith
      refine Or.inr ?_
      rcases sq_eq_one_iff.1 hsq with h0 | h0
      exacts [Or.inl (by ext i; fin_cases i <;> simp [sphereBasisVec, h0, h1, h2]),
        Or.inr (by ext i; fin_cases i <;> simp [sphereBasisVec, h0, h1, h2])]
  · rintro (⟨w, hw0, hw⟩ | (hpos | hneg))
    · rw [projWithMetric_eq_projWithMetric_iff] at hw; rcases hw with rfl | rfl
      exacts [Or.inl hw0, Or.inl (by change -v.1 0 = 0 at hw0; linarith)]
    exacts [Or.inr (by simp [hpos, sphereBasisVec]), Or.inr (by simp [hneg, sphereBasisVec])]

/-- The fixed projective line `L` and the isolated fixed point `[e₀]` are disjoint. -/
theorem rp2_disjoint_fixedLine_isolated :
    Disjoint rp2FixedLine {projWithMetric 2 (sphereBasisVec 0)} := by
  rw [Set.disjoint_singleton_right]; rintro ⟨v, hv0, hv⟩
  rw [projWithMetric_eq_projWithMetric_iff] at hv; rcases hv with rfl | hneg
  · change (1 : ℝ) = 0 at hv0; norm_num at hv0
  · have h0 := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p.1 0) hneg
    change v.1 0 = -(1 : ℝ) at h0; linarith

private def embedS1ToS2 (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[0, w.1 0, w.1 1], mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_sq_eq_one (by
    have hw := norm_sq_two w.1; rw [mem_sphere_zero_iff_norm.1 w.2, one_pow] at hw
    rw [← norm_sq_three]; change (0 : ℝ) ^ 2 + w.1 0 ^ 2 + w.1 1 ^ 2 = 1; linarith))⟩

private def rp1ToRP2 : TauCeti.RealProjectiveSpace 1 → WithMetric (roundMetric 2) :=
  TauCeti.RealProjectiveSpace.lift 1 (fun w ↦ projWithMetric 2 (embedS1ToS2 w)) fun w ↦ by
    have h : embedS1ToS2 (-w) = -embedS1ToS2 w := by ext i; fin_cases i <;> simp [embedS1ToS2]
    rw [h, projWithMetric_neg]

private lemma rp1ToRP2_mk (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    rp1ToRP2 (TauCeti.RealProjectiveSpace.mk 1 w) = projWithMetric 2 (embedS1ToS2 w) :=
  TauCeti.RealProjectiveSpace.lift_mk 1 _ _ w

private lemma continuous_rp1ToRP2 : Continuous rp1ToRP2 := by
  rw [(TauCeti.RealProjectiveSpace.isQuotientMap_mk 1).continuous_iff,
    show rp1ToRP2 ∘ TauCeti.RealProjectiveSpace.mk 1 = projWithMetric 2 ∘ embedS1ToS2 from
      funext rp1ToRP2_mk]
  exact (isCoveringMap_projWithMetric 2).continuous.comp
    (((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i; exacts [continuous_const,
        (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val,
        (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val])).subtype_mk _)

/-- The fixed projective line `L = {[v] | v₀ = 0}` is homeomorphic to `ℝP¹`. -/
def rp2FixedLineHomeomorph : rp2FixedLine ≃ₜ TauCeti.RealProjectiveSpace 1 := by
  let f : TauCeti.RealProjectiveSpace 1 → rp2FixedLine := fun p ↦ ⟨rp1ToRP2 p, by
    induction p using TauCeti.RealProjectiveSpace.inductionOn with
    | h w => exact ⟨embedS1ToS2 w, rfl, (rp1ToRP2_mk w).symm⟩⟩
  have hinj : Function.Injective embedS1ToS2 := fun _ _ h ↦ by
    have h' := congrArg Subtype.val h; ext i; fin_cases i
    exacts [congrArg (· 1) h', congrArg (· 2) h']
  have hf_inj : Function.Injective f := fun p₁ p₂ h ↦ by
    induction p₁ using TauCeti.RealProjectiveSpace.inductionOn with | h w₁ =>
    induction p₂ using TauCeti.RealProjectiveSpace.inductionOn with | h w₂ =>
    have h' : projWithMetric 2 (embedS1ToS2 w₁) = projWithMetric 2 (embedS1ToS2 w₂) :=
      (rp1ToRP2_mk w₁).symm.trans ((congrArg Subtype.val h).trans (rp1ToRP2_mk w₂))
    rw [projWithMetric_eq_projWithMetric_iff] at h'; rcases h' with heq | hneg
    · rw [hinj heq]
    · rw [hinj (hneg.trans (show -embedS1ToS2 w₂ = embedS1ToS2 (-w₂) by
        ext i; fin_cases i <;> simp [embedS1ToS2])), TauCeti.RealProjectiveSpace.mk_neg]
  have hf_surj : Function.Surjective f := fun ⟨y, v, hv0, hy⟩ ↦ by
    let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨!₂[v.1 1, v.1 2], mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_sq_eq_one (by
        have hv := norm_sq_three v.1; rw [mem_sphere_zero_iff_norm.1 v.2, one_pow, hv0] at hv
        rw [← norm_sq_two]; change v.1 1 ^ 2 + v.1 2 ^ 2 = 1; linarith))⟩
    refine ⟨TauCeti.RealProjectiveSpace.mk 1 w, Subtype.ext ?_⟩
    change rp1ToRP2 (TauCeti.RealProjectiveSpace.mk 1 w) = y; rw [rp1ToRP2_mk, ← hy]
    congr 1; ext i; fin_cases i <;> [exact hv0.symm; rfl; rfl]
  exact ((isHomeomorph_iff_continuous_bijective.2
    ⟨continuous_rp1ToRP2.subtype_mk _, hf_inj, hf_surj⟩).homeomorph f).symm

/-- The fixed projective line `L` is closed in `ℝP²`. -/
theorem rp2_isClosed_fixedLine : IsClosed rp2FixedLine := by
  rw [show rp2FixedLine = Set.range rp1ToRP2 from Set.ext fun y ↦ ⟨fun hy ↦
    let ⟨p, hp⟩ := rp2FixedLineHomeomorph.symm.surjective ⟨y, hy⟩
    ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ ↦ hp ▸ by
      induction p using TauCeti.RealProjectiveSpace.inductionOn with
      | h w => exact ⟨embedS1ToS2 w, rfl, (rp1ToRP2_mk w).symm⟩⟩]
  exact (isCompact_range continuous_rp1ToRP2).isClosed

private lemma mfderiv_neg_one_projWithMetric_basis1 :
    let e₁ := sphereBasisVec 1; let p₁ := projWithMetric 2 e₁
    let R := LinearIsometryEquiv.unitSphereEquiv reflFst3
    have hRe₁ : R e₁ = e₁ := by
      ext i; rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, reflFst3_apply]
      fin_cases i <;> simp [e₁, sphereBasisVec]
    ∀ u : TangentSpace (𝓡 2) e₁,
      let dR : TangentSpace (𝓡 2) e₁ := hRe₁ ▸ mfderiv (𝓡 2) (𝓡 2) R e₁ u
      (mfderiv (𝓡 2) (𝓡 2) (fun y : WithMetric (roundMetric 2) ↦ (-1 : ℤˣ) • y) p₁
        (mfderiv (𝓡 2) (𝓡 2) (projWithMetric 2) e₁ u) : EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡 2) (𝓡 2) (projWithMetric 2) e₁ dR ∧
      (TauCeti.sphereTangentEquiv e₁ dR : EuclideanSpace ℝ (Fin 3)) =
        reflFst3 (TauCeti.sphereTangentEquiv e₁ u : EuclideanSpace ℝ (Fin 3)) := by
  intro e₁ p₁ R hRe₁ u _; have hiso := isLocalRiemannianIsometry_projWithMetric 2
  have hR_md : MDifferentiableAt (𝓡 2) (𝓡 2) R e₁ :=
    (LinearIsometryEquiv.contMDiff_unitSphereEquiv (m := ∞) reflFst3 e₁).mdifferentiableAt
      (by simp)
  have hchain {b} (hb : R e₁ = b) :
      (mfderiv (𝓡 2) (𝓡 2) (fun y : WithMetric (roundMetric 2) ↦ (-1 : ℤˣ) • y) p₁
        (mfderiv (𝓡 2) (𝓡 2) (projWithMetric 2) e₁ u) : EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡 2) (𝓡 2) (projWithMetric 2) b (hb ▸ mfderiv (𝓡 2) (𝓡 2) R e₁ u) := by
    cases hb
    have hL := mfderiv_comp e₁ ((rp2_isIsometricRiemannianAction.contMDiff (-1 : ℤˣ)
      p₁).mdifferentiableAt (by simp)) (hiso.mdifferentiableAt e₁)
    rw [show (fun y : WithMetric (roundMetric 2) ↦ (-1 : ℤˣ) • y) ∘ projWithMetric 2 =
      projWithMetric 2 ∘ R from funext neg_one_smul_projWithMetric] at hL
    exact congrArg (fun L : TangentSpace (𝓡 2) e₁ →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ L u)
      (hL.symm.trans (mfderiv_comp e₁ (hiso.mdifferentiableAt (R e₁)) hR_md))
  have htan {b} (hb : R e₁ = b) :
      (TauCeti.sphereTangentEquiv b (hb ▸ mfderiv (𝓡 2) (𝓡 2) R e₁ u) :
        EuclideanSpace ℝ (Fin 3)) =
        reflFst3 (TauCeti.sphereTangentEquiv e₁ u : EuclideanSpace ℝ (Fin 3)) := by
    cases hb; rw [TauCeti.coe_sphereTangentEquiv_apply, TauCeti.coe_sphereTangentEquiv_apply]
    exact LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv reflFst3 e₁ u
  exact ⟨hchain hRe₁, htan hRe₁⟩

/-- The generator `-1 : ℤˣ` is a reflection over `TauCeti.WithMetric (roundMetric 2)`. -/
theorem rp2_isReflectionOver_neg_one :
    IsReflectionOver (𝓡 2) ℤˣ (WithMetric (roundMetric 2)) (-1 : ℤˣ) := by
  rw [isReflectionOver_iff_exists_codim_one_fixedTangentSubspace rp2_isIsometricRiemannianAction]
  let e₁ := sphereBasisVec 1; let p₁ := projWithMetric 2 e₁
  refine ⟨p₁, by rw [rp2_fixedBy_neg_one]; exact Or.inl ⟨e₁, by simp [e₁, sphereBasisVec], rfl⟩,
    ?_⟩
  let K := Riemannian.fixedTangentSubspace (𝓡 2) {(-1 : ℤˣ)} p₁
  have hiso := isLocalRiemannianIsometry_projWithMetric 2
  let orthVec (k : Fin 3) (hk : k ≠ 1) : TangentSpace (𝓡 2) e₁ :=
    (TauCeti.sphereTangentEquiv e₁).symm ⟨EuclideanSpace.single k 1, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [e₁, sphereBasisVec, EuclideanSpace.inner_single_left, hk.symm]⟩
  have hu_eq (k hk) : (TauCeti.sphereTangentEquiv e₁ (orthVec k hk) : EuclideanSpace ℝ (Fin 3)) =
      EuclideanSpace.single k 1 :=
    congrArg Subtype.val ((TauCeti.sphereTangentEquiv e₁).apply_symm_apply _)
  let u₂ := orthVec 2 (by decide); have h₂ := mfderiv_neg_one_projWithMetric_basis1 u₂
  let u₀ := orthVec 0 (by decide); have h₀ := mfderiv_neg_one_projWithMetric_basis1 u₀
  have hv₂_mem : mfderiv (𝓡 2) (𝓡 2) (projWithMetric 2) e₁ u₂ ∈ K := by
    rw [Riemannian.mem_fixedTangentSubspace_singleton_iff]
    refine h₂.1.trans (congrArg (mfderiv (𝓡 2) (𝓡 2) (projWithMetric 2) e₁) ?_)
    apply (TauCeti.sphereTangentEquiv e₁).injective; apply Subtype.ext
    rw [h₂.2, hu_eq 2 (by decide)]; ext i; rw [reflFst3_apply]; fin_cases i <;> simp
  have hv₂_ne : mfderiv (𝓡 2) (𝓡 2) (projWithMetric 2) e₁ u₂ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : TangentSpace (𝓡 2) e₁ ↦
      (TauCeti.sphereTangentEquiv e₁ z : EuclideanSpace ℝ (Fin 3)) 2)
      (hiso.mfderiv_injective e₁ (h0.trans (map_zero _).symm))
    rw [hu_eq 2 (by decide), map_zero, ZeroMemClass.coe_zero] at h; norm_num at h
  have hv₀_not : mfderiv (𝓡 2) (𝓡 2) (projWithMetric 2) e₁ u₀ ∉ K := fun hmem ↦ by
    rw [Riemannian.mem_fixedTangentSubspace_singleton_iff] at hmem
    have h0 := congrArg (fun z : TangentSpace (𝓡 2) e₁ ↦
      (TauCeti.sphereTangentEquiv e₁ z : EuclideanSpace ℝ (Fin 3)) 0)
      (hiso.mfderiv_injective e₁ (h₀.1.symm.trans hmem))
    rw [h₀.2, hu_eq 0 (by decide), reflFst3_apply] at h0
    simp only [↓reduceIte, PiLp.single_apply] at h0; norm_num at h0
  have hK_pos : 0 < Module.finrank ℝ K := by
    by_contra h0; have hK_bot : K = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact hv₂_ne (by rw [hK_bot] at hv₂_mem; exact hv₂_mem)
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ hv₀_not (by rw [htop]; exact Submodule.mem_top)
  have hK_lt : Module.finrank ℝ K < 2 := (Submodule.finrank_lt hK_ne_top).trans_eq
    finrank_euclideanSpace_fin
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  change Module.finrank ℝ K + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)); omega

/-- The group `ℤˣ` is generated by reflections over `TauCeti.WithMetric (roundMetric 2)`. -/
theorem rp2_isGeneratedByReflections :
    IsGeneratedByReflections (𝓡 2) ℤˣ (WithMetric (roundMetric 2)) := by
  rw [isGeneratedByReflections_iff, eq_top_iff]; intro u _
  rcases Int.units_eq_one_or u with rfl | rfl
  exacts [Subgroup.one_mem _,
    mem_reflectionSubgroup_of_isReflectionOver (𝓡 2) ℤˣ _ rp2_isReflectionOver_neg_one]

/-- The free locus `TauCeti.freeLocus ℤˣ (TauCeti.WithMetric (roundMetric 2))` is connected. -/
theorem rp2_connectedSpace_freeLocus :
    ConnectedSpace (freeLocus ℤˣ (WithMetric (roundMetric 2))) := by
  let D₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ({(0 : EuclideanSpace ℝ (Fin 2))} : Set _)
  have _ : ConnectedSpace D₀ := isConnected_iff_connectedSpace.1 (by
    let S : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := {(⊥ : Submodule ℝ _)}
    have hpc := Riemannian.isPathConnected_sdiff_finset_codim_ge_two
      (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) Metric.isOpen_ball
      (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
      ⟨0, Metric.mem_ball_self zero_lt_one⟩ S fun L hL ↦ by
        rw [Finset.mem_singleton.1 hL, finrank_bot, finrank_euclideanSpace_fin]
    rw [show (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2)))) =
      {(0 : EuclideanSpace ℝ (Fin 2))} by ext z; simp [S]] at hpc
    exact hpc.isConnected)
  let liftUpper : D₀ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z ↦
    ⟨!₂[Real.sqrt (1 - ‖z.1‖ ^ 2), z.1 0, z.1 1], mem_sphere_zero_iff_norm.mpr (
      norm_eq_one_of_sq_eq_one (by
        have hz_lt : ‖z.1‖ < 1 := by simpa using z.2.1
        rw [← norm_sq_three]; change Real.sqrt (1 - ‖z.1‖ ^ 2) ^ 2 + z.1 0 ^ 2 + z.1 1 ^ 2 = 1
        rw [Real.sq_sqrt (sub_nonneg.2 (by nlinarith [norm_nonneg z.1])), add_assoc,
          norm_sq_two, sub_add_cancel]))⟩
  have hlift_cont : Continuous liftUpper :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i; exacts [Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_norm.comp continuous_subtype_val).pow 2)),
        (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val,
        (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val])).subtype_mk _
  have hlift_free (z : D₀) :
      projWithMetric 2 (liftUpper z) ∈ freeLocus ℤˣ (WithMetric (roundMetric 2)) := by
    rw [mem_freeLocus, Subgroup.eq_bot_iff_forall]; intro u hu
    rcases Int.units_eq_one_or u with rfl | rfl; · rfl
    exfalso; rcases (mem_fixedBy_neg_one_sphere_iff (liftUpper z)).1
        (MulAction.mem_fixedBy.2 (MulAction.mem_stabilizer_iff.1 hu)) with h0 | ⟨h1, h2⟩
    · have hz_lt : ‖z.1‖ < 1 := by simpa using z.2.1
      exact absurd h0 (Real.sqrt_pos.2 (by nlinarith [norm_nonneg z.1])).ne'
    · exact z.2.2 (mem_singleton_iff.2 (by ext i; fin_cases i <;> assumption))
  let φ : D₀ → freeLocus ℤˣ (WithMetric (roundMetric 2)) :=
    fun z ↦ ⟨projWithMetric 2 (liftUpper z), hlift_free z⟩
  refine Function.Surjective.connectedSpace (f := φ) (fun ⟨y, hy⟩ ↦ ?_)
    (((isCoveringMap_projWithMetric 2).continuous.comp hlift_cont).subtype_mk _)
  obtain ⟨v, rfl⟩ := surjective_projWithMetric 2 y
  have hnot : projWithMetric 2 v ∉ MulAction.fixedBy _ (-1 : ℤˣ) := fun hfix ↦ by
    rw [mem_freeLocus, Subgroup.eq_bot_iff_forall] at hy
    exact (by decide : (-1 : ℤˣ) ≠ 1) (hy (-1) (MulAction.mem_fixedBy.1 hfix))
  rw [mem_fixedBy_neg_one_sphere_iff, not_or, not_and_or] at hnot
  let v' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := if 0 < v.1 0 then v else -v
  have hv'_proj : projWithMetric 2 v' = projWithMetric 2 v := by
    dsimp only [v']; split_ifs <;> simp [projWithMetric_neg]
  have hv'0_pos : 0 < v'.1 0 := by
    dsimp only [v']; split_ifs with hp; · exact hp
    change 0 < -(v.1 0); linarith [lt_of_le_of_ne (not_lt.1 hp) hnot.1]
  have hv'12 : v'.1 1 ≠ 0 ∨ v'.1 2 ≠ 0 := by
    dsimp only [v']; split_ifs; · exact hnot.2
    exact hnot.2.elim (fun h1 ↦ Or.inl (by change -(v.1 1) ≠ 0; exact neg_ne_zero.2 h1))
      (fun h2 ↦ Or.inr (by change -(v.1 2) ≠ 0; exact neg_ne_zero.2 h2))
  let z0 : EuclideanSpace ℝ (Fin 2) := !₂[v'.1 1, v'.1 2]
  have hz0_sq : ‖z0‖ ^ 2 = 1 - v'.1 0 ^ 2 := by
    have hv := norm_sq_three v'.1; rw [mem_sphere_zero_iff_norm.1 v'.2, one_pow] at hv
    rw [← norm_sq_two z0]; change v'.1 1 ^ 2 + v'.1 2 ^ 2 = 1 - v'.1 0 ^ 2; linarith
  have hz0_ball : z0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (sq_lt_sq₀ (norm_nonneg z0) zero_le_one).1 (by nlinarith)
  have hz0_ne : z0 ∉ ({(0 : EuclideanSpace ℝ (Fin 2))} : Set _) := fun h0 ↦ by
    rw [mem_singleton_iff] at h0
    exact hv'12.elim (fun h1 ↦ h1 (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0))
      (fun h2 ↦ h2 (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h0))
  have hsp : liftUpper ⟨z0, hz0_ball, hz0_ne⟩ = v' := by
    ext i; fin_cases i; exacts [by
      change Real.sqrt (1 - ‖z0‖ ^ 2) = v'.1 0
      rw [hz0_sq, sub_sub_cancel, Real.sqrt_sq hv'0_pos.le], rfl, rfl]
  refine ⟨⟨z0, hz0_ball, hz0_ne⟩, Subtype.ext ?_⟩
  change projWithMetric 2 (liftUpper ⟨z0, hz0_ball, hz0_ne⟩) = _; rw [hsp, hv'_proj]

/-- `TauCeti.WithMetric (roundMetric 2)` with the `ℤˣ`-action has no continuous section. -/
theorem rp2_withMetric_not_hasContinuousSection :
    ¬ HasContinuousSection ℤˣ (WithMetric (roundMetric 2)) := fun hsec ↦ by
  have _ := rp2_isIsometricRiemannianAction.continuousConstSMul
  have _ : ProperlyDiscontinuousSMul ℤˣ (WithMetric (roundMetric 2)) := ⟨fun _ _ ↦ Set.toFinite _⟩
  have _ := rp2_connectedSpace_freeLocus
  let c : ConnectedComponents (freeLocus ℤˣ (WithMetric (roundMetric 2))) :=
    ConnectedComponents.mk (Classical.arbitrary _)
  exact (by decide : (-1 : ℤˣ) ≠ 1)
    (eq_one_of_smul_connectedComponents_freeLocus_eq hsec (Subsingleton.elim ((-1 : ℤˣ) • c) c))

/-- `TauCeti.RealProjectiveSpace 2` with the `ℤˣ`-action has no continuous section. -/
theorem rp2_not_hasContinuousSection :
    ¬ HasContinuousSection ℤˣ (TauCeti.RealProjectiveSpace 2) := fun ⟨s, hs_cont, hs_sec⟩ ↦ by
  apply rp2_withMetric_not_hasContinuousSection
  let e := WithMetric.homeomorph (roundMetric 2)
  have he_smul (u : ℤˣ) (y : WithMetric (roundMetric 2)) : e (u • y) = u • e y := by
    change WithMetric.homeomorph _ (u • y) = u • WithMetric.homeomorph _ y
    rw [WithMetric.coe_homeomorph]; exact WithMetric.ofWithMetric_toWithMetric _ _
  refine ⟨fun q ↦ e.symm (s (Quotient.lift (fun y ↦ orbitProj ℤˣ (e y)) (fun a b hab ↦ by
    obtain ⟨u, rfl⟩ : ∃ u : ℤˣ, u • b = a := hab; exact Quotient.sound ⟨u, (he_smul u b).symm⟩)
    q)), e.symm.continuous.comp (hs_cont.comp ((continuous_quotient_mk'.comp
      e.continuous).quotient_lift _)), fun q ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, u • e y = s (orbitProj ℤˣ (e y)) := Quotient.exact (hs_sec _)
  exact Quotient.sound ⟨u, e.injective (by rw [he_smul, e.apply_symm_apply]; exact hu)⟩

end Example6RP2

end Papers.arxiv_2609_26452

end
