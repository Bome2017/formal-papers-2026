module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elia Saini, "On the Euler-Poincaré
   characteristic of parallel toric arrangements", arXiv:2606.24299 (v5),
   https://arxiv.org/abs/2606.24299. Original paper copyright (c) 2026 Elia Saini, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Papers.arxiv_2606_24299.DeRhamEuler
public import Papers.arxiv_2606_24299.Defs
public import Papers.arxiv_2606_24299.TorusCohomology
import PaperLib.Geometry.IndexTheory.BoxPoincare
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.LinearAlgebra.Exact

/-!
# De Rham Cohomology and Euler Characteristic of Punctured Planes and Single-Subtorus Complements

This module formalizes under standard Lean axioms the finite-dimensionality and Euler–Poincaré
characteristic of finitely punctured complex planes `ℂ \ F`, single-power complements
`{u : ℂˣ | u ^ d ≠ α}`, and single-subtorus complements `(ℂˣ)^n \ T_i` of a toric arrangement:

1. Open complex balls `Metric.ball p r` (`0 < r`) are diffeomorphic to `ℂ`, with finite-dimensional
   de Rham cohomology and `χ_dR = 1`; punctured open balls `Metric.ball p r \ {p}` deformation
   retract smoothly onto `Circle`, with finite-dimensional de Rham cohomology and `χ_dR = 0`.
2. By Mayer–Vietoris induction on `F : Finset ℂ`, every finitely punctured plane `ℂ \ F` has
   finite-dimensional de Rham cohomology in every degree and `χ_dR(ℂ \ F) = 1 - F.card`.
3. Every single-power complement `{u : ℂˣ | u ^ d ≠ α}` (`1 ≤ d`, `α : ℂˣ`) is diffeomorphic to
   `ℂ \ F` with `F.card = d + 1`, hence has finite-dimensional de Rham cohomology and `χ_dR = -d`.
4. Via coordinate-straightening (`exists_basisTorusDiffeomorph_torusChar_eq_pow`), every
   single-subtorus complement `A.subtorusComplementOpens i` (`1 ≤ n`) is diffeomorphic to a
   product `{u : ℂˣ | u ^ d ≠ α_i} × (ℂˣ)^(n - 1)`, hence has finite-dimensional de Rham
   cohomology in every degree (and Euler characteristic `0` when `2 ≤ n`).

## Main declarations

- `Papers.«arxiv-2606.24299».finsetComplOpens`
- `Papers.«arxiv-2606.24299».finiteDimensional_deRhamCohomology_finsetComplOpens`
- `Papers.«arxiv-2606.24299».deRhamEulerChar_finsetComplOpens`
- `Papers.«arxiv-2606.24299».powNeComplOpens`
- `Papers.«arxiv-2606.24299».finiteDimensional_deRhamCohomology_powNeComplOpens`
- `Papers.«arxiv-2606.24299».deRhamEulerChar_powNeComplOpens`
- `Papers.«arxiv-2606.24299».finiteDimensional_deRhamCohomology_subtorusComplementOpens`
- `Papers.«arxiv-2606.24299».finiteDimensional_deRhamCohomology_singletonComplement`
- `Papers.«arxiv-2606.24299».deRhamEulerChar_subtorusComplementOpens_of_two_le`

## Source correspondence

- `Parallel_Toric_Arrangements.tex`:
  single-subtorus complement manifolds `M(𝒜_i)` and finiteness of their de Rham cohomology in
  Section 2 (`\label{Section2}`, `\label{main}`, `arXiv:2606.24299v5`).
-/

public section
noncomputable section

open Set TopologicalSpace Metric Module
open scoped ContDiff Manifold

namespace Papers.arxiv_2606_24299

/-! ### 1. Open Balls and Punctured Open Balls in `ℂ` -/

section BallAndPuncturedBall

private def openBallOpens (p : ℂ) (r : ℝ) : Opens ℂ :=
  ⟨Metric.ball p r, Metric.isOpen_ball⟩

private def puncturedBallOpens (p : ℂ) (r : ℝ) : Opens ℂ :=
  ⟨Metric.ball p r \ {p}, Metric.isOpen_ball.sdiff isClosed_singleton⟩

private lemma mem_openBallOpens_iff {p z : ℂ} {r : ℝ} :
    z ∈ openBallOpens p r ↔ dist z p < r :=
  Metric.mem_ball

private lemma mem_puncturedBallOpens_iff {p z : ℂ} {r : ℝ} :
    z ∈ puncturedBallOpens p r ↔ dist z p < r ∧ z ≠ p := by
  simp [puncturedBallOpens]

private def openBallToUnitBall (p : ℂ) {r : ℝ} (hr : 0 < r) :
    openBallOpens p r ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ TauCeti.unitBallOpens ℂ where
  toFun z := ⟨r⁻¹ • ((z : ℂ) - p), by
    rw [TauCeti.mem_unitBallOpens, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      inv_mul_lt_iff₀ hr, mul_one]
    simpa [dist_eq_norm] using mem_openBallOpens_iff.1 z.2⟩
  invFun w := ⟨p + r • (w : ℂ), by
    rw [mem_openBallOpens_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    have hw : ‖(w : ℂ)‖ < 1 := TauCeti.mem_unitBallOpens.1 w.2
    nlinarith⟩
  left_inv z := Subtype.ext (by
    change p + r • (r⁻¹ • ((z : ℂ) - p)) = z
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel])
  right_inv w := Subtype.ext (by
    change r⁻¹ • ((p + r • (w : ℂ)) - p) = w
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul])
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    ((contMDiff_const : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun _ ↦ r⁻¹)).smul
      (contMDiff_subtype_val.sub contMDiff_const))
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    (contMDiff_const.add
      ((contMDiff_const : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun _ ↦ r)).smul contMDiff_subtype_val))

private def openBallDiffeomorph (p : ℂ) {r : ℝ} (hr : 0 < r) :
    openBallOpens p r ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
  (openBallToUnitBall p hr).trans (TauCeti.unitBallDiffeomorph ℂ)

private theorem finiteDimensional_deRhamCohomology_openBallOpens (p : ℂ) {r : ℝ} (hr : 0 < r)
    (k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) (openBallOpens p r) k) := by
  have e := TauCeti.deRhamCohomology.equivOfDiffeomorph (openBallDiffeomorph p hr) k
  cases k with
  | zero =>
    let _ : FiniteDimensional ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) ℂ 0) :=
      Module.finite_of_finrank_eq_succ (TauCeti.finrank_deRhamCohomology_zero 𝓘(ℝ, ℂ) ℂ)
    exact Module.Finite.equiv e
  | succ j =>
    let _ := TauCeti.subsingleton_deRhamCohomology_normedSpace ℂ j
    exact Module.Finite.equiv e

private theorem deRhamEulerChar_openBallOpens (p : ℂ) {r : ℝ} (hr : 0 < r) :
    TauCeti.deRhamEulerChar 𝓘(ℝ, ℂ) (openBallOpens p r) = 1 := by
  rw [TauCeti.deRhamEulerChar_eq_of_diffeomorph 𝓘(ℝ, ℂ) (openBallOpens p r)
    (openBallDiffeomorph p hr)]
  exact TauCeti.deRhamEulerChar_normedSpace ℂ

private def puncturedBallToCircle (p : ℂ) (r : ℝ) (z : puncturedBallOpens p r) : Circle :=
  ⟨‖(z : ℂ) - p‖⁻¹ • ((z : ℂ) - p),
    mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (sub_ne_zero.2 (mem_puncturedBallOpens_iff.1 z.2).2))⟩

private def circleToPuncturedBall (p : ℂ) {r : ℝ} (hr : 0 < r) (c : Circle) :
    puncturedBallOpens p r :=
  ⟨p + (r / 2) • (c : ℂ), by
    rw [mem_puncturedBallOpens_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), Circle.norm_coe, mul_one]
    refine ⟨by linarith, ?_⟩
    rw [ne_eq, add_eq_left]
    exact smul_ne_zero (by positivity) (Circle.coe_ne_zero c)⟩

private def puncturedBallHomotopy (p : ℂ) {r : ℝ} (hr : 0 < r)
    (q : puncturedBallOpens p r × Icc (0 : ℝ) 1) : puncturedBallOpens p r :=
  let z : ℂ := q.1
  let s : ℝ := q.2
  have hz_ne : z - p ≠ 0 := sub_ne_zero.2 (mem_puncturedBallOpens_iff.1 q.1.2).2
  have hnorm_pos : 0 < ‖z - p‖ := norm_pos_iff.2 hz_ne
  have hnorm_lt : ‖z - p‖ < r := by
    simpa [dist_eq_norm] using (mem_puncturedBallOpens_iff.1 q.1.2).1
  have hc_pos : 0 < (1 - s) * (r / 2) * ‖z - p‖⁻¹ + s := by
    rcases eq_or_lt_of_le q.2.2.1 with hs0 | hs_pos
    · rw [show s = 0 from hs0.symm, sub_zero, one_mul, add_zero]
      positivity
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (sub_nonneg.2 q.2.2.2) (by positivity)) (by positivity)) hs_pos
  ⟨p + ((1 - s) * (r / 2) * ‖z - p‖⁻¹ + s) • (z - p), by
    rw [mem_puncturedBallOpens_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hc_pos.le, add_mul, mul_assoc, mul_assoc,
      inv_mul_cancel₀ hnorm_pos.ne', mul_one]
    refine ⟨?_, ?_⟩
    · have h1 : (1 - s) * (r / 2) < (1 - s) * r ∨ s = 1 := by
        rcases eq_or_lt_of_le q.2.2.2 with hs1 | hs_lt
        · exact Or.inr hs1
        · exact Or.inl (mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 hs_lt))
      rcases h1 with h1 | hs1
      · have h2 : s * ‖z - p‖ ≤ s * r := mul_le_mul_of_nonneg_left hnorm_lt.le q.2.2.1
        linarith
      · rw [hs1]
        simpa using hnorm_lt
    · rw [ne_eq, add_eq_left]
      exact smul_ne_zero hc_pos.ne' hz_ne⟩

private theorem contMDiff_puncturedBallToCircle (p : ℂ) (r : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ (puncturedBallToCircle p r) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  refine ContMDiff.codRestrict_sphere (fun z ↦ ?_) _
  have hz_ne : (z : ℂ) - p ≠ 0 := sub_ne_zero.2 (mem_puncturedBallOpens_iff.1 z.2).2
  have hsub : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : puncturedBallOpens p r ↦ (w : ℂ) - p) :=
    contMDiff_subtype_val.sub contMDiff_const
  have hnorm : ContDiffAt ℝ ∞ (fun u : ℂ ↦ ‖u‖⁻¹ • u) ((z : ℂ) - p) :=
    ((contDiffAt_norm ℝ hz_ne).inv (norm_ne_zero_iff.2 hz_ne)).smul contDiffAt_id
  exact hnorm.contMDiffAt.comp z hsub.contMDiffAt

private theorem contMDiff_circleToPuncturedBall (p : ℂ) {r : ℝ} (hr : 0 < r) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (circleToPuncturedBall p hr) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_const.add
    ((contMDiff_const : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun _ ↦ r / 2)).smul contMDiff_coe_sphere)

private theorem contMDiff_puncturedBallHomotopy (p : ℂ) {r : ℝ} (hr : 0 < r) :
    ContMDiff (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ (puncturedBallHomotopy p hr) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
  have hz : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : puncturedBallOpens p r × Icc (0 : ℝ) 1 ↦ (q.1 : ℂ) - p) :=
    (contMDiff_subtype_val.comp contMDiff_fst).sub contMDiff_const
  have hs : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun q : puncturedBallOpens p r × Icc (0 : ℝ) 1 ↦ (q.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have hinv : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun q : puncturedBallOpens p r × Icc (0 : ℝ) 1 ↦ ‖(q.1 : ℂ) - p‖⁻¹) := fun q ↦ by
    have hne : (q.1 : ℂ) - p ≠ 0 := sub_ne_zero.2 (mem_puncturedBallOpens_iff.1 q.1.2).2
    exact ((contDiffAt_norm ℝ hne).contMDiffAt.comp q hz.contMDiffAt).inv₀
      (norm_ne_zero_iff.2 hne)
  exact contMDiff_const.add
    (((((contMDiff_const.sub hs).mul contMDiff_const).mul hinv).add hs).smul hz)

private def equivPuncturedBallCircle (p : ℂ) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    TauCeti.deRhamCohomology (𝓡 1) Circle k ≃ₗ[ℝ]
      TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) (puncturedBallOpens p r) k :=
  TauCeti.deRhamCohomology.equivOfHomotopy (contMDiff_puncturedBallToCircle p r)
    (contMDiff_circleToPuncturedBall p hr) (contMDiff_puncturedBallHomotopy p hr)
    (fun z ↦ Subtype.ext <| by
      simp [puncturedBallHomotopy, circleToPuncturedBall, puncturedBallToCircle, mul_assoc])
    (fun z ↦ Subtype.ext <| by simp [puncturedBallHomotopy])
    contMDiff_fst
    (fun c ↦ Subtype.ext <| by
      have hr2 : 0 < r / 2 := by positivity
      dsimp only [puncturedBallToCircle, circleToPuncturedBall]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr2.le, Circle.norm_coe, mul_one,
        smul_smul, inv_mul_cancel₀ hr2.ne', one_smul])
    (fun _ ↦ rfl) k

private def circleEquivCircleTorusOne : Circle ≃ₘ⟮𝓡 1, circleTorusModel 1⟯ CircleTorus 1 where
  toFun c _ := c
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by rw [Subsingleton.elim i 0]
  contMDiff_toFun := contMDiff_pi_iff.2 fun _ ↦ contMDiff_id
  contMDiff_invFun := contMDiff_apply

private theorem finiteDimensional_deRhamCohomology_puncturedBallOpens (p : ℂ) {r : ℝ} (hr : 0 < r)
    (k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) (puncturedBallOpens p r) k) := by
  let _ := finiteDimensional_deRhamCohomology_circleTorus 1 k
  have e1 : TauCeti.deRhamCohomology (circleTorusModel 1) (CircleTorus 1) k ≃ₗ[ℝ]
      TauCeti.deRhamCohomology (𝓡 1) Circle k :=
    TauCeti.deRhamCohomology.equivOfDiffeomorph circleEquivCircleTorusOne k
  exact Module.Finite.equiv (e1.trans (equivPuncturedBallCircle p hr k))

private theorem deRhamEulerChar_puncturedBallOpens (p : ℂ) {r : ℝ} (hr : 0 < r) :
    TauCeti.deRhamEulerChar 𝓘(ℝ, ℂ) (puncturedBallOpens p r) = 0 := by
  have hc : TauCeti.deRhamEulerChar (circleTorusModel 1) (CircleTorus 1) =
      TauCeti.deRhamEulerChar (𝓡 1) Circle :=
    (TauCeti.deRhamEulerChar_eq_of_diffeomorph (𝓡 1) Circle circleEquivCircleTorusOne).symm
  have hp : TauCeti.deRhamEulerChar 𝓘(ℝ, ℂ) (puncturedBallOpens p r) =
      TauCeti.deRhamEulerChar (𝓡 1) Circle :=
    deRhamEulerChar_eq_of_homotopy (contMDiff_puncturedBallToCircle p r)
      (contMDiff_circleToPuncturedBall p hr) (contMDiff_puncturedBallHomotopy p hr)
      (fun z ↦ Subtype.ext <| by
        simp [puncturedBallHomotopy, circleToPuncturedBall, puncturedBallToCircle, mul_assoc])
      (fun z ↦ Subtype.ext <| by simp [puncturedBallHomotopy])
      contMDiff_fst
      (fun c ↦ Subtype.ext <| by
        have hr2 : 0 < r / 2 := by positivity
        dsimp only [puncturedBallToCircle, circleToPuncturedBall]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr2.le, Circle.norm_coe, mul_one,
          smul_smul, inv_mul_cancel₀ hr2.ne', one_smul])
      (fun _ ↦ rfl)
  rw [hp, ← hc]
  exact deRhamEulerChar_circleTorus_eq_zero (n := 1) le_rfl

end BallAndPuncturedBall

/-! ### 2. Finitely Punctured Complex Planes `ℂ \ F` -/

section FinitelyPuncturedPlane

/-- The open subset `ℂ \ F` of the complex plane obtained by removing `F : Finset ℂ`. -/
def finsetComplOpens (F : Finset ℂ) : Opens ℂ :=
  ⟨(F : Set ℂ)ᶜ, F.finite_toSet.isClosed.isOpen_compl⟩

/-- Unfolding formula for `finsetComplOpens`. -/
theorem finsetComplOpens_def (F : Finset ℂ) :
    finsetComplOpens F = ⟨(F : Set ℂ)ᶜ, F.finite_toSet.isClosed.isOpen_compl⟩ := by
  rfl

/-- Membership in `finsetComplOpens F` means not lying in `F`. -/
@[simp]
theorem mem_finsetComplOpens_iff (F : Finset ℂ) (z : ℂ) :
    z ∈ finsetComplOpens F ↔ z ∉ F := by
  rfl

private theorem finsetComplOpens_empty_eq_top : finsetComplOpens ∅ = ⊤ := by
  apply Opens.ext
  ext z
  simp

private theorem finsetComplOpens_insert_sup_openBall {F : Finset ℂ} {p : ℂ} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball p r ⊆ finsetComplOpens F) :
    finsetComplOpens (insert p F) ⊔ openBallOpens p r = finsetComplOpens F := by
  apply Opens.ext
  ext z
  simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, mem_finsetComplOpens_iff,
    Finset.mem_insert, not_or, mem_openBallOpens_iff]
  refine ⟨?_, fun hzF ↦ ?_⟩
  · rintro (⟨_, hzF⟩ | hzb)
    · exact hzF
    · exact hball (Metric.mem_ball.2 hzb)
  · by_cases hzp : z = p
    · right
      subst hzp
      simpa [dist_self] using hr
    · exact Or.inl ⟨hzp, hzF⟩

private theorem finsetComplOpens_insert_inf_openBall {F : Finset ℂ} {p : ℂ} {r : ℝ}
    (hball : Metric.ball p r ⊆ finsetComplOpens F) :
    finsetComplOpens (insert p F) ⊓ openBallOpens p r = puncturedBallOpens p r := by
  apply Opens.ext
  ext z
  simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, mem_finsetComplOpens_iff,
    Finset.mem_insert, not_or, mem_openBallOpens_iff, mem_puncturedBallOpens_iff]
  refine ⟨fun ⟨⟨hzp, _⟩, hzb⟩ ↦ ⟨hzb, hzp⟩, fun ⟨hzb, hzp⟩ ↦ ?_⟩
  exact ⟨⟨hzp, hball (Metric.mem_ball.2 hzb)⟩, hzb⟩

private lemma finiteDimensional_deRhamCohomology_of_opens_eq {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {U V : Opens M} (h : U = V)
    (k : ℕ) [FiniteDimensional ℝ (TauCeti.deRhamCohomology I V k)] :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology I U k) := by
  subst h
  infer_instance

private lemma deRhamEulerChar_of_opens_eq {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {U V : Opens M} (h : U = V) :
    TauCeti.deRhamEulerChar I U = TauCeti.deRhamEulerChar I V := by
  subst h
  rfl

/-- Every finitely punctured complex plane `ℂ \ F` has finite-dimensional de Rham cohomology in
every degree. -/
theorem finiteDimensional_deRhamCohomology_finsetComplOpens (F : Finset ℂ) (k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) (finsetComplOpens F) k) := by
  classical
  induction F using Finset.induction_on generalizing k with
  | empty =>
    have e := TauCeti.deRhamCohomology.equivOfDiffeomorph
      (Diffeomorph.ofTop (I := 𝓘(ℝ, ℂ)) (finsetComplOpens ∅) finsetComplOpens_empty_eq_top) k
    cases k with
    | zero =>
      let _ : FiniteDimensional ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) ℂ 0) :=
        Module.finite_of_finrank_eq_succ (TauCeti.finrank_deRhamCohomology_zero 𝓘(ℝ, ℂ) ℂ)
      exact Module.Finite.equiv e
    | succ j =>
      let _ := TauCeti.subsingleton_deRhamCohomology_normedSpace ℂ j
      exact Module.Finite.equiv e
  | @insert p F hp ih =>
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (finsetComplOpens F).isOpen p
      ((mem_finsetComplOpens_iff F p).2 hp)
    let U := finsetComplOpens (insert p F)
    let V := openBallOpens p r
    have hsup : U ⊔ V = finsetComplOpens F := finsetComplOpens_insert_sup_openBall hr hball
    have hinf : U ⊓ V = puncturedBallOpens p r := finsetComplOpens_insert_inf_openBall hball
    have hfinSup : FiniteDimensional ℝ
        (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) (U ⊔ V : Opens ℂ) k) := by
      let _ := ih k
      exact finiteDimensional_deRhamCohomology_of_opens_eq hsup k
    have hfinInf : FiniteDimensional ℝ
        (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) (U ⊓ V : Opens ℂ) k) := by
      let _ := finiteDimensional_deRhamCohomology_puncturedBallOpens p hr k
      exact finiteDimensional_deRhamCohomology_of_opens_eq hinf k
    have hex := (TauCeti.exact_mayerVietoris_cohomology (I := 𝓘(ℝ, ℂ)) U V k).2.1
    let _ := hfinSup
    let _ := hfinInf
    have hprod : FiniteDimensional ℝ
        (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) U k × TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) V k) :=
      TauCeti.finiteDimensional_of_exact hex
    exact FiniteDimensional.of_injective
      (LinearMap.inl ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) U k)
        (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) V k))
      LinearMap.inl_injective

/-- The de Rham Euler–Poincaré characteristic of `ℂ \ F` equals `1 - F.card`. -/
theorem deRhamEulerChar_finsetComplOpens (F : Finset ℂ) :
    TauCeti.deRhamEulerChar 𝓘(ℝ, ℂ) (finsetComplOpens F) = 1 - (F.card : ℤ) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [TauCeti.deRhamEulerChar_eq_of_diffeomorph 𝓘(ℝ, ℂ) (finsetComplOpens ∅)
      (Diffeomorph.ofTop (I := 𝓘(ℝ, ℂ)) (finsetComplOpens ∅) finsetComplOpens_empty_eq_top),
      TauCeti.deRhamEulerChar_normedSpace, Finset.card_empty, Nat.cast_zero, sub_zero]
  | @insert p F hp ih =>
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (finsetComplOpens F).isOpen p
      ((mem_finsetComplOpens_iff F p).2 hp)
    let U := finsetComplOpens (insert p F)
    let V := openBallOpens p r
    have hsup : U ⊔ V = finsetComplOpens F := finsetComplOpens_insert_sup_openBall hr hball
    have hinf : U ⊓ V = puncturedBallOpens p r := finsetComplOpens_insert_inf_openBall hball
    have hU : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) U k) :=
      finiteDimensional_deRhamCohomology_finsetComplOpens (insert p F)
    have hV : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) V k) :=
      finiteDimensional_deRhamCohomology_openBallOpens p hr
    have hUV : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) (U ⊓ V : Opens ℂ) k) :=
      fun k ↦ by
        let _ := finiteDimensional_deRhamCohomology_puncturedBallOpens p hr k
        exact finiteDimensional_deRhamCohomology_of_opens_eq hinf k
    have hmv := deRhamEulerChar_sup_add_inf (I := 𝓘(ℝ, ℂ)) U V hU hV hUV
    have hχsup : TauCeti.deRhamEulerChar 𝓘(ℝ, ℂ) (U ⊔ V : Opens ℂ) = 1 - (F.card : ℤ) := by
      rw [deRhamEulerChar_of_opens_eq hsup, ih]
    have hχinf : TauCeti.deRhamEulerChar 𝓘(ℝ, ℂ) (U ⊓ V : Opens ℂ) = 0 := by
      rw [deRhamEulerChar_of_opens_eq hinf, deRhamEulerChar_puncturedBallOpens p hr]
    have hχV : TauCeti.deRhamEulerChar 𝓘(ℝ, ℂ) V = 1 := deRhamEulerChar_openBallOpens p hr
    rw [hχsup, hχinf, hχV] at hmv
    rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    linarith

end FinitelyPuncturedPlane

/-! ### 3. Single-Power Complements in `ℂˣ` -/

section PowerComplement

/-- The open subset `{u : ℂˣ | u ^ d ≠ α}` of `ℂˣ`. -/
def powNeComplOpens (d : ℕ) (α : ℂˣ) : Opens ℂˣ :=
  ⟨{u : ℂˣ | u ^ d ≠ α},
    (isClosed_eq (continuous_pow d) continuous_const).isOpen_compl⟩

/-- Unfolding formula for `powNeComplOpens`. -/
theorem powNeComplOpens_def (d : ℕ) (α : ℂˣ) :
    powNeComplOpens d α =
      ⟨{u : ℂˣ | u ^ d ≠ α}, (isClosed_eq (continuous_pow d) continuous_const).isOpen_compl⟩ := by
  rfl

/-- Membership in `powNeComplOpens d α` means `u ^ d ≠ α`. -/
@[simp]
theorem mem_powNeComplOpens_iff (d : ℕ) (α u : ℂˣ) :
    u ∈ powNeComplOpens d α ↔ u ^ d ≠ α := by
  rfl

private def rootOfUnityShift (d : ℕ) (α : ℂˣ) (j : Fin d) : ℂ :=
  Complex.exp ((Complex.log (α : ℂ) + 2 * Real.pi * Complex.I * (j : ℂ)) / (d : ℂ))

private theorem injective_rootOfUnityShift {d : ℕ} (hd : 1 ≤ d) (α : ℂˣ) :
    Function.Injective (rootOfUnityShift d α) := by
  intro j₁ j₂ h
  have hdℂ : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rootOfUnityShift, rootOfUnityShift, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hmul := congrArg (· * (d : ℂ)) hk
  have h1 : (Complex.log (α : ℂ) + 2 * Real.pi * Complex.I * (j₁ : ℂ)) / (d : ℂ) * (d : ℂ) =
      Complex.log (α : ℂ) + 2 * Real.pi * Complex.I * (j₁ : ℂ) := div_mul_cancel₀ _ hdℂ
  have h2 : ((Complex.log (α : ℂ) + 2 * Real.pi * Complex.I * (j₂ : ℂ)) / (d : ℂ) +
      k * (2 * Real.pi * Complex.I)) * (d : ℂ) =
      Complex.log (α : ℂ) + 2 * Real.pi * Complex.I * (j₂ : ℂ) +
        (k : ℂ) * (d : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [add_mul, div_mul_cancel₀ _ hdℂ]
    ring
  rw [h1, h2] at hmul
  have hdiff : ((((j₁ : ℤ) - (j₂ : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
      ((k * (d : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    linear_combination hmul
  have h2πi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hint : (j₁ : ℤ) - (j₂ : ℤ) = k * (d : ℤ) :=
    Int.cast_injective (mul_right_cancel₀ h2πi hdiff)
  have hj1 : (0 : ℤ) ≤ j₁ ∧ (j₁ : ℤ) < d := ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 j₁.isLt⟩
  have hj2 : (0 : ℤ) ≤ j₂ ∧ (j₂ : ℤ) < d := ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 j₂.isLt⟩
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
    · have : k * (d : ℤ) ≤ -1 * (d : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · have : 1 * (d : ℤ) ≤ k * (d : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  rw [hk0, zero_mul, sub_eq_zero] at hint
  exact Fin.ext (Int.ofNat.inj hint)

private def powRootsFinset (d : ℕ) (α : ℂˣ) : Finset ℂ :=
  Finset.univ.image (rootOfUnityShift d α)

private lemma card_powRootsFinset {d : ℕ} (hd : 1 ≤ d) (α : ℂˣ) :
    (powRootsFinset d α).card = d := by
  rw [powRootsFinset, Finset.card_image_of_injective _ (injective_rootOfUnityShift hd α),
    Finset.card_fin]

private lemma zero_notMem_powRootsFinset (d : ℕ) (α : ℂˣ) :
    (0 : ℂ) ∉ powRootsFinset d α := by
  simp [powRootsFinset, rootOfUnityShift, Complex.exp_ne_zero]

private lemma pow_eq_iff_mem_powRootsFinset {d : ℕ} (hd : 1 ≤ d) (α : ℂˣ) (z : ℂ) :
    z ^ d = (α : ℂ) ↔ z ∈ powRootsFinset d α := by
  have hdℂ : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, zero_pow (by omega)] at hz
      exact α.ne_zero hz.symm
    have hexp : Complex.exp ((d : ℂ) * Complex.log z) = Complex.exp (Complex.log (α : ℂ)) := by
      rw [Complex.exp_nat_mul, Complex.exp_log hz_ne, Complex.exp_log α.ne_zero, hz]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hdpos : (0 : ℤ) < d := Int.natCast_pos.mpr hd
    set q : ℤ := k / d
    set r : ℤ := k % d
    have hr0 : 0 ≤ r := Int.emod_nonneg k hdpos.ne'
    have hrd : r < d := Int.emod_lt_of_pos k hdpos
    have hkqr : k = (d : ℤ) * q + r := (Int.mul_ediv_add_emod k d).symm
    let j : Fin d := ⟨r.toNat, by omega⟩
    have hjr : (j : ℤ) = r := Int.toNat_of_nonneg hr0
    refine Finset.mem_image.2 ⟨j, Finset.mem_univ j, ?_⟩
    rw [rootOfUnityShift]
    have hlog : Complex.log z =
        (Complex.log (α : ℂ) + 2 * Real.pi * Complex.I * (j : ℂ)) / (d : ℂ) +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
      apply mul_left_cancel₀ hdℂ
      calc
        (d : ℂ) * Complex.log z = Complex.log (α : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = Complex.log (α : ℂ) + (((d : ℤ) * q + (j : ℤ) : ℤ) : ℂ) *
              (2 * Real.pi * Complex.I) := by rw [← hjr] at hkqr; rw [hkqr]
        _ = (d : ℂ) * ((Complex.log (α : ℂ) + 2 * Real.pi * Complex.I * (j : ℂ)) / (d : ℂ) +
              (q : ℂ) * (2 * Real.pi * Complex.I)) := by
            push_cast
            rw [mul_add, mul_div_cancel₀ _ hdℂ]
            ring
    rw [← Complex.exp_log hz_ne, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-q, ?_⟩
    push_cast
    linear_combination -hlog
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hz
    rw [rootOfUnityShift, ← Complex.exp_nat_mul]
    have harg : (d : ℂ) * ((Complex.log (α : ℂ) + 2 * Real.pi * Complex.I * (j : ℂ)) / (d : ℂ)) =
        Complex.log (α : ℂ) + (j : ℕ) * (2 * Real.pi * Complex.I) := by
      rw [mul_div_cancel₀ _ hdℂ]
      ring
    rw [harg, Complex.exp_add, Complex.exp_log α.ne_zero, Complex.exp_nat_mul_two_pi_mul_I,
      mul_one]

private def powNeComplDiffeomorph {d : ℕ} (hd : 1 ≤ d) (α : ℂˣ) :
    powNeComplOpens d α ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
      finsetComplOpens (insert 0 (powRootsFinset d α)) where
  toFun u := ⟨(u.1 : ℂ), by
    rw [mem_finsetComplOpens_iff, Finset.mem_insert, not_or]
    refine ⟨u.1.ne_zero, fun hmem ↦ u.2 ?_⟩
    exact Units.ext (by simpa using (pow_eq_iff_mem_powRootsFinset hd α (u.1 : ℂ)).2 hmem)⟩
  invFun z :=
    have hz0 : (z : ℂ) ≠ 0 := fun h ↦ z.2 (by simp [h])
    have hzd : (z : ℂ) ^ d ≠ (α : ℂ) := fun h ↦
      z.2 (Finset.mem_insert_of_mem ((pow_eq_iff_mem_powRootsFinset hd α (z : ℂ)).1 h))
    ⟨Units.mk0 (z : ℂ) hz0, fun hu ↦ hzd (by simpa using congrArg Units.val hu)⟩
  left_inv u := Subtype.ext (Units.ext rfl)
  right_inv z := Subtype.ext rfl
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    (Units.contMDiff_val.comp contMDiff_subtype_val)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp <|
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val contMDiff_subtype_val

/-- Every single-power complement `{u : ℂˣ | u ^ d ≠ α}` (`1 ≤ d`) has finite-dimensional de Rham
cohomology in every degree. -/
theorem finiteDimensional_deRhamCohomology_powNeComplOpens {d : ℕ} (hd : 1 ≤ d) (α : ℂˣ)
    (k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, ℂ) (powNeComplOpens d α) k) := by
  let _ := finiteDimensional_deRhamCohomology_finsetComplOpens (insert 0 (powRootsFinset d α)) k
  exact Module.Finite.equiv
    (TauCeti.deRhamCohomology.equivOfDiffeomorph (powNeComplDiffeomorph hd α) k)

/-- The de Rham Euler–Poincaré characteristic of `{u : ℂˣ | u ^ d ≠ α}` (`1 ≤ d`) equals `-d`. -/
theorem deRhamEulerChar_powNeComplOpens {d : ℕ} (hd : 1 ≤ d) (α : ℂˣ) :
    TauCeti.deRhamEulerChar 𝓘(ℝ, ℂ) (powNeComplOpens d α) = -(d : ℤ) := by
  rw [TauCeti.deRhamEulerChar_eq_of_diffeomorph 𝓘(ℝ, ℂ) (powNeComplOpens d α)
    (powNeComplDiffeomorph hd α), deRhamEulerChar_finsetComplOpens,
    Finset.card_insert_of_notMem (zero_notMem_powRootsFinset d α), card_powRootsFinset hd α]
  push_cast
  ring

end PowerComplement

/-! ### 4. Single-Subtorus Complements in `(ℂˣ)^n` -/

section SubtorusComplement

private def prodRightComplexTorusSuccDiffeomorph {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] (m : ℕ) :
    (M × ComplexTorus (m + 1)) ≃ₘ⟮I.prod (torusModel (m + 1)),
        𝓘(ℝ, ℂ).prod (I.prod (torusModel m))⟯
      (ℂˣ × (M × ComplexTorus m)) where
  toFun p := (p.2 0, (p.1, fun j : Fin m ↦ p.2 j.succ))
  invFun q := (q.2.1, Fin.cons q.1 q.2.2)
  left_inv p := Prod.ext rfl (Fin.cons_self_tail p.2)
  right_inv q := Prod.ext rfl (Prod.ext rfl (funext fun j ↦ by simp))
  contMDiff_toFun :=
    (contMDiff_apply.comp contMDiff_snd).prodMk
      (contMDiff_fst.prodMk ((contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply).comp contMDiff_snd))
  contMDiff_invFun :=
    (contMDiff_fst.comp contMDiff_snd).prodMk
      (contMDiff_pi_iff.2 (Fin.cases contMDiff_fst fun _ ↦
        contMDiff_apply.comp (contMDiff_snd.comp contMDiff_snd)))

private theorem finiteDimensional_deRhamCohomology_prod_complexTorus {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (hM : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I M k)) (m k : ℕ) :
    FiniteDimensional ℝ
      (TauCeti.deRhamCohomology (I.prod (torusModel m)) (M × ComplexTorus m) k) := by
  induction m generalizing k with
  | zero =>
    let e0 : (M × ComplexTorus 0) ≃ₘ⟮I.prod (torusModel 0), I⟯ M :=
      { toFun := Prod.fst
        invFun := fun x ↦ (x, Fin.elim0)
        left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ ↦ rfl
        contMDiff_toFun := contMDiff_fst
        contMDiff_invFun := contMDiff_id.prodMk (contMDiff_pi_iff.2 fun i ↦ Fin.elim0 i) }
    let _ := hM k
    exact Module.Finite.equiv (TauCeti.deRhamCohomology.equivOfDiffeomorph e0 k)
  | succ m ih =>
    let _ : SigmaCompactSpace (ComplexTorus m) := sigmaCompactSpace_complexTorus m
    let _ := finiteDimensional_deRhamCohomology_unitsComplex_prod ih k
    exact Module.Finite.equiv (TauCeti.deRhamCohomology.equivOfDiffeomorph
      (prodRightComplexTorusSuccDiffeomorph I m) k)

private theorem deRhamEulerChar_prod_complexTorus_eq_zero {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (hM : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I M k)) {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.deRhamEulerChar (I.prod (torusModel m)) (M × ComplexTorus m) = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  let _ : SigmaCompactSpace (ComplexTorus m') := sigmaCompactSpace_complexTorus m'
  rw [TauCeti.deRhamEulerChar_eq_of_diffeomorph (I.prod (torusModel (m' + 1)))
    (M × ComplexTorus (m' + 1)) (prodRightComplexTorusSuccDiffeomorph I m')]
  exact deRhamEulerChar_unitsComplex_prod_eq_zero
    (finiteDimensional_deRhamCohomology_prod_complexTorus hM m')

private def powNeComplProdDiffeomorph {m' d : ℕ}
    (Φ : ComplexTorus (m' + 1) ≃ₘ⟮torusModel (m' + 1), torusModel (m' + 1)⟯ ComplexTorus (m' + 1))
    (α : ℂˣ) {U : Opens (ComplexTorus (m' + 1))}
    (hU : ∀ w : ComplexTorus (m' + 1), Φ w ∈ U ↔ w 0 ^ d ≠ α) :
    (powNeComplOpens d α × ComplexTorus m') ≃ₘ⟮𝓘(ℝ, ℂ).prod (torusModel m'),
        torusModel (m' + 1)⟯ U where
  toFun p := ⟨Φ (Fin.cons p.1.1 p.2), (hU _).2 (by rw [Fin.cons_zero]; exact p.1.2)⟩
  invFun z :=
    let w := Φ.symm z.1
    (⟨w 0, (hU w).1 (by simp [w])⟩, fun j : Fin m' ↦ w j.succ)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (funext fun j ↦ ?_)
    · simp [Φ.symm_apply_apply]
    · simp [Φ.symm_apply_apply]
  right_inv z := Subtype.ext <| by
    dsimp
    have ht : Fin.cons (Φ.symm z.1 0) (fun j : Fin m' ↦ Φ.symm z.1 j.succ) = Φ.symm z.1 :=
      Fin.cons_self_tail (Φ.symm z.1)
    rw [ht, Φ.apply_symm_apply]
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp <|
    Φ.contMDiff.comp (contMDiff_pi_iff.2 (Fin.cases (contMDiff_subtype_val.comp contMDiff_fst)
      fun _ ↦ contMDiff_apply.comp contMDiff_snd))
  contMDiff_invFun :=
    have hw : ContMDiff (torusModel (m' + 1)) (torusModel (m' + 1)) ∞
        (fun z : U ↦ Φ.symm z.1) :=
      Φ.symm.contMDiff.comp contMDiff_subtype_val
    ((TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_apply.comp hw)).prodMk
      (contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply.comp hw)

private lemma sigmaCompactSpace_powNeComplOpens (d : ℕ) (α : ℂˣ) :
    SigmaCompactSpace (powNeComplOpens d α) := by
  have : SecondCountableTopology ℂˣ :=
    Units.isOpenEmbedding_val.isInducing.secondCountableTopology
  have : LocallyCompactSpace ℂˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  have : LocallyCompactSpace (powNeComplOpens d α) :=
    (powNeComplOpens d α).isOpen.locallyCompactSpace
  exact inferInstance

/-- Every single-subtorus complement `A.subtorusComplementOpens i` in `(ℂˣ)^n` (`1 ≤ n`) has
finite-dimensional de Rham cohomology in every degree. -/
theorem finiteDimensional_deRhamCohomology_subtorusComplementOpens {m n : ℕ} (hn : 1 ≤ n)
    (A : ToricArrangement m n) (i : Fin m) (k : ℕ) :
    FiniteDimensional ℝ
      (TauCeti.deRhamCohomology (torusModel n) (A.subtorusComplementOpens i) k) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨_, d, Φ, hd, hΦ⟩ := exists_basisTorusDiffeomorph_torusChar_eq_pow (A.row_ne_zero i)
  let _ : SigmaCompactSpace (powNeComplOpens d (A.rhs i)) :=
    sigmaCompactSpace_powNeComplOpens d (A.rhs i)
  have hU : ∀ w : ComplexTorus (m' + 1),
      Φ w ∈ A.subtorusComplementOpens i ↔ w 0 ^ d ≠ A.rhs i := fun w ↦ by
    simp [ToricArrangement.mem_subtorusComplementOpens_iff, ToricArrangement.mem_subtorus_iff,
      hΦ w]
  let e := powNeComplProdDiffeomorph Φ (A.rhs i) hU
  let _ := finiteDimensional_deRhamCohomology_prod_complexTorus
    (finiteDimensional_deRhamCohomology_powNeComplOpens hd (A.rhs i)) m' k
  exact Module.Finite.equiv (TauCeti.deRhamCohomology.equivOfDiffeomorph e k).symm

/-- Every single-subtorus arrangement complement `(A.singletonArrangement i).complementOpens`
(`1 ≤ n`) has finite-dimensional de Rham cohomology in every degree. -/
theorem finiteDimensional_deRhamCohomology_singletonComplement {m n : ℕ} (hn : 1 ≤ n)
    (A : ToricArrangement m n) (i : Fin m) (k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology (torusModel n)
      (A.singletonArrangement i).complementOpens k) := by
  rw [A.complementOpens_singletonArrangement i]
  exact finiteDimensional_deRhamCohomology_subtorusComplementOpens hn A i k

/-- In dimension `2 ≤ n`, the de Rham Euler characteristic of every single-subtorus complement
vanishes. -/
theorem deRhamEulerChar_subtorusComplementOpens_of_two_le {m n : ℕ} (hn : 2 ≤ n)
    (A : ToricArrangement m n) (i : Fin m) :
    TauCeti.deRhamEulerChar (torusModel n) (A.subtorusComplementOpens i) = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm' : 1 ≤ m' := by omega
  obtain ⟨_, d, Φ, hd, hΦ⟩ := exists_basisTorusDiffeomorph_torusChar_eq_pow (A.row_ne_zero i)
  let _ : SigmaCompactSpace (powNeComplOpens d (A.rhs i)) :=
    sigmaCompactSpace_powNeComplOpens d (A.rhs i)
  have hU : ∀ w : ComplexTorus (m' + 1),
      Φ w ∈ A.subtorusComplementOpens i ↔ w 0 ^ d ≠ A.rhs i := fun w ↦ by
    simp [ToricArrangement.mem_subtorusComplementOpens_iff, ToricArrangement.mem_subtorus_iff,
      hΦ w]
  let e := powNeComplProdDiffeomorph Φ (A.rhs i) hU
  rw [← TauCeti.deRhamEulerChar_eq_of_diffeomorph (𝓘(ℝ, ℂ).prod (torusModel m'))
    (powNeComplOpens d (A.rhs i) × ComplexTorus m') e]
  exact deRhamEulerChar_prod_complexTorus_eq_zero
    (finiteDimensional_deRhamCohomology_powNeComplOpens hd (A.rhs i)) hm'

end SubtorusComplement

end Papers.arxiv_2606_24299
