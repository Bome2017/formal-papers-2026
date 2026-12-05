module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2601_15827.AffineReversibility
public import Papers.arxiv_2601_15827.LinearReversibility
public import Papers.arxiv_2601_15827.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_15827.ToralCovering

/-!
# Classification of Reversible Affine Toral Automorphisms

This module formalizes Subsection 6.1 of *Reversibility and symmetry of affine toral
automorphisms* (`arXiv:2601.15827v2`) in Lean with standard Lean axioms, building on the Section 5
conjugacy-fiber dichotomy in `LinearConjFibers` and the base Section 6 equivalences in
`AffineReversibility`:

- Classification by linear type (`affTorus_rev_classification_elliptic_parabolic`,
  `affTorus_rev_classification_strong`, `pgl2Z_isRealElem_iff_gl2Z_of_isDetOneHyperbolic`,
  `affTorus_isRealElem_iff_of_isDetOneHyperbolic`,
  `affTorus_isRealElem_iff_of_det_neg_one`, `affTorus_isStronglyRealElem_iff_of_det_neg_one`,
  `affTorus_isStronglyRealElem_iff_of_isDetOneHyperbolic`).
- Image equality for `A - I` and `A + I` under both `IsDetOneHyperbolic` and `IsPaperHyperbolic`
  (`range_matAct_sub_one_eq_add_one_of_isDetOneHyperbolic`,
  `range_mulVecLin_sub_one_eq_add_one_of_isDetOneHyperbolic`,
  `affTorus_isRealElem_add_one_iff_of_isDetOneHyperbolic`,
  `range_matAct_sub_one_eq_add_one_of_isPaperHyperbolic`,
  `range_mulVecLin_sub_one_eq_add_one_of_isPaperHyperbolic`,
  `affTorus_isRealElem_add_one_iff_of_isPaperHyperbolic`).
- Non-vacuity witnesses (`affTorus_classification_nonvacuous_witnesses`).

## Main definitions

None; all declarations operate on `AffTorus`, `PGL2Z`, `IsElliptic`, `IsParabolic`,
`IsHyperbolic`, `IsDetOneHyperbolic`, and `IsPaperHyperbolic` from `Preliminaries` and
`LinearReversibility`.

## Main results

* `Papers.arxiv_2601_15827.affTorus_rev_classification_elliptic_parabolic`,
  `Papers.arxiv_2601_15827.affTorus_rev_classification_strong`,
  `Papers.arxiv_2601_15827.pgl2Z_isRealElem_iff_gl2Z_of_isDetOneHyperbolic`,
  `Papers.arxiv_2601_15827.affTorus_isRealElem_iff_of_isDetOneHyperbolic`,
  `Papers.arxiv_2601_15827.affTorus_isRealElem_iff_of_det_neg_one`,
  `Papers.arxiv_2601_15827.affTorus_isStronglyRealElem_iff_of_det_neg_one`,
  `Papers.arxiv_2601_15827.affTorus_isStronglyRealElem_iff_of_isDetOneHyperbolic`
* `Papers.arxiv_2601_15827.range_matAct_sub_one_eq_add_one_of_isDetOneHyperbolic`,
  `Papers.arxiv_2601_15827.range_mulVecLin_sub_one_eq_add_one_of_isDetOneHyperbolic`,
  `Papers.arxiv_2601_15827.affTorus_isRealElem_add_one_iff_of_isDetOneHyperbolic`,
  `Papers.arxiv_2601_15827.range_matAct_sub_one_eq_add_one_of_isPaperHyperbolic`,
  `Papers.arxiv_2601_15827.range_mulVecLin_sub_one_eq_add_one_of_isPaperHyperbolic`,
  `Papers.arxiv_2601_15827.affTorus_isRealElem_add_one_iff_of_isPaperHyperbolic`
* `Papers.arxiv_2601_15827.affTorus_classification_nonvacuous_witnesses`

## Source correspondence

Citing `main.tex` (`arXiv:2601.15827v2`, Section 6.1):
- `\label{revtoraut}` and following remark (`main.tex:1149-1155`):
  `affTorus_rev_classification_elliptic_parabolic`,
  `affTorus_rev_classification_strong`,
  `pgl2Z_isRealElem_iff_gl2Z_of_isDetOneHyperbolic`,
  `affTorus_isRealElem_iff_of_isDetOneHyperbolic`,
  `range_matAct_sub_one_eq_add_one_of_isDetOneHyperbolic`,
  `range_mulVecLin_sub_one_eq_add_one_of_isDetOneHyperbolic`,
  `affTorus_isRealElem_add_one_iff_of_isDetOneHyperbolic`,
  `range_matAct_sub_one_eq_add_one_of_isPaperHyperbolic`,
  `range_mulVecLin_sub_one_eq_add_one_of_isPaperHyperbolic`,
  `affTorus_isRealElem_add_one_iff_of_isPaperHyperbolic`.

## Formalization Notes

See `Papers/arxiv_2601_15827/README.md` (`## Formalization Notes`) for full details and Lean
counterexamples.

- In `Theorem \ref{revtoraut}`(2) and the surrounding Section 6.1 discussion, under
  `IsPaperHyperbolic` (`|c(A)| > 4`, `main.tex:240-245`), $A \pm I$ are invertible and the
  Section 6.1 Remark ($\mathrm{Im}(A - I) = \mathrm{Im}(A + I)$) holds as stated
  (`range_matAct_sub_one_eq_add_one_of_isPaperHyperbolic`,
  `range_mulVecLin_sub_one_eq_add_one_of_isPaperHyperbolic`,
  `affTorus_isRealElem_add_one_iff_of_isPaperHyperbolic`). However, `Theorem \ref{revtoraut}`(2)
  joins (a), (b), (c) disjunctively rather than conjunctively, and matrices with $\det(A) = -1$
  and $|c(A)| > 4$ (for example `[[2, 1], [5, 2]]`) fail (a) while satisfying (b) and (c); under
  `IsHyperbolic`, $\det(A) = -1$ involutions also have eigenvalues $\pm 1$, whereas
  `matAct (A.val - 1)` is surjective on `Torus2` whenever `det (A - I) ≠ 0`.
  `affTorus_isRealElem_iff_of_isDetOneHyperbolic` gives the conjunctive characterization for
  determinant-one hyperbolic matrices, and `affTorus_isRealElem_iff_of_det_neg_one` covers the
  determinant-`-1` case.
-/

public section

noncomputable section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2601_15827

/-! ### Section 6.1: Classification of Reversible Affine Toral Automorphisms -/

/-- Every affine toral automorphism with elliptic or parabolic linear part is strongly reversible
in `AffTorus`. -/
theorem affTorus_rev_classification_elliptic_parabolic {A : GL (Fin 2) ℤ}
    (h : IsElliptic A ∨ IsParabolic A) (a : Torus2) :
    Group.IsStronglyRealElem (mkAff A a) :=
  h.elim (fun hE ↦ affTorus_isStronglyRealElem_of_isElliptic hE a)
    (fun hP ↦ affTorus_isStronglyRealElem_of_isParabolic hP a)

/-- Classification of strong reversibility in `AffTorus` (`Theorem \ref{revtoraut}`(3)):
`mkAff A a` is strongly reversible in `AffTorus` if and only if there exists an involutive
reverser `R : GL (Fin 2) ℤ` (`R ^ 2 = 1`, `R * A * R⁻¹ = A⁻¹`) satisfying
`matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1))`. -/
theorem affTorus_rev_classification_strong (A : GL (Fin 2) ℤ) (a : Torus2) :
    Group.IsStronglyRealElem (mkAff A a) ↔
      ∃ R : GL (Fin 2) ℤ, R ^ 2 = 1 ∧ R * A * R⁻¹ = A⁻¹ ∧
        matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1)) := by
  rw [affTorus_isStronglyRealElem_iff_exists]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨R, hR2, hRA, hr⟩ ↦ ⟨⟨R, hR2, hRA⟩, R, hR2, hRA, hr⟩⟩

/-- For a determinant-one hyperbolic matrix `A : GL (Fin 2) ℤ`, reversibility in `PGL2Z` is
equivalent to reversibility in `GL (Fin 2) ℤ`. -/
theorem pgl2Z_isRealElem_iff_gl2Z_of_isDetOneHyperbolic {A : GL (Fin 2) ℤ}
    (h : IsDetOneHyperbolic A) :
    Group.IsRealElem (Matrix.ProjGenLinGroup.mk A : PGL2Z) ↔ Group.IsRealElem A := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using Matrix.ProjGenLinGroup.induction_on with | mk R =>
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, pgl2Z_mk_eq_mk_iff] at hq
    rcases hq with hpos | hneg
    · exact ⟨R, hpos⟩
    · have htr_conj : (R * A * R⁻¹).val.trace = A.val.trace := by
        rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, R.inv_mul, Matrix.one_mul]
      have htr_inv : A.val.trace + (A⁻¹).val.trace = 2 * A.val.trace := by
        have hsum := congrArg Matrix.trace (gl2_add_inv h.1)
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul, Nat.cast_ofNat] at hsum
        linarith
      have htr_eq : (-A⁻¹).val.trace = A.val.trace := by rw [← hneg, htr_conj]
      rw [Units.val_neg, Matrix.trace_neg] at htr_eq
      have htr0 : A.val.trace = 0 := by linarith
      have h4 := h.2
      rw [htr0] at h4
      norm_num at h4
  · intro hA
    exact hA.map Matrix.ProjGenLinGroup.mk

/-- Classification of reversibility for affine toral automorphisms with determinant-one hyperbolic
linear part. -/
theorem affTorus_isRealElem_iff_of_isDetOneHyperbolic {A : GL (Fin 2) ℤ}
    (h : IsDetOneHyperbolic A) (a : Torus2) :
    Group.IsRealElem (mkAff A a) ↔
      Group.IsRealElem A ∧
      (∃ B : GL (Fin 2) ℤ,
        IsConj (Matrix.ProjGenLinGroup.mk A : PGL2Z) (Matrix.ProjGenLinGroup.mk B) ∧
        ∃ p1 p2 : OnePoint ℝ, p1 ≠ p2 ∧
          IsMobiusFixedPoint B p1 ∧ IsMobiusFixedPoint B p2 ∧
          (IsReciprocalPair p1 p2 ∨ IsSymmetricPair p1 p2)) ∧
      (∃ R : GL (Fin 2) ℤ,
        R * A * R⁻¹ = A⁻¹ ∧
        matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1))) := by
  constructor
  · intro hreal
    have hA : Group.IsRealElem A := (affTorus_isRealElem_iff_gl2Z A a).mp hreal
    have hPGL : Group.IsRealElem (Matrix.ProjGenLinGroup.mk A : PGL2Z) :=
      (pgl2Z_isRealElem_iff_gl2Z_of_isDetOneHyperbolic h).mpr hA
    have hmob := (pgl2Z_isRealElem_iff_of_isHyperbolic h.isHyperbolic).mp hPGL
    obtain ⟨R, r, hRA, hr⟩ := (affTorus_isRealElem_iff A a).mp hreal
    refine ⟨hA, hmob, R, hRA, -r, ?_⟩
    rw [matAct_neg]
    exact (eq_neg_of_add_eq_zero_left hr).symm
  · rintro ⟨hA, _, _⟩
    exact (affTorus_isRealElem_iff_gl2Z A a).mpr hA

/-- For a matrix `A : GL (Fin 2) ℤ` with `det(A) = -1`, `mkAff A a` is reversible in `AffTorus` if
and only if `A ^ 2 = 1`. -/
theorem affTorus_isRealElem_iff_of_det_neg_one {A : GL (Fin 2) ℤ} (hdet : A.val.det = -1)
    (a : Torus2) :
    Group.IsRealElem (mkAff A a) ↔ A ^ 2 = 1 := by
  rw [affTorus_isRealElem_iff_gl2Z, gl2Z_isRealElem_iff]
  constructor
  · rintro (⟨_, hsq⟩ | ⟨h1, _⟩)
    · exact hsq
    · omega
  · intro hsq
    exact Or.inl ⟨hdet, hsq⟩

/-- For a matrix `A : GL (Fin 2) ℤ` with `det(A) = -1`, `mkAff A a` is strongly reversible in
`AffTorus` if and only if `A ^ 2 = 1`. -/
theorem affTorus_isStronglyRealElem_iff_of_det_neg_one {A : GL (Fin 2) ℤ} (hdet : A.val.det = -1)
    (a : Torus2) :
    Group.IsStronglyRealElem (mkAff A a) ↔ A ^ 2 = 1 := by
  rw [affTorus_isStronglyRealElem_iff_gl2Z, gl2Z_isStronglyRealElem_iff_of_det_neg_one hdet]

/-- For a determinant-one hyperbolic matrix `A : GL (Fin 2) ℤ`, `mkAff A a` is strongly reversible
in `AffTorus` if and only if `A` is conjugate in `GL (Fin 2) ℤ` to a matrix `B` with
`B.val 0 0 = B.val 1 1` or `B.val 0 1 = -B.val 1 0`. -/
theorem affTorus_isStronglyRealElem_iff_of_isDetOneHyperbolic {A : GL (Fin 2) ℤ}
    (h : IsDetOneHyperbolic A) (a : Torus2) :
    Group.IsStronglyRealElem (mkAff A a) ↔
      ∃ B : GL (Fin 2) ℤ, IsConj A B ∧ (B.val 0 0 = B.val 1 1 ∨ B.val 0 1 = -B.val 1 0) := by
  rw [affTorus_isStronglyRealElem_iff_gl2Z, gl2Z_isStronglyRealElem_of_isDetOneHyperbolic h]

private lemma det_add_one_ne_zero_of_isDetOneHyperbolic {A : GL (Fin 2) ℤ}
    (h : IsDetOneHyperbolic A) :
    (A.val + 1).det ≠ 0 := by
  have hdet_add : (A.val + 1).det = A.val.det + A.val.trace + 1 := by
    rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp
    ring
  rw [hdet_add, h.1]
  intro h0
  have htr : A.val.trace = -2 := by omega
  have h4 := h.2
  rw [htr] at h4
  norm_num at h4

/-- For a determinant-one hyperbolic matrix `A : GL (Fin 2) ℤ`, both `matAct (A.val - 1)` and
`matAct (A.val + 1)` are surjective onto `Torus2`. -/
theorem range_matAct_sub_one_eq_add_one_of_isDetOneHyperbolic {A : GL (Fin 2) ℤ}
    (h : IsDetOneHyperbolic A) :
    Set.range (matAct (A.val - 1)) = Set.univ ∧ Set.range (matAct (A.val + 1)) = Set.univ :=
  ⟨(matAct_surjective h.det_one_sub_ne_zero).range_eq,
   (matAct_surjective (det_add_one_ne_zero_of_isDetOneHyperbolic h)).range_eq⟩

private lemma range_mulVecLin_eq_top_of_det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : M.det ≠ 0) :
    LinearMap.range (M.map (Int.cast : ℤ → ℝ)).mulVecLin = ⊤ := by
  let MR : Matrix (Fin 2) (Fin 2) ℝ := M.map Int.cast
  have hunit : IsUnit MR.det := isUnit_iff_ne_zero.mpr (det_map_intCast_ne_zero hdet)
  rw [LinearMap.range_eq_top]
  intro v
  refine ⟨MR⁻¹ *ᵥ v, ?_⟩
  change MR *ᵥ (MR⁻¹ *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MR hunit, Matrix.one_mulVec]

/-- For a determinant-one hyperbolic matrix `A : GL (Fin 2) ℤ`, both `(A - I)` and `(A + I)` induce
surjective linear maps on `Fin 2 → ℝ`. -/
theorem range_mulVecLin_sub_one_eq_add_one_of_isDetOneHyperbolic {A : GL (Fin 2) ℤ}
    (h : IsDetOneHyperbolic A) :
    LinearMap.range ((A.val - 1).map (Int.cast : ℤ → ℝ)).mulVecLin = ⊤ ∧
      LinearMap.range ((A.val + 1).map (Int.cast : ℤ → ℝ)).mulVecLin = ⊤ :=
  ⟨range_mulVecLin_eq_top_of_det_ne_zero h.det_one_sub_ne_zero,
   range_mulVecLin_eq_top_of_det_ne_zero (det_add_one_ne_zero_of_isDetOneHyperbolic h)⟩

/-- Remark for determinant-one hyperbolic `A`: the range condition `matAct (A.val * R.val + 1) a ∈
Set.range (matAct (A.val - 1))` is equivalent to `matAct (A.val * R.val + 1) a ∈
Set.range (matAct (A.val + 1))`. -/
theorem affTorus_isRealElem_add_one_iff_of_isDetOneHyperbolic {A : GL (Fin 2) ℤ}
    (h : IsDetOneHyperbolic A) (R : GL (Fin 2) ℤ) (a : Torus2) :
    matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1)) ↔
      matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val + 1)) := by
  have hr := range_matAct_sub_one_eq_add_one_of_isDetOneHyperbolic h
  rw [hr.1, hr.2]

/-- Under `IsPaperHyperbolic` (`|c(A)| > 4`), both `matAct (A.val - 1)` and `matAct (A.val + 1)`
are surjective onto `Torus2`. -/
theorem range_matAct_sub_one_eq_add_one_of_isPaperHyperbolic {A : GL (Fin 2) ℤ}
    (h : IsPaperHyperbolic A) :
    Set.range (matAct (A.val - 1)) = Set.univ ∧ Set.range (matAct (A.val + 1)) = Set.univ :=
  ⟨(matAct_surjective h.det_sub_one_ne_zero).range_eq,
   (matAct_surjective h.det_add_one_ne_zero).range_eq⟩

/-- Under `IsPaperHyperbolic` (`|c(A)| > 4`), both `(A - I)` and `(A + I)` induce surjective linear
maps on `Fin 2 → ℝ`. -/
theorem range_mulVecLin_sub_one_eq_add_one_of_isPaperHyperbolic {A : GL (Fin 2) ℤ}
    (h : IsPaperHyperbolic A) :
    LinearMap.range ((A.val - 1).map (Int.cast : ℤ → ℝ)).mulVecLin = ⊤ ∧
      LinearMap.range ((A.val + 1).map (Int.cast : ℤ → ℝ)).mulVecLin = ⊤ :=
  ⟨range_mulVecLin_eq_top_of_det_ne_zero h.det_sub_one_ne_zero,
   range_mulVecLin_eq_top_of_det_ne_zero h.det_add_one_ne_zero⟩

/-- Remark for `IsPaperHyperbolic` (`|c(A)| > 4`): the range condition `matAct (A.val * R.val + 1)
a ∈ Set.range (matAct (A.val - 1))` is equivalent to `matAct (A.val * R.val + 1) a ∈
Set.range (matAct (A.val + 1))`. -/
theorem affTorus_isRealElem_add_one_iff_of_isPaperHyperbolic {A : GL (Fin 2) ℤ}
    (h : IsPaperHyperbolic A) (R : GL (Fin 2) ℤ) (a : Torus2) :
    matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1)) ↔
      matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val + 1)) := by
  have hr := range_matAct_sub_one_eq_add_one_of_isPaperHyperbolic h
  rw [hr.1, hr.2]

/-- Non-vacuity witnesses for the `AffTorus` reversibility classification theorems: affine toral
automorphisms `mkAff A a` with nonzero translation `a = ![((1 / 3 : ℝ) : UnitAddCircle), 0]` in
the elliptic (`matRot`), parabolic (`shearMat`), strongly reversible determinant-one hyperbolic
(`mkGL2 2 1 1 1`), and non-reversible determinant-`-1` hyperbolic (`mkGL2 1 1 2 1`) regimes. -/
theorem affTorus_classification_nonvacuous_witnesses :
    let a : Torus2 := ![((1 / 3 : ℝ) : UnitAddCircle), 0]
    let H1 := mkGL2 2 1 1 1 (by decide)
    let H2 := mkGL2 1 1 2 1 (by decide)
    a ≠ 0 ∧
      (IsElliptic matRot ∧ Group.IsStronglyRealElem (mkAff matRot a)) ∧
      (IsParabolic shearMat ∧ Group.IsStronglyRealElem (mkAff shearMat a)) ∧
      (IsDetOneHyperbolic H1 ∧ Group.IsStronglyRealElem (mkAff H1 a)) ∧
      (H2.val.det = -1 ∧ IsHyperbolic H2 ∧ ¬ Group.IsRealElem (mkAff H2 a)) := by
  intro a H1 H2
  obtain ⟨⟨_, _, hRotEll, _⟩, ⟨_, _, hShearPar, _⟩,
    ⟨_, _, hH1det1, _, hH1strong⟩, ⟨_, _, hH2det, hH2hyp, hH2notReal, _⟩⟩ :=
    gl2Z_classification_nonvacuous_witnesses
  have ha_ne : a ≠ 0 := by
    intro ha
    have ha0 := congr_fun ha 0
    simp only [a, Matrix.cons_val_zero, Pi.zero_apply] at ha0
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp ha0
    rw [zsmul_eq_mul, mul_one] at hk
    have hk3 : 3 * k = 1 := by exact_mod_cast (by linarith : (3 * k : ℝ) = 1)
    omega
  refine ⟨ha_ne,
    ⟨hRotEll, affTorus_isStronglyRealElem_of_isElliptic hRotEll a⟩,
    ⟨hShearPar, affTorus_isStronglyRealElem_of_isParabolic hShearPar a⟩,
    ⟨hH1det1, (affTorus_isStronglyRealElem_iff_gl2Z H1 a).mpr hH1strong⟩,
    ⟨hH2det, hH2hyp, fun h ↦ hH2notReal ((affTorus_isRealElem_iff_gl2Z H2 a).mp h)⟩⟩

end Papers.arxiv_2601_15827
