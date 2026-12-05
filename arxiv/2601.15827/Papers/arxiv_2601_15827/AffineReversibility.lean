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

public import Papers.arxiv_2601_15827.LinearReversibility
public import Papers.arxiv_2601_15827.Preliminaries

import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_15827.ToralCovering

/-!
# Reversibility and Strong Reversibility in `AffTorus`

This module formalizes Section 6 (before Subsection 6.1) of *Reversibility and symmetry of affine
toral automorphisms* (`arXiv:2601.15827v2`) in Lean with standard Lean axioms:

- Conjugation congruence equivalence (`affine_rev_congruence_iff`) and characterization of
  reversibility (`affTorus_isRealElem_iff`, `affTorus_isRealElem_iff_of_det_sub_one_ne_zero`,
  `affTorus_isRealElem_iff_range`).
- Involution characterization (`affTorus_sq_eq_one_iff`), strong-reverser lifting when
  `(A.val - 1).det ≠ 0` (`exists_strong_reverser_of_det_sub_one_ne_zero`), and strong
  reversibility whenever `A ^ 2 = 1`, `IsElliptic A`, `IsParabolic A`, or `(A.val - 1).det = 0`.
- Complete equivalence on `AffTorus`: for every `A : GL (Fin 2) ℤ` and `a : Torus2`,
  `Group.IsRealElem (mkAff A a) ↔ Group.IsRealElem A` (`affTorus_isRealElem_iff_gl2Z`),
  `Group.IsStronglyRealElem (mkAff A a) ↔ Group.IsStronglyRealElem A`
  (`affTorus_isStronglyRealElem_iff_gl2Z`), and the existential involutory-reverser criterion
  (`affTorus_isStronglyRealElem_iff_exists`).

## Main definitions

None; all declarations operate on `AffTorus`, `Torus2`, `Group.IsRealElem`, and
`Group.IsStronglyRealElem` from `Preliminaries` and `LinearReversibility`.

## Main results

* `Papers.arxiv_2601_15827.affine_rev_congruence_iff`,
  `Papers.arxiv_2601_15827.affTorus_isRealElem_iff`,
  `Papers.arxiv_2601_15827.affTorus_isRealElem_iff_of_det_sub_one_ne_zero`,
  `Papers.arxiv_2601_15827.affTorus_isRealElem_iff_range`
* `Papers.arxiv_2601_15827.affTorus_sq_eq_one_iff`,
  `Papers.arxiv_2601_15827.exists_strong_reverser_of_det_sub_one_ne_zero`,
  `Papers.arxiv_2601_15827.affTorus_isStronglyRealElem_of_sq_eq_one`,
  `Papers.arxiv_2601_15827.affTorus_isStronglyRealElem_of_isElliptic`,
  `Papers.arxiv_2601_15827.affTorus_isStronglyRealElem_of_isParabolic`,
  `Papers.arxiv_2601_15827.affTorus_isStronglyRealElem_of_det_sub_one_eq_zero`
* `Papers.arxiv_2601_15827.affTorus_isRealElem_iff_gl2Z`,
  `Papers.arxiv_2601_15827.affTorus_isStronglyRealElem_iff_gl2Z`,
  `Papers.arxiv_2601_15827.affTorus_isStronglyRealElem_iff_exists`

## Source correspondence

Citing `main.tex` (`arXiv:2601.15827v2`, Section 6):
- Section 6, Lemma 6.2 (`main.tex:894-905`): `affine_rev_congruence_iff`.
- Section 6, `\label{thm:affine-reversible}`: `affTorus_isRealElem_iff`,
  `affTorus_isRealElem_iff_of_det_sub_one_ne_zero`, `affTorus_isRealElem_iff_range`.
- Section 6, `\label{5sr}`: `affTorus_isStronglyRealElem_iff_exists`,
  `affTorus_isStronglyRealElem_iff_gl2Z`.

## Formalization Notes

- In `Corollary \ref{5sr}`, strong reversibility of `(A, \overline{a})` requires a conjugating
  involution `(R, \overline{r})` satisfying both $R^2 = I$ and $(R + I)\overline{r} = 0$, and
  the range condition $(A R + I)\overline{a} \in \mathrm{Im}(A - I)$ depends on the choice of
  involutory reverser $R$ when $1$ is an eigenvalue of $A$ (for instance, for the shear
  $A = [[1, 1], [0, 1]]$ and $\overline{a} = (0, 1/4)^T$, $R = \mathrm{diag}(1, -1)$ satisfies
  the range condition while $R = \mathrm{diag}(-1, 1)$ does not). Both the existential
  involutory-reverser characterization (`affTorus_isStronglyRealElem_iff_exists`) and the global
  equivalence with linear strong reversibility (`affTorus_isStronglyRealElem_iff_gl2Z`) are
  formalized here.
-/

public section

noncomputable section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2601_15827

/-! ### Section 6: Reversibility and Strong Reversibility in `AffTorus` -/

/-- Congruence equivalence for reversing equations in `AffTorus` when `R * A * R⁻¹ = A⁻¹`. -/
theorem affine_rev_congruence_iff {A R : GL (Fin 2) ℤ} (hR : R * A * R⁻¹ = A⁻¹)
    (a r : Torus2) :
    -(matAct (R * A * R⁻¹).val r) + matAct R.val a + r = -(matAct (A⁻¹).val a) ↔
      matAct (A.val * R.val + 1) a + matAct (A.val - 1) r = 0 := by
  rw [hR]
  have hLHS : -(matAct (A⁻¹).val r) + matAct R.val a + r = -(matAct (A⁻¹).val a) ↔
      matAct (R.val + (A⁻¹).val) a + matAct (1 - (A⁻¹).val) r = 0 := by
    rw [matAct_add_matrix, matAct_sub_matrix, matAct_one]
    constructor <;> intro h
    · calc matAct R.val a + matAct (A⁻¹).val a + (r - matAct (A⁻¹).val r)
          = (-(matAct (A⁻¹).val r) + matAct R.val a + r) + matAct (A⁻¹).val a := by abel
        _ = -(matAct (A⁻¹).val a) + matAct (A⁻¹).val a := by rw [h]
        _ = 0 := by abel
    · calc -(matAct (A⁻¹).val r) + matAct R.val a + r
          = (matAct R.val a + matAct (A⁻¹).val a + (r - matAct (A⁻¹).val r)) -
              matAct (A⁻¹).val a := by abel
        _ = -(matAct (A⁻¹).val a) := by rw [h]; abel
  rw [hLHS]
  have hmul1 : A.val * (R.val + (A⁻¹).val) = A.val * R.val + 1 := by
    rw [Matrix.mul_add, A.mul_inv]
  have hmul2 : A.val * (1 - (A⁻¹).val) = A.val - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, A.mul_inv]
  have hmul3 : (A⁻¹).val * (A.val * R.val + 1) = R.val + (A⁻¹).val := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, A.inv_mul, Matrix.one_mul, Matrix.mul_one]
  have hmul4 : (A⁻¹).val * (A.val - 1) = 1 - (A⁻¹).val := by
    rw [Matrix.mul_sub, A.inv_mul, Matrix.mul_one]
  constructor <;> intro h
  · have hA := congrArg (matAct A.val) h
    rw [matAct_add, ← matAct_mul, ← matAct_mul, hmul1, hmul2, matAct_map_zero] at hA
    exact hA
  · have hAinv := congrArg (matAct (A⁻¹).val) h
    rw [matAct_add, ← matAct_mul, ← matAct_mul, hmul3, hmul4, matAct_map_zero] at hAinv
    exact hAinv

/-- An affine toral automorphism `mkAff A a` is reversible in `AffTorus` if and only if there
exist `R : GL (Fin 2) ℤ` and `r : Torus2` satisfying `R * A * R⁻¹ = A⁻¹` and
`matAct (A.val * R.val + 1) a + matAct (A.val - 1) r = 0`. -/
theorem affTorus_isRealElem_iff (A : GL (Fin 2) ℤ) (a : Torus2) :
    Group.IsRealElem (mkAff A a) ↔
      ∃ R : GL (Fin 2) ℤ, ∃ r : Torus2,
        R * A * R⁻¹ = A⁻¹ ∧ matAct (A.val * R.val + 1) a + matAct (A.val - 1) r = 0 := by
  rw [Group.isRealElem_iff]
  constructor
  · rintro ⟨g, hg⟩
    let R := affLinear g
    let r := affTrans g
    have hg_eq : mkAff R r * mkAff A a * (mkAff R r)⁻¹ = (mkAff A a)⁻¹ := by
      rwa [mkAff_affLinear_affTrans]
    rw [conj_mkAff, mkAff_inv] at hg_eq
    have hR : R * A * R⁻¹ = A⁻¹ := congrArg affLinear hg_eq
    have hr : -(matAct (R * A * R⁻¹).val r) + matAct R.val a + r = -(matAct (A⁻¹).val a) :=
      congrArg affTrans hg_eq
    exact ⟨R, r, hR, (affine_rev_congruence_iff hR a r).mp hr⟩
  · rintro ⟨R, r, hR, hcong⟩
    refine ⟨mkAff R r, ?_⟩
    rw [conj_mkAff, mkAff_inv]
    apply affTorus_ext
    · simpa using hR
    · simpa using (affine_rev_congruence_iff hR a r).mpr hcong

/-- When `(A.val - 1).det ≠ 0`, `mkAff A a` is reversible in `AffTorus` if and only if `A` is
reversible in `GL (Fin 2) ℤ`. -/
theorem affTorus_isRealElem_iff_of_det_sub_one_ne_zero {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) (a : Torus2) :
    Group.IsRealElem (mkAff A a) ↔ Group.IsRealElem A := by
  rw [affTorus_isRealElem_iff, Group.isRealElem_iff]
  constructor
  · rintro ⟨R, _, hR, _⟩
    exact ⟨R, hR⟩
  · rintro ⟨R, hR⟩
    obtain ⟨r, hr⟩ := matAct_surjective hdet (-matAct (A.val * R.val + 1) a)
    refine ⟨R, r, hR, ?_⟩
    rw [hr, add_neg_cancel]

/-- Range characterization of reversibility in `AffTorus` (generalizing the eigenvalue-`1`
case to all `A : GL (Fin 2) ℤ`): `mkAff A a` is reversible in `AffTorus` if and only if there
exists `R : GL (Fin 2) ℤ` with `R * A * R⁻¹ = A⁻¹` and
`matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1))`. -/
theorem affTorus_isRealElem_iff_range (A : GL (Fin 2) ℤ) (a : Torus2) :
    Group.IsRealElem (mkAff A a) ↔
      ∃ R : GL (Fin 2) ℤ, R * A * R⁻¹ = A⁻¹ ∧
        matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1)) := by
  rw [affTorus_isRealElem_iff]
  constructor
  · rintro ⟨R, r, hR, hcong⟩
    refine ⟨R, hR, -r, ?_⟩
    rw [matAct_neg]
    exact eq_neg_of_add_eq_zero_left hcong |>.symm
  · rintro ⟨R, hR, r, hr⟩
    refine ⟨R, -r, hR, ?_⟩
    rw [matAct_neg, ← hr]
    abel

/-- Characterization of involutions in `AffTorus`: `(mkAff R r) ^ 2 = 1` if and only if
`R ^ 2 = 1` and `matAct (R.val + 1) r = 0`. -/
theorem affTorus_sq_eq_one_iff (R : GL (Fin 2) ℤ) (r : Torus2) :
    (mkAff R r) ^ 2 = 1 ↔ R ^ 2 = 1 ∧ matAct (R.val + 1) r = 0 := by
  rw [sq, mkAff_mul, ← mkAff_one, ← sq, matAct_add_matrix, matAct_one]
  constructor
  · intro h
    exact ⟨congrArg affLinear h, congrArg affTrans h⟩
  · rintro ⟨hR, hr⟩
    exact affTorus_ext hR hr

private lemma add_one_mul_inv_sub_one_mul_add_one_eq_zero {A R : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) (hRsq : R ^ 2 = 1) (hRA : R * A * R⁻¹ = A⁻¹) :
    ((R.val + 1).map (Int.cast : ℤ → ℝ)) * (((A.val - 1).map Int.cast)⁻¹) *
      ((A.val * R.val + 1).map Int.cast) = 0 := by
  let φ : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  let AR : Matrix (Fin 2) (Fin 2) ℝ := φ A.val
  let RR : Matrix (Fin 2) (Fin 2) ℝ := φ R.val
  let AI : Matrix (Fin 2) (Fin 2) ℝ := φ (A⁻¹).val
  let D : Matrix (Fin 2) (Fin 2) ℝ := (AR - 1)⁻¹
  have hAR_sub : φ (A.val - 1) = AR - 1 := by rw [map_sub, map_one]
  have hRR_add : φ (R.val + 1) = RR + 1 := by rw [map_add, map_one]
  have hAR_RR : φ (A.val * R.val + 1) = AR * RR + 1 := by rw [map_add, map_mul, map_one]
  have hD_unit : IsUnit (AR - 1).det := by
    rw [← hAR_sub]
    exact isUnit_iff_ne_zero.mpr (det_map_intCast_ne_zero hdet)
  have hD_mul : (AR - 1) * D = 1 := Matrix.mul_nonsing_inv (AR - 1) hD_unit
  have hmul_D : D * (AR - 1) = 1 := Matrix.nonsing_inv_mul (AR - 1) hD_unit
  have hRR_sq : RR * RR = 1 := by
    have h1 : R.val * R.val = 1 := by rw [← Units.val_mul, ← sq, hRsq, Units.val_one]
    have h2 := congrArg φ h1
    rwa [map_mul, map_one] at h2
  have hAR_AI : AR * AI = 1 := by
    have h2 := congrArg φ A.mul_inv
    rwa [map_mul, map_one] at h2
  have hRinv : R⁻¹ = R := inv_eq_of_mul_eq_one_left (by rw [← sq, hRsq])
  have hRAR : RR * AR * RR = AI := by
    have hRA' : R * A * R = A⁻¹ := by simpa [hRinv] using hRA
    have h1 : R.val * A.val * R.val = (A⁻¹).val := by
      simpa [Units.val_mul] using congrArg Units.val hRA'
    have h2 := congrArg φ h1
    rwa [map_mul, map_mul] at h2
  have hconj_sub : RR * (AR - 1) * RR = -(AR - 1) * AI := by
    calc RR * (AR - 1) * RR = RR * AR * RR - RR * 1 * RR := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = AI - 1 := by rw [hRAR, Matrix.mul_one, hRR_sq]
      _ = -(AR - 1) * AI := by
          rw [Matrix.neg_mul, Matrix.sub_mul, Matrix.one_mul, hAR_AI]
          abel
  have hconj_inv : RR * D * RR = -(AR * D) := by
    have hleft : -(AR * D) * (RR * (AR - 1) * RR) = 1 := by
      calc -(AR * D) * (RR * (AR - 1) * RR) = -(AR * D) * (-(AR - 1) * AI) := by rw [hconj_sub]
        _ = (AR * (D * (AR - 1))) * AI := by simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
            Matrix.mul_assoc]
        _ = 1 := by rw [hmul_D, Matrix.mul_one, hAR_AI]
    have hright : (RR * (AR - 1) * RR) * (RR * D * RR) = 1 := by
      calc (RR * (AR - 1) * RR) * (RR * D * RR)
          = RR * (AR - 1) * (RR * RR) * D * RR := by simp only [Matrix.mul_assoc]
        _ = RR * ((AR - 1) * D) * RR := by rw [hRR_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hD_mul, Matrix.mul_one, hRR_sq]
    calc RR * D * RR = 1 * (RR * D * RR) := (Matrix.one_mul _).symm
      _ = (-(AR * D) * (RR * (AR - 1) * RR)) * (RR * D * RR) := by rw [hleft]
      _ = -(AR * D) * ((RR * (AR - 1) * RR) * (RR * D * RR)) := by simp only [Matrix.mul_assoc]
      _ = -(AR * D) := by rw [hright, Matrix.mul_one]
  have hAR_comm : AR * D = D * AR := by
    have hcomm : (AR - 1) * AR = AR * (AR - 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    calc AR * D = (D * (AR - 1)) * AR * D := by rw [hmul_D, Matrix.one_mul]
      _ = D * ((AR - 1) * AR) * D := by simp only [Matrix.mul_assoc]
      _ = D * (AR * (AR - 1)) * D := by rw [hcomm]
      _ = D * AR * ((AR - 1) * D) := by simp only [Matrix.mul_assoc]
      _ = D * AR := by rw [hD_mul, Matrix.mul_one]
  have hRR_D : RR * D = -(D * AR * RR) := by
    calc RR * D = RR * D * (RR * RR) := by rw [hRR_sq, Matrix.mul_one]
      _ = (RR * D * RR) * RR := by simp only [Matrix.mul_assoc]
      _ = -(D * AR * RR) := by rw [hconj_inv, hAR_comm, Matrix.neg_mul]
  have hterm1 : RR * D * AR * RR = -D := by
    calc RR * D * AR * RR = (RR * D) * (AR * RR) := by simp only [Matrix.mul_assoc]
      _ = -(D * AR * RR) * (AR * RR) := by rw [hRR_D]
      _ = -(D * (AR * (RR * AR * RR))) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -D := by rw [hRAR, hAR_AI, Matrix.mul_one]
  have hmap_eq : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, M.map (Int.cast : ℤ → ℝ) = φ M := fun _ ↦ rfl
  rw [hmap_eq, hmap_eq, hmap_eq, hRR_add, hAR_sub, hAR_RR]
  calc (RR + 1) * D * (AR * RR + 1)
      = (RR * D + D) * (AR * RR + 1) := by rw [Matrix.add_mul, Matrix.one_mul]
    _ = RR * D * AR * RR + RR * D + D * AR * RR + D := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
        abel
    _ = -D + -(D * AR * RR) + D * AR * RR + D := by rw [hterm1, hRR_D]
    _ = 0 := by abel

/-- When `(A.val - 1).det ≠ 0`, any involutory reverser `R` of `A` in `GL (Fin 2) ℤ` lifts to an
involutory reverser `mkAff R r` of `mkAff A a` in `AffTorus`. -/
theorem exists_strong_reverser_of_det_sub_one_ne_zero {A R : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) (hRsq : R ^ 2 = 1) (hRA : R * A * R⁻¹ = A⁻¹) (a : Torus2) :
    ∃ r : Torus2, (mkAff R r) ^ 2 = 1 ∧
      mkAff R r * mkAff A a * (mkAff R r)⁻¹ = (mkAff A a)⁻¹ := by
  obtain ⟨aLift, haLift⟩ := toTorus2_surjective a
  let D : Matrix (Fin 2) (Fin 2) ℝ := ((A.val - 1).map Int.cast)⁻¹
  let AR_mat : Matrix (Fin 2) (Fin 2) ℝ := (A.val * R.val + 1).map Int.cast
  let rLift : Fin 2 → ℝ := -(D *ᵥ (AR_mat *ᵥ aLift))
  let r : Torus2 := toTorus2 rLift
  refine ⟨r, ?_, ?_⟩
  · rw [affTorus_sq_eq_one_iff]
    refine ⟨hRsq, ?_⟩
    have hprod : ((R.val + 1).map (Int.cast : ℤ → ℝ)) *ᵥ rLift = 0 := by
      dsimp only [rLift]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        add_one_mul_inv_sub_one_mul_add_one_eq_zero hdet hRsq hRA, Matrix.zero_mulVec, neg_zero]
    rw [matAct_toTorus2, hprod, map_zero]
  · rw [conj_mkAff, mkAff_inv]
    apply affTorus_ext <;> simp only [affLinear_mkAff, affTrans_mkAff]
    · exact hRA
    · rw [affine_rev_congruence_iff hRA]
      have hunit : IsUnit ((A.val - 1).map (Int.cast : ℤ → ℝ)).det :=
        isUnit_iff_ne_zero.mpr (det_map_intCast_ne_zero hdet)
      have hsum : AR_mat *ᵥ aLift + ((A.val - 1).map (Int.cast : ℤ → ℝ)) *ᵥ rLift = 0 := by
        dsimp only [rLift]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          show ((A.val - 1).map (Int.cast : ℤ → ℝ)) * D = 1 from
            Matrix.mul_nonsing_inv _ hunit,
          Matrix.one_mulVec, add_neg_cancel]
      rw [← haLift, matAct_toTorus2, matAct_toTorus2, ← map_add, hsum, map_zero]

/-- If `A ^ 2 = 1` in `GL (Fin 2) ℤ`, then `mkAff A a` is strongly reversible in `AffTorus` for
every `a : Torus2`. -/
theorem affTorus_isStronglyRealElem_of_sq_eq_one {A : GL (Fin 2) ℤ} (hsq : A ^ 2 = 1)
    (a : Torus2) :
    Group.IsStronglyRealElem (mkAff A a) := by
  refine ⟨mkAff (-1) a, ?_, ?_⟩
  · rw [affTorus_sq_eq_one_iff]
    refine ⟨by rw [sq, neg_mul_neg, one_mul], ?_⟩
    have h0 : ((-1 : GL (Fin 2) ℤ).val + 1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by
      rw [Units.val_neg, Units.val_one, neg_add_cancel]
    rw [h0, matAct_zero]
  · have hAinv : A⁻¹ = A := inv_eq_of_mul_eq_one_left (by rw [← sq, hsq])
    have hR : (-1 : GL (Fin 2) ℤ) * A * (-1 : GL (Fin 2) ℤ)⁻¹ = A⁻¹ := by
      simp [hAinv]
    rw [conj_mkAff, mkAff_inv]
    apply affTorus_ext <;> simp only [affLinear_mkAff, affTrans_mkAff]
    · exact hR
    · rw [affine_rev_congruence_iff hR]
      have hAR : A.val * (-1 : GL (Fin 2) ℤ).val + 1 = -(A.val - 1) := by
        rw [Units.val_neg, Units.val_one, Matrix.mul_neg, Matrix.mul_one]
        abel
      rw [hAR, matAct_neg_matrix, neg_add_cancel]

/-- Every affine toral automorphism with elliptic linear part is strongly reversible in `AffTorus`.
-/
theorem affTorus_isStronglyRealElem_of_isElliptic {A : GL (Fin 2) ℤ} (h : IsElliptic A)
    (a : Torus2) :
    Group.IsStronglyRealElem (mkAff A a) := by
  obtain ⟨R, hRsq, hRA⟩ := gl2Z_isStronglyRealElem_of_isElliptic h
  obtain ⟨r, hr2, hr⟩ :=
    exists_strong_reverser_of_det_sub_one_ne_zero h.det_one_sub_ne_zero hRsq hRA a
  exact ⟨mkAff R r, hr2, hr⟩

private lemma car_exists_primitive_basis_matrix (u0 u1 : ℤ) (hu : u0 ≠ 0 ∨ u1 ≠ 0) :
    ∃ (x y : ℤ) (g : ℕ) (C : GL (Fin 2) ℤ),
      0 < g ∧ u0 = x * g ∧ u1 = y * g ∧ C.val 0 0 = x ∧ C.val 1 0 = y := by
  have hpos : 0 < Int.gcd u0 u1 := by
    rcases hu with h0 | h1
    · exact Int.gcd_pos_of_ne_zero_left u1 h0
    · exact Int.gcd_pos_of_ne_zero_right u0 h1
  obtain ⟨x, y, hgcd, hx, hy⟩ := Int.exists_gcd_one hpos
  have hbez := Int.gcd_eq_gcd_ab x y
  rw [hgcd, Nat.cast_one] at hbez
  have hdet1 : x * Int.gcdA x y - (-Int.gcdB x y) * y = 1 := by linarith
  have hnat : (x * Int.gcdA x y - (-Int.gcdB x y) * y).natAbs = 1 := by rw [hdet1]; decide
  exact ⟨x, y, Int.gcd u0 u1, mkGL2 x (-Int.gcdB x y) y (Int.gcdA x y) hnat,
    hpos, hx, hy, rfl, rfl⟩

private lemma car_conj_col_of_eigenvector {A C : GL (Fin 2) ℤ} {x y s : ℤ}
    (hx : C.val 0 0 = x) (hy : C.val 1 0 = y)
    (he0 : A.val 0 0 * x + A.val 0 1 * y = s * x)
    (he1 : A.val 1 0 * x + A.val 1 1 * y = s * y) :
    (C⁻¹ * A * C).val 0 0 = s ∧ (C⁻¹ * A * C).val 1 0 = 0 := by
  have hAC0 : (A * C).val 0 0 = s * C.val 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy, he0]
  have hAC1 : (A * C).val 1 0 = s * C.val 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy, he1]
  have hmul : C⁻¹ * A * C = C⁻¹ * (A * C) := mul_assoc _ _ _
  have hid0 : (C⁻¹).val 0 0 * C.val 0 0 + (C⁻¹).val 0 1 * C.val 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun C.inv_mul 0) 0
  have hid1 : (C⁻¹).val 1 0 * C.val 0 0 + (C⁻¹).val 1 1 * C.val 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun C.inv_mul 1) 0
  refine ⟨?_, ?_⟩
  · rw [hmul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hAC0, hAC1]
    linear_combination s * hid0
  · rw [hmul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hAC0, hAC1]
    linear_combination s * hid1

private lemma exists_conj_shear_of_det_one_trace_two {A : GL (Fin 2) ℤ}
    (hdet : A.val.det = 1) (htr : A.val.trace = 2) (hAne : A ≠ 1) :
    ∃ (C : GL (Fin 2) ℤ) (m : ℤ), m ≠ 0 ∧ (C⁻¹ * A * C).val = !![1, m; 0, 1] := by
  have hch := gl2_cayley_hamilton A
  have hnilp : (A.val - 1) * (A.val - 1) = 0 := by
    have heq : (A.val - 1) * (A.val - 1) = A.val ^ 2 - (2 : ℤ) • A.val + (1 : ℤ) • 1 := by
      ext i j
      simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> ring
    rw [heq, ← htr, ← hdet]
    exact hch
  have hcol : ∀ j : Fin 2,
      A.val 0 0 * (A.val - 1) 0 j + A.val 0 1 * (A.val - 1) 1 j = (A.val - 1) 0 j ∧
      A.val 1 0 * (A.val - 1) 0 j + A.val 1 1 * (A.val - 1) 1 j = (A.val - 1) 1 j := by
    intro j
    constructor
    · have hij := congrFun (congrFun hnilp 0) j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at hij
      simp only [Matrix.sub_apply, Matrix.one_apply] at hij ⊢
      fin_cases j <;> simp at hij ⊢ <;> linarith
    · have hij := congrFun (congrFun hnilp 1) j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at hij
      simp only [Matrix.sub_apply, Matrix.one_apply] at hij ⊢
      fin_cases j <;> simp at hij ⊢ <;> linarith
  have hex : ∃ u0 u1 : ℤ, (u0 ≠ 0 ∨ u1 ≠ 0) ∧
      A.val 0 0 * u0 + A.val 0 1 * u1 = 1 * u0 ∧ A.val 1 0 * u0 + A.val 1 1 * u1 = 1 * u1 := by
    by_cases hc0 : (A.val - 1) 0 0 ≠ 0 ∨ (A.val - 1) 1 0 ≠ 0
    · simpa using ⟨_, _, hc0, hcol 0⟩
    · have hc1 : (A.val - 1) 0 1 ≠ 0 ∨ (A.val - 1) 1 1 ≠ 0 := by
        push Not at hc0
        by_contra h1
        push Not at h1
        apply hAne
        ext i j
        have hij : (A.val - 1) i j = 0 := by
          fin_cases i <;> fin_cases j <;> [exact hc0.1; exact h1.1; exact hc0.2; exact h1.2]
        rw [Matrix.sub_apply] at hij
        exact eq_of_sub_eq_zero hij
      simpa using ⟨_, _, hc1, hcol 1⟩
  obtain ⟨u0, u1, hu, he0, he1⟩ := hex
  obtain ⟨x, y, g, C, _, hx, hy, hC0, hC1⟩ := car_exists_primitive_basis_matrix u0 u1 hu
  have hgne : (g : ℤ) ≠ 0 := by omega
  have he0' : A.val 0 0 * x + A.val 0 1 * y = 1 * x := by
    apply mul_right_cancel₀ hgne
    linear_combination he0 - A.val 0 0 * hx - A.val 0 1 * hy + 1 * hx
  have he1' : A.val 1 0 * x + A.val 1 1 * y = 1 * y := by
    apply mul_right_cancel₀ hgne
    linear_combination he1 - A.val 1 0 * hx - A.val 1 1 * hy + 1 * hy
  obtain ⟨hB00, hB10⟩ := car_conj_col_of_eigenvector hC0 hC1 he0' he1'
  let B := C⁻¹ * A * C
  have hBdet : B.val.det = 1 := by
    change (C⁻¹ * A * C).val.det = 1
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, C.inv_mul, Matrix.det_one, one_mul, hdet]
  have hB11 : B.val 1 1 = 1 := by
    rw [Matrix.det_fin_two] at hBdet
    change B.val 0 0 * B.val 1 1 - B.val 0 1 * B.val 1 0 = 1 at hBdet
    rw [hB00, hB10] at hBdet
    linarith
  have hm_ne : B.val 0 1 ≠ 0 := by
    intro hm0
    apply hAne
    have hB1 : B = 1 := by
      apply Units.ext
      ext i j
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simpa [B] using hB00
      · simpa [B] using hm0
      · simpa [B] using hB10
      · simpa [B] using hB11
    calc A = C * B * C⁻¹ := by simp [B, mul_assoc]
      _ = 1 := by rw [hB1, mul_one, mul_inv_cancel]
  refine ⟨C, B.val 0 1, hm_ne, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B, hB00, hB10, hB11]

private lemma affTorus_isStronglyRealElem_shear {B : GL (Fin 2) ℤ} {m : ℤ}
    (hm : m ≠ 0) (hB : B.val = !![1, m; 0, 1]) (c : Torus2) :
    Group.IsStronglyRealElem (mkAff B c) := by
  let z : UnitAddCircle := -(2 • c 0 - m • c 1)
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective z
  let r1 : UnitAddCircle := ((t / (m : ℝ) : ℝ) : UnitAddCircle)
  let r : Torus2 := ![0, r1]
  have hm_real : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hmr1 : m • r1 = z := by
    dsimp only [r1]
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ t hm_real, ht]
  have hRefl_val : matRefl.val = !![1, 0; 0, -1] := by
    rw [matRefl_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hRBR : matRefl * B * matRefl⁻¹ = B⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply Units.ext
    rw [matRefl_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Units.val_mul, hRefl_val, hB, Matrix.mul_apply, Fin.sum_univ_two]
  have hBR_mat : B.val * matRefl.val + 1 = !![2, -m; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hB, hRefl_val]
  have hB_sub : B.val - 1 = !![0, m; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hB]
  refine ⟨mkAff matRefl r, ?_, ?_⟩
  · rw [affTorus_sq_eq_one_iff]
    refine ⟨matRefl_sq, ?_⟩
    ext i
    fin_cases i <;> simp [r, hRefl_val, Fin.sum_univ_two]
  · rw [conj_mkAff, mkAff_inv]
    apply affTorus_ext <;> simp only [affLinear_mkAff, affTrans_mkAff]
    · exact hRBR
    · rw [affine_rev_congruence_iff hRBR, hBR_mat, hB_sub]
      ext i
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [Pi.add_apply, Pi.zero_apply, matAct_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, r, hmr1, neg_zsmul, zero_zsmul, zero_add]
        simp only [z]
        abel
      · simp [matAct_apply, Fin.sum_univ_two]

/-- Every affine toral automorphism with parabolic linear part is strongly reversible in `AffTorus`.
-/
theorem affTorus_isStronglyRealElem_of_isParabolic {A : GL (Fin 2) ℤ} (h : IsParabolic A)
    (a : Torus2) :
    Group.IsStronglyRealElem (mkAff A a) := by
  by_cases hdet : (A.val - 1).det = 0
  · by_cases hAne : A = 1
    · subst hAne
      exact affTorus_isStronglyRealElem_of_sq_eq_one (one_pow 2) a
    · obtain ⟨hAdet, _⟩ := (isParabolic_iff A).mp h
      have htr2 : A.val.trace = 2 := by
        have hd := det_sub_one_eq A
        omega
      obtain ⟨C, m, hm, hB⟩ := exists_conj_shear_of_det_one_trace_two hAdet htr2 hAne
      let B := C⁻¹ * A * C
      let c : Torus2 := matAct C⁻¹.val a
      have hconj_eq : (mkAff C 0)⁻¹ * mkAff A a * ((mkAff C 0)⁻¹)⁻¹ = mkAff B c := by
        rw [inv_inv, inv_conj_mkAff, matAct_map_zero, zero_add, matAct_map_zero, sub_zero]
      rw [← Group.isStronglyRealElem_conj_iff (mkAff C 0)⁻¹ (mkAff A a), hconj_eq]
      exact affTorus_isStronglyRealElem_shear hm hB c
  · obtain ⟨R, hRsq, hRA⟩ := gl2Z_isStronglyRealElem_of_isParabolic h
    obtain ⟨r, hr2, hr⟩ := exists_strong_reverser_of_det_sub_one_ne_zero hdet hRsq hRA a
    exact ⟨mkAff R r, hr2, hr⟩

private lemma sq_eq_one_of_det_neg_one_det_sub_one_eq_zero {A : GL (Fin 2) ℤ}
    (hAdet : A.val.det = -1) (hdet : (A.val - 1).det = 0) : A ^ 2 = 1 := by
  have htr : A.val.trace = 0 := by
    have hd := det_sub_one_eq A
    omega
  have hch := gl2_cayley_hamilton A
  rw [htr, zero_smul, sub_zero, hAdet] at hch
  ext i j
  have hij := congrFun (congrFun hch i) j
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

/-- Whenever `1` is an eigenvalue of `A : GL (Fin 2) ℤ` (`(A.val - 1).det = 0`), every affine
toral automorphism `mkAff A a` is strongly reversible in `AffTorus`. -/
theorem affTorus_isStronglyRealElem_of_det_sub_one_eq_zero {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det = 0) (a : Torus2) :
    Group.IsStronglyRealElem (mkAff A a) := by
  rcases gl2_det_eq_one_or_neg_one A with hAdet | hAdet
  · have htr : A.val.trace = 2 := by
      have hd := det_sub_one_eq A
      omega
    exact affTorus_isStronglyRealElem_of_isParabolic
      ((isParabolic_iff A).mpr ⟨hAdet, Or.inl htr⟩) a
  · exact affTorus_isStronglyRealElem_of_sq_eq_one
      (sq_eq_one_of_det_neg_one_det_sub_one_eq_zero hAdet hdet) a

private lemma gl2Z_isStronglyRealElem_of_det_sub_one_eq_zero {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det = 0) :
    Group.IsStronglyRealElem A := by
  rcases gl2_det_eq_one_or_neg_one A with hAdet | hAdet
  · have htr : A.val.trace = 2 := by
      have hd := det_sub_one_eq A
      omega
    exact gl2Z_isStronglyRealElem_of_isParabolic
      ((isParabolic_iff A).mpr ⟨hAdet, Or.inl htr⟩)
  · exact Group.isStronglyRealElem_of_sq_eq_one
      (sq_eq_one_of_det_neg_one_det_sub_one_eq_zero hAdet hdet)

/-- For every `A : GL (Fin 2) ℤ` and `a : Torus2`, `mkAff A a` is reversible in `AffTorus` if and
only if `A` is reversible in `GL (Fin 2) ℤ`. -/
theorem affTorus_isRealElem_iff_gl2Z (A : GL (Fin 2) ℤ) (a : Torus2) :
    Group.IsRealElem (mkAff A a) ↔ Group.IsRealElem A := by
  by_cases hdet : (A.val - 1).det = 0
  · constructor
    · intro _
      exact (gl2Z_isStronglyRealElem_of_det_sub_one_eq_zero hdet).isRealElem
    · intro _
      exact (affTorus_isStronglyRealElem_of_det_sub_one_eq_zero hdet a).isRealElem
  · exact affTorus_isRealElem_iff_of_det_sub_one_ne_zero hdet a

/-- For every `A : GL (Fin 2) ℤ` and `a : Torus2`, `mkAff A a` is strongly reversible in
`AffTorus` if and only if `A` is strongly reversible in `GL (Fin 2) ℤ`. -/
theorem affTorus_isStronglyRealElem_iff_gl2Z (A : GL (Fin 2) ℤ) (a : Torus2) :
    Group.IsStronglyRealElem (mkAff A a) ↔ Group.IsStronglyRealElem A := by
  by_cases hdet : (A.val - 1).det = 0
  · constructor
    · intro _
      exact gl2Z_isStronglyRealElem_of_det_sub_one_eq_zero hdet
    · intro _
      exact affTorus_isStronglyRealElem_of_det_sub_one_eq_zero hdet a
  · constructor
    · rintro ⟨g, hg2, hg⟩
      refine ⟨affLinear g, ?_, ?_⟩
      · have hlin := congrArg affLinear hg2
        rw [sq, affLinear_mul, affLinear_one, ← sq] at hlin
        exact hlin
      · have hlin := congrArg affLinear hg
        rw [affLinear_mul, affLinear_mul, affLinear_inv, affLinear_inv, affLinear_mkAff] at hlin
        exact hlin
    · rintro ⟨R, hR2, hR⟩
      obtain ⟨r, hr2, hr⟩ := exists_strong_reverser_of_det_sub_one_ne_zero hdet hR2 hR a
      exact ⟨mkAff R r, hr2, hr⟩

/-- Existential involutory-reverser characterization of strong reversibility in `AffTorus`:
`mkAff A a` is strongly reversible iff `A` is strongly reversible in `GL (Fin 2) ℤ` and admits an
involutory reverser `R` with `matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1))`. -/
theorem affTorus_isStronglyRealElem_iff_exists (A : GL (Fin 2) ℤ) (a : Torus2) :
    Group.IsStronglyRealElem (mkAff A a) ↔
      Group.IsStronglyRealElem A ∧
        ∃ R : GL (Fin 2) ℤ, R ^ 2 = 1 ∧ R * A * R⁻¹ = A⁻¹ ∧
          matAct (A.val * R.val + 1) a ∈ Set.range (matAct (A.val - 1)) := by
  constructor
  · intro hs
    refine ⟨(affTorus_isStronglyRealElem_iff_gl2Z A a).mp hs, ?_⟩
    obtain ⟨g, hg2, hg⟩ := hs
    let R := affLinear g
    let r := affTrans g
    have hg_sq : (mkAff R r) ^ 2 = 1 := by rwa [mkAff_affLinear_affTrans]
    have hg_conj : mkAff R r * mkAff A a * (mkAff R r)⁻¹ = (mkAff A a)⁻¹ := by
      rwa [mkAff_affLinear_affTrans]
    obtain ⟨hR2, _⟩ := (affTorus_sq_eq_one_iff R r).mp hg_sq
    rw [conj_mkAff, mkAff_inv] at hg_conj
    have hRA : R * A * R⁻¹ = A⁻¹ := congrArg affLinear hg_conj
    have htrans := (affine_rev_congruence_iff hRA a r).mp (congrArg affTrans hg_conj)
    refine ⟨R, hR2, hRA, -r, ?_⟩
    rw [matAct_neg]
    exact (eq_neg_of_add_eq_zero_left htrans).symm
  · rintro ⟨hs, _⟩
    exact (affTorus_isStronglyRealElem_iff_gl2Z A a).mpr hs

end Papers.arxiv_2601_15827
