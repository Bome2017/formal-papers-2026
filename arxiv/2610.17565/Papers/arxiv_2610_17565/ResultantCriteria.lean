module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Yiming Liu, Yilun Tang, "On
   the Real Waring Rank of a Biharmonic Form", arXiv:2610.17565,
   https://arxiv.org/abs/2610.17565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.CohnDerivative
public import Papers.arxiv_2610_17565.ApolarReduction
public import Papers.arxiv_2610_17565.CycloidTopology

import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Characteristic Polynomials and Conjugate-Reciprocal Resultant Criteria

Formalizes Section 4.1 (`P_{r,T}`, `Q_{r,T}`, `Remark 4.1`, `Lemma 4.2`, and `Lemma 4.3`) of
*On the Real Waring Rank of a Biharmonic Form* (`arXiv:2610.17565`,
`documents/section-04.tex`) under standard Lean axioms.

## Main declarations

- `polyP`, `polyQ`, `conjRecipP`, `conjRecipQ`, `polyResP`, `polyResQ` and their degree,
  evaluation, and reality properties.
- Boundary and winding-number root-count characterizations (`Remark 4.1`):
  `mem_epicycloidCurve_iff_exists_norm_eq_one_isRoot_polyP`,
  `mem_hypocycloidCurve_iff_exists_norm_eq_one_isRoot_polyQ`,
  `mem_jordanInside_epicycloidCurve_iff_exists_root_ball`,
  `mem_jordanInside_hypocycloidCurve_iff_all_roots_ball`.
- Conjugate-reciprocal properties (`Lemma 4.2`) and exact resultant sign criteria (`Lemma 4.3`):
  `polyResP_zero`, `polyResQ_zero`, `polyResP_eq_zero_iff_mem_epicycloidCurve`,
  `polyResQ_eq_zero_iff_mem_hypocycloidCurve`, `polyResP_pos_iff_mem_jordanInside`,
  `polyResQ_pos_iff_mem_jordanInside`, and full trichotomies.

## Source correspondence

`documents/section-04.tex` (`arXiv:2610.17565`):
- Section 4.1 definitions and boundary circle characterization: `polyP`, `polyQ`, `conjRecipP`,
  `conjRecipQ`, `polyResP`, `polyResQ`,
  `mem_epicycloidCurve_iff_exists_norm_eq_one_isRoot_polyP`,
  `mem_hypocycloidCurve_iff_exists_norm_eq_one_isRoot_polyQ`.
- `\label{remark:crit-windnum}`: `windingNumber_epicycloidParam_eq_unitCircle_polyP`,
  `windingNumber_hypocycloidParam_eq_unitCircle_polyQ`,
  `mem_jordanInside_epicycloidCurve_iff_exists_root_ball`,
  `mem_jordanInside_hypocycloidCurve_iff_all_roots_ball`.
- `\label{lemma:properties-crp}`: `rootMultiplicity_conjReverse_inv_star_eq`,
  `isRoot_conjReverse_inv_star_iff`, `im_resultant_conjReverse_eq_zero`.
- `\label{lemma:resultant-crit}`: `polyResP_zero`, `polyResQ_zero`,
  `polyResP_eq_zero_iff_mem_epicycloidCurve`, `polyResQ_eq_zero_iff_mem_hypocycloidCurve`,
  `polyResP_pos_iff_mem_jordanInside`, `polyResQ_pos_iff_mem_jordanInside`, and sign equivalences.
-/

public section

namespace Papers.arxiv_2610_17565

open Filter Function Metric Set
open scoped Polynomial

/-! ### 1. Characteristic Polynomials and Conjugate-Reciprocal Resultants -/

section CharacteristicPolynomials

/-- The characteristic polynomial `P_{r, T}(u) = u^{r + 1} - (r + 1) u + T`. -/
noncomputable def polyP (r : ℕ) (T : ℂ) : ℂ[X] :=
  Polynomial.X ^ (r + 1) - Polynomial.C ((r : ℂ) + 1) * Polynomial.X + Polynomial.C T

/-- The characteristic polynomial `Q_{r, T}(u) = (r - 1) u^r - T u^{r - 1} + 1`. -/
noncomputable def polyQ (r : ℕ) (T : ℂ) : ℂ[X] :=
  Polynomial.C ((r : ℂ) - 1) * Polynomial.X ^ r - Polynomial.C T * Polynomial.X ^ (r - 1) + 1

/-- The degree-`(r + 1)` conjugate-reciprocal polynomial `P_{r, T}^#`. -/
noncomputable def conjRecipP (r : ℕ) (T : ℂ) : ℂ[X] :=
  (polyP r T).conjReverse (r + 1)

/-- The degree-`r` conjugate-reciprocal polynomial `Q_{r, T}^#`. -/
noncomputable def conjRecipQ (r : ℕ) (T : ℂ) : ℂ[X] :=
  (polyQ r T).conjReverse r

/-- The real resultant `Res(P_{r, T}, P_{r, T}^#)` in formal degree `r + 1`. -/
noncomputable def polyResP (r : ℕ) (T : ℂ) : ℝ :=
  ((polyP r T).resultant (conjRecipP r T) (r + 1) (r + 1)).re

/-- The real resultant `Res(Q_{r, T}, Q_{r, T}^#)` in formal degree `r`. -/
noncomputable def polyResQ (r : ℕ) (T : ℂ) : ℝ :=
  ((polyQ r T).resultant (conjRecipQ r T) r r).re

/-- Definitional expansion of `polyP`. -/
theorem polyP_def (r : ℕ) (T : ℂ) :
    polyP r T =
      Polynomial.X ^ (r + 1) - Polynomial.C ((r : ℂ) + 1) * Polynomial.X + Polynomial.C T := by
  rw [polyP]

/-- Definitional expansion of `polyQ`. -/
theorem polyQ_def (r : ℕ) (T : ℂ) :
    polyQ r T =
      Polynomial.C ((r : ℂ) - 1) * Polynomial.X ^ r -
        Polynomial.C T * Polynomial.X ^ (r - 1) + 1 := by
  rw [polyQ]

/-- Definitional expansion of `conjRecipP`. -/
theorem conjRecipP_def (r : ℕ) (T : ℂ) :
    conjRecipP r T = (polyP r T).conjReverse (r + 1) := by
  rw [conjRecipP]

/-- Definitional expansion of `conjRecipQ`. -/
theorem conjRecipQ_def (r : ℕ) (T : ℂ) :
    conjRecipQ r T = (polyQ r T).conjReverse r := by
  rw [conjRecipQ]

/-- Definitional expansion of `polyResP`. -/
theorem polyResP_def (r : ℕ) (T : ℂ) :
    polyResP r T = ((polyP r T).resultant (conjRecipP r T) (r + 1) (r + 1)).re := by
  rw [polyResP]

/-- Definitional expansion of `polyResQ`. -/
theorem polyResQ_def (r : ℕ) (T : ℂ) :
    polyResQ r T = ((polyQ r T).resultant (conjRecipQ r T) r r).re := by
  rw [polyResQ]

/-- Evaluation of `polyP r T` at `u : ℂ`. -/
@[simp, grind =]
theorem eval_polyP (r : ℕ) (T u : ℂ) :
    (polyP r T).eval u = u ^ (r + 1) - ((r : ℂ) + 1) * u + T := by
  simp [polyP_def]

/-- Evaluation of `polyQ r T` at `u : ℂ`. -/
@[simp, grind =]
theorem eval_polyQ (r : ℕ) (T u : ℂ) :
    (polyQ r T).eval u = ((r : ℂ) - 1) * u ^ r - T * u ^ (r - 1) + 1 := by
  simp [polyQ_def]

/-- Explicit formula for `conjRecipP r T` when `1 ≤ r`. -/
theorem conjRecipP_eq {r : ℕ} (hr : 1 ≤ r) (T : ℂ) :
    conjRecipP r T =
      Polynomial.C (star T) * Polynomial.X ^ (r + 1) -
        Polynomial.C ((r : ℂ) + 1) * Polynomial.X ^ r + 1 := by
  rw [conjRecipP_def, polyP_def, Polynomial.conjReverse_add, Polynomial.conjReverse_sub,
    Polynomial.conjReverse_X_pow le_rfl, Nat.sub_self, pow_zero,
    Polynomial.conjReverse_C_mul, ← pow_one (Polynomial.X : ℂ[X]),
    Polynomial.conjReverse_X_pow (by omega), Nat.add_sub_cancel, Polynomial.conjReverse_C,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  have hr_conj : starRingEnd ℂ ((r : ℂ) + 1) = (r : ℂ) + 1 := by simp
  rw [hr_conj, show starRingEnd ℂ T = star T by rfl]
  ring

/-- Explicit formula for `conjRecipQ r T` when `2 ≤ r`. -/
theorem conjRecipQ_eq {r : ℕ} (hr : 2 ≤ r) (T : ℂ) :
    conjRecipQ r T =
      Polynomial.X ^ r - Polynomial.C (star T) * Polynomial.X + Polynomial.C ((r : ℂ) - 1) := by
  rw [conjRecipQ_def, polyQ_def, Polynomial.conjReverse_add, Polynomial.conjReverse_sub,
    Polynomial.conjReverse_C_mul, Polynomial.conjReverse_X_pow le_rfl, Nat.sub_self, pow_zero,
    mul_one, Polynomial.conjReverse_C_mul, Polynomial.conjReverse_X_pow (by omega),
    show r - (r - 1) = 1 by omega, pow_one, Polynomial.conjReverse_one]
  have hr_conj : starRingEnd ℂ ((r : ℂ) - 1) = (r : ℂ) - 1 := by simp
  rw [hr_conj, show starRingEnd ℂ T = star T by rfl]
  ring

/-- `polyP r T` is monic whenever `1 ≤ r`. -/
theorem monic_polyP {r : ℕ} (hr : 1 ≤ r) (T : ℂ) : (polyP r T).Monic := by
  rw [show polyP r T =
      Polynomial.X ^ (r + 1) - (Polynomial.C ((r : ℂ) + 1) * Polynomial.X - Polynomial.C T) by
    rw [polyP_def]; ring]
  refine Polynomial.monic_X_pow_sub ?_
  have h1 : (Polynomial.C ((r : ℂ) + 1) * Polynomial.X - Polynomial.C T).degree ≤ 1 := by
    refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.degree_C_mul_X_le _).trans (by exact_mod_cast le_rfl)
    · exact Polynomial.degree_C_le.trans (by norm_num)
  exact h1.trans_lt (by exact_mod_cast (by omega : 1 < r + 1))

/-- Natural degree of `polyP r T` when `1 ≤ r`. -/
theorem natDegree_polyP {r : ℕ} (hr : 1 ≤ r) (T : ℂ) : (polyP r T).natDegree = r + 1 := by
  rw [show polyP r T =
      Polynomial.X ^ (r + 1) - (Polynomial.C ((r : ℂ) + 1) * Polynomial.X - Polynomial.C T) by
    rw [polyP_def]; ring]
  have hlt : (Polynomial.C ((r : ℂ) + 1) * Polynomial.X - Polynomial.C T).natDegree <
      (Polynomial.X ^ (r + 1) : ℂ[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have h1 : (Polynomial.C ((r : ℂ) + 1) * Polynomial.X).natDegree ≤ 1 := by
      simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le ((r : ℂ) + 1) 1
    have h2 : (Polynomial.C T).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
    exact ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)).trans_lt (by omega)
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- Leading coefficient of `polyP r T` when `1 ≤ r`. -/
theorem leadingCoeff_polyP {r : ℕ} (hr : 1 ≤ r) (T : ℂ) : (polyP r T).leadingCoeff = 1 :=
  (monic_polyP hr T).leadingCoeff

/-- `polyP r T` is nonzero whenever `1 ≤ r`. -/
theorem polyP_ne_zero {r : ℕ} (hr : 1 ≤ r) (T : ℂ) : polyP r T ≠ 0 :=
  (monic_polyP hr T).ne_zero

/-- Leading degree-`r` term of `polyQ r T` when `2 ≤ r`. -/
theorem natDegree_polyQ {r : ℕ} (hr : 2 ≤ r) (T : ℂ) : (polyQ r T).natDegree = r := by
  have hrc : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : r ≠ 1))
  rw [show polyQ r T = Polynomial.C ((r : ℂ) - 1) * Polynomial.X ^ r +
      (1 - Polynomial.C T * Polynomial.X ^ (r - 1)) by rw [polyQ_def]; ring]
  have hlt : (1 - Polynomial.C T * Polynomial.X ^ (r - 1)).natDegree <
      (Polynomial.C ((r : ℂ) - 1) * Polynomial.X ^ r).natDegree := by
    rw [Polynomial.natDegree_C_mul_X_pow r _ hrc]
    have hle : (1 - Polynomial.C T * Polynomial.X ^ (r - 1)).natDegree ≤ r - 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        (Polynomial.natDegree_C_mul_X_pow_le _ _))
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
    Polynomial.natDegree_C_mul_X_pow r _ hrc]

/-- Leading coefficient of `polyQ r T` when `2 ≤ r`. -/
theorem leadingCoeff_polyQ {r : ℕ} (hr : 2 ≤ r) (T : ℂ) :
    (polyQ r T).leadingCoeff = (r : ℂ) - 1 := by
  have hrc : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : r ≠ 1))
  rw [show polyQ r T = Polynomial.C ((r : ℂ) - 1) * Polynomial.X ^ r +
      (1 - Polynomial.C T * Polynomial.X ^ (r - 1)) by rw [polyQ_def]; ring]
  have hlt : (1 - Polynomial.C T * Polynomial.X ^ (r - 1)).degree <
      (Polynomial.C ((r : ℂ) - 1) * Polynomial.X ^ r).degree := by
    rw [Polynomial.degree_C_mul_X_pow r hrc]
    have hle : (1 - Polynomial.C T * Polynomial.X ^ (r - 1)).degree ≤ ↑(r - 1) :=
      (Polynomial.degree_sub_le _ _).trans (max_le (Polynomial.degree_one_le.trans (by simp))
        (Polynomial.degree_C_mul_X_pow_le _ _))
    exact hle.trans_lt (by exact_mod_cast (by omega : r - 1 < r))
  rw [Polynomial.leadingCoeff_add_of_degree_lt' hlt, Polynomial.leadingCoeff_C_mul_X_pow]

/-- `polyQ r T` is nonzero whenever `2 ≤ r`. -/
theorem polyQ_ne_zero {r : ℕ} (hr : 2 ≤ r) (T : ℂ) : polyQ r T ≠ 0 := by
  intro h0
  have h := leadingCoeff_polyQ hr T
  rw [h0, Polynomial.leadingCoeff_zero] at h
  exact sub_ne_zero.mpr (by exact_mod_cast (by omega : r ≠ 1)) h.symm

/-- Degree-`(r + 1)` resultant of `polyP r T` and `conjRecipP r T` equals `(polyResP r T : ℂ)`. -/
theorem polyResP_ofReal (r : ℕ) (T : ℂ) :
    (polyP r T).resultant (conjRecipP r T) (r + 1) (r + 1) = (polyResP r T : ℂ) := by
  rw [polyResP_def]
  exact Complex.ext rfl (Polynomial.im_resultant_conjReverse_eq_zero (polyP r T) (r + 1))

/-- Unparameterized resultant `(polyP r T).resultant (conjRecipP r T)` equals `(polyResP r T : ℂ)`
for `1 ≤ r`. -/
theorem resultant_polyP_conjRecipP {r : ℕ} (hr : 1 ≤ r) (T : ℂ) :
    (polyP r T).resultant (conjRecipP r T) = (polyResP r T : ℂ) := by
  rw [← polyResP_ofReal]
  have hle : (conjRecipP r T).natDegree ≤ r + 1 :=
    Polynomial.natDegree_conjReverse_le (r + 1) (polyP r T)
  have hadd := Polynomial.resultant_add_right_deg
    (f := polyP r T) (g := conjRecipP r T) (m := r + 1) (n := (conjRecipP r T).natDegree)
    (r + 1 - (conjRecipP r T).natDegree) le_rfl
  rw [Nat.add_sub_of_le hle, ← natDegree_polyP hr T, ← Polynomial.leadingCoeff,
    leadingCoeff_polyP hr T, one_pow, one_mul, natDegree_polyP hr T] at hadd
  change (polyP r T).resultant (conjRecipP r T) (polyP r T).natDegree
    (conjRecipP r T).natDegree = _
  rw [natDegree_polyP hr T, hadd]

/-- Degree-`r` resultant of `polyQ r T` and `conjRecipQ r T` equals `(polyResQ r T : ℂ)`. -/
theorem polyResQ_ofReal (r : ℕ) (T : ℂ) :
    (polyQ r T).resultant (conjRecipQ r T) r r = (polyResQ r T : ℂ) := by
  rw [polyResQ_def]
  exact Complex.ext rfl (Polynomial.im_resultant_conjReverse_eq_zero (polyQ r T) r)

/-- Unparameterized resultant `(polyQ r T).resultant (conjRecipQ r T)` equals `(polyResQ r T : ℂ)`
for `2 ≤ r`. -/
theorem resultant_polyQ_conjRecipQ {r : ℕ} (hr : 2 ≤ r) (T : ℂ) :
    (polyQ r T).resultant (conjRecipQ r T) = (polyResQ r T : ℂ) := by
  have h0 : (polyQ r T).coeff 0 ≠ 0 := by
    rw [polyQ_def, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    norm_num
  have hcr : (conjRecipQ r T).natDegree = r :=
    Polynomial.natDegree_conjReverse_eq_of_coeff_zero_ne_zero h0
  rw [← polyResQ_ofReal r T]
  change (polyQ r T).resultant (conjRecipQ r T) (polyQ r T).natDegree
    (conjRecipQ r T).natDegree = _
  rw [natDegree_polyQ hr T, hcr]

end CharacteristicPolynomials

/-! ### 2. Boundary Curves and Winding-Number Root Counts (Remark 4.1) -/

section WindingRootCounts

private lemma exp_I_arg_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * Complex.arg z) = z := by
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  simpa [c, Circle.coe_exp, mul_comm] using congrArg Subtype.val (Circle.exp_arg c)

/-- `T` lies on `epicycloidCurve r` iff `polyP r T` has a root on the unit circle. -/
theorem mem_epicycloidCurve_iff_exists_norm_eq_one_isRoot_polyP (r : ℕ) (T : ℂ) :
    T ∈ epicycloidCurve r ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ (polyP r T).IsRoot u := by
  rw [mem_epicycloidCurve_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Complex.exp (Complex.I * t), Complex.norm_exp_I_mul_ofReal t, ?_⟩
    rw [Polynomial.IsRoot.def, eval_polyP, ← Complex.exp_nat_mul]
    have hexp : ((r + 1 : ℕ) : ℂ) * (Complex.I * t) = Complex.I * ((r : ℂ) + 1) * t := by
      push_cast; ring
    rw [hexp]; ring
  · rintro ⟨u, hu, hroot⟩
    refine ⟨Complex.arg u, ?_⟩
    rw [Polynomial.IsRoot.def, eval_polyP] at hroot
    have hpow : Complex.exp (Complex.I * ((r : ℂ) + 1) * Complex.arg u) = u ^ (r + 1) := by
      rw [show Complex.I * ((r : ℂ) + 1) * Complex.arg u =
        ((r + 1 : ℕ) : ℂ) * (Complex.I * Complex.arg u) by push_cast; ring,
        Complex.exp_nat_mul, exp_I_arg_eq_of_norm_eq_one hu]
    rw [hpow, exp_I_arg_eq_of_norm_eq_one hu]
    linear_combination -hroot

/-- For `1 ≤ r`, `T` lies on `hypocycloidCurve r` iff `polyQ r T` has a root on the unit circle. -/
theorem mem_hypocycloidCurve_iff_exists_norm_eq_one_isRoot_polyQ {r : ℕ} (hr : 1 ≤ r) (T : ℂ) :
    T ∈ hypocycloidCurve r ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ (polyQ r T).IsRoot u := by
  rw [mem_hypocycloidCurve_iff]
  constructor
  · rintro ⟨t, rfl⟩
    let u : ℂ := Complex.exp (Complex.I * t)
    have hu0 : u ≠ 0 := Complex.exp_ne_zero _
    refine ⟨u, Complex.norm_exp_I_mul_ofReal t, ?_⟩
    rw [Polynomial.IsRoot.def, eval_polyQ]
    have h1 : Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * t)) * u ^ (r - 1) = 1 := by
      dsimp only [u]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add,
        show -(Complex.I * ((r - 1 : ℕ) : ℂ) * t) + ↑(r - 1) * (Complex.I * t) = 0 by ring,
        Complex.exp_zero]
    have hpow : u ^ r = u * u ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    rw [hpow]
    linear_combination -h1
  · rintro ⟨u, hu, hroot⟩
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
    refine ⟨Complex.arg u, ?_⟩
    rw [Polynomial.IsRoot.def, eval_polyQ] at hroot
    have hpow : u ^ r = u * u ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    have hinv : Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * Complex.arg u)) =
        (u ^ (r - 1))⁻¹ := by
      rw [Complex.exp_neg, show Complex.I * ((r - 1 : ℕ) : ℂ) * Complex.arg u =
        ((r - 1 : ℕ) : ℂ) * (Complex.I * Complex.arg u) by ring,
        Complex.exp_nat_mul, exp_I_arg_eq_of_norm_eq_one hu]
    rw [exp_I_arg_eq_of_norm_eq_one hu, hinv]
    apply mul_right_cancel₀ (pow_ne_zero (r - 1) hu0)
    rw [add_mul, inv_mul_cancel₀ (pow_ne_zero (r - 1) hu0)]
    rw [hpow] at hroot
    linear_combination hroot

/-- Winding number of `epicycloidParam r` about `T` equals the unit-circle winding number of
`polyP r T` about `0`. -/
theorem windingNumber_epicycloidParam_eq_unitCircle_polyP (r : ℕ) (T : ℂ) :
    TauCeti.Contour.windingNumber (epicycloidParam r) (-Real.pi) Real.pi T =
      Complex.unitCircleWindingNumber (fun u ↦ (polyP r T).eval u) 0 := by
  simpa [eval_polyP] using windingNumber_epicycloidParam_eq_unitCircle r T

/-- For `1 ≤ r` and `T ∉ hypocycloidCurve r`, the winding number of `hypocycloidParam r` about `T`
equals the unit-circle winding number of `polyQ r T` about `0` minus `r - 1`. -/
theorem windingNumber_hypocycloidParam_eq_unitCircle_polyQ {r : ℕ} (hr : 1 ≤ r) {T : ℂ}
    (hT : T ∉ hypocycloidCurve r) :
    TauCeti.Contour.windingNumber (hypocycloidParam r) (-Real.pi) Real.pi T =
      Complex.unitCircleWindingNumber (fun u ↦ (polyQ r T).eval u) 0 - ((r - 1 : ℕ) : ℂ) := by
  have h := unitCircleWindingNumber_hypocycloidPoly_eq hr hT
  simp_rw [← eval_polyQ] at h
  linear_combination -h

private lemma card_roots_ball_of_unitCircleWinding {p : ℂ[X]} (hp : p ≠ 0)
    (hoff : (0 : ℂ) ∉ (fun u : ℂ ↦ p.eval u) '' sphere (0 : ℂ) 1) {n : ℕ}
    (hwind : Complex.unitCircleWindingNumber (fun u ↦ p.eval u) 0 = n) :
    (p.roots.filter fun z : ℂ ↦ ‖z‖ < 1).card = n := by
  have han : AnalyticOnNhd ℂ (fun u : ℂ ↦ p.eval u) (closedBall (0 : ℂ) 1) :=
    (AnalyticOnNhd.eval_polynomial p).mono (subset_univ _)
  rw [Complex.unitCircleWindingNumber_eq_finsum_analyticOrderNatAt han hoff] at hwind
  simp only [sub_zero] at hwind
  rw [Polynomial.finsum_analyticOrderNatAt_eval_ball hp 0 1] at hwind
  have hcard : (p.roots.filter fun z : ℂ ↦ dist z 0 < 1).card = n :=
    Nat.cast_injective (R := ℂ) (by simpa using hwind)
  rwa [show (p.roots.filter fun z : ℂ ↦ ‖z‖ < 1) = p.roots.filter fun z : ℂ ↦ dist z 0 < 1 from
    Multiset.filter_congr fun _ _ ↦ by simp [dist_zero_right]]

private lemma notMem_epicycloidCurve_of_exists_root_ball {r : ℕ} (hr : 1 ≤ r) {T : ℂ}
    (hex : ∃ u ∈ Metric.ball (0 : ℂ) 1, (polyP r T).IsRoot u) :
    T ∉ epicycloidCurve r := by
  rintro hcurve
  obtain ⟨u, hu_ball, hu_root⟩ := hex
  obtain ⟨v, hv_norm, hv_root⟩ :=
    (mem_epicycloidCurve_iff_exists_norm_eq_one_isRoot_polyP r T).mp hcurve
  rw [Metric.mem_ball, dist_zero_right] at hu_ball
  have hne : v ≠ u := fun h ↦ by subst h; linarith
  rw [Polynomial.IsRoot.def, eval_polyP] at hu_root hv_root
  have hsum : ∑ k ∈ Finset.range (r + 1), v ^ k * u ^ (r - k) = ((r : ℂ) + 1) :=
    mul_right_cancel₀ (sub_ne_zero.mpr hne) (by
      simpa only [Nat.add_sub_cancel] using (geom_sum₂_mul v u (r + 1)).trans
        (show v ^ (r + 1) - u ^ (r + 1) = ((r : ℂ) + 1) * (v - u) by
          linear_combination hv_root - hu_root))
  have hnorm_sum : (r : ℝ) + 1 ≤ ∑ k ∈ Finset.range (r + 1), ‖u‖ ^ (r - k) := by
    calc (r : ℝ) + 1 = ‖(r : ℂ) + 1‖ := by
          simpa [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add] using
            (Complex.norm_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) + 1 by positivity)).symm
      _ = ‖∑ k ∈ Finset.range (r + 1), v ^ k * u ^ (r - k)‖ := by rw [hsum]
      _ ≤ ∑ k ∈ Finset.range (r + 1), ‖v ^ k * u ^ (r - k)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (r + 1), ‖u‖ ^ (r - k) := Finset.sum_congr rfl fun k _ ↦ by
          rw [norm_mul, norm_pow, hv_norm, one_pow, one_mul, norm_pow]
  have hins : insert 0 (Finset.Ico 1 (r + 1)) = Finset.range (r + 1) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
  rw [← hins, Finset.sum_insert (by simp), Nat.sub_zero] at hnorm_sum
  have hlt1 : ‖u‖ ^ r < 1 := pow_lt_one₀ (norm_nonneg u) hu_ball (by omega)
  have hle_r : ∑ k ∈ Finset.Ico 1 (r + 1), ‖u‖ ^ (r - k) ≤ r :=
    (Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ (norm_nonneg u) hu_ball.le).trans (by simp)
  linarith

private lemma eval_polyP_off_sphere {r : ℕ} {T : ℂ} (hnot : T ∉ epicycloidCurve r) :
    (0 : ℂ) ∉ (fun u : ℂ ↦ (polyP r T).eval u) '' sphere (0 : ℂ) 1 := by
  rintro ⟨u, hu, hu0⟩
  rw [mem_sphere, dist_zero_right] at hu
  exact hnot ((mem_epicycloidCurve_iff_exists_norm_eq_one_isRoot_polyP r T).mpr ⟨u, hu, hu0⟩)

private lemma eval_polyQ_off_sphere {r : ℕ} (hr : 1 ≤ r) {T : ℂ} (hnot : T ∉ hypocycloidCurve r) :
    (0 : ℂ) ∉ (fun u : ℂ ↦ (polyQ r T).eval u) '' sphere (0 : ℂ) 1 := by
  rintro ⟨u, hu, hu0⟩
  rw [mem_sphere, dist_zero_right] at hu
  exact hnot ((mem_hypocycloidCurve_iff_exists_norm_eq_one_isRoot_polyQ hr T).mpr ⟨u, hu, hu0⟩)

/-- For `2 ≤ r` and `T ∈ TauCeti.jordanInside (epicycloidCurve r)`, `polyP r T` has exact root
count `1` in the open unit disk. -/
theorem card_roots_ball_polyP_eq_one_of_mem_jordanInside {r : ℕ} (hr : 2 ≤ r) {T : ℂ}
    (hT : T ∈ TauCeti.jordanInside (epicycloidCurve r)) :
    ((polyP r T).roots.filter fun z : ℂ ↦ ‖z‖ < 1).card = 1 := by
  have hnot : T ∉ epicycloidCurve r := fun hc ↦
    (TauCeti.disjoint_jordanInside_self (epicycloidCurve r)).notMem_of_mem_left hT hc
  refine card_roots_ball_of_unitCircleWinding (polyP_ne_zero (by omega) T)
    (eval_polyP_off_sphere hnot) ?_
  rw [← windingNumber_epicycloidParam_eq_unitCircle_polyP,
    windingNumber_epicycloidParam_eq_one_of_mem_jordanInside hr hT, Nat.cast_one]

/-- For `2 ≤ r` and `T ∈ TauCeti.jordanOutside (epicycloidCurve r)`, `polyP r T` has `0` roots in
the open unit disk. -/
theorem card_roots_ball_polyP_eq_zero_of_mem_jordanOutside {r : ℕ} (hr : 2 ≤ r) {T : ℂ}
    (hT : T ∈ TauCeti.jordanOutside (epicycloidCurve r)) :
    ((polyP r T).roots.filter fun z : ℂ ↦ ‖z‖ < 1).card = 0 := by
  have hnot : T ∉ epicycloidCurve r := fun hc ↦
    (TauCeti.disjoint_self_jordanOutside (epicycloidCurve r)).notMem_of_mem_left hc hT
  refine card_roots_ball_of_unitCircleWinding (polyP_ne_zero (by omega) T)
    (eval_polyP_off_sphere hnot) ?_
  rw [← windingNumber_epicycloidParam_eq_unitCircle_polyP,
    windingNumber_epicycloidParam_eq_zero_of_mem_jordanOutside hr hT, Nat.cast_zero]

/-- **Remark 4.1 (epicycloid)**: for `2 ≤ r`, `T ∈ TauCeti.jordanInside (epicycloidCurve r)` iff
`polyP r T` has a root in the open unit disk `Metric.ball 0 1`. -/
theorem mem_jordanInside_epicycloidCurve_iff_exists_root_ball {r : ℕ} (hr : 2 ≤ r) (T : ℂ) :
    T ∈ TauCeti.jordanInside (epicycloidCurve r) ↔
      ∃ u ∈ Metric.ball (0 : ℂ) 1, (polyP r T).IsRoot u := by
  constructor
  · intro hT
    have hcard := card_roots_ball_polyP_eq_one_of_mem_jordanInside hr hT
    obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hcard]; exact one_pos)
    rw [Multiset.mem_filter, Polynomial.mem_roots (polyP_ne_zero (by omega) T)] at hu
    exact ⟨u, by simpa [Metric.mem_ball, dist_zero_right] using hu.2, hu.1⟩
  · intro hex
    have hnot := notMem_epicycloidCurve_of_exists_root_ball (by omega) hex
    have huniv : T ∈ TauCeti.jordanInside (epicycloidCurve r) ∪ epicycloidCurve r ∪
        TauCeti.jordanOutside (epicycloidCurve r) := by
      rw [TauCeti.jordanInside_union_self_union_jordanOutside]; trivial
    refine (huniv.resolve_right fun hout ↦ ?_).resolve_right hnot
    obtain ⟨u, hu_ball, hu_root⟩ := hex
    have hmem : u ∈ (polyP r T).roots.filter fun z : ℂ ↦ ‖z‖ < 1 := by
      rw [Multiset.mem_filter, Polynomial.mem_roots (polyP_ne_zero (by omega) T)]
      exact ⟨hu_root, by simpa [Metric.mem_ball, dist_zero_right] using hu_ball⟩
    have hcard := card_roots_ball_polyP_eq_zero_of_mem_jordanOutside hr hout
    rw [Multiset.card_eq_zero] at hcard; simp [hcard] at hmem

/-- For `3 ≤ r` and `T ∈ TauCeti.jordanInside (hypocycloidCurve r)`, `polyQ r T` has `r` roots in
the open unit disk. -/
theorem card_roots_ball_polyQ_eq_of_mem_jordanInside {r : ℕ} (hr : 3 ≤ r) {T : ℂ}
    (hT : T ∈ TauCeti.jordanInside (hypocycloidCurve r)) :
    ((polyQ r T).roots.filter fun z : ℂ ↦ ‖z‖ < 1).card = r := by
  have hnot : T ∉ hypocycloidCurve r := fun hc ↦
    (TauCeti.disjoint_jordanInside_self (hypocycloidCurve r)).notMem_of_mem_left hT hc
  refine card_roots_ball_of_unitCircleWinding (polyQ_ne_zero (by omega) T)
    (eval_polyQ_off_sphere (by omega) hnot) ?_
  have hw := windingNumber_hypocycloidParam_eq_unitCircle_polyQ (by omega : 1 ≤ r) hnot
  rw [windingNumber_hypocycloidParam_eq_one_of_mem_jordanInside hr hT] at hw
  have hsub : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  linear_combination -hw + hsub

/-- For `3 ≤ r` and `T ∈ TauCeti.jordanOutside (hypocycloidCurve r)`, `polyQ r T` has `r - 1` roots
in the open unit disk. -/
theorem card_roots_ball_polyQ_eq_of_mem_jordanOutside {r : ℕ} (hr : 3 ≤ r) {T : ℂ}
    (hT : T ∈ TauCeti.jordanOutside (hypocycloidCurve r)) :
    ((polyQ r T).roots.filter fun z : ℂ ↦ ‖z‖ < 1).card = r - 1 := by
  have hnot : T ∉ hypocycloidCurve r := fun hc ↦
    (TauCeti.disjoint_self_jordanOutside (hypocycloidCurve r)).notMem_of_mem_left hc hT
  refine card_roots_ball_of_unitCircleWinding (polyQ_ne_zero (by omega) T)
    (eval_polyQ_off_sphere (by omega) hnot) ?_
  have hw := windingNumber_hypocycloidParam_eq_unitCircle_polyQ (by omega : 1 ≤ r) hnot
  rw [windingNumber_hypocycloidParam_eq_zero_of_mem_jordanOutside hr hT] at hw
  linear_combination -hw

/-- **Remark 4.1 (hypocycloid)**: for `3 ≤ r`, `T ∈ TauCeti.jordanInside (hypocycloidCurve r)` iff
all roots of `polyQ r T` lie in the open unit disk `Metric.ball 0 1`. -/
theorem mem_jordanInside_hypocycloidCurve_iff_all_roots_ball {r : ℕ} (hr : 3 ≤ r) (T : ℂ) :
    T ∈ TauCeti.jordanInside (hypocycloidCurve r) ↔
      ∀ u : ℂ, (polyQ r T).IsRoot u → u ∈ Metric.ball (0 : ℂ) 1 := by
  have htot : (polyQ r T).roots.card = r :=
    (Polynomial.splits_iff_card_roots.mp
      (by simpa using IsAlgClosed.splits_domain (f := RingHom.id ℂ) (polyQ r T))).trans
      (natDegree_polyQ (by omega : 2 ≤ r) T)
  constructor
  · intro hT u hu
    have hcard := card_roots_ball_polyQ_eq_of_mem_jordanInside hr hT
    have hsplit := congrArg Multiset.card
      (Multiset.filter_add_not (fun z : ℂ ↦ ‖z‖ < 1) (polyQ r T).roots)
    rw [Multiset.card_add, htot, hcard] at hsplit
    have hnil := Multiset.card_eq_zero.mp (by omega :
      ((polyQ r T).roots.filter fun z : ℂ ↦ ¬ ‖z‖ < 1).card = 0)
    by_contra hnb
    have hmem : u ∈ (polyQ r T).roots.filter fun z : ℂ ↦ ¬ ‖z‖ < 1 := by
      rw [Multiset.mem_filter, Polynomial.mem_roots (polyQ_ne_zero (by omega) T)]
      exact ⟨hu, by simpa [Metric.mem_ball, dist_zero_right] using hnb⟩
    rw [hnil] at hmem; simp at hmem
  · intro hall
    have hnot : T ∉ hypocycloidCurve r := fun hc ↦ by
      obtain ⟨u, hu_norm, hu_root⟩ :=
        (mem_hypocycloidCurve_iff_exists_norm_eq_one_isRoot_polyQ (by omega) T).mp hc
      have hlt := hall u hu_root; rw [Metric.mem_ball, dist_zero_right] at hlt; linarith
    have huniv : T ∈ TauCeti.jordanInside (hypocycloidCurve r) ∪ hypocycloidCurve r ∪
        TauCeti.jordanOutside (hypocycloidCurve r) := by
      rw [TauCeti.jordanInside_union_self_union_jordanOutside]; trivial
    refine (huniv.resolve_right fun hout ↦ ?_).resolve_right hnot
    have hcard := card_roots_ball_polyQ_eq_of_mem_jordanOutside hr hout
    have hfilt := Multiset.filter_eq_self.mpr fun u hu ↦ by
      have hlt := hall u ((Polynomial.mem_roots (polyQ_ne_zero (by omega) T)).mp hu)
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    rw [hfilt, htot] at hcard; omega

end WindingRootCounts

/-! ### 3. Conjugate-Reciprocal Properties (Lemma 4.2) -/

section ConjugateReciprocalProperties

/-- **Lemma 4.2 (1, multiplicity)**: for `F : ℂ[X]` of degree `t` and `α ≠ 0`, the root
multiplicity of `(star α)⁻¹` in `F.conjReverse t` equals `F.rootMultiplicity α`. -/
theorem rootMultiplicity_conjReverse_inv_star_eq {t : ℕ} {F : ℂ[X]} (hdeg : F.natDegree = t)
    {α : ℂ} (hα : α ≠ 0) :
    (F.conjReverse t).rootMultiplicity (star α)⁻¹ = F.rootMultiplicity α :=
  Polynomial.rootMultiplicity_conjReverse_eq
    (fun _ hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hj)) hα

/-- **Lemma 4.2 (1, `IsRoot`)**: for `F : ℂ[X]` of degree `t` and `α ≠ 0`, `(star α)⁻¹` is a root
of `F.conjReverse t` iff `α` is a root of `F`. -/
theorem isRoot_conjReverse_inv_star_iff {t : ℕ} {F : ℂ[X]} (hdeg : F.natDegree = t)
    {α : ℂ} (hα : α ≠ 0) :
    (F.conjReverse t).IsRoot (star α)⁻¹ ↔ F.IsRoot α :=
  Polynomial.isRoot_conjReverse_inv_conj_iff
    (fun _ hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hj)) hα

/-- **Lemma 4.2 (2)**: when `F.natDegree = t` and `F.coeff 0 ≠ 0`, the resultant
`F.resultant (F.conjReverse t)` is real. -/
theorem im_resultant_conjReverse_eq_zero {t : ℕ} {F : ℂ[X]} (hdeg : F.natDegree = t)
    (h0 : F.coeff 0 ≠ 0) :
    (F.resultant (F.conjReverse t)).im = 0 :=
  Polynomial.im_resultant_conjReverse_eq_zero_of_coeff_zero_ne_zero hdeg h0

end ConjugateReciprocalProperties

/-! ### 4. Resultant Criteria (Lemma 4.3) -/

section ResultantCriteria

/-- Exact value of `polyResP r 0` for `1 ≤ r`: `(-1) ^ r * polyResP r 0 = (r ^ 2 + 2 * r) ^ r`. -/
theorem polyResP_zero {r : ℕ} (hr : 1 ≤ r) :
    (-1 : ℝ) ^ r * polyResP r 0 = ((r : ℝ) ^ 2 + 2 * r) ^ r := by
  have hP0 : polyP r 0 = Polynomial.X * (Polynomial.X ^ r - Polynomial.C ((r : ℂ) + 1)) := by
    rw [polyP_def]; simp only [map_zero, add_zero]; ring
  have hcr : conjRecipP r 0 = -Polynomial.C ((r : ℂ) + 1) * Polynomial.X ^ r + 1 := by
    rw [conjRecipP_eq hr 0]; simp only [star_zero, map_zero, zero_mul, zero_sub]; ring
  have hcr_deg : (conjRecipP r 0).natDegree ≤ r := by
    rw [hcr]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    simpa only [neg_mul, Polynomial.natDegree_neg] using
      Polynomial.natDegree_C_mul_X_pow_le ((r : ℂ) + 1) r
  have hadd := Polynomial.resultant_add_right_deg
    (f := polyP r 0) (g := conjRecipP r 0) (m := r + 1) (n := r) 1 hcr_deg
  have hlead : (polyP r 0).coeff (r + 1) = 1 := by
    rw [← natDegree_polyP hr 0]; exact leadingCoeff_polyP hr 0
  rw [hlead, pow_one, one_mul] at hadd
  have hfac_deg : (Polynomial.X ^ r - Polynomial.C ((r : ℂ) + 1)).natDegree = r := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hmul : (polyP r 0).resultant (conjRecipP r 0) (r + 1) r =
      (Polynomial.X : ℂ[X]).resultant (conjRecipP r 0) 1 r *
        (Polynomial.X ^ r - Polynomial.C ((r : ℂ) + 1)).resultant (conjRecipP r 0) r r := by
    have h := Polynomial.resultant_mul_left (Polynomial.X : ℂ[X])
      (Polynomial.X ^ r - Polynomial.C ((r : ℂ) + 1)) (conjRecipP r 0) r hcr_deg
    rwa [← hP0, Polynomial.natDegree_X, hfac_deg, add_comm 1 r] at h
  have hX : (Polynomial.X : ℂ[X]).resultant (conjRecipP r 0) 1 r = 1 := by
    have h := Polynomial.resultant_X_pow_left (conjRecipP r 0) 1 r hcr_deg
    rw [pow_one, pow_one] at h
    rw [h, hcr, Polynomial.coeff_add, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr (by omega), Polynomial.coeff_one, ite_eq_left_iff.mpr fun h ↦
      absurd rfl h, neg_zero, zero_add]
  have hcr_split : conjRecipP r 0 =
      Polynomial.C (1 - ((r : ℂ) + 1) ^ 2) +
        (Polynomial.X ^ r - Polynomial.C ((r : ℂ) + 1)) * Polynomial.C (-((r : ℂ) + 1)) := by
    rw [hcr]; simp only [map_sub, map_one, map_pow, map_neg, Polynomial.C_add]; ring
  have hrem : (Polynomial.X ^ r - Polynomial.C ((r : ℂ) + 1)).resultant (conjRecipP r 0) r r =
      (-1 : ℂ) ^ r * ((r : ℂ) ^ 2 + 2 * r) ^ r := by
    rw [hcr_split, Polynomial.resultant_add_mul_right
      (f := Polynomial.X ^ r - Polynomial.C ((r : ℂ) + 1))
      (g := Polynomial.C (1 - ((r : ℂ) + 1) ^ 2)) (p := Polynomial.C (-((r : ℂ) + 1)))
      (m := r) (n := r) (by rw [Polynomial.natDegree_C, zero_add]) hfac_deg.le,
      Polynomial.resultant_C_right]
    have hcoeff : (Polynomial.X ^ r - Polynomial.C ((r : ℂ) + 1)).coeff r = 1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr (by omega), sub_zero]
    rw [hcoeff, one_pow, one_mul, ← mul_pow]; congr 1; ring
  have hres : ((polyResP r 0 : ℝ) : ℂ) = (-1 : ℂ) ^ r * ((r : ℂ) ^ 2 + 2 * r) ^ r := by
    rw [← polyResP_ofReal, hadd, hmul, hX, one_mul, hrem]
  have hre : polyResP r 0 = (-1 : ℝ) ^ r * ((r : ℝ) ^ 2 + 2 * r) ^ r := by
    simpa [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← Complex.ofReal_add] using congrArg Complex.re hres
  rw [hre, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Exact value of `polyResQ r 0` for `2 ≤ r`: `polyResQ r 0 = (r ^ 2 - 2 * r) ^ r`. -/
theorem polyResQ_zero {r : ℕ} (hr : 2 ≤ r) :
    polyResQ r 0 = ((r : ℝ) ^ 2 - 2 * r) ^ r := by
  have hrc : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : r ≠ 1))
  have hQ0 : polyQ r 0 = Polynomial.C ((r : ℂ) - 1) * Polynomial.X ^ r + 1 := by
    rw [polyQ_def]; simp
  have hcr_split : conjRecipQ r 0 =
      Polynomial.C (((r : ℂ) - 1) - ((r : ℂ) - 1)⁻¹) +
        polyQ r 0 * Polynomial.C (((r : ℂ) - 1)⁻¹) := by
    rw [conjRecipQ_eq hr 0, hQ0, add_mul, mul_comm (Polynomial.C ((r : ℂ) - 1)) _, mul_assoc,
      ← Polynomial.C_mul, mul_inv_cancel₀ hrc, Polynomial.C_1, mul_one, one_mul]
    simp only [map_sub, map_one, star_zero, map_zero, zero_mul, sub_zero]; ring
  have hres_eq : (polyQ r 0).resultant (conjRecipQ r 0) r r = ((r : ℂ) ^ 2 - 2 * r) ^ r := by
    rw [hcr_split, Polynomial.resultant_add_mul_right (f := polyQ r 0)
      (g := Polynomial.C (((r : ℂ) - 1) - ((r : ℂ) - 1)⁻¹))
      (p := Polynomial.C (((r : ℂ) - 1)⁻¹)) (m := r) (n := r)
      (by rw [Polynomial.natDegree_C, zero_add]) (natDegree_polyQ hr 0).le,
      Polynomial.resultant_C_right]
    have hcoeff : (polyQ r 0).coeff r = (r : ℂ) - 1 := by
      rw [hQ0, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr (by omega), add_zero]
    rw [hcoeff, ← mul_pow]; congr 1; field_simp; ring
  have hres : ((polyResQ r 0 : ℝ) : ℂ) = ((r : ℂ) ^ 2 - 2 * r) ^ r := by
    rw [← polyResQ_ofReal, hres_eq]
  simpa [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub] using congrArg Complex.re hres

private lemma two_lt_add_inv_of_pos_of_ne_one {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) :
    2 < t + t⁻¹ := by
  have hsq : 0 < (t - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hmul : 0 < (t + t⁻¹ - 2) * t := by
    rw [sub_mul, add_mul, inv_mul_cancel₀ ht.ne']; linarith
  linarith [pos_of_mul_pos_left hmul ht.le]

private lemma eq_one_of_pos_of_sum_pow_mul_inv_pow {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 2 ≤ n)
    (hsum : ∑ k ∈ Finset.range n, x ^ k * x⁻¹ ^ (n - 1 - k) = n) : x = 1 := by
  by_contra hne
  let t : ℕ → ℝ := fun k ↦ x ^ k * x⁻¹ ^ (n - 1 - k)
  have hpos : ∀ k, 0 < t k := fun k ↦ mul_pos (pow_pos hx k) (pow_pos (inv_pos.mpr hx) _)
  have hinv_eq : ∀ k ∈ Finset.range n, t (n - 1 - k) = (t k)⁻¹ := fun k hk ↦ by
    have hk_lt := Finset.mem_range.mp hk
    dsimp only [t]
    rw [show n - 1 - (n - 1 - k) = k by omega, mul_inv, ← inv_pow, ← inv_pow, inv_inv, mul_comm]
  have hrefl : ∑ k ∈ Finset.range n, t (n - 1 - k) = ∑ k ∈ Finset.range n, t k := by
    simpa [Nat.sub_sub] using Finset.sum_range_reflect t n
  have hdouble : 2 * (n : ℝ) = ∑ k ∈ Finset.range n, (t k + (t k)⁻¹) := by
    rw [Finset.sum_add_distrib]
    calc 2 * (n : ℝ) = ∑ k ∈ Finset.range n, t k + ∑ k ∈ Finset.range n, t (n - 1 - k) := by
          rw [hrefl]; dsimp only [t]; linarith [hsum]
      _ = ∑ k ∈ Finset.range n, t k + ∑ k ∈ Finset.range n, (t k)⁻¹ := by
          congr 1; exact Finset.sum_congr rfl fun k hk ↦ hinv_eq k hk
  have ht0_ne : t 0 ≠ 1 := fun h1 ↦ by
    dsimp only [t] at h1
    rw [pow_zero, one_mul, Nat.sub_zero,
      pow_eq_one_iff_of_nonneg (inv_nonneg.mpr hx.le) (by omega)] at h1
    exact hne (inv_injective (h1.trans inv_one.symm))
  have hstrict : ∑ _k ∈ Finset.range n, (2 : ℝ) < ∑ k ∈ Finset.range n, (t k + (t k)⁻¹) :=
    Finset.sum_lt_sum (fun k _ ↦ if hk1 : t k = 1 then by rw [hk1, inv_one]; norm_num
      else (two_lt_add_inv_of_pos_of_ne_one (hpos k) hk1).le)
      ⟨0, Finset.mem_range.mpr (by omega), two_lt_add_inv_of_pos_of_ne_one (hpos 0) ht0_ne⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hdouble] at hstrict; linarith

private lemma polar_pair_of_mul_star_eq_one {α β : ℂ} (h : α * star β = 1) :
    let x : ℝ := ‖α‖
    let u : ℂ := α / (x : ℂ)
    0 < x ∧ ‖u‖ = 1 ∧ α = (x : ℂ) * u ∧ β = (x⁻¹ : ℂ) * u := by
  have hx_pos : 0 < ‖α‖ := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one h)
  have hx0 : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hβ_eq : (‖α‖ ^ 2 : ℂ) * β = α := by
    have hns : ((‖α‖ ^ 2 : ℝ) : ℂ) = α * star α := by
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
    calc (‖α‖ ^ 2 : ℂ) * β = (α * star α) * β := by rw [← hns]; push_cast; rfl
      _ = α * star (α * star β) := by
          rw [mul_assoc]; congr 1; simp only [star_mul', star_star]
      _ = α := by rw [h, star_one, mul_one]
  refine ⟨hx_pos, ?_, (mul_div_cancel₀ α hx0).symm, ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg hx_pos.le, div_self hx_pos.ne']
  · apply mul_left_cancel₀ (pow_ne_zero 2 hx0); rw [hβ_eq]; field_simp

private lemma norm_eq_one_of_polar_geom {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m)
    (heq : (m : ℝ) * |x - x⁻¹| = |x ^ m - x⁻¹ ^ m|) : x = 1 := by
  by_contra hne
  have hdiff : x - x⁻¹ ≠ 0 := fun hd ↦ hne <| by
    have h1 : x = x⁻¹ := sub_eq_zero.mp hd
    have hsq : x ^ 2 = 1 := by calc x ^ 2 = x * x := sq _
      _ = x * x⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ hx.ne'
    nlinarith
  rw [(geom_sum₂_mul x x⁻¹ m).symm, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg hx.le _) (pow_nonneg (inv_nonneg.mpr hx.le) _))] at heq
  exact hne (eq_one_of_pos_of_sum_pow_mul_inv_pow hx hm
    (mul_right_cancel₀ (abs_ne_zero.mpr hdiff) heq.symm))

/-- **Lemma 4.3 (boundary zero locus for `P`)**: for `2 ≤ r`, `polyResP r T = 0` iff
`T ∈ epicycloidCurve r`. -/
theorem polyResP_eq_zero_iff_mem_epicycloidCurve {r : ℕ} (hr : 2 ≤ r) (T : ℂ) :
    polyResP r T = 0 ↔ T ∈ epicycloidCurve r := by
  have h0_iff : polyResP r T = 0 ↔
      (polyP r T).resultant (conjRecipP r T) (r + 1) (r + 1) = 0 := by
    rw [polyResP_ofReal, Complex.ofReal_eq_zero]
  rw [h0_iff, conjRecipP_def, Polynomial.resultant_conjReverse_eq_zero_iff_exists_root_mul_conj
    (polyP_ne_zero (by omega) T) (natDegree_polyP (by omega) T)]
  constructor
  · rintro ⟨α, hα, β, hβ, hmul⟩
    obtain ⟨hx_pos, hu_norm, hα_eq, hβ_eq⟩ := polar_pair_of_mul_star_eq_one hmul
    have hα_rt : (polyP r T).IsRoot α := (Polynomial.mem_roots (polyP_ne_zero (by omega) T)).mp hα
    have hβ_rt : (polyP r T).IsRoot β := (Polynomial.mem_roots (polyP_ne_zero (by omega) T)).mp hβ
    rw [Polynomial.IsRoot.def, eval_polyP] at hα_rt hβ_rt
    have hnorm := congrArg norm (show ((r : ℂ) + 1) * (α - β) = α ^ (r + 1) - β ^ (r + 1) by
      linear_combination hβ_rt - hα_rt)
    let u := α / (‖α‖ : ℂ)
    have hlhs : ‖((r : ℂ) + 1) * (α - β)‖ = ((r + 1 : ℕ) : ℝ) * |‖α‖ - ‖α‖⁻¹| := by
      conv_lhs => rw [hα_eq, hβ_eq]
      rw [show ((r : ℂ) + 1) * ((‖α‖ : ℂ) * u - (‖α‖⁻¹ : ℂ) * u) =
        (((((r + 1 : ℕ) : ℝ) * (‖α‖ - ‖α‖⁻¹)) : ℝ) : ℂ) * u by push_cast; ring,
        norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
    have hrhs : ‖α ^ (r + 1) - β ^ (r + 1)‖ = |‖α‖ ^ (r + 1) - ‖α‖⁻¹ ^ (r + 1)| := by
      conv_lhs => rw [hα_eq, hβ_eq]
      rw [mul_pow, mul_pow, ← sub_mul, norm_mul, norm_pow, hu_norm, one_pow, mul_one,
        show (‖α‖ : ℂ) ^ (r + 1) - (‖α‖⁻¹ : ℂ) ^ (r + 1) =
          ((‖α‖ ^ (r + 1) - ‖α‖⁻¹ ^ (r + 1) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hlhs, hrhs] at hnorm
    exact (mem_epicycloidCurve_iff_exists_norm_eq_one_isRoot_polyP r T).mpr
      ⟨α, norm_eq_one_of_polar_geom hx_pos (by omega) hnorm,
        (Polynomial.mem_roots (polyP_ne_zero (by omega) T)).mp hα⟩
  · intro hT
    obtain ⟨u, hu_norm, hu_root⟩ :=
      (mem_epicycloidCurve_iff_exists_norm_eq_one_isRoot_polyP r T).mp hT
    have hu_mem := (Polynomial.mem_roots (polyP_ne_zero (by omega) T)).mpr hu_root
    exact ⟨u, hu_mem, u, hu_mem, by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one]⟩

/-- **Lemma 4.3 (boundary zero locus for `Q`)**: for `3 ≤ r`, `polyResQ r T = 0` iff
`T ∈ hypocycloidCurve r`. -/
theorem polyResQ_eq_zero_iff_mem_hypocycloidCurve {r : ℕ} (hr : 3 ≤ r) (T : ℂ) :
    polyResQ r T = 0 ↔ T ∈ hypocycloidCurve r := by
  have h0_iff : polyResQ r T = 0 ↔
      (polyQ r T).resultant (conjRecipQ r T) r r = 0 := by
    rw [polyResQ_ofReal, Complex.ofReal_eq_zero]
  rw [h0_iff, conjRecipQ_def, Polynomial.resultant_conjReverse_eq_zero_iff_exists_root_mul_conj
    (polyQ_ne_zero (by omega) T) (natDegree_polyQ (by omega) T)]
  constructor
  · rintro ⟨α, hα, β, hβ, hmul⟩
    obtain ⟨hx_pos, hu_norm, hα_eq, hβ_eq⟩ := polar_pair_of_mul_star_eq_one hmul
    let u := α / (‖α‖ : ℂ)
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    have hα0 : α ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
    have hβ0 : β ≠ 0 := by
      rw [hβ_eq]; exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne')) hu0
    have hdiv : ∀ {z : ℂ}, z ≠ 0 → (polyQ r T).IsRoot z → ((r : ℂ) - 1) * z + z⁻¹ ^ (r - 1) = T :=
      fun {z} hz0 hz ↦ by
        rw [Polynomial.IsRoot.def, eval_polyQ] at hz
        apply mul_right_cancel₀ (pow_ne_zero (r - 1) hz0)
        rw [add_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero (r - 1) hz0), mul_assoc,
          show z * z ^ (r - 1) = z ^ r by
            conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']]
        linear_combination hz
    have hα_div := hdiv hα0 ((Polynomial.mem_roots (polyQ_ne_zero (by omega) T)).mp hα)
    have hβ_div := hdiv hβ0 ((Polynomial.mem_roots (polyQ_ne_zero (by omega) T)).mp hβ)
    have hnorm := congrArg norm
      (show ((r : ℂ) - 1) * (α - β) = β⁻¹ ^ (r - 1) - α⁻¹ ^ (r - 1) by
        linear_combination hα_div - hβ_div)
    have hlhs : ‖((r : ℂ) - 1) * (α - β)‖ = ((r - 1 : ℕ) : ℝ) * |‖α‖ - ‖α‖⁻¹| := by
      conv_lhs => rw [hα_eq, hβ_eq]
      rw [show ((r : ℂ) - 1) * ((‖α‖ : ℂ) * u - (‖α‖⁻¹ : ℂ) * u) =
        (((((r - 1 : ℕ) : ℝ) * (‖α‖ - ‖α‖⁻¹)) : ℝ) : ℂ) * u by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; push_cast; ring,
        norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
    have hrhs : ‖β⁻¹ ^ (r - 1) - α⁻¹ ^ (r - 1)‖ = |‖α‖ ^ (r - 1) - ‖α‖⁻¹ ^ (r - 1)| := by
      rw [show β⁻¹ = (‖α‖ : ℂ) * u⁻¹ by conv_lhs => rw [hβ_eq]; rw [mul_inv, inv_inv],
        show α⁻¹ = (‖α‖⁻¹ : ℂ) * u⁻¹ by conv_lhs => rw [hα_eq]; rw [mul_inv],
        mul_pow, mul_pow, ← sub_mul, norm_mul, norm_pow, norm_inv, hu_norm, inv_one, one_pow,
        mul_one, show (‖α‖ : ℂ) ^ (r - 1) - (‖α‖⁻¹ : ℂ) ^ (r - 1) =
          ((‖α‖ ^ (r - 1) - ‖α‖⁻¹ ^ (r - 1) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hlhs, hrhs] at hnorm
    exact (mem_hypocycloidCurve_iff_exists_norm_eq_one_isRoot_polyQ (by omega) T).mpr
      ⟨α, norm_eq_one_of_polar_geom hx_pos (by omega) hnorm,
        (Polynomial.mem_roots (polyQ_ne_zero (by omega) T)).mp hα⟩
  · intro hT
    obtain ⟨u, hu_norm, hu_root⟩ :=
      (mem_hypocycloidCurve_iff_exists_norm_eq_one_isRoot_polyQ (by omega) T).mp hT
    have hu_mem := (Polynomial.mem_roots (polyQ_ne_zero (by omega) T)).mpr hu_root
    exact ⟨u, hu_mem, u, hu_mem, by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one]⟩

private lemma resultant_conjReverse_re_sign {t k : ℕ} {F : ℂ[X]} (hF : F ≠ 0)
    (hdeg : F.natDegree = t) (hres_ne : F.resultant (F.conjReverse t) t t ≠ 0)
    (hk : (F.roots.filter fun z : ℂ ↦ ‖z‖ < 1).card = k) :
    0 < (-1 : ℝ) ^ (t - k) * (F.resultant (F.conjReverse t) t t).re := by
  classical
  obtain ⟨α, hfac, hprod⟩ := Polynomial.exists_roots_resultant_conjReverse_eq_prod F hdeg
  let A : ℝ := ‖F.leadingCoeff‖ ^ (2 * t)
  let B : ℝ := ∏ i : Fin t, (1 - ‖α i‖ ^ 2)
  let C : ℝ := ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, ‖1 - α i * starRingEnd ℂ (α j)‖ ^ 2
  have hcast : F.resultant (F.conjReverse t) t t = ((A * B * C : ℝ) : ℂ) := by
    rw [hprod]; dsimp only [A, B, C]; push_cast; rfl
  have hre : (F.resultant (F.conjReverse t) t t).re = A * B * C := by
    rw [hcast, Complex.ofReal_re]
  have hABC_ne : A * B * C ≠ 0 := fun h0 ↦ hres_ne (by rw [hcast, h0, Complex.ofReal_zero])
  have hA_pos : 0 < A :=
    pow_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hF)) (2 * t)
  have hC_pos : 0 < C := (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
    sq_nonneg _).lt_of_ne' (right_ne_zero_of_mul hABC_ne)
  have hB_ne : B ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hABC_ne)
  have hnorm_ne : ∀ i : Fin t, ‖α i‖ ≠ 1 := fun i h1 ↦
    hB_ne (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h1]))
  let S_lt : Finset (Fin t) := Finset.univ.filter fun i ↦ ‖α i‖ < 1
  let S_gt : Finset (Fin t) := Finset.univ.filter fun i ↦ 1 < ‖α i‖
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have huniv : S_lt ∪ S_gt = Finset.univ := by
    ext i; simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_gt_of_ne (hnorm_ne i)
  have hroots_eq : F.roots = Finset.univ.val.map α := by
    rw [hfac, Polynomial.roots_C_mul _ (Polynomial.leadingCoeff_ne_zero.mpr hF),
      Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp_rw [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton Finset.univ.val α
  have hSlt_card : S_lt.card = k := by
    rw [← hk, hroots_eq, Multiset.filter_map, Multiset.card_map]; rfl
  have hSgt_card : S_gt.card = t - k := by
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin, hSlt_card]
      at hcard
    omega
  have hB_split : B = (-1 : ℝ) ^ S_gt.card *
      ((∏ i ∈ S_lt, (1 - ‖α i‖ ^ 2)) * ∏ i ∈ S_gt, (‖α i‖ ^ 2 - 1)) := by
    have hprod_gt : ∏ i ∈ S_gt, (1 - ‖α i‖ ^ 2) =
        (-1 : ℝ) ^ S_gt.card * ∏ i ∈ S_gt, (‖α i‖ ^ 2 - 1) := by
      have hneg : ∀ i ∈ S_gt, (1 - ‖α i‖ ^ 2) = (-1 : ℝ) * (‖α i‖ ^ 2 - 1) := fun _ _ ↦ by ring
      rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
    dsimp only [B]
    rw [← huniv, Finset.prod_union hdisj, hprod_gt]; ring
  have hP1 : 0 < ∏ i ∈ S_lt, (1 - ‖α i‖ ^ 2) := Finset.prod_pos fun i hi ↦ by
    have hlt := (Finset.mem_filter.mp hi).2; have hnn := norm_nonneg (α i); nlinarith
  have hP2 : 0 < ∏ i ∈ S_gt, (‖α i‖ ^ 2 - 1) := Finset.prod_pos fun i hi ↦ by
    have hgt := (Finset.mem_filter.mp hi).2; nlinarith
  rw [hre, hB_split, hSgt_card]
  have hsign_sq : (-1 : ℝ) ^ (t - k) * (-1 : ℝ) ^ (t - k) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [show (-1 : ℝ) ^ (t - k) * (A * ((-1 : ℝ) ^ (t - k) *
      ((∏ i ∈ S_lt, (1 - ‖α i‖ ^ 2)) * ∏ i ∈ S_gt, (‖α i‖ ^ 2 - 1))) * C) =
      ((-1 : ℝ) ^ (t - k) * (-1 : ℝ) ^ (t - k)) *
        (A * ((∏ i ∈ S_lt, (1 - ‖α i‖ ^ 2)) * ∏ i ∈ S_gt, (‖α i‖ ^ 2 - 1)) * C) by ring,
    hsign_sq, one_mul]
  exact mul_pos (mul_pos hA_pos (mul_pos hP1 hP2)) hC_pos

/-- For `2 ≤ r` and `T ∈ TauCeti.jordanInside (epicycloidCurve r)`,
`0 < (-1) ^ r * polyResP r T`. -/
theorem polyResP_pos_of_mem_jordanInside {r : ℕ} (hr : 2 ≤ r) {T : ℂ}
    (hT : T ∈ TauCeti.jordanInside (epicycloidCurve r)) :
    0 < (-1 : ℝ) ^ r * polyResP r T := by
  have hnot : T ∉ epicycloidCurve r := fun hc ↦
    (TauCeti.disjoint_jordanInside_self (epicycloidCurve r)).notMem_of_mem_left hT hc
  have hne : (polyP r T).resultant ((polyP r T).conjReverse (r + 1)) (r + 1) (r + 1) ≠ 0 := by
    rw [← conjRecipP_def, polyResP_ofReal, ne_eq, Complex.ofReal_eq_zero,
      polyResP_eq_zero_iff_mem_epicycloidCurve hr]
    exact hnot
  have h := resultant_conjReverse_re_sign (polyP_ne_zero (by omega) T)
    (natDegree_polyP (by omega) T) hne (card_roots_ball_polyP_eq_one_of_mem_jordanInside hr hT)
  rwa [Nat.add_sub_cancel, ← conjRecipP_def, ← polyResP_def] at h

/-- For `2 ≤ r` and `T ∈ TauCeti.jordanOutside (epicycloidCurve r)`,
`(-1) ^ r * polyResP r T < 0`. -/
theorem polyResP_neg_of_mem_jordanOutside {r : ℕ} (hr : 2 ≤ r) {T : ℂ}
    (hT : T ∈ TauCeti.jordanOutside (epicycloidCurve r)) :
    (-1 : ℝ) ^ r * polyResP r T < 0 := by
  have hnot : T ∉ epicycloidCurve r := fun hc ↦
    (TauCeti.disjoint_self_jordanOutside (epicycloidCurve r)).notMem_of_mem_left hc hT
  have hne : (polyP r T).resultant ((polyP r T).conjReverse (r + 1)) (r + 1) (r + 1) ≠ 0 := by
    rw [← conjRecipP_def, polyResP_ofReal, ne_eq, Complex.ofReal_eq_zero,
      polyResP_eq_zero_iff_mem_epicycloidCurve hr]
    exact hnot
  have h := resultant_conjReverse_re_sign (polyP_ne_zero (by omega) T)
    (natDegree_polyP (by omega) T) hne (card_roots_ball_polyP_eq_zero_of_mem_jordanOutside hr hT)
  rw [Nat.sub_zero, pow_succ', neg_one_mul, neg_mul, ← conjRecipP_def, ← polyResP_def] at h
  linarith

/-- For `3 ≤ r` and `T ∈ TauCeti.jordanInside (hypocycloidCurve r)`, `0 < polyResQ r T`. -/
theorem polyResQ_pos_of_mem_jordanInside {r : ℕ} (hr : 3 ≤ r) {T : ℂ}
    (hT : T ∈ TauCeti.jordanInside (hypocycloidCurve r)) :
    0 < polyResQ r T := by
  have hnot : T ∉ hypocycloidCurve r := fun hc ↦
    (TauCeti.disjoint_jordanInside_self (hypocycloidCurve r)).notMem_of_mem_left hT hc
  have hne : (polyQ r T).resultant ((polyQ r T).conjReverse r) r r ≠ 0 := by
    rw [← conjRecipQ_def, polyResQ_ofReal, ne_eq, Complex.ofReal_eq_zero,
      polyResQ_eq_zero_iff_mem_hypocycloidCurve hr]
    exact hnot
  have h := resultant_conjReverse_re_sign (polyQ_ne_zero (by omega) T)
    (natDegree_polyQ (by omega) T) hne (card_roots_ball_polyQ_eq_of_mem_jordanInside hr hT)
  rwa [Nat.sub_self, pow_zero, one_mul, ← conjRecipQ_def, ← polyResQ_def] at h

/-- For `3 ≤ r` and `T ∈ TauCeti.jordanOutside (hypocycloidCurve r)`, `polyResQ r T < 0`. -/
theorem polyResQ_neg_of_mem_jordanOutside {r : ℕ} (hr : 3 ≤ r) {T : ℂ}
    (hT : T ∈ TauCeti.jordanOutside (hypocycloidCurve r)) :
    polyResQ r T < 0 := by
  have hnot : T ∉ hypocycloidCurve r := fun hc ↦
    (TauCeti.disjoint_self_jordanOutside (hypocycloidCurve r)).notMem_of_mem_left hc hT
  have hne : (polyQ r T).resultant ((polyQ r T).conjReverse r) r r ≠ 0 := by
    rw [← conjRecipQ_def, polyResQ_ofReal, ne_eq, Complex.ofReal_eq_zero,
      polyResQ_eq_zero_iff_mem_hypocycloidCurve hr]
    exact hnot
  have h := resultant_conjReverse_re_sign (polyQ_ne_zero (by omega) T)
    (natDegree_polyQ (by omega) T) hne (card_roots_ball_polyQ_eq_of_mem_jordanOutside hr hT)
  rw [show r - (r - 1) = 1 by omega, pow_one, neg_one_mul, ← conjRecipQ_def, ← polyResQ_def] at h
  linarith

/-- **Lemma 4.3 (epicycloid sign equivalence)**: for `2 ≤ r`, `0 < (-1) ^ r * polyResP r T` iff
`T ∈ TauCeti.jordanInside (epicycloidCurve r)`. -/
theorem polyResP_pos_iff_mem_jordanInside {r : ℕ} (hr : 2 ≤ r) (T : ℂ) :
    0 < (-1 : ℝ) ^ r * polyResP r T ↔ T ∈ TauCeti.jordanInside (epicycloidCurve r) := by
  refine ⟨fun hpos ↦ ?_, polyResP_pos_of_mem_jordanInside hr⟩
  have huniv : T ∈ TauCeti.jordanInside (epicycloidCurve r) ∪ epicycloidCurve r ∪
      TauCeti.jordanOutside (epicycloidCurve r) := by
    rw [TauCeti.jordanInside_union_self_union_jordanOutside]; trivial
  rcases huniv with (hin | hcur) | hout
  · exact hin
  · have hz := (polyResP_eq_zero_iff_mem_epicycloidCurve hr T).mpr hcur
    rw [hz, mul_zero] at hpos; exact False.elim (lt_irrefl 0 hpos)
  · exact False.elim (not_lt_of_gt (polyResP_neg_of_mem_jordanOutside hr hout) hpos)

/-- For `2 ≤ r`, `(-1) ^ r * polyResP r T < 0` iff
`T ∈ TauCeti.jordanOutside (epicycloidCurve r)`. -/
theorem polyResP_neg_iff_mem_jordanOutside {r : ℕ} (hr : 2 ≤ r) (T : ℂ) :
    (-1 : ℝ) ^ r * polyResP r T < 0 ↔ T ∈ TauCeti.jordanOutside (epicycloidCurve r) := by
  refine ⟨fun hneg ↦ ?_, polyResP_neg_of_mem_jordanOutside hr⟩
  have huniv : T ∈ TauCeti.jordanInside (epicycloidCurve r) ∪ epicycloidCurve r ∪
      TauCeti.jordanOutside (epicycloidCurve r) := by
    rw [TauCeti.jordanInside_union_self_union_jordanOutside]; trivial
  rcases huniv with (hin | hcur) | hout
  · exact False.elim (not_lt_of_gt (polyResP_pos_of_mem_jordanInside hr hin) hneg)
  · have hz := (polyResP_eq_zero_iff_mem_epicycloidCurve hr T).mpr hcur
    rw [hz, mul_zero] at hneg; exact False.elim (lt_irrefl 0 hneg)
  · exact hout

/-- For `2 ≤ r`, `0 ≤ (-1) ^ r * polyResP r T` iff `T ∈ regionE r`. -/
theorem polyResP_nonneg_iff_mem_regionE {r : ℕ} (hr : 2 ≤ r) (T : ℂ) :
    0 ≤ (-1 : ℝ) ^ r * polyResP r T ↔ T ∈ regionE r := by
  rw [regionE_eq_jordanInside_union_curve hr, Set.mem_union,
    ← polyResP_pos_iff_mem_jordanInside hr T, ← polyResP_eq_zero_iff_mem_epicycloidCurve hr T]
  constructor
  · intro hnn; rcases lt_or_eq_of_le hnn with hpos | heq
    · exact Or.inl hpos
    · refine Or.inr ?_
      have hmul : (-1 : ℝ) ^ r * ((-1 : ℝ) ^ r * polyResP r T) = 0 := by rw [← heq, mul_zero]
      rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul
  · rintro (hpos | hz)
    · exact hpos.le
    · rw [hz, mul_zero]

/-- For `2 ≤ r`, `(-1) ^ r * polyResP r T ≤ 0` iff
`T ∉ TauCeti.jordanInside (epicycloidCurve r)`. -/
theorem polyResP_nonpos_iff_notMem_jordanInside {r : ℕ} (hr : 2 ≤ r) (T : ℂ) :
    (-1 : ℝ) ^ r * polyResP r T ≤ 0 ↔ T ∉ TauCeti.jordanInside (epicycloidCurve r) := by
  rw [← not_lt, polyResP_pos_iff_mem_jordanInside hr T]

/-- **Lemma 4.3 (hypocycloid sign equivalence)**: for `3 ≤ r`, `0 < polyResQ r T` iff
`T ∈ TauCeti.jordanInside (hypocycloidCurve r)`. -/
theorem polyResQ_pos_iff_mem_jordanInside {r : ℕ} (hr : 3 ≤ r) (T : ℂ) :
    0 < polyResQ r T ↔ T ∈ TauCeti.jordanInside (hypocycloidCurve r) := by
  refine ⟨fun hpos ↦ ?_, polyResQ_pos_of_mem_jordanInside hr⟩
  have huniv : T ∈ TauCeti.jordanInside (hypocycloidCurve r) ∪ hypocycloidCurve r ∪
      TauCeti.jordanOutside (hypocycloidCurve r) := by
    rw [TauCeti.jordanInside_union_self_union_jordanOutside]; trivial
  rcases huniv with (hin | hcur) | hout
  · exact hin
  · have hz := (polyResQ_eq_zero_iff_mem_hypocycloidCurve hr T).mpr hcur
    rw [hz] at hpos; exact False.elim (lt_irrefl 0 hpos)
  · exact False.elim (not_lt_of_gt (polyResQ_neg_of_mem_jordanOutside hr hout) hpos)

/-- For `3 ≤ r`, `polyResQ r T < 0` iff `T ∈ TauCeti.jordanOutside (hypocycloidCurve r)`. -/
theorem polyResQ_neg_iff_mem_jordanOutside {r : ℕ} (hr : 3 ≤ r) (T : ℂ) :
    polyResQ r T < 0 ↔ T ∈ TauCeti.jordanOutside (hypocycloidCurve r) := by
  refine ⟨fun hneg ↦ ?_, polyResQ_neg_of_mem_jordanOutside hr⟩
  have huniv : T ∈ TauCeti.jordanInside (hypocycloidCurve r) ∪ hypocycloidCurve r ∪
      TauCeti.jordanOutside (hypocycloidCurve r) := by
    rw [TauCeti.jordanInside_union_self_union_jordanOutside]; trivial
  rcases huniv with (hin | hcur) | hout
  · exact False.elim (not_lt_of_gt (polyResQ_pos_of_mem_jordanInside hr hin) hneg)
  · have hz := (polyResQ_eq_zero_iff_mem_hypocycloidCurve hr T).mpr hcur
    rw [hz] at hneg; exact False.elim (lt_irrefl 0 hneg)
  · exact hout

/-- For `3 ≤ r`, `0 ≤ polyResQ r T` iff `T ∈ regionH r`. -/
theorem polyResQ_nonneg_iff_mem_regionH {r : ℕ} (hr : 3 ≤ r) (T : ℂ) :
    0 ≤ polyResQ r T ↔ T ∈ regionH r := by
  rw [regionH_eq_jordanInside_union_curve hr, Set.mem_union,
    ← polyResQ_pos_iff_mem_jordanInside hr T, ← polyResQ_eq_zero_iff_mem_hypocycloidCurve hr T]
  exact ⟨fun hnn ↦ lt_or_eq_of_le hnn |>.imp_right Eq.symm,
    fun h ↦ h.elim le_of_lt (fun hz ↦ hz ▸ le_rfl)⟩

/-- For `3 ≤ r`, `polyResQ r T ≤ 0` iff `T ∉ TauCeti.jordanInside (hypocycloidCurve r)`. -/
theorem polyResQ_nonpos_iff_notMem_jordanInside {r : ℕ} (hr : 3 ≤ r) (T : ℂ) :
    polyResQ r T ≤ 0 ↔ T ∉ TauCeti.jordanInside (hypocycloidCurve r) := by
  rw [← not_lt, polyResQ_pos_iff_mem_jordanInside hr T]

end ResultantCriteria

end Papers.arxiv_2610_17565
