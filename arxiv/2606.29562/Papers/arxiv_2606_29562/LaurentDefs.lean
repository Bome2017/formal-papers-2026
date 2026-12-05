module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "The QAOA on the ring of
   disagrees", arXiv:2606.29562, https://arxiv.org/abs/2606.29562. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

/-!
# Laurent Polynomial Definitions for QAOA on the Ring of Disagrees

This module defines the Laurent-polynomial notions used in §3–§4 and Appendices B–C of
Kunal Marwaha, *"The QAOA on the ring of disagrees"* (`arXiv:2606.29562`):

- Laurent degree `laurentDegree` (`main.tex` §3, Definition at L184) and degree bounds.
- Parity predicate `HasLaurentParity` and the QSP Laurent-pair class $\mathcal{S}_r$
  (`laurentPairClass`, `main.tex` §3).
- Complex unit-circle evaluation `evalLaurentC`, the half-angle unit $z = e^{i\theta/2}$
  (`halfAngleUnit`), and the one-qubit amplitude polynomial $F(z)$ (`amplitudeLaurent`,
  `amplitudeVal`, `main.tex` §4, L396).
-/

public section

namespace Papers.arxiv_2606_29562

open Complex Finset
open scoped ComplexConjugate LaurentPolynomial

/-- Coefficient of `T n * f` at index `j` is `f.coeff (j - n)`. -/
theorem coeff_T_mul {R : Type*} [Semiring R] (n : ℤ) (f : R[T;T⁻¹]) (j : ℤ) :
    (LaurentPolynomial.T n * f).coeff j = f.coeff (j - n) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | C_mul_T m a =>
    have hmul : LaurentPolynomial.T n * (LaurentPolynomial.C a * LaurentPolynomial.T m) =
        LaurentPolynomial.C a * LaurentPolynomial.T (n + m) := by
      rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add, add_comm m n]
    rw [hmul, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hiff : n + m = j ↔ m = j - n := by omega
    simp [hiff]

/-- Coefficient of `C c * f` at index `j` is `c * f.coeff j`. -/
theorem coeff_C_mul {R : Type*} [Semiring R] (c : R) (f : R[T;T⁻¹]) (j : ℤ) :
    (LaurentPolynomial.C c * f).coeff j = c * f.coeff j := by
  rw [← LaurentPolynomial.smul_eq_C_mul]
  rfl

/-- The Laurent degree of `f : ℝ[T;T⁻¹]` (`main.tex` §3, Definition at L184): the maximum `r : ℕ`
such that `f.coeff r ≠ 0` or `f.coeff (-r) ≠ 0` (and `0` for `f = 0`). -/
noncomputable def laurentDegree (f : ℝ[T;T⁻¹]) : ℕ :=
  f.coeff.support.sup Int.natAbs

/-- Characterization of `laurentDegree f ≤ r`: all nonzero coefficients have `|j| ≤ r`. -/
theorem laurentDegree_le_iff {f : ℝ[T;T⁻¹]} {r : ℕ} :
    laurentDegree f ≤ r ↔ ∀ j : ℤ, r < j.natAbs → f.coeff j = 0 := by
  simp only [laurentDegree, Finset.sup_le_iff, Finsupp.mem_support_iff]
  constructor
  · intro h j hj
    by_contra hne
    exact absurd (h j hne) (not_le.mpr hj)
  · intro h j hne
    by_contra hgt
    exact hne (h j (not_le.mp hgt))

/-- Every exponent in the support of `f` has `|j| ≤ laurentDegree f`. -/
theorem natAbs_le_laurentDegree_of_mem_support {f : ℝ[T;T⁻¹]} {j : ℤ}
    (hj : j ∈ f.coeff.support) : j.natAbs ≤ laurentDegree f :=
  Finset.le_sup (f := Int.natAbs) hj

/-- The zero Laurent polynomial has Laurent degree `0`. -/
theorem laurentDegree_zero : laurentDegree 0 = 0 := by
  simp [laurentDegree]

/-- Every constant Laurent polynomial has Laurent degree `≤ 0`. -/
theorem laurentDegree_C (a : ℝ) : laurentDegree (LaurentPolynomial.C a) ≤ 0 := by
  rw [laurentDegree_le_iff]
  intro j hj
  rw [LaurentPolynomial.C_apply]
  have hj0 : j ≠ 0 := by omega
  simp [hj0]

/-- Subadditivity of `laurentDegree` under addition. -/
theorem laurentDegree_add_le (f g : ℝ[T;T⁻¹]) :
    laurentDegree (f + g) ≤ max (laurentDegree f) (laurentDegree g) := by
  rw [laurentDegree_le_iff]
  intro j hj
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    laurentDegree_le_iff.mp (le_max_left _ _) j hj,
    laurentDegree_le_iff.mp (le_max_right _ _) j hj, add_zero]

/-- Subadditivity of `laurentDegree` under subtraction. -/
theorem laurentDegree_sub_le (f g : ℝ[T;T⁻¹]) :
    laurentDegree (f - g) ≤ max (laurentDegree f) (laurentDegree g) := by
  rw [laurentDegree_le_iff]
  intro j hj
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    laurentDegree_le_iff.mp (le_max_left _ _) j hj,
    laurentDegree_le_iff.mp (le_max_right _ _) j hj, sub_zero]

/-- Negation preserves `laurentDegree`. -/
theorem laurentDegree_neg (f : ℝ[T;T⁻¹]) : laurentDegree (-f) = laurentDegree f := by
  apply le_antisymm
  · rw [laurentDegree_le_iff]
    intro j hj
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, laurentDegree_le_iff.mp le_rfl j hj,
      neg_zero]
  · rw [laurentDegree_le_iff]
    intro j hj
    have h := (laurentDegree_le_iff (f := -f)).mp le_rfl j hj
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_eq_zero] at h
    exact h

/-- Scaling by a constant does not increase `laurentDegree`. -/
theorem laurentDegree_smul_le (c : ℝ) (f : ℝ[T;T⁻¹]) :
    laurentDegree (LaurentPolynomial.C c * f) ≤ laurentDegree f := by
  rw [laurentDegree_le_iff]
  intro j hj
  rw [coeff_C_mul, laurentDegree_le_iff.mp le_rfl j hj, mul_zero]

/-- Inversion $f \mapsto f^\#$ preserves `laurentDegree`. -/
theorem laurentDegree_invert (f : ℝ[T;T⁻¹]) :
    laurentDegree (LaurentPolynomial.invert f) = laurentDegree f := by
  apply le_antisymm
  · rw [laurentDegree_le_iff]
    intro j hj
    rw [LaurentPolynomial.invert_apply]
    exact laurentDegree_le_iff.mp le_rfl (-j) (by simpa using hj)
  · rw [laurentDegree_le_iff]
    intro j hj
    have h := (laurentDegree_le_iff (f := LaurentPolynomial.invert f)).mp le_rfl (-j)
      (by simpa using hj)
    simpa [LaurentPolynomial.invert_apply] using h

/-- Subadditivity of `laurentDegree` under multiplication. -/
theorem laurentDegree_mul_le (f g : ℝ[T;T⁻¹]) :
    laurentDegree (f * g) ≤ laurentDegree f + laurentDegree g := by
  rw [laurentDegree_le_iff]
  intro j hj
  rw [AddMonoidAlgebra.coeff_mul]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  by_cases hsum : a + b = j
  · exfalso
    have ha' : a.natAbs ≤ laurentDegree f :=
      Finset.le_sup (f := Int.natAbs) ha
    have hb' : b.natAbs ≤ laurentDegree g :=
      Finset.le_sup (f := Int.natAbs) hb
    have htri : j.natAbs ≤ a.natAbs + b.natAbs := by
      rw [← hsum]
      exact Int.natAbs_add_le a b
    omega
  · simp [hsum]

/-- Parity condition of $\mathcal{S}_r$: for all odd $m \in \mathbb{Z}$, $z^{m-r} f(z)$ has no
constant term. -/
def HasLaurentParity (r : ℕ) (f : ℝ[T;T⁻¹]) : Prop :=
  ∀ m : ℤ, Odd m → (LaurentPolynomial.T (m - (r : ℤ)) * f).coeff 0 = 0

/-- Equivalence between `HasLaurentParity r f` and every nonzero coefficient exponent having the
same parity as `r`. -/
theorem hasLaurentParity_iff {r : ℕ} {f : ℝ[T;T⁻¹]} :
    HasLaurentParity r f ↔ ∀ j : ℤ, f.coeff j ≠ 0 → Even (j - (r : ℤ)) := by
  constructor
  · intro h j hj
    by_contra hnot
    have hodd : Odd ((r : ℤ) - j) := by
      rw [Int.not_even_iff_odd] at hnot
      obtain ⟨k, hk⟩ := hnot
      exact ⟨-k - 1, by omega⟩
    have hz := h ((r : ℤ) - j) hodd
    have hidx : (0 : ℤ) - ((r : ℤ) - j - (r : ℤ)) = j := by ring
    rw [coeff_T_mul, hidx] at hz
    exact hj hz
  · intro h m hm
    rw [coeff_T_mul]
    by_contra hne
    have hev := h (0 - (m - (r : ℤ))) hne
    obtain ⟨k, hk⟩ := hm
    obtain ⟨l, hl⟩ := hev
    omega

/-- The QSP Laurent-polynomial pair class $\mathcal{S}_r$ (`main.tex` §3):
pairs `(A, B)` of real Laurent polynomials of Laurent degree `≤ r`, matching parity `r`, and
satisfying $A(z) A^\#(z) + B(z) B^\#(z) = 1$. -/
def laurentPairClass (r : ℕ) : Set (ℝ[T;T⁻¹] × ℝ[T;T⁻¹]) :=
  { p | laurentDegree p.1 ≤ r ∧ laurentDegree p.2 ≤ r ∧
      HasLaurentParity r p.1 ∧ HasLaurentParity r p.2 ∧
      p.1 * LaurentPolynomial.invert p.1 + p.2 * LaurentPolynomial.invert p.2 = 1 }

/-- Membership characterization for `laurentPairClass r`. -/
theorem mem_laurentPairClass_iff {r : ℕ} {A B : ℝ[T;T⁻¹]} :
    (A, B) ∈ laurentPairClass r ↔
      laurentDegree A ≤ r ∧ laurentDegree B ≤ r ∧
        HasLaurentParity r A ∧ HasLaurentParity r B ∧
        A * LaurentPolynomial.invert A + B * LaurentPolynomial.invert B = 1 := by
  rfl

/-- Evaluate a real Laurent polynomial at a unit complex number `z : ℂˣ`. -/
noncomputable def evalLaurentC (f : ℝ[T;T⁻¹]) (z : ℂˣ) : ℂ :=
  LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) z f

/-- Evaluation formula for `evalLaurentC`. -/
theorem evalLaurentC_eq (f : ℝ[T;T⁻¹]) (z : ℂˣ) :
    evalLaurentC f z = LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) z f := by
  rfl

@[simp]
theorem evalLaurentC_zero (z : ℂˣ) : evalLaurentC 0 z = 0 := by
  rw [evalLaurentC_eq, map_zero]

@[simp]
theorem evalLaurentC_one (z : ℂˣ) : evalLaurentC 1 z = 1 := by
  rw [evalLaurentC_eq, map_one]

@[simp]
theorem evalLaurentC_C (a : ℝ) (z : ℂˣ) : evalLaurentC (LaurentPolynomial.C a) z = (a : ℂ) := by
  rw [evalLaurentC_eq, LaurentPolynomial.eval₂_C]
  rfl

@[simp]
theorem evalLaurentC_T (n : ℤ) (z : ℂˣ) :
    evalLaurentC (LaurentPolynomial.T n) z = ((z ^ n : ℂˣ) : ℂ) := by
  rw [evalLaurentC_eq, LaurentPolynomial.eval₂_T]

theorem evalLaurentC_add (f g : ℝ[T;T⁻¹]) (z : ℂˣ) :
    evalLaurentC (f + g) z = evalLaurentC f z + evalLaurentC g z := by
  rw [evalLaurentC_eq, evalLaurentC_eq, evalLaurentC_eq, map_add]

theorem evalLaurentC_sub (f g : ℝ[T;T⁻¹]) (z : ℂˣ) :
    evalLaurentC (f - g) z = evalLaurentC f z - evalLaurentC g z := by
  rw [evalLaurentC_eq, evalLaurentC_eq, evalLaurentC_eq, map_sub]

theorem evalLaurentC_neg (f : ℝ[T;T⁻¹]) (z : ℂˣ) :
    evalLaurentC (-f) z = -evalLaurentC f z := by
  rw [evalLaurentC_eq, evalLaurentC_eq, map_neg]

theorem evalLaurentC_mul (f g : ℝ[T;T⁻¹]) (z : ℂˣ) :
    evalLaurentC (f * g) z = evalLaurentC f z * evalLaurentC g z := by
  rw [evalLaurentC_eq, evalLaurentC_eq, evalLaurentC_eq, map_mul]

/-- The unit complex number $z = e^{i\theta/2} \in \mathbb{C}^\times$. -/
noncomputable def halfAngleUnit (θ : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) (Complex.exp_ne_zero _)

@[simp]
theorem halfAngleUnit_val (θ : ℝ) :
    (halfAngleUnit θ : ℂ) = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
  rfl

/-- Inverse of `halfAngleUnit θ` as a complex exponential. -/
theorem halfAngleUnit_inv_val (θ : ℝ) :
    ((halfAngleUnit θ)⁻¹ : ℂ) = Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
  change (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)))⁻¹ = _
  rw [← Complex.exp_neg]
  congr 1
  ring

/-- Evaluating the inverted real Laurent polynomial at `e^{iθ/2}` conjugates the value. -/
theorem evalLaurentC_invert_halfAngleUnit (f : ℝ[T;T⁻¹]) (θ : ℝ) :
    evalLaurentC (LaurentPolynomial.invert f) (halfAngleUnit θ) =
      conj (evalLaurentC f (halfAngleUnit θ)) := by
  have hinv : ((halfAngleUnit θ)⁻¹ : ℂ) = conj (halfAngleUnit θ : ℂ) := by
    rw [halfAngleUnit_inv_val, halfAngleUnit_val, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [evalLaurentC, evalLaurentC]
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | C_mul_T n a =>
    simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
    have ha : (algebraMap ℝ ℂ) a = conj ((algebraMap ℝ ℂ) a) :=
      (Complex.conj_ofReal a).symm
    have hpow : ((halfAngleUnit θ ^ (-n)).val : ℂ) = conj ((halfAngleUnit θ ^ n).val : ℂ) := by
      have h1 : ((halfAngleUnit θ ^ (-n)).val : ℂ) = (((halfAngleUnit θ)⁻¹ ^ n).val : ℂ) := by
        simp [_root_.zpow_neg]
      rw [h1, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
        hinv, map_zpow₀]
    rw [hpow, ← ha]

/-- The complex Laurent polynomial
$F(z) = \frac{1}{2}(z^{-2} A(z) + z^2 A^\#(z) - i B(z) - i B^\#(z))$
associated to a real Laurent pair $(A, B)$ (`main.tex` §4, L396). -/
noncomputable def amplitudeLaurent (A B : ℝ[T;T⁻¹]) : ℂ[T;T⁻¹] :=
  let lift : ℝ[T;T⁻¹] →+* ℂ[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ)
  LaurentPolynomial.C ((2 : ℂ)⁻¹) *
    (LaurentPolynomial.T (-2) * lift A + LaurentPolynomial.T 2 * lift (LaurentPolynomial.invert A) -
      LaurentPolynomial.C Complex.I * lift B -
      LaurentPolynomial.C Complex.I * lift (LaurentPolynomial.invert B))

/-- Formula for `amplitudeLaurent A B`. -/
theorem amplitudeLaurent_eq (A B : ℝ[T;T⁻¹]) :
    amplitudeLaurent A B =
      LaurentPolynomial.C ((2 : ℂ)⁻¹) *
        (LaurentPolynomial.T (-2) * AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ) A +
          LaurentPolynomial.T 2 *
            AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ) (LaurentPolynomial.invert A) -
          LaurentPolynomial.C Complex.I * AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ) B -
          LaurentPolynomial.C Complex.I *
            AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ) (LaurentPolynomial.invert B)) := by
  rfl

/-- Evaluation of the QAOA one-qubit amplitude expression
$F(z) = \frac{1}{2}(z^{-2} A(z) + z^2 A^\#(z) - i B(z) - i B^\#(z))$ at `z : ℂˣ`. -/
noncomputable def amplitudeVal (A B : ℝ[T;T⁻¹]) (z : ℂˣ) : ℂ :=
  ((2 : ℂ)⁻¹) * ((z ^ (-2 : ℤ) : ℂˣ).val * evalLaurentC A z +
    (z ^ (2 : ℤ) : ℂˣ).val * evalLaurentC (LaurentPolynomial.invert A) z -
    Complex.I * evalLaurentC B z -
    Complex.I * evalLaurentC (LaurentPolynomial.invert B) z)

/-- Evaluation formula for `amplitudeVal A B z`. -/
theorem amplitudeVal_eq (A B : ℝ[T;T⁻¹]) (z : ℂˣ) :
    amplitudeVal A B z =
      ((2 : ℂ)⁻¹) * ((z ^ (-2 : ℤ) : ℂˣ).val * evalLaurentC A z +
        (z ^ (2 : ℤ) : ℂˣ).val * evalLaurentC (LaurentPolynomial.invert A) z -
        Complex.I * evalLaurentC B z -
        Complex.I * evalLaurentC (LaurentPolynomial.invert B) z) := by
  rfl

/-- Evaluating `amplitudeLaurent A B` at `z` yields `amplitudeVal A B z`. -/
theorem eval₂_amplitudeLaurent (A B : ℝ[T;T⁻¹]) (z : ℂˣ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) z (amplitudeLaurent A B) = amplitudeVal A B z := by
  simp only [amplitudeLaurent, amplitudeVal, evalLaurentC, map_mul, map_add, map_sub,
    LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_mapRingHom,
    RingHom.id_comp, RingHom.id_apply]

end Papers.arxiv_2606_29562
