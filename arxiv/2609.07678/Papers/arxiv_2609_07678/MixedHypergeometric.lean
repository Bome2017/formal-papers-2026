module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan E. F. Díaz, Ana
   Foulquié-Moreno, Manuel Mañas, "Piñeiro mixed orthogonal polynomials and bidiagonal
   factorization", arXiv:2609.07678, https://arxiv.org/abs/2609.07678. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Generalized Hypergeometric Series, Multi-Indices, and Mixed Orthogonality

Formalization under standard Lean axioms of Sections 1.1 and 1.2 of Branquinho, Díaz,
Foulquié-Moreno, and Mañas, *Piñeiro mixed orthogonal polynomials and bidiagonal factorization*
(`arXiv:2609.07678`):

1. **Generalized hypergeometric series and signed Pochhammer symbols**: algebraic rising and
   integer-indexed Pochhammer symbols, agreement with Euler's Gamma quotient away from poles,
   negative-integer factorial ratios, and termination/origin-parameter evaluations for
   `Hypergeometric.generalized`.
2. **General mixed multiple orthogonal polynomials**: multi-index modulus, standard basis vectors,
   component degree-bound spaces, Type-I and Type-II mixed orthogonality with respect to a
   `q × p` matrix of Borel measures, and homogeneous linear-algebraic existence of nontrivial
   Type-I (`|n| = |m| + 1`) and Type-II (`|m| = |n| + 1`) polynomial tuples.

## Main declarations

* `Papers.arxiv_2609_07678.intPochhammer`,
  `Papers.arxiv_2609_07678.gamma_div_gamma_eq_ascPochhammer`,
  `Papers.arxiv_2609_07678.ascPochhammer_eval_neg_natCast_of_gt`,
  `Papers.arxiv_2609_07678.ascPochhammer_eval_neg_natCast_of_le`,
  `Papers.arxiv_2609_07678.generalized_terminates_of_upper_neg_natCast`,
  `Papers.arxiv_2609_07678.generalized_eq_one_of_exists_upper_zero`.
* `Papers.arxiv_2609_07678.multiIndexModulus`, `Papers.arxiv_2609_07678.stdMultiIndex`,
  `Papers.arxiv_2609_07678.HasMixedDegreeBound`,
  `Papers.arxiv_2609_07678.mixedDegreeSubmodule`,
  `Papers.arxiv_2609_07678.mixedDegreeEquiv`,
  `Papers.arxiv_2609_07678.IsMixedTypeIPoly`, `Papers.arxiv_2609_07678.IsMixedTypeIIPoly`,
  `Papers.arxiv_2609_07678.exists_nontrivial_isMixedTypeIPoly`,
  `Papers.arxiv_2609_07678.exists_nontrivial_isMixedTypeIIPoly`.

## Source correspondence

* Section 1.1 (`\label{eq:negative-pochhammer}`, `\label{HF}`, Remark 1.1):
  `intPochhammer`, `gamma_div_gamma_eq_ascPochhammer`, `ascPochhammer_eval_neg_natCast_of_gt`,
  `ascPochhammer_eval_neg_natCast_of_le`, `generalized_terminates_of_upper_neg_natCast`,
  `generalized_eq_one_of_exists_upper_zero`.
* Section 1.2 (`\label{eq:OMtypeI}`, `\label{eq:OMtypeII}`):
  `multiIndexModulus`, `stdMultiIndex`, `HasMixedDegreeBound`, `IsMixedTypeIPoly`,
  `IsMixedTypeIIPoly`, `exists_nontrivial_isMixedTypeIPoly`, `exists_nontrivial_isMixedTypeIIPoly`.
-/

@[expose] public section

namespace Papers.arxiv_2609_07678

open Finset MeasureTheory Polynomial Set
open scoped BigOperators Nat

/-! ### 1.1 Generalized Hypergeometric Series and Signed Pochhammer Symbols -/

section HypergeometricPreliminaries

/-- Integer-indexed Pochhammer symbol `(z)_n` over a field `K`: `(ascPochhammer K n).eval z` for
`n = (m : ℤ)` (`m : ℕ`) and `((ascPochhammer K (m + 1)).eval (z - (m + 1)))⁻¹` for
`n = Int.negSucc m`. -/
noncomputable def intPochhammer {K : Type*} [Field K] (z : K) : ℤ → K
  | Int.ofNat m => (ascPochhammer K m).eval z
  | Int.negSucc m => ((ascPochhammer K (m + 1)).eval (z - ((m + 1 : ℕ) : K)))⁻¹

theorem intPochhammer_def {K : Type*} [Field K] (z : K) (n : ℤ) :
    intPochhammer z n =
      match n with
      | Int.ofNat m => (ascPochhammer K m).eval z
      | Int.negSucc m => ((ascPochhammer K (m + 1)).eval (z - ((m + 1 : ℕ) : K)))⁻¹ := rfl

@[simp, grind =] theorem intPochhammer_zero {K : Type*} [Field K] (z : K) :
    intPochhammer z 0 = 1 := by simp [intPochhammer]

@[simp, grind =] theorem intPochhammer_natCast {K : Type*} [Field K] (z : K) (n : ℕ) :
    intPochhammer z (n : ℤ) = (ascPochhammer K n).eval z := rfl

theorem intPochhammer_neg_natCast {K : Type*} [Field K] (z : K) (n : ℕ) :
    intPochhammer z (-(n : ℤ)) = ((ascPochhammer K n).eval (z - (n : K)))⁻¹ := by
  rcases n with _ | m
  · simp [intPochhammer]
  · change intPochhammer z (Int.negSucc m) = _; simp [intPochhammer]

/-- Step identity `(z)_{n + 1} = (z + n) * (z)_n` for `intPochhammer` whenever `n ≥ 0` or the
denominator `(z + n)_{-n}` does not vanish. -/
theorem intPochhammer_add_one {K : Type*} [Field K] (z : K) (n : ℤ)
    (h : n < 0 → (ascPochhammer K (-n).toNat).eval (z + (n : K)) ≠ 0) :
    intPochhammer z (n + 1) = (z + (n : K)) * intPochhammer z n := by
  rcases n with m | m
  · have hm : Int.ofNat m = (m : ℤ) := rfl
    rw [hm, ← Nat.cast_add_one, intPochhammer_natCast, intPochhammer_natCast,
      ascPochhammer_succ_eval, Int.cast_natCast, mul_comm]
  · have hcast : (Int.negSucc m : K) = -((m + 1 : ℕ) : K) := Int.cast_negSucc m
    have hne : (ascPochhammer K (m + 1)).eval (z - ((m + 1 : ℕ) : K)) ≠ 0 := by
      simpa [hcast, sub_eq_add_neg] using h (Int.negSucc_lt_zero m)
    have hsplit : (ascPochhammer K (m + 1)).eval (z - ((m + 1 : ℕ) : K)) =
        (z - ((m + 1 : ℕ) : K)) * (ascPochhammer K m).eval (z - (m : K)) := by
      rw [Hypergeometric.ascPochhammer_eval_succ_left]; congr 2; push_cast; ring
    have hfactor_ne : z - ((m + 1 : ℕ) : K) ≠ 0 := left_ne_zero_of_mul (hsplit ▸ hne)
    have hstep : Int.negSucc m + 1 = -(m : ℤ) := by omega
    rw [hstep, intPochhammer_neg_natCast, intPochhammer, hcast, ← sub_eq_add_neg, hsplit, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ hfactor_ne, one_mul]

private lemma complex_gamma_add_nat_eq {z : ℂ} (n : ℕ) (hz : Complex.Gamma z ≠ 0) :
    Complex.Gamma (z + n) = Complex.Gamma z * (ascPochhammer ℂ n).eval z := by
  have hno_pole : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := fun m hm ↦ hz <| by
    have hzm : z = -(m : ℂ) := eq_neg_of_add_eq_zero_left hm
    rw [hzm, Complex.Gamma_neg_nat_eq_zero]
  induction n with
  | zero => simp
  | succ k ih =>
    have hadd : z + ((k + 1 : ℕ) : ℂ) = (z + k) + 1 := by push_cast; ring
    rw [hadd, Complex.Gamma_add_one (z + k) (hno_pole k), ih, ascPochhammer_succ_eval]; ring

/-- Whenever `Complex.Gamma z ≠ 0`, `Γ(z + n) / Γ(z) = (z)_n`. -/
theorem gamma_div_gamma_eq_ascPochhammer {z : ℂ} (n : ℕ) (hz : Complex.Gamma z ≠ 0) :
    Complex.Gamma (z + n) / Complex.Gamma z = (ascPochhammer ℂ n).eval z := by
  rw [complex_gamma_add_nat_eq n hz, mul_div_cancel_left₀ _ hz]

/-- Vanishing of `(-n)_m` when `m > n`. -/
theorem ascPochhammer_eval_neg_natCast_of_gt {R : Type*} [CommRing R] {n m : ℕ} (hnm : n < m) :
    (ascPochhammer R m).eval (-(n : R)) = 0 :=
  ascPochhammer_eval_neg_natCast_of_lt hnm

/-- Factorial-quotient formula `(-n)_m = (-1)^m * n! / (n - m)!` for `m ≤ n` over `[CharZero K]`. -/
theorem ascPochhammer_eval_neg_natCast_of_le {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (hmn : m ≤ n) :
    (ascPochhammer K m).eval (-(n : K)) =
      (-1 : K) ^ m * (n.factorial : K) / ((n - m).factorial : K) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer K (n : K) m, descPochhammer_eval_eq_descFactorial]
  have hsub_ne : ((n - m).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
  have hfac : ((n - m).factorial : K) * (n.descFactorial m : K) = (n.factorial : K) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hmn
  rw [eq_div_iff hsub_ne]
  calc
    (-1 : K) ^ m * (n.descFactorial m : K) * ((n - m).factorial : K) =
        (-1 : K) ^ m * (((n - m).factorial : K) * (n.descFactorial m : K)) := by ring
    _ = (-1 : K) ^ m * (n.factorial : K) := by rw [hfac]

/-- Piecewise evaluation of `(-n)_m` over a characteristic-zero field `K`. -/
theorem ascPochhammer_eval_neg_natCast_eq_ite {K : Type*} [Field K] [CharZero K] (n m : ℕ) :
    (ascPochhammer K m).eval (-(n : K)) =
      if m ≤ n then (-1 : K) ^ m * (n.factorial : K) / ((n - m).factorial : K) else 0 := by
  split_ifs with hmn
  · exact ascPochhammer_eval_neg_natCast_of_le hmn
  · exact ascPochhammer_eval_neg_natCast_of_gt (Nat.lt_of_not_ge hmn)

/-- Termination of `Hypergeometric.generalized` when an upper parameter equals `-(n : K)`. -/
theorem generalized_terminates_of_upper_neg_natCast {K : Type*} [Field K] [TopologicalSpace K]
    {p q : ℕ} {n : ℕ} {a : Fin p → K} (b : Fin q → K) (z : K) {i₀ : Fin p}
    (ha : a i₀ = -(n : K)) :
    Hypergeometric.generalized a b z = Hypergeometric.terminatingGeneralized n a b z :=
  (Hypergeometric.terminatingGeneralized_eq_generalized b z ha).symm

/-- If an upper parameter of `Hypergeometric.generalized` is `0`, the series equals `1`. -/
theorem generalized_eq_one_of_exists_upper_zero {K : Type*} [Field K] [TopologicalSpace K]
    {p q : ℕ} {a : Fin p → K} (b : Fin q → K) (z : K) (ha : ∃ i : Fin p, a i = 0) :
    Hypergeometric.generalized a b z = 1 := by
  rcases ha with ⟨i₀, hi₀⟩; exact Hypergeometric.generalized_eq_one_of_upper_zero b z hi₀

end HypergeometricPreliminaries

/-! ### 1.2 Multi-Indices, Component Degree Bounds, and General Mixed Orthogonality -/

section GeneralMixedOrthogonality

/-- Modulus `|n| = ∑ i, n i` of a multi-index `n : Fin d → ℕ`. -/
abbrev multiIndexModulus {d : ℕ} (n : Fin d → ℕ) : ℕ := ∑ i : Fin d, n i

theorem multiIndexModulus_def {d : ℕ} (n : Fin d → ℕ) :
    multiIndexModulus n = ∑ i : Fin d, n i := rfl

@[simp, grind =] theorem multiIndexModulus_zero (d : ℕ) :
    multiIndexModulus (0 : Fin d → ℕ) = 0 := by simp [multiIndexModulus]

@[simp, grind =] theorem multiIndexModulus_add {d : ℕ} (n n' : Fin d → ℕ) :
    multiIndexModulus (n + n') = multiIndexModulus n + multiIndexModulus n' := by
  simp [multiIndexModulus, Finset.sum_add_distrib]

/-- Standard `k`-th basis multi-index `e_k^{(d)} = Pi.single k 1 : Fin d → ℕ`. -/
def stdMultiIndex (d : ℕ) (k : Fin d) : Fin d → ℕ := Pi.single k 1

theorem stdMultiIndex_def (d : ℕ) (k : Fin d) : stdMultiIndex d k = Pi.single k 1 := rfl

@[simp, grind =] theorem stdMultiIndex_apply_self {d : ℕ} (k : Fin d) :
    stdMultiIndex d k k = 1 := by simp [stdMultiIndex]

theorem stdMultiIndex_apply_of_ne {d : ℕ} {k j : Fin d} (h : j ≠ k) :
    stdMultiIndex d k j = 0 := by simp [stdMultiIndex, h]

@[simp, grind =] theorem multiIndexModulus_stdMultiIndex {d : ℕ} (k : Fin d) :
    multiIndexModulus (stdMultiIndex d k) = 1 := by simp [multiIndexModulus, stdMultiIndex]

/-- If `multiIndexModulus n > 0`, at least one coordinate of `n` is positive. -/
theorem exists_pos_of_multiIndexModulus_pos {d : ℕ} {n : Fin d → ℕ}
    (hn : 0 < multiIndexModulus n) : ∃ i : Fin d, 0 < n i := by
  by_contra h; push Not at h
  have h0 : multiIndexModulus n = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i)
  omega

/-- Componentwise polynomial degree bound `deg P_i < n_i` (`n_i = 0 ⇒ P_i = 0`). -/
def HasMixedDegreeBound {R : Type*} [Semiring R] {d : ℕ} (n : Fin d → ℕ)
    (P : Fin d → R[X]) : Prop := ∀ i : Fin d, P i ∈ Polynomial.degreeLT R (n i)

theorem hasMixedDegreeBound_def {R : Type*} [Semiring R] {d : ℕ} (n : Fin d → ℕ)
    (P : Fin d → R[X]) :
    HasMixedDegreeBound n P ↔ ∀ i : Fin d, P i ∈ Polynomial.degreeLT R (n i) := Iff.rfl

@[simp, grind =] theorem hasMixedDegreeBound_iff_degree_lt {R : Type*} [Semiring R] {d : ℕ}
    {n : Fin d → ℕ} {P : Fin d → R[X]} :
    HasMixedDegreeBound n P ↔ ∀ i : Fin d, (P i).degree < (n i : WithBot ℕ) := by
  simp [HasMixedDegreeBound, Polynomial.mem_degreeLT]

/-- Coefficient vanishing characterization of `HasMixedDegreeBound`. -/
theorem hasMixedDegreeBound_iff_coeff_eq_zero {R : Type*} [Semiring R] {d : ℕ}
    {n : Fin d → ℕ} {P : Fin d → R[X]} :
    HasMixedDegreeBound n P ↔ ∀ i : Fin d, ∀ k : ℕ, n i ≤ k → (P i).coeff k = 0 := by
  simp_rw [hasMixedDegreeBound_iff_degree_lt, Polynomial.degree_lt_iff_coeff_zero]

/-- Explicit `n_i = 0 ⇒ P_i = 0` and `0 < n_i ⇒ natDegree (P i) ≤ n_i - 1` characterization. -/
theorem hasMixedDegreeBound_iff_natDegree {R : Type*} [Semiring R] {d : ℕ}
    {n : Fin d → ℕ} {P : Fin d → R[X]} :
    HasMixedDegreeBound n P ↔
      ∀ i : Fin d, (n i = 0 → P i = 0) ∧ (0 < n i → (P i).natDegree ≤ n i - 1) := by
  rw [hasMixedDegreeBound_iff_degree_lt]
  refine forall_congr' fun i ↦ ?_
  rcases Nat.eq_zero_or_pos (n i) with hi0 | hipos
  · simp [hi0]
  · refine ⟨fun hdeg ↦ ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩, fun ⟨_, hnat⟩ ↦ ?_⟩
    · by_cases hp : P i = 0
      · simp [hp]
      · have hlt := (Polynomial.natDegree_lt_iff_degree_lt hp).mpr hdeg; omega
    · by_cases hp : P i = 0
      · simp [hp]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mp (by omega)

theorem HasMixedDegreeBound.eq_zero_of_eq_zero {R : Type*} [Semiring R] {d : ℕ}
    {n : Fin d → ℕ} {P : Fin d → R[X]} (hP : HasMixedDegreeBound n P) {i : Fin d}
    (hi : n i = 0) : P i = 0 := ((hasMixedDegreeBound_iff_natDegree.mp hP) i).1 hi

theorem HasMixedDegreeBound.natDegree_le {R : Type*} [Semiring R] {d : ℕ}
    {n : Fin d → ℕ} {P : Fin d → R[X]} (hP : HasMixedDegreeBound n P) {i : Fin d}
    (hi : 0 < n i) : (P i).natDegree ≤ n i - 1 := ((hasMixedDegreeBound_iff_natDegree.mp hP) i).2 hi

theorem HasMixedDegreeBound.coeff_eq_zero {R : Type*} [Semiring R] {d : ℕ}
    {n : Fin d → ℕ} {P : Fin d → R[X]} (hP : HasMixedDegreeBound n P) {i : Fin d} {k : ℕ}
    (hk : n i ≤ k) : (P i).coeff k = 0 := (hasMixedDegreeBound_iff_coeff_eq_zero.mp hP) i k hk

theorem HasMixedDegreeBound.mono {R : Type*} [Semiring R] {d : ℕ}
    {n n' : Fin d → ℕ} {P : Fin d → R[X]} (hP : HasMixedDegreeBound n P) (hnn' : n ≤ n') :
    HasMixedDegreeBound n' P := fun i ↦ Polynomial.degreeLT_mono (hnn' i) (hP i)

/-- Monomial expansion `P i = ∑ l ∈ range (n i), monomial l ((P i).coeff l)`. -/
theorem HasMixedDegreeBound.as_sum_range_monomial {R : Type*} [Semiring R] {d : ℕ}
    {n : Fin d → ℕ} {P : Fin d → R[X]} (hP : HasMixedDegreeBound n P) (i : Fin d) :
    P i = ∑ l ∈ range (n i), Polynomial.monomial l ((P i).coeff l) := by
  ext k; rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_monomial]
  by_cases hk : k < n i
  · rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [hlk]
    · intro hmem; exact (hmem (mem_range.mpr hk)).elim
  · rw [hP.coeff_eq_zero (Nat.le_of_not_lt hk), eq_comm]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    simp [ne_of_lt (lt_of_lt_of_le (mem_range.mp hl) (Nat.le_of_not_lt hk))]

/-- Pointwise evaluation expansion `(P i).eval x = ∑ l ∈ range (n i), (P i).coeff l * x ^ l`. -/
theorem HasMixedDegreeBound.eval_eq_sum_range {R : Type*} [CommSemiring R] {d : ℕ}
    {n : Fin d → ℕ} {P : Fin d → R[X]} (hP : HasMixedDegreeBound n P) (i : Fin d) (x : R) :
    (P i).eval x = ∑ l ∈ range (n i), (P i).coeff l * x ^ l := by
  conv_lhs => rw [hP.as_sum_range_monomial i]
  change Polynomial.evalRingHom x (∑ l ∈ range (n i), Polynomial.monomial l ((P i).coeff l)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change (Polynomial.monomial l ((P i).coeff l)).eval x = _; rw [Polynomial.eval_monomial]

theorem HasMixedDegreeBound.eval_eq_sum_fin {R : Type*} [CommSemiring R] {d : ℕ}
    {n : Fin d → ℕ} {P : Fin d → R[X]} (hP : HasMixedDegreeBound n P) (i : Fin d) (x : R) :
    (P i).eval x = ∑ l : Fin (n i), (P i).coeff (l : ℕ) * x ^ (l : ℕ) := by
  rw [hP.eval_eq_sum_range i x, ← Fin.sum_univ_eq_sum_range]

/-- The `R`-submodule `{P : Fin d → R[X] | HasMixedDegreeBound n P}`. -/
noncomputable def mixedDegreeSubmodule (R : Type*) [Semiring R] {d : ℕ} (n : Fin d → ℕ) :
    Submodule R (Fin d → R[X]) :=
  Submodule.pi Set.univ fun i : Fin d ↦ Polynomial.degreeLT R (n i)

@[simp, grind =] theorem mem_mixedDegreeSubmodule {R : Type*} [Semiring R] {d : ℕ}
    {n : Fin d → ℕ} {P : Fin d → R[X]} :
    P ∈ mixedDegreeSubmodule R n ↔ HasMixedDegreeBound n P := by
  simp [mixedDegreeSubmodule, HasMixedDegreeBound]

/-- Canonical `R`-linear equivalence `mixedDegreeSubmodule R n ≃ₗ[R] (Fin |n| → R)`. -/
noncomputable def mixedDegreeEquiv (R : Type*) [Semiring R] {d : ℕ} (n : Fin d → ℕ) :
    mixedDegreeSubmodule R n ≃ₗ[R] (Fin (multiIndexModulus n) → R) where
  toFun P idx :=
    let ik := finSigmaFinEquiv.symm idx
    (P.1 ik.1).coeff (ik.2 : ℕ)
  invFun c :=
    ⟨fun i ↦ ∑ k : Fin (n i), Polynomial.monomial (k : ℕ) (c (finSigmaFinEquiv ⟨i, k⟩)),
      mem_mixedDegreeSubmodule.mpr fun i ↦
        (Polynomial.degreeLT R (n i)).sum_mem fun k _ ↦ Polynomial.monomial_coe_mem_degreeLT k _⟩
  map_add' P₁ P₂ := by ext idx; simp
  map_smul' r P := by ext idx; simp
  left_inv P := by
    ext i l; simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hl : l < n i
    · rw [Finset.sum_eq_single ⟨l, hl⟩]
      · simp only [↓reduceIte]
        have hsym : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, ⟨l, hl⟩⟩ : Σ i, Fin (n i))) =
            ⟨i, ⟨l, hl⟩⟩ := finSigmaFinEquiv.symm_apply_apply _
        exact congrArg (fun p : (i : Fin d) × Fin (n i) ↦ (P.1 p.1).coeff (p.2 : ℕ)) hsym
      · intro k _ hk; rw [ite_eq_right_iff]; intro h; exact (hk (Fin.ext h)).elim
      · intro hmem; exact (hmem (mem_univ _)).elim
    · rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by have := k.2; omega]
      exact ((mem_mixedDegreeSubmodule.mp P.2).coeff_eq_zero (Nat.le_of_not_lt hl)).symm
  right_inv c := by
    ext idx; obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    have hsym : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, k⟩ : Σ i, Fin (n i))) = ⟨i, k⟩ :=
      finSigmaFinEquiv.symm_apply_apply _
    change (∑ k' : Fin (n (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, k⟩ : Σ i, Fin (n i)))).1),
        Polynomial.monomial (k' : ℕ) _).coeff _ = _
    rw [hsym]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; exact ite_eq_right_iff.mpr fun h ↦ (hk' (Fin.ext h)).elim
    · intro hmem; exact (hmem (mem_univ _)).elim

@[simp] theorem mixedDegreeEquiv_apply {R : Type*} [Semiring R] {d : ℕ} (n : Fin d → ℕ)
    (P : mixedDegreeSubmodule R n) (i : Fin d) (k : Fin (n i)) :
    mixedDegreeEquiv R n P (finSigmaFinEquiv ⟨i, k⟩) = (P.1 i).coeff (k : ℕ) :=
  congrArg (fun p : (i : Fin d) × Fin (n i) ↦ (P.1 p.1).coeff (p.2 : ℕ))
    (finSigmaFinEquiv.symm_apply_apply ⟨i, k⟩)

instance instFiniteMixedDegreeSubmodule {K : Type*} [Field K] {d : ℕ} (n : Fin d → ℕ) :
    Module.Finite K (mixedDegreeSubmodule K n) :=
  Module.Finite.equiv (mixedDegreeEquiv K n).symm

@[simp] theorem finrank_mixedDegreeSubmodule (K : Type*) [Field K] {d : ℕ} (n : Fin d → ℕ) :
    Module.finrank K (mixedDegreeSubmodule K n) = multiIndexModulus n := by
  rw [(mixedDegreeEquiv K n).finrank_eq, Module.finrank_fin_fun]

/-- General Type-I mixed multiple orthogonality with respect to a `q × p` measure matrix `μ`. -/
def IsMixedTypeIPoly {p q : ℕ} (Δ : Set ℝ) (μ : Matrix (Fin q) (Fin p) (Measure ℝ))
    (n : Fin p → ℕ) (m : Fin q → ℕ) (A : Fin p → ℝ[X]) : Prop :=
  HasMixedDegreeBound n A ∧
    ∀ (j : Fin q) (k : ℕ), k < m j →
      (∑ i : Fin p, ∫ x in Δ, (A i).eval x * x ^ k ∂(μ j i)) = 0

theorem isMixedTypeIPoly_def {p q : ℕ} (Δ : Set ℝ) (μ : Matrix (Fin q) (Fin p) (Measure ℝ))
    (n : Fin p → ℕ) (m : Fin q → ℕ) (A : Fin p → ℝ[X]) :
    IsMixedTypeIPoly Δ μ n m A ↔
      HasMixedDegreeBound n A ∧
        ∀ (j : Fin q) (k : ℕ), k < m j →
          (∑ i : Fin p, ∫ x in Δ, (A i).eval x * x ^ k ∂(μ j i)) = 0 := Iff.rfl

/-- General Type-II mixed multiple orthogonality with respect to a `q × p` measure matrix `μ`. -/
def IsMixedTypeIIPoly {p q : ℕ} (Δ : Set ℝ) (μ : Matrix (Fin q) (Fin p) (Measure ℝ))
    (n : Fin p → ℕ) (m : Fin q → ℕ) (B : Fin q → ℝ[X]) : Prop :=
  HasMixedDegreeBound m B ∧
    ∀ (i : Fin p) (k : ℕ), k < n i →
      (∑ j : Fin q, ∫ x in Δ, (B j).eval x * x ^ k ∂(μ j i)) = 0

theorem isMixedTypeIIPoly_def {p q : ℕ} (Δ : Set ℝ) (μ : Matrix (Fin q) (Fin p) (Measure ℝ))
    (n : Fin p → ℕ) (m : Fin q → ℕ) (B : Fin q → ℝ[X]) :
    IsMixedTypeIIPoly Δ μ n m B ↔
      HasMixedDegreeBound m B ∧
        ∀ (i : Fin p) (k : ℕ), k < n i →
          (∑ j : Fin q, ∫ x in Δ, (B j).eval x * x ^ k ∂(μ j i)) = 0 := Iff.rfl

private lemma integrableOn_poly_mul_pow_of_moments {Δ : Set ℝ} {ν : Measure ℝ} {N : ℕ}
    (hmom : ∀ r < N, IntegrableOn (fun x : ℝ ↦ x ^ r) Δ ν)
    {P : ℝ[X]} {d k : ℕ} (hP : P ∈ Polynomial.degreeLT ℝ d) (hdk : d + k ≤ N) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * x ^ k) Δ ν := by
  have h1 : HasMixedDegreeBound (fun _ : Fin 1 ↦ d) (fun _ ↦ P) := fun _ ↦ hP
  have heq : (fun x : ℝ ↦ P.eval x * x ^ k) =
      fun x : ℝ ↦ ∑ l ∈ range d, P.coeff l * x ^ (l + k) := by
    ext x; rw [h1.eval_eq_sum_range 0 x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [mul_assoc, ← pow_add]
  rw [heq]
  exact integrable_finsetSum _ fun l hl ↦
    (hmom (l + k) (by have := mem_range.mp hl; omega)).const_mul _

/-- Homogeneous linear-algebraic existence of a nontrivial Type-I tuple whenever `|m| < |n|`. -/
theorem exists_nontrivial_isMixedTypeIPoly_of_lt {p q : ℕ} (Δ : Set ℝ)
    (μ : Matrix (Fin q) (Fin p) (Measure ℝ)) (n : Fin p → ℕ) (m : Fin q → ℕ)
    (hmn : multiIndexModulus m < multiIndexModulus n)
    (hmom : ∀ (j : Fin q) (i : Fin p) (r : ℕ), r < n i + m j →
      IntegrableOn (fun x : ℝ ↦ x ^ r) Δ (μ j i)) :
    ∃ A : Fin p → ℝ[X], A ≠ 0 ∧ IsMixedTypeIPoly Δ μ n m A := by
  let evalMom (A : mixedDegreeSubmodule ℝ n) (j : Fin q) (k : Fin (m j)) : ℝ :=
    ∑ i : Fin p, ∫ x in Δ, (A.1 i).eval x * x ^ (k : ℕ) ∂(μ j i)
  have heval_add (A₁ A₂ : mixedDegreeSubmodule ℝ n) (j : Fin q) (k : Fin (m j)) :
      evalMom (A₁ + A₂) j k = evalMom A₁ j k + evalMom A₂ j k := by
    simp only [evalMom, Submodule.coe_add, Pi.add_apply]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : (fun x : ℝ ↦ (A₁.1 i + A₂.1 i).eval x * x ^ (k : ℕ)) =
        fun x : ℝ ↦ ((A₁.1 i).eval x * x ^ (k : ℕ)) + ((A₂.1 i).eval x * x ^ (k : ℕ)) := by
      ext x; simp [Polynomial.eval_add, add_mul]
    have hA₁i : A₁.1 i ∈ Polynomial.degreeLT ℝ (n i) := (mem_mixedDegreeSubmodule.mp A₁.2) i
    have hA₂i : A₂.1 i ∈ Polynomial.degreeLT ℝ (n i) := (mem_mixedDegreeSubmodule.mp A₂.2) i
    change ∫ x in Δ, (A₁.1 i + A₂.1 i).eval x * x ^ (k : ℕ) ∂(μ j i) = _
    rw [hfun, integral_add
      (integrableOn_poly_mul_pow_of_moments (hmom j i) hA₁i (by omega))
      (integrableOn_poly_mul_pow_of_moments (hmom j i) hA₂i (by omega))]
  have heval_smul (c : ℝ) (A : mixedDegreeSubmodule ℝ n) (j : Fin q) (k : Fin (m j)) :
      evalMom (c • A) j k = c * evalMom A j k := by
    simp only [evalMom, Submodule.coe_smul_of_tower, Pi.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : (fun x : ℝ ↦ (c • A.1 i).eval x * x ^ (k : ℕ)) =
        fun x : ℝ ↦ c * ((A.1 i).eval x * x ^ (k : ℕ)) := by
      ext x; rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
    change ∫ x in Δ, (c • A.1 i).eval x * x ^ (k : ℕ) ∂(μ j i) = _
    rw [hfun, integral_const_mul]
  let L : mixedDegreeSubmodule ℝ n →ₗ[ℝ] (Fin (multiIndexModulus m) → ℝ) :=
    { toFun := fun A idx ↦ evalMom A (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2
      map_add' := fun A₁ A₂ ↦ funext fun idx ↦ heval_add A₁ A₂ _ _
      map_smul' := fun c A ↦ funext fun idx ↦ heval_smul c A _ _ }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker L
    have hle : Module.finrank ℝ (LinearMap.range L) ≤ multiIndexModulus m :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
    rw [finrank_mixedDegreeSubmodule] at hnull; omega
  obtain ⟨⟨A, hA_mem⟩, hA_ker, hA_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp hker_pos)
  refine ⟨A, fun h0 ↦ hA_ne (Subtype.ext h0), mem_mixedDegreeSubmodule.mp hA_mem, ?_⟩
  intro j k hk
  have hval : L ⟨A, hA_mem⟩ (finSigmaFinEquiv ⟨j, ⟨k, hk⟩⟩) = 0 :=
    congrFun (LinearMap.mem_ker.mp hA_ker) (finSigmaFinEquiv ⟨j, ⟨k, hk⟩⟩)
  change evalMom ⟨A, hA_mem⟩
      (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨j, ⟨k, hk⟩⟩ : Σ j, Fin (m j)))).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨j, ⟨k, hk⟩⟩ : Σ j, Fin (m j)))).2 = 0 at hval
  rwa [finSigmaFinEquiv.symm_apply_apply] at hval

/-- Existence of a nontrivial Type-I polynomial tuple when `|n| = |m| + 1`. -/
theorem exists_nontrivial_isMixedTypeIPoly {p q : ℕ} (Δ : Set ℝ)
    (μ : Matrix (Fin q) (Fin p) (Measure ℝ)) (n : Fin p → ℕ) (m : Fin q → ℕ)
    (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    (hmom : ∀ (j : Fin q) (i : Fin p) (r : ℕ), r < n i + m j →
      IntegrableOn (fun x : ℝ ↦ x ^ r) Δ (μ j i)) :
    ∃ A : Fin p → ℝ[X], A ≠ 0 ∧ IsMixedTypeIPoly Δ μ n m A :=
  exists_nontrivial_isMixedTypeIPoly_of_lt Δ μ n m (by omega) hmom

/-- Homogeneous linear-algebraic existence of a nontrivial Type-II tuple whenever `|n| < |m|`. -/
theorem exists_nontrivial_isMixedTypeIIPoly_of_lt {p q : ℕ} (Δ : Set ℝ)
    (μ : Matrix (Fin q) (Fin p) (Measure ℝ)) (n : Fin p → ℕ) (m : Fin q → ℕ)
    (hnm : multiIndexModulus n < multiIndexModulus m)
    (hmom : ∀ (j : Fin q) (i : Fin p) (r : ℕ), r < m j + n i →
      IntegrableOn (fun x : ℝ ↦ x ^ r) Δ (μ j i)) :
    ∃ B : Fin q → ℝ[X], B ≠ 0 ∧ IsMixedTypeIIPoly Δ μ n m B := by
  obtain ⟨B, hB_ne, hB⟩ :=
    exists_nontrivial_isMixedTypeIPoly_of_lt Δ (Matrix.transpose μ) m n hnm
      fun i j r hr ↦ hmom j i r hr
  exact ⟨B, hB_ne, hB.1, fun i k hk ↦ hB.2 i k hk⟩

/-- Existence of a nontrivial Type-II polynomial tuple when `|m| = |n| + 1`. -/
theorem exists_nontrivial_isMixedTypeIIPoly {p q : ℕ} (Δ : Set ℝ)
    (μ : Matrix (Fin q) (Fin p) (Measure ℝ)) (n : Fin p → ℕ) (m : Fin q → ℕ)
    (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (hmom : ∀ (j : Fin q) (i : Fin p) (r : ℕ), r < m j + n i →
      IntegrableOn (fun x : ℝ ↦ x ^ r) Δ (μ j i)) :
    ∃ B : Fin q → ℝ[X], B ≠ 0 ∧ IsMixedTypeIIPoly Δ μ n m B :=
  exists_nontrivial_isMixedTypeIIPoly_of_lt Δ μ n m (by omega) hmom

end GeneralMixedOrthogonality

end Papers.arxiv_2609_07678
