module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Zhang, "A Delsarte Linear Programming
   Approach to the Erdős--Falconer Distance Problem over Finite Fields", arXiv:2606.29965,
   https://arxiv.org/abs/2606.29965v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Kloosterman.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.QuadraticForm.Radical

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Complex
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic

/-!
# Shared Definitions for the Finite Field Erdős--Falconer Distance Problem via Delsarte LP

This module defines the canonical mathematical objects and basic API used throughout the
formalization of *A Delsarte Linear Programming Approach to the Erdős--Falconer Distance Problem
over Finite Fields* (`arXiv:2606.29965`): finite-field parity helpers, quadratic-form distance sets
$\Delta_Q(E)$, the Euclidean form $d(x) = \sum_{i=1}^{2m} x_i^2$, the dual quadratic form
$Q^\perp$ and sign $\varepsilon_Q$, the real-valued Kloosterman matrix $K$, the linear operator
$K\mu$, normalized finite-set averages $\mathbb{E}_\Omega$, and the inner distribution
$(a_0, (a_t)_{t \in T})$ of a subset $E \subseteq \mathbb{F}_q^{2m}$.

## Main declarations

* `Papers.arxiv_2606_29965.ringChar_ne_two_of_odd_card`,
  `Papers.arxiv_2606_29965.two_ne_zero_of_odd_card`,
  `Papers.arxiv_2606_29965.three_le_card_of_odd`,
  `Papers.arxiv_2606_29965.exists_nontrivial_addChar`: odd-order finite field properties and
  existence of nontrivial additive characters.
* `Papers.arxiv_2606_29965.distanceSet`, `Papers.arxiv_2606_29965.euclideanForm`,
  `Papers.arxiv_2606_29965.dualQuadraticForm`, `Papers.arxiv_2606_29965.formSign`:
  quadratic-form distance sets, standard Euclidean form, dual form $Q^\perp$, and sign
  $\varepsilon_Q = \eta(\det A)\eta(-1)^m$.
* `Papers.arxiv_2606_29965.kloostermanSumVal`, `Papers.arxiv_2606_29965.kloostermanMatrix`,
  `Papers.arxiv_2606_29965.kloostermanTransform`, `Papers.arxiv_2606_29965.finiteAvg`:
  real Kloosterman kernel, Kloosterman matrix, transform $K\mu$, and finite-set average.
* `Papers.arxiv_2606_29965.innerDistZero`, `Papers.arxiv_2606_29965.innerDistVal`,
  `Papers.arxiv_2606_29965.nonzeroDistances`,
  `Papers.arxiv_2606_29965.ncard_distanceSet_eq_one_add_card_nonzeroDistances`,
  `Papers.arxiv_2606_29965.ncard_eq_one_add_innerDistZero_add_sum`: inner distribution and
  distance-set cardinality partition.

## Source correspondence

* `main.tex` (`arXiv:2606.29965`):
  - Section 1 & Section 2: `distanceSet`, `euclideanForm`, `kloostermanSumVal`,
    `kloostermanMatrix`, `kloostermanTransform`, `finiteAvg`.
  - Section 3: `dualQuadraticForm`, `formSign`, `innerDistZero`, `innerDistVal`,
    `nonzeroDistances`, `ncard_distanceSet_eq_one_add_card_nonzeroDistances`,
    `ncard_eq_one_add_innerDistZero_add_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29965

open scoped Matrix

/-! ### 1. Odd-order finite field helpers -/

section FiniteFieldHelpers

/-- In a finite field $F$ of odd cardinality, the characteristic is not $2$. -/
theorem ringChar_ne_two_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h2
  obtain ⟨p, hpChar, n, _, hcard⟩ := FiniteField.card' (K := F)
  have hp : p = 2 := by
    have := CharP.eq F hpChar (ringChar.charP F)
    omega
  rw [hp] at hcard
  have heven : Even (Fintype.card F) := by
    rw [hcard]
    exact even_iff_two_dvd.mpr (dvd_pow_self 2 n.pos.ne')
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- In a finite field $F$ of odd cardinality, $(2 : F) \ne 0$. -/
theorem two_ne_zero_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero (ringChar_ne_two_of_odd_card hodd)

/-- Every finite field $F$ of odd cardinality has at least $3$ elements. -/
theorem three_le_card_of_odd {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : 3 ≤ Fintype.card F := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rcases Nat.eq_or_lt_of_le h2 with heq | hlt
  · exfalso
    rw [← heq] at hodd
    exact (by decide : ¬ Odd 2) hodd
  · exact hlt

/-- Every finite field admits a nontrivial complex-valued additive character $\chi \ne 1$. -/
theorem exists_nontrivial_addChar (F : Type*) [Field F] [Finite F] :
    ∃ χ : AddChar F ℂ, χ ≠ 1 := by
  refine ⟨AddChar.FiniteField.primitiveChar_to_Complex F, ?_⟩
  have h1 := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F (one_ne_zero : (1 : F) ≠ 0)
  simpa using h1

end FiniteFieldHelpers

/-! ### 2. Distance sets, Euclidean form, dual quadratic form, and sign -/

section QuadraticForms

/-- Distance set $\Delta_Q(E) = \{Q(x - y) : x, y \in E\}$ associated to a quadratic form $Q$ on
a module $V$ and a subset $E \subseteq V$. -/
def distanceSet {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (E : Set V) : Set F :=
  {d : F | ∃ x ∈ E, ∃ y ∈ E, Q (x - y) = d}

/-- Definitional expansion of `distanceSet`. -/
theorem distanceSet_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (E : Set V) :
    distanceSet Q E = {d : F | ∃ x ∈ E, ∃ y ∈ E, Q (x - y) = d} := by
  rfl

/-- Membership characterization for `distanceSet`. -/
@[simp, grind =]
theorem mem_distanceSet_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (E : Set V) (d : F) :
    d ∈ distanceSet Q E ↔ ∃ x ∈ E, ∃ y ∈ E, Q (x - y) = d := by
  rfl

/-- Whenever $E$ is nonempty, $0 \in \Delta_Q(E)$. -/
theorem zero_mem_distanceSet_of_nonempty {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) {E : Set V} (hE : E.Nonempty) :
    (0 : F) ∈ distanceSet Q E := by
  obtain ⟨x, hx⟩ := hE
  exact ⟨x, hx, x, hx, by simp⟩

/-- Standard diagonal Euclidean quadratic form $d(x) = \sum_{i=1}^n x_i^2$ on $F^n$. -/
def euclideanForm (F : Type*) [Field F] (n : ℕ) : QuadraticForm F (Fin n → F) :=
  QuadraticMap.weightedSumSquares F (fun _ ↦ (1 : F))

/-- Definitional equality for `euclideanForm`. -/
theorem euclideanForm_def (F : Type*) [Field F] (n : ℕ) :
    euclideanForm F n = QuadraticMap.weightedSumSquares F (fun _ ↦ (1 : F)) := by
  rfl

/-- Pointwise evaluation of `euclideanForm`: $d(x) = \sum_{i} x_i^2$. -/
@[simp, grind =]
theorem euclideanForm_apply {F : Type*} [Field F] (n : ℕ) (x : Fin n → F) :
    euclideanForm F n x = ∑ i : Fin n, x i ^ 2 := by
  simp [euclideanForm_def, QuadraticMap.weightedSumSquares_apply, sq]

/-- Over a finite field of odd order, the standard Euclidean quadratic form is nondegenerate. -/
theorem euclideanForm_nondegenerate {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) (n : ℕ) :
    (euclideanForm F n).Nondegenerate := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_odd_card hodd)
  exact QuadraticMap.nondegenerate_weightedSumSquares (fun _ ↦ isRegular_one)

/-- Dual quadratic form $Q^\perp(z) = \frac{1}{4} z^{\mathsf{T}} A^{-1} z$ associated to a
matrix $A$. -/
noncomputable def dualQuadraticForm {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : QuadraticForm F (Fin n → F) :=
  ((4 : F)⁻¹ • A⁻¹).toQuadraticForm'

/-- Definitional equality for `dualQuadraticForm`. -/
theorem dualQuadraticForm_def {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    dualQuadraticForm A = ((4 : F)⁻¹ • A⁻¹).toQuadraticForm' := by
  rfl

/-- Pointwise evaluation of `dualQuadraticForm`. -/
@[simp, grind =]
theorem dualQuadraticForm_apply {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (z : Fin n → F) :
    dualQuadraticForm A z = ((4 : F)⁻¹ • A⁻¹).toQuadraticForm' z := by
  rfl

/-- Quadratic form sign $\varepsilon_Q = \eta(\mathrm{discr}(Q)) \eta(-1)^m \in \{\pm 1\}$ for a
quadratic form $Q$ on $F^{2m}$ when $(2 : F) \ne 0$ (and $0$ otherwise). -/
noncomputable def formSign {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (Q : QuadraticForm F (Fin (2 * m) → F)) : ℝ := by
  classical
  exact if h : (2 : F) ≠ 0 then
    let _ : Invertible (2 : F) := invertibleOfNonzero h
    (quadraticChar F Q.discr' : ℝ) * (quadraticChar F (-1) : ℝ) ^ m
  else 0

/-- Explicit formula for `formSign Q` given `[DecidableEq F]` and `[Invertible (2 : F)]`. -/
theorem formSign_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Invertible (2 : F)]
    {m : ℕ} (Q : QuadraticForm F (Fin (2 * m) → F)) :
    formSign Q = (quadraticChar F Q.discr' : ℝ) * (quadraticChar F (-1) : ℝ) ^ m := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    exact (zero_ne_one : (0 : F) ≠ 1) ((zero_mul _).symm.trans
      ((congrArg (· * ⅟(2 : F)) h0).symm.trans (mul_invOf_self (2 : F))))
  rw [formSign, dite_eq_left h2]
  dsimp only
  convert rfl
  exact Subsingleton.elim _ _

private lemma half_add_self {F : Type*} [Field F] [Invertible (2 : F)] (x : F) :
    ⅟(2 : F) • (x + x) = x := by
  rw [invOf_smul_eq_iff, ← Nat.cast_two, Nat.cast_smul_eq_nsmul, two_nsmul]

/-- Matrix representation of $x^{\mathsf{T}} A x$ for a symmetric matrix $A$. -/
theorem toMatrix'_toQuadraticForm' {F : Type*} [Field F] [Invertible (2 : F)] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hSym : A.IsSymm) :
    A.toQuadraticForm'.toMatrix' = A := by
  ext i j
  rw [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply, Matrix.toQuadraticForm',
    QuadraticMap.associated_apply]
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  have hcalc (u v : Fin n → F) :
      u ⬝ᵥ A *ᵥ v = ∑ a, ∑ b, u a * A a b * v b := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have huv : (Pi.single i (1 : F) + Pi.single j (1 : F)) ⬝ᵥ
      A *ᵥ (Pi.single i (1 : F) + Pi.single j (1 : F)) -
      Pi.single i (1 : F) ⬝ᵥ A *ᵥ Pi.single i (1 : F) -
      Pi.single j (1 : F) ⬝ᵥ A *ᵥ Pi.single j (1 : F) = A i j + A j i := by
    simp only [hcalc, Pi.add_apply, Pi.single_apply]
    simp only [add_mul, mul_add, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    ring
  have hji : A j i = A i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) F ↦ M i j) hSym.eq
  rw [huv, hji]
  exact half_add_self (A i j)

/-- Explicit formula for `formSign` on a symmetric matrix form $Q(x) = x^{\mathsf{T}} A x$. -/
theorem formSign_toQuadraticForm' {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) F}
    (hSym : A.IsSymm) :
    formSign A.toQuadraticForm' = (quadraticChar F A.det : ℝ) * (quadraticChar F (-1) : ℝ) ^ m := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_odd_card hodd)
  rw [formSign_eq, QuadraticForm.discr', toMatrix'_toQuadraticForm' hSym]

end QuadraticForms

/-! ### 3. Kloosterman sums, matrix, transform, and finite averages -/

section KloostermanAndAverage

/-- Real-valued Kloosterman sum $K(a) = \sum_{x \in F^\times} \chi(x + a/x)$ for a complex
additive character $\chi : F \to \mathbb{C}$. -/
noncomputable def kloostermanSumVal {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℂ) (a : F) : ℝ := by
  classical
  exact (AddChar.kloostermanSum χ 1 a).re

/-- Definitional expansion of `kloostermanSumVal` for any `[Fintype Fˣ]` instance. -/
theorem kloostermanSumVal_def {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (χ : AddChar F ℂ) (a : F) :
    kloostermanSumVal χ a = (AddChar.kloostermanSum χ 1 a).re := by
  rw [kloostermanSumVal]
  congr 1
  exact congrArg (fun inst ↦ @AddChar.kloostermanSum F ℂ _ inst _ χ 1 a) (Subsingleton.elim _ _)

/-- Casting `kloostermanSumVal` to `ℂ` recovers `AddChar.kloostermanSum χ 1 a` exactly, since
the Kloosterman sum is real. -/
@[simp]
theorem ofReal_kloostermanSumVal {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (χ : AddChar F ℂ) (a : F) :
    (kloostermanSumVal χ a : ℂ) = AddChar.kloostermanSum χ 1 a := by
  rw [kloostermanSumVal_def]
  exact Complex.ext rfl (AddChar.im_kloostermanSum_eq_zero χ 1 a).symm

/-- Real Kloosterman matrix $K = (K(st))_{s, t \in F^\times}$. -/
noncomputable def kloostermanMatrix {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℂ) : Matrix Fˣ Fˣ ℝ :=
  Matrix.of fun (s t : Fˣ) ↦ kloostermanSumVal χ ((s : F) * (t : F))

/-- Definitional equality for `kloostermanMatrix`. -/
theorem kloostermanMatrix_def {F : Type*} [Field F] [Fintype F] (χ : AddChar F ℂ) :
    kloostermanMatrix χ = Matrix.of fun (s t : Fˣ) ↦ kloostermanSumVal χ ((s : F) * (t : F)) := by
  rfl

/-- Entry evaluation of `kloostermanMatrix`. -/
@[simp, grind =]
theorem kloostermanMatrix_apply {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℂ) (s t : Fˣ) :
    kloostermanMatrix χ s t = kloostermanSumVal χ ((s : F) * (t : F)) := by
  rfl

/-- Symmetry of the Kloosterman matrix: $K^{\mathsf{T}} = K$. -/
theorem kloostermanMatrix_isSymm {F : Type*} [Field F] [Fintype F] (χ : AddChar F ℂ) :
    (kloostermanMatrix χ).IsSymm := by
  ext s t
  simp [mul_comm]

/-- Action $(K\mu)(s) = \sum_{t \in F^\times} K(st)\mu(t)$ of the Kloosterman matrix on a vector
$\mu : F^\times \to \mathbb{R}$. -/
noncomputable def kloostermanTransform {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (χ : AddChar F ℂ) (μ : Fˣ → ℝ) (s : Fˣ) : ℝ :=
  ∑ t : Fˣ, kloostermanSumVal χ ((s : F) * (t : F)) * μ t

/-- Definitional equality for `kloostermanTransform`. -/
theorem kloostermanTransform_def {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (χ : AddChar F ℂ) (μ : Fˣ → ℝ) :
    kloostermanTransform χ μ =
      fun (s : Fˣ) ↦ ∑ t : Fˣ, kloostermanSumVal χ ((s : F) * (t : F)) * μ t := by
  rfl

/-- Pointwise evaluation of `kloostermanTransform`. -/
@[simp, grind =]
theorem kloostermanTransform_apply {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (χ : AddChar F ℂ) (μ : Fˣ → ℝ) (s : Fˣ) :
    kloostermanTransform χ μ s = ∑ t : Fˣ, kloostermanSumVal χ ((s : F) * (t : F)) * μ t := by
  rfl

/-- Matrix-vector characterization: `kloostermanTransform χ μ = kloostermanMatrix χ *ᵥ μ`. -/
theorem kloostermanTransform_eq_mulVec {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (χ : AddChar F ℂ) (μ : Fˣ → ℝ) :
    kloostermanTransform χ μ = kloostermanMatrix χ *ᵥ μ := by
  ext s
  simp [Matrix.mulVec, dotProduct]

/-- Normalized finite-set average $\mathbb{E}_\Omega f = \frac{1}{|\Omega|} \sum_{\omega \in \Omega}
f(\omega)$. -/
noncomputable def finiteAvg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω

/-- Definitional equality for `finiteAvg`. -/
theorem finiteAvg_def {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    finiteAvg f = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω := by
  rfl

/-- Average of a constant function on a nonempty finite set. -/
@[simp]
theorem finiteAvg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    finiteAvg (fun _ : Ω ↦ c) = c := by
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [finiteAvg_def, mul_comm, hpos]

/-- Linearity of `finiteAvg` under addition. -/
theorem finiteAvg_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    finiteAvg (fun ω ↦ f ω + g ω) = finiteAvg f + finiteAvg g := by
  simp [finiteAvg_def, Finset.sum_add_distrib, mul_add]

/-- Linearity of `finiteAvg` under subtraction. -/
theorem finiteAvg_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    finiteAvg (fun ω ↦ f ω - g ω) = finiteAvg f - finiteAvg g := by
  simp [finiteAvg_def, Finset.sum_sub_distrib, mul_sub]

/-- Linearity of `finiteAvg` under negation. -/
theorem finiteAvg_neg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    finiteAvg (fun ω ↦ -f ω) = -finiteAvg f := by
  simp [finiteAvg_def, Finset.sum_neg_distrib]

/-- Homogeneity of `finiteAvg` under scalar multiplication. -/
theorem finiteAvg_smul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    finiteAvg (fun ω ↦ c * f ω) = c * finiteAvg f := by
  simp only [finiteAvg_def, ← Finset.mul_sum]
  ring

end KloostermanAndAverage

/-! ### 4. Inner distribution of a subset and distance-set partition -/

section InnerDistribution

/-- Normalized zero-distance count
$a_0 = |E|^{-1} |\{(x, y) \in E^2 : x \ne y,\, Q(x - y) = 0\}|$
(taking value $0$ on $E = \emptyset$). -/
noncomputable def innerDistZero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (E : Set V) : ℝ :=
  ({p : V × V | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = 0}.ncard : ℝ) /
    (E.ncard : ℝ)

/-- Normalized nonzero-distance count
$a_t = |E|^{-1} |\{(x, y) \in E^2 : x \ne y,\, Q(x - y) = t\}|$ for $t \in F^\times$
(taking value $0$ on $E = \emptyset$). -/
noncomputable def innerDistVal {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (E : Set V) (t : Fˣ) : ℝ :=
  ({p : V × V | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = (t : F)}.ncard : ℝ) /
    (E.ncard : ℝ)

/-- Support $T = \{t \in F^\times : a_t > 0\}$ of nonzero distances determined by $E$. -/
noncomputable def nonzeroDistances {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype Fˣ] (Q : QuadraticForm F V) (E : Set V) : Finset Fˣ := by
  classical
  exact Finset.univ.filter fun t : Fˣ ↦ 0 < innerDistVal Q E t

/-- Definitional formula for `innerDistZero`. -/
theorem innerDistZero_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (E : Set V) :
    innerDistZero Q E =
      ({p : V × V | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = 0}.ncard : ℝ) /
        (E.ncard : ℝ) := by
  rfl

/-- Definitional formula for `innerDistVal`. -/
theorem innerDistVal_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (E : Set V) (t : Fˣ) :
    innerDistVal Q E t =
      ({p : V × V | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = (t : F)}.ncard : ℝ) /
        (E.ncard : ℝ) := by
  rfl

/-- Nonnegativity of `innerDistZero`. -/
theorem innerDistZero_nonneg {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (E : Set V) :
    0 ≤ innerDistZero Q E := by
  rw [innerDistZero_def]
  positivity

/-- Nonnegativity of `innerDistVal`. -/
theorem innerDistVal_nonneg {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (E : Set V) (t : Fˣ) :
    0 ≤ innerDistVal Q E t := by
  rw [innerDistVal_def]
  positivity

/-- On an empty set, `innerDistZero` is $0$. -/
@[simp]
theorem innerDistZero_empty {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) :
    innerDistZero Q ∅ = 0 := by
  simp [innerDistZero_def]

/-- On an empty set, `innerDistVal` is $0$. -/
@[simp]
theorem innerDistVal_empty {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (t : Fˣ) :
    innerDistVal Q ∅ t = 0 := by
  simp [innerDistVal_def]

/-- Membership in `nonzeroDistances Q E` characterizes $a_t > 0$. -/
@[simp, grind =]
theorem mem_nonzeroDistances_iff {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype Fˣ] (Q : QuadraticForm F V) (E : Set V) (t : Fˣ) :
    t ∈ nonzeroDistances Q E ↔ 0 < innerDistVal Q E t := by
  rw [nonzeroDistances]
  simp

/-- On an empty set, `nonzeroDistances` is empty. -/
@[simp]
theorem nonzeroDistances_empty {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype Fˣ] (Q : QuadraticForm F V) :
    nonzeroDistances Q ∅ = ∅ := by
  ext t
  simp

/-- Over a field with finite `E`, a unit $t \in F^\times$ lies in `nonzeroDistances Q E` if and
only if $(t : F) \in \Delta_Q(E)$. -/
theorem mem_nonzeroDistances_iff_mem_distanceSet {F V : Type*} [Field F] [Finite V]
    [AddCommGroup V] [Module F V] [Fintype Fˣ] (Q : QuadraticForm F V) (E : Set V) (t : Fˣ) :
    t ∈ nonzeroDistances Q E ↔ (t : F) ∈ distanceSet Q E := by
  rw [mem_nonzeroDistances_iff, innerDistVal_def, mem_distanceSet_iff]
  set s : Set (V × V) := {p : V × V | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = (t : F)}
  constructor
  · intro hpos
    have hs_pos : 0 < s.ncard := by
      by_contra h0
      have h0' : s.ncard = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.cast_zero, zero_div] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨⟨x, y⟩, hx, hy, _, hQ⟩ := (Set.ncard_pos (Set.toFinite s)).mp hs_pos
    exact ⟨x, hx, y, hy, hQ⟩
  · rintro ⟨x, hx, y, hy, hQ⟩
    have hne : x ≠ y := by
      intro hxy
      rw [hxy, sub_self, map_zero] at hQ
      exact t.ne_zero hQ.symm
    have hs : s.Nonempty := ⟨(x, y), hx, hy, hne, hQ⟩
    have hEne : E.Nonempty := ⟨x, hx⟩
    have hs_pos : 0 < s.ncard := (Set.ncard_pos (Set.toFinite s)).mpr hs
    have hE_pos : 0 < E.ncard := (Set.ncard_pos (Set.toFinite E)).mpr hEne
    exact div_pos (Nat.cast_pos.mpr hs_pos) (Nat.cast_pos.mpr hE_pos)

/-- Distance-set cardinality identity: for nonempty $E$, $|\Delta_Q(E)| = 1 + |T|$. -/
theorem ncard_distanceSet_eq_one_add_card_nonzeroDistances {F V : Type*} [Field F]
    [Fintype Fˣ] [Finite V] [AddCommGroup V] [Module F V] (Q : QuadraticForm F V)
    {E : Set V} (hE : E.Nonempty) :
    (distanceSet Q E).ncard = 1 + (nonzeroDistances Q E).card := by
  have hset : distanceSet Q E =
      insert (0 : F) ((fun t : Fˣ ↦ (t : F)) '' (nonzeroDistances Q E)) := by
    ext d
    simp only [Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
      mem_nonzeroDistances_iff_mem_distanceSet]
    by_cases hd : d = 0
    · subst hd
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ zero_mem_distanceSet_of_nonempty Q hE⟩
    · refine ⟨fun hmem ↦ Or.inr ⟨Units.mk0 d hd, hmem, rfl⟩, fun h ↦ ?_⟩
      rcases h with rfl | ⟨t, ht, rfl⟩
      · exact absurd rfl hd
      · exact ht
  have h0_not_mem : (0 : F) ∉ (fun t : Fˣ ↦ (t : F)) '' (nonzeroDistances Q E) := by
    rintro ⟨t, _, ht⟩
    exact t.ne_zero ht
  rw [hset, Set.ncard_insert_of_notMem h0_not_mem (Set.Finite.image _ (Finset.finite_toSet _)),
    Set.ncard_image_of_injective _ Units.val_injective, Set.ncard_coe_finset, add_comm]

/-- Inner-distribution sum identity: for nonempty $E$, $|E| = 1 + a_0 + \sum_{t \in T} a_t$. -/
theorem ncard_eq_one_add_innerDistZero_add_sum {F V : Type*} [Field F]
    [Fintype Fˣ] [Finite V] [AddCommGroup V] [Module F V] (Q : QuadraticForm F V)
    {E : Set V} (hE : E.Nonempty) :
    (E.ncard : ℝ) = 1 + innerDistZero Q E + ∑ t ∈ nonzeroDistances Q E, innerDistVal Q E t := by
  classical
  let _ := Fintype.ofFinite V
  have hEpos : (0 : ℝ) < (E.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite E)).mpr hE)
  have hsum_all : ∑ t : Fˣ, innerDistVal Q E t =
      ∑ t ∈ nonzeroDistances Q E, innerDistVal Q E t := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_).symm
    have hnot : ¬ 0 < innerDistVal Q E t := by
      simpa [mem_nonzeroDistances_iff] using ht
    exact le_antisymm (le_of_not_gt hnot) (innerDistVal_nonneg Q E t)
  rw [← hsum_all]
  let S0 : Finset (V × V) := Finset.univ.filter fun p : V × V ↦
    p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = 0
  let St (t : Fˣ) : Finset (V × V) := Finset.univ.filter fun p : V × V ↦
    p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = (t : F)
  let Sdiag : Finset (V × V) := Finset.univ.filter fun p : V × V ↦
    p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 = p.2
  let Sall : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.1 ∈ E ∧ p.2 ∈ E
  have hEcard_nat : (E.toFinset).card = E.ncard := by
    have hEfin_eq : (Set.toFinite E).toFinset = E.toFinset := by
      ext x
      simp
    rw [← hEfin_eq, ← Set.ncard_eq_toFinset_card E (Set.toFinite E)]
  have hSall_card : (Sall.card : ℝ) = (E.ncard : ℝ) * (E.ncard : ℝ) := by
    have hEfin : Sall = E.toFinset ×ˢ E.toFinset := by
      ext ⟨x, y⟩
      simp [Sall]
    rw [hEfin, Finset.card_product, hEcard_nat]
    push_cast
    ring
  have hSdiag_card : (Sdiag.card : ℝ) = (E.ncard : ℝ) := by
    let diagEmb : V ↪ V × V := ⟨fun x ↦ (x, x), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
    have hbij : Sdiag = E.toFinset.map diagEmb := by
      ext ⟨x, y⟩
      simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Set.mem_toFinset, diagEmb]
      constructor
      · rintro ⟨hx, _, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨z, hz, hzx⟩
        rcases Prod.ext_iff.mp hzx with ⟨rfl, rfl⟩
        exact ⟨hz, hz, rfl⟩
    rw [hbij, Finset.card_map, hEcard_nat]
  have hpart : Sall = Sdiag ∪ (S0 ∪ Finset.univ.biUnion St) := by
    ext ⟨x, y⟩
    simp only [Sall, Sdiag, S0, St, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, hy⟩
      by_cases hxy : x = y
      · exact Or.inl ⟨hx, hy, hxy⟩
      · by_cases hq : Q (x - y) = 0
        · exact Or.inr (Or.inl ⟨hx, hy, hxy, hq⟩)
        · exact Or.inr (Or.inr ⟨Units.mk0 (Q (x - y)) hq, hx, hy, hxy, rfl⟩)
    · rintro (⟨hx, hy, _⟩ | ⟨hx, hy, _, _⟩ | ⟨t, hx, hy, _, _⟩) <;> exact ⟨hx, hy⟩
  have hdisj1 : Disjoint Sdiag (S0 ∪ Finset.univ.biUnion St) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, S0, St] at h2
    rcases h2 with ⟨_, _, hne, _⟩ | ⟨_, _, _, hne, _⟩ <;> exact hne h1.2.2
  have hdisj2 : Disjoint S0 (Finset.univ.biUnion St) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, St] at h2
    rcases h2 with ⟨t, _, _, _, ht⟩
    exact t.ne_zero (ht.symm.trans h1.2.2.2)
  have hdisj3 : ((Finset.univ : Finset Fˣ) : Set Fˣ).PairwiseDisjoint St := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [St, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (Units.ext (h1.2.2.2.symm.trans h2.2.2.2))
  have hcard_eq : Sall.card = Sdiag.card + S0.card + ∑ t : Fˣ, (St t).card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_biUnion hdisj3, add_assoc]
  have hcard_real : (E.ncard : ℝ) * (E.ncard : ℝ) =
      (E.ncard : ℝ) + (S0.card : ℝ) + ∑ t : Fˣ, ((St t).card : ℝ) := by
    rw [← hSall_card, ← hSdiag_card]
    exact_mod_cast hcard_eq
  have hS0_ncard : ({p : V × V | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = 0} :
      Set (V × V)).ncard = S0.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext ⟨x, y⟩
    simp [S0]
  have hSt_ncard (t : Fˣ) :
      ({p : V × V | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = (t : F)} :
        Set (V × V)).ncard = (St t).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext ⟨x, y⟩
    simp [St]
  rw [innerDistZero_def, hS0_ncard]
  simp_rw [innerDistVal_def, hSt_ncard]
  have hdiv : (E.ncard : ℝ) = ((E.ncard : ℝ) + (S0.card : ℝ) +
      ∑ t : Fˣ, ((St t).card : ℝ)) / (E.ncard : ℝ) := by
    rw [← hcard_real, mul_div_cancel_right₀ _ hEpos.ne']
  conv_lhs => rw [hdiv]
  rw [add_div, add_div, div_self hEpos.ne', Finset.sum_div]

end InnerDistribution

/-! ### 5. Intended-domain non-vacuity check -/

section NonVacuity

/-- Intended-domain witness on $\mathbb{F}_3^2$ with the Euclidean quadratic form: `euclideanForm`
is nondegenerate, its sign is $\varepsilon_Q = -1$, and $\{0, e_0\}$ determines $2$ distances. -/
theorem nonvacuity_witness_zmod3 :
    Odd (Fintype.card (ZMod 3)) ∧
      (euclideanForm (ZMod 3) (2 * 1)).Nondegenerate ∧
      formSign (euclideanForm (ZMod 3) (2 * 1)) = -1 ∧
      (distanceSet (euclideanForm (ZMod 3) (2 * 1))
        ({0, fun i : Fin (2 * 1) ↦ if i = 0 then 1 else 0})).ncard = 2 := by
  have hodd : Odd (Fintype.card (ZMod 3)) := by decide
  refine ⟨hodd, euclideanForm_nondegenerate hodd (2 * 1), ?_, ?_⟩
  · have h2 : (2 : ZMod 3) ≠ 0 := by decide
    let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero h2
    have hdiscr : (euclideanForm (ZMod 3) (2 * 1)).discr' = 1 := by
      rw [euclideanForm_def, QuadraticForm.discr'_weightedSumSquares]
      simp
    rw [formSign_eq, hdiscr, map_one, Int.cast_one, one_mul, pow_one]
    have hneg1 : quadraticChar (ZMod 3) (-1) = -1 := by
      rw [quadraticChar_neg_one (ringChar_ne_two_of_odd_card hodd), ZMod.card]
      decide
    rw [hneg1]
    norm_num
  · let e₀ : Fin (2 * 1) → ZMod 3 := fun i ↦ if i = 0 then 1 else 0
    have hset : distanceSet (euclideanForm (ZMod 3) (2 * 1))
        ({0, e₀} : Set (Fin (2 * 1) → ZMod 3)) = ({0, 1} : Set (ZMod 3)) := by
      ext d
      simp only [mem_distanceSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | rfl, y, rfl | rfl, rfl⟩
        · left; simp
        · right; simp [e₀]
        · right; simp [e₀]
        · left; simp
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, by simp⟩
        · exact ⟨e₀, Or.inr rfl, 0, Or.inl rfl, by simp [e₀]⟩
    rw [hset, Set.ncard_pair (by decide : (0 : ZMod 3) ≠ 1)]

/-- Intended-domain witness on $\mathbb{F}_5^2$ with the Euclidean quadratic form: `euclideanForm`
is nondegenerate, its sign is $\varepsilon_Q = 1$, and $\{0, e_0\}$ determines $2$ distances. -/
theorem nonvacuity_witness_zmod5 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = 5 ∧ Odd (Fintype.card F) ∧
        (euclideanForm F (2 * 1)).Nondegenerate ∧
        formSign (euclideanForm F (2 * 1)) = 1 ∧
        (distanceSet (euclideanForm F (2 * 1))
          ({0, fun i : Fin (2 * 1) ↦ if i = 0 then 1 else 0})).ncard = 2 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨ZMod 5, inferInstance, inferInstance, ZMod.card 5, by decide, ?_, ?_, ?_⟩
  · exact euclideanForm_nondegenerate (by decide) (2 * 1)
  · have h2 : (2 : ZMod 5) ≠ 0 := by
      intro h
      rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h
      exact (by decide : ¬ 5 ∣ 2) h
    let _ : Invertible (2 : ZMod 5) := invertibleOfNonzero h2
    have hdiscr : (euclideanForm (ZMod 5) (2 * 1)).discr' = 1 := by
      rw [euclideanForm_def, QuadraticForm.discr'_weightedSumSquares]
      simp
    rw [formSign_eq, hdiscr, map_one, Int.cast_one, one_mul, pow_one]
    have hm1_ne : (-1 : ZMod 5) ≠ 0 := by
      intro h
      have h' : ((-1 : ℤ) : ZMod 5) = ((0 : ℤ) : ZMod 5) := by simp [h]
      rw [ZMod.intCast_eq_intCast_iff] at h'
      exact (by decide : ¬ (-1 : ℤ) ≡ 0 [ZMOD 5]) h'
    have hm1_sq : (-1 : ZMod 5) = 2 * 2 := by
      have h' : ((-1 : ℤ) : ZMod 5) = ((4 : ℤ) : ZMod 5) :=
        (ZMod.intCast_eq_intCast_iff (-1) 4 5).mpr (by decide)
      calc
        (-1 : ZMod 5) = ((4 : ℤ) : ZMod 5) := by simpa using h'
        _ = 2 * 2 := by norm_num
    have hneg1 : quadraticChar (ZMod 5) (-1) = 1 :=
      (quadraticChar_one_iff_isSquare hm1_ne).mpr ⟨2, hm1_sq⟩
    rw [hneg1]
    norm_num
  · let e₀ : Fin (2 * 1) → ZMod 5 := fun i ↦ if i = 0 then 1 else 0
    have hset : distanceSet (euclideanForm (ZMod 5) (2 * 1))
        ({0, e₀} : Set (Fin (2 * 1) → ZMod 5)) = ({0, 1} : Set (ZMod 5)) := by
      ext d
      simp only [mem_distanceSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | rfl, y, rfl | rfl, rfl⟩
        · left; simp
        · right; simp [e₀]
        · right; simp [e₀]
        · left; simp
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, by simp⟩
        · exact ⟨e₀, Or.inr rfl, 0, Or.inl rfl, by simp [e₀]⟩
    have h01 : (0 : ZMod 5) ≠ 1 := zero_ne_one
    rw [hset, Set.ncard_pair h01]

end NonVacuity

end Papers.arxiv_2606_29965
