module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreyhaan Sarkar, "Degree-Four
   Vector-Coordinate SoS Cannot Detect the MUB Upper Bound", arXiv:2606.13903,
   https://arxiv.org/abs/2606.13903. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Vector-Coordinate MUB Systems and Classical Equivalence

This module formalizes the vector-coordinate polynomial formulations of mutually unbiased bases
(MUBs) in `ℂ^d`: the real-coordinate quartic equality formulation and the `2 × 2` Hermitian
semidefinite formulation, together with their degree bounds and classical equivalence.

## Main declarations

* `Papers.arxiv_2606_13903.CoordIdx`, `reVar`, `imVar`: real and imaginary vector-coordinate
  indeterminates for `m` bases of `d` vectors in `ℂ^d`.
* `reInnerPoly`, `imInnerPoly`, `normSqInnerPoly`: real-coordinate polynomial expressions for the
  real part, imaginary part, and squared modulus of inner products `⟨v_i^(k), v_j^(ℓ)⟩`.
* `sameBasisRePoly`, `sameBasisImPoly`, `quarticCrossPoly`, `sameBasisEqSet`, `quarticMUBEqSet`:
  quadratic same-basis orthonormality polynomials and quartic cross-basis polynomials.
* `coordPolyℂ`, `conjCoordPolyℂ`, `innerPolyℂ`, `innerPolyℂ_def`, `lmiMatrixPoly`: complex
  coordinate polynomials and the `2 × 2` Hermitian matrix polynomial for cross-coherence
  inequalities.
* `vecCoords`, `evalLmiMatrix`: evaluation on concrete vector families
  `v : Fin m → Fin d → Fin d → ℂ`.
* `totalDegree_quarticCrossPoly_eq_four`, `totalDegree_lmiMatrixPoly_le`: exact degree `4` for
  cross-basis quartic constraints and degree at most `2` for the LMI matrix entries.
* `IsOrthonormalBasisSystem`, `IsMUBSystem`, `isOrthonormalBasisSystem_iff_eval_sameBasisEqSet`,
  `isMUBSystem_iff_eval_quarticMUBEqSet`, `isMUBSystem_iff_eval_lmi_posSemidef`: classical
  equivalence between MUBs, the quartic equality system, and the `2 × 2` Hermitian LMI system.

## Source correspondence

* `mub_degree4_sos_lower_bound_arxiv_final.tex` (Sections 1–3,
  lines 118–166): vector-coordinate variables, same-basis quadratic equations, quartic cross-basis
  equations, `2 × 2` Hermitian LMI constraints, and classical equivalence with mutual
  unbiasedness.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_13903

open scoped ComplexOrder Matrix

/-! ### Vector-coordinate indeterminates and inner-product polynomials -/

/-- Index type `(k, i, r, c)` for the real (`c = 0`) and imaginary (`c = 1`) parts of the `r`-th
coordinate of the `i`-th vector in the `k`-th basis of `ℂ^d`. -/
abbrev CoordIdx (m d : ℕ) : Type :=
  Fin m × Fin d × Fin d × Fin 2

/-- Real part indeterminate for the `r`-th coordinate of `v_i^(k)`. -/
def reVar {m d : ℕ} (k : Fin m) (i r : Fin d) : MvPolynomial (CoordIdx m d) ℝ :=
  MvPolynomial.X (k, i, r, 0)

/-- Definitional unfolding of `reVar`. -/
theorem reVar_def {m d : ℕ} (k : Fin m) (i r : Fin d) :
    reVar k i r = (MvPolynomial.X (k, i, r, 0) : MvPolynomial (CoordIdx m d) ℝ) := rfl

/-- Imaginary part indeterminate for the `r`-th coordinate of `v_i^(k)`. -/
def imVar {m d : ℕ} (k : Fin m) (i r : Fin d) : MvPolynomial (CoordIdx m d) ℝ :=
  MvPolynomial.X (k, i, r, 1)

/-- Definitional unfolding of `imVar`. -/
theorem imVar_def {m d : ℕ} (k : Fin m) (i r : Fin d) :
    imVar k i r = (MvPolynomial.X (k, i, r, 1) : MvPolynomial (CoordIdx m d) ℝ) := rfl

/-- Polynomial representing `Re ⟨v_i^(k), v_j^(ℓ)⟩ = ∑ r, (Re x_r Re y_r + Im x_r Im y_r)`. -/
def reInnerPoly {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    MvPolynomial (CoordIdx m d) ℝ :=
  ∑ r : Fin d, (reVar k i r * reVar ℓ j r + imVar k i r * imVar ℓ j r)

/-- Definitional unfolding of `reInnerPoly`. -/
theorem reInnerPoly_def {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    reInnerPoly k i ℓ j =
      ∑ r : Fin d, (reVar k i r * reVar ℓ j r + imVar k i r * imVar ℓ j r) := rfl

/-- Polynomial representing `Im ⟨v_i^(k), v_j^(ℓ)⟩ = ∑ r, (Re x_r Im y_r - Im x_r Re y_r)`. -/
def imInnerPoly {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    MvPolynomial (CoordIdx m d) ℝ :=
  ∑ r : Fin d, (reVar k i r * imVar ℓ j r - imVar k i r * reVar ℓ j r)

/-- Definitional unfolding of `imInnerPoly`. -/
theorem imInnerPoly_def {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    imInnerPoly k i ℓ j =
      ∑ r : Fin d, (reVar k i r * imVar ℓ j r - imVar k i r * reVar ℓ j r) := rfl

/-- Quartic polynomial representing `|⟨v_i^(k), v_j^(ℓ)⟩|^2`. -/
def normSqInnerPoly {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    MvPolynomial (CoordIdx m d) ℝ :=
  reInnerPoly k i ℓ j ^ 2 + imInnerPoly k i ℓ j ^ 2

/-- Definitional unfolding of `normSqInnerPoly`. -/
theorem normSqInnerPoly_def {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    normSqInnerPoly k i ℓ j = reInnerPoly k i ℓ j ^ 2 + imInnerPoly k i ℓ j ^ 2 := rfl

/-! ### Constraint polynomials and constraint sets -/

/-- Same-basis orthonormality real-part polynomial `Re ⟨v_i^(k), v_j^(k)⟩ - δ_{ij}`. -/
def sameBasisRePoly {m d : ℕ} (k : Fin m) (i j : Fin d) : MvPolynomial (CoordIdx m d) ℝ :=
  reInnerPoly k i k j - MvPolynomial.C (if i = j then 1 else 0)

/-- Definitional unfolding of `sameBasisRePoly`. -/
theorem sameBasisRePoly_def {m d : ℕ} (k : Fin m) (i j : Fin d) :
    sameBasisRePoly k i j = reInnerPoly k i k j - MvPolynomial.C (if i = j then 1 else 0) := rfl

/-- Same-basis orthonormality imaginary-part polynomial `Im ⟨v_i^(k), v_j^(k)⟩`. -/
def sameBasisImPoly {m d : ℕ} (k : Fin m) (i j : Fin d) : MvPolynomial (CoordIdx m d) ℝ :=
  imInnerPoly k i k j

/-- Definitional unfolding of `sameBasisImPoly`. -/
theorem sameBasisImPoly_def {m d : ℕ} (k : Fin m) (i j : Fin d) :
    sameBasisImPoly k i j = imInnerPoly k i k j := rfl

/-- Quartic cross-basis unbiasedness polynomial `|⟨v_i^(k), v_j^(ℓ)⟩|^2 - 1 / d`. -/
def quarticCrossPoly {m : ℕ} (d : ℕ) (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    MvPolynomial (CoordIdx m d) ℝ :=
  normSqInnerPoly k i ℓ j - MvPolynomial.C (1 / (d : ℝ))

/-- Definitional unfolding of `quarticCrossPoly`. -/
theorem quarticCrossPoly_def {m : ℕ} (d : ℕ) (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    quarticCrossPoly d k i ℓ j = normSqInnerPoly k i ℓ j - MvPolynomial.C (1 / (d : ℝ)) := rfl

/-- Set of quadratic same-basis orthonormality constraint polynomials. -/
def sameBasisEqSet (m d : ℕ) : Set (MvPolynomial (CoordIdx m d) ℝ) :=
  {p | ∃ k : Fin m, ∃ i j : Fin d, p = sameBasisRePoly k i j ∨ p = sameBasisImPoly k i j}

/-- Definitional unfolding of `sameBasisEqSet`. -/
theorem sameBasisEqSet_def (m d : ℕ) :
    sameBasisEqSet m d =
      {p | ∃ k : Fin m, ∃ i j : Fin d, p = sameBasisRePoly k i j ∨ p = sameBasisImPoly k i j} :=
  rfl

/-- Membership characterization for `sameBasisEqSet`. -/
@[simp, grind =]
theorem mem_sameBasisEqSet {m d : ℕ} {p : MvPolynomial (CoordIdx m d) ℝ} :
    p ∈ sameBasisEqSet m d ↔
      ∃ k : Fin m, ∃ i j : Fin d, p = sameBasisRePoly k i j ∨ p = sameBasisImPoly k i j :=
  Iff.rfl

/-- Set of all equality constraints in the quartic vector-coordinate MUB formulation. -/
def quarticMUBEqSet (m d : ℕ) : Set (MvPolynomial (CoordIdx m d) ℝ) :=
  sameBasisEqSet m d ∪
    {p | ∃ k ℓ : Fin m, k ≠ ℓ ∧ ∃ i j : Fin d, p = quarticCrossPoly d k i ℓ j}

/-- Definitional unfolding of `quarticMUBEqSet`. -/
theorem quarticMUBEqSet_def (m d : ℕ) :
    quarticMUBEqSet m d =
      sameBasisEqSet m d ∪
        {p | ∃ k ℓ : Fin m, k ≠ ℓ ∧ ∃ i j : Fin d, p = quarticCrossPoly d k i ℓ j} :=
  rfl

/-- Membership characterization for `quarticMUBEqSet`. -/
@[simp, grind =]
theorem mem_quarticMUBEqSet {m d : ℕ} {p : MvPolynomial (CoordIdx m d) ℝ} :
    p ∈ quarticMUBEqSet m d ↔
      p ∈ sameBasisEqSet m d ∨
        ∃ k ℓ : Fin m, k ≠ ℓ ∧ ∃ i j : Fin d, p = quarticCrossPoly d k i ℓ j :=
  Iff.rfl

/-! ### Complex coordinate polynomials and the `2 × 2` Hermitian LMI matrix -/

/-- Complex coordinate polynomial `(v_i^(k))_r = x_{k,i,r,0} + i x_{k,i,r,1}`. -/
def coordPolyℂ {m d : ℕ} (k : Fin m) (i r : Fin d) : MvPolynomial (CoordIdx m d) ℂ :=
  MvPolynomial.map Complex.ofRealHom (reVar k i r) +
    MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (imVar k i r)

/-- Definitional unfolding of `coordPolyℂ`. -/
theorem coordPolyℂ_def {m d : ℕ} (k : Fin m) (i r : Fin d) :
    coordPolyℂ k i r =
      MvPolynomial.map Complex.ofRealHom (reVar k i r) +
        MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (imVar k i r) := rfl

/-- Conjugated complex coordinate polynomial `conj (v_i^(k))_r = x_{k,i,r,0} - i x_{k,i,r,1}`. -/
def conjCoordPolyℂ {m d : ℕ} (k : Fin m) (i r : Fin d) : MvPolynomial (CoordIdx m d) ℂ :=
  MvPolynomial.map Complex.ofRealHom (reVar k i r) -
    MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (imVar k i r)

/-- Definitional unfolding of `conjCoordPolyℂ`. -/
theorem conjCoordPolyℂ_def {m d : ℕ} (k : Fin m) (i r : Fin d) :
    conjCoordPolyℂ k i r =
      MvPolynomial.map Complex.ofRealHom (reVar k i r) -
        MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (imVar k i r) := rfl

/-- Complex inner product polynomial `⟨v_i^(k), v_j^(ℓ)⟩ = ∑ r, conj (v_i^(k))_r * (v_j^(ℓ))_r`. -/
def innerPolyℂ {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    MvPolynomial (CoordIdx m d) ℂ :=
  ∑ r : Fin d, conjCoordPolyℂ k i r * coordPolyℂ ℓ j r

/-- Definitional unfolding of `innerPolyℂ`. -/
theorem innerPolyℂ_def {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    innerPolyℂ k i ℓ j = ∑ r : Fin d, conjCoordPolyℂ k i r * coordPolyℂ ℓ j r := rfl

/-- Express the complex inner-product polynomial `innerPolyℂ` in terms of `reInnerPoly` and
`imInnerPoly`. -/
theorem innerPolyℂ_eq_re_add_I_im {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    innerPolyℂ k i ℓ j =
      MvPolynomial.map Complex.ofRealHom (reInnerPoly k i ℓ j) +
        MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (imInnerPoly k i ℓ j) := by
  simp only [innerPolyℂ, conjCoordPolyℂ, coordPolyℂ, reInnerPoly, imInnerPoly, map_sum, map_add,
    map_sub, map_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hI : (MvPolynomial.C Complex.I : MvPolynomial (CoordIdx m d) ℂ) ^ 2 = -1 := by
    rw [← MvPolynomial.C_pow, Complex.I_sq, MvPolynomial.C_neg, MvPolynomial.C_1]
  ring_nf
  rw [hI]
  ring

/-- The `2 × 2` Hermitian matrix polynomial encoding the cross-coherence LMI
`|[1/√d, ⟨v_i^(k), v_j^(ℓ)⟩; ⟨v_j^(ℓ), v_i^(k)⟩, 1/√d]| ⪰ 0`. -/
def lmiMatrixPoly {m : ℕ} (d : ℕ) (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (CoordIdx m d) ℂ) :=
  Matrix.of fun r s ↦
    match r, s with
    | 0, 0 => MvPolynomial.C (1 / Real.sqrt d : ℂ)
    | 0, 1 => innerPolyℂ k i ℓ j
    | 1, 0 => innerPolyℂ ℓ j k i
    | 1, 1 => MvPolynomial.C (1 / Real.sqrt d : ℂ)

/-- Definitional unfolding of `lmiMatrixPoly`. -/
theorem lmiMatrixPoly_def {m : ℕ} (d : ℕ) (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    lmiMatrixPoly d k i ℓ j =
      Matrix.of fun r s ↦
        match r, s with
        | 0, 0 => MvPolynomial.C (1 / Real.sqrt d : ℂ)
        | 0, 1 => innerPolyℂ k i ℓ j
        | 1, 0 => innerPolyℂ ℓ j k i
        | 1, 1 => MvPolynomial.C (1 / Real.sqrt d : ℂ) := rfl

/-- Entrywise evaluation of `lmiMatrixPoly`. -/
@[simp, grind =]
theorem lmiMatrixPoly_apply {m : ℕ} (d : ℕ) (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d)
    (r s : Fin 2) :
    lmiMatrixPoly d k i ℓ j r s =
      match r, s with
      | 0, 0 => MvPolynomial.C (1 / Real.sqrt d : ℂ)
      | 0, 1 => innerPolyℂ k i ℓ j
      | 1, 0 => innerPolyℂ ℓ j k i
      | 1, 1 => MvPolynomial.C (1 / Real.sqrt d : ℂ) := rfl

/-! ### Evaluation on vector families -/

/-- Real coordinate vector extracted from `v : Fin m → Fin d → Fin d → ℂ`. -/
def vecCoords {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) : CoordIdx m d → ℝ :=
  fun idx ↦ if idx.2.2.2 = 0 then (v idx.1 idx.2.1 idx.2.2.1).re else (v idx.1 idx.2.1 idx.2.2.1).im

/-- Definitional unfolding of `vecCoords`. -/
theorem vecCoords_def {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) :
    vecCoords v = fun idx ↦
      if idx.2.2.2 = 0 then (v idx.1 idx.2.1 idx.2.2.1).re else (v idx.1 idx.2.1 idx.2.2.1).im :=
  rfl

/-- Entrywise evaluation of `vecCoords`. -/
@[simp, grind =]
theorem vecCoords_apply {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) (idx : CoordIdx m d) :
    vecCoords v idx =
      if idx.2.2.2 = 0 then (v idx.1 idx.2.1 idx.2.2.1).re else (v idx.1 idx.2.1 idx.2.2.1).im :=
  rfl

/-- Evaluating `reVar k i r` at `vecCoords v` returns `(v k i r).re`. -/
@[simp]
theorem eval_reVar {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) (k : Fin m) (i r : Fin d) :
    MvPolynomial.eval (vecCoords v) (reVar k i r) = (v k i r).re := by
  simp [reVar, vecCoords]

/-- Evaluating `imVar k i r` at `vecCoords v` returns `(v k i r).im`. -/
@[simp]
theorem eval_imVar {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) (k : Fin m) (i r : Fin d) :
    MvPolynomial.eval (vecCoords v) (imVar k i r) = (v k i r).im := by
  simp [imVar, vecCoords]

/-- Evaluating `reInnerPoly k i ℓ j` at `vecCoords v` returns `Re ⟨v_i^(k), v_j^(ℓ)⟩`. -/
@[simp]
theorem eval_reInnerPoly {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ)
    (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    MvPolynomial.eval (vecCoords v) (reInnerPoly k i ℓ j) = (star (v k i) ⬝ᵥ v ℓ j).re := by
  simp [reInnerPoly, dotProduct, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]

/-- Evaluating `imInnerPoly k i ℓ j` at `vecCoords v` returns `Im ⟨v_i^(k), v_j^(ℓ)⟩`. -/
@[simp]
theorem eval_imInnerPoly {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ)
    (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    MvPolynomial.eval (vecCoords v) (imInnerPoly k i ℓ j) = (star (v k i) ⬝ᵥ v ℓ j).im := by
  simp [imInnerPoly, dotProduct, Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    sub_eq_add_neg]

/-- Evaluating `normSqInnerPoly k i ℓ j` at `vecCoords v` returns `|⟨v_i^(k), v_j^(ℓ)⟩|^2`. -/
@[simp]
theorem eval_normSqInnerPoly {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ)
    (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    MvPolynomial.eval (vecCoords v) (normSqInnerPoly k i ℓ j) =
      Complex.normSq (star (v k i) ⬝ᵥ v ℓ j) := by
  simp [normSqInnerPoly, Complex.normSq_apply, pow_two]

/-- Evaluating `sameBasisRePoly k i j` at `vecCoords v` returns
`Re ⟨v_i^(k), v_j^(k)⟩ - δ_{ij}`. -/
@[simp]
theorem eval_sameBasisRePoly {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ)
    (k : Fin m) (i j : Fin d) :
    MvPolynomial.eval (vecCoords v) (sameBasisRePoly k i j) =
      (star (v k i) ⬝ᵥ v k j).re - if i = j then 1 else 0 := by
  simp [sameBasisRePoly]

/-- Evaluating `sameBasisImPoly k i j` at `vecCoords v` returns `Im ⟨v_i^(k), v_j^(k)⟩`. -/
@[simp]
theorem eval_sameBasisImPoly {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ)
    (k : Fin m) (i j : Fin d) :
    MvPolynomial.eval (vecCoords v) (sameBasisImPoly k i j) = (star (v k i) ⬝ᵥ v k j).im := by
  simp [sameBasisImPoly]

/-- Evaluating `quarticCrossPoly d k i ℓ j` at `vecCoords v` returns
`|⟨v_i^(k), v_j^(ℓ)⟩|^2 - 1 / d`. -/
@[simp]
theorem eval_quarticCrossPoly {m : ℕ} (d : ℕ) (v : Fin m → Fin d → Fin d → ℂ)
    (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    MvPolynomial.eval (vecCoords v) (quarticCrossPoly d k i ℓ j) =
      Complex.normSq (star (v k i) ⬝ᵥ v ℓ j) - 1 / (d : ℝ) := by
  simp [quarticCrossPoly]

private theorem eval_map_ofReal {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ)
    (p : MvPolynomial (CoordIdx m d) ℝ) :
    MvPolynomial.eval (Complex.ofReal ∘ vecCoords v) (MvPolynomial.map Complex.ofRealHom p) =
      (MvPolynomial.eval (vecCoords v) p : ℂ) := by
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.hom_eval₂ p (RingHom.id ℝ) Complex.ofRealHom (vecCoords v)).symm

/-- Evaluating `coordPolyℂ k i r` at `Complex.ofReal ∘ vecCoords v` returns `v k i r`. -/
@[simp]
theorem eval_coordPolyℂ {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) (k : Fin m) (i r : Fin d) :
    MvPolynomial.eval (Complex.ofReal ∘ vecCoords v) (coordPolyℂ k i r) = v k i r := by
  simp only [coordPolyℂ, map_add, map_mul, MvPolynomial.eval_C, eval_map_ofReal, eval_reVar,
    eval_imVar]
  exact Complex.ext (by simp) (by simp)

/-- Evaluating `conjCoordPolyℂ k i r` at `Complex.ofReal ∘ vecCoords v` returns
`star (v k i r)`. -/
@[simp]
theorem eval_conjCoordPolyℂ {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) (k : Fin m) (i r : Fin d) :
    MvPolynomial.eval (Complex.ofReal ∘ vecCoords v) (conjCoordPolyℂ k i r) = star (v k i r) := by
  simp only [conjCoordPolyℂ, map_sub, map_mul, MvPolynomial.eval_C, eval_map_ofReal, eval_reVar,
    eval_imVar]
  exact Complex.ext (by simp) (by simp)

/-- Evaluating `innerPolyℂ k i ℓ j` at `Complex.ofReal ∘ vecCoords v` returns
`⟨v_i^(k), v_j^(ℓ)⟩`. -/
@[simp]
theorem eval_innerPolyℂ {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ)
    (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    MvPolynomial.eval (Complex.ofReal ∘ vecCoords v) (innerPolyℂ k i ℓ j) =
      star (v k i) ⬝ᵥ v ℓ j := by
  simp [innerPolyℂ, dotProduct]

/-- Evaluation of the `2 × 2` Hermitian LMI matrix polynomial on vector family `v`. -/
def evalLmiMatrix {m : ℕ} (d : ℕ) (v : Fin m → Fin d → Fin d → ℂ)
    (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) : Matrix (Fin 2) (Fin 2) ℂ :=
  (lmiMatrixPoly d k i ℓ j).map (MvPolynomial.eval (Complex.ofReal ∘ vecCoords v))

/-- Definitional unfolding of `evalLmiMatrix`. -/
theorem evalLmiMatrix_def {m : ℕ} (d : ℕ) (v : Fin m → Fin d → Fin d → ℂ)
    (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    evalLmiMatrix d v k i ℓ j =
      (lmiMatrixPoly d k i ℓ j).map (MvPolynomial.eval (Complex.ofReal ∘ vecCoords v)) :=
  rfl

/-- Entrywise formula for `evalLmiMatrix`. -/
@[simp, grind =]
theorem evalLmiMatrix_apply {m : ℕ} (d : ℕ) (v : Fin m → Fin d → Fin d → ℂ)
    (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) (r s : Fin 2) :
    evalLmiMatrix d v k i ℓ j r s =
      match r, s with
      | 0, 0 => (1 / Real.sqrt d : ℂ)
      | 0, 1 => star (v k i) ⬝ᵥ v ℓ j
      | 1, 0 => star (v ℓ j) ⬝ᵥ v k i
      | 1, 1 => (1 / Real.sqrt d : ℂ) := by
  fin_cases r <;> fin_cases s <;> simp [evalLmiMatrix, lmiMatrixPoly]

/-- The evaluated `2 × 2` LMI matrix `evalLmiMatrix d v k i ℓ j` is Hermitian. -/
theorem evalLmiMatrix_isHermitian {m : ℕ} (d : ℕ) (v : Fin m → Fin d → Fin d → ℂ)
    (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    (evalLmiMatrix d v k i ℓ j).IsHermitian := by
  refine Matrix.IsHermitian.ext fun r s ↦ ?_
  fin_cases r <;> fin_cases s
  · simp
  · simp [dotProduct, mul_comm]
  · simp [dotProduct, mul_comm]
  · simp

/-! ### Degree bounds -/

private theorem totalDegree_reVar_le {m d : ℕ} (k : Fin m) (i r : Fin d) :
    (reVar k i r).totalDegree ≤ 1 := by
  simp [reVar]

private theorem totalDegree_imVar_le {m d : ℕ} (k : Fin m) (i r : Fin d) :
    (imVar k i r).totalDegree ≤ 1 := by
  simp [imVar]

/-- The real inner-product polynomial `reInnerPoly k i ℓ j` has total degree at most `2`. -/
theorem totalDegree_reInnerPoly_le {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    (reInnerPoly k i ℓ j).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (add_le_add (totalDegree_reVar_le k i r) (totalDegree_reVar_le ℓ j r))
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (add_le_add (totalDegree_imVar_le k i r) (totalDegree_imVar_le ℓ j r))

/-- The imaginary inner-product polynomial `imInnerPoly k i ℓ j` has total degree at most `2`. -/
theorem totalDegree_imInnerPoly_le {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    (imInnerPoly k i ℓ j).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (add_le_add (totalDegree_reVar_le k i r) (totalDegree_imVar_le ℓ j r))
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (add_le_add (totalDegree_imVar_le k i r) (totalDegree_reVar_le ℓ j r))

/-- The squared-norm inner-product polynomial `normSqInnerPoly k i ℓ j` has total degree at most
`4`. -/
theorem totalDegree_normSqInnerPoly_le {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    (normSqInnerPoly k i ℓ j).totalDegree ≤ 4 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_pow _ 2).trans
      (Nat.mul_le_mul_left 2 (totalDegree_reInnerPoly_le k i ℓ j))
  · exact (MvPolynomial.totalDegree_pow _ 2).trans
      (Nat.mul_le_mul_left 2 (totalDegree_imInnerPoly_le k i ℓ j))

/-- Each same-basis real-part constraint `sameBasisRePoly k i j` has total degree at most `2`. -/
theorem totalDegree_sameBasisRePoly_le {m d : ℕ} (k : Fin m) (i j : Fin d) :
    (sameBasisRePoly k i j).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_sub_C_le _ _).trans (totalDegree_reInnerPoly_le k i k j)

/-- Each same-basis imaginary-part constraint `sameBasisImPoly k i j` has total degree at most
`2`. -/
theorem totalDegree_sameBasisImPoly_le {m d : ℕ} (k : Fin m) (i j : Fin d) :
    (sameBasisImPoly k i j).totalDegree ≤ 2 :=
  totalDegree_imInnerPoly_le k i k j

/-- Each quartic cross-basis constraint `quarticCrossPoly d k i ℓ j` has total degree at most
`4`. -/
theorem totalDegree_quarticCrossPoly_le {m : ℕ} (d : ℕ) (k : Fin m) (i : Fin d) (ℓ : Fin m)
    (j : Fin d) : (quarticCrossPoly d k i ℓ j).totalDegree ≤ 4 :=
  (MvPolynomial.totalDegree_sub_C_le _ _).trans (totalDegree_normSqInnerPoly_le k i ℓ j)

private theorem totalDegree_coordPolyℂ_le {m d : ℕ} (k : Fin m) (i r : Fin d) :
    (coordPolyℂ k i r).totalDegree ≤ 1 := by
  simp only [coordPolyℂ, reVar, imVar, MvPolynomial.map_X]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp

private theorem totalDegree_conjCoordPolyℂ_le {m d : ℕ} (k : Fin m) (i r : Fin d) :
    (conjCoordPolyℂ k i r).totalDegree ≤ 1 := by
  simp only [conjCoordPolyℂ, reVar, imVar, MvPolynomial.map_X]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · simp
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp

/-- Every entry of the `2 × 2` Hermitian LMI matrix polynomial `lmiMatrixPoly d k i ℓ j` has
total degree at most `2`. -/
theorem totalDegree_lmiMatrixPoly_le {m : ℕ} (d : ℕ) (k : Fin m) (i : Fin d) (ℓ : Fin m)
    (j : Fin d) (r s : Fin 2) : (lmiMatrixPoly d k i ℓ j r s).totalDegree ≤ 2 := by
  have hinner (a : Fin m) (b : Fin d) (c : Fin m) (e : Fin d) :
      (innerPolyℂ a b c e).totalDegree ≤ 2 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun t _ ↦ ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (add_le_add (totalDegree_conjCoordPolyℂ_le a b t) (totalDegree_coordPolyℂ_le c e t))
  fin_cases r <;> fin_cases s <;> simp [lmiMatrixPoly, hinner]

private theorem natDegree_eval₂Hom_C_le_totalDegree {σ R : Type*} [CommRing R]
    (g : σ → Polynomial R) (hg : ∀ s, (g s).natDegree ≤ 1) (p : MvPolynomial σ R) :
    (MvPolynomial.eval₂Hom Polynomial.C g p).natDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ idx ∈ s.support, (g idx ^ s idx).natDegree
      ≤ ∑ idx ∈ s.support, s idx * (g idx).natDegree :=
        Finset.sum_le_sum fun idx _ ↦ Polynomial.natDegree_pow_le
    _ ≤ ∑ idx ∈ s.support, s idx * 1 :=
        Finset.sum_le_sum fun idx _ ↦ Nat.mul_le_mul_left (s idx) (hg idx)
    _ = s.sum fun _ e ↦ e := by simp [Finsupp.sum]
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs

/-- For every `m`, every `d` with nonempty `Fin d`, and any indices `k, i, ℓ, j`, the quartic
cross-basis polynomial `quarticCrossPoly d k i ℓ j` has exact total degree `4`. -/
theorem totalDegree_quarticCrossPoly_eq_four {m : ℕ} {d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m)
    (j : Fin d) : (quarticCrossPoly d k i ℓ j).totalDegree = 4 := by
  refine le_antisymm (totalDegree_quarticCrossPoly_le d k i ℓ j) ?_
  let r₀ : Fin d := ⟨0, Fin.pos i⟩
  let g : CoordIdx m d → Polynomial ℝ := fun idx ↦
    if idx = (k, i, r₀, 0) ∨ idx = (ℓ, j, r₀, 0) then Polynomial.X else 0
  let φ : MvPolynomial (CoordIdx m d) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C g
  have hg : ∀ idx, (g idx).natDegree ≤ 1 := fun idx ↦ by
    dsimp [g]
    split_ifs <;> simp
  have hdeg : (φ (quarticCrossPoly d k i ℓ j)).natDegree ≤
      (quarticCrossPoly d k i ℓ j).totalDegree :=
    natDegree_eval₂Hom_C_le_totalDegree g hg _
  have hre_k : φ (reVar k i r₀) = Polynomial.X := by
    simp [φ, reVar, g]
  have hre_l : φ (reVar ℓ j r₀) = Polynomial.X := by
    simp [φ, reVar, g]
  have him_all : ∀ a b r, φ (imVar a b r) = 0 := fun a b r ↦ by
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp [φ, imVar, g, h01]
  have hre_ne : ∀ r, r ≠ r₀ → φ (reVar k i r) = 0 := fun r hr ↦ by
    simp [φ, reVar, g, hr]
  have hre_l_ne : ∀ r, r ≠ r₀ → φ (reVar ℓ j r) = 0 := fun r hr ↦ by
    simp [φ, reVar, g, hr]
  have hreInner : φ (reInnerPoly k i ℓ j) = Polynomial.X ^ 2 := by
    simp only [reInnerPoly, map_sum, map_add, map_mul, him_all, zero_mul, add_zero]
    rw [Finset.sum_eq_single r₀]
    · rw [hre_k, hre_l, pow_two]
    · intro r _ hr
      rw [hre_ne r hr, zero_mul]
    · simp
  have himInner : φ (imInnerPoly k i ℓ j) = 0 := by
    simp [imInnerPoly, him_all]
  have hφ : φ (quarticCrossPoly d k i ℓ j) =
      Polynomial.X ^ 4 - Polynomial.C (1 / (d : ℝ)) := by
    simp only [quarticCrossPoly, normSqInnerPoly, map_sub, map_add, map_pow, hreInner, himInner]
    dsimp [φ]
    rw [MvPolynomial.eval₂_C]
    ring
  have hnat : (φ (quarticCrossPoly d k i ℓ j)).natDegree = 4 := by
    rw [hφ, Polynomial.natDegree_X_pow_sub_C]
  exact hnat ▸ hdeg

/-! ### Classical MUB equivalence -/

/-- A family of `m` sets of `d` vectors in `ℂ^d` is an orthonormal basis system if each family
`v k` is orthonormal under the inner product `⟨x, y⟩ = ∑ r, conj x_r * y_r`. -/
def IsOrthonormalBasisSystem {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) : Prop :=
  ∀ (k : Fin m) (i j : Fin d), star (v k i) ⬝ᵥ v k j = if i = j then 1 else 0

/-- Definitional unfolding of `IsOrthonormalBasisSystem`. -/
theorem isOrthonormalBasisSystem_def {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) :
    IsOrthonormalBasisSystem v =
      (∀ (k : Fin m) (i j : Fin d), star (v k i) ⬝ᵥ v k j = if i = j then 1 else 0) :=
  rfl

/-- Characterization of `IsOrthonormalBasisSystem`. -/
@[simp, grind =]
theorem isOrthonormalBasisSystem_iff {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) :
    IsOrthonormalBasisSystem v ↔
      ∀ (k : Fin m) (i j : Fin d), star (v k i) ⬝ᵥ v k j = if i = j then 1 else 0 :=
  Iff.rfl

/-- A family `v : Fin m → Fin d → Fin d → ℂ` forms a system of `m` mutually unbiased bases
if each `v k` is orthonormal and `|⟨v_i^(k), v_j^(ℓ)⟩|^2 = 1 / d` for all `k ≠ ℓ`. -/
def IsMUBSystem {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) : Prop :=
  IsOrthonormalBasisSystem v ∧
    ∀ (k ℓ : Fin m), k ≠ ℓ → ∀ (i j : Fin d), Complex.normSq (star (v k i) ⬝ᵥ v ℓ j) = 1 / (d : ℝ)

/-- Definitional unfolding of `IsMUBSystem`. -/
theorem isMUBSystem_def {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) :
    IsMUBSystem v =
      (IsOrthonormalBasisSystem v ∧
        ∀ (k ℓ : Fin m), k ≠ ℓ → ∀ (i j : Fin d),
          Complex.normSq (star (v k i) ⬝ᵥ v ℓ j) = 1 / (d : ℝ)) :=
  rfl

/-- Characterization of `IsMUBSystem`. -/
@[simp, grind =]
theorem isMUBSystem_iff {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) :
    IsMUBSystem v ↔
      IsOrthonormalBasisSystem v ∧
        ∀ (k ℓ : Fin m), k ≠ ℓ → ∀ (i j : Fin d),
          Complex.normSq (star (v k i) ⬝ᵥ v ℓ j) = 1 / (d : ℝ) :=
  Iff.rfl

/-- Classical equivalence between same-basis orthonormality and vanishing of the real
polynomial evaluation of `sameBasisEqSet m d` on `vecCoords v`. -/
theorem isOrthonormalBasisSystem_iff_eval_sameBasisEqSet {m d : ℕ}
    (v : Fin m → Fin d → Fin d → ℂ) :
    IsOrthonormalBasisSystem v ↔
      ∀ p ∈ sameBasisEqSet m d, MvPolynomial.eval (vecCoords v) p = 0 := by
  constructor
  · intro hv p hp
    rcases mem_sameBasisEqSet.mp hp with ⟨k, i, j, rfl | rfl⟩
    · simp [hv k i j]
      split_ifs <;> simp
    · simp [hv k i j]
      split_ifs <;> simp
  · intro h k i j
    have hre : (star (v k i) ⬝ᵥ v k j).re = if i = j then 1 else 0 := by
      have h0 := h (sameBasisRePoly k i j) (mem_sameBasisEqSet.mpr ⟨k, i, j, Or.inl rfl⟩)
      rw [eval_sameBasisRePoly, sub_eq_zero] at h0
      exact h0
    have him : (star (v k i) ⬝ᵥ v k j).im = 0 := by
      have h0 := h (sameBasisImPoly k i j) (mem_sameBasisEqSet.mpr ⟨k, i, j, Or.inr rfl⟩)
      rw [eval_sameBasisImPoly] at h0
      exact h0
    apply Complex.ext
    · rw [hre]
      split_ifs <;> simp
    · rw [him]
      split_ifs <;> simp

/-- Classical equivalence between mutual unbiasedness and vanishing of the real polynomial
evaluation of `quarticMUBEqSet m d` on `vecCoords v`. -/
theorem isMUBSystem_iff_eval_quarticMUBEqSet {m d : ℕ}
    (v : Fin m → Fin d → Fin d → ℂ) :
    IsMUBSystem v ↔
      ∀ p ∈ quarticMUBEqSet m d, MvPolynomial.eval (vecCoords v) p = 0 := by
  constructor
  · rintro ⟨hOB, hMUB⟩ p hp
    rcases mem_quarticMUBEqSet.mp hp with hpSame | ⟨k, ℓ, hkℓ, i, j, rfl⟩
    · exact (isOrthonormalBasisSystem_iff_eval_sameBasisEqSet v).mp hOB p hpSame
    · rw [eval_quarticCrossPoly, sub_eq_zero]
      exact hMUB k ℓ hkℓ i j
  · intro h
    refine ⟨(isOrthonormalBasisSystem_iff_eval_sameBasisEqSet v).mpr fun p hp ↦ ?_,
      fun k ℓ hkℓ i j ↦ ?_⟩
    · exact h p (mem_quarticMUBEqSet.mpr (Or.inl hp))
    · have h0 := h (quarticCrossPoly d k i ℓ j)
        (mem_quarticMUBEqSet.mpr (Or.inr ⟨k, ℓ, hkℓ, i, j, rfl⟩))
      rwa [eval_quarticCrossPoly, sub_eq_zero] at h0

private theorem sum_normSq_inner_eq_one_of_orthonormal {m d : ℕ}
    {v : Fin m → Fin d → Fin d → ℂ} (hOB : IsOrthonormalBasisSystem v)
    (k ℓ : Fin m) (i : Fin d) :
    ∑ j : Fin d, Complex.normSq (star (v k i) ⬝ᵥ v ℓ j) = 1 := by
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun r j ↦ v ℓ j r
  have hUU : Uᴴ * U = 1 := by
    ext a b
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    simpa [dotProduct] using hOB ℓ a b
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
  have hnorm_x : star (v k i) ⬝ᵥ v k i = 1 := by
    simpa using hOB k i i
  have hvec : star (Uᴴ *ᵥ v k i) ⬝ᵥ (Uᴴ *ᵥ v k i) = 1 := by
    calc
      star (Uᴴ *ᵥ v k i) ⬝ᵥ (Uᴴ *ᵥ v k i)
        = (star (v k i) ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ v k i) := by
          simp [Matrix.star_mulVec]
      _ = star (v k i) ⬝ᵥ ((U * Uᴴ) *ᵥ v k i) := by
          simp [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      _ = star (v k i) ⬝ᵥ v k i := by rw [hUU', Matrix.one_mulVec]
      _ = 1 := hnorm_x
  have hvec_sum :
      star (Uᴴ *ᵥ v k i) ⬝ᵥ (Uᴴ *ᵥ v k i) =
        ∑ j : Fin d, ((Complex.normSq (star (v k i) ⬝ᵥ v ℓ j) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply, U,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdot : (∑ x : Fin d, star (v ℓ j x) * v k i x) =
        star (∑ x : Fin d, star (v k i x) * v ℓ j x) := by
      simp [mul_comm]
    rw [hdot, star_star, Complex.star_def, Complex.mul_conj]
  have hC : ((∑ j : Fin d, Complex.normSq (star (v k i) ⬝ᵥ v ℓ j) : ℝ) : ℂ) = 1 := by
    simpa [Complex.ofReal_sum] using hvec_sum.symm.trans hvec
  have := congrArg Complex.re hC
  simpa using this

private theorem evalLmiMatrix_posSemidef_of_normSq_le {m d : ℕ} (hd : 0 < d)
    (v : Fin m → Fin d → Fin d → ℂ) (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d)
    (hsq : Complex.normSq (star (v k i) ⬝ᵥ v ℓ j) ≤ 1 / (d : ℝ)) :
    (evalLmiMatrix d v k i ℓ j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (evalLmiMatrix_isHermitian d v k i ℓ j) ?_
  intro x
  let c : ℝ := 1 / Real.sqrt d
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hc_pos : 0 < c := one_div_pos.mpr hsqrt_pos
  have hc_sq : c ^ 2 = 1 / (d : ℝ) := by
    simp [c, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hc_coe : (1 / (Real.sqrt d : ℂ)) = (c : ℂ) := by
    simp [c]
  let z : ℂ := star (v k i) ⬝ᵥ v ℓ j
  have hconj : star (v ℓ j) ⬝ᵥ v k i = star z := by
    simp [z, dotProduct, mul_comm]
  have hquad :
      star x ⬝ᵥ (evalLmiMatrix d v k i ℓ j *ᵥ x) =
        ((c * Complex.normSq (x 0) + 2 * (star (x 0) * z * x 1).re +
          c * Complex.normSq (x 1) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, evalLmiMatrix_apply, Pi.star_apply]
    change star (x 0) * ((1 / (Real.sqrt d : ℂ)) * x 0 + (star (v k i) ⬝ᵥ v ℓ j) * x 1) +
        star (x 1) * ((star (v ℓ j) ⬝ᵥ v k i) * x 0 + (1 / (Real.sqrt d : ℂ)) * x 1) = _
    rw [hc_coe, hconj]
    change star (x 0) * ((c : ℂ) * x 0 + z * x 1) +
        star (x 1) * (star z * x 0 + (c : ℂ) * x 1) = _
    apply Complex.ext <;>
      simp [Complex.normSq_apply, mul_add, add_mul] <;> ring
  rw [hquad, Complex.nonneg_iff]
  refine ⟨?_, rfl⟩
  have hcs : Complex.normSq ((c : ℂ) * x 0 + z * x 1) =
      c ^ 2 * Complex.normSq (x 0) + 2 * (c * (star (x 0) * z * x 1).re) +
        Complex.normSq z * Complex.normSq (x 1) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have hmul_nonneg : 0 ≤ c * (c * Complex.normSq (x 0) + 2 * (star (x 0) * z * x 1).re +
      c * Complex.normSq (x 1)) := by
    have hdiff : c * (c * Complex.normSq (x 0) + 2 * (star (x 0) * z * x 1).re +
        c * Complex.normSq (x 1)) =
          Complex.normSq ((c : ℂ) * x 0 + z * x 1) +
            (c ^ 2 - Complex.normSq z) * Complex.normSq (x 1) := by
      rw [hcs]
      ring
    rw [hdiff]
    refine add_nonneg (Complex.normSq_nonneg _) (mul_nonneg ?_ (Complex.normSq_nonneg _))
    linarith [hc_sq, hsq]
  exact nonneg_of_mul_nonneg_right hmul_nonneg hc_pos

/-- Classical equivalence between mutual unbiasedness and the combination of same-basis
orthonormality with positive semidefiniteness of every cross-coherence `2 × 2` Hermitian LMI
matrix `evalLmiMatrix d v k i ℓ j`. -/
theorem isMUBSystem_iff_eval_lmi_posSemidef {m d : ℕ} (v : Fin m → Fin d → Fin d → ℂ) :
    IsMUBSystem v ↔
      IsOrthonormalBasisSystem v ∧
        ∀ k ℓ : Fin m, k ≠ ℓ → ∀ i j : Fin d, (evalLmiMatrix d v k i ℓ j).PosSemidef := by
  constructor
  · rintro ⟨hOB, hMUB⟩
    refine ⟨hOB, fun k ℓ hkℓ i j ↦ ?_⟩
    exact evalLmiMatrix_posSemidef_of_normSq_le (Fin.pos i) v k i ℓ j (hMUB k ℓ hkℓ i j).le
  · rintro ⟨hOB, hPSD⟩
    refine ⟨hOB, fun k ℓ hkℓ i j ↦ ?_⟩
    have hd : 0 < d := Fin.pos i
    have hle : ∀ j' : Fin d, Complex.normSq (star (v k i) ⬝ᵥ v ℓ j') ≤ 1 / (d : ℝ) := by
      intro j'
      let c : ℝ := 1 / Real.sqrt d
      let z : ℂ := star (v k i) ⬝ᵥ v ℓ j'
      have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
      have hc_pos : 0 < c := one_div_pos.mpr hsqrt_pos
      have hc_sq : c ^ 2 = 1 / (d : ℝ) := by
        simp [c, Real.sq_sqrt (Nat.cast_nonneg d)]
      have hc_coe : (1 / (Real.sqrt d : ℂ)) = (c : ℂ) := by
        simp [c]
      have hvec := (hPSD k ℓ hkℓ i j').dotProduct_mulVec_nonneg ![z, -(c : ℂ)]
      have hconj : star (v ℓ j') ⬝ᵥ v k i = star z := by
        simp [z, dotProduct, mul_comm]
      have hval :
          star ![z, -(c : ℂ)] ⬝ᵥ (evalLmiMatrix d v k i ℓ j' *ᵥ ![z, -(c : ℂ)]) =
            ((c * (c ^ 2 - Complex.normSq z) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, evalLmiMatrix_apply, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        change star z * ((1 / (Real.sqrt d : ℂ)) * z + (star (v k i) ⬝ᵥ v ℓ j') * -(c : ℂ)) +
            star (-(c : ℂ)) * ((star (v ℓ j') ⬝ᵥ v k i) * z + (1 / (Real.sqrt d : ℂ)) * -(c : ℂ)) =
              _
        rw [hc_coe, hconj]
        change star z * ((c : ℂ) * z + z * -(c : ℂ)) +
            star (-(c : ℂ)) * (star z * z + (c : ℂ) * -(c : ℂ)) = _
        have hzz : star z * z = (Complex.normSq z : ℂ) := by
          rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
        have hzz' : z * star z = (Complex.normSq z : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
        have hstar_c : star (-(c : ℂ)) = -(c : ℂ) := by simp
        rw [hstar_c]
        calc
          star z * ((c : ℂ) * z + z * -(c : ℂ)) +
              -(c : ℂ) * (star z * z + (c : ℂ) * -(c : ℂ))
            = (c : ℂ) * (star z * z) - (c : ℂ) * (z * star z) -
                (c : ℂ) * (star z * z) + (c : ℂ) * (c : ℂ) ^ 2 := by ring
          _ = (c : ℂ) * ((c : ℂ) ^ 2 - (Complex.normSq z : ℂ)) := by
            rw [hzz, hzz']
            ring
          _ = ((c * (c ^ 2 - Complex.normSq z) : ℝ) : ℂ) := by push_cast; rfl
      rw [hval, Complex.nonneg_iff] at hvec
      have hsub : 0 ≤ c ^ 2 - Complex.normSq z := nonneg_of_mul_nonneg_right hvec.1 hc_pos
      linarith [hc_sq, hsub]
    have hsum : ∑ j' : Fin d, Complex.normSq (star (v k i) ⬝ᵥ v ℓ j') =
        ∑ _j' : Fin d, (1 / (d : ℝ)) := by
      rw [sum_normSq_inner_eq_one_of_orthonormal hOB k ℓ i]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hd_ne]
    have hEq := (Finset.sum_eq_sum_iff_of_le (fun j' _ ↦ hle j')).mp hsum
    exact hEq j (Finset.mem_univ j)

end Papers.arxiv_2606_13903
