module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Matić, Radoš Radoičić, "A
   computer-assisted proof of Kuperberg's six-cylinder conjecture", arXiv:2607.24691,
   https://arxiv.org/abs/2607.24691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2607_24691.ApolarAlgebra
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Explicit Orthogonal Harmonic Polynomial Basis and Weight Matrices

Explicit integer-coefficient orthogonal bases `hBasis ℓ` (`ℓ ∈ {0, 1, 2, 3}`, degrees `1..4`,
dimensions `3, 5, 7, 9`) for the three-variable harmonic polynomial spaces
`MvPolynomial.harmonicSubmodule (Fin 3) ℚ (ℓ.1 + 1)`, exact rational weights `weightsRat`,
positive-definite diagonal weight matrices `DMat`, and orthogonal basis expansion over both `ℚ`
and `MvPolynomial σ ℚ`.

## Main declarations

* `Papers.arxiv_2607_24691.Exp3`, `Poly3`, `mon3`, `toMvPoly3`, `apolarInner3`:
  computable sparse integer polynomial representation in three variables and its apolar inner
  product.
* `Papers.arxiv_2607_24691.hBasisList`, `hBasis`, `hBasis_isHomogeneous`, `laplacian_hBasis`,
  `apolarInner_hBasis_ne`, `apolarInner_hBasis_self_pos`: explicit orthogonal harmonic bases.
* `Papers.arxiv_2607_24691.weightsRat`, `weightsRat_pos`, `DMat`, `DMat_posDef`:
  surface-integral Gram weights and positive-definite diagonal weight matrices `D_ℓ`.
* `Papers.arxiv_2607_24691.harmonicBasis`, `harmonic_expansion_rat`,
  `harmonic_expansion_mvPoly`: basis completeness via
  `MvPolynomial.finrank_harmonicSubmodule_add_two` and coefficient-wise harmonic expansion.

## Source correspondence

* `cylindersKuperberg.tex` (`arXiv:2607.24691`):
  - Section 8.3: integer harmonic polynomial bases `h^ℓ_i` and
    diagonal Gram matrices `D_ℓ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24691

open scoped Matrix

/-! ### 1. Computable Sparse Three-Variable Integer Polynomials -/

/-- Exponent triple `(a, b, c)` representing `x^a y^b z^c`. -/
abbrev Exp3 := ℕ × ℕ × ℕ

/-- Computable sparse integer polynomial in three variables. -/
abbrev Poly3 := List (Exp3 × ℤ)

/-- Convert an exponent triple `(a, b, c)` to a `Fin 3 →₀ ℕ` multi-index. -/
noncomputable def mon3 (e : Exp3) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![e.1, e.2.1, e.2.2]

theorem mon3_def (e : Exp3) : mon3 e = Finsupp.equivFunOnFinite.symm ![e.1, e.2.1, e.2.2] := by
  rw [mon3]

@[simp] theorem mon3_apply_zero (e : Exp3) : mon3 e 0 = e.1 := by rw [mon3_def]; rfl
@[simp] theorem mon3_apply_one (e : Exp3) : mon3 e 1 = e.2.1 := by rw [mon3_def]; rfl
@[simp] theorem mon3_apply_two (e : Exp3) : mon3 e 2 = e.2.2 := by rw [mon3_def]; rfl

theorem mon3_inj {e₁ e₂ : Exp3} : mon3 e₁ = mon3 e₂ ↔ e₁ = e₂ := by
  constructor
  · intro h
    have h0 : e₁.1 = e₂.1 := by
      simpa using DFunLike.congr_fun h 0
    have h1 : e₁.2.1 = e₂.2.1 := by
      simpa using DFunLike.congr_fun h 1
    have h2 : e₁.2.2 = e₂.2.2 := by
      simpa using DFunLike.congr_fun h 2
    rcases e₁ with ⟨a₁, b₁, c₁⟩
    rcases e₂ with ⟨a₂, b₂, c₂⟩
    simp_all
  · rintro rfl; rfl

theorem mon3_add (e₁ e₂ : Exp3) :
    mon3 (e₁.1 + e₂.1, e₁.2.1 + e₂.2.1, e₁.2.2 + e₂.2.2) = mon3 e₁ + mon3 e₂ := by
  ext j; fin_cases j <;> simp

private lemma mon3_weight (e : Exp3) : Finsupp.weight 1 (mon3 e) = e.1 + e.2.1 + e.2.2 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]

/-- Interpret a sparse integer `Poly3` list as a polynomial in `MvPolynomial (Fin 3) ℚ`. -/
noncomputable def toMvPoly3 (L : Poly3) : MvPolynomial (Fin 3) ℚ :=
  (L.map fun t ↦ MvPolynomial.monomial (mon3 t.1) (t.2 : ℚ)).sum

theorem toMvPoly3_def (L : Poly3) :
    toMvPoly3 L = (L.map fun t ↦ MvPolynomial.monomial (mon3 t.1) (t.2 : ℚ)).sum := by
  rw [toMvPoly3]

@[simp] theorem toMvPoly3_nil : toMvPoly3 [] = 0 := by rw [toMvPoly3_def]; rfl

@[simp] theorem toMvPoly3_cons (t : Exp3 × ℤ) (L : Poly3) :
    toMvPoly3 (t :: L) = MvPolynomial.monomial (mon3 t.1) (t.2 : ℚ) + toMvPoly3 L := by
  rw [toMvPoly3_def, toMvPoly3_def]; rfl

theorem toMvPoly3_append (L₁ L₂ : Poly3) :
    toMvPoly3 (L₁ ++ L₂) = toMvPoly3 L₁ + toMvPoly3 L₂ := by
  induction L₁ with
  | nil => simp
  | cons t L ih => simp [ih, add_assoc]

/-- Computable integer apolar inner product on `Poly3`. -/
@[expose] def apolarInner3 (L₁ L₂ : Poly3) : ℤ :=
  (L₁.map fun t₁ ↦ (L₂.map fun t₂ ↦
    if t₁.1 = t₂.1 then
      ((t₁.1.1.factorial * t₁.1.2.1.factorial * t₁.1.2.2.factorial : ℕ) : ℤ) * t₁.2 * t₂.2
    else 0).sum).sum

theorem apolarInner_toMvPoly3 (L₁ L₂ : Poly3) :
    apolarInner (toMvPoly3 L₁) (toMvPoly3 L₂) = (apolarInner3 L₁ L₂ : ℚ) := by
  have hsingle (t₁ : Exp3 × ℤ) :
      ∀ L : Poly3, apolarInner (MvPolynomial.monomial (mon3 t₁.1) (t₁.2 : ℚ)) (toMvPoly3 L) =
        (((L.map fun t₂ ↦ if t₁.1 = t₂.1 then
          ((t₁.1.1.factorial * t₁.1.2.1.factorial * t₁.1.2.2.factorial : ℕ) : ℤ) *
            t₁.2 * t₂.2
        else 0).sum : ℤ) : ℚ) := by
    intro L
    induction L with
    | nil => simp
    | cons t₂ L ih =>
      rw [toMvPoly3_cons, apolarInner_add_right, ih, List.map_cons, List.sum_cons, Int.cast_add]
      congr 1
      rw [apolarInner_monomial_left, MvPolynomial.coeff_monomial, Fin.prod_univ_three,
        mon3_apply_zero, mon3_apply_one, mon3_apply_two]
      by_cases h : t₁.1 = t₂.1
      · have hm : mon3 t₂.1 = mon3 t₁.1 := by rw [h]
        simp only [hm, h, ↓reduceIte]
        push_cast
        ring
      · have hm : mon3 t₂.1 ≠ mon3 t₁.1 := fun heq ↦ h (mon3_inj.mp heq).symm
        simp [hm, h]
  induction L₁ with
  | nil => simp [apolarInner3]
  | cons t₁ L ih =>
    rw [toMvPoly3_cons, apolarInner_add_left, hsingle t₁ L₂, ih]
    simp [apolarInner3]

private lemma toMvPoly3_isHomogeneous_of_all {L : Poly3} {d : ℕ}
    (h : L.all (fun t ↦ decide (t.1.1 + t.1.2.1 + t.1.2.2 = d)) = true) :
    (toMvPoly3 L).IsHomogeneous d := by
  induction L with
  | nil => simpa using MvPolynomial.isHomogeneous_zero (Fin 3) ℚ d
  | cons t L ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toMvPoly3_cons]
    have hm : (MvPolynomial.monomial (mon3 t.1) (t.2 : ℚ)).IsHomogeneous d := by
      intro β hβ
      rw [MvPolynomial.coeff_monomial] at hβ
      split_ifs at hβ with hβ'
      · rw [← hβ', mon3_weight, h.1]
      · exact (hβ rfl).elim
    exact hm.add (ih h.2)

private def lapTerm3 (t : Exp3 × ℤ) : Poly3 :=
  (if 2 ≤ t.1.1 then
    [((t.1.1 - 2, t.1.2.1, t.1.2.2), ((t.1.1 * (t.1.1 - 1) : ℕ) : ℤ) * t.2)] else []) ++
  (if 2 ≤ t.1.2.1 then
    [((t.1.1, t.1.2.1 - 2, t.1.2.2), ((t.1.2.1 * (t.1.2.1 - 1) : ℕ) : ℤ) * t.2)] else []) ++
  (if 2 ≤ t.1.2.2 then
    [((t.1.1, t.1.2.1, t.1.2.2 - 2), ((t.1.2.2 * (t.1.2.2 - 1) : ℕ) : ℤ) * t.2)] else [])

private def lapPoly3 (L : Poly3) : Poly3 := L.flatMap lapTerm3

private lemma pderiv_twice_monomial (k : Fin 3) (α : Fin 3 →₀ ℕ) (c : ℚ) :
    MvPolynomial.pderiv k (MvPolynomial.pderiv k (MvPolynomial.monomial α c)) =
      if 2 ≤ α k then
        MvPolynomial.monomial (α - Finsupp.single k 2) (((α k * (α k - 1) : ℕ) : ℚ) * c)
      else 0 := by
  ext β
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
  by_cases h2 : 2 ≤ α k
  · simp only [h2, ↓reduceIte, MvPolynomial.coeff_monomial]
    have hiff : α = β + Finsupp.single k 1 + Finsupp.single k 1 ↔ α - Finsupp.single k 2 = β := by
      constructor
      · intro h
        ext j
        have hj := DFunLike.congr_fun h j
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hj ⊢
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte] at hj ⊢; omega
        · simp only [hkj, ↓reduceIte, add_zero, Nat.sub_zero] at hj ⊢; exact hj
      · intro h
        ext j
        have hj := DFunLike.congr_fun h j
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hj ⊢
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte] at hj ⊢; omega
        · simp only [hkj, ↓reduceIte, add_zero, Nat.sub_zero] at hj ⊢; exact hj
    by_cases heq : α = β + Finsupp.single k 1 + Finsupp.single k 1
    · have heq' : α - Finsupp.single k 2 = β := hiff.mp heq
      rw [ite_eq_left_iff.mpr (fun h ↦ (h heq).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h heq').elim)]
      have h1 : (β + Finsupp.single k 1 : Fin 3 →₀ ℕ) k = β k + 1 := by simp
      have hαk : α k = β k + 2 := by
        rw [heq]; simp
      have hsub : α k - 1 = β k + 1 := by omega
      rw [h1, hsub, hαk]
      push_cast
      ring
    · have heq' : α - Finsupp.single k 2 ≠ β := fun h ↦ heq (hiff.mpr h)
      simp [heq, heq']
  · simp only [h2, ↓reduceIte]
    have hne : α ≠ β + Finsupp.single k 1 + Finsupp.single k 1 := by
      intro heq
      have := DFunLike.congr_fun heq k
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
      omega
    simp [hne]

private lemma laplacian_toMvPoly3 (L : Poly3) :
    MvPolynomial.laplacian (toMvPoly3 L) = toMvPoly3 (lapPoly3 L) := by
  have hsub0 (e : Exp3) : mon3 e - Finsupp.single 0 2 = mon3 (e.1 - 2, e.2.1, e.2.2) := by
    ext j; fin_cases j <;> simp
  have hsub1 (e : Exp3) : mon3 e - Finsupp.single 1 2 = mon3 (e.1, e.2.1 - 2, e.2.2) := by
    ext j; fin_cases j <;> simp
  have hsub2 (e : Exp3) : mon3 e - Finsupp.single 2 2 = mon3 (e.1, e.2.1, e.2.2 - 2) := by
    ext j; fin_cases j <;> simp
  induction L with
  | nil => simp [lapPoly3]
  | cons t L ih =>
    rw [toMvPoly3_cons, map_add, ih]
    simp only [lapPoly3, List.flatMap_cons, toMvPoly3_append]
    congr 1
    rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three,
      pderiv_twice_monomial, pderiv_twice_monomial, pderiv_twice_monomial,
      mon3_apply_zero, mon3_apply_one, mon3_apply_two, hsub0, hsub1, hsub2]
    simp only [lapTerm3, toMvPoly3_append]
    congr 1
    · congr 1
      · split_ifs <;> simp
      · split_ifs <;> simp
    · split_ifs <;> simp

private def isZeroPoly3 (L : Poly3) : Bool :=
  L.all fun t ↦ decide (((L.filter fun s ↦ decide (s.1 = t.1)).map Prod.snd).sum = 0)

private lemma coeff_toMvPoly3 (L : Poly3) (e : Exp3) :
    (toMvPoly3 L).coeff (mon3 e) =
      ((((L.filter fun s ↦ decide (s.1 = e)).map Prod.snd).sum : ℤ) : ℚ) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [toMvPoly3_cons]
    change (MvPolynomial.monomial (mon3 t.1) (t.2 : ℚ)).coeff (mon3 e) +
      (toMvPoly3 L).coeff (mon3 e) = _
    rw [MvPolynomial.coeff_monomial, ih, List.filter_cons]
    by_cases h : t.1 = e
    · simp [h]
    · have hm : mon3 t.1 ≠ mon3 e := fun heq ↦ h (mon3_inj.mp heq)
      simp [h, hm]

private lemma toMvPoly3_eq_zero_of_isZeroPoly3 {L : Poly3} (h : isZeroPoly3 L = true) :
    toMvPoly3 L = 0 := by
  ext α
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  let e : Exp3 := (α 0, α 1, α 2)
  have hα : α = mon3 e := by
    ext j; fin_cases j <;> simp [e]
  rw [hα, coeff_toMvPoly3]
  by_cases hex : ∃ t ∈ L, t.1 = e
  · obtain ⟨t, htL, hte⟩ := hex
    simp only [isZeroPoly3, List.all_eq_true, decide_eq_true_eq] at h
    have h0 := h t htL
    rw [hte] at h0
    simp [h0]
  · have hf : L.filter (fun s ↦ decide (s.1 = e)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs
      simp only [decide_eq_true_eq]
      intro hse
      exact hex ⟨s, hs, hse⟩
    rw [hf]
    simp

/-! ### 2. Explicit Orthogonal Harmonic Basis `hBasis` and Weights `DMat` -/

/-- Sparse integer `Poly3` definitions of the orthogonal harmonic polynomial basis `h^ℓ_i`
(`ℓ : Fin 4`, degree `d = ℓ.1 + 1`, dimension `2 * d + 1`). -/
@[expose] def hBasisList (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) : Poly3 :=
  match ℓ, i with
  | ⟨0, _⟩, i =>
    ![[((1, 0, 0), 1)],
      [((0, 1, 0), 1)],
      [((0, 0, 1), 1)]] i
  | ⟨1, _⟩, i =>
    ![[((0, 0, 2), 2), ((2, 0, 0), -1), ((0, 2, 0), -1)],
      [((1, 0, 1), 1)],
      [((0, 1, 1), 1)],
      [((2, 0, 0), 1), ((0, 2, 0), -1)],
      [((1, 1, 0), 1)]] i
  | ⟨2, _⟩, i =>
    ![[((0, 0, 3), 2), ((2, 0, 1), -3), ((0, 2, 1), -3)],
      [((1, 0, 2), 4), ((3, 0, 0), -1), ((1, 2, 0), -1)],
      [((0, 1, 2), 4), ((2, 1, 0), -1), ((0, 3, 0), -1)],
      [((2, 0, 1), 1), ((0, 2, 1), -1)],
      [((1, 1, 1), 1)],
      [((3, 0, 0), 1), ((1, 2, 0), -3)],
      [((2, 1, 0), 3), ((0, 3, 0), -1)]] i
  | ⟨3, _⟩, i =>
    ![[((0, 0, 4), 8), ((2, 0, 2), -24), ((0, 2, 2), -24),
        ((4, 0, 0), 3), ((2, 2, 0), 6), ((0, 4, 0), 3)],
      [((1, 0, 3), 4), ((3, 0, 1), -3), ((1, 2, 1), -3)],
      [((0, 1, 3), 4), ((2, 1, 1), -3), ((0, 3, 1), -3)],
      [((2, 0, 2), 6), ((0, 2, 2), -6), ((4, 0, 0), -1), ((0, 4, 0), 1)],
      [((1, 1, 2), 6), ((3, 1, 0), -1), ((1, 3, 0), -1)],
      [((3, 0, 1), 1), ((1, 2, 1), -3)],
      [((2, 1, 1), 3), ((0, 3, 1), -1)],
      [((4, 0, 0), 1), ((2, 2, 0), -6), ((0, 4, 0), 1)],
      [((3, 1, 0), 1), ((1, 3, 0), -1)]] i

/-- The explicit rational orthogonal harmonic polynomial basis `h^ℓ_i ∈ ℚ[x, y, z]` for
`ℓ ∈ {0, 1, 2, 3}` (degree `d = ℓ.1 + 1`, dimension `2 * d + 1`). -/
noncomputable def hBasis (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) : MvPolynomial (Fin 3) ℚ :=
  toMvPoly3 (hBasisList ℓ i)

theorem hBasis_def (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) :
    hBasis ℓ i = toMvPoly3 (hBasisList ℓ i) := by
  rw [hBasis]

/-- Every basis polynomial `hBasis ℓ i` is homogeneous of degree `ℓ.1 + 1`. -/
theorem hBasis_isHomogeneous (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) :
    (hBasis ℓ i).IsHomogeneous (ℓ.1 + 1) := by
  have hall : ∀ (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)),
      (hBasisList ℓ i).all (fun t ↦ decide (t.1.1 + t.1.2.1 + t.1.2.2 = ℓ.1 + 1)) = true := by
    decide
  rw [hBasis_def]
  exact toMvPoly3_isHomogeneous_of_all (hall ℓ i)

/-- Every basis polynomial `hBasis ℓ i` is harmonic (`Δ h^ℓ_i = 0`). -/
theorem laplacian_hBasis (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) :
    MvPolynomial.laplacian (hBasis ℓ i) = 0 := by
  have hzero : ∀ (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)),
      isZeroPoly3 (lapPoly3 (hBasisList ℓ i)) = true := by
    decide
  rw [hBasis_def, laplacian_toMvPoly3]
  exact toMvPoly3_eq_zero_of_isZeroPoly3 (hzero ℓ i)

/-- Each `hBasis ℓ i` belongs to `MvPolynomial.harmonicSubmodule (Fin 3) ℚ (ℓ.1 + 1)`. -/
theorem hBasis_mem_harmonicSubmodule (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) :
    hBasis ℓ i ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℚ (ℓ.1 + 1) :=
  MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨hBasis_isHomogeneous ℓ i, laplacian_hBasis ℓ i⟩

/-- Distinct basis polynomials of the same degree are apolar-orthogonal. -/
theorem apolarInner_hBasis_ne (ℓ : Fin 4) {i j : Fin (2 * (ℓ.1 + 1) + 1)} (hij : i ≠ j) :
    apolarInner (hBasis ℓ i) (hBasis ℓ j) = 0 := by
  have hne : ∀ (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)),
      i ≠ j → apolarInner3 (hBasisList ℓ i) (hBasisList ℓ j) = 0 := by
    decide
  rw [hBasis_def, hBasis_def, apolarInner_toMvPoly3, hne ℓ i j hij, Int.cast_zero]

/-- Every basis polynomial has strictly positive apolar norm squared. -/
theorem apolarInner_hBasis_self_pos (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) :
    0 < apolarInner (hBasis ℓ i) (hBasis ℓ i) := by
  have hpos : ∀ (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)),
      0 < apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i) := by
    decide
  rw [hBasis_def, apolarInner_toMvPoly3]
  exact_mod_cast hpos ℓ i

theorem apolarInner_hBasis_self_ne_zero (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) :
    apolarInner (hBasis ℓ i) (hBasis ℓ i) ≠ 0 :=
  (apolarInner_hBasis_self_pos ℓ i).ne'

/-- Exact rational weights `w^ℓ_i = ⟨h^ℓ_i, h^ℓ_i⟩_ap / (2 (ℓ + 1) + 1)!!` matching the
surface-integral Gram matrix `D_ℓ` on `S²`. -/
@[expose] def weightsRat (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) : ℚ :=
  (apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i) : ℚ) /
    (Nat.doubleFactorial (2 * (ℓ.1 + 1) + 1) : ℚ)

theorem weightsRat_def (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) :
    weightsRat ℓ i =
      (apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i) : ℚ) /
        (Nat.doubleFactorial (2 * (ℓ.1 + 1) + 1) : ℚ) := by
  rw [weightsRat]

theorem weightsRat_eq (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) :
    weightsRat ℓ i =
      apolarInner (hBasis ℓ i) (hBasis ℓ i) /
        (Nat.doubleFactorial (2 * (ℓ.1 + 1) + 1) : ℚ) := by
  rw [weightsRat_def, hBasis_def, apolarInner_toMvPoly3]

theorem weightsRat_pos (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) : 0 < weightsRat ℓ i := by
  rw [weightsRat_eq]
  have hden : (0 : ℚ) < (Nat.doubleFactorial (2 * (ℓ.1 + 1) + 1) : ℚ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * (ℓ.1 + 1) + 1)
  exact div_pos (apolarInner_hBasis_self_pos ℓ i) hden

/-- Real diagonal weight matrix `D_ℓ = diag(w^ℓ_1, ..., w^ℓ_{2ℓ+1})`. -/
noncomputable def DMat (ℓ : Fin 4) :
    Matrix (Fin (2 * (ℓ.1 + 1) + 1)) (Fin (2 * (ℓ.1 + 1) + 1)) ℝ :=
  Matrix.diagonal fun i ↦ (weightsRat ℓ i : ℝ)

theorem DMat_def (ℓ : Fin 4) :
    DMat ℓ = Matrix.diagonal fun i ↦ (weightsRat ℓ i : ℝ) := by
  rw [DMat]

@[simp] theorem DMat_apply (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)) :
    DMat ℓ i j = if i = j then (weightsRat ℓ i : ℝ) else 0 := by
  rw [DMat_def, Matrix.diagonal_apply]

/-- Each weight matrix `D_ℓ` is symmetric positive definite. -/
theorem DMat_posDef (ℓ : Fin 4) : (DMat ℓ).PosDef := by
  rw [DMat_def, Matrix.posDef_diagonal_iff]
  intro i
  exact_mod_cast weightsRat_pos ℓ i

/-! ### 3. Basis Completeness and Orthogonal Expansion -/

/-- Dimension of the rational harmonic space of degree `ℓ.1 + 1` in `3` variables equals
`2 * (ℓ.1 + 1) + 1`. -/
theorem finrank_harmonicSubmodule_fin3 (ℓ : Fin 4) :
    Module.finrank ℚ (MvPolynomial.harmonicSubmodule (Fin 3) ℚ (ℓ.1 + 1)) =
      2 * (ℓ.1 + 1) + 1 := by
  fin_cases ℓ
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (σ := Fin 3) (R := ℚ) (d := 1) le_rfl,
      Fintype.card_fin, Nat.multichoose_eq]
    decide
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two (σ := Fin 3) (K := ℚ) 0,
      Fintype.card_fin, Nat.multichoose_eq, Nat.multichoose_eq]
    decide
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two (σ := Fin 3) (K := ℚ) 1,
      Fintype.card_fin, Nat.multichoose_eq, Nat.multichoose_eq]
    decide
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two (σ := Fin 3) (K := ℚ) 2,
      Fintype.card_fin, Nat.multichoose_eq, Nat.multichoose_eq]
    decide

/-- The family `{hBasis ℓ i}` is linearly independent in `harmonicSubmodule (Fin 3) ℚ (ℓ.1 + 1)`. -/
theorem hBasis_linearIndependent (ℓ : Fin 4) :
    LinearIndependent ℚ
      (fun i : Fin (2 * (ℓ.1 + 1) + 1) ↦
        (⟨hBasis ℓ i, hBasis_mem_harmonicSubmodule ℓ i⟩ :
          MvPolynomial.harmonicSubmodule (Fin 3) ℚ (ℓ.1 + 1))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hval : ∑ i : Fin (2 * (ℓ.1 + 1) + 1), c i • hBasis ℓ i = 0 := by
    simpa using congrArg Subtype.val hc
  have hinner := congrArg (apolarInner (hBasis ℓ j)) hval
  rw [apolarInner_zero_right, apolarInner_sum_right] at hinner
  simp_rw [apolarInner_smul_right] at hinner
  rw [Finset.sum_eq_single j] at hinner
  · exact (mul_eq_zero.mp hinner).resolve_right (apolarInner_hBasis_self_ne_zero ℓ j)
  · intro i _ hij
    rw [apolarInner_hBasis_ne ℓ (Ne.symm hij), mul_zero]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- The explicit `ℚ`-basis of `MvPolynomial.harmonicSubmodule (Fin 3) ℚ (ℓ.1 + 1)` given by
`hBasis ℓ`. -/
noncomputable def harmonicBasis (ℓ : Fin 4) :
    Module.Basis (Fin (2 * (ℓ.1 + 1) + 1)) ℚ
      (MvPolynomial.harmonicSubmodule (Fin 3) ℚ (ℓ.1 + 1)) :=
  basisOfLinearIndependentOfCardEqFinrank (hBasis_linearIndependent ℓ)
    (by rw [Fintype.card_fin, finrank_harmonicSubmodule_fin3])

/-- Orthogonal expansion of any rational harmonic homogeneous polynomial of degree `ℓ.1 + 1` in
terms of `hBasis ℓ`. -/
theorem harmonic_expansion_rat (ℓ : Fin 4) {p : MvPolynomial (Fin 3) ℚ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℚ (ℓ.1 + 1)) :
    p = ∑ i : Fin (2 * (ℓ.1 + 1) + 1),
      (apolarInner (hBasis ℓ i) p / apolarInner (hBasis ℓ i) (hBasis ℓ i)) • hBasis ℓ i := by
  let b := harmonicBasis ℓ
  have hrep : (⟨p, hp⟩ : MvPolynomial.harmonicSubmodule (Fin 3) ℚ (ℓ.1 + 1)) =
      ∑ i, b.repr ⟨p, hp⟩ i • b i := (b.sum_repr ⟨p, hp⟩).symm
  have hval : p = ∑ i : Fin (2 * (ℓ.1 + 1) + 1), b.repr ⟨p, hp⟩ i • hBasis ℓ i := by
    have hv := congrArg Subtype.val hrep
    simpa [b, harmonicBasis, coe_basisOfLinearIndependentOfCardEqFinrank] using hv
  have hcoeff (j : Fin (2 * (ℓ.1 + 1) + 1)) :
      b.repr ⟨p, hp⟩ j =
        apolarInner (hBasis ℓ j) p / apolarInner (hBasis ℓ j) (hBasis ℓ j) := by
    have hinner := congrArg (apolarInner (hBasis ℓ j)) hval
    rw [apolarInner_sum_right] at hinner
    simp_rw [apolarInner_smul_right] at hinner
    rw [Finset.sum_eq_single j] at hinner
    · exact eq_div_of_mul_eq (apolarInner_hBasis_self_ne_zero ℓ j) hinner.symm
    · intro i _ hij
      rw [apolarInner_hBasis_ne ℓ (Ne.symm hij), mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  conv_lhs => rw [hval]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]

private noncomputable def extractCoeff {σ : Type*} (γ : σ →₀ ℕ)
    (p : MvPolynomial (Fin 3) (MvPolynomial σ ℚ)) : MvPolynomial (Fin 3) ℚ :=
  ∑ α ∈ p.support, MvPolynomial.monomial α ((p.coeff α).coeff γ)

private lemma coeff_extractCoeff {σ : Type*} (γ : σ →₀ ℕ)
    (p : MvPolynomial (Fin 3) (MvPolynomial σ ℚ)) (α : Fin 3 →₀ ℕ) :
    (extractCoeff γ p).coeff α = (p.coeff α).coeff γ := by
  classical
  rw [extractCoeff, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ p.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [hβα]
    · intro h; exact (h hα).elim
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hα]
      simp
    · intro β hβ
      have hβα : β ≠ α := fun heq ↦ hα (heq ▸ hβ)
      simp [hβα]

private lemma extractCoeff_isHomogeneous {σ : Type*} (γ : σ →₀ ℕ)
    {p : MvPolynomial (Fin 3) (MvPolynomial σ ℚ)} {d : ℕ} (hp : p.IsHomogeneous d) :
    (extractCoeff γ p).IsHomogeneous d := by
  intro α hα
  rw [coeff_extractCoeff] at hα
  have hpα : p.coeff α ≠ 0 := by
    intro h0; simp [h0] at hα
  exact hp hpα

private lemma extractCoeff_pderiv {σ : Type*} (γ : σ →₀ ℕ) (k : Fin 3)
    (p : MvPolynomial (Fin 3) (MvPolynomial σ ℚ)) :
    MvPolynomial.pderiv k (extractCoeff γ p) = extractCoeff γ (MvPolynomial.pderiv k p) := by
  ext α
  rw [MvPolynomial.coeff_pderiv, coeff_extractCoeff, coeff_extractCoeff, MvPolynomial.coeff_pderiv]
  have hcast : ((α k : MvPolynomial σ ℚ) + 1) = MvPolynomial.C (((α k : ℚ) + 1)) := by
    simp
  rw [hcast, mul_comm (p.coeff _), MvPolynomial.coeff_C_mul, mul_comm]

private lemma extractCoeff_laplacian {σ : Type*} (γ : σ →₀ ℕ)
    (p : MvPolynomial (Fin 3) (MvPolynomial σ ℚ)) :
    MvPolynomial.laplacian (extractCoeff γ p) = extractCoeff γ (MvPolynomial.laplacian p) := by
  ext α
  rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply,
    coeff_extractCoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  simp_rw [extractCoeff_pderiv, coeff_extractCoeff]
  rw [MvPolynomial.coeff_sum]

/-- Orthogonal expansion of any harmonic homogeneous polynomial of degree `ℓ.1 + 1` with
coefficients in `MvPolynomial σ ℚ`. -/
theorem harmonic_expansion_mvPoly {σ : Type*} (ℓ : Fin 4)
    {p : MvPolynomial (Fin 3) (MvPolynomial σ ℚ)}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) (MvPolynomial σ ℚ) (ℓ.1 + 1)) :
    p = ∑ i : Fin (2 * (ℓ.1 + 1) + 1),
      (apolarInner (MvPolynomial.map MvPolynomial.C (hBasis ℓ i)) p *
        MvPolynomial.C (1 / apolarInner (hBasis ℓ i) (hBasis ℓ i))) •
      MvPolynomial.map MvPolynomial.C (hBasis ℓ i) := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hp
  ext α γ
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  have hmem : extractCoeff γ p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℚ (ℓ.1 + 1) := by
    rw [MvPolynomial.mem_harmonicSubmodule_iff]
    refine ⟨extractCoeff_isHomogeneous γ hp.1, ?_⟩
    rw [extractCoeff_laplacian, hp.2]
    ext β
    rw [coeff_extractCoeff]
    simp
  have hexp := congrArg (fun q ↦ q.coeff α) (harmonic_expansion_rat ℓ hmem)
  rw [coeff_extractCoeff, MvPolynomial.coeff_sum] at hexp
  rw [hexp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_smul, smul_eq_mul,
    MvPolynomial.coeff_map, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
    mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul]
  have hap : (apolarInner (MvPolynomial.map MvPolynomial.C (hBasis ℓ i)) p).coeff γ =
      apolarInner (hBasis ℓ i) (extractCoeff γ p) := by
    rw [apolarInner_eq_sum_of_support_subset (MvPolynomial.support_map_subset _ _),
      apolarInner_def, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hprod : (∏ k : Fin 3, ((β k).factorial : MvPolynomial σ ℚ)) =
        MvPolynomial.C (∏ k : Fin 3, ((β k).factorial : ℚ)) := by
      simp [map_prod]
    rw [hprod, MvPolynomial.coeff_map, ← map_mul, MvPolynomial.coeff_C_mul, coeff_extractCoeff]
  rw [hap]
  ring

end Papers.arxiv_2607_24691
