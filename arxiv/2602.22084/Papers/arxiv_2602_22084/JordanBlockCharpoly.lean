module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Keldysh
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Nilpotent Jordan Block Commutators and Characteristic Polynomial Expansion

This module formalizes the algebraic commutator characterization and characteristic polynomial
expansion from Section 8 (`sec:jordan`) of Francesco Hrobat and Yuji Nakatsukasa, *Matrix
Perturbation Theory in the Tangent Space of Isospectral Matrices* (`arXiv:2602.22084`):

1. **Commutator range and kernel characterization**:
   - `exists_jordanBlock_commutator_iff_subdiag_sum_zero`: `E = J * B - B * J` for the nilpotent
     Jordan block `J = Matrix.jordanBlock (0 : ℂ) n` if and only if every subdiagonal (including
     the main diagonal) of `E` sums to zero.
   - `jordanBlock_commutator_eq_zero_iff_upperTriangularToeplitz` and
     `jordanBlock_commutator_eq_commutator_iff`: `B` is determined by `E = J * B - B * J` uniquely
     up to an upper-triangular Toeplitz matrix (`main.tex`, line 1230).
2. **Bivariate characteristic polynomial and first-order vanishing**:
   - `adjugate_sub_jordanBlock_zero`: exact polynomial adjugate formula
     `adjugate (X • 1 - J) = ∑ k < n, X ^ (n - 1 - k) • J ^ k`.
   - `jordanBlockCharpolyPoly`, `jordanBlockCharpolyPoly_def`, `jordanBlockCharpolyPoly_eval`:
     bivariate characteristic polynomial `det (t • 1 - (J + ε • E))` in `(Polynomial ℂ)[ε]`.
   - `charpoly_jordanBlock_add_smul_linear_coeff_eq_zero`: vanishing of the `ε^1` coefficient and
     evaluation of the `ε^0` coefficient as `t^n`.
3. **Second-order determinant coefficient**:
   - `jordanBlockDetPoly`, `jordanBlockDetPoly_def`, `jordanBlockDetPoly_eval`: determinant
     polynomial `det (J + ε • E)` in `Polynomial ℂ`.
   - `det_jordanBlock_add_smul_quad_coeff`: exact `ε^2` coefficient
     `(-1) ^ n * ∑ r : Fin (n - 1), E ⟨n - 1, _⟩ ⟨r.1 + 1, _⟩ * E ⟨r.1, _⟩ 0`.

## Main declarations

- `exists_jordanBlock_commutator_iff_subdiag_sum_zero`
- `jordanBlock_commutator_eq_zero_iff_upperTriangularToeplitz`
- `jordanBlock_commutator_eq_commutator_iff`
- `adjugate_sub_jordanBlock_zero`
- `jordanBlockCharpolyPoly`, `jordanBlockCharpolyPoly_def`, `jordanBlockCharpolyPoly_eval`
- `charpoly_jordanBlock_add_smul_linear_coeff_eq_zero`
- `jordanBlockDetPoly`, `jordanBlockDetPoly_def`, `jordanBlockDetPoly_eval`
- `det_jordanBlock_add_smul_quad_coeff`

## Source correspondence

- Section 8 (`sec:jordan`, `main.tex`, lines 1217–1261):
  - Subdiagonal zero-sum range and Toeplitz uniqueness (lines 1219–1230):
    `exists_jordanBlock_commutator_iff_subdiag_sum_zero`,
    `jordanBlock_commutator_eq_zero_iff_upperTriangularToeplitz`,
    `jordanBlock_commutator_eq_commutator_iff`.
  - Linear-in-`ε` characteristic polynomial vanishing (lines 1245–1247):
    `adjugate_sub_jordanBlock_zero`, `jordanBlockCharpolyPoly`,
    `charpoly_jordanBlock_add_smul_linear_coeff_eq_zero`.
  - Quadratic-in-`ε` determinant coefficient `eq:condjordan` (lines 1248–1259):
    `jordanBlockDetPoly`, `det_jordanBlock_add_smul_quad_coeff`.

## Formalization Notes

- **Jordan block `ε^2` determinant sign (`eq:condjordan`, `arXiv:2602.22084`, `main.tex`, lines
  1239 and 1259)**: The permutation `σ` with `σ(r) = 1`, `σ(n) = r + 1` (1-indexed), and
  `σ(k) = k + 1` otherwise decomposes into two disjoint cycles of lengths `r` and `n - r`, giving
  sign `(-1) ^ (r - 1) * (-1) ^ (n - r - 1) = (-1) ^ n` independent of `r`, rather than the
  printed `(-1) ^ r`. Concrete `2 × 2` and `3 × 3` counterexamples showing the sign discrepancy
  and both a false positive and a false negative of the printed alternating sum are formalized in
  `SVDJordanErrataWitnesses.lean` as `jordanBlock_quad_coeff_counterexample` and
  `jordanBlock_alternating_sign_3x3_counterexample`. Here `det_jordanBlock_add_smul_quad_coeff`
  establishes the exact coefficient with factor `(-1) ^ n`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2602_22084

/-! ### Section 8.1: Nilpotent Jordan Block Commutators and Determinant Expansion -/

section JordanBlockCharpoly

private lemma jordanBlock_zero_mul_apply (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (Matrix.jordanBlock (0 : ℂ) n * B) i j =
      if hi : i.1 + 1 < n then B ⟨i.1 + 1, hi⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i.1 + 1 < n
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
    · have hne : i ≠ ⟨i.1 + 1, hi⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [Matrix.jordanBlock_apply, hne]
    · intro l _ hl
      have hne2 : i.1 + 1 ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
      by_cases hil : i = l <;> simp [Matrix.jordanBlock_apply, hil, hne2]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hi]
    exact Finset.sum_eq_zero fun l _ ↦ by
      have hne2 : i.1 + 1 ≠ l.1 := fun h ↦ hi (h ▸ l.isLt)
      simp [Matrix.jordanBlock_apply, hne2]

private lemma mul_jordanBlock_zero_apply (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (B * Matrix.jordanBlock (0 : ℂ) n) i j =
      if hj : 0 < j.1 then B i ⟨j.1 - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : 0 < j.1
  · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
    · have hne1 : (⟨j.1 - 1, by omega⟩ : Fin n) ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      have heq2 : (⟨j.1 - 1, by omega⟩ : Fin n).1 + 1 = j.1 := by dsimp; omega
      simp [Matrix.jordanBlock_apply, hne1, heq2]
    · intro l _ hl
      have hne2 : l.1 + 1 ≠ j.1 := fun h ↦ hl (Fin.ext (by dsimp; omega))
      simp [Matrix.jordanBlock_apply, hne2]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hj]
    exact Finset.sum_eq_zero fun l _ ↦ by
      have hne2 : l.1 + 1 ≠ j.1 := fun h ↦ by omega
      simp [Matrix.jordanBlock_apply, hne2]

private lemma subdiag_sum_eq_sum_range (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (d : Fin n) :
    (∑ k : Fin n, if h : k.1 + d.1 < n then E ⟨k.1 + d.1, h⟩ k else 0) =
      ∑ k ∈ Finset.range n,
        if h : k + d.1 < n then E ⟨k + d.1, h⟩ ⟨k, by omega⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦
    if h : k + d.1 < n then E ⟨k + d.1, h⟩ ⟨k, by omega⟩ else 0)]

private def entryOrZero {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (a b : ℕ) : ℂ :=
  if h : a < n ∧ b < n then E ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

private lemma entryOrZero_of_lt {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    {a b : ℕ} (ha : a < n) (hb : b < n) :
    entryOrZero E a b = E ⟨a, ha⟩ ⟨b, hb⟩ :=
  dite_eq_left ⟨ha, hb⟩

/-- A complex `n × n` matrix `E` lies in the commutator range `{J * B - B * J}` of the
nilpotent Jordan block `J = Matrix.jordanBlock 0 n` if and only if every subdiagonal (including
the main diagonal) of `E` sums to zero. -/
theorem exists_jordanBlock_commutator_iff_subdiag_sum_zero (n : ℕ)
    (E : Matrix (Fin n) (Fin n) ℂ) :
    (∃ B : Matrix (Fin n) (Fin n) ℂ,
      E = Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n) ↔
      ∀ d : Fin n,
        ∑ k : Fin n, (if h : k.1 + d.1 < n then E ⟨k.1 + d.1, h⟩ k else 0) = 0 := by
  constructor
  · rintro ⟨B, rfl⟩ d
    let g : ℕ → ℂ := fun k ↦
      if h : 1 ≤ k ∧ k + d.1 < n then B ⟨k + d.1, h.2⟩ ⟨k - 1, by omega⟩ else 0
    have hg0 : g 0 = 0 := by simp [g]
    have hgn : g n = 0 := by simp [g]
    have hterm : ∀ k : ℕ, (hk : k < n) →
        (if h : k + d.1 < n then
          (Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n) ⟨k + d.1, h⟩ ⟨k, hk⟩
        else 0) = g (k + 1) - g k := by
      intro k hk
      split_ifs with hkd
      · rw [Matrix.sub_apply, jordanBlock_zero_mul_apply, mul_jordanBlock_zero_apply]
        have hg1 : g (k + 1) =
            if h1 : k + 1 + d.1 < n then B ⟨k + 1 + d.1, h1⟩ ⟨k, hk⟩ else 0 := by
          dsimp only [g]
          by_cases h1 : k + 1 + d.1 < n
          · rw [dite_eq_left ⟨by omega, h1⟩, dite_eq_left h1]; rfl
          · rw [dite_eq_right (fun h ↦ h1 h.2), dite_eq_right h1]
        have hg2 : g k =
            if h2 : 0 < k then B ⟨k + d.1, hkd⟩ ⟨k - 1, by omega⟩ else 0 := by
          dsimp only [g]
          by_cases h2 : 0 < k
          · rw [dite_eq_left ⟨h2, hkd⟩, dite_eq_left h2]
          · rw [dite_eq_right (fun h ↦ h2 h.1), dite_eq_right h2]
        rw [hg1, hg2]
        congr 1
        by_cases h1 : (⟨k + d.1, hkd⟩ : Fin n).1 + 1 < n
        · have h1' : k + 1 + d.1 < n := by dsimp at h1; omega
          rw [dite_eq_left h1, dite_eq_left h1']
          congr 1; ext; dsimp; omega
        · have h1' : ¬ k + 1 + d.1 < n := by dsimp at h1; omega
          rw [dite_eq_right h1, dite_eq_right h1']
      · have hg1 : g (k + 1) = 0 := dite_eq_right (fun h ↦ hkd (by omega))
        have hg2 : g k = 0 := dite_eq_right (fun h ↦ hkd h.2)
        rw [hg1, hg2, sub_self]
    rw [subdiag_sum_eq_sum_range]
    have hsum_eq : (∑ k ∈ Finset.range n,
        if h : k + d.1 < n then
          (Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n) ⟨k + d.1, h⟩ ⟨k, by omega⟩
        else 0) = ∑ k ∈ Finset.range n, (g (k + 1) - g k) :=
      Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.mem_range.mp hk)
    rw [hsum_eq, Finset.sum_range_sub g n, hgn, hg0, sub_self]
  · intro hd
    let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
      if i.1 ≤ j.1 then
        ∑ r ∈ Finset.range i.1, entryOrZero E r (j.1 - i.1 + r + 1)
      else
        ∑ r ∈ Finset.range (j.1 + 1), entryOrZero E (i.1 - j.1 - 1 + r) r
    have hB_upper : ∀ {a b : Fin n}, a.1 ≤ b.1 →
        B a b = ∑ r ∈ Finset.range a.1, entryOrZero E r (b.1 - a.1 + r + 1) :=
      fun hab ↦ ite_eq_left hab
    have hB_lower : ∀ {a b : Fin n}, ¬ a.1 ≤ b.1 →
        B a b = ∑ r ∈ Finset.range (b.1 + 1), entryOrZero E (a.1 - b.1 - 1 + r) r :=
      fun hab ↦ ite_eq_right hab
    refine ⟨B, ?_⟩
    ext i j
    rw [Matrix.sub_apply, jordanBlock_zero_mul_apply, mul_jordanBlock_zero_apply]
    by_cases hi : i.1 + 1 < n
    · rw [dite_eq_left hi]
      by_cases hj : 0 < j.1
      · rw [dite_eq_left hj]
        by_cases hij : i.1 < j.1
        · rw [hB_upper (by dsimp; omega), hB_upper (by dsimp; omega)]
          dsimp only
          rw [Finset.sum_range_succ]
          have hsum_eq : (∑ x ∈ Finset.range i.1, entryOrZero E x (j.1 - (i.1 + 1) + x + 1)) =
              ∑ r ∈ Finset.range i.1, entryOrZero E r (j.1 - 1 - i.1 + r + 1) :=
            Finset.sum_congr rfl fun r _ ↦ congrArg (entryOrZero E r) (by omega)
          rw [hsum_eq, add_sub_cancel_left, show j.1 - (i.1 + 1) + i.1 + 1 = j.1 from by omega,
            entryOrZero_of_lt E i.isLt j.isLt]
        · rw [hB_lower (by dsimp; omega), hB_lower (by dsimp; omega)]
          dsimp only
          rw [Finset.sum_range_succ, show j.1 - 1 + 1 = j.1 from by omega]
          have hsum_eq : (∑ x ∈ Finset.range j.1, entryOrZero E (i.1 + 1 - j.1 - 1 + x) x) =
              ∑ r ∈ Finset.range j.1, entryOrZero E (i.1 - (j.1 - 1) - 1 + r) r :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [show i.1 + 1 - j.1 - 1 + r = i.1 - (j.1 - 1) - 1 + r from by omega]
          rw [hsum_eq, add_sub_cancel_left, show i.1 + 1 - j.1 - 1 + j.1 = i.1 from by omega,
            entryOrZero_of_lt E i.isLt j.isLt]
      · rw [dite_eq_right hj, hB_lower (by dsimp; omega), sub_zero]
        dsimp only
        have hj0 : j.1 = 0 := by omega
        simp only [hj0, zero_add, Finset.range_one, Finset.sum_singleton]
        rw [show i.1 + 1 - 0 - 1 + 0 = i.1 from by omega,
          entryOrZero_of_lt E i.isLt (by omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
    · rw [dite_eq_right hi]
      have hin : i.1 + 1 = n := by omega
      let d : Fin n := ⟨n - 1 - j.1, by omega⟩
      have hd_eq := hd d
      rw [subdiag_sum_eq_sum_range] at hd_eq
      have hsplit : (∑ k ∈ Finset.range n,
          if h : k + d.1 < n then E ⟨k + d.1, h⟩ ⟨k, by omega⟩ else 0) =
          ∑ k ∈ Finset.range (j.1 + 1), entryOrZero E (k + (n - 1 - j.1)) k := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : j.1 + 1 ≤ n)]
        have h1 : (∑ k ∈ Finset.range (j.1 + 1),
            if h : k + d.1 < n then E ⟨k + d.1, h⟩ ⟨k, by omega⟩ else 0) =
            ∑ k ∈ Finset.range (j.1 + 1), entryOrZero E (k + (n - 1 - j.1)) k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' : k < j.1 + 1 := Finset.mem_range.mp hk
          have hkd : k + d.1 < n := by dsimp [d]; omega
          rw [dite_eq_left hkd, entryOrZero_of_lt E (by omega) (by omega)]
        have h2 : (∑ k ∈ Finset.Ico (j.1 + 1) n,
            if h : k + d.1 < n then E ⟨k + d.1, h⟩ ⟨k, by omega⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk1 : j.1 + 1 ≤ k := (Finset.mem_Ico.mp hk).1
          exact dite_eq_right (by dsimp [d]; omega)
        rw [h1, h2, add_zero]
      rw [hsplit, Finset.sum_range_succ, show j.1 + (n - 1 - j.1) = i.1 from by omega,
        entryOrZero_of_lt E i.isLt j.isLt] at hd_eq
      by_cases hj : 0 < j.1
      · rw [dite_eq_left hj, hB_lower (by dsimp; omega), zero_sub]
        dsimp only
        rw [show j.1 - 1 + 1 = j.1 from by omega]
        have hsum_eq : (∑ r ∈ Finset.range j.1, entryOrZero E (i.1 - (j.1 - 1) - 1 + r) r) =
            ∑ k ∈ Finset.range j.1, entryOrZero E (k + (n - 1 - j.1)) k :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [show i.1 - (j.1 - 1) - 1 + r = r + (n - 1 - j.1) from by omega]
        rw [hsum_eq]
        exact eq_neg_of_add_eq_zero_right hd_eq
      · rw [dite_eq_right hj, sub_self]
        have hj0 : j.1 = 0 := by omega
        simp only [hj0, Finset.range_zero, Finset.sum_empty, zero_add] at hd_eq
        have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq]; exact hd_eq

/-- The kernel of the commutator map `B ↦ J * B - B * J` for the nilpotent Jordan block
`J = Matrix.jordanBlock (0 : ℂ) n` consists precisely of upper-triangular Toeplitz matrices
(`main.tex`, line 1230). -/
theorem jordanBlock_commutator_eq_zero_iff_upperTriangularToeplitz (n : ℕ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.jordanBlock (0 : ℂ) n * B - B * Matrix.jordanBlock (0 : ℂ) n = 0 ↔
      ∃ c : Fin n → ℂ, ∀ i j : Fin n,
        B i j = if h : i.1 ≤ j.1 then c ⟨j.1 - i.1, by omega⟩ else 0 := by
  constructor
  · intro hcomm
    have hentry : ∀ i j : Fin n,
        (if hi : i.1 + 1 < n then B ⟨i.1 + 1, hi⟩ j else 0) =
          if hj : 0 < j.1 then B i ⟨j.1 - 1, by omega⟩ else 0 := by
      intro i j
      have h0 := congrFun (congrFun hcomm i) j
      rw [Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero,
        jordanBlock_zero_mul_apply, mul_jordanBlock_zero_apply] at h0
      exact h0
    have hlower : ∀ (k : ℕ) (hk : k < n) (i : Fin n), k < i.1 → B i ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero =>
        intro hk i hi
        have h1 := hentry ⟨i.1 - 1, by omega⟩ ⟨0, hk⟩
        rw [dite_eq_left (by dsimp; omega), dite_eq_right (by dsimp; omega)] at h1
        have hi_eq : (⟨(⟨i.1 - 1, by omega⟩ : Fin n).1 + 1, by dsimp; omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        simpa only [hi_eq] using h1
      | succ k ih =>
        intro hk i hi
        have h1 := hentry ⟨i.1 - 1, by omega⟩ ⟨k + 1, hk⟩
        rw [dite_eq_left (by dsimp; omega), dite_eq_left (by dsimp; omega)] at h1
        have hi_eq : (⟨(⟨i.1 - 1, by omega⟩ : Fin n).1 + 1, by dsimp; omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        have hk_eq : (⟨(⟨k + 1, hk⟩ : Fin n).1 - 1, by dsimp; omega⟩ : Fin n) =
            ⟨k, by omega⟩ := Fin.ext rfl
        simp only [hi_eq, hk_eq] at h1
        rw [h1]
        exact ih (by omega) ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
    have hupper : ∀ (k : ℕ) (hk : k < n) (j : Fin n), k ≤ j.1 →
        B ⟨k, hk⟩ j = B ⟨0, by omega⟩ ⟨j.1 - k, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk j _
        rfl
      | succ k ih =>
        intro hk j hj
        have h1 := hentry ⟨k, by omega⟩ j
        rw [dite_eq_left (by dsimp; omega), dite_eq_left (by omega)] at h1
        have hk_eq : (⟨(⟨k, by omega⟩ : Fin n).1 + 1, by dsimp; omega⟩ : Fin n) = ⟨k + 1, hk⟩ :=
          Fin.ext rfl
        rw [← hk_eq, h1, ih (by omega) ⟨j.1 - 1, by omega⟩ (by dsimp; omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
    refine ⟨fun d ↦ B ⟨0, Nat.zero_lt_of_lt d.isLt⟩ d, fun i j ↦ ?_⟩
    by_cases hij : i.1 ≤ j.1
    · rw [dite_eq_left hij]
      exact hupper i.1 i.isLt j hij
    · rw [dite_eq_right hij]
      exact hlower j.1 j.isLt i (by omega)
  · rintro ⟨c, hB⟩
    ext i j
    rw [Matrix.sub_apply, Matrix.zero_apply, jordanBlock_zero_mul_apply,
      mul_jordanBlock_zero_apply]
    by_cases hi : i.1 + 1 < n
    · rw [dite_eq_left hi]
      by_cases hj : 0 < j.1
      · rw [dite_eq_left hj, hB ⟨i.1 + 1, hi⟩ j, hB i ⟨j.1 - 1, by omega⟩]
        by_cases hij : i.1 + 1 ≤ j.1
        · have hij' : i.1 ≤ (⟨j.1 - 1, by omega⟩ : Fin n).1 := by dsimp; omega
          rw [dite_eq_left hij, dite_eq_left hij', sub_eq_zero]
          congr 1; ext; dsimp; omega
        · have hij' : ¬ i.1 ≤ (⟨j.1 - 1, by omega⟩ : Fin n).1 := by dsimp; omega
          rw [dite_eq_right hij, dite_eq_right hij', sub_self]
      · rw [dite_eq_right hj, hB ⟨i.1 + 1, hi⟩ j, dite_eq_right (by dsimp; omega), sub_self]
    · rw [dite_eq_right hi]
      by_cases hj : 0 < j.1
      · rw [dite_eq_left hj, hB i ⟨j.1 - 1, by omega⟩, dite_eq_right (by dsimp; omega), sub_self]
      · rw [dite_eq_right hj, sub_self]

/-- Uniqueness up to upper-triangular Toeplitz matrices (`main.tex`, line 1230): two matrices `B₁`
and `B₂` yield the same Jordan-block commutator `J * B₁ - B₁ * J = J * B₂ - B₂ * J` if and only
if `B₁ - B₂` is upper-triangular Toeplitz. -/
theorem jordanBlock_commutator_eq_commutator_iff (n : ℕ)
    (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.jordanBlock (0 : ℂ) n * B₁ - B₁ * Matrix.jordanBlock (0 : ℂ) n =
        Matrix.jordanBlock (0 : ℂ) n * B₂ - B₂ * Matrix.jordanBlock (0 : ℂ) n ↔
      ∃ c : Fin n → ℂ, ∀ i j : Fin n,
        (B₁ - B₂) i j = if h : i.1 ≤ j.1 then c ⟨j.1 - i.1, by omega⟩ else 0 := by
  have hsub : Matrix.jordanBlock (0 : ℂ) n * (B₁ - B₂) -
        (B₁ - B₂) * Matrix.jordanBlock (0 : ℂ) n =
      (Matrix.jordanBlock (0 : ℂ) n * B₁ - B₁ * Matrix.jordanBlock (0 : ℂ) n) -
        (Matrix.jordanBlock (0 : ℂ) n * B₂ - B₂ * Matrix.jordanBlock (0 : ℂ) n) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [← sub_eq_zero, ← hsub]
  exact jordanBlock_commutator_eq_zero_iff_upperTriangularToeplitz n (B₁ - B₂)

private lemma jordanBlock_zero_pow_apply {R : Type*} [CommRing R] (n m : ℕ) (i j : Fin n) :
    ((Matrix.of fun a b : Fin n ↦
        if a = b then (0 : R) else if a.1 + 1 = b.1 then 1 else 0) ^ m) i j =
      if i.1 + m = j.1 then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Fin.val_ne_of_ne hij]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    by_cases hij : i.1 + (m + 1) = j.1
    · rw [ite_eq_left hij, Finset.sum_eq_single ⟨i.1 + m, by omega⟩]
      · have hne : (⟨i.1 + m, by omega⟩ : Fin n) ≠ j := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        have heq : (⟨i.1 + m, by omega⟩ : Fin n).1 + 1 = j.1 := by dsimp; omega
        simp [hne, heq]
      · intro l _ hl
        by_cases h1 : i.1 + m = l.1
        · exact False.elim (hl (Fin.ext h1.symm))
        · simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases h1 : i.1 + m = l.1
      · have hne2 : l.1 + 1 ≠ j.1 := fun h ↦ hij (by omega)
        by_cases hlj : l = j <;> simp [h1, hlj, hne2]
      · simp [h1]

private lemma jordanBlock_zero_pow_self {R : Type*} [CommRing R] (n : ℕ) :
    (Matrix.of fun a b : Fin n ↦
        if a = b then (0 : R) else if a.1 + 1 = b.1 then 1 else 0) ^ n = 0 := by
  ext i j
  rw [jordanBlock_zero_pow_apply]
  exact ite_eq_right (by omega)

/-- Polynomial adjugate identity for the nilpotent Jordan block `J = Matrix.jordanBlock 0 n`:
`adjugate (X • 1 - J) = ∑ k ∈ Finset.range n, X ^ (n - 1 - k) • J ^ k` over `Polynomial ℂ`. -/
theorem adjugate_sub_jordanBlock_zero (n : ℕ) :
    let J_poly : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
      (Matrix.jordanBlock (0 : ℂ) n).map Polynomial.C
    Matrix.adjugate ((Polynomial.X : Polynomial ℂ) •
        (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) - J_poly) =
      ∑ k ∈ Finset.range n, (Polynomial.X : Polynomial ℂ) ^ (n - 1 - k) • J_poly ^ k := by
  intro J_poly
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  let M : Matrix (Fin n) (Fin n) (Polynomial ℂ) := (Polynomial.X : Polynomial ℂ) • 1 - J_poly
  let S : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    ∑ k ∈ Finset.range n, (Polynomial.X : Polynomial ℂ) ^ (n - 1 - k) • J_poly ^ k
  have hJ_eq : J_poly = Matrix.of (fun a b : Fin n ↦
      if a = b then (0 : Polynomial ℂ) else if a.1 + 1 = b.1 then 1 else 0) := by
    ext a b; by_cases hab : a = b <;> simp [J_poly, Matrix.jordanBlock_apply, hab]
  have hJn : J_poly ^ n = 0 := by rw [hJ_eq]; exact jordanBlock_zero_pow_self n
  have hMS : M * S = (Polynomial.X : Polynomial ℂ) ^ n •
      (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) := by
    dsimp only [M, S]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Finset.smul_sum, Finset.mul_sum]
    let f : ℕ → Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
      fun k ↦ (Polynomial.X : Polynomial ℂ) ^ (n - k) • J_poly ^ k
    have hsub :
        (∑ k ∈ Finset.range n,
          (Polynomial.X : Polynomial ℂ) •
            ((Polynomial.X : Polynomial ℂ) ^ (n - 1 - k) • J_poly ^ k)) -
        (∑ k ∈ Finset.range n,
          J_poly * ((Polynomial.X : Polynomial ℂ) ^ (n - 1 - k) • J_poly ^ k)) =
        ∑ k ∈ Finset.range n, (f k - f (k + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < n := Finset.mem_range.mp hk
      have h1 : (Polynomial.X : Polynomial ℂ) •
          ((Polynomial.X : Polynomial ℂ) ^ (n - 1 - k) • J_poly ^ k) = f k := by
        rw [smul_smul, ← pow_succ', show (n - 1 - k) + 1 = n - k from by omega]
      have h2 : J_poly * ((Polynomial.X : Polynomial ℂ) ^ (n - 1 - k) • J_poly ^ k) =
          f (k + 1) := by
        rw [Algebra.mul_smul_comm, ← pow_succ', show n - 1 - k = n - (k + 1) from by omega]
      rw [h1, h2]
    rw [hsub, Finset.sum_range_sub' f n]
    simp only [f, Nat.sub_zero, pow_zero, Nat.sub_self, hJn, smul_zero, sub_zero]
  have hdet : M.det = (Polynomial.X : Polynomial ℂ) ^ n := by
    have htri : M.BlockTriangular id := by
      intro i j hij
      have hne1 : i ≠ j := Fin.ne_of_gt hij
      have hne2 : i.1 + 1 ≠ j.1 := by dsimp [id] at hij; omega
      simp [M, J_poly, Matrix.jordanBlock_apply, hne1, hne2]
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [M, J_poly]
  have hcancel : (Polynomial.X : Polynomial ℂ) ^ n • M.adjugate =
      (Polynomial.X : Polynomial ℂ) ^ n • S := by
    calc (Polynomial.X : Polynomial ℂ) ^ n • M.adjugate
        = (M.det • (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ))) * M.adjugate := by
          rw [hdet, Matrix.smul_mul, Matrix.one_mul]
      _ = (M.adjugate * M) * M.adjugate := by rw [Matrix.adjugate_mul]
      _ = M.adjugate * (M * M.adjugate) := by rw [Matrix.mul_assoc]
      _ = M.adjugate * (M * S) := by rw [Matrix.mul_adjugate, hdet, hMS]
      _ = (M.adjugate * M) * S := by rw [Matrix.mul_assoc]
      _ = (Polynomial.X : Polynomial ℂ) ^ n • S := by
          rw [Matrix.adjugate_mul, hdet, Matrix.smul_mul, Matrix.one_mul]
  refine Matrix.ext fun i j ↦ ?_
  have hij := congrFun (congrFun hcancel i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ (pow_ne_zero n Polynomial.X_ne_zero) hij

/-- Bivariate characteristic polynomial `det (t • 1 - (J + ε • E))` in `(Polynomial ℂ)[ε]`,
where the outer variable `Polynomial.X` is `ε` and the inner variable is `t`. -/
def jordanBlockCharpolyPoly (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) :
    Polynomial (Polynomial ℂ) :=
  (Matrix.scalar (Fin n) (Polynomial.C Polynomial.X) -
    ((Matrix.jordanBlock (0 : ℂ) n).map (Polynomial.C ∘ Polynomial.C) +
      (Polynomial.X : Polynomial (Polynomial ℂ)) • E.map (Polynomial.C ∘ Polynomial.C))).det

/-- Definitional unfolding of `jordanBlockCharpolyPoly`. -/
theorem jordanBlockCharpolyPoly_def (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) :
    jordanBlockCharpolyPoly n E =
      (Matrix.scalar (Fin n) (Polynomial.C Polynomial.X) -
        ((Matrix.jordanBlock (0 : ℂ) n).map (Polynomial.C ∘ Polynomial.C) +
          (Polynomial.X : Polynomial (Polynomial ℂ)) •
            E.map (Polynomial.C ∘ Polynomial.C))).det := rfl

/-- Evaluating `jordanBlockCharpolyPoly n E` at `Polynomial.C ε` recovers
`(Matrix.jordanBlock 0 n + ε • E).charpoly`. -/
theorem jordanBlockCharpolyPoly_eval (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (ε : ℂ) :
    (jordanBlockCharpolyPoly n E).eval (Polynomial.C ε) =
      (Matrix.jordanBlock (0 : ℂ) n + ε • E).charpoly := by
  rw [jordanBlockCharpolyPoly_def, Matrix.charpoly, Matrix.charmatrix,
    ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · simp [hij]; ring
  · by_cases h2 : i.1 + 1 = j.1 <;> simp [hij, h2] <;> ring

private lemma prod_add_X_mul_coeff_zero {ι R : Type*} [CommRing R]
    (s : Finset ι) (a b : ι → R) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff 0 =
      ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Polynomial.mul_coeff_zero,
      Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero, ih]

private lemma prod_add_X_mul_coeff_one {ι R : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (a b : ι → R) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff 1 =
      ∑ k ∈ s, b k * ∏ i ∈ s.erase k, a i := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Polynomial.mul_coeff_one, Polynomial.coeff_add,
      Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero, Polynomial.coeff_add,
      Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, ih,
      prod_add_X_mul_coeff_zero, Finset.sum_insert hj, Finset.erase_insert hj, Finset.mul_sum,
      add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
    have hj_not : j ∉ s.erase k := fun h ↦ hj (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hjk, Finset.prod_insert hj_not]
    ring

private lemma det_add_X_smul_coeff_one {n : ℕ} {R : Type*} [CommRing R]
    (A F : Matrix (Fin n) (Fin n) R) :
    (A.map Polynomial.C + (Polynomial.X : Polynomial R) • F.map Polynomial.C).det.coeff 1 =
      (A.adjugate * F).trace := by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ •
        ∏ i : Fin n, (A.map Polynomial.C +
          (Polynomial.X : Polynomial R) • F.map Polynomial.C) (σ i) i).coeff 1 =
      ∑ k : Fin n, Equiv.Perm.sign σ • (F (σ k) k * ∏ i ∈ Finset.univ.erase k, A (σ i) i) := by
    intro σ
    rw [AddMonoidAlgebra.coeff_smul_apply]
    have hprod : (∏ i : Fin n, (A.map Polynomial.C +
        (Polynomial.X : Polynomial R) • F.map Polynomial.C) (σ i) i) =
        ∏ i : Fin n, (Polynomial.C (A (σ i) i) + Polynomial.X * Polynomial.C (F (σ i) i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [hprod, prod_add_X_mul_coeff_one, Finset.smul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm, Matrix.trace]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  have hpartition : (∑ j : Fin n, A.adjugate k j * F j k) =
      ∑ j : Fin n, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ k = j),
        Equiv.Perm.sign σ • (F (σ k) k * ∏ i ∈ Finset.univ.erase k, A (σ i) i) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.adjugate_apply, Matrix.det_apply, Finset.sum_mul,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin n) ↦ σ k = j)]
    have hzero : (∑ x ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ¬ σ k = j),
        (Equiv.Perm.sign x •
          ∏ i : Fin n, Matrix.updateRow A j (Pi.single k 1) (x i) i) * F j k) = 0 := by
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      have hne : σ k ≠ j := (Finset.mem_filter.mp hσ).2
      have hprod0 : (∏ i : Fin n, Matrix.updateRow A j (Pi.single k 1) (σ i) i) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) ?_
        rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
        exact Pi.single_eq_of_ne (fun h ↦ hne (by rw [← h, Equiv.apply_symm_apply])) 1
      rw [hprod0, smul_zero, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hsk : σ k = j := (Finset.mem_filter.mp hσ).2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hhead : Matrix.updateRow A j (Pi.single k 1) (σ k) k = 1 := by
      rw [hsk, Matrix.updateRow_self, Pi.single_eq_same]
    have htail : (∏ i ∈ Finset.univ.erase k, Matrix.updateRow A j (Pi.single k 1) (σ i) i) =
        ∏ i ∈ Finset.univ.erase k, A (σ i) i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      rw [Matrix.updateRow_ne (fun h ↦ hik (σ.injective (h.trans hsk.symm)))]
    rw [hhead, one_mul, htail, hsk, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    ring
  rw [hpartition]
  symm
  exact Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin n) ↦ σ k)
    (fun σ ↦ Equiv.Perm.sign σ • (F (σ k) k * ∏ i ∈ Finset.univ.erase k, A (σ i) i))

/-- Vanishing of the `ε^1` coefficient of `(Matrix.jordanBlock 0 n + ε • E).charpoly` when
`E = J * B - B * J`: `(jordanBlockCharpolyPoly n E).coeff 1 = 0` (and `.coeff 0 = X ^ n`). -/
theorem charpoly_jordanBlock_add_smul_linear_coeff_eq_zero (n : ℕ)
    {E : Matrix (Fin n) (Fin n) ℂ}
    (hE : ∃ B : Matrix (Fin n) (Fin n) ℂ,
      E = Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n) :
    (jordanBlockCharpolyPoly n E).coeff 1 = 0 ∧
      (jordanBlockCharpolyPoly n E).coeff 0 = Polynomial.X ^ n := by
  obtain ⟨B, rfl⟩ := hE
  let T := Polynomial ℂ
  let J_T : Matrix (Fin n) (Fin n) T := (Matrix.jordanBlock (0 : ℂ) n).map Polynomial.C
  let B_T : Matrix (Fin n) (Fin n) T := B.map Polynomial.C
  let A_T : Matrix (Fin n) (Fin n) T := (Polynomial.X : T) • 1 - J_T
  let F_T : Matrix (Fin n) (Fin n) T := -(J_T * B_T - B_T * J_T)
  have hpoly_eq :
      jordanBlockCharpolyPoly n (Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n) =
        (A_T.map Polynomial.C + (Polynomial.X : Polynomial T) • F_T.map Polynomial.C).det := by
    rw [jordanBlockCharpolyPoly_def]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    have hmul : ∀ a b : Fin n,
        Polynomial.C ((Matrix.jordanBlock (0 : ℂ) n * B -
          B * Matrix.jordanBlock (0 : ℂ) n) a b) = (J_T * B_T - B_T * J_T) a b := by
      intro a b
      simp only [J_T, B_T, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, map_sub,
        map_sum, map_mul]
    have hJ : ∀ a b : Fin n, Polynomial.C (Matrix.jordanBlock (0 : ℂ) n a b) = J_T a b :=
      fun _ _ ↦ rfl
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Function.comp_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ite_true,
        Matrix.neg_apply, A_T, F_T, Matrix.one_apply, smul_eq_mul]
      rw [← Matrix.sub_apply, hmul, hJ, mul_one, Polynomial.C_sub, Polynomial.C_neg,
        Matrix.sub_apply]
      ring
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Function.comp_apply, Matrix.scalar_apply, Matrix.diagonal_apply, hij, ite_false,
        Matrix.neg_apply, A_T, F_T, Matrix.one_apply, smul_eq_mul]
      rw [← Matrix.sub_apply, hmul, hJ, mul_zero, zero_sub, zero_sub, Polynomial.C_neg,
        Polynomial.C_neg, Matrix.sub_apply]
      ring
  rw [hpoly_eq]
  refine ⟨?_, ?_⟩
  · rw [det_add_X_smul_coeff_one A_T F_T, adjugate_sub_jordanBlock_zero n]
    simp only [F_T, Matrix.mul_neg, Matrix.trace_neg, Finset.sum_mul, Matrix.trace_sum,
      Matrix.smul_mul, Matrix.trace_smul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have htr : (J_T ^ k * (J_T * B_T - B_T * J_T)).trace = 0 := by
      rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc (J_T ^ k) J_T B_T,
        ← pow_succ, ← Matrix.mul_assoc (J_T ^ k) B_T J_T,
        Matrix.trace_mul_comm (J_T ^ k * B_T) J_T, ← Matrix.mul_assoc J_T (J_T ^ k) B_T,
        ← pow_succ', sub_self]
    change -(Polynomial.X ^ (n - 1 - k) • (J_T ^ k * (J_T * B_T - B_T * J_T)).trace) = 0
    rw [htr, smul_zero, neg_zero]
  · rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    have hmap : (Polynomial.evalRingHom (0 : T)).mapMatrix
        (A_T.map Polynomial.C + (Polynomial.X : Polynomial T) • F_T.map Polynomial.C) = A_T := by
      refine Matrix.ext fun i j ↦ ?_; simp
    rw [hmap]
    have htri : A_T.BlockTriangular id := by
      intro i j hij
      have hne1 : i ≠ j := Fin.ne_of_gt hij
      have hne2 : i.1 + 1 ≠ j.1 := by dsimp [id] at hij; omega
      simp [A_T, J_T, Matrix.jordanBlock_apply, hne1, hne2]
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [A_T, J_T]

/-- Determinant polynomial `det (Matrix.jordanBlock 0 n + ε • E)` in `Polynomial ℂ`. -/
def jordanBlockDetPoly (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) : Polynomial ℂ :=
  ((Matrix.jordanBlock (0 : ℂ) n).map Polynomial.C +
    (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det

/-- Definitional unfolding of `jordanBlockDetPoly`. -/
theorem jordanBlockDetPoly_def (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) :
    jordanBlockDetPoly n E =
      ((Matrix.jordanBlock (0 : ℂ) n).map Polynomial.C +
        (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det := rfl

/-- Evaluating `jordanBlockDetPoly n E` at `ε : ℂ` recovers
`Matrix.det (Matrix.jordanBlock 0 n + ε • E)`. -/
theorem jordanBlockDetPoly_eval (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (ε : ℂ) :
    (jordanBlockDetPoly n E).eval ε =
      Matrix.det (Matrix.jordanBlock (0 : ℂ) n + ε • E) := by
  rw [jordanBlockDetPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_; simp; ring

private lemma prod_add_X_mul_coeff_two {ι R : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (a b : ι → R) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff 2 =
      ∑ t ∈ s.powersetCard 2, (∏ x ∈ t, b x) * (∏ i ∈ s \ t, a i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hp : (∅ : Finset ι).powersetCard 2 = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp)
    simp [Polynomial.coeff_one, hp]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Polynomial.coeff_mul]
    have hanti : Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
    have hsum3 : (∑ p ∈ Finset.antidiagonal 2,
        (Polynomial.C (a j) + Polynomial.X * Polynomial.C (b j)).coeff p.1 *
        (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff p.2) =
        a j * (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff 2 +
          b j * (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff 1 := by
      rw [hanti, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      simp [Polynomial.coeff_C_succ]
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert j)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
      exact hj ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self j u))
    have hinj : Set.InjOn (insert j) (s.powersetCard 1 : Set (Finset ι)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : j ∉ u₁ := fun h ↦ hj ((Finset.mem_powersetCard.mp hu₁).1 h)
      have h2 : j ∉ u₂ := fun h ↦ hj ((Finset.mem_powersetCard.mp hu₂).1 h)
      calc u₁ = (insert j u₁).erase j := (Finset.erase_insert h1).symm
        _ = (insert j u₂).erase j := congrArg (·.erase j) heq
        _ = u₂ := Finset.erase_insert h2
    rw [hsum3, ih, prod_add_X_mul_coeff_one, Finset.powersetCard_succ_insert hj,
      Finset.sum_union hdisj, Finset.sum_image hinj]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hjt : j ∉ t := fun h ↦ hj ((Finset.mem_powersetCard.mp ht).1 h)
      rw [Finset.insert_sdiff_of_notMem _ hjt,
        Finset.prod_insert (Finset.notMem_sdiff_of_notMem_left hj)]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ ({k} : Finset ι)) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hk,
          Finset.card_singleton k⟩
      · intro k₁ _ k₂ _ heq
        exact Finset.singleton_injective heq
      · intro u hu
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hu
        obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard
        exact ⟨k, hsub (Finset.mem_singleton_self k), rfl⟩
      · intro k hks
        have hjk : j ≠ k := fun h ↦ hj (h ▸ hks)
        have hju : j ∉ ({k} : Finset ι) := Finset.notMem_singleton.mpr hjk
        have hsdiff : insert j s \ insert j {k} = s.erase k := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
            not_or]
          exact ⟨fun ⟨hx, hxj, hxk⟩ ↦ ⟨hxk, hx.resolve_left hxj⟩,
            fun ⟨hxk, hxs⟩ ↦ ⟨Or.inr hxs, fun h ↦ hj (h ▸ hxs), hxk⟩⟩
        rw [Finset.prod_insert hju, Finset.prod_singleton, hsdiff]
        ring

private def cycleDown (n a m : ℕ) (hm : a + m < n) : Equiv.Perm (Fin n) :=
  match m with
  | 0 => 1
  | m + 1 => Equiv.swap ⟨a + m, by omega⟩ ⟨a + m + 1, hm⟩ * cycleDown n a m (by omega)

private lemma sign_cycleDown (n a m : ℕ) (hm : a + m < n) :
    Equiv.Perm.sign (cycleDown n a m hm) = (-1 : ℤˣ) ^ m := by
  induction m with
  | zero => simp [cycleDown]
  | succ m ih =>
    rw [cycleDown, map_mul, ih (by omega), Equiv.Perm.sign_swap (fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega), pow_succ']

private lemma cycleDown_apply_of_lt (n a m : ℕ) (hm : a + m < n) (i : Fin n) (hi : i.1 < a) :
    cycleDown n a m hm i = i := by
  induction m with
  | zero => simp [cycleDown]
  | succ m ih =>
    rw [cycleDown, Equiv.Perm.mul_apply, ih (by omega), Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)]

private lemma cycleDown_apply_of_gt (n a m : ℕ) (hm : a + m < n) (i : Fin n) (hi : a + m < i.1) :
    cycleDown n a m hm i = i := by
  induction m with
  | zero => simp [cycleDown]
  | succ m ih =>
    rw [cycleDown, Equiv.Perm.mul_apply, ih (by omega) (by omega), Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)]

private lemma cycleDown_apply_base (n a m : ℕ) (hm : a + m < n) :
    cycleDown n a m hm ⟨a, by omega⟩ = ⟨a + m, hm⟩ := by
  induction m with
  | zero => simp [cycleDown]
  | succ m ih =>
    rw [cycleDown, Equiv.Perm.mul_apply, ih (by omega), Equiv.swap_apply_left]
    exact Fin.ext (by dsimp; omega)

private lemma cycleDown_apply_step (n a m k : ℕ) (hm : a + m < n) (hk1 : 1 ≤ k) (hk2 : k ≤ m) :
    cycleDown n a m hm ⟨a + k, by omega⟩ = ⟨a + k - 1, by omega⟩ := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [cycleDown, Equiv.Perm.mul_apply]
    by_cases hkm : k = m + 1
    · subst hkm
      rw [cycleDown_apply_of_gt n a m (by omega) ⟨a + (m + 1), by omega⟩ (by dsimp; omega)]
      have heq : (⟨a + (m + 1), by omega⟩ : Fin n) = ⟨a + m + 1, hm⟩ := Fin.ext (by dsimp; omega)
      rw [heq, Equiv.swap_apply_right]
      exact Fin.ext rfl
    · have hk_le : k ≤ m := by omega
      rw [ih k (by omega) hk1 hk_le, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
        (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)]

private def jordanSplitPerm (n : ℕ) (hn : 2 ≤ n) (r : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  cycleDown n 0 r.1 (by omega) * cycleDown n (r.1 + 1) (n - r.1 - 2) (by omega)

private lemma sign_jordanSplitPerm (n : ℕ) (hn : 2 ≤ n) (r : Fin (n - 1)) :
    (Equiv.Perm.sign (jordanSplitPerm n hn r) : ℂ) = (-1 : ℂ) ^ n := by
  rw [jordanSplitPerm, map_mul, sign_cycleDown, sign_cycleDown, ← pow_add]
  have hsum : r.1 + (n - r.1 - 2) = n - 2 := by omega
  rw [hsum, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one, show n = (n - 2) + 2 from by omega, pow_add]
  norm_num

private lemma jordanSplitPerm_apply_zero (n : ℕ) (hn : 2 ≤ n) (r : Fin (n - 1)) :
    jordanSplitPerm n hn r ⟨0, by omega⟩ = ⟨r.1, by omega⟩ := by
  rw [jordanSplitPerm, Equiv.Perm.mul_apply,
    cycleDown_apply_of_lt n (r.1 + 1) (n - r.1 - 2) (by omega) ⟨0, by omega⟩ (by dsimp; omega),
    cycleDown_apply_base n 0 r.1 (by omega)]
  exact Fin.ext (by dsimp; omega)

private lemma jordanSplitPerm_apply_succ_r (n : ℕ) (hn : 2 ≤ n) (r : Fin (n - 1)) :
    jordanSplitPerm n hn r ⟨r.1 + 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  rw [jordanSplitPerm, Equiv.Perm.mul_apply]
  have h1 : cycleDown n (r.1 + 1) (n - r.1 - 2) (by omega) ⟨r.1 + 1, by omega⟩ =
      ⟨n - 1, by omega⟩ := by
    rw [cycleDown_apply_base n (r.1 + 1) (n - r.1 - 2) (by omega)]
    exact Fin.ext (by dsimp; omega)
  rw [h1]
  exact cycleDown_apply_of_gt n 0 r.1 (by omega) ⟨n - 1, by omega⟩ (by dsimp; omega)

private lemma jordanSplitPerm_apply_other (n : ℕ) (hn : 2 ≤ n) (r : Fin (n - 1))
    {i : Fin n} (hi0 : i.1 ≠ 0) (hir : i.1 ≠ r.1 + 1) :
    (jordanSplitPerm n hn r i).1 + 1 = i.1 := by
  rw [jordanSplitPerm, Equiv.Perm.mul_apply]
  by_cases hle : i.1 ≤ r.1
  · rw [cycleDown_apply_of_lt n (r.1 + 1) (n - r.1 - 2) (by omega) i (by omega)]
    have h1 := cycleDown_apply_step n 0 r.1 i.1 (by omega) (by omega) hle
    have hi_eq : (⟨0 + i.1, by omega⟩ : Fin n) = i := by ext; dsimp; omega
    rw [hi_eq] at h1
    rw [h1]; dsimp; omega
  · let k : ℕ := i.1 - (r.1 + 1)
    have h1 := cycleDown_apply_step n (r.1 + 1) (n - r.1 - 2) k (by omega) (by omega) (by omega)
    have hi_eq : (⟨r.1 + 1 + k, by omega⟩ : Fin n) = i := by ext; dsimp [k]; omega
    rw [hi_eq] at h1
    rw [h1, cycleDown_apply_of_gt n 0 r.1 (by omega) _ (by dsimp [k]; omega)]
    dsimp [k]; omega

private lemma jordanBlock_pair_sum {n : ℕ} (hn : 2 ≤ n) {E : Matrix (Fin n) (Fin n) ℂ}
    (hEn0 : E ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = 0) (r : Fin (n - 1)) :
    let t : Finset (Fin n) := {⟨0, by omega⟩, ⟨r.1 + 1, by omega⟩}
    (∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ((∏ x ∈ t, E (σ x) x) *
        ∏ i ∈ Finset.univ \ t, Matrix.jordanBlock (0 : ℂ) n (σ i) i)) =
      (-1 : ℂ) ^ n *
        (E ⟨n - 1, by omega⟩ ⟨r.1 + 1, by omega⟩ * E ⟨r.1, by omega⟩ ⟨0, by omega⟩) := by
  intro t
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₂ : Fin n := ⟨r.1 + 1, by omega⟩
  have hne : i₀ ≠ i₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₂] at hv; omega
  let τ := jordanSplitPerm n hn r
  have hsum_single : (∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ((∏ x ∈ t, E (σ x) x) *
        ∏ i ∈ Finset.univ \ t, Matrix.jordanBlock (0 : ℂ) n (σ i) i)) =
      Equiv.Perm.sign τ • ((∏ x ∈ t, E (τ x) x) *
        ∏ i ∈ Finset.univ \ t, Matrix.jordanBlock (0 : ℂ) n (τ i) i) := by
    refine Finset.sum_eq_single τ ?_ (fun h ↦ (h (Finset.mem_univ τ)).elim)
    intro σ _ hστ
    by_cases hJ : (∏ i ∈ Finset.univ \ t, Matrix.jordanBlock (0 : ℂ) n (σ i) i) = 0
    · rw [hJ, mul_zero, smul_zero]
    · have hsucc : ∀ i : Fin n, i ∉ t → (σ i).1 + 1 = i.1 := by
        intro i hit
        have himem : i ∈ Finset.univ \ t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩
        have hJi : Matrix.jordanBlock (0 : ℂ) n (σ i) i ≠ 0 :=
          fun h0' ↦ hJ (Finset.prod_eq_zero himem h0')
        simp only [Matrix.jordanBlock_apply] at hJi
        split_ifs at hJi with h1 h2
        · exact False.elim (hJi rfl)
        · exact h2
        · exact False.elim (hJi rfl)
      have hσ_img : ∀ a ∈ t, σ a = ⟨r.1, by omega⟩ ∨ σ a = ⟨n - 1, by omega⟩ := by
        intro a ha
        by_contra hneither
        push Not at hneither
        have hlt : (σ a).1 + 1 < n := by
          have := (σ a).isLt
          have hne_last : (σ a).1 ≠ n - 1 := fun h ↦ hneither.2 (Fin.ext h)
          omega
        let b : Fin n := ⟨(σ a).1 + 1, hlt⟩
        have hb_ne0 : b ≠ i₀ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [b, i₀] at hv; omega
        have hb_ne2 : b ≠ i₂ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [b, i₂] at hv
          exact hneither.1 (Fin.ext (by dsimp; omega))
        have hb_nt : b ∉ t := by
          simp only [t, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hb_ne0, hb_ne2⟩
        have hσb := hsucc b hb_nt
        have hba : b = a := σ.injective (Fin.ext (by dsimp [b] at hσb ⊢; omega))
        exact hb_nt (hba ▸ ha)
      rcases hσ_img i₀ (Finset.mem_insert_self _ _) with hσ0_r | hσ0_n
      · exfalso; apply hστ; ext i
        by_cases hi0 : i = i₀
        · subst hi0; rw [hσ0_r, jordanSplitPerm_apply_zero]
        · by_cases hii₂ : i = i₂
          · subst hii₂
            have h2n : σ i₂ = ⟨n - 1, by omega⟩ := by
              rcases hσ_img i₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with
                h2r | h2n
              · exact False.elim (hne (σ.injective (hσ0_r.trans h2r.symm)))
              · exact h2n
            rw [h2n, jordanSplitPerm_apply_succ_r]
          · have hint : i ∉ t := by
              simp only [t, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hi0, hii₂⟩
            have hσi := hsucc i hint
            have hτi := jordanSplitPerm_apply_other n hn r
              (fun h ↦ hi0 (Fin.ext h)) (fun h ↦ hii₂ (Fin.ext h))
            dsimp [τ]
            omega
      · have hE0 : (∏ x ∈ t, E (σ x) x) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_insert_self i₀ _) ?_
          rw [hσ0_n]; exact hEn0
        rw [hE0, zero_mul, smul_zero]
  rw [hsum_single]
  have hJτ : (∏ i ∈ Finset.univ \ t, Matrix.jordanBlock (0 : ℂ) n (τ i) i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hint : i ∉ t := (Finset.mem_sdiff.mp hi).2
    simp only [t, Finset.mem_insert, Finset.mem_singleton, not_or] at hint
    have hτi := jordanSplitPerm_apply_other n hn r
      (fun h ↦ hint.1 (Fin.ext h)) (fun h ↦ hint.2 (Fin.ext h))
    exact Matrix.jordanBlock_apply_superdiag 0 n hτi
  have hEτ : (∏ x ∈ t, E (τ x) x) =
      E ⟨n - 1, by omega⟩ ⟨r.1 + 1, by omega⟩ * E ⟨r.1, by omega⟩ ⟨0, by omega⟩ := by
    rw [Finset.prod_pair hne, jordanSplitPerm_apply_zero, jordanSplitPerm_apply_succ_r, mul_comm]
  rw [hJτ, mul_one, hEτ, Units.smul_def, zsmul_eq_mul, sign_jordanSplitPerm]

/-- Exact `ε^2` coefficient of `det (Matrix.jordanBlock 0 n + ε • E)` for `n ≥ 2` and
`E = J * B - B * J`: equals
`(-1) ^ n * ∑ r : Fin (n - 1), E ⟨n - 1, _⟩ ⟨r.1 + 1, _⟩ * E ⟨r.1, _⟩ ⟨0, _⟩`. -/
theorem det_jordanBlock_add_smul_quad_coeff {n : ℕ} (hn : 2 ≤ n)
    {E : Matrix (Fin n) (Fin n) ℂ}
    (hE : ∃ B : Matrix (Fin n) (Fin n) ℂ,
      E = Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n) :
    (jordanBlockDetPoly n E).coeff 2 =
      (-1 : ℂ) ^ n * ∑ r : Fin (n - 1),
        E ⟨n - 1, by omega⟩ ⟨r.1 + 1, by omega⟩ * E ⟨r.1, by omega⟩ ⟨0, by omega⟩ := by
  have hsubdiag := (exists_jordanBlock_commutator_iff_subdiag_sum_zero n E).mp hE
  have hEn0 : E ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
    have hd := hsubdiag ⟨n - 1, by omega⟩
    rw [subdiag_sum_eq_sum_range, Finset.sum_eq_single 0] at hd
    · rw [dite_eq_left (by dsimp; omega)] at hd
      have hidx : (⟨0 + (⟨n - 1, by omega⟩ : Fin n).1, by dsimp; omega⟩ : Fin n) =
          ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simpa only [hidx] using hd
    · intro k _ hk0
      exact dite_eq_right (by dsimp; omega)
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  rw [jordanBlockDetPoly_def, Matrix.det_apply, Polynomial.finsetSum_coeff]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ • ∏ i : Fin n, ((Matrix.jordanBlock (0 : ℂ) n).map Polynomial.C +
        (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C) (σ i) i).coeff 2 =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, Equiv.Perm.sign σ •
        ((∏ x ∈ t, E (σ x) x) * ∏ i ∈ Finset.univ \ t, Matrix.jordanBlock (0 : ℂ) n (σ i) i) := by
    intro σ
    rw [AddMonoidAlgebra.coeff_smul_apply]
    have hprod : (∏ i : Fin n, ((Matrix.jordanBlock (0 : ℂ) n).map Polynomial.C +
        (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C) (σ i) i) =
        ∏ i : Fin n, (Polynomial.C (Matrix.jordanBlock (0 : ℂ) n (σ i) i) +
          Polynomial.X * Polynomial.C (E (σ i) i)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [hprod, prod_add_X_mul_coeff_two, Finset.smul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin n)).powersetCard 2) (fun t ↦ (⟨0, by omega⟩ : Fin n) ∈ t)]
  have hno0 : (∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
      (fun t ↦ ¬ (⟨0, by omega⟩ : Fin n) ∈ t),
      ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • ((∏ x ∈ t, E (σ x) x) *
          ∏ i ∈ Finset.univ \ t, Matrix.jordanBlock (0 : ℂ) n (σ i) i)) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
    have h0 : (⟨0, by omega⟩ : Fin n) ∉ t := (Finset.mem_filter.mp ht).2
    have h0mem : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ \ t :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩
    have hJ0 : Matrix.jordanBlock (0 : ℂ) n (σ ⟨0, by omega⟩) ⟨0, by omega⟩ = 0 := by
      simp [Matrix.jordanBlock_apply]
    have hprod0 : (∏ i ∈ Finset.univ \ t, Matrix.jordanBlock (0 : ℂ) n (σ i) i) = 0 :=
      Finset.prod_eq_zero h0mem hJ0
    rw [hprod0, mul_zero, smul_zero]
  rw [hno0, add_zero, Finset.mul_sum]
  symm
  refine Finset.sum_bij
    (fun (r : Fin (n - 1)) _ ↦ ({⟨0, by omega⟩, ⟨r.1 + 1, by omega⟩} : Finset (Fin n)))
    ?_ ?_ ?_ ?_
  · intro r _
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨r.1 + 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩,
        Finset.mem_insert_self _ _⟩
  · intro r₁ _ r₂ _ heq
    have hmem : (⟨r₁.1 + 1, by omega⟩ : Fin n) ∈
        ({⟨0, by omega⟩, ⟨r₂.1 + 1, by omega⟩} : Finset (Fin n)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h12
    · exfalso; have hv := congrArg Fin.val h0; dsimp at hv; omega
    · have hv := congrArg Fin.val h12; dsimp at hv; exact Fin.ext (by omega)
  · intro t ht
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ t := (Finset.mem_filter.mp ht).2
    have ht_card : t.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
    have hcard_er : (t.erase ⟨0, by omega⟩).card = 1 := by
      rw [Finset.card_erase_of_mem h0, ht_card]
    obtain ⟨i₂, hi₂_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hi₂_ne0 : i₂ ≠ ⟨0, by omega⟩ :=
      (Finset.mem_erase.mp (hi₂_eq ▸ Finset.mem_singleton_self i₂)).1
    have hi₂_pos : 0 < i₂.1 := Nat.pos_of_ne_zero (fun h ↦ hi₂_ne0 (Fin.ext h))
    refine ⟨⟨i₂.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    have hi₂_val : (⟨i₂.1 - 1 + 1, by omega⟩ : Fin n) = i₂ := Fin.ext (by dsimp; omega)
    rw [hi₂_val, ← hi₂_eq, Finset.insert_erase h0]
  · intro r _
    exact (jordanBlock_pair_sum hn hEn0 r).symm

end JordanBlockCharpoly

end Papers.arxiv_2602_22084
