module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Lyubimtsev, Askar Tuganbaev, "On
   Centrally Essential Subrings of Formal Triangular Matrix Rings", arXiv:2606.04726,
   https://arxiv.org/abs/2606.04726. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04726.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Central Essentiality of the 3-by-3 Matrix Subrings `H_{(s,t)}(R)`

This module formalizes Section 3 (Lemmas 3.1, 3.2, 3.3, 3.4, and Section 3.5) and Theorem 1.7 of
Lyubimtsev and Tuganbaev (`arXiv:2606.04726`), proving that for any associative ring `R` with
nonzero identity and any central elements `s, t ∈ Subring.center R`, the unital matrix subring
`H_{(s,t)}(R) ⊆ M_3(R)` is centrally essential if and only if `R` is centrally essential.

## Main declarations

- `Papers.arxiv_2606_04726.hSubring`: the unital subring `H_{(s,t)}(R)` of
  `Matrix (Fin 3) (Fin 3) R` consisting of matrices with nonzero entries only in positions
  `(0,0)`, `(1,0)`, `(1,1)`, `(1,2)`, `(2,2)` subject to `a = d + s * c` and `d = f + t * e`.
- `Papers.arxiv_2606_04726.mkHMatrix`: constructor for elements of `hSubring R s t` from free
  parameters `(c, e, f)`.
- `Papers.arxiv_2606_04726.mem_center_hSubring_iff`: Lemma 3.1 characterizing the center
  `Subring.center (hSubring R s t)` via centrality of the `(1,0)`, `(1,2)`, and `(2,2)` entries.
- `Papers.arxiv_2606_04726.isCentrallyEssential_of_hSubring`: Lemma 3.2 proving that central
  essentiality of `hSubring R s t` implies central essentiality of `R`.
- `Papers.arxiv_2606_04726.exists_center_mul_mem_center_hSubring_cases`: Lemma 3.3 constructing a
  nonzero central multiple in `hSubring R s t` when `a ≠ 0`, `c = 0`, or `f ≠ 0`.
- `Papers.arxiv_2606_04726.exists_center_mul_mem_center_pair`,
  `Papers.arxiv_2606_04726.exists_center_mul_mem_center_nonZeroDivisors`: Lemma 3.4 finding a
  common central multiplier sending a pair `(a, b) ≠ (0, 0)` (and in particular two
  non-zero-divisors) into `Subring.center R` with at least one nonzero product.
- `Papers.arxiv_2606_04726.isCentrallyEssential_hSubring_iff`: Theorem 1.7 / Section 3.5
  establishing `IsCentrallyEssential (hSubring R s t) ↔ IsCentrallyEssential R`.

## Source correspondence

- `LyubTug26_On_Centrally_Essential_Formal_Triangular_Matrix_Rings.tex` (`arXiv:2606.04726`):
  - Definition of `H_{(s,t)}(R)` (Section 1, p. 3): `hSubring`, `mkHMatrix`.
  - Lemma 3.1 (Section 3, p. 5): `mem_center_hSubring_iff`.
  - Lemma 3.2 (Section 3, p. 5): `isCentrallyEssential_of_hSubring`.
  - Lemma 3.3 (Section 3, pp. 5–6): `exists_center_mul_mem_center_hSubring_cases`.
  - Lemma 3.4 (Section 3, p. 6): `exists_center_mul_mem_center_pair`,
    `exists_center_mul_mem_center_nonZeroDivisors`.
  - Theorem 1.7 & Section 3.5 (Section 1, p. 3; Section 3, p. 6):
    `isCentrallyEssential_hSubring_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_04726

/-! ### 1. The matrix subring `H_{(s,t)}(R)` -/

section HSubringDef

/-- The unital subring `H_{(s,t)}(R)` of `Matrix (Fin 3) (Fin 3) R` consisting of matrices
`[[a, 0, 0], [c, d, e], [0, 0, f]]` satisfying `a = d + s * c` and `d = f + t * e`. -/
@[expose, nolint defsWithUnderscore]
def hSubring (R : Type*) [Ring R] (s t : Subring.center R) :
    Subring (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M : Matrix (Fin 3) (Fin 3) R |
    M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
    M 0 0 = M 1 1 + (s : R) * M 1 0 ∧
    M 1 1 = M 2 2 + (t : R) * M 1 2}
  mul_mem' {M N} hM hN := by
    rcases hM with ⟨hM01, hM02, hM20, hM21, hM00, hM11⟩
    rcases hN with ⟨hN01, hN02, hN20, hN21, hN00, hN11⟩
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, huniv, hM01, hM02, hN01]
    · simp [Matrix.mul_apply, huniv, hM01, hM02, hN02]
    · simp [Matrix.mul_apply, huniv, hM20, hM21, hN20]
    · simp [Matrix.mul_apply, huniv, hM20, hM21, hN21]
    · have h00 : (M * N) 0 0 = M 0 0 * N 0 0 := by
        simp [Matrix.mul_apply, huniv, hM01, hM02]
      have h11 : (M * N) 1 1 = M 1 1 * N 1 1 := by
        simp [Matrix.mul_apply, huniv, hN01, hN21]
      have h10 : (M * N) 1 0 = M 1 0 * N 0 0 + M 1 1 * N 1 0 := by
        simp [Matrix.mul_apply, huniv, hN20]
      rw [h00, h11, h10, hM00, hN00]
      have hs : (s : R) * (M 1 1 * N 1 0) = M 1 1 * ((s : R) * N 1 0) := by
        rw [← mul_assoc (s : R) (M 1 1), (Subring.mem_center_iff.mp s.2 (M 1 1)).symm, mul_assoc]
      simp only [add_mul, mul_add, mul_assoc, hs]
      abel
    · have h11 : (M * N) 1 1 = M 1 1 * N 1 1 := by
        simp [Matrix.mul_apply, huniv, hN01, hN21]
      have h22 : (M * N) 2 2 = M 2 2 * N 2 2 := by
        simp [Matrix.mul_apply, huniv, hM20, hM21]
      have h12 : (M * N) 1 2 = M 1 1 * N 1 2 + M 1 2 * N 2 2 := by
        simp [Matrix.mul_apply, huniv, hN02]
      rw [h11, h22, h12, hM11, hN11]
      have ht1 : (t : R) * (M 2 2 * N 1 2) = M 2 2 * ((t : R) * N 1 2) := by
        rw [← mul_assoc (t : R), (Subring.mem_center_iff.mp t.2 _).symm, mul_assoc]
      have ht2 : (t : R) * ((t : R) * (M 1 2 * N 1 2)) =
          (t : R) * (M 1 2 * ((t : R) * N 1 2)) :=
        congrArg ((t : R) * ·)
          (by rw [← mul_assoc, (Subring.mem_center_iff.mp t.2 (M 1 2)).symm, mul_assoc])
      simp only [add_mul, mul_add, mul_assoc, ht1, ht2]
      abel
  one_mem' := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> simp
  add_mem' {M N} hM hN := by
    rcases hM with ⟨hM01, hM02, hM20, hM21, hM00, hM11⟩
    rcases hN with ⟨hN01, hN02, hN20, hN21, hN00, hN11⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hM01, hN01]
    · simp [hM02, hN02]
    · simp [hM20, hN20]
    · simp [hM21, hN21]
    · simp only [Matrix.add_apply, hM00, hN00, mul_add]
      abel
    · simp only [Matrix.add_apply, hM11, hN11, mul_add]
      abel
  zero_mem' := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> simp
  neg_mem' {M} hM := by
    rcases hM with ⟨hM01, hM02, hM20, hM21, hM00, hM11⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hM01]
    · simp [hM02]
    · simp [hM20]
    · simp [hM21]
    · simp only [Matrix.neg_apply, hM00, mul_neg]
      abel
    · simp only [Matrix.neg_apply, hM11, mul_neg]
      abel

/-- Membership criterion for `hSubring R s t`. -/
@[simp]
theorem mem_hSubring_iff {R : Type*} [Ring R] {s t : Subring.center R}
    {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ hSubring R s t ↔
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
      M 0 0 = M 1 1 + (s : R) * M 1 0 ∧
      M 1 1 = M 2 2 + (t : R) * M 1 2 :=
  Iff.rfl

/-- The `(0, 1)` entry of an element of `hSubring R s t` is zero. -/
@[simp]
theorem hSubring_zero_one {R : Type*} [Ring R] {s t : Subring.center R} (A : hSubring R s t) :
    A.1 0 1 = 0 :=
  A.2.1

/-- The `(0, 2)` entry of an element of `hSubring R s t` is zero. -/
@[simp]
theorem hSubring_zero_two {R : Type*} [Ring R] {s t : Subring.center R} (A : hSubring R s t) :
    A.1 0 2 = 0 :=
  A.2.2.1

/-- The `(2, 0)` entry of an element of `hSubring R s t` is zero. -/
@[simp]
theorem hSubring_two_zero {R : Type*} [Ring R] {s t : Subring.center R} (A : hSubring R s t) :
    A.1 2 0 = 0 :=
  A.2.2.2.1

/-- The `(2, 1)` entry of an element of `hSubring R s t` is zero. -/
@[simp]
theorem hSubring_two_one {R : Type*} [Ring R] {s t : Subring.center R} (A : hSubring R s t) :
    A.1 2 1 = 0 :=
  A.2.2.2.2.1

/-- The `(0, 0)` entry of `A : hSubring R s t` satisfies `A 0 0 = A 1 1 + s * A 1 0`. -/
@[simp]
theorem hSubring_zero_zero {R : Type*} [Ring R] {s t : Subring.center R} (A : hSubring R s t) :
    A.1 0 0 = A.1 1 1 + (s : R) * A.1 1 0 :=
  A.2.2.2.2.2.1

/-- The `(1, 1)` entry of `A : hSubring R s t` satisfies `A 1 1 = A 2 2 + t * A 1 2`. -/
@[simp]
theorem hSubring_one_one {R : Type*} [Ring R] {s t : Subring.center R} (A : hSubring R s t) :
    A.1 1 1 = A.1 2 2 + (t : R) * A.1 1 2 :=
  A.2.2.2.2.2.2

/-- Construct an element of `hSubring R s t` from its free entries `c = A 1 0`, `e = A 1 2`, and
`f = A 2 2`, with `A 1 1 = f + t * e` and `A 0 0 = (f + t * e) + s * c`. -/
@[expose, nolint defsWithUnderscore]
def mkHMatrix (R : Type*) [Ring R] (s t : Subring.center R) (c e f : R) : hSubring R s t :=
  ⟨Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => (f + (t : R) * e) + (s : R) * c
      | 1, 0 => c
      | 1, 1 => f + (t : R) * e
      | 1, 2 => e
      | 2, 2 => f
      | _, _ => 0,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The `(0, 0)` entry of `mkHMatrix R s t c e f`. -/
@[simp]
theorem mkHMatrix_zero_zero {R : Type*} [Ring R] (s t : Subring.center R) (c e f : R) :
    (mkHMatrix R s t c e f).1 0 0 = (f + (t : R) * e) + (s : R) * c :=
  rfl

/-- The `(0, 1)` entry of `mkHMatrix R s t c e f`. -/
@[simp]
theorem mkHMatrix_zero_one {R : Type*} [Ring R] (s t : Subring.center R) (c e f : R) :
    (mkHMatrix R s t c e f).1 0 1 = 0 :=
  rfl

/-- The `(0, 2)` entry of `mkHMatrix R s t c e f`. -/
@[simp]
theorem mkHMatrix_zero_two {R : Type*} [Ring R] (s t : Subring.center R) (c e f : R) :
    (mkHMatrix R s t c e f).1 0 2 = 0 :=
  rfl

/-- The `(1, 0)` entry of `mkHMatrix R s t c e f`. -/
@[simp]
theorem mkHMatrix_one_zero {R : Type*} [Ring R] (s t : Subring.center R) (c e f : R) :
    (mkHMatrix R s t c e f).1 1 0 = c :=
  rfl

/-- The `(1, 1)` entry of `mkHMatrix R s t c e f`. -/
@[simp]
theorem mkHMatrix_one_one {R : Type*} [Ring R] (s t : Subring.center R) (c e f : R) :
    (mkHMatrix R s t c e f).1 1 1 = f + (t : R) * e :=
  rfl

/-- The `(1, 2)` entry of `mkHMatrix R s t c e f`. -/
@[simp]
theorem mkHMatrix_one_two {R : Type*} [Ring R] (s t : Subring.center R) (c e f : R) :
    (mkHMatrix R s t c e f).1 1 2 = e :=
  rfl

/-- The `(2, 0)` entry of `mkHMatrix R s t c e f`. -/
@[simp]
theorem mkHMatrix_two_zero {R : Type*} [Ring R] (s t : Subring.center R) (c e f : R) :
    (mkHMatrix R s t c e f).1 2 0 = 0 :=
  rfl

/-- The `(2, 1)` entry of `mkHMatrix R s t c e f`. -/
@[simp]
theorem mkHMatrix_two_one {R : Type*} [Ring R] (s t : Subring.center R) (c e f : R) :
    (mkHMatrix R s t c e f).1 2 1 = 0 :=
  rfl

/-- The `(2, 2)` entry of `mkHMatrix R s t c e f`. -/
@[simp]
theorem mkHMatrix_two_two {R : Type*} [Ring R] (s t : Subring.center R) (c e f : R) :
    (mkHMatrix R s t c e f).1 2 2 = f :=
  rfl

private theorem hSubring_ext {R : Type*} [Ring R] {s t : Subring.center R}
    {A B : hSubring R s t}
    (h10 : A.1 1 0 = B.1 1 0) (h12 : A.1 1 2 = B.1 1 2) (h22 : A.1 2 2 = B.1 2 2) :
    A = B := by
  have h11 : A.1 1 1 = B.1 1 1 := by
    rw [hSubring_one_one A, hSubring_one_one B, h12, h22]
  have h00 : A.1 0 0 = B.1 0 0 := by
    rw [hSubring_zero_zero A, hSubring_zero_zero B, h10, h11]
  apply Subtype.ext
  ext i j
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact (hSubring_zero_one A).trans (hSubring_zero_one B).symm
  | 0, 2 => exact (hSubring_zero_two A).trans (hSubring_zero_two B).symm
  | 1, 0 => exact h10
  | 1, 1 => exact h11
  | 1, 2 => exact h12
  | 2, 0 => exact (hSubring_two_zero A).trans (hSubring_two_zero B).symm
  | 2, 1 => exact (hSubring_two_one A).trans (hSubring_two_one B).symm
  | 2, 2 => exact h22

private theorem mul_hSubring_one_zero {R : Type*} [Ring R] {s t : Subring.center R}
    (A B : hSubring R s t) :
    (A * B).1 1 0 = A.1 1 0 * B.1 0 0 + A.1 1 1 * B.1 1 0 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := rfl
  change (A.1 * B.1) 1 0 = _
  simp [Matrix.mul_apply, huniv]

private theorem mul_hSubring_one_two {R : Type*} [Ring R] {s t : Subring.center R}
    (A B : hSubring R s t) :
    (A * B).1 1 2 = A.1 1 1 * B.1 1 2 + A.1 1 2 * B.1 2 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := rfl
  change (A.1 * B.1) 1 2 = _
  simp [Matrix.mul_apply, huniv]

private theorem mul_hSubring_two_two {R : Type*} [Ring R] {s t : Subring.center R}
    (A B : hSubring R s t) :
    (A * B).1 2 2 = A.1 2 2 * B.1 2 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := rfl
  change (A.1 * B.1) 2 2 = _
  simp [Matrix.mul_apply, huniv]

end HSubringDef

/-! ### 2. Lemma 3.1: Center of `H_{(s,t)}(R)` -/

section Lemma31

/-- **Lemma 3.1** (`arXiv:2606.04726`, Section 3): an element `A` of `H_{(s,t)}(R)` lies in the
center `Subring.center (hSubring R s t)` if and only if its entries `A 1 0`, `A 1 2`, and `A 2 2`
all lie in `Subring.center R`. -/
theorem mem_center_hSubring_iff {R : Type*} [Ring R] {s t : Subring.center R}
    {A : hSubring R s t} :
    A ∈ Subring.center (hSubring R s t) ↔
      A.1 1 0 ∈ Subring.center R ∧ A.1 1 2 ∈ Subring.center R ∧ A.1 2 2 ∈ Subring.center R := by
  constructor
  · intro hA
    have hcomm : ∀ r : R, mkHMatrix R s t 0 0 r * A = A * mkHMatrix R s t 0 0 r := fun r ↦
      Subring.mem_center_iff.mp hA (mkHMatrix R s t 0 0 r)
    refine ⟨Subring.mem_center_iff.mpr fun r ↦ ?_,
      Subring.mem_center_iff.mpr fun r ↦ ?_,
      Subring.mem_center_iff.mpr fun r ↦ ?_⟩
    · have h10 := congrArg (fun M : hSubring R s t ↦ M.1 1 0) (hcomm r)
      simpa [mul_hSubring_one_zero] using h10
    · have h12 := congrArg (fun M : hSubring R s t ↦ M.1 1 2) (hcomm r)
      simpa [mul_hSubring_one_two] using h12
    · have h22 := congrArg (fun M : hSubring R s t ↦ M.1 2 2) (hcomm r)
      simpa [mul_hSubring_two_two] using h22
  · rintro ⟨hc, he, hf⟩
    have hd : A.1 1 1 ∈ Subring.center R := by
      rw [hSubring_one_one A]
      exact Subring.add_mem _ hf (Subring.mul_mem _ t.2 he)
    have ha : A.1 0 0 ∈ Subring.center R := by
      rw [hSubring_zero_zero A]
      exact Subring.add_mem _ hd (Subring.mul_mem _ s.2 hc)
    rw [Subring.mem_center_iff]
    intro B
    apply hSubring_ext
    · rw [mul_hSubring_one_zero, mul_hSubring_one_zero,
        Subring.mem_center_iff.mp ha (B.1 1 0), Subring.mem_center_iff.mp hc (B.1 1 1),
        hSubring_zero_zero A, hSubring_zero_zero B]
      simp only [add_mul, mul_add, ← mul_assoc (A.1 1 0) (s : R),
        (Subring.mem_center_iff.mp s.2 (A.1 1 0)).symm]
      abel
    · rw [mul_hSubring_one_two, mul_hSubring_one_two,
        Subring.mem_center_iff.mp he (B.1 1 1), Subring.mem_center_iff.mp hf (B.1 1 2),
        hSubring_one_one A, hSubring_one_one B]
      simp only [add_mul, mul_add, ← mul_assoc (A.1 1 2) (t : R),
        (Subring.mem_center_iff.mp t.2 (A.1 1 2)).symm]
      abel
    · rw [mul_hSubring_two_two, mul_hSubring_two_two]
      exact Subring.mem_center_iff.mp hf (B.1 2 2)

end Lemma31

/-! ### 3. Lemma 3.2: Necessity of `IsCentrallyEssential R` -/

section Lemma32

/-- **Lemma 3.2** (`arXiv:2606.04726`, Section 3): if `H_{(s,t)}(R)` is centrally essential, then
`R` is centrally essential. -/
theorem isCentrallyEssential_of_hSubring {R : Type*} [Ring R] {s t : Subring.center R}
    (hH : IsCentrallyEssential (hSubring R s t)) :
    IsCentrallyEssential R := by
  have hR : Nontrivial R := by
    obtain ⟨X, Y, hXY⟩ := hH.nontrivial.exists_pair_ne
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hXY
      (hSubring_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  refine ⟨hR, fun r hr ↦ ?_⟩
  let A : hSubring R s t := mkHMatrix R s t 0 0 r
  have hA0 : A ≠ 0 := fun h0 ↦
    hr (by simpa [A] using congrArg (fun M : hSubring R s t ↦ M.1 2 2) h0)
  obtain ⟨B, hBZ, _, hABZ, hAB0⟩ := hH.exists_center_mul_mem_center hA0
  obtain ⟨hBc, hBe, hBf⟩ := mem_center_hSubring_iff.mp hBZ
  obtain ⟨hABc, hABe, hABf⟩ := mem_center_hSubring_iff.mp hABZ
  have h10 : (A * B).1 1 0 = r * B.1 1 0 := by
    simp [A, mul_hSubring_one_zero]
  have h12 : (A * B).1 1 2 = r * B.1 1 2 := by
    simp [A, mul_hSubring_one_two]
  have h22 : (A * B).1 2 2 = r * B.1 2 2 := by
    simp [A, mul_hSubring_two_two]
  rw [h10] at hABc
  rw [h12] at hABe
  rw [h22] at hABf
  by_cases hrc : r * B.1 1 0 ≠ 0
  · exact ⟨B.1 1 0, hBc, r * B.1 1 0, hABc, fun h0 ↦ hrc (by simp [h0]), hrc, rfl⟩
  by_cases hre : r * B.1 1 2 ≠ 0
  · exact ⟨B.1 1 2, hBe, r * B.1 1 2, hABe, fun h0 ↦ hre (by simp [h0]), hre, rfl⟩
  by_cases hrf : r * B.1 2 2 ≠ 0
  · exact ⟨B.1 2 2, hBf, r * B.1 2 2, hABf, fun h0 ↦ hrf (by simp [h0]), hrf, rfl⟩
  push Not at hrc hre hrf
  exfalso
  apply hAB0
  apply hSubring_ext
  · rw [h10, hrc]; rfl
  · rw [h12, hre]; rfl
  · rw [h22, hrf]; rfl

end Lemma32

/-! ### 4. Lemma 3.3: Nonzero central multiples in the three main cases -/

section Lemma33

private theorem exists_center_mul_of_zero_zero_ne_zero {R : Type*} [Ring R]
    {s t : Subring.center R} (hR : IsCentrallyEssential R) (A : hSubring R s t)
    (ha : A.1 0 0 ≠ 0) :
    ∃ B ∈ Subring.center (hSubring R s t),
      A * B ≠ 0 ∧ A * B ∈ Subring.center (hSubring R s t) := by
  obtain ⟨c', hc', _, hac', hac'0⟩ := hR.exists_center_mul_mem_center ha
  let B : hSubring R s t := mkHMatrix R s t c' 0 0
  have hBZ : B ∈ Subring.center (hSubring R s t) :=
    mem_center_hSubring_iff.mpr ⟨hc', Subring.zero_mem _, Subring.zero_mem _⟩
  have h10 : (A * B).1 1 0 = A.1 0 0 * c' := by
    rw [mul_hSubring_one_zero]
    simp only [B, mkHMatrix_one_zero, mkHMatrix_one_one, zero_add,
      mul_zero, add_zero, hSubring_zero_zero]
    rw [← mul_assoc, (Subring.mem_center_iff.mp s.2 (A.1 1 0)).symm, add_mul, mul_assoc]
    abel
  have h12 : (A * B).1 1 2 = 0 := by
    simp [B, mul_hSubring_one_two]
  have h22 : (A * B).1 2 2 = 0 := by
    simp [B, mul_hSubring_two_two]
  refine ⟨B, hBZ, fun h0 ↦ hac'0 ?_, mem_center_hSubring_iff.mpr ?_⟩
  · have := congrArg (fun M : hSubring R s t ↦ M.1 1 0) h0
    simpa [h10] using this
  · rw [h10, h12, h22]
    exact ⟨hac', Subring.zero_mem _, Subring.zero_mem _⟩

/-- **Lemma 3.3** (`arXiv:2606.04726`, Section 3): if `R` is centrally essential and
`A ≠ 0` in `H_{(s,t)}(R)` satisfies `A 0 0 ≠ 0`, `A 1 0 = 0`, or `A 2 2 ≠ 0`, then there exists
`B ∈ Subring.center (hSubring R s t)` such that `A * B ≠ 0` and
`A * B ∈ Subring.center (hSubring R s t)`. -/
theorem exists_center_mul_mem_center_hSubring_cases {R : Type*} [Ring R] {s t : Subring.center R}
    (hR : IsCentrallyEssential R) (A : hSubring R s t) (hA : A ≠ 0)
    (hcase : A.1 0 0 ≠ 0 ∨ A.1 1 0 = 0 ∨ A.1 2 2 ≠ 0) :
    ∃ B ∈ Subring.center (hSubring R s t), A * B ≠ 0 ∧ A * B ∈ Subring.center (hSubring R s t) := by
  by_cases ha : A.1 0 0 ≠ 0
  · exact exists_center_mul_of_zero_zero_ne_zero hR A ha
  push Not at ha
  rcases hcase with ha' | hc | hf
  · exact absurd ha ha'
  · have hd : A.1 1 1 = 0 := by
      have h00 := hSubring_zero_zero A
      rw [ha, hc, mul_zero, add_zero] at h00
      exact h00.symm
    have hfe : A.1 2 2 = -((t : R) * A.1 1 2) := by
      have h11 := hSubring_one_one A
      rw [hd] at h11
      exact eq_neg_of_add_eq_zero_left h11.symm
    have he : A.1 1 2 ≠ 0 := by
      intro he0
      apply hA
      apply hSubring_ext hc he0
      rw [hfe, he0, mul_zero, neg_zero]
      rfl
    obtain ⟨f', hf', _, hef', hef'0⟩ := hR.exists_center_mul_mem_center he
    let B : hSubring R s t := mkHMatrix R s t 0 0 f'
    have hBZ : B ∈ Subring.center (hSubring R s t) :=
      mem_center_hSubring_iff.mpr ⟨Subring.zero_mem _, Subring.zero_mem _, hf'⟩
    have h10 : (A * B).1 1 0 = 0 := by
      simp [B, mul_hSubring_one_zero, hc]
    have h12 : (A * B).1 1 2 = A.1 1 2 * f' := by
      simp [B, mul_hSubring_one_two]
    have h22 : (A * B).1 2 2 = -((t : R) * (A.1 1 2 * f')) := by
      rw [mul_hSubring_two_two]
      simp only [B, mkHMatrix_two_two, hfe, neg_mul, mul_assoc]
    refine ⟨B, hBZ, fun h0 ↦ hef'0 ?_, mem_center_hSubring_iff.mpr ?_⟩
    · have := congrArg (fun M : hSubring R s t ↦ M.1 1 2) h0
      simpa [h12] using this
    · rw [h10, h12, h22]
      exact ⟨Subring.zero_mem _, hef',
        Subring.neg_mem _ (Subring.mul_mem _ t.2 hef')⟩
  · have hd : A.1 1 1 = -((s : R) * A.1 1 0) := by
      have h00 := hSubring_zero_zero A
      rw [ha] at h00
      exact eq_neg_of_add_eq_zero_left h00.symm
    have hfe : A.1 2 2 + (t : R) * A.1 1 2 = -((s : R) * A.1 1 0) := by
      rw [← hSubring_one_one A, hd]
    obtain ⟨e', he', _, hfe', hfe'0⟩ := hR.exists_center_mul_mem_center hf
    let B : hSubring R s t := mkHMatrix R s t 0 e' (-((t : R) * e'))
    have hBZ : B ∈ Subring.center (hSubring R s t) :=
      mem_center_hSubring_iff.mpr ⟨Subring.zero_mem _, he',
        Subring.neg_mem _ (Subring.mul_mem _ t.2 he')⟩
    have h10 : (A * B).1 1 0 = 0 := by
      rw [mul_hSubring_one_zero]
      simp [B]
    have h12 : (A * B).1 1 2 = A.1 2 2 * e' := by
      rw [mul_hSubring_one_two]
      simp only [B, mkHMatrix_one_two, mkHMatrix_two_two, hd, neg_mul, mul_neg]
      have ht : A.1 1 2 * ((t : R) * e') = ((t : R) * A.1 1 2) * e' := by
        rw [← mul_assoc, (Subring.mem_center_iff.mp t.2 (A.1 1 2)).symm]
      rw [ht, ← neg_add, ← add_mul]
      have hneg : -((s : R) * A.1 1 0 + (t : R) * A.1 1 2) = A.1 2 2 := by
        apply neg_eq_iff_add_eq_zero.mpr
        rw [add_assoc, add_comm ((t : R) * A.1 1 2), hfe, add_neg_cancel]
      rw [← neg_mul, hneg]
    have h22 : (A * B).1 2 2 = -((t : R) * (A.1 2 2 * e')) := by
      rw [mul_hSubring_two_two]
      simp only [B, mkHMatrix_two_two, mul_neg]
      rw [← mul_assoc, Subring.mem_center_iff.mp t.2 (A.1 2 2), mul_assoc]
    refine ⟨B, hBZ, fun h0 ↦ hfe'0 ?_, mem_center_hSubring_iff.mpr ?_⟩
    · have := congrArg (fun M : hSubring R s t ↦ M.1 1 2) h0
      simpa [h12] using this
    · rw [h10, h12, h22]
      exact ⟨Subring.zero_mem _, hfe',
        Subring.neg_mem _ (Subring.mul_mem _ t.2 hfe')⟩

end Lemma33

/-! ### 5. Lemma 3.4: Simultaneous central multipliers for pairs -/

section Lemma34

/-- **Lemma 3.4** (`arXiv:2606.04726`, Section 3): in a centrally essential ring `R`, for any
`a, b : R` not both zero, there exists `z ∈ Subring.center R` such that `a * z ∈ Subring.center R`,
`b * z ∈ Subring.center R`, and `a * z ≠ 0 ∨ b * z ≠ 0`. -/
theorem exists_center_mul_mem_center_pair {R : Type*} [Ring R]
    (hR : IsCentrallyEssential R) {a b : R} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ z ∈ Subring.center R, a * z ∈ Subring.center R ∧ b * z ∈ Subring.center R ∧
      (a * z ≠ 0 ∨ b * z ≠ 0) := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr rfl)
    obtain ⟨z, hz, _, hbz, hbz0⟩ := hR.exists_center_mul_mem_center hb
    exact ⟨z, hz, by simp, hbz, Or.inr hbz0⟩
  by_cases hb : b = 0
  · subst hb
    obtain ⟨z, hz, _, haz, haz0⟩ := hR.exists_center_mul_mem_center ha
    exact ⟨z, hz, haz, by simp, Or.inl haz0⟩
  obtain ⟨z, hz, _, haz, haz0⟩ := hR.exists_center_mul_mem_center ha
  by_cases hdiff : a * z - b = 0
  · have hbeq : b = a * z := (sub_eq_zero.mp hdiff).symm
    refine ⟨z, hz, haz, ?_, Or.inl haz0⟩
    rw [hbeq]
    exact Subring.mul_mem _ haz hz
  obtain ⟨z', hz', _, hdiffz', hdiffz'0⟩ := hR.exists_center_mul_mem_center hdiff
  have hbz' : b * z' ∈ Subring.center R := by
    have hrew : b * z' = (a * z) * z' - (a * z - b) * z' := by
      rw [sub_mul, sub_sub_cancel]
    rw [hrew]
    exact Subring.sub_mem _ (Subring.mul_mem _ haz hz') hdiffz'
  by_cases hazz' : (a * z) * z' ≠ 0
  · refine ⟨z * z', Subring.mul_mem _ hz hz', ?_, ?_, Or.inl ?_⟩
    · rw [← mul_assoc]
      exact Subring.mul_mem _ haz hz'
    · have hcomm : z * z' = z' * z := Subring.mem_center_iff.mp hz' z
      rw [hcomm, ← mul_assoc]
      exact Subring.mul_mem _ hbz' hz
    · rwa [← mul_assoc]
  push Not at hazz'
  have hbz'0 : b * z' ≠ 0 := by
    intro h0
    apply hdiffz'0
    rw [sub_mul, hazz', h0, sub_zero]
  by_cases haz' : a * z' = 0
  · refine ⟨z', hz', ?_, hbz', Or.inr hbz'0⟩
    rw [haz']
    exact Subring.zero_mem _
  obtain ⟨z'', hz'', _, haz'z'', haz'z''0⟩ := hR.exists_center_mul_mem_center haz'
  refine ⟨z' * z'', Subring.mul_mem _ hz' hz'', ?_, ?_, Or.inl ?_⟩
  · rw [← mul_assoc]
    exact haz'z''
  · rw [← mul_assoc]
    exact Subring.mul_mem _ hbz' hz''
  · rwa [← mul_assoc]

/-- **Lemma 3.4 (non-zero-divisors)** (`arXiv:2606.04726`, Section 3): in a centrally essential
ring `R`, for any non-zero-divisors `a, b ∈ nonZeroDivisors R`, there exists `z ∈ Subring.center R`
such that `a * z ∈ Subring.center R`, `b * z ∈ Subring.center R`, `a * z ≠ 0`, and `b * z ≠ 0`. -/
theorem exists_center_mul_mem_center_nonZeroDivisors {R : Type*} [Ring R]
    (hR : IsCentrallyEssential R) {a b : R}
    (ha : a ∈ nonZeroDivisors R) (hb : b ∈ nonZeroDivisors R) :
    ∃ z ∈ Subring.center R, a * z ∈ Subring.center R ∧ b * z ∈ Subring.center R ∧
      a * z ≠ 0 ∧ b * z ≠ 0 := by
  have : Nontrivial R := hR.nontrivial
  have ha0 : a ≠ 0 := fun h0 ↦ one_ne_zero (ha.1 1 (by simp [h0]))
  obtain ⟨z, hz, haz, hbz, hne⟩ := exists_center_mul_mem_center_pair hR (Or.inl ha0)
  have hz0 : z ≠ 0 := by
    intro h0
    rcases hne with h1 | h2
    · exact h1 (by simp [h0])
    · exact h2 (by simp [h0])
  exact ⟨z, hz, haz, hbz, fun h0 ↦ hz0 (ha.1 z h0), fun h0 ↦ hz0 (hb.1 z h0)⟩

end Lemma34

/-! ### 6. Theorem 1.7 / Section 3.5: Central essentiality of `H_{(s,t)}(R)` -/

section Theorem17

/-- **Theorem 1.7 / Section 3.5** (`arXiv:2606.04726`, Section 1 & Section 3): for any ring `R`
and any central elements `s, t ∈ Subring.center R`, the matrix subring `H_{(s,t)}(R)` is centrally
essential if and only if `R` is centrally essential. -/
theorem isCentrallyEssential_hSubring_iff {R : Type*} [Ring R] (s t : Subring.center R) :
    IsCentrallyEssential (hSubring R s t) ↔ IsCentrallyEssential R := by
  refine ⟨isCentrallyEssential_of_hSubring, fun hR ↦ ?_⟩
  have : Nontrivial R := hR.nontrivial
  have hH_nontrivial : Nontrivial (hSubring R s t) := by
    have h1_ne_zero : (1 : hSubring R s t) ≠ 0 := fun h0 ↦
      one_ne_zero (congrArg (fun M : hSubring R s t ↦ M.1 0 0) h0)
    exact ⟨⟨1, 0, h1_ne_zero⟩⟩
  refine ⟨hH_nontrivial, fun A hA ↦ ?_⟩
  suffices h : ∃ B ∈ Subring.center (hSubring R s t),
      A * B ≠ 0 ∧ A * B ∈ Subring.center (hSubring R s t) by
    obtain ⟨B, hBZ, hAB0, hABZ⟩ := h
    exact ⟨B, hBZ, A * B, hABZ, fun h0 ↦ hAB0 (by simp [h0]), hAB0, rfl⟩
  by_cases hcase : A.1 0 0 ≠ 0 ∨ A.1 1 0 = 0 ∨ A.1 2 2 ≠ 0
  · exact exists_center_mul_mem_center_hSubring_cases hR A hA hcase
  push Not at hcase
  rcases hcase with ⟨ha0, hc0, hf0⟩
  have hd : A.1 1 1 = -((s : R) * A.1 1 0) := by
    have h00 := hSubring_zero_zero A
    rw [ha0] at h00
    exact eq_neg_of_add_eq_zero_left h00.symm
  by_cases hst : (s : R) * A.1 1 0 ≠ 0 ∨ (t : R) * A.1 1 0 ≠ 0
  · obtain ⟨e', he', hsce', htce', hne⟩ := exists_center_mul_mem_center_pair hR hst
    let B : hSubring R s t := mkHMatrix R s t 0 e' 0
    have hBZ : B ∈ Subring.center (hSubring R s t) :=
      mem_center_hSubring_iff.mpr ⟨Subring.zero_mem _, he', Subring.zero_mem _⟩
    have h10 : (A * B).1 1 0 = ((t : R) * A.1 1 0) * e' := by
      rw [mul_hSubring_one_zero]
      simp only [B, mkHMatrix_zero_zero, mkHMatrix_one_zero, zero_add, mul_zero, add_zero]
      rw [← mul_assoc, (Subring.mem_center_iff.mp t.2 (A.1 1 0)).symm]
    have h12 : (A * B).1 1 2 = -(((s : R) * A.1 1 0) * e') := by
      rw [mul_hSubring_one_two]
      simp [B, hd]
    have h22 : (A * B).1 2 2 = 0 := by
      simp [B, mul_hSubring_two_two, hf0]
    refine ⟨B, hBZ, fun h0 ↦ ?_, mem_center_hSubring_iff.mpr ?_⟩
    · rcases hne with hsc_ne | htc_ne
      · have h12_0 := congrArg (fun M : hSubring R s t ↦ M.1 1 2) h0
        rw [h12] at h12_0
        exact hsc_ne (neg_eq_zero.mp h12_0)
      · have h10_0 := congrArg (fun M : hSubring R s t ↦ M.1 1 0) h0
        rw [h10] at h10_0
        exact htc_ne h10_0
    · rw [h10, h12, h22]
      exact ⟨htce', Subring.neg_mem _ hsce', Subring.zero_mem _⟩
  · push Not at hst
    rcases hst with ⟨hsc, htc⟩
    have hd0 : A.1 1 1 = 0 := by
      rw [hd, hsc, neg_zero]
    obtain ⟨f', hf', hcf', hef', hne⟩ := exists_center_mul_mem_center_pair hR (Or.inl hc0)
    let B : hSubring R s t := mkHMatrix R s t 0 0 f'
    have hBZ : B ∈ Subring.center (hSubring R s t) :=
      mem_center_hSubring_iff.mpr ⟨Subring.zero_mem _, Subring.zero_mem _, hf'⟩
    have h10 : (A * B).1 1 0 = A.1 1 0 * f' := by
      simp [B, mul_hSubring_one_zero, hd0]
    have h12 : (A * B).1 1 2 = A.1 1 2 * f' := by
      simp [B, mul_hSubring_one_two, hd0]
    have h22 : (A * B).1 2 2 = 0 := by
      simp [B, mul_hSubring_two_two, hf0]
    refine ⟨B, hBZ, fun h0 ↦ ?_, mem_center_hSubring_iff.mpr ?_⟩
    · rcases hne with hcf_ne | hef_ne
      · have h10_0 := congrArg (fun M : hSubring R s t ↦ M.1 1 0) h0
        rw [h10] at h10_0
        exact hcf_ne h10_0
      · have h12_0 := congrArg (fun M : hSubring R s t ↦ M.1 1 2) h0
        rw [h12] at h12_0
        exact hef_ne h12_0
    · rw [h10, h12, h22]
      exact ⟨hcf', hef', Subring.zero_mem _⟩

end Theorem17

end Papers.arxiv_2606_04726
