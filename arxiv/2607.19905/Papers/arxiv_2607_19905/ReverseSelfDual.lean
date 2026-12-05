module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongchang Li, Zhihao Zhu, Weijun Fang, Jun
   Zhang, Sihuang Hu, "Duality and Reverse Self-Dual Constructions for Hyperderivative
   Reed-Solomon Codes", arXiv:2607.19905 (v1), https://arxiv.org/abs/2607.19905. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19905/README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2607_19905.HRSDuality

import Mathlib.FieldTheory.Finite.Basic

/-!
# Reverse Self-Dual HRS Codes in Multiplicity Two

This module formalizes the reverse bilinear form `[A, B]_rev = ⟨A, Rev(B)⟩`, the reverse dual
`C^{⊥_rev} = Rev(C^⊥)`, reverse self-orthogonality and reverse self-duality for linear matrix
codes, and the complete Section IV.A theory for multiplicity `s = 2`:

* **Theorem 10** (`isReverseSelfDual_hrsCode_two_iff`): moment characterization
  `(m + 1) ∑_{j = 1}^r λ_j α_j^m = 0` (`0 ≤ m ≤ 2r - 3`) for reverse self-duality of
  `HRS_r(A, V, 2, r)`.
* **Lemma 11** (`lagrangeWeightedMoment_eq_zero_of_lt`, `lagrangeWeightedMoment_sub_one`,
  `lagrangeWeightedMoment_recurrence`): Lagrange-interpolation weighted power-sum moments `S_m`
  and linear recurrence.
* **Theorem 12 & Example 4** (`isReverseSelfDual_hrsCode_additiveCoset`,
  `example4_additiveCoset_gf16`): additive subfield-coset construction and explicit `𝔽_{16}`
  verification.
* **Theorem 13 & Example 5** (`isReverseSelfDual_hrsCode_multCoset`,
  `example5_multCoset_gf4`): multiplicative subgroup-coset construction (`p ∣ r - 1`) and explicit
  `𝔽_4` verification.
* **Theorem 14 & Example 6** (`isReverseSelfDual_hrsCode_multCosetWithZero`,
  `example6_multCosetWithZero_gf4`): multiplicative subgroup with zero (`p ∣ r`) and explicit
  `𝔽_4` verification.

## Source correspondence

* `Duality_of_HRS_Codes.tex` (`arXiv:2607.19905v1`):
  Section IV, Section IV.A, Theorem 10,
  Lemma 11, Theorem 12, Example 4,
  Theorem 13, Example 5, Theorem 14,
  and Example 6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19905

open Polynomial
open scoped BigOperators Matrix

section ReverseDualDefinitions

variable {F : Type*} [Field F]

/-! ### Reverse bilinear form, reverse dual, and reverse self-duality -/

/-- The reverse bilinear form `[A, B]_rev = ⟨A, Rev(B)⟩ = ∑_{i, j} A_{i, j} B_{s - 1 - i, j}`
on `s × r` matrices. -/
def reverseBilinearForm {s r : ℕ} (A B : Matrix (Fin s) (Fin r) F) : F :=
  matrixInnerProduct A (rowRev B)

/-- Defining formula `[A, B]_rev = ⟨A, Rev(B)⟩`. -/
theorem reverseBilinearForm_def {s r : ℕ} (A B : Matrix (Fin s) (Fin r) F) :
    reverseBilinearForm A B = matrixInnerProduct A (rowRev B) := (rfl)

/-- Explicit double-sum formula for `reverseBilinearForm`. -/
theorem reverseBilinearForm_eq_sum {s r : ℕ} (A B : Matrix (Fin s) (Fin r) F) :
    reverseBilinearForm A B = ∑ i : Fin s, ∑ j : Fin r, A i j * B (Fin.rev i) j := by
  simp only [reverseBilinearForm_def, matrixInnerProduct_def, rowRev_apply]

/-- Symmetry of `reverseBilinearForm`: `[A, B]_rev = [B, A]_rev`. -/
theorem reverseBilinearForm_comm {s r : ℕ} (A B : Matrix (Fin s) (Fin r) F) :
    reverseBilinearForm A B = reverseBilinearForm B A := by
  simp only [reverseBilinearForm_eq_sum]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, mul_comm]

/-- Left additivity of `reverseBilinearForm`. -/
theorem reverseBilinearForm_add_left {s r : ℕ} (A₁ A₂ B : Matrix (Fin s) (Fin r) F) :
    reverseBilinearForm (A₁ + A₂) B = reverseBilinearForm A₁ B + reverseBilinearForm A₂ B := by
  rw [reverseBilinearForm_def, matrixInnerProduct_add_left, reverseBilinearForm_def,
    reverseBilinearForm_def]

/-- Left scalar linearity of `reverseBilinearForm`. -/
theorem reverseBilinearForm_smul_left {s r : ℕ} (c : F) (A B : Matrix (Fin s) (Fin r) F) :
    reverseBilinearForm (c • A) B = c * reverseBilinearForm A B := by
  rw [reverseBilinearForm_def, matrixInnerProduct_smul_left, reverseBilinearForm_def]

/-- The reverse dual `C^{⊥_rev} = { B : ∀ A ∈ C, [A, B]_rev = 0 }` of a linear matrix code `C`. -/
def matrixReverseDual {s r : ℕ} (C : Submodule F (Matrix (Fin s) (Fin r) F)) :
    Submodule F (Matrix (Fin s) (Fin r) F) where
  carrier := { B | ∀ A ∈ C, reverseBilinearForm A B = 0 }
  zero_mem' A _ := by simp [reverseBilinearForm_eq_sum]
  add_mem' {B₁ B₂} h₁ h₂ A hA := by
    rw [reverseBilinearForm_comm, reverseBilinearForm_add_left, reverseBilinearForm_comm B₁,
      reverseBilinearForm_comm B₂, h₁ A hA, h₂ A hA, add_zero]
  smul_mem' c {B} hB A hA := by
    rw [reverseBilinearForm_comm, reverseBilinearForm_smul_left, reverseBilinearForm_comm B,
      hB A hA, mul_zero]

/-- Membership characterization for `matrixReverseDual`. -/
@[simp, grind =]
theorem mem_matrixReverseDual {s r : ℕ} {C : Submodule F (Matrix (Fin s) (Fin r) F)}
    {B : Matrix (Fin s) (Fin r) F} :
    B ∈ matrixReverseDual C ↔ ∀ A ∈ C, reverseBilinearForm A B = 0 := Iff.rfl

/-- Characterization `C^{⊥_rev} = Rev(C^⊥)`. -/
theorem matrixReverseDual_eq_map_matrixEuclideanDual {s r : ℕ}
    (C : Submodule F (Matrix (Fin s) (Fin r) F)) :
    matrixReverseDual C =
      (matrixEuclideanDual C).map (rowRevLinearEquiv s r).toLinearMap := by
  ext B
  simp only [mem_matrixReverseDual, Submodule.mem_map, mem_matrixEuclideanDual,
    LinearEquiv.coe_coe, rowRevLinearEquiv_apply, reverseBilinearForm_def]
  constructor
  · intro hB
    refine ⟨rowRev B, fun A hA ↦ ?_, rowRev_rowRev B⟩
    exact hB A hA
  · rintro ⟨D, hD, rfl⟩ A hA
    rw [rowRev_rowRev]
    exact hD A hA

/-- Dimension identity `dim C + dim C^{⊥_rev} = r * s`. -/
theorem finrank_add_finrank_matrixReverseDual {s r : ℕ}
    (C : Submodule F (Matrix (Fin s) (Fin r) F)) :
    Module.finrank F C + Module.finrank F (matrixReverseDual C) = r * s := by
  rw [matrixReverseDual_eq_map_matrixEuclideanDual,
    LinearEquiv.finrank_map_eq (rowRevLinearEquiv s r) (matrixEuclideanDual C),
    finrank_add_finrank_matrixEuclideanDual]

/-- A linear matrix code `C` is **reverse self-orthogonal** if `C ≤ C^{⊥_rev}`. -/
def IsReverseSelfOrthogonal {s r : ℕ} (C : Submodule F (Matrix (Fin s) (Fin r) F)) : Prop :=
  C ≤ matrixReverseDual C

/-- Defining characterization of `IsReverseSelfOrthogonal`. -/
theorem isReverseSelfOrthogonal_def {s r : ℕ} (C : Submodule F (Matrix (Fin s) (Fin r) F)) :
    IsReverseSelfOrthogonal C ↔ C ≤ matrixReverseDual C :=
  Iff.rfl

/-- A linear matrix code `C` is **reverse self-dual** if `C = C^{⊥_rev}`. -/
def IsReverseSelfDual {s r : ℕ} (C : Submodule F (Matrix (Fin s) (Fin r) F)) : Prop :=
  C = matrixReverseDual C

/-- Defining characterization of `IsReverseSelfDual`. -/
theorem isReverseSelfDual_def {s r : ℕ} (C : Submodule F (Matrix (Fin s) (Fin r) F)) :
    IsReverseSelfDual C ↔ C = matrixReverseDual C :=
  Iff.rfl

/-- Equivalently, `C` is reverse self-dual if and only if `C^⊥ = Rev(C)`. -/
theorem isReverseSelfDual_iff_matrixEuclideanDual_eq_map {s r : ℕ}
    (C : Submodule F (Matrix (Fin s) (Fin r) F)) :
    IsReverseSelfDual C ↔
      matrixEuclideanDual C = C.map (rowRevLinearEquiv s r).toLinearMap := by
  rw [isReverseSelfDual_def, matrixReverseDual_eq_map_matrixEuclideanDual]
  have hinv : ∀ S : Submodule F (Matrix (Fin s) (Fin r) F),
      (S.map (rowRevLinearEquiv s r).toLinearMap).map (rowRevLinearEquiv s r).toLinearMap = S := by
    intro S; ext D
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, rowRevLinearEquiv_apply]
    refine ⟨?_, fun hD ↦ ⟨rowRev D, ⟨D, hD, rfl⟩, rowRev_rowRev D⟩⟩
    rintro ⟨_, ⟨E, hE, rfl⟩, rfl⟩; simpa [rowRev_rowRev] using hE
  constructor
  · intro h; rw [← hinv (matrixEuclideanDual C), ← h]
  · intro h; rw [h, hinv C]

/-- A reverse self-orthogonal code `C` with `2 * dim C = r * s` is reverse self-dual. -/
theorem isReverseSelfDual_iff_isReverseSelfOrthogonal_of_two_mul_finrank {s r : ℕ}
    (C : Submodule F (Matrix (Fin s) (Fin r) F)) (hdim : 2 * Module.finrank F C = r * s) :
    IsReverseSelfDual C ↔ IsReverseSelfOrthogonal C := by
  constructor
  · intro h; exact le_of_eq h
  · intro hle
    have hsum := finrank_add_finrank_matrixReverseDual C
    have heq_dim : Module.finrank F C = Module.finrank F (matrixReverseDual C) := by omega
    exact Submodule.eq_of_le_of_finrank_eq hle heq_dim

/-- Parameter necessity for reverse self-dual HRS codes: `r * s` is even and `k = r * s / 2`. -/
theorem isReverseSelfDual_hrsCode_params {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) {k : ℕ} (hk : k ≤ r * s)
    (hrev : IsReverseSelfDual (hrsCode α V k)) :
    Even (r * s) ∧ k = r * s / 2 := by
  have hsum := finrank_add_finrank_matrixReverseDual (hrsCode α V k)
  rw [isReverseSelfDual_def] at hrev
  rw [← hrev, finrank_hrsCode hα V hk] at hsum
  refine ⟨⟨k, by omega⟩, by omega⟩

end ReverseDualDefinitions

/-! ### Section IV.A: Theorem 10 (`s = 2` Moment Criterion) -/

section MultiplicityTwoCriterion

variable {F : Type*} [Field F]

/-- Monomial codeword `c^{(a)} = Ev_{A, V}(X^a)` for `a < k`. -/
noncomputable def monomialHRSCodeword {s r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (k : ℕ) (a : Fin k) :
    Matrix (Fin s) (Fin r) F :=
  hrsEvalLinearMap α V k
    ⟨Polynomial.X ^ a.1, Polynomial.mem_degreeLT.mpr (by
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr a.2)⟩

/-- Defining formula for `monomialHRSCodeword`. -/
theorem monomialHRSCodeword_def {s r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (k : ℕ) (a : Fin k) :
    monomialHRSCodeword α V k a =
      hrsEvalLinearMap α V k
        ⟨Polynomial.X ^ a.1, Polynomial.mem_degreeLT.mpr (by
          rw [Polynomial.degree_X_pow]
          exact WithBot.coe_lt_coe.mpr a.2)⟩ := (rfl)

/-- Entry evaluation of `monomialHRSCodeword`. -/
@[simp, grind =]
theorem monomialHRSCodeword_apply {s r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (k : ℕ) (a : Fin k) (i : Fin s) (j : Fin r) :
    monomialHRSCodeword α V k a i j =
      (V i j : F) * (hyperderiv i.1 ((Polynomial.X : F[X]) ^ a.1)).eval (α j) := by
  rw [monomialHRSCodeword_def, hrsEvalLinearMap_apply]

/-- Monomial codewords span `hrsCode α V k`. -/
theorem span_range_monomialHRSCodeword {s r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (k : ℕ) :
    Submodule.span F (Set.range (monomialHRSCodeword α V k)) = hrsCode α V k := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [hrsCode_def]
    exact LinearMap.mem_range_self (hrsEvalLinearMap α V k) _
  · rw [hrsCode_def]
    rintro _ ⟨⟨f, hf⟩, rfl⟩
    have hdeg : f.natDegree < k ∨ f = 0 := by
      by_cases hf0 : f = 0
      · exact Or.inr hf0
      · exact Or.inl
          ((Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf))
    have hsum_f : f = ∑ a : Fin k, f.coeff a.1 • Polynomial.X ^ a.1 := by
      ext n
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hnk : n < k
      · rw [Finset.sum_eq_single ⟨n, hnk⟩]
        · simp
        · intro a _ hne
          have hna : n ≠ a.1 := fun h ↦ hne (Fin.ext h.symm)
          simp [hna]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have hfn : f.coeff n = 0 := by
          rcases hdeg with hlt | rfl
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          · simp
        rw [hfn]
        refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
        have hna : n ≠ a.1 := by omega
        simp [hna]
    have hev_eq :
        hrsEvalLinearMap α V k ⟨f, hf⟩ =
          ∑ a : Fin k, f.coeff a.1 • monomialHRSCodeword α V k a := by
      have hpoly_eq :
          (⟨f, hf⟩ : Polynomial.degreeLT F k) =
            ∑ a : Fin k, f.coeff a.1 •
              (⟨Polynomial.X ^ a.1, Polynomial.mem_degreeLT.mpr (by
                rw [Polynomial.degree_X_pow]
                exact WithBot.coe_lt_coe.mpr a.2)⟩ : Polynomial.degreeLT F k) := by
        ext1
        push_cast
        exact hsum_f
      rw [hpoly_eq, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, monomialHRSCodeword_def]
    rw [hev_eq]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Reverse bilinear pairing `[c^{(a)}, c^{(b)}]_rev` for `s = 2` equals
`(a + b) ∑_{j = 1}^r (v_{0, j} v_{1, j}) α_j^{a + b - 1}`. -/
theorem reverseBilinearForm_monomialHRSCodeword_two {r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin 2) (Fin r) Fˣ) (k : ℕ) (a b : Fin k) :
    reverseBilinearForm (monomialHRSCodeword α V k a) (monomialHRSCodeword α V k b) =
      ((a.1 + b.1 : ℕ) : F) *
        ∑ j : Fin r, ((V 0 j : F) * (V 1 j : F)) * α j ^ (a.1 + b.1 - 1) := by
  rw [reverseBilinearForm_eq_sum, Fin.sum_univ_two, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrev0 : Fin.rev (0 : Fin 2) = 1 := by decide
  have hrev1 : Fin.rev (1 : Fin 2) = 0 := by decide
  simp only [monomialHRSCodeword_apply, hrev0, hrev1, Fin.val_zero, Fin.val_one]
  have hprod1 :
      (hyperderiv 1 ((Polynomial.X : F[X]) ^ (a.1 + b.1))).eval (α j) =
        (hyperderiv 0 ((Polynomial.X : F[X]) ^ a.1)).eval (α j) *
          (hyperderiv 1 ((Polynomial.X : F[X]) ^ b.1)).eval (α j) +
        (hyperderiv 1 ((Polynomial.X : F[X]) ^ a.1)).eval (α j) *
          (hyperderiv 0 ((Polynomial.X : F[X]) ^ b.1)).eval (α j) := by
    rw [hyperderiv_def, hyperderiv_def, hyperderiv_def, pow_add, Polynomial.hasseDeriv_mul]
    simp [Finset.Nat.antidiagonal_succ, Polynomial.eval_add, Polynomial.eval_mul]
  have hderiv1 :
      (hyperderiv 1 ((Polynomial.X : F[X]) ^ (a.1 + b.1))).eval (α j) =
        ((a.1 + b.1 : ℕ) : F) * α j ^ (a.1 + b.1 - 1) := by
    have hX0 :
        (Polynomial.X : F[X]) ^ (a.1 + b.1) = (Polynomial.X - Polynomial.C 0) ^ (a.1 + b.1) := by
      simp
    rw [hX0, hyperderiv_X_sub_C_pow]
    split_ifs with h1
    · simp [Nat.choose_one_right]
    · have hab0 : a.1 + b.1 = 0 := by omega
      simp [hab0]
  calc
    (V 0 j : F) * (hyperderiv 0 ((Polynomial.X : F[X]) ^ a.1)).eval (α j) *
        ((V 1 j : F) * (hyperderiv 1 ((Polynomial.X : F[X]) ^ b.1)).eval (α j)) +
      (V 1 j : F) * (hyperderiv 1 ((Polynomial.X : F[X]) ^ a.1)).eval (α j) *
        ((V 0 j : F) * (hyperderiv 0 ((Polynomial.X : F[X]) ^ b.1)).eval (α j))
      = ((V 0 j : F) * (V 1 j : F)) *
          ((hyperderiv 0 ((Polynomial.X : F[X]) ^ a.1)).eval (α j) *
            (hyperderiv 1 ((Polynomial.X : F[X]) ^ b.1)).eval (α j) +
          (hyperderiv 1 ((Polynomial.X : F[X]) ^ a.1)).eval (α j) *
            (hyperderiv 0 ((Polynomial.X : F[X]) ^ b.1)).eval (α j)) := by ring
    _ = ((V 0 j : F) * (V 1 j : F)) *
          (hyperderiv 1 ((Polynomial.X : F[X]) ^ (a.1 + b.1))).eval (α j) := by rw [← hprod1]
    _ = ((a.1 + b.1 : ℕ) : F) * (((V 0 j : F) * (V 1 j : F)) * α j ^ (a.1 + b.1 - 1)) := by
          rw [hderiv1]; ring

/-- **Theorem 10 (`s = 2` Moment Criterion for Reverse Self-Duality)**:
for pairwise distinct evaluation points `α_0, …, α_{r-1} ∈ F` and multiplier matrix
`V ∈ (F^*)^{2 × r}`, set `λ_j = v_{0, j} v_{1, j}`. Then `HRS_r(A, V, 2, r)` is reverse
self-dual if and only if `(m + 1) ∑_{j = 0}^{r - 1} λ_j α_j^m = 0` for all `0 ≤ m ≤ 2r - 3`. -/
theorem isReverseSelfDual_hrsCode_two_iff {r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin 2) (Fin r) Fˣ) :
    IsReverseSelfDual (hrsCode α V r) ↔
      ∀ m < 2 * r - 2,
        ((m + 1 : ℕ) : F) * ∑ j : Fin r, ((V 0 j : F) * (V 1 j : F)) * α j ^ m = 0 := by
  have hdim : 2 * Module.finrank F (hrsCode α V r) = r * 2 := by
    rw [finrank_hrsCode hα V (by omega : r ≤ r * 2)]
    ring
  rw [isReverseSelfDual_iff_isReverseSelfOrthogonal_of_two_mul_finrank _ hdim]
  have horth_iff :
      IsReverseSelfOrthogonal (hrsCode α V r) ↔
        ∀ a b : Fin r,
          reverseBilinearForm (monomialHRSCodeword α V r a) (monomialHRSCodeword α V r b) = 0 := by
    rw [IsReverseSelfOrthogonal, ← span_range_monomialHRSCodeword α V r, Submodule.span_le]
    constructor
    · intro h a b
      have ha : monomialHRSCodeword α V r a ∈ matrixReverseDual (Submodule.span F _) :=
        h ⟨a, rfl⟩
      rw [reverseBilinearForm_comm]
      exact (mem_matrixReverseDual.mp ha) _ (Submodule.subset_span ⟨b, rfl⟩)
    · rintro h _ ⟨a, rfl⟩
      rw [SetLike.mem_coe, mem_matrixReverseDual]
      intro B hB
      induction hB using Submodule.span_induction with
      | mem _ hb =>
        obtain ⟨b, rfl⟩ := hb
        rw [reverseBilinearForm_comm]
        exact h a b
      | zero =>
        rw [reverseBilinearForm_comm, reverseBilinearForm_def]
        simp [matrixInnerProduct_def]
      | add x y _ _ hx hy =>
        rw [reverseBilinearForm_add_left, hx, hy, add_zero]
      | smul c x _ hx =>
        rw [reverseBilinearForm_smul_left, hx, mul_zero]
  rw [horth_iff]
  constructor
  · intro h m hm
    have hr2 : 2 ≤ r := by omega
    let a0 := min (m + 1) (r - 1)
    let b0 := m + 1 - a0
    have ha_lt : a0 < r := by omega
    have hb_lt : b0 < r := by omega
    have hab : a0 + b0 = m + 1 := by omega
    have h0 := h ⟨a0, ha_lt⟩ ⟨b0, hb_lt⟩
    rw [reverseBilinearForm_monomialHRSCodeword_two] at h0
    dsimp only at h0
    rw [hab, Nat.add_sub_cancel] at h0
    exact h0
  · intro h a b
    rw [reverseBilinearForm_monomialHRSCodeword_two]
    by_cases hab0 : a.1 + b.1 = 0
    · simp [hab0]
    · have hm_lt : a.1 + b.1 - 1 < 2 * r - 2 := by omega
      have h0 := h (a.1 + b.1 - 1) hm_lt
      have hm1 : a.1 + b.1 - 1 + 1 = a.1 + b.1 := by omega
      rwa [hm1] at h0

end MultiplicityTwoCriterion

/-! ### Lemma 11: Lagrange-Interpolation Weighted Moment Identities -/

section LagrangeMoments

variable {F : Type*} [Field F]

/-- The nodal polynomial `H(x) = ∏_{j = 0}^{r - 1} (x - α_j)`. -/
noncomputable def nodalPoly {r : ℕ} (α : Fin r → F) : F[X] :=
  ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j))

/-- Defining formula for `nodalPoly`. -/
theorem nodalPoly_def {r : ℕ} (α : Fin r → F) :
    nodalPoly α = ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) := (rfl)

/-- The nodal polynomial `nodalPoly α` is monic. -/
theorem nodalPoly_monic {r : ℕ} (α : Fin r → F) : (nodalPoly α).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (α j)

/-- The nodal polynomial `nodalPoly α` has natural degree `r`. -/
theorem nodalPoly_natDegree {r : ℕ} (α : Fin r → F) : (nodalPoly α).natDegree = r := by
  rw [nodalPoly, Polynomial.natDegree_prod _ _ fun j _ ↦ Polynomial.X_sub_C_ne_zero (α j)]
  simp

/-- Every evaluation point `α j` is a root of `nodalPoly α`. -/
theorem nodalPoly_eval_eq_zero {r : ℕ} (α : Fin r → F) (j : Fin r) :
    (nodalPoly α).eval (α j) = 0 := by
  rw [nodalPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- Formula `H'(α_j) = ∏_{i ≠ j} (α_j - α_i)` for the derivative of the nodal polynomial. -/
theorem derivative_nodalPoly_eval {r : ℕ} (α : Fin r → F) (j : Fin r) :
    (nodalPoly α).derivative.eval (α j) =
      ∏ i ∈ (Finset.univ : Finset (Fin r)).erase j, (α j - α i) := by
  have hsplit : nodalPoly α =
      (Polynomial.X - Polynomial.C (α j)) *
        ∏ i ∈ (Finset.univ : Finset (Fin r)).erase j, (Polynomial.X - Polynomial.C (α i)) := by
    rw [nodalPoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [hsplit, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- For pairwise distinct nodes `α`, `H'(α_j) ≠ 0`. -/
theorem derivative_nodalPoly_eval_ne_zero {r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (j : Fin r) :
    (nodalPoly α).derivative.eval (α j) ≠ 0 := by
  rw [derivative_nodalPoly_eval]
  refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
  exact sub_ne_zero.mpr (hα.ne (Finset.mem_erase.mp hi).1.symm)

/-- The Lagrange-interpolation weighted moment `S_m = ∑_{j = 0}^{r - 1} α_j^m / H'(α_j)`. -/
noncomputable def lagrangeWeightedMoment {r : ℕ} (α : Fin r → F) (m : ℕ) : F :=
  ∑ j : Fin r, α j ^ m / (nodalPoly α).derivative.eval (α j)

/-- Defining formula for `lagrangeWeightedMoment`. -/
theorem lagrangeWeightedMoment_def {r : ℕ} (α : Fin r → F) (m : ℕ) :
    lagrangeWeightedMoment α m =
      ∑ j : Fin r, α j ^ m / (nodalPoly α).derivative.eval (α j) := (rfl)

private lemma isCoprime_X_sub_C_of_ne {a b : F} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C ((b - a)⁻¹), -Polynomial.C ((b - a)⁻¹), ?_⟩
  have hsub : (Polynomial.X - Polynomial.C a : F[X]) - (Polynomial.X - Polynomial.C b) =
      Polynomial.C (b - a) := by rw [map_sub]; ring
  calc Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C b) =
      Polynomial.C ((b - a)⁻¹) * ((Polynomial.X - Polynomial.C a) - (Polynomial.X -
        Polynomial.C b)) := by ring
  _ = 1 := by rw [hsub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]

/-- Lagrange interpolation formula for `X^m` (`m < r`) at pairwise distinct nodes `α_0, …, α_{r-1}`:
`X^m = ∑_{j = 0}^{r - 1} (α_j^m / H'(α_j)) ∏_{i ≠ j} (X - α_i)`. -/
theorem X_pow_eq_sum_lagrangeBasis {r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    {m : ℕ} (hm : m < r) :
    (Polynomial.X : F[X]) ^ m =
      ∑ j : Fin r, Polynomial.C (α j ^ m / (nodalPoly α).derivative.eval (α j)) *
        ∏ i ∈ (Finset.univ : Finset (Fin r)).erase j, (Polynomial.X - Polynomial.C (α i)) := by
  let P : F[X] :=
    ∑ j : Fin r, Polynomial.C (α j ^ m / (nodalPoly α).derivative.eval (α j)) *
      ∏ i ∈ (Finset.univ : Finset (Fin r)).erase j, (Polynomial.X - Polynomial.C (α i))
  change (Polynomial.X : F[X]) ^ m = P
  have hdeg_diff : ((Polynomial.X : F[X]) ^ m - P).degree < (r : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hm
    · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr fun j _ ↦ ?_
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have hdegC : (Polynomial.C (α j ^ m / (nodalPoly α).derivative.eval (α j))).degree ≤ 0 :=
        Polynomial.degree_C_le
      have hdegP :
          (∏ i ∈ (Finset.univ : Finset (Fin r)).erase j,
              (Polynomial.X - Polynomial.C (α i))).degree =
            ((r - 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_prod]
        simp [Polynomial.degree_X_sub_C]
      rw [hdegP]
      have hr1 : r - 1 < r := by omega
      calc
        (Polynomial.C _).degree + ((r - 1 : ℕ) : WithBot ℕ)
          ≤ 0 + ((r - 1 : ℕ) : WithBot ℕ) := add_le_add_left hdegC _
        _ = ((r - 1 : ℕ) : WithBot ℕ) := zero_add _
        _ < (r : WithBot ℕ) := WithBot.coe_lt_coe.mpr hr1
  have heval_eq : ∀ l : Fin r, ((Polynomial.X : F[X]) ^ m - P).eval (α l) = 0 := by
    intro l
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    dsimp only [P]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single l]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      rw [← derivative_nodalPoly_eval α l,
        div_mul_cancel₀ _ (derivative_nodalPoly_eval_ne_zero hα l)]
    · intro j _ hjl
      rw [Polynomial.eval_mul, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ l⟩) (by simp),
        mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ l) hnot
  by_contra hne
  have hdvd_each :
      ∀ l : Fin r, (Polynomial.X - Polynomial.C (α l)) ∣ ((Polynomial.X : F[X]) ^ m - P) :=
    fun l ↦ Polynomial.dvd_iff_isRoot.mpr (heval_eq l)
  have hcop : Set.Pairwise ((Finset.univ : Finset (Fin r)) : Set (Fin r)) fun l₁ l₂ ↦
      IsCoprime (Polynomial.X - Polynomial.C (α l₁)) (Polynomial.X - Polynomial.C (α l₂)) :=
    fun _ _ _ _ hne' ↦ isCoprime_X_sub_C_of_ne (hα.ne hne')
  have hdvd_prod : nodalPoly α ∣ ((Polynomial.X : F[X]) ^ m - P) :=
    Finset.prod_dvd_of_coprime hcop fun l _ ↦ hdvd_each l
  have hle_deg := Polynomial.degree_le_of_dvd hdvd_prod (sub_ne_zero.mpr hne)
  rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (nodalPoly_monic α)),
    nodalPoly_natDegree] at hle_deg
  exact not_lt_of_ge hle_deg hdeg_diff

/-- **Lemma 11 (Low moments, `0 ≤ m ≤ r - 2`)**: `S_m = 0` for all `m < r - 1`. -/
theorem lagrangeWeightedMoment_eq_zero_of_lt {r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    {m : ℕ} (hm : m < r - 1) :
    lagrangeWeightedMoment α m = 0 := by
  have hlag := congrArg (fun p : F[X] ↦ p.coeff (r - 1))
    (X_pow_eq_sum_lagrangeBasis hα (by omega : m < r))
  rw [Polynomial.coeff_X_pow, ite_eq_right (fun h ↦ absurd h (by omega)),
    Polynomial.finsetSum_coeff] at hlag
  rw [lagrangeWeightedMoment]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hlag.symm
  have hmon :
      (∏ i ∈ (Finset.univ : Finset (Fin r)).erase j, (Polynomial.X - Polynomial.C (α i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)
  have hdeg :
      (∏ i ∈ (Finset.univ : Finset (Fin r)).erase j,
        (Polynomial.X - Polynomial.C (α i))).natDegree = r - 1 := by
    rw [Polynomial.natDegree_prod _ _ fun i _ ↦ Polynomial.X_sub_C_ne_zero (α i)]
    simp
  rw [Polynomial.coeff_C_mul, ← hdeg, hmon.coeff_natDegree, mul_one]

/-- **Lemma 11 (Top low moment, `m = r - 1`)**: `S_{r - 1} = 1` whenever `1 ≤ r`. -/
theorem lagrangeWeightedMoment_sub_one {r : ℕ} (hr : 1 ≤ r) {α : Fin r → F}
    (hα : Function.Injective α) :
    lagrangeWeightedMoment α (r - 1) = 1 := by
  have hlag := congrArg (fun p : F[X] ↦ p.coeff (r - 1))
    (X_pow_eq_sum_lagrangeBasis hα (by omega : r - 1 < r))
  rw [Polynomial.coeff_X_pow, ite_eq_left rfl, Polynomial.finsetSum_coeff] at hlag
  rw [lagrangeWeightedMoment]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hlag.symm
  have hmon :
      (∏ i ∈ (Finset.univ : Finset (Fin r)).erase j, (Polynomial.X - Polynomial.C (α i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)
  have hdeg :
      (∏ i ∈ (Finset.univ : Finset (Fin r)).erase j,
        (Polynomial.X - Polynomial.C (α i))).natDegree = r - 1 := by
    rw [Polynomial.natDegree_prod _ _ fun i _ ↦ Polynomial.X_sub_C_ne_zero (α i)]
    simp
  rw [Polynomial.coeff_C_mul, ← hdeg, hmon.coeff_natDegree, mul_one]

/-- **Lemma 11 (Linear recurrence for `m ≥ r`)**:
`S_m + h_{r - 1} S_{m - 1} + … + h_0 S_{m - r} = 0`, where
`H(x) = ∑_{i = 0}^r h_i x^i` (`h_r = 1`). -/
theorem lagrangeWeightedMoment_recurrence {r : ℕ} (α : Fin r → F) {m : ℕ} (hm : r ≤ m) :
    lagrangeWeightedMoment α m +
      ∑ i ∈ Finset.range r,
        (nodalPoly α).coeff i * lagrangeWeightedMoment α (m - r + i) = 0 := by
  have hlead : (nodalPoly α).coeff r = 1 := by
    convert Polynomial.Monic.coeff_natDegree (nodalPoly_monic α)
    exact (nodalPoly_natDegree α).symm
  have hsum :
      (∑ i ∈ Finset.range (r + 1),
        (nodalPoly α).coeff i * lagrangeWeightedMoment α (m - r + i)) = 0 := by
    simp only [lagrangeWeightedMoment, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hroot : (nodalPoly α).eval (α j) = 0 := nodalPoly_eval_eq_zero α j
    rw [Polynomial.eval_eq_sum_range, nodalPoly_natDegree] at hroot
    have hterm :
        (∑ i ∈ Finset.range (r + 1),
          (nodalPoly α).coeff i * (α j ^ (m - r + i) / (nodalPoly α).derivative.eval (α j))) =
        (∑ i ∈ Finset.range (r + 1), (nodalPoly α).coeff i * α j ^ i) *
          (α j ^ (m - r) / (nodalPoly α).derivative.eval (α j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add]
      ring
    rw [hterm, hroot, zero_mul]
  rwa [Finset.sum_range_succ, hlead, one_mul, Nat.sub_add_cancel hm, add_comm] at hsum

end LagrangeMoments

/-! ### Theorem 12 & Example 4: Additive Subfield Coset Construction (`s = 2`) -/

section AdditiveSubfieldCoset

/-- Vanishing polynomial of an additive subfield coset `a + β K` (`K : Subfield F`, `r = |K|`) is
`H(x) = (x - a)^r - β^{r - 1} (x - a)`. -/
theorem nodalPoly_additiveCoset {F : Type*} [Field F] (K : Subfield F) [Fintype K]
    (a : F) (β : Fˣ) :
    nodalPoly (fun b : Fin (Fintype.card K) ↦ a + (β : F) * ((Fintype.equivFin K).symm b : F)) =
      (Polynomial.X - Polynomial.C a) ^ Fintype.card K -
        Polynomial.C ((β : F) ^ (Fintype.card K - 1)) * (Polynomial.X - Polynomial.C a) := by
  let r := Fintype.card K
  have hr_gt1 : 1 < r := Fintype.one_lt_card
  have hK_prod : (∏ c : K, (Polynomial.X - Polynomial.C (c : F))) =
      Polynomial.X ^ r - Polynomial.X := by
    have hroots : ∀ c : K, (Polynomial.X - Polynomial.C (c : F)) ∣
        (Polynomial.X ^ r - Polynomial.X) := by
      intro c
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, ← Subsemiring.coe_pow]
      change ((c ^ Fintype.card K : K) : F) - (c : F) = 0
      rw [FiniteField.pow_card, sub_self]
    have hcop : Set.Pairwise ((Finset.univ : Finset K) : Set K) fun c₁ c₂ ↦
        IsCoprime (Polynomial.X - Polynomial.C (c₁ : F))
          (Polynomial.X - Polynomial.C (c₂ : F)) :=
      fun _ _ _ _ hne ↦ isCoprime_X_sub_C_of_ne (Subtype.coe_ne_coe.mpr hne)
    have hdvd : (∏ c : K, (Polynomial.X - Polynomial.C (c : F))) ∣
        (Polynomial.X ^ r - Polynomial.X) :=
      Finset.prod_dvd_of_coprime hcop fun c _ ↦ hroots c
    have hmon1 : (∏ c : K, (Polynomial.X - Polynomial.C (c : F))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C _
    have hdeg_lt : ((Polynomial.X : F[X])).degree < ((Polynomial.X : F[X]) ^ r).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_X]
      exact WithBot.coe_lt_coe.mpr hr_gt1
    have hmon2 : (Polynomial.X ^ r - Polynomial.X : F[X]).Monic :=
      (Polynomial.monic_X_pow r).sub_of_left hdeg_lt
    have hdeg1 : (∏ c : K, (Polynomial.X - Polynomial.C (c : F))).natDegree = r := by
      rw [Polynomial.natDegree_prod _ _ fun c _ ↦ Polynomial.X_sub_C_ne_zero _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one, r]
    have hdeg2 : (Polynomial.X ^ r - Polynomial.X : F[X]).natDegree = r := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact hr_gt1),
        Polynomial.natDegree_X_pow]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon1 hmon2 hdvd (by omega)).symm
  have hcomp :
      ((∏ c : K, (Polynomial.X - Polynomial.C (c : F)))).comp
          (Polynomial.C ((β : F)⁻¹) * (Polynomial.X - Polynomial.C a)) =
        (Polynomial.C ((β : F)⁻¹)) ^ r *
          nodalPoly (fun b : Fin (Fintype.card K) ↦
            a + (β : F) * ((Fintype.equivFin K).symm b : F)) := by
    rw [nodalPoly, Polynomial.prod_comp,
      Equiv.prod_comp (Fintype.equivFin K).symm
        (fun c : K ↦ Polynomial.X - Polynomial.C (a + (β : F) * (c : F))),
      show r = (Finset.univ : Finset K).card from (Finset.card_univ).symm,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
    have hbeta1 : Polynomial.C ((β : F)⁻¹) * Polynomial.C (β : F) = (1 : F[X]) := by
      rw [← map_mul, inv_mul_cancel₀ β.ne_zero, map_one]
    calc
      Polynomial.C (β : F)⁻¹ * (Polynomial.X - Polynomial.C a) - Polynomial.C (c : F)
        = Polynomial.C (β : F)⁻¹ * Polynomial.X - Polynomial.C (β : F)⁻¹ * Polynomial.C a -
            (Polynomial.C (β : F)⁻¹ * Polynomial.C (β : F)) * Polynomial.C (c : F) := by
            rw [hbeta1, one_mul, mul_sub]
      _ = Polynomial.C (β : F)⁻¹ * (Polynomial.X - Polynomial.C (a + (β : F) * (c : F))) := by
            rw [map_add, map_mul]; ring
  rw [hK_prod] at hcomp
  have hcomp_lhs :
      ((Polynomial.X : F[X]) ^ r - Polynomial.X).comp
          (Polynomial.C ((β : F)⁻¹) * (Polynomial.X - Polynomial.C a)) =
        (Polynomial.C ((β : F)⁻¹)) ^ r *
          ((Polynomial.X - Polynomial.C a) ^ r -
            Polynomial.C ((β : F) ^ (r - 1)) * (Polynomial.X - Polynomial.C a)) := by
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow]
    have hinv : ((β : F) ^ r)⁻¹ * (β : F) ^ (r - 1) = (β : F)⁻¹ := by
      rw [show r = (r - 1) + 1 by omega, pow_succ', mul_inv, mul_assoc, Nat.add_sub_cancel,
        inv_mul_cancel₀ (pow_ne_zero (r - 1) β.ne_zero), mul_one]
    have hbeta : (Polynomial.C ((β : F)⁻¹) : F[X]) ^ r * Polynomial.C ((β : F) ^ (r - 1)) =
        Polynomial.C ((β : F)⁻¹) := by
      rw [← map_pow, ← map_mul, inv_pow, hinv]
    calc
      Polynomial.C (β : F)⁻¹ ^ r * (Polynomial.X - Polynomial.C a) ^ r -
          Polynomial.C (β : F)⁻¹ * (Polynomial.X - Polynomial.C a) =
        Polynomial.C (β : F)⁻¹ ^ r * (Polynomial.X - Polynomial.C a) ^ r -
          (Polynomial.C (β : F)⁻¹ ^ r * Polynomial.C ((β : F) ^ (r - 1))) *
            (Polynomial.X - Polynomial.C a) := by rw [hbeta]
      _ = Polynomial.C (β : F)⁻¹ ^ r *
          ((Polynomial.X - Polynomial.C a) ^ r -
            Polynomial.C ((β : F) ^ (r - 1)) * (Polynomial.X - Polynomial.C a)) := by ring
  rw [hcomp_lhs] at hcomp
  have hc_ne : ((Polynomial.C ((β : F)⁻¹)) ^ r : F[X]) ≠ 0 :=
    pow_ne_zero r (Polynomial.C_ne_zero.mpr (inv_ne_zero β.ne_zero))
  exact (mul_left_cancel₀ hc_ne hcomp).symm

/-- **Theorem 12 (Additive coset construction for `s = 2`)**:
let `K ≤ F` be a finite subfield of cardinality `r = p^t` (`p = char(F)`), `a ∈ F`, `β, λ ∈ F^*`,
and `u : K → F^*`. Setting `A = a + β K` and `V = (u_b; λ u_b⁻¹)_{b ∈ K}`, the HRS code
`HRS_r(A, V, 2, r)` is reverse self-dual. -/
theorem isReverseSelfDual_hrsCode_additiveCoset {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (K : Subfield F) [Fintype K]
    (a : F) (β lam : Fˣ) (u : K → Fˣ) :
    let e := Fintype.equivFin K
    let α : Fin (Fintype.card K) → F := fun j ↦ a + (β : F) * (e.symm j : F)
    let V : Matrix (Fin 2) (Fin (Fintype.card K)) Fˣ :=
      Matrix.of fun i j ↦ if i = 0 then u (e.symm j) else lam * (u (e.symm j))⁻¹
    IsReverseSelfDual (hrsCode α V (Fintype.card K)) := by
  intro e α V
  let r := Fintype.card K
  have hr_pos : 1 ≤ r := Fintype.card_pos
  have hα : Function.Injective α := by
    intro j₁ j₂ h
    dsimp only [α] at h
    have h1 := mul_left_cancel₀ β.ne_zero (add_left_cancel h)
    exact e.symm.injective (Subtype.ext h1)
  rw [isReverseSelfDual_hrsCode_two_iff hα V]
  obtain ⟨t, _, ht⟩ := FiniteField.card K p
  have ht_pos : 0 < (t : ℕ) := t.2
  have hp_dvd_r : p ∣ r := by
    change p ∣ Fintype.card K
    rw [ht]
    exact dvd_pow_self p (by omega)
  have hr_char : (r : F) = 0 := CharP.cast_eq_zero_iff F p r |>.mpr hp_dvd_r
  have hH : nodalPoly α =
      (Polynomial.X - Polynomial.C a) ^ r -
        Polynomial.C ((β : F) ^ (r - 1)) * (Polynomial.X - Polynomial.C a) :=
    nodalPoly_additiveCoset K a β
  have hH_deriv : (nodalPoly α).derivative = -Polynomial.C ((β : F) ^ (r - 1)) := by
    rw [hH, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
      mul_one, hr_char, map_zero, zero_mul, zero_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_sub_C, mul_one]
  have hSm_high : ∀ m : ℕ, r ≤ m → m < 2 * r - 2 → lagrangeWeightedMoment α m = 0 := by
    intro m hm_ge hm_lt
    have hrec := lagrangeWeightedMoment_recurrence α hm_ge
    have hmid :
        (∑ i ∈ Finset.range r,
          (nodalPoly α).coeff i * lagrangeWeightedMoment α (m - r + i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < r := Finset.mem_range.mp hi
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [add_zero]
        simp [lagrangeWeightedMoment_eq_zero_of_lt hα (by omega : m - r < r - 1)]
      · rcases eq_or_ne i 1 with rfl | hi1
        · simp [lagrangeWeightedMoment_eq_zero_of_lt hα (by omega : m - r + 1 < r - 1)]
        · have hcoeff0 : (nodalPoly α).coeff i = 0 := by
            rw [hH, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            have hr_pow : r = p ^ (t : ℕ) := ht
            have h1 : ((Polynomial.X - Polynomial.C a : F[X]) ^ r).coeff i = 0 := by
              rw [hr_pow, sub_pow_char_pow, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
                ite_eq_right (fun h ↦ absurd h (by omega : i ≠ p ^ (t : ℕ))),
                ← map_pow, Polynomial.coeff_C, ite_eq_right (fun h ↦ absurd h hi0), sub_zero]
            have h2 : (Polynomial.X - Polynomial.C a : F[X]).coeff i = 0 := by
              rw [Polynomial.coeff_sub, Polynomial.coeff_X,
                ite_eq_right (fun h ↦ absurd h hi1.symm), Polynomial.coeff_C,
                ite_eq_right (fun h ↦ absurd h hi0), sub_zero]
            rw [h1, h2, mul_zero, sub_zero]
          rw [hcoeff0, zero_mul]
    rw [hmid, add_zero] at hrec
    exact hrec
  intro m hm
  by_cases hmr1 : m = r - 1
  · subst hmr1
    have hm1 : (r - 1) + 1 = r := by omega
    rw [hm1, hr_char, zero_mul]
  · have hSm0 : lagrangeWeightedMoment α m = 0 := by
      rcases lt_trichotomy m (r - 1) with hlt | heq | hgt
      · exact lagrangeWeightedMoment_eq_zero_of_lt hα hlt
      · exact absurd heq hmr1
      · exact hSm_high m (by omega) hm
    have hsum_eq :
        (∑ j : Fin r, ((V 0 j : F) * (V 1 j : F)) * α j ^ m) =
          -(lam : F) * (β : F) ^ (r - 1) * lagrangeWeightedMoment α m := by
      rw [lagrangeWeightedMoment, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hv : (V 0 j : F) * (V 1 j : F) = (lam : F) := by
        dsimp only [V, Matrix.of_apply]
        simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), Units.val_mul,
          Units.val_inv_eq_inv_val]
        rw [mul_left_comm, mul_inv_cancel₀ (u _).ne_zero, mul_one]
      rw [hv, hH_deriv, Polynomial.eval_neg, Polynomial.eval_C, div_neg, mul_neg, neg_mul]
      field_simp [pow_ne_zero (r - 1) β.ne_zero]
    rw [hsum_eq, hSm0, mul_zero, mul_zero]

/-- **Example 4 (`𝔽_{16}`, `s = 2`, `k = 4`, `r = 4`)**:
over `𝔽_{16} = GaloisField 2 4` with a subfield `K` of cardinality `r = 4`,
the additive coset code `HRS_4(1 + K, V, 2, 4)` is reverse self-dual. -/
theorem example4_additiveCoset_gf16 (K : Subfield (GaloisField 2 4)) [Fintype K]
    (u : K → (GaloisField 2 4)ˣ) :
    let e := Fintype.equivFin K
    let α : Fin (Fintype.card K) → GaloisField 2 4 := fun j ↦ 1 + (e.symm j : GaloisField 2 4)
    let V : Matrix (Fin 2) (Fin (Fintype.card K)) (GaloisField 2 4)ˣ :=
      Matrix.of fun i j ↦ if i = 0 then u (e.symm j) else (u (e.symm j))⁻¹
    IsReverseSelfDual (hrsCode α V (Fintype.card K)) := by
  simpa using isReverseSelfDual_hrsCode_additiveCoset (F := GaloisField 2 4) (p := 2) K 1 1 1 u

/-- **Example 4 (Existence witness over `𝔽_{16}`)**:
there exists a subfield `K ≤ 𝔽_{16}` of cardinality `4` such that for every
`u : K → (GaloisField 2 4)ˣ`, the additive coset code `HRS_4(1 + K, V, 2, 4)` is reverse
self-dual. -/
theorem exists_example4_additiveCoset_gf16 :
    ∃ (K : Subfield (GaloisField 2 4)) (instFinK : Fintype K),
      @Fintype.card K instFinK = 4 ∧
      ∀ u : K → (GaloisField 2 4)ˣ,
        let e := @Fintype.equivFin K instFinK
        let α : Fin (@Fintype.card K instFinK) → GaloisField 2 4 :=
          fun j ↦ 1 + (e.symm j : GaloisField 2 4)
        let V : Matrix (Fin 2) (Fin (@Fintype.card K instFinK)) (GaloisField 2 4)ˣ :=
          Matrix.of fun i j ↦ if i = 0 then u (e.symm j) else (u (e.symm j))⁻¹
        IsReverseSelfDual (hrsCode α V 4) := by
  have : NeZero 2 := ⟨by decide⟩
  have hdvd :
      Module.finrank (ZMod 2) (GaloisField 2 2) ∣
        Module.finrank (ZMod 2) (GaloisField 2 4) := by
    rw [GaloisField.finrank 2 (by decide), GaloisField.finrank 2 (by decide)]
    decide
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod 2) (K := GaloisField 2 2) (L := GaloisField 2 4) hdvd
  let K : Subfield (GaloisField 2 4) := φ.toRingHom.fieldRange
  let instFinK : Fintype K := Fintype.ofFinite K
  have hcard : @Fintype.card K instFinK = 4 := by
    have hbij : Function.Bijective (φ.toRingHom.rangeRestrict : GaloisField 2 2 → K) := by
      refine ⟨fun x y h ↦ RingHom.injective φ.toRingHom (congrArg Subtype.val h), ?_⟩
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩
    let instFinGF4 : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    rw [← @Fintype.card_of_bijective _ _ instFinGF4 instFinK _ hbij,
      @Fintype.card_eq_nat_card _ instFinGF4, GaloisField.card 2 2 (by decide)]
    norm_num
  refine ⟨K, instFinK, hcard, fun u ↦ ?_⟩
  have h := @example4_additiveCoset_gf16 K instFinK u
  dsimp only at h ⊢
  convert h using 2
  exact hcard.symm

private lemma exists_order_three_unit {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card Kˣ = 3) :
    ∃ ω : Kˣ, ω ≠ 1 ∧ ω ^ 2 ≠ 1 ∧ ω ≠ ω ^ 2 ∧ (ω : K) ^ 2 + (ω : K) + 1 = 0 := by
  obtain ⟨ω, hgen⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf ω = 3 := (orderOf_eq_card_of_forall_mem_zpowers hgen).trans hcard
  have hω3 : (ω : K) ^ 3 = 1 := by
    have h3 : ω ^ 3 = 1 := hord ▸ pow_orderOf_eq_one ω
    rw [← Units.val_pow_eq_pow_val, h3, Units.val_one]
  have hω1 : ω ≠ 1 := fun h ↦ by have := h ▸ hord; norm_num at this
  have hω2 : ω ^ 2 ≠ 1 := fun h ↦ by
    have := orderOf_le_of_pow_eq_one (by norm_num) h
    omega
  have hω12 : ω ≠ ω ^ 2 := fun h ↦
    hω1 (mul_left_cancel (a := ω) (by simpa [sq] using h.symm : ω * ω = ω * 1))
  have hmin : (ω : K) ^ 2 + (ω : K) + 1 = 0 := by
    have hfac : ((ω : K) - 1) * ((ω : K) ^ 2 + (ω : K) + 1) = 0 := by
      calc ((ω : K) - 1) * ((ω : K) ^ 2 + (ω : K) + 1) = (ω : K) ^ 3 - 1 := by ring
      _ = 0 := by rw [hω3, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (fun h ↦ hω1 (Units.ext h)))
  exact ⟨ω, hω1, hω2, hω12, hmin⟩

/-- **Example 4 (Explicit multiplier specialization over `𝔽_{16}`)**:
there exists a subfield `K ≤ 𝔽_{16}` of cardinality `4`, a primitive element `ω ∈ Kˣ` with
`ω^2 + ω + 1 = 0`, and `u : K → 𝔽_{16}ˣ` satisfying `(u_0, u_1, u_ω, u_{ω^2}) = (1, 1, ω, ω^2)`
such that `HRS_4(1 + K, V, 2, 4)` is reverse self-dual. -/
theorem exists_example4_additiveCoset_gf16_explicit :
    ∃ (K : Subfield (GaloisField 2 4)) (instFinK : Fintype K) (ω : Kˣ)
      (u : K → (GaloisField 2 4)ˣ),
      @Fintype.card K instFinK = 4 ∧
      (ω : GaloisField 2 4) ^ 2 + (ω : GaloisField 2 4) + 1 = 0 ∧
      u 0 = 1 ∧ u 1 = 1 ∧
      (u (ω : K) : GaloisField 2 4) = (ω : GaloisField 2 4) ∧
      (u ((ω ^ 2 : Kˣ) : K) : GaloisField 2 4) = ((ω ^ 2 : Kˣ) : GaloisField 2 4) ∧
      let e := @Fintype.equivFin K instFinK
      let α : Fin (@Fintype.card K instFinK) → GaloisField 2 4 :=
        fun j ↦ 1 + (e.symm j : GaloisField 2 4)
      let V : Matrix (Fin 2) (Fin (@Fintype.card K instFinK)) (GaloisField 2 4)ˣ :=
        Matrix.of fun i j ↦ if i = 0 then u (e.symm j) else (u (e.symm j))⁻¹
      IsReverseSelfDual (hrsCode α V 4) := by
  classical
  obtain ⟨K, instFinK, hcard, hK⟩ := exists_example4_additiveCoset_gf16
  have : Finite K := @Finite.of_fintype K instFinK
  have hcardU : Nat.card Kˣ = 3 := by
    rw [Nat.card_units, ← @Fintype.card_eq_nat_card K instFinK, hcard]
  obtain ⟨ω, hω1, hω2, hω12, hmin⟩ := exists_order_three_unit hcardU
  have hmin' : (ω : GaloisField 2 4) ^ 2 + (ω : GaloisField 2 4) + 1 = 0 := by
    simpa using congrArg K.subtype hmin
  let u : K → (GaloisField 2 4)ˣ := fun x ↦
    if x = (ω : K) then Units.map K.subtype.toMonoidHom ω
    else if x = ((ω ^ 2 : Kˣ) : K) then Units.map K.subtype.toMonoidHom (ω ^ 2)
    else 1
  refine ⟨K, instFinK, ω, u, hcard, hmin', ?_, ?_, ?_, ?_, hK u⟩
  · dsimp only [u]; split_ifs with h1 h2
    · exact absurd h1.symm ω.ne_zero
    · exact absurd h2.symm (ω ^ 2).ne_zero
    · rfl
  · dsimp only [u]; split_ifs with h1 h2
    · exact absurd (Units.ext h1.symm) hω1
    · exact absurd (Units.ext h2.symm) hω2
    · rfl
  · dsimp only [u]; simp
  · dsimp only [u]; split_ifs with h1 h2
    · exact absurd (Units.ext h1.symm) hω12
    · simp
    · exact absurd rfl h2

end AdditiveSubfieldCoset

/-! ### Theorem 13 & Example 5: Multiplicative Subgroup Coset Construction (`s = 2`) -/

section MultiplicativeSubgroupCoset

/-- Vanishing polynomial of a multiplicative subgroup coset `β G` (`G ≤ F^*`, `r = |G|`) is
`H(x) = x^r - β^r`. -/
theorem nodalPoly_multCoset {F : Type*} [Field F] (G : Subgroup Fˣ) [Fintype G] (β : Fˣ) :
    nodalPoly (fun j : Fin (Fintype.card G) ↦
        (β : F) * (((Fintype.equivFin G).symm j : Fˣ) : F)) =
      Polynomial.X ^ Fintype.card G - Polynomial.C ((β : F) ^ Fintype.card G) := by
  let r := Fintype.card G
  have hroots : ∀ g : G, (Polynomial.X - Polynomial.C ((β : F) * ((g : Fˣ) : F))) ∣
      (Polynomial.X ^ r - Polynomial.C ((β : F) ^ r)) := by
    intro g
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, mul_pow, ← Units.val_pow_eq_pow_val (g : Fˣ) r,
      ← Subgroup.coe_pow, pow_card_eq_one, Subgroup.coe_one, Units.val_one, mul_one, sub_self]
  have hcop : Set.Pairwise ((Finset.univ : Finset G) : Set G) fun g₁ g₂ ↦
      IsCoprime (Polynomial.X - Polynomial.C ((β : F) * ((g₁ : Fˣ) : F)))
        (Polynomial.X - Polynomial.C ((β : F) * ((g₂ : Fˣ) : F))) :=
    fun _ _ _ _ hne ↦ isCoprime_X_sub_C_of_ne fun h ↦
      hne (Subtype.ext (Units.ext (mul_left_cancel₀ β.ne_zero h)))
  have hdvd : (∏ g : G, (Polynomial.X - Polynomial.C ((β : F) * ((g : Fˣ) : F)))) ∣
      (Polynomial.X ^ r - Polynomial.C ((β : F) ^ r)) :=
    Finset.prod_dvd_of_coprime hcop fun g _ ↦ hroots g
  have hmon1 : (∏ g : G, (Polynomial.X - Polynomial.C ((β : F) * ((g : Fˣ) : F)))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun g _ ↦ Polynomial.monic_X_sub_C _
  have hmon2 : (Polynomial.X ^ r - Polynomial.C ((β : F) ^ r) : F[X]).Monic :=
    Polynomial.monic_X_pow_sub_C _ Fintype.card_ne_zero
  have hdeg1 :
      (∏ g : G, (Polynomial.X - Polynomial.C ((β : F) * ((g : Fˣ) : F)))).natDegree = r := by
    rw [Polynomial.natDegree_prod _ _ fun g _ ↦ Polynomial.X_sub_C_ne_zero _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, r]
  have hdeg2 : (Polynomial.X ^ r - Polynomial.C ((β : F) ^ r) : F[X]).natDegree = r :=
    Polynomial.natDegree_X_pow_sub_C ((β : F) ^ r)
  have heq := (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon1 hmon2 hdvd (by omega)).symm
  rw [nodalPoly, Equiv.prod_comp (Fintype.equivFin G).symm
    (fun g : G ↦ Polynomial.X - Polynomial.C ((β : F) * ((g : Fˣ) : F)))]
  exact heq

/-- **Theorem 13 (Multiplicative subgroup coset construction for `s = 2`)**:
let `G ≤ F^*` be a finite multiplicative subgroup of order `r` with `p = char(F) ∣ r - 1`,
`β, μ ∈ F^*`, and `u : G → F^*`. Setting `A = β G` and `V = (u_g; μ α_g^2 u_g⁻¹)_{g ∈ G}`, the
HRS code `HRS_r(A, V, 2, r)` is reverse self-dual. -/
theorem isReverseSelfDual_hrsCode_multCoset {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (G : Subgroup Fˣ) [Fintype G]
    (hp_dvd : p ∣ Fintype.card G - 1) (β μ : Fˣ) (u : G → Fˣ) :
    let e := Fintype.equivFin G
    let α : Fin (Fintype.card G) → F := fun j ↦ (β : F) * ((e.symm j : Fˣ) : F)
    let V : Matrix (Fin 2) (Fin (Fintype.card G)) Fˣ :=
      Matrix.of fun i j ↦
        if i = 0 then u (e.symm j)
        else μ * (β * (e.symm j : Fˣ)) ^ 2 * (u (e.symm j))⁻¹
    IsReverseSelfDual (hrsCode α V (Fintype.card G)) := by
  intro e α V
  let r := Fintype.card G
  have hr_pos : 1 ≤ r := Fintype.card_pos
  have hα : Function.Injective α := by
    intro j₁ j₂ h
    dsimp only [α] at h
    exact e.symm.injective (Subtype.ext (Units.ext (mul_left_cancel₀ β.ne_zero h)))
  rw [isReverseSelfDual_hrsCode_two_iff hα V]
  have hH : nodalPoly α = Polynomial.X ^ r - Polynomial.C ((β : F) ^ r) :=
    nodalPoly_multCoset G β
  have hH_deriv : (nodalPoly α).derivative = Polynomial.C (r : F) * Polynomial.X ^ (r - 1) := by
    rw [hH, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      sub_zero]
  have hr_ne : (r : F) ≠ 0 := by
    intro h0
    have hp_r : p ∣ r := (CharP.cast_eq_zero_iff F p r).mp h0
    have hp1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hp_r hp_dvd
      rwa [Nat.sub_sub_self hr_pos] at hsub
    exact Nat.Prime.not_dvd_one Fact.out hp1
  have hSm_high : ∀ k : ℕ, r ≤ k → k < 2 * r - 1 → lagrangeWeightedMoment α k = 0 := by
    intro k hk_ge hk_lt
    have hrec := lagrangeWeightedMoment_recurrence α hk_ge
    have hmid :
        (∑ i ∈ Finset.range r,
          (nodalPoly α).coeff i * lagrangeWeightedMoment α (k - r + i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < r := Finset.mem_range.mp hi
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [add_zero]
        simp [lagrangeWeightedMoment_eq_zero_of_lt hα (by omega : k - r < r - 1)]
      · have hcoeff0 : (nodalPoly α).coeff i = 0 := by
          rw [hH, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            ite_eq_right (fun h ↦ absurd h (by omega : i ≠ r)),
            Polynomial.coeff_C, ite_eq_right (fun h ↦ absurd h hi0), sub_zero]
        rw [hcoeff0, zero_mul]
    rw [hmid, add_zero] at hrec
    exact hrec
  intro m hm
  by_cases hmr2 : m = r - 2
  · subst hmr2
    have hm1 : (r - 2) + 1 = r - 1 := by omega
    have hr1_zero : ((r - 1 : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p (r - 1)).mpr hp_dvd
    rw [hm1, hr1_zero, zero_mul]
  · have hSm1_0 : lagrangeWeightedMoment α (m + 1) = 0 := by
      rcases lt_trichotomy (m + 1) (r - 1) with hlt | heq | hgt
      · exact lagrangeWeightedMoment_eq_zero_of_lt hα hlt
      · omega
      · exact hSm_high (m + 1) (by omega) (by omega)
    have hsum_eq :
        (∑ j : Fin r, ((V 0 j : F) * (V 1 j : F)) * α j ^ m) =
          (μ : F) * (r : F) * (β : F) ^ r * lagrangeWeightedMoment α (m + 1) := by
      rw [lagrangeWeightedMoment, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hv : (V 0 j : F) * (V 1 j : F) = (μ : F) * α j ^ 2 := by
        dsimp only [V, α, Matrix.of_apply]
        simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), Units.val_mul,
          Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
        calc
          (u (e.symm j) : F) *
              ((μ : F) * ((β : F) * ((e.symm j : Fˣ) : F)) ^ 2 * (u (e.symm j) : F)⁻¹)
            = ((μ : F) * ((β : F) * ((e.symm j : Fˣ) : F)) ^ 2) *
                ((u (e.symm j) : F) * (u (e.symm j) : F)⁻¹) := by ring
          _ = (μ : F) * ((β : F) * ((e.symm j : Fˣ) : F)) ^ 2 := by
                rw [mul_inv_cancel₀ (u _).ne_zero, mul_one]
      have hα_r : α j ^ r = (β : F) ^ r := by
        dsimp only [α]
        rw [mul_pow, ← Units.val_pow_eq_pow_val ((e.symm j : Fˣ)) r, ← Subgroup.coe_pow,
          pow_card_eq_one, Subgroup.coe_one, Units.val_one, mul_one]
      have hα_ne : α j ≠ 0 := mul_ne_zero β.ne_zero (e.symm j).1.ne_zero
      rw [hv, hH_deriv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      have hpow_r : α j ^ (r - 1) * α j = α j ^ r := by
        rw [← pow_succ, Nat.sub_add_cancel hr_pos]
      calc
        (μ : F) * α j ^ 2 * α j ^ m
          = (μ : F) * ((r : F) * (α j ^ (r - 1) * α j)) * (α j ^ m * α j) /
              ((r : F) * α j ^ (r - 1)) := by
              field_simp [hr_ne, hα_ne]
        _ = (μ : F) * (r : F) * (β : F) ^ r * (α j ^ (m + 1) / ((r : F) * α j ^ (r - 1))) := by
              rw [hpow_r, hα_r, pow_succ]
              field_simp [hr_ne, hα_ne]
    rw [hsum_eq, hSm1_0, mul_zero, mul_zero]

/-- **Example 5 (`𝔽_4`, `s = 2`, `k = 3`, `r = 3`)**:
over `𝔽_4 = GaloisField 2 2` with `G = ⊤ ≤ 𝔽_4^*` of order `r = 3` (`2 ∣ 3 - 1`), `β = 1`, `μ = 1`,
`HRS_3(𝔽_4^*, V, 2, 3)` is reverse self-dual. -/
theorem example5_multCoset_gf4 (G : Subgroup (GaloisField 2 2)ˣ) [Fintype G] (hG : G = ⊤)
    (u : G → (GaloisField 2 2)ˣ) :
    let e := Fintype.equivFin G
    let α : Fin (Fintype.card G) → GaloisField 2 2 :=
      fun j ↦ ((e.symm j : (GaloisField 2 2)ˣ) : GaloisField 2 2)
    let V : Matrix (Fin 2) (Fin (Fintype.card G)) (GaloisField 2 2)ˣ :=
      Matrix.of fun i j ↦
        if i = 0 then u (e.symm j)
        else (e.symm j : (GaloisField 2 2)ˣ) ^ 2 * (u (e.symm j))⁻¹
    IsReverseSelfDual (hrsCode α V (Fintype.card G)) := by
  have hcard : Fintype.card G = 3 := by
    rw [Fintype.card_eq_nat_card, hG, Subgroup.card_top, Nat.card_units,
      GaloisField.card 2 2 (by decide)]
    norm_num
  have hdvd : 2 ∣ Fintype.card G - 1 := by omega
  simpa using isReverseSelfDual_hrsCode_multCoset (F := GaloisField 2 2) (p := 2) G hdvd 1 1 u

/-- Local `Fintype` instance on `⊤ ≤ (GaloisField 2 2)ˣ`. -/
noncomputable local instance instFintypeTopUnitsGF4 :
    Fintype (⊤ : Subgroup (GaloisField 2 2)ˣ) :=
  Fintype.ofFinite _

/-- Local `DecidableEq` instance on `(GaloisField 2 2)ˣ`. -/
noncomputable local instance instDecEqUnitsGF4 : DecidableEq (GaloisField 2 2)ˣ :=
  Classical.typeDecidableEq _

/-- **Example 5 (Concrete instantiation over `𝔽_4`)**:
instantiation of `example5_multCoset_gf4` with `G = ⊤ ≤ 𝔽_4^*` and `u = 1`. -/
theorem example5_multCoset_gf4_concrete :
    let G : Subgroup (GaloisField 2 2)ˣ := ⊤
    let e := Fintype.equivFin G
    let α : Fin (Fintype.card G) → GaloisField 2 2 :=
      fun j ↦ ((e.symm j : (GaloisField 2 2)ˣ) : GaloisField 2 2)
    let V : Matrix (Fin 2) (Fin (Fintype.card G)) (GaloisField 2 2)ˣ :=
      Matrix.of fun i j ↦
        if i = 0 then 1
        else (e.symm j : (GaloisField 2 2)ˣ) ^ 2
    IsReverseSelfDual (hrsCode α V (Fintype.card G)) := by
  simpa using example5_multCoset_gf4 (⊤ : Subgroup (GaloisField 2 2)ˣ) rfl (fun _ ↦ 1)

/-- **Example 5 (Explicit multiplier specialization over `𝔽_4`)**:
there exists `ω ∈ 𝔽_4ˣ` with `ω^2 + ω + 1 = 0` such that for `u : ⊤ → 𝔽_4ˣ` given by
`(u_1, u_ω, u_{ω^2}) = (1, 1, ω)`, `HRS_3(𝔽_4^*, V, 2, 3)` is reverse self-dual. -/
theorem exists_example5_multCoset_gf4_explicit :
    ∃ ω : (GaloisField 2 2)ˣ,
      (ω : GaloisField 2 2) ^ 2 + (ω : GaloisField 2 2) + 1 = 0 ∧
      let G : Subgroup (GaloisField 2 2)ˣ := ⊤
      let e := Fintype.equivFin G
      let u : G → (GaloisField 2 2)ˣ :=
        fun g ↦ if (g : (GaloisField 2 2)ˣ) = ω ^ 2 then ω else 1
      let α : Fin (Fintype.card G) → GaloisField 2 2 :=
        fun j ↦ ((e.symm j : (GaloisField 2 2)ˣ) : GaloisField 2 2)
      let V : Matrix (Fin 2) (Fin (Fintype.card G)) (GaloisField 2 2)ˣ :=
        Matrix.of fun i j ↦
          if i = 0 then u (e.symm j)
          else (e.symm j : (GaloisField 2 2)ˣ) ^ 2 * (u (e.symm j))⁻¹
      u 1 = 1 ∧ u ⟨ω, Subgroup.mem_top ω⟩ = 1 ∧ u ⟨ω ^ 2, Subgroup.mem_top _⟩ = ω ∧
      IsReverseSelfDual (hrsCode α V 3) := by
  have hcardU : Nat.card (GaloisField 2 2)ˣ = 3 := by
    rw [Nat.card_units, GaloisField.card 2 2 (by decide)]; norm_num
  obtain ⟨ω, _, hω2, hω12, hmin⟩ := exists_order_three_unit hcardU
  let u : (⊤ : Subgroup (GaloisField 2 2)ˣ) → (GaloisField 2 2)ˣ :=
    fun g ↦ if (g : (GaloisField 2 2)ˣ) = ω ^ 2 then ω else 1
  have hcard : Fintype.card (⊤ : Subgroup (GaloisField 2 2)ˣ) = 3 := by
    rw [Fintype.card_eq_nat_card, Subgroup.card_top, hcardU]
  refine ⟨ω, hmin, ?_, ?_, ?_, ?_⟩
  · dsimp only [u]; simp [hω2.symm]
  · dsimp only [u]; simp [hω12]
  · dsimp only [u]; simp
  · have h := example5_multCoset_gf4 (⊤ : Subgroup (GaloisField 2 2)ˣ) rfl u
    dsimp only at h ⊢
    convert h using 2
    exact hcard.symm

end MultiplicativeSubgroupCoset

/-! ### Theorem 14 & Example 6: Multiplicative Subgroup with Zero (`s = 2`) -/

section MultiplicativeSubgroupWithZero

/-- Vanishing polynomial of `{0} ∪ β G` (`G ≤ F^*`, `|G| = r - 1`) is `H(x) = x^r - β^{r - 1} x`. -/
theorem nodalPoly_multCosetWithZero {F : Type*} [Field F] (G : Subgroup Fˣ) [Fintype G]
    (β : Fˣ) :
    let e := Fintype.equivFin (Option G)
    let α : Fin (Fintype.card (Option G)) → F := fun j ↦
      match e.symm j with
      | none => 0
      | some g => (β : F) * ((g : Fˣ) : F)
    nodalPoly α =
      Polynomial.X ^ (Fintype.card G + 1) -
        Polynomial.C ((β : F) ^ Fintype.card G) * Polynomial.X := by
  intro e α
  let d := Fintype.card G
  let gTerm : Option G → F[X] := fun x ↦
    Polynomial.X - Polynomial.C (match x with
      | none => 0
      | some g => (β : F) * ((g : Fˣ) : F))
  change (∏ j : Fin (Fintype.card (Option G)), gTerm (e.symm j)) = _
  rw [Equiv.prod_comp e.symm gTerm]
  dsimp only [gTerm]
  simp only [Fintype.prod_option]
  have hnone : Polynomial.X - Polynomial.C (0 : F) = Polynomial.X := by simp
  have hsome :
      (∏ g : G, (Polynomial.X - Polynomial.C ((β : F) * ((g : Fˣ) : F)))) =
        Polynomial.X ^ d - Polynomial.C ((β : F) ^ d) := by
    have h1 := nodalPoly_multCoset G β
    rw [nodalPoly, Equiv.prod_comp (Fintype.equivFin G).symm
      (fun g : G ↦ Polynomial.X - Polynomial.C ((β : F) * ((g : Fˣ) : F)))] at h1
    simpa [d] using h1
  rw [hnone, hsome, mul_sub, ← pow_succ']
  ring

/-- **Theorem 14 (Multiplicative subgroup with zero for `s = 2`)**:
let `G ≤ F^*` be a finite multiplicative subgroup of order `r - 1` with `p = char(F) ∣ r`,
`β, λ ∈ F^*`, and `u : Option G → F^*`. Setting `A = {0} ∪ β G` (`|A| = r`) and
`V = (u_α; λ u_α⁻¹)_{α ∈ A}`, the HRS code `HRS_r(A, V, 2, r)` is reverse self-dual. -/
theorem isReverseSelfDual_hrsCode_multCosetWithZero {F : Type*} [Field F]
    {p : ℕ} [CharP F p] (G : Subgroup Fˣ) [Fintype G]
    (hp_dvd : p ∣ Fintype.card G + 1) (β lam : Fˣ) (u : Option G → Fˣ) :
    let e := Fintype.equivFin (Option G)
    let r := Fintype.card (Option G)
    let α : Fin r → F := fun j ↦
      match e.symm j with
      | none => 0
      | some g => (β : F) * ((g : Fˣ) : F)
    let V : Matrix (Fin 2) (Fin r) Fˣ :=
      Matrix.of fun i j ↦ if i = 0 then u (e.symm j) else lam * (u (e.symm j))⁻¹
    IsReverseSelfDual (hrsCode α V r) := by
  intro e r α V
  have hr_eq : r = Fintype.card G + 1 := Fintype.card_option
  have hα : Function.Injective α := by
    intro j₁ j₂ h
    apply e.symm.injective
    dsimp only [α] at h
    rcases h₁ : e.symm j₁ with _ | g₁ <;> rcases h₂ : e.symm j₂ with _ | g₂
    · rfl
    · simp only [h₁, h₂] at h
      exact absurd h.symm (mul_ne_zero β.ne_zero g₂.1.ne_zero)
    · simp only [h₁, h₂] at h
      exact absurd h (mul_ne_zero β.ne_zero g₁.1.ne_zero)
    · simp only [h₁, h₂] at h
      exact congrArg some (Subtype.ext (Units.ext (mul_left_cancel₀ β.ne_zero h)))
  rw [isReverseSelfDual_hrsCode_two_iff hα V]
  have hr_char : (r : F) = 0 := (CharP.cast_eq_zero_iff F p r).mpr (hr_eq ▸ hp_dvd)
  have hH : nodalPoly α =
      Polynomial.X ^ r - Polynomial.C ((β : F) ^ (r - 1)) * Polynomial.X := by
    have h1 := nodalPoly_multCosetWithZero G β
    simpa [hr_eq] using h1
  have hH_deriv : (nodalPoly α).derivative = -Polynomial.C ((β : F) ^ (r - 1)) := by
    rw [hH, Polynomial.derivative_sub, Polynomial.derivative_X_pow, hr_char, map_zero, zero_mul,
      zero_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
  have hSm_high : ∀ m : ℕ, r ≤ m → m < 2 * r - 2 → lagrangeWeightedMoment α m = 0 := by
    intro m hm_ge hm_lt
    have hrec := lagrangeWeightedMoment_recurrence α hm_ge
    have hmid :
        (∑ i ∈ Finset.range r,
          (nodalPoly α).coeff i * lagrangeWeightedMoment α (m - r + i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < r := Finset.mem_range.mp hi
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [add_zero]
        simp [lagrangeWeightedMoment_eq_zero_of_lt hα (by omega : m - r < r - 1)]
      · rcases eq_or_ne i 1 with rfl | hi1
        · simp [lagrangeWeightedMoment_eq_zero_of_lt hα (by omega : m - r + 1 < r - 1)]
        · have hcoeff0 : (nodalPoly α).coeff i = 0 := by
            rw [hH, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
              ite_eq_right (fun h ↦ absurd h (by omega : i ≠ r)),
              Polynomial.coeff_C_mul, Polynomial.coeff_X,
              ite_eq_right (fun h ↦ absurd h hi1.symm), mul_zero, sub_zero]
          rw [hcoeff0, zero_mul]
    rw [hmid, add_zero] at hrec
    exact hrec
  intro m hm
  by_cases hmr1 : m = r - 1
  · subst hmr1
    have hm1 : (r - 1) + 1 = r := by omega
    rw [hm1, hr_char, zero_mul]
  · have hSm0 : lagrangeWeightedMoment α m = 0 := by
      rcases lt_trichotomy m (r - 1) with hlt | heq | hgt
      · exact lagrangeWeightedMoment_eq_zero_of_lt hα hlt
      · exact absurd heq hmr1
      · exact hSm_high m (by omega) hm
    have hsum_eq :
        (∑ j : Fin r, ((V 0 j : F) * (V 1 j : F)) * α j ^ m) =
          -(lam : F) * (β : F) ^ (r - 1) * lagrangeWeightedMoment α m := by
      rw [lagrangeWeightedMoment, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hv : (V 0 j : F) * (V 1 j : F) = (lam : F) := by
        dsimp only [V, Matrix.of_apply]
        simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), Units.val_mul,
          Units.val_inv_eq_inv_val]
        rw [mul_left_comm, mul_inv_cancel₀ (u _).ne_zero, mul_one]
      rw [hv, hH_deriv, Polynomial.eval_neg, Polynomial.eval_C, div_neg, mul_neg, neg_mul]
      field_simp [pow_ne_zero (r - 1) β.ne_zero]
    rw [hsum_eq, hSm0, mul_zero, mul_zero]

/-- **Example 6 (`𝔽_4`, `s = 2`, `k = 2`, `r = 2`)**:
over `𝔽_4 = GaloisField 2 2` with trivial subgroup `G = ⊥ ≤ 𝔽_4^*` (`|G| = 1`, `r = 2`, `2 ∣ 2`),
`β = 1`, `λ ∈ 𝔽_4^*`, `HRS_2({0, 1}, V, 2, 2)` is reverse self-dual. -/
theorem example6_multCosetWithZero_gf4 (lam : (GaloisField 2 2)ˣ)
    (u : Option (⊥ : Subgroup (GaloisField 2 2)ˣ) → (GaloisField 2 2)ˣ) :
    let G : Subgroup (GaloisField 2 2)ˣ := ⊥
    let e := Fintype.equivFin (Option G)
    let r := Fintype.card (Option G)
    let α : Fin r → GaloisField 2 2 := fun j ↦
      match e.symm j with
      | none => 0
      | some g => ((g : (GaloisField 2 2)ˣ) : GaloisField 2 2)
    let V : Matrix (Fin 2) (Fin r) (GaloisField 2 2)ˣ :=
      Matrix.of fun i j ↦ if i = 0 then u (e.symm j) else lam * (u (e.symm j))⁻¹
    IsReverseSelfDual (hrsCode α V r) := by
  have hcard : Fintype.card (⊥ : Subgroup (GaloisField 2 2)ˣ) = 1 :=
    Fintype.card_unique
  have hdvd : 2 ∣ Fintype.card (⊥ : Subgroup (GaloisField 2 2)ˣ) + 1 := by omega
  have hres := isReverseSelfDual_hrsCode_multCosetWithZero (F := GaloisField 2 2) (p := 2)
    ⊥ hdvd 1 lam u
  dsimp only at hres ⊢
  convert hres using 2
  ext j
  rcases (Fintype.equivFin (Option (⊥ : Subgroup (GaloisField 2 2)ˣ))).symm j with _ | g <;>
    simp

/-- **Example 6 (Concrete instantiation over `𝔽_4`)**:
there exists a non-identity unit `λ ∈ 𝔽_4^*` (`λ ≠ 1`) such that for `G = ⊥ ≤ 𝔽_4^*` and `u = 1`,
the code `HRS_2({0, 1}, V, 2, 2)` is reverse self-dual. -/
theorem example6_multCosetWithZero_gf4_concrete :
    ∃ lam : (GaloisField 2 2)ˣ, lam ≠ 1 ∧
      let G : Subgroup (GaloisField 2 2)ˣ := ⊥
      let e := Fintype.equivFin (Option G)
      let r := Fintype.card (Option G)
      let α : Fin r → GaloisField 2 2 := fun j ↦
        match e.symm j with
        | none => 0
        | some g => ((g : (GaloisField 2 2)ˣ) : GaloisField 2 2)
      let V : Matrix (Fin 2) (Fin r) (GaloisField 2 2)ˣ :=
        Matrix.of fun i _ ↦ if i = 0 then 1 else lam
      IsReverseSelfDual (hrsCode α V 2) := by
  obtain ⟨lam, hlam_ne, _⟩ := exists_order_three_unit (K := GaloisField 2 2) (by
    rw [Nat.card_units, GaloisField.card 2 2 (by decide)]; norm_num)
  refine ⟨lam, hlam_ne, ?_⟩
  have hcard : Fintype.card (Option (⊥ : Subgroup (GaloisField 2 2)ˣ)) = 2 := by
    rw [Fintype.card_option, Fintype.card_unique]
  have h := example6_multCosetWithZero_gf4 lam (fun _ ↦ 1)
  dsimp only at h ⊢
  simp only [inv_one, mul_one] at h
  convert h using 2
  exact hcard.symm

end MultiplicativeSubgroupWithZero

end Papers.arxiv_2607_19905
