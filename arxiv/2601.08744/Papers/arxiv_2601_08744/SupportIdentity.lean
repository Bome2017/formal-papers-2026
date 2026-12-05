module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nitin Kenjale and Anuradha S. Garge, "On the Algebraic Structure Underlying the Support Enumerators
of Linear Codes", arXiv:2601.08744 (v1), https://arxiv.org/abs/2601.08744. Original paper copyright
(c) 2026 Nitin Kenjale and Anuradha S. Garge, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_08744/README.md. -/

public import Papers.arxiv_2601_08744.SupportFramework
public import TauCeti.InformationTheory.Coding.Matrix

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# MacWilliams-Type Support Enumerator Identity and Self-Duality Criterion

This module formalizes Sections 3 and 4 of Nitin Kenjale and Anuradha S. Garge,
*On the Algebraic Structure Underlying the Support Enumerators of Linear Codes*
(`arXiv:2601.08744v1`, lines 305–425):

1. **Dual coordinate support distribution and normalized support ratios (Section 3, lines
   335–358)**: closed-form coordinate support distribution $S_i^\perp = S_i(C^\perp)$ of the
   Euclidean dual code (`natCard_field_mul_supportDistribution_euclideanDual`,
   `supportDistribution_euclideanDual_eq_ite_nat`, `supportDistribution_euclideanDual_eq_ite`) and
   the normalized coordinate ratios $S_i / |C|$ and $S_i^\perp / |C^\perp|$
   (`supportDistribution_div_natCard`, `supportDistribution_euclideanDual_div_natCard`).
2. **Coordinate partition analysis (Section 3, lines 359–380)**: proof that no standard basis vector
   $e_i$ can belong simultaneously to $C$ and $C^\perp$ since $e_i \cdot e_i^t = 1 \neq 0$
   (`dotProduct_single_one_self`, `not_single_mem_and_mem_euclideanDual`,
   `single_notMem_euclideanDual_of_mem`, `single_notMem_of_mem_euclideanDual`), and the exact
   coordinatewise sum $S_i / |C| + S_i^\perp / |C^\perp|$ across the partition of coordinates
   (`supportDistribution_div_natCard_add_euclideanDual`).
3. **Support enumerator identity (Theorem 3.1, lines 316–392)**: filtered coordinate
   monomial sums `unconstrainedCoordPoly` ($\sum_{\{i : e_i \notin C \cup C^\perp\}} z^i$) and
   `nonMemberCoordPoly` ($\sum_{\{i : e_i \notin C\}} z^i$), the MacWilliams-type support enumerator
   identity
   $$\frac{1}{|C|} S_C(z) + \frac{1}{|C^\perp|} S_{C^\perp}(z) =
     \frac{q - 1}{q} \left(\sum_{i=1}^n z^i + \sum_{\{i : e_i \notin C \cup C^\perp\}} z^i\right)$$
   (`supportEnumerator_identity`, `supportEnumerator_identity_sum`,
   `smul_supportEnumerator_identity`, `eval_supportEnumerator_identity`), and the reciprocal dual
   inversion formulas expressing $S_{C^\perp}(z)$ in terms of $S_C(z)$ and conversely
   (`supportEnumerator_euclideanDual_eq`, `supportEnumerator_eq_of_euclideanDual`).
4. **Necessary condition for self-duality (Theorem 4.1, lines 394–425)**: for a
   Euclidean self-dual code $C = C^\perp$ (`C.IsSelfDual`), derivation of
   $$\frac{1}{|C|} S_C(z) =
     \frac{q - 1}{2q} \left(\sum_{i=1}^n z^i + \sum_{\{i : e_i \notin C\}} z^i\right)$$
   (`two_mul_supportEnumerator_of_isSelfDual`, `supportEnumerator_of_isSelfDual`,
   `supportEnumerator_of_isSelfDual_sum`, `smul_supportEnumerator_of_isSelfDual`,
   `eval_supportEnumerator_of_isSelfDual`), together with the structural consequences that
   $e_i \notin C$ for all $i$ (`single_notMem_of_isSelfDual`),
   `nonMemberCoordPoly_eq_coordSumPoly_of_isSelfDual`, `supportDistribution_of_isSelfDual`, and
   `supportEnumerator_of_isSelfDual_eq_coordSumPoly`.
5. **Intended-domain non-vacuity witness**: `mixedPartitionCode` on `Fin 4 → ZMod 2` showing that
   all three nonempty coordinate classes $B$, $C$, and $D$ in Section 3 are jointly inhabited.

## Main declarations

* `Papers.arxiv_2601_08744.natCard_field_mul_supportDistribution_euclideanDual`,
  `Papers.arxiv_2601_08744.supportDistribution_euclideanDual_eq_ite_nat`,
  `Papers.arxiv_2601_08744.supportDistribution_euclideanDual_eq_ite`,
  `Papers.arxiv_2601_08744.supportDistribution_div_natCard`,
  `Papers.arxiv_2601_08744.supportDistribution_euclideanDual_div_natCard`.
* `Papers.arxiv_2601_08744.dotProduct_single_one_self`,
  `Papers.arxiv_2601_08744.not_single_mem_and_mem_euclideanDual`,
  `Papers.arxiv_2601_08744.single_notMem_euclideanDual_of_mem`,
  `Papers.arxiv_2601_08744.single_notMem_of_mem_euclideanDual`,
  `Papers.arxiv_2601_08744.supportDistribution_div_natCard_add_euclideanDual`.
* `Papers.arxiv_2601_08744.unconstrainedCoordPoly`,
  `Papers.arxiv_2601_08744.unconstrainedCoordPoly_def`,
  `Papers.arxiv_2601_08744.unconstrainedCoordPoly_eq_sum_ite`,
  `Papers.arxiv_2601_08744.eval_unconstrainedCoordPoly`,
  `Papers.arxiv_2601_08744.nonMemberCoordPoly`,
  `Papers.arxiv_2601_08744.nonMemberCoordPoly_def`,
  `Papers.arxiv_2601_08744.nonMemberCoordPoly_eq_sum_ite`,
  `Papers.arxiv_2601_08744.eval_nonMemberCoordPoly`.
* `Papers.arxiv_2601_08744.supportEnumerator_identity`,
  `Papers.arxiv_2601_08744.supportEnumerator_identity_sum`,
  `Papers.arxiv_2601_08744.smul_supportEnumerator_identity`,
  `Papers.arxiv_2601_08744.eval_supportEnumerator_identity`,
  `Papers.arxiv_2601_08744.supportEnumerator_euclideanDual_eq`,
  `Papers.arxiv_2601_08744.supportEnumerator_eq_of_euclideanDual`.
* `Papers.arxiv_2601_08744.supportEnumerator_euclideanDual_of_isSelfDual`,
  `Papers.arxiv_2601_08744.unconstrainedCoordPoly_of_isSelfDual`,
  `Papers.arxiv_2601_08744.two_mul_supportEnumerator_of_isSelfDual`,
  `Papers.arxiv_2601_08744.supportEnumerator_of_isSelfDual`,
  `Papers.arxiv_2601_08744.supportEnumerator_of_isSelfDual_sum`,
  `Papers.arxiv_2601_08744.smul_supportEnumerator_of_isSelfDual`,
  `Papers.arxiv_2601_08744.eval_supportEnumerator_of_isSelfDual`,
  `Papers.arxiv_2601_08744.single_notMem_of_isSelfDual`,
  `Papers.arxiv_2601_08744.nonMemberCoordPoly_eq_coordSumPoly_of_isSelfDual`,
  `Papers.arxiv_2601_08744.supportDistribution_of_isSelfDual`,
  `Papers.arxiv_2601_08744.supportEnumerator_of_isSelfDual_eq_coordSumPoly`.
* `Papers.arxiv_2601_08744.mixedPartitionCode`,
  `Papers.arxiv_2601_08744.mixedPartitionCode_def`,
  `Papers.arxiv_2601_08744.mixedPartitionCode_partition_witness`.

## Source correspondence

* Section 3 (`Support-Identity-Kenjale-Garge.tex`, lines 305–393):
  * Dual support distribution and normalized ratios (lines 335–358):
    `Papers.arxiv_2601_08744.supportDistribution_euclideanDual_eq_ite_nat`,
    `Papers.arxiv_2601_08744.supportDistribution_euclideanDual_eq_ite`,
    `Papers.arxiv_2601_08744.supportDistribution_div_natCard`,
    `Papers.arxiv_2601_08744.supportDistribution_euclideanDual_div_natCard`.
  * Four-way coordinate partition $A, B, C, D$ and Cases 1–3 (lines 359–380):
    `Papers.arxiv_2601_08744.not_single_mem_and_mem_euclideanDual`,
    `Papers.arxiv_2601_08744.single_notMem_euclideanDual_of_mem`,
    `Papers.arxiv_2601_08744.single_notMem_of_mem_euclideanDual`,
    `Papers.arxiv_2601_08744.supportDistribution_div_natCard_add_euclideanDual`.
  * Theorem 3.1 (Support Enumerator Identity, lines 316–323 & 381–393):
    `Papers.arxiv_2601_08744.unconstrainedCoordPoly`,
    `Papers.arxiv_2601_08744.supportEnumerator_identity`,
    `Papers.arxiv_2601_08744.supportEnumerator_identity_sum`,
    `Papers.arxiv_2601_08744.smul_supportEnumerator_identity`,
    `Papers.arxiv_2601_08744.eval_supportEnumerator_identity`,
    `Papers.arxiv_2601_08744.supportEnumerator_euclideanDual_eq`,
    `Papers.arxiv_2601_08744.supportEnumerator_eq_of_euclideanDual`.
* Section 4 (`Support-Identity-Kenjale-Garge.tex`, lines 394–425):
  * Self-dual code specialization (lines 397–419): `Submodule.IsSelfDual`,
    `Papers.arxiv_2601_08744.supportEnumerator_euclideanDual_of_isSelfDual`,
    `Papers.arxiv_2601_08744.unconstrainedCoordPoly_of_isSelfDual`,
    `Papers.arxiv_2601_08744.two_mul_supportEnumerator_of_isSelfDual`.
  * Theorem 4.1 (Necessary condition for Self-duality, lines 403–425):
    `Papers.arxiv_2601_08744.nonMemberCoordPoly`,
    `Papers.arxiv_2601_08744.supportEnumerator_of_isSelfDual`,
    `Papers.arxiv_2601_08744.supportEnumerator_of_isSelfDual_sum`,
    `Papers.arxiv_2601_08744.smul_supportEnumerator_of_isSelfDual`,
    `Papers.arxiv_2601_08744.eval_supportEnumerator_of_isSelfDual`,
    `Papers.arxiv_2601_08744.single_notMem_of_isSelfDual`,
    `Papers.arxiv_2601_08744.nonMemberCoordPoly_eq_coordSumPoly_of_isSelfDual`,
    `Papers.arxiv_2601_08744.supportDistribution_of_isSelfDual`,
    `Papers.arxiv_2601_08744.supportEnumerator_of_isSelfDual_eq_coordSumPoly`.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2601_08744

/-! ### Section 3: Dual support distribution, normalized ratios, and coordinate partition -/

section DualSupportDistribution

/-- Division-free coordinate support formula for the Euclidean dual $C^\perp$ of a linear code `C`
over a finite field `F`: $|F| \cdot S_i(C^\perp)$ vanishes if $e_i \in C$ and equals
$(|F| - 1)|C^\perp|$ otherwise. -/
theorem natCard_field_mul_supportDistribution_euclideanDual {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Finite F] (C : LinearCode F ι) (i : ι)
    [Decidable (Pi.single i (1 : F) ∈ C)] :
    Nat.card F * supportDistribution (C.euclideanDual : Set (ι → F)) i =
      if Pi.single i (1 : F) ∈ C then 0 else (Nat.card F - 1) * Nat.card C.euclideanDual := by
  classical
  have h := natCard_field_mul_supportDistribution C.euclideanDual i
  rw [Submodule.euclideanDual_euclideanDual] at h
  rw [h]
  congr 1

/-- Natural-number coordinate support formula for the Euclidean dual $C^\perp$ of a linear code `C`
over a finite field `F` (lines 335–343 of the source paper):
$$S_i^\perp = \begin{cases} 0 & \text{if } e_i \in C, \\
(|F| - 1)(|C^\perp| / |F|) & \text{otherwise.} \end{cases}$$ -/
theorem supportDistribution_euclideanDual_eq_ite_nat {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Finite F] (C : LinearCode F ι) (i : ι)
    [Decidable (Pi.single i (1 : F) ∈ C)] :
    supportDistribution (C.euclideanDual : Set (ι → F)) i =
      if Pi.single i (1 : F) ∈ C then
        0
      else
        (Nat.card F - 1) * (Nat.card C.euclideanDual / Nat.card F) := by
  classical
  have h := supportDistribution_eq_ite_nat C.euclideanDual i
  rw [Submodule.euclideanDual_euclideanDual] at h
  rw [h]
  congr 1

/-- Characteristic-zero field coordinate support formula for the Euclidean dual $C^\perp$ of a
linear code `C` over a finite field `F` (lines 335–343 of the source paper):
$$S_i^\perp = \begin{cases} 0 & \text{if } e_i \in C, \\
\frac{|F| - 1}{|F|} |C^\perp| & \text{otherwise.} \end{cases}$$ -/
theorem supportDistribution_euclideanDual_eq_ite {ι F K : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Finite F] [Field K] [CharZero K]
    (C : LinearCode F ι) (i : ι) [Decidable (Pi.single i (1 : F) ∈ C)] :
    (supportDistribution (C.euclideanDual : Set (ι → F)) i : K) =
      if Pi.single i (1 : F) ∈ C then
        0
      else
        ((Nat.card F : K) - 1) / (Nat.card F : K) * (Nat.card C.euclideanDual : K) := by
  classical
  have h := supportDistribution_eq_ite (K := K) C.euclideanDual i
  rw [Submodule.euclideanDual_euclideanDual] at h
  rw [h]
  congr 1

/-- Normalized coordinate support distribution $S_i(C) / |C|$ of a linear code `C` over a finite
field `F` (lines 347–351 of the source paper):
$$\frac{S_i}{|C|} = \begin{cases} 0 & \text{if } e_i \in C^\perp, \\
\frac{|F| - 1}{|F|} & \text{otherwise.} \end{cases}$$ -/
theorem supportDistribution_div_natCard {ι F K : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Finite F] [Field K] [CharZero K]
    (C : LinearCode F ι) (i : ι) [Decidable (Pi.single i (1 : F) ∈ C.euclideanDual)] :
    (supportDistribution (C : Set (ι → F)) i : K) / (Nat.card C : K) =
      if Pi.single i (1 : F) ∈ C.euclideanDual then
        0
      else
        ((Nat.card F : K) - 1) / (Nat.card F : K) := by
  rw [supportDistribution_eq_ite C i]
  have hC : (Nat.card C : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  split_ifs
  · exact zero_div _
  · exact mul_div_cancel_right₀ _ hC

/-- Normalized coordinate support distribution $S_i^\perp / |C^\perp|$ of the Euclidean dual code
$C^\perp$ over a finite field `F` (lines 353–357 of the source paper):
$$\frac{S_i^\perp}{|C^\perp|} = \begin{cases} 0 & \text{if } e_i \in C, \\
\frac{|F| - 1}{|F|} & \text{otherwise.} \end{cases}$$ -/
theorem supportDistribution_euclideanDual_div_natCard {ι F K : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Finite F] [Field K] [CharZero K]
    (C : LinearCode F ι) (i : ι) [Decidable (Pi.single i (1 : F) ∈ C)] :
    (supportDistribution (C.euclideanDual : Set (ι → F)) i : K) /
        (Nat.card C.euclideanDual : K) =
      if Pi.single i (1 : F) ∈ C then
        0
      else
        ((Nat.card F : K) - 1) / (Nat.card F : K) := by
  classical
  have h := supportDistribution_div_natCard (K := K) C.euclideanDual i
  rw [Submodule.euclideanDual_euclideanDual] at h
  rw [h]
  congr 1

/-- The Euclidean dot product of a standard basis vector `Pi.single i 1` with itself is `1`. -/
theorem dotProduct_single_one_self {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (i : ι) :
    Pi.single i (1 : R) ⬝ᵥ Pi.single i (1 : R) = 1 := by
  simp

/-- **Impossibility of Case 1** ($A = \{i : e_i \in C \cap C^\perp\} = \emptyset$, line 366 of the
source paper): over any nontrivial semiring `R`, the standard basis vector `Pi.single i 1` cannot
lie in both `C` and `C.euclideanDual` because `Pi.single i 1 ⬝ᵥ Pi.single i 1 = 1 ≠ 0`. -/
theorem not_single_mem_and_mem_euclideanDual {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [Nontrivial R] (C : LinearCode R ι) (i : ι) :
    ¬ (Pi.single i (1 : R) ∈ C ∧ Pi.single i (1 : R) ∈ C.euclideanDual) := by
  rintro ⟨hC, hCd⟩
  have hdot := Submodule.mem_euclideanDual.mp hCd (Pi.single i (1 : R)) hC
  rw [dotProduct_single_one_self] at hdot
  exact one_ne_zero hdot

/-- If the standard basis vector `Pi.single i 1` lies in `C`, then it does not lie in
`C.euclideanDual`. -/
theorem single_notMem_euclideanDual_of_mem {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [Nontrivial R] {C : LinearCode R ι} {i : ι}
    (h : Pi.single i (1 : R) ∈ C) :
    Pi.single i (1 : R) ∉ C.euclideanDual :=
  fun h' ↦ not_single_mem_and_mem_euclideanDual C i ⟨h, h'⟩

/-- If the standard basis vector `Pi.single i 1` lies in `C.euclideanDual`, then it does not lie in
`C`. -/
theorem single_notMem_of_mem_euclideanDual {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [Nontrivial R] {C : LinearCode R ι} {i : ι}
    (h : Pi.single i (1 : R) ∈ C.euclideanDual) :
    Pi.single i (1 : R) ∉ C :=
  fun h' ↦ not_single_mem_and_mem_euclideanDual C i ⟨h', h⟩

/-- **Coordinatewise normalized support sum** across the partition $B \cup C \cup D$ (lines 367–375
of the source paper): for each coordinate `i : ι`,
$$\frac{S_i}{|C|} + \frac{S_i^\perp}{|C^\perp|} =
  \frac{|F| - 1}{|F|} \left(1 + \mathbf{1}_{e_i \notin C \cup C^\perp}\right).$$ -/
theorem supportDistribution_div_natCard_add_euclideanDual {ι F K : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Finite F] [Field K] [CharZero K]
    (C : LinearCode F ι) (i : ι)
    [Decidable (Pi.single i (1 : F) ∉ (C : Set (ι → F)) ∪ (C.euclideanDual : Set (ι → F)))] :
    (supportDistribution (C : Set (ι → F)) i : K) / (Nat.card C : K) +
        (supportDistribution (C.euclideanDual : Set (ι → F)) i : K) /
          (Nat.card C.euclideanDual : K) =
      ((Nat.card F : K) - 1) / (Nat.card F : K) *
        (1 + if Pi.single i (1 : F) ∉
          (C : Set (ι → F)) ∪ (C.euclideanDual : Set (ι → F)) then 1 else 0) := by
  classical
  rw [supportDistribution_div_natCard, supportDistribution_euclideanDual_div_natCard]
  by_cases hC : Pi.single i (1 : F) ∈ C
  · have hCd : Pi.single i (1 : F) ∉ C.euclideanDual := single_notMem_euclideanDual_of_mem hC
    simp only [hC, hCd, Set.mem_union, SetLike.mem_coe, true_or, not_true_eq_false, ↓reduceIte]
    ring
  · by_cases hCd : Pi.single i (1 : F) ∈ C.euclideanDual
    · simp only [hC, hCd, Set.mem_union, SetLike.mem_coe, or_true, not_true_eq_false, ↓reduceIte]
      ring
    · simp only [hC, hCd, Set.mem_union, SetLike.mem_coe, or_self, not_false_eq_true, ↓reduceIte]
      ring

end DualSupportDistribution

/-! ### Section 3: Filtered coordinate monomial sums and the Support Enumerator Identity -/

section SupportEnumeratorIdentity

/-- The unconstrained coordinate monomial sum polynomial
$\sum_{\{i : e_i \notin C \cup C^\perp\}} z^i$ over `R` on `Fin n`, summing $z^{i+1}$ over all
coordinates `i : Fin n` for which the standard basis vector `Pi.single i 1` belongs neither to `C`
nor to `C.euclideanDual`. -/
noncomputable def unconstrainedCoordPoly {n : ℕ} {F : Type*} [Field F]
    (R : Type*) [Semiring R] (C : LinearCode F (Fin n)) : Polynomial R :=
  have := Classical.decPred fun i : Fin n ↦
    Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) ∪ (C.euclideanDual : Set (Fin n → F))
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
      Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) ∪ (C.euclideanDual : Set (Fin n → F))),
    Polynomial.X ^ (i.val + 1)

/-- Definitional filter-sum expansion of `Papers.arxiv_2601_08744.unconstrainedCoordPoly`. -/
theorem unconstrainedCoordPoly_def {n : ℕ} {F : Type*} [Field F]
    (R : Type*) [Semiring R] (C : LinearCode F (Fin n))
    [DecidablePred (fun i : Fin n ↦
      Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) ∪ (C.euclideanDual : Set (Fin n → F)))] :
    unconstrainedCoordPoly R C =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
          Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) ∪ (C.euclideanDual : Set (Fin n → F))),
        Polynomial.X ^ (i.val + 1) := by
  unfold unconstrainedCoordPoly
  convert rfl

/-- Indicator-sum expansion of `Papers.arxiv_2601_08744.unconstrainedCoordPoly` over `Fin n`. -/
theorem unconstrainedCoordPoly_eq_sum_ite {n : ℕ} {F : Type*} [Field F]
    (R : Type*) [Semiring R] (C : LinearCode F (Fin n))
    [DecidablePred (fun i : Fin n ↦
      Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) ∪ (C.euclideanDual : Set (Fin n → F)))] :
    unconstrainedCoordPoly R C =
      ∑ i : Fin n,
        if Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) ∪ (C.euclideanDual : Set (Fin n → F)) then
          Polynomial.X ^ (i.val + 1)
        else 0 := by
  rw [unconstrainedCoordPoly_def, Finset.sum_filter]

/-- Evaluating `unconstrainedCoordPoly R C` at `z : R` yields
$\sum_{\{i : e_i \notin C \cup C^\perp\}} z^{i+1}$. -/
theorem eval_unconstrainedCoordPoly {n : ℕ} {F : Type*} [Field F]
    (R : Type*) [Semiring R] (C : LinearCode F (Fin n)) (z : R)
    [DecidablePred (fun i : Fin n ↦
      Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) ∪ (C.euclideanDual : Set (Fin n → F)))] :
    (unconstrainedCoordPoly R C).eval z =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
          Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) ∪ (C.euclideanDual : Set (Fin n → F))),
        z ^ (i.val + 1) := by
  rw [unconstrainedCoordPoly_def, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_X_pow]

/-- The non-member coordinate monomial sum polynomial $\sum_{\{i : e_i \notin C\}} z^i$ over `R` on
`Fin n`, summing $z^{i+1}$ over all coordinates `i : Fin n` for which `Pi.single i 1 ∉ C`. -/
noncomputable def nonMemberCoordPoly {n : ℕ} {F : Type*} [Field F]
    (R : Type*) [Semiring R] (C : LinearCode F (Fin n)) : Polynomial R :=
  have := Classical.decPred fun i : Fin n ↦ Pi.single i (1 : F) ∉ (C : Set (Fin n → F))
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ Pi.single i (1 : F) ∉ (C : Set (Fin n → F))),
    Polynomial.X ^ (i.val + 1)

/-- Definitional filter-sum expansion of `Papers.arxiv_2601_08744.nonMemberCoordPoly`. -/
theorem nonMemberCoordPoly_def {n : ℕ} {F : Type*} [Field F]
    (R : Type*) [Semiring R] (C : LinearCode F (Fin n))
    [DecidablePred (fun i : Fin n ↦ Pi.single i (1 : F) ∉ (C : Set (Fin n → F)))] :
    nonMemberCoordPoly R C =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ Pi.single i (1 : F) ∉ (C : Set (Fin n → F))),
        Polynomial.X ^ (i.val + 1) := by
  unfold nonMemberCoordPoly
  convert rfl

/-- Indicator-sum expansion of `Papers.arxiv_2601_08744.nonMemberCoordPoly` over `Fin n`. -/
theorem nonMemberCoordPoly_eq_sum_ite {n : ℕ} {F : Type*} [Field F]
    (R : Type*) [Semiring R] (C : LinearCode F (Fin n))
    [DecidablePred (fun i : Fin n ↦ Pi.single i (1 : F) ∉ (C : Set (Fin n → F)))] :
    nonMemberCoordPoly R C =
      ∑ i : Fin n,
        if Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) then
          Polynomial.X ^ (i.val + 1)
        else 0 := by
  rw [nonMemberCoordPoly_def, Finset.sum_filter]

/-- Evaluating `nonMemberCoordPoly R C` at `z : R` yields
$\sum_{\{i : e_i \notin C\}} z^{i+1}$. -/
theorem eval_nonMemberCoordPoly {n : ℕ} {F : Type*} [Field F]
    (R : Type*) [Semiring R] (C : LinearCode F (Fin n)) (z : R)
    [DecidablePred (fun i : Fin n ↦ Pi.single i (1 : F) ∉ (C : Set (Fin n → F)))] :
    (nonMemberCoordPoly R C).eval z =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ Pi.single i (1 : F) ∉ (C : Set (Fin n → F))),
        z ^ (i.val + 1) := by
  rw [nonMemberCoordPoly_def, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_X_pow]

/-- **The Support Enumerator Identity** (Theorem 3.1, lines 316–323 & 387–390):
for any linear code `C : LinearCode F (Fin n)` over a finite field `F` and any characteristic-zero
coefficient field `K`,
$$\frac{1}{|C|} S_C(z) + \frac{1}{|C^\perp|} S_{C^\perp}(z) =
  \frac{|F| - 1}{|F|} \left(\sum_{i=1}^n z^i +
    \sum_{\{i : e_i \notin C \cup C^\perp\}} z^i\right).$$ -/
theorem supportEnumerator_identity {n : ℕ} {F : Type*} [Field F] [Finite F]
    (K : Type*) [Field K] [CharZero K] (C : LinearCode F (Fin n)) :
    Polynomial.C (Nat.card C : K)⁻¹ * supportEnumerator K (C : Set (Fin n → F)) +
        Polynomial.C (Nat.card C.euclideanDual : K)⁻¹ *
          supportEnumerator K (C.euclideanDual : Set (Fin n → F)) =
      Polynomial.C (((Nat.card F : K) - 1) / (Nat.card F : K)) *
        (coordSumPoly K n + unconstrainedCoordPoly K C) := by
  classical
  rw [supportEnumerator_def, supportEnumerator_def, coordSumPoly_def,
    unconstrainedCoordPoly_eq_sum_ite, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm :
      Polynomial.C (Nat.card C : K)⁻¹ *
          (Polynomial.C (supportDistribution (C : Set (Fin n → F)) i : K) *
            Polynomial.X ^ (i.val + 1)) +
        Polynomial.C (Nat.card C.euclideanDual : K)⁻¹ *
          (Polynomial.C (supportDistribution (C.euclideanDual : Set (Fin n → F)) i : K) *
            Polynomial.X ^ (i.val + 1)) =
      Polynomial.C
          ((supportDistribution (C : Set (Fin n → F)) i : K) / (Nat.card C : K) +
            (supportDistribution (C.euclideanDual : Set (Fin n → F)) i : K) /
              (Nat.card C.euclideanDual : K)) *
        Polynomial.X ^ (i.val + 1) := by
    simp only [div_eq_inv_mul, map_add, map_mul]
    ring
  rw [hterm, supportDistribution_div_natCard_add_euclideanDual C i]
  split_ifs
  · simp only [map_mul, map_add, map_one, map_zero]
    ring
  · simp only [map_mul, map_add, map_one]
    ring

/-- Explicit expanded-sum form of the **Support Enumerator Identity** (Theorem 3.1,
lines 319–322). -/
theorem supportEnumerator_identity_sum {n : ℕ} {F : Type*} [Field F] [Finite F]
    (K : Type*) [Field K] [CharZero K] (C : LinearCode F (Fin n))
    [DecidablePred (fun i : Fin n ↦
      Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) ∪ (C.euclideanDual : Set (Fin n → F)))] :
    Polynomial.C (Nat.card C : K)⁻¹ * supportEnumerator K (C : Set (Fin n → F)) +
        Polynomial.C (Nat.card C.euclideanDual : K)⁻¹ *
          supportEnumerator K (C.euclideanDual : Set (Fin n → F)) =
      Polynomial.C (((Nat.card F : K) - 1) / (Nat.card F : K)) *
        ((∑ i : Fin n, Polynomial.X ^ (i.val + 1)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
              Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) ∪ (C.euclideanDual : Set (Fin n → F))),
            Polynomial.X ^ (i.val + 1)) := by
  rw [← coordSumPoly_def, ← unconstrainedCoordPoly_def, supportEnumerator_identity]

/-- Scalar-multiplication (`•`) form of the **Support Enumerator Identity** (Theorem 3.1). -/
theorem smul_supportEnumerator_identity {n : ℕ} {F : Type*} [Field F] [Finite F]
    (K : Type*) [Field K] [CharZero K] (C : LinearCode F (Fin n)) :
    (Nat.card C : K)⁻¹ • supportEnumerator K (C : Set (Fin n → F)) +
        (Nat.card C.euclideanDual : K)⁻¹ •
          supportEnumerator K (C.euclideanDual : Set (Fin n → F)) =
      (((Nat.card F : K) - 1) / (Nat.card F : K)) •
        (coordSumPoly K n + unconstrainedCoordPoly K C) := by
  simp_rw [← Polynomial.C_mul']
  exact supportEnumerator_identity K C

/-- Pointwise evaluated form of the **Support Enumerator Identity** (Theorem 3.1)
at any `z : K`. -/
theorem eval_supportEnumerator_identity {n : ℕ} {F : Type*} [Field F] [Finite F]
    {K : Type*} [Field K] [CharZero K] (C : LinearCode F (Fin n)) (z : K)
    [DecidablePred (fun i : Fin n ↦
      Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) ∪ (C.euclideanDual : Set (Fin n → F)))] :
    (Nat.card C : K)⁻¹ * (supportEnumerator K (C : Set (Fin n → F))).eval z +
        (Nat.card C.euclideanDual : K)⁻¹ *
          (supportEnumerator K (C.euclideanDual : Set (Fin n → F))).eval z =
      ((Nat.card F : K) - 1) / (Nat.card F : K) *
        ((∑ i : Fin n, z ^ (i.val + 1)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
              Pi.single i (1 : F) ∉ (C : Set (Fin n → F)) ∪ (C.euclideanDual : Set (Fin n → F))),
            z ^ (i.val + 1)) := by
  have h := congrArg (Polynomial.eval z) (supportEnumerator_identity K C)
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    eval_coordSumPoly, eval_unconstrainedCoordPoly] using h

/-- Dual support enumerator inversion formula (Section 3, line 392): expressing $S_{C^\perp}(z)$ in
terms of $S_C(z)$. -/
theorem supportEnumerator_euclideanDual_eq {n : ℕ} {F : Type*} [Field F] [Finite F]
    (K : Type*) [Field K] [CharZero K] (C : LinearCode F (Fin n)) :
    supportEnumerator K (C.euclideanDual : Set (Fin n → F)) =
      Polynomial.C (Nat.card C.euclideanDual : K) *
        (Polynomial.C (((Nat.card F : K) - 1) / (Nat.card F : K)) *
            (coordSumPoly K n + unconstrainedCoordPoly K C) -
          Polynomial.C (Nat.card C : K)⁻¹ * supportEnumerator K (C : Set (Fin n → F))) := by
  have h := eq_sub_of_add_eq' (supportEnumerator_identity K C)
  have hCd : (Nat.card C.euclideanDual : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmul := congrArg (Polynomial.C (Nat.card C.euclideanDual : K) * ·) h
  rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hCd, Polynomial.C_1, one_mul] at hmul
  exact hmul

/-- Converse support enumerator inversion formula (Section 3, line 392): expressing $S_C(z)$ in
terms of $S_{C^\perp}(z)$. -/
theorem supportEnumerator_eq_of_euclideanDual {n : ℕ} {F : Type*} [Field F] [Finite F]
    (K : Type*) [Field K] [CharZero K] (C : LinearCode F (Fin n)) :
    supportEnumerator K (C : Set (Fin n → F)) =
      Polynomial.C (Nat.card C : K) *
        (Polynomial.C (((Nat.card F : K) - 1) / (Nat.card F : K)) *
            (coordSumPoly K n + unconstrainedCoordPoly K C) -
          Polynomial.C (Nat.card C.euclideanDual : K)⁻¹ *
            supportEnumerator K (C.euclideanDual : Set (Fin n → F))) := by
  have h := eq_sub_of_add_eq (supportEnumerator_identity K C)
  have hC : (Nat.card C : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmul := congrArg (Polynomial.C (Nat.card C : K) * ·) h
  rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hC, Polynomial.C_1, one_mul] at hmul
  exact hmul

end SupportEnumeratorIdentity

/-! ### Section 4: Necessary condition for Self-Duality (Theorem 4.1) -/

section SelfDualCriterion

/-- For a Euclidean self-dual code `C` (`C.IsSelfDual`, i.e., $C = C^\perp$, lines 397–399 & 410 of
the source paper), the support enumerator of $C^\perp$ equals the support enumerator of $C$. -/
theorem supportEnumerator_euclideanDual_of_isSelfDual {n : ℕ} {F : Type*} [Field F]
    (R : Type*) [Semiring R] {C : LinearCode F (Fin n)} (hC : C.IsSelfDual) :
    supportEnumerator R (C.euclideanDual : Set (Fin n → F)) =
      supportEnumerator R (C : Set (Fin n → F)) := by
  rw [hC.euclideanDual_eq]

/-- For a Euclidean self-dual code `C`, $C \cup C^\perp = C$ (line 410 of the source paper), so
`unconstrainedCoordPoly R C` reduces to `nonMemberCoordPoly R C`. -/
theorem unconstrainedCoordPoly_of_isSelfDual {n : ℕ} {F : Type*} [Field F]
    (R : Type*) [Semiring R] {C : LinearCode F (Fin n)} (hC : C.IsSelfDual) :
    unconstrainedCoordPoly R C = nonMemberCoordPoly R C := by
  classical
  rw [unconstrainedCoordPoly_def, nonMemberCoordPoly_def]
  congr 1
  ext i
  simp [hC.euclideanDual_eq]

/-- Intermediate doubled equation in the proof of the self-duality criterion (line 418 of the source
paper): for a self-dual linear code `C`,
$$\frac{2}{|C|} S_C(z) =
  \frac{|F| - 1}{|F|} \left(\sum_{i=1}^n z^i + \sum_{\{i : e_i \notin C\}} z^i\right).$$ -/
theorem two_mul_supportEnumerator_of_isSelfDual {n : ℕ} {F : Type*} [Field F] [Finite F]
    (K : Type*) [Field K] [CharZero K] {C : LinearCode F (Fin n)} (hC : C.IsSelfDual) :
    Polynomial.C (2 / (Nat.card C : K)) * supportEnumerator K (C : Set (Fin n → F)) =
      Polynomial.C (((Nat.card F : K) - 1) / (Nat.card F : K)) *
        (coordSumPoly K n + nonMemberCoordPoly K C) := by
  have hid := supportEnumerator_identity K C
  rw [hC.euclideanDual_eq, unconstrainedCoordPoly_of_isSelfDual K hC, ← add_mul,
    ← Polynomial.C_add, ← two_mul, ← div_eq_mul_inv] at hid
  exact hid

/-- **Necessary condition for Self-duality** (Theorem 4.1, lines 403–408 &
421–424): if a linear code `C : LinearCode F (Fin n)` over a finite field `F` is Euclidean
self-dual (`hC : C.IsSelfDual`), then over any characteristic-zero field `K`,
$$\frac{1}{|C|} S_C(z) =
  \frac{|F| - 1}{2 |F|} \left(\sum_{i=1}^n z^i + \sum_{\{i : e_i \notin C\}} z^i\right).$$ -/
theorem supportEnumerator_of_isSelfDual {n : ℕ} {F : Type*} [Field F] [Finite F]
    (K : Type*) [Field K] [CharZero K] {C : LinearCode F (Fin n)} (hC : C.IsSelfDual) :
    Polynomial.C (Nat.card C : K)⁻¹ * supportEnumerator K (C : Set (Fin n → F)) =
      Polynomial.C (((Nat.card F : K) - 1) / (2 * (Nat.card F : K))) *
        (coordSumPoly K n + nonMemberCoordPoly K C) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h := congrArg (Polynomial.C (2 : K)⁻¹ * ·) (two_mul_supportEnumerator_of_isSelfDual K hC)
  have hleft :
      Polynomial.C (2 : K)⁻¹ * (Polynomial.C (2 / (Nat.card C : K)) *
        supportEnumerator K (C : Set (Fin n → F))) =
      Polynomial.C (Nat.card C : K)⁻¹ * supportEnumerator K (C : Set (Fin n → F)) := by
    rw [← mul_assoc, ← Polynomial.C_mul, div_eq_mul_inv, inv_mul_cancel_left₀ h2]
  have hright :
      Polynomial.C (2 : K)⁻¹ *
        (Polynomial.C (((Nat.card F : K) - 1) / (Nat.card F : K)) *
          (coordSumPoly K n + nonMemberCoordPoly K C)) =
      Polynomial.C (((Nat.card F : K) - 1) / (2 * (Nat.card F : K))) *
        (coordSumPoly K n + nonMemberCoordPoly K C) := by
    rw [← mul_assoc, ← Polynomial.C_mul]
    congr 2
    ring
  rw [hleft, hright] at h
  exact h

/-- Explicit expanded-sum form of the **Necessary condition for Self-duality** (Theorem 4.1,
lines 406 & 422). -/
theorem supportEnumerator_of_isSelfDual_sum {n : ℕ} {F : Type*} [Field F] [Finite F]
    (K : Type*) [Field K] [CharZero K] {C : LinearCode F (Fin n)} (hC : C.IsSelfDual)
    [DecidablePred (fun i : Fin n ↦ Pi.single i (1 : F) ∉ (C : Set (Fin n → F)))] :
    Polynomial.C (Nat.card C : K)⁻¹ * supportEnumerator K (C : Set (Fin n → F)) =
      Polynomial.C (((Nat.card F : K) - 1) / (2 * (Nat.card F : K))) *
        ((∑ i : Fin n, Polynomial.X ^ (i.val + 1)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ Pi.single i (1 : F) ∉ (C : Set (Fin n → F))),
            Polynomial.X ^ (i.val + 1)) := by
  rw [← coordSumPoly_def, ← nonMemberCoordPoly_def, supportEnumerator_of_isSelfDual K hC]

/-- Scalar-multiplication (`•`) form of the **Necessary condition for Self-duality**
(Theorem 4.1). -/
theorem smul_supportEnumerator_of_isSelfDual {n : ℕ} {F : Type*} [Field F] [Finite F]
    (K : Type*) [Field K] [CharZero K] {C : LinearCode F (Fin n)} (hC : C.IsSelfDual) :
    (Nat.card C : K)⁻¹ • supportEnumerator K (C : Set (Fin n → F)) =
      (((Nat.card F : K) - 1) / (2 * (Nat.card F : K))) •
        (coordSumPoly K n + nonMemberCoordPoly K C) := by
  simp_rw [← Polynomial.C_mul']
  exact supportEnumerator_of_isSelfDual K hC

/-- Pointwise evaluated form of the **Necessary condition for Self-duality** (Theorem 4.1)
at any `z : K`. -/
theorem eval_supportEnumerator_of_isSelfDual {n : ℕ} {F : Type*} [Field F] [Finite F]
    {K : Type*} [Field K] [CharZero K] {C : LinearCode F (Fin n)} (hC : C.IsSelfDual) (z : K)
    [DecidablePred (fun i : Fin n ↦ Pi.single i (1 : F) ∉ (C : Set (Fin n → F)))] :
    (Nat.card C : K)⁻¹ * (supportEnumerator K (C : Set (Fin n → F))).eval z =
      ((Nat.card F : K) - 1) / (2 * (Nat.card F : K)) *
        ((∑ i : Fin n, z ^ (i.val + 1)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ Pi.single i (1 : F) ∉ (C : Set (Fin n → F))),
            z ^ (i.val + 1)) := by
  have h := congrArg (Polynomial.eval z) (supportEnumerator_of_isSelfDual K hC)
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    eval_coordSumPoly, eval_nonMemberCoordPoly] using h

/-- No standard basis vector `Pi.single i 1` can belong to a self-orthogonal (and in particular,
self-dual) linear code `C` over a nontrivial commutative semiring `R`. -/
theorem single_notMem_of_isSelfDual {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [Nontrivial R] {C : LinearCode R ι} (hC : C.IsSelfDual) (i : ι) :
    Pi.single i (1 : R) ∉ C :=
  fun hi ↦ not_single_mem_and_mem_euclideanDual C i ⟨hi, hC.isSelfOrthogonal.le_euclideanDual hi⟩

/-- For any self-dual code `C : LinearCode F (Fin n)`, every coordinate satisfies $e_i \notin C$,
so `nonMemberCoordPoly R C` equals `coordSumPoly R n`. -/
theorem nonMemberCoordPoly_eq_coordSumPoly_of_isSelfDual {n : ℕ} {F : Type*} [Field F]
    (R : Type*) [Semiring R] {C : LinearCode F (Fin n)} (hC : C.IsSelfDual) :
    nonMemberCoordPoly R C = coordSumPoly R n := by
  classical
  rw [nonMemberCoordPoly_def, coordSumPoly_def]
  congr 1
  ext i
  simp [single_notMem_of_isSelfDual hC i]

/-- Every coordinate `i : ι` of a self-dual linear code `C` over a finite field `F` has support
distribution $S_i(C) = \frac{|F| - 1}{|F|} |C|$. -/
theorem supportDistribution_of_isSelfDual {ι F K : Type*} [Fintype ι]
    [Field F] [Finite F] [Field K] [CharZero K] {C : LinearCode F ι} (hC : C.IsSelfDual) (i : ι) :
    (supportDistribution (C : Set (ι → F)) i : K) =
      ((Nat.card F : K) - 1) / (Nat.card F : K) * (Nat.card C : K) := by
  classical
  have hnot : Pi.single i (1 : F) ∉ C.euclideanDual := by
    rw [hC.euclideanDual_eq]
    exact single_notMem_of_isSelfDual hC i
  rw [supportDistribution_eq_ite C i]
  simp only [hnot, ↓reduceIte]

/-- Simplified support enumerator formula for a self-dual linear code `C : LinearCode F (Fin n)`:
$$\frac{1}{|C|} S_C(z) = \frac{|F| - 1}{|F|} \sum_{i=1}^n z^i.$$ -/
theorem supportEnumerator_of_isSelfDual_eq_coordSumPoly {n : ℕ} {F : Type*} [Field F] [Finite F]
    (K : Type*) [Field K] [CharZero K] {C : LinearCode F (Fin n)} (hC : C.IsSelfDual) :
    Polynomial.C (Nat.card C : K)⁻¹ * supportEnumerator K (C : Set (Fin n → F)) =
      Polynomial.C (((Nat.card F : K) - 1) / (Nat.card F : K)) * coordSumPoly K n := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [supportEnumerator_of_isSelfDual K hC, nonMemberCoordPoly_eq_coordSumPoly_of_isSelfDual K hC,
    ← two_mul (coordSumPoly K n), ← map_ofNat Polynomial.C 2, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  rw [div_mul_eq_mul_div, mul_comm _ (2 : K), mul_div_mul_left _ _ h2]

end SelfDualCriterion

/-! ### Non-vacuity witness with nonempty partition classes $B$, $C$, and $D$ -/

section MixedPartitionWitness

/-- Concrete binary linear code `C ⊆ 𝔽₂⁴` generated by `1000` and `0011`, witnessing that the
three nonempty coordinate partition classes $B = \{0\}$, $C = \{1\}$, and $D = \{2, 3\}$ of
Section 3 are simultaneously inhabited. -/
noncomputable def mixedPartitionCode : LinearCode (ZMod 2) (Fin 4) :=
  (Matrix.of ![![(1 : ZMod 2), 0, 0, 0], ![0, 0, 1, 1]]).generatedBy

/-- Definitional expansion of `Papers.arxiv_2601_08744.mixedPartitionCode`. -/
theorem mixedPartitionCode_def :
    mixedPartitionCode = (Matrix.of ![![(1 : ZMod 2), 0, 0, 0], ![0, 0, 1, 1]]).generatedBy := by
  rfl

/-- Intended-domain non-vacuity witness for the coordinate partition $B \sqcup C \sqcup D$: in
`mixedPartitionCode`, $e_0 \in C \setminus C^\perp$, $e_1 \in C^\perp \setminus C$, and
$e_2, e_3 \notin C \cup C^\perp$, with `unconstrainedCoordPoly ℚ mixedPartitionCode = X^3 + X^4`. -/
theorem mixedPartitionCode_partition_witness :
    (Pi.single (0 : Fin 4) (1 : ZMod 2) ∈ mixedPartitionCode ∧
        Pi.single (0 : Fin 4) (1 : ZMod 2) ∉ mixedPartitionCode.euclideanDual) ∧
      (Pi.single (1 : Fin 4) (1 : ZMod 2) ∈ mixedPartitionCode.euclideanDual ∧
        Pi.single (1 : Fin 4) (1 : ZMod 2) ∉ mixedPartitionCode) ∧
      (Pi.single (2 : Fin 4) (1 : ZMod 2) ∉ mixedPartitionCode ∧
        Pi.single (2 : Fin 4) (1 : ZMod 2) ∉ mixedPartitionCode.euclideanDual) ∧
      (Pi.single (3 : Fin 4) (1 : ZMod 2) ∉ mixedPartitionCode ∧
        Pi.single (3 : Fin 4) (1 : ZMod 2) ∉ mixedPartitionCode.euclideanDual) ∧
      unconstrainedCoordPoly ℚ mixedPartitionCode = Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  have he0 : Pi.single (0 : Fin 4) (1 : ZMod 2) ∈ mixedPartitionCode := by
    rw [mixedPartitionCode_def, Matrix.mem_generatedBy_iff]
    refine ⟨![1, 0], ?_⟩
    decide
  have he0d : Pi.single (0 : Fin 4) (1 : ZMod 2) ∉ mixedPartitionCode.euclideanDual :=
    single_notMem_euclideanDual_of_mem he0
  have he1d : Pi.single (1 : Fin 4) (1 : ZMod 2) ∈ mixedPartitionCode.euclideanDual := by
    rw [mixedPartitionCode_def, ← Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Matrix.mem_checkedBy_iff]
    decide
  have he1 : Pi.single (1 : Fin 4) (1 : ZMod 2) ∉ mixedPartitionCode :=
    single_notMem_of_mem_euclideanDual he1d
  have he2 : Pi.single (2 : Fin 4) (1 : ZMod 2) ∉ mixedPartitionCode := by
    rw [mixedPartitionCode_def, Matrix.mem_generatedBy_iff]
    rintro ⟨a, ha⟩
    have h2 := congrFun ha 2
    have h3 := congrFun ha 3
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
      zero_add, Pi.single_apply, Fin.reduceEq, ↓reduceIte] at h2 h3
    exact one_ne_zero (h2.symm.trans h3)
  have he2d : Pi.single (2 : Fin 4) (1 : ZMod 2) ∉ mixedPartitionCode.euclideanDual := by
    rw [mixedPartitionCode_def, ← Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Matrix.mem_checkedBy_iff]
    decide
  have he3 : Pi.single (3 : Fin 4) (1 : ZMod 2) ∉ mixedPartitionCode := by
    rw [mixedPartitionCode_def, Matrix.mem_generatedBy_iff]
    rintro ⟨a, ha⟩
    have h2 := congrFun ha 2
    have h3 := congrFun ha 3
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
      zero_add, Pi.single_apply, Fin.reduceEq, ↓reduceIte] at h2 h3
    exact one_ne_zero (h3.symm.trans h2)
  have he3d : Pi.single (3 : Fin 4) (1 : ZMod 2) ∉ mixedPartitionCode.euclideanDual := by
    rw [mixedPartitionCode_def, ← Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Matrix.mem_checkedBy_iff]
    decide
  refine ⟨⟨he0, he0d⟩, ⟨he1d, he1⟩, ⟨he2, he2d⟩, ⟨he3, he3d⟩, ?_⟩
  classical
  rw [unconstrainedCoordPoly_def]
  have hfilt :
      Finset.univ.filter (fun i : Fin 4 ↦
        Pi.single i (1 : ZMod 2) ∉
          (mixedPartitionCode : Set (Fin 4 → ZMod 2)) ∪
            (mixedPartitionCode.euclideanDual : Set (Fin 4 → ZMod 2))) = {2, 3} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union, SetLike.mem_coe,
      not_or, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · exact ⟨fun h ↦ absurd he0 h.1, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd he1d h.2, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨he2, he2d⟩⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨he3, he3d⟩⟩
  rw [hfilt, Finset.sum_pair (by decide)]
  norm_num

end MixedPartitionWitness

end Papers.arxiv_2601_08744
