module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi and Madjid Mirzavaziri,
   "Riordan Arrays and Shifted Hankel Determinants of OEIS A005773", arXiv:2610.00775 (v1,
   2026-09-30), https://arxiv.org/abs/2610.00775. Original paper copyright (c) 2026 Daniel Yaqubi
   and Madjid Mirzavaziri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.Production
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2610_00775.GeneratingFunctions

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Production Matrices, Boundary Factorization, and Period-3 Endpoint Distribution

Production matrices, infinite Cholesky and Hankel determinant identities, the cyclotomic boundary
Riordan factor $R = ((1 + X + X^2)^{-1}, X)$, conjugation of production matrices, lattice-path
endpoint interpretations, and the period-$3$ endpoint distribution of the Motzkin-prefix Riordan
array $D_{\mathcal{MP}}$ and the OEIS A005773 Riordan array $\widehat{D}$ studied in Section 2 of
Yaqubi and Mirzavaziri (`arXiv:2610.00775v1`). All results are proved under standard Lean axioms.

## Main declarations

- **Natural-number Riordan entries**: `motzkinPrefixEntry`, `perfectLatticeEntry`,
  `motzkinPrefixRiordan_entry_eq_natCast`, `perfectLatticeRiordan_entry_eq_natCast`.
- **Production matrices and entry recurrences**:
  `productionMatrix_perfectLatticeRiordan_apply`, `productionMatrix_motzkinPrefixRiordan_apply`,
  `motzkinPrefixRiordan_entry_succ_zero`, `motzkinPrefixRiordan_entry_succ_succ`,
  `perfectLatticeRiordan_entry_succ_zero_eq_add`, `perfectLatticeRiordan_entry_succ_one`,
  `perfectLatticeRiordan_entry_succ_add_two`, `productionMatrix_motzkinPrefixRiordan_transpose`,
  `isSymm_productionMatrix_motzkinPrefixRiordan`,
  `productionMatrix_perfectLatticeRiordan_ne_transpose`.
- **Moment generation, Cholesky factorization, and Hankel determinants**:
  `motzkinPrefixRiordan_entry_eq_productionMatrix_pow`,
  `productionMatrix_motzkinPrefixRiordan_pow_zero_zero`,
  `motzkinPrefixRiordan_finsumMul_transpose`, `det_hankel_motzkinPrefixCount`,
  `det_leadPrincipal_hankel_motzkinPrefixCount`.
- **Boundary Riordan array, local inverses, and production conjugation**:
  `boundaryCoeff`, `boundaryRiordan`, `inv_boundaryRiordan_g`, `inv_boundaryRiordan_f`,
  `boundaryRiordan_entry`, `inv_boundaryRiordan_entry`,
  `perfectLatticeRiordan_eq_mul_boundaryRiordan`, `motzkinPrefixRiordan_eq_mul_inv_boundaryRiordan`,
  `motzkinPrefixRiordan_entry_eq_add_perfectLatticeRiordan`,
  `perfectLatticeRiordan_entry_eq_sum_Icc_boundaryCoeff`,
  `perfectLatticeRiordan_entry_eq_sub_sum_mod3`, `perfectLatticeCount_eq_sub_sum_mod3`,
  `productionMatrix_perfectLatticeRiordan_eq_conj`,
  `productionMatrix_perfectLatticeRiordan_pow_eq_conj`,
  `productionMatrix_perfectLatticeRiordan_pow_zero_zero`.
- **Endpoint interpretations, strict inequality, and period-3 distribution**:
  `motzkinPrefixRiordan_entry_eq_motzkinWeightSum`, `motzkinPrefixEntry_eq_sum_Icc_card`,
  `motzkinPrefixEntry_sub_succ_eq_card`, `perfectLatticeEntry_pos`,
  `sum_mod3_one_lt_sum_mod3_zero_motzkinPrefixEntry`,
  `sum_mod3_one_lt_sum_mod3_zero_motzkinPrefixRiordan`, `endpointTotalMod3`,
  `sum_range_motzkinPrefixRiordan_entry`, `endpointTotalMod3_zero`, `endpointTotalMod3_one`,
  `endpointTotalMod3_two`, `sum_period3_filter_motzkinPrefixRiordan`, `sum_period3_filter_complex`,
  `sum_motzkinPrefixRiordan_mul_pow_primitiveRoot_three`,
  `sum_motzkinPrefixRiordan_mul_pow_two_primitiveRoot_three`,
  `sum_motzkinPrefixRiordan_mul_exp_two_pi_I_div_three`,
  `sum_motzkinPrefixRiordan_mul_exp_four_pi_I_div_three`,
  `sum_range_perfectLatticeRiordan_entry`, `sum_range_perfectLatticeEntry_eq_endpointTotalMod3`.

## Source correspondence

Source: `Generating_functions_for_I_m_n_,_D_m_n,k_,_and_D_n_n,n_.tex`
(`arXiv:2610.00775v1`, Section 2, lines 308–567):
- Theorem 2.8 (`\label{thm:production}`, lines 311–352):
  `productionMatrix_perfectLatticeRiordan_apply`, `productionMatrix_motzkinPrefixRiordan_apply`,
  `motzkinPrefixRiordan_entry_succ_zero`, `motzkinPrefixRiordan_entry_succ_succ`,
  `perfectLatticeRiordan_entry_succ_zero_eq_add`, `perfectLatticeRiordan_entry_succ_one`,
  `perfectLatticeRiordan_entry_succ_add_two`, `productionMatrix_motzkinPrefixRiordan_transpose`,
  `productionMatrix_perfectLatticeRiordan_ne_transpose`.
- Proposition 2.9, Theorem 2.10, and
  Corollary 2.11 (`\label{cor:MP-hankel}`, lines 353–397):
  `motzkinPrefixRiordan_entry_eq_productionMatrix_pow`,
  `productionMatrix_motzkinPrefixRiordan_pow_zero_zero`,
  `motzkinPrefixRiordan_finsumMul_transpose`, `det_hankel_motzkinPrefixCount`,
  `det_leadPrincipal_hankel_motzkinPrefixCount`.
- Theorem 2.12, Corollary 2.13,
  Theorem 2.14, and Corollary 2.15
  (`\label{cor:production-powers}`, lines 398–495): `boundaryCoeff`, `boundaryRiordan`,
  `perfectLatticeRiordan_eq_mul_boundaryRiordan`,
  `motzkinPrefixRiordan_entry_eq_add_perfectLatticeRiordan`,
  `perfectLatticeRiordan_entry_eq_sub_sum_mod3`, `perfectLatticeCount_eq_sub_sum_mod3`,
  `productionMatrix_perfectLatticeRiordan_eq_conj`,
  `productionMatrix_perfectLatticeRiordan_pow_eq_conj`,
  `productionMatrix_perfectLatticeRiordan_pow_zero_zero`.
- Corollary 2.16, Theorem 2.17, Corollary 2.18,
  Corollary 2.19, and Corollary 2.20 (`\label{cor:row-sums-hatD}`,
  lines 496–567): `motzkinPrefixRiordan_entry_eq_motzkinWeightSum`,
  `motzkinPrefixEntry_eq_sum_Icc_card`, `sum_mod3_one_lt_sum_mod3_zero_motzkinPrefixRiordan`,
  `endpointTotalMod3_zero`, `endpointTotalMod3_one`, `endpointTotalMod3_two`,
  `sum_period3_filter_complex`, `sum_motzkinPrefixRiordan_mul_pow_primitiveRoot_three`,
  `sum_range_perfectLatticeRiordan_entry`, `sum_range_perfectLatticeEntry_eq_endpointTotalMod3`.

## Formalization Notes

In Corollary 2.16 (`arXiv:2610.00775v1`, lines 499–500) and the prose definition preceding
Theorem 2.17 (lines 513–514), the text describes $m_{n,j} = (P_{\mathcal{MP}}^n)_{0,j} = d_{n,j}$ as
"the number of Motzkin paths of length $n$ starting at height $0$ and ending at height $j$" and
$E_r(n) = \sum_{j \equiv r \pmod 3} d_{n,j}$ as "the number of Motzkin paths of length $n$ whose
final height is congruent to $r$ modulo $3$". Because the top-left entry of $P_{\mathcal{MP}}$ is
$2$ rather than $1$, the algebraic quantities $m_{n,j} = d_{n,j}$ and $E_r(n)$ defined by those
formulas count Motzkin paths from height $0$ to height $j$ with weight $2$ on horizontal steps at
height $0$ (`motzkinPrefixRiordan_entry_eq_motzkinWeightSum`), or equivalently the unweighted
Motzkin-prefix tail sum $\sum_{l=j}^n |\mathrm{MotzkinPath}(n, 0, l)|$
(`motzkinPrefixEntry_eq_sum_Icc_card`), whereas unweighted Motzkin paths of length $1$ from height
$0$ satisfy $|\mathrm{MotzkinPath}(1, 0, 0)| = 1 \ne 2 = d_{1,0}$ and
$|\mathrm{MotzkinPath}(1, 0, 1)| = 1$ (`card_motzkinPath_one_zero_ne_motzkinPrefixEntry`,
`not_unweighted_endpoint_strict_ineq_one`, `unweighted_endpoint_mod3_zero_one_ne`). All displayed
formulas and proofs in Corollary 2.16 and Theorem 2.17–Corollary 2.20 hold verbatim for the
algebraically defined quantities $m_{n,j} = (P_{\mathcal{MP}}^n)_{0,j} = d_{n,j}$ and $E_r(n)$.
-/

public section

namespace Papers.arxiv_2610_00775

open Combinatorics Matrix PowerSeries
open scoped PowerSeries

/-! ### 1. Natural-Number Riordan Entry Sequences -/

/-- Natural-number `(n, k)`-entry $d_{n, k} = [X^n](g(X) f(X)^k)$ of the Motzkin-prefix Riordan
array $D_{\mathcal{MP}}$. -/
noncomputable def motzkinPrefixEntry (n k : ℕ) : ℕ :=
  coeff n (motzkinPrefixSeries ℕ * motzkinMultiplierSeries ℕ ^ k)

/-- Unfolding formula for `motzkinPrefixEntry`. -/
theorem motzkinPrefixEntry_def (n k : ℕ) :
    motzkinPrefixEntry n k = coeff n (motzkinPrefixSeries ℕ * motzkinMultiplierSeries ℕ ^ k) := by
  rfl

/-- Natural-number `(n, k)`-entry $\widehat{d}_{n, k} = [X^n](A(X) f(X)^k)$ of the OEIS A005773
Riordan array $\widehat{D}$. -/
noncomputable def perfectLatticeEntry (n k : ℕ) : ℕ :=
  coeff n (perfectLatticeSeries ℕ * motzkinMultiplierSeries ℕ ^ k)

/-- Unfolding formula for `perfectLatticeEntry`. -/
theorem perfectLatticeEntry_def (n k : ℕ) :
    perfectLatticeEntry n k = coeff n (perfectLatticeSeries ℕ * motzkinMultiplierSeries ℕ ^ k) := by
  rfl

/-- Over any commutative ring `R`, `(motzkinPrefixRiordan R).entry n k` is the cast of
`motzkinPrefixEntry n k`. -/
theorem motzkinPrefixRiordan_entry_eq_natCast (R : Type*) [CommRing R] (n k : ℕ) :
    (motzkinPrefixRiordan R).entry n k = (motzkinPrefixEntry n k : R) := by
  have h := congrArg (coeff n)
    (show (motzkinPrefixSeries ℕ * motzkinMultiplierSeries ℕ ^ k).map (Nat.castRingHom R) =
        motzkinPrefixSeries R * motzkinMultiplierSeries R ^ k by
      simp [map_pow])
  rw [coeff_map] at h
  simpa [RiordanArray.entry_def, motzkinPrefixEntry_def] using h.symm

/-- Over any commutative ring `R`, `(perfectLatticeRiordan R).entry n k` is the cast of
`perfectLatticeEntry n k`. -/
theorem perfectLatticeRiordan_entry_eq_natCast (R : Type*) [CommRing R] (n k : ℕ) :
    (perfectLatticeRiordan R).entry n k = (perfectLatticeEntry n k : R) := by
  have h := congrArg (coeff n)
    (show (perfectLatticeSeries ℕ * motzkinMultiplierSeries ℕ ^ k).map (Nat.castRingHom R) =
        perfectLatticeSeries R * motzkinMultiplierSeries R ^ k by
      simp [map_pow])
  rw [coeff_map] at h
  simpa [RiordanArray.entry_def, perfectLatticeEntry_def] using h.symm

/-- Zeroth column evaluation $d_{n, 0} = \mathcal{MP}_n$ over $\mathbb{N}$. -/
@[simp, grind =]
theorem motzkinPrefixEntry_zero_right (n : ℕ) :
    motzkinPrefixEntry n 0 = motzkinPrefixCount n := by
  exact_mod_cast (motzkinPrefixRiordan_entry_eq_natCast ℤ n 0).symm.trans
    (motzkinPrefixRiordan_entry_zero_right ℤ n)

/-- Zeroth column evaluation $\widehat{d}_{n, 0} = a_n$ over $\mathbb{N}$. -/
@[simp, grind =]
theorem perfectLatticeEntry_zero_right (n : ℕ) :
    perfectLatticeEntry n 0 = perfectLatticeCount n := by
  exact_mod_cast (perfectLatticeRiordan_entry_eq_natCast ℤ n 0).symm.trans
    (perfectLatticeRiordan_entry_zero_right ℤ n)

/-- Vanishing above the main diagonal: $d_{n, k} = 0$ for $n < k$. -/
theorem motzkinPrefixEntry_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    motzkinPrefixEntry n k = 0 := by
  exact_mod_cast (motzkinPrefixRiordan_entry_eq_natCast ℤ n k).symm.trans
    ((motzkinPrefixRiordan ℤ).entry_eq_zero_of_lt h)

/-- Vanishing above the main diagonal: $\widehat{d}_{n, k} = 0$ for $n < k$. -/
theorem perfectLatticeEntry_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    perfectLatticeEntry n k = 0 := by
  exact_mod_cast (perfectLatticeRiordan_entry_eq_natCast ℤ n k).symm.trans
    ((perfectLatticeRiordan ℤ).entry_eq_zero_of_lt h)

/-- Unit main diagonal of `motzkinPrefixRiordan R`. -/
theorem motzkinPrefixRiordan_entry_diag (R : Type*) [CommRing R] (n : ℕ) :
    (motzkinPrefixRiordan R).entry n n = 1 := by
  simp

/-- Unit main diagonal of `perfectLatticeRiordan R`. -/
theorem perfectLatticeRiordan_entry_diag (R : Type*) [CommRing R] (n : ℕ) :
    (perfectLatticeRiordan R).entry n n = 1 := by
  simp

/-- Unit main diagonal $d_{n, n} = 1$ over $\mathbb{N}$. -/
@[simp]
theorem motzkinPrefixEntry_diag (n : ℕ) : motzkinPrefixEntry n n = 1 := by
  exact_mod_cast (motzkinPrefixRiordan_entry_eq_natCast ℤ n n).symm.trans
    (motzkinPrefixRiordan_entry_diag ℤ n)

/-- Unit main diagonal $\widehat{d}_{n, n} = 1$ over $\mathbb{N}$. -/
@[simp]
theorem perfectLatticeEntry_diag (n : ℕ) : perfectLatticeEntry n n = 1 := by
  exact_mod_cast (perfectLatticeRiordan_entry_eq_natCast ℤ n n).symm.trans
    (perfectLatticeRiordan_entry_diag ℤ n)

/-- Submatrix shift $\widehat{d}_{n + 1, k + 1} = d_{n, k}$ over $\mathbb{N}$. -/
@[simp]
theorem perfectLatticeEntry_succ_succ (n k : ℕ) :
    perfectLatticeEntry (n + 1) (k + 1) = motzkinPrefixEntry n k := by
  exact_mod_cast (perfectLatticeRiordan_entry_eq_natCast ℤ (n + 1) (k + 1)).symm.trans
    ((perfectLatticeRiordan_entry_succ_succ n k).trans
      (motzkinPrefixRiordan_entry_eq_natCast ℤ n k))

/-! ### 2. Production Matrices, Entry Recurrences, and Symmetry -/

/-- Exact entry formula for the production matrix $P_{\widehat{D}}$ of `perfectLatticeRiordan R`. -/
theorem productionMatrix_perfectLatticeRiordan_apply (R : Type*) [CommRing R] (j k : ℕ) :
    (perfectLatticeRiordan R).productionMatrix.val j k =
      if (k = 0 ∧ j ≤ 2) ∨ (1 ≤ k ∧ k ≤ j + 1 ∧ j ≤ k + 1) then 1 else 0 := by
  cases k with
  | zero =>
    rw [(perfectLatticeRiordan R).productionMatrix_val_apply_zero
      (isNormalized_perfectLatticeRiordan R) j, zSeq_perfectLatticeRiordan]
    rcases j with _ | _ | _ | j <;> simp
  | succ m =>
    rw [(perfectLatticeRiordan R).productionMatrix_val_apply_succ, aSeq_perfectLatticeRiordan]
    have hiff : (m ≤ j ∧ (j - m = 0 ∨ j - m = 1 ∨ j - m = 2)) ↔
        (m + 1 = 0 ∧ j ≤ 2 ∨ 1 ≤ m + 1 ∧ m + 1 ≤ j + 1 ∧ j ≤ m + 1 + 1) := by omega
    rw [← ite_and, if_congr hiff rfl rfl]

/-- Exact entry formula for the tridiagonal production matrix $P_{\mathcal{MP}}$ of
`motzkinPrefixRiordan R`. -/
theorem productionMatrix_motzkinPrefixRiordan_apply (R : Type*) [CommRing R] (j k : ℕ) :
    (motzkinPrefixRiordan R).productionMatrix.val j k =
      if j = 0 ∧ k = 0 then 2 else if j ≤ k + 1 ∧ k ≤ j + 1 then 1 else 0 := by
  cases k with
  | zero =>
    rw [(motzkinPrefixRiordan R).productionMatrix_val_apply_zero
      (isNormalized_motzkinPrefixRiordan R) j, zSeq_motzkinPrefixRiordan]
    rcases j with _ | _ | j <;> simp
  | succ m =>
    rw [(motzkinPrefixRiordan R).productionMatrix_val_apply_succ, aSeq_motzkinPrefixRiordan]
    simp only [Nat.succ_ne_zero, and_false, ↓reduceIte]
    have hiff : (m ≤ j ∧ (j - m = 0 ∨ j - m = 1 ∨ j - m = 2)) ↔
        (j ≤ m + 1 + 1 ∧ m + 1 ≤ j + 1) := by omega
    rw [← ite_and, if_congr hiff rfl rfl]

/-- Column-`0` recurrence $d_{n + 1, 0} = 2 d_{n, 0} + d_{n, 1}$ for `motzkinPrefixRiordan R`. -/
theorem motzkinPrefixRiordan_entry_succ_zero (R : Type*) [CommRing R] (n : ℕ) :
    (motzkinPrefixRiordan R).entry (n + 1) 0 =
      2 * (motzkinPrefixRiordan R).entry n 0 + (motzkinPrefixRiordan R).entry n 1 := by
  have h := congrArg (fun M : Matrix ℕ ℕ R ↦ M n 0)
    (motzkinPrefixRiordan R).toMatrix_finsumMul_productionMatrix.symm
  rw [deleteFirstRow_apply, RiordanArray.toMatrix_apply,
    finsumMul_apply_eq_sum_finset_right _ _ n 0 (s := {0, 1})] at h
  · simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), RiordanArray.toMatrix_apply,
      productionMatrix_motzkinPrefixRiordan_apply] at h
    simpa [mul_comm] using h
  · intro j hj
    rw [productionMatrix_motzkinPrefixRiordan_apply] at hj
    rcases j with _ | _ | j <;> simp at hj ⊢

/-- Positive-column recurrence $d_{n + 1, k + 1} = d_{n, k} + d_{n, k + 1} + d_{n, k + 2}$ for
`motzkinPrefixRiordan R`. -/
theorem motzkinPrefixRiordan_entry_succ_succ (R : Type*) [CommRing R] (n k : ℕ) :
    (motzkinPrefixRiordan R).entry (n + 1) (k + 1) =
      (motzkinPrefixRiordan R).entry n k + (motzkinPrefixRiordan R).entry n (k + 1) +
        (motzkinPrefixRiordan R).entry n (k + 2) := by
  have h := congrArg (fun M : Matrix ℕ ℕ R ↦ M n (k + 1))
    (motzkinPrefixRiordan R).toMatrix_finsumMul_productionMatrix.symm
  rw [deleteFirstRow_apply, RiordanArray.toMatrix_apply,
    finsumMul_apply_eq_sum_finset_right _ _ n (k + 1) (s := {k, k + 1, k + 2})] at h
  · have hmem1 : k ∉ ({k + 1, k + 2} : Finset ℕ) := by simp
    have hmem2 : k + 1 ∉ ({k + 2} : Finset ℕ) := by simp
    rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton] at h
    simp only [RiordanArray.toMatrix_apply,
      productionMatrix_motzkinPrefixRiordan_apply, Nat.succ_ne_zero, and_false, ↓reduceIte,
      show k ≤ k + 1 + 1 ∧ k + 1 ≤ k + 1 by omega,
      show k + 1 ≤ k + 1 + 1 ∧ k + 1 ≤ k + 1 + 1 by omega,
      show k + 2 ≤ k + 1 + 1 ∧ k + 1 ≤ k + 2 + 1 by omega] at h
    simpa [add_assoc] using h
  · intro j hj
    rw [productionMatrix_motzkinPrefixRiordan_apply] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    simp at hj
    omega

/-- Column-`0` recurrence $\widehat{d}_{n + 1, 0} = \widehat{d}_{n, 0} + \widehat{d}_{n, 1} +
\widehat{d}_{n, 2}$ for `perfectLatticeRiordan R`. -/
theorem perfectLatticeRiordan_entry_succ_zero_eq_add (R : Type*) [CommRing R] (n : ℕ) :
    (perfectLatticeRiordan R).entry (n + 1) 0 =
      (perfectLatticeRiordan R).entry n 0 + (perfectLatticeRiordan R).entry n 1 +
        (perfectLatticeRiordan R).entry n 2 := by
  have h := congrArg (fun M : Matrix ℕ ℕ R ↦ M n 0)
    (perfectLatticeRiordan R).toMatrix_finsumMul_productionMatrix.symm
  rw [deleteFirstRow_apply, RiordanArray.toMatrix_apply,
    finsumMul_apply_eq_sum_finset_right _ _ n 0 (s := {0, 1, 2})] at h
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    simp only [RiordanArray.toMatrix_apply,
      productionMatrix_perfectLatticeRiordan_apply] at h
    simpa [add_assoc] using h
  · intro j hj
    rw [productionMatrix_perfectLatticeRiordan_apply] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hj <;> first | exact absurd rfl hj | omega

/-- Column-`1` recurrence $\widehat{d}_{n + 1, 1} = \widehat{d}_{n, 0} + \widehat{d}_{n, 1} +
\widehat{d}_{n, 2}$ for `perfectLatticeRiordan R`. -/
theorem perfectLatticeRiordan_entry_succ_one (R : Type*) [CommRing R] (n : ℕ) :
    (perfectLatticeRiordan R).entry (n + 1) 1 =
      (perfectLatticeRiordan R).entry n 0 + (perfectLatticeRiordan R).entry n 1 +
        (perfectLatticeRiordan R).entry n 2 := by
  have h := congrArg (fun M : Matrix ℕ ℕ R ↦ M n 1)
    (perfectLatticeRiordan R).toMatrix_finsumMul_productionMatrix.symm
  rw [deleteFirstRow_apply, RiordanArray.toMatrix_apply,
    finsumMul_apply_eq_sum_finset_right _ _ n 1 (s := {0, 1, 2})] at h
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    simp only [RiordanArray.toMatrix_apply,
      productionMatrix_perfectLatticeRiordan_apply] at h
    simpa [add_assoc] using h
  · intro j hj
    rw [productionMatrix_perfectLatticeRiordan_apply] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hj <;> first | exact absurd rfl hj | omega

/-- Higher-column recurrence $\widehat{d}_{n + 1, k + 2} = \widehat{d}_{n, k + 1} +
\widehat{d}_{n, k + 2} + \widehat{d}_{n, k + 3}$ for `perfectLatticeRiordan R`. -/
theorem perfectLatticeRiordan_entry_succ_add_two (R : Type*) [CommRing R] (n k : ℕ) :
    (perfectLatticeRiordan R).entry (n + 1) (k + 2) =
      (perfectLatticeRiordan R).entry n (k + 1) + (perfectLatticeRiordan R).entry n (k + 2) +
        (perfectLatticeRiordan R).entry n (k + 3) := by
  rw [perfectLatticeRiordan_entry_succ_succ]
  cases n with
  | zero =>
    rw [(motzkinPrefixRiordan R).entry_eq_zero_of_lt (Nat.zero_lt_succ _)]
    simp only [(perfectLatticeRiordan R).entry_eq_zero_of_lt (Nat.zero_lt_succ _), add_zero]
  | succ m =>
    rw [motzkinPrefixRiordan_entry_succ_succ]
    simp only [perfectLatticeRiordan_entry_succ_succ]

/-- The production matrix $P_{\mathcal{MP}}$ of `motzkinPrefixRiordan R` equals its transpose. -/
@[simp]
theorem productionMatrix_motzkinPrefixRiordan_transpose (R : Type*) [CommRing R] :
    (motzkinPrefixRiordan R).productionMatrix.valᵀ =
      (motzkinPrefixRiordan R).productionMatrix.val := by
  ext j k
  simp only [transpose_apply, productionMatrix_motzkinPrefixRiordan_apply]
  split_ifs <;> first | rfl | omega

/-- Symmetry of the infinite matrix underlying `(motzkinPrefixRiordan R).productionMatrix`. -/
theorem isSymm_productionMatrix_motzkinPrefixRiordan (R : Type*) [CommRing R] :
    (motzkinPrefixRiordan R).productionMatrix.val.IsSymm :=
  productionMatrix_motzkinPrefixRiordan_transpose R

/-- Explicit off-diagonal asymmetry of $P_{\widehat{D}}$ at `(2, 0)` versus `(0, 2)` over any
nontrivial commutative ring `R`. -/
theorem productionMatrix_perfectLatticeRiordan_two_zero_ne_zero_two (R : Type*) [CommRing R]
    [Nontrivial R] :
    (perfectLatticeRiordan R).productionMatrix.val 2 0 ≠
      (perfectLatticeRiordan R).productionMatrix.val 0 2 := by
  simp [productionMatrix_perfectLatticeRiordan_apply]

/-- Non-symmetry $P_{\widehat{D}} \ne P_{\widehat{D}}^T$ over any nontrivial commutative ring
`R`. -/
theorem productionMatrix_perfectLatticeRiordan_ne_transpose (R : Type*) [CommRing R]
    [Nontrivial R] :
    (perfectLatticeRiordan R).productionMatrix.val ≠
      (perfectLatticeRiordan R).productionMatrix.valᵀ := by
  intro h
  have h20 := congrArg (fun M : Matrix ℕ ℕ R ↦ M 2 0) h
  exact productionMatrix_perfectLatticeRiordan_two_zero_ne_zero_two R h20

/-! ### 3. Row Generation, Cholesky Factorization, and Principal Hankel Determinants -/

/-- Row-power generation $d_{n, k} = (P_{\mathcal{MP}}^n)_{0, k}$ for `motzkinPrefixRiordan R`. -/
theorem motzkinPrefixRiordan_entry_eq_productionMatrix_pow (R : Type*) [CommRing R] (n k : ℕ) :
    (motzkinPrefixRiordan R).entry n k = ((motzkinPrefixRiordan R).productionMatrix ^ n).val 0 k :=
  (motzkinPrefixRiordan R).entry_eq_productionMatrix_pow (isNormalized_motzkinPrefixRiordan R) n k

/-- Top-left power evaluation $(P_{\mathcal{MP}}^n)_{0, 0} = \mathcal{MP}_n$ over any commutative
ring `R`. -/
@[simp]
theorem productionMatrix_motzkinPrefixRiordan_pow_zero_zero (R : Type*) [CommRing R] (n : ℕ) :
    ((motzkinPrefixRiordan R).productionMatrix ^ n).val 0 0 = (motzkinPrefixCount n : R) := by
  rw [← motzkinPrefixRiordan_entry_eq_productionMatrix_pow, motzkinPrefixRiordan_entry_zero_right]

/-- **Cholesky factorization of the infinite Motzkin-prefix Hankel matrix:**
$D_{\mathcal{MP}} D_{\mathcal{MP}}^T = (\mathcal{MP}_{i + j})_{i, j \ge 0}$. -/
theorem motzkinPrefixRiordan_finsumMul_transpose (R : Type*) [CommRing R] :
    (motzkinPrefixRiordan R).toMatrix.finsumMul (motzkinPrefixRiordan R).toMatrixᵀ =
      Matrix.of fun i j ↦ (motzkinPrefixCount (i + j) : R) := by
  let D := motzkinPrefixRiordan R
  let P := D.productionMatrix
  ext i j
  have hsymm : ∀ k : ℕ, (P ^ j).val 0 k = (P ^ j).val k 0 := fun k ↦ by
    have hT := congrArg (fun M : Matrix ℕ ℕ R ↦ M k 0)
      (RowFinite.val_pow_transpose_eq_self
        (productionMatrix_motzkinPrefixRiordan_transpose R) j)
    simpa [transpose_apply] using hT
  have hterm : (fun k : ℕ ↦ D.toMatrix i k * D.toMatrixᵀ k j) =
      fun k : ℕ ↦ (P ^ i).val 0 k * (P ^ j).val k 0 := by
    ext k
    rw [RiordanArray.toMatrix_apply, transpose_apply, RiordanArray.toMatrix_apply,
      motzkinPrefixRiordan_entry_eq_productionMatrix_pow,
      motzkinPrefixRiordan_entry_eq_productionMatrix_pow, hsymm k]
  rw [finsumMul_apply, hterm, ← RowFinite.mul_val_apply (P ^ i) (P ^ j) 0 0, ← pow_add,
    productionMatrix_motzkinPrefixRiordan_pow_zero_zero, of_apply]

/-- **Unimodularity of principal Motzkin-prefix Hankel determinants:**
$\det (\mathcal{MP}_{i + j})_{0 \le i, j < n} = 1$ for every $n \in \mathbb{N}$. -/
theorem det_hankel_motzkinPrefixCount (R : Type*) [CommRing R] (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦ (motzkinPrefixCount (i.val + j.val) : R)).det = 1 := by
  let D := motzkinPrefixRiordan R
  have hmat :
      (Matrix.of fun i j : Fin n ↦ (motzkinPrefixCount (i.val + j.val) : R)) =
        (D.toMatrix.finsumMul D.toMatrixᵀ).leadPrincipalSubmatrix n := by
    rw [motzkinPrefixRiordan_finsumMul_transpose R]
    ext i j
    rfl
  have hdetD : (D.toMatrix.leadPrincipalSubmatrix n).det = 1 := by
    rw [D.isLowerTriangular_toMatrix.det_leadPrincipalSubmatrix n]
    exact Finset.prod_eq_one fun i _ ↦ motzkinPrefixRiordan_entry_diag R i.val
  rw [hmat, D.isLowerTriangular_toMatrix.leadPrincipalSubmatrix_finsumMul D.toMatrixᵀ n,
    leadPrincipalSubmatrix_transpose, det_mul, det_transpose, hdetD, one_mul]

/-- Positive-order specialization of the Motzkin-prefix Hankel determinant identity via
`(n + 1) × (n + 1)` leading principal submatrices. -/
theorem det_leadPrincipal_hankel_motzkinPrefixCount (R : Type*) [CommRing R] (n : ℕ) :
    ((Matrix.of fun i j : ℕ ↦ (motzkinPrefixCount (i + j) : R)).leadPrincipal n).det = 1 :=
  det_hankel_motzkinPrefixCount R (n + 1)

/-! ### 4. Boundary Riordan Array, Local Inverses, and Production Conjugation -/

/-- Period-$3$ coefficient sequence $r_m$ of $(1 + X + X^2)^{-1}$: $1$ if $m \equiv 0 \pmod 3$,
$-1$ if $m \equiv 1 \pmod 3$, and $0$ if $m \equiv 2 \pmod 3$. -/
def boundaryCoeff (R : Type*) [Ring R] (m : ℕ) : R :=
  if m % 3 = 0 then 1 else if m % 3 = 1 then -1 else 0

/-- Unfolding formula for `boundaryCoeff`. -/
theorem boundaryCoeff_def (R : Type*) [Ring R] (m : ℕ) :
    boundaryCoeff R m = if m % 3 = 0 then 1 else if m % 3 = 1 then -1 else 0 := by
  rfl

@[simp] theorem boundaryCoeff_zero (R : Type*) [Ring R] : boundaryCoeff R 0 = 1 := by rfl
@[simp] theorem boundaryCoeff_one (R : Type*) [Ring R] : boundaryCoeff R 1 = -1 := by rfl
@[simp] theorem boundaryCoeff_two (R : Type*) [Ring R] : boundaryCoeff R 2 = 0 := by rfl

/-- Periodicity $r_{m + 3} = r_m$ of `boundaryCoeff`. -/
@[simp]
theorem boundaryCoeff_add_three (R : Type*) [Ring R] (m : ℕ) :
    boundaryCoeff R (m + 3) = boundaryCoeff R m := by
  simp [boundaryCoeff_def]

/-- Ring homomorphisms preserve `boundaryCoeff`. -/
@[simp]
theorem map_boundaryCoeff {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (m : ℕ) :
    φ (boundaryCoeff R m) = boundaryCoeff S m := by
  rw [boundaryCoeff_def, boundaryCoeff_def]
  split_ifs <;> simp

private theorem mk_boundaryCoeff_mul_one_add_X_add_X_sq (R : Type*) [CommRing R] :
    PowerSeries.mk (boundaryCoeff R) * (1 + X + X ^ 2) = 1 := by
  ext n
  have hexp :
      PowerSeries.mk (boundaryCoeff R) * (1 + X + X ^ 2) =
        PowerSeries.mk (boundaryCoeff R) + X * PowerSeries.mk (boundaryCoeff R) +
          X ^ 2 * PowerSeries.mk (boundaryCoeff R) := by
    ring
  rw [hexp, map_add, map_add, coeff_mk]
  rcases n with _ | _ | m
  · simp [coeff_zero_eq_constantCoeff_apply]
  · simp [coeff_X_pow_mul']
  · simp only [coeff_succ_X_mul, coeff_X_pow_mul', show 2 ≤ m + 2 by omega, ↓reduceIte,
      show m + 2 - 2 = m by omega, coeff_mk, coeff_one,
      show m + 2 ≠ 0 by omega]
    rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h | h | h
    · have h1 : (m + 1) % 3 = 1 := by omega
      have h2 : (m + 2) % 3 = 2 := by omega
      simp [boundaryCoeff_def, h, h1, h2]
    · have h1 : (m + 1) % 3 = 2 := by omega
      have h2 : (m + 2) % 3 = 0 := by omega
      simp [boundaryCoeff_def, h, h1, h2]
    · have h1 : (m + 1) % 3 = 0 := by omega
      have h2 : (m + 2) % 3 = 1 := by omega
      simp [boundaryCoeff_def, h, h1, h2]

/-- The cyclotomic **boundary Riordan array** $R = ((1 + X + X^2)^{-1}, X)$ over a commutative
ring `R`. -/
noncomputable def boundaryRiordan (R : Type*) [CommRing R] : RiordanArray R where
  g := PowerSeries.invOfUnit (1 + X + X ^ 2) 1
  f := X
  isUnit_constantCoeff_g := by
    rw [PowerSeries.constantCoeff_invOfUnit]
    exact Units.isUnit _
  constantCoeff_f := constantCoeff_X
  isUnit_coeff_one_f := by simp

/-- Unfolding formula for `(boundaryRiordan R).g`. -/
theorem boundaryRiordan_g_def (R : Type*) [CommRing R] :
    (boundaryRiordan R).g = PowerSeries.invOfUnit (1 + X + X ^ 2) 1 := by
  rfl

/-- Second component `(boundaryRiordan R).f = X`. -/
@[simp, grind =]
theorem boundaryRiordan_f (R : Type*) [CommRing R] :
    (boundaryRiordan R).f = X := by
  rfl

/-- Right inverse identity `(boundaryRiordan R).g * (1 + X + X ^ 2) = 1`. -/
@[simp]
theorem boundaryRiordan_g_mul_one_add_X_add_X_sq (R : Type*) [CommRing R] :
    (boundaryRiordan R).g * (1 + X + X ^ 2) = 1 :=
  PowerSeries.invOfUnit_mul (1 + X + X ^ 2) 1 (by simp)

/-- Left inverse identity `(1 + X + X ^ 2) * (boundaryRiordan R).g = 1`. -/
@[simp]
theorem one_add_X_add_X_sq_mul_boundaryRiordan_g (R : Type*) [CommRing R] :
    (1 + X + X ^ 2) * (boundaryRiordan R).g = 1 := by
  rw [mul_comm, boundaryRiordan_g_mul_one_add_X_add_X_sq]

/-- Constant coefficient of `(boundaryRiordan R).g` equals `1`. -/
@[simp]
theorem constantCoeff_boundaryRiordan_g (R : Type*) [CommRing R] :
    constantCoeff (boundaryRiordan R).g = 1 := by
  simp [boundaryRiordan_g_def]

/-- `boundaryRiordan R` is a normalized Riordan array. -/
theorem isNormalized_boundaryRiordan (R : Type*) [CommRing R] :
    (boundaryRiordan R).IsNormalized := by
  simp

/-- Power-series expansion `(boundaryRiordan R).g = ∑ m, boundaryCoeff R m · X^m`. -/
theorem boundaryRiordan_g_eq_mk_boundaryCoeff (R : Type*) [CommRing R] :
    (boundaryRiordan R).g = PowerSeries.mk (boundaryCoeff R) := by
  calc
    (boundaryRiordan R).g
        = (boundaryRiordan R).g *
            ((1 + X + X ^ 2) * PowerSeries.mk (boundaryCoeff R)) := by
          rw [mul_comm (1 + X + X ^ 2), mk_boundaryCoeff_mul_one_add_X_add_X_sq, mul_one]
    _ = ((boundaryRiordan R).g * (1 + X + X ^ 2)) * PowerSeries.mk (boundaryCoeff R) := by
          rw [mul_assoc]
    _ = PowerSeries.mk (boundaryCoeff R) := by
          rw [boundaryRiordan_g_mul_one_add_X_add_X_sq, one_mul]

/-- Coefficient formula `[X^m] (boundaryRiordan R).g = boundaryCoeff R m`. -/
@[simp, grind =]
theorem coeff_boundaryRiordan_g (R : Type*) [CommRing R] (m : ℕ) :
    coeff m (boundaryRiordan R).g = boundaryCoeff R m := by
  rw [boundaryRiordan_g_eq_mk_boundaryCoeff, coeff_mk]

private noncomputable def boundaryRiordanInvCand (R : Type*) [CommRing R] : RiordanArray R where
  g := 1 + X + X ^ 2
  f := X
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := constantCoeff_X
  isUnit_coeff_one_f := by simp

private theorem inv_boundaryRiordan_eq_cand (R : Type*) [CommRing R] :
    (boundaryRiordan R)⁻¹ = boundaryRiordanInvCand R := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext : 1
  · simp [boundaryRiordanInvCand, PowerSeries.X_subst]
  · simp [boundaryRiordanInvCand, PowerSeries.X_subst]

/-- First generating series `(boundaryRiordan R)⁻¹.g = 1 + X + X^2` of $R^{-1}$. -/
@[simp, grind =]
theorem inv_boundaryRiordan_g (R : Type*) [CommRing R] :
    (boundaryRiordan R)⁻¹.g = 1 + X + X ^ 2 := by
  rw [inv_boundaryRiordan_eq_cand]; rfl

/-- Second generating series `(boundaryRiordan R)⁻¹.f = X` of $R^{-1}$. -/
@[grind =]
theorem inv_boundaryRiordan_f (R : Type*) [CommRing R] :
    (boundaryRiordan R)⁻¹.f = X := by
  rw [inv_boundaryRiordan_eq_cand]; rfl

/-- Exact lower-triangular period-$3$ Toeplitz entry formula for `boundaryRiordan R`. -/
theorem boundaryRiordan_entry (R : Type*) [CommRing R] (j k : ℕ) :
    (boundaryRiordan R).entry j k = if k ≤ j then boundaryCoeff R (j - k) else 0 := by
  rw [RiordanArray.entry_def, boundaryRiordan_f, mul_comm, coeff_X_pow_mul']
  split_ifs with h
  · exact coeff_boundaryRiordan_g R (j - k)
  · rfl

/-- Exact lower-triangular banded Toeplitz entry formula for `(boundaryRiordan R)⁻¹`. -/
theorem inv_boundaryRiordan_entry (R : Type*) [CommRing R] (j k : ℕ) :
    ((boundaryRiordan R)⁻¹).entry j k = if k ≤ j ∧ j - k ≤ 2 then 1 else 0 := by
  rw [RiordanArray.entry_def, inv_boundaryRiordan_g, inv_boundaryRiordan_f, mul_comm,
    coeff_X_pow_mul']
  by_cases hkj : k ≤ j
  · simp only [hkj, ↓reduceIte, true_and, map_add, coeff_one, coeff_X, coeff_X_pow]
    rcases hsub : j - k with _ | _ | _ | m <;> simp
  · simp [hkj]

/-- **Boundary Riordan factorization:** $\widehat{D} = D_{\mathcal{MP}} R$, equivalently
$(A, f) = (g, f)((1 + X + X^2)^{-1}, X)$. -/
theorem perfectLatticeRiordan_eq_mul_boundaryRiordan (R : Type*) [CommRing R] :
    perfectLatticeRiordan R = motzkinPrefixRiordan R * boundaryRiordan R := by
  let f := motzkinMultiplierSeries R
  have hf : PowerSeries.HasSubst f := (motzkinPrefixRiordan R).hasSubst_f
  ext : 1
  · simp only [perfectLatticeRiordan_g, RiordanArray.mul_g, motzkinPrefixRiordan_g,
      motzkinPrefixRiordan_f]
    have hu : ((boundaryRiordan R).g).subst f * (1 + f + f ^ 2) = 1 := by
      have hsub := congrArg (fun φ : R⟦X⟧ ↦ φ.subst f)
        (boundaryRiordan_g_mul_one_add_X_add_X_sq R)
      rw [PowerSeries.subst_mul hf, PowerSeries.subst_add hf, PowerSeries.subst_add hf,
        PowerSeries.subst_one, PowerSeries.subst_X hf, PowerSeries.subst_pow hf,
        PowerSeries.subst_X hf] at hsub
      exact hsub
    have hX : X * (perfectLatticeSeries R * (1 + f + f ^ 2)) = X * motzkinPrefixSeries R := by
      calc
        X * (perfectLatticeSeries R * (1 + f + f ^ 2))
            = perfectLatticeSeries R * (X * (1 + f + f ^ 2)) := by ring
        _ = perfectLatticeSeries R * f := by rw [← motzkinMultiplierSeries_eq R]
        _ = X * motzkinPrefixSeries R := perfectLatticeSeries_mul_motzkinMultiplierSeries R
    have hAg : perfectLatticeSeries R * (1 + f + f ^ 2) = motzkinPrefixSeries R := by
      simpa only [shift_X_mul] using congrArg shift hX
    calc
      perfectLatticeSeries R
          = perfectLatticeSeries R * ((1 + f + f ^ 2) * ((boundaryRiordan R).g).subst f) := by
            rw [mul_comm (1 + f + f ^ 2), hu, mul_one]
      _ = (perfectLatticeSeries R * (1 + f + f ^ 2)) * ((boundaryRiordan R).g).subst f := by
            rw [mul_assoc]
      _ = motzkinPrefixSeries R * ((boundaryRiordan R).g).subst f := by rw [hAg]
  · rw [perfectLatticeRiordan_f, RiordanArray.mul_f, boundaryRiordan_f, motzkinPrefixRiordan_f,
      PowerSeries.subst_X hf]

/-- Inverse boundary factorization $D_{\mathcal{MP}} = \widehat{D} R^{-1}$. -/
theorem motzkinPrefixRiordan_eq_mul_inv_boundaryRiordan (R : Type*) [CommRing R] :
    motzkinPrefixRiordan R = perfectLatticeRiordan R * (boundaryRiordan R)⁻¹ := by
  rw [perfectLatticeRiordan_eq_mul_boundaryRiordan, mul_inv_cancel_right]

/-- **Local three-term inverse relation:** $d_{n, k} = \widehat{d}_{n, k} + \widehat{d}_{n, k + 1}
+ \widehat{d}_{n, k + 2}$ for all $n, k \in \mathbb{N}$. -/
theorem motzkinPrefixRiordan_entry_eq_add_perfectLatticeRiordan (R : Type*) [CommRing R]
    (n k : ℕ) :
    (motzkinPrefixRiordan R).entry n k =
      (perfectLatticeRiordan R).entry n k + (perfectLatticeRiordan R).entry n (k + 1) +
        (perfectLatticeRiordan R).entry n (k + 2) := by
  have hmat := congrArg (fun D : RiordanArray R ↦ D.toMatrix n k)
    (motzkinPrefixRiordan_eq_mul_inv_boundaryRiordan R)
  rw [RiordanArray.toMatrix_mul,
    ← (perfectLatticeRiordan R).isLowerTriangular_toMatrix.finsumMul_eq_ltMul,
    RiordanArray.toMatrix_apply,
    finsumMul_apply_eq_sum_finset_right _ _ n k (s := {k, k + 1, k + 2})] at hmat
  · have hmem1 : k ∉ ({k + 1, k + 2} : Finset ℕ) := by simp
    have hmem2 : k + 1 ∉ ({k + 2} : Finset ℕ) := by simp
    rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton] at hmat
    simp only [RiordanArray.toMatrix_apply, inv_boundaryRiordan_entry, le_rfl, Nat.sub_self,
      Nat.zero_le, and_self, ↓reduceIte, mul_one,
      show k ≤ k + 1 ∧ k + 1 - k ≤ 2 by omega,
      show k ≤ k + 2 ∧ k + 2 - k ≤ 2 by omega] at hmat
    simpa [add_assoc] using hmat
  · intro j hj
    rw [RiordanArray.toMatrix_apply, inv_boundaryRiordan_entry] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hj <;> first | exact absurd rfl hj | omega

/-- Natural-number form $d_{n, k} = \widehat{d}_{n, k} + \widehat{d}_{n, k + 1} +
\widehat{d}_{n, k + 2}$. -/
theorem motzkinPrefixEntry_eq_add_perfectLatticeEntry (n k : ℕ) :
    motzkinPrefixEntry n k =
      perfectLatticeEntry n k + perfectLatticeEntry n (k + 1) + perfectLatticeEntry n (k + 2) := by
  have h := motzkinPrefixRiordan_entry_eq_add_perfectLatticeRiordan ℤ n k
  simp only [motzkinPrefixRiordan_entry_eq_natCast, perfectLatticeRiordan_entry_eq_natCast] at h
  exact_mod_cast h

/-- Period-$3$ Toeplitz convolution $\widehat{d}_{n, k} = \sum_{j = k}^n d_{n, j} r_{j - k}$. -/
theorem perfectLatticeRiordan_entry_eq_sum_Icc_boundaryCoeff (R : Type*) [CommRing R] (n k : ℕ) :
    (perfectLatticeRiordan R).entry n k =
      ∑ j ∈ Finset.Icc k n, (motzkinPrefixRiordan R).entry n j * boundaryCoeff R (j - k) := by
  have hmat := congrArg (fun D : RiordanArray R ↦ D.toMatrix n k)
    (perfectLatticeRiordan_eq_mul_boundaryRiordan R)
  rw [RiordanArray.toMatrix_mul, ltMul_apply] at hmat
  simp only [RiordanArray.toMatrix_apply, boundaryRiordan_entry, mul_ite, mul_zero,
    ← Finset.sum_filter] at hmat
  have hset : (Finset.range (n + 1)).filter (fun j ↦ k ≤ j) = Finset.Icc k n := by
    ext j; simp [Finset.mem_Icc, Finset.mem_range]; omega
  rwa [hset] at hmat

private theorem sum_mul_boundaryCoeff_eq_sub_filter {R : Type*} [Ring R] (s : Finset ℕ)
    (a : ℕ → R) (c : ℕ → ℕ) :
    ∑ j ∈ s, a j * boundaryCoeff R (c j) =
      (∑ j ∈ s.filter (fun j ↦ c j % 3 = 0), a j) -
        (∑ j ∈ s.filter (fun j ↦ c j % 3 = 1), a j) := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases (show c j % 3 = 0 ∨ c j % 3 = 1 ∨ c j % 3 = 2 by omega) with h | h | h <;>
    simp [boundaryCoeff_def, h]

/-- **Alternating period-$3$ formula for $\widehat{d}_{n, k}$:**
$\widehat{d}_{n, k} = \sum_{k \le j \le n,\, j - k \equiv 0 \pmod 3} d_{n, j} -
\sum_{k \le j \le n,\, j - k \equiv 1 \pmod 3} d_{n, j}$. -/
theorem perfectLatticeRiordan_entry_eq_sub_sum_mod3 (R : Type*) [CommRing R] (n k : ℕ) :
    (perfectLatticeRiordan R).entry n k =
      (∑ j ∈ (Finset.Icc k n).filter (fun j ↦ (j - k) % 3 = 0),
          (motzkinPrefixRiordan R).entry n j) -
        (∑ j ∈ (Finset.Icc k n).filter (fun j ↦ (j - k) % 3 = 1),
          (motzkinPrefixRiordan R).entry n j) := by
  rw [perfectLatticeRiordan_entry_eq_sum_Icc_boundaryCoeff, sum_mul_boundaryCoeff_eq_sub_filter]

/-- First-column period-$3$ alternating sum for $a_n$ over any commutative ring `R`. -/
theorem perfectLatticeCount_cast_eq_sub_sum_mod3 (R : Type*) [CommRing R] (n : ℕ) :
    (perfectLatticeCount n : R) =
      (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j % 3 = 0),
          (motzkinPrefixRiordan R).entry n j) -
        (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j % 3 = 1),
          (motzkinPrefixRiordan R).entry n j) := by
  have h := perfectLatticeRiordan_entry_eq_sub_sum_mod3 R n 0
  have hIcc : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext j; simp
  simpa [hIcc] using h

/-- Integer specialization $a_n = \sum_{j \equiv 0 \pmod 3} d_{n, j} -
\sum_{j \equiv 1 \pmod 3} d_{n, j}$ over $\mathbb{Z}$. -/
theorem perfectLatticeCount_eq_sub_sum_mod3 (n : ℕ) :
    (perfectLatticeCount n : ℤ) =
      (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j % 3 = 0),
          (motzkinPrefixRiordan ℤ).entry n j) -
        (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j % 3 = 1),
          (motzkinPrefixRiordan ℤ).entry n j) :=
  perfectLatticeCount_cast_eq_sub_sum_mod3 ℤ n

/-- **Similarity conjugation of production matrices:** $P_{\widehat{D}} = R^{-1} P_{\mathcal{MP}} R$
in `Matrix.RowFinite ℕ R`. -/
theorem productionMatrix_perfectLatticeRiordan_eq_conj (R : Type*) [CommRing R] :
    (perfectLatticeRiordan R).productionMatrix =
      (boundaryRiordan R)⁻¹.toRowFinite * (motzkinPrefixRiordan R).productionMatrix *
        (boundaryRiordan R).toRowFinite := by
  rw [perfectLatticeRiordan_eq_mul_boundaryRiordan R, RiordanArray.productionMatrix_mul]

/-- **Powers of $P_{\widehat{D}}$ by conjugation:** $P_{\widehat{D}}^m = R^{-1} P_{\mathcal{MP}}^m
R$ for every $m \in \mathbb{N}$. -/
theorem productionMatrix_perfectLatticeRiordan_pow_eq_conj (R : Type*) [CommRing R] (m : ℕ) :
    (perfectLatticeRiordan R).productionMatrix ^ m =
      (boundaryRiordan R)⁻¹.toRowFinite * ((motzkinPrefixRiordan R).productionMatrix ^ m) *
        (boundaryRiordan R).toRowFinite := by
  rw [perfectLatticeRiordan_eq_mul_boundaryRiordan R, RiordanArray.productionMatrix_mul_pow]

/-- Row-power generation $\widehat{d}_{n, k} = (P_{\widehat{D}}^n)_{0, k}$ for
`perfectLatticeRiordan R`. -/
theorem perfectLatticeRiordan_entry_eq_productionMatrix_pow (R : Type*) [CommRing R] (n k : ℕ) :
    (perfectLatticeRiordan R).entry n k =
      ((perfectLatticeRiordan R).productionMatrix ^ n).val 0 k :=
  (perfectLatticeRiordan R).entry_eq_productionMatrix_pow (isNormalized_perfectLatticeRiordan R) n k

/-- Top-left power evaluation $(P_{\widehat{D}}^n)_{0, 0} = a_n$ over any commutative ring `R`. -/
@[simp]
theorem productionMatrix_perfectLatticeRiordan_pow_zero_zero (R : Type*) [CommRing R] (n : ℕ) :
    ((perfectLatticeRiordan R).productionMatrix ^ n).val 0 0 = (perfectLatticeCount n : R) := by
  rw [← perfectLatticeRiordan_entry_eq_productionMatrix_pow, perfectLatticeRiordan_entry_zero_right]

/-! ### 5. Combinatorial Endpoint Models, Errata Witnesses, and Period-3 Distribution -/

/-- **Weighted lattice-path interpretation of $d_{n, j}$:** `(motzkinPrefixRiordan R).entry n j`
equals the weighted sum over `MotzkinPath n 0 j` assigning weight `2` to level steps at height `0`
and weight `1` to all other steps. -/
theorem motzkinPrefixRiordan_entry_eq_motzkinWeightSum (R : Type*) [CommRing R] (n j : ℕ) :
    (motzkinPrefixRiordan R).entry n j =
      motzkinWeightSum (fun h ↦ if h = 0 then (2 : R) else 1) (fun _ ↦ 1) n 0 j := by
  induction n generalizing j with
  | zero =>
    rw [motzkinWeightSum_zero]
    cases j with
    | zero => simp
    | succ j =>
      simpa using (motzkinPrefixRiordan R).entry_eq_zero_of_lt (Nat.zero_lt_succ j)
  | succ n ih =>
    rw [motzkinWeightSum_succ_right]
    cases j with
    | zero =>
      simp only [↓reduceIte, zero_add, one_mul]
      rw [motzkinPrefixRiordan_entry_succ_zero, ih 0, ih 1]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul]
      rw [motzkinPrefixRiordan_entry_succ_succ, ih k, ih (k + 1), ih (k + 2)]

/-- Natural-number weighted lattice-path formula for `motzkinPrefixEntry n j`. -/
theorem motzkinPrefixEntry_eq_motzkinWeightSum (n j : ℕ) :
    motzkinPrefixEntry n j =
      motzkinWeightSum (fun h ↦ if h = 0 then 2 else 1) (fun _ ↦ 1) n 0 j := by
  induction n generalizing j with
  | zero =>
    rw [motzkinWeightSum_zero]
    cases j with
    | zero => simp
    | succ j => simpa using motzkinPrefixEntry_eq_zero_of_lt (Nat.zero_lt_succ j)
  | succ n ih =>
    rw [motzkinWeightSum_succ_right]
    have hrec0 : motzkinPrefixEntry (n + 1) 0 =
        2 * motzkinPrefixEntry n 0 + motzkinPrefixEntry n 1 := by
      have h := motzkinPrefixRiordan_entry_succ_zero ℤ n
      simp only [motzkinPrefixRiordan_entry_eq_natCast] at h
      exact_mod_cast h
    have hrecS : ∀ m, motzkinPrefixEntry (n + 1) (m + 1) =
        motzkinPrefixEntry n m + motzkinPrefixEntry n (m + 1) +
          motzkinPrefixEntry n (m + 2) := fun m ↦ by
      have h := motzkinPrefixRiordan_entry_succ_succ ℤ n m
      simp only [motzkinPrefixRiordan_entry_eq_natCast] at h
      exact_mod_cast h
    cases j with
    | zero =>
      simp only [↓reduceIte, zero_add, one_mul]
      rw [hrec0, ih 0, ih 1]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul]
      rw [hrecS k, ih k, ih (k + 1), ih (k + 2)]

private theorem motzkinWeightSum_one_one_eq_card (p j l : ℕ) :
    motzkinWeightSum (fun _ ↦ (1 : ℕ)) (fun _ ↦ 1) p j l = Fintype.card (MotzkinPath p j l) := by
  rw [motzkinWeightSum_def]
  have hw : ∀ ω : MotzkinPath p j l, ω.weight (fun _ ↦ (1 : ℕ)) (fun _ ↦ 1) = 1 := fun ω ↦ by
    rw [MotzkinPath.weight_eq_prod]
    exact Finset.prod_eq_one fun t _ ↦ by cases ω.step t <;> rfl
  simp [hw]

/-- Adjacent-column difference relation $d_{n, j} = |\mathrm{MotzkinPath}(n, 0, j)| +
d_{n, j + 1}$. -/
theorem motzkinPrefixEntry_eq_card_add_succ (n j : ℕ) :
    motzkinPrefixEntry n j = Fintype.card (MotzkinPath n 0 j) + motzkinPrefixEntry n (j + 1) := by
  simp_rw [← motzkinWeightSum_one_one_eq_card]
  induction n generalizing j with
  | zero =>
    rw [motzkinWeightSum_zero, motzkinPrefixEntry_eq_zero_of_lt (Nat.zero_lt_succ j), add_zero]
    cases j with
    | zero => simp
    | succ j => simpa using motzkinPrefixEntry_eq_zero_of_lt (Nat.zero_lt_succ j)
  | succ n ih =>
    rw [motzkinWeightSum_succ_right]
    cases j with
    | zero =>
      have h0 : motzkinPrefixEntry (n + 1) 0 =
          2 * motzkinPrefixEntry n 0 + motzkinPrefixEntry n 1 := by
        have h := motzkinPrefixRiordan_entry_succ_zero ℤ n
        simp only [motzkinPrefixRiordan_entry_eq_natCast] at h; exact_mod_cast h
      have h1 : motzkinPrefixEntry (n + 1) 1 =
          motzkinPrefixEntry n 0 + motzkinPrefixEntry n 1 + motzkinPrefixEntry n 2 := by
        have h := motzkinPrefixRiordan_entry_succ_succ ℤ n 0
        simp only [motzkinPrefixRiordan_entry_eq_natCast] at h; exact_mod_cast h
      simp only [zero_add, one_mul]
      rw [h0, h1]
      have ih0 := ih 0; have ih1 := ih 1
      rw [show 0 + 1 = 1 by rfl] at ih0
      rw [show 1 + 1 = 2 by rfl] at ih1
      omega
    | succ k =>
      have hk1 : motzkinPrefixEntry (n + 1) (k + 1) =
          motzkinPrefixEntry n k + motzkinPrefixEntry n (k + 1) +
            motzkinPrefixEntry n (k + 2) := by
        have h := motzkinPrefixRiordan_entry_succ_succ ℤ n k
        simp only [motzkinPrefixRiordan_entry_eq_natCast] at h; exact_mod_cast h
      have hk2 : motzkinPrefixEntry (n + 1) (k + 2) =
          motzkinPrefixEntry n (k + 1) + motzkinPrefixEntry n (k + 2) +
            motzkinPrefixEntry n (k + 3) := by
        have h := motzkinPrefixRiordan_entry_succ_succ ℤ n (k + 1)
        simp only [motzkinPrefixRiordan_entry_eq_natCast] at h; exact_mod_cast h
      simp only [one_mul]
      rw [hk1, hk2]
      have ih0 := ih k; have ih1 := ih (k + 1); have ih2 := ih (k + 2)
      rw [show k + 1 + 1 = k + 2 by rfl, show k + 2 + 1 = k + 3 by rfl] at *
      omega

/-- Exact unweighted path count recovery $d_{n, j} - d_{n, j + 1} =
|\mathrm{MotzkinPath}(n, 0, j)|$. -/
theorem motzkinPrefixEntry_sub_succ_eq_card (n j : ℕ) :
    motzkinPrefixEntry n j - motzkinPrefixEntry n (j + 1) = Fintype.card (MotzkinPath n 0 j) := by
  have h := motzkinPrefixEntry_eq_card_add_succ n j
  omega

/-- **Tail-sum combinatorial interpretation of $d_{n, j}$:** `motzkinPrefixEntry n j` equals the
number of unweighted Motzkin prefixes of length `n` ending at height `l ≥ j`. -/
theorem motzkinPrefixEntry_eq_sum_Icc_card (n j : ℕ) :
    motzkinPrefixEntry n j = ∑ l ∈ Finset.Icc j n, Fintype.card (MotzkinPath n 0 l) := by
  by_cases hjn : j ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjn
    clear hjn
    induction m generalizing j with
    | zero =>
      rw [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton,
        motzkinPrefixEntry_eq_card_add_succ j j,
        motzkinPrefixEntry_eq_zero_of_lt (Nat.lt_succ_self j), add_zero]
    | succ m ih =>
      have hlen : j + (m + 1) = j + 1 + m := by omega
      have hIcc : Finset.Icc j (j + 1 + m) = insert j (Finset.Icc (j + 1) (j + 1 + m)) := by
        ext l; simp [Finset.mem_Icc]; omega
      rw [hlen, hIcc, Finset.sum_insert (by simp), ← ih (j + 1),
        ← motzkinPrefixEntry_eq_card_add_succ (j + 1 + m) j]
  · rw [motzkinPrefixEntry_eq_zero_of_lt (Nat.lt_of_not_ge hjn),
      Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hjn), Finset.sum_empty]

private theorem card_motzkinPath_one_zero_one : Fintype.card (MotzkinPath 1 0 1) = 1 := by
  have hsum := motzkinPrefixCount_eq_sum_card 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, card_motzkinPath_zero_zero 1,
    Nat.motzkin_one] at hsum
  have hc1 : motzkinPrefixCount 1 = 2 := by
    rw [← perfectLatticeCount_succ, perfectLatticeCount_two]
  omega

/-- Counterexample at $n = 1, j = 0$ to the unweighted endpoint prose in Corollary 2.16:
$|\mathrm{MotzkinPath}(1, 0, 0)| = 1 \ne 2 = d_{1, 0}$. -/
theorem card_motzkinPath_one_zero_ne_motzkinPrefixEntry :
    Fintype.card (MotzkinPath 1 0 0) ≠ motzkinPrefixEntry 1 0 := by
  rw [card_motzkinPath_zero_zero, Nat.motzkin_one, motzkinPrefixEntry_zero_right,
    ← perfectLatticeCount_succ, perfectLatticeCount_two]
  decide

/-- Counterexample at $n = 1, k = 0$ showing that the strict endpoint inequality fails if $m_{n, j}$
is replaced literally by unweighted endpoint counts $|\mathrm{MotzkinPath}(n, 0, j)|$. -/
theorem not_unweighted_endpoint_strict_ineq_one :
    ¬ (∑ j ∈ (Finset.Icc 0 1).filter (fun j ↦ j % 3 = 1), Fintype.card (MotzkinPath 1 0 j) <
        ∑ j ∈ (Finset.Icc 0 1).filter (fun j ↦ j % 3 = 0), Fintype.card (MotzkinPath 1 0 j)) := by
  have h0 : (Finset.Icc 0 1).filter (fun j ↦ j % 3 = 0) = {0} := by decide
  have h1 : (Finset.Icc 0 1).filter (fun j ↦ j % 3 = 1) = {1} := by decide
  rw [h0, h1, Finset.sum_singleton, Finset.sum_singleton, card_motzkinPath_zero_zero,
    Nat.motzkin_one, card_motzkinPath_one_zero_one]
  exact lt_irrefl 1

/-- Counterexample at $n = 1$ showing that the unweighted residue-$0$ endpoint count does not equal
$3^{1 - 1} + a_1 = 2$. -/
theorem unweighted_endpoint_mod3_zero_one_ne :
    ∑ j ∈ (Finset.range 2).filter (fun j ↦ j % 3 = 0), Fintype.card (MotzkinPath 1 0 j) ≠
      3 ^ 0 + perfectLatticeCount 1 := by
  have h0 : (Finset.range 2).filter (fun j ↦ j % 3 = 0) = {0} := by decide
  rw [h0, Finset.sum_singleton, card_motzkinPath_zero_zero, Nat.motzkin_one, pow_zero,
    perfectLatticeCount_one]
  decide

/-- Strict positivity $\widehat{d}_{n, k} > 0$ for all $k \le n$. -/
theorem perfectLatticeEntry_pos {n k : ℕ} (hk : k ≤ n) : 0 < perfectLatticeEntry n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [perfectLatticeEntry_zero_right]
      exact perfectLatticeCount_pos (n + 1)
    | succ m =>
      rw [perfectLatticeEntry_succ_succ, motzkinPrefixEntry_eq_add_perfectLatticeEntry]
      have hm : 0 < perfectLatticeEntry n m := ih (Nat.le_of_succ_le_succ hk)
      omega

/-- Strict positivity $d_{n, k} > 0$ for all $k \le n$. -/
theorem motzkinPrefixEntry_pos {n k : ℕ} (hk : k ≤ n) : 0 < motzkinPrefixEntry n k := by
  rw [← perfectLatticeEntry_succ_succ]
  exact perfectLatticeEntry_pos (Nat.succ_le_succ hk)

/-- **Strict period-$3$ endpoint inequality over $\mathbb{Z}$:** for every $k \le n$,
$\sum_{k \le j \le n,\, j - k \equiv 1 \pmod 3} d_{n, j} <
\sum_{k \le j \le n,\, j - k \equiv 0 \pmod 3} d_{n, j}$. -/
theorem sum_mod3_one_lt_sum_mod3_zero_motzkinPrefixRiordan {n k : ℕ} (hk : k ≤ n) :
    (∑ j ∈ (Finset.Icc k n).filter (fun j ↦ (j - k) % 3 = 1),
        (motzkinPrefixRiordan ℤ).entry n j) <
      ∑ j ∈ (Finset.Icc k n).filter (fun j ↦ (j - k) % 3 = 0),
        (motzkinPrefixRiordan ℤ).entry n j := by
  have hdiff := perfectLatticeRiordan_entry_eq_sub_sum_mod3 ℤ n k
  rw [perfectLatticeRiordan_entry_eq_natCast] at hdiff
  have hpos : (0 : ℤ) < (perfectLatticeEntry n k : ℤ) :=
    Int.natCast_pos.mpr (perfectLatticeEntry_pos hk)
  linarith

/-- Production-power form of the strict period-$3$ endpoint inequality for
$m_{n, j} = (P_{\mathcal{MP}}^n)_{0, j}$ when $k \le n$. -/
theorem sum_mod3_one_lt_sum_mod3_zero_productionMatrix_pow {n k : ℕ} (hk : k ≤ n) :
    (∑ j ∈ (Finset.Icc k n).filter (fun j ↦ (j - k) % 3 = 1),
        ((motzkinPrefixRiordan ℤ).productionMatrix ^ n).val 0 j) <
      ∑ j ∈ (Finset.Icc k n).filter (fun j ↦ (j - k) % 3 = 0),
        ((motzkinPrefixRiordan ℤ).productionMatrix ^ n).val 0 j := by
  simp_rw [← motzkinPrefixRiordan_entry_eq_productionMatrix_pow]
  exact sum_mod3_one_lt_sum_mod3_zero_motzkinPrefixRiordan hk

/-- **Strict period-$3$ endpoint inequality over $\mathbb{N}$:** for every $k \le n$,
$\sum_{k \le j \le n,\, j - k \equiv 1 \pmod 3} d_{n, j} <
\sum_{k \le j \le n,\, j - k \equiv 0 \pmod 3} d_{n, j}$. -/
theorem sum_mod3_one_lt_sum_mod3_zero_motzkinPrefixEntry {n k : ℕ} (hk : k ≤ n) :
    (∑ j ∈ (Finset.Icc k n).filter (fun j ↦ (j - k) % 3 = 1), motzkinPrefixEntry n j) <
      ∑ j ∈ (Finset.Icc k n).filter (fun j ↦ (j - k) % 3 = 0), motzkinPrefixEntry n j := by
  have h := sum_mod3_one_lt_sum_mod3_zero_motzkinPrefixRiordan hk
  simp only [motzkinPrefixRiordan_entry_eq_natCast] at h
  exact_mod_cast h

/-- Period-$3$ row-sum component $E_r(n) = \sum_{0 \le j \le n,\, j \equiv r \pmod 3} d_{n, j}$ of
the Motzkin-prefix Riordan array. -/
noncomputable def endpointTotalMod3 (r n : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j % 3 = r % 3), motzkinPrefixEntry n j

/-- Unfolding formula for `endpointTotalMod3`. -/
theorem endpointTotalMod3_def (r n : ℕ) :
    endpointTotalMod3 r n =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j % 3 = r % 3), motzkinPrefixEntry n j := by
  rfl

/-- `endpointTotalMod3 r n` depends on `r` only modulo `3`. -/
@[simp]
theorem endpointTotalMod3_mod (r n : ℕ) :
    endpointTotalMod3 (r % 3) n = endpointTotalMod3 r n := by
  simp [endpointTotalMod3_def]

/-- Simplified filter formula for `endpointTotalMod3 r n` when `r < 3`. -/
theorem endpointTotalMod3_of_lt {r : ℕ} (hr : r < 3) (n : ℕ) :
    endpointTotalMod3 r n =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j % 3 = r), motzkinPrefixEntry n j := by
  simp [endpointTotalMod3_def, Nat.mod_eq_of_lt hr]

/-- Cast of `endpointTotalMod3 r n` into any commutative ring `R`. -/
theorem cast_endpointTotalMod3 (R : Type*) [CommRing R] (r n : ℕ) :
    (endpointTotalMod3 r n : R) =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j % 3 = r % 3),
        (motzkinPrefixRiordan R).entry n j := by
  rw [endpointTotalMod3_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (motzkinPrefixRiordan_entry_eq_natCast R n j).symm

/-- Row-sum identity $\sum_{j = 0}^n d_{n, j} = 3^n$ for `motzkinPrefixRiordan R`. -/
theorem sum_range_motzkinPrefixRiordan_entry (R : Type*) [CommRing R] (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (motzkinPrefixRiordan R).entry n j = (3 : R) ^ n := by
  let D := motzkinPrefixRiordan R
  have hftra := D.ltMulVec_toMatrix_apply (invOneSubX R) n
  simp only [coeff_invOneSubX, mul_one] at hftra
  have hsub : (1 - motzkinMultiplierSeries R) * (invOneSubX R).subst D.f = 1 := by
    have h := congrArg (fun φ : R⟦X⟧ ↦ φ.subst D.f) (one_sub_X_mul_invOneSubX R)
    rw [PowerSeries.subst_mul D.hasSubst_f, PowerSeries.subst_sub D.hasSubst_f,
      PowerSeries.subst_one, PowerSeries.subst_X D.hasSubst_f] at h
    simpa [D] using h
  have hmul : (1 - 3 * X) * (D.g * (invOneSubX R).subst D.f) = 1 := by
    rw [← mul_assoc, show D.g = motzkinPrefixSeries R from rfl,
      one_sub_three_X_mul_motzkinPrefixSeries R, hsub]
  have hgf : D.g * (invOneSubX R).subst D.f = invOneSubThreeX R := by
    calc
      D.g * (invOneSubX R).subst D.f
          = invOneSubThreeX R *
              ((1 - 3 * X) * (D.g * (invOneSubX R).subst D.f)) := by
            rw [← mul_assoc, invOneSubThreeX_mul_one_sub_three_mul_X, one_mul]
      _ = invOneSubThreeX R := by rw [hmul, mul_one]
  rw [hftra, hgf, coeff_invOneSubThreeX]

/-- Natural-number row-sum identity $\sum_{j = 0}^n d_{n, j} = 3^n$. -/
theorem sum_range_motzkinPrefixEntry (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), motzkinPrefixEntry n j = 3 ^ n := by
  have h := sum_range_motzkinPrefixRiordan_entry ℤ n
  simp only [motzkinPrefixRiordan_entry_eq_natCast] at h
  exact_mod_cast h

/-- Total partition $E_0(n) + E_1(n) + E_2(n) = 3^n$ for every $n \in \mathbb{N}$. -/
theorem endpointTotalMod3_add_eq_three_pow (n : ℕ) :
    endpointTotalMod3 0 n + endpointTotalMod3 1 n + endpointTotalMod3 2 n = 3 ^ n := by
  rw [endpointTotalMod3_of_lt (by decide), endpointTotalMod3_of_lt (by decide),
    endpointTotalMod3_of_lt (by decide), ← sum_range_motzkinPrefixEntry n,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with h | h | h <;> simp [h]

private theorem endpointTotalMod3_int_relations {n : ℕ} (hn : 1 ≤ n) :
    (endpointTotalMod3 0 n : ℤ) - (endpointTotalMod3 1 n : ℤ) = (perfectLatticeCount n : ℤ) ∧
      (endpointTotalMod3 1 n : ℤ) - (endpointTotalMod3 2 n : ℤ) = (perfectLatticeCount n : ℤ) := by
  have h0 : (endpointTotalMod3 0 n : ℤ) - (endpointTotalMod3 1 n : ℤ) =
      (perfectLatticeCount n : ℤ) := by
    rw [cast_endpointTotalMod3 ℤ 0 n, cast_endpointTotalMod3 ℤ 1 n]
    simpa using (perfectLatticeCount_eq_sub_sum_mod3 n).symm
  have h1 : (endpointTotalMod3 1 n : ℤ) - (endpointTotalMod3 2 n : ℤ) =
      (perfectLatticeCount n : ℤ) := by
    have hk1 := perfectLatticeRiordan_entry_eq_sub_sum_mod3 ℤ n 1
    have hset0 : (Finset.Icc 1 n).filter (fun j ↦ (j - 1) % 3 = 0) =
        (Finset.range (n + 1)).filter (fun j ↦ j % 3 = 1) := by
      ext j; simp [Finset.mem_Icc, Finset.mem_range]; omega
    have hset1 : (Finset.Icc 1 n).filter (fun j ↦ (j - 1) % 3 = 1) =
        (Finset.range (n + 1)).filter (fun j ↦ j % 3 = 2) := by
      ext j; simp [Finset.mem_Icc, Finset.mem_range]; omega
    have hd1 : (perfectLatticeRiordan ℤ).entry n 1 = (perfectLatticeCount n : ℤ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [perfectLatticeRiordan_entry_succ_succ, motzkinPrefixRiordan_entry_zero_right,
        perfectLatticeCount_succ]
    rw [hset0, hset1, hd1] at hk1
    rw [cast_endpointTotalMod3 ℤ 1 n, cast_endpointTotalMod3 ℤ 2 n]
    simpa using hk1.symm
  exact ⟨h0, h1⟩

/-- **Period-$3$ endpoint distribution ($r = 1$):** $E_1(n) = 3^{n - 1}$ for every $n \ge 1$. -/
theorem endpointTotalMod3_one {n : ℕ} (hn : 1 ≤ n) :
    endpointTotalMod3 1 n = 3 ^ (n - 1) := by
  obtain ⟨h0, h1⟩ := endpointTotalMod3_int_relations hn
  have htot := congrArg (Nat.cast : ℕ → ℤ) (endpointTotalMod3_add_eq_three_pow n)
  have hpow : (3 : ℤ) ^ n = 3 * (3 : ℤ) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using pow_succ' (3 : ℤ) m
  push_cast at htot
  rw [hpow] at htot
  exact_mod_cast (show (endpointTotalMod3 1 n : ℤ) = ((3 ^ (n - 1) : ℕ) : ℤ) by
    push_cast; linarith)

/-- **Period-$3$ endpoint distribution ($r = 0$):** $E_0(n) = 3^{n - 1} + a_n$ for $n \ge 1$. -/
theorem endpointTotalMod3_zero {n : ℕ} (hn : 1 ≤ n) :
    endpointTotalMod3 0 n = 3 ^ (n - 1) + perfectLatticeCount n := by
  have h0 := (endpointTotalMod3_int_relations hn).1
  have h1 := endpointTotalMod3_one hn
  exact_mod_cast (show (endpointTotalMod3 0 n : ℤ) =
      ((3 ^ (n - 1) + perfectLatticeCount n : ℕ) : ℤ) by
    rw [h1] at h0; push_cast at h0 ⊢; linarith)

/-- **Period-$3$ endpoint distribution ($r = 2$):** $E_2(n) = 3^{n - 1} - a_n$ for $n \ge 1$. -/
theorem endpointTotalMod3_two {n : ℕ} (hn : 1 ≤ n) :
    endpointTotalMod3 2 n = 3 ^ (n - 1) - perfectLatticeCount n := by
  have h2 := (endpointTotalMod3_int_relations hn).2
  have h1 := endpointTotalMod3_one hn
  have hle : perfectLatticeCount n ≤ 3 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact perfectLatticeCount_succ_le_three_pow m
  omega

/-- Cast form of `(E_0(n), E_1(n), E_2(n))` over any commutative ring `R` for $n \ge 1$. -/
theorem cast_endpointTotalMod3_eq (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (endpointTotalMod3 0 n : R) = (3 : R) ^ (n - 1) + (perfectLatticeCount n : R) ∧
      (endpointTotalMod3 1 n : R) = (3 : R) ^ (n - 1) ∧
      (endpointTotalMod3 2 n : R) = (3 : R) ^ (n - 1) - (perfectLatticeCount n : R) := by
  have hle : perfectLatticeCount n ≤ 3 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact perfectLatticeCount_succ_le_three_pow m
  refine ⟨?_, ?_, ?_⟩
  · rw [endpointTotalMod3_zero hn]; push_cast; rfl
  · rw [endpointTotalMod3_one hn]; push_cast; rfl
  · rw [endpointTotalMod3_two hn, Nat.cast_sub hle]; push_cast; rfl

/-- **Period-$3$ linear filter identity** over an arbitrary commutative ring `R`: for $n \ge 1$,
$\sum_{j = 0}^n u_{j \bmod 3}\, d_{n, j} = (u_0 + u_1 + u_2) 3^{n - 1} + (u_0 - u_2) a_n$. -/
theorem sum_period3_filter_motzkinPrefixRiordan (R : Type*) [CommRing R] (u : ℕ → R) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), u (j % 3) * (motzkinPrefixRiordan R).entry n j =
      (u 0 + u 1 + u 2) * (3 : R) ^ (n - 1) + (u 0 - u 2) * (perfectLatticeCount n : R) := by
  obtain ⟨h0, h1, h2⟩ := cast_endpointTotalMod3_eq R hn
  rw [cast_endpointTotalMod3, Nat.zero_mod, Finset.sum_filter] at h0
  rw [cast_endpointTotalMod3, show 1 % 3 = 1 by decide, Finset.sum_filter] at h1
  rw [cast_endpointTotalMod3, show 2 % 3 = 2 by decide, Finset.sum_filter] at h2
  have hsplit : ∑ j ∈ Finset.range (n + 1), u (j % 3) * (motzkinPrefixRiordan R).entry n j =
      u 0 * (∑ j ∈ Finset.range (n + 1),
          if j % 3 = 0 then (motzkinPrefixRiordan R).entry n j else 0) +
        u 1 * (∑ j ∈ Finset.range (n + 1),
          if j % 3 = 1 then (motzkinPrefixRiordan R).entry n j else 0) +
        u 2 * (∑ j ∈ Finset.range (n + 1),
          if j % 3 = 2 then (motzkinPrefixRiordan R).entry n j else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with h | h | h <;> simp [h]
  rw [hsplit, h0, h1, h2]
  ring

/-- Complex specialization of the period-$3$ filter identity for $u_0, u_1, u_2 \in \mathbb{C}$
and $n \ge 1$. -/
theorem sum_period3_filter_complex (u₀ u₁ u₂ : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
        (![u₀, u₁, u₂] ⟨j % 3, Nat.mod_lt j (by decide)⟩) *
          (motzkinPrefixRiordan ℂ).entry n j =
      (u₀ + u₁ + u₂) * (3 : ℂ) ^ (n - 1) + (u₀ - u₂) * (perfectLatticeCount n : ℂ) := by
  let u : ℕ → ℂ := fun r ↦ if r = 0 then u₀ else if r = 1 then u₁ else u₂
  have h := sum_period3_filter_motzkinPrefixRiordan ℂ u hn
  simp only [u, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with hj | hj | hj <;> simp [hj]

/-- **Primitive cube-root-of-unity evaluation ($\omega^j$):** for any primitive cube root of unity
$\omega \in \mathbb{C}$ and $n \ge 1$,
$\sum_{j = 0}^n d_{n, j} \omega^j = (1 - \omega^2) a_n$. -/
theorem sum_motzkinPrefixRiordan_mul_pow_primitiveRoot_three {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (motzkinPrefixRiordan ℂ).entry n j * ω ^ j =
      (1 - ω ^ 2) * (perfectLatticeCount n : ℂ) := by
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    have hg := hω.geom_sum_eq_zero (by decide : 1 < 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hg
    simpa [pow_zero, pow_one] using hg
  have hpow : ∀ j : ℕ, ω ^ j = ω ^ (j % 3) := fun j ↦ by
    conv_lhs => rw [← Nat.div_add_mod j 3]
    rw [pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  have hf := sum_period3_filter_motzkinPrefixRiordan ℂ (fun r ↦ ω ^ r) hn
  simp only [pow_zero, pow_one, hsum, zero_mul, zero_add] at hf
  rw [← hf]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hpow j, mul_comm]

/-- **Primitive cube-root-of-unity evaluation ($\omega^{2j}$):** for any primitive cube root of
unity $\omega \in \mathbb{C}$ and $n \ge 1$,
$\sum_{j = 0}^n d_{n, j} \omega^{2 j} = (1 - \omega) a_n$. -/
theorem sum_motzkinPrefixRiordan_mul_pow_two_primitiveRoot_three {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (motzkinPrefixRiordan ℂ).entry n j * ω ^ (2 * j) =
      (1 - ω) * (perfectLatticeCount n : ℂ) := by
  have hω2 : IsPrimitiveRoot (ω ^ 2) 3 := by
    simpa using hω.pow_of_coprime 2 (by decide)
  have h := sum_motzkinPrefixRiordan_mul_pow_primitiveRoot_three hω2 hn
  have h4 : (ω ^ 2) ^ 2 = ω := by
    calc
      (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω.pow_eq_one, one_mul]
  rw [h4] at h
  simpa only [pow_mul] using h

/-- Explicit evaluation at $\omega = e^{2 \pi i / 3}$ for $\sum_{j = 0}^n d_{n, j} \omega^j$. -/
theorem sum_motzkinPrefixRiordan_mul_exp_two_pi_I_div_three {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
        (motzkinPrefixRiordan ℂ).entry n j * Complex.exp (2 * Real.pi * Complex.I / 3) ^ j =
      (1 - Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2) * (perfectLatticeCount n : ℂ) :=
  sum_motzkinPrefixRiordan_mul_pow_primitiveRoot_three
    (by simpa using Complex.isPrimitiveRoot_exp 3 (by decide)) hn

/-- Explicit evaluation at $\omega = e^{2 \pi i / 3}$ for $\sum_{j = 0}^n d_{n, j} \omega^{2j}$. -/
theorem sum_motzkinPrefixRiordan_mul_exp_four_pi_I_div_three {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
        (motzkinPrefixRiordan ℂ).entry n j *
          Complex.exp (2 * Real.pi * Complex.I / 3) ^ (2 * j) =
      (1 - Complex.exp (2 * Real.pi * Complex.I / 3)) * (perfectLatticeCount n : ℂ) :=
  sum_motzkinPrefixRiordan_mul_pow_two_primitiveRoot_three
    (by simpa using Complex.isPrimitiveRoot_exp 3 (by decide)) hn

/-- Initial row sum $\sum_{k = 0}^0 \widehat{d}_{0, k} = 1$ of `perfectLatticeRiordan R`. -/
theorem sum_range_one_perfectLatticeRiordan_entry (R : Type*) [CommRing R] :
    ∑ k ∈ Finset.range 1, (perfectLatticeRiordan R).entry 0 k = 1 := by
  simp

/-- **Row sums of $\widehat{D}$:** for $n \ge 1$, $\sum_{k = 0}^n \widehat{d}_{n, k} = a_n +
3^{n - 1}$ over any commutative ring `R`. -/
theorem sum_range_perfectLatticeRiordan_entry (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (perfectLatticeRiordan R).entry n k =
      (perfectLatticeCount n : R) + (3 : R) ^ (n - 1) := by
  let D := perfectLatticeRiordan R
  have hftra := D.ltMulVec_toMatrix_apply (invOneSubX R) n
  simp only [coeff_invOneSubX, mul_one] at hftra
  have hsub : (1 - motzkinMultiplierSeries R) * (invOneSubX R).subst D.f = 1 := by
    have h := congrArg (fun φ : R⟦X⟧ ↦ φ.subst D.f) (one_sub_X_mul_invOneSubX R)
    rw [PowerSeries.subst_mul D.hasSubst_f, PowerSeries.subst_sub D.hasSubst_f,
      PowerSeries.subst_one, PowerSeries.subst_X D.hasSubst_f] at h
    simpa [D] using h
  have hinvA : (invOneSubX R).subst D.f = perfectLatticeSeries R := by
    calc
      (invOneSubX R).subst D.f
          = (perfectLatticeSeries R * (1 - motzkinMultiplierSeries R)) *
              (invOneSubX R).subst D.f := by
            rw [perfectLatticeSeries_mul_one_sub_motzkinMultiplierSeries R, one_mul]
      _ = perfectLatticeSeries R *
            ((1 - motzkinMultiplierSeries R) * (invOneSubX R).subst D.f) := by rw [mul_assoc]
      _ = perfectLatticeSeries R := by rw [hsub, mul_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hftra, hinvA, show D.g = perfectLatticeSeries R from rfl, ← sq,
    perfectLatticeSeries_sq_eq R, map_add, coeff_perfectLatticeSeries,
    coeff_succ_X_mul, coeff_invOneSubThreeX]
  simp

/-- Row-sum equality $\sum_{k = 0}^n \widehat{d}_{n, k} = E_0(n)$ over any commutative ring `R` for
$n \ge 1$. -/
theorem sum_range_perfectLatticeRiordan_entry_eq_endpointTotalMod3 (R : Type*) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (perfectLatticeRiordan R).entry n k =
      (endpointTotalMod3 0 n : R) := by
  rw [sum_range_perfectLatticeRiordan_entry R hn, (cast_endpointTotalMod3_eq R hn).1, add_comm]

/-- Natural-number row sums of $\widehat{D}$: $\sum_{k = 0}^n \widehat{d}_{n, k} = a_n + 3^{n - 1}
= E_0(n)$ for $n \ge 1$. -/
theorem sum_range_perfectLatticeEntry_eq_endpointTotalMod3 {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), perfectLatticeEntry n k = perfectLatticeCount n + 3 ^ (n - 1) ∧
      ∑ k ∈ Finset.range (n + 1), perfectLatticeEntry n k = endpointTotalMod3 0 n := by
  have h1 := sum_range_perfectLatticeRiordan_entry ℤ hn
  simp only [perfectLatticeRiordan_entry_eq_natCast] at h1
  have hnat : ∑ k ∈ Finset.range (n + 1), perfectLatticeEntry n k =
      perfectLatticeCount n + 3 ^ (n - 1) := by
    exact_mod_cast h1
  exact ⟨hnat, hnat.trans (( Nat.add_comm _ _ ).trans (endpointTotalMod3_zero hn).symm)⟩

end Papers.arxiv_2610_00775
