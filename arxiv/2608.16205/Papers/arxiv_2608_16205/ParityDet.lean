module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixuan Gu, Wei Qi, Yaoyu Cheng, "Transpose
   Symmetry of Injectivity over Commutative Semirings", arXiv:2608.16205,
   https://arxiv.org/abs/2608.16205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# Parity-Split Determinants over Non-Unital Commutative Semirings

This module formalizes Section 2 ("Parity notation") of Sixuan Gu, Wei Qi, and Yaoyu Cheng,
*Transpose Symmetry of Injectivity over Commutative Semirings* (`arXiv:2608.16205`).

Because a commutative semiring $R$ need not possess a multiplicative identity, empty products are
unavailable and signed determinants cannot subtract odd permutations from even ones. Instead, for
any ordered square matrix $M \in M_r(R)$ of positive size $r \ge 1$ and any parity
$e \in \mathbb{Z}/2\mathbb{Z}$, we define the even and odd determinant halves
$$\Delta_e(M) = \sum_{\substack{\pi \in S_r \\ \mathrm{par}(\pi) = e}} \prod_{i=1}^r m_{i,\pi(i)}$$
and prove the three fundamental parity identities: column swap shifts parity by $1$, two equal
columns force $\Delta_0(M) = \Delta_1(M)$, and paritywise Laplace expansion holds along the last
column for $r \ge 2$.

## Main declarations

* `Papers.arxiv_2608_16205.finNonemptyProd`: product of a nonempty `Fin r`-indexed family in a
  multiplicative magma without requiring `1`.
* `Papers.arxiv_2608_16205.permParity`: parity of a permutation in `ZMod 2`.
* `Papers.arxiv_2608_16205.parityDet`: parity-split determinant $\Delta_e(M)$ for $r \ge 1$.
* `Papers.arxiv_2608_16205.parityDet_swapCols`: Lemma 2(i), column swap shifts parity.
* `Papers.arxiv_2608_16205.parityDet_eq_of_eq_cols`: Lemma 2(ii), equal columns give
  $\Delta_0(M) = \Delta_1(M)$.
* `Papers.arxiv_2608_16205.parityDet_laplace_lastCol`: Lemma 2(iii), paritywise Laplace
  expansion in the last column.

## Source correspondence

* Section 2, equation (2.1): `parityDet`.
* Section 2, Lemma 2(i): `parityDet_swapCols`.
* Section 2, Lemma 2(ii): `parityDet_eq_of_eq_cols`.
* Section 2, Lemma 2(iii): `parityDet_laplace_lastCol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_16205

open scoped Matrix

/-! ### Nonempty products in a commutative semigroup -/

/-- Product of a nonempty `Fin r`-indexed tuple in a type with multiplication, defined without
requiring a multiplicative identity. -/
def finNonemptyProd {R : Type*} [Mul R] : ∀ {r : ℕ}, 1 ≤ r → (Fin r → R) → R
  | 0, hr, _ => absurd hr (by omega)
  | 1, _, w => w 0
  | m + 2, _, w => w 0 * finNonemptyProd (by omega) (fun i ↦ w i.succ)

@[simp]
theorem finNonemptyProd_one {R : Type*} [Mul R] (hr : 1 ≤ 1) (w : Fin 1 → R) :
    finNonemptyProd hr w = w 0 := rfl

@[simp]
theorem finNonemptyProd_succ_succ {R : Type*} [Mul R] {m : ℕ} (hr : 1 ≤ m + 2)
    (w : Fin (m + 2) → R) :
    finNonemptyProd hr w = w 0 * finNonemptyProd (by omega) (fun i ↦ w i.succ) := rfl

theorem finNonemptyProd_congr {R : Type*} [Mul R] {r : ℕ} (hr : 1 ≤ r) {w₁ w₂ : Fin r → R}
    (h : ∀ i, w₁ i = w₂ i) : finNonemptyProd hr w₁ = finNonemptyProd hr w₂ := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact h 0
    | succ m =>
      simp only [finNonemptyProd_succ_succ]
      rw [h 0, ih (by omega) (fun i ↦ h i.succ)]

theorem coe_finNonemptyProd {R : Type*} [CommSemigroup R] {r : ℕ} (hr : 1 ≤ r) (w : Fin r → R) :
    ((finNonemptyProd hr w : R) : WithOne R) = ∏ i : Fin r, (w i : WithOne R) := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [finNonemptyProd_one]
    | succ m =>
      rw [finNonemptyProd_succ_succ, WithOne.coe_mul, Fin.prod_univ_succ]
      congr 1
      exact ih (by omega) (fun i ↦ w i.succ)

theorem finNonemptyProd_perm {R : Type*} [CommSemigroup R] {r : ℕ} (hr : 1 ≤ r)
    (σ : Equiv.Perm (Fin r)) (w : Fin r → R) :
    finNonemptyProd hr (fun i ↦ w (σ i)) = finNonemptyProd hr w := by
  apply WithOne.coe_inj.mp
  rw [coe_finNonemptyProd, coe_finNonemptyProd]
  exact Equiv.prod_comp σ (fun i ↦ (w i : WithOne R))

theorem finNonemptyProd_succAbove {R : Type*} [CommSemigroup R] {m : ℕ} (p : Fin (m + 2))
    (w : Fin (m + 2) → R) :
    finNonemptyProd (by omega : 1 ≤ m + 2) w =
      w p * finNonemptyProd (by omega : 1 ≤ m + 1) (fun i ↦ w (p.succAbove i)) := by
  apply WithOne.coe_inj.mp
  rw [coe_finNonemptyProd, WithOne.coe_mul, coe_finNonemptyProd]
  exact Fin.prod_univ_succAbove (fun i ↦ (w i : WithOne R)) p

theorem finNonemptyProd_mul_left {R : Type*} [NonUnitalCommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (c : R) (p : Fin r) (w : Fin r → R) :
    c * finNonemptyProd hr w = finNonemptyProd hr (Function.update w p (c * w p)) := by
  apply WithOne.coe_inj.mp
  rw [WithOne.coe_mul, coe_finNonemptyProd, coe_finNonemptyProd]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  simp only [Function.update_self, WithOne.coe_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hip : i ≠ p := (Finset.mem_erase.mp hi).1
  simp [Function.update_of_ne hip]

theorem finNonemptyProd_mul_right {R : Type*} [NonUnitalCommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (c : R) (p : Fin r) (w : Fin r → R) :
    finNonemptyProd hr w * c = finNonemptyProd hr (Function.update w p (w p * c)) := by
  rw [mul_comm, finNonemptyProd_mul_left hr c p w]
  refine finNonemptyProd_congr hr fun i ↦ ?_
  by_cases hip : i = p
  · subst hip; simp [mul_comm]
  · simp [Function.update_of_ne hip]

private theorem finNonemptyProd_update_add {R : Type*} [NonUnitalCommSemiring R] {r : ℕ}
    (hr : 1 ≤ r) (p : Fin r) (a b : R) (w : Fin r → R) :
    finNonemptyProd hr (Function.update w p a) +
      finNonemptyProd hr (Function.update w p b) =
    finNonemptyProd hr (Function.update w p (a + b)) := by
  have h1 : ((finNonemptyProd hr (Function.update w p a) : R) : WithOne R) =
      (a : WithOne R) * ∏ i ∈ Finset.univ.erase p, (w i : WithOne R) := by
    rw [coe_finNonemptyProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have h2 : ((finNonemptyProd hr (Function.update w p b) : R) : WithOne R) =
      (b : WithOne R) * ∏ i ∈ Finset.univ.erase p, (w i : WithOne R) := by
    rw [coe_finNonemptyProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have h3 : ((finNonemptyProd hr (Function.update w p (a + b)) : R) : WithOne R) =
      ((a + b : R) : WithOne R) * ∏ i ∈ Finset.univ.erase p, (w i : WithOne R) := by
    rw [coe_finNonemptyProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  generalize hq : (∏ i ∈ Finset.univ.erase p, (w i : WithOne R)) = q at h1 h2 h3
  cases q with
  | one =>
    simp only [mul_one, WithOne.coe_inj] at h1 h2 h3
    rw [h1, h2, h3]
  | coe c =>
    simp only [← WithOne.coe_mul, WithOne.coe_inj] at h1 h2 h3
    rw [h1, h2, h3, add_mul]

theorem finNonemptyProd_sum_col {R : Type*} [NonUnitalCommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (p : Fin r) {ι : Type*} (s : Finset ι) (f : ι → R) (w : Fin r → R) :
    (∑ k ∈ s, finNonemptyProd hr (Function.update w p (f k))) =
      finNonemptyProd hr (Function.update w p (∑ k ∈ s, f k)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply WithOne.coe_inj.mp
    rw [coe_finNonemptyProd]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
    generalize (∏ i ∈ Finset.univ.erase p,
      (Function.update w p (0 : R) i : WithOne R)) = q
    cases q with
    | one => simp
    | coe a => rw [← WithOne.coe_mul, zero_mul]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.sum_insert ha]
    exact finNonemptyProd_update_add hr p (f a) (∑ k ∈ s, f k) w

/-! ### Permutation parity in `ZMod 2` -/

/-- Parity of a permutation `π` of `Fin r`, valued in `ZMod 2` (`0` for even, `1` for odd). -/
def permParity {r : ℕ} (π : Equiv.Perm (Fin r)) : ZMod 2 :=
  if Equiv.Perm.sign π = 1 then 0 else 1

@[simp]
theorem permParity_one {r : ℕ} : permParity (1 : Equiv.Perm (Fin r)) = 0 := by
  simp [permParity]

theorem permParity_mul {r : ℕ} (π σ : Equiv.Perm (Fin r)) :
    permParity (π * σ) = permParity π + permParity σ := by
  simp only [permParity, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    simp only [hπ, hσ, mul_one, one_mul, ↓reduceIte] <;>
    decide

@[simp]
theorem permParity_inv {r : ℕ} (π : Equiv.Perm (Fin r)) :
    permParity π⁻¹ = permParity π := by
  simp [permParity]

theorem permParity_swap {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    permParity (Equiv.swap i j) = 1 := by
  simp [permParity, Equiv.Perm.sign_swap hij]

private theorem natCast_zmod2_of_even {n : ℕ} (h : Even n) : (n : ZMod 2) = 0 := by
  rcases h with ⟨k, rfl⟩
  rw [Nat.cast_add]
  exact CharTwo.add_self_eq_zero _

private theorem natCast_zmod2_of_odd {n : ℕ} (h : Odd n) : (n : ZMod 2) = 1 := by
  rcases h with ⟨k, rfl⟩
  rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
    zero_mul, zero_add, Nat.cast_one]

private theorem permParity_decomposeFin'Symm {m : ℕ} (t : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 1))) :
    permParity (Equiv.Perm.decomposeFin'Symm t σ) = (t.val : ZMod 2) + permParity σ := by
  simp only [permParity, Equiv.Perm.sign_decomposeFin'Symm]
  rcases Nat.even_or_odd t.val with hev | hodd
  · have hpow : ((-1 : ℤˣ) ^ t.val) = 1 := Even.neg_one_pow hev
    rw [hpow, one_mul, natCast_zmod2_of_even hev, zero_add]
  · have hpow : ((-1 : ℤˣ) ^ t.val) = -1 := Odd.neg_one_pow hodd
    rw [hpow, natCast_zmod2_of_odd hodd]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      simp only [hσ, mul_one, ↓reduceIte] <;>
      decide

/-! ### Parity-split determinant `Δ_e(M)` and Lemma 2 -/

/-- The parity-split determinant `Δ_e(M)` of an ordered square matrix `M` of positive size
`r ≥ 1`, defined as the sum over permutations `π` of parity `e : ZMod 2` of `∏ i, M i (π i)`. -/
def parityDet {R : Type*} [NonUnitalCommSemiring R] {r : ℕ} (hr : 1 ≤ r) (e : ZMod 2)
    (M : Matrix (Fin r) (Fin r) R) : R :=
  ∑ π : Equiv.Perm (Fin r) with permParity π = e,
    finNonemptyProd hr fun i ↦ M i (π i)

@[simp]
theorem parityDet_one_zero {R : Type*} [NonUnitalCommSemiring R] (hr : 1 ≤ 1)
    (M : Matrix (Fin 1) (Fin 1) R) :
    parityDet hr 0 M = M 0 0 := by
  unfold parityDet
  rw [Finset.univ_unique]
  simp [Finset.sum_filter, permParity]

@[simp]
theorem parityDet_one_one {R : Type*} [NonUnitalCommSemiring R] (hr : 1 ≤ 1)
    (M : Matrix (Fin 1) (Fin 1) R) :
    parityDet hr 1 M = 0 := by
  unfold parityDet
  rw [Finset.univ_unique]
  simp [Finset.sum_filter, permParity]

/-- **Lemma 2(i) (Column swap)**: If `M'` is obtained from an ordered square matrix `M` of
positive size by interchanging two distinct columns `c₁ ≠ c₂`, then
`Δ_e(M') = Δ_{e + 1}(M)`. -/
theorem parityDet_swapCols {R : Type*} [NonUnitalCommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (e : ZMod 2) (M : Matrix (Fin r) (Fin r) R) {c₁ c₂ : Fin r} (hc : c₁ ≠ c₂) :
    parityDet hr e (fun i j ↦ M i (Equiv.swap c₁ c₂ j)) = parityDet hr (e + 1) M := by
  unfold parityDet
  refine Finset.sum_nbij (fun π ↦ Equiv.swap c₁ c₂ * π) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [permParity_mul, permParity_swap hc, hπ, add_comm]
  · intro π₁ _ π₂ _ h
    exact mul_left_cancel h
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨Equiv.swap c₁ c₂ * σ, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [permParity_mul, permParity_swap hc, hσ, add_comm (1 : ZMod 2) (e + 1),
        add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · ext i
      simp
  · intro π _
    rfl

/-- **Lemma 2(ii) (Equal columns)**: If an ordered square matrix `M` of positive size has two
equal columns, then `Δ_0(M) = Δ_1(M)`. -/
theorem parityDet_eq_of_eq_cols {R : Type*} [NonUnitalCommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (M : Matrix (Fin r) (Fin r) R) {c₁ c₂ : Fin r} (hc : c₁ ≠ c₂)
    (heq : ∀ i, M i c₁ = M i c₂) :
    parityDet hr 0 M = parityDet hr 1 M := by
  have hswap : (fun i j ↦ M i (Equiv.swap c₁ c₂ j)) = M := by
    ext i j
    by_cases hj1 : j = c₁
    · subst hj1; simp [heq i]
    · by_cases hj2 : j = c₂
      · subst hj2; simp [heq i]
      · simp [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  have h := parityDet_swapCols hr 0 M hc
  rw [hswap, zero_add] at h
  exact h

/-- Transpose invariance of `parityDet`: `Δ_e(Mᵀ) = Δ_e(M)`. -/
theorem parityDet_transpose {R : Type*} [NonUnitalCommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (e : ZMod 2) (M : Matrix (Fin r) (Fin r) R) :
    parityDet hr e Mᵀ = parityDet hr e M := by
  unfold parityDet
  refine Finset.sum_nbij (fun π ↦ π⁻¹) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [permParity_inv, hπ]
  · intro π₁ _ π₂ _ h
    exact inv_injective h
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨σ⁻¹, ?_, inv_inv σ⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [permParity_inv, hσ]
  · intro π _
    calc
      (finNonemptyProd hr fun i ↦ Mᵀ i (π i))
          = finNonemptyProd hr fun i ↦ M (π i) i := rfl
      _ = finNonemptyProd hr fun i ↦ M (π (π⁻¹ i)) (π⁻¹ i) :=
          (finNonemptyProd_perm hr π⁻¹ fun i ↦ M (π i) i).symm
      _ = finNonemptyProd hr fun i ↦ M i (π⁻¹ i) :=
          finNonemptyProd_congr hr fun i ↦ by simp

/-- Paritywise Laplace expansion along the first column for size `m + 2`. -/
private theorem parityDet_laplace_firstCol {R : Type*} [NonUnitalCommSemiring R] {m : ℕ}
    (e : ZMod 2) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    parityDet (by omega) e M =
      ∑ t : Fin (m + 2), M t 0 *
        parityDet (by omega) (e + (t.val : ZMod 2))
          (M.submatrix t.succAbove Fin.succ) := by
  rw [← parityDet_transpose]
  unfold parityDet
  have hbij : ∑ π : Equiv.Perm (Fin (m + 2)) with permParity π = e,
      finNonemptyProd (by omega) (fun i ↦ Mᵀ i (π i)) =
      ∑ p : Fin (m + 2) × Equiv.Perm (Fin (m + 1)) with
        (p.1.val : ZMod 2) + permParity p.2 = e,
        M p.1 0 * finNonemptyProd (by omega) (fun j ↦ M (p.1.succAbove (p.2 j)) j.succ) := by
    refine Finset.sum_nbij (fun π ↦ Equiv.Perm.decomposeFin' π) ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have hdecomp := Equiv.Perm.decomposeFin'.symm_apply_apply π
      rw [Equiv.Perm.decomposeFin'_symm] at hdecomp
      rw [← hdecomp, permParity_decomposeFin'Symm] at hπ
      exact hπ
    · intro π₁ _ π₂ _ h
      exact Equiv.Perm.decomposeFin'.injective h
    · intro ⟨t, σ⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨Equiv.Perm.decomposeFin'Symm t σ, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [permParity_decomposeFin'Symm]; exact hp
      · rw [← Equiv.Perm.decomposeFin'_symm]
        exact Equiv.Perm.decomposeFin'.apply_symm_apply (t, σ)
    · intro π _
      have hdecomp := Equiv.Perm.decomposeFin'.symm_apply_apply π
      rw [Equiv.Perm.decomposeFin'_symm] at hdecomp
      set t := (Equiv.Perm.decomposeFin' π).1
      set σ := (Equiv.Perm.decomposeFin' π).2
      conv_lhs => rw [← hdecomp]
      rw [finNonemptyProd_succ_succ]
      simp only [Matrix.transpose_apply, Equiv.Perm.decomposeFin'Symm_zero,
        Equiv.Perm.decomposeFin'Symm_succ]
  rw [hbij]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hcond : ∀ σ : Equiv.Perm (Fin (m + 1)),
      ((t.val : ZMod 2) + permParity σ = e) ↔ (permParity σ = e + (t.val : ZMod 2)) := by
    intro σ
    constructor
    · intro h
      calc
        permParity σ = (t.val : ZMod 2) + ((t.val : ZMod 2) + permParity σ) := by
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        _ = (t.val : ZMod 2) + e := by rw [h]
        _ = e + (t.val : ZMod 2) := add_comm _ _
    · intro h
      calc
        (t.val : ZMod 2) + permParity σ = (t.val : ZMod 2) + (e + (t.val : ZMod 2)) := by rw [h]
        _ = e + ((t.val : ZMod 2) + (t.val : ZMod 2)) := by ring
        _ = e := by rw [CharTwo.add_self_eq_zero, add_zero]
  simp_rw [hcond, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  exact parityDet_transpose (by omega) (e + (t.val : ZMod 2))
    (M.submatrix t.succAbove Fin.succ)

private def moveLastToFirstPerm (m : ℕ) : Equiv.Perm (Fin (m + 2)) :=
  (finRotate (m + 2))⁻¹

private theorem moveLastToFirstPerm_zero (m : ℕ) :
    moveLastToFirstPerm m 0 = Fin.last (m + 1) :=
  (finRotate (m + 2)).symm_apply_eq.mpr finRotate_last.symm

private theorem moveLastToFirstPerm_succ (m : ℕ) (j : Fin (m + 1)) :
    moveLastToFirstPerm m j.succ = j.castSucc := by
  refine (finRotate (m + 2)).symm_apply_eq.mpr ?_
  ext
  rw [coe_finRotate, ite_eq_right (Fin.castSucc_ne_last j)]
  simp

private theorem permParity_moveLastToFirstPerm (m : ℕ) :
    permParity (moveLastToFirstPerm m) = ((m + 1 : ℕ) : ZMod 2) := by
  have hsign : (moveLastToFirstPerm m).sign = (-1) ^ (m + 1) := by
    simp [moveLastToFirstPerm, sign_finRotate]
  simp only [permParity, hsign]
  rcases Nat.even_or_odd (m + 1) with hev | hodd
  · have hpow : ((-1 : ℤˣ) ^ (m + 1)) = 1 := Even.neg_one_pow hev
    rw [hpow, natCast_zmod2_of_even hev]
    rfl
  · have hpow : ((-1 : ℤˣ) ^ (m + 1)) = -1 := Odd.neg_one_pow hodd
    rw [hpow, natCast_zmod2_of_odd hodd]
    decide

private theorem parityDet_permCols {R : Type*} [NonUnitalCommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (e : ZMod 2) (M : Matrix (Fin r) (Fin r) R) (τ : Equiv.Perm (Fin r)) :
    parityDet hr e (fun i j ↦ M i (τ j)) = parityDet hr (e + permParity τ) M := by
  unfold parityDet
  refine Finset.sum_nbij (fun π ↦ τ * π) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [permParity_mul, hπ, add_comm]
  · intro π₁ _ π₂ _ h
    exact mul_left_cancel h
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨τ⁻¹ * σ, ?_, mul_inv_cancel_left τ σ⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [permParity_mul, permParity_inv, hσ, add_comm (permParity τ) (e + permParity τ),
      add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro π _
    rfl

/-- **Lemma 2(iii) (Paritywise Laplace expansion in the last column)**: For an ordered square
matrix `M` of size `m + 2 ≥ 2`, expanding along the last column `Fin.last (m + 1)` gives
`Δ_e(M) = ∑ t, M t (last) * Δ_{e + t + (m + 1)}(M_{\hat t, \widehat{last}})`. -/
theorem parityDet_laplace_lastCol {R : Type*} [NonUnitalCommSemiring R] {m : ℕ}
    (e : ZMod 2) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    parityDet (by omega) e M =
      ∑ t : Fin (m + 2), M t (Fin.last (m + 1)) *
        parityDet (by omega) (e + (t.val : ZMod 2) + ((m + 1 : ℕ) : ZMod 2))
          (M.submatrix t.succAbove (Fin.last (m + 1)).succAbove) := by
  let M' : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
    fun i j ↦ M i (moveLastToFirstPerm m j)
  have hM : parityDet (by omega) e M =
      parityDet (by omega) (e + ((m + 1 : ℕ) : ZMod 2)) M' := by
    have h := parityDet_permCols (by omega) (e + ((m + 1 : ℕ) : ZMod 2)) M (moveLastToFirstPerm m)
    rw [permParity_moveLastToFirstPerm, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h
    exact h.symm
  rw [hM, parityDet_laplace_firstCol]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hcol0 : M' t 0 = M t (Fin.last (m + 1)) := by
    simp [M', moveLastToFirstPerm_zero]
  have hsub : M'.submatrix t.succAbove Fin.succ =
      M.submatrix t.succAbove (Fin.last (m + 1)).succAbove := by
    rw [Fin.succAbove_last]
    ext i j
    exact congrArg (M (t.succAbove i)) (moveLastToFirstPerm_succ m j)
  have hpar : e + ((m + 1 : ℕ) : ZMod 2) + (t.val : ZMod 2) =
      e + (t.val : ZMod 2) + ((m + 1 : ℕ) : ZMod 2) := by
    ring
  rw [hcol0, hsub, hpar]

/-- Linearity of `parityDet` in a single column `c`: summing over `j` with weights `v j`
replaces column `c` by the weighted sum of columns. -/
theorem sum_parityDet_updateCol {R : Type*} [NonUnitalCommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (e : ZMod 2) {ι : Type*} (s : Finset ι) (c : Fin r) (M : ι → Matrix (Fin r) (Fin r) R)
    (hconst : ∀ j₁ j₂ i k, k ≠ c → M j₁ i k = M j₂ i k)
    (v : ι → R) :
    (∑ j ∈ s, parityDet hr e (M j) * v j) =
      parityDet hr e (fun i k ↦ if k = c then ∑ j ∈ s, M j i c * v j else
        if hne : s.Nonempty then M hne.choose i k else 0) := by
  by_cases hs : s.Nonempty
  · unfold parityDet
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    let p : Fin r := π⁻¹ c
    have hπp : π p = c := Equiv.apply_symm_apply π c
    have hterm : ∀ j ∈ s,
        (finNonemptyProd hr fun i ↦ M j i (π i)) * v j =
          finNonemptyProd hr (Function.update
            (fun i ↦ if π i = c then (0 : R) else M hs.choose i (π i))
            p (M j p c * v j)) := by
      intro j _
      rw [finNonemptyProd_mul_right hr (v j) p]
      refine finNonemptyProd_congr hr fun i ↦ ?_
      by_cases hip : i = p
      · subst hip
        simp [Function.update_self, hπp]
      · have hne : π i ≠ c := fun h ↦ hip (π.injective (h.trans hπp.symm))
        simp [Function.update_of_ne hip, hne, hconst j hs.choose i (π i) hne]
    rw [Finset.sum_congr rfl hterm, finNonemptyProd_sum_col hr p s (fun j ↦ M j p c * v j)]
    refine finNonemptyProd_congr hr fun i ↦ ?_
    by_cases hip : i = p
    · subst hip
      simp [Function.update_self, hπp]
    · have hne : π i ≠ c := fun h ↦ hip (π.injective (h.trans hπp.symm))
      simp [Function.update_of_ne hip, hne, hs]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    simp only [Finset.sum_empty, Finset.not_nonempty_empty, ↓reduceDIte]
    unfold parityDet
    refine (Finset.sum_eq_zero fun π _ ↦ ?_).symm
    let p : Fin r := π⁻¹ c
    have hπp : π p = c := Equiv.apply_symm_apply π c
    apply WithOne.coe_inj.mp
    rw [coe_finNonemptyProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    simp only [hπp, ↓reduceIte, ite_self, Finset.prod_const]
    induction (Finset.univ.erase p).card with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mul_assoc, ← WithOne.coe_mul, zero_mul, ih]

end Papers.arxiv_2608_16205
