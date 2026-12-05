module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004,
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2606_22004.FSymmetryAndRecursion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Asymmetric Five-Vertex Model: Explicit Determinantal Formulae for `F` and `FT`

This module formalizes Subsection 2.2 ("Explicit expressions for $F$ and $\widetilde{F}$") of
`arXiv:2606.22004`: Proposition 2.4 (`vandermondeDet`, `phiF`, `phiFT`, `formulaFDet`,
`formulaFTDet`, permutation-sum and determinantal formulas), and the homogeneous specialization
(`uRt = 1`) to type-A Grothendieck bialternants.

## Source correspondence

* `sections/two.tex` (lines 133-208): Proposition 2.4 and the
  homogeneous Grothendieck remark.
-/

public section

namespace Papers.arxiv_2606_22004

open scoped BigOperators

section FormulaDefs

variable {K : Type*} [Field K]

private lemma w3_div_w1_special {r α z₁ z₂ : K} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (hα : α ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hne : z₂ ^ 2 ≠ z₁ ^ 2)
    {u s : K} (hs : s = 1 ∨ s = -1) (hu : u = s * r * z₁) :
    weightW3 α ((u / z₂) ^ 2) / weightW1 r α ((u / z₂) ^ 2) =
      z₁ ^ 2 * (1 - r ^ 2) / (α ^ 2 * (z₁ ^ 2 - z₂ ^ 2)) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> ring
  have hd : z₁ ^ 2 - z₂ ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hu2 : (u / z₂) ^ 2 = r ^ 2 * z₁ ^ 2 / z₂ ^ 2 := by rw [hu]; field_simp [hz₂]; rw [hs2]
  rw [weightW3_apply, weightW1_apply, hu2]; field_simp [hr1, hr0, hα, hz₁, hz₂, hd]

private lemma lPrime_row_left_false_bonds {N : ℕ} {r α : K}
    (uRt : Fin N → K) (z : K) (bot top : Fin N → Bool) (h : Fin (N + 1) → Bool)
    (h0 : h 0 = false) (m : ℕ) (hbot : ∀ j : Fin N, j.1 < m → bot j = false)
    (hfac : ∀ j : Fin N, j.1 < m →
      vertexEntry (lPrimeMatrix r α (uRt j / z)) (h j.castSucc) (bot j) (h j.succ) (top j) ≠
        0) :
    ∀ t : ℕ, t ≤ m → ∀ ht : t < N + 1, h ⟨t, ht⟩ = false := by
  intro t ht; induction t with
  | zero => intro _; exact h0
  | succ k ih =>
      intro hk; have hf := hfac ⟨k, by omega⟩ (by simp; omega)
      change vertexEntry (lPrimeMatrix r α (uRt ⟨k, by omega⟩ / z)) (h ⟨k, by omega⟩)
        (bot ⟨k, by omega⟩) (h ⟨k + 1, hk⟩) (top ⟨k, by omega⟩) ≠ 0 at hf
      rw [ih (by omega) (by omega), hbot ⟨k, by omega⟩ (by simp; omega)] at hf
      rcases hv : h ⟨k + 1, hk⟩ with _ | _
      · rfl
      · exfalso; rw [hv, vertexEntry_lPrime_eq] at hf; cases top ⟨k, by omega⟩ <;> simp at hf

private lemma lPrime_row_right_true_bonds {N : ℕ} {r α : K}
    (uRt : Fin N → K) (z : K) (bot top : Fin N → Bool) (h : Fin (N + 1) → Bool)
    (m : ℕ) (hm_lt : m < N + 1) (hm : h ⟨m, hm_lt⟩ = true)
    (htop : ∀ j : Fin N, m ≤ j.1 → top j = false)
    (hfac : ∀ j : Fin N, m ≤ j.1 →
      vertexEntry (lPrimeMatrix r α (uRt j / z)) (h j.castSucc) (bot j) (h j.succ) (top j) ≠
        0) :
    ∀ t : ℕ, m ≤ t → ∀ ht : t < N + 1, h ⟨t, ht⟩ = true := by
  intro t ht; induction t with
  | zero => intro _; obtain rfl : m = 0 := Nat.le_zero.mp ht; exact hm
  | succ k ih =>
      intro hk; rcases Nat.eq_or_lt_of_le ht with rfl | hlt
      · exact hm
      · have hf := hfac ⟨k, by omega⟩ (by simp; omega)
        change vertexEntry (lPrimeMatrix r α (uRt ⟨k, by omega⟩ / z)) (h ⟨k, by omega⟩)
          (bot ⟨k, by omega⟩) (h ⟨k + 1, hk⟩) (top ⟨k, by omega⟩) ≠ 0 at hf
        rw [ih (by omega) (by omega), htop ⟨k, by omega⟩ (by simp; omega)] at hf
        rcases hr : h ⟨k + 1, hk⟩ with _ | _
        · exfalso; rw [hr, vertexEntry_lPrime_eq] at hf
          cases bot ⟨k, by omega⟩ <;> simp at hf
        · rfl

/-- Vandermonde determinant `Δ(z) = ∏_{i < j} (z j - z i)`. -/
def vandermondeDet {k : ℕ} (z : Fin k → K) : K :=
  ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (z j - z i)

theorem vandermondeDet_def {k : ℕ} (z : Fin k → K) :
    vandermondeDet z = ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (z j - z i) := by rfl

theorem vandermondeDet_eq_det_vandermonde {k : ℕ} (z : Fin k → K) :
    vandermondeDet z = (Matrix.vandermonde z).det := (Matrix.det_vandermonde z).symm

/-- Single-particle function `φ(x, √z)` from `(2.23)` (`1`-based `x ≥ 1`). -/
def phiF (r α : K) (uRt : ℕ → K) (zRt : K) (x : ℕ) : K :=
  (r * zRt / (α * uRt x)) *
    ∏ i ∈ Finset.Ico 1 x, (uRt i ^ 2 - r ^ 2 * zRt ^ 2) / (uRt i ^ 2 * (1 - r ^ 2))

theorem phiF_def (r α : K) (uRt : ℕ → K) (zRt : K) (x : ℕ) :
    phiF r α uRt zRt x =
      (r * zRt / (α * uRt x)) *
        ∏ i ∈ Finset.Ico 1 x, (uRt i ^ 2 - r ^ 2 * zRt ^ 2) / (uRt i ^ 2 * (1 - r ^ 2)) := by rfl

/-- Dual single-particle function `φ̃(y, √z)` from `(2.24)` (`1`-based `1 ≤ y ≤ N`). -/
def phiFT (r α : K) {N : ℕ} (uRt : Fin N → K) (zRt : K) (y : ℕ) : K :=
  if _ : 1 ≤ y ∧ y ≤ N then
    (r * zRt / (α * uRt ⟨y - 1, by omega⟩)) *
      ∏ i : Fin N with y ≤ i.1, (uRt i ^ 2 - r ^ 2 * zRt ^ 2) / (uRt i ^ 2 * (1 - r ^ 2))
  else 0

theorem phiFT_def (r α : K) {N : ℕ} (uRt : Fin N → K) (zRt : K) (y : ℕ) :
    phiFT r α uRt zRt y =
      if _ : 1 ≤ y ∧ y ≤ N then
        (r * zRt / (α * uRt ⟨y - 1, by omega⟩)) *
          ∏ i : Fin N with y ≤ i.1, (uRt i ^ 2 - r ^ 2 * zRt ^ 2) / (uRt i ^ 2 * (1 - r ^ 2))
      else 0 := by rfl

/-- Second equality in `(2.24)` relating `φ̃(y, √z)` to `φ(y, √z)⁻¹`. -/
theorem phiFT_eq_inv_phiF {N : ℕ} {r α : K} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    (uRt : Fin N → K) (uRtNat : ℕ → K) (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1))
    (hu : ∀ i, 1 ≤ i → i ≤ N → uRtNat i ≠ 0) {zRt : K} (hz : zRt ≠ 0) {y : ℕ} (hy : 1 ≤ y ∧ y ≤ N)
    (huy : uRtNat y ^ 2 - r ^ 2 * zRt ^ 2 ≠ 0) (hphi : phiF r α uRtNat zRt y ≠ 0) :
    phiFT r α uRt zRt y =
      (phiF r α uRtNat zRt y)⁻¹ * (r ^ 2 * zRt ^ 2 / (α ^ 2 * uRtNat y ^ 2)) *
        (uRtNat y ^ 2 * (1 - r ^ 2) / (uRtNat y ^ 2 - r ^ 2 * zRt ^ 2)) *
        ∏ i ∈ Finset.Icc 1 N, (uRtNat i ^ 2 - r ^ 2 * zRt ^ 2) / (uRtNat i ^ 2 * (1 - r ^ 2)) := by
  obtain ⟨hy1, hyN⟩ := hy
  let f : ℕ → K := fun i ↦ (uRtNat i ^ 2 - r ^ 2 * zRt ^ 2) / (uRtNat i ^ 2 * (1 - r ^ 2))
  have hsplit : (∏ i ∈ Finset.Icc 1 N, f i) =
      (∏ i ∈ Finset.Ico 1 y, f i) * f y * ∏ i ∈ Finset.Ico (y + 1) (N + 1), f i := by
    rw [← Finset.Ico_succ_right_eq_Icc, show Order.succ N = N + 1 from rfl,
      ← Finset.prod_Ico_consecutive f hy1 (by omega : y ≤ N + 1),
      Finset.prod_eq_prod_Ico_succ_bot (by omega : y < N + 1) f, mul_assoc]
  have hprod_eq : (∏ i : Fin N with y ≤ i.1,
      (uRt i ^ 2 - r ^ 2 * zRt ^ 2) / (uRt i ^ 2 * (1 - r ^ 2))) =
      ∏ i ∈ Finset.Ico (y + 1) (N + 1), f i := by
    refine Finset.prod_bij (fun j _ ↦ j.1 + 1) (fun j hj ↦ ?_)
      (fun a _ b _ hab ↦ Fin.ext (by omega)) (fun i hi ↦ ?_) (fun j _ ↦ by simp [f, hu_eq])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [Finset.mem_Ico]; omega
    · obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      exact ⟨⟨i - 1, by omega⟩, by simp; omega, by simp; omega⟩
  have huf : uRt ⟨y - 1, by omega⟩ = uRtNat y := by rw [hu_eq]; congr 1; simp; omega
  have huy0 : uRtNat y ≠ 0 := hu y hy1 hyN
  have hphi_eq : phiF r α uRtNat zRt y = (r * zRt / (α * uRtNat y)) * ∏ i ∈ Finset.Ico 1 y, f i :=
    rfl
  have hp0 : (∏ i ∈ Finset.Ico 1 y, f i) ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hphi_eq; exact hphi hphi_eq
  rw [phiFT_def, dite_eq_left ⟨hy1, hyN⟩, huf, hprod_eq, hsplit, hphi_eq, mul_inv]
  have hfy : f y * (uRtNat y ^ 2 * (1 - r ^ 2) / (uRtNat y ^ 2 - r ^ 2 * zRt ^ 2)) = 1 := by
    dsimp [f]; field_simp [hr1, huy0, huy]
  calc (r * zRt / (α * uRtNat y)) * ∏ i ∈ Finset.Ico (y + 1) (N + 1), f i
      = (r * zRt / (α * uRtNat y)) * ((∏ i ∈ Finset.Ico 1 y, f i)⁻¹ * ∏ i ∈ Finset.Ico 1 y, f i) *
          (f y * (uRtNat y ^ 2 * (1 - r ^ 2) / (uRtNat y ^ 2 - r ^ 2 * zRt ^ 2))) *
          ∏ i ∈ Finset.Ico (y + 1) (N + 1), f i := by rw [inv_mul_cancel₀ hp0, hfy]; ring
    _ = _ := by field_simp [hr0, hα, hz, huy0]

/-- Determinantal formula `(2.21)` for `F_x(U_+|Z)`. -/
def formulaFDet (r α : K) {k : ℕ} (uRt : ℕ → K) (zRt : Fin k → K) (x : Fin k → ℕ) : K :=
  (-(1 - r ^ 2) / α ^ 2) ^ k.choose 2 / vandermondeDet (fun i ↦ zRt i ^ 2) *
    (Matrix.of fun i j : Fin k ↦ (zRt j ^ 2) ^ (k - 1 - i.1) * phiF r α uRt (zRt j) (x i)).det

theorem formulaFDet_def (r α : K) {k : ℕ} (uRt : ℕ → K) (zRt : Fin k → K) (x : Fin k → ℕ) :
    formulaFDet r α uRt zRt x =
      (-(1 - r ^ 2) / α ^ 2) ^ k.choose 2 / vandermondeDet (fun i ↦ zRt i ^ 2) *
        (Matrix.of fun i j : Fin k ↦
          (zRt j ^ 2) ^ (k - 1 - i.1) * phiF r α uRt (zRt j) (x i)).det := by rfl

/-- Determinantal formula `(2.22)` for `FT_y(U_-|Z)`. -/
def formulaFTDet (r α : K) {N k : ℕ} (uRt : Fin N → K) (zRt : Fin k → K) (y : Fin k → ℕ) : K :=
  ((1 - r ^ 2) / α ^ 2) ^ k.choose 2 / vandermondeDet (fun i ↦ zRt i ^ 2) *
    (Matrix.of fun i j : Fin k ↦ (zRt j ^ 2) ^ i.1 * phiFT r α uRt (zRt j) (y i)).det

theorem formulaFTDet_def (r α : K) {N k : ℕ} (uRt : Fin N → K) (zRt : Fin k → K) (y : Fin k → ℕ) :
    formulaFTDet r α uRt zRt y =
      ((1 - r ^ 2) / α ^ 2) ^ k.choose 2 / vandermondeDet (fun i ↦ zRt i ^ 2) *
        (Matrix.of fun i j : Fin k ↦ (zRt j ^ 2) ^ i.1 * phiFT r α uRt (zRt j) (y i)).det := by
  rfl

private lemma sum_val_eq_choose (k : ℕ) : (∑ i : Fin k, i.1) = k.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ n) k, Finset.sum_range_id, Nat.choose_two_right]

private lemma sum_card_Ioi_eq_choose (k : ℕ) :
    (∑ i : Fin k, (Finset.Ioi i).card) = k.choose 2 := by
  simp_rw [Fin.card_Ioi]
  rw [Fintype.sum_equiv Fin.revPerm _ (fun i : Fin k ↦ i.1) (fun i ↦ by simp; omega),
    sum_val_eq_choose]

/-- Permutation-sum expansion `(2.26)` (`eq:formula-F-proof-4`) of `formulaFDet`. -/
theorem formulaFDet_eq_perm_sum {k : ℕ} (r α : K) (uRt : ℕ → K) (zRt : Fin k → K)
    (x : Fin k → ℕ) :
    formulaFDet r α uRt zRt x =
      ∑ σ : Equiv.Perm (Fin k),
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
            (zRt (σ i) ^ 2 / α ^ 2) * ((1 - r ^ 2) / (zRt (σ i) ^ 2 - zRt (σ j) ^ 2))) *
          ∏ i : Fin k, phiF r α uRt (zRt (σ i)) (x i) := by
  rw [formulaFDet_def, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have hpow : (∏ i : Fin k, (zRt (σ i) ^ 2) ^ (k - 1 - i.1) * phiF r α uRt (zRt (σ i)) (x i)) =
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, zRt (σ i) ^ 2) *
        ∏ i : Fin k, phiF r α uRt (zRt (σ i)) (x i) := by
    rw [Finset.prod_mul_distrib]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Finset.prod_const, Fin.card_Ioi]
  have hconst : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (1 - r ^ 2) / α ^ 2) =
      ((1 - r ^ 2) / α ^ 2) ^ k.choose 2 := by
    simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_eq_choose]
  have hinv_neg : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (zRt i ^ 2 - zRt j ^ 2)⁻¹) =
      (-1 : K) ^ k.choose 2 / vandermondeDet (fun i ↦ zRt i ^ 2) := by
    have h1 : ∀ a b : Fin k, (zRt a ^ 2 - zRt b ^ 2)⁻¹ = (-1 : K) * (zRt b ^ 2 - zRt a ^ 2)⁻¹ :=
      fun a b ↦ by rw [← neg_sub (zRt b ^ 2), inv_neg, neg_one_mul]
    calc (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (zRt i ^ 2 - zRt j ^ 2)⁻¹)
        = ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (-1 : K) * (zRt j ^ 2 - zRt i ^ 2)⁻¹ :=
          Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ h1 i j
      _ = (-1 : K) ^ k.choose 2 / vandermondeDet (fun i ↦ zRt i ^ 2) := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
            sum_card_Ioi_eq_choose, div_eq_mul_inv, vandermondeDet_def, Finset.prod_inv_distrib]
  have hperm := Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod σ (f := fun a b : Fin k ↦
    (zRt a ^ 2 - zRt b ^ 2)⁻¹) (fun a b ↦ by rw [← neg_sub (zRt b ^ 2), inv_neg])
  have hsign2 : ((σ.sign : ℤ) : K) * ((σ.sign : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have hfac : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
      (zRt (σ i) ^ 2 / α ^ 2) * ((1 - r ^ 2) / (zRt (σ i) ^ 2 - zRt (σ j) ^ 2))) =
      ((1 - r ^ 2) / α ^ 2) ^ k.choose 2 * (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, zRt (σ i) ^ 2) *
        (((σ.sign : ℤ) : K) * ((-1 : K) ^ k.choose 2 / vandermondeDet (fun i ↦ zRt i ^ 2))) := by
    have hrw : ∀ i j : Fin k, (zRt (σ i) ^ 2 / α ^ 2) *
        ((1 - r ^ 2) / (zRt (σ i) ^ 2 - zRt (σ j) ^ 2)) =
        ((1 - r ^ 2) / α ^ 2) * zRt (σ i) ^ 2 * (zRt (σ i) ^ 2 - zRt (σ j) ^ 2)⁻¹ :=
      fun _ _ ↦ by ring
    simp_rw [hrw, Finset.prod_mul_distrib, hconst, hperm, hinv_neg]
  rw [hpow, hfac,
    show (-(1 - r ^ 2) / α ^ 2 : K) = (-1 : K) * ((1 - r ^ 2) / α ^ 2) by ring, mul_pow]
  calc (-1 : K) ^ k.choose 2 * ((1 - r ^ 2) / α ^ 2) ^ k.choose 2 /
          vandermondeDet (fun i ↦ zRt i ^ 2) *
          (((σ.sign : ℤ) : K) * ((∏ i : Fin k, ∏ j ∈ Finset.Ioi i, zRt (σ i) ^ 2) *
            ∏ i : Fin k, phiF r α uRt (zRt (σ i)) (x i)))
      = ((1 - r ^ 2) / α ^ 2) ^ k.choose 2 * (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, zRt (σ i) ^ 2) *
          (((σ.sign : ℤ) : K) * ((σ.sign : ℤ) : K)) *
          ((-1 : K) ^ k.choose 2 / vandermondeDet (fun i ↦ zRt i ^ 2)) *
          ((σ.sign : ℤ) : K) * ∏ i : Fin k, phiF r α uRt (zRt (σ i)) (x i) := by
        rw [hsign2]; ring
    _ = _ := by rw [hsign2]; ring

private lemma rowTransfer_lPrime_singleton {N : ℕ} {r α : K} (hr1 : 1 - r ^ 2 ≠ 0)
    (hα : α ≠ 0) (uRt : Fin N → K) (hu : ∀ j, uRt j ≠ 0) {zRt : K} (hz : zRt ≠ 0) (j₀ : Fin N) :
    rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zRt)) false true
        (fun j ↦ decide (j = j₀)) (fun _ ↦ false) =
      (r * zRt / (α * uRt j₀)) *
        ∏ j : Fin N with j < j₀, (uRt j ^ 2 - r ^ 2 * zRt ^ 2) / (uRt j ^ 2 * (1 - r ^ 2)) := by
  let h₀ : Fin (N + 1) → Bool := fun t ↦ decide (j₀.1 < t.1)
  rw [rowTransfer_def, Finset.sum_eq_single h₀]
  · have h0 : h₀ 0 = false := by simp [h₀]
    have hN : h₀ ⟨N, Nat.lt_succ_self N⟩ = true := by simp [h₀, j₀.2]
    split_ifs with hbc
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj0_e : vertexEntry (lPrimeMatrix r α (uRt j₀ / zRt)) (h₀ j₀.castSucc) true
          (h₀ j₀.succ) false = r * zRt / (α * uRt j₀) := by
        have hl : h₀ j₀.castSucc = false := by simp [h₀]
        have hr : h₀ j₀.succ = true := by simp [h₀]
        rw [hl, hr, vertexEntry_lPrime_eq, weightW5_apply, weightW4_apply]
        field_simp [hα, hu j₀, hz]
      have hrest : (∏ j ∈ Finset.univ.erase j₀, vertexEntry (lPrimeMatrix r α (uRt j / zRt))
          (h₀ j.castSucc) (decide (j = j₀)) (h₀ j.succ) false) =
          ∏ j : Fin N with j < j₀, (uRt j ^ 2 - r ^ 2 * zRt ^ 2) / (uRt j ^ 2 * (1 - r ^ 2)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase j₀)
          (fun j : Fin N ↦ j < j₀)]
        have hgt1 : (∏ j ∈ (Finset.univ.erase j₀).filter (fun j : Fin N ↦ ¬j < j₀),
            vertexEntry (lPrimeMatrix r α (uRt j / zRt))
              (h₀ j.castSucc) (decide (j = j₀)) (h₀ j.succ) false) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, not_lt,
              and_true] at hj
            have hgt : j₀ < j := lt_of_le_of_ne hj.2 hj.1.symm
            have hl : h₀ j.castSucc = true := by simp [h₀, Fin.lt_def.mp hgt]
            have hr : h₀ j.succ = true := by
              simp only [h₀, Fin.val_succ, decide_eq_true_eq]
              exact Nat.lt_succ_of_lt (Fin.lt_def.mp hgt)
            simp [hj.1, hl, hr, vertexEntry_apply, lPrimeMatrix_def, sixVertexMatrix_apply]
        have hlt_eq : (Finset.univ.erase j₀).filter (fun j : Fin N ↦ j < j₀) =
            Finset.univ.filter (fun j : Fin N ↦ j < j₀) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
        rw [hgt1, mul_one, hlt_eq]; refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hl : h₀ j.castSucc = false := by
          simp only [h₀, Fin.val_castSucc, decide_eq_false_iff_not, not_lt]
          exact Fin.le_def.mp hj.le
        have hr : h₀ j.succ = false := by
          simp only [h₀, Fin.val_succ, decide_eq_false_iff_not, not_lt]; exact Fin.lt_def.mp hj
        simp only [hj.ne, decide_false, hl, hr, vertexEntry_lPrime_eq, weightW1_apply,
          weightW4_apply]
        field_simp [hr1, hu j, hz]
      simp only [decide_true] at *; rw [hj0_e, hrest]
    · exact absurd ⟨h0, hN⟩ hbc
  · intro h _ hne; split_ifs with hbc
    · by_contra hprod
      have hfac : ∀ j : Fin N, vertexEntry (lPrimeMatrix r α (uRt j / zRt))
          (h j.castSucc) (decide (j = j₀)) (h j.succ) false ≠ 0 :=
        fun j hj0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj0)
      have hL := lPrime_row_left_false_bonds uRt zRt (fun j ↦ decide (j = j₀)) (fun _ ↦ false)
        h hbc.1 j₀.1 (fun j hj ↦ by simp [Fin.ne_of_val_ne (Nat.ne_of_lt hj)]) (fun j _ ↦ hfac j)
      have hj0L : h j₀.castSucc = false := hL j₀.1 le_rfl (by omega)
      have hj0R : h j₀.succ = true := by
        have hf := hfac j₀; rw [hj0L] at hf
        cases hr : h j₀.succ with
        | false => exact absurd (by rw [hr, vertexEntry_lPrime_eq]; simp) hf
        | true => rfl
      have hR := lPrime_row_right_true_bonds uRt zRt (fun j ↦ decide (j = j₀)) (fun _ ↦ false)
        h (j₀.1 + 1) (by omega) hj0R (fun _ _ ↦ rfl) (fun j _ ↦ hfac j)
      apply hne; ext ⟨t, ht⟩; by_cases hle : t ≤ j₀.1
      · simp [h₀, hL t hle ht, show ¬j₀.1 < t by omega]
      · simp [h₀, hR t (by omega) ht, show j₀.1 < t by omega]
    · rfl
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma phiF_rev_eq_phiFT {N : ℕ} (r α : K) (uRt : Fin N → K) (zRt : K)
    {y : ℕ} (hy1 : 1 ≤ y) (hyN : y ≤ N) :
    phiF r α (fun n ↦ if _ : 1 ≤ n ∧ n ≤ N then uRt (Fin.rev ⟨n - 1, by omega⟩) else 1)
        zRt (N + 1 - y) =
      phiFT r α uRt zRt y := by
  let uNat : ℕ → K := fun n ↦ if _ : 1 ≤ n ∧ n ≤ N then uRt (Fin.rev ⟨n - 1, by omega⟩) else 1
  change phiF r α uNat zRt (N + 1 - y) = _
  rw [phiF_def, phiFT_def, dite_eq_left ⟨hy1, hyN⟩]
  have hun : uNat (N + 1 - y) = uRt ⟨y - 1, by omega⟩ := by
    simp only [uNat, dite_eq_left (⟨by omega, by omega⟩ : 1 ≤ N + 1 - y ∧ N + 1 - y ≤ N)]
    congr 1; ext; simp; omega
  rw [hun]; congr 1
  refine Finset.prod_bij (fun i hi ↦ ⟨N - i, by have := (Finset.mem_Ico.mp hi).1; omega⟩)
    (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
  · simp only [Finset.mem_Ico] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · obtain ⟨ha1, ha2⟩ := Finset.mem_Ico.mp ha; obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp hb
    have := congrArg Fin.val hab; simp at this; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨N - j.1, by simp only [Finset.mem_Ico]; omega, by ext; simp; omega⟩
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    have hi_eq : uNat i = uRt ⟨N - i, by omega⟩ := by
      simp only [uNat, dite_eq_left (⟨hi1, by omega⟩ : 1 ≤ i ∧ i ≤ N)]
      congr 1; ext; simp; omega
    rw [hi_eq]

/-- Evaluation of `partitionFFinite` for `k = 1` (`F_{x₀}(U_+|z) = φ(x₀, √z)`). -/
theorem partitionFFinite_singleton {N : ℕ} {r α : K} (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j, uRt j ≠ 0) (uRtNat : ℕ → K)
    (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1)) {zRt : K} (hz : zRt ≠ 0)
    {x₀ : ℕ} (hx1 : 1 ≤ x₀) (hxN : x₀ ≤ N) :
    partitionFFinite r α uRt (fun _ : Fin 1 ↦ zRt) (fun _ ↦ x₀) = phiF r α uRtNat zRt x₀ := by
  let j₀ : Fin N := ⟨x₀ - 1, by omega⟩
  have hind : posIndicator N (fun _ : Fin 1 ↦ x₀) = fun j ↦ decide (j = j₀) := by
    ext j; simp [posIndicator_apply, j₀, Fin.ext_iff]; omega
  have hu_j0 : uRt j₀ = uRtNat x₀ := by rw [hu_eq]; congr 1; simp [j₀]; omega
  rw [partitionFFinite_def, rectPartition_one, hind,
    rowTransfer_lPrime_singleton hr1 hα uRt hu hz j₀, phiF_def, hu_j0]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ j.1 + 1) (fun j hj ↦ ?_)
    (fun a _ b _ hab ↦ Fin.ext (by omega)) (fun i hi ↦ ?_) (fun j _ ↦ by simp [hu_eq])
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, j₀] at hj
    simp only [Finset.mem_Ico]; omega
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    refine ⟨⟨i - 1, by omega⟩, ?_, by simp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, j₀]; omega

/-- Evaluation of `partitionF` for `k = 1`. -/
theorem partitionF_singleton {r α : K} (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0)
    {uRt : ℕ → K} (hu : ∀ n, 1 ≤ n → uRt n ≠ 0) {zRt : K} (hz : zRt ≠ 0)
    {x₀ : ℕ} (hx1 : 1 ≤ x₀) :
    partitionF r α uRt (fun _ : Fin 1 ↦ zRt) (fun _ ↦ x₀) = phiF r α uRt zRt x₀ := by
  rw [partitionF_def]
  have hsup : Finset.univ.sup (fun _ : Fin 1 ↦ x₀) = x₀ := Finset.sup_const Finset.univ_nonempty _
  exact partitionFFinite_singleton hr1 hα (fun j ↦ hu _ (Nat.succ_pos j.1)) uRt (fun _ ↦ rfl) hz
    hx1 (by rw [hsup])

/-- Evaluation of `partitionFTFinite` for `k = 1` (`FT_{y₀}(U_-|z) = φ̃(y₀, √z)`). -/
theorem partitionFTFinite_singleton {N : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j, uRt j ≠ 0) {zRt : K} (hz : zRt ≠ 0)
    {y₀ : ℕ} (hy1 : 1 ≤ y₀) (hyN : y₀ ≤ N) :
    partitionFTFinite r α uRt (fun _ : Fin 1 ↦ zRt) (fun _ ↦ y₀) = phiFT r α uRt zRt y₀ := by
  have hy : IsBoundedPos N (fun _ : Fin 1 ↦ y₀) :=
    (isBoundedPos_iff N _).mpr ⟨⟨fun _ ↦ hy1, fun a b h ↦ by
      rw [Fin.eq_zero a, Fin.eq_zero b] at h; exact absurd h (lt_irrefl _)⟩, fun _ ↦ hyN⟩
  rw [partitionFTFinite_eq_partitionFFinite_rev hr1 hr0 hα hu (fun _ ↦ hz) hy]
  let uNat : ℕ → K := fun n ↦ if _ : 1 ≤ n ∧ n ≤ N then uRt (Fin.rev ⟨n - 1, by omega⟩) else 1
  have hu_eq : ∀ j : Fin N, (uRt ∘ Fin.rev) j = uNat (j.1 + 1) := fun j ↦ by
    simp only [Function.comp_apply, uNat,
      dite_eq_left (⟨Nat.succ_pos _, j.2⟩ : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ N)]
    congr 2
  have heqx : (fun i : Fin 1 ↦ N + 1 - (fun _ : Fin 1 ↦ y₀) i.rev) = fun _ ↦ N + 1 - y₀ := rfl
  rw [heqx, partitionFFinite_singleton hr1 hα (uRt := uRt ∘ Fin.rev) (fun j ↦ hu j.rev) uNat hu_eq
    hz (by omega) (by omega), phiF_rev_eq_phiFT r α uRt zRt hy1 hyN]

end FormulaDefs

section Proposition24

open Polynomial

variable {K : Type*} [Field K]

private lemma lPrime_col_eta_poly {r α z : K} (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0) (hz : z ≠ 0)
    (b t l ri : Bool) :
    ∃ p : K[X], p.natDegree ≤ (if b = t then 1 else 0) ∧
      ∀ ξ : K, ξ ≠ 0 →
        vertexEntry (lPrimeMatrix r α (ξ⁻¹ / z)) l b ri t =
          (if b ≠ t then ξ else 1) * p.eval (ξ ^ 2) := by
  rcases ri <;> rcases t <;> rcases l <;> rcases b <;>
    simp only [vertexEntry_lPrime_eq, weightW1_apply, weightW3_apply, weightW4_apply,
      weightW5_apply]
  all_goals try (refine ⟨0, ?_, fun _ _ ↦ ?_⟩ <;> (simp; done))
  · refine ⟨C (1 / (1 - r ^ 2)) - C (r ^ 2 * z ^ 2 / (1 - r ^ 2)) * X,
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))),
      fun ξ hξ ↦ ?_⟩
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, one_mul, eval_sub, eval_C, eval_mul, eval_X]
    field_simp [hξ, hr1, hα, hz]
  · refine ⟨C (1 / α ^ 2), by simp, fun ξ hξ ↦ ?_⟩
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, one_mul, eval_C]; field_simp [hξ, hα, hz]
  · refine ⟨C (r * z / α), by simp, fun ξ hξ ↦ ?_⟩
    rw [ite_eq_left (by decide), eval_C]; field_simp [hξ, hα, hz]
  · refine ⟨C (r * z / α), by simp, fun ξ hξ ↦ ?_⟩
    rw [ite_eq_left (by decide), eval_C]; field_simp [hξ, hα, hz]
  · exact ⟨C 1, by simp, fun _ _ ↦ by simp⟩

private lemma rowTransfer_col_eta_poly {N : ℕ} {r α : K} (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0)
    (uRt : Fin N → K) {z : K} (hz : z ≠ 0) (j₀ : Fin N) (lBC rBC : Bool)
    (bot top : Fin N → Bool) :
    ∃ p : K[X], p.natDegree ≤ (if bot j₀ = top j₀ then 1 else 0) ∧
      ∀ ξ : K, ξ ≠ 0 →
        rowTransfer N (fun j ↦ lPrimeMatrix r α ((if j = j₀ then ξ⁻¹ else uRt j) / z))
            lBC rBC bot top =
          (if bot j₀ ≠ top j₀ then ξ else 1) * p.eval (ξ ^ 2) := by
  simp only [rowTransfer_def]
  have hterm : ∀ h : Fin (N + 1) → Bool, ∃ q : K[X],
      q.natDegree ≤ (if bot j₀ = top j₀ then 1 else 0) ∧
      ∀ ξ : K, ξ ≠ 0 →
        (if h 0 = lBC ∧ h ⟨N, Nat.lt_succ_self N⟩ = rBC then
            ∏ j : Fin N, vertexEntry (lPrimeMatrix r α ((if j = j₀ then ξ⁻¹ else uRt j) / z))
              (h j.castSucc) (bot j) (h j.succ) (top j)
          else 0) = (if bot j₀ ≠ top j₀ then ξ else 1) * q.eval (ξ ^ 2) := fun h ↦ by
    by_cases hbc : h 0 = lBC ∧ h ⟨N, Nat.lt_succ_self N⟩ = rBC
    · obtain ⟨p0, hpdeg, hpeval⟩ := lPrime_col_eta_poly hr1 hα hz (bot j₀) (top j₀)
        (h j₀.castSucc) (h j₀.succ)
      let rest : K := ∏ j ∈ Finset.univ.erase j₀,
        vertexEntry (lPrimeMatrix r α (uRt j / z)) (h j.castSucc) (bot j) (h j.succ) (top j)
      refine ⟨C rest * p0, (natDegree_C_mul_le _ _).trans hpdeg, fun ξ hξ ↦ ?_⟩
      rw [ite_eq_left hbc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hrest : (∏ j ∈ Finset.univ.erase j₀, vertexEntry
          (lPrimeMatrix r α ((if j = j₀ then ξ⁻¹ else uRt j) / z))
          (h j.castSucc) (bot j) (h j.succ) (top j)) = rest :=
        Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [hrest, ite_eq_left rfl, hpeval ξ hξ, eval_mul, eval_C]; ring
    · exact ⟨0, Nat.zero_le _, fun _ _ ↦ by rw [ite_eq_right hbc, eval_zero, mul_zero]⟩
  choose q hqdeg hqeval using hterm
  refine ⟨∑ h : Fin (N + 1) → Bool, q h,
    natDegree_sum_le_of_forall_le _ _ fun h _ ↦ hqdeg h, fun ξ hξ ↦ ?_⟩
  simp_rw [hqeval _ ξ hξ]; rw [Polynomial.eval_finsetSum, Finset.mul_sum]

private lemma rectPartition_col_eta_poly {N k : ℕ} {r α : K} (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0)
    (uRt : Fin N → K) {z : Fin k → K} (hz : ∀ i, z i ≠ 0) (j₀ : Fin N)
    (lBC rBC : Bool) (bot top : Fin N → Bool) :
    ∃ p : K[X], (bot j₀ = top j₀ → p.natDegree ≤ k) ∧ (bot j₀ ≠ top j₀ → p.natDegree ≤ k - 1) ∧
      ∀ ξ : K, ξ ≠ 0 →
        rectPartition k N (fun i j ↦ lPrimeMatrix r α ((if j = j₀ then ξ⁻¹ else uRt j) / z i))
            (fun _ ↦ lBC) (fun _ ↦ rBC) bot top =
          (if bot j₀ ≠ top j₀ then ξ else 1) * p.eval (ξ ^ 2) := by
  induction k generalizing top with
  | zero =>
      by_cases h : bot = top
      · refine ⟨1, fun _ ↦ by simp, fun hne ↦ absurd (congrFun h j₀) hne, fun _ _ ↦ by simp [h]⟩
      · refine ⟨0, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp [h]⟩
  | succ n ih =>
      have hterm : ∀ mid : Fin N → Bool, ∃ p : K[X],
          (bot j₀ = top j₀ → p.natDegree ≤ n + 1) ∧ (bot j₀ ≠ top j₀ → p.natDegree ≤ n) ∧
          ∀ ξ : K, ξ ≠ 0 →
            rowTransfer N (fun j ↦ lPrimeMatrix r α ((if j = j₀ then ξ⁻¹ else uRt j) / z 0))
                lBC rBC mid top *
              rectPartition n N
                (fun i j ↦ lPrimeMatrix r α ((if j = j₀ then ξ⁻¹ else uRt j) / z i.succ))
                (fun _ ↦ lBC) (fun _ ↦ rBC) bot mid =
              (if bot j₀ ≠ top j₀ then ξ else 1) * p.eval (ξ ^ 2) := fun mid ↦ by
        obtain ⟨pR, hpRdeg, hpReval⟩ :=
          rowTransfer_col_eta_poly hr1 hα uRt (hz 0) j₀ lBC rBC mid top
        obtain ⟨pQ, hpQeq, hpQne, hpQeval⟩ := ih (fun i ↦ hz i.succ) mid
        by_cases hbm : bot j₀ = mid j₀ <;> by_cases hmt : mid j₀ = top j₀
        · refine ⟨pR * pQ, fun _ ↦ natDegree_mul_le.trans (by
              have := hpQeq hbm; simp [hmt] at hpRdeg; omega),
            fun hbt ↦ absurd (hbm.trans hmt) hbt, fun ξ hξ ↦ ?_⟩
          rw [hpReval ξ hξ, hpQeval ξ hξ, eval_mul]; simp [hbm, hmt]
        · have hbt : bot j₀ ≠ top j₀ := hbm ▸ hmt
          refine ⟨pR * pQ, fun h ↦ absurd h hbt,
            fun _ ↦ natDegree_mul_le.trans (by have := hpQeq hbm; simp [hmt] at hpRdeg; omega),
            fun ξ hξ ↦ ?_⟩
          rw [hpReval ξ hξ, hpQeval ξ hξ, eval_mul]; simp [hbm, hmt]; ring
        · have hbt : bot j₀ ≠ top j₀ := hmt ▸ hbm
          rcases n with _ | m
          · have hpQ0 : ∀ ξ ≠ 0, rectPartition 0 N (fun i j ↦ lPrimeMatrix r α
                ((if j = j₀ then ξ⁻¹ else uRt j) / (fun i : Fin 0 ↦ z i.succ) i))
                (fun _ ↦ lBC) (fun _ ↦ rBC) bot mid = 0 := fun _ _ ↦ by
              rw [rectPartition_zero]
              exact ite_eq_right_iff.mpr fun h ↦ absurd (congrFun h j₀) hbm
            refine ⟨0, fun h ↦ absurd h hbt, fun _ ↦ by simp, fun ξ hξ ↦ by
              rw [hpQ0 ξ hξ, mul_zero]; simp⟩
          · refine ⟨pR * pQ, fun h ↦ absurd h hbt,
              fun _ ↦ natDegree_mul_le.trans (by
                have h2 := hpQne hbm; simp [hmt] at hpRdeg; simp at h2; omega),
              fun ξ hξ ↦ ?_⟩
            rw [hpReval ξ hξ, hpQeval ξ hξ, eval_mul]; simp [hmt, hbt]; ring
        · have hbt : bot j₀ = top j₀ := by
            cases hb : bot j₀ <;> cases hm : mid j₀ <;> cases ht : top j₀ <;> simp_all
          rcases n with _ | m
          · have hpQ0 : ∀ ξ ≠ 0, rectPartition 0 N (fun i j ↦ lPrimeMatrix r α
                ((if j = j₀ then ξ⁻¹ else uRt j) / (fun i : Fin 0 ↦ z i.succ) i))
                (fun _ ↦ lBC) (fun _ ↦ rBC) bot mid = 0 := fun _ _ ↦ by
              rw [rectPartition_zero]
              exact ite_eq_right_iff.mpr fun h ↦ absurd (congrFun h j₀) hbm
            refine ⟨0, fun _ ↦ by simp, fun hne ↦ absurd hbt hne, fun ξ hξ ↦ by
              rw [hpQ0 ξ hξ, mul_zero]; simp⟩
          · refine ⟨X * pR * pQ, fun _ ↦ natDegree_mul_le.trans (by
                have h1 : (X * pR).natDegree ≤ 1 + pR.natDegree := natDegree_mul_le.trans (by simp)
                have h2 := hpQne hbm; simp [hmt] at hpRdeg; simp at h2; omega),
              fun hne ↦ absurd hbt hne, fun ξ hξ ↦ ?_⟩
            rw [hpReval ξ hξ, hpQeval ξ hξ, eval_mul, eval_mul, eval_X]
            simp [hmt, Ne.symm hmt, hbt]; ring
      choose p hpeq hpne hpeval using hterm
      refine ⟨∑ mid : Fin N → Bool, p mid,
        fun hbt ↦ natDegree_sum_le_of_forall_le _ _ fun mid _ ↦ hpeq mid hbt,
        fun hbt ↦ (natDegree_sum_le_of_forall_le _ _ fun mid _ ↦ hpne mid hbt).trans (by omega),
        fun ξ hξ ↦ ?_⟩
      rw [rectPartition_succ]; simp_rw [hpeval _ ξ hξ]
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]

private lemma partitionF_col_eta_poly {m : ℕ} {r α : K} (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0)
    (uRt : ℕ → K) {zRt : Fin (m + 2) → K} (hz : ∀ i, zRt i ≠ 0)
    (x : Fin (m + 2) → ℕ) (hx : IsStrictPos x) :
    ∃ p : K[X], p.natDegree ≤ m + 1 ∧
      ∀ ξ : K, ξ ≠ 0 →
        partitionF r α (fun n ↦ if n = x 0 then ξ⁻¹ else uRt n) zRt x = ξ * p.eval (ξ ^ 2) := by
  let N := Finset.univ.sup x
  have hx' := (isStrictPos_iff x).mp hx
  have h1x : 1 ≤ x 0 := hx'.1 0
  have hxN : x 0 ≤ N := Finset.le_sup (Finset.mem_univ (0 : Fin (m + 2)))
  let j₀ : Fin N := ⟨x 0 - 1, by omega⟩
  have hj₀_eq : ∀ j : Fin N, (j.1 + 1 = x 0) ↔ (j = j₀) := fun j ↦ by
    simp only [j₀, Fin.ext_iff]; omega
  obtain ⟨p, _, hpne, hpeval⟩ := rectPartition_col_eta_poly hr1 hα
    (fun j : Fin N ↦ uRt (j.1 + 1)) hz j₀ false true (posIndicator N x) (fun _ ↦ false)
  have hbot : posIndicator N x j₀ = true := by
    rw [posIndicator_apply, decide_eq_true_eq]; exact ⟨0, by simp [j₀]; omega⟩
  have hbot' : posIndicator N x j₀ ≠ false := by rw [hbot]; decide
  refine ⟨p, by have := hpne hbot'; omega, fun ξ hξ ↦ ?_⟩
  rw [partitionF_def, partitionFFinite_def]
  have hrect : rectPartition (m + 2) N (fun i j ↦ lPrimeMatrix r α
      ((if j.1 + 1 = x 0 then ξ⁻¹ else uRt (j.1 + 1)) / zRt i))
      (fun _ ↦ false) (fun _ ↦ true) (posIndicator N x) (fun _ ↦ false) =
      rectPartition (m + 2) N (fun i j ↦ lPrimeMatrix r α
        ((if j = j₀ then ξ⁻¹ else uRt (j.1 + 1)) / zRt i))
        (fun _ ↦ false) (fun _ ↦ true) (posIndicator N x) (fun _ ↦ false) := by
    congr 1; ext i j; simp only [hj₀_eq]
  change rectPartition (m + 2) N (fun i j ↦ lPrimeMatrix r α
    ((if j.1 + 1 = x 0 then ξ⁻¹ else uRt (j.1 + 1)) / zRt i)) _ _ _ _ = _
  rw [hrect, hpeval ξ hξ, ite_eq_left hbot']

private lemma formulaFDet_eta_poly {m : ℕ} {r α : K} (hr1 : 1 - r ^ 2 ≠ 0)
    (uRt : ℕ → K) (zRt : Fin (m + 2) → K) (x : Fin (m + 2) → ℕ) (hx : IsStrictPos x) :
    ∃ p : K[X], p.natDegree ≤ m + 1 ∧
      ∀ ξ : K, ξ ≠ 0 →
        formulaFDet r α (fun n ↦ if n = x 0 then ξ⁻¹ else uRt n) zRt x = ξ * p.eval (ξ ^ 2) := by
  have hx' := (isStrictPos_iff x).mp hx
  have hhead : ∀ z : K, ∃ c : K, ∀ ξ : K,
      phiF r α (fun n ↦ if n = x 0 then ξ⁻¹ else uRt n) z (x 0) = ξ * c := fun z ↦ by
    refine ⟨(r * z / α) *
        ∏ i ∈ Finset.Ico 1 (x 0), (uRt i ^ 2 - r ^ 2 * z ^ 2) / (uRt i ^ 2 * (1 - r ^ 2)),
      fun ξ ↦ ?_⟩
    rw [phiF_def]; simp only [↓reduceIte]
    have hp : (∏ i ∈ Finset.Ico 1 (x 0),
        ((if i = x 0 then ξ⁻¹ else uRt i) ^ 2 - r ^ 2 * z ^ 2) /
          ((if i = x 0 then ξ⁻¹ else uRt i) ^ 2 * (1 - r ^ 2))) =
        ∏ i ∈ Finset.Ico 1 (x 0), (uRt i ^ 2 - r ^ 2 * z ^ 2) / (uRt i ^ 2 * (1 - r ^ 2)) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [Nat.ne_of_lt (Finset.mem_Ico.mp hi).2]
    rw [hp]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have htail : ∀ (z : K) (j : Fin (m + 1)), ∃ q : K[X], q.natDegree ≤ 1 ∧ ∀ ξ : K, ξ ≠ 0 →
      phiF r α (fun n ↦ if n = x 0 then ξ⁻¹ else uRt n) z (x j.succ) =
        q.eval (ξ ^ 2) := fun z j ↦ by
    have hxlt : x 0 < x j.succ := hx'.2 (Fin.succ_pos j)
    let c : K := (r * z / (α * uRt (x j.succ))) * ∏ i ∈ (Finset.Ico 1 (x j.succ)).erase (x 0),
      (uRt i ^ 2 - r ^ 2 * z ^ 2) / (uRt i ^ 2 * (1 - r ^ 2))
    let q : K[X] := C (1 / (1 - r ^ 2)) - C (r ^ 2 * z ^ 2 / (1 - r ^ 2)) * X
    refine ⟨C c * q, (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le (le_trans (natDegree_C _).le (Nat.zero_le 1))
        ((natDegree_C_mul_le _ _).trans (by simp)))), fun ξ hξ ↦ ?_⟩
    have hmem : x 0 ∈ Finset.Ico 1 (x j.succ) := Finset.mem_Ico.mpr ⟨hx'.1 0, hxlt⟩
    rw [phiF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hxlt.ne',
      ← Finset.mul_prod_erase (Finset.Ico 1 (x j.succ)) _ hmem, ite_eq_left rfl]
    have hrest : (∏ i ∈ (Finset.Ico 1 (x j.succ)).erase (x 0),
        ((if i = x 0 then ξ⁻¹ else uRt i) ^ 2 - r ^ 2 * z ^ 2) /
          ((if i = x 0 then ξ⁻¹ else uRt i) ^ 2 * (1 - r ^ 2))) =
        ∏ i ∈ (Finset.Ico 1 (x j.succ)).erase (x 0),
          (uRt i ^ 2 - r ^ 2 * z ^ 2) / (uRt i ^ 2 * (1 - r ^ 2)) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    have hf0 : ((ξ⁻¹) ^ 2 - r ^ 2 * z ^ 2) / ((ξ⁻¹) ^ 2 * (1 - r ^ 2)) = q.eval (ξ ^ 2) := by
      simp only [q, eval_sub, eval_C, eval_mul, eval_X]; field_simp [hξ, hr1]
    rw [hrest, hf0, eval_mul, eval_C]; dsimp only [c]; ring
  have hterm : ∀ σ : Equiv.Perm (Fin (m + 2)), ∃ p : K[X], p.natDegree ≤ m + 1 ∧
      ∀ ξ : K, ξ ≠ 0 →
        (∏ i : Fin (m + 2), ∏ j ∈ Finset.Ioi i,
            (zRt (σ i) ^ 2 / α ^ 2) * ((1 - r ^ 2) / (zRt (σ i) ^ 2 - zRt (σ j) ^ 2))) *
          (∏ i : Fin (m + 2),
            phiF r α (fun n ↦ if n = x 0 then ξ⁻¹ else uRt n) (zRt (σ i)) (x i)) =
          ξ * p.eval (ξ ^ 2) := fun σ ↦ by
    obtain ⟨c0, hc0⟩ := hhead (zRt (σ 0))
    choose q hqdeg hqeval using fun j ↦ htail (zRt (σ j.succ)) j
    let pre : K := ∏ i : Fin (m + 2), ∏ j ∈ Finset.Ioi i,
      (zRt (σ i) ^ 2 / α ^ 2) * ((1 - r ^ 2) / (zRt (σ i) ^ 2 - zRt (σ j) ^ 2))
    refine ⟨C (pre * c0) * ∏ j : Fin (m + 1), q j,
      (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans
        (by calc ∑ j : Fin (m + 1), (q j).natDegree ≤ ∑ _ : Fin (m + 1), 1 :=
                Finset.sum_le_sum fun j _ ↦ hqdeg j
            _ = m + 1 := by simp)),
      fun ξ hξ ↦ ?_⟩
    rw [Fin.prod_univ_succ (f := fun i ↦
      phiF r α (fun n ↦ if n = x 0 then ξ⁻¹ else uRt n) (zRt (σ i)) (x i)), hc0 ξ]
    simp_rw [hqeval _ ξ hξ, eval_mul, eval_C, eval_prod]; dsimp only [pre]; ring
  choose p hpdeg hpeval using hterm
  refine ⟨∑ σ : Equiv.Perm (Fin (m + 2)), p σ,
    natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ hpdeg σ, fun ξ hξ ↦ ?_⟩
  rw [formulaFDet_eq_perm_sum r α _ zRt x]
  simp_rw [hpeval _ ξ hξ]; rw [Polynomial.eval_finsetSum, Finset.mul_sum]

private lemma vandermondeDet_succAbove {m : ℕ} (f : Fin (m + 2) → K) (i : Fin (m + 2)) :
    vandermondeDet f =
      (-1 : K) ^ (m + 1 - i.1) * (∏ j : Fin (m + 2) with j ≠ i, (f i - f j)) *
        vandermondeDet (f ∘ i.succAbove) := by
  classical
  have hprod : ∀ {n : ℕ} (g : Fin n → K),
      vandermondeDet g = ∏ a : Fin n, ∏ b : Fin n, if a < b then g b - g a else 1 :=
    fun {n} g ↦ by
      rw [vandermondeDet_def]; refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext b; simp
  rw [hprod f, Fin.prod_univ_succAbove _ i]
  have hA : (∏ b : Fin (m + 2), if i < b then f b - f i else 1) =
      (-1 : K) ^ (m + 1 - i.1) * ∏ b ∈ Finset.Ioi i, (f i - f b) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
      show Finset.univ.filter (fun b : Fin (m + 2) ↦ i < b) = Finset.Ioi i from by ext; simp]
    calc (∏ b ∈ Finset.Ioi i, (f b - f i))
        = ∏ b ∈ Finset.Ioi i, (-1 : K) * (f i - f b) := Finset.prod_congr rfl fun _ _ ↦ by ring
      _ = (-1 : K) ^ (m + 1 - i.1) * ∏ b ∈ Finset.Ioi i, (f i - f b) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Ioi]; rfl
  have hB : (∏ a : Fin (m + 1), ∏ b : Fin (m + 2),
      if i.succAbove a < b then f b - f (i.succAbove a) else 1) =
      (∏ a ∈ Finset.Iio i, (f i - f a)) * vandermondeDet (f ∘ i.succAbove) := by
    simp_rw [Fin.prod_univ_succAbove _ i, Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_bij (fun a _ ↦ i.succAbove a) (fun a ha ↦ ?_)
        (fun _ _ _ _ h ↦ i.succAbove_right_injective h) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; simpa using ha
      · simp only [Finset.mem_Iio] at hb
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hb.ne
        exact ⟨a, by simpa using hb, rfl⟩
    · rw [hprod (f ∘ i.succAbove)]
      exact Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ by
        simp [Fin.succAbove_lt_succAbove_iff]
  have hpart : (∏ b ∈ Finset.Ioi i, (f i - f b)) * ∏ a ∈ Finset.Iio i, (f i - f a) =
      ∏ j : Fin (m + 2) with j ≠ i, (f i - f j) := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 ↦
      absurd (lt_trans (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)) (lt_irrefl _))]
    congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.ne') (fun h2 ↦ h2.ne), fun h ↦ (lt_or_gt_of_ne h).symm⟩
  rw [hA, hB, ← hpart]; ring

private lemma formulaFDet_recursion {m : ℕ} {r α : K} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (hα : α ≠ 0) (uRt : ℕ → K) {zRt : Fin (m + 2) → K} (hz : ∀ j, zRt j ≠ 0)
    (hz_inj : Function.Injective (fun i ↦ zRt i ^ 2)) (i : Fin (m + 2))
    {x : Fin (m + 2) → ℕ} (hx : IsStrictPos x) (hu0 : uRt (x 0) = r * zRt i) :
    formulaFDet r α uRt zRt x =
      (∏ j : Fin (m + 2) with j ≠ i,
          weightW3 α ((uRt (x 0) / zRt j) ^ 2) / weightW1 r α ((uRt (x 0) / zRt j) ^ 2)) *
        phiF r α uRt (zRt i) (x 0) *
        formulaFDet r α uRt (zRt ∘ i.succAbove) (Fin.tail x) := by
  have hx' := (isStrictPos_iff x).mp hx
  rw [formulaFDet_def, formulaFDet_def]
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) K := Matrix.of fun a j : Fin (m + 2) ↦
    (zRt j ^ 2) ^ (m + 2 - 1 - a.1) * phiF r α uRt (zRt j) (x a)
  have hcol0 : ∀ a' : Fin (m + 1), M a'.succ i = 0 := fun a' ↦ by
    have hmem : x 0 ∈ Finset.Ico 1 (x a'.succ) :=
      Finset.mem_Ico.mpr ⟨hx'.1 0, hx'.2 (Fin.succ_pos a')⟩
    have hphi0 : phiF r α uRt (zRt i) (x a'.succ) = 0 := by
      rw [phiF_def, ← Finset.mul_prod_erase (Finset.Ico 1 (x a'.succ)) _ hmem]
      rw [show (uRt (x 0) ^ 2 - r ^ 2 * zRt i ^ 2) / (uRt (x 0) ^ 2 * (1 - r ^ 2)) = 0 by
        rw [hu0, mul_pow, sub_self, zero_div], zero_mul, mul_zero]
    simp [M, hphi0]
  have hdetM : M.det = (-1 : K) ^ i.1 *
      ((zRt i ^ 2) ^ (m + 1) * phiF r α uRt (zRt i) (x 0)) *
      (M.submatrix Fin.succ i.succAbove).det := by
    rw [Matrix.det_succ_column M i, Finset.sum_eq_single 0]
    · simp [M]
    · intro a _ ha; rcases a.eq_succ_of_ne_zero ha with ⟨a', rfl⟩; simp [hcol0 a']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hsubM : M.submatrix Fin.succ i.succAbove = Matrix.of fun a j : Fin (m + 1) ↦
      ((zRt ∘ i.succAbove) j ^ 2) ^ (m + 1 - 1 - a.1) *
        phiF r α uRt ((zRt ∘ i.succAbove) j) (Fin.tail x a) := by
    ext a j; simp only [Matrix.submatrix_apply, Matrix.of_apply, M, Function.comp_apply, Fin.tail]
    rw [show m + 2 - 1 - a.succ.1 = m + 1 - 1 - a.1 by simp]
  have hvan := vandermondeDet_succAbove (fun j ↦ zRt j ^ 2) i
  have hch : (m + 2).choose 2 = (m + 1) + (m + 1).choose 2 := by
    rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]
  have hw3 : (∏ j : Fin (m + 2) with j ≠ i,
      weightW3 α ((uRt (x 0) / zRt j) ^ 2) / weightW1 r α ((uRt (x 0) / zRt j) ^ 2)) =
      (zRt i ^ 2) ^ (m + 1) * ((1 - r ^ 2) / α ^ 2) ^ (m + 1) /
        ∏ j : Fin (m + 2) with j ≠ i, (zRt i ^ 2 - zRt j ^ 2) := by
    have heach : ∀ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ j ≠ i),
        weightW3 α ((uRt (x 0) / zRt j) ^ 2) / weightW1 r α ((uRt (x 0) / zRt j) ^ 2) =
          (zRt i ^ 2 * ((1 - r ^ 2) / α ^ 2)) / (zRt i ^ 2 - zRt j ^ 2) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : zRt i ^ 2 - zRt j ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hj (hz_inj h.symm)
      rw [w3_div_w1_special hr1 hr0 hα (hz i) (hz j) (fun h ↦ hj (hz_inj h))
        (Or.inl rfl) (by simpa using hu0)]
      field_simp [hα, hne]
    have hcard : (Finset.univ.filter (fun j : Fin (m + 2) ↦ j ≠ i)).card = m + 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
    rw [Finset.prod_congr rfl heach, Finset.prod_div_distrib, Finset.prod_const, hcard, mul_pow]
  have hsgn : (-1 : K) ^ (m + 1) * (-1 : K) ^ i.1 = (-1 : K) ^ (m + 1 - i.1) := by
    have hle : i.1 ≤ m + 1 := Nat.lt_succ_iff.mp i.2
    calc (-1 : K) ^ (m + 1) * (-1 : K) ^ i.1
        = (-1 : K) ^ ((m + 1 - i.1) + i.1) * (-1 : K) ^ i.1 := by rw [Nat.sub_add_cancel hle]
      _ = (-1 : K) ^ (m + 1 - i.1) * ((-1 : K) * (-1 : K)) ^ i.1 := by rw [pow_add, mul_pow]; ring
      _ = (-1 : K) ^ (m + 1 - i.1) := by norm_num
  have h1m : (-1 : K) ^ (m + 1 - i.1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  change (-(1 - r ^ 2) / α ^ 2) ^ (m + 2).choose 2 /
      vandermondeDet (fun j ↦ zRt j ^ 2) * M.det = _
  rw [hdetM, hsubM, hvan, hch, pow_add, hw3]
  have hpow : (-(1 - r ^ 2) / α ^ 2 : K) ^ (m + 1) =
      (-1 : K) ^ (m + 1) * ((1 - r ^ 2) / α ^ 2) ^ (m + 1) := by
    rw [show (-(1 - r ^ 2) / α ^ 2 : K) = (-1 : K) * ((1 - r ^ 2) / α ^ 2) by ring, mul_pow]
  rw [hpow]
  calc (-1 : K) ^ (m + 1) * ((1 - r ^ 2) / α ^ 2) ^ (m + 1) *
          (-(1 - r ^ 2) / α ^ 2) ^ (m + 1).choose 2 /
          ((-1 : K) ^ (m + 1 - i.1) * (∏ j with j ≠ i, (zRt i ^ 2 - zRt j ^ 2)) *
            vandermondeDet (fun j ↦ (zRt ∘ i.succAbove) j ^ 2)) *
          ((-1 : K) ^ i.1 * ((zRt i ^ 2) ^ (m + 1) * phiF r α uRt (zRt i) (x 0)) *
            (Matrix.of fun a j ↦ ((zRt ∘ i.succAbove) j ^ 2) ^ (m + 1 - 1 - a.1) *
              phiF r α uRt ((zRt ∘ i.succAbove) j) (Fin.tail x a)).det)
      = ((-1 : K) ^ (m + 1) * (-1 : K) ^ i.1 / (-1 : K) ^ (m + 1 - i.1)) *
          (((zRt i ^ 2) ^ (m + 1) * ((1 - r ^ 2) / α ^ 2) ^ (m + 1) /
            ∏ j with j ≠ i, (zRt i ^ 2 - zRt j ^ 2)) * phiF r α uRt (zRt i) (x 0) *
            ((-(1 - r ^ 2) / α ^ 2) ^ (m + 1).choose 2 /
              vandermondeDet (fun j ↦ (zRt ∘ i.succAbove) j ^ 2) *
              (Matrix.of fun a j ↦ ((zRt ∘ i.succAbove) j ^ 2) ^ (m + 1 - 1 - a.1) *
                phiF r α uRt ((zRt ∘ i.succAbove) j) (Fin.tail x a)).det)) := by ring
    _ = _ := by rw [hsgn, div_self h1m, one_mul]

private lemma poly_eq_of_natDegree_le_eval_eq {p q : K[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    {S : Finset K} (hS : n < S.card) (heval : ∀ z ∈ S, p.eval z = q.eval z) : p = q := by
  rw [← sub_eq_zero]; by_contra hne
  have hsub : S.val ⊆ (p - q).roots := fun z hz ↦
    (mem_roots hne).mpr (by rw [IsRoot, eval_sub, heval z (Finset.mem_def.mp hz), sub_self])
  have hle := card_le_degree_of_subset_roots hsub
  have hdeg : (p - q).natDegree ≤ n := (natDegree_sub_le p q).trans (max_le hp hq)
  omega

/-- **Proposition 2.4 (`thm:formula-F`, `eq:formula-F`)**: explicit Vandermonde-determinantal
formula for `partitionF`. -/
theorem partitionF_eq_formulaFDet {k : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : ℕ → K} (hu : ∀ n, 1 ≤ n → uRt n ≠ 0)
    {zRt : Fin k → K} (hz : ∀ i, zRt i ≠ 0) (hz_inj : Function.Injective (fun i ↦ zRt i ^ 2))
    {x : Fin k → ℕ} (hx : IsStrictPos x) :
    partitionF r α uRt zRt x = formulaFDet r α uRt zRt x := by
  classical
  induction k generalizing uRt with
  | zero =>
      simp only [partitionF_def, partitionFFinite_def, rectPartition_zero, formulaFDet_def,
        vandermondeDet_def, Matrix.det_isEmpty, mul_one, div_one, Finset.univ_eq_empty,
        Finset.prod_empty]
      have hpos : posIndicator (Finset.univ.sup x) x = fun _ ↦ false := by
        ext j; simp [posIndicator_apply]
      simp [hpos]
  | succ k ih =>
      rcases k with _ | m
      · have hx0 : 1 ≤ x 0 := ((isStrictPos_iff x).mp hx).1 0
        have hz_eq : zRt = fun _ ↦ zRt 0 := funext fun a ↦ by rw [Fin.eq_zero a]
        have hx_eq : x = fun _ ↦ x 0 := funext fun a ↦ by rw [Fin.eq_zero a]
        conv_lhs => rw [hz_eq, hx_eq]
        rw [partitionF_singleton hr1 hα hu (hz 0) hx0, formulaFDet_def, vandermondeDet_def]
        simp [Matrix.det_unique]
      · have hx' := (isStrictPos_iff x).mp hx
        obtain ⟨pF, hpFdeg, hpFeval⟩ := partitionF_col_eta_poly hr1 hα uRt hz x hx
        obtain ⟨pD, hpDdeg, hpDeval⟩ := formulaFDet_eta_poly hr1 uRt zRt x hx
        let S : Finset K := Finset.univ.image fun i : Fin (m + 2) ↦ ((r * zRt i)⁻¹) ^ 2
        have hinjS : Function.Injective fun i : Fin (m + 2) ↦ ((r * zRt i)⁻¹) ^ 2 := by
          intro a b hab
          have hab' : (r * zRt a) ^ 2 = (r * zRt b) ^ 2 :=
            inv_injective (by simpa [← inv_pow] using hab)
          rw [mul_pow, mul_pow] at hab'
          exact hz_inj (mul_left_cancel₀ (pow_ne_zero 2 hr0) hab')
        have hScard : m + 1 < S.card := by
          rw [Finset.card_image_of_injective _ hinjS, Finset.card_fin]; omega
        have hp_eq : pF = pD := poly_eq_of_natDegree_le_eval_eq hpFdeg hpDdeg hScard fun η hη ↦ by
          rcases Finset.mem_image.mp hη with ⟨i, _, rfl⟩
          let ξ : K := (r * zRt i)⁻¹
          have hξ : ξ ≠ 0 := inv_ne_zero (mul_ne_zero hr0 (hz i))
          let uRt' : ℕ → K := fun n ↦ if n = x 0 then ξ⁻¹ else uRt n
          have hu' : ∀ n, 1 ≤ n → uRt' n ≠ 0 := fun n hn ↦ by
            by_cases hnx : n = x 0
            · subst hnx; simp [uRt', inv_ne_zero hξ]
            · simp [uRt', hnx, hu n hn]
          have hu0' : uRt' (x 0) = 1 * r * zRt i := by simp [uRt', ξ]
          have hLHS := partitionF_recursion hr1 hr0 hα hu' hz i
            (fun j hj heq ↦ hj (hz_inj heq)) hx (Or.inl rfl) hu0'
          have hih := ih hu' (zRt := zRt ∘ i.succAbove) (fun a ↦ hz _)
            (hz_inj.comp i.succAbove_right_injective) (x := Fin.tail x)
            ((isStrictPos_iff _).mpr ⟨fun a ↦ hx'.1 _,
              fun a b hab ↦ hx'.2 (Fin.succ_lt_succ_iff.mpr hab)⟩)
          rw [partitionF_singleton hr1 hα hu' (hz i) (hx'.1 0), hih] at hLHS
          have hRHS := formulaFDet_recursion hr1 hr0 hα uRt' hz hz_inj i hx (by simpa using hu0')
          exact mul_left_cancel₀ hξ (by rw [← hpFeval ξ hξ, ← hpDeval ξ hξ, hLHS, ← hRHS])
        let ξ₀ : K := (uRt (x 0))⁻¹
        have hξ₀ : ξ₀ ≠ 0 := inv_ne_zero (hu (x 0) (hx'.1 0))
        have hu_orig : (fun n ↦ if n = x 0 then ξ₀⁻¹ else uRt n) = uRt := by
          ext n; by_cases h : n = x 0 <;> simp [h, ξ₀]
        have hF : partitionF r α uRt zRt x = ξ₀ * pF.eval (ξ₀ ^ 2) := by
          simpa [hu_orig] using hpFeval ξ₀ hξ₀
        have hD : formulaFDet r α uRt zRt x = ξ₀ * pD.eval (ξ₀ ^ 2) := by
          simpa [hu_orig] using hpDeval ξ₀ hξ₀
        rw [hF, hD, hp_eq]

/-- **Proposition 2.4 (`thm:formula-F`, `eq:formula-FT`)**: explicit Vandermonde-determinantal
formula for `partitionFTFinite`. -/
theorem partitionFTFinite_eq_formulaFTDet {N k : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j, uRt j ≠ 0)
    {zRt : Fin k → K} (hz : ∀ i, zRt i ≠ 0) (hz_inj : Function.Injective (fun i ↦ zRt i ^ 2))
    {y : Fin k → ℕ} (hy : IsBoundedPos N y) :
    partitionFTFinite r α uRt zRt y = formulaFTDet r α uRt zRt y := by
  have hy' := (isBoundedPos_iff N y).mp hy
  let uNat : ℕ → K := fun n ↦ if _ : 1 ≤ n ∧ n ≤ N then uRt (Fin.rev ⟨n - 1, by omega⟩) else 1
  have huNat : ∀ n, 1 ≤ n → uNat n ≠ 0 := fun n _ ↦ by
    dsimp only [uNat]; split_ifs
    · exact hu _
    · exact one_ne_zero
  let x : Fin k → ℕ := fun i ↦ N + 1 - y i.rev
  have hx : IsBoundedPos N x := isBoundedPos_rev hy
  have hx' := (isBoundedPos_iff N x).mp hx
  have hF_eq : partitionFFinite r α (uRt ∘ Fin.rev) zRt x = partitionF r α uNat zRt x := by
    rw [partitionF_def]; dsimp only
    exact partitionFFinite_extend_right (Finset.sup_le fun a _ ↦ hx'.2 a)
      (fun j : Fin (Finset.univ.sup x) ↦ uNat (j.1 + 1)) (uRt ∘ Fin.rev) (fun j ↦ by
        have hjN : j.1 + 1 ≤ N := lt_of_lt_of_le j.2 (Finset.sup_le fun a _ ↦ hx'.2 a)
        simp only [uNat, Function.comp_apply,
          dite_eq_left (⟨Nat.succ_pos _, hjN⟩ : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ N)]
        congr 2)
      zRt x (fun a ↦ Finset.le_sup (Finset.mem_univ a))
  rw [partitionFTFinite_eq_partitionFFinite_rev hr1 hr0 hα hu hz hy, hF_eq,
    partitionF_eq_formulaFDet hr1 hr0 hα huNat hz hz_inj ((isStrictPos_iff x).mpr hx'.1),
    formulaFDet_def, formulaFTDet_def]
  let M : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun i j : Fin k ↦ (zRt j ^ 2) ^ (k - 1 - i.1) * phiF r α uNat (zRt j) (x i)
  let M' : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun i j : Fin k ↦ (zRt j ^ 2) ^ i.1 * phiFT r α uRt (zRt j) (y i)
  have hsub : M.submatrix Fin.revPerm id = M' := by
    ext a j; simp only [Matrix.submatrix_apply, Fin.revPerm_apply, id_eq, M, M', Matrix.of_apply]
    rw [show k - 1 - a.rev.1 = a.1 by simp [Fin.val_rev]; omega, show x a.rev = N + 1 - y a by
      simp [x], phiF_rev_eq_phiFT r α uRt (zRt j) (hy'.1.1 a) (hy'.2 a)]
  have hdet : M'.det = (-1 : K) ^ k.choose 2 * M.det := by
    rw [← hsub, Matrix.det_permute Fin.revPerm M, Fin.sign_revPerm]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]; norm_cast
  have hMdet : M.det = (-1 : K) ^ k.choose 2 * M'.det := by
    rw [hdet, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  change (-(1 - r ^ 2) / α ^ 2) ^ k.choose 2 / vandermondeDet (fun i ↦ zRt i ^ 2) * M.det =
    ((1 - r ^ 2) / α ^ 2) ^ k.choose 2 / vandermondeDet (fun i ↦ zRt i ^ 2) * M'.det
  rw [hMdet, show (-(1 - r ^ 2) / α ^ 2 : K) = (-1 : K) * ((1 - r ^ 2) / α ^ 2) by ring, mul_pow]
  calc (-1 : K) ^ k.choose 2 * ((1 - r ^ 2) / α ^ 2) ^ k.choose 2 /
          vandermondeDet (fun i ↦ zRt i ^ 2) * ((-1 : K) ^ k.choose 2 * M'.det)
      = ((-1 : K) * (-1 : K)) ^ k.choose 2 * ((1 - r ^ 2) / α ^ 2) ^ k.choose 2 /
          vandermondeDet (fun i ↦ zRt i ^ 2) * M'.det := by rw [mul_pow]; ring
    _ = _ := by norm_num

end Proposition24

section Grothendieck

variable {K : Type*} [Field K]

/-- Type-A `β`-Grothendieck bialternant determinant
`Gr_λ(w₁, ..., w_k; β) = det [w_j^(λ_a + k - a) (1 + β w_j)^(a - 1)] / ∏_{i < j} (w_i - w_j)`. -/
def grothendieckBialternant (k : ℕ) (β : K) (w : Fin k → K) (lam : Fin k → ℕ) : K :=
  (Matrix.of fun a j : Fin k ↦ w j ^ (lam a + (k - 1 - a.1)) * (1 + β * w j) ^ a.1).det /
    ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (w i - w j)

theorem grothendieckBialternant_def (k : ℕ) (β : K) (w : Fin k → K) (lam : Fin k → ℕ) :
    grothendieckBialternant k β w lam =
      (Matrix.of fun a j : Fin k ↦ w j ^ (lam a + (k - 1 - a.1)) * (1 + β * w j) ^ a.1).det /
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (w i - w j) := by rfl

private lemma strictPos_ge_succ {k : ℕ} {x : Fin k → ℕ} (hx : IsStrictPos x) :
    ∀ a : Fin k, a.1 + 1 ≤ x a := by
  have hx' := (isStrictPos_iff x).mp hx
  intro ⟨m, hm⟩; induction m with
  | zero => exact hx'.1 ⟨0, hm⟩
  | succ n ih =>
      have hn : n < k := by omega
      have h1 := ih hn; have hlt : x ⟨n, hn⟩ < x ⟨n + 1, hm⟩ := hx'.2 (Fin.lt_def.mpr (by simp))
      dsimp only at h1 ⊢; omega

/-- **Remark (`sections/two.tex:153-155`)**: in the homogeneous specialization `uRt = 1`,
`partitionF` equals `grothendieckBialternant k (-r ^ 2) w lam` with
`w j = -(-r ^ 2)⁻¹ - zRt j ^ 2` and `lam a = x a.rev - (a.rev.1 + 1)`, up to an explicit
prefactor (`sections/two.tex:154` writes `-β z_i - β⁻¹` as a typo for `-β⁻¹ - z_i`). -/
theorem partitionF_one_eq_grothendieck_det {k : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {zRt : Fin k → K} (hz : ∀ i, zRt i ≠ 0) (hz_inj : Function.Injective (fun i ↦ zRt i ^ 2))
    {x : Fin k → ℕ} (hx : IsStrictPos x) :
    let β : K := -r ^ 2
    let w : Fin k → K := fun j ↦ -β⁻¹ - zRt j ^ 2
    let lam : Fin k → ℕ := fun a ↦ x a.rev - (a.rev.1 + 1)
    partitionF r α (fun _ ↦ 1) zRt x =
      (∏ j : Fin k, r * zRt j / α) * (α ^ 2)⁻¹ ^ k.choose 2 *
        (r ^ 2 / (1 - r ^ 2)) ^ (∑ a : Fin k, lam a) *
        grothendieckBialternant k β w lam := by
  intro β w lam
  rw [partitionF_eq_formulaFDet hr1 hr0 hα (fun _ _ ↦ one_ne_zero) hz hz_inj hx, formulaFDet_def]
  have hphi1 : ∀ a j : Fin k, phiF r α (fun _ ↦ 1) (zRt j) (x a) =
      (r * zRt j / α) * ((1 - r ^ 2 * zRt j ^ 2) / (1 - r ^ 2)) ^ (x a - 1) := fun a j ↦ by
    rw [phiF_def, Finset.prod_const, Nat.card_Ico]; simp only [one_pow, one_mul, mul_one]
  have hcol : (Matrix.of fun i j : Fin k ↦
      (zRt j ^ 2) ^ (k - 1 - i.1) * phiF r α (fun _ ↦ 1) (zRt j) (x i)).det =
      (∏ j : Fin k, r * zRt j / α) *
        (Matrix.of fun i j : Fin k ↦ (zRt j ^ 2) ^ (k - 1 - i.1) *
          ((1 - r ^ 2 * zRt j ^ 2) / (1 - r ^ 2)) ^ (x i - 1)).det := by
    rw [show (Matrix.of fun i j : Fin k ↦
        (zRt j ^ 2) ^ (k - 1 - i.1) * phiF r α (fun _ ↦ 1) (zRt j) (x i)) =
        Matrix.of fun i j : Fin k ↦ (r * zRt j / α) * ((zRt j ^ 2) ^ (k - 1 - i.1) *
          ((1 - r ^ 2 * zRt j ^ 2) / (1 - r ^ 2)) ^ (x i - 1)) from by
        ext i j; simp only [Matrix.of_apply, hphi1]; ring]
    exact Matrix.det_mul_row (fun j : Fin k ↦ r * zRt j / α) _
  let A : Matrix (Fin k) (Fin k) K := Matrix.of fun a j : Fin k ↦
    (zRt j ^ 2) ^ a.1 * ((1 - r ^ 2 * zRt j ^ 2) / (1 - r ^ 2)) ^ (lam a + (k - 1 - a.1))
  have hrev_mat : (Matrix.of fun i j : Fin k ↦
      (zRt j ^ 2) ^ (k - 1 - i.1) *
        ((1 - r ^ 2 * zRt j ^ 2) / (1 - r ^ 2)) ^ (x i - 1)).submatrix Fin.revPerm id = A := by
    ext a j; simp only [Matrix.submatrix_apply, Fin.revPerm_apply, id_eq, Matrix.of_apply, A]
    have h1 : k - 1 - a.rev.1 = a.1 := by simp only [Fin.val_rev]; omega
    have hle := strictPos_ge_succ hx a.rev
    rw [h1, show x a.rev - 1 = lam a + (k - 1 - a.1) by simp only [lam, Fin.val_rev]; omega]
  have hrev_det : (Matrix.of fun i j : Fin k ↦ (zRt j ^ 2) ^ (k - 1 - i.1) *
      ((1 - r ^ 2 * zRt j ^ 2) / (1 - r ^ 2)) ^ (x i - 1)).det =
      (-1 : K) ^ k.choose 2 * A.det := by
    have hd := Matrix.det_permute Fin.revPerm (Matrix.of fun i j : Fin k ↦
      (zRt j ^ 2) ^ (k - 1 - i.1) * ((1 - r ^ 2 * zRt j ^ 2) / (1 - r ^ 2)) ^ (x i - 1))
    rw [hrev_mat, Fin.sign_revPerm] at hd
    have hhd : A.det = (-1 : K) ^ k.choose 2 *
        (Matrix.of fun i j : Fin k ↦ (zRt j ^ 2) ^ (k - 1 - i.1) *
          ((1 - r ^ 2 * zRt j ^ 2) / (1 - r ^ 2)) ^ (x i - 1)).det := by
      simpa [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using hd
    rw [hhd, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  let c : Fin k → K := fun a ↦ (r ^ 2) ^ a.1 * ((1 - r ^ 2) / r ^ 2) ^ (lam a + (k - 1 - a.1))
  let B : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun a j : Fin k ↦ w j ^ (lam a + (k - 1 - a.1)) * (1 + β * w j) ^ a.1
  have hB : B = Matrix.of fun a j : Fin k ↦ c a * A a j := by
    ext a j; simp only [B, A, Matrix.of_apply, c, w, β]
    have hw : -((-r ^ 2)⁻¹) - zRt j ^ 2 =
        ((1 - r ^ 2) / r ^ 2) * ((1 - r ^ 2 * zRt j ^ 2) / (1 - r ^ 2)) := by
      field_simp [hr0, hr1]
    have hbw : 1 + -r ^ 2 * (-((-r ^ 2)⁻¹) - zRt j ^ 2) = r ^ 2 * zRt j ^ 2 := by
      field_simp [hr0]; ring
    rw [hbw, hw, mul_pow, mul_pow]; ring
  have hc_prod : (∏ a : Fin k, c a) =
      (1 - r ^ 2) ^ k.choose 2 * ((1 - r ^ 2) / r ^ 2) ^ (∑ a : Fin k, lam a) := by
    have hsum1 : (∑ a : Fin k, a.1) = k.choose 2 := sum_val_eq_choose k
    have hsum2 : (∑ a : Fin k, (k - 1 - a.1)) = k.choose 2 := by
      rw [Fintype.sum_equiv Fin.revPerm _ (fun a : Fin k ↦ a.1)
        (fun a ↦ by simp [Fin.val_rev]; omega), hsum1]
    simp only [c, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum1, hsum2, pow_add]
    rw [show (r ^ 2) ^ k.choose 2 * (((1 - r ^ 2) / r ^ 2) ^ (∑ a : Fin k, lam a) *
        ((1 - r ^ 2) / r ^ 2) ^ k.choose 2) =
        (r ^ 2 * ((1 - r ^ 2) / r ^ 2)) ^ k.choose 2 *
          ((1 - r ^ 2) / r ^ 2) ^ (∑ a : Fin k, lam a) by rw [mul_pow]; ring]
    congr 2; field_simp [hr0]
  have hBdet : B.det = (∏ a : Fin k, c a) * A.det := by rw [hB, Matrix.det_mul_column]
  have hw_den : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (w i - w j)) =
      vandermondeDet (fun i ↦ zRt i ^ 2) := by
    rw [vandermondeDet_def]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by simp only [w]; ring
  rw [hcol, hrev_det, grothendieckBialternant_def, hw_den, hBdet, hc_prod]
  have hpow : ((1 - r ^ 2) / α ^ 2) ^ k.choose 2 =
      (α ^ 2)⁻¹ ^ k.choose 2 * (1 - r ^ 2) ^ k.choose 2 := by rw [← mul_pow]; congr 1; ring
  have hpow2 : (r ^ 2 / (1 - r ^ 2)) ^ (∑ a : Fin k, lam a) *
      ((1 - r ^ 2) / r ^ 2) ^ (∑ a : Fin k, lam a) = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hr1, div_self (pow_ne_zero 2 hr0), one_pow]
  change (-(1 - r ^ 2) / α ^ 2) ^ k.choose 2 / vandermondeDet (fun i ↦ zRt i ^ 2) *
      ((∏ j : Fin k, r * zRt j / α) * ((-1 : K) ^ k.choose 2 * A.det)) = _
  rw [show (-(1 - r ^ 2) / α ^ 2 : K) = (-1 : K) * ((1 - r ^ 2) / α ^ 2) by ring, mul_pow]
  calc (-1 : K) ^ k.choose 2 * ((1 - r ^ 2) / α ^ 2) ^ k.choose 2 /
          vandermondeDet (fun i ↦ zRt i ^ 2) *
          ((∏ j : Fin k, r * zRt j / α) * ((-1 : K) ^ k.choose 2 * A.det))
      = ((-1 : K) * (-1 : K)) ^ k.choose 2 * ((1 - r ^ 2) / α ^ 2) ^ k.choose 2 *
          (∏ j : Fin k, r * zRt j / α) * (A.det / vandermondeDet (fun i ↦ zRt i ^ 2)) := by
        rw [mul_pow]; ring
    _ = (∏ j : Fin k, r * zRt j / α) * (α ^ 2)⁻¹ ^ k.choose 2 *
          ((r ^ 2 / (1 - r ^ 2)) ^ (∑ a : Fin k, lam a) *
            ((1 - r ^ 2) / r ^ 2) ^ (∑ a : Fin k, lam a)) *
          (1 - r ^ 2) ^ k.choose 2 * (A.det / vandermondeDet (fun i ↦ zRt i ^ 2)) := by
        have h1m : ((-1 : K) * (-1 : K)) ^ k.choose 2 = 1 := by simp
        rw [hpow, hpow2, h1m, one_mul, mul_one]; ring
    _ = _ := by ring

end Grothendieck

end Papers.arxiv_2606_22004

end
