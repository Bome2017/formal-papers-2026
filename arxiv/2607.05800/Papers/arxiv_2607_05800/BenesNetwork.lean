module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.GaloisRingSim
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Dimension Unimodular Beneš Shear Networks

This module defines an arbitrary-`n` recursive Beneš/Waksman butterfly network `benesMat n θ` built
from `2 × 2` unimodular shear switches
`S(a, b) = [[1, a], [0, 1]] * [[1, 0], [b, 1]] * [[1, a], [0, 1]]`,
and proves its algebraic, complexity, and polynomial-degree properties:

- `det_benesMat`, `isUnit_benesMat`: `det (benesMat n θ) = 1` over every commutative ring `R`
  (including finite fields `𝔽_{p^d}` and Galois rings `GR(p^2, d)`).
- `benesMat_map`: ring-homomorphism functoriality `(benesMat n θ).map φ = benesMat n (φ ∘ θ)`.
- `benesInvParams`, `benesMat_mul_inv`, `benesMat_inv_mul`: explicit parameter reversal for the
  exact two-sided inverse.
- `applyBenesBlockM` (over `FieldOpQuery F`) and `applyBenesGRBlockM` (over `GaloisRingBBQuery`):
  apply `benesMat n θ` to an `n × s` block in at most `6 * n * s * Nat.clog 2 n` ring/field ops.
- `totalDegree_benesMat_le`: entrywise multivariate polynomial degree is at most `6 * Nat.clog 2 n`.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix BigOperators

/-! ### `2 × 2` unimodular shear switch -/

/-- Unimodular `2 × 2` shear switch
`S(a, b) = [[1, a], [0, 1]] * [[1, 0], [b, 1]] * [[1, a], [0, 1]]`. -/
def shear2 {R : Type*} [CommRing R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1 + a * b
    | 0, 1 => 2 * a + a * a * b
    | 1, 0 => b
    | _, _ => 1 + a * b

/-- Every `2 × 2` shear switch has determinant `1`. -/
theorem det_shear2 {R : Type*} [CommRing R] (a b : R) : (shear2 a b).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [shear2, Matrix.of_apply, Fin.val_zero, Fin.val_one]
  ring

/-- `shear2 0 0` is the `2 × 2` identity matrix. -/
theorem shear2_zero {R : Type*} [CommRing R] : shear2 (0 : R) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear2]

/-- `shear2 1 (-1)` is the signed swap matrix `[[0, 1], [-1, 0]]`. -/
theorem shear2_swap {R : Type*} [CommRing R] :
    shear2 (1 : R) (-1) = Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then (1 : R) else if i = 1 ∧ j = 0 then -1 else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear2]; ring

/-- Negating both parameters gives the exact two-sided inverse of `shear2 a b`. -/
theorem shear2_mul_neg {R : Type*} [CommRing R] (a b : R) :
    shear2 a b * shear2 (-a) (-b) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `shear2 (-a) (-b)` is also the left inverse of `shear2 a b`. -/
theorem shear2_neg_mul {R : Type*} [CommRing R] (a b : R) :
    shear2 (-a) (-b) * shear2 a b = 1 := by
  simpa using shear2_mul_neg (-a) (-b)

/-- `shear2` commutes with every ring homomorphism. -/
theorem shear2_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : R) :
    (shear2 a b).map φ = shear2 (φ a) (φ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear2, two_mul]

/-! ### Layer decompositions for the arbitrary-`n` Beneš network -/

/-- Ceiling-log halving bound: `clog 2 (n - n / 2) + 1 ≤ clog 2 n` for `n ≥ 3`. -/
theorem clog_half_add_one_le {n : ℕ} (hn : 3 ≤ n) :
    Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n := by
  have hclog_ge2 : 2 ≤ Nat.clog 2 n := by
    have hlt : 2 ^ 1 < n := by omega
    have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlt
    omega
  have hle_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
  have hhalf_le : n - n / 2 ≤ 2 ^ (Nat.clog 2 n - 1) := by
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      have hk : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
      conv_lhs => rw [hk, pow_succ']
    omega
  have hc := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)
    (y := Nat.clog 2 n - 1)).mpr hhalf_le
  omega

/-- Ceiling-log halving bound: `clog 2 (n / 2) + 1 ≤ clog 2 n` for `n ≥ 3`. -/
theorem clog_half_le {n : ℕ} (hn : 3 ≤ n) :
    Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n :=
  le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega : n / 2 ≤ n - n / 2)) 1)
    (clog_half_add_one_le hn)

/-- Explicit bijection splitting `Fin n` into `m = n / 2` even-slot wires (`Sum.inl`) and
`n - m` odd/tail-slot wires (`Sum.inr`). -/
def benesSplitEquiv (n : ℕ) : Fin n ≃ Fin (n / 2) ⊕ Fin (n - n / 2) where
  toFun k :=
    if h : k.1 < 2 * (n / 2) then
      if k.1 % 2 = 0 then
        Sum.inl ⟨k.1 / 2, by omega⟩
      else
        Sum.inr ⟨k.1 / 2, by omega⟩
    else
      Sum.inr ⟨n / 2, by omega⟩
  invFun
    | Sum.inl i => ⟨2 * i.1, by omega⟩
    | Sum.inr j =>
        if h : j.1 < n / 2 then
          ⟨2 * j.1 + 1, by omega⟩
        else
          ⟨2 * (n / 2), by omega⟩
  left_inv k := by
    by_cases h : k.1 < 2 * (n / 2)
    · by_cases hev : k.1 % 2 = 0
      · simp only [dite_eq_left h, ite_eq_left hev]
        exact Fin.ext (by dsimp; omega)
      · simp only [dite_eq_left h, ite_eq_right hev]
        have hlt : k.1 / 2 < n / 2 := by omega
        simp only [dite_eq_left hlt]
        exact Fin.ext (by dsimp; omega)
    · simp only [dite_eq_right h]
      have hge : ¬ n / 2 < n / 2 := Nat.lt_irrefl _
      simp only [dite_eq_right hge]
      exact Fin.ext (by dsimp; omega)
  right_inv x := by
    rcases x with i | j
    · have h1 : 2 * i.1 < 2 * (n / 2) := by omega
      have h2 : (2 * i.1) % 2 = 0 := by omega
      simp only [dite_eq_left h1, ite_eq_left h2]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · by_cases hj : j.1 < n / 2
      · simp only [dite_eq_left hj]
        have h1 : 2 * j.1 + 1 < 2 * (n / 2) := by omega
        have h2 : ¬ (2 * j.1 + 1) % 2 = 0 := by omega
        simp only [dite_eq_left h1, ite_eq_right h2]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      · simp only [dite_eq_right hj]
        have h1 : ¬ 2 * (n / 2) < 2 * (n / 2) := Nat.lt_irrefl _
        simp only [dite_eq_right h1]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

/-- Characterization of the left (`Sum.inl`) wires under `benesSplitEquiv n`. -/
theorem benesSplitEquiv_isLeft_iff (n : ℕ) (x : Fin n) :
    (benesSplitEquiv n x).isLeft = true ↔ x.1 < 2 * (n / 2) ∧ x.1 % 2 = 0 := by
  by_cases h : x.1 < 2 * (n / 2)
  · by_cases hev : x.1 % 2 = 0 <;> simp [benesSplitEquiv, h, hev]
  · simp [benesSplitEquiv, h]

/-- Block-diagonal layer applying `n / 2` independent `2 × 2` shear switches on adjacent pairs
`(2i, 2i + 1)` (and leaving the lone wire `2 * (n / 2)` fixed when `n` is odd). -/
def pairLayer {R : Type*} [CommRing R] (n : ℕ) (sw : Fin (n / 2) → R × R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c =>
    if hr : r.1 < 2 * (n / 2) then
      if hc : c.1 < 2 * (n / 2) then
        if r.1 / 2 = c.1 / 2 then
          shear2 (sw ⟨r.1 / 2, by omega⟩).1 (sw ⟨r.1 / 2, by omega⟩).2
            ⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩
        else 0
      else 0
    else
      if r = c then 1 else 0

/-- Entry formula for `pairLayer n sw r c`. -/
theorem pairLayer_apply {R : Type*} [CommRing R] (n : ℕ) (sw : Fin (n / 2) → R × R)
    (r c : Fin n) :
    pairLayer n sw r c =
      if hr : r.1 < 2 * (n / 2) then
        if c.1 < 2 * (n / 2) then
          if r.1 / 2 = c.1 / 2 then
            shear2 (sw ⟨r.1 / 2, by omega⟩).1 (sw ⟨r.1 / 2, by omega⟩).2
              ⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩
          else 0
        else 0
      else
        if r = c then 1 else 0 := by
  simp [pairLayer]

private def pairBlockEquiv (n : ℕ) : Fin n ≃ (Fin 2 × Fin (n / 2)) ⊕ Fin (n - 2 * (n / 2)) where
  toFun k :=
    if h : k.1 < 2 * (n / 2) then
      Sum.inl (⟨k.1 % 2, Nat.mod_lt _ (by decide)⟩, ⟨k.1 / 2, by omega⟩)
    else
      Sum.inr ⟨k.1 - 2 * (n / 2), by omega⟩
  invFun
    | Sum.inl (b, i) => ⟨2 * i.1 + b.1, by omega⟩
    | Sum.inr j => ⟨2 * (n / 2) + j.1, by omega⟩
  left_inv k := by
    by_cases h : k.1 < 2 * (n / 2)
    · simp only [dite_eq_left h]; exact Fin.ext (by dsimp; omega)
    · simp only [dite_eq_right h]; exact Fin.ext (by dsimp; omega)
  right_inv x := by
    rcases x with ⟨b, i⟩ | j
    · have h : 2 * i.1 + b.1 < 2 * (n / 2) := by omega
      simp only [dite_eq_left h]
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    · have h : ¬ 2 * (n / 2) + j.1 < 2 * (n / 2) := by omega
      simp only [dite_eq_right h]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

/-- Every `pairLayer` has determinant `1`. -/
theorem det_pairLayer {R : Type*} [CommRing R] (n : ℕ) (sw : Fin (n / 2) → R × R) :
    (pairLayer n sw).det = 1 := by
  let B : Matrix (Fin 2 × Fin (n / 2)) (Fin 2 × Fin (n / 2)) R :=
    Matrix.blockDiagonal fun i => shear2 (sw i).1 (sw i).2
  have hsub : pairLayer n sw =
      (Matrix.fromBlocks B 0 0 (1 : Matrix (Fin (n - 2 * (n / 2))) _ R)).submatrix
        (pairBlockEquiv n) (pairBlockEquiv n) := by
    ext r c
    simp only [pairLayer, Matrix.of_apply, Matrix.submatrix_apply, pairBlockEquiv, Equiv.coe_fn_mk]
    by_cases hr : r.1 < 2 * (n / 2)
    · by_cases hc : c.1 < 2 * (n / 2)
      · simp only [dite_eq_left hr, dite_eq_left hc, Matrix.fromBlocks_apply₁₁, B,
          Matrix.blockDiagonal_apply]
        by_cases heq : r.1 / 2 = c.1 / 2
        · have hfin : (⟨r.1 / 2, by omega⟩ : Fin (n / 2)) = ⟨c.1 / 2, by omega⟩ := Fin.ext heq
          simp only [ite_eq_left heq, ite_eq_left hfin]
        · have hfin : (⟨r.1 / 2, by omega⟩ : Fin (n / 2)) ≠ ⟨c.1 / 2, by omega⟩ :=
            fun h => heq (congrArg Fin.val h)
          simp only [ite_eq_right heq, ite_eq_right hfin]
      · simp only [dite_eq_left hr, dite_eq_right hc, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · by_cases hc : c.1 < 2 * (n / 2)
      · simp only [dite_eq_right hr, dite_eq_left hc, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hne : r ≠ c := fun h => hr (h ▸ hc)
        simp [hne]
      · simp only [dite_eq_right hr, dite_eq_right hc, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        by_cases hrc : r = c
        · subst hrc; simp
        · have hne : (⟨r.1 - 2 * (n / 2), by omega⟩ : Fin (n - 2 * (n / 2))) ≠
              ⟨c.1 - 2 * (n / 2), by omega⟩ := by
            intro h; apply hrc
            exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          simp [hrc, hne]
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hdetB : B.det = ∏ i : Fin (n / 2), (shear2 (sw i).1 (sw i).2).det := by
    simp [B]
  rw [hdetB]
  simp [det_shear2]

/-- `pairLayer` commutes with every ring homomorphism. -/
theorem pairLayer_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
    (sw : Fin (n / 2) → R × R) :
    (pairLayer n sw).map φ = pairLayer n (fun i => (φ (sw i).1, φ (sw i).2)) := by
  ext r c
  simp only [Matrix.map_apply, pairLayer, Matrix.of_apply]
  split_ifs with hr hc heq hrc
  · simpa only [Matrix.map_apply] using
      congrFun (congrFun (shear2_map φ (sw ⟨r.1 / 2, by omega⟩).1 (sw ⟨r.1 / 2, by omega⟩).2)
        ⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩) ⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩
  · exact map_zero φ
  · exact map_zero φ
  · exact map_one φ
  · exact map_zero φ

/-- Negating all switch parameters gives the inverse of `pairLayer`. -/
theorem pairLayer_mul_neg {R : Type*} [CommRing R] (n : ℕ) (sw : Fin (n / 2) → R × R) :
    pairLayer n sw * pairLayer n (fun i => (-(sw i).1, -(sw i).2)) = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hr : r.1 < 2 * (n / 2)
  · set i := r.1 / 2
    have hi : i < n / 2 := by omega
    have hsum : (∑ k : Fin n, pairLayer n sw r k *
        pairLayer n (fun j => (-(sw j).1, -(sw j).2)) k c) =
        ∑ b : Fin 2, shear2 (sw ⟨i, hi⟩).1 (sw ⟨i, hi⟩).2 ⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩ b *
          pairLayer n (fun j => (-(sw j).1, -(sw j).2)) ⟨2 * i + b.1, by omega⟩ c := by
      rw [Fin.sum_univ_two]
      have h0 : (⟨2 * i + 0, by omega⟩ : Fin n) ≠ ⟨2 * i + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [Finset.sum_eq_add ⟨2 * i + 0, by omega⟩ ⟨2 * i + 1, by omega⟩ h0]
      · simp only [pairLayer, Matrix.of_apply, dite_eq_left hr, Fin.val_zero, Fin.val_one]
        have h0lt : 2 * i + 0 < 2 * (n / 2) := by omega
        have h1lt : 2 * i + 1 < 2 * (n / 2) := by omega
        have h0div : r.1 / 2 = (2 * i + 0) / 2 := by omega
        have h1div : r.1 / 2 = (2 * i + 1) / 2 := by omega
        have h0mod : (⟨(2 * i + 0) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 :=
          Fin.ext (by dsimp; omega)
        have h1mod : (⟨(2 * i + 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 :=
          Fin.ext (by dsimp; omega)
        simp only [dite_eq_left h0lt, dite_eq_left h1lt, ite_eq_left h0div, ite_eq_left h1div,
          h0mod, h1mod]
        rfl
      · intro k _ ⟨hk0, hk1⟩
        have hzero : pairLayer n sw r k = 0 := by
          simp only [pairLayer, Matrix.of_apply, dite_eq_left hr]
          by_cases hk : k.1 < 2 * (n / 2)
          · simp only [dite_eq_left hk]
            have hne : r.1 / 2 ≠ k.1 / 2 := by
              intro hdiv
              have : k.1 = 2 * i + 0 ∨ k.1 = 2 * i + 1 := by omega
              rcases this with h | h
              · exact hk0 (Fin.ext h)
              · exact hk1 (Fin.ext h)
            simp [hne]
          · simp [hk]
        rw [hzero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    by_cases hc : c.1 < 2 * (n / 2) ∧ r.1 / 2 = c.1 / 2
    · have hinner : ∀ b : Fin 2,
          pairLayer n (fun j => (-(sw j).1, -(sw j).2)) ⟨2 * i + b.1, by omega⟩ c =
          shear2 (-(sw ⟨i, hi⟩).1) (-(sw ⟨i, hi⟩).2) b ⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩ := by
        intro b
        have hlt : 2 * i + b.1 < 2 * (n / 2) := by omega
        have hdiv : (2 * i + b.1) / 2 = c.1 / 2 := by omega
        simp only [pairLayer, Matrix.of_apply, dite_eq_left hlt, dite_eq_left hc.1,
          ite_eq_left hdiv]
        have hidx : (⟨(2 * i + b.1) / 2, by omega⟩ : Fin (n / 2)) = ⟨i, hi⟩ :=
          Fin.ext (by dsimp; omega)
        have hmod : (⟨(2 * i + b.1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b :=
          Fin.ext (by dsimp; omega)
        rw [hidx, hmod]
      simp_rw [hinner]
      have hmul := congrFun (congrFun (shear2_mul_neg (sw ⟨i, hi⟩).1 (sw ⟨i, hi⟩).2)
        ⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩) ⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul
      rw [hmul]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hmod_ne : (⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ≠
            ⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩ := by
          intro h; apply hrc
          exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [hrc, hmod_ne]
    · have hrc : r ≠ c := by
        intro h; subst h; exact hc ⟨hr, rfl⟩
      rw [ite_eq_right hrc]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hzero : pairLayer n (fun j => (-(sw j).1, -(sw j).2)) ⟨2 * i + b.1, by omega⟩ c = 0 := by
        have hlt : 2 * i + b.1 < 2 * (n / 2) := by omega
        simp only [pairLayer, Matrix.of_apply, dite_eq_left hlt]
        by_cases hc1 : c.1 < 2 * (n / 2)
        · simp only [dite_eq_left hc1]
          have hne : (2 * i + b.1) / 2 ≠ c.1 / 2 := by
            have : r.1 / 2 ≠ c.1 / 2 := fun h => hc ⟨hc1, h⟩
            omega
          simp [hne]
        · simp [hc1]
      rw [hzero, mul_zero]
  · rw [Finset.sum_eq_single r]
    · simp only [pairLayer, Matrix.of_apply, dite_eq_right hr, ite_true, one_mul]
    · intro k _ hkr
      simp only [pairLayer, Matrix.of_apply, dite_eq_right hr, ite_eq_right hkr.symm, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Split layer routing even slots through `T` and odd/tail slots through `B`. -/
def splitLayer {R : Type*} [CommRing R] (n : ℕ)
    (T : Matrix (Fin (n / 2)) (Fin (n / 2)) R)
    (B : Matrix (Fin (n - n / 2)) (Fin (n - n / 2)) R) : Matrix (Fin n) (Fin n) R :=
  (Matrix.fromBlocks T 0 0 B).submatrix (benesSplitEquiv n) (benesSplitEquiv n)

/-- Entry formula for `splitLayer n T B r c`. -/
theorem splitLayer_apply {R : Type*} [CommRing R] (n : ℕ)
    (T : Matrix (Fin (n / 2)) (Fin (n / 2)) R)
    (B : Matrix (Fin (n - n / 2)) (Fin (n - n / 2)) R) (r c : Fin n) :
    splitLayer n T B r c =
      Matrix.fromBlocks T 0 0 B (benesSplitEquiv n r) (benesSplitEquiv n c) := by
  simp [splitLayer]

/-- Determinant of `splitLayer` is `T.det * B.det`. -/
theorem det_splitLayer {R : Type*} [CommRing R] (n : ℕ)
    (T : Matrix (Fin (n / 2)) (Fin (n / 2)) R)
    (B : Matrix (Fin (n - n / 2)) (Fin (n - n / 2)) R) :
    (splitLayer n T B).det = T.det * B.det := by
  rw [splitLayer, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]

/-- `splitLayer` commutes with matrix multiplication. -/
theorem splitLayer_mul {R : Type*} [CommRing R] (n : ℕ)
    (T₁ T₂ : Matrix (Fin (n / 2)) (Fin (n / 2)) R)
    (B₁ B₂ : Matrix (Fin (n - n / 2)) (Fin (n - n / 2)) R) :
    splitLayer n T₁ B₁ * splitLayer n T₂ B₂ = splitLayer n (T₁ * T₂) (B₁ * B₂) := by
  unfold splitLayer
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  simp [Matrix.fromBlocks_multiply]

/-- `splitLayer n 1 1 = 1`. -/
theorem splitLayer_one {R : Type*} [CommRing R] (n : ℕ) :
    splitLayer n (1 : Matrix (Fin (n / 2)) _ R) (1 : Matrix (Fin (n - n / 2)) _ R) = 1 := by
  ext r c
  simp only [splitLayer, Matrix.submatrix_apply, Matrix.fromBlocks_one, Matrix.one_apply]
  simp [(benesSplitEquiv n).injective.eq_iff]

/-- `splitLayer` commutes with ring homomorphisms. -/
theorem splitLayer_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
    (T : Matrix (Fin (n / 2)) (Fin (n / 2)) R)
    (B : Matrix (Fin (n - n / 2)) (Fin (n - n / 2)) R) :
    (splitLayer n T B).map φ = splitLayer n (T.map φ) (B.map φ) := by
  ext r c
  simp only [Matrix.map_apply, splitLayer, Matrix.submatrix_apply]
  cases benesSplitEquiv n r <;> cases benesSplitEquiv n c <;> simp

/-! ### Recursive Beneš network definition, unimodularity, and exact inverse -/

/-- Number of scalar parameters in an `n`-wire Beneš shear network. -/
def benesParamCount (n : ℕ) : ℕ :=
  if h : n < 2 then 0
  else if h2 : n = 2 then 2
  else
    let m := n / 2
    2 * m + benesParamCount m + benesParamCount (n - m) + 2 * m
termination_by n
decreasing_by
  all_goals omega

/-- `benesParamCount 2 = 2`. -/
theorem benesParamCount_two : benesParamCount 2 = 2 := by
  rw [benesParamCount]
  simp

/-- Recurrence equation for `benesParamCount n` when `3 ≤ n`. -/
theorem benesParamCount_ge3 {n : ℕ} (hn : 3 ≤ n) :
    benesParamCount n =
      2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) + 2 * (n / 2) := by
  rw [benesParamCount]
  have h1 : ¬ n < 2 := by omega
  have h2 : n ≠ 2 := by omega
  simp [h1, h2]

/-- Extract input-layer switch pairs from a flat Beneš parameter vector (for `3 ≤ n`). -/
def sliceInSw {R : Type*} {n : ℕ} (hn : 3 ≤ n)
    (θ : Fin (benesParamCount n) → R) : Fin (n / 2) → R × R :=
  fun i =>
    (θ ⟨2 * i.1, by rw [benesParamCount_ge3 hn]; omega⟩,
     θ ⟨2 * i.1 + 1, by rw [benesParamCount_ge3 hn]; omega⟩)

/-- Extract top-subnetwork parameters from a flat Beneš parameter vector (for `3 ≤ n`). -/
def sliceTop {R : Type*} {n : ℕ} (hn : 3 ≤ n)
    (θ : Fin (benesParamCount n) → R) : Fin (benesParamCount (n / 2)) → R :=
  fun j => θ ⟨2 * (n / 2) + j.1, by rw [benesParamCount_ge3 hn]; omega⟩

/-- Extract bottom-subnetwork parameters from a flat Beneš parameter vector (for `3 ≤ n`). -/
def sliceBot {R : Type*} {n : ℕ} (hn : 3 ≤ n)
    (θ : Fin (benesParamCount n) → R) : Fin (benesParamCount (n - n / 2)) → R :=
  fun j => θ ⟨2 * (n / 2) + benesParamCount (n / 2) + j.1, by rw [benesParamCount_ge3 hn]; omega⟩

/-- Extract output-layer switch pairs from a flat Beneš parameter vector (for `3 ≤ n`). -/
def sliceOutSw {R : Type*} {n : ℕ} (hn : 3 ≤ n)
    (θ : Fin (benesParamCount n) → R) : Fin (n / 2) → R × R :=
  fun i =>
    (θ ⟨2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) + 2 * i.1,
        by rw [benesParamCount_ge3 hn]; omega⟩,
     θ ⟨2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) + 2 * i.1 + 1,
        by rw [benesParamCount_ge3 hn]; omega⟩)

/-- Pack four layer parameter tables into a flat Beneš parameter vector (for `3 ≤ n`). -/
def packParams {R : Type*} {n : ℕ} (hn : 3 ≤ n)
    (inSw : Fin (n / 2) → R × R)
    (topθ : Fin (benesParamCount (n / 2)) → R)
    (botθ : Fin (benesParamCount (n - n / 2)) → R)
    (outSw : Fin (n / 2) → R × R) : Fin (benesParamCount n) → R :=
  fun k =>
    if h1 : k.1 < 2 * (n / 2) then
      if k.1 % 2 = 0 then (inSw ⟨k.1 / 2, by omega⟩).1 else (inSw ⟨k.1 / 2, by omega⟩).2
    else if h2 : k.1 < 2 * (n / 2) + benesParamCount (n / 2) then
      topθ ⟨k.1 - 2 * (n / 2), by omega⟩
    else if h3 : k.1 < 2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) then
      botθ ⟨k.1 - (2 * (n / 2) + benesParamCount (n / 2)), by omega⟩
    else
      if (k.1 - (2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2))) % 2 = 0 then
        (outSw ⟨(k.1 - (2 * (n / 2) + benesParamCount (n / 2) +
            benesParamCount (n - n / 2))) / 2,
          by have hk := k.2; have hpc := benesParamCount_ge3 hn; omega⟩).1
      else
        (outSw ⟨(k.1 - (2 * (n / 2) + benesParamCount (n / 2) +
            benesParamCount (n - n / 2))) / 2,
          by have hk := k.2; have hpc := benesParamCount_ge3 hn; omega⟩).2

/-- Extracting `sliceInSw` after `packParams` recovers `inSw`. -/
theorem sliceInSw_pack {R : Type*} {n : ℕ} (hn : 3 ≤ n)
    (inSw : Fin (n / 2) → R × R)
    (topθ : Fin (benesParamCount (n / 2)) → R)
    (botθ : Fin (benesParamCount (n - n / 2)) → R)
    (outSw : Fin (n / 2) → R × R) :
    sliceInSw hn (packParams hn inSw topθ botθ outSw) = inSw := by
  funext i
  ext
  · simp only [sliceInSw, packParams]
    have h1 : 2 * i.1 < 2 * (n / 2) := by omega
    have h2 : (2 * i.1) % 2 = 0 := by omega
    simp only [dite_eq_left h1, ite_eq_left h2]
    have hidx : (⟨2 * i.1 / 2, by omega⟩ : Fin (n / 2)) = i := Fin.ext (by dsimp; omega)
    rw [hidx]
  · simp only [sliceInSw, packParams]
    have h1 : 2 * i.1 + 1 < 2 * (n / 2) := by omega
    have h2 : ¬ (2 * i.1 + 1) % 2 = 0 := by omega
    simp only [dite_eq_left h1, ite_eq_right h2]
    have hidx : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin (n / 2)) = i := Fin.ext (by dsimp; omega)
    rw [hidx]

/-- Extracting `sliceTop` after `packParams` recovers `topθ`. -/
theorem sliceTop_pack {R : Type*} {n : ℕ} (hn : 3 ≤ n)
    (inSw : Fin (n / 2) → R × R)
    (topθ : Fin (benesParamCount (n / 2)) → R)
    (botθ : Fin (benesParamCount (n - n / 2)) → R)
    (outSw : Fin (n / 2) → R × R) :
    sliceTop hn (packParams hn inSw topθ botθ outSw) = topθ := by
  funext j
  simp only [sliceTop, packParams]
  have h1 : ¬ 2 * (n / 2) + j.1 < 2 * (n / 2) := by omega
  have h2 : 2 * (n / 2) + j.1 < 2 * (n / 2) + benesParamCount (n / 2) := by omega
  simp only [dite_eq_right h1, dite_eq_left h2]
  have hidx : (⟨2 * (n / 2) + j.1 - 2 * (n / 2), by omega⟩ : Fin (benesParamCount (n / 2))) = j :=
    Fin.ext (by dsimp; omega)
  rw [hidx]

/-- Extracting `sliceBot` after `packParams` recovers `botθ`. -/
theorem sliceBot_pack {R : Type*} {n : ℕ} (hn : 3 ≤ n)
    (inSw : Fin (n / 2) → R × R)
    (topθ : Fin (benesParamCount (n / 2)) → R)
    (botθ : Fin (benesParamCount (n - n / 2)) → R)
    (outSw : Fin (n / 2) → R × R) :
    sliceBot hn (packParams hn inSw topθ botθ outSw) = botθ := by
  funext j
  simp only [sliceBot, packParams]
  have h1 : ¬ 2 * (n / 2) + benesParamCount (n / 2) + j.1 < 2 * (n / 2) := by omega
  have h2 : ¬ 2 * (n / 2) + benesParamCount (n / 2) + j.1 <
      2 * (n / 2) + benesParamCount (n / 2) := by omega
  have h3 : 2 * (n / 2) + benesParamCount (n / 2) + j.1 <
      2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) := by omega
  simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
  have hidx : (⟨2 * (n / 2) + benesParamCount (n / 2) + j.1 -
      (2 * (n / 2) + benesParamCount (n / 2)), by omega⟩ : Fin (benesParamCount (n - n / 2))) = j :=
    Fin.ext (by dsimp; omega)
  rw [hidx]

/-- Extracting `sliceOutSw` after `packParams` recovers `outSw`. -/
theorem sliceOutSw_pack {R : Type*} {n : ℕ} (hn : 3 ≤ n)
    (inSw : Fin (n / 2) → R × R)
    (topθ : Fin (benesParamCount (n / 2)) → R)
    (botθ : Fin (benesParamCount (n - n / 2)) → R)
    (outSw : Fin (n / 2) → R × R) :
    sliceOutSw hn (packParams hn inSw topθ botθ outSw) = outSw := by
  funext i
  ext
  · simp only [sliceOutSw, packParams]
    have h1 : ¬ 2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) + 2 * i.1 <
        2 * (n / 2) := by omega
    have h2 : ¬ 2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) + 2 * i.1 <
        2 * (n / 2) + benesParamCount (n / 2) := by omega
    have h3 : ¬ 2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) + 2 * i.1 <
        2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) := by omega
    have h4 : (2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) + 2 * i.1 -
        (2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2))) % 2 = 0 := by omega
    simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, ite_eq_left h4]
    have hidx : (⟨(2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) + 2 * i.1 -
        (2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2))) / 2,
        by omega⟩ : Fin (n / 2)) = i := Fin.ext (by dsimp; omega)
    rw [hidx]
  · simp only [sliceOutSw, packParams]
    have h1 : ¬ 2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) + 2 * i.1 + 1 <
        2 * (n / 2) := by omega
    have h2 : ¬ 2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) + 2 * i.1 + 1 <
        2 * (n / 2) + benesParamCount (n / 2) := by omega
    have h3 : ¬ 2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) + 2 * i.1 + 1 <
        2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) := by omega
    have h4 : ¬ (2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) + 2 * i.1 + 1 -
        (2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2))) % 2 = 0 := by omega
    simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, ite_eq_right h4]
    have hidx : (⟨(2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2) +
        2 * i.1 + 1 - (2 * (n / 2) + benesParamCount (n / 2) + benesParamCount (n - n / 2))) / 2,
        by omega⟩ : Fin (n / 2)) = i := Fin.ext (by dsimp; omega)
    rw [hidx]

/-- The `n × n` unimodular Beneš shear-network matrix over any commutative ring `R`, parameterized
by `θ : Fin (benesParamCount n) → R`. -/
def benesMat {R : Type*} [CommRing R] (n : ℕ) (θ : Fin (benesParamCount n) → R) :
    Matrix (Fin n) (Fin n) R :=
  if h1 : n < 2 then 1
  else if h2 : n = 2 then
    let θ₂ : Fin 2 → R := fun i => θ (Fin.cast (by rw [h2, benesParamCount_two]) i)
    (shear2 (θ₂ 0) (θ₂ 1)).submatrix (Fin.cast h2) (Fin.cast h2)
  else
    have hn : 3 ≤ n := by omega
    pairLayer n (sliceOutSw hn θ) *
      splitLayer n (benesMat (n / 2) (sliceTop hn θ)) (benesMat (n - n / 2) (sliceBot hn θ)) *
      pairLayer n (sliceInSw hn θ)
termination_by n
decreasing_by
  all_goals omega

/-- Unfolding lemma for `benesMat n θ` when `n < 2`. -/
theorem benesMat_lt_two {R : Type*} [CommRing R] {n : ℕ} (hn : n < 2)
    (θ : Fin (benesParamCount n) → R) :
    benesMat n θ = 1 := by
  rw [benesMat, dite_eq_left hn]

/-- Unfolding lemma for `benesMat 2 θ`. -/
theorem benesMat_two {R : Type*} [CommRing R] (θ : Fin (benesParamCount 2) → R) :
    benesMat 2 θ =
      shear2 (θ (Fin.cast benesParamCount_two.symm 0))
        (θ (Fin.cast benesParamCount_two.symm 1)) := by
  rw [benesMat]
  simp only [show ¬ (2 < 2) from by omega, ↓reduceDIte]
  ext i j
  simp

/-- Unfolding lemma for `benesMat n θ` when `3 ≤ n`. -/
theorem benesMat_ge3 {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n)
    (θ : Fin (benesParamCount n) → R) :
    benesMat n θ =
      pairLayer n (sliceOutSw hn θ) *
        splitLayer n (benesMat (n / 2) (sliceTop hn θ)) (benesMat (n - n / 2) (sliceBot hn θ)) *
        pairLayer n (sliceInSw hn θ) := by
  rw [benesMat]
  have h1 : ¬ n < 2 := by omega
  have h2 : n ≠ 2 := by omega
  simp [h1, h2]

/-- Every Beneš preconditioner matrix has determinant `1` over every commutative ring `R`. -/
theorem det_benesMat {R : Type*} [CommRing R] (n : ℕ) (θ : Fin (benesParamCount n) → R) :
    (benesMat n θ).det = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n < 2
    · rw [benesMat, dite_eq_left h1, Matrix.det_one]
    · by_cases h2 : n = 2
      · subst h2
        rw [benesMat]
        simp only [show ¬ (2 < 2) from by omega, ↓reduceDIte]
        simpa using det_shear2 (θ (Fin.cast benesParamCount_two.symm 0))
          (θ (Fin.cast benesParamCount_two.symm 1))
      · have hn : 3 ≤ n := by omega
        rw [benesMat_ge3 hn, Matrix.det_mul, Matrix.det_mul, det_pairLayer, det_pairLayer,
          det_splitLayer, ih (n / 2) (by omega), ih (n - n / 2) (by omega)]
        ring

/-- Every Beneš preconditioner matrix is invertible over every commutative ring `R`. -/
theorem isUnit_benesMat {R : Type*} [CommRing R] (n : ℕ) (θ : Fin (benesParamCount n) → R) :
    IsUnit (benesMat n θ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_benesMat]; exact isUnit_one)

/-- `benesMat` commutes with every ring homomorphism `φ : R →+* S`. -/
theorem benesMat_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (θ : Fin (benesParamCount n) → R) :
    (benesMat n θ).map φ = benesMat n (φ ∘ θ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n < 2
    · rw [benesMat, benesMat, dite_eq_left h1, dite_eq_left h1]
      ext i j; simp [Matrix.one_apply]
    · by_cases h2 : n = 2
      · subst h2
        rw [benesMat, benesMat]
        simp only [show ¬ (2 < 2) from by omega, ↓reduceDIte]
        ext i j
        have := congrFun (congrFun (shear2_map φ (θ (Fin.cast benesParamCount_two.symm 0))
          (θ (Fin.cast benesParamCount_two.symm 1))) i) j
        simpa [Matrix.map_apply, Function.comp_apply] using this
      · have hn : 3 ≤ n := by omega
        rw [benesMat_ge3 hn, benesMat_ge3 hn, Matrix.map_mul, Matrix.map_mul, pairLayer_map,
          pairLayer_map, splitLayer_map, ih (n / 2) (by omega), ih (n - n / 2) (by omega)]
        rfl

/-- Parameter vector for the exact inverse `(benesMat n θ)⁻¹`, obtained by negating all shear
parameters and reversing layer order. -/
def benesInvParams {R : Type*} [CommRing R] (n : ℕ) (θ : Fin (benesParamCount n) → R) :
    Fin (benesParamCount n) → R :=
  if h1 : n < 2 then θ
  else if h2 : n = 2 then fun i => -θ i
  else
    have hn : 3 ≤ n := by omega
    packParams hn
      (fun i => (-(sliceOutSw hn θ i).1, -(sliceOutSw hn θ i).2))
      (benesInvParams (n / 2) (sliceTop hn θ))
      (benesInvParams (n - n / 2) (sliceBot hn θ))
      (fun i => (-(sliceInSw hn θ i).1, -(sliceInSw hn θ i).2))
termination_by n
decreasing_by
  all_goals omega

/-- `benesMat n (benesInvParams n θ)` is the exact right inverse of `benesMat n θ`. -/
theorem benesMat_mul_inv {R : Type*} [CommRing R] (n : ℕ) (θ : Fin (benesParamCount n) → R) :
    benesMat n θ * benesMat n (benesInvParams n θ) = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n < 2
    · rw [benesMat, benesMat, dite_eq_left h1, dite_eq_left h1, mul_one]
    · by_cases h2 : n = 2
      · subst h2
        rw [benesMat, benesMat, benesInvParams]
        simp only [show ¬ (2 < 2) from by omega, ↓reduceDIte]
        simpa using shear2_mul_neg (θ (Fin.cast benesParamCount_two.symm 0))
          (θ (Fin.cast benesParamCount_two.symm 1))
      · have hn : 3 ≤ n := by omega
        rw [benesMat_ge3 hn, benesMat_ge3 hn, benesInvParams]
        simp only [dite_eq_right h1, dite_eq_right h2, sliceInSw_pack, sliceTop_pack,
          sliceBot_pack, sliceOutSw_pack]
        calc (pairLayer n (sliceOutSw hn θ) *
              splitLayer n (benesMat (n / 2) (sliceTop hn θ))
                (benesMat (n - n / 2) (sliceBot hn θ)) *
              pairLayer n (sliceInSw hn θ)) *
            (pairLayer n (fun i => (-(sliceInSw hn θ i).1, -(sliceInSw hn θ i).2)) *
              splitLayer n (benesMat (n / 2) (benesInvParams (n / 2) (sliceTop hn θ)))
                (benesMat (n - n / 2) (benesInvParams (n - n / 2) (sliceBot hn θ))) *
              pairLayer n (fun i => (-(sliceOutSw hn θ i).1, -(sliceOutSw hn θ i).2)))
            = pairLayer n (sliceOutSw hn θ) *
              (splitLayer n (benesMat (n / 2) (sliceTop hn θ))
                (benesMat (n - n / 2) (sliceBot hn θ)) *
                (pairLayer n (sliceInSw hn θ) *
                  pairLayer n (fun i => (-(sliceInSw hn θ i).1, -(sliceInSw hn θ i).2))) *
                splitLayer n (benesMat (n / 2) (benesInvParams (n / 2) (sliceTop hn θ)))
                  (benesMat (n - n / 2) (benesInvParams (n - n / 2) (sliceBot hn θ)))) *
              pairLayer n (fun i => (-(sliceOutSw hn θ i).1, -(sliceOutSw hn θ i).2)) := by
              simp only [Matrix.mul_assoc]
          _ = pairLayer n (sliceOutSw hn θ) *
              (splitLayer n
                (benesMat (n / 2) (sliceTop hn θ) *
                  benesMat (n / 2) (benesInvParams (n / 2) (sliceTop hn θ)))
                (benesMat (n - n / 2) (sliceBot hn θ) *
                  benesMat (n - n / 2) (benesInvParams (n - n / 2) (sliceBot hn θ)))) *
              pairLayer n (fun i => (-(sliceOutSw hn θ i).1, -(sliceOutSw hn θ i).2)) := by
              rw [pairLayer_mul_neg, Matrix.mul_one, splitLayer_mul]
          _ = pairLayer n (sliceOutSw hn θ) *
              pairLayer n (fun i => (-(sliceOutSw hn θ i).1, -(sliceOutSw hn θ i).2)) := by
              rw [ih (n / 2) (by omega), ih (n - n / 2) (by omega), splitLayer_one, Matrix.mul_one]
          _ = 1 := pairLayer_mul_neg n (sliceOutSw hn θ)

/-- `benesMat n (benesInvParams n θ)` is also the exact left inverse of `benesMat n θ`. -/
theorem benesMat_inv_mul {R : Type*} [CommRing R] (n : ℕ) (θ : Fin (benesParamCount n) → R) :
    benesMat n (benesInvParams n θ) * benesMat n θ = 1 := by
  obtain ⟨u, hu⟩ := isUnit_benesMat n θ
  have h1 : (u : Matrix (Fin n) (Fin n) R) * benesMat n (benesInvParams n θ) = 1 := by
    rw [hu]; exact benesMat_mul_inv n θ
  have h2 : benesMat n (benesInvParams n θ) = ↑u⁻¹ := by
    calc benesMat n (benesInvParams n θ)
        = ↑u⁻¹ * (↑u * benesMat n (benesInvParams n θ)) := by simp [← mul_assoc]
      _ = ↑u⁻¹ := by rw [h1, mul_one]
  rw [h2, ← hu, Units.inv_mul]

/-! ### Generic `O(n s log n)` application in any `FreeM Q` ring/field monad -/

/-- Apply `shear2 a b` to `(x₀, x₁)` using 3 multiplications and 3 additions in `FreeM Q`. -/
def applyShear2PairWithM {Q : Type → Type*} {R : Type}
    (addOp mulOp : R → R → FreeM Q R) (a b x₀ x₁ : R) : FreeM Q (R × R) := do
  let t₁ ← mulOp a x₁
  let r₀ ← addOp x₀ t₁
  let t₂ ← mulOp b r₀
  let r₁ ← addOp x₁ t₂
  let t₃ ← mulOp a r₁
  let y₀ ← addOp r₀ t₃
  pure (y₀, r₁)

private theorem eval_applyShear2PairWithM {Q : Type → Type*} {R : Type} [CommRing R]
    {oracle : {ι : Type} → Q ι → ι}
    {addOp mulOp : R → R → FreeM Q R}
    (hadd : ∀ x y, (addOp x y).eval oracle = x + y)
    (hmul : ∀ x y, (mulOp x y).eval oracle = x * y)
    (a b x₀ x₁ : R) :
    let res := (applyShear2PairWithM addOp mulOp a b x₀ x₁).eval oracle
    res.1 = shear2 a b 0 0 * x₀ + shear2 a b 0 1 * x₁ ∧
    res.2 = shear2 a b 1 0 * x₀ + shear2 a b 1 1 * x₁ := by
  simp only [applyShear2PairWithM, eval_bind, eval_pure, hadd, hmul, shear2,
    Matrix.of_apply, Fin.val_zero, Fin.val_one]
  constructor <;> ring

private theorem cost_applyShear2PairWithM {Q : Type → Type*} {R : Type}
    {oracle : {ι : Type} → Q ι → ι} {weight : {ι : Type} → Q ι → ℕ}
    {addOp mulOp : R → R → FreeM Q R}
    (hadd : ∀ x y, (addOp x y).cost oracle weight = 1)
    (hmul : ∀ x y, (mulOp x y).cost oracle weight = 1)
    (a b x₀ x₁ : R) :
    (applyShear2PairWithM addOp mulOp a b x₀ x₁).cost oracle weight = 6 := by
  simp [applyShear2PairWithM, cost_bind, hadd, hmul]

/-- Apply `pairLayer n sw` to an `n × s` block inside any `FreeM Q`. -/
def applyPairLayerBlockWithM {Q : Type → Type*} {R : Type}
    (addOp mulOp : R → R → FreeM Q R) {n s : ℕ}
    (sw : Fin (n / 2) → R × R) (X : Matrix (Fin n) (Fin s) R) :
    FreeM Q (Matrix (Fin n) (Fin s) R) := do
  let pairs ← seqFinM fun i : Fin (n / 2) =>
    seqFinM fun col : Fin s =>
      applyShear2PairWithM addOp mulOp (sw i).1 (sw i).2
        (X ⟨2 * i.1, by omega⟩ col) (X ⟨2 * i.1 + 1, by omega⟩ col)
  pure (Matrix.of fun r col =>
    if hr : r.1 < 2 * (n / 2) then
      if r.1 % 2 = 0 then
        (pairs ⟨r.1 / 2, by omega⟩ col).1
      else
        (pairs ⟨r.1 / 2, by omega⟩ col).2
    else
      X r col)

private theorem eval_applyPairLayerBlockWithM {Q : Type → Type*} {R : Type} [CommRing R]
    {oracle : {ι : Type} → Q ι → ι}
    {addOp mulOp : R → R → FreeM Q R}
    (hadd : ∀ x y, (addOp x y).eval oracle = x + y)
    (hmul : ∀ x y, (mulOp x y).eval oracle = x * y)
    {n s : ℕ} (sw : Fin (n / 2) → R × R) (X : Matrix (Fin n) (Fin s) R) :
    (applyPairLayerBlockWithM addOp mulOp sw X).eval oracle = pairLayer n sw * X := by
  ext r col
  simp only [applyPairLayerBlockWithM, eval_bind, eval_seqFinM, eval_pure, Matrix.of_apply,
    Matrix.mul_apply]
  by_cases hr : r.1 < 2 * (n / 2)
  · simp only [dite_eq_left hr]
    set i := r.1 / 2
    have hi : i < n / 2 := by omega
    have hpair := eval_applyShear2PairWithM hadd hmul (sw ⟨i, hi⟩).1 (sw ⟨i, hi⟩).2
      (X ⟨2 * i, by omega⟩ col) (X ⟨2 * i + 1, by omega⟩ col)
    have hne : (⟨2 * i, by omega⟩ : Fin n) ≠ ⟨2 * i + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    symm
    rw [Finset.sum_eq_add ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ hne]
    · simp only [pairLayer, Matrix.of_apply, dite_eq_left hr]
      have h0lt : 2 * i < 2 * (n / 2) := by omega
      have h1lt : 2 * i + 1 < 2 * (n / 2) := by omega
      have h0div : r.1 / 2 = (2 * i) / 2 := by omega
      have h1div : r.1 / 2 = (2 * i + 1) / 2 := by omega
      have h0mod : (⟨(2 * i) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 :=
        Fin.ext (by dsimp; omega)
      have h1mod : (⟨(2 * i + 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 :=
        Fin.ext (by dsimp; omega)
      simp only [dite_eq_left h0lt, dite_eq_left h1lt, ite_eq_left h0div, ite_eq_left h1div,
        h0mod, h1mod]
      by_cases hev : r.1 % 2 = 0
      · have hrmod : (⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hev
        rw [hrmod, ite_eq_left hev]
        exact hpair.1.symm
      · have hrmod : (⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
        rw [hrmod, ite_eq_right hev]
        exact hpair.2.symm
    · intro k _ ⟨hk0, hk1⟩
      have hz : pairLayer n sw r k = 0 := by
        simp only [pairLayer, Matrix.of_apply, dite_eq_left hr]
        by_cases hk : k.1 < 2 * (n / 2)
        · simp only [dite_eq_left hk]
          have hdiv_ne : r.1 / 2 ≠ k.1 / 2 := by
            intro hdiv
            have : k.1 = 2 * i ∨ k.1 = 2 * i + 1 := by omega
            rcases this with h | h
            · exact hk0 (Fin.ext h)
            · exact hk1 (Fin.ext h)
          simp [hdiv_ne]
        · simp [hk]
      rw [hz, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [dite_eq_right hr]
    symm
    rw [Finset.sum_eq_single r]
    · simp [pairLayer, hr]
    · intro k _ hkr
      simp [pairLayer, hr, hkr.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim

private theorem cost_applyPairLayerBlockWithM {Q : Type → Type*} {R : Type}
    {oracle : {ι : Type} → Q ι → ι} {weight : {ι : Type} → Q ι → ℕ}
    {addOp mulOp : R → R → FreeM Q R}
    (hadd : ∀ x y, (addOp x y).cost oracle weight = 1)
    (hmul : ∀ x y, (mulOp x y).cost oracle weight = 1)
    {n s : ℕ} (sw : Fin (n / 2) → R × R) (X : Matrix (Fin n) (Fin s) R) :
    (applyPairLayerBlockWithM addOp mulOp sw X).cost oracle weight = 6 * (n / 2) * s := by
  simp only [applyPairLayerBlockWithM, cost_bind, cost_seqFinM, cost_pure, add_zero]
  have h1 : ∀ (i : Fin (n / 2)) (col : Fin s),
      (applyShear2PairWithM addOp mulOp (sw i).1 (sw i).2 (X ⟨2 * i.1, by omega⟩ col)
        (X ⟨2 * i.1 + 1, by omega⟩ col)).cost oracle weight = 6 :=
    fun i col => cost_applyShear2PairWithM hadd hmul _ _ _ _
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Apply `benesMat n θ` to an `n × s` block `X` inside any `FreeM Q`. -/
def applyBenesBlockWithM {Q : Type → Type*} {R : Type}
    (addOp mulOp : R → R → FreeM Q R) (n : ℕ) {s : ℕ}
    (θ : Fin (benesParamCount n) → R) (X : Matrix (Fin n) (Fin s) R) :
    FreeM Q (Matrix (Fin n) (Fin s) R) :=
  if h1 : n < 2 then pure X
  else if h2 : n = 2 then do
    let θ₂ : Fin 2 → R := fun i => θ (Fin.cast (by rw [h2, benesParamCount_two]) i)
    let pairs ← seqFinM fun col : Fin s =>
      applyShear2PairWithM addOp mulOp (θ₂ 0) (θ₂ 1)
        (X (Fin.cast h2.symm 0) col) (X (Fin.cast h2.symm 1) col)
    pure (Matrix.of fun r col =>
      if (Fin.cast h2 r) = 0 then (pairs col).1 else (pairs col).2)
  else do
    have hn : 3 ≤ n := by omega
    let Y₁ ← applyPairLayerBlockWithM addOp mulOp (sliceInSw hn θ) X
    let Xtop : Matrix (Fin (n / 2)) (Fin s) R :=
      Matrix.of fun i col => Y₁ ((benesSplitEquiv n).symm (Sum.inl i)) col
    let Xbot : Matrix (Fin (n - n / 2)) (Fin s) R :=
      Matrix.of fun j col => Y₁ ((benesSplitEquiv n).symm (Sum.inr j)) col
    let Ztop ← applyBenesBlockWithM addOp mulOp (n / 2) (sliceTop hn θ) Xtop
    let Zbot ← applyBenesBlockWithM addOp mulOp (n - n / 2) (sliceBot hn θ) Xbot
    let Y₂ : Matrix (Fin n) (Fin s) R :=
      Matrix.of fun r col =>
        match benesSplitEquiv n r with
        | Sum.inl i => Ztop i col
        | Sum.inr j => Zbot j col
    applyPairLayerBlockWithM addOp mulOp (sliceOutSw hn θ) Y₂
termination_by n
decreasing_by
  all_goals omega

private theorem eval_applyBenesBlockWithM {Q : Type → Type*} {R : Type} [CommRing R]
    {oracle : {ι : Type} → Q ι → ι}
    {addOp mulOp : R → R → FreeM Q R}
    (hadd : ∀ x y, (addOp x y).eval oracle = x + y)
    (hmul : ∀ x y, (mulOp x y).eval oracle = x * y)
    (n : ℕ) {s : ℕ} (θ : Fin (benesParamCount n) → R) (X : Matrix (Fin n) (Fin s) R) :
    (applyBenesBlockWithM addOp mulOp n θ X).eval oracle = benesMat n θ * X := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n < 2
    · rw [applyBenesBlockWithM, benesMat, dite_eq_left h1, dite_eq_left h1, eval_pure,
        Matrix.one_mul]
    · by_cases h2 : n = 2
      · subst h2
        rw [applyBenesBlockWithM, benesMat]
        simp only [show ¬ (2 < 2) from by omega, ↓reduceDIte, eval_bind, eval_seqFinM, eval_pure]
        ext r col
        have hp := eval_applyShear2PairWithM hadd hmul (θ (Fin.cast benesParamCount_two.symm 0))
          (θ (Fin.cast benesParamCount_two.symm 1)) (X 0 col) (X 1 col)
        fin_cases r
        · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hp.1
        · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hp.2
      · have hn : 3 ≤ n := by omega
        rw [applyBenesBlockWithM, benesMat_ge3 hn]
        simp only [dite_eq_right h1, dite_eq_right h2, eval_bind,
          eval_applyPairLayerBlockWithM hadd hmul, ih (n / 2) (by omega), ih (n - n / 2) (by omega)]
        simp only [Matrix.mul_assoc]
        congr 1
        set Y₁ := pairLayer n (sliceInSw hn θ) * X
        ext r col
        simp only [Matrix.of_apply, Matrix.mul_apply, splitLayer, Matrix.submatrix_apply]
        rw [← Equiv.sum_comp (benesSplitEquiv n).symm]
        rw [Fintype.sum_sum_type]
        cases hr : benesSplitEquiv n r with
        | inl i =>
            simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
              zero_mul, Finset.sum_const_zero, add_zero, Equiv.apply_symm_apply]
        | inr j =>
            simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              zero_mul, Finset.sum_const_zero, zero_add, Equiv.apply_symm_apply]

private theorem cost_applyBenesBlockWithM_le {Q : Type → Type*} {R : Type}
    {oracle : {ι : Type} → Q ι → ι} {weight : {ι : Type} → Q ι → ℕ}
    {addOp mulOp : R → R → FreeM Q R}
    (hadd : ∀ x y, (addOp x y).cost oracle weight = 1)
    (hmul : ∀ x y, (mulOp x y).cost oracle weight = 1)
    (n : ℕ) {s : ℕ} (θ : Fin (benesParamCount n) → R) (X : Matrix (Fin n) (Fin s) R) :
    (applyBenesBlockWithM addOp mulOp n θ X).cost oracle weight ≤ 6 * n * s * Nat.clog 2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n < 2
    · rw [applyBenesBlockWithM, dite_eq_left h1]
      simp [cost_pure]
    · by_cases h2 : n = 2
      · subst h2
        rw [applyBenesBlockWithM]
        simp only [show ¬ (2 < 2) from by omega, ↓reduceDIte, cost_bind, cost_seqFinM,
          cost_pure, add_zero, Fin.cast_refl, id_eq]
        have hq : ∀ col : Fin s,
            (applyShear2PairWithM addOp mulOp (θ (Fin.cast benesParamCount_two.symm 0))
              (θ (Fin.cast benesParamCount_two.symm 1)) (X 0 col) (X 1 col)).cost oracle weight =
              6 :=
          fun col => cost_applyShear2PairWithM hadd hmul _ _ _ _
        simp only [hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hc : Nat.clog 2 2 = 1 := by decide
        rw [hc]
        omega
      · have hn : 3 ≤ n := by omega
        rw [applyBenesBlockWithM]
        simp only [dite_eq_right h1, dite_eq_right h2, cost_bind]
        have c1 := cost_applyPairLayerBlockWithM hadd hmul (sliceInSw hn θ) X
        have c4 := cost_applyPairLayerBlockWithM hadd hmul (sliceOutSw hn θ)
          (Matrix.of fun r col =>
            match benesSplitEquiv n r with
            | Sum.inl i => ((applyBenesBlockWithM addOp mulOp (n / 2) (sliceTop hn θ)
                (Matrix.of fun i' col' => ((applyPairLayerBlockWithM addOp mulOp
                  (sliceInSw hn θ) X).eval oracle)
                  ((benesSplitEquiv n).symm (Sum.inl i')) col')).eval oracle) i col
            | Sum.inr j => ((applyBenesBlockWithM addOp mulOp (n - n / 2) (sliceBot hn θ)
                (Matrix.of fun j' col' => ((applyPairLayerBlockWithM addOp mulOp
                  (sliceInSw hn θ) X).eval oracle)
                  ((benesSplitEquiv n).symm (Sum.inr j')) col')).eval oracle) j col)
        have c2 := ih (n / 2) (by omega) (sliceTop hn θ)
          (Matrix.of fun i col => ((applyPairLayerBlockWithM addOp mulOp
            (sliceInSw hn θ) X).eval oracle) ((benesSplitEquiv n).symm (Sum.inl i)) col)
        have c3 := ih (n - n / 2) (by omega) (sliceBot hn θ)
          (Matrix.of fun j col => ((applyPairLayerBlockWithM addOp mulOp
            (sliceInSw hn θ) X).eval oracle) ((benesSplitEquiv n).symm (Sum.inr j)) col)
        have hcl1 := clog_half_le hn
        have hcl2 := clog_half_add_one_le hn
        have hsum_mid : 6 * (n / 2) * s * Nat.clog 2 (n / 2) +
            6 * (n - n / 2) * s * Nat.clog 2 (n - n / 2) ≤
            6 * n * s * (Nat.clog 2 n - 1) := by
          have hA : 6 * (n / 2) * s * Nat.clog 2 (n / 2) ≤
              6 * (n / 2) * s * (Nat.clog 2 n - 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have hB : 6 * (n - n / 2) * s * Nat.clog 2 (n - n / 2) ≤
              6 * (n - n / 2) * s * (Nat.clog 2 n - 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have hadd' : 6 * (n / 2) * s * (Nat.clog 2 n - 1) +
              6 * (n - n / 2) * s * (Nat.clog 2 n - 1) =
              6 * ((n / 2) + (n - n / 2)) * s * (Nat.clog 2 n - 1) := by ring
          have hn_eq : n / 2 + (n - n / 2) = n := by omega
          rw [hn_eq] at hadd'
          omega
        have hpair : 6 * (n / 2) * s + 6 * (n / 2) * s ≤ 6 * n * s := by
          have : 2 * (n / 2) ≤ n := by omega
          calc 6 * (n / 2) * s + 6 * (n / 2) * s = 6 * (2 * (n / 2)) * s := by ring
            _ ≤ 6 * n * s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 6 this)
        have htot : 6 * n * s + 6 * n * s * (Nat.clog 2 n - 1) = 6 * n * s * Nat.clog 2 n := by
          have hc1 : 1 ≤ Nat.clog 2 n := by omega
          calc 6 * n * s + 6 * n * s * (Nat.clog 2 n - 1)
              = 6 * n * s * (1 + (Nat.clog 2 n - 1)) := by ring
            _ = 6 * n * s * Nat.clog 2 n := by congr 1; omega
        omega

/-- Apply `benesMat n θ` to an `n × s` block `X` inside `FreeM (FieldOpQuery F)`. -/
def applyBenesBlockM {F : Type} (n : ℕ) {s : ℕ}
    (θ : Fin (benesParamCount n) → F) (X : Matrix (Fin n) (Fin s) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin n) (Fin s) F) :=
  applyBenesBlockWithM addM mulM n θ X

/-- `applyBenesBlockM` evaluates to `benesMat n θ * X`. -/
theorem eval_applyBenesBlockM {F : Type} [Field F] [DecidableEq F] (n : ℕ) {s : ℕ}
    (θ : Fin (benesParamCount n) → F) (X : Matrix (Fin n) (Fin s) F) :
    (applyBenesBlockM n θ X).eval fieldOpOracle = benesMat n θ * X :=
  eval_applyBenesBlockWithM eval_addM eval_mulM n θ X

/-- `applyBenesBlockM` costs at most `6 * n * s * Nat.clog 2 n` field operations. -/
theorem countQueries_applyBenesBlockM_le {F : Type} [Field F] [DecidableEq F] (n : ℕ) {s : ℕ}
    (θ : Fin (benesParamCount n) → F) (X : Matrix (Fin n) (Fin s) F) :
    (applyBenesBlockM n θ X).countQueries fieldOpOracle ≤ 6 * n * s * Nat.clog 2 n :=
  cost_applyBenesBlockWithM_le (fun x y => countQueries_addM x y)
    (fun x y => countQueries_mulM x y) n θ X

/-- Apply `benesMat n θ` to an `n × s` block over `GR(p^2, d)` inside `GaloisRingBBQuery p f n`. -/
def applyBenesGRBlockM {p : ℕ} {f : Polynomial ℤ} (n : ℕ) {s : ℕ}
    (θ : Fin (benesParamCount n) → GaloisRing p 2 f)
    (X : Matrix (Fin n) (Fin s) (GaloisRing p 2 f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin n) (Fin s) (GaloisRing p 2 f)) :=
  applyBenesBlockWithM
    (fun a b => FreeM.lift (.op (.ringAdd a b)))
    (fun a b => FreeM.lift (.op (.ringMul a b))) n θ X

/-- `applyBenesGRBlockM` evaluates to `benesMat n θ * X` over `GR(p^2, d)`. -/
theorem eval_applyBenesGRBlockM {p : ℕ} [Fact p.Prime] {f : Polynomial ℤ}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (θ : Fin (benesParamCount n) → GaloisRing p 2 f)
    (X : Matrix (Fin n) (Fin s) (GaloisRing p 2 f)) :
    (applyBenesGRBlockM n θ X).eval (galoisRingBBOracle hf hirr A) = benesMat n θ * X :=
  eval_applyBenesBlockWithM
    (fun _ _ => by simp)
    (fun _ _ => by simp) n θ X

/-- `applyBenesGRBlockM` costs at most `6 * n * s * Nat.clog 2 n` working-ring operations. -/
theorem cost_applyBenesGRBlockM_le {p : ℕ} [Fact p.Prime] {f : Polynomial ℤ}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L_ring : ℕ)
    (θ : Fin (benesParamCount n) → GaloisRing p 2 f)
    (X : Matrix (Fin n) (Fin s) (GaloisRing p 2 f)) :
    (applyBenesGRBlockM n θ X).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L_ring) ≤
      6 * n * s * Nat.clog 2 n :=
  cost_applyBenesBlockWithM_le
    (fun _ _ => by simp)
    (fun _ _ => by simp) n θ X

/-! ### Multivariate polynomial total degree bound -/

/-- Entrywise total degree of `benesMat n MvPolynomial.X` is at most `6 * Nat.clog 2 n`. -/
theorem totalDegree_benesMat_le {F : Type} [CommRing F] (n : ℕ) (r c : Fin n) :
    (benesMat n (MvPolynomial.X : Fin (benesParamCount n) →
        MvPolynomial (Fin (benesParamCount n)) F) r c).totalDegree ≤
      6 * Nat.clog 2 n := by
  rcases subsingleton_or_nontrivial F with hsub | hnt
  · have hz : benesMat n (MvPolynomial.X : Fin (benesParamCount n) →
        MvPolynomial (Fin (benesParamCount n)) F) r c = 0 := Subsingleton.elim _ _
    rw [hz, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  suffices hgen : ∀ (m : ℕ) {σ : Type} (θ : Fin (benesParamCount m) → MvPolynomial σ F),
      (∀ k, (θ k).totalDegree ≤ 1) →
      ∀ r c : Fin m, (benesMat m θ r c).totalDegree ≤ 6 * Nat.clog 2 m by
    exact hgen n MvPolynomial.X (fun k => by simp [MvPolynomial.totalDegree_X]) r c
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro σ θ hθ r c
    have hshear : ∀ (a b : MvPolynomial σ F), a.totalDegree ≤ 1 → b.totalDegree ≤ 1 →
        ∀ i j : Fin 2, (shear2 a b i j).totalDegree ≤ 3 := by
      intro a b ha hb i j
      fin_cases i <;> fin_cases j <;> simp only [shear2, Matrix.of_apply]
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · simp
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · have h2 : (2 : MvPolynomial σ F) * a = MvPolynomial.C (2 : F) * a := by
            simp [map_ofNat]
          rw [h2]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by simp; omega)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (by omega)) hb)
      · exact hb.trans (by omega)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · simp
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hpair_deg : ∀ (k : ℕ) (sw : Fin (k / 2) → MvPolynomial σ F × MvPolynomial σ F),
        (∀ i, (sw i).1.totalDegree ≤ 1 ∧ (sw i).2.totalDegree ≤ 1) →
        ∀ u v : Fin k, (pairLayer k sw u v).totalDegree ≤ 3 := by
      intro k sw hsw u v
      simp only [pairLayer, Matrix.of_apply]
      split_ifs
      · exact hshear _ _ (hsw _).1 (hsw _).2 _ _
      · simp
      · simp
      · simp
      · simp
    have hmul_deg : ∀ {k : ℕ} (A B : Matrix (Fin k) (Fin k) (MvPolynomial σ F)) (d₁ d₂ : ℕ),
        (∀ u v, (A u v).totalDegree ≤ d₁) → (∀ u v, (B u v).totalDegree ≤ d₂) →
        ∀ u v, ((A * B) u v).totalDegree ≤ d₁ + d₂ := by
      intro k A B d₁ d₂ hA hB u v
      rw [Matrix.mul_apply]
      refine MvPolynomial.totalDegree_finsetSum_le fun w _ => ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hA u w) (hB w v))
    by_cases h1 : m < 2
    · rw [benesMat, dite_eq_left h1]
      simp [Matrix.one_apply]; split_ifs <;> simp
    · by_cases h2 : m = 2
      · subst h2
        rw [benesMat]
        simp only [show ¬ (2 < 2) from by omega, ↓reduceDIte, Matrix.submatrix_apply, Fin.cast_refl]
        have hc : Nat.clog 2 2 = 1 := by decide
        rw [hc]
        exact (hshear _ _ (hθ _) (hθ _) r c).trans (by omega)
      · have hm : 3 ≤ m := by omega
        rw [benesMat_ge3 hm]
        have hsplit : ∀ u v : Fin m,
            (splitLayer m (benesMat (m / 2) (sliceTop hm θ))
              (benesMat (m - m / 2) (sliceBot hm θ)) u v).totalDegree ≤
              6 * (Nat.clog 2 m - 1) := by
          intro u v
          simp only [splitLayer, Matrix.submatrix_apply]
          cases benesSplitEquiv m u with
          | inl i =>
              cases benesSplitEquiv m v with
              | inl j =>
                  simp only [Matrix.fromBlocks_apply₁₁]
                  exact (ih (m / 2) (by omega) (sliceTop hm θ) (fun _ => hθ _) i j).trans
                    (Nat.mul_le_mul_left 6 (by have := clog_half_le hm; omega))
              | inr j => simp
          | inr i =>
              cases benesSplitEquiv m v with
              | inl j => simp
              | inr j =>
                  simp only [Matrix.fromBlocks_apply₂₂]
                  exact (ih (m - m / 2) (by omega) (sliceBot hm θ) (fun _ => hθ _) i j).trans
                    (Nat.mul_le_mul_left 6 (by have := clog_half_add_one_le hm; omega))
        have hstep1 := hmul_deg _ _ 3 (6 * (Nat.clog 2 m - 1))
          (hpair_deg m (sliceOutSw hm θ) (fun _ => ⟨hθ _, hθ _⟩)) hsplit
        have hstep2 := hmul_deg _ _ (3 + 6 * (Nat.clog 2 m - 1)) 3 hstep1
          (hpair_deg m (sliceInSw hm θ) (fun _ => ⟨hθ _, hθ _⟩)) r c
        have hcl : 1 ≤ Nat.clog 2 m := by
          have := clog_half_add_one_le hm; omega
        omega

end Papers.arxiv_2607_05800
