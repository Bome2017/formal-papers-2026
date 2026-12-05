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

public import Papers.arxiv_2607_05800.PolyMatMulOdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Matrix-Polynomial Multiplication in Characteristic 2 (Schönhage Radix-3)

This module formalizes Schönhage's radix-3 cyclotomic matrix-polynomial multiplication in
`FreeM (FieldOpQuery F)` over any field `F` of characteristic `2` (`(2 : F) = 0`), parameterized by
`HasMatMulBound F ω c` (`ω ≥ 2`, `c ≥ 1`):

- `cyc3Term`, `cyc3Conv`: exact product in `M_s(F)[Y] / (Y^{2 * 3^b} + Y^{3^b} + 1)`.
- `mulY3Shift`, `mulY3ShiftM`: zero-multiplication monomial shift `A(Y) ↦ Y^t A(Y)` in at most
  `2 * 3^b * s^2` field additions.
- `dft3`, `fft3M`: radix-3 Cooley–Tukey FFT over `M_s(F)[Y] / (Y^{2 * 3^d} + Y^{3^d} + 1)` with
  exact orthogonality, convolution, and inversion theorems (zero scaling since `3^k = 1` in char 2).
- `cyc3ConvFastM`: recursive Schönhage radix-3 matrix-polynomial multiplication in
  `O(3^b * (b + 1)^3 * c * s^ω)` field operations.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix BigOperators

/-! ### Characteristic-2 cyclotomic shift algebra modulo `Y^{2L} + Y^L + 1` -/

private theorem char2_add_self {F : Type} [Field F] (h2 : (2 : F) = 0) {s : ℕ}
    (X : Matrix (Fin s) (Fin s) F) : X + X = 0 := by
  ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]
  rw [show X i j + X i j = (2 : F) * X i j by ring, h2, zero_mul]

private theorem char2_eq_of_add_eq_zero {F : Type} [Field F] (h2 : (2 : F) = 0) {s : ℕ}
    (X Y : Matrix (Fin s) (Fin s) F) (h : X + Y = 0) : X = Y := by
  have h1 : X = X + (Y + Y) := by rw [char2_add_self h2 Y, add_zero]
  rwa [← add_assoc, h, zero_add] at h1

/-- Monomial reduction of `X * Y^e` modulo `Y^{2L} + Y^L + 1` (in characteristic `2`) evaluated
at degree `k < 2 * L`. -/
@[expose] def cyc3Term {R : Type*} [Ring R] {L : ℕ} (e : ℕ) (k : Fin (2 * L)) (X : R) : R :=
  (if e % (3 * L) = k.1 then X else 0) +
  (if k.1 < L then if e % (3 * L) = k.1 + 2 * L then X else 0
   else if e % (3 * L) = k.1 + L then X else 0)

/-- `cyc3Term` vanishes on `0`. -/
theorem cyc3Term_zero_val {R : Type*} [Ring R] {L : ℕ} (e : ℕ) (k : Fin (2 * L)) :
    cyc3Term e k (0 : R) = 0 := by simp [cyc3Term]

/-- For `e < L` and `k < L`, `cyc3Term e k X` reduces to `if e = k then X else 0`. -/
theorem cyc3Term_of_lt {R : Type*} [Ring R] {L : ℕ} {e : ℕ} (he : e < L) {k : Fin (2 * L)}
    (hk : k.1 < L) (X : R) : cyc3Term e k X = if e = k.1 then X else 0 := by
  simp only [cyc3Term, Nat.mod_eq_of_lt (show e < 3 * L by omega), ite_eq_left hk,
    ite_eq_right (show e ≠ k.1 + 2 * L by omega), add_zero]

private theorem cyc3Term_add_val {R : Type*} [Ring R] {L : ℕ} (e : ℕ) (k : Fin (2 * L))
    (X Y : R) : cyc3Term e k (X + Y) = cyc3Term e k X + cyc3Term e k Y := by
  simp only [cyc3Term]; split_ifs <;> abel

private theorem cyc3Term_sum_val {R : Type*} [Ring R] {ι : Type*} {L : ℕ}
    (S : Finset ι) (e : ℕ) (k : Fin (2 * L)) (f : ι → R) :
    cyc3Term e k (∑ i ∈ S, f i) = ∑ i ∈ S, cyc3Term e k (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cyc3Term_zero_val]
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cyc3Term_add_val, ih]

private theorem cyc3Term_mul_left {R : Type*} [Ring R] {L : ℕ} (e : ℕ) (k : Fin (2 * L))
    (A B : R) : cyc3Term e k (A * B) = A * cyc3Term e k B := by
  simp only [cyc3Term, mul_add]; congr 1 <;> split_ifs <;> simp

private theorem cyc3Term_mul_right {R : Type*} [Ring R] {L : ℕ} (e : ℕ) (k : Fin (2 * L))
    (A B : R) : cyc3Term e k (A * B) = cyc3Term e k A * B := by
  simp only [cyc3Term, add_mul]; congr 1 <;> split_ifs <;> simp

private theorem cyc3Term_mod {R : Type*} [Ring R] {L : ℕ} (e : ℕ) (k : Fin (2 * L)) (X : R) :
    cyc3Term (e % (3 * L)) k X = cyc3Term e k X := by simp [cyc3Term]

private theorem add_mul_mod_zero {a b c m : ℕ} (hb : b % m = 0) : (a + b * c) % m = a % m := by
  rw [Nat.add_mod, Nat.mul_mod, hb, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]

private theorem cyc3Term_tri_zero {F : Type} [Field F] (h2 : (2 : F) = 0) {L s : ℕ}
    (e : ℕ) (k : Fin (2 * L)) (X : Matrix (Fin s) (Fin s) F) :
    cyc3Term e k X + cyc3Term (e + L) k X + cyc3Term (e + 2 * L) k X = 0 := by
  have hL : 0 < L := by cases L with | zero => exact Fin.elim0 k | succ n => exact Nat.succ_pos n
  set u := e % (3 * L)
  have hu : u < 3 * L := Nat.mod_lt _ (by omega)
  have hm0 : e % (3 * L) = u := rfl
  have hm1 : (e + L) % (3 * L) = if u < 2 * L then u + L else u - 2 * L := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : L < 3 * L)]
    by_cases h : u < 2 * L
    · rw [ite_eq_left h, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right h, show u + L = (u - 2 * L) + 3 * L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hm2 : (e + 2 * L) % (3 * L) = if u < L then u + 2 * L else u - L := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 * L < 3 * L)]
    by_cases h : u < L
    · rw [ite_eq_left h, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right h, show u + 2 * L = (u - L) + 3 * L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [cyc3Term, hm0, hm1, hm2]
  have hk := k.2
  have hXX : X + X = 0 := char2_add_self h2 X
  by_cases hkL : k.1 < L <;> by_cases h1 : u < L <;> by_cases h2' : u < 2 * L <;>
    simp only [hkL, h1, h2', ↓reduceIte] <;> split_ifs <;> first | omega | simp [hXX]

private theorem cyc3Term_comp {F : Type} [Field F] (h2 : (2 : F) = 0) {L s : ℕ}
    (e₁ e₂ : ℕ) (k : Fin (2 * L)) (X : Matrix (Fin s) (Fin s) F) :
    (∑ w : Fin (2 * L), cyc3Term (w.1 + e₂) k (cyc3Term e₁ w X)) =
      cyc3Term (e₁ + e₂) k X := by
  have hL : 0 < L := by cases L with | zero => exact Fin.elim0 k | succ n => exact Nat.succ_pos n
  set u := e₁ % (3 * L)
  have hu : u < 3 * L := Nat.mod_lt _ (by omega)
  have heq_mod : (u + e₂) % (3 * L) = (e₁ + e₂) % (3 * L) := by simp [u, Nat.add_mod]
  by_cases hlt : u < 2 * L
  · rw [Finset.sum_eq_single ⟨u, hlt⟩]
    · have ht : cyc3Term e₁ ⟨u, hlt⟩ X = X := by
        simp only [cyc3Term, show e₁ % (3 * L) = u from rfl, ite_true]
        split_ifs <;> first | omega | simp
      rw [ht, ← cyc3Term_mod, heq_mod, cyc3Term_mod]
    · intro w _ hw
      have hne : u ≠ w.1 := fun h => hw (Fin.ext h.symm)
      have ht : cyc3Term e₁ w X = 0 := by
        simp only [cyc3Term, show e₁ % (3 * L) = u from rfl, ite_eq_right hne, zero_add]
        split_ifs <;> first | omega | rfl
      rw [ht, cyc3Term_zero_val]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · let w₁ : Fin (2 * L) := ⟨u - 2 * L, by omega⟩; let w₂ : Fin (2 * L) := ⟨u - L, by omega⟩
    have hw_ne : w₁ ≠ w₂ := fun h => by have := congrArg Fin.val h; dsimp [w₁, w₂] at this; omega
    have hsub : (∑ w : Fin (2 * L), cyc3Term (w.1 + e₂) k (cyc3Term e₁ w X)) =
        cyc3Term (w₁.1 + e₂) k (cyc3Term e₁ w₁ X) + cyc3Term (w₂.1 + e₂) k (cyc3Term e₁ w₂ X) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({w₁, w₂} : Finset (Fin (2 * L))))]
      · exact Finset.sum_pair hw_ne
      · intro w _ hwn
        have hw1 : w.1 ≠ u - 2 * L := fun h => hwn (by simp [show w = w₁ from Fin.ext h])
        have hw2 : w.1 ≠ u - L := fun h => hwn (by simp [show w = w₂ from Fin.ext h])
        have ht : cyc3Term e₁ w X = 0 := by
          simp only [cyc3Term, show e₁ % (3 * L) = u from rfl,
            ite_eq_right (show u ≠ w.1 by have := w.2; omega), zero_add]
          split_ifs <;> first | omega | rfl
        rw [ht, cyc3Term_zero_val]
    have htw₁ : cyc3Term e₁ w₁ X = X := by
      simp only [cyc3Term, show e₁ % (3 * L) = u from rfl, w₁]; split_ifs <;> first | omega | simp
    have htw₂ : cyc3Term e₁ w₂ X = X := by
      simp only [cyc3Term, show e₁ % (3 * L) = u from rfl, w₂]; split_ifs <;> first | omega | simp
    rw [hsub, htw₁, htw₂]
    apply char2_eq_of_add_eq_zero h2
    have htri := cyc3Term_tri_zero h2 (u - 2 * L + e₂) k X
    rw [show u - 2 * L + e₂ + L = u - L + e₂ by omega,
      show u - 2 * L + e₂ + 2 * L = u + e₂ by omega,
      ← cyc3Term_mod (u + e₂), heq_mod, cyc3Term_mod] at htri
    simpa only [w₁, w₂] using htri

/-- Exact product in `M_s(F)[Y] / (Y^{2 * 3^b} + Y^{3^b} + 1)` (characteristic `2`). -/
@[expose] def cyc3Conv {R : Type*} [Ring R] (b : ℕ) (A B : Fin (2 * 3 ^ b) → R) :
    Fin (2 * 3 ^ b) → R :=
  fun k => ∑ i : Fin (2 * 3 ^ b), ∑ j : Fin (2 * 3 ^ b),
    cyc3Term (L := 3 ^ b) (i.1 + j.1) k (A i * B j)

/-- Coefficient formula for `cyc3Conv`. -/
theorem cyc3Conv_apply {R : Type*} [Ring R] (b : ℕ) (A B : Fin (2 * 3 ^ b) → R)
    (k : Fin (2 * 3 ^ b)) :
    cyc3Conv b A B k = ∑ i : Fin (2 * 3 ^ b), ∑ j : Fin (2 * 3 ^ b),
      cyc3Term (L := 3 ^ b) (i.1 + j.1) k (A i * B j) :=
  rfl

/-- Zero-pad `Fin (2 * 3^b) → R` to `Fin (3 * 3^b) → R`. -/
def cyc3Pad {R : Type*} [Zero R] (b : ℕ) (A : Fin (2 * 3 ^ b) → R) : Fin (3 * 3 ^ b) → R :=
  fun p => if h : p.1 < 2 * 3 ^ b then A ⟨p.1, h⟩ else 0

/-- Reduce `Fin (3 * 3^b) → R` modulo `Y^{2 * 3^b} + Y^{3^b} + 1` in characteristic `2`. -/
def cyc3Red {R : Type*} [Add R] (b : ℕ) (P : Fin (3 * 3 ^ b) → R) : Fin (2 * 3 ^ b) → R :=
  fun k =>
    if hk : k.1 < 3 ^ b then
      P ⟨k.1, by omega⟩ + P ⟨k.1 + 2 * 3 ^ b, by omega⟩
    else
      P ⟨k.1, by have := k.2; omega⟩ + P ⟨k.1 + 3 ^ b, by have := k.2; omega⟩

/-- Monomial shift `A(Y) ↦ Y^t * A(Y)` modulo `Y^{2 * 3^b} + Y^{3^b} + 1`. -/
def mulY3Shift {R : Type*} [Ring R] (b t : ℕ) (A : Fin (2 * 3 ^ b) → R) :
    Fin (2 * 3 ^ b) → R :=
  cyc3Red b fun p =>
    cyc3Pad b A ⟨(p.1 + (3 * 3 ^ b - t % (3 * 3 ^ b))) % (3 * 3 ^ b),
      Nat.mod_lt _ (by positivity)⟩

/-- Sum characterization of `mulY3Shift`. -/
theorem mulY3Shift_eq_sum {R : Type*} [Ring R] (b t : ℕ) (A : Fin (2 * 3 ^ b) → R)
    (k : Fin (2 * 3 ^ b)) :
    mulY3Shift b t A k = ∑ i : Fin (2 * 3 ^ b), cyc3Term (L := 3 ^ b) (i.1 + t) k (A i) := by
  have hL : 0 < 3 ^ b := pow_pos (by norm_num) b
  have hmod_iff : ∀ (q : ℕ), q < 3 * 3 ^ b → ∀ (x : ℕ), x < 3 * 3 ^ b →
      ((x + t) % (3 * 3 ^ b) = q ↔ x = (q + (3 * 3 ^ b - t % (3 * 3 ^ b))) % (3 * 3 ^ b)) := by
    intro q hq x hx
    have ht : t % (3 * 3 ^ b) < 3 * 3 ^ b := Nat.mod_lt _ (by omega)
    constructor
    · intro h
      have h1 : (x + t % (3 * 3 ^ b)) % (3 * 3 ^ b) = q := by simpa [Nat.add_mod_mod] using h
      have h2 : (x + t % (3 * 3 ^ b) + (3 * 3 ^ b - t % (3 * 3 ^ b))) % (3 * 3 ^ b) =
          (q + (3 * 3 ^ b - t % (3 * 3 ^ b))) % (3 * 3 ^ b) := by
        rw [← Nat.mod_add_mod, h1]
      have h3 : x + t % (3 * 3 ^ b) + (3 * 3 ^ b - t % (3 * 3 ^ b)) = x + 3 * 3 ^ b := by omega
      rwa [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hx] at h2
    · intro h
      subst h
      rw [Nat.mod_add_mod, ← Nat.add_mod_mod,
        show q + (3 * 3 ^ b - t % (3 * 3 ^ b)) + t % (3 * 3 ^ b) = q + 3 * 3 ^ b by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  have hsum_single : ∀ (q : ℕ) (hq : q < 3 * 3 ^ b),
      (∑ i : Fin (2 * 3 ^ b), if (i.1 + t) % (3 * 3 ^ b) = q then A i else 0) =
        cyc3Pad b A ⟨(q + (3 * 3 ^ b - t % (3 * 3 ^ b))) % (3 * 3 ^ b),
          Nat.mod_lt _ (by omega)⟩ := by
    intro q hq
    let u := (q + (3 * 3 ^ b - t % (3 * 3 ^ b))) % (3 * 3 ^ b)
    have hu : u < 3 * 3 ^ b := Nat.mod_lt _ (by omega)
    unfold cyc3Pad
    by_cases hlt : u < 2 * 3 ^ b
    · rw [dite_eq_left hlt, Finset.sum_eq_single ⟨u, hlt⟩]
      · have h1 : (u + t) % (3 * 3 ^ b) = q := (hmod_iff q hq u hu).mpr rfl
        simp [h1]; rfl
      · intro i _ hi
        have h1 : (i.1 + t) % (3 * 3 ^ b) ≠ q := fun h =>
          hi (Fin.ext ((hmod_iff q hq i.1 (by have := i.2; omega)).mp h))
        simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hlt]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : (i.1 + t) % (3 * 3 ^ b) ≠ q := fun h => by
        have hi := (hmod_iff q hq i.1 (by have := i.2; omega)).mp h
        have := i.2; omega
      simp [h1]
  simp only [mulY3Shift, cyc3Red, cyc3Term, Finset.sum_add_distrib]
  by_cases hk : k.1 < 3 ^ b
  · simp only [dite_eq_left hk, ite_eq_left hk]
    rw [hsum_single k.1 (by omega), hsum_single (k.1 + 2 * 3 ^ b) (by omega)]
  · simp only [dite_eq_right hk, ite_eq_right hk]
    rw [hsum_single k.1 (by have := k.2; omega), hsum_single (k.1 + 3 ^ b) (by have := k.2; omega)]

theorem mulY3Shift_zero {R : Type*} [Ring R] (b : ℕ) (A : Fin (2 * 3 ^ b) → R) :
    mulY3Shift b 0 A = A := by
  funext k
  rw [mulY3Shift_eq_sum, Finset.sum_eq_single k]
  · simp only [add_zero, cyc3Term, Nat.mod_eq_of_lt (by have := k.2; omega : k.1 < 3 * 3 ^ b),
      ite_true]
    split_ifs <;> first | omega | simp
  · intro i _ hi
    have h1 : i.1 % (3 * 3 ^ b) = i.1 := Nat.mod_eq_of_lt (by have := i.2; omega)
    have hne : i.1 ≠ k.1 := fun h => hi (Fin.ext h)
    simp only [add_zero, cyc3Term, h1, ite_eq_right hne, zero_add]
    have hi2 := i.2
    split_ifs <;> first | omega | rfl
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem mulY3Shift_comp {F : Type} [Field F] (h2 : (2 : F) = 0) {s : ℕ} (b t₁ t₂ : ℕ)
    (A : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    mulY3Shift b t₁ (mulY3Shift b t₂ A) = mulY3Shift b (t₁ + t₂) A := by
  funext k
  simp only [mulY3Shift_eq_sum, cyc3Term_sum_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cyc3Term_comp h2, add_assoc, add_comm t₂ t₁]

theorem mulY3Shift_tri_zero {F : Type} [Field F] (h2 : (2 : F) = 0) {s : ℕ} (b t : ℕ)
    (A : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    mulY3Shift b t A + mulY3Shift b (t + 3 ^ b) A + mulY3Shift b (t + 2 * 3 ^ b) A = 0 := by
  funext k
  simp only [Pi.add_apply, Pi.zero_apply, mulY3Shift_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := cyc3Term_tri_zero h2 (i.1 + t) k (A i)
  have h1 : i.1 + t + 3 ^ b = i.1 + (t + 3 ^ b) := by omega
  have h2' : i.1 + t + 2 * 3 ^ b = i.1 + (t + 2 * 3 ^ b) := by omega
  rwa [h1, h2'] at h

theorem mulY3Shift_mod {R : Type*} [Ring R] (b t : ℕ) (A : Fin (2 * 3 ^ b) → R) :
    mulY3Shift b (t % (3 * 3 ^ b)) A = mulY3Shift b t A := by
  funext k; simp only [mulY3Shift, Nat.mod_mod]

theorem mulY3Shift_add {R : Type*} [Ring R] (b t : ℕ) (A B : Fin (2 * 3 ^ b) → R) :
    mulY3Shift b t (A + B) = mulY3Shift b t A + mulY3Shift b t B := by
  funext k; simp [mulY3Shift_eq_sum, cyc3Term_add_val, Finset.sum_add_distrib]

theorem mulY3Shift_sum {R : Type*} [Ring R] {ι : Type*} (S : Finset ι) (b t : ℕ)
    (f : ι → Fin (2 * 3 ^ b) → R) :
    mulY3Shift b t (∑ i ∈ S, f i) = ∑ i ∈ S, mulY3Shift b t (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => funext k; simp [mulY3Shift_eq_sum, cyc3Term_zero_val]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mulY3Shift_add, ih]

theorem cyc3Conv_add_left {R : Type*} [Ring R] (b : ℕ) (A₁ A₂ B : Fin (2 * 3 ^ b) → R) :
    cyc3Conv b (A₁ + A₂) B = cyc3Conv b A₁ B + cyc3Conv b A₂ B := by
  funext k; simp [cyc3Conv, add_mul, cyc3Term_add_val, Finset.sum_add_distrib]

theorem cyc3Conv_add_right {R : Type*} [Ring R] (b : ℕ) (A B₁ B₂ : Fin (2 * 3 ^ b) → R) :
    cyc3Conv b A (B₁ + B₂) = cyc3Conv b A B₁ + cyc3Conv b A B₂ := by
  funext k; simp [cyc3Conv, mul_add, cyc3Term_add_val, Finset.sum_add_distrib]

theorem cyc3Conv_sum_left {R : Type*} [Ring R] {ι : Type*} (S : Finset ι) (b : ℕ)
    (f : ι → Fin (2 * 3 ^ b) → R) (B : Fin (2 * 3 ^ b) → R) :
    cyc3Conv b (∑ i ∈ S, f i) B = ∑ i ∈ S, cyc3Conv b (f i) B := by
  classical
  induction S using Finset.induction_on with
  | empty => funext k; simp [cyc3Conv, cyc3Term_zero_val]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, cyc3Conv_add_left, ih]

theorem cyc3Conv_sum_right {R : Type*} [Ring R] {ι : Type*} (S : Finset ι) (b : ℕ)
    (A : Fin (2 * 3 ^ b) → R) (f : ι → Fin (2 * 3 ^ b) → R) :
    cyc3Conv b A (∑ i ∈ S, f i) = ∑ i ∈ S, cyc3Conv b A (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => funext k; simp [cyc3Conv, cyc3Term_zero_val]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, cyc3Conv_add_right, ih]

theorem cyc3Conv_mulY3Shift_left {F : Type} [Field F] (h2 : (2 : F) = 0) {s : ℕ} (b t : ℕ)
    (A B : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    cyc3Conv b (mulY3Shift b t A) B = mulY3Shift b t (cyc3Conv b A B) := by
  funext k
  simp only [cyc3Conv, mulY3Shift_eq_sum]
  have h1 : (∑ w : Fin (2 * 3 ^ b), ∑ j : Fin (2 * 3 ^ b),
      cyc3Term (w.1 + j.1) k ((∑ i : Fin (2 * 3 ^ b), cyc3Term (i.1 + t) w (A i)) * B j)) =
      ∑ i : Fin (2 * 3 ^ b), ∑ j : Fin (2 * 3 ^ b), cyc3Term (i.1 + t + j.1) k (A i * B j) := by
    simp only [Finset.sum_mul, cyc3Term_sum_val, ← cyc3Term_mul_right]
    rw [Finset.sum_comm]
    have hsw : ∀ j : Fin (2 * 3 ^ b),
        (∑ w : Fin (2 * 3 ^ b), ∑ i : Fin (2 * 3 ^ b),
          cyc3Term (w.1 + j.1) k (cyc3Term (i.1 + t) w (A i * B j))) =
        ∑ i : Fin (2 * 3 ^ b), cyc3Term (i.1 + t + j.1) k (A i * B j) := fun j => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => cyc3Term_comp h2 (i.1 + t) j.1 k (A i * B j)
    simp only [hsw]
    exact Finset.sum_comm
  have h2' : (∑ w : Fin (2 * 3 ^ b), cyc3Term (w.1 + t) k
      (∑ i : Fin (2 * 3 ^ b), ∑ j : Fin (2 * 3 ^ b), cyc3Term (i.1 + j.1) w (A i * B j))) =
      ∑ i : Fin (2 * 3 ^ b), ∑ j : Fin (2 * 3 ^ b), cyc3Term (i.1 + t + j.1) k (A i * B j) := by
    simp only [cyc3Term_sum_val]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cyc3Term_comp h2, add_assoc, add_comm j.1 t, ← add_assoc]
  rw [h1, h2']

theorem cyc3Conv_mulY3Shift_right {F : Type} [Field F] (h2 : (2 : F) = 0) {s : ℕ} (b t : ℕ)
    (A B : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    cyc3Conv b A (mulY3Shift b t B) = mulY3Shift b t (cyc3Conv b A B) := by
  funext k
  simp only [cyc3Conv, mulY3Shift_eq_sum]
  have h1 : (∑ i : Fin (2 * 3 ^ b), ∑ w : Fin (2 * 3 ^ b),
      cyc3Term (i.1 + w.1) k (A i * ∑ j : Fin (2 * 3 ^ b), cyc3Term (j.1 + t) w (B j))) =
      ∑ i : Fin (2 * 3 ^ b), ∑ j : Fin (2 * 3 ^ b), cyc3Term (j.1 + t + i.1) k (A i * B j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum, cyc3Term_sum_val, ← cyc3Term_mul_left]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : ∀ w : Fin (2 * 3 ^ b),
        cyc3Term (i.1 + w.1) k (cyc3Term (j.1 + t) w (A i * B j)) =
        cyc3Term (w.1 + i.1) k (cyc3Term (j.1 + t) w (A i * B j)) :=
      fun w => by rw [add_comm i.1 w.1]
    simp only [hc]
    exact cyc3Term_comp h2 (j.1 + t) i.1 k (A i * B j)
  have h2' : (∑ w : Fin (2 * 3 ^ b), cyc3Term (w.1 + t) k
      (∑ i : Fin (2 * 3 ^ b), ∑ j : Fin (2 * 3 ^ b), cyc3Term (i.1 + j.1) w (A i * B j))) =
      ∑ i : Fin (2 * 3 ^ b), ∑ j : Fin (2 * 3 ^ b), cyc3Term (j.1 + t + i.1) k (A i * B j) := by
    simp only [cyc3Term_sum_val]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cyc3Term_comp h2]
    have heq : i.1 + j.1 + t = j.1 + t + i.1 := by omega
    rw [heq]
  rw [h1, h2']

/-! ### Monadic helpers and radix-3 Cooley–Tukey FFT -/

/-- Add two cyclotomic matrix-polynomials of length `2 * 3^b` in `2 * 3^b * s^2` field ops. -/
def cyc3AddM {F : Type} {b s : ℕ}
    (A B : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :=
  seqFinM fun k => matAddM (A k) (B k)

theorem eval_cyc3AddM {F : Type} [Field F] [DecidableEq F] {b s : ℕ}
    (A B : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    (cyc3AddM A B).eval fieldOpOracle = A + B := by
  funext k; simp [cyc3AddM, eval_seqFinM, eval_matAddM]

theorem countQueries_cyc3AddM {F : Type} [Field F] [DecidableEq F] {b s : ℕ}
    (A B : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    (cyc3AddM A B).countQueries fieldOpOracle = 2 * 3 ^ b * (s * s) := by
  simp [cyc3AddM, countQueries_seqFinM, countQueries_matAddM]

/-- Reduce `Fin (3 * 3^b) → M_s(F)` modulo `Y^{2 * 3^b} + Y^{3^b} + 1` in `2 * 3^b * s^2` ops. -/
def cyc3RedM {F : Type} {b s : ℕ}
    (P : Fin (3 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :=
  seqFinM fun k =>
    if hk : k.1 < 3 ^ b then
      matAddM (P ⟨k.1, by omega⟩) (P ⟨k.1 + 2 * 3 ^ b, by omega⟩)
    else
      matAddM (P ⟨k.1, by have := k.2; omega⟩) (P ⟨k.1 + 3 ^ b, by have := k.2; omega⟩)

theorem eval_cyc3RedM {F : Type} [Field F] [DecidableEq F] {b s : ℕ}
    (P : Fin (3 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    (cyc3RedM P).eval fieldOpOracle = cyc3Red b P := by
  funext k
  simp only [cyc3RedM, eval_seqFinM, cyc3Red]
  split_ifs <;> simp [eval_matAddM]

theorem countQueries_cyc3RedM {F : Type} [Field F] [DecidableEq F] {b s : ℕ}
    (P : Fin (3 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    (cyc3RedM P).countQueries fieldOpOracle = 2 * 3 ^ b * (s * s) := by
  simp only [cyc3RedM, countQueries_seqFinM]
  calc ∑ k : Fin (2 * 3 ^ b), _ = ∑ _k : Fin (2 * 3 ^ b), (s * s) :=
        Finset.sum_congr rfl fun k _ => by split_ifs <;> exact countQueries_matAddM _ _
    _ = 2 * 3 ^ b * (s * s) := by simp

/-- Apply monomial shift `mulY3Shift b t` in `2 * 3^b * s^2` field additions. -/
def mulY3ShiftM {F : Type} [Zero F] {b s : ℕ} (t : ℕ)
    (A : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :=
  cyc3RedM fun p =>
    cyc3Pad b A ⟨(p.1 + (3 * 3 ^ b - t % (3 * 3 ^ b))) % (3 * 3 ^ b),
      Nat.mod_lt _ (by positivity)⟩

theorem eval_mulY3ShiftM {F : Type} [Field F] [DecidableEq F] {b s : ℕ} (t : ℕ)
    (A : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    (mulY3ShiftM t A).eval fieldOpOracle = mulY3Shift b t A :=
  eval_cyc3RedM _

theorem countQueries_mulY3ShiftM {F : Type} [Field F] [DecidableEq F] {b s : ℕ} (t : ℕ)
    (A : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    (mulY3ShiftM t A).countQueries fieldOpOracle = 2 * 3 ^ b * (s * s) :=
  countQueries_cyc3RedM _

/-- Exact radix-3 DFT of length `3^k` over `M_s(F)[Y] / (Y^{2 * 3^d} + Y^{3^d} + 1)`. -/
def dft3 {R : Type*} [Ring R] (d k step : ℕ)
    (X : Fin (3 ^ k) → Fin (2 * 3 ^ d) → R) : Fin (3 ^ k) → Fin (2 * 3 ^ d) → R :=
  fun r => ∑ j : Fin (3 ^ k), mulY3Shift d (step * r.1 * j.1) (X j)

/-- Cyclic convolution of length `3^k` over `M_s(F)[Y] / (Y^{2 * 3^d} + Y^{3^d} + 1)`. -/
def cycConv3 {R : Type*} [Ring R] (d k : ℕ)
    (X Y : Fin (3 ^ k) → Fin (2 * 3 ^ d) → R) : Fin (3 ^ k) → Fin (2 * 3 ^ d) → R :=
  fun r => ∑ j : Fin (3 ^ k),
    cyc3Conv d (X j) (Y ⟨(r.1 + (3 ^ k - j.1)) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩)

/-- Parameterized radix-3 Cooley–Tukey FFT using cube root shift `zeta`. -/
def fft3WithZetaM {F : Type} [Zero F] {d s : ℕ} (zeta : ℕ) :
    (k : ℕ) → (step : ℕ) → (Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F) →
    FreeM (FieldOpQuery F) (Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F)
  | 0, _, X => pure X
  | k + 1, step, X => do
      let X0 : Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F :=
        fun j => X ⟨3 * j.1, by rw [pow_succ']; omega⟩
      let X1 : Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F :=
        fun j => X ⟨3 * j.1 + 1, by rw [pow_succ']; omega⟩
      let X2 : Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F :=
        fun j => X ⟨3 * j.1 + 2, by rw [pow_succ']; omega⟩
      let F0 ← fft3WithZetaM zeta k (3 * step) X0
      let F1 ← fft3WithZetaM zeta k (3 * step) X1
      let F2 ← fft3WithZetaM zeta k (3 * step) X2
      let T1 ← seqFinM fun r : Fin (3 ^ k) => mulY3ShiftM (step * r.1) (F1 r)
      let T2 ← seqFinM fun r : Fin (3 ^ k) => mulY3ShiftM (2 * step * r.1) (F2 r)
      let z1T1 ← seqFinM fun r : Fin (3 ^ k) => mulY3ShiftM zeta (T1 r)
      let z2T1 ← seqFinM fun r : Fin (3 ^ k) => mulY3ShiftM (2 * zeta) (T1 r)
      let z1T2 ← seqFinM fun r : Fin (3 ^ k) => mulY3ShiftM zeta (T2 r)
      let z2T2 ← seqFinM fun r : Fin (3 ^ k) => mulY3ShiftM (2 * zeta) (T2 r)
      let Y0 ← seqFinM fun r : Fin (3 ^ k) => do
        let s1 ← cyc3AddM (F0 r) (T1 r); cyc3AddM s1 (T2 r)
      let Y1 ← seqFinM fun r : Fin (3 ^ k) => do
        let s1 ← cyc3AddM (F0 r) (z1T1 r); cyc3AddM s1 (z2T2 r)
      let Y2 ← seqFinM fun r : Fin (3 ^ k) => do
        let s1 ← cyc3AddM (F0 r) (z2T1 r); cyc3AddM s1 (z1T2 r)
      pure fun r =>
        if h0 : r.1 < 3 ^ k then Y0 ⟨r.1, h0⟩
        else if h1 : r.1 < 2 * 3 ^ k then Y1 ⟨r.1 - 3 ^ k, by omega⟩
        else Y2 ⟨r.1 - 2 * 3 ^ k, by rw [pow_succ'] at r; omega⟩

/-- `fft3WithZetaM` evaluates to `dft3` whenever `step * 3^(k - 1) ≡ zeta (mod 3 * 3^d)` and
`3 * zeta ≡ 0 (mod 3 * 3^d)`. -/
theorem eval_fft3WithZetaM {F : Type} [Field F] [DecidableEq F] (h2 : (2 : F) = 0) {d s : ℕ}
    (zeta : ℕ) (hzeta : 3 * zeta % (3 * 3 ^ d) = 0) :
    ∀ (k step : ℕ), (1 ≤ k → step * 3 ^ (k - 1) % (3 * 3 ^ d) = zeta % (3 * 3 ^ d)) →
      ∀ (X : Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F),
        (fft3WithZetaM zeta k step X).eval fieldOpOracle = dft3 d k step X
  | 0, _, _, X => by
      funext r; fin_cases r; simp [fft3WithZetaM, dft3, mulY3Shift_zero]
  | k + 1, step, hstep, X => by
      have hstep_k : step * 3 ^ k % (3 * 3 ^ d) = zeta % (3 * 3 ^ d) := by
        simpa using hstep (Nat.succ_pos k)
      have hstep_sub : 1 ≤ k → (3 * step) * 3 ^ (k - 1) % (3 * 3 ^ d) = zeta % (3 * 3 ^ d) := by
        intro hk
        have heq : (3 * step) * 3 ^ (k - 1) = step * 3 ^ k := by
          cases k with
          | zero => omega
          | succ k' => simp [pow_succ]; ring
        rw [heq, hstep_k]
      have ih0 := eval_fft3WithZetaM h2 zeta hzeta k (3 * step) hstep_sub
        (fun j : Fin (3 ^ k) => X ⟨3 * j.1, by rw [pow_succ']; omega⟩)
      have ih1 := eval_fft3WithZetaM h2 zeta hzeta k (3 * step) hstep_sub
        (fun j : Fin (3 ^ k) => X ⟨3 * j.1 + 1, by rw [pow_succ']; omega⟩)
      have ih2 := eval_fft3WithZetaM h2 zeta hzeta k (3 * step) hstep_sub
        (fun j : Fin (3 ^ k) => X ⟨3 * j.1 + 2, by rw [pow_succ']; omega⟩)
      simp only [fft3WithZetaM, eval_bind, ih0, ih1, ih2, eval_seqFinM, eval_mulY3ShiftM,
        eval_cyc3AddM, eval_pure]
      funext r
      have hsplit : ∀ (f : Fin (3 ^ (k + 1)) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F),
          (∑ j : Fin (3 ^ (k + 1)), f j) =
            (∑ j : Fin (3 ^ k), f ⟨3 * j.1, by rw [pow_succ']; omega⟩) +
            (∑ j : Fin (3 ^ k), f ⟨3 * j.1 + 1, by rw [pow_succ']; omega⟩) +
            (∑ j : Fin (3 ^ k), f ⟨3 * j.1 + 2, by rw [pow_succ']; omega⟩) := by
        intro f
        let e : (Fin (3 ^ k) ⊕ Fin (3 ^ k)) ⊕ Fin (3 ^ k) ≃ Fin (3 ^ (k + 1)) :=
          { toFun := Sum.elim (Sum.elim (fun j => ⟨3 * j.1, by rw [pow_succ']; omega⟩)
              (fun j => ⟨3 * j.1 + 1, by rw [pow_succ']; omega⟩))
              (fun j => ⟨3 * j.1 + 2, by rw [pow_succ']; omega⟩)
            invFun := fun i =>
              if i.1 % 3 = 0 then Sum.inl (Sum.inl ⟨i.1 / 3, by rw [pow_succ'] at i; omega⟩)
              else if i.1 % 3 = 1 then Sum.inl (Sum.inr ⟨i.1 / 3, by rw [pow_succ'] at i; omega⟩)
              else Sum.inr ⟨i.1 / 3, by rw [pow_succ'] at i; omega⟩
            left_inv := fun x => by
              rcases x with (j | j) | j
              · dsimp only [Sum.elim]
                rw [ite_eq_left (by omega : 3 * j.1 % 3 = 0)]
                exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
              · dsimp only [Sum.elim]
                rw [ite_eq_right (by omega : ¬ (3 * j.1 + 1) % 3 = 0),
                  ite_eq_left (by omega : (3 * j.1 + 1) % 3 = 1)]
                exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp only; omega))
              · dsimp only [Sum.elim]
                rw [ite_eq_right (by omega : ¬ (3 * j.1 + 2) % 3 = 0),
                  ite_eq_right (by omega : ¬ (3 * j.1 + 2) % 3 = 1)]
                exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
            right_inv := fun i => by
              by_cases h0 : i.1 % 3 = 0
              · dsimp only; rw [ite_eq_left h0]; exact Fin.ext (by simp only [Sum.elim_inl]; omega)
              · by_cases h1 : i.1 % 3 = 1
                · dsimp only; rw [ite_eq_right h0, ite_eq_left h1]
                  exact Fin.ext (by simp only [Sum.elim_inl, Sum.elim_inr]; omega)
                · dsimp only; rw [ite_eq_right h0, ite_eq_right h1]
                  exact Fin.ext (by simp only [Sum.elim_inr]; omega) }
        rw [← e.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type]
        rfl
      have hmod3 : ∀ (a c : ℕ), (a + 3 * (step * 3 ^ k) * c) % (3 * 3 ^ d) = a % (3 * 3 ^ d) := by
        intro a c
        have h3 : (3 * (step * 3 ^ k)) % (3 * 3 ^ d) = 0 := by
          rw [Nat.mul_mod, hstep_k, ← Nat.mul_mod, hzeta]
        exact add_mul_mod_zero h3
      rw [dft3, hsplit]
      by_cases h0 : r.1 < 3 ^ k
      · simp only [dite_eq_left h0, dft3, mulY3Shift_sum, mulY3Shift_comp h2]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            have : 3 * step * r.1 * j.1 = step * r.1 * (3 * j.1) := by ring
            rw [this]
          · refine Finset.sum_congr rfl fun j _ => ?_
            have : step * r.1 + 3 * step * r.1 * j.1 = step * r.1 * (3 * j.1 + 1) := by ring
            rw [this]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have : 2 * step * r.1 + 3 * step * r.1 * j.1 = step * r.1 * (3 * j.1 + 2) := by ring
          rw [this]
      · by_cases h1 : r.1 < 2 * 3 ^ k
        · simp only [dite_eq_right h0, dite_eq_left h1, dft3, mulY3Shift_sum, mulY3Shift_comp h2]
          set r' := r.1 - 3 ^ k
          have hr_eq : r.1 = r' + 3 ^ k := by omega
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun j _ => ?_
              have hval : step * r.1 * (3 * j.1) =
                  3 * step * r' * j.1 + 3 * (step * 3 ^ k) * j.1 := by rw [hr_eq]; ring
              rw [hval]
              conv_rhs => rw [← mulY3Shift_mod, hmod3, mulY3Shift_mod]
            · refine Finset.sum_congr rfl fun j _ => ?_
              have hval : step * r.1 * (3 * j.1 + 1) =
                  (step * r' + 3 * step * r' * j.1 + step * 3 ^ k) + 3 * (step * 3 ^ k) * j.1 := by
                rw [hr_eq]; ring
              rw [hval, ← mulY3Shift_mod d (zeta + _), ← mulY3Shift_mod d (_ + _)]
              congr 1
              rw [hmod3, Nat.add_mod (step * r' + _), hstep_k, Nat.add_mod zeta, add_comm]
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hval : step * r.1 * (3 * j.1 + 2) =
                (2 * step * r' + 3 * step * r' * j.1 + 2 * (step * 3 ^ k)) +
                  3 * (step * 3 ^ k) * j.1 := by rw [hr_eq]; ring
            rw [hval, ← mulY3Shift_mod d (2 * zeta + _), ← mulY3Shift_mod d (_ + _)]
            congr 1
            rw [hmod3, Nat.add_mod (2 * step * r' + _), Nat.mul_mod 2, hstep_k,
              ← Nat.mul_mod 2 zeta, Nat.add_mod (2 * zeta), add_comm]
        · simp only [dite_eq_right h0, dite_eq_right h1, dft3, mulY3Shift_sum, mulY3Shift_comp h2]
          set r' := r.1 - 2 * 3 ^ k
          have hr_eq : r.1 = r' + 2 * 3 ^ k := by omega
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun j _ => ?_
              have hval : step * r.1 * (3 * j.1) =
                  3 * step * r' * j.1 + 3 * (step * 3 ^ k) * (2 * j.1) := by rw [hr_eq]; ring
              rw [hval]
              conv_rhs => rw [← mulY3Shift_mod, hmod3, mulY3Shift_mod]
            · refine Finset.sum_congr rfl fun j _ => ?_
              have hval : step * r.1 * (3 * j.1 + 1) =
                  (step * r' + 3 * step * r' * j.1 + 2 * (step * 3 ^ k)) +
                    3 * (step * 3 ^ k) * (2 * j.1) := by rw [hr_eq]; ring
              rw [hval, ← mulY3Shift_mod d (2 * zeta + _), ← mulY3Shift_mod d (_ + _)]
              congr 1
              rw [hmod3, Nat.add_mod (step * r' + _), Nat.mul_mod 2, hstep_k,
                ← Nat.mul_mod 2 zeta, Nat.add_mod (2 * zeta), add_comm]
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hval : step * r.1 * (3 * j.1 + 2) =
                (2 * step * r' + 3 * step * r' * j.1 + step * 3 ^ k) +
                  3 * (step * 3 ^ k) * (2 * j.1 + 1) := by rw [hr_eq]; ring
            rw [hval, ← mulY3Shift_mod d (zeta + _), ← mulY3Shift_mod d (_ + _)]
            congr 1
            rw [hmod3, Nat.add_mod (2 * step * r' + _), hstep_k, Nat.add_mod zeta, add_comm]

/-- Cost of `fft3WithZetaM`: at most `24 * k * 3^k * 3^d * (s * s)` field operations. -/
theorem countQueries_fft3WithZetaM_le {F : Type} [Field F] [DecidableEq F] {d s : ℕ} (zeta : ℕ) :
    ∀ (k step : ℕ) (X : Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F),
      (fft3WithZetaM zeta k step X).countQueries fieldOpOracle ≤
        24 * k * 3 ^ k * 3 ^ d * (s * s)
  | 0, _, _ => by simp [fft3WithZetaM, countQueries]
  | k + 1, step, X => by
      simp only [fft3WithZetaM, countQueries, cost_bind, cost_seqFinM, cost_pure, add_zero]
      have h0 := countQueries_fft3WithZetaM_le zeta k (3 * step)
        (fun j : Fin (3 ^ k) => X ⟨3 * j.1, by rw [pow_succ']; omega⟩)
      have h1 := countQueries_fft3WithZetaM_le zeta k (3 * step)
        (fun j : Fin (3 ^ k) => X ⟨3 * j.1 + 1, by rw [pow_succ']; omega⟩)
      have h2 := countQueries_fft3WithZetaM_le zeta k (3 * step)
        (fun j : Fin (3 ^ k) => X ⟨3 * j.1 + 2, by rw [pow_succ']; omega⟩)
      have hsh : ∀ (f : Fin (3 ^ k) → ℕ)
          (g : Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F),
          (∑ r : Fin (3 ^ k), (mulY3ShiftM (f r) (g r)).cost fieldOpOracle (fun _ => 1)) =
            2 * 3 ^ k * 3 ^ d * (s * s) := fun f g => by
        have h : ∀ r : Fin (3 ^ k), (mulY3ShiftM (f r) (g r)).cost fieldOpOracle (fun _ => 1) =
            2 * 3 ^ d * (s * s) := fun r => countQueries_mulY3ShiftM (f r) (g r)
        simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have hadd2 : ∀ (A B C D : Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F),
          (∑ r : Fin (3 ^ k),
            ((cyc3AddM (A r) (B r)).cost fieldOpOracle (fun _ => 1) +
              (cyc3AddM (D r) (C r)).cost fieldOpOracle (fun _ => 1))) =
            4 * 3 ^ k * 3 ^ d * (s * s) := fun A B C D => by
        have h : ∀ r : Fin (3 ^ k),
            (cyc3AddM (A r) (B r)).cost fieldOpOracle (fun _ => 1) +
              (cyc3AddM (D r) (C r)).cost fieldOpOracle (fun _ => 1) =
            4 * 3 ^ d * (s * s) := fun r => by
          have ha : (cyc3AddM (A r) (B r)).cost fieldOpOracle (fun _ => 1) =
              2 * 3 ^ d * (s * s) := countQueries_cyc3AddM _ _
          have hb : (cyc3AddM (D r) (C r)).cost fieldOpOracle (fun _ => 1) =
              2 * 3 ^ d * (s * s) := countQueries_cyc3AddM _ _
          rw [ha, hb]; ring
        simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      simp only [hsh, hadd2, pow_succ']
      have h0' : (fft3WithZetaM zeta k (3 * step) _).cost fieldOpOracle (fun _ => 1) ≤ _ := h0
      have h1' : (fft3WithZetaM zeta k (3 * step) _).cost fieldOpOracle (fun _ => 1) ≤ _ := h1
      have h2' : (fft3WithZetaM zeta k (3 * step) _).cost fieldOpOracle (fun _ => 1) ≤ _ := h2
      have hring : 24 * (k + 1) * (3 * 3 ^ k) * 3 ^ d * (s * s) =
          3 * (24 * k * 3 ^ k * 3 ^ d * (s * s)) + 72 * (3 ^ k * 3 ^ d * (s * s)) := by ring
      have hnon : 2 * 3 ^ k * 3 ^ d * (s * s) + (2 * 3 ^ k * 3 ^ d * (s * s) +
          (2 * 3 ^ k * 3 ^ d * (s * s) + (2 * 3 ^ k * 3 ^ d * (s * s) +
          (2 * 3 ^ k * 3 ^ d * (s * s) + (2 * 3 ^ k * 3 ^ d * (s * s) +
          (4 * 3 ^ k * 3 ^ d * (s * s) + (4 * 3 ^ k * 3 ^ d * (s * s) +
            4 * 3 ^ k * 3 ^ d * (s * s)))))))) = 24 * (3 ^ k * 3 ^ d * (s * s)) := by ring
      rw [hring]; omega

/-- Orthogonality of radix-3 DFT in characteristic `2`. -/
theorem dft3_ortho {F : Type} [Field F] (h2 : (2 : F) = 0) {d s : ℕ} :
    ∀ (k step m : ℕ),
      (1 ≤ k → step * 3 ^ (k - 1) % (3 * 3 ^ d) = 3 ^ d ∨
               step * 3 ^ (k - 1) % (3 * 3 ^ d) = 2 * 3 ^ d) →
      0 < m → m < 3 ^ k →
      ∀ (A : Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F),
        (∑ r : Fin (3 ^ k), mulY3Shift d (step * r.1 * m) A) = 0
  | 0, _, m, _, hm0, hm1, _ => by omega
  | k + 1, step, m, hstep, hm0, hm1, A => by
      have hstep_k : step * 3 ^ k % (3 * 3 ^ d) = 3 ^ d ∨
          step * 3 ^ k % (3 * 3 ^ d) = 2 * 3 ^ d := by simpa using hstep (Nat.succ_pos k)
      have hsplit : ∀ (f : Fin (3 ^ (k + 1)) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F),
          (∑ r : Fin (3 ^ (k + 1)), f r) =
            (∑ r : Fin (3 ^ k), f ⟨r.1, by rw [pow_succ']; omega⟩) +
            (∑ r : Fin (3 ^ k), f ⟨r.1 + 3 ^ k, by rw [pow_succ']; omega⟩) +
            (∑ r : Fin (3 ^ k), f ⟨r.1 + 2 * 3 ^ k, by rw [pow_succ']; omega⟩) := by
        intro f
        let e : (Fin (3 ^ k) ⊕ Fin (3 ^ k)) ⊕ Fin (3 ^ k) ≃ Fin (3 ^ (k + 1)) :=
          { toFun := Sum.elim (Sum.elim (fun r => ⟨r.1, by rw [pow_succ']; omega⟩)
              (fun r => ⟨r.1 + 3 ^ k, by rw [pow_succ']; omega⟩))
              (fun r => ⟨r.1 + 2 * 3 ^ k, by rw [pow_succ']; omega⟩)
            invFun := fun i =>
              if h0 : i.1 < 3 ^ k then Sum.inl (Sum.inl ⟨i.1, h0⟩)
              else if h1 : i.1 < 2 * 3 ^ k then Sum.inl (Sum.inr ⟨i.1 - 3 ^ k, by omega⟩)
              else Sum.inr ⟨i.1 - 2 * 3 ^ k, by rw [pow_succ'] at i; omega⟩
            left_inv := fun x => by
              rcases x with (r | r) | r
              · dsimp only [Sum.elim]; rw [dite_eq_left r.2]
              · have h1 : ¬ r.1 + 3 ^ k < 3 ^ k := by omega
                have h2' : r.1 + 3 ^ k < 2 * 3 ^ k := by have := r.2; omega
                dsimp only [Sum.elim]; rw [dite_eq_right h1, dite_eq_left h2']
                exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp only; omega))
              · have h1 : ¬ r.1 + 2 * 3 ^ k < 3 ^ k := by omega
                have h2' : ¬ r.1 + 2 * 3 ^ k < 2 * 3 ^ k := by omega
                dsimp only [Sum.elim]; rw [dite_eq_right h1, dite_eq_right h2']
                exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
            right_inv := fun i => by
              by_cases h0 : i.1 < 3 ^ k
              · dsimp only; rw [dite_eq_left h0]; exact Fin.ext (by simp only [Sum.elim_inl])
              · by_cases h1 : i.1 < 2 * 3 ^ k
                · dsimp only; rw [dite_eq_right h0, dite_eq_left h1]
                  exact Fin.ext (by simp only [Sum.elim_inl, Sum.elim_inr]; omega)
                · dsimp only; rw [dite_eq_right h0, dite_eq_right h1]
                  exact Fin.ext (by simp only [Sum.elim_inr]; omega) }
        rw [← e.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type]
        rfl
      rw [hsplit]
      by_cases hdiv3 : m % 3 = 0
      · set q := m / 3
        have hm_eq : m = 3 * q := by omega
        have hm0' : 0 < q := by omega
        have hm1' : q < 3 ^ k := by rw [pow_succ'] at hm1; omega
        have hstep_sub : 1 ≤ k →
            (3 * step) * 3 ^ (k - 1) % (3 * 3 ^ d) = 3 ^ d ∨
            (3 * step) * 3 ^ (k - 1) % (3 * 3 ^ d) = 2 * 3 ^ d := fun hk => by
          have heq : (3 * step) * 3 ^ (k - 1) = step * 3 ^ k := by
            cases k with
            | zero => omega
            | succ k' => simp [pow_succ]; ring
          rwa [heq]
        have h3step0 : 3 * (step * 3 ^ k) % (3 * 3 ^ d) = 0 := by
          rw [← Nat.mul_mod_mod]
          rcases hstep_k with h | h <;> rw [h]
          · exact Nat.mod_self _
          · have : 3 * (2 * 3 ^ d) = 2 * (3 * 3 ^ d) := by ring
            rw [this, Nat.mul_mod_left]
        have h0 : (∑ r : Fin (3 ^ k), mulY3Shift d (step * r.1 * m) A) = 0 := by
          have heq : ∀ r : Fin (3 ^ k), step * r.1 * m = (3 * step) * r.1 * q := fun r => by
            rw [hm_eq]; ring
          simpa only [heq] using dft3_ortho h2 k (3 * step) q hstep_sub hm0' hm1' A
        have hsame : ∀ (c : ℕ),
            (∑ r : Fin (3 ^ k), mulY3Shift d (step * (r.1 + c * 3 ^ k) * m) A) =
              ∑ r : Fin (3 ^ k), mulY3Shift d (step * r.1 * m) A := fun c => by
          refine Finset.sum_congr rfl fun r _ => ?_
          have h1 : step * (r.1 + c * 3 ^ k) * m =
              step * r.1 * m + (3 * (step * 3 ^ k)) * (c * q) := by
            rw [hm_eq]; ring
          rw [h1, ← mulY3Shift_mod d (step * r.1 * m + _), add_mul_mod_zero h3step0, mulY3Shift_mod]
        have h1 := hsame 1; simp only [one_mul] at h1
        have h2' := hsame 2
        rw [h1, h2', h0, add_zero, add_zero]
      · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hstep_m : (step * 3 ^ k * m) % (3 * 3 ^ d) = 3 ^ d ∨
            (step * 3 ^ k * m) % (3 * 3 ^ d) = 2 * 3 ^ d := by
          have hm12 : m % 3 = 1 ∨ m % 3 = 2 := by omega
          have hmul_c : ∀ (c : ℕ), (c * 3 ^ d * m) % (3 * 3 ^ d) =
              ((c * (m % 3)) % 3) * 3 ^ d := by
            intro c
            set q := m / 3
            have hm3 : m = 3 * q + m % 3 := (Nat.div_add_mod m 3).symm
            have hval : c * 3 ^ d * m = (3 * 3 ^ d) * (c * q) + (c * (m % 3)) * 3 ^ d := by
              conv_lhs => rw [hm3]
              ring
            rw [hval, Nat.mul_add_mod_self_left]
            set q2 := (c * (m % 3)) / 3
            have hq : c * (m % 3) = 3 * q2 + (c * (m % 3)) % 3 := (Nat.div_add_mod _ 3).symm
            have hval2 : c * (m % 3) * 3 ^ d =
                (3 * 3 ^ d) * q2 + ((c * (m % 3)) % 3) * 3 ^ d := by
              conv_lhs => rw [hq]
              ring
            rw [hval2, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by
              have : (c * (m % 3)) % 3 < 3 := Nat.mod_lt _ (by norm_num)
              have h3p : 0 < 3 ^ d := pow_pos (by norm_num) d
              nlinarith)]
          rw [← Nat.mod_mul_mod]
          rcases hstep_k with h | h <;> rw [h]
          · have h1 := hmul_c 1; simp only [one_mul] at h1; rw [h1]
            rcases hm12 with h1' | h2'
            · simp [h1']
            · simp [h2']
          · have h2' := hmul_c 2; rw [h2']
            rcases hm12 with h1' | h2'
            · simp [h1']
            · simp [h2']
        have he1 : step * (r.1 + 3 ^ k) * m = step * r.1 * m + step * 3 ^ k * m := by ring
        have he2 : step * (r.1 + 2 * 3 ^ k) * m = step * r.1 * m + 2 * (step * 3 ^ k * m) := by
          ring
        dsimp only
        rw [he1, he2]
        rcases hstep_m with hsm | hsm
        · have hm1 : (step * r.1 * m + step * 3 ^ k * m) % (3 * 3 ^ d) =
              (step * r.1 * m + 3 ^ d) % (3 * 3 ^ d) := by rw [← Nat.add_mod_mod, hsm]
          have hm2 : (step * r.1 * m + 2 * (step * 3 ^ k * m)) % (3 * 3 ^ d) =
              (step * r.1 * m + 2 * 3 ^ d) % (3 * 3 ^ d) := by
            rw [← Nat.add_mod_mod, ← Nat.mul_mod_mod, hsm, Nat.add_mod_mod]
          rw [← mulY3Shift_mod d (step * r.1 * m + step * 3 ^ k * m), hm1, mulY3Shift_mod,
            ← mulY3Shift_mod d (step * r.1 * m + 2 * (step * 3 ^ k * m)), hm2, mulY3Shift_mod]
          exact mulY3Shift_tri_zero h2 d (step * r.1 * m) A
        · have hm1 : (step * r.1 * m + step * 3 ^ k * m) % (3 * 3 ^ d) =
              (step * r.1 * m + 2 * 3 ^ d) % (3 * 3 ^ d) := by rw [← Nat.add_mod_mod, hsm]
          have hm2 : (step * r.1 * m + 2 * (step * 3 ^ k * m)) % (3 * 3 ^ d) =
              (step * r.1 * m + 3 ^ d) % (3 * 3 ^ d) := by
            rw [← Nat.add_mod_mod, ← Nat.mul_mod_mod, hsm]
            have : 2 * (2 * 3 ^ d) = 3 ^ d + 3 * 3 ^ d := by ring
            rw [this, Nat.add_mod_right, Nat.add_mod_mod]
          rw [← mulY3Shift_mod d (step * r.1 * m + step * 3 ^ k * m), hm1, mulY3Shift_mod,
            ← mulY3Shift_mod d (step * r.1 * m + 2 * (step * 3 ^ k * m)), hm2, mulY3Shift_mod]
          have htri := mulY3Shift_tri_zero h2 d (step * r.1 * m) A
          rw [add_assoc, add_comm (mulY3Shift d (step * r.1 * m + 2 * 3 ^ d) A), ← add_assoc]
          exact htri

/-- Convolution theorem for `dft3`. -/
theorem dft3_cycConv3 {F : Type} [Field F] (h2 : (2 : F) = 0) {d k s step : ℕ}
    (hstep : step * 3 ^ k % (3 * 3 ^ d) = 0)
    (X Y : Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F) (r : Fin (3 ^ k)) :
    dft3 d k step (cycConv3 d k X Y) r =
      cyc3Conv d (dft3 d k step X r) (dft3 d k step Y r) := by
  simp only [dft3, cycConv3, mulY3Shift_sum]
  simp only [cyc3Conv_sum_left]
  simp only [cyc3Conv_mulY3Shift_left h2, cyc3Conv_sum_right, cyc3Conv_mulY3Shift_right h2]
  simp only [mulY3Shift_sum, mulY3Shift_comp h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let e : Fin (3 ^ k) ≃ Fin (3 ^ k) :=
    { toFun := fun i => ⟨(i.1 + (3 ^ k - j.1)) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩
      invFun := fun t => ⟨(t.1 + j.1) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]
        have h : i.1 + (3 ^ k - j.1) + j.1 = i.1 + 3 ^ k := by have := j.2; omega
        rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      right_inv := fun t => by
        apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]
        have h : t.1 + j.1 + (3 ^ k - j.1) = t.1 + 3 ^ k := by have := j.2; omega
        rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt t.2] }
  rw [← e.symm.sum_comp (fun i : Fin (3 ^ k) =>
    mulY3Shift d (step * r.1 * i.1)
      (cyc3Conv d (X j) (Y ⟨(i.1 + (3 ^ k - j.1)) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩)))]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : (e.symm t).1 = (t.1 + j.1) % 3 ^ k := rfl
  have h3 : (⟨((e.symm t).1 + (3 ^ k - j.1)) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩ :
      Fin (3 ^ k)) = t := e.apply_symm_apply t
  rw [h3, h1, ← mulY3Shift_mod d (step * r.1 * _), ← mulY3Shift_mod d (step * r.1 * j.1 + _)]
  congr 1
  have hsum : step * r.1 * j.1 + step * r.1 * t.1 = step * r.1 * (t.1 + j.1) := by ring
  rw [hsum]
  have hdiv : t.1 + j.1 = (t.1 + j.1) % 3 ^ k + 3 ^ k * ((t.1 + j.1) / 3 ^ k) :=
    (Nat.mod_add_div (t.1 + j.1) (3 ^ k)).symm
  conv_rhs => rw [hdiv]
  have hmul : step * r.1 * ((t.1 + j.1) % 3 ^ k + 3 ^ k * ((t.1 + j.1) / 3 ^ k)) =
      step * r.1 * ((t.1 + j.1) % 3 ^ k) + (step * 3 ^ k) * (r.1 * ((t.1 + j.1) / 3 ^ k)) := by
    ring
  rw [hmul, add_mul_mod_zero hstep]

/-- Inverse radix-3 DFT in characteristic `2` (exact identity, zero scaling since `3^k = 1`). -/
theorem dft3_inv {F : Type} [Field F] (h2 : (2 : F) = 0) {d k s step : ℕ}
    (hstep_le : step ≤ 3 * 3 ^ d)
    (hstep : 1 ≤ k → step * 3 ^ (k - 1) % (3 * 3 ^ d) = 3 ^ d)
    (X : Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F) (j : Fin (3 ^ k)) :
    dft3 d k (3 * 3 ^ d - step) (dft3 d k step X) j = X j := by
  have hinv_step : 1 ≤ k → (3 * 3 ^ d - step) * 3 ^ (k - 1) % (3 * 3 ^ d) = 2 * 3 ^ d := by
    intro hk
    have h1 := hstep hk
    have hsum : (3 * 3 ^ d - step) * 3 ^ (k - 1) + step * 3 ^ (k - 1) =
        3 * 3 ^ d * 3 ^ (k - 1) := by rw [← add_mul, Nat.sub_add_cancel hstep_le]
    have hmod0 : ((3 * 3 ^ d - step) * 3 ^ (k - 1) + step * 3 ^ (k - 1)) % (3 * 3 ^ d) = 0 := by
      rw [hsum, Nat.mul_mod_right]
    rw [Nat.add_mod, h1] at hmod0
    have hlt : (3 * 3 ^ d - step) * 3 ^ (k - 1) % (3 * 3 ^ d) < 3 * 3 ^ d :=
      Nat.mod_lt _ (by positivity)
    by_cases h0 : (3 * 3 ^ d - step) * 3 ^ (k - 1) % (3 * 3 ^ d) + 3 ^ d < 3 * 3 ^ d
    · rw [Nat.mod_eq_of_lt h0] at hmod0; omega
    · have hsub : (3 * 3 ^ d - step) * 3 ^ (k - 1) % (3 * 3 ^ d) + 3 ^ d =
          ((3 * 3 ^ d - step) * 3 ^ (k - 1) % (3 * 3 ^ d) - 2 * 3 ^ d) + 3 * 3 ^ d := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod0; omega
  simp only [dft3, mulY3Shift_sum, mulY3Shift_comp h2]
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · have hterm : ∀ r : Fin (3 ^ k),
        mulY3Shift d ((3 * 3 ^ d - step) * j.1 * r.1 + step * r.1 * j.1) (X j) = X j := fun r => by
      have hsum : (3 * 3 ^ d - step) * j.1 * r.1 + step * r.1 * j.1 = 3 * 3 ^ d * (j.1 * r.1) := by
        zify [hstep_le]; ring
      rw [hsum, ← mulY3Shift_mod, Nat.mul_mod_right, mulY3Shift_zero]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h3eq1 : (3 : F) = 1 := by rw [show (3 : F) = 2 + 1 by norm_num, h2, zero_add]
    funext idx; ext u v
    simp [nsmul_eq_mul, h3eq1]
  · intro i _ hij
    by_cases hlt : j.1 < i.1
    · have hterm : ∀ r : Fin (3 ^ k),
          mulY3Shift d ((3 * 3 ^ d - step) * j.1 * r.1 + step * r.1 * i.1) (X i) =
            mulY3Shift d (step * r.1 * (i.1 - j.1)) (X i) := fun r => by
        rw [← mulY3Shift_mod d (_ + _), ← mulY3Shift_mod d (step * r.1 * _)]
        have h1 : (3 * 3 ^ d - step) * j.1 * r.1 + step * r.1 * i.1 =
            step * r.1 * (i.1 - j.1) + 3 * 3 ^ d * (j.1 * r.1) := by
          zify [hstep_le, le_of_lt hlt]; ring
        rw [h1, Nat.add_mul_mod_self_left]
      simp only [hterm]
      exact dft3_ortho h2 k step (i.1 - j.1) (fun hk => Or.inl (hstep hk)) (by omega)
        (by have := i.2; omega) (X i)
    · have hgt : i.1 < j.1 := by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega
      have hterm : ∀ r : Fin (3 ^ k),
          mulY3Shift d ((3 * 3 ^ d - step) * j.1 * r.1 + step * r.1 * i.1) (X i) =
            mulY3Shift d ((3 * 3 ^ d - step) * r.1 * (j.1 - i.1)) (X i) := fun r => by
        rw [← mulY3Shift_mod d (_ + _), ← mulY3Shift_mod d ((3 * 3 ^ d - step) * r.1 * _)]
        have h1 : (3 * 3 ^ d - step) * j.1 * r.1 + step * r.1 * i.1 =
            (3 * 3 ^ d - step) * r.1 * (j.1 - i.1) + 3 * 3 ^ d * (i.1 * r.1) := by
          zify [hstep_le, le_of_lt hgt]; ring
        rw [h1, Nat.add_mul_mod_self_left]
      simp only [hterm]
      exact dft3_ortho h2 k (3 * 3 ^ d - step) (j.1 - i.1) (fun hk => Or.inr (hinv_step hk))
        (by omega) (by have := j.2; omega) (X i)
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Schoolbook base and recursive Schönhage radix-3 cyclotomic convolution -/

private def cyc3SchoolbookTerm {F : Type} [Zero F] {b s : ℕ}
    (prods : Fin (2 * 3 ^ b) → Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F)
    (p : Fin (3 * 3 ^ b)) (i : Fin (2 * 3 ^ b)) :
    FreeM (FieldOpQuery F) (Matrix (Fin s) (Fin s) F) :=
  let u := (p.1 + (3 * 3 ^ b - i.1)) % (3 * 3 ^ b)
  if h : u < 2 * 3 ^ b then pure (prods i ⟨u, h⟩) else pure 0

/-- Schoolbook cyclotomic matrix-polynomial multiplication (used at base sizes `b ≤ 2`). -/
noncomputable def cyc3ConvSchoolbookM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {b s : ℕ}
    (A B : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) := do
  let prods ← seqFinM fun i : Fin (2 * 3 ^ b) =>
    seqFinM fun j : Fin (2 * 3 ^ b) => matMulFastM hmm (A i) (B j)
  let cyc ← seqFinM fun p : Fin (3 * 3 ^ b) => do
    let terms ← seqFinM fun i : Fin (2 * 3 ^ b) => cyc3SchoolbookTerm prods p i
    matSumFinM terms
  cyc3RedM cyc

theorem eval_cyc3ConvSchoolbookM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {b s : ℕ}
    (A B : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    (cyc3ConvSchoolbookM hmm A B).eval fieldOpOracle = cyc3Conv b A B := by
  have hcyc : ∀ p : Fin (3 * 3 ^ b),
      (∑ i : Fin (2 * 3 ^ b), (cyc3SchoolbookTerm (fun i j => A i * B j) p i).eval fieldOpOracle) =
      ∑ i : Fin (2 * 3 ^ b), ∑ j : Fin (2 * 3 ^ b),
        if (i.1 + j.1) % (3 * 3 ^ b) = p.1 then A i * B j else 0 := by
    intro p
    refine Finset.sum_congr rfl fun i _ => ?_
    let u := (p.1 + (3 * 3 ^ b - i.1)) % (3 * 3 ^ b)
    have hiff : ∀ j : Fin (2 * 3 ^ b), (i.1 + j.1) % (3 * 3 ^ b) = p.1 ↔ j.1 = u := by
      intro j; constructor
      · intro h
        have h1 : (i.1 + j.1 + (3 * 3 ^ b - i.1)) % (3 * 3 ^ b) = u := by
          rw [← Nat.mod_add_mod, h]
        have h2 : i.1 + j.1 + (3 * 3 ^ b - i.1) = j.1 + 3 * 3 ^ b := by have := i.2; omega
        rwa [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j.2; omega)] at h1
      · intro h; rw [h]
        have h1 : (i.1 + (p.1 + (3 * 3 ^ b - i.1)) % (3 * 3 ^ b)) % (3 * 3 ^ b) =
            (p.1 + (i.1 + (3 * 3 ^ b - i.1))) % (3 * 3 ^ b) := by
          rw [Nat.add_mod_mod]; congr 1; omega
        rw [h1, show i.1 + (3 * 3 ^ b - i.1) = 3 * 3 ^ b by have := i.2; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt p.2]
    unfold cyc3SchoolbookTerm
    by_cases hlt : u < 2 * 3 ^ b
    · rw [dite_eq_left hlt, eval_pure, Finset.sum_eq_single ⟨u, hlt⟩]
      · simp [(hiff ⟨u, hlt⟩).mpr rfl]; rfl
      · intro j _ hj
        simp [show (i.1 + j.1) % (3 * 3 ^ b) ≠ p.1 from fun h => hj (Fin.ext ((hiff j).mp h))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hlt, eval_pure]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      simp [show (i.1 + j.1) % (3 * 3 ^ b) ≠ p.1 from fun h => by
        have := (hiff j).mp h; have := j.2; omega]
  funext k
  simp only [cyc3ConvSchoolbookM, eval_bind, eval_seqFinM, eval_matMulFastM, eval_matSumFinM,
    eval_cyc3RedM, cyc3Red, cyc3Conv, cyc3Term, hcyc]
  by_cases hk : k.1 < 3 ^ b
  · simp only [dite_eq_left hk, ite_eq_left hk, Finset.sum_add_distrib]
  · simp only [dite_eq_right hk, ite_eq_right hk, Finset.sum_add_distrib]

theorem countQueries_cyc3ConvSchoolbookM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {b s : ℕ} (hs : 1 ≤ s)
    (A B : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :
    ((cyc3ConvSchoolbookM hmm A B).countQueries fieldOpOracle : ℝ) ≤
      12 * ((3 ^ b : ℕ) : ℝ) ^ 2 * (c * (s : ℝ) ^ ω) := by
  have hsq : ((s * s : ℕ) : ℝ) ≤ c * (s : ℝ) ^ ω := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hpow : (s : ℝ) ^ (2 : ℝ) ≤ (s : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hs1 hω
    rw [Real.rpow_two] at hpow
    have hnn : 0 ≤ (s : ℝ) ^ ω := by positivity
    push_cast; nlinarith
  simp only [cyc3ConvSchoolbookM, countQueries_eq_cost_one, cost_bind, cost_seqFinM]
  have hprods : (((∑ i : Fin (2 * 3 ^ b), ∑ j : Fin (2 * 3 ^ b),
      (matMulFastM hmm (A i) (B j)).cost fieldOpOracle (fun _ => (1 : ℕ))) : ℕ) : ℝ) ≤
      4 * ((3 ^ b : ℕ) : ℝ) ^ 2 * (c * (s : ℝ) ^ ω) := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _i : Fin (2 * 3 ^ b), ∑ _j : Fin (2 * 3 ^ b), (c * (s : ℝ) ^ ω) :=
          Finset.sum_le_sum fun i _ => by
            rw [Nat.cast_sum]
            exact Finset.sum_le_sum fun j _ => countQueries_matMulFastM_le hmm hs (A i) (B j)
      _ = 4 * ((3 ^ b : ℕ) : ℝ) ^ 2 * (c * (s : ℝ) ^ ω) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hcyc : ∀ (prods : Fin (2 * 3 ^ b) → Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F)
      (terms : Fin (3 * 3 ^ b) → Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F),
      (∑ p : Fin (3 * 3 ^ b),
        ((∑ i : Fin (2 * 3 ^ b), (cyc3SchoolbookTerm prods p i).cost fieldOpOracle (fun _ => 1)) +
        (matSumFinM (terms p)).cost fieldOpOracle (fun _ => (1 : ℕ)))) =
        6 * (3 ^ b) ^ 2 * (s * s) := by
    intro prods terms
    have h0 : ∀ (p : Fin (3 * 3 ^ b)),
        (∑ i : Fin (2 * 3 ^ b),
          (cyc3SchoolbookTerm prods p i).cost fieldOpOracle (fun _ => 1)) = 0 := fun p =>
      Finset.sum_eq_zero fun i _ => by unfold cyc3SchoolbookTerm; dsimp only; split_ifs <;> rfl
    have h1 : ∀ (p : Fin (3 * 3 ^ b)),
        (matSumFinM (terms p)).cost fieldOpOracle (fun _ => (1 : ℕ)) =
          2 * 3 ^ b * (s * s) := fun p => countQueries_matSumFinM (terms p)
    simp only [h0, zero_add, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]; ring
  have hred : ∀ (P : Fin (3 * 3 ^ b) → Matrix (Fin s) (Fin s) F),
      (cyc3RedM P).cost fieldOpOracle (fun _ => (1 : ℕ)) = 2 * 3 ^ b * (s * s) :=
    fun P => countQueries_cyc3RedM P
  rw [hcyc, hred]
  have h1le : (1 : ℝ) ≤ ((3 ^ b : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow b 3 (by norm_num)
  have hnn : (0 : ℝ) ≤ ((3 ^ b : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) := by positivity
  have hrest : ((6 * (3 ^ b) ^ 2 * (s * s) + 2 * 3 ^ b * (s * s) : ℕ) : ℝ) ≤
      8 * ((3 ^ b : ℕ) : ℝ) ^ 2 * (c * (s : ℝ) ^ ω) := by
    rw [show ((6 * (3 ^ b) ^ 2 * (s * s) + 2 * 3 ^ b * (s * s) : ℕ) : ℝ) =
        (6 * ((3 ^ b : ℕ) : ℝ) ^ 2 + 2 * ((3 ^ b : ℕ) : ℝ)) * ((s * s : ℕ) : ℝ) by
      push_cast; ring]
    have hcoef : 0 ≤ 6 * ((3 ^ b : ℕ) : ℝ) ^ 2 + 2 * ((3 ^ b : ℕ) : ℝ) := by positivity
    calc _ ≤ (6 * ((3 ^ b : ℕ) : ℝ) ^ 2 + 2 * ((3 ^ b : ℕ) : ℝ)) * (c * (s : ℝ) ^ ω) :=
          mul_le_mul_of_nonneg_left hsq hcoef
      _ ≤ 8 * ((3 ^ b : ℕ) : ℝ) ^ 2 * (c * (s : ℝ) ^ ω) := by nlinarith
  push_cast at hprods hrest ⊢; linarith

private theorem pow3_mul_eq {b k d : ℕ} (hkd : k + d = b + 1) : 3 ^ k * 3 ^ d = 3 * 3 ^ b := by
  rw [← pow_add, hkd, pow_succ']

private def cyc3SplitChunks {R : Type*} [Zero R] {b k d : ℕ} (hkd : k + d = b + 1)
    (P : Fin (2 * 3 ^ b) → R) : Fin (3 ^ k) → Fin (2 * 3 ^ d) → R :=
  fun r t =>
    if ht : t.1 < 3 ^ d then
      cyc3Pad b P ⟨r.1 * 3 ^ d + t.1, by
        have hKD := pow3_mul_eq hkd
        have h1 : (r.1 + 1) * 3 ^ d ≤ 3 ^ k * 3 ^ d := Nat.mul_le_mul_right (3 ^ d) r.2
        have h2 : r.1 * 3 ^ d + 3 ^ d = (r.1 + 1) * 3 ^ d := by ring
        omega⟩
    else 0

private def cyc3RecompM {F : Type} {b k d s : ℕ} (hkd : k + d = b + 1)
    (C : Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Fin (3 * 3 ^ b) → Matrix (Fin s) (Fin s) F) :=
  seqFinM fun idx : Fin (3 * 3 ^ b) =>
    have hKD := pow3_mul_eq hkd
    have hDpos : 0 < 3 ^ d := pow_pos (by norm_num) d
    have hKpos : 0 < 3 ^ k := pow_pos (by norm_num) k
    let r := idx.1 / 3 ^ d
    let t := idx.1 % 3 ^ d
    have hlt : idx.1 < 3 ^ d * 3 ^ k := lt_of_lt_of_eq idx.2 (by rw [← hKD, mul_comm])
    have hr : r < 3 ^ k := Nat.div_lt_of_lt_mul hlt
    have ht : t < 3 ^ d := Nat.mod_lt _ hDpos
    matAddM (C ⟨r, hr⟩ ⟨t, by omega⟩)
      (C ⟨(r + 3 ^ k - 1) % 3 ^ k, Nat.mod_lt _ hKpos⟩ ⟨3 ^ d + t, by omega⟩)

private theorem countQueries_cyc3RecompM {F : Type} [Field F] [DecidableEq F] {b k d s : ℕ}
    (hkd : k + d = b + 1) (C : Fin (3 ^ k) → Fin (2 * 3 ^ d) → Matrix (Fin s) (Fin s) F) :
    (cyc3RecompM hkd C).countQueries fieldOpOracle = 3 * 3 ^ b * (s * s) := by
  simp only [cyc3RecompM, countQueries_eq_cost_one, cost_seqFinM]
  refine (Finset.sum_congr rfl fun idx _ => countQueries_matAddM _ _).trans (by simp)

/-- Fast recursive Schönhage radix-3 cyclotomic matrix-polynomial multiplication in
`M_s(F)[Y] / (Y^{2 * 3^b} + Y^{3^b} + 1)` over any field `F` of characteristic `2`. -/
noncomputable def cyc3ConvFastM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {s : ℕ} :
    (b : ℕ) → (Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) →
    (Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F) →
    FreeM (FieldOpQuery F) (Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F)
  | b, A, B =>
      if hb : b ≤ 2 then
        cyc3ConvSchoolbookM hmm A B
      else do
        let k := (b + 1) / 2
        let d := b + 1 - k
        let hkd : k + d = b + 1 := by omega
        let step := 3 ^ (d + 1 - k)
        let Af ← fft3WithZetaM (3 ^ d) k step (cyc3SplitChunks hkd A)
        let Bf ← fft3WithZetaM (3 ^ d) k step (cyc3SplitChunks hkd B)
        let Cf ← seqFinM fun r : Fin (3 ^ k) => cyc3ConvFastM hmm d (Af r) (Bf r)
        let C ← fft3WithZetaM (2 * 3 ^ d) k (3 * 3 ^ d - step) Cf
        let P ← cyc3RecompM hkd C
        cyc3RedM P
termination_by b => b
decreasing_by
  omega

private theorem cyc3ConvFast_cubic_slack {b : ℕ} (hb : 3 ≤ b) :
    9 * (b + 1 - (b + 1) / 2 - 1) ^ 3 + 2 * b ≤ 3 * (b - 1) ^ 3 := by
  rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm2 : 2 ≤ m := by omega
    have h1 : b + 1 - (b + 1) / 2 - 1 = m := by omega
    have h2 : b - 1 = 2 * m - 1 := by omega
    rw [h1, h2]
    zify [show 1 ≤ 2 * m by omega]
    have h3 : (m : ℤ) ^ 2 * ((m : ℤ) - 2) ≥ 0 := by nlinarith
    nlinarith [sq_nonneg ((m : ℤ) - 2)]
  · have hm1 : 1 ≤ m := by omega
    have h1 : b + 1 - (b + 1) / 2 - 1 = m := by omega
    have h2 : b - 1 = 2 * m := by omega
    rw [h1, h2]
    have hcube : (2 * m) ^ 3 = 8 * m ^ 3 := by ring
    have hm3 : m ≤ m ^ 3 := by
      have hsq : m ≤ m * m := Nat.le_mul_self m
      have hp : m ^ 3 = m * m * m := by ring
      nlinarith
    nlinarith

/-- Exactness of `cyc3ConvFastM` over every field `F` of characteristic `2`. -/
theorem eval_cyc3ConvFastM {F : Type} [Field F] [DecidableEq F] (h2 : (2 : F) = 0) {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {s : ℕ} :
    ∀ (b : ℕ) (A B : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F),
      (cyc3ConvFastM hmm b A B).eval fieldOpOracle = cyc3Conv b A B := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
      intro A B
      by_cases hb : b ≤ 2
      · rw [cyc3ConvFastM, dite_eq_left hb]
        exact eval_cyc3ConvSchoolbookM hmm A B
      · rw [cyc3ConvFastM, dite_eq_right hb]
        dsimp only
        let k := (b + 1) / 2
        let d := b + 1 - k
        let K := 3 ^ k
        let D := 3 ^ d
        let step := 3 ^ (d + 1 - k)
        have hkd : k + d = b + 1 := by omega
        have hk2 : 2 ≤ k := by omega
        have hk_le : k ≤ d + 1 := by omega
        have hd_lt : d < b := by omega
        have hKD : K * D = 3 * 3 ^ b := pow3_mul_eq hkd
        have hDpos : 0 < D := pow_pos (by norm_num) d
        have hKpos : 0 < K := pow_pos (by norm_num) k
        have hstep_pow : step * 3 ^ (k - 1) = D := by
          simp only [step, D, ← pow_add]; congr 1; omega
        have hstep_le : step ≤ 3 * D := by
          have h1 : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
          nlinarith
        have hstep_mod : 1 ≤ k → step * 3 ^ (k - 1) % (3 * D) = D % (3 * D) := fun _ => by
          rw [hstep_pow]
        have hstep_mod' : 1 ≤ k → step * 3 ^ (k - 1) % (3 * D) = D := fun _ => by
          rw [hstep_pow, Nat.mod_eq_of_lt (by omega)]
        have hstep_full : step * 3 ^ k % (3 * D) = 0 := by
          have : step * 3 ^ k = 3 * D := by
            have hk_eq : k = (k - 1) + 1 := by omega
            calc step * 3 ^ k = step * (3 ^ (k - 1) * 3) := by conv_lhs => rw [hk_eq, pow_succ]
              _ = 3 * (step * 3 ^ (k - 1)) := by ring
              _ = 3 * D := by rw [hstep_pow]
          rw [this, Nat.mod_self]
        have hinv_mod : 1 ≤ k → (3 * D - step) * 3 ^ (k - 1) % (3 * D) = (2 * D) % (3 * D) := by
          intro hk1
          have h1 := hstep_mod' hk1
          have hsum : (3 * D - step) * 3 ^ (k - 1) + step * 3 ^ (k - 1) =
              3 * D * 3 ^ (k - 1) := by rw [← add_mul, Nat.sub_add_cancel hstep_le]
          have hmod0 : ((3 * D - step) * 3 ^ (k - 1) + step * 3 ^ (k - 1)) % (3 * D) = 0 := by
            rw [hsum, Nat.mul_mod_right]
          rw [Nat.add_mod, h1] at hmod0
          rw [Nat.mod_eq_of_lt (by omega : 2 * D < 3 * D)]
          have hlt : (3 * D - step) * 3 ^ (k - 1) % (3 * D) < 3 * D :=
            Nat.mod_lt _ (by omega)
          by_cases h0 : (3 * D - step) * 3 ^ (k - 1) % (3 * D) + D < 3 * D
          · rw [Nat.mod_eq_of_lt h0] at hmod0; omega
          · have hsub : (3 * D - step) * 3 ^ (k - 1) % (3 * D) + D =
                ((3 * D - step) * 3 ^ (k - 1) % (3 * D) - 2 * D) + 3 * D := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod0; omega
        have hzeta1 : 3 * D % (3 * D) = 0 := Nat.mod_self _
        have hzeta2 : 3 * (2 * D) % (3 * D) = 0 := by
          have : 3 * (2 * D) = 2 * (3 * D) := by ring
          rw [this, Nat.mul_mod_left]
        let Ac := cyc3SplitChunks hkd A
        let Bc := cyc3SplitChunks hkd B
        have hAf : (fft3WithZetaM D k step Ac).eval fieldOpOracle = dft3 d k step Ac :=
          eval_fft3WithZetaM h2 D hzeta1 k step hstep_mod Ac
        have hBf : (fft3WithZetaM D k step Bc).eval fieldOpOracle = dft3 d k step Bc :=
          eval_fft3WithZetaM h2 D hzeta1 k step hstep_mod Bc
        have hrec : ∀ r : Fin K,
            (cyc3ConvFastM hmm d (dft3 d k step Ac r) (dft3 d k step Bc r)).eval fieldOpOracle =
              dft3 d k step (cycConv3 d k Ac Bc) r := fun r => by
          rw [ih d hd_lt, ← dft3_cycConv3 h2 hstep_full Ac Bc r]
        have hCinv : (fft3WithZetaM (2 * D) k (3 * D - step)
            (dft3 d k step (cycConv3 d k Ac Bc))).eval fieldOpOracle = cycConv3 d k Ac Bc := by
          rw [eval_fft3WithZetaM h2 (2 * D) hzeta2 k (3 * D - step) hinv_mod]
          exact funext fun r => dft3_inv h2 hstep_le hstep_mod' _ r
        change ((fft3WithZetaM D k step Ac) >>= fun Af =>
          (fft3WithZetaM D k step Bc) >>= fun Bf =>
          (seqFinM fun r : Fin K => cyc3ConvFastM hmm d (Af r) (Bf r)) >>= fun Cf =>
          (fft3WithZetaM (2 * D) k (3 * D - step) Cf) >>= fun C =>
          (cyc3RecompM hkd C) >>= fun P => cyc3RedM P).eval fieldOpOracle = cyc3Conv b A B
        simp only [eval_bind, hAf, hBf, eval_seqFinM, hrec, hCinv, cyc3RecompM, eval_matAddM,
          eval_cyc3RedM]
        let eKD : Fin K × Fin D ≃ Fin (3 * 3 ^ b) :=
          { toFun := fun p => ⟨p.1.1 * D + p.2.1, by
              have h1 : (p.1.1 + 1) * D ≤ K * D := Nat.mul_le_mul_right D p.1.2
              have h2 : p.1.1 * D + D = (p.1.1 + 1) * D := by ring
              omega⟩
            invFun := fun x =>
              (⟨x.1 / D, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.2 (by rw [← hKD, mul_comm]))⟩,
               ⟨x.1 % D, Nat.mod_lt _ hDpos⟩)
            left_inv := fun p => by
              apply Prod.ext <;> apply Fin.ext <;> dsimp only
              · rw [Nat.mul_comm p.1.1 D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt p.2.2, add_zero]
              · rw [Nat.mul_comm p.1.1 D, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
            right_inv := fun x => by apply Fin.ext; dsimp only; rw [mul_comm, Nat.div_add_mod] }
        have hchunk_conv : ∀ (i j : Fin K) (w : Fin (2 * D)),
            cyc3Conv d (Ac i) (Bc j) w =
              ∑ u : Fin D, ∑ v : Fin D,
                if u.1 + v.1 = w.1 then cyc3Pad b A (eKD (i, u)) * cyc3Pad b B (eKD (j, v))
                else 0 := by
          intro i j w; rw [cyc3Conv]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
            fun u : Fin D => (⟨u.1, by have := u.2; omega⟩ : Fin (2 * D))))]
          · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
              fun v : Fin D => (⟨v.1, by have := v.2; omega⟩ : Fin (2 * D))))]
            · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
              refine Finset.sum_congr rfl fun v _ => ?_
              have hlt : u.1 + v.1 < 2 * D := by have := u.2; have := v.2; omega
              have hmod : (u.1 + v.1) % (3 * 3 ^ d) = u.1 + v.1 := Nat.mod_eq_of_lt (by omega)
              have hu2 : u.1 < 3 ^ d := u.2
              have hv2 : v.1 < 3 ^ d := v.2
              simp only [cyc3Term, hmod, Ac, Bc, cyc3SplitChunks, dite_eq_left hu2,
                dite_eq_left hv2]
              split_ifs <;> first | omega | simp [eKD, D]
            · intro v _ hvn
              have hvge : ¬ v.1 < 3 ^ d := fun hlt =>
                hvn (Finset.mem_image.mpr ⟨⟨v.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              simp [Bc, cyc3SplitChunks, hvge, cyc3Term_zero_val]
          · intro u _ hun
            have huge : ¬ u.1 < 3 ^ d := fun hlt =>
              hun (Finset.mem_image.mpr ⟨⟨u.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            exact Finset.sum_eq_zero fun v _ => by
              simp [Ac, cyc3SplitChunks, huge, cyc3Term_zero_val]
        have hP_eq : ∀ idx : Fin (3 * 3 ^ b),
            (cycConv3 d k Ac Bc
                ⟨idx.1 / 3 ^ d, Nat.div_lt_of_lt_mul
                  (lt_of_lt_of_eq idx.2 (by rw [← hKD, mul_comm]))⟩
                ⟨idx.1 % 3 ^ d, by have := Nat.mod_lt idx.1 hDpos; omega⟩ +
              cycConv3 d k Ac Bc ⟨(idx.1 / 3 ^ d + 3 ^ k - 1) % 3 ^ k, Nat.mod_lt _ hKpos⟩
                ⟨3 ^ d + idx.1 % 3 ^ d, by have := Nat.mod_lt idx.1 hDpos; omega⟩) =
            ∑ a : Fin (2 * 3 ^ b), ∑ c : Fin (2 * 3 ^ b),
              if (a.1 + c.1) % (3 * 3 ^ b) = idx.1 then A a * B c else 0 := by
          intro idx
          set r := idx.1 / D; set t := idx.1 % D
          have hr : r < K := Nat.div_lt_of_lt_mul
            (lt_of_lt_of_eq idx.2 (by rw [← hKD, mul_comm]))
          have ht : t < D := Nat.mod_lt _ hDpos
          have hidx_eq : idx.1 = r * D + t := by
            have := (Nat.div_add_mod idx.1 D).symm; simpa [r, t, mul_comm] using this
          have hrhs_pad : (∑ a : Fin (2 * 3 ^ b), ∑ c : Fin (2 * 3 ^ b),
              if (a.1 + c.1) % (3 * 3 ^ b) = idx.1 then A a * B c else 0) =
              ∑ a : Fin (3 * 3 ^ b), ∑ c : Fin (3 * 3 ^ b),
                if (a.1 + c.1) % (3 * 3 ^ b) = idx.1 then
                  cyc3Pad b A a * cyc3Pad b B c else 0 := by
            symm
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
              fun a : Fin (2 * 3 ^ b) => (⟨a.1, by have := a.2; omega⟩ : Fin (3 * 3 ^ b))))]
            · rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
                fun c : Fin (2 * 3 ^ b) => (⟨c.1, by have := c.2; omega⟩ : Fin (3 * 3 ^ b))))]
              · rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))]
                exact Finset.sum_congr rfl fun c _ => by simp [cyc3Pad, a.2, c.2]
              · intro c _ hcn
                have hcge : ¬ c.1 < 2 * 3 ^ b := fun hlt =>
                  hcn (Finset.mem_image.mpr ⟨⟨c.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                simp [cyc3Pad, hcge]
            · intro a _ han
              have hage : ¬ a.1 < 2 * 3 ^ b := fun hlt =>
                han (Finset.mem_image.mpr ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              exact Finset.sum_eq_zero fun c _ => by simp [cyc3Pad, hage]
          rw [hrhs_pad, ← eKD.sum_comp, Fintype.sum_prod_type]
          have hrhs_4 : (∑ i : Fin K, ∑ u : Fin D, ∑ c : Fin (3 * 3 ^ b),
              if ((eKD (i, u)).1 + c.1) % (3 * 3 ^ b) = idx.1 then
                cyc3Pad b A (eKD (i, u)) * cyc3Pad b B c else 0) =
              ∑ i : Fin K, ∑ j : Fin K, ∑ u : Fin D, ∑ v : Fin D,
                if ((i.1 * D + u.1) + (j.1 * D + v.1)) % (3 * 3 ^ b) = idx.1 then
                  cyc3Pad b A (eKD (i, u)) * cyc3Pad b B (eKD (j, v)) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hinner : ∀ u : Fin D,
                (∑ c : Fin (3 * 3 ^ b), if ((eKD (i, u)).1 + c.1) % (3 * 3 ^ b) = idx.1 then
                  cyc3Pad b A (eKD (i, u)) * cyc3Pad b B c else 0) =
                ∑ j : Fin K, ∑ v : Fin D,
                  if ((i.1 * D + u.1) + (j.1 * D + v.1)) % (3 * 3 ^ b) = idx.1 then
                    cyc3Pad b A (eKD (i, u)) * cyc3Pad b B (eKD (j, v)) else 0 := fun u => by
              rw [← eKD.sum_comp, Fintype.sum_prod_type]; rfl
            simp only [hinner]; exact Finset.sum_comm
          rw [hrhs_4]
          have hlhs_1 : ∀ (q0 : Fin K) (w : Fin (2 * D)),
              cycConv3 d k Ac Bc q0 w =
                ∑ i : Fin K, ∑ j : Fin K, ∑ u : Fin D, ∑ v : Fin D,
                  if (i.1 + j.1) % K = q0.1 ∧ u.1 + v.1 = w.1 then
                    cyc3Pad b A (eKD (i, u)) * cyc3Pad b B (eKD (j, v))
                  else 0 := by
            intro q0 w
            simp only [cycConv3, Finset.sum_apply, hchunk_conv]
            refine Finset.sum_congr rfl fun i _ => ?_
            let j0 : Fin K := ⟨(q0.1 + (K - i.1)) % K, Nat.mod_lt _ hKpos⟩
            have hiff : ∀ j : Fin K, (i.1 + j.1) % K = q0.1 ↔ j = j0 := by
              intro j; constructor
              · intro h; apply Fin.ext
                have h1 : (i.1 + j.1 + (K - i.1)) % K = j0.1 := by rw [← Nat.mod_add_mod, h]
                have h2 : i.1 + j.1 + (K - i.1) = j.1 + K := by have := i.2; omega
                rwa [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.2] at h1
              · intro h; subst h
                have h1 : (i.1 + (q0.1 + (K - i.1)) % K) % K =
                    (q0.1 + (i.1 + (K - i.1))) % K := by rw [Nat.add_mod_mod]; congr 1; omega
                rw [h1, show i.1 + (K - i.1) = K by have := i.2; omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt q0.2]
            rw [Finset.sum_eq_single j0]
            · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              simp [(hiff j0).mpr rfl]; rfl
            · intro j _ hj
              refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
              simp [show (i.1 + j.1) % K ≠ q0.1 from fun h => hj ((hiff j).mp h)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hlhs_1, hlhs_1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hmod_div : ∀ (a c : ℕ), c < D → (a * D + c) % (K * D) = (a % K) * D + c := by
            intro a c hc; set qa := a / K
            have hq : a = K * qa + a % K := (Nat.div_add_mod a K).symm
            have hval : a * D + c = (K * D) * qa + ((a % K) * D + c) := by
              conv_lhs => rw [hq]
              ring
            rw [hval, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by
              have h1 : (a % K + 1) * D ≤ K * D := Nat.mul_le_mul_right D (Nat.mod_lt a hKpos)
              have h2 : (a % K) * D + D = (a % K + 1) * D := by ring
              omega)]
          have hdiv_uniq : ∀ (a b' c d' : ℕ), c < D → d' < D →
              (a * D + c = b' * D + d' ↔ a = b' ∧ c = d') := by
            intro a b' c d' hc hd'; constructor
            · intro h
              have hq := congrArg (· / D) h; have hr' := congrArg (· % D) h
              rw [Nat.mul_comm a D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hc, add_zero,
                Nat.mul_comm b' D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hd', add_zero] at hq
              rw [Nat.mul_comm a D, Nat.mul_add_mod, Nat.mod_eq_of_lt hc,
                Nat.mul_comm b' D, Nat.mul_add_mod, Nat.mod_eq_of_lt hd'] at hr'
              exact ⟨hq, hr'⟩
            · rintro ⟨rfl, rfl⟩; rfl
          have hsum_val : ((i.1 * D + u.1) + (j.1 * D + v.1)) % (3 * 3 ^ b) =
              ((i.1 + j.1) * D + (u.1 + v.1)) % (K * D) := by
            rw [hKD]; congr 1; ring
          dsimp only
          rw [hsum_val]
          conv_rhs => rw [hidx_eq]
          by_cases huv : u.1 + v.1 < D
          · have hne_hi : u.1 + v.1 ≠ D + t := by omega
            simp only [hmod_div (i.1 + j.1) (u.1 + v.1) huv,
              hdiv_uniq ((i.1 + j.1) % K) r (u.1 + v.1) t huv ht]
            simp [hne_hi, r, t, K, D]
          · have hne_lo : u.1 + v.1 ≠ t := by omega
            have hrem : u.1 + v.1 - D < D := by have := u.2; have := v.2; omega
            have hrew : (i.1 + j.1) * D + (u.1 + v.1) = (i.1 + j.1 + 1) * D + (u.1 + v.1 - D) := by
              have : (i.1 + j.1 + 1) * D = (i.1 + j.1) * D + D := by ring
              omega
            simp only [hrew, hmod_div (i.1 + j.1 + 1) (u.1 + v.1 - D) hrem,
              hdiv_uniq ((i.1 + j.1 + 1) % K) r (u.1 + v.1 - D) t hrem ht]
            have hmod_prev : (i.1 + j.1) % K = (r + K - 1) % K ↔ (i.1 + j.1 + 1) % K = r := by
              constructor
              · intro h
                have h1 : (i.1 + j.1 + 1) % K = ((r + K - 1) % K + 1) % K := by
                  rw [← Nat.mod_add_mod, h]
                rw [h1, Nat.mod_add_mod,
                  Nat.sub_add_cancel (Nat.le_trans hKpos (Nat.le_add_left K r)),
                  Nat.add_mod_right, Nat.mod_eq_of_lt hr]
              · intro h
                have h1 : ((i.1 + j.1 + 1) % K + K - 1) % K = (r + K - 1) % K := by rw [h]
                have h2 : ((i.1 + j.1 + 1) % K + K - 1) % K = (i.1 + j.1) % K := by
                  have hlt := Nat.mod_lt (i.1 + j.1 + 1) hKpos
                  rw [show (i.1 + j.1 + 1) % K + K - 1 = (i.1 + j.1 + 1) % K + (K - 1) by omega,
                    Nat.mod_add_mod,
                    show i.1 + j.1 + 1 + (K - 1) = (i.1 + j.1) + K by omega, Nat.add_mod_right]
                rw [← h2, h1]
            simp [hne_lo, hmod_prev,
              show u.1 + v.1 = D + t ↔ u.1 + v.1 - D = t by omega, r, t, K, D]
        funext k'
        simp only [cyc3Red, cyc3Conv, cyc3Term]
        by_cases hk : k'.1 < 3 ^ b
        · simp only [dite_eq_left hk, ite_eq_left hk, Finset.sum_add_distrib]
          rw [hP_eq ⟨k'.1, by omega⟩, hP_eq ⟨k'.1 + 2 * 3 ^ b, by omega⟩]
        · simp only [dite_eq_right hk, ite_eq_right hk, Finset.sum_add_distrib]
          rw [hP_eq ⟨k'.1, by have := k'.2; omega⟩, hP_eq ⟨k'.1 + 3 ^ b, by have := k'.2; omega⟩]

/-- Worst-case field-operation cost of `cyc3ConvFastM`: at most
`240 * 3^b * (max 1 (b - 1))^3 * c * s^ω` for every `s ≥ 1`, `ω ≥ 2`, `c ≥ 1`. -/
theorem countQueries_cyc3ConvFastM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {s : ℕ} (hs : 1 ≤ s) :
    ∀ (b : ℕ) (A B : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F),
      ((cyc3ConvFastM hmm b A B).countQueries fieldOpOracle : ℝ) ≤
        240 * ((3 ^ b : ℕ) : ℝ) * ((max 1 (b - 1) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
  intro b
  have hsq : ((s * s : ℕ) : ℝ) ≤ c * (s : ℝ) ^ ω := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hpow : (s : ℝ) ^ (2 : ℝ) ≤ (s : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hs1 hω
    rw [Real.rpow_two] at hpow
    have hnn : 0 ≤ (s : ℝ) ^ ω := by positivity
    push_cast; nlinarith
  induction b using Nat.strong_induction_on with
  | ind b ih =>
      intro A B
      by_cases hb : b ≤ 2
      · rw [cyc3ConvFastM, dite_eq_left hb]
        have hsch := countQueries_cyc3ConvSchoolbookM_le hmm hω hc hs A B
        have h3b : ((3 ^ b : ℕ) : ℝ) ≤ 9 := by
          have : 3 ^ b ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) hb
          exact_mod_cast this
        have hmax1 : (1 : ℝ) ≤ ((max 1 (b - 1) : ℕ) : ℝ) ^ 3 :=
          one_le_pow₀ (by exact_mod_cast le_max_left 1 (b - 1))
        have hnn : 0 ≤ ((3 ^ b : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) := by positivity
        calc ((cyc3ConvSchoolbookM hmm A B).countQueries fieldOpOracle : ℝ)
            ≤ 12 * ((3 ^ b : ℕ) : ℝ) ^ 2 * (c * (s : ℝ) ^ ω) := hsch
          _ ≤ 108 * ((3 ^ b : ℕ) : ℝ) * 1 * (c * (s : ℝ) ^ ω) := by nlinarith
          _ ≤ 240 * ((3 ^ b : ℕ) : ℝ) * ((max 1 (b - 1) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
              nlinarith
      · rw [cyc3ConvFastM, dite_eq_right hb]; dsimp only
        let k := (b + 1) / 2; let d := b + 1 - k; let K := 3 ^ k; let D := 3 ^ d
        have hkd : k + d = b + 1 := by omega
        have hd_lt : d < b := by omega
        have hKD : K * D = 3 * 3 ^ b := pow3_mul_eq hkd
        have hKD_R : ((K : ℕ) : ℝ) * ((D : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) := by exact_mod_cast hKD
        simp only [countQueries_eq_cost_one, cost_bind, cost_seqFinM]
        have hc_fft : ∀ (zeta step' : ℕ) (X : Fin K → Fin (2 * D) → Matrix (Fin s) (Fin s) F),
            (fft3WithZetaM zeta k step' X).cost fieldOpOracle (fun _ => (1 : ℕ)) ≤
              48 * b * 3 ^ b * (s * s) := fun zeta step' X => by
          have h1 := countQueries_fft3WithZetaM_le zeta k step' X
          calc _ ≤ 24 * k * (K * D) * (s * s) := by
                simpa [countQueries_eq_cost_one, K, D, mul_assoc] using h1
            _ = 24 * (3 * k) * 3 ^ b * (s * s) := by rw [hKD]; ring
            _ ≤ 24 * (2 * b) * 3 ^ b * (s * s) := by
                have h3k : 3 * k ≤ 2 * b := by omega
                simpa [mul_assoc] using
                  Nat.mul_le_mul_right (3 ^ b * (s * s)) (Nat.mul_le_mul_left 24 h3k)
            _ = 48 * b * 3 ^ b * (s * s) := by ring
        have hc_rec : ∀ (Af Bf : Fin K → Fin (2 * D) → Matrix (Fin s) (Fin s) F),
            (((∑ r : Fin K, (cyc3ConvFastM hmm d (Af r) (Bf r)).cost fieldOpOracle
                (fun _ => (1 : ℕ))) : ℕ) : ℝ) ≤
              720 * ((3 ^ b : ℕ) : ℝ) * ((max 1 (d - 1) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
          intro Af Bf; rw [Nat.cast_sum]
          calc _ ≤ ∑ _r : Fin K,
                240 * ((D : ℕ) : ℝ) * ((max 1 (d - 1) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) :=
                Finset.sum_le_sum fun r _ => ih d hd_lt (Af r) (Bf r)
            _ = 720 * ((3 ^ b : ℕ) : ℝ) * ((max 1 (d - 1) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have := hKD_R; linear_combination
                  240 * ((max 1 (d - 1) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) * this
        have hslack_nat : 9 * (max 1 (d - 1)) ^ 3 + 2 * b ≤ 3 * (max 1 (b - 1)) ^ 3 := by
          rw [show max 1 (d - 1) = b + 1 - (b + 1) / 2 - 1 by omega,
            show max 1 (b - 1) = b - 1 by omega]
          exact cyc3ConvFast_cubic_slack (by omega)
        have hslack_R : 9 * ((max 1 (d - 1) : ℕ) : ℝ) ^ 3 + 2 * (b : ℝ) ≤
            3 * ((max 1 (b - 1) : ℕ) : ℝ) ^ 3 := by exact_mod_cast hslack_nat
        have htot_over : ((144 * b * 3 ^ b * (s * s) + 5 * 3 ^ b * (s * s) : ℕ) : ℝ) ≤
            160 * (b : ℝ) * ((3 ^ b : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) := by
          have hb3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 3 ≤ b)
          rw [show ((144 * b * 3 ^ b * (s * s) + 5 * 3 ^ b * (s * s) : ℕ) : ℝ) =
              (144 * (b : ℝ) + 5) * ((3 ^ b : ℕ) : ℝ) * ((s * s : ℕ) : ℝ) by push_cast; ring]
          have h1 := mul_le_mul_of_nonneg_left hsq
            (show 0 ≤ (144 * (b : ℝ) + 5) * ((3 ^ b : ℕ) : ℝ) by positivity)
          nlinarith [show 0 ≤ ((3 ^ b : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) by positivity]
        have hstep : ∀ {a₁ a₂ a₃ a₄ a₅ r : ℕ},
            a₁ ≤ 48 * b * 3 ^ b * (s * s) → a₂ ≤ 48 * b * 3 ^ b * (s * s) →
            (r : ℝ) ≤ 720 * ((3 ^ b : ℕ) : ℝ) * ((max 1 (d - 1) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) →
            a₃ ≤ 48 * b * 3 ^ b * (s * s) → a₄ = 3 * 3 ^ b * (s * s) → a₅ = 2 * 3 ^ b * (s * s) →
            ((a₁ + (a₂ + (r + (a₃ + (a₄ + a₅)))) : ℕ) : ℝ) ≤
              240 * ((3 ^ b : ℕ) : ℝ) * ((max 1 (b - 1) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
          intro a₁ a₂ a₃ a₄ a₅ r h1 h2 hr h3 h4 h5
          have hover : ((a₁ + a₂ + a₃ + a₄ + a₅ : ℕ) : ℝ) ≤
              160 * (b : ℝ) * ((3 ^ b : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) :=
            (Nat.cast_le.mpr (by linarith :
              a₁ + a₂ + a₃ + a₄ + a₅ ≤ 144 * b * 3 ^ b * (s * s) + 5 * 3 ^ b * (s * s))).trans
              htot_over
          have hmul := mul_le_mul_of_nonneg_left hslack_R
            (show 0 ≤ 80 * ((3 ^ b : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) by positivity)
          rw [show ((a₁ + (a₂ + (r + (a₃ + (a₄ + a₅)))) : ℕ) : ℝ) =
              ((a₁ + a₂ + a₃ + a₄ + a₅ : ℕ) : ℝ) + (r : ℝ) by push_cast; ring]; linarith
        exact hstep (hc_fft D (3 ^ (d + 1 - k)) _) (hc_fft D (3 ^ (d + 1 - k)) _) (hc_rec _ _)
          (hc_fft (2 * D) (3 * D - 3 ^ (d + 1 - k)) _)
          (by simpa only [countQueries_eq_cost_one] using countQueries_cyc3RecompM hkd _)
          (by simpa only [countQueries_eq_cost_one] using countQueries_cyc3RedM _)

end Papers.arxiv_2607_05800
