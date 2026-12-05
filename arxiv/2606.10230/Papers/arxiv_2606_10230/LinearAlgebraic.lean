module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzam Nosrati, Nicolás Borrajo, Antonio
   Fernández Anta, Vincenzo Mancuso, "Variational Approach for Uniform Quantum Permutation
   Generators", arXiv:2606.10230, https://arxiv.org/abs/2606.10230. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10230/README.md.
-/

public import Papers.arxiv_2606_10230.LinearTopology
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Yang–Baxter Braid Algebra and Fisher–Yates Induction (`arXiv:2606.10230`)

Algebraic engine supporting the unconditional proof of Conjecture 1 and Observation 1
(`main.tex:276-305`) in `Papers.arxiv_2606_10230.LinearUniformity`:

- `adjSwapAlg n i m`: random adjacent-swap operator `(1 / m) · 1 + (1 - 1 / m) · s_i` in `ℝ[S_n]`.
- `adjSwapAlg_braid`: probabilistic Yang–Baxter (braid) identity
  `T_i(1/a) · T_{i+1}(1/(a + c - 1)) · T_i(1/c) = T_{i+1}(1/c) · T_i(1/(a + c - 1)) · T_{i+1}(1/a)`.
- `wireProd`, `IsReducedFrom`, `wireProd_eq_of_perm_comm`: topological-sort commutation
  invariance for wire-distance weighted products along reduced words.
- `upwardSweep`, `wireProd_sweep_snoc`, `wireProd_sweep_append_shift`: braid-slide reduction
  pulling a shifted reduced subword left past an upward sweep `[n - 1, …, 0]`.
- `embedPerm`, `embedAlg`, `prefixUniformAlg`, `fyProd`, `fyProd_mul_prefixUniformAlg_eq_succ`,
  and `wireProd_sweep_revPerm_eq_fyProd`: right-coset Fisher–Yates induction proving
  `T_n · U_{n-1} = U_n` in `ℝ[S_n]`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_10230

open Finset

/-! ### Probabilistic Yang–Baxter (braid) identity in `ℝ[S_n]` -/

/-- Random adjacent-swap operator `T_i(1/m) = (1/m) · 1 + (1 - 1/m) · s_i` in `ℝ[S_n]`. -/
noncomputable def adjSwapAlg (n : ℕ) (i : Fin (n - 1)) (m : ℝ) :
    MonoidAlgebra ℝ (Equiv.Perm (Fin n)) :=
  pairSwapAlg ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (1 - m⁻¹)

/-- Explicit formula for `adjSwapAlg n i m`. -/
theorem adjSwapAlg_eq (n : ℕ) (i : Fin (n - 1)) (m : ℝ) :
    adjSwapAlg n i m =
      MonoidAlgebra.single (1 : Equiv.Perm (Fin n)) m⁻¹ +
        MonoidAlgebra.single (adjSwap n i) (1 - m⁻¹) := by
  unfold adjSwapAlg
  rw [pairSwapAlg_eq, adjSwap_eq]
  simp

/-- Distant random adjacent swaps (`|i - j| ≥ 2`) commute in `ℝ[S_n]`. -/
theorem adjSwapAlg_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) (a b : ℝ) :
    adjSwapAlg n i a * adjSwapAlg n j b = adjSwapAlg n j b * adjSwapAlg n i a := by
  simp only [adjSwapAlg_eq, add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul, mul_one,
    adjSwap_comm h]
  have hmul : ∀ (x y : ℝ), x * y = y * x := mul_comm
  rw [hmul a⁻¹ b⁻¹, hmul a⁻¹ (1 - b⁻¹), hmul (1 - a⁻¹) b⁻¹, hmul (1 - a⁻¹) (1 - b⁻¹)]
  abel

/-- **Probabilistic Yang–Baxter (braid) identity**:
`T_i(1/a) · T_{i+1}(1/(a + c - 1)) · T_i(1/c) = T_{i+1}(1/c) · T_i(1/(a + c - 1)) · T_{i+1}(1/a)`
for all nonzero `a`, `c`, and `a + c - 1`. -/
theorem adjSwapAlg_braid {n : ℕ} (i : Fin (n - 1)) (hi : i.1 + 1 < n - 1)
    {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hac : a + c - 1 ≠ 0) :
    adjSwapAlg n i a * adjSwapAlg n ⟨i.1 + 1, hi⟩ (a + c - 1) * adjSwapAlg n i c =
      adjSwapAlg n ⟨i.1 + 1, hi⟩ c * adjSwapAlg n i (a + c - 1) *
        adjSwapAlg n ⟨i.1 + 1, hi⟩ a := by
  let s₁ := adjSwap n i
  let s₂ := adjSwap n ⟨i.1 + 1, hi⟩
  let b := a + c - 1
  have hs11 : s₁ * s₁ = 1 := adjSwap_mul_self n i
  have hs22 : s₂ * s₂ = 1 := adjSwap_mul_self n ⟨i.1 + 1, hi⟩
  have hbr : s₁ * s₂ * s₁ = s₂ * s₁ * s₂ := adjSwap_braid i hi
  have hcoeff1 : a⁻¹ * b⁻¹ * c⁻¹ + (1 - a⁻¹) * b⁻¹ * (1 - c⁻¹) =
      c⁻¹ * b⁻¹ * a⁻¹ + (1 - c⁻¹) * b⁻¹ * (1 - a⁻¹) := by ring
  have hcoeff_s1 : a⁻¹ * b⁻¹ * (1 - c⁻¹) + (1 - a⁻¹) * b⁻¹ * c⁻¹ =
      c⁻¹ * (1 - b⁻¹) * a⁻¹ := by
    dsimp [b]; field_simp; ring
  have hcoeff_s2 : a⁻¹ * (1 - b⁻¹) * c⁻¹ =
      c⁻¹ * b⁻¹ * (1 - a⁻¹) + (1 - c⁻¹) * b⁻¹ * a⁻¹ := by
    dsimp [b]; field_simp; ring
  have hcoeff_s12 : (1 - a⁻¹) * (1 - b⁻¹) * c⁻¹ = c⁻¹ * (1 - b⁻¹) * (1 - a⁻¹) := by ring
  have hcoeff_s21 : a⁻¹ * (1 - b⁻¹) * (1 - c⁻¹) = (1 - c⁻¹) * (1 - b⁻¹) * a⁻¹ := by ring
  have hcoeff_121 : (1 - a⁻¹) * (1 - b⁻¹) * (1 - c⁻¹) =
      (1 - c⁻¹) * (1 - b⁻¹) * (1 - a⁻¹) := by ring
  simp only [adjSwapAlg_eq]
  change (MonoidAlgebra.single 1 a⁻¹ + MonoidAlgebra.single s₁ (1 - a⁻¹)) *
      (MonoidAlgebra.single 1 b⁻¹ + MonoidAlgebra.single s₂ (1 - b⁻¹)) *
      (MonoidAlgebra.single 1 c⁻¹ + MonoidAlgebra.single s₁ (1 - c⁻¹)) =
    (MonoidAlgebra.single 1 c⁻¹ + MonoidAlgebra.single s₂ (1 - c⁻¹)) *
      (MonoidAlgebra.single 1 b⁻¹ + MonoidAlgebra.single s₁ (1 - b⁻¹)) *
      (MonoidAlgebra.single 1 a⁻¹ + MonoidAlgebra.single s₂ (1 - a⁻¹))
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul, mul_one, hs11, hs22]
  have h1 : ∀ (g : Equiv.Perm (Fin n)) (x y : ℝ),
      MonoidAlgebra.single g x + MonoidAlgebra.single g y = MonoidAlgebra.single g (x + y) :=
    fun g x y => (MonoidAlgebra.single_add g x y).symm
  calc
    MonoidAlgebra.single (1 : Equiv.Perm (Fin n)) (a⁻¹ * b⁻¹ * c⁻¹) +
        MonoidAlgebra.single s₁ ((1 - a⁻¹) * b⁻¹ * c⁻¹) +
        (MonoidAlgebra.single s₂ (a⁻¹ * (1 - b⁻¹) * c⁻¹) +
          MonoidAlgebra.single (s₁ * s₂) ((1 - a⁻¹) * (1 - b⁻¹) * c⁻¹)) +
        (MonoidAlgebra.single s₁ (a⁻¹ * b⁻¹ * (1 - c⁻¹)) +
          MonoidAlgebra.single 1 ((1 - a⁻¹) * b⁻¹ * (1 - c⁻¹)) +
          (MonoidAlgebra.single (s₂ * s₁) (a⁻¹ * (1 - b⁻¹) * (1 - c⁻¹)) +
            MonoidAlgebra.single (s₁ * s₂ * s₁) ((1 - a⁻¹) * (1 - b⁻¹) * (1 - c⁻¹))))
      = (MonoidAlgebra.single 1 (a⁻¹ * b⁻¹ * c⁻¹) +
          MonoidAlgebra.single 1 ((1 - a⁻¹) * b⁻¹ * (1 - c⁻¹))) +
        (MonoidAlgebra.single s₁ (a⁻¹ * b⁻¹ * (1 - c⁻¹)) +
          MonoidAlgebra.single s₁ ((1 - a⁻¹) * b⁻¹ * c⁻¹)) +
        MonoidAlgebra.single s₂ (a⁻¹ * (1 - b⁻¹) * c⁻¹) +
        MonoidAlgebra.single (s₁ * s₂) ((1 - a⁻¹) * (1 - b⁻¹) * c⁻¹) +
        MonoidAlgebra.single (s₂ * s₁) (a⁻¹ * (1 - b⁻¹) * (1 - c⁻¹)) +
        MonoidAlgebra.single (s₁ * s₂ * s₁) ((1 - a⁻¹) * (1 - b⁻¹) * (1 - c⁻¹)) := by abel
    _ = MonoidAlgebra.single 1 (c⁻¹ * b⁻¹ * a⁻¹ + (1 - c⁻¹) * b⁻¹ * (1 - a⁻¹)) +
        MonoidAlgebra.single s₁ (c⁻¹ * (1 - b⁻¹) * a⁻¹) +
        MonoidAlgebra.single s₂ (c⁻¹ * b⁻¹ * (1 - a⁻¹) + (1 - c⁻¹) * b⁻¹ * a⁻¹) +
        MonoidAlgebra.single (s₁ * s₂) (c⁻¹ * (1 - b⁻¹) * (1 - a⁻¹)) +
        MonoidAlgebra.single (s₂ * s₁) ((1 - c⁻¹) * (1 - b⁻¹) * a⁻¹) +
        MonoidAlgebra.single (s₂ * s₁ * s₂) ((1 - c⁻¹) * (1 - b⁻¹) * (1 - a⁻¹)) := by
        rw [h1, h1, hcoeff1, hcoeff_s1, hcoeff_s2, hcoeff_s12, hcoeff_s21, hcoeff_121, hbr]
    _ = MonoidAlgebra.single 1 (c⁻¹ * b⁻¹ * a⁻¹) +
        MonoidAlgebra.single s₂ ((1 - c⁻¹) * b⁻¹ * a⁻¹) +
        (MonoidAlgebra.single s₁ (c⁻¹ * (1 - b⁻¹) * a⁻¹) +
          MonoidAlgebra.single (s₂ * s₁) ((1 - c⁻¹) * (1 - b⁻¹) * a⁻¹)) +
        (MonoidAlgebra.single s₂ (c⁻¹ * b⁻¹ * (1 - a⁻¹)) +
          MonoidAlgebra.single 1 ((1 - c⁻¹) * b⁻¹ * (1 - a⁻¹)) +
          (MonoidAlgebra.single (s₁ * s₂) (c⁻¹ * (1 - b⁻¹) * (1 - a⁻¹)) +
            MonoidAlgebra.single (s₂ * s₁ * s₂) ((1 - c⁻¹) * (1 - b⁻¹) * (1 - a⁻¹)))) := by
        rw [← h1, ← h1]; abel

/-! ### Wire-weighted products, commutation equivalence, and sweep-slide lemma -/

/-- Wire-distance weighted product in `ℝ[S_n]` along a list of adjacent swap positions `L`
starting from wire-label permutation `w : Equiv.Perm (Fin n)` (earlier gates act first,
multiplying on the right). -/
noncomputable def wireProd {n : ℕ} (w : Equiv.Perm (Fin n)) :
    List (Fin (n - 1)) → MonoidAlgebra ℝ (Equiv.Perm (Fin n))
  | [] => 1
  | i :: rest =>
    wireProd (w * adjSwap n i) rest *
      adjSwapAlg n i (((w ⟨i.1 + 1, by omega⟩).1 : ℝ) - ((w ⟨i.1, by omega⟩).1 : ℝ) + 1)

/-- Empty-list value of `wireProd`. -/
@[simp] theorem wireProd_nil {n : ℕ} (w : Equiv.Perm (Fin n)) : wireProd w [] = 1 := by
  rfl

/-- Cons step of `wireProd`. -/
@[simp] theorem wireProd_cons {n : ℕ} (w : Equiv.Perm (Fin n))
    (i : Fin (n - 1)) (rest : List (Fin (n - 1))) :
    wireProd w (i :: rest) =
      wireProd (w * adjSwap n i) rest *
        adjSwapAlg n i (((w ⟨i.1 + 1, by omega⟩).1 : ℝ) - ((w ⟨i.1, by omega⟩).1 : ℝ) + 1) := by
  rfl

/-- Reducedness predicate: every step in `L` crosses a pair of wire labels in strictly increasing
order `w i < w (i + 1)`. -/
def IsReducedFrom {n : ℕ} (w : Equiv.Perm (Fin n)) : List (Fin (n - 1)) → Prop
  | [] => True
  | i :: rest =>
    (w ⟨i.1, by omega⟩).1 < (w ⟨i.1 + 1, by omega⟩).1 ∧ IsReducedFrom (w * adjSwap n i) rest

/-- Empty-list value of `IsReducedFrom`. -/
@[simp] theorem isReducedFrom_nil {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsReducedFrom w [] := by
  trivial

/-- Cons step of `IsReducedFrom`. -/
theorem isReducedFrom_cons {n : ℕ} (w : Equiv.Perm (Fin n))
    (i : Fin (n - 1)) (rest : List (Fin (n - 1))) :
    IsReducedFrom w (i :: rest) ↔
      (w ⟨i.1, by omega⟩).1 < (w ⟨i.1 + 1, by omega⟩).1 ∧
        IsReducedFrom (w * adjSwap n i) rest := by
  rfl

/-- `wireProd` splits across list concatenation. -/
theorem wireProd_append {n : ℕ} (w : Equiv.Perm (Fin n)) (L₁ L₂ : List (Fin (n - 1))) :
    wireProd w (L₁ ++ L₂) = wireProd (w * listAdjPerm L₁) L₂ * wireProd w L₁ := by
  induction L₁ generalizing w with
  | nil => simp [wireProd, listAdjPerm_nil]
  | cons i rest ih =>
    simp only [List.cons_append, wireProd, listAdjPerm_cons]
    rw [ih (w * adjSwap n i), mul_assoc]
    congr 2

/-- `IsReducedFrom` splits across list concatenation. -/
theorem isReducedFrom_append {n : ℕ} (w : Equiv.Perm (Fin n)) (L₁ L₂ : List (Fin (n - 1))) :
    IsReducedFrom w (L₁ ++ L₂) ↔
      IsReducedFrom w L₁ ∧ IsReducedFrom (w * listAdjPerm L₁) L₂ := by
  induction L₁ generalizing w with
  | nil => simp [IsReducedFrom, listAdjPerm_nil]
  | cons i rest ih =>
    simp only [List.cons_append, IsReducedFrom, listAdjPerm_cons, ih, mul_assoc, and_assoc]

/-- Swapping two distant adjacent gates (`|i - j| ≥ 2`) preserves both `IsReducedFrom` and
`wireProd`. -/
theorem wireProd_comm_step {n : ℕ} (w : Equiv.Perm (Fin n)) {i j : Fin (n - 1)}
    (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) (rest : List (Fin (n - 1))) :
    (IsReducedFrom w (i :: j :: rest) ↔ IsReducedFrom w (j :: i :: rest)) ∧
      wireProd w (i :: j :: rest) = wireProd w (j :: i :: rest) := by
  have hi_j0 : adjSwap n i ⟨j.1, by omega⟩ = ⟨j.1, by omega⟩ := by
    apply Fin.ext; rw [adjSwap_apply]; split_ifs <;> dsimp at * <;> omega
  have hi_j1 : adjSwap n i ⟨j.1 + 1, by omega⟩ = ⟨j.1 + 1, by omega⟩ := by
    apply Fin.ext; rw [adjSwap_apply]; split_ifs <;> dsimp at * <;> omega
  have hj_i0 : adjSwap n j ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ := by
    apply Fin.ext; rw [adjSwap_apply]; split_ifs <;> dsimp at * <;> omega
  have hj_i1 : adjSwap n j ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by
    apply Fin.ext; rw [adjSwap_apply]; split_ifs <;> dsimp at * <;> omega
  have hw_comm : w * adjSwap n i * adjSwap n j = w * adjSwap n j * adjSwap n i := by
    rw [mul_assoc, adjSwap_comm h, ← mul_assoc]
  constructor
  · simp only [IsReducedFrom, Equiv.Perm.mul_apply, hi_j0, hi_j1, hj_i0, hj_i1, hw_comm]
    tauto
  · simp only [wireProd, Equiv.Perm.mul_apply, hi_j0, hi_j1, hj_i0, hj_i1, hw_comm, mul_assoc]
    rw [adjSwapAlg_comm h]

/-- Braid move `(i, i + 1, i) ↔ (i + 1, i, i + 1)` preserves `IsReducedFrom` and `wireProd`. -/
theorem wireProd_braid_step {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    (hi : i.1 + 1 < n - 1) (rest : List (Fin (n - 1)))
    (hred : IsReducedFrom w (i :: ⟨i.1 + 1, hi⟩ :: i :: rest)) :
    IsReducedFrom w (⟨i.1 + 1, hi⟩ :: i :: ⟨i.1 + 1, hi⟩ :: rest) ∧
      wireProd w (i :: ⟨i.1 + 1, hi⟩ :: i :: rest) =
        wireProd w (⟨i.1 + 1, hi⟩ :: i :: ⟨i.1 + 1, hi⟩ :: rest) := by
  let j : Fin (n - 1) := ⟨i.1 + 1, hi⟩
  let x₀ : Fin n := ⟨i.1, by omega⟩
  let x₁ : Fin n := ⟨i.1 + 1, by omega⟩
  let x₂ : Fin n := ⟨i.1 + 2, by omega⟩
  have hi0 : adjSwap n i x₀ = x₁ := Fin.ext (by rw [adjSwap_apply]; simp [x₀, x₁])
  have hi1 : adjSwap n i x₁ = x₀ := Fin.ext (by rw [adjSwap_apply]; simp [x₀, x₁])
  have hi2 : adjSwap n i x₂ = x₂ :=
    Fin.ext (by rw [adjSwap_apply]; dsimp [x₂]; split_ifs <;> omega)
  have hj0 : adjSwap n j x₀ = x₀ :=
    Fin.ext (by rw [adjSwap_apply]; dsimp [j, x₀]; split_ifs <;> omega)
  have hj1 : adjSwap n j x₁ = x₂ := Fin.ext (by rw [adjSwap_apply]; simp [j, x₁, x₂])
  have hj2 : adjSwap n j x₂ = x₁ := Fin.ext (by rw [adjSwap_apply]; simp [j, x₁, x₂])
  have hbr : w * adjSwap n i * adjSwap n j * adjSwap n i =
      w * adjSwap n j * adjSwap n i * adjSwap n j := by
    calc
      w * adjSwap n i * adjSwap n j * adjSwap n i
        = w * (adjSwap n i * adjSwap n j * adjSwap n i) := by simp [mul_assoc]
      _ = w * (adjSwap n j * adjSwap n i * adjSwap n j) := by rw [adjSwap_braid i hi]
      _ = w * adjSwap n j * adjSwap n i * adjSwap n j := by simp [mul_assoc]
  change IsReducedFrom w (i :: j :: i :: rest) at hred
  simp only [IsReducedFrom, Equiv.Perm.mul_apply] at hred
  change (w x₀).1 < (w x₁).1 ∧ (w (adjSwap n i x₁)).1 < (w (adjSwap n i x₂)).1 ∧
    (w (adjSwap n i (adjSwap n j x₀))).1 < (w (adjSwap n i (adjSwap n j x₁))).1 ∧
    IsReducedFrom (w * adjSwap n i * adjSwap n j * adjSwap n i) rest at hred
  rw [hi1, hi2, hj0, hj1, hi0, hi2] at hred
  rcases hred with ⟨hab, hac, hbc, hrest⟩
  constructor
  · change (w x₁).1 < (w x₂).1 ∧ (w (adjSwap n j x₀)).1 < (w (adjSwap n j x₁)).1 ∧
      (w (adjSwap n j (adjSwap n i x₁))).1 < (w (adjSwap n j (adjSwap n i x₂))).1 ∧
      IsReducedFrom (w * adjSwap n j * adjSwap n i * adjSwap n j) rest
    rw [hj0, hj1, hi1, hi2, hj0, hj2, ← hbr]
    exact ⟨hbc, hac, hab, hrest⟩
  · change wireProd (w * adjSwap n i * adjSwap n j * adjSwap n i) rest *
        adjSwapAlg n i (((w (adjSwap n i (adjSwap n j x₁))).1 : ℝ) -
          ((w (adjSwap n i (adjSwap n j x₀))).1 : ℝ) + 1) *
        adjSwapAlg n j (((w (adjSwap n i x₂)).1 : ℝ) -
          ((w (adjSwap n i x₁)).1 : ℝ) + 1) *
        adjSwapAlg n i (((w x₁).1 : ℝ) - ((w x₀).1 : ℝ) + 1) =
      wireProd (w * adjSwap n j * adjSwap n i * adjSwap n j) rest *
        adjSwapAlg n j (((w (adjSwap n j (adjSwap n i x₂))).1 : ℝ) -
          ((w (adjSwap n j (adjSwap n i x₁))).1 : ℝ) + 1) *
        adjSwapAlg n i (((w (adjSwap n j x₁)).1 : ℝ) -
          ((w (adjSwap n j x₀)).1 : ℝ) + 1) *
        adjSwapAlg n j (((w x₂).1 : ℝ) - ((w x₁).1 : ℝ) + 1)
    rw [hi1, hi2, hj0, hj1, hj2, hi0, hi2, hbr]
    set A : ℝ := ((w x₂).1 : ℝ) - ((w x₁).1 : ℝ) + 1
    set C : ℝ := ((w x₁).1 : ℝ) - ((w x₀).1 : ℝ) + 1
    have hB : ((w x₂).1 : ℝ) - ((w x₀).1 : ℝ) + 1 = A + C - 1 := by dsimp [A, C]; ring
    have hA_pos : 0 < A := by
      have : ((w x₁).1 : ℝ) < ((w x₂).1 : ℝ) := by exact_mod_cast hbc
      dsimp [A]; linarith
    have hC_pos : 0 < C := by
      have : ((w x₀).1 : ℝ) < ((w x₁).1 : ℝ) := by exact_mod_cast hab
      dsimp [C]; linarith
    have hAC_pos : 0 < A + C - 1 := by
      have : ((w x₀).1 : ℝ) < ((w x₂).1 : ℝ) := by exact_mod_cast hac
      rw [← hB]; linarith
    rw [hB, mul_assoc _ (adjSwapAlg n i A), mul_assoc _ (adjSwapAlg n i A * _),
      adjSwapAlg_braid i hi (ne_of_gt hA_pos) (ne_of_gt hC_pos) (ne_of_gt hAC_pos)]
    simp only [j, mul_assoc]

/-- Commuting a single gate `x` left across a prefix `P` when every gate in `P` has distance
`≥ 2` from `x`. -/
private theorem wireProd_comm_prefix {n : ℕ} (w : Equiv.Perm (Fin n))
    (P : List (Fin (n - 1))) (x : Fin (n - 1)) (Q : List (Fin (n - 1)))
    (hP : ∀ a ∈ P, a.1 + 1 < x.1 ∨ x.1 + 1 < a.1) :
    (IsReducedFrom w (P ++ x :: Q) ↔ IsReducedFrom w (x :: (P ++ Q))) ∧
      wireProd w (P ++ x :: Q) = wireProd w (x :: (P ++ Q)) := by
  induction P generalizing w with
  | nil => simp
  | cons a rest ih =>
    have hax := hP a List.mem_cons_self
    have hrest := ih (w * adjSwap n a) (fun b hb => hP b (List.mem_cons_of_mem a hb))
    have hstep := wireProd_comm_step w hax (rest ++ Q)
    constructor
    · simp only [List.cons_append, IsReducedFrom]
      constructor
      · intro ⟨ha, hr⟩
        exact hstep.1.mp ⟨ha, hrest.1.mp hr⟩
      · intro h
        obtain ⟨ha, hr⟩ := hstep.1.mpr h
        exact ⟨ha, hrest.1.mpr hr⟩
    · simp only [List.cons_append, wireProd]
      rw [hrest.2]
      exact hstep.2

/-- **General topological-sort commutation equivalence**: if two lists `G₁`, `G₂` are permutations
of one another and every inverted pair `(a, b)` (appearing as `a` before `b` in `G₁` and `b`
before `a` in `G₂`) has `|row a - row b| ≥ 2`, then `G₁` and `G₂` yield the exact same
`wireProd`. -/
theorem wireProd_eq_of_perm_comm {n : ℕ} {α : Type*}
    (row : α → Fin (n - 1))
    (G₁ G₂ : List α) (hperm : G₁.Perm G₂) (hnodup : G₁.Nodup)
    (hinv : ∀ a b : α,
      (∃ P Q R, G₁ = P ++ a :: Q ++ b :: R) →
      (∃ P' Q' R', G₂ = P' ++ b :: Q' ++ a :: R') →
      (row a).1 + 1 < (row b).1 ∨ (row b).1 + 1 < (row a).1)
    (w : Equiv.Perm (Fin n)) (hred : IsReducedFrom w (G₁.map row)) :
    IsReducedFrom w (G₂.map row) ∧ wireProd w (G₁.map row) = wireProd w (G₂.map row) := by
  induction G₂ generalizing G₁ w with
  | nil =>
    have h1 : G₁ = [] := List.perm_nil.mp hperm
    subst h1
    exact ⟨hred, rfl⟩
  | cons x G₂' ih =>
    have hx_mem : x ∈ G₁ := hperm.symm.subset List.mem_cons_self
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem hx_mem
    have hP_dist : ∀ a ∈ P, (row a).1 + 1 < (row x).1 ∨ (row x).1 + 1 < (row a).1 := by
      intro a ha
      obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem ha
      have ha_ne_x : a ≠ x := by
        have hnd := List.nodup_append.mp hnodup
        intro h
        subst h
        exact hnd.2.2 a (by simp) a List.mem_cons_self rfl
      have ha_in_G₂' : a ∈ G₂' := by
        have hmem : a ∈ x :: G₂' := hperm.subset (by simp)
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact absurd rfl ha_ne_x
        · exact hmem'
      obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem ha_in_G₂'
      exact hinv a x ⟨P₁, P₂, Q, by simp [List.append_assoc]⟩
        ⟨[], Q₁, Q₂, by simp⟩
    have hcomm := wireProd_comm_prefix w (P.map row) (row x) (Q.map row) (by
      intro r hr
      simp only [List.mem_map] at hr
      rcases hr with ⟨a, ha, rfl⟩
      exact hP_dist a ha)
    rw [List.map_append, List.map_cons] at hred
    have hred' : IsReducedFrom w (row x :: ((P ++ Q).map row)) := by
      simpa [List.map_append] using hcomm.1.mp hred
    have hperm' : (P ++ Q).Perm G₂' := by
      have h1 : (P ++ x :: Q).Perm (x :: (P ++ Q)) := List.perm_middle
      exact (List.perm_cons x).mp (h1.symm.trans hperm)
    have hnodup' : (P ++ Q).Nodup := by
      have h1 := List.nodup_append.mp hnodup
      have h2 := List.nodup_cons.mp h1.2.1
      rw [List.nodup_append]
      exact ⟨h1.1, h2.2, fun a ha b hb => h1.2.2 a ha b (List.mem_cons_of_mem x hb)⟩
    have hinv' : ∀ a b : α,
        (∃ P₁ Q₁ R₁, P ++ Q = P₁ ++ a :: Q₁ ++ b :: R₁) →
        (∃ P₂ Q₂ R₂, G₂' = P₂ ++ b :: Q₂ ++ a :: R₂) →
        (row a).1 + 1 < (row b).1 ∨ (row b).1 + 1 < (row a).1 := by
      intro a b hab1 hab2
      rcases hab2 with ⟨P₂, Q₂, R₂, hG2'⟩
      have h2 : ∃ P' Q' R', x :: G₂' = P' ++ b :: Q' ++ a :: R' :=
        ⟨x :: P₂, Q₂, R₂, by simp [hG2']⟩
      rcases hab1 with ⟨P₁, Q₁, R₁, hPQ⟩
      have h1 : ∃ P' Q' R', P ++ x :: Q = P' ++ a :: Q' ++ b :: R' := by
        have hlen : P.length ≤ P₁.length ∨ P₁.length < P.length := le_or_gt P.length P₁.length
        rcases hlen with hle | hlt
        · have hpre : List.IsPrefix P P₁ := by
            have ht := congrArg (List.take P.length) hPQ
            rw [List.append_assoc, List.take_left, List.take_append_of_le_length hle] at ht
            exact ⟨P₁.drop P.length, by
              conv_lhs => arg 1; rw [ht]
              exact List.take_append_drop P.length P₁⟩
          obtain ⟨T, rfl⟩ := hpre
          have hQ : Q = T ++ a :: Q₁ ++ b :: R₁ := by
            have hPQ' := hPQ
            simp only [List.append_assoc] at hPQ' ⊢
            exact List.append_cancel_left hPQ'
          exact ⟨P ++ x :: T, Q₁, R₁, by simp [hQ, List.append_assoc]⟩
        · have hpre : List.IsPrefix (P₁ ++ [a]) P := by
            have hle1 : P₁.length + 1 ≤ P.length := hlt
            have ht := congrArg (List.take (P₁.length + 1)) hPQ
            rw [List.take_append_of_le_length hle1] at ht
            have hrhs : List.take (P₁.length + 1) (P₁ ++ a :: Q₁ ++ b :: R₁) = P₁ ++ [a] := by
              rw [List.append_assoc, List.take_append]
              simp
            rw [hrhs] at ht
            exact ⟨P.drop (P₁.length + 1), by rw [← ht, List.take_append_drop]⟩
          obtain ⟨T, hP_eq⟩ := hpre
          have hTQ : T ++ Q = Q₁ ++ b :: R₁ := by
            have hPQ' := hPQ
            rw [← hP_eq] at hPQ'
            simp only [List.append_assoc, List.cons_append, List.nil_append] at hPQ'
            exact (List.cons.inj (List.append_cancel_left hPQ')).2
          by_cases hbT : T.length ≤ Q₁.length
          · have hpre2 : List.IsPrefix T Q₁ := by
              have ht := congrArg (List.take T.length) hTQ
              rw [List.take_left, List.take_append_of_le_length hbT] at ht
              exact ⟨Q₁.drop T.length, by
                conv_lhs => arg 1; rw [ht]
                exact List.take_append_drop T.length Q₁⟩
            obtain ⟨U, rfl⟩ := hpre2
            have hQ : Q = U ++ b :: R₁ := by
              have hTQ' := hTQ
              simp only [List.append_assoc] at hTQ' ⊢
              exact List.append_cancel_left hTQ'
            exact ⟨P₁, T ++ x :: U, R₁, by rw [← hP_eq, hQ]; simp [List.append_assoc]⟩
          · have hlt2 : Q₁.length < T.length := by omega
            have hpre2 : List.IsPrefix (Q₁ ++ [b]) T := by
              have hle2 : Q₁.length + 1 ≤ T.length := hlt2
              have ht := congrArg (List.take (Q₁.length + 1)) hTQ
              rw [List.take_append_of_le_length hle2] at ht
              have hrhs : List.take (Q₁.length + 1) (Q₁ ++ b :: R₁) = Q₁ ++ [b] := by
                rw [List.take_append]; simp
              rw [hrhs] at ht
              exact ⟨T.drop (Q₁.length + 1), by rw [← ht, List.take_append_drop]⟩
            obtain ⟨V, hT_eq⟩ := hpre2
            exact ⟨P₁, Q₁, V ++ x :: Q, by rw [← hP_eq, ← hT_eq]; simp [List.append_assoc]⟩
      exact hinv a b h1 h2
    obtain ⟨hhead, htail_red⟩ := hred'
    obtain ⟨hih_red, hih_eq⟩ := ih (P ++ Q) hperm' hnodup' hinv' (w * adjSwap n (row x)) htail_red
    constructor
    · exact ⟨hhead, hih_red⟩
    · rw [List.map_append, List.map_cons, hcomm.2, List.map_cons, wireProd, wireProd]
      rw [← List.map_append, hih_eq]

/-- Upward sweep `[k - 1, k - 2, …, 0]` of length `k ≤ n - 1`. -/
def upwardSweep (n : ℕ) : (k : ℕ) → k ≤ n - 1 → List (Fin (n - 1))
  | 0, _ => []
  | k + 1, hk => ⟨k, by omega⟩ :: upwardSweep n k (by omega)

/-- Zero-length `upwardSweep` is empty. -/
@[simp] theorem upwardSweep_zero (n : ℕ) (h : 0 ≤ n - 1) : upwardSweep n 0 h = [] := by
  rfl

/-- Cons step of `upwardSweep`. -/
@[simp] theorem upwardSweep_succ (n k : ℕ) (hk : k + 1 ≤ n - 1) :
    upwardSweep n (k + 1) hk = ⟨k, by omega⟩ :: upwardSweep n k (by omega) := by
  rfl

/-- **Sweep-slide lemma**: sliding a single gate `j ≥ 1` left across a full upward sweep
`[n - 2, n - 3, …, 0]` shifts `j` to `j - 1` while preserving `IsReducedFrom` and `wireProd`. -/
theorem wireProd_sweep_snoc {n : ℕ} (w : Equiv.Perm (Fin n)) (j : Fin (n - 1)) (hj : 1 ≤ j.1)
    (hw_max : (w ⟨n - 1, by omega⟩).1 = n - 1)
    (hw_inc : (w ⟨j.1 - 1, by omega⟩).1 < (w ⟨j.1, by omega⟩).1) :
    IsReducedFrom w (upwardSweep n (n - 1) le_rfl ++ [j]) ∧
    IsReducedFrom w (⟨j.1 - 1, by omega⟩ :: upwardSweep n (n - 1) le_rfl) ∧
    wireProd w (upwardSweep n (n - 1) le_rfl ++ [j]) =
      wireProd w (⟨j.1 - 1, by omega⟩ :: upwardSweep n (n - 1) le_rfl) := by
  let j' : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
  have hsplit : ∀ (m : ℕ) (hm : m ≤ n - 1), j.1 < m →
      ∃ high : List (Fin (n - 1)),
        upwardSweep n m hm = high ++ j :: j' :: upwardSweep n (j.1 - 1) (by omega) ∧
        (∀ a ∈ high, j.1 < a.1) := by
    intro m
    induction m with
    | zero => intro _ hlt; omega
    | succ m ih =>
      intro hm hlt
      by_cases heq : m = j.1
      · subst heq
        refine ⟨[], ?_, by simp⟩
        simp only [List.nil_append]
        have h1 : upwardSweep n (j.1 + 1) hm = j :: upwardSweep n j.1 (by omega) := by
          rw [upwardSweep_succ]
        have h2 : ∀ (k : ℕ) (hk : k ≤ n - 1), k = (j.1 - 1) + 1 →
            upwardSweep n k hk = j' :: upwardSweep n (j.1 - 1) (by omega) := by
          intro k hk hkeq; subst hkeq; rw [upwardSweep_succ]
        rw [h1, h2 j.1 (by omega) (by omega)]
      · obtain ⟨high, hhigh, hgt⟩ := ih (by omega) (by omega)
        refine ⟨⟨m, by omega⟩ :: high, ?_, ?_⟩
        · simp only [upwardSweep, List.cons_append, hhigh]
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · dsimp; omega
          · exact hgt a ha'
  obtain ⟨high, hsweep_eq, hhigh_gt⟩ := hsplit (n - 1) le_rfl j.2
  have hlow_lt : ∀ a ∈ upwardSweep n (j.1 - 1) (by omega), a.1 + 1 < j.1 := by
    suffices ∀ (k : ℕ) (hk : k ≤ n - 1), ∀ a ∈ upwardSweep n k hk, a.1 < k by
      intro a ha; have := this (j.1 - 1) (by omega) a ha; omega
    intro k
    induction k with
    | zero => intro _ a ha; simp [upwardSweep] at ha
    | succ k ih =>
      intro hk a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · dsimp; omega
      · have := ih (by omega) a ha'; omega
  have hhigh_top : ∀ (m : ℕ) (hm : m ≤ n - 1) (u : Equiv.Perm (Fin n)),
      (u ⟨m, by omega⟩).1 = n - 1 →
      IsReducedFrom u (upwardSweep n m hm) := by
    intro m
    induction m with
    | zero => intro _ _ _; trivial
    | succ m ih =>
      intro hm u hu
      have hlt_m : (u ⟨m, by omega⟩).1 < (u ⟨m + 1, by omega⟩).1 := by
        have hne : (u ⟨m, by omega⟩).1 ≠ n - 1 := by
          intro heq
          have h := u.injective (Fin.ext (heq.trans hu.symm))
          have := congrArg Fin.val h; dsimp at this; omega
        have hlt := (u ⟨m, by omega⟩).2
        omega
      have hu' : ((u * adjSwap n ⟨m, by omega⟩) ⟨m, by omega⟩).1 = n - 1 := by
        simp only [Equiv.Perm.mul_apply]
        have hsw : adjSwap n ⟨m, by omega⟩ ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ :=
          Fin.ext (by rw [adjSwap_apply]; simp)
        rw [hsw, hu]
      exact ⟨hlt_m, ih (by omega) (u * adjSwap n ⟨m, by omega⟩) hu'⟩
  have hj'_max : ((w * adjSwap n j') ⟨n - 1, by omega⟩).1 = n - 1 := by
    simp only [Equiv.Perm.mul_apply]
    have hfix : adjSwap n j' ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ :=
      Fin.ext (by rw [adjSwap_apply]; dsimp [j']; split_ifs <;> omega)
    rw [hfix, hw_max]
  have hw_inc' : (w ⟨j'.1, by omega⟩).1 < (w ⟨j'.1 + 1, by omega⟩).1 := by
    rw [show (⟨j'.1 + 1, by omega⟩ : Fin n) = ⟨j.1, by omega⟩ from
      Fin.ext (by change j.1 - 1 + 1 = j.1; omega)]
    exact hw_inc
  have hred_rhs : IsReducedFrom w (j' :: upwardSweep n (n - 1) le_rfl) :=
    ⟨hw_inc', hhigh_top (n - 1) le_rfl (w * adjSwap n j') hj'_max⟩
  have hcomm_high := wireProd_comm_prefix w high j' (j :: j' :: upwardSweep n (j.1 - 1) (by omega))
    (fun a ha => Or.inr (by have := hhigh_gt a ha; dsimp [j']; omega))
  have hred_mid1 :
      IsReducedFrom w (high ++ j' :: j :: j' :: upwardSweep n (j.1 - 1) (by omega)) := by
    rw [hsweep_eq] at hred_rhs
    exact hcomm_high.1.mpr hred_rhs
  rw [isReducedFrom_append] at hred_mid1
  have hbraid_inv : IsReducedFrom (w * listAdjPerm high)
      (j :: j' :: j :: upwardSweep n (j.1 - 1) (by omega)) ∧
      wireProd (w * listAdjPerm high) (j :: j' :: j :: upwardSweep n (j.1 - 1) (by omega)) =
      wireProd (w * listAdjPerm high) (j' :: j :: j' :: upwardSweep n (j.1 - 1) (by omega)) := by
    have hj_eq : j = ⟨j'.1 + 1, by dsimp [j']; omega⟩ := Fin.ext (by dsimp [j']; omega)
    have hstep := wireProd_braid_step (w * listAdjPerm high) j' (by dsimp [j']; omega)
      (upwardSweep n (j.1 - 1) (by omega)) (by simpa only [← hj_eq] using hred_mid1.2)
    exact ⟨by simpa only [← hj_eq] using hstep.1, by simpa only [← hj_eq] using hstep.2.symm⟩
  have hcomm_low := wireProd_comm_prefix
    (w * listAdjPerm high * adjSwap n j * adjSwap n j')
    (upwardSweep n (j.1 - 1) (by omega)) j []
    (fun a ha => Or.inl (hlow_lt a ha))
  have hred_lhs : IsReducedFrom w (upwardSweep n (n - 1) le_rfl ++ [j]) := by
    rw [hsweep_eq, List.append_assoc, List.cons_append, List.cons_append, isReducedFrom_append]
    refine ⟨hred_mid1.1, ?_⟩
    obtain ⟨h1, h2, h3⟩ := hbraid_inv.1
    exact ⟨h1, h2, hcomm_low.1.mpr (by simpa only [List.append_nil] using h3)⟩
  refine ⟨hred_lhs, hred_rhs, ?_⟩
  rw [hsweep_eq]
  calc
    wireProd w ((high ++ j :: j' :: upwardSweep n (j.1 - 1) (by omega)) ++ [j])
      = wireProd w (high ++ j :: j' :: (upwardSweep n (j.1 - 1) (by omega) ++ [j])) := by
        simp [List.append_assoc]
    _ = wireProd (w * listAdjPerm high)
          (j :: j' :: (upwardSweep n (j.1 - 1) (by omega) ++ [j])) *
          wireProd w high := wireProd_append _ _ _
    _ = wireProd (w * listAdjPerm high)
          (j :: j' :: j :: upwardSweep n (j.1 - 1) (by omega)) *
          wireProd w high := by
        simp only [wireProd]
        rw [hcomm_low.2]
        simp only [List.append_nil, wireProd]
    _ = wireProd (w * listAdjPerm high)
          (j' :: j :: j' :: upwardSweep n (j.1 - 1) (by omega)) *
          wireProd w high := by rw [hbraid_inv.2]
    _ = wireProd w (high ++ j' :: j :: j' :: upwardSweep n (j.1 - 1) (by omega)) :=
        (wireProd_append _ _ _).symm
    _ = wireProd w (j' :: (high ++ j :: j' :: upwardSweep n (j.1 - 1) (by omega))) :=
        hcomm_high.2

/-- Shifting a gate list on `Fin (n - 1)` down by one wire into `Fin n` (mapping `i ↦ i + 1`). -/
def shiftAdjList {n : ℕ} (L : List (Fin (n - 1))) : List (Fin n) :=
  L.map fun i => ⟨i.1 + 1, by omega⟩

/-- Map formula for `shiftAdjList`. -/
theorem shiftAdjList_eq {n : ℕ} (L : List (Fin (n - 1))) :
    shiftAdjList L = L.map fun i => ⟨i.1 + 1, by omega⟩ := by
  rfl

/-- Embedding a gate list on `Fin (n - 1)` into the top wires of `Fin n` (mapping `i ↦ i`). -/
def embedAdjList {n : ℕ} (L : List (Fin (n - 1))) : List (Fin n) :=
  L.map fun i => ⟨i.1, by omega⟩

/-- Map formula for `embedAdjList`. -/
theorem embedAdjList_eq {n : ℕ} (L : List (Fin (n - 1))) :
    embedAdjList L = L.map fun i => ⟨i.1, by omega⟩ := by
  rfl

/-- Permutation sweep-slide identity for `listAdjPerm`. -/
theorem listAdjPerm_sweep_append_shift {n : ℕ} (L : List (Fin (n - 1))) :
    listAdjPerm (upwardSweep (n + 1) n le_rfl ++ (shiftAdjList L : List (Fin (n + 1 - 1)))) =
      listAdjPerm ((embedAdjList L : List (Fin (n + 1 - 1))) ++ upwardSweep (n + 1) n le_rfl) := by
  induction L with
  | nil => simp [shiftAdjList, embedAdjList]
  | cons i rest ihL =>
    have hstep : listAdjPerm (upwardSweep (n + 1) n le_rfl) *
        adjSwap (n + 1) ⟨i.1 + 1, by omega⟩ =
        adjSwap (n + 1) ⟨i.1, by omega⟩ *
        listAdjPerm (upwardSweep (n + 1) n le_rfl) := by
      have haux : ∀ (m : ℕ) (hm : m ≤ n), i.1 + 1 < m →
          listAdjPerm (upwardSweep (n + 1) m hm) *
            adjSwap (n + 1) ⟨i.1 + 1, by omega⟩ =
          adjSwap (n + 1) ⟨i.1, by omega⟩ *
            listAdjPerm (upwardSweep (n + 1) m hm) := by
        intro m
        induction m with
        | zero => intro _ hlt; omega
        | succ m ihm =>
          intro hm hlt
          by_cases heq : m = i.1 + 1
          · subst heq
            have h1 : upwardSweep (n + 1) (i.1 + 1 + 1) hm =
                ⟨i.1 + 1, by omega⟩ :: ⟨i.1, by omega⟩ ::
                  upwardSweep (n + 1) i.1 (by omega) := rfl
            rw [h1]
            simp only [listAdjPerm_cons]
            have hlow_comm : ∀ (t : ℕ) (ht : t ≤ n), t ≤ i.1 →
                listAdjPerm (upwardSweep (n + 1) t ht) *
                  adjSwap (n + 1) ⟨i.1 + 1, by omega⟩ =
                adjSwap (n + 1) ⟨i.1 + 1, by omega⟩ *
                  listAdjPerm (upwardSweep (n + 1) t ht) := by
              intro t
              induction t with
              | zero =>
                intro _ _
                rw [upwardSweep_zero, listAdjPerm_nil, one_mul, mul_one]
              | succ t iht =>
                intro ht hti
                simp only [upwardSweep, listAdjPerm_cons]
                rw [mul_assoc, iht (by omega) (by omega), ← mul_assoc,
                  adjSwap_comm (Or.inl (by dsimp; omega)), mul_assoc]
            rw [mul_assoc, mul_assoc, hlow_comm i.1 (by omega) le_rfl, ← mul_assoc,
              ← mul_assoc, ← mul_assoc,
              (adjSwap_braid (n := n + 1) ⟨i.1, by omega⟩
                (by change i.1 + 1 < n + 1 - 1; have := i.2; omega)).symm]
            simp [mul_assoc]
          · simp only [upwardSweep, listAdjPerm_cons]
            rw [mul_assoc, ihm (by omega) (by omega), ← mul_assoc,
              adjSwap_comm (Or.inr (by dsimp; omega)), mul_assoc]
      exact haux n le_rfl (by omega)
    change listAdjPerm (upwardSweep (n + 1) n le_rfl ++
        (⟨i.1 + 1, by omega⟩ :: (shiftAdjList rest : List (Fin (n + 1 - 1))))) =
      listAdjPerm (⟨i.1, by omega⟩ ::
        ((embedAdjList rest : List (Fin (n + 1 - 1))) ++ upwardSweep (n + 1) n le_rfl))
    rw [listAdjPerm_append, listAdjPerm_cons, listAdjPerm_cons, ← mul_assoc, hstep, mul_assoc,
      ← listAdjPerm_append, ihL]

/-- Sliding an entire shifted reduced list `shiftAdjList L` left past the full upward sweep. -/
theorem wireProd_sweep_append_shift {n : ℕ} (w : Equiv.Perm (Fin (n + 1)))
    (L : List (Fin (n - 1)))
    (hw_max : (w ⟨n, by omega⟩).1 = n)
    (hred : IsReducedFrom w (embedAdjList L : List (Fin (n + 1 - 1)))) :
    IsReducedFrom w (upwardSweep (n + 1) n le_rfl ++ (shiftAdjList L : List (Fin (n + 1 - 1)))) ∧
    wireProd w (upwardSweep (n + 1) n le_rfl ++ (shiftAdjList L : List (Fin (n + 1 - 1)))) =
      wireProd w ((embedAdjList L : List (Fin (n + 1 - 1))) ++ upwardSweep (n + 1) n le_rfl) := by
  induction L generalizing w with
  | nil =>
    change IsReducedFrom w (upwardSweep (n + 1) n le_rfl ++ []) ∧
      wireProd w (upwardSweep (n + 1) n le_rfl ++ []) =
        wireProd w ([] ++ upwardSweep (n + 1) n le_rfl)
    rw [List.append_nil, List.nil_append]
    have hsw : ∀ (m : ℕ) (hm : m ≤ n) (u : Equiv.Perm (Fin (n + 1))),
        (u ⟨m, by omega⟩).1 = n → IsReducedFrom u (upwardSweep (n + 1) m hm) := by
      intro m
      induction m with
      | zero => intro _ _ _; trivial
      | succ m ihm =>
        intro hm u hu
        have hlt : (u ⟨m, by omega⟩).1 < (u ⟨m + 1, by omega⟩).1 := by
          have hne : (u ⟨m, by omega⟩).1 ≠ n := by
            intro heq
            have := congrArg Fin.val (u.injective (Fin.ext (heq.trans hu.symm)))
            dsimp at this; omega
          have := (u ⟨m, by omega⟩).2; omega
        refine ⟨hlt, ihm (by omega) (u * adjSwap (n + 1) ⟨m, by omega⟩) ?_⟩
        simp only [Equiv.Perm.mul_apply]
        have h1 : adjSwap (n + 1) ⟨m, by omega⟩ ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ :=
          Fin.ext (by rw [adjSwap_apply]; simp)
        rw [h1, hu]
    exact ⟨hsw n le_rfl w hw_max, rfl⟩
  | cons i rest ih =>
    change IsReducedFrom w (⟨i.1, by omega⟩ :: (embedAdjList rest : List (Fin (n + 1 - 1)))) at hred
    rcases hred with ⟨hi_inc, hrest_red⟩
    have hj : (1 : ℕ) ≤ (⟨i.1 + 1, by omega⟩ : Fin (n + 1 - 1)).1 := by dsimp; omega
    have hslide := wireProd_sweep_snoc (n := n + 1) w ⟨i.1 + 1, by omega⟩ hj hw_max hi_inc
    have hw'_max : ((w * adjSwap (n + 1) ⟨i.1, by omega⟩) ⟨n, by omega⟩).1 = n := by
      simp only [Equiv.Perm.mul_apply]
      have hfix : adjSwap (n + 1) ⟨i.1, by omega⟩ ⟨n, by omega⟩ = ⟨n, by omega⟩ :=
        Fin.ext (by rw [adjSwap_apply]; split_ifs <;> dsimp at * <;> omega)
      rw [hfix, hw_max]
    obtain ⟨hih_red, hih_eq⟩ := ih (w * adjSwap (n + 1) ⟨i.1, by omega⟩) hw'_max hrest_red
    have hperm_eq :
        listAdjPerm (upwardSweep (n + 1) n le_rfl ++ [⟨i.1 + 1, by omega⟩]) =
        listAdjPerm (⟨i.1, by omega⟩ :: upwardSweep (n + 1) n le_rfl) := by
      simpa [shiftAdjList, embedAdjList] using listAdjPerm_sweep_append_shift [i]
    change IsReducedFrom w
        (upwardSweep (n + 1) n le_rfl ++
          ⟨i.1 + 1, by omega⟩ :: (shiftAdjList rest : List (Fin (n + 1 - 1)))) ∧
      wireProd w
        (upwardSweep (n + 1) n le_rfl ++
          ⟨i.1 + 1, by omega⟩ :: (shiftAdjList rest : List (Fin (n + 1 - 1)))) =
      wireProd w
        (⟨i.1, by omega⟩ ::
          ((embedAdjList rest : List (Fin (n + 1 - 1))) ++ upwardSweep (n + 1) n le_rfl))
    have hsplit_eq :
        upwardSweep (n + 1) n le_rfl ++
          ⟨i.1 + 1, by omega⟩ :: (shiftAdjList rest : List (Fin (n + 1 - 1))) =
        (upwardSweep (n + 1) n le_rfl ++ [⟨i.1 + 1, by omega⟩]) ++
          (shiftAdjList rest : List (Fin (n + 1 - 1))) := by
      simp [List.append_assoc]
    constructor
    · rw [hsplit_eq, isReducedFrom_append, hperm_eq]
      refine ⟨hslide.1, ?_⟩
      rw [listAdjPerm_cons, ← mul_assoc]
      exact ((isReducedFrom_append _ _ _).mp hih_red).2
    · have hslide_eq :
          wireProd w (upwardSweep (n + 1) n le_rfl ++ [⟨i.1 + 1, by omega⟩]) =
          wireProd w (⟨i.1, by omega⟩ :: upwardSweep (n + 1) n le_rfl) := hslide.2.2
      rw [hsplit_eq, wireProd_append, hperm_eq, hslide_eq]
      calc
        wireProd (w * listAdjPerm (⟨i.1, by omega⟩ :: upwardSweep (n + 1) n le_rfl))
            (shiftAdjList rest : List (Fin (n + 1 - 1))) *
          wireProd w (⟨i.1, by omega⟩ :: upwardSweep (n + 1) n le_rfl)
          = wireProd (w * adjSwap (n + 1) ⟨i.1, by omega⟩ *
                listAdjPerm (upwardSweep (n + 1) n le_rfl))
                (shiftAdjList rest : List (Fin (n + 1 - 1))) *
              (wireProd (w * adjSwap (n + 1) ⟨i.1, by omega⟩)
                (upwardSweep (n + 1) n le_rfl) *
                adjSwapAlg (n + 1) ⟨i.1, by omega⟩
                  (((w ⟨i.1 + 1, by omega⟩).1 : ℝ) - ((w ⟨i.1, by omega⟩).1 : ℝ) + 1)) := by
            simp only [listAdjPerm_cons, wireProd, mul_assoc]
        _ = (wireProd (w * adjSwap (n + 1) ⟨i.1, by omega⟩)
                (upwardSweep (n + 1) n le_rfl ++ (shiftAdjList rest : List (Fin (n + 1 - 1))))) *
              adjSwapAlg (n + 1) ⟨i.1, by omega⟩
                (((w ⟨i.1 + 1, by omega⟩).1 : ℝ) - ((w ⟨i.1, by omega⟩).1 : ℝ) + 1) := by
            rw [← mul_assoc, ← wireProd_append]
        _ = wireProd (w * adjSwap (n + 1) ⟨i.1, by omega⟩)
                ((embedAdjList rest : List (Fin (n + 1 - 1))) ++ upwardSweep (n + 1) n le_rfl) *
              adjSwapAlg (n + 1) ⟨i.1, by omega⟩
                (((w ⟨i.1 + 1, by omega⟩).1 : ℝ) - ((w ⟨i.1, by omega⟩).1 : ℝ) + 1) := by
            rw [hih_eq]
        _ = wireProd w (⟨i.1, by omega⟩ ::
              ((embedAdjList rest : List (Fin (n + 1 - 1))) ++
                upwardSweep (n + 1) n le_rfl)) :=
            rfl

/-! ### Subgroup embedding and Fisher–Yates coset induction -/

/-- Embedding `S_n →* S_{n+1}` fixing the last index `Fin.last n`. -/
def embedPerm (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) where
  toFun π :=
    { toFun := fun x => if hx : x.1 < n then ⟨(π ⟨x.1, hx⟩).1, by omega⟩ else Fin.last n
      invFun := fun x => if hx : x.1 < n then ⟨(π⁻¹ ⟨x.1, hx⟩).1, by omega⟩ else Fin.last n
      left_inv := fun x => by
        by_cases hx : x.1 < n
        · simp [hx]
        · have hx' : x = Fin.last n := Fin.ext (by have := x.2; simp only [Fin.val_last]; omega)
          subst hx'; simp
      right_inv := fun x => by
        by_cases hx : x.1 < n
        · simp [hx]
        · have hx' : x = Fin.last n := Fin.ext (by have := x.2; simp only [Fin.val_last]; omega)
          subst hx'; simp }
  map_one' := by
    ext x
    by_cases hx : x.1 < n
    · simp [hx]
    · have : x.1 = n := by have := x.2; omega
      simp [this]
  map_mul' π₁ π₂ := by
    ext x
    by_cases hx : x.1 < n
    · simp [hx]
    · have : x.1 = n := by have := x.2; omega
      simp [this]

/-- Pointwise evaluation of `embedPerm n π`. -/
theorem embedPerm_apply (n : ℕ) (π : Equiv.Perm (Fin n)) (x : Fin (n + 1)) :
    embedPerm n π x =
      if hx : x.1 < n then ⟨(π ⟨x.1, hx⟩).1, by omega⟩ else Fin.last n := by
  rfl

/-- `embedPerm n` maps `adjSwap n i` to `adjSwap (n + 1) ⟨i.1, _⟩`. -/
theorem embedPerm_adjSwap (n : ℕ) (i : Fin (n - 1)) :
    embedPerm n (adjSwap n i) = adjSwap (n + 1) ⟨i.1, by omega⟩ := by
  ext x
  simp only [embedPerm_apply, adjSwap_apply]
  split_ifs <;> simp only [Fin.val_last] at * <;> omega

/-- `listAdjPerm` commutes with `embedAdjList`. -/
theorem listAdjPerm_embedAdjList {n : ℕ} (L : List (Fin (n - 1))) :
    listAdjPerm (embedAdjList L : List (Fin (n + 1 - 1))) = embedPerm n (listAdjPerm L) := by
  induction L with
  | nil =>
    change listAdjPerm ([] : List (Fin (n + 1 - 1))) = embedPerm n (listAdjPerm [])
    rw [listAdjPerm_nil, listAdjPerm_nil, map_one]
  | cons i rest ih =>
    change listAdjPerm (⟨i.1, by omega⟩ :: (embedAdjList rest : List (Fin (n + 1 - 1)))) = _
    simp only [listAdjPerm_cons, map_mul, ih, embedPerm_adjSwap]

/-- `embedPerm n` induces an algebra homomorphism `ℝ[S_n] →ₐ[ℝ] ℝ[S_{n+1}]`. -/
noncomputable def embedAlg (n : ℕ) :
    MonoidAlgebra ℝ (Equiv.Perm (Fin n)) →ₐ[ℝ] MonoidAlgebra ℝ (Equiv.Perm (Fin (n + 1))) :=
  MonoidAlgebra.mapDomainAlgHom ℝ ℝ (embedPerm n)

/-- `wireProd` along `embedAdjList L` starting at `embedPerm n w` is the image of `wireProd w L`. -/
theorem wireProd_embedAdjList {n : ℕ} (w : Equiv.Perm (Fin n)) (L : List (Fin (n - 1))) :
    (IsReducedFrom (embedPerm n w) (embedAdjList L : List (Fin (n + 1 - 1))) ↔
      IsReducedFrom w L) ∧
      wireProd (embedPerm n w) (embedAdjList L : List (Fin (n + 1 - 1))) =
        embedAlg n (wireProd w L) := by
  induction L generalizing w with
  | nil => simp [embedAdjList, IsReducedFrom, wireProd, embedAlg]
  | cons i rest ih =>
    have h0 : ((embedPerm n w) ⟨i.1, by omega⟩).1 = (w ⟨i.1, by omega⟩).1 := by
      simp [embedPerm_apply, show i.1 < n by omega]
    have h1 : ((embedPerm n w) ⟨i.1 + 1, by omega⟩).1 = (w ⟨i.1 + 1, by omega⟩).1 := by
      simp [embedPerm_apply, show i.1 + 1 < n by omega]
    have hmul : embedPerm n w * adjSwap (n + 1) ⟨i.1, by omega⟩ =
        embedPerm n (w * adjSwap n i) := by
      rw [map_mul, embedPerm_adjSwap]
    have hih := ih (w * adjSwap n i)
    constructor
    · change IsReducedFrom (embedPerm n w)
          (⟨i.1, by omega⟩ :: (embedAdjList rest : List (Fin (n + 1 - 1)))) ↔ _
      simp only [IsReducedFrom, h0, h1, hmul, hih.1]
    · change wireProd (embedPerm n w)
          (⟨i.1, by omega⟩ :: (embedAdjList rest : List (Fin (n + 1 - 1)))) = _
      simp only [wireProd, h0, h1, hmul, hih.2]
      rw [map_mul]
      congr 1
      rw [adjSwapAlg_eq, adjSwapAlg_eq]
      unfold embedAlg
      simp only [map_add, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
        map_one, embedPerm_adjSwap]

/-- Subgroup uniform average `U_m` in `ℝ[S_n]` over all `π ∈ S_n` fixing indices `≥ m`. -/
noncomputable def prefixUniformAlg (n m : ℕ) : MonoidAlgebra ℝ (Equiv.Perm (Fin n)) :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i : Fin n, m ≤ i.1 → π i = i),
    MonoidAlgebra.single π ((Nat.factorial m : ℝ)⁻¹)

/-- `embedAlg n (uniformPermAlg n) = prefixUniformAlg (n + 1) n`. -/
theorem embedAlg_uniformPermAlg_eq_prefixUniformAlg (n : ℕ) :
    embedAlg n (uniformPermAlg n) = prefixUniformAlg (n + 1) n := by
  have hunif : uniformPermAlg n =
      ∑ π : Equiv.Perm (Fin n), MonoidAlgebra.single π ((Nat.factorial n : ℝ)⁻¹) := by
    ext π
    rw [coeff_uniformPermAlg, coeff_finset_sum]
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [hunif]
  unfold embedAlg prefixUniformAlg
  rw [map_sum]
  simp_rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  refine Finset.sum_bij (fun π _ => embedPerm n π) ?_ ?_ ?_ ?_
  · intro π _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    have hi' : i = Fin.last n := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    subst hi'; simp [embedPerm_apply]
  · intro π₁ _ π₂ _ heq
    ext x
    have h := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => (σ ⟨x.1, by omega⟩).1) heq
    simpa [embedPerm_apply, x.2] using h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hlast : σ (Fin.last n) = Fin.last n := hσ (Fin.last n) le_rfl
    have hlt : ∀ x : Fin n, (σ ⟨x.1, by omega⟩).1 < n := by
      intro x
      have hne : σ ⟨x.1, by omega⟩ ≠ Fin.last n := by
        intro h
        have := congrArg Fin.val (σ.injective (h.trans hlast.symm))
        dsimp at this; omega
      have h2 := (σ ⟨x.1, by omega⟩).2
      have hne' : (σ ⟨x.1, by omega⟩).1 ≠ n := fun h => hne (Fin.ext h)
      omega
    have hlt_inv : ∀ x : Fin n, (σ⁻¹ ⟨x.1, by omega⟩).1 < n := by
      intro x
      have hne : σ⁻¹ ⟨x.1, by omega⟩ ≠ Fin.last n := by
        intro h
        have := congrArg Fin.val
          (σ⁻¹.injective (h.trans ((Equiv.symm_apply_eq σ).mpr hlast.symm).symm))
        dsimp at this; omega
      have h2 := (σ⁻¹ ⟨x.1, by omega⟩).2
      have hne' : (σ⁻¹ ⟨x.1, by omega⟩).1 ≠ n := fun h => hne (Fin.ext h)
      omega
    let π : Equiv.Perm (Fin n) :=
      { toFun := fun x => ⟨(σ ⟨x.1, by omega⟩).1, hlt x⟩
        invFun := fun x => ⟨(σ⁻¹ ⟨x.1, by omega⟩).1, hlt_inv x⟩
        left_inv := fun x => Fin.ext (by simp)
        right_inv := fun x => Fin.ext (by simp) }
    refine ⟨π, Finset.mem_univ _, ?_⟩
    ext x
    by_cases hx : x.1 < n
    · simp [embedPerm_apply, π, hx]
    · have hx' : x = Fin.last n := Fin.ext (by have := x.2; simp only [Fin.val_last]; omega)
      subst hx'; simp [embedPerm_apply, hlast]
  · intro _ _; rfl

/-- `prefixUniformAlg n n = uniformPermAlg n`. -/
theorem prefixUniformAlg_full_eq_uniformPermAlg (n : ℕ) :
    prefixUniformAlg n n = uniformPermAlg n := by
  ext π
  rw [coeff_uniformPermAlg, prefixUniformAlg, coeff_finset_sum]
  have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      ∀ i : Fin n, n ≤ i.1 → σ i = i) = Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i hi; have := i.2; omega
  rw [hfilt]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Left multiplication by any permutation fixing `≥ m` fixes `prefixUniformAlg n m`. -/
private theorem single_mul_prefixUniformAlg {n m : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i : Fin n, m ≤ i.1 → σ i = i) :
    MonoidAlgebra.single σ (1 : ℝ) * prefixUniformAlg n m = prefixUniformAlg n m := by
  unfold prefixUniformAlg
  rw [Finset.mul_sum]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul]
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ i : Fin n, m ≤ i.1 → π i = i
  refine Finset.sum_bij (fun π _ => σ * π) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro i hi; rw [Equiv.Perm.mul_apply, hπ i hi, hσ i hi]
  · intro _ _ _ _ h; exact mul_left_cancel h
  · intro π hπ
    refine ⟨σ⁻¹ * π, ?_, mul_inv_cancel_left σ π⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro i hi
    rw [Equiv.Perm.mul_apply, hπ i hi]
    exact (Equiv.symm_apply_eq σ).mpr (hσ i hi).symm
  · intro _ _; rfl

/-- Fisher–Yates prefix operator `T_k = adjSwapAlg 0 2 * ⋯ * adjSwapAlg (k - 1) (k + 1)`. -/
noncomputable def fyProd (n : ℕ) : (k : ℕ) → k ≤ n - 1 → MonoidAlgebra ℝ (Equiv.Perm (Fin n))
  | 0, _ => 1
  | k + 1, hk => fyProd n k (by omega) * adjSwapAlg n ⟨k, by omega⟩ (k + 2)

/-- `fyProd n k` fixes `prefixUniformAlg n m` whenever `k + 1 ≤ m`. -/
private theorem fyProd_mul_prefixUniformAlg {n k m : ℕ} (hk : k ≤ n - 1) (hkm : k + 1 ≤ m) :
    fyProd n k hk * prefixUniformAlg n m = prefixUniformAlg n m := by
  induction k with
  | zero => simp [fyProd]
  | succ k ih =>
    simp only [fyProd, mul_assoc]
    have hs : adjSwapAlg n ⟨k, by omega⟩ (k + 2) * prefixUniformAlg n m =
        prefixUniformAlg n m := by
      rw [adjSwapAlg_eq, add_mul]
      have h1 : MonoidAlgebra.single (1 : Equiv.Perm (Fin n)) ((k + 2 : ℝ)⁻¹) *
          prefixUniformAlg n m = ((k + 2 : ℝ)⁻¹) • prefixUniformAlg n m := by
        rw [← smul_one_eq_coe_single, smul_mul_assoc, one_mul]
      have h2 : MonoidAlgebra.single (adjSwap n ⟨k, by omega⟩) (1 - (k + 2 : ℝ)⁻¹) *
          prefixUniformAlg n m = (1 - (k + 2 : ℝ)⁻¹) • prefixUniformAlg n m := by
        have hs_fix : ∀ i : Fin n, m ≤ i.1 → adjSwap n ⟨k, by omega⟩ i = i := by
          intro i hi; apply Fin.ext; rw [adjSwap_apply]; split_ifs <;> dsimp at * <;> omega
        rw [show MonoidAlgebra.single (adjSwap n ⟨k, by omega⟩) (1 - (k + 2 : ℝ)⁻¹) =
            (1 - (k + 2 : ℝ)⁻¹) • MonoidAlgebra.single (adjSwap n ⟨k, by omega⟩) 1 by
            rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
          smul_mul_assoc, single_mul_prefixUniformAlg hs_fix]
      rw [h1, h2, ← add_smul, add_sub_cancel, one_smul]
    rw [hs, ih (by omega) (by omega)]
where
  smul_one_eq_coe_single (r : ℝ) :
      r • (1 : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) = MonoidAlgebra.single 1 r := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Right-coset decomposition of `prefixUniformAlg n (m + 1)` over `prefixUniformAlg n m`. -/
private theorem prefixUniformAlg_succ_eq_sum {n m : ℕ} (hm : m + 1 ≤ n) :
    prefixUniformAlg n (m + 1) =
      ((m + 1 : ℝ)⁻¹) • ∑ j : Fin (m + 1),
        prefixUniformAlg n m *
          MonoidAlgebra.single (Equiv.swap ⟨j.1, by omega⟩ ⟨m, by omega⟩) (1 : ℝ) := by
  let S (k : ℕ) := Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
    ∀ i : Fin n, k ≤ i.1 → π i = i
  have hfac : ((Nat.factorial (m + 1) : ℝ)⁻¹) =
      ((m + 1 : ℝ)⁻¹) * ((Nat.factorial m : ℝ)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv]
  unfold prefixUniformAlg
  change ∑ π ∈ S (m + 1), MonoidAlgebra.single π ((Nat.factorial (m + 1) : ℝ)⁻¹) =
    ((m + 1 : ℝ)⁻¹) • ∑ j : Fin (m + 1),
      (∑ σ ∈ S m, MonoidAlgebra.single σ ((Nat.factorial m : ℝ)⁻¹)) *
        MonoidAlgebra.single (Equiv.swap ⟨j.1, by omega⟩ ⟨m, by omega⟩) 1
  simp_rw [Finset.sum_mul, MonoidAlgebra.single_mul_single, mul_one, Finset.smul_sum,
    MonoidAlgebra.smul_single, smul_eq_mul, ← hfac]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun p _ => p.2 * Equiv.swap ⟨p.1.1, by omega⟩ ⟨m, by omega⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, σ⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter] at hp ⊢
    intro i hi
    have hsw : Equiv.swap (⟨j.1, by omega⟩ : Fin n) ⟨m, by omega⟩ i = i :=
      Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    rw [Equiv.Perm.mul_apply, hsw, hp i (by omega)]
  · rintro ⟨j₁, σ₁⟩ hp₁ ⟨j₂, σ₂⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter] at hp₁ hp₂
    have hm_inv : ∀ (j : Fin (m + 1)) (σ : Equiv.Perm (Fin n)),
        (∀ i : Fin n, m ≤ i.1 → σ i = i) →
        (σ * Equiv.swap (⟨j.1, by omega⟩ : Fin n) ⟨m, by omega⟩)⁻¹ ⟨m, by omega⟩ =
          ⟨j.1, by omega⟩ := by
      intro j σ hσ
      have hσm : σ⁻¹ ⟨m, by omega⟩ = ⟨m, by omega⟩ :=
        (Equiv.symm_apply_eq σ).mpr (hσ ⟨m, by omega⟩ le_rfl).symm
      rw [mul_inv_rev, Equiv.Perm.mul_apply, hσm]
      change (Equiv.swap (⟨j.1, by omega⟩ : Fin n) ⟨m, by omega⟩).symm ⟨m, by omega⟩ =
        ⟨j.1, by omega⟩
      rw [Equiv.symm_swap, Equiv.swap_apply_right]
    have hj : j₁ = j₂ := by
      have := congrArg (fun π : Equiv.Perm (Fin n) => (π⁻¹ ⟨m, by omega⟩).1) heq
      rw [hm_inv j₁ σ₁ hp₁, hm_inv j₂ σ₂ hp₂] at this
      exact Fin.ext this
    subst hj
    have hσ : σ₁ = σ₂ := mul_right_cancel heq
    exact Prod.ext rfl hσ
  · intro π hπ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hπ_r : ∀ z : Fin n, π (π⁻¹ z) = z := fun z => by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    have hlt : (π⁻¹ ⟨m, by omega⟩).1 < m + 1 := by
      by_contra hge
      push Not at hge
      have hfix : π (π⁻¹ ⟨m, by omega⟩) = π⁻¹ ⟨m, by omega⟩ := hπ _ hge
      rw [hπ_r] at hfix
      have hv : m = (π⁻¹ ⟨m, by omega⟩).1 := congrArg Fin.val hfix
      omega
    let j : Fin (m + 1) := ⟨(π⁻¹ ⟨m, by omega⟩).1, hlt⟩
    let σ : Equiv.Perm (Fin n) := π * Equiv.swap ⟨j.1, by omega⟩ ⟨m, by omega⟩
    refine ⟨(j, σ), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter]
      intro i hi
      by_cases him : i.1 = m
      · have hi' : i = ⟨m, by omega⟩ := Fin.ext him
        rw [hi']
        simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        have hj' : (⟨j.1, by omega⟩ : Fin n) = π⁻¹ ⟨m, by omega⟩ := Fin.ext rfl
        rw [hj', hπ_r]
      · have hsw : Equiv.swap (⟨j.1, by omega⟩ : Fin n) ⟨m, by omega⟩ i = i :=
          Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        rw [Equiv.Perm.mul_apply, hsw, hπ i (by omega)]
    · simp only [σ, mul_assoc, Equiv.swap_mul_self, mul_one]
  · intro _ _; rfl

/-- **Fisher–Yates coset induction**:
`fyProd n k * prefixUniformAlg n k = prefixUniformAlg n (k + 1)`. -/
theorem fyProd_mul_prefixUniformAlg_eq_succ {n k : ℕ} (hk : k ≤ n - 1) (hn : 1 ≤ n) :
    fyProd n k hk * prefixUniformAlg n k = prefixUniformAlg n (k + 1) := by
  induction k with
  | zero =>
    simp only [fyProd, one_mul, zero_add]
    unfold prefixUniformAlg
    have h01 : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        ∀ i : Fin n, 0 ≤ i.1 → π i = i) =
        Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        ∀ i : Fin n, 1 ≤ i.1 → π i = i := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i _; exact h i (Nat.zero_le _)
      · intro h i _
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          rw [hi0]
          by_contra hne
          have hgt : 1 ≤ (π ⟨0, by omega⟩).1 := by
            have hne' : (π ⟨0, by omega⟩).1 ≠ 0 := fun hv => hne (Fin.ext hv)
            omega
          have hfix := h (π ⟨0, by omega⟩) hgt
          exact hne (π.injective hfix)
        · exact h i (by omega)
    rw [h01]
    simp
  | succ k ih =>
    simp only [fyProd]
    rw [mul_assoc, adjSwapAlg_eq, add_mul]
    have hsmul1 : MonoidAlgebra.single (1 : Equiv.Perm (Fin n)) ((k + 2 : ℝ)⁻¹) *
        prefixUniformAlg n (k + 1) =
        ((k + 2 : ℝ)⁻¹) • prefixUniformAlg n (k + 1) := by
      rw [show MonoidAlgebra.single (1 : Equiv.Perm (Fin n)) ((k + 2 : ℝ)⁻¹) =
          ((k + 2 : ℝ)⁻¹) • (1 : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) by
          rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
        smul_mul_assoc, one_mul]
    have hsmul2 : MonoidAlgebra.single (adjSwap n ⟨k, by omega⟩) (1 - (k + 2 : ℝ)⁻¹) *
        prefixUniformAlg n (k + 1) =
        (1 - (k + 2 : ℝ)⁻¹) •
          (MonoidAlgebra.single (adjSwap n ⟨k, by omega⟩) (1 : ℝ) *
            prefixUniformAlg n (k + 1)) := by
      rw [show MonoidAlgebra.single (adjSwap n ⟨k, by omega⟩) (1 - (k + 2 : ℝ)⁻¹) =
          (1 - (k + 2 : ℝ)⁻¹) • MonoidAlgebra.single (adjSwap n ⟨k, by omega⟩) (1 : ℝ) by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
        smul_mul_assoc]
    rw [hsmul1, hsmul2, mul_add, mul_smul_comm, mul_smul_comm,
      fyProd_mul_prefixUniformAlg (by omega) le_rfl]
    have hcoset : fyProd n k (by omega) *
        (MonoidAlgebra.single (adjSwap n ⟨k, by omega⟩) (1 : ℝ) * prefixUniformAlg n (k + 1)) =
        ((k + 1 : ℝ)⁻¹) • ∑ j : Fin (k + 1),
          prefixUniformAlg n (k + 1) *
            MonoidAlgebra.single
              (adjSwap n ⟨k, by omega⟩ * Equiv.swap ⟨j.1, by omega⟩ ⟨k, by omega⟩) (1 : ℝ) := by
      conv_lhs => rw [prefixUniformAlg_succ_eq_sum (by omega)]
      rw [mul_smul_comm, mul_smul_comm, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcomm : MonoidAlgebra.single (adjSwap n ⟨k, by omega⟩) (1 : ℝ) *
          prefixUniformAlg n k =
          prefixUniformAlg n k * MonoidAlgebra.single (adjSwap n ⟨k, by omega⟩) (1 : ℝ) := by
        unfold prefixUniformAlg
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        simp only [MonoidAlgebra.single_mul_single, one_mul, mul_one]
        congr 1
        ext x
        simp only [Equiv.Perm.mul_apply]
        by_cases hx : k ≤ x.1
        · have hsx : k ≤ (adjSwap n ⟨k, by omega⟩ x).1 := by
            rw [adjSwap_apply]; split_ifs <;> dsimp at * <;> omega
          rw [hσ x hx, hσ _ hsx]
        · have hσx : (σ x).1 < k := by
            by_contra hge; push Not at hge
            have h1 := hσ (σ x) hge
            have := congrArg Fin.val (σ.injective h1); omega
          have h1 : adjSwap n ⟨k, by omega⟩ (σ x) = σ x :=
            Fin.ext (by rw [adjSwap_apply]; split_ifs <;> dsimp at * <;> omega)
          have h2 : adjSwap n ⟨k, by omega⟩ x = x :=
            Fin.ext (by rw [adjSwap_apply]; split_ifs <;> dsimp at * <;> omega)
          rw [h1, h2]
      rw [← mul_assoc (MonoidAlgebra.single (adjSwap n ⟨k, by omega⟩) 1), hcomm,
        ← mul_assoc (fyProd n k (by omega)), ← mul_assoc (fyProd n k (by omega)),
        ih (by omega), mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
    rw [hcoset, smul_smul]
    have hratio : (1 - ((k + 2 : ℝ)⁻¹)) * ((k + 1 : ℝ)⁻¹) = (k + 2 : ℝ)⁻¹ := by
      have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [hratio, ← smul_add]
    conv_rhs => rw [prefixUniformAlg_succ_eq_sum (m := k + 1) (by omega), Fin.sum_univ_castSucc]
    have hkcast : ((k + 1 : ℕ) : ℝ) + 1 = (k + 2 : ℝ) := by push_cast; ring
    rw [hkcast]
    congr 1
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hcoset_eq : ∃ τ : Equiv.Perm (Fin n),
          (∀ i : Fin n, k + 1 ≤ i.1 → τ i = i) ∧
          τ * Equiv.swap ⟨j.1, by omega⟩ ⟨k + 1, by omega⟩ =
            adjSwap n ⟨k, by omega⟩ * Equiv.swap ⟨j.1, by omega⟩ ⟨k, by omega⟩ := by
        let τ := Equiv.swap (⟨j.1, by omega⟩ : Fin n) ⟨k, by omega⟩
        refine ⟨τ, ?_, ?_⟩
        · intro i hi
          exact Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        · ext x
          simp only [τ, Equiv.Perm.mul_apply, adjSwap_eq]
          by_cases hjk : j.1 = k
          · have hjeq : (⟨j.1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext hjk
            rw [hjeq, Equiv.swap_self]
            rfl
          · have hne_jk : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨k, by omega⟩ := fun h =>
              hjk (congrArg Fin.val h)
            have hne_j1 : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨k + 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hne_k1 : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            by_cases hx1 : x = ⟨j.1, by omega⟩
            · rw [hx1]
              simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_j1.symm hne_k1.symm]
            · by_cases hx2 : x = ⟨k, by omega⟩
              · rw [hx2]
                simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_jk.symm hne_k1,
                  Equiv.swap_apply_of_ne_of_ne hne_jk hne_j1]
              · by_cases hx3 : x = ⟨k + 1, by omega⟩
                · rw [hx3]
                  simp [Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne hne_j1.symm hne_k1.symm, Equiv.swap_apply_left]
                · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx3,
                    Equiv.swap_apply_of_ne_of_ne hx1 hx2,
                    Equiv.swap_apply_of_ne_of_ne hx2 hx3]
      rcases hcoset_eq with ⟨τ, hτ, hτeq⟩
      have hright : prefixUniformAlg n (k + 1) * MonoidAlgebra.single τ (1 : ℝ) =
          prefixUniformAlg n (k + 1) := by
        unfold prefixUniformAlg
        rw [Finset.sum_mul]
        simp_rw [MonoidAlgebra.single_mul_single, mul_one]
        let S := Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          ∀ i : Fin n, k + 1 ≤ i.1 → π i = i
        refine Finset.sum_bij (fun π _ => π * τ) ?_ ?_ ?_ ?_
        · intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          intro i hi; rw [Equiv.Perm.mul_apply, hτ i hi, hπ i hi]
        · intro _ _ _ _ h; exact mul_right_cancel h
        · intro π hπ
          refine ⟨π * τ⁻¹, ?_, inv_mul_cancel_right π τ⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          intro i hi
          have hτinv : τ⁻¹ i = i := (Equiv.symm_apply_eq τ).mpr (hτ i hi).symm
          rw [Equiv.Perm.mul_apply, hτinv, hπ i hi]
        · intro _ _; rfl
      let jn : Fin n := ⟨j.1, by omega⟩
      let kn : Fin n := ⟨k, by omega⟩
      let k1n : Fin n := ⟨k + 1, by omega⟩
      calc
        prefixUniformAlg n (k + 1) *
            MonoidAlgebra.single (adjSwap n ⟨k, by omega⟩ * Equiv.swap jn kn) (1 : ℝ)
          = prefixUniformAlg n (k + 1) *
              (MonoidAlgebra.single τ (1 : ℝ) *
                MonoidAlgebra.single (Equiv.swap jn k1n) (1 : ℝ)) := by
            rw [MonoidAlgebra.single_mul_single, one_mul, hτeq]
        _ = (prefixUniformAlg n (k + 1) * MonoidAlgebra.single τ (1 : ℝ)) *
              MonoidAlgebra.single (Equiv.swap jn k1n) (1 : ℝ) := by
            rw [mul_assoc]
        _ = prefixUniformAlg n (k + 1) *
              MonoidAlgebra.single (Equiv.swap jn k1n) (1 : ℝ) := by
            rw [hright]
    · simp only [Fin.val_last, Equiv.swap_self]
      change prefixUniformAlg n (k + 1) =
        prefixUniformAlg n (k + 1) * MonoidAlgebra.single (1 : Equiv.Perm (Fin n)) (1 : ℝ)
      rw [← MonoidAlgebra.one_def, mul_one]

/-- `wireProd (embedPerm n (revPerm n)) (upwardSweep (n + 1) n le_rfl)`
equals `fyProd (n + 1) n le_rfl`. -/
theorem wireProd_sweep_revPerm_eq_fyProd (n : ℕ) :
    wireProd (embedPerm n (revPerm n)) (upwardSweep (n + 1) n le_rfl) =
      fyProd (n + 1) n le_rfl := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ n) (w : Equiv.Perm (Fin (n + 1))),
      (w ⟨k, by omega⟩).1 = n →
      (∀ r : Fin (n + 1), r.1 < k → (w r).1 = n - 1 - r.1) →
      wireProd w (upwardSweep (n + 1) k hk) = fyProd (n + 1) k hk by
    refine h n le_rfl (embedPerm n (revPerm n)) ?_ ?_
    · simp [embedPerm_apply]
    · intro r hr; simp [embedPerm_apply, hr, revPerm_apply]
  intro k
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
    intro hk w hwk hbelow
    simp only [upwardSweep, wireProd, fyProd]
    have hval1 : (w ⟨k + 1, by omega⟩).1 = n := hwk
    have hval0 : (w ⟨k, by omega⟩).1 = n - 1 - k := hbelow ⟨k, by omega⟩ (Nat.lt_succ_self k)
    have hweight : (((w ⟨k + 1, by omega⟩).1 : ℝ) - ((w ⟨k, by omega⟩).1 : ℝ) + 1) =
        (k + 2 : ℝ) := by
      rw [hval1, hval0]
      have hle : k + 1 ≤ n := hk
      have hcast : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]; ring
    rw [hweight]
    congr 1
    refine ih (by omega) (w * adjSwap (n + 1) ⟨k, by omega⟩) ?_ ?_
    · simp only [Equiv.Perm.mul_apply]
      have hsw : adjSwap (n + 1) ⟨k, by omega⟩ ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ :=
        Fin.ext (by rw [adjSwap_apply]; simp)
      rw [hsw, hwk]
    · intro r hr
      simp only [Equiv.Perm.mul_apply]
      have hfix : adjSwap (n + 1) ⟨k, by omega⟩ r = r :=
        Fin.ext (by rw [adjSwap_apply]; split_ifs <;> dsimp at * <;> omega)
      rw [hfix]
      exact hbelow r (by omega)

end Papers.arxiv_2606_10230
