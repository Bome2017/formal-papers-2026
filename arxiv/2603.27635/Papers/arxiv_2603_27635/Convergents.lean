module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea Catalina Chitu, Gabriela Ileana
   Sebe, Dan Lascu, "Sharp Hausdorff Dimension Bounds for Sets with Bounded and Growing Digits
   in $N$-expansions", arXiv:2603.27635, https://arxiv.org/abs/2603.27635. Original paper
   Copyright © 2026 Andreea Catalina Chitu, Gabriela Ileana Sebe, Dan Lascu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2603_27635.Basic

import Mathlib.Tactic.Positivity

/-!
# Convergents, Möbius Representation, and Denominator Growth for $N$-Expansions

This module develops the convergent recurrences `p_n`, `q_n`, the determinant identity
`p_{n-1} q_n - p_n q_{n-1} = (-N)^n`, the Möbius map representation `x = M_n(T_N^n(x))`,
the irrationality descent criterion, constant-digit quadratic-irrational witnesses, and
Lemma 3.1 (denominator growth bounds) from Sections 2.1 and 3 of `arXiv:2603.27635`.

## Main declarations

- **Convergents & determinant**: `extendWord`, `nExpansionNumAux`, `nExpansionNum`,
  `nExpansionDenAux`, `nExpansionDen`, `nExpansion_det_aux`, `nExpansion_det`.
- **Möbius map & irrationality**: `nExpansionMobius`, `nExpansionMobius_step`,
  `nExpansionMobius_sub`, `eq_nExpansionMobius_iterate`, `iterate_and_digit_nExpansionMobius`,
  `irrational_of_forall_iterate_mem_Ioo`, `constantDigitPoint`, `constantDigitPoint_spec`,
  `not_uniformLargeDigitsSet_subset_growingDigitsSet`.
- **Denominator growth (Lemma 3.1)**: `mul_nExpansionDen_pred_le`, `pow_le_nExpansionDen`,
  `pow_mul_two_pow_pred_le_sq_nExpansionDen`, `two_mul_rpow_le_nExpansionDen`.

## Source correspondence

- Section 2.1, `\eqref{eq:p-recursion}`–`\eqref{eq:q-recursion}` (lines 178–186):
  `nExpansionNumAux`, `nExpansionNum`, `nExpansionDenAux`, `nExpansionDen`.
- Section 2.1, `\eqref{eq:determinant}` (line 191): `nExpansion_det_aux`, `nExpansion_det`.
- Section 3, Lemma 3.1 (`\label{lemma:q-growth}`, lines 198–205):
  `mul_nExpansionDen_pred_le`, `pow_le_nExpansionDen`, `two_mul_rpow_le_nExpansionDen`,
  and their `extendWord` specializations.

## Formalization Notes

See `README.md#formalization-notes` (Section 1, line 114):
`not_uniformLargeDigitsSet_subset_growingDigitsSet` disproves `F_{α,N} ⊆ F_N` via
`constantDigitPoint`.
-/

public section

namespace Papers.arxiv_2603_27635

/-! ### Finite words, convergents, and determinant identity -/

/-- Extends a finite digit word `w : Fin n → ℕ` to `ℕ → ℕ` by padding with zeros from `n` onward. -/
def extendWord {n : ℕ} (w : Fin n → ℕ) : ℕ → ℕ :=
  fun i ↦ if h : i < n then w ⟨i, h⟩ else 0

theorem extendWord_def {n : ℕ} (w : Fin n → ℕ) (i : ℕ) :
    extendWord w i = if h : i < n then w ⟨i, h⟩ else 0 := by rfl

@[simp, grind =] theorem extendWord_of_lt {n : ℕ} (w : Fin n → ℕ) {i : ℕ} (hi : i < n) :
    extendWord w i = w ⟨i, hi⟩ := by
  simp [extendWord, hi]

@[grind =] theorem extendWord_fin {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    extendWord w i = w i := by
  simp only [Fin.is_lt, extendWord_of_lt, Fin.eta]

@[simp, grind =] theorem extendWord_of_le {n : ℕ} (w : Fin n → ℕ) {i : ℕ} (hi : n ≤ i) :
    extendWord w i = 0 := by
  simp [extendWord, Nat.not_lt.mpr hi]

/-- Shifted numerator sequence `(p_{-1}, p_0, p_1, …)` for a 0-indexed digit sequence `ε`. -/
def nExpansionNumAux (N : ℕ) (ε : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => ε k * nExpansionNumAux N ε (k + 1) + N * nExpansionNumAux N ε k

/-- Convergent numerator `p_n(ε_1, …, ε_n)` for a 0-indexed digit sequence `ε`. -/
def nExpansionNum (N : ℕ) (ε : ℕ → ℕ) (n : ℕ) : ℕ := nExpansionNumAux N ε (n + 1)

/-- Shifted denominator sequence `(q_{-1}, q_0, q_1, …)` for a 0-indexed digit sequence `ε`. -/
def nExpansionDenAux (N : ℕ) (ε : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => ε k * nExpansionDenAux N ε (k + 1) + N * nExpansionDenAux N ε k

/-- Convergent denominator `q_n(ε_1, …, ε_n)` for a 0-indexed digit sequence `ε`. -/
def nExpansionDen (N : ℕ) (ε : ℕ → ℕ) (n : ℕ) : ℕ := nExpansionDenAux N ε (n + 1)

theorem nExpansionNum_def (N : ℕ) (ε : ℕ → ℕ) (n : ℕ) :
    nExpansionNum N ε n = nExpansionNumAux N ε (n + 1) := by rfl

theorem nExpansionDen_def (N : ℕ) (ε : ℕ → ℕ) (n : ℕ) :
    nExpansionDen N ε n = nExpansionDenAux N ε (n + 1) := by rfl

@[simp, grind =] theorem nExpansionNumAux_zero (N : ℕ) (ε : ℕ → ℕ) :
    nExpansionNumAux N ε 0 = 1 := by rfl

@[simp, grind =] theorem nExpansionNum_zero (N : ℕ) (ε : ℕ → ℕ) :
    nExpansionNum N ε 0 = 0 := by rfl

@[simp, grind =] theorem nExpansionNum_one (N : ℕ) (ε : ℕ → ℕ) :
    nExpansionNum N ε 1 = N := by
  simp [nExpansionNum, nExpansionNumAux]

@[simp, grind =] theorem nExpansionNumAux_succ (N : ℕ) (ε : ℕ → ℕ) (k : ℕ) :
    nExpansionNumAux N ε (k + 1) = nExpansionNum N ε k := by rfl

/-- Unified one-step recurrence `p_{k+1} = ε_k p_k + N p_{k-1}` valid for all `k : ℕ`. -/
theorem nExpansionNum_succ_eq_aux (N : ℕ) (ε : ℕ → ℕ) (k : ℕ) :
    nExpansionNum N ε (k + 1) = ε k * nExpansionNum N ε k + N * nExpansionNumAux N ε k := by rfl

@[simp, grind =] theorem nExpansionNum_add_two (N : ℕ) (ε : ℕ → ℕ) (k : ℕ) :
    nExpansionNum N ε (k + 2) =
      ε (k + 1) * nExpansionNum N ε (k + 1) + N * nExpansionNum N ε k := by rfl

@[simp, grind =] theorem nExpansionDenAux_zero (N : ℕ) (ε : ℕ → ℕ) :
    nExpansionDenAux N ε 0 = 0 := by rfl

@[simp, grind =] theorem nExpansionDen_zero (N : ℕ) (ε : ℕ → ℕ) :
    nExpansionDen N ε 0 = 1 := by rfl

@[simp, grind =] theorem nExpansionDen_one (N : ℕ) (ε : ℕ → ℕ) :
    nExpansionDen N ε 1 = ε 0 := by
  simp [nExpansionDen, nExpansionDenAux]

@[simp, grind =] theorem nExpansionDenAux_succ (N : ℕ) (ε : ℕ → ℕ) (k : ℕ) :
    nExpansionDenAux N ε (k + 1) = nExpansionDen N ε k := by rfl

/-- Unified one-step recurrence `q_{k+1} = ε_k q_k + N q_{k-1}` valid for all `k : ℕ`. -/
theorem nExpansionDen_succ_eq_aux (N : ℕ) (ε : ℕ → ℕ) (k : ℕ) :
    nExpansionDen N ε (k + 1) = ε k * nExpansionDen N ε k + N * nExpansionDenAux N ε k := by rfl

@[simp, grind =] theorem nExpansionDen_add_two (N : ℕ) (ε : ℕ → ℕ) (k : ℕ) :
    nExpansionDen N ε (k + 2) =
      ε (k + 1) * nExpansionDen N ε (k + 1) + N * nExpansionDen N ε k := by rfl

/-- `nExpansionNumAux N ε n` depends only on digits at indices `i` with `i + 1 < n`. -/
theorem nExpansionNumAux_congr {N : ℕ} {ε ε' : ℕ → ℕ} :
    ∀ {n : ℕ}, (∀ i, i + 1 < n → ε i = ε' i) → nExpansionNumAux N ε n = nExpansionNumAux N ε' n
  | 0, _ | 1, _ => rfl
  | k + 2, h => by
    simp only [nExpansionNumAux, h k (by omega),
      nExpansionNumAux_congr (n := k + 1) (fun i hi ↦ h i (by omega)),
      nExpansionNumAux_congr (n := k) (fun i hi ↦ h i (by omega))]

/-- `nExpansionNum N ε n` depends only on the first `n` digits `ε 0, …, ε (n - 1)`. -/
theorem nExpansionNum_congr {N : ℕ} {ε ε' : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, ε i = ε' i) :
    nExpansionNum N ε n = nExpansionNum N ε' n :=
  nExpansionNumAux_congr fun i hi ↦ h i (Nat.lt_of_succ_lt_succ hi)

/-- `nExpansionDenAux N ε n` depends only on digits at indices `i` with `i + 1 < n`. -/
theorem nExpansionDenAux_congr {N : ℕ} {ε ε' : ℕ → ℕ} :
    ∀ {n : ℕ}, (∀ i, i + 1 < n → ε i = ε' i) → nExpansionDenAux N ε n = nExpansionDenAux N ε' n
  | 0, _ | 1, _ => rfl
  | k + 2, h => by
    simp only [nExpansionDenAux, h k (by omega),
      nExpansionDenAux_congr (n := k + 1) (fun i hi ↦ h i (by omega)),
      nExpansionDenAux_congr (n := k) (fun i hi ↦ h i (by omega))]

/-- `nExpansionDen N ε n` depends only on the first `n` digits `ε 0, …, ε (n - 1)`. -/
theorem nExpansionDen_congr {N : ℕ} {ε ε' : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, ε i = ε' i) :
    nExpansionDen N ε n = nExpansionDen N ε' n :=
  nExpansionDenAux_congr fun i hi ↦ h i (Nat.lt_of_succ_lt_succ hi)

private lemma extendWord_snoc_of_lt {n : ℕ} (w : Fin n → ℕ) (k : ℕ) {i : ℕ} (hin : i < n) :
    extendWord (Fin.snoc w k) i = extendWord w i := by
  rw [extendWord_of_lt _ (Nat.lt_succ_of_lt hin), extendWord_of_lt _ hin]
  have hcast : (⟨i, Nat.lt_succ_of_lt hin⟩ : Fin (n + 1)) = (⟨i, hin⟩ : Fin n).castSucc := rfl
  rw [hcast, Fin.snoc_castSucc]

/-- Appending a digit `k` via `Fin.snoc` preserves `nExpansionNumAux` at index `n`. -/
theorem nExpansionNumAux_extendWord_snoc (N : ℕ) {n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    nExpansionNumAux N (extendWord (Fin.snoc w k)) n = nExpansionNumAux N (extendWord w) n :=
  nExpansionNumAux_congr fun _ hi ↦ extendWord_snoc_of_lt w k (by omega)

/-- Appending a digit `k` via `Fin.snoc` preserves `nExpansionDenAux` at index `n`. -/
theorem nExpansionDenAux_extendWord_snoc (N : ℕ) {n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    nExpansionDenAux N (extendWord (Fin.snoc w k)) n = nExpansionDenAux N (extendWord w) n :=
  nExpansionDenAux_congr fun _ hi ↦ extendWord_snoc_of_lt w k (by omega)

/-- Appending a digit `k` via `Fin.snoc` preserves the order-`n` numerator `p_n`. -/
theorem nExpansionNum_extendWord_snoc_prev (N : ℕ) {n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    nExpansionNum N (extendWord (Fin.snoc w k)) n = nExpansionNum N (extendWord w) n :=
  nExpansionNum_congr fun _ hin ↦ extendWord_snoc_of_lt w k hin

/-- Appending a digit `k` via `Fin.snoc` preserves the order-`n` denominator `q_n`. -/
theorem nExpansionDen_extendWord_snoc_prev (N : ℕ) {n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    nExpansionDen N (extendWord (Fin.snoc w k)) n = nExpansionDen N (extendWord w) n :=
  nExpansionDen_congr fun _ hin ↦ extendWord_snoc_of_lt w k hin

/-- Recurrence for the numerator `p_{n+1}` of an extended word `Fin.snoc w k`. -/
theorem nExpansionNum_extendWord_snoc (N : ℕ) {n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    nExpansionNum N (extendWord (Fin.snoc w k)) (n + 1) =
      k * nExpansionNum N (extendWord w) n + N * nExpansionNumAux N (extendWord w) n := by
  rw [nExpansionNum_succ_eq_aux, nExpansionNum_extendWord_snoc_prev,
    nExpansionNumAux_extendWord_snoc, extendWord_of_lt _ (Nat.lt_succ_self n)]
  have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [hlast, Fin.snoc_last]

/-- Recurrence for the denominator `q_{n+1}` of an extended word `Fin.snoc w k`. -/
theorem nExpansionDen_extendWord_snoc (N : ℕ) {n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    nExpansionDen N (extendWord (Fin.snoc w k)) (n + 1) =
      k * nExpansionDen N (extendWord w) n + N * nExpansionDenAux N (extendWord w) n := by
  rw [nExpansionDen_succ_eq_aux, nExpansionDen_extendWord_snoc_prev,
    nExpansionDenAux_extendWord_snoc, extendWord_of_lt _ (Nat.lt_succ_self n)]
  have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [hlast, Fin.snoc_last]

/-- For positive digits, every convergent denominator `q_n` is strictly positive. -/
theorem nExpansionDen_pos {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hε : ∀ i < n, 1 ≤ ε i) :
    0 < nExpansionDen N ε n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [nExpansionDen_succ_eq_aux]
    exact Nat.add_pos_left (Nat.mul_pos (hε k (Nat.lt_succ_self k))
      (ih fun i hi ↦ hε i (Nat.lt_succ_of_lt hi))) _

/-- For `1 ≤ N`, `1 ≤ n`, and `N ≤ ε i` (`i < n`), the numerator `p_n` is strictly positive. -/
theorem nExpansionNum_pos {N : ℕ} {ε : ℕ → ℕ} (hN : 1 ≤ N) :
    ∀ {n : ℕ}, 1 ≤ n → (∀ i < n, N ≤ ε i) → 0 < nExpansionNum N ε n
  | 0, hn, _ => by omega
  | 1, _, _ => by simp only [nExpansionNum_one]; omega
  | k + 2, _, hε => by
    rw [nExpansionNum_add_two]
    exact Nat.add_pos_left (Nat.mul_pos (lt_of_lt_of_le hN (hε (k + 1) (by omega)))
      (nExpansionNum_pos hN (by omega) fun i hi ↦ hε i (by omega))) _

/-- When every digit `ε i` (`i < n`) is at least `N`, `p_n ≤ q_n`. -/
theorem nExpansionNum_le_nExpansionDen {N : ℕ} {ε : ℕ → ℕ} :
    ∀ {n : ℕ}, (∀ i < n, N ≤ ε i) → nExpansionNum N ε n ≤ nExpansionDen N ε n
  | 0, _ => by simp
  | 1, hε => by simpa using hε 0 Nat.zero_lt_one
  | k + 2, hε => by
    rw [nExpansionNum_add_two, nExpansionDen_add_two]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (nExpansionNum_le_nExpansionDen fun i hi ↦ hε i (by omega)))
      (Nat.mul_le_mul_left _ (nExpansionNum_le_nExpansionDen fun i hi ↦ hε i (by omega)))

/-- For `1 ≤ N`, `2 ≤ n`, and `N ≤ ε i` (`i < n`), `p_n < q_n` holds strictly. -/
theorem nExpansionNum_lt_nExpansionDen {N : ℕ} {ε : ℕ → ℕ} (hN : 1 ≤ N) :
    ∀ {n : ℕ}, 2 ≤ n → (∀ i < n, N ≤ ε i) → nExpansionNum N ε n < nExpansionDen N ε n
  | 0, hn, _ | 1, hn, _ => by omega
  | 2, _, hε => by
    simp only [nExpansionNum_add_two, Nat.zero_add, nExpansionNum_one, nExpansionNum_zero,
      nExpansionDen_add_two, nExpansionDen_one, nExpansionDen_zero]
    have h0 : N ≤ ε 0 := hε 0 (by omega)
    nlinarith
  | k + 3, _, hε => by
    rw [nExpansionNum_add_two, nExpansionDen_add_two]
    have hlt := nExpansionNum_lt_nExpansionDen hN (n := k + 2) (by omega) fun i hi ↦ hε i (by omega)
    have hle := nExpansionNum_le_nExpansionDen (N := N) (n := k + 1) fun i hi ↦ hε i (by omega)
    have he : 0 < ε (k + 2) := lt_of_lt_of_le hN (hε (k + 2) (by omega))
    nlinarith

/-- For all `n : ℕ`, if `N ≤ ε i` for `i < n`, then `p_n + p_{n-1} ≤ q_n + q_{n-1}`. -/
theorem nExpansionNum_add_aux_le_den_add_aux {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hε : ∀ i < n, N ≤ ε i) :
    nExpansionNum N ε n + nExpansionNumAux N ε n ≤
      nExpansionDen N ε n + nExpansionDenAux N ε n := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [nExpansionNumAux_succ, nExpansionDenAux_succ]
    exact Nat.add_le_add (nExpansionNum_le_nExpansionDen hε)
      (nExpansionNum_le_nExpansionDen fun i hi ↦ hε i (Nat.lt_succ_of_lt hi))

/-- Determinant identity `p_{n-1} q_n - p_n q_{n-1} = (-N)^n` for all `n : ℕ`. -/
theorem nExpansion_det_aux (N : ℕ) (ε : ℕ → ℕ) (n : ℕ) :
    (nExpansionNumAux N ε n : ℤ) * (nExpansionDen N ε n : ℤ) -
        (nExpansionNum N ε n : ℤ) * (nExpansionDenAux N ε n : ℤ) = (-(N : ℤ)) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [nExpansionNumAux_succ, nExpansionDenAux_succ, nExpansionNum_succ_eq_aux,
      nExpansionDen_succ_eq_aux, pow_succ', ← ih]
    push_cast; ring

/-- Determinant identity `p_{n-1} q_n - p_n q_{n-1} = (-N)^n` in `1 ≤ n` form. -/
theorem nExpansion_det (N : ℕ) (ε : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (nExpansionNum N ε (n - 1) : ℤ) * (nExpansionDen N ε n : ℤ) -
        (nExpansionNum N ε n : ℤ) * (nExpansionDen N ε (n - 1) : ℤ) = (-(N : ℤ)) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using nExpansion_det_aux N ε (k + 1)

/-- Real-cast version of the determinant identity `p_{n-1} q_n - p_n q_{n-1} = (-N)^n`. -/
theorem nExpansion_det_aux_real (N : ℕ) (ε : ℕ → ℕ) (n : ℕ) :
    (nExpansionNumAux N ε n : ℝ) * (nExpansionDen N ε n : ℝ) -
        (nExpansionNum N ε n : ℝ) * (nExpansionDenAux N ε n : ℝ) = (-(N : ℝ)) ^ n := by
  exact_mod_cast nExpansion_det_aux N ε n

/-! ### Möbius representation and irrationality descent -/

/-- The order-`n` Möbius transformation `(p_n + t p_{n-1}) / (q_n + t q_{n-1})` associated with a
digit sequence `ε`. -/
noncomputable def nExpansionMobius (N : ℕ) (ε : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  ((nExpansionNum N ε n : ℝ) + t * (nExpansionNumAux N ε n : ℝ)) /
    ((nExpansionDen N ε n : ℝ) + t * (nExpansionDenAux N ε n : ℝ))

theorem nExpansionMobius_def (N : ℕ) (ε : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    nExpansionMobius N ε n t = ((nExpansionNum N ε n : ℝ) + t * (nExpansionNumAux N ε n : ℝ)) /
      ((nExpansionDen N ε n : ℝ) + t * (nExpansionDenAux N ε n : ℝ)) := by rfl

@[simp, grind =] theorem nExpansionMobius_zero (N : ℕ) (ε : ℕ → ℕ) (t : ℝ) :
    nExpansionMobius N ε 0 t = t := by
  simp [nExpansionMobius]

/-- `nExpansionMobius N ε n t` depends only on the first `n` digits `ε 0, …, ε (n - 1)`. -/
theorem nExpansionMobius_congr {N : ℕ} {ε ε' : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, ε i = ε' i)
    (t : ℝ) : nExpansionMobius N ε n t = nExpansionMobius N ε' n t := by
  rw [nExpansionMobius_def, nExpansionMobius_def, nExpansionNum_congr h, nExpansionDen_congr h,
    nExpansionNumAux_congr fun i hi ↦ h i (by omega),
    nExpansionDenAux_congr fun i hi ↦ h i (by omega)]

/-- Positivity of `q_n + t q_{n-1}` for `t ≥ 0` and positive digits `1 ≤ ε i` (`i < n`). -/
theorem nExpansionMobius_den_pos (N : ℕ) {ε : ℕ → ℕ} {n : ℕ} (hε : ∀ i < n, 1 ≤ ε i) {t : ℝ}
    (ht : 0 ≤ t) : 0 < (nExpansionDen N ε n : ℝ) + t * (nExpansionDenAux N ε n : ℝ) :=
  add_pos_of_pos_of_nonneg (by exact_mod_cast nExpansionDen_pos hε)
    (mul_nonneg ht (Nat.cast_nonneg _))

/-- For `1 ≤ N`, `N ≤ ε i` (`i < n`), and `t ∈ (0, 1)`, `nExpansionMobius N ε n t ∈ (0, 1)`. -/
theorem nExpansionMobius_mem_Ioo {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hN : 1 ≤ N)
    (hε : ∀ i < n, N ≤ ε i) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    nExpansionMobius N ε n t ∈ Set.Ioo 0 1 := by
  have hden := nExpansionMobius_den_pos N (fun i hi ↦ hN.trans (hε i hi)) ht.1.le
  rw [nExpansionMobius_def, Set.mem_Ioo, lt_div_iff₀ hden, div_lt_iff₀ hden, zero_mul, one_mul]
  match n with
  | 0 => simpa using ht
  | 1 =>
    simp only [nExpansionNum_one, nExpansionNumAux_succ, nExpansionNum_zero, Nat.cast_zero,
      mul_zero, add_zero, nExpansionDen_one, nExpansionDenAux_succ, nExpansionDen_zero,
      Nat.cast_one, mul_one]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have he0 : (N : ℝ) ≤ (ε 0 : ℝ) := by exact_mod_cast hε 0 Nat.zero_lt_one
    exact ⟨hN_pos, by linarith [ht.1]⟩
  | k + 2 =>
    simp only [nExpansionNumAux_succ, nExpansionDenAux_succ]
    have hp_pos : (0 : ℝ) < (nExpansionNum N ε (k + 2) : ℝ) := by
      exact_mod_cast nExpansionNum_pos hN (by omega) hε
    have hp_aux_nonneg : 0 ≤ t * (nExpansionNum N ε (k + 1) : ℝ) :=
      mul_nonneg ht.1.le (Nat.cast_nonneg _)
    have hp_lt_q : (nExpansionNum N ε (k + 2) : ℝ) < (nExpansionDen N ε (k + 2) : ℝ) := by
      exact_mod_cast nExpansionNum_lt_nExpansionDen hN (by omega) hε
    have hp1_le_q1 : (nExpansionNum N ε (k + 1) : ℝ) ≤ (nExpansionDen N ε (k + 1) : ℝ) := by
      exact_mod_cast nExpansionNum_le_nExpansionDen fun i hi ↦ hε i (Nat.lt_succ_of_lt hi)
    have hmul := mul_le_mul_of_nonneg_left hp1_le_q1 ht.1.le
    exact ⟨by linarith, by linarith⟩

/-- One-step composition identity `M_n(N / (ε_n + t)) = M_{n+1}(t)` when `ε_n + t ≠ 0`. -/
theorem nExpansionMobius_step (N : ℕ) (ε : ℕ → ℕ) (n : ℕ) {t : ℝ} (hu : (ε n : ℝ) + t ≠ 0) :
    nExpansionMobius N ε n ((N : ℝ) / ((ε n : ℝ) + t)) = nExpansionMobius N ε (n + 1) t := by
  rw [nExpansionMobius_def, nExpansionMobius_def, nExpansionNum_succ_eq_aux,
    nExpansionDen_succ_eq_aux, nExpansionNumAux_succ, nExpansionDenAux_succ]
  push_cast
  have hnum : (nExpansionNum N ε n : ℝ) +
      (N : ℝ) / ((ε n : ℝ) + t) * (nExpansionNumAux N ε n : ℝ) =
      ((ε n : ℝ) * (nExpansionNum N ε n : ℝ) + (N : ℝ) * (nExpansionNumAux N ε n : ℝ) +
        t * (nExpansionNum N ε n : ℝ)) / ((ε n : ℝ) + t) := by
    field_simp [hu]; ring
  have hden : (nExpansionDen N ε n : ℝ) +
      (N : ℝ) / ((ε n : ℝ) + t) * (nExpansionDenAux N ε n : ℝ) =
      ((ε n : ℝ) * (nExpansionDen N ε n : ℝ) + (N : ℝ) * (nExpansionDenAux N ε n : ℝ) +
        t * (nExpansionDen N ε n : ℝ)) / ((ε n : ℝ) + t) := by
    field_simp [hu]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hu]

/-- Difference of two values of `nExpansionMobius N ε n`, governed by the determinant `(-N)^n`. -/
theorem nExpansionMobius_sub {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hε : ∀ i < n, 1 ≤ ε i)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    nExpansionMobius N ε n t₂ - nExpansionMobius N ε n t₁ =
      (-(N : ℝ)) ^ n * (t₂ - t₁) /
        (((nExpansionDen N ε n : ℝ) + t₂ * (nExpansionDenAux N ε n : ℝ)) *
          ((nExpansionDen N ε n : ℝ) + t₁ * (nExpansionDenAux N ε n : ℝ))) := by
  have hd₁ := (nExpansionMobius_den_pos N hε ht₁).ne'
  have hd₂ := (nExpansionMobius_den_pos N hε ht₂).ne'
  rw [nExpansionMobius_def, nExpansionMobius_def, div_sub_div _ _ hd₂ hd₁]
  congr 1
  linear_combination (t₂ - t₁) * nExpansion_det_aux_real N ε n

/-- Representation `x = M_n(T_N^n(x))` when the first `n` iterates are positive and match `ε`. -/
theorem eq_nExpansionMobius_iterate_of_pos {N : ℕ} {x : ℝ} {ε : ℕ → ℕ} {n : ℕ} (hN : 1 ≤ N)
    (hpos : ∀ k < n, 0 < (nExpansionMap N)^[k] x)
    (hε : ∀ i < n, nExpansionDigit N (i + 1) x = ε i) :
    x = nExpansionMobius N ε n ((nExpansionMap N)^[n] x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hx_k := ih (fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj))
      (fun i hi ↦ hε i (Nat.lt_succ_of_lt hi))
    have hy_pos : 0 < (nExpansionMap N)^[k] x := hpos k (Nat.lt_succ_self k)
    have hdiv : (N : ℝ) / ((nExpansionMap N)^[k] x) =
        (ε k : ℝ) + (nExpansionMap N)^[k + 1] x := by
      rw [← hε k (Nat.lt_succ_self k)]; exact div_iterate_eq_digit_add_iterate hy_pos
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hu_pos : 0 < (ε k : ℝ) + (nExpansionMap N)^[k + 1] x := hdiv ▸ div_pos hN_pos hy_pos
    have hy_eq : (nExpansionMap N)^[k] x =
        (N : ℝ) / ((ε k : ℝ) + (nExpansionMap N)^[k + 1] x) := by
      rw [← hdiv, div_div_cancel₀ hN_pos.ne']
    exact hx_k.trans ((congrArg (nExpansionMobius N ε k) hy_eq).trans
      (nExpansionMobius_step N ε k hu_pos.ne'))

/-- Every irrational `x ∈ (0, 1)` with first `n` digits `ε` satisfies `x = M_n(T_N^n(x))`. -/
theorem eq_nExpansionMobius_iterate {N : ℕ} {x : ℝ} {ε : ℕ → ℕ} {n : ℕ} (hN : 1 ≤ N)
    (hx : x ∈ Set.Ioo 0 1) (hirr : Irrational x)
    (hε : ∀ i < n, nExpansionDigit N (i + 1) x = ε i) :
    x = nExpansionMobius N ε n ((nExpansionMap N)^[n] x) :=
  eq_nExpansionMobius_iterate_of_pos hN
    (fun k _ ↦ (iterate_nExpansionMap_mem_Ioo hN hx hirr k).1) hε

/-- For `1 ≤ N`, `N ≤ ε i` (`i < n`), and `t ∈ (0, 1)`, `M_n(t)` has `n`-th iterate `t` and first
`n` digits `ε 0, …, ε (n - 1)`. -/
theorem iterate_and_digit_nExpansionMobius {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hN : 1 ≤ N)
    (hε : ∀ i < n, N ≤ ε i) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (nExpansionMap N)^[n] (nExpansionMobius N ε n t) = t ∧
      ∀ i < n, nExpansionDigit N (i + 1) (nExpansionMobius N ε n t) = ε i := by
  induction n generalizing t with
  | zero => simp
  | succ k ih =>
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hek : (N : ℝ) ≤ (ε k : ℝ) := by exact_mod_cast hε k (Nat.lt_succ_self k)
    have hu_pos : 0 < (ε k : ℝ) + t := by linarith [ht.1]
    set t' : ℝ := (N : ℝ) / ((ε k : ℝ) + t)
    have ht' : t' ∈ Set.Ioo 0 1 :=
      ⟨div_pos hN_pos hu_pos, (div_lt_one hu_pos).mpr (by linarith [ht.1])⟩
    have hstep := (nExpansionMobius_step N ε k hu_pos.ne').symm
    obtain ⟨hiter_k, hdig_k⟩ := ih (fun i hi ↦ hε i (Nat.lt_succ_of_lt hi)) ht'
    have hdiv_t' : (N : ℝ) / t' = (ε k : ℝ) + t := div_div_cancel₀ hN_pos.ne'
    have hfl_t' : ⌊(N : ℝ) / t'⌋ = (ε k : ℤ) := by
      rw [hdiv_t', Int.floor_eq_iff, Int.cast_natCast]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [hstep, Function.iterate_succ_apply', hiter_k, nExpansionMap_of_ne_zero N ht'.1.ne',
        hfl_t', hdiv_t', Int.cast_natCast]; ring
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hik | rfl
      · rw [hstep]; exact hdig_k i hik
      · rw [hstep, nExpansionDigit_succ, hiter_k, hfl_t', Int.toNat_natCast]

/-- For `t ∈ (0, 1)` and admissible digits, `(nExpansionMap N)^[n] (M_n(t)) = t`. -/
theorem iterate_nExpansionMap_nExpansionMobius {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hN : 1 ≤ N)
    (hε : ∀ i < n, N ≤ ε i) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (nExpansionMap N)^[n] (nExpansionMobius N ε n t) = t :=
  (iterate_and_digit_nExpansionMobius hN hε ht).1

/-- For `t ∈ (0, 1)` and `N ≤ ε j` (`j < n`), the `(i + 1)`-th digit of `M_n(t)` is `ε i`. -/
theorem nExpansionDigit_nExpansionMobius {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hN : 1 ≤ N)
    (hε : ∀ i < n, N ≤ ε i) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {i : ℕ} (hi : i < n) :
    nExpansionDigit N (i + 1) (nExpansionMobius N ε n t) = ε i :=
  (iterate_and_digit_nExpansionMobius hN hε ht).2 i hi

private lemma not_forall_iterate_mem_Ioo_of_div (N b : ℕ) :
    ∀ {a : ℕ} {x : ℝ}, 0 < a → a < b → x = (a : ℝ) / (b : ℝ) →
      (∀ k : ℕ, (nExpansionMap N)^[k] x ∈ Set.Ioo 0 1) → False := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a x ha hab hx_eq hiter
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_trans ha hab)
    have hx_pos : 0 < x := hx_eq ▸ div_pos ha_pos hb_pos
    let q_nat : ℕ := (N * b) / a
    let r : ℕ := (N * b) % a
    have hr_lt : r < a := Nat.mod_lt (N * b) ha
    have hmod_eq : (a : ℝ) * (q_nat : ℝ) + (r : ℝ) = (N : ℝ) * (b : ℝ) := by
      exact_mod_cast Nat.div_add_mod (N * b) a
    have hdiv : (N : ℝ) / x = (q_nat : ℝ) + (r : ℝ) / (a : ℝ) := by
      rw [hx_eq, div_div_eq_mul_div, ← hmod_eq]; field_simp [ha_pos.ne']
    have hr_div_lt : (r : ℝ) / (a : ℝ) < 1 := (div_lt_one ha_pos).mpr (by exact_mod_cast hr_lt)
    have hr_div_nonneg : 0 ≤ (r : ℝ) / (a : ℝ) := div_nonneg (Nat.cast_nonneg r) ha_pos.le
    have hfl : ⌊(N : ℝ) / x⌋ = (q_nat : ℤ) := by
      rw [hdiv, Int.floor_eq_iff, Int.cast_natCast]; exact ⟨by linarith, by linarith⟩
    have hy_eq : nExpansionMap N x = (r : ℝ) / (a : ℝ) := by
      rw [nExpansionMap_of_ne_zero N hx_pos.ne', hfl, hdiv, Int.cast_natCast]; ring
    have hy_mem : nExpansionMap N x ∈ Set.Ioo 0 1 := by simpa using hiter 1
    have hr_pos : 0 < r := by
      exact_mod_cast (div_pos_iff_of_pos_right ha_pos).mp (hy_eq ▸ hy_mem.1)
    exact ih a hab hr_pos hr_lt hy_eq fun k ↦ by
      simpa [Function.iterate_succ_apply] using hiter (k + 1)

/-- If every iterate `(nExpansionMap N)^[k] x` lies in `(0, 1)`, then `x` is irrational. -/
theorem irrational_of_forall_iterate_mem_Ioo {N : ℕ} {x : ℝ}
    (hiter : ∀ k : ℕ, (nExpansionMap N)^[k] x ∈ Set.Ioo 0 1) : Irrational x := by
  rintro ⟨q, rfl⟩
  have hx0 : (q : ℝ) ∈ Set.Ioo 0 1 := hiter 0
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hx0.1)
  let a : ℕ := q.num.toNat
  have ha_cast : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have hcast : (q : ℝ) = (a : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, ← ha_cast, Int.cast_natCast]
  have hab : a < q.den := by
    have hlt_real := (div_lt_one (Nat.cast_pos.mpr q.den_pos)).mp (hcast ▸ hx0.2)
    exact_mod_cast hlt_real
  exact not_forall_iterate_mem_Ioo_of_div N q.den (by omega) hab hcast hiter

/-- For `1 ≤ N`, a real number `x` has all iterates `(nExpansionMap N)^[k] x` in `(0, 1)` if and
only if `x ∈ (0, 1)` and `x` is irrational. -/
theorem forall_iterate_nExpansionMap_mem_Ioo_iff {N : ℕ} (hN : 1 ≤ N) {x : ℝ} :
    (∀ k : ℕ, (nExpansionMap N)^[k] x ∈ Set.Ioo 0 1) ↔ x ∈ Set.Ioo 0 1 ∧ Irrational x :=
  ⟨fun h ↦ ⟨h 0, irrational_of_forall_iterate_mem_Ioo h⟩,
    fun ⟨hx, hirr⟩ k ↦ iterate_nExpansionMap_mem_Ioo hN hx hirr k⟩

/-- For `1 ≤ N`, admissible digits `N ≤ ε i` (`i < n`), and irrational `t ∈ (0, 1)`,
`nExpansionMobius N ε n t` is irrational. -/
theorem irrational_nExpansionMobius {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hN : 1 ≤ N)
    (hε : ∀ i < n, N ≤ ε i) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (hirr : Irrational t) :
    Irrational (nExpansionMobius N ε n t) := by
  rintro ⟨q, hq⟩
  have hiter_q : Irrational ((nExpansionMap N)^[n] (q : ℝ)) := by
    simpa [hq, iterate_nExpansionMap_nExpansionMobius hN hε ht] using hirr
  have hrat_iter : ∀ k : ℕ, ∃ r : ℚ, (r : ℝ) = (nExpansionMap N)^[k] (q : ℝ) := fun k ↦ by
    induction k with
    | zero => exact ⟨q, rfl⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      rw [Function.iterate_succ_apply', ← hr]
      by_cases hr0 : (r : ℝ) = 0
      · exact ⟨0, by simp [hr0]⟩
      · exact ⟨(N : ℚ) / r - ⌊(N : ℝ) / (r : ℝ)⌋, by
          rw [nExpansionMap_of_ne_zero N hr0]; push_cast; rfl⟩
  obtain ⟨r, hr⟩ := hrat_iter n
  exact hiter_q ⟨r, hr⟩

/-- The quadratic-irrational fixed point `(√(d² + 4N) - d) / 2` of `nExpansionMap N` whose
`N`-expansion digits are constantly equal to `d`. -/
noncomputable def constantDigitPoint (N d : ℕ) : ℝ :=
  (Real.sqrt ((d : ℝ) ^ 2 + 4 * (N : ℝ)) - (d : ℝ)) / 2

theorem constantDigitPoint_def (N d : ℕ) :
    constantDigitPoint N d = (Real.sqrt ((d : ℝ) ^ 2 + 4 * (N : ℝ)) - (d : ℝ)) / 2 := by rfl

/-- For `1 ≤ N` and `N ≤ d`, `constantDigitPoint N d` lies in `(0, 1)`, is irrational, is fixed by
`nExpansionMap N`, and has every `N`-expansion digit (`n ≥ 1`) equal to `d`. -/
theorem constantDigitPoint_spec {N d : ℕ} (hN : 1 ≤ N) (hd : N ≤ d) :
    constantDigitPoint N d ∈ Set.Ioo 0 1 ∧ Irrational (constantDigitPoint N d) ∧
      nExpansionMap N (constantDigitPoint N d) = constantDigitPoint N d ∧
      ∀ n ≥ 1, nExpansionDigit N n (constantDigitPoint N d) = d := by
  set s := Real.sqrt ((d : ℝ) ^ 2 + 4 * (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hd_le : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs_sq : s ^ 2 = (d : ℝ) ^ 2 + 4 * (N : ℝ) := Real.sq_sqrt (by positivity)
  have hd_lt_s : (d : ℝ) < s := Real.lt_sqrt_of_sq_lt (by linarith)
  have hs_lt_d2 : s < (d : ℝ) + 2 := (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
  have hx_mem : constantDigitPoint N d ∈ Set.Ioo 0 1 := by
    rw [constantDigitPoint, Set.mem_Ioo]; exact ⟨by linarith, by linarith⟩
  have hmul : constantDigitPoint N d * ((d : ℝ) + constantDigitPoint N d) = (N : ℝ) := by
    simp only [constantDigitPoint]; linear_combination (1 / 4 : ℝ) * hs_sq
  have hdiv : (N : ℝ) / constantDigitPoint N d = (d : ℝ) + constantDigitPoint N d := by
    rw [← hmul, mul_div_cancel_left₀ _ hx_mem.1.ne']
  have hfl : ⌊(N : ℝ) / constantDigitPoint N d⌋ = (d : ℤ) := by
    rw [hdiv, Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
  have hfix : nExpansionMap N (constantDigitPoint N d) = constantDigitPoint N d := by
    rw [nExpansionMap_of_ne_zero N hx_mem.1.ne', hfl, hdiv, Int.cast_natCast]; ring
  have hiter_eq := Function.iterate_fixed hfix
  have hirr : Irrational (constantDigitPoint N d) :=
    irrational_of_forall_iterate_mem_Ioo (N := N) fun k ↦ by rw [hiter_eq k]; exact hx_mem
  refine ⟨hx_mem, hirr, hfix, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [nExpansionDigit_succ, hiter_eq k, hfl, Int.toNat_natCast]

/-- For `1 ≤ N ≤ A ≤ B`, `digitRangeSet N A B` is nonempty. -/
theorem digitRangeSet_nonempty {N A B : ℕ} (hN : 1 ≤ N) (hA : N ≤ A) (hB : A ≤ B) :
    (digitRangeSet N A B).Nonempty := by
  obtain ⟨hx, hirr, -, hdig⟩ := constantDigitPoint_spec hN hA
  exact ⟨constantDigitPoint N A, mem_digitRangeSet_iff.mpr
    ⟨hx, hirr, fun n hn ↦ by rw [hdig n hn]; exact ⟨le_rfl, hB⟩⟩⟩

/-- For `1 ≤ N ≤ M`, `boundedDigitsSet N M` is nonempty. -/
theorem boundedDigitsSet_nonempty {N M : ℕ} (hN : 1 ≤ N) (hM : N ≤ M) :
    (boundedDigitsSet N M).Nonempty := by
  rw [← digitRangeSet_self_left]
  exact digitRangeSet_nonempty hN le_rfl hM

private lemma constantDigitPoint_mem_uniformLargeDigitsSet {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    constantDigitPoint N (max N ⌈α⌉₊) ∈ uniformLargeDigitsSet N α := by
  obtain ⟨hx, hirr, -, hdig⟩ := constantDigitPoint_spec hN (le_max_left N ⌈α⌉₊)
  refine mem_uniformLargeDigitsSet_iff.mpr ⟨hx, hirr, fun n hn ↦ ?_⟩
  rw [hdig n hn]
  exact (Nat.le_ceil α).trans (by exact_mod_cast le_max_right N ⌈α⌉₊)

/-- For `1 ≤ N` and any real `α`, `uniformLargeDigitsSet N α` is nonempty. -/
theorem uniformLargeDigitsSet_nonempty {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    (uniformLargeDigitsSet N α).Nonempty :=
  ⟨_, constantDigitPoint_mem_uniformLargeDigitsSet hN α⟩

/-- For `1 ≤ N` and any real `α`, `uniformLargeDigitsSet N α` is not contained in
`growingDigitsSet N` because constant admissible digit sequences do not tend to `∞`. -/
theorem not_uniformLargeDigitsSet_subset_growingDigitsSet {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    ¬ (uniformLargeDigitsSet N α ⊆ growingDigitsSet N) := by
  intro hsub
  let d : ℕ := max N ⌈α⌉₊
  obtain ⟨-, -, -, hdig⟩ := constantDigitPoint_spec hN (le_max_left N ⌈α⌉₊)
  have hmem := mem_growingDigitsSet_iff.mp
    (hsub (constantDigitPoint_mem_uniformLargeDigitsSet hN α))
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hmem.2.2 ((d : ℝ) + 1)
  have hm := hM (max M 1) (le_max_left M 1)
  rw [hdig (max M 1) (le_max_right M 1)] at hm
  linarith

/-! ### Growth estimates for convergent denominators -/

/-- One-step denominator growth `k * q_n ≤ q_{n+1}` when `k ≤ ε n`. -/
theorem mul_nExpansionDen_le_succ {N k : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hk : k ≤ ε n) :
    k * nExpansionDen N ε n ≤ nExpansionDen N ε (n + 1) := by
  rw [nExpansionDen_succ_eq_aux]
  exact le_trans (Nat.mul_le_mul_right _ hk) (Nat.le_add_right _ _)

/-- For `1 ≤ n` and admissible digits `N ≤ ε i` (`i < n`), `N * q_{n-1} ≤ q_n`. -/
theorem mul_nExpansionDen_pred_le {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hε : ∀ i < n, N ≤ ε i) : N * nExpansionDen N ε (n - 1) ≤ nExpansionDen N ε n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact mul_nExpansionDen_le_succ (hε k (Nat.lt_succ_self k))

/-- Auxiliary-index version `N * q_{n-1} ≤ q_n` valid for all `n : ℕ` (including `n = 0`). -/
theorem mul_nExpansionDenAux_le_den {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hε : ∀ i < n, N ≤ ε i) :
    N * nExpansionDenAux N ε n ≤ nExpansionDen N ε n := by
  cases n with
  | zero => simp
  | succ k =>
    simpa [nExpansionDenAux_succ] using
      mul_nExpansionDen_le_succ (N := N) (hε k (Nat.lt_succ_self k))

/-- Finite-word version of `N * q_{n-1} ≤ q_n` via `extendWord`. -/
theorem mul_nExpansionDen_extendWord_pred_le {N n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, N ≤ w i) :
    N * nExpansionDen N (extendWord w) (n - 1) ≤ nExpansionDen N (extendWord w) n :=
  mul_nExpansionDen_pred_le hn fun i hi ↦ by simpa [hi] using hw ⟨i, hi⟩

/-- Exponential denominator lower bound `N ^ n ≤ q_n` when `N ≤ ε i` (`i < n`). -/
theorem pow_le_nExpansionDen {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hε : ∀ i < n, N ≤ ε i) :
    N ^ n ≤ nExpansionDen N ε n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    exact le_trans (Nat.mul_le_mul_left N (ih fun i hi ↦ hε i (Nat.lt_succ_of_lt hi)))
      (mul_nExpansionDen_le_succ (hε k (Nat.lt_succ_self k)))

/-- Finite-word version of `N ^ n ≤ q_n` via `extendWord`. -/
theorem pow_le_nExpansionDen_extendWord {N n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, N ≤ w i) :
    N ^ n ≤ nExpansionDen N (extendWord w) n :=
  pow_le_nExpansionDen fun i hi ↦ by simpa [hi] using hw ⟨i, hi⟩

/-- Uniform squared denominator lower bound `N ^ n * 2 ^ (n - 1) ≤ q_n ^ 2` valid for all `1 ≤ N`
(including `N = 1`) and `1 ≤ n` when `N ≤ ε i` for all `i < n`. -/
theorem pow_mul_two_pow_pred_le_sq_nExpansionDen {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hN : 1 ≤ N)
    (hn : 1 ≤ n) (hε : ∀ i < n, N ≤ ε i) : N ^ n * 2 ^ (n - 1) ≤ nExpansionDen N ε n ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      simp only [Nat.zero_add, pow_one, pow_zero, mul_one, nExpansionDen_one]
      have he0 : N ≤ ε 0 := hε 0 Nat.zero_lt_one
      nlinarith
    | 1 =>
      simp only [pow_one, nExpansionDen_add_two, Nat.zero_add, nExpansionDen_one,
        nExpansionDen_zero]
      have hprod : N * N ≤ ε 1 * ε 0 := Nat.mul_le_mul (hε 1 (by omega)) (hε 0 (by omega))
      have hN2 : N ^ (1 + 1) = N * N := by ring
      nlinarith
    | m + 2 =>
      have ih1 := ih (m + 1) (by omega) fun i hi ↦ hε i (by omega)
      have ih0 := ih m (by omega) fun i hi ↦ hε i (by omega)
      have hstep1 := mul_nExpansionDen_le_succ (N := N) (n := m + 1) (hε (m + 1) (by omega))
      have hcross : N * nExpansionDen N ε (m + 1) ^ 2 ≤
          nExpansionDen N ε (m + 2) * nExpansionDen N ε (m + 1) := by
        simpa [sq, mul_assoc] using Nat.mul_le_mul_right (nExpansionDen N ε (m + 1)) hstep1
      have hrec : N * (nExpansionDen N ε (m + 2) + nExpansionDen N ε (m + 1)) ≤
          nExpansionDen N ε (m + 3) := by
        rw [nExpansionDen_add_two, mul_add]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hε (m + 2) (by omega))) _
      have hsq : N ^ 2 * (nExpansionDen N ε (m + 2) + nExpansionDen N ε (m + 1)) ^ 2 ≤
          nExpansionDen N ε (m + 3) ^ 2 := by
        simpa [mul_pow] using Nat.pow_le_pow_left hrec 2
      calc
        N ^ (m + 3) * 2 ^ (m + 2) ≤ N ^ (m + 4) * 2 ^ (m + 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN (by omega))
        _ = N ^ 2 * (N ^ (m + 2) * 2 ^ (m + 1) + 2 * (N * (N ^ (m + 1) * 2 ^ m))) := by ring
        _ ≤ N ^ 2 * (nExpansionDen N ε (m + 2) ^ 2 +
              2 * (N * nExpansionDen N ε (m + 1) ^ 2)) := by gcongr
        _ ≤ N ^ 2 * (nExpansionDen N ε (m + 2) ^ 2 +
              2 * (nExpansionDen N ε (m + 2) * nExpansionDen N ε (m + 1)) +
              nExpansionDen N ε (m + 1) ^ 2) := Nat.mul_le_mul_left (N ^ 2) (by omega)
        _ = N ^ 2 * (nExpansionDen N ε (m + 2) + nExpansionDen N ε (m + 1)) ^ 2 := by ring
        _ ≤ nExpansionDen N ε (m + 3) ^ 2 := hsq

/-- Squared integer form `(2 * N) ^ (n - 1) ≤ q_n ^ 2` for `1 ≤ N`, `1 ≤ n`, and `N ≤ ε i`
(`i < n`). -/
theorem two_mul_pow_pred_le_sq_nExpansionDen {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hN : 1 ≤ N)
    (hn : 1 ≤ n) (hε : ∀ i < n, N ≤ ε i) : (2 * N) ^ (n - 1) ≤ nExpansionDen N ε n ^ 2 := by
  calc
    (2 * N) ^ (n - 1) = N ^ (n - 1) * 2 ^ (n - 1) := by ring
    _ ≤ N ^ n * 2 ^ (n - 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN (Nat.sub_le n 1))
    _ ≤ nExpansionDen N ε n ^ 2 := pow_mul_two_pow_pred_le_sq_nExpansionDen hN hn hε

/-- Fractional-exponent denominator lower bound `(2 * N) ^ ((n - 1) / 2) ≤ q_n` for `1 ≤ N`,
`1 ≤ n`, and admissible digits `N ≤ ε i` (`i < n`). -/
theorem two_mul_rpow_le_nExpansionDen {N : ℕ} {ε : ℕ → ℕ} {n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hε : ∀ i < n, N ≤ ε i) : (2 * (N : ℝ)) ^ (((n : ℝ) - 1) / 2) ≤ (nExpansionDen N ε n : ℝ) := by
  have hsq_nat := two_mul_pow_pred_le_sq_nExpansionDen hN hn hε
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hexp : ((↑(k + 1) : ℝ) - 1) / 2 = (k : ℝ) / 2 := by push_cast; ring
  rw [hexp]
  have hsq_lhs : ((2 * (N : ℝ)) ^ ((k : ℝ) / 2)) ^ (2 : ℕ) = (2 * (N : ℝ)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Nat.cast_nonneg _) ?_
  rw [hsq_lhs]; exact_mod_cast hsq_nat

/-- Finite-word version of `(2 * N) ^ ((n - 1) / 2) ≤ q_n` via `extendWord`. -/
theorem two_mul_rpow_le_nExpansionDen_extendWord {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (w : Fin n → ℕ) (hw : ∀ i, N ≤ w i) :
    (2 * (N : ℝ)) ^ (((n : ℝ) - 1) / 2) ≤ (nExpansionDen N (extendWord w) n : ℝ) :=
  two_mul_rpow_le_nExpansionDen hN hn fun i hi ↦ by simpa [hi] using hw ⟨i, hi⟩

end Papers.arxiv_2603_27635

end
