module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Martínez, Iker Malaina,
   "Wythoff-Fibonacci Sequences and a Perturbed Greedy Almost-involution",
   arXiv:2607.00814 (v1, 2026-07-01), https://arxiv.org/abs/2607.00814v1. Original paper
   copyright (c) 2026 Luis Martínez, Iker Malaina, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Beatty.Wythoff
public import Mathlib.Data.Nat.Fib.Zeckendorf

import Mathlib.Tactic.Linarith

/-!
# Wythoff–Fibonacci Sequence Definitions and Binet Parity Shifts

This module formalizes the Fibonacci correction $\epsilon(j)$, the lower and upper
Wythoff–Fibonacci sequences $\mathrm{LWF}$ and $\mathrm{UWF}$ and their positive ranges
$A^\star$ and $B^\star$, and the Binet residue and Fibonacci parity shift identities of
Section 2 (Lemma 2.2) of Martínez and Malaina (`arXiv:2607.00814v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_00814.fibSet`, `Papers.arxiv_2607_00814.mem_fibSet_iff`,
  `Papers.arxiv_2607_00814.fibSet_mono`,
  `Papers.arxiv_2607_00814.existsUnique_fib_of_two_le`: the tail Fibonacci set
  $\mathfrak{F}_m = \{F_k \mid k \ge m\}$ (with $\mathfrak{F} = \mathfrak{F}_1$) and uniqueness of
  the Fibonacci index $k \in \mathbb{N}$ for $j \ge 2$.
* `Papers.arxiv_2607_00814.wythoffFibEps`, `Papers.arxiv_2607_00814.wythoffFibEps_fib`,
  `Papers.arxiv_2607_00814.wythoffFibEps_eq_neg_one_pow_of_fib`,
  `Papers.arxiv_2607_00814.wythoffFibEps_eq_zero`,
  `Papers.arxiv_2607_00814.abs_wythoffFibEps_le_one`,
  `Papers.arxiv_2607_00814.wythoffFibEps_mem_bounds`: the signed Fibonacci correction
  $\epsilon(j)$.
* `Papers.arxiv_2607_00814.lowerWythoffFib`, `Papers.arxiv_2607_00814.upperWythoffFib`,
  `Papers.arxiv_2607_00814.lowerWythoffFibSet`, `Papers.arxiv_2607_00814.upperWythoffFibSet`:
  the lower and upper Wythoff–Fibonacci sequences $\mathrm{LWF}, \mathrm{UWF}$ and their positive
  ranges $A^\star, B^\star$, together with integer-cast identities, lower bounds, and shift
  relation $\mathrm{UWF}(n) = \mathrm{LWF}(n) + n$ for $n \ge 3$.
* `Papers.arxiv_2607_00814.goldenRatio_mul_fib_eq`,
  `Papers.arxiv_2607_00814.natSeq_goldenRatio_fib_eq_add_floor`,
  `Papers.arxiv_2607_00814.natSeq_goldenRatio_fib_cases`,
  `Papers.arxiv_2607_00814.natSeq_goldenRatio_sq_fib_cases`,
  `Papers.arxiv_2607_00814.wythoff_fib_shift_lower`,
  `Papers.arxiv_2607_00814.wythoff_fib_shift_upper`: Binet residue floor identities and the
  Fibonacci parity shift identities $a(F_k) + (-1)^k = b(F_{k-1})$ and
  $b(F_k) + (-1)^k = a(F_{k+1})$ for $k \ge 2$.
* `Papers.arxiv_2607_00814.lowerWythoffFib_small_values`,
  `Papers.arxiv_2607_00814.upperWythoffFib_small_values`: initial values for $n = 1, \dots, 10$.

## Source correspondence

* Section 2 definitions (`paper.tex`, lines 122–134):
  `Papers.arxiv_2607_00814.fibSet`, `Papers.arxiv_2607_00814.existsUnique_fib_of_two_le`,
  `Papers.arxiv_2607_00814.wythoffFibEps`, `Papers.arxiv_2607_00814.lowerWythoffFib`,
  `Papers.arxiv_2607_00814.upperWythoffFib`, `Papers.arxiv_2607_00814.lowerWythoffFibSet`,
  `Papers.arxiv_2607_00814.upperWythoffFibSet`,
  `Papers.arxiv_2607_00814.lowerWythoffFib_small_values`,
  `Papers.arxiv_2607_00814.upperWythoffFib_small_values`.
* Lemma 2.2 (`paper.tex`, lines 140–144):
  * Equation `\label{pfk}`: `Papers.arxiv_2607_00814.goldenRatio_mul_fib_eq`.
  * Equation `\label{afk}`: `Papers.arxiv_2607_00814.natSeq_goldenRatio_fib_eq_add_floor`.
  * Equation `\label{fifk}`: `Papers.arxiv_2607_00814.natSeq_goldenRatio_fib_even`,
    `Papers.arxiv_2607_00814.natSeq_goldenRatio_fib_odd`,
    `Papers.arxiv_2607_00814.natSeq_goldenRatio_fib_cases`.
  * Equation `\label{sfifk}`: `Papers.arxiv_2607_00814.natSeq_goldenRatio_sq_fib_even`,
    `Papers.arxiv_2607_00814.natSeq_goldenRatio_sq_fib_odd`,
    `Papers.arxiv_2607_00814.natSeq_goldenRatio_sq_fib_cases`.
  * Lemma 2.2 conclusion: `Papers.arxiv_2607_00814.wythoff_fib_shift_lower`,
    `Papers.arxiv_2607_00814.wythoff_fib_shift_upper`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_00814

/-!
## Tail Fibonacci sets and index uniqueness
-/

section FibSet

/-- The tail set $\mathfrak{F}_m = \{F_k \mid k \ge m\}$ of Fibonacci numbers of index at least
$m$. For $m = 1$, `fibSet 1` is the set $\mathfrak{F}$ of positive-index Fibonacci numbers. -/
def fibSet (m : ℕ) : Set ℕ :=
  Nat.fib '' Set.Ici m

/-- Definitional unfolding of `fibSet`. -/
theorem fibSet_def (m : ℕ) : fibSet m = Nat.fib '' Set.Ici m := by
  rfl

@[simp, grind =]
theorem mem_fibSet_iff {m j : ℕ} : j ∈ fibSet m ↔ ∃ k ≥ m, Nat.fib k = j := by
  simp [fibSet]

/-- Antitone inclusion of tail Fibonacci sets: if $m_1 \le m_2$, then
$\mathfrak{F}_{m_2} \subseteq \mathfrak{F}_{m_1}$. -/
theorem fibSet_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : fibSet m₂ ⊆ fibSet m₁ :=
  Set.image_mono (Set.Ici_subset_Ici.2 h)

private lemma three_le_of_two_le_fib {k : ℕ} (h : 2 ≤ Nat.fib k) : 3 ≤ k := by
  by_contra hk
  interval_cases k <;> simp at h

/-- Every Fibonacci number $j \ge 2$ in $\mathfrak{F}_1$ arises from a unique Fibonacci index
$k \in \mathbb{N}$ (which automatically satisfies $k \ge 3$ and equals $\mathrm{greatestFib}(j)$).
-/
theorem existsUnique_fib_of_two_le {j : ℕ} (hj : 2 ≤ j) (hjF : j ∈ fibSet 1) :
    ∃! k : ℕ, Nat.fib k = j := by
  obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 hjF
  have hk3 : 3 ≤ k := three_le_of_two_le_fib hj
  refine ⟨k, rfl, fun k' hk'eq ↦ ?_⟩
  have hk'3 : 3 ≤ k' := three_le_of_two_le_fib (hk'eq.symm ▸ hj)
  have hgk : (Nat.fib k).greatestFib = k := Nat.greatestFib_fib (by omega)
  have hgk' : (Nat.fib k').greatestFib = k' := Nat.greatestFib_fib (by omega)
  rw [← hgk, ← hk'eq, hgk']

end FibSet

/-!
## Signed Fibonacci parity correction
-/

section WythoffFibEps

/-- The signed Fibonacci parity correction $\epsilon : \mathbb{N} \to \mathbb{Z}$, equal to
$(-1)^k$ when $j \ge 2$ and $j = F_k$ (with unique $k = \mathrm{greatestFib}(j) \ge 3$), and
$0$ otherwise. -/
def wythoffFibEps (j : ℕ) : ℤ :=
  if 2 ≤ j ∧ Nat.fib (Nat.greatestFib j) = j then (-1 : ℤ) ^ Nat.greatestFib j else 0

/-- Definitional unfolding of `wythoffFibEps`. -/
theorem wythoffFibEps_def (j : ℕ) :
    wythoffFibEps j =
      if 2 ≤ j ∧ Nat.fib (Nat.greatestFib j) = j then (-1 : ℤ) ^ Nat.greatestFib j else 0 := by
  rfl

/-- For $j < 2$, the Fibonacci parity correction $\epsilon(j)$ vanishes. -/
theorem wythoffFibEps_lt_two {j : ℕ} (hj : j < 2) : wythoffFibEps j = 0 := by
  rw [wythoffFibEps_def, ite_eq_right]
  omega

@[simp, grind =]
theorem wythoffFibEps_zero : wythoffFibEps 0 = 0 :=
  wythoffFibEps_lt_two (by omega)

@[simp, grind =]
theorem wythoffFibEps_one : wythoffFibEps 1 = 0 :=
  wythoffFibEps_lt_two (by omega)

/-- At $F_k$ with $k \ge 3$, the Fibonacci parity correction equals $(-1)^k$. -/
theorem wythoffFibEps_fib {k : ℕ} (hk : 3 ≤ k) :
    wythoffFibEps (Nat.fib k) = (-1 : ℤ) ^ k := by
  have hf3 : Nat.fib 3 = 2 := by decide
  have hge2 : 2 ≤ Nat.fib k := hf3 ▸ Nat.fib_mono hk
  have hg : (Nat.fib k).greatestFib = k := Nat.greatestFib_fib (by omega)
  rw [wythoffFibEps_def, hg, ite_eq_left ⟨hge2, rfl⟩]

/-- If $j \ge 2$ and $F_k = j$, then $\epsilon(j) = (-1)^k$. -/
theorem wythoffFibEps_eq_neg_one_pow_of_fib {j k : ℕ} (hj : 2 ≤ j) (hjk : Nat.fib k = j) :
    wythoffFibEps j = (-1 : ℤ) ^ k := by
  subst hjk
  exact wythoffFibEps_fib (three_le_of_two_le_fib hj)

/-- If $j \ge 2$ and $j \notin \mathfrak{F}_1$, then $\epsilon(j) = 0$. -/
theorem wythoffFibEps_eq_zero {j : ℕ} (hj : 2 ≤ j) (hjF : j ∉ fibSet 1) :
    wythoffFibEps j = 0 := by
  rw [wythoffFibEps_def, ite_eq_right_iff]
  rintro ⟨_, hfib⟩
  exact (hjF (mem_fibSet_iff.2 ⟨j.greatestFib, Nat.greatestFib_pos.2 (by omega), hfib⟩)).elim

/-- Bound $|\epsilon(j)| \le 1$ for every $j \in \mathbb{N}$. -/
theorem abs_wythoffFibEps_le_one (j : ℕ) : |wythoffFibEps j| ≤ 1 := by
  rw [wythoffFibEps_def]
  split_ifs <;> simp

/-- Two-sided integer bounds $-1 \le \epsilon(j) \le 1$ for every $j \in \mathbb{N}$. -/
theorem wythoffFibEps_mem_bounds (j : ℕ) : -1 ≤ wythoffFibEps j ∧ wythoffFibEps j ≤ 1 :=
  abs_le.1 (abs_wythoffFibEps_le_one j)

/-- Concrete values of $\epsilon(j)$ for $j = 2, \dots, 15$. -/
theorem wythoffFibEps_small_values :
    wythoffFibEps 2 = -1 ∧ wythoffFibEps 3 = 1 ∧ wythoffFibEps 4 = 0 ∧
      wythoffFibEps 5 = -1 ∧ wythoffFibEps 6 = 0 ∧ wythoffFibEps 7 = 0 ∧
      wythoffFibEps 8 = 1 ∧ wythoffFibEps 9 = 0 ∧ wythoffFibEps 10 = 0 ∧
      wythoffFibEps 11 = 0 ∧ wythoffFibEps 12 = 0 ∧ wythoffFibEps 13 = -1 ∧
      wythoffFibEps 14 = 0 ∧ wythoffFibEps 15 = 0 := by
  decide

end WythoffFibEps

/-!
## Binet floor identities and Fibonacci parity shifts (Lemma 2.2)
-/

section FibonacciShifts

private lemma natSeq_goldenRatio_eq_iff_bounds {m k : ℕ} :
    Beatty.natSeq Real.goldenRatio m = k ↔
      (k : ℝ) ≤ (m : ℝ) * Real.goldenRatio ∧ (m : ℝ) * Real.goldenRatio < (k : ℝ) + 1 := by
  rw [Beatty.natSeq_def, Nat.floor_eq_iff (mul_nonneg m.cast_nonneg Real.goldenRatio_pos.le)]

private lemma inv_goldenRatio_pow_lt_one {k : ℕ} (hk : 1 ≤ k) :
    (Real.goldenRatio ^ k)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_pow₀ Real.one_lt_goldenRatio (by omega))

private lemma odd_sub_one_of_even {k : ℕ} (hk : 2 ≤ k) (he : Even k) : Odd (k - 1) := by
  obtain ⟨m, rfl⟩ := he
  exact ⟨m - 1, by omega⟩

private lemma even_sub_one_of_odd {k : ℕ} (ho : Odd k) : Even (k - 1) := by
  obtain ⟨m, rfl⟩ := ho
  exact ⟨m, by omega⟩

/-- Binet residue identity $\varphi F_k = F_{k+1} + (-1)^{k+1} \varphi^{-k}$ for all
$k \in \mathbb{N}$. -/
theorem goldenRatio_mul_fib_eq (k : ℕ) :
    Real.goldenRatio * (Nat.fib k : ℝ) =
      (Nat.fib (k + 1) : ℝ) + (-1 : ℝ) ^ (k + 1) * (Real.goldenRatio ^ k)⁻¹ := by
  have hbinet := Real.fib_succ_sub_goldenRatio_mul_fib k
  have hψ : Real.goldenConj = (-1 : ℝ) * Real.goldenRatio⁻¹ := by
    linarith [Real.inv_goldenRatio]
  rw [hψ, mul_pow, inv_pow] at hbinet
  rw [pow_succ, mul_neg_one]
  linarith

/-- Integer floor decomposition $a(F_k) = F_{k+1} + \lfloor (-1)^{k+1} \varphi^{-k} \rfloor$ for
all $k \in \mathbb{N}$. -/
theorem natSeq_goldenRatio_fib_eq_add_floor (k : ℕ) :
    (Beatty.natSeq Real.goldenRatio (Nat.fib k) : ℤ) =
      (Nat.fib (k + 1) : ℤ) + ⌊(-1 : ℝ) ^ (k + 1) * (Real.goldenRatio ^ k)⁻¹⌋ := by
  have hnn : 0 ≤ (Nat.fib k : ℝ) * Real.goldenRatio :=
    mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le
  rw [Beatty.natSeq_def, Int.natCast_floor_eq_floor hnn, mul_comm, goldenRatio_mul_fib_eq,
    ← Int.cast_natCast (Nat.fib (k + 1)), Int.floor_intCast_add]

/-- Evaluation of the lower Wythoff sequence at even-indexed Fibonacci numbers:
$a(F_k) = F_{k+1} - 1$ for every even $k \in \mathbb{N}$. -/
theorem natSeq_goldenRatio_fib_even {k : ℕ} (hk : Even k) :
    Beatty.natSeq Real.goldenRatio (Nat.fib k) = Nat.fib (k + 1) - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [Beatty.natSeq_zero]
  have hodd : Odd (k + 1) := hk.add_one
  have hpow : (-1 : ℝ) ^ (k + 1) = -1 := hodd.neg_one_pow
  have hres := goldenRatio_mul_fib_eq k
  rw [hpow, neg_one_mul] at hres
  have hinv_pos : 0 < (Real.goldenRatio ^ k)⁻¹ := inv_pos.2 (pow_pos Real.goldenRatio_pos k)
  have hinv_lt : (Real.goldenRatio ^ k)⁻¹ < 1 := inv_goldenRatio_pow_lt_one hkpos
  have hfib_pos : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.2 (Nat.succ_pos k)
  rw [natSeq_goldenRatio_eq_iff_bounds, mul_comm, hres, Nat.cast_sub hfib_pos, Nat.cast_one]
  constructor <;> linarith

/-- Evaluation of the lower Wythoff sequence at odd-indexed Fibonacci numbers:
$a(F_k) = F_{k+1}$ for every odd $k \in \mathbb{N}$. -/
theorem natSeq_goldenRatio_fib_odd {k : ℕ} (hk : Odd k) :
    Beatty.natSeq Real.goldenRatio (Nat.fib k) = Nat.fib (k + 1) := by
  have hkpos : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun hk0 ↦ by simp [hk0] at hk))
  have heven : Even (k + 1) := hk.add_one
  have hpow : (-1 : ℝ) ^ (k + 1) = 1 := heven.neg_one_pow
  have hres := goldenRatio_mul_fib_eq k
  rw [hpow, one_mul] at hres
  have hinv_pos : 0 < (Real.goldenRatio ^ k)⁻¹ := inv_pos.2 (pow_pos Real.goldenRatio_pos k)
  have hinv_lt : (Real.goldenRatio ^ k)⁻¹ < 1 := inv_goldenRatio_pow_lt_one hkpos
  rw [natSeq_goldenRatio_eq_iff_bounds, mul_comm, hres]
  constructor <;> linarith

/-- Parity case formula for the lower Wythoff sequence at Fibonacci numbers:
$a(F_k) = F_{k+1} - 1$ if $k$ is even, and $a(F_k) = F_{k+1}$ if $k$ is odd. -/
theorem natSeq_goldenRatio_fib_cases (k : ℕ) :
    Beatty.natSeq Real.goldenRatio (Nat.fib k) =
      if Even k then Nat.fib (k + 1) - 1 else Nat.fib (k + 1) := by
  rcases Nat.even_or_odd k with he | ho
  · rw [ite_eq_left he]
    exact natSeq_goldenRatio_fib_even he
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 ho)]
    exact natSeq_goldenRatio_fib_odd ho

/-- Evaluation of the upper Wythoff sequence at even-indexed Fibonacci numbers:
$b(F_k) = F_{k+2} - 1$ for every even $k \in \mathbb{N}$. -/
theorem natSeq_goldenRatio_sq_fib_even {k : ℕ} (hk : Even k) :
    Beatty.natSeq (Real.goldenRatio ^ 2) (Nat.fib k) = Nat.fib (k + 2) - 1 := by
  have hfib_pos : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.2 (Nat.succ_pos k)
  rw [Beatty.natSeq_goldenRatio_sq, natSeq_goldenRatio_fib_even hk, Nat.fib_add_two]
  omega

/-- Evaluation of the upper Wythoff sequence at odd-indexed Fibonacci numbers:
$b(F_k) = F_{k+2}$ for every odd $k \in \mathbb{N}$. -/
theorem natSeq_goldenRatio_sq_fib_odd {k : ℕ} (hk : Odd k) :
    Beatty.natSeq (Real.goldenRatio ^ 2) (Nat.fib k) = Nat.fib (k + 2) := by
  rw [Beatty.natSeq_goldenRatio_sq, natSeq_goldenRatio_fib_odd hk, Nat.fib_add_two]
  omega

/-- Parity case formula for the upper Wythoff sequence at Fibonacci numbers:
$b(F_k) = F_{k+2} - 1$ if $k$ is even, and $b(F_k) = F_{k+2}$ if $k$ is odd. -/
theorem natSeq_goldenRatio_sq_fib_cases (k : ℕ) :
    Beatty.natSeq (Real.goldenRatio ^ 2) (Nat.fib k) =
      if Even k then Nat.fib (k + 2) - 1 else Nat.fib (k + 2) := by
  rcases Nat.even_or_odd k with he | ho
  · rw [ite_eq_left he]
    exact natSeq_goldenRatio_sq_fib_even he
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 ho)]
    exact natSeq_goldenRatio_sq_fib_odd ho

/-- Lower Wythoff Fibonacci shift $a(F_k) + (-1)^k = b(F_{k-1})$ for all $k \ge 2$. -/
theorem wythoff_fib_shift_lower {k : ℕ} (hk : 2 ≤ k) :
    (Beatty.natSeq Real.goldenRatio (Nat.fib k) : ℤ) + (-1 : ℤ) ^ k =
      Beatty.natSeq (Real.goldenRatio ^ 2) (Nat.fib (k - 1)) := by
  have hfib1 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.2 (Nat.succ_pos k)
  rcases Nat.even_or_odd k with he | ho
  · have hop := odd_sub_one_of_even hk he
    rw [he.neg_one_pow, natSeq_goldenRatio_fib_even he, natSeq_goldenRatio_sq_fib_odd hop,
      show k - 1 + 2 = k + 1 by omega]
    omega
  · have hep := even_sub_one_of_odd ho
    rw [ho.neg_one_pow, natSeq_goldenRatio_fib_odd ho, natSeq_goldenRatio_sq_fib_even hep,
      show k - 1 + 2 = k + 1 by omega]
    omega

/-- Upper Wythoff Fibonacci shift $b(F_k) + (-1)^k = a(F_{k+1})$ for all $k \ge 2$. -/
theorem wythoff_fib_shift_upper {k : ℕ} (hk : 2 ≤ k) :
    (Beatty.natSeq (Real.goldenRatio ^ 2) (Nat.fib k) : ℤ) + (-1 : ℤ) ^ k =
      Beatty.natSeq Real.goldenRatio (Nat.fib (k + 1)) := by
  have hfib : 2 ≤ Nat.fib (k + 2) := by
    have hf3 : Nat.fib 3 = 2 := by decide
    exact hf3 ▸ Nat.fib_mono (by omega : 3 ≤ k + 2)
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, natSeq_goldenRatio_sq_fib_even he,
      natSeq_goldenRatio_fib_odd he.add_one, show k + 1 + 1 = k + 2 by omega]
    omega
  · rw [ho.neg_one_pow, natSeq_goldenRatio_sq_fib_odd ho,
      natSeq_goldenRatio_fib_even ho.add_one, show k + 1 + 1 = k + 2 by omega]
    omega

end FibonacciShifts

/-!
## Lower and upper Wythoff–Fibonacci sequences and basic bounds
-/

section Sequences

/-- The lower Wythoff–Fibonacci sequence $\mathrm{LWF} : \mathbb{N} \to \mathbb{N}$, normalized by
$\mathrm{LWF}(0) = 0$, $\mathrm{LWF}(1) = 1$, $\mathrm{LWF}(2) = 3$, and
$\mathrm{LWF}(n) = a(n) + \epsilon(n)$ for $n \ge 3$. -/
noncomputable def lowerWythoffFib (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else if n = 2 then 3
  else ((Beatty.natSeq Real.goldenRatio n : ℤ) + wythoffFibEps n).toNat

/-- The upper Wythoff–Fibonacci sequence $\mathrm{UWF} : \mathbb{N} \to \mathbb{N}$, normalized by
$\mathrm{UWF}(0) = 0$, $\mathrm{UWF}(1) = 2$, and $\mathrm{UWF}(n) = b(n) + \epsilon(n)$ for
$n \ge 2$. -/
noncomputable def upperWythoffFib (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 2
  else ((Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ) + wythoffFibEps n).toNat

/-- The positive range $A^\star = \{\mathrm{LWF}(n) \mid n \ge 1\}$ of the lower
Wythoff–Fibonacci sequence. -/
noncomputable def lowerWythoffFibSet : Set ℕ :=
  lowerWythoffFib '' Set.Ici 1

/-- The positive range $B^\star = \{\mathrm{UWF}(n) \mid n \ge 1\}$ of the upper
Wythoff–Fibonacci sequence. -/
noncomputable def upperWythoffFibSet : Set ℕ :=
  upperWythoffFib '' Set.Ici 1

/-- Definitional unfolding of `lowerWythoffFib`. -/
theorem lowerWythoffFib_def (n : ℕ) :
    lowerWythoffFib n =
      if n = 0 then 0
      else if n = 1 then 1
      else if n = 2 then 3
      else ((Beatty.natSeq Real.goldenRatio n : ℤ) + wythoffFibEps n).toNat := by
  rfl

/-- Definitional unfolding of `upperWythoffFib`. -/
theorem upperWythoffFib_def (n : ℕ) :
    upperWythoffFib n =
      if n = 0 then 0
      else if n = 1 then 2
      else ((Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ) + wythoffFibEps n).toNat := by
  rfl

/-- Definitional unfolding of `lowerWythoffFibSet`. -/
theorem lowerWythoffFibSet_def : lowerWythoffFibSet = lowerWythoffFib '' Set.Ici 1 := by
  rfl

/-- Definitional unfolding of `upperWythoffFibSet`. -/
theorem upperWythoffFibSet_def : upperWythoffFibSet = upperWythoffFib '' Set.Ici 1 := by
  rfl

@[simp, grind =]
theorem mem_lowerWythoffFibSet_iff {x : ℕ} :
    x ∈ lowerWythoffFibSet ↔ ∃ n ≥ 1, lowerWythoffFib n = x := by
  simp [lowerWythoffFibSet]

@[simp, grind =]
theorem mem_upperWythoffFibSet_iff {x : ℕ} :
    x ∈ upperWythoffFibSet ↔ ∃ n ≥ 1, upperWythoffFib n = x := by
  simp [upperWythoffFibSet]

@[simp, grind =]
theorem lowerWythoffFib_zero : lowerWythoffFib 0 = 0 := by rfl

@[simp, grind =]
theorem lowerWythoffFib_one : lowerWythoffFib 1 = 1 := by rfl

@[simp, grind =]
theorem lowerWythoffFib_two : lowerWythoffFib 2 = 3 := by rfl

@[simp, grind =]
theorem upperWythoffFib_zero : upperWythoffFib 0 = 0 := by rfl

@[simp, grind =]
theorem upperWythoffFib_one : upperWythoffFib 1 = 2 := by rfl

/-- Integer-cast formula $(\mathrm{LWF}(n) : \mathbb{Z}) = a(n) + \epsilon(n)$ for $n \ge 3$. -/
theorem intCast_lowerWythoffFib_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (lowerWythoffFib n : ℤ) = (Beatty.natSeq Real.goldenRatio n : ℤ) + wythoffFibEps n := by
  have han : n ≤ Beatty.natSeq Real.goldenRatio n := Beatty.le_natSeq_goldenRatio n
  have hbd := (wythoffFibEps_mem_bounds n).1
  rw [lowerWythoffFib_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), Int.toNat_of_nonneg (by omega)]

/-- Integer-cast formula $(\mathrm{UWF}(n) : \mathbb{Z}) = b(n) + \epsilon(n)$ for $n \ge 2$. -/
theorem intCast_upperWythoffFib_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (upperWythoffFib n : ℤ) = (Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ) + wythoffFibEps n := by
  have han : n ≤ Beatty.natSeq Real.goldenRatio n := Beatty.le_natSeq_goldenRatio n
  have hbn : Beatty.natSeq (Real.goldenRatio ^ 2) n = Beatty.natSeq Real.goldenRatio n + n :=
    Beatty.natSeq_goldenRatio_sq n
  have hbd := (wythoffFibEps_mem_bounds n).1
  rw [upperWythoffFib_def, ite_eq_right (by omega), ite_eq_right (by omega),
    Int.toNat_of_nonneg (by omega)]

@[simp, grind =]
theorem upperWythoffFib_two : upperWythoffFib 2 = 4 := by
  have hb2 : Beatty.natSeq (Real.goldenRatio ^ 2) 2 = 5 := Beatty.wythoff_small_values.2.1.2.1
  have he2 : wythoffFibEps 2 = -1 := wythoffFibEps_small_values.1
  have hz := intCast_upperWythoffFib_of_two_le (le_refl 2)
  rw [hb2, he2] at hz
  omega

/-- Shift relation $\mathrm{UWF}(n) = \mathrm{LWF}(n) + n$ for all $n \ge 3$. -/
theorem upperWythoffFib_eq_lowerWythoffFib_add {n : ℕ} (hn : 3 ≤ n) :
    upperWythoffFib n = lowerWythoffFib n + n := by
  have hu := intCast_upperWythoffFib_of_two_le (by omega : 2 ≤ n)
  have hl := intCast_lowerWythoffFib_of_three_le hn
  have hsq := Beatty.natSeq_goldenRatio_sq n
  omega

/-- Lower bound $5 \le \mathrm{LWF}(n)$ for every $n \ge 3$. -/
theorem five_le_lowerWythoffFib {n : ℕ} (hn : 3 ≤ n) : 5 ≤ lowerWythoffFib n := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have ha3 : Beatty.natSeq Real.goldenRatio 3 = 4 := Beatty.wythoff_small_values.1.2.2.2.1
    have he3 : wythoffFibEps 3 = 1 := wythoffFibEps_small_values.2.1
    have hz := intCast_lowerWythoffFib_of_three_le (le_refl 3)
    rw [ha3, he3] at hz
    omega
  · have ha4 : Beatty.natSeq Real.goldenRatio 4 = 6 := Beatty.wythoff_small_values.1.2.2.2.2.1
    have hmono : 6 ≤ Beatty.natSeq Real.goldenRatio n :=
      ha4 ▸ (Beatty.natSeq_strictMono Real.one_lt_goldenRatio).monotone hn4
    have hbd := (wythoffFibEps_mem_bounds n).1
    have hz := intCast_lowerWythoffFib_of_three_le hn
    omega

/-- Lower bound $4 \le \mathrm{UWF}(n)$ for every $n \ge 2$. -/
theorem four_le_upperWythoffFib {n : ℕ} (hn : 2 ≤ n) : 4 ≤ upperWythoffFib n := by
  have hb2 : Beatty.natSeq (Real.goldenRatio ^ 2) 2 = 5 := Beatty.wythoff_small_values.2.1.2.1
  have hmono : 5 ≤ Beatty.natSeq (Real.goldenRatio ^ 2) n :=
    hb2 ▸ (Beatty.natSeq_strictMono Beatty.holderConjugate_goldenRatio.symm.lt).monotone hn
  have hbd := (wythoffFibEps_mem_bounds n).1
  have hz := intCast_upperWythoffFib_of_two_le hn
  omega

/-- Lower bound $8 \le \mathrm{UWF}(n)$ for every $n \ge 3$. -/
theorem eight_le_upperWythoffFib {n : ℕ} (hn : 3 ≤ n) : 8 ≤ upperWythoffFib n := by
  have hl := five_le_lowerWythoffFib hn
  rw [upperWythoffFib_eq_lowerWythoffFib_add hn]
  omega

private lemma strictMono_add_le_nat {f : ℕ → ℕ} (hf : StrictMono f) (m k : ℕ) :
    f m + k ≤ f (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : f (m + k) < f (m + (k + 1)) := by
      rw [← add_assoc]
      exact hf (Nat.lt_succ_self (m + k))
    omega

/-- Lower bound $n \le \mathrm{LWF}(n)$ for all $n \ge 1$. -/
theorem le_lowerWythoffFib {n : ℕ} (hn : 1 ≤ n) : n ≤ lowerWythoffFib n := by
  by_cases hn4 : 4 ≤ n
  · have ha4 : Beatty.natSeq Real.goldenRatio 4 = 6 := Beatty.wythoff_small_values.1.2.2.2.2.1
    have hstep :=
      strictMono_add_le_nat (Beatty.natSeq_strictMono Real.one_lt_goldenRatio) 4 (n - 4)
    rw [ha4, show 4 + (n - 4) = n by omega] at hstep
    have hbd := (wythoffFibEps_mem_bounds n).1
    have hz := intCast_lowerWythoffFib_of_three_le (by omega : 3 ≤ n)
    omega
  · interval_cases n
    · simp
    · simp
    · exact le_trans (by omega : 3 ≤ 5) (five_le_lowerWythoffFib (le_refl 3))

/-- Strict lower bound $n < \mathrm{UWF}(n)$ for all $n \ge 1$. -/
theorem lt_upperWythoffFib {n : ℕ} (hn : 1 ≤ n) : n < upperWythoffFib n := by
  by_cases hn3 : 3 ≤ n
  · have hl := five_le_lowerWythoffFib hn3
    rw [upperWythoffFib_eq_lowerWythoffFib_add hn3]
    omega
  · interval_cases n <;> simp

/-- Concrete values of $\mathrm{LWF}(n)$ for $n = 1, \dots, 10$, matching the initial elements
$\{1, 3, 5, 6, 7, 9, 11, 13, 14, 16\}$ of $A^\star$. -/
theorem lowerWythoffFib_small_values :
    lowerWythoffFib 1 = 1 ∧ lowerWythoffFib 2 = 3 ∧ lowerWythoffFib 3 = 5 ∧
      lowerWythoffFib 4 = 6 ∧ lowerWythoffFib 5 = 7 ∧ lowerWythoffFib 6 = 9 ∧
      lowerWythoffFib 7 = 11 ∧ lowerWythoffFib 8 = 13 ∧ lowerWythoffFib 9 = 14 ∧
      lowerWythoffFib 10 = 16 := by
  obtain ⟨⟨_, _, _, ha3, ha4, ha5, ha6⟩, ⟨_, _, hb3⟩, _, _⟩ := Beatty.wythoff_small_values
  obtain ⟨_, he3, he4, he5, he6, he7, he8, he9, he10, _⟩ := wythoffFibEps_small_values
  have ha7 : Beatty.natSeq Real.goldenRatio 7 = 11 := by
    have h := Beatty.natSeq_goldenRatio_comp_sq 3
    rw [hb3, ha3] at h
    exact h
  have ha8 : Beatty.natSeq Real.goldenRatio 8 = 12 := by
    have h := natSeq_goldenRatio_fib_even (show Even 6 by decide)
    have hf6 : Nat.fib 6 = 8 := by decide
    have hf7 : Nat.fib 7 = 13 := by decide
    rw [hf6, hf7] at h
    exact h
  have ha9 : Beatty.natSeq Real.goldenRatio 9 = 14 := by
    have h := Beatty.natSeq_goldenRatio_comp_self (by omega : 1 ≤ 6)
    rw [Beatty.natSeq_goldenRatio_sq, ha6] at h
    exact h
  have ha10 : Beatty.natSeq Real.goldenRatio 10 = 16 := by
    have h := Beatty.natSeq_goldenRatio_comp_self_add_one 6
    rw [Beatty.natSeq_goldenRatio_sq, ha6] at h
    exact h
  have hcalc : ∀ n a : ℕ, 3 ≤ n → Beatty.natSeq Real.goldenRatio n = a →
      lowerWythoffFib n = ((a : ℤ) + wythoffFibEps n).toNat := by
    intro n a hn hna
    have hz := intCast_lowerWythoffFib_of_three_le hn
    rw [hna] at hz
    omega
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcalc 3 4 (by omega) ha3, he3]; rfl
  · rw [hcalc 4 6 (by omega) ha4, he4]; rfl
  · rw [hcalc 5 8 (by omega) ha5, he5]; rfl
  · rw [hcalc 6 9 (by omega) ha6, he6]; rfl
  · rw [hcalc 7 11 (by omega) ha7, he7]; rfl
  · rw [hcalc 8 12 (by omega) ha8, he8]; rfl
  · rw [hcalc 9 14 (by omega) ha9, he9]; rfl
  · rw [hcalc 10 16 (by omega) ha10, he10]; rfl

/-- Concrete values of $\mathrm{UWF}(n)$ for $n = 1, \dots, 10$, matching the initial elements
$\{2, 4, 8, 10, 12, 15, 18, 21, 23, 26\}$ of $B^\star$. -/
theorem upperWythoffFib_small_values :
    upperWythoffFib 1 = 2 ∧ upperWythoffFib 2 = 4 ∧ upperWythoffFib 3 = 8 ∧
      upperWythoffFib 4 = 10 ∧ upperWythoffFib 5 = 12 ∧ upperWythoffFib 6 = 15 ∧
      upperWythoffFib 7 = 18 ∧ upperWythoffFib 8 = 21 ∧ upperWythoffFib 9 = 23 ∧
      upperWythoffFib 10 = 26 := by
  obtain ⟨_, _, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10⟩ := lowerWythoffFib_small_values
  refine ⟨rfl, upperWythoffFib_two, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [upperWythoffFib_eq_lowerWythoffFib_add (by omega), hl3]
  · rw [upperWythoffFib_eq_lowerWythoffFib_add (by omega), hl4]
  · rw [upperWythoffFib_eq_lowerWythoffFib_add (by omega), hl5]
  · rw [upperWythoffFib_eq_lowerWythoffFib_add (by omega), hl6]
  · rw [upperWythoffFib_eq_lowerWythoffFib_add (by omega), hl7]
  · rw [upperWythoffFib_eq_lowerWythoffFib_add (by omega), hl8]
  · rw [upperWythoffFib_eq_lowerWythoffFib_add (by omega), hl9]
  · rw [upperWythoffFib_eq_lowerWythoffFib_add (by omega), hl10]

end Sequences

end Papers.arxiv_2607_00814
