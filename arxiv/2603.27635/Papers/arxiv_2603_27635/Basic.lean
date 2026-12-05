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

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Data.ENat.Basic

import Mathlib.Tactic.Positivity

/-!
# Basic Definitions for $N$-Expansions and Digit-Restricted Sets

This module defines the $N$-expansion transformation $T_N$, the extended digit function $\eta$,
the $N$-expansion digit sequence $\varepsilon_n(x)$, and the digit-restricted irrational sets
$E_M$, $F_{\alpha,\beta,N}$, $F_N$, and $F_{\alpha,N}$ from Sections 1 and 2.1 of
`arXiv:2603.27635`.

## Main declarations

- **Transformation and digits**: `nExpansionMap`, `nExpansionEta`, `nExpansionDigit`,
  `irrational_nExpansionMap`, `iterate_nExpansionMap_mem_Ioo`, `le_nExpansionDigit`,
  `div_iterate_eq_digit_add_iterate`, `mem_Ioc_iff_nExpansionMap_and_floor`,
  `mem_Ioo_div_iff_digit_and_map`.
- **Digit-restricted sets**: `boundedDigitsSet`, `digitRangeSet`, `growingDigitsSet`,
  `uniformLargeDigitsSet`, `growingDigitsSet_subset_iUnion_preimage_uniformLargeDigitsSet`.

## Source correspondence

- Section 1, Eq. (1.1) (line 88): `boundedDigitsSet`.
- Section 1, Eqs. (1.2)–(1.3) (lines 110–111):
  `growingDigitsSet`, `uniformLargeDigitsSet`.
- Section 2.1, Definition 2.1 (lines 155–174): `nExpansionMap`, `nExpansionEta`,
  `nExpansionDigit`.
- Section 5, Step 1 (line 913): `digitRangeSet`.

## Formalization notes

See `README.md#formalization-notes` (Section 1, line 114):
`growingDigitsSet_subset_iUnion_preimage_uniformLargeDigitsSet` proves the valid reverse
inclusion `F_N ⊆ ⋃ k, T_N^[k] ⁻¹' F_{α,N}`.
-/

public section

namespace Papers.arxiv_2603_27635

/-! ### The $N$-expansion transformation and digit sequence -/

/-- For a natural number parameter `N`, the `N`-expansion transformation sends `0` to `0` and any
nonzero real `x` to the fractional part `(N : ℝ) / x - ⌊(N : ℝ) / x⌋`. -/
noncomputable def nExpansionMap (N : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (N : ℝ) / x - ⌊(N : ℝ) / x⌋

theorem nExpansionMap_def (N : ℕ) (x : ℝ) :
    nExpansionMap N x = if x = 0 then 0 else (N : ℝ) / x - ⌊(N : ℝ) / x⌋ := by rfl

@[simp, grind =] theorem nExpansionMap_zero (N : ℕ) : nExpansionMap N 0 = 0 := by
  simp [nExpansionMap]

theorem nExpansionMap_of_ne_zero (N : ℕ) {x : ℝ} (hx : x ≠ 0) :
    nExpansionMap N x = (N : ℝ) / x - ⌊(N : ℝ) / x⌋ := by
  simp [nExpansionMap, hx]

/-- Away from `0`, `nExpansionMap N x` coincides with `Int.fract ((N : ℝ) / x)`. -/
theorem nExpansionMap_eq_fract (N : ℕ) {x : ℝ} (hx : x ≠ 0) :
    nExpansionMap N x = Int.fract ((N : ℝ) / x) := by
  rw [nExpansionMap_of_ne_zero N hx, Int.fract]

/-- The `N`-expansion transformation is everywhere nonnegative. -/
theorem nExpansionMap_nonneg (N : ℕ) (x : ℝ) : 0 ≤ nExpansionMap N x := by
  by_cases hx : x = 0 <;> simp [nExpansionMap_eq_fract, hx, Int.fract_nonneg]

/-- The `N`-expansion transformation is strictly bounded above by `1` for every real input. -/
theorem nExpansionMap_lt_one (N : ℕ) (x : ℝ) : nExpansionMap N x < 1 := by
  by_cases hx : x = 0 <;> simp [nExpansionMap_eq_fract, hx, Int.fract_lt_one]

/-- Every value of `nExpansionMap N` lies in `[0, 1)`. -/
theorem nExpansionMap_mem_Ico (N : ℕ) (x : ℝ) : nExpansionMap N x ∈ Set.Ico 0 1 :=
  ⟨nExpansionMap_nonneg N x, nExpansionMap_lt_one N x⟩

/-- For `1 ≤ N`, `nExpansionMap N` preserves irrationality. -/
theorem irrational_nExpansionMap {N : ℕ} {x : ℝ} (hN : 1 ≤ N) (hirr : Irrational x) :
    Irrational (nExpansionMap N x) := by
  rw [nExpansionMap_of_ne_zero N hirr.ne_zero]
  have hdiv : Irrational ((N : ℝ) / x) := by
    simpa [div_eq_mul_inv] using hirr.inv.natCast_mul (by omega : N ≠ 0)
  exact hdiv.sub_intCast _

/-- For `1 ≤ N` and irrational `x`, `nExpansionMap N x` lies strictly in `(0, 1)`. -/
theorem nExpansionMap_mem_Ioo_of_irrational {N : ℕ} {x : ℝ} (hN : 1 ≤ N) (hirr : Irrational x) :
    nExpansionMap N x ∈ Set.Ioo 0 1 :=
  ⟨lt_of_le_of_ne (nExpansionMap_nonneg N x) (irrational_nExpansionMap hN hirr).ne_zero.symm,
    nExpansionMap_lt_one N x⟩

/-- For `1 ≤ N`, every iterate of `nExpansionMap N` at an irrational `x` is irrational. -/
theorem irrational_iterate_nExpansionMap {N : ℕ} {x : ℝ} (hN : 1 ≤ N) (hirr : Irrational x)
    (k : ℕ) : Irrational ((nExpansionMap N)^[k] x) := by
  induction k with
  | zero => simpa using hirr
  | succ k ih => rw [Function.iterate_succ_apply']; exact irrational_nExpansionMap hN ih

/-- For `1 ≤ N` and irrational `x ∈ (0, 1)`, every iterate `(nExpansionMap N)^[k] x` lies in
`(0, 1)`. -/
theorem iterate_nExpansionMap_mem_Ioo {N : ℕ} {x : ℝ} (hN : 1 ≤ N) (hx : x ∈ Set.Ioo 0 1)
    (hirr : Irrational x) (k : ℕ) : (nExpansionMap N)^[k] x ∈ Set.Ioo 0 1 := by
  cases k with
  | zero => simpa using hx
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact nExpansionMap_mem_Ioo_of_irrational hN (irrational_iterate_nExpansionMap hN hirr k)

/-- The extended digit valuation `η` associated with `nExpansionMap N`, mapping `0` to `⊤` and
any nonzero `x` to `⌊(N : ℝ) / x⌋.toNat` in `ℕ∞`. -/
noncomputable def nExpansionEta (N : ℕ) (x : ℝ) : ℕ∞ :=
  if x = 0 then ⊤ else (⌊(N : ℝ) / x⌋.toNat : ℕ∞)

theorem nExpansionEta_def (N : ℕ) (x : ℝ) :
    nExpansionEta N x = if x = 0 then ⊤ else (⌊(N : ℝ) / x⌋.toNat : ℕ∞) := by rfl

@[simp, grind =] theorem nExpansionEta_zero (N : ℕ) : nExpansionEta N 0 = ⊤ := by
  simp [nExpansionEta]

theorem nExpansionEta_of_ne_zero (N : ℕ) {x : ℝ} (hx : x ≠ 0) :
    nExpansionEta N x = (⌊(N : ℝ) / x⌋.toNat : ℕ∞) := by
  simp [nExpansionEta, hx]

/-- The `n`-th `N`-expansion digit `ε_n(x)` (1-indexed for `n ≥ 1`, with `0` at `n = 0`). -/
noncomputable def nExpansionDigit (N n : ℕ) (x : ℝ) : ℕ :=
  if n = 0 then 0 else ⌊(N : ℝ) / ((nExpansionMap N)^[n - 1] x)⌋.toNat

theorem nExpansionDigit_def (N n : ℕ) (x : ℝ) :
    nExpansionDigit N n x =
      if n = 0 then 0 else ⌊(N : ℝ) / ((nExpansionMap N)^[n - 1] x)⌋.toNat := by rfl

@[simp, grind =] theorem nExpansionDigit_zero (N : ℕ) (x : ℝ) : nExpansionDigit N 0 x = 0 := by
  simp [nExpansionDigit]

@[simp, grind =] theorem nExpansionDigit_succ (N k : ℕ) (x : ℝ) :
    nExpansionDigit N (k + 1) x = ⌊(N : ℝ) / ((nExpansionMap N)^[k] x)⌋.toNat := by
  simp [nExpansionDigit]

/-- When `(nExpansionMap N)^[k] x > 0`, evaluating `nExpansionEta N` at the `k`-th iterate gives
the `(k + 1)`-th digit cast to `ℕ∞`. -/
theorem nExpansionEta_iterate_eq_digit {N k : ℕ} {x : ℝ} (hx : 0 < (nExpansionMap N)^[k] x) :
    nExpansionEta N ((nExpansionMap N)^[k] x) = (nExpansionDigit N (k + 1) x : ℕ∞) := by
  rw [nExpansionEta_of_ne_zero N hx.ne', nExpansionDigit_succ]

/-- Shifting the input by `nExpansionMap N` advances 1-indexed `N`-expansion digits by one step. -/
theorem nExpansionDigit_shift (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    nExpansionDigit N n (nExpansionMap N x) = nExpansionDigit N (n + 1) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [Function.iterate_succ_apply]

/-- Shifting the input by `m` iterates of `nExpansionMap N` advances 1-indexed digits by `m`. -/
theorem nExpansionDigit_iterate (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (x : ℝ) :
    nExpansionDigit N n ((nExpansionMap N)^[m] x) = nExpansionDigit N (n + m) x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (nExpansionMap N x),
      nExpansionDigit_shift N (by omega) x, Nat.add_assoc]

/-- When `(nExpansionMap N)^[k] x > 0`, the integer cast of `nExpansionDigit N (k + 1) x` equals
`⌊(N : ℝ) / ((nExpansionMap N)^[k] x)⌋` without truncation. -/
theorem intCast_nExpansionDigit_succ {N k : ℕ} {x : ℝ} (hx : 0 < (nExpansionMap N)^[k] x) :
    (nExpansionDigit N (k + 1) x : ℤ) = ⌊(N : ℝ) / ((nExpansionMap N)^[k] x)⌋ := by
  rw [nExpansionDigit_succ, Int.toNat_of_nonneg]
  exact Int.floor_nonneg.mpr (div_nonneg (Nat.cast_nonneg N) hx.le)

/-- If `(nExpansionMap N)^[k] x ∈ (0, 1]`, then `N ≤ nExpansionDigit N (k + 1) x`. -/
theorem le_nExpansionDigit_succ_of_mem_Ioc {N k : ℕ} {x : ℝ}
    (hx : (nExpansionMap N)^[k] x ∈ Set.Ioc 0 1) : N ≤ nExpansionDigit N (k + 1) x := by
  rw [← Int.ofNat_le, intCast_nExpansionDigit_succ hx.1, Int.le_floor]
  simpa using div_le_div_of_nonneg_left (Nat.cast_nonneg N) hx.1 hx.2

/-- Every `N`-expansion digit (`1 ≤ n`) of irrational `x ∈ (0, 1)` (`1 ≤ N`) is at least `N`. -/
theorem le_nExpansionDigit {N n : ℕ} {x : ℝ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hx : x ∈ Set.Ioo 0 1) (hirr : Irrational x) : N ≤ nExpansionDigit N n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk := iterate_nExpansionMap_mem_Ioo hN hx hirr k
  exact le_nExpansionDigit_succ_of_mem_Ioc ⟨hk.1, hk.2.le⟩

/-- Single-step division identity `(N : ℝ) / T_N^k(x) = ε_{k+1}(x) + T_N^{k+1}(x)`. -/
theorem div_iterate_eq_digit_add_iterate {N k : ℕ} {x : ℝ} (hx : 0 < (nExpansionMap N)^[k] x) :
    (N : ℝ) / ((nExpansionMap N)^[k] x) =
      (nExpansionDigit N (k + 1) x : ℝ) + (nExpansionMap N)^[k + 1] x := by
  have hcast : (nExpansionDigit N (k + 1) x : ℝ) = (⌊(N : ℝ) / ((nExpansionMap N)^[k] x)⌋ : ℝ) :=
    mod_cast intCast_nExpansionDigit_succ hx
  rw [Function.iterate_succ_apply', nExpansionMap_of_ne_zero N hx.ne', hcast]
  ring

/-- For `1 ≤ d` and `0 < x`, `⌊(N : ℝ) / x⌋ = d ↔ x ∈ ((N : ℝ) / (d + 1), (N : ℝ) / d]`. -/
theorem floor_div_eq_iff_mem_Ioc {N d : ℕ} {x : ℝ} (hd : 1 ≤ d) (hx : 0 < x) :
    ⌊(N : ℝ) / x⌋ = (d : ℤ) ↔ x ∈ Set.Ioc ((N : ℝ) / ((d : ℝ) + 1)) ((N : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [Int.floor_eq_iff, Set.mem_Ioc, Int.cast_natCast, le_div_iff₀ hx, div_lt_iff₀ hx,
    div_lt_iff₀' hd1_pos, le_div_iff₀' hd_pos]
  exact and_comm

/-- Characterization of `((N : ℝ) / (d + 1), (N : ℝ) / d]` via `⌊(N : ℝ) / x⌋ = d`. -/
theorem mem_Ioc_iff_nExpansionMap_and_floor {N d : ℕ} {x : ℝ} (hd : 1 ≤ d) (hx : 0 < x) :
    x ∈ Set.Ioc ((N : ℝ) / ((d : ℝ) + 1)) ((N : ℝ) / (d : ℝ)) ↔
      ⌊(N : ℝ) / x⌋ = (d : ℤ) ∧ nExpansionMap N x = (N : ℝ) / x - (d : ℝ) := by
  rw [← floor_div_eq_iff_mem_Ioc hd hx]
  refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
  rw [nExpansionMap_of_ne_zero N hx.ne', h, Int.cast_natCast]

/-- On `((N : ℝ) / (d + 1), (N : ℝ) / d)` (`1 ≤ N`, `1 ≤ d`), the first digit equals `d`. -/
theorem nExpansionDigit_one_eq_of_mem_Ioo {N d : ℕ} {x : ℝ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (hx : x ∈ Set.Ioo ((N : ℝ) / ((d : ℝ) + 1)) ((N : ℝ) / (d : ℝ))) :
    nExpansionDigit N 1 x = d := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hx_pos : 0 < x := lt_trans (div_pos hN_pos (by positivity)) hx.1
  simp [(floor_div_eq_iff_mem_Ioc hd hx_pos).mpr ⟨hx.1, hx.2.le⟩]

/-- On the open cylinder `((N : ℝ) / (d + 1), (N : ℝ) / d)` for `1 ≤ N` and `1 ≤ d`,
`nExpansionMap N x` equals `(N : ℝ) / x - d` and lies in `(0, 1)`. -/
theorem nExpansionMap_mem_Ioo_of_mem_Ioo {N d : ℕ} {x : ℝ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (hx : x ∈ Set.Ioo ((N : ℝ) / ((d : ℝ) + 1)) ((N : ℝ) / (d : ℝ))) :
    nExpansionMap N x = (N : ℝ) / x - (d : ℝ) ∧ nExpansionMap N x ∈ Set.Ioo 0 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hx_pos : 0 < x := lt_trans (div_pos hN_pos hd1_pos) hx.1
  have hmap := ((mem_Ioc_iff_nExpansionMap_and_floor hd hx_pos).mp ⟨hx.1, hx.2.le⟩).2
  refine ⟨hmap, ?_⟩
  rw [hmap, Set.mem_Ioo]
  have h1 : (d : ℝ) < (N : ℝ) / x := (lt_div_iff₀ hx_pos).mpr ((lt_div_iff₀' hd_pos).mp hx.2)
  have h2 : (N : ℝ) / x < (d : ℝ) + 1 :=
    (div_lt_iff₀ hx_pos).mpr ((div_lt_iff₀' hd1_pos).mp hx.1)
  constructor <;> linarith

/-- Complete two-way characterization of the open cylinder `((N : ℝ) / (d + 1), (N : ℝ) / d)` in
terms of the first digit and `nExpansionMap N x ∈ (0, 1)`. -/
theorem mem_Ioo_div_iff_digit_and_map {N d : ℕ} {x : ℝ} (hN : 1 ≤ N) (hd : 1 ≤ d) :
    x ∈ Set.Ioo ((N : ℝ) / ((d : ℝ) + 1)) ((N : ℝ) / (d : ℝ)) ↔
      0 < x ∧ nExpansionDigit N 1 x = d ∧ nExpansionMap N x ∈ Set.Ioo 0 1 := by
  constructor
  · intro hx
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact ⟨lt_trans (div_pos hN_pos (by positivity)) hx.1,
      nExpansionDigit_one_eq_of_mem_Ioo hN hd hx,
      (nExpansionMap_mem_Ioo_of_mem_Ioo hN hd hx).2⟩
  · rintro ⟨hx_pos, hdig, hmap⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdiv : (N : ℝ) / x = (d : ℝ) + nExpansionMap N x := by
      rw [← hdig]; exact div_iterate_eq_digit_add_iterate (N := N) (k := 0) hx_pos
    rw [Set.mem_Ioo, div_lt_iff₀' (by positivity), lt_div_iff₀' hd_pos, ← div_lt_iff₀ hx_pos,
      ← lt_div_iff₀ hx_pos, hdiv]
    exact ⟨by linarith [hmap.2], by linarith [hmap.1]⟩

/-! ### Digit-restricted sets in `(0, 1) \ ℚ` -/

/-- The set `E_M` of irrational numbers in `(0, 1)` whose `N`-expansion digits all lie in
`[N, M]`. -/
def boundedDigitsSet (N M : ℕ) : Set ℝ :=
  {x ∈ Set.Ioo 0 1 | Irrational x ∧
    ∀ n ≥ 1, N ≤ nExpansionDigit N n x ∧ nExpansionDigit N n x ≤ M}

theorem boundedDigitsSet_def (N M : ℕ) :
    boundedDigitsSet N M = {x ∈ Set.Ioo 0 1 | Irrational x ∧
      ∀ n ≥ 1, N ≤ nExpansionDigit N n x ∧ nExpansionDigit N n x ≤ M} := by rfl

@[simp, grind =] theorem mem_boundedDigitsSet_iff {N M : ℕ} {x : ℝ} :
    x ∈ boundedDigitsSet N M ↔ x ∈ Set.Ioo 0 1 ∧ Irrational x ∧
      ∀ n ≥ 1, N ≤ nExpansionDigit N n x ∧ nExpansionDigit N n x ≤ M := by rfl

/-- For `1 ≤ N`, the lower bound `N ≤ nExpansionDigit N n x` in `boundedDigitsSet N M` is
automatic. -/
theorem mem_boundedDigitsSet_iff_le {N M : ℕ} (hN : 1 ≤ N) {x : ℝ} :
    x ∈ boundedDigitsSet N M ↔
      x ∈ Set.Ioo 0 1 ∧ Irrational x ∧ ∀ n ≥ 1, nExpansionDigit N n x ≤ M := by
  rw [mem_boundedDigitsSet_iff]
  exact ⟨fun ⟨hx, hirr, h⟩ ↦ ⟨hx, hirr, fun n hn ↦ (h n hn).2⟩,
    fun ⟨hx, hirr, h⟩ ↦ ⟨hx, hirr, fun n hn ↦ ⟨le_nExpansionDigit hN hn hx hirr, h n hn⟩⟩⟩

/-- Monotonicity of `boundedDigitsSet` in the upper digit bound `M`. -/
theorem boundedDigitsSet_mono {N M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    boundedDigitsSet N M₁ ⊆ boundedDigitsSet N M₂ :=
  fun _ ⟨hx, hirr, h⟩ ↦ ⟨hx, hirr, fun n hn ↦ ⟨(h n hn).1, (h n hn).2.trans hM⟩⟩

/-- The set of irrational numbers in `(0, 1)` whose `N`-expansion digits all lie in `[A, B]`. -/
def digitRangeSet (N A B : ℕ) : Set ℝ :=
  {x ∈ Set.Ioo 0 1 | Irrational x ∧
    ∀ n ≥ 1, A ≤ nExpansionDigit N n x ∧ nExpansionDigit N n x ≤ B}

theorem digitRangeSet_def (N A B : ℕ) :
    digitRangeSet N A B = {x ∈ Set.Ioo 0 1 | Irrational x ∧
      ∀ n ≥ 1, A ≤ nExpansionDigit N n x ∧ nExpansionDigit N n x ≤ B} := by rfl

@[simp, grind =] theorem mem_digitRangeSet_iff {N A B : ℕ} {x : ℝ} :
    x ∈ digitRangeSet N A B ↔ x ∈ Set.Ioo 0 1 ∧ Irrational x ∧
      ∀ n ≥ 1, A ≤ nExpansionDigit N n x ∧ nExpansionDigit N n x ≤ B := by rfl

@[simp, grind =] theorem digitRangeSet_self_left (N M : ℕ) :
    digitRangeSet N N M = boundedDigitsSet N M := by rfl

/-- Inclusion of `digitRangeSet` under widening the interval `[A, B]`. -/
theorem digitRangeSet_mono {N A₁ A₂ B₁ B₂ : ℕ} (hA : A₂ ≤ A₁) (hB : B₁ ≤ B₂) :
    digitRangeSet N A₁ B₁ ⊆ digitRangeSet N A₂ B₂ :=
  fun _ ⟨hx, hirr, h⟩ ↦ ⟨hx, hirr, fun n hn ↦ ⟨hA.trans (h n hn).1, (h n hn).2.trans hB⟩⟩

/-- The set `F_N` of irrational numbers in `(0, 1)` whose `N`-expansion digits tend to `∞`. -/
def growingDigitsSet (N : ℕ) : Set ℝ :=
  {x ∈ Set.Ioo 0 1 | Irrational x ∧
    Filter.Tendsto (fun n : ℕ ↦ (nExpansionDigit N n x : ℝ)) Filter.atTop Filter.atTop}

theorem growingDigitsSet_def (N : ℕ) :
    growingDigitsSet N = {x ∈ Set.Ioo 0 1 | Irrational x ∧
      Filter.Tendsto (fun n : ℕ ↦ (nExpansionDigit N n x : ℝ)) Filter.atTop Filter.atTop} := by rfl

@[simp, grind =] theorem mem_growingDigitsSet_iff {N : ℕ} {x : ℝ} :
    x ∈ growingDigitsSet N ↔ x ∈ Set.Ioo 0 1 ∧ Irrational x ∧
      Filter.Tendsto (fun n : ℕ ↦ (nExpansionDigit N n x : ℝ)) Filter.atTop Filter.atTop := by rfl

/-- The set `F_{α, N}` of irrational numbers in `(0, 1)` all of whose `N`-expansion digits are at
least `α`. -/
def uniformLargeDigitsSet (N : ℕ) (α : ℝ) : Set ℝ :=
  {x ∈ Set.Ioo 0 1 | Irrational x ∧ ∀ n ≥ 1, α ≤ (nExpansionDigit N n x : ℝ)}

theorem uniformLargeDigitsSet_def (N : ℕ) (α : ℝ) :
    uniformLargeDigitsSet N α =
      {x ∈ Set.Ioo 0 1 | Irrational x ∧ ∀ n ≥ 1, α ≤ (nExpansionDigit N n x : ℝ)} := by rfl

@[simp, grind =] theorem mem_uniformLargeDigitsSet_iff {N : ℕ} {α : ℝ} {x : ℝ} :
    x ∈ uniformLargeDigitsSet N α ↔
      x ∈ Set.Ioo 0 1 ∧ Irrational x ∧ ∀ n ≥ 1, α ≤ (nExpansionDigit N n x : ℝ) := by rfl

/-- Antitonicity of `uniformLargeDigitsSet N α` in the lower digit threshold `α`. -/
theorem uniformLargeDigitsSet_anti {N : ℕ} {α β : ℝ} (h : α ≤ β) :
    uniformLargeDigitsSet N β ⊆ uniformLargeDigitsSet N α :=
  fun _ ⟨hx, hirr, hdig⟩ ↦ ⟨hx, hirr, fun n hn ↦ h.trans (hdig n hn)⟩

/-- Every element of `digitRangeSet N A B` lies in `uniformLargeDigitsSet N α` when `α ≤ A`. -/
theorem digitRangeSet_subset_uniformLargeDigitsSet {N A B : ℕ} {α : ℝ} (hα : α ≤ (A : ℝ)) :
    digitRangeSet N A B ⊆ uniformLargeDigitsSet N α := by
  rintro x ⟨hx, hirr, hdig⟩
  exact ⟨hx, hirr, fun n hn ↦ hα.trans (by exact_mod_cast (hdig n hn).1)⟩

/-- Every point of `growingDigitsSet N` (for `1 ≤ N`) eventually maps into
`uniformLargeDigitsSet N α` under iterates of `nExpansionMap N`. -/
theorem growingDigitsSet_subset_iUnion_preimage_uniformLargeDigitsSet {N : ℕ} (hN : 1 ≤ N)
    (α : ℝ) :
    growingDigitsSet N ⊆ ⋃ k : ℕ, (nExpansionMap N)^[k] ⁻¹' uniformLargeDigitsSet N α := by
  rintro x ⟨hx, hirr, htend⟩
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp htend α
  refine Set.mem_iUnion.mpr ⟨M, iterate_nExpansionMap_mem_Ioo hN hx hirr M,
    irrational_iterate_nExpansionMap hN hirr M, fun n hn ↦ ?_⟩
  rw [nExpansionDigit_iterate N hn M x]
  exact hM (n + M) (by omega)

end Papers.arxiv_2603_27635

end
