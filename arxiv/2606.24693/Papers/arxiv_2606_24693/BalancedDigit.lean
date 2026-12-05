module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity

/-!
# Balanced Representations, Carry Sequences, and Cardinality Bounds

This module develops the arithmetic, asymptotic-density, carry-linearity, and finite-enclosure
theory of balanced representations of real numbers as bi-infinite integer sequences over `ℤ`.

For a real number `r : ℝ` and index `i : ℤ`, the `i`-th balanced digit is
`balDigit r i = ⌊(i + 1) * r⌋ - ⌊i * r⌋`. Each digit belongs to `{⌊r⌋, ⌈r⌉}`, telescoping sums
recover floor differences, and symmetric averages over `[-K, K]` (as well as 2D horizontal and
vertical stripe indicators on `[-K, K] × [-K, K]` for `r ∈ [0, 1]`) converge to `r` as `K → ∞`.

We then formalize the parameterized real row/column sequence `balSeq y₀ σ τ β` and integer carry
sequence `balCarry y₀ α β A₁ B₁ C₁ D₁`, establishing the discrete step-linearity equations, exact
fractional-part decompositions, general finite `Finset ℤ` enclosures for arbitrary initial offsets
`y₀`, and sharp zero-offset enclosures `balDigitZeroFinset` and `carryFinset` together with their
exact cardinalities. By coordinate symmetry `(α ↔ β, i ↔ j, B ↔ C)`, this single parameterized API
instantiates directly to both horizontal `(y_j, c_{i, j})` and vertical `(z_i, d_{i, j})` data.

## Main declarations

* `balDigit`: balanced representation digit `⌊((i + 1 : ℤ) : ℝ) * r⌋ - ⌊(i : ℝ) * r⌋`,
  value dichotomies `{⌊r⌋, ⌊r⌋ + 1}` and `{⌊r⌋, ⌈r⌉}`, and `{0, 1}` bounds on `Set.Icc 0 1`.
* `sum_Ico_balDigit`, `sum_Icc_symm_balDigit`, `tendsto_avg_balDigit`,
  `card_filter_Icc_balDigit_eq_one`, `tendsto_card_symmSquare_balDigit_fst`,
  `tendsto_card_symmSquare_balDigit_snd`: telescoping sums and 1D/2D symmetric-box
  asymptotic densities.
* `balSeq`: parameterized row/column sequence
  `y₀ + σ * ⌊j * β⌋ + τ * (j - ⌊j * β⌋)`, step increments, and fractional-part bounds under
  `σ * β + τ * (1 - β) = 0`.
* `balCarry`, `balCarry_step`, `balCarry_step_symm`,
  `cast_balCarry_of_balDigit_eq_one`, `cast_balCarry_of_balDigit_eq_zero`,
  `cast_balCarry_eq_fract`: integer carry symbols, horizontal and vertical step-linearity
  identities, and exact fractional-part formulas.
* `balDigitFinset`, `balDigitZeroFinset`, `carryFinset`,
  `balCarryFinset`: explicit finite `Finset ℤ` enclosures for balanced digits and carries
  together with sharp cardinality formulas.

## Source correspondence

* : `balDigit`, `balDigit_eq_floor_or_ceil`,
  `balDigit_eq_zero_or_one`.
*  (default-tiling stripe densities):
  `sum_Ico_balDigit`, `sum_Icc_symm_balDigit`, `tendsto_avg_balDigit`,
  `card_filter_Icc_balDigit_eq_one`, `tendsto_card_symmSquare_balDigit_fst`,
  `tendsto_card_symmSquare_balDigit_snd`.
* , , , :
  `balSeq`, `balSeq_zero`, `balSeq_succ_sub_eq_linear`,
  `balSeq_succ_sub`, `balSeq_sub_init_eq_fract`,
  `abs_balSeq_sub_init_le`, `abs_balSeq_sub_init_le_add`.
* , , ,
  : `balCarry`, `balCarry_step`,
  `balCarry_step_symm`, `cast_balCarry_of_balDigit_eq_one`,
  `cast_balCarry_of_balDigit_eq_zero`, `cast_balCarry_eq_fract`.
*  (finiteness of the constructed tile alphabet) and
  : `balDigitFinset`,
  `balDigit_balSeq_mem_balDigitFinset`, `finite_range_balDigit_balSeq`,
  `balDigitZeroFinset`, `card_balDigitZeroFinset`,
  `balDigit_balSeq_zero_mem_balDigitZeroFinset`, `carryFinset`,
  `card_carryFinset`, `balCarry_mem_carryFinset_of_balDigit_eq_one`,
  `balCarry_mem_carryFinset_of_balDigit_eq_zero`, `balCarryFinset`,
  `balCarry_mem_balCarryFinset`, `finite_range_balCarry`.

## Formalization Notes

At the end of the proof of  (`main.tex`, lines 3974–3975), the displayed
prose expressions for the vertical carries write
`d_{i,j} = {j z_{i+1}} - {j z_i} - {j β} (C_2 - D_2)` when `bal_i(α) = 1` and
`d_{i,j} = {j z_{i+1}} - {j z_i} - {j β} (A_2 - B_2)` when `bal_i(α) = 0`;
expanding `\eqref{eq:carry2}` yields `+ {j β} (C_2 - D_2)` and `+ {j β} (A_2 - B_2)` respectively
(just as in `\eqref{eq:carry}` for `c_{i,j}` on lines 3971–3972). This sign does not affect the
finiteness bound in  or the cardinality bounds in
.
-/

@[expose] public section

namespace Papers.arxiv_2606_24693

/-! ### Balanced representation digits -/

/-- The `i`-th **balanced representation digit** of a real number `r`, defined by
`⌊(i + 1) * r⌋ - ⌊i * r⌋`. -/
noncomputable def balDigit (r : ℝ) (i : ℤ) : ℤ :=
  ⌊((i + 1 : ℤ) : ℝ) * r⌋ - ⌊(i : ℝ) * r⌋

theorem balDigit_def (r : ℝ) (i : ℤ) :
    balDigit r i = ⌊((i + 1 : ℤ) : ℝ) * r⌋ - ⌊(i : ℝ) * r⌋ := rfl

@[grind =] theorem balDigit_apply (r : ℝ) (i : ℤ) :
    balDigit r i = ⌊((i + 1 : ℤ) : ℝ) * r⌋ - ⌊(i : ℝ) * r⌋ := rfl

/-- Balanced representation digits of `0` vanish identically. -/
@[simp, grind =] theorem balDigit_zero_left (i : ℤ) : balDigit 0 i = 0 := by
  simp [balDigit]

/-- Balanced representation digits of `1` are identically `1`. -/
@[simp, grind =] theorem balDigit_one_left (i : ℤ) : balDigit 1 i = 1 := by
  simp [balDigit]

/-- Balanced representation digits of an integer `m : ℤ` are identically `m`. -/
@[simp, grind =] theorem balDigit_intCast (m : ℤ) (i : ℤ) : balDigit (m : ℝ) i = m := by
  have h1 : (((i + 1 : ℤ) : ℝ) * (m : ℝ)) = (((i + 1) * m : ℤ) : ℝ) := by push_cast; ring
  have h2 : ((i : ℝ) * (m : ℝ)) = ((i * m : ℤ) : ℝ) := by push_cast; ring
  rw [balDigit, h1, h2, Int.floor_intCast, Int.floor_intCast]
  ring

/-- Balanced representation digits of a natural number `n : ℕ` are identically `n`. -/
@[simp, grind =] theorem balDigit_natCast (n : ℕ) (i : ℤ) : balDigit (n : ℝ) i = n := by
  simpa using balDigit_intCast (n : ℤ) i

/-- At index `0`, the balanced representation digit of `r` equals `⌊r⌋`. -/
@[simp, grind =] theorem balDigit_zero_right (r : ℝ) : balDigit r 0 = ⌊r⌋ := by
  simp [balDigit]

/-- Shifting `r` by an integer `m` shifts every balanced digit by `m`. -/
theorem balDigit_add_intCast (r : ℝ) (m : ℤ) (i : ℤ) :
    balDigit (r + m) i = balDigit r i + m := by
  have h1 : ((i + 1 : ℤ) : ℝ) * (r + m) = ((i + 1 : ℤ) : ℝ) * r + (((i + 1) * m : ℤ) : ℝ) := by
    push_cast; ring
  have h2 : (i : ℝ) * (r + m) = (i : ℝ) * r + ((i * m : ℤ) : ℝ) := by
    push_cast; ring
  rw [balDigit, balDigit, h1, h2, Int.floor_add_intCast, Int.floor_add_intCast]
  ring

/-- Fractional-part decomposition of `balDigit r i` as a real number. -/
theorem cast_balDigit_eq_add_fract_sub_fract (r : ℝ) (i : ℤ) :
    (balDigit r i : ℝ) =
      r + Int.fract ((i : ℝ) * r) - Int.fract (((i + 1 : ℤ) : ℝ) * r) := by
  rw [balDigit, Int.cast_sub, ← Int.self_sub_fract (((i + 1 : ℤ) : ℝ) * r),
    ← Int.self_sub_fract ((i : ℝ) * r)]
  push_cast
  ring

/-- Every balanced digit of `r` equals either `⌊r⌋` or `⌊r⌋ + 1`. -/
theorem balDigit_eq_floor_or_floor_add_one (r : ℝ) (i : ℤ) :
    balDigit r i = ⌊r⌋ ∨ balDigit r i = ⌊r⌋ + 1 := by
  have hmul : ((i + 1 : ℤ) : ℝ) * r = (i : ℝ) * r + r := by push_cast; ring
  rw [balDigit, hmul]
  rcases Int.floor_add_eq_or ((i : ℝ) * r) r with h | h <;> omega

/-- Every balanced digit of `r` is bounded below by `⌊r⌋`. -/
theorem floor_le_balDigit (r : ℝ) (i : ℤ) : ⌊r⌋ ≤ balDigit r i := by
  rcases balDigit_eq_floor_or_floor_add_one r i with h | h <;> omega

/-- Every balanced digit of `r` is bounded above by `⌊r⌋ + 1`. -/
theorem balDigit_le_floor_add_one (r : ℝ) (i : ℤ) : balDigit r i ≤ ⌊r⌋ + 1 := by
  rcases balDigit_eq_floor_or_floor_add_one r i with h | h <;> omega

/-- Every balanced digit of `r` equals either `⌊r⌋` or `⌈r⌉`. -/
theorem balDigit_eq_floor_or_ceil (r : ℝ) (i : ℤ) :
    balDigit r i = ⌊r⌋ ∨ balDigit r i = ⌈r⌉ := by
  by_cases hr : r ∈ Set.range Int.cast
  · rcases hr with ⟨m, rfl⟩
    exact Or.inl (by simp)
  · have hceil : ⌈r⌉ = ⌊r⌋ + 1 := (Int.ceil_eq_floor_add_one_iff_notMem r).mpr hr
    rcases balDigit_eq_floor_or_floor_add_one r i with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans hceil.symm)

/-- Every balanced digit of `r` is bounded above by `⌈r⌉`. -/
theorem balDigit_le_ceil (r : ℝ) (i : ℤ) : balDigit r i ≤ ⌈r⌉ := by
  rcases balDigit_eq_floor_or_ceil r i with h | h
  · exact h ▸ Int.floor_le_ceil r
  · exact h.le

/-- If `0 ≤ r`, every balanced digit of `r` is nonnegative. -/
theorem balDigit_nonneg_of_nonneg {r : ℝ} (hr : 0 ≤ r) (i : ℤ) : 0 ≤ balDigit r i :=
  (Int.floor_nonneg.mpr hr).trans (floor_le_balDigit r i)

/-- If `r ≤ 1`, every balanced digit of `r` is at most `1`. -/
theorem balDigit_le_one_of_le_one {r : ℝ} (hr : r ≤ 1) (i : ℤ) : balDigit r i ≤ 1 :=
  (balDigit_le_ceil r i).trans (Int.ceil_le.mpr (by exact_mod_cast hr))

/-- For `r ∈ [0, 1]`, every balanced digit of `r` is nonnegative. -/
theorem balDigit_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) : 0 ≤ balDigit r i :=
  balDigit_nonneg_of_nonneg hr.1 i

/-- For `r ∈ [0, 1]`, every balanced digit of `r` is at most `1`. -/
theorem balDigit_le_one {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) : balDigit r i ≤ 1 :=
  balDigit_le_one_of_le_one hr.2 i

/-- For `r ∈ [0, 1]`, every balanced digit of `r` is either `0` or `1`. -/
theorem balDigit_eq_zero_or_one {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    balDigit r i = 0 ∨ balDigit r i = 1 := by
  have h0 := balDigit_nonneg hr i
  have h1 := balDigit_le_one hr i
  omega

theorem balDigit_ne_one_iff_eq_zero {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    balDigit r i ≠ 1 ↔ balDigit r i = 0 := by
  rcases balDigit_eq_zero_or_one hr i with h | h <;> simp [h]

theorem balDigit_ne_zero_iff_eq_one {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    balDigit r i ≠ 0 ↔ balDigit r i = 1 := by
  rcases balDigit_eq_zero_or_one hr i with h | h <;> simp [h]

/-! ### Telescoping sums and symmetric-box asymptotic density -/

/-- Telescoping sum of balanced digits over a half-open integer interval `Finset.Ico a b`. -/
theorem sum_Ico_balDigit (r : ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, balDigit r i = ⌊(b : ℝ) * r⌋ - ⌊(a : ℝ) * r⌋ := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
    balDigit]
  have hstep : ∀ k : ℕ, ((a + (k : ℤ) + 1 : ℤ) : ℝ) * r = ((a + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * r :=
    fun k ↦ by push_cast; ring
  simp_rw [hstep]
  rw [Finset.sum_range_sub (fun k : ℕ ↦ ⌊((a + (k : ℤ) : ℤ) : ℝ) * r⌋) (b - a).toNat]
  have htop : a + ((b - a).toNat : ℤ) = b := by omega
  rw [htop]
  simp

/-- Telescoping sum of balanced digits over a closed integer interval `Finset.Icc a b`. -/
theorem sum_Icc_balDigit (r : ℝ) {a b : ℤ} (hab : a ≤ b + 1) :
    ∑ i ∈ Finset.Icc a b, balDigit r i = ⌊((b + 1 : ℤ) : ℝ) * r⌋ - ⌊(a : ℝ) * r⌋ := by
  have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, sum_Ico_balDigit r hab]

/-- Telescoping sum of balanced digits over the symmetric interval `[-K, K]`. -/
theorem sum_Icc_symm_balDigit (r : ℝ) (K : ℕ) :
    ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), balDigit r i =
      ⌊(((K : ℤ) + 1 : ℤ) : ℝ) * r⌋ - ⌊(-(K : ℤ) : ℝ) * r⌋ := by
  simpa using sum_Icc_balDigit r (a := -(K : ℤ)) (b := (K : ℤ)) (by omega)

/-- The symmetric average of balanced digits of `r` over `[-K, K]` converges to `r` as `K → ∞`. -/
theorem tendsto_avg_balDigit (r : ℝ) :
    Filter.Tendsto
      (fun K : ℕ ↦
        ((∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), balDigit r i : ℤ) : ℝ) / (2 * (K : ℝ) + 1))
      Filter.atTop (nhds r) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hnat : Filter.Tendsto (fun K : ℕ ↦ (K : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⌈b⌉₊, fun n hn ↦ (Nat.le_ceil b).trans (Nat.cast_le.mpr hn)⟩
  have hinv : Filter.Tendsto (fun K : ℕ ↦ (2 * (K : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((hnat.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun K ↦ ?_) hinv
  have hpos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sum_Icc_symm_balDigit, Int.cast_sub, div_sub' hpos.ne', abs_div,
    abs_of_pos hpos, div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
  set u : ℝ := (((K : ℤ) + 1 : ℤ) : ℝ) * r
  set v : ℝ := (-(K : ℤ) : ℝ) * r
  have huv : u - v = r * (2 * (K : ℝ) + 1) := by
    simp only [u, v]
    push_cast
    ring
  have hu1 : u - 1 < (⌊u⌋ : ℝ) := Int.sub_one_lt_floor u
  have hu2 : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have hv1 : v - 1 < (⌊v⌋ : ℝ) := Int.sub_one_lt_floor v
  have hv2 : (⌊v⌋ : ℝ) ≤ v := Int.floor_le v
  rw [abs_le]
  constructor <;> linarith

/-- For `r ∈ [0, 1]`, the number of indices `i ∈ s` with `balDigit r i = 1` equals the sum of
`balDigit r i` over `s`. -/
theorem card_filter_balDigit_eq_one {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (s : Finset ℤ) :
    ((s.filter (fun i ↦ balDigit r i = 1)).card : ℤ) = ∑ i ∈ s, balDigit r i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.filter_insert, Finset.sum_insert ha]
    rcases balDigit_eq_zero_or_one hr a with h | h
    · simp [h, ih]
    · simp only [h, ↓reduceIte, Finset.mem_filter, ha, false_and, not_false_eq_true,
        Finset.card_insert_of_notMem, Nat.cast_add, Nat.cast_one, ih]
      ring

/-- For `r ∈ [0, 1]`, the real cardinality of `{i ∈ [-K, K] | balDigit r i = 1}` equals the real
cast of `∑ i ∈ [-K, K], balDigit r i`. -/
theorem card_filter_Icc_balDigit_eq_one {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (K : ℕ) :
    (((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun i ↦ balDigit r i = 1)).card : ℝ) =
      ((∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), balDigit r i : ℤ) : ℝ) := by
  exact_mod_cast card_filter_balDigit_eq_one hr (Finset.Icc (-(K : ℤ)) (K : ℤ))

private lemma card_Icc_symm_eq (K : ℕ) :
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) = 2 * (K : ℝ) + 1 := by
  have hcard : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  rw [hcard]
  push_cast
  ring

/-- For `α ∈ [0, 1]`, the proportion of sites `n ∈ [-K, K] × [-K, K]` with `balDigit α n.1 = 1`
converges to `α` as `K → ∞`. -/
theorem tendsto_card_symmSquare_balDigit_fst {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun K : ℕ ↦
        (((Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)).filter
            (fun n : ℤ × ℤ ↦ balDigit α n.1 = 1)).card : ℝ) /
          ((2 * (K : ℝ) + 1) ^ 2))
      Filter.atTop (nhds α) := by
  refine (tendsto_avg_balDigit α).congr fun K ↦ ?_
  let s := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hprod :
      (s ×ˢ s).filter (fun n : ℤ × ℤ ↦ balDigit α n.1 = 1) =
        s.filter (fun i ↦ balDigit α i = 1) ×ˢ s := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  have hpos : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
  rw [hprod, Finset.card_product, Nat.cast_mul, card_filter_Icc_balDigit_eq_one hα K,
    card_Icc_symm_eq K, sq, mul_div_mul_right _ _ hpos]

/-- For `β ∈ [0, 1]`, the proportion of sites `n ∈ [-K, K] × [-K, K]` with `balDigit β n.2 = 1`
converges to `β` as `K → ∞`. -/
theorem tendsto_card_symmSquare_balDigit_snd {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun K : ℕ ↦
        (((Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)).filter
            (fun n : ℤ × ℤ ↦ balDigit β n.2 = 1)).card : ℝ) /
          ((2 * (K : ℝ) + 1) ^ 2))
      Filter.atTop (nhds β) := by
  refine (tendsto_avg_balDigit β).congr fun K ↦ ?_
  let s := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hprod :
      (s ×ˢ s).filter (fun n : ℤ × ℤ ↦ balDigit β n.2 = 1) =
        s ×ˢ s.filter (fun j ↦ balDigit β j = 1) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  have hpos : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
  rw [hprod, Finset.card_product, Nat.cast_mul, card_filter_Icc_balDigit_eq_one hβ K,
    card_Icc_symm_eq K, sq, mul_div_mul_left _ _ hpos]

/-! ### Parameterized row/column real sequence `balSeq` -/

/-- Parameterized real sequence `y_j = y₀ + σ * ⌊j * β⌋ + τ * (j - ⌊j * β⌋)` whose balanced
representations encode edge labels along rows or columns. -/
noncomputable def balSeq (y₀ σ τ β : ℝ) (j : ℤ) : ℝ :=
  y₀ + σ * (⌊(j : ℝ) * β⌋ : ℝ) + τ * ((j : ℝ) - (⌊(j : ℝ) * β⌋ : ℝ))

theorem balSeq_def (y₀ σ τ β : ℝ) (j : ℤ) :
    balSeq y₀ σ τ β j =
      y₀ + σ * (⌊(j : ℝ) * β⌋ : ℝ) + τ * ((j : ℝ) - (⌊(j : ℝ) * β⌋ : ℝ)) := rfl

@[grind =] theorem balSeq_apply (y₀ σ τ β : ℝ) (j : ℤ) :
    balSeq y₀ σ τ β j =
      y₀ + σ * (⌊(j : ℝ) * β⌋ : ℝ) + τ * ((j : ℝ) - (⌊(j : ℝ) * β⌋ : ℝ)) := rfl

/-- At index `0`, `balSeq y₀ σ τ β 0` evaluates to the initial value `y₀`. -/
@[simp, grind =] theorem balSeq_zero (y₀ σ τ β : ℝ) : balSeq y₀ σ τ β 0 = y₀ := by
  simp [balSeq]

/-- Unconditional linear-combination formula for the step increment of `balSeq`. -/
theorem balSeq_succ_sub_eq_linear (y₀ σ τ β : ℝ) (j : ℤ) :
    balSeq y₀ σ τ β (j + 1) - balSeq y₀ σ τ β j =
      σ * (balDigit β j : ℝ) + τ * (1 - (balDigit β j : ℝ)) := by
  simp only [balSeq, balDigit]
  push_cast
  ring

/-- Step increment of `balSeq` for `β ∈ [0, 1]`: `balSeq` advances by `σ` when `balDigit β j = 1`
and by `τ` otherwise. -/
theorem balSeq_succ_sub {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (y₀ σ τ : ℝ) (j : ℤ) :
    balSeq y₀ σ τ β (j + 1) - balSeq y₀ σ τ β j =
      if balDigit β j = 1 then σ else τ := by
  rw [balSeq_succ_sub_eq_linear]
  rcases balDigit_eq_zero_or_one hβ j with h | h <;> simp [h]

/-- When `balDigit β j = 1`, advancing the index by `1` adds `σ` to `balSeq`. -/
theorem balSeq_succ_of_balDigit_eq_one {β : ℝ} (y₀ σ τ : ℝ) {j : ℤ} (hj : balDigit β j = 1) :
    balSeq y₀ σ τ β (j + 1) = balSeq y₀ σ τ β j + σ := by
  have h := balSeq_succ_sub_eq_linear y₀ σ τ β j
  rw [hj] at h
  push_cast at h
  linarith

/-- When `balDigit β j = 0`, advancing the index by `1` adds `τ` to `balSeq`. -/
theorem balSeq_succ_of_balDigit_eq_zero {β : ℝ} (y₀ σ τ : ℝ) {j : ℤ} (hj : balDigit β j = 0) :
    balSeq y₀ σ τ β (j + 1) = balSeq y₀ σ τ β j + τ := by
  have h := balSeq_succ_sub_eq_linear y₀ σ τ β j
  rw [hj] at h
  push_cast at h
  linarith

/-- Under the zero-average condition `σ * β + τ * (1 - β) = 0`, the displacement
`balSeq y₀ σ τ β j - y₀` equals `(τ - σ) * Int.fract (j * β)`. -/
theorem balSeq_sub_init_eq_fract {σ τ β : ℝ} (havg : σ * β + τ * (1 - β) = 0)
    (y₀ : ℝ) (j : ℤ) :
    balSeq y₀ σ τ β j - y₀ = (τ - σ) * Int.fract ((j : ℝ) * β) := by
  rw [balSeq, ← Int.self_sub_fract ((j : ℝ) * β)]
  calc
    y₀ + σ * ((j : ℝ) * β - Int.fract ((j : ℝ) * β)) +
        τ * ((j : ℝ) - ((j : ℝ) * β - Int.fract ((j : ℝ) * β))) - y₀
      = (j : ℝ) * (σ * β + τ * (1 - β)) + (τ - σ) * Int.fract ((j : ℝ) * β) := by ring
    _ = (τ - σ) * Int.fract ((j : ℝ) * β) := by rw [havg, mul_zero, zero_add]

/-- Specialization of `balSeq_sub_init_eq_fract` at initial value `y₀ = 0`. -/
theorem balSeq_zero_init_eq_fract {σ τ β : ℝ} (havg : σ * β + τ * (1 - β) = 0) (j : ℤ) :
    balSeq 0 σ τ β j = (τ - σ) * Int.fract ((j : ℝ) * β) := by
  simpa using balSeq_sub_init_eq_fract havg 0 j

/-- Under `σ * β + τ * (1 - β) = 0`, every term of `balSeq` stays within `|τ - σ|` of `y₀`. -/
theorem abs_balSeq_sub_init_le {σ τ β : ℝ} (havg : σ * β + τ * (1 - β) = 0)
    (y₀ : ℝ) (j : ℤ) :
    |balSeq y₀ σ τ β j - y₀| ≤ |τ - σ| := by
  rw [balSeq_sub_init_eq_fract havg y₀ j, abs_mul, Int.abs_fract]
  exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le

/-- Under `σ * β + τ * (1 - β) = 0`, every term of `balSeq` stays within `|σ| + |τ|` of `y₀`. -/
theorem abs_balSeq_sub_init_le_add {σ τ β : ℝ} (havg : σ * β + τ * (1 - β) = 0)
    (y₀ : ℝ) (j : ℤ) :
    |balSeq y₀ σ τ β j - y₀| ≤ |σ| + |τ| :=
  (abs_balSeq_sub_init_le havg y₀ j).trans ((abs_sub τ σ).trans (add_comm _ _).le)

/-! ### Carry sequence `balCarry`, step linearity, and fractional-part representation -/

/-- Parameterized integer carry sequence associated with `(y₀, α, β)` and integer corner weights
`(A₁, B₁, C₁, D₁)`. Setting `(z₀, β, α, A₂, C₂, B₂, D₂, j, i)` yields the symmetric vertical
carry sequence. -/
noncomputable def balCarry (y₀ α β : ℝ) (A₁ B₁ C₁ D₁ : ℤ) (i j : ℤ) : ℤ :=
  let σ := (1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ)
  let τ := (1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)
  let y := balSeq y₀ σ τ β
  if balDigit β j = 1 then
    ⌊(i : ℝ) * y j⌋ - ⌊(i : ℝ) * y (j + 1)⌋ + ⌊(i : ℝ) * α⌋ * D₁ + (i - ⌊(i : ℝ) * α⌋) * B₁
  else
    ⌊(i : ℝ) * y j⌋ - ⌊(i : ℝ) * y (j + 1)⌋ + ⌊(i : ℝ) * α⌋ * C₁ + (i - ⌊(i : ℝ) * α⌋) * A₁

theorem balCarry_def (y₀ α β : ℝ) (A₁ B₁ C₁ D₁ i j : ℤ) :
    balCarry y₀ α β A₁ B₁ C₁ D₁ i j =
      let σ := (1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ)
      let τ := (1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)
      let y := balSeq y₀ σ τ β
      if balDigit β j = 1 then
        ⌊(i : ℝ) * y j⌋ - ⌊(i : ℝ) * y (j + 1)⌋ + ⌊(i : ℝ) * α⌋ * D₁ + (i - ⌊(i : ℝ) * α⌋) * B₁
      else
        ⌊(i : ℝ) * y j⌋ - ⌊(i : ℝ) * y (j + 1)⌋ + ⌊(i : ℝ) * α⌋ * C₁ + (i - ⌊(i : ℝ) * α⌋) * A₁ :=
  rfl

@[grind =] theorem balCarry_apply (y₀ α β : ℝ) (A₁ B₁ C₁ D₁ i j : ℤ) :
    balCarry y₀ α β A₁ B₁ C₁ D₁ i j =
      let σ := (1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ)
      let τ := (1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)
      let y := balSeq y₀ σ τ β
      if balDigit β j = 1 then
        ⌊(i : ℝ) * y j⌋ - ⌊(i : ℝ) * y (j + 1)⌋ + ⌊(i : ℝ) * α⌋ * D₁ + (i - ⌊(i : ℝ) * α⌋) * B₁
      else
        ⌊(i : ℝ) * y j⌋ - ⌊(i : ℝ) * y (j + 1)⌋ + ⌊(i : ℝ) * α⌋ * C₁ + (i - ⌊(i : ℝ) * α⌋) * A₁ :=
  rfl

/-- At `i = 0`, every carry symbol vanishes. -/
@[simp, grind =] theorem balCarry_zero_left (y₀ α β : ℝ) (A₁ B₁ C₁ D₁ j : ℤ) :
    balCarry y₀ α β A₁ B₁ C₁ D₁ 0 j = 0 := by
  simp [balCarry]

theorem balCarry_of_balDigit_eq_one (y₀ α : ℝ) {β : ℝ} (A₁ B₁ C₁ D₁ i : ℤ) {j : ℤ}
    (hj : balDigit β j = 1) :
    balCarry y₀ α β A₁ B₁ C₁ D₁ i j =
      ⌊(i : ℝ) * balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
          ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β j⌋ -
        ⌊(i : ℝ) * balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
          ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β (j + 1)⌋ +
        ⌊(i : ℝ) * α⌋ * D₁ + (i - ⌊(i : ℝ) * α⌋) * B₁ := by
  simp [balCarry, hj]

theorem balCarry_of_balDigit_ne_one (y₀ α : ℝ) {β : ℝ} (A₁ B₁ C₁ D₁ i : ℤ) {j : ℤ}
    (hj : balDigit β j ≠ 1) :
    balCarry y₀ α β A₁ B₁ C₁ D₁ i j =
      ⌊(i : ℝ) * balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
          ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β j⌋ -
        ⌊(i : ℝ) * balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
          ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β (j + 1)⌋ +
        ⌊(i : ℝ) * α⌋ * C₁ + (i - ⌊(i : ℝ) * α⌋) * A₁ := by
  simp [balCarry, hj]

theorem balCarry_of_balDigit_eq_zero (y₀ α : ℝ) {β : ℝ} (A₁ B₁ C₁ D₁ i : ℤ) {j : ℤ}
    (hj : balDigit β j = 0) :
    balCarry y₀ α β A₁ B₁ C₁ D₁ i j =
      ⌊(i : ℝ) * balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
          ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β j⌋ -
        ⌊(i : ℝ) * balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
          ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β (j + 1)⌋ +
        ⌊(i : ℝ) * α⌋ * C₁ + (i - ⌊(i : ℝ) * α⌋) * A₁ := by
  simp [balCarry, hj]

/-- Discrete step-linearity identity for `balCarry` and `balDigit`: for `α, β ∈ [0, 1]`, the
signed boundary sum around site `(i, j)` evaluates to `A₁`, `B₁`, `C₁`, or `D₁` according to the
pair of balanced digits `(balDigit α i, balDigit β j)`. -/
theorem balCarry_step (y₀ : ℝ) {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (A₁ B₁ C₁ D₁ i j : ℤ) :
    balCarry y₀ α β A₁ B₁ C₁ D₁ (i + 1) j +
      balDigit (balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
        ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β (j + 1)) i -
      balCarry y₀ α β A₁ B₁ C₁ D₁ i j -
      balDigit (balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
        ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β j) i =
      if balDigit α i = 0 then (if balDigit β j = 0 then A₁ else B₁)
      else (if balDigit β j = 0 then C₁ else D₁) := by
  let y := balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
    ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β
  change balCarry y₀ α β A₁ B₁ C₁ D₁ (i + 1) j + balDigit (y (j + 1)) i -
      balCarry y₀ α β A₁ B₁ C₁ D₁ i j - balDigit (y j) i = _
  rcases balDigit_eq_zero_or_one hβ j with hj | hj
  · rw [balCarry_of_balDigit_eq_zero y₀ α A₁ B₁ C₁ D₁ (i + 1) hj,
      balCarry_of_balDigit_eq_zero y₀ α A₁ B₁ C₁ D₁ i hj]
    change (⌊((i + 1 : ℤ) : ℝ) * y j⌋ - ⌊((i + 1 : ℤ) : ℝ) * y (j + 1)⌋ +
          ⌊((i + 1 : ℤ) : ℝ) * α⌋ * C₁ + (i + 1 - ⌊((i + 1 : ℤ) : ℝ) * α⌋) * A₁) +
        (⌊((i + 1 : ℤ) : ℝ) * y (j + 1)⌋ - ⌊(i : ℝ) * y (j + 1)⌋) -
        (⌊(i : ℝ) * y j⌋ - ⌊(i : ℝ) * y (j + 1)⌋ + ⌊(i : ℝ) * α⌋ * C₁ +
          (i - ⌊(i : ℝ) * α⌋) * A₁) -
        (⌊((i + 1 : ℤ) : ℝ) * y j⌋ - ⌊(i : ℝ) * y j⌋) = _
    have hlin :
        (⌊((i + 1 : ℤ) : ℝ) * y j⌋ - ⌊((i + 1 : ℤ) : ℝ) * y (j + 1)⌋ +
            ⌊((i + 1 : ℤ) : ℝ) * α⌋ * C₁ + (i + 1 - ⌊((i + 1 : ℤ) : ℝ) * α⌋) * A₁) +
          (⌊((i + 1 : ℤ) : ℝ) * y (j + 1)⌋ - ⌊(i : ℝ) * y (j + 1)⌋) -
          (⌊(i : ℝ) * y j⌋ - ⌊(i : ℝ) * y (j + 1)⌋ + ⌊(i : ℝ) * α⌋ * C₁ +
            (i - ⌊(i : ℝ) * α⌋) * A₁) -
          (⌊((i + 1 : ℤ) : ℝ) * y j⌋ - ⌊(i : ℝ) * y j⌋) =
          balDigit α i * C₁ + (1 - balDigit α i) * A₁ := by
      rw [balDigit]
      ring
    rw [hlin]
    rcases balDigit_eq_zero_or_one hα i with hi | hi <;> simp [hi, hj]
  · rw [balCarry_of_balDigit_eq_one y₀ α A₁ B₁ C₁ D₁ (i + 1) hj,
      balCarry_of_balDigit_eq_one y₀ α A₁ B₁ C₁ D₁ i hj]
    change (⌊((i + 1 : ℤ) : ℝ) * y j⌋ - ⌊((i + 1 : ℤ) : ℝ) * y (j + 1)⌋ +
          ⌊((i + 1 : ℤ) : ℝ) * α⌋ * D₁ + (i + 1 - ⌊((i + 1 : ℤ) : ℝ) * α⌋) * B₁) +
        (⌊((i + 1 : ℤ) : ℝ) * y (j + 1)⌋ - ⌊(i : ℝ) * y (j + 1)⌋) -
        (⌊(i : ℝ) * y j⌋ - ⌊(i : ℝ) * y (j + 1)⌋ + ⌊(i : ℝ) * α⌋ * D₁ +
          (i - ⌊(i : ℝ) * α⌋) * B₁) -
        (⌊((i + 1 : ℤ) : ℝ) * y j⌋ - ⌊(i : ℝ) * y j⌋) = _
    have hlin :
        (⌊((i + 1 : ℤ) : ℝ) * y j⌋ - ⌊((i + 1 : ℤ) : ℝ) * y (j + 1)⌋ +
            ⌊((i + 1 : ℤ) : ℝ) * α⌋ * D₁ + (i + 1 - ⌊((i + 1 : ℤ) : ℝ) * α⌋) * B₁) +
          (⌊((i + 1 : ℤ) : ℝ) * y (j + 1)⌋ - ⌊(i : ℝ) * y (j + 1)⌋) -
          (⌊(i : ℝ) * y j⌋ - ⌊(i : ℝ) * y (j + 1)⌋ + ⌊(i : ℝ) * α⌋ * D₁ +
            (i - ⌊(i : ℝ) * α⌋) * B₁) -
          (⌊((i + 1 : ℤ) : ℝ) * y j⌋ - ⌊(i : ℝ) * y j⌋) =
          balDigit α i * D₁ + (1 - balDigit α i) * B₁ := by
      rw [balDigit]
      ring
    rw [hlin]
    rcases balDigit_eq_zero_or_one hα i with hi | hi <;> simp [hi, hj]

/-- Symmetric vertical-direction specialization of `balCarry_step` under the parameter swap
`(α ↔ β, i ↔ j, B ↔ C)`. -/
theorem balCarry_step_symm (z₀ : ℝ) {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (A₂ B₂ C₂ D₂ i j : ℤ) :
    balCarry z₀ β α A₂ C₂ B₂ D₂ (j + 1) i +
      balDigit (balSeq z₀ ((1 - β) * (C₂ : ℝ) + β * (D₂ : ℝ))
        ((1 - β) * (A₂ : ℝ) + β * (B₂ : ℝ)) α (i + 1)) j -
      balCarry z₀ β α A₂ C₂ B₂ D₂ j i -
      balDigit (balSeq z₀ ((1 - β) * (C₂ : ℝ) + β * (D₂ : ℝ))
        ((1 - β) * (A₂ : ℝ) + β * (B₂ : ℝ)) α i) j =
      if balDigit α i = 0 then (if balDigit β j = 0 then A₂ else B₂)
      else (if balDigit β j = 0 then C₂ else D₂) := by
  rw [balCarry_step z₀ hβ hα A₂ C₂ B₂ D₂ j i]
  rcases balDigit_eq_zero_or_one hα i with hi | hi <;>
    rcases balDigit_eq_zero_or_one hβ j with hj | hj <;>
    simp [hi, hj]

/-- Fractional-part representation of `balCarry` when `balDigit β j = 1`. -/
theorem cast_balCarry_of_balDigit_eq_one (y₀ α : ℝ) {β : ℝ} (A₁ B₁ C₁ D₁ i : ℤ) {j : ℤ}
    (hj : balDigit β j = 1) :
    (balCarry y₀ α β A₁ B₁ C₁ D₁ i j : ℝ) =
      Int.fract ((i : ℝ) * balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
          ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β (j + 1)) -
        Int.fract ((i : ℝ) * balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
          ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β j) +
        Int.fract ((i : ℝ) * α) * ((B₁ - D₁ : ℤ) : ℝ) := by
  let σ := (1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ)
  let τ := (1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)
  let y := balSeq y₀ σ τ β
  have hy : y (j + 1) = y j + σ := balSeq_succ_of_balDigit_eq_one y₀ σ τ hj
  rw [balCarry_of_balDigit_eq_one y₀ α A₁ B₁ C₁ D₁ i hj]
  change ((⌊(i : ℝ) * y j⌋ - ⌊(i : ℝ) * y (j + 1)⌋ + ⌊(i : ℝ) * α⌋ * D₁ +
        (i - ⌊(i : ℝ) * α⌋) * B₁ : ℤ) : ℝ) =
      Int.fract ((i : ℝ) * y (j + 1)) - Int.fract ((i : ℝ) * y j) +
        Int.fract ((i : ℝ) * α) * ((B₁ - D₁ : ℤ) : ℝ)
  push_cast
  rw [← Int.self_sub_fract ((i : ℝ) * y j), ← Int.self_sub_fract ((i : ℝ) * y (j + 1)),
    ← Int.self_sub_fract ((i : ℝ) * α)]
  calc
    (i : ℝ) * y j - Int.fract ((i : ℝ) * y j) -
        ((i : ℝ) * y (j + 1) - Int.fract ((i : ℝ) * y (j + 1))) +
        ((i : ℝ) * α - Int.fract ((i : ℝ) * α)) * (D₁ : ℝ) +
        ((i : ℝ) - ((i : ℝ) * α - Int.fract ((i : ℝ) * α))) * (B₁ : ℝ)
      = (i : ℝ) * (y j - y (j + 1) + σ) +
          (Int.fract ((i : ℝ) * y (j + 1)) - Int.fract ((i : ℝ) * y j) +
            Int.fract ((i : ℝ) * α) * ((B₁ : ℝ) - (D₁ : ℝ))) := by
          simp only [σ]
          ring
    _ = Int.fract ((i : ℝ) * y (j + 1)) - Int.fract ((i : ℝ) * y j) +
          Int.fract ((i : ℝ) * α) * ((B₁ : ℝ) - (D₁ : ℝ)) := by
          rw [hy]
          ring

/-- Fractional-part representation of `balCarry` when `balDigit β j = 0`. -/
theorem cast_balCarry_of_balDigit_eq_zero (y₀ α : ℝ) {β : ℝ} (A₁ B₁ C₁ D₁ i : ℤ) {j : ℤ}
    (hj : balDigit β j = 0) :
    (balCarry y₀ α β A₁ B₁ C₁ D₁ i j : ℝ) =
      Int.fract ((i : ℝ) * balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
          ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β (j + 1)) -
        Int.fract ((i : ℝ) * balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
          ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β j) +
        Int.fract ((i : ℝ) * α) * ((A₁ - C₁ : ℤ) : ℝ) := by
  let σ := (1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ)
  let τ := (1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)
  let y := balSeq y₀ σ τ β
  have hy : y (j + 1) = y j + τ := balSeq_succ_of_balDigit_eq_zero y₀ σ τ hj
  rw [balCarry_of_balDigit_eq_zero y₀ α A₁ B₁ C₁ D₁ i hj]
  change ((⌊(i : ℝ) * y j⌋ - ⌊(i : ℝ) * y (j + 1)⌋ + ⌊(i : ℝ) * α⌋ * C₁ +
        (i - ⌊(i : ℝ) * α⌋) * A₁ : ℤ) : ℝ) =
      Int.fract ((i : ℝ) * y (j + 1)) - Int.fract ((i : ℝ) * y j) +
        Int.fract ((i : ℝ) * α) * ((A₁ - C₁ : ℤ) : ℝ)
  push_cast
  rw [← Int.self_sub_fract ((i : ℝ) * y j), ← Int.self_sub_fract ((i : ℝ) * y (j + 1)),
    ← Int.self_sub_fract ((i : ℝ) * α)]
  calc
    (i : ℝ) * y j - Int.fract ((i : ℝ) * y j) -
        ((i : ℝ) * y (j + 1) - Int.fract ((i : ℝ) * y (j + 1))) +
        ((i : ℝ) * α - Int.fract ((i : ℝ) * α)) * (C₁ : ℝ) +
        ((i : ℝ) - ((i : ℝ) * α - Int.fract ((i : ℝ) * α))) * (A₁ : ℝ)
      = (i : ℝ) * (y j - y (j + 1) + τ) +
          (Int.fract ((i : ℝ) * y (j + 1)) - Int.fract ((i : ℝ) * y j) +
            Int.fract ((i : ℝ) * α) * ((A₁ : ℝ) - (C₁ : ℝ))) := by
          simp only [τ]
          ring
    _ = Int.fract ((i : ℝ) * y (j + 1)) - Int.fract ((i : ℝ) * y j) +
          Int.fract ((i : ℝ) * α) * ((A₁ : ℝ) - (C₁ : ℝ)) := by
          rw [hy]
          ring

/-- Unified fractional-part representation of `balCarry` for `β ∈ [0, 1]`. -/
theorem cast_balCarry_eq_fract (y₀ α : ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (A₁ B₁ C₁ D₁ i j : ℤ) :
    (balCarry y₀ α β A₁ B₁ C₁ D₁ i j : ℝ) =
      Int.fract ((i : ℝ) * balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
          ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β (j + 1)) -
        Int.fract ((i : ℝ) * balSeq y₀ ((1 - α) * (B₁ : ℝ) + α * (D₁ : ℝ))
          ((1 - α) * (A₁ : ℝ) + α * (C₁ : ℝ)) β j) +
        Int.fract ((i : ℝ) * α) *
          (if balDigit β j = 1 then ((B₁ - D₁ : ℤ) : ℝ) else ((A₁ - C₁ : ℤ) : ℝ)) := by
  rcases balDigit_eq_zero_or_one hβ j with hj | hj
  · simp only [hj, zero_ne_one, ↓reduceIte]
    exact cast_balCarry_of_balDigit_eq_zero y₀ α A₁ B₁ C₁ D₁ i hj
  · simp only [hj, ↓reduceIte]
    exact cast_balCarry_of_balDigit_eq_one y₀ α A₁ B₁ C₁ D₁ i hj

/-! ### Explicit finite `Finset ℤ` enclosures and sharp cardinality bounds -/

/-- Explicit finite `Finset ℤ` enclosure `Finset.Icc ⌊y₀ - |τ - σ|⌋ ⌈y₀ + |τ - σ|⌉` containing all
balanced digits `balDigit (balSeq y₀ σ τ β j) i` for arbitrary initial value `y₀ : ℝ` whenever
`σ * β + τ * (1 - β) = 0`. -/
noncomputable def balDigitFinset (y₀ σ τ : ℝ) : Finset ℤ :=
  Finset.Icc ⌊y₀ - |τ - σ|⌋ ⌈y₀ + |τ - σ|⌉

theorem balDigitFinset_def (y₀ σ τ : ℝ) :
    balDigitFinset y₀ σ τ = Finset.Icc ⌊y₀ - |τ - σ|⌋ ⌈y₀ + |τ - σ|⌉ := rfl

@[grind =] theorem balDigitFinset_apply (y₀ σ τ : ℝ) :
    balDigitFinset y₀ σ τ = Finset.Icc ⌊y₀ - |τ - σ|⌋ ⌈y₀ + |τ - σ|⌉ := rfl

/-- Under `σ * β + τ * (1 - β) = 0`, every balanced digit `balDigit (balSeq y₀ σ τ β j) i` lies in
`balDigitFinset y₀ σ τ`. -/
theorem balDigit_balSeq_mem_balDigitFinset {σ τ β : ℝ} (havg : σ * β + τ * (1 - β) = 0)
    (y₀ : ℝ) (i j : ℤ) :
    balDigit (balSeq y₀ σ τ β j) i ∈ balDigitFinset y₀ σ τ := by
  rw [balDigitFinset, Finset.mem_Icc]
  have habs := abs_balSeq_sub_init_le havg y₀ j
  rw [abs_le] at habs
  have hlo : y₀ - |τ - σ| ≤ balSeq y₀ σ τ β j := by linarith
  have hhi : balSeq y₀ σ τ β j ≤ y₀ + |τ - σ| := by linarith
  exact ⟨(Int.floor_mono hlo).trans (floor_le_balDigit _ i),
    (balDigit_le_ceil _ i).trans (Int.ceil_mono hhi)⟩

/-- Under `σ * β + τ * (1 - β) = 0`, the set of all balanced digits `balDigit (balSeq y₀ σ τ β j) i`
as `(i, j)` ranges over `ℤ × ℤ` is finite. -/
theorem finite_range_balDigit_balSeq {σ τ β : ℝ} (havg : σ * β + τ * (1 - β) = 0) (y₀ : ℝ) :
    (Set.range (fun n : ℤ × ℤ ↦ balDigit (balSeq y₀ σ τ β n.2) n.1)).Finite := by
  refine (balDigitFinset y₀ σ τ).finite_toSet.subset ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact balDigit_balSeq_mem_balDigitFinset havg y₀ i j

/-- Sharp finite `Finset ℤ` enclosure for balanced digits of `balSeq 0 σ τ β j` with zero initial
offset, parameterized by `δ = τ - σ`: `Icc 0 ⌈δ⌉` when `0 ≤ δ` and `Icc (-⌈-δ⌉) 0` when `δ < 0`. -/
noncomputable def balDigitZeroFinset (δ : ℝ) : Finset ℤ :=
  if 0 ≤ δ then Finset.Icc 0 ⌈δ⌉ else Finset.Icc (-⌈-δ⌉) 0

theorem balDigitZeroFinset_def (δ : ℝ) :
    balDigitZeroFinset δ = if 0 ≤ δ then Finset.Icc 0 ⌈δ⌉ else Finset.Icc (-⌈-δ⌉) 0 := rfl

@[grind =] theorem balDigitZeroFinset_apply (δ : ℝ) :
    balDigitZeroFinset δ = if 0 ≤ δ then Finset.Icc 0 ⌈δ⌉ else Finset.Icc (-⌈-δ⌉) 0 := rfl

/-- At `δ = 0`, `balDigitZeroFinset 0` is the singleton `{0}`. -/
@[simp, grind =] theorem balDigitZeroFinset_zero : balDigitZeroFinset 0 = {0} := by
  simp [balDigitZeroFinset]

theorem balDigitZeroFinset_of_nonneg {δ : ℝ} (hδ : 0 ≤ δ) :
    balDigitZeroFinset δ = Finset.Icc 0 ⌈δ⌉ := by
  simp [balDigitZeroFinset, hδ]

theorem balDigitZeroFinset_of_neg {δ : ℝ} (hδ : δ < 0) :
    balDigitZeroFinset δ = Finset.Icc (-⌈-δ⌉) 0 := by
  simp [balDigitZeroFinset, hδ.not_ge]

private lemma ceil_abs_add_one_pos (δ : ℝ) : 0 < ⌈|δ| + 1⌉ := by
  have h : 0 ≤ ⌈|δ|⌉ := Int.ceil_nonneg (abs_nonneg δ)
  rw [Int.ceil_add_one]
  omega

/-- Exact cardinality of `balDigitZeroFinset δ`: `#(balDigitZeroFinset δ) = (⌈|δ| + 1⌉).toNat`. -/
@[simp] theorem card_balDigitZeroFinset (δ : ℝ) :
    (balDigitZeroFinset δ).card = (⌈|δ| + 1⌉).toNat := by
  rw [balDigitZeroFinset, Int.ceil_add_one]
  split_ifs with hδ
  · have hceil : 0 ≤ ⌈δ⌉ := Int.ceil_nonneg hδ
    rw [Int.card_Icc, abs_of_nonneg hδ]
    omega
  · have hneg : 0 ≤ -δ := by linarith
    have hceil : 0 ≤ ⌈-δ⌉ := Int.ceil_nonneg hneg
    rw [Int.card_Icc, abs_of_neg (lt_of_not_ge hδ)]
    omega

/-- Equivalent cardinality formula `#(balDigitZeroFinset δ) = (⌈|δ|⌉).toNat + 1`. -/
theorem card_balDigitZeroFinset_eq_add_one (δ : ℝ) :
    (balDigitZeroFinset δ).card = (⌈|δ|⌉).toNat + 1 := by
  have h : 0 ≤ ⌈|δ|⌉ := Int.ceil_nonneg (abs_nonneg δ)
  rw [card_balDigitZeroFinset, Int.ceil_add_one]
  omega

/-- Integer-cast cardinality formula for `balDigitZeroFinset δ`. -/
theorem natCast_card_balDigitZeroFinset_int (δ : ℝ) :
    ((balDigitZeroFinset δ).card : ℤ) = ⌈|δ| + 1⌉ := by
  rw [card_balDigitZeroFinset, Int.toNat_of_nonneg (ceil_abs_add_one_pos δ).le]

/-- Equivalent integer-cast cardinality formula `((balDigitZeroFinset δ).card : ℤ) = ⌈|δ|⌉ + 1`. -/
theorem natCast_card_balDigitZeroFinset_eq_add_one (δ : ℝ) :
    ((balDigitZeroFinset δ).card : ℤ) = ⌈|δ|⌉ + 1 := by
  rw [natCast_card_balDigitZeroFinset_int, Int.ceil_add_one]

/-- Under `σ * β + τ * (1 - β) = 0`, every balanced digit `balDigit (balSeq 0 σ τ β j) i` with
initial value `y₀ = 0` belongs to `balDigitZeroFinset (τ - σ)`. -/
theorem balDigit_balSeq_zero_mem_balDigitZeroFinset {σ τ β : ℝ}
    (havg : σ * β + τ * (1 - β) = 0) (i j : ℤ) :
    balDigit (balSeq 0 σ τ β j) i ∈ balDigitZeroFinset (τ - σ) := by
  rw [balSeq_zero_init_eq_fract havg j, balDigitZeroFinset]
  set δ := τ - σ
  set f := Int.fract ((j : ℝ) * β)
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f ≤ 1 := (Int.fract_lt_one _).le
  split_ifs with hδ
  · rw [Finset.mem_Icc]
    have hr0 : 0 ≤ δ * f := mul_nonneg hδ hf0
    have hr1 : δ * f ≤ δ := mul_le_of_le_one_right hδ hf1
    exact ⟨balDigit_nonneg_of_nonneg hr0 i,
      (balDigit_le_ceil _ i).trans (Int.ceil_mono hr1)⟩
  · rw [Finset.mem_Icc, Int.ceil_neg, neg_neg]
    have hδ' : δ ≤ 0 := le_of_not_ge hδ
    have hr0 : δ ≤ δ * f := by
      simpa using mul_le_mul_of_nonpos_left hf1 hδ'
    have hr1 : δ * f ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hδ' hf0
    exact ⟨(Int.floor_mono hr0).trans (floor_le_balDigit _ i),
      (balDigit_le_ceil _ i).trans ((Int.ceil_mono hr1).trans (by simp))⟩

/-- Sharp finite `Finset ℤ` enclosure for integer carry symbols with parameter `m : ℤ`:
`Finset.Icc 0 m` when `0 ≤ m` and `Finset.Icc m 0` when `m < 0`. -/
def carryFinset (m : ℤ) : Finset ℤ :=
  if 0 ≤ m then Finset.Icc 0 m else Finset.Icc m 0

theorem carryFinset_def (m : ℤ) :
    carryFinset m = if 0 ≤ m then Finset.Icc 0 m else Finset.Icc m 0 := rfl

@[grind =] theorem carryFinset_apply (m : ℤ) :
    carryFinset m = if 0 ≤ m then Finset.Icc 0 m else Finset.Icc m 0 := rfl

/-- At `m = 0`, `carryFinset 0` is the singleton `{0}`. -/
@[simp, grind =] theorem carryFinset_zero : carryFinset 0 = {0} := by
  simp [carryFinset]

theorem carryFinset_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    carryFinset m = Finset.Icc 0 m := by
  simp [carryFinset, hm]

theorem carryFinset_of_nonpos {m : ℤ} (hm : m ≤ 0) :
    carryFinset m = Finset.Icc m 0 := by
  rcases hm.eq_or_lt with rfl | hm
  · simp [carryFinset]
  · simp [carryFinset, hm.not_ge]

/-- Identification of `carryFinset m` with the unordered interval `Finset.uIcc 0 m`. -/
theorem carryFinset_eq_uIcc (m : ℤ) : carryFinset m = Finset.uIcc 0 m := by
  rw [carryFinset, Finset.uIcc]
  split_ifs with hm
  · rw [min_eq_left hm, max_eq_right hm]
  · have hm' : m ≤ 0 := le_of_not_ge hm
    rw [min_eq_right hm', max_eq_left hm']

/-- Exact cardinality of `carryFinset m`: `#(carryFinset m) = m.natAbs + 1`. -/
@[simp] theorem card_carryFinset (m : ℤ) : (carryFinset m).card = m.natAbs + 1 := by
  rw [carryFinset]
  split_ifs with hm <;> rw [Int.card_Icc] <;> omega

/-- Equivalent `Int.toNat` cardinality formula `#(carryFinset m) = (|m| + 1).toNat`. -/
theorem card_carryFinset_eq_toNat (m : ℤ) : (carryFinset m).card = (|m| + 1).toNat := by
  rw [card_carryFinset, Int.abs_eq_natAbs]
  omega

/-- Integer-cast cardinality formula `((carryFinset m).card : ℤ) = |m| + 1`. -/
theorem natCast_card_carryFinset_int (m : ℤ) : ((carryFinset m).card : ℤ) = |m| + 1 := by
  rw [card_carryFinset, Nat.cast_add, Nat.cast_one, Int.natCast_natAbs]

private lemma int_mem_carryFinset_of_fract_eq {c m : ℤ} {u v w : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u < 1) (hv₀ : 0 ≤ v) (hv₁ : v < 1) (hw₀ : 0 ≤ w) (hw₁ : w < 1)
    (h : (c : ℝ) = u - v + w * (m : ℝ)) :
    c ∈ carryFinset m := by
  rw [carryFinset]
  split_ifs with hm
  · rw [Finset.mem_Icc]
    have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hloR : ((-1 : ℤ) : ℝ) < (c : ℝ) := by
      have hwm : 0 ≤ w * (m : ℝ) := mul_nonneg hw₀ hmR
      push_cast
      linarith
    have hhiR : (c : ℝ) < ((m + 1 : ℤ) : ℝ) := by
      have hwm : w * (m : ℝ) ≤ (m : ℝ) := mul_le_of_le_one_left hmR hw₁.le
      push_cast
      linarith
    have hlo : -1 < c := Int.cast_lt.mp hloR
    have hhi : c < m + 1 := Int.cast_lt.mp hhiR
    omega
  · rw [Finset.mem_Icc]
    have hm' : m ≤ 0 := le_of_not_ge hm
    have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm'
    have hloR : ((m - 1 : ℤ) : ℝ) < (c : ℝ) := by
      have hwm : (m : ℝ) ≤ w * (m : ℝ) := by
        simpa using mul_le_mul_of_nonpos_right hw₁.le hmR
      push_cast
      linarith
    have hhiR : (c : ℝ) < ((1 : ℤ) : ℝ) := by
      have hwm : w * (m : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw₀ hmR
      push_cast
      linarith
    have hlo : m - 1 < c := Int.cast_lt.mp hloR
    have hhi : c < 1 := Int.cast_lt.mp hhiR
    omega

/-- Whenever `balDigit β j = 1`, the carry symbol `balCarry y₀ α β A₁ B₁ C₁ D₁ i j` belongs to
`carryFinset (B₁ - D₁)` for any initial value `y₀ : ℝ`. -/
theorem balCarry_mem_carryFinset_of_balDigit_eq_one (y₀ α : ℝ) {β : ℝ} (A₁ B₁ C₁ D₁ i : ℤ)
    {j : ℤ} (hj : balDigit β j = 1) :
    balCarry y₀ α β A₁ B₁ C₁ D₁ i j ∈ carryFinset (B₁ - D₁) :=
  int_mem_carryFinset_of_fract_eq
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (cast_balCarry_of_balDigit_eq_one y₀ α A₁ B₁ C₁ D₁ i hj)

/-- Whenever `balDigit β j = 0`, the carry symbol `balCarry y₀ α β A₁ B₁ C₁ D₁ i j` belongs to
`carryFinset (A₁ - C₁)` for any initial value `y₀ : ℝ`. -/
theorem balCarry_mem_carryFinset_of_balDigit_eq_zero (y₀ α : ℝ) {β : ℝ} (A₁ B₁ C₁ D₁ i : ℤ)
    {j : ℤ} (hj : balDigit β j = 0) :
    balCarry y₀ α β A₁ B₁ C₁ D₁ i j ∈ carryFinset (A₁ - C₁) :=
  int_mem_carryFinset_of_fract_eq
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    (cast_balCarry_of_balDigit_eq_zero y₀ α A₁ B₁ C₁ D₁ i hj)

/-- Combined finite `Finset ℤ` enclosure `carryFinset (A₁ - C₁) ∪ carryFinset (B₁ - D₁)` containing
all carry values `balCarry y₀ α β A₁ B₁ C₁ D₁ i j` for any `y₀, α : ℝ` and `β ∈ [0, 1]`. -/
def balCarryFinset (A₁ B₁ C₁ D₁ : ℤ) : Finset ℤ :=
  carryFinset (A₁ - C₁) ∪ carryFinset (B₁ - D₁)

theorem balCarryFinset_def (A₁ B₁ C₁ D₁ : ℤ) :
    balCarryFinset A₁ B₁ C₁ D₁ = carryFinset (A₁ - C₁) ∪ carryFinset (B₁ - D₁) := rfl

@[grind =] theorem balCarryFinset_apply (A₁ B₁ C₁ D₁ : ℤ) :
    balCarryFinset A₁ B₁ C₁ D₁ = carryFinset (A₁ - C₁) ∪ carryFinset (B₁ - D₁) := rfl

/-- For `β ∈ [0, 1]` and any `y₀, α : ℝ`, every carry `balCarry y₀ α β A₁ B₁ C₁ D₁ i j` lies in
`balCarryFinset A₁ B₁ C₁ D₁`. -/
theorem balCarry_mem_balCarryFinset (y₀ α : ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (A₁ B₁ C₁ D₁ i j : ℤ) :
    balCarry y₀ α β A₁ B₁ C₁ D₁ i j ∈ balCarryFinset A₁ B₁ C₁ D₁ := by
  rw [balCarryFinset, Finset.mem_union]
  rcases balDigit_eq_zero_or_one hβ j with hj | hj
  · exact Or.inl (balCarry_mem_carryFinset_of_balDigit_eq_zero y₀ α A₁ B₁ C₁ D₁ i hj)
  · exact Or.inr (balCarry_mem_carryFinset_of_balDigit_eq_one y₀ α A₁ B₁ C₁ D₁ i hj)

/-- For `β ∈ [0, 1]` and any `y₀, α : ℝ`, the set of all carry values
`balCarry y₀ α β A₁ B₁ C₁ D₁ i j` as `(i, j)` ranges over `ℤ × ℤ` is finite. -/
theorem finite_range_balCarry (y₀ α : ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (A₁ B₁ C₁ D₁ : ℤ) :
    (Set.range (fun n : ℤ × ℤ ↦ balCarry y₀ α β A₁ B₁ C₁ D₁ n.1 n.2)).Finite := by
  refine (balCarryFinset A₁ B₁ C₁ D₁).finite_toSet.subset ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact balCarry_mem_balCarryFinset y₀ α hβ A₁ B₁ C₁ D₁ i j

end Papers.arxiv_2606_24693
