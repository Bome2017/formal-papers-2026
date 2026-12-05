module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dao Nguyen Van Anh, Steven Senger, Dung The
   Tran, Le Anh Vinh, "Parabolic distance in $\mathbb F_q^2$: a sharp exponent and new results",
   arXiv:2603.21292, https://arxiv.org/abs/2603.21292. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Defs
public import Papers.arxiv_2603_21292.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Positivity

/-!
# Prime-Field Sharpness Constructions for Planar Parabolic Distance

This module formalizes, under standard Lean axioms, the prime-field discrete box constructions
establishing the optimality of the `3 / 2` full-distance exponent and the sharpness of the
vertical-slice lower bound for the planar parabolic distance functional
`‖x - y‖_P = (x₂ - y₂) + (x₁ - y₁) ^ 2` over `ZMod p`.

A single exact cardinality theorem for integer boxes `{0, ..., M - 1} × {0, ..., N - 1}` in
`ZMod p × ZMod p` (`card_parabolicDistSet_primeBoxSet`) powers both asymptotic constructions:
- Setting `M = ⌊p ^ (1 / 2 - ε / 2)⌋₊` and `N = ⌊p ^ (1 - ε / 2)⌋₊` produces subsets of size
  `|E| ~ p ^ (3 / 2 - ε)` whose parabolic distance set has size `|Δ_P(E)| ~ 2 p ^ (1 - ε / 2)`,
  hence `|Δ_P(E)| = o(p)`.
- Setting `M = ⌊p ^ (1 / 2 - ε / 2)⌋₊` and `N = ⌊p ^ (1 - ε)⌋₊` produces subsets of maximum
  vertical slice `K_E ~ p ^ (1 - ε)` and size `|E| ~ p ^ (3 / 2 - 3 ε / 2) ~ p K_E ^ (1 / 2) / p^ε`
  whose parabolic distance set has size `|Δ_P(E)| ~ 3 p ^ (1 - ε) = o(p)`.

## Main declarations

- `Papers.arxiv_2603_21292.natIntervalZMod`,
  `Papers.arxiv_2603_21292.card_natIntervalZMod`,
  `Papers.arxiv_2603_21292.primeBoxSet`,
  `Papers.arxiv_2603_21292.card_primeBoxSet`,
  `Papers.arxiv_2603_21292.maxVerticalSlice_primeBoxSet`,
  `Papers.arxiv_2603_21292.parabolicDistSet_primeBoxSet_eq_image_Icc`,
  `Papers.arxiv_2603_21292.card_parabolicDistSet_primeBoxSet`,
  `Papers.arxiv_2603_21292.witness_primeBoxSet_zmod13`.
- `Papers.arxiv_2603_21292.primeThreeHalvesSet`,
  `Papers.arxiv_2603_21292.tendsto_card_primeThreeHalvesSet`,
  `Papers.arxiv_2603_21292.tendsto_card_parabolicDistSet_primeThreeHalvesSet_div_sub`,
  `Papers.arxiv_2603_21292.tendsto_card_parabolicDistSet_primeThreeHalvesSet_div`,
  `Papers.arxiv_2603_21292.exists_const_primeThreeHalvesSet`,
  `Papers.arxiv_2603_21292.exists_primeCounterexample`.
- `Papers.arxiv_2603_21292.not_exists_card_eq_rpow_three_halves_sub_quarter_zmod`,
  `Papers.arxiv_2603_21292.exists_odd_prime_gt_not_exists_card_eq_rpow`,
  `Papers.arxiv_2603_21292.not_forall_eps_eventually_odd_prime_exists_card_eq_rpow`.
- `Papers.arxiv_2603_21292.primeMainSharpnessSet`,
  `Papers.arxiv_2603_21292.tendsto_maxVerticalSlice_primeMainSharpnessSet`,
  `Papers.arxiv_2603_21292.tendsto_card_primeMainSharpnessSet`,
  `Papers.arxiv_2603_21292.tendsto_card_primeMainSharpnessSet_div_target`,
  `Papers.arxiv_2603_21292.tendsto_card_parabolicDistSet_primeMainSharpnessSet_div_sub`,
  `Papers.arxiv_2603_21292.tendsto_card_parabolicDistSet_primeMainSharpnessSet_div`,
  `Papers.arxiv_2603_21292.exists_const_primeMainSharpnessSet`,
  `Papers.arxiv_2603_21292.exists_primeMainSharpness`.

## Source correspondence

In `parabolicDistances.tex` (`arXiv:2603.21292`):
- `\label{sec:prime-counterexample}`:
  `natIntervalZMod`, `primeBoxSet`, `card_primeBoxSet`, `maxVerticalSlice_primeBoxSet`,
  `parabolicDistSet_primeBoxSet_eq_image_Icc`, and `card_parabolicDistSet_primeBoxSet`.
- `\label{thm2}` (item 1) and `\label{prop:prime-counterexample}`:
  `primeThreeHalvesSet`, `tendsto_card_primeThreeHalvesSet`,
  `tendsto_card_parabolicDistSet_primeThreeHalvesSet_div_sub`,
  `tendsto_card_parabolicDistSet_primeThreeHalvesSet_div`,
  `exists_const_primeThreeHalvesSet`, and `exists_primeCounterexample`.
- `\label{section6}` (first Proposition, sharpness of `\label{thm:main}` over prime fields):
  `primeMainSharpnessSet`, `tendsto_maxVerticalSlice_primeMainSharpnessSet`,
  `tendsto_card_primeMainSharpnessSet`, `tendsto_card_primeMainSharpnessSet_div_target`,
  `tendsto_card_parabolicDistSet_primeMainSharpnessSet_div_sub`,
  `tendsto_card_parabolicDistSet_primeMainSharpnessSet_div`,
  `exists_const_primeMainSharpnessSet`, and `exists_primeMainSharpness`.

## Formalization Notes

In item (1) of `\label{thm2}` (Section 1), the displayed relation `|E| = p ^ (3 / 2 - ε)` for
every `ε ∈ (0, 1)` is an informal summary of the asymptotic relation `|E| ~ p ^ (3 / 2 - ε)`
proved in `\label{prop:prime-counterexample}` (Section 4). Taken as a literal equality of real
numbers, `(E.card : ℝ) = (p : ℝ) ^ (3 / 2 - ε)` cannot hold at `ε = 1 / 4` for any prime `p`,
because `p ^ (5 / 4)` is irrational whereas `E.card` is a natural number; see
`not_exists_card_eq_rpow_three_halves_sub_quarter_zmod`,
`exists_odd_prime_gt_not_exists_card_eq_rpow`, and
`not_forall_eps_eventually_odd_prime_exists_card_eq_rpow`. The intended asymptotic statement is
formalized in `tendsto_card_primeThreeHalvesSet`, `exists_const_primeThreeHalvesSet`, and
`exists_primeCounterexample`.
-/

public section

namespace Papers.arxiv_2603_21292

/-! ### 1. Discrete boxes in `ZMod p × ZMod p` and exact parabolic distance cardinality -/

/-- The initial residue interval `{0, 1, ..., M - 1} ⊆ ZMod p` realized as the image of
`Finset.range M` under `Nat.cast`. -/
def natIntervalZMod (p M : ℕ) : Finset (ZMod p) :=
  (Finset.range M).image Nat.cast

theorem natIntervalZMod_def (p M : ℕ) :
    natIntervalZMod p M = (Finset.range M).image Nat.cast := by rfl

@[simp, grind =]
theorem mem_natIntervalZMod_iff {p M : ℕ} {x : ZMod p} :
    x ∈ natIntervalZMod p M ↔ ∃ k < M, (k : ZMod p) = x := by
  simp [natIntervalZMod_def]

@[simp]
theorem natIntervalZMod_zero (p : ℕ) : natIntervalZMod p 0 = ∅ := by
  simp [natIntervalZMod_def]

/-- When `1 ≤ M`, the initial residue interval `natIntervalZMod p M` is nonempty. -/
theorem natIntervalZMod_nonempty {p M : ℕ} (hM : 1 ≤ M) :
    (natIntervalZMod p M).Nonempty :=
  ⟨0, mem_natIntervalZMod_iff.mpr ⟨0, hM, Nat.cast_zero⟩⟩

/-- When `M ≤ p`, `natIntervalZMod p M` has exact cardinality `M`. -/
theorem card_natIntervalZMod {p M : ℕ} (hM : M ≤ p) :
    (natIntervalZMod p M).card = M := by
  rw [natIntervalZMod_def, Finset.card_image_of_injOn]
  · exact Finset.card_range M
  · intro a ha b hb hab
    have ha_lt : a < p := lt_of_lt_of_le (Finset.mem_range.mp ha) hM
    have hb_lt : b < p := lt_of_lt_of_le (Finset.mem_range.mp hb) hM
    calc a = ZMod.val (a : ZMod p) := (ZMod.val_natCast_of_lt ha_lt).symm
      _ = ZMod.val (b : ZMod p) := congrArg ZMod.val hab
      _ = b := ZMod.val_natCast_of_lt hb_lt

/-- The discrete planar box `{0, ..., M - 1} × {0, ..., N - 1} ⊆ ZMod p × ZMod p`. -/
def primeBoxSet (p M N : ℕ) : Finset (ZMod p × ZMod p) :=
  natIntervalZMod p M ×ˢ natIntervalZMod p N

theorem primeBoxSet_def (p M N : ℕ) :
    primeBoxSet p M N = natIntervalZMod p M ×ˢ natIntervalZMod p N := by rfl

@[simp, grind =]
theorem mem_primeBoxSet_iff {p M N : ℕ} {x : ZMod p × ZMod p} :
    x ∈ primeBoxSet p M N ↔ x.1 ∈ natIntervalZMod p M ∧ x.2 ∈ natIntervalZMod p N :=
  Finset.mem_product

/-- When `1 ≤ M` and `1 ≤ N`, the planar box `primeBoxSet p M N` is nonempty. -/
theorem primeBoxSet_nonempty {p M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (primeBoxSet p M N).Nonempty :=
  (natIntervalZMod_nonempty hM).product (natIntervalZMod_nonempty hN)

/-- When `M ≤ p` and `N ≤ p`, the planar box `primeBoxSet p M N` has exact cardinality `M * N`. -/
theorem card_primeBoxSet {p M N : ℕ} (hM : M ≤ p) (hN : N ≤ p) :
    (primeBoxSet p M N).card = M * N := by
  rw [primeBoxSet_def, Finset.card_product, card_natIntervalZMod hM, card_natIntervalZMod hN]

/-- When `1 ≤ M` and `N ≤ p` (with `p ≠ 0`), the maximum vertical slice of `primeBoxSet p M N` has
exact size `N`. -/
theorem maxVerticalSlice_primeBoxSet {p M N : ℕ} [NeZero p] (hM1 : 1 ≤ M) (hNp : N ≤ p) :
    maxVerticalSlice (primeBoxSet p M N) = N := by
  rw [primeBoxSet_def, maxVerticalSlice_product _ _ (natIntervalZMod_nonempty hM1),
    card_natIntervalZMod hNp]

/-- Every integer in `[-(N - 1), (M - 1) ^ 2 + (N - 1)]` decomposes as `d + k ^ 2` with
`0 ≤ k < M` and `-(N - 1) ≤ d ≤ N - 1` whenever `1 ≤ M ≤ N`, because consecutive translates
`[-(N - 1) + k ^ 2, (N - 1) + k ^ 2]` overlap. -/
private lemma exists_add_sq_of_mem_Icc {M N : ℕ} (hM1 : 1 ≤ M) :
    ∀ (_ : M ≤ N) {z : ℤ},
      -((N : ℤ) - 1) ≤ z → z ≤ ((M : ℤ) - 1) ^ 2 + ((N : ℤ) - 1) →
        ∃ k < M, -((N : ℤ) - 1) ≤ z - (k : ℤ) ^ 2 ∧ z - (k : ℤ) ^ 2 ≤ (N : ℤ) - 1 := by
  refine Nat.le_induction ?_ ?_ M hM1
  · intro _ z hlo hhi
    exact ⟨0, by omega, by simpa using hlo, by simpa using hhi⟩
  · intro m _ ih hmN z hlo hhi
    have hm_le_N : m ≤ N := Nat.le_of_succ_le hmN
    by_cases hz : z ≤ ((m : ℤ) - 1) ^ 2 + ((N : ℤ) - 1)
    · obtain ⟨k, hk, hk_lo, hk_hi⟩ := ih hm_le_N hlo hz
      exact ⟨k, Nat.lt_succ_of_lt hk, hk_lo, hk_hi⟩
    · refine ⟨m, Nat.lt_succ_self m, ?_, ?_⟩
      · have hm_lt_N : (m : ℤ) + 1 ≤ (N : ℤ) := by exact_mod_cast hmN
        nlinarith
      · push_cast at hhi
        nlinarith

/-- Every integer `d ∈ [-(N - 1), N - 1]` (with `1 ≤ N`) is a difference `(b : ℤ) - (b' : ℤ)` of
two natural numbers `b, b' < N`. -/
private lemma exists_nat_sub_eq_of_abs_le {N : ℕ} (hN1 : 1 ≤ N) {d : ℤ}
    (hlo : -((N : ℤ) - 1) ≤ d) (hhi : d ≤ (N : ℤ) - 1) :
    ∃ b < N, ∃ b' < N, (b : ℤ) - (b' : ℤ) = d := by
  by_cases hd : 0 ≤ d
  · refine ⟨d.toNat, by omega, 0, hN1, ?_⟩
    omega
  · refine ⟨0, hN1, (-d).toNat, by omega, ?_⟩
    omega

/-- Injectivity of `Int.cast : ℤ → ZMod p` on any closed integer interval `[lo, hi]` whose length
`hi + 1 - lo` is at most `p`. -/
private lemma injOn_intCast_Icc {p : ℕ} [NeZero p] {lo hi : ℤ}
    (hlen : hi - lo < (p : ℤ)) :
    Set.InjOn (Int.cast : ℤ → ZMod p) (Finset.Icc lo hi) := by
  intro x hx y hy hxy
  rcases Finset.mem_Icc.mp (Finset.mem_coe.mp hx) with ⟨hx_lo, hx_hi⟩
  rcases Finset.mem_Icc.mp (Finset.mem_coe.mp hy) with ⟨hy_lo, hy_hi⟩
  have hsub : ((x - y : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, hxy, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) p).mp hsub
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hq0 : q = 0 := by
    by_contra hq_ne
    rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
    · have hq_le : q ≤ -1 := by omega
      nlinarith
    · have hq_ge : 1 ≤ q := by omega
      nlinarith
  rw [hq0, mul_zero] at hq
  linarith

/-- When `1 ≤ M ≤ N`, the parabolic distance set of `primeBoxSet p M N` is the image in `ZMod p`
of the contiguous integer interval `[-(N - 1), (M - 1) ^ 2 + (N - 1)]`. -/
theorem parabolicDistSet_primeBoxSet_eq_image_Icc {p M N : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    parabolicDistSet (primeBoxSet p M N) =
      (Finset.Icc (-((N : ℤ) - 1)) (((M : ℤ) - 1) ^ 2 + ((N : ℤ) - 1))).image Int.cast := by
  have hN1 : 1 ≤ N := hM1.trans hMN
  ext t
  rw [primeBoxSet_def, mem_parabolicDistSet_product_iff, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, a', ha', b, hb, b', hb', rfl⟩
    rcases mem_natIntervalZMod_iff.mp ha with ⟨i, hi, rfl⟩
    rcases mem_natIntervalZMod_iff.mp ha' with ⟨i', hi', rfl⟩
    rcases mem_natIntervalZMod_iff.mp hb with ⟨j, hj, rfl⟩
    rcases mem_natIntervalZMod_iff.mp hb' with ⟨j', hj', rfl⟩
    refine ⟨((j : ℤ) - (j' : ℤ)) + ((i : ℤ) - (i' : ℤ)) ^ 2, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have hj_lo : -((N : ℤ) - 1) ≤ (j : ℤ) - (j' : ℤ) := by omega
      have hsq_nonneg : 0 ≤ ((i : ℤ) - (i' : ℤ)) ^ 2 := sq_nonneg _
      linarith
    · have hj_hi : (j : ℤ) - (j' : ℤ) ≤ (N : ℤ) - 1 := by omega
      have hi_lo : -((M : ℤ) - 1) ≤ (i : ℤ) - (i' : ℤ) := by omega
      have hi_hi : (i : ℤ) - (i' : ℤ) ≤ (M : ℤ) - 1 := by omega
      have hsq_hi : ((i : ℤ) - (i' : ℤ)) ^ 2 ≤ ((M : ℤ) - 1) ^ 2 := by nlinarith
      linarith
    · push_cast
      rfl
  · rintro ⟨z, hz, rfl⟩
    rcases Finset.mem_Icc.mp hz with ⟨hz_lo, hz_hi⟩
    obtain ⟨k, hk, hd_lo, hd_hi⟩ := exists_add_sq_of_mem_Icc hM1 hMN hz_lo hz_hi
    obtain ⟨j, hj, j', hj', hjj'⟩ := exists_nat_sub_eq_of_abs_le hN1 hd_lo hd_hi
    refine ⟨(k : ZMod p), mem_natIntervalZMod_iff.mpr ⟨k, hk, rfl⟩,
      0, mem_natIntervalZMod_iff.mpr ⟨0, hM1, Nat.cast_zero⟩,
      (j : ZMod p), mem_natIntervalZMod_iff.mpr ⟨j, hj, rfl⟩,
      (j' : ZMod p), mem_natIntervalZMod_iff.mpr ⟨j', hj', rfl⟩, ?_⟩
    have hz_eq : ((j : ℤ) - (j' : ℤ)) + (k : ℤ) ^ 2 = z := by linarith
    calc ((j : ZMod p) - (j' : ZMod p)) + ((k : ZMod p) - 0) ^ 2
        = ((((j : ℤ) - (j' : ℤ)) + (k : ℤ) ^ 2 : ℤ) : ZMod p) := by push_cast; ring
      _ = (z : ZMod p) := by rw [hz_eq]

/-- Exact parabolic distance cardinality formula for a discrete planar box in `ZMod p × ZMod p`:
whenever `1 ≤ M ≤ N` and `(M - 1) ^ 2 + 2 * N - 1 ≤ p` (so no modular wrap-around occurs),
`|Δ_P({0, ..., M - 1} × {0, ..., N - 1})| = (M - 1) ^ 2 + 2 * N - 1`. -/
theorem card_parabolicDistSet_primeBoxSet {p M N : ℕ} [NeZero p]
    (hM1 : 1 ≤ M) (hMN : M ≤ N) (hp : (M - 1) ^ 2 + 2 * N - 1 ≤ p) :
    (parabolicDistSet (primeBoxSet p M N)).card = (M - 1) ^ 2 + 2 * N - 1 := by
  let lo : ℤ := -((N : ℤ) - 1)
  let hi : ℤ := ((M : ℤ) - 1) ^ 2 + ((N : ℤ) - 1)
  have hlen_eq : hi + 1 - lo = (((M - 1) ^ 2 + 2 * N - 1 : ℕ) : ℤ) := by
    have hM_sub : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := Int.ofNat_sub hM1
    have h2N : (1 : ℕ) ≤ (M - 1) ^ 2 + 2 * N := by omega
    dsimp only [lo, hi]
    rw [Int.ofNat_sub h2N, Nat.cast_add, Nat.cast_pow, hM_sub]
    push_cast
    ring
  have hlen_lt : hi - lo < (p : ℤ) := by
    have hp_int : (((M - 1) ^ 2 + 2 * N - 1 : ℕ) : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    linarith
  rw [parabolicDistSet_primeBoxSet_eq_image_Icc hM1 hMN,
    Finset.card_image_of_injOn (injOn_intCast_Icc hlen_lt), Int.card_Icc, hlen_eq,
    Int.toNat_natCast]

/-- Concrete prime-field benchmark on `ZMod 13` with `M = 3` and `N = 4`: the `12`-element box
`primeBoxSet 13 3 4` satisfies `1 ≤ M ≤ N` and `(M - 1) ^ 2 + 2 * N - 1 = 11 ≤ 13`, has maximum
vertical slice `4`, and determines exactly `11` parabolic distances. -/
theorem witness_primeBoxSet_zmod13 :
    let E := primeBoxSet 13 3 4
    Nat.Prime 13 ∧
      E.card = 12 ∧
      maxVerticalSlice E = 4 ∧
      (parabolicDistSet E).card = 11 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · exact card_primeBoxSet (by decide) (by decide)
  · exact maxVerticalSlice_primeBoxSet (by decide) (by decide)
  · exact card_parabolicDistSet_primeBoxSet (by decide) (by decide) (by decide)

/-! ### 2. Shared asymptotic analysis for floor-power planar boxes -/

section AsymptoticHelpers

private lemma tendsto_rpow_natCast_atTop {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ γ) Filter.atTop Filter.atTop :=
  (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_natCast_neg {γ : ℝ} (hγ : γ < 0) :
    Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ γ) Filter.atTop (nhds 0) := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop
  refine h.congr (fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [neg_neg]

private lemma tendsto_inv_rpow_natCast {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun p : ℕ ↦ ((p : ℝ) ^ γ)⁻¹) Filter.atTop (nhds 0) :=
  (tendsto_rpow_natCast_atTop hγ).inv_tendsto_atTop.congr (fun _ ↦ rfl)

private lemma tendsto_floor_rpow_div {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun p : ℕ ↦ (⌊(p : ℝ) ^ γ⌋₊ : ℝ) / (p : ℝ) ^ γ) Filter.atTop (nhds 1) := by
  have hlow_lim :
      Filter.Tendsto (fun p : ℕ ↦ 1 - ((p : ℝ) ^ γ)⁻¹) Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_rpow_natCast hγ)
    rw [sub_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < (p : ℝ) ^ γ := Real.rpow_pos_of_pos hp_pos γ
    have hfl : (p : ℝ) ^ γ - 1 ≤ (⌊(p : ℝ) ^ γ⌋₊ : ℝ) :=
      (Nat.sub_one_lt_floor ((p : ℝ) ^ γ)).le
    calc 1 - ((p : ℝ) ^ γ)⁻¹
        = ((p : ℝ) ^ γ - 1) / (p : ℝ) ^ γ := by
            rw [sub_div, div_self hr_pos.ne', one_div]
      _ ≤ (⌊(p : ℝ) ^ γ⌋₊ : ℝ) / (p : ℝ) ^ γ :=
            div_le_div_of_nonneg_right hfl hr_pos.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < (p : ℝ) ^ γ := Real.rpow_pos_of_pos hp_pos γ
    exact (div_le_one hr_pos).mpr (Nat.floor_le hr_pos.le)

private lemma tendsto_floor_sub_one_rpow_div {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto
      (fun p : ℕ ↦ ((⌊(p : ℝ) ^ γ⌋₊ : ℝ) - 1) / (p : ℝ) ^ γ)
      Filter.atTop (nhds 1) := by
  have hsub :
      Filter.Tendsto
        (fun p : ℕ ↦ (⌊(p : ℝ) ^ γ⌋₊ : ℝ) / (p : ℝ) ^ γ - ((p : ℝ) ^ γ)⁻¹)
        Filter.atTop (nhds (1 - 0)) :=
    (tendsto_floor_rpow_div hγ).sub (tendsto_inv_rpow_natCast hγ)
  rw [sub_zero] at hsub
  refine hsub.congr (fun p ↦ ?_)
  rw [sub_div, one_div]

private lemma floor_rpow_le_self {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : γ ≤ 1) :
    ⌊(p : ℝ) ^ γ⌋₊ ≤ p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hr : (p : ℝ) ^ γ ≤ (p : ℝ) := by
    calc (p : ℝ) ^ γ ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 hγ
      _ = (p : ℝ) := Real.rpow_one (p : ℝ)
  exact Nat.floor_le_of_le hr

private lemma one_le_floor_rpow {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 ≤ γ) :
    1 ≤ ⌊(p : ℝ) ^ γ⌋₊ := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  exact Nat.le_floor (by exact_mod_cast Real.one_le_rpow hp1 hγ)

private lemma eventually_floor_box_valid {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (h2αβ : 2 * α ≤ β) (hβ1 : β < 1) :
    ∀ᶠ p : ℕ in Filter.atTop,
      1 ≤ p ∧
        1 ≤ ⌊(p : ℝ) ^ α⌋₊ ∧
        ⌊(p : ℝ) ^ α⌋₊ ≤ ⌊(p : ℝ) ^ β⌋₊ ∧
        (⌊(p : ℝ) ^ α⌋₊ - 1) ^ 2 + 2 * ⌊(p : ℝ) ^ β⌋₊ - 1 ≤ p := by
  have hlim0 :
      Filter.Tendsto (fun p : ℕ ↦ 3 * (p : ℝ) ^ (β - 1)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (3 : ℝ))).mul (tendsto_rpow_natCast_neg (by linarith))
  have hev_lt : ∀ᶠ p : ℕ in Filter.atTop, 3 * (p : ℝ) ^ (β - 1) < 1 :=
    hlim0.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [Filter.eventually_ge_atTop 1, hev_lt] with p hp1 hlt
  have hp_real_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hM1 : 1 ≤ ⌊(p : ℝ) ^ α⌋₊ := one_le_floor_rpow hp1 hα.le
  have hMN : ⌊(p : ℝ) ^ α⌋₊ ≤ ⌊(p : ℝ) ^ β⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hp_real_one hαβ)
  refine ⟨hp1, hM1, hMN, ?_⟩
  let M := ⌊(p : ℝ) ^ α⌋₊
  let N := ⌊(p : ℝ) ^ β⌋₊
  have hnat_le : (M - 1) ^ 2 + 2 * N - 1 ≤ M ^ 2 + 2 * N := by
    have hsub_le : M - 1 ≤ M := Nat.sub_le M 1
    have hsq_le : (M - 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hsub_le 2
    omega
  have hreal_le : ((M ^ 2 + 2 * N : ℕ) : ℝ) ≤ (p : ℝ) := by
    have hM_le : (M : ℝ) ≤ (p : ℝ) ^ α := Nat.floor_le (by positivity)
    have hN_le : (N : ℝ) ≤ (p : ℝ) ^ β := Nat.floor_le (by positivity)
    have hM_sq : (M : ℝ) ^ 2 ≤ (p : ℝ) ^ β := by
      calc (M : ℝ) ^ 2
          ≤ ((p : ℝ) ^ α) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
        _ = (p : ℝ) ^ (α * 2) := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ α) 2, ← Real.rpow_mul hp_pos.le]
            norm_num
        _ ≤ (p : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hp_real_one (by linarith)
    have h3β : 3 * (p : ℝ) ^ β < (p : ℝ) := by
      have hsplit : (p : ℝ) ^ (β - 1) * (p : ℝ) = (p : ℝ) ^ β := by
        calc (p : ℝ) ^ (β - 1) * (p : ℝ)
            = (p : ℝ) ^ (β - 1) * (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (p : ℝ) ^ (β - 1 + 1) := (Real.rpow_add hp_pos (β - 1) 1).symm
          _ = (p : ℝ) ^ β := by ring_nf
      calc 3 * (p : ℝ) ^ β
          = (3 * (p : ℝ) ^ (β - 1)) * (p : ℝ) := by rw [mul_assoc, hsplit]
        _ < 1 * (p : ℝ) := mul_lt_mul_of_pos_right hlt hp_pos
        _ = (p : ℝ) := one_mul _
    push_cast
    linarith
  exact hnat_le.trans (Nat.cast_le.mp hreal_le)

private lemma tendsto_card_floor_box {α β : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    Filter.Tendsto
      (fun p : ℕ ↦ ((primeBoxSet p ⌊(p : ℝ) ^ α⌋₊ ⌊(p : ℝ) ^ β⌋₊).card : ℝ) / (p : ℝ) ^ (α + β))
      Filter.atTop (nhds 1) := by
  have hprod :
      Filter.Tendsto
        (fun p : ℕ ↦
          ((⌊(p : ℝ) ^ α⌋₊ : ℝ) / (p : ℝ) ^ α) * ((⌊(p : ℝ) ^ β⌋₊ : ℝ) / (p : ℝ) ^ β))
        Filter.atTop (nhds 1) := by
    simpa only [mul_one] using (tendsto_floor_rpow_div hα).mul (tendsto_floor_rpow_div hβ)
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with p hp1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [card_primeBoxSet (floor_rpow_le_self hp1 hα1) (floor_rpow_le_self hp1 hβ1),
    Nat.cast_mul, Real.rpow_add hp_pos α β, mul_div_mul_comm]

private lemma tendsto_card_parabolicDistSet_floor_box_div_beta {α β c : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (h2αβ : 2 * α ≤ β) (hβ1 : β < 1)
    (hc : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (2 * α - β)) Filter.atTop (nhds c)) :
    Filter.Tendsto
      (fun p : ℕ ↦
        ((parabolicDistSet (primeBoxSet p ⌊(p : ℝ) ^ α⌋₊ ⌊(p : ℝ) ^ β⌋₊)).card : ℝ) /
          (p : ℝ) ^ β)
      Filter.atTop (nhds (c + 2)) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hterm1 :
      Filter.Tendsto
        (fun p : ℕ ↦
          (((⌊(p : ℝ) ^ α⌋₊ : ℝ) - 1) / (p : ℝ) ^ α) ^ 2 * (p : ℝ) ^ (2 * α - β))
        Filter.atTop (nhds c) := by
    simpa only [one_pow, one_mul] using ((tendsto_floor_sub_one_rpow_div hα).pow 2).mul hc
  have hterm2 :
      Filter.Tendsto
        (fun p : ℕ ↦ 2 * ((⌊(p : ℝ) ^ β⌋₊ : ℝ) / (p : ℝ) ^ β) - ((p : ℝ) ^ β)⁻¹)
        Filter.atTop (nhds 2) := by
    have h :=
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_floor_rpow_div hβ)).sub
        (tendsto_inv_rpow_natCast hβ)
    rw [mul_one, sub_zero] at h
    exact h
  refine (hterm1.add hterm2).congr' ?_
  filter_upwards [eventually_floor_box_valid hα hαβ h2αβ hβ1] with p ⟨hp1, hM1, hMN, hbox⟩
  have hp_ne : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  let M := ⌊(p : ℝ) ^ α⌋₊
  let N := ⌊(p : ℝ) ^ β⌋₊
  have hcard :
      ((parabolicDistSet (primeBoxSet p M N)).card : ℝ) =
        ((M : ℝ) - 1) ^ 2 + 2 * (N : ℝ) - 1 := by
    rw [card_parabolicDistSet_primeBoxSet hM1 hMN hbox]
    have h2N : 1 ≤ (M - 1) ^ 2 + 2 * N := by omega
    rw [Nat.cast_sub h2N, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hM1]
    push_cast
    ring
  have hquot1 :
      (((M : ℝ) - 1) / (p : ℝ) ^ α) ^ 2 * (p : ℝ) ^ (2 * α - β) =
        ((M : ℝ) - 1) ^ 2 / (p : ℝ) ^ β := by
    have hsplit : (p : ℝ) ^ (2 * α - β) / ((p : ℝ) ^ α) ^ 2 = ((p : ℝ) ^ β)⁻¹ := by
      have hsq : ((p : ℝ) ^ α) ^ 2 = (p : ℝ) ^ (2 * α) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ α) 2, ← Real.rpow_mul hp_pos.le]
        ring_nf
      rw [hsq, ← Real.rpow_sub hp_pos, ← Real.rpow_neg hp_pos.le]
      ring_nf
    calc (((M : ℝ) - 1) / (p : ℝ) ^ α) ^ 2 * (p : ℝ) ^ (2 * α - β)
        = ((M : ℝ) - 1) ^ 2 * ((p : ℝ) ^ (2 * α - β) / ((p : ℝ) ^ α) ^ 2) := by ring
      _ = ((M : ℝ) - 1) ^ 2 * ((p : ℝ) ^ β)⁻¹ := by rw [hsplit]
      _ = ((M : ℝ) - 1) ^ 2 / (p : ℝ) ^ β := (div_eq_mul_inv _ _).symm
  dsimp only [M, N] at hcard hquot1 ⊢
  rw [hcard, hquot1, inv_eq_one_div]
  ring

private lemma tendsto_div_natCast_zero_of_tendsto_div_rpow
    {f : ℕ → ℝ} {β L : ℝ} (hβ1 : β < 1)
    (hf : Filter.Tendsto (fun p : ℕ ↦ f p / (p : ℝ) ^ β) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun p : ℕ ↦ f p / (p : ℝ)) Filter.atTop (nhds 0) := by
  have hmul :
      Filter.Tendsto
        (fun p : ℕ ↦ (f p / (p : ℝ) ^ β) * (p : ℝ) ^ (β - 1))
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hf.mul (tendsto_rpow_natCast_neg (by linarith))
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with p hp1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrβ : (p : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hp_pos β).ne'
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  rw [Real.rpow_sub hp_pos β 1, Real.rpow_one]
  field_simp

private lemma tendsto_pnat_coe_atTop :
    Filter.Tendsto ((↑) : ℕ+ → ℕ) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨⟨max b 1, by omega⟩, fun p hp ↦ ?_⟩
  exact (le_max_left b 1).trans hp

end AsymptoticHelpers

/-! ### 3. Prime-field sharpness of the `3 / 2` exponent and literal-equality counterexample -/

/-- The discrete planar box `E_{p, ε} = {0, ..., M - 1} × {0, ..., N - 1} ⊆ ZMod p × ZMod p` with
`M = ⌊p ^ (1 / 2 - ε / 2)⌋₊` and `N = ⌊p ^ (1 - ε / 2)⌋₊`, witnessing the sharpness of the
`3 / 2` exponent over prime fields. -/
noncomputable def primeThreeHalvesSet (p : ℕ) (ε : ℝ) : Finset (ZMod p × ZMod p) :=
  primeBoxSet p ⌊(p : ℝ) ^ ((1 : ℝ) / 2 - ε / 2)⌋₊ ⌊(p : ℝ) ^ (1 - ε / 2)⌋₊

theorem primeThreeHalvesSet_def (p : ℕ) (ε : ℝ) :
    primeThreeHalvesSet p ε =
      primeBoxSet p ⌊(p : ℝ) ^ ((1 : ℝ) / 2 - ε / 2)⌋₊ ⌊(p : ℝ) ^ (1 - ε / 2)⌋₊ := by rfl

/-- For every `ε ∈ (0, 1)`, `|primeThreeHalvesSet p ε| / p ^ (3 / 2 - ε) → 1` as `p → ∞`. -/
theorem tendsto_card_primeThreeHalvesSet {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Filter.Tendsto
      (fun p : ℕ ↦ ((primeThreeHalvesSet p ε).card : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2 - ε))
      Filter.atTop (nhds 1) := by
  have hexp : ((1 : ℝ) / 2 - ε / 2) + (1 - ε / 2) = (3 : ℝ) / 2 - ε := by ring
  rw [← hexp]
  exact tendsto_card_floor_box (by linarith) (by linarith) (by linarith) (by linarith)

/-- For every `ε ∈ (0, 1)`, `|Δ_P(primeThreeHalvesSet p ε)| / p ^ (1 - ε / 2) → 2` as `p → ∞`. -/
theorem tendsto_card_parabolicDistSet_primeThreeHalvesSet_div_sub
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Filter.Tendsto
      (fun p : ℕ ↦ ((parabolicDistSet (primeThreeHalvesSet p ε)).card : ℝ) / (p : ℝ) ^ (1 - ε / 2))
      Filter.atTop (nhds 2) := by
  simpa only [primeThreeHalvesSet_def, zero_add] using
    tendsto_card_parabolicDistSet_floor_box_div_beta
      (α := (1 : ℝ) / 2 - ε / 2) (β := 1 - ε / 2) (c := 0)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (tendsto_rpow_natCast_neg (by linarith))

/-- For every `ε ∈ (0, 1)`, `|Δ_P(primeThreeHalvesSet p ε)| / p → 0` as `p → ∞`, i.e.,
`|Δ_P(primeThreeHalvesSet p ε)| = o(p)`. -/
theorem tendsto_card_parabolicDistSet_primeThreeHalvesSet_div
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Filter.Tendsto
      (fun p : ℕ ↦ ((parabolicDistSet (primeThreeHalvesSet p ε)).card : ℝ) / (p : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_div_natCast_zero_of_tendsto_div_rpow (by linarith)
    (tendsto_card_parabolicDistSet_primeThreeHalvesSet_div_sub hε₀ hε₁)

/-- Quantitative asymptotic bounds for `primeThreeHalvesSet p ε`: for every `ε ∈ (0, 1)`, there
exist positive constants `C₁, C₂ > 0` (independent of `p` and `δ`) such that for every `δ > 0` and
all sufficiently large odd primes `p`, `C₂ p ^ (3 / 2 - ε) ≤ |primeThreeHalvesSet p ε| ≤
C₁ p ^ (3 / 2 - ε)` and `|Δ_P(primeThreeHalvesSet p ε)| ≤ δ p`. -/
theorem exists_const_primeThreeHalvesSet {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ →
      ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p → p ≠ 2 →
        C₂ * (p : ℝ) ^ ((3 : ℝ) / 2 - ε) ≤ ((primeThreeHalvesSet p ε).card : ℝ) ∧
          ((primeThreeHalvesSet p ε).card : ℝ) ≤ C₁ * (p : ℝ) ^ ((3 : ℝ) / 2 - ε) ∧
          ((parabolicDistSet (primeThreeHalvesSet p ε)).card : ℝ) ≤ δ * (p : ℝ) := by
  refine ⟨1, zero_lt_one, (1 : ℝ) / 2, by norm_num, fun {δ} hδ ↦ ?_⟩
  have hev :=
    ((tendsto_card_primeThreeHalvesSet hε₀ hε₁).eventually
        (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).and
      ((tendsto_card_parabolicDistSet_primeThreeHalvesSet_div hε₀ hε₁).eventually (gt_mem_nhds hδ))
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨P₀, fun p inst hp hp2 ↦ ?_⟩
  have hp_gt_two : 2 < p := lt_of_le_of_ne inst.out.two_le hp2.symm
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (p : ℝ) ^ ((3 : ℝ) / 2 - ε) := Real.rpow_pos_of_pos hp_pos _
  rcases hP₀ p hp with ⟨hcard_low, hdist_up⟩
  refine ⟨(lt_div_iff₀ hr_pos).mp hcard_low |>.le, ?_, (div_lt_iff₀ hp_pos).mp hdist_up |>.le⟩
  rw [one_mul, primeThreeHalvesSet_def,
    card_primeBoxSet (floor_rpow_le_self hp1 (by linarith)) (floor_rpow_le_self hp1 (by linarith)),
    Nat.cast_mul]
  calc (⌊(p : ℝ) ^ ((1 : ℝ) / 2 - ε / 2)⌋₊ : ℝ) * (⌊(p : ℝ) ^ (1 - ε / 2)⌋₊ : ℝ)
      ≤ (p : ℝ) ^ ((1 : ℝ) / 2 - ε / 2) * (p : ℝ) ^ (1 - ε / 2) :=
        mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
          (Nat.cast_nonneg _) (by positivity)
    _ = (p : ℝ) ^ (((1 : ℝ) / 2 - ε / 2) + (1 - ε / 2)) :=
        (Real.rpow_add hp_pos _ _).symm
    _ = (p : ℝ) ^ ((3 : ℝ) / 2 - ε) := by ring_nf

/-- Sharpness of the `3 / 2` exponent over prime fields: for every `ε ∈ (0, 1)`, there exist
constants `C₁, C₂ > 0` such that for every `δ > 0` and all sufficiently large odd primes `p`,
there exists a subset `E ⊆ ZMod p × ZMod p` satisfying `C₂ p ^ (3 / 2 - ε) ≤ |E| ≤
C₁ p ^ (3 / 2 - ε)` and `|Δ_P(E)| ≤ δ p`. -/
theorem exists_primeCounterexample {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ →
      ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p → p ≠ 2 →
        ∃ E : Finset (ZMod p × ZMod p),
          C₂ * (p : ℝ) ^ ((3 : ℝ) / 2 - ε) ≤ (E.card : ℝ) ∧
            (E.card : ℝ) ≤ C₁ * (p : ℝ) ^ ((3 : ℝ) / 2 - ε) ∧
            ((parabolicDistSet E).card : ℝ) ≤ δ * (p : ℝ) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain⟩ := exists_const_primeThreeHalvesSet hε₀ hε₁
  exact ⟨C₁, hC₁, C₂, hC₂, fun {δ} hδ ↦
    let ⟨P₀, hP₀⟩ := hmain hδ
    ⟨P₀, fun p inst hp hp2 ↦ ⟨primeThreeHalvesSet p ε, @hP₀ p inst hp hp2⟩⟩⟩

/-- Over any prime field `ZMod p`, no subset `E ⊆ ZMod p × ZMod p` can satisfy the literal real
equality `|E| = p ^ (3 / 2 - 1 / 4)`, because `|E| ^ 4 = p ^ 5` has incompatible `p`-adic
multiplicity `4 * multiplicity p |E| = 5`. -/
theorem not_exists_card_eq_rpow_three_halves_sub_quarter_zmod (p : ℕ) [Fact p.Prime] :
    ¬ ∃ E : Finset (ZMod p × ZMod p),
      (E.card : ℝ) = (p : ℝ) ^ ((3 : ℝ) / 2 - (1 : ℝ) / 4) := by
  rintro ⟨E, hE⟩
  have hpow4 : ((E.card ^ 4 : ℕ) : ℝ) = ((p ^ 5 : ℕ) : ℝ) := by
    calc ((E.card ^ 4 : ℕ) : ℝ)
        = (E.card : ℝ) ^ (4 : ℕ) := by push_cast; rfl
      _ = ((p : ℝ) ^ ((3 : ℝ) / 2 - (1 : ℝ) / 4)) ^ (4 : ℕ) := by rw [hE]
      _ = (p : ℝ) ^ (((3 : ℝ) / 2 - (1 : ℝ) / 4) * (4 : ℕ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
      _ = (p : ℝ) ^ (5 : ℝ) := by norm_num
      _ = (p : ℝ) ^ (5 : ℕ) := by norm_num
      _ = ((p ^ 5 : ℕ) : ℝ) := by push_cast; rfl
  have hnat : E.card ^ 4 = p ^ 5 := Nat.cast_inj.mp hpow4
  have hmult := congrArg (multiplicity p) hnat
  rw [Nat.multiplicity_pow, Nat.multiplicity_prime_pow] at hmult
  omega

/-- Arbitrarily large odd primes `p ≥ N₀` exist, and for every such prime no subset
`E ⊆ ZMod p × ZMod p` satisfies the literal equality `(E.card : ℝ) = p ^ (3 / 2 - 1 / 4)`. -/
theorem exists_odd_prime_gt_not_exists_card_eq_rpow (N₀ : ℕ) :
    ∃ p : ℕ, N₀ ≤ p ∧ p.Prime ∧ p ≠ 2 ∧
      ¬ ∃ E : Finset (ZMod p × ZMod p),
        (E.card : ℝ) = (p : ℝ) ^ ((3 : ℝ) / 2 - (1 : ℝ) / 4) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N₀ 3)
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  exact ⟨p, (le_max_left N₀ 3).trans hp_ge, hp_prime, by omega,
    @not_exists_card_eq_rpow_three_halves_sub_quarter_zmod p hp_fact⟩

/-- Closed refutation of the literal-equality reading `|E| = p ^ (3 / 2 - ε)` for all
`ε ∈ (0, 1)` and sufficiently large odd primes `p`. -/
theorem not_forall_eps_eventually_odd_prime_exists_card_eq_rpow :
    ¬ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p → p ≠ 2 →
        ∃ E : Finset (ZMod p × ZMod p), (E.card : ℝ) = (p : ℝ) ^ ((3 : ℝ) / 2 - ε) := by
  intro hall
  obtain ⟨P₀, hP₀⟩ := hall ((1 : ℝ) / 4) (by norm_num) (by norm_num)
  obtain ⟨p, hp_ge, hp_prime, hp2, hno⟩ := exists_odd_prime_gt_not_exists_card_eq_rpow P₀
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  exact hno (@hP₀ p hp_fact hp_ge hp2)

/-! ### 4. Prime-field sharpness of the vertical-slice parabolic distance bound -/

/-- The discrete planar box `E'_{p, ε} = {0, ..., M - 1} × {0, ..., N - 1} ⊆ ZMod p × ZMod p` with
`M = ⌊p ^ (1 / 2 - ε / 2)⌋₊` and `N = ⌊p ^ (1 - ε)⌋₊`, witnessing the sharpness of the
vertical-slice lower bound over prime fields. -/
noncomputable def primeMainSharpnessSet (p : ℕ) (ε : ℝ) : Finset (ZMod p × ZMod p) :=
  primeBoxSet p ⌊(p : ℝ) ^ ((1 : ℝ) / 2 - ε / 2)⌋₊ ⌊(p : ℝ) ^ (1 - ε)⌋₊

theorem primeMainSharpnessSet_def (p : ℕ) (ε : ℝ) :
    primeMainSharpnessSet p ε =
      primeBoxSet p ⌊(p : ℝ) ^ ((1 : ℝ) / 2 - ε / 2)⌋₊ ⌊(p : ℝ) ^ (1 - ε)⌋₊ := by rfl

/-- For every `ε ∈ (0, 1)`, the maximum vertical slice of `primeMainSharpnessSet p ε` satisfies
`K_E / p ^ (1 - ε) → 1` as `p → ∞` in `ℕ+` (`ZMod p` is finite for every `p : ℕ+`). -/
theorem tendsto_maxVerticalSlice_primeMainSharpnessSet {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Filter.Tendsto
      (fun p : ℕ+ ↦
        (maxVerticalSlice (primeMainSharpnessSet p ε) : ℝ) / (p : ℝ) ^ (1 - ε))
      Filter.atTop (nhds 1) := by
  have hfl :=
    (tendsto_floor_rpow_div (by linarith : 0 < 1 - ε)).comp tendsto_pnat_coe_atTop
  refine hfl.congr (fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [primeMainSharpnessSet_def,
    maxVerticalSlice_primeBoxSet
      (one_le_floor_rpow p.pos (by linarith))
      (floor_rpow_le_self p.pos (by linarith))]

/-- For every `ε ∈ (0, 1)`, `|primeMainSharpnessSet p ε| / p ^ (3 / 2 - 3 ε / 2) → 1` as `p → ∞`. -/
theorem tendsto_card_primeMainSharpnessSet {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Filter.Tendsto
      (fun p : ℕ ↦
        ((primeMainSharpnessSet p ε).card : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2 - 3 * ε / 2))
      Filter.atTop (nhds 1) := by
  have hexp : ((1 : ℝ) / 2 - ε / 2) + (1 - ε) = (3 : ℝ) / 2 - 3 * ε / 2 := by ring
  rw [← hexp]
  exact tendsto_card_floor_box (by linarith) (by linarith) (by linarith) (by linarith)

/-- For every `ε ∈ (0, 1)`, `|primeMainSharpnessSet p ε| / (p K_E ^ (1 / 2) / p ^ ε) → 1` as
`p → ∞` in `ℕ+`. -/
theorem tendsto_card_primeMainSharpnessSet_div_target {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Filter.Tendsto
      (fun p : ℕ+ ↦
        ((primeMainSharpnessSet p ε).card : ℝ) /
          ((p : ℝ) * (maxVerticalSlice (primeMainSharpnessSet p ε) : ℝ) ^ ((1 : ℝ) / 2) /
            (p : ℝ) ^ ε))
      Filter.atTop (nhds 1) := by
  have hnum := (tendsto_card_primeMainSharpnessSet hε₀ hε₁).comp tendsto_pnat_coe_atTop
  have hden_sqrt :=
    (tendsto_maxVerticalSlice_primeMainSharpnessSet hε₀ hε₁).rpow_const
      (p := (1 : ℝ) / 2) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hden_sqrt
  have hquot := hnum.div hden_sqrt one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr (fun p ↦ ?_)
  let x : ℝ := (p : ℕ)
  let K : ℝ := maxVerticalSlice (primeMainSharpnessSet p ε)
  have hx : 0 < x := Nat.cast_pos.mpr p.pos
  have hK_nat : 1 ≤ maxVerticalSlice (primeMainSharpnessSet p ε) := by
    rw [primeMainSharpnessSet_def,
      maxVerticalSlice_primeBoxSet
        (one_le_floor_rpow p.pos (by linarith))
        (floor_rpow_le_self p.pos (by linarith))]
    exact one_le_floor_rpow p.pos (by linarith)
  have hK_pos : 0 < K := Nat.cast_pos.mpr hK_nat
  have hA_eq : x ^ (1 - ε) = x / x ^ ε := by rw [Real.rpow_sub hx 1 ε, Real.rpow_one]
  have hB_pos : 0 < x ^ ((1 : ℝ) / 2 - ε / 2) := Real.rpow_pos_of_pos hx _
  have hAB : x ^ ((3 : ℝ) / 2 - 3 * ε / 2) = x ^ (1 - ε) * x ^ ((1 : ℝ) / 2 - ε / 2) := by
    rw [← Real.rpow_add hx]; ring_nf
  have hsqrt_div :
      (K / x ^ (1 - ε)) ^ ((1 : ℝ) / 2) = K ^ ((1 : ℝ) / 2) / x ^ ((1 : ℝ) / 2 - ε / 2) := by
    rw [Real.div_rpow hK_pos.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]; ring_nf
  change (((primeMainSharpnessSet p ε).card : ℝ) / x ^ ((3 : ℝ) / 2 - 3 * ε / 2)) /
      ((K / x ^ (1 - ε)) ^ ((1 : ℝ) / 2)) =
    ((primeMainSharpnessSet p ε).card : ℝ) / (x * K ^ ((1 : ℝ) / 2) / x ^ ε)
  rw [hAB, hsqrt_div, hA_eq]
  have hB_ne : x ^ ((1 : ℝ) / 2 - ε / 2) ≠ 0 := hB_pos.ne'
  have hxε_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx ε).ne'
  have hK_rpow_ne : K ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
  field_simp

/-- For every `ε ∈ (0, 1)`, `|Δ_P(primeMainSharpnessSet p ε)| / p ^ (1 - ε) → 3` as `p → ∞`. -/
theorem tendsto_card_parabolicDistSet_primeMainSharpnessSet_div_sub
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Filter.Tendsto
      (fun p : ℕ ↦ ((parabolicDistSet (primeMainSharpnessSet p ε)).card : ℝ) / (p : ℝ) ^ (1 - ε))
      Filter.atTop (nhds 3) := by
  have hc :
      Filter.Tendsto
        (fun p : ℕ ↦ (p : ℝ) ^ (2 * ((1 : ℝ) / 2 - ε / 2) - (1 - ε)))
        Filter.atTop (nhds 1) := by
    have hexp : 2 * ((1 : ℝ) / 2 - ε / 2) - (1 - ε) = 0 := by ring
    simp_rw [hexp, Real.rpow_zero]
    exact tendsto_const_nhds
  have hlim :=
    tendsto_card_parabolicDistSet_floor_box_div_beta
      (α := (1 : ℝ) / 2 - ε / 2) (β := 1 - ε) (c := 1)
      (by linarith) (by linarith) (by linarith) (by linarith) hc
  norm_num at hlim
  exact hlim

/-- For every `ε ∈ (0, 1)`, `|Δ_P(primeMainSharpnessSet p ε)| / p → 0` as `p → ∞`, i.e.,
`|Δ_P(primeMainSharpnessSet p ε)| = o(p)`. -/
theorem tendsto_card_parabolicDistSet_primeMainSharpnessSet_div
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Filter.Tendsto
      (fun p : ℕ ↦ ((parabolicDistSet (primeMainSharpnessSet p ε)).card : ℝ) / (p : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_div_natCast_zero_of_tendsto_div_rpow (by linarith)
    (tendsto_card_parabolicDistSet_primeMainSharpnessSet_div_sub hε₀ hε₁)

/-- Explicit quantitative sharpness bounds for `primeMainSharpnessSet p ε`: for every `ε ∈ (0, 1)`,
there exist positive constants `C₁, C₂ > 0` (independent of `p` and `δ`) such that for every
`δ > 0` and all sufficiently large odd primes `p`, `E = primeMainSharpnessSet p ε` simultaneously
satisfies `K_E ~ p ^ (1 - ε)`, `|E| ~ p ^ (3 / 2 - 3 ε / 2)`,
`|E| ~ p K_E ^ (1 / 2) / p ^ ε`, `|Δ_P(E)| ~ p ^ (1 - ε)`, and `|Δ_P(E)| ≤ δ p`. -/
theorem exists_const_primeMainSharpnessSet {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ →
      ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p → p ≠ 2 →
        let E := primeMainSharpnessSet p ε
        (C₂ * (p : ℝ) ^ (1 - ε) ≤ (maxVerticalSlice E : ℝ) ∧
          (maxVerticalSlice E : ℝ) ≤ C₁ * (p : ℝ) ^ (1 - ε)) ∧
        (C₂ * (p : ℝ) ^ ((3 : ℝ) / 2 - 3 * ε / 2) ≤ (E.card : ℝ) ∧
          (E.card : ℝ) ≤ C₁ * (p : ℝ) ^ ((3 : ℝ) / 2 - 3 * ε / 2)) ∧
        (C₂ * ((p : ℝ) * (maxVerticalSlice E : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ε) ≤ (E.card : ℝ) ∧
          (E.card : ℝ) ≤ C₁ * ((p : ℝ) * (maxVerticalSlice E : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ε)) ∧
        (C₂ * (p : ℝ) ^ (1 - ε) ≤ ((parabolicDistSet E).card : ℝ) ∧
          ((parabolicDistSet E).card : ℝ) ≤ C₁ * (p : ℝ) ^ (1 - ε)) ∧
        ((parabolicDistSet E).card : ℝ) ≤ δ * (p : ℝ) := by
  refine ⟨4, by norm_num, (1 : ℝ) / 2, by norm_num, fun {δ} hδ ↦ ?_⟩
  have h1_nhds : Set.Ioo ((1 : ℝ) / 2) 4 ∈ nhds (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have h3_nhds : Set.Ioo ((1 : ℝ) / 2) 4 ∈ nhds (3 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hevP₁ :=
    ((tendsto_maxVerticalSlice_primeMainSharpnessSet hε₀ hε₁).eventually h1_nhds).and
      ((tendsto_card_primeMainSharpnessSet_div_target hε₀ hε₁).eventually h1_nhds)
  have hevP₂ :=
    ((tendsto_card_primeMainSharpnessSet hε₀ hε₁).eventually h1_nhds).and
      (((tendsto_card_parabolicDistSet_primeMainSharpnessSet_div_sub hε₀ hε₁).eventually
          h3_nhds).and
        ((tendsto_card_parabolicDistSet_primeMainSharpnessSet_div hε₀ hε₁).eventually
          (gt_mem_nhds hδ)))
  obtain ⟨P₁, hP₁⟩ := Filter.eventually_atTop.mp hevP₁
  obtain ⟨P₂, hP₂⟩ := Filter.eventually_atTop.mp hevP₂
  refine ⟨max (P₁ : ℕ) P₂, fun p inst hp hp2 ↦ ?_⟩
  have hp_gt_two : 2 < p := lt_of_le_of_ne inst.out.two_le hp2.symm
  have hp_pos_nat : 0 < p := by omega
  let p_pnat : ℕ+ := ⟨p, hp_pos_nat⟩
  have hpP₁ : P₁ ≤ p_pnat := (le_max_left (P₁ : ℕ) P₂).trans hp
  have hpP₂ : P₂ ≤ p := (le_max_right (P₁ : ℕ) P₂).trans hp
  rcases hP₁ p_pnat hpP₁ with ⟨⟨hK_lo, hK_hi⟩, ⟨ht_lo, ht_hi⟩⟩
  rcases hP₂ p hpP₂ with ⟨⟨hc_lo, hc_hi⟩, ⟨hd_lo, hd_hi⟩, hdo⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos_nat
  have hr1 : (0 : ℝ) < (p : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hp_pos _
  have hr2 : (0 : ℝ) < (p : ℝ) ^ ((3 : ℝ) / 2 - 3 * ε / 2) := Real.rpow_pos_of_pos hp_pos _
  have hK_pos : (0 : ℝ) < (maxVerticalSlice (primeMainSharpnessSet p ε) : ℝ) :=
    lt_trans (by positivity) ((lt_div_iff₀ hr1).mp hK_lo)
  have htarget_pos :
      (0 : ℝ) <
        (p : ℝ) * (maxVerticalSlice (primeMainSharpnessSet p ε) : ℝ) ^ ((1 : ℝ) / 2) /
          (p : ℝ) ^ ε :=
    div_pos (mul_pos hp_pos (Real.rpow_pos_of_pos hK_pos _)) (Real.rpow_pos_of_pos hp_pos _)
  exact ⟨⟨(lt_div_iff₀ hr1).mp hK_lo |>.le, (div_lt_iff₀ hr1).mp hK_hi |>.le⟩,
    ⟨(lt_div_iff₀ hr2).mp hc_lo |>.le, (div_lt_iff₀ hr2).mp hc_hi |>.le⟩,
    ⟨(lt_div_iff₀ htarget_pos).mp ht_lo |>.le, (div_lt_iff₀ htarget_pos).mp ht_hi |>.le⟩,
    ⟨(lt_div_iff₀ hr1).mp hd_lo |>.le, (div_lt_iff₀ hr1).mp hd_hi |>.le⟩,
    (div_lt_iff₀ hp_pos).mp hdo |>.le⟩

/-- Sharpness of the vertical-slice parabolic distance bound over prime fields: for every
`ε ∈ (0, 1)`, there exist positive constants `C₁, C₂ > 0` (independent of `p` and `δ`) such that
for every `δ > 0` and all sufficiently large odd primes `p`, there exists a subset
`E ⊆ ZMod p × ZMod p` simultaneously satisfying `K_E ~ p ^ (1 - ε)`,
`|E| ~ p ^ (3 / 2 - 3 ε / 2)`, `|E| ~ p K_E ^ (1 / 2) / p ^ ε`, `|Δ_P(E)| ~ p ^ (1 - ε)`, and
`|Δ_P(E)| ≤ δ p`. -/
theorem exists_primeMainSharpness {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ →
      ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p → p ≠ 2 →
        ∃ E : Finset (ZMod p × ZMod p),
          (C₂ * (p : ℝ) ^ (1 - ε) ≤ (maxVerticalSlice E : ℝ) ∧
            (maxVerticalSlice E : ℝ) ≤ C₁ * (p : ℝ) ^ (1 - ε)) ∧
          (C₂ * (p : ℝ) ^ ((3 : ℝ) / 2 - 3 * ε / 2) ≤ (E.card : ℝ) ∧
            (E.card : ℝ) ≤ C₁ * (p : ℝ) ^ ((3 : ℝ) / 2 - 3 * ε / 2)) ∧
          (C₂ * ((p : ℝ) * (maxVerticalSlice E : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ε) ≤ (E.card : ℝ) ∧
            (E.card : ℝ) ≤
              C₁ * ((p : ℝ) * (maxVerticalSlice E : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ε)) ∧
          (C₂ * (p : ℝ) ^ (1 - ε) ≤ ((parabolicDistSet E).card : ℝ) ∧
            ((parabolicDistSet E).card : ℝ) ≤ C₁ * (p : ℝ) ^ (1 - ε)) ∧
          ((parabolicDistSet E).card : ℝ) ≤ δ * (p : ℝ) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain⟩ := exists_const_primeMainSharpnessSet hε₀ hε₁
  exact ⟨C₁, hC₁, C₂, hC₂, fun {δ} hδ ↦
    let ⟨P₀, hP₀⟩ := hmain hδ
    ⟨P₀, fun p inst hp hp2 ↦ ⟨primeMainSharpnessSet p ε, @hP₀ p inst hp hp2⟩⟩⟩

end Papers.arxiv_2603_21292
