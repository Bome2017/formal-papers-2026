module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "An Improved Lower Bound for
   the de Bruijn–Erdős Consecutive Gap Problem", arXiv:2605.30959 (v1),
   https://arxiv.org/abs/2605.30959v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2605_30959.EpochCounting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Improved Lower Bound for the Consecutive Gap Ratio

This module formalizes the main theorem (Theorem 1.1), the strict comparison
with the de Bruijn–Erdős bound `1 + 1 / r`, the `r = 2` specialization `5 / 3`, the Section 5
epoch-iteration contradiction proof, Conjecture 6.1, and concrete
intended-domain sequence witnesses from Samuel Korsky, *An Improved Lower Bound for the de
Bruijn–Erdős Consecutive Gap Problem* (`arXiv:2605.30959v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_30959.frequently_lt_blockRatio`: for `2 ≤ r`, any injective sequence
  `x : ℕ → UnitAddCircle`, and any `ρ < 1 + r / (r^2 - 1)`, `ρ < blockRatio x r n` holds
  frequently as `n → ∞`.
* `Papers.arxiv_2605_30959.limsup_ereal_blockRatio_ge`,
  `Papers.arxiv_2605_30959.limsup_real_blockRatio_ge`: main lower bound
  `limsup_{n → ∞} R_n^{(r)} ≥ 1 + r / (r^2 - 1)` in `EReal` and under boundedness in `ℝ`.
* `Papers.arxiv_2605_30959.improved_lower_bound_eq`,
  `Papers.arxiv_2605_30959.deBruijnErdos_lt_improved_bound`: algebraic decomposition
  `r / (r^2 - 1) = 1 / r + 1 / (r (r^2 - 1))` and strict improvement over `1 + 1 / r`.
* `Papers.arxiv_2605_30959.frequently_lt_blockRatio_two`,
  `Papers.arxiv_2605_30959.limsup_ereal_blockRatio_two_ge`: `r = 2` specialization giving
  `limsup_{n → ∞} R_n^{(2)} ≥ 5 / 3`.
* `Papers.arxiv_2605_30959.consecutiveGapTwoConjecture`,
  `Papers.arxiv_2605_30959.consecutiveGapTwoConjecture_implies_main_two`: open sharp conjecture
  `limsup_{n → ∞} R_n^{(2)} ≥ 2` and consistency check with the `5 / 3` lower bound.
* `Papers.arxiv_2605_30959.irrationalRotationSeq`, `Papers.arxiv_2605_30959.reciprocalSeq`:
  intended-domain injective sequence witnesses on `UnitAddCircle` satisfying the main bound.

## Source correspondence

* Section 1 (`Stick_Breaking.tex`, lines 90–114): Theorem 1.1, algebraic
  comparison `r / (r^2 - 1) = 1 / r + 1 / (r (r^2 - 1))`, and `r = 2` bound `5 / 3`.
* Section 5 (`Stick_Breaking.tex`, lines 391–456): proof of Theorem 1.1 via epoch iteration.
* Section 6 (`Stick_Breaking.tex`, lines 458–485): Concluding remarks and Conjecture 6.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_30959

/-! ### Multiplicative Epoch Iteration Helpers -/

/-- Recursive sequence of epoch stopping times `N_{j+1} = epochEnd ... N_j` starting at `N₀ ≥ 1`.
-/
private def epochSeq (x : ℕ → UnitAddCircle) (hx : Function.Injective x) {r : ℕ}
    (hr : 2 ≤ r) {ρ η : ℝ} (hη0 : 0 < η)
    (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ)
    (N₀ : ℕ) (hN₀ : 1 ≤ N₀) : ℕ → { N : ℕ // N₀ ≤ N }
  | 0 => ⟨N₀, le_rfl⟩
  | j + 1 =>
      let prev := epochSeq x hx hr hη0 hρ N₀ hN₀ j
      have hprev : 1 ≤ prev.1 := hN₀.trans prev.2
      ⟨epochEnd x hx r prev.1 hr hprev hη0 hρ,
        prev.2.trans (lt_epochEnd hx hr hprev hη0 hρ).le⟩

/-- Exponential upper bound `(N_j + r C₀) ≤ (1 + 1 / r)^j (N₀ + r C₀)` along `epochSeq`. -/
private theorem epochSeq_linear_bound {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {r : ℕ}
    (hr : 2 ≤ r) {ρ η : ℝ} (hη0 : 0 < η)
    (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hstep : ∀ N, N₀ ≤ N → ∀ hN : 1 ≤ N,
      (epochEnd x hx r N hr hN hη0 hρ : ℝ) ≤ (1 + 1 / (r : ℝ)) * (N : ℝ) + epochConst r η ρ)
    (j : ℕ) :
    ((epochSeq x hx hr hη0 hρ N₀ hN₀ j).1 : ℝ) + (r : ℝ) * epochConst r η ρ ≤
      (1 + 1 / (r : ℝ)) ^ j * ((N₀ : ℝ) + (r : ℝ) * epochConst r η ρ) := by
  induction j with
  | zero => simp [epochSeq]
  | succ j ih =>
    let prev := epochSeq x hx hr hη0 hρ N₀ hN₀ j
    have hrec := hstep prev.1 prev.2 (hN₀.trans prev.2)
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_nonneg : (0 : ℝ) ≤ 1 + 1 / (r : ℝ) := by positivity
    change (epochEnd x hx r prev.1 hr (hN₀.trans prev.2) hη0 hρ : ℝ) +
        (r : ℝ) * epochConst r η ρ ≤
      (1 + 1 / (r : ℝ)) ^ (j + 1) * ((N₀ : ℝ) + (r : ℝ) * epochConst r η ρ)
    calc (epochEnd x hx r prev.1 hr (hN₀.trans prev.2) hη0 hρ : ℝ) +
          (r : ℝ) * epochConst r η ρ
        ≤ ((1 + 1 / (r : ℝ)) * (prev.1 : ℝ) + epochConst r η ρ) +
            (r : ℝ) * epochConst r η ρ := by linarith
      _ = (1 + 1 / (r : ℝ)) * ((prev.1 : ℝ) + (r : ℝ) * epochConst r η ρ) := by
          field_simp [hr_ne]
          ring
      _ ≤ (1 + 1 / (r : ℝ)) *
            ((1 + 1 / (r : ℝ)) ^ j * ((N₀ : ℝ) + (r : ℝ) * epochConst r η ρ)) :=
          mul_le_mul_of_nonneg_left ih hfac_nonneg
      _ = (1 + 1 / (r : ℝ)) ^ (j + 1) * ((N₀ : ℝ) + (r : ℝ) * epochConst r η ρ) := by
          rw [pow_succ', mul_assoc]

/-- Geometric decay `M_{N_j} ≤ β^j M_{N₀}` of the maximum `r`-block sum along `epochSeq`. -/
private theorem epochSeq_maxBlockSum_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r : ℕ} (hr : 2 ≤ r) {ρ η : ℝ} (hη0 : 0 < η) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (j : ℕ) :
    maxBlockSum x r (epochSeq x hx hr hη0 hρ N₀ hN₀ j).1 ≤
      releaseFactor r η ρ ^ j * maxBlockSum x r N₀ := by
  induction j with
  | zero => simp [epochSeq]
  | succ j ih =>
    let prev := epochSeq x hx hr hη0 hρ N₀ hN₀ j
    have hβ_nonneg : 0 ≤ releaseFactor r η ρ := (releaseFactor_pos hr hη0 hρ1).le
    change maxBlockSum x r (epochEnd x hx r prev.1 hr (hN₀.trans prev.2) hη0 hρ) ≤
      releaseFactor r η ρ ^ (j + 1) * maxBlockSum x r N₀
    calc maxBlockSum x r (epochEnd x hx r prev.1 hr (hN₀.trans prev.2) hη0 hρ)
        ≤ releaseFactor r η ρ * maxBlockSum x r prev.1 :=
          maxBlockSum_epochEnd_le hx hr (hN₀.trans prev.2) hη0 hρ
      _ ≤ releaseFactor r η ρ * (releaseFactor r η ρ ^ j * maxBlockSum x r N₀) :=
          mul_le_mul_of_nonneg_left ih hβ_nonneg
      _ = releaseFactor r η ρ ^ (j + 1) * maxBlockSum x r N₀ := by
          rw [pow_succ', mul_assoc]

/-! ### Main Lower Bound Theorems -/

/-- For every `r ≥ 2`, every injective sequence `x : ℕ → UnitAddCircle`, and every threshold
`ρ < 1 + r / (r^2 - 1)`, the consecutive gap ratio `blockRatio x r n` strictly exceeds `ρ`
for infinitely many `n`. -/
theorem frequently_lt_blockRatio {r : ℕ} (hr : 2 ≤ r) {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {ρ : ℝ} (hρ : ρ < 1 + (r : ℝ) / ((r : ℝ) ^ 2 - 1)) :
    ∃ᶠ n in Filter.atTop, ρ < blockRatio x r n := by
  by_contra hnot
  have hev : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ := by
    rw [Filter.not_frequently] at hnot
    exact hnot.mono fun _ hn ↦ le_of_not_gt hn
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hr_add_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hsq_eq : (r : ℝ) ^ 2 - 1 = ((r : ℝ) - 1) * ((r : ℝ) + 1) := by ring
  have hρ1 : 1 ≤ ρ := by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
    exact (one_le_blockRatio hx hr1 (le_max_right M 1)).trans (hM (max M 1) (le_max_left M 1))
  have hρ_sub : ρ - 1 < (r : ℝ) / ((r : ℝ) ^ 2 - 1) := by linarith
  have hmul_lt : ((r : ℝ) - 1) * (ρ - 1) < (r : ℝ) / ((r : ℝ) + 1) := by
    calc ((r : ℝ) - 1) * (ρ - 1)
        < ((r : ℝ) - 1) * ((r : ℝ) / ((r : ℝ) ^ 2 - 1)) :=
          mul_lt_mul_of_pos_left hρ_sub hr_sub_pos
      _ = (r : ℝ) / ((r : ℝ) + 1) := by
          rw [hsq_eq]
          field_simp [hr_sub_pos.ne', hr_add_pos.ne']
  let δ : ℝ := (r : ℝ) / ((r : ℝ) + 1) - ((r : ℝ) - 1) * (ρ - 1)
  have hδ : 0 < δ := sub_pos.mpr hmul_lt
  let η : ℝ := min (1 / 2 : ℝ) (δ / (2 * ((r : ℝ) - 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_le : η ≤ δ / (2 * ((r : ℝ) - 1)) := min_le_right _ _
  set β : ℝ := releaseFactor r η ρ
  have hβ_pos : 0 < β := releaseFactor_pos hr hη0 hρ1
  have hβ_lt : β < (r : ℝ) / ((r : ℝ) + 1) := by
    have hη_mul : ((r : ℝ) - 1) * η ≤ δ / 2 := by
      calc ((r : ℝ) - 1) * η
          ≤ ((r : ℝ) - 1) * (δ / (2 * ((r : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hη_le hr_sub_pos.le
        _ = δ / 2 := by field_simp [hr_sub_pos.ne']
    have hexp : ((r : ℝ) - 1) * (ρ - 1 + η) = ((r : ℝ) - 1) * (ρ - 1) + ((r : ℝ) - 1) * η := by
      ring
    rw [show β = releaseFactor r η ρ from rfl, releaseFactor_def, hexp]
    dsimp [δ] at hη_mul hδ
    linarith
  obtain ⟨N₀, hN₀, hstep⟩ := epochEnd_le hx hr hη0 hη1 hev
  have hC₀_nonneg : 0 ≤ epochConst r η ρ := by
    rw [epochConst_def]
    positivity
  have hNC_pos : 0 < (N₀ : ℝ) + (r : ℝ) * epochConst r η ρ := by
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul_nonneg : 0 ≤ (r : ℝ) * epochConst r η ρ := mul_nonneg hr_pos.le hC₀_nonneg
    linarith
  have hM₀_pos : 0 < maxBlockSum x r N₀ := maxBlockSum_pos hx hr1 hN₀
  let K : ℝ := ((N₀ : ℝ) + (r : ℝ) * epochConst r η ρ) * maxBlockSum x r N₀
  have hK_pos : 0 < K := mul_pos hNC_pos hM₀_pos
  have hbound : ∀ j : ℕ, (r : ℝ) / K ≤ (β * (1 + 1 / (r : ℝ))) ^ j := by
    intro j
    let Nj := (epochSeq x hx hr hη0 hev N₀ hN₀ j).1
    have hNj1 : 1 ≤ Nj := hN₀.trans (epochSeq x hx hr hη0 hev N₀ hN₀ j).2
    have hNj_pos : (0 : ℝ) < (Nj : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNj_le : (Nj : ℝ) ≤ (1 + 1 / (r : ℝ)) ^ j * ((N₀ : ℝ) + (r : ℝ) * epochConst r η ρ) := by
      have hlin := epochSeq_linear_bound hx hr hη0 hev hN₀ hstep j
      have hmul_nonneg : 0 ≤ (r : ℝ) * epochConst r η ρ := mul_nonneg hr_pos.le hC₀_nonneg
      linarith
    have hM_le : maxBlockSum x r Nj ≤ β ^ j * maxBlockSum x r N₀ :=
      epochSeq_maxBlockSum_le hx hr hη0 hρ1 hev hN₀ j
    have hdiv : (r : ℝ) / (Nj : ℝ) ≤ β ^ j * maxBlockSum x r N₀ :=
      (div_le_maxBlockSum hx r hNj1).trans hM_le
    have hr_le : (r : ℝ) ≤ (Nj : ℝ) * (β ^ j * maxBlockSum x r N₀) :=
      ((div_le_iff₀ hNj_pos).mp hdiv).trans_eq (mul_comm _ _)
    have hrhs_nonneg : 0 ≤ β ^ j * maxBlockSum x r N₀ :=
      mul_nonneg (pow_nonneg hβ_pos.le j) hM₀_pos.le
    have hr_le_pow : (r : ℝ) ≤ (β * (1 + 1 / (r : ℝ))) ^ j * K := by
      calc (r : ℝ)
          ≤ (Nj : ℝ) * (β ^ j * maxBlockSum x r N₀) := hr_le
        _ ≤ ((1 + 1 / (r : ℝ)) ^ j * ((N₀ : ℝ) + (r : ℝ) * epochConst r η ρ)) *
              (β ^ j * maxBlockSum x r N₀) :=
            mul_le_mul_of_nonneg_right hNj_le hrhs_nonneg
        _ = (β ^ j * (1 + 1 / (r : ℝ)) ^ j) * K := by dsimp [K]; ring
        _ = (β * (1 + 1 / (r : ℝ))) ^ j * K := by rw [← mul_pow]
    exact (div_le_iff₀ hK_pos).mpr hr_le_pow
  have hq_nonneg : 0 ≤ β * (1 + 1 / (r : ℝ)) := by positivity
  have hq_lt_one : β * (1 + 1 / (r : ℝ)) < 1 := by
    have hfac_eq : 1 + 1 / (r : ℝ) = ((r : ℝ) + 1) / (r : ℝ) := by
      field_simp [hr_pos.ne']
    have hfac_pos : 0 < ((r : ℝ) + 1) / (r : ℝ) := div_pos hr_add_pos hr_pos
    calc β * (1 + 1 / (r : ℝ))
        = β * (((r : ℝ) + 1) / (r : ℝ)) := by rw [hfac_eq]
      _ < ((r : ℝ) / ((r : ℝ) + 1)) * (((r : ℝ) + 1) / (r : ℝ)) :=
          mul_lt_mul_of_pos_right hβ_lt hfac_pos
      _ = 1 := by field_simp [hr_pos.ne', hr_add_pos.ne']
  have htend :
      Filter.Tendsto (fun j : ℕ ↦ (β * (1 + 1 / (r : ℝ))) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
  obtain ⟨j, hj⟩ := (htend.eventually (Iio_mem_nhds (div_pos hr_pos hK_pos))).exists
  exact not_lt_of_ge (hbound j) hj

private theorem le_of_eventually_blockRatio_le {r : ℕ} (hr : 2 ≤ r) {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {ρ : ℝ} (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ) :
    1 + (r : ℝ) / ((r : ℝ) ^ 2 - 1) ≤ ρ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨_, hgt, hle⟩ := ((frequently_lt_blockRatio hr hx hlt).and_eventually hρ).exists
  exact not_lt_of_ge hle hgt

/-- Main lower bound in `EReal`: for every `r ≥ 2` and every injective sequence
`x : ℕ → UnitAddCircle`, `limsup_{n → ∞} blockRatio x r n ≥ 1 + r / (r^2 - 1)`. -/
theorem limsup_ereal_blockRatio_ge {r : ℕ} (hr : 2 ≤ r) {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) :
    ((1 + (r : ℝ) / ((r : ℝ) ^ 2 - 1) : ℝ) : EReal) ≤
      Filter.limsup (fun n ↦ (blockRatio x r n : EReal)) Filter.atTop := by
  refine Filter.le_limsup_of_le (by isBoundedDefault) fun b hb ↦ ?_
  induction b using EReal.rec with
  | bot =>
    obtain ⟨n, hn⟩ := hb.exists
    exact (not_le_of_gt (EReal.bot_lt_coe _) hn).elim
  | coe ρ =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_eventually_blockRatio_le hr hx (hb.mono fun _ h ↦ EReal.coe_le_coe_iff.mp h))
  | top => exact le_top

/-- Bounded real `limsup` corollary: if `blockRatio x r` is eventually bounded above, then its
real `limsup` as `n → ∞` is at least `1 + r / (r^2 - 1)`. -/
theorem limsup_real_blockRatio_ge {r : ℕ} (hr : 2 ≤ r) {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (blockRatio x r)) :
    1 + (r : ℝ) / ((r : ℝ) ^ 2 - 1) ≤ Filter.limsup (blockRatio x r) Filter.atTop :=
  Filter.le_limsup_of_le hbdd fun _ hρ ↦ le_of_eventually_blockRatio_le hr hx hρ

/-! ### Comparison with de Bruijn–Erdős and the `r = 2` Specialization -/

/-- Partial-fraction identity `r / (r^2 - 1) = 1 / r + 1 / (r (r^2 - 1))` for `r ≥ 2`. -/
theorem improved_lower_bound_eq {r : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) / ((r : ℝ) ^ 2 - 1) =
      1 / (r : ℝ) + 1 / ((r : ℝ) * ((r : ℝ) ^ 2 - 1)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsq_pos : (0 : ℝ) < (r : ℝ) ^ 2 - 1 := by
    have hmul : (0 : ℝ) < ((r : ℝ) - 1) * ((r : ℝ) + 1) := mul_pos (by linarith) (by linarith)
    linarith
  field_simp [hr_pos.ne', hsq_pos.ne']
  ring

/-- Strict improvement over the de Bruijn–Erdős lower bound `1 + 1 / r` for every `r ≥ 2`. -/
theorem deBruijnErdos_lt_improved_bound {r : ℕ} (hr : 2 ≤ r) :
    1 + 1 / (r : ℝ) < 1 + (r : ℝ) / ((r : ℝ) ^ 2 - 1) := by
  rw [improved_lower_bound_eq hr]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsq_pos : (0 : ℝ) < (r : ℝ) ^ 2 - 1 := by
    have hmul : (0 : ℝ) < ((r : ℝ) - 1) * ((r : ℝ) + 1) := mul_pos (by linarith) (by linarith)
    linarith
  have hterm : 0 < 1 / ((r : ℝ) * ((r : ℝ) ^ 2 - 1)) :=
    div_pos zero_lt_one (mul_pos hr_pos hsq_pos)
  linarith

/-- For `r = 2`, any threshold `ρ < 5 / 3` is strictly exceeded by `blockRatio x 2 n` for
infinitely many `n`. -/
theorem frequently_lt_blockRatio_two {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {ρ : ℝ} (hρ : ρ < 5 / 3) :
    ∃ᶠ n in Filter.atTop, ρ < blockRatio x 2 n := by
  refine frequently_lt_blockRatio (by omega : 2 ≤ 2) hx ?_
  calc ρ < 5 / 3 := hρ
    _ = 1 + ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2 - 1) := by norm_num

/-- Specialization to `r = 2`: `limsup_{n → ∞} blockRatio x 2 n ≥ 5 / 3` in `EReal` for every
injective sequence `x : ℕ → UnitAddCircle`. -/
theorem limsup_ereal_blockRatio_two_ge {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) :
    ((5 / 3 : ℝ) : EReal) ≤
      Filter.limsup (fun n ↦ (blockRatio x 2 n : EReal)) Filter.atTop := by
  have h := limsup_ereal_blockRatio_ge (by omega : 2 ≤ 2) hx
  have heq : (1 + ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2 - 1) : ℝ) = 5 / 3 := by norm_num
  rwa [heq] at h

/-! ### Sharp Conjecture for Two Consecutive Intervals -/

/-- Open sharp conjecture for `r = 2`: for every injective sequence `x : ℕ → UnitAddCircle`,
`limsup_{n → ∞} M_n^{(2)} / m_n^{(2)} ≥ 2` in `EReal`. -/
def consecutiveGapTwoConjecture : Prop :=
  ∀ (x : ℕ → UnitAddCircle), Function.Injective x →
    ((2 : ℝ) : EReal) ≤ Filter.limsup (fun n ↦ (blockRatio x 2 n : EReal)) Filter.atTop

/-- Definitional characterization of `consecutiveGapTwoConjecture`. -/
theorem consecutiveGapTwoConjecture_def :
    consecutiveGapTwoConjecture ↔
      ∀ (x : ℕ → UnitAddCircle), Function.Injective x →
        ((2 : ℝ) : EReal) ≤ Filter.limsup (fun n ↦ (blockRatio x 2 n : EReal)) Filter.atTop := by
  rfl

/-- Consistency check: `consecutiveGapTwoConjecture` implies the proved `5 / 3` lower bound for
`r = 2`. -/
theorem consecutiveGapTwoConjecture_implies_main_two
    (hconj : consecutiveGapTwoConjecture) {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) :
    ((5 / 3 : ℝ) : EReal) ≤
      Filter.limsup (fun n ↦ (blockRatio x 2 n : EReal)) Filter.atTop := by
  have h53 : ((5 / 3 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by norm_num)
  exact h53.trans (hconj x hx)

/-! ### Intended-Domain Sequence Witnesses -/

/-- The Kronecker rotation sequence `n ↦ (n * α : UnitAddCircle)` on `ℝ ⧸ ℤ`. -/
def irrationalRotationSeq (α : ℝ) (n : ℕ) : UnitAddCircle :=
  ((n : ℝ) * α : UnitAddCircle)

/-- Definitional unfolding lemma for `irrationalRotationSeq`. -/
theorem irrationalRotationSeq_def (α : ℝ) (n : ℕ) :
    irrationalRotationSeq α n = ((n : ℝ) * α : UnitAddCircle) := by rfl

/-- When `α : ℝ` is irrational, `irrationalRotationSeq α` is injective on `UnitAddCircle`. -/
theorem injective_irrationalRotationSeq {α : ℝ} (hα : Irrational α) :
    Function.Injective (irrationalRotationSeq α) := by
  intro m n hmn
  rw [irrationalRotationSeq_def, irrationalRotationSeq_def] at hmn
  have hsub : (((m : ℝ) * α - (n : ℝ) * α : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact hmn
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub
  rw [zsmul_eq_mul, mul_one] at hk
  by_contra hne
  have hd : ((m : ℤ) - (n : ℤ)) ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hne (Nat.cast_injective h))
  have hd_real : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hmul : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * α = (k : ℝ) := by
    push_cast
    linarith
  exact hα.ne_rational k ((m : ℤ) - (n : ℤ)) ((eq_div_iff hd_real).mpr (by linarith))

/-- The rotation sequence by `√2` on `UnitAddCircle` is injective. -/
theorem injective_sqrtTwoRotationSeq :
    Function.Injective (irrationalRotationSeq (Real.sqrt 2)) :=
  injective_irrationalRotationSeq irrational_sqrt_two

/-- Concrete witness instance of the main lower bound for `irrationalRotationSeq (Real.sqrt 2)`. -/
theorem limsup_ereal_blockRatio_sqrtTwo {r : ℕ} (hr : 2 ≤ r) :
    ((1 + (r : ℝ) / ((r : ℝ) ^ 2 - 1) : ℝ) : EReal) ≤
      Filter.limsup (fun n ↦ (blockRatio (irrationalRotationSeq (Real.sqrt 2)) r n : EReal))
        Filter.atTop :=
  limsup_ereal_blockRatio_ge hr injective_sqrtTwoRotationSeq

/-- The convergent reciprocal sequence `n ↦ (1 / (n + 2) : UnitAddCircle)` in `[0, 1)`. -/
def reciprocalSeq (n : ℕ) : UnitAddCircle :=
  ((1 / ((n : ℝ) + 2) : ℝ) : UnitAddCircle)

/-- Definitional unfolding lemma for `reciprocalSeq`. -/
theorem reciprocalSeq_def (n : ℕ) :
    reciprocalSeq n = ((1 / ((n : ℝ) + 2) : ℝ) : UnitAddCircle) := by rfl

/-- The sequence `reciprocalSeq` is injective on `UnitAddCircle`. -/
theorem injective_reciprocalSeq :
    Function.Injective reciprocalSeq := by
  intro m n hmn
  rw [reciprocalSeq_def, reciprocalSeq_def] at hmn
  have hm_mem : (1 / ((m : ℝ) + 2) : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hn_mem : (1 / ((n : ℝ) + 2) : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have heq : (1 / ((m : ℝ) + 2) : ℝ) = 1 / ((n : ℝ) + 2) :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hm_mem hn_mem).mp hmn
  have hmul : (1 : ℝ) * ((n : ℝ) + 2) = 1 * ((m : ℝ) + 2) :=
    (div_eq_div_iff (by positivity) (by positivity)).mp heq
  have hadd : (m : ℝ) + 2 = (n : ℝ) + 2 := by linarith
  exact Nat.cast_injective (add_right_cancel hadd)

/-- Concrete witness instance of the main lower bound for `reciprocalSeq`. -/
theorem limsup_ereal_blockRatio_reciprocalSeq {r : ℕ} (hr : 2 ≤ r) :
    ((1 + (r : ℝ) / ((r : ℝ) ^ 2 - 1) : ℝ) : EReal) ≤
      Filter.limsup (fun n ↦ (blockRatio reciprocalSeq r n : EReal)) Filter.atTop :=
  limsup_ereal_blockRatio_ge hr injective_reciprocalSeq

end Papers.arxiv_2605_30959
