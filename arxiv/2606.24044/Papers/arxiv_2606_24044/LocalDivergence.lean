module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovick Bouthat, Pierre-Olivier Parisé,
   "Weighted Hardy Inequalities for Nested Averages", arXiv:2606.24044 (v1),
   https://arxiv.org/abs/2606.24044. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24044.LocalSufficiency

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Divergence Comparison for Discrete Cumulative-Weight Hardy Constants

Comparison between divergence of the local sufficient-condition constant and divergence of the
global discrete constant `sup_n w_n ∑_{j ≥ n} M_j⁻¹` on `(ℕ, Measure.count)` with `p = q`,
`b ≡ 1`, and cumulative sum weights `M_n = ∑_{k ≤ n} w_k`, formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2606.24044».bouthat2023DivergenceConst`,
  `Papers.«arxiv-2606.24044».vincentSohaniConst_eq_bouthat2023DivergenceConst_rpow`,
  `Papers.«arxiv-2606.24044».vincentSohaniConst_ofReal_sum_eq_bouthat2023DivergenceConst_rpow`,
  `Papers.«arxiv-2606.24044».vincentSohaniConst_eq_top_iff_bouthat2023DivergenceConst_eq_top`:
  discrete cumulative-weight sufficient functional and its exact `1 / p`-power relation with
  `vincentSohaniConst`.
- `Papers.«arxiv-2606.24044».prop_infty_erratum_counterexample`: explicit positive weight
  sequence `w : ℕ → ℝ` for every `1 < p < ∞` satisfying strict positivity of the local
  expression, `⨅ n, reducedLocalExpr w p.toReal n = 0` (no finite local constant `ρ`), and
  `bouthat2023DivergenceConst w ≤ 3 < ∞`.
- `Papers.«arxiv-2606.24044».prop_infty_of_bddAbove`,
  `Papers.«arxiv-2606.24044».prop_infty_of_liminf_pos`,
  `Papers.«arxiv-2606.24044».prop_infty_of_tendsto_zero`,
  `Papers.«arxiv-2606.24044».prop_infty_of_localConditionExpr_tendsto_zero`: sharp repaired
  divergence theorems under bounded weights, positive eventual lower bound on the inverted
  difference quotient, or convergence `reducedLocalExpr w p n → 0`.

## Source correspondence

- `arXiv:2606.24044v1`:
  Section 3, Proposition 3 (divergence comparison between local and cumulative-sum constants).
-/

public section

namespace Papers.arxiv_2606_24044

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Discrete Cumulative-Weight Divergence Constant -/

/-- Discrete cumulative-weight divergence functional
`sup_n w_n ∑_{j ≥ n} (∑_{k ≤ j} w_k)⁻¹` valued in `ℝ≥0∞`. -/
noncomputable def bouthat2023DivergenceConst (w : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (w n) *
    ∑' j : ℕ, if n ≤ j then (ENNReal.ofReal (∑ k ∈ Finset.Iic j, w k))⁻¹ else 0

theorem bouthat2023DivergenceConst_def (w : ℕ → ℝ) :
    bouthat2023DivergenceConst w =
      ⨆ n : ℕ, ENNReal.ofReal (w n) *
        ∑' j : ℕ, if n ≤ j then (ENNReal.ofReal (∑ k ∈ Finset.Iic j, w k))⁻¹ else 0 := by
  rfl

/-- For positive weights `w : ℕ → ℝ` with cumulative sums
`ME j = ∑_{k ≤ j} ENNReal.ofReal (w k)`, `vincentSohaniConst` equals the `1 / p.toReal` power of
`bouthat2023DivergenceConst w`. -/
theorem vincentSohaniConst_eq_bouthat2023DivergenceConst_rpow (p : ℝ≥0∞)
    {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) :
    vincentSohaniConst (fun n ↦ ENNReal.ofReal (w n))
        (fun j ↦ ∑ k ∈ Finset.Iic j, ENNReal.ofReal (w k)) p =
      (bouthat2023DivergenceConst w) ^ (1 / p.toReal) := by
  rw [vincentSohaniConst_def, bouthat2023DivergenceConst_def]
  congr 1
  refine iSup_congr fun n ↦ ?_
  congr 1
  refine tsum_congr fun j ↦ ?_
  by_cases hnj : n ≤ j
  · simp only [hnj, ↓reduceIte]
    set Sj := ∑ k ∈ Finset.Iic j, w k
    have hSj_pos : 0 < Sj := Finset.sum_pos (fun k _ ↦ hw k) Finset.nonempty_Iic
    have hsum_eq : (∑ k ∈ Finset.Iic j, ENNReal.ofReal (w k)) = ENNReal.ofReal Sj :=
      (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (hw k).le).symm
    rw [hsum_eq, ENNReal.ofReal_rpow_of_pos hSj_pos, ENNReal.ofReal_rpow_of_pos hSj_pos,
      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hSj_pos p.toReal),
      ← Real.rpow_sub hSj_pos]
    have hexp : p.toReal - 1 - p.toReal = -1 := by ring
    rw [hexp, Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hSj_pos]
  · simp [hnj]

/-- Variant of `vincentSohaniConst_eq_bouthat2023DivergenceConst_rpow` with cumulative weights
written directly as `ENNReal.ofReal (∑_{k ≤ j} w_k)`. -/
theorem vincentSohaniConst_ofReal_sum_eq_bouthat2023DivergenceConst_rpow (p : ℝ≥0∞)
    {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) :
    vincentSohaniConst (fun n ↦ ENNReal.ofReal (w n))
        (fun j ↦ ENNReal.ofReal (∑ k ∈ Finset.Iic j, w k)) p =
      (bouthat2023DivergenceConst w) ^ (1 / p.toReal) := by
  have hM : (fun j ↦ ENNReal.ofReal (∑ k ∈ Finset.Iic j, w k)) =
      fun j ↦ ∑ k ∈ Finset.Iic j, ENNReal.ofReal (w k) := by
    ext j
    exact ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (hw k).le
  rw [hM, vincentSohaniConst_eq_bouthat2023DivergenceConst_rpow p hw]

/-- For `1 < p < ∞` and positive weights `w`, `vincentSohaniConst` diverges to `∞` if and only if
`bouthat2023DivergenceConst w = ∞`. -/
theorem vincentSohaniConst_eq_top_iff_bouthat2023DivergenceConst_eq_top {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) :
    vincentSohaniConst (fun n ↦ ENNReal.ofReal (w n))
        (fun j ↦ ∑ k ∈ Finset.Iic j, ENNReal.ofReal (w k)) p = ∞ ↔
      bouthat2023DivergenceConst w = ∞ := by
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp_inv_pos : 0 < 1 / p.toReal := one_div_pos.mpr (zero_lt_one.trans hpr)
  rw [vincentSohaniConst_eq_bouthat2023DivergenceConst_rpow p hw, ENNReal.rpow_eq_top_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨htop, _⟩)
    · linarith
    · exact htop
  · intro htop
    exact Or.inr ⟨htop, hp_inv_pos⟩

/-! ### Counterexample to Unconditional Divergence (Proposition 3) -/

/-- Recursive `(w_n, S_n)` pair construction for the alternating counterexample at real exponent
`pr > 1`, maintaining `S_n = ∑_{k ≤ n} w_k`. -/
private noncomputable def counterexamplePair (pr : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | n + 1 =>
      let prev := counterexamplePair pr n
      let wn := prev.1
      let Sn := prev.2
      let wNext :=
        if n % 2 = 0 then
          Sn / (Sn / wn + (pr - 1) * (1 - 1 / ((n / 2 + 2 : ℕ) : ℝ)))
        else
          2 * Sn
      (wNext, Sn + wNext)

private noncomputable def counterexampleW (pr : ℝ) (n : ℕ) : ℝ :=
  (counterexamplePair pr n).1

private noncomputable def counterexampleS (pr : ℝ) (n : ℕ) : ℝ :=
  (counterexamplePair pr n).2

private lemma counterexampleS_succ (pr : ℝ) (n : ℕ) :
    counterexampleS pr (n + 1) = counterexampleS pr n + counterexampleW pr (n + 1) :=
  rfl

private lemma counterexampleW_succ_even (pr : ℝ) {n : ℕ} (heven : n % 2 = 0) :
    counterexampleW pr (n + 1) =
      counterexampleS pr n /
        (counterexampleS pr n / counterexampleW pr n +
          (pr - 1) * (1 - 1 / ((n / 2 + 2 : ℕ) : ℝ))) := by
  unfold counterexampleW counterexampleS
  conv_lhs => rw [counterexamplePair]
  simp [heven]

private lemma counterexampleW_succ_odd (pr : ℝ) {n : ℕ} (hodd : n % 2 ≠ 0) :
    counterexampleW pr (n + 1) = 2 * counterexampleS pr n := by
  unfold counterexampleW counterexampleS
  conv_lhs => rw [counterexamplePair]
  simp [hodd]

private lemma counterexampleS_eq_sum (pr : ℝ) (n : ℕ) :
    counterexampleS pr n = ∑ k ∈ Finset.Iic n, counterexampleW pr k := by
  induction n with
  | zero =>
      have hIic0 : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
      rw [hIic0, Finset.sum_singleton]
      rfl
  | succ n ih =>
      have hIic : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
        ext j
        simp [Nat.le_succ_iff, or_comm]
      rw [hIic, Finset.sum_insert (by simp), counterexampleS_succ, ih, add_comm]

private lemma one_sub_inv_add_two_pos (k : ℕ) :
    0 < 1 - 1 / ((k + 2 : ℕ) : ℝ) := by
  have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
  have hinv_le : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by positivity) hk2
  linarith

private lemma counterexample_pos_and_le {pr : ℝ} (hpr : 1 < pr) (n : ℕ) :
    0 < counterexampleW pr n ∧ counterexampleW pr n ≤ counterexampleS pr n := by
  induction n with
  | zero =>
      simp [counterexampleW, counterexampleS, counterexamplePair]
  | succ n ih =>
      obtain ⟨hw_pos, hw_le⟩ := ih
      have hS_pos : 0 < counterexampleS pr n := hw_pos.trans_le hw_le
      by_cases hmod : n % 2 = 0
      · have hden_pos : 0 < counterexampleS pr n / counterexampleW pr n +
            (pr - 1) * (1 - 1 / ((n / 2 + 2 : ℕ) : ℝ)) :=
          add_pos (div_pos hS_pos hw_pos)
            (mul_pos (sub_pos.mpr hpr) (one_sub_inv_add_two_pos (n / 2)))
        have hw_next_pos : 0 < counterexampleW pr (n + 1) := by
          rw [counterexampleW_succ_even pr hmod]
          exact div_pos hS_pos hden_pos
        refine ⟨hw_next_pos, ?_⟩
        rw [counterexampleS_succ]
        linarith
      · have hw_next_pos : 0 < counterexampleW pr (n + 1) := by
          rw [counterexampleW_succ_odd pr hmod]
          linarith
        refine ⟨hw_next_pos, ?_⟩
        rw [counterexampleS_succ]
        linarith

private lemma counterexample_reduced_even {pr : ℝ} (hpr : 1 < pr) (k : ℕ) :
    reducedLocalExpr (counterexampleW pr) pr (2 * k) =
      (pr - 1) / (pr * ((k + 2 : ℕ) : ℝ)) := by
  have hp0 : 0 < pr := zero_lt_one.trans hpr
  obtain ⟨hw_pos, hw_le⟩ := counterexample_pos_and_le hpr (2 * k)
  have hS_pos : 0 < counterexampleS pr (2 * k) := hw_pos.trans_le hw_le
  set D := counterexampleS pr (2 * k) / counterexampleW pr (2 * k) +
    (pr - 1) * (1 - 1 / ((k + 2 : ℕ) : ℝ))
  have hw_succ : counterexampleW pr (2 * k + 1) = counterexampleS pr (2 * k) / D := by
    have hmod : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
    have hdiv : (2 * k) / 2 = k := Nat.mul_div_right k (by decide)
    rw [counterexampleW_succ_even pr hmod, hdiv]
  rw [reducedLocalExpr_def, ← counterexampleS_eq_sum, hw_succ]
  have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hdiff : (1 / counterexampleW pr (2 * k) - 1 / (counterexampleS pr (2 * k) / D)) *
      counterexampleS pr (2 * k) =
      -(pr - 1) * (1 - 1 / ((k + 2 : ℕ) : ℝ)) := by
    have h1 : 1 / (counterexampleS pr (2 * k) / D) = D / counterexampleS pr (2 * k) :=
      one_div_div _ _
    rw [h1]
    dsimp only [D]
    field_simp [hw_pos.ne', hS_pos.ne']
    ring
  calc 1 / pr * (1 / counterexampleW pr (2 * k) - 1 / (counterexampleS pr (2 * k) / D)) *
        counterexampleS pr (2 * k) + (1 - 1 / pr)
      = 1 / pr * ((1 / counterexampleW pr (2 * k) - 1 / (counterexampleS pr (2 * k) / D)) *
          counterexampleS pr (2 * k)) + (1 - 1 / pr) := by ring
    _ = 1 / pr * (-(pr - 1) * (1 - 1 / ((k + 2 : ℕ) : ℝ))) + (1 - 1 / pr) := by rw [hdiff]
    _ = (pr - 1) / (pr * ((k + 2 : ℕ) : ℝ)) := by
        field_simp [hp0.ne', hk_pos.ne']
        ring

private lemma counterexample_reduced_pos {pr : ℝ} (hpr : 1 < pr) (n : ℕ) :
    0 < reducedLocalExpr (counterexampleW pr) pr n := by
  have hp0 : 0 < pr := zero_lt_one.trans hpr
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [counterexample_reduced_even hpr k]
    have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    exact div_pos (sub_pos.mpr hpr) (mul_pos hp0 hk_pos)
  · obtain ⟨hw_pos, hw_le⟩ := counterexample_pos_and_le hpr (2 * k + 1)
    have hS_pos : 0 < counterexampleS pr (2 * k + 1) := hw_pos.trans_le hw_le
    have hw_succ : counterexampleW pr (2 * k + 2) = 2 * counterexampleS pr (2 * k + 1) :=
      counterexampleW_succ_odd pr (by omega)
    have hw_lt : counterexampleW pr (2 * k + 1) < counterexampleW pr (2 * k + 2) := by
      rw [hw_succ]
      linarith
    have hinv_sub : 0 < 1 / counterexampleW pr (2 * k + 1) -
        1 / counterexampleW pr (2 * k + 2) :=
      sub_pos.mpr (one_div_lt_one_div_of_lt hw_pos hw_lt)
    rw [reducedLocalExpr_def, ← counterexampleS_eq_sum]
    have hterm1 : 0 < 1 / pr * (1 / counterexampleW pr (2 * k + 1) -
        1 / counterexampleW pr (2 * k + 2)) * counterexampleS pr (2 * k + 1) :=
      mul_pos (mul_pos (one_div_pos.mpr hp0) hinv_sub) hS_pos
    have hterm2 : 0 < 1 - 1 / pr := sub_pos.mpr ((div_lt_one hp0).mpr hpr)
    linarith

private lemma counterexampleS_mono {pr : ℝ} (hpr : 1 < pr) :
    Monotone (counterexampleS pr) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hw_pos := (counterexample_pos_and_le hpr (n + 1)).1
  rw [counterexampleS_succ]
  linarith

private lemma counterexampleS_add_two {pr : ℝ} (hpr : 1 < pr) (n : ℕ) :
    3 * counterexampleS pr n ≤ counterexampleS pr (n + 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hmono : counterexampleS pr (2 * k) ≤ counterexampleS pr (2 * k + 1) :=
      counterexampleS_mono hpr (Nat.le_succ _)
    have hstep : counterexampleS pr (2 * k + 2) = 3 * counterexampleS pr (2 * k + 1) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, counterexampleS_succ,
        counterexampleW_succ_odd pr (by omega)]
      ring
    linarith
  · have hstep : counterexampleS pr (2 * k + 2) = 3 * counterexampleS pr (2 * k + 1) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, counterexampleS_succ,
        counterexampleW_succ_odd pr (by omega)]
      ring
    have hmono : counterexampleS pr (2 * k + 2) ≤ counterexampleS pr (2 * k + 3) :=
      counterexampleS_mono hpr (Nat.le_succ _)
    linarith

private lemma counterexampleS_pow_three {pr : ℝ} (hpr : 1 < pr) (n m : ℕ) :
    (3 : ℝ) ^ m * counterexampleS pr n ≤ counterexampleS pr (n + 2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep := counterexampleS_add_two hpr (n + 2 * m)
      have heq : n + 2 * (m + 1) = n + 2 * m + 2 := by omega
      rw [heq]
      calc (3 : ℝ) ^ (m + 1) * counterexampleS pr n
          = 3 * ((3 : ℝ) ^ m * counterexampleS pr n) := by ring
        _ ≤ 3 * counterexampleS pr (n + 2 * m) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ counterexampleS pr (n + 2 * m + 2) := hstep

private lemma counterexample_divergenceConst_le_three {pr : ℝ} (hpr : 1 < pr) :
    bouthat2023DivergenceConst (counterexampleW pr) ≤ 3 := by
  rw [bouthat2023DivergenceConst_def]
  refine iSup_le fun n ↦ ?_
  obtain ⟨hw_pos, hw_le⟩ := counterexample_pos_and_le hpr n
  have hSn_pos : 0 < counterexampleS pr n := hw_pos.trans_le hw_le
  have hS_pos (j : ℕ) : 0 < counterexampleS pr j :=
    (counterexample_pos_and_le hpr j).1.trans_le (counterexample_pos_and_le hpr j).2
  have hpair_sum (M : ℕ) :
      ∑ d ∈ Finset.range (2 * M), (counterexampleS pr (n + d))⁻¹ ≤
        (2 / counterexampleS pr n) * ∑ m ∈ Finset.range M, ((1 / 3 : ℝ)) ^ m := by
    induction M with
    | zero => simp
    | succ M ih =>
        have hr2 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
        rw [hr2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : (counterexampleS pr (n + 2 * M))⁻¹ ≤
            (counterexampleS pr n)⁻¹ * (1 / 3 : ℝ) ^ M := by
          have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ M * counterexampleS pr n :=
            mul_pos (by positivity) hSn_pos
          have hinv := (inv_le_inv₀ (hS_pos (n + 2 * M)) hpow_pos).mpr
            (counterexampleS_pow_three hpr n M)
          have hrew : ((3 : ℝ) ^ M * counterexampleS pr n)⁻¹ =
              (counterexampleS pr n)⁻¹ * (1 / 3 : ℝ) ^ M := by
            rw [mul_inv, one_div, inv_pow, mul_comm]
          exact hinv.trans_eq hrew
        have h2 : (counterexampleS pr (n + (2 * M + 1)))⁻¹ ≤
            (counterexampleS pr n)⁻¹ * (1 / 3 : ℝ) ^ M := by
          have hmono : counterexampleS pr (n + 2 * M) ≤ counterexampleS pr (n + (2 * M + 1)) :=
            counterexampleS_mono hpr (by omega)
          exact ((inv_le_inv₀ (hS_pos _) (hS_pos _)).mpr hmono).trans h1
        linarith [show (2 / counterexampleS pr n) *
            (∑ m ∈ Finset.range M, (1 / 3 : ℝ) ^ m + (1 / 3 : ℝ) ^ M) =
          (2 / counterexampleS pr n) * ∑ m ∈ Finset.range M, (1 / 3 : ℝ) ^ m +
            2 * ((counterexampleS pr n)⁻¹ * (1 / 3 : ℝ) ^ M) by ring]
  have hgeom (M : ℕ) : ∑ m ∈ Finset.range M, ((1 / 3 : ℝ)) ^ m ≤ 3 / 2 := by
    have heq : ∑ m ∈ Finset.range M, ((1 / 3 : ℝ)) ^ m =
        (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ M) := by
      induction M with
      | zero => norm_num
      | succ M ih =>
          rw [Finset.sum_range_succ, ih]
          ring
    have hpow_nn : 0 ≤ (1 / 3 : ℝ) ^ M := by positivity
    linarith
  have htsum : (∑' j : ℕ,
      if n ≤ j then (ENNReal.ofReal (∑ k ∈ Finset.Iic j, counterexampleW pr k))⁻¹ else 0) ≤
        ENNReal.ofReal (3 / counterexampleS pr n) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    let f : ℕ → ℝ := fun j ↦ if n ≤ j then (counterexampleS pr j)⁻¹ else 0
    have hf_nn (j : ℕ) : 0 ≤ f j := by
      by_cases hnj : n ≤ j
      · simp [f, hnj, inv_nonneg.mpr (hS_pos j).le]
      · simp [f, hnj]
    have hterm_eq (j : ℕ) :
        (if n ≤ j then (ENNReal.ofReal (∑ k ∈ Finset.Iic j, counterexampleW pr k))⁻¹ else 0) =
          ENNReal.ofReal (f j) := by
      rw [← counterexampleS_eq_sum]
      by_cases hnj : n ≤ j
      · simp [f, hnj, ENNReal.ofReal_inv_of_pos (hS_pos j)]
      · simp [f, hnj]
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hf_nn j]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub : Finset.range N ⊆ Finset.range (n + 2 * N) :=
      Finset.range_mono (by omega)
    calc ∑ j ∈ Finset.range N, f j
        ≤ ∑ j ∈ Finset.range (n + 2 * N), f j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hf_nn j
      _ = ∑ j ∈ Finset.range n, f j + ∑ d ∈ Finset.range (2 * N), f (n + d) :=
          Finset.sum_range_add f n (2 * N)
      _ = ∑ d ∈ Finset.range (2 * N), (counterexampleS pr (n + d))⁻¹ := by
          have hfirst : ∑ j ∈ Finset.range n, f j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hlt : j < n := Finset.mem_range.mp hj
            have hnle : ¬ n ≤ j := not_le.mpr hlt
            simp [f, hnle]
          have hsecond : ∑ d ∈ Finset.range (2 * N), f (n + d) =
              ∑ d ∈ Finset.range (2 * N), (counterexampleS pr (n + d))⁻¹ := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            simp [f]
          rw [hfirst, zero_add, hsecond]
      _ ≤ (2 / counterexampleS pr n) * ∑ m ∈ Finset.range N, ((1 / 3 : ℝ)) ^ m :=
          hpair_sum N
      _ ≤ (2 / counterexampleS pr n) * (3 / 2) :=
          mul_le_mul_of_nonneg_left (hgeom N) (by positivity)
      _ = 3 / counterexampleS pr n := by ring
  calc ENNReal.ofReal (counterexampleW pr n) *
        ∑' j : ℕ,
          (if n ≤ j then (ENNReal.ofReal (∑ k ∈ Finset.Iic j, counterexampleW pr k))⁻¹ else 0)
      ≤ ENNReal.ofReal (counterexampleS pr n) * ENNReal.ofReal (3 / counterexampleS pr n) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal hw_le) htsum (by positivity) (by positivity)
    _ = ENNReal.ofReal (counterexampleS pr n * (3 / counterexampleS pr n)) :=
        (ENNReal.ofReal_mul hSn_pos.le).symm
    _ = 3 := by
        rw [mul_div_cancel₀ 3 hSn_pos.ne']
        norm_num

/-- For every `1 < p < ∞`, there exists a strictly positive sequence `w : ℕ → ℝ` on
`(ℕ, Measure.count)` with singleton partition `X_n = {n}`, `b ≡ 1`, `q = p`, and cumulative
weights `M_n = ∑_{k ≤ n} w_k` such that:
1. `0 < reducedLocalExpr w p.toReal n` and `0 < localConditionExpr ... n` for all `n : ℕ`;
2. no finite `ρ > 0` satisfies `1 / ρ ≤ localConditionExpr ... n` for all `n`, and
   `⨅ n, reducedLocalExpr w p.toReal n = 0`;
3. yet `bouthat2023DivergenceConst w ≤ 3` and `vincentSohaniConst ... < ∞`. -/
theorem prop_infty_erratum_counterexample {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ w : ℕ → ℝ,
      (∀ n, 0 < w n) ∧
      (∀ n, 0 < reducedLocalExpr w p.toReal n) ∧
      (∀ n, 0 < localConditionExpr Measure.count (fun k ↦ ({k} : Set ℕ)) 1
        (fun k ↦ ENNReal.ofReal (∑ j ∈ Finset.Iic k, w j)) p p (fun k ↦ (w k : ℂ)) n) ∧
      (¬ ∃ ρ : ℝ, 0 < ρ ∧ ∀ n, 1 / ρ ≤
        localConditionExpr Measure.count (fun k ↦ ({k} : Set ℕ)) 1
          (fun k ↦ ENNReal.ofReal (∑ j ∈ Finset.Iic k, w j)) p p (fun k ↦ (w k : ℂ)) n) ∧
      (⨅ n : ℕ, reducedLocalExpr w p.toReal n = 0) ∧
      bouthat2023DivergenceConst w ≤ 3 ∧
      vincentSohaniConst (fun n ↦ ENNReal.ofReal (w n))
        (fun j ↦ ∑ k ∈ Finset.Iic j, ENNReal.ofReal (w k)) p < ∞ := by
  set pr := p.toReal
  have hpr : 1 < pr := by simpa [pr] using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < pr := zero_lt_one.trans hpr
  let w : ℕ → ℝ := counterexampleW pr
  have hw : ∀ n, 0 < w n := fun n ↦ (counterexample_pos_and_le hpr n).1
  have hred_pos : ∀ n, 0 < reducedLocalExpr w pr n := counterexample_reduced_pos hpr
  have hloc_eq (n : ℕ) :
      localConditionExpr Measure.count (fun k ↦ ({k} : Set ℕ)) 1
          (fun k ↦ ENNReal.ofReal (∑ j ∈ Finset.Iic k, w j)) p p (fun k ↦ (w k : ℂ)) n =
        reducedLocalExpr w pr n :=
    localConditionExpr_eq_reduced hp1 hp_top hw n
  have hloc_pos : ∀ n, 0 < localConditionExpr Measure.count (fun k ↦ ({k} : Set ℕ)) 1
      (fun k ↦ ENNReal.ofReal (∑ j ∈ Finset.Iic k, w j)) p p (fun k ↦ (w k : ℂ)) n :=
    fun n ↦ (hloc_eq n).symm ▸ hred_pos n
  have hno_rho : ¬ ∃ ρ : ℝ, 0 < ρ ∧ ∀ n, 1 / ρ ≤
      localConditionExpr Measure.count (fun k ↦ ({k} : Set ℕ)) 1
        (fun k ↦ ENNReal.ofReal (∑ j ∈ Finset.Iic k, w j)) p p (fun k ↦ (w k : ℂ)) n := by
    rintro ⟨ρ, hρ, hbound⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ((pr - 1) * ρ / pr)
    have h2k := hbound (2 * k)
    rw [hloc_eq (2 * k), counterexample_reduced_even hpr k] at h2k
    have hk2_gt : (pr - 1) * ρ / pr < ((k + 2 : ℕ) : ℝ) := by
      have hk_le : (k : ℝ) < ((k + 2 : ℕ) : ℝ) := by
        push_cast
        linarith
      linarith
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlt : (pr - 1) / (pr * ((k + 2 : ℕ) : ℝ)) < 1 / ρ := by
      rw [div_lt_div_iff₀ (mul_pos hp0 hk2_pos) hρ, one_mul]
      have hm := (div_lt_iff₀ hp0).mp hk2_gt
      linarith
    linarith
  have hiInf : (⨅ n : ℕ, reducedLocalExpr w pr n) = 0 := by
    have hbdd : BddBelow (Set.range (reducedLocalExpr w pr)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (hred_pos n).le
    refine le_antisymm ?_ (le_ciInf fun n ↦ (hred_pos n).le)
    by_contra! hpos
    refine hno_rho ⟨1 / (⨅ n : ℕ, reducedLocalExpr w pr n), one_div_pos.mpr hpos, fun n ↦ ?_⟩
    rw [one_div_one_div, hloc_eq n]
    exact ciInf_le hbdd n
  have hdiv_le : bouthat2023DivergenceConst w ≤ 3 :=
    counterexample_divergenceConst_le_three hpr
  have hvs_lt : vincentSohaniConst (fun n ↦ ENNReal.ofReal (w n))
      (fun j ↦ ∑ k ∈ Finset.Iic j, ENNReal.ofReal (w k)) p < ∞ := by
    rw [lt_top_iff_ne_top, Ne,
      vincentSohaniConst_eq_top_iff_bouthat2023DivergenceConst_eq_top hp1 hp_top hw]
    exact (hdiv_le.trans_lt (by norm_num)).ne
  exact ⟨w, hw, hred_pos, hloc_pos, hno_rho, hiInf, hdiv_le, hvs_lt⟩

/-! ### Sharp Repaired Forms of the Divergence Criterion -/

/-- First sharp repair: if `w : ℕ → ℝ` is positive and bounded above (`BddAbove (Set.range w)`,
equivalently `limsup w_n < ∞`), then `bouthat2023DivergenceConst w = ∞` by comparison with the
harmonic series. -/
theorem prop_infty_of_bddAbove {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hbdd : BddAbove (Set.range w)) :
    bouthat2023DivergenceConst w = ∞ := by
  obtain ⟨C, hC⟩ := hbdd
  have hwC (n : ℕ) : w n ≤ C := hC ⟨n, rfl⟩
  have hC_pos : 0 < C := (hw 0).trans_le (hwC 0)
  have hSj_le (j : ℕ) : ∑ k ∈ Finset.Iic j, w k ≤ ((j + 1 : ℕ) : ℝ) * C := by
    calc ∑ k ∈ Finset.Iic j, w k
        ≤ ∑ _k ∈ Finset.Iic j, C := Finset.sum_le_sum fun k _ ↦ hwC k
      _ = ((j + 1 : ℕ) : ℝ) * C := by simp [Nat.card_Iic]
  have htsum_top : (∑' j : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Iic j, w k))⁻¹) = ∞ := by
    by_contra hne_top
    have hlt_top : (∑' j : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Iic j, w k))⁻¹) < ∞ :=
      lt_top_iff_ne_top.mpr hne_top
    let g : ℕ → ℝ := fun j ↦ (((j + 1 : ℕ) : ℝ) * C)⁻¹
    have hg_nn (j : ℕ) : 0 ≤ g j := by positivity
    have hg_le_S (j : ℕ) : ENNReal.ofReal (g j) ≤
        (ENNReal.ofReal (∑ k ∈ Finset.Iic j, w k))⁻¹ := by
      have hSj_pos : 0 < ∑ k ∈ Finset.Iic j, w k :=
        Finset.sum_pos (fun k _ ↦ hw k) Finset.nonempty_Iic
      have hprod_pos : 0 < ((j + 1 : ℕ) : ℝ) * C := by positivity
      rw [← ENNReal.ofReal_inv_of_pos hSj_pos]
      exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ hprod_pos hSj_pos).mpr (hSj_le j))
    have hg_sum : Summable g := by
      refine summable_of_sum_range_le
        (c := (∑' j : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Iic j, w k))⁻¹).toReal) hg_nn fun N ↦ ?_
      have hE : ENNReal.ofReal (∑ j ∈ Finset.range N, g j) ≤
          ∑' j : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Iic j, w k))⁻¹ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hg_nn j]
        exact (Finset.sum_le_sum fun j _ ↦ hg_le_S j).trans (sum_le_tsum (Finset.range N))
      have htr := ENNReal.toReal_mono hlt_top.ne hE
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ hg_nn j)] at htr
    have hshift_sum : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ))⁻¹) := by
      have hmul := hg_sum.mul_right C
      convert hmul using 1
      ext j
      simp only [g]
      field_simp [hC_pos.ne']
    have hharm : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (hshift_sum.mul_left 2)
      cases n with
      | zero => simp
      | succ k =>
          have hle : (((k + 1 + 1 : ℕ) : ℝ)) ≤ 2 * (((k + 1 : ℕ) : ℝ)) := by
            push_cast
            linarith
          have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hk2_pos : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
          calc (((k + 1 : ℕ) : ℝ))⁻¹
              = (2 * (((k + 1 : ℕ) : ℝ)))⁻¹ * 2 := by field_simp [hk_pos.ne']
            _ ≤ (((k + 1 + 1 : ℕ) : ℝ))⁻¹ * 2 :=
                mul_le_mul_of_nonneg_right ((inv_le_inv₀ (by positivity) hk2_pos).mpr hle)
                  (by norm_num)
            _ = 2 * (((k + 1 + 1 : ℕ) : ℝ))⁻¹ := mul_comm _ _
    exact Real.not_summable_natCast_inv hharm
  rw [bouthat2023DivergenceConst_def, eq_top_iff]
  calc ∞ = ENNReal.ofReal (w 0) * ∞ :=
        (ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hw 0)).ne').symm
    _ = ENNReal.ofReal (w 0) * ∑' j : ℕ,
          (if 0 ≤ j then (ENNReal.ofReal (∑ k ∈ Finset.Iic j, w k))⁻¹ else 0) := by
        simp [htsum_top]
    _ ≤ ⨆ n : ℕ, ENNReal.ofReal (w n) * ∑' j : ℕ,
          (if n ≤ j then (ENNReal.ofReal (∑ k ∈ Finset.Iic j, w k))⁻¹ else 0) :=
        le_iSup (fun n ↦ ENNReal.ofReal (w n) * ∑' j : ℕ,
          if n ≤ j then (ENNReal.ofReal (∑ k ∈ Finset.Iic j, w k))⁻¹ else 0) 0

/-- Second sharp repair: if `w : ℕ → ℝ` is positive and `(w_{n+1}⁻¹ - w_n⁻¹) ∑_{k ≤ n} w_k` is
eventually bounded below by `δ > 0`, then `w` is eventually decreasing, hence bounded above, and
`bouthat2023DivergenceConst w = ∞`. -/
theorem prop_infty_of_liminf_pos {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hlim : ∃ δ > 0, ∀ᶠ n in atTop,
      δ ≤ (1 / w (n + 1) - 1 / w n) * ∑ k ∈ Finset.Iic n, w k) :
    bouthat2023DivergenceConst w = ∞ := by
  obtain ⟨δ, hδ, hev⟩ := hlim
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hdec (n : ℕ) (hn : N ≤ n) : w (n + 1) ≤ w n := by
    have hbd := hN n hn
    have hS_pos : 0 < ∑ k ∈ Finset.Iic n, w k :=
      Finset.sum_pos (fun k _ ↦ hw k) Finset.nonempty_Iic
    have hsub_pos : 0 < 1 / w (n + 1) - 1 / w n := by
      by_contra! hle
      have hnonpos : (1 / w (n + 1) - 1 / w n) * ∑ k ∈ Finset.Iic n, w k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hS_pos.le
      linarith
    have hlt_inv : 1 / w n < 1 / w (n + 1) := sub_pos.mp hsub_pos
    exact ((one_div_lt_one_div (hw n) (hw (n + 1))).mp hlt_inv).le
  have htail (d : ℕ) : w (N + d) ≤ w N := by
    induction d with
    | zero => simp
    | succ d ih =>
        have hstep := hdec (N + d) (Nat.le_add_right N d)
        have heq : N + (d + 1) = N + d + 1 := by omega
        rw [heq]
        exact hstep.trans ih
  have hbdd : BddAbove (Set.range w) := by
    refine ⟨max (w N) ((Finset.Iic N).sup' Finset.nonempty_Iic w), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ≤ N
    · exact le_max_of_le_right (Finset.le_sup' w (Finset.mem_Iic.mpr hn))
    · have hge : N ≤ n := le_of_not_ge hn
      have hrew : n = N + (n - N) := (Nat.add_sub_of_le hge).symm
      rw [hrew]
      exact le_max_of_le_left (htail (n - N))
  exact prop_infty_of_bddAbove hw hbdd

/-- Third sharp repair: if `1 < p`, `w : ℕ → ℝ` is positive, and `reducedLocalExpr w p n → 0`
as `n → ∞`, then `bouthat2023DivergenceConst w = ∞`. -/
theorem prop_infty_of_tendsto_zero {p : ℝ} (hp1 : 1 < p) {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) (htend : Tendsto (reducedLocalExpr w p) atTop (𝓝 0)) :
    bouthat2023DivergenceConst w = ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hε : 0 < (p - 1) / (2 * p) := div_pos (sub_pos.mpr hp1) (by positivity)
  have hev := (tendsto_order.mp htend).2 ((p - 1) / (2 * p)) hε
  refine prop_infty_of_liminf_pos hw ⟨(p - 1) / 2, half_pos (sub_pos.mpr hp1), ?_⟩
  filter_upwards [hev] with n hn
  rw [reducedLocalExpr_def] at hn
  have hm := mul_lt_mul_of_pos_left hn hp0
  have hsimpL : p * ((1 / p) * (1 / w n - 1 / w (n + 1)) * (∑ k ∈ Finset.Iic n, w k) +
      (1 - 1 / p)) =
      (1 / w n - 1 / w (n + 1)) * (∑ k ∈ Finset.Iic n, w k) + (p - 1) := by
    field_simp [hp0.ne']
  have hsimpR : p * ((p - 1) / (2 * p)) = (p - 1) / 2 := by
    field_simp [hp0.ne']
  rw [hsimpL, hsimpR] at hm
  linarith [show (1 / w (n + 1) - 1 / w n) * ∑ k ∈ Finset.Iic n, w k =
    -((1 / w n - 1 / w (n + 1)) * ∑ k ∈ Finset.Iic n, w k) by ring]

/-- General-partition measure-level statement of the first sharp repair: for any measure space
`(X, μ)`, any sequence of sets `X_set : ℕ → Set X`, `1 < p < ∞`, and
`0 < weightSeq μ X_set m p k < ∞`, if `k ↦ (weightSeq μ X_set m p k).toReal` is bounded above, then
both `bouthat2023DivergenceConst` and `vincentSohaniConst` equal `∞`. -/
theorem prop_infty_weightSeq_of_bddAbove {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) {X_set : ℕ → Set X} {m : X → 𝕜} {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hw_pos : ∀ k, 0 < weightSeq μ X_set m p k) (hw_top : ∀ k, weightSeq μ X_set m p k ≠ ∞)
    (hbdd : BddAbove (Set.range fun k ↦ (weightSeq μ X_set m p k).toReal)) :
    bouthat2023DivergenceConst (fun k ↦ (weightSeq μ X_set m p k).toReal) = ∞ ∧
      vincentSohaniConst (weightSeq μ X_set m p)
        (fun j ↦ ∑ k ∈ Finset.Iic j, weightSeq μ X_set m p k) p = ∞ := by
  set w : ℕ → ℝ := fun k ↦ (weightSeq μ X_set m p k).toReal
  have hw_real_pos (k : ℕ) : 0 < w k := ENNReal.toReal_pos (hw_pos k).ne' (hw_top k)
  have hw_ofReal : (fun k ↦ ENNReal.ofReal (w k)) = weightSeq μ X_set m p := by
    ext k
    exact ENNReal.ofReal_toReal (hw_top k)
  have hdiv : bouthat2023DivergenceConst w = ∞ := prop_infty_of_bddAbove hw_real_pos hbdd
  refine ⟨hdiv, ?_⟩
  have hiff := (vincentSohaniConst_eq_top_iff_bouthat2023DivergenceConst_eq_top
    hp1 hp_top hw_real_pos).mpr hdiv
  simpa only [hw_ofReal] using hiff

/-- General-partition measure-level statement of the second sharp repair: for any measure space
`(X, μ)`, any sequence of sets `X_set : ℕ → Set X`, `1 < p < ∞`, and
`0 < weightSeq μ X_set m p k < ∞`, if `(w_{n+1}⁻¹ - w_n⁻¹) ∑_{k ≤ n} w_k` is eventually bounded
below by a positive constant, then both `bouthat2023DivergenceConst` and `vincentSohaniConst`
equal `∞`. -/
theorem prop_infty_weightSeq_of_liminf_pos {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) {X_set : ℕ → Set X} {m : X → 𝕜} {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hw_pos : ∀ k, 0 < weightSeq μ X_set m p k) (hw_top : ∀ k, weightSeq μ X_set m p k ≠ ∞)
    (hlim : ∃ δ > 0, ∀ᶠ n in atTop,
      δ ≤ (1 / (weightSeq μ X_set m p (n + 1)).toReal -
            1 / (weightSeq μ X_set m p n).toReal) *
          ∑ k ∈ Finset.Iic n, (weightSeq μ X_set m p k).toReal) :
    bouthat2023DivergenceConst (fun k ↦ (weightSeq μ X_set m p k).toReal) = ∞ ∧
      vincentSohaniConst (weightSeq μ X_set m p)
        (fun j ↦ ∑ k ∈ Finset.Iic j, weightSeq μ X_set m p k) p = ∞ := by
  set w : ℕ → ℝ := fun k ↦ (weightSeq μ X_set m p k).toReal
  have hw_real_pos (k : ℕ) : 0 < w k := ENNReal.toReal_pos (hw_pos k).ne' (hw_top k)
  have hw_ofReal : (fun k ↦ ENNReal.ofReal (w k)) = weightSeq μ X_set m p := by
    ext k
    exact ENNReal.ofReal_toReal (hw_top k)
  have hdiv : bouthat2023DivergenceConst w = ∞ := prop_infty_of_liminf_pos hw_real_pos hlim
  refine ⟨hdiv, ?_⟩
  have hiff := (vincentSohaniConst_eq_top_iff_bouthat2023DivergenceConst_eq_top
    hp1 hp_top hw_real_pos).mpr hdiv
  simpa only [hw_ofReal] using hiff

/-- General-partition measure-level statement of the third sharp repair: for any measure space
`(X, μ)` (in particular `(ℕ, Measure.count)` with an arbitrary partition `X_set`), `1 < p < ∞`,
`0 < weightSeq μ X_set m p k < ∞`, `b ≡ 1`, and cumulative sum weights `M_n = ∑_{k ≤ n} w_k`, if
`localConditionExpr` tends to `0`, then both `bouthat2023DivergenceConst` and `vincentSohaniConst`
equal `∞`. -/
theorem prop_infty_weightSeq_of_localConditionExpr_tendsto_zero {X 𝕜 : Type*} [MeasurableSpace X]
    [RCLike 𝕜] (μ : Measure X) {X_set : ℕ → Set X} {m : X → 𝕜} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hw_pos : ∀ k, 0 < weightSeq μ X_set m p k) (hw_top : ∀ k, weightSeq μ X_set m p k ≠ ∞)
    (htend : Tendsto (localConditionExpr μ X_set 1
      (fun k ↦ ∑ j ∈ Finset.Iic k, weightSeq μ X_set m p j) p p m) atTop (𝓝 0)) :
    bouthat2023DivergenceConst (fun k ↦ (weightSeq μ X_set m p k).toReal) = ∞ ∧
      vincentSohaniConst (weightSeq μ X_set m p)
        (fun j ↦ ∑ k ∈ Finset.Iic j, weightSeq μ X_set m p k) p = ∞ := by
  set w : ℕ → ℝ := fun k ↦ (weightSeq μ X_set m p k).toReal
  have hw_real_pos (k : ℕ) : 0 < w k := ENNReal.toReal_pos (hw_pos k).ne' (hw_top k)
  have hw_ofReal : (fun k ↦ ENNReal.ofReal (w k)) = weightSeq μ X_set m p := by
    ext k
    exact ENNReal.ofReal_toReal (hw_top k)
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hfun : localConditionExpr μ X_set 1
      (fun k ↦ ∑ j ∈ Finset.Iic k, weightSeq μ X_set m p j) p p m =
      reducedLocalExpr w p.toReal := by
    ext n
    exact localConditionExpr_sum_weightSeq_eq_reduced μ hp1 hp_top hw_pos hw_top n
  rw [hfun] at htend
  have hdiv : bouthat2023DivergenceConst w = ∞ := prop_infty_of_tendsto_zero hpr hw_real_pos htend
  refine ⟨hdiv, ?_⟩
  have hiff := (vincentSohaniConst_eq_top_iff_bouthat2023DivergenceConst_eq_top
    hp1 hp_top hw_real_pos).mpr hdiv
  simpa only [hw_ofReal] using hiff

/-- Singleton-partition specialization on `(ℕ, Measure.count)`: if `1 < p < ∞`, `w : ℕ → ℝ` is
positive, and `localConditionExpr` on `{n}` with `b ≡ 1` and cumulative sum weights tends to `0`,
then both `bouthat2023DivergenceConst w` and `vincentSohaniConst` equal `∞`. -/
theorem prop_infty_of_localConditionExpr_tendsto_zero {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (htend : Tendsto (localConditionExpr Measure.count (fun k ↦ ({k} : Set ℕ)) 1
      (fun k ↦ ENNReal.ofReal (∑ j ∈ Finset.Iic k, w j)) p p (fun k ↦ (w k : ℂ)))
      atTop (𝓝 0)) :
    bouthat2023DivergenceConst w = ∞ ∧
      vincentSohaniConst (fun n ↦ ENNReal.ofReal (w n))
        (fun j ↦ ∑ k ∈ Finset.Iic j, ENNReal.ofReal (w k)) p = ∞ := by
  have hw_eq (k : ℕ) :
      weightSeq Measure.count (fun j ↦ ({j} : Set ℕ)) (fun j ↦ (w j : ℂ)) p k =
        ENNReal.ofReal (w k) :=
    weightSeq_count_singleton hp1 hw k
  have hM_eq : (fun k ↦ ENNReal.ofReal (∑ j ∈ Finset.Iic k, w j)) =
      fun k ↦ ∑ j ∈ Finset.Iic k,
        weightSeq Measure.count (fun i ↦ ({i} : Set ℕ)) (fun i ↦ (w i : ℂ)) p j := by
    ext k
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hw j).le]
    exact Finset.sum_congr rfl fun j _ ↦ (hw_eq j).symm
  rw [hM_eq] at htend
  have hres := prop_infty_weightSeq_of_localConditionExpr_tendsto_zero Measure.count hp1 hp_top
    (fun k ↦ by rw [hw_eq k]; exact ENNReal.ofReal_pos.mpr (hw k))
    (fun k ↦ by rw [hw_eq k]; exact ENNReal.ofReal_ne_top) htend
  have htoReal : (fun k ↦ (weightSeq Measure.count (fun j ↦ ({j} : Set ℕ))
        (fun j ↦ (w j : ℂ)) p k).toReal) = w := by
    ext k
    rw [hw_eq k, ENNReal.toReal_ofReal (hw k).le]
  have hw_fun : weightSeq Measure.count (fun j ↦ ({j} : Set ℕ)) (fun j ↦ (w j : ℂ)) p =
      fun k ↦ ENNReal.ofReal (w k) := funext hw_eq
  exact ⟨htoReal ▸ hres.1, hw_fun ▸ hres.2⟩

end Papers.arxiv_2606_24044
