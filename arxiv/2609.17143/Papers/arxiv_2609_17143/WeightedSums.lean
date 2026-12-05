module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuš Kameník, "On certain fine
   properties of sequence spaces" (metadata: "On Certian Fine Properties of Sequence Spaces"),
   arXiv:2609.17143 (2026-09-15; no version suffix supplied), https://arxiv.org/abs/2609.17143.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17143.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Count

/-!
# Weighted Power-Logarithmic Sums and Iterated-Log Series

Formalizes Lemma 5.1(i)–(v), the iterated-logarithmic series
divergence used in Theorem 6.5, and supporting tail criteria from Hanuš Kameník, *On certain fine
properties of sequence spaces* (`arXiv:2609.17143`), under standard Lean axioms. (Discrete
weighted Hardy inequalities live in `Papers/arxiv_2609_17143/DiscreteHardy.lean`.)

## Main declarations

* `Papers.arxiv_2609_17143.powLogTerm`, `powLogTerm_sum_ge_neg_one`,
  `powLogTerm_sum_neg_one_gt_neg_one`, `powLogTerm_sum_neg_one_neg_one`,
  `powLogTerm_tsum_lt_neg_one`, `powLogTerm_tsum_neg_one_lt_neg_one`: partial-sum and tail
  asymptotics for `k^λ (1 + log k)^τ`.
* `powLogTerm_tsum_lt_top`, `powLogTerm_tsum_eq_top`: convergence/divergence dichotomy for
  `∑ k^λ (1 + log k)^τ`.
* `iteratedLogTerm`, `powLogTerm_iterated_log_diverge`, `iteratedLog_tsum_eq_top_of_ge_neg_one`,
  `iteratedLog_tsum_lt_top_of_lt_neg_one`: iterated-logarithmic series convergence/divergence.

## Source correspondence

* Section 5 (`body.tex:459-603`): Lemma 5.1(i)–(v)
  (`powLogTerm_sum_*`, `powLogTerm_tsum_*`).
* Section 5 and Section 6 (`body.tex:725, 778, 926-937, 1161`): convergence/divergence criteria
  (`powLogTerm_tsum_lt_top`, `powLogTerm_tsum_eq_top`, `iteratedLog_tsum_*`).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2609_17143

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Elementary logarithm and power-logarithmic term helpers -/

/-- Lower bound `1 ≤ 1 + log x` for `x ≥ 1`. -/
theorem one_add_log_ge_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ 1 + Real.log x :=
  le_add_of_nonneg_right (Real.log_nonneg hx)

/-- Strict positivity `0 < 1 + log x` for `x ≥ 1`. -/
theorem one_add_log_pos {x : ℝ} (hx : 1 ≤ x) : 0 < 1 + Real.log x :=
  lt_of_lt_of_le zero_lt_one (one_add_log_ge_one hx)

/-- Lower bound `1 ≤ 1 + log (k + 1)` for `k : ℕ`. -/
theorem one_add_log_nat_ge_one (k : ℕ) : 1 ≤ 1 + Real.log ((k : ℝ) + 1) :=
  one_add_log_ge_one (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Strict positivity `0 < 1 + log (k + 1)` for `k : ℕ`. -/
theorem one_add_log_nat_pos (k : ℕ) : 0 < 1 + Real.log ((k : ℝ) + 1) :=
  one_add_log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Lower bound `1 ≤ 1 + log (1 + log x)` for `x ≥ 1`. -/
theorem one_add_log_one_add_log_ge_one {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ 1 + Real.log (1 + Real.log x) := one_add_log_ge_one (one_add_log_ge_one hx)

/-- Strict positivity `0 < 1 + log (1 + log x)` for `x ≥ 1`. -/
theorem one_add_log_one_add_log_pos {x : ℝ} (hx : 1 ≤ x) : 0 < 1 + Real.log (1 + Real.log x) :=
  lt_of_lt_of_le zero_lt_one (one_add_log_one_add_log_ge_one hx)

/-- Lower bound `1 ≤ 1 + log (1 + log (k + 1))` for `k : ℕ`. -/
theorem one_add_log_one_add_log_nat_ge_one (k : ℕ) :
    1 ≤ 1 + Real.log (1 + Real.log ((k : ℝ) + 1)) :=
  one_add_log_one_add_log_ge_one (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma tendsto_one_add_log_nat :
    Tendsto (fun n : ℕ ↦ 1 + Real.log (n : ℝ)) atTop atTop :=
  ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop
private lemma tendsto_one_add_log_one_add_log_nat :
    Tendsto (fun n : ℕ ↦ 1 + Real.log (1 + Real.log (n : ℝ))) atTop atTop :=
  (tendsto_const_nhds (x := (1 : ℝ))).add_atTop
    (Real.tendsto_log_atTop.comp tendsto_one_add_log_nat)
private lemma tendsto_rpow_div_const_zero {f : ℕ → ℝ} {p c : ℝ} (hp : p < 0)
    (hf : Tendsto f atTop atTop) : Tendsto (fun n : ℕ ↦ (f n) ^ p / c) atTop (𝓝 0) := by
  simpa [zero_div] using ((show Tendsto (fun x : ℝ ↦ x ^ p) atTop (𝓝 0) by
    simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.2 hp)).comp hf).div_const c

/-- Power-logarithmic weight `k^λ (1 + log k)^τ` at `1`-based index `k ≥ 1` (`0` at `k = 0`). -/
def powLogTerm (lam tau : ℝ) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then 0 else ENNReal.ofReal ((k : ℝ) ^ lam * (1 + Real.log (k : ℝ)) ^ tau)
theorem powLogTerm_def (lam tau : ℝ) : powLogTerm lam tau = fun k : ℕ ↦
    if k = 0 then 0 else ENNReal.ofReal ((k : ℝ) ^ lam * (1 + Real.log (k : ℝ)) ^ tau) := (rfl)
@[simp, grind =] theorem powLogTerm_apply (lam tau : ℝ) (k : ℕ) : powLogTerm lam tau k =
    if k = 0 then 0 else ENNReal.ofReal ((k : ℝ) ^ lam * (1 + Real.log (k : ℝ)) ^ tau) := (rfl)
/-- Value of `powLogTerm lam tau` at `k = 0`. -/
theorem powLogTerm_zero (lam tau : ℝ) : powLogTerm lam tau 0 = 0 := by simp
/-- Explicit formula for `powLogTerm lam tau k` when `k ≥ 1`. -/
theorem powLogTerm_of_pos (lam tau : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    powLogTerm lam tau k = ENNReal.ofReal ((k : ℝ) ^ lam * (1 + Real.log (k : ℝ)) ^ tau) := by
  simp [Nat.ne_of_gt hk]
/-- Value of `powLogTerm lam tau` at `k = 1` is `1`. -/
theorem powLogTerm_one (lam tau : ℝ) : powLogTerm lam tau 1 = 1 := by
  rw [powLogTerm_of_pos lam tau le_rfl]; simp
/-- Every `powLogTerm lam tau k` is finite (`≠ ∞`). -/
theorem powLogTerm_ne_top (lam tau : ℝ) (k : ℕ) : powLogTerm lam tau k ≠ ∞ := by
  by_cases hk : k = 0 <;> simp [powLogTerm_apply, hk]

/-- Strict positivity of `powLogTerm lam tau k` for `k ≥ 1`. -/
theorem powLogTerm_pos (lam tau : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < powLogTerm lam tau k := by
  rw [powLogTerm_of_pos lam tau hk, ENNReal.ofReal_pos]
  exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hk) _)
    (Real.rpow_pos_of_pos (one_add_log_pos (Nat.one_le_cast.2 hk)) _)

/-- Multiplicativity of `powLogTerm` in its power and logarithmic exponents. -/
theorem powLogTerm_mul (lam₁ lam₂ tau₁ tau₂ : ℝ) (k : ℕ) :
    powLogTerm (lam₁ + lam₂) (tau₁ + tau₂) k =
      powLogTerm lam₁ tau₁ k * powLogTerm lam₂ tau₂ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  rw [powLogTerm_of_pos _ _ hk, powLogTerm_of_pos _ _ hk, powLogTerm_of_pos _ _ hk,
    ← ENNReal.ofReal_mul (by positivity), Real.rpow_add (Nat.cast_pos.2 hk),
    Real.rpow_add (one_add_log_pos (Nat.one_le_cast.2 hk))]; ring_nf

/-- Real power law `(powLogTerm lam tau k) ^ r = powLogTerm (lam * r) (tau * r) k` for `k ≥ 1`. -/
theorem powLogTerm_rpow (lam tau r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (powLogTerm lam tau k) ^ r = powLogTerm (lam * r) (tau * r) k := by
  have hkx : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hlog := one_add_log_pos (Nat.one_le_cast.2 hk)
  rw [powLogTerm_of_pos _ _ hk, powLogTerm_of_pos _ _ hk, ENNReal.ofReal_rpow_of_pos
      (mul_pos (Real.rpow_pos_of_pos hkx _) (Real.rpow_pos_of_pos hlog _)),
    Real.mul_rpow (Real.rpow_nonneg hkx.le _) (Real.rpow_nonneg hlog.le _),
    ← Real.rpow_mul hkx.le, ← Real.rpow_mul hlog.le]

/-- Non-negative real power law for `powLogTerm lam tau k`. -/
theorem powLogTerm_rpow_of_nonneg (lam tau : ℝ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (powLogTerm lam tau k) ^ r = if r = 0 then 1 else powLogTerm (lam * r) (tau * r) k := by
  split_ifs with hr0; · simp [hr0]
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp [lt_of_le_of_ne hr (Ne.symm hr0)]
  exact powLogTerm_rpow lam tau r hk

/-- Expresses `lzWeight p q α k` as `powLogTerm ((p⁻¹).toReal - (q⁻¹).toReal) α (k + 1)`. -/
theorem lzWeight_eq_powLogTerm (p q : ℝ≥0∞) (α : ℝ) (k : ℕ) :
    lzWeight p q α k = powLogTerm ((p⁻¹).toReal - (q⁻¹).toReal) α (k + 1) := by
  rw [lzWeight_apply, powLogTerm_of_pos _ _ (Nat.succ_pos k)]; push_cast; rfl

/-- Reindexes partial sums of `powLogTerm lam tau` from `[1, n + 1]` to `Finset.range (n + 1)`. -/
theorem sum_Icc_one_succ_powLogTerm (lam tau : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), powLogTerm lam tau k) =
      ∑ k ∈ Finset.range (n + 1), powLogTerm lam tau (k + 1) := by induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- Reindexes tail series of `powLogTerm lam tau` from `n + 1 ≤ k` to `n ≤ k`. -/
theorem tsum_ge_succ_powLogTerm (lam tau : ℝ) (n : ℕ) :
    (∑' k : ℕ, if n + 1 ≤ k then powLogTerm lam tau k else 0) =
      ∑' k : ℕ, if n ≤ k then powLogTerm lam tau (k + 1) else 0 := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]; simp

/-! ### Asymptotic cutoff helpers for `SeqLe` and `SeqApprox` -/

/-- Eventual domination `u n ≤ C * v n` for `n ≥ n₀` yields `SeqLe u v` given finite nonzero
head bounds on `[1, n₀)`. -/
theorem seqLe_of_eventually {u v : ℕ → ℝ≥0∞} {n₀ : ℕ}
    (hfin : ∀ n ∈ Finset.Ico 1 n₀, u n ≠ ∞ ∧ v n ≠ 0)
    (htail : ∃ C : ℝ≥0, 0 < C ∧ ∀ n : ℕ, n₀ ≤ n → u n ≤ (C : ℝ≥0∞) * v n) : SeqLe u v := by
  rw [seqLe_iff]; obtain ⟨C, hC, hC_le⟩ := htail
  let g : ℕ → ℝ≥0 := fun n ↦ if v n = ∞ then 1 else (u n).toNNReal / (v n).toNNReal
  let M : ℝ≥0 := max C (1 + (Finset.Ico 1 n₀).sup g)
  have hM : 0 < M := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨M, hM, fun n hn ↦ ?_⟩; by_cases hn₀ : n₀ ≤ n
  · exact (hC_le n hn₀).trans
      (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 (le_max_left _ _)) zero_le)
  have hmem := Finset.mem_Ico.2 ⟨hn, lt_of_not_ge hn₀⟩; obtain ⟨hu_top, hv_ne0⟩ := hfin n hmem
  by_cases hv_top : v n = ∞; · simp [hv_top, ENNReal.mul_top (ENNReal.coe_pos.2 hM).ne']
  have hg : g n ≤ M := (Finset.le_sup hmem).trans (le_add_self.trans (le_max_right C _))
  simp only [g, hv_top, ↓reduceIte] at hg
  rw [← ENNReal.coe_toNNReal hu_top, ← ENNReal.coe_toNNReal hv_top, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe]
  exact (div_mul_cancel₀ _ (ENNReal.toNNReal_pos hv_ne0 hv_top).ne').symm.trans_le
    (mul_le_mul_of_nonneg_right hg zero_le)

/-- Eventual two-sided domination `c * v n ≤ u n ≤ C * v n` for `n ≥ n₀` yields `SeqApprox u v`
given finite positive head bounds on `[1, n₀)`. -/
theorem seqApprox_of_eventually {u v : ℕ → ℝ≥0∞} {n₀ : ℕ}
    (hfin : ∀ n ∈ Finset.Ico 1 n₀, u n ≠ ∞ ∧ u n ≠ 0 ∧ v n ≠ ∞ ∧ v n ≠ 0)
    (htail : ∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, n₀ ≤ n → (c : ℝ≥0∞) * v n ≤ u n ∧ u n ≤ (C : ℝ≥0∞) * v n) : SeqApprox u v := by
  rw [seqApprox_iff]; obtain ⟨c, C, hc, hC, hbound⟩ := htail
  refine ⟨seqLe_of_eventually (fun n hn ↦ ⟨(hfin n hn).1, (hfin n hn).2.2.2⟩)
      ⟨C, hC, fun n hn ↦ (hbound n hn).2⟩,
    seqLe_of_eventually (fun n hn ↦ ⟨(hfin n hn).2.2.1, (hfin n hn).2.1⟩)
      ⟨c⁻¹, inv_pos.2 hc, fun n hn ↦ ?_⟩⟩
  have h := mul_le_mul_of_nonneg_left (hbound n hn).1 (zero_le (a := ((c⁻¹ : ℝ≥0) : ℝ≥0∞)))
  rwa [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hc.ne', ENNReal.coe_one, one_mul] at h

/-! ### Telescoping, MVT unit-interval bounds, and `powLogReal` calculus -/

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a b, (f (k + 1) - f k) = f (b + 1) - f a := by induction b with
  | zero => rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | _
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]; ring
private lemma sum_Icc_sub_pred (f : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a b, (f k - f (k - 1)) = f b - f (a - 1) := by induction b with
  | zero => rcases (by omega : a = 1) with rfl; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | _
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.add_sub_cancel, sub_self]
    · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), Nat.add_sub_cancel]; ring
private lemma mvt_unit_slope {G f : ℝ → ℝ} {N₀ : ℕ}
    (hderiv : ∀ x : ℝ, (N₀ : ℝ) ≤ x → HasDerivAt G (f x) x) {k : ℕ} (hk : N₀ ≤ k) :
    ∃ ξ ∈ Ioo (k : ℝ) (k + 1), G (k + 1) - G k = f ξ := by
  have hkN : (N₀ : ℝ) ≤ k := Nat.cast_le.2 hk
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope G f (by linarith : (k : ℝ) < k + 1)
    (fun x hx ↦ (hderiv x (hkN.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (hkN.trans hx.1.le))
  exact ⟨ξ, hξ, by rw [show (k : ℝ) + 1 - k = 1 by ring, div_one] at hs; exact hs.symm⟩
private lemma mvt_unit_of_anti {G f : ℝ → ℝ} {N₀ : ℕ} (hanti : AntitoneOn f (Ici (N₀ : ℝ)))
    (hderiv : ∀ x : ℝ, (N₀ : ℝ) ≤ x → HasDerivAt G (f x) x) {k : ℕ} (hk : N₀ ≤ k) :
    f (k + 1) ≤ G (k + 1) - G k ∧ G (k + 1) - G k ≤ f k := by
  obtain ⟨ξ, hξ, hs⟩ := mvt_unit_slope hderiv hk; have hkN : (N₀ : ℝ) ≤ k := Nat.cast_le.2 hk
  exact ⟨(hanti (hkN.trans hξ.1.le) (hkN.trans (by linarith)) hξ.2.le).trans_eq hs.symm,
    hs.trans_le (hanti hkN (hkN.trans hξ.1.le) hξ.1.le)⟩

private lemma sum_Icc_anti_mvt {G f : ℝ → ℝ} {N₀ : ℕ} (hanti : AntitoneOn f (Ici (N₀ : ℝ)))
    (hderiv : ∀ x : ℝ, (N₀ : ℝ) ≤ x → HasDerivAt G (f x) x) :
    (∀ {a b : ℕ}, N₀ ≤ a → a ≤ b + 1 → G (b + 1 : ℕ) - G a ≤ ∑ k ∈ Finset.Icc a b, f k) ∧
    (∀ {a b : ℕ}, N₀ + 1 ≤ a → a ≤ b + 1 → ∑ k ∈ Finset.Icc a b, f k ≤ G b - G (a - 1 : ℕ)) := by
  have hmvt (k : ℕ) (hk : N₀ ≤ k) :
      f (k + 1 : ℕ) ≤ G (k + 1 : ℕ) - G k ∧ G (k + 1 : ℕ) - G k ≤ f k := by
    simpa [Nat.cast_add, Nat.cast_one] using mvt_unit_of_anti hanti hderiv hk
  refine ⟨fun {a b} ha hab ↦ ?_, fun {a b} ha hab ↦ ?_⟩
  · refine le_trans ?_
      (Finset.sum_le_sum fun k hk ↦ (hmvt k (ha.trans (Finset.mem_Icc.1 hk).1)).2)
    simpa [Nat.cast_add, Nat.cast_one] using (sum_Icc_sub_succ (fun k : ℕ ↦ G k) hab).ge
  · exact (Finset.sum_le_sum fun k hk ↦ by
      have hka := (Finset.mem_Icc.1 hk).1
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using (hmvt (k - 1) (by omega)).1).trans_eq
      (by simpa using sum_Icc_sub_pred (fun k : ℕ ↦ G k) (by omega) hab)

private lemma tsum_tail_ofReal_anti_mvt {G f : ℝ → ℝ} {N₀ : ℕ}
    (hanti : AntitoneOn f (Ici (N₀ : ℝ))) (hfpos : ∀ x : ℝ, (N₀ : ℝ) ≤ x → 0 ≤ f x)
    (hderiv : ∀ x : ℝ, (N₀ : ℝ) ≤ x → HasDerivAt G (f x) x)
    (hGt0 : Tendsto (fun M : ℕ ↦ G M) atTop (𝓝 0)) {n : ℕ} (hn : N₀ + 1 ≤ n) :
    ENNReal.ofReal (-G n) ≤ (∑' k : ℕ, if n ≤ k then ENNReal.ofReal (f k) else 0) ∧
      (∑' k : ℕ, if n ≤ k then ENNReal.ofReal (f k) else 0) ≤
        ENNReal.ofReal (-G (n - 1 : ℕ)) := by
  obtain ⟨hlow_sum, hup_sum⟩ := sum_Icc_anti_mvt hanti hderiv
  have hGmono : MonotoneOn G (Ici (N₀ : ℝ)) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [(hderiv x (interior_subset hx)).deriv]; exact hfpos x (interior_subset hx)
  have hG0 {a : ℕ} (ha : N₀ ≤ a) : G a ≤ 0 := ge_of_tendsto hGt0 (eventually_atTop.2
    ⟨a, fun _ hM ↦ hGmono (Nat.cast_le.2 ha) (Nat.cast_le.2 (ha.trans hM)) (Nat.cast_le.2 hM)⟩)
  refine ⟨le_of_tendsto ((show -G n = 0 - G n by ring) ▸ ENNReal.tendsto_ofReal
      ((hGt0.comp (tendsto_add_atTop_nat 1)).sub_const (G n))) (eventually_atTop.2 ⟨n, fun M hMn ↦
      (ENNReal.ofReal_le_ofReal (hlow_sum (by omega) (by omega))).trans (by
        rw [ENNReal.ofReal_sum_of_nonneg (f := fun k : ℕ ↦ f k) fun k hk ↦
          hfpos k (Nat.cast_le.2 (by have := (Finset.mem_Icc.1 hk).1; omega))]
        exact (Finset.sum_congr rfl fun k hk ↦ (ite_eq_left_iff.2 fun h ↦
          absurd (Finset.mem_Icc.1 hk).1 h).symm).trans_le (sum_le_tsum (Finset.Icc n M)))⟩),
    ENNReal.tsum_eq_iSup_nat ▸ iSup_le fun M ↦ ?_⟩; by_cases hMn : M ≤ n
  · rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.2 fun h ↦ by
      have := Finset.mem_range.1 hk; omega]; exact zero_le
  have hfilt : (Finset.range M).filter (fun k ↦ n ≤ k) = Finset.Icc n (M - 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [← Finset.sum_filter, hfilt, ← ENNReal.ofReal_sum_of_nonneg (f := fun k : ℕ ↦ f k) fun k hk ↦
    hfpos k (Nat.cast_le.2 (by have := (Finset.mem_Icc.1 hk).1; omega))]
  exact ENNReal.ofReal_le_ofReal (by
    linarith [hup_sum hn (by omega : n ≤ (M - 1) + 1), hG0 (by omega : N₀ ≤ M - 1)])

private def powLogReal (lam tau x : ℝ) : ℝ := x ^ lam * (1 + Real.log x) ^ tau
private lemma powLogTerm_of_pos_real (lam tau : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    powLogTerm lam tau k = ENNReal.ofReal (powLogReal lam tau k) := powLogTerm_of_pos lam tau hk
private lemma powLogReal_pos (lam tau : ℝ) {x : ℝ} (hx : 1 ≤ x) : 0 < powLogReal lam tau x :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (one_add_log_pos hx) _)
private lemma powLogReal_mul_rpow (a b tau : ℝ) {x : ℝ} (hx : 0 < x) :
    powLogReal (a + b) tau x = powLogReal a tau x * x ^ b := by
  simp only [powLogReal, Real.rpow_add hx]; ring

private lemma hasDerivAt_powLogReal (lam tau : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (powLogReal lam tau)
      (x ^ (lam - 1) * (1 + Real.log x) ^ (tau - 1) * (lam * (1 + Real.log x) + tau)) x := by
  have hx0 : x ≠ 0 := by linarith
  have hlog : HasDerivAt (fun t : ℝ ↦ 1 + Real.log t) x⁻¹ x := by
    simpa using (Real.hasDerivAt_log hx0).const_add 1
  refine ((Real.hasDerivAt_rpow_const (Or.inl hx0) (p := lam)).mul
    (hlog.rpow_const (Or.inl (one_add_log_pos hx).ne') (p := tau))).congr_deriv ?_
  rw [show x ^ lam = x ^ (lam - 1) * x by rw [← Real.rpow_add_one hx0]; ring_nf,
    show (1 + Real.log x) ^ tau = (1 + Real.log x) ^ (tau - 1) * (1 + Real.log x) by
      rw [← Real.rpow_add_one (one_add_log_pos hx).ne']; ring_nf]; field_simp [hx0]

private lemma powLogReal_deriv_bound (α β : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ContinuousOn (powLogReal α β) (Ici (N : ℝ)) ∧
      DifferentiableOn ℝ (powLogReal α β) (interior (Ici (N : ℝ))) ∧
      ∀ x ∈ interior (Ici (N : ℝ)),
        (0 < α → 0 ≤ deriv (powLogReal α β) x) ∧ (α < 0 → deriv (powLogReal α β) x ≤ 0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (Real.exp (max 1 (-β / α) - 1)))
  have hN1 : 1 ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  refine ⟨N, hN1, fun x hx ↦ (hasDerivAt_powLogReal α β
      ((Nat.one_le_cast.2 hN1).trans hx)).continuousAt.continuousWithinAt,
    fun x hx ↦ (hasDerivAt_powLogReal α β ((Nat.one_le_cast.2 hN1).trans
      (interior_subset hx))).differentiableAt.differentiableWithinAt, fun x hx ↦ ?_⟩
  rw [interior_Ici] at hx; have hx1 : 1 ≤ x := (Nat.one_le_cast.2 hN1).trans hx.le
  have hlog : -β / α ≤ 1 + Real.log x := by
    linarith [(Real.log_exp _).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hN)),
      Real.log_le_log (by positivity : (0 : ℝ) < N) hx.le, le_max_right (1 : ℝ) (-β / α)]
  rw [(hasDerivAt_powLogReal α β hx1).deriv]
  have hpos : 0 ≤ x ^ (α - 1) * (1 + Real.log x) ^ (β - 1) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (one_add_log_pos hx1).le _)
  exact ⟨fun hα ↦ mul_nonneg hpos (by nlinarith [div_mul_cancel₀ (-β) hα.ne']),
    fun hα ↦ mul_nonpos_of_nonneg_of_nonpos hpos (by nlinarith [div_mul_cancel₀ (-β) hα.ne])⟩

private lemma powLogReal_mono_nat {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ ⦃j k : ℕ⦄, N ≤ j → j ≤ k → powLogReal α β j ≤ powLogReal α β k := by
  obtain ⟨N, hN1, hc, hd, hs⟩ := powLogReal_deriv_bound α β
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (N : ℝ)) hc hd fun x hx ↦ (hs x hx).1 hα
  exact ⟨N, hN1, fun j k hNj hjk ↦ hm (mem_Ici.2 (Nat.cast_le.2 hNj))
    (mem_Ici.2 (Nat.cast_le.2 (hNj.trans hjk))) (Nat.cast_le.2 hjk)⟩
private lemma powLogReal_anti_eventually {α : ℝ} (hα : α < 0) (β : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ AntitoneOn (powLogReal α β) (Ici (N : ℝ)) := by
  obtain ⟨N, hN1, hc, hd, hs⟩ := powLogReal_deriv_bound α β
  exact ⟨N, hN1, antitoneOn_of_deriv_nonpos (convex_Ici (N : ℝ)) hc hd fun x hx ↦ (hs x hx).2 hα⟩
private lemma powLogReal_anti_nat {α : ℝ} (hα : α < 0) (β : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ ⦃j k : ℕ⦄, N ≤ j → j ≤ k → powLogReal α β k ≤ powLogReal α β j := by
  obtain ⟨N, hN1, ha⟩ := powLogReal_anti_eventually hα β
  exact ⟨N, hN1, fun j k hNj hjk ↦ ha (mem_Ici.2 (Nat.cast_le.2 hNj))
    (mem_Ici.2 (Nat.cast_le.2 (hNj.trans hjk))) (Nat.cast_le.2 hjk)⟩
private lemma powLogReal_antitoneOn_Ici_one {lam tau : ℝ} (hlam : lam ≤ 0) (htau : tau ≤ 0) :
    AntitoneOn (powLogReal lam tau) (Ici 1) := fun x hx y hy hxy ↦
  mul_le_mul (Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ici.1 hx]) hxy hlam)
    (Real.rpow_le_rpow_of_nonpos (one_add_log_pos hx)
      (add_le_add_right (Real.log_le_log (by linarith [mem_Ici.1 hx]) hxy) 1) htau)
    (Real.rpow_nonneg (one_add_log_pos hy).le _) (Real.rpow_nonneg (by linarith [mem_Ici.1 hx]) _)

/-- Eventual monotonicity of `powLogTerm α β` on `ℕ` when `α > 0`. -/
theorem powLogTerm_eventually_mono {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ ⦃j k : ℕ⦄, N ≤ j → j ≤ k → powLogTerm α β j ≤ powLogTerm α β k := by
  obtain ⟨N, hN1, h⟩ := powLogReal_mono_nat hα β; exact ⟨N, hN1, fun j k hNj hjk ↦ by
    rw [powLogTerm_of_pos_real _ _ (hN1.trans hNj),
      powLogTerm_of_pos_real _ _ (hN1.trans (hNj.trans hjk))]
    exact ENNReal.ofReal_le_ofReal (h hNj hjk)⟩

/-- Eventual antitonicity of `powLogTerm α β` on `ℕ` when `α < 0`. -/
theorem powLogTerm_eventually_anti {α : ℝ} (hα : α < 0) (β : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ ⦃j k : ℕ⦄, N ≤ j → j ≤ k → powLogTerm α β k ≤ powLogTerm α β j := by
  obtain ⟨N, hN1, h⟩ := powLogReal_anti_nat hα β; exact ⟨N, hN1, fun j k hNj hjk ↦ by
    rw [powLogTerm_of_pos_real _ _ (hN1.trans hNj),
      powLogTerm_of_pos_real _ _ (hN1.trans (hNj.trans hjk))]
    exact ENNReal.ofReal_le_ofReal (h hNj hjk)⟩

private lemma tendsto_powLogReal_atTop_of_pos {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Tendsto (powLogReal α β) atTop atTop := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop |β| (half_pos hα)).bound zero_lt_one
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (half_pos hα)).const_mul_atTop
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-|β|)))
  filter_upwards [eventually_ge_atTop (Real.exp 1), hsmall] with x hx hb
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx; have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hb
  have hβ : (2 : ℝ) ^ (-|β|) * x ^ (-(α / 2)) ≤ (1 + Real.log x) ^ β := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_add_log_ge_one hx1) (neg_abs_le _))
    rw [Real.rpow_neg (one_add_log_pos hx1).le, Real.rpow_neg zero_le_two,
      Real.rpow_neg hx0.le, ← mul_inv]
    exact inv_anti₀ (Real.rpow_pos_of_pos (one_add_log_pos hx1) _)
      ((Real.rpow_le_rpow (one_add_log_pos hx1).le (by linarith) (abs_nonneg _)).trans
        ((Real.mul_rpow (by norm_num) (by linarith)).trans_le
          (mul_le_mul_of_nonneg_left hb (by positivity))))
  exact (mul_le_mul_of_nonneg_left hβ (Real.rpow_nonneg hx0.le α)).trans_eq' (by
    rw [mul_left_comm, ← Real.rpow_add hx0]; ring_nf)

/-! ### Power sums and Lemma 5.1(i)–(v) -/

private lemma sum_Icc_one_split (f : ℕ → ℝ) {N n : ℕ} (h1 : 1 ≤ N) (hN : N ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, f k = (∑ k ∈ Finset.Ico 1 N, f k) + ∑ k ∈ Finset.Icc N n, f k := by
  rw [← Finset.Ico_succ_right_eq_Icc 1 n, ← Finset.Ico_succ_right_eq_Icc N n]
  exact (Finset.sum_Ico_consecutive f h1 (Nat.le_succ_of_le hN)).symm
private lemma sum_Icc_powLogTerm_eq_ofReal (lam tau : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, powLogTerm lam tau k =
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 n, powLogReal lam tau k) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun k hk ↦
    (powLogReal_pos lam tau (Nat.one_le_cast.2 (Finset.mem_Icc.1 hk).1)).le]
  exact Finset.sum_congr rfl fun k hk ↦ powLogTerm_of_pos_real _ _ (Finset.mem_Icc.1 hk).1

private lemma seqApprox_of_eventually_ofReal {u : ℕ → ℝ≥0∞} {vR : ℕ → ℝ} {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hfin : ∀ n ∈ Finset.Ico 1 n₀, u n ≠ ∞ ∧ u n ≠ 0 ∧ 0 < vR n)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (htail : ∀ n : ℕ, n₀ ≤ n →
      ENNReal.ofReal (c * vR n) ≤ u n ∧ u n ≤ ENNReal.ofReal (C * vR n) ∧ 0 ≤ vR n) :
    SeqApprox u (fun n ↦ if n = 0 then 0 else ENNReal.ofReal (vR n)) := by
  refine seqApprox_of_eventually (n₀ := n₀) (fun n hn ↦ ?_)
    ⟨⟨c, hc.le⟩, ⟨C, hC.le⟩, hc, hC, fun n hn ↦ ?_⟩
  · have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.1 hn).1; omega
    obtain ⟨hu1, hu2, hv⟩ := hfin n hn; exact ⟨hu1, hu2, by simp [hn0], by simp [hn0, hv]⟩
  · simp only [show n ≠ 0 by omega, ↓reduceIte]
    have hmul (r : ℝ≥0) : (r : ℝ≥0∞) * ENNReal.ofReal (vR n) = ENNReal.ofReal (r * vR n) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg r)]
    rw [hmul ⟨c, hc.le⟩, hmul ⟨C, hC.le⟩]; exact ⟨(htail n hn).1, (htail n hn).2.1⟩

private lemma sum_Icc_powLogTerm_seqApprox {lam tau a b : ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (htail : ∀ n : ℕ, n₀ ≤ n →
      c * powLogReal a b n ≤ (∑ k ∈ Finset.Icc 1 n, powLogReal lam tau k) ∧
      (∑ k ∈ Finset.Icc 1 n, powLogReal lam tau k) ≤ C * powLogReal a b n) :
    SeqApprox (fun n ↦ ∑ k ∈ Finset.Icc 1 n, powLogTerm lam tau k) (powLogTerm a b) :=
  seqApprox_of_eventually_ofReal hn₀ (fun n hn ↦ ⟨(ENNReal.sum_lt_top.2 fun k _ ↦
      lt_top_iff_ne_top.2 (powLogTerm_ne_top _ _ k)).ne,
    ((powLogTerm_pos lam tau le_rfl).trans_le (Finset.single_le_sum (fun _ _ ↦ zero_le)
      (Finset.mem_Icc.2 ⟨le_rfl, (Finset.mem_Ico.1 hn).1⟩))).ne',
    powLogReal_pos a b (Nat.one_le_cast.2 (Finset.mem_Ico.1 hn).1)⟩) hc hC fun n hn ↦ by
    rw [sum_Icc_powLogTerm_eq_ofReal]
    exact ⟨ENNReal.ofReal_le_ofReal (htail n hn).1, ENNReal.ofReal_le_ofReal (htail n hn).2,
      (powLogReal_pos a b (Nat.one_le_cast.2 (hn₀.trans hn))).le⟩

private lemma tsum_tail_powLogTerm_seqApprox {lam tau a b : ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (htail : ∀ n : ℕ, n₀ ≤ n →
      ENNReal.ofReal (c * powLogReal a b n) ≤
        (∑' k : ℕ, if n ≤ k then powLogTerm lam tau k else 0) ∧
      (∑' k : ℕ, if n ≤ k then powLogTerm lam tau k else 0) ≤
        ENNReal.ofReal (C * powLogReal a b n)) :
    SeqApprox (fun n ↦ ∑' k : ℕ, if n ≤ k then powLogTerm lam tau k else 0) (powLogTerm a b) := by
  refine seqApprox_of_eventually_ofReal hn₀ (fun n hn ↦ ⟨?_, ?_,
      powLogReal_pos a b (Nat.one_le_cast.2 (Finset.mem_Ico.1 hn).1)⟩) hc hC fun n hn ↦
    ⟨(htail n hn).1, (htail n hn).2, (powLogReal_pos a b (Nat.one_le_cast.2 (hn₀.trans hn))).le⟩
  · have hhead : (∑' k : ℕ, if k < n₀ then powLogTerm lam tau k else 0) < ∞ := by
      rw [tsum_eq_sum fun k hk ↦ ite_eq_right_iff.2 fun h ↦ absurd (Finset.mem_range.2 h) hk]
      refine ENNReal.sum_lt_top.2 fun k _ ↦ ?_
      split_ifs; exacts [lt_top_iff_ne_top.2 (powLogTerm_ne_top _ _ k), ENNReal.zero_lt_top]
    have hsum : (∑' k : ℕ, if n ≤ k then powLogTerm lam tau k else 0) ≤
        (∑' k : ℕ, if k < n₀ then powLogTerm lam tau k else 0) +
          ∑' k : ℕ, if n₀ ≤ k then powLogTerm lam tau k else 0 := by
      rw [← tsum_add]; refine tsum_le_tsum fun k ↦ ?_
      split_ifs <;> first | exact zero_le | exact le_self_add |
        exact le_add_of_nonneg_left zero_le | omega
    exact (hsum.trans_lt (ENNReal.add_lt_top.2
      ⟨hhead, (htail n₀ le_rfl).2.trans_lt ENNReal.ofReal_lt_top⟩)).ne
  · exact ((powLogTerm_pos lam tau (Finset.mem_Ico.1 hn).1).trans_le
      (by simpa using le_tsum (fun k ↦ if n ≤ k then powLogTerm lam tau k else 0) n)).ne'

private lemma hasDerivAt_rpow_div {α x : ℝ} (hα : α + 1 ≠ 0) (hx : 0 < x ∨ 1 ≤ α + 1) :
    HasDerivAt (fun t : ℝ ↦ t ^ (α + 1) / (α + 1)) (x ^ α) x := by
  convert (Real.hasDerivAt_rpow_const (p := α + 1) (hx.imp ne_of_gt id)).div_const (α + 1) using 1
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hα]

private lemma rpow_sum_Icc_approx {α : ℝ} (hα : -1 < α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      c * (n : ℝ) ^ (α + 1) ≤ (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ α) ∧
        (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ α) ≤ C * (n : ℝ) ^ (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  by_cases hα0 : 0 ≤ α
  · refine ⟨(2 : ℝ) ^ (-(α + 1)), 1, by positivity, one_pos, 1, le_rfl, fun n hn ↦ ⟨?_, ?_⟩⟩
    · have hcard : (n : ℝ) / 2 ≤ ((Finset.Icc ((n + 1) / 2) n).card : ℝ) := by
        rw [Nat.card_Icc, div_le_iff₀ zero_lt_two]
        exact_mod_cast (by omega : n ≤ (n + 1 - (n + 1) / 2) * 2)
      have hlow := Finset.card_nsmul_le_sum (Finset.Icc ((n + 1) / 2) n) (fun k ↦ (k : ℝ) ^ α)
        (((n : ℝ) / 2) ^ α) fun k hk ↦ Real.rpow_le_rpow (by positivity)
          ((div_le_iff₀ zero_lt_two).2 (by
            exact_mod_cast (by have := (Finset.mem_Icc.1 hk).1; omega : n ≤ k * 2))) hα0
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_left (b := n) (by omega : 1 ≤ (n + 1) / 2))
        fun k _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) α
      calc (2 : ℝ) ^ (-(α + 1)) * (n : ℝ) ^ (α + 1)
          = ((n : ℝ) / 2) ^ (α + 1) := by
              rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg n) (by positivity),
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
        _ = (n : ℝ) / 2 * ((n : ℝ) / 2) ^ α := by
              rw [add_comm α 1, Real.rpow_add (div_pos (Nat.cast_pos.2 hn) zero_lt_two),
                Real.rpow_one]
        _ ≤ ((Finset.Icc ((n + 1) / 2) n).card : ℝ) * ((n : ℝ) / 2) ^ α :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ α := by
              simpa [nsmul_eq_mul] using hlow.trans hsub
    · exact (Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow (Nat.cast_nonneg k)
        (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2) hα0).trans_eq
        (show ∑ _ ∈ Finset.Icc 1 n, (n : ℝ) ^ α = 1 * (n : ℝ) ^ (α + 1) by
          simp [Nat.card_Icc, Real.rpow_add (Nat.cast_pos.2 hn), mul_comm])
  · let G : ℝ → ℝ := fun t ↦ t ^ (α + 1) / (α + 1)
    obtain ⟨hlow_sum, hup_sum⟩ := sum_Icc_anti_mvt (N₀ := 1)
      (fun x hx y _ hxy ↦ Real.rpow_le_rpow_of_nonpos
        ((Nat.cast_pos.2 zero_lt_one).trans_le (mem_Ici.1 hx)) hxy (by linarith))
      fun x hx ↦ hasDerivAt_rpow_div hα1.ne' (Or.inl ((Nat.cast_pos.2 zero_lt_one).trans_le hx))
    obtain ⟨N₀, hN₀⟩ := ((tendsto_rpow_atTop hα1).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ)) |>.exists_forall_of_atTop
    refine ⟨(2 * (α + 1))⁻¹, (α + 1)⁻¹, by positivity, by positivity, max 2 N₀, by omega,
      fun n hn ↦ ⟨?_, ?_⟩⟩
    · have hlow := hlow_sum le_rfl (by omega : 1 ≤ n + 1)
      have hN₀n : (2 : ℝ) ≤ (n : ℝ) ^ (α + 1) := hN₀ n ((le_max_right 2 N₀).trans hn)
      have hdiff : (1 / 2 : ℝ) * (n : ℝ) ^ (α + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (α + 1) - 1 := by
        linarith [Real.rpow_le_rpow (Nat.cast_nonneg n)
          (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ (n + 1 : ℕ)) hα1.le]
      rw [show G (n + 1 : ℕ) - G ((1 : ℕ) : ℝ) =
        (((n + 1 : ℕ) : ℝ) ^ (α + 1) - 1) / (α + 1) by simp [G]; ring] at hlow
      exact ((div_le_div_of_nonneg_right hdiff hα1.le).trans hlow).trans_eq'
        (by rw [mul_inv]; ring)
    · have hup := hup_sum (le_rfl : 1 + 1 ≤ 2) (by omega : 2 ≤ n + 1)
      simp only [Nat.reduceAdd] at hup
      linarith [sum_Icc_one_split (fun k : ℕ ↦ (k : ℝ) ^ α) (by norm_num) (by omega : 2 ≤ n),
        show ∑ k ∈ Finset.Ico (1 : ℕ) 2, (k : ℝ) ^ α = 1 by simp,
        show (1 : ℝ) - ((1 : ℕ) : ℝ) ^ (α + 1) / (α + 1) ≤ 0 by
          simpa [div_eq_inv_mul] using (one_le_inv₀ hα1).2 (by linarith),
        show (n : ℝ) ^ (α + 1) / (α + 1) = (α + 1)⁻¹ * (n : ℝ) ^ (α + 1) from div_eq_inv_mul _ _]

private lemma rpow_tsum_tail_approx {α : ℝ} (hα : α < -1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ENNReal.ofReal (c * (n : ℝ) ^ (α + 1)) ≤
        (∑' k : ℕ, if n ≤ k then ENNReal.ofReal ((k : ℝ) ^ α) else 0) ∧
      (∑' k : ℕ, if n ≤ k then ENNReal.ofReal ((k : ℝ) ^ α) else 0) ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (α + 1)) := by
  let G : ℝ → ℝ := fun t ↦ t ^ (α + 1) / (α + 1); have hneg : 0 < -(α + 1) := by linarith
  refine ⟨(-(α + 1))⁻¹, (2 : ℝ) ^ (-(α + 1)) / -(α + 1), by positivity, by positivity,
    fun n hn2 ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := tsum_tail_ofReal_anti_mvt (N₀ := 1)
    (fun x hx y _ hxy ↦ Real.rpow_le_rpow_of_nonpos
      ((Nat.cast_pos.2 zero_lt_one).trans_le (mem_Ici.1 hx)) hxy (by linarith))
    (fun x hx ↦ Real.rpow_nonneg ((Nat.cast_nonneg (1 : ℕ)).trans hx) _)
    (fun x hx ↦ hasDerivAt_rpow_div (by linarith)
      (Or.inl ((Nat.cast_pos.2 zero_lt_one).trans_le hx)))
    (tendsto_rpow_div_const_zero (p := α + 1) (c := α + 1) (by linarith)
      tendsto_natCast_atTop_atTop) hn2
  have hn_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ zero_lt_two]; exact_mod_cast (by omega : n ≤ (n - 1) * 2)
  have hpow : ((n - 1 : ℕ) : ℝ) ^ (α + 1) ≤ (2 : ℝ) ^ (-(α + 1)) * (n : ℝ) ^ (α + 1) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (n : ℝ) / 2)
      hn_half (by linarith : α + 1 ≤ 0)).trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg n) (by positivity),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; ring
  exact ⟨(by dsimp only [G]; rw [← div_neg, div_eq_inv_mul] :
      -G n = (-(α + 1))⁻¹ * (n : ℝ) ^ (α + 1)) ▸ hlow, hup.trans (ENNReal.ofReal_le_ofReal (by
    rw [← div_neg]; exact (div_le_div_of_nonneg_right hpow hneg.le).trans_eq (by ring)))⟩

private lemma powLogReal_mul_le_of_le {a b c tau : ℝ} {j k : ℕ} (hk : 1 ≤ k) (hc : a + b = c)
    (hle : powLogReal a tau j ≤ powLogReal a tau k) :
    powLogReal a tau j * (k : ℝ) ^ b ≤ powLogReal c tau k := by
  rw [← hc, powLogReal_mul_rpow a b tau (Nat.cast_pos.2 hk)]
  exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (Nat.cast_nonneg k) _)
private lemma powLogReal_le_mul_of_le {a b c tau : ℝ} {j k : ℕ} (hk : 1 ≤ k) (hc : a + b = c)
    (hle : powLogReal a tau k ≤ powLogReal a tau j) :
    powLogReal c tau k ≤ powLogReal a tau j * (k : ℝ) ^ b := by
  rw [← hc, powLogReal_mul_rpow a b tau (Nat.cast_pos.2 hk)]
  exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (Nat.cast_nonneg k) _)

/-- Partial-sum asymptotic `∑_{k=1}^n k^λ (1 + log k)^τ ≈ n^{λ+1} (1 + log n)^τ` for
`λ > -1`. -/
theorem powLogTerm_sum_ge_neg_one {lam : ℝ} (hlam : -1 < lam) (tau : ℝ) :
    SeqApprox (fun n ↦ ∑ k ∈ Finset.Icc 1 n, powLogTerm lam tau k)
      (fun n ↦ powLogTerm (lam + 1) tau n) := by
  let ε := (1 + lam) / 2; have hε_def : ε = (1 + lam) / 2 := rfl
  obtain ⟨N₁, hN₁, hmono⟩ := powLogReal_mono_nat (by linarith : 0 < ε) tau
  obtain ⟨N₂, _, hanti⟩ := powLogReal_anti_nat (neg_neg_of_pos (by linarith : 0 < ε)) tau
  obtain ⟨c₁, _, hc₁, _, N₃, _, hsum₁⟩ := rpow_sum_Icc_approx (by linarith : -1 < lam + ε)
  obtain ⟨_, C₂, _, hC₂, N₄, _, hsum₂⟩ := rpow_sum_Icc_approx (by linarith : -1 < lam - ε)
  let N₀ := max (max N₁ N₂) (max N₃ N₄); have h1N₀ : 1 ≤ N₀ := by omega
  let headPow : ℝ := ∑ k ∈ Finset.Ico 1 N₀, (k : ℝ) ^ (lam + ε)
  let headTerm : ℝ := ∑ k ∈ Finset.Ico 1 N₀, powLogReal lam tau k
  obtain ⟨M₁, hM₁⟩ := (((tendsto_rpow_atTop (by linarith : 0 < lam + ε + 1)).comp
    tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 * headPow / c₁))).exists_forall_of_atTop
  obtain ⟨M₂, hM₂⟩ := (((tendsto_powLogReal_atTop_of_pos (by linarith : 0 < lam + 1) tau).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop headTerm)).exists_forall_of_atTop
  refine sum_Icc_powLogTerm_seqApprox (by omega : 1 ≤ max N₀ (max M₁ M₂))
    (half_pos hc₁) (by positivity : 0 < C₂ + 1) fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by omega
  have hnx : (0 : ℝ) < n := Nat.cast_pos.2 hn1; refine ⟨?_, ?_⟩
  · have h2 : 2 * headPow ≤ (n : ℝ) ^ (lam + ε + 1) * c₁ := (div_le_iff₀ hc₁).1 (hM₁ n (by omega))
    have htail_ge : (c₁ / 2) * (n : ℝ) ^ (lam + ε + 1) ≤
        ∑ k ∈ Finset.Icc N₀ n, (k : ℝ) ^ (lam + ε) := by
      linarith [sum_Icc_one_split (fun k : ℕ ↦ (k : ℝ) ^ (lam + ε)) h1N₀ (by omega : N₀ ≤ n),
        (hsum₁ n (by omega)).1]
    have hterm : powLogReal (-ε) tau (n : ℝ) * ∑ k ∈ Finset.Icc N₀ n, (k : ℝ) ^ (lam + ε) ≤
        ∑ k ∈ Finset.Icc 1 n, powLogReal lam tau k := by
      rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun k hk ↦ powLogReal_mul_le_of_le
        (a := -ε) (b := lam + ε) (h1N₀.trans (Finset.mem_Icc.1 hk).1) (by ring)
        (hanti (by have := (Finset.mem_Icc.1 hk).1; omega) (Finset.mem_Icc.1 hk).2)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left h1N₀) fun k hk _ ↦
          (powLogReal_pos lam tau (Nat.one_le_cast.2 (Finset.mem_Icc.1 hk).1)).le)
    refine ((mul_le_mul_of_nonneg_left htail_ge
        (powLogReal_pos (-ε) tau (Nat.one_le_cast.2 hn1)).le).trans hterm).trans_eq' ?_
    rw [mul_left_comm, ← powLogReal_mul_rpow (-ε) (lam + ε + 1) tau hnx,
      show -ε + (lam + ε + 1) = lam + 1 by ring]
  · rw [sum_Icc_one_split (fun k : ℕ ↦ powLogReal lam tau k) h1N₀ (by omega : N₀ ≤ n)]
    have hterm : ∑ k ∈ Finset.Icc N₀ n, powLogReal lam tau k ≤
        powLogReal ε tau (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (lam - ε) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_left h1N₀) fun k _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _)
        (powLogReal_pos ε tau (Nat.one_le_cast.2 hn1)).le)
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ powLogReal_le_mul_of_le
        (a := ε) (b := lam - ε) (h1N₀.trans (Finset.mem_Icc.1 hk).1) (by ring)
        (hmono (by have := (Finset.mem_Icc.1 hk).1; omega) (Finset.mem_Icc.1 hk).2)
    have htail : ∑ k ∈ Finset.Icc N₀ n, powLogReal lam tau k ≤
        C₂ * powLogReal (lam + 1) tau (n : ℝ) :=
      (hterm.trans (mul_le_mul_of_nonneg_left (hsum₂ n (by omega)).2
        (powLogReal_pos ε tau (Nat.one_le_cast.2 hn1)).le)).trans_eq (by
          rw [mul_left_comm, ← powLogReal_mul_rpow ε (lam - ε + 1) tau hnx,
            show ε + (lam - ε + 1) = lam + 1 by ring, mul_comm])
    linarith [show headTerm ≤ powLogReal (lam + 1) tau n from hM₂ n (by omega)]

private lemma hasDerivAt_one_add_log_rpow_div (tau : ℝ) (htau : tau ≠ -1) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (fun t : ℝ ↦ (1 + Real.log t) ^ (tau + 1) / (tau + 1))
      (powLogReal (-1) tau x) x := by
  have hlog : HasDerivAt (fun t : ℝ ↦ 1 + Real.log t) x⁻¹ x := by
    simpa using (Real.hasDerivAt_log (by linarith : x ≠ 0)).const_add 1
  refine ((hlog.rpow_const (p := tau + 1) (Or.inl (one_add_log_pos hx).ne')).div_const
    (tau + 1)).congr_deriv ?_
  simp only [powLogReal, Real.rpow_neg_one, add_sub_cancel_right]
  field_simp [show tau + 1 ≠ 0 by intro h; apply htau; linarith]

/-- Partial-sum asymptotic `∑_{k=1}^n k^{-1} (1 + log k)^τ ≈ (1 + log n)^{τ+1}` for `τ > -1`. -/
theorem powLogTerm_sum_neg_one_gt_neg_one {tau : ℝ} (htau : -1 < tau) :
    SeqApprox (fun n ↦ ∑ k ∈ Finset.Icc 1 n, powLogTerm (-1) tau k)
      (fun n ↦ powLogTerm 0 (tau + 1) n) := by
  obtain ⟨N₀, hN₀, hanti⟩ := powLogReal_anti_eventually (by norm_num : (-1 : ℝ) < 0) tau
  have hτ1 : 0 < tau + 1 := by linarith
  let G : ℝ → ℝ := fun t ↦ (1 + Real.log t) ^ (tau + 1) / (tau + 1)
  obtain ⟨hlow_sum, hup_sum⟩ := sum_Icc_anti_mvt hanti fun x hx ↦
    hasDerivAt_one_add_log_rpow_div tau (by linarith) ((Nat.one_le_cast.2 hN₀).trans hx)
  let Chead : ℝ := ∑ k ∈ Finset.Ico 1 (N₀ + 1), powLogReal (-1) tau k
  have htendG := (tendsto_rpow_atTop hτ1).comp tendsto_one_add_log_nat
  obtain ⟨M₁, hM₁⟩ := (htendG.eventually
    (eventually_ge_atTop (2 * (tau + 1) * max 0 (G N₀)))).exists_forall_of_atTop
  obtain ⟨M₂, hM₂⟩ := (htendG.eventually (eventually_ge_atTop Chead)).exists_forall_of_atTop
  refine sum_Icc_powLogTerm_seqApprox (by omega : 1 ≤ max (N₀ + 1) (max M₁ M₂))
    (by positivity : 0 < (2 * (tau + 1))⁻¹) (by positivity : 0 < 1 + (tau + 1)⁻¹) fun n hn ↦ ?_
  rw [show powLogReal 0 (tau + 1) (n : ℝ) = (1 + Real.log (n : ℝ)) ^ (tau + 1) by
    simp [powLogReal]]
  have hM1n : 2 * (tau + 1) * max 0 (G N₀) ≤ (1 + Real.log (n : ℝ)) ^ (tau + 1) :=
    hM₁ n (by omega)
  have hM2n : Chead ≤ (1 + Real.log (n : ℝ)) ^ (tau + 1) := hM₂ n (by omega); refine ⟨?_, ?_⟩
  · have hG_mono : G n ≤ G (n + 1 : ℕ) := div_le_div_of_nonneg_right (Real.rpow_le_rpow
      (one_add_log_pos (Nat.one_le_cast.2 (by omega))).le (add_le_add_right
        (Real.log_le_log (Nat.cast_pos.2 (by omega)) (by exact_mod_cast Nat.le_succ n)) 1)
      hτ1.le) hτ1.le
    have hGN₀ : G N₀ ≤ (1 / 2 : ℝ) * G n := (le_max_right 0 (G N₀)).trans
      (((le_div_iff₀' (by positivity : 0 < 2 * (tau + 1))).2 hM1n).trans_eq
        (by dsimp only [G]; field_simp))
    have hlow := (hlow_sum le_rfl (by omega : N₀ ≤ n + 1)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hN₀) fun k hk _ ↦
        (powLogReal_pos (-1) tau (Nat.one_le_cast.2 (Finset.mem_Icc.1 hk).1)).le)
    linarith [show (2 * (tau + 1))⁻¹ * (1 + Real.log (n : ℝ)) ^ (tau + 1) = (1 / 2 : ℝ) * G n by
      dsimp only [G]; field_simp]
  · have hsp := sum_Icc_one_split (fun k : ℕ ↦ powLogReal (-1) tau k)
      (by omega) (by omega : N₀ + 1 ≤ n)
    have htail := hup_sum le_rfl (by omega : N₀ + 1 ≤ n + 1)
    have hGN₀ : 0 ≤ G N₀ := div_nonneg
      (Real.rpow_nonneg (one_add_log_pos (Nat.one_le_cast.2 hN₀)).le _) hτ1.le
    have hG_eq : G n = (tau + 1)⁻¹ * (1 + Real.log (n : ℝ)) ^ (tau + 1) := div_eq_inv_mul _ _
    simp only [Nat.add_sub_cancel] at htail; dsimp only [G] at hGN₀ hG_eq
    rw [add_mul, one_mul]; linarith

private lemma hasDerivAt_log_one_add_log {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.log t)) (powLogReal (-1) (-1) x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.log t) x⁻¹ x := by
    simpa using (Real.hasDerivAt_log (by linarith : x ≠ 0)).const_add 1
  refine ((Real.hasDerivAt_log (one_add_log_pos hx).ne').comp x h1).congr_deriv ?_
  simp only [powLogReal, Real.rpow_neg_one]; ring

/-- Critical partial-sum asymptotic `∑_{k=1}^n k^{-1} (1 + log k)^{-1} ≈ 1 + log(1 + log n)`. -/
theorem powLogTerm_sum_neg_one_neg_one :
    SeqApprox (fun n ↦ ∑ k ∈ Finset.Icc 1 n, powLogTerm (-1) (-1) k)
      (fun n ↦ if n = 0 then 0 else ENNReal.ofReal (1 + Real.log (1 + Real.log (n : ℝ)))) := by
  let G : ℝ → ℝ := fun t ↦ Real.log (1 + Real.log t)
  obtain ⟨hlow_sum, hup_sum⟩ := sum_Icc_anti_mvt (N₀ := 1)
    (by simpa using powLogReal_antitoneOn_Ici_one (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num))
    fun x hx ↦ hasDerivAt_log_one_add_log (by simpa using hx)
  obtain ⟨N₀, hN₀⟩ := ((Real.tendsto_log_atTop.comp tendsto_one_add_log_nat).eventually
    (eventually_ge_atTop (1 : ℝ))).exists_forall_of_atTop
  refine seqApprox_of_eventually_ofReal (by omega : 1 ≤ max 2 N₀) (fun n hn ↦
      ⟨(ENNReal.sum_lt_top.2 fun k _ ↦ lt_top_iff_ne_top.2 (powLogTerm_ne_top _ _ k)).ne,
      ((powLogTerm_pos (-1) (-1) le_rfl).trans_le (Finset.single_le_sum (fun _ _ ↦ zero_le)
        (Finset.mem_Icc.2 ⟨le_rfl, (Finset.mem_Ico.1 hn).1⟩))).ne',
      one_add_log_one_add_log_pos (Nat.one_le_cast.2 (Finset.mem_Ico.1 hn).1)⟩)
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one fun n hn ↦ ?_
  have hG1 : Real.log (1 + Real.log ((1 : ℕ) : ℝ)) = 0 := by simp
  rw [sum_Icc_powLogTerm_eq_ofReal]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_,
    (one_add_log_one_add_log_pos (Nat.one_le_cast.2 (by omega : 1 ≤ n))).le⟩
  · have hlow := hlow_sum le_rfl (by omega : 1 ≤ n + 1)
    have hG_mono : G n ≤ G (n + 1 : ℕ) := Real.log_le_log
      (one_add_log_pos (Nat.one_le_cast.2 (by omega))) (add_le_add_right
        (Real.log_le_log (Nat.cast_pos.2 (by omega)) (by exact_mod_cast Nat.le_succ n)) 1)
    have hGn : 1 ≤ G n := hN₀ n (by omega)
    dsimp only [G] at hG_mono; linarith
  · have htail := hup_sum (le_rfl : 1 + 1 ≤ 2) (by omega : 2 ≤ n + 1)
    have hsplit := sum_Icc_one_split (fun k : ℕ ↦ powLogReal (-1) (-1) k)
      (N := 2) (by norm_num) (by omega : 2 ≤ n)
    have hhead : ∑ k ∈ Finset.Ico (1 : ℕ) 2, powLogReal (-1) (-1) k = 1 := by simp [powLogReal]
    simp only [Nat.reduceAdd, hG1, sub_zero] at htail; linarith

/-- Tail asymptotic `∑_{k=n}^∞ k^λ (1 + log k)^τ ≈ n^{λ+1} (1 + log n)^τ` for `λ < -1`. -/
theorem powLogTerm_tsum_lt_neg_one {lam : ℝ} (hlam : lam < -1) (tau : ℝ) :
    SeqApprox (fun n ↦ ∑' k : ℕ, if n ≤ k then powLogTerm lam tau k else 0)
      (fun n ↦ powLogTerm (lam + 1) tau n) := by
  let ε := (-lam - 1) / 2; have hε_def : ε = (-lam - 1) / 2 := rfl
  obtain ⟨N₁, _, hmono⟩ := powLogReal_mono_nat (by linarith : 0 < ε) tau
  obtain ⟨N₂, _, hanti⟩ := powLogReal_anti_nat (neg_neg_of_pos (by linarith : 0 < ε)) tau
  obtain ⟨c₁, _, hc₁, _, htail₁⟩ := rpow_tsum_tail_approx (by linarith : lam - ε < -1)
  obtain ⟨_, C₂, _, hC₂, htail₂⟩ := rpow_tsum_tail_approx (by linarith : lam + ε < -1)
  refine tsum_tail_powLogTerm_seqApprox (by omega : 1 ≤ max 2 (max N₁ N₂)) hc₁ hC₂ fun n hn ↦ ?_
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn; have hn1 : 1 ≤ n := by omega
  have hpow_eq (a b : ℝ) (hab : a + b = lam + 1) (C : ℝ) :
      powLogTerm a tau n * ENNReal.ofReal (C * (n : ℝ) ^ b) =
        ENNReal.ofReal (C * powLogReal (lam + 1) tau (n : ℝ)) := by
    rw [powLogTerm_of_pos_real _ _ hn1,
      ← ENNReal.ofReal_mul (powLogReal_pos a tau (Nat.one_le_cast.2 hn1)).le, mul_left_comm,
      ← powLogReal_mul_rpow a b tau (Nat.cast_pos.2 hn1), hab, mul_comm]
  refine ⟨(hpow_eq ε (lam - ε + 1) (by ring) c₁) ▸
      (mul_le_mul_of_nonneg_left (htail₁ n hn2).1 zero_le).trans ?_,
    (?_ : (∑' k : ℕ, if n ≤ k then powLogTerm lam tau k else 0) ≤ powLogTerm (-ε) tau n *
        ∑' k : ℕ, if n ≤ k then ENNReal.ofReal ((k : ℝ) ^ (lam + ε)) else 0).trans
      ((mul_le_mul_of_nonneg_left (htail₂ n hn2).2 zero_le).trans_eq
        (hpow_eq (-ε) (lam + ε + 1) (by ring) C₂))⟩
  · rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k ↦ ?_; split_ifs with hk; swap; · simp
    rw [powLogTerm_of_pos_real _ _ hn1, powLogTerm_of_pos_real _ _ (hn1.trans hk),
      ← ENNReal.ofReal_mul (powLogReal_pos ε tau (Nat.one_le_cast.2 hn1)).le]
    exact ENNReal.ofReal_le_ofReal
      (powLogReal_mul_le_of_le (hn1.trans hk) (by ring) (hmono (by omega) hk))
  · rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k ↦ ?_; split_ifs with hk; swap; · simp
    rw [powLogTerm_of_pos_real _ _ hn1, powLogTerm_of_pos_real _ _ (hn1.trans hk),
      ← ENNReal.ofReal_mul (powLogReal_pos (-ε) tau (Nat.one_le_cast.2 hn1)).le]
    exact ENNReal.ofReal_le_ofReal
      (powLogReal_le_mul_of_le (hn1.trans hk) (by ring) (hanti (by omega) hk))

/-- Tail asymptotic `∑_{k=n}^∞ k^{-1} (1 + log k)^τ ≈ (1 + log n)^{τ+1}` for `τ < -1`. -/
theorem powLogTerm_tsum_neg_one_lt_neg_one {tau : ℝ} (htau : tau < -1) :
    SeqApprox (fun n ↦ ∑' k : ℕ, if n ≤ k then powLogTerm (-1) tau k else 0)
      (fun n ↦ powLogTerm 0 (tau + 1) n) := by
  obtain ⟨N₁, hN₁, hanti⟩ := powLogReal_anti_eventually (by norm_num : (-1 : ℝ) < 0) tau
  let N₀ := max 2 N₁; have hτ1 : 0 < -(tau + 1) := by linarith
  let G : ℝ → ℝ := fun t ↦ (1 + Real.log t) ^ (tau + 1) / (tau + 1)
  let c : ℝ := (-(tau + 1))⁻¹; let C : ℝ := (2 : ℝ) ^ (-(tau + 1)) / -(tau + 1)
  refine tsum_tail_powLogTerm_seqApprox (by omega : 1 ≤ N₀ + 1) (c := c) (C := C)
    (by dsimp only [c]; positivity) (by dsimp only [C]; positivity) fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hlow, hup⟩ := tsum_tail_ofReal_anti_mvt
    (hanti.mono (Ici_subset_Ici.2 (Nat.cast_le.2 (le_max_right 2 N₁))))
    (fun x hx ↦ (powLogReal_pos (-1) tau ((Nat.one_le_cast.2 (by omega : 1 ≤ N₀)).trans hx)).le)
    (fun x hx ↦ hasDerivAt_one_add_log_rpow_div tau (by linarith)
      ((Nat.one_le_cast.2 (by omega : 1 ≤ N₀)).trans hx))
    (tendsto_rpow_div_const_zero (p := tau + 1) (c := tau + 1) (by linarith)
      tendsto_one_add_log_nat) hn
  have htsum : (∑' k : ℕ, if n ≤ k then ENNReal.ofReal (powLogReal (-1) tau k) else 0) =
      ∑' k : ℕ, if n ≤ k then powLogTerm (-1) tau k else 0 := tsum_congr fun k ↦ by
    split_ifs with hk; exacts [(powLogTerm_of_pos_real _ _ (hn1.trans hk)).symm, rfl]
  have hGn : -G n = c * powLogReal 0 (tau + 1) (n : ℝ) := by
    simp [G, c, powLogReal, div_eq_inv_mul]
  have hn_sq : (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
    have hm : 2 ≤ n - 1 := by omega
    have hs : n - 1 + 1 = n := by omega
    exact_mod_cast (by nlinarith : n ≤ (n - 1) ^ 2)
  have hlog_half : (1 / 2 : ℝ) * (1 + Real.log (n : ℝ)) ≤ 1 + Real.log ((n - 1 : ℕ) : ℝ) := by
    linarith [Real.log_le_log (by positivity : (0 : ℝ) < n) hn_sq,
      show Real.log (((n - 1 : ℕ) : ℝ) ^ (2 : ℕ)) = 2 * Real.log ((n - 1 : ℕ) : ℝ) by
        rw [Real.log_pow]; norm_num]
  have hpow : (1 + Real.log ((n - 1 : ℕ) : ℝ)) ^ (tau + 1) ≤
      (2 : ℝ) ^ (-(tau + 1)) * (1 + Real.log (n : ℝ)) ^ (tau + 1) :=
    (Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (one_add_log_pos (Nat.one_le_cast.2 hn1)))
      hlog_half (by linarith : tau + 1 ≤ 0)).trans_eq (by
        rw [Real.mul_rpow (by norm_num) (one_add_log_pos (Nat.one_le_cast.2 hn1)).le,
          one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two])
  exact ⟨hGn ▸ htsum ▸ hlow, (htsum ▸ hup).trans (ENNReal.ofReal_le_ofReal (by
    simp only [C, powLogReal, Real.rpow_zero, one_mul, ← div_neg]
    exact (div_le_div_of_nonneg_right hpow hτ1.le).trans_eq (by ring)))⟩

/-! ### Convergence/divergence criteria and iterated-logarithmic series -/

private lemma powLogTerm_tsum_lt_top_of_tail_seqLe {lam tau : ℝ} {v : ℕ → ℝ≥0∞}
    (hle : SeqLe (fun n ↦ ∑' k : ℕ, if n ≤ k then powLogTerm lam tau k else 0) v)
    (hv1 : v 1 < ∞) : (∑' k : ℕ, powLogTerm lam tau k) < ∞ := by
  obtain ⟨C, _, hC⟩ := seqLe_iff.1 hle; rw [tsum_congr (f := powLogTerm lam tau)
    (g := fun k ↦ if 1 ≤ k then powLogTerm lam tau k else 0)
    fun k ↦ by by_cases hk : k = 0 <;> simp [hk]]
  exact lt_of_le_of_lt (hC 1 le_rfl) (ENNReal.mul_lt_top ENNReal.coe_lt_top hv1)

/-- Convergence of `∑_k k^λ (1 + log k)^τ` whenever `λ < -1`. -/
theorem powLogTerm_tsum_lt_top_of_lt_neg_one {lam : ℝ} (hlam : lam < -1) (tau : ℝ) :
    (∑' k : ℕ, powLogTerm lam tau k) < ∞ :=
  powLogTerm_tsum_lt_top_of_tail_seqLe (seqApprox_iff.1 (powLogTerm_tsum_lt_neg_one hlam tau)).1
    (by simp)

/-- Convergence of `∑_k k^{-1} (1 + log k)^τ` whenever `τ < -1`. -/
theorem powLogTerm_tsum_lt_top_of_neg_one_lt_neg_one {tau : ℝ} (htau : tau < -1) :
    (∑' k : ℕ, powLogTerm (-1) tau k) < ∞ :=
  powLogTerm_tsum_lt_top_of_tail_seqLe
    (seqApprox_iff.1 (powLogTerm_tsum_neg_one_lt_neg_one htau)).1 (by simp)

/-- Convergence criterion for `∑_k k^λ (1 + log k)^τ`: finite whenever `λ < -1` or
`(λ = -1 ∧ τ < -1)`. -/
theorem powLogTerm_tsum_lt_top {lam tau : ℝ} (h : lam < -1 ∨ (lam = -1 ∧ tau < -1)) :
    (∑' k : ℕ, powLogTerm lam tau k) < ∞ := by
  rcases h with hlam | ⟨rfl, htau⟩
  exacts [powLogTerm_tsum_lt_top_of_lt_neg_one hlam tau,
    powLogTerm_tsum_lt_top_of_neg_one_lt_neg_one htau]

private lemma ennreal_eq_top_of_tendsto_ofReal {g : ℕ → ℝ} (htend : Tendsto g atTop atTop)
    {S : ℝ≥0∞} (hbound : ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (g n) ≤ S) : S = ∞ := by
  by_contra hne
  obtain ⟨n, hn⟩ :=
    (htend.eventually (eventually_gt_atTop (S.toNNReal : ℝ))).exists_forall_of_atTop
  have hm : (S.toNNReal : ℝ) < g (max 1 n) := hn (max 1 n) (le_max_right 1 n)
  have hlt : S < ENNReal.ofReal (g (max 1 n)) := by
    rw [← ENNReal.coe_toNNReal hne, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff ((NNReal.coe_nonneg _).trans_lt hm)).2 hm
  exact absurd (hlt.trans_le (hbound _ (le_max_left 1 n))) (lt_irrefl S)

private lemma powLogTerm_tsum_eq_top_of_seqLe {lam tau : ℝ} {vR : ℕ → ℝ}
    (hle : SeqLe (fun n ↦ if n = 0 then 0 else ENNReal.ofReal (vR n))
      (fun n ↦ ∑ k ∈ Finset.Icc 1 n, powLogTerm lam tau k))
    (htend : Tendsto vR atTop atTop) : (∑' k : ℕ, powLogTerm lam tau k) = ∞ := by
  obtain ⟨C, hC, hCn⟩ := seqLe_iff.1 hle
  refine ennreal_eq_top_of_tendsto_ofReal (htend.const_mul_atTop (inv_pos.2 hC)) fun n hn ↦ ?_
  have h2 := mul_le_mul_of_nonneg_left (by simpa [Nat.ne_of_gt hn] using hCn n hn)
    (zero_le (a := ((C⁻¹ : ℝ≥0) : ℝ≥0∞)))
  rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hC.ne', ENNReal.coe_one, one_mul,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv,
    ← ENNReal.ofReal_mul (inv_nonneg.2 C.coe_nonneg)] at h2
  exact h2.trans (sum_le_tsum (Finset.Icc 1 n))

/-- Divergence of `∑_k k^λ (1 + log k)^τ` whenever `λ > -1`. -/
theorem powLogTerm_tsum_eq_top_of_gt_neg_one {lam : ℝ} (hlam : -1 < lam) (tau : ℝ) :
    (∑' k : ℕ, powLogTerm lam tau k) = ∞ :=
  powLogTerm_tsum_eq_top_of_seqLe (seqApprox_iff.1 (powLogTerm_sum_ge_neg_one hlam tau)).2
    ((tendsto_powLogReal_atTop_of_pos (by linarith : 0 < lam + 1) tau).comp
      tendsto_natCast_atTop_atTop)

/-- Divergence of `∑_k k^{-1} (1 + log k)^τ` whenever `τ ≥ -1`. -/
theorem powLogTerm_tsum_eq_top_of_neg_one_ge_neg_one {tau : ℝ} (htau : -1 ≤ tau) :
    (∑' k : ℕ, powLogTerm (-1) tau k) = ∞ := by
  rcases eq_or_lt_of_le htau with rfl | hgt
  · exact powLogTerm_tsum_eq_top_of_seqLe (seqApprox_iff.1 powLogTerm_sum_neg_one_neg_one).2
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
        (Real.tendsto_log_atTop.comp tendsto_one_add_log_nat))
  · have heq : (fun n : ℕ ↦
        if n = 0 then 0 else ENNReal.ofReal ((1 + Real.log (n : ℝ)) ^ (tau + 1))) =
        powLogTerm 0 (tau + 1) := by ext n; by_cases hn : n = 0 <;> simp [powLogTerm_apply, hn]
    exact powLogTerm_tsum_eq_top_of_seqLe
      (heq ▸ (seqApprox_iff.1 (powLogTerm_sum_neg_one_gt_neg_one hgt)).2)
      ((tendsto_rpow_atTop (by linarith : 0 < tau + 1)).comp tendsto_one_add_log_nat)

/-- Divergence criterion for `∑_k k^λ (1 + log k)^τ`: infinite whenever `λ > -1` or
`(λ = -1 ∧ τ ≥ -1)`. -/
theorem powLogTerm_tsum_eq_top {lam tau : ℝ} (h : -1 < lam ∨ (lam = -1 ∧ -1 ≤ tau)) :
    (∑' k : ℕ, powLogTerm lam tau k) = ∞ := by
  rcases h with hlam | ⟨rfl, htau⟩
  exacts [powLogTerm_tsum_eq_top_of_gt_neg_one hlam tau,
    powLogTerm_tsum_eq_top_of_neg_one_ge_neg_one htau]

/-- Iterated-logarithmic term `k⁻¹ (1 + log k)⁻¹ (1 + log(1 + log k))^v` at `k ≥ 1`
(`0` at `k = 0`). -/
def iteratedLogTerm (v : ℝ) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then 0 else ENNReal.ofReal
    ((k : ℝ)⁻¹ * (1 + Real.log (k : ℝ))⁻¹ * (1 + Real.log (1 + Real.log (k : ℝ))) ^ v)
theorem iteratedLogTerm_def (v : ℝ) :
    iteratedLogTerm v = fun k : ℕ ↦ if k = 0 then 0 else ENNReal.ofReal
      ((k : ℝ)⁻¹ * (1 + Real.log (k : ℝ))⁻¹ * (1 + Real.log (1 + Real.log (k : ℝ))) ^ v) := (rfl)
@[simp, grind =] theorem iteratedLogTerm_apply (v : ℝ) (k : ℕ) :
    iteratedLogTerm v k = if k = 0 then 0 else ENNReal.ofReal
      ((k : ℝ)⁻¹ * (1 + Real.log (k : ℝ))⁻¹ * (1 + Real.log (1 + Real.log (k : ℝ))) ^ v) := (rfl)
/-- Value of `iteratedLogTerm v` at `k = 0`. -/
theorem iteratedLogTerm_zero (v : ℝ) : iteratedLogTerm v 0 = 0 := by simp
/-- Explicit formula for `iteratedLogTerm v k` when `k ≥ 1`. -/
theorem iteratedLogTerm_of_pos (v : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedLogTerm v k = ENNReal.ofReal
      ((k : ℝ)⁻¹ * (1 + Real.log (k : ℝ))⁻¹ * (1 + Real.log (1 + Real.log (k : ℝ))) ^ v) := by
  simp [Nat.ne_of_gt hk]
/-- Value of `iteratedLogTerm v` at `k = 1` is `1`. -/
theorem iteratedLogTerm_one (v : ℝ) : iteratedLogTerm v 1 = 1 := by
  rw [iteratedLogTerm_of_pos v le_rfl]; simp
/-- Every `iteratedLogTerm v k` is finite (`≠ ∞`). -/
theorem iteratedLogTerm_ne_top (v : ℝ) (k : ℕ) : iteratedLogTerm v k ≠ ∞ := by
  by_cases hk : k = 0 <;> simp [iteratedLogTerm_apply, hk]
/-- Strict positivity of `iteratedLogTerm v k` for `k ≥ 1`. -/
theorem iteratedLogTerm_pos (v : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < iteratedLogTerm v k := by
  rw [iteratedLogTerm_of_pos v hk, ENNReal.ofReal_pos]
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  exact mul_pos (mul_pos (by positivity) (inv_pos.2 (one_add_log_pos hk1)))
    (Real.rpow_pos_of_pos (one_add_log_one_add_log_pos hk1) _)

private def iteratedLogReal (v x : ℝ) : ℝ :=
  x⁻¹ * (1 + Real.log x)⁻¹ * (1 + Real.log (1 + Real.log x)) ^ v
private lemma iteratedLogReal_pos (v : ℝ) {x : ℝ} (hx : 1 ≤ x) : 0 < iteratedLogReal v x :=
  mul_pos (mul_pos (inv_pos.2 (by linarith)) (inv_pos.2 (one_add_log_pos hx)))
    (Real.rpow_pos_of_pos (one_add_log_one_add_log_pos hx) _)
private lemma iteratedLogReal_antitoneOn_Ici_one {v : ℝ} (hv : v ≤ 0) :
    AntitoneOn (iteratedLogReal v) (Ici ((1 : ℕ) : ℝ)) := fun x hx y hy hxy ↦ by
  have hx1 : 1 ≤ x := Nat.cast_one (R := ℝ) ▸ mem_Ici.1 hx
  have hy1 : 1 ≤ y := Nat.cast_one (R := ℝ) ▸ mem_Ici.1 hy
  have hlxy : 1 + Real.log x ≤ 1 + Real.log y :=
    add_le_add_right (Real.log_le_log (by linarith) hxy) 1
  exact mul_le_mul (mul_le_mul (inv_anti₀ (by linarith) hxy)
      (inv_anti₀ (one_add_log_pos hx1) hlxy) (inv_nonneg.2 (one_add_log_pos hy1).le)
      (inv_nonneg.2 (by linarith)))
    (Real.rpow_le_rpow_of_nonpos (one_add_log_one_add_log_pos hx1)
      (add_le_add_right (Real.log_le_log (one_add_log_pos hx1) hlxy) 1) hv)
    (Real.rpow_nonneg (one_add_log_one_add_log_pos hy1).le _)
    (mul_nonneg (inv_nonneg.2 (by linarith)) (inv_nonneg.2 (one_add_log_pos hx1).le))

private lemma hasDerivAt_iteratedLog_antideriv (v : ℝ) {x : ℝ} (hx : ((1 : ℕ) : ℝ) ≤ x) :
    (v = -1 → HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.log (1 + Real.log t)))
      (iteratedLogReal (-1) x) x) ∧
    (v ≠ -1 → HasDerivAt (fun t : ℝ ↦ (1 + Real.log (1 + Real.log t)) ^ (v + 1) / (v + 1))
      (iteratedLogReal v x) x) := by
  have hx1 : 1 ≤ x := Nat.cast_one (R := ℝ) ▸ hx
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.log t) x⁻¹ x := by
    simpa using (Real.hasDerivAt_log (by linarith : x ≠ 0)).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + Real.log (1 + Real.log t))
      ((1 + Real.log x)⁻¹ * x⁻¹) x := by
    simpa using ((Real.hasDerivAt_log (one_add_log_pos hx1).ne').comp x h1).const_add 1
  have hllx0 := (one_add_log_one_add_log_pos hx1).ne'
  have h := (Real.hasDerivAt_log hllx0).comp x h2
  refine ⟨fun _ ↦ h.congr_deriv (by dsimp only [iteratedLogReal]; rw [Real.rpow_neg_one]; ring),
    fun hv ↦ ?_⟩
  convert (h2.rpow_const (p := v + 1) (Or.inl hllx0)).div_const (v + 1) using 1
  dsimp only [iteratedLogReal]; rw [add_sub_cancel_right]
  field_simp [show v + 1 ≠ 0 by intro h; apply hv; linarith]

/-- Divergence of the critical triple iterated-logarithmic series
`∑_k k⁻¹ (1 + log k)⁻¹ (1 + log(1 + log k))⁻¹ = ∞`. -/
theorem powLogTerm_iterated_log_diverge :
    (∑' k : ℕ, if 1 ≤ k then ENNReal.ofReal ((k : ℝ)⁻¹ * (1 + Real.log (k : ℝ))⁻¹ *
      (1 + Real.log (1 + Real.log (k : ℝ)))⁻¹) else 0) = ∞ := by
  refine ennreal_eq_top_of_tendsto_ofReal ((Real.tendsto_log_atTop.comp
    tendsto_one_add_log_one_add_log_nat).comp (tendsto_add_atTop_nat 1)) fun n _ ↦ ?_
  have hlow := (sum_Icc_anti_mvt (iteratedLogReal_antitoneOn_Ici_one (v := -1) (by norm_num))
    (fun x hx ↦ (hasDerivAt_iteratedLog_antideriv (-1) hx).1 rfl)).1
    le_rfl (by omega : 1 ≤ n + 1)
  rw [show Real.log (1 + Real.log (1 + Real.log ((1 : ℕ) : ℝ))) = 0 by simp, sub_zero] at hlow
  refine (ENNReal.ofReal_le_ofReal hlow).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun k : ℕ ↦ iteratedLogReal (-1) k) fun k hk ↦
    (iteratedLogReal_pos (-1) (Nat.one_le_cast.2 (Finset.mem_Icc.1 hk).1)).le]
  exact (Finset.sum_congr rfl fun k hk ↦ by
    simp [(Finset.mem_Icc.1 hk).1, iteratedLogReal, Real.rpow_neg_one]).trans_le
    (sum_le_tsum (Finset.Icc 1 n))

/-- Divergence of `∑_k iteratedLogTerm v k` whenever `-1 ≤ v`. -/
theorem iteratedLog_tsum_eq_top_of_ge_neg_one {v : ℝ} (hv : -1 ≤ v) :
    (∑' k : ℕ, iteratedLogTerm v k) = ∞ := by
  rw [← top_le_iff, ← powLogTerm_iterated_log_diverge]; refine tsum_le_tsum fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  rw [ite_eq_left_iff.2 fun h ↦ absurd (Nat.succ_le_of_lt hk) h, iteratedLogTerm_of_pos v hk]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity)
    (inv_nonneg.2 (one_add_log_pos (Nat.one_le_cast.2 hk)).le)))
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le
    (one_add_log_one_add_log_ge_one (Nat.one_le_cast.2 hk)) hv

/-- Convergence of `∑_k iteratedLogTerm v k` whenever `v < -1`. -/
theorem iteratedLog_tsum_lt_top_of_lt_neg_one {v : ℝ} (hv : v < -1) :
    (∑' k : ℕ, iteratedLogTerm v k) < ∞ := by
  have htail := (tsum_tail_ofReal_anti_mvt (iteratedLogReal_antitoneOn_Ici_one (by linarith))
    (fun x hx ↦ (iteratedLogReal_pos v (Nat.cast_one (R := ℝ) ▸ hx)).le)
    (fun x hx ↦ (hasDerivAt_iteratedLog_antideriv v hx).2 (by linarith))
    (tendsto_rpow_div_const_zero (p := v + 1) (c := v + 1) (by linarith)
      tendsto_one_add_log_one_add_log_nat) (n := 2) le_rfl).2
  have htsum : (∑' k : ℕ, if 2 ≤ k then ENNReal.ofReal (iteratedLogReal v k) else 0) =
      ∑' k : ℕ, if 2 ≤ k then iteratedLogTerm v k else 0 := tsum_congr fun k ↦ by
    split_ifs with hk; exacts [(iteratedLogTerm_of_pos v (by omega : 1 ≤ k)).symm, rfl]
  have hle : iteratedLogTerm v ≤ fun k : ℕ ↦
      (if k = 1 then (1 : ℝ≥0∞) else 0) + (if 2 ≤ k then iteratedLogTerm v k else 0) :=
    fun k ↦ by rcases k with _ | _ | k <;> simp
  have hsplit : (∑' k : ℕ, iteratedLogTerm v k) ≤
      1 + ∑' k : ℕ, if 2 ≤ k then iteratedLogTerm v k else 0 :=
    (tsum_le_tsum hle).trans_eq (by rw [tsum_add]; simp)
  exact lt_of_le_of_lt (hsplit.trans (add_le_add_right (htsum ▸ htail) 1))
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)

end Papers.arxiv_2609_17143
