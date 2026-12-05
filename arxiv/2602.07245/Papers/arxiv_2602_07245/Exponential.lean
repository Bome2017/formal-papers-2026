module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Collins, "Computing with
   Continued Logarithms", arXiv:2602.07245, https://arxiv.org/abs/2602.07245. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07245.Bihomographic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential Function on Continued Logarithms

Formalization of Section 3.1 (`Exponentials` and `Termination`) of Michael J. Collins,
*Computing with Continued Logarithms* (`arXiv:2602.07245`, 2026):
- Bihomographic step `M^x_n(y) = 1 + x y / n` and matrix `((1, 0, 0, n), (0, 0, 0, n))` (`eq:Mxn`).
- Finite Horner iteration and infinite tail series `y_n(x)` (`eq:yn`), recurrence
  `y_n(x) = M^x_n(y_{n+1}(x))`, base identity `y_1(x) = exp x`, and squaring range reduction
  `exp x = (exp (x / 2)) ^ 2`.
- Bounds `1 ≤ y_n(x) ≤ 1 + (exp x - 1) / n < 1 + 2 / n` for `0 ≤ x ≤ 1`, initial binary continued
  logarithm prefix `0` followed by `⌊log₂ n - 1⌋` ones for `n ≥ 2`, and tail transition matrix
  `M̂_n = prod₁^[⌊log₂ n - 1⌋] (prod₀ M_n)`.
- Interval propagation and termination (`Section 3.1.1`): `n(n+1)⋯(n+r-1) ε / x^r → ∞` as `r → ∞`,
  yielding a finite recursion depth `r` confining `y_n(x)` to radius `< ε` from the initial terms
  of `y_{n+r}(x)` alone.

## Source correspondence
- Section 3.1 (`eq:Mxn`, `eq:yn`): `expStepMatrix`, `expStep`, `expHorner`, `expTail`,
  `tendsto_expHorner`, `expTail_succ`, `expTail_one`, `exp_range_reduction`, `expTail_bounds`,
  `expTail_initial_prefix`, `expHatMatrix`, `expTail_hat_step`.
- Section 3.1.1 (`Termination`): `expStep_dist_le`, `expTail_interval_propagation`,
  `tendsto_exp_termination_factor`, `expTail_termination`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2602_07245

open Real Filter Topology

/-! ### Bihomographic Step and Tail Series (`eq:Mxn`, `eq:yn`) -/

/-- Bihomographic matrix `M_n = ((1, 0, 0, n), (0, 0, 0, n))` for `exp`. -/
def expStepMatrix (n : ℕ) : Matrix (Fin 2) (Fin 4) ℤ :=
  bihomMat 1 0 0 n 0 0 0 n

/-- Homographic exponential step `M^x_n(y) = 1 + x * y / n` (`eq:Mxn`). -/
noncomputable def expStep (n : ℕ) (x y : ℝ) : ℝ :=
  1 + x * y / (n : ℝ)

@[simp]
theorem bihomEvalZ_expStepMatrix {n : ℕ} (hn : n ≠ 0) (x y : ℝ) :
    bihomEvalZ (expStepMatrix n) x y = expStep n x y := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [expStepMatrix, bihomEvalZ_bihomMat, expStep, Int.cast_one, Int.cast_zero,
    Int.cast_natCast, one_mul, zero_mul, add_zero, zero_add]
  field_simp [hn']
  ring

/-- `r`-step Horner composition `M^x_n(M^x_{n+1}(⋯ M^x_{n+r-1}(1) ⋯))`. -/
noncomputable def expHorner : ℕ → ℕ → ℝ → ℝ
  | _, 0, _ => 1
  | n, r + 1, x => expStep n x (expHorner (n + 1) r x)

/-- Horner composition with an arbitrary terminal value `K` at depth `r`. -/
noncomputable def expHornerWith : ℕ → ℕ → ℝ → ℝ → ℝ
  | _, 0, _, K => K
  | n, r + 1, x, K => expStep n x (expHornerWith (n + 1) r x K)

private lemma ascFactorial_succ_left (n k : ℕ) :
    Nat.ascFactorial n (k + 1) = n * Nat.ascFactorial (n + 1) k := by
  induction k with
  | zero => simp [Nat.ascFactorial]
  | succ k ih =>
    rw [Nat.ascFactorial_succ, ih, Nat.ascFactorial_succ]
    ring

private lemma factorial_le_ascFactorial {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    k.factorial ≤ Nat.ascFactorial n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.ascFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma factorial_succ_le_ascFactorial {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (k + 1).factorial ≤ Nat.ascFactorial n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.ascFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- Partial-sum expansion of the `r`-step Horner iteration `expHorner n r x`. -/
theorem expHorner_eq_sum {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (x : ℝ) :
    expHorner n r x =
      1 + ∑ k ∈ Finset.range r, x ^ (k + 1) / ((Nat.ascFactorial n (k + 1) : ℕ) : ℝ) := by
  induction r generalizing n with
  | zero => simp [expHorner]
  | succ r ih =>
    rw [expHorner, ih (by omega), expStep, Finset.sum_range_succ', ascFactorial_succ_left n 0]
    simp only [mul_add, mul_one, div_eq_mul_inv, Nat.ascFactorial_zero]
    rw [add_mul,
      add_comm
        (∑ k ∈ Finset.range r, x ^ (k + 1 + 1) * ((Nat.ascFactorial n (k + 1 + 1) : ℕ) : ℝ)⁻¹)
        (x ^ (0 + 1) * ((n : ℕ) : ℝ)⁻¹)]
    congr 1
    congr 1
    · simp
    · rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ascFactorial_succ_left n (k + 1), Nat.cast_mul, pow_succ', mul_inv]
      ring

/-- Infinite tail series `y_n(x) = 1 + x / n + x² / (n(n+1)) + ⋯` (`eq:yn`). -/
noncomputable def expTail (n : ℕ) (x : ℝ) : ℝ :=
  1 + ∑' k : ℕ, x ^ (k + 1) / ((Nat.ascFactorial n (k + 1) : ℕ) : ℝ)

private lemma summable_expTail_terms {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Summable (fun k : ℕ ↦ x ^ (k + 1) / ((Nat.ascFactorial n (k + 1) : ℕ) : ℝ)) := by
  have hsum : Summable (fun k : ℕ ↦ |x| ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial |x|).comp_injective (add_left_injective 1)
  refine Summable.of_norm_bounded hsum fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hle : ((k + 1).factorial : ℝ) ≤ ((Nat.ascFactorial n (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast factorial_le_ascFactorial hn (k + 1)
  exact div_le_div_of_nonneg_left (by positivity) hfac_pos hle

/-- Limit of finite Horner compositions equals `expTail n x` (`eq:yn`). -/
theorem tendsto_expHorner {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Tendsto (fun r ↦ expHorner n r x) atTop (𝓝 (expTail n x)) := by
  simp_rw [expHorner_eq_sum hn]
  exact tendsto_const_nhds.add (summable_expTail_terms hn x).hasSum.tendsto_sum_nat

/-- Recursive identity `y_n(x) = M^x_n(y_{n+1}(x))` (line 276). -/
theorem expTail_succ {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    expTail n x = expStep n x (expTail (n + 1) x) := by
  have hlim₁ := tendsto_expHorner hn x
  have hlim₂ : Tendsto (fun r ↦ expHorner n (r + 1) x) atTop (𝓝 (expTail n x)) :=
    hlim₁.comp (tendsto_add_atTop_nat 1)
  have hlim₃ : Tendsto (fun r ↦ expStep n x (expHorner (n + 1) r x)) atTop
      (𝓝 (expStep n x (expTail (n + 1) x))) := by
    unfold expStep
    exact tendsto_const_nhds.add
      ((tendsto_const_nhds.mul (tendsto_expHorner (by omega) x)).div_const _)
  exact tendsto_nhds_unique hlim₂ hlim₃

/-- Base identity `y_1(x) = exp x` (line 276). -/
theorem expTail_one (x : ℝ) : expTail 1 x = Real.exp x := by
  have hexp : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hexp' : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ))
      ((Real.exp x - 1) + ∑ k ∈ Finset.range 1, x ^ k / (k.factorial : ℝ)) := by
    simpa [Finset.sum_range_one] using hexp
  have hsplit := (hasSum_nat_add_iff 1).mpr hexp'
  have hcongr : (fun k : ℕ ↦ x ^ (k + 1) / ((Nat.ascFactorial 1 (k + 1) : ℕ) : ℝ)) =
      (fun k : ℕ ↦ x ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ)) := by
    ext k
    rw [Nat.one_ascFactorial]
  rw [expTail, hcongr, hsplit.tsum_eq]
  ring

/-- Range reduction `exp x = (exp (x / 2)) ^ 2` for `x ∉ [0, 1]` (line 257). -/
theorem exp_range_reduction (x : ℝ) : Real.exp x = (Real.exp (x / 2)) ^ 2 := by
  rw [sq, ← Real.exp_add, add_halves]

/-! ### Bounds and Initial Continued Logarithm Prefix (Lines 277–290) -/

/-- Bounds `1 ≤ y_n(x) ≤ 1 + (exp x - 1) / n < 1 + 2 / n` for `1 ≤ n` and `0 ≤ x ≤ 1`, with
strict inequality `1 < y_n(x)` whenever `0 < x ≤ 1` (lines 277–280). -/
theorem expTail_bounds {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 ≤ expTail n x ∧
    expTail n x ≤ 1 + (Real.exp x - 1) / (n : ℝ) ∧
    expTail n x < 1 + 2 / (n : ℝ) ∧
    (0 < x → 1 < expTail n x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum := summable_expTail_terms hn x
  have hnonneg : 0 ≤ ∑' k : ℕ, x ^ (k + 1) / ((Nat.ascFactorial n (k + 1) : ℕ) : ℝ) :=
    tsum_nonneg fun k ↦ by positivity
  have h1_sum : Summable (fun k : ℕ ↦ x ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ)) :=
    (Real.summable_pow_div_factorial x).comp_injective (add_left_injective 1)
  have h1_tsum : ∑' k : ℕ, x ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ) = Real.exp x - 1 := by
    have hexp : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    have hexp' : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ))
        ((Real.exp x - 1) + ∑ k ∈ Finset.range 1, x ^ k / (k.factorial : ℝ)) := by
      simpa [Finset.sum_range_one] using hexp
    exact ((hasSum_nat_add_iff 1).mpr hexp').tsum_eq
  have hterm_le : ∀ k : ℕ,
      x ^ (k + 1) / ((Nat.ascFactorial n (k + 1) : ℕ) : ℝ) ≤
        (x ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ)) / (n : ℝ) := by
    intro k
    rw [ascFactorial_succ_left, Nat.cast_mul, div_div]
    have hfac : ((k + 1).factorial : ℝ) ≤ ((Nat.ascFactorial (n + 1) k : ℕ) : ℝ) := by
      exact_mod_cast factorial_succ_le_ascFactorial (by omega : 2 ≤ n + 1) k
    have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hfac_pos hn_pos) (by nlinarith)
  have hupper_tsum : ∑' k : ℕ, x ^ (k + 1) / ((Nat.ascFactorial n (k + 1) : ℕ) : ℝ) ≤
      (Real.exp x - 1) / (n : ℝ) := by
    rw [← h1_tsum, ← tsum_div_const]
    exact hsum.tsum_le_tsum hterm_le (h1_sum.div_const _)
  have hexp_lt3 : Real.exp x < 3 := lt_of_le_of_lt (Real.exp_le_exp.mpr hx1) Real.exp_one_lt_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold expTail; linarith
  · unfold expTail; linarith
  · unfold expTail
    have : (Real.exp x - 1) / (n : ℝ) < 2 / (n : ℝ) := div_lt_div_of_pos_right (by linarith) hn_pos
    linarith
  · intro hx_pos
    unfold expTail
    have h0_pos : 0 < x ^ 1 / ((Nat.ascFactorial n 1 : ℕ) : ℝ) := by
      simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.mul_one]
      positivity
    have hle0 : x ^ 1 / ((Nat.ascFactorial n 1 : ℕ) : ℝ) ≤
        ∑' k : ℕ, x ^ (k + 1) / ((Nat.ascFactorial n (k + 1) : ℕ) : ℝ) :=
      hsum.le_tsum 0 (fun k _ ↦ by positivity)
    linarith

/-- Transition matrix `M̂_n = prod₁^[⌊log₂ n - 1⌋] (prod₀ M_n)` after emitting the initial continued
logarithm prefix `0` followed by `⌊log₂ n - 1⌋` ones (line 289). -/
def expHatMatrix (n : ℕ) : Matrix (Fin 2) (Fin 4) ℤ :=
  prod₁^[Nat.log 2 n - 1] (prod₀ (expStepMatrix n))

/-- For `n ≥ 2` and `0 < x ≤ 1`, `y_n(x)` satisfies `1 < y_n(x) < 2` and `(y_n(x) - 1)⁻¹ > n / 2`,
so its binary continued logarithm begins with `0` followed by `k = Nat.log 2 n - 1` ones, and the
remaining tail equals `M̂_n(x, y_{n+1}(x))` (lines 281–290). -/
theorem expTail_initial_prefix {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    let k := Nat.log 2 n - 1
    let prefixBits : List (Fin 2) := 0 :: List.replicate k 1
    1 < expTail n x ∧
    expTail n x < 2 ∧
    (n : ℝ) / 2 < (expTail n x - 1)⁻¹ ∧
    (∀ (i : ℕ) (hi : i < prefixBits.length), dynCLStream (expTail n x) i = prefixBits[i]) ∧
    evalDynCLWith prefixBits (bihomEvalZ (expHatMatrix n) x (expTail (n + 1) x)) = expTail n x := by
  obtain ⟨_, _, hlt_2n, hgt1_fn⟩ := expTail_bounds (by omega : 1 ≤ n) hx0.le hx1
  have hgt1 : 1 < expTail n x := hgt1_fn hx0
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt2 : expTail n x < 2 := by
    have : 2 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hn_ge2
    linarith
  have hsub_pos : 0 < expTail n x - 1 := by linarith
  have hsub_lt : expTail n x - 1 < 2 / (n : ℝ) := by linarith
  have hinv_gt : (n : ℝ) / 2 < (expTail n x - 1)⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hsub_pos]
    simpa [inv_div] using hsub_lt
  set k := Nat.log 2 n - 1
  have hk_add : k + 1 = Nat.log 2 n := by
    have hlog_pos : 1 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ n)
    omega
  have hpow_le_n : 2 ^ (k + 1) ≤ n := by
    rw [hk_add]
    exact Nat.pow_log_le_self 2 (by omega)
  have hpow_le_half : (2 : ℝ) ^ k ≤ (n : ℝ) / 2 := by
    have hcast : (2 : ℝ) ^ (k + 1) ≤ (n : ℝ) := by exact_mod_cast hpow_le_n
    rw [pow_succ'] at hcast
    linarith
  have hrem_ge : (2 : ℝ) ^ k ≤ (expTail n x - 1)⁻¹ := le_trans hpow_le_half hinv_gt.le
  have hstep0 : dynStep (expTail n x) = (expTail n x - 1)⁻¹ :=
    (dynStep_of_gt_one_lt_two hgt1 hlt2).2.1
  have hbit0 : dynBit (expTail n x) = 0 :=
    (dynStep_of_gt_one_lt_two hgt1 hlt2).1
  set r := (expTail n x - 1)⁻¹ / (2 : ℝ) ^ k
  have hr_ge1 : 1 ≤ r := (one_le_div (by positivity)).mpr hrem_ge
  have hrem_eq : (expTail n x - 1)⁻¹ = (2 : ℝ) ^ k * r := by
    simp only [r]
    field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
  obtain ⟨_, hones⟩ := dynOrbit_two_pow_mul hr_ge1 k
  have horb_shift : ∀ m : ℕ, dynOrbit (m + 1) (expTail n x) = dynOrbit m ((expTail n x - 1)⁻¹) := by
    intro m
    rw [dynOrbit_succ, hstep0]
  have hrec := expTail_succ (by omega : 1 ≤ n) x
  have hden_ne : bihomDen ((expStepMatrix n).map (Int.cast : ℤ → ℝ)) x (expTail (n + 1) x) ≠ 0 := by
    simp only [expStepMatrix, bihomDen_def, bihomMat_def, Matrix.map_apply, Matrix.of_apply,
      Int.cast_zero, Int.cast_natCast, zero_mul, add_zero]
    positivity
  have hne1 : bihomEval ((expStepMatrix n).map (Int.cast : ℤ → ℝ)) x (expTail (n + 1) x) ≠ 1 := by
    rw [← bihomEvalZ_def, bihomEvalZ_expStepMatrix (by omega), ← hrec]
    linarith
  have hhat_eval :
      bihomEvalZ (expHatMatrix n) x (expTail (n + 1) x) = (expTail n x - 1)⁻¹ / (2 : ℝ) ^ k := by
    simp only [expHatMatrix, bihomEvalZ_def, map_iterate_prod₁_int, map_prod₀_int,
      bihomEval_iterate_prod₁, bihomEval_prod₀ _ hden_ne hne1]
    rw [← bihomEvalZ_def, bihomEvalZ_expStepMatrix (by omega), ← hrec]
  refine ⟨hgt1, hlt2, hinv_gt, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => simp [dynCLStream_def, dynOrbit_zero, hbit0]
    | succ i =>
      simp only [List.length_cons, List.length_replicate] at hi
      have hi' : i < k := Nat.lt_of_succ_lt_succ hi
      simp only [dynCLStream_def, horb_shift i, hrem_eq, List.getElem_cons_succ,
        List.getElem_replicate]
      exact hones i hi'
  · simp only [evalDynCLWith_cons, zero_ne_one, ↓reduceIte]
    rw [hhat_eval]
    have hpos_div : 0 < (expTail n x - 1)⁻¹ / (2 : ℝ) ^ k := by positivity
    have hrep : ∀ (m : ℕ) (t : ℝ), evalDynCLWith (List.replicate m 1) t = (2 : ℝ) ^ m * t := by
      intro m t
      induction m with
      | zero => simp [evalDynCLWith_nil]
      | succ m ihm => simp [List.replicate_succ, evalDynCLWith_cons, ihm, pow_succ', mul_assoc]
    rw [hrep]
    have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hcancel : (2 : ℝ) ^ k * ((expTail n x - 1)⁻¹ / (2 : ℝ) ^ k) = (expTail n x - 1)⁻¹ :=
      mul_div_cancel₀ _ hpow_ne
    rw [hcancel, inv_inv]
    ring

/-! ### Termination of Exponential Evaluation (`Section 3.1.1`, Lines 293–315) -/

/-- One-step interval propagation (lines 301–306): if `|y_{n+1}(x) - K'| < n ε / x`, then
`|y_n(x) - M^x_n(K')| < ε`. -/
theorem expStep_interval_step {n : ℕ} (hn : 1 ≤ n) {x ε K' : ℝ} (hx : 0 < x)
    (hbound : |expTail (n + 1) x - K'| < (n : ℝ) * ε / x) :
    |expTail n x - expStep n x K'| < ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [expTail_succ hn x]
  have hdiff : expStep n x (expTail (n + 1) x) - expStep n x K' =
      (x / (n : ℝ)) * (expTail (n + 1) x - K') := by
    simp only [expStep]; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  rw [lt_div_iff₀ hx] at hbound
  rw [div_mul_eq_mul_div, div_lt_iff₀ hn_pos]
  nlinarith

/-- `r`-step interval propagation (line 309): if
`|y_{n+r}(x) - K''| < n(n+1)⋯(n+r-1) ε / x^r`, then `|y_n(x) - expHornerWith n r x K''| < ε`. -/
theorem expTail_interval_propagation {n : ℕ} (hn : 1 ≤ n) (r : ℕ) {x ε K'' : ℝ} (hx : 0 < x)
    (hbound : |expTail (n + r) x - K''| < ((Nat.ascFactorial n r : ℕ) : ℝ) * ε / x ^ r) :
    |expTail n x - expHornerWith n r x K''| < ε := by
  induction r generalizing n ε K'' with
  | zero =>
    simpa [expHornerWith, Nat.ascFactorial] using hbound
  | succ r ih =>
    rw [expHornerWith]
    apply expStep_interval_step hn hx
    apply ih (by omega)
    have h_eq : n + (r + 1) = (n + 1) + r := by omega
    rw [← h_eq]
    rw [ascFactorial_succ_left, Nat.cast_mul, pow_succ'] at hbound
    have hrew : ((n : ℝ) * ((Nat.ascFactorial (n + 1) r : ℕ) : ℝ)) * ε / (x * x ^ r) =
        ((Nat.ascFactorial (n + 1) r : ℕ) : ℝ) * ((n : ℝ) * ε / x) / x ^ r := by
      field_simp [hx.ne', (pow_pos hx r).ne']
    rwa [hrew] at hbound

/-- Divergence of the radius amplification factor `n(n+1)⋯(n+r-1) ε / x^r → ∞` as `r → ∞` for
`0 < x ≤ 1` and `ε > 0` (line 311). -/
theorem tendsto_exp_termination_factor {n : ℕ} (hn : 1 ≤ n) {x ε : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hε : 0 < ε) :
    Tendsto (fun r : ℕ ↦ ((Nat.ascFactorial n r : ℕ) : ℝ) * ε / x ^ r) atTop atTop := by
  have hge : ∀ r : ℕ, (r : ℝ) * ε ≤ ((Nat.ascFactorial n r : ℕ) : ℝ) * ε / x ^ r := by
    intro r
    have hxp : 0 < x ^ r := pow_pos hx0 r
    have hxle : x ^ r ≤ 1 := pow_le_one₀ hx0.le hx1
    have hasc : r ≤ Nat.ascFactorial n r := by
      cases r with
      | zero => simp
      | succ r =>
        calc r + 1 ≤ (r + 1).factorial := Nat.self_le_factorial _
          _ ≤ Nat.ascFactorial n (r + 1) := factorial_le_ascFactorial hn (r + 1)
    have hascR : (r : ℝ) ≤ ((Nat.ascFactorial n r : ℕ) : ℝ) := by exact_mod_cast hasc
    calc (r : ℝ) * ε ≤ ((Nat.ascFactorial n r : ℕ) : ℝ) * ε :=
          mul_le_mul_of_nonneg_right hascR hε.le
      _ ≤ ((Nat.ascFactorial n r : ℕ) : ℝ) * ε / x ^ r :=
          le_div_self (by positivity) hxp hxle
  exact tendsto_atTop_mono hge (tendsto_natCast_atTop_atTop.atTop_mul_const hε)

/-- Termination theorem (`Section 3.1.1`, lines 296–315): for any `n ≥ 1`, `0 < x ≤ 1`, and
`ε > 0`, there exists a finite recursion depth `r` at which the known initial bound
`1 ≤ y_{n+r}(x) < 1 + 2 / (n + r)` confines `y_n(x)` within `< ε` of the midpoint estimate
`K = expHornerWith n r x (1 + 1 / (n + r))` without recursing into `y_{n+r+1}(x)`. -/
theorem expTail_termination {n : ℕ} (hn : 1 ≤ n) {x ε : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hε : 0 < ε) :
    ∃ r : ℕ, |expTail n x - expHornerWith n r x (1 + 1 / ((n + r : ℕ) : ℝ))| < ε := by
  have hdiv := tendsto_exp_termination_factor hn hx0 hx1 hε
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hdiv) 3)
  refine ⟨r, ?_⟩
  apply expTail_interval_propagation hn r hx0
  obtain ⟨hge1, _, hlt_2nr, _⟩ := expTail_bounds (by omega : 1 ≤ n + r) hx0.le hx1
  have hnr_pos : (0 : ℝ) < ((n + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr_ge1 : (1 : ℝ) ≤ ((n + r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + r by omega)
  have htwo_div : 2 / ((n + r : ℕ) : ℝ) = 1 / ((n + r : ℕ) : ℝ) + 1 / ((n + r : ℕ) : ℝ) := by
    ring
  have habs : |expTail (n + r) x - (1 + 1 / ((n + r : ℕ) : ℝ))| ≤ 1 / ((n + r : ℕ) : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have h1_le1 : 1 / ((n + r : ℕ) : ℝ) ≤ 1 := (div_le_one hnr_pos).mpr hnr_ge1
  exact lt_of_le_of_lt (le_trans habs h1_le1) (by linarith [hr r le_rfl])

end Papers.arxiv_2602_07245
