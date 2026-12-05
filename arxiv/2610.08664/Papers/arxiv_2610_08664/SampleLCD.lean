module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R. Albrecht, Benjamin Benčina,
   Russell W. F. Lai, "Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes
   in Odd Characteristic", arXiv:2610.08664 (v1), https://arxiv.org/abs/2610.08664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08664.LCDFactorSampling

import PaperLib.Algebra.BigOperators.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Uniform LCD Sampling, Typed Equidistribution, and Failure / TV Bounds

Formalizes Section 3.3.1 (`def:algo:samplelcd`, `fig:algo:samplelcd`, `lem:algo:samplelcd`, and
`rem:algo:samplelcd`) of Albrecht–Benčina–Lai (`arXiv:2610.08664v1`, plus `hollow.py` L11–32) under
standard Lean axioms:

1. **Retry and conditioned-option PMFs**: `retryPMF` (bounded rejection loop) and `condSomePMF`
   (conditioning `PMF (Option α)` on `some`), showing `condSomePMF (retryPMF m step) =
   condSomePMF step` for `1 ≤ m`.
2. **Direct typed LCD equidistribution**: proved directly from `Submodule.lcdTypedMass_def` and
   `Submodule.lcdMass_def` across all four parity regimes of `(k, n)`:
   `1 / 2 - q ^ (-k / 2) ≤ lcdTypedMass / lcdMass` and
   `|lcdTypedMass 1 - lcdTypedMass (-1)| / lcdMass ≤ 2 * q ^ (-k / 2)`.
3. **`SampleLCD` and `lem:algo:samplelcd`**: correctness on support, Weierstrass full-rank bound,
   exact single-trial success formula, non-abortion, failure-probability bounds (both outside
   `(2, 1, IsSquare (-1))` via `lcdFactor` and unconditionally via `1 / 2 ≤ lcdProb`), and exact
   output distribution `typedHollowMatPMF K n k 0 χ`.
4. **`rem:algo:samplelcd`**: `sampleLCDUntyped` (exact `hollowMatPMF K n k 0`, zero L1 distance)
   and `sampleLCDCoinFlip` (fair coin flip on `χ ∈ {±1}`, TV distance at most `q ^ (-k / 2)`).

## Source correspondence

* `self-orthogonal.tex` (`arXiv:2610.08664v1`), `hollow.py`:
  `\label{def:algo:samplelcd}`, `\label{fig:algo:samplelcd}`, `\label{lem:algo:samplelcd}`,
  `\label{rem:algo:samplelcd}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_08664

open Matrix Submodule
open scoped Matrix BigOperators ENNReal NNReal

/-! ### 1. Shared Retry and Conditioned-Option PMF Combinators -/

section RetryAndCondPMF

/-- Bounded `trials`-step rejection loop over an optional trial distribution `step`: aborts with
`none` if `trials = 0`, otherwise runs `step` and returns `some a` immediately or recurses on
`none`. -/
def retryPMF {α : Type*} : ℕ → PMF (Option α) → PMF (Option α)
  | 0, _ => PMF.pure none
  | m + 1, step =>
      step.bind fun o ↦ match o with
        | some a => PMF.pure (some a)
        | none => retryPMF m step

/-- Base case `retryPMF 0 step = PMF.pure none`. -/
@[simp] theorem retryPMF_zero {α : Type*} (step : PMF (Option α)) :
    retryPMF 0 step = PMF.pure none := retryPMF.eq_1 step

/-- Step recurrence for `retryPMF`. -/
theorem retryPMF_succ {α : Type*} (m : ℕ) (step : PMF (Option α)) :
    retryPMF (m + 1) step =
      step.bind fun o ↦ match o with
        | some a => PMF.pure (some a)
        | none => retryPMF m step := by
  rw [retryPMF.eq_2]; rfl

/-- Abort probability of `retryPMF m step` equals `step none ^ m`. -/
@[simp] theorem retryPMF_none {α : Type*} (m : ℕ) (step : PMF (Option α)) :
    retryPMF m step none = step none ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [retryPMF_succ, PMF.bind_apply, tsum_eq_single none]
      · simp [ih, pow_succ']
      · rintro (_ | a) ha
        · exact (ha rfl).elim
        · simp

/-- Output probability of `some a` under `retryPMF m step`. -/
theorem retryPMF_some {α : Type*} (m : ℕ) (step : PMF (Option α)) (a : α) :
    retryPMF m step (some a) = step (some a) * ∑ i ∈ Finset.range m, step none ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [retryPMF_succ, PMF.bind_apply, tsum_eq_add_tsum_ite none]
      dsimp only
      rw [ih]
      have hsum :
          step none * (step (some a) * ∑ i ∈ Finset.range m, step none ^ i) +
            ∑' x : Option α, (@ite ℝ≥0∞ (x = none) (Classical.propDecidable _) 0 (step x *
              (match x with
                | some b => PMF.pure (some b)
                | none => retryPMF m step) (some a))) =
          step none * (step (some a) * ∑ i ∈ Finset.range m, step none ^ i) +
            step (some a) := by
        congr 1; rw [tsum_eq_single (some a)]
        · simp
        · rintro (_ | b) hb
          · simp
          · simp [PMF.pure_apply_of_ne _ _
              (mt Option.some.inj (fun h ↦ hb (congrArg some h.symm)))]
      refine hsum.trans ?_
      rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one]
      simp_rw [pow_succ']; rw [← Finset.mul_sum]; ring

/-- If `step none < 1` and `1 ≤ m`, then `retryPMF m step none < 1`. -/
theorem retryPMF_none_lt_one {α : Type*} {m : ℕ} {step : PMF (Option α)} (hm : 1 ≤ m)
    (h : step none < 1) : retryPMF m step none < 1 := by
  rw [retryPMF_none]
  exact pow_lt_one₀ bot_le h (by omega)

/-- Any `some a` in the support of `retryPMF m step` lies in `step.support`. -/
theorem retryPMF_support_some {α : Type*} {m : ℕ} {step : PMF (Option α)}
    {a : α} (ha : some a ∈ (retryPMF m step).support) : some a ∈ step.support := by
  rw [PMF.mem_support_iff, retryPMF_some] at ha
  rw [PMF.mem_support_iff]
  intro h0
  exact ha (by simp [h0])

/-- For `1 ≤ m`, `some a` lies in the support of `retryPMF m step` iff it lies in
`step.support`. -/
theorem mem_support_retryPMF_some_iff {α : Type*} {m : ℕ} {step : PMF (Option α)} (hm : 1 ≤ m)
    (a : α) : some a ∈ (retryPMF m step).support ↔ some a ∈ step.support := by
  refine ⟨retryPMF_support_some, fun ha ↦ ?_⟩
  rw [PMF.mem_support_iff] at ha ⊢
  rw [retryPMF_some]
  have h1 : (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range m, step none ^ i :=
    (pow_zero (step none)).symm.trans_le
      (Finset.single_le_sum (f := fun i ↦ step none ^ i) (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr hm))
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr ha) (by simpa using mul_le_mul' le_rfl h1))

private lemma tsum_some_eq_one_sub_none {α : Type*} (μ : PMF (Option α)) :
    ∑' a : α, μ (some a) = 1 - μ none := by
  have hsplit := tsum_eq_add_tsum_ite (f := μ) none
  rw [μ.tsum_coe] at hsplit
  let g : Option α → ℝ≥0∞ := fun x ↦ @ite ℝ≥0∞ (x = none) (Classical.propDecidable _) 0 (μ x)
  have h0 : (∑' a : α, μ (some a)) = ∑' a : α, g (some a) := by simp [g]
  have hinj : (∑' a : α, g (some a)) = ∑' x : Option α, g x := by
    refine Function.Injective.tsum_eq (Option.some_injective α) ?_
    rintro (_ | a) hx
    · simp [g] at hx
    · exact ⟨a, rfl⟩
  exact ENNReal.eq_sub_of_add_eq (μ.apply_ne_top none)
    (by rw [add_comm, h0, hinj]; exact hsplit.symm)

/-- Conditioned `PMF α` obtained by conditioning `μ : PMF (Option α)` on `some` when
`μ none ≠ 1`. -/
def condSomePMF {α : Type*} (μ : PMF (Option α)) (h : μ none ≠ 1) : PMF α :=
  ⟨fun a ↦ μ (some a) / (1 - μ none), CompleteLattice.summable.hasSum_iff.2 <| by
    have hlt : μ none < 1 := (μ.coe_le_one none).lt_of_ne h
    have hpos : 1 - μ none ≠ 0 := (tsub_pos_iff_lt.mpr hlt).ne'
    have htop : 1 - μ none ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, tsum_some_eq_one_sub_none, ENNReal.mul_inv_cancel hpos htop]⟩

/-- Pointwise evaluation of `condSomePMF μ h`. -/
@[simp] theorem condSomePMF_apply {α : Type*} (μ : PMF (Option α)) (h : μ none ≠ 1) (a : α) :
    condSomePMF μ h a = μ (some a) / (1 - μ none) := by
  rw [condSomePMF.eq_1]
  rfl

private lemma pow_add_one_sub_mul_geom_sum (p : ℝ≥0∞) (hp : p ≤ 1) (m : ℕ) :
    p ^ m + (1 - p) * ∑ i ∈ Finset.range m, p ^ i = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, pow_succ', add_right_comm]
      have hstep : p * p ^ m + (1 - p) * p ^ m = p ^ m := by
        rw [← add_mul, add_tsub_cancel_of_le hp, one_mul]
      rw [hstep, ih]

/-- Conditioning `retryPMF m step` on `some` recovers `condSomePMF step` for all `1 ≤ m`. -/
theorem condSomePMF_retryPMF {α : Type*} {m : ℕ} (hm : 1 ≤ m) (step : PMF (Option α))
    (h : retryPMF m step none ≠ 1) (hstep : step none ≠ 1) :
    condSomePMF (retryPMF m step) h = condSomePMF step hstep := by
  ext a
  rw [condSomePMF_apply, condSomePMF_apply, retryPMF_some, retryPMF_none]
  set S : ℝ≥0∞ := ∑ i ∈ Finset.range m, step none ^ i
  have hp1 : step none ≤ 1 := step.coe_le_one none
  have hden : 1 - step none ^ m = (1 - step none) * S := by
    have hpow_top : step none ^ m ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one' hp1 m)
    exact (ENNReal.eq_sub_of_add_eq hpow_top
      (by rw [add_comm, pow_add_one_sub_mul_geom_sum _ hp1 m])).symm
  have hS0 : S ≠ 0 := by
    have h1 : (1 : ℝ≥0∞) ≤ S :=
      (pow_zero (step none)).symm.trans_le
        (Finset.single_le_sum (f := fun i ↦ step none ^ i) (fun _ _ ↦ bot_le)
          (Finset.mem_range.mpr hm))
    exact (zero_lt_one.trans_le h1).ne'
  have hStop : S ≠ ∞ := by
    rw [← lt_top_iff_ne_top]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦
      lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one' hp1 i))
  have h1p0 : 1 - step none ≠ 0 := (tsub_pos_iff_lt.mpr (hp1.lt_of_ne hstep)).ne'
  have h1ptop : 1 - step none ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [hden, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl h1p0) (Or.inl h1ptop), mul_assoc, mul_left_comm S,
    ENNReal.mul_inv_cancel hS0 hStop, mul_one]

end RetryAndCondPMF

/-! ### 2. Direct Algebraic Typed LCD Equidistribution (`lem:algo:samplelcd` Step) -/

section TypedLCDEquidistribution

private lemma sign_pow_pm_one_rat {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (j : ℕ) :
    (ε : ℚ) ^ j = 1 ∨ (ε : ℚ) ^ j = -1 := by
  have hsq : ((ε : ℚ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    rcases hε with rfl | rfl <;> norm_num
  exact sq_eq_one_iff.mp hsq

private lemma mul_sign_pow_pm_one_rat {ε χ : ℤ} (hε : ε = 1 ∨ ε = -1) (hχ : χ = 1 ∨ χ = -1)
    (j : ℕ) : (χ : ℚ) * (ε : ℚ) ^ j = 1 ∨ (χ : ℚ) * (ε : ℚ) ^ j = -1 := by
  rcases hχ with rfl | rfl <;> rcases sign_pow_pm_one_rat hε j with hs | hs <;> simp [hs]

private lemma pow_three_le_q_pow_rat {q : ℕ} (hq : 3 ≤ q) {m : ℕ} (hm : 1 ≤ m) :
    (3 : ℚ) ≤ (q : ℚ) ^ m := by
  have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  calc (3 : ℚ) = (3 : ℚ) ^ 1 := (pow_one 3).symm
    _ ≤ (q : ℚ) ^ 1 := pow_le_pow_left₀ (by norm_num) hq3 1
    _ ≤ (q : ℚ) ^ m := pow_le_pow_right₀ (by linarith) hm

private lemma qBinom_sq_pos_rat (q : ℕ) {M R : ℕ} (hRM : R ≤ M) :
    (0 : ℚ) < qBinom ((q : ℚ) ^ 2) M R := by
  have hmap : ((qBinom (q ^ 2) M R : ℕ) : ℚ) = qBinom ((q : ℚ) ^ 2) M R := by
    have h := RingHom.map_qBinom (Nat.castRingHom ℚ) (q ^ 2) M R
    change ((qBinom (q ^ 2) M R : ℕ) : ℚ) = qBinom (((q ^ 2 : ℕ) : ℚ)) M R at h
    rwa [Nat.cast_pow] at h
  rw [← hmap]
  exact_mod_cast Nat.qBinom_pos (q ^ 2) hRM

private lemma q_pow_add_sign_ge_two {q m : ℕ} {s : ℚ} (hq : 3 ≤ q) (hm : 1 ≤ m)
    (hs : s = 1 ∨ s = -1) : (2 : ℚ) ≤ (q : ℚ) ^ m + s := by
  have hqm := pow_three_le_q_pow_rat hq hm
  rcases hs with rfl | rfl <;> linarith

private lemma q_pow_sub_sign_ge_two {q m : ℕ} {s : ℚ} (hq : 3 ≤ q) (hm : 1 ≤ m)
    (hs : s = 1 ∨ s = -1) : (2 : ℚ) ≤ (q : ℚ) ^ m - s := by
  have hqm := pow_three_le_q_pow_rat hq hm
  rcases hs with rfl | rfl <;> linarith

/-- Positivity of `Submodule.lcdTypedMass q ε n k χ` for `3 ≤ q`, `2 * k ≤ n`, `ε ∈ {±1}`,
`χ ∈ {±1}`, and `k = 0 → χ = 1`. -/
theorem lcdTypedMass_pos {q n k : ℕ} {ε χ : ℤ} (hq : 3 ≤ q) (hk : 2 * k ≤ n)
    (hε : ε = 1 ∨ ε = -1) (hχ : χ = 1 ∨ χ = -1) (hk0 : k = 0 → χ = 1) :
    (0 : ℚ) < Submodule.lcdTypedMass q ε n k χ := by
  rw [Submodule.lcdTypedMass_def]
  by_cases hkz : k = 0
  · simp [hkz, hk0 hkz]
  · have hnk : ¬ n < k := by omega
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
    simp only [hkz, hnk, ↓reduceIte]
    split_ifs with h1 h2 h3
    · have hB := qBinom_sq_pos_rat q (by omega : (k - 1) / 2 ≤ n / 2 - 1)
      have hD := q_pow_sub_sign_ge_two hq (by omega : 1 ≤ n / 2) (sign_pow_pm_one_rat hε (n / 2))
      positivity
    · have hB := qBinom_sq_pos_rat q (by omega : (k - 1) / 2 ≤ (n - 1) / 2)
      have hD := q_pow_add_sign_ge_two hq (by omega : 1 ≤ (n - k) / 2)
        (mul_sign_pow_pm_one_rat hε hχ ((n - k) / 2))
      positivity
    · have hB := qBinom_sq_pos_rat q (by omega : k / 2 ≤ (n - 1) / 2)
      have hD := q_pow_add_sign_ge_two hq (by omega : 1 ≤ k / 2)
        (mul_sign_pow_pm_one_rat hε hχ (k / 2))
      positivity
    · have hB := qBinom_sq_pos_rat q (by omega : k / 2 ≤ n / 2)
      have hD1 := q_pow_add_sign_ge_two hq (by omega : 1 ≤ k / 2)
        (mul_sign_pow_pm_one_rat hε hχ (k / 2))
      have hD2 := q_pow_add_sign_ge_two hq (by omega : 1 ≤ (n - k) / 2)
        (mul_sign_pow_pm_one_rat hε hχ ((n - k) / 2))
      have hDen := q_pow_add_sign_ge_two hq (by omega : 1 ≤ n / 2) (sign_pow_pm_one_rat hε (n / 2))
      positivity

/-- Positivity of `Submodule.lcdMass q ε n k` for `3 ≤ q`, `2 * k ≤ n`, `ε ∈ {±1}`. -/
theorem lcdMass_pos {q n k : ℕ} {ε : ℤ} (hq : 3 ≤ q) (hk : 2 * k ≤ n) (hε : ε = 1 ∨ ε = -1) :
    (0 : ℚ) < Submodule.lcdMass q ε n k := by
  rw [← Submodule.lcdTypedMass_pos_add_neg hq (by omega) hε]
  have h1 := lcdTypedMass_pos hq hk hε (Or.inl rfl) (fun _ ↦ rfl)
  by_cases hkz : k = 0
  · subst hkz
    have h0 : Submodule.lcdTypedMass q ε n 0 (-1) = 0 := by
      rw [Submodule.lcdTypedMass_def]; simp
    linarith
  · have h2 := lcdTypedMass_pos hq hk hε (Or.inr rfl) (fun h ↦ (hkz h).elim); linarith

private lemma abs_half_add_sign_div_sub_half {qpow qp B s : ℚ} (hqpow : qpow ≠ 0) (hB : B ≠ 0)
    (hqp : 0 < qp) (hs : s = 1 ∨ s = -1) :
    |((1 / 2 : ℚ) * qpow * (qp + s) * B) / (qpow * qp * B) - 1 / 2| = 1 / (2 * qp) := by
  have hid : ((1 / 2 : ℚ) * qpow * (qp + s) * B) / (qpow * qp * B) - 1 / 2 = s / (2 * qp) := by
    field_simp [hqpow, hB, hqp.ne']
    ring
  rw [hid, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 * qp)]
  rcases hs with rfl | rfl <;> simp

private lemma lcdTypedMass_div_lcdMass_even_even_rat {q m r : ℕ} {ε χ : ℤ} (hq : 3 ≤ q)
    (hr1 : 1 ≤ r) (hrm : 2 * r ≤ m) (hε : ε = 1 ∨ ε = -1) (hχ : χ = 1 ∨ χ = -1) :
    |Submodule.lcdTypedMass q ε (2 * m) (2 * r) χ / Submodule.lcdMass q ε (2 * m) (2 * r) -
        1 / 2| ≤ 1 / (q : ℚ) ^ r := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hBin := qBinom_sq_pos_rat q (by omega : r ≤ m)
  have hden := q_pow_add_sign_ge_two hq (by omega : 1 ≤ m) (sign_pow_pm_one_rat hε m)
  have hqpow0 : (q : ℚ) ^ (2 * r * (2 * m - 2 * r) / 2) ≠ 0 := pow_ne_zero _ hq0.ne'
  set b := m - r
  have hbm : r + b = m := by omega
  rw [Submodule.lcdTypedMass_def, Submodule.lcdMass_def]
  simp only [show 2 * r ≠ 0 by omega, show ¬ 2 * m < 2 * r by omega,
    show (2 * r) % 2 = 0 by omega, show (2 * m) % 2 = 0 by omega,
    show (0 : ℕ) ≠ 1 by decide, false_and, and_false, ↓reduceIte,
    show 2 * m / 2 = m by omega, show 2 * r / 2 = r by omega,
    show (2 * m - 2 * r) / 2 = b by omega]
  set s₁ : ℚ := (χ : ℚ) * (ε : ℚ) ^ r
  set s₂ : ℚ := (χ : ℚ) * (ε : ℚ) ^ b
  set s : ℚ := (ε : ℚ) ^ m
  have hs_mul : s₁ * s₂ = s := by
    have hχ2 : (χ : ℚ) ^ 2 = 1 := by rcases hχ with rfl | rfl <;> norm_num
    dsimp [s₁, s₂, s]
    rw [show (χ : ℚ) * (ε : ℚ) ^ r * ((χ : ℚ) * (ε : ℚ) ^ b) =
        (χ : ℚ) ^ 2 * ((ε : ℚ) ^ r * (ε : ℚ) ^ b) by ring, hχ2, one_mul, ← pow_add, hbm]
  have hq_mul : (q : ℚ) ^ r * (q : ℚ) ^ b = (q : ℚ) ^ m := by rw [← pow_add, hbm]
  have hdiff : ((1 / 2 : ℚ) * (q : ℚ) ^ (2 * r * (2 * m - 2 * r) / 2) *
        (((q : ℚ) ^ r + s₁) * ((q : ℚ) ^ b + s₂) / ((q : ℚ) ^ m + s)) *
        qBinom ((q : ℚ) ^ 2) m r) /
      ((q : ℚ) ^ (2 * r * (2 * m - 2 * r) / 2) * qBinom ((q : ℚ) ^ 2) m r) - 1 / 2 =
      (s₂ * (q : ℚ) ^ r + s₁ * (q : ℚ) ^ b) / (2 * ((q : ℚ) ^ m + s)) := by
    field_simp [hqpow0, hBin.ne', (by linarith : (q : ℚ) ^ m + s ≠ 0)]
    linear_combination hq_mul + hs_mul
  rw [hdiff, abs_div, abs_of_pos (by linarith : (0 : ℚ) < 2 * ((q : ℚ) ^ m + s)),
    div_le_div_iff₀ (by linarith) (by positivity)]
  have hqrr : (q : ℚ) ^ r * (q : ℚ) ^ r = (q : ℚ) ^ (2 * r) := by rw [← pow_add, two_mul]
  rcases eq_or_lt_of_le (by omega : r ≤ b) with hrb | hrb
  · have hm2r : m = 2 * r := by omega
    have hs_one : s = 1 := by
      dsimp [s]; rw [hm2r, mul_comm, pow_mul]
      rcases sign_pow_pm_one_rat hε r with h | h <;> simp [h]
    have hnum_le : |s₂ * (q : ℚ) ^ r + s₁ * (q : ℚ) ^ b| ≤ 2 * (q : ℚ) ^ r := by
      have hs2 : s₂ = (χ : ℚ) * (ε : ℚ) ^ r := by dsimp [s₂]; rw [← hrb]
      rw [← hrb, show s₁ = s₂ by dsimp [s₁, s₂]; rw [← hrb], hs2]
      rcases mul_sign_pow_pm_one_rat hε hχ r with h | h <;> rw [h]
      · rw [one_mul, ← two_mul, abs_of_nonneg (by positivity)]
      · rw [neg_one_mul, ← neg_add, abs_neg, ← two_mul, abs_of_nonneg (by positivity)]
    calc |s₂ * (q : ℚ) ^ r + s₁ * (q : ℚ) ^ b| * (q : ℚ) ^ r
        ≤ (2 * (q : ℚ) ^ r) * (q : ℚ) ^ r := mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ = 2 * (q : ℚ) ^ m := by rw [hm2r, ← hqrr]; ring
      _ ≤ 1 * (2 * ((q : ℚ) ^ m + s)) := by rw [hs_one]; linarith
  · have ha2 : |s₂ * (q : ℚ) ^ r| = (q : ℚ) ^ r := by
      rcases mul_sign_pow_pm_one_rat hε hχ b with h | h <;>
        simp [s₂, h, abs_of_pos (pow_pos hq0 r)]
    have ha1 : |s₁ * (q : ℚ) ^ b| = (q : ℚ) ^ b := by
      rcases mul_sign_pow_pm_one_rat hε hχ r with h | h <;>
        simp [s₁, h, abs_of_pos (pow_pos hq0 b)]
    have hnum_le : |s₂ * (q : ℚ) ^ r + s₁ * (q : ℚ) ^ b| ≤ (q : ℚ) ^ r + (q : ℚ) ^ b :=
      (abs_add_le _ _).trans (by rw [ha2, ha1])
    have hden_ge : (q : ℚ) ^ m - 1 ≤ (q : ℚ) ^ m + s := by
      rcases sign_pow_pm_one_rat hε m with hs | hs <;> simp [s, hs]; linarith
    have h2r := pow_three_le_q_pow_rat hq hr1
    have hqba := pow_three_le_q_pow_rat hq (by omega : 1 ≤ b - r)
    have h9 : (9 : ℚ) ≤ (q : ℚ) ^ (2 * r) := by rw [← hqrr]; nlinarith
    have hq2r_lt : (q : ℚ) ^ (2 * r) + 2 ≤ (q : ℚ) ^ m := by
      calc (q : ℚ) ^ (2 * r) + 2 ≤ (q : ℚ) ^ (2 * r) * (q : ℚ) ^ (b - r) := by nlinarith
        _ = (q : ℚ) ^ m := by rw [← pow_add, show 2 * r + (b - r) = m by omega]
    calc |s₂ * (q : ℚ) ^ r + s₁ * (q : ℚ) ^ b| * (q : ℚ) ^ r
        ≤ ((q : ℚ) ^ r + (q : ℚ) ^ b) * (q : ℚ) ^ r :=
          mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ = (q : ℚ) ^ (2 * r) + (q : ℚ) ^ m := by rw [add_mul, hqrr, mul_comm ((q : ℚ) ^ b), hq_mul]
      _ ≤ 2 * ((q : ℚ) ^ m - 1) := by linarith
      _ ≤ 1 * (2 * ((q : ℚ) ^ m + s)) := by linarith

/-- Key algebraic equidistribution bound (`lem:algo:samplelcd` step): for `3 ≤ q`, `0 < k`,
`2 * k ≤ n`, `ε ∈ {±1}`, and `χ ∈ {±1}`, the fraction of `k`-dimensional LCD codes with square
class `χ` deviates from `1 / 2` by at most `q ^ (-k / 2)`. -/
theorem abs_lcdTypedMass_div_lcdMass_sub_one_half_le {q n k : ℕ} {ε χ : ℤ} (hq : 3 ≤ q)
    (hk0 : 0 < k) (hk : 2 * k ≤ n) (hε : ε = 1 ∨ ε = -1) (hχ : χ = 1 ∨ χ = -1) :
    |((Submodule.lcdTypedMass q ε n k χ : ℚ) : ℝ) /
        ((Submodule.lcdMass q ε n k : ℚ) : ℝ) - 1 / 2| ≤
      (q : ℝ) ^ (-(k : ℝ) / 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0_rat : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hrpow_neg : (q : ℝ) ^ (-(k : ℝ) / 2) = ((q : ℝ) ^ ((k : ℝ) / 2))⁻¹ := by
    rw [show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring, Real.rpow_neg hq0.le]
  rcases Nat.mod_two_eq_zero_or_one k with hk_even | hk_odd <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn_even | hn_odd
  · obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hq_real : |((Submodule.lcdTypedMass q ε (2 * m) (2 * r) χ : ℚ) : ℝ) /
        ((Submodule.lcdMass q ε (2 * m) (2 * r) : ℚ) : ℝ) - 1 / 2| ≤ ((q : ℝ) ^ r)⁻¹ := by
      simpa only [one_div, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_inv, Rat.cast_pow,
        Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr
        (lcdTypedMass_div_lcdMass_even_even_rat hq (by omega) (by omega) hε hχ)
    rwa [hrpow_neg, show ((2 * r : ℕ) : ℝ) / 2 = (r : ℝ) by push_cast; ring, Real.rpow_natCast]
  · obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have hexp : 2 * r * (2 * m + 1 - 2 * r) / 2 + r = 2 * r * (2 * m + 1 - 2 * r + 1) / 2 := by
      rw [show 2 * r * (2 * m + 1 - 2 * r) = 2 * (r * (2 * m + 1 - 2 * r)) by ring,
        show 2 * r * (2 * m + 1 - 2 * r + 1) = 2 * (r * (2 * m + 1 - 2 * r + 1)) by ring,
        Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
      ring
    have hrat : |Submodule.lcdTypedMass q ε (2 * m + 1) (2 * r) χ /
        Submodule.lcdMass q ε (2 * m + 1) (2 * r) - 1 / 2| = 1 / (2 * (q : ℚ) ^ r) := by
      rw [Submodule.lcdTypedMass_def, Submodule.lcdMass_def]
      simp only [show 2 * r ≠ 0 by omega, show ¬ 2 * m + 1 < 2 * r by omega,
        show (2 * r) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega,
        show (0 : ℕ) ≠ 1 by decide, false_and, and_self, ↓reduceIte,
        show (2 * m + 1 - 1) / 2 = m by omega, show 2 * r / 2 = r by omega, ← hexp, pow_add]
      exact abs_half_add_sign_div_sub_half (pow_ne_zero _ hq0_rat.ne')
        (qBinom_sq_pos_rat q (by omega : r ≤ m)).ne' (pow_pos hq0_rat r)
        (mul_sign_pow_pm_one_rat hε hχ r)
    have hq_real : |((Submodule.lcdTypedMass q ε (2 * m + 1) (2 * r) χ : ℚ) : ℝ) /
        ((Submodule.lcdMass q ε (2 * m + 1) (2 * r) : ℚ) : ℝ) - 1 / 2| =
        1 / (2 * (q : ℝ) ^ r) := by
      simpa only [one_div, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_inv, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using congrArg ((↑) : ℚ → ℝ) hrat
    rw [hq_real, hrpow_neg, show ((2 * r : ℕ) : ℝ) / 2 = (r : ℝ) by push_cast; ring,
      Real.rpow_natCast, one_div]
    exact inv_anti₀ (by positivity) (by linarith [pow_pos hq0 r])
  · have hmass_pos := lcdMass_pos hq hk hε (q := q) (n := n) (k := k)
    have hrat : Submodule.lcdTypedMass q ε n k χ / Submodule.lcdMass q ε n k = 1 / 2 := by
      have hhalf : Submodule.lcdTypedMass q ε n k χ = (1 / 2 : ℚ) * Submodule.lcdMass q ε n k := by
        rw [Submodule.lcdTypedMass_def, Submodule.lcdMass_def]
        simp only [hk0.ne', show ¬ n < k by omega, hk_odd, hn_even, and_self, ↓reduceIte]; ring
      rw [hhalf, mul_div_cancel_right₀ _ hmass_pos.ne']
    have hreal : ((Submodule.lcdTypedMass q ε n k χ : ℚ) : ℝ) /
        ((Submodule.lcdMass q ε n k : ℚ) : ℝ) = 1 / 2 := by
      simpa only [one_div, Rat.cast_div, Rat.cast_inv, Rat.cast_ofNat] using
        congrArg ((↑) : ℚ → ℝ) hrat
    rw [hreal, sub_self, abs_zero]; positivity
  · obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    set a := (2 * m + 1 - (2 * r + 1)) / 2
    have hexp : (2 * r + 1) * (2 * m + 1 - (2 * r + 1)) / 2 + a =
        (2 * r + 1 + 1) * (2 * m + 1 - (2 * r + 1)) / 2 := by
      have hnk : 2 * m + 1 - (2 * r + 1) = 2 * a := by dsimp [a]; omega
      rw [hnk, show (2 * r + 1) * (2 * a) = 2 * ((2 * r + 1) * a) by ring,
        show (2 * r + 1 + 1) * (2 * a) = 2 * ((2 * r + 2) * a) by ring,
        Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
      ring
    have hrat : |Submodule.lcdTypedMass q ε (2 * m + 1) (2 * r + 1) χ /
        Submodule.lcdMass q ε (2 * m + 1) (2 * r + 1) - 1 / 2| = 1 / (2 * (q : ℚ) ^ a) := by
      rw [Submodule.lcdTypedMass_def, Submodule.lcdMass_def]
      simp only [show 2 * r + 1 ≠ 0 by omega, show ¬ 2 * m + 1 < 2 * r + 1 by omega,
        show (2 * r + 1) % 2 = 1 by omega, show (2 * m + 1) % 2 = 1 by omega,
        show (1 : ℕ) ≠ 0 by decide, and_false, and_true, ↓reduceIte,
        show (2 * m + 1 - 1) / 2 = m by omega, show (2 * r + 1 - 1) / 2 = r by omega,
        ← hexp, pow_add]
      exact abs_half_add_sign_div_sub_half (pow_ne_zero _ hq0_rat.ne')
        (qBinom_sq_pos_rat q (by omega : r ≤ m)).ne' (pow_pos hq0_rat a)
        (mul_sign_pow_pm_one_rat hε hχ a)
    have hq_real : |((Submodule.lcdTypedMass q ε (2 * m + 1) (2 * r + 1) χ : ℚ) : ℝ) /
        ((Submodule.lcdMass q ε (2 * m + 1) (2 * r + 1) : ℚ) : ℝ) - 1 / 2| =
        1 / (2 * (q : ℝ) ^ a) := by
      simpa only [one_div, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_inv, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using congrArg ((↑) : ℚ → ℝ) hrat
    have hka : ((2 * r + 1 : ℕ) : ℝ) / 2 ≤ (a : ℝ) := by
      have : ((2 * r + 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
        exact_mod_cast (by dsimp [a]; omega : 2 * r + 1 ≤ 2 * a)
      linarith
    have hrpow_le : (q : ℝ) ^ (((2 * r + 1 : ℕ) : ℝ) / 2) ≤ (q : ℝ) ^ a := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hq1 hka
    rw [hq_real, hrpow_neg, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hq0 _) (by linarith [pow_nonneg hq0.le a])

/-- Lower bound on the typed LCD fraction (`lem:algo:samplelcd`): for `3 ≤ q`, `0 < k`,
`2 * k ≤ n`, `ε ∈ {±1}`, `χ ∈ {±1}`,
`1 / 2 - q ^ (-k / 2) ≤ lcdTypedMass q ε n k χ / lcdMass q ε n k`. -/
theorem one_half_sub_rpow_le_lcdTypedMass_div_lcdMass {q n k : ℕ} {ε χ : ℤ} (hq : 3 ≤ q)
    (hk0 : 0 < k) (hk : 2 * k ≤ n) (hε : ε = 1 ∨ ε = -1) (hχ : χ = 1 ∨ χ = -1) :
    1 / 2 - (q : ℝ) ^ (-(k : ℝ) / 2) ≤
      ((Submodule.lcdTypedMass q ε n k χ : ℚ) : ℝ) / ((Submodule.lcdMass q ε n k : ℚ) : ℝ) := by
  have h := (abs_le.mp (abs_lcdTypedMass_div_lcdMass_sub_one_half_le hq hk0 hk hε hχ)).1
  linarith

/-- Total-variation imbalance bound between `χ = 1` and `χ = -1` typed LCD counts:
`|lcdTypedMass 1 - lcdTypedMass (-1)| / lcdMass ≤ 2 * q ^ (-k / 2)`. -/
theorem abs_lcdTypedMass_sub_div_lcdMass_le {q n k : ℕ} {ε : ℤ} (hq : 3 ≤ q) (hk0 : 0 < k)
    (hk : 2 * k ≤ n) (hε : ε = 1 ∨ ε = -1) :
    |(Submodule.lcdTypedMass q ε n k 1 : ℝ) - (Submodule.lcdTypedMass q ε n k (-1) : ℝ)| /
        (Submodule.lcdMass q ε n k : ℝ) ≤
      2 * (q : ℝ) ^ (-(k : ℝ) / 2) := by
  have hpos : (0 : ℝ) < (Submodule.lcdMass q ε n k : ℝ) := by
    exact_mod_cast lcdMass_pos hq hk hε
  have hsum : (Submodule.lcdTypedMass q ε n k 1 : ℝ) +
      (Submodule.lcdTypedMass q ε n k (-1) : ℝ) = (Submodule.lcdMass q ε n k : ℝ) := by
    exact_mod_cast Submodule.lcdTypedMass_pos_add_neg hq (by omega) hε
  have hratio : |(Submodule.lcdTypedMass q ε n k 1 : ℝ) -
        (Submodule.lcdTypedMass q ε n k (-1) : ℝ)| / (Submodule.lcdMass q ε n k : ℝ) =
      2 * |((Submodule.lcdTypedMass q ε n k 1 : ℚ) : ℝ) /
        ((Submodule.lcdMass q ε n k : ℚ) : ℝ) - 1 / 2| := by
    have hL : |(Submodule.lcdTypedMass q ε n k 1 : ℝ) -
        (Submodule.lcdTypedMass q ε n k (-1) : ℝ)| / (Submodule.lcdMass q ε n k : ℝ) =
        |((Submodule.lcdTypedMass q ε n k 1 : ℝ) -
          (Submodule.lcdTypedMass q ε n k (-1) : ℝ)) / (Submodule.lcdMass q ε n k : ℝ)| := by
      rw [abs_div, abs_of_pos hpos]
    rw [hL, show (2 : ℝ) * |((Submodule.lcdTypedMass q ε n k 1 : ℚ) : ℝ) /
        ((Submodule.lcdMass q ε n k : ℚ) : ℝ) - 1 / 2| =
        |2 * (((Submodule.lcdTypedMass q ε n k 1 : ℚ) : ℝ) /
          ((Submodule.lcdMass q ε n k : ℚ) : ℝ) - 1 / 2)| by
      rw [abs_mul, abs_of_pos (two_pos (α := ℝ))]]
    congr 1; field_simp [hpos.ne']; linarith
  rw [hratio]
  exact mul_le_mul_of_nonneg_left
    (abs_lcdTypedMass_div_lcdMass_sub_one_half_le hq hk0 hk hε (Or.inl rfl)) (by norm_num)

end TypedLCDEquidistribution

/-! ### 3. `SampleLCD` Algorithm and `lem:algo:samplelcd` -/

section SampleLCDAlgorithm

private lemma card_matrix_eq_natCard_pow (K : Type*) [Fintype K] (k n : ℕ) :
    Fintype.card (Matrix (Fin k) (Fin n) K) = Nat.card K ^ (k * n) := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_eq_fintype_card (α := Fin n),
    Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin, Fintype.card_fin, mul_comm]

private lemma finset_card_matrix_le (K : Type*) [Finite K] {k n : ℕ}
    (S : Finset (Matrix (Fin k) (Fin n) K)) : S.card ≤ Nat.card K ^ (k * n) := by
  let _ := Fintype.ofFinite K
  exact (Finset.card_le_univ S).trans_eq (card_matrix_eq_natCard_pow K k n)

private lemma card_fullRankMatFinset_real (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    ((fullRankMatFinset K n k).card : ℝ) =
      ((CodeSet K n k).card : ℝ) * (Nat.card (GL (Fin k) K) : ℝ) := by
  exact_mod_cast (by
    rw [card_fullRankMatFinset_eq_natCard, natCard_fullRankMat_eq_card_codeSet_mul_card_GL] :
    (fullRankMatFinset K n k).card = (CodeSet K n k).card * Nat.card (GL (Fin k) K))

private lemma card_typedHollowMatFinset_real (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk : k ≤ n) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) :
    ((typedHollowMatFinset K n k 0 χ).card : ℝ) =
      ((Submodule.lcdTypedMass (Nat.card K) (quadraticChar K (-1)) n k χ : ℚ) : ℝ) *
        (Nat.card (GL (Fin k) K) : ℝ) := by
  exact_mod_cast (by
    rw [card_typedHollowMatFinset_eq_natCard,
      natCard_typedHollowMatSet_eq_card_typedHollowCodeSet_mul_card_GL, Nat.cast_mul,
      prop_count_lcd_typed K hk hχ] :
    ((typedHollowMatFinset K n k 0 χ).card : ℚ) =
      Submodule.lcdTypedMass (Nat.card K) (quadraticChar K (-1)) n k χ *
        (Nat.card (GL (Fin k) K) : ℚ))

private lemma card_hollowMatFinset_real (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk : k ≤ n) :
    ((hollowMatFinset K n k 0).card : ℝ) =
      ((Submodule.lcdMass (Nat.card K) (quadraticChar K (-1)) n k : ℚ) : ℝ) *
        (Nat.card (GL (Fin k) K) : ℝ) := by
  exact_mod_cast (by
    rw [card_hollowMatFinset_eq_natCard, natCard_hollowMatSet_eq_card_hollowCodeSet_mul_card_GL,
      ← lcdCodeSet_eq_hollowCodeSet_zero, Nat.cast_mul, prop_count_lcd K hk] :
    ((hollowMatFinset K n k 0).card : ℚ) =
      Submodule.lcdMass (Nat.card K) (quadraticChar K (-1)) n k *
        (Nat.card (GL (Fin k) K) : ℚ))

private lemma uniform_filter_some {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop)
    [DecidablePred P] (S : Finset α) {_instS : ∀ a, Decidable (a ∈ S)}
    (hS : ∀ a, a ∈ S ↔ P a) (a : α) :
    ((PMF.uniformFintype α).bind fun b ↦
      if P b then PMF.pure (some b) else PMF.pure none) (some a) =
      if a ∈ S then (Fintype.card α : ℝ≥0∞)⁻¹ else 0 := by
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · simp only [PMF.uniformFintype_apply]
    by_cases hP : P a
    · simp [hP, (hS a).mpr hP]
    · simp [hP, mt (hS a).mp hP]
  · intro b _ hba
    split_ifs <;> simp [PMF.pure_apply_of_ne _ _ (mt Option.some.inj hba.symm)]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma uniform_filter_none {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop)
    [DecidablePred P] (S : Finset α) (hS : ∀ a, a ∈ S ↔ P a) :
    ((PMF.uniformFintype α).bind fun b ↦
      if P b then PMF.pure (some b) else PMF.pure none) none =
      ((Fintype.card α - S.card : ℕ) : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.bind_apply, tsum_fintype]
  have hsum :
      (∑ b : α, PMF.uniformFintype α b *
        (if P b then PMF.pure (some b) else PMF.pure none) none) =
      ∑ _b ∈ Finset.univ \ S, (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [PMF.uniformFintype_apply, hS]
    by_cases hb : P b <;> simp [hb]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ]

private lemma condSomePMF_uniform_filter_eq {α : Type*} (step : PMF (Option α))
    (S : Finset α) (hne : S.Nonempty) (N : ℕ) (hN0 : N ≠ 0)
    (hsome_mem : ∀ A ∈ S, step (some A) = (N : ℝ≥0∞)⁻¹)
    (hsome_notMem : ∀ A ∉ S, step (some A) = 0)
    (hnone : step none = ((N - S.card : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹)
    (hSN : S.card ≤ N) (h : step none ≠ 1) :
    condSomePMF step h = PMF.uniformFinset S hne := by
  have h1sub : 1 - step none = (S.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
    rw [hnone]
    have hadd : ((N - S.card : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ + (S.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ = 1 := by
      rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hSN,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN0) (ENNReal.natCast_ne_top _)]
    have htop : ((N - S.card : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN0))
    exact (ENNReal.eq_sub_of_add_eq htop (by rw [add_comm, hadd])).symm
  have hNinv0 : (N : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N)
  have hNinvtop : (N : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN0)
  ext A
  rw [condSomePMF_apply, h1sub]
  by_cases hA : A ∈ S
  · rw [hsome_mem A hA, PMF.uniformFinset_apply_of_mem hne hA, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr hNinvtop) (Or.inr hNinv0), mul_left_comm,
      ENNReal.mul_inv_cancel hNinv0 hNinvtop, mul_one]
  · rw [hsome_notMem A hA, PMF.uniformFinset_apply_of_notMem hne hA, ENNReal.zero_div]

private lemma condSomePMF_congr {α : Type*} {μ₁ μ₂ : PMF (Option α)} (heq : μ₁ = μ₂)
    (h1 : μ₁ none ≠ 1) (h2 : μ₂ none ≠ 1) : condSomePMF μ₁ h1 = condSomePMF μ₂ h2 := by
  subst heq; rfl

private lemma condSomePMF_pure_zero_mat_eq {K : Type*} (n : ℕ)
    (S : Finset (Matrix (Fin 0) (Fin n) K)) (hSne : S.Nonempty)
    (h : (PMF.pure (some (Matrix.of fun i _ ↦ Fin.elim0 i) :
        Option (Matrix (Fin 0) (Fin n) K))) none ≠ 1) :
    condSomePMF (PMF.pure (some (Matrix.of fun i _ ↦ Fin.elim0 i))) h =
      PMF.uniformFinset S hSne := by
  let A₀ : Matrix (Fin 0) (Fin n) K := Matrix.of fun i _ ↦ Fin.elim0 i
  have hsub : ∀ A : Matrix (Fin 0) (Fin n) K, A = A₀ :=
    fun A ↦ Matrix.ext fun i _ ↦ Fin.elim0 i
  have hS_eq : S = {A₀} := by
    ext A
    simp only [Finset.mem_singleton, hsub A, iff_true]
    have hmem := hSne.choose_spec
    rwa [hsub hSne.choose] at hmem
  have hnone : (PMF.pure (some A₀) : PMF (Option (Matrix (Fin 0) (Fin n) K))) none = 0 :=
    PMF.pure_apply_of_ne _ _ (by simp)
  have hA₀S : A₀ ∈ S := hS_eq ▸ Finset.mem_singleton_self A₀
  ext A
  rw [condSomePMF_apply, hnone, tsub_zero, div_one, hsub A, PMF.pure_apply_self,
    PMF.uniformFinset_apply_of_mem hSne hA₀S, hS_eq, Finset.card_singleton, Nat.cast_one, inv_one]

/-- Single rejection-sampling trial of `SampleLCD(n, k, q, χ)`: draws a uniform `k × n` matrix
over `K` and returns `some A` iff `A` has full row rank, `(A * Aᵀ).det ≠ 0`, and
`A.generatedBy.euclideanSquareClass = χ`. -/
def sampleLCDTrial (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (n k : ℕ) (χ : ℤ) : PMF (Option (Matrix (Fin k) (Fin n) K)) := by
  classical
  exact (PMF.uniformFintype (Matrix (Fin k) (Fin n) K)).bind fun A ↦
    if LinearIndependent K A.row ∧ (A * Aᵀ).det ≠ 0 ∧ A.generatedBy.euclideanSquareClass = χ
    then PMF.pure (some A) else PMF.pure none

/-- Definitional expansion of `sampleLCDTrial`. -/
theorem sampleLCDTrial_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (n k : ℕ) (χ : ℤ) :
    sampleLCDTrial K n k χ = by
      classical
      exact (PMF.uniformFintype (Matrix (Fin k) (Fin n) K)).bind fun A ↦
        if LinearIndependent K A.row ∧ (A * Aᵀ).det ≠ 0 ∧ A.generatedBy.euclideanSquareClass = χ
        then PMF.pure (some A) else PMF.pure none := by
  classical exact sampleLCDTrial.eq_def K n k χ

private lemma mem_typedHollowMatFinset_zero_iff {K : Type*} [Field K] [Fintype K]
    [Invertible (2 : K)] {n k : ℕ} {χ : ℤ} {A : Matrix (Fin k) (Fin n) K} :
    A ∈ typedHollowMatFinset K n k 0 χ ↔
      LinearIndependent K A.row ∧ (A * Aᵀ).det ≠ 0 ∧ A.generatedBy.euclideanSquareClass = χ := by
  rw [mem_typedHollowMatFinset, Submodule.finrank_eq_zero,
    Submodule.euclideanHull_eq_bot_iff_isLCD]
  exact ⟨fun ⟨hli, hlcd, hχ⟩ ↦
      ⟨hli, (Matrix.generatedBy_isLCD_iff_det_mul_transpose_ne_zero hli).mp hlcd, hχ⟩,
    fun ⟨hli, hdet, hχ⟩ ↦
      ⟨hli, (Matrix.generatedBy_isLCD_iff_det_mul_transpose_ne_zero hli).mpr hdet, hχ⟩⟩

/-- Mass of `some A` under `sampleLCDTrial K n k χ`. -/
@[simp] theorem sampleLCDTrial_some (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (n k : ℕ) (χ : ℤ) (A : Matrix (Fin k) (Fin n) K) :
    sampleLCDTrial K n k χ (some A) =
      if A ∈ typedHollowMatFinset K n k 0 χ then ((Nat.card K ^ (k * n) : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  rw [sampleLCDTrial_def, uniform_filter_some _ (typedHollowMatFinset K n k 0 χ)
    (fun _ ↦ mem_typedHollowMatFinset_zero_iff), card_matrix_eq_natCard_pow]

/-- Failure (`none`) probability of `sampleLCDTrial K n k χ`. -/
theorem sampleLCDTrial_none (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (n k : ℕ) (χ : ℤ) :
    sampleLCDTrial K n k χ none =
      ((Nat.card K ^ (k * n) - (typedHollowMatFinset K n k 0 χ).card : ℕ) : ℝ≥0∞) *
        ((Nat.card K ^ (k * n) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [sampleLCDTrial_def, uniform_filter_none _ (typedHollowMatFinset K n k 0 χ)
    (fun _ ↦ mem_typedHollowMatFinset_zero_iff), card_matrix_eq_natCard_pow]

/-- Algorithm `SampleLCD(n, k, q, χ)` (`def:algo:samplelcd`, `fig:algo:samplelcd`): returns the
empty `0 × n` matrix when `k = 0`, otherwise runs up to `k` independent trials of
`sampleLCDTrial`. -/
def sampleLCD (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)] (n : ℕ) :
    (k : ℕ) → ℤ → PMF (Option (Matrix (Fin k) (Fin n) K))
  | 0, _ => PMF.pure (some (Matrix.of fun i _ ↦ Fin.elim0 i))
  | k + 1, χ => retryPMF (k + 1) (sampleLCDTrial K n (k + 1) χ)

/-- Zero-dimension case of `sampleLCD`. -/
@[simp] theorem sampleLCD_zero (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (n : ℕ) (χ : ℤ) :
    sampleLCD K n 0 χ = PMF.pure (some (Matrix.of fun i _ ↦ Fin.elim0 i)) :=
  sampleLCD.eq_1 K n χ

/-- Positive-dimension case of `sampleLCD`. -/
theorem sampleLCD_succ (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (n k : ℕ) (χ : ℤ) :
    sampleLCD K n (k + 1) χ = retryPMF (k + 1) (sampleLCDTrial K n (k + 1) χ) := by
  rw [sampleLCD.eq_2]

/-- Nonemptiness of `TypedHollowMatSet K n k 0 χ` for `2 * k ≤ n`, `χ ∈ {±1}`, and
`k = 0 → χ = 1`. -/
theorem nonempty_typedHollowMatSet_zero (K : Type*) [Field K] [Finite K]
    [Invertible (2 : K)] {n k : ℕ} (hk : 2 * k ≤ n) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1)
    (hk0 : k = 0 → χ = 1) : Nonempty (TypedHollowMatSet K n k 0 χ) := by
  classical
  let _ := Fintype.ofFinite K
  have hpos : 0 < Nat.card (TypedHollowMatSet K n k 0 χ) := by
    have hmass := lcdTypedMass_pos (FiniteField.three_le_natCard (K := K)) hk
      (quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := K)))) hχ hk0
    rw [← prop_count_lcd_typed K (by omega) hχ] at hmass
    have hcard_code : 0 < (TypedHollowCodeSet K n k 0 χ).card := by exact_mod_cast hmass
    rw [natCard_typedHollowMatSet_eq_card_typedHollowCodeSet_mul_card_GL]
    exact Nat.mul_pos hcard_code Nat.card_pos
  exact (Nat.card_pos_iff.mp hpos).1

/-- Soundness on support (`lem:algo:samplelcd`, part 1): every matrix returned by `sampleLCD` is
full-row-rank and generates an LCD code of square class `χ`. -/
theorem sampleLCD_support_spec (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} {χ : ℤ} (hk0 : k = 0 → χ = 1)
    {A : Matrix (Fin k) (Fin n) K} (hA : some A ∈ (sampleLCD K n k χ).support) :
    LinearIndependent K A.row ∧ A.generatedBy.IsLCD ∧ A.generatedBy.euclideanSquareClass = χ := by
  cases k with
  | zero =>
      have hbot : A.generatedBy = ⊥ := by
        rw [Matrix.generatedBy_eq_span_rows, Set.range_eq_empty, Submodule.span_empty]
      refine ⟨linearIndependent_empty_type, ?_, ?_⟩
      · rw [hbot]; exact Submodule.isLCD_bot
      · rw [hbot, Submodule.euclideanSquareClass_of_isSelfOrthogonal Submodule.isSelfOrthogonal_bot,
          hk0 rfl]
  | succ k =>
      rw [sampleLCD_succ] at hA
      have ht := retryPMF_support_some hA
      rw [PMF.mem_support_iff, sampleLCDTrial_some] at ht
      have hmem : A ∈ typedHollowMatFinset K n (k + 1) 0 χ := by
        by_contra hnot; simp [hnot] at ht
      rw [mem_typedHollowMatFinset, Submodule.finrank_eq_zero,
        Submodule.euclideanHull_eq_bot_iff_isLCD] at hmem
      exact hmem

/-- Weierstrass lower bound on the full-row-rank matrix probability (`lem:algo:samplelcd` step):
`1 - k * q ^ (-k) ≤ |FullRankMat K n k| / q ^ (k * n)` for `2 * k ≤ n`. -/
theorem one_sub_k_mul_q_pow_le_fullRank_prob (K : Type*) [Field K] [Fintype K] {n k : ℕ}
    (hk : 2 * k ≤ n) :
    1 - (k : ℝ) * (Nat.card K : ℝ) ^ (-(k : ℤ)) ≤
      ((fullRankMatFinset K n k).card : ℝ) / ((Nat.card K : ℝ) ^ (k * n)) := by
  have hq0 : (0 : ℚ) < Nat.card K := by exact_mod_cast Nat.card_pos (α := K)
  have hq1 : (1 : ℚ) ≤ Nat.card K := by
    exact_mod_cast (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card.le : 1 ≤ Nat.card K)
  have hrat : 1 - (k : ℚ) * (Nat.card K : ℚ) ^ (-(k : ℤ)) ≤
      ((fullRankMatFinset K n k).card : ℚ) / ((Nat.card K : ℚ) ^ (k * n)) := by
    rw [card_fullRankMatFinset_eq_natCard, natCard_fullRankMat_cast_rat K (by omega),
      mul_div_cancel_left₀ _ (pow_ne_zero _ hq0.ne')]
    have hw := Finset.one_sub_sum_le_prod_one_sub (s := Finset.range k)
      (a := fun i ↦ (Nat.card K : ℚ) ^ (-((n - i : ℕ) : ℤ)))
      (fun _ _ ↦ by positivity)
      (fun i _ ↦ by
        rw [_root_.zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1))
    have hsum : ∑ i ∈ Finset.range k, (Nat.card K : ℚ) ^ (-((n - i : ℕ) : ℤ)) ≤
        (k : ℚ) * (Nat.card K : ℚ) ^ (-(k : ℤ)) := by
      calc ∑ i ∈ Finset.range k, (Nat.card K : ℚ) ^ (-((n - i : ℕ) : ℤ))
          ≤ ∑ _i ∈ Finset.range k, (Nat.card K : ℚ) ^ (-(k : ℤ)) :=
            Finset.sum_le_sum fun i hi ↦
              zpow_le_zpow_right₀ hq1 (by have := Finset.mem_range.mp hi; omega)
        _ = (k : ℚ) * (Nat.card K : ℚ) ^ (-(k : ℤ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_pow, Rat.cast_zpow] using (Rat.cast_le (K := ℝ)).mpr hrat

private lemma card_codeSet_ne_zero (K : Type*) [Field K] [Fintype K] {n k : ℕ} (hk : k ≤ n) :
    ((CodeSet K n k).card : ℝ) ≠ 0 := by
  have hFpos : 0 < (fullRankMatFinset K n k).card :=
    Finset.card_pos.mpr (nonempty_fullRankMatFinset (K := K) hk)
  have h0 : (fullRankMatFinset K n k).card =
      (CodeSet K n k).card * Nat.card (GL (Fin k) K) := by
    rw [card_fullRankMatFinset_eq_natCard, natCard_fullRankMat_eq_card_codeSet_mul_card_GL]
  exact_mod_cast (Nat.pos_of_mul_pos_right (h0 ▸ hFpos)).ne'

/-- Exact single-trial success probability of `sampleLCDTrial K n k χ` as the product of the
full-rank, LCD, and typed-mass ratios (`lem:algo:samplelcd` step). -/
theorem one_sub_sampleLCDTrial_none_eq (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk : 2 * k ≤ n) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) :
    1 - (sampleLCDTrial K n k χ none).toReal =
      (((fullRankMatFinset K n k).card : ℝ) / ((Nat.card K : ℝ) ^ (k * n))) *
        (lcdProb K n k : ℝ) *
        (((Submodule.lcdTypedMass (Nat.card K) (quadraticChar K (-1)) n k χ : ℚ) : ℝ) /
          ((Submodule.lcdMass (Nat.card K) (quadraticChar K (-1)) n k : ℚ) : ℝ)) := by
  have hle := finset_card_matrix_le K (typedHollowMatFinset K n k 0 χ)
  have hqpow_ne : (Nat.card K : ℝ) ^ (k * n) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.card_pos (α := K)).ne')
  have hsub : 1 - (sampleLCDTrial K n k χ none).toReal =
      ((typedHollowMatFinset K n k 0 χ).card : ℝ) / ((Nat.card K : ℝ) ^ (k * n)) := by
    rw [sampleLCDTrial_none, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_sub hle, Nat.cast_pow, div_eq_mul_inv]
    field_simp [hqpow_ne]; ring
  have hGL : (Nat.card (GL (Fin k) K) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := GL (Fin k) K)).ne'
  have hMass : ((Submodule.lcdMass (Nat.card K) (quadraticChar K (-1)) n k : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast (lcdMass_pos (FiniteField.three_le_natCard (K := K)) hk
      (quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := K))))).ne'
  rw [hsub, lcdProb_def, prop_count_lcd K (by omega : k ≤ n), Rat.cast_div, Rat.cast_natCast,
    card_typedHollowMatFinset_real K (by omega) hχ, card_fullRankMatFinset_real]
  field_simp [hqpow_ne, hGL, card_codeSet_ne_zero K (by omega : k ≤ n), hMass]

/-- Single-trial failure probability of `sampleLCDTrial` is strictly less than `1`. -/
theorem sampleLCDTrial_none_lt_one (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk : 2 * k ≤ n) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1)
    (hk0 : k = 0 → χ = 1) : sampleLCDTrial K n k χ none < 1 := by
  have hpos : 0 < 1 - (sampleLCDTrial K n k χ none).toReal := by
    have hq3 := FiniteField.three_le_natCard (K := K)
    have hε := quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := K)))
    have hFpos : 0 < (fullRankMatFinset K n k).card :=
      Finset.card_pos.mpr (nonempty_fullRankMatFinset (K := K) (by omega))
    have hLpos : (0 : ℚ) < lcdProb K n k :=
      (by norm_num : (0 : ℚ) < 1 / 2).trans_le (one_half_le_lcdProb K (by omega))
    rw [one_sub_sampleLCDTrial_none_eq K hk hχ]
    exact mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr hFpos) (pow_pos (Nat.cast_pos.mpr
      Nat.card_pos) _)) (Rat.cast_pos.mpr hLpos))
      (div_pos (by exact_mod_cast lcdTypedMass_pos hq3 hk hε hχ hk0)
        (by exact_mod_cast lcdMass_pos hq3 hk hε))
  exact (ENNReal.toReal_lt_toReal ((sampleLCDTrial K n k χ).apply_ne_top none)
    ENNReal.one_ne_top).mp (by simpa using (by linarith : (sampleLCDTrial K n k χ none).toReal < 1))

/-- `sampleLCD` fails with probability strictly less than `1`. -/
theorem sampleLCD_none_lt_one (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk : 2 * k ≤ n) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1)
    (hk0 : k = 0 → χ = 1) : sampleLCD K n k χ none < 1 := by
  cases k with
  | zero => simp
  | succ k => exact retryPMF_none_lt_one (by omega) (sampleLCDTrial_none_lt_one K hk hχ hk0)

private lemma k_mul_q_zpow_le_one {q k : ℕ} (hq : 3 ≤ q) :
    0 ≤ 1 - (k : ℝ) * (q : ℝ) ^ (-(k : ℤ)) := by
  have hkq : (k : ℝ) ≤ (q : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [sub_nonneg, _root_.zpow_neg, zpow_natCast, mul_inv_le_iff₀ (pow_pos hq0 k), one_mul]
  exact hkq

private lemma sampleLCD_none_le_of_lcdProb_ge (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (lcdProb K n k : ℝ)) :
    (sampleLCD K n k χ none).toReal ≤
      (1 - (1 - (k : ℝ) * (Nat.card K : ℝ) ^ (-(k : ℤ))) * c *
        (1 / 2 - (Nat.card K : ℝ) ^ (-(k : ℝ) / 2))) ^ k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk0).symm⟩
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hs_nonneg : 0 ≤ 1 - (sampleLCDTrial K n (k' + 1) χ none).toReal := by
    linarith [ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top
      ((sampleLCDTrial K n (k' + 1) χ).coe_le_one none)]
  have hu_nn := k_mul_q_zpow_le_one (k := k' + 1) hq3
  have hFR := one_sub_k_mul_q_pow_le_fullRank_prob K hk
  have hR := one_half_sub_rpow_le_lcdTypedMass_div_lcdMass hq3 hk0 hk
    (quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := K)))) hχ
  have hs_lb :
      (1 - ((k' + 1 : ℕ) : ℝ) * (Nat.card K : ℝ) ^ (-((k' + 1 : ℕ) : ℤ))) * c *
        (1 / 2 - (Nat.card K : ℝ) ^ (-((k' + 1 : ℕ) : ℝ) / 2)) ≤
      1 - (sampleLCDTrial K n (k' + 1) χ none).toReal := by
    by_cases hv : 0 ≤ 1 / 2 - (Nat.card K : ℝ) ^ (-((k' + 1 : ℕ) : ℝ) / 2)
    · rw [one_sub_sampleLCDTrial_none_eq K hk hχ]
      exact mul_le_mul (mul_le_mul hFR hc hc0 (hu_nn.trans hFR)) hR hv
        (mul_nonneg (hu_nn.trans hFR) (hc0.trans hc))
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu_nn hc0) (le_of_not_ge hv)).trans
        hs_nonneg
  rw [sampleLCD_succ, retryPMF_none, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (by linarith) (k' + 1)

/-- Corrected failure-probability bound for `sampleLCD` (`lem:algo:samplelcd`): away from the
anomalous parameter `(n, k, IsSquare (-1)) = (2, 1, True)`,
`(sampleLCD K n k χ none).toReal ≤ (1 - (1 - k * q ^ (-k)) * γ_q * (1 / 2 - q ^ (-k / 2))) ^ k`. -/
theorem sampleLCD_none_le_corrected (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (hne : ¬ (n = 2 ∧ k = 1 ∧ IsSquare (-1 : K))) :
    (sampleLCD K n k χ none).toReal ≤
      (1 - (1 - (k : ℝ) * (Nat.card K : ℝ) ^ (-(k : ℤ))) *
        (lcdFactor (Nat.card K) : ℝ) *
        (1 / 2 - (Nat.card K : ℝ) ^ (-(k : ℝ) / 2))) ^ k :=
  sampleLCD_none_le_of_lcdProb_ge K hk0 hk hχ
    (Rat.cast_nonneg.mpr ((by norm_num : (0 : ℚ) ≤ 1 / 2).trans
      (one_half_le_lcdFactor (FiniteField.three_le_natCard (K := K)))))
    ((Rat.cast_le (K := ℝ)).mpr ((lcdFactor_le_lcdProb_iff K (by omega : k ≤ n)).mpr hne))

/-- Unconditional failure-probability bound (`lem:algo:samplelcd`, L400): for ALL `0 < k`,
`2 * k ≤ n`, `χ ∈ {±1}`, using `1 / 2 ≤ lcdProb K n k`: `(sampleLCD K n k χ none).toReal`
is at most `(3 / 4 + k / (4 * q ^ k) + 1 / (2 * q ^ (k / 2)) - k / (2 * q ^ (3 * k / 2))) ^ k`. -/
theorem sampleLCD_none_le_unconditional (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) :
    (sampleLCD K n k χ none).toReal ≤
      (3 / 4 + (k : ℝ) / (4 * (Nat.card K : ℝ) ^ k) +
        1 / (2 * (Nat.card K : ℝ) ^ ((k : ℝ) / 2)) -
        (k : ℝ) / (2 * (Nat.card K : ℝ) ^ (3 * (k : ℝ) / 2))) ^ k := by
  have hbase := sampleLCD_none_le_of_lcdProb_ge K hk0 hk hχ (c := 1 / 2) (by norm_num)
    (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (one_half_le_lcdProb K (by omega : k ≤ n)))
  have hq0 : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos (α := K)
  have hpow32 :
      (Nat.card K : ℝ) ^ k * (Nat.card K : ℝ) ^ ((k : ℝ) / 2) =
        (Nat.card K : ℝ) ^ (3 * (k : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hq0]; congr 1; ring
  have hid : 1 - (1 - (k : ℝ) * (Nat.card K : ℝ) ^ (-(k : ℤ))) * (1 / 2) *
        (1 / 2 - (Nat.card K : ℝ) ^ (-(k : ℝ) / 2)) =
      3 / 4 + (k : ℝ) / (4 * (Nat.card K : ℝ) ^ k) +
        1 / (2 * (Nat.card K : ℝ) ^ ((k : ℝ) / 2)) -
        (k : ℝ) / (2 * (Nat.card K : ℝ) ^ (3 * (k : ℝ) / 2)) := by
    rw [_root_.zpow_neg, zpow_natCast, show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring,
      Real.rpow_neg hq0.le, ← hpow32]
    field_simp [(pow_pos hq0 k).ne', (Real.rpow_pos_of_pos hq0 ((k : ℝ) / 2)).ne']
    ring
  rwa [hid] at hbase

/-- Exact output distribution (`lem:algo:samplelcd`, part 3): conditioned on not aborting,
`sampleLCD K n k χ` equals `typedHollowMatPMF K n k 0 χ`. -/
theorem condSomePMF_sampleLCD (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk : 2 * k ≤ n) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1)
    (hk0 : k = 0 → χ = 1) (h : sampleLCD K n k χ none ≠ 1)
    (hne : Nonempty (TypedHollowMatSet K n k 0 χ)) :
    condSomePMF (sampleLCD K n k χ) h = typedHollowMatPMF K n k 0 χ hne := by
  cases k with
  | zero =>
      have hχ1 : χ = 1 := hk0 rfl
      subst hχ1
      rw [typedHollowMatPMF_def]
      have h' : (PMF.pure (some (Matrix.of fun i _ ↦ Fin.elim0 i) :
          Option (Matrix (Fin 0) (Fin n) K))) none ≠ 1 := by
        simpa only [sampleLCD_zero] using h
      rw [condSomePMF_congr (sampleLCD_zero K n 1) h h']
      exact condSomePMF_pure_zero_mat_eq n _ (nonempty_typedHollowMatFinset hne) h'
  | succ k =>
      have htrial := (sampleLCDTrial_none_lt_one K hk hχ hk0).ne
      have h' : retryPMF (k + 1) (sampleLCDTrial K n (k + 1) χ) none ≠ 1 := by
        simpa only [sampleLCD_succ] using h
      rw [condSomePMF_congr (sampleLCD_succ K n k χ) h h',
        condSomePMF_retryPMF (by omega) (sampleLCDTrial K n (k + 1) χ) h' htrial,
        typedHollowMatPMF_def]
      have hN0 : Nat.card K ^ ((k + 1) * n) ≠ 0 := pow_ne_zero _ Nat.card_pos.ne'
      exact condSomePMF_uniform_filter_eq _ _ (nonempty_typedHollowMatFinset hne)
        (Nat.card K ^ ((k + 1) * n)) hN0
        (fun _ hA ↦ by simp [sampleLCDTrial_some, hA])
        (fun _ hA ↦ by simp [sampleLCDTrial_some, hA])
        (sampleLCDTrial_none K n (k + 1) χ) (finset_card_matrix_le K _) htrial

end SampleLCDAlgorithm

/-! ### 4. Untyped and Coin-Flip LCD Samplers (`rem:algo:samplelcd`) -/

section SampleLCDVariants

/-- Nonemptiness of `HollowMatSet K n k 0` for `k ≤ n` over any field `K`. -/
theorem nonempty_hollowMatSet_zero (K : Type*) [Field K] {n k : ℕ} (hk : k ≤ n) :
    Nonempty (HollowMatSet K n k 0) := by
  let A : Matrix (Fin k) (Fin n) K :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 : K) else 0
  have hAA : A * Aᵀ = (1 : Matrix (Fin k) (Fin k) K) := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hii' : i = i'
    · subst hii'
      let j₀ : Fin n := ⟨i.1, lt_of_lt_of_le i.2 hk⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Finset.sum_eq_single j₀]
      · simp [A, Matrix.transpose_apply, j₀]
      · intro j _ hj
        simp [A, Matrix.transpose_apply, show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
      · intro hj0; exact (hj0 (Finset.mem_univ j₀)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hii' h).elim)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : (i : ℕ) = (j : ℕ)
      · simp [A, Matrix.transpose_apply,
          show (i' : ℕ) ≠ (j : ℕ) from fun h ↦ hii' (Fin.ext (hij.trans h.symm))]
      · simp [A, hij]
  have hdet : (A * Aᵀ).det ≠ 0 := by rw [hAA, Matrix.det_one]; exact one_ne_zero
  have hspec := (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD A).mp hdet
  exact ⟨⟨A, hspec.1, Submodule.finrank_eq_zero.mpr
    (Submodule.euclideanHull_eq_bot_iff_isLCD.mpr hspec.2)⟩⟩

/-- Single trial of `sampleLCDUntyped` (`rem:algo:samplelcd`, part 1): draws a uniform `k × n`
matrix over `K` and returns `some A` iff `A` has full row rank and `(A * Aᵀ).det ≠ 0`. -/
def sampleLCDUntypedTrial (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    PMF (Option (Matrix (Fin k) (Fin n) K)) := by
  classical
  exact (PMF.uniformFintype (Matrix (Fin k) (Fin n) K)).bind fun A ↦
    if LinearIndependent K A.row ∧ (A * Aᵀ).det ≠ 0
    then PMF.pure (some A) else PMF.pure none

/-- Definitional expansion of `sampleLCDUntypedTrial`. -/
theorem sampleLCDUntypedTrial_def (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    sampleLCDUntypedTrial K n k = by
      classical
      exact (PMF.uniformFintype (Matrix (Fin k) (Fin n) K)).bind fun A ↦
        if LinearIndependent K A.row ∧ (A * Aᵀ).det ≠ 0
        then PMF.pure (some A) else PMF.pure none := by
  classical exact sampleLCDUntypedTrial.eq_def K n k

private lemma mem_hollowMatFinset_zero_iff {K : Type*} [Field K] [Fintype K] {n k : ℕ}
    {A : Matrix (Fin k) (Fin n) K} :
    A ∈ hollowMatFinset K n k 0 ↔ LinearIndependent K A.row ∧ (A * Aᵀ).det ≠ 0 := by
  rw [mem_hollowMatFinset, Submodule.finrank_eq_zero, Submodule.euclideanHull_eq_bot_iff_isLCD]
  exact ⟨fun ⟨hli, hlcd⟩ ↦
      ⟨hli, (Matrix.generatedBy_isLCD_iff_det_mul_transpose_ne_zero hli).mp hlcd⟩,
    fun ⟨hli, hdet⟩ ↦
      ⟨hli, (Matrix.generatedBy_isLCD_iff_det_mul_transpose_ne_zero hli).mpr hdet⟩⟩

/-- Mass of `some A` under `sampleLCDUntypedTrial K n k` when `A ∈ hollowMatFinset K n k 0`. -/
@[simp] theorem sampleLCDUntypedTrial_some_of_mem (K : Type*) [Field K] [Fintype K] (n k : ℕ)
    {A : Matrix (Fin k) (Fin n) K} (hA : A ∈ hollowMatFinset K n k 0) :
    sampleLCDUntypedTrial K n k (some A) = ((Nat.card K ^ (k * n) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [sampleLCDUntypedTrial_def, uniform_filter_some _ (hollowMatFinset K n k 0)
    (_instS := fun _ ↦ Classical.propDecidable _) (fun _ ↦ mem_hollowMatFinset_zero_iff),
    card_matrix_eq_natCard_pow]
  simp [hA]

/-- Mass of `some A` under `sampleLCDUntypedTrial K n k` when `A ∉ hollowMatFinset K n k 0`. -/
@[simp] theorem sampleLCDUntypedTrial_some_of_notMem (K : Type*) [Field K] [Fintype K]
    (n k : ℕ) {A : Matrix (Fin k) (Fin n) K} (hA : A ∉ hollowMatFinset K n k 0) :
    sampleLCDUntypedTrial K n k (some A) = 0 := by
  classical
  rw [sampleLCDUntypedTrial_def, uniform_filter_some _ (hollowMatFinset K n k 0)
    (_instS := fun _ ↦ Classical.propDecidable _) (fun _ ↦ mem_hollowMatFinset_zero_iff),
    card_matrix_eq_natCard_pow]
  simp [hA]

/-- Failure (`none`) probability of `sampleLCDUntypedTrial K n k`. -/
theorem sampleLCDUntypedTrial_none (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    sampleLCDUntypedTrial K n k none =
      ((Nat.card K ^ (k * n) - (hollowMatFinset K n k 0).card : ℕ) : ℝ≥0∞) *
        ((Nat.card K ^ (k * n) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [sampleLCDUntypedTrial_def, uniform_filter_none _ (hollowMatFinset K n k 0)
    (fun _ ↦ mem_hollowMatFinset_zero_iff), card_matrix_eq_natCard_pow]

/-- Untyped `SampleLCD` variant (`rem:algo:samplelcd`, part 1) that checks full rank and LCD
without checking the Euclidean square class. -/
def sampleLCDUntyped (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    (k : ℕ) → PMF (Option (Matrix (Fin k) (Fin n) K))
  | 0 => PMF.pure (some (Matrix.of fun i _ ↦ Fin.elim0 i))
  | k + 1 => retryPMF (k + 1) (sampleLCDUntypedTrial K n (k + 1))

/-- Zero-dimension case of `sampleLCDUntyped`. -/
@[simp] theorem sampleLCDUntyped_zero (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    sampleLCDUntyped K n 0 = PMF.pure (some (Matrix.of fun i _ ↦ Fin.elim0 i)) :=
  sampleLCDUntyped.eq_1 K n

/-- Positive-dimension case of `sampleLCDUntyped`. -/
theorem sampleLCDUntyped_succ (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    sampleLCDUntyped K n (k + 1) = retryPMF (k + 1) (sampleLCDUntypedTrial K n (k + 1)) :=
  sampleLCDUntyped.eq_2 K n k

/-- Soundness on support for `sampleLCDUntyped`. -/
theorem sampleLCDUntyped_support_spec (K : Type*) [Field K] [Fintype K] {n k : ℕ}
    {A : Matrix (Fin k) (Fin n) K} (hA : some A ∈ (sampleLCDUntyped K n k).support) :
    LinearIndependent K A.row ∧ A.generatedBy.IsLCD := by
  cases k with
  | zero =>
      refine ⟨linearIndependent_empty_type, ?_⟩
      rw [Matrix.generatedBy_eq_span_rows, Set.range_eq_empty, Submodule.span_empty]
      exact Submodule.isLCD_bot
  | succ k =>
      rw [sampleLCDUntyped_succ] at hA
      have ht := retryPMF_support_some hA
      rw [PMF.mem_support_iff] at ht
      have hmem : A ∈ hollowMatFinset K n (k + 1) 0 := by
        by_contra hnot
        exact ht (sampleLCDUntypedTrial_some_of_notMem K n (k + 1) hnot)
      rw [mem_hollowMatFinset, Submodule.finrank_eq_zero,
        Submodule.euclideanHull_eq_bot_iff_isLCD] at hmem
      exact hmem

/-- Single-trial failure probability of `sampleLCDUntypedTrial` is strictly less than `1`. -/
theorem sampleLCDUntypedTrial_none_lt_one (K : Type*) [Field K] [Fintype K] {n k : ℕ}
    (hk : k ≤ n) : sampleLCDUntypedTrial K n k none < 1 := by
  have hpos : 0 < (hollowMatFinset K n k 0).card :=
    Finset.card_pos.mpr (nonempty_hollowMatFinset (nonempty_hollowMatSet_zero K hk))
  have hle := finset_card_matrix_le K (hollowMatFinset K n k 0)
  have hlt : Nat.card K ^ (k * n) - (hollowMatFinset K n k 0).card < Nat.card K ^ (k * n) := by
    omega
  rw [sampleLCDUntypedTrial_none, ← div_eq_mul_inv,
    ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr (pow_ne_zero _ Nat.card_pos.ne')))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast hlt

/-- `sampleLCDUntyped` fails with probability strictly less than `1`. -/
theorem sampleLCDUntyped_none_lt_one (K : Type*) [Field K] [Fintype K] {n k : ℕ} (hk : k ≤ n) :
    sampleLCDUntyped K n k none < 1 := by
  cases k with
  | zero => simp
  | succ k => exact retryPMF_none_lt_one (by omega) (sampleLCDUntypedTrial_none_lt_one K hk)

/-- Unconditional failure bound for `sampleLCDUntyped` when `2 ∈ Kˣ`, `0 < k`, `2 * k ≤ n`. -/
theorem sampleLCDUntyped_none_le (K : Type*) [Field K] [Fintype K] [Invertible (2 : K)]
    {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n) :
    (sampleLCDUntyped K n k none).toReal ≤
      (1 / 2 + (k : ℝ) / (2 * (Nat.card K : ℝ) ^ k)) ^ k := by
  classical
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk0).symm⟩
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hq0 : (0 : ℝ) < Nat.card K := by exact_mod_cast (by omega : 0 < Nat.card K)
  have hle := finset_card_matrix_le K (hollowMatFinset K n (k' + 1) 0)
  have hqpow_ne : (Nat.card K : ℝ) ^ ((k' + 1) * n) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hGL : (Nat.card (GL (Fin (k' + 1)) K) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := GL (Fin (k' + 1)) K)).ne'
  have hMass :
      ((Submodule.lcdMass (Nat.card K) (quadraticChar K (-1)) n (k' + 1) : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast (lcdMass_pos hq3 hk
      (quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := K))))).ne'
  have hs_eq : 1 - (sampleLCDUntypedTrial K n (k' + 1) none).toReal =
      (((fullRankMatFinset K n (k' + 1)).card : ℝ) / ((Nat.card K : ℝ) ^ ((k' + 1) * n))) *
        (lcdProb K n (k' + 1) : ℝ) := by
    have hnone_sub : 1 - (sampleLCDUntypedTrial K n (k' + 1) none).toReal =
        ((hollowMatFinset K n (k' + 1) 0).card : ℝ) / ((Nat.card K : ℝ) ^ ((k' + 1) * n)) := by
      rw [sampleLCDUntypedTrial_none, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_sub hle,
        Nat.cast_pow, div_eq_mul_inv]
      field_simp [hqpow_ne]; ring
    rw [hnone_sub, lcdProb_def, prop_count_lcd K (by omega : k' + 1 ≤ n), Rat.cast_div,
      Rat.cast_natCast, card_hollowMatFinset_real K (by omega : k' + 1 ≤ n),
      card_fullRankMatFinset_real]
    field_simp [hqpow_ne, hGL, card_codeSet_ne_zero K (by omega : k' + 1 ≤ n), hMass]
  have hFR := one_sub_k_mul_q_pow_le_fullRank_prob K hk
  have hhalf : (1 / 2 : ℝ) ≤ (lcdProb K n (k' + 1) : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (one_half_le_lcdProb K (by omega : k' + 1 ≤ n))
  have hmul : (1 - ((k' + 1 : ℕ) : ℝ) * (Nat.card K : ℝ) ^ (-((k' + 1 : ℕ) : ℤ))) * (1 / 2) ≤
      1 - (sampleLCDUntypedTrial K n (k' + 1) none).toReal := by
    rw [hs_eq]
    exact mul_le_mul hFR hhalf (by norm_num) ((k_mul_q_zpow_le_one (k := k' + 1) hq3).trans hFR)
  have hid : 1 - (1 - ((k' + 1 : ℕ) : ℝ) * (Nat.card K : ℝ) ^ (-((k' + 1 : ℕ) : ℤ))) * (1 / 2) =
      1 / 2 + ((k' + 1 : ℕ) : ℝ) / (2 * (Nat.card K : ℝ) ^ (k' + 1)) := by
    rw [_root_.zpow_neg, zpow_natCast]; field_simp [(pow_pos hq0 (k' + 1)).ne']; ring
  rw [sampleLCDUntyped_succ, retryPMF_none, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (by linarith) (k' + 1)

/-- Conditioned on not aborting, `sampleLCDUntyped K n k` equals `hollowMatPMF K n k 0`
(`rem:algo:samplelcd`, part 1). -/
theorem condSomePMF_sampleLCDUntyped (K : Type*) [Field K] [Fintype K] {n k : ℕ} (hk : k ≤ n)
    (h : sampleLCDUntyped K n k none ≠ 1) (hne : Nonempty (HollowMatSet K n k 0)) :
    condSomePMF (sampleLCDUntyped K n k) h = hollowMatPMF K n k 0 hne := by
  cases k with
  | zero =>
      rw [hollowMatPMF_def]
      have h' : (PMF.pure (some (Matrix.of fun i _ ↦ Fin.elim0 i) :
          Option (Matrix (Fin 0) (Fin n) K))) none ≠ 1 := by
        simpa only [sampleLCDUntyped_zero] using h
      rw [condSomePMF_congr (sampleLCDUntyped_zero K n) h h']
      exact condSomePMF_pure_zero_mat_eq n _ (nonempty_hollowMatFinset hne) h'
  | succ k =>
      have htrial := (sampleLCDUntypedTrial_none_lt_one K hk).ne
      have h' : retryPMF (k + 1) (sampleLCDUntypedTrial K n (k + 1)) none ≠ 1 := by
        simpa only [sampleLCDUntyped_succ] using h
      rw [condSomePMF_congr (sampleLCDUntyped_succ K n k) h h',
        condSomePMF_retryPMF (by omega) (sampleLCDUntypedTrial K n (k + 1)) h' htrial,
        hollowMatPMF_def]
      have hN0 : Nat.card K ^ ((k + 1) * n) ≠ 0 := pow_ne_zero _ Nat.card_pos.ne'
      exact condSomePMF_uniform_filter_eq _ _ (nonempty_hollowMatFinset hne)
        (Nat.card K ^ ((k + 1) * n)) hN0
        (fun _ hA ↦ sampleLCDUntypedTrial_some_of_mem K n (k + 1) hA)
        (fun _ hA ↦ sampleLCDUntypedTrial_some_of_notMem K n (k + 1) hA)
        (sampleLCDUntypedTrial_none K n (k + 1)) (finset_card_matrix_le K _) htrial

/-- Exact L1 / TV distance `0` between conditioned `sampleLCDUntyped` and `hollowMatPMF`. -/
theorem pmfL1Dist_condSomePMF_sampleLCDUntyped (K : Type*) [Field K] [Fintype K] {n k : ℕ}
    (hk : k ≤ n) (h : sampleLCDUntyped K n k none ≠ 1)
    (hne : Nonempty (HollowMatSet K n k 0)) :
    InformationTheory.pmfL1Dist (condSomePMF (sampleLCDUntyped K n k) h)
      (hollowMatPMF K n k 0 hne) = 0 := by
  rw [condSomePMF_sampleLCDUntyped K hk h hne, InformationTheory.pmfL1Dist_self]

/-- Coin-flip `SampleLCD` variant (`rem:algo:samplelcd`, part 2): samples a uniform coin flip
`b : Bool` and executes `sampleLCD K n k (if b then 1 else -1)`. -/
def sampleLCDCoinFlip (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (n k : ℕ) : PMF (Option (Matrix (Fin k) (Fin n) K)) :=
  (PMF.uniformFintype Bool).bind fun b ↦ sampleLCD K n k (if b then 1 else -1)

/-- Exact mass evaluation of `sampleLCDCoinFlip`. -/
@[simp] theorem sampleLCDCoinFlip_apply (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (n k : ℕ) (o : Option (Matrix (Fin k) (Fin n) K)) :
    sampleLCDCoinFlip K n k o =
      (2 : ℝ≥0∞)⁻¹ * sampleLCD K n k 1 o + (2 : ℝ≥0∞)⁻¹ * sampleLCD K n k (-1) o := by
  rw [sampleLCDCoinFlip, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  simp

/-- Soundness on support for `sampleLCDCoinFlip` when `0 < k`. -/
theorem sampleLCDCoinFlip_support_spec (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk0 : 0 < k) {A : Matrix (Fin k) (Fin n) K}
    (hA : some A ∈ (sampleLCDCoinFlip K n k).support) :
    LinearIndependent K A.row ∧ A.generatedBy.IsLCD := by
  rw [sampleLCDCoinFlip, PMF.mem_support_bind_iff] at hA
  rcases hA with ⟨b, _, hb⟩
  have hspec := sampleLCD_support_spec K (fun h ↦ (hk0.ne' h).elim) hb
  exact ⟨hspec.1, hspec.2.1⟩

/-- `sampleLCDCoinFlip` fails with probability strictly less than `1` for `0 < k`, `2 * k ≤ n`. -/
theorem sampleLCDCoinFlip_none_lt_one (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n) :
    sampleLCDCoinFlip K n k none < 1 := by
  rw [sampleLCDCoinFlip_apply]
  have h1 := sampleLCD_none_lt_one K hk (Or.inl rfl) (fun h ↦ (hk0.ne' h).elim)
  have h2 := sampleLCD_none_lt_one K hk (Or.inr rfl) (fun h ↦ (hk0.ne' h).elim)
  have hmul : ∀ {x : ℝ≥0∞}, x < 1 → (2 : ℝ≥0∞)⁻¹ * x < (2 : ℝ≥0∞)⁻¹ := fun hx ↦ by
    simpa only [mul_one] using ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hx
  exact (ENNReal.add_lt_add (hmul h1) (hmul h2)).trans_eq ENNReal.inv_two_add_inv_two

private lemma one_sub_pow_eq_one_sub_mul_geom_sum (u : ℝ) (k : ℕ) :
    1 - u ^ k = (1 - u) * ∑ i ∈ Finset.range k, u ^ i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ']; ring

private lemma concave_ratio_dist {c r₁ r₂ : ℝ} {k : ℕ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hk : 1 ≤ k) (hr1 : 0 < r₁) (hr2 : 0 < r₂) (hr_sum : r₁ + r₂ = 1) :
    |(1 - (1 - c * r₁) ^ k) / ((1 - (1 - c * r₁) ^ k) + (1 - (1 - c * r₂) ^ k)) - r₁| ≤
      |1 / 2 - r₁| := by
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · have h := this hr2 hr1 (by linarith) (le_of_not_ge hle)
    have ha1 : 0 < 1 - (1 - c * r₁) ^ k :=
      sub_pos.mpr (pow_lt_one₀ (by nlinarith) (by nlinarith) (by omega))
    have ha2 : 0 < 1 - (1 - c * r₂) ^ k :=
      sub_pos.mpr (pow_lt_one₀ (by nlinarith) (by nlinarith) (by omega))
    have hsum : ((1 - (1 - c * r₁) ^ k) /
          ((1 - (1 - c * r₁) ^ k) + (1 - (1 - c * r₂) ^ k)) - r₁) +
        ((1 - (1 - c * r₂) ^ k) /
          ((1 - (1 - c * r₂) ^ k) + (1 - (1 - c * r₁) ^ k)) - r₂) = 0 := by
      rw [add_comm (1 - (1 - c * r₂) ^ k) (1 - (1 - c * r₁) ^ k), sub_add_sub_comm,
        ← add_div, div_self (add_pos ha1 ha2).ne', hr_sum, sub_self]
    rw [eq_neg_of_add_eq_zero_left hsum, abs_neg,
      show 1 / 2 - r₁ = -(1 / 2 - r₂) by linarith, abs_neg]
    exact h
  set a₁ := 1 - (1 - c * r₁) ^ k; set a₂ := 1 - (1 - c * r₂) ^ k
  have hu1_pos : 0 ≤ 1 - c * r₁ := by nlinarith
  have hu2_pos : 0 ≤ 1 - c * r₂ := by nlinarith
  have ha1_pos : 0 < a₁ := sub_pos.mpr (pow_lt_one₀ hu1_pos (by nlinarith) (by omega))
  have ha2_pos : 0 < a₂ := sub_pos.mpr (pow_lt_one₀ hu2_pos (by nlinarith) (by omega))
  have hadd_pos : 0 < a₁ + a₂ := add_pos ha1_pos ha2_pos
  have hu_le : 1 - c * r₂ ≤ 1 - c * r₁ := by nlinarith
  have ha_le : a₁ ≤ a₂ := by dsimp [a₁, a₂]; linarith [pow_le_pow_left₀ hu2_pos hu_le k]
  have hS_le : ∑ i ∈ Finset.range k, (1 - c * r₂) ^ i ≤ ∑ i ∈ Finset.range k, (1 - c * r₁) ^ i :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hu2_pos hu_le i
  have ha1_fac : a₁ = c * r₁ * ∑ i ∈ Finset.range k, (1 - c * r₁) ^ i := by
    dsimp [a₁]; rw [one_sub_pow_eq_one_sub_mul_geom_sum, show 1 - (1 - c * r₁) = c * r₁ by ring]
  have ha2_fac : a₂ = c * r₂ * ∑ i ∈ Finset.range k, (1 - c * r₂) ^ i := by
    dsimp [a₂]; rw [one_sub_pow_eq_one_sub_mul_geom_sum, show 1 - (1 - c * r₂) = c * r₂ by ring]
  have hcr : c * (r₁ * a₂) ≤ c * (r₂ * a₁) := by
    rw [show c * (r₁ * a₂) = (c * r₁) * (c * r₂) * ∑ i ∈ Finset.range k, (1 - c * r₂) ^ i by
        rw [ha2_fac]; ring,
      show c * (r₂ * a₁) = (c * r₁) * (c * r₂) * ∑ i ∈ Finset.range k, (1 - c * r₁) ^ i by
        rw [ha1_fac]; ring]
    exact mul_le_mul_of_nonneg_left hS_le (by positivity)
  have hcross : r₁ * a₂ ≤ r₂ * a₁ := le_of_mul_le_mul_left hcr hc0
  have hlo : r₁ ≤ a₁ / (a₁ + a₂) := by
    rw [le_div_iff₀ hadd_pos]
    calc r₁ * (a₁ + a₂) = r₁ * a₁ + r₁ * a₂ := by ring
      _ ≤ (r₁ + r₂) * a₁ := by linarith
      _ = a₁ := by rw [hr_sum, one_mul]
  have hhi : a₁ / (a₁ + a₂) ≤ 1 / 2 := by rw [div_le_div_iff₀ hadd_pos (by norm_num)]; linarith
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

private lemma two_block_pmfL1Dist_eq {α : Type*} [Fintype α] [DecidableEq α]
    (S₁ S₂ S : Finset α) (hdisj : Disjoint S₁ S₂) (hunion : S = S₁ ∪ S₂)
    (h1_pos : (0 : ℝ) < S₁.card) (h2_pos : (0 : ℝ) < S₂.card)
    (p q : PMF α) {a₁ a₂ r₁ r₂ : ℝ} (hadd : a₁ + a₂ ≠ 0)
    (hr1 : r₁ = (S₁.card : ℝ) / (S.card : ℝ)) (hr2 : r₁ + r₂ = 1)
    (hp : ∀ x, (p x).toReal =
      (if x ∈ S₁ then a₁ / ((a₁ + a₂) * (S₁.card : ℝ)) else 0) +
        (if x ∈ S₂ then a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) else 0))
    (hq : ∀ x, (q x).toReal = if x ∈ S then (S.card : ℝ)⁻¹ else 0) :
    InformationTheory.pmfL1Dist p q = 2 * |a₁ / (a₁ + a₂) - r₁| := by
  have hcard : (S.card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (by rw [hunion, Finset.card_union_of_disjoint hdisj] :
      S.card = S₁.card + S₂.card)
  have hS_pos : (0 : ℝ) < S.card := by linarith
  have hr2_eq : r₂ = (S₂.card : ℝ) / (S.card : ℝ) := by
    have : (S₁.card : ℝ) / (S.card : ℝ) + (S₂.card : ℝ) / (S.card : ℝ) = 1 := by
      rw [← add_div, ← hcard, div_self hS_pos.ne']
    linarith
  have hsplit : (∑ x : α, |(p x).toReal - (q x).toReal|) =
      ∑ x ∈ S, |(p x).toReal - (q x).toReal| := by
    symm; refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS ↦ ?_
    have hx1 : x ∉ S₁ := fun h ↦ hxS (hunion ▸ Finset.mem_union_left S₂ h)
    have hx2 : x ∉ S₂ := fun h ↦ hxS (hunion ▸ Finset.mem_union_right S₁ h)
    simp [hp x, hq x, hxS, hx1, hx2]
  have hsum1 : (∑ x ∈ S₁, |(p x).toReal - (q x).toReal|) = |a₁ / (a₁ + a₂) - r₁| := by
    have hterm1 : ∀ x ∈ S₁, |(p x).toReal - (q x).toReal| =
        |a₁ / ((a₁ + a₂) * (S₁.card : ℝ)) - (S.card : ℝ)⁻¹| := fun x hx1 ↦ by
      simp [hp x, hq x, hx1, Finset.disjoint_left.mp hdisj hx1,
        hunion ▸ Finset.mem_union_left S₂ hx1]
    rw [Finset.sum_congr rfl hterm1, Finset.sum_const, nsmul_eq_mul,
      show (S₁.card : ℝ) * |a₁ / ((a₁ + a₂) * (S₁.card : ℝ)) - (S.card : ℝ)⁻¹| =
        |(S₁.card : ℝ) * (a₁ / ((a₁ + a₂) * (S₁.card : ℝ)) - (S.card : ℝ)⁻¹)| by
        rw [abs_mul, abs_of_pos h1_pos]]
    congr 1; rw [hr1]; field_simp [hadd, h1_pos.ne', hS_pos.ne']
  have hsum2 : (∑ x ∈ S₂, |(p x).toReal - (q x).toReal|) = |a₁ / (a₁ + a₂) - r₁| := by
    have hterm2 : ∀ x ∈ S₂, |(p x).toReal - (q x).toReal| =
        |a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) - (S.card : ℝ)⁻¹| := fun x hx2 ↦ by
      simp [hp x, hq x, hx2, Finset.disjoint_right.mp hdisj hx2,
        hunion ▸ Finset.mem_union_right S₁ hx2]
    have hstep : (S₂.card : ℝ) * (a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) - (S.card : ℝ)⁻¹) =
        -(a₁ / (a₁ + a₂) - r₁) := by
      have hid1 : a₁ / (a₁ + a₂) + a₂ / (a₁ + a₂) = 1 := by rw [← add_div, div_self hadd]
      have hid2 : (S₂.card : ℝ) * (a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) - (S.card : ℝ)⁻¹) =
          a₂ / (a₁ + a₂) - r₂ := by rw [hr2_eq]; field_simp [hadd, h2_pos.ne', hS_pos.ne']
      linarith
    rw [Finset.sum_congr rfl hterm2, Finset.sum_const, nsmul_eq_mul,
      show (S₂.card : ℝ) * |a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) - (S.card : ℝ)⁻¹| =
        |(S₂.card : ℝ) * (a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) - (S.card : ℝ)⁻¹)| by
        rw [abs_mul, abs_of_pos h2_pos], hstep, abs_neg]
  rw [InformationTheory.pmfL1Dist_def, hsplit, hunion, Finset.sum_union hdisj, hsum1, hsum2,
    two_mul]

private lemma sampleLCD_some_toReal (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (A : Matrix (Fin k) (Fin n) K) :
    (sampleLCD K n k χ (some A)).toReal =
      (1 - (sampleLCD K n k χ none).toReal) *
        (if A ∈ typedHollowMatFinset K n k 0 χ then
          ((typedHollowMatFinset K n k 0 χ).card : ℝ)⁻¹ else 0) := by
  have hk0' : k = 0 → χ = 1 := fun h0 ↦ (hk0.ne' h0).elim
  have hlt := sampleLCD_none_lt_one K hk hχ hk0'
  have hne := nonempty_typedHollowMatSet_zero K hk hχ hk0'
  have hmul : sampleLCD K n k χ (some A) =
      (1 - sampleLCD K n k χ none) * typedHollowMatPMF K n k 0 χ hne A := by
    rw [← condSomePMF_sampleLCD K hk hχ hk0' hlt.ne hne, condSomePMF_apply, div_eq_mul_inv,
      mul_left_comm, ENNReal.mul_inv_cancel (tsub_pos_iff_lt.mpr hlt).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), mul_one]
  rw [hmul, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
    ENNReal.toReal_one]
  congr 1; split_ifs with hA
  · rw [typedHollowMatPMF_apply_of_mem hne (mem_typedHollowMatFinset.mp hA),
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [typedHollowMatPMF_apply_of_notMem hne (mt mem_typedHollowMatFinset.mpr hA),
      ENNReal.toReal_zero]

private lemma toReal_half_add_half {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    ((2 : ℝ≥0∞)⁻¹ * x + (2 : ℝ≥0∞)⁻¹ * y).toReal = (1 / 2 : ℝ) * (x.toReal + y.toReal) := by
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hx)
      (ENNReal.mul_ne_top (by norm_num) hy),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    show ((2 : ℝ≥0∞)).toReal = 2 by norm_num, ← mul_add, one_div]

/-- Total-variation bound (`rem:algo:samplelcd`, part 2): for `0 < k`, `2 * k ≤ n`, the
conditioned output distribution of `sampleLCDCoinFlip` is within TV distance `q ^ (-k / 2)` of
`hollowMatPMF K n k 0`: `(1 / 2) * pmfL1Dist (condSomePMF (sampleLCDCoinFlip K n k) h)
(hollowMatPMF K n k 0 hne) ≤ q ^ (-k / 2)`. -/
theorem tv_condSomePMF_sampleLCDCoinFlip_le (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n)
    (h : sampleLCDCoinFlip K n k none ≠ 1) (hne : Nonempty (HollowMatSet K n k 0)) :
    (1 / 2 : ℝ) * InformationTheory.pmfL1Dist (condSomePMF (sampleLCDCoinFlip K n k) h)
        (hollowMatPMF K n k 0 hne) ≤
      (Nat.card K : ℝ) ^ (-(k : ℝ) / 2) := by
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hε := quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := K)))
  have hne1 := nonempty_typedHollowMatSet_zero K hk (Or.inl rfl) (fun h0 ↦ (hk0.ne' h0).elim)
  have hne_m1 := nonempty_typedHollowMatSet_zero K hk (Or.inr rfl) (fun h0 ↦ (hk0.ne' h0).elim)
  let S₁ := typedHollowMatFinset K n k 0 1
  let S₂ := typedHollowMatFinset K n k 0 (-1)
  let S := hollowMatFinset K n k 0
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun A h1 h2 ↦ by
    have := (mem_typedHollowMatFinset.mp h1).2.2; have := (mem_typedHollowMatFinset.mp h2).2.2
    omega
  have hunion : S = S₁ ∪ S₂ := by
    ext A; simp only [S, S₁, S₂, Finset.mem_union, mem_hollowMatFinset, mem_typedHollowMatFinset]
    exact ⟨fun ⟨hli, hh⟩ ↦ (Submodule.euclideanSquareClass_eq_one_or_neg_one A.generatedBy).elim
        (fun e1 ↦ Or.inl ⟨hli, hh, e1⟩) (fun em1 ↦ Or.inr ⟨hli, hh, em1⟩),
      fun hA ↦ hA.elim (fun ⟨hli, hh, _⟩ ↦ ⟨hli, hh⟩) (fun ⟨hli, hh, _⟩ ↦ ⟨hli, hh⟩)⟩
  have hM1_pos : (0 : ℝ) < S₁.card :=
    by exact_mod_cast Finset.card_pos.mpr (nonempty_typedHollowMatFinset hne1)
  have hM2_pos : (0 : ℝ) < S₂.card :=
    by exact_mod_cast Finset.card_pos.mpr (nonempty_typedHollowMatFinset hne_m1)
  let r₁ : ℝ := ((Submodule.lcdTypedMass (Nat.card K) (quadraticChar K (-1)) n k 1 : ℚ) : ℝ) /
    ((Submodule.lcdMass (Nat.card K) (quadraticChar K (-1)) n k : ℚ) : ℝ)
  let r₂ : ℝ := ((Submodule.lcdTypedMass (Nat.card K) (quadraticChar K (-1)) n k (-1) : ℚ) : ℝ) /
    ((Submodule.lcdMass (Nat.card K) (quadraticChar K (-1)) n k : ℚ) : ℝ)
  have hmass_pos : (0 : ℝ) < ((Submodule.lcdMass (Nat.card K)
      (quadraticChar K (-1)) n k : ℚ) : ℝ) := by exact_mod_cast lcdMass_pos hq3 hk hε
  have hr_sum : r₁ + r₂ = 1 := by
    dsimp [r₁, r₂]; rw [← add_div, div_eq_one_iff_eq hmass_pos.ne']
    exact_mod_cast Submodule.lcdTypedMass_pos_add_neg hq3 (by omega) hε
  have hr1_pos : 0 < r₁ := div_pos (by
    exact_mod_cast lcdTypedMass_pos hq3 hk hε (Or.inl rfl) (fun _ ↦ rfl)) hmass_pos
  have hr2_pos : 0 < r₂ := div_pos (by
    exact_mod_cast lcdTypedMass_pos hq3 hk hε (Or.inr rfl) (fun h0 ↦ (hk0.ne' h0).elim)) hmass_pos
  have hr1_eq_M : r₁ = (S₁.card : ℝ) / (S.card : ℝ) := by
    dsimp [S₁, S, r₁]
    rw [card_typedHollowMatFinset_real K (by omega) (Or.inl rfl),
      card_hollowMatFinset_real K (by omega),
      mul_div_mul_right _ _ (by exact_mod_cast (Nat.card_pos (α := GL (Fin k) K)).ne')]
  let c : ℝ :=
    (((fullRankMatFinset K n k).card : ℝ) / ((Nat.card K : ℝ) ^ (k * n))) * (lcdProb K n k : ℝ)
  have hFpos : 0 < (fullRankMatFinset K n k).card :=
    Finset.card_pos.mpr (nonempty_fullRankMatFinset (K := K) (by omega))
  have hc0 : 0 < c := mul_pos
    (div_pos (Nat.cast_pos.mpr hFpos) (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _))
    (Rat.cast_pos.mpr ((by norm_num : (0 : ℚ) < 1 / 2).trans_le (one_half_le_lcdProb K (by omega))))
  have hc1 : c ≤ 1 := by
    have hFR_le : ((fullRankMatFinset K n k).card : ℝ) / ((Nat.card K : ℝ) ^ (k * n)) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast finset_card_matrix_le K (fullRankMatFinset K n k))
        (by positivity)
    have hsub : LCDCodeSet K n k ⊆ CodeSet K n k :=
      fun _ hC ↦ mem_codeSet.mpr (mem_lcdCodeSet.mp hC).1
    have hL_rat : lcdProb K n k ≤ 1 := by
      rw [lcdProb_def]
      exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)
    have hL0 : (0 : ℝ) ≤ (lcdProb K n k : ℝ) :=
      Rat.cast_nonneg.mpr ((by norm_num : (0 : ℚ) ≤ 1 / 2).trans (one_half_le_lcdProb K (by omega)))
    exact (mul_le_of_le_one_left hL0 hFR_le).trans (by exact_mod_cast hL_rat)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk0).symm⟩
  let a₁ : ℝ := 1 - (sampleLCD K n (k' + 1) 1 none).toReal
  let a₂ : ℝ := 1 - (sampleLCD K n (k' + 1) (-1) none).toReal
  have ha1_eq : a₁ = 1 - (1 - c * r₁) ^ (k' + 1) := by
    have htr := one_sub_sampleLCDTrial_none_eq K hk (Or.inl rfl)
    dsimp [a₁]; rw [sampleLCD_succ, retryPMF_none, ENNReal.toReal_pow]
    rw [show (sampleLCDTrial K n (k' + 1) 1 none).toReal = 1 - c * r₁ by dsimp [c, r₁]; linarith]
  have ha2_eq : a₂ = 1 - (1 - c * r₂) ^ (k' + 1) := by
    have htr := one_sub_sampleLCDTrial_none_eq K hk (Or.inr rfl)
    dsimp [a₂]; rw [sampleLCD_succ, retryPMF_none, ENNReal.toReal_pow]
    rw [show (sampleLCDTrial K n (k' + 1) (-1) none).toReal = 1 - c * r₂ by dsimp [c, r₂]; linarith]
  have ha1_pos : 0 < a₁ :=
    ha1_eq ▸ sub_pos.mpr (pow_lt_one₀ (by nlinarith) (by nlinarith) (by omega))
  have ha2_pos : 0 < a₂ :=
    ha2_eq ▸ sub_pos.mpr (pow_lt_one₀ (by nlinarith) (by nlinarith) (by omega))
  have hadd_ne : a₁ + a₂ ≠ 0 := (add_pos ha1_pos ha2_pos).ne'
  have hp_eval : ∀ A : Matrix (Fin (k' + 1)) (Fin n) K,
      ((condSomePMF (sampleLCDCoinFlip K n (k' + 1)) h) A).toReal =
        (if A ∈ S₁ then a₁ / ((a₁ + a₂) * (S₁.card : ℝ)) else 0) +
          (if A ∈ S₂ then a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) else 0) := fun A ↦ by
    have hnum_coin : (sampleLCDCoinFlip K n (k' + 1) (some A)).toReal = (1 / 2 : ℝ) *
        ((sampleLCD K n (k' + 1) 1 (some A)).toReal +
          (sampleLCD K n (k' + 1) (-1) (some A)).toReal) := by
      rw [sampleLCDCoinFlip_apply, toReal_half_add_half
        ((sampleLCD K n (k' + 1) 1).apply_ne_top _) ((sampleLCD K n (k' + 1) (-1)).apply_ne_top _)]
    have hden_coin :
        (1 - sampleLCDCoinFlip K n (k' + 1) none).toReal = (1 / 2 : ℝ) * (a₁ + a₂) := by
      rw [ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one,
        sampleLCDCoinFlip_apply, toReal_half_add_half ((sampleLCD K n (k' + 1) 1).apply_ne_top _)
          ((sampleLCD K n (k' + 1) (-1)).apply_ne_top _)]
      dsimp [a₁, a₂]; ring
    rw [condSomePMF_apply, ENNReal.toReal_div, hnum_coin, hden_coin,
      sampleLCD_some_toReal K hk0 hk (Or.inl rfl) A,
      sampleLCD_some_toReal K hk0 hk (Or.inr rfl) A,
      mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0), add_div]
    congr 1
    · dsimp [S₁, a₁]; split_ifs <;> [field_simp [hM1_pos.ne', hadd_ne]; simp]
    · dsimp [S₂, a₂]; split_ifs <;> [field_simp [hM2_pos.ne', hadd_ne]; simp]
  have hq_eval : ∀ A : Matrix (Fin (k' + 1)) (Fin n) K,
      (hollowMatPMF K n (k' + 1) 0 hne A).toReal = if A ∈ S then (S.card : ℝ)⁻¹ else 0 := fun A ↦ by
    split_ifs with hA
    · rw [hollowMatPMF_apply_of_mem hne (mem_hollowMatFinset.mp hA), ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
    · rw [hollowMatPMF_apply_of_notMem hne (mt mem_hollowMatFinset.mpr hA), ENNReal.toReal_zero]
  rw [two_block_pmfL1Dist_eq S₁ S₂ S hdisj hunion hM1_pos hM2_pos _ _ hadd_ne
      hr1_eq_M hr_sum hp_eval hq_eval,
    show (1 / 2 : ℝ) * (2 * |a₁ / (a₁ + a₂) - r₁|) = |a₁ / (a₁ + a₂) - r₁| by ring,
    ha1_eq, ha2_eq]
  have hr1_bound := abs_lcdTypedMass_div_lcdMass_sub_one_half_le hq3 hk0 hk hε (Or.inl rfl)
  rw [abs_sub_comm] at hr1_bound
  exact (concave_ratio_dist hc0 hc1 hk0 hr1_pos hr2_pos hr_sum).trans hr1_bound

end SampleLCDVariants

end Papers.arxiv_2610_08664

end
