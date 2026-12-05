module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hikmet Burak Özcan, "The spectrum of
   $(ξα^n)$ can be uncountable", arXiv:2609.07714, https://arxiv.org/abs/2609.07714. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hikmet Burak Özcan,
"The spectrum of $(\xi\alpha^n)$ can be uncountable", arXiv:2609.07714 (v1),
https://arxiv.org/abs/2609.07714. Original paper copyright (c) 2026 Hikmet Burak Özcan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2609_07714/README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Basic

/-!
# Tijdeman Shadowing for Real Exponential Sequences

This module formalizes the real-base Tijdeman shadowing construction and error-range sharpness note
from Hikmet Burak Özcan, *The spectrum of $(\xi\alpha^n)$ can be uncountable* (`arXiv:2609.07714v1`,
Section 2 and Remark 5.2), proved under standard Lean axioms.

Given a real base $\alpha > 1$, an initial integer $m$, and an arbitrary target sequence
$y : \mathbb{N} \to \mathbb{R}$, Tijdeman's rounding recursion defines integers $x_n$ by $x_0 = m$
and $x_{n+1} = \lfloor \alpha (x_n + y_n) - y_{n+1} + 1/2 \rfloor$. Each single-step rounding
defect $e_{n+1} = (x_{n+1} + y_{n+1}) - \alpha(x_n + y_n)$ lies unconditionally in $(-1/2, 1/2]$,
yielding an absolutely convergent telescoping series for $\xi = \lim_{n \to \infty} x_n \alpha^{-n}$
whenever $y_n \in [0, 1)$, together with the uniform nearest-integer shadowing bound
$\|\xi \alpha^n - y_n\| \le 1 / (2(\alpha - 1))$ and positivity $\xi > m - 1 / (2(\alpha - 1)) > 0$
when $\alpha > 2$ and $m \ge 1$. Finally, when $E \ge 1/4$, any two real targets $y_1, y_2$ admit a
common $z \in \mathbb{R}$ within nearest-integer distance $E$, explaining why separating continuum
many $\xi$ requires $2 E < 1/2$ ($\alpha > 3$, or passing to a power $\beta = \alpha^q > 3$).

## Main declarations

- `Real.tijdemanApprox`, `Real.tijdemanApprox_def`, `Real.tijdemanApprox_zero`,
  `Real.tijdemanApprox_succ`: Tijdeman's recursive integer sequence $x_n$.
- `Real.tijdemanStepError`, `Real.tijdemanStepError_def`, `Real.neg_half_lt_tijdemanStepError`,
  `Real.tijdemanStepError_le_half`, `Real.abs_tijdemanStepError_le_half`: single-step rounding
  defects $e_{n+1} \in (-1/2, 1/2]$.
- `Real.tijdemanLimit`, `Real.tijdemanLimit_def`, `Real.summable_tijdemanStepError_mul_inv_pow`,
  `Real.tijdemanApprox_add_mul_inv_pow`: series definition of $\xi$, absolute summability for
  $\alpha > 1$, and finite telescoping identity.
- `Real.tendsto_tijdemanApprox_mul_inv_pow`, `Real.tendsto_tijdemanApprox_mul_zpow_neg`,
  `Real.distInt_tijdemanLimit_mul_pow_sub_le`, `Real.abs_tijdemanLimit_sub_add_le`,
  `Real.sub_lt_tijdemanLimit`, `Real.sub_inv_two_mul_sub_one_pos`, `Real.tijdemanLimit_pos`:
  sharp component estimates for the Tijdeman limit.
- `Real.tijdeman_shadowing`, `Real.tijdeman_shadowing_three_one_third`: bundled Tijdeman shadowing
  lemma for $\alpha > 2$, $m \ge 1$, and $y_n \in [0, 1)$, plus concrete instantiation at
  $\alpha = 3$, $m = 1$, $y_n = 1/3$.
- `Real.exists_common_distInt_le_of_quarter_le`: midpoint witness showing that $E \ge 1/4$ never
  separates two circle targets via nearest-integer distance alone.

## Source correspondence

- `uncountable_spectrum.tex` (`arXiv:2609.07714v1`), Section 2,
  Lemma 2.1 and `\eqref{eq:shadow}`–`\eqref{eq:Tk}`:
  `Real.tijdemanApprox`, `Real.tijdemanStepError`, `Real.neg_half_lt_tijdemanStepError`,
  `Real.tijdemanStepError_le_half`, `Real.abs_tijdemanStepError_le_half`, `Real.tijdemanLimit`,
  `Real.summable_tijdemanStepError_mul_inv_pow`, `Real.tijdemanApprox_add_mul_inv_pow`,
  `Real.tendsto_tijdemanApprox_mul_inv_pow`, `Real.tendsto_tijdemanApprox_mul_zpow_neg`,
  `Real.distInt_tijdemanLimit_mul_pow_sub_le`, `Real.abs_tijdemanLimit_sub_add_le`,
  `Real.sub_lt_tijdemanLimit`, `Real.sub_inv_two_mul_sub_one_pos`, `Real.tijdemanLimit_pos`,
  `Real.tijdeman_shadowing`, `Real.tijdeman_shadowing_three_one_third`.
- `uncountable_spectrum.tex` (`arXiv:2609.07714v1`), Section 5,
  Remark 5.2: `Real.exists_common_distInt_le_of_quarter_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Real

/-! ### Tijdeman integer approximation sequence -/

/-- Tijdeman's recursive integer approximation sequence $x_n$ for a real base $\alpha$, initial
integer $x_0 = m$, and target sequence $y : \mathbb{N} \to \mathbb{R}$, defined recursively by
$x_{n+1} = \lfloor \alpha (x_n + y_n) - y_{n+1} + 1/2 \rfloor$. -/
noncomputable def tijdemanApprox (α : ℝ) (m : ℤ) (y : ℕ → ℝ) : ℕ → ℤ
  | 0 => m
  | n + 1 => ⌊α * ((tijdemanApprox α m y n : ℝ) + y n) - y (n + 1) + 1 / 2⌋

/-- Case-split definitional equation for `Real.tijdemanApprox`. -/
theorem tijdemanApprox_def (α : ℝ) (m : ℤ) (y : ℕ → ℝ) (n : ℕ) :
    tijdemanApprox α m y n =
      match n with
      | 0 => m
      | k + 1 => ⌊α * ((tijdemanApprox α m y k : ℝ) + y k) - y (k + 1) + 1 / 2⌋ := by
  cases n <;> rfl

/-- Initial value $x_0 = m$ of `Real.tijdemanApprox`. -/
@[simp, grind =]
theorem tijdemanApprox_zero (α : ℝ) (m : ℤ) (y : ℕ → ℝ) :
    tijdemanApprox α m y 0 = m :=
  rfl

/-- Recursive step $x_{n+1} = \lfloor \alpha (x_n + y_n) - y_{n+1} + 1/2 \rfloor$ of
`Real.tijdemanApprox`. -/
@[simp, grind =]
theorem tijdemanApprox_succ (α : ℝ) (m : ℤ) (y : ℕ → ℝ) (n : ℕ) :
    tijdemanApprox α m y (n + 1) =
      ⌊α * ((tijdemanApprox α m y n : ℝ) + y n) - y (n + 1) + 1 / 2⌋ :=
  rfl

/-! ### Step rounding errors and series limit -/

/-- Single-step rounding defect $e_{n+1} = (x_{n+1} + y_{n+1}) - \alpha (x_n + y_n)$ of Tijdeman's
approximation sequence at step $n \in \mathbb{N}$. -/
noncomputable def tijdemanStepError (α : ℝ) (m : ℤ) (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((tijdemanApprox α m y (n + 1) : ℝ) + y (n + 1)) -
    α * ((tijdemanApprox α m y n : ℝ) + y n)

/-- Definitional equality for `Real.tijdemanStepError`. -/
theorem tijdemanStepError_def (α : ℝ) (m : ℤ) (y : ℕ → ℝ) (n : ℕ) :
    tijdemanStepError α m y n =
      ((tijdemanApprox α m y (n + 1) : ℝ) + y (n + 1)) -
        α * ((tijdemanApprox α m y n : ℝ) + y n) :=
  rfl

/-- Every Tijdeman step rounding error satisfies $-1/2 < e_{n+1}$. -/
theorem neg_half_lt_tijdemanStepError (α : ℝ) (m : ℤ) (y : ℕ → ℝ) (n : ℕ) :
    -(1 / 2 : ℝ) < tijdemanStepError α m y n := by
  rw [tijdemanStepError_def, tijdemanApprox_succ]
  set t : ℝ := α * ((tijdemanApprox α m y n : ℝ) + y n) - y (n + 1)
  have hlt : t + 1 / 2 - 1 < (⌊t + 1 / 2⌋ : ℝ) := Int.sub_one_lt_floor (t + 1 / 2)
  have heq : ((⌊t + 1 / 2⌋ : ℝ) + y (n + 1)) - α * ((tijdemanApprox α m y n : ℝ) + y n) =
      (⌊t + 1 / 2⌋ : ℝ) - t := by
    ring
  linarith

/-- Every Tijdeman step rounding error satisfies $e_{n+1} \le 1/2$. -/
theorem tijdemanStepError_le_half (α : ℝ) (m : ℤ) (y : ℕ → ℝ) (n : ℕ) :
    tijdemanStepError α m y n ≤ 1 / 2 := by
  rw [tijdemanStepError_def, tijdemanApprox_succ]
  set t : ℝ := α * ((tijdemanApprox α m y n : ℝ) + y n) - y (n + 1)
  have hle : (⌊t + 1 / 2⌋ : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
  have heq : ((⌊t + 1 / 2⌋ : ℝ) + y (n + 1)) - α * ((tijdemanApprox α m y n : ℝ) + y n) =
      (⌊t + 1 / 2⌋ : ℝ) - t := by
    ring
  linarith

/-- Every Tijdeman step rounding error has absolute value at most $1/2$. -/
theorem abs_tijdemanStepError_le_half (α : ℝ) (m : ℤ) (y : ℕ → ℝ) (n : ℕ) :
    |tijdemanStepError α m y n| ≤ 1 / 2 :=
  abs_le.mpr ⟨(neg_half_lt_tijdemanStepError α m y n).le, tijdemanStepError_le_half α m y n⟩

/-- The Tijdeman shadowing limit $\xi = m + y_0 + \sum_{k=0}^{\infty} e_{k+1} \alpha^{-(k+1)}$. -/
noncomputable def tijdemanLimit (α : ℝ) (m : ℤ) (y : ℕ → ℝ) : ℝ :=
  (m : ℝ) + y 0 + ∑' k : ℕ, tijdemanStepError α m y k * (α ^ (k + 1))⁻¹

/-- Definitional equality for `Real.tijdemanLimit`. -/
theorem tijdemanLimit_def (α : ℝ) (m : ℤ) (y : ℕ → ℝ) :
    tijdemanLimit α m y =
      (m : ℝ) + y 0 + ∑' k : ℕ, tijdemanStepError α m y k * (α ^ (k + 1))⁻¹ :=
  rfl

/-! ### Geometric series and tail helpers -/

private lemma summable_half_mul_inv_pow {α : ℝ} (hα : 1 < α) :
    Summable fun k : ℕ ↦ (1 / 2 : ℝ) * (α ^ (k + 1))⁻¹ := by
  have hα0 : 0 ≤ α⁻¹ := inv_nonneg.mpr (zero_le_one.trans hα.le)
  have hα1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hgeom : Summable fun k : ℕ ↦ (1 / 2 * α⁻¹) * (α⁻¹) ^ k :=
    (summable_geometric_of_lt_one hα0 hα1).mul_left (1 / 2 * α⁻¹)
  refine hgeom.congr fun k ↦ ?_
  rw [inv_pow, pow_succ']
  ring

private lemma tsum_half_mul_inv_pow {α : ℝ} (hα : 1 < α) :
    (∑' k : ℕ, (1 / 2 : ℝ) * (α ^ (k + 1))⁻¹) = 1 / (2 * (α - 1)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hsub_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
  have hα0 : 0 ≤ α⁻¹ := inv_nonneg.mpr hα_pos.le
  have hα1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) * (α ^ (k + 1))⁻¹) =
      fun k : ℕ ↦ (1 / 2 * α⁻¹) * (α⁻¹) ^ k := by
    ext k
    rw [inv_pow, pow_succ']
    ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hα0 hα1]
  field_simp

private lemma summable_shifted_stepError_mul_inv_pow {α : ℝ} (hα : 1 < α) (m : ℤ) (y : ℕ → ℝ)
    (n : ℕ) :
    Summable fun i : ℕ ↦ tijdemanStepError α m y (i + n) * (α ^ (i + 1))⁻¹ := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  refine Summable.of_norm_bounded (summable_half_mul_inv_pow hα) fun i ↦ ?_
  have hpow_nonneg : 0 ≤ (α ^ (i + 1))⁻¹ := inv_nonneg.mpr (pow_nonneg hα_pos.le _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nonneg]
  exact mul_le_mul_of_nonneg_right (abs_tijdemanStepError_le_half α m y (i + n)) hpow_nonneg

private lemma abs_tsum_shifted_stepError_le {α : ℝ} (hα : 1 < α) (m : ℤ) (y : ℕ → ℝ) (n : ℕ) :
    |∑' i : ℕ, tijdemanStepError α m y (i + n) * (α ^ (i + 1))⁻¹| ≤ 1 / (2 * (α - 1)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hsum := summable_shifted_stepError_mul_inv_pow hα m y n
  calc
    |∑' i : ℕ, tijdemanStepError α m y (i + n) * (α ^ (i + 1))⁻¹|
      = ‖∑' i : ℕ, tijdemanStepError α m y (i + n) * (α ^ (i + 1))⁻¹‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' i : ℕ, ‖tijdemanStepError α m y (i + n) * (α ^ (i + 1))⁻¹‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) * (α ^ (i + 1))⁻¹ := by
        refine hsum.norm.tsum_le_tsum (fun i ↦ ?_) (summable_half_mul_inv_pow hα)
        have hpow_nonneg : 0 ≤ (α ^ (i + 1))⁻¹ := inv_nonneg.mpr (pow_nonneg hα_pos.le _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nonneg]
        exact mul_le_mul_of_nonneg_right (abs_tijdemanStepError_le_half α m y (i + n)) hpow_nonneg
    _ = 1 / (2 * (α - 1)) := tsum_half_mul_inv_pow hα

/-- For any real base $\alpha > 1$, the series $\sum_{k=0}^{\infty} e_{k+1} \alpha^{-(k+1)}$ is
summable. -/
theorem summable_tijdemanStepError_mul_inv_pow {α : ℝ} (hα : 1 < α) (m : ℤ) (y : ℕ → ℝ) :
    Summable fun k : ℕ ↦ tijdemanStepError α m y k * (α ^ (k + 1))⁻¹ := by
  simpa only [Nat.add_zero] using summable_shifted_stepError_mul_inv_pow hα m y 0

/-! ### Telescoping identity, tail bounds, and Tijdeman's shadowing lemma -/

/-- Finite telescoping identity
$(x_n + y_n)\alpha^{-n} = m + y_0 + \sum_{k < n} e_{k+1}\alpha^{-(k+1)}$ for any nonzero real
base $\alpha$. -/
theorem tijdemanApprox_add_mul_inv_pow {α : ℝ} (hα : α ≠ 0) (m : ℤ) (y : ℕ → ℝ) (n : ℕ) :
    ((tijdemanApprox α m y n : ℝ) + y n) * (α ^ n)⁻¹ =
      (m : ℝ) + y 0 + ∑ k ∈ Finset.range n, tijdemanStepError α m y k * (α ^ (k + 1))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (tijdemanApprox α m y (n + 1) : ℝ) + y (n + 1) =
        α * ((tijdemanApprox α m y n : ℝ) + y n) + tijdemanStepError α m y n := by
      rw [tijdemanStepError_def]
      ring
    have hpow : (α ^ (n + 1))⁻¹ = α⁻¹ * (α ^ n)⁻¹ := by
      rw [pow_succ', mul_inv]
    calc
      ((tijdemanApprox α m y (n + 1) : ℝ) + y (n + 1)) * (α ^ (n + 1))⁻¹
        = (α * ((tijdemanApprox α m y n : ℝ) + y n) + tijdemanStepError α m y n) *
            (α ^ (n + 1))⁻¹ := by rw [hstep]
      _ = α * ((tijdemanApprox α m y n : ℝ) + y n) * (α⁻¹ * (α ^ n)⁻¹) +
            tijdemanStepError α m y n * (α ^ (n + 1))⁻¹ := by rw [add_mul, hpow]
      _ = ((tijdemanApprox α m y n : ℝ) + y n) * (α ^ n)⁻¹ +
            tijdemanStepError α m y n * (α ^ (n + 1))⁻¹ := by
          have hcancel : α * ((tijdemanApprox α m y n : ℝ) + y n) * (α⁻¹ * (α ^ n)⁻¹) =
              (α * α⁻¹) * (((tijdemanApprox α m y n : ℝ) + y n) * (α ^ n)⁻¹) := by ring
          rw [hcancel, mul_inv_cancel₀ hα, one_mul]
      _ = (m : ℝ) + y 0 + ∑ k ∈ Finset.range (n + 1),
            tijdemanStepError α m y k * (α ^ (k + 1))⁻¹ := by
          rw [ih, Finset.sum_range_succ, add_assoc]

/-- For $\alpha > 1$ and any target sequence $y : \mathbb{N} \to \mathbb{R}$ in $[0, 1)$, the
scaled integer approximations $x_n (\alpha^n)^{-1}$ converge to `Real.tijdemanLimit α m y`. -/
theorem tendsto_tijdemanApprox_mul_inv_pow {α : ℝ} (hα : 1 < α) (m : ℤ) {y : ℕ → ℝ}
    (hy : ∀ n, y n ∈ Set.Ico 0 1) :
    Filter.Tendsto (fun n : ℕ ↦ (tijdemanApprox α m y n : ℝ) * (α ^ n)⁻¹)
      Filter.atTop (nhds (tijdemanLimit α m y)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hz : Filter.Tendsto (fun n : ℕ ↦ ((tijdemanApprox α m y n : ℝ) + y n) * (α ^ n)⁻¹)
      Filter.atTop (nhds (tijdemanLimit α m y)) := by
    simp_rw [tijdemanApprox_add_mul_inv_pow hα_ne m y]
    rw [tijdemanLimit_def]
    exact tendsto_const_nhds.add
      (summable_tijdemanStepError_mul_inv_pow hα m y).hasSum.tendsto_sum_nat
  have hy_lim : Filter.Tendsto (fun n : ℕ ↦ y n * (α ^ n)⁻¹) Filter.atTop (nhds 0) := by
    have hgeom : Filter.Tendsto (fun n : ℕ ↦ (α⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hα_pos.le) (inv_lt_one_of_one_lt₀ hα)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun n ↦ mul_nonneg (hy n).1 (inv_nonneg.mpr (pow_nonneg hα_pos.le n))) fun n ↦ ?_
    rw [← inv_pow]
    exact mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr hα_pos.le) n) (hy n).2.le
  have hsub := hz.sub hy_lim
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  ring

/-- For $\alpha > 1$ and any target sequence $y : \mathbb{N} \to \mathbb{R}$ in $[0, 1)$, the
scaled integer approximations $x_n \alpha^{-n}$ (with integer exponent $-n$) converge to
`Real.tijdemanLimit α m y`. -/
theorem tendsto_tijdemanApprox_mul_zpow_neg {α : ℝ} (hα : 1 < α) (m : ℤ) {y : ℕ → ℝ}
    (hy : ∀ n, y n ∈ Set.Ico 0 1) :
    Filter.Tendsto (fun n : ℕ ↦ (tijdemanApprox α m y n : ℝ) * α ^ (-(n : ℤ)))
      Filter.atTop (nhds (tijdemanLimit α m y)) := by
  refine (tendsto_tijdemanApprox_mul_inv_pow hα m hy).congr fun n ↦ ?_
  rw [zpow_neg, zpow_natCast]

/-- Uniform nearest-integer shadowing estimate
$\|\xi \alpha^n - y_n\| \le 1 / (2(\alpha - 1))$ for every $\alpha > 1$, $m \in \mathbb{Z}$,
$y : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$. -/
theorem distInt_tijdemanLimit_mul_pow_sub_le {α : ℝ} (hα : 1 < α) (m : ℤ) (y : ℕ → ℝ) (n : ℕ) :
    distInt (tijdemanLimit α m y * α ^ n - y n) ≤ 1 / (2 * (α - 1)) := by
  have hα_ne : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hpow_ne : α ^ n ≠ 0 := pow_ne_zero n hα_ne
  have hsplit := (summable_tijdemanStepError_mul_inv_pow hα m y).sum_add_tsum_nat_add n
  have hxi_eq : tijdemanLimit α m y =
      ((tijdemanApprox α m y n : ℝ) + y n) * (α ^ n)⁻¹ +
        ∑' i : ℕ, tijdemanStepError α m y (i + n) * (α ^ (i + n + 1))⁻¹ := by
    rw [tijdemanLimit_def, ← hsplit, tijdemanApprox_add_mul_inv_pow hα_ne m y n]
    ring
  have htail_mul :
      (∑' i : ℕ, tijdemanStepError α m y (i + n) * (α ^ (i + n + 1))⁻¹) * α ^ n =
        ∑' i : ℕ, tijdemanStepError α m y (i + n) * (α ^ (i + 1))⁻¹ := by
    rw [← tsum_mul_right]
    refine tsum_congr fun i ↦ ?_
    have hexp : i + n + 1 = (i + 1) + n := by omega
    rw [hexp, pow_add, mul_inv]
    calc
      tijdemanStepError α m y (i + n) * ((α ^ (i + 1))⁻¹ * (α ^ n)⁻¹) * α ^ n
        = tijdemanStepError α m y (i + n) * (α ^ (i + 1))⁻¹ * ((α ^ n)⁻¹ * α ^ n) := by ring
      _ = tijdemanStepError α m y (i + n) * (α ^ (i + 1))⁻¹ := by
          rw [inv_mul_cancel₀ hpow_ne, mul_one]
  set T : ℝ := ∑' i : ℕ, tijdemanStepError α m y (i + n) * (α ^ (i + 1))⁻¹
  have hmul : tijdemanLimit α m y * α ^ n - y n = T + (tijdemanApprox α m y n : ℝ) := by
    rw [hxi_eq, add_mul, htail_mul, mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one]
    ring
  rw [hmul, distInt_add_intCast]
  exact (distInt_le_abs T).trans (abs_tsum_shifted_stepError_le hα m y n)

/-- Initial-term proximity bound $|\xi - (m + y_0)| \le 1 / (2(\alpha - 1))$ for every
$\alpha > 1$, $m \in \mathbb{Z}$, and $y : \mathbb{N} \to \mathbb{R}$. -/
theorem abs_tijdemanLimit_sub_add_le {α : ℝ} (hα : 1 < α) (m : ℤ) (y : ℕ → ℝ) :
    |tijdemanLimit α m y - ((m : ℝ) + y 0)| ≤ 1 / (2 * (α - 1)) := by
  have hsub : tijdemanLimit α m y - ((m : ℝ) + y 0) =
      ∑' i : ℕ, tijdemanStepError α m y (i + 0) * (α ^ (i + 1))⁻¹ := by
    rw [tijdemanLimit_def, add_sub_cancel_left]
    simp only [Nat.add_zero]
  rw [hsub]
  exact abs_tsum_shifted_stepError_le hα m y 0

/-- Strict lower bound $m - 1 / (2(\alpha - 1)) < \xi$ whenever $\alpha > 1$ and $y_0 \ge 0$. -/
theorem sub_lt_tijdemanLimit {α : ℝ} (hα : 1 < α) (m : ℤ) {y : ℕ → ℝ} (hy0 : 0 ≤ y 0) :
    (m : ℝ) - 1 / (2 * (α - 1)) < tijdemanLimit α m y := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hf : Summable fun k : ℕ ↦ tijdemanStepError α m y k * (α ^ (k + 1))⁻¹ :=
    summable_tijdemanStepError_mul_inv_pow hα m y
  have hg : Summable fun k : ℕ ↦ (1 / 2 : ℝ) * (α ^ (k + 1))⁻¹ :=
    summable_half_mul_inv_pow hα
  have hsum : Summable fun k : ℕ ↦ (tijdemanStepError α m y k + 1 / 2) * (α ^ (k + 1))⁻¹ := by
    refine (hf.add hg).congr fun k ↦ ?_
    ring
  have hpos_term : ∀ k : ℕ, 0 < (tijdemanStepError α m y k + 1 / 2) * (α ^ (k + 1))⁻¹ := by
    intro k
    have he : 0 < tijdemanStepError α m y k + 1 / 2 := by
      linarith [neg_half_lt_tijdemanStepError α m y k]
    exact mul_pos he (inv_pos.mpr (pow_pos hα_pos (k + 1)))
  have h0_lt : 0 < ∑' k : ℕ, (tijdemanStepError α m y k + 1 / 2) * (α ^ (k + 1))⁻¹ :=
    lt_of_lt_of_le (hpos_term 0)
      (hsum.le_tsum 0 fun k _ ↦ (hpos_term k).le)
  have htsum_eq :
      (∑' k : ℕ, (tijdemanStepError α m y k + 1 / 2) * (α ^ (k + 1))⁻¹) =
        (∑' k : ℕ, tijdemanStepError α m y k * (α ^ (k + 1))⁻¹) + 1 / (2 * (α - 1)) := by
    have hfun : (fun k : ℕ ↦ (tijdemanStepError α m y k + 1 / 2) * (α ^ (k + 1))⁻¹) =
        fun k : ℕ ↦ tijdemanStepError α m y k * (α ^ (k + 1))⁻¹ +
          (1 / 2 : ℝ) * (α ^ (k + 1))⁻¹ := by
      ext k
      ring
    rw [hfun, hf.tsum_add hg, tsum_half_mul_inv_pow hα]
  rw [tijdemanLimit_def]
  linarith

/-- For $\alpha > 2$ and an integer $m \ge 1$, the lower-bound constant $m - 1 / (2(\alpha - 1))$
is strictly positive. -/
theorem sub_inv_two_mul_sub_one_pos {α : ℝ} (hα : 2 < α) {m : ℤ} (hm : 1 ≤ m) :
    0 < (m : ℝ) - 1 / (2 * (α - 1)) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 2 < 2 * (α - 1) := by linarith
  have hinv : 1 / (2 * (α - 1)) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by positivity) hden
  linarith

/-- For $\alpha > 2$, $m \ge 1$, and $y_0 \ge 0$, the Tijdeman shadowing limit $\xi$ is strictly
positive. -/
theorem tijdemanLimit_pos {α : ℝ} (hα : 2 < α) {m : ℤ} (hm : 1 ≤ m) {y : ℕ → ℝ}
    (hy0 : 0 ≤ y 0) : 0 < tijdemanLimit α m y :=
  (sub_inv_two_mul_sub_one_pos hα hm).trans (sub_lt_tijdemanLimit (by linarith) m hy0)

/-- Tijdeman's real-base shadowing lemma: for any real $\alpha > 2$, integer $m \ge 1$, and
sequence $y : \mathbb{N} \to \mathbb{R}$ taking values in $[0, 1)$, the scaled integer sequence
$x_n \alpha^{-n}$ converges to $\xi = \mathrm{tijdemanLimit}(\alpha, m, y)$, which satisfies
$\|\xi \alpha^n - y_n\| \le 1 / (2(\alpha - 1))$ for every $n \in \mathbb{N}$,
$|\xi - (m + y_0)| \le 1 / (2(\alpha - 1))$, and $\xi > m - 1 / (2(\alpha - 1)) > 0$. -/
theorem tijdeman_shadowing {α : ℝ} (hα : 2 < α) {m : ℤ} (hm : 1 ≤ m) {y : ℕ → ℝ}
    (hy : ∀ n, y n ∈ Set.Ico 0 1) :
    Filter.Tendsto (fun n : ℕ ↦ (tijdemanApprox α m y n : ℝ) * α ^ (-(n : ℤ)))
      Filter.atTop (nhds (tijdemanLimit α m y)) ∧
    (∀ n : ℕ, distInt (tijdemanLimit α m y * α ^ n - y n) ≤ 1 / (2 * (α - 1))) ∧
    |tijdemanLimit α m y - ((m : ℝ) + y 0)| ≤ 1 / (2 * (α - 1)) ∧
    0 < (m : ℝ) - 1 / (2 * (α - 1)) ∧
    (m : ℝ) - 1 / (2 * (α - 1)) < tijdemanLimit α m y := by
  have hα1 : 1 < α := by linarith
  exact ⟨tendsto_tijdemanApprox_mul_zpow_neg hα1 m hy,
    distInt_tijdemanLimit_mul_pow_sub_le hα1 m y,
    abs_tijdemanLimit_sub_add_le hα1 m y,
    sub_inv_two_mul_sub_one_pos hα hm,
    sub_lt_tijdemanLimit hα1 m (hy 0).1⟩

/-! ### Error-threshold sharpness and concrete non-vacuity check -/

/-- Whenever $E \ge 1/4$, any two real targets $y_1, y_2 \in \mathbb{R}$ admit a common real
number $z$ satisfying $\|z - y_1\| \le E$ and $\|z - y_2\| \le E$, showing that separating two
antipodal circle targets via nearest-integer error bounds alone requires $2 E < 1/2$. -/
theorem exists_common_distInt_le_of_quarter_le {E : ℝ} (hE : 1 / 4 ≤ E) (y₁ y₂ : ℝ) :
    ∃ z : ℝ, distInt (z - y₁) ≤ E ∧ distInt (z - y₂) ≤ E := by
  obtain ⟨k, hk⟩ := exists_int_distInt_eq (y₂ - y₁)
  have hhalf : |y₂ - y₁ - (k : ℝ)| ≤ 1 / 2 := hk ▸ distInt_le_half (y₂ - y₁)
  have h2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
  refine ⟨(y₁ + y₂ - (k : ℝ)) / 2, ?_, ?_⟩
  · have hdiff₁ : (y₁ + y₂ - (k : ℝ)) / 2 - y₁ = (y₂ - y₁ - (k : ℝ)) / 2 := by ring
    calc
      distInt ((y₁ + y₂ - (k : ℝ)) / 2 - y₁)
        ≤ |(y₁ + y₂ - (k : ℝ)) / 2 - y₁| := distInt_le_abs _
      _ = |y₂ - y₁ - (k : ℝ)| / 2 := by rw [hdiff₁, abs_div, h2]
      _ ≤ E := by linarith
  · have hdiff₂ : (y₁ + y₂ - (k : ℝ)) / 2 - y₂ + (k : ℝ) = -((y₂ - y₁ - (k : ℝ)) / 2) := by ring
    rw [← distInt_add_intCast ((y₁ + y₂ - (k : ℝ)) / 2 - y₂) k]
    calc
      distInt ((y₁ + y₂ - (k : ℝ)) / 2 - y₂ + (k : ℝ))
        ≤ |(y₁ + y₂ - (k : ℝ)) / 2 - y₂ + (k : ℝ)| := distInt_le_abs _
      _ = |y₂ - y₁ - (k : ℝ)| / 2 := by rw [hdiff₂, abs_neg, abs_div, h2]
      _ ≤ E := by linarith

/-- Non-vacuity benchmark instantiating `Real.tijdeman_shadowing` at $\alpha = 3$, $m = 1$, and
the constant target sequence $y_n = 1/3$, confirming convergence, uniform error $\le 1/4$, and
positivity $\xi > 3/4 > 0$. -/
theorem tijdeman_shadowing_three_one_third :
    Filter.Tendsto
      (fun n : ℕ ↦ (tijdemanApprox 3 1 (fun _ ↦ (1 / 3 : ℝ)) n : ℝ) * (3 : ℝ) ^ (-(n : ℤ)))
      Filter.atTop (nhds (tijdemanLimit 3 1 (fun _ ↦ (1 / 3 : ℝ)))) ∧
    (∀ n : ℕ,
      distInt (tijdemanLimit 3 1 (fun _ ↦ (1 / 3 : ℝ)) * (3 : ℝ) ^ n - 1 / 3) ≤ 1 / 4) ∧
    |tijdemanLimit 3 1 (fun _ ↦ (1 / 3 : ℝ)) - 4 / 3| ≤ 1 / 4 ∧
    (0 : ℝ) < 3 / 4 ∧
    3 / 4 < tijdemanLimit 3 1 (fun _ ↦ (1 / 3 : ℝ)) := by
  obtain ⟨h1, h2, h3, _, h5⟩ := tijdeman_shadowing (α := 3) (by norm_num) (m := 1) (le_refl 1)
    (y := fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  have hquarter : (1 / (2 * ((3 : ℝ) - 1)) : ℝ) = 1 / 4 := by norm_num
  have hfour_thirds : ((1 : ℤ) : ℝ) + 1 / 3 = 4 / 3 := by norm_num
  have hthree_quarters : ((1 : ℤ) : ℝ) - 1 / (2 * ((3 : ℝ) - 1)) = 3 / 4 := by norm_num
  refine ⟨h1, fun n ↦ ?_, ?_, by norm_num, ?_⟩
  · simpa only [hquarter] using h2 n
  · simpa only [hfour_thirds, hquarter] using h3
  · simpa only [hthree_quarters] using h5

end Real
