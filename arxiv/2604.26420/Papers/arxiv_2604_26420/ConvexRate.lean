module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang and Juan Peypouquet,
   "Accelerated Backward Forward Method for Convex Optimization", arXiv:2604.26420 (2026),
   https://arxiv.org/abs/2604.26420v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2604_26420.Estimates

import PaperLib.Optimization.FirstOrder.ProximalGradient
import PaperLib.Analysis.Variational.DirectMethod

/-!
# Accelerated Backward Forward Method: $O(1 / k^2)$ Convergence Rate in the Convex Case

Accelerated $O(1 / k^2)$ objective convergence rate and weak subsequential minimizer property for
the accelerated backward-forward (`ABF`) method when the smooth part `f : H → ℝ` is convex and
`L`-smooth, from Section 4 of Zepeng Wang and Juan Peypouquet, *Accelerated Backward Forward Method
for Convex Optimization* (`arXiv:2604.26420`).

## Main declarations

* `Papers.arxiv_2604_26420.abfTSeq`, `Papers.arxiv_2604_26420.abfLambdaSeq`,
  `Papers.arxiv_2604_26420.chambolleDossalTSeq`,
  `Papers.arxiv_2604_26420.chambolleDossalLambdaSeq`: Nesterov-type parameter sequences
  `t_{k + 1} = (m + √(m ^ 2 + 4 * t_k ^ 2)) / 2` (`m ∈ (0, 1]`), momentum weights
  `λ_{k + 1} = (t_k - 1) / t_{k + 1}`, and Chambolle–Dossal rational sequences (`α ≥ 3`).
* `Papers.arxiv_2604_26420.abfTSeq_sq_sub_mul_eq`, `Papers.arxiv_2604_26420.one_le_abfTSeq`,
  `Papers.arxiv_2604_26420.one_lt_abfTSeq_of_pos`, `Papers.arxiv_2604_26420.abfTSeq_strictMono`,
  `Papers.arxiv_2604_26420.abfTSeq_sq_sub_le`,
  `Papers.arxiv_2604_26420.one_add_half_mul_le_abfTSeq`,
  `Papers.arxiv_2604_26420.abfTSeq_le_one_add_mul`,
  `Papers.arxiv_2604_26420.tendsto_abfTSeq_atTop`:
  recurrence, monotonicity, linear growth bounds, and divergence `t_k → ∞`.
* `Papers.arxiv_2604_26420.abfConvexR`, `Papers.arxiv_2604_26420.abfConvexEnergy`,
  `Papers.arxiv_2604_26420.abfConvexR_eq_add_norm_sq`,
  `Papers.arxiv_2604_26420.abfConvexR_nonneg`,
  `Papers.arxiv_2604_26420.abfConvexEnergy_nonneg`: convex Lyapunov energy `E_k` and
  sum-of-squares remainder `R_k`.
* `Papers.arxiv_2604_26420.beck_teboulle_prox_bound`,
  `Papers.arxiv_2604_26420.abfConvexEnergy_zero_le`,
  `Papers.arxiv_2604_26420.abfConvexEnergy_succ_sub_le`,
  `Papers.arxiv_2604_26420.antitone_abfConvexEnergy`: Beck–Teboulle proximal-gradient three-point
  bound, initial energy bound `E_0 ≤ (1 / 2) * ‖y_0 - xStar‖ ^ 2`, and one-step Lyapunov
  dissipation.
* `Papers.arxiv_2604_26420.abf_convex_rate`, `Papers.arxiv_2604_26420.abf_convex_rate_explicit`,
  `Papers.arxiv_2604_26420.isMinOn_of_tendsto_subseq_toWeakSpace`,
  `Papers.arxiv_2604_26420.summable_abfTSeq_mul_abfEta`,
  `Papers.arxiv_2604_26420.summable_abfTSeq_mul_abfPsi`,
  `Papers.arxiv_2604_26420.summable_norm_abfTSeq_smul_sub_sq`: $O(1 / k^2)$ convergence rate,
  weak subsequential minimizer property, and summable residual estimates.

## Source correspondence

Read against `main.tex` (lines 283–463):

* `\label{E: t_k}` and Remark (lines 286–307): `Papers.arxiv_2604_26420.abfTSeq`,
  `Papers.arxiv_2604_26420.abfLambdaSeq`, `Papers.arxiv_2604_26420.chambolleDossalTSeq`,
  `Papers.arxiv_2604_26420.chambolleDossalLambdaSeq`,
  `Papers.arxiv_2604_26420.abfTSeq_sq_sub_mul_eq`, `Papers.arxiv_2604_26420.abfTSeq_sq_sub_le`,
  `Papers.arxiv_2604_26420.one_add_half_mul_le_abfTSeq`,
  `Papers.arxiv_2604_26420.tendsto_abfTSeq_atTop`.
* `\label{E: E_k}` and `\label{Rem: R_k_bound}` (lines 324–339):
  `Papers.arxiv_2604_26420.abfConvexR`, `Papers.arxiv_2604_26420.abfConvexEnergy`,
  `Papers.arxiv_2604_26420.abfConvexR_eq_add_norm_sq`,
  `Papers.arxiv_2604_26420.abfConvexR_nonneg`.
* `\label{Lem: prox_bound}` (lines 344–348):
  `Papers.arxiv_2604_26420.beck_teboulle_prox_bound`,
  `Papers.arxiv_2604_26420.abfConvexEnergy_zero_le`.
* `\label{Thm: rate_cvx}` and `\eqref{E: E_k_diff_bound_temp}` (lines 312–320 and 355–451):
  `Papers.arxiv_2604_26420.abfConvexEnergy_succ_sub_le`,
  `Papers.arxiv_2604_26420.antitone_abfConvexEnergy`,
  `Papers.arxiv_2604_26420.abf_convex_rate`, `Papers.arxiv_2604_26420.abf_convex_rate_explicit`,
  `Papers.arxiv_2604_26420.isMinOn_of_tendsto_subseq_toWeakSpace`.
* `\label{Rem: sequence_sum_limit}` (lines 454–463):
  `Papers.arxiv_2604_26420.summable_abfTSeq_mul_abfEta`,
  `Papers.arxiv_2604_26420.summable_abfTSeq_mul_abfPsi`,
  `Papers.arxiv_2604_26420.summable_norm_abfTSeq_smul_sub_sq`,
  `Papers.arxiv_2604_26420.tendsto_abfTSeq_mul_abfEta`,
  `Papers.arxiv_2604_26420.tendsto_abfTSeq_mul_abfPsi`,
  `Papers.arxiv_2604_26420.tendsto_norm_abfTSeq_smul_sub`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology TauCeti
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_26420

/-! ### Momentum weight sequence `(t_k)` and Chambolle–Dossal family -/

section WeightSequences

/-- Nesterov-type inertial sequence `t_0 = 1`, `t_{k + 1} = (m + √(m ^ 2 + 4 * t_k ^ 2)) / 2`
parameterized by `m : ℝ` (`m ∈ (0, 1]`). -/
def abfTSeq (m : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (m + Real.sqrt (m ^ 2 + 4 * abfTSeq m k ^ 2)) / 2

/-- Initial inertial weight `abfTSeq m 0 = 1`. -/
@[simp, grind =] theorem abfTSeq_zero (m : ℝ) : abfTSeq m 0 = 1 := rfl

/-- Successor recurrence `abfTSeq m (k + 1) = (m + √(m ^ 2 + 4 * abfTSeq m k ^ 2)) / 2`. -/
@[simp, grind =] theorem abfTSeq_succ (m : ℝ) (k : ℕ) :
    abfTSeq m (k + 1) = (m + Real.sqrt (m ^ 2 + 4 * abfTSeq m k ^ 2)) / 2 := rfl

/-- Defining formula for `abfTSeq`. -/
theorem abfTSeq_def (m : ℝ) (k : ℕ) :
    abfTSeq m k = Nat.casesOn k 1 (fun j ↦ (m + Real.sqrt (m ^ 2 + 4 * abfTSeq m j ^ 2)) / 2) := by
  cases k <;> rfl

/-- Momentum parameter sequence `λ_{k + 1} = (t_k - 1) / t_{k + 1}` for convex `ABF`. -/
def abfLambdaSeq (m : ℝ) (k : ℕ) : ℝ :=
  (abfTSeq m k - 1) / abfTSeq m (k + 1)

/-- Defining formula for `abfLambdaSeq`. -/
theorem abfLambdaSeq_def (m : ℝ) (k : ℕ) :
    abfLambdaSeq m k = (abfTSeq m k - 1) / abfTSeq m (k + 1) := rfl

/-- Initial momentum weight `abfLambdaSeq m 0 = 0`. -/
@[simp, grind =] theorem abfLambdaSeq_zero (m : ℝ) : abfLambdaSeq m 0 = 0 := by
  simp [abfLambdaSeq_def]

/-- Exact quadratic identity `t_{k + 1} * (t_{k + 1} - m) = t_k ^ 2`. -/
theorem abfTSeq_sq_sub_mul_eq (m : ℝ) (k : ℕ) :
    abfTSeq m (k + 1) * (abfTSeq m (k + 1) - m) = abfTSeq m k ^ 2 := by
  rw [abfTSeq_succ]
  set r := Real.sqrt (m ^ 2 + 4 * abfTSeq m k ^ 2)
  have hr : r ^ 2 = m ^ 2 + 4 * abfTSeq m k ^ 2 := Real.sq_sqrt (by positivity)
  linarith [show ((m + r) / 2) * ((m + r) / 2 - m) = (r ^ 2 - m ^ 2) / 4 by ring]

/-- Lower bound `1 ≤ abfTSeq m k` whenever `0 ≤ m`. -/
theorem one_le_abfTSeq {m : ℝ} (hm : 0 ≤ m) (k : ℕ) : 1 ≤ abfTSeq m k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [abfTSeq_succ]
    have hrad : (2 : ℝ) ^ 2 ≤ m ^ 2 + 4 * abfTSeq m j ^ 2 := by
      have hsq : (1 : ℝ) ^ 2 ≤ abfTSeq m j ^ 2 := pow_le_pow_left₀ zero_le_one ih 2
      nlinarith
    have hsqrt : 2 ≤ Real.sqrt (m ^ 2 + 4 * abfTSeq m j ^ 2) :=
      (Real.le_sqrt zero_le_two (by positivity)).2 hrad
    linarith

/-- Strict positivity `0 < abfTSeq m k` whenever `0 ≤ m`. -/
theorem abfTSeq_pos {m : ℝ} (hm : 0 ≤ m) (k : ℕ) : 0 < abfTSeq m k :=
  zero_lt_one.trans_le (one_le_abfTSeq hm k)

/-- Strict lower bound `1 < abfTSeq m k` for `0 < m` and `1 ≤ k`. -/
theorem one_lt_abfTSeq_of_pos {m : ℝ} (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) : 1 < abfTSeq m k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [abfTSeq_succ]
  have hrad : (2 : ℝ) ^ 2 ≤ m ^ 2 + 4 * abfTSeq m j ^ 2 := by
    have hsq : (1 : ℝ) ^ 2 ≤ abfTSeq m j ^ 2 :=
      pow_le_pow_left₀ zero_le_one (one_le_abfTSeq hm.le j) 2
    nlinarith
  have hsqrt : 2 ≤ Real.sqrt (m ^ 2 + 4 * abfTSeq m j ^ 2) :=
    (Real.le_sqrt zero_le_two (by positivity)).2 hrad
  linarith

/-- One-step strict increase `abfTSeq m k < abfTSeq m (k + 1)` when `0 < m`. -/
theorem abfTSeq_lt_succ {m : ℝ} (hm : 0 < m) (k : ℕ) : abfTSeq m k < abfTSeq m (k + 1) := by
  rw [abfTSeq_succ]
  have hk_pos : 0 < abfTSeq m k := abfTSeq_pos hm.le k
  have hrad : (2 * abfTSeq m k) ^ 2 ≤ m ^ 2 + 4 * abfTSeq m k ^ 2 := by nlinarith
  have hsqrt : 2 * abfTSeq m k ≤ Real.sqrt (m ^ 2 + 4 * abfTSeq m k ^ 2) :=
    (Real.le_sqrt (by positivity) (by positivity)).2 hrad
  linarith

/-- Strict monotonicity of `abfTSeq m` when `0 < m`. -/
theorem abfTSeq_strictMono {m : ℝ} (hm : 0 < m) : StrictMono (abfTSeq m) :=
  strictMono_nat_of_lt_succ (abfTSeq_lt_succ hm)

/-- Monotonicity of `abfTSeq m` when `0 ≤ m`. -/
theorem abfTSeq_mono {m : ℝ} (hm : 0 ≤ m) : Monotone (abfTSeq m) := by
  rcases eq_or_lt_of_le hm with rfl | hpos
  · have hconst : ∀ n, abfTSeq 0 n = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ j ih =>
        simp only [abfTSeq_succ, ih, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          one_pow, mul_one, zero_add]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        norm_num
    exact fun a b _ ↦ by simp [hconst]
  · exact (abfTSeq_strictMono hpos).monotone

/-- Quadratic slack inequality `t_{k + 1} * (t_{k + 1} - 1) ≤ t_k ^ 2` when `0 ≤ m ≤ 1`. -/
theorem abfTSeq_sq_sub_le {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (k : ℕ) :
    abfTSeq m (k + 1) * (abfTSeq m (k + 1) - 1) ≤ abfTSeq m k ^ 2 := by
  have hpos : 0 < abfTSeq m (k + 1) := abfTSeq_pos hm0 (k + 1)
  have heq := abfTSeq_sq_sub_mul_eq m k
  nlinarith

/-- Explicit linear lower growth `1 + (m / 2) * k ≤ abfTSeq m k` when `0 ≤ m`. -/
theorem one_add_half_mul_le_abfTSeq {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    1 + m / 2 * (k : ℝ) ≤ abfTSeq m k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [abfTSeq_succ, Nat.cast_add, Nat.cast_one]
    have h0 : 0 ≤ 1 + m / 2 * (j : ℝ) := by positivity
    have hsq : (1 + m / 2 * (j : ℝ)) ^ 2 ≤ abfTSeq m j ^ 2 := pow_le_pow_left₀ h0 ih 2
    have hrad : (2 + m * (j : ℝ)) ^ 2 ≤ m ^ 2 + 4 * abfTSeq m j ^ 2 := by nlinarith
    have hsqrt : 2 + m * (j : ℝ) ≤ Real.sqrt (m ^ 2 + 4 * abfTSeq m j ^ 2) :=
      (Real.le_sqrt (by positivity) (by positivity)).2 hrad
    linarith

/-- One-step increment bound `abfTSeq m (k + 1) - abfTSeq m k ≤ m` when `0 ≤ m`. -/
theorem abfTSeq_succ_sub_le {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    abfTSeq m (k + 1) - abfTSeq m k ≤ m := by
  by_contra! hgt
  have hk_pos : 0 < abfTSeq m k := abfTSeq_pos hm k
  have hk1_pos : 0 < abfTSeq m (k + 1) := abfTSeq_pos hm (k + 1)
  have heq := abfTSeq_sq_sub_mul_eq m k
  nlinarith

/-- Linear upper growth `abfTSeq m k ≤ 1 + m * k` when `0 ≤ m`. -/
theorem abfTSeq_le_one_add_mul {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    abfTSeq m k ≤ 1 + m * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_add, Nat.cast_one]
    linarith [abfTSeq_succ_sub_le hm j]

/-- Divergence `abfTSeq m k → ∞` as `k → ∞` whenever `0 < m`. -/
theorem tendsto_abfTSeq_atTop {m : ℝ} (hm : 0 < m) :
    Tendsto (abfTSeq m) atTop atTop := by
  refine tendsto_atTop_mono (one_add_half_mul_le_abfTSeq hm.le) ?_
  exact tendsto_atTop_add_const_left atTop 1
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hm))

/-- Nonnegativity `0 ≤ abfLambdaSeq m k` when `0 ≤ m`. -/
theorem abfLambdaSeq_nonneg {m : ℝ} (hm : 0 ≤ m) (k : ℕ) : 0 ≤ abfLambdaSeq m k :=
  div_nonneg (sub_nonneg.2 (one_le_abfTSeq hm k)) (abfTSeq_pos hm (k + 1)).le

/-- Strict positivity `0 < abfLambdaSeq m k` when `0 < m` and `1 ≤ k`. -/
theorem abfLambdaSeq_pos {m : ℝ} (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) : 0 < abfLambdaSeq m k :=
  div_pos (sub_pos.2 (one_lt_abfTSeq_of_pos hm hk)) (abfTSeq_pos hm.le (k + 1))

/-- Strict upper bound `abfLambdaSeq m k < 1` when `0 < m`. -/
theorem abfLambdaSeq_lt_one {m : ℝ} (hm : 0 < m) (k : ℕ) : abfLambdaSeq m k < 1 := by
  rw [abfLambdaSeq_def, div_lt_one (abfTSeq_pos hm.le (k + 1))]
  linarith [abfTSeq_lt_succ hm k]

/-- Chambolle–Dossal rational weight sequence `t_k = (k + α - 1) / (α - 1)` (`α ≥ 3`). -/
def chambolleDossalTSeq (α : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + α - 1) / (α - 1)

/-- Defining formula for `chambolleDossalTSeq`. -/
theorem chambolleDossalTSeq_def (α : ℝ) (k : ℕ) :
    chambolleDossalTSeq α k = ((k : ℝ) + α - 1) / (α - 1) := rfl

/-- Chambolle–Dossal momentum sequence `λ_{k + 1} = k / (k + α)`. -/
def chambolleDossalLambdaSeq (α : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / ((k : ℝ) + α)

/-- Defining formula for `chambolleDossalLambdaSeq`. -/
theorem chambolleDossalLambdaSeq_def (α : ℝ) (k : ℕ) :
    chambolleDossalLambdaSeq α k = (k : ℝ) / ((k : ℝ) + α) := rfl

/-- Initial Chambolle–Dossal weight `chambolleDossalTSeq α 0 = 1` when `α ≠ 1`. -/
@[simp, grind =] theorem chambolleDossalTSeq_zero {α : ℝ} (hα : α ≠ 1) :
    chambolleDossalTSeq α 0 = 1 := by
  have h1 : α - 1 ≠ 0 := sub_ne_zero.2 hα
  rw [chambolleDossalTSeq_def, Nat.cast_zero, zero_add, div_self h1]

/-- Lower bound `1 ≤ chambolleDossalTSeq α k` for `1 < α`. -/
theorem one_le_chambolleDossalTSeq {α : ℝ} (hα : 1 < α) (k : ℕ) :
    1 ≤ chambolleDossalTSeq α k := by
  rw [chambolleDossalTSeq_def, one_le_div (sub_pos.2 hα)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Quadratic slack inequality `t_{k + 1} * (t_{k + 1} - 1) ≤ t_k ^ 2` for `3 ≤ α`. -/
theorem chambolleDossalTSeq_sq_sub_le {α : ℝ} (hα : 3 ≤ α) (k : ℕ) :
    chambolleDossalTSeq α (k + 1) * (chambolleDossalTSeq α (k + 1) - 1) ≤
      chambolleDossalTSeq α k ^ 2 := by
  have h1 : α - 1 ≠ 0 := by linarith
  have hpos : 0 < (α - 1) ^ 2 := sq_pos_of_ne_zero h1
  simp only [chambolleDossalTSeq_def, Nat.cast_add, Nat.cast_one]
  rw [div_sub_one h1, div_mul_div_comm, ← sq, div_pow, div_le_div_iff_of_pos_right hpos]
  have hid : (((k : ℝ) + 1 + α - 1) * (((k : ℝ) + 1 + α - 1) - (α - 1))) -
      ((k : ℝ) + α - 1) ^ 2 = -((α - 3) * (k : ℝ) + (α * (α - 3) + 1)) := by ring
  have hnonneg : 0 ≤ (α - 3) * (k : ℝ) + (α * (α - 3) + 1) := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  linarith

/-- Compatibility `(chambolleDossalTSeq α k - 1) / chambolleDossalTSeq α (k + 1) =
chambolleDossalLambdaSeq α k` for `1 < α`. -/
theorem chambolleDossalLambdaSeq_eq {α : ℝ} (hα : 1 < α) (k : ℕ) :
    (chambolleDossalTSeq α k - 1) / chambolleDossalTSeq α (k + 1) =
      chambolleDossalLambdaSeq α k := by
  have h1 : α - 1 ≠ 0 := by linarith
  simp only [chambolleDossalTSeq_def, chambolleDossalLambdaSeq_def, Nat.cast_add, Nat.cast_one]
  have hnum : ((k : ℝ) + α - 1) / (α - 1) - 1 = (k : ℝ) / (α - 1) := by
    rw [div_sub_one h1]
    ring
  rw [hnum, div_div_div_cancel_right₀ h1]
  ring_nf

end WeightSequences

/-! ### Convex Lyapunov energy `E_k` and Beck–Teboulle proximal bound -/

section EnergyAndProxBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic remainder term `R_k` in the convex Lyapunov energy `E_k`. -/
def abfConvexR (t : ℕ → ℝ) (x y : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  t k * (t k - 1) / 2 * ‖y (k + 1) - y k‖ ^ 2 +
    (t k - 1) * ⟪y (k + 1) - y k, x k - xStar⟫_ℝ +
    1 / 2 * ‖x k - xStar‖ ^ 2

/-- Defining formula for `abfConvexR`. -/
theorem abfConvexR_def (t : ℕ → ℝ) (x y : ℕ → H) (xStar : H) (k : ℕ) :
    abfConvexR t x y xStar k =
      t k * (t k - 1) / 2 * ‖y (k + 1) - y k‖ ^ 2 +
        (t k - 1) * ⟪y (k + 1) - y k, x k - xStar⟫_ℝ +
        1 / 2 * ‖x k - xStar‖ ^ 2 :=
  rfl

/-- Sum-of-squares factorization
`abfConvexR t x y xStar k = 1 / 2 * ‖(t k - 1) • (y (k + 1) - y k) + (x k - xStar)‖ ^ 2 +`
`(t k - 1) / 2 * ‖y (k + 1) - y k‖ ^ 2`. -/
theorem abfConvexR_eq_add_norm_sq (t : ℕ → ℝ) (x y : ℕ → H) (xStar : H) (k : ℕ) :
    abfConvexR t x y xStar k =
      1 / 2 * ‖(t k - 1) • (y (k + 1) - y k) + (x k - xStar)‖ ^ 2 +
        (t k - 1) / 2 * ‖y (k + 1) - y k‖ ^ 2 := by
  rw [abfConvexR_def, norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- Nonnegativity of `abfConvexR t x y xStar k` whenever `1 ≤ t k`. -/
theorem abfConvexR_nonneg {t : ℕ → ℝ} {k : ℕ} (ht : 1 ≤ t k)
    (x y : ℕ → H) (xStar : H) :
    0 ≤ abfConvexR t x y xStar k := by
  rw [abfConvexR_eq_add_norm_sq]
  have : 0 ≤ t k - 1 := sub_nonneg.2 ht
  positivity

/-- Convex Lyapunov energy sequence `E_k` for `ABF`. -/
def abfConvexEnergy (f : H → ℝ) (gradF : H → H) (g : H → EReal)
    (s : ℝ) (γ₀ : ℝ≥0) (t lam : ℕ → ℝ) (x y z : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  s * t k ^ 2 * (compositeObj f g (x k) - compositeObj f g xStar) +
    s * (t k - 1) * abfEta g s γ₀ lam x z xStar k +
    s * (t k - 1) * abfPsi f gradF x xStar k +
    abfConvexR t x y xStar k

/-- Defining formula for `abfConvexEnergy`. -/
theorem abfConvexEnergy_def (f : H → ℝ) (gradF : H → H) (g : H → EReal)
    (s : ℝ) (γ₀ : ℝ≥0) (t lam : ℕ → ℝ) (x y z : ℕ → H) (xStar : H) (k : ℕ) :
    abfConvexEnergy f gradF g s γ₀ t lam x y z xStar k =
      s * t k ^ 2 * (compositeObj f g (x k) - compositeObj f g xStar) +
        s * (t k - 1) * abfEta g s γ₀ lam x z xStar k +
        s * (t k - 1) * abfPsi f gradF x xStar k +
        abfConvexR t x y xStar k :=
  rfl

/-- Weighted suboptimality lower bound
`s * t k ^ 2 * (compositeObj f g (x k) - compositeObj f g xStar) ≤ abfConvexEnergy ... k`. -/
theorem mul_sq_sub_le_abfConvexEnergy {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    {s : ℝ} {γ₀ : ℝ≥0} {t lam : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {k : ℕ}
    (hs : 0 ≤ s) (ht : 1 ≤ t k)
    (heta : 0 ≤ abfEta g s γ₀ lam x z xStar k)
    (hpsi : 0 ≤ abfPsi f gradF x xStar k) :
    s * t k ^ 2 * (compositeObj f g (x k) - compositeObj f g xStar) ≤
      abfConvexEnergy f gradF g s γ₀ t lam x y z xStar k := by
  rw [abfConvexEnergy_def]
  have hR := abfConvexR_nonneg ht x y xStar
  have h1 : 0 ≤ s * (t k - 1) * abfEta g s γ₀ lam x z xStar k := by
    have : 0 ≤ t k - 1 := sub_nonneg.2 ht
    positivity
  have h2 : 0 ≤ s * (t k - 1) * abfPsi f gradF x xStar k := by
    have : 0 ≤ t k - 1 := sub_nonneg.2 ht
    positivity
  linarith

/-- Nonnegativity of `abfConvexEnergy` at a global minimizer `xStar` of `erealCompositeObj f g`. -/
theorem abfConvexEnergy_nonneg [CompleteSpace H] {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    {s : ℝ} {γ₀ : ℝ≥0} {t lam : ℕ → ℝ} {x y z : ℕ → H}
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ w, HasFDerivAt f (innerSL ℝ (gradF w)) w)
    (hs : 0 < s) (hγ₀ : 0 < γ₀) (hlam : ∀ j, 0 ≤ lam j)
    (hseq : IsAbfSeq gradF g s γ₀ lam x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) (ht : 1 ≤ t k) :
    0 ≤ abfConvexEnergy f gradF g s γ₀ t lam x y z xStar k := by
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hgxk : g (x k) ≠ ⊤ := hseq.g_apply_ne_top hg hlsc hconv hγ₀ hs hlam k
  have hF : 0 ≤ s * t k ^ 2 * (compositeObj f g (x k) - compositeObj f g xStar) := by
    have hdiff := sub_nonneg.2 (compositeObj_le_compositeObj_of_isMinOn hg hmin hgxk)
    positivity
  have heta := abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hxStar k
  have hpsi := abfPsi_nonneg hf_conv x xStar k (hf_deriv (x k))
  exact hF.trans (mul_sq_sub_le_abfConvexEnergy hs.le ht heta hpsi)

/-- **Beck–Teboulle proximal-gradient three-point inequality** (`Lemma \ref{Lem: prox_bound}`,
Lemma 2.3 in Beck–Teboulle 2009): for convex `L`-smooth `f`, proper lower semicontinuous convex
`g`, `s ∈ (0, 1 / L]`, and `g x ≠ ⊤`, with `Gs = gradMapping gradF g (Real.toNNReal s) y`,
`compositeObj f g (y - s • Gs) ≤ compositeObj f g x + ⟪Gs, y - x⟫_ℝ - s / 2 * ‖Gs‖ ^ 2`. -/
theorem beck_teboulle_prox_bound [CompleteSpace H] {L s : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hsmooth : HasLipschitzGrad L f gradF) (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    {x y : H} (hx : g x ≠ ⊤) :
    let Gs := gradMapping gradF g (Real.toNNReal s) y
    compositeObj f g (y - s • Gs) ≤
      compositeObj f g x + ⟪Gs, y - x⟫_ℝ - s / 2 * ‖Gs‖ ^ 2 := by
  intro Gs
  have hγ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hcoe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.le
  have hstep : proxGradStep gradF g (Real.toNNReal s) y = y - s • Gs := by
    rw [proxGradStep_eq_sub_smul_gradMapping gradF g hγ y, hcoe]
  have hsL_mul : (Real.toNNReal s : ℝ) * L ≤ 1 := by
    rw [hcoe]
    exact (le_div_iff₀ hL).1 hsL
  have hthree := two_mul_compositeObj_proxGradStep_sub_le hg hlsc hconv hγ
    hsmooth.apply_le_add_inner_add_div_norm_sq
    (fun u v ↦ hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v)
    hsL_mul y hx
  rw [hcoe, hstep] at hthree
  have hnorm_id : ‖y - x‖ ^ 2 - ‖(y - s • Gs) - x‖ ^ 2 =
      2 * s * ⟪Gs, y - x⟫_ℝ - s ^ 2 * ‖Gs‖ ^ 2 := by
    have hsub : (y - s • Gs) - x = (y - x) - s • Gs := by abel
    rw [hsub, norm_sub_sq_real (y - x) (s • Gs), real_inner_smul_right,
      real_inner_comm (y - x) Gs, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
    ring
  rw [hnorm_id] at hthree
  have h2s : 0 < 2 * s := by positivity
  have hdiv := div_le_div_of_nonneg_right hthree h2s.le
  have hs_ne : s ≠ 0 := hs.ne'
  have hlhs : 2 * s * (compositeObj f g (y - s • Gs) - compositeObj f g x) / (2 * s) =
      compositeObj f g (y - s • Gs) - compositeObj f g x := by field_simp
  have hrhs : (2 * s * ⟪Gs, y - x⟫_ℝ - s ^ 2 * ‖Gs‖ ^ 2) / (2 * s) =
      ⟪Gs, y - x⟫_ℝ - s / 2 * ‖Gs‖ ^ 2 := by field_simp
  rw [hlhs, hrhs] at hdiv
  linarith

/-- Initial convex Lyapunov energy bound `E_0 ≤ (1 / 2) * ‖y_0 - xStar‖ ^ 2` when `t 0 = 1`,
`γ₀ = s`, `z 0 = y 0 - s • gradF (y 0)`, and `x 0 = proximalMap g γ₀ (z 0)`. -/
theorem abfConvexEnergy_zero_le [CompleteSpace H] {L s : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {t lam : ℕ → ℝ} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (ht0 : t 0 = 1) (hseq : IsAbfSeq gradF g s (Real.toNNReal s) lam x y z)
    (hz₀ : z 0 = y 0 - s • gradF (y 0)) {xStar : H} (hxStar : g xStar ≠ ⊤) :
    abfConvexEnergy f gradF g s (Real.toNNReal s) t lam x y z xStar 0 ≤
      1 / 2 * ‖y 0 - xStar‖ ^ 2 := by
  have hγ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hcoe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.le
  set Gs := gradMapping gradF g (Real.toNNReal s) (y 0)
  have hx0_eq : x 0 = y 0 - s • Gs := by
    have hprox : proximalMap g (Real.toNNReal s) (z 0) =
        proxGradStep gradF g (Real.toNNReal s) (y 0) := by
      rw [proxGradStep_def, hcoe, hz₀]
    rw [hseq.x_zero, hprox, proxGradStep_eq_sub_smul_gradMapping gradF g hγ (y 0), hcoe]
  have hbt := beck_teboulle_prox_bound (y := y 0) hL hf_conv hsmooth hg hlsc hconv hs hsL hxStar
  dsimp only at hbt
  rw [← hx0_eq] at hbt
  have hGs_eq : s • Gs = y 0 - x 0 := by
    rw [hx0_eq]
    abel
  have hGs_inner : s * ⟪Gs, y 0 - xStar⟫_ℝ = ⟪y 0 - x 0, y 0 - xStar⟫_ℝ := by
    rw [← real_inner_smul_left, hGs_eq]
  have hGs_norm : s ^ 2 * ‖Gs‖ ^ 2 = ‖y 0 - x 0‖ ^ 2 := by
    have h1 : ‖s • Gs‖ ^ 2 = ‖y 0 - x 0‖ ^ 2 := congrArg (fun v : H ↦ ‖v‖ ^ 2) hGs_eq
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow] at h1
    exact h1
  have hE0 : abfConvexEnergy f gradF g s (Real.toNNReal s) t lam x y z xStar 0 =
      s * (compositeObj f g (x 0) - compositeObj f g xStar) + 1 / 2 * ‖x 0 - xStar‖ ^ 2 := by
    simp [abfConvexEnergy_def, abfConvexR_def, ht0]
  have hmul := mul_le_mul_of_nonneg_left hbt hs.le
  have hs_ne : s ≠ 0 := hs.ne'
  have hrhs : s * (compositeObj f g xStar + ⟪Gs, y 0 - xStar⟫_ℝ - s / 2 * ‖Gs‖ ^ 2) =
      s * compositeObj f g xStar + s * ⟪Gs, y 0 - xStar⟫_ℝ - 1 / 2 * (s ^ 2 * ‖Gs‖ ^ 2) := by
    ring
  have hnorm_tri : ⟪y 0 - x 0, y 0 - xStar⟫_ℝ - 1 / 2 * ‖y 0 - x 0‖ ^ 2 +
      1 / 2 * ‖x 0 - xStar‖ ^ 2 = 1 / 2 * ‖y 0 - xStar‖ ^ 2 := by
    have hsub : x 0 - xStar = (y 0 - xStar) - (y 0 - x 0) := by abel
    rw [hsub, norm_sub_sq_real (y 0 - xStar) (y 0 - x 0),
      real_inner_comm (y 0 - xStar) (y 0 - x 0)]
    ring
  rw [hrhs, hGs_inner, hGs_norm] at hmul
  linarith

end EnergyAndProxBound

/-! ### One-step Lyapunov dissipation and $O(1 / k^2)$ convergence rate -/

section ConvexRateTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **One-step convex Lyapunov dissipation** (`\eqref{E: E_k_diff_bound_temp}`):
`E_{k + 1} - E_k ≤ -(s * t_k * η_{k + 1}) - s * t_k * ψ_k -`
`(1 / 2) * (1 - 1 / t_k) * ‖t_k • (y_{k + 1} - y_k) - t_{k + 1} • (x_{k + 1} - x_k)‖ ^ 2`. -/
theorem abfConvexEnergy_succ_sub_le [CompleteSpace H] {L s : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {γ₀ : ℝ≥0} {t lam : ℕ → ℝ} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀) (ht1 : ∀ j, 1 ≤ t j) (ht_mono : ∀ j, t j ≤ t (j + 1))
    (htsq : ∀ j, t (j + 1) * (t (j + 1) - 1) ≤ t j ^ 2)
    (hlam_eq : ∀ j, lam j = (t j - 1) / t (j + 1))
    (hseq : IsAbfSeq gradF g s γ₀ lam x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    abfConvexEnergy f gradF g s γ₀ t lam x y z xStar (k + 1) -
        abfConvexEnergy f gradF g s γ₀ t lam x y z xStar k ≤
      -(s * t k * abfEta g s γ₀ lam x z xStar (k + 1)) -
        s * t k * abfPsi f gradF x xStar k -
        1 / 2 * (1 - 1 / t k) *
          ‖t k • (y (k + 1) - y k) - t (k + 1) • (x (k + 1) - x k)‖ ^ 2 := by
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hlam : ∀ j, 0 ≤ lam j := fun j ↦ by
    rw [hlam_eq j]
    exact div_nonneg (sub_nonneg.2 (ht1 j)) (zero_lt_one.trans_le (ht1 (j + 1))).le
  have hgk : g (x k) ≠ ⊤ := hseq.g_apply_ne_top hg hlsc hconv hγ₀ hs hlam k
  have hF_nonneg : 0 ≤ compositeObj f g (x k) - compositeObj f g xStar :=
    sub_nonneg.2 (compositeObj_le_compositeObj_of_isMinOn hg hmin hgk)
  have htk_pos : 0 < t k := zero_lt_one.trans_le (ht1 k)
  have htk1_pos : 0 < t (k + 1) := zero_lt_one.trans_le (ht1 (k + 1))
  have htk_ne : t k ≠ 0 := htk_pos.ne'
  have htk1_ne : t (k + 1) ≠ 0 := htk1_pos.ne'
  have hs_ne : s ≠ 0 := hs.ne'
  have hlam_k : lam k = (t k - 1) / t (k + 1) := hlam_eq k
  have h1lam_k : 1 + lam k = (t (k + 1) + t k - 1) / t (k + 1) := by
    rw [hlam_k]
    field_simp
    ring
  have hgap_raw := compositeObj_succ_sub_le (μ := 0) le_rfl hL (strongConvexOn_zero.2 hf_conv)
    hsmooth hg hlsc hconv hs hsL (by norm_num) hγ₀ hlam hseq k
  simp only [zero_mul, sub_zero, mul_one] at hgap_raw
  have hgap_coeff_nonneg : 0 ≤ s * t (k + 1) * (t (k + 1) - 1) := by
    have : 0 ≤ t (k + 1) - 1 := sub_nonneg.2 (ht1 (k + 1))
    positivity
  have hgap :
      s * t (k + 1) * (t (k + 1) - 1) *
          (compositeObj f g (x (k + 1)) - compositeObj f g (x k)) +
        t (k + 1) * (t (k + 1) - 1) / 2 * ‖y (k + 2) - y (k + 1)‖ ^ 2 ≤
      -(t (k + 1) * (t (k + 1) - 1) / 2) * ‖x (k + 1) - x k‖ ^ 2 +
        (t k - 1) * (t (k + 1) - 1) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hgap_raw hgap_coeff_nonneg
    have hrhs :
        s * t (k + 1) * (t (k + 1) - 1) *
            (-(1 / (2 * s)) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
              1 / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
              lam k / s * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ) =
          -(t (k + 1) * (t (k + 1) - 1) / 2) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
            t (k + 1) * (t (k + 1) - 1) / 2 * ‖x (k + 1) - x k‖ ^ 2 +
            (t k - 1) * (t (k + 1) - 1) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
      rw [hlam_k]
      field_simp
    linarith
  have hval_raw :=
    compositeObj_succ_sub_add_eta_psi_le (f := f) hg hlsc hconv hs hγ₀ hlam hseq xStar k
  have hkey := inner_y_succ_sub_ge hsmooth hs hsL hseq xStar k
  have hval :
      s * t (k + 1) * (compositeObj f g (x (k + 1)) - compositeObj f g xStar) +
          s * (t (k + 1) - 1) * abfPsi f gradF x xStar (k + 1) -
          s * (t k - 1) * abfPsi f gradF x xStar k +
          s * ((t (k + 1) - 1) * abfEta g s γ₀ lam x z xStar (k + 1) -
            (t k - 1) * abfEta g s γ₀ lam x z xStar k) +
          (1 / 2 * ‖x (k + 1) - xStar‖ ^ 2 - 1 / 2 * ‖x k - xStar‖ ^ 2) ≤
        -(t (k + 1) - 1) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ +
          (t k - 1) * ⟪y (k + 1) - y k, x k - xStar⟫_ℝ +
          (t k - 1) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ -
          s * t k * abfEta g s γ₀ lam x z xStar (k + 1) -
          s * t k * abfPsi f gradF x xStar k := by
    have hmul := mul_le_mul_of_nonneg_left hval_raw (by positivity : 0 ≤ s * t (k + 1))
    have hsplit_inner :
        ⟪y (k + 1) - y k, x (k + 1) - xStar⟫_ℝ =
          ⟪y (k + 1) - y k, x k - xStar⟫_ℝ + ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
      rw [← inner_add_right, show (x k - xStar) + (x (k + 1) - x k) = x (k + 1) - xStar by abel]
    have hlhs_val :
        s * t (k + 1) *
            (compositeObj f g (x (k + 1)) - compositeObj f g xStar +
              (1 + lam k) * abfEta g s γ₀ lam x z xStar (k + 1) -
              lam k * abfEta g s γ₀ lam x z xStar k +
              abfPsi f gradF x xStar (k + 1)) =
          s * t (k + 1) * (compositeObj f g (x (k + 1)) - compositeObj f g xStar) +
            s * t k * abfEta g s γ₀ lam x z xStar (k + 1) +
            s * ((t (k + 1) - 1) * abfEta g s γ₀ lam x z xStar (k + 1) -
              (t k - 1) * abfEta g s γ₀ lam x z xStar k) +
            s * t (k + 1) * abfPsi f gradF x xStar (k + 1) := by
      rw [h1lam_k, hlam_k]
      field_simp
      ring
    have hrhs_val :
        s * t (k + 1) *
            (-(1 / s) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ +
              lam k / s * ⟪y (k + 1) - y k, x (k + 1) - xStar⟫_ℝ) =
          -(t (k + 1) - 1) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ +
            (t k - 1) * ⟪y (k + 1) - y k, x k - xStar⟫_ℝ +
            (t k - 1) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ -
            ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ := by
      rw [hlam_k, hsplit_inner]
      field_simp
      ring
    rw [hlhs_val, hrhs_val] at hmul
    linarith
  have hE_step1 :
      abfConvexEnergy f gradF g s γ₀ t lam x y z xStar (k + 1) -
          abfConvexEnergy f gradF g s γ₀ t lam x y z xStar k ≤
        s * (t (k + 1) * (t (k + 1) - 1) - t k ^ 2) *
            (compositeObj f g (x k) - compositeObj f g xStar) -
          s * t k * abfEta g s γ₀ lam x z xStar (k + 1) -
          s * t k * abfPsi f gradF x xStar k -
          t k * (t k - 1) / 2 * ‖y (k + 1) - y k‖ ^ 2 -
          t (k + 1) * (t (k + 1) - 1) / 2 * ‖x (k + 1) - x k‖ ^ 2 +
          (t k - 1) * t (k + 1) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
    simp only [abfConvexEnergy_def, abfConvexR_def]
    have hF_split :
        s * t (k + 1) ^ 2 * (compositeObj f g (x (k + 1)) - compositeObj f g xStar) -
          s * t k ^ 2 * (compositeObj f g (x k) - compositeObj f g xStar) =
        s * t (k + 1) * (t (k + 1) - 1) *
            (compositeObj f g (x (k + 1)) - compositeObj f g (x k)) +
          s * t (k + 1) * (compositeObj f g (x (k + 1)) - compositeObj f g xStar) +
          s * (t (k + 1) * (t (k + 1) - 1) - t k ^ 2) *
            (compositeObj f g (x k) - compositeObj f g xStar) := by
      ring
    linarith
  have hslack_nonpos :
      s * (t (k + 1) * (t (k + 1) - 1) - t k ^ 2) *
          (compositeObj f g (x k) - compositeObj f g xStar) ≤ 0 := by
    have h1 : t (k + 1) * (t (k + 1) - 1) - t k ^ 2 ≤ 0 := sub_nonpos.2 (htsq k)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs.le h1) hF_nonneg
  have hquad_id :
      -(t k * (t k - 1) / 2) * ‖y (k + 1) - y k‖ ^ 2 -
          t (k + 1) * (t (k + 1) - 1) / 2 * ‖x (k + 1) - x k‖ ^ 2 +
          (t k - 1) * t (k + 1) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ ≤
        -(1 / 2 * (1 - 1 / t k) *
          ‖t k • (y (k + 1) - y k) - t (k + 1) • (x (k + 1) - x k)‖ ^ 2) := by
    rw [norm_sub_sq_real (t k • (y (k + 1) - y k)) (t (k + 1) • (x (k + 1) - x k)),
      real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_of_nonneg htk_pos.le, Real.norm_of_nonneg htk1_pos.le, mul_pow, mul_pow]
    have hcoeff_y :
        -(t k * (t k - 1) / 2) = -(1 / 2 * (1 - 1 / t k) * t k ^ 2) := by
      field_simp
    have hcoeff_x :
        -(t (k + 1) * (t (k + 1) - 1) / 2) ≤ -(1 / 2 * (1 - 1 / t k) * t (k + 1) ^ 2) := by
      have hdiff :
          -(t (k + 1) * (t (k + 1) - 1) / 2) -
            (-(1 / 2 * (1 - 1 / t k) * t (k + 1) ^ 2)) =
          (t (k + 1) / (2 * t k)) * (t k - t (k + 1)) := by
        field_simp
        ring
      have hnonpos : (t (k + 1) / (2 * t k)) * (t k - t (k + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (ht_mono k))
      linarith
    have hx_term :
        -(t (k + 1) * (t (k + 1) - 1) / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
          -(1 / 2 * (1 - 1 / t k) * t (k + 1) ^ 2) * ‖x (k + 1) - x k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_x (sq_nonneg _)
    have hlin :
        -(1 / 2 * (1 - 1 / t k) * t k ^ 2) * ‖y (k + 1) - y k‖ ^ 2 -
          (1 / 2 * (1 - 1 / t k) * t (k + 1) ^ 2) * ‖x (k + 1) - x k‖ ^ 2 +
          (t k - 1) * t (k + 1) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ =
        -(1 / 2 * (1 - 1 / t k) *
          (t k ^ 2 * ‖y (k + 1) - y k‖ ^ 2 -
            2 * (t k * (t (k + 1) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ)) +
            t (k + 1) ^ 2 * ‖x (k + 1) - x k‖ ^ 2)) := by
      field_simp
      ring
    rw [hcoeff_y]
    linarith
  linarith

/-- One-step monotonicity `E_{k + 1} ≤ E_k` for convex `ABF`. -/
theorem abfConvexEnergy_succ_le [CompleteSpace H] {L s : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {γ₀ : ℝ≥0} {t lam : ℕ → ℝ} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀) (ht1 : ∀ j, 1 ≤ t j) (ht_mono : ∀ j, t j ≤ t (j + 1))
    (htsq : ∀ j, t (j + 1) * (t (j + 1) - 1) ≤ t j ^ 2)
    (hlam_eq : ∀ j, lam j = (t j - 1) / t (j + 1))
    (hseq : IsAbfSeq gradF g s γ₀ lam x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    abfConvexEnergy f gradF g s γ₀ t lam x y z xStar (k + 1) ≤
      abfConvexEnergy f gradF g s γ₀ t lam x y z xStar k := by
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hlam : ∀ j, 0 ≤ lam j := fun j ↦ by
    rw [hlam_eq j]
    exact div_nonneg (sub_nonneg.2 (ht1 j)) (zero_lt_one.trans_le (ht1 (j + 1))).le
  have hsub := abfConvexEnergy_succ_sub_le hL hf_conv hsmooth hg hlsc hconv hs hsL
    hγ₀ ht1 ht_mono htsq hlam_eq hseq hmin k
  have heta := abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hxStar (k + 1)
  have hpsi := abfPsi_nonneg hf_conv x xStar k (hsmooth.hasFDerivAt (x k))
  have htk_pos : 0 < t k := zero_lt_one.trans_le (ht1 k)
  have h1tk : 0 ≤ 1 - 1 / t k := sub_nonneg.2 (div_le_one_of_le₀ (ht1 k) htk_pos.le)
  have ht1_nn : 0 ≤ s * t k * abfEta g s γ₀ lam x z xStar (k + 1) := by positivity
  have ht2_nn : 0 ≤ s * t k * abfPsi f gradF x xStar k := by positivity
  have ht3_nn : 0 ≤ 1 / 2 * (1 - 1 / t k) *
      ‖t k • (y (k + 1) - y k) - t (k + 1) • (x (k + 1) - x k)‖ ^ 2 := by positivity
  linarith

/-- Antitonicity `Antitone (abfConvexEnergy ...)` for convex `ABF`. -/
theorem antitone_abfConvexEnergy [CompleteSpace H] {L s : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {γ₀ : ℝ≥0} {t lam : ℕ → ℝ} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀) (ht1 : ∀ j, 1 ≤ t j) (ht_mono : ∀ j, t j ≤ t (j + 1))
    (htsq : ∀ j, t (j + 1) * (t (j + 1) - 1) ≤ t j ^ 2)
    (hlam_eq : ∀ j, lam j = (t j - 1) / t (j + 1))
    (hseq : IsAbfSeq gradF g s γ₀ lam x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    Antitone (abfConvexEnergy f gradF g s γ₀ t lam x y z xStar) :=
  antitone_nat_of_succ_le (abfConvexEnergy_succ_le hL hf_conv hsmooth hg hlsc hconv hs hsL
    hγ₀ ht1 ht_mono htsq hlam_eq hseq hmin)

/-- **Accelerated convergence rate for convex `ABF`** (`Theorem \ref{Thm: rate_cvx}`, part 1):
for convex `L`-smooth `f`, proper lower semicontinuous convex `g`, `s ∈ (0, 1 / L]`, `m ∈ (0, 1]`,
`t = abfTSeq m`, `lam = abfLambdaSeq m`, `γ₀ = s`, `z 0 = y 0 - s • gradF (y 0)`, and any global
minimizer `xStar` of `erealCompositeObj f g`,
`compositeObj f g (x k) - compositeObj f g xStar ≤`
`‖y 0 - xStar‖ ^ 2 / (2 * s * (abfTSeq m k) ^ 2)`. -/
theorem abf_convex_rate [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s (Real.toNNReal s) (abfLambdaSeq m) x y z)
    (hz₀ : z 0 = y 0 - s • gradF (y 0))
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    compositeObj f g (x k) - compositeObj f g xStar ≤
      ‖y 0 - xStar‖ ^ 2 / (2 * s * abfTSeq m k ^ 2) := by
  have hγ₀ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hlam : ∀ j, 0 ≤ abfLambdaSeq m j := abfLambdaSeq_nonneg hm0.le
  have heta_k := abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hxStar k
  have hpsi_k := abfPsi_nonneg hf_conv x xStar k (hsmooth.hasFDerivAt (x k))
  have hlb := mul_sq_sub_le_abfConvexEnergy (y := y) (z := z) hs.le (one_le_abfTSeq hm0.le k)
    heta_k hpsi_k
  have hant := antitone_abfConvexEnergy (t := abfTSeq m) (lam := abfLambdaSeq m)
    hL hf_conv hsmooth hg hlsc hconv hs hsL
    hγ₀ (one_le_abfTSeq hm0.le) (fun j ↦ (abfTSeq_lt_succ hm0 j).le)
    (abfTSeq_sq_sub_le hm0.le hm1)
    (fun _ ↦ rfl) hseq hmin (Nat.zero_le k)
  have hE0 := abfConvexEnergy_zero_le (t := abfTSeq m) hL hf_conv hsmooth hg hlsc hconv hs hsL
    (abfTSeq_zero m) hseq hz₀ hxStar
  have htk_pos : 0 < abfTSeq m k := abfTSeq_pos hm0.le k
  have hden_pos : 0 < s * abfTSeq m k ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity : 0 < 2 * s * abfTSeq m k ^ 2)]
  linarith

/-- Explicit $O(1 / k^2)$ rate corollary of `abf_convex_rate`:
`compositeObj f g (x k) - compositeObj f g xStar ≤`
`‖y 0 - xStar‖ ^ 2 / (2 * s * (1 + m / 2 * k) ^ 2)`. -/
theorem abf_convex_rate_explicit [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s (Real.toNNReal s) (abfLambdaSeq m) x y z)
    (hz₀ : z 0 = y 0 - s • gradF (y 0))
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    compositeObj f g (x k) - compositeObj f g xStar ≤
      ‖y 0 - xStar‖ ^ 2 / (2 * s * (1 + m / 2 * (k : ℝ)) ^ 2) := by
  have hrate := abf_convex_rate hL hf_conv hsmooth hg hlsc hconv hs hsL hm0 hm1 hseq hz₀ hmin k
  have hgrow := one_add_half_mul_le_abfTSeq hm0.le k
  have h0 : 0 < 1 + m / 2 * (k : ℝ) := by positivity
  have hsq : (1 + m / 2 * (k : ℝ)) ^ 2 ≤ abfTSeq m k ^ 2 := pow_le_pow_left₀ h0.le hgrow 2
  exact hrate.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left hsq (by positivity)))

/-- **Weak subsequential minimizer property** (`Theorem \ref{Thm: rate_cvx}`, part 2):
every weak subsequential limit point `xBar` of `x` minimizes `erealCompositeObj f g` globally. -/
theorem isMinOn_of_tendsto_subseq_toWeakSpace [CompleteSpace H] {L s m : ℝ} {f : H → ℝ}
    {gradF : H → H} {g : H → EReal} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s (Real.toNNReal s) (abfLambdaSeq m) x y z)
    (hz₀ : z 0 = y 0 - s • gradF (y 0))
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xBar : H}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H xBar))) :
    IsMinOn (erealCompositeObj f g) univ xBar := by
  obtain ⟨xStar, hmin⟩ := hex
  have hγ₀ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hlam : ∀ j, 0 ≤ abfLambdaSeq m j := abfLambdaSeq_nonneg hm0.le
  have hf_wseq : IsWeakSeqLowerSemicontinuous (fun w : H ↦ (f w : EReal)) :=
    isWeakSeqLowerSemicontinuousOn_univ.1
      (hf_conv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
        hsmooth.continuous.continuousOn.lowerSemicontinuousOn)
  have hg_wseq : IsWeakSeqLowerSemicontinuous g :=
    hlsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph hconv
  have hF_weak : IsWeakSeqLowerSemicontinuous (erealCompositeObj f g) := by
    simpa [erealCompositeObj_def] using hf_wseq.add hg_wseq
  have hbound : ∀ k : ℕ, erealCompositeObj f g (x (φ k)) ≤
      ((compositeObj f g xStar +
        ‖y 0 - xStar‖ ^ 2 / (2 * s * abfTSeq m (φ k) ^ 2) : ℝ) : EReal) := by
    intro k
    have hgk := hseq.g_apply_ne_top hg hlsc hconv hγ₀ hs hlam (φ k)
    rw [erealCompositeObj_eq_coe_compositeObj (hg.ne_bot _) hgk, EReal.coe_le_coe_iff]
    have hrate :=
      abf_convex_rate hL hf_conv hsmooth hg hlsc hconv hs hsL hm0 hm1 hseq hz₀ hmin (φ k)
    linarith
  have hlim_rhs :
      Tendsto (fun k ↦ ((compositeObj f g xStar +
          ‖y 0 - xStar‖ ^ 2 / (2 * s * abfTSeq m (φ k) ^ 2) : ℝ) : EReal))
        atTop (𝓝 ((compositeObj f g xStar : ℝ) : EReal)) := by
    refine (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp ?_
    have ht_inf : Tendsto (fun k ↦ abfTSeq m (φ k)) atTop atTop :=
      (tendsto_abfTSeq_atTop hm0).comp hφ.tendsto_atTop
    have hden : Tendsto (fun k ↦ 2 * s * abfTSeq m (φ k) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht_inf).const_mul_atTop (by positivity)
    have hquot :
        Tendsto (fun k ↦ ‖y 0 - xStar‖ ^ 2 / (2 * s * abfTSeq m (φ k) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa only [add_zero, compositeObj_def] using tendsto_const_nhds.add hquot
  have hliminf_le :
      liminf (fun k ↦ erealCompositeObj f g (x (φ k))) atTop ≤
        ((compositeObj f g xStar : ℝ) : EReal) :=
    (liminf_le_liminf (Eventually.of_forall hbound)).trans_eq hlim_rhs.liminf_eq
  have hxBar_le : erealCompositeObj f g xBar ≤ erealCompositeObj f g xStar := by
    rw [erealCompositeObj_eq_coe_of_isMinOn hg hmin]
    exact (isWeakSeqLowerSemicontinuous_iff.1 hF_weak hlim).trans hliminf_le
  rw [isMinOn_univ_iff] at hmin ⊢
  exact fun w ↦ hxBar_le.trans (hmin w)

/-! ### Summability and vanishing of weighted residuals (`Remark \ref{Rem: sequence_sum_limit}`) -/

private lemma summable_antitone_sub_succ {E : ℕ → ℝ} (hant : Antitone E) (hnn : ∀ k, 0 ≤ E k) :
    Summable (fun k ↦ E k - E (k + 1)) := by
  refine summable_of_sum_range_le (c := E 0)
    (fun k ↦ sub_nonneg.2 (hant (Nat.le_succ k))) (fun n ↦ ?_)
  rw [Finset.sum_range_sub']
  linarith [hnn n]

private lemma summable_abfConvexEnergy_sub_succ [CompleteSpace H] {L s m : ℝ} {f : H → ℝ}
    {gradF : H → H} {g : H → EReal} {γ₀ : ℝ≥0} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s γ₀ (abfLambdaSeq m) x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    Summable (fun k ↦
      abfConvexEnergy f gradF g s γ₀ (abfTSeq m) (abfLambdaSeq m) x y z xStar k -
        abfConvexEnergy f gradF g s γ₀ (abfTSeq m) (abfLambdaSeq m) x y z xStar (k + 1)) := by
  have hlam : ∀ j, 0 ≤ abfLambdaSeq m j := abfLambdaSeq_nonneg hm0.le
  have hant : Antitone (abfConvexEnergy f gradF g s γ₀ (abfTSeq m) (abfLambdaSeq m) x y z xStar) :=
    antitone_abfConvexEnergy hL hf_conv hsmooth hg hlsc hconv hs hsL
      hγ₀ (one_le_abfTSeq hm0.le) (fun j ↦ (abfTSeq_lt_succ hm0 j).le)
      (abfTSeq_sq_sub_le hm0.le hm1) (fun _ ↦ rfl) hseq hmin
  have hE_nn : ∀ k, 0 ≤ abfConvexEnergy f gradF g s γ₀ (abfTSeq m) (abfLambdaSeq m) x y z xStar k :=
    fun k ↦ abfConvexEnergy_nonneg hg hlsc hconv hf_conv hsmooth.hasFDerivAt
      hs hγ₀ hlam hseq hmin k (one_le_abfTSeq hm0.le k)
  exact summable_antitone_sub_succ hant hE_nn

/-- Summability `Summable (fun k ↦ abfTSeq m k * abfEta ... (k + 1))`
(`Remark \ref{Rem: sequence_sum_limit}`). -/
theorem summable_abfTSeq_mul_abfEta [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {γ₀ : ℝ≥0} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s γ₀ (abfLambdaSeq m) x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    Summable (fun k ↦ abfTSeq m k * abfEta g s γ₀ (abfLambdaSeq m) x z xStar (k + 1)) := by
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hlam : ∀ j, 0 ≤ abfLambdaSeq m j := abfLambdaSeq_nonneg hm0.le
  have hsum_diff := summable_abfConvexEnergy_sub_succ hL hf_conv hsmooth hg hlsc hconv hs hsL
    hγ₀ hm0 hm1 hseq hmin
  have hle : ∀ k, s * (abfTSeq m k * abfEta g s γ₀ (abfLambdaSeq m) x z xStar (k + 1)) ≤
      abfConvexEnergy f gradF g s γ₀ (abfTSeq m) (abfLambdaSeq m) x y z xStar k -
        abfConvexEnergy f gradF g s γ₀ (abfTSeq m) (abfLambdaSeq m) x y z xStar (k + 1) := by
    intro k
    have hsub := abfConvexEnergy_succ_sub_le (t := abfTSeq m) (lam := abfLambdaSeq m)
      hL hf_conv hsmooth hg hlsc hconv
      hs hsL hγ₀ (one_le_abfTSeq hm0.le) (fun j ↦ (abfTSeq_lt_succ hm0 j).le)
      (abfTSeq_sq_sub_le hm0.le hm1) (fun _ ↦ rfl) hseq hmin k
    have hpsi := abfPsi_nonneg hf_conv x xStar k (hsmooth.hasFDerivAt (x k))
    have htk_pos : 0 < abfTSeq m k := abfTSeq_pos hm0.le k
    have h1tk : 0 ≤ 1 - 1 / abfTSeq m k :=
      sub_nonneg.2 (div_le_one_of_le₀ (one_le_abfTSeq hm0.le k) htk_pos.le)
    have ht2 : 0 ≤ s * abfTSeq m k * abfPsi f gradF x xStar k := by positivity
    have ht3 : 0 ≤ 1 / 2 * (1 - 1 / abfTSeq m k) *
        ‖abfTSeq m k • (y (k + 1) - y k) - abfTSeq m (k + 1) • (x (k + 1) - x k)‖ ^ 2 := by
      positivity
    linarith
  have hsum_s : Summable (fun k ↦ s * (abfTSeq m k *
      abfEta g s γ₀ (abfLambdaSeq m) x z xStar (k + 1))) :=
    Summable.of_nonneg_of_le (fun k ↦ by
      have heta := abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hxStar (k + 1)
      have htk := abfTSeq_pos hm0.le k
      positivity) hle hsum_diff
  simpa only [inv_mul_cancel_left₀ hs.ne'] using hsum_s.mul_left s⁻¹

/-- Summability `Summable (fun k ↦ abfTSeq m k * abfPsi ... k)`
(`Remark \ref{Rem: sequence_sum_limit}`). -/
theorem summable_abfTSeq_mul_abfPsi [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {γ₀ : ℝ≥0} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s γ₀ (abfLambdaSeq m) x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    Summable (fun k ↦ abfTSeq m k * abfPsi f gradF x xStar k) := by
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hlam : ∀ j, 0 ≤ abfLambdaSeq m j := abfLambdaSeq_nonneg hm0.le
  have hsum_diff := summable_abfConvexEnergy_sub_succ hL hf_conv hsmooth hg hlsc hconv hs hsL
    hγ₀ hm0 hm1 hseq hmin
  have hle : ∀ k, s * (abfTSeq m k * abfPsi f gradF x xStar k) ≤
      abfConvexEnergy f gradF g s γ₀ (abfTSeq m) (abfLambdaSeq m) x y z xStar k -
        abfConvexEnergy f gradF g s γ₀ (abfTSeq m) (abfLambdaSeq m) x y z xStar (k + 1) := by
    intro k
    have hsub := abfConvexEnergy_succ_sub_le (t := abfTSeq m) (lam := abfLambdaSeq m)
      hL hf_conv hsmooth hg hlsc hconv
      hs hsL hγ₀ (one_le_abfTSeq hm0.le) (fun j ↦ (abfTSeq_lt_succ hm0 j).le)
      (abfTSeq_sq_sub_le hm0.le hm1) (fun _ ↦ rfl) hseq hmin k
    have heta := abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hxStar (k + 1)
    have htk_pos : 0 < abfTSeq m k := abfTSeq_pos hm0.le k
    have h1tk : 0 ≤ 1 - 1 / abfTSeq m k :=
      sub_nonneg.2 (div_le_one_of_le₀ (one_le_abfTSeq hm0.le k) htk_pos.le)
    have ht1 : 0 ≤ s * abfTSeq m k * abfEta g s γ₀ (abfLambdaSeq m) x z xStar (k + 1) := by
      positivity
    have ht3 : 0 ≤ 1 / 2 * (1 - 1 / abfTSeq m k) *
        ‖abfTSeq m k • (y (k + 1) - y k) - abfTSeq m (k + 1) • (x (k + 1) - x k)‖ ^ 2 := by
      positivity
    linarith
  have hsum_s : Summable (fun k ↦ s * (abfTSeq m k * abfPsi f gradF x xStar k)) :=
    Summable.of_nonneg_of_le (fun k ↦ by
      have hpsi := abfPsi_nonneg hf_conv x xStar k (hsmooth.hasFDerivAt (x k))
      have htk := abfTSeq_pos hm0.le k
      positivity) hle hsum_diff
  simpa only [inv_mul_cancel_left₀ hs.ne'] using hsum_s.mul_left s⁻¹

/-- Summability `Summable (fun k ↦ ‖t_k • (y_{k + 1} - y_k) - t_{k + 1} • (x_{k + 1} - x_k)‖ ^ 2)`
(`Remark \ref{Rem: sequence_sum_limit}`). -/
theorem summable_norm_abfTSeq_smul_sub_sq [CompleteSpace H] {L s m : ℝ} {f : H → ℝ}
    {gradF : H → H} {g : H → EReal} {γ₀ : ℝ≥0} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s γ₀ (abfLambdaSeq m) x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    Summable (fun k ↦
      ‖abfTSeq m k • (y (k + 1) - y k) - abfTSeq m (k + 1) • (x (k + 1) - x k)‖ ^ 2) := by
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hlam : ∀ j, 0 ≤ abfLambdaSeq m j := abfLambdaSeq_nonneg hm0.le
  set E := abfConvexEnergy f gradF g s γ₀ (abfTSeq m) (abfLambdaSeq m) x y z xStar
  have hsum_diff : Summable (fun k ↦ E k - E (k + 1)) :=
    summable_abfConvexEnergy_sub_succ hL hf_conv hsmooth hg hlsc hconv hs hsL
      hγ₀ hm0 hm1 hseq hmin
  have hsum_shift : Summable (fun j ↦ E (j + 1) - E (j + 2)) :=
    (summable_nat_add_iff 1).2 hsum_diff
  set c : ℝ := 1 / 2 * (1 - 1 / abfTSeq m 1)
  have ht1_gt : 1 < abfTSeq m 1 := one_lt_abfTSeq_of_pos hm0 le_rfl
  have hc_pos : 0 < c := by
    dsimp only [c]
    have : 1 / abfTSeq m 1 < 1 := (div_lt_one (zero_lt_one.trans ht1_gt)).2 ht1_gt
    linarith
  have hle_shift : ∀ j,
      c * ‖abfTSeq m (j + 1) • (y (j + 2) - y (j + 1)) -
        abfTSeq m (j + 2) • (x (j + 2) - x (j + 1))‖ ^ 2 ≤ E (j + 1) - E (j + 2) := by
    intro j
    have hsub := abfConvexEnergy_succ_sub_le (t := abfTSeq m) (lam := abfLambdaSeq m)
      hL hf_conv hsmooth hg hlsc hconv
      hs hsL hγ₀ (one_le_abfTSeq hm0.le) (fun j ↦ (abfTSeq_lt_succ hm0 j).le)
      (abfTSeq_sq_sub_le hm0.le hm1) (fun _ ↦ rfl) hseq
      hmin (j + 1)
    have heta := abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hxStar (j + 2)
    have hpsi := abfPsi_nonneg hf_conv x xStar (j + 1) (hsmooth.hasFDerivAt (x (j + 1)))
    have htk1_pos : 0 < abfTSeq m (j + 1) := abfTSeq_pos hm0.le (j + 1)
    have ht1_nn : 0 ≤ s * abfTSeq m (j + 1) *
        abfEta g s γ₀ (abfLambdaSeq m) x z xStar (j + 2) := by positivity
    have ht2_nn : 0 ≤ s * abfTSeq m (j + 1) * abfPsi f gradF x xStar (j + 1) := by positivity
    have hc_le : c ≤ 1 / 2 * (1 - 1 / abfTSeq m (j + 1)) := by
      dsimp only [c]
      have hmono : abfTSeq m 1 ≤ abfTSeq m (j + 1) :=
        (abfTSeq_strictMono hm0).monotone (Nat.le_add_left 1 j)
      have hinv : 1 / abfTSeq m (j + 1) ≤ 1 / abfTSeq m 1 :=
        one_div_le_one_div_of_le (zero_lt_one.trans ht1_gt) hmono
      linarith
    have hquad_le :
        c * ‖abfTSeq m (j + 1) • (y (j + 2) - y (j + 1)) -
          abfTSeq m (j + 2) • (x (j + 2) - x (j + 1))‖ ^ 2 ≤
        1 / 2 * (1 - 1 / abfTSeq m (j + 1)) *
          ‖abfTSeq m (j + 1) • (y (j + 2) - y (j + 1)) -
            abfTSeq m (j + 2) • (x (j + 2) - x (j + 1))‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
    dsimp only [E]
    linarith
  have hsum_c : Summable (fun j ↦
      c * ‖abfTSeq m (j + 1) • (y (j + 2) - y (j + 1)) -
        abfTSeq m (j + 2) • (x (j + 2) - x (j + 1))‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_shift hsum_shift
  have hsum_tail : Summable (fun j ↦
      ‖abfTSeq m (j + 1) • (y (j + 2) - y (j + 1)) -
        abfTSeq m (j + 2) • (x (j + 2) - x (j + 1))‖ ^ 2) := by
    simpa only [inv_mul_cancel_left₀ hc_pos.ne'] using hsum_c.mul_left c⁻¹
  exact (summable_nat_add_iff 1).1 hsum_tail

/-- Limit `lim_{k → ∞} t_k * η_{k + 1} = 0` (`Remark \ref{Rem: sequence_sum_limit}`). -/
theorem tendsto_abfTSeq_mul_abfEta [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {γ₀ : ℝ≥0} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s γ₀ (abfLambdaSeq m) x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    Tendsto (fun k ↦ abfTSeq m k * abfEta g s γ₀ (abfLambdaSeq m) x z xStar (k + 1))
      atTop (𝓝 0) :=
  (summable_abfTSeq_mul_abfEta hL hf_conv hsmooth hg hlsc hconv hs hsL hγ₀ hm0 hm1 hseq
    hmin).tendsto_atTop_zero

/-- Limit `lim_{k → ∞} t_k * ψ_k = 0` (`Remark \ref{Rem: sequence_sum_limit}`). -/
theorem tendsto_abfTSeq_mul_abfPsi [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {γ₀ : ℝ≥0} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s γ₀ (abfLambdaSeq m) x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    Tendsto (fun k ↦ abfTSeq m k * abfPsi f gradF x xStar k) atTop (𝓝 0) :=
  (summable_abfTSeq_mul_abfPsi hL hf_conv hsmooth hg hlsc hconv hs hsL hγ₀ hm0 hm1 hseq
    hmin).tendsto_atTop_zero

/-- Limit `lim_{k → ∞} ‖t_k • (y_{k + 1} - y_k) - t_{k + 1} • (x_{k + 1} - x_k)‖ = 0`
(`Remark \ref{Rem: sequence_sum_limit}`). -/
theorem tendsto_norm_abfTSeq_smul_sub [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {γ₀ : ℝ≥0} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s γ₀ (abfLambdaSeq m) x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    Tendsto (fun k ↦
      ‖abfTSeq m k • (y (k + 1) - y k) - abfTSeq m (k + 1) • (x (k + 1) - x k)‖)
      atTop (𝓝 0) := by
  have hsq := (summable_norm_abfTSeq_smul_sub_sq hL hf_conv hsmooth hg hlsc hconv hs hsL
    hγ₀ hm0 hm1 hseq hmin).tendsto_atTop_zero
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end ConvexRateTheorem

end Papers.arxiv_2604_26420

end
