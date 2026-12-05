module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Mendo, "Efficient estimation of
   relative risk, odds ratio and their logarithms for rare events", arXiv:2604.04278 (v2),
   https://arxiv.org/abs/2604.04278, DOI: https://doi.org/10.1007/s44199-026-00191-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2604_04278.OuterDefs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Outer Joint Input-Count Distribution and Pair-Count Series for Relative Risk

For relative-risk (`EstimatorKind.rr`) and log-relative-risk (`EstimatorKind.lrr`) sequential
estimation under `outerMeasure k p₁ p₂`, this module formalizes under standard Lean axioms
(`arXiv:2604.04278v2`):

* the closed-form four-variable joint probability mass function `outerRRJointFourWeight` of the
  population input counts `(outerU₁, outerU₂)` and IBS trial counts `(outerV₁, outerV₂)`;
* the closed-form two-variable joint probability mass function `outerRRJointWeight` of
  `(outerU₁, outerU₂)` expressed via `Nat.multinomial` and finite sums over `(v₁, v₂)`;
* exact probability evaluations on `outerMeasure k p₁ p₂` for both the four-variable and
  two-variable joint distributions;
* the double-series and grouped single-series representations of the expected number of required
  input pairs `∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂)`.

## Main declarations

* `Papers.«arxiv-2604.04278».outerRRJointFourWeight`,
  `Papers.«arxiv-2604.04278».outerRRJointWeight`,
  `Papers.«arxiv-2604.04278».outerRRJointWeight_eq_sum_four`.
* `Papers.«arxiv-2604.04278».outerMeasure_real_joint_four_rr`,
  `Papers.«arxiv-2604.04278».outerMeasure_real_u₁_u₂_rr`,
  `Papers.«arxiv-2604.04278».outerMeasure_real_u₁_u₂_rr_of_le`.
* `Papers.«arxiv-2604.04278».integral_outerPairs_eq_tsum_rr`,
  `Papers.«arxiv-2604.04278».integral_outerPairs_eq_tsum_max_rr`.

## Source correspondence

* `\label{prop: outer RR LRR}`, `\label{eq: Pr vanoi 1 vanoi 2 RR LRR}`,
  `\label{eq: noo', restr}`, `\label{eq: noo'', restr}`,
  `\label{eq: Pr vanoi 1 vanoi 2 vanoo' vanoo'' RR LRR}` —
  `Papers.«arxiv-2604.04278».outerRRJointFourWeight`,
  `Papers.«arxiv-2604.04278».outerRRJointWeight`,
  `Papers.«arxiv-2604.04278».outerRRJointWeight_eq_sum_four`,
  `Papers.«arxiv-2604.04278».outerMeasure_real_joint_four_rr`,
  `Papers.«arxiv-2604.04278».outerMeasure_real_u₁_u₂_rr`,
  `Papers.«arxiv-2604.04278».outerMeasure_real_u₁_u₂_rr_of_le`.
* `\label{eq: E vanoi RR LRR}` —
  `Papers.«arxiv-2604.04278».integral_outerPairs_eq_tsum_rr`,
  `Papers.«arxiv-2604.04278».integral_outerPairs_eq_tsum_max_rr`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04278

open Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Four-variable and two-variable joint PMF weights -/

/-- Closed-form joint probability weight of `(U₁, U₂, V', V'') = (u₁, u₂, v₁, v₂)` for the
relative-risk and log-relative-risk outer sequential estimation procedure. -/
def outerRRJointFourWeight (r α u₁ u₂ v₁ v₂ : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  if r + α ≤ v₁ ∧ v₁ ≤ u₂ + 2 * α ∧ r - α ≤ v₂ ∧ v₂ + 2 * α ≤ u₁ then
    (Nat.multinomial Finset.univ ![u₁ - v₂ - 2 * α, u₂ + 2 * α - v₁, v₁ + v₂ - 1] : ℝ) *
      (Nat.choose (v₁ - 1) (r + α - 1) : ℝ) * (Nat.choose (v₂ - 1) (r - α - 1) : ℝ) *
      ((1 - p₁) ^ (u₁ - v₂ - 2 * α) * (1 - p₂) ^ (u₂ + 2 * α - v₁) *
        p₁ ^ (v₂ + 2 * α) * p₂ ^ (v₁ - 2 * α) / 2 ^ (u₁ + u₂))
  else 0

theorem outerRRJointFourWeight_def :
    outerRRJointFourWeight = fun r α u₁ u₂ v₁ v₂ p₁ p₂ ↦
      if r + α ≤ v₁ ∧ v₁ ≤ u₂ + 2 * α ∧ r - α ≤ v₂ ∧ v₂ + 2 * α ≤ u₁ then
        (Nat.multinomial Finset.univ ![u₁ - v₂ - 2 * α, u₂ + 2 * α - v₁, v₁ + v₂ - 1] : ℝ) *
          (Nat.choose (v₁ - 1) (r + α - 1) : ℝ) * (Nat.choose (v₂ - 1) (r - α - 1) : ℝ) *
          ((1 - p₁) ^ (u₁ - v₂ - 2 * α) * (1 - p₂) ^ (u₂ + 2 * α - v₁) *
            p₁ ^ (v₂ + 2 * α) * p₂ ^ (v₁ - 2 * α) / 2 ^ (u₁ + u₂))
      else 0 := by rfl

@[simp, grind =]
theorem outerRRJointFourWeight_apply (r α u₁ u₂ v₁ v₂ : ℕ) (p₁ p₂ : ℝ) :
    outerRRJointFourWeight r α u₁ u₂ v₁ v₂ p₁ p₂ =
      if r + α ≤ v₁ ∧ v₁ ≤ u₂ + 2 * α ∧ r - α ≤ v₂ ∧ v₂ + 2 * α ≤ u₁ then
        (Nat.multinomial Finset.univ ![u₁ - v₂ - 2 * α, u₂ + 2 * α - v₁, v₁ + v₂ - 1] : ℝ) *
          (Nat.choose (v₁ - 1) (r + α - 1) : ℝ) * (Nat.choose (v₂ - 1) (r - α - 1) : ℝ) *
          ((1 - p₁) ^ (u₁ - v₂ - 2 * α) * (1 - p₂) ^ (u₂ + 2 * α - v₁) *
            p₁ ^ (v₂ + 2 * α) * p₂ ^ (v₁ - 2 * α) / 2 ^ (u₁ + u₂))
      else 0 := by rfl

/-- For `p₁, p₂ ∈ (0, 1)`, `outerRRJointFourWeight` is nonnegative. -/
theorem outerRRJointFourWeight_nonneg (r α u₁ u₂ v₁ v₂ : ℕ) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    0 ≤ outerRRJointFourWeight r α u₁ u₂ v₁ v₂ p₁ p₂ := by
  have h1 : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁.2.le
  have h2 : 0 ≤ 1 - p₂ := sub_nonneg.mpr hp₂.2.le
  have hp₁0 : 0 ≤ p₁ := hp₁.1.le
  have hp₂0 : 0 ≤ p₂ := hp₂.1.le
  rw [outerRRJointFourWeight_apply]; split_ifs <;> positivity

/-- Closed-form joint probability weight of `(U₁, U₂) = (u₁, u₂)` for the relative-risk and
log-relative-risk outer sequential estimation procedure. -/
def outerRRJointWeight (r α u₁ u₂ : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  if r + α ≤ u₁ ∧ r - α ≤ u₂ then
    (1 - p₁) ^ u₁ * (1 - p₂) ^ u₂ / 2 ^ (u₁ + u₂) *
      ∑ v₁ ∈ Finset.Icc (r + α) (u₂ + 2 * α), ∑ v₂ ∈ Finset.Icc (r - α) (u₁ - 2 * α),
        (Nat.choose (v₁ - 1) (r + α - 1) : ℝ) * (Nat.choose (v₂ - 1) (r - α - 1) : ℝ) *
          (Nat.multinomial Finset.univ ![u₁ - v₂ - 2 * α, u₂ + 2 * α - v₁, v₁ + v₂ - 1] : ℝ) *
          (p₁ / (1 - p₁)) ^ (v₂ + 2 * α) * (p₂ / (1 - p₂)) ^ (v₁ - 2 * α)
  else 0

theorem outerRRJointWeight_def :
    outerRRJointWeight = fun r α u₁ u₂ p₁ p₂ ↦
      if r + α ≤ u₁ ∧ r - α ≤ u₂ then
        (1 - p₁) ^ u₁ * (1 - p₂) ^ u₂ / 2 ^ (u₁ + u₂) *
          ∑ v₁ ∈ Finset.Icc (r + α) (u₂ + 2 * α), ∑ v₂ ∈ Finset.Icc (r - α) (u₁ - 2 * α),
            (Nat.choose (v₁ - 1) (r + α - 1) : ℝ) * (Nat.choose (v₂ - 1) (r - α - 1) : ℝ) *
              (Nat.multinomial Finset.univ ![u₁ - v₂ - 2 * α, u₂ + 2 * α - v₁, v₁ + v₂ - 1] : ℝ) *
              (p₁ / (1 - p₁)) ^ (v₂ + 2 * α) * (p₂ / (1 - p₂)) ^ (v₁ - 2 * α)
      else 0 := by rfl

@[simp, grind =]
theorem outerRRJointWeight_apply (r α u₁ u₂ : ℕ) (p₁ p₂ : ℝ) :
    outerRRJointWeight r α u₁ u₂ p₁ p₂ =
      if r + α ≤ u₁ ∧ r - α ≤ u₂ then
        (1 - p₁) ^ u₁ * (1 - p₂) ^ u₂ / 2 ^ (u₁ + u₂) *
          ∑ v₁ ∈ Finset.Icc (r + α) (u₂ + 2 * α), ∑ v₂ ∈ Finset.Icc (r - α) (u₁ - 2 * α),
            (Nat.choose (v₁ - 1) (r + α - 1) : ℝ) * (Nat.choose (v₂ - 1) (r - α - 1) : ℝ) *
              (Nat.multinomial Finset.univ ![u₁ - v₂ - 2 * α, u₂ + 2 * α - v₁, v₁ + v₂ - 1] : ℝ) *
              (p₁ / (1 - p₁)) ^ (v₂ + 2 * α) * (p₂ / (1 - p₂)) ^ (v₁ - 2 * α)
      else 0 := by rfl

/-- For `α ≤ r` and `p₁, p₂ ∈ (0, 1)`, `outerRRJointWeight` equals the finite double sum of
`outerRRJointFourWeight` over `v₁ ∈ [r + α, u₂ + 2α]` and `v₂ ∈ [r - α, u₁ - 2α]`. -/
theorem outerRRJointWeight_eq_sum_four {r α : ℕ} (hα : α ≤ r) (u₁ u₂ : ℕ)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    outerRRJointWeight r α u₁ u₂ p₁ p₂ =
      ∑ v₁ ∈ Finset.Icc (r + α) (u₂ + 2 * α), ∑ v₂ ∈ Finset.Icc (r - α) (u₁ - 2 * α),
        outerRRJointFourWeight r α u₁ u₂ v₁ v₂ p₁ p₂ := by
  have h1p₁ : 1 - p₁ ≠ 0 := (sub_pos.mpr hp₁.2).ne'
  have h1p₂ : 1 - p₂ ≠ 0 := (sub_pos.mpr hp₂.2).ne'
  rw [outerRRJointWeight_apply]
  split_ifs with hu
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v₁ hv₁ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v₂ hv₂ ↦ ?_
    simp only [Finset.mem_Icc] at hv₁ hv₂
    have hcond : r + α ≤ v₁ ∧ v₁ ≤ u₂ + 2 * α ∧ r - α ≤ v₂ ∧ v₂ + 2 * α ≤ u₁ :=
      ⟨hv₁.1, hv₁.2, hv₂.1, by omega⟩
    rw [outerRRJointFourWeight_apply, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    have hp₁_pow : (1 - p₁) ^ u₁ * (p₁ / (1 - p₁)) ^ (v₂ + 2 * α) =
        (1 - p₁) ^ (u₁ - v₂ - 2 * α) * p₁ ^ (v₂ + 2 * α) := by
      conv_lhs => rw [show u₁ = (u₁ - v₂ - 2 * α) + (v₂ + 2 * α) by omega, pow_add]
      rw [div_pow]; field_simp [h1p₁]
    have hp₂_pow : (1 - p₂) ^ u₂ * (p₂ / (1 - p₂)) ^ (v₁ - 2 * α) =
        (1 - p₂) ^ (u₂ + 2 * α - v₁) * p₂ ^ (v₁ - 2 * α) := by
      conv_lhs => rw [show u₂ = (u₂ + 2 * α - v₁) + (v₁ - 2 * α) by omega, pow_add]
      rw [div_pow]; field_simp [h1p₂]
    trans (Nat.multinomial Finset.univ ![u₁ - v₂ - 2 * α, u₂ + 2 * α - v₁, v₁ + v₂ - 1] : ℝ) *
        (Nat.choose (v₁ - 1) (r + α - 1) : ℝ) * (Nat.choose (v₂ - 1) (r - α - 1) : ℝ) *
        (((1 - p₁) ^ u₁ * (p₁ / (1 - p₁)) ^ (v₂ + 2 * α)) *
          ((1 - p₂) ^ u₂ * (p₂ / (1 - p₂)) ^ (v₁ - 2 * α)) / 2 ^ (u₁ + u₂))
    · ring
    · rw [hp₁_pow, hp₂_pow]; ring
  · symm; refine Finset.sum_eq_zero fun v₁ _ ↦ Finset.sum_eq_zero fun v₂ _ ↦ ?_
    rw [outerRRJointFourWeight_apply, ite_eq_right_iff]
    exact fun hcond ↦ absurd ⟨by omega, by omega⟩ hu

/-- For `p₁, p₂ ∈ (0, 1)`, `outerRRJointWeight` is nonnegative. -/
theorem outerRRJointWeight_nonneg (r α u₁ u₂ : ℕ) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    0 ≤ outerRRJointWeight r α u₁ u₂ p₁ p₂ := by
  have h1 : 0 < 1 - p₁ := sub_pos.mpr hp₁.2
  have h2 : 0 < 1 - p₂ := sub_pos.mpr hp₂.2
  have hp₁0 : 0 < p₁ := hp₁.1
  have hp₂0 : 0 < p₂ := hp₂.1
  rw [outerRRJointWeight_apply]; split_ifs
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity)
  · rfl

/-! ### Weak-composition Vandermonde–multinomial identity -/

private def weakComp (n A : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic A).filter fun a ↦ ∑ j, a j = A

private theorem mem_weakComp {n A : ℕ} {a : Fin n → ℕ} :
    a ∈ weakComp n A ↔ ∑ j, a j = A := by
  simp only [weakComp, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  exact fun hsum j ↦ hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

private theorem sum_weakComp_one {M : Type*} [AddCommMonoid M] (A : ℕ) (f : (Fin 1 → ℕ) → M) :
    ∑ a ∈ weakComp 1 A, f a = f (fun _ ↦ A) := by
  have heq : weakComp 1 A = {fun _ ↦ A} := by
    ext a; simp only [mem_weakComp, Fin.sum_univ_one, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun j ↦ by fin_cases j; exact h, fun h ↦ by rw [h]⟩
  rw [heq, Finset.sum_singleton]

private theorem sum_weakComp_succ {M : Type*} [AddCommMonoid M] (n A : ℕ)
    (f : (Fin (n + 1) → ℕ) → M) :
    ∑ a ∈ weakComp (n + 1) A, f a =
      ∑ a₀ ∈ Finset.range (A + 1), ∑ b ∈ weakComp n (A - a₀), f (Fin.cons a₀ b) := by
  symm; rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ Fin.cons p.1 p.2) (fun a ↦ ⟨a 0, Fin.tail a⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a₀, b⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range, mem_weakComp] at hp ⊢
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hp.2]; omega
  · intro a ha; simp only [mem_weakComp, Fin.sum_univ_succ] at ha
    simp only [Finset.mem_sigma, Finset.mem_range, mem_weakComp, Fin.tail]
    exact ⟨by omega, by omega⟩
  · rintro ⟨a₀, b⟩ _; simp
  · intro a _; exact Fin.cons_self_tail a
  · rintro ⟨a₀, b⟩ _; rfl

private theorem sum_range_choose_add (S m : ℕ) :
    ∑ t ∈ Finset.range (S + 1), (t + m).choose m = (S + m + 1).choose (m + 1) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Finset.sum_range_succ, ih, show S + 1 + m = S + m + 1 by omega,
      add_comm ((S + m + 1).choose (m + 1)), ← Nat.choose_succ_succ]

private theorem choose_add_eq_sum_range (s t A : ℕ) :
    (s + t).choose A = ∑ a₀ ∈ Finset.range (A + 1), s.choose a₀ * t.choose (A - a₀) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem sum_s_choose_filter (A D m a₀ : ℕ) (ha₀ : a₀ ≤ A) :
    ∑ s ∈ Finset.range (A + D + 1),
        s.choose a₀ * (A + D - s).choose (A - a₀) * (A + D - s + m).choose m =
      ∑ d₀ ∈ Finset.range (D + 1),
        (a₀ + d₀).choose a₀ * ((A - a₀ + (D - d₀)).choose (A - a₀) *
          (A - a₀ + (D - d₀) + m).choose m) := by
  let g : ℕ → ℕ := fun s ↦ s.choose a₀ * (A + D - s).choose (A - a₀) * (A + D - s + m).choose m
  change ∑ s ∈ Finset.range (A + D + 1), g s = _
  rw [show A + D + 1 = a₀ + ((D + 1) + (A - a₀)) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun s hs ↦ by simp [g, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hs)],
    zero_add, Finset.sum_range_add]
  have hright : ∑ k ∈ Finset.range (A - a₀), g (a₀ + (D + 1 + k)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hlt : A + D - (a₀ + (D + 1 + k)) < A - a₀ := by have := Finset.mem_range.mp hk; omega
      simp [g, Nat.choose_eq_zero_of_lt hlt]
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun d₀ hd₀ ↦ ?_
  have hd₀_le : d₀ ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₀)
  dsimp only [g]; rw [show A + D - (a₀ + d₀) = A - a₀ + (D - d₀) by omega, mul_assoc]

private theorem sum_weakComp_prod_choose (m A D : ℕ) :
    ∑ a ∈ weakComp (m + 1) A, ∑ d ∈ weakComp (m + 1) D,
      ∏ j : Fin (m + 1), (a j + d j).choose (a j) =
      (A + D).choose A * (A + D + m).choose m := by
  induction m generalizing A D with
  | zero => rw [sum_weakComp_one, sum_weakComp_one, Fin.prod_univ_one]; simp
  | succ m ih =>
    rw [sum_weakComp_succ (m + 1) A]
    trans ∑ a₀ ∈ Finset.range (A + 1), ∑ d₀ ∈ Finset.range (D + 1),
        (a₀ + d₀).choose a₀ * ((A - a₀ + (D - d₀)).choose (A - a₀) *
          (A - a₀ + (D - d₀) + m).choose m)
    · refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
      trans ∑ b ∈ weakComp (m + 1) (A - a₀), ∑ d₀ ∈ Finset.range (D + 1),
          ∑ c ∈ weakComp (m + 1) (D - d₀),
            (a₀ + d₀).choose a₀ * ∏ j : Fin (m + 1), (b j + c j).choose (b j)
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [sum_weakComp_succ (m + 1) D]
        refine Finset.sum_congr rfl fun d₀ _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Fin.prod_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
        rw [Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum,
          ih (A - a₀) (D - d₀)]
    · trans ∑ a₀ ∈ Finset.range (A + 1), ∑ s ∈ Finset.range (A + D + 1),
          s.choose a₀ * (A + D - s).choose (A - a₀) * (A + D - s + m).choose m
      · exact Finset.sum_congr rfl fun a₀ ha₀ ↦
          (sum_s_choose_filter A D m a₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₀))).symm
      · rw [Finset.sum_comm]
        trans ∑ s ∈ Finset.range (A + D + 1), (A + D).choose A * (A + D - s + m).choose m
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [← Finset.sum_mul, ← choose_add_eq_sum_range s (A + D - s) A,
            Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
        · rw [← Finset.mul_sum]; congr 1
          have hrefl := Finset.sum_range_reflect (fun t ↦ (t + m).choose m) (A + D + 1)
          simp only [Nat.add_sub_cancel] at hrefl
          rw [hrefl, sum_range_choose_add, show A + D + m + 1 = A + D + (m + 1) by omega]

private theorem choose_mul_choose_eq_multinomial (A D m : ℕ) :
    (A + D).choose A * (A + D + m).choose m = Nat.multinomial Finset.univ ![A, D, m] := by
  have huniv : (Finset.univ : Finset (Fin 3)) = insert 2 {0, 1} := by ext i; fin_cases i <;> decide
  rw [huniv, Nat.multinomial_insert (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
      ![A, D, m], Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
    Nat.binomial_eq_choose (by decide : (0 : Fin 3) ≠ 1)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [add_comm m (A + D), mul_comm]

/-! ### Prefix-sum evaluation on `outerMeasure` -/

private def boolInd₁ (b : Bool) : ℕ := if b then 1 else 0
private def boolInd₂ (b : Bool) : ℕ := if b then 0 else 1

private theorem innerRRWeightReal_eq_ind (p₁ p₂ : ℝ) (t₁ t₂ : ℕ) (b : Bool) :
    innerRRWeightReal p₁ p₂ (t₁, t₂, b) =
      if boolInd₁ b ≤ t₁ ∧ boolInd₂ b ≤ t₂ then
        (((t₁ - boolInd₁ b) + (t₂ - boolInd₂ b)).choose (t₁ - boolInd₁ b) : ℝ) *
          ((1 - p₁) ^ (t₁ - boolInd₁ b) * (1 - p₂) ^ (t₂ - boolInd₂ b) *
            p₁ ^ boolInd₁ b * p₂ ^ boolInd₂ b / 2 ^ (t₁ + t₂))
      else 0 := by
  cases b
  · simp only [boolInd₁, boolInd₂, Bool.false_eq_true, ↓reduceIte, Nat.zero_le, true_and,
      Nat.sub_zero, pow_zero, pow_one, innerRRWeightReal_false]
    split_ifs with h
    · rw [show t₁ + (t₂ - 1) = t₁ + t₂ - 1 by omega]; ring
    · rfl
  · simp only [boolInd₁, boolInd₂, ↓reduceIte, Nat.zero_le, and_true, Nat.sub_zero, pow_one,
      pow_zero, mul_one, innerRRWeightReal_true]
    split_ifs with h
    · rw [show t₁ - 1 + t₂ = t₁ + t₂ - 1 by omega]; ring
    · rfl

private theorem sum_weakComp_shift {n u : ℕ} (e : Fin n → ℕ) (hle : ∑ j, e j ≤ u)
    {M : Type*} [AddCommMonoid M] (f : (Fin n → ℕ) → M)
    (hzero : ∀ t ∈ weakComp n u, ¬ (∀ j, e j ≤ t j) → f t = 0) :
    ∑ t ∈ weakComp n u, f t = ∑ a ∈ weakComp n (u - ∑ j, e j), f (fun j ↦ a j + e j) := by
  rw [← Finset.sum_filter_of_ne fun t ht hne ↦ by by_contra hnot; exact hne (hzero t ht hnot)]
  refine Finset.sum_nbij' (fun t j ↦ t j - e j) (fun a j ↦ a j + e j) ?_ ?_ ?_ ?_ ?_
  · intro t ht; simp only [Finset.mem_filter, mem_weakComp] at ht ⊢
    have hadd : (∑ j, (t j - e j)) + ∑ j, e j = ∑ j, t j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (ht.2 j)
    omega
  · intro a ha; simp only [mem_weakComp] at ha; simp only [Finset.mem_filter, mem_weakComp]
    exact ⟨by rw [Finset.sum_add_distrib, ha, Nat.sub_add_cancel hle], fun _ ↦ Nat.le_add_left _ _⟩
  · intro t ht; simp only [Finset.mem_filter] at ht; ext j; exact Nat.sub_add_cancel (ht.2 j)
  · intro a _; ext j; exact Nat.add_sub_cancel _ _
  · intro t ht; simp only [Finset.mem_filter] at ht; congr 1; ext j
    exact (Nat.sub_add_cancel (ht.2 j)).symm

private def prefixTupleSet {N : ℕ} (w : Fin N → ℕ × ℕ × Bool) : Set OuterSample :=
  Set.pi (Finset.range N) fun j ↦ if hj : j < N then {w ⟨j, hj⟩} else Set.univ

private theorem mem_prefixTupleSet {N : ℕ} {w : Fin N → ℕ × ℕ × Bool} {ω : OuterSample} :
    ω ∈ prefixTupleSet w ↔ ∀ j : Fin N, ω j = w j := by
  simp only [prefixTupleSet, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  exact ⟨fun h ⟨j, hj⟩ ↦ by simpa [hj] using h j hj, fun h j hj ↦ by simp [hj, h ⟨j, hj⟩]⟩

private theorem measurableSet_prefixTupleSet {N : ℕ} (w : Fin N → ℕ × ℕ × Bool) :
    MeasurableSet (prefixTupleSet w) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete

private theorem innerMeasure_eq_innerRRMeasure {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr)
    (p₁ p₂ : ℝ) : innerMeasure k p₁ p₂ = innerRRMeasure p₁ p₂ := by
  rcases hk with rfl | rfl <;> simp

private theorem outerMeasure_real_prefixTupleSet {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) {N : ℕ}
    (w : Fin N → ℕ × ℕ × Bool) :
    (outerMeasure k p₁ p₂).real (prefixTupleSet w) =
      ∏ j : Fin N, innerRRWeightReal p₁ p₂ (w j) := by
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ ↦ innerRRMeasure p₁ p₂)
    (s := Finset.range N) (t := fun j ↦ if hj : j < N then {w ⟨j, hj⟩} else Set.univ)
    (fun _ _ ↦ MeasurableSet.of_discrete)
  rw [measureReal_def, outerMeasure_def, innerMeasure_eq_innerRRMeasure hk, prefixTupleSet,
    hpi, ENNReal.toReal_prod, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by
    simp only [hj, ↓reduceDIte, ← measureReal_def, innerRRMeasure_real_singleton hp₁ hp₂]

private def prefixSumEvent {N : ℕ} (b : Fin N → Bool) (u₁ u₂ : ℕ) : Set OuterSample :=
  {ω | (∀ j : Fin N, outerYSeq ω j = b j) ∧
    (∑ j ∈ Finset.range N, (ω j).1) = u₁ ∧ (∑ j ∈ Finset.range N, (ω j).2.1) = u₂}

private theorem prefixSumEvent_eq_biUnion {N : ℕ} (b : Fin N → Bool) (u₁ u₂ : ℕ) :
    prefixSumEvent b u₁ u₂ =
      ⋃ p ∈ weakComp N u₁ ×ˢ weakComp N u₂, prefixTupleSet (fun j ↦ (p.1 j, p.2 j, b j)) := by
  ext ω
  simp only [prefixSumEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_product, mem_weakComp,
    mem_prefixTupleSet, ← Fin.sum_univ_eq_sum_range]
  refine ⟨fun ⟨hy, hu₁, hu₂⟩ ↦ ⟨(fun j ↦ (ω j).1, fun j ↦ (ω j).2.1), ⟨hu₁, hu₂⟩, fun j ↦ ?_⟩,
    fun ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, hω⟩ ↦ ⟨fun j ↦ by simp [outerYSeq_apply, hω j],
      by simp only [hω]; exact ht₁, by simp only [hω]; exact ht₂⟩⟩
  rcases hω : ω j with ⟨t₁, t₂, y⟩
  have hyj : y = b j := by simpa [outerYSeq_apply, hω] using hy j
  simp [hω, hyj]

private theorem prod_innerRRWeightReal_eq_zero {n : ℕ} (p₁ p₂ : ℝ)
    (t₁ t₂ : Fin n → ℕ) (b : Fin n → Bool)
    (hnot : ¬ ((∀ j, boolInd₁ (b j) ≤ t₁ j) ∧ (∀ j, boolInd₂ (b j) ≤ t₂ j))) :
    (∏ j : Fin n, innerRRWeightReal p₁ p₂ (t₁ j, t₂ j, b j)) = 0 := by
  rw [not_and_or] at hnot
  rcases hnot with h₁ | h₂ <;> rw [not_forall] at * <;> obtain ⟨j, hj⟩ := ‹_› <;>
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_ <;>
    rw [innerRRWeightReal_eq_ind, ite_eq_right_iff]
  · exact fun h ↦ absurd h.1 hj
  · exact fun h ↦ absurd h.2 hj

private theorem outerMeasure_real_prefixSumEvent {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) {m : ℕ}
    (b : Fin (m + 1) → Bool) (u₁ u₂ : ℕ) :
    (outerMeasure k p₁ p₂).real (prefixSumEvent b u₁ u₂) =
      if (∑ j, boolInd₁ (b j)) ≤ u₁ ∧ (∑ j, boolInd₂ (b j)) ≤ u₂ then
        (Nat.multinomial Finset.univ
            ![u₁ - ∑ j, boolInd₁ (b j), u₂ - ∑ j, boolInd₂ (b j), m] : ℝ) *
          ((1 - p₁) ^ (u₁ - ∑ j, boolInd₁ (b j)) * (1 - p₂) ^ (u₂ - ∑ j, boolInd₂ (b j)) *
            p₁ ^ (∑ j, boolInd₁ (b j)) * p₂ ^ (∑ j, boolInd₂ (b j)) / 2 ^ (u₁ + u₂))
      else 0 := by
  let S := weakComp (m + 1) u₁ ×ˢ weakComp (m + 1) u₂
  have hd : Set.PairwiseDisjoint (↑S)
      (fun p : (Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ) ↦
        prefixTupleSet (fun j ↦ (p.1 j, p.2 j, b j))) := by
    intro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ hne; rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂; rw [mem_prefixTupleSet] at h₁ h₂
    exact hne (Prod.ext (funext fun j ↦ (Prod.mk.inj ((h₁ j).symm.trans (h₂ j))).1)
      (funext fun j ↦ (Prod.mk.inj (Prod.mk.inj ((h₁ j).symm.trans (h₂ j))).2).1))
  rw [prefixSumEvent_eq_biUnion, measureReal_biUnion_finset hd
    (fun _ _ ↦ measurableSet_prefixTupleSet _)]
  simp only [S, Finset.sum_product, outerMeasure_real_prefixTupleSet hk hp₁ hp₂]
  set s₁ := ∑ j, boolInd₁ (b j)
  set s₂ := ∑ j, boolInd₂ (b j)
  split_ifs with hle
  · rw [sum_weakComp_shift (fun j ↦ boolInd₁ (b j)) hle.1 _ fun t₁ _ h₁ ↦
      Finset.sum_eq_zero fun t₂ _ ↦ prod_innerRRWeightReal_eq_zero p₁ p₂ t₁ t₂ b (fun h ↦ h₁ h.1)]
    set A := u₁ - s₁
    set D := u₂ - s₂
    have hinner_shift : ∀ a ∈ weakComp (m + 1) A,
        (∑ t₂ ∈ weakComp (m + 1) u₂,
          ∏ j : Fin (m + 1), innerRRWeightReal p₁ p₂ (a j + boolInd₁ (b j), t₂ j, b j)) =
        ∑ d ∈ weakComp (m + 1) D, ∏ j : Fin (m + 1),
          innerRRWeightReal p₁ p₂ (a j + boolInd₁ (b j), d j + boolInd₂ (b j), b j) := fun a _ ↦
      sum_weakComp_shift (fun j ↦ boolInd₂ (b j)) hle.2 _ fun t₂ _ h₂ ↦
        prod_innerRRWeightReal_eq_zero p₁ p₂ _ t₂ b (fun h ↦ h₂ h.2)
    rw [Finset.sum_congr rfl hinner_shift]
    have hconst : ∀ a ∈ weakComp (m + 1) A, ∀ d ∈ weakComp (m + 1) D,
        (∏ j : Fin (m + 1),
          innerRRWeightReal p₁ p₂ (a j + boolInd₁ (b j), d j + boolInd₂ (b j), b j)) =
          ((1 - p₁) ^ A * (1 - p₂) ^ D * p₁ ^ s₁ * p₂ ^ s₂ / 2 ^ (u₁ + u₂)) *
            ∏ j : Fin (m + 1), ((a j + d j).choose (a j) : ℝ) := by
      intro a ha d hd'; rw [mem_weakComp] at ha hd'
      have hterm : ∀ j : Fin (m + 1),
          innerRRWeightReal p₁ p₂ (a j + boolInd₁ (b j), d j + boolInd₂ (b j), b j) =
            (((a j + d j).choose (a j) : ℝ) *
              ((1 - p₁) ^ a j * ((1 - p₂) ^ d j *
                (p₁ ^ boolInd₁ (b j) * p₂ ^ boolInd₂ (b j))))) /
              (2 : ℝ) ^ (a j + boolInd₁ (b j) + (d j + boolInd₂ (b j))) := fun j ↦ by
        rw [innerRRWeightReal_eq_ind]
        simp only [Nat.le_add_left, and_self, ↓reduceIte, Nat.add_sub_cancel]; ring
      simp only [hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, ha, hd']
      have h2sum : (∑ j : Fin (m + 1), (a j + boolInd₁ (b j) + (d j + boolInd₂ (b j)))) =
          u₁ + u₂ := by
        simp only [Finset.sum_add_distrib, ha, hd']
        change A + s₁ + (D + s₂) = u₁ + u₂; omega
      rw [h2sum]; ring
    trans ∑ a ∈ weakComp (m + 1) A,
        ((1 - p₁) ^ A * (1 - p₂) ^ D * p₁ ^ s₁ * p₂ ^ s₂ / 2 ^ (u₁ + u₂)) *
          ∑ d ∈ weakComp (m + 1) D, ∏ j : Fin (m + 1), ((a j + d j).choose (a j) : ℝ)
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d hd' ↦ hconst a ha d hd'
    · rw [← Finset.mul_sum, show (∑ x ∈ weakComp (m + 1) A, ∑ y ∈ weakComp (m + 1) D,
          ∏ j : Fin (m + 1), ((x j + y j).choose (x j) : ℝ)) =
          (Nat.multinomial Finset.univ ![A, D, m] : ℝ) by
        rw [← choose_mul_choose_eq_multinomial A D m, ← sum_weakComp_prod_choose m A D]
        push_cast; rfl, mul_comm]
  · refine Finset.sum_eq_zero fun t₁ ht₁ ↦ Finset.sum_eq_zero fun t₂ ht₂ ↦ ?_
    rw [mem_weakComp] at ht₁ ht₂
    exact prod_innerRRWeightReal_eq_zero p₁ p₂ t₁ t₂ b fun ⟨h₁, h₂⟩ ↦
      hle ⟨ht₁ ▸ Finset.sum_le_sum fun j _ ↦ h₁ j, ht₂ ▸ Finset.sum_le_sum fun j _ ↦ h₂ j⟩

/-! ### Stopping-prefix combinatorics and almost-sure termination -/

private def validPrefixes (m₁ m₂ : ℕ) {v₁ v₂ : ℕ} (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂) :
    Finset (Fin (v₁ + v₂) → Bool) :=
  Finset.univ.filter fun b ↦
    ((Finset.univ.filter fun j : Fin (v₁ - 1) ↦ b ⟨j.1, by omega⟩ = true).card = m₁ - 1) ∧
    b ⟨v₁ - 1, by omega⟩ = true ∧
    ((Finset.univ.filter fun j : Fin (v₂ - 1) ↦ b ⟨v₁ + j.1, by omega⟩ = false).card = m₂ - 1) ∧
    b ⟨v₁ + (v₂ - 1), by omega⟩ = false

private theorem card_validPrefixes (m₁ m₂ : ℕ) {v₁ v₂ : ℕ} (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂) :
    (validPrefixes m₁ m₂ hv₁ hv₂).card =
      (v₁ - 1).choose (m₁ - 1) * (v₂ - 1).choose (m₂ - 1) := by
  let P₁ := (Finset.univ : Finset (Fin (v₁ - 1))).powersetCard (m₁ - 1)
  let P₂ := (Finset.univ : Finset (Fin (v₂ - 1))).powersetCard (m₂ - 1)
  let mkB : Finset (Fin (v₁ - 1)) × Finset (Fin (v₂ - 1)) → (Fin (v₁ + v₂) → Bool) := fun S i ↦
    if hi1 : i.1 < v₁ - 1 then decide (⟨i.1, hi1⟩ ∈ S.1)
    else if i.1 = v₁ - 1 then true
    else if hi2 : i.1 - v₁ < v₂ - 1 then !decide (⟨i.1 - v₁, hi2⟩ ∈ S.2) else false
  let unmkB : (Fin (v₁ + v₂) → Bool) → Finset (Fin (v₁ - 1)) × Finset (Fin (v₂ - 1)) := fun b ↦
    (Finset.univ.filter fun j : Fin (v₁ - 1) ↦ b ⟨j.1, by omega⟩ = true,
     Finset.univ.filter fun j : Fin (v₂ - 1) ↦ b ⟨v₁ + j.1, by omega⟩ = false)
  suffices hbij : (validPrefixes m₁ m₂ hv₁ hv₂).card = (P₁ ×ˢ P₂).card by
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]; simp
  refine Finset.card_nbij' unmkB mkB ?_ ?_ ?_ ?_
  · intro b hb; rw [Finset.mem_coe, validPrefixes, Finset.mem_filter] at hb
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb.2.1⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb.2.2.2.1⟩⟩)
  · rintro ⟨S₁, S₂⟩ hS
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hS) with ⟨hS₁, hS₂⟩
    rcases Finset.mem_powersetCard.mp hS₁ with ⟨_, hcard₁⟩
    rcases Finset.mem_powersetCard.mp hS₂ with ⟨_, hcard₂⟩
    rw [Finset.mem_coe, validPrefixes, Finset.mem_filter]
    have hfil₁ : (Finset.univ.filter fun j : Fin (v₁ - 1) ↦
        mkB (S₁, S₂) ⟨j.1, by omega⟩ = true) = S₁ := by ext j; dsimp only [mkB]; simp
    have hfil₂ : (Finset.univ.filter fun j : Fin (v₂ - 1) ↦
        mkB (S₁, S₂) ⟨v₁ + j.1, by omega⟩ = false) = S₂ := by
      ext j; dsimp only [mkB]
      simp [show ¬ (v₁ + j.1 < v₁ - 1) by omega, show v₁ + j.1 ≠ v₁ - 1 by omega]
    refine ⟨Finset.mem_univ _, by rw [hfil₁, hcard₁], by dsimp only [mkB]; simp,
      by rw [hfil₂, hcard₂], ?_⟩
    dsimp only [mkB]
    simp [show ¬ (v₁ + (v₂ - 1) < v₁ - 1) by omega, show v₁ + (v₂ - 1) ≠ v₁ - 1 by omega]
  · intro b hb; rw [Finset.mem_coe, validPrefixes, Finset.mem_filter] at hb
    funext ⟨i, hi⟩; dsimp only [mkB, unmkB]
    by_cases hi1 : i < v₁ - 1
    · simp [hi1]
    · by_cases hi2 : i = v₁ - 1
      · subst hi2; simpa using hb.2.2.1.symm
      · by_cases hi3 : i - v₁ < v₂ - 1
        · have hvadd : v₁ + (i - v₁) = i := by omega
          simp only [hi1, hi2, hi3, ↓reduceDIte, ↓reduceIte, Finset.mem_filter,
            Finset.mem_univ, true_and]
          conv_lhs => simp only [hvadd]
          cases b ⟨i, hi⟩ <;> simp
        · have hilast : i = v₁ + (v₂ - 1) := by omega
          subst hilast; simpa [hi1, hi2, hi3] using hb.2.2.2.2.symm
  · rintro ⟨S₁, S₂⟩ _; dsimp only [mkB, unmkB]; simp only [Prod.mk.injEq]
    refine ⟨by ext j; simp, ?_⟩
    ext j; simp [show ¬ (v₁ + j.1 < v₁ - 1) by omega, show v₁ + j.1 ≠ v₁ - 1 by omega]

private theorem sum_boolInd_of_mem_validPrefixes {r α v₁ v₂ : ℕ} (hr1 : 1 ≤ r + α)
    (hr2 : 1 ≤ r - α) (hα : α ≤ r) {hv₁ : 1 ≤ v₁} {hv₂ : 1 ≤ v₂}
    {b : Fin (v₁ + v₂) → Bool} (hb : b ∈ validPrefixes (r + α) (r - α) hv₁ hv₂) :
    r + α ≤ v₁ ∧ r - α ≤ v₂ ∧
      (∑ j, boolInd₁ (b j)) = v₂ + 2 * α ∧ (∑ j, boolInd₂ (b j)) = v₁ - 2 * α := by
  rw [validPrefixes, Finset.mem_filter] at hb
  rcases hb.2 with ⟨hc₁, hl₁, hc₂, hl₂⟩
  have hm₁_le : r + α ≤ v₁ := by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (v₁ - 1)))
      (fun j ↦ b ⟨j.1, by omega⟩ = true)
    rw [hc₁, Finset.card_univ, Fintype.card_fin] at hle; omega
  have hm₂_le : r - α ≤ v₂ := by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (v₂ - 1)))
      (fun j ↦ b ⟨v₁ + j.1, by omega⟩ = false)
    rw [hc₂, Finset.card_univ, Fintype.card_fin] at hle; omega
  let f₁ : ℕ → ℕ := fun j ↦ if hj : j < v₁ + v₂ then boolInd₁ (b ⟨j, hj⟩) else 0
  let f₂ : ℕ → ℕ := fun j ↦ if hj : j < v₁ + v₂ then boolInd₂ (b ⟨j, hj⟩) else 0
  have hsplit₁ : (∑ j : Fin (v₁ + v₂), boolInd₁ (b j)) =
      (∑ j ∈ Finset.range v₁, f₁ j) + (∑ j ∈ Finset.range v₂, f₁ (v₁ + j)) := by
    rw [← Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [f₁, hj]
  have hpart₁ : (∑ j ∈ Finset.range v₁, f₁ j) = r + α := by
    conv_lhs => rw [show v₁ = (v₁ - 1) + 1 by omega, Finset.sum_range_succ]
    have hlast : f₁ (v₁ - 1) = 1 := by simp [f₁, show v₁ - 1 < v₁ + v₂ by omega, hl₁, boolInd₁]
    have hinit : (∑ j ∈ Finset.range (v₁ - 1), f₁ j) = r + α - 1 := by
      rw [← Fin.sum_univ_eq_sum_range, ← hc₁, Finset.card_filter]
      exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by
        simp only [f₁, show j < v₁ + v₂ by omega, ↓reduceDIte, boolInd₁]
    rw [hinit, hlast]; omega
  have hpart₂ : (∑ j ∈ Finset.range v₂, f₁ (v₁ + j)) = v₂ - (r - α) := by
    have hfalse : (∑ j ∈ Finset.range v₂, f₂ (v₁ + j)) = r - α := by
      conv_lhs => rw [show v₂ = (v₂ - 1) + 1 by omega, Finset.sum_range_succ]
      have hlast : f₂ (v₁ + (v₂ - 1)) = 1 := by
        simp [f₂, show v₁ + (v₂ - 1) < v₁ + v₂ by omega, hl₂, boolInd₂]
      have hinit : (∑ j ∈ Finset.range (v₂ - 1), f₂ (v₁ + j)) = r - α - 1 := by
        rw [← Fin.sum_univ_eq_sum_range, ← hc₂, Finset.card_filter]
        refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
        have hj' : v₁ + j < v₁ + v₂ := by omega
        simp only [f₂, hj', ↓reduceDIte, boolInd₂]; cases b ⟨v₁ + j, hj'⟩ <;> simp
      rw [hinit, hlast]; omega
    have htot : (∑ j ∈ Finset.range v₂, f₁ (v₁ + j)) +
        (∑ j ∈ Finset.range v₂, f₂ (v₁ + j)) = v₂ := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j hj ↦ ?_,
        Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have hj' : v₁ + j < v₁ + v₂ := by have := Finset.mem_range.mp hj; omega
      simp only [f₁, f₂, hj', ↓reduceDIte, boolInd₁, boolInd₂]; cases b ⟨v₁ + j, hj'⟩ <;> rfl
    omega
  have hs₁ : (∑ j : Fin (v₁ + v₂), boolInd₁ (b j)) = v₂ + 2 * α := by
    rw [hsplit₁, hpart₁, hpart₂]; omega
  have htot_all : (∑ j : Fin (v₁ + v₂), boolInd₁ (b j)) +
      (∑ j : Fin (v₁ + v₂), boolInd₂ (b j)) = v₁ + v₂ := by
    rw [← Finset.sum_add_distrib]; simp [show ∀ j, boolInd₁ (b j) + boolInd₂ (b j) = 1 from
      fun j ↦ by cases b j <;> rfl]
  exact ⟨hm₁_le, hm₂_le, hs₁, by omega⟩

private theorem ibsMatchCount_eq_fin_card (target : Bool) (y : ℕ → Bool) (n : ℕ) :
    ibsMatchCount target y n =
      (Finset.univ.filter fun j : Fin n ↦ y j.1 = target).card := by
  rw [ibsMatchCount_def]; symm
  refine Finset.card_bij (fun (j : Fin n) _ ↦ j.1)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ?_
  rcases Finset.mem_filter.mp hk with ⟨hkr, hky⟩
  exact ⟨⟨k, Finset.mem_range.mp hkr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hky⟩, rfl⟩

private theorem outerHalts_and_trials_iff_mem_validPrefixes {r α v₁ v₂ : ℕ}
    (hr1 : 1 ≤ r + α) (hr2 : 1 ≤ r - α) (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂) (ω : OuterSample) :
    (outerHalts r α ω ∧ outerV₁ r α ω = v₁ ∧ outerV₂ r α ω = v₂) ↔
      (fun j : Fin (v₁ + v₂) ↦ outerYSeq ω j) ∈ validPrefixes (r + α) (r - α) hv₁ hv₂ := by
  rw [outerHalts_def, outerStage1Halts_def, outerStage2Halts_def, outerV₂_def, outerV₁_def,
    validPrefixes, Finset.mem_filter]
  have h1 := ibsStageHalts_and_trials_eq_iff (target := true) (m := r + α) (v := v₁) hr1
    (outerYSeq ω)
  have h2 := ibsStageHalts_and_trials_eq_iff (target := false) (m := r - α) (v := v₂) hr2
    (fun j ↦ outerYSeq ω (v₁ + j))
  constructor
  · rintro ⟨⟨hs₁, hs₂⟩, hv₁_eq, hv₂_eq⟩
    obtain ⟨_, hm₁, hl₁⟩ := h1.mp ⟨hs₁, hv₁_eq⟩
    simp only [hv₁_eq] at hs₂ hv₂_eq
    obtain ⟨_, hm₂, hl₂⟩ := h2.mp ⟨hs₂, hv₂_eq⟩
    rw [ibsMatchCount_eq_fin_card] at hm₁ hm₂
    exact ⟨Finset.mem_univ _, hm₁, hl₁, hm₂, hl₂⟩
  · rintro ⟨_, hm₁, hl₁, hm₂, hl₂⟩
    rw [← ibsMatchCount_eq_fin_card] at hm₁
    rw [← ibsMatchCount_eq_fin_card (y := fun j ↦ outerYSeq ω (v₁ + j))] at hm₂
    obtain ⟨hs₁, hv₁_eq⟩ := h1.mpr ⟨hv₁, hm₁, hl₁⟩
    obtain ⟨hs₂, hv₂_eq⟩ := h2.mpr ⟨hv₂, hm₂, hl₂⟩
    simp only [hv₁_eq, hs₁, hs₂, hv₂_eq, and_self]

private def prefixBoolSet {N : ℕ} (b : Fin N → Bool) : Set OuterSample :=
  Set.pi (Finset.range N) fun j ↦
    if hj : j < N then if b ⟨j, hj⟩ then innerRREventOne else innerRREventZero else Set.univ

private theorem mem_prefixBoolSet {N : ℕ} {b : Fin N → Bool} {ω : OuterSample} :
    ω ∈ prefixBoolSet b ↔ ∀ j : Fin N, outerYSeq ω j = b j := by
  simp only [prefixBoolSet, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  refine ⟨fun h ⟨j, hj⟩ ↦ ?_, fun h j hj ↦ ?_⟩
  · have hj' := h j hj
    cases hb : b ⟨j, hj⟩ <;>
      simpa [hj, hb, mem_innerRREventZero, mem_innerRREventOne, outerYSeq_apply] using hj'
  · have hj' := h ⟨j, hj⟩
    cases hb : b ⟨j, hj⟩ <;>
      simpa [hj, hb, mem_innerRREventZero, mem_innerRREventOne, outerYSeq_apply] using hj'

private theorem measurableSet_prefixBoolSet {N : ℕ} (b : Fin N → Bool) :
    MeasurableSet (prefixBoolSet b) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete

private theorem outerMeasure_real_prefixBoolSet (k : EstimatorKind) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) {N : ℕ} (b : Fin N → Bool) :
    (outerMeasure k p₁ p₂).real (prefixBoolSet b) =
      (transProb k p₁ p₂) ^ (∑ j, boolInd₁ (b j)) *
        (1 - transProb k p₁ p₂) ^ (∑ j, boolInd₂ (b j)) := by
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ ↦ innerMeasure k p₁ p₂)
    (s := Finset.range N)
    (t := fun j ↦ if hj : j < N then
      if b ⟨j, hj⟩ then innerRREventOne else innerRREventZero else Set.univ)
    (fun _ _ ↦ MeasurableSet.of_discrete)
  rw [measureReal_def, outerMeasure_def, prefixBoolSet, hpi, ENNReal.toReal_prod,
    ← Fin.prod_univ_eq_prod_range]
  trans ∏ j : Fin N,
      ((transProb k p₁ p₂) ^ boolInd₁ (b j) * (1 - transProb k p₁ p₂) ^ boolInd₂ (b j))
  · refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
    simp only [hj, ↓reduceDIte, ← measureReal_def]
    cases b ⟨j, hj⟩ <;>
      simp [boolInd₁, boolInd₂, innerMeasure_real_eventOne k hp₁ hp₂,
        innerMeasure_real_eventZero k hp₁ hp₂]
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]

private theorem multichoose_succ_natCast (m k : ℕ) :
    (Ring.multichoose ((m + 1 : ℕ) : ℝ) k : ℝ) = (Nat.choose (m + k) m : ℝ) := by
  rw [Ring.multichoose_eq, show ((m + 1 : ℕ) : ℝ) + (k : ℝ) - 1 = ((m + k : ℕ) : ℝ) by
    push_cast; ring, Ring.choose_natCast, Nat.choose_symm_add]

private theorem hasSum_choose_add_mul_pow (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (Nat.choose (m + k) m : ℝ) * x ^ k) (1 / (1 - x) ^ (m + 1)) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := ((m + 1 : ℕ) : ℝ)) hx
  rw [Real.rpow_natCast] at h
  exact h.congr_fun fun k ↦ by rw [multichoose_succ_natCast]

private theorem hasSum_prod_of_nonneg {α β : Type*} {f : α × β → ℝ} {g : α → ℝ} {s : ℝ}
    (hf : ∀ p, 0 ≤ f p) (hrow : ∀ a, HasSum (fun b ↦ f (a, b)) (g a)) (hg : HasSum g s) :
    HasSum f s := by
  have hsum : Summable f := (summable_prod_of_nonneg hf).mpr
    ⟨fun a ↦ (hrow a).summable, by simpa only [fun a ↦ (hrow a).tsum_eq] using hg.summable⟩
  exact hsum.hasSum_iff.mpr ((hsum.tsum_prod' fun a ↦ (hrow a).summable).trans
    (by simpa only [fun a ↦ (hrow a).tsum_eq] using hg.tsum_eq))

private theorem outerMeasure_compl_outerHalts_eq_zero (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    outerMeasure k p₁ p₂ {ω | ¬ outerHalts r k.adjSuccesses ω} = 0 := by
  set α := k.adjSuccesses
  have hα_le : α ≤ 1 := k.adjSuccesses_le_one
  have hα_r : α ≤ r := by omega
  have hr1 : 1 ≤ r + α := by omega
  have hr2 : 1 ≤ r - α := by omega
  let A : ℕ × ℕ → Set OuterSample := fun q ↦
    {ω | outerHalts r α ω ∧ outerV₁ r α ω = r + α + q.1 ∧ outerV₂ r α ω = r - α + q.2}
  have hunion : {ω : OuterSample | outerHalts r α ω} = ⋃ q : ℕ × ℕ, A q := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    refine ⟨fun h ↦ ⟨(outerV₁ r α ω - (r + α), outerV₂ r α ω - (r - α)), h, ?_, ?_⟩,
      fun ⟨_, h, _, _⟩ ↦ h⟩
    · have := le_outerV₁ r α ω; omega
    · have := le_outerV₂ r α ω; omega
  have hdA : Pairwise (Disjoint on A) := by
    intro q₁ q₂ hne; rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, h1a, h2a⟩ ⟨_, h1b, h2b⟩; apply hne; ext <;> omega
  have hmA : ∀ q : ℕ × ℕ, MeasurableSet (A q) := fun q ↦
    (measurableSet_outerHalts hr1).inter
      ((measurable_outerV₁ hr1 (MeasurableSet.singleton _)).inter
        (measurable_outerV₂ hr1 hr2 (MeasurableSet.singleton _)))
  set p := transProb k p₁ p₂
  have hp : p ∈ Ioo 0 1 := transProb_mem_Ioo k hp₁ hp₂
  have hrealA : ∀ q : ℕ × ℕ,
      (outerMeasure k p₁ p₂).real (A q) =
        ((Nat.choose (r + α - 1 + q.1) (r + α - 1) : ℝ) * (1 - p) ^ q.1 * p ^ (r + α)) *
          ((Nat.choose (r - α - 1 + q.2) (r - α - 1) : ℝ) * p ^ q.2 * (1 - p) ^ (r - α)) := by
    intro ⟨k₁, k₂⟩
    have hv₁ : 1 ≤ r + α + k₁ := by omega
    have hv₂ : 1 ≤ r - α + k₂ := by omega
    let VP := validPrefixes (r + α) (r - α) hv₁ hv₂
    have hA_eq : A (k₁, k₂) = ⋃ b ∈ VP, prefixBoolSet b := by
      ext ω
      simp only [A, VP, Set.mem_ofPred_eq,
        outerHalts_and_trials_iff_mem_validPrefixes hr1 hr2 hv₁ hv₂,
        Set.mem_iUnion, mem_prefixBoolSet, exists_prop]
      refine ⟨fun h ↦ ⟨fun j ↦ outerYSeq ω j, h, fun _ ↦ rfl⟩, fun ⟨b, hb, heq⟩ ↦ ?_⟩
      have hfun : (fun j : Fin ((r + α + k₁) + (r - α + k₂)) ↦ outerYSeq ω j) = b := funext heq
      rwa [hfun]
    have hdb : Set.PairwiseDisjoint (VP : Set (Fin ((r + α + k₁) + (r - α + k₂)) → Bool))
        prefixBoolSet := by
      intro b₁ _ b₂ _ hne; rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂; rw [mem_prefixBoolSet] at h₁ h₂
      exact hne (funext fun j ↦ (h₁ j).symm.trans (h₂ j))
    rw [hA_eq, measureReal_biUnion_finset hdb (fun b _ ↦ measurableSet_prefixBoolSet b)]
    have hconst : ∀ b ∈ VP,
        (outerMeasure k p₁ p₂).real (prefixBoolSet b) =
          p ^ (r + α + k₂) * (1 - p) ^ (r - α + k₁) := fun b hb ↦ by
      obtain ⟨_, _, hs₁, hs₂⟩ := sum_boolInd_of_mem_validPrefixes hr1 hr2 hα_r hb
      rw [outerMeasure_real_prefixBoolSet k hp₁ hp₂ b, hs₁, hs₂,
        show r - α + k₂ + 2 * α = r + α + k₂ by omega,
        show r + α + k₁ - 2 * α = r - α + k₁ by omega]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_validPrefixes _ _ hv₁ hv₂,
      nsmul_eq_mul, Nat.cast_mul, show r + α + k₁ - 1 = r + α - 1 + k₁ by omega,
      show r - α + k₂ - 1 = r - α - 1 + k₂ by omega, pow_add, pow_add]
    ring
  have hx1 : |1 - p| < 1 := by rw [abs_of_pos (sub_pos.mpr hp.2)]; linarith [hp.1]
  have hx2 : |p| < 1 := by rw [abs_of_pos hp.1]; exact hp.2
  have hs1 : HasSum (fun k₁ : ℕ ↦
      (Nat.choose (r + α - 1 + k₁) (r + α - 1) : ℝ) * (1 - p) ^ k₁ * p ^ (r + α)) 1 := by
    have h := (hasSum_choose_add_mul_pow (r + α - 1) hx1).mul_right (p ^ (r + α))
    rwa [show r + α - 1 + 1 = r + α by omega, sub_sub_cancel,
      one_div_mul_cancel (pow_ne_zero _ hp.1.ne')] at h
  have hs2 : HasSum (fun k₂ : ℕ ↦
      (Nat.choose (r - α - 1 + k₂) (r - α - 1) : ℝ) * p ^ k₂ * (1 - p) ^ (r - α)) 1 := by
    have h := (hasSum_choose_add_mul_pow (r - α - 1) hx2).mul_right ((1 - p) ^ (r - α))
    rwa [show r - α - 1 + 1 = r - α by omega,
      one_div_mul_cancel (pow_ne_zero _ (sub_pos.mpr hp.2).ne')] at h
  have hs2' : ∀ k₁ : ℕ, HasSum (fun k₂ : ℕ ↦
      ((Nat.choose (r + α - 1 + k₁) (r + α - 1) : ℝ) * (1 - p) ^ k₁ * p ^ (r + α)) *
        ((Nat.choose (r - α - 1 + k₂) (r - α - 1) : ℝ) * p ^ k₂ * (1 - p) ^ (r - α)))
      ((Nat.choose (r + α - 1 + k₁) (r + α - 1) : ℝ) * (1 - p) ^ k₁ * p ^ (r + α)) :=
    fun _ ↦ by simpa only [mul_one] using hs2.mul_left _
  have htot : HasSum (fun q : ℕ × ℕ ↦ (outerMeasure k p₁ p₂).real (A q)) 1 := by
    rw [funext hrealA]
    have hp0 : 0 ≤ p := hp.1.le
    have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
    exact hasSum_prod_of_nonneg (fun _ ↦ by positivity) hs2' hs1
  have hmeas_halts : outerMeasure k p₁ p₂ {ω | outerHalts r α ω} = 1 := by
    rw [hunion, measure_iUnion hdA hmA,
      show (∑' q, outerMeasure k p₁ p₂ (A q)) =
        ∑' q, ENNReal.ofReal ((outerMeasure k p₁ p₂).real (A q)) from
        tsum_congr fun q ↦ (ofReal_measureReal (measure_ne_top _ _)).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) htot.summable,
      htot.tsum_eq, ENNReal.ofReal_one]
  rw [show {ω : OuterSample | ¬ outerHalts r α ω} = {ω | outerHalts r α ω}ᶜ from rfl,
    measure_compl (measurableSet_outerHalts hr1) (measure_ne_top _ _),
    measure_univ, hmeas_halts, tsub_self]

/-! ### Four-variable and two-variable joint PMF theorems -/

private theorem outerMeasure_real_prefixSumEvent_of_valid {k : EstimatorKind}
    (hk : k = .rr ∨ k = .lrr) {r α : ℕ} (hr1 : 1 ≤ r + α) (hr2 : 1 ≤ r - α) (hα_r : α ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) {v₁ v₂ : ℕ}
    (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂) {b : Fin (v₁ + v₂) → Bool}
    (hb : b ∈ validPrefixes (r + α) (r - α) hv₁ hv₂) (u₁ u₂ : ℕ) :
    (outerMeasure k p₁ p₂).real (prefixSumEvent b u₁ u₂) =
      if v₂ + 2 * α ≤ u₁ ∧ v₁ - 2 * α ≤ u₂ then
        (Nat.multinomial Finset.univ ![u₁ - v₂ - 2 * α, u₂ + 2 * α - v₁, v₁ + v₂ - 1] : ℝ) *
          ((1 - p₁) ^ (u₁ - v₂ - 2 * α) * (1 - p₂) ^ (u₂ + 2 * α - v₁) *
            p₁ ^ (v₂ + 2 * α) * p₂ ^ (v₁ - 2 * α) / 2 ^ (u₁ + u₂))
      else 0 := by
  obtain ⟨_, _, hs₁, hs₂⟩ := sum_boolInd_of_mem_validPrefixes hr1 hr2 hα_r hb
  have hN : v₁ + v₂ = (v₁ + v₂ - 1) + 1 := by omega
  let b' : Fin ((v₁ + v₂ - 1) + 1) → Bool := b ∘ Fin.cast hN.symm
  have hev : prefixSumEvent b u₁ u₂ = prefixSumEvent b' u₁ u₂ := by
    ext ω; simp only [prefixSumEvent, Set.mem_ofPred_eq, ← hN, and_congr_left_iff]
    exact fun _ ↦ ⟨fun h j ↦ h (Fin.cast hN.symm j),
      fun h j ↦ by simpa [b'] using h (Fin.cast hN j)⟩
  have hs₁' : (∑ j, boolInd₁ (b' j)) = v₂ + 2 * α :=
    (Fintype.sum_equiv (Fin.castOrderIso hN.symm).toEquiv _ _ fun _ ↦ rfl).trans hs₁
  have hs₂' : (∑ j, boolInd₂ (b' j)) = v₁ - 2 * α :=
    (Fintype.sum_equiv (Fin.castOrderIso hN.symm).toEquiv _ _ fun _ ↦ rfl).trans hs₂
  rw [hev, outerMeasure_real_prefixSumEvent hk hp₁ hp₂ b' u₁ u₂, hs₁', hs₂']
  split_ifs with hle
  · rw [show u₁ - (v₂ + 2 * α) = u₁ - v₂ - 2 * α by omega,
      show u₂ - (v₁ - 2 * α) = u₂ + 2 * α - v₁ by omega]
  · rfl

/-- Exact four-variable joint probability mass function of `(outerU₁, outerU₂, outerV₁, outerV₂)`
under `outerMeasure k p₁ p₂` for relative-risk and log-relative-risk estimation (`r ≥ 2`). -/
theorem outerMeasure_real_joint_four_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (u₁ u₂ v₁ v₂ : ℕ) :
    (outerMeasure k p₁ p₂).real
        {ω | outerU₁ r k.adjSuccesses ω = u₁ ∧ outerU₂ r k.adjSuccesses ω = u₂ ∧
          outerV₁ r k.adjSuccesses ω = v₁ ∧ outerV₂ r k.adjSuccesses ω = v₂} =
      outerRRJointFourWeight r k.adjSuccesses u₁ u₂ v₁ v₂ p₁ p₂ := by
  set α := k.adjSuccesses; have hα_le : α ≤ 1 := k.adjSuccesses_le_one
  have hα_r : α ≤ r := by omega
  have hr1 : 1 ≤ r + α := by omega
  have hr2 : 1 ≤ r - α := by omega
  let E : Set OuterSample :=
    {ω | outerU₁ r α ω = u₁ ∧ outerU₂ r α ω = u₂ ∧ outerV₁ r α ω = v₁ ∧ outerV₂ r α ω = v₂}
  let H : Set OuterSample := {ω | outerHalts r α ω}
  have hH0 : outerMeasure k p₁ p₂ Hᶜ = 0 := outerMeasure_compl_outerHalts_eq_zero k hr hp₁ hp₂
  change (outerMeasure k p₁ p₂).real E = _
  rw [show (outerMeasure k p₁ p₂).real E = (outerMeasure k p₁ p₂).real (E ∩ H) by
    rw [measureReal_def, measureReal_def, measure_inter_conull hH0]]
  by_cases hv : 1 ≤ v₁ ∧ 1 ≤ v₂
  · let VP := validPrefixes (r + α) (r - α) hv.1 hv.2
    have hbiUnion : E ∩ H = ⋃ b ∈ VP, prefixSumEvent b u₁ u₂ := by
      ext ω
      have hiff := outerHalts_and_trials_iff_mem_validPrefixes hr1 hr2 hv.1 hv.2 ω
      simp only [E, H, VP, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, prefixSumEvent,
        exists_prop]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨hu₁, hu₂, hv₁, hv₂⟩, hh⟩
        rw [outerU₁_def, hv₁, hv₂] at hu₁; rw [outerU₂_def, hv₁, hv₂] at hu₂
        exact ⟨fun j ↦ outerYSeq ω j, hiff.mp ⟨hh, hv₁, hv₂⟩, fun _ ↦ rfl, hu₁, hu₂⟩
      · rintro ⟨b, hb, hy, hu₁, hu₂⟩
        obtain ⟨hh, hv₁, hv₂⟩ := hiff.mpr
          (by rwa [show (fun j : Fin (v₁ + v₂) ↦ outerYSeq ω j) = b from funext hy])
        rw [← hv₁, ← hv₂, ← outerU₁_def] at hu₁; rw [← hv₁, ← hv₂, ← outerU₂_def] at hu₂
        exact ⟨⟨hu₁, hu₂, hv₁, hv₂⟩, hh⟩
    have hdb : Set.PairwiseDisjoint (VP : Set (Fin (v₁ + v₂) → Bool))
        (fun b ↦ prefixSumEvent b u₁ u₂) := by
      intro b₁ _ b₂ _ hne; rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨h₁, _, _⟩ ⟨h₂, _, _⟩; exact hne (funext fun j ↦ (h₁ j).symm.trans (h₂ j))
    have hmb : ∀ b ∈ VP, MeasurableSet (prefixSumEvent b u₁ u₂) := fun b _ ↦ by
      rw [prefixSumEvent_eq_biUnion]
      exact Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_prefixTupleSet _
    rw [hbiUnion, measureReal_biUnion_finset hdb hmb, outerRRJointFourWeight_apply]
    split_ifs with hcond
    · rcases hcond with ⟨_, hv₁_le, _, hv₂_le⟩
      have hconst : ∀ b ∈ VP,
          (outerMeasure k p₁ p₂).real (prefixSumEvent b u₁ u₂) =
            (Nat.multinomial Finset.univ ![u₁ - v₂ - 2 * α, u₂ + 2 * α - v₁, v₁ + v₂ - 1] : ℝ) *
              ((1 - p₁) ^ (u₁ - v₂ - 2 * α) * (1 - p₂) ^ (u₂ + 2 * α - v₁) *
                p₁ ^ (v₂ + 2 * α) * p₂ ^ (v₁ - 2 * α) / 2 ^ (u₁ + u₂)) := fun b hb ↦ by
        rw [outerMeasure_real_prefixSumEvent_of_valid hk hr1 hr2 hα_r hp₁ hp₂ hv.1 hv.2 hb u₁ u₂,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hv₂_le, by omega⟩ h]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_validPrefixes _ _ hv.1 hv.2,
        nsmul_eq_mul, Nat.cast_mul]; ring
    · refine Finset.sum_eq_zero fun b hb ↦ ?_
      obtain ⟨hv₁_ge, hv₂_ge, _, _⟩ := sum_boolInd_of_mem_validPrefixes hr1 hr2 hα_r hb
      rw [outerMeasure_real_prefixSumEvent_of_valid hk hr1 hr2 hα_r hp₁ hp₂ hv.1 hv.2 hb u₁ u₂,
        ite_eq_right_iff]
      exact fun ⟨hle₁, _⟩ ↦ absurd ⟨hv₁_ge, by omega, hv₂_ge, hle₁⟩ hcond
  · have hempty : E ∩ H = ∅ := by
      ext ω
      simp only [E, H, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, _, hv₁, hv₂⟩, _⟩
      have := le_outerV₁ r α ω; have := le_outerV₂ r α ω; exact hv ⟨by omega, by omega⟩
    rw [hempty, measureReal_empty, outerRRJointFourWeight_apply]; symm; rw [ite_eq_right_iff]
    exact fun hc ↦ absurd ⟨by omega, by omega⟩ hv

/-- Exact two-variable joint probability mass function of `(outerU₁, outerU₂)` under
`outerMeasure k p₁ p₂` for relative-risk and log-relative-risk estimation (`r ≥ 2`). -/
theorem outerMeasure_real_u₁_u₂_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (u₁ u₂ : ℕ) :
    (outerMeasure k p₁ p₂).real
        {ω | outerU₁ r k.adjSuccesses ω = u₁ ∧ outerU₂ r k.adjSuccesses ω = u₂} =
      outerRRJointWeight r k.adjSuccesses u₁ u₂ p₁ p₂ := by
  set α := k.adjSuccesses; have hα_le : α ≤ 1 := k.adjSuccesses_le_one
  have hα_r : α ≤ r := by omega
  have hr1 : 1 ≤ r + α := by omega
  have hr2 : 1 ≤ r - α := by omega
  let E : ℕ × ℕ → Set OuterSample := fun q ↦
    {ω | outerU₁ r α ω = u₁ ∧ outerU₂ r α ω = u₂ ∧ outerV₁ r α ω = q.1 ∧ outerV₂ r α ω = q.2}
  have hunion : {ω : OuterSample | outerU₁ r α ω = u₁ ∧ outerU₂ r α ω = u₂} =
      ⋃ q : ℕ × ℕ, E q := by ext ω; simp [E]
  have hdE : Pairwise (Disjoint on E) := by
    intro q₁ q₂ hne; rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, _, h1a, h2a⟩ ⟨_, _, h1b, h2b⟩
    exact hne (Prod.ext (h1a.symm.trans h1b) (h2a.symm.trans h2b))
  have hmE : ∀ q : ℕ × ℕ, MeasurableSet (E q) := fun q ↦
    (measurable_outerU₁ hr1 hr2 (MeasurableSet.singleton u₁)).inter
      ((measurable_outerU₂ hr1 hr2 (MeasurableSet.singleton u₂)).inter
        ((measurable_outerV₁ hr1 (MeasurableSet.singleton q.1)).inter
          (measurable_outerV₂ hr1 hr2 (MeasurableSet.singleton q.2))))
  let S := Finset.Icc (r + α) (u₂ + 2 * α) ×ˢ Finset.Icc (r - α) (u₁ - 2 * α)
  have hmeas : outerMeasure k p₁ p₂ {ω | outerU₁ r α ω = u₁ ∧ outerU₂ r α ω = u₂} =
      ∑ q ∈ S, ENNReal.ofReal (outerRRJointFourWeight r α u₁ u₂ q.1 q.2 p₁ p₂) := by
    rw [hunion, measure_iUnion hdE hmE]
    have hq : ∀ q : ℕ × ℕ, outerMeasure k p₁ p₂ (E q) =
        ENNReal.ofReal (outerRRJointFourWeight r α u₁ u₂ q.1 q.2 p₁ p₂) := fun q ↦ by
      rw [← ofReal_measureReal (measure_ne_top _ _),
        outerMeasure_real_joint_four_rr hk hr hp₁ hp₂ u₁ u₂ q.1 q.2]
    simp_rw [hq]
    refine tsum_eq_sum fun q hqS ↦ ?_
    simp only [S, Finset.mem_product, Finset.mem_Icc] at hqS
    rw [outerRRJointFourWeight_apply, ite_eq_right_iff.mpr fun hc ↦
      absurd ⟨⟨hc.1, hc.2.1⟩, ⟨hc.2.2.1, Nat.le_sub_of_add_le hc.2.2.2⟩⟩ hqS, ENNReal.ofReal_zero]
  rw [measureReal_def, hmeas, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.toReal_ofReal (outerRRJointFourWeight_nonneg _ _ _ _ _ _ hp₁ hp₂)]
  rw [Finset.sum_product, ← outerRRJointWeight_eq_sum_four hα_r u₁ u₂ hp₁ hp₂]

/-- Explicit double-sum expansion of `(outerMeasure k p₁ p₂).real {U₁ = u₁ ∧ U₂ = u₂}` in the
support region `r + α ≤ u₁`, `r - α ≤ u₂`. -/
theorem outerMeasure_real_u₁_u₂_rr_of_le {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    {u₁ u₂ : ℕ} (hu₁ : r + k.adjSuccesses ≤ u₁) (hu₂ : r - k.adjSuccesses ≤ u₂) :
    (outerMeasure k p₁ p₂).real
        {ω | outerU₁ r k.adjSuccesses ω = u₁ ∧ outerU₂ r k.adjSuccesses ω = u₂} =
      (1 - p₁) ^ u₁ * (1 - p₂) ^ u₂ / 2 ^ (u₁ + u₂) *
        ∑ v₁ ∈ Finset.Icc (r + k.adjSuccesses) (u₂ + 2 * k.adjSuccesses),
          ∑ v₂ ∈ Finset.Icc (r - k.adjSuccesses) (u₁ - 2 * k.adjSuccesses),
            (Nat.choose (v₁ - 1) (r + k.adjSuccesses - 1) : ℝ) *
              (Nat.choose (v₂ - 1) (r - k.adjSuccesses - 1) : ℝ) *
              (Nat.multinomial Finset.univ
                ![u₁ - v₂ - 2 * k.adjSuccesses, u₂ + 2 * k.adjSuccesses - v₁, v₁ + v₂ - 1] : ℝ) *
              (p₁ / (1 - p₁)) ^ (v₂ + 2 * k.adjSuccesses) *
              (p₂ / (1 - p₂)) ^ (v₁ - 2 * k.adjSuccesses) := by
  rw [outerMeasure_real_u₁_u₂_rr hk hr hp₁ hp₂ u₁ u₂, outerRRJointWeight_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu₁, hu₂⟩ h]

/-! ### Pair-count integrability and infinite-series formulas -/

private theorem add_one_mul_choose_eq (m k : ℕ) :
    (m + k + 1) * (m + k).choose m = (m + 1) * (m + 1 + k).choose (m + 1) := by
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_ne_zero (mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero k)))
  have h1 := Nat.add_choose_mul_factorial_mul_factorial m k; rw [← Nat.choose_symm_add] at h1
  have h2 := Nat.add_choose_mul_factorial_mul_factorial (m + 1) k; rw [← Nat.choose_symm_add] at h2
  calc (m + k + 1) * (m + k).choose m * (m.factorial * k.factorial)
    _ = (m + k + 1) * ((m + k).choose m * m.factorial * k.factorial) := by ring
    _ = (m + 1 + k).factorial := by
        rw [h1, show m + 1 + k = (m + k) + 1 by omega, Nat.factorial_succ]
    _ = (m + 1 + k).choose (m + 1) * (m + 1).factorial * k.factorial := h2.symm
    _ = (m + 1) * (m + 1 + k).choose (m + 1) * (m.factorial * k.factorial) := by
        rw [Nat.factorial_succ]; ring

private theorem succ_mul_choose_le (m k : ℕ) :
    (k + 1) * (m + k).choose m ≤ (m + 1) * (m + 1 + k).choose (m + 1) :=
  (Nat.mul_le_mul_right _ (by omega)).trans_eq (add_one_mul_choose_eq m k)

private theorem cube_succ_mul_choose_le (m k : ℕ) :
    (k + 1) ^ 3 * (m + k).choose m ≤
      (m + 1) * (m + 2) * (m + 3) * (m + 3 + k).choose (m + 3) := by
  calc (k + 1) ^ 3 * (m + k).choose m
    _ = (k + 1) ^ 2 * ((k + 1) * (m + k).choose m) := by ring
    _ ≤ (k + 1) ^ 2 * ((m + 1) * (m + 1 + k).choose (m + 1)) :=
        Nat.mul_le_mul_left _ (succ_mul_choose_le m k)
    _ = (m + 1) * (k + 1) * ((k + 1) * (m + 1 + k).choose (m + 1)) := by ring
    _ ≤ (m + 1) * (k + 1) * ((m + 2) * (m + 2 + k).choose (m + 2)) :=
        Nat.mul_le_mul_left _ (succ_mul_choose_le (m + 1) k)
    _ = (m + 1) * (m + 2) * ((k + 1) * (m + 2 + k).choose (m + 2)) := by ring
    _ ≤ (m + 1) * (m + 2) * ((m + 3) * (m + 3 + k).choose (m + 3)) :=
        Nat.mul_le_mul_left _ (succ_mul_choose_le (m + 2) k)
    _ = (m + 1) * (m + 2) * (m + 3) * (m + 3 + k).choose (m + 3) := by ring

private theorem multinomial_eq_choose_step (A D M : ℕ) :
    Nat.multinomial Finset.univ ![A, D, M] =
      (M + A).choose M * (M + A + D).choose (M + A) := by
  have huniv : (Finset.univ : Finset (Fin 3)) = insert 1 {2, 0} := by
    ext i; fin_cases i <;> decide
  rw [huniv, Nat.multinomial_insert (by decide : (1 : Fin 3) ∉ ({2, 0} : Finset (Fin 3)))
      ![A, D, M],
    Finset.sum_pair (by decide : (2 : Fin 3) ≠ 0),
    Nat.binomial_eq_choose (by decide : (2 : Fin 3) ≠ 0)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [add_comm D (M + A), ← Nat.choose_symm_add, mul_comm]

private theorem tsum_nat_shift_of_lt_zero {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (k : ℕ) (h : ℕ → M) (hzero : ∀ n < k, h n = 0) :
    (∑' n : ℕ, h n) = ∑' j : ℕ, h (k + j) := by
  have hg : Function.Injective (fun j : ℕ ↦ k + j) := fun _ _ heq ↦ by dsimp only at heq; omega
  refine (hg.tsum_eq fun n hn ↦ ?_).symm
  have hge : k ≤ n := by by_contra hlt; exact hn (hzero n (not_le.mp hlt))
  exact ⟨n - k, by dsimp only; omega⟩

private theorem summable_succ_mul_choose_pow (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ((m + k).choose m : ℝ) * x ^ k) ∧
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ((m + k).choose m : ℝ) * x ^ k) ≤
        ((m + 1 : ℕ) : ℝ) / (1 - x) ^ (m + 2) := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have hmaj := (hasSum_choose_add_mul_pow (m + 1) hx).mul_left ((m + 1 : ℕ) : ℝ)
  rw [mul_one_div] at hmaj
  have hle : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * ((m + k).choose m : ℝ) * x ^ k ≤
      ((m + 1 : ℕ) : ℝ) * (((m + 1 + k).choose (m + 1) : ℝ) * x ^ k) := fun k ↦ by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast succ_mul_choose_le m k) (pow_nonneg hx0 k)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hmaj.summable
  exact ⟨hsum, (hsum.tsum_le_tsum hle hmaj.summable).trans_eq hmaj.tsum_eq⟩

private theorem summable_cube_succ_mul_choose_pow (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 3 * ((m + k).choose m : ℝ) * x ^ k) := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have hmaj := (hasSum_choose_add_mul_pow (m + 3) hx).summable.mul_left
    (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hmaj
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cube_succ_mul_choose_le m k)
    (pow_nonneg hx0 k)

private theorem tsum_ennreal_multinomial_le {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (M : ℕ) :
    (∑' A : ℕ, ∑' D : ℕ,
      ENNReal.ofReal (((A + 1 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
        (Nat.multinomial Finset.univ ![A, D, M] : ℝ) *
        ((1 - p₁) / 2) ^ A * ((1 - p₂) / 2) ^ D)) ≤
      ENNReal.ofReal (((1 + p₂) / (p₁ + p₂)) * (2 / (p₁ + p₂)) *
        ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) * (2 / (p₁ + p₂)) ^ (M + 1)) := by
  set x₁ := (1 - p₁) / 2
  set x₂ := (1 - p₂) / 2
  have hx₁0 : 0 ≤ x₁ := div_nonneg (sub_nonneg.mpr hp₁.2.le) zero_le_two
  have hx₂0 : 0 ≤ x₂ := div_nonneg (sub_nonneg.mpr hp₂.2.le) zero_le_two
  have hx₂1 : x₂ < 1 := by dsimp [x₂]; linarith [hp₂.1]
  have h1x₂ : 1 - x₂ = (1 + p₂) / 2 := by dsimp [x₂]; ring
  have h1x₂_pos : 0 < 1 - x₂ := by rw [h1x₂]; linarith [hp₂.1]
  set y₁ := x₁ / (1 - x₂)
  have hy₁_eq : y₁ = (1 - p₁) / (1 + p₂) := by
    dsimp [y₁, x₁]; rw [h1x₂]; field_simp [(by linarith [hp₂.1] : 1 + p₂ ≠ 0)]
  have hy₁0 : 0 ≤ y₁ := div_nonneg hx₁0 h1x₂_pos.le
  have hy₁1 : y₁ < 1 := by rw [hy₁_eq, div_lt_one (by linarith [hp₂.1])]; linarith [hp₁.1, hp₂.1]
  have hrow : ∀ A : ℕ,
      (∑' D : ℕ, ENNReal.ofReal (((A + 1 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
          (Nat.multinomial Finset.univ ![A, D, M] : ℝ) * x₁ ^ A * x₂ ^ D)) ≤
        ENNReal.ofReal ((((M + 1 : ℕ) : ℝ) / (1 - x₂) ^ (M + 2)) *
          (((A + 1 : ℕ) : ℝ) * ((M + 1 + A).choose (M + 1) : ℝ) * y₁ ^ A)) := fun A ↦ by
    obtain ⟨hsumD, hleD⟩ := summable_succ_mul_choose_pow (M + A) hx₂0 hx₂1
    have hrew : ∀ D : ℕ,
        ((A + 1 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
          (Nat.multinomial Finset.univ ![A, D, M] : ℝ) * x₁ ^ A * x₂ ^ D =
          (((A + 1 : ℕ) : ℝ) * ((M + A).choose M : ℝ) * x₁ ^ A) *
            (((D + 1 : ℕ) : ℝ) * ((M + A + D).choose (M + A) : ℝ) * x₂ ^ D) := fun D ↦ by
      rw [multinomial_eq_choose_step A D M, Nat.cast_mul]; ring
    simp_rw [hrew]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsumD.mul_left _), tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hleD (by positivity)).trans_eq ?_)
    have hchoose : ((M + A + 1 : ℕ) : ℝ) * ((M + A).choose M : ℝ) =
        ((M + 1 : ℕ) : ℝ) * ((M + 1 + A).choose (M + 1) : ℝ) := by
      exact_mod_cast add_one_mul_choose_eq M A
    have hpow : x₁ ^ A / (1 - x₂) ^ (M + A + 2) = (1 / (1 - x₂) ^ (M + 2)) * y₁ ^ A := by
      symm; rw [show y₁ = x₁ / (1 - x₂) from rfl, div_pow, div_mul_div_comm, one_mul, ← pow_add,
        show M + 2 + A = M + A + 2 by omega]
    trans ((A + 1 : ℕ) : ℝ) * (((M + A + 1 : ℕ) : ℝ) * ((M + A).choose M : ℝ)) *
        (x₁ ^ A / (1 - x₂) ^ (M + A + 2))
    · ring
    · rw [hchoose, hpow]; ring
  refine (tsum_le_tsum hrow).trans ?_
  obtain ⟨hsumA, hleA⟩ := summable_succ_mul_choose_pow (M + 1) hy₁0 hy₁1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsumA.mul_left _), tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hleA (by positivity)).trans_eq ?_)
  have h1y₁ : 1 - y₁ = (p₁ + p₂) / (1 + p₂) := by
    rw [hy₁_eq]; field_simp [(by linarith [hp₂.1] : 1 + p₂ ≠ 0)]; ring
  have hprod : (1 - x₂) * (1 - y₁) = (p₁ + p₂) / 2 := by
    rw [h1x₂, h1y₁]; field_simp [(by linarith [hp₂.1] : 1 + p₂ ≠ 0)]
  rw [show M + 1 + 2 = (M + 2) + 1 by omega, pow_succ (1 - y₁) (M + 2),
    show M + 1 + 1 = M + 2 by omega, div_mul_div_comm, ← mul_assoc ((1 - x₂) ^ (M + 2)),
    ← mul_pow, hprod, h1y₁, show M + 2 = (M + 1) + 1 by omega,
    pow_succ ((p₁ + p₂) / 2) (M + 1), div_pow, div_pow]
  field_simp [(add_pos hp₁.1 hp₂.1).ne', (by linarith [hp₂.1] : 1 + p₂ ≠ 0)]

private theorem summable_max_mul_outerRRJointWeight {r α : ℕ} (hr : 2 ≤ r) (hα : α ≤ 1)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    Summable (fun u : ℕ × ℕ ↦
      ((max u.1 u.2 : ℕ) : ℝ) * outerRRJointWeight r α u.1 u.2 p₁ p₂) := by
  have hα_r : α ≤ r := by omega
  have hp₁0 : 0 ≤ p₁ := hp₁.1.le
  have hp₂0 : 0 ≤ p₂ := hp₂.1.le
  have h1p₁0 : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁.2.le
  have h1p₂0 : 0 ≤ 1 - p₂ := sub_nonneg.mpr hp₂.2.le
  let F : ℕ × ℕ → ℝ≥0 := fun u ↦
    ⟨((max u.1 u.2 : ℕ) : ℝ) * outerRRJointWeight r α u.1 u.2 p₁ p₂,
      mul_nonneg (Nat.cast_nonneg _) (outerRRJointWeight_nonneg r α u.1 u.2 hp₁ hp₂)⟩
  change Summable (fun u : ℕ × ℕ ↦ (F u : ℝ))
  rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe,
    show (∑' u : ℕ × ℕ, (F u : ℝ≥0∞)) = ∑' u : ℕ × ℕ,
      ENNReal.ofReal (((max u.1 u.2 : ℕ) : ℝ) * outerRRJointWeight r α u.1 u.2 p₁ p₂) from
      tsum_congr fun u ↦ (ENNReal.ofReal_eq_coe_nnreal (F u).2).symm]
  have hub_u : ∀ u : ℕ × ℕ,
      ENNReal.ofReal (((max u.1 u.2 : ℕ) : ℝ) * outerRRJointWeight r α u.1 u.2 p₁ p₂) ≤
        ∑' v : ℕ × ℕ, ENNReal.ofReal (((max u.1 u.2 : ℕ) : ℝ) *
          outerRRJointFourWeight r α u.1 u.2 v.1 v.2 p₁ p₂) := fun ⟨u₁, u₂⟩ ↦ by
    rw [outerRRJointWeight_eq_sum_four hα_r u₁ u₂ hp₁ hp₂, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ outerRRJointFourWeight_nonneg _ _ _ _ _ _ hp₁ hp₂),
      Finset.sum_congr rfl fun v₁ _ ↦ by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (outerRRJointFourWeight_nonneg _ _ _ _ _ _ hp₁ hp₂)],
      ← Finset.sum_product']
    exact sum_le_tsum _
  suffices hlt : (∑' v : ℕ × ℕ, ∑' u : ℕ × ℕ,
      ENNReal.ofReal (((max u.1 u.2 : ℕ) : ℝ) *
        outerRRJointFourWeight r α u.1 u.2 v.1 v.2 p₁ p₂)) < ⊤ by
    exact ne_of_lt ((tsum_le_tsum hub_u).trans_lt (tsum_comm.trans_lt hlt))
  rw [tsum_prod', tsum_nat_shift_of_lt_zero (r + α) _ fun v₁ hv₁ ↦ by
    have h0 : ∀ v₂ (u : ℕ × ℕ), ENNReal.ofReal (((max u.1 u.2 : ℕ) : ℝ) *
        outerRRJointFourWeight r α u.1 u.2 v₁ v₂ p₁ p₂) = 0 := fun v₂ u ↦ by
      rw [outerRRJointFourWeight_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hv₁), mul_zero, ENNReal.ofReal_zero]
    simp only [h0, tsum_zero]]
  have hshift₂ : ∀ k₁ : ℕ,
      (∑' v₂ : ℕ, ∑' u : ℕ × ℕ, ENNReal.ofReal (((max u.1 u.2 : ℕ) : ℝ) *
          outerRRJointFourWeight r α u.1 u.2 (r + α + k₁) v₂ p₁ p₂)) =
      ∑' k₂ : ℕ, ∑' u : ℕ × ℕ, ENNReal.ofReal (((max u.1 u.2 : ℕ) : ℝ) *
          outerRRJointFourWeight r α u.1 u.2 (r + α + k₁) (r - α + k₂) p₁ p₂) := fun k₁ ↦
    tsum_nat_shift_of_lt_zero (r - α) _ fun v₂ hv₂ ↦ by
      have h0 : ∀ u : ℕ × ℕ, ENNReal.ofReal (((max u.1 u.2 : ℕ) : ℝ) *
          outerRRJointFourWeight r α u.1 u.2 (r + α + k₁) v₂ p₁ p₂) = 0 := fun u ↦ by
        rw [outerRRJointFourWeight_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.1 (not_le.mpr hv₂), mul_zero,
          ENNReal.ofReal_zero]
      simp only [h0, tsum_zero]
  simp_rw [hshift₂]
  set p := rrTransProb p₁ p₂
  have hp : p ∈ Ioo 0 1 := rrTransProb_mem_Ioo hp₁ hp₂
  have hp_nn : 0 ≤ p := hp.1.le
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
  set C₀ : ℝ := ((1 + p₂) / (p₁ + p₂)) * (2 / (p₁ + p₂)) * (((2 * r + 1 : ℕ) : ℝ) ^ 3)
  let g₁ : ℕ → ℝ := fun k₁ ↦
    ((k₁ + 1 : ℕ) : ℝ) ^ 3 * ((r + α - 1 + k₁).choose (r + α - 1) : ℝ) *
      (1 - p) ^ k₁ * p ^ (r + α)
  let g₂ : ℕ → ℝ := fun k₂ ↦
    ((k₂ + 1 : ℕ) : ℝ) ^ 3 * ((r - α - 1 + k₂).choose (r - α - 1) : ℝ) *
      p ^ k₂ * (1 - p) ^ (r - α)
  have hinner_bound : ∀ k₁ k₂ : ℕ,
      (∑' u : ℕ × ℕ, ENNReal.ofReal (((max u.1 u.2 : ℕ) : ℝ) *
          outerRRJointFourWeight r α u.1 u.2 (r + α + k₁) (r - α + k₂) p₁ p₂)) ≤
        ENNReal.ofReal C₀ * (ENNReal.ofReal (g₁ k₁) * ENNReal.ofReal (g₂ k₂)) := by
    intro k₁ k₂
    set v₁ := r + α + k₁; set v₂ := r - α + k₂
    set s₁ := r + α + k₂; set s₂ := r - α + k₁; set M := 2 * r + k₁ + k₂ - 1
    rw [tsum_prod', tsum_nat_shift_of_lt_zero s₁ _ fun u₁ hu₁ ↦ by
      have h0 : ∀ u₂ : ℕ, ENNReal.ofReal (((max u₁ u₂ : ℕ) : ℝ) *
          outerRRJointFourWeight r α u₁ u₂ v₁ v₂ p₁ p₂) = 0 := fun u₂ ↦ by
        rw [outerRRJointFourWeight_apply, ite_eq_right_iff.mpr fun h ↦ ?_, mul_zero,
          ENNReal.ofReal_zero]
        have : s₁ ≤ u₁ := by dsimp [s₁, v₂] at h ⊢; omega
        omega
      simp only [h0, tsum_zero]]
    have hshiftD : ∀ A : ℕ,
        (∑' u₂ : ℕ, ENNReal.ofReal (((max (s₁ + A) u₂ : ℕ) : ℝ) *
          outerRRJointFourWeight r α (s₁ + A) u₂ v₁ v₂ p₁ p₂)) =
        ∑' D : ℕ, ENNReal.ofReal (((max (s₁ + A) (s₂ + D) : ℕ) : ℝ) *
          outerRRJointFourWeight r α (s₁ + A) (s₂ + D) v₁ v₂ p₁ p₂) := fun A ↦
      tsum_nat_shift_of_lt_zero s₂ _ fun u₂ hu₂ ↦ by
        rw [outerRRJointFourWeight_apply, ite_eq_right_iff.mpr fun h ↦ ?_, mul_zero,
          ENNReal.ofReal_zero]
        have : s₂ ≤ u₂ := by dsimp [s₂, v₁] at h ⊢; omega
        omega
    simp_rw [hshiftD]
    have hterm_le : ∀ A D : ℕ,
        ENNReal.ofReal (((max (s₁ + A) (s₂ + D) : ℕ) : ℝ) *
          outerRRJointFourWeight r α (s₁ + A) (s₂ + D) v₁ v₂ p₁ p₂) ≤
        ENNReal.ofReal (((M + 1 : ℕ) : ℝ) *
          ((v₁ - 1).choose (r + α - 1) : ℝ) * ((v₂ - 1).choose (r - α - 1) : ℝ) *
          (p₁ / 2) ^ s₁ * (p₂ / 2) ^ s₂) *
        ENNReal.ofReal (((A + 1 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
          (Nat.multinomial Finset.univ ![A, D, M] : ℝ) *
          ((1 - p₁) / 2) ^ A * ((1 - p₂) / 2) ^ D) := fun A D ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcond : r + α ≤ v₁ ∧ v₁ ≤ s₂ + D + 2 * α ∧ r - α ≤ v₂ ∧ v₂ + 2 * α ≤ s₁ + A := by
        dsimp [v₁, v₂, s₁, s₂]; exact ⟨by omega, by omega, by omega, by omega⟩
      rw [outerRRJointFourWeight_apply, ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
        show s₁ + A - v₂ - 2 * α = A by dsimp [s₁, v₂]; omega,
        show s₂ + D + 2 * α - v₁ = D by dsimp [s₂, v₁]; omega,
        show v₁ + v₂ - 1 = M by dsimp [v₁, v₂, M]; omega,
        show v₂ + 2 * α = s₁ by dsimp [v₂, s₁]; omega,
        show v₁ - 2 * α = s₂ by dsimp [v₁, s₂]; omega,
        show s₁ + A + (s₂ + D) = s₁ + s₂ + A + D by omega]
      have hmax_le : ((max (s₁ + A) (s₂ + D) : ℕ) : ℝ) ≤
          ((M + 1 : ℕ) : ℝ) * ((A + 1 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) := by
        have hM1 : s₁ + s₂ = M + 1 := by dsimp [s₁, s₂, M]; omega
        set X := (M + 1) * (A + 1)
        have h1X : 1 ≤ X := Nat.mul_pos (by omega) (by omega)
        have hMA : M + 1 + A ≤ X := by dsimp [X]; nlinarith
        have hnat : max (s₁ + A) (s₂ + D) ≤ X * (D + 1) := by
          have : max (s₁ + A) (s₂ + D) ≤ M + 1 + A + D := by omega
          nlinarith
        exact_mod_cast hnat
      have hprob_eq :
          (1 - p₁) ^ A * (1 - p₂) ^ D * p₁ ^ s₁ * p₂ ^ s₂ / 2 ^ (s₁ + s₂ + A + D) =
          (p₁ / 2) ^ s₁ * (p₂ / 2) ^ s₂ * ((1 - p₁) / 2) ^ A * ((1 - p₂) / 2) ^ D := by
        symm
        rw [div_pow, div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
          div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add]; ring
      rw [hprob_eq]
      exact (mul_le_mul_of_nonneg_right hmax_le (by positivity)).trans_eq (by ring)
    refine (tsum_le_tsum fun A ↦ tsum_le_tsum (hterm_le A)).trans ?_
    simp_rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (tsum_ennreal_multinomial_le hp₁ hp₂ M) zero_le).trans ?_
    have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have hg₁_nn : 0 ≤ g₁ k₁ := by dsimp [g₁]; positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hg₁_nn,
      ← ENNReal.ofReal_mul hC₀_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : (p₁ / 2) ^ s₁ * (p₂ / 2) ^ s₂ * (2 / (p₁ + p₂)) ^ (M + 1) =
        p ^ s₁ * (1 - p) ^ s₂ := by
      have hMs : M + 1 = s₁ + s₂ := by dsimp [M, s₁, s₂]; omega
      dsimp only [p]
      rw [hMs, pow_add (2 / (p₁ + p₂)) s₁ s₂, one_sub_rrTransProb hp₁ hp₂, rrTransProb_apply]
      simp only [div_pow]
      field_simp [(add_pos hp₁.1 hp₂.1).ne']
    have hpoly : ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) ≤
        (((2 * r + 1 : ℕ) : ℝ) ^ 3) * (((k₁ + 1 : ℕ) : ℝ) ^ 3) * (((k₂ + 1 : ℕ) : ℝ) ^ 3) := by
      set Y := (2 * r + 1) * (k₁ + 1)
      have hY1 : 1 ≤ Y := Nat.mul_pos (by omega) (by omega)
      have hYk₁ : 2 * r + 1 + k₁ ≤ Y := by dsimp [Y]; nlinarith
      have hM_le : M + 2 ≤ Y * (k₂ + 1) := by
        have : M + 2 = 2 * r + 1 + k₁ + k₂ := by dsimp [M]; omega
        nlinarith
      have hM1_le : M + 1 ≤ Y * (k₂ + 1) := by omega
      have hprod_nat : (M + 1) * (M + 1) * (M + 2) ≤
          (2 * r + 1) ^ 3 * (k₁ + 1) ^ 3 * (k₂ + 1) ^ 3 :=
        (Nat.mul_le_mul (Nat.mul_le_mul hM1_le hM1_le) hM_le).trans_eq (by dsimp [Y]; ring)
      exact_mod_cast hprod_nat
    have hv₁_sub : v₁ - 1 = r + α - 1 + k₁ := by dsimp [v₁]; omega
    have hv₂_sub : v₂ - 1 = r - α - 1 + k₂ := by dsimp [v₂]; omega
    refine (le_of_eq (show ((M + 1 : ℕ) : ℝ) * ((v₁ - 1).choose (r + α - 1) : ℝ) *
        ((v₂ - 1).choose (r - α - 1) : ℝ) * (p₁ / 2) ^ s₁ * (p₂ / 2) ^ s₂ *
        (((1 + p₂) / (p₁ + p₂)) * (2 / (p₁ + p₂)) *
          ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) * (2 / (p₁ + p₂)) ^ (M + 1)) =
      (((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ)) *
        (((1 + p₂) / (p₁ + p₂)) * (2 / (p₁ + p₂)) *
          ((r + α - 1 + k₁).choose (r + α - 1) : ℝ) * ((r - α - 1 + k₂).choose (r - α - 1) : ℝ) *
          ((p₁ / 2) ^ s₁ * (p₂ / 2) ^ s₂ * (2 / (p₁ + p₂)) ^ (M + 1))) by
      rw [hv₁_sub, hv₂_sub]; ring)).trans ?_
    rw [hexp]
    refine (mul_le_mul_of_nonneg_right hpoly (by positivity)).trans_eq ?_
    dsimp [C₀, g₁, g₂, s₁, s₂]; rw [pow_add p (r + α) k₂, pow_add (1 - p) (r - α) k₁]; ring
  refine (tsum_le_tsum fun k₁ ↦ tsum_le_tsum (hinner_bound k₁)).trans_lt ?_
  have hs_g₁ : Summable g₁ :=
    (summable_cube_succ_mul_choose_pow (r + α - 1) h1p_nn
      (by linarith [hp.1])).mul_right (p ^ (r + α))
  have hs_g₂ : Summable g₂ :=
    (summable_cube_succ_mul_choose_pow (r - α - 1) hp_nn hp.2).mul_right ((1 - p) ^ (r - α))
  have hrow_k₂ : ∀ k₁ : ℕ,
      (∑' k₂ : ℕ, ENNReal.ofReal C₀ * (ENNReal.ofReal (g₁ k₁) * ENNReal.ofReal (g₂ k₂))) =
        (ENNReal.ofReal C₀ * ENNReal.ofReal (g₁ k₁)) * ENNReal.ofReal (∑' k₂, g₂ k₂) := fun k₁ ↦ by
    simp_rw [← mul_assoc]
    rw [ENNReal.tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun k₂ ↦ by dsimp [g₂]; positivity) hs_g₂]
  simp_rw [hrow_k₂]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k₁ ↦ by dsimp [g₁]; positivity) hs_g₁]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top

private theorem lintegral_ofReal_nat_fiber {ι : Type*} [Countable ι] (μ : Measure OuterSample)
    [IsFiniteMeasure μ] {f : OuterSample → ℕ} {g : OuterSample → ι}
    (hg : ∀ i, MeasurableSet {ω | g ω = i}) (val : ι → ℕ) (hfg : ∀ ω, f ω = val (g ω)) :
    ∫⁻ ω, ENNReal.ofReal (f ω : ℝ) ∂μ =
      ∑' i : ι, ENNReal.ofReal ((val i : ℝ) * μ.real {ω | g ω = i}) := by
  have hunion : (⋃ i : ι, {ω : OuterSample | g ω = i}) = Set.univ := by ext ω; simp
  have hd : Pairwise (Disjoint on fun i : ι ↦ {ω : OuterSample | g ω = i}) := by
    intro i₁ i₂ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [← setLIntegral_univ, ← hunion, lintegral_iUnion hg hd]
  refine tsum_congr fun i ↦ ?_
  rw [setLIntegral_congr_fun (hg i) fun ω hω ↦ by rw [hfg ω, Set.mem_ofPred_eq.mp hω],
    setLIntegral_const, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ofReal_measureReal (measure_ne_top _ _)]

private theorem integral_nat_fiber_of_lintegral_lt_top {ι : Type*} [Countable ι]
    (μ : Measure OuterSample) [IsFiniteMeasure μ] {f : OuterSample → ℕ} (hf : Measurable f)
    {g : OuterSample → ι} (hg : ∀ i, MeasurableSet {ω | g ω = i}) (val : ι → ℕ)
    (hfg : ∀ ω, f ω = val (g ω)) (hlt : (∫⁻ ω, ENNReal.ofReal (f ω : ℝ) ∂μ) < ⊤) :
    Summable (fun i : ι ↦ (val i : ℝ) * μ.real {ω | g ω = i}) ∧
      Integrable (fun ω ↦ (f ω : ℝ)) μ ∧
      ∫ ω, (f ω : ℝ) ∂μ = ∑' i : ι, (val i : ℝ) * μ.real {ω | g ω = i} := by
  have hlint := lintegral_ofReal_nat_fiber μ hg val hfg
  have hsum : Summable (fun i : ι ↦ (val i : ℝ) * μ.real {ω | g ω = i}) := by
    let F : ι → ℝ≥0 := fun i ↦ ⟨(val i : ℝ) * μ.real {ω | g ω = i},
      mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg⟩
    change Summable (fun i : ι ↦ (F i : ℝ))
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe,
      show (∑' i : ι, (F i : ℝ≥0∞)) =
        ∑' i : ι, ENNReal.ofReal ((val i : ℝ) * μ.real {ω | g ω = i}) from
        tsum_congr fun i ↦ (ENNReal.ofReal_eq_coe_nnreal (F i).2).symm, ← hlint]
    exact hlt.ne
  have hmeas_f : Measurable (fun ω ↦ (f ω : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hf
  have hint : Integrable (fun ω ↦ (f ω : ℝ)) μ :=
    ⟨hmeas_f.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).mpr
        hlt⟩
  have hofReal := (ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).trans
    (hlint.trans (ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) hsum).symm)
  have htoReal := congrArg ENNReal.toReal hofReal
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
      measureReal_nonneg)] at htoReal
  exact ⟨hsum, hint, htoReal⟩

private theorem integrable_and_integral_outerPairs_eq_tsum_prod {k : EstimatorKind}
    (hk : k = .rr ∨ k = .lrr) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    Integrable (fun ω ↦ (outerPairs r k.adjSuccesses ω : ℝ)) (outerMeasure k p₁ p₂) ∧
      ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) =
        ∑' u : ℕ × ℕ, ((max u.1 u.2 : ℕ) : ℝ) *
          (outerMeasure k p₁ p₂).real
            {ω | outerU₁ r k.adjSuccesses ω = u.1 ∧ outerU₂ r k.adjSuccesses ω = u.2} := by
  set α := k.adjSuccesses
  set μ := outerMeasure k p₁ p₂
  have hα_le : α ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 1 ≤ r + α := by omega
  have hr2 : 1 ≤ r - α := by omega
  have hg : ∀ u : ℕ × ℕ,
      MeasurableSet {ω : OuterSample | (outerU₁ r α ω, outerU₂ r α ω) = u} := fun u ↦ by
    rw [show {ω : OuterSample | (outerU₁ r α ω, outerU₂ r α ω) = u} =
      {ω | outerU₁ r α ω = u.1 ∧ outerU₂ r α ω = u.2} by ext ω; simp [Prod.ext_iff]]
    exact (measurable_outerU₁ hr1 hr2 (MeasurableSet.singleton u.1)).inter
      (measurable_outerU₂ hr1 hr2 (MeasurableSet.singleton u.2))
  have hsum : Summable (fun u : ℕ × ℕ ↦
      ((max u.1 u.2 : ℕ) : ℝ) * μ.real {ω | (outerU₁ r α ω, outerU₂ r α ω) = u}) := by
    refine (summable_max_mul_outerRRJointWeight hr hα_le hp₁ hp₂).congr fun u ↦ ?_
    simp only [Prod.ext_iff]; rw [← outerMeasure_real_u₁_u₂_rr hk hr hp₁ hp₂ u.1 u.2]
  have hlt : (∫⁻ ω, ENNReal.ofReal (outerPairs r α ω : ℝ) ∂μ) < ⊤ := by
    rw [lintegral_ofReal_nat_fiber μ hg (fun u ↦ max u.1 u.2) (fun ω ↦ outerPairs_def r α ω),
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) hsum]
    exact ENNReal.ofReal_lt_top
  obtain ⟨_, hint, heq⟩ := integral_nat_fiber_of_lintegral_lt_top μ
    (measurable_outerPairs hr1 hr2) hg (fun u ↦ max u.1 u.2) (fun ω ↦ outerPairs_def r α ω) hlt
  refine ⟨hint, heq.trans (tsum_congr fun u ↦ ?_)⟩
  simp only [Prod.ext_iff]

/-- Double infinite-series formula for the expected number of required sample pairs `E[U]` under
`outerMeasure k p₁ p₂` for relative-risk and log-relative-risk estimation (`r ≥ 2`). -/
theorem integral_outerPairs_eq_tsum_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) =
      ∑' i₁ : ℕ, ∑' i₂ : ℕ,
        (max (r + k.adjSuccesses + i₁) (r - k.adjSuccesses + i₂) : ℝ) *
          (outerMeasure k p₁ p₂).real
            {ω | outerU₁ r k.adjSuccesses ω = r + k.adjSuccesses + i₁ ∧
              outerU₂ r k.adjSuccesses ω = r - k.adjSuccesses + i₂} := by
  obtain ⟨_, hint_eq⟩ := integrable_and_integral_outerPairs_eq_tsum_prod hk hr hp₁ hp₂
  set α := k.adjSuccesses
  set μ := outerMeasure k p₁ p₂
  have hα_r : α ≤ r := by have := k.adjSuccesses_le_one; omega
  have hsum : Summable (fun u : ℕ × ℕ ↦
      ((max u.1 u.2 : ℕ) : ℝ) * μ.real {ω | outerU₁ r α ω = u.1 ∧ outerU₂ r α ω = u.2}) := by
    refine (summable_max_mul_outerRRJointWeight hr k.adjSuccesses_le_one hp₁ hp₂).congr fun u ↦ ?_
    rw [outerMeasure_real_u₁_u₂_rr hk hr hp₁ hp₂ u.1 u.2]
  rw [hint_eq, hsum.tsum_prod]
  change (∑' u₁ : ℕ, ∑' u₂ : ℕ,
      ((max u₁ u₂ : ℕ) : ℝ) * μ.real {ω | outerU₁ r α ω = u₁ ∧ outerU₂ r α ω = u₂}) = _
  rw [tsum_nat_shift_of_lt_zero (r + α) _ fun u₁ hu₁ ↦ by
    have h0 : ∀ u₂ : ℕ, ((max u₁ u₂ : ℕ) : ℝ) *
        μ.real {ω | outerU₁ r α ω = u₁ ∧ outerU₂ r α ω = u₂} = 0 := fun u₂ ↦ by
      rw [outerMeasure_real_u₁_u₂_rr hk hr hp₁ hp₂ u₁ u₂, outerRRJointWeight_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hu₁), mul_zero]
    rw [tsum_congr h0, tsum_zero]]
  refine tsum_congr fun i₁ ↦ ?_
  rw [tsum_nat_shift_of_lt_zero (r - α) _ fun u₂ hu₂ ↦ by
    rw [outerMeasure_real_u₁_u₂_rr hk hr hp₁ hp₂ (r + α + i₁) u₂, outerRRJointWeight_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hu₂), mul_zero]]
  refine tsum_congr fun i₂ ↦ ?_
  congr 1; simp only [Nat.cast_max, Nat.cast_add, Nat.cast_sub hα_r]

/-- Grouped single-series formula for the expected number of required sample pairs `E[U]` indexed
by `u = max u₁ u₂ ≥ r + α` for relative-risk and log-relative-risk estimation (`r ≥ 2`). -/
theorem integral_outerPairs_eq_tsum_max_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) =
      ∑' j : ℕ, ((r + k.adjSuccesses + j : ℕ) : ℝ) *
        ((∑ u₁ ∈ Finset.Icc (r + k.adjSuccesses) (r + k.adjSuccesses + j),
            (outerMeasure k p₁ p₂).real
              {ω | outerU₁ r k.adjSuccesses ω = u₁ ∧
                outerU₂ r k.adjSuccesses ω = r + k.adjSuccesses + j}) +
          (∑ u₂ ∈ Finset.Ico (r - k.adjSuccesses) (r + k.adjSuccesses + j),
            (outerMeasure k p₁ p₂).real
              {ω | outerU₁ r k.adjSuccesses ω = r + k.adjSuccesses + j ∧
                outerU₂ r k.adjSuccesses ω = u₂})) := by
  obtain ⟨hint, _⟩ := integrable_and_integral_outerPairs_eq_tsum_prod hk hr hp₁ hp₂
  set α := k.adjSuccesses
  set μ := outerMeasure k p₁ p₂
  have hr1 : 1 ≤ r + α := by have := k.adjSuccesses_le_one; omega
  have hr2 : 1 ≤ r - α := by have := k.adjSuccesses_le_one; omega
  have hlt : (∫⁻ ω, ENNReal.ofReal (outerPairs r α ω : ℝ) ∂μ) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).mp
      hint.hasFiniteIntegral
  obtain ⟨_, _, hint_eqB⟩ := integral_nat_fiber_of_lintegral_lt_top μ
    (measurable_outerPairs hr1 hr2)
    (fun u ↦ measurable_outerPairs hr1 hr2 (MeasurableSet.singleton u)) id (fun _ ↦ rfl) hlt
  let A : ℕ × ℕ → Set OuterSample := fun q ↦
    {ω | outerU₁ r α ω = q.1 ∧ outerU₂ r α ω = q.2}
  have hmA : ∀ q : ℕ × ℕ, MeasurableSet (A q) := fun q ↦
    (measurable_outerU₁ hr1 hr2 (MeasurableSet.singleton q.1)).inter
      (measurable_outerU₂ hr1 hr2 (MeasurableSet.singleton q.2))
  have hB_decomp : ∀ u : ℕ, μ.real {ω | outerPairs r α ω = u} =
      (∑ u₁ ∈ Finset.Iic u, μ.real (A (u₁, u))) +
        (∑ u₂ ∈ Finset.Iio u, μ.real (A (u, u₂))) := by
    intro u
    let T₁ : Finset (ℕ × ℕ) := Finset.Iic u ×ˢ {u}
    let T₂ : Finset (ℕ × ℕ) := {u} ×ˢ Finset.Iio u
    have hdisjT : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [T₁, T₂, Finset.mem_product, Finset.mem_singleton, Finset.mem_Iio] at h1 h2; omega
    have hset : {ω | outerPairs r α ω = u} = ⋃ q ∈ T₁ ∪ T₂, A q := by
      ext ω
      simp only [A, T₁, T₂, outerPairs_def, Set.mem_ofPred_eq, Set.mem_iUnion,
        Finset.mem_union, Finset.mem_product, Finset.mem_Iic, Finset.mem_singleton,
        Finset.mem_Iio, exists_prop]
      refine ⟨fun hmax ↦ ?_, fun ⟨⟨_, _⟩, hmem, rfl, rfl⟩ ↦ by
        rcases hmem with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> omega⟩
      rcases le_or_gt (outerU₂ r α ω) u with hle | hgt
      · rcases eq_or_lt_of_le hle with heq | hlt'
        · exact ⟨(outerU₁ r α ω, u), Or.inl ⟨by omega, rfl⟩, rfl, heq⟩
        · exact ⟨(u, outerU₂ r α ω), Or.inr ⟨rfl, hlt'⟩, by omega, rfl⟩
      · omega
    have hdT : Set.PairwiseDisjoint ((T₁ ∪ T₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) A := by
      intro a _ b _ hne; rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨h1a, h2a⟩ ⟨h1b, h2b⟩
      exact hne (Prod.ext (h1a.symm.trans h1b) (h2a.symm.trans h2b))
    rw [hset, measureReal_biUnion_finset hdT (fun q _ ↦ hmA q), Finset.sum_union hdisjT]
    simp only [T₁, T₂, Finset.sum_product, Finset.sum_singleton]
  rw [hint_eqB, tsum_nat_shift_of_lt_zero (r + α) _ fun u hu ↦ by
    dsimp only [id]; rw [hB_decomp u]
    have h1 : ∑ u₁ ∈ Finset.Iic u, μ.real (A (u₁, u)) = 0 := Finset.sum_eq_zero fun u₁ hu₁ ↦ by
      have hu₁_lt : u₁ < r + α := (Finset.mem_Iic.mp hu₁).trans_lt hu
      change μ.real {ω | outerU₁ r α ω = u₁ ∧ outerU₂ r α ω = u} = 0
      rw [outerMeasure_real_u₁_u₂_rr hk hr hp₁ hp₂ u₁ u, outerRRJointWeight_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hu₁_lt)]
    have h2 : ∑ u₂ ∈ Finset.Iio u, μ.real (A (u, u₂)) = 0 := Finset.sum_eq_zero fun u₂ _ ↦ by
      change μ.real {ω | outerU₁ r α ω = u ∧ outerU₂ r α ω = u₂} = 0
      rw [outerMeasure_real_u₁_u₂_rr hk hr hp₁ hp₂ u u₂, outerRRJointWeight_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hu)]
    rw [h1, h2, add_zero, mul_zero]]
  refine tsum_congr fun j ↦ ?_
  dsimp only [id]; rw [hB_decomp (r + α + j)]
  congr 2
  · symm
    refine Finset.sum_subset (fun u₁ hu₁ ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hu₁).2)
      fun u₁ hu₁ hnot ↦ ?_
    have hu₁_lt : u₁ < r + α := by
      have := Finset.mem_Iic.mp hu₁; simp only [Finset.mem_Icc] at hnot; omega
    change μ.real {ω | outerU₁ r α ω = u₁ ∧ outerU₂ r α ω = r + α + j} = 0
    rw [outerMeasure_real_u₁_u₂_rr hk hr hp₁ hp₂ u₁ (r + α + j), outerRRJointWeight_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hu₁_lt)]
  · symm
    refine Finset.sum_subset (fun u₂ hu₂ ↦ Finset.mem_Iio.mpr (Finset.mem_Ico.mp hu₂).2)
      fun u₂ hu₂ hnot ↦ ?_
    have hu₂_lt : u₂ < r - α := by
      have := Finset.mem_Iio.mp hu₂; simp only [Finset.mem_Ico] at hnot; omega
    change μ.real {ω | outerU₁ r α ω = r + α + j ∧ outerU₂ r α ω = u₂} = 0
    rw [outerMeasure_real_u₁_u₂_rr hk hr hp₁ hp₂ (r + α + j) u₂, outerRRJointWeight_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hu₂_lt)]

end Papers.arxiv_2604_04278

end
