module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spatial Muller's Ratchet: Sequence Space, Reaction Operators, and Model Regimes

Foundational $\ell_1(\mathbb{N}_0)$ measurability and Bochner integration bridges, non-local
reaction operators $F$ and $F^*$, standing fitness/polynomial/initial-profile assumptions, and
monostable and Fisher–KPP reaction regimes for the deterministic spatial Muller's ratchet
(`arXiv:2607.12864`).

## Main declarations

* `IsNonnegSeq`, `summable_abs_lp_one`, `norm_lp_one_eq_tsum_abs`,
  `stronglyMeasurable_lp_one_iff`, `integral_lp_one_apply`: non-negative cone $\ell_1^+$ and
  coordinatewise characterization of $\ell_1$ norms, Bochner measurability, and integration on
  `ℓ¹(ℕ, ℝ)`.
* `reactionTermCoord`, `reactionTerm`, `tracerReactionTermCoord`, `tracerReactionTerm`:
  reaction operators $F : \ell_1 \to \ell_1$ and $F^* : \ell_1 \times \ell_1 \to \ell_1$, together
  with elementary $\ell_1$ and partial-sum bounds.
* `IsFitnessSeq`, `IsBirthDeathPolyPair`, `IsInitialProfile`, `IsMonostableReaction`,
  `IsFisherKPPReaction`, `IsControlledInitialProfile`, `IsTracerInitialPair`: standing model,
  initial-condition, monostable, Fisher–KPP, and tracer assumptions.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_reaction_term_PDE}`: `reactionTermCoord`, `reactionTerm`.
  * `\label{Paper02_assumption_fitness_sequence}`: `IsFitnessSeq`.
  * `\label{Paper02_assumption_polynomials}`: `IsBirthDeathPolyPair`.
  * `\label{Paper02_assumption_initial_condition}`: `IsInitialProfile`.
  * `\label{Paper02_assumption_monostable_condition}`,
    `\label{Paper02_fisher_kpp_condition_muller_ratchet}`: `IsMonostableReaction`,
    `IsFisherKPPReaction`.
  * `\label{Paper02_assumption_initial_condition_modified}`: `IsControlledInitialProfile`.
  * `\label{Paper02_assumption_initial_condition_labelled_particles}`: `IsTracerInitialPair`.
  * `\label{Paper02_reaction_term_PDE_labelled}`: `tracerReactionTermCoord`, `tracerReactionTerm`.
  * `\label{Paper02_trivial_ell_1_bound_reaction_term}`,
    `\label{Paper02_trivial_ell_1_bound_reaction_term_ii}`: `norm_reactionTerm_le`,
    `sum_reactionTerm_le_mul_sub`, `sum_reactionTerm_le_sSup`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

/-! ### 1. Sequence Space $\ell_1(\mathbb{N}_0)$ and Bochner Measurability Bridges -/

/-- Non-negative cone $\ell_1^+$ inside the canonical sequence space `ℓ¹(ℕ, ℝ)`. -/
def IsNonnegSeq (v : ℓ¹(ℕ, ℝ)) : Prop :=
  ∀ k : ℕ, 0 ≤ v k

lemma isNonnegSeq_def (v : ℓ¹(ℕ, ℝ)) : IsNonnegSeq v = ∀ k : ℕ, 0 ≤ v k := rfl

@[simp, grind =]
lemma isNonnegSeq_iff {v : ℓ¹(ℕ, ℝ)} : IsNonnegSeq v ↔ ∀ k : ℕ, 0 ≤ v k := Iff.rfl

lemma isNonnegSeq_zero : IsNonnegSeq 0 := fun _ ↦ le_rfl

lemma IsNonnegSeq.add {u v : ℓ¹(ℕ, ℝ)} (hu : IsNonnegSeq u) (hv : IsNonnegSeq v) :
    IsNonnegSeq (u + v) := fun k ↦ add_nonneg (hu k) (hv k)

lemma IsNonnegSeq.smul {c : ℝ} (hc : 0 ≤ c) {v : ℓ¹(ℕ, ℝ)} (hv : IsNonnegSeq v) :
    IsNonnegSeq (c • v) := fun k ↦ mul_nonneg hc (hv k)

/-- Every element of `ℓ¹(ℕ, ℝ)` has absolutely summable coordinates. -/
theorem summable_abs_lp_one (v : ℓ¹(ℕ, ℝ)) : Summable (fun k : ℕ ↦ |v k|) := by
  simpa [Real.norm_eq_abs] using (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)

/-- Every element of `ℓ¹(ℕ, ℝ)` has summable coordinates. -/
theorem summable_lp_one (v : ℓ¹(ℕ, ℝ)) : Summable (fun k : ℕ ↦ v k) :=
  (summable_abs_lp_one v).of_abs

/-- Norm identity `‖v‖ = ∑' k, |v k|` on `ℓ¹(ℕ, ℝ)`. -/
theorem norm_lp_one_eq_tsum_abs (v : ℓ¹(ℕ, ℝ)) : ‖v‖ = ∑' k : ℕ, |v k| := by
  simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow (by norm_num) v

/-- For `v ∈ ℓ₁⁺`, `‖v‖ = ∑' k, v k`. -/
theorem IsNonnegSeq.norm_eq_tsum {v : ℓ¹(ℕ, ℝ)} (hv : IsNonnegSeq v) :
    ‖v‖ = ∑' k : ℕ, v k := by
  rw [norm_lp_one_eq_tsum_abs]
  exact tsum_congr fun k ↦ abs_of_nonneg (hv k)

/-- Coordinatewise bound `|v k| ≤ ‖v‖` on `ℓ¹(ℕ, ℝ)`. -/
theorem abs_apply_le_norm_lp_one (v : ℓ¹(ℕ, ℝ)) (k : ℕ) : |v k| ≤ ‖v‖ := by
  rw [norm_lp_one_eq_tsum_abs]
  exact (summable_abs_lp_one v).le_tsum k fun j _ ↦ abs_nonneg (v j)

/-- Coordinatewise upper bound `v k ≤ ‖v‖` on `ℓ¹(ℕ, ℝ)`. -/
theorem apply_le_norm_lp_one (v : ℓ¹(ℕ, ℝ)) (k : ℕ) : v k ≤ ‖v‖ :=
  (le_abs_self (v k)).trans (abs_apply_le_norm_lp_one v k)

/-- Partial-sum convergence of finite truncations in `ℓ¹(ℕ, ℝ)`. -/
theorem tendsto_finset_range_single_lp_one (v : ℓ¹(ℕ, ℝ)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, lp.single 1 k (v k)) atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, |v (k + n)|) atTop (𝓝 0) := by
    have h1 := (summable_abs_lp_one v).hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun n : ℕ ↦ (∑' k : ℕ, |v k|) - ∑ k ∈ Finset.range n, |v k|)
        atTop (𝓝 ((∑' k : ℕ, |v k|) - ∑' k : ℕ, |v k|)) := tendsto_const_nhds.sub h1
    rw [sub_self] at h2
    refine h2.congr fun n ↦ ?_
    linarith [(summable_abs_lp_one v).sum_add_tsum_nat_add n]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_lp_one_eq_tsum_abs]
  have hcoord (k : ℕ) :
      |(v - ∑ j ∈ Finset.range n, lp.single 1 j (v j)) k| =
        if n ≤ k then |v k| else 0 := by
    have hsub : (v - ∑ j ∈ Finset.range n, lp.single 1 j (v j)) k =
        v k - ∑ j ∈ Finset.range n, (lp.single 1 j (v j) : ℕ → ℝ) k := by
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply]
    have hsum : (∑ j ∈ Finset.range n, (lp.single 1 j (v j) : ℕ → ℝ) k) =
        if k < n then v k else 0 := by
      simp only [lp.single_apply]
      split_ifs with hkn
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp [Ne.symm hjk]
        · intro hk
          exact absurd (Finset.mem_range.mpr hkn) hk
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hkj : k ≠ j := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hkn))
        simp [hkj]
    rw [hsub, hsum]
    by_cases hnk : n ≤ k
    · have hklt : ¬ k < n := not_lt.mpr hnk
      simp [hnk, hklt]
    · have hklt : k < n := not_le.mp hnk
      simp [hnk, hklt]
  have heq : (∑' k : ℕ, |(v - ∑ j ∈ Finset.range n, lp.single 1 j (v j)) k|) =
      ∑' k : ℕ, |v (k + n)| := by
    rw [tsum_congr hcoord]
    have hsplit := (Summable.of_nonneg_of_le
      (g := fun k ↦ if n ≤ k then |v k| else 0)
      (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _])
      (summable_abs_lp_one v)).sum_add_tsum_nat_add n
    have hzero : (∑ k ∈ Finset.range n, if n ≤ k then |v k| else (0 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hnk : ¬ n ≤ k := not_le.mpr (Finset.mem_range.mp hk)
      simp [hnk]
    have hshift : (∑' k : ℕ, if n ≤ k + n then |v (k + n)| else 0) = ∑' k : ℕ, |v (k + n)| :=
      tsum_congr fun k ↦ by simp [Nat.le_add_left n k]
    linarith
  rw [heq]
  have hd := hN n hn
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦ abs_nonneg _)] at hd

/-- Bochner measurability into `ℓ¹(ℕ, ℝ)` is equivalent to coordinatewise measurability
(Section 5 of `arXiv:2607.12864`). -/
theorem stronglyMeasurable_lp_one_iff {α : Type*} [MeasurableSpace α] {g : α → ℓ¹(ℕ, ℝ)} :
    StronglyMeasurable g ↔ ∀ k : ℕ, Measurable (fun x ↦ g x k) := by
  constructor
  · intro hg k
    exact ((lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := 1) k).continuous.comp_stronglyMeasurable
      hg).measurable
  · intro hg
    refine stronglyMeasurable_of_tendsto atTop (f := fun n x ↦
      ∑ k ∈ Finset.range n, lp.single 1 k (g x k)) (fun n ↦ ?_) ?_
    · induction n with
      | zero => simpa using stronglyMeasurable_const
      | succ n ih =>
        simp only [Finset.sum_range_succ]
        refine ih.add ?_
        have hlin : (fun x ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (g x n)) =
            fun x ↦ (g x n) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ) := by
          ext x j
          by_cases hjn : j = n <;> simp [lp.single_apply, hjn]
        rw [hlin]
        exact (hg n).stronglyMeasurable.smul_const _
    · rw [tendsto_pi_nhds]
      exact fun x ↦ tendsto_finset_range_single_lp_one (g x)

/-- Coordinate evaluation commutes with Bochner integration on `ℓ¹(ℕ, ℝ)`. -/
theorem integral_lp_one_apply {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℓ¹(ℕ, ℝ)} (hg : Integrable g ν) (k : ℕ) :
    (∫ x, g x ∂ν) k = ∫ x, g x k ∂ν :=
  ((lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := 1) k).integral_comp_comm hg).symm

/-- Integrating a non-negative `ℓ¹(ℕ, ℝ)`-valued map preserves `IsNonnegSeq`. -/
theorem isNonnegSeq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℓ¹(ℕ, ℝ)} (hg : Integrable g ν) (hnn : ∀ᵐ x ∂ν, IsNonnegSeq (g x)) :
    IsNonnegSeq (∫ x, g x ∂ν) := by
  intro k
  rw [integral_lp_one_apply hg k]
  exact integral_nonneg_of_ae (hnn.mono fun x hx ↦ hx k)

/-! ### 2. Reaction Operators and Model Assumptions (Section 2) -/

/-- Coordinate $k$ of the spatial Muller's ratchet reaction term $F_k(v)$
(`\label{Paper02_reaction_term_PDE}`). -/
def reactionTermCoord (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (v : ℓ¹(ℕ, ℝ)) (k : ℕ) : ℝ :=
  qPos.eval ‖v‖ * (s k * (1 - μ) * v k + (if 1 ≤ k then s (k - 1) * μ * v (k - 1) else 0)) -
    qNeg.eval ‖v‖ * v k

lemma reactionTermCoord_def (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (v : ℓ¹(ℕ, ℝ)) (k : ℕ) :
    reactionTermCoord s qPos qNeg μ v k =
      qPos.eval ‖v‖ * (s k * (1 - μ) * v k + (if 1 ≤ k then s (k - 1) * μ * v (k - 1) else 0)) -
        qNeg.eval ‖v‖ * v k := rfl

private lemma memℓp_reactionTermCoord_of_bdd {s : ℕ → ℝ} {C : ℝ} (hs : ∀ k, |s k| ≤ C)
    (qPos qNeg : Polynomial ℝ) (μ : ℝ) (u v : ℓ¹(ℕ, ℝ)) :
    Memℓp (fun k : ℕ ↦
      qPos.eval ‖u‖ * (s k * (1 - μ) * v k + (if 1 ≤ k then s (k - 1) * μ * v (k - 1) else 0)) -
        qNeg.eval ‖u‖ * v k) 1 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h1 : Summable (fun k : ℕ ↦ |qPos.eval ‖u‖| * (C * |1 - μ| * |v k|)) :=
    ((summable_abs_lp_one v).mul_left (C * |1 - μ|)).mul_left |qPos.eval ‖u‖|
  have hshift : Summable (fun k : ℕ ↦ if 1 ≤ k then |v (k - 1)| else 0) := by
    rw [← summable_nat_add_iff 1]
    simpa using summable_abs_lp_one v
  have h2 : Summable (fun k : ℕ ↦
      |qPos.eval ‖u‖| * (C * |μ| * (if 1 ≤ k then |v (k - 1)| else 0))) :=
    (hshift.mul_left (C * |μ|)).mul_left |qPos.eval ‖u‖|
  have h3 : Summable (fun k : ℕ ↦ |qNeg.eval ‖u‖| * |v k|) :=
    (summable_abs_lp_one v).mul_left |qNeg.eval ‖u‖|
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) ((h1.add h2).add h3)
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  have htr1 := abs_sub (qPos.eval ‖u‖ *
    (s k * (1 - μ) * v k + (if 1 ≤ k then s (k - 1) * μ * v (k - 1) else 0)))
    (qNeg.eval ‖u‖ * v k)
  have htr2 : |qPos.eval ‖u‖ *
      (s k * (1 - μ) * v k + (if 1 ≤ k then s (k - 1) * μ * v (k - 1) else 0))| ≤
      |qPos.eval ‖u‖| * (C * |1 - μ| * |v k|) +
        |qPos.eval ‖u‖| * (C * |μ| * (if 1 ≤ k then |v (k - 1)| else 0)) := by
    rw [abs_mul, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hs k) (abs_nonneg _)) (abs_nonneg _)
    · split_ifs with hk
      · rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hs (k - 1)) (abs_nonneg _)) (abs_nonneg _)
      · simp
  exact htr1.trans (add_le_add htr2 (abs_mul (qNeg.eval ‖u‖) (v k)).le)

/-- Reaction operator $F : \ell_1 \to \ell_1$ of the spatial Muller's ratchet PDE system
(`\label{Paper02_reaction_term_PDE}`). -/
def reactionTerm (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ) (v : ℓ¹(ℕ, ℝ)) : ℓ¹(ℕ, ℝ) :=
  let := Classical.dec (Memℓp (reactionTermCoord s qPos qNeg μ v) 1)
  if h : Memℓp (reactionTermCoord s qPos qNeg μ v) 1 then ⟨reactionTermCoord s qPos qNeg μ v, h⟩
  else 0

/-- Coordinate $k$ of the tracer reaction term $F^*_k(u, u^*)$
(`\label{Paper02_reaction_term_PDE_labelled}`). -/
def tracerReactionTermCoord (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (u uStar : ℓ¹(ℕ, ℝ)) (k : ℕ) : ℝ :=
  qPos.eval ‖u‖ *
      (s k * (1 - μ) * uStar k + (if 1 ≤ k then s (k - 1) * μ * uStar (k - 1) else 0)) -
    qNeg.eval ‖u‖ * uStar k

lemma tracerReactionTermCoord_def (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (u uStar : ℓ¹(ℕ, ℝ)) (k : ℕ) :
    tracerReactionTermCoord s qPos qNeg μ u uStar k =
      qPos.eval ‖u‖ *
          (s k * (1 - μ) * uStar k + (if 1 ≤ k then s (k - 1) * μ * uStar (k - 1) else 0)) -
        qNeg.eval ‖u‖ * uStar k := rfl

/-- Tracer reaction operator $F^* : \ell_1 \times \ell_1 \to \ell_1$
(`\label{Paper02_reaction_term_PDE_labelled}`). -/
def tracerReactionTerm (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (u uStar : ℓ¹(ℕ, ℝ)) : ℓ¹(ℕ, ℝ) :=
  let := Classical.dec (Memℓp (tracerReactionTermCoord s qPos qNeg μ u uStar) 1)
  if h : Memℓp (tracerReactionTermCoord s qPos qNeg μ u uStar) 1 then
    ⟨tracerReactionTermCoord s qPos qNeg μ u uStar, h⟩
  else 0

/-- **Assumption 1** (`\label{Paper02_assumption_fitness_sequence}`): fitness sequence $(s_k)$
satisfying $s_0 = 1$, $s_k \ge 0$, $s_k \ge s_{k+1}$, and $\lim_{k \to \infty} s_k = 0$. -/
structure IsFitnessSeq (s : ℕ → ℝ) : Prop where
  /-- Normalization $s_0 = 1$. -/
  zero_eq : s 0 = 1
  /-- Non-negativity $s_k \ge 0$. -/
  nonneg : ∀ k : ℕ, 0 ≤ s k
  /-- Monotonicity $s_k \ge s_{k+1}$. -/
  antitone : Antitone s
  /-- Vanishing fitness at infinitely many mutations $\lim_{k \to \infty} s_k = 0$. -/
  tendsto_zero : Tendsto s atTop (𝓝 0)

@[simp, grind =]
lemma isFitnessSeq_iff {s : ℕ → ℝ} :
    IsFitnessSeq s ↔
      s 0 = 1 ∧ (∀ k : ℕ, 0 ≤ s k) ∧ Antitone s ∧ Tendsto s atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

theorem IsFitnessSeq.le_one {s : ℕ → ℝ} (hs : IsFitnessSeq s) (k : ℕ) : s k ≤ 1 :=
  hs.zero_eq ▸ hs.antitone (Nat.zero_le k)

theorem IsFitnessSeq.abs_le_one {s : ℕ → ℝ} (hs : IsFitnessSeq s) (k : ℕ) : |s k| ≤ 1 := by
  rw [abs_of_nonneg (hs.nonneg k)]
  exact hs.le_one k

@[simp, grind =]
theorem reactionTerm_apply {s : ℕ → ℝ} (hs : IsFitnessSeq s) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (v : ℓ¹(ℕ, ℝ)) (k : ℕ) :
    reactionTerm s qPos qNeg μ v k = reactionTermCoord s qPos qNeg μ v k := by
  have hm : Memℓp (reactionTermCoord s qPos qNeg μ v) 1 :=
    memℓp_reactionTermCoord_of_bdd hs.abs_le_one qPos qNeg μ v v
  classical
  simp [reactionTerm, hm]

@[simp, grind =]
theorem tracerReactionTerm_apply {s : ℕ → ℝ} (hs : IsFitnessSeq s) (qPos qNeg : Polynomial ℝ)
    (μ : ℝ) (u uStar : ℓ¹(ℕ, ℝ)) (k : ℕ) :
    tracerReactionTerm s qPos qNeg μ u uStar k =
      tracerReactionTermCoord s qPos qNeg μ u uStar k := by
  have hm : Memℓp (tracerReactionTermCoord s qPos qNeg μ u uStar) 1 :=
    memℓp_reactionTermCoord_of_bdd hs.abs_le_one qPos qNeg μ u uStar
  classical
  simp [tracerReactionTerm, hm]

private lemma eval_neg_atTop_of_leadingCoeff_neg {P : Polynomial ℝ}
    (hd : 1 ≤ P.natDegree) (hlc : P.leadingCoeff < 0) :
    ∀ᶠ u : ℝ in atTop, P.eval u < 0 := by
  let d := P.natDegree
  let c := -P.leadingCoeff
  have hc : 0 < c := neg_pos.mpr hlc
  let S : ℝ := ∑ i ∈ Finset.range d, |P.coeff i|
  refine eventually_atTop.mpr ⟨max 1 ((S + 1) / c), fun u hu ↦ ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have huc : S + 1 ≤ u * c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hu)
  have heval : P.eval u =
      (∑ i ∈ Finset.range d, P.coeff i * u ^ i) + P.leadingCoeff * u ^ d := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
  have hsum_le : ∑ i ∈ Finset.range d, P.coeff i * u ^ i ≤ S * u ^ (d - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hid : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi
      omega
    calc P.coeff i * u ^ i
        ≤ |P.coeff i| * u ^ i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) i)
      _ ≤ |P.coeff i| * u ^ (d - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 hid) (abs_nonneg _)
  have hpow : u ^ d = u ^ (d - 1) * u := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  have hpow_pos : 0 < u ^ (d - 1) := by
    have : 1 ≤ u ^ (d - 1) := one_le_pow₀ hu1
    linarith
  have hlc_eq : P.leadingCoeff = -c := by simp [c]
  rw [heval, hpow, hlc_eq]
  have hstep : S * u ^ (d - 1) + -c * (u ^ (d - 1) * u) = u ^ (d - 1) * (S - u * c) := by ring
  have hneg : u ^ (d - 1) * (S - u * c) ≤ u ^ (d - 1) * (-1) :=
    mul_le_mul_of_nonneg_left (by linarith) hpow_pos.le
  linarith

/-- **Assumption 2** (`\label{Paper02_assumption_polynomials}`): birth and death polynomials
$q_+, q_- : [0, \infty) \to [0, \infty)$ with $0 \le \deg q_+ < \deg q_-$. -/
structure IsBirthDeathPolyPair (qPos qNeg : Polynomial ℝ) : Prop where
  /-- Non-negative birth rate on $[0, \infty)$. -/
  eval_nonneg_pos : ∀ u : ℝ, 0 ≤ u → 0 ≤ qPos.eval u
  /-- Non-negative death rate on $[0, \infty)$. -/
  eval_nonneg_neg : ∀ u : ℝ, 0 ≤ u → 0 ≤ qNeg.eval u
  /-- Non-zero polynomial $0 \le \deg q_+$. -/
  zero_le_degree_pos : (0 : WithBot ℕ) ≤ qPos.degree
  /-- Local regulation $\deg q_+ < \deg q_-$. -/
  degree_lt : qPos.degree < qNeg.degree

@[simp, grind =]
lemma isBirthDeathPolyPair_iff {qPos qNeg : Polynomial ℝ} :
    IsBirthDeathPolyPair qPos qNeg ↔
      (∀ u : ℝ, 0 ≤ u → 0 ≤ qPos.eval u) ∧ (∀ u : ℝ, 0 ≤ u → 0 ≤ qNeg.eval u) ∧
        (0 : WithBot ℕ) ≤ qPos.degree ∧ qPos.degree < qNeg.degree :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

theorem IsBirthDeathPolyPair.qPos_ne_zero {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) : qPos ≠ 0 := by
  intro h0; subst h0; exact absurd hq.zero_le_degree_pos (by simp)

theorem IsBirthDeathPolyPair.qNeg_ne_zero {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) : qNeg ≠ 0 := by
  intro h0; subst h0
  exact absurd (hq.zero_le_degree_pos.trans_lt hq.degree_lt) (by simp)

theorem IsBirthDeathPolyPair.natDegree_lt {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) : qPos.natDegree < qNeg.natDegree :=
  Polynomial.natDegree_lt_natDegree hq.qPos_ne_zero hq.degree_lt

theorem IsBirthDeathPolyPair.one_le_natDegree_neg {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) : 1 ≤ qNeg.natDegree :=
  Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hq.natDegree_lt)

/-- Leading coefficient of $q_-$ is strictly positive (`main.tex` after Assumption 2). -/
theorem IsBirthDeathPolyPair.leadingCoeff_neg_pos {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) : 0 < qNeg.leadingCoeff := by
  by_contra hle
  push Not at hle
  have hlt : qNeg.leadingCoeff < 0 :=
    lt_of_le_of_ne hle (Polynomial.leadingCoeff_ne_zero.mpr hq.qNeg_ne_zero)
  have htend := eval_neg_atTop_of_leadingCoeff_neg hq.one_le_natDegree_neg hlt
  obtain ⟨u, hu1, hu2⟩ := ((eventually_ge_atTop (0 : ℝ)).and htend).exists
  linarith [hq.eval_nonneg_neg u hu1]

/-- Leading coefficient of $q_+$ is strictly positive (`main.tex` after Assumption 2). -/
theorem IsBirthDeathPolyPair.leadingCoeff_pos_pos {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) : 0 < qPos.leadingCoeff := by
  rcases Nat.eq_zero_or_pos qPos.natDegree with hd0 | hdpos
  · have h0 : qPos.leadingCoeff = qPos.eval 0 := by
      rw [Polynomial.eval_eq_sum_range, hd0, Finset.sum_range_one, pow_zero, mul_one,
        Polynomial.leadingCoeff, hd0]
    exact lt_of_le_of_ne (h0 ▸ hq.eval_nonneg_pos 0 le_rfl)
      (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hq.qPos_ne_zero))
  · by_contra hle
    push Not at hle
    have hlt : qPos.leadingCoeff < 0 :=
      lt_of_le_of_ne hle (Polynomial.leadingCoeff_ne_zero.mpr hq.qPos_ne_zero)
    have htend := eval_neg_atTop_of_leadingCoeff_neg hdpos hlt
    obtain ⟨u, hu1, hu2⟩ := ((eventually_ge_atTop (0 : ℝ)).and htend).exists
    linarith [hq.eval_nonneg_pos u hu1]

/-- For $q_+, q_-$ satisfying Assumption 2, $U \mapsto U (q_+(U) - q_-(U))$ is bounded above on
$[0, \infty)$ (`main.tex` line 747). -/
theorem IsBirthDeathPolyPair.bddAbove_mul_sub {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) :
    BddAbove ((fun u : ℝ ↦ u * (qPos.eval u - qNeg.eval u)) '' Ici 0) := by
  let D : Polynomial ℝ := qPos - qNeg
  have hdeg : D.degree = qNeg.degree := by
    dsimp [D]
    rw [sub_eq_add_neg, Polynomial.degree_add_eq_right_of_degree_lt]
    · exact Polynomial.degree_neg qNeg
    · rw [Polynomial.degree_neg]
      exact hq.degree_lt
  have hnat : 1 ≤ D.natDegree := by
    have h1 : D.natDegree = qNeg.natDegree := Polynomial.natDegree_eq_of_degree_eq hdeg
    exact h1 ▸ hq.one_le_natDegree_neg
  have hlc : D.leadingCoeff < 0 := by
    have h1 : D.leadingCoeff = -qNeg.leadingCoeff := by
      dsimp [D]
      rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt]
      · exact Polynomial.leadingCoeff_neg qNeg
      · rw [Polynomial.degree_neg]
        exact hq.degree_lt
    linarith [hq.leadingCoeff_neg_pos]
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eval_neg_atTop_of_leadingCoeff_neg hnat hlc)
  let R' := max R 0
  have hK : IsCompact ((fun u : ℝ ↦ u * (qPos.eval u - qNeg.eval u)) '' Icc 0 R') :=
    isCompact_Icc.image (continuous_id.mul (qPos.continuous.sub qNeg.continuous))
  obtain ⟨M, hM⟩ := hK.bddAbove
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  by_cases huR : u ≤ R'
  · exact (hM ⟨u, ⟨hu, huR⟩, rfl⟩).trans (le_max_left M 0)
  · push Not at huR
    have hRu : R ≤ u := (le_max_left R 0).trans huR.le
    have hDeval : qPos.eval u - qNeg.eval u < 0 := by
      simpa [D, Polynomial.eval_sub] using hR u hRu
    have hnonpos : u * (qPos.eval u - qNeg.eval u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu hDeval.le
    exact hnonpos.trans (le_max_right M 0)

/-- Elementary $\ell_1$ bound $\|F(z)\|_{\ell_1} \le \|z\|_{\ell_1}(q_+(\|z\|_{\ell_1}) +
q_-(\|z\|_{\ell_1}))$ for $z \in \ell_1^+$ (`\label{Paper02_trivial_ell_1_bound_reaction_term}`). -/
theorem norm_reactionTerm_le {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {z : ℓ¹(ℕ, ℝ)} (hz : IsNonnegSeq z) :
    ‖reactionTerm s qPos qNeg μ z‖ ≤ ‖z‖ * (qPos.eval ‖z‖ + qNeg.eval ‖z‖) := by
  rw [norm_lp_one_eq_tsum_abs]
  have hqp : 0 ≤ qPos.eval ‖z‖ := hq.eval_nonneg_pos ‖z‖ (norm_nonneg z)
  have hqn : 0 ≤ qNeg.eval ‖z‖ := hq.eval_nonneg_neg ‖z‖ (norm_nonneg z)
  have h1m : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
  have hsum_z : Summable (fun k : ℕ ↦ z k) := summable_lp_one z
  have hsum_shift : Summable (fun k : ℕ ↦ if 1 ≤ k then z (k - 1) else 0) := by
    rw [← summable_nat_add_iff 1]
    simpa using hsum_z
  have htsum_shift : (∑' k : ℕ, if 1 ≤ k then z (k - 1) else 0) = ‖z‖ := by
    have hsplit := hsum_shift.sum_add_tsum_nat_add 1
    have h0 : (∑ k ∈ Finset.range 1, if 1 ≤ k then z (k - 1) else (0 : ℝ)) = 0 := by simp
    have h1 : (∑' k : ℕ, if 1 ≤ k + 1 then z (k + 1 - 1) else 0) = ‖z‖ := by
      rw [hz.norm_eq_tsum]
      exact tsum_congr fun k ↦ by simp
    linarith
  let maj : ℕ → ℝ := fun k ↦
    qPos.eval ‖z‖ * ((1 - μ) * z k + μ * (if 1 ≤ k then z (k - 1) else 0)) +
      qNeg.eval ‖z‖ * z k
  have hmaj_sum : Summable maj :=
    (((hsum_z.mul_left (1 - μ)).add (hsum_shift.mul_left μ)).mul_left (qPos.eval ‖z‖)).add
      (hsum_z.mul_left (qNeg.eval ‖z‖))
  have hle (k : ℕ) : |reactionTerm s qPos qNeg μ z k| ≤ maj k := by
    rw [reactionTerm_apply hs, reactionTermCoord_def]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · have hterm_nn :
          0 ≤ s k * (1 - μ) * z k + (if 1 ≤ k then s (k - 1) * μ * z (k - 1) else 0) := by
        refine add_nonneg (mul_nonneg (mul_nonneg (hs.nonneg k) h1m) (hz k)) ?_
        split_ifs with hk
        · exact mul_nonneg (mul_nonneg (hs.nonneg _) hμ.1) (hz _)
        · exact le_rfl
      rw [abs_of_nonneg (mul_nonneg hqp hterm_nn)]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hqp
      · calc s k * (1 - μ) * z k
            ≤ 1 * (1 - μ) * z k :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs.le_one k) h1m) (hz k)
          _ = (1 - μ) * z k := by ring
      · split_ifs with hk
        · calc s (k - 1) * μ * z (k - 1)
              ≤ 1 * μ * z (k - 1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hs.le_one _) hμ.1) (hz _)
            _ = μ * z (k - 1) := by ring
        · simp
    · rw [abs_of_nonneg (mul_nonneg hqn (hz k))]
  calc (∑' k : ℕ, |reactionTerm s qPos qNeg μ z k|)
      ≤ ∑' k : ℕ, maj k :=
        (summable_abs_lp_one _).tsum_le_tsum hle hmaj_sum
    _ = qPos.eval ‖z‖ * ((1 - μ) * (∑' k : ℕ, z k) +
          μ * (∑' k : ℕ, if 1 ≤ k then z (k - 1) else 0)) +
        qNeg.eval ‖z‖ * (∑' k : ℕ, z k) := by
      dsimp [maj]
      rw [Summable.tsum_add
        (((hsum_z.mul_left (1 - μ)).add (hsum_shift.mul_left μ)).mul_left (qPos.eval ‖z‖))
        (hsum_z.mul_left (qNeg.eval ‖z‖)),
        tsum_mul_left, Summable.tsum_add (hsum_z.mul_left (1 - μ)) (hsum_shift.mul_left μ),
        tsum_mul_left, tsum_mul_left, tsum_mul_left]
    _ = ‖z‖ * (qPos.eval ‖z‖ + qNeg.eval ‖z‖) := by
      rw [← hz.norm_eq_tsum, htsum_shift]
      ring

/-- Partial-sum telescoping upper bound $\sum_{k=0}^J F_k(z) \le \sum_{k=0}^J z_k (q_+(\|z\|) -
q_-(\|z\|))$ (`\label{Paper02_trivial_ell_1_bound_reaction_term_ii}`). -/
theorem sum_reactionTerm_le_mul_sub {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {z : ℓ¹(ℕ, ℝ)} (hz : IsNonnegSeq z) (J : ℕ) :
    (∑ k ∈ Finset.range (J + 1), reactionTerm s qPos qNeg μ z k) ≤
      (∑ k ∈ Finset.range (J + 1), z k) * (qPos.eval ‖z‖ - qNeg.eval ‖z‖) := by
  have hqp : 0 ≤ qPos.eval ‖z‖ := hq.eval_nonneg_pos ‖z‖ (norm_nonneg z)
  have h1m : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
  have hcoord (k : ℕ) :
      reactionTerm s qPos qNeg μ z k ≤
        qPos.eval ‖z‖ * ((1 - μ) * z k + (if 1 ≤ k then μ * z (k - 1) else 0)) -
          qNeg.eval ‖z‖ * z k := by
    rw [reactionTerm_apply hs, reactionTermCoord_def]
    refine sub_le_sub_right (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hqp) _
    · calc s k * (1 - μ) * z k
          ≤ 1 * (1 - μ) * z k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs.le_one k) h1m) (hz k)
        _ = (1 - μ) * z k := by ring
    · split_ifs with hk
      · calc s (k - 1) * μ * z (k - 1)
            ≤ 1 * μ * z (k - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs.le_one _) hμ.1) (hz _)
          _ = μ * z (k - 1) := by ring
      · exact le_rfl
  calc (∑ k ∈ Finset.range (J + 1), reactionTerm s qPos qNeg μ z k)
      ≤ ∑ k ∈ Finset.range (J + 1),
          (qPos.eval ‖z‖ * ((1 - μ) * z k + (if 1 ≤ k then μ * z (k - 1) else 0)) -
            qNeg.eval ‖z‖ * z k) :=
        Finset.sum_le_sum fun k _ ↦ hcoord k
    _ ≤ (∑ k ∈ Finset.range (J + 1), z k) * (qPos.eval ‖z‖ - qNeg.eval ‖z‖) := by
      have hshift :
          (∑ k ∈ Finset.range (J + 1), if 1 ≤ k then μ * z (k - 1) else 0) =
            ∑ k ∈ Finset.range J, μ * z k := by
        rw [Finset.sum_range_succ' (fun k ↦ if 1 ≤ k then μ * z (k - 1) else 0) J]
        simp
      have hlin :
          (∑ k ∈ Finset.range (J + 1),
            (qPos.eval ‖z‖ * ((1 - μ) * z k + (if 1 ≤ k then μ * z (k - 1) else 0)) -
              qNeg.eval ‖z‖ * z k)) =
            qPos.eval ‖z‖ * ((1 - μ) * (∑ k ∈ Finset.range (J + 1), z k) +
              ∑ k ∈ Finset.range (J + 1), (if 1 ≤ k then μ * z (k - 1) else 0)) -
            qNeg.eval ‖z‖ * (∑ k ∈ Finset.range (J + 1), z k) := by
        simp [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hlin, hshift, ← Finset.mul_sum, Finset.sum_range_succ (fun k ↦ z k) J]
      have hnn : 0 ≤ qPos.eval ‖z‖ * μ * z J := mul_nonneg (mul_nonneg hqp hμ.1) (hz J)
      linarith

/-- Uniform upper bound $\sum_{k=0}^J F_k(z) \le \sup_{U \ge 0} U(q_+(U) - q_-(U))$ for
$z \in \ell_1^+$ (`\label{Paper02_trivial_ell_1_bound_reaction_term_ii}`). -/
theorem sum_reactionTerm_le_sSup {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {z : ℓ¹(ℕ, ℝ)} (hz : IsNonnegSeq z) (J : ℕ) :
    (∑ k ∈ Finset.range (J + 1), reactionTerm s qPos qNeg μ z k) ≤
      sSup ((fun u : ℝ ↦ u * (qPos.eval u - qNeg.eval u)) '' Ici 0) := by
  have hsum_le : ∑ k ∈ Finset.range (J + 1), z k ≤ ‖z‖ := by
    rw [hz.norm_eq_tsum]
    exact (summable_lp_one z).sum_le_tsum (Finset.range (J + 1)) fun k _ ↦ hz k
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (J + 1), z k := Finset.sum_nonneg fun k _ ↦ hz k
  have h0_le : 0 ≤ sSup ((fun u : ℝ ↦ u * (qPos.eval u - qNeg.eval u)) '' Ici 0) := by
    simpa using le_csSup hq.bddAbove_mul_sub ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hnorm_le :
      ‖z‖ * (qPos.eval ‖z‖ - qNeg.eval ‖z‖) ≤
        sSup ((fun u : ℝ ↦ u * (qPos.eval u - qNeg.eval u)) '' Ici 0) :=
    le_csSup hq.bddAbove_mul_sub ⟨‖z‖, Set.mem_Ici.mpr (norm_nonneg z), rfl⟩
  by_cases hdiff : 0 ≤ qPos.eval ‖z‖ - qNeg.eval ‖z‖
  · exact (sum_reactionTerm_le_mul_sub hs hq hμ hz J).trans
      ((mul_le_mul_of_nonneg_right hsum_le hdiff).trans hnorm_le)
  · push Not at hdiff
    exact (sum_reactionTerm_le_mul_sub hs hq hμ hz J).trans
      ((mul_nonpos_of_nonneg_of_nonpos hsum_nn hdiff.le).trans h0_le)

/-- **Assumption 3** (`\label{Paper02_assumption_initial_condition}`): initial condition
$f : \mathbb{R} \to \ell_1^+$ that is $\lambda$-a.e. continuous, in $L_\infty(\mathbb{R}; \ell_1)$,
and has uniformly vanishing mutation tails outside a Lebesgue-null set. -/
structure IsInitialProfile (f : ℝ → ℓ¹(ℕ, ℝ)) : Prop where
  /-- Non-negative entries $f(x) \in \ell_1^+$. -/
  nonneg : ∀ x : ℝ, IsNonnegSeq (f x)
  /-- Bochner measurability of $f$. -/
  stronglyMeasurable : StronglyMeasurable f
  /-- Condition (i): continuity outside a Lebesgue-null set $\mathcal{N}^{(1)}$. -/
  ae_continuous : ∃ N₁ : Set ℝ, volume N₁ = 0 ∧ ∀ x ∈ univ \ N₁, ContinuousAt f x
  /-- Condition (ii): essential boundedness $f \in L_\infty(\mathbb{R}; \ell_1)$. -/
  memLp_top : MemLp f ⊤ volume
  /-- Condition (iii): uniform tail decay $\lim_{k \to \infty} \sup_{x \notin \mathcal{N}^{(2)}}
  \sum_{j \ge k} f_j(x) = 0$ outside a Lebesgue-null set $\mathcal{N}^{(2)}$. -/
  tail_unif_zero : ∃ N₂ : Set ℝ, volume N₂ = 0 ∧
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ univ \ N₂, (∑' j : ℕ, f x (j + k)) < ε

/-- **Definition 2.2** (`\label{Paper02_assumption_monostable_condition}`): monostable reaction
term $F = (F_k)_{k \in \mathbb{N}_0}$. -/
structure IsMonostableReaction (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ) : Prop where
  /-- Fitness sequence satisfies Assumption 1. -/
  fitness : IsFitnessSeq s
  /-- Strictly decreasing fitness $s_k > s_{k+1}$. -/
  strictAnti : StrictAnti s
  /-- Mutation probability $\mu \in (0, 1)$. -/
  mu_mem : μ ∈ Ioo (0 : ℝ) 1
  /-- Birth and death polynomials satisfy Assumption 2. -/
  poly : IsBirthDeathPolyPair qPos qNeg
  /-- Condition (i): $q_+(U) \ge q_-(U)$ on $[0, 1]$. -/
  le_on_Icc : ∀ u ∈ Icc (0 : ℝ) 1, qNeg.eval u ≤ qPos.eval u
  /-- Condition (ii): $q_+(U) > 0$ on $[0, 1]$. -/
  pos_on_Icc : ∀ u ∈ Icc (0 : ℝ) 1, 0 < qPos.eval u
  /-- Condition (iii): $q_+(1) = q_-(1)$. -/
  eval_one_eq : qPos.eval 1 = qNeg.eval 1
  /-- Condition (iv): $q_+'(1) < q_-'(1)$. -/
  deriv_one_lt : qPos.derivative.eval 1 < qNeg.derivative.eval 1
  /-- Condition (v): $(1 - \mu) q_+(0) - q_-(0) > 0$. -/
  net_zero_pos : 0 < (1 - μ) * qPos.eval 0 - qNeg.eval 0

/-- **Definition 2.2** (`\label{Paper02_fisher_kpp_condition_muller_ratchet}`): Fisher–KPP reaction
term $F = (F_k)_{k \in \mathbb{N}_0}$. -/
structure IsFisherKPPReaction (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ) : Prop where
  /-- Monostability of $F$. -/
  monostable : IsMonostableReaction s qPos qNeg μ
  /-- Fisher–KPP inequality $(1 - \mu) q_+(U) - q_-(U) \le (1 - \mu) q_+(0) - q_-(0)$ on
  $[0, 1]$. -/
  fisher_kpp : ∀ u ∈ Icc (0 : ℝ) 1,
    (1 - μ) * qPos.eval u - qNeg.eval u ≤ (1 - μ) * qPos.eval 0 - qNeg.eval 0

theorem IsMonostableReaction.s_pos {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hm : IsMonostableReaction s qPos qNeg μ) (k : ℕ) : 0 < s k :=
  (hm.fitness.nonneg (k + 1)).trans_lt (hm.strictAnti (Nat.lt_succ_self k))

theorem IsMonostableReaction.s_lt_one {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hm : IsMonostableReaction s qPos qNeg μ) {k : ℕ} (hk : 1 ≤ k) : s k < 1 :=
  hm.fitness.zero_eq ▸ hm.strictAnti (Nat.pos_of_ne_zero (by omega))

theorem IsMonostableReaction.one_sub_s_pos {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hm : IsMonostableReaction s qPos qNeg μ) {k : ℕ} (hk : 1 ≤ k) : 0 < 1 - s k :=
  sub_pos.mpr (hm.s_lt_one hk)

/-- **Assumption 4** (`\label{Paper02_assumption_initial_condition_modified}`): control on the
initial prevalence of mutations. -/
structure IsControlledInitialProfile (f : ℝ → ℓ¹(ℕ, ℝ)) : Prop where
  /-- Initial condition satisfies Assumption 3. -/
  initial : IsInitialProfile f
  /-- Condition (i): $\|f\|_{L_\infty(\mathbb{R}; \ell_1)} \le 1$. -/
  eLpNorm_le_one : eLpNorm f ⊤ volume ≤ 1
  /-- Condition (ii): $\lambda(\{x \in \mathbb{R} : f_0(x) > 0\}) > 0$. -/
  pos_wild_type : 0 < volume {x : ℝ | 0 < f x 0}
  /-- Condition (iii): $\exists \hat{\pi} \in \ell_1^+$ with $0 \le f_k(x) \le \hat{\pi}_k f_0(x)$
  for $\lambda$-a.e. $x \in \mathbb{R}$ and every $k \ge 1$. -/
  ratio_control : ∃ piHat : ℓ¹(ℕ, ℝ), IsNonnegSeq piHat ∧
    ∀ k : ℕ, 1 ≤ k → ∀ᵐ x ∂volume, 0 ≤ f x k ∧ f x k ≤ piHat k * f x 0

/-- **Assumption 5** (`\label{Paper02_assumption_initial_condition_labelled_particles}`): tracer
dynamics initial condition $(f, f^*)$. -/
structure IsTracerInitialPair (f fStar : ℝ → ℓ¹(ℕ, ℝ)) : Prop where
  /-- Total initial condition $f$ satisfies Assumptions 3 and 4. -/
  controlled : IsControlledInitialProfile f
  /-- Labelled initial condition takes values in $\ell_1^+$. -/
  nonneg_star : ∀ x : ℝ, IsNonnegSeq (fStar x)
  /-- Bochner measurability of $f^*$. -/
  stronglyMeasurable_star : StronglyMeasurable fStar
  /-- Condition (i): $f^* \in L_\infty(\mathbb{R}; \ell_1)$. -/
  memLp_top_star : MemLp fStar ⊤ volume
  /-- Condition (ii): $f^*$ is $\lambda$-a.e. continuous. -/
  ae_continuous_star : ∃ N : Set ℝ, volume N = 0 ∧ ∀ x ∈ univ \ N, ContinuousAt fStar x
  /-- Condition (iii): $f^*_k(x) \le f_k(x)$ for all $x \in \mathbb{R}$ and $k \in \mathbb{N}_0$. -/
  le_total : ∀ x : ℝ, ∀ k : ℕ, fStar x k ≤ f x k

end Papers.arxiv_2607_12864
