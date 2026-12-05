module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Deep belief networks are
   exact", arXiv:2609.05572 (v1), https://arxiv.org/abs/2609.05572. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Papers.arxiv_2609_05572.SharingGadget

import PaperLib.InformationTheory.DifferentialPrivacy.Replicability
import Mathlib.Probability.ProbabilityMassFunction.Monad
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Step-by-Step Error Bounds and Markov Coupling for the Sharing Gadget

This module establishes the step-by-step error bounds of Section 2 (`main.tex` lines 318–458) for
the 4-layer sigmoid belief network sharing gadget (`gadgetStep2`, `gadgetStep1`, `gadgetStep0`,
`gadgetKernel`) and constructs the explicit Markov coupling between `gadgetKernel` and the ideal
probability-sharing kernel `shareKernel`.

## Main declarations

- `Papers.arxiv_2609_05572.step1_copy_error_le`,
  `Papers.arxiv_2609_05572.step2_detect_xZero_error_le`,
  `Papers.arxiv_2609_05572.step2_detect_ne_xZero_error_le`:
  Step 1–2 input-copying and $x_0$-detection error bounds for `gadgetStep2`.
- `Papers.arxiv_2609_05572.step3_forward_error_le`,
  `Papers.arxiv_2609_05572.step4_share_prob_true`,
  `Papers.arxiv_2609_05572.step4_no_share_error_le`:
  Step 3–4 forwarding error bound, exact sharing probability $p$ when $A = 1$, and false-sharing
  error bound when $A = -1$ for `gadgetStep1`.
- `Papers.arxiv_2609_05572.step5_output_z2_error_le`,
  `Papers.arxiv_2609_05572.step5_output_xi_error_le`:
  Step 5 output error bounds for `gadgetStep0` when $B = -1$ and when $B = 1$.
- `Papers.arxiv_2609_05572.gadgetCoupling`, `Papers.arxiv_2609_05572.gadgetCoupling_fst`,
  `Papers.arxiv_2609_05572.gadgetCoupling_snd`,
  `Papers.arxiv_2609_05572.gadgetCoupling_ne_prob_le`,
  `Papers.arxiv_2609_05572.gadgetCoupling_spec`,
  `Papers.arxiv_2609_05572.gadgetKernel_tvDist_le`:
  explicit coupling between `gadgetKernel` and `shareKernel` with mismatch probability at most
  $(3n + 2)\sigma(-w)$ and total variation distance at most $(3n + 2)e^{-w}$.

## Verification and axioms

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Source file: `main.tex` (`arXiv:2609.05572v1`):
- Section 2 (, lines 318–458): Steps 1–5 error bounds, `gadgetCoupling`,
  `gadgetCoupling_spec`, and `gadgetKernel_tvDist_le`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_05572

/-! ### Step-by-step error bounds for the 3 downward transitions -/

section StepErrorBounds

private lemma sum_filter_map_toReal {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (P : β → Prop) [DecidablePred P] :
    ∑ a ∈ Finset.univ.filter (fun a ↦ P (f a)), (μ a).toReal =
      ∑ b ∈ Finset.univ.filter P, ((μ.map f) b).toReal := by
  classical
  have hpt : ∀ b : β,
      ((μ.map f) b).toReal =
        ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), (μ a).toReal := by
    intro b
    rw [PMF.map_apply, tsum_eq_sum fun a ha ↦ absurd (Finset.mem_univ a) ha,
      ENNReal.toReal_sum]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : b = f a
      · simp [h]
      · simp [h, Ne.symm h]
    · intro a _
      split_ifs
      · exact PMF.apply_ne_top μ a
      · exact ENNReal.zero_ne_top
  simp_rw [hpt]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext a
    simp
  · intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun a ha1 ha2 ↦ ?_
    exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)

private lemma sum_filter_last_eq_toReal {n : ℕ} (μ : PMF (Fin (n + 1) → Bool)) (b : Bool) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin (n + 1) → Bool ↦ h (Fin.last n) = b), (μ h).toReal =
      ((μ.map (fun h ↦ h (Fin.last n))) b).toReal := by
  rw [sum_filter_map_toReal μ (fun h ↦ h (Fin.last n)) (fun c : Bool ↦ c = b)]
  have hsingleton : Finset.univ.filter (fun c : Bool ↦ c = b) = {b} := by
    ext c
    simp
  rw [hsingleton, Finset.sum_singleton]

private lemma sigmoid_sub_ge_one_sub {w z : ℝ} (hz : w ≤ z) :
    1 - Real.sigmoid z ≤ Real.sigmoid (-w) := by
  rw [Real.sigmoid_neg]
  linarith [Real.sigmoid_monotone hz]

/-- **Step 1 (copy the input)**: probability that `gadgetStep2` fails to copy `x` into $Z_1$ is
at most $n \sigma(-w)$. -/
lemma step1_copy_error_le (n : ℕ) (x₀ : Fin n → Bool) (w : ℝ) (x : Fin n → Bool) :
    ∑ h1 ∈ Finset.univ.filter (fun h1 : Fin (n + 1) → Bool ↦ ¬ ∀ j : Fin n, h1 j.castSucc = x j),
      (gadgetStep2 n x₀ w x h1).toReal ≤ (n : ℝ) * Real.sigmoid (-w) := by
  have hfilter :
      Finset.univ.filter (fun h1 : Fin (n + 1) → Bool ↦ ¬ ∀ j : Fin n, h1 j.castSucc = x j) =
        Finset.univ.filter (fun h1 : Fin (n + 1) → Bool ↦
          (fun j : Fin n ↦ h1 j.castSucc) ≠ x) := by
    ext h1
    simp [funext_iff]
  rw [hfilter, sum_filter_map_toReal (gadgetStep2 n x₀ w x)
    (fun h1 (j : Fin n) ↦ h1 j.castSucc) (fun z : Fin n → Bool ↦ z ≠ x),
    gadgetStep2_map_castSucc]
  refine bernoulliVec_ne_prob_le (fun j : Fin n ↦ w * spinVec x j) x fun j ↦ ?_
  have hsq : spinVec x j * (w * spinVec x j) = w := by
    simp only [spinVec_apply]
    rw [mul_left_comm, ProbabilityTheory.spinVal_mul_self, mul_one]
  rw [hsq, Real.sigmoid_neg]

/-- **Step 2 (detect $x_0$, case $X = x_0$)**: probability that `gadgetStep2` outputs $A = -1$
when $X = x_0$ is at most $\sigma(-w)$. -/
lemma step2_detect_xZero_error_le (n : ℕ) (x₀ : Fin n → Bool) (w : ℝ) :
    ∑ h1 ∈ Finset.univ.filter (fun h1 : Fin (n + 1) → Bool ↦ h1 (Fin.last n) = false),
      (gadgetStep2 n x₀ w x₀ h1).toReal ≤ Real.sigmoid (-w) := by
  rw [sum_filter_last_eq_toReal, gadgetStep2_map_last, bernoulliBool_false]
  have hlogit : w * (spinDot x₀ x₀ - (n : ℝ) + 1) = w := by
    simp [spinDot_self]
  rw [hlogit, ← Real.sigmoid_neg, ENNReal.toReal_ofReal (Real.sigmoid_nonneg (-w))]

/-- **Step 2 (detect $x_0$, case $X \neq x_0$)**: probability that `gadgetStep2` outputs $A = 1$
when $X \neq x_0$ is at most $\sigma(-w)$ for $w \ge 0$. -/
lemma step2_detect_ne_xZero_error_le (n : ℕ) (x₀ : Fin n → Bool) {w : ℝ} (hw : 0 ≤ w)
    {x : Fin n → Bool} (hx : x ≠ x₀) :
    ∑ h1 ∈ Finset.univ.filter (fun h1 : Fin (n + 1) → Bool ↦ h1 (Fin.last n) = true),
      (gadgetStep2 n x₀ w x h1).toReal ≤ Real.sigmoid (-w) := by
  rw [sum_filter_last_eq_toReal, gadgetStep2_map_last, bernoulliBool_true,
    ENNReal.toReal_ofReal (Real.sigmoid_nonneg _)]
  refine Real.sigmoid_monotone ?_
  have hdot : spinDot x₀ x ≤ (n : ℝ) - 2 := spinDot_le_sub_two_of_ne hx.symm
  nlinarith

/-- **Step 3 (pass the input forward)**: probability that `gadgetStep1` fails to copy $Z_1$ into
$Z_2$ is at most $n \sigma(-w)$. -/
lemma step3_forward_error_le (n : ℕ) (p w : ℝ) (h1 : Fin (n + 1) → Bool) :
    ∑ h2 ∈ Finset.univ.filter
        (fun h2 : Fin (n + 1) → Bool ↦ ¬ ∀ j : Fin n, h2 j.castSucc = h1 j.castSucc),
      (gadgetStep1 n p w h1 h2).toReal ≤ (n : ℝ) * Real.sigmoid (-w) := by
  have hfilter :
      Finset.univ.filter
        (fun h2 : Fin (n + 1) → Bool ↦ ¬ ∀ j : Fin n, h2 j.castSucc = h1 j.castSucc) =
        Finset.univ.filter (fun h2 : Fin (n + 1) → Bool ↦
          (fun j : Fin n ↦ h2 j.castSucc) ≠ fun j : Fin n ↦ h1 j.castSucc) := by
    ext h2
    simp [funext_iff]
  rw [hfilter, sum_filter_map_toReal (gadgetStep1 n p w h1)
    (fun h2 (j : Fin n) ↦ h2 j.castSucc)
    (fun z : Fin n → Bool ↦ z ≠ fun j : Fin n ↦ h1 j.castSucc),
    gadgetStep1_map_castSucc]
  refine bernoulliVec_ne_prob_le (fun j : Fin n ↦ w * spinVec h1 j.castSucc)
    (fun j : Fin n ↦ h1 j.castSucc) fun j ↦ ?_
  have hsq : spinVec (fun r : Fin n ↦ h1 r.castSucc) j * (w * spinVec h1 j.castSucc) = w := by
    simp only [spinVec_apply]
    rw [mul_left_comm, ProbabilityTheory.spinVal_mul_self, mul_one]
  rw [hsq, Real.sigmoid_neg]

/-- **Step 4 (decide whether to share, case $A = 1$)**: when $A = 1$, the sharing bit $B$ equals
`true` with exact probability $p \in (0, 1)$. -/
lemma step4_share_prob_true (n : ℕ) {p : ℝ} (w : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {h1 : Fin (n + 1) → Bool} (hh1 : h1 (Fin.last n) = true) :
    ((gadgetStep1 n p w h1).map (fun h2 ↦ h2 (Fin.last n)) true).toReal = p := by
  rw [gadgetStep1_map_last_of_true hp0 hp1 hh1, bernoulliBool_true, ENNReal.toReal_ofReal hp0.le]

/-- **Step 4 (decide whether to share, case $A = -1$)**: when $A = -1$, the probability that
`gadgetStep1` outputs $B = 1$ is at most $\sigma(-w)$. -/
lemma step4_no_share_error_le (n : ℕ) (p w : ℝ)
    {h1 : Fin (n + 1) → Bool} (hh1 : h1 (Fin.last n) = false) :
    ∑ h2 ∈ Finset.univ.filter (fun h2 : Fin (n + 1) → Bool ↦ h2 (Fin.last n) = true),
      (gadgetStep1 n p w h1 h2).toReal ≤ Real.sigmoid (-w) := by
  rw [sum_filter_last_eq_toReal, gadgetStep1_map_last_of_false p w hh1, bernoulliBool_true,
    ENNReal.toReal_ofReal (Real.sigmoid_nonneg _)]

/-- **Step 5 (produce the output, case $B = -1$)**: when $B = -1$, the probability that
`gadgetStep0` fails to output $Z_2$ is at most $n \sigma(-w)$. -/
lemma step5_output_z2_error_le (n : ℕ) (xᵢ : Fin n → Bool) (w : ℝ)
    {h2 : Fin (n + 1) → Bool} (hh2 : h2 (Fin.last n) = false) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ y ≠ fun j : Fin n ↦ h2 j.castSucc),
      (gadgetStep0 n xᵢ w h2 y).toReal ≤ (n : ℝ) * Real.sigmoid (-w) := by
  rw [gadgetStep0_of_last_false xᵢ w hh2]
  refine bernoulliVec_ne_prob_le (fun j ↦ w * spinVec h2 j.castSucc)
    (fun j ↦ h2 j.castSucc) fun j ↦ ?_
  have hsq : spinVec (fun r : Fin n ↦ h2 r.castSucc) j * (w * spinVec h2 j.castSucc) = w := by
    simp only [spinVec_apply]
    rw [mul_left_comm, ProbabilityTheory.spinVal_mul_self, mul_one]
  rw [hsq, Real.sigmoid_neg]

/-- **Step 5 (produce the output, case $B = 1$)**: when $B = 1$, the probability that
`gadgetStep0` fails to output $x_i$ is at most $n \sigma(-w)$ for $w \ge 0$. -/
lemma step5_output_xi_error_le (n : ℕ) (xᵢ : Fin n → Bool) {w : ℝ} (hw : 0 ≤ w)
    {h2 : Fin (n + 1) → Bool} (hh2 : h2 (Fin.last n) = true) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ y ≠ xᵢ),
      (gadgetStep0 n xᵢ w h2 y).toReal ≤ (n : ℝ) * Real.sigmoid (-w) := by
  rw [gadgetStep0_of_last_true xᵢ w hh2]
  refine bernoulliVec_ne_prob_le (fun j ↦ w * spinVec h2 j.castSucc + 2 * w * spinVec xᵢ j)
    xᵢ fun j ↦ ?_
  refine sigmoid_sub_ge_one_sub ?_
  simp only [spinVec_apply]
  have hsq := ProbabilityTheory.spinVal_mul_self (xᵢ j)
  have hprod :
      (-1 : ℝ) ≤ ProbabilityTheory.spinVal (xᵢ j) * ProbabilityTheory.spinVal (h2 j.castSucc) := by
    cases xᵢ j <;> cases h2 j.castSucc <;> simp
  have hcalc :
      ProbabilityTheory.spinVal (xᵢ j) *
        (w * ProbabilityTheory.spinVal (h2 j.castSucc) +
          2 * w * ProbabilityTheory.spinVal (xᵢ j)) =
      w * (ProbabilityTheory.spinVal (xᵢ j) * ProbabilityTheory.spinVal (h2 j.castSucc) + 2) := by
    calc ProbabilityTheory.spinVal (xᵢ j) *
          (w * ProbabilityTheory.spinVal (h2 j.castSucc) +
            2 * w * ProbabilityTheory.spinVal (xᵢ j))
        = w * (ProbabilityTheory.spinVal (xᵢ j) * ProbabilityTheory.spinVal (h2 j.castSucc)) +
            2 * w * (ProbabilityTheory.spinVal (xᵢ j) * ProbabilityTheory.spinVal (xᵢ j)) := by
          ring
      _ = w * (ProbabilityTheory.spinVal (xᵢ j) *
            ProbabilityTheory.spinVal (h2 j.castSucc) + 2) := by
          rw [hsq]
          ring
  rw [hcalc]
  nlinarith

end StepErrorBounds

/-! ### Explicit Markov coupling and total variation error bound -/

section GadgetCoupling

private lemma pmf_map_pure_eq {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext b
  rw [PMF.map_apply, tsum_eq_single a]
  · simp [PMF.pure_apply]
  · intro x hx
    simp [PMF.pure_apply, hx]

private lemma pmf_bind_pure_eq_map {α β : Type*} (μ : PMF α) (f : α → β) :
    (μ.bind fun a ↦ PMF.pure (f a)) = μ.map f := by
  ext b
  simp [PMF.map_apply, PMF.bind_apply]

private lemma toReal_bind_sum {α β : Type*} [Fintype α]
    (μ : PMF α) (K : α → PMF β) (S : Finset β) :
    ∑ b ∈ S, (μ.bind K b).toReal =
      ∑ a : α, (μ a).toReal * ∑ b ∈ S, (K a b).toReal := by
  have hpt : ∀ b : β, (μ.bind K b).toReal = ∑ a : α, (μ a).toReal * (K a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_eq_sum fun a ha ↦ absurd (Finset.mem_univ a) ha, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ENNReal.toReal_mul]
    · intro a _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top (K a) b)
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum]

private lemma bind_bad_prob_le {α β : Type*} [Fintype α]
    (μ : PMF α) (K : α → PMF β) (good : α → Prop) [DecidablePred good]
    (S : Finset β) {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (h₁ : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ good a), (μ a).toReal ≤ ε₁)
    (h₂ : ∀ a, good a → ∑ b ∈ S, (K a b).toReal ≤ ε₂) :
    ∑ b ∈ S, (μ.bind K b).toReal ≤ ε₁ + ε₂ := by
  rw [toReal_bind_sum]
  have hsplit :
      (∑ a : α, (μ a).toReal * ∑ b ∈ S, (K a b).toReal) =
        (∑ a ∈ Finset.univ.filter good, (μ a).toReal * ∑ b ∈ S, (K a b).toReal) +
          (∑ a ∈ Finset.univ.filter (fun a ↦ ¬ good a),
            (μ a).toReal * ∑ b ∈ S, (K a b).toReal) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ good _).symm
  rw [hsplit]
  have hgood_part :
      (∑ a ∈ Finset.univ.filter good, (μ a).toReal * ∑ b ∈ S, (K a b).toReal) ≤ ε₂ := by
    calc ∑ a ∈ Finset.univ.filter good, (μ a).toReal * ∑ b ∈ S, (K a b).toReal
        ≤ ∑ a ∈ Finset.univ.filter good, (μ a).toReal * ε₂ := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (h₂ a (Finset.mem_filter.mp ha).2) ENNReal.toReal_nonneg
      _ = (∑ a ∈ Finset.univ.filter good, (μ a).toReal) * ε₂ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ε₂ := by
          refine mul_le_mul_of_nonneg_right ?_ hε₂
          calc ∑ a ∈ Finset.univ.filter good, (μ a).toReal
              ≤ ∑ a : α, (μ a).toReal :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ ENNReal.toReal_nonneg
            _ = 1 := PMF.sum_toReal_eq_one μ
      _ = ε₂ := one_mul ε₂
  have hbad_part :
      (∑ a ∈ Finset.univ.filter (fun a ↦ ¬ good a),
        (μ a).toReal * ∑ b ∈ S, (K a b).toReal) ≤ ε₁ := by
    calc ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ good a),
          (μ a).toReal * ∑ b ∈ S, (K a b).toReal
        ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ good a), (μ a).toReal * 1 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hsub : ∑ b ∈ S, (K a b).toReal = (∑ b ∈ S, K a b).toReal := by
            rw [ENNReal.toReal_sum]
            intro b _
            exact PMF.apply_ne_top (K a) b
          rw [hsub]
          have hle1 : ∑ b ∈ S, K a b ≤ 1 := by
            calc ∑ b ∈ S, K a b ≤ ∑' b : β, K a b := sum_le_tsum S
              _ = 1 := PMF.tsum_coe (K a)
          exact ENNReal.toReal_mono ENNReal.one_ne_top hle1
      _ = ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ good a), (μ a).toReal := by simp
      _ ≤ ε₁ := h₁
  linarith

private lemma sum_filter_or_le {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    ∑ a ∈ Finset.univ.filter (fun a ↦ P a ∨ Q a), f a ≤
      (∑ a ∈ Finset.univ.filter P, f a) + ∑ a ∈ Finset.univ.filter Q, f a := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases hP : P a <;> by_cases hQ : Q a <;> simp [hP, hQ, hf a]

/-- Explicit Markov coupling between one step of `gadgetKernel` and the ideal `shareKernel`
from `x₀` to `xᵢ` with parameter `p ∈ (0, 1)`. -/
noncomputable def gadgetCoupling (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (x : Fin n → Bool) :
    PMF ((Fin n → Bool) × (Fin n → Bool)) :=
  (gadgetStep2 n x₀ w x).bind fun h1 ↦
    (gadgetStep1 n p w h1).bind fun h2 ↦
      (gadgetStep0 n xᵢ w h2).bind fun y ↦
        if x = x₀ then
          if h1 (Fin.last n) then
            PMF.pure (y, if h2 (Fin.last n) then xᵢ else x₀)
          else
            (bernoulliBool p hp0.le hp1.le).map fun b ↦
              (y, if b then xᵢ else x₀)
        else
          PMF.pure (y, x)

/-- Definitional unfolding of `gadgetCoupling`. -/
lemma gadgetCoupling_def (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (x : Fin n → Bool) :
    gadgetCoupling n x₀ xᵢ p w hp0 hp1 x =
      (gadgetStep2 n x₀ w x).bind fun h1 ↦
        (gadgetStep1 n p w h1).bind fun h2 ↦
          (gadgetStep0 n xᵢ w h2).bind fun y ↦
            if x = x₀ then
              if h1 (Fin.last n) then
                PMF.pure (y, if h2 (Fin.last n) then xᵢ else x₀)
              else
                (bernoulliBool p hp0.le hp1.le).map fun b ↦
                  (y, if b then xᵢ else x₀)
            else
              PMF.pure (y, x) := by
  rw [gadgetCoupling]

/-- The first marginal of `gadgetCoupling` is `gadgetKernel`. -/
lemma gadgetCoupling_fst (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (x : Fin n → Bool) :
    (gadgetCoupling n x₀ xᵢ p w hp0 hp1 x).map Prod.fst = gadgetKernel n x₀ xᵢ p w x := by
  simp only [gadgetCoupling_def, gadgetKernel_def, PMF.map_bind]
  refine bind_congr (m := PMF) fun h1 ↦ bind_congr (m := PMF) fun h2 ↦ ?_
  have hinner : ∀ y : Fin n → Bool,
      (if x = x₀ then
        if h1 (Fin.last n) then PMF.pure (y, if h2 (Fin.last n) then xᵢ else x₀)
        else (bernoulliBool p hp0.le hp1.le).map fun b ↦ (y, if b then xᵢ else x₀)
      else PMF.pure (y, x)).map Prod.fst = PMF.pure y := by
    intro y
    by_cases hx : x = x₀
    · simp only [hx, ite_true]
      by_cases hh1 : h1 (Fin.last n)
      · simp only [hh1, ite_true]
        exact pmf_map_pure_eq Prod.fst _
      · simp only [hh1, Bool.false_eq_true, ite_false, PMF.map_comp]
        exact PMF.map_const _ y
    · simp only [hx, ite_false]
      exact pmf_map_pure_eq Prod.fst _
  simp_rw [hinner, PMF.bind_pure]

/-- The second marginal of `gadgetCoupling` is `shareKernel`. -/
lemma gadgetCoupling_snd (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (x : Fin n → Bool) :
    (gadgetCoupling n x₀ xᵢ p w hp0 hp1 x).map Prod.snd =
      shareKernel x₀ xᵢ p hp0.le hp1.le x := by
  rw [shareKernel_def]
  simp only [gadgetCoupling_def, PMF.map_bind]
  by_cases hx : x = x₀
  · simp only [hx, ite_true]
    have hstep1 : ∀ h1 : Fin (n + 1) → Bool,
        ((gadgetStep1 n p w h1).bind fun h2 ↦
          (gadgetStep0 n xᵢ w h2).bind fun y ↦
            if h1 (Fin.last n) then
              PMF.pure (y, if h2 (Fin.last n) then xᵢ else x₀)
            else
              (bernoulliBool p hp0.le hp1.le).map fun b ↦
                (y, if b then xᵢ else x₀)).map Prod.snd =
          (bernoulliBool p hp0.le hp1.le).map (fun b ↦ if b then xᵢ else x₀) := by
      intro h1
      simp only [PMF.map_bind]
      cases hh1 : h1 (Fin.last n)
      · simp [PMF.map_comp, Function.comp_def, PMF.bind_const]
      · simp only [ite_true, pmf_map_pure_eq, PMF.bind_const]
        rw [pmf_bind_pure_eq_map]
        have hcomp :
            (fun h2 : Fin (n + 1) → Bool ↦ if h2 (Fin.last n) = true then xᵢ else x₀) =
            (fun b : Bool ↦ if b = true then xᵢ else x₀) ∘
              (fun h2 : Fin (n + 1) → Bool ↦ h2 (Fin.last n)) :=
          rfl
        rw [hcomp, ← PMF.map_comp, gadgetStep1_map_last_of_true hp0 hp1 hh1]
    simp only [← PMF.map_bind, hstep1]
    congr 1
    exact PMF.bind_const _ _
  · simp only [hx, ite_false]
    have hconst : ∀ y : Fin n → Bool, (PMF.pure (y, x)).map Prod.snd = PMF.pure x :=
      fun y ↦ pmf_map_pure_eq Prod.snd (y, x)
    simp only [hconst, PMF.bind_const]

private lemma sum_pure_bad_eq {n : ℕ} (S_bad : Finset ((Fin n → Bool) × (Fin n → Bool)))
    (hS : ∀ pair, pair ∈ S_bad ↔ pair.1 ≠ pair.2) (μ : PMF (Fin n → Bool))
    (y_target : Fin n → Bool) :
    ∑ pair ∈ S_bad, ((μ.bind fun y ↦ PMF.pure (y, y_target)) pair).toReal =
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ y ≠ y_target), (μ y).toReal := by
  have hpure_toReal : ∀ a b : (Fin n → Bool) × (Fin n → Bool),
      (PMF.pure a b).toReal = if b = a then 1 else 0 := by
    intro a b
    by_cases h : b = a <;> simp [PMF.pure_apply, h]
  rw [toReal_bind_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y = y_target
  · rw [hy]
    have hzero : ∑ pair ∈ S_bad, (PMF.pure (y_target, y_target) pair).toReal = 0 := by
      refine Finset.sum_eq_zero fun pair hpair ↦ ?_
      have hne : pair.1 ≠ pair.2 := (hS pair).mp hpair
      have hne' : pair ≠ (y_target, y_target) := fun h ↦ hne (by simp [h])
      rw [hpure_toReal, ite_eq_right_iff.mpr fun h ↦ absurd h hne']
    rw [hzero, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd rfl h]
  · have hone : ∑ pair ∈ S_bad, (PMF.pure (y, y_target) pair).toReal = 1 := by
      have hmem : (y, y_target) ∈ S_bad := (hS (y, y_target)).mpr hy
      rw [← Finset.add_sum_erase S_bad _ hmem]
      have hrest :
          ∑ pair ∈ S_bad.erase (y, y_target), (PMF.pure (y, y_target) pair).toReal = 0 := by
        refine Finset.sum_eq_zero fun pair hpair ↦ ?_
        have hne : pair ≠ (y, y_target) := (Finset.mem_erase.mp hpair).1
        rw [hpure_toReal, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      rw [hpure_toReal, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hrest, add_zero]
    rw [hone, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

/-- Off-diagonal mismatch probability of `gadgetCoupling` is bounded by `(3 * n + 2) * σ(-w)`. -/
lemma gadgetCoupling_ne_prob_le {n : ℕ} (x₀ xᵢ : Fin n → Bool) {p w : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hw : 0 ≤ w) (x : Fin n → Bool) :
    ∑ pair ∈ Finset.univ.filter (fun pair : (Fin n → Bool) × (Fin n → Bool) ↦ pair.1 ≠ pair.2),
      (gadgetCoupling n x₀ xᵢ p w hp0 hp1 x pair).toReal ≤
      (3 * (n : ℝ) + 2) * Real.sigmoid (-w) := by
  set ε := Real.sigmoid (-w)
  have hε : 0 ≤ ε := Real.sigmoid_nonneg (-w)
  set S_bad : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    Finset.univ.filter (fun pair : (Fin n → Bool) × (Fin n → Bool) ↦ pair.1 ≠ pair.2)
  have hS : ∀ pair, pair ∈ S_bad ↔ pair.1 ≠ pair.2 := fun pair ↦ by simp [S_bad]
  let good1 : (Fin (n + 1) → Bool) → Prop :=
    fun h1 ↦ (∀ j : Fin n, h1 j.castSucc = x j) ∧ h1 (Fin.last n) = decide (x = x₀)
  let good2 : (Fin (n + 1) → Bool) → Prop :=
    fun h2 ↦
      (∀ j : Fin n, h2 j.castSucc = x j) ∧ (x ≠ x₀ → h2 (Fin.last n) = false)
  have hstep12_bad :
      ∑ h1 ∈ Finset.univ.filter (fun h1 ↦ ¬ good1 h1), (gadgetStep2 n x₀ w x h1).toReal ≤
        ((n : ℝ) + 1) * ε := by
    have hnot :
        Finset.univ.filter (fun h1 : Fin (n + 1) → Bool ↦ ¬ good1 h1) =
          Finset.univ.filter (fun h1 : Fin (n + 1) → Bool ↦
            (¬ ∀ j : Fin n, h1 j.castSucc = x j) ∨ h1 (Fin.last n) ≠ decide (x = x₀)) := by
      ext h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, good1, not_and]
      tauto
    rw [hnot]
    have hunion := sum_filter_or_le (fun h1 ↦ (gadgetStep2 n x₀ w x h1).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg)
      (fun h1 : Fin (n + 1) → Bool ↦ ¬ ∀ j : Fin n, h1 j.castSucc = x j)
      (fun h1 : Fin (n + 1) → Bool ↦ h1 (Fin.last n) ≠ decide (x = x₀))
    have h1 := step1_copy_error_le n x₀ w x
    have h2 :
        ∑ h1 ∈ Finset.univ.filter (fun h1 : Fin (n + 1) → Bool ↦ h1 (Fin.last n) ≠ decide (x = x₀)),
          (gadgetStep2 n x₀ w x h1).toReal ≤ ε := by
      by_cases hx : x = x₀
      · subst hx
        have hf :
            Finset.univ.filter (fun h1 : Fin (n + 1) → Bool ↦ h1 (Fin.last n) ≠ decide (x = x)) =
              Finset.univ.filter (fun h1 : Fin (n + 1) → Bool ↦ h1 (Fin.last n) = false) := by
          ext h1; cases h1 (Fin.last n) <;> simp
        rw [hf]
        exact step2_detect_xZero_error_le n x w
      · have hf :
            Finset.univ.filter (fun h1 : Fin (n + 1) → Bool ↦ h1 (Fin.last n) ≠ decide (x = x₀)) =
              Finset.univ.filter (fun h1 : Fin (n + 1) → Bool ↦ h1 (Fin.last n) = true) := by
          ext h1; cases h1 (Fin.last n) <;> simp [hx]
        rw [hf]
        exact step2_detect_ne_xZero_error_le n x₀ hw hx
    linarith
  have hstep34_bad : ∀ h1, good1 h1 →
      ∑ h2 ∈ Finset.univ.filter (fun h2 ↦ ¬ good2 h2), (gadgetStep1 n p w h1 h2).toReal ≤
        ((n : ℝ) + 1) * ε := by
    intro h1 ⟨hz1, ha1⟩
    have hnot :
        Finset.univ.filter (fun h2 : Fin (n + 1) → Bool ↦ ¬ good2 h2) =
          Finset.univ.filter (fun h2 : Fin (n + 1) → Bool ↦
            (¬ ∀ j : Fin n, h2 j.castSucc = h1 j.castSucc) ∨
              (x ≠ x₀ ∧ h2 (Fin.last n) = true)) := by
      ext h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, good2]
      constructor
      · intro h
        by_cases hz : ∀ j : Fin n, h2 j.castSucc = h1 j.castSucc
        · refine Or.inr ?_
          by_cases hx : x = x₀
          · exfalso; apply h; refine ⟨fun j ↦ (hz j).trans (hz1 j), fun hne ↦ absurd hx hne⟩
          · refine ⟨hx, ?_⟩
            cases hb : h2 (Fin.last n)
            · exfalso; apply h; refine ⟨fun j ↦ (hz j).trans (hz1 j), fun _ ↦ hb⟩
            · rfl
        · exact Or.inl hz
      · rintro (hz | ⟨hx, hb⟩) ⟨hz', hb'⟩
        · exact hz fun j ↦ (hz' j).trans (hz1 j).symm
        · have hfalse := hb' hx
          rw [hb] at hfalse
          exact Bool.noConfusion hfalse
    rw [hnot]
    have hunion := sum_filter_or_le (fun h2 ↦ (gadgetStep1 n p w h1 h2).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg)
      (fun h2 : Fin (n + 1) → Bool ↦ ¬ ∀ j : Fin n, h2 j.castSucc = h1 j.castSucc)
      (fun h2 : Fin (n + 1) → Bool ↦ x ≠ x₀ ∧ h2 (Fin.last n) = true)
    have h3 := step3_forward_error_le n p w h1
    have h4 :
        ∑ h2 ∈ Finset.univ.filter (fun h2 : Fin (n + 1) → Bool ↦ x ≠ x₀ ∧ h2 (Fin.last n) = true),
          (gadgetStep1 n p w h1 h2).toReal ≤ ε := by
      by_cases hx : x = x₀
      · have hempty :
            Finset.univ.filter (fun h2 : Fin (n + 1) → Bool ↦ x ≠ x₀ ∧ h2 (Fin.last n) = true) =
              ∅ := by
          ext h2; simp [hx]
        rw [hempty, Finset.sum_empty]
        exact hε
      · have hh1_false : h1 (Fin.last n) = false := by simp [ha1, hx]
        have hf :
            Finset.univ.filter (fun h2 : Fin (n + 1) → Bool ↦ x ≠ x₀ ∧ h2 (Fin.last n) = true) =
              Finset.univ.filter (fun h2 : Fin (n + 1) → Bool ↦ h2 (Fin.last n) = true) := by
          ext h2; simp [hx]
        rw [hf]
        exact step4_no_share_error_le n p w hh1_false
    linarith
  have hstep5_bad : ∀ h1 h2, good1 h1 → good2 h2 →
      ∑ pair ∈ S_bad,
        (((gadgetStep0 n xᵢ w h2).bind fun y ↦
          if x = x₀ then
            if h1 (Fin.last n) then
              PMF.pure (y, if h2 (Fin.last n) then xᵢ else x₀)
            else
              (bernoulliBool p hp0.le hp1.le).map fun b ↦ (y, if b then xᵢ else x₀)
          else
            PMF.pure (y, x)) pair).toReal ≤ (n : ℝ) * ε := by
    intro h1 h2 ⟨_, ha1⟩ ⟨hz2, hb2⟩
    by_cases hx : x = x₀
    · subst hx
      have hh1_true : h1 (Fin.last n) = true := by simp [ha1]
      set y_target : Fin n → Bool := if h2 (Fin.last n) then xᵢ else x
      have hinner :
          ((gadgetStep0 n xᵢ w h2).bind fun y ↦
            if x = x then
              if h1 (Fin.last n) then
                PMF.pure (y, if h2 (Fin.last n) then xᵢ else x)
              else
                (bernoulliBool p hp0.le hp1.le).map fun b ↦ (y, if b then xᵢ else x)
            else
              PMF.pure (y, x)) =
            (gadgetStep0 n xᵢ w h2).bind (fun y ↦ PMF.pure (y, y_target)) := by
        simp only [hh1_true, ite_true, y_target]
      rw [hinner, sum_pure_bad_eq S_bad hS (gadgetStep0 n xᵢ w h2) y_target]
      cases hb : h2 (Fin.last n)
      · have hy_eq : y_target = fun j : Fin n ↦ h2 j.castSucc := by
          ext j
          simp [y_target, hb, hz2 j]
        rw [hy_eq]
        exact step5_output_z2_error_le n xᵢ w hb
      · have hy_eq : y_target = xᵢ := by simp [y_target, hb]
        rw [hy_eq]
        exact step5_output_xi_error_le n xᵢ hw hb
    · have hinner :
          ((gadgetStep0 n xᵢ w h2).bind fun y ↦
            if x = x₀ then
              if h1 (Fin.last n) then
                PMF.pure (y, if h2 (Fin.last n) then xᵢ else x₀)
              else
                (bernoulliBool p hp0.le hp1.le).map fun b ↦ (y, if b then xᵢ else x₀)
            else
              PMF.pure (y, x)) =
            (gadgetStep0 n xᵢ w h2).bind (fun y ↦ PMF.pure (y, x)) := by
        simp only [hx, ite_false]
      rw [hinner, sum_pure_bad_eq S_bad hS (gadgetStep0 n xᵢ w h2) x]
      have hx_eq : x = fun j : Fin n ↦ h2 j.castSucc := by
        ext j
        exact (hz2 j).symm
      rw [hx_eq]
      exact step5_output_z2_error_le n xᵢ w (hb2 hx)
  have h12 : ∀ h1, good1 h1 →
      ∑ pair ∈ S_bad,
        (((gadgetStep1 n p w h1).bind fun h2 ↦
          (gadgetStep0 n xᵢ w h2).bind fun y ↦
            if x = x₀ then
              if h1 (Fin.last n) then
                PMF.pure (y, if h2 (Fin.last n) then xᵢ else x₀)
              else
                (bernoulliBool p hp0.le hp1.le).map fun b ↦ (y, if b then xᵢ else x₀)
            else
              PMF.pure (y, x)) pair).toReal ≤
        ((n : ℝ) + 1) * ε + (n : ℝ) * ε := by
    intro h1 hh1
    exact bind_bad_prob_le (gadgetStep1 n p w h1) _ good2 S_bad
      (mul_nonneg (Nat.cast_nonneg n) hε) (hstep34_bad h1 hh1)
      (fun h2 hh2 ↦ hstep5_bad h1 h2 hh1 hh2)
  have htotal :
      ∑ pair ∈ S_bad, (gadgetCoupling n x₀ xᵢ p w hp0 hp1 x pair).toReal ≤
        ((n : ℝ) + 1) * ε + (((n : ℝ) + 1) * ε + (n : ℝ) * ε) := by
    rw [gadgetCoupling_def]
    exact bind_bad_prob_le (gadgetStep2 n x₀ w x) _ good1 S_bad
      (add_nonneg (mul_nonneg (by positivity) hε) (mul_nonneg (Nat.cast_nonneg n) hε))
      hstep12_bad h12
  linarith

/-- Existence of a coupling between `gadgetKernel` and `shareKernel` with off-diagonal error
at most `(3 * n + 2) * σ(-w)`. -/
theorem gadgetCoupling_spec {n : ℕ} {x₀ xᵢ : Fin n → Bool}
    {p w : ℝ} (hp : 0 < p ∧ p < 1) (hw : 0 ≤ w) (x : Fin n → Bool) :
    ∃ γ : PMF ((Fin n → Bool) × (Fin n → Bool)),
      γ.map Prod.fst = gadgetKernel n x₀ xᵢ p w x ∧
      γ.map Prod.snd = shareKernel x₀ xᵢ p hp.1.le hp.2.le x ∧
      ∑ pair ∈ Finset.univ.filter
        (fun pair : (Fin n → Bool) × (Fin n → Bool) ↦ pair.1 ≠ pair.2),
        (γ pair).toReal ≤ (3 * (n : ℝ) + 2) * Real.sigmoid (-w) :=
  ⟨gadgetCoupling n x₀ xᵢ p w hp.1 hp.2 x,
    gadgetCoupling_fst n x₀ xᵢ p w hp.1 hp.2 x,
    gadgetCoupling_snd n x₀ xᵢ p w hp.1 hp.2 x,
    gadgetCoupling_ne_prob_le x₀ xᵢ hp.1 hp.2 hw x⟩

/-- Coupling inequality for finite total variation distance: if `γ` couples `μ` and `ν`, then
`finTvDist μ.toProbDist ν.toProbDist` is bounded by the disagreement probability under `γ`. -/
lemma finTvDist_le_of_pmf_coupling {α : Type*} [Fintype α] [DecidableEq α]
    {μ ν : PMF α} (γ : PMF (α × α))
    (h1 : γ.map Prod.fst = μ) (h2 : γ.map Prod.snd = ν) :
    ProbabilityTheory.finTvDist μ.toProbDist ν.toProbDist ≤
      ∑ pair ∈ Finset.univ.filter (fun pair : α × α ↦ pair.1 ≠ pair.2), (γ pair).toReal := by
  let π : α × α → ℝ := fun pair ↦ (γ pair).toReal
  have hπ : InformationTheory.IsDiscreteCoupling π μ.toProbDist ν.toProbDist := by
    refine InformationTheory.isDiscreteCoupling_iff.mpr ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_, ?_⟩
    · intro y₁
      dsimp only [π]
      rw [← ENNReal.toReal_sum (fun y₂ _ ↦ PMF.apply_ne_top γ (y₁, y₂)),
        PMF.toProbDist_apply]
      exact congrArg ENNReal.toReal ((PMF.map_fst_eq_iff_fintype γ μ).mp h1 y₁)
    · intro y₂
      dsimp only [π]
      rw [← ENNReal.toReal_sum (fun y₁ _ ↦ PMF.apply_ne_top γ (y₁, y₂)),
        PMF.toProbDist_apply]
      exact congrArg ENNReal.toReal ((PMF.map_snd_eq_iff_fintype γ ν).mp h2 y₂)
  calc
    ProbabilityTheory.finTvDist μ.toProbDist ν.toProbDist
        ≤ InformationTheory.couplingDisagreementProb π :=
          InformationTheory.finTvDist_le_couplingDisagreementProb hπ μ.isProbDist_toProbDist
    _ = ∑ pair ∈ Finset.univ.filter (fun pair : α × α ↦ pair.1 ≠ pair.2), (γ pair).toReal :=
          InformationTheory.couplingDisagreementProb_eq_sum_filter π

/-- Total variation distance between `gadgetKernel` and `shareKernel` is bounded by
`(3 * n + 2) * exp (-w)` for all `p ∈ (0, 1)`, `w ≥ 0`, and `x : Fin n → Bool`. -/
theorem gadgetKernel_tvDist_le {n : ℕ} (x₀ xᵢ : Fin n → Bool) {p w : ℝ}
    (hp : 0 < p ∧ p < 1) (hw : 0 ≤ w) (x : Fin n → Bool) :
    ProbabilityTheory.finTvDist (gadgetKernel n x₀ xᵢ p w x).toProbDist
        (shareKernel x₀ xᵢ p hp.1.le hp.2.le x).toProbDist ≤
      (3 * (n : ℝ) + 2) * Real.exp (-w) := by
  obtain ⟨γ, hγ1, hγ2, hγ_err⟩ := gadgetCoupling_spec hp hw x
  calc
    ProbabilityTheory.finTvDist (gadgetKernel n x₀ xᵢ p w x).toProbDist
        (shareKernel x₀ xᵢ p hp.1.le hp.2.le x).toProbDist
        ≤ ∑ pair ∈ Finset.univ.filter
            (fun pair : (Fin n → Bool) × (Fin n → Bool) ↦ pair.1 ≠ pair.2),
            (γ pair).toReal :=
          finTvDist_le_of_pmf_coupling γ hγ1 hγ2
    _ ≤ (3 * (n : ℝ) + 2) * Real.sigmoid (-w) := hγ_err
    _ ≤ (3 * (n : ℝ) + 2) * Real.exp (-w) := by
        refine mul_le_mul_of_nonneg_left (sigmoid_neg_le_exp_neg w) ?_
        positivity

end GadgetCoupling

end Papers.arxiv_2609_05572
