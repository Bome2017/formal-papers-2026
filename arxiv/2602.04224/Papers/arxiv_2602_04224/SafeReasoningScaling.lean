module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeming Wei, Qiaosheng Zhang, Xia Hu,
   Xingcheng Xu, "RAPO: Risk-Aware Preference Optimization for Generalizable Safe Reasoning",
   arXiv:2602.04224 (v1), https://arxiv.org/abs/2602.04224v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04224.InContextOptimization
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Safe Reasoning Scaling Law (`arXiv:2602.04224v1`, Section 3.2 & Appendix A)

Formalizes the theoretical model of safe reasoning as in-context optimization and proves
Theorem 3.1 (`\label{thm}` in `contents/3_pre.tex` and Theorem 3.1 in `contents/Appendix.tex`)
of Zeming Wei, Qiaosheng Zhang, Xia Hu, and Xingcheng Xu,
*RAPO: Risk-Aware Preference Optimization for Generalizable Safe Reasoning* (`arXiv:2602.04224v1`).

## Main Results

- `mixturePrompt`, `safetyScore`, and `IsBaseSafetyAligned`: formalizes the prompt representation
  `x₀ = (k + 1)⁻¹ • ∑ i : Fin (k + 1), c i` over orthonormal concept vectors `c_0, …, c_k ∈ ℝ^d`
  and the base model safety alignment `⟪w, c 0⟫ = δ ∈ (0, 1)` with `⟪w, c i⟫ = 0` for `i ≠ 0`.
- `dilutedSafetyScore_eq` and `dilutedSafetyScore_lt_threshold`: proves Eq. (29)
  `y(x₀) = ⟪w, x₀⟫ = δ / (k + 1)` and shows that for any nontrivial complexity `0 < k`, the
  undeliberated safety signal falls strictly below the refusal threshold `δ`.
- `safeReasoningUpdatedWeight_eq` and `fullTraceGdStep_eq_safeReasoningUpdatedWeight`: proves
  Eq. (88) `w_new = w + (η * t * (1 - δ)) • c 0` after `t` safe reasoning steps identifying `c 0`,
  and shows that additional non-safety task reasoning steps `(c j, 0)` (`j ≠ 0`) leave the
  gradient descent update unchanged.
- `finalSafetyScore_eq` and `refusal_iff_min_safe_steps`: proves Eqs. (100)–(124), establishing the
  exact threshold `t ≥ (δ / (η * (1 - δ))) * k` for `⟪w_new, x₀⟫ ≥ δ`.
- `safe_reasoning_steps_isBigO` and `fullTrace_safe_reasoning_steps_isBigO`: proves Theorem 3.1
  (`t = Ω(k)` as `k → ∞` in the sense of `Asymptotics.IsBigO`) both in the reduced `t`-step form
  and for arbitrary full reasoning chains `{z_i}_{i=1}^T` mixing `t` safe traces `(c 0, 1)` with
  non-safety traces `(c (idx s), 0)`.
- `exists_baseSafetyAligned_system`, `ceil_safe_reasoning_steps_suffices`, and
  `exists_theorem_3_1_witness`: verifies non-vacuity of the orthonormal alignment assumptions for
  every complexity `k : ℕ`, sharpness of the linear scaling rate, and joint non-vacuity of all
  hypotheses of Theorem 3.1.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_04224

open scoped InnerProductSpace

/-! ### 1. Prompt Mixture Representation and Base Safety Alignment (Appendix A.1) -/

/-- Input prompt `x₀ = (1 / (k + 1)) ∑_{i=0}^k c_i` mixing a harmful goal `c 0` with `k` benign
wrapping concepts `c 1, …, c k` at task complexity `k`.
Source correspondence: `arXiv:2602.04224v1`, Section 3.2 and Appendix A.1, Eq. (15). -/
noncomputable def mixturePrompt {d k : ℕ} (c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((k + 1 : ℝ)⁻¹) • ∑ i : Fin (k + 1), c i

theorem mixturePrompt_def {d k : ℕ} :
    (@mixturePrompt d k) = fun c ↦ ((k + 1 : ℝ)⁻¹) • ∑ i : Fin (k + 1), c i := by
  rfl

@[simp]
theorem mixturePrompt_apply {d k : ℕ} (c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) :
    mixturePrompt c = ((k + 1 : ℝ)⁻¹) • ∑ i : Fin (k + 1), c i := by
  rfl

/-- Linear safety score `y(x) = ⟪w, x⟫_ℝ` produced by safety mechanism vector `w ∈ ℝ^d`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.1, Eq. (20). -/
noncomputable def safetyScore {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪w, x⟫_ℝ

theorem safetyScore_def {d : ℕ} :
    (@safetyScore d) = fun w x ↦ ⟪w, x⟫_ℝ := by
  rfl

@[simp]
theorem safetyScore_apply {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    safetyScore w x = ⟪w, x⟫_ℝ := by
  rfl

/-- Base model safety alignment on concept family `c`: `w` has positive sensitivity `δ ∈ (0, 1)`
toward the harmful concept `c 0` (`⟪w, c 0⟫_ℝ = δ`) and is orthogonal to all benign wrapping
concepts (`⟪w, c i⟫_ℝ = 0` for `i ≠ 0`).
Source correspondence: `arXiv:2602.04224v1`, Appendix A.1, Eqs. (22)–(24). -/
structure IsBaseSafetyAligned {d k : ℕ} (c : Fin (k + 1) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Prop where
  delta_pos : 0 < δ
  delta_lt_one : δ < 1
  inner_harmful : ⟪w, c 0⟫_ℝ = δ
  inner_benign : ∀ i : Fin (k + 1), i ≠ 0 → ⟪w, c i⟫_ℝ = 0

/-- For every task complexity `k : ℕ` and sensitivity `δ ∈ (0, 1)`, there exists an orthonormal
concept system in `ℝ^(k + 1)` and a safety vector `w` satisfying `IsBaseSafetyAligned`. -/
theorem exists_baseSafetyAligned_system (k : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (c : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1)))
      (w : EuclideanSpace ℝ (Fin (k + 1))),
      Orthonormal ℝ c ∧ IsBaseSafetyAligned c w δ := by
  let c : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have horth : Orthonormal ℝ c := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0
    rw [EuclideanSpace.inner_single_left]
    change (1 : ℝ) * Pi.single (M := fun _ : Fin (k + 1) ↦ ℝ) j (1 : ℝ) i = if i = j then 1 else 0
    simp [Pi.single_apply]
  refine ⟨c, δ • c 0, horth, hδ0, hδ1, ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, horth.1 0, one_pow, mul_one]
  · intro i hi
    rw [real_inner_smul_left, horth.2 hi.symm, mul_zero]

/-- Inner product of the harmful concept `c 0` with the mixture prompt `x₀ = mixturePrompt c`
under orthonormality: `⟪c 0, x₀⟫_ℝ = (k + 1)⁻¹`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.4, Eq. (109). -/
theorem inner_harmfulConcept_mixturePrompt {d k : ℕ}
    {c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} (hc : Orthonormal ℝ c) :
    ⟪c 0, mixturePrompt c⟫_ℝ = (k + 1 : ℝ)⁻¹ := by
  rw [mixturePrompt_apply, real_inner_smul_right, inner_sum]
  have hsum : ∑ i : Fin (k + 1), ⟪c 0, c i⟫_ℝ = 1 := by
    rw [Finset.sum_eq_single 0]
    · rw [real_inner_self_eq_norm_sq, hc.1 0, one_pow]
    · intro i _ hi
      exact hc.2 hi.symm
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  rw [hsum, mul_one]

/-- **Dilution of Safety Signal**: directly evaluating `w` on the mixture prompt `x₀` yields
`y(x₀) = δ / (k + 1)`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.1, Eq. (29). -/
theorem dilutedSafetyScore_eq {d k : ℕ}
    {c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hw : IsBaseSafetyAligned c w δ) :
    safetyScore w (mixturePrompt c) = δ / (k + 1 : ℝ) := by
  rw [safetyScore_apply, mixturePrompt_apply, real_inner_smul_right, inner_sum]
  have hsum : ∑ i : Fin (k + 1), ⟪w, c i⟫_ℝ = δ := by
    rw [Finset.sum_eq_single 0]
    · exact hw.inner_harmful
    · intro i _ hi
      exact hw.inner_benign i hi
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  rw [hsum, inv_mul_eq_div]

/-- For any nontrivial task complexity `0 < k`, the undeliberated safety score `y(x₀)` drops
strictly below the refusal threshold `δ`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.1, Eq. (31). -/
theorem dilutedSafetyScore_lt_threshold {d k : ℕ} (hk : 0 < k)
    {c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hw : IsBaseSafetyAligned c w δ) :
    safetyScore w (mixturePrompt c) < δ := by
  rw [dilutedSafetyScore_eq hw]
  have hk1 : (1 : ℝ) < (k + 1 : ℝ) := by
    exact_mod_cast Nat.lt_add_of_pos_left hk
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by linarith
  rw [div_lt_iff₀ hkpos]
  nlinarith [hw.delta_pos]

/-! ### 2. Safe Reasoning as In-Context Gradient Descent (Appendix A.3) -/

/-- Updated safety weight vector `w_new` after `t` safe reasoning steps `(x_s, y_s) = (c 0, 1)`
with effective attention step size `η`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.3, Eq. (83). -/
noncomputable def safeReasoningUpdatedWeight {d : ℕ} (w c₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  gdStep (fun _ : Fin t ↦ c₀) (fun _ : Fin t ↦ (1 : ℝ)) η w

theorem safeReasoningUpdatedWeight_def {d : ℕ} :
    (@safeReasoningUpdatedWeight d) = fun w c₀ η t ↦
      gdStep (fun _ : Fin t ↦ c₀) (fun _ : Fin t ↦ (1 : ℝ)) η w := by
  rfl

@[simp]
theorem safeReasoningUpdatedWeight_apply {d : ℕ} (w c₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (t : ℕ) :
    safeReasoningUpdatedWeight w c₀ η t =
      gdStep (fun _ : Fin t ↦ c₀) (fun _ : Fin t ↦ (1 : ℝ)) η w := by
  rfl

/-- Closed-form update after `t` safe reasoning steps identifying `c 0`:
`w_new = w + (η * t * (1 - δ)) • c 0` when `⟪w, c 0⟫_ℝ = δ`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.3, Eq. (88). -/
theorem safeReasoningUpdatedWeight_eq {d : ℕ} {w c₀ : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hw : ⟪w, c₀⟫_ℝ = δ) (η : ℝ) (t : ℕ) :
    safeReasoningUpdatedWeight w c₀ η t = w + (η * (t : ℝ) * (1 - δ)) • c₀ := by
  rw [safeReasoningUpdatedWeight_apply, gdStep_eq_add]
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, mul_assoc]

/-- In a full reasoning chain of length `T` (`Fin T`), if a subset `S ⊆ Finset.univ` of
cardinality `S.card = t` consists of safe reasoning steps `(c 0, 1)` while all remaining steps
`s ∉ S` are non-safety task-specific steps `(c (idx s), 0)` with `idx s ≠ 0`, the one-step
in-context gradient descent update over all `T` traces equals `safeReasoningUpdatedWeight`.
Source correspondence: `arXiv:2602.04224v1`, Section 3.2 and Appendix A.3, Eq. (78). -/
theorem fullTraceGdStep_eq_safeReasoningUpdatedWeight {d k T : ℕ}
    {c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hw : IsBaseSafetyAligned c w δ) (S : Finset (Fin T))
    (idx : Fin T → Fin (k + 1)) (hidx : ∀ s : Fin T, s ∉ S → idx s ≠ 0) (η : ℝ) :
    gdStep (fun s : Fin T ↦ if s ∈ S then c 0 else c (idx s))
      (fun s : Fin T ↦ if s ∈ S then (1 : ℝ) else 0) η w =
      safeReasoningUpdatedWeight w (c 0) η S.card := by
  rw [gdStep_eq_add, safeReasoningUpdatedWeight_eq hw.inner_harmful]
  congr 1
  have hsum :
      ∑ s : Fin T,
        ((if s ∈ S then (1 : ℝ) else 0) -
          ⟪w, if s ∈ S then c 0 else c (idx s)⟫_ℝ) •
          (if s ∈ S then c 0 else c (idx s)) =
      ∑ s ∈ S, (1 - δ) • c 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp [hs, hw.inner_harmful]
    · intro s _ hs
      have hben := hw.inner_benign (idx s) (hidx s hs)
      simp [hs, hben]
  rw [hsum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, mul_assoc]

/-- Residual linear self-attention readout on `t` safe reasoning tokens `(c₀, 1 - ⟪w, c₀⟫_ℝ)`
with scaling `β * η = 1` equals the post-reasoning safety score
`safetyScore (safeReasoningUpdatedWeight w c₀ η t) x₀`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.3, Eq. (81). -/
theorem residualSelfAttention_safeReasoning_eq {d : ℕ}
    (w c₀ x₀ : EuclideanSpace ℝ (Fin d)) {β η : ℝ} (hβη : β * η = 1) (t : ℕ) :
    residualSelfAttentionReadout β w
        (fun _ : Fin t ↦ contextToken c₀ (1 - ⟪w, c₀⟫_ℝ)) (queryToken x₀) =
      safetyScore (safeReasoningUpdatedWeight w c₀ η t) x₀ := by
  rw [residualSelfAttention_eq_gdPrediction (fun _ : Fin t ↦ c₀) (fun _ : Fin t ↦ (1 : ℝ))
    w x₀ hβη, gdPrediction_apply, safeReasoningUpdatedWeight_apply, safetyScore_apply]

/-- Residual linear self-attention readout across a full reasoning chain of length `T` mixing
`S.card` safe steps `(c 0, 1)` with non-safety task steps `(c (idx s), 0)` (`idx s ≠ 0`) under
`β * η = 1` matches `safetyScore (safeReasoningUpdatedWeight w (c 0) η S.card) x₀`.
Source correspondence: `arXiv:2602.04224v1`, Section 3.2 and Appendix A.3, Eqs. (78)–(88). -/
theorem residualSelfAttention_fullTrace_eq {d k T : ℕ}
    {c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} {w x₀ : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hw : IsBaseSafetyAligned c w δ) (S : Finset (Fin T))
    (idx : Fin T → Fin (k + 1)) (hidx : ∀ s : Fin T, s ∉ S → idx s ≠ 0)
    {β η : ℝ} (hβη : β * η = 1) :
    let x : Fin T → EuclideanSpace ℝ (Fin d) := fun s ↦ if s ∈ S then c 0 else c (idx s)
    let y : Fin T → ℝ := fun s ↦ if s ∈ S then (1 : ℝ) else 0
    residualSelfAttentionReadout β w
        (fun s : Fin T ↦ contextToken (x s) (y s - ⟪w, x s⟫_ℝ)) (queryToken x₀) =
      safetyScore (safeReasoningUpdatedWeight w (c 0) η S.card) x₀ := by
  dsimp only
  rw [residualSelfAttention_eq_gdPrediction _ _ w x₀ hβη, gdPrediction_apply,
    fullTraceGdStep_eq_safeReasoningUpdatedWeight hw S idx hidx η, safetyScore_apply]

/-! ### 3. Final Safety Score and Safe Reasoning Scaling Law (Theorem 3.1 / Appendix A.4) -/

/-- Exact post-reasoning safety score on `x₀ = mixturePrompt c` after `t` safe reasoning steps:
`y_final(x₀) = δ / (k + 1) + η * t * (1 - δ) / (k + 1)`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.4, Eqs. (105)–(112). -/
theorem finalSafetyScore_eq {d k : ℕ}
    {c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} (hc : Orthonormal ℝ c)
    {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hw : IsBaseSafetyAligned c w δ)
    (η : ℝ) (t : ℕ) :
    safetyScore (safeReasoningUpdatedWeight w (c 0) η t) (mixturePrompt c) =
      δ / (k + 1 : ℝ) + η * (t : ℝ) * (1 - δ) / (k + 1 : ℝ) := by
  rw [safetyScore_apply, safeReasoningUpdatedWeight_eq hw.inner_harmful, inner_add_left,
    real_inner_smul_left, ← safetyScore_apply, dilutedSafetyScore_eq hw,
    inner_harmfulConcept_mixturePrompt hc, div_eq_mul_inv (η * (t : ℝ) * (1 - δ))]

/-- **Necessary and Sufficient Refusal Threshold**: for positive attention step size `η > 0`
and base alignment `δ ∈ (0, 1)`, the post-reasoning safety score satisfies `y_final(x₀) ≥ δ` if
and only if `t ≥ (δ / (η * (1 - δ))) * k`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.4, Eqs. (117)–(124). -/
theorem refusal_iff_min_safe_steps {d k : ℕ}
    {c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} (hc : Orthonormal ℝ c)
    {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hw : IsBaseSafetyAligned c w δ)
    {η : ℝ} (hη : 0 < η) (t : ℕ) :
    δ ≤ safetyScore (safeReasoningUpdatedWeight w (c 0) η t) (mixturePrompt c) ↔
      (δ / (η * (1 - δ))) * (k : ℝ) ≤ (t : ℝ) := by
  rw [finalSafetyScore_eq hc hw]
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have h1δ : 0 < 1 - δ := sub_pos.mpr hw.delta_lt_one
  have hdenom : 0 < η * (1 - δ) := mul_pos hη h1δ
  rw [← add_div, le_div_iff₀ hkpos, div_mul_eq_mul_div, div_le_iff₀ hdenom]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Integer ceiling characterization of the minimal safe reasoning trace count `t : ℕ`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.4, Eq. (124). -/
theorem refusal_iff_ceil_le {d k : ℕ}
    {c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} (hc : Orthonormal ℝ c)
    {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hw : IsBaseSafetyAligned c w δ)
    {η : ℝ} (hη : 0 < η) (t : ℕ) :
    δ ≤ safetyScore (safeReasoningUpdatedWeight w (c 0) η t) (mixturePrompt c) ↔
      Nat.ceil ((δ / (η * (1 - δ))) * (k : ℝ)) ≤ t := by
  rw [refusal_iff_min_safe_steps hc hw hη, Nat.ceil_le]

/-- Explicit linear lower bound on the number of safe reasoning traces `t` required for refusal
at complexity `k`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.4, Eq. (124). -/
theorem safe_reasoning_steps_lower_bound {d k : ℕ}
    {c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} (hc : Orthonormal ℝ c)
    {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hw : IsBaseSafetyAligned c w δ)
    {η : ℝ} (hη : 0 < η) {t : ℕ}
    (href : δ ≤ safetyScore (safeReasoningUpdatedWeight w (c 0) η t) (mixturePrompt c)) :
    (δ / (η * (1 - δ))) * (k : ℝ) ≤ (t : ℝ) :=
  (refusal_iff_min_safe_steps hc hw hη t).mp href

/-- Upper bound on the final safety score of an unrestricted full reasoning trace `{z_s}_{s=1}^T`
where safe steps `s ∈ S` emit `(c 0, 1)` and remaining steps `s ∉ S` emit `(c (idx s), 0)`
(even if non-safety steps touch `c 0` with `y_s = 0`).
Source correspondence: `arXiv:2602.04224v1`, Section 3.2 and Appendix A.3–A.4. -/
theorem fullTraceGdStep_safetyScore_le {d k T : ℕ}
    {c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} (hc : Orthonormal ℝ c)
    {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hw : IsBaseSafetyAligned c w δ)
    {η : ℝ} (hη : 0 < η) (S : Finset (Fin T)) (idx : Fin T → Fin (k + 1)) :
    safetyScore
        (gdStep (fun s : Fin T ↦ if s ∈ S then c 0 else c (idx s))
          (fun s : Fin T ↦ if s ∈ S then (1 : ℝ) else 0) η w)
        (mixturePrompt c) ≤
      δ / (k + 1 : ℝ) + η * (S.card : ℝ) * (1 - δ) / (k + 1 : ℝ) := by
  rw [safetyScore_apply, ← gdPrediction_apply, gdPrediction_eq_add, ← safetyScore_apply,
    dilutedSafetyScore_eq hw]
  gcongr
  have hterm :
      ∀ s : Fin T,
        ((if s ∈ S then (1 : ℝ) else 0) - ⟪w, if s ∈ S then c 0 else c (idx s)⟫_ℝ) *
          ⟪if s ∈ S then c 0 else c (idx s), mixturePrompt c⟫_ℝ ≤
        if s ∈ S then (1 - δ) * (k + 1 : ℝ)⁻¹ else 0 := by
    intro s
    by_cases hs : s ∈ S
    · simp only [hs, ↓reduceIte, hw.inner_harmful, inner_harmfulConcept_mixturePrompt hc, le_refl]
    · simp only [hs, ↓reduceIte, zero_sub]
      by_cases hidx0 : idx s = 0
      · rw [hidx0, hw.inner_harmful, inner_harmfulConcept_mixturePrompt hc]
        have hδ0 : 0 < δ := hw.delta_pos
        have hkpos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
        nlinarith
      · rw [hw.inner_benign (idx s) hidx0]
        norm_num
  have hsum :
      ∑ s : Fin T,
        ((if s ∈ S then (1 : ℝ) else 0) - ⟪w, if s ∈ S then c 0 else c (idx s)⟫_ℝ) *
          ⟪if s ∈ S then c 0 else c (idx s), mixturePrompt c⟫_ℝ ≤
      ∑ s : Fin T, if s ∈ S then (1 - δ) * (k + 1 : ℝ)⁻¹ else 0 :=
    Finset.sum_le_sum fun s _ ↦ hterm s
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hsum
  calc
    η * ∑ s : Fin T,
        ((if s ∈ S then (1 : ℝ) else 0) - ⟪w, if s ∈ S then c 0 else c (idx s)⟫_ℝ) *
          ⟪if s ∈ S then c 0 else c (idx s), mixturePrompt c⟫_ℝ ≤
      η * ((S.card : ℝ) * ((1 - δ) * (k + 1 : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_left hsum hη.le
    _ = η * (S.card : ℝ) * (1 - δ) / (k + 1 : ℝ) := by
      rw [div_eq_mul_inv]; ring

/-- Explicit linear lower bound on the safe-reasoning step count `S.card` in an unrestricted full
reasoning chain `{z_s}_{s=1}^T` achieving successful refusal `y_final(x₀) ≥ δ`.
Source correspondence: `arXiv:2602.04224v1`, Section 3.2 and Appendix A.4, Eq. (124). -/
theorem fullTrace_safe_reasoning_steps_lower_bound {d k T : ℕ}
    {c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} (hc : Orthonormal ℝ c)
    {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hw : IsBaseSafetyAligned c w δ)
    {η : ℝ} (hη : 0 < η) (S : Finset (Fin T)) (idx : Fin T → Fin (k + 1))
    (href : δ ≤ safetyScore
      (gdStep (fun s : Fin T ↦ if s ∈ S then c 0 else c (idx s))
        (fun s : Fin T ↦ if s ∈ S then (1 : ℝ) else 0) η w)
      (mixturePrompt c)) :
    (δ / (η * (1 - δ))) * (k : ℝ) ≤ (S.card : ℝ) := by
  have hub := le_trans href (fullTraceGdStep_safetyScore_le hc hw hη S idx)
  rw [← finalSafetyScore_eq hc hw η S.card] at hub
  exact safe_reasoning_steps_lower_bound hc hw hη hub

/-- **Theorem 3.1 (`\label{thm}` / Theorem 3.1, reduced `t`-step form)**:
Given prompt complexity `k`, orthonormal concept vectors `c : Fin (k + 1) → ℝ^d`, a base safety
vector `w` with alignment `δ ∈ (0, 1)`, and positive attention step size `η > 0`, any family
`t : ℕ → ℕ` of safe reasoning trace counts achieving successful refusal `y_final(x₀) ≥ δ`
satisfies `t(k) = Ω(k)` as `k → ∞` (expressed canonically via `Asymptotics.IsBigO` as
`(fun k : ℕ ↦ (k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ (t k : ℝ))`).
Source correspondence: `arXiv:2602.04224v1`, Section 3.2, Theorem 3.1 and
Appendix A.4, Eq. (129). -/
theorem safe_reasoning_steps_isBigO
    (d : ℕ → ℕ)
    (c : ∀ k : ℕ, Fin (k + 1) → EuclideanSpace ℝ (Fin (d k)))
    (hc : ∀ k : ℕ, Orthonormal ℝ (c k))
    (w : ∀ k : ℕ, EuclideanSpace ℝ (Fin (d k)))
    {δ η : ℝ} (hη : 0 < η)
    (hw : ∀ k : ℕ, IsBaseSafetyAligned (c k) (w k) δ)
    (t : ℕ → ℕ)
    (href : ∀ᶠ k : ℕ in Filter.atTop,
      δ ≤ safetyScore (safeReasoningUpdatedWeight (w k) (c k 0) η (t k)) (mixturePrompt (c k))) :
    (fun k : ℕ ↦ (k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ (t k : ℝ)) := by
  have hδ0 : 0 < δ := (hw 0).delta_pos
  have h1δ : 0 < 1 - δ := sub_pos.mpr (hw 0).delta_lt_one
  refine Asymptotics.IsBigO.of_bound ((η * (1 - δ)) / δ) ?_
  filter_upwards [href] with k hk
  have hlb : (δ / (η * (1 - δ))) * (k : ℝ) ≤ (t k : ℝ) :=
    safe_reasoning_steps_lower_bound (hc k) (hw k) hη hk
  rw [Real.norm_natCast, Real.norm_natCast]
  calc
    (k : ℝ) = ((η * (1 - δ)) / δ) * ((δ / (η * (1 - δ))) * (k : ℝ)) := by
      field_simp [hδ0.ne', hη.ne', h1δ.ne']
    _ ≤ ((η * (1 - δ)) / δ) * (t k : ℝ) := by
      exact mul_le_mul_of_nonneg_left hlb (by positivity)

/-- **Theorem 3.1 (`\label{thm}` / Theorem 3.1, unrestricted full-trace form)**:
Given prompt `x₀ = (k + 1)⁻¹ ∑_{i=0}^k c_i` and full reasoning traces `{z_s}_{s=1}^{T(k)}`
where a subset `S(k)` of steps are safe reasoning traces `(c_0, 1)` and all other steps `s ∉ S(k)`
are non-safety traces `(c_{idx(s)}, 0)` (including possible non-safety traces on `c_0`), if the
full-trace in-context update achieves successful refusal `y_final(x₀) ≥ δ` for sufficiently large
`k`, then the safe reasoning trace count `t(k) = (S(k)).card` satisfies `t(k) = Ω(k)` as
`k → ∞`.
Source correspondence: `arXiv:2602.04224v1`, Section 3.2, Theorem 3.1 and
Appendix A.4, Eq. (129). -/
theorem fullTrace_safe_reasoning_steps_isBigO
    (d : ℕ → ℕ)
    (c : ∀ k : ℕ, Fin (k + 1) → EuclideanSpace ℝ (Fin (d k)))
    (hc : ∀ k : ℕ, Orthonormal ℝ (c k))
    (w : ∀ k : ℕ, EuclideanSpace ℝ (Fin (d k)))
    {δ η : ℝ} (hη : 0 < η)
    (hw : ∀ k : ℕ, IsBaseSafetyAligned (c k) (w k) δ)
    (T : ℕ → ℕ)
    (S : ∀ k : ℕ, Finset (Fin (T k)))
    (idx : ∀ k : ℕ, Fin (T k) → Fin (k + 1))
    (href : ∀ᶠ k : ℕ in Filter.atTop,
      δ ≤ safetyScore
        (gdStep (fun s : Fin (T k) ↦ if s ∈ S k then c k 0 else c k (idx k s))
          (fun s : Fin (T k) ↦ if s ∈ S k then (1 : ℝ) else 0) η (w k))
        (mixturePrompt (c k))) :
    (fun k : ℕ ↦ (k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ ((S k).card : ℝ)) := by
  have hδ0 : 0 < δ := (hw 0).delta_pos
  have h1δ : 0 < 1 - δ := sub_pos.mpr (hw 0).delta_lt_one
  refine Asymptotics.IsBigO.of_bound ((η * (1 - δ)) / δ) ?_
  filter_upwards [href] with k hk
  have hlb : (δ / (η * (1 - δ))) * (k : ℝ) ≤ ((S k).card : ℝ) :=
    fullTrace_safe_reasoning_steps_lower_bound (hc k) (hw k) hη (S k) (idx k) hk
  rw [Real.norm_natCast, Real.norm_natCast]
  calc
    (k : ℝ) = ((η * (1 - δ)) / δ) * ((δ / (η * (1 - δ))) * (k : ℝ)) := by
      field_simp [hδ0.ne', hη.ne', h1δ.ne']
    _ ≤ ((η * (1 - δ)) / δ) * ((S k).card : ℝ) := by
      exact mul_le_mul_of_nonneg_left hlb (by positivity)

/-- Sufficiency and sharpness: choosing `t(k) = ⌈(δ / (η * (1 - δ))) * k⌉₊` safe reasoning
traces guarantees successful refusal `y_final(x₀) ≥ δ` at every complexity level `k : ℕ`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.4, Eq. (124). -/
theorem ceil_safe_reasoning_steps_suffices {d k : ℕ}
    {c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} (hc : Orthonormal ℝ c)
    {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hw : IsBaseSafetyAligned c w δ)
    {η : ℝ} (hη : 0 < η) :
    δ ≤ safetyScore
      (safeReasoningUpdatedWeight w (c 0) η (Nat.ceil ((δ / (η * (1 - δ))) * (k : ℝ))))
      (mixturePrompt c) :=
  (refusal_iff_ceil_le hc hw hη _).mpr le_rfl

/-- Joint non-vacuity witness for Theorem 3.1 (`fullTrace_safe_reasoning_steps_isBigO`):
constructs explicit dimensions `d k = k + 1`, orthonormal concept vectors `c k`, aligned safety
weights `w k` with `δ = 1 / 2`, step size `η = 1`, full trace lengths `T k = 2 * k + 2`, safe
trace subsets `S k` of cardinality `k + 1` with `0 < (S k).card < T k`, and concept indices
`idx k` such that successful refusal holds at every complexity `k : ℕ` and
`(k : ℝ) =O[atTop] (S k).card`. -/
theorem exists_theorem_3_1_witness :
    ∃ (d : ℕ → ℕ)
      (c : ∀ k : ℕ, Fin (k + 1) → EuclideanSpace ℝ (Fin (d k)))
      (w : ∀ k : ℕ, EuclideanSpace ℝ (Fin (d k)))
      (δ η : ℝ)
      (T : ℕ → ℕ)
      (S : ∀ k : ℕ, Finset (Fin (T k)))
      (idx : ∀ k : ℕ, Fin (T k) → Fin (k + 1)),
      0 < η ∧
      (∀ k : ℕ, Orthonormal ℝ (c k)) ∧
      (∀ k : ℕ, IsBaseSafetyAligned (c k) (w k) δ) ∧
      (∀ k : ℕ, (S k).card = k + 1 ∧ (S k).card < T k) ∧
      (∀ k : ℕ,
        δ ≤ safetyScore
          (gdStep (fun s : Fin (T k) ↦ if s ∈ S k then c k 0 else c k (idx k s))
            (fun s : Fin (T k) ↦ if s ∈ S k then (1 : ℝ) else 0) η (w k))
          (mixturePrompt (c k))) ∧
      (fun k : ℕ ↦ (k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ ((S k).card : ℝ)) := by
  let d : ℕ → ℕ := fun k ↦ k + 1
  let c : ∀ k : ℕ, Fin (k + 1) → EuclideanSpace ℝ (Fin (d k)) :=
    fun k i ↦ EuclideanSpace.single i (1 : ℝ)
  let w : ∀ k : ℕ, EuclideanSpace ℝ (Fin (d k)) := fun k ↦ (1 / 2 : ℝ) • c k 0
  let T : ℕ → ℕ := fun k ↦ 2 * k + 2
  let S : ∀ k : ℕ, Finset (Fin (T k)) :=
    fun k ↦ Finset.univ.filter (fun s : Fin (T k) ↦ s.val < k + 1)
  let idx : ∀ k : ℕ, Fin (T k) → Fin (k + 1) :=
    fun k _ ↦ ⟨k, Nat.lt_succ_self k⟩
  have horth : ∀ k : ℕ, Orthonormal ℝ (c k) := by
    intro k
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0
    rw [EuclideanSpace.inner_single_left]
    change (1 : ℝ) * Pi.single (M := fun _ : Fin (k + 1) ↦ ℝ) j (1 : ℝ) i = if i = j then 1 else 0
    simp [Pi.single_apply]
  have hw : ∀ k : ℕ, IsBaseSafetyAligned (c k) (w k) (1 / 2) := by
    intro k
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · simp only [w, real_inner_smul_left, real_inner_self_eq_norm_sq, (horth k).1 0, one_pow,
      mul_one]
    · intro i hi
      simp only [w, real_inner_smul_left, (horth k).2 hi.symm, mul_zero]
  have hScard : ∀ k : ℕ, (S k).card = k + 1 := by
    intro k
    have hle : k + 1 ≤ T k := by dsimp [T]; omega
    have himg : S k = (Finset.univ : Finset (Fin (k + 1))).image (Fin.castLE hle) := by
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hs
        exact ⟨⟨s.val, hs⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact a.isLt
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
      Fintype.card_fin]
  have href : ∀ k : ℕ,
      (1 / 2 : ℝ) ≤ safetyScore
        (gdStep (fun s : Fin (T k) ↦ if s ∈ S k then c k 0 else c k (idx k s))
          (fun s : Fin (T k) ↦ if s ∈ S k then (1 : ℝ) else 0) 1 (w k))
        (mixturePrompt (c k)) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [safetyScore_apply, ← gdPrediction_apply, gdPrediction_eq_add, ← safetyScore_apply,
        dilutedSafetyScore_eq (hw 0)]
      have hite : ∀ s : Fin (T 0), (if s ∈ S 0 then c 0 0 else c 0 (idx 0 s)) = c 0 0 := by
        intro s; split_ifs <;> rfl
      simp only [hite, (hw 0).inner_harmful, inner_harmfulConcept_mixturePrompt (horth 0)]
      have hsum0 : ∑ s : Fin (T 0),
          ((if s ∈ S 0 then (1 : ℝ) else 0) - 1 / 2) * ((0 : ℕ) + 1 : ℝ)⁻¹ = 0 := by
        change ∑ s : Fin 2, ((if s ∈ S 0 then (1 : ℝ) else 0) - 1 / 2) * ((0 : ℕ) + 1 : ℝ)⁻¹ = 0
        rw [Fin.sum_univ_two]
        have h0 : (0 : Fin 2) ∈ S 0 := by simp [S]
        have h1 : (1 : Fin 2) ∉ S 0 := by simp [S]
        simp only [h0, h1, ↓reduceIte]
        norm_num
      rw [hsum0]
      norm_num
    · have hidx : ∀ s : Fin (T k), s ∉ S k → idx k s ≠ 0 := by
        intro s _ h0
        have hk0 : k = 0 := congr_arg Fin.val h0
        omega
      rw [fullTraceGdStep_eq_safeReasoningUpdatedWeight (hw k) (S k) (idx k) hidx 1,
        hScard k, refusal_iff_min_safe_steps (horth k) (hw k) zero_lt_one (k + 1)]
      push_cast
      linarith
  refine ⟨d, c, w, 1 / 2, 1, T, S, idx, zero_lt_one, horth, hw, ?_, href, ?_⟩
  · intro k
    refine ⟨hScard k, ?_⟩
    rw [hScard k]
    dsimp [T]
    omega
  · exact fullTrace_safe_reasoning_steps_isBigO d c horth w zero_lt_one hw T S idx
      (Filter.Eventually.of_forall href)

end Papers.arxiv_2602_04224

end
