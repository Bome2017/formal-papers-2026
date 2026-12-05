module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Shariat, Matt Hoogsteder-Riera, Marco
   Tomamichel, "Monotonicity of the Rényi channel capacity under non-signaling assisted channel
   simulation", arXiv:2609.34213 (v1), https://arxiv.org/abs/2609.34213. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RenyiCapacity.Continuity
public import PaperLib.InformationTheory.RenyiCapacity.Endpoints
public import Papers.arxiv_2609_34213.MonotonicityAlphaLtOne
public import Papers.arxiv_2609_34213.NonSignaling

/-!
# Monotonicity of Rényi Channel Capacity at Order $\alpha = 0$

Formalization of Section 3.5 (`sec6.1alpha0.tex`): Lemma 5, extending monotonicity
$R_\alpha(W') \le R_\alpha(W)$ from $0 < \alpha < 1$ to the zero-error endpoint $\alpha = 0$
via right-continuity $\lim_{\alpha \downarrow 0} R_\alpha(W) = R_0(W)$, together with its
fractional packing and transversal number formulations `\eqref{eq:R0}`–`\eqref{eq:R0-packing}`.

## Main declarations

- `renyiCapacity_zero_le_of_nonSignalingSimulable`: Lemma 5, $R_0(W') \le R_0(W)$ under
  non-signaling simulation.
- `Papers.arxiv_2609_34213.fractionalPackingNumber_le_of_nonSignalingSimulable`:
  $\alpha^*(W') \le \alpha^*(W)$ under non-signaling simulation (`\eqref{eq:R0-packing}`).

## Source correspondence

- `sec6.1alpha0.tex` (Section 3.5):
  - `\eqref{eq:R0}`, `\eqref{eq:R0-packing}`: connected via
    `InformationTheory.renyiCapacity_zero_eq_neg_log_min_max` and
    `InformationTheory.renyiCapacity_zero_eq_log_fractionalPackingNumber`.
  - Lemma 5 (`\label{lem:alphaeq0}`, `\eqref{eq:lemma-alphaeq0}`):
    `renyiCapacity_zero_le_of_nonSignalingSimulable`,
    `fractionalPackingNumber_le_of_nonSignalingSimulable`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory

namespace Papers.arxiv_2609_34213

/-! ### Monotonicity at $\alpha = 0$ by right-continuity from $(0, 1)$ -/

section MonotonicityZero

/-- **Monotonicity of order-$0$ Rényi channel capacity** (Lemma 5):
if `W'` is non-signaling simulable from `W`, then $R_0(W') \le R_0(W)$. -/
theorem renyiCapacity_zero_le_of_nonSignalingSimulable {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    {W' : DiscreteChannel X' Y'} {W : DiscreteChannel X Y}
    (h : NonSignalingSimulable W' W) :
    renyiCapacity 0 W' ≤ renyiCapacity 0 W := by
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      renyiCapacity (ENNReal.ofReal α) W' ≤ renyiCapacity (ENNReal.ofReal α) W :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun α hα ↦
      renyiCapacity_le_of_nonSignalingSimulable_of_lt_one h hα.1 hα.2
  exact le_of_tendsto_of_tendsto
    (tendsto_renyiCapacity_ofReal_nhdsGT_zero W')
    (tendsto_renyiCapacity_ofReal_nhdsGT_zero W) hev

private theorem fractionalPackingNumber_pos {A B : Type*} [Fintype A] [Nonempty A]
    (K : DiscreteChannel A B) : 0 < fractionalPackingNumber K := by
  classical
  let a₀ : A := Classical.arbitrary A
  let u₀ : A → ℝ := fun a ↦ if a = a₀ then 1 else 0
  have hu₀0 : ∀ a, 0 ≤ u₀ a := fun a ↦ by dsimp [u₀]; split_ifs <;> norm_num
  have hu₀1 : ∀ b, ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < K a b), u₀ a ≤ 1 := fun b ↦ by
    calc ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < K a b), u₀ a
        ≤ ∑ a : A, u₀ a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hu₀0 _
      _ = 1 := by simp [u₀]
  have h1 : (1 : ℝ) ≤ fractionalPackingNumber K := by
    calc (1 : ℝ) = ∑ a : A, u₀ a := by simp [u₀]
      _ ≤ fractionalPackingNumber K := le_fractionalPackingNumber K hu₀0 hu₀1
  linarith

/-- **Monotonicity of the fractional packing number** (`\eqref{eq:R0-packing}`): if `W'` is
non-signaling simulable from `W` (with `Nonempty X'`), then
$$\alpha^*(W') \le \alpha^*(W).$$ -/
theorem fractionalPackingNumber_le_of_nonSignalingSimulable {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Nonempty X'] [Fintype Y'] [Nonempty Y]
    {W' : DiscreteChannel X' Y'} {W : DiscreteChannel X Y}
    (h : NonSignalingSimulable W' W) :
    fractionalPackingNumber W' ≤ fractionalPackingNumber W := by
  have hlog : Real.log (fractionalPackingNumber W') ≤ Real.log (fractionalPackingNumber W) := by
    rw [← renyiCapacity_zero_eq_log_fractionalPackingNumber,
      ← renyiCapacity_zero_eq_log_fractionalPackingNumber]
    exact renyiCapacity_zero_le_of_nonSignalingSimulable h
  obtain ⟨B, rfl⟩ := h
  have : Nonempty X := (B.backwardMarginal (Classical.arbitrary X')).support_nonempty.nonempty
  exact (Real.log_le_log_iff
    (fractionalPackingNumber_pos (B.simulatedChannel W))
    (fractionalPackingNumber_pos W)).1 hlog

end MonotonicityZero

end Papers.arxiv_2609_34213

end
