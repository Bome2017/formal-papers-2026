module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Shariat, Matt Hoogsteder-Riera, Marco
   Tomamichel, "Monotonicity of the Rényi channel capacity under non-signaling assisted channel
   simulation", arXiv:2609.34213 (v2), https://arxiv.org/abs/2609.34213. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34213.MonotonicityAlphaGtOne
public import Papers.arxiv_2609_34213.MonotonicityAlphaInf
public import Papers.arxiv_2609_34213.MonotonicityAlphaLtOne
public import Papers.arxiv_2609_34213.MonotonicityAlphaOne
public import Papers.arxiv_2609_34213.MonotonicityAlphaZero
public import Papers.arxiv_2609_34213.NonSignaling

/-!
# Main Theorem: Monotonicity of Rényi Channel Capacity for All Orders $\alpha \in [0, \infty]$

Formalization of Section 3.6 (`sec7main.tex`):
Theorem 1 (`\label{thm:main}`, `\eqref{eq:main-theorem}`), uniting the five order regimes
($\alpha = 0$, $0 < \alpha < 1$, $\alpha = 1$, $1 < \alpha < \infty$, and $\alpha = \infty$) to
establish $R_\alpha(W') \le R_\alpha(W)$ for every extended order $\alpha \in [0, \infty]$ whenever
$W'$ is non-signaling simulable from $W$.

## Main declarations

- `renyiCapacity_le_of_nonSignalingSimulable`: Theorem 1, $R_\alpha(W') \le R_\alpha(W)$ for all
  $\alpha \in [0, \infty]$.

## Source correspondence

- `sec7main.tex` (Section 3.6):
  - Theorem 1 (`\label{thm:main}`, `\eqref{eq:main-theorem}`):
    `renyiCapacity_le_of_nonSignalingSimulable`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open InformationTheory

namespace Papers.arxiv_2609_34213

/-! ### Theorem 1: Monotonicity of Rényi channel capacity across $\alpha \in [0, \infty]$ -/

section MainTheorem

/-- **Main Theorem: Monotonicity of Rényi channel capacity under non-signaling simulation**
(Theorem 1, `\eqref{eq:main-theorem}`): if a simulator channel
`W' : DiscreteChannel X' Y'` is non-signaling simulable from a base channel
`W : DiscreteChannel X Y`, then for every extended Rényi order $\alpha \in [0, \infty]$,
$$R_\alpha(W') \le R_\alpha(W).$$ -/
theorem renyiCapacity_le_of_nonSignalingSimulable {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    {W' : DiscreteChannel X' Y'} {W : DiscreteChannel X Y}
    (h : NonSignalingSimulable W' W) (α : ℝ≥0∞) :
    renyiCapacity α W' ≤ renyiCapacity α W := by
  by_cases h0 : α = 0
  · subst h0
    exact renyiCapacity_zero_le_of_nonSignalingSimulable h
  by_cases h1 : α = 1
  · subst h1
    rw [renyiCapacity_one_eq_natInfoCapacity, renyiCapacity_one_eq_natInfoCapacity]
    exact natInfoCapacity_le_of_nonSignalingSimulable h
  by_cases htop : α = ⊤
  · subst htop
    exact renyiCapacity_top_le_of_nonSignalingSimulable h
  have hr₀ : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  have hr₁ : α.toReal ≠ 1 := fun hEq ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 hEq)
  have hα_eq : ENNReal.ofReal α.toReal = α := ENNReal.ofReal_toReal htop
  rw [← hα_eq]
  rcases lt_or_gt_of_ne hr₁ with hlt | hgt
  · exact renyiCapacity_le_of_nonSignalingSimulable_of_lt_one h hr₀ hlt
  · exact renyiCapacity_le_of_nonSignalingSimulable_of_one_lt h hgt

end MainTheorem

end Papers.arxiv_2609_34213

end
