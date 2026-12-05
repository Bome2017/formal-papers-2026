module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Chen, Shun Watanabe, Lei Yu, "On The
   Most Discriminative Boolean Functions for Correlated Sources", arXiv:2607.28162 (v1),
   https://arxiv.org/abs/2607.28162v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.CorrelatedSources.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Relaxed KL Divergence Optimization Setup for Biased Correlated Boolean Sources

Formalization of the Fourier-coefficient relaxation setup from Section 3.4
(`\subsection{Remarks on the Remaining Case}`) of Jun Chen, Shun Watanabe, and Lei Yu, *On The Most
Discriminative Boolean Functions for Correlated Sources* (`arXiv:2607.28162v1`).

## Main declarations

- **Fourier sign partition, WLOG marginal ordering, and Fourier constraints**:
  `posCoeffSupport`, `negCoeffSupport`, `disjoint_posCoeffSupport_negCoeffSupport`,
  `crossCorrCoeff_eq_pos_add_neg`, `exists_wlog_marginalPos_ordered`, `fourier_crossCorr_bounds`,
  `fourier_l1_cross_le_sqrt_marginals`.
- **Relaxed feasible set and output distribution**: `relaxedTheta`, `relaxedTheta_zero`,
  `relaxedCoeffSet`, `relaxedJointMeasure`, `isProbabilityMeasure_relaxedJointMeasure`,
  `fourierProd_mem_relaxedCoeffSet`, `realOutputJointMeasure_eq_relaxedJointMeasure`,
  `klDiv_le_sSup_relaxed`.

## Source correspondence

`Most-Discriminative-Function.tex`, Section 3.4
(`\subsection{Remarks on the Remaining Case}`), equations
`\eqref{eq:Fourier-coefficient-constraint-1}`, `\eqref{eq:Fourier-coefficient-constraint-2}`,
`\eqref{eq:condition-z}`, `\eqref{eq:condition-z-2}`, and `\eqref{eq:relaxed-optimization}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2607_28162

open MeasureTheory ProbabilityTheory Real Set BooleanFunction
open scoped BigOperators BooleanFunction ENNReal
open InformationTheory (klDiv klDiv_map_le)
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" n "]" => (Fin n → Bool)

private lemma klDiv_map_leftInv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {φ : α → β} {ψ : β → α}
    (hφ : Measurable φ) (hψ : Measurable ψ) (hinv : ∀ x, ψ (φ x) = x) :
    klDiv (μ.map φ) (ν.map φ) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν hφ) ?_
  have hm (m : Measure α) : (m.map φ).map ψ = m := by
    rw [Measure.map_map hψ hφ, show ψ ∘ φ = id from funext hinv, Measure.map_id]
  simpa only [hm μ, hm ν] using klDiv_map_le (μ.map φ) (ν.map φ) hψ

/-! ### Fourier Sign Partition, WLOG Marginal Ordering, and Constraints -/
section FourierConstraints
/-- Nonempty subsets $S \subseteq \mathrm{Fin}\,n$ where $\widehat{f}(S)\widehat{g}(S) \ge 0$. -/
def posCoeffSupport {n : ℕ} (f g : Ω[n] → ℝ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S ↦ S.Nonempty ∧ 0 ≤ fourierCoeff f S * fourierCoeff g S)

/-- Definitional unfolding of `posCoeffSupport`. -/
lemma posCoeffSupport_def {n : ℕ} (f g : Ω[n] → ℝ) : posCoeffSupport f g =
    Finset.univ.filter (fun S ↦ S.Nonempty ∧ 0 ≤ fourierCoeff f S * fourierCoeff g S) := rfl

/-- Membership characterization of `posCoeffSupport`. -/
@[simp, grind =] lemma mem_posCoeffSupport {n : ℕ} {f g : Ω[n] → ℝ} {S : Finset (Fin n)} :
    S ∈ posCoeffSupport f g ↔ S.Nonempty ∧ 0 ≤ fourierCoeff f S * fourierCoeff g S := by
  simp [posCoeffSupport_def]

/-- Nonempty subsets $S \subseteq \mathrm{Fin}\,n$ where $\widehat{f}(S)\widehat{g}(S) < 0$. -/
def negCoeffSupport {n : ℕ} (f g : Ω[n] → ℝ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S ↦ S.Nonempty ∧ fourierCoeff f S * fourierCoeff g S < 0)

/-- Definitional unfolding of `negCoeffSupport`. -/
lemma negCoeffSupport_def {n : ℕ} (f g : Ω[n] → ℝ) : negCoeffSupport f g =
    Finset.univ.filter (fun S ↦ S.Nonempty ∧ fourierCoeff f S * fourierCoeff g S < 0) := rfl

/-- Membership characterization of `negCoeffSupport`. -/
@[simp, grind =] lemma mem_negCoeffSupport {n : ℕ} {f g : Ω[n] → ℝ} {S : Finset (Fin n)} :
    S ∈ negCoeffSupport f g ↔ S.Nonempty ∧ fourierCoeff f S * fourierCoeff g S < 0 := by
  simp [negCoeffSupport_def]

/-- The positive and negative Fourier product supports are disjoint. -/
theorem disjoint_posCoeffSupport_negCoeffSupport {n : ℕ} (f g : Ω[n] → ℝ) :
    Disjoint (posCoeffSupport f g) (negCoeffSupport f g) := Finset.disjoint_left.mpr fun _ hP hN ↦
  not_lt_of_ge (mem_posCoeffSupport.mp hP).2 (mem_negCoeffSupport.mp hN).2

private lemma posCoeffSupport_union_negCoeffSupport {n : ℕ} (f g : Ω[n] → ℝ) :
    posCoeffSupport f g ∪ negCoeffSupport f g =
      Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty) := by
  ext S; simp only [Finset.mem_union, mem_posCoeffSupport, mem_negCoeffSupport, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hS ↦ (le_or_gt 0 _).imp (⟨hS, ·⟩) (⟨hS, ·⟩)⟩

/-- Decomposition of the cross-correlation parameter $\theta_\rho(f, g)$ into positive and
negative Fourier product supports. -/
theorem crossCorrCoeff_eq_pos_add_neg {n : ℕ} (f g : Ω[n] → ℝ) (ρ : ℝ) :
    crossCorrCoeff f g ρ =
      (1 / 4 : ℝ) * ∑ S ∈ posCoeffSupport f g, fourierCoeff f S * fourierCoeff g S * ρ ^ S.card +
        (1 / 4 : ℝ) * ∑ S ∈ negCoeffSupport f g,
          fourierCoeff f S * fourierCoeff g S * ρ ^ S.card := by
  rw [crossCorrCoeff_eq_sum, ← posCoeffSupport_union_negCoeffSupport f g,
    Finset.sum_union (disjoint_posCoeffSupport_negCoeffSupport f g), add_div]
  congr 1 <;> [rw [div_eq_inv_mul]; rw [div_eq_inv_mul]] <;>
    (rw [one_div]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma isBoolValued_neg_fun {n : ℕ} {f : Ω[n] → ℝ} (hf : IsBoolValued f) :
    IsBoolValued (fun x ↦ -f x) := fun x ↦
  (hf x).elim (fun h ↦ Or.inr (by simp [h])) (fun h ↦ Or.inl (by simp [h]))

private lemma marginalPos_le_one {n : ℕ} {f : Ω[n] → ℝ} (hf : IsBoolValued f) :
    marginalPos f ≤ 1 := by
  have h1 := parseval f; rw [hf.cubeExpect_sq] at h1
  have hsq : fourierCoeff f ∅ ^ 2 ≤ 1 := by
    linarith [Finset.single_le_sum (f := fun S : Finset (Fin n) ↦ fourierCoeff f S ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ∅)]
  have h1m : fourierCoeff f ∅ ≤ 1 := by nlinarith [hsq]
  rw [marginalPos_def]; linarith

private lemma klDiv_realOutputJointMeasure_neg_left {n : ℕ} (f g : Ω[n] → ℝ)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    klDiv (realOutputJointMeasure (fun x ↦ -f x) g ρ₀ hρ₀)
        (realOutputJointMeasure (fun x ↦ -f x) g ρ₁ hρ₁) =
      klDiv (realOutputJointMeasure f g ρ₀ hρ₀) (realOutputJointMeasure f g ρ₁ hρ₁) := by
  have hm (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : realOutputJointMeasure (fun x ↦ -f x) g ρ hρ =
      (realOutputJointMeasure f g ρ hρ).map (Prod.map Neg.neg id) := by
    rw [realOutputJointMeasure_def, realOutputJointMeasure_def,
      Measure.map_map (measurable_neg.prodMap measurable_id) (measurable_of_finite _)]; rfl
  rw [hm ρ₀ hρ₀, hm ρ₁ hρ₁]; exact klDiv_map_leftInv _ _ (measurable_neg.prodMap measurable_id)
    (measurable_neg.prodMap measurable_id) fun ⟨_, _⟩ ↦ by simp

private lemma klDiv_realOutputJointMeasure_neg_right {n : ℕ} (f g : Ω[n] → ℝ)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    klDiv (realOutputJointMeasure f (fun y ↦ -g y) ρ₀ hρ₀)
        (realOutputJointMeasure f (fun y ↦ -g y) ρ₁ hρ₁) =
      klDiv (realOutputJointMeasure f g ρ₀ hρ₀) (realOutputJointMeasure f g ρ₁ hρ₁) := by
  have hm (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : realOutputJointMeasure f (fun y ↦ -g y) ρ hρ =
      (realOutputJointMeasure f g ρ hρ).map (Prod.map id Neg.neg) := by
    rw [realOutputJointMeasure_def, realOutputJointMeasure_def,
      Measure.map_map (measurable_id.prodMap measurable_neg) (measurable_of_finite _)]; rfl
  rw [hm ρ₀ hρ₀, hm ρ₁ hρ₁]; exact klDiv_map_leftInv _ _ (measurable_id.prodMap measurable_neg)
    (measurable_id.prodMap measurable_neg) fun ⟨_, _⟩ ↦ by simp

/-- Without loss of generality, by sign negation and swapping $(f, g)$, the marginal probabilities
satisfy $1 / 2 \le a_1 \le b_1 \le 1$ while preserving the output KL divergence for all
$\rho_0, \rho_1 \in [-1, 1]$. -/
theorem exists_wlog_marginalPos_ordered {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) :
    ∃ f' g' : Ω[n] → ℝ, IsBoolValued f' ∧ IsBoolValued g' ∧
      1 / 2 ≤ marginalPos f' ∧ marginalPos f' ≤ marginalPos g' ∧ marginalPos g' ≤ 1 ∧
      ∀ {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1),
        klDiv (realOutputJointMeasure f g ρ₀ hρ₀) (realOutputJointMeasure f g ρ₁ hρ₁) =
          klDiv (realOutputJointMeasure f' g' ρ₀ hρ₀) (realOutputJointMeasure f' g' ρ₁ hρ₁) := by
  let f₁ : Ω[n] → ℝ := if 1 / 2 ≤ marginalPos f then f else fun x ↦ -f x
  let g₁ : Ω[n] → ℝ := if 1 / 2 ≤ marginalPos g then g else fun y ↦ -g y
  have hf₁ : IsBoolValued f₁ := by
    dsimp [f₁]; split_ifs <;> [exact hf; exact isBoolValued_neg_fun hf]
  have hg₁ : IsBoolValued g₁ := by
    dsimp [g₁]; split_ifs <;> [exact hg; exact isBoolValued_neg_fun hg]
  have hmf₁ : 1 / 2 ≤ marginalPos f₁ := by
    dsimp [f₁]; split_ifs with h
    · exact h
    · rw [marginalPos_def, fourierCoeff_neg]; rw [marginalPos_def] at h; linarith
  have hmg₁ : 1 / 2 ≤ marginalPos g₁ := by
    dsimp [g₁]; split_ifs with h
    · exact h
    · rw [marginalPos_def, fourierCoeff_neg]; rw [marginalPos_def] at h; linarith
  have hkl₁ : ∀ {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1),
      klDiv (realOutputJointMeasure f g ρ₀ hρ₀) (realOutputJointMeasure f g ρ₁ hρ₁) =
        klDiv (realOutputJointMeasure f₁ g₁ ρ₀ hρ₀) (realOutputJointMeasure f₁ g₁ ρ₁ hρ₁) := by
    intro ρ₀ ρ₁ hρ₀ hρ₁; dsimp [f₁, g₁]
    split_ifs <;> simp only [klDiv_realOutputJointMeasure_neg_left,
      klDiv_realOutputJointMeasure_neg_right]
  by_cases hord : marginalPos f₁ ≤ marginalPos g₁
  · exact ⟨f₁, g₁, hf₁, hg₁, hmf₁, hord, marginalPos_le_one hg₁, hkl₁⟩
  · refine ⟨g₁, f₁, hg₁, hf₁, hmg₁, le_of_not_ge hord, marginalPos_le_one hf₁, fun hρ₀ hρ₁ ↦ ?_⟩
    rw [hkl₁ hρ₀ hρ₁, ← realOutputJointMeasure_swap f₁ g₁ _ hρ₀,
      ← realOutputJointMeasure_swap f₁ g₁ _ hρ₁]
    exact (klDiv_map_leftInv _ _ measurable_swap measurable_swap fun ⟨_, _⟩ ↦ rfl).symm

/-- Nonnegativity of joint output probabilities implies the Fourier cross-correlation bounds
$-a_{-1} b_{-1} \le \theta_\rho(f, g) \le a_1 b_{-1}$ for every $\rho \in [-1, 1]$. -/
theorem fourier_crossCorr_bounds {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    -marginalNeg f * marginalNeg g ≤ crossCorrCoeff f g ρ ∧
      crossCorrCoeff f g ρ ≤ marginalPos f * marginalNeg g := by
  have hmm := realOutputJointMeasure_real_singleton_boolSign hf hg ρ hρ true true
  have hpm := realOutputJointMeasure_real_singleton_boolSign hf hg ρ hρ false true
  simp only [boolSign_false, boolSign_true, ↓reduceIte, Bool.false_eq_true] at hmm hpm
  exact ⟨by linarith [measureReal_nonneg (μ := realOutputJointMeasure f g ρ hρ) (s := {(-1, -1)})],
    by linarith [measureReal_nonneg (μ := realOutputJointMeasure f g ρ hρ) (s := {(1, -1)})]⟩

/-- Cauchy–Schwarz upper bound on the $\ell^1$ sum of non-constant Fourier coefficient products
of Boolean-valued ($\pm 1$) functions:
$\frac{1}{4}\sum_{S \in \mathcal{P}} \widehat{f}(S)\widehat{g}(S) -
\frac{1}{4}\sum_{S \in \mathcal{N}} \widehat{f}(S)\widehat{g}(S) \le
\sqrt{a_1 a_{-1} b_1 b_{-1}}$. -/
theorem fourier_l1_cross_le_sqrt_marginals {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) :
    (1 / 4 : ℝ) * ∑ S ∈ posCoeffSupport f g, fourierCoeff f S * fourierCoeff g S -
      (1 / 4 : ℝ) * ∑ S ∈ negCoeffSupport f g, fourierCoeff f S * fourierCoeff g S ≤
      Real.sqrt (marginalPos f * marginalNeg f * marginalPos g * marginalNeg g) := by
  let s := Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty)
  have hsplit : (1 / 4 : ℝ) * ∑ S ∈ posCoeffSupport f g, fourierCoeff f S * fourierCoeff g S -
      (1 / 4 : ℝ) * ∑ S ∈ negCoeffSupport f g, fourierCoeff f S * fourierCoeff g S =
      (1 / 4 : ℝ) * ∑ S ∈ s, |fourierCoeff f S| * |fourierCoeff g S| := by
    have hP : ∑ S ∈ posCoeffSupport f g, fourierCoeff f S * fourierCoeff g S =
        ∑ S ∈ posCoeffSupport f g, |fourierCoeff f S| * |fourierCoeff g S| :=
      Finset.sum_congr rfl fun S hS ↦ by
        rw [← abs_mul, abs_of_nonneg (mem_posCoeffSupport.mp hS).2]
    have hN : -(∑ S ∈ negCoeffSupport f g, fourierCoeff f S * fourierCoeff g S) =
        ∑ S ∈ negCoeffSupport f g, |fourierCoeff f S| * |fourierCoeff g S| := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun S hS ↦ by
        rw [← abs_mul, abs_of_neg (mem_negCoeffSupport.mp hS).2]
    rw [show s = posCoeffSupport f g ∪ negCoeffSupport f g from
      (posCoeffSupport_union_negCoeffSupport f g).symm,
      Finset.sum_union (disjoint_posCoeffSupport_negCoeffSupport f g), mul_add, hP, ← hN]; ring
  have hvar (h : Ω[n] → ℝ) (hh : IsBoolValued h) :
      ∑ S ∈ s, fourierCoeff h S ^ 2 = 4 * (marginalPos h * marginalNeg h) := by
    have h1 := parseval h
    rw [hh.cubeExpect_sq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)] at h1
    rw [show s = Finset.univ.erase ∅ by ext S; simp [s, Finset.nonempty_iff_ne_empty],
      marginalPos_def, marginalNeg_def]; linarith
  have hnn_f : 0 ≤ marginalPos f * marginalNeg f := by
    linarith [hvar f hf, Finset.sum_nonneg (s := s) fun S _ ↦ sq_nonneg (fourierCoeff f S)]
  have hnn_g : 0 ≤ marginalPos g * marginalNeg g := by
    linarith [hvar g hg, Finset.sum_nonneg (s := s) fun S _ ↦ sq_nonneg (fourierCoeff g S)]
  rw [hsplit]
  calc (1 / 4 : ℝ) * ∑ S ∈ s, |fourierCoeff f S| * |fourierCoeff g S|
      ≤ (1 / 4 : ℝ) * (Real.sqrt (∑ S ∈ s, |fourierCoeff f S| ^ 2) *
          Real.sqrt (∑ S ∈ s, |fourierCoeff g S| ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (Real.sum_mul_le_sqrt_mul_sqrt s (fun S ↦ |fourierCoeff f S|)
            (fun S ↦ |fourierCoeff g S|)) (by norm_num)
    _ = (1 / 4 : ℝ) * (Real.sqrt (4 * (marginalPos f * marginalNeg f)) *
          Real.sqrt (4 * (marginalPos g * marginalNeg g))) := by
        simp_rw [sq_abs, hvar f hf, hvar g hg]
    _ = Real.sqrt (marginalPos f * marginalNeg f * marginalPos g * marginalNeg g) := by
        rw [← Real.sqrt_mul (by positivity),
          show 4 * (marginalPos f * marginalNeg f) * (4 * (marginalPos g * marginalNeg g)) =
            4 ^ 2 * (marginalPos f * marginalNeg f * marginalPos g * marginalNeg g) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; ring
end FourierConstraints

/-! ### Relaxed Feasible Set, Relaxed Output Distribution, and Relaxation Bound -/
section RelaxedProblem
/-- Relaxed cross-correlation polynomial
$\theta_{\bm{z}, \rho} := \frac{1}{4}\sum_{S \in \mathcal{P}} z_S \rho^{|S|} +
\frac{1}{4}\sum_{S \in \mathcal{N}} z_S \rho^{|S|}$. -/
def relaxedTheta {n : ℕ} (P N : Finset (Finset (Fin n))) (z : Finset (Fin n) → ℝ) (ρ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ S ∈ P, z S * ρ ^ S.card + (1 / 4 : ℝ) * ∑ S ∈ N, z S * ρ ^ S.card

/-- Definitional unfolding of `relaxedTheta`. -/
lemma relaxedTheta_def {n : ℕ} (P N : Finset (Finset (Fin n))) (z : Finset (Fin n) → ℝ) (ρ : ℝ) :
    relaxedTheta P N z ρ =
      (1 / 4 : ℝ) * ∑ S ∈ P, z S * ρ ^ S.card + (1 / 4 : ℝ) * ∑ S ∈ N, z S * ρ ^ S.card := rfl

/-- When every subset in $\mathcal{P}$ and $\mathcal{N}$ is nonempty, $\theta_{\bm{z}, 0} = 0$. -/
theorem relaxedTheta_zero {n : ℕ} {P N : Finset (Finset (Fin n))}
    (hP : ∀ S ∈ P, S.Nonempty) (hN : ∀ S ∈ N, S.Nonempty) (z : Finset (Fin n) → ℝ) :
    relaxedTheta P N z 0 = 0 := by
  rw [relaxedTheta_def, Finset.sum_eq_zero fun S hS ↦ by rw [zero_pow (hP S hS).card_pos.ne',
    mul_zero], Finset.sum_eq_zero fun S hS ↦ by rw [zero_pow (hN S hS).card_pos.ne', mul_zero]]
  ring

/-- Relaxed feasible vector set $\mathcal{Z}(\mathcal{P}, \mathcal{N}, \bm{a}, \bm{b})$
parametrized by marginals $(a, 1 - a)$ and $(b, 1 - b)$. -/
def relaxedCoeffSet {n : ℕ} (P N : Finset (Finset (Fin n))) (a b : ℝ) :
    Set (Finset (Fin n) → ℝ) := {z | (∀ S ∈ P, 0 ≤ z S) ∧ (∀ S ∈ N, z S ≤ 0) ∧
  (∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
    -(1 - a) * (1 - b) ≤ relaxedTheta P N z ρ ∧ relaxedTheta P N z ρ ≤ a * (1 - b)) ∧
  ((1 / 4 : ℝ) * ∑ S ∈ P, z S - (1 / 4 : ℝ) * ∑ S ∈ N, z S ≤
    Real.sqrt (a * (1 - a) * b * (1 - b)))}

/-- Definitional unfolding of `relaxedCoeffSet`. -/
lemma relaxedCoeffSet_def {n : ℕ} (P N : Finset (Finset (Fin n))) (a b : ℝ) :
    relaxedCoeffSet P N a b = {z | (∀ S ∈ P, 0 ≤ z S) ∧ (∀ S ∈ N, z S ≤ 0) ∧
      (∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
        -(1 - a) * (1 - b) ≤ relaxedTheta P N z ρ ∧ relaxedTheta P N z ρ ≤ a * (1 - b)) ∧
      ((1 / 4 : ℝ) * ∑ S ∈ P, z S - (1 / 4 : ℝ) * ∑ S ∈ N, z S ≤
        Real.sqrt (a * (1 - a) * b * (1 - b)))} := rfl

/-- Membership characterization of `relaxedCoeffSet`. -/
@[simp] lemma mem_relaxedCoeffSet {n : ℕ} {P N : Finset (Finset (Fin n))} {a b : ℝ}
    {z : Finset (Fin n) → ℝ} : z ∈ relaxedCoeffSet P N a b ↔
      (∀ S ∈ P, 0 ≤ z S) ∧ (∀ S ∈ N, z S ≤ 0) ∧ (∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
        -(1 - a) * (1 - b) ≤ relaxedTheta P N z ρ ∧ relaxedTheta P N z ρ ≤ a * (1 - b)) ∧
      ((1 / 4 : ℝ) * ∑ S ∈ P, z S - (1 / 4 : ℝ) * ∑ S ∈ N, z S ≤
        Real.sqrt (a * (1 - a) * b * (1 - b))) := Iff.rfl

/-- Relaxed joint distribution $P_{UV, \bm{a}, \bm{b}, \bm{z}, \rho}$ on $\{1, -1\}^2 \subseteq
\mathbb{R}^2$ parametrized by marginals $a, b$ and covariance parameter $\theta$. -/
def relaxedJointMeasure (a b θ : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (a * b + θ) • Measure.dirac (1, 1) +
    ENNReal.ofReal (a * (1 - b) - θ) • Measure.dirac (1, -1) +
    ENNReal.ofReal ((1 - a) * b - θ) • Measure.dirac (-1, 1) +
    ENNReal.ofReal ((1 - a) * (1 - b) + θ) • Measure.dirac (-1, -1)

/-- Definitional unfolding of `relaxedJointMeasure`. -/
lemma relaxedJointMeasure_def (a b θ : ℝ) : relaxedJointMeasure a b θ =
    ENNReal.ofReal (a * b + θ) • Measure.dirac (1, 1) +
      ENNReal.ofReal (a * (1 - b) - θ) • Measure.dirac (1, -1) +
      ENNReal.ofReal ((1 - a) * b - θ) • Measure.dirac (-1, 1) +
      ENNReal.ofReal ((1 - a) * (1 - b) + θ) • Measure.dirac (-1, -1) := rfl

/-- `relaxedJointMeasure a b θ` is always a finite measure on $\mathbb{R}^2$. -/
instance instIsFiniteMeasureRelaxedJointMeasure (a b θ : ℝ) :
    IsFiniteMeasure (relaxedJointMeasure a b θ) :=
  ⟨by rw [relaxedJointMeasure_def]; simp [ENNReal.add_lt_top, ENNReal.ofReal_lt_top]⟩

private lemma relaxedJointMeasure_weights_nonneg {a b θ : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (_hb : b ≤ 1)
    (hθ_lo : -(1 - a) * (1 - b) ≤ θ) (hθ_hi : θ ≤ a * (1 - b)) :
    0 ≤ a * b + θ ∧ 0 ≤ a * (1 - b) - θ ∧ 0 ≤ (1 - a) * b - θ ∧ 0 ≤ (1 - a) * (1 - b) + θ :=
  ⟨by nlinarith, by linarith, by nlinarith, by linarith⟩

/-- Whenever $1 / 2 \le a \le b \le 1$ and $-(1 - a)(1 - b) \le \theta \le a(1 - b)$,
`relaxedJointMeasure a b θ` is a probability measure on $\mathbb{R}^2$. -/
theorem isProbabilityMeasure_relaxedJointMeasure {a b θ : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hθ_lo : -(1 - a) * (1 - b) ≤ θ) (hθ_hi : θ ≤ a * (1 - b)) :
    IsProbabilityMeasure (relaxedJointMeasure a b θ) := by
  obtain ⟨h11, h1m, hm1, hmm⟩ := relaxedJointMeasure_weights_nonneg ha hab hb hθ_lo hθ_hi
  refine ⟨?_⟩; rw [relaxedJointMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add h11 h1m, ← ENNReal.ofReal_add (add_nonneg h11 h1m) hm1,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg h11 h1m) hm1) hmm,
    show a * b + θ + (a * (1 - b) - θ) + ((1 - a) * b - θ) + ((1 - a) * (1 - b) + θ) = 1 by
      ring, ENNReal.ofReal_one]

/-- Point mass of `relaxedJointMeasure a b θ` at `(1, 1)`. -/
@[simp] lemma relaxedJointMeasure_singleton_one_one (a b θ : ℝ) :
    relaxedJointMeasure a b θ {(1, 1)} = ENNReal.ofReal (a * b + θ) := by
  rw [relaxedJointMeasure_def]; simp [(by simp; norm_num : ((1, -1) : ℝ × ℝ) ≠ (1, 1)),
    (by simp; norm_num : ((-1, 1) : ℝ × ℝ) ≠ (1, 1)),
    (by simp; norm_num : ((-1, -1) : ℝ × ℝ) ≠ (1, 1))]

/-- Point mass of `relaxedJointMeasure a b θ` at `(1, -1)`. -/
@[simp] lemma relaxedJointMeasure_singleton_one_neg_one (a b θ : ℝ) :
    relaxedJointMeasure a b θ {(1, -1)} = ENNReal.ofReal (a * (1 - b) - θ) := by
  rw [relaxedJointMeasure_def]; simp [(by simp; norm_num : ((1, 1) : ℝ × ℝ) ≠ (1, -1)),
    (by simp; norm_num : ((-1, 1) : ℝ × ℝ) ≠ (1, -1)),
    (by simp; norm_num : ((-1, -1) : ℝ × ℝ) ≠ (1, -1))]

/-- Point mass of `relaxedJointMeasure a b θ` at `(-1, 1)`. -/
@[simp] lemma relaxedJointMeasure_singleton_neg_one_one (a b θ : ℝ) :
    relaxedJointMeasure a b θ {(-1, 1)} = ENNReal.ofReal ((1 - a) * b - θ) := by
  rw [relaxedJointMeasure_def]; simp [(by simp; norm_num : ((1, 1) : ℝ × ℝ) ≠ (-1, 1)),
    (by simp; norm_num : ((1, -1) : ℝ × ℝ) ≠ (-1, 1)),
    (by simp; norm_num : ((-1, -1) : ℝ × ℝ) ≠ (-1, 1))]

/-- Point mass of `relaxedJointMeasure a b θ` at `(-1, -1)`. -/
@[simp] lemma relaxedJointMeasure_singleton_neg_one_neg_one (a b θ : ℝ) :
    relaxedJointMeasure a b θ {(-1, -1)} = ENNReal.ofReal ((1 - a) * (1 - b) + θ) := by
  rw [relaxedJointMeasure_def]; simp [(by simp; norm_num : ((1, 1) : ℝ × ℝ) ≠ (-1, -1)),
    (by simp; norm_num : ((1, -1) : ℝ × ℝ) ≠ (-1, -1)),
    (by simp; norm_num : ((-1, 1) : ℝ × ℝ) ≠ (-1, -1))]

private lemma marginalNeg_eq_one_sub_marginalPos {n : ℕ} (f : Ω[n] → ℝ) :
    marginalNeg f = 1 - marginalPos f := by rw [marginalPos_def, marginalNeg_def]; ring

/-- The Fourier coefficient product vector $S \mapsto \widehat{f}(S)\widehat{g}(S)$ belongs to
the relaxed feasible set $\mathcal{Z}(\mathcal{P}, \mathcal{N}, a_1, b_1)$. -/
theorem fourierProd_mem_relaxedCoeffSet {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) : (fun S ↦ fourierCoeff f S * fourierCoeff g S) ∈
      relaxedCoeffSet (posCoeffSupport f g) (negCoeffSupport f g)
        (marginalPos f) (marginalPos g) := by
  refine ⟨fun _ hS ↦ (mem_posCoeffSupport.mp hS).2,
    fun _ hS ↦ (mem_negCoeffSupport.mp hS).2.le, fun ρ hρ ↦ ?_, ?_⟩
  · rw [relaxedTheta_def, ← crossCorrCoeff_eq_pos_add_neg f g ρ,
      ← marginalNeg_eq_one_sub_marginalPos f, ← marginalNeg_eq_one_sub_marginalPos g]
    exact fourier_crossCorr_bounds hf hg hρ
  · rw [← marginalNeg_eq_one_sub_marginalPos f, ← marginalNeg_eq_one_sub_marginalPos g]
    exact fourier_l1_cross_le_sqrt_marginals hf hg

/-- For Boolean-valued ($\pm 1$) functions $f, g$, the pushforward output joint distribution equals
`relaxedJointMeasure` evaluated at the marginals and Fourier product vector. -/
theorem realOutputJointMeasure_eq_relaxedJointMeasure {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    realOutputJointMeasure f g ρ hρ = relaxedJointMeasure (marginalPos f) (marginalPos g)
      (relaxedTheta (posCoeffSupport f g) (negCoeffSupport f g)
        (fun S ↦ fourierCoeff f S * fourierCoeff g S) ρ) := by
  rw [relaxedTheta_def, ← crossCorrCoeff_eq_pos_add_neg f g ρ,
    realOutputJointMeasure_eq_four_dirac hf hg ρ hρ, relaxedJointMeasure_def]
  have hsing (u v : Bool) : (realOutputJointMeasure f g ρ hρ) {(σ u, σ v)} =
      ENNReal.ofReal ((if u then 1 - marginalPos f else marginalPos f) *
        (if v then 1 - marginalPos g else marginalPos g) + σ u * σ v * crossCorrCoeff f g ρ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real,
      realOutputJointMeasure_real_singleton_boolSign hf hg ρ hρ u v,
      marginalNeg_eq_one_sub_marginalPos f, marginalNeg_eq_one_sub_marginalPos g]
  have h00 := hsing false false; have h01 := hsing false true
  have h10 := hsing true false; have h11 := hsing true true
  simp only [boolSign_false, boolSign_true, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one,
    mul_neg, neg_mul, neg_neg, ← sub_eq_add_neg] at h00 h01 h10 h11; rw [h00, h01, h10, h11]

/-- Relaxation upper bound: for any Boolean-valued ($\pm 1$) functions $f, g$, the output KL
divergence is bounded above by the supremum of the relaxed optimization problem over
$\mathcal{Z}(\mathcal{P}, \mathcal{N}, a_1, b_1)$. -/
theorem klDiv_le_sSup_relaxed {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    klDiv (realOutputJointMeasure f g ρ₀ hρ₀) (realOutputJointMeasure f g ρ₁ hρ₁) ≤
      sSup ((fun z : Finset (Fin n) → ℝ ↦ klDiv
        (relaxedJointMeasure (marginalPos f) (marginalPos g)
          (relaxedTheta (posCoeffSupport f g) (negCoeffSupport f g) z ρ₀))
        (relaxedJointMeasure (marginalPos f) (marginalPos g)
          (relaxedTheta (posCoeffSupport f g) (negCoeffSupport f g) z ρ₁))) ''
        relaxedCoeffSet (posCoeffSupport f g) (negCoeffSupport f g)
          (marginalPos f) (marginalPos g)) := by
  rw [realOutputJointMeasure_eq_relaxedJointMeasure hf hg ρ₀ hρ₀,
    realOutputJointMeasure_eq_relaxedJointMeasure hf hg ρ₁ hρ₁]
  exact le_sSup ⟨fun S ↦ fourierCoeff f S * fourierCoeff g S,
    fourierProd_mem_relaxedCoeffSet hf hg, rfl⟩
end RelaxedProblem

end Papers.arxiv_2607_28162
