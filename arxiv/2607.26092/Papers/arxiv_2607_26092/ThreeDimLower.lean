module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine L. Mahu, Benoît F. Sehba, Cecilia
   D. Williams, "On some inequalities for weighted products and ratios of the sine function",
   arXiv:2607.26092 (v1), https://arxiv.org/abs/2607.26092. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2607_26092.Preliminaries
import Papers.arxiv_2607_26092.ReflectionMethod
public import Papers.arxiv_2607_26092.TwoDimBounds

/-!
# Three-Dimensional Weighted Sine Ratio Lower Bounds

This module formalizes Sections 4.3.2 and 4.3.3 of Mahu, Sehba, and Williams (`arXiv:2607.26092v1`),
treating the two three-dimensional lower-bound signatures $(+, -, -)$ and $(+, +, -)$:

1. **Signature $(+, -, -)$** (`\label{cor:3d-lower-mminus}`, `\label{lem:3d-lower-mminus-compare}`,
   `\label{thm:3d-lower-mminus-best}`): for $\beta > \gamma + \delta > 0$
   ($\alpha = \beta - \gamma - \delta$) and $x, y, z \in (0, 1)$,
   $$\max\{\sin^\alpha(\pi U_{00}), \sin^\alpha(\pi U_{01}),
     \sin^\alpha(\pi U_{10}), \sin^\alpha(\pi U_{11})\} \le
     \frac{\sin^\beta(\pi x)}{\sin^\gamma(\pi y)\sin^\delta(\pi z)},$$
   together with all six pairwise comparison equivalences and the closed-form four-branch best
   lower bound.
2. **Signature $(+, +, -)$** (`\label{lem:3d-lower-ppminus-compare}`,
   `\label{thm:3d-lower-ppminus-best}`, and repaired `\label{cor:3d-lower-ppminus}`): for
   $\beta, \gamma, \delta > 0$ with $\beta + \gamma > \delta$ ($\alpha = \beta + \gamma - \delta$),
   the six pairwise sine comparisons among the four $(+, +, -)$ reflection means and the closed-form
   four-branch formula for $\max_{a,b} \sin^\alpha(\pi U_{ab})$ hold unconditionally, while the
   lower bound against $\sin^\beta(\pi x)\sin^\gamma(\pi y) / \sin^\delta(\pi z)$ holds in repaired
   two-factor weight-split form (splitting $\delta = \delta_1 + \delta_2$ with $\delta_1 < \beta$
   and $\delta_2 < \gamma$, and canonically $\delta_1 = \frac{\beta}{\beta+\gamma}\delta$,
   $\delta_2 = \frac{\gamma}{\beta+\gamma}\delta$).

## Main declarations

- `Papers.«arxiv-2607.26092».lowerMMinusMean₀₀`, `Papers.«arxiv-2607.26092».lowerMMinusMean₀₁`,
  `Papers.«arxiv-2607.26092».lowerMMinusMean₁₀`, `Papers.«arxiv-2607.26092».lowerMMinusMean₁₁`,
  `Papers.«arxiv-2607.26092».lowerMMinusMean₀₀_def`,
  `Papers.«arxiv-2607.26092».lowerMMinusMean₀₁_def`,
  `Papers.«arxiv-2607.26092».lowerMMinusMean₁₀_def`,
  `Papers.«arxiv-2607.26092».lowerMMinusMean₁₁_def`: three-dimensional $(+, -, -)$ reflection
  means.
- `Papers.«arxiv-2607.26092».max_sin_pi_3d_lowerMMinus_le_div`: $(+, -, -)$ lower bound
  (`\label{cor:3d-lower-mminus}`).
- `Papers.«arxiv-2607.26092».sin_pi_lowerMMinusMean₀₀_ge_₀₁_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerMMinusMean₀₀_ge_₁₀_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerMMinusMean₀₀_ge_₁₁_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerMMinusMean₀₁_ge_₁₁_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerMMinusMean₁₀_ge_₁₁_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerMMinusMean₀₁_ge_₁₀_iff`: six pairwise $(+, -, -)$
  comparisons (`\label{lem:3d-lower-mminus-compare}`).
- `Papers.«arxiv-2607.26092».max_sin_pi_3d_lowerMMinus_eq_ite`: closed-form best $(+, -, -)$
  lower bound (`\label{thm:3d-lower-mminus-best}`).
- `Papers.«arxiv-2607.26092».lowerPPMinusMean₀₀`, `Papers.«arxiv-2607.26092».lowerPPMinusMean₀₁`,
  `Papers.«arxiv-2607.26092».lowerPPMinusMean₁₀`, `Papers.«arxiv-2607.26092».lowerPPMinusMean₁₁`,
  `Papers.«arxiv-2607.26092».lowerPPMinusMean₀₀_def`,
  `Papers.«arxiv-2607.26092».lowerPPMinusMean₀₁_def`,
  `Papers.«arxiv-2607.26092».lowerPPMinusMean₁₀_def`,
  `Papers.«arxiv-2607.26092».lowerPPMinusMean₁₁_def`: three-dimensional $(+, +, -)$ reflection
  means.
- `Papers.«arxiv-2607.26092».sin_pi_lowerPPMinusMean₀₀_ge_₀₁_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerPPMinusMean₀₀_ge_₁₀_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerPPMinusMean₀₀_ge_₁₁_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerPPMinusMean₀₁_ge_₁₁_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerPPMinusMean₁₀_ge_₁₁_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerPPMinusMean₀₁_ge_₁₀_iff`: six pairwise $(+, +, -)$
  comparisons (`\label{lem:3d-lower-ppminus-compare}`).
- `Papers.«arxiv-2607.26092».max_sin_pi_3d_lowerPPMinus_eq_ite`: closed-form maximum of the
  four $(+, +, -)$ candidates (`\label{thm:3d-lower-ppminus-best}`).
- `Papers.«arxiv-2607.26092».sin_pi_3d_lowerPPMinus_split_le_div`,
  `Papers.«arxiv-2607.26092».sin_pi_3d_lowerPPMinus_prop_le_div`: repaired weight-split
  $(+, +, -)$ lower bounds (`\label{cor:3d-lower-ppminus}`).

## Source correspondence

- `\label{cor:3d-lower-mminus}`: `max_sin_pi_3d_lowerMMinus_le_div`.
- `\label{lem:3d-lower-mminus-compare}`: `sin_pi_lowerMMinusMean₀₀_ge_₀₁_iff` through
  `sin_pi_lowerMMinusMean₀₁_ge_₁₀_iff`.
- `\label{thm:3d-lower-mminus-best}`: `max_sin_pi_3d_lowerMMinus_eq_₀₀` through
  `max_sin_pi_3d_lowerMMinus_eq_ite`.
- `\label{cor:3d-lower-ppminus}` (repaired): `sin_pi_3d_lowerPPMinus_split_le_div`,
  `sin_pi_3d_lowerPPMinus_prop_le_div`.
- `\label{lem:3d-lower-ppminus-compare}`: `sin_pi_lowerPPMinusMean₀₀_ge_₀₁_iff` through
  `sin_pi_lowerPPMinusMean₀₁_ge_₁₀_iff`.
- `\label{thm:3d-lower-ppminus-best}`: `max_sin_pi_3d_lowerPPMinus_eq_₀₀` through
  `max_sin_pi_3d_lowerPPMinus_eq_ite`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26092

open Set
open scoped BigOperators

private lemma sin_pi_ge_iff_of_prod_eq' {U V c expr : ℝ}
    (hU : U ∈ Ioo 0 1) (hV : V ∈ Ioo 0 1) (hc : 0 < c)
    (hprod : (U - V) * (U + V - 1) = c * expr) :
    Real.sin (Real.pi * U) ≥ Real.sin (Real.pi * V) ↔ expr ≤ 0 := by
  have h1 : Real.pi * U = Real.pi * U / 1 := by ring
  have h2 : Real.pi * V = Real.pi * V / 1 := by ring
  rw [h1, h2, sin_pi_div_ge_iff zero_lt_one hU hV, hprod]
  constructor
  · intro hle
    by_contra! hpos
    linarith [mul_pos hc hpos]
  · intro hle
    exact mul_nonpos_of_nonneg_of_nonpos hc.le hle

private lemma sin_pi_rpow_le_of_le' {U V A : ℝ} (hU : U ∈ Ioo 0 1) (hA : 0 < A)
    (hsin : Real.sin (Real.pi * U) ≤ Real.sin (Real.pi * V)) :
    Real.sin (Real.pi * U) ^ A ≤ Real.sin (Real.pi * V) ^ A :=
  Real.rpow_le_rpow
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hU.1)
      (mul_lt_of_lt_one_right Real.pi_pos hU.2)).le hsin hA.le

private lemma max4_eq_first {a b c d : ℝ} (hba : b ≤ a) (hca : c ≤ a) (hda : d ≤ a) :
    max a (max b (max c d)) = a :=
  max_eq_left (max_le hba (max_le hca hda))

private lemma max4_eq_second {a b c d : ℝ} (hab : a ≤ b) (hcb : c ≤ b) (hdb : d ≤ b) :
    max a (max b (max c d)) = b := by
  rw [max_eq_left (max_le hcb hdb), max_eq_right hab]

private lemma max4_eq_third {a b c d : ℝ} (hac : a ≤ c) (hbc : b ≤ c) (hdc : d ≤ c) :
    max a (max b (max c d)) = c := by
  rw [max_eq_left hdc, max_eq_right hbc, max_eq_right hac]

private lemma max4_eq_fourth {a b c d : ℝ} (had : a ≤ d) (hbd : b ≤ d) (hcd : c ≤ d) :
    max a (max b (max c d)) = d := by
  rw [max_eq_right hcd, max_eq_right hbd, max_eq_right had]

private lemma four_way_max_cases {s₀₀ s₀₁ s₁₀ s₁₁ : ℝ} :
    ((s₀₀ ≥ s₀₁) ∧ (s₀₀ ≥ s₁₀) ∧ (s₀₀ ≥ s₁₁)) ∨
    (¬ (s₀₀ ≥ s₀₁) ∧ (s₀₁ ≥ s₁₀) ∧ (s₀₁ ≥ s₁₁)) ∨
    (¬ (s₀₀ ≥ s₁₀) ∧ ¬ (s₀₁ ≥ s₁₀) ∧ (s₁₀ ≥ s₁₁)) ∨
    (¬ (s₁₀ ≥ s₁₁) ∧ ¬ (s₀₁ ≥ s₁₁) ∧ ¬ (s₀₀ ≥ s₁₁)) := by
  by_cases h1 : s₀₀ ≥ s₀₁
  · by_cases h2 : s₀₀ ≥ s₁₀
    · by_cases h3 : s₀₀ ≥ s₁₁
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, h3⟩))
    · by_cases h3 : s₁₀ ≥ s₁₁
      · exact Or.inr (Or.inr (Or.inl ⟨h2, by linarith, h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h3, by linarith, by linarith⟩))
  · by_cases h2 : s₀₁ ≥ s₁₀
    · by_cases h3 : s₀₁ ≥ s₁₁
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, h3, by linarith⟩))
    · by_cases h3 : s₁₀ ≥ s₁₁
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h3, by linarith, by linarith⟩))

/-! ### Signature `(+, -, -)` Three-Dimensional Lower Bounds -/

section ThreeDimLowerMMinus

/-- First `(+, -, -)` lower reflection mean `U₀₀ = (β * x - γ * y - δ * z) / (β - γ - δ)`
(`(E, F) = (∅, ∅)`). -/
noncomputable def lowerMMinusMean₀₀ (β γ δ x y z : ℝ) : ℝ :=
  (β * x - γ * y - δ * z) / (β - γ - δ)

/-- Second `(+, -, -)` lower reflection mean `U₀₁ = (β * x - γ * (1 - y) - δ * z) / (β - γ - δ)`
(`(E, F) = (∅, {2})`). -/
noncomputable def lowerMMinusMean₀₁ (β γ δ x y z : ℝ) : ℝ :=
  (β * x - γ * (1 - y) - δ * z) / (β - γ - δ)

/-- Third `(+, -, -)` lower reflection mean `U₁₀ = (β * x - γ * y - δ * (1 - z)) / (β - γ - δ)`
(`(E, F) = (∅, {3})`). -/
noncomputable def lowerMMinusMean₁₀ (β γ δ x y z : ℝ) : ℝ :=
  (β * x - γ * y - δ * (1 - z)) / (β - γ - δ)

/-- Fourth `(+, -, -)` lower reflection mean `U₁₁ = (β * (1 - x) - γ * y - δ * z) / (β - γ - δ)`
(`(E, F) = ({1}, ∅)`). -/
noncomputable def lowerMMinusMean₁₁ (β γ δ x y z : ℝ) : ℝ :=
  (β * (1 - x) - γ * y - δ * z) / (β - γ - δ)

/-- Definitional unfolding of `lowerMMinusMean₀₀`. -/
theorem lowerMMinusMean₀₀_def (β γ δ x y z : ℝ) :
    lowerMMinusMean₀₀ β γ δ x y z = (β * x - γ * y - δ * z) / (β - γ - δ) := rfl

/-- Definitional unfolding of `lowerMMinusMean₀₁`. -/
theorem lowerMMinusMean₀₁_def (β γ δ x y z : ℝ) :
    lowerMMinusMean₀₁ β γ δ x y z = (β * x - γ * (1 - y) - δ * z) / (β - γ - δ) := rfl

/-- Definitional unfolding of `lowerMMinusMean₁₀`. -/
theorem lowerMMinusMean₁₀_def (β γ δ x y z : ℝ) :
    lowerMMinusMean₁₀ β γ δ x y z = (β * x - γ * y - δ * (1 - z)) / (β - γ - δ) := rfl

/-- Definitional unfolding of `lowerMMinusMean₁₁`. -/
theorem lowerMMinusMean₁₁_def (β γ δ x y z : ℝ) :
    lowerMMinusMean₁₁ β γ δ x y z = (β * (1 - x) - γ * y - δ * z) / (β - γ - δ) := rfl

private lemma fin3_num_one : numIndices 3 1 = {0} := by
  ext i; fin_cases i <;> simp [numIndices_def]

private lemma fin3_den_one : denIndices 3 1 = {1, 2} := by
  ext i; fin_cases i <;> simp [denIndices_def]

private lemma lowerMMinusMean₀₀_eq_lowerReflectionMean (β γ δ x y z : ℝ) :
    lowerMMinusMean₀₀ β γ δ x y z = lowerReflectionMean ![β, γ, δ] 1 ∅ ∅ ![x, y, z] := by
  rw [lowerMMinusMean₀₀_def, lowerReflectionMean_def, lowerExcessWeight_def,
    fin3_num_one, fin3_den_one, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, selectedAngle_empty]
  ring_nf

private lemma lowerMMinusMean₀₁_eq_lowerReflectionMean (β γ δ x y z : ℝ) :
    lowerMMinusMean₀₁ β γ δ x y z = lowerReflectionMean ![β, γ, δ] 1 ∅ {1} ![x, y, z] := by
  rw [lowerMMinusMean₀₁_def, lowerReflectionMean_def, lowerExcessWeight_def,
    fin3_num_one, fin3_den_one, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  have h11 : selectedAngle ({1} : Finset (Fin 3)) ![x, y, z] 1 = 1 - y := by simp
  have h12 : selectedAngle ({1} : Finset (Fin 3)) ![x, y, z] 2 = z := by simp
  rw [h11, h12]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, selectedAngle_empty]
  ring_nf

private lemma lowerMMinusMean₁₀_eq_lowerReflectionMean (β γ δ x y z : ℝ) :
    lowerMMinusMean₁₀ β γ δ x y z = lowerReflectionMean ![β, γ, δ] 1 ∅ {2} ![x, y, z] := by
  rw [lowerMMinusMean₁₀_def, lowerReflectionMean_def, lowerExcessWeight_def,
    fin3_num_one, fin3_den_one, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  have h21 : selectedAngle ({2} : Finset (Fin 3)) ![x, y, z] 1 = y := by simp
  have h22 : selectedAngle ({2} : Finset (Fin 3)) ![x, y, z] 2 = 1 - z := by simp
  rw [h21, h22]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, selectedAngle_empty]
  ring_nf

private lemma lowerMMinusMean₁₁_eq_lowerReflectionMean (β γ δ x y z : ℝ) :
    lowerMMinusMean₁₁ β γ δ x y z = lowerReflectionMean ![β, γ, δ] 1 {0} ∅ ![x, y, z] := by
  rw [lowerMMinusMean₁₁_def, lowerReflectionMean_def, lowerExcessWeight_def,
    fin3_num_one, fin3_den_one, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  have h00 : selectedAngle ({0} : Finset (Fin 3)) ![x, y, z] 0 = 1 - x := by simp
  rw [h00]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, selectedAngle_empty]
  ring_nf

/-- **Three-dimensional `(+, -, -)` lower bound corollary** (`\label{cor:3d-lower-mminus}`):
for `β > γ + δ` with `γ, δ > 0`, `x, y, z ∈ (0, 1)`, and `U₀₀, U₀₁, U₁₀, U₁₁ ∈ (0, 1)`,
`max {sin(π * U_ab) ^ (β - γ - δ)} ≤ sin(π * x) ^ β / (sin(π * y) ^ γ * sin(π * z) ^ δ)`. -/
theorem max_sin_pi_3d_lowerMMinus_le_div {β γ δ x y z : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hβ : γ + δ < β) (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1)
    (h₀₀ : lowerMMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerMMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerMMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerMMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1) :
    max (Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ^ (β - γ - δ))
      (max (Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ^ (β - γ - δ))
        (max (Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) ^ (β - γ - δ))
          (Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) ^ (β - γ - δ)))) ≤
      Real.sin (Real.pi * x) ^ β / (Real.sin (Real.pi * y) ^ γ * Real.sin (Real.pi * z) ^ δ) := by
  have hw : ∀ i : Fin 3, 0 < (![β, γ, δ] : Fin 3 → ℝ) i := by
    rintro ⟨_ | _ | _ | n, hn⟩
    · dsimp; linarith
    · exact hγ
    · exact hδ
    · omega
  have hx' : ∀ i : Fin 3, (![x, y, z] : Fin 3 → ℝ) i ∈ Ioo 0 1 := by
    intro i; fin_cases i <;> assumption
  have hexcess : lowerExcessWeight ![β, γ, δ] 1 = β - γ - δ := by
    rw [lowerExcessWeight_def, fin3_num_one, fin3_den_one, Finset.sum_singleton,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hexcess_pos : 0 < lowerExcessWeight ![β, γ, δ] 1 := by
    rw [hexcess]; linarith
  have b₀₀ := lowerReflectionMean_rpow_le_div_prod_sin_pi (by omega) hw hexcess_pos hx'
    (by rwa [← lowerMMinusMean₀₀_eq_lowerReflectionMean])
  have b₀₁ := lowerReflectionMean_rpow_le_div_prod_sin_pi (by omega) hw hexcess_pos hx'
    (by rwa [← lowerMMinusMean₀₁_eq_lowerReflectionMean])
  have b₁₀ := lowerReflectionMean_rpow_le_div_prod_sin_pi (by omega) hw hexcess_pos hx'
    (by rwa [← lowerMMinusMean₁₀_eq_lowerReflectionMean])
  have b₁₁ := lowerReflectionMean_rpow_le_div_prod_sin_pi (by omega) hw hexcess_pos hx'
    (by rwa [← lowerMMinusMean₁₁_eq_lowerReflectionMean])
  have hrhs :
      (∏ i ∈ numIndices 3 1, Real.sin (Real.pi * (![x, y, z] : Fin 3 → ℝ) i) ^ (![β, γ, δ] i)) /
        (∏ j ∈ denIndices 3 1, Real.sin (Real.pi * (![x, y, z] : Fin 3 → ℝ) j) ^ (![β, γ, δ] j)) =
        Real.sin (Real.pi * x) ^ β /
          (Real.sin (Real.pi * y) ^ γ * Real.sin (Real.pi * z) ^ δ) := by
    rw [fin3_num_one, fin3_den_one, Finset.prod_singleton,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  rw [← lowerMMinusMean₀₀_eq_lowerReflectionMean, hexcess, hrhs] at b₀₀
  rw [← lowerMMinusMean₀₁_eq_lowerReflectionMean, hexcess, hrhs] at b₀₁
  rw [← lowerMMinusMean₁₀_eq_lowerReflectionMean, hexcess, hrhs] at b₁₀
  rw [← lowerMMinusMean₁₁_eq_lowerReflectionMean, hexcess, hrhs] at b₁₁
  exact max_le b₀₀ (max_le b₀₁ (max_le b₁₀ b₁₁))

/-- Pairwise comparison (i) of `\label{lem:3d-lower-mminus-compare}`:
`sin(π * U₀₀) ≥ sin(π * U₀₁) ↔ (1 - 2 * y) * (β * (2 * x - 1) - δ * (2 * z - 1)) ≤ 0`. -/
theorem sin_pi_lowerMMinusMean₀₀_ge_₀₁_iff {β γ δ x y z : ℝ} (hγ : 0 < γ) (hα : 0 < β - γ - δ)
    (h₀₀ : lowerMMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerMMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ≥
        Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ↔
      (1 - 2 * y) * (β * (2 * x - 1) - δ * (2 * z - 1)) ≤ 0 := by
  refine sin_pi_ge_iff_of_prod_eq' h₀₀ h₀₁ (div_pos hγ (sq_pos_of_pos hα)) ?_
  rw [lowerMMinusMean₀₀_def, lowerMMinusMean₀₁_def]
  field_simp [hα.ne']
  ring

/-- Pairwise comparison (ii) of `\label{lem:3d-lower-mminus-compare}`:
`sin(π * U₀₀) ≥ sin(π * U₁₀) ↔ (1 - 2 * z) * (β * (2 * x - 1) - γ * (2 * y - 1)) ≤ 0`. -/
theorem sin_pi_lowerMMinusMean₀₀_ge_₁₀_iff {β γ δ x y z : ℝ} (hδ : 0 < δ) (hα : 0 < β - γ - δ)
    (h₀₀ : lowerMMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerMMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ≥
        Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) ↔
      (1 - 2 * z) * (β * (2 * x - 1) - γ * (2 * y - 1)) ≤ 0 := by
  refine sin_pi_ge_iff_of_prod_eq' h₀₀ h₁₀ (div_pos hδ (sq_pos_of_pos hα)) ?_
  rw [lowerMMinusMean₀₀_def, lowerMMinusMean₁₀_def]
  field_simp [hα.ne']
  ring

/-- Pairwise comparison (iii) of `\label{lem:3d-lower-mminus-compare}`:
`sin(π * U₀₀) ≥ sin(π * U₁₁) ↔ (2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0`. -/
theorem sin_pi_lowerMMinusMean₀₀_ge_₁₁_iff {β γ δ x y z : ℝ} (hβ : 0 < β) (hα : 0 < β - γ - δ)
    (h₀₀ : lowerMMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerMMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ≥
        Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) ↔
      (2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0 := by
  refine sin_pi_ge_iff_of_prod_eq' h₀₀ h₁₁ (div_pos hβ (sq_pos_of_pos hα)) ?_
  rw [lowerMMinusMean₀₀_def, lowerMMinusMean₁₁_def]
  field_simp [hα.ne']
  ring

/-- Pairwise comparison (iv) of `\label{lem:3d-lower-mminus-compare}`:
`sin(π * U₀₁) ≥ sin(π * U₁₁) ↔ (1 - 2 * z) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0`. -/
theorem sin_pi_lowerMMinusMean₀₁_ge_₁₁_iff {β γ δ x y z : ℝ} (hδ : 0 < δ) (hα : 0 < β - γ - δ)
    (h₀₁ : lowerMMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerMMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ≥
        Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) ↔
      (1 - 2 * z) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0 := by
  refine sin_pi_ge_iff_of_prod_eq' h₀₁ h₁₁ (div_pos hδ (sq_pos_of_pos hα)) ?_
  rw [lowerMMinusMean₀₁_def, lowerMMinusMean₁₁_def]
  field_simp [hα.ne']
  ring

/-- Pairwise comparison (v) of `\label{lem:3d-lower-mminus-compare}`:
`sin(π * U₁₀) ≥ sin(π * U₁₁) ↔ (1 - 2 * y) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0`. -/
theorem sin_pi_lowerMMinusMean₁₀_ge_₁₁_iff {β γ δ x y z : ℝ} (hγ : 0 < γ) (hα : 0 < β - γ - δ)
    (h₁₀ : lowerMMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerMMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) ≥
        Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) ↔
      (1 - 2 * y) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0 := by
  refine sin_pi_ge_iff_of_prod_eq' h₁₀ h₁₁ (div_pos hγ (sq_pos_of_pos hα)) ?_
  rw [lowerMMinusMean₁₀_def, lowerMMinusMean₁₁_def]
  field_simp [hα.ne']
  ring

/-- Pairwise comparison (vi) of `\label{lem:3d-lower-mminus-compare}`:
`sin(π * U₀₁) ≥ sin(π * U₁₀) ↔ (2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0`. -/
theorem sin_pi_lowerMMinusMean₀₁_ge_₁₀_iff {β γ δ x y z : ℝ} (hβ : 0 < β) (hα : 0 < β - γ - δ)
    (h₀₁ : lowerMMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerMMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ≥
        Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) ↔
      (2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0 := by
  refine sin_pi_ge_iff_of_prod_eq' h₀₁ h₁₀ (div_pos hβ (sq_pos_of_pos hα)) ?_
  rw [lowerMMinusMean₀₁_def, lowerMMinusMean₁₀_def]
  field_simp [hα.ne']
  ring

/-- Branch (i) of `\label{thm:3d-lower-mminus-best}`: `sin(π * U₀₀) ^ α` is the maximum when
`P ∧ Q ∧ T`. -/
theorem max_sin_pi_3d_lowerMMinus_eq_₀₀ {β γ δ x y z : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hβ : γ + δ < β)
    (h₀₀ : lowerMMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerMMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerMMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerMMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1)
    (hP : (1 - 2 * y) * (β * (2 * x - 1) - δ * (2 * z - 1)) ≤ 0)
    (hQ : (1 - 2 * z) * (β * (2 * x - 1) - γ * (2 * y - 1)) ≤ 0)
    (hT : (2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0) :
    max (Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ^ (β - γ - δ))
      (max (Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ^ (β - γ - δ))
        (max (Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) ^ (β - γ - δ))
          (Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) ^ (β - γ - δ)))) =
      Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ^ (β - γ - δ) := by
  have hβ0 : 0 < β := by linarith
  have hα : 0 < β - γ - δ := by linarith
  exact max4_eq_first
    (sin_pi_rpow_le_of_le' h₀₁ hα ((sin_pi_lowerMMinusMean₀₀_ge_₀₁_iff hγ hα h₀₀ h₀₁).mpr hP))
    (sin_pi_rpow_le_of_le' h₁₀ hα ((sin_pi_lowerMMinusMean₀₀_ge_₁₀_iff hδ hα h₀₀ h₁₀).mpr hQ))
    (sin_pi_rpow_le_of_le' h₁₁ hα ((sin_pi_lowerMMinusMean₀₀_ge_₁₁_iff hβ0 hα h₀₀ h₁₁).mpr hT))

/-- Branch (ii) of `\label{thm:3d-lower-mminus-best}`: `sin(π * U₀₁) ^ α` is the maximum when
`¬ P ∧ R ∧ V`. -/
theorem max_sin_pi_3d_lowerMMinus_eq_₀₁ {β γ δ x y z : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hβ : γ + δ < β)
    (h₀₀ : lowerMMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerMMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerMMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerMMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1)
    (hnP : ¬ ((1 - 2 * y) * (β * (2 * x - 1) - δ * (2 * z - 1)) ≤ 0))
    (hR : (1 - 2 * z) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0)
    (hV : (2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0) :
    max (Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ^ (β - γ - δ))
      (max (Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ^ (β - γ - δ))
        (max (Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) ^ (β - γ - δ))
          (Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) ^ (β - γ - δ)))) =
      Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ^ (β - γ - δ) := by
  have hβ0 : 0 < β := by linarith
  have hα : 0 < β - γ - δ := by linarith
  have h1 : Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ≤
      Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) := by
    by_contra! hlt
    exact hnP ((sin_pi_lowerMMinusMean₀₀_ge_₀₁_iff hγ hα h₀₀ h₀₁).mp hlt.le)
  exact max4_eq_second
    (sin_pi_rpow_le_of_le' h₀₀ hα h1)
    (sin_pi_rpow_le_of_le' h₁₀ hα ((sin_pi_lowerMMinusMean₀₁_ge_₁₀_iff hβ0 hα h₀₁ h₁₀).mpr hV))
    (sin_pi_rpow_le_of_le' h₁₁ hα ((sin_pi_lowerMMinusMean₀₁_ge_₁₁_iff hδ hα h₀₁ h₁₁).mpr hR))

/-- Branch (iii) of `\label{thm:3d-lower-mminus-best}`: `sin(π * U₁₀) ^ α` is the maximum when
`¬ Q ∧ S ∧ ¬ V`. -/
theorem max_sin_pi_3d_lowerMMinus_eq_₁₀ {β γ δ x y z : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hβ : γ + δ < β)
    (h₀₀ : lowerMMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerMMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerMMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerMMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1)
    (hnQ : ¬ ((1 - 2 * z) * (β * (2 * x - 1) - γ * (2 * y - 1)) ≤ 0))
    (hS : (1 - 2 * y) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0)
    (hnV : ¬ ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0)) :
    max (Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ^ (β - γ - δ))
      (max (Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ^ (β - γ - δ))
        (max (Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) ^ (β - γ - δ))
          (Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) ^ (β - γ - δ)))) =
      Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) ^ (β - γ - δ) := by
  have hβ0 : 0 < β := by linarith
  have hα : 0 < β - γ - δ := by linarith
  have h1 : Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ≤
      Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) := by
    by_contra! hlt
    exact hnQ ((sin_pi_lowerMMinusMean₀₀_ge_₁₀_iff hδ hα h₀₀ h₁₀).mp hlt.le)
  have h2 : Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ≤
      Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) := by
    by_contra! hlt
    exact hnV ((sin_pi_lowerMMinusMean₀₁_ge_₁₀_iff hβ0 hα h₀₁ h₁₀).mp hlt.le)
  exact max4_eq_third
    (sin_pi_rpow_le_of_le' h₀₀ hα h1)
    (sin_pi_rpow_le_of_le' h₀₁ hα h2)
    (sin_pi_rpow_le_of_le' h₁₁ hα ((sin_pi_lowerMMinusMean₁₀_ge_₁₁_iff hγ hα h₁₀ h₁₁).mpr hS))

/-- Branch (iv) of `\label{thm:3d-lower-mminus-best}`: `sin(π * U₁₁) ^ α` is the maximum when
`¬ R ∧ ¬ S ∧ ¬ T`. -/
theorem max_sin_pi_3d_lowerMMinus_eq_₁₁ {β γ δ x y z : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hβ : γ + δ < β)
    (h₀₀ : lowerMMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerMMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerMMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerMMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1)
    (hnR : ¬ ((1 - 2 * z) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0))
    (hnS : ¬ ((1 - 2 * y) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0))
    (hnT : ¬ ((2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0)) :
    max (Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ^ (β - γ - δ))
      (max (Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ^ (β - γ - δ))
        (max (Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) ^ (β - γ - δ))
          (Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) ^ (β - γ - δ)))) =
      Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) ^ (β - γ - δ) := by
  have hβ0 : 0 < β := by linarith
  have hα : 0 < β - γ - δ := by linarith
  have h1 : Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ≤
      Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) := by
    by_contra! hlt
    exact hnT ((sin_pi_lowerMMinusMean₀₀_ge_₁₁_iff hβ0 hα h₀₀ h₁₁).mp hlt.le)
  have h2 : Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ≤
      Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) := by
    by_contra! hlt
    exact hnR ((sin_pi_lowerMMinusMean₀₁_ge_₁₁_iff hδ hα h₀₁ h₁₁).mp hlt.le)
  have h3 : Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) ≤
      Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) := by
    by_contra! hlt
    exact hnS ((sin_pi_lowerMMinusMean₁₀_ge_₁₁_iff hγ hα h₁₀ h₁₁).mp hlt.le)
  exact max4_eq_fourth
    (sin_pi_rpow_le_of_le' h₀₀ hα h1)
    (sin_pi_rpow_le_of_le' h₀₁ hα h2)
    (sin_pi_rpow_le_of_le' h₁₀ hα h3)

/-- Exhaustiveness of the four dominance regions in `\label{thm:3d-lower-mminus-best}`. -/
theorem threeDimLowerMMinus_cases_exhaustive {β γ δ x y z : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hβ : γ + δ < β)
    (h₀₀ : lowerMMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerMMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerMMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerMMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1) :
    (((1 - 2 * y) * (β * (2 * x - 1) - δ * (2 * z - 1)) ≤ 0) ∧
      ((1 - 2 * z) * (β * (2 * x - 1) - γ * (2 * y - 1)) ≤ 0) ∧
      ((2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0)) ∨
    (¬ ((1 - 2 * y) * (β * (2 * x - 1) - δ * (2 * z - 1)) ≤ 0) ∧
      ((1 - 2 * z) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0) ∧
      ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0)) ∨
    (¬ ((1 - 2 * z) * (β * (2 * x - 1) - γ * (2 * y - 1)) ≤ 0) ∧
      ((1 - 2 * y) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0) ∧
      ¬ ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0)) ∨
    (¬ ((1 - 2 * z) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0) ∧
      ¬ ((1 - 2 * y) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0) ∧
      ¬ ((2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0)) := by
  have hβ0 : 0 < β := by linarith
  have hα : 0 < β - γ - δ := by linarith
  have eP := sin_pi_lowerMMinusMean₀₀_ge_₀₁_iff hγ hα h₀₀ h₀₁
  have eQ := sin_pi_lowerMMinusMean₀₀_ge_₁₀_iff hδ hα h₀₀ h₁₀
  have eR := sin_pi_lowerMMinusMean₀₁_ge_₁₁_iff hδ hα h₀₁ h₁₁
  have eS := sin_pi_lowerMMinusMean₁₀_ge_₁₁_iff hγ hα h₁₀ h₁₁
  have eT := sin_pi_lowerMMinusMean₀₀_ge_₁₁_iff hβ0 hα h₀₀ h₁₁
  have eV := sin_pi_lowerMMinusMean₀₁_ge_₁₀_iff hβ0 hα h₀₁ h₁₀
  rcases four_way_max_cases
    (s₀₀ := Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z))
    (s₀₁ := Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z))
    (s₁₀ := Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z))
    (s₁₁ := Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z)) with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨eP.mp h1, eQ.mp h2, eT.mp h3⟩
  · exact Or.inr (Or.inl ⟨fun h ↦ h1 (eP.mpr h), eR.mp h3, eV.mp h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨fun h ↦ h1 (eQ.mpr h), eS.mp h3, fun h ↦ h2 (eV.mpr h)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨fun h ↦ h2 (eR.mpr h), fun h ↦ h1 (eS.mpr h),
      fun h ↦ h3 (eT.mpr h)⟩))

/-- Piecewise closed-form formula for the best `(+, -, -)` three-dimensional lower bound
(`\label{thm:3d-lower-mminus-best}`). -/
theorem max_sin_pi_3d_lowerMMinus_eq_ite {β γ δ x y z : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hβ : γ + δ < β)
    (h₀₀ : lowerMMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerMMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerMMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerMMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1) :
    max (Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ^ (β - γ - δ))
      (max (Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ^ (β - γ - δ))
        (max (Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) ^ (β - γ - δ))
          (Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) ^ (β - γ - δ)))) =
      if ((1 - 2 * y) * (β * (2 * x - 1) - δ * (2 * z - 1)) ≤ 0) ∧
          ((1 - 2 * z) * (β * (2 * x - 1) - γ * (2 * y - 1)) ≤ 0) ∧
          ((2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0) then
        Real.sin (Real.pi * lowerMMinusMean₀₀ β γ δ x y z) ^ (β - γ - δ)
      else if ¬ ((1 - 2 * y) * (β * (2 * x - 1) - δ * (2 * z - 1)) ≤ 0) ∧
          ((1 - 2 * z) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0) ∧
          ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0) then
        Real.sin (Real.pi * lowerMMinusMean₀₁ β γ δ x y z) ^ (β - γ - δ)
      else if ¬ ((1 - 2 * z) * (β * (2 * x - 1) - γ * (2 * y - 1)) ≤ 0) ∧
          ((1 - 2 * y) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0) ∧
          ¬ ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0) then
        Real.sin (Real.pi * lowerMMinusMean₁₀ β γ δ x y z) ^ (β - γ - δ)
      else
        Real.sin (Real.pi * lowerMMinusMean₁₁ β γ δ x y z) ^ (β - γ - δ) := by
  classical
  split_ifs with c1 c2 c3
  · exact max_sin_pi_3d_lowerMMinus_eq_₀₀ hγ hδ hβ h₀₀ h₀₁ h₁₀ h₁₁ c1.1 c1.2.1 c1.2.2
  · exact max_sin_pi_3d_lowerMMinus_eq_₀₁ hγ hδ hβ h₀₀ h₀₁ h₁₀ h₁₁ c2.1 c2.2.1 c2.2.2
  · exact max_sin_pi_3d_lowerMMinus_eq_₁₀ hγ hδ hβ h₀₀ h₀₁ h₁₀ h₁₁ c3.1 c3.2.1 c3.2.2
  · rcases threeDimLowerMMinus_cases_exhaustive hγ hδ hβ h₀₀ h₀₁ h₁₀ h₁₁ with h1 | h2 | h3 | h4
    · exact absurd h1 c1
    · exact absurd h2 c2
    · exact absurd h3 c3
    · exact max_sin_pi_3d_lowerMMinus_eq_₁₁ hγ hδ hβ h₀₀ h₀₁ h₁₀ h₁₁ h4.1 h4.2.1 h4.2.2

end ThreeDimLowerMMinus

/-! ### Signature `(+, +, -)` Three-Dimensional Lower Bounds -/

section ThreeDimLowerPPMinus

/-- First `(+, +, -)` lower reflection mean `U₀₀ = (β * x + γ * y - δ * z) / (β + γ - δ)`
(`(E, F) = (∅, ∅)`). -/
noncomputable def lowerPPMinusMean₀₀ (β γ δ x y z : ℝ) : ℝ :=
  (β * x + γ * y - δ * z) / (β + γ - δ)

/-- Second `(+, +, -)` lower reflection mean `U₀₁ = (β * x + γ * (1 - y) - δ * z) / (β + γ - δ)`
(`(E, F) = ({2}, ∅)`). -/
noncomputable def lowerPPMinusMean₀₁ (β γ δ x y z : ℝ) : ℝ :=
  (β * x + γ * (1 - y) - δ * z) / (β + γ - δ)

/-- Third `(+, +, -)` lower reflection mean `U₁₀ = (β * (1 - x) + γ * y - δ * z) / (β + γ - δ)`
(`(E, F) = ({1}, ∅)`). -/
noncomputable def lowerPPMinusMean₁₀ (β γ δ x y z : ℝ) : ℝ :=
  (β * (1 - x) + γ * y - δ * z) / (β + γ - δ)

/-- Fourth `(+, +, -)` lower reflection mean
`U₁₁ = (β * (1 - x) + γ * (1 - y) - δ * z) / (β + γ - δ)` (`(E, F) = ({1, 2}, ∅)`). -/
noncomputable def lowerPPMinusMean₁₁ (β γ δ x y z : ℝ) : ℝ :=
  (β * (1 - x) + γ * (1 - y) - δ * z) / (β + γ - δ)

/-- Definitional unfolding of `lowerPPMinusMean₀₀`. -/
theorem lowerPPMinusMean₀₀_def (β γ δ x y z : ℝ) :
    lowerPPMinusMean₀₀ β γ δ x y z = (β * x + γ * y - δ * z) / (β + γ - δ) := rfl

/-- Definitional unfolding of `lowerPPMinusMean₀₁`. -/
theorem lowerPPMinusMean₀₁_def (β γ δ x y z : ℝ) :
    lowerPPMinusMean₀₁ β γ δ x y z = (β * x + γ * (1 - y) - δ * z) / (β + γ - δ) := rfl

/-- Definitional unfolding of `lowerPPMinusMean₁₀`. -/
theorem lowerPPMinusMean₁₀_def (β γ δ x y z : ℝ) :
    lowerPPMinusMean₁₀ β γ δ x y z = (β * (1 - x) + γ * y - δ * z) / (β + γ - δ) := rfl

/-- Definitional unfolding of `lowerPPMinusMean₁₁`. -/
theorem lowerPPMinusMean₁₁_def (β γ δ x y z : ℝ) :
    lowerPPMinusMean₁₁ β γ δ x y z = (β * (1 - x) + γ * (1 - y) - δ * z) / (β + γ - δ) := rfl

/-- Pairwise comparison (i) of `\label{lem:3d-lower-ppminus-compare}`:
`sin(π * U₀₀) ≥ sin(π * U₀₁) ↔ (2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0`. -/
theorem sin_pi_lowerPPMinusMean₀₀_ge_₀₁_iff {β γ δ x y z : ℝ} (hγ : 0 < γ) (hα : 0 < β + γ - δ)
    (h₀₀ : lowerPPMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerPPMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ≥
        Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ↔
      (2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0 := by
  refine sin_pi_ge_iff_of_prod_eq' h₀₀ h₀₁ (div_pos hγ (sq_pos_of_pos hα)) ?_
  rw [lowerPPMinusMean₀₀_def, lowerPPMinusMean₀₁_def]
  field_simp [hα.ne']
  ring

/-- Pairwise comparison (ii) of `\label{lem:3d-lower-ppminus-compare}`:
`sin(π * U₀₀) ≥ sin(π * U₁₀) ↔ (2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0`. -/
theorem sin_pi_lowerPPMinusMean₀₀_ge_₁₀_iff {β γ δ x y z : ℝ} (hβ : 0 < β) (hα : 0 < β + γ - δ)
    (h₀₀ : lowerPPMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerPPMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ≥
        Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) ↔
      (2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0 := by
  refine sin_pi_ge_iff_of_prod_eq' h₀₀ h₁₀ (div_pos hβ (sq_pos_of_pos hα)) ?_
  rw [lowerPPMinusMean₀₀_def, lowerPPMinusMean₁₀_def]
  field_simp [hα.ne']
  ring

/-- Pairwise comparison (iii) of `\label{lem:3d-lower-ppminus-compare}`:
`sin(π * U₀₀) ≥ sin(π * U₁₁) ↔ (β * (2 * x - 1) + γ * (2 * y - 1)) * (1 - 2 * z) ≤ 0`. -/
theorem sin_pi_lowerPPMinusMean₀₀_ge_₁₁_iff {β γ δ x y z : ℝ} (hδ : 0 < δ) (hα : 0 < β + γ - δ)
    (h₀₀ : lowerPPMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerPPMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ≥
        Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) ↔
      (β * (2 * x - 1) + γ * (2 * y - 1)) * (1 - 2 * z) ≤ 0 := by
  refine sin_pi_ge_iff_of_prod_eq' h₀₀ h₁₁ (div_pos hδ (sq_pos_of_pos hα)) ?_
  rw [lowerPPMinusMean₀₀_def, lowerPPMinusMean₁₁_def]
  field_simp [hα.ne']
  ring

/-- Pairwise comparison (iv) of `\label{lem:3d-lower-ppminus-compare}`:
`sin(π * U₀₁) ≥ sin(π * U₁₁) ↔ (2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0`. -/
theorem sin_pi_lowerPPMinusMean₀₁_ge_₁₁_iff {β γ δ x y z : ℝ} (hβ : 0 < β) (hα : 0 < β + γ - δ)
    (h₀₁ : lowerPPMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerPPMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ≥
        Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) ↔
      (2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0 := by
  refine sin_pi_ge_iff_of_prod_eq' h₀₁ h₁₁ (div_pos hβ (sq_pos_of_pos hα)) ?_
  rw [lowerPPMinusMean₀₁_def, lowerPPMinusMean₁₁_def]
  field_simp [hα.ne']
  ring

/-- Pairwise comparison (v) of `\label{lem:3d-lower-ppminus-compare}`:
`sin(π * U₁₀) ≥ sin(π * U₁₁) ↔ (2 * y - 1) * (β * (1 - 2 * x) + δ * (1 - 2 * z)) ≤ 0`. -/
theorem sin_pi_lowerPPMinusMean₁₀_ge_₁₁_iff {β γ δ x y z : ℝ} (hγ : 0 < γ) (hα : 0 < β + γ - δ)
    (h₁₀ : lowerPPMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerPPMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) ≥
        Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) ↔
      (2 * y - 1) * (β * (1 - 2 * x) + δ * (1 - 2 * z)) ≤ 0 := by
  refine sin_pi_ge_iff_of_prod_eq' h₁₀ h₁₁ (div_pos hγ (sq_pos_of_pos hα)) ?_
  rw [lowerPPMinusMean₁₀_def, lowerPPMinusMean₁₁_def]
  field_simp [hα.ne']
  ring

/-- Pairwise comparison (vi) of `\label{lem:3d-lower-ppminus-compare}`:
`sin(π * U₀₁) ≥ sin(π * U₁₀) ↔ (1 - 2 * z) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0`. -/
theorem sin_pi_lowerPPMinusMean₀₁_ge_₁₀_iff {β γ δ x y z : ℝ} (hδ : 0 < δ) (hα : 0 < β + γ - δ)
    (h₀₁ : lowerPPMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerPPMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ≥
        Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) ↔
      (1 - 2 * z) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0 := by
  refine sin_pi_ge_iff_of_prod_eq' h₀₁ h₁₀ (div_pos hδ (sq_pos_of_pos hα)) ?_
  rw [lowerPPMinusMean₀₁_def, lowerPPMinusMean₁₀_def]
  field_simp [hα.ne']
  ring

/-- Branch (i) of `\label{thm:3d-lower-ppminus-best}`: `sin(π * U₀₀) ^ α` is the maximum when
`P ∧ Q ∧ R`. -/
theorem max_sin_pi_3d_lowerPPMinus_eq_₀₀ {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hα : 0 < β + γ - δ)
    (h₀₀ : lowerPPMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerPPMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerPPMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerPPMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1)
    (hP : (2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0)
    (hQ : (2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0)
    (hR : (β * (2 * x - 1) + γ * (2 * y - 1)) * (1 - 2 * z) ≤ 0) :
    max (Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ^ (β + γ - δ))
      (max (Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ^ (β + γ - δ))
        (max (Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) ^ (β + γ - δ))
          (Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) ^ (β + γ - δ)))) =
      Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ^ (β + γ - δ) :=
  max4_eq_first
    (sin_pi_rpow_le_of_le' h₀₁ hα ((sin_pi_lowerPPMinusMean₀₀_ge_₀₁_iff hγ hα h₀₀ h₀₁).mpr hP))
    (sin_pi_rpow_le_of_le' h₁₀ hα ((sin_pi_lowerPPMinusMean₀₀_ge_₁₀_iff hβ hα h₀₀ h₁₀).mpr hQ))
    (sin_pi_rpow_le_of_le' h₁₁ hα ((sin_pi_lowerPPMinusMean₀₀_ge_₁₁_iff hδ hα h₀₀ h₁₁).mpr hR))

/-- Branch (ii) of `\label{thm:3d-lower-ppminus-best}`: `sin(π * U₀₁) ^ α` is the maximum when
`¬ P ∧ S ∧ V`. -/
theorem max_sin_pi_3d_lowerPPMinus_eq_₀₁ {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hα : 0 < β + γ - δ)
    (h₀₀ : lowerPPMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerPPMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerPPMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerPPMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1)
    (hnP : ¬ ((2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0))
    (hS : (2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0)
    (hV : (1 - 2 * z) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0) :
    max (Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ^ (β + γ - δ))
      (max (Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ^ (β + γ - δ))
        (max (Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) ^ (β + γ - δ))
          (Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) ^ (β + γ - δ)))) =
      Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ^ (β + γ - δ) := by
  have h1 : Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ≤
      Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) := by
    by_contra! hlt
    exact hnP ((sin_pi_lowerPPMinusMean₀₀_ge_₀₁_iff hγ hα h₀₀ h₀₁).mp hlt.le)
  exact max4_eq_second
    (sin_pi_rpow_le_of_le' h₀₀ hα h1)
    (sin_pi_rpow_le_of_le' h₁₀ hα ((sin_pi_lowerPPMinusMean₀₁_ge_₁₀_iff hδ hα h₀₁ h₁₀).mpr hV))
    (sin_pi_rpow_le_of_le' h₁₁ hα ((sin_pi_lowerPPMinusMean₀₁_ge_₁₁_iff hβ hα h₀₁ h₁₁).mpr hS))

/-- Branch (iii) of `\label{thm:3d-lower-ppminus-best}`: `sin(π * U₁₀) ^ α` is the maximum when
`¬ Q ∧ T ∧ ¬ V`. -/
theorem max_sin_pi_3d_lowerPPMinus_eq_₁₀ {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hα : 0 < β + γ - δ)
    (h₀₀ : lowerPPMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerPPMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerPPMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerPPMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1)
    (hnQ : ¬ ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0))
    (hT : (2 * y - 1) * (β * (1 - 2 * x) + δ * (1 - 2 * z)) ≤ 0)
    (hnV : ¬ ((1 - 2 * z) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0)) :
    max (Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ^ (β + γ - δ))
      (max (Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ^ (β + γ - δ))
        (max (Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) ^ (β + γ - δ))
          (Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) ^ (β + γ - δ)))) =
      Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) ^ (β + γ - δ) := by
  have h1 : Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ≤
      Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) := by
    by_contra! hlt
    exact hnQ ((sin_pi_lowerPPMinusMean₀₀_ge_₁₀_iff hβ hα h₀₀ h₁₀).mp hlt.le)
  have h2 : Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ≤
      Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) := by
    by_contra! hlt
    exact hnV ((sin_pi_lowerPPMinusMean₀₁_ge_₁₀_iff hδ hα h₀₁ h₁₀).mp hlt.le)
  exact max4_eq_third
    (sin_pi_rpow_le_of_le' h₀₀ hα h1)
    (sin_pi_rpow_le_of_le' h₀₁ hα h2)
    (sin_pi_rpow_le_of_le' h₁₁ hα ((sin_pi_lowerPPMinusMean₁₀_ge_₁₁_iff hγ hα h₁₀ h₁₁).mpr hT))

/-- Branch (iv) of `\label{thm:3d-lower-ppminus-best}`: `sin(π * U₁₁) ^ α` is the maximum when
`¬ R ∧ ¬ S ∧ ¬ T`. -/
theorem max_sin_pi_3d_lowerPPMinus_eq_₁₁ {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hα : 0 < β + γ - δ)
    (h₀₀ : lowerPPMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerPPMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerPPMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerPPMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1)
    (hnR : ¬ ((β * (2 * x - 1) + γ * (2 * y - 1)) * (1 - 2 * z) ≤ 0))
    (hnS : ¬ ((2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0))
    (hnT : ¬ ((2 * y - 1) * (β * (1 - 2 * x) + δ * (1 - 2 * z)) ≤ 0)) :
    max (Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ^ (β + γ - δ))
      (max (Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ^ (β + γ - δ))
        (max (Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) ^ (β + γ - δ))
          (Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) ^ (β + γ - δ)))) =
      Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) ^ (β + γ - δ) := by
  have h1 : Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ≤
      Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) := by
    by_contra! hlt
    exact hnR ((sin_pi_lowerPPMinusMean₀₀_ge_₁₁_iff hδ hα h₀₀ h₁₁).mp hlt.le)
  have h2 : Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ≤
      Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) := by
    by_contra! hlt
    exact hnS ((sin_pi_lowerPPMinusMean₀₁_ge_₁₁_iff hβ hα h₀₁ h₁₁).mp hlt.le)
  have h3 : Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) ≤
      Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) := by
    by_contra! hlt
    exact hnT ((sin_pi_lowerPPMinusMean₁₀_ge_₁₁_iff hγ hα h₁₀ h₁₁).mp hlt.le)
  exact max4_eq_fourth
    (sin_pi_rpow_le_of_le' h₀₀ hα h1)
    (sin_pi_rpow_le_of_le' h₀₁ hα h2)
    (sin_pi_rpow_le_of_le' h₁₀ hα h3)

/-- Exhaustiveness of the four dominance regions in `\label{thm:3d-lower-ppminus-best}`. -/
theorem threeDimLowerPPMinus_cases_exhaustive {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hα : 0 < β + γ - δ)
    (h₀₀ : lowerPPMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerPPMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerPPMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerPPMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1) :
    (((2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
      ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
      ((β * (2 * x - 1) + γ * (2 * y - 1)) * (1 - 2 * z) ≤ 0)) ∨
    (¬ ((2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
      ((2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0) ∧
      ((1 - 2 * z) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0)) ∨
    (¬ ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
      ((2 * y - 1) * (β * (1 - 2 * x) + δ * (1 - 2 * z)) ≤ 0) ∧
      ¬ ((1 - 2 * z) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0)) ∨
    (¬ ((β * (2 * x - 1) + γ * (2 * y - 1)) * (1 - 2 * z) ≤ 0) ∧
      ¬ ((2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0) ∧
      ¬ ((2 * y - 1) * (β * (1 - 2 * x) + δ * (1 - 2 * z)) ≤ 0)) := by
  have eP := sin_pi_lowerPPMinusMean₀₀_ge_₀₁_iff hγ hα h₀₀ h₀₁
  have eQ := sin_pi_lowerPPMinusMean₀₀_ge_₁₀_iff hβ hα h₀₀ h₁₀
  have eR := sin_pi_lowerPPMinusMean₀₀_ge_₁₁_iff hδ hα h₀₀ h₁₁
  have eS := sin_pi_lowerPPMinusMean₀₁_ge_₁₁_iff hβ hα h₀₁ h₁₁
  have eT := sin_pi_lowerPPMinusMean₁₀_ge_₁₁_iff hγ hα h₁₀ h₁₁
  have eV := sin_pi_lowerPPMinusMean₀₁_ge_₁₀_iff hδ hα h₀₁ h₁₀
  rcases four_way_max_cases
    (s₀₀ := Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z))
    (s₀₁ := Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z))
    (s₁₀ := Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z))
    (s₁₁ := Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z)) with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨eP.mp h1, eQ.mp h2, eR.mp h3⟩
  · exact Or.inr (Or.inl ⟨fun h ↦ h1 (eP.mpr h), eS.mp h3, eV.mp h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨fun h ↦ h1 (eQ.mpr h), eT.mp h3, fun h ↦ h2 (eV.mpr h)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨fun h ↦ h3 (eR.mpr h), fun h ↦ h2 (eS.mpr h),
      fun h ↦ h1 (eT.mpr h)⟩))

/-- Piecewise closed-form formula for the maximum of the four `(+, +, -)` candidates
(`\label{thm:3d-lower-ppminus-best}`). -/
theorem max_sin_pi_3d_lowerPPMinus_eq_ite {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hα : 0 < β + γ - δ)
    (h₀₀ : lowerPPMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : lowerPPMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : lowerPPMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : lowerPPMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1) :
    max (Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ^ (β + γ - δ))
      (max (Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ^ (β + γ - δ))
        (max (Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) ^ (β + γ - δ))
          (Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) ^ (β + γ - δ)))) =
      if ((2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
          ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
          ((β * (2 * x - 1) + γ * (2 * y - 1)) * (1 - 2 * z) ≤ 0) then
        Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ^ (β + γ - δ)
      else if ¬ ((2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
          ((2 * x - 1) * (γ * (1 - 2 * y) + δ * (1 - 2 * z)) ≤ 0) ∧
          ((1 - 2 * z) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0) then
        Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ^ (β + γ - δ)
      else if ¬ ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
          ((2 * y - 1) * (β * (1 - 2 * x) + δ * (1 - 2 * z)) ≤ 0) ∧
          ¬ ((1 - 2 * z) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0) then
        Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) ^ (β + γ - δ)
      else
        Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) ^ (β + γ - δ) := by
  classical
  split_ifs with c1 c2 c3
  · exact max_sin_pi_3d_lowerPPMinus_eq_₀₀ hβ hγ hδ hα h₀₀ h₀₁ h₁₀ h₁₁ c1.1 c1.2.1 c1.2.2
  · exact max_sin_pi_3d_lowerPPMinus_eq_₀₁ hβ hγ hδ hα h₀₀ h₀₁ h₁₀ h₁₁ c2.1 c2.2.1 c2.2.2
  · exact max_sin_pi_3d_lowerPPMinus_eq_₁₀ hβ hγ hδ hα h₀₀ h₀₁ h₁₀ h₁₁ c3.1 c3.2.1 c3.2.2
  · rcases threeDimLowerPPMinus_cases_exhaustive hβ hγ hδ hα h₀₀ h₀₁ h₁₀ h₁₁ with h1 | h2 | h3 | h4
    · exact absurd h1 c1
    · exact absurd h2 c2
    · exact absurd h3 c3
    · exact max_sin_pi_3d_lowerPPMinus_eq_₁₁ hβ hγ hδ hα h₀₀ h₀₁ h₁₀ h₁₁ h4.1 h4.2.1 h4.2.2

/-- **Repaired weight-splitting `(+, +, -)` lower bound** (`\label{cor:3d-lower-ppminus}`):
for any split `δ = δ₁ + δ₂` with `0 < δ₁ < β` and `0 < δ₂ < γ`, multiplying the two resulting
two-dimensional lower bounds yields a valid lower bound for
`sin(π * x) ^ β * sin(π * y) ^ γ / sin(π * z) ^ δ`. -/
theorem sin_pi_3d_lowerPPMinus_split_le_div {β γ δ δ₁ δ₂ x y z : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₁β : δ₁ < β) (hδ₂ : 0 < δ₂) (hδ₂γ : δ₂ < γ) (hδ_sum : δ₁ + δ₂ = δ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1)
    (hU₁ : lowerMean2D₀ β δ₁ x z ∈ Ioo 0 1) (hV₁ : lowerMean2D₁ β δ₁ x z ∈ Ioo 0 1)
    (hU₂ : lowerMean2D₀ γ δ₂ y z ∈ Ioo 0 1) (hV₂ : lowerMean2D₁ γ δ₂ y z ∈ Ioo 0 1) :
    max (Real.sin (Real.pi * lowerMean2D₀ β δ₁ x z) ^ (β - δ₁))
        (Real.sin (Real.pi * lowerMean2D₁ β δ₁ x z) ^ (β - δ₁)) *
      max (Real.sin (Real.pi * lowerMean2D₀ γ δ₂ y z) ^ (γ - δ₂))
        (Real.sin (Real.pi * lowerMean2D₁ γ δ₂ y z) ^ (γ - δ₂)) ≤
      Real.sin (Real.pi * x) ^ β * Real.sin (Real.pi * y) ^ γ / Real.sin (Real.pi * z) ^ δ := by
  have b1 := max_sin_pi_lowerMean2D_le_div hδ₁ hδ₁β hx hz hU₁ hV₁
  have b2 := max_sin_pi_lowerMean2D_le_div hδ₂ hδ₂γ hy hz hU₂ hV₂
  have hnonneg :
      0 ≤ max (Real.sin (Real.pi * lowerMean2D₀ γ δ₂ y z) ^ (γ - δ₂))
        (Real.sin (Real.pi * lowerMean2D₁ γ δ₂ y z) ^ (γ - δ₂)) :=
    le_max_of_le_left (Real.rpow_nonneg
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hU₂.1)
        (mul_lt_of_lt_one_right Real.pi_pos hU₂.2)).le _)
  have hdiv_nonneg : 0 ≤ Real.sin (Real.pi * x) ^ β / Real.sin (Real.pi * z) ^ δ₁ :=
    div_nonneg
      (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
        (mul_lt_of_lt_one_right Real.pi_pos hx.2)).le _)
      (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hz.1)
        (mul_lt_of_lt_one_right Real.pi_pos hz.2)).le _)
  have hmul := mul_le_mul b1 b2 hnonneg hdiv_nonneg
  have hsinz : 0 < Real.sin (Real.pi * z) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hz.1)
      (mul_lt_of_lt_one_right Real.pi_pos hz.2)
  have hrhs :
      (Real.sin (Real.pi * x) ^ β / Real.sin (Real.pi * z) ^ δ₁) *
          (Real.sin (Real.pi * y) ^ γ / Real.sin (Real.pi * z) ^ δ₂) =
        Real.sin (Real.pi * x) ^ β * Real.sin (Real.pi * y) ^ γ / Real.sin (Real.pi * z) ^ δ := by
    rw [div_mul_div_comm, ← Real.rpow_add hsinz, hδ_sum]
  rwa [hrhs] at hmul

/-- **Canonical proportional-splitting `(+, +, -)` lower bound** (`\label{cor:3d-lower-ppminus}`):
for `β, γ, δ > 0` with `δ < β + γ`, splitting `δ` proportionally as
`δ₁ = (β / (β + γ)) * δ` and `δ₂ = (γ / (β + γ)) * δ` yields a valid two-factor lower bound
under the exact weight hypotheses of `\label{cor:3d-lower-ppminus}`. -/
theorem sin_pi_3d_lowerPPMinus_prop_le_div {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hlt : δ < β + γ) (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1)
    (hU₁ : lowerMean2D₀ β ((β / (β + γ)) * δ) x z ∈ Ioo 0 1)
    (hV₁ : lowerMean2D₁ β ((β / (β + γ)) * δ) x z ∈ Ioo 0 1)
    (hU₂ : lowerMean2D₀ γ ((γ / (β + γ)) * δ) y z ∈ Ioo 0 1)
    (hV₂ : lowerMean2D₁ γ ((γ / (β + γ)) * δ) y z ∈ Ioo 0 1) :
    max (Real.sin (Real.pi * lowerMean2D₀ β ((β / (β + γ)) * δ) x z) ^
          (β - (β / (β + γ)) * δ))
        (Real.sin (Real.pi * lowerMean2D₁ β ((β / (β + γ)) * δ) x z) ^
          (β - (β / (β + γ)) * δ)) *
      max (Real.sin (Real.pi * lowerMean2D₀ γ ((γ / (β + γ)) * δ) y z) ^
          (γ - (γ / (β + γ)) * δ))
        (Real.sin (Real.pi * lowerMean2D₁ γ ((γ / (β + γ)) * δ) y z) ^
          (γ - (γ / (β + γ)) * δ)) ≤
      Real.sin (Real.pi * x) ^ β * Real.sin (Real.pi * y) ^ γ / Real.sin (Real.pi * z) ^ δ := by
  have hsum : 0 < β + γ := add_pos hβ hγ
  have hδ₁ : 0 < (β / (β + γ)) * δ := mul_pos (div_pos hβ hsum) hδ
  have hδ₂ : 0 < (γ / (β + γ)) * δ := mul_pos (div_pos hγ hsum) hδ
  have hδ₁β : (β / (β + γ)) * δ < β := by
    have h1 : (β / (β + γ)) * δ = β * (δ / (β + γ)) := by ring
    rw [h1]
    exact mul_lt_of_lt_one_right hβ ((div_lt_one hsum).mpr hlt)
  have hδ₂γ : (γ / (β + γ)) * δ < γ := by
    have h1 : (γ / (β + γ)) * δ = γ * (δ / (β + γ)) := by ring
    rw [h1]
    exact mul_lt_of_lt_one_right hγ ((div_lt_one hsum).mpr hlt)
  have hδ_sum : (β / (β + γ)) * δ + (γ / (β + γ)) * δ = δ := by
    field_simp [hsum.ne']
  exact sin_pi_3d_lowerPPMinus_split_le_div hδ₁ hδ₁β hδ₂ hδ₂γ hδ_sum hx hy hz hU₁ hV₁ hU₂ hV₂

end ThreeDimLowerPPMinus

end Papers.arxiv_2607_26092
