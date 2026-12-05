module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Roy
Cerqueti, Marco Ventura, "Manipulation testing based on Benford's Law for discrete scores",
arXiv:2607.13564 (v1), https://arxiv.org/abs/2607.13564. Original paper copyright (c) 2026
Roy Cerqueti, Marco Ventura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and counterexamples formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_13564.BenfordBandwidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetry Testing and Shifted-Cutoff Dominance

Formalization of Sections 4 and 5 of Cerqueti and Ventura, *"Manipulation testing based on
Benford's Law for discrete scores"* (`arXiv:2607.13564v1`):

- **Section 4.1 (`sec:method1`) — Tolerance threshold approach**:
  `Papers.arxiv_2607_13564.IsThresholdSymmetric`,
  `Papers.arxiv_2607_13564.isThresholdSymmetric_iff_sum_eq_two_mul` (Eqs. (12) and (13)),
  `Papers.arxiv_2607_13564.bandwidthScale` ($\Gamma$),
  `Papers.arxiv_2607_13564.normLeftThresh` ($\tilde{X}_j^{(-)}$),
  `Papers.arxiv_2607_13564.normRightThresh` ($\tilde{X}_j^{(+)}$),
  `Papers.arxiv_2607_13564.thresholdDist` ($D(\tilde{\mathcal{X}}^{(-)},
  \tilde{\mathcal{X}}^{(+)})$, Eq. (14)), nonnegativity, symmetry, exact zero characterization,
  and the strict upper bound $D < 1 / 3$.
- **Section 4.2 (`sec:method2`) — Reflected-threshold MAD approach**:
  `Papers.arxiv_2607_13564.reflectLeftThresh` ($Y_k^{(-)}$),
  `Papers.arxiv_2607_13564.reflectRightThresh` ($Y_k^{(+)}$),
  `Papers.arxiv_2607_13564.reflectedRightProbs` ($p_j^{(+)}$),
  `Papers.arxiv_2607_13564.reflectedLeftProbs` ($p_j^{(-)}$), simplex validity,
  `Papers.arxiv_2607_13564.method2MadPlus`, `Papers.arxiv_2607_13564.method2MadMinus` (Eq. (17)),
  global and one-sided partial symmetry predicates (`Papers.arxiv_2607_13564.IsMethod2Symmetric`,
  `Papers.arxiv_2607_13564.IsMethod2Asymmetric`, `Papers.arxiv_2607_13564.IsLeftOnlySymmetric`,
  `Papers.arxiv_2607_13564.IsRightOnlySymmetric`), and the unified symmetry consistency theorem
  `Papers.arxiv_2607_13564.method1_and_method2_of_symmetric`.
- **Section 5 (`sec:simulation`) — Shifted-cutoff dominance and finite-sample rescaling**:
  continuous and discrete shifted-cutoff left-tail mass dominance for symmetric unimodal
  distributions (`Papers.arxiv_2607_13564.shifted_cutoff_left_dominance_continuous`,
  `Papers.arxiv_2607_13564.shifted_cutoff_left_dominance_discrete`), Footnote 1 point-mass collapse
  $\frac{2(1 - \log_{10} 2)}{9} \in (0.155326, 0.155327)$
  (`Papers.arxiv_2607_13564.footnote_one_point_mass_mad`), and Cano et al. (2025)
  $\sqrt{M}$-rescaled MAD critical thresholds (`Papers.arxiv_2607_13564.canoScaledMAD`).
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2607_13564

/-! ### Section 4.1: Tolerance Threshold Approach -/

section MethodOne

/-- Exact threshold symmetry condition $C - X_j^{(-)} = X_j^{(+)} - C$ for $j \in \mathrm{Fin}\,9$
(`\eqref{eq:cond}`). -/
def IsThresholdSymmetric (C : ℝ) (xMinus xPlus : Fin 9 → ℝ) : Prop :=
  ∀ j : Fin 9, C - xMinus j = xPlus j - C

theorem isThresholdSymmetric_def (C : ℝ) (xMinus xPlus : Fin 9 → ℝ) :
    IsThresholdSymmetric C xMinus xPlus = (∀ j : Fin 9, C - xMinus j = xPlus j - C) :=
  rfl

@[simp, grind =]
theorem isThresholdSymmetric_iff {C : ℝ} {xMinus xPlus : Fin 9 → ℝ} :
    IsThresholdSymmetric C xMinus xPlus ↔ ∀ j : Fin 9, C - xMinus j = xPlus j - C :=
  Iff.rfl

/-- Algebraic equivalence between `\eqref{eq:cond}` ($C - X_j^{(-)} = X_j^{(+)} - C$) and
`\eqref{eq:cond2}` ($2C - X_j^{(-)} - X_j^{(+)} = 0$). -/
theorem isThresholdSymmetric_iff_sum_eq_two_mul (C : ℝ) (xMinus xPlus : Fin 9 → ℝ) :
    IsThresholdSymmetric C xMinus xPlus ↔ ∀ j : Fin 9, 2 * C - xMinus j - xPlus j = 0 := by
  rw [isThresholdSymmetric_iff]
  refine forall_congr' fun j ↦ ?_
  constructor <;> intro h <;> linarith

/-- Bandwidth normalization scale $\Gamma = \max\{C - X_9^{(-)}, X_9^{(+)} - C\}$ (Section 4.1). -/
def bandwidthScale (C xMinus9 xPlus9 : ℝ) : ℝ :=
  max (C - xMinus9) (xPlus9 - C)

theorem bandwidthScale_def (C xMinus9 xPlus9 : ℝ) :
    bandwidthScale C xMinus9 xPlus9 = max (C - xMinus9) (xPlus9 - C) :=
  rfl

@[simp, grind =]
theorem bandwidthScale_apply (C xMinus9 xPlus9 : ℝ) :
    bandwidthScale C xMinus9 xPlus9 = max (C - xMinus9) (xPlus9 - C) :=
  rfl

/-- Normalized left thresholds $\tilde{X}_j^{(-)} = \frac{C - X_j^{(-)}}{\Gamma}$ for
$j \in \mathrm{Fin}\,9$. -/
noncomputable def normLeftThresh (C : ℝ) (xMinus : Fin 9 → ℝ) (Γ : ℝ) (j : Fin 9) : ℝ :=
  (C - xMinus j) / Γ

/-- Normalized right thresholds $\tilde{X}_j^{(+)} = \frac{X_j^{(+)} - C}{\Gamma}$ for
$j \in \mathrm{Fin}\,9$. -/
noncomputable def normRightThresh (C : ℝ) (xPlus : Fin 9 → ℝ) (Γ : ℝ) (j : Fin 9) : ℝ :=
  (xPlus j - C) / Γ

@[simp, grind =]
theorem normLeftThresh_apply (C : ℝ) (xMinus : Fin 9 → ℝ) (Γ : ℝ) (j : Fin 9) :
    normLeftThresh C xMinus Γ j = (C - xMinus j) / Γ :=
  rfl

@[simp, grind =]
theorem normRightThresh_apply (C : ℝ) (xPlus : Fin 9 → ℝ) (Γ : ℝ) (j : Fin 9) :
    normRightThresh C xPlus Γ j = (xPlus j - C) / Γ :=
  rfl

/-- Every normalized threshold lies in $(0, 1]$ whenever the raw thresholds lie strictly on their
respective sides of $C$ within distance $\Gamma > 0$. -/
theorem normThresh_mem_Ioc {C : ℝ} {xMinus xPlus : Fin 9 → ℝ} {Γ : ℝ} (hΓ : 0 < Γ)
    (hord : ∀ j : Fin 9, xMinus j < C ∧ C < xPlus j)
    (hle : ∀ j : Fin 9, C - xMinus j ≤ Γ ∧ xPlus j - C ≤ Γ) (j : Fin 9) :
    normLeftThresh C xMinus Γ j ∈ Set.Ioc 0 1 ∧
      normRightThresh C xPlus Γ j ∈ Set.Ioc 0 1 := by
  rw [normLeftThresh_apply, normRightThresh_apply]
  refine ⟨⟨div_pos (sub_pos.mpr (hord j).1) hΓ, (div_le_one hΓ).mpr (hle j).1⟩,
    ⟨div_pos (sub_pos.mpr (hord j).2) hΓ, (div_le_one hΓ).mpr (hle j).2⟩⟩

/-- Method 1 normalized-threshold distance statistic
$D(\tilde{\mathcal{X}}^{(-)}, \tilde{\mathcal{X}}^{(+)}) =
\frac{1}{9} \sqrt{\sum_{j=1}^9 |\tilde{X}_j^{(-)} - \tilde{X}_j^{(+)}|}$ (`\eqref{eq:test}`). -/
noncomputable def thresholdDist (xTildeMinus xTildePlus : Fin 9 → ℝ) : ℝ :=
  √(∑ j : Fin 9, |xTildeMinus j - xTildePlus j|) / 9

theorem thresholdDist_def (xTildeMinus xTildePlus : Fin 9 → ℝ) :
    thresholdDist xTildeMinus xTildePlus =
      √(∑ j : Fin 9, |xTildeMinus j - xTildePlus j|) / 9 :=
  rfl

@[simp, grind =]
theorem thresholdDist_apply (xTildeMinus xTildePlus : Fin 9 → ℝ) :
    thresholdDist xTildeMinus xTildePlus =
      √(∑ j : Fin 9, |xTildeMinus j - xTildePlus j|) / 9 :=
  rfl

/-- Nonnegativity of `thresholdDist`. -/
theorem thresholdDist_nonneg (xTildeMinus xTildePlus : Fin 9 → ℝ) :
    0 ≤ thresholdDist xTildeMinus xTildePlus := by
  rw [thresholdDist_apply]
  positivity

/-- Symmetry of `thresholdDist`. -/
theorem thresholdDist_symm (xTildeMinus xTildePlus : Fin 9 → ℝ) :
    thresholdDist xTildeMinus xTildePlus = thresholdDist xTildePlus xTildeMinus := by
  simp_rw [thresholdDist_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _

/-- Zero characterization: for nonzero scale $\Gamma \neq 0$, `thresholdDist` vanishes if and
only if the raw thresholds satisfy `IsThresholdSymmetric C xMinus xPlus`. -/
theorem thresholdDist_eq_zero_iff {C : ℝ} {xMinus xPlus : Fin 9 → ℝ} {Γ : ℝ} (hΓ : Γ ≠ 0) :
    thresholdDist (normLeftThresh C xMinus Γ) (normRightThresh C xPlus Γ) = 0 ↔
      IsThresholdSymmetric C xMinus xPlus := by
  have hsum_nn : 0 ≤ ∑ j : Fin 9,
      |normLeftThresh C xMinus Γ j - normRightThresh C xPlus Γ j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [thresholdDist_apply, div_eq_zero_iff, or_iff_left (by norm_num), Real.sqrt_eq_zero hsum_nn,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _), isThresholdSymmetric_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Finset.mem_univ, true_imp_iff, abs_eq_zero, sub_eq_zero, normLeftThresh_apply,
    normRightThresh_apply, div_eq_div_iff hΓ hΓ]
  exact ⟨fun h ↦ mul_right_cancel₀ hΓ h, fun h ↦ congrArg (· * Γ) h⟩

/-- Sharp upper bound $D(\tilde{\mathcal{X}}^{(-)}, \tilde{\mathcal{X}}^{(+)}) < \frac{1}{3}$
whenever all normalized thresholds lie in $(0, 1]$. -/
theorem thresholdDist_lt_one_third {xTildeMinus xTildePlus : Fin 9 → ℝ}
    (hmem : ∀ j : Fin 9, xTildeMinus j ∈ Set.Ioc 0 1 ∧ xTildePlus j ∈ Set.Ioc 0 1) :
    thresholdDist xTildeMinus xTildePlus < 1 / 3 := by
  rw [thresholdDist_apply]
  have hterm : ∀ j : Fin 9, |xTildeMinus j - xTildePlus j| < 1 := fun j ↦ by
    obtain ⟨⟨hm0, hm1⟩, ⟨hp0, hp1⟩⟩ := hmem j
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hsum : ∑ j : Fin 9, |xTildeMinus j - xTildePlus j| < 9 := by
    calc
      ∑ j : Fin 9, |xTildeMinus j - xTildePlus j| < ∑ _j : Fin 9, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hterm j
      _ = 9 := by simp
  have hsqrt : √(∑ j : Fin 9, |xTildeMinus j - xTildePlus j|) < 3 := by
    have h3 : (3 : ℝ) = √9 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [h3]
    exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum
  linarith

end MethodOne

/-! ### Section 4.2: Reflected-Threshold MAD Asymmetry Tests -/

section MethodTwo

/-- Reflected left-side thresholds $Y_k^{(-)} = 2C - X_k^{(+)}$ satisfying
$C - Y_k^{(-)} = X_k^{(+)} - C$ (Section 4.2). -/
def reflectLeftThresh (C : ℝ) (xPlus : Fin 9 → ℝ) (k : Fin 9) : ℝ :=
  2 * C - xPlus k

/-- Reflected right-side thresholds $Y_k^{(+)} = 2C - X_k^{(-)}$ satisfying
$Y_k^{(+)} - C = C - X_k^{(-)}$ (Section 4.2). -/
def reflectRightThresh (C : ℝ) (xMinus : Fin 9 → ℝ) (k : Fin 9) : ℝ :=
  2 * C - xMinus k

@[simp, grind =]
theorem reflectLeftThresh_apply (C : ℝ) (xPlus : Fin 9 → ℝ) (k : Fin 9) :
    reflectLeftThresh C xPlus k = 2 * C - xPlus k :=
  rfl

@[simp, grind =]
theorem reflectRightThresh_apply (C : ℝ) (xMinus : Fin 9 → ℝ) (k : Fin 9) :
    reflectRightThresh C xMinus k = 2 * C - xMinus k :=
  rfl

/-- Equidistant reflection identities $C - Y_k^{(-)} = X_k^{(+)} - C$ and
$Y_k^{(+)} - C = C - X_k^{(-)}$. -/
theorem cutoff_sub_reflectLeftThresh (C : ℝ) (xPlus : Fin 9 → ℝ) (k : Fin 9) :
    C - reflectLeftThresh C xPlus k = xPlus k - C := by
  rw [reflectLeftThresh_apply]
  ring

theorem reflectRightThresh_sub_cutoff (C : ℝ) (xMinus : Fin 9 → ℝ) (k : Fin 9) :
    reflectRightThresh C xMinus k - C = C - xMinus k := by
  rw [reflectRightThresh_apply]
  ring

/-- Right-side reflected bin probability distribution $p^{(+)}$ (`\eqref{eq:prop+}`) over the
reflected grid $C < Y_1^{(+)} < \dots < Y_9^{(+)}$. -/
noncomputable def reflectedRightProbs (d : DiscreteScoreDist) (C : ℝ) (yPlus : Fin 9 → ℝ) :
    Fin 9 → ℝ :=
  rightSideBinShares d C (yPlus 8) (Fin.init yPlus)

/-- Left-side reflected bin probability distribution $p^{(-)}$ (`\eqref{eq:prop-}`, repaired with
left-side window normalizer) over the reflected grid $Y_9^{(-)} < \dots < Y_1^{(-)} < C$. -/
noncomputable def reflectedLeftProbs (d : DiscreteScoreDist) (C : ℝ) (yMinus : Fin 9 → ℝ) :
    Fin 9 → ℝ :=
  leftSideBinShares d (yMinus 8) C (Fin.init yMinus)

@[simp, grind =]
theorem reflectedRightProbs_apply (d : DiscreteScoreDist) (C : ℝ) (yPlus : Fin 9 → ℝ)
    (j : Fin 9) :
    reflectedRightProbs d C yPlus j =
      rightSideBinShares d C (yPlus 8) (Fin.init yPlus) j :=
  rfl

@[simp, grind =]
theorem reflectedLeftProbs_apply (d : DiscreteScoreDist) (C : ℝ) (yMinus : Fin 9 → ℝ)
    (j : Fin 9) :
    reflectedLeftProbs d C yMinus j =
      leftSideBinShares d (yMinus 8) C (Fin.init yMinus) j :=
  rfl

/-- When $C < Y_1^{(+)} < \dots < Y_9^{(+)}$ and the right window $[C, Y_9^{(+)})$ has
positive probability mass, `reflectedRightProbs d C yPlus` is a probability distribution on
$\mathrm{Fin}\,9$. -/
theorem isProbDist_reflectedRightProbs (d : DiscreteScoreDist) {C : ℝ} {yPlus : Fin 9 → ℝ}
    (hmono : StrictMono (rightGridPoint C (Fin.init yPlus) (yPlus 8)))
    (hpos : 0 < d.intervalProb C (yPlus 8)) :
    IsProbDist (reflectedRightProbs d C yPlus) :=
  isProbDist_rightSideBinShares d hmono hpos

/-- When $Y_9^{(-)} < \dots < Y_1^{(-)} < C$ and the left window $[Y_9^{(-)}, C)$ has
positive probability mass, `reflectedLeftProbs d C yMinus` is a probability distribution on
$\mathrm{Fin}\,9$. -/
theorem isProbDist_reflectedLeftProbs (d : DiscreteScoreDist) {C : ℝ} {yMinus : Fin 9 → ℝ}
    (hanti : StrictAnti (leftGridPoint (yMinus 8) (Fin.init yMinus) C))
    (hpos : 0 < d.intervalProb (yMinus 8) C) :
    IsProbDist (reflectedLeftProbs d C yMinus) :=
  isProbDist_leftSideBinShares d hanti hpos

/-- Method 2 right-side MAD statistic
$\mathrm{MAD}^{(+)} = \frac{1}{9} \sum_{j=1}^9 |p_j^{(+)} - B_j|$ (`\eqref{eq:MADs}`). -/
noncomputable def method2MadPlus (d : DiscreteScoreDist) (C : ℝ) (xMinus : Fin 9 → ℝ) : ℝ :=
  benfordMAD (reflectedRightProbs d C (reflectRightThresh C xMinus))

/-- Method 2 left-side MAD statistic
$\mathrm{MAD}^{(-)} = \frac{1}{9} \sum_{j=1}^9 |p_j^{(-)} - B_j|$ (`\eqref{eq:MADs}`). -/
noncomputable def method2MadMinus (d : DiscreteScoreDist) (C : ℝ) (xPlus : Fin 9 → ℝ) : ℝ :=
  benfordMAD (reflectedLeftProbs d C (reflectLeftThresh C xPlus))

@[simp, grind =]
theorem method2MadPlus_apply (d : DiscreteScoreDist) (C : ℝ) (xMinus : Fin 9 → ℝ) :
    method2MadPlus d C xMinus =
      benfordMAD (reflectedRightProbs d C (reflectRightThresh C xMinus)) :=
  rfl

@[simp, grind =]
theorem method2MadMinus_apply (d : DiscreteScoreDist) (C : ℝ) (xPlus : Fin 9 → ℝ) :
    method2MadMinus d C xPlus =
      benfordMAD (reflectedLeftProbs d C (reflectLeftThresh C xPlus)) :=
  rfl

/-- Method 2 global symmetry classification: $\mathrm{MAD}^{(-)} < \lambda$ and
$\mathrm{MAD}^{(+)} < \lambda$ (Section 4.2). -/
def IsMethod2Symmetric (madMinus madPlus lam : ℝ) : Prop :=
  madMinus < lam ∧ madPlus < lam

/-- Method 2 asymmetry classification: failure of `IsMethod2Symmetric` (Section 4.2). -/
def IsMethod2Asymmetric (madMinus madPlus lam : ℝ) : Prop :=
  ¬ IsMethod2Symmetric madMinus madPlus lam

/-- Partial left-symmetry (right-asymmetry) regime: $\mathrm{MAD}^{(-)} < \lambda \le
\mathrm{MAD}^{(+)}$ (Sections 4.2 and 5). -/
def IsLeftOnlySymmetric (madMinus madPlus lam : ℝ) : Prop :=
  madMinus < lam ∧ lam ≤ madPlus

/-- Partial right-symmetry (left-asymmetry) regime: $\mathrm{MAD}^{(+)} < \lambda \le
\mathrm{MAD}^{(-)}$ (Sections 4.2 and 5). -/
def IsRightOnlySymmetric (madMinus madPlus lam : ℝ) : Prop :=
  madPlus < lam ∧ lam ≤ madMinus

@[simp, grind =]
theorem isMethod2Symmetric_iff {madMinus madPlus lam : ℝ} :
    IsMethod2Symmetric madMinus madPlus lam ↔ madMinus < lam ∧ madPlus < lam :=
  Iff.rfl

@[simp, grind =]
theorem isMethod2Asymmetric_iff {madMinus madPlus lam : ℝ} :
    IsMethod2Asymmetric madMinus madPlus lam ↔ lam ≤ madMinus ∨ lam ≤ madPlus := by
  rw [IsMethod2Asymmetric, isMethod2Symmetric_iff, not_and_or, not_lt, not_lt]

@[simp, grind =]
theorem isLeftOnlySymmetric_iff {madMinus madPlus lam : ℝ} :
    IsLeftOnlySymmetric madMinus madPlus lam ↔ madMinus < lam ∧ lam ≤ madPlus :=
  Iff.rfl

@[simp, grind =]
theorem isRightOnlySymmetric_iff {madMinus madPlus lam : ℝ} :
    IsRightOnlySymmetric madMinus madPlus lam ↔ madPlus < lam ∧ lam ≤ madMinus :=
  Iff.rfl

/-- Exhaustive decomposition of Method 2 asymmetry into one-sided partial symmetry and
two-sided nonconformity. -/
theorem method2_classification_cases {madMinus madPlus lam : ℝ}
    (hasym : IsMethod2Asymmetric madMinus madPlus lam) :
    IsLeftOnlySymmetric madMinus madPlus lam ∨
      IsRightOnlySymmetric madMinus madPlus lam ∨
      (lam ≤ madMinus ∧ lam ≤ madPlus) := by
  rw [isMethod2Asymmetric_iff] at hasym
  rcases le_or_gt lam madMinus with hm | hm <;> rcases le_or_gt lam madPlus with hp | hp
  · exact Or.inr (Or.inr ⟨hm, hp⟩)
  · exact Or.inr (Or.inl ⟨hp, hm⟩)
  · exact Or.inl ⟨hm, hp⟩
  · rcases hasym with h | h <;> linarith

/-- Unified symmetry consistency theorem: if `d` is symmetric around $C$ with zero boundary
atoms on the Benford grid and `xPlus` defines right-side Benford thresholds on $[C, X_9^{(+)})$,
then reflecting `xPlus` across $C$ produces exact left-side Benford thresholds (`\eqref{eq:cond}`),
makes Method 1's normalized distance $D(\tilde{\mathcal{X}}^{(-)}, \tilde{\mathcal{X}}^{(+)})$
vanish identically, and makes both Method 2 reflected distributions equal `benfordFirstDigit`
with $\mathrm{MAD}^{(-)} = \mathrm{MAD}^{(+)} = 0$. -/
theorem method1_and_method2_of_symmetric {d : DiscreteScoreDist} {C : ℝ}
    (hsym : d.IsSymmetricAt C) {xPlus : Fin 9 → ℝ}
    (hright : IsRightBenfordThresholds d C (xPlus 8) (Fin.init xPlus))
    (hpos : 0 < d.intervalProb C (xPlus 8))
    (hnoatom : ∀ k : Fin 10, d.pmf (rightGridPoint C (Fin.init xPlus) (xPlus 8) k) = 0) :
    let xMinus : Fin 9 → ℝ := reflectLeftThresh C xPlus
    let Γ : ℝ := bandwidthScale C (xMinus 8) (xPlus 8)
    IsThresholdSymmetric C xMinus xPlus ∧
      thresholdDist (normLeftThresh C xMinus Γ) (normRightThresh C xPlus Γ) = 0 ∧
      reflectedRightProbs d C (reflectRightThresh C xMinus) = benfordFirstDigit ∧
      reflectedLeftProbs d C (reflectLeftThresh C xPlus) = benfordFirstDigit ∧
      method2MadPlus d C xMinus = 0 ∧
      method2MadMinus d C xPlus = 0 ∧
      ∀ lam : ℝ, 0 < lam →
        IsMethod2Symmetric (method2MadMinus d C xPlus) (method2MadPlus d C xMinus) lam := by
  intro xMinus Γ
  have htsym : IsThresholdSymmetric C xMinus xPlus := by
    intro j
    simp only [xMinus, reflectLeftThresh_apply]
    ring
  have hΓ_pos : 0 < Γ := by
    have hlt := hright.1 (by decide : (0 : Fin 10) < 9)
    rw [rightGridPoint_zero, rightGridPoint_last] at hlt
    exact (sub_pos.mpr hlt).trans_le (le_max_right _ _)
  have hD : thresholdDist (normLeftThresh C xMinus Γ) (normRightThresh C xPlus Γ) = 0 :=
    (thresholdDist_eq_zero_iff hΓ_pos.ne').mpr htsym
  have hleft : IsLeftBenfordThresholds d (xMinus 8) C (Fin.init xMinus) := by
    have hinit : Fin.init xMinus = fun i ↦ 2 * C - Fin.init xPlus i := rfl
    rw [hinit]
    exact isLeftBenfordThresholds_reflect_of_isRight hsym hnoatom hright
  have hleft_pos : 0 < d.intervalProb (xMinus 8) C := by
    have hle := hright.1.monotone (Fin.zero_le 9)
    rw [rightGridPoint_zero, rightGridPoint_last] at hle
    have hrefl := d.intervalProb_reflect hsym hle (hnoatom 0) (hnoatom 9)
    rw [show 2 * C - C = C by ring] at hrefl
    change 0 < d.intervalProb (2 * C - xPlus 8) C
    rw [hrefl]
    exact hpos
  have hp_left : reflectedLeftProbs d C (reflectLeftThresh C xPlus) = benfordFirstDigit :=
    leftSideBinShares_eq_benfordFirstDigit hleft hleft_pos
  have hrefl_right : reflectRightThresh C xMinus = xPlus := by
    ext j
    simp [xMinus]
  have hp_right : reflectedRightProbs d C (reflectRightThresh C xMinus) = benfordFirstDigit := by
    ext j
    rw [hrefl_right, reflectedRightProbs_apply,
      rightSideBinShares_eq_benfordFirstDigit hright hpos]
  have hmad_plus : method2MadPlus d C xMinus = 0 := by
    rw [method2MadPlus_apply, hp_right, (benfordMAD_eq_zero_iff _).mpr rfl]
  have hmad_minus : method2MadMinus d C xPlus = 0 := by
    rw [method2MadMinus_apply, hp_left, (benfordMAD_eq_zero_iff _).mpr rfl]
  refine ⟨htsym, hD, hp_right, hp_left, hmad_plus, hmad_minus, fun lam hlam ↦ ?_⟩
  rw [isMethod2Symmetric_iff, hmad_minus, hmad_plus]
  exact ⟨hlam, hlam⟩

end MethodTwo

/-! ### Section 5: Shifted-Cutoff Unimodal Dominance and Finite-Sample Rescaling -/

section SimulationTheory

/-- A real-valued function `f` is unimodal at `C` if it is nondecreasing on $(-\infty, C]$ and
nonincreasing on $[C, +\infty)$. -/
def IsUnimodalAt (f : ℝ → ℝ) (C : ℝ) : Prop :=
  MonotoneOn f (Set.Iic C) ∧ AntitoneOn f (Set.Ici C)

/-- Continuous shifted-cutoff left-tail dominance (Section 5): if `f` is symmetric about $C$
and unimodal at $C$ (`IsUnimodalAt f C`), shifting the cutoff rightward to $C + \beta$ ($\beta > 0$)
yields $\int_{C+\beta}^{C+\beta+r} f(x)\,dx \le \int_{C+\beta-r}^{C+\beta} f(x)\,dx$ for every
radius $r \ge 0$. -/
theorem shifted_cutoff_left_dominance_continuous {f : ℝ → ℝ} {C : ℝ}
    (hsym : ∀ t : ℝ, f (C - t) = f (C + t)) (huni : IsUnimodalAt f C)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hintL : IntervalIntegrable f volume (C + β - r) (C + β))
    (hintR : IntervalIntegrable f volume (C + β) (C + β + r)) :
    ∫ x in (C + β)..(C + β + r), f x ≤ ∫ x in (C + β - r)..(C + β), f x := by
  have hL :
      (∫ x in (C + β - r)..(C + β), f x) = ∫ t in (0 : ℝ)..r, f (C + β - t) := by
    simp [sub_zero]
  have hR :
      (∫ x in (C + β)..(C + β + r), f x) = ∫ t in (0 : ℝ)..r, f (C + β + t) := by
    simp [add_zero]
  rw [hL, hR]
  refine intervalIntegral.integral_mono_on hr ?_ ?_ fun t ht ↦ ?_
  · simpa using hintR.comp_add_left (C + β)
  · simpa using (hintL.comp_sub_left (C + β)).symm
  · have ht0 : 0 ≤ t := ht.1
    have hle_abs : |β - t| ≤ β + t := by
      rcases le_total t β with htb | hbt
      · rw [abs_of_nonneg (sub_nonneg.mpr htb)]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hbt)]
        linarith
    have hval : f (C + β - t) = f (C + |β - t|) := by
      rcases le_total t β with htb | hbt
      · rw [abs_of_nonneg (sub_nonneg.mpr htb)]
        ring_nf
      · rw [abs_of_nonpos (sub_nonpos.mpr hbt)]
        have hsub : C + β - t = C - (t - β) := by ring
        have hadd : C + (t - β) = C + -(β - t) := by ring
        rw [hsub, hsym (t - β), hadd]
    rw [hval]
    exact huni.2 (by simp [abs_nonneg]) (by simp; linarith) (by linarith)

/-- Discrete shifted-cutoff left-tail dominance (Section 5): if `d` is symmetric about $C$ and
monotone nonincreasing on $d.\mathrm{support} \cap [C, +\infty)$, shifting the cutoff rightward to
$C + \beta$ ($\beta \ge 0$) gives
$\sum_{t \in S} f(C + \beta + t) \le \sum_{t \in S} f(C + \beta - t)$ for any finite set
$S \subset \mathbb{R}_{\ge 0}$ satisfying $C + |\beta - t| \in d.\mathrm{support}$ on $S$. -/
theorem shifted_cutoff_left_dominance_discrete {d : DiscreteScoreDist} {C : ℝ}
    (hsym : d.IsSymmetricAt C)
    (hanti : ∀ y z : ℝ, 0 ≤ y → y ≤ z → C + y ∈ d.support → C + z ∈ d.support →
      d.pmf (C + z) ≤ d.pmf (C + y))
    {β : ℝ} (hβ : 0 ≤ β) (S : Finset ℝ) (hS : ∀ t ∈ S, 0 ≤ t)
    (hcov : ∀ t ∈ S, C + |β - t| ∈ d.support) :
    ∑ t ∈ S, d.pmf (C + β + t) ≤ ∑ t ∈ S, d.pmf (C + β - t) := by
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht0 : 0 ≤ t := hS t ht
  have hle_abs : |β - t| ≤ β + t := by
    rcases le_total t β with htb | hbt
    · rw [abs_of_nonneg (sub_nonneg.mpr htb)]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hbt)]
      linarith
  have hval : d.pmf (C + β - t) = d.pmf (C + |β - t|) := by
    rcases le_total t β with htb | hbt
    · rw [abs_of_nonneg (sub_nonneg.mpr htb)]
      ring_nf
    · rw [abs_of_nonpos (sub_nonpos.mpr hbt)]
      have hsym' := hsym (C + (t - β))
      rw [show 2 * C - (C + (t - β)) = C + β - t by ring,
        show C + (t - β) = C + -(β - t) by ring] at hsym'
      exact hsym'
  by_cases hmem : C + β + t ∈ d.support
  · rw [hval, add_assoc]
    exact hanti |β - t| (β + t) (abs_nonneg _) hle_abs (hcov t ht) (add_assoc C β t ▸ hmem)
  · rw [d.eq_zero_of_notMem _ hmem]
    exact d.nonneg _

/-- Point-mass collapse under extreme bandwidth asymmetry (Section 5, Footnote 1): when
$Y_9^{(-)} < \dots < Y_1^{(-)} < C$, the first reflected bin $[Y_1^{(-)}, C)$ carries positive
mass, and all left-window mass on $[Y_9^{(-)}, C)$ lies inside $[Y_1^{(-)}, C)$
(`d.intervalProb (yMinus 8) (yMinus 0) = 0`), then $p^{(-)} = \mathbf{e}_1$. -/
theorem reflectedLeftProbs_eq_piSingle_zero {d : DiscreteScoreDist} {C : ℝ} {yMinus : Fin 9 → ℝ}
    (hanti : StrictAnti (leftGridPoint (yMinus 8) (Fin.init yMinus) C))
    (hpos0 : 0 < d.intervalProb (yMinus 0) C)
    (hzero : d.intervalProb (yMinus 8) (yMinus 0) = 0) :
    reflectedLeftProbs d C yMinus = Pi.single 0 (1 : ℝ) := by
  let g : Fin 10 → ℝ := leftGridPoint (yMinus 8) (Fin.init yMinus) C
  have hg0 : g 0 = C := leftGridPoint_zero _ _ _
  have hg1 : g 1 = yMinus 0 := leftGridPoint_mid (yMinus 8) (Fin.init yMinus) C 0
  have hg9 : g 9 = yMinus 8 := leftGridPoint_last _ _ _
  have hy80 : yMinus 8 ≤ yMinus 0 := by
    rw [← hg9, ← hg1]
    exact (hanti (by decide : (1 : Fin 10) < 9)).le
  have hy0C : yMinus 0 ≤ C := by
    rw [← hg1, ← hg0]
    exact (hanti (by decide : (0 : Fin 10) < 1)).le
  have hwin_eq : d.intervalProb (yMinus 8) C = d.intervalProb (yMinus 0) C := by
    have hadd := d.intervalProb_add_intervalProb hy80 hy0C
    rw [hzero, zero_add] at hadd
    exact hadd.symm
  have hwin_pos : 0 < d.intervalProb (yMinus 8) C := hwin_eq ▸ hpos0
  ext j
  rw [reflectedLeftProbs_apply, leftSideBinShares_apply, Pi.single_apply]
  change d.intervalProb (g j.succ) (g j.castSucc) / d.intervalProb (yMinus 8) C =
    if j = 0 then (1 : ℝ) else 0
  by_cases hj0 : j = 0
  · subst hj0
    have hs0 : (0 : Fin 9).succ = 1 := rfl
    have hc0 : (0 : Fin 9).castSucc = 0 := rfl
    rw [hs0, hc0, hg1, hg0, ← hwin_eq, div_self hwin_pos.ne']
    simp
  · have hj_pos : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
    have h1_le_cast : (1 : Fin 10) ≤ j.castSucc := Fin.mk_le_mk.mpr hj_pos
    have hsucc_le_9 : j.succ ≤ (9 : Fin 10) := Fin.is_le j.succ
    have hlo : yMinus 8 ≤ g j.succ := hg9 ▸ hanti.antitone hsucc_le_9
    have hhi : g j.castSucc ≤ yMinus 0 := hg1 ▸ hanti.antitone h1_le_cast
    have hbin_nn : 0 ≤ d.intervalProb (g j.succ) (g j.castSucc) := d.intervalProb_nonneg _ _
    have hbin_le : d.intervalProb (g j.succ) (g j.castSucc) ≤ 0 := by
      rw [← hzero]
      exact d.intervalProb_mono hlo hhi
    have hbin_zero : d.intervalProb (g j.succ) (g j.castSucc) = 0 := le_antisymm hbin_le hbin_nn
    rw [hbin_zero, zero_div]
    simp [hj0]

/-- Point-mass collapse under extreme bandwidth asymmetry (Section 5, Footnote 1): when
$Y_9^{(-)} < \dots < Y_1^{(-)} < C$, the first reflected bin $[Y_1^{(-)}, C)$ carries positive
mass, and $[Y_9^{(-)}, Y_1^{(-)})$ carries zero mass, one obtains $p^{(-)} = \mathbf{e}_1$ and
$\mathrm{MAD}^{(-)} = \frac{2(1 - \log_{10} 2)}{9} \in (0.155326, 0.155327)$. -/
theorem footnote_one_point_mass_mad {d : DiscreteScoreDist} {C : ℝ} {yMinus : Fin 9 → ℝ}
    (hanti : StrictAnti (leftGridPoint (yMinus 8) (Fin.init yMinus) C))
    (hpos0 : 0 < d.intervalProb (yMinus 0) C)
    (hzero : d.intervalProb (yMinus 8) (yMinus 0) = 0) :
    reflectedLeftProbs d C yMinus = Pi.single 0 (1 : ℝ) ∧
      benfordMAD (reflectedLeftProbs d C yMinus) = 2 * (1 - benfordFirstDigit 0) / 9 ∧
      (155326 : ℝ) / 1000000 < benfordMAD (reflectedLeftProbs d C yMinus) ∧
      benfordMAD (reflectedLeftProbs d C yMinus) < (155327 : ℝ) / 1000000 := by
  have hp : reflectedLeftProbs d C yMinus = Pi.single 0 (1 : ℝ) :=
    reflectedLeftProbs_eq_piSingle_zero hanti hpos0 hzero
  refine ⟨hp, ?_⟩
  rw [hp]
  exact ⟨benfordMAD_pi_single 0, benfordMAD_pi_single_zero_gt, benfordMAD_pi_single_zero_lt⟩

/-- Cano et al. (2025) sample-size rescaled MAD statistic $\sqrt{M} \cdot \mathrm{MAD}(p)$
(Section 5, line 639). -/
noncomputable def canoScaledMAD (M : ℕ) (p : Fin 9 → ℝ) : ℝ :=
  √(M : ℝ) * benfordMAD p

@[simp, grind =]
theorem canoScaledMAD_apply (M : ℕ) (p : Fin 9 → ℝ) :
    canoScaledMAD M p = √(M : ℝ) * benfordMAD p :=
  rfl

/-- Equivalence $\sqrt{M} \cdot \mathrm{MAD}(p) < c \iff \mathrm{MAD}(p) < c / \sqrt{M}$ for
$M \ge 1$ (Section 5, line 639). -/
theorem canoScaledMAD_lt_iff {M : ℕ} (hM : 0 < M) (p : Fin 9 → ℝ) (crit : ℝ) :
    canoScaledMAD M p < crit ↔ benfordMAD p < crit / √(M : ℝ) := by
  have hsqrt : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  rw [canoScaledMAD_apply, mul_comm, lt_div_iff₀ hsqrt]

end SimulationTheory

end Papers.arxiv_2607_13564
