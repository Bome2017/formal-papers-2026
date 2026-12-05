module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sambit Mishra, Urbashi Mitra, "On the
   Identifiability of Mixed Ordinal and Exponential Family Causal DAGs under Linear Parametric
   Models", arXiv:2609.17942 (v1), https://arxiv.org/abs/2609.17942v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17942.BivariateLogOdds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Distributional Identifiability of Bivariate Mixed Ordinal and Exponential-Family Models

This module formalizes the bivariate causal direction identifiability results for mixed ordinal and
regular one-parameter exponential-family Linear Parametric Models (LPMs) from `arXiv:2609.17942v1`
(Section 3.1 & Appendices A.4–A.5) under standard Lean axioms:

1. **Sufficient condition for general cumulative links**:
   `IsCumulativeLink`, `generalLinkCumProb`, `generalLinkCondProb`, `GeneralLinkReverseModel`,
   `generalLinkReverseModelSet`, `generalLinkLowerLogOdds`, `generalLinkUpperLogOdds`,
   `not_const_on_three_of_strictConcaveOn_or_strictConvexOn`,
   `strictConcaveOn_or_strictConvexOn_linear_combination`, and `isBivarIdentifiable_generalLink`.
2. **Bivariate identifiability for ordered-logit and exponential-family nodes**:
   `psiReparam`, `psiQuadratic`, `psiReparam_exp_eq`,
   `deriv_psiReparam_eq_zero_iff_psiQuadratic_eq_zero`, `psiQuadratic_root_mul_neg`,
   `existsUnique_pos_root_psiQuadratic`, `not_const_on_three_pos_psiReparam`,
   `isBivarIdentifiable_orderedLogit_expFamily_by_psiQuadratic` (the $t = e^{vy}$ critical-point
   quadratic proof of Appendix A.4), `isBivarIdentifiable_orderedLogit_expFamily_by_curvature`
   (the opposing-curvature proof via Proposition 2 and Lemma 2),
   `isBivarIdentifiable_orderedLogit_expFamily_by_not_expFamily` (the exponential-family mismatch
   proof of Appendix A.4 via Proposition 1), `isBivarIdentifiable_orderedLogit_expFamily`, and its
   `encard` / `ncard` variants.

## Main declarations

- `Papers.arxiv_2609_17942.IsCumulativeLink`,
  `Papers.arxiv_2609_17942.generalLinkCumProb`,
  `Papers.arxiv_2609_17942.generalLinkCondProb`,
  `Papers.arxiv_2609_17942.GeneralLinkReverseModel`,
  `Papers.arxiv_2609_17942.generalLinkReverseModelSet`,
  `Papers.arxiv_2609_17942.generalLinkLowerLogOdds`,
  `Papers.arxiv_2609_17942.generalLinkUpperLogOdds`,
  `Papers.arxiv_2609_17942.not_const_on_three_of_strictConcaveOn_or_strictConvexOn`,
  `Papers.arxiv_2609_17942.isBivarIdentifiable_generalLink`
- `Papers.arxiv_2609_17942.psiReparam`,
  `Papers.arxiv_2609_17942.psiQuadratic`,
  `Papers.arxiv_2609_17942.psiReparam_exp_eq`,
  `Papers.arxiv_2609_17942.deriv_psiReparam_eq_zero_iff_psiQuadratic_eq_zero`,
  `Papers.arxiv_2609_17942.psiQuadratic_root_mul_neg`,
  `Papers.arxiv_2609_17942.existsUnique_pos_root_psiQuadratic`,
  `Papers.arxiv_2609_17942.not_const_on_three_pos_psiReparam`,
  `Papers.arxiv_2609_17942.isBivarIdentifiable_orderedLogit_expFamily_by_psiQuadratic`,
  `Papers.arxiv_2609_17942.isBivarIdentifiable_orderedLogit_expFamily_by_curvature`,
  `Papers.arxiv_2609_17942.isBivarIdentifiable_orderedLogit_expFamily_by_not_expFamily`,
  `Papers.arxiv_2609_17942.isBivarIdentifiable_orderedLogit_expFamily`,
  `Papers.arxiv_2609_17942.isBivarIdentifiable_orderedLogit_expFamily_of_three_le_encard`,
  `Papers.arxiv_2609_17942.isBivarIdentifiable_orderedLogit_expFamily_of_three_le_ncard`

## Source correspondence

- `bare_jrnl_0.tex` (`arXiv:2609.17942v1`):
  - Section 3.1, Proposition 2, and Appendix A.5 (`\label{app:proof_general_link}`,
    `\label{eq:gl_jnt}`–`\label{eq:gl_lambda}`):
    `IsCumulativeLink`, `generalLinkCumProb`, `generalLinkCondProb`, `GeneralLinkReverseModel`,
    `generalLinkReverseModelSet`, `generalLinkLowerLogOdds`, `generalLinkUpperLogOdds`,
    `not_const_on_three_of_strictConcaveOn_or_strictConvexOn`, `isBivarIdentifiable_generalLink`.
  - Section 3.1, Theorem 1, and Appendix A.4
    (`\label{app:proof_general_id}`, Figure 3 `\label{fig:curvature}`,
    `\label{eq:p_eq_lgo_eq_t2}`–`\label{eq:p2_cond}`):
    `psiReparam`, `psiQuadratic`, `psiReparam_exp_eq`,
    `deriv_psiReparam_eq_zero_iff_psiQuadratic_eq_zero`, `psiQuadratic_root_mul_neg`,
    `existsUnique_pos_root_psiQuadratic`, `not_const_on_three_pos_psiReparam`,
    `isBivarIdentifiable_orderedLogit_expFamily_by_psiQuadratic`,
    `isBivarIdentifiable_orderedLogit_expFamily_by_curvature`,
    `isBivarIdentifiable_orderedLogit_expFamily_by_not_expFamily`,
    `isBivarIdentifiable_orderedLogit_expFamily`.

## Formalization Notes

None.
-/

@[expose] public section

open Function MeasureTheory

namespace Papers.arxiv_2609_17942

/-! ### 1. General Cumulative Link Models and Opposing-Curvature Identifiability -/

section GeneralCumulativeLink

/-- Helper deriving `0 < b / a` from `0 < a * b`. -/
private lemma div_pos_of_mul_pos {a b : ℝ} (h : 0 < a * b) : 0 < b / a := by
  rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact div_pos hb ha
  · exact div_pos_of_neg_of_neg hb ha

/-- Helper ordering any three pairwise distinct real numbers into a strictly increasing triple
$z_1 < z_2 < z_3$ within `{y₁, y₂, y₃}`. -/
private lemma order_three_distinct {y₁ y₂ y₃ : ℝ}
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) :
    ∃ z₁ z₂ z₃ : ℝ, z₁ ∈ ({y₁, y₂, y₃} : Set ℝ) ∧ z₂ ∈ ({y₁, y₂, y₃} : Set ℝ) ∧
      z₃ ∈ ({y₁, y₂, y₃} : Set ℝ) ∧ z₁ < z₂ ∧ z₂ < z₃ := by
  rcases lt_or_gt_of_ne h12 with h12' | h21'
  · rcases lt_or_gt_of_ne h23 with h23' | h32'
    · exact ⟨y₁, y₂, y₃, by simp, by simp, by simp, h12', h23'⟩
    · rcases lt_or_gt_of_ne h13 with h13' | h31'
      · exact ⟨y₁, y₃, y₂, by simp, by simp, by simp, h13', h32'⟩
      · exact ⟨y₃, y₁, y₂, by simp, by simp, by simp, h31', h12'⟩
  · rcases lt_or_gt_of_ne h13 with h13' | h31'
    · exact ⟨y₂, y₁, y₃, by simp, by simp, by simp, h21', h13'⟩
    · rcases lt_or_gt_of_ne h23 with h23' | h32'
      · exact ⟨y₂, y₃, y₁, by simp, by simp, by simp, h23', h31'⟩
      · exact ⟨y₃, y₂, y₁, by simp, by simp, by simp, h32', h21'⟩

/-- Predicate asserting that $F : \mathbb{R} \to \mathbb{R}$ is a continuous, strictly increasing
cumulative link function taking values in $(0, 1)$. -/
def IsCumulativeLink (F : ℝ → ℝ) : Prop :=
  Continuous F ∧ StrictMono F ∧ ∀ z : ℝ, F z ∈ Set.Ioo 0 1

/-- Definitional unfolding of `IsCumulativeLink`. -/
lemma isCumulativeLink_def (F : ℝ → ℝ) :
    IsCumulativeLink F = (Continuous F ∧ StrictMono F ∧ ∀ z : ℝ, F z ∈ Set.Ioo 0 1) := rfl

/-- Characterization of `IsCumulativeLink`. -/
@[simp, grind =] theorem isCumulativeLink_iff {F : ℝ → ℝ} :
    IsCumulativeLink F ↔ Continuous F ∧ StrictMono F ∧ ∀ z : ℝ, F z ∈ Set.Ioo 0 1 := .rfl

/-- Continuity of a cumulative link function `F`. -/
theorem IsCumulativeLink.continuous {F : ℝ → ℝ} (hF : IsCumulativeLink F) : Continuous F := hF.1

/-- Strict monotonicity of a cumulative link function `F`. -/
theorem IsCumulativeLink.strictMono {F : ℝ → ℝ} (hF : IsCumulativeLink F) : StrictMono F := hF.2.1

/-- Range bound $F(z) \in (0, 1)$ for a cumulative link function `F`. -/
theorem IsCumulativeLink.mem_Ioo {F : ℝ → ℝ} (hF : IsCumulativeLink F) (z : ℝ) :
    F z ∈ Set.Ioo 0 1 := hF.2.2 z

/-- Strict positivity $0 < F(z)$ for a cumulative link function `F`. -/
theorem IsCumulativeLink.pos {F : ℝ → ℝ} (hF : IsCumulativeLink F) (z : ℝ) :
    0 < F z := (hF.mem_Ioo z).1

/-- Upper bound $F(z) < 1$ for a cumulative link function `F`. -/
theorem IsCumulativeLink.lt_one {F : ℝ → ℝ} (hF : IsCumulativeLink F) (z : ℝ) :
    F z < 1 := (hF.mem_Ioo z).2

/-- The standard logistic sigmoid $\sigma(z) = (1 + e^{-z})^{-1}$ is a cumulative link function. -/
theorem isCumulativeLink_sigmoid : IsCumulativeLink Real.sigmoid :=
  ⟨continuous_sigmoid, Real.sigmoid_strictMono,
    fun z ↦ ⟨Real.sigmoid_pos z, Real.sigmoid_lt_one z⟩⟩

/-- Cumulative probability $F(\gamma_k - z)$ in the $s$-category general cumulative link ordinal
model with boundary conventions $F(\gamma_0 - z) = 0$ and $F(\gamma_k - z) = 1$ for $k \ge s$. -/
def generalLinkCumProb (F : ℝ → ℝ) (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k < s then F (γ k - z) else 1

/-- Definitional unfolding of `generalLinkCumProb`. -/
lemma generalLinkCumProb_def (F : ℝ → ℝ) (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    generalLinkCumProb F s γ z k = if k = 0 then 0 else if k < s then F (γ k - z) else 1 := rfl

/-- Boundary convention `generalLinkCumProb F s γ z 0 = 0`. -/
@[simp, grind =] theorem generalLinkCumProb_zero (F : ℝ → ℝ) (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) :
    generalLinkCumProb F s γ z 0 = 0 := rfl

/-- For $0 < k < s$, `generalLinkCumProb F s γ z k = F (γ k - z)`. -/
theorem generalLinkCumProb_of_pos_of_lt (F : ℝ → ℝ) {s : ℕ} (γ : ℕ → ℝ) (z : ℝ) {k : ℕ}
    (hk0 : 0 < k) (hks : k < s) : generalLinkCumProb F s γ z k = F (γ k - z) := by
  rw [generalLinkCumProb_def]; split_ifs <;> first | rfl | omega

/-- For $0 < s \le k$, `generalLinkCumProb F s γ z k = 1`. -/
theorem generalLinkCumProb_of_ge (F : ℝ → ℝ) {s : ℕ} (γ : ℕ → ℝ) (z : ℝ) {k : ℕ}
    (hs : 0 < s) (hks : s ≤ k) : generalLinkCumProb F s γ z k = 1 := by
  rw [generalLinkCumProb_def]; split_ifs <;> first | rfl | omega

/-- At $k = s > 0$, `generalLinkCumProb F s γ z s = 1`. -/
@[simp] theorem generalLinkCumProb_self (F : ℝ → ℝ) {s : ℕ} (γ : ℕ → ℝ) (z : ℝ) (hs : 0 < s) :
    generalLinkCumProb F s γ z s = 1 := generalLinkCumProb_of_ge F γ z hs le_rfl

/-- Specializing `generalLinkCumProb` to `Real.sigmoid` recovers `ordinalCumProb`. -/
@[simp, grind =] theorem generalLinkCumProb_sigmoid_eq_ordinalCumProb
    (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    generalLinkCumProb Real.sigmoid s γ z k = ordinalCumProb s γ z k := rfl

/-- Conditional probability $p_{X \mid Y}(x \mid y) = F(\gamma_x - vy) - F(\gamma_{x-1} - vy)$. -/
def generalLinkCondProb (F : ℝ → ℝ) (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) (x : ℕ) : ℝ :=
  generalLinkCumProb F s γ (v * y) x - generalLinkCumProb F s γ (v * y) (x - 1)

/-- Definitional unfolding of `generalLinkCondProb`. -/
lemma generalLinkCondProb_def (F : ℝ → ℝ) (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) (x : ℕ) :
    generalLinkCondProb F s γ v y x =
      generalLinkCumProb F s γ (v * y) x - generalLinkCumProb F s γ (v * y) (x - 1) := rfl

/-- Evaluation of `generalLinkCondProb`. -/
@[simp, grind =] theorem generalLinkCondProb_apply (F : ℝ → ℝ) (s : ℕ) (γ : ℕ → ℝ)
    (v y : ℝ) (x : ℕ) :
    generalLinkCondProb F s γ v y x =
      generalLinkCumProb F s γ (v * y) x - generalLinkCumProb F s γ (v * y) (x - 1) := rfl

/-- Specializing `generalLinkCondProb` to `Real.sigmoid` recovers `orderedLogitCondProb`. -/
theorem generalLinkCondProb_sigmoid_eq_orderedLogitCondProb
    (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) (x : ℕ) :
    generalLinkCondProb Real.sigmoid s γ v y x = orderedLogitCondProb s γ v y x := rfl

/-- For $s \ge 2$, the category-$1$ general-link conditional probability is $F(\gamma_1 - vy)$. -/
theorem generalLinkCondProb_one (F : ℝ → ℝ) {s : ℕ} (hs : 2 ≤ s) (γ : ℕ → ℝ) (v y : ℝ) :
    generalLinkCondProb F s γ v y 1 = F (γ 1 - v * y) := by
  rw [generalLinkCondProb_def, Nat.sub_self, generalLinkCumProb_zero, sub_zero,
    generalLinkCumProb_of_pos_of_lt F γ (v * y) Nat.one_pos (by omega)]

/-- For interior categories $2 \le x < s$, `generalLinkCondProb F s γ v y x` equals
$F(\gamma_x - vy) - F(\gamma_{x-1} - vy)$. -/
theorem generalLinkCondProb_of_lt (F : ℝ → ℝ) {s : ℕ} (γ : ℕ → ℝ) (v y : ℝ) {x : ℕ}
    (hx : 2 ≤ x) (hxs : x < s) :
    generalLinkCondProb F s γ v y x = F (γ x - v * y) - F (γ (x - 1) - v * y) := by
  rw [generalLinkCondProb_def, generalLinkCumProb_of_pos_of_lt F γ (v * y) (by omega) hxs,
    generalLinkCumProb_of_pos_of_lt F γ (v * y) (by omega) (by omega)]

/-- For $s \ge 3$, the category-$2$ general-link conditional probability is
$F(\gamma_2 - vy) - F(\gamma_1 - vy)$. -/
theorem generalLinkCondProb_two (F : ℝ → ℝ) {s : ℕ} (hs : 3 ≤ s) (γ : ℕ → ℝ) (v y : ℝ) :
    generalLinkCondProb F s γ v y 2 = F (γ 2 - v * y) - F (γ 1 - v * y) :=
  generalLinkCondProb_of_lt F γ v y le_rfl hs

/-- For $s \ge 2$, the top-category ($x = s$) general-link conditional probability is
$1 - F(\gamma_{s-1} - vy)$. -/
theorem generalLinkCondProb_last (F : ℝ → ℝ) {s : ℕ} (hs : 2 ≤ s) (γ : ℕ → ℝ) (v y : ℝ) :
    generalLinkCondProb F s γ v y s = 1 - F (γ (s - 1) - v * y) := by
  rw [generalLinkCondProb_def, generalLinkCumProb_self F γ (v * y) (by omega),
    generalLinkCumProb_of_pos_of_lt F γ (v * y) (by omega) (by omega)]

/-- For $s \ge 3$, the penultimate-category ($x = s - 1$) general-link conditional probability is
$F(\gamma_{s-1} - vy) - F(\gamma_{s-2} - vy)$. -/
theorem generalLinkCondProb_pred_last (F : ℝ → ℝ) {s : ℕ} (hs : 3 ≤ s) (γ : ℕ → ℝ) (v y : ℝ) :
    generalLinkCondProb F s γ v y (s - 1) = F (γ (s - 1) - v * y) - F (γ (s - 2) - v * y) := by
  have hsub : s - 1 - 1 = s - 2 := by omega
  rw [generalLinkCondProb_of_lt F γ v y (by omega) (by omega), hsub]

/-- Continuity of `y ↦ generalLinkCondProb F s γ v y x` for any cumulative link `F`. -/
theorem IsCumulativeLink.continuous_generalLinkCondProb {F : ℝ → ℝ} (hF : IsCumulativeLink F)
    (s : ℕ) (γ : ℕ → ℝ) (v : ℝ) (x : ℕ) :
    Continuous (fun y : ℝ ↦ generalLinkCondProb F s γ v y x) := by
  have hcum : ∀ k : ℕ, Continuous (fun y : ℝ ↦ generalLinkCumProb F s γ (v * y) k) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simpa [generalLinkCumProb_def] using continuous_const
    · by_cases hks : k < s
      · have hlin : Continuous (fun y : ℝ ↦ γ k - v * y) :=
          continuous_const.sub (continuous_const.mul continuous_id)
        have heq : (fun y : ℝ ↦ generalLinkCumProb F s γ (v * y) k) =
            fun y : ℝ ↦ F (γ k - v * y) := by
          ext y; exact generalLinkCumProb_of_pos_of_lt F γ (v * y) (Nat.pos_of_ne_zero hk0) hks
        rw [heq]; exact hF.continuous.comp hlin
      · have heq : (fun y : ℝ ↦ generalLinkCumProb F s γ (v * y) k) = fun _ : ℝ ↦ (1 : ℝ) := by
          ext y; rw [generalLinkCumProb_def]; split_ifs; rfl
        rw [heq]; exact continuous_const
  exact (hcum x).sub (hcum (x - 1))

/-- Strict positivity of `generalLinkCondProb F s γ v y x` for $x \in \{1, \dots, s\}$ under
`IsCumulativeLink F` and `IsOrderedCutpoints s γ`. -/
theorem IsCumulativeLink.generalLinkCondProb_pos {F : ℝ → ℝ} (hF : IsCumulativeLink F)
    {s : ℕ} {γ : ℕ → ℝ} (hγ : IsOrderedCutpoints s γ) (v y : ℝ)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 s) : 0 < generalLinkCondProb F s γ v y x := by
  have hs : 2 ≤ s := hγ.two_le
  rcases Finset.mem_Icc.mp hx with ⟨hx1, hxs⟩
  rcases eq_or_lt_of_le hx1 with rfl | hx2
  · rw [generalLinkCondProb_one F hs]; exact hF.pos _
  · rcases eq_or_lt_of_le hxs with rfl | hxlt
    · rw [generalLinkCondProb_last F hs, sub_pos]; exact hF.lt_one _
    · rw [generalLinkCondProb_of_lt F γ v y hx2 hxlt, sub_pos]
      apply hF.strictMono
      have hcut : γ (x - 1) < γ x := hγ.lt_of_lt (by omega) (by omega) (by omega)
      linarith

/-- Telescoping sum of `generalLinkCondProb F s γ v y x` over $x \in \{1, \dots, k\}$. -/
theorem sum_Icc_generalLinkCondProb (F : ℝ → ℝ) (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) (k : ℕ) :
    ∑ x ∈ Finset.Icc 1 k, generalLinkCondProb F s γ v y x =
      generalLinkCumProb F s γ (v * y) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotMem, ih, generalLinkCondProb_def, Nat.add_sub_cancel,
      sub_add_cancel]

/-- For $s \ge 1$, the general-link conditional probabilities sum to $1$ over
$x \in \{1, \dots, s\}$. -/
theorem sum_generalLinkCondProb (F : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (γ : ℕ → ℝ) (v y : ℝ) :
    ∑ x ∈ Finset.Icc 1 s, generalLinkCondProb F s γ v y x = 1 := by
  rw [sum_Icc_generalLinkCondProb, generalLinkCumProb_self F γ (v * y) hs]

/-- A reverse bivariate model $\mathcal{M}_{Y \to X}$ with a general cumulative link function
$F : \mathbb{R} \to \mathbb{R}$, normalized strictly positive $Y$-marginal on `(Y, μ)`, strictly
ordered cutpoints $\gamma$, and nonzero edge weight $v \ne 0$. -/
structure GeneralLinkReverseModel (F : ℝ → ℝ) (s : ℕ) (Y : Set ℝ) (μ : Measure ℝ) where
  /-- The root marginal density or probability mass function $p_Y(y; \mathcal{M}_{Y \to X})$. -/
  marginalY : ℝ → ℝ
  /-- Measurability, strict positivity on `Y`, and unit normalization of `marginalY` with respect to
  `μ`. -/
  isProbDensity_marginalY : IsProbDensityOn Y μ marginalY
  /-- The cutpoint sequence $\gamma : \mathbb{N} \to \mathbb{R}$. -/
  cutpoints : ℕ → ℝ
  /-- Strict ordering $\gamma_1 < \dots < \gamma_{s-1}$ of the cutpoints with $s \ge 2$. -/
  isOrdered_cutpoints : IsOrderedCutpoints s cutpoints
  /-- The directed edge weight $v$ on $Y \to X$. -/
  weight : ℝ
  /-- Nonvanishing of the edge weight $v \ne 0$. -/
  weight_ne_zero : weight ≠ 0

namespace GeneralLinkReverseModel
variable {F : ℝ → ℝ} {s : ℕ} {Y : Set ℝ} {μ : Measure ℝ}

/-- Strict positivity of `M.marginalY` on `Y`. -/
theorem marginalY_pos (M : GeneralLinkReverseModel F s Y μ) {y : ℝ} (hy : y ∈ Y) :
    0 < M.marginalY y :=
  M.isProbDensity_marginalY.pos hy

/-- The reverse conditional $p_{X \mid Y}(x \mid y) = F(\gamma_x - vy) - F(\gamma_{x-1} - vy)$. -/
def condX (M : GeneralLinkReverseModel F s Y μ) (x : ℕ) (y : ℝ) : ℝ :=
  generalLinkCondProb F s M.cutpoints M.weight y x

/-- Definitional unfolding of `GeneralLinkReverseModel.condX`. -/
lemma condX_def (M : GeneralLinkReverseModel F s Y μ) (x : ℕ) (y : ℝ) :
    M.condX x y = generalLinkCondProb F s M.cutpoints M.weight y x := rfl

/-- Evaluation of `GeneralLinkReverseModel.condX`. -/
@[simp, grind =] theorem condX_apply (M : GeneralLinkReverseModel F s Y μ) (x : ℕ) (y : ℝ) :
    M.condX x y = generalLinkCondProb F s M.cutpoints M.weight y x := rfl

/-- The reverse conditional probabilities `M.condX x y` sum to $1$ over $x \in \{1, \dots, s\}$. -/
theorem sum_condX (M : GeneralLinkReverseModel F s Y μ) (y : ℝ) :
    ∑ x ∈ Finset.Icc 1 s, M.condX x y = 1 :=
  sum_generalLinkCondProb F (by linarith [M.isOrdered_cutpoints.two_le]) M.cutpoints M.weight y

/-- The reverse joint distribution $p_{X, Y}(x, y) = p_Y(y) p_{X \mid Y}(x \mid y)$. -/
def jointDist (M : GeneralLinkReverseModel F s Y μ) (x : ℕ) (y : ℝ) : ℝ :=
  M.marginalY y * M.condX x y

/-- Definitional unfolding of `GeneralLinkReverseModel.jointDist`. -/
lemma jointDist_def (M : GeneralLinkReverseModel F s Y μ) (x : ℕ) (y : ℝ) :
    M.jointDist x y = M.marginalY y * M.condX x y := rfl

/-- Evaluation of `GeneralLinkReverseModel.jointDist`. -/
@[simp, grind =] theorem jointDist_apply (M : GeneralLinkReverseModel F s Y μ) (x : ℕ) (y : ℝ) :
    M.jointDist x y = M.marginalY y * M.condX x y := rfl

/-- Summing `M.jointDist x y` over $x \in \{1, \dots, s\}$ recovers `M.marginalY y`. -/
theorem sum_jointDist_eq_marginalY (M : GeneralLinkReverseModel F s Y μ) (y : ℝ) :
    ∑ x ∈ Finset.Icc 1 s, M.jointDist x y = M.marginalY y := by
  simp only [jointDist_def, ← Finset.mul_sum, M.sum_condX y, mul_one]

/-- Dividing `M.jointDist x y` by `M.marginalY y` for $y \in Y$ recovers `M.condX x y`. -/
theorem jointDist_div_marginalY_eq_condX (M : GeneralLinkReverseModel F s Y μ) (x : ℕ)
    {y : ℝ} (hy : y ∈ Y) : M.jointDist x y / M.marginalY y = M.condX x y :=
  mul_div_cancel_left₀ (M.condX x y) (M.marginalY_pos hy).ne'

end GeneralLinkReverseModel

/-- The general-link reverse model class of joint distributions on $\{1, \dots, s\} \times Y$. -/
def generalLinkReverseModelSet (F : ℝ → ℝ) (s : ℕ) (Y : Set ℝ) (μ : Measure ℝ) :
    Set (ℕ → ℝ → ℝ) :=
  {Q | ∃ M : GeneralLinkReverseModel F s Y μ,
    ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y, Q x y = M.jointDist x y}

/-- Definitional unfolding of `generalLinkReverseModelSet`. -/
lemma generalLinkReverseModelSet_def (F : ℝ → ℝ) (s : ℕ) (Y : Set ℝ) (μ : Measure ℝ) :
    generalLinkReverseModelSet F s Y μ = {Q | ∃ M : GeneralLinkReverseModel F s Y μ,
      ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y, Q x y = M.jointDist x y} := rfl

/-- Membership characterization for `generalLinkReverseModelSet`. -/
@[simp, grind =] theorem mem_generalLinkReverseModelSet_iff {F : ℝ → ℝ} {s : ℕ} {Y : Set ℝ}
    {μ : Measure ℝ} {Q : ℕ → ℝ → ℝ} :
    Q ∈ generalLinkReverseModelSet F s Y μ ↔ ∃ M : GeneralLinkReverseModel F s Y μ,
      ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y, Q x y = M.jointDist x y := .rfl

/-- Specializing `generalLinkReverseModelSet` to `Real.sigmoid` coincides with `reverseModelSet`. -/
@[simp] theorem generalLinkReverseModelSet_sigmoid_eq_reverseModelSet
    (s : ℕ) (Y : Set ℝ) (μ : Measure ℝ) :
    generalLinkReverseModelSet Real.sigmoid s Y μ = reverseModelSet s Y μ := by
  ext Q
  constructor <;> rintro ⟨M, hM⟩ <;>
    exact ⟨⟨M.marginalY, M.isProbDensity_marginalY, M.cutpoints, M.isOrdered_cutpoints,
      M.weight, M.weight_ne_zero⟩, hM⟩

/-- The lower extreme adjacent log-odds-ratio
$\bar{B}_F(y) = \log((F(\gamma_2 - vy) - F(\gamma_1 - vy)) / F(\gamma_1 - vy))$. -/
noncomputable def generalLinkLowerLogOdds (F : ℝ → ℝ) (γ : ℕ → ℝ) (v y : ℝ) : ℝ :=
  Real.log ((F (γ 2 - v * y) - F (γ 1 - v * y)) / F (γ 1 - v * y))

/-- Definitional unfolding of `generalLinkLowerLogOdds`. -/
lemma generalLinkLowerLogOdds_def (F : ℝ → ℝ) (γ : ℕ → ℝ) (v y : ℝ) :
    generalLinkLowerLogOdds F γ v y =
      Real.log ((F (γ 2 - v * y) - F (γ 1 - v * y)) / F (γ 1 - v * y)) := rfl

/-- Evaluation of `generalLinkLowerLogOdds`. -/
@[simp, grind =] theorem generalLinkLowerLogOdds_apply (F : ℝ → ℝ) (γ : ℕ → ℝ) (v y : ℝ) :
    generalLinkLowerLogOdds F γ v y =
      Real.log ((F (γ 2 - v * y) - F (γ 1 - v * y)) / F (γ 1 - v * y)) := rfl

/-- The upper extreme adjacent log-odds-ratio
$\bar{U}_F(y) = \log((1 - F(\gamma_{s-1} - vy)) / (F(\gamma_{s-1} - vy) - F(\gamma_{s-2} - vy)))$.
-/
noncomputable def generalLinkUpperLogOdds (F : ℝ → ℝ) (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) : ℝ :=
  Real.log ((1 - F (γ (s - 1) - v * y)) / (F (γ (s - 1) - v * y) - F (γ (s - 2) - v * y)))

/-- Definitional unfolding of `generalLinkUpperLogOdds`. -/
lemma generalLinkUpperLogOdds_def (F : ℝ → ℝ) (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) :
    generalLinkUpperLogOdds F s γ v y = Real.log ((1 - F (γ (s - 1) - v * y)) /
      (F (γ (s - 1) - v * y) - F (γ (s - 2) - v * y))) := rfl

/-- Evaluation of `generalLinkUpperLogOdds`. -/
@[simp, grind =] theorem generalLinkUpperLogOdds_apply (F : ℝ → ℝ) (s : ℕ) (γ : ℕ → ℝ)
    (v y : ℝ) :
    generalLinkUpperLogOdds F s γ v y = Real.log ((1 - F (γ (s - 1) - v * y)) /
      (F (γ (s - 1) - v * y) - F (γ (s - 2) - v * y))) := rfl

/-- In a general-link reverse model `M` with $s \ge 3$, $R(y, 2, 1)$ equals
`generalLinkLowerLogOdds F M.cutpoints M.weight y`. -/
theorem GeneralLinkReverseModel.lowerLogOdds_eq {F : ℝ → ℝ} {s : ℕ} {Y : Set ℝ} {μ : Measure ℝ}
    (hs : 3 ≤ s) (M : GeneralLinkReverseModel F s Y μ) (y : ℝ) :
    condLogOddsRatio M.condX y 2 1 = generalLinkLowerLogOdds F M.cutpoints M.weight y := by
  rw [condLogOddsRatio_def, M.condX_def, M.condX_def,
    generalLinkCondProb_two F hs, generalLinkCondProb_one F (by omega),
    generalLinkLowerLogOdds_def]

/-- In a general-link reverse model `M` with $s \ge 3$, $R(y, s, s - 1)$ equals
`generalLinkUpperLogOdds F s M.cutpoints M.weight y`. -/
theorem GeneralLinkReverseModel.upperLogOdds_eq {F : ℝ → ℝ} {s : ℕ} {Y : Set ℝ} {μ : Measure ℝ}
    (hs : 3 ≤ s) (M : GeneralLinkReverseModel F s Y μ) (y : ℝ) :
    condLogOddsRatio M.condX y s (s - 1) = generalLinkUpperLogOdds F s M.cutpoints M.weight y := by
  rw [condLogOddsRatio_def, M.condX_def, M.condX_def,
    generalLinkCondProb_last F (by omega), generalLinkCondProb_pred_last F hs,
    generalLinkUpperLogOdds_def]

/-- For $s \ge 3$ and strictly ordered cutpoints $\gamma$, specializing `generalLinkLowerLogOdds`
to `Real.sigmoid` yields `revLowerLogOddsExt`. -/
theorem generalLinkLowerLogOdds_sigmoid_eq_revLowerLogOddsExt {s : ℕ} {γ : ℕ → ℝ}
    (hs : 3 ≤ s) (hγ : IsOrderedCutpoints s γ) (v y : ℝ) :
    generalLinkLowerLogOdds Real.sigmoid γ v y = revLowerLogOddsExt γ v y := by
  rw [← log_orderedLogitCondProb_two_div_one_eq_revLowerLogOddsExt hs hγ v y,
    ← generalLinkCondProb_sigmoid_eq_orderedLogitCondProb,
    ← generalLinkCondProb_sigmoid_eq_orderedLogitCondProb,
    generalLinkCondProb_two Real.sigmoid hs, generalLinkCondProb_one Real.sigmoid (by omega),
    generalLinkLowerLogOdds_def]

/-- For $s \ge 3$ and strictly ordered cutpoints $\gamma$, specializing `generalLinkUpperLogOdds`
to `Real.sigmoid` yields `revUpperLogOddsExt`. -/
theorem generalLinkUpperLogOdds_sigmoid_eq_revUpperLogOddsExt {s : ℕ} {γ : ℕ → ℝ}
    (hs : 3 ≤ s) (hγ : IsOrderedCutpoints s γ) (v y : ℝ) :
    generalLinkUpperLogOdds Real.sigmoid s γ v y = revUpperLogOddsExt s γ v y := by
  rw [← log_orderedLogitCondProb_last_div_pred_eq_revUpperLogOddsExt hs hγ v y,
    ← generalLinkCondProb_sigmoid_eq_orderedLogitCondProb,
    ← generalLinkCondProb_sigmoid_eq_orderedLogitCondProb,
    generalLinkCondProb_last Real.sigmoid (by omega),
    generalLinkCondProb_pred_last Real.sigmoid hs, generalLinkUpperLogOdds_def]

/-- A function $\Psi : \mathbb{R} \to \mathbb{R}$ that is either strictly concave or strictly convex
on $\mathbb{R}$ cannot attain the same value $c$ at three pairwise distinct points
$y_1, y_2, y_3 \in \mathbb{R}$. -/
theorem not_const_on_three_of_strictConcaveOn_or_strictConvexOn {Ψ : ℝ → ℝ}
    (hΨ : StrictConcaveOn ℝ Set.univ Ψ ∨ StrictConvexOn ℝ Set.univ Ψ)
    {y₁ y₂ y₃ : ℝ} (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) (c : ℝ) :
    ¬ (Ψ y₁ = c ∧ Ψ y₂ = c ∧ Ψ y₃ = c) := by
  rintro ⟨hy₁, hy₂, hy₃⟩
  obtain ⟨z₁, z₂, z₃, hz₁, hz₂, hz₃, hz12, hz23⟩ := order_three_distinct h12 h13 h23
  have hΨz : ∀ z ∈ ({y₁, y₂, y₃} : Set ℝ), Ψ z = c := by
    rintro z (rfl | rfl | rfl) <;> assumption
  have hz13 : z₁ < z₃ := hz12.trans hz23
  have hden : 0 < z₃ - z₁ := sub_pos.mpr hz13
  let a : ℝ := (z₃ - z₂) / (z₃ - z₁)
  let b : ℝ := (z₂ - z₁) / (z₃ - z₁)
  have ha : 0 < a := div_pos (sub_pos.mpr hz23) hden
  have hb : 0 < b := div_pos (sub_pos.mpr hz12) hden
  have hab : a + b = 1 := by
    dsimp only [a, b]; rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
  have hcomb : a • z₁ + b • z₃ = z₂ := by dsimp only [a, b, smul_eq_mul]; field_simp; ring
  have hval : a • Ψ z₁ + b • Ψ z₃ = c := by
    rw [hΨz z₁ hz₁, hΨz z₃ hz₃, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]
  rcases hΨ with hconc | hconv
  · have hlt := hconc.2 (Set.mem_univ z₁) (Set.mem_univ z₃) hz13.ne ha hb hab
    rw [hcomb, hΨz z₂ hz₂, hval] at hlt; exact lt_irrefl c hlt
  · have hlt := hconv.2 (Set.mem_univ z₁) (Set.mem_univ z₃) hz13.ne ha hb hab
    rw [hcomb, hΨz z₂ hz₂, hval] at hlt; exact lt_irrefl c hlt

/-- If $\bar{B}$ is strictly concave on $\mathbb{R}$, $\bar{U}$ is strictly convex on
$\mathbb{R}$, and $0 < \alpha_1 \alpha_2$, then
$\Psi(y) = \alpha_2 \bar{B}(y) - \alpha_1 \bar{U}(y)$ is either strictly concave or strictly convex
on $\mathbb{R}$. -/
theorem strictConcaveOn_or_strictConvexOn_linear_combination {B U : ℝ → ℝ}
    (hB : StrictConcaveOn ℝ Set.univ B) (hU : StrictConvexOn ℝ Set.univ U)
    {α₁ α₂ : ℝ} (hα : 0 < α₁ * α₂) :
    StrictConcaveOn ℝ Set.univ (fun y ↦ α₂ * B y - α₁ * U y) ∨
      StrictConvexOn ℝ Set.univ (fun y ↦ α₂ * B y - α₁ * U y) := by
  rcases mul_pos_iff.mp hα with ⟨hα₁, hα₂⟩ | ⟨hα₁, hα₂⟩
  · left
    refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hBi := hB.2 hx hy hxy ha hb hab
    have hUi := hU.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at hBi hUi ⊢
    linarith [mul_lt_mul_of_pos_left hBi hα₂, mul_lt_mul_of_pos_left hUi hα₁]
  · right
    refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hBi := hB.2 hx hy hxy ha hb hab
    have hUi := hU.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at hBi hUi ⊢
    linarith [mul_lt_mul_of_neg_left hBi hα₂, mul_lt_mul_of_neg_left hUi hα₁]

/-- General-link bivariate distributional identifiability: if $s \ge 3$, $E.\mathrm{support}$
contains at least three distinct points, $F : \mathbb{R} \to (0, 1)$ is a continuous and strictly
increasing cumulative link function, and for every $v \ne 0$ and strictly ordered cutpoints
$\gamma$ the lower extreme log-odds-ratio `generalLinkLowerLogOdds F γ v` is strictly concave on
$\mathbb{R}$ and the upper extreme log-odds-ratio `generalLinkUpperLogOdds F s γ v` is strictly
convex on $\mathbb{R}$, then `forwardModelSet s E` and
`generalLinkReverseModelSet F s E.support μ` are distributionally identifiable. -/
theorem isBivarIdentifiable_generalLink {s : ℕ} {E : OneParamExpFamily} {F : ℝ → ℝ}
    {μ : Measure ℝ} (hs : 3 ≤ s)
    (hY : ∃ y₁ ∈ E.support, ∃ y₂ ∈ E.support, ∃ y₃ ∈ E.support,
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃)
    (hF_cont : Continuous F) (hF_mono : StrictMono F) (hF_Ioo : ∀ z : ℝ, F z ∈ Set.Ioo 0 1)
    (hB : ∀ {v : ℝ}, v ≠ 0 → ∀ {γ : ℕ → ℝ}, IsOrderedCutpoints s γ →
      StrictConcaveOn ℝ Set.univ (generalLinkLowerLogOdds F γ v))
    (hU : ∀ {v : ℝ}, v ≠ 0 → ∀ {γ : ℕ → ℝ}, IsOrderedCutpoints s γ →
      StrictConvexOn ℝ Set.univ (generalLinkUpperLogOdds F s γ v)) :
    IsBivarIdentifiable s E.support (forwardModelSet s E)
      (generalLinkReverseModelSet F s E.support μ) := by
  have hF : IsCumulativeLink F := ⟨hF_cont, hF_mono, hF_Ioo⟩
  rintro P ⟨M, hM⟩ Q ⟨N, hN⟩ hPQ
  have hJ : ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, M.jointDist x y = N.jointDist x y :=
    fun x hx y hy ↦ (hM x hx y hy).symm.trans ((hPQ x hx y hy).trans (hN x hx y hy))
  have h1mem : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2mem : 2 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hs1mem : s - 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsmem : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hmar : ∀ y ∈ E.support, M.marginalY y = N.marginalY y := by
    intro y hy; rw [M.marginalY_def, ← N.sum_jointDist_eq_marginalY y]
    exact Finset.sum_congr rfl fun x hx ↦ hJ x hx y hy
  have hcond : ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, M.condX x y = N.condX x y := by
    intro x hx y hy
    have hNpos : 0 < N.condX x y := hF.generalLinkCondProb_pos N.isOrdered_cutpoints N.weight y hx
    have hNmar : 0 < N.marginalY y := (mul_pos_iff_of_pos_right hNpos).mp (by
      rw [← N.jointDist_def, ← hJ x hx y hy]; exact M.jointDist_pos hx hy)
    rw [M.condX_def, hJ x hx y hy, hmar y hy, N.jointDist_def,
      mul_div_cancel_left₀ (N.condX x y) hNmar.ne']
  have hB_aff : ∀ y ∈ E.support, generalLinkLowerLogOdds F N.cutpoints N.weight y =
      forwardLogOddsSlope E M.weight 2 1 * E.suffStat y +
        forwardLogOddsIntercept s E M 2 1 := by
    intro y hy
    rw [← N.lowerLogOdds_eq hs y, condLogOddsRatio_def,
      ← hcond 2 h2mem y hy, ← hcond 1 h1mem y hy, ← condLogOddsRatio_def,
      forward_condLogOddsRatio_eq_affine M h2mem h1mem hy]
  have hU_aff : ∀ y ∈ E.support, generalLinkUpperLogOdds F s N.cutpoints N.weight y =
      forwardLogOddsSlope E M.weight s (s - 1) * E.suffStat y +
        forwardLogOddsIntercept s E M s (s - 1) := by
    intro y hy
    rw [← N.upperLogOdds_eq hs y, condLogOddsRatio_def,
      ← hcond s hsmem y hy, ← hcond (s - 1) hs1mem y hy, ← condLogOddsRatio_def,
      forward_condLogOddsRatio_eq_affine M hsmem hs1mem hy]
  let α21 : ℝ := forwardLogOddsSlope E M.weight 2 1
  let αs : ℝ := forwardLogOddsSlope E M.weight s (s - 1)
  let β21 : ℝ := forwardLogOddsIntercept s E M 2 1
  let βs : ℝ := forwardLogOddsIntercept s E M s (s - 1)
  let Ψ : ℝ → ℝ := fun y ↦
    αs * generalLinkLowerLogOdds F N.cutpoints N.weight y -
      α21 * generalLinkUpperLogOdds F s N.cutpoints N.weight y
  have hΨ_const : ∀ y ∈ E.support, Ψ y = αs * β21 - α21 * βs := by
    intro y hy; dsimp only [Ψ, α21, αs, β21, βs]; rw [hB_aff y hy, hU_aff y hy]; ring
  have hΨ_curv : StrictConcaveOn ℝ Set.univ Ψ ∨ StrictConvexOn ℝ Set.univ Ψ :=
    strictConcaveOn_or_strictConvexOn_linear_combination
      (hB N.weight_ne_zero N.isOrdered_cutpoints)
      (hU N.weight_ne_zero N.isOrdered_cutpoints)
      (forwardLogOddsSlope_two_one_mul_last_pos E hs M.weight_ne_zero)
  rcases hY with ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12, h13, h23⟩
  exact not_const_on_three_of_strictConcaveOn_or_strictConvexOn hΨ_curv h12 h13 h23
    (αs * β21 - α21 * βs) ⟨hΨ_const y₁ hy₁, hΨ_const y₂ hy₂, hΨ_const y₃ hy₃⟩

end GeneralCumulativeLink

/-! ### 2. Bivariate Identifiability for Ordered-Logit and Exponential-Family Models -/

section OrderedLogitExpFamilyIdentifiability

/-- The $t = e^{vy}$ reparametrized elimination function
$\Psi(t) = \alpha_{s, s-1}(\log t - \log(e^{\gamma_2} + t)) - \alpha_{2, 1} \log(e^{\gamma_{s-2}} +
t) + k$ on $(0, \infty)$. -/
noncomputable def psiReparam (α21 αs : ℝ) (s : ℕ) (γ : ℕ → ℝ) (k t : ℝ) : ℝ :=
  αs * (Real.log t - Real.log (Real.exp (γ 2) + t)) -
    α21 * Real.log (Real.exp (γ (s - 2)) + t) + k

/-- Definitional unfolding of `psiReparam`. -/
lemma psiReparam_def (α21 αs : ℝ) (s : ℕ) (γ : ℕ → ℝ) (k t : ℝ) :
    psiReparam α21 αs s γ k t = αs * (Real.log t - Real.log (Real.exp (γ 2) + t)) -
      α21 * Real.log (Real.exp (γ (s - 2)) + t) + k := rfl

/-- Exact algebraic transport of the linear elimination combination
$\alpha_{s, s-1} \bar{B}(y) - \alpha_{2, 1} \bar{U}(y)$ under the bijection $t = e^{vy} \in
(0, \infty)$ into `psiReparam`. -/
theorem psiReparam_exp_eq (α21 αs : ℝ) (s : ℕ) (γ : ℕ → ℝ) (v y : ℝ) :
    αs * revLowerLogOddsExt γ v y - α21 * revUpperLogOddsExt s γ v y =
      psiReparam α21 αs s γ
        (αs * revLowerConst γ - α21 * (revUpperConst s γ - γ (s - 2)))
        (Real.exp (v * y)) := by
  have ht : 0 < Real.exp (v * y) := Real.exp_pos (v * y)
  have h1 : 1 + Real.exp (γ 2 - v * y) =
      (Real.exp (γ 2) + Real.exp (v * y)) / Real.exp (v * y) := by
    rw [Real.exp_sub]; field_simp; ring
  have h2 : 1 + Real.exp (v * y - γ (s - 2)) =
      (Real.exp (γ (s - 2)) + Real.exp (v * y)) / Real.exp (γ (s - 2)) := by
    rw [Real.exp_sub]; field_simp
  have hlog1 : Real.log (1 + Real.exp (γ 2 - v * y)) =
      Real.log (Real.exp (γ 2) + Real.exp (v * y)) - Real.log (Real.exp (v * y)) := by
    rw [h1, Real.log_div (by positivity) ht.ne']
  have hlog2 : Real.log (1 + Real.exp (v * y - γ (s - 2))) =
      Real.log (Real.exp (γ (s - 2)) + Real.exp (v * y)) - γ (s - 2) := by
    rw [h2, Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  rw [revLowerLogOddsExt_def, revUpperLogOddsExt_def, hlog1, hlog2, psiReparam_def]
  ring

/-- The critical-point quadratic polynomial
$Q(t) = \alpha_{2, 1} t^2 + (\alpha_{2, 1} - \alpha_{s, s-1}) e^{\gamma_2} t -
\alpha_{s, s-1} e^{\gamma_2 + \gamma_{s-2}}$. -/
noncomputable def psiQuadratic (α21 αs : ℝ) (s : ℕ) (γ : ℕ → ℝ) (t : ℝ) : ℝ :=
  α21 * t ^ 2 + (α21 - αs) * Real.exp (γ 2) * t - αs * Real.exp (γ 2 + γ (s - 2))

/-- Definitional unfolding of `psiQuadratic`. -/
lemma psiQuadratic_def (α21 αs : ℝ) (s : ℕ) (γ : ℕ → ℝ) (t : ℝ) :
    psiQuadratic α21 αs s γ t =
      α21 * t ^ 2 + (α21 - αs) * Real.exp (γ 2) * t - αs * Real.exp (γ 2 + γ (s - 2)) := rfl

/-- For $t > 0$, the derivative of `psiReparam α21 αs s γ k` at $t$ is
$\alpha_{s, s-1}(1 / t - 1 / (e^{\gamma_2} + t)) - \alpha_{2, 1} / (e^{\gamma_{s-2}} + t)$. -/
theorem hasDerivAt_psiReparam (α21 αs : ℝ) (s : ℕ) (γ : ℕ → ℝ) (k : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (psiReparam α21 αs s γ k)
      (αs * (1 / t - 1 / (Real.exp (γ 2) + t)) - α21 / (Real.exp (γ (s - 2)) + t)) t := by
  have ht_ne : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt Real.log (1 / t) t := by rw [one_div]; exact Real.hasDerivAt_log ht_ne
  have h2_pos : 0 < Real.exp (γ 2) + t := by positivity
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.exp (γ 2) + u))
      (1 / (Real.exp (γ 2) + t)) t := by
    simpa using ((hasDerivAt_id t).const_add (Real.exp (γ 2))).log h2_pos.ne'
  have h3_pos : 0 < Real.exp (γ (s - 2)) + t := by positivity
  have h3 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.exp (γ (s - 2)) + u))
      (1 / (Real.exp (γ (s - 2)) + t)) t := by
    simpa using ((hasDerivAt_id t).const_add (Real.exp (γ (s - 2)))).log h3_pos.ne'
  have hcomb : HasDerivAt (psiReparam α21 αs s γ k)
      (αs * (1 / t - 1 / (Real.exp (γ 2) + t)) - α21 * (1 / (Real.exp (γ (s - 2)) + t))) t :=
    (((h1.sub h2).const_mul αs).sub (h3.const_mul α21)).add_const k
  convert hcomb using 1; ring

/-- For $t > 0$, $t$ is a critical point of `psiReparam α21 αs s γ k` if and only if $t$ is a root
of `psiQuadratic α21 αs s γ`. -/
theorem deriv_psiReparam_eq_zero_iff_psiQuadratic_eq_zero (α21 αs : ℝ) (s : ℕ) (γ : ℕ → ℝ)
    (k : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (psiReparam α21 αs s γ k) t = 0 ↔ psiQuadratic α21 αs s γ t = 0 := by
  rw [(hasDerivAt_psiReparam α21 αs s γ k ht).deriv]
  have ht_ne : t ≠ 0 := ht.ne'
  have h2_pos : 0 < Real.exp (γ 2) + t := by positivity
  have h3_pos : 0 < Real.exp (γ (s - 2)) + t := by positivity
  have hquot :
      αs * (1 / t - 1 / (Real.exp (γ 2) + t)) - α21 / (Real.exp (γ (s - 2)) + t) =
        -(psiQuadratic α21 αs s γ t) /
          (t * (Real.exp (γ 2) + t) * (Real.exp (γ (s - 2)) + t)) := by
    rw [psiQuadratic_def, Real.exp_add]; field_simp; ring
  rw [hquot, div_eq_zero_iff, neg_eq_zero]
  have hden : t * (Real.exp (γ 2) + t) * (Real.exp (γ (s - 2)) + t) ≠ 0 := by positivity
  exact or_iff_left hden

/-- When $0 < \alpha_{2, 1} \alpha_{s, s-1}$, the Vieta product of the two roots of
`psiQuadratic α21 αs s γ` is
$-(\alpha_{s, s-1} / \alpha_{2, 1}) e^{\gamma_2 + \gamma_{s-2}} < 0$. -/
theorem psiQuadratic_root_mul_neg {α21 αs : ℝ} (s : ℕ) (γ : ℕ → ℝ) (hα : 0 < α21 * αs) :
    -(αs / α21) * Real.exp (γ 2 + γ (s - 2)) < 0 := by
  have hdiv : 0 < αs / α21 := div_pos_of_mul_pos hα
  linarith [mul_pos hdiv (Real.exp_pos (γ 2 + γ (s - 2)))]

/-- When $0 < \alpha_{2, 1} \alpha_{s, s-1}$, the critical-point quadratic
`psiQuadratic α21 αs s γ` has a unique strictly positive root $t_+ > 0$. -/
theorem existsUnique_pos_root_psiQuadratic {α21 αs : ℝ} (s : ℕ) (γ : ℕ → ℝ)
    (hα : 0 < α21 * αs) :
    ∃! t : ℝ, 0 < t ∧ psiQuadratic α21 αs s γ t = 0 := by
  have hα21 : α21 ≠ 0 := left_ne_zero_of_mul hα.ne'
  have hr : 0 < αs / α21 := div_pos_of_mul_pos hα
  let r : ℝ := αs / α21
  let a : ℝ := Real.exp (γ 2)
  let b : ℝ := Real.exp (γ (s - 2))
  let c : ℝ := (1 - r) * a
  let d : ℝ := r * a * b
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hd : 0 < d := by positivity
  have hdisc_pos : c ^ 2 < c ^ 2 + 4 * d := by linarith
  have hdisc_nonneg : 0 ≤ c ^ 2 + 4 * d := by positivity
  let t₀ : ℝ := (-c + Real.sqrt (c ^ 2 + 4 * d)) / 2
  have hsqrt_gt : |c| < Real.sqrt (c ^ 2 + 4 * d) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg c) hdisc_pos
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; linarith [le_abs_self c]
  have hquad_iff : ∀ t : ℝ, psiQuadratic α21 αs s γ t = 0 ↔ t ^ 2 + c * t - d = 0 := by
    intro t
    have hfac : psiQuadratic α21 αs s γ t = α21 * (t ^ 2 + c * t - d) := by
      dsimp only [c, d, r, a, b]; rw [psiQuadratic_def, Real.exp_add]; field_simp
    rw [hfac, mul_eq_zero, or_iff_right hα21]
  have ht₀_root : psiQuadratic α21 αs s γ t₀ = 0 := by
    rw [hquad_iff]; dsimp only [t₀]
    have hsq : Real.sqrt (c ^ 2 + 4 * d) ^ 2 = c ^ 2 + 4 * d := Real.sq_sqrt hdisc_nonneg
    calc
      ((-c + Real.sqrt (c ^ 2 + 4 * d)) / 2) ^ 2 +
          c * ((-c + Real.sqrt (c ^ 2 + 4 * d)) / 2) - d
        = (Real.sqrt (c ^ 2 + 4 * d) ^ 2 - (c ^ 2 + 4 * d)) / 4 := by ring
      _ = 0 := by rw [hsq, sub_self, zero_div]
  refine ⟨t₀, ⟨ht₀_pos, ht₀_root⟩, ?_⟩
  rintro t ⟨ht_pos, ht_root⟩
  rw [hquad_iff] at ht_root ht₀_root
  have hdiff : (t - t₀) * (t + t₀ + c) = 0 := by
    calc
      (t - t₀) * (t + t₀ + c) = (t ^ 2 + c * t - d) - (t₀ ^ 2 + c * t₀ - d) := by ring
      _ = 0 := by rw [ht_root, ht₀_root, sub_self]
  rcases mul_eq_zero.mp hdiff with hsub | hsum
  · exact sub_eq_zero.mp hsub
  · have htd : t * t₀ + d = 0 := by
      calc
        t * t₀ + d = (t + t₀ + c) * t - (t ^ 2 + c * t - d) := by ring
        _ = 0 := by rw [hsum, ht_root]; ring
    linarith [mul_pos ht_pos ht₀_pos]

/-- By Rolle's theorem and the uniqueness of the positive root of `psiQuadratic`, when
$0 < \alpha_{2, 1} \alpha_{s, s-1}$, `psiReparam α21 αs s γ k` cannot attain the same value $c$ at
three pairwise distinct strictly positive points $\tau_1, \tau_2, \tau_3 > 0$. -/
theorem not_const_on_three_pos_psiReparam {α21 αs : ℝ} (s : ℕ) (γ : ℕ → ℝ) (k : ℝ)
    (hα : 0 < α21 * αs) {τ₁ τ₂ τ₃ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃)
    (h12 : τ₁ ≠ τ₂) (h13 : τ₁ ≠ τ₃) (h23 : τ₂ ≠ τ₃) (c : ℝ) :
    ¬ (psiReparam α21 αs s γ k τ₁ = c ∧
        psiReparam α21 αs s γ k τ₂ = c ∧
        psiReparam α21 αs s γ k τ₃ = c) := by
  rintro ⟨hc₁, hc₂, hc₃⟩
  obtain ⟨z₁, z₂, z₃, hz₁, hz₂, hz₃, hz12, hz23⟩ := order_three_distinct h12 h13 h23
  have hz_pos : ∀ z ∈ ({τ₁, τ₂, τ₃} : Set ℝ), 0 < z := by
    rintro z (rfl | rfl | rfl) <;> assumption
  have hz_eq : ∀ z ∈ ({τ₁, τ₂, τ₃} : Set ℝ), psiReparam α21 αs s γ k z = c := by
    rintro z (rfl | rfl | rfl) <;> assumption
  have hz₁_pos : 0 < z₁ := hz_pos z₁ hz₁
  have hcont₁ : ContinuousOn (psiReparam α21 αs s γ k) (Set.Icc z₁ z₂) := fun t ht ↦
    (hasDerivAt_psiReparam α21 αs s γ k (hz₁_pos.trans_le ht.1)).continuousAt.continuousWithinAt
  have hcont₂ : ContinuousOn (psiReparam α21 αs s γ k) (Set.Icc z₂ z₃) := fun t ht ↦
    (hasDerivAt_psiReparam α21 αs s γ k
      ((hz₁_pos.trans hz12).trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_deriv⟩ :=
    exists_deriv_eq_zero hz12 hcont₁ ((hz_eq z₁ hz₁).trans (hz_eq z₂ hz₂).symm)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_deriv⟩ :=
    exists_deriv_eq_zero hz23 hcont₂ ((hz_eq z₂ hz₂).trans (hz_eq z₃ hz₃).symm)
  have hξ₁_pos : 0 < ξ₁ := hz₁_pos.trans hξ₁_mem.1
  have hξ₂_pos : 0 < ξ₂ := (hz₁_pos.trans hz12).trans hξ₂_mem.1
  have hξ₁_root : psiQuadratic α21 αs s γ ξ₁ = 0 :=
    (deriv_psiReparam_eq_zero_iff_psiQuadratic_eq_zero α21 αs s γ k hξ₁_pos).mp hξ₁_deriv
  have hξ₂_root : psiQuadratic α21 αs s γ ξ₂ = 0 :=
    (deriv_psiReparam_eq_zero_iff_psiQuadratic_eq_zero α21 αs s γ k hξ₂_pos).mp hξ₂_deriv
  obtain ⟨t₀, _, ht₀_uniq⟩ := existsUnique_pos_root_psiQuadratic s γ hα
  have hξ_eq : ξ₁ = ξ₂ :=
    (ht₀_uniq ξ₁ ⟨hξ₁_pos, hξ₁_root⟩).trans (ht₀_uniq ξ₂ ⟨hξ₂_pos, hξ₂_root⟩).symm
  linarith [hξ₁_mem.2, hξ₂_mem.1]

/-- Bivariate distributional identifiability for the ordered-logit and one-parameter
exponential-family models ($s \ge 3$ and at least three distinct points in $E.\mathrm{support}$),
proved via the $t = e^{vy}$ critical-point quadratic reduction (`psiReparam`, `psiQuadratic`, and
`not_const_on_three_pos_psiReparam`). -/
theorem isBivarIdentifiable_orderedLogit_expFamily_by_psiQuadratic
    {s : ℕ} {E : OneParamExpFamily} {μ : Measure ℝ}
    (hs : 3 ≤ s)
    (hY : ∃ y₁ ∈ E.support, ∃ y₂ ∈ E.support, ∃ y₃ ∈ E.support,
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃) :
    IsBivarIdentifiable s E.support (forwardModelSet s E) (reverseModelSet s E.support μ) := by
  rintro P ⟨M, hM⟩ Q ⟨N, hN⟩ hPQ
  have hJ : ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, M.jointDist x y = N.jointDist x y :=
    fun x hx y hy ↦ (hM x hx y hy).symm.trans ((hPQ x hx y hy).trans (hN x hx y hy))
  have h1mem : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2mem : 2 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hs1mem : s - 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsmem : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  let α21 : ℝ := forwardLogOddsSlope E M.weight 2 1
  let αs : ℝ := forwardLogOddsSlope E M.weight s (s - 1)
  let β21 : ℝ := forwardLogOddsIntercept s E M 2 1
  let βs : ℝ := forwardLogOddsIntercept s E M s (s - 1)
  let k : ℝ :=
    αs * revLowerConst N.cutpoints - α21 * (revUpperConst s N.cutpoints - N.cutpoints (s - 2))
  have hconst :
      ∀ y ∈ E.support,
        psiReparam α21 αs s N.cutpoints k (Real.exp (N.weight * y)) =
          αs * β21 - α21 * βs := by
    intro y hy
    have hB : revLowerLogOddsExt N.cutpoints N.weight y = α21 * E.suffStat y + β21 := by
      rw [← reverse_lowerLogOdds_eq hs N y, ← condLogOddsRatio_eq_of_jointDist_eq M N hJ h2mem
        h1mem hy, forward_condLogOddsRatio_eq_affine M h2mem h1mem hy]
    have hU : revUpperLogOddsExt s N.cutpoints N.weight y = αs * E.suffStat y + βs := by
      rw [← reverse_upperLogOdds_eq hs N y, ← condLogOddsRatio_eq_of_jointDist_eq M N hJ hsmem
        hs1mem hy, forward_condLogOddsRatio_eq_affine M hsmem hs1mem hy]
    rw [← psiReparam_exp_eq α21 αs s N.cutpoints N.weight y, hB, hU]
    ring
  rcases hY with ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12, h13, h23⟩
  have hexp_inj : Injective (fun y : ℝ ↦ Real.exp (N.weight * y)) :=
    Real.exp_injective.comp (mul_right_injective₀ N.weight_ne_zero)
  exact not_const_on_three_pos_psiReparam s N.cutpoints k
    (forwardLogOddsSlope_two_one_mul_last_pos E hs M.weight_ne_zero)
    (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (hexp_inj.ne h12) (hexp_inj.ne h13) (hexp_inj.ne h23)
    (αs * β21 - α21 * βs) ⟨hconst y₁ hy₁, hconst y₂ hy₂, hconst y₃ hy₃⟩

/-- Opposing-curvature proof of bivariate distributional identifiability for the ordered-logit and
one-parameter exponential-family models ($s \ge 3$ and at least three distinct points in
$E.\mathrm{support}$), specializing general cumulative-link identifiability
(`isBivarIdentifiable_generalLink`) to `Real.sigmoid` via `strictConcaveOn_revLowerLogOddsExt` and
`strictConvexOn_revUpperLogOddsExt`. -/
theorem isBivarIdentifiable_orderedLogit_expFamily_by_curvature
    {s : ℕ} {E : OneParamExpFamily} {μ : Measure ℝ}
    (hs : 3 ≤ s)
    (hY : ∃ y₁ ∈ E.support, ∃ y₂ ∈ E.support, ∃ y₃ ∈ E.support,
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃) :
    IsBivarIdentifiable s E.support (forwardModelSet s E) (reverseModelSet s E.support μ) := by
  rw [← generalLinkReverseModelSet_sigmoid_eq_reverseModelSet]
  refine isBivarIdentifiable_generalLink hs hY
    isCumulativeLink_sigmoid.continuous
    isCumulativeLink_sigmoid.strictMono
    isCumulativeLink_sigmoid.mem_Ioo
    (fun {v} hv {γ} hγ ↦ ?_)
    (fun {v} hv {γ} hγ ↦ ?_)
  · have heq : generalLinkLowerLogOdds Real.sigmoid γ v = revLowerLogOddsExt γ v := by
      ext y; exact generalLinkLowerLogOdds_sigmoid_eq_revLowerLogOddsExt hs hγ v y
    rw [heq]; exact strictConcaveOn_revLowerLogOddsExt γ hv
  · have heq : generalLinkUpperLogOdds Real.sigmoid s γ v = revUpperLogOddsExt s γ v := by
      ext y; exact generalLinkUpperLogOdds_sigmoid_eq_revUpperLogOddsExt hs hγ v y
    rw [heq]; exact strictConvexOn_revUpperLogOddsExt s γ hv

/-- Second proof of bivariate distributional identifiability for the ordered-logit and
one-parameter exponential-family models, proceeding by showing that the forward posterior
conditional $p_{X \mid Y}$ is a one-parameter exponential family in $X$ indexed by
$y \in E.\mathrm{support}$ (`isOneParamExpFamilyOn_forwardCondX`), whereas the reverse
ordered-logit conditional is not (`not_isOneParamExpFamilyOn_orderedLogitCondProb`). -/
theorem isBivarIdentifiable_orderedLogit_expFamily_by_not_expFamily
    {s : ℕ} {E : OneParamExpFamily} {μ : Measure ℝ}
    (hs : 3 ≤ s)
    (hY : ∃ y₁ ∈ E.support, ∃ y₂ ∈ E.support, ∃ y₃ ∈ E.support,
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃) :
    IsBivarIdentifiable s E.support (forwardModelSet s E) (reverseModelSet s E.support μ) := by
  rintro P ⟨M, hM⟩ Q ⟨N, hN⟩ hPQ
  have hJ : ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, M.jointDist x y = N.jointDist x y :=
    fun x hx y hy ↦ (hM x hx y hy).symm.trans ((hPQ x hx y hy).trans (hN x hx y hy))
  have hcond : ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, M.condX x y = N.condX x y :=
    fun x hx y hy ↦ condX_eq_of_jointDist_eq M N hJ hx hy
  have hef : IsOneParamExpFamilyOn s E.support N.condX :=
    (isOneParamExpFamilyOn_forwardCondX M).congr hcond
  exact not_isOneParamExpFamilyOn_orderedLogitCondProb hs N.isOrdered_cutpoints
    N.weight_ne_zero hY hef

/-- Main bivariate identifiability theorem for an edge between an $s$-category ordered-logit
ordinal node ($s \ge 3$) and a regular one-parameter exponential-family node whose support contains
at least three distinct points: the forward model class $\mathcal{M}_{X \to Y}$ and the reverse
model class $\mathcal{M}_{Y \to X}$ are distributionally identifiable. -/
theorem isBivarIdentifiable_orderedLogit_expFamily {s : ℕ} {E : OneParamExpFamily}
    {μ : Measure ℝ} (hs : 3 ≤ s)
    (hY : ∃ y₁ ∈ E.support, ∃ y₂ ∈ E.support, ∃ y₃ ∈ E.support,
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃) :
    IsBivarIdentifiable s E.support (forwardModelSet s E) (reverseModelSet s E.support μ) :=
  isBivarIdentifiable_orderedLogit_expFamily_by_curvature hs hY

/-- Variant of `isBivarIdentifiable_orderedLogit_expFamily` assuming `3 ≤ E.support.encard`. -/
theorem isBivarIdentifiable_orderedLogit_expFamily_of_three_le_encard
    {s : ℕ} {E : OneParamExpFamily} {μ : Measure ℝ}
    (hs : 3 ≤ s) (hY : 3 ≤ E.support.encard) :
    IsBivarIdentifiable s E.support (forwardModelSet s E) (reverseModelSet s E.support μ) := by
  obtain ⟨t, htY, ht3⟩ := Set.exists_subset_encard_eq hY
  obtain ⟨y₁, y₂, y₃, h12, h13, h23, rfl⟩ := Set.encard_eq_three.mp ht3
  exact isBivarIdentifiable_orderedLogit_expFamily hs
    ⟨y₁, htY (by simp), y₂, htY (by simp), y₃, htY (by simp), h12, h13, h23⟩

/-- Variant of `isBivarIdentifiable_orderedLogit_expFamily` assuming `3 ≤ E.support.ncard`. -/
theorem isBivarIdentifiable_orderedLogit_expFamily_of_three_le_ncard
    {s : ℕ} {E : OneParamExpFamily} {μ : Measure ℝ}
    (hs : 3 ≤ s) (hY : 3 ≤ E.support.ncard) :
    IsBivarIdentifiable s E.support (forwardModelSet s E) (reverseModelSet s E.support μ) := by
  have hfin : E.support.Finite := Set.finite_of_ncard_pos (by omega)
  have hencard : (3 : ℕ∞) ≤ E.support.encard := by
    rw [← hfin.cast_ncard_eq]; exact Nat.cast_le.mpr hY
  exact isBivarIdentifiable_orderedLogit_expFamily_of_three_le_encard hs hencard

end OrderedLogitExpFamilyIdentifiability

end Papers.arxiv_2609_17942
