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

public import Papers.arxiv_2609_17942.BivariateIdentifiability

/-!
# Two-Point Support Non-Identifiability Converse and Parameter Reconstruction

This module formalizes affineness on supports, automatic affineness on two-point supports, the
two-point support non-identifiability converse (Theorem 2), and the explicit continuum and
two-parameter model reconstruction procedures (Remark 1 & Appendix A.6) of `arXiv:2609.17942v1`
under standard Lean axioms:

1. **Affineness on support and automatic affineness on two-point supports**:
   `IsAffineOn`, `IsNonAffineOn`, `isNonAffineOn_iff_pairwise_distinct`,
   `affine_coeffs_on_pair_of_ne`, `isAffineOn_pair_of_ne`,
   `OneParamExpFamily.isAffineOn_of_support_eq_pair`, `not_isAffineOn_of_isNonAffineOn`,
   `isNonAffineOn_iff_not_isAffineOn`, and `OneParamExpFamily.isNonAffineOn_iff_not_isAffineOn`.
2. **Two-point support converse and continuum / two-parameter reconstruction**:
   `cutpointLogRatio`, `cutpointFromLogRatio`, the monotone bijection between strictly ordered
   cutpoints $\gamma_1 < \dots < \gamma_{s-1}$ and strictly monotone log-ratios
   $D_0, D_1, \dots, D_s$ (`isOrderedCutpoints_and_rightInv_of_pos`,
   `isOrderedCutpoints_and_rightInv_of_neg`, `cutpointLogRatio_strictMono_and_leftInv`), the
   reverse log-odds difference identity `reverse_condLogOddsRatio_sub_eq_cutpointLogRatio`,
   interleaved arithmetic chain log-ratios `arithChainLogRatio` (`evenChainLogRatio`,
   `oddChainLogRatio`), forward marginal and model reconstruction (`reconstructedForwardMarginalX`,
   `reconstructedForwardModel`, `reconstructedReverseModel`), the two-step constant difference
   characterization `exists_matching_forwardBivarModel_iff_two_step_const`, the one-parameter
   continuum slice `exists_continuum_coincident_models_of_two_point_support`, the full open
   two-parameter family `exists_two_param_family_coincident_models_of_two_point_support`, and the
   non-identifiability theorems `not_isBivarIdentifiable_of_two_point_support` and
   `not_isBivarIdentifiable_of_support_eq_pair`.

## Main declarations

- `Papers.arxiv_2609_17942.IsAffineOn`,
  `Papers.arxiv_2609_17942.IsNonAffineOn`,
  `Papers.arxiv_2609_17942.isAffineOn_pair_of_ne`,
  `Papers.arxiv_2609_17942.OneParamExpFamily.isAffineOn_of_support_eq_pair`,
  `Papers.arxiv_2609_17942.isNonAffineOn_iff_not_isAffineOn`,
  `Papers.arxiv_2609_17942.OneParamExpFamily.isNonAffineOn_iff_not_isAffineOn`
- `Papers.arxiv_2609_17942.cutpointLogRatio`,
  `Papers.arxiv_2609_17942.cutpointFromLogRatio`,
  `Papers.arxiv_2609_17942.reverse_condLogOddsRatio_sub_eq_cutpointLogRatio`,
  `Papers.arxiv_2609_17942.arithChainLogRatio`,
  `Papers.arxiv_2609_17942.evenChainLogRatio`,
  `Papers.arxiv_2609_17942.oddChainLogRatio`,
  `Papers.arxiv_2609_17942.reconstructedForwardMarginalX`,
  `Papers.arxiv_2609_17942.reconstructedForwardModel`,
  `Papers.arxiv_2609_17942.reconstructedReverseModel`,
  `Papers.arxiv_2609_17942.exists_matching_forwardBivarModel_iff_two_step_const`,
  `Papers.arxiv_2609_17942.exists_continuum_coincident_models_of_two_point_support`,
  `Papers.arxiv_2609_17942.exists_two_param_family_coincident_models_of_two_point_support`,
  `Papers.arxiv_2609_17942.not_isBivarIdentifiable_of_two_point_support`,
  `Papers.arxiv_2609_17942.not_isBivarIdentifiable_of_support_eq_pair`

## Source correspondence

- `bare_jrnl_0.tex` (`arXiv:2609.17942v1`):
  - Section 3.2, discussion following Theorem 2 (lines 495–496), and
    Theorem 3 & Appendix A.7: `IsAffineOn`, `IsNonAffineOn`, `affine_coeffs_on_pair_of_ne`,
    `isAffineOn_pair_of_ne`, `OneParamExpFamily.isAffineOn_of_support_eq_pair`,
    `isNonAffineOn_iff_not_isAffineOn`.
  - Section 3.2, Theorem 2, Remark 1, and Appendix A.6
    (`\label{app:proof_converse_two_points}`,
    `\label{eq:p_eq_dj_def_t3}`–`\label{eq:p_eq_v_int_t3}`):
    `cutpointLogRatio`, `cutpointFromLogRatio`, `reverse_condLogOddsRatio_sub_eq_cutpointLogRatio`,
    `arithChainLogRatio`, `evenChainLogRatio`, `oddChainLogRatio`, `reconstructedForwardMarginalX`,
    `reconstructedForwardModel`, `reconstructedReverseModel`,
    `exists_matching_forwardBivarModel_iff_two_step_const`,
    `exists_continuum_coincident_models_of_two_point_support`,
    `exists_two_param_family_coincident_models_of_two_point_support`,
    `not_isBivarIdentifiable_of_two_point_support`, `not_isBivarIdentifiable_of_support_eq_pair`.

## Formalization Notes

None.
-/

@[expose] public section

open Function MeasureTheory

namespace Papers.arxiv_2609_17942

/-! ### 1. Affineness on Support and Automatic Affineness on Two-Point Supports -/

section AffinenessOnSupport

/-- Predicate asserting that a function $T : \mathbb{R} \to \mathbb{R}$ is non-degenerately affine
on a subset $Y \subseteq \mathbb{R}$: there exist constants $c_1, c_0 \in \mathbb{R}$ with
$c_1 \ne 0$ such that $T(y) = c_1 y + c_0$ for all $y \in Y$. -/
def IsAffineOn (Y : Set ℝ) (T : ℝ → ℝ) : Prop :=
  ∃ c₁ c₀ : ℝ, c₁ ≠ 0 ∧ ∀ y ∈ Y, T y = c₁ * y + c₀

/-- Definitional unfolding of `IsAffineOn`. -/
lemma isAffineOn_def (Y : Set ℝ) (T : ℝ → ℝ) :
    IsAffineOn Y T = (∃ c₁ c₀ : ℝ, c₁ ≠ 0 ∧ ∀ y ∈ Y, T y = c₁ * y + c₀) := rfl

/-- Characterization of `IsAffineOn`. -/
@[simp, grind =] theorem isAffineOn_iff {Y : Set ℝ} {T : ℝ → ℝ} :
    IsAffineOn Y T ↔ ∃ c₁ c₀ : ℝ, c₁ ≠ 0 ∧ ∀ y ∈ Y, T y = c₁ * y + c₀ := .rfl

/-- Predicate asserting that a function $T : \mathbb{R} \to \mathbb{R}$ is non-affine on a support
$Y \subseteq \mathbb{R}$, witnessed by three points $y_1, y_2, y_3 \in Y$ with $y_2 \ne y_1$ and
$y_3 \ne y_1$ whose difference quotients disagree:
$(T(y_2) - T(y_1)) / (y_2 - y_1) \ne (T(y_3) - T(y_1)) / (y_3 - y_1)$. -/
def IsNonAffineOn (Y : Set ℝ) (T : ℝ → ℝ) : Prop :=
  ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ∃ y₃ ∈ Y,
    y₂ ≠ y₁ ∧ y₃ ≠ y₁ ∧ (T y₂ - T y₁) / (y₂ - y₁) ≠ (T y₃ - T y₁) / (y₃ - y₁)

/-- Definitional unfolding of `IsNonAffineOn`. -/
lemma isNonAffineOn_def (Y : Set ℝ) (T : ℝ → ℝ) :
    IsNonAffineOn Y T = (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ∃ y₃ ∈ Y,
      y₂ ≠ y₁ ∧ y₃ ≠ y₁ ∧ (T y₂ - T y₁) / (y₂ - y₁) ≠ (T y₃ - T y₁) / (y₃ - y₁)) := rfl

/-- Characterization of `IsNonAffineOn`. -/
@[simp, grind =] theorem isNonAffineOn_iff {Y : Set ℝ} {T : ℝ → ℝ} :
    IsNonAffineOn Y T ↔ ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ∃ y₃ ∈ Y,
      y₂ ≠ y₁ ∧ y₃ ≠ y₁ ∧ (T y₂ - T y₁) / (y₂ - y₁) ≠ (T y₃ - T y₁) / (y₃ - y₁) := .rfl

/-- Equivalence of `IsNonAffineOn Y T` with the pairwise-distinct three-point formulation. -/
theorem isNonAffineOn_iff_pairwise_distinct {Y : Set ℝ} {T : ℝ → ℝ} :
    IsNonAffineOn Y T ↔ ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ∃ y₃ ∈ Y,
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧ (T y₂ - T y₁) / (y₂ - y₁) ≠ (T y₃ - T y₁) / (y₃ - y₁) := by
  constructor
  · rintro ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h21, h31, hquot⟩
    exact ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h21.symm, h31.symm, fun h ↦ hquot (h ▸ rfl), hquot⟩
  · rintro ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12, h13, _, hquot⟩
    exact ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12.symm, h13.symm, hquot⟩

/-- On a two-point set $\{y_1, y_2\}$, any function $T : \mathbb{R} \to \mathbb{R}$ taking distinct
values $T(y_1) \ne T(y_2)$ satisfies $T(y) = c_1 y + c_0$ on $\{y_1, y_2\}$ with
$c_1 = (T(y_2) - T(y_1)) / (y_2 - y_1) \ne 0$ and $c_0 = T(y_1) - c_1 y_1$. -/
theorem affine_coeffs_on_pair_of_ne {y₁ y₂ : ℝ} {T : ℝ → ℝ} (hT : T y₁ ≠ T y₂) :
    let c₁ := (T y₂ - T y₁) / (y₂ - y₁)
    let c₀ := T y₁ - c₁ * y₁
    c₁ ≠ 0 ∧ ∀ y ∈ ({y₁, y₂} : Set ℝ), T y = c₁ * y + c₀ := by
  have hy : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hT (h ▸ rfl)
  refine ⟨div_ne_zero (sub_ne_zero.mpr hT.symm) hy, fun y hy_mem ↦ ?_⟩
  rcases hy_mem with hy1 | hy2
  · rw [hy1]; ring
  · rw [Set.mem_singleton_iff.mp hy2]
    have hmul : (T y₂ - T y₁) / (y₂ - y₁) * (y₂ - y₁) = T y₂ - T y₁ :=
      div_mul_cancel₀ (T y₂ - T y₁) hy
    linarith

/-- Every function $T : \mathbb{R} \to \mathbb{R}$ with $T(y_1) \ne T(y_2)$ is non-degenerately
affine (`IsAffineOn`) on $\{y_1, y_2\}$. -/
theorem isAffineOn_pair_of_ne {y₁ y₂ : ℝ} {T : ℝ → ℝ} (hT : T y₁ ≠ T y₂) :
    IsAffineOn ({y₁, y₂} : Set ℝ) T := by
  have h := affine_coeffs_on_pair_of_ne hT
  exact ⟨(T y₂ - T y₁) / (y₂ - y₁), T y₁ - (T y₂ - T y₁) / (y₂ - y₁) * y₁, h.1, h.2⟩

/-- For any `E : OneParamExpFamily` with two-point support $\{y_1, y_2\}$, `E.suffStat` is
automatically affine on `E.support`. -/
theorem OneParamExpFamily.isAffineOn_of_support_eq_pair (E : OneParamExpFamily) {y₁ y₂ : ℝ}
    (hsupp : E.support = {y₁, y₂}) : IsAffineOn E.support E.suffStat := by
  rcases E.suffStat_nonconst with ⟨a, ha, b, hb, hab⟩
  rw [hsupp] at ha hb ⊢
  have h12 : E.suffStat y₁ ≠ E.suffStat y₂ := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hab
    · exact hab.symm
    · exact (hab rfl).elim
  exact isAffineOn_pair_of_ne h12

/-- Non-affineness on $Y$ (`IsNonAffineOn Y T`) precludes affineness on $Y$ (`IsAffineOn Y T`). -/
theorem not_isAffineOn_of_isNonAffineOn {Y : Set ℝ} {T : ℝ → ℝ}
    (h : IsNonAffineOn Y T) : ¬ IsAffineOn Y T := by
  rcases h with ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h21, h31, hquot⟩
  rintro ⟨c₁, c₀, _, haff⟩
  have hslope : ∀ {z : ℝ}, z ∈ Y → z ≠ y₁ → (T z - T y₁) / (z - y₁) = c₁ := fun {z} hz hz1 ↦ by
    rw [haff z hz, haff y₁ hy₁]
    calc (c₁ * z + c₀ - (c₁ * y₁ + c₀)) / (z - y₁) = c₁ * (z - y₁) / (z - y₁) := by ring
      _ = c₁ := mul_div_cancel_right₀ c₁ (sub_ne_zero.mpr hz1)
  exact hquot ((hslope hy₂ h21).trans (hslope hy₃ h31).symm)

/-- For any function $T : \mathbb{R} \to \mathbb{R}$ that is non-constant on $Y \subseteq
\mathbb{R}$, `IsNonAffineOn Y T` holds if and only if `¬ IsAffineOn Y T`. -/
theorem isNonAffineOn_iff_not_isAffineOn {Y : Set ℝ} {T : ℝ → ℝ}
    (hT : ∃ a ∈ Y, ∃ b ∈ Y, T a ≠ T b) : IsNonAffineOn Y T ↔ ¬ IsAffineOn Y T := by
  refine ⟨not_isAffineOn_of_isNonAffineOn, fun hnot ↦ by_contra fun hna ↦ hnot ?_⟩
  rcases hT with ⟨y₁, hy₁, y₂, hy₂, hT12⟩
  have h21 : y₂ ≠ y₁ := fun h ↦ hT12 (h ▸ rfl)
  let c₁ : ℝ := (T y₂ - T y₁) / (y₂ - y₁); let c₀ : ℝ := T y₁ - c₁ * y₁
  refine ⟨c₁, c₀, div_ne_zero (sub_ne_zero.mpr hT12.symm) (sub_ne_zero.mpr h21), fun y hy ↦ ?_⟩
  by_cases hy1 : y = y₁
  · subst hy1; dsimp only [c₀]; ring
  · have hquot : (T y₂ - T y₁) / (y₂ - y₁) = (T y - T y₁) / (y - y₁) :=
      by_contra fun hne ↦ hna ⟨y₁, hy₁, y₂, hy₂, y, hy, h21, hy1, hne⟩
    have hmul : T y - T y₁ = c₁ * (y - y₁) := by
      dsimp only [c₁]; rw [hquot, div_mul_cancel₀ _ (sub_ne_zero.mpr hy1)]
    dsimp only [c₀]; linarith

/-- For any `E : OneParamExpFamily`, `IsNonAffineOn E.support E.suffStat` is equivalent to
`¬ IsAffineOn E.support E.suffStat`. -/
theorem OneParamExpFamily.isNonAffineOn_iff_not_isAffineOn (E : OneParamExpFamily) :
    IsNonAffineOn E.support E.suffStat ↔ ¬ IsAffineOn E.support E.suffStat :=
  Papers.arxiv_2609_17942.isNonAffineOn_iff_not_isAffineOn E.suffStat_nonconst

end AffinenessOnSupport

/-! ### 2. Two-Point Support Converse and Explicit Continuum Parameter Reconstruction -/

section TwoPointSupportConverse

/-- Given two support points $y_1, y_2 \in \mathbb{R}$, reverse edge weight $v \in \mathbb{R}$,
number of categories $s \in \mathbb{N}$, and cutpoints $\gamma : \mathbb{N} \to \mathbb{R}$,
`cutpointLogRatio y₁ y₂ v s γ j` is the log-ratio
$D_j = \log((e^{\gamma_j} + e^{v y_2}) / (e^{\gamma_j} + e^{v y_1}))$ for $0 < j < s$, with boundary
values $D_0 = v (y_2 - y_1)$ and $D_j = 0$ for $j \ge s$. -/
noncomputable def cutpointLogRatio (y₁ y₂ v : ℝ) (s : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then v * (y₂ - y₁)
  else if j < s then
    Real.log ((Real.exp (γ j) + Real.exp (v * y₂)) / (Real.exp (γ j) + Real.exp (v * y₁)))
  else 0

/-- Definitional unfolding of `cutpointLogRatio`. -/
lemma cutpointLogRatio_def (y₁ y₂ v : ℝ) (s : ℕ) (γ : ℕ → ℝ) (j : ℕ) :
    cutpointLogRatio y₁ y₂ v s γ j =
      if j = 0 then v * (y₂ - y₁)
      else if j < s then
        Real.log ((Real.exp (γ j) + Real.exp (v * y₂)) / (Real.exp (γ j) + Real.exp (v * y₁)))
      else 0 := rfl

/-- Boundary value $D_0 = v (y_2 - y_1)$ at $j = 0$. -/
@[simp, grind =] theorem cutpointLogRatio_zero (y₁ y₂ v : ℝ) (s : ℕ) (γ : ℕ → ℝ) :
    cutpointLogRatio y₁ y₂ v s γ 0 = v * (y₂ - y₁) := rfl

/-- For interior indices $0 < j < s$, `cutpointLogRatio y₁ y₂ v s γ j` equals
$\log((e^{\gamma_j} + e^{v y_2}) / (e^{\gamma_j} + e^{v y_1}))$. -/
theorem cutpointLogRatio_of_pos_of_lt (y₁ y₂ v : ℝ) {s : ℕ} (γ : ℕ → ℝ) {j : ℕ}
    (hj0 : 0 < j) (hjs : j < s) :
    cutpointLogRatio y₁ y₂ v s γ j =
      Real.log ((Real.exp (γ j) + Real.exp (v * y₂)) / (Real.exp (γ j) + Real.exp (v * y₁))) := by
  rw [cutpointLogRatio_def]; split_ifs <;> first | rfl | omega

/-- For $0 < s \le j$, `cutpointLogRatio y₁ y₂ v s γ j = 0`. -/
theorem cutpointLogRatio_of_ge (y₁ y₂ v : ℝ) {s : ℕ} (γ : ℕ → ℝ) {j : ℕ}
    (hs : 0 < s) (hjs : s ≤ j) : cutpointLogRatio y₁ y₂ v s γ j = 0 := by
  rw [cutpointLogRatio_def]; split_ifs <;> first | rfl | omega

/-- Boundary value $D_s = 0$ at $j = s > 0$. -/
@[simp] theorem cutpointLogRatio_self (y₁ y₂ v : ℝ) {s : ℕ} (γ : ℕ → ℝ) (hs : 0 < s) :
    cutpointLogRatio y₁ y₂ v s γ s = 0 := cutpointLogRatio_of_ge y₁ y₂ v γ hs le_rfl

/-- Inverse cutpoint formula recovering $\gamma_j = \log((e^{v y_2} - e^{v y_1} e^{D_j}) /
(e^{D_j} - 1))$ from the log-ratio sequence $D : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def cutpointFromLogRatio (y₁ y₂ v : ℝ) (D : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.log ((Real.exp (v * y₂) - Real.exp (v * y₁) * Real.exp (D j)) / (Real.exp (D j) - 1))

/-- Definitional unfolding of `cutpointFromLogRatio`. -/
lemma cutpointFromLogRatio_def (y₁ y₂ v : ℝ) (D : ℕ → ℝ) (j : ℕ) :
    cutpointFromLogRatio y₁ y₂ v D j =
      Real.log ((Real.exp (v * y₂) - Real.exp (v * y₁) * Real.exp (D j)) /
        (Real.exp (D j) - 1)) := rfl

/-- Evaluation of `cutpointFromLogRatio`. -/
@[simp, grind =] theorem cutpointFromLogRatio_apply (y₁ y₂ v : ℝ) (D : ℕ → ℝ) (j : ℕ) :
    cutpointFromLogRatio y₁ y₂ v D j =
      Real.log ((Real.exp (v * y₂) - Real.exp (v * y₁) * Real.exp (D j)) /
        (Real.exp (D j) - 1)) := rfl

/-- Strict positivity of $(e^{v y_2} - e^{v y_1} e^d) / (e^d - 1)$ whenever $d$ lies strictly
between $0$ and $L = v (y_2 - y_1)$. -/
theorem cutpointFromLogRatio_arg_pos {y₁ y₂ v d : ℝ}
    (hd : (0 < d ∧ d < v * (y₂ - y₁)) ∨ (v * (y₂ - y₁) < d ∧ d < 0)) :
    0 < (Real.exp (v * y₂) - Real.exp (v * y₁) * Real.exp d) / (Real.exp d - 1) := by
  rw [← Real.exp_add]
  rcases hd with ⟨hd0, hdL⟩ | ⟨hdL, hd0⟩
  · exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr hd0))
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (sub_neg.mpr (by simpa using Real.exp_lt_exp.mpr hd0))

/-- Algebraic inversion identity: if $u = (t_2 - t_1 e^d) / (e^d - 1)$ with $e^d - 1 \ne 0$ and
$t_1 \ne t_2$, then $(u + t_2) / (u + t_1) = e^d$. -/
private lemma add_div_add_cutpoint_arg {t₁ t₂ d : ℝ} (ht : t₂ - t₁ ≠ 0) (hd : Real.exp d - 1 ≠ 0) :
    (((t₂ - t₁ * Real.exp d) / (Real.exp d - 1) + t₂) /
      ((t₂ - t₁ * Real.exp d) / (Real.exp d - 1) + t₁)) = Real.exp d := by
  have hnum : (t₂ - t₁ * Real.exp d) / (Real.exp d - 1) + t₂ =
      (t₂ - t₁) * Real.exp d / (Real.exp d - 1) := by field_simp; ring
  have hden : (t₂ - t₁ * Real.exp d) / (Real.exp d - 1) + t₁ =
      (t₂ - t₁) / (Real.exp d - 1) := by field_simp; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hd, mul_div_cancel_left₀ _ ht]

/-- Difference identity for the inverse cutpoint argument at $d_1$ and $d_2$. -/
private lemma cutpoint_arg_sub_cutpoint_arg {t₁ t₂ d₁ d₂ : ℝ}
    (hd₁ : Real.exp d₁ - 1 ≠ 0) (hd₂ : Real.exp d₂ - 1 ≠ 0) :
    (t₂ - t₁ * Real.exp d₂) / (Real.exp d₂ - 1) - (t₂ - t₁ * Real.exp d₁) / (Real.exp d₁ - 1) =
      (t₂ - t₁) * (Real.exp d₁ - Real.exp d₂) / ((Real.exp d₁ - 1) * (Real.exp d₂ - 1)) := by
  field_simp; ring

/-- When $y_1 < y_2$, $v > 0$, $D_0 = v (y_2 - y_1)$, $D_s = 0$, and $D$ is strictly decreasing on
$\{0, \dots, s\}$, `cutpointFromLogRatio y₁ y₂ v D` satisfies `IsOrderedCutpoints` and is a right
inverse to `cutpointLogRatio y₁ y₂ v s` on $\{0, \dots, s\}$. -/
theorem isOrderedCutpoints_and_rightInv_of_pos {y₁ y₂ v : ℝ} {s : ℕ} {D : ℕ → ℝ}
    (hs : 2 ≤ s) (hy : y₁ < y₂) (hv : 0 < v) (hD0 : D 0 = v * (y₂ - y₁)) (hDs : D s = 0)
    (hanti : StrictAntiOn D (Set.Icc 0 s)) :
    IsOrderedCutpoints s (cutpointFromLogRatio y₁ y₂ v D) ∧
      ∀ j ≤ s, cutpointLogRatio y₁ y₂ v s (cutpointFromLogRatio y₁ y₂ v D) j = D j := by
  have hbounds : ∀ j : ℕ, 1 ≤ j → j < s → 0 < D j ∧ D j < v * (y₂ - y₁) := fun j hj1 hjs ↦
    ⟨hDs ▸ hanti ⟨by omega, hjs.le⟩ ⟨by omega, le_rfl⟩ hjs,
      hD0 ▸ hanti ⟨le_rfl, by omega⟩ ⟨by omega, hjs.le⟩ (by omega)⟩
  have ht : 0 < Real.exp (v * y₂) - Real.exp (v * y₁) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hy hv))
  refine ⟨⟨hs, fun i hi j hj hij ↦ ?_⟩, fun j hjs ↦ ?_⟩
  · rcases hi with ⟨hi1, his⟩; rcases hj with ⟨hj1, hjs⟩
    have hbi := hbounds i hi1 (by omega); have hbj := hbounds j hj1 (by omega)
    have hDi : 0 < Real.exp (D i) - 1 := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr hbi.1)
    have hDj : 0 < Real.exp (D j) - 1 := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr hbj.1)
    have hexp_ij : 0 < Real.exp (D i) - Real.exp (D j) := sub_pos.mpr
      (Real.exp_lt_exp.mpr (hanti ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hij))
    rw [cutpointFromLogRatio_def, cutpointFromLogRatio_def]
    refine Real.log_lt_log (cutpointFromLogRatio_arg_pos (Or.inl hbi)) ?_
    rw [← sub_pos, cutpoint_arg_sub_cutpoint_arg hDi.ne' hDj.ne']; positivity
  · rcases eq_or_ne j 0 with rfl | hj0
    · rw [cutpointLogRatio_zero, hD0]
    · rcases eq_or_lt_of_le hjs with rfl | hjlt
      · rw [cutpointLogRatio_self _ _ _ _ (by omega), hDs]
      · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hbj := hbounds j hjpos hjlt
        have hDj : Real.exp (D j) - 1 ≠ 0 :=
          (sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr hbj.1)).ne'
        rw [cutpointLogRatio_of_pos_of_lt _ _ _ _ hjpos hjlt, cutpointFromLogRatio_def,
          Real.exp_log (cutpointFromLogRatio_arg_pos (Or.inl hbj)),
          add_div_add_cutpoint_arg ht.ne' hDj, Real.log_exp]

/-- When $y_1 < y_2$, $v < 0$, $D_0 = v (y_2 - y_1)$, $D_s = 0$, and $D$ is strictly increasing on
$\{0, \dots, s\}$, `cutpointFromLogRatio y₁ y₂ v D` satisfies `IsOrderedCutpoints` and is a right
inverse to `cutpointLogRatio y₁ y₂ v s` on $\{0, \dots, s\}$. -/
theorem isOrderedCutpoints_and_rightInv_of_neg {y₁ y₂ v : ℝ} {s : ℕ} {D : ℕ → ℝ}
    (hs : 2 ≤ s) (hy : y₁ < y₂) (hv : v < 0) (hD0 : D 0 = v * (y₂ - y₁)) (hDs : D s = 0)
    (hmono : StrictMonoOn D (Set.Icc 0 s)) :
    IsOrderedCutpoints s (cutpointFromLogRatio y₁ y₂ v D) ∧
      ∀ j ≤ s, cutpointLogRatio y₁ y₂ v s (cutpointFromLogRatio y₁ y₂ v D) j = D j := by
  have hbounds : ∀ j : ℕ, 1 ≤ j → j < s → v * (y₂ - y₁) < D j ∧ D j < 0 := fun j hj1 hjs ↦
    ⟨hD0 ▸ hmono ⟨le_rfl, by omega⟩ ⟨by omega, hjs.le⟩ (by omega),
      hDs ▸ hmono ⟨by omega, hjs.le⟩ ⟨by omega, le_rfl⟩ hjs⟩
  have ht : Real.exp (v * y₂) - Real.exp (v * y₁) < 0 :=
    sub_neg.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hy hv))
  refine ⟨⟨hs, fun i hi j hj hij ↦ ?_⟩, fun j hjs ↦ ?_⟩
  · rcases hi with ⟨hi1, his⟩; rcases hj with ⟨hj1, hjs⟩
    have hbi := hbounds i hi1 (by omega); have hbj := hbounds j hj1 (by omega)
    have hDi : Real.exp (D i) - 1 < 0 := sub_neg.mpr (by simpa using Real.exp_lt_exp.mpr hbi.2)
    have hDj : Real.exp (D j) - 1 < 0 := sub_neg.mpr (by simpa using Real.exp_lt_exp.mpr hbj.2)
    have hexp_ij : Real.exp (D i) - Real.exp (D j) < 0 := sub_neg.mpr
      (Real.exp_lt_exp.mpr (hmono ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hij))
    rw [cutpointFromLogRatio_def, cutpointFromLogRatio_def]
    refine Real.log_lt_log (cutpointFromLogRatio_arg_pos (Or.inr hbi)) ?_
    rw [← sub_pos, cutpoint_arg_sub_cutpoint_arg hDi.ne hDj.ne]
    exact div_pos (mul_pos_of_neg_of_neg ht hexp_ij) (mul_pos_of_neg_of_neg hDi hDj)
  · rcases eq_or_ne j 0 with rfl | hj0
    · rw [cutpointLogRatio_zero, hD0]
    · rcases eq_or_lt_of_le hjs with rfl | hjlt
      · rw [cutpointLogRatio_self _ _ _ _ (by omega), hDs]
      · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hbj := hbounds j hjpos hjlt
        have hDj : Real.exp (D j) - 1 ≠ 0 :=
          (sub_neg.mpr (by simpa using Real.exp_lt_exp.mpr hbj.2)).ne
        rw [cutpointLogRatio_of_pos_of_lt _ _ _ _ hjpos hjlt, cutpointFromLogRatio_def,
          Real.exp_log (cutpointFromLogRatio_arg_pos (Or.inr hbj)),
          add_div_add_cutpoint_arg ht.ne hDj, Real.log_exp]

/-- If `IsOrderedCutpoints s γ` holds and $y_1 < y_2$, then `D := cutpointLogRatio y₁ y₂ v s γ` is
strictly decreasing on $\{0, \dots, s\}$ when $v > 0$, strictly increasing on $\{0, \dots, s\}$ when
$v < 0$, and satisfies `cutpointFromLogRatio y₁ y₂ v D j = γ j` for all $j \in \{1, \dots, s - 1\}$.
-/
theorem cutpointLogRatio_strictMono_and_leftInv {y₁ y₂ v : ℝ} {s : ℕ} {γ : ℕ → ℝ}
    (hγ : IsOrderedCutpoints s γ) (hy : y₁ < y₂) (hv : v ≠ 0) :
    (0 < v → StrictAntiOn (cutpointLogRatio y₁ y₂ v s γ) (Set.Icc 0 s)) ∧
      (v < 0 → StrictMonoOn (cutpointLogRatio y₁ y₂ v s γ) (Set.Icc 0 s)) ∧
      (∀ j ∈ Finset.Icc 1 (s - 1),
        cutpointFromLogRatio y₁ y₂ v (cutpointLogRatio y₁ y₂ v s γ) j = γ j) := by
  have hs : 2 ≤ s := hγ.two_le
  let t₁ := Real.exp (v * y₁); let t₂ := Real.exp (v * y₂)
  have ht₁ : 0 < t₁ := Real.exp_pos _; have ht₂ : 0 < t₂ := Real.exp_pos _
  have hL : Real.log (t₂ / t₁) = v * (y₂ - y₁) := by
    dsimp only [t₁, t₂]; rw [← Real.exp_sub, Real.log_exp]; ring
  have hD_bounds : ∀ j : ℕ, 0 < j → j < s →
      (0 < v → 0 < cutpointLogRatio y₁ y₂ v s γ j ∧
        cutpointLogRatio y₁ y₂ v s γ j < v * (y₂ - y₁)) ∧
      (v < 0 → v * (y₂ - y₁) < cutpointLogRatio y₁ y₂ v s γ j ∧
        cutpointLogRatio y₁ y₂ v s γ j < 0) := by
    intro j hj0 hjs
    have hej : 0 < Real.exp (γ j) := Real.exp_pos _
    have hden : 0 < Real.exp (γ j) + t₁ := by positivity
    have hnum : 0 < Real.exp (γ j) + t₂ := by positivity
    rw [cutpointLogRatio_of_pos_of_lt _ _ _ _ hj0 hjs]
    refine ⟨fun hvpos ↦ ?_, fun hvneg ↦ ?_⟩
    · have ht12 : t₁ < t₂ := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hy hvpos)
      exact ⟨Real.log_one ▸ Real.log_lt_log zero_lt_one ((lt_div_iff₀ hden).mpr (by linarith)),
        hL ▸ Real.log_lt_log (div_pos hnum hden) ((div_lt_div_iff₀ hden ht₁).mpr (by nlinarith))⟩
    · have ht21 : t₂ < t₁ := Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hy hvneg)
      exact ⟨hL ▸ Real.log_lt_log (div_pos ht₂ ht₁) ((div_lt_div_iff₀ ht₁ hden).mpr (by nlinarith)),
        Real.log_one ▸ Real.log_lt_log (div_pos hnum hden) ((div_lt_iff₀ hden).mpr (by linarith))⟩
  refine ⟨fun hvpos i hi j hj hij ↦ ?_, fun hvneg i hi j hj hij ↦ ?_, fun j hj ↦ ?_⟩
  · rcases hi with ⟨_, his⟩; rcases hj with ⟨_, hjs⟩
    have hj0 : 0 < j := by omega
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [cutpointLogRatio_zero]
      rcases eq_or_lt_of_le hjs with rfl | hjlt
      · rw [cutpointLogRatio_self _ _ _ _ (by omega)]; exact mul_pos hvpos (sub_pos.mpr hy)
      · exact ((hD_bounds j hj0 hjlt).1 hvpos).2
    · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
      rcases eq_or_lt_of_le hjs with rfl | hjlt
      · rw [cutpointLogRatio_self _ _ _ _ (by omega)]
        exact ((hD_bounds i hipos (by omega)).1 hvpos).1
      · rw [cutpointLogRatio_of_pos_of_lt _ _ _ _ hipos (by omega),
          cutpointLogRatio_of_pos_of_lt _ _ _ _ hj0 hjlt]
        have hγij : Real.exp (γ i) < Real.exp (γ j) :=
          Real.exp_lt_exp.mpr (hγ.lt_of_lt hipos hij (by omega))
        have ht12 : t₁ < t₂ := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hy hvpos)
        have hden_i : 0 < Real.exp (γ i) + t₁ := by positivity
        have hden_j : 0 < Real.exp (γ j) + t₁ := by positivity
        have hnum_j : 0 < Real.exp (γ j) + t₂ := by positivity
        exact Real.log_lt_log (div_pos hnum_j hden_j)
          ((div_lt_div_iff₀ hden_j hden_i).mpr (by nlinarith))
  · rcases hi with ⟨_, his⟩; rcases hj with ⟨_, hjs⟩
    have hj0 : 0 < j := by omega
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [cutpointLogRatio_zero]
      rcases eq_or_lt_of_le hjs with rfl | hjlt
      · rw [cutpointLogRatio_self _ _ _ _ (by omega)]
        exact mul_neg_of_neg_of_pos hvneg (sub_pos.mpr hy)
      · exact ((hD_bounds j hj0 hjlt).2 hvneg).1
    · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
      rcases eq_or_lt_of_le hjs with rfl | hjlt
      · rw [cutpointLogRatio_self _ _ _ _ (by omega)]
        exact ((hD_bounds i hipos (by omega)).2 hvneg).2
      · rw [cutpointLogRatio_of_pos_of_lt _ _ _ _ hipos (by omega),
          cutpointLogRatio_of_pos_of_lt _ _ _ _ hj0 hjlt]
        have hγij : Real.exp (γ i) < Real.exp (γ j) :=
          Real.exp_lt_exp.mpr (hγ.lt_of_lt hipos hij (by omega))
        have ht21 : t₂ < t₁ := Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hy hvneg)
        have hden_i : 0 < Real.exp (γ i) + t₁ := by positivity
        have hden_j : 0 < Real.exp (γ j) + t₁ := by positivity
        have hnum_i : 0 < Real.exp (γ i) + t₂ := by positivity
        exact Real.log_lt_log (div_pos hnum_i hden_i)
          ((div_lt_div_iff₀ hden_i hden_j).mpr (by nlinarith))
  · rcases Finset.mem_Icc.mp hj with ⟨hj1, hjs1⟩
    rw [cutpointFromLogRatio_def, cutpointLogRatio_of_pos_of_lt _ _ _ _ (by omega) (by omega)]
    have hnum : 0 < Real.exp (γ j) + t₂ := by positivity
    have hden : 0 < Real.exp (γ j) + t₁ := by positivity
    rw [Real.exp_log (div_pos hnum hden)]
    have hne : t₂ - t₁ ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_injective.ne ((mul_right_injective₀ hv).ne hy.ne'))
    have h1 : t₂ - t₁ * ((Real.exp (γ j) + t₂) / (Real.exp (γ j) + t₁)) =
        Real.exp (γ j) * (t₂ - t₁) / (Real.exp (γ j) + t₁) := by field_simp; ring
    have h2 : (Real.exp (γ j) + t₂) / (Real.exp (γ j) + t₁) - 1 =
        (t₂ - t₁) / (Real.exp (γ j) + t₁) := by field_simp; ring
    dsimp only [t₁, t₂] at h1 h2 hden hne
    rw [h1, h2, div_div_div_cancel_right₀ hden.ne', mul_div_cancel_right₀ _ hne, Real.log_exp]

/-- Reverse conditional log-odds difference identity on a two-point support: for any ordered-logit
cutpoint sequence $\gamma$ with `IsOrderedCutpoints s γ`, reverse weight $v \in \mathbb{R}$, support
points $y_1, y_2 \in \mathbb{R}$, and category $x \in \{1, \dots, s\}$,
$R(y_2, x, 1) - R(y_1, x, 1) = (D_1 + D_0) - (D_x + D_{x-1})$ where
$D = \mathrm{cutpointLogRatio}\ y_1\ y_2\ v\ s\ \gamma$. -/
theorem orderedLogit_condLogOddsRatio_sub_eq_cutpointLogRatio (y₁ y₂ v : ℝ) {s : ℕ}
    {γ : ℕ → ℝ} (hγ : IsOrderedCutpoints s γ) {x : ℕ} (hx : x ∈ Finset.Icc 1 s) :
    let D := cutpointLogRatio y₁ y₂ v s γ
    condLogOddsRatio (fun x' y' ↦ orderedLogitCondProb s γ v y' x') y₂ x 1 -
        condLogOddsRatio (fun x' y' ↦ orderedLogitCondProb s γ v y' x') y₁ x 1 =
      (D 1 + D 0) - (D x + D (x - 1)) := by
  intro D
  have hs : 2 ≤ s := hγ.two_le
  have hD0 : D 0 = v * (y₂ - y₁) := cutpointLogRatio_zero y₁ y₂ v s γ
  have hD1 : D 1 = Real.log (Real.exp (γ 1) + Real.exp (v * y₂)) -
      Real.log (Real.exp (γ 1) + Real.exp (v * y₁)) := by
    dsimp only [D]
    rw [cutpointLogRatio_of_pos_of_lt _ _ _ _ Nat.one_pos (by omega),
      Real.log_div (by positivity) (by positivity)]
  rcases Finset.mem_Icc.mp hx with ⟨hx1, hxs⟩
  rcases eq_or_lt_of_le hx1 with rfl | hx2
  · have h1mem : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [condLogOddsRatio_self (orderedLogitCondProb_pos hγ v y₂ h1mem).ne',
      condLogOddsRatio_self (orderedLogitCondProb_pos hγ v y₁ h1mem).ne']; ring
  · rcases eq_or_lt_of_le hxs with hxs_eq | hxlt
    · subst hxs_eq
      have hlog : ∀ y : ℝ,
          condLogOddsRatio (fun x' y' ↦ orderedLogitCondProb x γ v y' x') y x 1 =
            v * y - γ 1 + Real.log (Real.exp (γ 1) + Real.exp (v * y)) -
              Real.log (Real.exp (γ (x - 1)) + Real.exp (v * y)) := by
        intro y
        rw [condLogOddsRatio_def, orderedLogitCondProb_apply, orderedLogitCondProb_apply,
          orderedLogitProb_last_eq_exp_div hs, orderedLogitProb_one_eq_exp_div hs]
        have hez : 0 < Real.exp (v * y) := Real.exp_pos _
        have he1 : 0 < Real.exp (γ 1) := Real.exp_pos _
        have hsum1 : 0 < Real.exp (γ 1) + Real.exp (v * y) := by positivity
        have hsums : 0 < Real.exp (γ (x - 1)) + Real.exp (v * y) := by positivity
        have hquot : (Real.exp (v * y) / (Real.exp (γ (x - 1)) + Real.exp (v * y))) /
            (Real.exp (γ 1) / (Real.exp (γ 1) + Real.exp (v * y))) =
            (Real.exp (v * y) / Real.exp (γ 1)) *
              ((Real.exp (γ 1) + Real.exp (v * y)) /
                (Real.exp (γ (x - 1)) + Real.exp (v * y))) := by field_simp
        rw [hquot, Real.log_mul (div_pos hez he1).ne' (div_pos hsum1 hsums).ne',
          Real.log_div hez.ne' he1.ne', Real.log_div hsum1.ne' hsums.ne',
          Real.log_exp, Real.log_exp]; ring
      have hDs1 : D (x - 1) = Real.log (Real.exp (γ (x - 1)) + Real.exp (v * y₂)) -
          Real.log (Real.exp (γ (x - 1)) + Real.exp (v * y₁)) := by
        dsimp only [D]
        rw [cutpointLogRatio_of_pos_of_lt _ _ _ _ (by omega) (by omega),
          Real.log_div (by positivity) (by positivity)]
      have hDs : D x = 0 := cutpointLogRatio_self y₁ y₂ v γ (by omega)
      rw [hlog y₂, hlog y₁, hD1, hD0, hDs, hDs1]; ring
    · have hdiff : 0 < Real.exp (γ x) - Real.exp (γ (x - 1)) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (hγ.lt_of_lt (by omega) (by omega) (by omega)))
      have hlog : ∀ y : ℝ,
          condLogOddsRatio (fun x' y' ↦ orderedLogitCondProb s γ v y' x') y x 1 =
            Real.log ((Real.exp (γ x) - Real.exp (γ (x - 1))) / Real.exp (γ 1)) +
              v * y + Real.log (Real.exp (γ 1) + Real.exp (v * y)) -
              Real.log (Real.exp (γ x) + Real.exp (v * y)) -
              Real.log (Real.exp (γ (x - 1)) + Real.exp (v * y)) := by
        intro y
        rw [condLogOddsRatio_def, orderedLogitCondProb_apply, orderedLogitCondProb_apply,
          orderedLogitProb_of_lt γ (v * y) hx2 hxlt, sigmoid_sub_sigmoid_sub,
          orderedLogitProb_one_eq_exp_div hs]
        have hez : 0 < Real.exp (v * y) := Real.exp_pos _
        have he1 : 0 < Real.exp (γ 1) := Real.exp_pos _
        have hsum1 : 0 < Real.exp (γ 1) + Real.exp (v * y) := by positivity
        have hsumx : 0 < Real.exp (γ x) + Real.exp (v * y) := by positivity
        have hsumx1 : 0 < Real.exp (γ (x - 1)) + Real.exp (v * y) := by positivity
        have hquot :
            ((Real.exp (γ x) - Real.exp (γ (x - 1))) * Real.exp (v * y) /
                ((Real.exp (γ (x - 1)) + Real.exp (v * y)) *
                  (Real.exp (γ x) + Real.exp (v * y)))) /
              (Real.exp (γ 1) / (Real.exp (γ 1) + Real.exp (v * y))) =
            ((Real.exp (γ x) - Real.exp (γ (x - 1))) / Real.exp (γ 1)) *
              (Real.exp (v * y) * (Real.exp (γ 1) + Real.exp (v * y)) /
                ((Real.exp (γ x) + Real.exp (v * y)) *
                  (Real.exp (γ (x - 1)) + Real.exp (v * y)))) := by field_simp
        rw [hquot,
          Real.log_mul (div_pos hdiff he1).ne'
            (div_pos (mul_pos hez hsum1) (mul_pos hsumx hsumx1)).ne',
          Real.log_div (mul_pos hez hsum1).ne' (mul_pos hsumx hsumx1).ne',
          Real.log_mul hez.ne' hsum1.ne', Real.log_mul hsumx.ne' hsumx1.ne', Real.log_exp]; ring
      have hDx : D x = Real.log (Real.exp (γ x) + Real.exp (v * y₂)) -
          Real.log (Real.exp (γ x) + Real.exp (v * y₁)) := by
        dsimp only [D]
        rw [cutpointLogRatio_of_pos_of_lt _ _ _ _ (by omega) hxlt,
          Real.log_div (by positivity) (by positivity)]
      have hDx1 : D (x - 1) = Real.log (Real.exp (γ (x - 1)) + Real.exp (v * y₂)) -
          Real.log (Real.exp (γ (x - 1)) + Real.exp (v * y₁)) := by
        dsimp only [D]
        rw [cutpointLogRatio_of_pos_of_lt _ _ _ _ (by omega) (by omega),
          Real.log_div (by positivity) (by positivity)]
      rw [hlog y₂, hlog y₁, hD1, hD0, hDx, hDx1]; ring

/-- For any reverse bivariate model `Mrev : ReverseBivarModel s Y μ` and any $y_1, y_2 \in
\mathbb{R}$, `condLogOddsRatio Mrev.condX y₂ x 1 - condLogOddsRatio Mrev.condX y₁ x 1 =
(D 1 + D 0) - (D x + D (x - 1))` for all $x \in \{1, \dots, s\}$, where
`D := cutpointLogRatio y₁ y₂ Mrev.weight s Mrev.cutpoints`. -/
theorem reverse_condLogOddsRatio_sub_eq_cutpointLogRatio {s : ℕ} {Y : Set ℝ} {μ : Measure ℝ}
    (Mrev : ReverseBivarModel s Y μ) (y₁ y₂ : ℝ) {x : ℕ} (hx : x ∈ Finset.Icc 1 s) :
    let D := cutpointLogRatio y₁ y₂ Mrev.weight s Mrev.cutpoints
    condLogOddsRatio Mrev.condX y₂ x 1 - condLogOddsRatio Mrev.condX y₁ x 1 =
      (D 1 + D 0) - (D x + D (x - 1)) :=
  orderedLogit_condLogOddsRatio_sub_eq_cutpointLogRatio y₁ y₂ Mrev.weight
    Mrev.isOrdered_cutpoints hx

/-- Equivalence between $(D_1 + D_0) - (D_x + D_{x-1}) = (x - 1) \cdot \mathrm{step}$ for all
$x \in \{1, \dots, s\}$ and $D_j - D_{j+2} = \mathrm{step}$ for all $j \in \{0, \dots, s - 2\}$. -/
theorem sum_first_two_sub_pair_eq_iff_two_step_sub_eq {s : ℕ} (hs : 2 ≤ s)
    (D : ℕ → ℝ) (step : ℝ) :
    (∀ x ∈ Finset.Icc 1 s, (D 1 + D 0) - (D x + D (x - 1)) = ((x : ℝ) - 1) * step) ↔
      (∀ j ≤ s - 2, D j - D (j + 2) = step) := by
  constructor
  · intro h j hj
    have h1 := h (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h2 := h (j + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hsub1 : j + 1 - 1 = j := Nat.add_sub_cancel j 1
    have hsub2 : j + 2 - 1 = j + 1 := by omega
    rw [hsub1] at h1; rw [hsub2] at h2; push_cast at h1 h2; linarith
  · intro h x hx
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hxs⟩
    clear hx; revert hxs
    induction x, hx1 using Nat.le_induction with
    | base => intro _; simp
    | succ k hk1 ih =>
      intro hks1
      have ih' := ih (by omega)
      have hstep := h (k - 1) (by omega)
      have hk_sub : k - 1 + 2 = k + 1 := by omega
      have hk_sub1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hk_sub] at hstep; rw [hk_sub1]; push_cast
      have hlin : (D 1 + D 0) - (D (k + 1) + D k) =
          ((D 1 + D 0) - (D k + D (k - 1))) + (D (k - 1) - D (k + 1)) := by ring
      rw [hlin, ih', hstep]; ring

/-- Interleaved arithmetic chain log-ratio sequence
$D_{2k} = L - k \cdot \mathrm{step}$, $D_{2k+1} = d_1 - k \cdot \mathrm{step}$. -/
def arithChainLogRatio (L d₁ step : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then L - ((j / 2 : ℕ) : ℝ) * step else d₁ - ((j / 2 : ℕ) : ℝ) * step

/-- Definitional unfolding of `arithChainLogRatio`. -/
lemma arithChainLogRatio_def (L d₁ step : ℝ) (j : ℕ) :
    arithChainLogRatio L d₁ step j =
      if j % 2 = 0 then L - ((j / 2 : ℕ) : ℝ) * step else d₁ - ((j / 2 : ℕ) : ℝ) * step := rfl

/-- Value of `arithChainLogRatio` at $j = 0$. -/
@[simp, grind =] theorem arithChainLogRatio_zero (L d₁ step : ℝ) :
    arithChainLogRatio L d₁ step 0 = L := by simp [arithChainLogRatio_def]

/-- Value of `arithChainLogRatio` at $j = 1$. -/
@[simp, grind =] theorem arithChainLogRatio_one (L d₁ step : ℝ) :
    arithChainLogRatio L d₁ step 1 = d₁ := by simp [arithChainLogRatio_def]

/-- Value of `arithChainLogRatio` at an even index $j = 2k$. -/
@[simp] theorem arithChainLogRatio_two_mul (L d₁ step : ℝ) (k : ℕ) :
    arithChainLogRatio L d₁ step (2 * k) = L - (k : ℝ) * step := by simp [arithChainLogRatio_def]

/-- Value of `arithChainLogRatio` at an odd index $j = 2k + 1$. -/
@[simp] theorem arithChainLogRatio_two_mul_add_one (L d₁ step : ℝ) (k : ℕ) :
    arithChainLogRatio L d₁ step (2 * k + 1) = d₁ - (k : ℝ) * step := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [arithChainLogRatio_def, hmod, hdiv]

/-- Constant two-step difference $D_j - D_{j+2} = \mathrm{step}$ for `arithChainLogRatio`. -/
theorem arithChainLogRatio_sub_add_two (L d₁ step : ℝ) (j : ℕ) :
    arithChainLogRatio L d₁ step j - arithChainLogRatio L d₁ step (j + 2) = step := by
  have hmod : (j + 2) % 2 = j % 2 := Nat.add_mod_right j 2
  have hdiv : (j + 2) / 2 = j / 2 + 1 := Nat.add_div_right j Nat.zero_lt_two
  rw [arithChainLogRatio_def, arithChainLogRatio_def, hmod, hdiv]; push_cast; split_ifs <;> ring

/-- For `D := arithChainLogRatio L d₁ step` and any $x \ge 1$,
$(D_1 + D_0) - (D_x + D_{x-1}) = (x - 1) \cdot \mathrm{step}$. -/
theorem arithChainLogRatio_sum_first_two_sub_pair (L d₁ step : ℝ) {x : ℕ} (hx : 1 ≤ x) :
    let D := arithChainLogRatio L d₁ step
    (D 1 + D 0) - (D x + D (x - 1)) = ((x : ℝ) - 1) * step :=
  (sum_first_two_sub_pair_eq_iff_two_step_sub_eq (le_max_left 2 x)
    (arithChainLogRatio L d₁ step) step).mpr
    (fun j _ ↦ arithChainLogRatio_sub_add_two L d₁ step j) x
    (Finset.mem_Icc.mpr ⟨hx, le_max_right 2 x⟩)

/-- When $L - \mathrm{step} < d_1 < L$, `arithChainLogRatio L d₁ step` is strictly decreasing on
$\mathbb{N}$. -/
theorem strictAnti_arithChainLogRatio {L d₁ step : ℝ} (h1 : L - step < d₁) (h2 : d₁ < L) :
    StrictAnti (arithChainLogRatio L d₁ step) := by
  refine strictAnti_nat_of_succ_lt fun j ↦ ?_
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rw [arithChainLogRatio_two_mul, arithChainLogRatio_two_mul_add_one]; linarith
  · have hsucc : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [hsucc, arithChainLogRatio_two_mul_add_one, arithChainLogRatio_two_mul]; push_cast; linarith

/-- When $L < d_1 < L - \mathrm{step}$, `arithChainLogRatio L d₁ step` is strictly increasing on
$\mathbb{N}$. -/
theorem strictMono_arithChainLogRatio {L d₁ step : ℝ} (h1 : L < d₁) (h2 : d₁ < L - step) :
    StrictMono (arithChainLogRatio L d₁ step) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rw [arithChainLogRatio_two_mul, arithChainLogRatio_two_mul_add_one]; linarith
  · have hsucc : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [hsucc, arithChainLogRatio_two_mul_add_one, arithChainLogRatio_two_mul]; push_cast; linarith

/-- The even-parity ($s = 2m$) arithmetic chain log-ratio sequence from the two-point support
reconstruction: with $v = m c_1 w$ and $L = v (y_2 - y_1) = m w c_1 (y_2 - y_1)$,
$D_{2k} = L - k w c_1 (y_2 - y_1)$ and $D_{2k+1} = D_1 - k w c_1 (y_2 - y_1)$. -/
def evenChainLogRatio (y₁ y₂ c₁ w : ℝ) (m : ℕ) (d₁ : ℝ) (j : ℕ) : ℝ :=
  arithChainLogRatio ((m : ℝ) * c₁ * w * (y₂ - y₁)) d₁ (w * (c₁ * (y₂ - y₁))) j

/-- Definitional unfolding of `evenChainLogRatio`. -/
lemma evenChainLogRatio_def (y₁ y₂ c₁ w : ℝ) (m : ℕ) (d₁ : ℝ) (j : ℕ) :
    evenChainLogRatio y₁ y₂ c₁ w m d₁ j =
      arithChainLogRatio ((m : ℝ) * c₁ * w * (y₂ - y₁)) d₁ (w * (c₁ * (y₂ - y₁))) j := rfl

/-- Boundary value of `evenChainLogRatio` at $j = 2m$. -/
@[simp] theorem evenChainLogRatio_two_mul_self (y₁ y₂ c₁ w : ℝ) (m : ℕ) (d₁ : ℝ) :
    evenChainLogRatio y₁ y₂ c₁ w m d₁ (2 * m) = 0 := by
  rw [evenChainLogRatio_def, arithChainLogRatio_two_mul]; ring

/-- The odd-parity ($s = 2m + 1$) arithmetic chain log-ratio sequence from the two-point support
reconstruction: with free reverse weight $v$, $L = v (y_2 - y_1)$, and
$D_1 = m w c_1 (y_2 - y_1)$. -/
def oddChainLogRatio (y₁ y₂ c₁ w : ℝ) (m : ℕ) (v : ℝ) (j : ℕ) : ℝ :=
  arithChainLogRatio (v * (y₂ - y₁)) ((m : ℝ) * (w * (c₁ * (y₂ - y₁)))) (w * (c₁ * (y₂ - y₁))) j

/-- Definitional unfolding of `oddChainLogRatio`. -/
lemma oddChainLogRatio_def (y₁ y₂ c₁ w : ℝ) (m : ℕ) (v : ℝ) (j : ℕ) :
    oddChainLogRatio y₁ y₂ c₁ w m v j =
      arithChainLogRatio (v * (y₂ - y₁)) ((m : ℝ) * (w * (c₁ * (y₂ - y₁))))
        (w * (c₁ * (y₂ - y₁))) j := rfl

/-- Boundary value of `oddChainLogRatio` at $j = 2m + 1$. -/
@[simp] theorem oddChainLogRatio_two_mul_add_one_self (y₁ y₂ c₁ w : ℝ) (m : ℕ) (v : ℝ) :
    oddChainLogRatio y₁ y₂ c₁ w m v (2 * m + 1) = 0 := by
  rw [oddChainLogRatio_def, arithChainLogRatio_two_mul_add_one]; ring

/-- Two categorical distributions on $\{1, \dots, s\}$ whose category-$1$ log-ratios
$\log(p(x) / p(1)) = \log(q(x) / q(1))$ coincide for all $x \in \{1, \dots, s\}$ are equal on
$\{1, \dots, s\}$. -/
theorem eq_on_Icc_of_sum_eq_one_of_log_div_one_eq {s : ℕ} {p q : ℕ → ℝ} (hs : 1 ≤ s)
    (hp_pos : ∀ x ∈ Finset.Icc 1 s, 0 < p x) (hq_pos : ∀ x ∈ Finset.Icc 1 s, 0 < q x)
    (hp_sum : ∑ x ∈ Finset.Icc 1 s, p x = 1) (hq_sum : ∑ x ∈ Finset.Icc 1 s, q x = 1)
    (hlog : ∀ x ∈ Finset.Icc 1 s, Real.log (p x / p 1) = Real.log (q x / q 1)) :
    ∀ x ∈ Finset.Icc 1 s, p x = q x := by
  have h1mem : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, hs⟩
  have hp1 : 0 < p 1 := hp_pos 1 h1mem; have hq1 : 0 < q 1 := hq_pos 1 h1mem
  have hprop : ∀ x ∈ Finset.Icc 1 s, p x = (p 1 / q 1) * q x := by
    intro x hx
    have hdiv_eq : p x / p 1 = q x / q 1 :=
      Real.log_injOn_pos (div_pos (hp_pos x hx) hp1) (div_pos (hq_pos x hx) hq1) (hlog x hx)
    calc
      p x = (p x / p 1) * p 1 := (div_mul_cancel₀ (p x) hp1.ne').symm
      _ = (q x / q 1) * p 1 := by rw [hdiv_eq]
      _ = (p 1 / q 1) * q x := by ring
  have hratio : p 1 / q 1 = 1 := by
    calc
      p 1 / q 1 = (p 1 / q 1) * ∑ x ∈ Finset.Icc 1 s, q x := by rw [hq_sum, mul_one]
      _ = ∑ x ∈ Finset.Icc 1 s, (p 1 / q 1) * q x := Finset.mul_sum _ _ _
      _ = ∑ x ∈ Finset.Icc 1 s, p x := Finset.sum_congr rfl fun x hx ↦ (hprop x hx).symm
      _ = 1 := hp_sum
  intro x hx; rw [hprop x hx, hratio, one_mul]

/-- The unnormalized weight $\exp(\beta_x + a(\eta(wx)) - a(\eta(w)))$ used to reconstruct the
forward marginal $\pi_x$ from reverse parameters $(\gamma, v)$ at reference point $y_1$. -/
noncomputable def reconstructedForwardUnnorm (s : ℕ) (E : OneParamExpFamily) (y₁ w : ℝ)
    (γ : ℕ → ℝ) (v : ℝ) (x : ℕ) : ℝ :=
  Real.exp (condLogOddsRatio (fun x' y' ↦ orderedLogitCondProb s γ v y' x') y₁ x 1 -
    forwardLogOddsSlope E w x 1 * E.suffStat y₁ +
    E.logPartition (E.link (w * (x : ℝ))) - E.logPartition (E.link (w * (1 : ℝ))))

/-- Definitional unfolding of `reconstructedForwardUnnorm`. -/
lemma reconstructedForwardUnnorm_def (s : ℕ) (E : OneParamExpFamily) (y₁ w : ℝ)
    (γ : ℕ → ℝ) (v : ℝ) (x : ℕ) :
    reconstructedForwardUnnorm s E y₁ w γ v x =
      Real.exp (condLogOddsRatio (fun x' y' ↦ orderedLogitCondProb s γ v y' x') y₁ x 1 -
        forwardLogOddsSlope E w x 1 * E.suffStat y₁ +
        E.logPartition (E.link (w * (x : ℝ))) - E.logPartition (E.link (w * (1 : ℝ)))) := rfl

/-- The reconstructed forward categorical marginal
$\pi_x = \exp(\beta_x + a(\eta(wx)) - a(\eta(w))) / \sum_{x'=1}^s \exp(\beta_{x'} + a(\eta(wx')) -
a(\eta(w)))$ on $\{1, \dots, s\}$. -/
noncomputable def reconstructedForwardMarginalX (s : ℕ) (E : OneParamExpFamily) (y₁ w : ℝ)
    (γ : ℕ → ℝ) (v : ℝ) (x : ℕ) : ℝ :=
  reconstructedForwardUnnorm s E y₁ w γ v x /
    ∑ x' ∈ Finset.Icc 1 s, reconstructedForwardUnnorm s E y₁ w γ v x'

/-- Definitional unfolding of `reconstructedForwardMarginalX`. -/
lemma reconstructedForwardMarginalX_def (s : ℕ) (E : OneParamExpFamily) (y₁ w : ℝ)
    (γ : ℕ → ℝ) (v : ℝ) (x : ℕ) :
    reconstructedForwardMarginalX s E y₁ w γ v x =
      reconstructedForwardUnnorm s E y₁ w γ v x /
        ∑ x' ∈ Finset.Icc 1 s, reconstructedForwardUnnorm s E y₁ w γ v x' := rfl

/-- Evaluation of `reconstructedForwardMarginalX`. -/
@[simp, grind =] theorem reconstructedForwardMarginalX_apply (s : ℕ) (E : OneParamExpFamily)
    (y₁ w : ℝ) (γ : ℕ → ℝ) (v : ℝ) (x : ℕ) :
    reconstructedForwardMarginalX s E y₁ w γ v x =
      reconstructedForwardUnnorm s E y₁ w γ v x /
        ∑ x' ∈ Finset.Icc 1 s, reconstructedForwardUnnorm s E y₁ w γ v x' := rfl

/-- For $s \ge 2$, `reconstructedForwardMarginalX s E y₁ w γ v` is a strictly positive categorical
distribution on $\{1, \dots, s\}$. -/
theorem isCategoricalDist_reconstructedForwardMarginalX {s : ℕ} (hs : 2 ≤ s)
    (E : OneParamExpFamily) (y₁ w : ℝ) (γ : ℕ → ℝ) (v : ℝ) :
    IsCategoricalDist s (reconstructedForwardMarginalX s E y₁ w γ v) := by
  have hunnorm_pos : ∀ x : ℕ, 0 < reconstructedForwardUnnorm s E y₁ w γ v x :=
    fun _ ↦ Real.exp_pos _
  have hsum_pos : 0 < ∑ x' ∈ Finset.Icc 1 s, reconstructedForwardUnnorm s E y₁ w γ v x' :=
    Finset.sum_pos (fun x' _ ↦ hunnorm_pos x') ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨hs, fun x _ ↦ div_pos (hunnorm_pos x) hsum_pos, ?_⟩
  simp only [reconstructedForwardMarginalX_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ hsum_pos.ne']

/-- The reconstructed forward bivariate model `ForwardBivarModel s E` matched to reverse parameters
$(\gamma, v)$ at reference support point $y_1$ with edge weight $w \ne 0$. -/
noncomputable def reconstructedForwardModel {s : ℕ} (hs : 2 ≤ s) (E : OneParamExpFamily)
    (y₁ w : ℝ) (hw : w ≠ 0) (γ : ℕ → ℝ) (v : ℝ) : ForwardBivarModel s E where
  marginalX := reconstructedForwardMarginalX s E y₁ w γ v
  isCategorical_marginalX := isCategoricalDist_reconstructedForwardMarginalX hs E y₁ w γ v
  weight := w
  weight_ne_zero := hw

/-- The reconstructed reverse bivariate model `ReverseBivarModel s E.support E.domMeasure` with
cutpoints $\gamma$, weight $v \ne 0$, and normalized $Y$-marginal set equal to that of
`reconstructedForwardModel`. -/
noncomputable def reconstructedReverseModel {s : ℕ} (hs : 2 ≤ s) (E : OneParamExpFamily)
    (y₁ w : ℝ) (hw : w ≠ 0) (γ : ℕ → ℝ) (hγ : IsOrderedCutpoints s γ) (v : ℝ) (hv : v ≠ 0) :
    ReverseBivarModel s E.support E.domMeasure where
  marginalY := (reconstructedForwardModel hs E y₁ w hw γ v).marginalY
  isProbDensity_marginalY :=
    (reconstructedForwardModel hs E y₁ w hw γ v).isProbDensityOn_marginalY
  cutpoints := γ
  isOrdered_cutpoints := hγ
  weight := v
  weight_ne_zero := hv

/-- At the reference point $y_1 \in E.\mathrm{support}$, the forward log-odds intercept of
`reconstructedForwardModel` satisfies
$\beta_{x, 1} = R(y_1, x, 1; \mathcal{M}_{Y \to X}) - \alpha_{x, 1} T(y_1)$. -/
theorem forwardLogOddsIntercept_reconstructedForwardModel {s : ℕ} (hs : 2 ≤ s)
    (E : OneParamExpFamily) (y₁ w : ℝ) (hw : w ≠ 0) {γ : ℕ → ℝ} (hγ : IsOrderedCutpoints s γ)
    (v : ℝ) (x : ℕ) :
    forwardLogOddsIntercept s E (reconstructedForwardModel hs E y₁ w hw γ v) x 1 =
      condLogOddsRatio (fun x' y' ↦ orderedLogitCondProb s γ v y' x') y₁ x 1 -
        forwardLogOddsSlope E w x 1 * E.suffStat y₁ := by
  have hunnorm_pos : ∀ k : ℕ, 0 < reconstructedForwardUnnorm s E y₁ w γ v k :=
    fun _ ↦ Real.exp_pos _
  have hsum_pos : 0 < ∑ x' ∈ Finset.Icc 1 s, reconstructedForwardUnnorm s E y₁ w γ v x' :=
    Finset.sum_pos (fun x' _ ↦ hunnorm_pos x') ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hp1 : orderedLogitCondProb s γ v y₁ 1 ≠ 0 :=
    (orderedLogitCondProb_pos hγ v y₁ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).ne'
  have hunnorm_one : reconstructedForwardUnnorm s E y₁ w γ v 1 = 1 := by
    rw [reconstructedForwardUnnorm_def, condLogOddsRatio_self hp1, forwardLogOddsSlope_def]
    ring_nf; exact Real.exp_zero
  rw [forwardLogOddsIntercept_def]
  dsimp only [reconstructedForwardModel]
  rw [reconstructedForwardMarginalX_def, reconstructedForwardMarginalX_def,
    div_div_div_cancel_right₀ hsum_pos.ne', hunnorm_one, div_one,
    reconstructedForwardUnnorm_def, Real.log_exp]
  push_cast; ring

/-- Whenever the reverse log-odds increments between $y_1$ and $y_2$ match the forward log-odds
increments $\alpha_{x, 1} (T(y_2) - T(y_1))$ for all $x \in \{1, \dots, s\}$, the reconstructed
forward model and reverse model induce identical posterior conditionals $p_{X \mid Y}$ and identical
joint distributions $p_{X, Y}$ on $\{1, \dots, s\} \times \{y_1, y_2\}$. -/
theorem jointDist_reconstructedForwardModel_eq_reconstructedReverseModel {s : ℕ} (hs : 2 ≤ s)
    (E : OneParamExpFamily) {y₁ y₂ : ℝ} (hsupp : E.support = {y₁, y₂})
    (w : ℝ) (hw : w ≠ 0) {γ : ℕ → ℝ} (hγ : IsOrderedCutpoints s γ) (v : ℝ) (hv : v ≠ 0)
    (hmatch : ∀ x ∈ Finset.Icc 1 s,
      condLogOddsRatio (fun x' y' ↦ orderedLogitCondProb s γ v y' x') y₂ x 1 -
        condLogOddsRatio (fun x' y' ↦ orderedLogitCondProb s γ v y' x') y₁ x 1 =
      forwardLogOddsSlope E w x 1 * (E.suffStat y₂ - E.suffStat y₁)) :
    (∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support,
      (reconstructedForwardModel hs E y₁ w hw γ v).condX x y =
        (reconstructedReverseModel hs E y₁ w hw γ hγ v hv).condX x y) ∧
    (∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support,
      (reconstructedForwardModel hs E y₁ w hw γ v).jointDist x y =
        (reconstructedReverseModel hs E y₁ w hw γ hγ v hv).jointDist x y) := by
  let Mfwd := reconstructedForwardModel hs E y₁ w hw γ v
  let Mrev := reconstructedReverseModel hs E y₁ w hw γ hγ v hv
  have h1mem : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hcond : ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, Mfwd.condX x y = Mrev.condX x y := by
    intro x hx y hy
    refine eq_on_Icc_of_sum_eq_one_of_log_div_one_eq (by omega)
      (fun x' hx' ↦ Mfwd.condX_pos hx' hy) (fun x' hx' ↦ Mrev.condX_pos hx' y)
      (Mfwd.sum_condX hy) (Mrev.sum_condX y) (fun x' hx' ↦ ?_) x hx
    rw [← condLogOddsRatio_def, ← condLogOddsRatio_def,
      forward_condLogOddsRatio_eq_affine Mfwd hx' h1mem hy]
    change forwardLogOddsSlope E w x' 1 * E.suffStat y +
        forwardLogOddsIntercept s E Mfwd x' 1 =
      condLogOddsRatio (fun x'' y' ↦ orderedLogitCondProb s γ v y' x'') y x' 1
    rw [forwardLogOddsIntercept_reconstructedForwardModel hs E y₁ w hw hγ v x']
    have hy' : y = y₁ ∨ y = y₂ := by rwa [hsupp, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy' with rfl | rfl
    · ring
    · linarith [hmatch x' hx']
  refine ⟨hcond, fun x hx y hy ↦ ?_⟩
  rw [← Mfwd.condX_mul_marginalY x hy, hcond x hx y hy, Mrev.jointDist_def, mul_comm]; rfl

/-- Bidirectional characterization of matching reverse parameters on a two-point support under
canonical link $\eta = \mathrm{id}$ and affine sufficient statistic $T(y) = c_1 y + c_0$
($c_1 \ne 0$): a reverse model `Mrev : ReverseBivarModel s E.support μ` admits a forward model
`Mfwd : ForwardBivarModel s E` with matching conditionals `Mfwd.condX x y = Mrev.condX x y` on
$\{1, \dots, s\} \times E.\mathrm{support}$ if and only if
`D := cutpointLogRatio y₁ y₂ Mrev.weight s Mrev.cutpoints` satisfies $D_j - D_{j+2} = D_0 - D_2$ for
all $j \le s - 2$, in which case $w = (D_0 - D_2) / (c_1 (y_2 - y_1))$ uniquely. -/
theorem exists_matching_forwardBivarModel_iff_two_step_const {s : ℕ} {E : OneParamExpFamily}
    {μ : Measure ℝ} {y₁ y₂ c₁ c₀ : ℝ} (hs : 3 ≤ s) (hsupp : E.support = {y₁, y₂}) (hy : y₁ < y₂)
    (hc₁ : c₁ ≠ 0) (hT : ∀ y ∈ E.support, E.suffStat y = c₁ * y + c₀) (hlink : E.link = id)
    (Mrev : ReverseBivarModel s E.support μ) :
    let D := cutpointLogRatio y₁ y₂ Mrev.weight s Mrev.cutpoints
    (∃ Mfwd : ForwardBivarModel s E,
      ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, Mfwd.condX x y = Mrev.condX x y) ↔
      (∀ j ≤ s - 2, D j - D (j + 2) = D 0 - D 2) ∧
        ∀ Mfwd : ForwardBivarModel s E,
          (∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, Mfwd.condX x y = Mrev.condX x y) →
            Mfwd.weight = (D 0 - D 2) / (c₁ * (y₂ - y₁)) := by
  intro D
  have hy1 : y₁ ∈ E.support := by rw [hsupp]; simp
  have hy2 : y₂ ∈ E.support := by rw [hsupp]; simp
  have hΔT : E.suffStat y₂ - E.suffStat y₁ = c₁ * (y₂ - y₁) := by
    rw [hT y₂ hy2, hT y₁ hy1]; ring
  have hΔT_ne : c₁ * (y₂ - y₁) ≠ 0 := mul_ne_zero hc₁ (sub_pos.mpr hy).ne'
  have hslope : ∀ (w : ℝ) (x : ℕ), forwardLogOddsSlope E w x 1 = w * ((x : ℝ) - 1) := by
    intro w x; rw [forwardLogOddsSlope_def, hlink, id_eq, id_eq]; push_cast; ring
  have huniq : ∀ Mfwd : ForwardBivarModel s E,
      (∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support, Mfwd.condX x y = Mrev.condX x y) →
        (∀ j ≤ s - 2, D j - D (j + 2) = Mfwd.weight * (c₁ * (y₂ - y₁))) ∧
          Mfwd.weight = (D 0 - D 2) / (c₁ * (y₂ - y₁)) := by
    intro Mfwd hcond
    have h1mem : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hstep : ∀ x ∈ Finset.Icc 1 s,
        (D 1 + D 0) - (D x + D (x - 1)) = ((x : ℝ) - 1) * (Mfwd.weight * (c₁ * (y₂ - y₁))) := by
      intro x hx
      rw [← reverse_condLogOddsRatio_sub_eq_cutpointLogRatio Mrev y₁ y₂ hx]
      have hlor1 : condLogOddsRatio Mfwd.condX y₁ x 1 = condLogOddsRatio Mrev.condX y₁ x 1 := by
        rw [condLogOddsRatio_def, condLogOddsRatio_def, hcond x hx y₁ hy1, hcond 1 h1mem y₁ hy1]
      have hlor2 : condLogOddsRatio Mfwd.condX y₂ x 1 = condLogOddsRatio Mrev.condX y₂ x 1 := by
        rw [condLogOddsRatio_def, condLogOddsRatio_def, hcond x hx y₂ hy2, hcond 1 h1mem y₂ hy2]
      rw [← hlor1, ← hlor2, forward_condLogOddsRatio_eq_affine Mfwd hx h1mem hy2,
        forward_condLogOddsRatio_eq_affine Mfwd hx h1mem hy1]
      have hsub : (forwardLogOddsSlope E Mfwd.weight x 1 * E.suffStat y₂ +
            forwardLogOddsIntercept s E Mfwd x 1) -
          (forwardLogOddsSlope E Mfwd.weight x 1 * E.suffStat y₁ +
            forwardLogOddsIntercept s E Mfwd x 1) =
          forwardLogOddsSlope E Mfwd.weight x 1 * (E.suffStat y₂ - E.suffStat y₁) := by ring
      rw [hsub, hslope, hΔT]; ring
    have hrec := (sum_first_two_sub_pair_eq_iff_two_step_sub_eq (by omega) D
      (Mfwd.weight * (c₁ * (y₂ - y₁)))).mp hstep
    have h02 := hrec 0 (by omega); simp only [zero_add] at h02
    exact ⟨hrec, by rw [h02, mul_div_cancel_right₀ _ hΔT_ne]⟩
  constructor
  · rintro ⟨Mfwd, hcond⟩
    obtain ⟨hrec, _⟩ := huniq Mfwd hcond
    have h02 := hrec 0 (by omega); simp only [zero_add] at h02
    exact ⟨fun j hj ↦ (hrec j hj).trans h02.symm, fun M' h' ↦ (huniq M' h').2⟩
  · rintro ⟨hrec, _⟩
    have hD02_ne : D 0 - D 2 ≠ 0 := by
      have hmono := cutpointLogRatio_strictMono_and_leftInv Mrev.isOrdered_cutpoints hy
        Mrev.weight_ne_zero
      rcases lt_or_gt_of_ne Mrev.weight_ne_zero with hvneg | hvpos
      · exact sub_ne_zero.mpr
          ((hmono.2.1 hvneg) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega)).ne
      · exact sub_ne_zero.mpr
          ((hmono.1 hvpos) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega)).ne'
    let w : ℝ := (D 0 - D 2) / (c₁ * (y₂ - y₁))
    have hw : w ≠ 0 := div_ne_zero hD02_ne hΔT_ne
    have hstep : w * (c₁ * (y₂ - y₁)) = D 0 - D 2 := div_mul_cancel₀ _ hΔT_ne
    have hmatch : ∀ x ∈ Finset.Icc 1 s,
        condLogOddsRatio (fun x' y' ↦ orderedLogitCondProb s Mrev.cutpoints Mrev.weight y' x')
            y₂ x 1 -
          condLogOddsRatio (fun x' y' ↦ orderedLogitCondProb s Mrev.cutpoints Mrev.weight y' x')
            y₁ x 1 =
        forwardLogOddsSlope E w x 1 * (E.suffStat y₂ - E.suffStat y₁) := by
      intro x hx
      rw [orderedLogit_condLogOddsRatio_sub_eq_cutpointLogRatio y₁ y₂ Mrev.weight
        Mrev.isOrdered_cutpoints hx, hslope, hΔT]
      have hsum := (sum_first_two_sub_pair_eq_iff_two_step_sub_eq (by omega) D (D 0 - D 2)).mpr
        hrec x hx
      dsimp only [D] at hsum ⊢; rw [hsum, ← hstep]; ring
    exact ⟨reconstructedForwardModel (by omega) E y₁ w hw Mrev.cutpoints Mrev.weight,
      (jointDist_reconstructedForwardModel_eq_reconstructedReverseModel (by omega) E hsupp
        w hw Mrev.isOrdered_cutpoints Mrev.weight Mrev.weight_ne_zero hmatch).1⟩

/-- Helper constructing the coincident forward and reverse models from an arithmetic chain
`arithChainLogRatio (v * (y₂ - y₁)) d₁ (w * (c₁ * (y₂ - y₁)))` vanishing at $j = s$. -/
private lemma reconstructed_pair_of_arithChain (s : ℕ) {E : OneParamExpFamily}
    {y₁ y₂ c₁ c₀ w v d₁ : ℝ} (hs : 2 ≤ s) (hsupp : E.support = {y₁, y₂}) (hy : y₁ < y₂)
    (hT : ∀ y ∈ E.support, E.suffStat y = c₁ * y + c₀) (hlink : E.link = id) (hw : w ≠ 0)
    (hDs : arithChainLogRatio (v * (y₂ - y₁)) d₁ (w * (c₁ * (y₂ - y₁))) s = 0)
    (hord : (v * (y₂ - y₁) - w * (c₁ * (y₂ - y₁)) < d₁ ∧ d₁ < v * (y₂ - y₁)) ∨
      (v * (y₂ - y₁) < d₁ ∧ d₁ < v * (y₂ - y₁) - w * (c₁ * (y₂ - y₁)))) :
    let D := arithChainLogRatio (v * (y₂ - y₁)) d₁ (w * (c₁ * (y₂ - y₁)))
    let γ := cutpointFromLogRatio y₁ y₂ v D
    IsOrderedCutpoints s γ ∧ v ≠ 0 ∧ (∀ j ≤ s, cutpointLogRatio y₁ y₂ v s γ j = D j) ∧
      ∀ (hγ : IsOrderedCutpoints s γ) (hv : v ≠ 0),
        ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support,
          (reconstructedForwardModel hs E y₁ w hw γ v).jointDist x y =
            (reconstructedReverseModel hs E y₁ w hw γ hγ v hv).jointDist x y := by
  intro D γ
  have hΔy : 0 < y₂ - y₁ := sub_pos.mpr hy
  have hD0 : D 0 = v * (y₂ - y₁) := arithChainLogRatio_zero _ _ _
  have hinv : IsOrderedCutpoints s γ ∧ v ≠ 0 ∧ ∀ j ≤ s, cutpointLogRatio y₁ y₂ v s γ j = D j := by
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hanti : StrictAnti D := strictAnti_arithChainLogRatio h1 h2
      have hL_pos : 0 < v * (y₂ - y₁) := by rw [← hD0, ← hDs]; exact hanti (by omega)
      have hvpos : 0 < v :=
        ((mul_pos_iff.mp hL_pos).resolve_right (not_and_of_not_right _ hΔy.not_gt)).1
      obtain ⟨hγ, hrinv⟩ := isOrderedCutpoints_and_rightInv_of_pos hs hy hvpos hD0 hDs
        (hanti.strictAntiOn _)
      exact ⟨hγ, hvpos.ne', hrinv⟩
    · have hmono : StrictMono D := strictMono_arithChainLogRatio h1 h2
      have hL_neg : v * (y₂ - y₁) < 0 := by rw [← hD0, ← hDs]; exact hmono (by omega)
      have hvneg : v < 0 :=
        ((mul_neg_iff.mp hL_neg).resolve_left (not_and_of_not_right _ hΔy.not_gt)).1
      obtain ⟨hγ, hrinv⟩ := isOrderedCutpoints_and_rightInv_of_neg hs hy hvneg hD0 hDs
        (hmono.strictMonoOn _)
      exact ⟨hγ, hvneg.ne, hrinv⟩
  refine ⟨hinv.1, hinv.2.1, hinv.2.2, fun hγ hv x hx y hy ↦ ?_⟩
  refine (jointDist_reconstructedForwardModel_eq_reconstructedReverseModel hs E hsupp
    w hw hγ v hv ?_).2 x hx y hy
  intro x' hx'
  rw [orderedLogit_condLogOddsRatio_sub_eq_cutpointLogRatio y₁ y₂ v hγ hx']
  rcases Finset.mem_Icc.mp hx' with ⟨hx1, hxs⟩
  have hDinv := hinv.2.2
  rw [hDinv 1 (by omega), hDinv 0 (by omega), hDinv x' hxs, hDinv (x' - 1) (by omega),
    forwardLogOddsSlope_def, hlink, id_eq, id_eq,
    hT y₂ (by rw [hsupp]; simp), hT y₁ (by rw [hsupp]; simp)]
  have hchain := arithChainLogRatio_sum_first_two_sub_pair
    (v * (y₂ - y₁)) d₁ (w * (c₁ * (y₂ - y₁))) hx1
  dsimp only [D] at hchain ⊢; push_cast; linarith

/-- For $s \ge 3$, two-point support $E.\mathrm{support} = \{y_1, y_2\}$ ($y_1 < y_2$), affine
sufficient statistic $T(y) = c_1 y + c_0$ ($c_1 \ne 0$) on $E.\mathrm{support}$, and canonical link
$\eta = \mathrm{id}$, for every forward edge weight $w \ne 0$ there exist a nonempty open interval
$(a, b)$ ($a < b$) and an injective continuum family
`t ∈ Set.Ioo a b ↦ (Mfwd t, Mrev t)` of forward and normalized reverse models with
`(Mfwd t).weight = w` that induce identical joint distributions on
$\{1, \dots, s\} \times E.\mathrm{support}$. -/
theorem exists_continuum_coincident_models_of_two_point_support {s : ℕ} {E : OneParamExpFamily}
    {y₁ y₂ c₁ c₀ : ℝ} (hs : 3 ≤ s) (hsupp : E.support = {y₁, y₂}) (hy : y₁ < y₂)
    (hc₁ : c₁ ≠ 0) (hT : ∀ y ∈ E.support, E.suffStat y = c₁ * y + c₀) (hlink : E.link = id)
    (w : ℝ) (hw : w ≠ 0) :
    ∃ (a b : ℝ) (_ : a < b)
      (Mfwd : ℝ → ForwardBivarModel s E)
      (Mrev : ℝ → ReverseBivarModel s E.support E.domMeasure),
      Set.InjOn (fun t ↦ (Mfwd t, Mrev t)) (Set.Ioo a b) ∧
      ∀ t ∈ Set.Ioo a b, (Mfwd t).weight = w ∧
        ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support,
          (Mfwd t).jointDist x y = (Mrev t).jointDist x y := by
  have hΔy : 0 < y₂ - y₁ := sub_pos.mpr hy
  let step : ℝ := w * (c₁ * (y₂ - y₁))
  have hstep_ne : step ≠ 0 := mul_ne_zero hw (mul_ne_zero hc₁ hΔy.ne')
  have hwc1_ne : w * c₁ ≠ 0 := mul_ne_zero hw hc₁
  rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
  · have hm : 2 ≤ m := by omega
    have hs2 : 2 ≤ 2 * m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let v : ℝ := (m : ℝ) * c₁ * w
    have hv : v ≠ 0 := mul_ne_zero (mul_ne_zero hm_pos.ne' hc₁) hw
    let L : ℝ := v * (y₂ - y₁)
    let a : ℝ := min (L - step) L; let b : ℝ := max (L - step) L
    have hab : a < b := by
      dsimp only [a, b]; rcases lt_or_gt_of_ne hstep_ne with hneg | hpos
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
    have hord : ∀ t ∈ Set.Ioo a b, (L - step < t ∧ t < L) ∨ (L < t ∧ t < L - step) := by
      intro t ht; rcases lt_or_gt_of_ne hstep_ne with hneg | hpos
      · have ha : a = L := min_eq_right (by linarith)
        have hb : b = L - step := max_eq_left (by linarith)
        exact Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · have ha : a = L - step := min_eq_left (by linarith)
        have hb : b = L := max_eq_right (by linarith)
        exact Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let D : ℝ → ℕ → ℝ := fun t ↦ evenChainLogRatio y₁ y₂ c₁ w m t
    let γ : ℝ → ℕ → ℝ := fun t ↦
      if t ∈ Set.Ioo a b then cutpointFromLogRatio y₁ y₂ v (D t) else fun j ↦ (j : ℝ)
    have hmain : ∀ t ∈ Set.Ioo a b,
        IsOrderedCutpoints (2 * m) (γ t) ∧
          (∀ j ≤ 2 * m, cutpointLogRatio y₁ y₂ v (2 * m) (γ t) j = D t j) ∧
          ∀ (hγ : IsOrderedCutpoints (2 * m) (γ t)),
            ∀ x ∈ Finset.Icc 1 (2 * m), ∀ y ∈ E.support,
              (reconstructedForwardModel hs2 E y₁ w hw (γ t) v).jointDist x y =
                (reconstructedReverseModel hs2 E y₁ w hw (γ t) hγ v hv).jointDist x y := by
      intro t ht
      have hpair := reconstructed_pair_of_arithChain (2 * m) (v := v) (d₁ := t) hs2
        hsupp hy hT hlink hw (evenChainLogRatio_two_mul_self y₁ y₂ c₁ w m t) (hord t ht)
      dsimp only [γ]; split_ifs; exact ⟨hpair.1, hpair.2.2.1, fun hγ ↦ hpair.2.2.2 hγ hv⟩
    have hγ_ord : ∀ t : ℝ, IsOrderedCutpoints (2 * m) (γ t) := fun t ↦ by
      by_cases ht : t ∈ Set.Ioo a b
      · exact (hmain t ht).1
      · dsimp only [γ]; split_ifs; exact ⟨hs2, fun i _ j _ hij ↦ Nat.cast_lt.mpr hij⟩
    let Mfwd : ℝ → ForwardBivarModel (2 * m) E :=
      fun t ↦ reconstructedForwardModel hs2 E y₁ w hw (γ t) v
    let Mrev : ℝ → ReverseBivarModel (2 * m) E.support E.domMeasure :=
      fun t ↦ reconstructedReverseModel hs2 E y₁ w hw (γ t) (hγ_ord t) v hv
    refine ⟨a, b, hab, Mfwd, Mrev, ?_, fun t ht ↦ ⟨rfl, (hmain t ht).2.2 (hγ_ord t)⟩⟩
    intro t₁ ht₁ t₂ ht₂ heq
    have hcut_eq : γ t₁ = γ t₂ := congrArg ReverseBivarModel.cutpoints ((Prod.ext_iff.mp heq).2)
    have h1 : cutpointLogRatio y₁ y₂ v (2 * m) (γ t₁) 1 = t₁ := by
      rw [(hmain t₁ ht₁).2.1 1 (by omega)]; exact arithChainLogRatio_one _ _ _
    have h2 : cutpointLogRatio y₁ y₂ v (2 * m) (γ t₂) 1 = t₂ := by
      rw [(hmain t₂ ht₂).2.1 1 (by omega)]; exact arithChainLogRatio_one _ _ _
    rw [← h1, ← h2, hcut_eq]
  · have hm : 1 ≤ m := by omega
    have hs2 : 2 ≤ 2 * m + 1 := by omega
    let v0 : ℝ := (m : ℝ) * (w * c₁); let v1 : ℝ := ((m : ℝ) + 1) * (w * c₁)
    let a : ℝ := min v0 v1; let b : ℝ := max v0 v1
    have hab : a < b := by
      dsimp only [a, b, v0, v1]; rcases lt_or_gt_of_ne hwc1_ne with hneg | hpos
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
    have hord : ∀ t ∈ Set.Ioo a b,
        (t * (y₂ - y₁) - step < (m : ℝ) * step ∧ (m : ℝ) * step < t * (y₂ - y₁)) ∨
          (t * (y₂ - y₁) < (m : ℝ) * step ∧ (m : ℝ) * step < t * (y₂ - y₁) - step) := by
      intro t ht; rcases lt_or_gt_of_ne hwc1_ne with hneg | hpos
      · have ha : a = v1 := min_eq_right (by dsimp only [v0, v1]; linarith)
        have hb : b = v0 := max_eq_left (by dsimp only [v0, v1]; linarith)
        have ht1 : ((m : ℝ) + 1) * (w * c₁) < t := by linarith [ht.1]
        have ht2 : t < (m : ℝ) * (w * c₁) := by linarith [ht.2]
        dsimp only [step]
        exact Or.inr ⟨by nlinarith [mul_lt_mul_of_pos_right ht2 hΔy],
          by nlinarith [mul_lt_mul_of_pos_right ht1 hΔy]⟩
      · have ha : a = v0 := min_eq_left (by dsimp only [v0, v1]; linarith)
        have hb : b = v1 := max_eq_right (by dsimp only [v0, v1]; linarith)
        have ht1 : (m : ℝ) * (w * c₁) < t := by linarith [ht.1]
        have ht2 : t < ((m : ℝ) + 1) * (w * c₁) := by linarith [ht.2]
        dsimp only [step]
        exact Or.inl ⟨by nlinarith [mul_lt_mul_of_pos_right ht2 hΔy],
          by nlinarith [mul_lt_mul_of_pos_right ht1 hΔy]⟩
    let D : ℝ → ℕ → ℝ := fun t ↦ oddChainLogRatio y₁ y₂ c₁ w m t
    let vParam : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioo a b then t else w * c₁
    let γ : ℝ → ℕ → ℝ := fun t ↦
      if t ∈ Set.Ioo a b then cutpointFromLogRatio y₁ y₂ t (D t) else fun j ↦ (j : ℝ)
    have hmain : ∀ t ∈ Set.Ioo a b,
        IsOrderedCutpoints (2 * m + 1) (γ t) ∧ vParam t ≠ 0 ∧
          ∀ (hγ : IsOrderedCutpoints (2 * m + 1) (γ t)) (hv : vParam t ≠ 0),
            ∀ x ∈ Finset.Icc 1 (2 * m + 1), ∀ y ∈ E.support,
              (reconstructedForwardModel hs2 E y₁ w hw (γ t) (vParam t)).jointDist x y =
                (reconstructedReverseModel hs2 E y₁ w hw (γ t) hγ (vParam t) hv).jointDist
                  x y := by
      intro t ht
      have hpair := reconstructed_pair_of_arithChain (2 * m + 1) (v := t)
        (d₁ := (m : ℝ) * step) hs2 hsupp hy hT hlink hw
        (oddChainLogRatio_two_mul_add_one_self y₁ y₂ c₁ w m t) (hord t ht)
      dsimp only [γ, vParam]; split_ifs; exact ⟨hpair.1, hpair.2.1, hpair.2.2.2⟩
    have hγ_ord : ∀ t : ℝ, IsOrderedCutpoints (2 * m + 1) (γ t) := fun t ↦ by
      by_cases ht : t ∈ Set.Ioo a b
      · exact (hmain t ht).1
      · dsimp only [γ]; split_ifs; exact ⟨hs2, fun i _ j _ hij ↦ Nat.cast_lt.mpr hij⟩
    have hv_ne : ∀ t : ℝ, vParam t ≠ 0 := fun t ↦ by
      by_cases ht : t ∈ Set.Ioo a b
      · exact (hmain t ht).2.1
      · dsimp only [vParam]; split_ifs; exact hwc1_ne
    let Mfwd : ℝ → ForwardBivarModel (2 * m + 1) E :=
      fun t ↦ reconstructedForwardModel hs2 E y₁ w hw (γ t) (vParam t)
    let Mrev : ℝ → ReverseBivarModel (2 * m + 1) E.support E.domMeasure :=
      fun t ↦ reconstructedReverseModel hs2 E y₁ w hw (γ t) (hγ_ord t) (vParam t) (hv_ne t)
    refine ⟨a, b, hab, Mfwd, Mrev, ?_, fun t ht ↦ ⟨rfl, (hmain t ht).2.2 (hγ_ord t) (hv_ne t)⟩⟩
    intro t₁ ht₁ t₂ ht₂ heq
    have hw_eq : vParam t₁ = vParam t₂ :=
      congrArg ReverseBivarModel.weight ((Prod.ext_iff.mp heq).2)
    dsimp only [vParam] at hw_eq; split_ifs at hw_eq; exact hw_eq

/-- Two-parameter family of distributionally coinciding bivariate models on a two-point support: on
the nonempty open two-dimensional parameter domain
$S = \{(w, \lambda) \in \mathbb{R}^2 : w \ne 0 \land \lambda \in (0, 1)\}$, there exists an
injective two-parameter family `(w, λ) ↦ (Mfwd (w, λ), Mrev (w, λ))` of forward and normalized
reverse models with `(Mfwd (w, λ)).weight = w` inducing identical joint distributions on
$\{1, \dots, s\} \times E.\mathrm{support}$. -/
theorem exists_two_param_family_coincident_models_of_two_point_support
    {s : ℕ} {E : OneParamExpFamily} {y₁ y₂ c₁ c₀ : ℝ}
    (hs : 3 ≤ s) (hsupp : E.support = {y₁, y₂}) (hy : y₁ < y₂)
    (hc₁ : c₁ ≠ 0) (hT : ∀ y ∈ E.support, E.suffStat y = c₁ * y + c₀) (hlink : E.link = id) :
    let S : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∧ p.2 ∈ Set.Ioo 0 1}
    IsOpen S ∧ S.Nonempty ∧
      ∃ (Mfwd : ℝ × ℝ → ForwardBivarModel s E)
        (Mrev : ℝ × ℝ → ReverseBivarModel s E.support E.domMeasure),
        Set.InjOn (fun p ↦ (Mfwd p, Mrev p)) S ∧
        ∀ p ∈ S, (Mfwd p).weight = p.1 ∧
          ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ E.support,
            (Mfwd p).jointDist x y = (Mrev p).jointDist x y := by
  classical
  intro S
  have hopen : IsOpen S :=
    (isOpen_ne.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)
  have hne : S.Nonempty := ⟨(1, 1 / 2), one_ne_zero, by norm_num⟩
  have hslice := fun (w : {w : ℝ // w ≠ 0}) ↦
    exists_continuum_coincident_models_of_two_point_support hs hsupp hy hc₁ hT hlink w.1 w.2
  choose a b hab MfwdSlice MrevSlice hinjSlice hcoinSlice using hslice
  obtain ⟨a₁, b₁, hab₁, Mfwd₁, Mrev₁, _, _⟩ :=
    exists_continuum_coincident_models_of_two_point_support hs hsupp hy hc₁ hT hlink 1 one_ne_zero
  let φ : (w : {w : ℝ // w ≠ 0}) → ℝ → ℝ := fun w t ↦ (1 - t) * a w + t * b w
  have hφ_mem : ∀ (w : {w : ℝ // w ≠ 0}) {t : ℝ}, t ∈ Set.Ioo 0 1 →
      φ w t ∈ Set.Ioo (a w) (b w) := by
    intro w t ht
    dsimp only [φ]
    exact ⟨by nlinarith [hab w, ht.1, ht.2], by nlinarith [hab w, ht.1, ht.2]⟩
  let Mfwd : ℝ × ℝ → ForwardBivarModel s E := fun p ↦
    if hw : p.1 ≠ 0 then MfwdSlice ⟨p.1, hw⟩ (φ ⟨p.1, hw⟩ p.2) else Mfwd₁ ((a₁ + b₁) / 2)
  let Mrev : ℝ × ℝ → ReverseBivarModel s E.support E.domMeasure := fun p ↦
    if hw : p.1 ≠ 0 then MrevSlice ⟨p.1, hw⟩ (φ ⟨p.1, hw⟩ p.2) else Mrev₁ ((a₁ + b₁) / 2)
  refine ⟨hopen, hne, Mfwd, Mrev, ?_, ?_⟩
  · rintro ⟨w₁, t₁⟩ ⟨hw₁, ht₁⟩ ⟨w₂, t₂⟩ ⟨hw₂, ht₂⟩ heq
    dsimp only at hw₁ ht₁ hw₂ ht₂
    have hw_eq : w₁ = w₂ := by
      have hwt : (Mfwd (w₁, t₁)).weight = (Mfwd (w₂, t₂)).weight :=
        congrArg ForwardBivarModel.weight ((Prod.ext_iff.mp heq).1)
      have h1 : (Mfwd (w₁, t₁)).weight = w₁ := by
        dsimp only [Mfwd]; split_ifs
        exact (hcoinSlice ⟨w₁, hw₁⟩ _ (hφ_mem ⟨w₁, hw₁⟩ ht₁)).1
      have h2 : (Mfwd (w₂, t₂)).weight = w₂ := by
        dsimp only [Mfwd]; split_ifs
        exact (hcoinSlice ⟨w₂, hw₂⟩ _ (hφ_mem ⟨w₂, hw₂⟩ ht₂)).1
      exact h1.symm.trans (hwt.trans h2)
    subst hw_eq
    have hpair_eq :
        (MfwdSlice ⟨w₁, hw₁⟩ (φ ⟨w₁, hw₁⟩ t₁), MrevSlice ⟨w₁, hw₁⟩ (φ ⟨w₁, hw₁⟩ t₁)) =
          (MfwdSlice ⟨w₁, hw₁⟩ (φ ⟨w₁, hw₁⟩ t₂), MrevSlice ⟨w₁, hw₁⟩ (φ ⟨w₁, hw₁⟩ t₂)) := by
      dsimp only [Mfwd, Mrev] at heq
      split_ifs at heq
      exact heq
    have hφ_eq := hinjSlice ⟨w₁, hw₁⟩ (hφ_mem ⟨w₁, hw₁⟩ ht₁) (hφ_mem ⟨w₁, hw₁⟩ ht₂) hpair_eq
    dsimp only [φ] at hφ_eq
    have ht_eq : t₁ = t₂ := by nlinarith [hab ⟨w₁, hw₁⟩, hφ_eq]
    exact Prod.ext rfl ht_eq
  · rintro ⟨w, t⟩ ⟨hw, ht⟩
    dsimp only at hw ht
    dsimp only [Mfwd, Mrev]
    split_ifs
    exact hcoinSlice ⟨w, hw⟩ (φ ⟨w, hw⟩ t) (hφ_mem ⟨w, hw⟩ ht)

/-- Non-identifiability converse on a two-point support: when $s \ge 3$,
$E.\mathrm{support} = \{y_1, y_2\}$ with $y_1 < y_2$, the sufficient statistic is affine on
$E.\mathrm{support}$ ($T(y) = c_1 y + c_0$ with $c_1 \ne 0$), and $\eta = \mathrm{id}$,
`forwardModelSet s E` and `reverseModelSet s E.support E.domMeasure` are not distributionally
identifiable. -/
theorem not_isBivarIdentifiable_of_two_point_support {s : ℕ} {E : OneParamExpFamily}
    {y₁ y₂ c₁ c₀ : ℝ} (hs : 3 ≤ s) (hsupp : E.support = {y₁, y₂}) (hy : y₁ < y₂)
    (hc₁ : c₁ ≠ 0) (hT : ∀ y ∈ E.support, E.suffStat y = c₁ * y + c₀) (hlink : E.link = id) :
    ¬ IsBivarIdentifiable s E.support (forwardModelSet s E)
        (reverseModelSet s E.support E.domMeasure) := by
  obtain ⟨a, b, hab, Mfwd, Mrev, _, hcoin⟩ :=
    exists_continuum_coincident_models_of_two_point_support hs hsupp hy hc₁ hT hlink 1 one_ne_zero
  let t : ℝ := (a + b) / 2
  have ht : t ∈ Set.Ioo a b := ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
  intro hid
  exact hid (Mfwd t).jointDist (Mfwd t).jointDist_mem_forwardModelSet
    (Mrev t).jointDist (Mrev t).jointDist_mem_reverseModelSet (hcoin t ht).2

/-- Since every minimal sufficient statistic of a `OneParamExpFamily` is automatically affine on a
two-point support, the edge direction between an $s$-category ordered-logit node ($s \ge 3$) and a
two-point exponential-family node ($E.\mathrm{support} = \{y_1, y_2\}$ with $y_1 < y_2$) under the
canonical link $\eta = \mathrm{id}$ is never distributionally identifiable. -/
theorem not_isBivarIdentifiable_of_support_eq_pair {s : ℕ} {E : OneParamExpFamily}
    {y₁ y₂ : ℝ} (hs : 3 ≤ s) (hsupp : E.support = {y₁, y₂}) (hy : y₁ < y₂) (hlink : E.link = id) :
    ¬ IsBivarIdentifiable s E.support (forwardModelSet s E)
        (reverseModelSet s E.support E.domMeasure) := by
  obtain ⟨c₁, c₀, hc₁, hT⟩ := E.isAffineOn_of_support_eq_pair hsupp
  exact not_isBivarIdentifiable_of_two_point_support hs hsupp hy hc₁ hT hlink

end TwoPointSupportConverse

end Papers.arxiv_2609_17942
