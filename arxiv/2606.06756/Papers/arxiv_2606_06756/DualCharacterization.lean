module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya,
   Xuemei Liu, "A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator",
   arXiv:2606.06756, https://arxiv.org/abs/2606.06756. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06756.Problem
public import Papers.arxiv_2606_06756.Subdifferential
public import Papers.arxiv_2606_06756.Partition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Control Cases and Sign Characterization (Table 2 & Theorem 3.1)

Formalization of Table 2 and Theorem 3.1 (along with Step 0--Step 2 of its Appendix proof) of
Regina S. Burachik, C. Yalçın Kaya, and Xuemei Liu,
*A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator*,
`arXiv:2606.06756`.

## Main declarations

* `caseSign`, `caseSlope`, `caseIntercept`, `caseControl`, `caseDual`, `caseZTraj`,
  `diH_caseControl`: closed-form sign vectors, affine control coefficients, controls, dual
  functions (Table 2), and constraint residual formulas (Table 6) across Cases 1--9.
* `existsUnique_caseSign_diMinimizer`, `caseSign_eq_imp_control_vset_dual`,
  `diMinimizer_eq_of_mem_VSet`, `caseSign_diMinimizer_iff_mem_VSet_and_dual`,
  `caseSign_diMinimizer_iff_mem_VSet`, `case9_tfae`, `IsNonSwitching`,
  `case_equiv_of_isNonSwitching`: Theorem 3.1 (`\\label{th:dualCarUnconstrIFF}`).

## Source correspondence

* Table 2 (`\\label{table:thm_9cases}`): `caseSign`, `caseSlope`, `caseIntercept`, `caseControl`,
  `caseDual`.
* Theorem 3.1 (`\\label{th:dualCarUnconstrIFF}`) and Appendix Step 0--Step 2:
  `existsUnique_caseSign_diMinimizer`, `caseSign_eq_imp_control_vset_dual`,
  `diMinimizer_eq_of_mem_VSet`, `caseSign_diMinimizer_iff_mem_VSet_and_dual`, `case9_tfae`,
  `case_equiv_of_isNonSwitching`.

## Formalization Notes

* Table 2, Case 4 (`PDP_DI.tex:594`): prints $u_c^{(4)}(t) = c t + 2 c$, whereas Appendix line
  1652 derives $u_c^{(4)}(t) = -c t + 2 c$; `caseSlope 3` and `caseControl 3` use slope $-c$
  (counterexample in `Errata.lean`).
* Theorem 3.1 Step 2 (`PDP_DI.tex:578, 1910--1915`): $(iA) \\leftrightarrow (iC)$ holds for all
  $c > 0$ and $(9A) \\leftrightarrow (9B) \\leftrightarrow (9C)$ holds unconditionally, whereas
  $(iB) \\to (iA)$ for $i \\in \\{1, \\dots, 8\\}$ requires `IsNonSwitching` (counterexample in
  `Errata.lean`).
-/

public section

namespace Papers.arxiv_2606_06756

private lemma fin9_cases {P : Fin 9 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (i : Fin 9) : P i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
    rcases i with ⟨n, hn⟩
    rcases (by omega :
        n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fin.ext_iff] <;> decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ### 1. Table 2 (`table:thm_9cases`) and Table 6 (`table:z1z2parametricP1`) formulas -/

/-- Sign pair $(\mathrm{sign}(h_1(u_c)), \mathrm{sign}(h_2(u_c)))$ in column `(A)` of Table 2
(`0`-indexed via `Fin 9` for Cases 1--9). -/
def caseSign : Fin 9 → ℝ × ℝ
  | 0 => (1, 1) | 1 => (1, -1) | 2 => (-1, 1) | 3 => (-1, -1)
  | 4 => (0, 1) | 5 => (0, -1) | 6 => (1, 0) | 7 => (-1, 0) | 8 => (0, 0)

/-- Slope $a^{(i)}$ of the affine control $u_c^{(i)}(t) = a^{(i)} t + b^{(i)}$ in Table 2
(with Case 4 repaired to $-c$ matching Appendix line 1652). -/
noncomputable def caseSlope : Fin 9 → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, c => c
  | 1, _, _, c => c
  | 2, _, _, c => -c
  | 3, _, _, c => -c
  | 4, r₁, _, c => (-3 * c + 6 * r₁) / 2
  | 5, r₁, _, c => (3 * c + 6 * r₁) / 2
  | 6, _, _, c => c
  | 7, _, _, c => -c
  | 8, r₁, r₂, _ => 12 * r₁ - 6 * r₂

/-- Intercept $b^{(i)}$ of the affine control $u_c^{(i)}(t) = a^{(i)} t + b^{(i)}$ in Table 2. -/
noncomputable def caseIntercept : Fin 9 → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, c => -2 * c
  | 1, _, _, _ => 0
  | 2, _, _, _ => 0
  | 3, _, _, c => 2 * c
  | 4, r₁, _, c => (c - 6 * r₁) / 2
  | 5, r₁, _, c => -(c + 6 * r₁) / 2
  | 6, _, r₂, c => -(c + 2 * r₂) / 2
  | 7, _, r₂, c => (c - 2 * r₂) / 2
  | 8, r₁, r₂, _ => -6 * r₁ + 2 * r₂

/-- Minimizer candidate $u_c^{(i)} \in L^2([0, 1]; \mathbb{R})$ in column `(B)` of Table 2. -/
noncomputable def caseControl (i : Fin 9) (r₁ r₂ c : ℝ) : L2Unit :=
  affineL2 (caseSlope i r₁ r₂ c) (caseIntercept i r₁ r₂ c)

/-- Definitional formula for `caseControl`. -/
theorem caseControl_def (i : Fin 9) (r₁ r₂ c : ℝ) :
    caseControl i r₁ r₂ c = affineL2 (caseSlope i r₁ r₂ c) (caseIntercept i r₁ r₂ c) := by rfl

/-- Closed-form dual function $q^{(i)}(c)$ in column `(C)` of Table 2.
-/
noncomputable def caseDual : Fin 9 → ℝ → ℝ → ℝ → ℝ
  | 0, r₁, r₂, c => -(7 / 6 : ℝ) * c ^ 2 + (r₁ + r₂) * c
  | 1, r₁, r₂, c => -(1 / 6 : ℝ) * c ^ 2 + (r₁ - r₂) * c
  | 2, r₁, r₂, c => -(1 / 6 : ℝ) * c ^ 2 + (-r₁ + r₂) * c
  | 3, r₁, r₂, c => -(7 / 6 : ℝ) * c ^ 2 - (r₁ + r₂) * c
  | 4, r₁, r₂, c => -(1 / 8 : ℝ) * c ^ 2 + (-(3 / 2 : ℝ) * r₁ + r₂) * c + (3 / 2 : ℝ) * r₁ ^ 2
  | 5, r₁, r₂, c => -(1 / 8 : ℝ) * c ^ 2 + ((3 / 2 : ℝ) * r₁ - r₂) * c + (3 / 2 : ℝ) * r₁ ^ 2
  | 6, r₁, r₂, c => -(1 / 24 : ℝ) * c ^ 2 + (r₁ - (1 / 2 : ℝ) * r₂) * c + (1 / 2 : ℝ) * r₂ ^ 2
  | 7, r₁, r₂, c => -(1 / 24 : ℝ) * c ^ 2 + ((1 / 2 : ℝ) * r₂ - r₁) * c + (1 / 2 : ℝ) * r₂ ^ 2
  | 8, r₁, r₂, _ => 6 * r₁ ^ 2 - 6 * r₁ * r₂ + 2 * r₂ ^ 2

/-- Parametric constraint residual pair $(z_1^{(i)}(c), z_2^{(i)}(c))$ from Table 6. -/
noncomputable def caseZTraj : Fin 9 → ℝ → ℝ → ℝ → ℝ × ℝ
  | 0, r₁, r₂, c => (-(5 / 6 : ℝ) * c + r₁, -(3 / 2 : ℝ) * c + r₂)
  | 1, r₁, r₂, c => ((1 / 6 : ℝ) * c + r₁, (1 / 2 : ℝ) * c + r₂)
  | 2, r₁, r₂, c => (-(1 / 6 : ℝ) * c + r₁, -(1 / 2 : ℝ) * c + r₂)
  | 3, r₁, r₂, c => ((5 / 6 : ℝ) * c + r₁, (3 / 2 : ℝ) * c + r₂)
  | 4, r₁, r₂, c => (0, -(1 / 4 : ℝ) * c - (3 / 2 : ℝ) * r₁ + r₂)
  | 5, r₁, r₂, c => (0, (1 / 4 : ℝ) * c - (3 / 2 : ℝ) * r₁ + r₂)
  | 6, r₁, r₂, c => (-(1 / 12 : ℝ) * c + r₁ - (1 / 2 : ℝ) * r₂, 0)
  | 7, r₁, r₂, c => ((1 / 12 : ℝ) * c + r₁ - (1 / 2 : ℝ) * r₂, 0)
  | 8, _, _, _ => (0, 0)

/-- Case 9 control `caseControl 8 r₁ r₂ c` coincides with `optControlL2 r₁ r₂`. -/
@[simp]
theorem caseControl_eight (r₁ r₂ c : ℝ) : caseControl 8 r₁ r₂ c = optControlL2 r₁ r₂ := by
  rw [caseControl_def, optControlL2_def, caseSlope, caseIntercept]

/-- Case 9 dual value `caseDual 8 r₁ r₂ c` coincides with `diMinVal r₁ r₂`. -/
@[simp]
theorem caseDual_eight (r₁ r₂ c : ℝ) : caseDual 8 r₁ r₂ c = diMinVal r₁ r₂ := by
  rw [diMinVal_def, caseDual]

@[simp] theorem caseSign_zero : caseSign 0 = (1, 1) := by rfl
@[simp] theorem caseSign_one : caseSign 1 = (1, -1) := by rfl
@[simp] theorem caseSign_two : caseSign 2 = (-1, 1) := by rfl
@[simp] theorem caseSign_three : caseSign 3 = (-1, -1) := by rfl
@[simp] theorem caseSign_four : caseSign 4 = (0, 1) := by rfl
@[simp] theorem caseSign_five : caseSign 5 = (0, -1) := by rfl
@[simp] theorem caseSign_six : caseSign 6 = (1, 0) := by rfl
@[simp] theorem caseSign_seven : caseSign 7 = (-1, 0) := by rfl
@[simp] theorem caseSign_eight : caseSign 8 = (0, 0) := by rfl

@[simp] theorem caseSlope_zero (r₁ r₂ c : ℝ) : caseSlope 0 r₁ r₂ c = c := by rfl
@[simp] theorem caseSlope_one (r₁ r₂ c : ℝ) : caseSlope 1 r₁ r₂ c = c := by rfl
@[simp] theorem caseSlope_two (r₁ r₂ c : ℝ) : caseSlope 2 r₁ r₂ c = -c := by rfl
@[simp] theorem caseSlope_three (r₁ r₂ c : ℝ) : caseSlope 3 r₁ r₂ c = -c := by rfl
@[simp] theorem caseSlope_four (r₁ r₂ c : ℝ) :
    caseSlope 4 r₁ r₂ c = (-3 * c + 6 * r₁) / 2 := by rfl
@[simp] theorem caseSlope_five (r₁ r₂ c : ℝ) :
    caseSlope 5 r₁ r₂ c = (3 * c + 6 * r₁) / 2 := by rfl
@[simp] theorem caseSlope_six (r₁ r₂ c : ℝ) : caseSlope 6 r₁ r₂ c = c := by rfl
@[simp] theorem caseSlope_seven (r₁ r₂ c : ℝ) : caseSlope 7 r₁ r₂ c = -c := by rfl
@[simp] theorem caseSlope_eight (r₁ r₂ c : ℝ) :
    caseSlope 8 r₁ r₂ c = 12 * r₁ - 6 * r₂ := by rfl

@[simp] theorem caseIntercept_zero (r₁ r₂ c : ℝ) : caseIntercept 0 r₁ r₂ c = -2 * c := by rfl
@[simp] theorem caseIntercept_one (r₁ r₂ c : ℝ) : caseIntercept 1 r₁ r₂ c = 0 := by rfl
@[simp] theorem caseIntercept_two (r₁ r₂ c : ℝ) : caseIntercept 2 r₁ r₂ c = 0 := by rfl
@[simp] theorem caseIntercept_three (r₁ r₂ c : ℝ) : caseIntercept 3 r₁ r₂ c = 2 * c := by rfl
@[simp] theorem caseIntercept_four (r₁ r₂ c : ℝ) :
    caseIntercept 4 r₁ r₂ c = (c - 6 * r₁) / 2 := by rfl
@[simp] theorem caseIntercept_five (r₁ r₂ c : ℝ) :
    caseIntercept 5 r₁ r₂ c = -(c + 6 * r₁) / 2 := by rfl
@[simp] theorem caseIntercept_six (r₁ r₂ c : ℝ) :
    caseIntercept 6 r₁ r₂ c = -(c + 2 * r₂) / 2 := by rfl
@[simp] theorem caseIntercept_seven (r₁ r₂ c : ℝ) :
    caseIntercept 7 r₁ r₂ c = (c - 2 * r₂) / 2 := by rfl
@[simp] theorem caseIntercept_eight (r₁ r₂ c : ℝ) :
    caseIntercept 8 r₁ r₂ c = -6 * r₁ + 2 * r₂ := by rfl

@[simp] theorem caseDual_zero (r₁ r₂ c : ℝ) :
    caseDual 0 r₁ r₂ c = -(7 / 6 : ℝ) * c ^ 2 + (r₁ + r₂) * c := by rfl
@[simp] theorem caseDual_one (r₁ r₂ c : ℝ) :
    caseDual 1 r₁ r₂ c = -(1 / 6 : ℝ) * c ^ 2 + (r₁ - r₂) * c := by rfl
@[simp] theorem caseDual_two (r₁ r₂ c : ℝ) :
    caseDual 2 r₁ r₂ c = -(1 / 6 : ℝ) * c ^ 2 + (-r₁ + r₂) * c := by rfl
@[simp] theorem caseDual_three (r₁ r₂ c : ℝ) :
    caseDual 3 r₁ r₂ c = -(7 / 6 : ℝ) * c ^ 2 - (r₁ + r₂) * c := by rfl
@[simp] theorem caseDual_four (r₁ r₂ c : ℝ) :
    caseDual 4 r₁ r₂ c =
      -(1 / 8 : ℝ) * c ^ 2 + (-(3 / 2 : ℝ) * r₁ + r₂) * c + (3 / 2 : ℝ) * r₁ ^ 2 := by rfl
@[simp] theorem caseDual_five (r₁ r₂ c : ℝ) :
    caseDual 5 r₁ r₂ c =
      -(1 / 8 : ℝ) * c ^ 2 + ((3 / 2 : ℝ) * r₁ - r₂) * c + (3 / 2 : ℝ) * r₁ ^ 2 := by rfl
@[simp] theorem caseDual_six (r₁ r₂ c : ℝ) :
    caseDual 6 r₁ r₂ c =
      -(1 / 24 : ℝ) * c ^ 2 + (r₁ - (1 / 2 : ℝ) * r₂) * c + (1 / 2 : ℝ) * r₂ ^ 2 := by rfl
@[simp] theorem caseDual_seven (r₁ r₂ c : ℝ) :
    caseDual 7 r₁ r₂ c =
      -(1 / 24 : ℝ) * c ^ 2 + ((1 / 2 : ℝ) * r₂ - r₁) * c + (1 / 2 : ℝ) * r₂ ^ 2 := by rfl

@[simp] theorem caseZTraj_zero (r₁ r₂ c : ℝ) :
    caseZTraj 0 r₁ r₂ c = (-(5 / 6 : ℝ) * c + r₁, -(3 / 2 : ℝ) * c + r₂) := by rfl
@[simp] theorem caseZTraj_one (r₁ r₂ c : ℝ) :
    caseZTraj 1 r₁ r₂ c = ((1 / 6 : ℝ) * c + r₁, (1 / 2 : ℝ) * c + r₂) := by rfl
@[simp] theorem caseZTraj_two (r₁ r₂ c : ℝ) :
    caseZTraj 2 r₁ r₂ c = (-(1 / 6 : ℝ) * c + r₁, -(1 / 2 : ℝ) * c + r₂) := by rfl
@[simp] theorem caseZTraj_three (r₁ r₂ c : ℝ) :
    caseZTraj 3 r₁ r₂ c = ((5 / 6 : ℝ) * c + r₁, (3 / 2 : ℝ) * c + r₂) := by rfl
@[simp] theorem caseZTraj_four (r₁ r₂ c : ℝ) :
    caseZTraj 4 r₁ r₂ c = (0, -(1 / 4 : ℝ) * c - (3 / 2 : ℝ) * r₁ + r₂) := by rfl
@[simp] theorem caseZTraj_five (r₁ r₂ c : ℝ) :
    caseZTraj 5 r₁ r₂ c = (0, (1 / 4 : ℝ) * c - (3 / 2 : ℝ) * r₁ + r₂) := by rfl
@[simp] theorem caseZTraj_six (r₁ r₂ c : ℝ) :
    caseZTraj 6 r₁ r₂ c = (-(1 / 12 : ℝ) * c + r₁ - (1 / 2 : ℝ) * r₂, 0) := by rfl
@[simp] theorem caseZTraj_seven (r₁ r₂ c : ℝ) :
    caseZTraj 7 r₁ r₂ c = ((1 / 12 : ℝ) * c + r₁ - (1 / 2 : ℝ) * r₂, 0) := by rfl
@[simp] theorem caseZTraj_eight (r₁ r₂ c : ℝ) : caseZTraj 8 r₁ r₂ c = (0, 0) := by rfl

/-- Exact evaluation of `diH r₁ r₂` on `caseControl i r₁ r₂ c` for all 9 cases. -/
theorem diH_caseControl (i : Fin 9) (r₁ r₂ c : ℝ) :
    diH r₁ r₂ (caseControl i r₁ r₂ c) = caseZTraj i r₁ r₂ c := by
  rw [diH_def, caseControl_def, diH1_affineL2, diH2_affineL2]
  induction i using fin9_cases <;>
    simp only [caseSlope, caseIntercept, caseZTraj, Prod.mk.injEq] <;>
    constructor <;> ring

/-! ### 2. Proof of Theorem 3.1 -/

private lemma signFun_eq_one_iff {x : ℝ} : signFun x = 1 ↔ 0 < x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signFun_of_neg hx]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hx.not_gt⟩
  · rw [signFun_zero]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (lt_irrefl 0)⟩
  · rw [signFun_of_pos hx]; exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩

private lemma signFun_eq_neg_one_iff {x : ℝ} : signFun x = -1 ↔ x < 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signFun_of_neg hx]; exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
  · rw [signFun_zero]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (lt_irrefl 0)⟩
  · rw [signFun_of_pos hx]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hx.not_gt⟩

private lemma signFun_eq_zero_iff {x : ℝ} : signFun x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signFun_of_neg hx]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hx.ne⟩
  · rw [signFun_zero]
  · rw [signFun_of_pos hx]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hx.ne'⟩

/-- Distinct indices `i ≠ j` in `Fin 9` have distinct sign vectors `caseSign i ≠ caseSign j`. -/
theorem caseSign_injective : Function.Injective caseSign := by
  intro i j hij
  induction i using fin9_cases <;> induction j using fin9_cases <;>
    simp only [caseSign, Prod.mk.injEq] at hij <;>
    first | rfl | norm_num at hij

/-- For any real pair `(x, y)`, `(signFun x, signFun y)` matches `caseSign i` for a unique
`i : Fin 9`. -/
theorem existsUnique_caseSign (x y : ℝ) : ∃! i : Fin 9, (signFun x, signFun y) = caseSign i := by
  have hex : ∃ i : Fin 9, (signFun x, signFun y) = caseSign i := by
    rcases lt_trichotomy x 0 with hx | rfl | hx <;>
      rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact ⟨3, by simp [caseSign, hx, hy]⟩
    · exact ⟨7, by simp [caseSign, hx]⟩
    · exact ⟨2, by simp [caseSign, hx, hy]⟩
    · exact ⟨5, by simp [caseSign, hy]⟩
    · exact ⟨8, by simp [caseSign]⟩
    · exact ⟨4, by simp [caseSign, hy]⟩
    · exact ⟨1, by simp [caseSign, hx, hy]⟩
    · exact ⟨6, by simp [caseSign, hx]⟩
    · exact ⟨0, by simp [caseSign, hx, hy]⟩
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, hi, fun j hj ↦ caseSign_injective (hj.symm.trans hi)⟩

/-- First claim of **Theorem 3.1**: for every `(r₁, r₂)` and `c > 0`, one and only one of the nine
sign cases `(iA)` in Table 2 holds at `diMinimizer r₁ r₂ c`. -/
theorem existsUnique_caseSign_diMinimizer (r₁ r₂ c : ℝ) :
    ∃! i : Fin 9,
      (signFun (diH1 r₁ (diMinimizer r₁ r₂ c)), signFun (diH2 r₂ (diMinimizer r₁ r₂ c))) =
        caseSign i :=
  existsUnique_caseSign _ _

private lemma pos_quadrant_mem {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (r₁, r₂) ∈ regionSet .I ∨ (r₁, r₂) ∈ regionSet .II ∨
      (r₁, r₂) ∈ regionSet .III ∨ (r₁, r₂) ∈ regionSet .IX := by
  simp only [mem_regionSet_iff]
  rcases lt_trichotomy r₂ ((9 / 5 : ℝ) * r₁) with h95 | h95 | h95
  · exact Or.inl ⟨hr₁, hr₂, h95⟩
  · exact Or.inr (Or.inr (Or.inr ⟨hr₁, h95⟩))
  · rcases le_or_gt r₂ (3 * r₁) with h3 | h3
    · exact Or.inr (Or.inl ⟨hr₁, hr₂, h95, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hr₁, hr₂, h3⟩))

private lemma neg_quadrant_mem {r₁ r₂ : ℝ} (hr₁ : r₁ < 0) (hr₂ : r₂ < 0) :
    (r₁, r₂) ∈ regionSet .V ∨ (r₁, r₂) ∈ regionSet .VI ∨
      (r₁, r₂) ∈ regionSet .VII ∨ (r₁, r₂) ∈ regionSet .X := by
  simp only [mem_regionSet_iff]
  rcases lt_trichotomy r₂ ((9 / 5 : ℝ) * r₁) with h95 | h95 | h95
  · rcases lt_or_ge r₂ (3 * r₁) with h3 | h3
    · exact Or.inr (Or.inr (Or.inl ⟨hr₁, hr₂, h3⟩))
    · exact Or.inr (Or.inl ⟨hr₁, hr₂, h3, h95⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hr₁, h95⟩))
  · exact Or.inl ⟨hr₁, hr₂, h95⟩

/-- **Theorem 3.1, Step 1** (Appendix lines 1590--1907): for `c > 0`, sign condition `(iA)` implies
control formula `(iB)`, parameter inclusion `(r₁, r₂, c) ∈ VSet i`, and dual formula `(iC)`. -/
theorem caseSign_eq_imp_control_vset_dual {i : Fin 9} {r₁ r₂ c : ℝ} (hc : 0 < c)
    (hs : (signFun (diH1 r₁ (diMinimizer r₁ r₂ c)), signFun (diH2 r₂ (diMinimizer r₁ r₂ c))) =
      caseSign i) :
    diMinimizer r₁ r₂ c = caseControl i r₁ r₂ c ∧
      (r₁, r₂, c) ∈ VSet i ∧
      diDualFun r₁ r₂ c = caseDual i r₁ r₂ c := by
  obtain ⟨α₁, α₂, hα, hu_eq⟩ := exists_isSubgradAlpha_diMinimizer_eq r₁ r₂ hc.le
  rw [isSubgradAlpha_iff] at hα
  have hdual_base : diDualFun r₁ r₂ c =
      diPhi (diMinimizer r₁ r₂ c) +
        c * (|diH1 r₁ (diMinimizer r₁ r₂ c)| + |diH2 r₂ (diMinimizer r₁ r₂ c)|) := by
    rw [diDualFun_eq_diLagrangian_diMinimizer r₁ r₂ hc.le, diLagrangian_apply]
  set u_c := diMinimizer r₁ r₂ c
  rcases hα with ⟨⟨hα1_lo, hα1_hi⟩, ⟨hα2_lo, hα2_hi⟩, hα1_s, hα2_s⟩
  have hcα1_lo : -c ≤ c * α₁ := by nlinarith
  have hcα1_hi : c * α₁ ≤ c := by nlinarith
  have hcα2_lo : -c ≤ c * α₂ := by nlinarith
  have hcα2_hi : c * α₂ ≤ c := by nlinarith
  have hh1_α : diH1 r₁ u_c = (-2 * (c * α₁) - 3 * (c * α₂) + 6 * r₁) / 6 := by
    rw [hu_eq, diH1_affineL2]; ring
  have hh2_α : diH2 r₂ u_c = (-(c * α₁) - 2 * (c * α₂) + 2 * r₂) / 2 := by
    rw [hu_eq, diH2_affineL2]; ring
  induction i using fin9_cases
  · simp only [caseSign, Prod.mk.injEq, signFun_eq_one_iff] at hs
    have h1 : α₁ = 1 := by rw [hα1_s hs.1.ne', signFun_of_pos hs.1]
    have h2 : α₂ = 1 := by rw [hα2_s hs.2.ne', signFun_of_pos hs.2]
    have hctrl : u_c = caseControl 0 r₁ r₂ c := by
      rw [hu_eq, caseControl_def, affineL2_eq_iff, h1, h2]
      simp only [caseSlope, caseIntercept]; constructor <;> ring
    have hz := diH_caseControl 0 r₁ r₂ c; rw [← hctrl, diH_def, caseZTraj, Prod.mk.injEq] at hz
    refine ⟨hctrl, ?_, ?_⟩
    · rw [VSet_zero, mem_V1_iff]
      exact ⟨pos_quadrant_mem (by linarith [hz.1, hs.1]) (by linarith [hz.2, hs.2]),
        hc, lt_min (by linarith [hz.1, hs.1]) (by linarith [hz.2, hs.2])⟩
    · rw [hdual_base, abs_of_pos hs.1, abs_of_pos hs.2, hz.1, hz.2, hctrl, caseControl_def,
        diPhi_affineL2, caseSlope, caseIntercept, caseDual]; ring
  · simp only [caseSign, Prod.mk.injEq, signFun_eq_one_iff, signFun_eq_neg_one_iff] at hs
    have h1 : α₁ = 1 := by rw [hα1_s hs.1.ne', signFun_of_pos hs.1]
    have h2 : α₂ = -1 := by rw [hα2_s hs.2.ne, signFun_of_neg hs.2]
    have hctrl : u_c = caseControl 1 r₁ r₂ c := by
      rw [hu_eq, caseControl_def, affineL2_eq_iff, h1, h2]
      simp only [caseSlope, caseIntercept]; constructor <;> ring
    have hz := diH_caseControl 1 r₁ r₂ c; rw [← hctrl, diH_def, caseZTraj, Prod.mk.injEq] at hz
    refine ⟨hctrl, ?_, ?_⟩
    · rw [VSet_one, mem_V2_iff]; simp only [mem_regionSet_iff]; refine ⟨hc, ?_⟩
      rcases lt_or_ge r₁ 0 with hr₁ | hr₁
      · exact Or.inl ⟨⟨hr₁, by linarith [hz.2, hs.2], by linarith [hz.1, hz.2, hs.1, hs.2]⟩,
          by linarith [hz.1, hs.1], by linarith [hz.2, hs.2]⟩
      · exact Or.inr ⟨⟨hr₁, by linarith [hz.2, hs.2]⟩, hc, by linarith [hz.2, hs.2]⟩
    · rw [hdual_base, abs_of_pos hs.1, abs_of_neg hs.2, hz.1, hz.2, hctrl, caseControl_def,
        diPhi_affineL2, caseSlope, caseIntercept, caseDual]; ring
  · simp only [caseSign, Prod.mk.injEq, signFun_eq_neg_one_iff, signFun_eq_one_iff] at hs
    have h1 : α₁ = -1 := by rw [hα1_s hs.1.ne, signFun_of_neg hs.1]
    have h2 : α₂ = 1 := by rw [hα2_s hs.2.ne', signFun_of_pos hs.2]
    have hctrl : u_c = caseControl 2 r₁ r₂ c := by
      rw [hu_eq, caseControl_def, affineL2_eq_iff, h1, h2]
      simp only [caseSlope, caseIntercept]; constructor <;> ring
    have hz := diH_caseControl 2 r₁ r₂ c; rw [← hctrl, diH_def, caseZTraj, Prod.mk.injEq] at hz
    refine ⟨hctrl, ?_, ?_⟩
    · rw [VSet_two, mem_V3_iff]; simp only [mem_regionSet_iff]; refine ⟨hc, ?_⟩
      rcases le_or_gt r₁ 0 with hr₁ | hr₁
      · exact Or.inr ⟨⟨hr₁, by linarith [hz.2, hs.2]⟩, hc, by linarith [hz.2, hs.2]⟩
      · exact Or.inl ⟨⟨hr₁, by linarith [hz.2, hs.2], by linarith [hz.1, hz.2, hs.1, hs.2]⟩,
          by linarith [hz.1, hs.1], by linarith [hz.2, hs.2]⟩
    · rw [hdual_base, abs_of_neg hs.1, abs_of_pos hs.2, hz.1, hz.2, hctrl, caseControl_def,
        diPhi_affineL2, caseSlope, caseIntercept, caseDual]; ring
  · simp only [caseSign, Prod.mk.injEq, signFun_eq_neg_one_iff] at hs
    have h1 : α₁ = -1 := by rw [hα1_s hs.1.ne, signFun_of_neg hs.1]
    have h2 : α₂ = -1 := by rw [hα2_s hs.2.ne, signFun_of_neg hs.2]
    have hctrl : u_c = caseControl 3 r₁ r₂ c := by
      rw [hu_eq, caseControl_def, affineL2_eq_iff, h1, h2]
      simp only [caseSlope, caseIntercept]; constructor <;> ring
    have hz := diH_caseControl 3 r₁ r₂ c; rw [← hctrl, diH_def, caseZTraj, Prod.mk.injEq] at hz
    refine ⟨hctrl, ?_, ?_⟩
    · rw [VSet_three, mem_V4_iff]
      exact ⟨neg_quadrant_mem (by linarith [hz.1, hs.1]) (by linarith [hz.2, hs.2]),
        hc, lt_min (by linarith [hz.1, hs.1]) (by linarith [hz.2, hs.2])⟩
    · rw [hdual_base, abs_of_neg hs.1, abs_of_neg hs.2, hz.1, hz.2, hctrl, caseControl_def,
        diPhi_affineL2, caseSlope, caseIntercept, caseDual]; ring
  · simp only [caseSign, Prod.mk.injEq, signFun_eq_zero_iff, signFun_eq_one_iff] at hs
    have hc2 : c * α₂ = c := by rw [hα2_s hs.2.ne', signFun_of_pos hs.2, mul_one]
    have hcα1 : c * α₁ = (-3 * c + 6 * r₁) / 2 := by linarith [hh1_α, hs.1, hc2]
    have hctrl : u_c = caseControl 4 r₁ r₂ c := by
      rw [hu_eq, caseControl_def, affineL2_eq_iff]
      simp only [caseSlope, caseIntercept]; exact ⟨hcα1, by linarith [hcα1, hc2]⟩
    have hz := diH_caseControl 4 r₁ r₂ c; rw [← hctrl, diH_def, caseZTraj, Prod.mk.injEq] at hz
    refine ⟨hctrl, ?_, ?_⟩
    · rw [VSet_four, mem_V5_iff]; simp only [mem_regionSet_iff]; refine ⟨hc, ?_⟩
      rcases le_or_gt r₂ (3 * r₁) with h3 | h3
      · exact Or.inl ⟨⟨by linarith, by linarith [hz.2, hs.2], by linarith [hz.2, hs.2], h3⟩,
          by linarith, by linarith [hz.2, hs.2]⟩
      · exact Or.inr ⟨⟨by linarith, by linarith, h3⟩, by linarith, by linarith⟩
    · rw [hdual_base, hs.1, abs_zero, abs_of_pos hs.2, hz.2, hctrl, caseControl_def,
        diPhi_affineL2, caseSlope, caseIntercept, caseDual]; ring
  · simp only [caseSign, Prod.mk.injEq, signFun_eq_zero_iff, signFun_eq_neg_one_iff] at hs
    have hc2 : c * α₂ = -c := by rw [hα2_s hs.2.ne, signFun_of_neg hs.2]; ring
    have hcα1 : c * α₁ = (3 * c + 6 * r₁) / 2 := by linarith [hh1_α, hs.1, hc2]
    have hctrl : u_c = caseControl 5 r₁ r₂ c := by
      rw [hu_eq, caseControl_def, affineL2_eq_iff]
      simp only [caseSlope, caseIntercept]; exact ⟨hcα1, by linarith [hcα1, hc2]⟩
    have hz := diH_caseControl 5 r₁ r₂ c; rw [← hctrl, diH_def, caseZTraj, Prod.mk.injEq] at hz
    refine ⟨hctrl, ?_, ?_⟩
    · rw [VSet_five, mem_V6_iff]; simp only [mem_regionSet_iff]; refine ⟨hc, ?_⟩
      rcases le_or_gt (3 * r₁) r₂ with h3 | h3
      · exact Or.inl ⟨⟨by linarith, by linarith [hz.2, hs.2], h3, by linarith [hz.2, hs.2]⟩,
          by linarith, by linarith [hz.2, hs.2]⟩
      · exact Or.inr ⟨⟨by linarith, by linarith, h3⟩, by linarith, by linarith⟩
    · rw [hdual_base, hs.1, abs_zero, abs_of_neg hs.2, hz.2, hctrl, caseControl_def,
        diPhi_affineL2, caseSlope, caseIntercept, caseDual]; ring
  · simp only [caseSign, Prod.mk.injEq, signFun_eq_one_iff, signFun_eq_zero_iff] at hs
    have hc1 : c * α₁ = c := by rw [hα1_s hs.1.ne', signFun_of_pos hs.1, mul_one]
    have hcα2 : c * α₂ = (-c + 2 * r₂) / 2 := by linarith [hh2_α, hs.2, hc1]
    have hctrl : u_c = caseControl 6 r₁ r₂ c := by
      rw [hu_eq, caseControl_def, affineL2_eq_iff]
      simp only [caseSlope, caseIntercept]; exact ⟨hc1, by linarith [hcα2, hc1]⟩
    have hz := diH_caseControl 6 r₁ r₂ c; rw [← hctrl, diH_def, caseZTraj, Prod.mk.injEq] at hz
    refine ⟨hctrl, ?_, ?_⟩
    · rw [VSet_six, mem_V7_iff]; simp only [mem_regionSet_iff]; refine ⟨hc, ?_⟩
      rcases lt_trichotomy r₂ 0 with hr₂ | rfl | hr₂
      · refine Or.inl ⟨?_, by linarith, by linarith [hz.1, hs.1]⟩
        rcases lt_or_ge r₁ 0 with hr₁ | hr₁
        · exact Or.inl ⟨hr₁, hr₂, by linarith [hz.1, hs.1]⟩
        · exact Or.inr ⟨hr₁, hr₂⟩
      · exact Or.inr (Or.inr ⟨⟨by linarith [hz.1, hs.1], rfl⟩, hc, by linarith [hz.1, hs.1]⟩)
      · exact Or.inr (Or.inl ⟨⟨by linarith [hz.1, hs.1], hr₂, by linarith [hz.1, hs.1]⟩,
          by linarith, by linarith [hz.1, hs.1]⟩)
    · rw [hdual_base, abs_of_pos hs.1, hs.2, abs_zero, hz.1, hctrl, caseControl_def,
        diPhi_affineL2, caseSlope, caseIntercept, caseDual]; ring
  · simp only [caseSign, Prod.mk.injEq, signFun_eq_neg_one_iff, signFun_eq_zero_iff] at hs
    have hc1 : c * α₁ = -c := by rw [hα1_s hs.1.ne, signFun_of_neg hs.1]; ring
    have hcα2 : c * α₂ = (c + 2 * r₂) / 2 := by linarith [hh2_α, hs.2, hc1]
    have hctrl : u_c = caseControl 7 r₁ r₂ c := by
      rw [hu_eq, caseControl_def, affineL2_eq_iff]
      simp only [caseSlope, caseIntercept]; exact ⟨hc1, by linarith [hcα2, hc1]⟩
    have hz := diH_caseControl 7 r₁ r₂ c; rw [← hctrl, diH_def, caseZTraj, Prod.mk.injEq] at hz
    refine ⟨hctrl, ?_, ?_⟩
    · rw [VSet_seven, mem_V8_iff]; simp only [mem_regionSet_iff]; refine ⟨hc, ?_⟩
      rcases lt_trichotomy r₂ 0 with hr₂ | rfl | hr₂
      · exact Or.inr (Or.inl ⟨⟨by linarith [hz.1, hs.1], hr₂, by linarith [hz.1, hs.1]⟩,
          by linarith, by linarith [hz.1, hs.1]⟩)
      · exact Or.inr (Or.inr ⟨⟨by linarith [hz.1, hs.1], rfl⟩, hc, by linarith [hz.1, hs.1]⟩)
      · refine Or.inl ⟨?_, by linarith, by linarith [hz.1, hs.1]⟩
        rcases le_or_gt r₁ 0 with hr₁ | hr₁
        · exact Or.inr ⟨hr₁, hr₂⟩
        · exact Or.inl ⟨hr₁, hr₂, by linarith [hz.1, hs.1]⟩
    · rw [hdual_base, abs_of_neg hs.1, hs.2, abs_zero, hz.1, hctrl, caseControl_def,
        diPhi_affineL2, caseSlope, caseIntercept, caseDual]; ring
  · simp only [caseSign, Prod.mk.injEq, signFun_eq_zero_iff] at hs
    have hcα1 : c * α₁ = 12 * r₁ - 6 * r₂ := by linarith [hh1_α, hh2_α, hs.1, hs.2]
    have hcα2 : c * α₂ = -6 * r₁ + 4 * r₂ := by linarith [hh1_α, hh2_α, hs.1, hs.2]
    have hctrl : u_c = caseControl 8 r₁ r₂ c := by
      rw [hu_eq, caseControl_def, affineL2_eq_iff]
      simp only [caseSlope, caseIntercept]; exact ⟨hcα1, by linarith [hcα1, hcα2]⟩
    refine ⟨hctrl, ?_, ?_⟩
    · rw [VSet_eight, mem_V9_iff]
      exact ⟨hc, max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
    · rw [hdual_base, hs.1, hs.2, abs_zero, add_zero, mul_zero, add_zero, hctrl,
        caseControl_def, diPhi_affineL2, caseSlope, caseIntercept, caseDual]; ring

/-- **Theorem 3.1**: whenever `(r₁, r₂, c) ∈ VSet i`, `(iA)`, `(iB)`, `(iC)`, and Table 6 all hold
simultaneously. -/
theorem diMinimizer_eq_of_mem_VSet {i : Fin 9} {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ VSet i) :
    (signFun (diH1 r₁ (diMinimizer r₁ r₂ c)), signFun (diH2 r₂ (diMinimizer r₁ r₂ c))) =
      caseSign i ∧
    diMinimizer r₁ r₂ c = caseControl i r₁ r₂ c ∧
    diH r₁ r₂ (diMinimizer r₁ r₂ c) = caseZTraj i r₁ r₂ c ∧
    diDualFun r₁ r₂ c = caseDual i r₁ r₂ c := by
  have hc : 0 < c := VSet_subset_pos hv
  obtain ⟨k, hk, _⟩ := existsUnique_caseSign_diMinimizer r₁ r₂ c
  obtain ⟨hctrl, hvk, hdual⟩ := caseSign_eq_imp_control_vset_dual hc hk
  have hki : k = i := by
    by_contra hne
    exact Set.disjoint_left.mp (VSet_pairwise_disjoint hne) hvk hv
  subst hki
  exact ⟨hk, hctrl, hctrl ▸ diH_caseControl k r₁ r₂ c, hdual⟩

/-- **Theorem 3.1** (`(iA) ↔ (iC)`): for every `c > 0` and every `i : Fin 9`, sign condition
`(iA)` holds if and only if `(r₁, r₂, c) ∈ VSet i ∧ diDualFun r₁ r₂ c = caseDual i r₁ r₂ c`. -/
theorem caseSign_diMinimizer_iff_mem_VSet_and_dual (i : Fin 9) {r₁ r₂ c : ℝ} (hc : 0 < c) :
    (signFun (diH1 r₁ (diMinimizer r₁ r₂ c)), signFun (diH2 r₂ (diMinimizer r₁ r₂ c))) =
      caseSign i ↔
      (r₁, r₂, c) ∈ VSet i ∧ diDualFun r₁ r₂ c = caseDual i r₁ r₂ c := by
  constructor
  · intro hs
    obtain ⟨_, hv, hq⟩ := caseSign_eq_imp_control_vset_dual hc hs
    exact ⟨hv, hq⟩
  · rintro ⟨hv, _⟩
    exact (diMinimizer_eq_of_mem_VSet hv).1

/-- **Theorem 3.1** (`(iA) ↔ VSet`): for `c > 0`, `(iA)` is equivalent to `(r₁, r₂, c) ∈ VSet i`.
-/
theorem caseSign_diMinimizer_iff_mem_VSet (i : Fin 9) {r₁ r₂ c : ℝ} (hc : 0 < c) :
    (signFun (diH1 r₁ (diMinimizer r₁ r₂ c)), signFun (diH2 r₂ (diMinimizer r₁ r₂ c))) =
      caseSign i ↔ (r₁, r₂, c) ∈ VSet i :=
  ⟨fun hs ↦ (caseSign_eq_imp_control_vset_dual hc hs).2.1,
    fun hv ↦ (diMinimizer_eq_of_mem_VSet hv).1⟩

/-- **Theorem 3.1, Case 9** (`i = 8`): unconditional three-way equivalence `(9A) ↔ (9B) ↔ (9C)`
for every `c > 0` and every `(r₁, r₂) ∈ ℝ²`. -/
theorem case9_tfae {r₁ r₂ c : ℝ} (hc : 0 < c) :
    List.TFAE [
      (signFun (diH1 r₁ (diMinimizer r₁ r₂ c)), signFun (diH2 r₂ (diMinimizer r₁ r₂ c))) =
        caseSign 8,
      diMinimizer r₁ r₂ c = caseControl 8 r₁ r₂ c,
      (r₁, r₂, c) ∈ VSet 8 ∧ diDualFun r₁ r₂ c = caseDual 8 r₁ r₂ c] := by
  tfae_have 1 → 2 := fun hs ↦ (caseSign_eq_imp_control_vset_dual hc hs).1
  tfae_have 2 → 1 := fun hctrl ↦ by
    have hz : diH r₁ r₂ (diMinimizer r₁ r₂ c) = (0, 0) := by
      rw [hctrl, caseControl_eight]; exact diH_optControlL2 r₁ r₂
    rw [diH_def, Prod.mk.injEq] at hz
    simp [caseSign, hz.1, hz.2]
  tfae_have 1 ↔ 3 := caseSign_diMinimizer_iff_mem_VSet_and_dual 8 hc
  tfae_finish

/-- Non-switching condition on `c > 0` excluding the finite switching boundaries where two distinct
affine control formulas `caseControl i` and `caseControl k` coincide. -/
def IsNonSwitching (r₁ r₂ c : ℝ) : Prop :=
  0 < c ∧ c ≠ (6 / 5 : ℝ) * |r₁| ∧ c ≠ (2 / 3 : ℝ) * |r₂| ∧
    c ≠ 6 * |r₁| ∧ c ≠ 2 * |r₂| ∧ c ≠ M1 r₁ r₂ ∧ c ≠ M2 r₁ r₂

/-- Distinct cases `i ≠ k` have distinct `caseControl` whenever `IsNonSwitching r₁ r₂ c`. -/
theorem caseControl_injective_of_isNonSwitching {r₁ r₂ c : ℝ} (hns : IsNonSwitching r₁ r₂ c) :
    Function.Injective fun i : Fin 9 ↦ caseControl i r₁ r₂ c := by
  rcases hns with ⟨hc, h65, h23, h6, h2, hm1, hm2⟩
  have h65p : c ≠ (6 / 5 : ℝ) * r₁ := fun e ↦ h65 (by rw [e, abs_of_pos (by linarith)])
  have h65n : c ≠ -(6 / 5 : ℝ) * r₁ := fun e ↦ h65 (by rw [e, abs_of_neg (by linarith)]; ring)
  have h23p : c ≠ (2 / 3 : ℝ) * r₂ := fun e ↦ h23 (by rw [e, abs_of_pos (by linarith)])
  have h23n : c ≠ -(2 / 3 : ℝ) * r₂ := fun e ↦ h23 (by rw [e, abs_of_neg (by linarith)]; ring)
  have h6p : c ≠ 6 * r₁ := fun e ↦ h6 (by rw [e, abs_of_pos (by linarith)])
  have h6n : c ≠ -6 * r₁ := fun e ↦ h6 (by rw [e, abs_of_neg (by linarith)]; ring)
  have h2p : c ≠ 2 * r₂ := fun e ↦ h2 (by rw [e, abs_of_pos (by linarith)])
  have h2n : c ≠ -2 * r₂ := fun e ↦ h2 (by rw [e, abs_of_neg (by linarith)]; ring)
  have hm1p : c ≠ 12 * r₁ - 6 * r₂ := fun e ↦
    hm1 (by rw [M1_apply, e, abs_of_pos (by linarith)])
  have hm1n : c ≠ -12 * r₁ + 6 * r₂ := fun e ↦
    hm1 (by rw [M1_apply, e, abs_of_neg (by linarith)]; ring)
  have hm2p : c ≠ -6 * r₁ + 4 * r₂ := fun e ↦
    hm2 (by rw [M2_apply, e, abs_of_pos (by linarith)])
  have hm2n : c ≠ 6 * r₁ - 4 * r₂ := fun e ↦
    hm2 (by rw [M2_apply, e, abs_of_neg (by linarith)]; ring)
  intro i k heq
  dsimp only at heq
  rw [caseControl_def, caseControl_def, affineL2_eq_iff] at heq
  induction i using fin9_cases <;> induction k using fin9_cases <;>
    simp only [caseSlope, caseIntercept] at heq <;>
    first
    | rfl
    | exfalso; linarith
    | exfalso; exact h65p (by linarith)
    | exfalso; exact h65n (by linarith)
    | exfalso; exact h23p (by linarith)
    | exfalso; exact h23n (by linarith)
    | exfalso; exact h6p (by linarith)
    | exfalso; exact h6n (by linarith)
    | exfalso; exact h2p (by linarith)
    | exfalso; exact h2n (by linarith)
    | exfalso; exact hm1p (by linarith)
    | exfalso; exact hm1n (by linarith)
    | exfalso; exact hm2p (by linarith)
    | exfalso; exact hm2n (by linarith)

/-- **Theorem 3.1** full three-way equivalence `(iA) ↔ (iB) ↔ (iC)` for all `i : Fin 9` at every
non-switching penalty parameter `IsNonSwitching r₁ r₂ c`. -/
theorem case_equiv_of_isNonSwitching (i : Fin 9) {r₁ r₂ c : ℝ} (hns : IsNonSwitching r₁ r₂ c) :
    List.TFAE [
      (signFun (diH1 r₁ (diMinimizer r₁ r₂ c)), signFun (diH2 r₂ (diMinimizer r₁ r₂ c))) =
        caseSign i,
      diMinimizer r₁ r₂ c = caseControl i r₁ r₂ c,
      (r₁, r₂, c) ∈ VSet i ∧ diDualFun r₁ r₂ c = caseDual i r₁ r₂ c] := by
  have hc : 0 < c := hns.1
  tfae_have 1 → 2 := fun hs ↦ (caseSign_eq_imp_control_vset_dual hc hs).1
  tfae_have 2 → 1 := fun hctrl ↦ by
    obtain ⟨k, hk, _⟩ := existsUnique_caseSign_diMinimizer r₁ r₂ c
    have hk_ctrl := (caseSign_eq_imp_control_vset_dual hc hk).1
    have hki : i = k :=
      caseControl_injective_of_isNonSwitching hns (hctrl.symm.trans hk_ctrl)
    exact hki ▸ hk
  tfae_have 1 ↔ 3 := caseSign_diMinimizer_iff_mem_VSet_and_dual i hc
  tfae_finish

end Papers.arxiv_2606_06756
