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

public import Papers.arxiv_2606_06756.ExactPenalty

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal–Dual Penalty Algorithm, Analytic Iterates, and Polyak–Newton Analysis

Formalization of Section 2.2 (Algorithm 1: Primal–Dual Penalty versions PDP-1 and PDP-2),
Section 3.4 (Table 8 analytic iterates, 1-step modified-weight convergence, and Figure 4 common
control intersection), and Section 3.5 / Remark 3.5 (Polyak–Newton step equivalence, vanishing dual
derivative at the exact-penalty ray, and linear $1 / 2$ double-root convergence rate) from:
Regina S. Burachik, C. Yalçın Kaya, and Xuemei Liu,
*A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator*,
`arXiv:2606.06756`.

All declarations in this module are verified under standard Lean axioms.

## Main declarations

* `diResL1`, `diResL2`, `diResLInf`, `diResLInf_le_diResL2`, `diResL2_le_diResL1`,
  `diResL1_le_two_mul_diResLInf`: residual $\ell_1$, $\ell_2$, and $\ell_\infty$ norms on
  $\mathbb{R}^2$ and norm comparison inequalities.
* `mem_penaltyMinSet_diPhi_iff`, `diH_diMinimizer_eq_zero_iff`,
  `diPenaltySigma_diMinimizer_eq_zero_iff`, `diPenaltySigma_diMinimizer_pos_iff`: subproblem
  minimizer uniqueness and feasibility threshold $c \ge \bar{c}(r_1, r_2)$.
* `IsPDP1Seq`, `IsPDP2Seq`, `exists_isPDP1Seq`, `exists_isPDP2Seq`, `pdp1_diDualFun_lt`,
  `pdp2_diDualFun_lt`, `pdp1_terminates`, `pdp2_terminates`: Algorithm 1 (PDP-1 and PDP-2),
  joint satisfiability, strict dual-value ascent below $\bar{c}$, and unconditional finite-step
  termination for every $(r_1, r_2) \in \mathbb{R}^2$ and tolerance $\varepsilon > 0$.
* `pdp2OneOneC`, `isPDP2Seq_pdp2OneOneC`, `pdp2OneOne_table8`, `pdp1OneOne_step0`,
  `pdp1OneOne_modified_weight_one_step`, `diControlFunOneOne`, `diMinimizer_one_one_eq_toL2Unit`,
  `diControlFunOneOne_half_of_two_thirds_le`: Section 3.4 Table 8 iterates, 1-step modified-weight
  optimality, and Figure 4 common intersection $u_c(1 / 2) = -1$ for all $c \ge 2 / 3$.
* `polyakDeflectedStep`, `polyakDeflectedOneOne_three_steps`, `deriv_diDualFun`,
  `deriv_diDualFun_eq_zero_iff`, `deriv_diDualFun_one_one_eq_zero_iff`, `diPolyakStep`,
  `diPolyakStep_eq_newton`, `tangent_diPolyakStep_eq`, `sub_diPolyakStep_mem_I_eq_half`,
  `sub_diPolyakStep_one_one_eq_half`, `polyakOneOneSeq`, `polyakOneOneSeq_eq_of_one_le`,
  `polyakOneOneSeq_twenty_three_iterations`: Section 3.5 deflected and pure Polyak updates,
  Remark 3.5 Newton correspondence, linear $1 / 2$ error halving, and exact 23-iteration
  termination at tolerance $10^{-7}$.

## Source correspondence

* Section 2.2, Algorithm 1, `\eqref{sk_DSG1}`--`\eqref{sk_DSG2}`:
  `diResL1`, `diResL2`, `diResLInf`, `IsPDP1Seq`, `IsPDP2Seq`, `pdp1_diDualFun_lt`,
  `pdp2_diDualFun_lt`, `pdp1_terminates`, `pdp2_terminates`.
* Section 3.4, Table 8, and Figure 4: `pdp2OneOneC`, `pdp2OneOne_table8`, `pdp1OneOne_step0`,
  `pdp1OneOne_modified_weight_one_step`, `diControlFunOneOne_half_of_two_thirds_le`.
* Section 3.5, `\eqref{PolyakStep1}`--`\eqref{PolyakStep2}`, and
  Remark 3.5: `polyakDeflectedStep`, `deriv_diDualFun_eq_zero_iff`,
  `diPolyakStep_eq_newton`, `tangent_diPolyakStep_eq`, `sub_diPolyakStep_one_one_eq_half`,
  `polyakOneOneSeq_eq_of_one_le`, `polyakOneOneSeq_twenty_three_iterations`.

## Formalization Notes

* Remark 3.5 (`PDP_DI.tex:1282`): writes "near the solution $c^* \ge 2$", conflating the optimal
  dual value $\bar{q} = 2$ with the dual optimal set $c^* \ge \bar{c}(1, 1) = 6$;
  `deriv_diDualFun_one_one_eq_zero_iff` proves $q'(c) = 0 \iff c \ge 6$ for $c > 0$ (counterexample
  at $c = 2$ in `Errata.lean`).
-/

public section

open Set Filter PaperLib

namespace Papers.arxiv_2606_06756

/-! ### 1. Residual Norms on $\mathbb{R}^2$ and Exact Feasibility Thresholds -/

/-- Finite-dimensional $\ell_1$ residual norm $\|y\|_1 = |y_1| + |y_2|$ on $\mathbb{R}^2$. -/
def diResL1 (y : ℝ × ℝ) : ℝ := diPenaltySigma y

/-- Definitional formula for `diResL1`. -/
theorem diResL1_def : diResL1 = fun y : ℝ × ℝ ↦ diPenaltySigma y := by rfl

/-- Evaluation formula for `diResL1`. -/
@[simp, grind =]
theorem diResL1_apply (y : ℝ × ℝ) : diResL1 y = |y.1| + |y.2| := by
  change diPenaltySigma y = |y.1| + |y.2|
  rw [diPenaltySigma_def]

/-- Finite-dimensional Euclidean $\ell_2$ residual norm $\|y\|_2 = \sqrt{y_1^2 + y_2^2}$. -/
noncomputable def diResL2 (y : ℝ × ℝ) : ℝ := Real.sqrt (y.1 ^ 2 + y.2 ^ 2)

/-- Definitional formula for `diResL2`. -/
theorem diResL2_def : diResL2 = fun y : ℝ × ℝ ↦ Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := by rfl

/-- Evaluation formula for `diResL2`. -/
@[simp, grind =]
theorem diResL2_apply (y : ℝ × ℝ) : diResL2 y = Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := by rfl

/-- Finite-dimensional $\ell_\infty$ residual norm $\|y\|_\infty = \max(|y_1|, |y_2|)$. -/
def diResLInf (y : ℝ × ℝ) : ℝ := max |y.1| |y.2|

/-- Definitional formula for `diResLInf`. -/
theorem diResLInf_def : diResLInf = fun y : ℝ × ℝ ↦ max |y.1| |y.2| := by rfl

/-- Evaluation formula for `diResLInf`. -/
@[simp, grind =]
theorem diResLInf_apply (y : ℝ × ℝ) : diResLInf y = max |y.1| |y.2| := by rfl

/-- `diResLInf y = 0` iff `y = (0, 0)`. -/
theorem diResLInf_eq_zero_iff (y : ℝ × ℝ) : diResLInf y = 0 ↔ y = (0, 0) := by
  rw [diResLInf_apply, Prod.ext_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  exact ⟨abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans_eq h) (abs_nonneg _)),
    abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans_eq h) (abs_nonneg _))⟩

/-- `diResL1 y = 0` iff `y = (0, 0)`. -/
theorem diResL1_eq_zero_iff (y : ℝ × ℝ) : diResL1 y = 0 ↔ y = (0, 0) := by
  rw [diResL1_apply, Prod.ext_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  exact ⟨abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg y.2]) (abs_nonneg _)),
    abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg y.1]) (abs_nonneg _))⟩

/-- Norm comparison $\|y\|_\infty \le \|y\|_2$ on $\mathbb{R}^2$. -/
theorem diResLInf_le_diResL2 (y : ℝ × ℝ) : diResLInf y ≤ diResL2 y := by
  rw [diResLInf_apply, diResL2_apply]
  exact max_le (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg y.2]))
    (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg y.1]))

/-- Norm comparison $\|y\|_2 \le \|y\|_1$ on $\mathbb{R}^2$. -/
theorem diResL2_le_diResL1 (y : ℝ × ℝ) : diResL2 y ≤ diResL1 y := by
  rw [diResL2_apply, diResL1_apply]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [abs_nonneg y.1, abs_nonneg y.2, sq_abs y.1, sq_abs y.2]⟩

/-- Norm comparison $\|y\|_1 \le 2 \|y\|_\infty$ on $\mathbb{R}^2$. -/
theorem diResL1_le_two_mul_diResLInf (y : ℝ × ℝ) : diResL1 y ≤ 2 * diResLInf y := by
  rw [diResL1_apply, diResLInf_apply]
  linarith [le_max_left |y.1| |y.2|, le_max_right |y.1| |y.2|]

/-- Step 1(a) subproblem minimizer uniqueness (`c ≥ 0`): `u ∈ penaltyMinSet` iff
`u = diMinimizer r₁ r₂ c`. -/
theorem mem_penaltyMinSet_diPhi_iff {r₁ r₂ c : ℝ} (hc : 0 ≤ c) {u : L2Unit} :
    u ∈ Optimization.penaltyMinSet diPhi (diH r₁ r₂) diPenaltySigma c ↔
      u = diMinimizer r₁ r₂ c :=
  ⟨fun hu ↦ eq_diMinimizer_of_isMinOn hc
      (by simpa only [diLagrangian_def] using Optimization.mem_penaltyMinSet_iff.mp hu),
    fun h ↦ h ▸ diMinimizer_mem_penaltyMinSet r₁ r₂ hc⟩

/-- Exact feasibility threshold characterization (`c ≥ 0`): `h(u_c) = (0, 0)` iff
`cBar r₁ r₂ ≤ c`. -/
theorem diH_diMinimizer_eq_zero_iff {r₁ r₂ c : ℝ} (hc : 0 ≤ c) :
    diH r₁ r₂ (diMinimizer r₁ r₂ c) = (0, 0) ↔ cBar r₁ r₂ ≤ c := by
  refine ⟨fun hfeas ↦ ?_, fun hcBar ↦
    ((isExactPenaltyParam_cBar r₁ r₂).2 c hcBar (diMinimizer_mem_penaltyMinSet r₁ r₂ hc)).1⟩
  by_contra hlt
  have hsol : diMinimizer r₁ r₂ c ∈ Optimization.eqConstrainedMinSet diPhi (diH r₁ r₂) := by
    refine ⟨hfeas, fun v hv ↦ ?_⟩
    have hmin : Optimization.penaltyLagrangian diPhi (diH r₁ r₂) diPenaltySigma
        (diMinimizer r₁ r₂ c) c ≤
        Optimization.penaltyLagrangian diPhi (diH r₁ r₂) diPenaltySigma v c :=
      diMinimizer_mem_penaltyMinSet r₁ r₂ hc (Set.mem_univ v)
    have hv0 : diH r₁ r₂ v = (0, 0) := hv
    rw [Optimization.penaltyLagrangian_apply, Optimization.penaltyLagrangian_apply, hfeas, hv0,
      diPenaltySigma_apply] at hmin
    change diPhi (diMinimizer r₁ r₂ c) ≤ diPhi v
    norm_num at hmin
    exact hmin
  exact Set.disjoint_left.mp ((isLeastExactPenaltyParam_cBar r₁ r₂).2 c hc (not_le.mp hlt))
    (diMinimizer_mem_penaltyMinSet r₁ r₂ hc) hsol

/-- Residual-penalty vanishing characterization (`c ≥ 0`):
`diPenaltySigma (diH r₁ r₂ (diMinimizer r₁ r₂ c)) = 0` iff `cBar r₁ r₂ ≤ c`. -/
theorem diPenaltySigma_diMinimizer_eq_zero_iff {r₁ r₂ c : ℝ} (hc : 0 ≤ c) :
    diPenaltySigma (diH r₁ r₂ (diMinimizer r₁ r₂ c)) = 0 ↔ cBar r₁ r₂ ≤ c := by
  change diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ c)) = 0 ↔ cBar r₁ r₂ ≤ c
  rw [diResL1_eq_zero_iff, diH_diMinimizer_eq_zero_iff hc]

/-- Strict positivity of the subproblem residual penalty (`c ≥ 0`) holds iff `c < cBar r₁ r₂`. -/
theorem diPenaltySigma_diMinimizer_pos_iff {r₁ r₂ c : ℝ} (hc : 0 ≤ c) :
    0 < diPenaltySigma (diH r₁ r₂ (diMinimizer r₁ r₂ c)) ↔ c < cBar r₁ r₂ := by
  rw [show (c < cBar r₁ r₂) ↔ ¬ cBar r₁ r₂ ≤ c from not_le.symm,
    ← diPenaltySigma_diMinimizer_eq_zero_iff hc]
  have hnn := diPenaltySigma_nonneg (diH r₁ r₂ (diMinimizer r₁ r₂ c))
  exact ⟨fun h h0 ↦ h.ne' h0, fun h ↦ lt_of_le_of_ne hnn (Ne.symm h)⟩

/-! ### 2. Algorithm 1: PDP-1 and PDP-2 Ascent and Finite Termination -/

/-- Valid execution trace of **Algorithm 1, version PDP-1** (`\label{alg:PDP}`, `\eqref{sk_DSG1}`).
-/
def IsPDP1Seq (r₁ r₂ α_max ε η β : ℝ) (α s c : ℕ → ℝ) : Prop :=
  0 < α_max ∧ 0 < ε ∧ 0 < η ∧ η < β ∧ (∀ k, α k ∈ Set.Ioo 0 α_max) ∧ 0 < c 0 ∧
    ∀ k, ε ≤ diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))) →
      s k ∈ Set.Icc
        (Optimization.pdp1Lower η (diResL2 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k)))))
        (Optimization.pdp1Upper β (diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))))
          (diResL2 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))))) ∧
      c (k + 1) = Optimization.pdpUpdate (c k) (α k) (s k)
        (diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))))

/-- Unfolded characterization of `IsPDP1Seq`. -/
@[simp]
theorem isPDP1Seq_iff (r₁ r₂ α_max ε η β : ℝ) (α s c : ℕ → ℝ) :
    IsPDP1Seq r₁ r₂ α_max ε η β α s c ↔
      0 < α_max ∧ 0 < ε ∧ 0 < η ∧ η < β ∧ (∀ k, α k ∈ Set.Ioo 0 α_max) ∧ 0 < c 0 ∧
        ∀ k, ε ≤ diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))) →
          s k ∈ Set.Icc
            (Optimization.pdp1Lower η (diResL2 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k)))))
            (Optimization.pdp1Upper β (diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))))
              (diResL2 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))))) ∧
          c (k + 1) = Optimization.pdpUpdate (c k) (α k) (s k)
            (diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k)))) := by rfl

/-- Valid execution trace of **Algorithm 1, version PDP-2** (`\label{alg:PDP}`, `\eqref{sk_DSG2}`).
-/
def IsPDP2Seq (r₁ r₂ α_max ε β : ℝ) (α θ s c : ℕ → ℝ) : Prop :=
  0 < α_max ∧ 0 < ε ∧ 0 < β ∧ (∀ k, α k ∈ Set.Ioo 0 α_max) ∧
    (∀ k, 0 ≤ θ k ∧ θ k ≤ β) ∧ ¬ Summable θ ∧ 0 < c 0 ∧
    ∀ k, ε ≤ diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))) →
      0 < s k ∧
      s k ∈ Set.Icc (Optimization.pdp2Lower (θ k) (diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k)))))
        (Optimization.pdp2Upper β (diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))))) ∧
      c (k + 1) = Optimization.pdpUpdate (c k) (α k) (s k)
        (diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))))

/-- Unfolded characterization of `IsPDP2Seq`. -/
@[simp]
theorem isPDP2Seq_iff (r₁ r₂ α_max ε β : ℝ) (α θ s c : ℕ → ℝ) :
    IsPDP2Seq r₁ r₂ α_max ε β α θ s c ↔
      0 < α_max ∧ 0 < ε ∧ 0 < β ∧ (∀ k, α k ∈ Set.Ioo 0 α_max) ∧
        (∀ k, 0 ≤ θ k ∧ θ k ≤ β) ∧ ¬ Summable θ ∧ 0 < c 0 ∧
        ∀ k, ε ≤ diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))) →
          0 < s k ∧
          s k ∈ Set.Icc
            (Optimization.pdp2Lower (θ k) (diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k)))))
            (Optimization.pdp2Upper β (diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))))) ∧
          c (k + 1) = Optimization.pdpUpdate (c k) (α k) (s k)
            (diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k)))) := by rfl

/-- Joint satisfiability of `IsPDP1Seq` for all problem data and valid parameters. -/
theorem exists_isPDP1Seq (r₁ r₂ : ℝ) {α_max ε η β c₀ : ℝ} {α : ℕ → ℝ}
    (hα_max : 0 < α_max) (hε : 0 < ε) (hη : 0 < η) (hηβ : η < β)
    (hα : ∀ k, α k ∈ Set.Ioo 0 α_max) (hc₀ : 0 < c₀) :
    ∃ s c : ℕ → ℝ, c 0 = c₀ ∧ IsPDP1Seq r₁ r₂ α_max ε η β α s c := by
  classical
  let c : ℕ → ℝ := fun k ↦ Nat.recOn k c₀ fun j cj ↦
    let y := diH r₁ r₂ (diMinimizer r₁ r₂ cj)
    if ε ≤ diResLInf y then
      Optimization.pdpUpdate cj (α j) (Optimization.pdp1Lower η (diResL2 y)) (diResL1 y)
    else cj
  refine ⟨fun k ↦ Optimization.pdp1Lower η (diResL2 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k)))),
    c, rfl, hα_max, hε, hη, hηβ, hα, hc₀, fun k hk ↦ ⟨⟨le_rfl,
      (Optimization.pdp1Lower_lt_pdp1Upper hηβ _ _).le⟩, ?_⟩⟩
  change (if ε ≤ diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))) then _ else _) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot

/-- Joint satisfiability of `IsPDP2Seq` for all problem data and valid parameters. -/
theorem exists_isPDP2Seq (r₁ r₂ : ℝ) {α_max ε β c₀ : ℝ} {α θ : ℕ → ℝ}
    (hα_max : 0 < α_max) (hε : 0 < ε) (hβ : 0 < β)
    (hα : ∀ k, α k ∈ Set.Ioo 0 α_max) (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ β)
    (hnsum : ¬ Summable θ) (hc₀ : 0 < c₀) :
    ∃ s c : ℕ → ℝ, c 0 = c₀ ∧ IsPDP2Seq r₁ r₂ α_max ε β α θ s c := by
  classical
  let c : ℕ → ℝ := fun k ↦ Nat.recOn k c₀ fun j cj ↦
    let y := diH r₁ r₂ (diMinimizer r₁ r₂ cj)
    if ε ≤ diResLInf y then
      Optimization.pdpUpdate cj (α j) (Optimization.pdp2Upper β (diResL1 y)) (diResL1 y)
    else cj
  refine ⟨fun k ↦ Optimization.pdp2Upper β (diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k)))),
    c, rfl, hα_max, hε, hβ, hα, hθ, hnsum, hc₀, fun k hk ↦ ?_⟩
  have hr1 : 0 < diResL1 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))) :=
    hε.trans_le (hk.trans ((diResLInf_le_diResL2 _).trans (diResL2_le_diResL1 _)))
  refine ⟨div_pos hβ hr1, ⟨Optimization.pdp2Lower_le_pdp2Upper (hθ k).2 hr1, le_rfl⟩, ?_⟩
  change (if ε ≤ diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))) then _ else _) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot

private lemma pdp1_pos_of_forall_lt {r₁ r₂ α_max ε η β : ℝ} {α s c : ℕ → ℝ}
    (h : IsPDP1Seq r₁ r₂ α_max ε η β α s c) {k : ℕ}
    (hrun : ∀ j < k, ε ≤ diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c j)))) : 0 < c k := by
  rcases h with ⟨_, hε, hη, _, hα, hc0, hstep⟩
  induction k with
  | zero => exact hc0
  | succ j ih =>
    have hj := hrun j (Nat.lt_succ_self j)
    obtain ⟨hs, hupd⟩ := hstep j hj
    have hr2 : 0 < diResL2 (diH r₁ r₂ (diMinimizer r₁ r₂ (c j))) :=
      hε.trans_le (hj.trans (diResLInf_le_diResL2 _))
    rw [hupd]
    exact (ih fun i hi ↦ hrun i (Nat.lt_succ_of_lt hi)).trans
      (Optimization.lt_pdpUpdate (hα j).1.le
        (Optimization.pos_of_mem_Icc_pdp1Lower_pdp1Upper hη hr2 hs)
        (hr2.trans_le (diResL2_le_diResL1 _)))

private lemma pdp2_pos_of_forall_lt {r₁ r₂ α_max ε β : ℝ} {α θ s c : ℕ → ℝ}
    (h : IsPDP2Seq r₁ r₂ α_max ε β α θ s c) {k : ℕ}
    (hrun : ∀ j < k, ε ≤ diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c j)))) : 0 < c k := by
  rcases h with ⟨_, hε, _, hα, _, _, hc0, hstep⟩
  induction k with
  | zero => exact hc0
  | succ j ih =>
    have hj := hrun j (Nat.lt_succ_self j)
    obtain ⟨hs_pos, _, hupd⟩ := hstep j hj
    rw [hupd]
    exact (ih fun i hi ↦ hrun i (Nat.lt_succ_of_lt hi)).trans
      (Optimization.lt_pdpUpdate (hα j).1.le hs_pos
        (hε.trans_le (hj.trans ((diResLInf_le_diResL2 _).trans (diResL2_le_diResL1 _)))))

/-- **Strict dual-value ascent for PDP-1**: at any pre-stopping step `k` with
`c (k + 1) < cBar r₁ r₂`, both `c k < c (k + 1)` and
`diDualFun r₁ r₂ (c k) < diDualFun r₁ r₂ (c (k + 1))`. -/
theorem pdp1_diDualFun_lt {r₁ r₂ α_max ε η β : ℝ} {α s c : ℕ → ℝ}
    (h : IsPDP1Seq r₁ r₂ α_max ε η β α s c) {k : ℕ}
    (hrun : ∀ j ≤ k, ε ≤ diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c j))))
    (hcBar : c (k + 1) < cBar r₁ r₂) :
    c k < c (k + 1) ∧ diDualFun r₁ r₂ (c k) < diDualFun r₁ r₂ (c (k + 1)) := by
  have hck : 0 < c k := pdp1_pos_of_forall_lt h fun j hj ↦ hrun j hj.le
  rcases h with ⟨_, hε, hη, _, hα, _, hstep⟩
  obtain ⟨hs, hupd⟩ := hstep k (hrun k le_rfl)
  have hr2 : 0 < diResL2 (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))) :=
    hε.trans_le ((hrun k le_rfl).trans (diResLInf_le_diResL2 _))
  have hlt_c : c k < c (k + 1) := hupd ▸ Optimization.lt_pdpUpdate (hα k).1.le
    (Optimization.pos_of_mem_Icc_pdp1Lower_pdp1Upper hη hr2 hs)
    (hr2.trans_le (diResL2_le_diResL1 _))
  have hck1 : 0 ≤ c (k + 1) := (hck.trans hlt_c).le
  exact ⟨hlt_c, Optimization.penaltyDualFun_lt_of_infeasible hlt_c
    (diMinimizer_mem_penaltyMinSet r₁ r₂ hck.le) (diMinimizer_mem_penaltyMinSet r₁ r₂ hck1)
    ((diPenaltySigma_diMinimizer_pos_iff hck1).mpr hcBar)⟩

/-- **Strict dual-value ascent for PDP-2**: at any pre-stopping step `k` with
`c (k + 1) < cBar r₁ r₂`, both `c k < c (k + 1)` and
`diDualFun r₁ r₂ (c k) < diDualFun r₁ r₂ (c (k + 1))`. -/
theorem pdp2_diDualFun_lt {r₁ r₂ α_max ε β : ℝ} {α θ s c : ℕ → ℝ}
    (h : IsPDP2Seq r₁ r₂ α_max ε β α θ s c) {k : ℕ}
    (hrun : ∀ j ≤ k, ε ≤ diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c j))))
    (hcBar : c (k + 1) < cBar r₁ r₂) :
    c k < c (k + 1) ∧ diDualFun r₁ r₂ (c k) < diDualFun r₁ r₂ (c (k + 1)) := by
  have hck : 0 < c k := pdp2_pos_of_forall_lt h fun j hj ↦ hrun j hj.le
  rcases h with ⟨_, hε, _, hα, _, _, _, hstep⟩
  obtain ⟨hs_pos, _, hupd⟩ := hstep k (hrun k le_rfl)
  have hlt_c : c k < c (k + 1) := hupd ▸ Optimization.lt_pdpUpdate (hα k).1.le hs_pos
    (hε.trans_le ((hrun k le_rfl).trans ((diResLInf_le_diResL2 _).trans (diResL2_le_diResL1 _))))
  have hck1 : 0 ≤ c (k + 1) := (hck.trans hlt_c).le
  exact ⟨hlt_c, Optimization.penaltyDualFun_lt_of_infeasible hlt_c
    (diMinimizer_mem_penaltyMinSet r₁ r₂ hck.le) (diMinimizer_mem_penaltyMinSet r₁ r₂ hck1)
    ((diPenaltySigma_diMinimizer_pos_iff hck1).mpr hcBar)⟩

/-- **Finite-step termination of Algorithm PDP-1**: for every `(r₁, r₂) ∈ ℝ²` and `ε > 0`, any
valid PDP-1 trajectory satisfies `‖h(u_k)‖_∞ < ε` in finitely many iterations. -/
theorem pdp1_terminates {r₁ r₂ α_max ε η β : ℝ} {α s c : ℕ → ℝ}
    (h : IsPDP1Seq r₁ r₂ α_max ε η β α s c) :
    ∃ k : ℕ, diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))) < ε := by
  by_contra! hge
  rcases h with ⟨_, hε, hη, _, hα, _, hstep⟩
  let δ : ℝ := min η ε * ε
  have hmin_pos : 0 < min η ε := lt_min hη hε
  have hδ_pos : 0 < δ := mul_pos hmin_pos hε
  have hlin : ∀ k : ℕ, c 0 + (k : ℝ) * δ ≤ c k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      set yk := diH r₁ r₂ (diMinimizer r₁ r₂ (c k))
      obtain ⟨hs, hupd⟩ := hstep k (hge k)
      have hr2 : ε ≤ diResL2 yk := (hge k).trans (diResLInf_le_diResL2 yk)
      have hs_ge : min η ε ≤ s k := (min_le_min_left η hr2).trans hs.1
      have hsr : δ ≤ s k * diResL1 yk :=
        mul_le_mul hs_ge (hr2.trans (diResL2_le_diResL1 yk)) hε.le (hmin_pos.le.trans hs_ge)
      have hinc : 1 * δ ≤ (α k + 1) * (s k * diResL1 yk) :=
        mul_le_mul (by linarith [(hα k).1]) hsr hδ_pos.le (by linarith [(hα k).1])
      rw [hupd, Optimization.pdpUpdate_apply, Nat.cast_succ]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((cBar r₁ r₂ - c 0) / δ)
  have hcBar_lt : cBar r₁ r₂ < c N := by linarith [(div_lt_iff₀ hδ_pos).mp hN, hlin N]
  have hy0 : diH r₁ r₂ (diMinimizer r₁ r₂ (c N)) = (0, 0) :=
    (diH_diMinimizer_eq_zero_iff ((cBar_nonneg r₁ r₂).trans hcBar_lt.le)).mpr hcBar_lt.le
  have hres0 : diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c N))) = 0 := by simp [hy0]
  linarith [hge N]

/-- **Finite-step termination of Algorithm PDP-2**: for every `(r₁, r₂) ∈ ℝ²` and `ε > 0`, any
valid PDP-2 trajectory satisfies `‖h(u_k)‖_∞ < ε` in finitely many iterations. -/
theorem pdp2_terminates {r₁ r₂ α_max ε β : ℝ} {α θ s c : ℕ → ℝ}
    (h : IsPDP2Seq r₁ r₂ α_max ε β α θ s c) :
    ∃ k : ℕ, diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c k))) < ε := by
  by_contra! hge
  rcases h with ⟨_, hε, _, hα, hθ, hnsum, _, hstep⟩
  have hc_step : ∀ k : ℕ, c (k + 1) ≥ c k + (α k + 1) * θ k := fun k ↦ by
    obtain ⟨_, hs, hupd⟩ := hstep k (hge k)
    rw [hupd]
    exact Optimization.le_pdpUpdate_of_mem_Icc_pdp2Lower_pdp2Upper (hα k).1.le
      (hε.trans_le ((hge k).trans ((diResLInf_le_diResL2 _).trans (diResL2_le_diResL1 _)))) hs
  obtain ⟨N, hN⟩ := Optimization.exists_ge_of_not_summable_pdp2 hnsum
    (fun k ↦ (hθ k).1) (fun k ↦ (hα k).1.le) hc_step (cBar r₁ r₂)
  have hy0 : diH r₁ r₂ (diMinimizer r₁ r₂ (c N)) = (0, 0) :=
    (diH_diMinimizer_eq_zero_iff ((cBar_nonneg r₁ r₂).trans hN)).mpr hN
  have hres0 : diResLInf (diH r₁ r₂ (diMinimizer r₁ r₂ (c N))) = 0 := by simp [hy0]
  linarith [hge N]

/-! ### 3. Section 3.4: Table 8 Iterates and Figure 4 Intersection -/

/-- Exact penalty threshold and optimal value for `(r₁, r₂) = (1, 1)`. -/
theorem cBar_and_diMinVal_one_one : cBar 1 1 = 6 ∧ diMinVal 1 1 = 2 := by
  rw [cBar_eq_max_abs, diMinVal_def]; constructor <;> norm_num

/-- Closed-form constraint residual `diH 1 1 (diMinimizer 1 1 c)` for `c > 0`. -/
theorem diH_diMinimizer_one_one {c : ℝ} (hc : 0 < c) :
    diH 1 1 (diMinimizer 1 1 c) =
      if c < (2 / 3 : ℝ) then (1 - (5 / 6 : ℝ) * c, 1 - (3 / 2 : ℝ) * c)
      else if c < 6 then ((6 - c) / 12, 0)
      else (0, 0) := by
  have hr : r1 0 0 1 = 1 ∧ r2 1 0 = 1 := by rw [r1_def, r2_def]; norm_num
  have hctrl := diMinimizer_one_one hc
  rw [hr.1, hr.2] at hctrl; rw [hctrl]
  split_ifs <;> rw [diH_def, diH1_affineL2, diH2_affineL2, Prod.mk.injEq] <;>
    constructor <;> ring

private lemma diDualFun_one_one_apply {c : ℝ} (hc : 0 < c) :
    diDualFun 1 1 c =
      if c < (2 / 3 : ℝ) then -(7 / 6 : ℝ) * c ^ 2 + 2 * c
      else if c < 6 then -c ^ 2 / 24 + c / 2 + 1 / 2
      else 2 := by
  have hr : r1 0 0 1 = 1 ∧ r2 1 0 = 1 := by rw [r1_def, r2_def]; norm_num
  have hq := diDualFun_one_one hc
  rwa [hr.1, hr.2] at hq

/-- Analytic PDP-2 penalty sequence `c_k = 1 / 10 + (3 / 2) * k` from Section 3.4 / Table 8. -/
noncomputable def pdp2OneOneC (k : ℕ) : ℝ := 1 / 10 + (3 / 2 : ℝ) * k

/-- Definitional formula for `pdp2OneOneC`. -/
theorem pdp2OneOneC_def : pdp2OneOneC = fun k : ℕ ↦ 1 / 10 + (3 / 2 : ℝ) * k := by rfl

/-- Evaluation formula for `pdp2OneOneC`. -/
@[simp, grind =]
theorem pdp2OneOneC_apply (k : ℕ) : pdp2OneOneC k = 1 / 10 + (3 / 2 : ℝ) * k := by rfl

/-- Associated PDP-2 step-size sequence `s_k = 1 / ‖h(u_k)‖₁` (defaulting to `1` once feasible). -/
noncomputable def pdp2OneOneS (k : ℕ) : ℝ :=
  let r := diResL1 (diH 1 1 (diMinimizer 1 1 (pdp2OneOneC k)))
  if r = 0 then 1 else 1 / r

/-- Definitional formula for `pdp2OneOneS`. -/
theorem pdp2OneOneS_def :
    pdp2OneOneS = fun k : ℕ ↦
      let r := diResL1 (diH 1 1 (diMinimizer 1 1 (pdp2OneOneC k)))
      if r = 0 then 1 else 1 / r := by rfl

/-- Evaluation formula for `pdp2OneOneS`. -/
@[simp, grind =]
theorem pdp2OneOneS_apply (k : ℕ) :
    pdp2OneOneS k =
      if diResL1 (diH 1 1 (diMinimizer 1 1 (pdp2OneOneC k))) = 0 then 1
      else 1 / diResL1 (diH 1 1 (diMinimizer 1 1 (pdp2OneOneC k))) := by rfl

/-- `pdp2OneOneC` and `pdp2OneOneS` form a genuine `IsPDP2Seq` run for every tolerance `ε > 0`. -/
theorem isPDP2Seq_pdp2OneOneC {ε : ℝ} (hε : 0 < ε) :
    IsPDP2Seq 1 1 1 ε 1 (fun _ ↦ 1 / 2) (fun _ ↦ 1) pdp2OneOneS pdp2OneOneC := by
  have hnsum : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) := fun hs ↦
    zero_ne_one (tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds)
  refine ⟨by norm_num, hε, by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, hnsum, by norm_num, fun k hk ↦ ?_⟩
  set r := diResL1 (diH 1 1 (diMinimizer 1 1 (pdp2OneOneC k)))
  have hr_pos : 0 < r :=
    hε.trans_le (hk.trans ((diResLInf_le_diResL2 _).trans (diResL2_le_diResL1 _)))
  have hs_eq : pdp2OneOneS k = 1 / r := by
    change (if r = 0 then 1 else 1 / r) = 1 / r
    exact ite_eq_right_iff.mpr fun hr0 ↦ absurd hr0 hr_pos.ne'
  rw [hs_eq]
  refine ⟨div_pos zero_lt_one hr_pos, ⟨le_rfl, le_rfl⟩, ?_⟩
  rw [Optimization.pdpUpdate_div_self _ _ _ hr_pos.ne', pdp2OneOneC_apply, pdp2OneOneC_apply,
    Nat.cast_succ]
  ring

/-- **Table 8, PDP-2 columns**: exact analytic penalty parameters
`c_k` and dual values `q(c_k)` for `k = 0, 1, 2, 3, 4`, residual lower bound `7 / 60` for `k < 4`,
and exact primal/dual optimality in `k = 4` iterations (`c_4 = 61 / 10`). -/
theorem pdp2OneOne_table8 :
    pdp2OneOneC 0 = 1 / 10 ∧ diDualFun 1 1 (pdp2OneOneC 0) = 113 / 600 ∧
    pdp2OneOneC 1 = 8 / 5 ∧ diDualFun 1 1 (pdp2OneOneC 1) = 179 / 150 ∧
    pdp2OneOneC 2 = 31 / 10 ∧ diDualFun 1 1 (pdp2OneOneC 2) = 3959 / 2400 ∧
    pdp2OneOneC 3 = 23 / 5 ∧ diDualFun 1 1 (pdp2OneOneC 3) = 1151 / 600 ∧
    pdp2OneOneC 4 = 61 / 10 ∧ diDualFun 1 1 (pdp2OneOneC 4) = 2 ∧
    (∀ k < 4, (7 / 60 : ℝ) ≤ diResLInf (diH 1 1 (diMinimizer 1 1 (pdp2OneOneC k)))) ∧
    diH 1 1 (diMinimizer 1 1 (pdp2OneOneC 4)) = (0, 0) ∧
    diMinimizer 1 1 (pdp2OneOneC 4) ∈ diSolSet 1 1 := by
  have hpre : ∀ k < 4, (7 / 60 : ℝ) ≤ diResLInf (diH 1 1 (diMinimizer 1 1 (pdp2OneOneC k))) := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      · rw [pdp2OneOneC_apply, diH_diMinimizer_one_one (by norm_num)]; norm_num
  have hsol4 : diMinimizer 1 1 (pdp2OneOneC 4) ∈ diSolSet 1 1 :=
    (isExactPenaltyParam_cBar 1 1).2 (pdp2OneOneC 4)
      (by rw [cBar_and_diMinVal_one_one.1, pdp2OneOneC_apply]; norm_num)
      (diMinimizer_mem_penaltyMinSet 1 1 (by rw [pdp2OneOneC_apply]; norm_num))
  refine ⟨by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_,
    by norm_num, ?_, hpre, ?_, hsol4⟩
  · rw [pdp2OneOneC_apply, diDualFun_one_one_apply (by norm_num)]; norm_num
  · rw [pdp2OneOneC_apply, diDualFun_one_one_apply (by norm_num)]; norm_num
  · rw [pdp2OneOneC_apply, diDualFun_one_one_apply (by norm_num)]; norm_num
  · rw [pdp2OneOneC_apply, diDualFun_one_one_apply (by norm_num)]; norm_num
  · rw [pdp2OneOneC_apply, diDualFun_one_one_apply (by norm_num)]; norm_num
  · rw [pdp2OneOneC_apply, diH_diMinimizer_one_one (by norm_num)]; norm_num

/-- **Table 8, PDP-1 first step (`k = 0 → 1`)**: for `c₀ = 1 / 10`,
`η = 1 / 10`, `β = 4`, `α₀ = 1 / 2`, and `s₀ = (1 / 2) η₀ + (1 / 2) β₀`, one obtains
`h(u₀) = (11 / 12, 17 / 20)`, `η₀ = 1 / 10`, `β₀ = 4`, `s₀ = 41 / 20`, `c₁ = 2213 / 400`
(`= 5.532500`), and `q(c₁) = 7645031 / 3840000` (matching `1.990893` to 6 decimal places). -/
theorem pdp1OneOne_step0 :
    let y₀ := diH 1 1 (diMinimizer 1 1 (1 / 10))
    let η₀ := Optimization.pdp1Lower (1 / 10) (diResL2 y₀)
    let β₀ := Optimization.pdp1Upper 4 (diResL1 y₀) (diResL2 y₀)
    let s₀ := (1 / 2 : ℝ) * η₀ + (1 / 2 : ℝ) * β₀
    let c₁ := Optimization.pdpUpdate (1 / 10) (1 / 2) s₀ (diResL1 y₀)
    y₀ = (11 / 12, 17 / 20) ∧ diResL1 y₀ = 53 / 30 ∧ η₀ = 1 / 10 ∧ β₀ = 4 ∧
    s₀ = 41 / 20 ∧ c₁ = 2213 / 400 ∧ diDualFun 1 1 c₁ = 7645031 / 3840000 ∧
    |diDualFun 1 1 c₁ - 1990893 / 1000000| < 5 * (10 : ℝ) ^ (-7 : ℤ) := by
  dsimp only
  set y₀ := diH 1 1 (diMinimizer 1 1 (1 / 10))
  set η₀ := Optimization.pdp1Lower (1 / 10) (diResL2 y₀)
  set β₀ := Optimization.pdp1Upper 4 (diResL1 y₀) (diResL2 y₀)
  set s₀ := (1 / 2 : ℝ) * η₀ + (1 / 2 : ℝ) * β₀
  set c₁ := Optimization.pdpUpdate (1 / 10) (1 / 2) s₀ (diResL1 y₀)
  have hy₀ : y₀ = (11 / 12, 17 / 20) := by
    dsimp only [y₀]; rw [diH_diMinimizer_one_one (by norm_num)]; norm_num
  have hr1 : diResL1 y₀ = 53 / 30 := by rw [hy₀, diResL1_apply]; norm_num
  have hr2_ge : (11 / 12 : ℝ) ≤ diResL2 y₀ := by
    have hinf : diResLInf y₀ = 11 / 12 := by rw [hy₀, diResLInf_apply]; norm_num
    exact hinf ▸ diResLInf_le_diResL2 y₀
  have hr2_le : diResL2 y₀ ≤ 53 / 30 := hr1 ▸ diResL2_le_diResL1 y₀
  have hη₀ : η₀ = 1 / 10 := by
    dsimp only [η₀]; rw [Optimization.pdp1Lower_apply, min_eq_left (by linarith)]
  have hβ₀ : β₀ = 4 := by
    dsimp only [β₀]; rw [Optimization.pdp1Upper_apply, max_eq_left (by linarith)]
  have hs₀ : s₀ = 41 / 20 := by dsimp only [s₀]; rw [hη₀, hβ₀]; norm_num
  have hc₁ : c₁ = 2213 / 400 := by
    dsimp only [c₁]; rw [hs₀, hr1, Optimization.pdpUpdate_apply]; norm_num
  have hqc₁ : diDualFun 1 1 c₁ = 7645031 / 3840000 := by
    rw [hc₁, diDualFun_one_one_apply (by norm_num)]; norm_num
  exact ⟨hy₀, hr1, hη₀, hβ₀, hs₀, hc₁, hqc₁, by rw [hqc₁]; norm_num⟩

/-- **Modified-weight 1-step convergence** (`PDP_DI.tex:1229`): choosing
`s₀ = (2 / 5) η₀ + (3 / 5) β₀ = 61 / 25 ∈ [η₀, β₀]` updates `c₀ = 1 / 10` to
`c₁ = 3283 / 500 ≥ 6`, attaining exact primal and dual optimality in 1 iteration. -/
theorem pdp1OneOne_modified_weight_one_step :
    let y₀ := diH 1 1 (diMinimizer 1 1 (1 / 10))
    let η₀ := Optimization.pdp1Lower (1 / 10) (diResL2 y₀)
    let β₀ := Optimization.pdp1Upper 4 (diResL1 y₀) (diResL2 y₀)
    let s₀ := (2 / 5 : ℝ) * η₀ + (3 / 5 : ℝ) * β₀
    let c₁ := Optimization.pdpUpdate (1 / 10) (1 / 2) s₀ (diResL1 y₀)
    s₀ ∈ Set.Icc η₀ β₀ ∧ s₀ = 61 / 25 ∧ c₁ = 3283 / 500 ∧ cBar 1 1 ≤ c₁ ∧
    diH 1 1 (diMinimizer 1 1 c₁) = (0, 0) ∧ diMinimizer 1 1 c₁ ∈ diSolSet 1 1 ∧
    diDualFun 1 1 c₁ = 2 := by
  dsimp only
  obtain ⟨_, hr1, hη₀, hβ₀, _, _, _, _⟩ := pdp1OneOne_step0
  set y₀ := diH 1 1 (diMinimizer 1 1 (1 / 10))
  set η₀ := Optimization.pdp1Lower (1 / 10) (diResL2 y₀)
  set β₀ := Optimization.pdp1Upper 4 (diResL1 y₀) (diResL2 y₀)
  set s₀ := (2 / 5 : ℝ) * η₀ + (3 / 5 : ℝ) * β₀
  set c₁ := Optimization.pdpUpdate (1 / 10) (1 / 2) s₀ (diResL1 y₀)
  have hs₀ : s₀ = 61 / 25 := by dsimp only [s₀]; rw [hη₀, hβ₀]; norm_num
  have hc₁ : c₁ = 3283 / 500 := by
    dsimp only [c₁]; rw [hs₀, hr1, Optimization.pdpUpdate_apply]; norm_num
  have hcBar : cBar 1 1 ≤ c₁ := by rw [hc₁, cBar_and_diMinVal_one_one.1]; norm_num
  refine ⟨by rw [hs₀, hη₀, hβ₀]; constructor <;> norm_num, hs₀, hc₁, hcBar, ?_, ?_, ?_⟩
  · rw [hc₁, diH_diMinimizer_one_one (by norm_num)]; norm_num
  · exact (isExactPenaltyParam_cBar 1 1).2 c₁ hcBar
      (diMinimizer_mem_penaltyMinSet 1 1 (by rw [hc₁]; norm_num))
  · rw [hc₁, diDualFun_one_one_apply (by norm_num)]; norm_num

/-- Continuous affine control representative $t \mapsto u_c(t)$ of `diMinimizer 1 1 c` (`c > 0`)
plotted in Figure 4. -/
noncomputable def diControlFunOneOne (c t : ℝ) : ℝ :=
  if c < (2 / 3 : ℝ) then affineFun c (-2 * c) t
  else if c < 6 then affineFun c (-(c + 2) / 2) t
  else affineFun 6 (-4) t

/-- Definitional formula for `diControlFunOneOne`. -/
theorem diControlFunOneOne_def :
    diControlFunOneOne = fun c t : ℝ ↦
      if c < (2 / 3 : ℝ) then affineFun c (-2 * c) t
      else if c < 6 then affineFun c (-(c + 2) / 2) t
      else affineFun 6 (-4) t := by rfl

/-- Evaluation formula for `diControlFunOneOne`. -/
@[simp, grind =]
theorem diControlFunOneOne_apply (c t : ℝ) :
    diControlFunOneOne c t =
      if c < (2 / 3 : ℝ) then affineFun c (-2 * c) t
      else if c < 6 then affineFun c (-(c + 2) / 2) t
      else affineFun 6 (-4) t := by rfl

/-- Continuity of `t ↦ diControlFunOneOne c t` on `[0, 1]`. -/
theorem continuousOn_diControlFunOneOne (c : ℝ) :
    ContinuousOn (diControlFunOneOne c) (Set.Icc (0 : ℝ) 1) := by
  have heq : diControlFunOneOne c =
      if c < (2 / 3 : ℝ) then affineFun c (-2 * c)
      else if c < 6 then affineFun c (-(c + 2) / 2)
      else affineFun 6 (-4) := by
    ext t; rw [diControlFunOneOne_apply]; split_ifs <;> rfl
  rw [heq]; split_ifs <;> exact continuousOn_affineFun _ _

/-- For `c > 0`, `diMinimizer (r1 0 0 1) (r2 1 0) c` is the `L2Unit` embedding of
`diControlFunOneOne c`. -/
theorem diMinimizer_one_one_eq_toL2Unit {c : ℝ} (hc : 0 < c) :
    diMinimizer (r1 0 0 1) (r2 1 0) c =
      toL2Unit (diControlFunOneOne c) (continuousOn_diControlFunOneOne c) := by
  rw [diMinimizer_one_one hc]
  split_ifs with h1 h2
  · change toL2Unit _ _ = toL2Unit _ _
    rw [toL2Unit_eq_toL2Unit_iff]; intro t _; simp [h1]
  · change toL2Unit _ _ = toL2Unit _ _
    rw [toL2Unit_eq_toL2Unit_iff]; intro t _; simp [h1, h2]
  · change toL2Unit _ _ = toL2Unit _ _
    rw [toL2Unit_eq_toL2Unit_iff]; intro t _; simp [h1, h2]

/-- **Figure 4 (`\label{fig:uConverge}`, `PDP_DI.tex:1250`) common intersection**: for every
`c ≥ 2 / 3` (hence for all `pdp2OneOneC k` with `k ≥ 1`, including `k = 1, 2, 3, 4`),
`diControlFunOneOne c (1 / 2) = -1`, whereas at `c = 1 / 10` (`k = 0`) the control has slope
`1 / 10` and evaluates to `-3 / 20 ≠ -1`. -/
theorem diControlFunOneOne_half_of_two_thirds_le :
    (∀ c : ℝ, (2 / 3 : ℝ) ≤ c → diControlFunOneOne c (1 / 2) = -1) ∧
    (∀ k : ℕ, 1 ≤ k → diControlFunOneOne (pdp2OneOneC k) (1 / 2) = -1) ∧
    diControlFunOneOne (1 / 10) = affineFun (1 / 10) (-1 / 5) ∧
    diControlFunOneOne (1 / 10) (1 / 2) = -3 / 20 := by
  have hge : ∀ c : ℝ, (2 / 3 : ℝ) ≤ c → diControlFunOneOne c (1 / 2) = -1 := by
    intro c hc
    rw [diControlFunOneOne_apply]
    split_ifs with h1 h2
    · linarith
    · rw [affineFun_apply]; ring
    · rw [affineFun_apply]; norm_num
  refine ⟨hge, fun k hk ↦ hge _ ?_, ?_, by rw [diControlFunOneOne_apply]; norm_num⟩
  · rw [pdp2OneOneC_apply]
    linarith [show (1 : ℝ) ≤ k from Nat.one_le_cast.mpr hk]
  · ext t
    rw [diControlFunOneOne_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h,
      affineFun_apply, affineFun_apply]
    ring

/-! ### 4. Section 3.5 & Remark 3.5: Polyak–Newton Step and Linear $1 / 2$ Rate -/

/-- Deflected Polyak-type penalty update associated with step-size `\eqref{PolyakStep2}`
(`PDP_DI.tex:1268`). -/
noncomputable def polyakDeflectedStep (c α δ qHat qc sigma cHat : ℝ) : ℝ :=
  c + (1 + α) * δ / (1 + (1 + α) ^ 2) * ((qHat - qc) / sigma + α * (cHat - c))

/-- Definitional formula for `polyakDeflectedStep`. -/
theorem polyakDeflectedStep_def :
    polyakDeflectedStep = fun c α δ qHat qc sigma cHat ↦
      c + (1 + α) * δ / (1 + (1 + α) ^ 2) * ((qHat - qc) / sigma + α * (cHat - c)) := by rfl

/-- Evaluation formula for `polyakDeflectedStep`. -/
@[simp, grind =]
theorem polyakDeflectedStep_apply (c α δ qHat qc sigma cHat : ℝ) :
    polyakDeflectedStep c α δ qHat qc sigma cHat =
      c + (1 + α) * δ / (1 + (1 + α) ^ 2) * ((qHat - qc) / sigma + α * (cHat - c)) := by rfl

/-- Section 3.5 deflected Polyak experiment (`α = 1`, `δ = 1`, `qHat = 21 / 10`, `cHat = 13 / 2`,
`c₀ = 1 / 10`, Figure 5(b)): reaches `c₃ ≥ 6` and exact optimality in 3 iterations. -/
theorem polyakDeflectedOneOne_three_steps :
    let step := fun c : ℝ ↦ polyakDeflectedStep c 1 1 (21 / 10) (diDualFun 1 1 c)
      (diPenaltySigma (diH 1 1 (diMinimizer 1 1 c))) (13 / 2)
    let c₁ := step (1 / 10)
    let c₂ := step c₁
    let c₃ := step c₂
    c₁ = 4098 / 1325 ∧ c₂ = 11063216 / 2126625 ∧ 6 ≤ c₃ ∧ c₃ < 13 / 2 ∧
    diH 1 1 (diMinimizer 1 1 c₃) = (0, 0) ∧ diDualFun 1 1 c₃ = 2 := by
  set step := fun c : ℝ ↦ polyakDeflectedStep c 1 1 (21 / 10) (diDualFun 1 1 c)
    (diPenaltySigma (diH 1 1 (diMinimizer 1 1 c))) (13 / 2)
  set c₁ := step (1 / 10)
  set c₂ := step c₁
  set c₃ := step c₂
  have hc₁ : c₁ = 4098 / 1325 := by
    dsimp [c₁, step]
    rw [diDualFun_one_one_apply (by norm_num), diH_diMinimizer_one_one (by norm_num),
      polyakDeflectedStep_apply]; norm_num
  have hc₂ : c₂ = 11063216 / 2126625 := by
    dsimp [c₂, step]
    rw [hc₁, diDualFun_one_one_apply (by norm_num), diH_diMinimizer_one_one (by norm_num),
      polyakDeflectedStep_apply]; norm_num
  have hc₃ : 6 ≤ c₃ ∧ c₃ < 13 / 2 := by
    dsimp [c₃, step]
    rw [hc₂, diDualFun_one_one_apply (by norm_num), diH_diMinimizer_one_one (by norm_num),
      polyakDeflectedStep_apply]
    constructor <;> norm_num
  refine ⟨hc₁, hc₂, hc₃.1, hc₃.2, ?_, ?_⟩
  · rw [diH_diMinimizer_one_one (by linarith [hc₃.1])]
    split_ifs <;> first | linarith [hc₃.1] | rfl
  · rw [diDualFun_one_one_apply (by linarith [hc₃.1])]
    split_ifs <;> linarith [hc₃.1]

/-- Explicit `deriv` formula for `diDualFun` on `(0, ∞)` (`Remark 3.5`, `PDP_DI.tex:1282`). -/
theorem deriv_diDualFun (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 < c) :
    deriv (diDualFun r₁ r₂) c = diPenaltySigma (diH r₁ r₂ (diMinimizer r₁ r₂ c)) :=
  (hasDerivAt_diDualFun r₁ r₂ hc).deriv

/-- **Remark 3.5 degeneracy characterization**: for `c > 0`,
`deriv (diDualFun r₁ r₂) c = 0` iff `cBar r₁ r₂ ≤ c`. -/
theorem deriv_diDualFun_eq_zero_iff (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 < c) :
    deriv (diDualFun r₁ r₂) c = 0 ↔ cBar r₁ r₂ ≤ c := by
  rw [deriv_diDualFun r₁ r₂ hc, diPenaltySigma_diMinimizer_eq_zero_iff hc.le]

/-- Specialization of `deriv_diDualFun_eq_zero_iff` to `(r₁, r₂) = (1, 1)` (`c > 0`):
`q'(c) = 0 ↔ 6 ≤ c`. -/
theorem deriv_diDualFun_one_one_eq_zero_iff {c : ℝ} (hc : 0 < c) :
    deriv (diDualFun 1 1) c = 0 ↔ 6 ≤ c := by
  rw [deriv_diDualFun_eq_zero_iff 1 1 hc, cBar_and_diMinVal_one_one.1]

/-- Pure Polyak penalty update `\eqref{PolyakStep1}` for Problem (P):
$c^+ = c + \frac{\bar{q} - q(c)}{\sigma(h(u_c))}$. -/
noncomputable def diPolyakStep (r₁ r₂ c : ℝ) : ℝ :=
  Optimization.polyakPenaltyStep c (diMinVal r₁ r₂) (diDualFun r₁ r₂ c)
    (diPenaltySigma (diH r₁ r₂ (diMinimizer r₁ r₂ c)))

/-- Definitional formula for `diPolyakStep`. -/
theorem diPolyakStep_def :
    diPolyakStep = fun r₁ r₂ c ↦
      Optimization.polyakPenaltyStep c (diMinVal r₁ r₂) (diDualFun r₁ r₂ c)
        (diPenaltySigma (diH r₁ r₂ (diMinimizer r₁ r₂ c))) := by rfl

/-- Evaluation formula for `diPolyakStep`. -/
@[simp, grind =]
theorem diPolyakStep_apply (r₁ r₂ c : ℝ) :
    diPolyakStep r₁ r₂ c =
      Optimization.polyakPenaltyStep c (diMinVal r₁ r₂) (diDualFun r₁ r₂ c)
        (diPenaltySigma (diH r₁ r₂ (diMinimizer r₁ r₂ c))) := by rfl

/-- **Remark 3.5 Polyak–Newton identity**: for `0 < c < cBar r₁ r₂`,
`diPolyakStep` coincides with Newton's root-finding step on `q(c) - diMinVal r₁ r₂ = 0`. -/
theorem diPolyakStep_eq_newton {r₁ r₂ c : ℝ} (hc : 0 < c) (hlt : c < cBar r₁ r₂) :
    diPolyakStep r₁ r₂ c =
      c - (diDualFun r₁ r₂ c - diMinVal r₁ r₂) / deriv (diDualFun r₁ r₂) c :=
  Optimization.polyakPenaltyStep_eq_newton (hasDerivAt_diDualFun r₁ r₂ hc)
    ((diPenaltySigma_diMinimizer_pos_iff hc.le).mpr hlt).ne'

/-- **Geometric tangent-line root property** (Section 3.5, Figure 5(a), `PDP_DI.tex:1272`): for
`0 < c < cBar r₁ r₂`, the tangent line to `diDualFun r₁ r₂` at `c` hits `diMinVal r₁ r₂` at
`diPolyakStep r₁ r₂ c`. -/
theorem tangent_diPolyakStep_eq {r₁ r₂ c : ℝ} (hc : 0 < c) (hlt : c < cBar r₁ r₂) :
    diDualFun r₁ r₂ c + deriv (diDualFun r₁ r₂) c * (diPolyakStep r₁ r₂ c - c) =
      diMinVal r₁ r₂ :=
  Optimization.tangent_polyakPenaltyStep_eq (hasDerivAt_diDualFun r₁ r₂ hc)
    ((diPenaltySigma_diMinimizer_pos_iff hc.le).mpr hlt).ne'

/-- **Region I terminal quadratic error halving**: for `(r₁, r₂) ∈ regionSet .I` and
`(2 / 3) * r₂ ≤ c < cBar r₁ r₂`, `diPolyakStep` halves the distance to `cBar r₁ r₂`. -/
theorem sub_diPolyakStep_mem_I_eq_half {r₁ r₂ c : ℝ} (hI : (r₁, r₂) ∈ regionSet .I)
    (hc_lo : (2 / 3 : ℝ) * r₂ ≤ c) (hc_hi : c < cBar r₁ r₂) :
    cBar r₁ r₂ - diPolyakStep r₁ r₂ c = (cBar r₁ r₂ - c) / 2 := by
  have hI' := (mem_regionSet_iff .I r₁ r₂).mp hI
  have hcBar_eq : cBar r₁ r₂ = 12 * r₁ - 6 * r₂ := by
    rw [cBar_eq_max_abs, abs_of_pos (by linarith [hI'.1, hI'.2.2])]
    rcases le_or_gt (-6 * r₁ + 4 * r₂) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg, max_eq_left (by linarith [hI'.1, hI'.2.2])]
    · rw [abs_of_pos hpos, max_eq_left (by linarith [hI'.1, hI'.2.2])]
  have hv : (r₁, r₂, c) ∈ VSet 6 :=
    (mem_VSet_iff_of_mem_I hI 6 c).mpr ⟨hc_lo, hcBar_eq ▸ hc_hi⟩
  have hq : diDualFun r₁ r₂ c = diMinVal r₁ r₂ - (1 / 24 : ℝ) * (cBar r₁ r₂ - c) ^ 2 := by
    rw [(diMinimizer_eq_of_mem_VSet hv).2.2.2, caseDual_six, diMinVal_def, hcBar_eq]; ring
  have hsig : diPenaltySigma (diH r₁ r₂ (diMinimizer r₁ r₂ c)) =
      2 * (1 / 24 : ℝ) * (cBar r₁ r₂ - c) := by
    rw [(diMinimizer_eq_of_mem_VSet hv).2.1, diH_caseControl, caseZTraj_six, diPenaltySigma_apply,
      abs_of_pos (by linarith [hcBar_eq ▸ hc_hi]), abs_zero, add_zero, hcBar_eq]; ring
  rw [diPolyakStep_apply, hq, hsig]
  exact Optimization.sub_polyakPenaltyStep_quadratic_eq_half (by norm_num) hc_hi

/-- **Linear `1 / 2` convergence rate on `[2 / 3, 6)`** for `(r₁, r₂) = (1, 1)` (Remark 3.5). -/
theorem sub_diPolyakStep_one_one_eq_half {c : ℝ} (hc_lo : (2 / 3 : ℝ) ≤ c) (hc_hi : c < 6) :
    6 - diPolyakStep 1 1 c = (6 - c) / 2 ∧ diPolyakStep 1 1 c = (c + 6) / 2 := by
  have hI : ((1 : ℝ), (1 : ℝ)) ∈ regionSet .I := by rw [mem_regionSet_iff]; norm_num
  have hcBar : cBar 1 1 = 6 := cBar_and_diMinVal_one_one.1
  have hhalf := sub_diPolyakStep_mem_I_eq_half hI (by linarith) (hcBar.symm ▸ hc_hi)
  rw [hcBar] at hhalf
  exact ⟨hhalf, by linarith⟩

/-- Pure Polyak–Newton iterate sequence for `(r₁, r₂) = (1, 1)` starting at `c₀ = 1 / 10`. -/
noncomputable def polyakOneOneSeq : ℕ → ℝ
  | 0 => 1 / 10
  | k + 1 => diPolyakStep 1 1 (polyakOneOneSeq k)

/-- Initial iterate `polyakOneOneSeq 0 = 1 / 10`. -/
@[simp, grind =]
theorem polyakOneOneSeq_zero : polyakOneOneSeq 0 = 1 / 10 := by rfl

/-- Step recurrence for `polyakOneOneSeq`. -/
@[simp, grind =]
theorem polyakOneOneSeq_succ (k : ℕ) :
    polyakOneOneSeq (k + 1) = diPolyakStep 1 1 (polyakOneOneSeq k) := by rfl

/-- First Polyak–Newton step from `c₀ = 1 / 10`: `polyakOneOneSeq 1 = 1193 / 1060 ∈ [2 / 3, 6)`. -/
theorem polyakOneOneSeq_one :
    polyakOneOneSeq 1 = 1193 / 1060 ∧
    (2 / 3 : ℝ) ≤ polyakOneOneSeq 1 ∧ polyakOneOneSeq 1 < 6 := by
  have h1 : polyakOneOneSeq 1 = 1193 / 1060 := by
    rw [polyakOneOneSeq_succ, polyakOneOneSeq_zero, diPolyakStep_apply,
      cBar_and_diMinVal_one_one.2, diDualFun_one_one_apply (by norm_num),
      diH_diMinimizer_one_one (by norm_num)]; norm_num
  rw [h1]; exact ⟨rfl, by norm_num, by norm_num⟩

/-- Exact closed-form formula for all Polyak–Newton iterates `k ≥ 1`:
$c_k = 6 - \frac{5167}{1060 \cdot 2^{k - 1}}$. -/
theorem polyakOneOneSeq_eq_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    polyakOneOneSeq k = 6 - 5167 / (1060 * (2 : ℝ) ^ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => rw [polyakOneOneSeq_one.1]; norm_num
  | succ m ih =>
    have hcm : polyakOneOneSeq (1 + m) = 6 - 5167 / (1060 * (2 : ℝ) ^ m) := by
      simpa using ih (Nat.le_add_right 1 m)
    have hpos_den : (0 : ℝ) < 1060 * (2 : ℝ) ^ m := by positivity
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hdiv : 5167 / (1060 * (2 : ℝ) ^ m) ≤ 5167 / 1060 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hdiv_pos : (0 : ℝ) < 5167 / (1060 * (2 : ℝ) ^ m) := div_pos (by norm_num) hpos_den
    have hstep :=
      (sub_diPolyakStep_one_one_eq_half (c := polyakOneOneSeq (1 + m)) (by linarith)
        (by linarith)).2
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, polyakOneOneSeq_succ, hstep, hcm,
      show (1 + m + 1) - 1 = m + 1 by omega, pow_succ]
    field_simp [hpos_den.ne']; ring

/-- Exact closed-form $\ell_\infty$ residual for all Polyak–Newton iterates `k ≥ 1`:
$\|h(u_k)\|_\infty = \frac{5167}{12720 \cdot 2^{k - 1}}$. -/
theorem diResLInf_polyakOneOneSeq_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    diResLInf (diH 1 1 (diMinimizer 1 1 (polyakOneOneSeq k))) =
      5167 / (12720 * (2 : ℝ) ^ (k - 1)) := by
  have hck := polyakOneOneSeq_eq_of_one_le hk
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
  have hdiv_le : 5167 / (1060 * (2 : ℝ) ^ (k - 1)) ≤ 5167 / 1060 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hdiv_pos : (0 : ℝ) < 5167 / (1060 * (2 : ℝ) ^ (k - 1)) :=
    div_pos (by norm_num) (by positivity)
  have hlo : (2 / 3 : ℝ) ≤ polyakOneOneSeq k := by linarith
  have hhi : polyakOneOneSeq k < 6 := by linarith
  rw [diH_diMinimizer_one_one (by linarith), ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlo),
    ite_eq_left_iff.mpr fun h ↦ absurd hhi h, diResLInf_apply,
    abs_of_pos (by linarith), abs_zero, max_eq_left (by linarith), hck]
  have hden : (1060 : ℝ) * (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  field_simp [hden]; ring

/-- **Verification of the 23-iteration claim** (`Remark 3.5`, `PDP_DI.tex:1282`): starting from
`c₀ = 1 / 10`, for every `k < 23` the residual satisfies `‖h(u_k)‖_∞ ≥ 10⁻⁷` (with
`6 - c₂₂ > 10⁻⁶`), whereas at `k = 23` one has `6 - c₂₃ < 2 × 10⁻⁶` and `‖h(u₂₃)‖_∞ < 10⁻⁷`. -/
theorem polyakOneOneSeq_twenty_three_iterations :
    (∀ k < 23, (10 : ℝ) ^ (-7 : ℤ) ≤
      diResLInf (diH 1 1 (diMinimizer 1 1 (polyakOneOneSeq k)))) ∧
    (10 : ℝ) ^ (-6 : ℤ) < 6 - polyakOneOneSeq 22 ∧
    6 - polyakOneOneSeq 23 < 2 * (10 : ℝ) ^ (-6 : ℤ) ∧
    diResLInf (diH 1 1 (diMinimizer 1 1 (polyakOneOneSeq 23))) < (10 : ℝ) ^ (-7 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [polyakOneOneSeq_zero, diH_diMinimizer_one_one (by norm_num)]; norm_num
    · rw [diResLInf_polyakOneOneSeq_of_one_le hkpos]
      have hpow : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ 21 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hge : 5167 / (12720 * (2 : ℝ) ^ 21) ≤ 5167 / (12720 * (2 : ℝ) ^ (k - 1)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hpow (by norm_num))
      exact (by norm_num : (10 : ℝ) ^ (-7 : ℤ) ≤ 5167 / (12720 * (2 : ℝ) ^ 21)).trans hge
  · rw [polyakOneOneSeq_eq_of_one_le (by omega : 1 ≤ 22)]; norm_num
  · rw [polyakOneOneSeq_eq_of_one_le (by omega : 1 ≤ 23)]; norm_num
  · rw [diResLInf_polyakOneOneSeq_of_one_le (by omega : 1 ≤ 23)]; norm_num

end Papers.arxiv_2606_06756
