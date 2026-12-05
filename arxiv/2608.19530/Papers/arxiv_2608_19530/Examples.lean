module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Kanghui He, Bart De
   Schutter, "On the Value Function of Infinite-Horizon Optimal Control of Piecewise Affine
   Systems", arXiv:2608.19530, https://arxiv.org/abs/2608.19530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19530.CitocDynamics
public import Papers.arxiv_2608_19530.ParametricLp
public import Papers.arxiv_2608_19530.PolicyPwa
public import Papers.arxiv_2608_19530.PolyhedralPwa

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4.3 Numerical Examples, Non-Necessity Counterexample, and Non-Vacuity Witness

Formalizes Section 4.3 (`\label{sec:suff}`, lines 443–482) of `arXiv:2608.19530v1`:
1. The 2D linear-quadratic-$\ell_1$ test system with $Q = B = I_2$,
   $A = \bigl[\begin{smallmatrix} 0.8 & 1 \\ 0 & 0.8 \end{smallmatrix}\bigr]$, $p = 1$, and
   $M = \kappa I_2$ ($R = M^\top Q B = \kappa I_2$), proving $\|M\|_\infty = |\kappa|$ and
   analyzing the one-step optimization `\eqref{eq:parametric_optimization}` on
   $\mathcal{X} = [-0.25, 0.25]^2$ across the regimes $\kappa \in [0, 1)$, $\kappa = 1$, and
   $\kappa > 1$.
2. The non-necessity counterexample (`\eqref{eq:dp_example}`, lines 453–480) with $M = 1.1 I_2$,
   $R = \mathrm{diag}(1.1, 1.1)$, and $\mathcal{X} = [-0.25, 0.25] \times [-0.05, 0.05]$, proving
   forward invariance under $u = 0$, the exact dynamic programming iterates $J_0, J_1, J_2, J_3$,
   stabilization $J_k = J_3$ for all $k \ge 3$, and piecewise-affinity of $J^\star_\infty = J_3$
   despite violating Assumption 4 (`\label{assum:M}`).
3. An intended-domain non-vacuity witness constructing a concrete `CitocProblem.WellPosed`
   instance on `sec4Prob (9 / 10)` over $[-0.25, 0.25]^2$ together with `OriginEquilibrium` and
   Assumptions 3–4.

## Main definitions

* `Papers.«arxiv-2608.19530».sec4A`, `Papers.«arxiv-2608.19530».sec4B`,
  `Papers.«arxiv-2608.19530».sec4Q`, `Papers.«arxiv-2608.19530».sec4M`,
  `Papers.«arxiv-2608.19530».sec4R`: Section 4.3 system and weight matrices.
* `Papers.«arxiv-2608.19530».sec4Box1` and `Papers.«arxiv-2608.19530».sec4Box2`: state constraint
  boxes $[-0.25, 0.25]^2$ and $[-0.25, 0.25] \times [-0.05, 0.05]$.
* `Papers.«arxiv-2608.19530».sec4Prob` and `Papers.«arxiv-2608.19530».sec4ProbNonNec`: CITOC
  problem instances for $\kappa \in \mathbb{R}$ and the $\kappa = 1.1$ non-necessity example.
* `Papers.«arxiv-2608.19530».sec4_wellPosed_witness`: concrete `CitocProblem.WellPosed` witness on
  `sec4Prob (9 / 10)` over `sec4Box1`.

## Main results

* `Papers.«arxiv-2608.19530».matrixDualNormOp_smul_one`: $\|\kappa I_n\|_q = |\kappa|$ for
  $n \ge 1$.
* `Papers.«arxiv-2608.19530».sec4_kappa_lt_one_deadbeat`,
  `Papers.«arxiv-2608.19530».sec4_kappa_eq_one_deadbeat`, and
  `Papers.«arxiv-2608.19530».sec4_kappa_gt_one_no_deadbeat`: one-step deadbeat analysis for
  $\kappa \in [0, 1)$, $\kappa = 1$, and $\kappa > 1$.
* `Papers.«arxiv-2608.19530».sec4_dpValue_zero` through
  `Papers.«arxiv-2608.19530».sec4_dpValue_succ_three` and
  `Papers.«arxiv-2608.19530».sec4_nonNec_value_isPiecewiseAffineOn`: exact DP convergence
  $J_k = J_3$ ($k \ge 3$) and piecewise-affinity of $J^\star_\infty$ for $M = 1.1 I_2$.

## Source correspondence

* `root.tex`, Section 4.3 (`\label{sec:suff}`, lines 443–482):
  - Numerical test setup with $Q = B = I_2$, $a_1 = 0.8$, $a_2 = 1$,
    $\mathcal{X} = [-0.25, 0.25]^2$, and $M = \kappa I_2$ (lines 443–450).
  - Non-necessity counterexample with $\mathcal{X} = [-0.25, 0.25] \times [-0.05, 0.05]$,
    $M = 1.1 I_2$, $R = \mathrm{diag}(1.1, 1.1)$, and `\eqref{eq:dp_example}` (lines 453–480).
-/

public section

open Set Matrix

namespace Papers.arxiv_2608_19530

/-! ### Section 4.3 Numerical Example Setup (`root.tex`, lines 443–450) -/

/-- State transition matrix
$A = \bigl[\begin{smallmatrix} 0.8 & 1 \\ 0 & 0.8 \end{smallmatrix}\bigr]$ in Section 4.3
(`root.tex`, line 444). -/
noncomputable def sec4A : Matrix (Fin 2) (Fin 2) ℝ := !![(4 / 5 : ℝ), 1; 0, (4 / 5 : ℝ)]

/-- Input matrix $B = I_2$ in Section 4.3 (`root.tex`, line 444). -/
def sec4B : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- State weight matrix $Q = I_2$ in Section 4.3 (`root.tex`, line 444). -/
def sec4Q : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Auxiliary matrix $M = \kappa I_2$ in Assumption 4 (`root.tex`, line 444). -/
noncomputable def sec4M (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Input weight matrix $R = M^\top Q B = \kappa I_2$ (`root.tex`, lines 308, 444). -/
noncomputable def sec4R (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)

@[simp]
theorem sec4A_mulVec_zero (x : Fin 2 → ℝ) :
    (sec4A *ᵥ x) 0 = (4 / 5 : ℝ) * x 0 + x 1 := by
  simp [sec4A, mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem sec4A_mulVec_one (x : Fin 2 → ℝ) :
    (sec4A *ᵥ x) 1 = (4 / 5 : ℝ) * x 1 := by
  simp [sec4A, mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem sec4B_mulVec (u : Fin 2 → ℝ) : sec4B *ᵥ u = u :=
  one_mulVec u

@[simp]
theorem sec4Q_mulVec (x : Fin 2 → ℝ) : sec4Q *ᵥ x = x :=
  one_mulVec x

/-- Full column rank of $Q = I_2$. -/
theorem sec4Q_injective : Function.Injective sec4Q.mulVec := by
  intro x y hxy
  simpa using hxy

/-- Verification of $R = M^\top Q B = \kappa I_2$. -/
theorem sec4R_eq_transpose_mul (κ : ℝ) :
    (sec4M κ)ᵀ * sec4Q * sec4B = sec4R κ := by
  simp [sec4M, sec4Q, sec4B, sec4R]

/-- Induced matrix $q$-norm of a scalar multiple of the identity:
$\|\kappa I_n\|_q = |\kappa|$ for $n \ge 1$. -/
theorem matrixDualNormOp_smul_one {n : ℕ} (hn : 0 < n) (p : StageNormType) (κ : ℝ) :
    matrixDualNormOp p (κ • (1 : Matrix (Fin n) (Fin n) ℝ)) = |κ| := by
  let M : Matrix (Fin n) (Fin n) ℝ := κ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hmul : ∀ s : Fin n → ℝ, M *ᵥ s = κ • s := fun s ↦ by
    simp [M, smul_mulVec]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, ⟨0, by simp, by simp⟩⟩
    · rintro r ⟨s, hs, rfl⟩
      rw [hmul, stageNorm_smul]
      calc
        |κ| * stageNorm p.dual s ≤ |κ| * 1 :=
          mul_le_mul_of_nonneg_left hs (abs_nonneg κ)
        _ = |κ| := mul_one |κ|
  · let e₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    have he₀_norm : stageNorm p.dual e₀ ≤ 1 := by
      cases hq : p.dual with
      | l1 =>
        rw [stageNorm_l1_eq]
        have hsum : (∑ i : Fin n, |e₀ i|) = 1 := by
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp [e₀]
          · intro j _ hj
            simp [e₀, Pi.single_eq_of_ne hj]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        exact hsum.le
      | linf =>
        rw [stageNorm_linf_le_iff zero_le_one]
        intro i
        dsimp [e₀]
        by_cases hi : i = ⟨0, hn⟩
        · subst hi
          simp
        · simp [Pi.single_eq_of_ne hi]
    apply le_csSup
    · refine ⟨|κ|, ?_⟩
      rintro r ⟨s, hs, rfl⟩
      rw [hmul, stageNorm_smul]
      calc
        |κ| * stageNorm p.dual s ≤ |κ| * 1 :=
          mul_le_mul_of_nonneg_left hs (abs_nonneg κ)
        _ = |κ| := mul_one |κ|
    · refine ⟨e₀, he₀_norm, ?_⟩
      rw [hmul, stageNorm_smul]
      have he₀_eq : stageNorm p.dual e₀ = 1 := by
        apply le_antisymm he₀_norm
        calc
          (1 : ℝ) = |e₀ ⟨0, hn⟩| := by simp [e₀]
          _ ≤ stageNorm p.dual e₀ := abs_apply_le_stageNorm p.dual e₀ ⟨0, hn⟩
      rw [he₀_eq, mul_one]

/-- For $M = \kappa I_2$, $\|M\|_\infty = |\kappa|$. -/
theorem matrixDualNormOp_l1_sec4M (κ : ℝ) :
    matrixDualNormOp .l1 (sec4M κ) = |κ| :=
  matrixDualNormOp_smul_one (by omega) .l1 κ

/-- Assumption 4 (`\|M\|_\infty \le 1`) holds for $M = 0.9 I_2$ and $M = I_2$, and fails for
$M = 1.1 I_2$ (`root.tex`, lines 444, 456). -/
theorem sec4M_assumption4_cases :
    matrixDualNormOp .l1 (sec4M (9 / 10)) ≤ 1 ∧
      matrixDualNormOp .l1 (sec4M 1) ≤ 1 ∧
      ¬ matrixDualNormOp .l1 (sec4M (11 / 10)) ≤ 1 := by
  rw [matrixDualNormOp_l1_sec4M, matrixDualNormOp_l1_sec4M, matrixDualNormOp_l1_sec4M]
  norm_num

/-- First state box $\mathcal{X}_1 = [-0.25, 0.25]^2$ (`root.tex`, line 444). -/
def sec4Box1 : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | |x 0| ≤ (1 / 4 : ℝ) ∧ |x 1| ≤ (1 / 4 : ℝ)}

theorem sec4Box1_isMixedPolyhedron : IsMixedPolyhedron sec4Box1 := by
  have heq : sec4Box1 =
      {x : Fin 2 → ℝ | ∀ i : Fin 2, (-(1 / 4 : ℝ)) ≤ x i ∧ x i ≤ (1 / 4 : ℝ)} := by
    ext x
    simp only [sec4Box1, mem_ofPred_eq, Fin.forall_fin_two, abs_le]
  rw [heq]
  exact isMixedPolyhedron_box _ _

theorem sec4Box1_isPolyhedralSet : IsPolyhedralSet sec4Box1 :=
  isPolyhedralSet_of_isMixedPolyhedron sec4Box1_isMixedPolyhedron
    ⟨0, by simp [sec4Box1]⟩

/-- One-step objective $q_\kappa(x, u) = \|Ru\|_1 + \|Q(Ax + Bu)\|_1$ in
`\eqref{eq:parametric_optimization}` (`root.tex`, line 317) for $Q = B = I_2$, $R = \kappa I_2$. -/
noncomputable def sec4OneStepObj (κ : ℝ) (x u : Fin 2 → ℝ) : ℝ :=
  stageNorm .l1 (sec4R κ *ᵥ u) + stageNorm .l1 (sec4Q *ᵥ (sec4A *ᵥ x + sec4B *ᵥ u))

theorem sec4OneStepObj_eq (κ : ℝ) (x u : Fin 2 → ℝ) :
    sec4OneStepObj κ x u =
      |κ| * (|u 0| + |u 1|) +
        |(4 / 5 : ℝ) * x 0 + x 1 + u 0| + |(4 / 5 : ℝ) * x 1 + u 1| := by
  simp only [sec4OneStepObj, sec4R, sec4Q_mulVec, sec4B_mulVec, smul_mulVec, one_mulVec,
    stageNorm_smul, stageNorm_l1_eq, Fin.sum_univ_two, Pi.add_apply, sec4A_mulVec_zero,
    sec4A_mulVec_one]
  ring

@[simp]
theorem sec4OneStepObj_deadbeat (κ : ℝ) (x : Fin 2 → ℝ) :
    sec4OneStepObj κ x (-(sec4A *ᵥ x)) = |κ| * stageNorm .l1 (sec4A *ᵥ x) := by
  simp only [sec4OneStepObj, sec4R, sec4B_mulVec, sec4Q_mulVec, smul_mulVec, one_mulVec,
    stageNorm_smul, add_neg_cancel, stageNorm_zero, add_zero]
  have hneg : stageNorm .l1 (-(sec4A *ᵥ x)) = stageNorm .l1 (sec4A *ᵥ x) := by
    simp
  rw [hneg]

private theorem sec4_abs_tri_zero (x u : Fin 2 → ℝ) :
    |(4 / 5 : ℝ) * x 0 + x 1| ≤ |(4 / 5 : ℝ) * x 0 + x 1 + u 0| + |u 0| := by
  have h := abs_add_le ((4 / 5 : ℝ) * x 0 + x 1 + u 0) (-u 0)
  simpa using h

private theorem sec4_abs_tri_one (x u : Fin 2 → ℝ) :
    |(4 / 5 : ℝ) * x 1| ≤ |(4 / 5 : ℝ) * x 1 + u 1| + |u 1| := by
  have h := abs_add_le ((4 / 5 : ℝ) * x 1 + u 1) (-u 1)
  simpa using h

/-- For $0 \le \kappa < 1$ (in particular $\kappa = 0.9$) and every $x \in [-0.25, 0.25]^2$,
$u^\star = -Ax$ steers the next state to $0$ and is the unique minimizer of
`\eqref{eq:parametric_optimization}` (`root.tex`, lines 446–448). -/
theorem sec4_kappa_lt_one_deadbeat {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    {x : Fin 2 → ℝ} (_hx : x ∈ sec4Box1) :
    sec4A *ᵥ x + sec4B *ᵥ (-(sec4A *ᵥ x)) = 0 ∧
      (∀ u : Fin 2 → ℝ, sec4OneStepObj κ x (-(sec4A *ᵥ x)) ≤ sec4OneStepObj κ x u) ∧
      (∀ u : Fin 2 → ℝ,
        sec4OneStepObj κ x u = sec4OneStepObj κ x (-(sec4A *ᵥ x)) → u = -(sec4A *ᵥ x)) := by
  refine ⟨by simp, fun u ↦ ?_, fun u hu ↦ ?_⟩
  · rw [sec4OneStepObj_deadbeat, sec4OneStepObj_eq, abs_of_nonneg hκ0, stageNorm_l1_eq,
      Fin.sum_univ_two, sec4A_mulVec_zero, sec4A_mulVec_one]
    have ht0 := sec4_abs_tri_zero x u
    have ht1 := sec4_abs_tri_one x u
    nlinarith [abs_nonneg ((4 / 5 : ℝ) * x 0 + x 1 + u 0),
      abs_nonneg ((4 / 5 : ℝ) * x 1 + u 1)]
  · rw [sec4OneStepObj_deadbeat, sec4OneStepObj_eq, abs_of_nonneg hκ0, stageNorm_l1_eq,
      Fin.sum_univ_two, sec4A_mulVec_zero, sec4A_mulVec_one] at hu
    have ht0 := sec4_abs_tri_zero x u
    have ht1 := sec4_abs_tri_one x u
    have hrem : (1 - κ) * (|(4 / 5 : ℝ) * x 0 + x 1 + u 0| + |(4 / 5 : ℝ) * x 1 + u 1|) ≤ 0 := by
      nlinarith
    have hsum0 : |(4 / 5 : ℝ) * x 0 + x 1 + u 0| + |(4 / 5 : ℝ) * x 1 + u 1| ≤ 0 := by
      nlinarith [sub_pos.mpr hκ1]
    have hz0 : (4 / 5 : ℝ) * x 0 + x 1 + u 0 = 0 :=
      abs_nonpos_iff.mp (by linarith [abs_nonneg ((4 / 5 : ℝ) * x 1 + u 1)])
    have hz1 : (4 / 5 : ℝ) * x 1 + u 1 = 0 :=
      abs_nonpos_iff.mp (by linarith [abs_nonneg ((4 / 5 : ℝ) * x 0 + x 1 + u 0)])
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.neg_apply, sec4A_mulVec_zero]
      linarith
    · simp only [Fin.mk_one, Pi.neg_apply, sec4A_mulVec_one]
      linarith

/-- For $\kappa = 1$ and every $x \in [-0.25, 0.25]^2$, $u^\star = -Ax$ steers the next state to
$0$ and minimizes `\eqref{eq:parametric_optimization}`, while $u = 0$ also attains the same
minimum (`root.tex`, lines 447–449). -/
theorem sec4_kappa_eq_one_deadbeat {x : Fin 2 → ℝ} (_hx : x ∈ sec4Box1) :
    sec4A *ᵥ x + sec4B *ᵥ (-(sec4A *ᵥ x)) = 0 ∧
      (∀ u : Fin 2 → ℝ, sec4OneStepObj 1 x (-(sec4A *ᵥ x)) ≤ sec4OneStepObj 1 x u) ∧
      sec4OneStepObj 1 x 0 = sec4OneStepObj 1 x (-(sec4A *ᵥ x)) := by
  refine ⟨by simp, fun u ↦ ?_, ?_⟩
  · rw [sec4OneStepObj_deadbeat, sec4OneStepObj_eq, abs_one, one_mul, stageNorm_l1_eq,
      Fin.sum_univ_two, sec4A_mulVec_zero, sec4A_mulVec_one]
    have ht0 := sec4_abs_tri_zero x u
    have ht1 := sec4_abs_tri_one x u
    linarith
  · simp [sec4OneStepObj, sec4R, sec4B_mulVec, sec4Q]

/-- For $\kappa > 1$, $u = 0$ is the unique minimizer of `\eqref{eq:parametric_optimization}`, so
the deadbeat set where an optimizer steers the next state to $0$ collapses to $\{0\}$
(`root.tex`, lines 448–449). -/
theorem sec4_kappa_gt_one_no_deadbeat {κ : ℝ} (hκ1 : 1 < κ) (x : Fin 2 → ℝ) :
    (∀ u : Fin 2 → ℝ, sec4OneStepObj κ x 0 ≤ sec4OneStepObj κ x u) ∧
      (∀ u : Fin 2 → ℝ, sec4OneStepObj κ x u = sec4OneStepObj κ x 0 → u = 0) ∧
      (sec4A *ᵥ x + sec4B *ᵥ (0 : Fin 2 → ℝ) = 0 ↔ x = 0) := by
  have hκ0 : 0 < κ := lt_trans zero_lt_one hκ1
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · rw [sec4OneStepObj_eq, sec4OneStepObj_eq, abs_of_pos hκ0]
    simp only [Pi.zero_apply, abs_zero, add_zero, mul_zero, zero_add]
    have ht0 := sec4_abs_tri_zero x u
    have ht1 := sec4_abs_tri_one x u
    nlinarith [abs_nonneg (u 0), abs_nonneg (u 1)]
  · rw [sec4OneStepObj_eq, sec4OneStepObj_eq, abs_of_pos hκ0] at hu
    simp only [Pi.zero_apply, abs_zero, add_zero, mul_zero, zero_add] at hu
    have ht0 := sec4_abs_tri_zero x u
    have ht1 := sec4_abs_tri_one x u
    have hu0_sum : |u 0| + |u 1| ≤ 0 := by
      nlinarith [sub_pos.mpr hκ1]
    have hu0 : u 0 = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (u 1)])
    have hu1 : u 1 = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (u 0)])
    ext i
    fin_cases i <;> assumption
  · constructor
    · intro hAx
      have h0 : (sec4A *ᵥ x) 0 = 0 := by
        simpa using congr_fun hAx 0
      have h1 : (sec4A *ᵥ x) 1 = 0 := by
        simpa using congr_fun hAx 1
      rw [sec4A_mulVec_zero] at h0
      rw [sec4A_mulVec_one] at h1
      ext i
      fin_cases i <;> simp <;> linarith
    · rintro rfl
      simp

/-! ### Non-Necessity Counterexample (`root.tex`, lines 453–480) -/

/-- Narrowed state box $\mathcal{X}_2 = [-0.25, 0.25] \times [-0.05, 0.05]$ for the
$M = 1.1 I_2$ non-necessity counterexample (`root.tex`, line 456). -/
def sec4Box2 : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | |x 0| ≤ (1 / 4 : ℝ) ∧ |x 1| ≤ (1 / 20 : ℝ)}

theorem sec4Box2_isMixedPolyhedron : IsMixedPolyhedron sec4Box2 := by
  have heq : sec4Box2 =
      {x : Fin 2 → ℝ |
        ∀ i : Fin 2,
          (![-(1 / 4 : ℝ), -(1 / 20 : ℝ)] i) ≤ x i ∧
            x i ≤ (![(1 / 4 : ℝ), (1 / 20 : ℝ)] i)} := by
    ext x
    simp only [sec4Box2, mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_le]
  rw [heq]
  exact isMixedPolyhedron_box _ _

theorem sec4Box2_isPolyhedralSet : IsPolyhedralSet sec4Box2 :=
  isPolyhedralSet_of_isMixedPolyhedron sec4Box2_isMixedPolyhedron
    ⟨0, by simp [sec4Box2]⟩

/-- Forward invariance of $\mathcal{X}_2 = [-0.25, 0.25] \times [-0.05, 0.05]$ under the
autonomous dynamics $x \mapsto Ax$: $|0.8 x_1 + x_2| \le 0.2 + 0.05 = 0.25$ and
$|0.8 x_2| \le 0.04 \le 0.05$. -/
theorem sec4Box2_invariant {x : Fin 2 → ℝ} (hx : x ∈ sec4Box2) :
    sec4A *ᵥ x ∈ sec4Box2 := by
  rcases hx with ⟨hx0, hx1⟩
  refine ⟨?_, ?_⟩
  · rw [sec4A_mulVec_zero]
    calc
      |(4 / 5 : ℝ) * x 0 + x 1| ≤ |(4 / 5 : ℝ) * x 0| + |x 1| := abs_add_le _ _
      _ = (4 / 5 : ℝ) * |x 0| + |x 1| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
      _ ≤ (4 / 5 : ℝ) * (1 / 4 : ℝ) + (1 / 20 : ℝ) := by linarith
      _ = (1 / 4 : ℝ) := by norm_num
  · rw [sec4A_mulVec_one]
    calc
      |(4 / 5 : ℝ) * x 1| = (4 / 5 : ℝ) * |x 1| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
      _ ≤ (4 / 5 : ℝ) * (1 / 20 : ℝ) := by linarith
      _ ≤ (1 / 20 : ℝ) := by norm_num

private def sec4ProjState : Matrix (Fin 2) (Fin (2 + 2)) ℝ :=
  Matrix.of fun i j ↦ if j = Fin.castAdd 2 i then 1 else 0

private theorem sec4ProjState_mulVec (xu : Fin (2 + 2) → ℝ) (i : Fin 2) :
    (sec4ProjState *ᵥ xu) i = xu (Fin.castAdd 2 i) := by
  simp [sec4ProjState, mulVec, dotProduct]

private theorem sec4ProjState_stack (x u : Fin 2 → ℝ) :
    sec4ProjState *ᵥ stackStateInput x u = x := by
  ext i
  rw [sec4ProjState_mulVec, stackStateInput_castAdd]

private def sec4JointDomain2 : Set (Fin (2 + 2) → ℝ) :=
  {xu : Fin (2 + 2) → ℝ | sec4ProjState *ᵥ xu + 0 ∈ sec4Box2}

private theorem sec4JointDomain2_mem_iff (x u : Fin 2 → ℝ) :
    stackStateInput x u ∈ sec4JointDomain2 ↔ x ∈ sec4Box2 := by
  simp [sec4JointDomain2, sec4ProjState_stack]

private noncomputable def sec4Sys2 : PwaSystem 2 2 where
  numRegions := 1
  jointRegions := fun _ ↦ sec4JointDomain2
  stateMat := fun _ ↦ sec4A
  inputMat := fun _ ↦ sec4B
  offset := fun _ ↦ 0
  partition_valid :=
    isPolyhedralPartition_iff.mpr
      ⟨Nat.zero_lt_one,
        fun _ ↦ isMixedPolyhedron_preimage_affine sec4Box2_isMixedPolyhedron sec4ProjState 0,
        fun _ ↦ ⟨stackStateInput 0 0, by rw [sec4JointDomain2_mem_iff]; simp [sec4Box2]⟩,
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
        rfl⟩

/-- CITOC problem instance for the Section 4.3 non-necessity counterexample with
$M = 1.1 I_2$, $R = \mathrm{diag}(1.1, 1.1)$, and $\mathcal{X} = \mathcal{X}_2$
(`root.tex`, line 456). -/
noncomputable def sec4ProbNonNec : CitocProblem 2 2 2 2 where
  sys := sec4Sys2
  normType := .l1
  Q := sec4Q
  R := sec4R (11 / 10)

private theorem sec4Sys2_eval (x u : Fin 2 → ℝ) (hx : x ∈ sec4Box2) :
    sec4Sys2.eval x u = sec4A *ᵥ x + u := by
  have hmem : stackStateInput x u ∈ sec4Sys2.jointRegions ⟨0, Nat.zero_lt_one⟩ :=
    (sec4JointDomain2_mem_iff x u).mpr hx
  rw [sec4Sys2.eval_eq_of_mem hmem]
  simp [sec4Sys2]

private theorem sec4ProbNonNec_dpFeasibleSet (k : ℕ) :
    sec4ProbNonNec.dpFeasibleSet k = sec4Box2 := by
  induction k with
  | zero =>
    ext x
    rw [CitocProblem.mem_dpFeasibleSet_zero_iff]
    simp only [PwaSystem.mem_domain_iff, sec4ProbNonNec, sec4Sys2, exists_const,
      sec4JointDomain2_mem_iff]
  | succ k ih =>
    ext x
    rw [CitocProblem.mem_dpFeasibleSet_succ_iff, ih]
    simp only [PwaSystem.mem_domain_iff, sec4ProbNonNec, sec4Sys2, exists_const,
      sec4JointDomain2_mem_iff]
    constructor
    · rintro ⟨u, hx, _⟩
      exact hx
    · intro hx
      refine ⟨0, hx, ?_⟩
      change sec4Sys2.eval x 0 ∈ sec4Box2
      rw [sec4Sys2_eval x 0 hx, add_zero]
      exact sec4Box2_invariant hx

private theorem sec4ProbNonNec_stageCost (x u : Fin 2 → ℝ) :
    stageCost sec4ProbNonNec.normType sec4ProbNonNec.Q sec4ProbNonNec.R x u =
      stageNorm .l1 x + (11 / 10 : ℝ) * stageNorm .l1 u := by
  rw [stageCost_def]
  simp only [sec4ProbNonNec, sec4Q_mulVec, sec4R, smul_mulVec, one_mulVec, stageNorm_smul]
  norm_num

/-- Initial DP value $J_0(x) = 0$ (`\eqref{eq:dp_example}`, line 459). -/
theorem sec4_dpValue_zero (x : Fin 2 → ℝ) :
    sec4ProbNonNec.dpValue 0 x = 0 :=
  CitocProblem.dpValue_zero sec4ProbNonNec x

/-- First DP iterate $J_1(x) = \|x\|_1$ on $\mathcal{X}_2$, attained at $\mu_1(x) = 0$
(`\eqref{eq:dp_example}`, line 460). -/
theorem sec4_dpValue_one {x : Fin 2 → ℝ} (hx : x ∈ sec4Box2) :
    sec4ProbNonNec.dpValue 1 x = stageNorm .l1 x := by
  rw [CitocProblem.dpValue_succ]
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨u, _, _, rfl⟩
      exact add_nonneg (stageCost_nonneg _ _ _ _ _) le_rfl
    · refine ⟨0, ?_, ?_, ?_⟩
      · rw [PwaSystem.mem_domain_iff]
        refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
        change stackStateInput x 0 ∈ sec4Sys2.jointRegions ⟨0, Nat.zero_lt_one⟩
        exact (sec4JointDomain2_mem_iff x 0).mpr hx
      · rw [sec4ProbNonNec_dpFeasibleSet]
        change sec4Sys2.eval x 0 ∈ sec4Box2
        rw [sec4Sys2_eval x 0 hx, add_zero]
        exact sec4Box2_invariant hx
      · rw [sec4ProbNonNec_stageCost]
        simp
  · apply le_csInf
    · refine ⟨stageNorm .l1 x, 0, ?_, ?_, ?_⟩
      · rw [PwaSystem.mem_domain_iff]
        refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
        change stackStateInput x 0 ∈ sec4Sys2.jointRegions ⟨0, Nat.zero_lt_one⟩
        exact (sec4JointDomain2_mem_iff x 0).mpr hx
      · rw [sec4ProbNonNec_dpFeasibleSet]
        change sec4Sys2.eval x 0 ∈ sec4Box2
        rw [sec4Sys2_eval x 0 hx, add_zero]
        exact sec4Box2_invariant hx
      · rw [sec4ProbNonNec_stageCost]
        simp
    · rintro r ⟨u, _, _, rfl⟩
      rw [sec4ProbNonNec_stageCost, sec4_dpValue_zero, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (stageNorm_nonneg _ _))

private theorem sec4_stageNorm_mulVec_le (x u : Fin 2 → ℝ) :
    stageNorm .l1 (sec4A *ᵥ x) ≤ stageNorm .l1 (sec4A *ᵥ x + u) + stageNorm .l1 u := by
  have htri : stageNorm .l1 (sec4A *ᵥ x) ≤
      stageNorm .l1 (sec4A *ᵥ x + u) + stageNorm .l1 (-u) := by
    simpa using stageNorm_add_le .l1 (sec4A *ᵥ x + u) (-u)
  have hneg : stageNorm .l1 (-u) = stageNorm .l1 u := by
    simp
  rwa [hneg] at htri

/-- Second DP iterate $J_2(x) = \|x\|_1 + \|Ax\|_1$ on $\mathcal{X}_2$, attained at
$\mu_2(x) = 0$ (`\eqref{eq:dp_example}`, line 461). -/
theorem sec4_dpValue_two {x : Fin 2 → ℝ} (hx : x ∈ sec4Box2) :
    sec4ProbNonNec.dpValue 2 x = stageNorm .l1 x + stageNorm .l1 (sec4A *ᵥ x) := by
  rw [CitocProblem.dpValue_succ]
  have h0_feas : stackStateInput x 0 ∈ sec4ProbNonNec.sys.domain ∧
      sec4ProbNonNec.sys.eval x 0 ∈ sec4ProbNonNec.dpFeasibleSet 1 := by
    refine ⟨?_, ?_⟩
    · rw [PwaSystem.mem_domain_iff]
      refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
      change stackStateInput x 0 ∈ sec4Sys2.jointRegions ⟨0, Nat.zero_lt_one⟩
      exact (sec4JointDomain2_mem_iff x 0).mpr hx
    · rw [sec4ProbNonNec_dpFeasibleSet]
      change sec4Sys2.eval x 0 ∈ sec4Box2
      rw [sec4Sys2_eval x 0 hx, add_zero]
      exact sec4Box2_invariant hx
  have h0_val : stageCost sec4ProbNonNec.normType sec4ProbNonNec.Q sec4ProbNonNec.R x 0 +
      sec4ProbNonNec.dpValue 1 (sec4ProbNonNec.sys.eval x 0) =
      stageNorm .l1 x + stageNorm .l1 (sec4A *ᵥ x) := by
    rw [sec4ProbNonNec_stageCost]
    have hev : sec4ProbNonNec.sys.eval x 0 = sec4A *ᵥ x := by
      change sec4Sys2.eval x 0 = sec4A *ᵥ x
      rw [sec4Sys2_eval x 0 hx, add_zero]
    rw [hev, sec4_dpValue_one (sec4Box2_invariant hx)]
    simp
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨u, _, hu1, rfl⟩
      have hz_mem : sec4ProbNonNec.sys.eval x u ∈ sec4Box2 := by
        rwa [sec4ProbNonNec_dpFeasibleSet] at hu1
      rw [sec4_dpValue_one hz_mem]
      exact add_nonneg (stageCost_nonneg _ _ _ _ _) (stageNorm_nonneg _ _)
    · exact ⟨0, h0_feas.1, h0_feas.2, h0_val.symm⟩
  · apply le_csInf
    · exact ⟨_, 0, h0_feas.1, h0_feas.2, h0_val.symm⟩
    · rintro r ⟨u, _, hu1, rfl⟩
      have hz_mem : sec4A *ᵥ x + u ∈ sec4Box2 := by
        rw [sec4ProbNonNec_dpFeasibleSet] at hu1
        change sec4Sys2.eval x u ∈ sec4Box2 at hu1
        rwa [sec4Sys2_eval x u hx] at hu1
      have hev : sec4ProbNonNec.sys.eval x u = sec4A *ᵥ x + u := sec4Sys2_eval x u hx
      rw [sec4ProbNonNec_stageCost, hev, sec4_dpValue_one hz_mem]
      have htri := sec4_stageNorm_mulVec_le x u
      linarith [stageNorm_nonneg .l1 u]

private theorem sec4_twoStep_l1_lower (z : Fin 2 → ℝ) :
    (11 / 10 : ℝ) * stageNorm .l1 z ≤ stageNorm .l1 z + stageNorm .l1 (sec4A *ᵥ z) := by
  simp only [stageNorm_l1_eq, Fin.sum_univ_two, sec4A_mulVec_zero, sec4A_mulVec_one]
  have hrev : (4 / 5 : ℝ) * |z 0| ≤ |(4 / 5 : ℝ) * z 0 + z 1| + |z 1| := by
    have h1 := abs_add_le ((4 / 5 : ℝ) * z 0 + z 1) (-z 1)
    have h2 : |(4 / 5 : ℝ) * z 0| = (4 / 5 : ℝ) * |z 0| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    have h3 : |(4 / 5 : ℝ) * z 0 + z 1 + -z 1| = |(4 / 5 : ℝ) * z 0| := by
      congr 1
      ring
    rw [h3, h2, abs_neg] at h1
    exact h1
  have h45 : |(4 / 5 : ℝ) * z 1| = (4 / 5 : ℝ) * |z 1| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
  rw [h45]
  linarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg ((4 / 5 : ℝ) * z 0 + z 1)]

/-- Third DP iterate $J_3(x) = \|x\|_1 + \|RAx\|_1$ on $\mathcal{X}_2$, attained at
$u^\star = -Ax$ (`root.tex`, lines 466–476). -/
theorem sec4_dpValue_three {x : Fin 2 → ℝ} (hx : x ∈ sec4Box2) :
    sec4ProbNonNec.dpValue 3 x =
      stageNorm .l1 x + stageNorm .l1 (sec4R (11 / 10) *ᵥ (sec4A *ᵥ x)) := by
  rw [CitocProblem.dpValue_succ]
  let uStar : Fin 2 → ℝ := -(sec4A *ᵥ x)
  have huStar_feas : stackStateInput x uStar ∈ sec4ProbNonNec.sys.domain ∧
      sec4ProbNonNec.sys.eval x uStar ∈ sec4ProbNonNec.dpFeasibleSet 2 := by
    refine ⟨?_, ?_⟩
    · rw [PwaSystem.mem_domain_iff]
      refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
      change stackStateInput x uStar ∈ sec4Sys2.jointRegions ⟨0, Nat.zero_lt_one⟩
      exact (sec4JointDomain2_mem_iff x uStar).mpr hx
    · rw [sec4ProbNonNec_dpFeasibleSet]
      change sec4Sys2.eval x uStar ∈ sec4Box2
      rw [sec4Sys2_eval x uStar hx]
      simp [uStar, sec4Box2]
  have huStar_val : stageCost sec4ProbNonNec.normType sec4ProbNonNec.Q sec4ProbNonNec.R x uStar +
      sec4ProbNonNec.dpValue 2 (sec4ProbNonNec.sys.eval x uStar) =
      stageNorm .l1 x + stageNorm .l1 (sec4R (11 / 10) *ᵥ (sec4A *ᵥ x)) := by
    rw [sec4ProbNonNec_stageCost]
    have hev : sec4ProbNonNec.sys.eval x uStar = 0 := by
      change sec4Sys2.eval x uStar = 0
      rw [sec4Sys2_eval x uStar hx]
      simp [uStar]
    rw [hev, sec4_dpValue_two (by simp [sec4Box2])]
    have huStar_norm : stageNorm .l1 uStar = stageNorm .l1 (sec4A *ᵥ x) := by
      simp [uStar]
    rw [huStar_norm]
    simp [sec4R, smul_mulVec, stageNorm_smul]
    norm_num
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨u, _, hu2, rfl⟩
      have hz_mem : sec4ProbNonNec.sys.eval x u ∈ sec4Box2 := by
        rwa [sec4ProbNonNec_dpFeasibleSet] at hu2
      rw [sec4_dpValue_two hz_mem]
      exact add_nonneg (stageCost_nonneg _ _ _ _ _)
        (add_nonneg (stageNorm_nonneg _ _) (stageNorm_nonneg _ _))
    · exact ⟨uStar, huStar_feas.1, huStar_feas.2, huStar_val.symm⟩
  · apply le_csInf
    · exact ⟨_, uStar, huStar_feas.1, huStar_feas.2, huStar_val.symm⟩
    · rintro r ⟨u, _, hu2, rfl⟩
      have hz_mem : sec4A *ᵥ x + u ∈ sec4Box2 := by
        rw [sec4ProbNonNec_dpFeasibleSet] at hu2
        change sec4Sys2.eval x u ∈ sec4Box2 at hu2
        rwa [sec4Sys2_eval x u hx] at hu2
      have hev : sec4ProbNonNec.sys.eval x u = sec4A *ᵥ x + u := sec4Sys2_eval x u hx
      rw [sec4ProbNonNec_stageCost, hev, sec4_dpValue_two hz_mem]
      have htri := sec4_stageNorm_mulVec_le x u
      have htwo := sec4_twoStep_l1_lower (sec4A *ᵥ x + u)
      have hr_norm : stageNorm .l1 (sec4R (11 / 10) *ᵥ (sec4A *ᵥ x)) =
          (11 / 10 : ℝ) * stageNorm .l1 (sec4A *ᵥ x) := by
        simp [sec4R, smul_mulVec, stageNorm_smul]
        norm_num
      rw [hr_norm]
      linarith

/-- DP stabilization $J_k(x) = J_3(x)$ for all $k \ge 3$ and all $x \in \mathcal{X}_2$
(`root.tex`, lines 477–478). -/
theorem sec4_dpValue_succ_three {k : ℕ} (hk : 3 ≤ k) {x : Fin 2 → ℝ} (hx : x ∈ sec4Box2) :
    sec4ProbNonNec.dpValue k x = sec4ProbNonNec.dpValue 3 x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hidx : 3 + (m + 1) = (3 + m) + 1 := by omega
    rw [hidx, CitocProblem.dpValue_succ]
    let uStar : Fin 2 → ℝ := -(sec4A *ᵥ x)
    have huStar_feas : stackStateInput x uStar ∈ sec4ProbNonNec.sys.domain ∧
        sec4ProbNonNec.sys.eval x uStar ∈ sec4ProbNonNec.dpFeasibleSet (3 + m) := by
      refine ⟨?_, ?_⟩
      · rw [PwaSystem.mem_domain_iff]
        refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
        change stackStateInput x uStar ∈ sec4Sys2.jointRegions ⟨0, Nat.zero_lt_one⟩
        exact (sec4JointDomain2_mem_iff x uStar).mpr hx
      · rw [sec4ProbNonNec_dpFeasibleSet]
        change sec4Sys2.eval x uStar ∈ sec4Box2
        rw [sec4Sys2_eval x uStar hx]
        simp [uStar, sec4Box2]
    have huStar_val : stageCost sec4ProbNonNec.normType sec4ProbNonNec.Q sec4ProbNonNec.R x uStar +
        sec4ProbNonNec.dpValue (3 + m) (sec4ProbNonNec.sys.eval x uStar) =
        sec4ProbNonNec.dpValue 3 x := by
      have hev : sec4ProbNonNec.sys.eval x uStar = 0 := by
        change sec4Sys2.eval x uStar = 0
        rw [sec4Sys2_eval x uStar hx]
        simp [uStar]
      rw [hev, ih (by simp [sec4Box2]), sec4_dpValue_three (by simp [sec4Box2]),
        sec4_dpValue_three hx, sec4ProbNonNec_stageCost]
      have huStar_norm : stageNorm .l1 uStar = stageNorm .l1 (sec4A *ᵥ x) := by
        simp [uStar]
      rw [huStar_norm]
      simp [sec4R, smul_mulVec, stageNorm_smul]
      norm_num
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        rintro r ⟨u, _, huk, rfl⟩
        have hz_mem : sec4ProbNonNec.sys.eval x u ∈ sec4Box2 := by
          rwa [sec4ProbNonNec_dpFeasibleSet] at huk
        rw [ih hz_mem, sec4_dpValue_three hz_mem]
        exact add_nonneg (stageCost_nonneg _ _ _ _ _)
          (add_nonneg (stageNorm_nonneg _ _) (stageNorm_nonneg _ _))
      · exact ⟨uStar, huStar_feas.1, huStar_feas.2, huStar_val.symm⟩
    · apply le_csInf
      · exact ⟨_, uStar, huStar_feas.1, huStar_feas.2, huStar_val.symm⟩
      · rintro r ⟨u, _, huk, rfl⟩
        have hz_mem : sec4A *ᵥ x + u ∈ sec4Box2 := by
          rw [sec4ProbNonNec_dpFeasibleSet] at huk
          change sec4Sys2.eval x u ∈ sec4Box2 at huk
          rwa [sec4Sys2_eval x u hx] at huk
        have hev : sec4ProbNonNec.sys.eval x u = sec4A *ᵥ x + u := sec4Sys2_eval x u hx
        rw [hev, ih hz_mem, sec4_dpValue_three hz_mem, sec4_dpValue_three hx,
          sec4ProbNonNec_stageCost]
        have htri := sec4_stageNorm_mulVec_le x u
        have htwo := sec4_twoStep_l1_lower (sec4A *ᵥ x + u)
        have hr_eq : ∀ y : Fin 2 → ℝ,
            stageNorm .l1 (sec4R (11 / 10) *ᵥ y) = (11 / 10 : ℝ) * stageNorm .l1 y := fun y ↦ by
          simp [sec4R, smul_mulVec, stageNorm_smul]
          norm_num
        rw [hr_eq, hr_eq]
        linarith [stageNorm_nonneg .l1 (sec4A *ᵥ (sec4A *ᵥ x + u))]

private theorem isPiecewiseAffineOn_threeAbsSum {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsPolyhedralSet S) (a₁ a₂ a₃ : Fin n → ℝ) :
    IsPiecewiseAffineOn (fun x ↦ ![|a₁ ⬝ᵥ x| + |a₂ ⬝ᵥ x| + |a₃ ⬝ᵥ x|]) S := by
  let s₀ (k : Fin 8) : ℝ := if k.1 % 2 = 0 then 1 else -1
  let s₁ (k : Fin 8) : ℝ := if (k.1 / 2) % 2 = 0 then 1 else -1
  let s₂ (k : Fin 8) : ℝ := if (k.1 / 4) % 2 = 0 then 1 else -1
  let f (k : Fin 8) (x : Fin n → ℝ) : Fin 1 → ℝ :=
    ![-(s₀ k * (a₁ ⬝ᵥ x) + s₁ k * (a₂ ⬝ᵥ x) + s₂ k * (a₃ ⬝ᵥ x))]
  have hf_pwa : ∀ k : Fin 8, IsPiecewiseAffineOn (f k) S := by
    intro k
    have heq : f k =
        fun x ↦ (Matrix.of fun (_ : Fin 1) (j : Fin n) ↦
          -(s₀ k * a₁ j + s₁ k * a₂ j + s₂ k * a₃ j)) *ᵥ x + 0 := by
      ext x r
      fin_cases r
      simp only [f, Matrix.cons_val_fin_one, Pi.add_apply, Pi.zero_apply, add_zero, mulVec,
        dotProduct, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [heq]
    exact isPiecewiseAffineOn_affine _ _ hS
  have hneg_pwa := isPiecewiseAffineOn_neg_scalar
    (isPiecewiseAffineOn_finsetInf (by omega : 0 < 8) hf_pwa)
  refine hneg_pwa.congr fun x _ ↦ ?_
  ext r
  fin_cases r
  have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
  rw [h0]
  simp only [Matrix.cons_val_fin_one, f]
  apply le_antisymm
  · let i₀ : ℕ := if 0 ≤ a₁ ⬝ᵥ x then 0 else 1
    let i₁ : ℕ := if 0 ≤ a₂ ⬝ᵥ x then 0 else 1
    let i₂ : ℕ := if 0 ≤ a₃ ⬝ᵥ x then 0 else 1
    let k₀ : Fin 8 := ⟨i₀ + 2 * i₁ + 4 * i₂, by
      dsimp [i₀, i₁, i₂]
      split_ifs <;> omega⟩
    have hval : s₀ k₀ * (a₁ ⬝ᵥ x) + s₁ k₀ * (a₂ ⬝ᵥ x) + s₂ k₀ * (a₃ ⬝ᵥ x) =
        |a₁ ⬝ᵥ x| + |a₂ ⬝ᵥ x| + |a₃ ⬝ᵥ x| := by
      dsimp [k₀, s₀, s₁, s₂, i₀, i₁, i₂]
      split_ifs <;> simp_all [abs_of_nonneg, abs_of_neg]
    calc
      |a₁ ⬝ᵥ x| + |a₂ ⬝ᵥ x| + |a₃ ⬝ᵥ x| =
          -(-(s₀ k₀ * (a₁ ⬝ᵥ x) + s₁ k₀ * (a₂ ⬝ᵥ x) + s₂ k₀ * (a₃ ⬝ᵥ x))) := by
        linarith
      _ ≤ -Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 8 ↦
          -(s₀ k * (a₁ ⬝ᵥ x) + s₁ k * (a₂ ⬝ᵥ x) + s₂ k * (a₃ ⬝ᵥ x))) :=
        neg_le_neg (Finset.inf'_le (fun k : Fin 8 ↦
          -(s₀ k * (a₁ ⬝ᵥ x) + s₁ k * (a₂ ⬝ᵥ x) + s₂ k * (a₃ ⬝ᵥ x))) (Finset.mem_univ k₀))
  · have hle_inf : -(|a₁ ⬝ᵥ x| + |a₂ ⬝ᵥ x| + |a₃ ⬝ᵥ x|) ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun k : Fin 8 ↦ -(s₀ k * (a₁ ⬝ᵥ x) + s₁ k * (a₂ ⬝ᵥ x) + s₂ k * (a₃ ⬝ᵥ x))) := by
      refine Finset.le_inf' Finset.univ_nonempty
        (fun k : Fin 8 ↦ -(s₀ k * (a₁ ⬝ᵥ x) + s₁ k * (a₂ ⬝ᵥ x) + s₂ k * (a₃ ⬝ᵥ x)))
        fun k _ ↦ ?_
      have h1 : s₀ k * (a₁ ⬝ᵥ x) ≤ |a₁ ⬝ᵥ x| := by
        dsimp [s₀]
        split_ifs <;> simp [le_abs_self, neg_le_abs]
      have h2 : s₁ k * (a₂ ⬝ᵥ x) ≤ |a₂ ⬝ᵥ x| := by
        dsimp [s₁]
        split_ifs <;> simp [le_abs_self, neg_le_abs]
      have h3 : s₂ k * (a₃ ⬝ᵥ x) ≤ |a₃ ⬝ᵥ x| := by
        dsimp [s₂]
        split_ifs <;> simp [le_abs_self, neg_le_abs]
      linarith
    exact neg_le.mp hle_inf

/-- The converged value function $J_3 = J_4 = J^\star_\infty$ of `sec4ProbNonNec` is piecewise
affine on $\mathcal{X}_2 = [-0.25, 0.25] \times [-0.05, 0.05]$ (`IsPiecewiseAffineOn`), even
though Assumption 4 (`\|M\|_\infty \le 1`) is violated (`root.tex`, lines 478–480). -/
theorem sec4_nonNec_value_isPiecewiseAffineOn :
    IsPiecewiseAffineOn (fun x ↦ ![sec4ProbNonNec.dpValue 3 x]) sec4Box2 := by
  have hpwa := isPiecewiseAffineOn_threeAbsSum sec4Box2_isPolyhedralSet
    ![1, 0] ![0, (47 / 25 : ℝ)] ![(22 / 25 : ℝ), (11 / 10 : ℝ)]
  refine hpwa.congr fun x hx ↦ ?_
  ext r
  fin_cases r
  have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
  rw [h0]
  simp only [Matrix.cons_val_fin_one, sec4_dpValue_three hx, stageNorm_l1_eq, Fin.sum_univ_two,
    sec4R, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, sec4A_mulVec_zero,
    sec4A_mulVec_one, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero, zero_add]
  have h1 : |(47 / 25 : ℝ) * x 1| = (47 / 25 : ℝ) * |x 1| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 47 / 25)]
  have h2 : |(22 / 25 : ℝ) * x 0 + (11 / 10 : ℝ) * x 1| =
      (11 / 10 : ℝ) * |(4 / 5 : ℝ) * x 0 + x 1| := by
    have heq : (22 / 25 : ℝ) * x 0 + (11 / 10 : ℝ) * x 1 =
        (11 / 10 : ℝ) * ((4 / 5 : ℝ) * x 0 + x 1) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 10)]
  have h2' : |(11 / 10 : ℝ) * ((4 / 5 : ℝ) * x 0 + x 1)| =
      (11 / 10 : ℝ) * |(4 / 5 : ℝ) * x 0 + x 1| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 10)]
  have h3 : |(11 / 10 : ℝ) * ((4 / 5 : ℝ) * x 1)| = (22 / 25 : ℝ) * |x 1| := by
    have heq : (11 / 10 : ℝ) * ((4 / 5 : ℝ) * x 1) = (22 / 25 : ℝ) * x 1 := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 22 / 25)]
  rw [h1, h2, h2', h3]
  linarith

/-! ### Intended-Domain Non-Vacuity Witness (`sec4_wellPosed_witness`) -/

private def sec4JointDomain1 : Set (Fin (2 + 2) → ℝ) :=
  {xu : Fin (2 + 2) → ℝ | sec4ProjState *ᵥ xu + 0 ∈ sec4Box1}

private theorem sec4JointDomain1_mem_iff (x u : Fin 2 → ℝ) :
    stackStateInput x u ∈ sec4JointDomain1 ↔ x ∈ sec4Box1 := by
  simp [sec4JointDomain1, sec4ProjState_stack]

private noncomputable def sec4Sys1 : PwaSystem 2 2 where
  numRegions := 1
  jointRegions := fun _ ↦ sec4JointDomain1
  stateMat := fun _ ↦ sec4A
  inputMat := fun _ ↦ sec4B
  offset := fun _ ↦ 0
  partition_valid :=
    isPolyhedralPartition_iff.mpr
      ⟨Nat.zero_lt_one,
        fun _ ↦ isMixedPolyhedron_preimage_affine sec4Box1_isMixedPolyhedron sec4ProjState 0,
        fun _ ↦ ⟨stackStateInput 0 0, by rw [sec4JointDomain1_mem_iff]; simp [sec4Box1]⟩,
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
        rfl⟩

/-- CITOC problem family for Section 4.3 on $\mathcal{X}_1 = [-0.25, 0.25]^2$ with weight
$R = \kappa I_2$ (`root.tex`, line 444). -/
noncomputable def sec4Prob (κ : ℝ) : CitocProblem 2 2 2 2 where
  sys := sec4Sys1
  normType := .l1
  Q := sec4Q
  R := sec4R κ

private theorem sec4Sys1_eval (x u : Fin 2 → ℝ) (hx : x ∈ sec4Box1) :
    sec4Sys1.eval x u = sec4A *ᵥ x + u := by
  have hmem : stackStateInput x u ∈ sec4Sys1.jointRegions ⟨0, Nat.zero_lt_one⟩ :=
    (sec4JointDomain1_mem_iff x u).mpr hx
  rw [sec4Sys1.eval_eq_of_mem hmem]
  simp [sec4Sys1]

private noncomputable def sec4OptInput (x : Fin 2 → ℝ) : ℕ → (Fin 2 → ℝ)
  | 0 => -(sec4A *ᵥ x)
  | _ + 1 => 0

private theorem sec4OptTraj_zero (x : Fin 2 → ℝ) :
    sec4Sys1.traj x (sec4OptInput x) 0 = x := by
  simp

private theorem sec4OptTraj_succ {x : Fin 2 → ℝ} (hx : x ∈ sec4Box1) (t : ℕ) :
    sec4Sys1.traj x (sec4OptInput x) (t + 1) = 0 := by
  induction t with
  | zero =>
    simp only [PwaSystem.traj_succ, PwaSystem.traj_zero, sec4OptInput]
    rw [sec4Sys1_eval x (-(sec4A *ᵥ x)) hx]
    simp
  | succ t ih =>
    rw [PwaSystem.traj_succ, ih]
    simp only [sec4OptInput]
    rw [sec4Sys1_eval 0 0 (by simp [sec4Box1])]
    simp

/-- Intended-domain non-vacuity witness: `sec4Prob (9 / 10)` over `sec4Box1 = [-0.25, 0.25]²`
inhabits `CitocProblem.WellPosed` with deadbeat policy `u⋆(0) = -Ax`, `u⋆(t + 1) = 0` and
optimal value `J^\star_\infty(x) = \|x\|_1 + 0.9 \|Ax\|_1`. -/
noncomputable def sec4_wellPosed_witness : (sec4Prob (9 / 10)).WellPosed where
  feasibleSet := sec4Box1
  optValue := fun x ↦ stageNorm .l1 x + (9 / 10 : ℝ) * stageNorm .l1 (sec4A *ᵥ x)
  optInput := sec4OptInput
  q_injective := sec4Q_injective
  opt_feasible := by
    intro x hx
    rw [CitocProblem.isFeasible_iff]
    intro t
    rw [PwaSystem.mem_domain_iff]
    refine ⟨⟨0, Nat.zero_lt_one⟩, (sec4JointDomain1_mem_iff _ _).mpr ?_⟩
    cases t with
    | zero => exact hx
    | succ t =>
      change sec4Sys1.traj x (sec4OptInput x) (t + 1) ∈ sec4Box1
      rw [sec4OptTraj_succ hx t]
      simp [sec4Box1]
  opt_summable := by
    intro x hx
    refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
    have hne : t ≠ 0 := by simpa using ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [stageCost_def]
    change stageNorm .l1 (sec4Q *ᵥ sec4Sys1.traj x (sec4OptInput x) (k + 1)) +
      stageNorm .l1 (sec4R (9 / 10) *ᵥ sec4OptInput x (k + 1)) = 0
    rw [sec4OptTraj_succ hx k]
    simp [sec4OptInput]
  opt_value_eq := by
    intro x hx
    rw [CitocProblem.trajCost_def, tsum_eq_single 0]
    · rw [stageCost_def]
      change stageNorm .l1 x + (9 / 10 : ℝ) * stageNorm .l1 (sec4A *ᵥ x) =
        stageNorm .l1 (sec4Q *ᵥ sec4Sys1.traj x (sec4OptInput x) 0) +
          stageNorm .l1 (sec4R (9 / 10) *ᵥ sec4OptInput x 0)
      rw [sec4OptTraj_zero]
      simp only [sec4OptInput, sec4Q_mulVec, sec4R, smul_mulVec, one_mulVec, stageNorm_smul]
      have hneg : stageNorm .l1 (-(sec4A *ᵥ x)) = stageNorm .l1 (sec4A *ᵥ x) := by
        simp
      rw [hneg]
      norm_num
    · intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      rw [stageCost_def]
      change stageNorm .l1 (sec4Q *ᵥ sec4Sys1.traj x (sec4OptInput x) (k + 1)) +
        stageNorm .l1 (sec4R (9 / 10) *ᵥ sec4OptInput x (k + 1)) = 0
      rw [sec4OptTraj_succ hx k]
      simp [sec4OptInput]
  opt_le := by
    intro x hx uSeq hfeas hsum
    rw [CitocProblem.isFeasible_iff] at hfeas
    have hx1 : sec4Sys1.traj x uSeq 1 ∈ sec4Box1 := by
      have h1 := hfeas 1
      rw [PwaSystem.mem_domain_iff] at h1
      obtain ⟨i, hi⟩ := h1
      fin_cases i
      exact (sec4JointDomain1_mem_iff _ _).mp hi
    have htraj1 : sec4Sys1.traj x uSeq 1 = sec4A *ᵥ x + uSeq 0 := by
      simp only [PwaSystem.traj_succ, PwaSystem.traj_zero]
      exact sec4Sys1_eval x (uSeq 0) hx
    have hpartial := hsum.sum_le_tsum (Finset.range 2) fun t _ ↦ stageCost_nonneg _ _ _ _ _
    rw [Finset.sum_range_succ, Finset.sum_range_one, ← CitocProblem.trajCost_def] at hpartial
    change stageCost .l1 sec4Q (sec4R (9 / 10))
      (sec4Sys1.traj x uSeq 0) (uSeq 0) +
      stageCost .l1 sec4Q (sec4R (9 / 10))
      (sec4Sys1.traj x uSeq 1) (uSeq 1) ≤ (sec4Prob (9 / 10)).trajCost x uSeq at hpartial
    rw [PwaSystem.traj_zero, htraj1] at hpartial
    have hsc0 : stageCost .l1 sec4Q (sec4R (9 / 10)) x (uSeq 0) =
        stageNorm .l1 x + (9 / 10 : ℝ) * stageNorm .l1 (uSeq 0) := by
      rw [stageCost_def]
      simp only [sec4Q_mulVec, sec4R, smul_mulVec, one_mulVec, stageNorm_smul]
      norm_num
    have hsc1 : stageNorm .l1 (sec4A *ᵥ x + uSeq 0) ≤
        stageCost .l1 sec4Q (sec4R (9 / 10)) (sec4A *ᵥ x + uSeq 0) (uSeq 1) := by
      rw [stageCost_def]
      simp only [sec4Q_mulVec]
      exact le_add_of_nonneg_right (stageNorm_nonneg _ _)
    have hopt := (sec4_kappa_lt_one_deadbeat (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num : (9 / 10 : ℝ) < 1) hx).2.1 (uSeq 0)
    rw [sec4OneStepObj_deadbeat] at hopt
    have hobj0 : sec4OneStepObj (9 / 10) x (uSeq 0) =
        (9 / 10 : ℝ) * stageNorm .l1 (uSeq 0) + stageNorm .l1 (sec4A *ᵥ x + uSeq 0) := by
      simp only [sec4OneStepObj, sec4R, sec4Q_mulVec, sec4B_mulVec, smul_mulVec, one_mulVec,
        stageNorm_smul]
      norm_num
    have habs910 : |(9 / 10 : ℝ)| = 9 / 10 := by norm_num
    rw [habs910] at hopt
    linarith

/-- Joint satisfiability of `OriginEquilibrium`, `WellPosed`, Assumption 4, and PWA value
function on `sec4Prob (9 / 10)` over `sec4Box1`. -/
theorem sec4_joint_satisfiability :
    (sec4Prob (9 / 10)).OriginEquilibrium ∧
      matrixDualNormOp .l1 (sec4M (9 / 10)) ≤ 1 ∧
      IsPiecewiseAffineOn (fun x ↦ ![sec4_wellPosed_witness.optValue x]) sec4Box1 := by
  rw [CitocProblem.originEquilibrium_iff, PwaSystem.mem_domain_iff]
  refine ⟨⟨⟨⟨0, Nat.zero_lt_one⟩,
      (sec4JointDomain1_mem_iff 0 0).mpr (by simp [sec4Box1])⟩, ?_⟩,
    (sec4M_assumption4_cases).1, ?_⟩
  · change sec4Sys1.eval 0 0 = 0
    rw [sec4Sys1_eval 0 0 (by simp [sec4Box1])]
    simp
  · have hpwa := isPiecewiseAffineOn_threeAbsSum sec4Box1_isPolyhedralSet
      ![1, 0] ![0, (43 / 25 : ℝ)] ![(18 / 25 : ℝ), (9 / 10 : ℝ)]
    refine hpwa.congr fun x _ ↦ ?_
    ext r
    fin_cases r
    have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [h0]
    simp only [Matrix.cons_val_fin_one, sec4_wellPosed_witness, stageNorm_l1_eq, Fin.sum_univ_two,
      sec4A_mulVec_zero, sec4A_mulVec_one, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero, zero_add]
    have h1 : |(43 / 25 : ℝ) * x 1| = (43 / 25 : ℝ) * |x 1| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 43 / 25)]
    have h2 : |(18 / 25 : ℝ) * x 0 + (9 / 10 : ℝ) * x 1| =
        (9 / 10 : ℝ) * |(4 / 5 : ℝ) * x 0 + x 1| := by
      have heq : (18 / 25 : ℝ) * x 0 + (9 / 10 : ℝ) * x 1 =
          (9 / 10 : ℝ) * ((4 / 5 : ℝ) * x 0 + x 1) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
    have h3 : |(4 / 5 : ℝ) * x 1| = (4 / 5 : ℝ) * |x 1| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    rw [h1, h2, h3]
    linarith

/-! ### Concrete Witnesses for Lemma 1 and Proposition 2 on `sec4Prob (9 / 10)` -/

private theorem sec4Box1_zero_mem_interior : (0 : Fin 2 → ℝ) ∈ interior sec4Box1 := by
  let U : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | x 0 ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4) ∧ x 1 ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  have hU_sub : U ⊆ sec4Box1 := by
    intro x ⟨hx0, hx1⟩
    exact ⟨abs_le.mpr ⟨hx0.1.le, hx0.2.le⟩, abs_le.mpr ⟨hx1.1.le, hx1.2.le⟩⟩
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, by norm_num [U]⟩

private def sec4_assumption3 : (sec4Prob (9 / 10)).Assumption3 where
  modeIdx := ⟨0, Nat.zero_lt_one⟩
  zero_mem_interior := by
    let V : Set (Fin 4 → ℝ) :=
      {z : Fin 4 → ℝ | z 0 ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4) ∧ z 1 ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)}
    have hV_open : IsOpen V :=
      (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
    have hV_sub : V ⊆ (sec4Prob (9 / 10)).sys.jointRegions ⟨0, Nat.zero_lt_one⟩ := by
      intro z ⟨hz0, hz1⟩
      change sec4ProjState *ᵥ z + 0 ∈ sec4Box1
      rw [add_zero]
      have h0 : (sec4ProjState *ᵥ z) 0 = z 0 := sec4ProjState_mulVec z 0
      have h1 : (sec4ProjState *ᵥ z) 1 = z 1 := sec4ProjState_mulVec z 1
      exact ⟨by rw [h0]; exact abs_le.mpr ⟨hz0.1.le, hz0.2.le⟩,
        by rw [h1]; exact abs_le.mpr ⟨hz1.1.le, hz1.2.le⟩⟩
    refine mem_interior.mpr ⟨V, hV_sub, hV_open, ?_⟩
    simp only [V, mem_ofPred_eq, mem_Ioo]
    have hs0 : stackStateInput (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 0 = 0 := by
      simpa using stackStateInput_castAdd (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 0
    have hs1 : stackStateInput (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 1 = 0 := by
      simpa using stackStateInput_castAdd (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 1
    rw [hs0, hs1]
    norm_num
  offset_zero := rfl
  nbhd := sec4Box1
  zero_mem_interior_nbhd := sec4Box1_zero_mem_interior
  deadbeat := fun x hx ↦ ⟨-(sec4A *ᵥ x),
    (sec4JointDomain1_mem_iff x (-(sec4A *ᵥ x))).mpr hx, by simp [sec4Prob, sec4Sys1]⟩

private noncomputable def sec4_assumption4 :
    (sec4Prob (9 / 10)).Assumption4 sec4_assumption3.modeIdx where
  M := sec4M (9 / 10)
  r_eq := (sec4R_eq_transpose_mul (9 / 10)).symm
  m_norm_le_one := (sec4M_assumption4_cases).1

private theorem sec4Box1_subset_sublevel2 :
    sec4Box1 ⊆ (sec4Prob (9 / 10)).sublevelSet sec4_wellPosed_witness 2 := by
  intro x hx
  refine ⟨hx, ?_⟩
  change stageNorm .l1 x + (9 / 10 : ℝ) * stageNorm .l1 (sec4A *ᵥ x) ≤ 2
  rcases hx with ⟨hx0, hx1⟩
  simp only [stageNorm_l1_eq, Fin.sum_univ_two, sec4A_mulVec_zero, sec4A_mulVec_one]
  have htri : |(4 / 5 : ℝ) * x 0 + x 1| ≤ (4 / 5 : ℝ) * |x 0| + |x 1| := by
    calc |(4 / 5 : ℝ) * x 0 + x 1| ≤ |(4 / 5 : ℝ) * x 0| + |x 1| := abs_add_le _ _
      _ = (4 / 5 : ℝ) * |x 0| + |x 1| := by rw [abs_mul, abs_of_pos (by norm_num)]
  have h45 : |(4 / 5 : ℝ) * x 1| = (4 / 5 : ℝ) * |x 1| := by
    rw [abs_mul, abs_of_pos (by norm_num)]
  linarith

example (x u : Fin 2 → ℝ) :
    stageNorm (sec4Prob (9 / 10)).normType ((sec4Prob (9 / 10)).R *ᵥ (-(sec4A *ᵥ x))) +
      stageNorm (sec4Prob (9 / 10)).normType
        ((sec4Prob (9 / 10)).Q *ᵥ
          ((sec4Prob (9 / 10)).sys.stateMat sec4_assumption3.modeIdx *ᵥ x +
            (sec4Prob (9 / 10)).sys.inputMat sec4_assumption3.modeIdx *ᵥ (-(sec4A *ᵥ x)))) ≤
    stageNorm (sec4Prob (9 / 10)).normType ((sec4Prob (9 / 10)).R *ᵥ u) +
      stageNorm (sec4Prob (9 / 10)).normType
        ((sec4Prob (9 / 10)).Q *ᵥ
          ((sec4Prob (9 / 10)).sys.stateMat sec4_assumption3.modeIdx *ᵥ x +
            (sec4Prob (9 / 10)).sys.inputMat sec4_assumption3.modeIdx *ᵥ u)) :=
  (sec4Prob (9 / 10)).lemma1_deadbeat_optimal sec4_assumption4 x (by simp [sec4Prob, sec4Sys1]) u

example :
    ∃ (r : ℝ) (κStar : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      0 < r ∧
      IsPiecewiseAffineOn κStar (normBall (sec4Prob (9 / 10)).normType r) ∧
      (∀ x ∈ normBall (sec4Prob (9 / 10)).normType r,
        stackStateInput x (κStar x) ∈
          (sec4Prob (9 / 10)).sys.jointRegions sec4_assumption3.modeIdx ∧
        (sec4Prob (9 / 10)).sys.stateMat sec4_assumption3.modeIdx *ᵥ x +
          (sec4Prob (9 / 10)).sys.inputMat sec4_assumption3.modeIdx *ᵥ (κStar x) = 0 ∧
        (sec4Prob (9 / 10)).deadbeatValue sec4_assumption3.modeIdx x =
          stageNorm (sec4Prob (9 / 10)).normType ((sec4Prob (9 / 10)).R *ᵥ κStar x) ∧
        ∀ u : Fin 2 → ℝ,
          stackStateInput x u ∈
            (sec4Prob (9 / 10)).sys.jointRegions sec4_assumption3.modeIdx →
          stageNorm (sec4Prob (9 / 10)).normType ((sec4Prob (9 / 10)).R *ᵥ κStar x) +
            stageNorm (sec4Prob (9 / 10)).normType
              ((sec4Prob (9 / 10)).Q *ᵥ
                ((sec4Prob (9 / 10)).sys.stateMat sec4_assumption3.modeIdx *ᵥ x +
                  (sec4Prob (9 / 10)).sys.inputMat sec4_assumption3.modeIdx *ᵥ κStar x)) ≤
          stageNorm (sec4Prob (9 / 10)).normType ((sec4Prob (9 / 10)).R *ᵥ u) +
            stageNorm (sec4Prob (9 / 10)).normType
              ((sec4Prob (9 / 10)).Q *ᵥ
                ((sec4Prob (9 / 10)).sys.stateMat sec4_assumption3.modeIdx *ᵥ x +
                  (sec4Prob (9 / 10)).sys.inputMat sec4_assumption3.modeIdx *ᵥ u))) :=
  (sec4Prob (9 / 10)).lemma1_pwa_selector sec4_assumption3 sec4_assumption4

example :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ normBall (sec4Prob (9 / 10)).normType r,
        (sec4Prob (9 / 10)).dpValue 1 x =
          stageNorm (sec4Prob (9 / 10)).normType ((sec4Prob (9 / 10)).Q *ᵥ x)) ∧
      (∀ x ∈ normBall (sec4Prob (9 / 10)).normType r,
        (sec4Prob (9 / 10)).dpValue 2 x =
          stageNorm (sec4Prob (9 / 10)).normType ((sec4Prob (9 / 10)).Q *ᵥ x) +
            (sec4Prob (9 / 10)).deadbeatValue sec4_assumption3.modeIdx x) ∧
      (∀ k : ℕ, 2 ≤ k → ∀ x ∈ normBall (sec4Prob (9 / 10)).normType r,
        (sec4Prob (9 / 10)).dpValue k x = (sec4Prob (9 / 10)).dpValue 2 x) := by
  obtain ⟨r, hr, _, hzero, hsel, hpwa_db⟩ :=
    (sec4Prob (9 / 10)).lemma1_pwa_deadbeat_selector sec4_assumption3 sec4_assumption4
  have hmode :=
    (sec4Prob (9 / 10)).modeConsistentOnBall_of_numRegions_eq_one rfl sec4_assumption3.modeIdx rfl r
  obtain ⟨h1, h2, hk, _⟩ := (sec4Prob (9 / 10)).prop2_part1_two_step_collapse
    sec4_joint_satisfiability.1 sec4_assumption3 sec4_assumption4 hr hzero
    (fun x hx ↦ let ⟨uBar, h1, h2, h3, _⟩ := hsel x hx; ⟨uBar, h1, h2, h3⟩)
    hpwa_db hmode
  exact ⟨r, hr, h1, h2, hk⟩

example :
    IsPiecewiseAffineOn (fun x ↦ ![sec4_wellPosed_witness.optValue x]) sec4Box1 := by
  obtain ⟨r, hr, _, _, hsel, _⟩ :=
    (sec4Prob (9 / 10)).lemma1_pwa_deadbeat_selector sec4_assumption3 sec4_assumption4
  have hmode :=
    (sec4Prob (9 / 10)).modeConsistentOnBall_of_numRegions_eq_one rfl sec4_assumption3.modeIdx rfl r
  exact (sec4Prob (9 / 10)).prop2_part2_value_pwa (by omega) (by omega)
    sec4_joint_satisfiability.1 sec4_wellPosed_witness sec4_assumption3 sec4_assumption4 hr
    (fun x hx ↦ let ⟨uBar, h1, h2, h3, _⟩ := hsel x hx; ⟨uBar, h1, h2, h3⟩)
    hmode sec4Box1_isPolyhedralSet sec4Box1_subset_sublevel2

example :
    ∃ μStar : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      IsPiecewiseAffineOn μStar sec4Box1 ∧
      (∀ x₀ ∈ sec4Box1,
        stackStateInput x₀ (μStar x₀) ∈ (sec4Prob (9 / 10)).sys.domain ∧
        (sec4Prob (9 / 10)).sys.eval x₀ (μStar x₀) ∈
          (sec4Prob (9 / 10)).sublevelSet sec4_wellPosed_witness 2 ∧
        sec4_wellPosed_witness.optValue x₀ =
          stageCost (sec4Prob (9 / 10)).normType (sec4Prob (9 / 10)).Q
            (sec4Prob (9 / 10)).R x₀ (μStar x₀) +
            sec4_wellPosed_witness.optValue ((sec4Prob (9 / 10)).sys.eval x₀ (μStar x₀))) := by
  obtain ⟨r, hr, _, _, hsel, _⟩ :=
    (sec4Prob (9 / 10)).lemma1_pwa_deadbeat_selector sec4_assumption3 sec4_assumption4
  have hmode :=
    (sec4Prob (9 / 10)).modeConsistentOnBall_of_numRegions_eq_one rfl sec4_assumption3.modeIdx rfl r
  have hfeas_char : ∀ x, (∃ uSeq, (sec4Prob (9 / 10)).IsFeasible x uSeq ∧
      Summable fun t ↦ stageCost (sec4Prob (9 / 10)).normType (sec4Prob (9 / 10)).Q
        (sec4Prob (9 / 10)).R ((sec4Prob (9 / 10)).sys.traj x uSeq t) (uSeq t)) →
      x ∈ sec4_wellPosed_witness.feasibleSet := by
    rintro x ⟨uSeq, hfeas, _⟩
    have h0 := hfeas 0
    rw [PwaSystem.mem_domain_iff] at h0
    obtain ⟨i, hi⟩ := h0
    fin_cases i
    exact (sec4JointDomain1_mem_iff x (uSeq 0)).mp hi
  obtain ⟨μStar, hμ_pwa, hμ_step, _⟩ := (sec4Prob (9 / 10)).prop2_part2_policy_pwa
    (by omega) (by omega) sec4_joint_satisfiability.1 sec4_wellPosed_witness
    sec4_assumption3 sec4_assumption4 hr
    (fun x hx ↦ let ⟨uBar, h1, h2, h3, _⟩ := hsel x hx; ⟨uBar, h1, h2, h3⟩)
    hmode hfeas_char sec4Box1_isPolyhedralSet sec4Box1_subset_sublevel2
  exact ⟨μStar, hμ_pwa, hμ_step⟩

end Papers.arxiv_2608_19530
