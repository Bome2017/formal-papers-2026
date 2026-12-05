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

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2608_19530.PolyhedralPwa

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage Norms, PWA Dynamics, CITOC Problem, and Dynamic Programming

Formalizes the $\ell_1$ and $\ell_\infty$ stage norms, dual norms, Hölder inequality, induced
matrix $q$-norm, smallest singular value coercivity for full-column-rank matrices $Q$,
discrete-time piecewise affine (PWA) control systems (`\label{eq:pwa_sys}`), the constrained
infinite-time optimal control (CITOC) problem (`\label{citoc:cost}`–`\label{citoc:constr}`),
Assumptions 1–2 (`\label{assum:origin}`, `\label{assum:Jfinite}`), dynamic programming (DP)
iterations (`\label{dp:iter_0}`–`\label{dp:iter_2}`), the multi-step Bellman equation
(`\label{eq:bellman}`), and Lemma 2 (`\label{lemma2}`).

## Main definitions

* `Papers.«arxiv-2608.19530».StageNormType`: selector for $\ell_1$ vs $\ell_\infty$ stage norm,
  with dual `StageNormType.dual` ($1/p + 1/q = 1$).
* `Papers.«arxiv-2608.19530».stageNorm` and `Papers.«arxiv-2608.19530».matrixDualNormOp`: vector
  $p$-norm and induced matrix $q$-norm.
* `Papers.«arxiv-2608.19530».smallestSingularValue` and
  `Papers.«arxiv-2608.19530».coercivityLambda`: smallest singular value $\sigma_{\min}(Q)$ and
  coercivity constant $\lambda(Q)$ (`\label{eq:J_x0}`).
* `Papers.«arxiv-2608.19530».PwaSystem` and `Papers.«arxiv-2608.19530».PwaSystem.eval`:
  discrete-time PWA system (`\label{eq:pwa_sys}`).
* `Papers.«arxiv-2608.19530».CitocProblem`, `Papers.«arxiv-2608.19530».CitocProblem.dpFeasibleSet`,
  and `Papers.«arxiv-2608.19530».CitocProblem.dpValue`: CITOC problem and DP iterates.

## Main results

* `Papers.«arxiv-2608.19530».abs_dotProduct_le_stageNorm` and
  `Papers.«arxiv-2608.19530».exists_dualNorm_le_one_dotProduct_eq`: Hölder inequality and dual
  norm attainment.
* `Papers.«arxiv-2608.19530».stageNorm_mulVec_ge_lambda`: coercivity
  $\|Qx\|_p \ge \lambda(Q)\|x\|_p$ for full-column-rank $Q$.
* `Papers.«arxiv-2608.19530».CitocProblem.lemma2_finite_entry`: Lemma 2 (`\label{lemma2}`).

## Source correspondence

* `root.tex`:
  - Section 2 (`\label{sec:problem}`): `\eqref{eq:pwa_sys}`,
    `\eqref{citoc:cost}`–`\eqref{citoc:constr}`,
    Assumptions 1–2 (`\label{assum:origin}`, `\label{assum:Jfinite}`), DP iterations
    `\eqref{dp:iter_0}`–`\eqref{dp:iter_2}`.
  - Section 4.1: multi-step Bellman equation `\eqref{eq:bellman}` and Lemma 2 (`\label{lemma2}`).
-/

@[expose] public section

open Set Matrix Filter

namespace Papers.arxiv_2608_19530

/-! ### $\ell_1$ and $\ell_\infty$ Norms, Dual Norms, and Singular Value Coercivity -/

/-- Stage norm type $p \in \{1, \infty\}$ (`root.tex`, line 95). -/
inductive StageNormType : Type
  | l1
  | linf
  deriving DecidableEq, Repr

/-- Conjugate dual norm type $q$ satisfying $1/p + 1/q = 1$ (`root.tex`, line 308). -/
def StageNormType.dual : StageNormType → StageNormType
  | .l1 => .linf
  | .linf => .l1

@[simp]
theorem StageNormType.dual_l1 : StageNormType.l1.dual = .linf := by
  dsimp [StageNormType.dual]

@[simp]
theorem StageNormType.dual_linf : StageNormType.linf.dual = .l1 := by
  dsimp [StageNormType.dual]

@[simp]
theorem StageNormType.dual_dual (p : StageNormType) : p.dual.dual = p := by
  cases p <;> simp

/-- Vector $p$-norm $\|x\|_p$ on `Fin n → ℝ` for $p \in \{1, \infty\}$. -/
def stageNorm {n : ℕ} (p : StageNormType) (x : Fin n → ℝ) : ℝ :=
  match p with
  | .l1 => ∑ i : Fin n, |x i|
  | .linf =>
    if h : 0 < n then
      have : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
      Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ |x i|)
    else 0

@[simp]
theorem stageNorm_l1_eq {n : ℕ} (x : Fin n → ℝ) :
    stageNorm .l1 x = ∑ i : Fin n, |x i| := by
  dsimp [stageNorm]

theorem stageNorm_linf_eq {n : ℕ} [hinst : Nonempty (Fin n)] (x : Fin n → ℝ) :
    stageNorm .linf x = Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ |x i|) := by
  have hn : 0 < n := hinst.some.pos
  dsimp [stageNorm]
  split_ifs
  rfl

@[simp]
theorem stageNorm_nonneg {n : ℕ} (p : StageNormType) (x : Fin n → ℝ) :
    0 ≤ stageNorm p x := by
  cases p with
  | l1 =>
    rw [stageNorm_l1_eq]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  | linf =>
    dsimp [stageNorm]
    split_ifs with h
    · exact le_trans (abs_nonneg (x ⟨0, h⟩))
        (Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ ⟨0, h⟩))
    · exact le_rfl

@[simp]
theorem stageNorm_zero {n : ℕ} (p : StageNormType) :
    stageNorm p (0 : Fin n → ℝ) = 0 := by
  cases p with
  | l1 => simp
  | linf =>
    dsimp [stageNorm]
    split_ifs with h
    · apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        simp
      · exact le_trans (by simp)
          (Finset.le_sup' (fun i : Fin n ↦ |(0 : Fin n → ℝ) i|) (Finset.mem_univ ⟨0, h⟩))
    · rfl

theorem abs_apply_le_stageNorm {n : ℕ} (p : StageNormType) (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ stageNorm p x := by
  cases p with
  | l1 =>
    rw [stageNorm_l1_eq]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
  | linf =>
    have : Nonempty (Fin n) := ⟨i⟩
    rw [stageNorm_linf_eq]
    exact Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)

theorem stageNorm_linf_le_iff {n : ℕ} {x : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    stageNorm .linf x ≤ r ↔ ∀ i : Fin n, |x i| ≤ r := by
  constructor
  · intro h i
    exact le_trans (abs_apply_le_stageNorm .linf x i) h
  · intro h
    dsimp [stageNorm]
    split_ifs with hn
    · exact Finset.sup'_le _ _ fun i _ ↦ h i
    · exact hr

theorem stageNorm_eq_zero_iff {n : ℕ} (p : StageNormType) (x : Fin n → ℝ) :
    stageNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi : |x i| ≤ 0 := h ▸ abs_apply_le_stageNorm p x i
    exact abs_nonpos_iff.mp hi
  · rintro rfl
    exact stageNorm_zero p

theorem stageNorm_smul {n : ℕ} (p : StageNormType) (c : ℝ) (x : Fin n → ℝ) :
    stageNorm p (c • x) = |c| * stageNorm p x := by
  cases p with
  | l1 =>
    simp only [stageNorm_l1_eq, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  | linf =>
    dsimp [stageNorm]
    split_ifs with hn
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)) (abs_nonneg c)
      · by_cases hc : c = 0
        · subst hc
          simp
        · have hcpos : 0 < |c| := abs_pos.mpr hc
          rw [← le_div_iff₀' hcpos]
          refine Finset.sup'_le _ _ fun i _ ↦ ?_
          rw [le_div_iff₀' hcpos]
          calc
            |c| * |x i| = |(c • x) i| := by simp [abs_mul]
            _ ≤ Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ |(c • x) j|) :=
              Finset.le_sup' (fun j ↦ |(c • x) j|) (Finset.mem_univ i)
    · simp

theorem stageNorm_add_le {n : ℕ} (p : StageNormType) (x y : Fin n → ℝ) :
    stageNorm p (x + y) ≤ stageNorm p x + stageNorm p y := by
  cases p with
  | l1 =>
    simp only [stageNorm_l1_eq, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
  | linf =>
    rw [stageNorm_linf_le_iff (add_nonneg (stageNorm_nonneg .linf x) (stageNorm_nonneg .linf y))]
    intro i
    calc
      |(x + y) i| ≤ |x i| + |y i| := abs_add_le (x i) (y i)
      _ ≤ stageNorm .linf x + stageNorm .linf y :=
        add_le_add (abs_apply_le_stageNorm .linf x i) (abs_apply_le_stageNorm .linf y i)

/-- Hölder inequality `|s ⬝ᵥ y| ≤ ‖s‖_q * ‖y‖_p` for $p \in \{1, \infty\}$. -/
theorem abs_dotProduct_le_stageNorm {n : ℕ} (p : StageNormType) (s y : Fin n → ℝ) :
    |s ⬝ᵥ y| ≤ stageNorm p.dual s * stageNorm p y := by
  cases p with
  | l1 =>
    simp only [StageNormType.dual_l1, stageNorm_l1_eq, dotProduct]
    calc
      |∑ i : Fin n, s i * y i| ≤ ∑ i : Fin n, |s i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |s i| * |y i| := by simp [abs_mul]
      _ ≤ ∑ i : Fin n, stageNorm .linf s * |y i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (abs_apply_le_stageNorm .linf s i) (abs_nonneg _)
      _ = stageNorm .linf s * ∑ i : Fin n, |y i| := by rw [← Finset.mul_sum]
  | linf =>
    simp only [StageNormType.dual_linf, stageNorm_l1_eq, dotProduct]
    calc
      |∑ i : Fin n, s i * y i| ≤ ∑ i : Fin n, |s i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |s i| * |y i| := by simp [abs_mul]
      _ ≤ ∑ i : Fin n, |s i| * stageNorm .linf y := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (abs_apply_le_stageNorm .linf y i) (abs_nonneg _)
      _ = (∑ i : Fin n, |s i|) * stageNorm .linf y := by rw [← Finset.sum_mul]

/-- Dual norm attainment: for any $y \in \mathbb{R}^n$, there exists $s \in \mathbb{R}^n$ with
$\|s\|_q \le 1$ and $s^\top y = \|y\|_p$ (`root.tex`, line 348). -/
theorem exists_dualNorm_le_one_dotProduct_eq {n : ℕ} (p : StageNormType) (y : Fin n → ℝ) :
    ∃ s : Fin n → ℝ, stageNorm p.dual s ≤ 1 ∧ s ⬝ᵥ y = stageNorm p y := by
  cases p with
  | l1 =>
    let s : Fin n → ℝ := fun i ↦ if 0 ≤ y i then 1 else -1
    refine ⟨s, ?_, ?_⟩
    · simp only [StageNormType.dual_l1]
      rw [stageNorm_linf_le_iff zero_le_one]
      intro i
      dsimp [s]
      split_ifs <;> norm_num
    · simp only [stageNorm_l1_eq, dotProduct, s]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hy
      · rw [one_mul, abs_of_nonneg hy]
      · push Not at hy
        rw [neg_one_mul, abs_of_neg hy]
  | linf =>
    by_cases hn : 0 < n
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ |y i|)
      let sgn : ℝ := if 0 ≤ y i₀ then 1 else -1
      let s : Fin n → ℝ := Pi.single i₀ sgn
      refine ⟨s, ?_, ?_⟩
      · simp only [StageNormType.dual_linf, stageNorm_l1_eq, s]
        rw [Finset.sum_eq_single i₀]
        · simp only [Pi.single_eq_same, sgn]
          split_ifs <;> norm_num
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      · have hlinf : stageNorm .linf y = |y i₀| := by
          rw [stageNorm_linf_eq]
          exact hi₀
        rw [hlinf]
        simp only [dotProduct, s]
        rw [Finset.sum_eq_single i₀]
        · simp only [Pi.single_eq_same, sgn]
          split_ifs with hy
          · rw [one_mul, abs_of_nonneg hy]
          · push Not at hy
            rw [neg_one_mul, abs_of_neg hy]
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
    · have hemp : IsEmpty (Fin n) := ⟨fun i ↦ hn i.pos⟩
      refine ⟨0, ?_, ?_⟩
      · simp
      · dsimp [stageNorm]
        simp [hn]

/-- Induced matrix $q$-norm $\|M\|_q = \sup_{\|s\|_q \le 1} \|Ms\|_q$ (`root.tex`, line 308). -/
noncomputable def matrixDualNormOp {n₁ n₂ : ℕ} (p : StageNormType)
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s : Fin n₂ → ℝ, stageNorm p.dual s ≤ 1 ∧ r = stageNorm p.dual (M *ᵥ s)}

theorem matrixDualNormOp_def {n₁ n₂ : ℕ} (p : StageNormType)
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    matrixDualNormOp p M =
      sSup {r : ℝ | ∃ s : Fin n₂ → ℝ, stageNorm p.dual s ≤ 1 ∧ r = stageNorm p.dual (M *ᵥ s)} :=
  rfl

private theorem stageNorm_mulVec_le_sum_abs {n₁ n₂ : ℕ} (p : StageNormType)
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) (s : Fin n₂ → ℝ) (hs : stageNorm p s ≤ 1) :
    stageNorm p (M *ᵥ s) ≤ ∑ i : Fin n₁, ∑ j : Fin n₂, |M i j| := by
  have hcoord : ∀ i : Fin n₁, |(M *ᵥ s) i| ≤ ∑ j : Fin n₂, |M i j| := by
    intro i
    simp only [mulVec, dotProduct]
    calc
      |∑ j : Fin n₂, M i j * s j| ≤ ∑ j : Fin n₂, |M i j * s j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n₂, |M i j| * |s j| := by simp [abs_mul]
      _ ≤ ∑ j : Fin n₂, |M i j| * 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (le_trans (abs_apply_le_stageNorm p s j) hs) (abs_nonneg _)
      _ = ∑ j : Fin n₂, |M i j| := by simp
  cases p with
  | l1 =>
    simp only [stageNorm_l1_eq]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  | linf =>
    have hnonneg : 0 ≤ ∑ i : Fin n₁, ∑ j : Fin n₂, |M i j| :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    rw [stageNorm_linf_le_iff hnonneg]
    intro i
    let rowSum : Fin n₁ → ℝ := fun k ↦ ∑ j : Fin n₂, |M k j|
    have hrow_nonneg : ∀ k ∈ Finset.univ, 0 ≤ rowSum k := fun k _ ↦
      Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    exact le_trans (hcoord i) (Finset.single_le_sum hrow_nonneg (Finset.mem_univ i))

theorem matrixDualNormOp_nonneg {n₁ n₂ : ℕ} (p : StageNormType)
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) : 0 ≤ matrixDualNormOp p M := by
  apply le_csSup
  · refine ⟨∑ i : Fin n₁, ∑ j : Fin n₂, |M i j|, ?_⟩
    rintro r ⟨s, hs, rfl⟩
    exact stageNorm_mulVec_le_sum_abs p.dual M s hs
  · exact ⟨0, by simp, by simp⟩

/-- Submultiplicativity $\|Ms\|_q \le \|M\|_q \|s\|_q$ (`root.tex`, line 358). -/
theorem stageNorm_dual_mulVec_le {n₁ n₂ : ℕ} (p : StageNormType)
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) (s : Fin n₂ → ℝ) :
    stageNorm p.dual (M *ᵥ s) ≤ matrixDualNormOp p M * stageNorm p.dual s := by
  by_cases hs : s = 0
  · subst hs
    simp
  · have hpos : 0 < stageNorm p.dual s :=
      lt_of_le_of_ne (stageNorm_nonneg _ _) (Ne.symm (mt (stageNorm_eq_zero_iff _ _).mp hs))
    let u : Fin n₂ → ℝ := (stageNorm p.dual s)⁻¹ • s
    have hu : stageNorm p.dual u ≤ 1 := by
      rw [stageNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hsup : stageNorm p.dual (M *ᵥ u) ≤ matrixDualNormOp p M := by
      apply le_csSup
      · refine ⟨∑ i : Fin n₁, ∑ j : Fin n₂, |M i j|, ?_⟩
        rintro r ⟨w, hw, rfl⟩
        exact stageNorm_mulVec_le_sum_abs p.dual M w hw
      · exact ⟨u, hu, rfl⟩
    have hmul : M *ᵥ u = (stageNorm p.dual s)⁻¹ • (M *ᵥ s) := mulVec_smul M _ s
    rw [hmul, stageNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_comm] at hsup
    exact hsup

/-- Smallest singular value $\sigma_{\min}(Q)$ of $Q \in \mathbb{R}^{n_Q \times n}$
(`root.tex`, line 383), defined via `LinearMap.singularValues` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def smallestSingularValue {nQ n : ℕ} (Q : Matrix (Fin nQ) (Fin n) ℝ) : ℝ :=
  if 0 < n then (Matrix.toEuclideanLin Q).singularValues (n - 1) else 1

theorem smallestSingularValue_nonneg {nQ n : ℕ} (Q : Matrix (Fin nQ) (Fin n) ℝ) :
    0 ≤ smallestSingularValue Q := by
  dsimp [smallestSingularValue]
  split_ifs
  · exact LinearMap.singularValues_nonneg _ _
  · exact zero_le_one

theorem smallestSingularValue_pos_of_injective {nQ n : ℕ} {Q : Matrix (Fin nQ) (Fin n) ℝ}
    (hinj : Function.Injective Q.mulVec) : 0 < smallestSingularValue Q := by
  dsimp [smallestSingularValue]
  split_ifs with hn
  · have hinj_lin : Function.Injective (Matrix.toEuclideanLin Q) := by
      intro x y hxy
      have h1 : Q *ᵥ x.ofLp = Q *ᵥ y.ofLp := by
        have h2 := congr_arg WithLp.ofLp hxy
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h2
      have h3 : x.ofLp = y.ofLp := hinj h1
      ext i
      exact congr_fun h3 i
    have hiff := (Matrix.toEuclideanLin Q).injective_iff_forall_lt_finrank_singularValues_pos
    rw [finrank_euclideanSpace, Fintype.card_fin] at hiff
    exact hiff.mp hinj_lin (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)
  · exact zero_lt_one

/-- Euclidean norm bound `σ_min(Q) * ‖x‖₂ ≤ ‖Q *ᵥ x‖₂`. -/
theorem smallestSingularValue_mul_euclidean_le {nQ n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin nQ) (Fin n) ℝ) (x : Fin n → ℝ) :
    smallestSingularValue Q * √(∑ j : Fin n, x j ^ 2) ≤ √(∑ i : Fin nQ, (Q *ᵥ x) i ^ 2) := by
  let L := Matrix.toEuclideanLin Q
  let vx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hvx_norm : ‖vx‖ = √(∑ j : Fin n, x j ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [vx, Real.norm_eq_abs, sq_abs]
  have hLv_norm : ‖L vx‖ = √(∑ i : Fin nQ, (Q *ᵥ x) i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [L, vx, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
  have hsig : smallestSingularValue Q = L.singularValues (n - 1) := by
    dsimp [smallestSingularValue]
    simp only [hn, ↓reduceIte, L]
  rw [hsig, ← hvx_norm, ← hLv_norm]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let hsym := L.isSymmetric_adjoint_comp_self
  let b := hsym.eigenvectorBasis hfin
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hsq_eig : L.singularValues (n - 1) ^ 2 = hsym.eigenvalues hfin lastIdx :=
    L.sq_singularValues_fin hfin lastIdx
  have hinner_sq : ‖L vx‖ ^ 2 = inner ℝ ((L.adjoint ∘ₗ L) vx) vx := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hdecomp : inner ℝ ((L.adjoint ∘ₗ L) vx) vx =
      ∑ i : Fin n, hsym.eigenvalues hfin i * (b.repr vx i) ^ 2 := by
    have h1 := hsym.apply_eigenvectorBasis hfin
    have hvx_eq : vx = ∑ i : Fin n, b.repr vx i • b i := (b.sum_repr vx).symm
    conv_lhs =>
      arg 2
      rw [hvx_eq, map_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, h1 i, smul_smul, inner_smul_left, RCLike.conj_to_real]
    have hrepr : b.repr vx i = inner ℝ (b i) vx := b.repr_apply_apply vx i
    dsimp [b] at hrepr ⊢
    rw [hrepr]
    ring
  have hlow : hsym.eigenvalues hfin lastIdx * ‖vx‖ ^ 2 ≤ ‖L vx‖ ^ 2 := by
    rw [hinner_sq, hdecomp]
    have hnorm_parseval : ‖vx‖ ^ 2 = ∑ i : Fin n, (b.repr vx i) ^ 2 := by
      rw [← b.repr.norm_map vx, EuclideanSpace.norm_eq, Real.sq_sqrt]
      · simp [Real.norm_eq_abs, sq_abs]
      · exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rw [hnorm_parseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_le : i ≤ lastIdx := Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.2)
    exact mul_le_mul_of_nonneg_right (hsym.eigenvalues_antitone hfin hi_le) (sq_nonneg _)
  rw [← hsq_eig, ← mul_pow] at hlow
  exact le_of_sq_le_sq hlow (norm_nonneg _)

/-- Coercivity constant $\lambda(Q)$ (`root.tex`, line 383):
$\lambda(Q) = \sigma_{\min}(Q)/\sqrt{n}$ for $p=1$ and $\sigma_{\min}(Q)/\sqrt{n_Q}$ for
$p=\infty$. -/
noncomputable def coercivityLambda {nQ n : ℕ} (p : StageNormType)
    (Q : Matrix (Fin nQ) (Fin n) ℝ) : ℝ :=
  match p with
  | .l1 => smallestSingularValue Q / √(n : ℝ)
  | .linf => smallestSingularValue Q / √(nQ : ℝ)

theorem coercivityLambda_pos {nQ n : ℕ} (hn : 0 < n) (hnQ : 0 < nQ) (p : StageNormType)
    {Q : Matrix (Fin nQ) (Fin n) ℝ} (hinj : Function.Injective Q.mulVec) :
    0 < coercivityLambda p Q := by
  have hsig := smallestSingularValue_pos_of_injective hinj
  cases p with
  | l1 =>
    dsimp [coercivityLambda]
    exact div_pos hsig (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  | linf =>
    dsimp [coercivityLambda]
    exact div_pos hsig (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnQ))

/-- Coercivity inequality $\|Qx\|_p \ge \lambda(Q) \|x\|_p$ (`root.tex`, line 381). -/
theorem stageNorm_mulVec_ge_lambda {nQ n : ℕ} (hn : 0 < n) (hnQ : 0 < nQ) (p : StageNormType)
    (Q : Matrix (Fin nQ) (Fin n) ℝ) (x : Fin n → ℝ) :
    coercivityLambda p Q * stageNorm p x ≤ stageNorm p (Q *ᵥ x) := by
  have h2 := smallestSingularValue_mul_euclidean_le hn Q x
  have hsig_nonneg : 0 ≤ smallestSingularValue Q := smallestSingularValue_nonneg Q
  cases p with
  | l1 =>
    dsimp [coercivityLambda]
    have hcs : stageNorm .l1 x ≤ √(n : ℝ) * √(∑ j : Fin n, x j ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ |x j|)
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, one_mul, sq_abs] at hsq
      have h1 : (stageNorm .l1 x) ^ 2 ≤ (√(n : ℝ) * √(∑ j : Fin n, x j ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
        exact hsq
      exact le_of_sq_le_sq h1 (by positivity)
    have hupper : √(∑ i : Fin nQ, (Q *ᵥ x) i ^ 2) ≤ stageNorm .l1 (Q *ᵥ x) := by
      have hsq : ∑ i : Fin nQ, (Q *ᵥ x) i ^ 2 ≤ (stageNorm .l1 (Q *ᵥ x)) ^ 2 := by
        simp only [stageNorm_l1_eq]
        calc
          ∑ i : Fin nQ, (Q *ᵥ x) i ^ 2 = ∑ i : Fin nQ, |(Q *ᵥ x) i| ^ 2 := by simp [sq_abs]
          _ ≤ (∑ i : Fin nQ, |(Q *ᵥ x) i|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      exact Real.sqrt_le_iff.mpr ⟨stageNorm_nonneg _ _, hsq⟩
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    calc
      smallestSingularValue Q / √(n : ℝ) * stageNorm .l1 x
          ≤ smallestSingularValue Q / √(n : ℝ) * (√(n : ℝ) * √(∑ j : Fin n, x j ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (div_nonneg hsig_nonneg hsqrt_pos.le)
      _ = smallestSingularValue Q * √(∑ j : Fin n, x j ^ 2) := by
        field_simp
      _ ≤ √(∑ i : Fin nQ, (Q *ᵥ x) i ^ 2) := h2
      _ ≤ stageNorm .l1 (Q *ᵥ x) := hupper
  | linf =>
    dsimp [coercivityLambda]
    have hlow : stageNorm .linf x ≤ √(∑ j : Fin n, x j ^ 2) := by
      rw [stageNorm_linf_le_iff (Real.sqrt_nonneg _)]
      intro j
      have hsq : |x j| ^ 2 ≤ ∑ k : Fin n, x k ^ 2 := by
        rw [sq_abs]
        exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact Real.le_sqrt_of_sq_le hsq
    have hupper : √(∑ i : Fin nQ, (Q *ᵥ x) i ^ 2) ≤ √(nQ : ℝ) * stageNorm .linf (Q *ᵥ x) := by
      have hsq : ∑ i : Fin nQ, (Q *ᵥ x) i ^ 2 ≤ (√(nQ : ℝ) * stageNorm .linf (Q *ᵥ x)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        calc
          ∑ i : Fin nQ, (Q *ᵥ x) i ^ 2 ≤ ∑ _i : Fin nQ, (stageNorm .linf (Q *ᵥ x)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := abs_apply_le_stageNorm .linf (Q *ᵥ x) i
            have habs : |(|(Q *ᵥ x) i|)| ≤ |stageNorm .linf (Q *ᵥ x)| := by
              rw [abs_abs, abs_of_nonneg (stageNorm_nonneg _ _)]
              exact hi
            have hsqi : |(Q *ᵥ x) i| ^ 2 ≤ (stageNorm .linf (Q *ᵥ x)) ^ 2 := sq_le_sq.mpr habs
            rwa [sq_abs] at hsqi
          _ = (nQ : ℝ) * (stageNorm .linf (Q *ᵥ x)) ^ 2 := by simp
      exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (stageNorm_nonneg _ _), hsq⟩
    have hsqrt_pos : 0 < √(nQ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnQ)
    calc
      smallestSingularValue Q / √(nQ : ℝ) * stageNorm .linf x
          ≤ smallestSingularValue Q / √(nQ : ℝ) * √(∑ j : Fin n, x j ^ 2) :=
            mul_le_mul_of_nonneg_left hlow (div_nonneg hsig_nonneg hsqrt_pos.le)
      _ = (smallestSingularValue Q * √(∑ j : Fin n, x j ^ 2)) / √(nQ : ℝ) :=
        div_mul_eq_mul_div _ _ _
      _ ≤ (√(nQ : ℝ) * stageNorm .linf (Q *ᵥ x)) / √(nQ : ℝ) :=
        div_le_div_of_nonneg_right (le_trans h2 hupper) hsqrt_pos.le
      _ = stageNorm .linf (Q *ᵥ x) := by field_simp

/-! ### Discrete-Time PWA System and CITOC Problem (`root.tex`, Section 2 & 4.1) -/

/-- Discrete-time piecewise affine (PWA) system (`\label{eq:pwa_sys}`, lines 78–91). -/
structure PwaSystem (n m : ℕ) where
  /-- Number of polyhedral regions $n_d$. -/
  numRegions : ℕ
  /-- Joint state-input polyhedral regions $\mathcal{D}_i \subseteq \mathbb{R}^{n+m}$. -/
  jointRegions : Fin numRegions → Set (Fin (n + m) → ℝ)
  /-- State transition matrices $A_i \in \mathbb{R}^{n \times n}$. -/
  stateMat : Fin numRegions → Matrix (Fin n) (Fin n) ℝ
  /-- Input matrices $B_i \in \mathbb{R}^{n \times m}$. -/
  inputMat : Fin numRegions → Matrix (Fin n) (Fin m) ℝ
  /-- Affine offset vectors $f_i \in \mathbb{R}^n$. -/
  offset : Fin numRegions → (Fin n → ℝ)
  /-- Polyhedral partition condition on $\{\mathcal{D}_i\}_{i=1}^{n_d}$. -/
  partition_valid : IsPolyhedralPartition jointRegions (⋃ i, jointRegions i)

/-- Stack `(x, u)` into `Fin (n + m) → ℝ`. -/
def stackStateInput {n m : ℕ} (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin (n + m) → ℝ :=
  Fin.append x u

@[simp]
theorem stackStateInput_castAdd {n m : ℕ} (x : Fin n → ℝ) (u : Fin m → ℝ) (a : Fin n) :
    stackStateInput x u (Fin.castAdd m a) = x a :=
  Fin.append_left x u a

@[simp]
theorem stackStateInput_natAdd {n m : ℕ} (x : Fin n → ℝ) (u : Fin m → ℝ) (b : Fin m) :
    stackStateInput x u (Fin.natAdd n b) = u b :=
  Fin.append_right x u b

/-- Joint state-input constraint domain $\mathcal{D} = \bigcup_{i=1}^{n_d} \mathcal{D}_i$
(`root.tex`, line 86). -/
def PwaSystem.domain {n m : ℕ} (sys : PwaSystem n m) : Set (Fin (n + m) → ℝ) :=
  ⋃ i, sys.jointRegions i

theorem PwaSystem.domain_def {n m : ℕ} (sys : PwaSystem n m) :
    sys.domain = ⋃ i, sys.jointRegions i := by
  rw [PwaSystem.domain]

@[simp]
theorem PwaSystem.mem_domain_iff {n m : ℕ} (sys : PwaSystem n m) (z : Fin (n + m) → ℝ) :
    z ∈ sys.domain ↔ ∃ i, z ∈ sys.jointRegions i :=
  Set.mem_iUnion

/-- Evaluation $f_{\mathrm{PWA}}(x, u) = A_i x + B_i u + f_i$ if $(x, u) \in \mathcal{D}_i$
(`\label{eq:pwa_sys}`, lines 80–84). -/
noncomputable def PwaSystem.eval {n m : ℕ} (sys : PwaSystem n m)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  @dite _ (∃ i, stackStateInput x u ∈ sys.jointRegions i) (Classical.propDecidable _)
    (fun h ↦
      let i := Classical.choose h
      sys.stateMat i *ᵥ x + sys.inputMat i *ᵥ u + sys.offset i)
    (fun _ ↦ 0)

theorem PwaSystem.eval_eq_of_mem {n m : ℕ} (sys : PwaSystem n m) {i : Fin sys.numRegions}
    {x : Fin n → ℝ} {u : Fin m → ℝ} (hxu : stackStateInput x u ∈ sys.jointRegions i) :
    sys.eval x u = sys.stateMat i *ᵥ x + sys.inputMat i *ᵥ u + sys.offset i := by
  classical
  have hex : ∃ j, stackStateInput x u ∈ sys.jointRegions j := ⟨i, hxu⟩
  dsimp [PwaSystem.eval]
  split_ifs
  have hj : stackStateInput x u ∈ sys.jointRegions (Classical.choose hex) :=
    Classical.choose_spec hex
  have hij : Classical.choose hex = i := by
    by_contra hne
    exact disjoint_left.mp ((isPolyhedralPartition_iff.mp sys.partition_valid).2.2.2.1 _ _ hne)
      hj hxu
  rw [hij]

/-- State trajectory generated by initial state $x_0$ and input sequence $U = (u_t)_{t \ge 0}$. -/
noncomputable def PwaSystem.traj {n m : ℕ} (sys : PwaSystem n m)
    (x₀ : Fin n → ℝ) (uSeq : ℕ → (Fin m → ℝ)) : ℕ → (Fin n → ℝ)
  | 0 => x₀
  | t + 1 => sys.eval (sys.traj x₀ uSeq t) (uSeq t)

@[simp]
theorem PwaSystem.traj_zero {n m : ℕ} (sys : PwaSystem n m)
    (x₀ : Fin n → ℝ) (uSeq : ℕ → (Fin m → ℝ)) :
    sys.traj x₀ uSeq 0 = x₀ := by
  dsimp [PwaSystem.traj]

@[simp]
theorem PwaSystem.traj_succ {n m : ℕ} (sys : PwaSystem n m)
    (x₀ : Fin n → ℝ) (uSeq : ℕ → (Fin m → ℝ)) (t : ℕ) :
    sys.traj x₀ uSeq (t + 1) = sys.eval (sys.traj x₀ uSeq t) (uSeq t) := by
  dsimp [PwaSystem.traj]

/-- Stage cost $g(x, u) = \|Qx\|_p + \|Ru\|_p$ (`root.tex`, line 95). -/
def stageCost {n m nQ mR : ℕ} (p : StageNormType)
    (Q : Matrix (Fin nQ) (Fin n) ℝ) (R : Matrix (Fin mR) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  stageNorm p (Q *ᵥ x) + stageNorm p (R *ᵥ u)

theorem stageCost_def {n m nQ mR : ℕ} (p : StageNormType)
    (Q : Matrix (Fin nQ) (Fin n) ℝ) (R : Matrix (Fin mR) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    stageCost p Q R x u = stageNorm p (Q *ᵥ x) + stageNorm p (R *ᵥ u) := by
  rw [stageCost]

@[simp]
theorem stageCost_nonneg {n m nQ mR : ℕ} (p : StageNormType)
    (Q : Matrix (Fin nQ) (Fin n) ℝ) (R : Matrix (Fin mR) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    0 ≤ stageCost p Q R x u :=
  add_nonneg (stageNorm_nonneg _ _) (stageNorm_nonneg _ _)

/-- Constrained infinite-time optimal control (CITOC) problem
(`\label{citoc:cost}`–`\eqref{citoc:constr}`). -/
structure CitocProblem (n m nQ mR : ℕ) where
  /-- Underlying piecewise affine dynamical system. -/
  sys : PwaSystem n m
  /-- Stage cost norm type ($p \in \{1, \infty\}$). -/
  normType : StageNormType
  /-- State weighting matrix $Q \in \mathbb{R}^{n_Q \times n}$. -/
  Q : Matrix (Fin nQ) (Fin n) ℝ
  /-- Input weighting matrix $R \in \mathbb{R}^{m_R \times m}$. -/
  R : Matrix (Fin mR) (Fin m) ℝ

/-- Infinite-horizon feasibility of an input sequence $U_\infty$ from $x_0$
(`\label{citoc:constr}`). -/
def CitocProblem.IsFeasible {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (x₀ : Fin n → ℝ) (uSeq : ℕ → (Fin m → ℝ)) : Prop :=
  ∀ t : ℕ, stackStateInput (prob.sys.traj x₀ uSeq t) (uSeq t) ∈ prob.sys.domain

theorem CitocProblem.isFeasible_iff {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (x₀ : Fin n → ℝ) (uSeq : ℕ → (Fin m → ℝ)) :
    prob.IsFeasible x₀ uSeq ↔
      ∀ t : ℕ, stackStateInput (prob.sys.traj x₀ uSeq t) (uSeq t) ∈ prob.sys.domain :=
  Iff.rfl

/-- Infinite-horizon cost $J_\infty(x_0, U_\infty) = \sum_{t=0}^\infty g(x_t, u_t)$
(`root.tex`, line 94). -/
noncomputable def CitocProblem.trajCost {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (x₀ : Fin n → ℝ) (uSeq : ℕ → (Fin m → ℝ)) : ℝ :=
  ∑' t : ℕ, stageCost prob.normType prob.Q prob.R (prob.sys.traj x₀ uSeq t) (uSeq t)

theorem CitocProblem.trajCost_def {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (x₀ : Fin n → ℝ) (uSeq : ℕ → (Fin m → ℝ)) :
    prob.trajCost x₀ uSeq =
      ∑' t : ℕ, stageCost prob.normType prob.Q prob.R (prob.sys.traj x₀ uSeq t) (uSeq t) := by
  rw [CitocProblem.trajCost]

/-- Dynamic programming feasible sets $\mathcal{X}_k$ (`\label{dp:iter_0}`, `\label{dp:iter_2}`). -/
def CitocProblem.dpFeasibleSet {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR) :
    ℕ → Set (Fin n → ℝ)
  | 0 => {x : Fin n → ℝ | ∃ u : Fin m → ℝ, stackStateInput x u ∈ prob.sys.domain}
  | k + 1 => {x : Fin n → ℝ | ∃ u : Fin m → ℝ,
      stackStateInput x u ∈ prob.sys.domain ∧ prob.sys.eval x u ∈ prob.dpFeasibleSet k}

@[simp]
theorem CitocProblem.mem_dpFeasibleSet_zero_iff {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (x : Fin n → ℝ) :
    x ∈ prob.dpFeasibleSet 0 ↔ ∃ u : Fin m → ℝ, stackStateInput x u ∈ prob.sys.domain :=
  Iff.rfl

@[simp]
theorem CitocProblem.mem_dpFeasibleSet_succ_iff {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (k : ℕ) (x : Fin n → ℝ) :
    x ∈ prob.dpFeasibleSet (k + 1) ↔
      ∃ u : Fin m → ℝ,
        stackStateInput x u ∈ prob.sys.domain ∧ prob.sys.eval x u ∈ prob.dpFeasibleSet k :=
  Iff.rfl

/-- Dynamic programming value functions $J_k$ (`\label{dp:iter_0}`, `\label{dp:iter_1}`). -/
noncomputable def CitocProblem.dpValue {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR) :
    ℕ → (Fin n → ℝ) → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => fun x ↦
      sInf {r : ℝ | ∃ u : Fin m → ℝ,
        stackStateInput x u ∈ prob.sys.domain ∧ prob.sys.eval x u ∈ prob.dpFeasibleSet k ∧
        r = stageCost prob.normType prob.Q prob.R x u + prob.dpValue k (prob.sys.eval x u)}

@[simp]
theorem CitocProblem.dpValue_zero {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (x : Fin n → ℝ) :
    prob.dpValue 0 x = 0 := by
  rw [CitocProblem.dpValue]

theorem CitocProblem.dpValue_succ {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (k : ℕ) (x : Fin n → ℝ) :
    prob.dpValue (k + 1) x =
      sInf {r : ℝ | ∃ u : Fin m → ℝ,
        stackStateInput x u ∈ prob.sys.domain ∧ prob.sys.eval x u ∈ prob.dpFeasibleSet k ∧
        r = stageCost prob.normType prob.Q prob.R x u + prob.dpValue k (prob.sys.eval x u)} := by
  rw [CitocProblem.dpValue]

/-- Assumption 1 (`\label{assum:origin}`, lines 105–107): the origin $(0_n, 0_m)$ lies in
$\mathcal{D}$ and is an equilibrium point $f_{\mathrm{PWA}}(0_n, 0_m) = 0_n$. -/
def CitocProblem.OriginEquilibrium {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR) : Prop :=
  stackStateInput (0 : Fin n → ℝ) (0 : Fin m → ℝ) ∈ prob.sys.domain ∧
    prob.sys.eval 0 0 = 0

theorem CitocProblem.originEquilibrium_iff {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR) :
    prob.OriginEquilibrium ↔
      stackStateInput (0 : Fin n → ℝ) (0 : Fin m → ℝ) ∈ prob.sys.domain ∧
        prob.sys.eval 0 0 = 0 :=
  Iff.rfl

/-- Assumption 2 (`\label{assum:Jfinite}`, lines 108–110): CITOC attains its finite infimum
$J^\star_\infty(x)$ on $\mathcal{X}_\infty$, and $Q$ has full column rank. -/
structure CitocProblem.WellPosed {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR) : Type where
  /-- Infinite-horizon feasible initial-state set $\mathcal{X}_\infty$. -/
  feasibleSet : Set (Fin n → ℝ)
  /-- Optimal infinite-horizon value function $J^\star_\infty : \mathbb{R}^n \to \mathbb{R}$. -/
  optValue : (Fin n → ℝ) → ℝ
  /-- Attaining optimal infinite-horizon control sequence $U^\star_\infty(x)$ for
  $x \in \mathcal{X}_\infty$. -/
  optInput : (Fin n → ℝ) → ℕ → (Fin m → ℝ)
  /-- Full column rank of $Q$. -/
  q_injective : Function.Injective prob.Q.mulVec
  opt_feasible : ∀ x ∈ feasibleSet, prob.IsFeasible x (optInput x)
  opt_summable : ∀ x ∈ feasibleSet,
    Summable fun t ↦ stageCost prob.normType prob.Q prob.R
      (prob.sys.traj x (optInput x) t) (optInput x t)
  opt_value_eq : ∀ x ∈ feasibleSet, optValue x = prob.trajCost x (optInput x)
  opt_le : ∀ x ∈ feasibleSet, ∀ uSeq : ℕ → (Fin m → ℝ),
    prob.IsFeasible x uSeq →
    Summable (fun t ↦ stageCost prob.normType prob.Q prob.R
      (prob.sys.traj x uSeq t) (uSeq t)) →
    optValue x ≤ prob.trajCost x uSeq

/-- Sublevel set $\mathcal{X}_C := \{x \in \mathcal{X}_\infty : J^\star_\infty(x) \le C\}$
(`root.tex`, line 391). -/
def CitocProblem.sublevelSet {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (wp : prob.WellPosed) (C : ℝ) : Set (Fin n → ℝ) :=
  {x ∈ wp.feasibleSet | wp.optValue x ≤ C}

@[simp]
theorem CitocProblem.mem_sublevelSet_iff {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (wp : prob.WellPosed) (C : ℝ) (x : Fin n → ℝ) :
    x ∈ prob.sublevelSet wp C ↔ x ∈ wp.feasibleSet ∧ wp.optValue x ≤ C :=
  Iff.rfl

/-- $p$-norm ball $\Omega_r := \{x \in \mathbb{R}^n : \|x\|_p \le r\}$ (`root.tex`, line 323). -/
def normBall {n : ℕ} (p : StageNormType) (r : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | stageNorm p x ≤ r}

@[simp]
theorem mem_normBall_iff {n : ℕ} (p : StageNormType) (r : ℝ) (x : Fin n → ℝ) :
    x ∈ normBall p r ↔ stageNorm p x ≤ r :=
  Iff.rfl

/-- Lemma 2 (`\label{lemma2}`, lines 376–384): under Assumptions 1–2, for every
$x_0 \in \mathcal{X}_\infty$ and every $r > 0$, there exists $N \ge 1$ such that the optimal
trajectory from $x_0$ enters $\Omega_r$ at step $N$. -/
theorem CitocProblem.lemma2_finite_entry {n m nQ mR : ℕ} (hn : 0 < n) (hnQ : 0 < nQ)
    (prob : CitocProblem n m nQ mR) (wp : prob.WellPosed)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ wp.feasibleSet) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, 1 ≤ N ∧ prob.sys.traj x₀ (wp.optInput x₀) N ∈ normBall prob.normType r := by
  by_contra hno
  push Not at hno
  have hlam_pos : 0 < coercivityLambda prob.normType prob.Q :=
    coercivityLambda_pos hn hnQ prob.normType wp.q_injective
  have hterm_ge : ∀ t : ℕ, 1 ≤ t →
      coercivityLambda prob.normType prob.Q * r ≤
        stageCost prob.normType prob.Q prob.R
          (prob.sys.traj x₀ (wp.optInput x₀) t) (wp.optInput x₀ t) := by
    intro t ht
    have hgt : r < stageNorm prob.normType (prob.sys.traj x₀ (wp.optInput x₀) t) :=
      lt_of_not_ge (hno t ht)
    have hq := stageNorm_mulVec_ge_lambda hn hnQ prob.normType prob.Q
      (prob.sys.traj x₀ (wp.optInput x₀) t)
    calc
      coercivityLambda prob.normType prob.Q * r
          ≤ coercivityLambda prob.normType prob.Q *
              stageNorm prob.normType (prob.sys.traj x₀ (wp.optInput x₀) t) :=
            mul_le_mul_of_nonneg_left hgt.le hlam_pos.le
      _ ≤ stageNorm prob.normType (prob.Q *ᵥ prob.sys.traj x₀ (wp.optInput x₀) t) := hq
      _ ≤ stageCost prob.normType prob.Q prob.R
            (prob.sys.traj x₀ (wp.optInput x₀) t) (wp.optInput x₀ t) :=
        le_add_of_nonneg_right (stageNorm_nonneg _ _)
  have hsum := wp.opt_summable x₀ hx₀
  have htend : Tendsto (fun t ↦ stageCost prob.normType prob.Q prob.R
      (prob.sys.traj x₀ (wp.optInput x₀) t) (wp.optInput x₀ t)) atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  have hev : ∀ᶠ t in atTop,
      stageCost prob.normType prob.Q prob.R
        (prob.sys.traj x₀ (wp.optInput x₀) t) (wp.optInput x₀ t) <
        coercivityLambda prob.normType prob.Q * r :=
    (tendsto_order.mp htend).2 _ (mul_pos hlam_pos hr)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  have hNN := hN N le_rfl
  linarith [hNN.1, hterm_ge N hNN.2]

end Papers.arxiv_2608_19530
