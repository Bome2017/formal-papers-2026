module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Marieke Heidema, Henk J. van
   Waarde, "Robust stabilization of discrete-time linear systems requires nonlinear dynamic
   feedback", arXiv:2608.19010, https://arxiv.org/abs/2608.19010. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19010.QuadraticStabilization

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Fundamental Limitations of Static and Linear Dynamic State-Feedback

This module formalizes the fundamental impossibility results showing that neither nonlinear static
state-feedback $u(t) = g(x(t))$ nor linear dynamic state-feedback $z(t + 1) = K z(t) + L x(t)$,
$u(t) = M z(t) + N x(t)$ suffices in general to robustly stabilize all systems in a compact subset
$\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}$ of stabilizable discrete-time linear
systems:

* **Static state-feedback limitation**: `Papers.arxiv_2608_19010.staticClosedLoopMap`,
  `Papers.arxiv_2608_19010.EnablesStaticRobustStabilization`, the compact scalar witness set
  `Papers.arxiv_2608_19010.scalarStaticWitnessSet` strictly contained in $\Sigma_{\mathrm{stab}}$
  for $n = m = 1$
  (`Papers.arxiv_2608_19010.exists_isCompact_subset_not_enablesStaticRobustStabilization_one`),
  and its lifting to
  all $n, m > 0$
  (`Papers.arxiv_2608_19010.exists_isCompact_subset_not_enablesStaticRobustStabilization`).
* **Linear dynamic state-feedback limitation**: `Papers.arxiv_2608_19010.linearDynamicCtrlUpdate`,
  `Papers.arxiv_2608_19010.linearDynamicCtrlInput`,
  `Papers.arxiv_2608_19010.linearDynamicBlockMatrix`, block-matrix trajectory
  iteration formulas, `Papers.arxiv_2608_19010.hasBoundedCtrlStateOn_iff_isBounded_norm`,
  `Papers.arxiv_2608_19010.EnablesLinearDynamicRobustStabilization`, decoupling $B M = 0$ under
  uniform partial
  Lyapunov stability
  (`Papers.arxiv_2608_19010.mul_eq_zero_of_isPartiallyLyapunovStable_linearDynamic`), the
  three-point compact set `Papers.arxiv_2608_19010.linearDynamicWitnessSet` refuting both uniform
  and pointwise
  linear dynamic stabilization
  (`Papers.arxiv_2608_19010.exists_isCompact_subset_not_enablesLinearDynamicRobustStabilization`,
  `Papers.arxiv_2608_19010.not_exists_tendsto_and_bounded_linearDynamicWitnessSet`), and the
  combined limitation
  (`Papers.arxiv_2608_19010.exists_isCompact_subset_not_static_and_not_linearDynamic`).
* **Two-point trace-bound analysis**:
  `Papers.arxiv_2608_19010.exists_isSchurStable_linearDynamic_twoPoint_trace_gt_two` and
  `Papers.arxiv_2608_19010.not_enablesLinearDynamicRobustStabilization_twoPoint_trace_gt_two` on
  $\{([0], [1]), ([3], [1])\}$ with $\mathrm{tr}(\hat{A}) = 3 > 2n$.

## Main declarations

* `Papers.arxiv_2608_19010.staticClosedLoopMap`,
  `Papers.arxiv_2608_19010.staticClosedLoopMap_def`,
  `Papers.arxiv_2608_19010.staticClosedLoopMap_apply`,
  `Papers.arxiv_2608_19010.EnablesStaticRobustStabilization`,
  `Papers.arxiv_2608_19010.enablesStaticRobustStabilization_def`,
  `Papers.arxiv_2608_19010.enablesStaticRobustStabilization_iff`,
  `Papers.arxiv_2608_19010.enablesStaticRobustStabilization_empty`,
  `Papers.arxiv_2608_19010.EnablesStaticRobustStabilization.of_subset`,
  `Papers.arxiv_2608_19010.EnablesStaticRobustStabilization.enablesRobustStabilization`,
  `Papers.arxiv_2608_19010.scalarStaticWitnessSet`,
  `Papers.arxiv_2608_19010.scalarStaticWitnessSet_def`,
  `Papers.arxiv_2608_19010.mem_scalarStaticWitnessSet_iff`,
  `Papers.arxiv_2608_19010.isCompact_scalarStaticWitnessSet`,
  `Papers.arxiv_2608_19010.scalarStaticWitnessSet_subset_stabilizableSet`,
  `Papers.arxiv_2608_19010.scalarStaticWitnessSet_ssubset_stabilizableSet`,
  `Papers.arxiv_2608_19010.not_enablesStaticRobustStabilization_scalarStaticWitnessSet`,
  `Papers.arxiv_2608_19010.exists_isCompact_subset_not_enablesStaticRobustStabilization_one`,
  `Papers.arxiv_2608_19010.exists_isCompact_subset_not_enablesStaticRobustStabilization`.
* `Papers.arxiv_2608_19010.linearDynamicCtrlUpdate`,
  `Papers.arxiv_2608_19010.linearDynamicCtrlUpdate_def`,
  `Papers.arxiv_2608_19010.linearDynamicCtrlUpdate_apply`,
  `Papers.arxiv_2608_19010.linearDynamicCtrlInput`,
  `Papers.arxiv_2608_19010.linearDynamicCtrlInput_def`,
  `Papers.arxiv_2608_19010.linearDynamicCtrlInput_apply`,
  `Papers.arxiv_2608_19010.linearDynamicBlockMatrix`,
  `Papers.arxiv_2608_19010.linearDynamicBlockMatrix_def`,
  `Papers.arxiv_2608_19010.closedLoopMap_linearDynamic_apply`,
  `Papers.arxiv_2608_19010.sumElim_closedLoopMap_iterate_linearDynamic`,
  `Papers.arxiv_2608_19010.closedLoopState_linearDynamic`,
  `Papers.arxiv_2608_19010.closedLoopCtrlState_linearDynamic`,
  `Papers.arxiv_2608_19010.hasBoundedCtrlStateOn_iff_isBounded_norm`,
  `Papers.arxiv_2608_19010.EnablesLinearDynamicRobustStabilization`,
  `Papers.arxiv_2608_19010.enablesLinearDynamicRobustStabilization_def`,
  `Papers.arxiv_2608_19010.enablesLinearDynamicRobustStabilization_iff`,
  `Papers.arxiv_2608_19010.enablesLinearDynamicRobustStabilization_empty`,
  `Papers.arxiv_2608_19010.EnablesLinearDynamicRobustStabilization.of_subset`,
  `Papers.arxiv_2608_19010.EnablesLinearDynamicRobustStabilization.enablesRobustStabilization`,
  `Papers.arxiv_2608_19010.mul_eq_zero_of_isPartiallyLyapunovStable_linearDynamic`,
  `Papers.«arxiv-
  2608.19010».EnablesLinearDynamicRobustStabilization.enablesStaticRobustStabilization`,
  `Papers.arxiv_2608_19010.EnablesLinearDynamicRobustStabilization.exists_isSchurStable_add_mul`,
  `Papers.arxiv_2608_19010.linearDynamicWitnessSet`,
  `Papers.arxiv_2608_19010.linearDynamicWitnessSet_def`,
  `Papers.arxiv_2608_19010.isCompact_linearDynamicWitnessSet`,
  `Papers.arxiv_2608_19010.linearDynamicWitnessSet_subset_stabilizableSet`,
  `Papers.arxiv_2608_19010.not_exists_tendsto_and_bounded_linearDynamicWitnessSet`,
  `Papers.arxiv_2608_19010.not_enablesLinearDynamicRobustStabilization_linearDynamicWitnessSet`,
  `Papers.arxiv_2608_19010.exists_isCompact_subset_not_enablesLinearDynamicRobustStabilization`,
  `Papers.arxiv_2608_19010.exists_isCompact_subset_not_static_and_not_linearDynamic`,
  `Papers.arxiv_2608_19010.exists_isSchurStable_linearDynamic_twoPoint_trace_gt_two`,
  `Papers.arxiv_2608_19010.not_enablesLinearDynamicRobustStabilization_twoPoint_trace_gt_two`.

## Source correspondence

Corresponds to Section VI (`fundamental_limitations.tex`) of Amir Shakouri, Marieke Heidema, and
Henk J. van Waarde,
*Robust Stabilization of Discrete-Time Linear Systems Requires Nonlinear Dynamic Feedback*
(`arXiv:2608.19010`):
* `\label{sec:IV-static}` (`lines 7–83`):
  `Papers.arxiv_2608_19010.staticClosedLoopMap`,
  `Papers.arxiv_2608_19010.EnablesStaticRobustStabilization`,
  `Papers.arxiv_2608_19010.scalarStaticWitnessSet`,
  `Papers.arxiv_2608_19010.exists_isCompact_subset_not_enablesStaticRobustStabilization_one`,
  `Papers.arxiv_2608_19010.exists_isCompact_subset_not_enablesStaticRobustStabilization`.
* `\label{sec:IV-lin}` (`lines 87–132`):
  `Papers.arxiv_2608_19010.linearDynamicCtrlUpdate`,
  `Papers.arxiv_2608_19010.linearDynamicCtrlInput`,
  `Papers.arxiv_2608_19010.linearDynamicBlockMatrix`,
  `Papers.arxiv_2608_19010.EnablesLinearDynamicRobustStabilization`,
  `Papers.arxiv_2608_19010.linearDynamicWitnessSet`,
  `Papers.arxiv_2608_19010.exists_isCompact_subset_not_enablesLinearDynamicRobustStabilization`,
  `Papers.arxiv_2608_19010.exists_isCompact_subset_not_static_and_not_linearDynamic`.

## Formalization Notes

In the compiled proof of `\label{thm: dynamic linear}` (`fundamental_limitations.tex:125–130`),
for $(\hat{A}, \hat{B}) \in \Sigma_{\mathrm{stab}}$ with $\mathrm{tr}(\hat{A}) > 2n$ and
$\Sigma_{\mathrm{pk}} = \{(0, \hat{B}), (\hat{A}, \hat{B})\}$, the closed-loop matrix
$F(A, B) = \begin{bmatrix} A + B N & B M \\ L & K \end{bmatrix}$ has size $(n + p) \times (n + p)$
rather than $n \times n$ (line 128 also writes $z_0 \in \mathbb{R}^n$ in place of $\mathbb{R}^p$,
and line 76 writes $g : \mathbb{R}^n \to \mathbb{R}^n$ in place of $\mathbb{R}^m$). Thus all
eigenvalues of $F$ lying in the closed unit disk yields $|\mathrm{tr}(F)| \le n + p$ rather than
$\le n$: for $n = m = 1$, $\hat{A} = [3]$, $\hat{B} = [1]$ ($\mathrm{tr}(\hat{A}) = 3 > 2n$),
`Papers.arxiv_2608_19010.exists_isSchurStable_linearDynamic_twoPoint_trace_gt_two` exhibits a $p =
2$ controller
making both $F(0, \hat{B})$ and $F(\hat{A}, \hat{B})$ Schur stable with $|\mathrm{tr}(F)| = 3 / 2 >
1 = n$. Under the literal combination of `\label{def: linear dynamic stab}` with uniform-in-$z_0$
partial Lyapunov stability (`problem_statement.tex:47–53`), $x_0 = 0$ forces
$B M = 0$ (`Papers.arxiv_2608_19010.mul_eq_zero_of_isPartiallyLyapunovStable_linearDynamic`),
reducing the plant
dynamics to static linear feedback
(`Papers.arxiv_2608_19010.not_enablesLinearDynamicRobustStabilization_twoPoint_trace_gt_two`).
Regardless of
whether uniform-in-$z_0$ partial Lyapunov stability is imposed, `\label{thm: dynamic linear}` holds
unconditionally for all $n, m \ge 1$ via `Papers.arxiv_2608_19010.linearDynamicWitnessSet`.
-/

@[expose] public section

namespace Papers.arxiv_2608_19010

open scoped Matrix

private lemma single_mul_single_same {n m k : ℕ} (i : Fin n) (j : Fin m) (l : Fin k) :
    Matrix.single i j (1 : ℝ) * Matrix.single j l (1 : ℝ) = Matrix.single i l (1 : ℝ) := by
  ext r c; by_cases hr : i = r <;> by_cases hc : l = c <;>
    simp [Matrix.mul_apply, Matrix.single_apply, hr, hc]

/-! ### 1. Fundamental Limitation of Static State-Feedback -/

section StaticFeedback

/-- One-step state-transition map $x \mapsto A x + B g(x)$ of $x(t + 1) = A x(t) + B u(t)$ in
closed loop with a static state-feedback law $u(t) = g(x(t))$. -/
noncomputable def staticClosedLoopMap {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ (g x).ofLp)

theorem staticClosedLoopMap_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    staticClosedLoopMap A B g = fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ (g x).ofLp) := rfl

@[simp, grind =]
theorem staticClosedLoopMap_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    staticClosedLoopMap A B g x = WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ (g x).ofLp) := rfl

/-- An uncertainty set $\Sigma_{\mathrm{pk}}$ enables robust stabilization by static state-feedback
if there exists $g : \mathbb{R}^n \to \mathbb{R}^m$ such that $x(t + 1) = A x(t) + B g(x(t))$ is
globally asymptotically stable for every $(A, B) \in \Sigma_{\mathrm{pk}}$. -/
def EnablesStaticRobustStabilization {n m : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
    ∀ ab ∈ S_pk, IsGloballyAsymptoticallyStable (staticClosedLoopMap ab.1 ab.2 g)

theorem enablesStaticRobustStabilization_def {n m : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :
    EnablesStaticRobustStabilization S_pk =
      (∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        ∀ ab ∈ S_pk, IsGloballyAsymptoticallyStable (staticClosedLoopMap ab.1 ab.2 g)) := rfl

@[grind =]
theorem enablesStaticRobustStabilization_iff {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)} :
    EnablesStaticRobustStabilization S_pk ↔
      ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        ∀ ab ∈ S_pk, IsGloballyAsymptoticallyStable (staticClosedLoopMap ab.1 ab.2 g) := Iff.rfl

/-- The empty uncertainty set enables robust stabilization by static state-feedback. -/
@[simp]
theorem enablesStaticRobustStabilization_empty {n m : ℕ} :
    EnablesStaticRobustStabilization
      (∅ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :=
  ⟨0, fun _ hab ↦ False.elim hab⟩

/-- Robust stabilization by static state-feedback is anti-monotone under set inclusion. -/
theorem EnablesStaticRobustStabilization.of_subset {n m : ℕ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hsub : S₁ ⊆ S₂) (h : EnablesStaticRobustStabilization S₂) :
    EnablesStaticRobustStabilization S₁ :=
  let ⟨g, hg⟩ := h; ⟨g, fun ab hab ↦ hg ab (hsub hab)⟩

/-- Robust stabilization by static state-feedback implies robust dynamic stabilization ($p = 1$,
$f = 0$, $g(x, z) = g_0(x)$). -/
theorem EnablesStaticRobustStabilization.enablesRobustStabilization {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (h : EnablesStaticRobustStabilization S_pk) : EnablesRobustStabilization S_pk := by
  obtain ⟨g₀, hg₀⟩ := h
  refine ⟨1, Nat.zero_lt_one, 0, fun xz ↦ g₀ xz.1, hasClosedLoopGASOn_iff.mpr fun ab hab ↦ ?_, ?_⟩
  · have hmap : closedLoopMap ab.1 ab.2
        (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (fun xz ↦ g₀ xz.1) = fun xz ↦ (staticClosedLoopMap ab.1 ab.2 g₀ xz.1, 0) := by
      ext xz <;> rfl
    rw [hmap, isPartiallyGloballyAsymptoticallyStable_prodMap_fst_iff]; exact hg₀ ab hab
  · rw [hasBoundedCtrlStateOn_iff_exists_norm_le]
    exact fun _ z₀ _ _ ↦ ⟨‖z₀‖, fun t ↦ by cases t <;> simp⟩

/-- The compact scalar witness set
$\Sigma_{\mathrm{s}} = \{(a, b) \mid a = 0,\; |b_{00}| \le 1\} \cup \{([2], [1])\}$ of stabilizable
scalar systems that cannot be simultaneously stabilized by any static state-feedback law. -/
def scalarStaticWitnessSet : Set (Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) :=
  {ab | ab.1 = 0 ∧ |ab.2 0 0| ≤ 1} ∪ {(Matrix.of fun _ _ ↦ (2 : ℝ), Matrix.of fun _ _ ↦ (1 : ℝ))}

theorem scalarStaticWitnessSet_def : scalarStaticWitnessSet = {ab | ab.1 = 0 ∧ |ab.2 0 0| ≤ 1} ∪
    {(Matrix.of fun _ _ ↦ (2 : ℝ), Matrix.of fun _ _ ↦ (1 : ℝ))} := rfl

@[simp, grind =]
theorem mem_scalarStaticWitnessSet_iff {ab : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ} :
    ab ∈ scalarStaticWitnessSet ↔ (ab.1 = 0 ∧ |ab.2 0 0| ≤ 1) ∨
      ab = (Matrix.of fun _ _ ↦ (2 : ℝ), Matrix.of fun _ _ ↦ (1 : ℝ)) := Iff.rfl

/-- The scalar static-limitation witness set `scalarStaticWitnessSet` is compact. -/
theorem isCompact_scalarStaticWitnessSet : IsCompact scalarStaticWitnessSet := by
  rw [scalarStaticWitnessSet_def]; refine IsCompact.union ?_ isCompact_singleton
  have himg :
      {ab : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ | ab.1 = 0 ∧ |ab.2 0 0| ≤ 1} =
        (fun b : ℝ ↦ ((0 : Matrix (Fin 1) (Fin 1) ℝ), Matrix.of fun _ _ ↦ b)) ''
          Set.Icc (-1 : ℝ) 1 := by
    ext ⟨A, B⟩; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, Prod.mk.injEq]
    exact ⟨fun ⟨hA, hb⟩ ↦
        ⟨B 0 0, abs_le.mp hb, hA.symm, by ext i j; fin_cases i; fin_cases j; rfl⟩,
      fun ⟨b, hb, hA, hB⟩ ↦ ⟨hA.symm, by rw [← hB]; exact abs_le.mpr hb⟩⟩
  rw [himg]
  exact isCompact_Icc.image (continuous_const.prodMk (continuous_matrix fun _ _ ↦ continuous_id))

/-- Every matrix pair in `scalarStaticWitnessSet` is Schur-stabilizable. -/
theorem scalarStaticWitnessSet_subset_stabilizableSet :
    scalarStaticWitnessSet ⊆ stabilizableSet 1 1 := by
  intro ⟨A, B⟩ hab; rw [mem_stabilizableSet_iff_isStabilizable, Matrix.isStabilizable_iff]
  rcases mem_scalarStaticWitnessSet_iff.mp hab with ⟨rfl, -⟩ | hpair
  · exact ⟨0, by simpa using (Matrix.isSchurStable_zero (n := Fin 1))⟩
  · rw [Prod.mk.injEq] at hpair; rcases hpair with ⟨rfl, rfl⟩
    refine ⟨Matrix.of fun _ _ ↦ (2 : ℝ), ?_⟩
    have hzero : (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ)) -
        (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) * (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ)) = 0 := by
      ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]
    rw [hzero]; exact Matrix.isSchurStable_zero

/-- The scalar witness set `scalarStaticWitnessSet` is a strict subset of `stabilizableSet 1 1`. -/
theorem scalarStaticWitnessSet_ssubset_stabilizableSet :
    scalarStaticWitnessSet ⊂ stabilizableSet 1 1 := by
  refine ⟨scalarStaticWitnessSet_subset_stabilizableSet, fun hsub ↦ ?_⟩
  let p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ :=
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ), 0)
  have hp_stab : p ∈ stabilizableSet 1 1 := by
    rw [mem_stabilizableSet_iff_isStabilizable, Matrix.isStabilizable_iff]
    exact ⟨0, by simpa [p] using (Matrix.isSchurStable_smul_one (n := Fin 1) (r := (1 / 2 : ℝ))
      (by norm_num : |(1 / 2 : ℝ)| < 1))⟩
  rcases mem_scalarStaticWitnessSet_iff.mp (hsub hp_stab) with ⟨h0, -⟩ | h2
  · have h00 := congrFun (congrFun h0 0) 0; norm_num [p] at h00
  · have h20 := congrFun (congrFun (congrArg Prod.fst h2) 0) 0; norm_num [p] at h20

/-- No static state-feedback map $g : \mathbb{R}^1 \to \mathbb{R}^1$ simultaneously globally
asymptotically stabilizes all systems in `scalarStaticWitnessSet`. -/
theorem not_enablesStaticRobustStabilization_scalarStaticWitnessSet :
    ¬ EnablesStaticRobustStabilization scalarStaticWitnessSet := by
  rintro ⟨g, hg⟩
  let vec1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ WithLp.toLp 2 fun _ ↦ y
  let g₁ : ℝ → ℝ := fun y ↦ (g (vec1 y)).ofLp 0
  have hvec1_self : ∀ x : EuclideanSpace ℝ (Fin 1), vec1 (x.ofLp 0) = x := fun x ↦ by
    ext i; fin_cases i; rfl
  by_cases hlt : ∀ y : ℝ, y ≠ 0 → |g₁ y| < |y|
  · let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    have hmem : (A, B) ∈ scalarStaticWitnessSet := mem_scalarStaticWitnessSet_iff.mpr (Or.inr rfl)
    let h := staticClosedLoopMap A B g; let x₀ : EuclideanSpace ℝ (Fin 1) := vec1 1
    have hge_one : ∀ t : ℕ, 1 ≤ |(h^[t] x₀).ofLp 0| := fun t ↦ by
      induction t with
      | zero => simp [x₀, vec1]
      | succ t ih =>
        let yt : ℝ := (h^[t] x₀).ofLp 0
        have hyt_ne : yt ≠ 0 := fun h0 ↦ by
          have h0' : (h^[t] x₀).ofLp 0 = 0 := h0; rw [h0', abs_zero] at ih; linarith
        have hg_eq : (g (h^[t] x₀)).ofLp 0 = g₁ yt := by dsimp [g₁, yt]; rw [hvec1_self]
        have hstep : (h^[t + 1] x₀).ofLp 0 = 2 * yt + g₁ yt := by
          rw [Function.iterate_succ_apply']; simp [h, A, B, yt, hg_eq, Matrix.mulVec, dotProduct]
        rw [hstep]; have habs_g := abs_lt.mp (hlt yt hyt_ne)
        rcases le_or_gt 0 yt with hpos | hneg
        · rw [abs_of_nonneg hpos] at ih habs_g; linarith [le_abs_self (2 * yt + g₁ yt)]
        · rw [abs_of_neg hneg] at ih habs_g; linarith [neg_le_abs (2 * yt + g₁ yt)]
    have htend : Filter.Tendsto (fun t : ℕ ↦ ‖h^[t] x₀‖) Filter.atTop (nhds 0) := by
      simpa using ((hg (A, B) hmem).tendsto_zero x₀).norm
    have hnorm_ge : ∀ t : ℕ, (1 : ℝ) ≤ ‖h^[t] x₀‖ := fun t ↦
      (hge_one t).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (h^[t] x₀) 0)
    linarith [ge_of_tendsto htend (Filter.Eventually.of_forall hnorm_ge)]
  · push Not at hlt; obtain ⟨y₀, hy₀_ne, hy₀_le⟩ := hlt
    have hg₁_pos : 0 < |g₁ y₀| := (abs_pos.mpr hy₀_ne).trans_le hy₀_le
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ y₀ / g₁ y₀
    have hb_le : |y₀ / g₁ y₀| ≤ 1 := by rw [abs_div]; exact (div_le_one hg₁_pos).mpr hy₀_le
    have hmem : ((0 : Matrix (Fin 1) (Fin 1) ℝ), B) ∈ scalarStaticWitnessSet :=
      mem_scalarStaticWitnessSet_iff.mpr (Or.inl ⟨rfl, hb_le⟩)
    let h := staticClosedLoopMap 0 B g; let x₀ : EuclideanSpace ℝ (Fin 1) := vec1 y₀
    have hfix : h x₀ = x₀ := by
      ext i; fin_cases i; have hg_eq : (g x₀).ofLp 0 = g₁ y₀ := rfl
      simp only [h, staticClosedLoopMap_apply, Matrix.zero_mulVec, zero_add, B, Matrix.mulVec,
        dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, hg_eq]
      exact div_mul_cancel₀ y₀ (abs_pos.mp hg₁_pos)
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ x₀) Filter.atTop (nhds 0) :=
      ((hg (0, B) hmem).tendsto_zero x₀).congr fun t ↦ Function.iterate_fixed hfix t
    have hx00 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
      (tendsto_nhds_unique tendsto_const_nhds hconst)
    exact hy₀_ne (by simpa [x₀, vec1] using hx00)

/-- For scalar single-input systems ($n = m = 1$), there exists a compact set
$\Sigma_{\mathrm{s}} \subset \Sigma_{\mathrm{stab}}$ that does not enable robust stabilization by
static state-feedback. -/
theorem exists_isCompact_subset_not_enablesStaticRobustStabilization_one :
    ∃ S_s : Set (Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ),
      IsCompact S_s ∧ S_s ⊂ stabilizableSet 1 1 ∧ ¬ EnablesStaticRobustStabilization S_s :=
  ⟨scalarStaticWitnessSet, isCompact_scalarStaticWitnessSet,
    scalarStaticWitnessSet_ssubset_stabilizableSet,
    not_enablesStaticRobustStabilization_scalarStaticWitnessSet⟩

private noncomputable def embedScalarVec {n : ℕ} (hn : 0 < n)
    (x₁ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin n) :=
  (x₁.ofLp 0) • PiLp.single 2 (⟨0, hn⟩ : Fin n) (1 : ℝ)

private lemma norm_embedScalarVec {n : ℕ} (hn : 0 < n) (x₁ : EuclideanSpace ℝ (Fin 1)) :
    ‖embedScalarVec hn x₁‖ = ‖x₁‖ := by
  have hx₁ : ‖x₁‖ = |x₁.ofLp 0| := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  rw [embedScalarVec, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, hx₁]

/-- For arbitrary positive state and input dimensions $n, m > 0$, there exists a compact subset
$\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}$ of stabilizable systems that does not
enable robust stabilization by static state-feedback. -/
theorem exists_isCompact_subset_not_enablesStaticRobustStabilization {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) :
    ∃ S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ),
      IsCompact S_pk ∧ S_pk ⊆ stabilizableSet n m ∧ ¬ EnablesStaticRobustStabilization S_pk := by
  let i₀ : Fin n := ⟨0, hn⟩; let j₀ : Fin m := ⟨0, hm⟩
  let E_nn : Matrix (Fin n) (Fin n) ℝ := Matrix.single i₀ i₀ 1
  let E_nm : Matrix (Fin n) (Fin m) ℝ := Matrix.single i₀ j₀ 1
  let emb : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ →
      Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
    fun ab ↦ (ab.1 0 0 • E_nn, ab.2 0 0 • E_nm)
  refine ⟨emb '' scalarStaticWitnessSet, isCompact_scalarStaticWitnessSet.image
    (by dsimp [emb]; fun_prop), ?_, ?_⟩
  · rintro _ ⟨ab, hab, rfl⟩; rw [mem_stabilizableSet_iff_isStabilizable, Matrix.isStabilizable_iff]
    rcases mem_scalarStaticWitnessSet_iff.mp hab with ⟨hA0, -⟩ | hpair
    · exact ⟨0, by simpa [emb, hA0] using (Matrix.isSchurStable_zero (n := Fin n))⟩
    · rw [Prod.mk.injEq] at hpair; rcases hpair with ⟨hA2, hB1⟩
      refine ⟨(2 : ℝ) • Matrix.single j₀ i₀ (1 : ℝ), ?_⟩
      have hemb : (emb ab).1 - (emb ab).2 * ((2 : ℝ) • Matrix.single j₀ i₀ (1 : ℝ)) = 0 := by
        dsimp [emb, E_nn, E_nm]; rw [hA2, hB1]
        simp only [Matrix.of_apply, one_smul, Matrix.mul_smul, single_mul_single_same, sub_self]
      rw [hemb]; exact Matrix.isSchurStable_zero
  · rintro ⟨g, hg⟩; apply not_enablesStaticRobustStabilization_scalarStaticWitnessSet
    let g₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x₁ ↦ WithLp.toLp 2 fun _ ↦ (g (embedScalarVec hn x₁)).ofLp j₀
    refine ⟨g₁, fun ab hab ↦ ?_⟩; have hgas := hg (emb ab) ⟨ab, hab, rfl⟩
    let h_n := staticClosedLoopMap (emb ab).1 (emb ab).2 g
    let h_1 := staticClosedLoopMap ab.1 ab.2 g₁
    have hsemiconj : Function.Semiconj (embedScalarVec hn) h_1 h_n := fun x₁ ↦ by
      ext r; by_cases hr : r = i₀
      · subst hr; simp [h_n, h_1, emb, E_nn, E_nm, g₁, embedScalarVec, i₀, Matrix.mulVec,
          dotProduct, Matrix.single_apply]
      · have hir : i₀ ≠ r := Ne.symm hr; have hr0 : r ≠ ⟨0, hn⟩ := hr
        simp [h_n, h_1, emb, E_nn, E_nm, embedScalarVec, Matrix.mulVec, dotProduct, hir, hr0]
    have hiter : ∀ (t : ℕ) (x₁ : EuclideanSpace ℝ (Fin 1)),
        h_n^[t] (embedScalarVec hn x₁) = embedScalarVec hn (h_1^[t] x₁) :=
      fun t x₁ ↦ (hsemiconj.iterate_right t x₁).symm
    rw [isGloballyAsymptoticallyStable_iff]
    refine ⟨isLyapunovStable_iff.mpr fun ε hε ↦ ?_, fun x₁ ↦ ?_⟩
    · obtain ⟨δ, hδ, hstab⟩ := isLyapunovStable_iff.mp hgas.isLyapunovStable ε hε
      exact ⟨δ, hδ, fun x₁ hx₁ t ↦ by
        rw [← norm_embedScalarVec hn, ← hiter t x₁]
        exact hstab (embedScalarVec hn x₁) (by rwa [norm_embedScalarVec hn]) t⟩
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have htend := (hgas.tendsto_zero (embedScalarVec hn x₁)).norm; rw [norm_zero] at htend
      exact htend.congr fun t ↦ by rw [hiter t x₁, norm_embedScalarVec hn]

end StaticFeedback

/-! ### 2. Fundamental Limitation of Linear Dynamic State-Feedback -/

section LinearDynamicFeedback

/-- Linear controller state-update map $(x, z) \mapsto L x + K z$ on
$\mathbb{R}^n \times \mathbb{R}^p$. -/
noncomputable def linearDynamicCtrlUpdate {n p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
  fun xz ↦ WithLp.toLp 2 (L *ᵥ xz.1.ofLp + K *ᵥ xz.2.ofLp)

theorem linearDynamicCtrlUpdate_def {n p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) :
    linearDynamicCtrlUpdate K L = fun xz ↦ WithLp.toLp 2 (L *ᵥ xz.1.ofLp + K *ᵥ xz.2.ofLp) := rfl

@[simp, grind =]
theorem linearDynamicCtrlUpdate_apply {n p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :
    linearDynamicCtrlUpdate K L xz = WithLp.toLp 2 (L *ᵥ xz.1.ofLp + K *ᵥ xz.2.ofLp) := rfl

/-- Linear controller input map $(x, z) \mapsto N x + M z$ from
$\mathbb{R}^n \times \mathbb{R}^p$ to $\mathbb{R}^m$. -/
noncomputable def linearDynamicCtrlInput {n m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) :=
  fun xz ↦ WithLp.toLp 2 (N *ᵥ xz.1.ofLp + M *ᵥ xz.2.ofLp)

theorem linearDynamicCtrlInput_def {n m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ) :
    linearDynamicCtrlInput M N = fun xz ↦ WithLp.toLp 2 (N *ᵥ xz.1.ofLp + M *ᵥ xz.2.ofLp) := rfl

@[simp, grind =]
theorem linearDynamicCtrlInput_apply {n m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ) (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :
    linearDynamicCtrlInput M N xz = WithLp.toLp 2 (N *ᵥ xz.1.ofLp + M *ᵥ xz.2.ofLp) := rfl

section LinearDynamicBlockTraj

variable {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (K : Matrix (Fin p) (Fin p) ℝ) (L : Matrix (Fin p) (Fin n) ℝ)
  (M : Matrix (Fin m) (Fin p) ℝ) (N : Matrix (Fin m) (Fin n) ℝ)

/-- Augmented $(n + p) \times (n + p)$ block matrix
$F(A, B) = \begin{bmatrix} A + B N & B M \\ L & K \end{bmatrix}$ governing the closed-loop
interconnection of $(A, B)$ with $(K, L, M, N)$. -/
def linearDynamicBlockMatrix : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ :=
  Matrix.fromBlocks (A + B * N) (B * M) L K

theorem linearDynamicBlockMatrix_def :
    linearDynamicBlockMatrix A B K L M N = Matrix.fromBlocks (A + B * N) (B * M) L K := rfl

/-- Explicit block-linear closed-loop step
$(x, z) \mapsto ((A + B N) x + B M z,\; L x + K z)$ for a linear dynamic controller. -/
theorem closedLoopMap_linearDynamic_apply
    (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :
    closedLoopMap A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) xz =
      (WithLp.toLp 2 ((A + B * N) *ᵥ xz.1.ofLp + (B * M) *ᵥ xz.2.ofLp),
        WithLp.toLp 2 (L *ᵥ xz.1.ofLp + K *ᵥ xz.2.ofLp)) := by
  rw [closedLoopMap_apply, linearDynamicCtrlUpdate_apply, linearDynamicCtrlInput_apply]; congr 2
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.add_mulVec, add_assoc]

/-- Iterating the closed-loop transition map of $(A, B)$ with $(K, L, M, N)$ for $t$ steps
coincides on stacked coordinates $\mathrm{Sum.elim}\;x_0\;z_0$ with multiplication by
`linearDynamicBlockMatrix A B K L M N ^ t`. -/
theorem sumElim_closedLoopMap_iterate_linearDynamic (t : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)) :
    Sum.elim
      ((closedLoopMap A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N))^[t]
        (x₀, z₀)).1.ofLp
      ((closedLoopMap A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N))^[t]
        (x₀, z₀)).2.ofLp =
      (linearDynamicBlockMatrix A B K L M N ^ t) *ᵥ Sum.elim x₀.ofLp z₀.ofLp := by
  have hstep : ∀ xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p),
      Sum.elim
        (closedLoopMap A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) xz).1.ofLp
        (closedLoopMap A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) xz).2.ofLp =
        linearDynamicBlockMatrix A B K L M N *ᵥ Sum.elim xz.1.ofLp xz.2.ofLp := fun xz ↦ by
    rw [closedLoopMap_linearDynamic_apply, linearDynamicBlockMatrix_def, Matrix.fromBlocks_mulVec]
    rfl
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Explicit formula for the $t$-step closed-loop plant state under linear dynamic feedback as the
first block of `(linearDynamicBlockMatrix A B K L M N ^ t) *ᵥ Sum.elim x₀.ofLp z₀.ofLp`. -/
theorem closedLoopState_linearDynamic (t : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)) :
    closedLoopState A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) t x₀ z₀ =
      WithLp.toLp 2
        (((linearDynamicBlockMatrix A B K L M N ^ t) *ᵥ Sum.elim x₀.ofLp z₀.ofLp) ∘ Sum.inl) := by
  ext i; simpa [closedLoopState_def, partialTraj₁_def] using
    congrFun (sumElim_closedLoopMap_iterate_linearDynamic A B K L M N t x₀ z₀) (Sum.inl i)

/-- Explicit formula for the $t$-step closed-loop controller state under linear dynamic feedback as
the second block of `(linearDynamicBlockMatrix A B K L M N ^ t) *ᵥ Sum.elim x₀.ofLp z₀.ofLp`. -/
theorem closedLoopCtrlState_linearDynamic (t : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)) :
    closedLoopCtrlState A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) t x₀ z₀ =
      WithLp.toLp 2
        (((linearDynamicBlockMatrix A B K L M N ^ t) *ᵥ Sum.elim x₀.ofLp z₀.ofLp) ∘ Sum.inr) := by
  ext j; simpa [closedLoopCtrlState_def, partialTraj₂_def] using
    congrFun (sumElim_closedLoopMap_iterate_linearDynamic A B K L M N t x₀ z₀) (Sum.inr j)

end LinearDynamicBlockTraj

/-- Trajectory-wise boundedness of $z(t, x_0, z_0)$ across $\Sigma_{\mathrm{pk}}$ is equivalent to
boundedness of the scalar norm sequence $t \mapsto \|z(t, x_0, z_0)\|$ in $\mathbb{R}$. -/
theorem hasBoundedCtrlStateOn_iff_isBounded_norm {n m p : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)} :
    HasBoundedCtrlStateOn S_pk f g ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)),
        ∀ ab ∈ S_pk, Bornology.IsBounded
          (Set.range fun t : ℕ ↦ ‖closedLoopCtrlState ab.1 ab.2 f g t x₀ z₀‖) := by
  rw [hasBoundedCtrlStateOn_iff_exists_norm_le]
  refine forall_congr' fun x₀ ↦ forall_congr' fun z₀ ↦ forall₂_congr fun ab _ ↦ ?_
  rw [isBounded_iff_forall_norm_le]
  simp only [Set.forall_mem_range, Real.norm_of_nonneg (norm_nonneg _)]

/-- An uncertainty set $\Sigma_{\mathrm{pk}}$ enables robust stabilization by linear dynamic
state-feedback if there exist $p > 0$ and matrices $(K, L, M, N)$ achieving closed-loop partial
global asymptotic stability with respect to $x$ and bounded controller state trajectories across
$\Sigma_{\mathrm{pk}}$. -/
def EnablesLinearDynamicRobustStabilization {n m : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ (K : Matrix (Fin p) (Fin p) ℝ) (L : Matrix (Fin p) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin p) ℝ) (N : Matrix (Fin m) (Fin n) ℝ),
    HasClosedLoopGASOn S_pk (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) ∧
      HasBoundedCtrlStateOn S_pk (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N)

theorem enablesLinearDynamicRobustStabilization_def {n m : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :
    EnablesLinearDynamicRobustStabilization S_pk =
      (∃ p : ℕ, 0 < p ∧ ∃ (K : Matrix (Fin p) (Fin p) ℝ) (L : Matrix (Fin p) (Fin n) ℝ)
        (M : Matrix (Fin m) (Fin p) ℝ) (N : Matrix (Fin m) (Fin n) ℝ),
        HasClosedLoopGASOn S_pk (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) ∧
          HasBoundedCtrlStateOn S_pk (linearDynamicCtrlUpdate K L)
            (linearDynamicCtrlInput M N)) := rfl

@[grind =]
theorem enablesLinearDynamicRobustStabilization_iff {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)} :
    EnablesLinearDynamicRobustStabilization S_pk ↔
      ∃ p : ℕ, 0 < p ∧ ∃ (K : Matrix (Fin p) (Fin p) ℝ) (L : Matrix (Fin p) (Fin n) ℝ)
        (M : Matrix (Fin m) (Fin p) ℝ) (N : Matrix (Fin m) (Fin n) ℝ),
        HasClosedLoopGASOn S_pk (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) ∧
          HasBoundedCtrlStateOn S_pk (linearDynamicCtrlUpdate K L)
            (linearDynamicCtrlInput M N) := Iff.rfl

/-- The empty uncertainty set enables robust stabilization by linear dynamic state-feedback. -/
@[simp]
theorem enablesLinearDynamicRobustStabilization_empty {n m : ℕ} :
    EnablesLinearDynamicRobustStabilization
      (∅ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :=
  ⟨1, Nat.zero_lt_one, 0, 0, 0, 0, hasClosedLoopGASOn_empty _ _, hasBoundedCtrlStateOn_empty _ _⟩

/-- Robust stabilization by linear dynamic state-feedback is anti-monotone under set inclusion. -/
theorem EnablesLinearDynamicRobustStabilization.of_subset {n m : ℕ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hsub : S₁ ⊆ S₂) (h : EnablesLinearDynamicRobustStabilization S₂) :
    EnablesLinearDynamicRobustStabilization S₁ :=
  let ⟨p, hp, K, L, M, N, hgas, hctrl⟩ := h
  ⟨p, hp, K, L, M, N, hgas.of_subset hsub, hctrl.of_subset hsub⟩

/-- Robust stabilization by linear dynamic state-feedback implies robust dynamic stabilization. -/
theorem EnablesLinearDynamicRobustStabilization.enablesRobustStabilization {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (h : EnablesLinearDynamicRobustStabilization S_pk) : EnablesRobustStabilization S_pk :=
  let ⟨p, hp, K, L, M, N, hgas, hctrl⟩ := h
  ⟨p, hp, linearDynamicCtrlUpdate K L, linearDynamicCtrlInput M N, hgas, hctrl⟩

section LinearDynamicUniformDecouple

variable {n m p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {K : Matrix (Fin p) (Fin p) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {M : Matrix (Fin m) (Fin p) ℝ} {N : Matrix (Fin m) (Fin n) ℝ}

/-- If the closed-loop interconnection of $(A, B)$ with $(K, L, M, N)$ is partially Lyapunov
stable with respect to $x$ (uniformly in $z_0$), then $B M = 0$. -/
theorem mul_eq_zero_of_isPartiallyLyapunovStable_linearDynamic
    (h : IsPartiallyLyapunovStable
      (closedLoopMap A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N))) :
    B * M = 0 := by
  ext i j; let ej : EuclideanSpace ℝ (Fin p) := PiLp.single 2 j 1
  have h0 := h.partialTraj₁_zero_left 1 ej
  rw [← closedLoopState_def, closedLoopState_succ, closedLoopState_zero,
    closedLoopCtrlState_zero, linearDynamicCtrlInput_apply] at h0
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) h0
  simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, zero_add, Matrix.mulVec_mulVec] at hi
  simpa [ej, Matrix.mulVec, dotProduct, PiLp.single_apply, Matrix.mul_apply] using hi

private lemma isGloballyAsymptoticallyStable_static_of_gas_linearDynamic
    (hcl : IsPartiallyGloballyAsymptoticallyStable
      (closedLoopMap A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N))) :
    IsGloballyAsymptoticallyStable
      (staticClosedLoopMap A B (fun x ↦ WithLp.toLp 2 (N *ᵥ x.ofLp))) := by
  have hBM := mul_eq_zero_of_isPartiallyLyapunovStable_linearDynamic hcl.isPartiallyLyapunovStable
  have hmap : closedLoopMap A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) =
      fun xz ↦ (staticClosedLoopMap A B (fun x ↦ WithLp.toLp 2 (N *ᵥ x.ofLp)) xz.1,
        linearDynamicCtrlUpdate K L xz) := by
    ext xz : 1; rw [closedLoopMap_linearDynamic_apply, hBM, Matrix.zero_mulVec, add_zero]
    congr 1; ext i; dsimp only [staticClosedLoopMap_apply, WithLp.ofLp_toLp]
    exact congrFun (by rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]) i
  rwa [hmap, isPartiallyGloballyAsymptoticallyStable_prodMap_fst_iff] at hcl

end LinearDynamicUniformDecouple

/-- Under uniform-in-$z_0$ partial global asymptotic stability, robust stabilization by linear
dynamic state-feedback implies robust stabilization by static state-feedback. -/
theorem EnablesLinearDynamicRobustStabilization.enablesStaticRobustStabilization {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (h : EnablesLinearDynamicRobustStabilization S_pk) : EnablesStaticRobustStabilization S_pk :=
  let ⟨_, _, _, _, _, N, hgas, _⟩ := h
  ⟨fun x ↦ WithLp.toLp 2 (N *ᵥ x.ofLp), fun ab hab ↦
    isGloballyAsymptoticallyStable_static_of_gas_linearDynamic
      (hasClosedLoopGASOn_iff.mp hgas ab hab)⟩

/-- Under uniform-in-$z_0$ partial global asymptotic stability, robust stabilization by linear
dynamic state-feedback forces a single static gain $N \in \mathbb{R}^{m \times n}$ to make
$A + B N$ Schur stable for every $(A, B) \in \Sigma_{\mathrm{pk}}$. -/
theorem EnablesLinearDynamicRobustStabilization.exists_isSchurStable_add_mul {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (h : EnablesLinearDynamicRobustStabilization S_pk) :
    ∃ N : Matrix (Fin m) (Fin n) ℝ, ∀ ab ∈ S_pk, (ab.1 + ab.2 * N).IsSchurStable := by
  obtain ⟨_, _, _, _, _, N, hgas, _⟩ := h; refine ⟨N, fun ab hab ↦ ?_⟩
  have hst := isGloballyAsymptoticallyStable_static_of_gas_linearDynamic
    (hasClosedLoopGASOn_iff.mp hgas ab hab)
  let hlin := staticClosedLoopMap ab.1 ab.2 (fun x ↦ WithLp.toLp 2 (N *ᵥ x.ofLp))
  have hiter : ∀ (t : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)),
      hlin^[t] x₀ = WithLp.toLp 2 (((ab.1 + ab.2 * N) ^ t) *ᵥ x₀.ofLp) := fun t x₀ ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]; dsimp only [hlin, staticClosedLoopMap_apply,
        WithLp.ofLp_toLp]
      rw [Matrix.mulVec_mulVec _ ab.2 N, ← Matrix.add_mulVec, Matrix.mulVec_mulVec, ← pow_succ']
  rw [Matrix.isSchurStable_iff]; refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  let ej : EuclideanSpace ℝ (Fin n) := PiLp.single 2 j 1
  have hi : Filter.Tendsto (fun t : ℕ ↦ (hlin^[t] ej).ofLp i) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using ((PiLp.continuous_apply 2 _ i).tendsto 0).comp
      (hst.tendsto_zero ej)
  exact hi.congr fun t ↦ by rw [hiter t ej]; simp [ej]

/-- Three-element compact witness set
$\{(0, 0),\; (2 E_{11}, E_{11}),\; (2 E_{11}, -E_{11})\} \subseteq \Sigma_{\mathrm{stab}}$ in
dimensions $n, m > 0$ that cannot be simultaneously stabilized by any linear dynamic controller. -/
def linearDynamicWitnessSet {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {(0, 0), ((2 : ℝ) • Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1, Matrix.single ⟨0, hn⟩ ⟨0, hm⟩ 1),
    ((2 : ℝ) • Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1, -Matrix.single ⟨0, hn⟩ ⟨0, hm⟩ 1)}

theorem linearDynamicWitnessSet_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    linearDynamicWitnessSet hn hm = {(0, 0),
      ((2 : ℝ) • Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1, Matrix.single ⟨0, hn⟩ ⟨0, hm⟩ 1),
      ((2 : ℝ) • Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1, -Matrix.single ⟨0, hn⟩ ⟨0, hm⟩ 1)} := rfl

/-- The three-point witness set `linearDynamicWitnessSet hn hm` is compact. -/
theorem isCompact_linearDynamicWitnessSet {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    IsCompact (linearDynamicWitnessSet hn hm) :=
  (((Set.finite_singleton _).insert _).insert _).isCompact

/-- Every matrix pair in `linearDynamicWitnessSet hn hm` is Schur-stabilizable. -/
theorem linearDynamicWitnessSet_subset_stabilizableSet {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    linearDynamicWitnessSet hn hm ⊆ stabilizableSet n m := by
  let i₀ : Fin n := ⟨0, hn⟩; let j₀ : Fin m := ⟨0, hm⟩
  let E_nn : Matrix (Fin n) (Fin n) ℝ := Matrix.single i₀ i₀ 1
  let E_nm : Matrix (Fin n) (Fin m) ℝ := Matrix.single i₀ j₀ 1
  intro ab hab; rw [mem_stabilizableSet_iff_isStabilizable, Matrix.isStabilizable_iff]
  rcases hab with rfl | rfl | rfl
  · exact ⟨0, by simpa using (Matrix.isSchurStable_zero (n := Fin n))⟩
  · refine ⟨(2 : ℝ) • Matrix.single j₀ i₀ (1 : ℝ), ?_⟩
    have hzero : (2 : ℝ) • E_nn - E_nm * ((2 : ℝ) • Matrix.single j₀ i₀ (1 : ℝ)) = 0 := by
      dsimp [E_nn, E_nm]; rw [Matrix.mul_smul, single_mul_single_same, sub_self]
    rw [hzero]; exact Matrix.isSchurStable_zero
  · refine ⟨(-2 : ℝ) • Matrix.single j₀ i₀ (1 : ℝ), ?_⟩
    have hzero : (2 : ℝ) • E_nn - (-E_nm) * ((-2 : ℝ) • Matrix.single j₀ i₀ (1 : ℝ)) = 0 := by
      dsimp [E_nn, E_nm]
      rw [Matrix.neg_mul, Matrix.mul_smul, single_mul_single_same, neg_smul, neg_neg, sub_self]
    rw [hzero]; exact Matrix.isSchurStable_zero

private lemma det_three_halves_sub_pos_of_tendsto_and_bounded {n m p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin p) (Fin p) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin p) ℝ} {N : Matrix (Fin m) (Fin n) ℝ}
    (htend : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)),
      Filter.Tendsto (fun t : ℕ ↦ closedLoopState A B
        (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) t x₀ z₀) Filter.atTop (nhds 0))
    (hctrl : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)),
      ∃ C_z : ℝ, ∀ t : ℕ, ‖closedLoopCtrlState A B
        (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) t x₀ z₀‖ ≤ C_z) :
    0 < ((3 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ) -
      linearDynamicBlockMatrix A B K L M N).det := by
  let F := linearDynamicBlockMatrix A B K L M N
  let cl := closedLoopMap A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N)
  have htraj_bdd : ∀ w : Fin n ⊕ Fin p → ℝ, ∃ C : ℝ, ∀ (t : ℕ) (idx : Fin n ⊕ Fin p),
      |((F ^ t) *ᵥ w) idx| ≤ C := fun w ↦ by
    let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (w ∘ Sum.inl)
    let z₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (w ∘ Sum.inr)
    let xt := fun t ↦
      closedLoopState A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) t x₀ z₀
    let zt := fun t ↦
      closedLoopCtrlState A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) t x₀ z₀
    have hw : Sum.elim x₀.ofLp z₀.ofLp = w := by ext idx; cases idx <;> rfl
    have hnorm_tend : Filter.Tendsto (fun t : ℕ ↦ ‖xt t‖) Filter.atTop (nhds 0) := by
      simpa [xt] using (htend x₀ z₀).norm
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hnorm_tend.eventually (gt_mem_nhds zero_lt_one))
    let C_x : ℝ := 1 + ∑ s ∈ Finset.range T, ‖xt s‖
    have hCx : ∀ t : ℕ, ‖xt t‖ ≤ C_x := fun t ↦ by
      by_cases ht : t < T
      · linarith [Finset.single_le_sum (f := fun s ↦ ‖xt s‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr ht)]
      · linarith [hT t (le_of_not_gt ht), Finset.sum_nonneg fun s (_ : s ∈ Finset.range T) ↦
          norm_nonneg (xt s)]
    obtain ⟨C_z, hCz⟩ := hctrl x₀ z₀
    refine ⟨max C_x C_z, fun t idx ↦ ?_⟩
    rw [← hw, ← sumElim_closedLoopMap_iterate_linearDynamic]
    cases idx with
    | inl i =>
      have hi : |(cl^[t] (x₀, z₀)).1.ofLp i| ≤ ‖xt t‖ := by
        simpa [cl, xt, closedLoopState_def, partialTraj₁_def, Real.norm_eq_abs] using
          PiLp.norm_apply_le (xt t) i
      exact hi.trans ((hCx t).trans (le_max_left _ _))
    | inr j =>
      have hj : |(cl^[t] (x₀, z₀)).2.ofLp j| ≤ ‖zt t‖ := by
        simpa [cl, zt, closedLoopCtrlState_def, partialTraj₂_def, Real.norm_eq_abs] using
          PiLp.norm_apply_le (zt t) j
      exact hj.trans ((hCz t).trans (le_max_right _ _))
  have hdet_ne : ∀ {μ : ℝ}, 1 < μ →
      (μ • (1 : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ) - F).det ≠ 0 := fun {μ} hμ hdet0 ↦ by
    obtain ⟨w, hw_ne, hmw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hFw : F *ᵥ w = μ • w := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmw
      exact hmw.symm
    have hpow : ∀ t : ℕ, (F ^ t) *ᵥ w = (μ ^ t) • w := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hFw, smul_smul, ← pow_succ]
    obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hw_ne; obtain ⟨C, hC⟩ := htraj_bdd w
    have hμ_nn : 0 ≤ μ := by linarith
    have hub : ∀ t : ℕ, μ ^ t * |w idx| ≤ C := fun t ↦ by
      have ht := hC t idx
      rwa [hpow t, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg hμ_nn t)] at ht
    obtain ⟨t, ht⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hμ).atTop_mul_const
      (abs_pos.mpr hidx)).eventually_gt_atTop C).exists
    linarith [hub t]
  let φ : ℝ → ℝ := fun s ↦ (1 - s • F).det
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hφ_ne : ∀ s ∈ Set.Icc (0 : ℝ) (2 / 3), φ s ≠ 0 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [φ]
    · have hscale : (1 : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ) - s • F =
          s • (s⁻¹ • (1 : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ) - F) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      dsimp [φ]; rw [hscale, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hs_pos.ne')
        (hdet_ne ((one_lt_inv₀ hs_pos).mpr (by linarith [hs.2])))
  have hφ_pos : 0 < φ (2 / 3) := by
    by_contra! hle
    have hlt : φ (2 / 3) < 0 := lt_of_le_of_ne hle (hφ_ne (2 / 3) ⟨by norm_num, le_rfl⟩)
    have h0_eq : φ 0 = 1 := by simp [φ]
    obtain ⟨s, hs_mem, hs0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2 / 3)
      hφ_cont.continuousOn ⟨hlt.le, by linarith⟩
    exact hφ_ne s hs_mem hs0
  have hrel : (3 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ) - F =
      (3 / 2 : ℝ) • ((1 : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ) - (2 / 3 : ℝ) • F) := by
    rw [smul_sub, smul_smul]; norm_num
  rw [hrel, Matrix.det_smul]; exact mul_pos (pow_pos (by norm_num) _) hφ_pos

/-- Even without requiring uniform-in-$z_0$ partial Lyapunov stability, no linear dynamic
controller $(K, L, M, N)$ of any order $p > 0$ can achieve both pointwise plant convergence
$x(t, x_0, z_0) \to 0$ and bounded controller trajectories on `linearDynamicWitnessSet hn hm`. -/
theorem not_exists_tendsto_and_bounded_linearDynamicWitnessSet {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) :
    ¬ ∃ p : ℕ, 0 < p ∧ ∃ (K : Matrix (Fin p) (Fin p) ℝ) (L : Matrix (Fin p) (Fin n) ℝ)
      (M : Matrix (Fin m) (Fin p) ℝ) (N : Matrix (Fin m) (Fin n) ℝ),
      (∀ ab ∈ linearDynamicWitnessSet hn hm,
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)),
          Filter.Tendsto (fun t : ℕ ↦ closedLoopState ab.1 ab.2
            (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) t x₀ z₀)
            Filter.atTop (nhds 0)) ∧
        HasBoundedCtrlStateOn (linearDynamicWitnessSet hn hm)
          (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) := by
  rintro ⟨p, _, K, L, M, N, htend, hctrl⟩
  let i₀ : Fin n := ⟨0, hn⟩; let j₀ : Fin m := ⟨0, hm⟩; let r₀ : Fin n ⊕ Fin p := Sum.inl i₀
  let E_nn : Matrix (Fin n) (Fin n) ℝ := Matrix.single i₀ i₀ 1
  let E_nm : Matrix (Fin n) (Fin m) ℝ := Matrix.single i₀ j₀ 1
  let G : ℝ → ℝ → Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ := fun a b ↦
    (3 / 2 : ℝ) • 1 - linearDynamicBlockMatrix (a • E_nn) (b • E_nm) K L M N
  have hctrl' := hasBoundedCtrlStateOn_iff_exists_norm_le.mp hctrl
  have hdet0 : 0 < (G 0 0).det := by
    simpa [G] using det_three_halves_sub_pos_of_tendsto_and_bounded
      (htend (0, 0) (Or.inl rfl)) (fun x₀ z₀ ↦ hctrl' x₀ z₀ (0, 0) (Or.inl rfl))
  have hdet_pos : 0 < (G 2 1).det := by
    simpa [G] using det_three_halves_sub_pos_of_tendsto_and_bounded
      (htend ((2 : ℝ) • E_nn, E_nm) (Or.inr (Or.inl rfl)))
      (fun x₀ z₀ ↦ hctrl' x₀ z₀ ((2 : ℝ) • E_nn, E_nm) (Or.inr (Or.inl rfl)))
  have hdet_neg : 0 < (G 2 (-1)).det := by
    simpa [G, neg_one_smul] using det_three_halves_sub_pos_of_tendsto_and_bounded
      (htend ((2 : ℝ) • E_nn, -E_nm) (Or.inr (Or.inr rfl)))
      (fun x₀ z₀ ↦ hctrl' x₀ z₀ ((2 : ℝ) • E_nn, -E_nm) (Or.inr (Or.inr rfl)))
  have hupd : ∀ a b : ℝ, G a b = (G 0 0).updateRow r₀ (G a b r₀) := fun a b ↦ by
    ext r c; by_cases hr : r = r₀
    · subst hr; simp
    · rw [Matrix.updateRow_ne hr]; cases r with
      | inl i =>
        have hii : i₀ ≠ i := fun h ↦ hr (congrArg Sum.inl h.symm)
        cases c <;> simp [G, linearDynamicBlockMatrix_def, E_nn, E_nm, Matrix.mul_apply, hii]
      | inr i => cases c <;> simp [G, linearDynamicBlockMatrix_def]
  have hrow_inl : ∀ (a b : ℝ) (j : Fin n),
      G a b r₀ (Sum.inl j) = (if j = i₀ then 3 / 2 - a else 0) - b * N j₀ j := fun a b j ↦ by
    have hmulN : (E_nm * N) i₀ j = N j₀ j := by simp [E_nm, Matrix.mul_apply, Matrix.single_apply]
    by_cases hj : j = i₀
    · subst hj; simp [G, r₀, linearDynamicBlockMatrix_def, hmulN, E_nn]; ring
    · have hij : i₀ ≠ j := Ne.symm hj
      have h1 : (1 : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ) (Sum.inl i₀) (Sum.inl j) = 0 :=
        Matrix.one_apply_ne (fun h ↦ hij (Sum.inl.inj h))
      simp [G, r₀, linearDynamicBlockMatrix_def, hmulN, E_nn, hj, hij, h1]
  have hrow_inr : ∀ (a b : ℝ) (j : Fin p), G a b r₀ (Sum.inr j) = -b * M j₀ j := fun a b j ↦ by
    have hmulM : (E_nm * M) i₀ j = M j₀ j := by simp [E_nm, Matrix.mul_apply, Matrix.single_apply]
    have h1 : (1 : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ) (Sum.inl i₀) (Sum.inr j) = 0 :=
      Matrix.one_apply_ne (by simp)
    simp [G, r₀, linearDynamicBlockMatrix_def, hmulM, h1]
  have hrow_comb : G 2 1 r₀ + G 2 (-1) r₀ = (-2 / 3 : ℝ) • G 0 0 r₀ := by
    ext c; cases c with
    | inl j => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrow_inl]; split_ifs <;> ring
    | inr j => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrow_inr]; ring
  have hdet_sum : (G 2 1).det + (G 2 (-1)).det = (-2 / 3 : ℝ) * (G 0 0).det := by
    rw [hupd 2 1, hupd 2 (-1), ← Matrix.det_updateRow_add, hrow_comb, Matrix.det_updateRow_smul,
      Matrix.updateRow_eq_self]
  linarith

/-- The three-point compact set `linearDynamicWitnessSet hn hm` does not enable robust
stabilization by linear dynamic state-feedback. -/
theorem not_enablesLinearDynamicRobustStabilization_linearDynamicWitnessSet {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) :
    ¬ EnablesLinearDynamicRobustStabilization (linearDynamicWitnessSet hn hm) :=
  fun ⟨p, hp, K, L, M, N, hgas, hctrl⟩ ↦
    not_exists_tendsto_and_bounded_linearDynamicWitnessSet hn hm ⟨p, hp, K, L, M, N,
      fun ab hab x₀ z₀ ↦ (hasClosedLoopGASOn_iff.mp hgas ab hab).tendsto_zero x₀ z₀, hctrl⟩

/-- For arbitrary positive state and input dimensions $n, m > 0$, there exists a compact subset
$\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}$ of stabilizable systems that does not
enable robust stabilization by linear dynamic state-feedback. -/
theorem exists_isCompact_subset_not_enablesLinearDynamicRobustStabilization {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) :
    ∃ S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ),
      IsCompact S_pk ∧ S_pk ⊆ stabilizableSet n m ∧
        ¬ EnablesLinearDynamicRobustStabilization S_pk :=
  ⟨linearDynamicWitnessSet hn hm, isCompact_linearDynamicWitnessSet hn hm,
    linearDynamicWitnessSet_subset_stabilizableSet hn hm,
    not_enablesLinearDynamicRobustStabilization_linearDynamicWitnessSet hn hm⟩

/-- For arbitrary positive state and input dimensions $n, m > 0$, there exists a single compact
subset $\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}$ of stabilizable systems that enables
robust stabilization neither by static state-feedback nor by linear dynamic state-feedback. -/
theorem exists_isCompact_subset_not_static_and_not_linearDynamic {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) :
    ∃ S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ),
      IsCompact S_pk ∧ S_pk ⊆ stabilizableSet n m ∧ ¬ EnablesStaticRobustStabilization S_pk ∧
        ¬ EnablesLinearDynamicRobustStabilization S_pk := by
  obtain ⟨S₁, hK₁, hsub₁, hnot₁⟩ := exists_isCompact_subset_not_enablesStaticRobustStabilization
    hn hm
  obtain ⟨S₂, hK₂, hsub₂, hnot₂⟩ :=
    exists_isCompact_subset_not_enablesLinearDynamicRobustStabilization hn hm
  exact ⟨S₁ ∪ S₂, hK₁.union hK₂, Set.union_subset hsub₁ hsub₂,
    fun h ↦ hnot₁ (h.of_subset Set.subset_union_left),
    fun h ↦ hnot₂ (h.of_subset Set.subset_union_right)⟩

end LinearDynamicFeedback

/-! ### 3. Two-Point Trace-Bound Counterexample and Uniform-vs-Schur Analysis -/

section TwoPointTraceAnalysis

private lemma isSchurStable_of_sub_smul_one_pow_three_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {F : Matrix ι ι ℝ} {c : ℝ} (hc : |c| < 1) (hpow : (F - c • 1) ^ 3 = 0) :
    F.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ; obtain ⟨v, hv_ne, hFv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let Uℂ : Matrix ι ι ℂ := (F - c • 1).map Complex.ofRealHom
  have hUv : Uℂ *ᵥ v = (μ - c) • v := by
    have hmap : Uℂ = F.map Complex.ofRealHom - (c : ℂ) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [Uℂ, hij]
    rw [hmap, Matrix.sub_mulVec, hFv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  have hU3 : Uℂ ^ 3 = 0 := by
    have hm : Uℂ ^ 3 = ((F - c • 1) ^ 3).map Complex.ofRealHom := by
      simpa [Uℂ] using (map_pow Complex.ofRealHom.mapMatrix (F - c • 1) 3).symm
    rw [hm, hpow]; ext i j; simp
  have hv3 : (Uℂ ^ 3) *ᵥ v = ((μ - c) ^ 3) • v := by
    calc (Uℂ ^ 3) *ᵥ v = Uℂ *ᵥ (Uℂ *ᵥ (Uℂ *ᵥ v)) := by
          rw [pow_three, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = Uℂ *ᵥ (Uℂ *ᵥ ((μ - c) • v)) := by rw [hUv]
      _ = Uℂ *ᵥ ((μ - c) • ((μ - c) • v)) := by rw [Matrix.mulVec_smul, hUv]
      _ = (μ - c) • ((μ - c) • ((μ - c) • v)) := by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hUv]
      _ = ((μ - c) ^ 3) • v := by simp [pow_three, smul_smul]
  rw [hU3, Matrix.zero_mulVec] at hv3
  rcases smul_eq_zero.mp hv3.symm with hμc | hv0
  · rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hμc), Complex.norm_real, Real.norm_eq_abs]; exact hc
  · exact False.elim (hv_ne hv0)

private lemma tendsto_and_bounded_of_isSchurStable_linearDynamicBlockMatrix {n m p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin p) (Fin p) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin p) ℝ} {N : Matrix (Fin m) (Fin n) ℝ}
    (hF : (linearDynamicBlockMatrix A B K L M N).IsSchurStable)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)) :
    Filter.Tendsto (fun t : ℕ ↦ closedLoopState A B
      (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) t x₀ z₀) Filter.atTop (nhds 0) ∧
      ∃ C_z : ℝ, ∀ t : ℕ, ‖closedLoopCtrlState A B
        (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) t x₀ z₀‖ ≤ C_z := by
  let F := linearDynamicBlockMatrix A B K L M N
  obtain ⟨C, hC, γ, hγ, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hF
  let w₀ : Fin n ⊕ Fin p → ℝ := Sum.elim x₀.ofLp z₀.ofLp
  let xt := closedLoopState A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N)
  let zt := closedLoopCtrlState A B (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N)
  have hsplit_le : ∀ t : ℕ, ‖xt t x₀ z₀‖ ≤ ‖WithLp.toLp 2 ((F ^ t) *ᵥ w₀)‖ ∧
      ‖zt t x₀ z₀‖ ≤ ‖WithLp.toLp 2 ((F ^ t) *ᵥ w₀)‖ := fun t ↦ by
    have hsum_sq : ‖xt t x₀ z₀‖ ^ 2 + ‖zt t x₀ z₀‖ ^ 2 = ‖WithLp.toLp 2 ((F ^ t) *ᵥ w₀)‖ ^ 2 := by
      have hvec : (F ^ t) *ᵥ w₀ = Sum.elim (xt t x₀ z₀).ofLp (zt t x₀ z₀).ofLp :=
        (sumElim_closedLoopMap_iterate_linearDynamic A B K L M N t x₀ z₀).symm
      rw [hvec, EuclideanSpace.norm_sq_eq (xt t x₀ z₀), EuclideanSpace.norm_sq_eq (zt t x₀ z₀),
        EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (Sum.elim (xt t x₀ z₀).ofLp (zt t x₀ z₀).ofLp)),
        Fintype.sum_sum_type]; rfl
    exact ⟨le_of_sq_le_sq (by nlinarith [sq_nonneg ‖zt t x₀ z₀‖]) (norm_nonneg _),
      le_of_sq_le_sq (by nlinarith [sq_nonneg ‖xt t x₀ z₀‖]) (norm_nonneg _)⟩
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ (hsplit_le t).1.trans (hbound t w₀)) ?_), C * ‖WithLp.toLp 2 w₀‖, fun t ↦ ?_⟩
  · simpa using ((tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2)).mul
        (tendsto_const_nhds (x := ‖WithLp.toLp 2 w₀‖)))
  · refine ((hsplit_le t).2.trans (hbound t w₀)).trans ?_
    have h1 : C * γ ^ t ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hγ.1.le hγ.2.le) hC.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- For $n = m = 1$, $\hat{A} = [3]$, and $\hat{B} = [1]$, $(\hat{A}, \hat{B})$ is stabilizable and
satisfies $\mathrm{tr}(\hat{A}) = 3 > 2n$, yet there exists a two-state linear dynamic controller
($p = 2$) making both augmented closed-loop matrices $F(0, \hat{B})$ and $F(\hat{A}, \hat{B})$
Schur stable (achieving pointwise plant convergence $x(t, x_0, z_0) \to 0$ and bounded controller
trajectories on $\{(0, \hat{B}), (\hat{A}, \hat{B})\}$), with $|\mathrm{tr}(F(0, \hat{B}))| =
|\mathrm{tr}(F(\hat{A}, \hat{B}))| = 3 / 2 > 1 = n$. -/
theorem exists_isSchurStable_linearDynamic_twoPoint_trace_gt_two :
    ∃ (A_hat B_hat : Matrix (Fin 1) (Fin 1) ℝ),
      A_hat = (Matrix.of fun _ _ ↦ 3) ∧ B_hat = (Matrix.of fun _ _ ↦ 1) ∧
      (A_hat, B_hat) ∈ stabilizableSet 1 1 ∧ 2 * (1 : ℝ) < A_hat.trace ∧
      ∃ p : ℕ, 0 < p ∧ ∃ (K : Matrix (Fin p) (Fin p) ℝ) (L : Matrix (Fin p) (Fin 1) ℝ)
        (M : Matrix (Fin 1) (Fin p) ℝ) (N : Matrix (Fin 1) (Fin 1) ℝ),
        (linearDynamicBlockMatrix 0 B_hat K L M N).IsSchurStable ∧
          (linearDynamicBlockMatrix A_hat B_hat K L M N).IsSchurStable ∧
          (∀ ab ∈ ({(0, B_hat), (A_hat, B_hat)} : Set _),
            ∀ (x₀ : EuclideanSpace ℝ (Fin 1)) (z₀ : EuclideanSpace ℝ (Fin p)),
              Filter.Tendsto (fun t : ℕ ↦ closedLoopState ab.1 ab.2
                (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) t x₀ z₀)
                Filter.atTop (nhds 0)) ∧
          HasBoundedCtrlStateOn {(0, B_hat), (A_hat, B_hat)}
            (linearDynamicCtrlUpdate K L) (linearDynamicCtrlInput M N) ∧
          (1 : ℝ) < |(linearDynamicBlockMatrix 0 B_hat K L M N).trace| ∧
          (1 : ℝ) < |(linearDynamicBlockMatrix A_hat B_hat K L M N).trace| := by
  let A_hat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 3
  let B_hat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨A_hat, B_hat, rfl, rfl, ?_, by norm_num [A_hat, Matrix.trace], ?_⟩
  · rw [mem_stabilizableSet_iff_isStabilizable, Matrix.isStabilizable_iff]
    refine ⟨Matrix.of fun _ _ ↦ (3 : ℝ), ?_⟩
    have hzero : A_hat - B_hat * (Matrix.of fun _ _ ↦ (3 : ℝ)) = 0 := by
      ext i j; fin_cases i; fin_cases j; norm_num [A_hat, B_hat, Matrix.mul_apply]
    rw [hzero]; exact Matrix.isSchurStable_zero
  · let N : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-3 / 2 : ℝ)
    let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (-2 / 3 : ℝ) else 0
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let K : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (-1 / 12 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0
    have hF0_nil : (linearDynamicBlockMatrix 0 B_hat K L M N - (-1 / 2 : ℝ) • 1) ^ 3 = 0 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        norm_num [pow_three, linearDynamicBlockMatrix_def, B_hat, K, L, M, N, Matrix.mul_apply,
          Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.one_apply]
    have hF3_nil : (linearDynamicBlockMatrix A_hat B_hat K L M N - (1 / 2 : ℝ) • 1) ^ 3 = 0 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        norm_num [pow_three, linearDynamicBlockMatrix_def, A_hat, B_hat, K, L, M, N,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two,
          Matrix.one_apply]
    have hF0 := isSchurStable_of_sub_smul_one_pow_three_eq_zero (by norm_num) hF0_nil
    have hF3 := isSchurStable_of_sub_smul_one_pow_three_eq_zero (by norm_num) hF3_nil
    refine ⟨2, by decide, K, L, M, N, hF0, hF3, ?_, ?_, ?_, ?_⟩
    · rintro ab (rfl | rfl) x₀ z₀
      · exact (tendsto_and_bounded_of_isSchurStable_linearDynamicBlockMatrix hF0 x₀ z₀).1
      · exact (tendsto_and_bounded_of_isSchurStable_linearDynamicBlockMatrix hF3 x₀ z₀).1
    · rw [hasBoundedCtrlStateOn_iff_exists_norm_le]; rintro x₀ z₀ ab (rfl | rfl)
      · exact (tendsto_and_bounded_of_isSchurStable_linearDynamicBlockMatrix hF0 x₀ z₀).2
      · exact (tendsto_and_bounded_of_isSchurStable_linearDynamicBlockMatrix hF3 x₀ z₀).2
    · norm_num [linearDynamicBlockMatrix_def, B_hat, K, L, M, N, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
    · norm_num [linearDynamicBlockMatrix_def, A_hat, B_hat, K, L, M, N, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_two]

/-- Under uniform-in-$z_0$ partial global asymptotic stability (`HasClosedLoopGASOn`), the pair set
$\{([0], [1]), ([3], [1])\}$ does not satisfy `EnablesLinearDynamicRobustStabilization` because
uniform partial Lyapunov stability forces $B M = 0$. -/
theorem not_enablesLinearDynamicRobustStabilization_twoPoint_trace_gt_two :
    ¬ EnablesLinearDynamicRobustStabilization
      {((0 : Matrix (Fin 1) (Fin 1) ℝ), Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)),
        (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℝ), Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))} := by
  let A_hat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 3
  let B_hat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  intro h; obtain ⟨N, hN⟩ := h.exists_isSchurStable_add_mul
  have hpow : ∀ (X : Matrix (Fin 1) (Fin 1) ℝ) (t : ℕ), (X ^ t) 0 0 = (X 0 0) ^ t := fun X t ↦ by
    induction t with | zero => simp | succ t ih => simp [pow_succ, Matrix.mul_apply, ih]
  have habs : ∀ {X : Matrix (Fin 1) (Fin 1) ℝ}, X.IsSchurStable → |X 0 0| < 1 := fun {X} hX ↦ by
    have htend := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (Matrix.isSchurStable_iff.mp hX) 0) 0
    simpa [Real.norm_eq_abs] using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
      (htend.congr (hpow X))
  have h0_lt := abs_lt.mp (habs (hN (0, B_hat) (Or.inl rfl)))
  have h3_lt := abs_lt.mp (habs (hN (A_hat, B_hat) (Or.inr rfl)))
  simp only [B_hat, A_hat, Matrix.add_apply, Matrix.zero_apply, zero_add, Matrix.mul_apply,
    Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, one_mul] at h0_lt h3_lt
  linarith

end TwoPointTraceAnalysis

end Papers.arxiv_2608_19010
