module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Papers.arxiv_2605_16687.Defs.SparseSets

/-!
# Nonlinear Program Bridge, Constraint Qualifications, and Penalty Objective

Canonical definitions on `Optimization.NonlinearProgram`,
`VariationalAnalysis.innerLimitingNormalCone`, and `Optimization.erealSubdifferential` for
`arXiv:2605.16687`: active inequality indices, linearized/polar cones, classical constraint
qualifications (MFCQ, pseudonormality, Abadie CQ), cardinality-constrained constraint
qualifications (`HasCCMFCQ`, `HasMaxCCMFCQ`, `IsCCPseudonormal`), exact $\ell_1$ penalty
objective $F_\tau$, subgradient multiplier selections, and shared calculus helpers.

## Main declarations

- `activeIneqSet`, `toNonlinearProgram`, `linearizedCone`, `polarLinearizedCone`.
- `HasClassicalMFCQ`, `IsClassicalPseudonormal`, `IsLiteralOmegaPseudonormal`, `HasAbadieCQ`:
  classical constraint qualifications (Definitions 2.1–2.3).
- `HasCCMFCQ`, `HasMaxCCMFCQ`, `HasCCMFCQ.hasMaxCCMFCQ`, `IsCCPseudonormal`: cardinality
  constraint qualifications (Definitions 3.1–3.2).
- `constraintViolation`, `exactPenaltyObj`, `mem_erealSubdifferential_coe_iff`, `IsPenaltySubgrad`.
- `continuousAt_constraintViolation`, `differentiableAt_norm_sq_sub`, `gradient_norm_sq_sub`:
  shared penalty continuity and quadratic-regularization derivatives.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Section 1
(Eqs. (1.1)–(1.2)), Section 2.1 & 2.3 (`main.tex:570-606`), Section 3.1–3.2
(`main.tex:639-706`, Eq. (3.6)), and Section 4.1 (Eq. (3.6)).

## Formalization notes

- Definition 2.2 (`main.tex:595-602`) restricts $\{x^k\} \subseteq \Omega$;
  `IsClassicalPseudonormal` uses $\{x^k\} \subseteq \mathbb{R}^n$ while
  `IsLiteralOmegaPseudonormal` records the literal $\Omega$-restricted predicate.
- Section 2.1 (`main.tex:533`) defines $\mathcal{J}(x^*)$ with $|J| \le s$, whereas
  Example 3.1 (`main.tex:669`) lists maximal super-supports $|J| = s$; `HasCCMFCQ` uses
  `superSupportFamily` ($|J| \le s$) and `HasMaxCCMFCQ` uses `maximalSuperSupportFamily`
  ($|J| = s$).
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2605_16687

/-! ### 1. Nonlinear Program Bridge and Linearized Cones -/

section ProgramAndCones

/-- Active inequality index set $\mathcal{I}(x^*) = \{i \in \mathrm{Fin}\,m \mid g_i(x^*) = 0\}$. -/
noncomputable def activeIneqSet {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  by classical exact Finset.univ.filter fun i ↦ g i x = 0

theorem activeIneqSet_def {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) [DecidablePred fun i : Fin m ↦ g i x = 0] :
    activeIneqSet g x = Finset.univ.filter fun i ↦ g i x = 0 := by
  unfold activeIneqSet; congr

@[simp, grind =] theorem mem_activeIneqSet_iff {n m : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ activeIneqSet g x ↔ g i x = 0 := by
  classical simp [activeIneqSet]

/-- Canonical bridge representing $\min f(x)$ s.t. $g_i(x) \le 0$, $h_j(x) = 0$ as an
`Optimization.NonlinearProgram` (with `ineqCon i x = -g i x ≥ 0`). -/
def toNonlinearProgram {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin p) (Fin m) where
  obj := f
  eqCon := h
  ineqCon i x := -g i x

theorem toNonlinearProgram_def {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) :
    toNonlinearProgram f g h = ⟨f, h, fun i x ↦ -g i x⟩ := by
  unfold toNonlinearProgram; rfl

@[grind =] theorem isFeasible_toNonlinearProgram_iff {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    (toNonlinearProgram f g h).IsFeasible x ↔ (∀ j, h j x = 0) ∧ (∀ i, g i x ≤ 0) := by
  simp [toNonlinearProgram_def, Optimization.NonlinearProgram.isFeasible_iff]

/-- Linearized cone $L_\Omega(x^*)$ of $\Omega = \{x \mid g(x) \le 0,\ h(x) = 0\}$ at $x^*$,
defined directly via `Optimization.NonlinearProgram.linearizedFeasibleCone`. -/
noncomputable def linearizedCone {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (toNonlinearProgram (fun _ ↦ 0) g h).linearizedFeasibleCone x

theorem linearizedCone_def {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearizedCone g h x = (toNonlinearProgram (fun _ ↦ 0) g h).linearizedFeasibleCone x := by
  unfold linearizedCone; rfl

@[simp, grind =] theorem mem_linearizedCone_iff {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} :
    d ∈ linearizedCone g h x ↔
      (∀ i ∈ activeIneqSet g x, ⟪∇ (g i) x, d⟫_ℝ ≤ 0) ∧
        (∀ j : Fin p, ⟪∇ (h j) x, d⟫_ℝ = 0) := by
  rw [linearizedCone_def, Optimization.NonlinearProgram.mem_linearizedFeasibleCone_iff]
  simp only [toNonlinearProgram_def, Optimization.NonlinearProgram.mem_activeSet_iff, neg_eq_zero,
    ← mem_activeIneqSet_iff]
  refine ⟨fun ⟨heq, hineq⟩ ↦ ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩,
    fun ⟨hineq, heq⟩ ↦ ⟨fun j ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have h1 := hineq i hi
    change 0 ≤ (fderiv ℝ (-g i) x) d at h1
    rw [fderiv_neg, neg_apply, Left.nonneg_neg_iff] at h1
    simpa using h1
  · simpa using heq j
  · simpa using heq j
  · have h1 : ⟪∇ (g i) x, d⟫_ℝ ≤ 0 := hineq i hi
    change 0 ≤ (fderiv ℝ (-g i) x) d
    rw [fderiv_neg, neg_apply, Left.nonneg_neg_iff]
    simpa using h1

/-- Polar cone $L_\Omega(x^*)^\circ$ expressed as nonnegative combinations of active inequality
gradients plus arbitrary combinations of equality gradients (`main.tex:575-579`). -/
noncomputable def polarLinearizedCone {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ),
    (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ activeIneqSet g x → lam i = 0) ∧
      v = ∑ i : Fin m, lam i • ∇ (g i) x + ∑ j : Fin p, mu j • ∇ (h j) x}

theorem polarLinearizedCone_def {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polarLinearizedCone g h x =
      {v | ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ activeIneqSet g x → lam i = 0) ∧
          v = ∑ i : Fin m, lam i • ∇ (g i) x + ∑ j : Fin p, mu j • ∇ (h j) x} := by
  unfold polarLinearizedCone; rfl

@[simp, grind =] theorem mem_polarLinearizedCone_iff {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ polarLinearizedCone g h x ↔
      ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ activeIneqSet g x → lam i = 0) ∧
          v = ∑ i : Fin m, lam i • ∇ (g i) x + ∑ j : Fin p, mu j • ∇ (h j) x := by
  unfold polarLinearizedCone; rfl

end ProgramAndCones

/-! ### 2. Classical and Cardinality-Constrained Constraint Qualifications -/

section ConstraintQualifications

/-- Mangasarian–Fromovitz constraint qualification (MFCQ, Definition 2.1) at $x^* \in \Omega$,
defined directly via `Optimization.NonlinearProgram.HasMFCQ`. -/
noncomputable def HasClassicalMFCQ {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (toNonlinearProgram (fun _ ↦ 0) g h).HasMFCQ x

theorem hasClassicalMFCQ_def {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasClassicalMFCQ g h x = (toNonlinearProgram (fun _ ↦ 0) g h).HasMFCQ x := by
  unfold HasClassicalMFCQ; rfl

@[simp, grind =] theorem hasClassicalMFCQ_iff {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    HasClassicalMFCQ g h x ↔
      LinearIndependent ℝ (fun j : Fin p ↦ ∇ (h j) x) ∧
        ∃ d : EuclideanSpace ℝ (Fin n),
          (∀ i ∈ activeIneqSet g x, ⟪∇ (g i) x, d⟫_ℝ < 0) ∧
            (∀ j : Fin p, ⟪∇ (h j) x, d⟫_ℝ = 0) := by
  rw [hasClassicalMFCQ_def, Optimization.NonlinearProgram.hasMFCQ_iff_gradient]
  simp only [toNonlinearProgram_def, Optimization.NonlinearProgram.mem_activeSet_iff, neg_eq_zero,
    ← mem_activeIneqSet_iff]
  refine and_congr_right fun _ ↦ exists_congr fun d ↦ ?_
  have hneg : ∀ i : Fin m, ∇ (fun y ↦ -g i y) x = -(∇ (g i) x) := fun i ↦ by
    change ∇ (-g i) x = -(∇ (g i) x)
    rw [gradient, fderiv_neg, map_neg]; rfl
  simp only [hneg, inner_neg_left, Left.neg_pos_iff, and_comm]

/-- Pseudonormality (Definition 2.2, corrected with $\{x^k\} \subseteq \mathbb{R}^n$ as in
Bertsekas–Ozdaglar 2002) at $x^* \in \Omega$. -/
noncomputable def IsClassicalPseudonormal {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ¬ ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ) (seq : ℕ → EuclideanSpace ℝ (Fin n)),
    -(∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar) = 0 ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ activeIneqSet g xStar → lam i = 0) ∧
      Filter.Tendsto seq Filter.atTop (𝓝 xStar) ∧
      ∀ k : ℕ, 0 < ∑ i : Fin m, lam i * g i (seq k) + ∑ j : Fin p, mu j * h j (seq k)

theorem isClassicalPseudonormal_def {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsClassicalPseudonormal g h xStar =
      (¬ ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ) (seq : ℕ → EuclideanSpace ℝ (Fin n)),
        -(∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar) = 0 ∧
          (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ activeIneqSet g xStar → lam i = 0) ∧
          Filter.Tendsto seq Filter.atTop (𝓝 xStar) ∧
          ∀ k : ℕ, 0 < ∑ i : Fin m, lam i * g i (seq k) + ∑ j : Fin p, mu j * h j (seq k)) := by
  unfold IsClassicalPseudonormal; rfl

/-- Literal wording of Definition 2.2 (`main.tex:595-602`) restricting $\{x^k\} \subseteq \Omega$,
retained to state the Erratum 1 vacuity counterexample. -/
noncomputable def IsLiteralOmegaPseudonormal {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ¬ ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ) (seq : ℕ → EuclideanSpace ℝ (Fin n)),
    (∀ k, (toNonlinearProgram (fun _ ↦ 0) g h).IsFeasible (seq k)) ∧
      -(∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar) = 0 ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ activeIneqSet g xStar → lam i = 0) ∧
      Filter.Tendsto seq Filter.atTop (𝓝 xStar) ∧
      ∀ k : ℕ, 0 < ∑ i : Fin m, lam i * g i (seq k) + ∑ j : Fin p, mu j * h j (seq k)

theorem isLiteralOmegaPseudonormal_def {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsLiteralOmegaPseudonormal g h xStar =
      (¬ ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ) (seq : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, (toNonlinearProgram (fun _ ↦ 0) g h).IsFeasible (seq k)) ∧
          -(∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar) = 0 ∧
          (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ activeIneqSet g xStar → lam i = 0) ∧
          Filter.Tendsto seq Filter.atTop (𝓝 xStar) ∧
          ∀ k : ℕ, 0 < ∑ i : Fin m, lam i * g i (seq k) + ∑ j : Fin p, mu j * h j (seq k)) := by
  unfold IsLiteralOmegaPseudonormal; rfl

/-- Abadie constraint qualification (Definition 2.3): $T_\Omega(x^*) = L_\Omega(x^*)$. -/
noncomputable def HasAbadieCQ {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  tangentConeAt ℝ≥0 (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet xStar =
    linearizedCone g h xStar

theorem hasAbadieCQ_def {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    HasAbadieCQ g h xStar =
      (tangentConeAt ℝ≥0 (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet xStar =
        linearizedCone g h xStar) := by
  unfold HasAbadieCQ; rfl

/-- Cardinality-constrained Mangasarian–Fromovitz constraint qualification (CC-MFCQ,
Definition 3.1) over all super-supports `J ∈ superSupportFamily s xStar` ($|J| \le s$). -/
noncomputable def HasCCMFCQ {n m p : ℕ} (s : ℕ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ J ∈ superSupportFamily s xStar,
    LinearIndependent ℝ (fun j : Fin p ↦ gradSupport J (h j) xStar) ∧
      ∃ d ∈ subspaceOfSupport J,
        (∀ i ∈ activeIneqSet g xStar, ⟪∇ (g i) xStar, d⟫_ℝ < 0) ∧
          (∀ j : Fin p, ⟪∇ (h j) xStar, d⟫_ℝ = 0)

theorem hasCCMFCQ_def {n m p : ℕ} (s : ℕ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    HasCCMFCQ s g h xStar =
      (∀ J ∈ superSupportFamily s xStar,
        LinearIndependent ℝ (fun j : Fin p ↦ gradSupport J (h j) xStar) ∧
          ∃ d ∈ subspaceOfSupport J,
            (∀ i ∈ activeIneqSet g xStar, ⟪∇ (g i) xStar, d⟫_ℝ < 0) ∧
              (∀ j : Fin p, ⟪∇ (h j) xStar, d⟫_ℝ = 0)) := by
  unfold HasCCMFCQ; rfl

@[simp, grind =] theorem hasCCMFCQ_iff {n m p : ℕ} {s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    HasCCMFCQ s g h xStar ↔
      ∀ J ∈ superSupportFamily s xStar,
        LinearIndependent ℝ (fun j : Fin p ↦ gradSupport J (h j) xStar) ∧
          ∃ d ∈ subspaceOfSupport J,
            (∀ i ∈ activeIneqSet g xStar, ⟪∇ (g i) xStar, d⟫_ℝ < 0) ∧
              (∀ j : Fin p, ⟪∇ (h j) xStar, d⟫_ℝ = 0) := by
  unfold HasCCMFCQ; rfl

/-- Maximal-support CC-MFCQ (`HasMaxCCMFCQ`) quantified over `maximalSuperSupportFamily s xStar`
($|J| = s$, matching `main.tex:669` and avoiding the $|J| < s$ collapse of Erratum 2). -/
noncomputable def HasMaxCCMFCQ {n m p : ℕ} (s : ℕ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ J ∈ maximalSuperSupportFamily s xStar,
    LinearIndependent ℝ (fun j : Fin p ↦ gradSupport J (h j) xStar) ∧
      ∃ d ∈ subspaceOfSupport J,
        (∀ i ∈ activeIneqSet g xStar, ⟪∇ (g i) xStar, d⟫_ℝ < 0) ∧
          (∀ j : Fin p, ⟪∇ (h j) xStar, d⟫_ℝ = 0)

theorem hasMaxCCMFCQ_def {n m p : ℕ} (s : ℕ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    HasMaxCCMFCQ s g h xStar =
      (∀ J ∈ maximalSuperSupportFamily s xStar,
        LinearIndependent ℝ (fun j : Fin p ↦ gradSupport J (h j) xStar) ∧
          ∃ d ∈ subspaceOfSupport J,
            (∀ i ∈ activeIneqSet g xStar, ⟪∇ (g i) xStar, d⟫_ℝ < 0) ∧
              (∀ j : Fin p, ⟪∇ (h j) xStar, d⟫_ℝ = 0)) := by
  unfold HasMaxCCMFCQ; rfl

@[simp, grind =] theorem hasMaxCCMFCQ_iff {n m p : ℕ} {s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    HasMaxCCMFCQ s g h xStar ↔
      ∀ J ∈ maximalSuperSupportFamily s xStar,
        LinearIndependent ℝ (fun j : Fin p ↦ gradSupport J (h j) xStar) ∧
          ∃ d ∈ subspaceOfSupport J,
            (∀ i ∈ activeIneqSet g xStar, ⟪∇ (g i) xStar, d⟫_ℝ < 0) ∧
              (∀ j : Fin p, ⟪∇ (h j) xStar, d⟫_ℝ = 0) := by
  unfold HasMaxCCMFCQ; rfl

theorem HasCCMFCQ.hasMaxCCMFCQ {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hmfcq : HasCCMFCQ s g h xStar) :
    HasMaxCCMFCQ s g h xStar := fun J hJ ↦
  (hasCCMFCQ_iff.mp hmfcq) J (maximalSuperSupportFamily_subset_superSupportFamily s xStar hJ)

/-- Cardinality-constrained pseudonormality (CC-pseudonormality, Definition 3.2) at
$x^* \in \Omega \cap S$. -/
noncomputable def IsCCPseudonormal {n m p : ℕ} (s : ℕ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ¬ ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ) (seq : ℕ → EuclideanSpace ℝ (Fin n)),
    (∀ k, seq k ∈ sparseSet n s) ∧
      -(∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar) ∈
        VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ activeIneqSet g xStar → lam i = 0) ∧
      Filter.Tendsto seq Filter.atTop (𝓝 xStar) ∧
      ∀ k : ℕ, 0 < ∑ i : Fin m, lam i * g i (seq k) + ∑ j : Fin p, mu j * h j (seq k)

theorem isCCPseudonormal_def {n m p : ℕ} (s : ℕ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsCCPseudonormal s g h xStar =
      (¬ ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ) (seq : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, seq k ∈ sparseSet n s) ∧
          -(∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar) ∈
            VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar ∧
          (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ activeIneqSet g xStar → lam i = 0) ∧
          Filter.Tendsto seq Filter.atTop (𝓝 xStar) ∧
          ∀ k : ℕ, 0 < ∑ i : Fin m, lam i * g i (seq k) + ∑ j : Fin p, mu j * h j (seq k)) := by
  unfold IsCCPseudonormal; rfl

end ConstraintQualifications

/-! ### 3. Exact Penalty Function, Subgradients, and Shared Calculus Helpers -/

section PenaltyAndCalculus

/-- Constraint violation penalty $\|g^+(x)\|_1 + \|h(x)\|_1$. -/
def constraintViolation {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin m, max 0 (g i x)) + (∑ j : Fin p, |h j x|)

theorem constraintViolation_def {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    constraintViolation g h x = (∑ i : Fin m, max 0 (g i x)) + (∑ j : Fin p, |h j x|) := by
  unfold constraintViolation; rfl

theorem constraintViolation_nonneg {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ constraintViolation g h x :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem constraintViolation_eq_zero_iff_isFeasible {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    constraintViolation g h x = 0 ↔ (toNonlinearProgram f g h).IsFeasible x := by
  rw [constraintViolation_def, isFeasible_toNonlinearProgram_iff]
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_left 0 _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp [and_comm]

/-- Exact $\ell_1$ penalty objective $F_\tau(x) = f(x) + \tau(\|g^+(x)\|_1 + \|h(x)\|_1)$. -/
def exactPenaltyObj {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (tau : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + tau * constraintViolation g h x

theorem exactPenaltyObj_def {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (tau : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    exactPenaltyObj f g h tau x = f x + tau * constraintViolation g h x := by
  unfold exactPenaltyObj; rfl

theorem exactPenaltyObj_eq_of_isFeasible {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (tau : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : (toNonlinearProgram f g h).IsFeasible x) :
    exactPenaltyObj f g h tau x = f x := by
  rw [exactPenaltyObj_def, constraintViolation_eq_zero_iff_isFeasible.mpr hx, mul_zero, add_zero]

/-- Characterization of `Optimization.erealSubdifferential` on real-valued objectives
$F : \mathbb{R}^n \to \mathbb{R}$. -/
theorem mem_erealSubdifferential_coe_iff {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} :
    d ∈ Optimization.erealSubdifferential (fun y ↦ (F y : EReal)) x ↔
      ∀ y : EuclideanSpace ℝ (Fin n), F x + ⟪d, y - x⟫_ℝ ≤ F y := by
  rw [Optimization.mem_erealSubdifferential_iff]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, true_and]
  exact_mod_cast Iff.rfl

/-- Subgradient multiplier selection Eq. (3.6) (`main.tex:745-754`) for $F_\tau$ at $x$. -/
noncomputable def IsPenaltySubgrad {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (tau : ℝ) (x d : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ),
    (∀ i, 0 ≤ lam i ∧ lam i ≤ 1 ∧ (0 < g i x → lam i = 1) ∧ (g i x < 0 → lam i = 0)) ∧
      (∀ j, -1 ≤ mu j ∧ mu j ≤ 1 ∧ (0 < h j x → mu j = 1) ∧ (h j x < 0 → mu j = -1)) ∧
      d = ∇ f x + tau • (∑ i : Fin m, lam i • ∇ (g i) x + ∑ j : Fin p, mu j • ∇ (h j) x)

theorem isPenaltySubgrad_def {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (tau : ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    IsPenaltySubgrad f g h tau x d =
      (∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ),
        (∀ i, 0 ≤ lam i ∧ lam i ≤ 1 ∧ (0 < g i x → lam i = 1) ∧ (g i x < 0 → lam i = 0)) ∧
          (∀ j, -1 ≤ mu j ∧ mu j ≤ 1 ∧ (0 < h j x → mu j = 1) ∧ (h j x < 0 → mu j = -1)) ∧
          d = ∇ f x + tau • (∑ i : Fin m, lam i • ∇ (g i) x + ∑ j : Fin p, mu j • ∇ (h j) x)) := by
  unfold IsPenaltySubgrad; rfl

theorem tendsto_finset_sum_nhds {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {a : ι → β}
    {l : Filter α} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem le_of_tendsto_of_frequently_ge {u : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hfreq : ∃ᶠ k in atTop, b ≤ u k) : b ≤ a := by
  by_contra hlt
  obtain ⟨_, hk1, hk2⟩ :=
    (hfreq.and_eventually (hu.eventually (Iio_mem_nhds (not_le.mp hlt)))).exists
  linarith

theorem le_of_tendsto_of_frequently_le {u : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hfreq : ∃ᶠ k in atTop, u k ≤ b) : a ≤ b := by
  by_contra hlt
  obtain ⟨_, hk1, hk2⟩ :=
    (hfreq.and_eventually (hu.eventually (Ioi_mem_nhds (not_le.mp hlt)))).exists
  linarith

theorem continuousAt_constraintViolation {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i, ContinuousAt (g i) x) (hh : ∀ j, ContinuousAt (h j) x) :
    ContinuousAt (constraintViolation g h) x := by
  have heq : constraintViolation g h = fun y ↦
      (∑ i : Fin m, max 0 (g i y)) + (∑ j : Fin p, |h j y|) :=
    funext fun y ↦ constraintViolation_def g h y
  rw [heq]
  exact (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
      (continuous_const.max continuous_id).continuousAt.tendsto.comp (hg i).tendsto).add
    (tendsto_finset_sum_nhds Finset.univ fun j _ ↦
      continuous_abs.continuousAt.tendsto.comp (hh j).tendsto)

theorem norm_sq_sub_eq_sum {n : ℕ} (xStar y : EuclideanSpace ℝ (Fin n)) :
    ‖y - xStar‖ ^ 2 = ∑ i : Fin n, (y i - xStar i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]

theorem differentiableAt_norm_sq_sub {n : ℕ} (xStar x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - xStar‖ ^ 2) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - xStar‖ ^ 2) =
      fun y ↦ ∑ i : Fin n, (y i - xStar i) ^ 2 := funext (norm_sq_sub_eq_sum xStar)
  rw [heq]
  exact DifferentiableAt.fun_sum fun i _ ↦
    (((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).differentiableAt.sub
      (differentiableAt_const (xStar i))).pow 2)

theorem gradient_norm_sq_sub {n : ℕ} (xStar x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - xStar‖ ^ 2) x = (2 : ℝ) • (x - xStar) := by
  let projL : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun i ↦ (PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i).toContinuousLinearMap
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - xStar‖ ^ 2) =
      fun y ↦ ∑ i ∈ Finset.univ, (projL i y - xStar i) ^ 2 :=
    funext fun y ↦ norm_sq_sub_eq_sum xStar y
  have hderiv : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ Finset.univ, (projL i y - xStar i) ^ 2)
      (∑ i ∈ Finset.univ, ((2 : ℝ) * (x i - xStar i)) • projL i) x := by
    have h1 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ Finset.univ, (projL i y - xStar i) ^ 2)
        (∑ i ∈ Finset.univ, ((2 : ℕ) • ((projL i x - xStar i) ^ (2 - 1))) • projL i) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (((projL i).hasFDerivAt (x := x)).sub_const (xStar i)).pow 2
    simpa [projL, nsmul_eq_mul, smul_smul] using h1
  have hgrad := hderiv.hasGradientAt.gradient
  rw [heq, hgrad]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hcoord : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (∑ j : Fin n, (2 * (x j - xStar j)) • projL j)) i =
      ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (∑ j : Fin n, (2 * (x j - xStar j)) • projL j),
        EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [hcoord, InnerProductSpace.toDual_symm_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [projL, EuclideanSpace.single]
  · intro j _ hji; simp [projL, EuclideanSpace.single, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end PenaltyAndCalculus

end Papers.arxiv_2605_16687
