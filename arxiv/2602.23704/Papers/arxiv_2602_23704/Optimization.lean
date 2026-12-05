module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tauheed, Akhlad Iqbal, Amir Suhail,
   "Interval-Valued Optimization Problems for Strongly LU-E-Invex and Strongly LU-E-Preinvex
   Functions", arXiv:2602.23704, https://arxiv.org/abs/2602.23704. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23704.EpigraphSublevel
public import Papers.arxiv_2602_23704.Invexity

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# SLUEP Nonlinear Programming and Interval KKT Optimality

Formalization of Section 4 of `arXiv:2602.23704` (`main.tex`,
lines 1499–1929): problem `(P)`, strong $\mathcal{E}$-invexity of the feasible and optimal sets,
local-to-strict-global minimizer (counterexample and `Set.SurjOn` repair), `(IVOP)`,
non-dominated solutions, KKT sufficiency, and Example 4.1 with Figure `EX_5.1.jpg`, verified under
standard Lean axioms.

## Main declarations

- **Problem `(P)` and optimal set (`Papers.arxiv_2602_23704`)**: `sluepFeasibleSet`,
  `remark_sluepFeasibleSet_isStronglyEInvexSet`, `IsSLUEPGlobalMin`, `sluepOptimalSet`,
  `sluepOptimalSet_eq_level_of_min`, `isStronglyEInvexSet_sluepOptimalSet`,
  `example_sluepOptimalSet_nonvacuous` (plus `_def` and `@[simp, grind =]` `_iff` lemmas).
- **Local-to-strict-global minimizer**: `IsSLUEPLocalMin`, `IsSLUEPStrictGlobalMin` (`_def`,
  `_iff`), `theorem4_2_counterexample`, `isSLUEPStrictGlobalMin_of_isSLUEPLocalMin`,
  `example_theorem4_2_repaired_nonvacuous`.
- **`(IVOP)`, KKT sufficiency, and Example 4.1**: `ivopFeasibleSet`, `IsNonDominatedSolution`
  (`_def`, `_iff`), `isNonDominatedSolution_of_kkt`, `theorem4_3_kkt_sq`, `ex4_1Constraints`
  (`_def`, `_zero`, `_one`), `ex4_1_feasibleSet_eq`, `example4_1_psi_neg_one_fails_hypotheses`,
  `example4_1_repaired_kkt_nonDominated`, `example4_1_direct_nonDominated`.

## Source correspondence

Read against `main.tex` (`arXiv:2602.23704`, lines 1499–1929):
`(4.1)`–`(4.2)` and Remark 4.1 (`sluepFeasibleSet`, `remark_sluepFeasibleSet_isStronglyEInvexSet`);
Theorem 4.1 (`IsSLUEPGlobalMin`, `sluepOptimalSet`, `sluepOptimalSet_eq_level_of_min`,
`isStronglyEInvexSet_sluepOptimalSet`, `example_sluepOptimalSet_nonvacuous`); Theorem 4.2
(`IsSLUEPLocalMin`, `IsSLUEPStrictGlobalMin`, `theorem4_2_counterexample`,
`isSLUEPStrictGlobalMin_of_isSLUEPLocalMin`, `example_theorem4_2_repaired_nonvacuous`);
`(IVOP)`, and `\label{theorem 4.3 p4}` (`ivopFeasibleSet`,
`IsNonDominatedSolution`, `isNonDominatedSolution_of_kkt`, `theorem4_3_kkt_sq`); Example 4.1 and
Figure `EX_5.1.jpg` (`ex4_1Constraints`, `ex4_1_feasibleSet_eq`,
`example4_1_psi_neg_one_fails_hypotheses`, `example4_1_repaired_kkt_nonDominated`,
`example4_1_direct_nonDominated`).

## Formalization Notes

- Theorem 4.2 (`main.tex` L1626–1732): Lemma 2.1 gives only
  $\mathcal{E}(X) \subseteq X$, not surjectivity onto $X$; without `Set.SurjOn`, the theorem fails
  even on $\mathbb{R}$ with $\mathcal{E} \equiv 0$ (`theorem4_2_counterexample`), and `Set.SurjOn`
  yields the sharp repair (`isSLUEPStrictGlobalMin_of_isSLUEPLocalMin`).
- `\label{theorem 4.3 p4}` (`main.tex` L1760–1869): the proof invokes endpoint collapse in
  $\mathbb{R}^n$, which fails for general distinct endpoint gradients in $n \ge 2$; however, the
  shared multiplier $v$ forces $\nabla \tilde{h}^L(\mathcal{E}(\zeta^*)) =
  \nabla \tilde{h}^U(\mathcal{E}(\zeta^*))$, so `isNonDominatedSolution_of_kkt` holds in all
  dimensions $n$ under weak differentiability at $\mathcal{E}(\zeta^*)$.
- Example 4.1 (`main.tex` L1872–1929): literal $\Psi \equiv -1$ violates `IsSLUEInvexOn` on
  `ex3_5Obj` and `IsStronglyEInvexFunOn` on `ex4_1Constraints 0`
  (`example4_1_psi_neg_one_fails_hypotheses`); $\Psi(u, v) = \min(0, u - v)$ restores all KKT
  hypotheses at $\zeta^* = \ln 2$ with $v = 0$ (`example4_1_repaired_kkt_nonDominated`), matching
  Figure `EX_5.1.jpg` (`example4_1_direct_nonDominated`).
-/

public section

namespace Papers.arxiv_2602_23704

open scoped NonemptyInterval

/-! ### SLU$\mathcal{E}$P programming problem `(P)` and optimal solution set -/

section SLUEPProblem

/-- Feasible set `{ζ | ∀ j, (g j ζ).domLe 0}` of the interval programming problem. -/
def sluepFeasibleSet {V ι : Type*} (g : ι → V → NonemptyInterval ℝ) : Set V :=
  {ζ | ∀ j, (g j ζ).domLe 0}

theorem sluepFeasibleSet_def {V ι : Type*} (g : ι → V → NonemptyInterval ℝ) :
    sluepFeasibleSet g = {ζ | ∀ j, (g j ζ).domLe 0} := (rfl)

@[simp, grind =]
theorem mem_sluepFeasibleSet_iff {V ι : Type*} {g : ι → V → NonemptyInterval ℝ} {ζ : V} :
    ζ ∈ sluepFeasibleSet g ↔ ∀ j, (g j ζ).domLe 0 := Iff.rfl

/-- If every constraint `g j` (`j : Fin m`) is strongly LU-`E`-preinvex on `Set.univ` and `E`
maps `sluepFeasibleSet g` into itself, then `sluepFeasibleSet g` is strongly `E`-invex. -/
theorem remark_sluepFeasibleSet_isStronglyEInvexSet {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} {E : V → V} {Ψ : V → V → V} {g : Fin m → V → NonemptyInterval ℝ}
    (hg : ∀ j : Fin m, IsSLUEPreinvexOn E Ψ Set.univ (g j))
    (hE : E '' sluepFeasibleSet g ⊆ sluepFeasibleSet g) :
    IsStronglyEInvexSet E Ψ (sluepFeasibleSet g) :=
  isStronglyEInvexSet_sublevel hg hE

/-- Global LU-minimizer predicate on a feasible set `X`: `ζ ∈ X` and `(h₀ ζ).domLe (h₀ w)` for
all `w ∈ X`. -/
def IsSLUEPGlobalMin {V : Type*} (X : Set V) (h₀ : V → NonemptyInterval ℝ) (ζ : V) : Prop :=
  ζ ∈ X ∧ ∀ w ∈ X, (h₀ ζ).domLe (h₀ w)

theorem isSLUEPGlobalMin_def {V : Type*} (X : Set V) (h₀ : V → NonemptyInterval ℝ) (ζ : V) :
    IsSLUEPGlobalMin X h₀ ζ = (ζ ∈ X ∧ ∀ w ∈ X, (h₀ ζ).domLe (h₀ w)) := (rfl)

@[simp, grind =]
theorem isSLUEPGlobalMin_iff {V : Type*} {X : Set V} {h₀ : V → NonemptyInterval ℝ} {ζ : V} :
    IsSLUEPGlobalMin X h₀ ζ ↔ ζ ∈ X ∧ ∀ w ∈ X, (h₀ ζ).domLe (h₀ w) := Iff.rfl

/-- The set of global LU-optimal solutions of `h₀` over `X`. -/
def sluepOptimalSet {V : Type*} (X : Set V) (h₀ : V → NonemptyInterval ℝ) : Set V :=
  {ζ | IsSLUEPGlobalMin X h₀ ζ}

theorem sluepOptimalSet_def {V : Type*} (X : Set V) (h₀ : V → NonemptyInterval ℝ) :
    sluepOptimalSet X h₀ = {ζ | IsSLUEPGlobalMin X h₀ ζ} := (rfl)

@[simp, grind =]
theorem mem_sluepOptimalSet_iff {V : Type*} {X : Set V} {h₀ : V → NonemptyInterval ℝ} {ζ : V} :
    ζ ∈ sluepOptimalSet X h₀ ↔ IsSLUEPGlobalMin X h₀ ζ := Iff.rfl

/-- Whenever `hStar` is an achieved LU-minimum of `h₀` on `X`, `sluepOptimalSet X h₀` equals the
level set `{ζ ∈ X | h₀ ζ = hStar}`. -/
theorem sluepOptimalSet_eq_level_of_min {V : Type*} {X : Set V}
    {h₀ : V → NonemptyInterval ℝ} {hStar : NonemptyInterval ℝ}
    (hach : ∃ w₀ ∈ X, h₀ w₀ = hStar) (hmin : ∀ w ∈ X, hStar.domLe (h₀ w)) :
    sluepOptimalSet X h₀ = {ζ ∈ X | h₀ ζ = hStar} := by
  ext ζ
  simp only [mem_sluepOptimalSet_iff, isSLUEPGlobalMin_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hζ, hopt⟩ ↦ ?_, fun ⟨hζ, heq⟩ ↦ ⟨hζ, fun w hw ↦ heq ▸ hmin w hw⟩⟩
  rcases hach with ⟨w₀, hw₀, rfl⟩
  exact ⟨hζ, NonemptyInterval.domLe_antisymm (hopt w₀ hw₀) (hmin ζ hζ)⟩

/-- If the objective `h₀` and every constraint `g j` (`j : Fin m`) are strongly LU-`E`-preinvex
on `Set.univ` and `E` maps `sluepOptimalSet (sluepFeasibleSet g) h₀` into itself, then
`sluepOptimalSet (sluepFeasibleSet g) h₀` is strongly `E`-invex with respect to `Ψ`. -/
theorem isStronglyEInvexSet_sluepOptimalSet {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    {E : V → V} {Ψ : V → V → V} {h₀ : V → NonemptyInterval ℝ}
    {g : Fin m → V → NonemptyInterval ℝ}
    (hh₀ : IsSLUEPreinvexOn E Ψ Set.univ h₀)
    (hg : ∀ j : Fin m, IsSLUEPreinvexOn E Ψ Set.univ (g j))
    (hE : E '' sluepOptimalSet (sluepFeasibleSet g) h₀ ⊆
      sluepOptimalSet (sluepFeasibleSet g) h₀) :
    IsStronglyEInvexSet E Ψ (sluepOptimalSet (sluepFeasibleSet g) h₀) := by
  rw [isStronglyEInvexSet_iff]
  intro ζ hζ δ hδ α hα lam hlam
  have hEζ := hE ⟨ζ, hζ, rfl⟩; have hEδ := hE ⟨δ, hδ, rfl⟩
  rw [mem_sluepOptimalSet_iff, isSLUEPGlobalMin_iff] at hEζ hEδ ⊢
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  refine ⟨fun j ↦ NonemptyInterval.domLe_trans ((hg j).apply_le trivial trivial hα hlam) ?_,
    fun w hw ↦ NonemptyInterval.domLe_trans (hh₀.apply_le trivial trivial hα hlam) ?_⟩
  · simpa only [NonemptyInterval.zero_smulReal, add_zero] using
      NonemptyInterval.domLe_linear_combination hlam.1 h1 (hEζ.1 j) (hEδ.1 j)
  · have hle := NonemptyInterval.domLe_linear_combination hlam.1 h1 (hEζ.2 w hw) (hEδ.2 w hw)
    rwa [← NonemptyInterval.add_smulReal_of_mul_nonneg (mul_nonneg hlam.1 h1), add_sub_cancel,
      NonemptyInterval.smulReal_one] at hle

/-- Nontrivial real-line witness illustrating strong `E`-invexity of the optimal solution set
`[-1, 1]` inside the feasible region `[-2, 2]` with `E x = -x` and `Ψ u v = u - v`. -/
theorem example_sluepOptimalSet_nonvacuous :
    let E : ℝ → ℝ := fun x ↦ -x
    let Ψ : ℝ → ℝ → ℝ := fun u v ↦ u - v
    let g : Fin 1 → ℝ → NonemptyInterval ℝ := fun _ x ↦ NonemptyInterval.pure (x ^ 2 - 4)
    let h₀ : ℝ → NonemptyInterval ℝ := fun x ↦ NonemptyInterval.pure (max 0 (x ^ 2 - 1))
    (∀ j, IsSLUEPreinvexOn E Ψ Set.univ (g j)) ∧
      IsSLUEPreinvexOn E Ψ Set.univ h₀ ∧
      sluepOptimalSet (sluepFeasibleSet g) h₀ = Set.Icc (-1 : ℝ) 1 ∧
      E '' sluepOptimalSet (sluepFeasibleSet g) h₀ ⊆
        sluepOptimalSet (sluepFeasibleSet g) h₀ ∧
      IsStronglyEInvexSet E Ψ (sluepOptimalSet (sluepFeasibleSet g) h₀) := by
  intro E Ψ g h₀
  have hsq : ∀ {ζ δ α lam : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 → lam ∈ Set.Icc (0 : ℝ) 1 →
      (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ)) ^ 2 ≤
        lam * (E ζ) ^ 2 + (1 - lam) * (E δ) ^ 2 := fun {ζ δ α lam} hα hlam ↦ by
    have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
    have hp : α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) =
        (α - 1) * (lam * ζ + (1 - lam) * δ) := by
      change α * δ + (-δ) + lam * ((α * ζ + (-ζ)) - (α * δ + (-δ))) = _; ring
    have hdiff : lam * ζ ^ 2 + (1 - lam) * δ ^ 2 - (lam * ζ + (1 - lam) * δ) ^ 2 =
        lam * (1 - lam) * (ζ - δ) ^ 2 := by ring
    rw [hp, mul_pow]
    have hmul := mul_le_mul_of_nonneg_right (show (α - 1) ^ 2 ≤ 1 by nlinarith [hα.1, hα.2])
      (sq_nonneg (lam * ζ + (1 - lam) * δ))
    dsimp [E]; nlinarith [sq_nonneg (ζ - δ), mul_nonneg hlam.1 h1]
  have hg : ∀ j, IsSLUEPreinvexOn E Ψ Set.univ (g j) := fun j ↦ by
    fin_cases j
    refine isSLUEPreinvexOn_iff.mpr ⟨isStronglyEInvexSet_univ, fun ζ _ δ _ α hα lam hlam ↦ ?_⟩
    rw [NonemptyInterval.smulReal_pure, NonemptyInterval.smulReal_pure,
      NonemptyInterval.pure_add_pure, NonemptyInterval.pure_domLe_pure]
    nlinarith [hsq (ζ := ζ) (δ := δ) hα hlam]
  have hh₀ : IsSLUEPreinvexOn E Ψ Set.univ h₀ :=
    isSLUEPreinvexOn_iff.mpr ⟨isStronglyEInvexSet_univ, fun ζ _ δ _ α hα lam hlam ↦ by
      have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
      rw [NonemptyInterval.smulReal_pure, NonemptyInterval.smulReal_pure,
        NonemptyInterval.pure_add_pure, NonemptyInterval.pure_domLe_pure]
      refine max_le (add_nonneg (mul_nonneg hlam.1 (le_max_left _ _))
        (mul_nonneg h1 (le_max_left _ _))) ?_
      linarith [hsq (ζ := ζ) (δ := δ) hα hlam,
        mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) ((E ζ) ^ 2 - 1)) hlam.1,
        mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) ((E δ) ^ 2 - 1)) h1]⟩
  have hopt : sluepOptimalSet (sluepFeasibleSet g) h₀ = Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp only [mem_sluepOptimalSet_iff, isSLUEPGlobalMin_iff, mem_sluepFeasibleSet_iff, Set.mem_Icc]
    refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    · have h0 : (0 : ℝ) ∈ sluepFeasibleSet g := fun j ↦ by
        fin_cases j; dsimp [g]; rw [← NonemptyInterval.pure_zero, NonemptyInterval.pure_domLe_pure]
        norm_num
      have hle := hmin 0 h0; rw [NonemptyInterval.pure_domLe_pure] at hle
      exact abs_le_of_sq_le_sq' (by
        linarith [le_max_right (0 : ℝ) (x ^ 2 - 1), show max (0 : ℝ) (0 ^ 2 - 1) = 0 by norm_num])
        (by norm_num)
    · have hxsq : x ^ 2 ≤ 1 := by nlinarith
      refine ⟨fun j ↦ ?_, fun w _ ↦ ?_⟩
      · fin_cases j; dsimp [g]
        rw [← NonemptyInterval.pure_zero, NonemptyInterval.pure_domLe_pure]; linarith
      · dsimp [h₀]; rw [NonemptyInterval.pure_domLe_pure, max_eq_left (by linarith)]
        exact le_max_left _ _
  have hE : E '' sluepOptimalSet (sluepFeasibleSet g) h₀ ⊆
      sluepOptimalSet (sluepFeasibleSet g) h₀ := by
    rw [hopt]; rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨by dsimp [E]; linarith, by dsimp [E]; linarith⟩
  exact ⟨hg, hh₀, hopt, hE, isStronglyEInvexSet_sluepOptimalSet hh₀ hg hE⟩

end SLUEPProblem

/-! ### Local-to-strict-global minimizer: counterexample and sharp repair -/

section LocalToStrictGlobal

/-- Local LU-minimizer predicate on a feasible set `X` in a pseudometric space: `ζStar ∈ X` and
there exists `ε > 0` such that `(h₀ ζStar).domLe (h₀ δ)` for all `δ ∈ Metric.ball ζStar ε ∩ X`
with `δ ≠ ζStar`. -/
def IsSLUEPLocalMin {V : Type*} [PseudoMetricSpace V] (X : Set V)
    (h₀ : V → NonemptyInterval ℝ) (ζStar : V) : Prop :=
  ζStar ∈ X ∧ ∃ ε > 0, ∀ δ ∈ Metric.ball ζStar ε ∩ X, δ ≠ ζStar → (h₀ ζStar).domLe (h₀ δ)

theorem isSLUEPLocalMin_def {V : Type*} [PseudoMetricSpace V] (X : Set V)
    (h₀ : V → NonemptyInterval ℝ) (ζStar : V) :
    IsSLUEPLocalMin X h₀ ζStar =
      (ζStar ∈ X ∧ ∃ ε > 0, ∀ δ ∈ Metric.ball ζStar ε ∩ X, δ ≠ ζStar →
        (h₀ ζStar).domLe (h₀ δ)) := (rfl)

@[simp, grind =]
theorem isSLUEPLocalMin_iff {V : Type*} [PseudoMetricSpace V] {X : Set V}
    {h₀ : V → NonemptyInterval ℝ} {ζStar : V} :
    IsSLUEPLocalMin X h₀ ζStar ↔
      ζStar ∈ X ∧ ∃ ε > 0, ∀ δ ∈ Metric.ball ζStar ε ∩ X, δ ≠ ζStar →
        (h₀ ζStar).domLe (h₀ δ) := Iff.rfl

/-- Strict global LU-minimizer predicate on a feasible set `X`: `ζStar ∈ X` and
`(h₀ ζStar).domLt (h₀ w)` for all `w ∈ X` with `w ≠ ζStar`. -/
def IsSLUEPStrictGlobalMin {V : Type*} (X : Set V) (h₀ : V → NonemptyInterval ℝ)
    (ζStar : V) : Prop :=
  ζStar ∈ X ∧ ∀ w ∈ X, w ≠ ζStar → (h₀ ζStar).domLt (h₀ w)

theorem isSLUEPStrictGlobalMin_def {V : Type*} (X : Set V) (h₀ : V → NonemptyInterval ℝ)
    (ζStar : V) :
    IsSLUEPStrictGlobalMin X h₀ ζStar =
      (ζStar ∈ X ∧ ∀ w ∈ X, w ≠ ζStar → (h₀ ζStar).domLt (h₀ w)) := (rfl)

@[simp, grind =]
theorem isSLUEPStrictGlobalMin_iff {V : Type*} {X : Set V} {h₀ : V → NonemptyInterval ℝ}
    {ζStar : V} :
    IsSLUEPStrictGlobalMin X h₀ ζStar ↔
      ζStar ∈ X ∧ ∀ w ∈ X, w ≠ ζStar → (h₀ ζStar).domLt (h₀ w) := Iff.rfl

/-- Counterexample refuting the unconditional local-to-strict-global minimizer theorem when `E`
is not surjective onto the feasible set: on `ℝ¹` with `E ≡ 0`, `g _ _ = 0`, and piecewise
quadratic `h₀`, `h₀` is both SLU`E`P and strictly SLU`E`P on `Set.univ`, `!₂[1]` is a local
minimizer on `(0, 2)`, yet `(h₀ !₂[3]).domLt (h₀ !₂[1])`. -/
theorem theorem4_2_counterexample :
    let E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ v ↦ if v 0 = 0 then !₂[1] else v
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun _ _ ↦ 0
    let h₀ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦
      if x 0 = 0 then 0
      else if 0 < x 0 ∧ x 0 ≤ 2 then NonemptyInterval.pure ((x 0 - 1) ^ 2 / 2 - 1)
      else NonemptyInterval.pure (-2)
    IsSLUEPreinvexOn E Ψ Set.univ h₀ ∧
      IsStrictSLUEPreinvexOn E Ψ Set.univ h₀ ∧
      (∀ j, IsSLUEPreinvexOn E Ψ Set.univ (g j)) ∧
      (sluepFeasibleSet g).Nonempty ∧
      IsSLUEPLocalMin (sluepFeasibleSet g) h₀ !₂[1] ∧
      ¬ IsSLUEPStrictGlobalMin (sluepFeasibleSet g) h₀ !₂[1] ∧
      (h₀ !₂[3]).domLt (h₀ !₂[1]) := by
  intro E Ψ g h₀
  have h₀_domLt_zero : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≠ 0 → (h₀ x).domLt 0 := fun x hx ↦ by
    dsimp [h₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    by_cases hb : 0 < x 0 ∧ x 0 ≤ 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h, ← NonemptyInterval.pure_zero,
        NonemptyInterval.pure_domLt_pure]; nlinarith [hb.1, hb.2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, ← NonemptyInterval.pure_zero,
        NonemptyInterval.pure_domLt_pure]; norm_num
  have h₀_domLe_zero : ∀ x : EuclideanSpace ℝ (Fin 1), (h₀ x).domLe 0 := fun x ↦ by
    by_cases hx : x 0 = 0
    · dsimp [h₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]; exact NonemptyInterval.domLe_refl 0
    · exact (h₀_domLt_zero x hx).1
  have hrhs : ∀ u v lam, (h₀ (E u)).smulReal lam + (h₀ (E v)).smulReal (1 - lam) = 0 :=
    fun u v _ ↦ by
      have hEz : ∀ w, h₀ (E w) = 0 := fun w ↦ by dsimp [h₀, E]; simp
      simp only [hEz, NonemptyInterval.zero_smulReal, add_zero]
  have hp_ne_zero : ∀ (ζ δ : EuclideanSpace ℝ (Fin 1)) (α lam : ℝ), lam ∈ Set.Ioo (0 : ℝ) 1 →
      (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ)) 0 ≠ 0 := by
    intro ζ δ α lam hlam; simp only [E, Ψ, add_zero]
    by_cases hv : (α • δ) 0 = 0
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hv hn]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hv ⊢
      linarith [hv, hlam.1]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hv]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv ⊢
      rw [show α * δ 0 + lam * (α * δ 0) = (1 + lam) * (α * δ 0) by ring]
      exact mul_ne_zero (by linarith [hlam.1]) hv
  let p1 : EuclideanSpace ℝ (Fin 1) := !₂[1]; let p3 : EuclideanSpace ℝ (Fin 1) := !₂[3]
  have hp1 : p1 0 = 1 := rfl; have hp3 : p3 0 = 3 := rfl
  have h1 : h₀ p1 = NonemptyInterval.pure (-1) := by
    dsimp [h₀]
    rw [ite_eq_right_iff.mpr (by rw [hp1]; norm_num), ite_eq_left_iff.mpr fun h ↦ absurd
      (show 0 < p1 0 ∧ p1 0 ≤ 2 by rw [hp1]; norm_num) h, hp1]; norm_num
  have h3 : h₀ p3 = NonemptyInterval.pure (-2) := by
    dsimp [h₀]; rw [ite_eq_right_iff.mpr (by rw [hp3]; norm_num),
      ite_eq_right_iff.mpr (by rw [hp3]; rintro ⟨_, hle⟩; norm_num at hle)]
  have hloc : IsSLUEPLocalMin (sluepFeasibleSet g) h₀ p1 := by
    refine ⟨fun _ ↦ NonemptyInterval.domLe_refl 0, 1 / 2, by norm_num, fun δ hδ _ ↦ ?_⟩
    have hcoord := (PiLp.norm_apply_le (δ - p1) 0).trans_lt
      (dist_eq_norm δ p1 ▸ Metric.mem_ball.mp hδ.1)
    obtain ⟨_, _⟩ := abs_lt.mp (by simpa [p1, Real.norm_eq_abs] using hcoord)
    have hδval : h₀ δ = NonemptyInterval.pure ((δ 0 - 1) ^ 2 / 2 - 1) := by
      dsimp [h₀]; rw [ite_eq_right_iff.mpr (by intro h; linarith),
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, by linarith⟩ h]
    rw [h1, hδval, NonemptyInterval.pure_domLe_pure]; nlinarith [sq_nonneg (δ 0 - 1)]
  have hlt31 : (h₀ p3).domLt (h₀ p1) := by rw [h3, h1, NonemptyInterval.pure_domLt_pure]; norm_num
  refine ⟨isSLUEPreinvexOn_iff.mpr ⟨isStronglyEInvexSet_univ, fun ζ _ δ _ _ _ lam _ ↦ by
      rw [hrhs ζ δ lam]; exact h₀_domLe_zero _⟩,
    isStrictSLUEPreinvexOn_iff.mpr ⟨isStronglyEInvexSet_univ, fun ζ _ δ _ α _ lam hlam _ ↦ by
      rw [hrhs ζ δ lam]; exact h₀_domLt_zero _ (hp_ne_zero ζ δ α lam hlam)⟩,
    fun _ ↦ isSLUEPreinvexOn_zero_iff.mpr isStronglyEInvexSet_univ,
    ⟨0, fun _ ↦ NonemptyInterval.domLe_refl 0⟩, hloc, fun hglob ↦ ?_, hlt31⟩
  have hne : p3 ≠ p1 := fun heq ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) heq; norm_num [p1, p3] at h0
  exact NonemptyInterval.domLt_asymm hlt31 (hglob.2 p3 (fun _ ↦ NonemptyInterval.domLe_refl 0) hne)

/-- Sharp repaired local-to-strict-global minimizer theorem: if `h₀` is strictly strongly
LU-`E`-preinvex on `Set.univ`, every constraint `g j` (`j : Fin m`) is strongly LU-`E`-preinvex
on `Set.univ`, `E` maps `sluepFeasibleSet g` surjectively onto itself (`Set.SurjOn`), and
`ζStar` is a local LU-minimizer on `sluepFeasibleSet g`, then `ζStar` is a strict global
LU-minimizer on `sluepFeasibleSet g`. -/
theorem isSLUEPStrictGlobalMin_of_isSLUEPLocalMin {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    {E : V → V} {Ψ : V → V → V}
    {h₀ : V → NonemptyInterval ℝ} {g : Fin m → V → NonemptyInterval ℝ} {ζStar : V}
    (hh₀ : IsStrictSLUEPreinvexOn E Ψ Set.univ h₀)
    (hg : ∀ j : Fin m, IsSLUEPreinvexOn E Ψ Set.univ (g j))
    (hsurj : Set.SurjOn E (sluepFeasibleSet g) (sluepFeasibleSet g))
    (hloc : IsSLUEPLocalMin (sluepFeasibleSet g) h₀ ζStar) :
    IsSLUEPStrictGlobalMin (sluepFeasibleSet g) h₀ ζStar := by
  rcases hloc with ⟨hζStar_feas, ε, hεpos, hlocal⟩
  refine ⟨hζStar_feas, fun w hw_feas hw_ne ↦ ?_⟩
  rcases hsurj hζStar_feas with ⟨ζ, _, hEζ⟩
  rcases hsurj hw_feas with ⟨w', _, hEw'⟩
  have hne_pt : (0 : ℝ) • w' + E w' ≠ (0 : ℝ) • ζ + E ζ := by
    simpa only [zero_smul, zero_add, hEw', hEζ] using hw_ne
  by_cases hΨ : Ψ w ζStar = 0
  · have hlam : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hlt := hh₀.apply_lt trivial trivial ⟨le_rfl, zero_le_one⟩ hlam hne_pt
    have harg : (0 : ℝ) • ζ + E ζ + (1 / 2 : ℝ) • Ψ ((0 : ℝ) • w' + E w') ((0 : ℝ) • ζ + E ζ) =
        ζStar := by simp only [zero_smul, zero_add, hEζ, hEw', hΨ, smul_zero, add_zero]
    rw [harg, hEw', hEζ] at hlt
    exact NonemptyInterval.domLt_of_domLt_convex_combo hlam.1 hlam.2.le hlt
  · have hnorm_pos : 0 < ‖Ψ w ζStar‖ := norm_pos_iff.mpr hΨ
    let lam : ℝ := min (1 / 2 : ℝ) (ε / (2 * ‖Ψ w ζStar‖))
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hεpos (by positivity))
    have hlam_lt_one : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let δ : V := ζStar + lam • Ψ w ζStar
    have hδ_feas : δ ∈ sluepFeasibleSet g := fun j ↦ by
      have hcomb : ((g j w).smulReal lam + (g j ζStar).smulReal (1 - lam)).domLe 0 := by
        simpa only [NonemptyInterval.zero_smulReal, add_zero] using
          NonemptyInterval.domLe_linear_combination hlam_pos.le (sub_nonneg.mpr hlam_lt_one.le)
            (hw_feas j) (hζStar_feas j)
      have happly := (hg j).apply_le (ζ := w') (δ := ζ) trivial trivial ⟨le_rfl, zero_le_one⟩
        ⟨hlam_pos.le, hlam_lt_one.le⟩
      simp only [zero_smul, zero_add, hEζ, hEw'] at happly
      exact NonemptyInterval.domLe_trans happly hcomb
    have hδ_ne : δ ≠ ζStar := fun heq ↦ hΨ <| (smul_eq_zero.mp <| by
      simpa only [δ, add_sub_cancel_left] using sub_eq_zero.mpr heq).resolve_left hlam_pos.ne'
    have hδ_ball : δ ∈ Metric.ball ζStar ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hlam_pos.le]
      have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (2 * ‖Ψ w ζStar‖)))
        (norm_nonneg (Ψ w ζStar))
      have hEq : (ε / (2 * ‖Ψ w ζStar‖)) * ‖Ψ w ζStar‖ = ε / 2 := by field_simp [hnorm_pos.ne']
      linarith
    have hlt := hh₀.apply_lt trivial trivial ⟨le_rfl, zero_le_one⟩ ⟨hlam_pos, hlam_lt_one⟩ hne_pt
    simp only [zero_smul, zero_add, hEζ, hEw'] at hlt
    exact NonemptyInterval.domLt_of_domLt_convex_combo hlam_pos hlam_lt_one.le
      (NonemptyInterval.domLt_of_domLe_of_domLt (hlocal δ ⟨hδ_ball, hδ_feas⟩ hδ_ne) hlt)

/-- Non-vacuity of `isSLUEPStrictGlobalMin_of_isSLUEPLocalMin` in arbitrary dimension `n`:
for `E x = -x`, `Ψ u v = u - v`, `h₀ x = pure ‖x‖^2`, and `g _ x = pure (‖x‖^2 - 1)` on
`EuclideanSpace ℝ (Fin n)`, all hypotheses hold jointly at `ζStar = 0`. -/
theorem example_theorem4_2_repaired_nonvacuous (n : ℕ) :
    let E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ -x
    let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) := fun u v ↦ u - v
    let h₀ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ :=
      fun x ↦ NonemptyInterval.pure (‖x‖ ^ 2)
    let g : Fin 1 → EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ :=
      fun _ x ↦ NonemptyInterval.pure (‖x‖ ^ 2 - 1)
    IsStrictSLUEPreinvexOn E Ψ Set.univ h₀ ∧
      (∀ j, IsSLUEPreinvexOn E Ψ Set.univ (g j)) ∧
      E '' sluepFeasibleSet g = sluepFeasibleSet g ∧
      Set.SurjOn E (sluepFeasibleSet g) (sluepFeasibleSet g) ∧
      IsSLUEPLocalMin (sluepFeasibleSet g) h₀ 0 ∧
      IsSLUEPStrictGlobalMin (sluepFeasibleSet g) h₀ 0 := by
  intro E Ψ h₀ g
  have hstep : ∀ {α lam : ℝ} {ζ δ : EuclideanSpace ℝ (Fin n)},
      α ∈ Set.Icc (0 : ℝ) 1 → lam ∈ Set.Icc (0 : ℝ) 1 →
      ‖α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ)‖ ^ 2 ≤
        lam * ‖E ζ‖ ^ 2 + (1 - lam) * ‖E δ‖ ^ 2 -
          lam * (1 - lam) * ‖(α • ζ + E ζ) - (α • δ + E δ)‖ ^ 2 := fun {α lam ζ δ} hα hlam ↦ by
    have hnorm_conv : ∀ {u v : EuclideanSpace ℝ (Fin n)}, ‖lam • u + (1 - lam) • v‖ ^ 2 =
        lam * ‖u‖ ^ 2 + (1 - lam) * ‖v‖ ^ 2 - lam * (1 - lam) * ‖u - v‖ ^ 2 := fun {u v} ↦ by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        norm_sub_sq_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    have hbound : ∀ {x : EuclideanSpace ℝ (Fin n)}, ‖α • x + E x‖ ^ 2 ≤ ‖E x‖ ^ 2 := fun {x} ↦ by
      have habs : |α - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
      rw [show α • x + E x = (α - 1) • x by dsimp [E]; rw [sub_smul, one_smul]; abel, norm_smul,
        Real.norm_eq_abs, mul_pow]; dsimp [E]; rw [norm_neg]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_nonneg (α - 1)])
    rw [show α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) =
        lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ) by
      dsimp [Ψ]; rw [smul_sub, sub_smul, one_smul]; abel, hnorm_conv]
    nlinarith [hlam.1, sub_nonneg.mpr hlam.2, hbound (x := ζ), hbound (x := δ)]
  have hh₀ : IsStrictSLUEPreinvexOn E Ψ Set.univ h₀ :=
    isStrictSLUEPreinvexOn_iff.mpr ⟨isStronglyEInvexSet_univ, fun ζ _ δ _ α hα lam hlam hne ↦ by
      rw [NonemptyInterval.smulReal_pure, NonemptyInterval.smulReal_pure,
        NonemptyInterval.pure_add_pure, NonemptyInterval.pure_domLt_pure]
      have hpos := mul_pos (mul_pos hlam.1 (sub_pos.mpr hlam.2))
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
      linarith [hstep (ζ := ζ) (δ := δ) hα ⟨hlam.1.le, hlam.2.le⟩]⟩
  have hg : ∀ j, IsSLUEPreinvexOn E Ψ Set.univ (g j) := fun j ↦ by
    fin_cases j
    refine isSLUEPreinvexOn_iff.mpr ⟨isStronglyEInvexSet_univ, fun ζ _ δ _ α hα lam hlam ↦ ?_⟩
    rw [NonemptyInterval.smulReal_pure, NonemptyInterval.smulReal_pure,
      NonemptyInterval.pure_add_pure, NonemptyInterval.pure_domLe_pure]
    have hnn := mul_nonneg (mul_nonneg hlam.1 (sub_nonneg.mpr hlam.2))
      (sq_nonneg ‖(α • ζ + E ζ) - (α • δ + E δ)‖)
    linarith [hstep (ζ := ζ) (δ := δ) hα hlam]
  have him : E '' sluepFeasibleSet g = sluepFeasibleSet g := by
    ext x; simp only [Set.mem_image, mem_sluepFeasibleSet_iff]
    refine ⟨fun ⟨y, hy, heq⟩ j ↦ heq ▸ by simpa only [g, E, norm_neg] using hy j,
      fun hx ↦ ⟨-x, fun j ↦ by simpa only [g, norm_neg] using hx j, neg_neg x⟩⟩
  have hsurj : Set.SurjOn E (sluepFeasibleSet g) (sluepFeasibleSet g) := by rw [Set.SurjOn, him]
  have hloc : IsSLUEPLocalMin (sluepFeasibleSet g) h₀ 0 := by
    refine ⟨fun j ↦ ?_, 1, zero_lt_one, fun δ _ _ ↦ ?_⟩
    · fin_cases j; dsimp [g]
      rw [← NonemptyInterval.pure_zero, NonemptyInterval.pure_domLe_pure, norm_zero]; norm_num
    · dsimp [h₀]; rw [norm_zero, zero_pow (by norm_num), NonemptyInterval.pure_domLe_pure]
      exact sq_nonneg _
  exact ⟨hh₀, hg, him, hsurj, hloc, isSLUEPStrictGlobalMin_of_isSLUEPLocalMin hh₀ hg hsurj hloc⟩

end LocalToStrictGlobal

/-! ### Problem `(IVOP)`, KKT sufficiency, and logarithmic example -/

section IVOPAndKKT

/-- Feasible set `{ζ ∈ S | ∀ i, g i (E ζ) ≤ 0}` of the interval-valued optimization problem on
`S`. -/
def ivopFeasibleSet {V ι : Type*} (S : Set V) (E : V → V) (g : ι → V → ℝ) : Set V :=
  {ζ ∈ S | ∀ i, g i (E ζ) ≤ 0}

theorem ivopFeasibleSet_def {V ι : Type*} (S : Set V) (E : V → V) (g : ι → V → ℝ) :
    ivopFeasibleSet S E g = {ζ ∈ S | ∀ i, g i (E ζ) ≤ 0} := (rfl)

@[simp, grind =]
theorem mem_ivopFeasibleSet_iff {V ι : Type*} {S : Set V} {E : V → V} {g : ι → V → ℝ}
    {ζ : V} :
    ζ ∈ ivopFeasibleSet S E g ↔ ζ ∈ S ∧ ∀ i, g i (E ζ) ≤ 0 := Iff.rfl

/-- Non-dominated solution predicate: `ζStar ∈ P` and there is no `ζ ∈ P` with
`(h (E ζ)).domLt (h (E ζStar))`. -/
def IsNonDominatedSolution {V : Type*} (P : Set V) (E : V → V)
    (h : V → NonemptyInterval ℝ) (ζStar : V) : Prop :=
  ζStar ∈ P ∧ ¬ ∃ ζ ∈ P, (h (E ζ)).domLt (h (E ζStar))

theorem isNonDominatedSolution_def {V : Type*} (P : Set V) (E : V → V)
    (h : V → NonemptyInterval ℝ) (ζStar : V) :
    IsNonDominatedSolution P E h ζStar =
      (ζStar ∈ P ∧ ¬ ∃ ζ ∈ P, (h (E ζ)).domLt (h (E ζStar))) := (rfl)

@[simp, grind =]
theorem isNonDominatedSolution_iff {V : Type*} {P : Set V} {E : V → V}
    {h : V → NonemptyInterval ℝ} {ζStar : V} :
    IsNonDominatedSolution P E h ζStar ↔
      ζStar ∈ P ∧ ¬ ∃ ζ ∈ P, (h (E ζ)).domLt (h (E ζStar)) := Iff.rfl

/-- KKT sufficiency for interval-valued optimization in arbitrary Euclidean dimension `n` with `m`
strongly `E`-invex constraints: if `h` is `SLUℰI` on `S`, `h` is weakly differentiable at
`E ζStar`, each `g i` (`i : Fin m`) is strongly `E`-invex on `S`, and `ζStar` satisfies primal
feasibility, KKT stationarity, and complementary slackness with multipliers `v i ≥ 0`, then `ζStar`
is non-dominated. -/
theorem isNonDominatedSolution_of_kkt {n m : ℕ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ζStar : EuclideanSpace ℝ (Fin n)}
    (hh : IsSLUEInvexOn E Ψ S h)
    (hw : NonemptyInterval.IsWeaklyDifferentiableAt h (E ζStar))
    (hg : ∀ i : Fin m, IsStronglyEInvexFunOn E Ψ S (g i))
    (hζStar : ζStar ∈ ivopFeasibleSet S E g)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hkktL : gradient (fun x ↦ (h x).fst) (E ζStar) +
      ∑ i, v i • gradient (g i) (E ζStar) = 0)
    (hkktU : gradient (fun x ↦ (h x).snd) (E ζStar) +
      ∑ i, v i • gradient (g i) (E ζStar) = 0)
    (hcomp : ∑ i, v i * g i (E ζStar) = 0) :
    IsNonDominatedSolution (ivopFeasibleSet S E g) E h ζStar := by
  refine ⟨hζStar, ?_⟩
  rintro ⟨ζ, hζ, hlt⟩
  have hgradL := eq_neg_of_add_eq_zero_left hkktL
  have heq_grad : gradient (fun x ↦ (h x).fst) (E ζStar) =
      gradient (fun x ↦ (h x).snd) (E ζStar) := hgradL.trans (eq_neg_of_add_eq_zero_left hkktU).symm
  let ν : EuclideanSpace ℝ (Fin n) := Ψ ((0 : ℝ) • ζ + E ζ) ((0 : ℝ) • ζStar + E ζStar)
  have hgh_le := hh.apply_le hζ.1 hζStar.1 ⟨le_rfl, zero_le_one⟩
  rw [NonemptyInterval.ghInner_ghGradEuclidean_of_gradient_eq hw heq_grad ν] at hgh_le
  have hsum_le : ∑ i : Fin m, v i * inner ℝ ν (gradient (g i) (E ζStar)) ≤ 0 := by
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ by
      simpa only [mul_sub] using mul_le_mul_of_nonneg_left
        ((hg i).inner_gradient_le hζ.1 hζStar.1 ⟨le_rfl, zero_le_one⟩) (hv i)
    rw [Finset.sum_sub_distrib, hcomp, sub_zero] at hsum1
    exact hsum1.trans (Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hv i) (hζ.2 i))
  have hinner_nonneg : 0 ≤ inner ℝ ν (gradient (fun x ↦ (h x).fst) (E ζStar)) := by
    rw [hgradL, inner_neg_right, inner_sum, Finset.sum_congr rfl fun i _ ↦
      real_inner_smul_right _ _ _]; linarith
  have hzero_le : (0 : NonemptyInterval ℝ).domLe
      (NonemptyInterval.pure (inner ℝ ν (gradient (fun x ↦ (h x).fst) (E ζStar)))) := by
    rw [← NonemptyInterval.pure_zero, NonemptyInterval.pure_domLe_pure]; exact hinner_nonneg
  exact hlt.2 (NonemptyInterval.domLe_antisymm hlt.1
    ((NonemptyInterval.zero_domLe_ghSub_iff _ _).mp (NonemptyInterval.domLe_trans hzero_le hgh_le)))

/-- Square-system specialization (`m = n`) of KKT sufficiency. -/
theorem theorem4_3_kkt_sq {n : ℕ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {ζStar : EuclideanSpace ℝ (Fin n)}
    (hh : IsSLUEInvexOn E Ψ S h)
    (hw : NonemptyInterval.IsWeaklyDifferentiableAt h (E ζStar))
    (hg : ∀ i : Fin n, IsStronglyEInvexFunOn E Ψ S (g i))
    (hζStar : ζStar ∈ ivopFeasibleSet S E g) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hkktL : gradient (fun x ↦ (h x).fst) (E ζStar) +
      ∑ i, v i • gradient (g i) (E ζStar) = 0)
    (hkktU : gradient (fun x ↦ (h x).snd) (E ζStar) +
      ∑ i, v i • gradient (g i) (E ζStar) = 0)
    (hcomp : ∑ i, v i * g i (E ζStar) = 0) :
    IsNonDominatedSolution (ivopFeasibleSet S E g) E h ζStar :=
  isNonDominatedSolution_of_kkt hh hw hg hζStar v hv hkktL hkktU hcomp

private lemma fin1_inner_opt (a b : ℝ) :
    inner ℝ (!₂[a] : EuclideanSpace ℝ (Fin 1)) (!₂[b]) = a * b := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]

private lemma hasGradientAt_fin1_apply_opt {f : ℝ → ℝ} {c x : ℝ} (hf : HasDerivAt f c x) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0)) (!₂[c]) (!₂[x]) := by
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  have hf' : HasDerivAt f c ((!₂[x] : EuclideanSpace ℝ (Fin 1)) 0) := by simpa using hf
  convert hf'.comp_hasFDerivAt (!₂[x])
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := !₂[x])) using 1
  · ext v; rfl
  · ext v; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp [smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, mul_comm]

private lemma hasGradientAt_fin1_sub_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 - c) (!₂[1]) x := by
  rw [show x = !₂[x 0] from by ext i; fin_cases i; rfl]
  exact hasGradientAt_fin1_apply_opt ((hasDerivAt_id (x 0)).sub_const c)

private lemma gradient_ex3_5_log_two_eq_zero (a b : ℝ) (hab : a - b / 2 = 0)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hf : ∀ z : EuclideanSpace ℝ (Fin 1), 0 < z 0 → f z = a * z 0 - b * Real.log (z 0)) :
    gradient f (!₂[2]) = 0 := by
  have hnhds : ∀ᶠ z in nhds (!₂[2] : EuclideanSpace ℝ (Fin 1)), 0 < z 0 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).mem_nhds
      (by simp)
  have hd : HasDerivAt (fun t : ℝ ↦ a * t - b * Real.log t) 0 2 :=
    (((hasDerivAt_id (2 : ℝ)).const_mul a).sub
      ((Real.hasDerivAt_log (by norm_num : (2 : ℝ) ≠ 0)).const_mul b)).congr_deriv (by linarith)
  have hg0' : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * z 0 - b * Real.log (z 0))
      0 (!₂[2]) := by
    simpa only [show (!₂[(0 : ℝ)] : EuclideanSpace ℝ (Fin 1)) = 0 by ext i; simp] using
      hasGradientAt_fin1_apply_opt hd
  exact (hg0'.congr_of_eventuallyEq (by filter_upwards [hnhds] with z hz; exact hf z hz)).gradient

/-- Constraint functions for the logarithmic optimization example: `g₀(x) = x₀ - 4` and
`g₁(x) = x₀ - 16`. -/
def ex4_1Constraints : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun x ↦ x 0 - 4, fun x ↦ x 0 - 16]

theorem ex4_1Constraints_def :
    ex4_1Constraints = ![fun x ↦ x 0 - 4, fun x ↦ x 0 - 16] := (rfl)

@[simp] theorem ex4_1Constraints_zero (x : EuclideanSpace ℝ (Fin 1)) :
    ex4_1Constraints 0 x = x 0 - 4 := by rw [ex4_1Constraints_def]; rfl

@[simp] theorem ex4_1Constraints_one (x : EuclideanSpace ℝ (Fin 1)) :
    ex4_1Constraints 1 x = x 0 - 16 := by rw [ex4_1Constraints_def]; rfl

/-- Characterization of the feasible set for the logarithmic optimization example on `[ln 2, ∞)`
with `E x = !₂[exp (x 0)]` as `[ln 2, ln 4]`. -/
theorem ex4_1_feasibleSet_eq :
    ivopFeasibleSet {x : EuclideanSpace ℝ (Fin 1) | Real.log 2 ≤ x 0}
        (fun x ↦ !₂[Real.exp (x 0)]) ex4_1Constraints =
      {x : EuclideanSpace ℝ (Fin 1) | Real.log 2 ≤ x 0 ∧ x 0 ≤ Real.log 4} := by
  ext x; simp only [mem_ivopFeasibleSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx2, hg⟩ ↦ ?_, fun ⟨hx2, hx4⟩ ↦ ?_⟩
  · have h0 := hg 0; simp only [ex4_1Constraints_zero, Matrix.cons_val_zero] at h0
    exact ⟨hx2, (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith)⟩
  · have hexp4 : Real.exp (x 0) ≤ 4 := (Real.le_log_iff_exp_le (by norm_num)).mp hx4
    refine ⟨hx2, fun i ↦ ?_⟩
    fin_cases i <;> [change ex4_1Constraints 0 (!₂[Real.exp (x 0)]) ≤ 0;
      change ex4_1Constraints 1 (!₂[Real.exp (x 0)]) ≤ 0] <;> simp <;> linarith

/-- Counterexample showing that literal constant `Ψ _ _ = !₂[-1]` in the logarithmic optimization
example violates both `IsSLUEInvexOn` on `ex3_5Obj` and `IsStronglyEInvexFunOn` on
`ex4_1Constraints 0`. -/
theorem example4_1_psi_neg_one_fails_hypotheses :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | Real.log 2 ≤ x 0}
    let E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ !₂[Real.exp (x 0)]
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ !₂[-1]
    ¬ IsSLUEInvexOn E Ψ S ex3_5Obj ∧ ¬ IsStronglyEInvexFunOn E Ψ S (ex4_1Constraints 0) := by
  intro S E Ψ
  refine ⟨example3_5_psi_neg_one_counterexample.2, fun hg ↦ ?_⟩
  let ζ : EuclideanSpace ℝ (Fin 1) := !₂[Real.log 2]
  let δ : EuclideanSpace ℝ (Fin 1) := !₂[Real.log 4]
  have hδ : δ ∈ S := by
    simpa only [S, δ, Set.mem_ofPred_eq, Matrix.cons_val_zero] using
      Real.log_le_log (by norm_num) (by norm_num)
  have hgrad : gradient (ex4_1Constraints 0) (E δ) = !₂[1] := by
    rw [show ex4_1Constraints 0 = fun z ↦ z 0 - 4 from funext ex4_1Constraints_zero]
    exact (hasGradientAt_fin1_sub_const 4 (E δ)).gradient
  have hineq := hg.inner_gradient_le (by simp [S, ζ] : ζ ∈ S) hδ ⟨le_rfl, zero_le_one⟩
  dsimp [Ψ] at hineq; rw [hgrad, fin1_inner_opt] at hineq
  have hEζ : Real.exp (ζ 0) = 2 := by simp [ζ, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hEδ : Real.exp (δ 0) = 4 := by simp [δ, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  simp only [ex4_1Constraints_zero, E, Matrix.cons_val_zero, hEζ, hEδ] at hineq; norm_num at hineq

/-- Repaired logarithmic verification: with `Ψ u v = !₂[min 0 (u 0 - v 0)]`, all hypotheses of
`isNonDominatedSolution_of_kkt` hold at `ζStar = !₂[Real.log 2]` with `v = 0`, establishing
that `!₂[Real.log 2]` is non-dominated. -/
theorem example4_1_repaired_kkt_nonDominated :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | Real.log 2 ≤ x 0}
    let E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ !₂[Real.exp (x 0)]
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun u v ↦ !₂[min 0 (u 0 - v 0)]
    let ζStar : EuclideanSpace ℝ (Fin 1) := !₂[Real.log 2]
    let v : Fin 2 → ℝ := 0
    IsSLUEInvexOn E Ψ S ex3_5Obj ∧
      NonemptyInterval.IsWeaklyDifferentiableAt ex3_5Obj (E ζStar) ∧
      (∀ i : Fin 2, IsStronglyEInvexFunOn E Ψ S (ex4_1Constraints i)) ∧
      ζStar ∈ ivopFeasibleSet S E ex4_1Constraints ∧
      (∀ i, 0 ≤ v i) ∧
      (gradient (fun x ↦ (ex3_5Obj x).fst) (E ζStar) +
        ∑ i, v i • gradient (ex4_1Constraints i) (E ζStar) = 0) ∧
      (gradient (fun x ↦ (ex3_5Obj x).snd) (E ζStar) +
        ∑ i, v i • gradient (ex4_1Constraints i) (E ζStar) = 0) ∧
      (∑ i, v i * ex4_1Constraints i (E ζStar) = 0) ∧
      IsNonDominatedSolution (ivopFeasibleSet S E ex4_1Constraints) E ex3_5Obj ζStar := by
  intro S E Ψ ζStar v
  have hS := example3_5_repaired_isWeaklySEInvexOn.isStronglyEInvexSet
  have hh := example3_5_repaired_isSLUEInvexOn
  have hζStar_S : ζStar ∈ S := by simp [S, ζStar]
  have hw := example3_5_repaired_isWeaklySEInvexOn.isWeaklyDifferentiableAt hζStar_S
  have hlin : ∀ c : ℝ, IsStronglyEInvexFunOn E Ψ S (fun z ↦ z 0 - c) := fun c ↦
    isStronglyEInvexFunOn_iff.mpr ⟨hS,
      fun ζ _ ↦ (hasGradientAt_fin1_sub_const c (E ζ)).differentiableAt,
      fun ζ _ δ _ α ⟨hα0, _⟩ ↦ by
        rw [(hasGradientAt_fin1_sub_const c (E δ)).gradient]; dsimp [Ψ, E]
        rw [fin1_inner_opt, mul_one]
        rcases le_total (Real.exp (ζ 0)) (Real.exp (δ 0)) with hexp | hexp
        · nlinarith [min_le_right (0 : ℝ) ((α * ζ 0 + Real.exp (ζ 0)) - (α * δ 0 + Real.exp (δ 0))),
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mp hexp) hα0]
        · exact (min_le_left _ _).trans (by linarith)⟩
  have hg : ∀ i : Fin 2, IsStronglyEInvexFunOn E Ψ S (ex4_1Constraints i) := fun i ↦ by
    fin_cases i
    · exact (funext ex4_1Constraints_zero).symm ▸ hlin 4
    · exact (funext ex4_1Constraints_one).symm ▸ hlin 16
  have hEζStar : E ζStar = !₂[2] := by
    ext i; fin_cases i; dsimp [E, ζStar]; simp [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hζStar_feas : ζStar ∈ ivopFeasibleSet S E ex4_1Constraints := by
    refine ⟨hζStar_S, fun i ↦ ?_⟩
    fin_cases i <;> [change ex4_1Constraints 0 (E ζStar) ≤ 0;
      change ex4_1Constraints 1 (E ζStar) ≤ 0] <;> rw [hEζStar] <;> simp <;> norm_num
  have hkktL : gradient (fun x ↦ (ex3_5Obj x).fst) (E ζStar) +
      ∑ i, v i • gradient (ex4_1Constraints i) (E ζStar) = 0 := by
    rw [hEζStar, gradient_ex3_5_log_two_eq_zero 4 8 (by norm_num) _
      fun _ hz ↦ ex3_5Obj_fst_of_pos hz]; simp [v]
  have hkktU : gradient (fun x ↦ (ex3_5Obj x).snd) (E ζStar) +
      ∑ i, v i • gradient (ex4_1Constraints i) (E ζStar) = 0 := by
    rw [hEζStar, gradient_ex3_5_log_two_eq_zero 8 16 (by norm_num) _
      fun _ hz ↦ ex3_5Obj_snd_of_pos hz]; simp [v]
  exact ⟨hh, hw, hg, hζStar_feas, fun _ ↦ le_rfl, hkktL, hkktU, by simp [v],
    isNonDominatedSolution_of_kkt hh hw hg hζStar_feas v (fun _ ↦ le_rfl) hkktL hkktU (by simp [v])⟩

/-- Direct dominance verification: at every feasible point `ζ`, `ex3_5Obj (!₂[exp (Real.log 2)])`
LU-dominates `ex3_5Obj (!₂[exp (ζ 0)])`, and hence `!₂[Real.log 2]` is a non-dominated
solution. -/
theorem example4_1_direct_nonDominated :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | Real.log 2 ≤ x 0}
    let E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ !₂[Real.exp (x 0)]
    (∀ ζ ∈ ivopFeasibleSet S E ex4_1Constraints,
      (ex3_5Obj (!₂[Real.exp (Real.log 2)])).domLe (ex3_5Obj (!₂[Real.exp (ζ 0)]))) ∧
    IsNonDominatedSolution (ivopFeasibleSet S E ex4_1Constraints) E ex3_5Obj !₂[Real.log 2] := by
  intro S E
  have hdom : ∀ ζ ∈ ivopFeasibleSet S E ex4_1Constraints,
      (ex3_5Obj (!₂[Real.exp (Real.log 2)])).domLe (ex3_5Obj (!₂[Real.exp (ζ 0)])) := fun ζ _ ↦ by
    have hpos : ∀ t : ℝ, (0 : ℝ) < (!₂[Real.exp t] : EuclideanSpace ℝ (Fin 1)) 0 := fun _ ↦ by
      simp [Real.exp_pos]
    rw [NonemptyInterval.domLe_iff, ex3_5Obj_fst_of_pos (hpos _), ex3_5Obj_fst_of_pos (hpos _),
      ex3_5Obj_snd_of_pos (hpos _), ex3_5Obj_snd_of_pos (hpos _)]
    simp only [Matrix.cons_val_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hlog := Real.log_le_sub_one_of_pos
      (div_pos (Real.exp_pos (ζ 0)) (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_div (Real.exp_pos (ζ 0)).ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlog
    constructor <;> linarith
  have hfeas : (!₂[Real.log 2] : EuclideanSpace ℝ (Fin 1)) ∈
      ivopFeasibleSet S E ex4_1Constraints := by
    refine ⟨by simp [S], fun i ↦ ?_⟩
    fin_cases i <;> [change ex4_1Constraints 0 (E !₂[Real.log 2]) ≤ 0;
      change ex4_1Constraints 1 (E !₂[Real.log 2]) ≤ 0] <;>
      simp [E, Real.exp_log (by norm_num : (0 : ℝ) < 2)] <;> norm_num
  exact ⟨hdom, hfeas, fun ⟨ζ, hζ, hlt⟩ ↦ hlt.2 (NonemptyInterval.domLe_antisymm hlt.1 (by
    simpa only [E, Matrix.cons_val_zero] using hdom ζ hζ))⟩

end IVOPAndKKT

end Papers.arxiv_2602_23704
