module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghong Yao, Lateef O. Jolaoso, Yekini
   Shehu, Jen-Chih Yao, "Primal Methods for Constrained Variational Inequalities: Optimal Rates,
   Feasibility Trade-offs, and Lower Bounds", arXiv:2609.32981,
   https://arxiv.org/abs/2609.32981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

import PaperLib.Optimization.GameTheory.CoerciveInequality
import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Preliminaries for Primal Methods on Constrained Variational Inequalities

This module formalizes Section 2 (`\label{sec:prelim}`) of
*Primal Methods for Constrained Variational Inequalities: Optimal Rates, Feasibility Trade-offs,
and Lower Bounds* (`arXiv:2609.32981`, compiled source `main_5.tex`).

## Main declarations

* `feasibleSet`, `AssumpF`, `AssumpG`, `AssumpLICQ`, `IsWeakEpsSol`:
  feasible set, operator boundedness/monotonicity/continuity (with maximal monotonicity bridge),
  convexity, smoothness, Lipschitzness, and boundary strong convexity of constraints, uniform active
  constraint independence, and weak $\epsilon$-solutions.
* `activeSet`, `velocityPolytope`, `augVelocityPolytope`, `IsExactQP`, `IsApproxQP`:
  local linearized velocity polytopes, norm-safeguarded polytopes, and exact/approximate QP
  oracles, together with KKT existence/uniqueness via `Optimization.exists_isQPKKT_of_posDef`.
* `lem_velocity`, `approxQP_norm_sub_exactQP_sq_le`, `approxQP_vi_ineq`:
  uniform velocity norm bounds and variational inequality optimality transfer bounds.
* `smoothedBallG`, `smoothedBallGradG`, `unitDiskStrongWitness`:
  canonical smooth convex ball constraint $\sqrt{1 + \lVert x\rVert^2} - \sqrt{2}$ with global
  `1`-Lipschitz gradient, global `1`-Lipschitzness, uniform strong convexity on open balls, and
  non-degenerate 2D benchmark witness.
* `lem_proj_inactive_repaired`:
  repaired eventual projection inactivity bound under the exterior variational inequality condition
  $0 \le \langle F(x^*), x - x^* \rangle$ on the safeguard ball $B(0, R)$.

## Source correspondence

Anchored to `main_5.tex`, Section `\label{sec:prelim}`:

* `\label{ass:F}`: `AssumpF`, `AssumpF.isMaximalMonotone`.
* `\label{ass:g}`: `AssumpG`, `AssumpG.grad_norm_le`.
* `\label{ass:licq}`: `AssumpLICQ`.
* `\label{eq:QP}`, `\label{lem:velocity}`: `velocityPolytope`, `augVelocityPolytope`, `IsExactQP`,
  `IsApproxQP`, `exists_exactQP_kkt`, `lem_velocity`, `approxQP_vi_ineq`.
* `\label{lem:proj_inactive}`: `lem_proj_inactive_repaired`.

## Formalization Notes

* `\label{lem:proj_inactive}` omits the hypothesis $0 \le \langle F(x^*), x - x^* \rangle$ for
  points $x$ in the safeguard ball $B(0, R) \setminus \mathcal{C}$. Adding this exterior variational
  inequality condition repairs the bound (`lem_proj_inactive_repaired`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_32981

/-! ### Feasible Set, Standing Assumptions, and Weak Solutions -/

section Assumptions

variable {d m : ℕ}

/-- Feasible set $\mathcal{C} = \{x \in \mathbb{R}^d \mid \forall i,\, g_i(x) \le 0\}$ defined by
a finite family of functional constraints. -/
def feasibleSet (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, g i x ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    feasibleSet g = {x | ∀ i, g i x ≤ 0} := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ feasibleSet g ↔ ∀ i, g i x ≤ 0 := Iff.rfl

/-- `feasibleSet g` is convex when every constraint `g i` is globally convex. -/
theorem convex_feasibleSet {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i)) : Convex ℝ (feasibleSet g) := fun x hx y hy a b ha hb
      hab i ↦ by
  have hconv := (hg i).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
    (mul_le_mul_of_nonneg_left (hy i) hb) |>.trans (by rw [mul_zero, mul_zero, add_zero]))

/-- `feasibleSet g` is closed when every constraint `g i` is continuous. -/
theorem isClosed_feasibleSet {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ i, Continuous (g i)) : IsClosed (feasibleSet g) := by
  rw [show feasibleSet g = ⋂ i : Fin m, {x | g i x ≤ 0} by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_le (hg i) continuous_const

/-- `feasibleSet g` is compact when every `g i` is continuous and `feasibleSet g` lies inside a
closed ball. -/
theorem isCompact_feasibleSet {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {D : ℝ}
    (hg : ∀ i, Continuous (g i)) (hsub : feasibleSet g ⊆ Metric.closedBall 0 D) :
    IsCompact (feasibleSet g) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) D).of_isClosed_subset
    (isClosed_feasibleSet hg) hsub

/-- Standing assumption on the variational inequality operator `F`: `0 ≤ LF`, `F` is monotone and
continuous on `Set.univ`, and `‖F x‖ ≤ LF` for all `x ∈ Metric.closedBall 0 R`. -/
def AssumpF (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R LF : ℝ) : Prop :=
  0 ≤ LF ∧ GameTheory.IsMonotoneOperatorOn Set.univ F ∧ Continuous F ∧
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖F x‖ ≤ LF

/-- Definitional unfolding of `AssumpF`. -/
theorem assumpF_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R LF : ℝ) :
    AssumpF F R LF =
      (0 ≤ LF ∧ GameTheory.IsMonotoneOperatorOn Set.univ F ∧ Continuous F ∧
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖F x‖ ≤ LF) := rfl

/-- Characterization of `AssumpF`. -/
@[simp, grind =]
theorem assumpF_iff {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {R LF : ℝ} :
    AssumpF F R LF ↔
      0 ≤ LF ∧ GameTheory.IsMonotoneOperatorOn Set.univ F ∧ Continuous F ∧
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖F x‖ ≤ LF := Iff.rfl

namespace AssumpF
variable {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {R LF : ℝ}

/-- Nonnegativity of the norm bound `LF`. -/
theorem nonneg (h : AssumpF F R LF) : 0 ≤ LF := h.1
/-- Global monotonicity of `F` on `Set.univ`. -/
theorem monotone (h : AssumpF F R LF) : GameTheory.IsMonotoneOperatorOn Set.univ F := h.2.1
/-- Global continuity of `F`. -/
theorem continuous (h : AssumpF F R LF) : Continuous F := h.2.2.1
/-- Operator norm bound on `Metric.closedBall 0 R`. -/
theorem norm_le (h : AssumpF F R LF) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall 0 R) : ‖F x‖ ≤ LF := h.2.2.2 x hx

/-- Monotonicity of `AssumpF` under shrinking the ball radius `R₁ ≤ R₂`. -/
theorem mono_radius {R₁ R₂ : ℝ} (h : AssumpF F R₂ LF) (hR : R₁ ≤ R₂) : AssumpF F R₁ LF :=
  ⟨h.nonneg, h.monotone, h.continuous,
    fun _ hx ↦ h.norm_le (Metric.closedBall_subset_closedBall hR hx)⟩

/-- Monotonicity of `AssumpF` under enlarging the norm bound `LF ≤ LF'`. -/
theorem mono_bound {LF' : ℝ} (h : AssumpF F R LF) (hL : LF ≤ LF') : AssumpF F R LF' :=
  ⟨h.nonneg.trans hL, h.monotone, h.continuous, fun _ hx ↦ (h.norm_le hx).trans hL⟩

/-- A continuous globally monotone operator `F` lifts to a maximally monotone set-valued
operator `MonotoneOperator.ofFun F`. -/
theorem isMaximalMonotone (h : AssumpF F R LF) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun F) :=
  MonotoneOperator.isMaximalMonotone_ofFun_of_continuous
    (fun x y ↦ h.monotone x (mem_univ x) y (mem_univ y)) h.continuous

/-- Minty equivalence between strong and weak variational inequality solutions on any convex set
`K` under `AssumpF`. -/
theorem minty_iff (h : AssumpF F R LF) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K)
    {x : EuclideanSpace ℝ (Fin d)} :
    GameTheory.IsVariationalInequalitySol K F x ↔
      x ∈ K ∧ ∀ y ∈ K, 0 ≤ ⟪F y, y - x⟫_ℝ :=
  GameTheory.isVariationalInequalitySol_iff_minty hK
    (fun a _ b _ ↦ h.monotone a (mem_univ a) b (mem_univ b)) h.continuous.continuousOn

end AssumpF

/-- Standing assumption on convex functional constraints `g` with gradients `gradG`:
positivity of domain radius `D`, nonnegativity of `Lg, lg`, global convexity, `lg`-Lipschitz
gradients, `Lg`-Lipschitz values, nonempty bounded feasible set inside `Metric.closedBall 0 D`, and
strong convexity of at least one constraint `g iStar` on an open neighborhood of the boundary
`frontier (feasibleSet g)`. -/
def AssumpG (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D Lg lg : ℝ) : Prop :=
  0 < D ∧ 0 ≤ Lg ∧ 0 ≤ lg ∧
    (∀ i, ConvexOn ℝ Set.univ (g i)) ∧
    (∀ i, TauCeti.HasLipschitzGrad lg (g i) (gradG i)) ∧
    (∀ i x y, |g i x - g i y| ≤ Lg * ‖x - y‖) ∧
    (feasibleSet g).Nonempty ∧
    (feasibleSet g ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D) ∧
    ∃ iStar : Fin m, ∃ l0 > 0, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ frontier (feasibleSet g) ⊆ U ∧ StrongConvexOn U l0 (g iStar)

/-- Definitional unfolding of `AssumpG`. -/
theorem assumpG_def (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (D Lg lg : ℝ) :
    AssumpG g gradG D Lg lg =
      (0 < D ∧ 0 ≤ Lg ∧ 0 ≤ lg ∧
        (∀ i, ConvexOn ℝ Set.univ (g i)) ∧
        (∀ i, TauCeti.HasLipschitzGrad lg (g i) (gradG i)) ∧
        (∀ i x y, |g i x - g i y| ≤ Lg * ‖x - y‖) ∧
        (feasibleSet g).Nonempty ∧
        (feasibleSet g ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D) ∧
        ∃ iStar : Fin m, ∃ l0 > 0, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
          IsOpen U ∧ frontier (feasibleSet g) ⊆ U ∧ StrongConvexOn U l0 (g iStar)) := rfl

/-- Characterization of `AssumpG`. -/
@[simp, grind =]
theorem assumpG_iff {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {D Lg lg : ℝ} :
    AssumpG g gradG D Lg lg ↔
      0 < D ∧ 0 ≤ Lg ∧ 0 ≤ lg ∧
        (∀ i, ConvexOn ℝ Set.univ (g i)) ∧
        (∀ i, TauCeti.HasLipschitzGrad lg (g i) (gradG i)) ∧
        (∀ i x y, |g i x - g i y| ≤ Lg * ‖x - y‖) ∧
        (feasibleSet g).Nonempty ∧
        (feasibleSet g ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D) ∧
        ∃ iStar : Fin m, ∃ l0 > 0, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
          IsOpen U ∧ frontier (feasibleSet g) ⊆ U ∧ StrongConvexOn U l0 (g iStar) := Iff.rfl

namespace AssumpG
variable {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {D Lg lg : ℝ}

/-- Strict positivity of domain radius `D`. -/
theorem D_pos (h : AssumpG g gradG D Lg lg) : 0 < D := h.1
/-- Nonnegativity of Lipschitz constant `Lg`. -/
theorem Lg_nonneg (h : AssumpG g gradG D Lg lg) : 0 ≤ Lg := h.2.1
/-- Nonnegativity of gradient smoothness constant `lg`. -/
theorem lg_nonneg (h : AssumpG g gradG D Lg lg) : 0 ≤ lg := h.2.2.1
/-- Global convexity of each constraint `g i`. -/
theorem convex (h : AssumpG g gradG D Lg lg) (i : Fin m) : ConvexOn ℝ Set.univ (g i) :=
  h.2.2.2.1 i
/-- Global `lg`-smoothness of each constraint `g i` with gradient `gradG i`. -/
theorem smooth (h : AssumpG g gradG D Lg lg) (i : Fin m) :
    TauCeti.HasLipschitzGrad lg (g i) (gradG i) := h.2.2.2.2.1 i
/-- Global `Lg`-Lipschitz continuity of each constraint `g i`. -/
theorem lipschitz (h : AssumpG g gradG D Lg lg) (i : Fin m)
    (x y : EuclideanSpace ℝ (Fin d)) : |g i x - g i y| ≤ Lg * ‖x - y‖ := h.2.2.2.2.2.1 i x y
/-- Nonemptiness of `feasibleSet g`. -/
theorem nonempty (h : AssumpG g gradG D Lg lg) : (feasibleSet g).Nonempty := h.2.2.2.2.2.2.1
/-- Containment `feasibleSet g ⊆ Metric.closedBall 0 D`. -/
theorem subset_closedBall (h : AssumpG g gradG D Lg lg) :
    feasibleSet g ⊆ Metric.closedBall 0 D := h.2.2.2.2.2.2.2.1
/-- Every feasible point has Euclidean norm at most `D`. -/
theorem norm_le_D (h : AssumpG g gradG D Lg lg) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ feasibleSet g) : ‖x‖ ≤ D := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using h.subset_closedBall hx
/-- Convexity of `feasibleSet g`. -/
theorem convex_feasibleSet (h : AssumpG g gradG D Lg lg) : Convex ℝ (feasibleSet g) :=
  Papers.arxiv_2609_32981.convex_feasibleSet h.convex
/-- Continuity of each constraint `g i`. -/
theorem continuous (h : AssumpG g gradG D Lg lg) (i : Fin m) : Continuous (g i) :=
  (h.smooth i).continuous
/-- Closedness of `feasibleSet g`. -/
theorem isClosed_feasibleSet (h : AssumpG g gradG D Lg lg) : IsClosed (feasibleSet g) :=
  Papers.arxiv_2609_32981.isClosed_feasibleSet h.continuous
/-- Compactness of `feasibleSet g`. -/
theorem isCompact_feasibleSet (h : AssumpG g gradG D Lg lg) : IsCompact (feasibleSet g) :=
  Papers.arxiv_2609_32981.isCompact_feasibleSet h.continuous h.subset_closedBall

/-- Global `Lg`-Lipschitz continuity implies `‖gradG i x‖ ≤ Lg` everywhere. -/
theorem grad_norm_le (h : AssumpG g gradG D Lg lg) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) : ‖gradG i x‖ ≤ Lg := by
  set u := gradG i x
  by_cases hu : u = 0
  · simp [hu, h.Lg_nonneg]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let φ : ℝ → ℝ := fun t ↦ g i (x + t • u)
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hf0 : HasFDerivAt (g i) (innerSL ℝ u) (x + (0 : ℝ) • u) := by
      simpa only [zero_smul, add_zero] using (h.smooth i).hasFDerivAt x
    have hd : HasDerivAt φ (‖u‖ ^ 2) 0 := by
      simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using
        hf0.comp_hasDerivAt (0 : ℝ) hpath
    have hslope_tend : Tendsto (slope φ 0) (𝓝[>] (0 : ℝ)) (𝓝 (‖u‖ ^ 2)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).mono_left <|
        nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), slope φ 0 t ≤ Lg * ‖u‖ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hlip := h.lipschitz i (x + t • u) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
      have hdiv : (g i (x + t • u) - g i x) / t ≤ Lg * ‖u‖ := by
        rw [div_le_iff₀ ht]
        have habs := (abs_le.mp hlip).2
        linarith
      simpa [slope_def_field, φ, sub_zero, zero_smul, add_zero] using hdiv
    have hsq : ‖u‖ ^ 2 ≤ Lg * ‖u‖ := le_of_tendsto hslope_tend hbound
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hu_pos

end AssumpG

/-- Uniform linear independence constraint qualification (LICQ): there exists `sigma0 > 0` such
that on `Metric.closedBall 0 R`, every active subset `I ⊆ {i | 0 ≤ g i x}` satisfies the singular
value lower bound `sigma0 ^ 2 * (∑ i, u i ^ 2) ≤ ‖∑ i, u i • gradG i.1 x‖ ^ 2`. -/
def AssumpLICQ (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (R sigma0 : ℝ) : Prop :=
  0 < sigma0 ∧
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ I : Finset (Fin m), (∀ i ∈ I, 0 ≤ g i x) →
        ∀ u : {i // i ∈ I} → ℝ,
          sigma0 ^ 2 * (∑ i, u i ^ 2) ≤ ‖∑ i, u i • gradG i.1 x‖ ^ 2

/-- Definitional unfolding of `AssumpLICQ`. -/
theorem assumpLICQ_def (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R sigma0 : ℝ) :
    AssumpLICQ g gradG R sigma0 =
      (0 < sigma0 ∧
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ∀ I : Finset (Fin m), (∀ i ∈ I, 0 ≤ g i x) →
            ∀ u : {i // i ∈ I} → ℝ,
              sigma0 ^ 2 * (∑ i, u i ^ 2) ≤ ‖∑ i, u i • gradG i.1 x‖ ^ 2) := rfl

/-- Characterization of `AssumpLICQ`. -/
@[simp, grind =]
theorem assumpLICQ_iff {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {R sigma0 : ℝ} :
    AssumpLICQ g gradG R sigma0 ↔
      0 < sigma0 ∧
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ∀ I : Finset (Fin m), (∀ i ∈ I, 0 ≤ g i x) →
            ∀ u : {i // i ∈ I} → ℝ,
              sigma0 ^ 2 * (∑ i, u i ^ 2) ≤ ‖∑ i, u i • gradG i.1 x‖ ^ 2 := Iff.rfl

namespace AssumpLICQ
variable {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {R sigma0 : ℝ}

/-- Positivity of singular-value lower bound `sigma0`. -/
theorem sigma0_pos (h : AssumpLICQ g gradG R sigma0) : 0 < sigma0 := h.1
/-- Gram/singular-value lower bound for any active constraint subset at `x ∈ closedBall 0 R`. -/
theorem singular_lower (h : AssumpLICQ g gradG R sigma0) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall 0 R) {I : Finset (Fin m)} (hI : ∀ i ∈ I, 0 ≤ g i x)
    (u : {i // i ∈ I} → ℝ) :
    sigma0 ^ 2 * (∑ i, u i ^ 2) ≤ ‖∑ i, u i • gradG i.1 x‖ ^ 2 := h.2 x hx I hI u

/-- Monotonicity of `AssumpLICQ` under shrinking the ball radius `R₁ ≤ R₂`. -/
theorem mono_radius {R₁ R₂ : ℝ} (h : AssumpLICQ g gradG R₂ sigma0) (hR : R₁ ≤ R₂) :
    AssumpLICQ g gradG R₁ sigma0 :=
  ⟨h.sigma0_pos, fun _ hx _ hI u ↦
    h.singular_lower (Metric.closedBall_subset_closedBall hR hx) hI u⟩

end AssumpLICQ

/-- Weak $\epsilon$-solution to the constrained variational inequality:
`⟪F x, xHat - x⟫_ℝ ≤ eps` for all `x ∈ feasibleSet g` and `g i xHat ≤ eps` for all `i`. -/
def IsWeakEpsSol (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (eps : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ x ∈ feasibleSet g, ⟪F x, xHat - x⟫_ℝ ≤ eps) ∧ ∀ i, g i xHat ≤ eps

/-- Definitional unfolding of `IsWeakEpsSol`. -/
theorem isWeakEpsSol_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (eps : ℝ) (xHat : EuclideanSpace ℝ (Fin d)) :
    IsWeakEpsSol F g eps xHat =
      ((∀ x ∈ feasibleSet g, ⟪F x, xHat - x⟫_ℝ ≤ eps) ∧ ∀ i, g i xHat ≤ eps) := rfl

/-- Characterization of `IsWeakEpsSol`. -/
@[simp, grind =]
theorem isWeakEpsSol_iff {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {eps : ℝ}
    {xHat : EuclideanSpace ℝ (Fin d)} :
    IsWeakEpsSol F g eps xHat ↔
      (∀ x ∈ feasibleSet g, ⟪F x, xHat - x⟫_ℝ ≤ eps) ∧ ∀ i, g i xHat ≤ eps := Iff.rfl

end Assumptions

private lemma inner_toLp_eq_dotProduct {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (p : Fin d → ℝ) :
    ⟪u, WithLp.toLp 2 p⟫_ℝ = u.ofLp ⬝ᵥ p := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma norm_sq_toLp_add_eq {d : ℕ} (p q : Fin d → ℝ) :
    ‖WithLp.toLp 2 p + WithLp.toLp 2 q‖ ^ 2 =
      2 * Optimization.qpObj (1 : Matrix (Fin d) (Fin d) ℝ) q p + q ⬝ᵥ q := by
  rw [Optimization.qpObj_def, Matrix.one_mulVec,
    ← inner_toLp_eq_dotProduct (WithLp.toLp 2 q) p,
    ← inner_toLp_eq_dotProduct (WithLp.toLp 2 p) p,
    ← inner_toLp_eq_dotProduct (WithLp.toLp 2 q) q,
    norm_add_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (WithLp.toLp 2 p) (WithLp.toLp 2 q)]
  ring

/-! ### Velocity Polytope, Norm Safeguard, KKT Conditions, and Velocity Bounds -/

section VelocityPolytope

variable {d m : ℕ}

/-- Active constraint index set at `x`: `{i | 0 ≤ g i x}`. -/
def activeSet (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (Fin m) := {i | 0 ≤ g i x}

/-- Definitional unfolding of `activeSet`. -/
theorem activeSet_def (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    activeSet g x = {i | 0 ≤ g i x} := rfl

/-- Membership characterization for `activeSet`. -/
@[simp, grind =]
theorem mem_activeSet_iff {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin m} : i ∈ activeSet g x ↔ 0 ≤ g i x := Iff.rfl

/-- Local linearized velocity polytope at `x` with boundary aggressiveness `alpha`:
`{v | ∀ i, 0 ≤ g i x → alpha * g i x + ⟪gradG i x, v⟫_ℝ ≤ 0}`. -/
def velocityPolytope (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ i, 0 ≤ g i x → alpha * g i x + ⟪gradG i x, v⟫_ℝ ≤ 0}

/-- Definitional unfolding of `velocityPolytope`. -/
theorem velocityPolytope_def (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    velocityPolytope g gradG alpha x =
      {v | ∀ i, 0 ≤ g i x → alpha * g i x + ⟪gradG i x, v⟫_ℝ ≤ 0} := rfl

/-- Membership characterization for `velocityPolytope`. -/
@[simp, grind =]
theorem mem_velocityPolytope_iff {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {alpha : ℝ} {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ velocityPolytope g gradG alpha x ↔
      ∀ i, 0 ≤ g i x → alpha * g i x + ⟪gradG i x, v⟫_ℝ ≤ 0 := Iff.rfl

/-- Convexity of `velocityPolytope`. -/
theorem convex_velocityPolytope (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (velocityPolytope g gradG alpha x) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab i hi
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hv₁ i hi) ha
  have h2 := mul_le_mul_of_nonneg_left (hv₂ i hi) hb
  have hcomb : alpha * g i x + (a * ⟪gradG i x, v₁⟫_ℝ + b * ⟪gradG i x, v₂⟫_ℝ) =
      a * (alpha * g i x + ⟪gradG i x, v₁⟫_ℝ) +
        b * (alpha * g i x + ⟪gradG i x, v₂⟫_ℝ) := by
    calc alpha * g i x + (a * ⟪gradG i x, v₁⟫_ℝ + b * ⟪gradG i x, v₂⟫_ℝ)
        = (a + b) * (alpha * g i x) + (a * ⟪gradG i x, v₁⟫_ℝ + b * ⟪gradG i x, v₂⟫_ℝ) := by
          rw [hab, one_mul]
      _ = a * (alpha * g i x + ⟪gradG i x, v₁⟫_ℝ) +
          b * (alpha * g i x + ⟪gradG i x, v₂⟫_ℝ) := by ring
  linarith

/-- Closedness of `velocityPolytope`. -/
theorem isClosed_velocityPolytope (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsClosed (velocityPolytope g gradG alpha x) := by
  have heq : velocityPolytope g gradG alpha x =
      ⋂ i : {i : Fin m // 0 ≤ g i x}, {v | alpha * g i.1 x + ⟪gradG i.1 x, v⟫_ℝ ≤ 0} := by
    ext v; simp [Subtype.forall]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le (continuous_const.add (continuous_const.inner continuous_id)) continuous_const

/-- For any feasible `z ∈ feasibleSet g` and `0 ≤ alpha`, the scaled direction
`alpha • (z - x)` belongs to `velocityPolytope g gradG alpha x`. -/
theorem smul_sub_mem_velocityPolytope {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (g i)) {x : EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ i, HasFDerivAt (g i) (innerSL ℝ (gradG i x)) x) {alpha : ℝ} (halpha : 0 ≤ alpha)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ feasibleSet g) :
    alpha • (z - x) ∈ velocityPolytope g gradG alpha x := by
  intro i _
  have hsupp := (hconv i).add_inner_le_of_hasFDerivAt (hderiv i) z
  have hle : g i x + ⟪gradG i x, z - x⟫_ℝ ≤ 0 := hsupp.trans (hz i)
  rw [real_inner_smul_right]; nlinarith

/-- Norm-safeguarded augmented velocity polytope:
`{v ∈ velocityPolytope g gradG alpha x | ‖v‖ ≤ V}`. -/
def augVelocityPolytope (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha V : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v ∈ velocityPolytope g gradG alpha x | ‖v‖ ≤ V}

/-- Definitional unfolding of `augVelocityPolytope`. -/
theorem augVelocityPolytope_def (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha V : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    augVelocityPolytope g gradG alpha V x =
      {v ∈ velocityPolytope g gradG alpha x | ‖v‖ ≤ V} := rfl

/-- Membership characterization for `augVelocityPolytope`. -/
@[simp, grind =]
theorem mem_augVelocityPolytope_iff {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {alpha V : ℝ} {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ augVelocityPolytope g gradG alpha V x ↔
      v ∈ velocityPolytope g gradG alpha x ∧ ‖v‖ ≤ V := Iff.rfl

/-- Convexity of `augVelocityPolytope`. -/
theorem convex_augVelocityPolytope (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha V : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (augVelocityPolytope g gradG alpha V x) :=
  (convex_velocityPolytope g gradG alpha x).inter <| by
    simpa [Metric.closedBall, dist_zero_right] using
      convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) V

/-- Closedness of `augVelocityPolytope`. -/
theorem isClosed_augVelocityPolytope (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha V : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsClosed (augVelocityPolytope g gradG alpha V x) :=
  (isClosed_velocityPolytope g gradG alpha x).inter <| by
    simpa [Metric.closedBall, dist_zero_right] using
      Metric.isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := V)

/-- Compactness of `augVelocityPolytope`. -/
theorem isCompact_augVelocityPolytope (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha V : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsCompact (augVelocityPolytope g gradG alpha V x) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) V).of_isClosed_subset
    (isClosed_augVelocityPolytope g gradG alpha V x) fun _ hv ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv.2

/-- For feasible `z` with `‖z - x‖ ≤ 2 * R` and `0 ≤ alpha`, `alpha • (z - x)` lies in
`augVelocityPolytope g gradG alpha V x` provided `2 * alpha * R ≤ V`. -/
theorem smul_sub_mem_augVelocityPolytope {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (g i)) {x : EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ i, HasFDerivAt (g i) (innerSL ℝ (gradG i x)) x)
    {alpha R V : ℝ} (halpha : 0 ≤ alpha) (hV : 2 * alpha * R ≤ V)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ feasibleSet g) (hdist : ‖z - x‖ ≤ 2 * R) :
    alpha • (z - x) ∈ augVelocityPolytope g gradG alpha V x := by
  refine ⟨smul_sub_mem_velocityPolytope hconv hderiv halpha hz, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg halpha]
  exact (mul_le_mul_of_nonneg_left hdist halpha).trans (by linarith)

/-- Exact QP minimizer predicate over `augVelocityPolytope g gradG alpha V x`. -/
def IsExactQP (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha V : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : Prop :=
  v ∈ augVelocityPolytope g gradG alpha V x ∧
    ∀ w ∈ augVelocityPolytope g gradG alpha V x, ‖v + F x‖ ^ 2 ≤ ‖w + F x‖ ^ 2

/-- Definitional unfolding of `IsExactQP`. -/
theorem isExactQP_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha V : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    IsExactQP F g gradG alpha V x v =
      (v ∈ augVelocityPolytope g gradG alpha V x ∧
        ∀ w ∈ augVelocityPolytope g gradG alpha V x, ‖v + F x‖ ^ 2 ≤ ‖w + F x‖ ^ 2) := rfl

/-- Characterization of `IsExactQP`. -/
@[simp, grind =]
theorem isExactQP_iff {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {alpha V : ℝ} {x v : EuclideanSpace ℝ (Fin d)} :
    IsExactQP F g gradG alpha V x v ↔
      v ∈ augVelocityPolytope g gradG alpha V x ∧
        ∀ w ∈ augVelocityPolytope g gradG alpha V x, ‖v + F x‖ ^ 2 ≤ ‖w + F x‖ ^ 2 := Iff.rfl

/-- Approximate QP oracle predicate over `augVelocityPolytope g gradG alpha V x` with variational
inequality residual `epsQP / 2`. -/
def IsApproxQP (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha V epsQP : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ epsQP ∧ v ∈ augVelocityPolytope g gradG alpha V x ∧
    ∀ w ∈ augVelocityPolytope g gradG alpha V x, ⟪v + F x, v - w⟫_ℝ ≤ epsQP / 2

/-- Definitional unfolding of `IsApproxQP`. -/
theorem isApproxQP_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha V epsQP : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    IsApproxQP F g gradG alpha V epsQP x v =
      (0 ≤ epsQP ∧ v ∈ augVelocityPolytope g gradG alpha V x ∧
        ∀ w ∈ augVelocityPolytope g gradG alpha V x, ⟪v + F x, v - w⟫_ℝ ≤ epsQP / 2) := rfl

/-- Characterization of `IsApproxQP`. -/
@[simp, grind =]
theorem isApproxQP_iff {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {alpha V epsQP : ℝ} {x v : EuclideanSpace ℝ (Fin d)} :
    IsApproxQP F g gradG alpha V epsQP x v ↔
      0 ≤ epsQP ∧ v ∈ augVelocityPolytope g gradG alpha V x ∧
        ∀ w ∈ augVelocityPolytope g gradG alpha V x, ⟪v + F x, v - w⟫_ℝ ≤ epsQP / 2 := Iff.rfl

section
variable {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Variational inequality characterization of an exact QP minimizer over
`augVelocityPolytope g gradG alpha V x`. -/
theorem isExactQP_iff_vi {alpha V : ℝ} {x v : EuclideanSpace ℝ (Fin d)} :
    IsExactQP F g gradG alpha V x v ↔
      v ∈ augVelocityPolytope g gradG alpha V x ∧
        ∀ w ∈ augVelocityPolytope g gradG alpha V x, ⟪v + F x, v - w⟫_ℝ ≤ 0 := by
  refine ⟨fun ⟨hv, hmin⟩ ↦ ⟨hv, fun w hw ↦ ?_⟩, fun ⟨hv, hvi⟩ ↦ ⟨hv, fun w hw ↦ ?_⟩⟩
  · have hconv := convex_augVelocityPolytope g gradG alpha V x
    have hline : ∀ t ∈ Ioo (0 : ℝ) 1,
        t * ‖w - v‖ ^ 2 + 2 * ⟪v + F x, w - v⟫_ℝ ≥ 0 := by
      intro t ht
      have hmem : (1 - t) • v + t • w ∈ augVelocityPolytope g gradG alpha V x :=
        hconv hv hw (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hmin_t := hmin _ hmem
      have hrew : ((1 - t) • v + t • w) + F x = (v + F x) + t • (w - v) := by module
      have hsq_rhs : ‖(v + F x) + t • (w - v)‖ ^ 2 =
          ‖v + F x‖ ^ 2 + 2 * ⟪v + F x, t • (w - v)⟫_ℝ + ‖t • (w - v)‖ ^ 2 :=
        norm_add_sq_real _ _
      rw [hrew, hsq_rhs, norm_smul, Real.norm_of_nonneg ht.1.le,
        real_inner_smul_right] at hmin_t
      have hmul : 0 ≤ t * (t * ‖w - v‖ ^ 2 + 2 * ⟪v + F x, w - v⟫_ℝ) := by
        nlinarith [sq_nonneg t]
      exact (mul_nonneg_iff_of_pos_left ht.1).mp hmul
    have hlim : Tendsto (fun t : ℝ ↦ t * ‖w - v‖ ^ 2 + 2 * ⟪v + F x, w - v⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 * ‖w - v‖ ^ 2 + 2 * ⟪v + F x, w - v⟫_ℝ)) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hge : 0 ≤ 2 * ⟪v + F x, w - v⟫_ℝ := by
      have h0 := ge_of_tendsto hlim
        (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hline t ht)
      simpa using h0
    rw [show v - w = -(w - v) by abel, inner_neg_right]
    linarith
  · have hrew : w + F x = (v + F x) + (w - v) := by abel
    have hsq_lhs : ‖(v + F x) + (w - v)‖ ^ 2 =
        ‖v + F x‖ ^ 2 + 2 * ⟪v + F x, w - v⟫_ℝ + ‖w - v‖ ^ 2 :=
      norm_add_sq_real _ _
    rw [hrew, hsq_lhs]
    have h1 := hvi w hw
    have h2 : ⟪v + F x, w - v⟫_ℝ = -⟪v + F x, v - w⟫_ℝ := by
      rw [show w - v = -(v - w) by abel, inner_neg_right]
    nlinarith [sq_nonneg ‖w - v‖]

/-- An exact QP solution satisfies `IsApproxQP` with residual `0`. -/
theorem IsExactQP.isApproxQP {alpha V : ℝ} {x v : EuclideanSpace ℝ (Fin d)}
    (h : IsExactQP F g gradG alpha V x v) : IsApproxQP F g gradG alpha V 0 x v := by
  have hvi := isExactQP_iff_vi.mp h
  exact ⟨le_rfl, hvi.1, fun w hw ↦ by simpa using hvi.2 w hw⟩

/-- Monotonicity of `IsApproxQP` in the approximation tolerance `epsQP₁ ≤ epsQP₂`. -/
theorem IsApproxQP.mono_eps {alpha V epsQP₁ epsQP₂ : ℝ} {x v : EuclideanSpace ℝ (Fin d)}
    (h : IsApproxQP F g gradG alpha V epsQP₁ x v) (heps : epsQP₁ ≤ epsQP₂) :
    IsApproxQP F g gradG alpha V epsQP₂ x v :=
  ⟨h.1.trans heps, h.2.1, fun w hw ↦ (h.2.2 w hw).trans (by linarith)⟩

/-- Uniqueness of the exact QP minimizer on `augVelocityPolytope`. -/
theorem IsExactQP.unique {alpha V : ℝ} {x v₁ v₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : IsExactQP F g gradG alpha V x v₁) (h₂ : IsExactQP F g gradG alpha V x v₂) :
    v₁ = v₂ := by
  have hvi₁ := (isExactQP_iff_vi.mp h₁).2 v₂ h₂.1
  have hvi₂ := (isExactQP_iff_vi.mp h₂).2 v₁ h₁.1
  rw [show v₂ - v₁ = -(v₁ - v₂) by abel, inner_neg_right,
    show v₂ + F x = (v₁ + F x) - (v₁ - v₂) by abel, inner_sub_left] at hvi₂
  have hsq : ‖v₁ - v₂‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Existence of an exact QP minimizer whenever `augVelocityPolytope` is nonempty. -/
theorem exists_isExactQP_of_nonempty {alpha V : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hne : (augVelocityPolytope g gradG alpha V x).Nonempty) :
    ∃ v, IsExactQP F g gradG alpha V x v := by
  have hcont : ContinuousOn (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w + F x‖ ^ 2)
      (augVelocityPolytope g gradG alpha V x) :=
    ((continuous_id.add continuous_const).norm.pow 2).continuousOn
  obtain ⟨v, hv, hmin⟩ :=
    (isCompact_augVelocityPolytope g gradG alpha V x).exists_isMinOn hne hcont
  exact ⟨v, hv, fun w hw ↦ hmin hw⟩

/-- Squared distance bound `‖v - vStar‖ ^ 2 ≤ epsQP / 2` between an approximate QP solution `v`
and the exact QP minimizer `vStar`. -/
theorem approxQP_norm_sub_exactQP_sq_le_half {alpha V epsQP : ℝ}
    {x vStar v : EuclideanSpace ℝ (Fin d)} (hex : IsExactQP F g gradG alpha V x vStar)
    (hap : IsApproxQP F g gradG alpha V epsQP x v) : ‖v - vStar‖ ^ 2 ≤ epsQP / 2 := by
  have h1 := hap.2.2 vStar hex.1
  have h2 := (isExactQP_iff_vi.mp hex).2 v hap.2.1
  rw [show vStar - v = -(v - vStar) by abel, inner_neg_right,
    show vStar + F x = (v + F x) - (v - vStar) by abel, inner_sub_left] at h2
  rw [← real_inner_self_eq_norm_sq]; linarith

/-- Squared distance bound `‖v - vStar‖ ^ 2 ≤ epsQP` between an approximate QP solution `v` and
the exact QP minimizer `vStar`. -/
theorem approxQP_norm_sub_exactQP_sq_le {alpha V epsQP : ℝ}
    {x vStar v : EuclideanSpace ℝ (Fin d)} (hex : IsExactQP F g gradG alpha V x vStar)
    (hap : IsApproxQP F g gradG alpha V epsQP x v) : ‖v - vStar‖ ^ 2 ≤ epsQP :=
  (approxQP_norm_sub_exactQP_sq_le_half hex hap).trans (by linarith [hap.1])

/-- Distance bound `‖v - vStar‖ ≤ Real.sqrt epsQP` between an approximate QP solution `v` and the
exact QP minimizer `vStar`. -/
theorem approxQP_norm_sub_exactQP_le {alpha V epsQP : ℝ}
    {x vStar v : EuclideanSpace ℝ (Fin d)} (hex : IsExactQP F g gradG alpha V x vStar)
    (hap : IsApproxQP F g gradG alpha V epsQP x v) : ‖v - vStar‖ ≤ Real.sqrt epsQP := by
  rw [← Real.sqrt_sq (norm_nonneg (v - vStar))]
  exact Real.sqrt_le_sqrt (approxQP_norm_sub_exactQP_sq_le hex hap)

/-- Existence of an exact KKT solution `(vStar, lam)` over the unbounded velocity polytope
`velocityPolytope g gradG alpha x` (reusing `Optimization.exists_isQPKKT_of_posDef`), together with
a priori norm bound `‖vStar‖ ≤ 2 * alpha * R + 2 * B` and exactness on `augVelocityPolytope` for
any safeguard radius `V ≥ 2 * alpha * R + 2 * B`. -/
theorem exists_exactQP_kkt (hconv : ∀ i, ConvexOn ℝ Set.univ (g i))
    {x : EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ i, HasFDerivAt (g i) (innerSL ℝ (gradG i x)) x)
    {alpha R B V : ℝ} (halpha : 0 ≤ alpha) (hB : ‖F x‖ ≤ B)
    (hV : 2 * alpha * R + 2 * B ≤ V)
    {zStar : EuclideanSpace ℝ (Fin d)} (hzStar : zStar ∈ feasibleSet g)
    (hdist : ‖zStar - x‖ ≤ 2 * R) :
    ∃ (vStar : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ),
      IsExactQP F g gradG alpha V x vStar ∧
      ‖vStar + F x‖ ≤ 2 * alpha * R + B ∧
      ‖vStar‖ ≤ 2 * alpha * R + 2 * B ∧
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, g i x < 0 → lam i = 0) ∧
      (∀ i, lam i * (alpha * g i x + ⟪gradG i x, vStar⟫_ℝ) = 0) ∧
      vStar + F x + ∑ i, lam i • gradG i x = 0 := by
  classical
  let κ := {i : Fin m // 0 ≤ g i x}
  let H : Matrix (Fin d) (Fin d) ℝ := 1
  let q : Fin d → ℝ := (F x).ofLp
  let A : Matrix κ (Fin d) ℝ := Matrix.of fun i j ↦ (gradG i.1 x).ofLp j
  let b : κ → ℝ := fun i ↦ -(alpha * g i.1 x)
  have hH : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; simp [H, Matrix.one_apply, eq_comm]) fun z hz ↦ ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
    have hsum : (z j) ^ 2 ≤ star z ⬝ᵥ (H *ᵥ z) := by
      simpa [H, Matrix.one_mulVec, dotProduct, sq] using Finset.single_le_sum
        (f := fun k : Fin d ↦ z k * z k) (fun k _ ↦ mul_self_nonneg (z k)) (Finset.mem_univ j)
    linarith [sq_pos_of_ne_zero hj]
  have hA_inner : ∀ (i : κ) (p : Fin d → ℝ), (A *ᵥ p) i = ⟪gradG i.1 x, WithLp.toLp 2 p⟫_ℝ :=
    fun i p ↦ by rw [inner_toLp_eq_dotProduct]; rfl
  have hfeas_iff : ∀ v : EuclideanSpace ℝ (Fin d),
      Optimization.IsQPFeasible A b v.ofLp ↔ v ∈ velocityPolytope g gradG alpha x := by
    intro v
    rw [Optimization.isQPFeasible_iff, mem_velocityPolytope_iff]
    refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
    · have hi' := h ⟨i, hi⟩; rw [hA_inner] at hi'; simpa [b] using by linarith
    · rw [hA_inner]; simpa [b] using by linarith [h i.1 i.2]
  let w0 : EuclideanSpace ℝ (Fin d) := alpha • (zStar - x)
  have hw0_vel : w0 ∈ velocityPolytope g gradG alpha x :=
    smul_sub_mem_velocityPolytope hconv hderiv halpha hzStar
  obtain ⟨p, lamκ, hkkt, hopt⟩ := Optimization.exists_isQPKKT_of_posDef hH q A b
    ⟨w0.ofLp, (hfeas_iff w0).mpr hw0_vel⟩
  let vStar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 p
  let lam : Fin m → ℝ := fun i ↦ if hi : 0 ≤ g i x then lamκ ⟨i, hi⟩ else 0
  have hvStar_vel : vStar ∈ velocityPolytope g gradG alpha x := (hfeas_iff vStar).mp hkkt.feasible
  have hmin_vel : ∀ w ∈ velocityPolytope g gradG alpha x, ‖vStar + F x‖ ^ 2 ≤ ‖w + F x‖ ^ 2 := by
    intro w hw
    have hle := hopt.le_of_feasible ((hfeas_iff w).mpr hw)
    have h1 := norm_sq_toLp_add_eq p q
    have h2 := norm_sq_toLp_add_eq w.ofLp q
    change ‖vStar + F x‖ ^ 2 = 2 * Optimization.qpObj H q p + q ⬝ᵥ q at h1
    change ‖w + F x‖ ^ 2 = 2 * Optimization.qpObj H q w.ofLp + q ⬝ᵥ q at h2
    linarith
  have hw0_bound : ‖w0 + F x‖ ≤ 2 * alpha * R + B := by
    calc ‖w0 + F x‖ ≤ ‖w0‖ + ‖F x‖ := norm_add_le _ _
      _ = alpha * ‖zStar - x‖ + ‖F x‖ := by
          simp only [w0, norm_smul, Real.norm_of_nonneg halpha]
      _ ≤ alpha * (2 * R) + B := add_le_add (mul_le_mul_of_nonneg_left hdist halpha) hB
      _ = 2 * alpha * R + B := by ring
  have hv_add_norm : ‖vStar + F x‖ ≤ 2 * alpha * R + B := by
    have hsq := hmin_vel w0 hw0_vel
    have hw_nn : 0 ≤ 2 * alpha * R + B := (norm_nonneg (w0 + F x)).trans hw0_bound
    have hsq2 : ‖vStar + F x‖ ^ 2 ≤ (2 * alpha * R + B) ^ 2 :=
      hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hw0_bound 2)
    nlinarith [norm_nonneg (vStar + F x)]
  have hv_norm : ‖vStar‖ ≤ 2 * alpha * R + 2 * B := by
    calc ‖vStar‖ = ‖(vStar + F x) - F x‖ := by abel_nf
      _ ≤ ‖vStar + F x‖ + ‖F x‖ := norm_sub_le _ _
      _ ≤ (2 * alpha * R + B) + B := add_le_add hv_add_norm hB
      _ = 2 * alpha * R + 2 * B := by ring
  have hv_exact : IsExactQP F g gradG alpha V x vStar :=
    ⟨⟨hvStar_vel, hv_norm.trans hV⟩, fun w hw ↦ hmin_vel w hw.1⟩
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i ↦ by
    dsimp only [lam]
    split_ifs with hi
    · exact hkkt.lam_nonneg ⟨i, hi⟩
    · exact le_rfl
  have hlam_zero : ∀ i, g i x < 0 → lam i = 0 := fun i hi ↦ by
    dsimp only [lam]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hi)]
  have hlam_comp : ∀ i, lam i * (alpha * g i x + ⟪gradG i x, vStar⟫_ℝ) = 0 := fun i ↦ by
    dsimp only [lam]
    split_ifs with hi
    · have hcs := hkkt.comp_slack ⟨i, hi⟩
      rw [hA_inner] at hcs
      have heq : alpha * g i x + ⟪gradG i x, vStar⟫_ℝ =
          ⟪gradG i x, WithLp.toLp 2 p⟫_ℝ - b ⟨i, hi⟩ := by simp [b, vStar]; ring
      rw [heq]; exact hcs
    · simp
  have hsum_eq : ∑ i : Fin m, lam i • gradG i x = WithLp.toLp 2 (Aᵀ *ᵥ lamκ) := by
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun i : Fin m ↦ 0 ≤ g i x)
      (fun i ↦ lam i • gradG i x)
    have h0 : ∑ i : {i : Fin m // ¬ 0 ≤ g i x}, lam i.1 • gradG i.1 x = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [lam, i.2]
    have h1 : ∑ i : κ, lam i.1 • gradG i.1 x = ∑ i : κ, lamκ i • gradG i.1 x :=
      Finset.sum_congr rfl fun i _ ↦ by simp [lam, i.2]
    rw [← hsplit, h0, add_zero, h1]
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.mulVec, Matrix.transpose_apply, dotProduct, A, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hstat : vStar + F x + ∑ i, lam i • gradG i x = 0 := by
    rw [hsum_eq]
    have hs := hkkt.stationarity
    ext j
    have hsj := congr_fun hs j
    simp only [q, H, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at hsj
    change vStar j + (F x) j + (Aᵀ *ᵥ lamκ) j = 0
    linarith [show vStar j = p j from rfl]
  exact ⟨vStar, lam, hv_exact, hv_add_norm, hv_norm, hlam_nonneg, hlam_zero, hlam_comp, hstat⟩

/-- Exact KKT stationarity and norm guarantees transfer to any `IsExactQP` minimizer `vStar`. -/
theorem exactQP_kkt_properties (hconv : ∀ i, ConvexOn ℝ Set.univ (g i))
    {x : EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ i, HasFDerivAt (g i) (innerSL ℝ (gradG i x)) x)
    {alpha R B V : ℝ} (halpha : 0 ≤ alpha) (hB : ‖F x‖ ≤ B)
    (hV : 2 * alpha * R + 2 * B ≤ V)
    {zStar : EuclideanSpace ℝ (Fin d)} (hzStar : zStar ∈ feasibleSet g)
    (hdist : ‖zStar - x‖ ≤ 2 * R)
    {vStar : EuclideanSpace ℝ (Fin d)} (hex : IsExactQP F g gradG alpha V x vStar) :
    ‖vStar + F x‖ ≤ 2 * alpha * R + B ∧
    ‖vStar‖ ≤ 2 * alpha * R + 2 * B ∧
    ∃ lam : Fin m → ℝ,
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, g i x < 0 → lam i = 0) ∧
      (∀ i, lam i * (alpha * g i x + ⟪gradG i x, vStar⟫_ℝ) = 0) ∧
      vStar + F x + ∑ i, lam i • gradG i x = 0 := by
  obtain ⟨v', lam, hex', hadd, hnorm, h1, h2, h3, h4⟩ :=
    exists_exactQP_kkt hconv hderiv halpha hB hV hzStar hdist
  have heq : vStar = v' := hex.unique hex'
  subst heq
  exact ⟨hadd, hnorm, lam, h1, h2, h3, h4⟩

/-- Exact KKT variational inequality `⟪F x, x - z⟫_ℝ ≤ ⟪vStar, z - x⟫_ℝ` for every feasible
point `z ∈ feasibleSet g`. -/
theorem exactQP_vi_ineq (hconv : ∀ i, ConvexOn ℝ Set.univ (g i))
    {x : EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ i, HasFDerivAt (g i) (innerSL ℝ (gradG i x)) x)
    {alpha R B V : ℝ} (halpha : 0 ≤ alpha) (hB : ‖F x‖ ≤ B)
    (hV : 2 * alpha * R + 2 * B ≤ V)
    {zStar : EuclideanSpace ℝ (Fin d)} (hzStar : zStar ∈ feasibleSet g)
    (hdist : ‖zStar - x‖ ≤ 2 * R)
    {vStar : EuclideanSpace ℝ (Fin d)} (hex : IsExactQP F g gradG alpha V x vStar)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ feasibleSet g) :
    ⟪F x, x - z⟫_ℝ ≤ ⟪vStar, z - x⟫_ℝ := by
  obtain ⟨-, -, lam, hlam_nn, hlam_zero, -, hstat⟩ :=
    exactQP_kkt_properties hconv hderiv halpha hB hV hzStar hdist hex
  have hFx : F x = -vStar - ∑ i : Fin m, lam i • gradG i x := by
    have h1 := eq_neg_of_add_eq_zero_right hstat
    rw [show F x = (vStar + F x) - vStar by abel, h1]
    abel
  rw [hFx, inner_sub_left, inner_neg_left, show x - z = -(z - x) by abel,
    inner_neg_right, inner_neg_right, neg_neg, sum_inner]
  have hsum_nn : 0 ≤ -∑ i : Fin m, ⟪lam i • gradG i x, z - x⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [real_inner_smul_left]
    by_cases hi : 0 ≤ g i x
    · have hsupp := (hconv i).add_inner_le_of_hasFDerivAt (hderiv i) z
      have hle : g i x + ⟪gradG i x, z - x⟫_ℝ ≤ 0 := hsupp.trans (hz i)
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hlam_nn i) (by linarith))
    · rw [hlam_zero i (not_le.mp hi), zero_mul, neg_zero]
  linarith

/-- Generalized uniform velocity bound for any approximate QP solution with safeguard
`V ≥ 2 * alpha * R + 2 * B` and `‖F x‖ ≤ B`. -/
theorem approxQP_norm_le_of_bound (hconv : ∀ i, ConvexOn ℝ Set.univ (g i))
    {x : EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ i, HasFDerivAt (g i) (innerSL ℝ (gradG i x)) x)
    {alpha R B V epsQP : ℝ} (halpha : 0 ≤ alpha) (hB : ‖F x‖ ≤ B)
    (hV : 2 * alpha * R + 2 * B ≤ V)
    {zStar : EuclideanSpace ℝ (Fin d)} (hzStar : zStar ∈ feasibleSet g)
    (hdist : ‖zStar - x‖ ≤ 2 * R)
    {v : EuclideanSpace ℝ (Fin d)} (hap : IsApproxQP F g gradG alpha V epsQP x v)
    (heps : epsQP ≤ B ^ 2) :
    ‖v + F x‖ ≤ 2 * alpha * R + 2 * B ∧ ‖v‖ ≤ 2 * alpha * R + 3 * B := by
  obtain ⟨vStar, -, hex, hadd_star, -, -, -, -, -⟩ :=
    exists_exactQP_kkt hconv hderiv halpha hB hV hzStar hdist
  have hdiff := approxQP_norm_sub_exactQP_le hex hap
  have hsqrt : Real.sqrt epsQP ≤ B := by
    have hB_nn : 0 ≤ B := (norm_nonneg (F x)).trans hB
    simpa [Real.sqrt_sq hB_nn] using Real.sqrt_le_sqrt heps
  have h1 : ‖v + F x‖ ≤ 2 * alpha * R + 2 * B := by
    calc ‖v + F x‖ = ‖(vStar + F x) + (v - vStar)‖ := by abel_nf
      _ ≤ ‖vStar + F x‖ + ‖v - vStar‖ := norm_add_le _ _
      _ ≤ (2 * alpha * R + B) + Real.sqrt epsQP := add_le_add hadd_star hdiff
      _ ≤ (2 * alpha * R + B) + B := add_le_add_right hsqrt _
      _ = 2 * alpha * R + 2 * B := by ring
  have h2 : ‖v‖ ≤ 2 * alpha * R + 3 * B := by
    calc ‖v‖ = ‖(v + F x) - F x‖ := by abel_nf
      _ ≤ ‖v + F x‖ + ‖F x‖ := norm_sub_le _ _
      _ ≤ (2 * alpha * R + 2 * B) + B := add_le_add h1 hB
      _ = 2 * alpha * R + 3 * B := by ring
  exact ⟨h1, h2⟩

/-- Uniform velocity norm bound over `augVelocityPolytope` with safeguard
`V = 4 * LF + 2 * alpha * R` and QP precision `epsQP ≤ LF ^ 2`. -/
theorem lem_velocity {R LF D Lg lg alpha epsQP : ℝ}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg)
    (hDR : D ≤ R) {x v : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall 0 R) (halpha : 0 < alpha) (heps : epsQP ≤ LF ^ 2)
    (hv : IsApproxQP F g gradG alpha (4 * LF + 2 * alpha * R) epsQP x v) :
    ‖v‖ ≤ 4 * LF + 2 * alpha * R ∧ ‖v‖ ≤ 2 * alpha * R + 3 * LF := by
  obtain ⟨zStar, hzStar⟩ := hg.nonempty
  have hdist : ‖zStar - x‖ ≤ 2 * R := by
    have hzR : ‖zStar‖ ≤ R := (hg.norm_le_D hzStar).trans hDR
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    calc ‖zStar - x‖ ≤ ‖zStar‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add hzR hxR
      _ = 2 * R := by ring
  have hbd := (approxQP_norm_le_of_bound hg.convex (fun i ↦ (hg.smooth i).hasFDerivAt x)
    halpha.le (hF.norm_le hx) (by linarith [hF.nonneg]) hzStar hdist hv heps).2
  exact ⟨hv.2.1.2, hbd⟩

/-- Variational inequality transfer at an approximate QP velocity `v`: for any feasible
`z ∈ feasibleSet g`, `⟪F x, x - z⟫_ℝ ≤ ⟪v, z - x⟫_ℝ + ‖z - x‖ * Real.sqrt epsQP`. -/
theorem approxQP_vi_ineq_dist (hconv : ∀ i, ConvexOn ℝ Set.univ (g i))
    {x : EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ i, HasFDerivAt (g i) (innerSL ℝ (gradG i x)) x)
    {alpha R B V epsQP : ℝ} (halpha : 0 ≤ alpha) (hB : ‖F x‖ ≤ B)
    (hV : 2 * alpha * R + 2 * B ≤ V)
    {zStar : EuclideanSpace ℝ (Fin d)} (hzStar : zStar ∈ feasibleSet g)
    (hdist : ‖zStar - x‖ ≤ 2 * R)
    {v : EuclideanSpace ℝ (Fin d)} (hap : IsApproxQP F g gradG alpha V epsQP x v)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ feasibleSet g) :
    ⟪F x, x - z⟫_ℝ ≤ ⟪v, z - x⟫_ℝ + ‖z - x‖ * Real.sqrt epsQP := by
  obtain ⟨vStar, -, hex, -, -, -, -, -, -⟩ :=
    exists_exactQP_kkt hconv hderiv halpha hB hV hzStar hdist
  have hvi := exactQP_vi_ineq hconv hderiv halpha hB hV hzStar hdist hex hz
  have hdiff := approxQP_norm_sub_exactQP_le hex hap
  have hcs : ⟪vStar - v, z - x⟫_ℝ ≤ ‖z - x‖ * Real.sqrt epsQP := by
    calc ⟪vStar - v, z - x⟫_ℝ ≤ ‖vStar - v‖ * ‖z - x‖ := real_inner_le_norm _ _
      _ = ‖v - vStar‖ * ‖z - x‖ := by rw [norm_sub_rev]
      _ ≤ Real.sqrt epsQP * ‖z - x‖ := mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
      _ = ‖z - x‖ * Real.sqrt epsQP := mul_comm _ _
  have hsplit : ⟪vStar, z - x⟫_ℝ = ⟪v, z - x⟫_ℝ + ⟪vStar - v, z - x⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  linarith

/-- Ball-radius form of `approxQP_vi_ineq_dist`: when `‖x‖ ≤ R` and `‖z‖ ≤ R`,
`⟪F x, x - z⟫_ℝ ≤ ⟪v, z - x⟫_ℝ + 2 * R * Real.sqrt epsQP`. -/
theorem approxQP_vi_ineq (hconv : ∀ i, ConvexOn ℝ Set.univ (g i))
    {x : EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ i, HasFDerivAt (g i) (innerSL ℝ (gradG i x)) x)
    {alpha R B V epsQP : ℝ} (halpha : 0 ≤ alpha) (hB : ‖F x‖ ≤ B)
    (hV : 2 * alpha * R + 2 * B ≤ V)
    {zStar : EuclideanSpace ℝ (Fin d)} (hzStar : zStar ∈ feasibleSet g)
    (hzStar_R : ‖zStar‖ ≤ R) (hxR : ‖x‖ ≤ R)
    {v : EuclideanSpace ℝ (Fin d)} (hap : IsApproxQP F g gradG alpha V epsQP x v)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ feasibleSet g) (hzR : ‖z‖ ≤ R) :
    ⟪F x, x - z⟫_ℝ ≤ ⟪v, z - x⟫_ℝ + 2 * R * Real.sqrt epsQP := by
  have hdist_star : ‖zStar - x‖ ≤ 2 * R := by
    calc ‖zStar - x‖ ≤ ‖zStar‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add hzStar_R hxR
      _ = 2 * R := by ring
  have hdist_z : ‖z - x‖ ≤ 2 * R := by
    calc ‖z - x‖ ≤ ‖z‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add hzR hxR
      _ = 2 * R := by ring
  have hvi := approxQP_vi_ineq_dist hconv hderiv halpha hB hV hzStar hdist_star hap hz
  have hmul : ‖z - x‖ * Real.sqrt epsQP ≤ 2 * R * Real.sqrt epsQP :=
    mul_le_mul_of_nonneg_right hdist_z (Real.sqrt_nonneg _)
  linarith

end

end VelocityPolytope

/-! ### Smoothed Euclidean Ball Constraint and Canonical Benchmark Witness -/

section SmoothedBall

section InnerHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma one_le_sqrt_one_add_norm_sq (x : H) : 1 ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
  simp [Real.le_sqrt_of_sq_le, sq_nonneg ‖x‖]

omit [InnerProductSpace ℝ H] in
private lemma abs_sqrt_sub_mul_add (x y : H) :
    |Real.sqrt (1 + ‖x‖ ^ 2) - Real.sqrt (1 + ‖y‖ ^ 2)| *
      (Real.sqrt (1 + ‖x‖ ^ 2) + Real.sqrt (1 + ‖y‖ ^ 2)) ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
  let u := Real.sqrt (1 + ‖x‖ ^ 2); let v := Real.sqrt (1 + ‖y‖ ^ 2)
  have hu1 : 1 ≤ u := one_le_sqrt_one_add_norm_sq x
  have hv1 : 1 ≤ v := one_le_sqrt_one_add_norm_sq y
  have hu_sq : u ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hv_sq : v ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  calc |u - v| * (u + v) = |(u - v) * (u + v)| := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ u + v)]
    _ = |‖x‖ ^ 2 - ‖y‖ ^ 2| := by congr 1; linarith [show (u - v) * (u + v) = u ^ 2 - v ^ 2 by ring]
    _ = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
        rw [show ‖x‖ + ‖y‖ = |‖x‖ + ‖y‖| from (abs_of_nonneg (by positivity)).symm, ← abs_mul,
          show (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) = ‖x‖ ^ 2 - ‖y‖ ^ 2 by ring]
    _ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) :=
        mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y) (by positivity)

private lemma convexOn_sqrt_one_add_norm_sq :
    ConvexOn ℝ Set.univ (fun x : H ↦ Real.sqrt (1 + ‖x‖ ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let u := Real.sqrt (1 + ‖x‖ ^ 2); let v := Real.sqrt (1 + ‖y‖ ^ 2)
  have hu_sq : u ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hv_sq : v ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have huv_ge : 1 + ‖x‖ * ‖y‖ ≤ u * v := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + ‖x‖ * ‖y‖),
      ← Real.sqrt_sq (by positivity : 0 ≤ u * v)]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, hu_sq, hv_sq]; nlinarith [sq_nonneg (‖x‖ - ‖y‖)])
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hcomb_sq : 1 + ‖a • x + b • y‖ ^ 2 ≤ (a * u + b * v) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 : (1 : ℝ) = (a + b) ^ 2 := by rw [hab, one_pow]
    rw [show (a * u + b * v) ^ 2 = a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2 + 2 * a * b * (u * v) by ring,
      hu_sq, hv_sq]; nlinarith [mul_nonneg ha hb]
  exact (Real.sqrt_le_sqrt hcomb_sq).trans_eq (Real.sqrt_sq (by positivity))

omit [InnerProductSpace ℝ H] in
private lemma lipschitz_sqrt_one_add_norm_sq (x y : H) :
    |Real.sqrt (1 + ‖x‖ ^ 2) - Real.sqrt (1 + ‖y‖ ^ 2)| ≤ ‖x - y‖ := by
  let u := Real.sqrt (1 + ‖x‖ ^ 2); let v := Real.sqrt (1 + ‖y‖ ^ 2)
  have hu1 : 1 ≤ u := one_le_sqrt_one_add_norm_sq x
  have hv1 : 1 ≤ v := one_le_sqrt_one_add_norm_sq y
  have hxu : ‖x‖ ≤ u :=
    (Real.sqrt_sq (norm_nonneg x)).symm ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])
  have hyv : ‖y‖ ≤ v :=
    (Real.sqrt_sq (norm_nonneg y)).symm ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖y‖])
  exact le_of_mul_le_mul_right
    ((abs_sqrt_sub_mul_add x y).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)))
    (by linarith)

private lemma hasLipschitzGrad_sqrt_one_add_norm_sq :
    TauCeti.HasLipschitzGrad 1 (fun x : H ↦ Real.sqrt (1 + ‖x‖ ^ 2))
      (fun x : H ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine ((Real.hasDerivAt_sqrt (by positivity)).comp_hasFDerivAt x
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add 1)).congr_fderiv ?_
    ext v; have hpos : Real.sqrt (1 + ‖x‖ ^ 2) ≠ 0 := by linarith [one_le_sqrt_one_add_norm_sq x]
    simp; field_simp [hpos]
  · set u := Real.sqrt (1 + ‖x‖ ^ 2); set v := Real.sqrt (1 + ‖y‖ ^ 2)
    have hu1 : 1 ≤ u := one_le_sqrt_one_add_norm_sq x
    have hv1 : 1 ≤ v := one_le_sqrt_one_add_norm_sq y
    have hu_sq : u ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hv_sq : v ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hsq : ‖u⁻¹ • x - v⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hexp : (u⁻¹ - v⁻¹) ^ 2 + ‖u⁻¹ • x - v⁻¹ • y‖ ^ 2 =
          (‖x - y‖ ^ 2 - (u - v) ^ 2) / (u * v) := by
        rw [norm_sub_sq_real (u⁻¹ • x) (v⁻¹ • y), norm_sub_sq_real x y,
          norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
          Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
          real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
          show ‖x‖ ^ 2 = u ^ 2 - 1 by linarith, show ‖y‖ ^ 2 = v ^ 2 - 1 by linarith]
        field_simp [show u ≠ 0 by linarith, show v ≠ 0 by linarith]; ring
      have huv1 : 1 ≤ u * v := by nlinarith
      have hdiv : (‖x - y‖ ^ 2 - (u - v) ^ 2) / (u * v) ≤ ‖x - y‖ ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (u - v), sq_nonneg ‖x - y‖]
      linarith [sq_nonneg (u⁻¹ - v⁻¹)]
    rw [one_mul]; nlinarith [norm_nonneg (u⁻¹ • x - v⁻¹ • y), norm_nonneg (x - y)]

/-- Strong convexity of `x ↦ √(1 + ‖x‖ ^ 2)` on `Metric.closedBall 0 B` with modulus
`((1 + B ^ 2) * √(1 + B ^ 2))⁻¹`. -/
theorem strongConvexOn_sqrt_one_add_norm_sq {B : ℝ} (hB : 0 ≤ B) :
    StrongConvexOn (Metric.closedBall (0 : H) B)
      (((1 + B ^ 2) * Real.sqrt (1 + B ^ 2))⁻¹) (fun x : H ↦ Real.sqrt (1 + ‖x‖ ^ 2)) := by
  refine ⟨convex_closedBall 0 B, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hx hy
  let u := Real.sqrt (1 + ‖x‖ ^ 2); let v := Real.sqrt (1 + ‖y‖ ^ 2)
  let rB := Real.sqrt (1 + B ^ 2); let S := 1 + ‖a • x + b • y‖ ^ 2
  let s := Real.sqrt S; let T := a * u + b * v
  have hrB1 : 1 ≤ rB := (Real.sqrt_le_sqrt (by linarith [sq_nonneg B])).trans_eq' Real.sqrt_one
  have hu1 : 1 ≤ u := one_le_sqrt_one_add_norm_sq x
  have hv1 : 1 ≤ v := one_le_sqrt_one_add_norm_sq y
  have hu_sq : u ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hv_sq : v ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hrB_sq : rB ^ 2 = 1 + B ^ 2 := Real.sq_sqrt (by positivity)
  have hs_le_T : s ≤ T := by
    simpa [s, S, T, u, v] using convexOn_sqrt_one_add_norm_sq.2 (mem_univ x) (mem_univ y) ha hb hab
  have ha2 : a ^ 2 = a - a * b := by linear_combination a * hab
  have hb2 : b ^ 2 = b - a * b := by linear_combination b * hab
  have hnorm_combo : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, ha2, hb2]; ring
  have hTS : T ^ 2 - S = a * b * (‖x - y‖ ^ 2 - (u - v) ^ 2) := by
    have hS : S = a * u ^ 2 + b * v ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      dsimp only [S]; rw [hnorm_combo, show (1 : ℝ) = a + b by linarith,
        show ‖x‖ ^ 2 = u ^ 2 - 1 by linarith, show ‖y‖ ^ 2 = v ^ 2 - 1 by linarith]; ring
    rw [hS, show (a * u + b * v) ^ 2 - (a * u ^ 2 + b * v ^ 2 - a * b * ‖x - y‖ ^ 2) =
      (a ^ 2 - a) * u ^ 2 + 2 * a * b * u * v + (b ^ 2 - b) * v ^ 2 + a * b * ‖x - y‖ ^ 2 by
      ring, ha2, hb2]; ring
  have hxrB : ‖x‖ * rB ≤ B * u := by
    rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg x) (by linarith)),
      ← Real.sqrt_sq (mul_nonneg hB (by linarith))]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, mul_pow, hrB_sq, hu_sq]; nlinarith [norm_nonneg x])
  have hyrB : ‖y‖ * rB ≤ B * v := by
    rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg y) (by linarith)),
      ← Real.sqrt_sq (mul_nonneg hB (by linarith))]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, mul_pow, hrB_sq, hv_sq]; nlinarith [norm_nonneg y])
  have hdiff_sq : (u - v) ^ 2 * (1 + B ^ 2) ≤ ‖x - y‖ ^ 2 * B ^ 2 := by
    have h1 : |u - v| * (u + v) * rB ≤ ‖x - y‖ * B * (u + v) := by
      calc |u - v| * (u + v) * rB ≤ ‖x - y‖ * (‖x‖ + ‖y‖) * rB :=
            mul_le_mul_of_nonneg_right (abs_sqrt_sub_mul_add x y) (by linarith)
        _ = ‖x - y‖ * (‖x‖ * rB + ‖y‖ * rB) := by ring
        _ ≤ ‖x - y‖ * (B * u + B * v) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = ‖x - y‖ * B * (u + v) := by ring
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, sq_abs, hrB_sq, mul_pow, mul_pow] at h2
    exact le_of_mul_le_mul_right (by linarith) (by positivity : 0 < (u + v) ^ 2)
  have hT_le : T ≤ rB := by
    have h1 := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x]) : u ≤ rB) ha
    have h2 := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y]) : v ≤ rB) hb
    linarith [show a * rB + b * rB = rB by rw [← add_mul, hab, one_mul]]
  have hS_sq : s ^ 2 = S := Real.sq_sqrt (by dsimp only [S]; positivity)
  have hlow : a * b * ‖x - y‖ ^ 2 ≤ (T - s) * (2 * rB * (1 + B ^ 2)) := by
    have hTS_low := mul_le_mul_of_nonneg_left
      (show ‖x - y‖ ^ 2 ≤ (‖x - y‖ ^ 2 - (u - v) ^ 2) * (1 + B ^ 2) by linarith) (mul_nonneg ha hb)
    rw [show a * b * ((‖x - y‖ ^ 2 - (u - v) ^ 2) * (1 + B ^ 2)) =
      (a * b * (‖x - y‖ ^ 2 - (u - v) ^ 2)) * (1 + B ^ 2) by ring, ← hTS] at hTS_low
    have hfac : T ^ 2 - S = (T - s) * (T + s) := by rw [← hS_sq]; ring
    have hmul : (T - s) * (T + s) * (1 + B ^ 2) ≤ (T - s) * (2 * rB * (1 + B ^ 2)) := by
      rw [show (T - s) * (T + s) * (1 + B ^ 2) = ((T - s) * (1 + B ^ 2)) * (T + s) by ring,
        show (T - s) * (2 * rB * (1 + B ^ 2)) = ((T - s) * (1 + B ^ 2)) * (2 * rB) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sub_nonneg.mpr hs_le_T)
        (by positivity))
    rw [← hfac] at hmul; linarith
  have hdiv : a * b * ‖x - y‖ ^ 2 / (2 * rB * (1 + B ^ 2)) ≤ T - s :=
    (div_le_iff₀ (by positivity)).mpr hlow
  simp only [smul_eq_mul]; change s ≤ T - a * b * ((((1 + B ^ 2) * rB)⁻¹ / 2) * ‖x - y‖ ^ 2)
  linarith [show (((1 + B ^ 2) * rB)⁻¹ / 2) * (a * b * ‖x - y‖ ^ 2) =
    a * b * ‖x - y‖ ^ 2 / (2 * rB * (1 + B ^ 2)) by
      field_simp [show rB ≠ 0 by linarith, show (1 + B ^ 2 : ℝ) ≠ 0 by positivity]]

/-- Radial ball projection preserves nonpositivity / upper bounds of any convex function `f`
satisfying `f 0 ≤ 0`: `f (projClosedBall 0 R y) ≤ max (f y) 0`. -/
theorem g_projClosedBall_le_max_zero {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hf0 : f 0 ≤ 0) {R : ℝ} (hR : 0 < R) (y : H) :
    f (TauCeti.projClosedBall 0 R y) ≤ max (f y) 0 := by
  by_cases hy : ‖y‖ ≤ R
  · rw [TauCeti.projClosedBall_of_norm_sub_le (by simpa using hy)]; exact le_max_left _ _
  · have hy_lt : R < ‖y‖ := not_le.mp hy
    have hy_pos : 0 < ‖y‖ := hR.trans hy_lt
    let theta : ℝ := R / ‖y‖
    have htheta_nn : 0 ≤ theta := div_nonneg hR.le hy_pos.le
    have htheta_le : theta ≤ 1 := (div_le_one hy_pos).mpr hy_lt.le
    rw [show TauCeti.projClosedBall 0 R y = theta • y + (1 - theta) • 0 by
      rw [TauCeti.projClosedBall_of_lt_norm_sub (by simpa using hy_lt), sub_zero, zero_add,
        smul_zero, add_zero]]
    have hconv := hf.2 (mem_univ y) (mem_univ 0) htheta_nn (sub_nonneg.mpr htheta_le)
      (add_sub_cancel theta 1)
    simp only [smul_eq_mul] at hconv
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htheta_le) hf0,
      mul_le_mul_of_nonneg_left (le_max_left (f y) 0) htheta_nn,
      mul_le_mul_of_nonneg_right htheta_le (le_max_right (f y) 0)]

end InnerHelpers

/-- Canonical smooth convex ball constraint $g(x) = \sqrt{1 + \lVert x\rVert^2} - \sqrt{2}$, whose
sublevel set $\{x \mid g(x) \le 0\}$ equals the unit Euclidean ball $\overline{B}(0, 1)$. -/
def smoothedBallG {d : ℕ} : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun _ x ↦ Real.sqrt (1 + ‖x‖ ^ 2) - Real.sqrt 2

/-- Gradient of `smoothedBallG`: $(\sqrt{1 + \lVert x\rVert^2})^{-1} x$. -/
def smoothedBallGradG {d : ℕ} :
    Fin 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun _ x ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x

/-- Definitional unfolding of `smoothedBallG`. -/
theorem smoothedBallG_def {d : ℕ} :
    (smoothedBallG (d := d)) = fun _ x ↦ Real.sqrt (1 + ‖x‖ ^ 2) - Real.sqrt 2 := rfl

/-- Evaluation of `smoothedBallG`. -/
@[simp, grind =]
theorem smoothedBallG_apply {d : ℕ} (i : Fin 1) (x : EuclideanSpace ℝ (Fin d)) :
    smoothedBallG i x = Real.sqrt (1 + ‖x‖ ^ 2) - Real.sqrt 2 := rfl

/-- Definitional unfolding of `smoothedBallGradG`. -/
theorem smoothedBallGradG_def {d : ℕ} :
    (smoothedBallGradG (d := d)) = fun _ x ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x := rfl

/-- Evaluation of `smoothedBallGradG`. -/
@[simp, grind =]
theorem smoothedBallGradG_apply {d : ℕ} (i : Fin 1) (x : EuclideanSpace ℝ (Fin d)) :
    smoothedBallGradG i x = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x := rfl

/-- Exact unit-ball characterization of `feasibleSet smoothedBallG`. -/
theorem feasibleSet_smoothedBallG {d : ℕ} :
    feasibleSet (smoothedBallG (d := d)) = Metric.closedBall 0 1 := by
  ext x
  simp only [mem_feasibleSet_iff, smoothedBallG_apply, Fin.forall_fin_one,
    Metric.mem_closedBall, dist_zero_right, sub_nonpos]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : 1 + ‖x‖ ^ 2 ≤ 2 := by
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)] at h2
    nlinarith [norm_nonneg x]
  · refine Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x] : 1 + ‖x‖ ^ 2 ≤ 2)

/-- `smoothedBallG` satisfies `AssumpG` with `D = 1`, `Lg = 1`, `lg = 1`. -/
theorem smoothedBall_assumpG {d : ℕ} :
    AssumpG (smoothedBallG (d := d)) smoothedBallGradG 1 1 1 := by
  refine ⟨one_pos, zero_le_one, zero_le_one, fun _ ↦ ?_, fun _ ↦ ?_, fun _ x y ↦ ?_,
    ?_, ?_, 0, ((1 + (2 : ℝ) ^ 2) * Real.sqrt (1 + 2 ^ 2))⁻¹, by positivity,
    Metric.ball 0 2, Metric.isOpen_ball, ?_, ?_⟩
  · exact convexOn_sqrt_one_add_norm_sq.sub (concaveOn_const _ convex_univ)
  · refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · simpa [smoothedBallG_def, smoothedBallGradG_apply] using
        (hasLipschitzGrad_sqrt_one_add_norm_sq.hasFDerivAt x).sub_const (Real.sqrt 2)
    · simpa [smoothedBallGradG_apply, one_mul] using
        hasLipschitzGrad_sqrt_one_add_norm_sq.lipschitz x y
  · simpa [smoothedBallG_apply, one_mul] using lipschitz_sqrt_one_add_norm_sq x y
  · exact ⟨0, by rw [feasibleSet_smoothedBallG]; exact Metric.mem_closedBall_self zero_le_one⟩
  · rw [feasibleSet_smoothedBallG]
  · calc frontier (feasibleSet (smoothedBallG (d := d)))
        ⊆ feasibleSet smoothedBallG := (isClosed_feasibleSet fun _ ↦ by
            rw [smoothedBallG_def]
            exact hasLipschitzGrad_sqrt_one_add_norm_sq.continuous.sub
              continuous_const).frontier_subset
      _ = Metric.closedBall 0 1 := feasibleSet_smoothedBallG
      _ ⊆ Metric.ball 0 2 := Metric.closedBall_subset_ball one_lt_two
  · have hsc := strongConvexOn_sqrt_one_add_norm_sq (H := EuclideanSpace ℝ (Fin d))
      (by norm_num : (0 : ℝ) ≤ 2)
    refine ⟨convex_ball 0 2, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h2 := hsc.2 (Metric.ball_subset_closedBall hx) (Metric.ball_subset_closedBall hy)
      ha hb hab
    simp only [smoothedBallG_apply, smul_eq_mul] at h2 ⊢
    linarith [show a * Real.sqrt 2 + b * Real.sqrt 2 = Real.sqrt 2 by
      rw [← add_mul, hab, one_mul]]

/-- `smoothedBallG` satisfies `AssumpLICQ` on `Metric.closedBall 0 R` for every `R : ℝ` with
singular-value constant `sigma0 = 1 / Real.sqrt 2`. -/
theorem smoothedBall_assumpLICQ {d : ℕ} (R : ℝ) :
    AssumpLICQ (smoothedBallG (d := d)) smoothedBallGradG R (1 / Real.sqrt 2) := by
  refine ⟨by positivity, fun x _ I hI u ↦ ?_⟩
  by_cases hI0 : (0 : Fin 1) ∈ I
  · have hnorm1 : 1 ≤ ‖x‖ := by
      have hg0 := hI 0 hI0
      simp only [smoothedBallG_apply, sub_nonneg] at hg0
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hg0 2
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)] at hsq
      nlinarith [norm_nonneg x]
    have hgrad_sq : 1 / 2 ≤ ‖smoothedBallGradG 0 x‖ ^ 2 := by
      rw [smoothedBallGradG_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        (Real.sqrt_nonneg _)), mul_pow, inv_pow, Real.sq_sqrt (by positivity),
        inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖x‖, show 1 ≤ ‖x‖ ^ 2 by nlinarith]
    have huniv : (Finset.univ : Finset {i // i ∈ I}) = {⟨0, hI0⟩} := by
      ext ⟨i, hi⟩; fin_cases i; simp
    rw [show (∑ i : {i // i ∈ I}, u i ^ 2) = (u ⟨0, hI0⟩) ^ 2 by rw [huniv, Finset.sum_singleton],
      show (∑ i : {i // i ∈ I}, u i • smoothedBallGradG i.1 x) =
        u ⟨0, hI0⟩ • smoothedBallGradG 0 x by rw [huniv, Finset.sum_singleton],
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      show (1 / Real.sqrt 2) ^ 2 = 1 / 2 by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]]
    nlinarith [sq_nonneg (u ⟨0, hI0⟩)]
  · have hemp : IsEmpty {i // i ∈ I} := ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hI0 hi⟩
    simp

/-- Non-degenerate 2D benchmark witness satisfying `AssumpF`, `AssumpG`, `AssumpLICQ`,
`IsStronglyMonotoneOperatorOn Set.univ 1 id`, unique VI solution `0`, and exterior VI positivity
`0 ≤ ⟪id 0, z - 0⟫_ℝ` on `Metric.closedBall 0 3`. -/
theorem unitDiskStrongWitness :
    AssumpF (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 3 3 ∧
      AssumpG (smoothedBallG (d := 2)) smoothedBallGradG 1 1 1 ∧
      AssumpLICQ (smoothedBallG (d := 2)) smoothedBallGradG 3 (1 / Real.sqrt 2) ∧
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ 1
        (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      GameTheory.IsVariationalInequalitySol (feasibleSet (smoothedBallG (d := 2))) id 0 ∧
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3, 0 ≤ ⟪id 0, z - 0⟫_ℝ := by
  refine ⟨⟨by norm_num, fun x _ y _ ↦ ?_, continuous_id, fun x hx ↦ ?_⟩,
    smoothedBall_assumpG, smoothedBall_assumpLICQ 3, fun x _ y _ ↦ ?_, ?_, fun z _ ↦ by simp⟩
  · simp
  · simpa [Metric.mem_closedBall, dist_zero_right] using hx
  · simp
  · exact ⟨by rw [feasibleSet_smoothedBallG]; exact Metric.mem_closedBall_self zero_le_one,
      fun y _ ↦ by simp⟩

end SmoothedBall

private lemma norm_add_sq_le_two_mul_sq_add_two_mul_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b : H) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b; have h2 := norm_sub_sq_real a b
  linarith [sq_nonneg ‖a - b‖]

/-! ### Repaired Eventual Projection Inactivity Lemma -/

section ProjInactive

variable {d m : ℕ}

/-- Repaired eventual projection inactivity lemma: assuming `AssumpF`, `AssumpG`, `mu`-strong
monotonicity on `Set.univ`, safeguard `R > 2 * D`, horizon `T ≥ 1`, and the exterior variational
inequality `0 ≤ ⟪F xStar, z - xStar⟫_ℝ` for all `z ∈ Metric.closedBall 0 R`, the ball projection
in the strongly monotone primal gradient iterates is inactive (`‖y (t + 1)‖ ≤ R` and
`TauCeti.projClosedBall 0 R (y (t + 1)) = y (t + 1)`) for every `t` with `T₁ ≤ t < T`. -/
theorem lem_proj_inactive_repaired
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg mu : ℝ} {T : ℕ}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg)
    (hstrongF : GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F) (hmu : 0 < mu)
    (hR : 2 * D < R) (hT : 1 ≤ T)
    {x y v : ℕ → EuclideanSpace ℝ (Fin d)} (hx0 : x 0 ∈ feasibleSet g)
    (hy : ∀ t, t < T → y (t + 1) = x t + (1 / (mu * ((t : ℝ) + 1))) • v t)
    (hx : ∀ t, t < T → x (t + 1) = TauCeti.projClosedBall 0 R (y (t + 1)))
    (hv : ∀ t, t < T → IsApproxQP F g gradG (2 * mu) (4 * LF + 4 * mu * R)
      (LF ^ 2 / (T : ℝ) ^ 2) (x t) (v t))
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar)
    (hxStar_ext : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      0 ≤ ⟪F xStar, z - xStar⟫_ℝ) :
    let V := 4 * LF + 4 * mu * R
    let C' := 2 * ‖x 0 - xStar‖ ^ 2 + 3 * V ^ 2 / mu ^ 2 + 8 * R * LF / mu
    let T₁ := max (Nat.ceil (4 * C' / D ^ 2)) (max (Nat.ceil (V / (mu * (R - 3 * D / 2)))) 1)
    ∀ t, T₁ ≤ t → t < T →
      ‖y (t + 1)‖ ≤ R ∧ TauCeti.projClosedBall 0 R (y (t + 1)) = y (t + 1) := by
  intro V C' T₁ t htT1 htT
  have hDR : D ≤ R := by linarith [hg.D_pos]
  have hR_pos : 0 < R := by linarith [hg.D_pos]
  have hx_ball : ∀ s, s ≤ T → x s ∈ Metric.closedBall 0 R := fun s hs ↦ by
    cases s with
    | zero => exact Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall hx0)
    | succ k => rw [hx k hs]; exact TauCeti.mem_closedBall_projClosedBall hR_pos.le _
  have hxStar_ball : xStar ∈ Metric.closedBall 0 R :=
    Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall hxStar.1)
  have hxStar_norm : ‖xStar‖ ≤ D := hg.norm_le_D hxStar.1
  have hstep_sq : ∀ s, s < T →
      ‖y (s + 1) - xStar‖ ^ 2 ≤
        (1 - 2 / ((s : ℝ) + 1)) * ‖x s - xStar‖ ^ 2 +
          V ^ 2 / (mu ^ 2 * ((s : ℝ) + 1) ^ 2) +
          4 * R * LF / (mu * (T : ℝ) * ((s : ℝ) + 1)) := by
    intro s hs
    have hxs_ball : x s ∈ Metric.closedBall 0 R := hx_ball s hs.le
    have hxs_norm : ‖x s‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxs_ball
    have hvi := approxQP_vi_ineq hg.convex (fun i ↦ (hg.smooth i).hasFDerivAt (x s))
      (by linarith) (hF.norm_le hxs_ball) (by linarith [hF.nonneg]) hxStar.1
      (hxStar_norm.trans hDR) hxs_norm (hv s hs) hxStar.1 (hxStar_norm.trans hDR)
    have hT_pos : (0 : ℝ) < T := by positivity
    have hsqrt_eps : Real.sqrt (LF ^ 2 / (T : ℝ) ^ 2) = LF / (T : ℝ) := by
      rw [← div_pow, Real.sqrt_sq (div_nonneg hF.nonneg hT_pos.le)]
    rw [hsqrt_eps] at hvi
    have hstr := hstrongF (x s) (mem_univ _) xStar (mem_univ _)
    have hext := hxStar_ext (x s) hxs_ball
    rw [inner_sub_left] at hstr
    have hneg : ⟪v s, x s - xStar⟫_ℝ = -⟪v s, xStar - x s⟫_ℝ := by
      rw [← neg_sub xStar (x s), inner_neg_right]
    have hv_inner : ⟪x s - xStar, v s⟫_ℝ ≤ -mu * ‖x s - xStar‖ ^ 2 + 2 * R * (LF / (T : ℝ)) := by
      rw [real_inner_comm]; linarith
    let eta := 1 / (mu * ((s : ℝ) + 1))
    have hys : y (s + 1) - xStar = (x s - xStar) + eta • v s := by rw [hy s hs]; abel
    have h1 : 2 * eta * ⟪x s - xStar, v s⟫_ℝ ≤
        2 * eta * (-mu * ‖x s - xStar‖ ^ 2 + 2 * R * (LF / (T : ℝ))) :=
      mul_le_mul_of_nonneg_left hv_inner (by positivity)
    have h2 : (eta * ‖v s‖) ^ 2 ≤ eta ^ 2 * V ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv s hs).2.1.2 2)
        (sq_nonneg _)
    have hs1 : ((s : ℝ) + 1) ≠ 0 := by positivity
    have hc1 : 1 - 2 * eta * mu = 1 - 2 / ((s : ℝ) + 1) := by
      dsimp only [eta]; field_simp [hmu.ne', hs1]
    have hc2 : eta ^ 2 * V ^ 2 = V ^ 2 / (mu ^ 2 * ((s : ℝ) + 1) ^ 2) := by
      dsimp only [eta]; field_simp [hmu.ne', hs1]
    have hc3 : 4 * eta * R * (LF / (T : ℝ)) = 4 * R * LF / (mu * (T : ℝ) * ((s : ℝ) + 1)) := by
      dsimp only [eta]; field_simp [hmu.ne', hs1, hT_pos.ne']
    calc ‖y (s + 1) - xStar‖ ^ 2
        = ‖x s - xStar‖ ^ 2 + 2 * eta * ⟪x s - xStar, v s⟫_ℝ + (eta * ‖v s‖) ^ 2 := by
          rw [hys, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ eta),
            real_inner_smul_right]; ring
      _ ≤ ‖x s - xStar‖ ^ 2 + 2 * eta * (-mu * ‖x s - xStar‖ ^ 2 + 2 * R * (LF / (T : ℝ))) +
            eta ^ 2 * V ^ 2 := by linarith
      _ = (1 - 2 * eta * mu) * ‖x s - xStar‖ ^ 2 + eta ^ 2 * V ^ 2 +
            4 * eta * R * (LF / (T : ℝ)) := by ring
      _ = _ := by rw [hc1, hc2, hc3]
  have he_bound : ∀ s, 1 ≤ s → s ≤ T →
      (s : ℝ) ^ 2 * ‖x s - xStar‖ ^ 2 ≤
        2 * ‖x 0 - xStar‖ ^ 2 + 2 * V ^ 2 / mu ^ 2 +
          ((s : ℝ) - 1) * (V ^ 2 / mu ^ 2 + 8 * R * LF / mu) := by
    intro s hs1 hsT
    induction s with
    | zero => omega
    | succ k ih =>
        rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hs1) with hk0 | hk1
        · subst hk0
          have hy1 : y 1 - xStar = (x 0 - xStar) + mu⁻¹ • v 0 := by
            rw [hy 0 hT]; simp only [Nat.cast_zero, zero_add, mul_one, one_div]; abel
          have hnonexp : ‖x 1 - xStar‖ ^ 2 ≤ ‖y 1 - xStar‖ ^ 2 := by
            rw [hx 0 hT]; exact TauCeti.norm_projClosedBall_sub_sq_le 0 R (y 1) hxStar_ball
          have hnorm_v0 : ‖mu⁻¹ • v 0‖ ^ 2 ≤ V ^ 2 / mu ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hv 0 hT).2.1.2 2) (by positivity)
          have h2sq := norm_add_sq_le_two_mul_sq_add_two_mul_sq (x 0 - xStar) (mu⁻¹ • v 0)
          rw [← hy1] at h2sq
          have hmul2 : 2 * ‖mu⁻¹ • v 0‖ ^ 2 ≤ 2 * V ^ 2 / mu ^ 2 := by
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnorm_v0 zero_le_two
          simp only [Nat.zero_add, Nat.cast_one, one_pow, one_mul, sub_self, zero_mul, add_zero]
          linarith
        · have hkT : k < T := lt_of_lt_of_le (Nat.lt_succ_self k) hsT
          have ihk := ih hk1 hkT.le
          have hnonexp : ‖x (k + 1) - xStar‖ ^ 2 ≤ ‖y (k + 1) - xStar‖ ^ 2 := by
            rw [hx k hkT]; exact TauCeti.norm_projClosedBall_sub_sq_le 0 R (y (k + 1)) hxStar_ball
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hmul := mul_le_mul_of_nonneg_left (hnonexp.trans (hstep_sq k hkT))
            (sq_nonneg ((k : ℝ) + 1))
          have hc1 : ((k : ℝ) + 1) ^ 2 * (1 - 2 / ((k : ℝ) + 1)) = (k : ℝ) ^ 2 - 1 := by
            field_simp [hk1_pos.ne']; ring
          have hc2 : ((k : ℝ) + 1) ^ 2 * (V ^ 2 / (mu ^ 2 * ((k : ℝ) + 1) ^ 2)) =
              V ^ 2 / mu ^ 2 := by field_simp [hk1_pos.ne']
          have hc3 : ((k : ℝ) + 1) ^ 2 * (4 * R * LF / (mu * (T : ℝ) * ((k : ℝ) + 1))) ≤
              8 * R * LF / mu := by
            have hT_pos : (0 : ℝ) < T := by positivity
            have heq : ((k : ℝ) + 1) ^ 2 * (4 * R * LF / (mu * (T : ℝ) * ((k : ℝ) + 1))) =
                (4 * R * LF / mu) * (((k : ℝ) + 1) / (T : ℝ)) := by
              field_simp [hk1_pos.ne', hT_pos.ne', hmu.ne']
            have hnn : 0 ≤ 4 * R * LF / mu := by have := hF.nonneg; positivity
            have h1 := mul_le_of_le_one_right hnn
              ((div_le_one hT_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hkT : (k : ℝ) + 1 ≤ T))
            have h2 : 4 * R * LF / mu ≤ 8 * R * LF / mu := by
              rw [show 8 * R * LF / mu = 2 * (4 * R * LF / mu) by ring]; linarith
            linarith
          have hdrop : ((k : ℝ) ^ 2 - 1) * ‖x k - xStar‖ ^ 2 ≤ (k : ℝ) ^ 2 * ‖x k - xStar‖ ^ 2 := by
            linarith [sq_nonneg ‖x k - xStar‖]
          rw [show (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 by push_cast; ring]
          calc ((k : ℝ) + 1) ^ 2 * ‖x (k + 1) - xStar‖ ^ 2
              ≤ ((k : ℝ) + 1) ^ 2 * ((1 - 2 / ((k : ℝ) + 1)) * ‖x k - xStar‖ ^ 2 +
                  V ^ 2 / (mu ^ 2 * ((k : ℝ) + 1) ^ 2) +
                  4 * R * LF / (mu * (T : ℝ) * ((k : ℝ) + 1))) := hmul
            _ = ((k : ℝ) ^ 2 - 1) * ‖x k - xStar‖ ^ 2 +
                  ((k : ℝ) + 1) ^ 2 * (V ^ 2 / (mu ^ 2 * ((k : ℝ) + 1) ^ 2)) +
                  ((k : ℝ) + 1) ^ 2 * (4 * R * LF / (mu * (T : ℝ) * ((k : ℝ) + 1))) := by
                rw [← hc1]; ring
            _ ≤ _ := by linarith
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans htT1)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have het := he_bound t ht1 htT.le
  have he_le_C : (t : ℝ) ^ 2 * ‖x t - xStar‖ ^ 2 ≤ C' * (t : ℝ) := by
    have hA_nn : 0 ≤ 2 * ‖x 0 - xStar‖ ^ 2 + 2 * V ^ 2 / mu ^ 2 := by
      have := hF.nonneg; positivity
    have hB_nn : 0 ≤ V ^ 2 / mu ^ 2 + 8 * R * LF / mu := by have := hF.nonneg; positivity
    have h1 := le_mul_of_one_le_right hA_nn (by exact_mod_cast ht1 : (1 : ℝ) ≤ t)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (t : ℝ) - 1 ≤ t) hB_nn
    have h3 : (2 * ‖x 0 - xStar‖ ^ 2 + 2 * V ^ 2 / mu ^ 2) * (t : ℝ) +
        (t : ℝ) * (V ^ 2 / mu ^ 2 + 8 * R * LF / mu) = C' * (t : ℝ) := by dsimp only [C']; ring
    linarith
  have hdist_sq : ‖x t - xStar‖ ^ 2 ≤ (D / 2) ^ 2 := by
    have h4C : 4 * C' / D ^ 2 ≤ (t : ℝ) := Nat.ceil_le.mp ((le_max_left _ _).trans htT1)
    have hC'_le : C' ≤ (D / 2) ^ 2 * (t : ℝ) := by
      have hmul := (div_le_iff₀ (sq_pos_of_pos hg.D_pos)).mp h4C; linarith
    exact le_of_mul_le_mul_left (by nlinarith) (sq_pos_of_pos ht_pos)
  have hdist_le : ‖x t - xStar‖ ≤ D / 2 := by
    nlinarith [norm_nonneg (x t - xStar), show 0 ≤ D / 2 by linarith [hg.D_pos]]
  have hxt_norm : ‖x t‖ ≤ 3 * D / 2 := by
    have := norm_add_le xStar (x t - xStar); rw [add_sub_cancel] at this; linarith
  have hstep_norm : (1 / (mu * ((t : ℝ) + 1))) * ‖v t‖ ≤ R - 3 * D / 2 := by
    have hR3D : 0 < R - 3 * D / 2 := by linarith [hg.D_pos]
    have hV_le : V ≤ (t : ℝ) * (mu * (R - 3 * D / 2)) := (div_le_iff₀ (mul_pos hmu hR3D)).mp
      (Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans htT1)))
    have hV_le1 : V ≤ ((t : ℝ) + 1) * (mu * (R - 3 * D / 2)) := by nlinarith
    have ht1_pos : 0 < mu * ((t : ℝ) + 1) := by positivity
    calc (1 / (mu * ((t : ℝ) + 1))) * ‖v t‖ ≤ V / (mu * ((t : ℝ) + 1)) := by
          rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (hv t htT).2.1.2 ht1_pos.le
      _ ≤ R - 3 * D / 2 := by rw [div_le_iff₀ ht1_pos]; linarith
  have hy_norm : ‖y (t + 1)‖ ≤ R := by
    rw [hy t htT]
    have hle := norm_add_le (x t) ((1 / (mu * ((t : ℝ) + 1))) • v t)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hle; linarith
  exact ⟨hy_norm, TauCeti.projClosedBall_of_norm_sub_le (by simpa using hy_norm)⟩

end ProjInactive

end Papers.arxiv_2609_32981
end
