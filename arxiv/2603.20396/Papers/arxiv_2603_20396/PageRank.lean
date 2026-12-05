module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Aksenov, Eve Bodnia, Michael H.
   Freedman, Michael Mulligan, "Compression is all you need: Modeling Mathematics",
   arXiv:2603.20396 (v1), https://arxiv.org/abs/2603.20396. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2603_20396.Defs

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Compression-Biased PageRank Stationary Theory

This module formalizes Section 5.1 (`\label{section_application_outlook}`,
`arxiv_version.tex:1305-1319`) of *Compression is all you need: Modeling Mathematics*
(`arXiv:2603.20396v1`) under standard Lean axioms:

- **Combined compression score**: `combinedCompression β T₀ I₀ = β * T₀ + (1 - β) * I₀`
  combining reductive compression `T₀` and deductive compression `I₀`.
- **Stochasticity and positivity of `pageRankTransition`**: nonnegativity, strict positivity under
  positive teleportation weight `J₀(v) > 0` and damping `α < 1`, and column-stochasticity
  `∑ v, P(v, u) = 1`.
- **PageRank operator and unique stationary distribution**: the Markov step operator
  `pageRankStep w J₀ α`, mass conservation `∑ v, pageRankStep w J₀ α π v = ∑ u, π u`, existence
  and uniqueness of the stationary probability distribution `π : Convexity.StdSimplex ℝ V`
  (`existsUnique_pageRankStationary`) via `ℓ¹` contraction on `PiLp 1`, strict positivity
  `π(v) > 0` when `J₀ > 0`, and the resulting load-bearing interest score `pageRankStationary`
  (`I₁(u) = π(u)`).

## Main declarations

- `Papers.arxiv_2603_20396.combinedCompression`, `combinedCompression_def`,
  `combinedCompression_nonneg`, `combinedCompression_pos`.
- `Papers.arxiv_2603_20396.pageRankTransition_nonneg`, `pageRankTransition_pos`,
  `sum_pageRankTransition_eq_one`.
- `Papers.arxiv_2603_20396.pageRankStep`, `pageRankStep_def`, `pageRankStep_nonneg`,
  `sum_pageRankStep`.
- `Papers.arxiv_2603_20396.existsUnique_pageRankStationary`, `pageRankStationary_pos`,
  `pageRankStationary`, `pageRankStationary_nonneg`, `sum_pageRankStationary_eq_one`,
  `pageRankStep_pageRankStationary`, `eq_pageRankStationary`, `pageRankStationary_apply_pos`.

## Source correspondence

- Section 5.1 (`\label{section_application_outlook}`, `arxiv_version.tex:1305-1319`):
  all declarations in this module.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2603_20396

/-! ### 1. Combined Compression Measure `J₀ = β T₀ + (1 - β) I₀` -/

/-- Parametric convex combination `J₀ = β * T₀ + (1 - β) * I₀` of reductive compression `T₀`
and deductive compression `I₀`. -/
def combinedCompression (β T₀ I₀ : ℝ) : ℝ :=
  β * T₀ + (1 - β) * I₀

/-- Definitional unfolding of `combinedCompression`. -/
theorem combinedCompression_def (β T₀ I₀ : ℝ) :
    combinedCompression β T₀ I₀ = β * T₀ + (1 - β) * I₀ := by
  unfold combinedCompression
  rfl

/-- Nonnegativity of `combinedCompression β T₀ I₀` for `β ∈ [0, 1]` and `T₀, I₀ ≥ 0`. -/
theorem combinedCompression_nonneg {β T₀ I₀ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hT₀ : 0 ≤ T₀) (hI₀ : 0 ≤ I₀) :
    0 ≤ combinedCompression β T₀ I₀ := by
  rw [combinedCompression_def]
  have h1 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  positivity

/-- Strict positivity of `combinedCompression β T₀ I₀` for `β ∈ (0, 1)` when `T₀, I₀ ≥ 0`
and at least one of `T₀` or `I₀` is strictly positive. -/
theorem combinedCompression_pos {β T₀ I₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hT₀ : 0 ≤ T₀) (hI₀ : 0 ≤ I₀)
    (hpos : 0 < T₀ ∨ 0 < I₀) :
    0 < combinedCompression β T₀ I₀ := by
  rw [combinedCompression_def]
  have h1 : 0 < 1 - β := sub_pos.mpr hβ1
  rcases hpos with hT | hI
  · exact add_pos_of_pos_of_nonneg (mul_pos hβ0 hT) (mul_nonneg h1.le hI₀)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hβ0.le hT₀) (mul_pos h1 hI)

/-! ### 2. Transition Matrix Properties (`P(v, u)`) -/

/-- Each biased PageRank transition entry `pageRankTransition w J₀ α v u` is nonnegative
when `0 ≤ α ≤ 1`, edge weights `w u` are nonnegative with positive out-weight sum, and
teleportation weights `J₀` are nonnegative with positive total mass. -/
theorem pageRankTransition_nonneg {V : Type*} [Fintype V]
    {w : V → V → ℝ} {J₀ : V → ℝ} {α : ℝ} {v u : V}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : ∀ x, 0 ≤ w u x) (hw_sum : 0 < ∑ x : V, w u x)
    (hJ₀ : ∀ x, 0 ≤ J₀ x) (hJ₀_sum : 0 < ∑ x : V, J₀ x) :
    0 ≤ pageRankTransition w J₀ α v u := by
  rw [pageRankTransition_def]
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  exact add_nonneg (mul_nonneg hα0 (div_nonneg (hw v) hw_sum.le))
    (mul_nonneg h1 (div_nonneg (hJ₀ v) hJ₀_sum.le))

/-- Strict positivity of `pageRankTransition w J₀ α v u` when `0 ≤ α < 1`, edge weights `w u`
are nonnegative with `0 < ∑ x, w u x`, `J₀` is nonnegative, and `0 < J₀ v`. -/
theorem pageRankTransition_pos {V : Type*} [Fintype V]
    {w : V → V → ℝ} {J₀ : V → ℝ} {α : ℝ} {v u : V}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw : ∀ x, 0 ≤ w u x) (hw_sum : 0 < ∑ x : V, w u x)
    (hJ₀_pos : 0 < J₀ v) (hJ₀ : ∀ x, 0 ≤ J₀ x) :
    0 < pageRankTransition w J₀ α v u := by
  rw [pageRankTransition_def]
  have hZ : 0 < ∑ x : V, J₀ x :=
    Finset.sum_pos' (fun x _ ↦ hJ₀ x) ⟨v, Finset.mem_univ v, hJ₀_pos⟩
  have ht1 : 0 ≤ α * (w u v / ∑ x : V, w u x) :=
    mul_nonneg hα0 (div_nonneg (hw v) hw_sum.le)
  have ht2 : 0 < (1 - α) * (J₀ v / ∑ x : V, J₀ x) :=
    mul_pos (sub_pos.mpr hα1) (div_pos hJ₀_pos hZ)
  linarith

/-- Column-stochasticity of the biased PageRank transition matrix:
`∑ v, pageRankTransition w J₀ α v u = 1` whenever `∑ x, w u x ≠ 0` and `∑ x, J₀ x ≠ 0`. -/
theorem sum_pageRankTransition_eq_one {V : Type*} [Fintype V]
    {w : V → V → ℝ} {J₀ : V → ℝ} (α : ℝ) {u : V}
    (hw_sum : ∑ x : V, w u x ≠ 0) (hJ₀_sum : ∑ x : V, J₀ x ≠ 0) :
    ∑ v : V, pageRankTransition w J₀ α v u = 1 := by
  simp_rw [pageRankTransition_def, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  rw [div_self hw_sum, div_self hJ₀_sum]
  ring

/-! ### 3. PageRank Step Operator and Unique Stationary Distribution -/

/-- One step of the biased PageRank Markov operator `(P π)(v) = ∑ u, P(v, u) * π(u)`. -/
noncomputable def pageRankStep {V : Type*} [Fintype V]
    (w : V → V → ℝ) (J₀ : V → ℝ) (α : ℝ) (π : V → ℝ) (v : V) : ℝ :=
  ∑ u : V, pageRankTransition w J₀ α v u * π u

/-- Definitional unfolding of `pageRankStep`. -/
theorem pageRankStep_def {V : Type*} [Fintype V]
    (w : V → V → ℝ) (J₀ : V → ℝ) (α : ℝ) (π : V → ℝ) (v : V) :
    pageRankStep w J₀ α π v = ∑ u : V, pageRankTransition w J₀ α v u * π u := by
  unfold pageRankStep
  rfl

/-- `pageRankStep` preserves nonnegativity when `0 ≤ α ≤ 1`, edge weights `w` have nonnegative
entries and positive out-weight sums, and `J₀` has nonnegative entries and positive total mass. -/
theorem pageRankStep_nonneg {V : Type*} [Fintype V]
    {w : V → V → ℝ} {J₀ : V → ℝ} {α : ℝ} {π : V → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : ∀ u v, 0 ≤ w u v) (hw_sum : ∀ u, 0 < ∑ x : V, w u x)
    (hJ₀ : ∀ v, 0 ≤ J₀ v) (hJ₀_sum : 0 < ∑ x : V, J₀ x)
    (hπ : ∀ u, 0 ≤ π u) (v : V) :
    0 ≤ pageRankStep w J₀ α π v := by
  rw [pageRankStep_def]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg
    (pageRankTransition_nonneg hα0 hα1 (hw u) (hw_sum u) hJ₀ hJ₀_sum) (hπ u)

/-- Total-mass conservation of `pageRankStep`:
`∑ v, pageRankStep w J₀ α π v = ∑ u, π u` whenever out-weight sums and `∑ x, J₀ x` are nonzero. -/
theorem sum_pageRankStep {V : Type*} [Fintype V]
    {w : V → V → ℝ} {J₀ : V → ℝ} (α : ℝ) (π : V → ℝ)
    (hw_sum : ∀ u, ∑ x : V, w u x ≠ 0) (hJ₀_sum : ∑ x : V, J₀ x ≠ 0) :
    ∑ v : V, pageRankStep w J₀ α π v = ∑ u : V, π u := by
  simp_rw [pageRankStep_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_mul, sum_pageRankTransition_eq_one α (hw_sum u) hJ₀_sum, one_mul]

private noncomputable def stdSimplexOfVec {V : Type*} [Fintype V]
    (π : V → ℝ) (hnonneg : ∀ v, 0 ≤ π v) (hsum : ∑ v : V, π v = 1) :
    Convexity.StdSimplex ℝ V where
  weights := Finsupp.equivFunOnFinite.symm π
  nonneg := fun v ↦ by simpa using hnonneg v
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using hsum

private theorem stdSimplexOfVec_weights_apply {V : Type*} [Fintype V]
    (π : V → ℝ) (hnonneg : ∀ v, 0 ≤ π v) (hsum : ∑ v : V, π v = 1) (v : V) :
    (stdSimplexOfVec π hnonneg hsum).weights v = π v := by
  simp [stdSimplexOfVec]

private noncomputable def pageRankAffineLp {V : Type*} [Fintype V]
    (w : V → V → ℝ) (J₀ : V → ℝ) (α : ℝ)
    (x : PiLp 1 (fun _ : V ↦ ℝ)) : PiLp 1 (fun _ : V ↦ ℝ) :=
  WithLp.toLp 1 fun v ↦
    ∑ u : V, α * (w u v / ∑ z : V, w u z) * x.ofLp u +
      (1 - α) * (J₀ v / ∑ z : V, J₀ z)

private theorem pageRankAffineLp_eq_step_of_sum_eq_one {V : Type*} [Fintype V]
    (w : V → V → ℝ) (J₀ : V → ℝ) (α : ℝ)
    {x : PiLp 1 (fun _ : V ↦ ℝ)} (hx : ∑ u : V, x.ofLp u = 1) :
    (pageRankAffineLp w J₀ α x).ofLp = pageRankStep w J₀ α x.ofLp := by
  ext v
  simp only [pageRankAffineLp, WithLp.ofLp_toLp, pageRankStep_def, pageRankTransition_def]
  simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hx, mul_one]

private theorem contractingWith_pageRankAffineLp {V : Type*} [Fintype V]
    {w : V → V → ℝ} (J₀ : V → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw : ∀ u v, 0 ≤ w u v) (hw_sum : ∀ u, 0 < ∑ z : V, w u z) :
    let K : ℝ≥0 := ⟨α, hα0⟩
    ContractingWith K (pageRankAffineLp w J₀ α) := by
  let K : ℝ≥0 := ⟨α, hα0⟩
  have hK_lt : K < 1 := by exact_mod_cast hα1
  refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (pageRankAffineLp w J₀ α x) (pageRankAffineLp w J₀ α y) ≤ α * dist x y
  rw [PiLp.dist_eq_of_L1, PiLp.dist_eq_of_L1]
  simp only [pageRankAffineLp, Real.dist_eq]
  have hdiff : ∀ v : V,
      |((WithLp.toLp 1 fun v' ↦
          ∑ u : V, α * (w u v' / ∑ z : V, w u z) * x.ofLp u +
            (1 - α) * (J₀ v' / ∑ z : V, J₀ z)).ofLp v) -
        ((WithLp.toLp 1 fun v' ↦
          ∑ u : V, α * (w u v' / ∑ z : V, w u z) * y.ofLp u +
            (1 - α) * (J₀ v' / ∑ z : V, J₀ z)).ofLp v)| ≤
        ∑ u : V, α * (w u v / ∑ z : V, w u z) * |x.ofLp u - y.ofLp u| := fun v ↦ by
    simp only [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    calc
      |∑ u : V, α * (w u v / ∑ z : V, w u z) * (x.ofLp u - y.ofLp u)|
        ≤ ∑ u : V, |α * (w u v / ∑ z : V, w u z) * (x.ofLp u - y.ofLp u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : V, α * (w u v / ∑ z : V, w u z) * |x.ofLp u - y.ofLp u| := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hnonneg : 0 ≤ α * (w u v / ∑ z : V, w u z) :=
            mul_nonneg hα0 (div_nonneg (hw u v) (hw_sum u).le)
          rw [abs_mul, abs_of_nonneg hnonneg]
  calc
    ∑ v : V, |((WithLp.toLp 1 fun v' ↦
        ∑ u : V, α * (w u v' / ∑ z : V, w u z) * x.ofLp u +
          (1 - α) * (J₀ v' / ∑ z : V, J₀ z)).ofLp v) -
      ((WithLp.toLp 1 fun v' ↦
        ∑ u : V, α * (w u v' / ∑ z : V, w u z) * y.ofLp u +
          (1 - α) * (J₀ v' / ∑ z : V, J₀ z)).ofLp v)|
      ≤ ∑ v : V, ∑ u : V, α * (w u v / ∑ z : V, w u z) * |x.ofLp u - y.ofLp u| :=
        Finset.sum_le_sum fun v _ ↦ hdiff v
    _ = ∑ u : V, ∑ v : V, α * (w u v / ∑ z : V, w u z) * |x.ofLp u - y.ofLp u| :=
        Finset.sum_comm
    _ = α * ∑ u : V, |x.ofLp u - y.ofLp u| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
        rw [div_self (hw_sum u).ne', one_mul]
    _ = α * ∑ u : V, |x u - y u| := rfl

/-- Existence and uniqueness of the stationary PageRank distribution on a nonempty finite
dependency graph `V`: when `0 ≤ α < 1`, edge weights `w` are nonnegative with positive
out-weight sums `∑ x, w u x > 0`, and teleportation weights `J₀` are nonnegative with
`∑ x, J₀ x > 0`, there exists a unique probability distribution `π : Convexity.StdSimplex ℝ V`
satisfying `pageRankStep w J₀ α π.weights = π.weights`. -/
theorem existsUnique_pageRankStationary {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} {J₀ : V → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw : ∀ u v, 0 ≤ w u v) (hw_sum : ∀ u, 0 < ∑ x : V, w u x)
    (hJ₀ : ∀ v, 0 ≤ J₀ v) (hJ₀_sum : 0 < ∑ x : V, J₀ x) :
    ∃! π : Convexity.StdSimplex ℝ V, pageRankStep w J₀ α π.weights = π.weights := by
  let s : Set (PiLp 1 (fun _ : V ↦ ℝ)) :=
    {x | (∀ v, 0 ≤ x.ofLp v) ∧ ∑ v : V, x.ofLp v = 1}
  have hcont_eval : ∀ v : V, Continuous (fun x : PiLp 1 (fun _ : V ↦ ℝ) ↦ x.ofLp v) :=
    fun v ↦ (continuous_apply v).comp (PiLp.continuous_ofLp 1 (fun _ : V ↦ ℝ))
  have hcont_sum : ∀ u : Finset V,
      Continuous (fun x : PiLp 1 (fun _ : V ↦ ℝ) ↦ ∑ v ∈ u, x.ofLp v) := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact Continuous.add (hcont_eval a) ih
  have hs_closed : IsClosed s := by
    have heq_s : s = (⋂ v : V, {x | 0 ≤ x.ofLp v}) ∩ {x | ∑ v : V, x.ofLp v = 1} := by
      ext x
      simp [s]
    rw [heq_s]
    exact (isClosed_iInter fun v ↦ isClosed_le continuous_const (hcont_eval v)).inter
      (isClosed_eq (hcont_sum Finset.univ) continuous_const)
  have hs_complete : IsComplete s := hs_closed.isComplete
  have hs_maps : Set.MapsTo (pageRankAffineLp w J₀ α) s s := by
    rintro x ⟨hx_nonneg, hx_sum⟩
    have hstep := pageRankAffineLp_eq_step_of_sum_eq_one w J₀ α hx_sum
    refine ⟨fun v ↦ ?_, ?_⟩
    · rw [congrFun hstep v]
      exact pageRankStep_nonneg hα0 hα1.le hw hw_sum hJ₀ hJ₀_sum hx_nonneg v
    · rw [hstep, sum_pageRankStep α x.ofLp (fun u ↦ (hw_sum u).ne') hJ₀_sum.ne', hx_sum]
  have hT := contractingWith_pageRankAffineLp J₀ hα0 hα1 hw hw_sum
  let p₀ : Convexity.StdSimplex ℝ V := Convexity.StdSimplex.single (Classical.arbitrary V)
  let x₀ : PiLp 1 (fun _ : V ↦ ℝ) := WithLp.toLp 1 p₀.weights
  have hx₀ : x₀ ∈ s := ⟨fun v ↦ p₀.weights_nonneg v, p₀.total_of_fintype⟩
  let xStar := ContractingWith.efixedPoint' (pageRankAffineLp w J₀ α) hs_complete hs_maps
    (hT.restrict hs_maps) x₀ hx₀ (edist_ne_top _ _)
  have hxStar_mem : xStar ∈ s :=
    ContractingWith.efixedPoint_mem' hs_complete hs_maps (hT.restrict hs_maps) hx₀
      (edist_ne_top _ _)
  have hxStar_fix : Function.IsFixedPt (pageRankAffineLp w J₀ α) xStar :=
    ContractingWith.efixedPoint_isFixedPt' hs_complete hs_maps (hT.restrict hs_maps) hx₀
      (edist_ne_top _ _)
  let πStar : Convexity.StdSimplex ℝ V := stdSimplexOfVec xStar.ofLp hxStar_mem.1 hxStar_mem.2
  have hπStar_coe : (πStar.weights : V → ℝ) = xStar.ofLp := by
    ext v
    exact stdSimplexOfVec_weights_apply xStar.ofLp hxStar_mem.1 hxStar_mem.2 v
  refine ⟨πStar, ?_, ?_⟩
  · dsimp only
    rw [hπStar_coe]
    have hstep := pageRankAffineLp_eq_step_of_sum_eq_one w J₀ α hxStar_mem.2
    exact hstep.symm.trans (congrArg WithLp.ofLp hxStar_fix)
  · intro π hπ_fix
    have hfix_π : Function.IsFixedPt (pageRankAffineLp w J₀ α) (WithLp.toLp 1 π.weights) := by
      apply WithLp.ofLp_injective 1
      rw [pageRankAffineLp_eq_step_of_sum_eq_one w J₀ α π.total_of_fintype]
      exact hπ_fix
    have heq_lp := congrArg WithLp.ofLp (hT.fixedPoint_unique' hfix_π hxStar_fix)
    rw [← Convexity.StdSimplex.weights_inj]
    ext v
    calc
      π.weights v = (WithLp.toLp 1 (π.weights : V → ℝ)).ofLp v := rfl
      _ = xStar.ofLp v := congrFun heq_lp v
      _ = πStar.weights v := (congrFun hπStar_coe v).symm

/-- Every node receives strictly positive stationary PageRank mass `0 < π.weights v` whenever
`0 ≤ α < 1`, out-weight sums are positive, and every node has strictly positive teleportation
weight `0 < J₀ v`. -/
theorem pageRankStationary_pos {V : Type*} [Fintype V]
    {w : V → V → ℝ} {J₀ : V → ℝ} {α : ℝ} {π : Convexity.StdSimplex ℝ V}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw : ∀ u v, 0 ≤ w u v) (hw_sum : ∀ u, 0 < ∑ x : V, w u x)
    (hJ₀ : ∀ v, 0 < J₀ v)
    (hfix : pageRankStep w J₀ α π.weights = π.weights) :
    ∀ v : V, 0 < π.weights v := by
  have hπ_nonneg : ∀ u, 0 ≤ π.weights u := fun u ↦ π.weights_nonneg u
  have hπ_sum : ∑ u : V, π.weights u = 1 := π.total_of_fintype
  obtain ⟨u₀, _, hu₀_pos⟩ : ∃ u₀ ∈ (Finset.univ : Finset V), 0 < π.weights u₀ := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ u : V, π.weights u ≤ 0 := Finset.sum_nonpos hall
    linarith
  intro v
  have hv_eq : π.weights v = ∑ u : V, pageRankTransition w J₀ α v u * π.weights u := by
    simpa [pageRankStep_def] using (congrFun hfix v).symm
  rw [hv_eq]
  refine Finset.sum_pos' (fun u _ ↦ ?_) ⟨u₀, Finset.mem_univ u₀, ?_⟩
  · have hZ : 0 < ∑ x : V, J₀ x :=
      Finset.sum_pos' (fun x _ ↦ (hJ₀ x).le) ⟨v, Finset.mem_univ v, hJ₀ v⟩
    exact mul_nonneg
      (pageRankTransition_nonneg hα0 hα1.le (hw u) (hw_sum u) (fun x ↦ (hJ₀ x).le) hZ)
      (hπ_nonneg u)
  · exact mul_pos
      (pageRankTransition_pos hα0 hα1 (hw u₀) (hw_sum u₀) (hJ₀ v) (fun x ↦ (hJ₀ x).le))
      hu₀_pos

/-- Stationary PageRank interest score `I₁(u) = π(u)` on a finite dependency graph `V`,
evaluating the unique stationary distribution `π : Convexity.StdSimplex ℝ V` of
`pageRankStep w J₀ α` when one exists (and `0` otherwise). -/
noncomputable def pageRankStationary {V : Type*} [Fintype V]
    (w : V → V → ℝ) (J₀ : V → ℝ) (α : ℝ) : V → ℝ := by
  classical
  exact if h : ∃ π : Convexity.StdSimplex ℝ V, pageRankStep w J₀ α π.weights = π.weights then
    (Classical.choose h).weights
  else
    0

private theorem exists_stationary_aux {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} {J₀ : V → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw : ∀ u v, 0 ≤ w u v) (hw_sum : ∀ u, 0 < ∑ x : V, w u x)
    (hJ₀ : ∀ v, 0 ≤ J₀ v) (hJ₀_sum : 0 < ∑ x : V, J₀ x) :
    ∃ π : Convexity.StdSimplex ℝ V, pageRankStep w J₀ α π.weights = π.weights := by
  obtain ⟨π, hπ, _⟩ := existsUnique_pageRankStationary hα0 hα1 hw hw_sum hJ₀ hJ₀_sum
  exact ⟨π, hπ⟩

/-- Nonnegativity of `pageRankStationary w J₀ α v`. -/
theorem pageRankStationary_nonneg {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} {J₀ : V → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw : ∀ u v, 0 ≤ w u v) (hw_sum : ∀ u, 0 < ∑ x : V, w u x)
    (hJ₀ : ∀ v, 0 ≤ J₀ v) (hJ₀_sum : 0 < ∑ x : V, J₀ x) (v : V) :
    0 ≤ pageRankStationary w J₀ α v := by
  have hex := exists_stationary_aux hα0 hα1 hw hw_sum hJ₀ hJ₀_sum
  unfold pageRankStationary
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose hex).weights_nonneg v

/-- Total probability `∑ v, pageRankStationary w J₀ α v = 1`. -/
theorem sum_pageRankStationary_eq_one {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} {J₀ : V → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw : ∀ u v, 0 ≤ w u v) (hw_sum : ∀ u, 0 < ∑ x : V, w u x)
    (hJ₀ : ∀ v, 0 ≤ J₀ v) (hJ₀_sum : 0 < ∑ x : V, J₀ x) :
    ∑ v : V, pageRankStationary w J₀ α v = 1 := by
  have hex := exists_stationary_aux hα0 hα1 hw hw_sum hJ₀ hJ₀_sum
  unfold pageRankStationary
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose hex).total_of_fintype

/-- Fixed-point equation
`pageRankStep w J₀ α (pageRankStationary w J₀ α) = pageRankStationary w J₀ α`. -/
theorem pageRankStep_pageRankStationary {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} {J₀ : V → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw : ∀ u v, 0 ≤ w u v) (hw_sum : ∀ u, 0 < ∑ x : V, w u x)
    (hJ₀ : ∀ v, 0 ≤ J₀ v) (hJ₀_sum : 0 < ∑ x : V, J₀ x) :
    pageRankStep w J₀ α (pageRankStationary w J₀ α) = pageRankStationary w J₀ α := by
  have hex := exists_stationary_aux hα0 hα1 hw hw_sum hJ₀ hJ₀_sum
  unfold pageRankStationary
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Uniqueness characterization of `pageRankStationary`: any probability vector `π : V → ℝ`
(`∀ v, 0 ≤ π v`, `∑ v, π v = 1`) satisfying `pageRankStep w J₀ α π = π` equals
`pageRankStationary w J₀ α`. -/
theorem eq_pageRankStationary {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} {J₀ : V → ℝ} {α : ℝ} {π : V → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw : ∀ u v, 0 ≤ w u v) (hw_sum : ∀ u, 0 < ∑ x : V, w u x)
    (hJ₀ : ∀ v, 0 ≤ J₀ v) (hJ₀_sum : 0 < ∑ x : V, J₀ x)
    (hπ_nonneg : ∀ v, 0 ≤ π v) (hπ_sum : ∑ v : V, π v = 1)
    (hfix : pageRankStep w J₀ α π = π) :
    π = pageRankStationary w J₀ α := by
  obtain ⟨π₀, _, huniq⟩ := existsUnique_pageRankStationary hα0 hα1 hw hw_sum hJ₀ hJ₀_sum
  let p₁ := stdSimplexOfVec π hπ_nonneg hπ_sum
  have hp₁_coe : (p₁.weights : V → ℝ) = π := by
    ext v
    exact stdSimplexOfVec_weights_apply π hπ_nonneg hπ_sum v
  let p₂ := stdSimplexOfVec (pageRankStationary w J₀ α)
    (pageRankStationary_nonneg hα0 hα1 hw hw_sum hJ₀ hJ₀_sum)
    (sum_pageRankStationary_eq_one hα0 hα1 hw hw_sum hJ₀ hJ₀_sum)
  have hp₂_coe : (p₂.weights : V → ℝ) = pageRankStationary w J₀ α := by
    ext v
    exact stdSimplexOfVec_weights_apply _ _ _ v
  have hp₁_fix : pageRankStep w J₀ α p₁.weights = p₁.weights := by
    rw [hp₁_coe]
    exact hfix
  have hp₂_fix : pageRankStep w J₀ α p₂.weights = p₂.weights := by
    rw [hp₂_coe]
    exact pageRankStep_pageRankStationary hα0 hα1 hw hw_sum hJ₀ hJ₀_sum
  have hp₁_eq : p₁ = π₀ := huniq p₁ hp₁_fix
  have hp₂_eq : p₂ = π₀ := huniq p₂ hp₂_fix
  rw [← hp₁_coe, ← hp₂_coe, hp₁_eq, hp₂_eq]

/-- Strict positivity of the PageRank interest score `I₁(v) = pageRankStationary w J₀ α v > 0`
when every node has strictly positive teleportation weight `0 < J₀ v`. -/
theorem pageRankStationary_apply_pos {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} {J₀ : V → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw : ∀ u v, 0 ≤ w u v) (hw_sum : ∀ u, 0 < ∑ x : V, w u x)
    (hJ₀ : ∀ v, 0 < J₀ v) (v : V) :
    0 < pageRankStationary w J₀ α v := by
  let v₀ : V := Classical.arbitrary V
  have hZ : 0 < ∑ x : V, J₀ x :=
    Finset.sum_pos' (fun x _ ↦ (hJ₀ x).le) ⟨v₀, Finset.mem_univ v₀, hJ₀ v₀⟩
  have hex := exists_stationary_aux hα0 hα1 hw hw_sum (fun x ↦ (hJ₀ x).le) hZ
  unfold pageRankStationary
  simp only [hex, ↓reduceDIte]
  exact pageRankStationary_pos hα0 hα1 hw hw_sum hJ₀ (Classical.choose_spec hex) v

end Papers.arxiv_2603_20396
