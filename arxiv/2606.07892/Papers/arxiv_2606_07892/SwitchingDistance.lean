module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chuanrui Jiang and Andrew Clark, "Verification Framework for the Union of Control Barrier
Functions", arXiv:2606.07892, https://arxiv.org/abs/2606.07892. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Switching Distance, Dwell-Time, and Finite-Switch Lemmas

Pointwise and infimum lower bounds on the spatial distance between superlevel and sublevel sets of
Lipschitz functions, a sharp counterexample to the strict-inequality formulation in the source
paper, piecewise-differentiable mean-value dwell-time bounds, and finiteness / explicit cardinality
bounds for uniformly separated switching-time sets on compact intervals.

## Main declarations

* **Pointwise and infimum switching-distance bounds (`thm:positive_switching_dist`)**:
  - `Papers.arxiv_2606_07892.switchingDistSet`, `Papers.arxiv_2606_07892.switchingEdistSet`:
  sets of spatial distances
    (in `ℝ` and `ℝ≥0∞`) between points in `W` where `f x ≥ η` and `f x' ≤ 0`.
  - `Papers.arxiv_2606_07892.div_le_dist_of_lipschitzOnWith`,
    `Papers.arxiv_2606_07892.div_le_norm_sub_of_lipschitzOnWith`,
    `Papers.arxiv_2606_07892.div_le_norm_sub_of_le_zero`: pointwise lower bounds `(η₂ - η₁) / L ≤
    dist x' x`
    and `η / L ≤ ‖x' - x‖`.
  - `Papers.arxiv_2606_07892.le_sInf_dist_of_lipschitzOnWith`,
    `Papers.arxiv_2606_07892.le_sInf_norm_sub_of_lipschitzOnWith`,
    `Papers.arxiv_2606_07892.le_sInf_edist_of_lipschitzOnWith`: repaired infimum lower bounds
    `η / L ≤ sInf ...` (both in `ℝ` under nonemptiness and in `ℝ≥0∞` unconditionally).
* **Counterexample to strict inequality**:
  - `Papers.arxiv_2606_07892.thm_positive_switching_dist_strict_counterexample`,
    `Papers.arxiv_2606_07892.thm_positive_switching_dist_strict_counterexample_euclidean`:
    on `Fin 2 → ℝ` and `EuclideanSpace ℝ (Fin 2)` with `W = Metric.closedBall 0 2`, `f x = x 0`,
    `L = 1`, and `η = 1`, the infimum equals `1 = η / L`, refuting strict `>`.
* **Dwell-time and finite-switch lemmas**:
  - `Papers.arxiv_2606_07892.norm_sub_le_mul_of_hasDerivAt`,
    `Papers.arxiv_2606_07892.norm_sub_le_mul_of_piecewise_hasDerivAt`: mean-value displacement
    bounds
    `‖x b - x a‖ ≤ D * (b - a)` for trajectories differentiable away from a finite set `B`.
  - `Papers.arxiv_2606_07892.dwell_time_ge_of_norm_sub_ge`: dwell-time lower bound `δ / D ≤ b -
  a`.
  - `Papers.arxiv_2606_07892.finite_of_uniform_sep_on_Icc`,
    `Papers.arxiv_2606_07892.ncard_le_of_uniform_sep_on_Icc`: finiteness and explicit cardinality
    bound
    `S.ncard ≤ ⌊(b - a) / δ⌋₊ + 1` for uniformly `δ`-separated subsets of `[a, b]`.

## Source correspondence

* `sections/CBF_Union_Conditions.tex`:
  - `thm:positive_switching_dist` (lines 8–22): repaired infimum switching distance bound
    (`Papers.arxiv_2606_07892.le_sInf_norm_sub_of_lipschitzOnWith`,
    `Papers.arxiv_2606_07892.le_sInf_dist_of_lipschitzOnWith`,
    `Papers.arxiv_2606_07892.le_sInf_edist_of_lipschitzOnWith`) and strict-inequality
    counterexamples
    (`Papers.arxiv_2606_07892.thm_positive_switching_dist_strict_counterexample`,
    `Papers.arxiv_2606_07892.thm_positive_switching_dist_strict_counterexample_euclidean`).
  - Proof of `thm:union-CBF-switching 1` (lines 53–71) and `thm:union-CBF-switching 2`
    (lines 96–112): displacement bound, uniform dwell time, and finite switching on compact
    intervals (`Papers.arxiv_2606_07892.norm_sub_le_mul_of_piecewise_hasDerivAt`,
    `Papers.arxiv_2606_07892.dwell_time_ge_of_norm_sub_ge`,
    `Papers.arxiv_2606_07892.finite_of_uniform_sep_on_Icc`).

## Formalization Notes

* In `sections/CBF_Union_Conditions.tex` (lines 8–22,
  `thm:positive_switching_dist`), the displayed inequality states
  `inf {‖x' - x‖ : f(x) ≥ η, f(x') ≤ 0} > η / L` with strict inequality `>`. The proof establishes
  the non-strict lower bound `≥ η / L`, and equality `= η / L` is attained on a compact closed ball
  by a linear coordinate functional (`f x = x 0`, `L = 1`, `η = 1`).
-/

open Filter Set Metric
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2606_07892

@[expose] public section

/-! ### Switching-distance sets and pointwise bounds -/

section Pointwise

variable {E : Type*} [PseudoMetricSpace E]

/-- The set of real distances `dist x' x` between pairs `x, x' ∈ W` with `η ≤ f x` and
`f x' ≤ 0`. -/
def switchingDistSet (f : E → ℝ) (W : Set E) (η : ℝ) : Set ℝ :=
  {d | ∃ x ∈ W, ∃ x' ∈ W, η ≤ f x ∧ f x' ≤ 0 ∧ d = dist x' x}

/-- The set of extended nonnegative distances `edist x' x` between pairs `x, x' ∈ W` with
`η ≤ f x` and `f x' ≤ 0`. -/
def switchingEdistSet (f : E → ℝ) (W : Set E) (η : ℝ) : Set ℝ≥0∞ :=
  {d | ∃ x ∈ W, ∃ x' ∈ W, η ≤ f x ∧ f x' ≤ 0 ∧ d = edist x' x}

lemma switchingDistSet_def (f : E → ℝ) (W : Set E) (η : ℝ) :
    switchingDistSet f W η = {d | ∃ x ∈ W, ∃ x' ∈ W, η ≤ f x ∧ f x' ≤ 0 ∧ d = dist x' x} :=
  rfl

lemma switchingEdistSet_def (f : E → ℝ) (W : Set E) (η : ℝ) :
    switchingEdistSet f W η = {d | ∃ x ∈ W, ∃ x' ∈ W, η ≤ f x ∧ f x' ≤ 0 ∧ d = edist x' x} :=
  rfl

@[simp, grind =]
lemma mem_switchingDistSet_iff {f : E → ℝ} {W : Set E} {η d : ℝ} :
    d ∈ switchingDistSet f W η ↔
      ∃ x ∈ W, ∃ x' ∈ W, η ≤ f x ∧ f x' ≤ 0 ∧ d = dist x' x :=
  Iff.rfl

@[simp, grind =]
lemma mem_switchingEdistSet_iff {f : E → ℝ} {W : Set E} {η : ℝ} {d : ℝ≥0∞} :
    d ∈ switchingEdistSet f W η ↔
      ∃ x ∈ W, ∃ x' ∈ W, η ≤ f x ∧ f x' ≤ 0 ∧ d = edist x' x :=
  Iff.rfl

/-- Pointwise switching-distance lower bound on a pseudometric space: if `f` is `L`-Lipschitz on
`W` with `0 < (L : ℝ)`, `x, x' ∈ W`, `η₂ ≤ f x`, and `f x' ≤ η₁`, then
`(η₂ - η₁) / (L : ℝ) ≤ dist x' x`. -/
theorem div_le_dist_of_lipschitzOnWith {f : E → ℝ} {W : Set E} {L : ℝ≥0} {η₁ η₂ : ℝ}
    {x x' : E} (hf : LipschitzOnWith L f W) (hL : 0 < (L : ℝ))
    (hx : x ∈ W) (hx' : x' ∈ W) (hfx : η₂ ≤ f x) (hfx' : f x' ≤ η₁) :
    (η₂ - η₁) / (L : ℝ) ≤ dist x' x := by
  have h1 : η₂ - η₁ ≤ f x - f x' := sub_le_sub hfx hfx'
  have h2 : f x - f x' ≤ |f x - f x'| := le_abs_self _
  have h3 : |f x - f x'| ≤ (L : ℝ) * dist x x' := by
    simpa [Real.dist_eq] using hf.dist_le_mul x hx x' hx'
  have h4 : η₂ - η₁ ≤ (L : ℝ) * dist x' x := by
    rw [dist_comm]
    exact h1.trans (h2.trans h3)
  exact (div_le_iff₀ hL).2 (by linarith)

/-- Repaired infimum switching-distance bound on a pseudometric space: if `f` is `L`-Lipschitz on
`W` with `0 < (L : ℝ)` and the switching-distance set is nonempty, then
`η / (L : ℝ) ≤ sInf (switchingDistSet f W η)`. -/
theorem le_sInf_dist_of_lipschitzOnWith {f : E → ℝ} {W : Set E} {L : ℝ≥0} {η : ℝ}
    (hf : LipschitzOnWith L f W) (hL : 0 < (L : ℝ))
    (hne : (switchingDistSet f W η).Nonempty) :
    η / (L : ℝ) ≤ sInf (switchingDistSet f W η) := by
  apply le_csInf hne
  intro d hd
  rcases (mem_switchingDistSet_iff.1 hd) with ⟨x, hx, x', hx', hfx, hfx', rfl⟩
  simpa [sub_zero] using div_le_dist_of_lipschitzOnWith hf hL hx hx' hfx hfx'

/-- Unconditional `ℝ≥0∞` infimum switching-distance bound requiring no nonemptiness hypothesis:
if `f` is `L`-Lipschitz on `W` with `0 < (L : ℝ)`, then
`ENNReal.ofReal (η / (L : ℝ)) ≤ sInf (switchingEdistSet f W η)`. -/
theorem le_sInf_edist_of_lipschitzOnWith {f : E → ℝ} {W : Set E} {L : ℝ≥0} {η : ℝ}
    (hf : LipschitzOnWith L f W) (hL : 0 < (L : ℝ)) :
    ENNReal.ofReal (η / (L : ℝ)) ≤ sInf (switchingEdistSet f W η) := by
  apply le_sInf
  intro d hd
  rcases (mem_switchingEdistSet_iff.1 hd) with ⟨x, hx, x', hx', hfx, hfx', rfl⟩
  have hdist : η / (L : ℝ) ≤ dist x' x := by
    simpa [sub_zero] using div_le_dist_of_lipschitzOnWith hf hL hx hx' hfx hfx'
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal hdist

end Pointwise

section Normed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Pointwise switching-distance lower bound in a seminormed group: if `f` is `L`-Lipschitz on `W`
with `0 < (L : ℝ)`, `x, x' ∈ W`, `η₂ ≤ f x`, and `f x' ≤ η₁`, then
`(η₂ - η₁) / (L : ℝ) ≤ ‖x' - x‖`. -/
theorem div_le_norm_sub_of_lipschitzOnWith {f : E → ℝ} {W : Set E} {L : ℝ≥0} {η₁ η₂ : ℝ}
    {x x' : E} (hf : LipschitzOnWith L f W) (hL : 0 < (L : ℝ))
    (hx : x ∈ W) (hx' : x' ∈ W) (hfx : η₂ ≤ f x) (hfx' : f x' ≤ η₁) :
    (η₂ - η₁) / (L : ℝ) ≤ ‖x' - x‖ := by
  simpa [dist_eq_norm] using div_le_dist_of_lipschitzOnWith hf hL hx hx' hfx hfx'

/-- Pointwise switching-distance lower bound in the zero-threshold case (`η₁ = 0`): if `f` is
`L`-Lipschitz on `W` with `0 < (L : ℝ)`, `x, x' ∈ W`, `η ≤ f x`, and `f x' ≤ 0`, then
`η / (L : ℝ) ≤ ‖x' - x‖`. -/
theorem div_le_norm_sub_of_le_zero {f : E → ℝ} {W : Set E} {L : ℝ≥0} {η : ℝ}
    {x x' : E} (hf : LipschitzOnWith L f W) (hL : 0 < (L : ℝ))
    (hx : x ∈ W) (hx' : x' ∈ W) (hfx : η ≤ f x) (hfx' : f x' ≤ 0) :
    η / (L : ℝ) ≤ ‖x' - x‖ := by
  simpa [sub_zero] using div_le_norm_sub_of_lipschitzOnWith hf hL hx hx' hfx hfx'

lemma switchingDistSet_eq_norm_sub (f : E → ℝ) (W : Set E) (η : ℝ) :
    switchingDistSet f W η =
      {d : ℝ | ∃ x ∈ W, ∃ x' ∈ W, η ≤ f x ∧ f x' ≤ 0 ∧ d = ‖x' - x‖} := by
  ext d
  simp [dist_eq_norm]

/-- Repaired infimum switching-distance bound in a seminormed group: for `f` `L`-Lipschitz on `W`
with `0 < (L : ℝ)`, whenever
`S = {d | ∃ x ∈ W, ∃ x' ∈ W, η ≤ f x ∧ f x' ≤ 0 ∧ d = ‖x' - x‖}` is nonempty, we have
`η / (L : ℝ) ≤ sInf S`. -/
theorem le_sInf_norm_sub_of_lipschitzOnWith {f : E → ℝ} {W : Set E} {L : ℝ≥0} {η : ℝ}
    (hf : LipschitzOnWith L f W) (hL : 0 < (L : ℝ))
    (hne : ({d : ℝ | ∃ x ∈ W, ∃ x' ∈ W, η ≤ f x ∧ f x' ≤ 0 ∧ d = ‖x' - x‖}).Nonempty) :
    η / (L : ℝ) ≤ sInf {d : ℝ | ∃ x ∈ W, ∃ x' ∈ W, η ≤ f x ∧ f x' ≤ 0 ∧ d = ‖x' - x‖} := by
  rw [← switchingDistSet_eq_norm_sub] at hne ⊢
  exact le_sInf_dist_of_lipschitzOnWith hf hL hne

end Normed

/-! ### Counterexamples to strict inequality in `thm:positive_switching_dist` -/

section Counterexamples

/-- Counterexample on `Fin 2 → ℝ` showing that the strict inequality `>` in the source statement
of `thm:positive_switching_dist` fails: on the compact closed ball `W = Metric.closedBall 0 2`,
the linear coordinate map `f x = x 0` is `1`-Lipschitz, and for `η = 1` the switching-distance set
is nonempty with infimum equal to `1 = η / 1`, so `¬ (1 / (1 : ℝ) < sInf S)`. -/
theorem thm_positive_switching_dist_strict_counterexample :
    let W : Set (Fin 2 → ℝ) := Metric.closedBall 0 2
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
    let S : Set ℝ :=
      {d : ℝ | ∃ x ∈ W, ∃ x' ∈ W, (1 : ℝ) ≤ f x ∧ f x' ≤ 0 ∧ d = ‖x' - x‖}
    LipschitzOnWith 1 f W ∧ IsCompact W ∧ S.Nonempty ∧ sInf S = 1 ∧
      ¬ ((1 : ℝ) / (1 : ℝ) < sInf S) := by
  intro W f S
  have hLip : LipschitzOnWith 1 f W := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    simpa [f] using dist_le_pi_dist x y 0
  have hCompact : IsCompact W := isCompact_closedBall (0 : Fin 2 → ℝ) 2
  let x₁ : Fin 2 → ℝ := ![1, 0]
  let x₀ : Fin 2 → ℝ := 0
  have hx₁W : x₁ ∈ W := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
    fin_cases i <;> simp [x₁]
  have hx₀W : x₀ ∈ W := by
    simp [W, x₀]
  have hnorm : ‖x₀ - x₁‖ = 1 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
      fin_cases i <;> simp [x₀, x₁]
    · have h0 : ‖(x₀ - x₁) 0‖ ≤ ‖x₀ - x₁‖ := norm_le_pi_norm (x₀ - x₁) 0
      simpa [x₀, x₁] using h0
  have h1mem : (1 : ℝ) ∈ S := by
    refine ⟨x₁, hx₁W, x₀, hx₀W, ?_, ?_, hnorm.symm⟩
    · simp [f, x₁]
    · simp [f, x₀]
  have hne : S.Nonempty := ⟨1, h1mem⟩
  have hle : (1 : ℝ) ≤ sInf S := by
    have h := le_sInf_norm_sub_of_lipschitzOnWith (f := f) (W := W) (L := 1) (η := 1)
      hLip (by norm_num) hne
    simpa using h
  have hge : sInf S ≤ 1 := by
    refine csInf_le ⟨1, ?_⟩ h1mem
    intro d hd
    rcases hd with ⟨x, hx, x', hx', hfx, hfx', rfl⟩
    have h := div_le_norm_sub_of_le_zero (f := f) (W := W) (L := 1) (η := 1)
      hLip (by norm_num) hx hx' hfx hfx'
    simpa using h
  have hsInf : sInf S = 1 := le_antisymm hge hle
  refine ⟨hLip, hCompact, hne, hsInf, ?_⟩
  rw [hsInf]
  norm_num

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` (with the standard Euclidean `L²` norm) showing
that the strict inequality `>` in `thm:positive_switching_dist` fails: on the compact closed ball
`W = Metric.closedBall 0 2`, `f x = x 0` is `1`-Lipschitz and attains `sInf S = 1 = η / 1`. -/
theorem thm_positive_switching_dist_strict_counterexample_euclidean :
    let W : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let S : Set ℝ :=
      {d : ℝ | ∃ x ∈ W, ∃ x' ∈ W, (1 : ℝ) ≤ f x ∧ f x' ≤ 0 ∧ d = ‖x' - x‖}
    LipschitzOnWith 1 f W ∧ IsCompact W ∧ S.Nonempty ∧ sInf S = 1 ∧
      ¬ ((1 : ℝ) / (1 : ℝ) < sInf S) := by
  intro W f S
  have hLip : LipschitzOnWith 1 f W := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    have hcoord : ‖(x - y) 0‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
    simpa [f, dist_eq_norm, Real.norm_eq_abs] using hcoord
  have hCompact : IsCompact W := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hx₁_norm : ‖x₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₁, Fin.sum_univ_two]
  have hx₁W : x₁ ∈ W := by
    rw [Metric.mem_closedBall, dist_zero_right, hx₁_norm]
    norm_num
  have hx₀W : x₀ ∈ W := by
    simp [W, x₀]
  have hnorm : ‖x₀ - x₁‖ = 1 := by
    simp [x₀, hx₁_norm]
  have h1mem : (1 : ℝ) ∈ S := by
    refine ⟨x₁, hx₁W, x₀, hx₀W, ?_, ?_, hnorm.symm⟩
    · simp [f, x₁]
    · simp [f, x₀]
  have hne : S.Nonempty := ⟨1, h1mem⟩
  have hle : (1 : ℝ) ≤ sInf S := by
    have h := le_sInf_norm_sub_of_lipschitzOnWith (f := f) (W := W) (L := 1) (η := 1)
      hLip (by norm_num) hne
    simpa using h
  have hge : sInf S ≤ 1 := by
    refine csInf_le ⟨1, ?_⟩ h1mem
    intro d hd
    rcases hd with ⟨x, hx, x', hx', hfx, hfx', rfl⟩
    have h := div_le_norm_sub_of_le_zero (f := f) (W := W) (L := 1) (η := 1)
      hLip (by norm_num) hx hx' hfx hfx'
    simpa using h
  have hsInf : sInf S = 1 := le_antisymm hge hle
  refine ⟨hLip, hCompact, hne, hsInf, ?_⟩
  rw [hsInf]
  norm_num

end Counterexamples

/-! ### Dwell-time and finite-switch lemmas -/

section DwellTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-interval mean-value displacement bound: if `x : ℝ → E` is continuous on `[a, b]`
(`a ≤ b`) and at every `t ∈ (a, b)` admits a derivative `v` with `‖v‖ ≤ D`, then
`‖x b - x a‖ ≤ D * (b - a)`. -/
theorem norm_sub_le_mul_of_hasDerivAt {x : ℝ → E} {a b D : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn x (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ D) :
    ‖x b - x a‖ ≤ D * (b - a) := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hbound : ∀ t ∈ Ioo a b, ‖deriv x t‖ ≤ D := by
      intro t ht
      rcases hderiv t ht with ⟨v, hv, hvD⟩
      rwa [hv.deriv]
    have hseg : ∀ u ∈ Ioo a b, ∀ w ∈ Ioo a b, ‖x w - x u‖ ≤ D * ‖w - u‖ := by
      intro u hu w hw
      exact (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le
        (fun t ht ↦ (hderiv t ht).choose_spec.1.differentiableAt) hbound hu hw
    have hleft : ∀ w ∈ Ioo a b, ‖x w - x a‖ ≤ D * (w - a) := by
      intro w hw
      have hcont_a : Tendsto x (𝓝[Ioo a w] a) (𝓝 (x a)) :=
        (hcont a ⟨le_rfl, hab⟩).mono_left
          (nhdsWithin_mono a (fun t ht ↦ ⟨le_of_lt ht.1, le_of_lt (ht.2.trans hw.2)⟩))
      have : (𝓝[Ioo a w] a).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT hw.1]
        exact nhdsGT_neBot a
      have h_lhs : Tendsto (fun u ↦ ‖x w - x u‖) (𝓝[Ioo a w] a) (𝓝 ‖x w - x a‖) :=
        (tendsto_const_nhds.sub hcont_a).norm
      have h_rhs : Tendsto (fun u ↦ D * (w - u)) (𝓝[Ioo a w] a) (𝓝 (D * (w - a))) := by
        have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[Ioo a w] a) (𝓝 a) :=
          tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
        exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hid)
      have h_ev : ∀ᶠ u in 𝓝[Ioo a w] a, ‖x w - x u‖ ≤ D * (w - u) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : u ∈ Ioo a b := ⟨hu.1, hu.2.trans hw.2⟩
        have hwu := hseg u hu' w hw
        rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hu.2)] at hwu
      exact le_of_tendsto_of_tendsto h_lhs h_rhs h_ev
    have hcont_b : Tendsto x (𝓝[Ioo a b] b) (𝓝 (x b)) :=
      (hcont b ⟨hab, le_rfl⟩).mono_left
        (nhdsWithin_mono b (fun t ht ↦ ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
    have : (𝓝[Ioo a b] b).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hlt]
      exact nhdsLT_neBot b
    have h_lhs : Tendsto (fun w ↦ ‖x w - x a‖) (𝓝[Ioo a b] b) (𝓝 ‖x b - x a‖) :=
      (hcont_b.sub tendsto_const_nhds).norm
    have h_rhs : Tendsto (fun w ↦ D * (w - a)) (𝓝[Ioo a b] b) (𝓝 (D * (b - a))) := by
      have hid : Tendsto (fun w : ℝ ↦ w) (𝓝[Ioo a b] b) (𝓝 b) :=
        tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
      exact tendsto_const_nhds.mul (hid.sub tendsto_const_nhds)
    have h_ev : ∀ᶠ w in 𝓝[Ioo a b] b, ‖x w - x a‖ ≤ D * (w - a) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact hleft w hw
    exact le_of_tendsto_of_tendsto h_lhs h_rhs h_ev

/-- Piecewise-differentiable mean-value displacement bound: if `x : ℝ → E` is continuous on
`[a, b]` (`a ≤ b`), `B : Finset ℝ` is a finite set of exceptional points, and at every
`t ∈ (a, b) \ B` there exists a derivative `v` with `‖v‖ ≤ D`, then
`‖x b - x a‖ ≤ D * (b - a)`. -/
theorem norm_sub_le_mul_of_piecewise_hasDerivAt {x : ℝ → E} {a b D : ℝ}
    (B : Finset ℝ) (hab : a ≤ b) (hcont : ContinuousOn x (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b \ (B : Set ℝ), ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ D) :
    ‖x b - x a‖ ≤ D * (b - a) := by
  classical
  induction B using Finset.induction_on generalizing a b with
  | empty =>
    refine norm_sub_le_mul_of_hasDerivAt hab hcont fun t ht ↦ hderiv t ?_
    simpa using ht
  | @insert c s hc ih =>
    by_cases hcab : c ∈ Ioo a b
    · have hcont₁ : ContinuousOn x (Icc a c) :=
        hcont.mono (Icc_subset_Icc le_rfl (le_of_lt hcab.2))
      have hcont₂ : ContinuousOn x (Icc c b) :=
        hcont.mono (Icc_subset_Icc (le_of_lt hcab.1) le_rfl)
      have hderiv₁ : ∀ t ∈ Ioo a c \ (s : Set ℝ), ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ D := by
        intro t ht
        refine hderiv t ⟨⟨ht.1.1, ht.1.2.trans hcab.2⟩, ?_⟩
        intro hmem
        rcases Finset.mem_insert.1 hmem with rfl | hts
        · exact lt_irrefl _ ht.1.2
        · exact ht.2 hts
      have hderiv₂ : ∀ t ∈ Ioo c b \ (s : Set ℝ), ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ D := by
        intro t ht
        refine hderiv t ⟨⟨hcab.1.trans ht.1.1, ht.1.2⟩, ?_⟩
        intro hmem
        rcases Finset.mem_insert.1 hmem with rfl | hts
        · exact lt_irrefl _ ht.1.1
        · exact ht.2 hts
      have h1 : ‖x c - x a‖ ≤ D * (c - a) := ih (le_of_lt hcab.1) hcont₁ hderiv₁
      have h2 : ‖x b - x c‖ ≤ D * (b - c) := ih (le_of_lt hcab.2) hcont₂ hderiv₂
      calc
        ‖x b - x a‖ = ‖(x b - x c) + (x c - x a)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x b - x c‖ + ‖x c - x a‖ := norm_add_le _ _
        _ ≤ D * (b - c) + D * (c - a) := add_le_add h2 h1
        _ = D * (b - a) := by ring
    · refine ih hab hcont fun t ht ↦ hderiv t ⟨ht.1, ?_⟩
      intro hmem
      rcases Finset.mem_insert.1 hmem with rfl | hts
      · exact hcab ht.1
      · exact ht.2 hts

/-- Dwell-time lower bound: if a trajectory `x : ℝ → E` is continuous on `[a, b]` (`a ≤ b`),
differentiable away from a finite set `B` with derivative norm bounded by `D > 0`, and travels
at least `δ ≤ ‖x b - x a‖`, then `δ / D ≤ b - a`. -/
theorem dwell_time_ge_of_norm_sub_ge {x : ℝ → E} {a b D δ : ℝ}
    (B : Finset ℝ) (hab : a ≤ b) (hD : 0 < D) (hcont : ContinuousOn x (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b \ (B : Set ℝ), ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ D)
    (hδ : δ ≤ ‖x b - x a‖) :
    δ / D ≤ b - a := by
  have hdisp : ‖x b - x a‖ ≤ D * (b - a) :=
    norm_sub_le_mul_of_piecewise_hasDerivAt B hab hcont hderiv
  exact (div_le_iff₀ hD).2 (by linarith)

end DwellTime

section FiniteSwitch

/-- Explicit cardinality bound for a uniformly separated subset of a compact interval: if
`S ⊆ [a, b]` and every pair of distinct elements of `S` satisfies `δ ≤ |t - s|` for some `δ > 0`,
then `S` is finite and `S.ncard ≤ ⌊(b - a) / δ⌋₊ + 1`. -/
theorem ncard_le_of_uniform_sep_on_Icc {S : Set ℝ} {a b δ : ℝ} (hδ : 0 < δ)
    (hS : S ⊆ Icc a b) (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → δ ≤ |t - s|) :
    S.Finite ∧ S.ncard ≤ ⌊(b - a) / δ⌋₊ + 1 := by
  let f : ℝ → ℕ := fun s ↦ ⌊(s - a) / δ⌋₊
  have hinj : Set.InjOn f S := by
    intro s hs t ht hEq
    by_contra hne
    have hdist : δ ≤ |t - s| := hsep s hs t ht hne
    have hsn : 0 ≤ (s - a) / δ := div_nonneg (sub_nonneg.2 (hS hs).1) (le_of_lt hδ)
    have htn : 0 ≤ (t - a) / δ := div_nonneg (sub_nonneg.2 (hS ht).1) (le_of_lt hδ)
    have hs1 : (f s : ℝ) ≤ (s - a) / δ := Nat.floor_le hsn
    have hs2 : (s - a) / δ < (f s : ℝ) + 1 := Nat.lt_floor_add_one _
    have ht1 : (f t : ℝ) ≤ (t - a) / δ := Nat.floor_le htn
    have ht2 : (t - a) / δ < (f t : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfeq : (f s : ℝ) = (f t : ℝ) := by exact_mod_cast hEq
    have habs : |(t - a) / δ - (s - a) / δ| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hdiv : |(t - a) / δ - (s - a) / δ| = |t - s| / δ := by
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ]
    rw [hdiv, div_lt_one hδ] at habs
    linarith
  have hmaps : f '' S ⊆ (Finset.range (⌊(b - a) / δ⌋₊ + 1) : Set ℕ) := by
    rintro _ ⟨s, hs, rfl⟩
    simp only [Finset.coe_range, mem_Iio]
    have hle : (s - a) / δ ≤ (b - a) / δ :=
      div_le_div_of_nonneg_right (sub_le_sub_right (hS hs).2 a) (le_of_lt hδ)
    exact Nat.lt_succ_of_le (Nat.floor_mono hle)
  have hfin_img : (f '' S).Finite :=
    (Finset.finite_toSet _).subset hmaps
  have hfin : S.Finite := hfin_img.of_finite_image hinj
  have hcard : S.ncard ≤ ⌊(b - a) / δ⌋₊ + 1 := by
    calc
      S.ncard = (f '' S).ncard := hinj.ncard_image.symm
      _ ≤ (Finset.range (⌊(b - a) / δ⌋₊ + 1) : Set ℕ).ncard :=
        Set.ncard_le_ncard hmaps (Finset.finite_toSet _)
      _ = ⌊(b - a) / δ⌋₊ + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
  exact ⟨hfin, hcard⟩

/-- Finiteness of uniformly separated subsets of a compact interval: if `S ⊆ [a, b]` and there
exists `δ > 0` such that `δ ≤ |t - s|` for all distinct `s, t ∈ S`, then `S` is finite. -/
theorem finite_of_uniform_sep_on_Icc {S : Set ℝ} {a b : ℝ} (hS : S ⊆ Icc a b)
    (hsep : ∃ δ > 0, ∀ s ∈ S, ∀ t ∈ S, s ≠ t → δ ≤ |t - s|) :
    S.Finite := by
  rcases hsep with ⟨δ, hδ, h⟩
  exact (ncard_le_of_uniform_sep_on_Icc hδ hS h).1

end FiniteSwitch

end

end Papers.arxiv_2606_07892
