module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Kumar Paul, Nibedita Roy, Nagesh
   Talagani, Swetha Ganesh, Gugan Thoppe, Alexandre Reiffers-Masson, "Adversary-Robust Learning
   from Fully Asynchronous Directional Derivative Estimates", arXiv:2605.09337 (v1),
   https://arxiv.org/abs/2605.09337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PerturbedInclusion
public import Papers.arxiv_2605_09337.SlowDrifts

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Marchaud Differential Inclusions, Lyapunov Stability, and Perturbed Trajectory Convergence

Continuous-time differential inclusion analysis from Appendix B.6 of `arXiv:2605.09337v1` under
standard Lean axioms:

1. **Slow-timescale set-valued map $H_2(x, y)$ and Marchaud regularity**: adversarial hypercube
   `unitCubeSet`, set-valued drift `slowInclusionMap`, drift membership
   `idealSlowDrift_add_biasSlowDrift_mem_slowInclusionMap`, convexity/compactness/norm-bound/closed
   graph (`isMarchaud_slowInclusionMap`), and joint-space `isMarchaudMap_slowInclusionMap_lifted`.
2. **Limiting set-valued map $H(x)$ and Carathéodory existence**: `limitingInclusionMap`,
   `idealSlowDrift_mem_limitingInclusionMap`, `isMarchaudMap_limitingInclusionMap`,
   `isMarchaudMap_neg_limitingInclusionMap`, and `exists_caratheodory_sol_limitingInclusionMap`.
3. **Asymptotic stability of $\dot{x}(t) \in H(x(t))$**: Lie derivative $\ell^1$ margin bound
   `inner_gradf_le_of_mem_limitingInclusionMap`, stationarity equivalence
   `zero_mem_lieDeriv_limitingInclusionMap_iff`, dissipation `f_sub_le_neg_integral_of_sol`,
   Lyapunov realization `isDiffInclusionLyapunov_neg_limitingInclusionMap`, and asymptotic
   convergence `tendsto_infDist_stationarySet_of_sol`.
4. **Deterministic two-timescale perturbed-inclusion convergence**:
   `tendsto_infDist_stationarySet_of_perturbed_twoTimescale`.

## Main declarations

* `Papers.arxiv_2605_09337.unitCubeSet`, `Papers.arxiv_2605_09337.slowInclusionMap`,
  `Papers.arxiv_2605_09337.idealSlowDrift_add_biasSlowDrift_mem_slowInclusionMap`,
  `Papers.arxiv_2605_09337.slowInclusionMap_nonempty`,
  `Papers.arxiv_2605_09337.convex_slowInclusionMap`,
  `Papers.arxiv_2605_09337.isCompact_slowInclusionMap`,
  `Papers.arxiv_2605_09337.norm_le_of_mem_slowInclusionMap`,
  `Papers.arxiv_2605_09337.isClosed_graph_slowInclusionMap`,
  `Papers.arxiv_2605_09337.isMarchaud_slowInclusionMap`,
  `Papers.arxiv_2605_09337.SlowFastSpace`,
  `Papers.arxiv_2605_09337.isMarchaudMap_slowInclusionMap_lifted`.
* `Papers.arxiv_2605_09337.limitingInclusionMap`,
  `Papers.arxiv_2605_09337.idealSlowDrift_mem_limitingInclusionMap`,
  `Papers.arxiv_2605_09337.norm_le_of_mem_limitingInclusionMap`,
  `Papers.arxiv_2605_09337.isMarchaudMap_limitingInclusionMap`,
  `Papers.arxiv_2605_09337.isMarchaudMap_neg_limitingInclusionMap`,
  `Papers.arxiv_2605_09337.exists_caratheodory_sol_limitingInclusionMap`.
* `Papers.arxiv_2605_09337.inner_gradf_le_of_mem_limitingInclusionMap`,
  `Papers.arxiv_2605_09337.zero_mem_lieDeriv_limitingInclusionMap_iff`,
  `Papers.arxiv_2605_09337.f_sub_le_neg_integral_of_sol`,
  `Papers.arxiv_2605_09337.f_le_of_sol`,
  `Papers.arxiv_2605_09337.isDiffInclusionLyapunov_neg_limitingInclusionMap`,
  `Papers.arxiv_2605_09337.tendsto_gradf_zero_of_sol`,
  `Papers.arxiv_2605_09337.tendsto_infDist_stationarySet_of_sol`.
* `Papers.arxiv_2605_09337.tendsto_infDist_stationarySet_of_perturbed_twoTimescale`.

## Source correspondence

* `neurips_2026.tex` (`arXiv:2605.09337v1`):
  * Equations (`\label{eq:sa_slow_form}`, lines 4694–4719) and Lemma B.11
    (`\label{lemmarchaud}`, lines 4962–4969): `unitCubeSet`, `slowInclusionMap`,
    `idealSlowDrift_add_biasSlowDrift_mem_slowInclusionMap`, `isMarchaud_slowInclusionMap`,
    `isMarchaudMap_slowInclusionMap_lifted`.
  * Equation (`\label{eqodi}`, lines 4823–4843), Lemma B.12 (`\label{Marchaud}`, lines 4971–5008),
    and Remark B.3 (lines 5010–5018): `limitingInclusionMap`,
    `idealSlowDrift_mem_limitingInclusionMap`, `isMarchaudMap_limitingInclusionMap`,
    `isMarchaudMap_neg_limitingInclusionMap`, `exists_caratheodory_sol_limitingInclusionMap`.
  * Lemma B.13 (`\label{ref:odistability}`, equations `\label{eq:lie-derivative-bound}` and
    `\label{eq:monotone-f}`, lines 5020–5136): `inner_gradf_le_of_mem_limitingInclusionMap`,
    `zero_mem_lieDeriv_limitingInclusionMap_iff`, `f_sub_le_neg_integral_of_sol`, `f_le_of_sol`,
    `isDiffInclusionLyapunov_neg_limitingInclusionMap`, `tendsto_gradf_zero_of_sol`,
    `tendsto_infDist_stationarySet_of_sol`.
  * Theorem 2.1 Step 6 (`\label{thm:almost.sure.conv}`, lines 4789–4849):
    `tendsto_infDist_stationarySet_of_perturbed_twoTimescale`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function intervalIntegral MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2605_09337

/-! ### 1. Slow-Timescale Set-Valued Map $H_2$ and Its Marchaud Regularity -/

/-- Closed $\ell^\infty$ unit hypercube $[-1, 1]^m$ in `EuclideanSpace ℝ (Fin m)`, modeling the
action set of an adversarial worker. -/
def unitCubeSet (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {ξ | ∀ j : Fin m, |ξ j| ≤ 1}

/-- Definitional expansion of `unitCubeSet`. -/
theorem unitCubeSet_def (m : ℕ) : unitCubeSet m = {ξ | ∀ j : Fin m, |ξ j| ≤ 1} := by rfl

@[simp, grind =]
theorem mem_unitCubeSet_iff {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} :
    ξ ∈ unitCubeSet m ↔ ∀ j : Fin m, |ξ j| ≤ 1 := by rfl

private lemma unitCubeSet_eq_euclideanSetValuedSgn_zero (m : ℕ) :
    unitCubeSet m = ODE.euclideanSetValuedSgn (0 : EuclideanSpace ℝ (Fin m)) := by
  ext ξ; simp [unitCubeSet_def, abs_le]

private lemma euclideanSetValuedSgn_subset_unitCubeSet {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    ODE.euclideanSetValuedSgn z ⊆ unitCubeSet m :=
  fun _ hξ j ↦ (ODE.mem_setValuedSgn_iff.mp (hξ j)).1

/-- The unit hypercube `unitCubeSet m` is nonempty. -/
theorem unitCubeSet_nonempty (m : ℕ) : (unitCubeSet m).Nonempty := ⟨0, fun _ ↦ by simp⟩

/-- The unit hypercube `unitCubeSet m` is convex. -/
theorem convex_unitCubeSet (m : ℕ) : Convex ℝ (unitCubeSet m) := by
  rw [unitCubeSet_eq_euclideanSetValuedSgn_zero]
  exact ODE.isMarchaudMap_euclideanSetValuedSgn.convex 0

/-- The unit hypercube `unitCubeSet m` is compact. -/
theorem isCompact_unitCubeSet (m : ℕ) : IsCompact (unitCubeSet m) := by
  rw [unitCubeSet_eq_euclideanSetValuedSgn_zero]
  exact ODE.isMarchaudMap_euclideanSetValuedSgn.isCompact_apply 0

private lemma norm_dictApply_le_of_mem_unitCubeSet {d N m : ℕ} {A : WorkerDictionary d N m}
    {A_bar : ℝ} (hA : IsDictionaryBound A A_bar) (w : Fin N) {ξ : EuclideanSpace ℝ (Fin m)}
    (hξ : ξ ∈ unitCubeSet m) : ‖dictApply A w ξ‖ ≤ (m : ℝ) * A_bar := by
  rw [dictApply_def]
  calc ‖∑ j : Fin m, ξ j • A w j‖
      ≤ ∑ j : Fin m, ‖ξ j • A w j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin m, A_bar := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        simpa only [one_mul] using mul_le_mul (hξ j) (hA.norm_col_le w j) (norm_nonneg _)
          zero_le_one
    _ = (m : ℝ) * A_bar := by simp

private noncomputable def dictSumCLM {d N m : ℕ} (A : WorkerDictionary d N m) :
    (Fin N → EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ ∑ w : Fin N, dictApply A w (ξ w)
      map_add' := fun _ _ ↦ by simp [dictApply_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [dictApply_smul, Finset.smul_sum] }

private lemma dictSumCLM_apply {d N m : ℕ} (A : WorkerDictionary d N m)
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) :
    dictSumCLM A ξ = ∑ w : Fin N, dictApply A w (ξ w) := rfl

/-- Slow-timescale set-valued drift $H_2(x, y) \subseteq \mathbb{R}^d$, formed by summing
adversarial worker actions $\xi^{(w)} \in [-1, 1]^m$ for $w \in \mathcal{A}$ and Filippov
set-valued signum actions $\xi^{(w)} \in \mathrm{Sgn}(-y^{(w)})$ for honest workers
$w \in \mathcal{A}^c$. -/
def slowInclusionMap {d N m : ℕ} (A : WorkerDictionary d N m) (A_adv : Finset (Fin N))
    (_x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ ξ : Fin N → EuclideanSpace ℝ (Fin m),
    (∀ w ∈ A_adv, ξ w ∈ unitCubeSet m) ∧
    (∀ w ∈ A_advᶜ, ξ w ∈ ODE.euclideanSetValuedSgn (-y w)) ∧
    v = ∑ w : Fin N, dictApply A w (ξ w)}

/-- Definitional expansion of `slowInclusionMap`. -/
theorem slowInclusionMap_def {d N m : ℕ} (A : WorkerDictionary d N m) (A_adv : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    slowInclusionMap A A_adv x y = {v | ∃ ξ : Fin N → EuclideanSpace ℝ (Fin m),
      (∀ w ∈ A_adv, ξ w ∈ unitCubeSet m) ∧
      (∀ w ∈ A_advᶜ, ξ w ∈ ODE.euclideanSetValuedSgn (-y w)) ∧
      v = ∑ w : Fin N, dictApply A w (ξ w)} := by rfl

@[simp, grind =]
theorem mem_slowInclusionMap_iff {d N m : ℕ} {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {x v : EuclideanSpace ℝ (Fin d)} {y : Fin N → EuclideanSpace ℝ (Fin m)} :
    v ∈ slowInclusionMap A A_adv x y ↔ ∃ ξ : Fin N → EuclideanSpace ℝ (Fin m),
      (∀ w ∈ A_adv, ξ w ∈ unitCubeSet m) ∧
      (∀ w ∈ A_advᶜ, ξ w ∈ ODE.euclideanSetValuedSgn (-y w)) ∧
      v = ∑ w : Fin N, dictApply A w (ξ w) := by rfl

private lemma slowInclusionMap_eq_image_pi {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin d))
    (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    slowInclusionMap A A_adv x y = dictSumCLM A '' Set.pi Set.univ (fun w : Fin N ↦
      if w ∈ A_adv then unitCubeSet m else ODE.euclideanSetValuedSgn (-y w)) := by
  ext v; simp only [mem_slowInclusionMap_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
    forall_const, dictSumCLM_apply]
  refine ⟨fun ⟨ξ, hadv, hhon, hv⟩ ↦ ⟨ξ, fun w ↦ ?_, hv.symm⟩,
    fun ⟨ξ, hξ, hv⟩ ↦ ⟨ξ, fun w hw ↦ by simpa [hw] using hξ w,
      fun w hw ↦ by simpa [Finset.mem_compl.mp hw] using hξ w, hv.symm⟩⟩
  by_cases hw : w ∈ A_adv
  · simp [hw, hadv w hw]
  · simp [hw, hhon w (Finset.mem_compl.mpr hw)]

/-- The deterministic slow-timescale drift sum `idealSlowDrift + biasSlowDrift` belongs to
`slowInclusionMap A A_adv x y` for all `x` and `y`. -/
theorem idealSlowDrift_add_biasSlowDrift_mem_slowInclusionMap {d N m : ℕ}
    (A : WorkerDictionary d N m) (A_adv : Finset (Fin N))
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    idealSlowDrift A A_adv gradf x y + biasSlowDrift A A_adv gradf x y ∈
      slowInclusionMap A A_adv x y :=
  ⟨fun w ↦ vecSgn (-y w), fun w _ ↦ abs_vecSgn_apply_le_one (-y w),
    fun w _ ↦ vecSgn_mem_euclideanSetValuedSgn (-y w),
    idealSlowDrift_add_biasSlowDrift A A_adv gradf x y⟩

/-- Every value `slowInclusionMap A A_adv x y` is nonempty. -/
theorem slowInclusionMap_nonempty {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin d))
    (y : Fin N → EuclideanSpace ℝ (Fin m)) : (slowInclusionMap A A_adv x y).Nonempty :=
  ⟨_, idealSlowDrift_add_biasSlowDrift_mem_slowInclusionMap A A_adv 0 x y⟩

/-- Every value `slowInclusionMap A A_adv x y` is convex. -/
theorem convex_slowInclusionMap {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin d))
    (y : Fin N → EuclideanSpace ℝ (Fin m)) : Convex ℝ (slowInclusionMap A A_adv x y) := by
  rw [slowInclusionMap_eq_image_pi]
  refine (convex_pi fun w _ ↦ ?_).linear_image (dictSumCLM A).toLinearMap
  split_ifs; · exact convex_unitCubeSet m
  · exact ODE.isMarchaudMap_euclideanSetValuedSgn.convex (-y w)

/-- Every value `slowInclusionMap A A_adv x y` is compact. -/
theorem isCompact_slowInclusionMap {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin d))
    (y : Fin N → EuclideanSpace ℝ (Fin m)) : IsCompact (slowInclusionMap A A_adv x y) := by
  rw [slowInclusionMap_eq_image_pi]
  refine (isCompact_univ_pi fun w ↦ ?_).image (dictSumCLM A).continuous
  split_ifs; · exact isCompact_unitCubeSet m
  · exact ODE.isMarchaudMap_euclideanSetValuedSgn.isCompact_apply (-y w)

/-- Uniform Euclidean norm bound `‖v‖ ≤ m * N * A_bar` for all `v ∈ slowInclusionMap A A_adv x y`
under `IsDictionaryBound A A_bar`. -/
theorem norm_le_of_mem_slowInclusionMap {d N m : ℕ} {A : WorkerDictionary d N m} {A_bar : ℝ}
    {A_adv : Finset (Fin N)} {x v : EuclideanSpace ℝ (Fin d)}
    {y : Fin N → EuclideanSpace ℝ (Fin m)} (hA : IsDictionaryBound A A_bar)
    (hv : v ∈ slowInclusionMap A A_adv x y) : ‖v‖ ≤ (m : ℝ) * (N : ℝ) * A_bar := by
  obtain ⟨ξ, hadv, hhon, rfl⟩ := hv
  have hξ : ∀ w : Fin N, ξ w ∈ unitCubeSet m := fun w ↦
    if hw : w ∈ A_adv then hadv w hw
    else euclideanSetValuedSgn_subset_unitCubeSet (-y w) (hhon w (Finset.mem_compl.mpr hw))
  calc ‖∑ w : Fin N, dictApply A w (ξ w)‖
      ≤ ∑ w : Fin N, ‖dictApply A w (ξ w)‖ := norm_sum_le _ _
    _ ≤ ∑ _w : Fin N, (m : ℝ) * A_bar :=
        Finset.sum_le_sum fun w _ ↦ norm_dictApply_le_of_mem_unitCubeSet hA w (hξ w)
    _ = (m : ℝ) * (N : ℝ) * A_bar := by simp [mul_comm (N : ℝ), mul_assoc]

/-- The graph `{((x, y), v) | v ∈ slowInclusionMap A A_adv x y}` of `slowInclusionMap` is closed.
-/
theorem isClosed_graph_slowInclusionMap {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) :
    IsClosed {p : (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin m))) ×
        EuclideanSpace ℝ (Fin d) | p.2 ∈ slowInclusionMap A A_adv p.1.1 p.1.2} := by
  rw [← isSeqClosed_iff_isClosed]; intro p q hp hlim
  have hy_lim : Tendsto (fun n ↦ (p n).1.2) atTop (𝓝 q.1.2) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hlim
  have hv_lim : Tendsto (fun n ↦ (p n).2) atTop (𝓝 q.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  choose ξ hadv hhon hv_eq using hp
  have hξ_mem : ∀ n, ξ n ∈ Set.pi Set.univ (fun _ : Fin N ↦ unitCubeSet m) := fun n w _ ↦
    if hw : w ∈ A_adv then hadv n w hw
    else euclideanSetValuedSgn_subset_unitCubeSet _ (hhon n w (Finset.mem_compl.mpr hw))
  obtain ⟨ξ_lim, hξ_cube, φ, hφ_mono, hξ_sub⟩ :=
    (isCompact_univ_pi fun _ : Fin N ↦ isCompact_unitCubeSet m).tendsto_subseq hξ_mem
  refine ⟨ξ_lim, fun w _ ↦ hξ_cube w trivial, fun w hw ↦ ?_, ?_⟩
  · exact ODE.isMarchaudMap_euclideanSetValuedSgn.hasClosedGraph.mem_of_tendsto
      (((tendsto_pi_nhds.mp hy_lim w).comp hφ_mono.tendsto_atTop).neg)
      (tendsto_pi_nhds.mp hξ_sub w) fun k ↦ hhon (φ k) w hw
  · have hsum_lim : Tendsto (fun k ↦ (p (φ k)).2) atTop (𝓝 (dictSumCLM A ξ_lim)) := by
      simpa only [Function.comp_def, hv_eq, dictSumCLM_apply] using
        (dictSumCLM A).continuous.continuousAt.tendsto.comp hξ_sub
    exact tendsto_nhds_unique (hv_lim.comp hφ_mono.tendsto_atTop) hsum_lim

/-- Summary of the Marchaud regularity properties of the two-argument set-valued map
`slowInclusionMap A A_adv`: nonempty convex compact values, uniform norm bound, and closed graph. -/
theorem isMarchaud_slowInclusionMap {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) :
    (∀ x y, (slowInclusionMap A A_adv x y).Nonempty) ∧
    (∀ x y, Convex ℝ (slowInclusionMap A A_adv x y) ∧
      IsCompact (slowInclusionMap A A_adv x y)) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ∀ v ∈ slowInclusionMap A A_adv x y, ‖v‖ ≤ M) ∧
    IsClosed {p : (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin m))) ×
        EuclideanSpace ℝ (Fin d) | p.2 ∈ slowInclusionMap A A_adv p.1.1 p.1.2} := by
  have hA := isDictionaryBound_canonicalDictBound A
  exact ⟨slowInclusionMap_nonempty A A_adv,
    fun x y ↦ ⟨convex_slowInclusionMap A A_adv x y, isCompact_slowInclusionMap A A_adv x y⟩,
    ⟨(m : ℝ) * (N : ℝ) * canonicalDictBound A,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)) hA.pos.le,
      fun _ _ _ hv ↦ norm_le_of_mem_slowInclusionMap hA hv⟩,
    isClosed_graph_slowInclusionMap A A_adv⟩

/-- Joint slow-fast state space $\mathbb{R}^d \times \mathbb{R}^{N m}$ equipped with the $\ell^2$
product norm. -/
abbrev SlowFastSpace (d N m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × WithLp 2 (Fin N → EuclideanSpace ℝ (Fin m)))

/-- Lifting `slowInclusionMap A A_adv` to the joint `WithLp 2` state space `SlowFastSpace d N m`
with zero fast-component velocity yields a canonical `ODE.IsMarchaudMap`. -/
theorem isMarchaudMap_slowInclusionMap_lifted {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) :
    ODE.IsMarchaudMap (fun p : SlowFastSpace d N m ↦
      {q : SlowFastSpace d N m |
        q.fst ∈ slowInclusionMap A A_adv p.fst p.snd.ofLp ∧ q.snd = 0}) := by
  have hA := isDictionaryBound_canonicalDictBound A
  rw [ODE.isMarchaudMap_iff]
  refine ⟨fun p ↦ ?_, fun p q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := slowInclusionMap_nonempty A A_adv p.fst p.snd.ofLp
    exact ⟨WithLp.toLp 2 (v, 0), hv, rfl⟩
  · refine ⟨convex_slowInclusionMap A A_adv p.fst p.snd.ofLp hq₁.1 hq₂.1 ha hb hab, ?_⟩
    change a • q₁.snd + b • q₂.snd = 0; rw [hq₁.2, hq₂.2, smul_zero, smul_zero, add_zero]
  · rw [ODE.hasClosedGraphSetValued_iff]
    let e₁ := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
      (WithLp 2 (Fin N → EuclideanSpace ℝ (Fin m)))
    let e₂ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m))
    have hcont₁ : Continuous (fun r : SlowFastSpace d N m × SlowFastSpace d N m ↦
        (((e₁ r.1).1, e₂ (e₁ r.1).2), (e₁ r.2).1)) :=
      (((continuous_fst.comp (e₁.continuous.comp continuous_fst)).prodMk
        (e₂.continuous.comp (continuous_snd.comp (e₁.continuous.comp continuous_fst)))).prodMk
        (continuous_fst.comp (e₁.continuous.comp continuous_snd)))
    exact ((isClosed_graph_slowInclusionMap A A_adv).preimage hcont₁).inter
      (isClosed_eq (continuous_snd.comp (e₁.continuous.comp continuous_snd)) continuous_const)
  · rw [ODE.isLocallyBoundedSetValued_iff]
    refine fun _ ↦ ⟨Set.univ, univ_mem, (m : ℝ) * (N : ℝ) * canonicalDictBound A, fun _ _ q hq ↦ ?_⟩
    have hnorm : ‖q‖ = ‖q.fst‖ := by rw [WithLp.prod_norm_eq_of_L2, hq.2]; simp
    rw [hnorm]; exact norm_le_of_mem_slowInclusionMap hA hq.1

/-! ### 2. Limiting Set-Valued Map $H$, Marchaud Property, and Carathéodory Existence -/

/-- Limiting single-timescale set-valued drift
$H(x) = H_2(x, ((A^{(w)})^\top \nabla f(x))_{w=1}^N) \subseteq \mathbb{R}^d$ obtained once the fast
iterates $y^{(w)}$ equilibrate at $(A^{(w)})^\top \nabla f(x)$ for all honest workers
$w \in \mathcal{A}^c$. -/
noncomputable def limitingInclusionMap {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  slowInclusionMap A A_adv x (fun w ↦ dictTranspose A w (gradf x))

/-- Definitional expansion of `limitingInclusionMap`. -/
theorem limitingInclusionMap_def {d N m : ℕ} (A : WorkerDictionary d N m) (A_adv : Finset (Fin N))
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    limitingInclusionMap A A_adv gradf x =
      slowInclusionMap A A_adv x (fun w ↦ dictTranspose A w (gradf x)) := by rfl

@[simp, grind =]
theorem mem_limitingInclusionMap_iff {d N m : ℕ} {A : WorkerDictionary d N m}
    {A_adv : Finset (Fin N)} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ limitingInclusionMap A A_adv gradf x ↔ ∃ ξ : Fin N → EuclideanSpace ℝ (Fin m),
      (∀ w ∈ A_adv, ξ w ∈ unitCubeSet m) ∧
      (∀ w ∈ A_advᶜ, ξ w ∈ ODE.euclideanSetValuedSgn (-dictTranspose A w (gradf x))) ∧
      v = ∑ w : Fin N, dictApply A w (ξ w) := by simp [limitingInclusionMap_def]

/-- For every parameter $x$ and arbitrary auxiliary state $y$, `idealSlowDrift A A_adv gradf x y`
belongs to `limitingInclusionMap A A_adv gradf x`. -/
theorem idealSlowDrift_mem_limitingInclusionMap {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    idealSlowDrift A A_adv gradf x y ∈ limitingInclusionMap A A_adv gradf x := by
  classical
  refine ⟨fun w ↦ if w ∈ A_adv then vecSgn (-y w) else vecSgn (-dictTranspose A w (gradf x)),
    fun w hw ↦ by simp only [hw, ite_true]; exact abs_vecSgn_apply_le_one (-y w),
    fun w hw ↦ by
      simp only [Finset.mem_compl.mp hw, ite_false]
      exact vecSgn_mem_euclideanSetValuedSgn (-dictTranspose A w (gradf x)), ?_⟩
  rw [← Finset.sum_add_sum_compl A_adv, idealSlowDrift_def]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun w hw ↦ by simp [hw])
    (Finset.sum_congr rfl fun w hw ↦ by simp [Finset.mem_compl.mp hw])

/-- Uniform Euclidean norm bound `‖v‖ ≤ m * N * A_bar` for all
`v ∈ limitingInclusionMap A A_adv gradf x` under `IsDictionaryBound A A_bar`. -/
theorem norm_le_of_mem_limitingInclusionMap {d N m : ℕ} {A : WorkerDictionary d N m} {A_bar : ℝ}
    {A_adv : Finset (Fin N)} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x v : EuclideanSpace ℝ (Fin d)} (hA : IsDictionaryBound A A_bar)
    (hv : v ∈ limitingInclusionMap A A_adv gradf x) : ‖v‖ ≤ (m : ℝ) * (N : ℝ) * A_bar :=
  norm_le_of_mem_slowInclusionMap hA hv

private lemma isMarchaudMap_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Set E} (hH : ODE.IsMarchaudMap H) : ODE.IsMarchaudMap (fun x ↦ -H x) := by
  rw [ODE.isMarchaudMap_iff]
  refine ⟨fun x ↦ (hH.nonempty x).neg, fun x ↦ (hH.convex x).neg,
    hH.hasClosedGraph.preimage (continuous_fst.prodMk continuous_snd.neg), fun x ↦ ?_⟩
  obtain ⟨U, hU, M, hM⟩ := hH.isLocallyBounded x
  exact ⟨U, hU, M, fun y hy v hv ↦ by rw [← norm_neg]; exact hM y hy (-v) hv⟩

/-- When `gradf` is continuous, `limitingInclusionMap A A_adv gradf` is a Marchaud map. -/
theorem isMarchaudMap_limitingInclusionMap {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Continuous gradf) : ODE.IsMarchaudMap (limitingInclusionMap A A_adv gradf) := by
  have hA := isDictionaryBound_canonicalDictBound A
  rw [ODE.isMarchaudMap_iff]
  refine ⟨fun x ↦ slowInclusionMap_nonempty A A_adv x _,
    fun x ↦ convex_slowInclusionMap A A_adv x _, ?_,
    fun _ ↦ ⟨Set.univ, univ_mem, (m : ℝ) * (N : ℝ) * canonicalDictBound A,
      fun _ _ _ hv ↦ norm_le_of_mem_limitingInclusionMap hA hv⟩⟩
  have hcont : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((p.1, fun w : Fin N ↦ dictTranspose A w (gradf p.1)), p.2)) :=
    (continuous_fst.prodMk
      (continuous_pi fun w ↦ (continuous_dictTranspose A w).comp (hgrad.comp continuous_fst)))
      |>.prodMk continuous_snd
  exact (isClosed_graph_slowInclusionMap A A_adv).preimage hcont

/-- When `gradf` is continuous, the negated map `x ↦ -limitingInclusionMap A A_adv gradf x` is also
a Marchaud map (matching the $\dot{\gamma} \in -H_{\mathrm{neg}}(\gamma)$ convention of
`ODE.IsDiffInclusionSol`). -/
theorem isMarchaudMap_neg_limitingInclusionMap {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Continuous gradf) :
    ODE.IsMarchaudMap (fun x ↦ -limitingInclusionMap A A_adv gradf x) :=
  isMarchaudMap_neg (isMarchaudMap_limitingInclusionMap A A_adv hgrad)

/-- Global Carathéodory existence for the limiting differential inclusion
$\dot{\gamma}(t) \in H(\gamma(t))$: when `gradf` is continuous, every initial state
$x_0 \in \mathbb{R}^d$ admits a global forward solution on $[0, \infty)$. -/
theorem exists_caratheodory_sol_limitingInclusionMap {d N m : ℕ}
    (A : WorkerDictionary d N m) (A_adv : Finset (Fin N))
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Continuous gradf) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), γ 0 = x₀ ∧
      ODE.IsNonautDiffInclusionSolFrom (fun _ x ↦ limitingInclusionMap A A_adv gradf x) 0 γ := by
  have hA := isDictionaryBound_canonicalDictBound A
  have hR : 0 ≤ (m : ℝ) * (N : ℝ) * canonicalDictBound A :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)) hA.pos.le
  obtain ⟨γ, hγ0, hγ_sol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud
    (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (isMarchaudMap_limitingInclusionMap A A_adv hgrad) hR
    (fun _ _ hw ↦ norm_le_of_mem_limitingInclusionMap hA hw) (t₀ := 0) (g := 0)
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ ↦ ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩) x₀
  refine ⟨γ, hγ0, hγ_sol.mono_field fun _ _ _ y ⟨w, hw, hy⟩ ↦ ?_⟩
  have hyw : y = w := by simpa using hy
  exact hyw ▸ hw

/-! ### 3. Set-Valued Lie Derivative Dissipation and Asymptotic Stability -/

/-- Set-valued Lie derivative $\ell^1$ margin bound: under `HasDirectionalMargin A A_adv η`, every
$v \in \mathrm{limitingInclusionMap}\,A\,A_{\mathrm{adv}}\,\mathrm{gradf}\,x$ satisfies
$\langle \nabla f(x), v \rangle \le -\eta \|\nabla f(x)\|_1$. -/
theorem inner_gradf_le_of_mem_limitingInclusionMap {d N m : ℕ}
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)} {η : ℝ}
    (hmargin : HasDirectionalMargin A A_adv η)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ limitingInclusionMap A A_adv gradf x) :
    inner ℝ (gradf x) v ≤ -η * l1Norm (gradf x) := by
  obtain ⟨ξ, hadv, hhon, rfl⟩ := hv
  rw [← Finset.sum_add_sum_compl A_adv, inner_add_right, inner_sum, inner_sum]
  have h_adv : ∑ w ∈ A_adv, inner ℝ (gradf x) (dictApply A w (ξ w)) ≤
      ∑ w ∈ A_adv, l1Norm (dictTranspose A w (gradf x)) :=
    Finset.sum_le_sum fun w hw ↦ by
      rw [inner_eq_inner_dictTranspose_of_dictApply]
      exact (le_abs_self _).trans (abs_inner_le_l1Norm_of_abs_le_one (hadv w hw))
  have h_hon : ∑ w ∈ A_advᶜ, inner ℝ (gradf x) (dictApply A w (ξ w)) =
      -∑ w ∈ A_advᶜ, l1Norm (dictTranspose A w (gradf x)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [inner_eq_inner_dictTranspose_of_dictApply]
    have hneg : -ξ w ∈ ODE.euclideanSetValuedSgn (dictTranspose A w (gradf x)) := by
      simpa using ODE.neg_mem_euclideanSetValuedSgn_neg (hhon w hw)
    have hpair := ODE.inner_of_mem_euclideanSetValuedSgn hneg
    rw [inner_neg_right] at hpair; linarith [l1Norm_def (dictTranspose A w (gradf x))]
  linarith [hmargin.2 A_adv le_rfl (gradf x)]

/-- Stationarity characterization of the set-valued Lie derivative: under
`HasDirectionalMargin A A_adv η`, `0` belongs to the image of `limitingInclusionMap` under
`v ↦ ⟪gradf x, v⟫` if and only if `x ∈ stationarySet gradf`. -/
theorem zero_mem_lieDeriv_limitingInclusionMap_iff {d N m : ℕ}
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)} {η : ℝ}
    (hmargin : HasDirectionalMargin A A_adv η)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (0 : ℝ) ∈ (fun v ↦ inner ℝ (gradf x) v) '' limitingInclusionMap A A_adv gradf x ↔
      x ∈ stationarySet gradf := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨v, hv, h0⟩; dsimp only at h0
    have hle := inner_gradf_le_of_mem_limitingInclusionMap hmargin gradf hv
    rw [h0] at hle
    exact l1Norm_eq_zero_iff.mp (le_antisymm (by nlinarith [hmargin.1]) (l1Norm_nonneg _))
  · obtain ⟨v, hv⟩ := slowInclusionMap_nonempty A A_adv x (fun w ↦ dictTranspose A w (gradf x))
    exact ⟨v, hv, by simp [mem_stationarySet_iff.mp hx]⟩

section Stability

variable {d N m : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
  {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}

private lemma f_sub_le_neg_integral_of_solOn (hf : IsSmoothCoerciveObjective f gradf L) {η T : ℝ}
    (hmargin : HasDirectionalMargin A A_adv η) (hT : 0 < T) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ODE.IsNonautDiffInclusionSolOn (fun _ x ↦ limitingInclusionMap A A_adv gradf x) 0 T γ) :
    f (γ T) - f (γ 0) ≤ -η * ∫ u in (0 : ℝ)..T, l1Norm (gradf (γ u)) := by
  have hA := isDictionaryBound_canonicalDictBound A
  obtain ⟨v, hv_int, hrep, hae⟩ := hγ
  have hM : ∃ M : ℝ, ∀ᵐ u ∂(volume.restrict (Set.Icc 0 T)), ‖v u‖ ≤ M :=
    ⟨(m : ℝ) * (N : ℝ) * canonicalDictBound A,
      hae.mono fun _ hu ↦ norm_le_of_mem_limitingInclusionMap hA hu⟩
  have hcons := ODE.isConservativeField_of_hasGradientAt hf.hasGradientAt hf.continuous_gradf
  obtain ⟨hg_int, hg_eq⟩ := hcons.integral_eq_sub hT hM hv_int hrep
    (Eventually.of_forall fun u ↦ Set.mem_singleton (gradf (γ u)))
  have hf_diff : f (γ T) - f (γ 0) = ∫ u in (0 : ℝ)..T, inner ℝ (gradf (γ u)) (v u) := by
    linarith [hg_eq T ⟨hT.le, le_rfl⟩]
  have hcont_rhs : ContinuousOn (fun u ↦ (-η) * l1Norm (gradf (γ u))) (Set.Icc 0 T) :=
    continuousOn_const.mul <| (continuous_l1Norm.comp hf.continuous_gradf).comp_continuousOn <|
      ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨v, hv_int, hrep⟩
  have hrhs_int : IntervalIntegrable (fun u ↦ (-η) * l1Norm (gradf (γ u))) volume 0 T :=
    (Set.uIcc_of_le hT.le ▸ hcont_rhs).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_ae_restrict hT.le hg_int hrhs_int
    (hae.mono fun _ hu ↦ inner_gradf_le_of_mem_limitingInclusionMap hmargin gradf hu)
  rwa [← hf_diff, intervalIntegral.integral_const_mul] at hmono

/-- Quantitative $\ell^1$ gradient dissipation of `f` along any Carathéodory solution `γ` of
$\dot{\gamma} \in H(\gamma)$ on $[s, t]$ (`0 ≤ s ≤ t`). -/
theorem f_sub_le_neg_integral_of_sol (hf : IsSmoothCoerciveObjective f gradf L) {η : ℝ}
    (hmargin : HasDirectionalMargin A A_adv η) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ODE.IsNonautDiffInclusionSolFrom (fun _ x ↦ limitingInclusionMap A A_adv gradf x) 0 γ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    f (γ t) - f (γ s) ≤ -η * ∫ u in s..t, l1Norm (gradf (γ u)) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · have hstep := f_sub_le_neg_integral_of_solOn hf hmargin (sub_pos.mpr hlt)
      ((hγ.shift hs).2 (t - s) (sub_pos.mpr hlt))
    simpa only [zero_add, intervalIntegral.integral_comp_add_right
      (fun r ↦ l1Norm (gradf (γ r))) s, sub_add_cancel] using hstep

/-- Monotonicity of `f` along any Carathéodory solution `γ` of $\dot{\gamma} \in H(\gamma)$:
`f (γ t) ≤ f (γ s)` for `0 ≤ s ≤ t`. -/
theorem f_le_of_sol (hf : IsSmoothCoerciveObjective f gradf L) {η : ℝ}
    (hmargin : HasDirectionalMargin A A_adv η) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ODE.IsNonautDiffInclusionSolFrom (fun _ x ↦ limitingInclusionMap A A_adv gradf x) 0 γ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : f (γ t) ≤ f (γ s) := by
  have hdiss := f_sub_le_neg_integral_of_sol hf hmargin hγ hs hst
  have hint_nn : 0 ≤ ∫ u in s..t, l1Norm (gradf (γ u)) :=
    intervalIntegral.integral_nonneg hst fun _ _ ↦ l1Norm_nonneg _
  nlinarith [hmargin.1]

/-- Under `IsSmoothCoerciveObjective` and `SatisfiesDirectionalRobustness`, the objective `f` is a
global `ODE.IsDiffInclusionLyapunov` function for `x ↦ -limitingInclusionMap A A_adv gradf x`
relative to `stationarySet gradf`. -/
theorem isDiffInclusionLyapunov_neg_limitingInclusionMap
    (hf : IsSmoothCoerciveObjective f gradf L) (hrob : SatisfiesDirectionalRobustness A A_adv) :
    ODE.IsDiffInclusionLyapunov (fun x ↦ -limitingInclusionMap A A_adv gradf x)
      (stationarySet gradf) f := by
  obtain ⟨η, hη_pos, hmargin⟩ := exists_hasDirectionalMargin_all hrob
  rw [ODE.isDiffInclusionLyapunov_iff_on_univ]
  refine ODE.isDiffInclusionLyapunovOn_of_integral_dissipation
    (φ := fun x ↦ η * l1Norm (gradf x)) hf.isClosed_stationarySet hf.continuous_f.continuousOn
    (continuous_const.mul (continuous_l1Norm.comp hf.continuous_gradf)).continuousOn
    (fun _ _ ↦ mul_nonneg hη_pos.le (l1Norm_nonneg _))
    (fun _ _ hx ↦ mul_pos hη_pos (l1Norm_pos_iff.mpr hx)) fun T hT γ hγ _ ↦ ?_
  have hsol : ODE.IsNonautDiffInclusionSolOn
      (fun _ x ↦ limitingInclusionMap A A_adv gradf x) 0 T γ := by
    obtain ⟨v, hv_int, hrep, hae⟩ := hγ
    exact ⟨v, hv_int, hrep, hae.mono fun _ ht ↦ by simpa [neg_neg] using ht⟩
  simpa only [intervalIntegral.integral_const_mul, neg_mul] using
    f_sub_le_neg_integral_of_solOn hf hmargin hT hsol

private lemma lipschitzWith_l1Norm (d : ℕ) :
    LipschitzWith (Real.toNNReal (Real.sqrt d)) (l1Norm : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun u w ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg d), Real.dist_eq, dist_eq_norm]
  have h1 := sub_add_cancel u w ▸ l1Norm_add_le (u - w) w
  have h2 := l1Norm_neg (u - w) ▸ neg_sub u w ▸ sub_add_cancel w u ▸ l1Norm_add_le (w - u) u
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (l1Norm_le_sqrt_mul_norm (u - w))

private lemma lipschitzOnWith_of_sol {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ODE.IsNonautDiffInclusionSolFrom (fun _ x ↦ limitingInclusionMap A A_adv gradf x) 0 γ) :
    ∃ M : ℝ≥0, LipschitzOnWith M γ (Set.Ici 0) := by
  have hA := isDictionaryBound_canonicalDictBound A
  let M : ℝ≥0 := ⟨(m : ℝ) * (N : ℝ) * canonicalDictBound A,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)) hA.pos.le⟩
  refine ⟨M, lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ ?_⟩
  obtain ⟨v, hv_int, hrep, hae⟩ := hγ.2 (max s t + 1)
    (by linarith [Set.mem_Ici.mp hs, le_max_left s t])
  have hlip := ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (M := M) hv_int hrep
    (hae.mono fun _ hu ↦ norm_le_of_mem_limitingInclusionMap hA hu)
  exact (lipschitzOnWith_iff_dist_le_mul.mp hlip)
    s ⟨hs, by linarith [le_max_left s t]⟩ t ⟨ht, by linarith [le_max_right s t]⟩

private lemma tendsto_zero_of_lipschitzOnWith_nonneg_integral_bdd
    {φ : ℝ → ℝ} {K_lip : ℝ≥0} {C : ℝ} (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_lip : LipschitzOnWith K_lip φ (Set.Ici 0)) (hint : ∀ T ≥ 0, ∫ u in (0 : ℝ)..T, φ u ≤ C) :
    Tendsto φ atTop (𝓝 0) := by
  have hφ_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable φ volume a b := fun a b ha hab ↦
    (hφ_lip.continuousOn.mono fun _ hx ↦ ha.trans (Set.uIcc_of_le hab ▸ hx).1).intervalIntegrable
  let I : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, φ u
  have hI_mono : MonotoneOn I (Set.Ici 0) := fun a ha b hb hab ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hφ_int 0 a le_rfl ha) (hφ_int a b ha hab)
    have hnn : 0 ≤ ∫ u in a..b, φ u :=
      intervalIntegral.integral_nonneg hab fun u hu ↦ hφ_nn u (ha.trans hu.1)
    dsimp only [I]; linarith
  have hne : (I '' Set.Ici 0).Nonempty := ⟨I 0, 0, le_rfl, rfl⟩
  have hbdd : BddAbove (I '' Set.Ici 0) := ⟨C, by rintro _ ⟨t, ht, rfl⟩; exact hint t ht⟩
  let S : ℝ := sSup (I '' Set.Ici 0)
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := ε / (2 * ((K_lip : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨_, ⟨T, hT, rfl⟩, hTS⟩ := exists_lt_of_lt_csSup hne
    (sub_lt_self S (show 0 < (ε / 2) * δ by positivity))
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT.trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ_nn t ht0)]
  by_contra hge; push Not at hge
  have hlow : ∀ u ∈ Set.Icc t (t + δ), ε / 2 ≤ φ u := fun u hu ↦ by
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hφ_lip) u (ht0.trans hu.1) t ht0
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)] at h1
    have hpos : 0 < (K_lip : ℝ) + 1 := by positivity
    have h2 : (K_lip : ℝ) * (u - t) < ε / 2 :=
      calc (K_lip : ℝ) * (u - t)
          ≤ (K_lip : ℝ) * δ := mul_le_mul_of_nonneg_left (by linarith [hu.2]) K_lip.coe_nonneg
        _ < ((K_lip : ℝ) + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
        _ = ε / 2 := by dsimp only [δ]; field_simp [hpos.ne']
    linarith [(abs_le.mp h1).1]
  have hint_ge : (ε / 2) * δ ≤ ∫ u in t..(t + δ), φ u := by
    have hconst : ∫ _u in t..(t + δ), (ε / 2) = (ε / 2) * δ := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hφ_int t (t + δ) ht0 (by linarith)) hlow
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hφ_int 0 t le_rfl ht0) (hφ_int t (t + δ) ht0 (by linarith))
  have hI_le : I (t + δ) ≤ S := le_csSup hbdd ⟨t + δ, Set.mem_Ici.mpr (by linarith), rfl⟩
  have hIT : I T ≤ I t := hI_mono hT ht0 ht
  dsimp only [I] at hI_le hIT hTS; linarith

/-- Along every global Carathéodory solution `γ` of $\dot{\gamma} \in H(\gamma)$ under
`IsSmoothCoerciveObjective` and `SatisfiesDirectionalRobustness`, the gradient `gradf (γ t)`
converges to `0` as $t \to +\infty$. -/
theorem tendsto_gradf_zero_of_sol (hf : IsSmoothCoerciveObjective f gradf L)
    (hrob : SatisfiesDirectionalRobustness A A_adv) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ODE.IsNonautDiffInclusionSolFrom (fun _ x ↦ limitingInclusionMap A A_adv gradf x) 0 γ) :
    Tendsto (fun t ↦ gradf (γ t)) atTop (𝓝 0) := by
  obtain ⟨η, hη_pos, hmargin⟩ := exists_hasDirectionalMargin_all hrob
  obtain ⟨M, hγ_lip⟩ := lipschitzOnWith_of_sol hγ
  have hφ_lip : LipschitzOnWith ((Real.toNNReal (Real.sqrt d) * Real.toNNReal L) * M)
      (fun t ↦ l1Norm (gradf (γ t))) (Set.Ici 0) :=
    ((lipschitzWith_l1Norm d).comp hf.lipschitzWith_gradf).comp_lipschitzOnWith hγ_lip
  have hint_bdd : ∀ T ≥ 0,
      ∫ u in (0 : ℝ)..T, l1Norm (gradf (γ u)) ≤ (f (γ 0) - sInf (Set.range f)) / η := fun T hT ↦ by
    rw [le_div_iff₀ hη_pos]
    linarith [f_sub_le_neg_integral_of_sol hf hmargin hγ le_rfl hT, hf.sInf_range_le (γ T)]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ norm_le_l1Norm (gradf (γ t)))
    (tendsto_zero_of_lipschitzOnWith_nonneg_integral_bdd (fun _ _ ↦ l1Norm_nonneg _)
      hφ_lip hint_bdd)

/-- Asymptotic stability of the limiting differential inclusion $\dot{\gamma} \in H(\gamma)$:
under `IsSmoothCoerciveObjective` and `SatisfiesDirectionalRobustness`, every global Carathéodory
solution `γ` converges asymptotically to `stationarySet gradf`, i.e.
`Metric.infDist (γ t) (stationarySet gradf) → 0` as $t \to +\infty$. -/
theorem tendsto_infDist_stationarySet_of_sol (hf : IsSmoothCoerciveObjective f gradf L)
    (hrob : SatisfiesDirectionalRobustness A A_adv) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ODE.IsNonautDiffInclusionSolFrom (fun _ x ↦ limitingInclusionMap A A_adv gradf x) 0 γ) :
    Tendsto (fun t ↦ Metric.infDist (γ t) (stationarySet gradf)) atTop (𝓝 0) := by
  obtain ⟨η, _, hmargin⟩ := exists_hasDirectionalMargin_all hrob
  have hgrad_zero := tendsto_gradf_zero_of_sol hf hrob hγ
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε₀, hε₀, hbad⟩ := hnot
  have hseq : ∀ k : ℕ, ∃ t : ℝ, (k : ℝ) ≤ t ∧
      ε₀ ≤ Metric.infDist (γ t) (stationarySet gradf) := fun k ↦ by
    obtain ⟨t, ht, hdist⟩ := hbad (k : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hdist; exact ⟨t, ht, hdist⟩
  choose ts hts_ge hts_far using hseq
  have hts_atTop : Tendsto ts atTop atTop := tendsto_atTop_mono hts_ge tendsto_natCast_atTop_atTop
  have hts_K : ∀ k : ℕ, γ (ts k) ∈ {x | f x ≤ f (γ 0)} := fun k ↦
    f_le_of_sol hf hmargin hγ le_rfl ((Nat.cast_nonneg k).trans (hts_ge k))
  obtain ⟨x_star, _, φ, hφ_mono, hx_lim⟩ :=
    (hf.isCompact_sublevel (f (γ 0))).tendsto_subseq hts_K
  have hgrad_star : gradf x_star = 0 :=
    tendsto_nhds_unique (hf.continuous_gradf.continuousAt.tendsto.comp hx_lim)
      (hgrad_zero.comp (hts_atTop.comp hφ_mono.tendsto_atTop))
  have hinf_lim : Tendsto (fun j ↦ Metric.infDist (γ (ts (φ j))) (stationarySet gradf))
      atTop (𝓝 0) := by
    rw [← Metric.infDist_zero_of_mem (s := stationarySet gradf) hgrad_star]
    exact (Metric.continuous_infDist_pt (stationarySet gradf)).continuousAt.tendsto.comp hx_lim
  linarith [ge_of_tendsto hinf_lim (Eventually.of_forall fun j ↦ hts_far (φ j))]

end Stability

/-! ### 4. Deterministic Two-Timescale Perturbed-Inclusion Trajectory Convergence -/

private lemma extract_strictMono_of_frequently {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, P n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, P (ψ k) := by
  have hfreq := Filter.frequently_atTop.mp hP
  let step : ℕ → ℕ := fun m ↦ (hfreq (m + 1)).choose
  let ψ : ℕ → ℕ := Nat.rec (step 0) fun _ prev ↦ step prev
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ (hfreq (ψ k + 1)).choose_spec.1, fun k ↦ ?_⟩
  cases k with
  | zero => exact (hfreq 1).choose_spec.2
  | succ k => exact (hfreq (ψ k + 1)).choose_spec.2

private lemma eventually_neg_mem_enlargement_twoTimescale {d N m : ℕ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgrad : Continuous gradf)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    {x r v : ℕ → EuclideanSpace ℝ (Fin d)} {y : ℕ → Fin N → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hx_K : ∀ n, x n ∈ K)
    (htrack : ∀ w ∈ A_advᶜ,
      Tendsto (fun n ↦ y n w - dictTranspose A w (gradf (x n))) atTop (𝓝 0))
    (hr_zero : Tendsto r atTop (𝓝 0))
    (hv_mem : ∀ n, v n ∈ slowInclusionMap A A_adv (x n) (y n)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, -v n ∈ ODE.setValuedEnlargement
      (fun z ↦ -limitingInclusionMap A A_adv gradf z) δ (x n + r n) := by
  let H_neg := fun z ↦ -limitingInclusionMap A A_adv gradf z
  by_contra hnot
  obtain ⟨ψ, hψ_mono, hbad⟩ := extract_strictMono_of_frequently (Filter.not_eventually.mp hnot)
  choose ξ hadv hhon hv_eq using fun k ↦ hv_mem (ψ k)
  have hprod_mem : ∀ k, (x (ψ k), ξ k) ∈
      K ×ˢ Set.pi Set.univ (fun _ : Fin N ↦ unitCubeSet m) := fun k ↦
    ⟨hx_K (ψ k), fun w _ ↦ if hw : w ∈ A_adv then hadv k w hw
      else euclideanSetValuedSgn_subset_unitCubeSet _ (hhon k w (Finset.mem_compl.mpr hw))⟩
  obtain ⟨⟨x_star, ξ_star⟩, ⟨_, hξ_star_cube⟩, σ, hσ_mono, hsub_lim⟩ :=
    (hK.prod (isCompact_univ_pi fun _ : Fin N ↦ isCompact_unitCubeSet m)).tendsto_subseq hprod_mem
  have hx_lim : Tendsto (fun j ↦ x (ψ (σ j))) atTop (𝓝 x_star) :=
    continuous_fst.continuousAt.tendsto.comp hsub_lim
  have hξ_lim : Tendsto (fun j ↦ ξ (σ j)) atTop (𝓝 ξ_star) :=
    continuous_snd.continuousAt.tendsto.comp hsub_lim
  have hidx : Tendsto (fun j ↦ ψ (σ j)) atTop atTop := (hψ_mono.comp hσ_mono).tendsto_atTop
  have hv_star_mem : dictSumCLM A ξ_star ∈ limitingInclusionMap A A_adv gradf x_star := by
    refine ⟨ξ_star, fun w _ ↦ hξ_star_cube w trivial, fun w hw ↦ ?_, rfl⟩
    have hdiff : Tendsto (fun j ↦ y (ψ (σ j)) w - dictTranspose A w (gradf (x (ψ (σ j)))))
        atTop (𝓝 0) := (htrack w hw).comp hidx
    have hbase : Tendsto (fun j ↦ dictTranspose A w (gradf (x (ψ (σ j))))) atTop
        (𝓝 (dictTranspose A w (gradf x_star))) :=
      ((continuous_dictTranspose A w).comp hgrad).continuousAt.tendsto.comp hx_lim
    have hy_lim : Tendsto (fun j ↦ -y (ψ (σ j)) w) atTop
        (𝓝 (-dictTranspose A w (gradf x_star))) := by
      have hsum := hdiff.add hbase; rw [zero_add] at hsum
      exact (hsum.congr fun _ ↦ sub_add_cancel _ _).neg
    exact ODE.isMarchaudMap_euclideanSetValuedSgn.hasClosedGraph.mem_of_tendsto
      hy_lim (tendsto_pi_nhds.mp hξ_lim w) fun j ↦ hhon (σ j) w hw
  have hr_sub : Tendsto (fun j ↦ r (ψ (σ j))) atTop (𝓝 0) := hr_zero.comp hidx
  have hu_lim : Tendsto (fun j ↦ x (ψ (σ j)) + r (ψ (σ j))) atTop (𝓝 x_star) := by
    simpa only [add_zero] using hx_lim.add hr_sub
  have hnv_lim : Tendsto (fun j ↦ -v (ψ (σ j))) atTop (𝓝 (-dictSumCLM A ξ_star)) := by
    have hv_sub : Tendsto (fun j ↦ v (ψ (σ j))) atTop (𝓝 (dictSumCLM A ξ_star)) := by
      simpa only [Function.comp_def, hv_eq, dictSumCLM_apply] using
        (dictSumCLM A).continuous.continuousAt.tendsto.comp hξ_lim
    exact hv_sub.neg
  have hev₁ : ∀ᶠ j in atTop, dist x_star (x (ψ (σ j)) + r (ψ (σ j))) ≤ δ :=
    (Metric.tendsto_nhds.mp hu_lim δ hδ).mono fun _ hj ↦ by rw [dist_comm]; exact hj.le
  have hev₂ : ∀ᶠ j in atTop, dist (-v (ψ (σ j))) (-dictSumCLM A ξ_star) ≤ δ :=
    (Metric.tendsto_nhds.mp hnv_lim δ hδ).mono fun _ hj ↦ hj.le
  obtain ⟨j₀, hj₁, hj₂⟩ := (hev₁.and hev₂).exists
  exact hbad (σ j₀) ⟨x_star, hj₁, -dictSumCLM A ξ_star, by simpa [H_neg] using hv_star_mem, hj₂⟩

/-- **Deterministic two-timescale perturbed-inclusion trajectory convergence**: if a bounded slow
iterate sequence `x n` with convergent objective values `f (x n) → f_lim`, vanishing honest
tracking errors `y n w - dictTranspose A w (gradf (x n)) → 0` for all `w ∈ A_advᶜ`, and a vanishing
perturbation `r n → 0` satisfies `(x (n + 1) + r (n + 1)) = (x n + r n) + α n • v n` with
`v n ∈ slowInclusionMap A A_adv (x n) (y n)` for diminishing non-summable step sizes `α n > 0`,
then `Metric.infDist (x n) (stationarySet gradf) → 0`. -/
theorem tendsto_infDist_stationarySet_of_perturbed_twoTimescale {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hrob : SatisfiesDirectionalRobustness A A_adv)
    {α : ℕ → ℝ} (hα_pos : ∀ n, 0 < α n) (hα_div : ¬ Summable α) (hα_zero : Tendsto α atTop (𝓝 0))
    {x r : ℕ → EuclideanSpace ℝ (Fin d)} {y : ℕ → Fin N → EuclideanSpace ℝ (Fin m)}
    {v : ℕ → EuclideanSpace ℝ (Fin d)} (hbdd_x : BddAbove (Set.range fun n ↦ ‖x n‖))
    (hf_conv : ∃ f_lim : ℝ, Tendsto (fun n ↦ f (x n)) atTop (𝓝 f_lim))
    (htrack : ∀ w ∈ A_advᶜ,
      Tendsto (fun n ↦ y n w - dictTranspose A w (gradf (x n))) atTop (𝓝 0))
    (hr_zero : Tendsto r atTop (𝓝 0))
    (hstep : ∀ n, x (n + 1) + r (n + 1) = (x n + r n) + α n • v n)
    (hv_mem : ∀ n, v n ∈ slowInclusionMap A A_adv (x n) (y n)) :
    Tendsto (fun n ↦ Metric.infDist (x n) (stationarySet gradf)) atTop (𝓝 0) := by
  obtain ⟨f_lim, hf_lim⟩ := hf_conv
  obtain ⟨Rx, hRx⟩ := hbdd_x
  obtain ⟨Rr, hRr⟩ := isBounded_iff_forall_norm_le.mp hr_zero.cauchySeq.isBounded_range
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (max 0 Rx + max 0 Rr)
  have hK : IsCompact K := isCompact_closedBall 0 _
  let u : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ x n + r n
  have hx_norm : ∀ n, ‖x n‖ ≤ max 0 Rx := fun n ↦ (hRx ⟨n, rfl⟩).trans (le_max_right _ _)
  have hr_norm : ∀ n, ‖r n‖ ≤ max 0 Rr := fun n ↦ (hRr _ ⟨n, rfl⟩).trans (le_max_right _ _)
  have hx_K : ∀ n, x n ∈ K := fun n ↦ by
    simpa [K, dist_zero_right] using (hx_norm n).trans (le_add_of_nonneg_right (le_max_left 0 Rr))
  have hu_K : ∀ n, u n ∈ K := fun n ↦ by
    simpa [K, dist_zero_right] using (norm_add_le (x n) (r n)).trans
      (add_le_add (hx_norm n) (hr_norm n))
  have hA := isDictionaryBound_canonicalDictBound A
  set M : ℝ := (m : ℝ) * (N : ℝ) * canonicalDictBound A
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)) hA.pos.le
  have hv_norm : ∀ n, ‖v n‖ ≤ M := fun n ↦ norm_le_of_mem_slowInclusionMap hA (hv_mem n)
  let H_neg : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun z ↦ -limitingInclusionMap A A_adv gradf z
  have hH_neg : ODE.IsMarchaudMap H_neg :=
    isMarchaudMap_neg_limitingInclusionMap A A_adv hf.continuous_gradf
  have hLyap := isDiffInclusionLyapunov_neg_limitingInclusionMap hf hrob
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨σ, hσ, hdrop⟩ := ODE.exists_pos_lyapunov_drop_on_compact hH_neg hK (Set.subset_univ K)
    (hLyap.isDiffInclusionLyapunovOn Set.univ) hf.stationarySet_nonempty (half_pos hε)
  obtain ⟨ρ_f, hρf_pos, hρf⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf.continuous_f.continuousOn) (σ / 4) (by positivity)
  set ρ : ℝ := min (ε / 2) ρ_f / 4
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨ε_ub, hε_ub, δ, hδ, happrox⟩ :=
    ODE.exists_stepsize_approx_diffInclusionSolOn hH_neg hK zero_lt_one hρ_pos
  have hev_all :=
    ((hα_zero.eventually (gt_mem_nhds (lt_min hε_ub (show 0 < ρ / (M + 1) by positivity)))).mono
      fun _ h ↦ h.le).and <|
    (eventually_neg_mem_enlargement_twoTimescale
      hf.continuous_gradf hK hx_K htrack hr_zero hv_mem hδ).and <|
    ((Metric.tendsto_nhds.mp hr_zero ρ hρ_pos).mono fun _ h ↦ by simpa using h).and
    (Metric.tendsto_nhds.mp hf_lim (σ / 8) (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  by_contra hge; push Not at hge
  let z_s : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ u (n + k)
  let d_s : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ -v (n + k)
  let step_s : ℕ → ℝ := fun k ↦ α (n + k)
  have hstep_pos : ∀ k, 0 < step_s k := fun k ↦ hα_pos (n + k)
  have hstep_div : ¬ Summable step_s := by
    simpa [step_s, Nat.add_comm] using (summable_nat_add_iff n).not.mpr hα_div
  have hstep_rec : ∀ k, z_s (k + 1) = z_s k - step_s k • d_s k := fun k ↦ by
    simp only [z_s, d_s, step_s, u, show n + (k + 1) = (n + k) + 1 by omega,
      smul_neg, sub_neg_eq_add]
    exact hstep (n + k)
  obtain ⟨γ, hγ_sol, hγ_K, hγ_close⟩ := happrox z_s d_s step_s hstep_pos hstep_div
    (fun k ↦ ((hN₀ (n + k) (hn.trans (Nat.le_add_right n k))).1).trans (min_le_left _ _))
    hstep_rec (fun k ↦ hu_K (n + k))
    (fun k ↦ (hN₀ (n + k) (hn.trans (Nat.le_add_right n k))).2.1)
  have h0_u : dist (u n) (γ 0) < ρ := by
    simpa [z_s, interpolatedPath_zero] using hγ_close 0 ⟨le_rfl, zero_le_one⟩
  have h0_x : dist (x n) (u n) < ρ := by
    simpa [u, dist_eq_norm] using (hN₀ n hn).2.2.1
  have hdist0 : dist (x n) (γ 0) < 2 * ρ :=
    (dist_triangle (x n) (u n) (γ 0)).trans_lt (by linarith)
  have hinf0 : ε / 2 ≤ Metric.infDist (γ 0) (stationarySet gradf) := by
    have htri := Metric.infDist_le_infDist_add_dist (x := x n) (y := γ 0)
      (s := stationarySet gradf)
    have h2ρ : 2 * ρ < ε / 2 := by dsimp [ρ]; linarith [min_le_left (ε / 2) ρ_f]
    linarith
  have hf_drop := hdrop γ hγ_sol hγ_K hinf0
  have h3ρ : 3 * ρ < ρ_f := by dsimp [ρ]; linarith [min_le_right (ε / 2) ρ_f]
  have hf0_close := hρf (x n) (hx_K n) (γ 0) (hγ_K 0 ⟨le_rfl, zero_le_one⟩)
    (hdist0.trans (by linarith))
  set k₁ := stepClockIndex step_s 1
  set m₁ := n + k₁
  have hm₁_ge : N₀ ≤ m₁ := hn.trans (Nat.le_add_right n k₁)
  have hcell := stepClockIndex_spec hstep_pos hstep_div zero_lt_one
  have hcell_dist : dist (interpolatedPath step_s z_s 1) (u m₁) < ρ := by
    rw [dist_eq_norm]
    have h1 : ‖interpolatedPath step_s z_s 1 - z_s k₁‖ ≤ ‖z_s (k₁ + 1) - z_s k₁‖ :=
      norm_interpolatedPath_sub_le hstep_pos z_s ⟨hcell.1, hcell.2.le⟩
    have h2 : ‖z_s (k₁ + 1) - z_s k₁‖ = α m₁ * ‖v m₁‖ := by
      rw [hstep_rec k₁, sub_sub_cancel_left, norm_neg, norm_smul]
      simp [step_s, d_s, m₁, Real.norm_of_nonneg (hα_pos _).le]
    have hα_bd : α m₁ ≤ ρ / (M + 1) := ((hN₀ m₁ hm₁_ge).1).trans (min_le_right _ _)
    have h3 : α m₁ * ‖v m₁‖ < ρ := by
      have hpos : 0 < M + 1 := by positivity
      calc α m₁ * ‖v m₁‖ ≤ (ρ / (M + 1)) * M :=
            mul_le_mul hα_bd (hv_norm m₁) (norm_nonneg _) (by positivity)
        _ < (ρ / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ρ := by field_simp [hpos.ne']
    exact (h1.trans_eq h2).trans_lt h3
  have h1_γ := hγ_close 1 ⟨zero_le_one, le_rfl⟩
  have h1_x : dist (x m₁) (u m₁) < ρ := by simpa [u, dist_eq_norm] using (hN₀ m₁ hm₁_ge).2.2.1
  have hdist1 : dist (x m₁) (γ 1) < 3 * ρ := by
    have ht1 := dist_triangle (x m₁) (u m₁) (γ 1)
    have ht2 := dist_triangle (u m₁) (interpolatedPath step_s z_s 1) (γ 1)
    rw [dist_comm (interpolatedPath step_s z_s 1) (u m₁)] at hcell_dist
    linarith
  have hf1_close := hρf (x m₁) (hx_K m₁) (γ 1) (hγ_K 1 ⟨zero_le_one, le_rfl⟩)
    (hdist1.trans h3ρ)
  have hfn_lim := (hN₀ n hn).2.2.2
  have hfm1_lim := (hN₀ m₁ hm₁_ge).2.2.2
  rw [Real.dist_eq] at hf0_close hf1_close hfn_lim hfm1_lim
  linarith [(abs_lt.mp hf0_close).1, (abs_lt.mp hf0_close).2,
    (abs_lt.mp hf1_close).1, (abs_lt.mp hf1_close).2,
    (abs_lt.mp hfn_lim).1, (abs_lt.mp hfn_lim).2,
    (abs_lt.mp hfm1_lim).1, (abs_lt.mp hfm1_lim).2]

end Papers.arxiv_2605_09337
