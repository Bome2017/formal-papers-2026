module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Deep belief networks are
   exact", arXiv:2609.05572 (v1), https://arxiv.org/abs/2609.05572. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import Papers.arxiv_2609_05572.UniformConvergence

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Proof of Theorem 1: Exact Representation by Sigmoid Belief Networks

This module completes the formalization of Gleb Smirnov's paper
*Deep belief networks are exact* (`arXiv:2609.05572v1`) by establishing Theorem 1
via the Brouwer fixed-point argument of Section 3, the Sutskever–Hinton
universal approximation theorem of Sections 1–2, and an explicit non-vacuity witness at $n = 2$.

## Main declarations

- `Papers.arxiv_2609_05572.visibleDist_mem_openSimplex`: necessity of strict positivity — every
  finite-parameter sigmoid belief network has visible distribution in $\Delta^\circ$.
- `Papers.arxiv_2609_05572.exact_representation`: **Theorem 1** for $n \ge 1$:
  every strictly positive probability distribution $\pi \in \Delta^\circ$ on $\{-1, 1\}^n$ is
  exactly represented by a finite-parameter sigmoid belief network of maximal layer width $n + 1$
  and depth $3(2^n - 1) + 1$.
- `Papers.arxiv_2609_05572.exact_representation_all_dim`: dimension-unrestricted companion for
  all $n \in \mathbb{N}$ (maximal layer width at most $n + 1$ and depth $3(2^n - 1) + 1$).
- `Papers.arxiv_2609_05572.universal_approximation`: Sutskever–Hinton universal approximation
  theorem for $n \ge 1$ in total variation distance (`ProbabilityTheory.finTvDist`), with maximal
  layer width $n + 1$ and depth $3(2^n - 1) + 1$.
- `Papers.arxiv_2609_05572.universal_approximation_all_dim`: dimension-unrestricted universal
  approximation companion for all $n \in \mathbb{N}$ (maximal layer width at most $n + 1$ and depth
  $3(2^n - 1) + 1$).
- `Papers.arxiv_2609_05572.exact_representation_nonvacuous`: explicit non-uniform strictly
  positive witness at $n = 2$ satisfying `exact_representation`.

## Source correspondence

Source file: `main.tex` (`arXiv:2609.05572v1`):
- Section 1 (, lines 148–172, 181–183): `universal_approximation`,
  `universal_approximation_all_dim`, `exact_representation`, `exact_representation_all_dim`,
  `visibleDist_mem_openSimplex`.
- Section 2 (, lines 498–512): `universal_approximation`,
  `universal_approximation_all_dim`.
- Section 3 (, lines 552–611): `exact_representation`,
  `exact_representation_all_dim`.

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_05572

/-! ### Necessity of strict positivity -/

section Necessity

/-- Every finite-parameter sigmoid belief network represents a strictly positive probability
distribution on `Fin n → Bool`. -/
theorem visibleDist_mem_openSimplex {n : ℕ} (net : SigmoidBeliefNetwork n) :
    net.visibleDist.toProbDist ∈ Convexity.openSimplex (Fin n → Bool) := by
  refine Convexity.mem_openSimplex_iff.mpr ⟨fun x ↦ ?_, ?_⟩
  · rw [PMF.toProbDist_apply]
    exact ENNReal.toReal_pos (net.visibleDist_pos x).ne' (PMF.apply_ne_top net.visibleDist x)
  · simp_rw [PMF.toProbDist_apply]
    exact PMF.sum_toReal_eq_one net.visibleDist

end Necessity

/-! ### Brouwer fixed-point argument and Theorem 1 -/

section MainTheorem

private lemma exists_closedBall_subset_openCube {m : ℕ} {pStar : Fin m → ℝ}
    (hp : pStar ∈ openCube m) :
    ∃ δ > 0, Metric.closedBall pStar δ ⊆ openCube m := by
  rw [mem_openCube_iff] at hp
  cases m with
  | zero =>
    refine ⟨1, one_pos, fun p _ ↦ mem_openCube_iff.mpr fun i ↦ Fin.elim0 i⟩
  | succ k =>
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin (k + 1) ↦ min (pStar i) (1 - pStar i))
      ⟨0, Finset.mem_univ _⟩
    have hm_pos : 0 < min (pStar i₀) (1 - pStar i₀) :=
      lt_min (hp i₀).1 (sub_pos.mpr (hp i₀).2)
    refine ⟨min (pStar i₀) (1 - pStar i₀) / 2, half_pos hm_pos, fun p hp_ball ↦ ?_⟩
    rw [mem_openCube_iff]
    intro i
    have hcoord : |p i - pStar i| ≤ min (pStar i₀) (1 - pStar i₀) / 2 := by
      have hdist : dist (p i) (pStar i) ≤ min (pStar i₀) (1 - pStar i₀) / 2 :=
        (dist_le_pi_dist p pStar i).trans (by simpa [Metric.mem_closedBall] using hp_ball)
      simpa [Real.dist_eq] using hdist
    have hbounds := abs_sub_le_iff.mp hcoord
    have hi_le : min (pStar i₀) (1 - pStar i₀) ≤ min (pStar i) (1 - pStar i) :=
      hi₀ i (Finset.mem_univ i)
    have hmin_left : min (pStar i₀) (1 - pStar i₀) ≤ pStar i :=
      hi_le.trans (min_le_left _ _)
    have hmin_right : min (pStar i₀) (1 - pStar i₀) ≤ 1 - pStar i :=
      hi_le.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩

private lemma exists_pos_lower_bound_on_image (n : ℕ) {pStar : Fin (2 ^ n - 1) → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hsub : Metric.closedBall pStar δ ⊆ openCube (2 ^ n - 1)) :
    ∃ ε > 0, ∀ p ∈ Metric.closedBall pStar δ, ∀ x : Fin n → Bool,
      2 * ε ≤ iteratedSharing n p x := by
  let D : Set (Fin (2 ^ n - 1) → ℝ) := Metric.closedBall pStar δ
  have hD_comp : IsCompact D := isCompact_closedBall pStar δ
  have hK_comp : IsCompact (iteratedSharing n '' D) :=
    hD_comp.image (continuous_iteratedSharing n)
  have hK_ne : (iteratedSharing n '' D).Nonempty :=
    ⟨iteratedSharing n pStar, pStar, Metric.mem_closedBall_self hδ, rfl⟩
  have hmin_each : ∀ x : Fin n → Bool,
      ∃ c > 0, ∀ p ∈ D, c ≤ iteratedSharing n p x := by
    intro x
    obtain ⟨πx, hπx_mem, hπx_min⟩ :=
      hK_comp.exists_isMinOn hK_ne (continuous_apply x).continuousOn
    obtain ⟨qx, hqx_mem, rfl⟩ := hπx_mem
    have hpos : 0 < iteratedSharing n qx x :=
      (Convexity.mem_openSimplex_iff.mp (iteratedSharing_mem_openSimplex (hsub hqx_mem))).1 x
    refine ⟨iteratedSharing n qx x, hpos, fun p hp ↦ ?_⟩
    exact hπx_min ⟨p, hp, rfl⟩
  choose minVal hminVal_pos hminVal_le using hmin_each
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_min_image Finset.univ minVal
    ⟨xZero n, Finset.mem_univ _⟩
  refine ⟨minVal x₀ / 2, half_pos (hminVal_pos x₀), fun p hp x ↦ ?_⟩
  have h1 : 2 * (minVal x₀ / 2) = minVal x₀ := by ring
  rw [h1]
  exact (hx₀ x (Finset.mem_univ x)).trans (hminVal_le x p hp)

private lemma exists_composedNet_visibleDist_eq {n : ℕ} {π : (Fin n → Bool) → ℝ}
    (hπ : π ∈ Convexity.openSimplex (Fin n → Bool)) :
    ∃ (p : Fin (2 ^ n - 1) → ℝ) (w : ℝ),
      p ∈ openCube (2 ^ n - 1) ∧ 0 < w ∧ (composedNet n p w).visibleDist.toProbDist = π := by
  let M := 2 ^ n - 1
  let pStar : Fin M → ℝ := invSharing n π
  have hpStar : pStar ∈ openCube M := invSharing_mem_openCube hπ
  obtain ⟨δ, hδ_pos, hD_sub⟩ := exists_closedBall_subset_openCube hpStar
  let D : Set (Fin M → ℝ) := Metric.closedBall pStar δ
  obtain ⟨ε, hε_pos, hε_lb⟩ := exists_pos_lower_bound_on_image n hδ_pos.le hD_sub
  let S : Set ((Fin n → Bool) → ℝ) := Convexity.truncatedSimplex (Fin n → Bool) ε
  have hS_sub : S ⊆ Convexity.openSimplex (Fin n → Bool) :=
    Convexity.truncatedSimplex_subset_openSimplex (Fin n → Bool) ε
  have hS_comp : IsCompact S := Convexity.isCompact_truncatedSimplex hε_pos
  have hinv_ucont : UniformContinuousOn (invSharing n) S :=
    hS_comp.uniformContinuousOn_of_continuous ((continuousOn_invSharing n).mono hS_sub)
  obtain ⟨η, hη_pos, hη_bound⟩ := Metric.uniformContinuousOn_iff.mp hinv_ucont δ hδ_pos
  let C : ℝ := (n : ℝ) + (M : ℝ) * (3 * (n : ℝ) + 2) + 1
  have hC_pos : 0 < C := by positivity
  have hr_pos : 0 < min ε η / C := div_pos (lt_min hε_pos hη_pos) hC_pos
  let w : ℝ := max 0 (-Real.log (min ε η / C)) + 1
  have hw_pos : 0 < w := by
    have h0 : 0 ≤ max 0 (-Real.log (min ε η / C)) := le_max_left _ _
    linarith
  have hneg_w_lt : -w < Real.log (min ε η / C) := by
    have hlog_le : -Real.log (min ε η / C) ≤ max 0 (-Real.log (min ε η / C)) := le_max_right _ _
    linarith
  have hexp_lt : Real.exp (-w) < min ε η / C := by
    have hlt := Real.exp_lt_exp.mpr hneg_w_lt
    rwa [Real.exp_log hr_pos] at hlt
  let err : ℝ := ((n : ℝ) + (M : ℝ) * (3 * (n : ℝ) + 2)) * Real.exp (-w)
  have herr_nonneg : 0 ≤ err := by positivity
  have herr_lt_min : err < min ε η := by
    have hcoef_le : (n : ℝ) + (M : ℝ) * (3 * (n : ℝ) + 2) ≤ C := by dsimp [C]; linarith
    have herr_le : err ≤ C * Real.exp (-w) :=
      mul_le_mul_of_nonneg_right hcoef_le (Real.exp_nonneg (-w))
    have hC_mul : C * Real.exp (-w) < min ε η := by
      have hmul := mul_lt_mul_of_pos_left hexp_lt hC_pos
      rwa [mul_div_cancel₀ _ hC_pos.ne'] at hmul
    exact herr_le.trans_lt hC_mul
  have herr_lt_eps : err < ε := herr_lt_min.trans_le (min_le_left _ _)
  have herr_lt_eta : err < η := herr_lt_min.trans_le (min_le_right _ _)
  have hpt_bound : ∀ p ∈ D, ∀ x : Fin n → Bool,
      |(composedNet n p w).visibleDist.toProbDist x - iteratedSharing n p x| ≤ err := by
    intro p hp x
    rw [PMF.toProbDist_apply]
    exact composedNet_dist_diff_le n p (hD_sub hp) hw_pos.le x
  have hΦ_mem_S : ∀ p ∈ D, iteratedSharing n p ∈ S := by
    intro p hp
    refine Convexity.mem_truncatedSimplex_iff.mpr
      ⟨iteratedSharing_mem_openSimplex (hD_sub hp), fun x ↦ ?_⟩
    linarith [hε_lb p hp x, hε_pos]
  have hΦw_mem_S : ∀ p ∈ D, (composedNet n p w).visibleDist.toProbDist ∈ S := by
    intro p hp
    have hle : ∀ x : Fin n → Bool, ε ≤ (composedNet n p w).visibleDist.toProbDist x := by
      intro x
      have habs := abs_sub_le_iff.mp (hpt_bound p hp x)
      linarith [hε_lb p hp x, herr_lt_eps]
    refine Convexity.mem_truncatedSimplex_iff.mpr
      ⟨Convexity.mem_openSimplex_iff.mpr ⟨fun x ↦ hε_pos.trans_le (hle x), ?_⟩, hle⟩
    simp_rw [PMF.toProbDist_apply]
    exact PMF.sum_toReal_eq_one (composedNet n p w).visibleDist
  have hinv_close : ∀ p ∈ D,
      dist (invSharing n (composedNet n p w).visibleDist.toProbDist) p < δ := by
    intro p hp
    have hdist_le :
        dist (composedNet n p w).visibleDist.toProbDist (iteratedSharing n p) ≤ err := by
      rw [dist_pi_le_iff herr_nonneg]
      intro x
      exact hpt_bound p hp x
    have hdist_lt : dist (composedNet n p w).visibleDist.toProbDist (iteratedSharing n p) < η :=
      hdist_le.trans_lt herr_lt_eta
    have hclose := hη_bound _ (hΦw_mem_S p hp) _ (hΦ_mem_S p hp) hdist_lt
    rwa [invSharing_iteratedSharing (hD_sub hp)] at hclose
  let T : (Fin M → ℝ) → (Fin M → ℝ) :=
    fun p ↦ pStar + p - invSharing n (composedNet n p w).visibleDist.toProbDist
  have hT_maps : Set.MapsTo T D D := by
    intro p hp
    change dist (T p) pStar ≤ δ
    have hdiff : T p - pStar = p - invSharing n (composedNet n p w).visibleDist.toProbDist := by
      dsimp [T]
      abel
    rw [dist_eq_norm, hdiff, ← dist_eq_norm, dist_comm]
    exact (hinv_close p hp).le
  have hT_cont : ContinuousOn T D := by
    have hΦw_cont :
        ContinuousOn (fun p : Fin M → ℝ ↦ (composedNet n p w).visibleDist.toProbDist) D :=
      (continuousOn_composedNet_visibleDist n w).mono hD_sub
    have hinv_comp :
        ContinuousOn (fun p ↦ invSharing n (composedNet n p w).visibleDist.toProbDist) D :=
      (continuousOn_invSharing n).comp hΦw_cont (fun p hp ↦ hS_sub (hΦw_mem_S p hp))
    exact (continuousOn_const.add continuousOn_id).sub hinv_comp
  obtain ⟨p, hpD, hpFix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex_continuousOn
      (isCompact_closedBall pStar δ) (convex_closedBall pStar δ)
      (Metric.nonempty_closedBall.2 hδ_pos.le) hT_cont hT_maps
  have hinv_eq : invSharing n (composedNet n p w).visibleDist.toProbDist = invSharing n π := by
    have hfix : pStar + p - invSharing n (composedNet n p w).visibleDist.toProbDist = p := hpFix
    have hsub_eq : invSharing n (composedNet n p w).visibleDist.toProbDist = pStar := by
      ext i
      have hi := congrFun hfix i
      dsimp at hi
      linarith
    exact hsub_eq
  have hnet_mem :
      (composedNet n p w).visibleDist.toProbDist ∈ Convexity.openSimplex (Fin n → Bool) :=
    hS_sub (hΦw_mem_S p hpD)
  have hdist_eq : (composedNet n p w).visibleDist.toProbDist = π := by
    calc (composedNet n p w).visibleDist.toProbDist
        = iteratedSharing n (invSharing n (composedNet n p w).visibleDist.toProbDist) :=
          (iteratedSharing_invSharing hnet_mem).symm
      _ = iteratedSharing n (invSharing n π) := congrArg (iteratedSharing n) hinv_eq
      _ = π := iteratedSharing_invSharing hπ
  exact ⟨p, w, hD_sub hpD, hw_pos, hdist_eq⟩

/-- **Theorem 1**: for every `n ≥ 1`, every strictly positive probability
distribution `π ∈ Convexity.openSimplex (Fin n → Bool)` on `{-1, 1}^n` is exactly representable
by a finite-parameter sigmoid belief network of maximal layer width `n + 1` and depth
`3 * (2 ^ n - 1) + 1`. -/
theorem exact_representation {n : ℕ} (hn : 1 ≤ n) {π : (Fin n → Bool) → ℝ}
    (hπ : π ∈ Convexity.openSimplex (Fin n → Bool)) :
    ∃ net : SigmoidBeliefNetwork n,
      net.visibleDist.toProbDist = π ∧
      net.maxWidth = n + 1 ∧
      net.depth = 3 * (2 ^ n - 1) + 1 := by
  obtain ⟨p, w, _, _, hdist⟩ := exists_composedNet_visibleDist_eq hπ
  exact ⟨composedNet n p w, hdist, composedNet_maxWidth_eq hn p w, composedNet_depth n p w⟩

/-- Dimension-unrestricted variant of Theorem 1 valid for all `n : ℕ` (maximal layer width at
most `n + 1` and depth `3 * (2 ^ n - 1) + 1`; at `n = 0`, the unique 1-layer network has width
`0 ≤ 1`). -/
theorem exact_representation_all_dim (n : ℕ) {π : (Fin n → Bool) → ℝ}
    (hπ : π ∈ Convexity.openSimplex (Fin n → Bool)) :
    ∃ net : SigmoidBeliefNetwork n,
      net.visibleDist.toProbDist = π ∧
      net.maxWidth ≤ n + 1 ∧
      net.depth = 3 * (2 ^ n - 1) + 1 := by
  obtain ⟨p, w, _, _, hdist⟩ := exists_composedNet_visibleDist_eq hπ
  exact ⟨composedNet n p w, hdist, composedNet_maxWidth_le n p w, composedNet_depth n p w⟩

end MainTheorem

/-! ### Sutskever–Hinton universal approximation -/

section UniversalApproximation

private lemma exists_composedNet_finTvDist_lt {n : ℕ} {π : (Fin n → Bool) → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : Fin (2 ^ n - 1) → ℝ) (w : ℝ),
      p ∈ openCube (2 ^ n - 1) ∧ 0 < w ∧
      ProbabilityTheory.finTvDist (composedNet n p w).visibleDist.toProbDist π < ε := by
  let u : (Fin n → Bool) → ℝ := fun _ ↦ (Fintype.card (Fin n → Bool) : ℝ)⁻¹
  have hu : u ∈ Convexity.openSimplex (Fin n → Bool) := Convexity.uniform_mem_openSimplex
  have hu_pos : ∀ x, 0 < u x := (Convexity.mem_openSimplex_iff.mp hu).1
  have hu_sum : ∑ x, u x = 1 := (Convexity.mem_openSimplex_iff.mp hu).2
  let t : ℝ := min (1 / 2 : ℝ) (ε / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
  have h1mt_pos : 0 < 1 - t := by linarith [min_le_left (1 / 2 : ℝ) (ε / 4)]
  let π' : (Fin n → Bool) → ℝ := (1 - t) • π + t • u
  have hπ'_mem : π' ∈ Convexity.openSimplex (Fin n → Bool) := by
    refine Convexity.mem_openSimplex_iff.mpr ⟨fun x ↦ ?_, ?_⟩
    · simp only [π', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1mt_pos.le (hπ.nonneg x))
        (mul_pos ht_pos (hu_pos x))
    · simp only [π', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hπ.sum_eq_one, hu_sum]
      ring
  have htv_pert : ProbabilityTheory.finTvDist π' π < ε / 2 := by
    have hpt : ∀ x : Fin n → Bool, |π' x - π x| ≤ t * (u x + π x) := by
      intro x
      have hdiff : π' x - π x = t * (u x - π x) := by
        simp only [π', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdiff, abs_mul, abs_of_pos ht_pos]
      have habs_le : |u x - π x| ≤ u x + π x :=
        (abs_sub (u x) (π x)).trans_eq
          (by rw [abs_of_pos (hu_pos x), abs_of_nonneg (hπ.nonneg x)])
      exact mul_le_mul_of_nonneg_left habs_le ht_pos.le
    have hle_t : ProbabilityTheory.finTvDist π' π ≤ t := by
      rw [ProbabilityTheory.finTvDist_apply]
      calc (1 / 2 : ℝ) * ∑ x, |π' x - π x|
          ≤ (1 / 2 : ℝ) * ∑ x, t * (u x + π x) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hpt x) (by norm_num)
        _ = (1 / 2 : ℝ) * (t * (∑ x, u x + ∑ x, π x)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = t := by
            rw [hu_sum, hπ.sum_eq_one]
            ring
    linarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
  let p : Fin (2 ^ n - 1) → ℝ := invSharing n π'
  have hp : p ∈ openCube (2 ^ n - 1) := invSharing_mem_openCube hπ'_mem
  let C : ℝ := (n : ℝ) + ((2 ^ n - 1 : ℕ) : ℝ) * (3 * (n : ℝ) + 2) + 1
  have hC_pos : 0 < C := by positivity
  have hr_pos : 0 < (ε / 2) / C := div_pos (half_pos hε) hC_pos
  let w : ℝ := max 0 (-Real.log ((ε / 2) / C)) + 1
  have hw_pos : 0 < w := by
    have h0 : 0 ≤ max 0 (-Real.log ((ε / 2) / C)) := le_max_left _ _
    linarith
  have hneg_w_lt : -w < Real.log ((ε / 2) / C) := by
    have hlog_le : -Real.log ((ε / 2) / C) ≤ max 0 (-Real.log ((ε / 2) / C)) := le_max_right _ _
    linarith
  have hexp_lt : Real.exp (-w) < (ε / 2) / C := by
    have hlt := Real.exp_lt_exp.mpr hneg_w_lt
    rwa [Real.exp_log hr_pos] at hlt
  have htv_net :
      ProbabilityTheory.finTvDist (composedNet n p w).visibleDist.toProbDist π' < ε / 2 := by
    have hbd := composedNet_tvDist_le n p hp hw_pos.le
    have hid : iteratedSharing n p = π' := iteratedSharing_invSharing hπ'_mem
    rw [hid] at hbd
    have hcoef_le : (n : ℝ) + ((2 ^ n - 1 : ℕ) : ℝ) * (3 * (n : ℝ) + 2) ≤ C := by
      dsimp [C]
      linarith
    have hmul_le :
        ((n : ℝ) + ((2 ^ n - 1 : ℕ) : ℝ) * (3 * (n : ℝ) + 2)) * Real.exp (-w) ≤
          C * Real.exp (-w) :=
      mul_le_mul_of_nonneg_right hcoef_le (Real.exp_nonneg (-w))
    have hC_mul : C * Real.exp (-w) < ε / 2 := by
      have hmul := mul_lt_mul_of_pos_left hexp_lt hC_pos
      rwa [mul_div_cancel₀ _ hC_pos.ne'] at hmul
    exact hbd.trans_lt (hmul_le.trans_lt hC_mul)
  refine ⟨p, w, hp, hw_pos, ?_⟩
  calc ProbabilityTheory.finTvDist (composedNet n p w).visibleDist.toProbDist π
      ≤ ProbabilityTheory.finTvDist (composedNet n p w).visibleDist.toProbDist π' +
          ProbabilityTheory.finTvDist π' π :=
        ProbabilityTheory.finTvDist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add htv_net htv_pert
    _ = ε := add_halves ε

/-- Sutskever–Hinton universal approximation theorem: for every `n ≥ 1`, every probability
distribution `π` on `{-1, 1}^n` (`ProbabilityTheory.IsProbDist π`) can be approximated
arbitrarily well in normalized total variation distance (`ProbabilityTheory.finTvDist`) by a
finite-parameter sigmoid belief network of maximal layer width `n + 1` and depth
`3 * (2 ^ n - 1) + 1`. -/
theorem universal_approximation {n : ℕ} (hn : 1 ≤ n) {π : (Fin n → Bool) → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : SigmoidBeliefNetwork n,
      ProbabilityTheory.finTvDist net.visibleDist.toProbDist π < ε ∧
      net.maxWidth = n + 1 ∧
      net.depth = 3 * (2 ^ n - 1) + 1 := by
  obtain ⟨p, w, _, _, htv⟩ := exists_composedNet_finTvDist_lt hπ hε
  exact ⟨composedNet n p w, htv, composedNet_maxWidth_eq hn p w, composedNet_depth n p w⟩

/-- Dimension-unrestricted Sutskever–Hinton universal approximation theorem valid for all `n : ℕ`
(maximal layer width at most `n + 1` and depth `3 * (2 ^ n - 1) + 1`). -/
theorem universal_approximation_all_dim (n : ℕ) {π : (Fin n → Bool) → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : SigmoidBeliefNetwork n,
      ProbabilityTheory.finTvDist net.visibleDist.toProbDist π < ε ∧
      net.maxWidth ≤ n + 1 ∧
      net.depth = 3 * (2 ^ n - 1) + 1 := by
  obtain ⟨p, w, _, _, htv⟩ := exists_composedNet_finTvDist_lt hπ hε
  exact ⟨composedNet n p w, htv, composedNet_maxWidth_le n p w, composedNet_depth n p w⟩

end UniversalApproximation

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Explicit non-uniform strictly positive witness on `Fin 2 → Bool` showing exact
representation by a finite-parameter sigmoid belief network of maximal layer width `3` and depth
`10`. -/
theorem exact_representation_nonvacuous :
    ∃ (π : (Fin 2 → Bool) → ℝ) (net : SigmoidBeliefNetwork 2),
      π ∈ Convexity.openSimplex (Fin 2 → Bool) ∧
      (∃ x y : Fin 2 → Bool, π x ≠ π y) ∧
      net.visibleDist.toProbDist = π ∧
      net.maxWidth = 2 + 1 ∧
      net.depth = 3 * (2 ^ 2 - 1) + 1 := by
  let π : (Fin 2 → Bool) → ℝ :=
    fun x ↦ if x 0 then (if x 1 then 1 / 8 else 1 / 4) else (if x 1 then 1 / 8 else 1 / 2)
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ by
        ext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl }
  have hπ_pos : ∀ x : Fin 2 → Bool, 0 < π x := by
    intro x
    dsimp only [π]
    split_ifs <;> norm_num
  have hπ_sum : ∑ x : Fin 2 → Bool, π x = 1 := by
    rw [← Equiv.sum_comp e π, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    dsimp only [e, π]
    norm_num
  have hπ : π ∈ Convexity.openSimplex (Fin 2 → Bool) :=
    Convexity.mem_openSimplex_iff.mpr ⟨hπ_pos, hπ_sum⟩
  obtain ⟨net, hdist, hwidth, hdepth⟩ := exact_representation (by decide : 1 ≤ 2) hπ
  refine ⟨π, net, hπ, ⟨fun _ ↦ false, fun _ ↦ true, ?_⟩, hdist, hwidth, hdepth⟩
  dsimp only [π]
  norm_num

end NonVacuity

end Papers.arxiv_2609_05572
