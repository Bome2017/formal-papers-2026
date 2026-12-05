module

/- Source paper attribution (adapted work):
   Adapted from: Chathranee Jayathilaka and Mark B. Flegg,
   "Mathematical modeling of biochemical signal propagation in many-stage enzymatic pathways",
   arXiv:2604.15716 (v1), https://arxiv.org/abs/2604.15716v1.
   Copyright (c) 2026 Chathranee Jayathilaka, Mark B. Flegg; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import TauCeti.Probability.Distributions.LogNormal.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.LogNormal.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Signal Propagation Speed and Spatial Rescaling in Heterogeneous Biochemical Pathways

This module formalizes the spatial interpolation, reciprocal-velocity coordinate rescaling,
instantaneous wave-velocity tracking objectives, global shape residuals, lognormal stochastic
parameter ensembles, temporal integral-square-error (ISE) fluctuation metrics, and bottleneck
fragmentation bounds for discrete feed-forward biochemical pathways (`arXiv:2604.15716v1`,
Section 2.4 and Section 3).

Given an $N$-stage pathway with boundary stimulus $x_0$ and downstream states
$x = (x_1, \dots, x_N)$, clamped piecewise-linear interpolation `gridProfileInterp` reconstructs a
continuous profile along any strictly increasing node grid $s_0 < s_1 < \dots < s_N$. When edge $k$
has positive local intrinsic wave speed $c_k > 0$, the reciprocal-velocity rescaling assigns
normalized speed $\bar{c} = (\sum_k c_k^{-1})^{-1}$, step lengths $\Delta s_k = \bar{c} / c_k$, and
cumulative node coordinates $s_j = \sum_{k < j} \Delta s_k \in [0, 1]$, mapping cumulative local
transit times $\tau_j = \sum_{k < j} c_k^{-1}$ linearly onto $s_j = \bar{c} \, \tau_j$ while
remaining invariant under global timescale multiplication.

## Main declarations

- `pathwayFullProfile`, `gridProfileInterp`, `uniformGrid`, `uniformProfileInterp`:
  clamped piecewise-linear spatial interpolation on general strictly increasing grids and on the
  uniform integer grid $\{0, 1, \dots, N\}$, with node-evaluation, clamping, cell-linearity,
  negation, and orientation-preserving affine-invariance laws.
- `meanNormalizedSpeed`, `rescaledStep`, `rescaledCoord`, `arrivalTime`:
  reciprocal-velocity spatial rescaling onto $[0, 1]$, strict monotonicity, unit-interval
  normalization, uniform-pathway reduction, uniform timescale invariance, and exact constant
  normalized speed `rescaledCoord_eq_meanNormalizedSpeed_mul_arrivalTime`.
- `velocityObjective`, `rescaledVelocityObjective`, `rescaledVelocityObjective_uniform`:
  least-squares instantaneous wave-speed objectives in original and rescaled coordinates, together
  with the $v / N$ velocity scaling equivalence on uniform pathways.
- `globalShapeResidual`, `rescaledShapeResidual`, `exists_eq_globalShapeResidual`,
  `exists_eq_rescaledShapeResidual`, `globalShapeResidual_eq_zero_iff`,
  `rescaledShapeResidual_eq_zero_iff`, `rescaledShapeResidual_uniform`:
  global shape residuals relative to a reference wavefront profile, global-minimizer attainment on
  $\mathbb{R}$, exact zero-residual traveling-wave characterizations, and uniform-grid equivalence.
- `shape_residual_self_time_typo_trivial`:
  demonstrates that evaluating the second profile at the current time $t_j$ makes the shape residual
  identically zero, whereas comparing against a genuinely distinct reference wavefront yields a
  strictly positive residual.
- `pathwayAlphaLaw`, `pathwayBetaLaw`, `quantile_pathwayAlphaLaw_half`,
  `quantile_pathwayBetaLaw_half`:
  lognormal and shifted-lognormal edge-parameter laws with exact medians $\alpha_0$ and $\beta_0$.
- `pathwayTimeAverage`, `velocityISE`, `residualISE`, `velocityISE_eq_sub`,
  `velocityISE_eq_zero_iff_of_continuousOn`, `residualISE_eq_zero_iff_of_continuousOn`:
  post-transient Velocity ISE and Residual ISE functionals, variance decomposition, and exact
  vanishing criteria for continuous trajectories.
- `rescaledStep_sum_fast_le`, `rescaledStep_sum_slow_ge`,
  `tendsto_rescaledStep_sum_fast_zero`, `tendsto_rescaledStep_sum_slow_one`:
  quantitative concentration of rescaled coordinate mass onto slow kinetic bottlenecks and
  collapse of fast edge clusters as the bottleneck-to-fast speed ratio $\varepsilon / M \to 0$.

## Source correspondence

- `arXiv:2604.15716v1`, Section 2.4, Eq. `\label{eq:cj}` (lines 314–321):
  `pathwayFullProfile`, `uniformGrid`, `uniformProfileInterp`,
  `velocityObjective`.
- `arXiv:2604.15716v1`, Section 3, Eq. `\label{eq:rescaling}` (lines 357–370):
  `meanNormalizedSpeed`, `rescaledStep`, `rescaledCoord`, `arrivalTime`,
  `rescaledCoord_succ`, `rescaledCoord_last`,
  `rescaledCoord_eq_meanNormalizedSpeed_mul_arrivalTime`.
- `arXiv:2604.15716v1`, Section 3, Eq. `\label{eq:cjtilde}` (lines 376–384):
  `gridProfileInterp`, `rescaledVelocityObjective`,
  `rescaledVelocityObjective_uniform`.
- `arXiv:2604.15716v1`, Section 3, Eq. `\label{eq:shape_res}` (lines 393–399):
  `globalShapeResidual`, `rescaledShapeResidual`, `exists_eq_globalShapeResidual`,
  `exists_eq_rescaledShapeResidual`, `globalShapeResidual_eq_zero_iff`,
  `rescaledShapeResidual_eq_zero_iff`, `rescaledShapeResidual_uniform`,
  `shape_residual_self_time_typo_trivial`.
- `arXiv:2604.15716v1`, Section 3.1 (lines 403–415):
  `meanNormalizedSpeed_const_mul`, `rescaledStep_const_mul`,
  `rescaledCoord_const_mul`.
- `arXiv:2604.15716v1`, Section 3.2 (lines 459–486):
  `pathwayAlphaLaw`, `pathwayBetaLaw`, `quantile_pathwayAlphaLaw_half`,
  `quantile_pathwayBetaLaw_half`, `pathwayTimeAverage`, `velocityISE`,
  `residualISE`, `rescaledStep_sum_fast_le`, `rescaledStep_sum_slow_ge`,
  `tendsto_rescaledStep_sum_fast_zero`, `tendsto_rescaledStep_sum_slow_one`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2604_15716

/-! ### 1. Piecewise-linear clamped spatial interpolation -/

/-- Full $(N + 1)$-node spatial profile $(x_0, x_1, \dots, x_N)$ combining the boundary input
$x_0$ at index $0$ with the $N$ downstream node states $x : \mathrm{Fin}\,N \to \mathbb{R}$. -/
def pathwayFullProfile {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cons x₀ x

/-- Definitional unfolding of `pathwayFullProfile` as `Fin.cons x₀ x`. -/
theorem pathwayFullProfile_def {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) :
    pathwayFullProfile x₀ x = Fin.cons x₀ x := by
  rfl

@[simp, grind =]
theorem pathwayFullProfile_zero {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) :
    pathwayFullProfile x₀ x 0 = x₀ := by
  simp [pathwayFullProfile]

@[simp, grind =]
theorem pathwayFullProfile_succ {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    pathwayFullProfile x₀ x i.succ = x i := by
  simp [pathwayFullProfile]

@[simp]
theorem pathwayFullProfile_neg {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) :
    pathwayFullProfile (-x₀) (-x) = -pathwayFullProfile x₀ x := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp
  · intro i
    simp

/-- Clamped piecewise-linear spatial interpolation of node values $y : \mathrm{Fin}\,(N + 1) \to
\mathbb{R}$ over node coordinates $s : \mathrm{Fin}\,(N + 1) \to \mathbb{R}$, constant outside
$[s_0, s_N]$ and affine on each cell $[s_k, s_{k+1}]$. -/
def gridProfileInterp {N : ℕ} (s y : Fin (N + 1) → ℝ) (z : ℝ) : ℝ :=
  y 0 + ∑ k : Fin N,
    max 0 (min 1 ((z - s k.castSucc) / (s k.succ - s k.castSucc))) * (y k.succ - y k.castSucc)

/-- Definitional expansion of `gridProfileInterp` as a sum of clamped cell increments. -/
theorem gridProfileInterp_def {N : ℕ} (s y : Fin (N + 1) → ℝ) (z : ℝ) :
    gridProfileInterp s y z = y 0 + ∑ k : Fin N,
      max 0 (min 1 ((z - s k.castSucc) / (s k.succ - s k.castSucc))) *
        (y k.succ - y k.castSucc) := by
  rfl

private def cellWeight {N : ℕ} (s : Fin (N + 1) → ℝ) (k : Fin N) (z : ℝ) : ℝ :=
  max 0 (min 1 ((z - s k.castSucc) / (s k.succ - s k.castSucc)))

private lemma cellWeight_of_le {N : ℕ} {s : Fin (N + 1) → ℝ} (hs : StrictMono s)
    {k : Fin N} {z : ℝ} (hz : z ≤ s k.castSucc) :
    cellWeight s k z = 0 := by
  have hstep : 0 < s k.succ - s k.castSucc := sub_pos.mpr (hs k.castSucc_lt_succ)
  have hdiv : (z - s k.castSucc) / (s k.succ - s k.castSucc) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hstep.le
  rw [cellWeight, min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]

private lemma cellWeight_of_ge {N : ℕ} {s : Fin (N + 1) → ℝ} (hs : StrictMono s)
    {k : Fin N} {z : ℝ} (hz : s k.succ ≤ z) :
    cellWeight s k z = 1 := by
  have hstep : 0 < s k.succ - s k.castSucc := sub_pos.mpr (hs k.castSucc_lt_succ)
  have hdiv : 1 ≤ (z - s k.castSucc) / (s k.succ - s k.castSucc) :=
    (one_le_div hstep).mpr (sub_le_sub_right hz _)
  rw [cellWeight, min_eq_left hdiv, max_eq_right zero_le_one]

private lemma cellWeight_of_mem_Icc {N : ℕ} {s : Fin (N + 1) → ℝ} (hs : StrictMono s)
    {k : Fin N} {z : ℝ} (hz : z ∈ Icc (s k.castSucc) (s k.succ)) :
    cellWeight s k z = (z - s k.castSucc) / (s k.succ - s k.castSucc) := by
  have hstep : 0 < s k.succ - s k.castSucc := sub_pos.mpr (hs k.castSucc_lt_succ)
  have h0 : 0 ≤ (z - s k.castSucc) / (s k.succ - s k.castSucc) :=
    div_nonneg (sub_nonneg.mpr hz.1) hstep.le
  have h1 : (z - s k.castSucc) / (s k.succ - s k.castSucc) ≤ 1 :=
    (div_le_one hstep).mpr (sub_le_sub_right hz.2 _)
  rw [cellWeight, min_eq_right h1, max_eq_right h0]

private lemma filter_lt_succ_eq_insert {N : ℕ} (m : Fin N) :
    Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (m.succ : ℕ)) =
      insert m (Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (m : ℕ))) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
    Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff, or_comm]

private lemma filter_lt_last_eq_univ (N : ℕ) :
    Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (Fin.last N : ℕ)) = Finset.univ := by
  ext k
  simp [Fin.is_lt]

private lemma prefix_sum_sub_eq {N : ℕ} (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    y 0 + (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)),
      (y k.succ - y k.castSucc)) = y j := by
  refine Fin.induction ?_ ?_ j
  · simp
  · intro m ih
    have hm : m ∉ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (m : ℕ)) := by simp
    rw [filter_lt_succ_eq_insert, Finset.sum_insert hm]
    have ih' : y 0 + (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (m : ℕ)),
        (y k.succ - y k.castSucc)) = y m.castSucc := by
      simpa only [Fin.val_castSucc] using ih
    linarith

/-- Clamped piecewise-linear interpolation is continuous on all of $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_gridProfileInterp {N : ℕ} (s y : Fin (N + 1) → ℝ) :
    Continuous (gridProfileInterp s y) := by
  unfold gridProfileInterp
  fun_prop

/-- At every node $s_j$ of a strictly increasing grid, `gridProfileInterp s y` evaluates to
$y_j$. -/
@[simp]
theorem gridProfileInterp_apply_node {N : ℕ} {s : Fin (N + 1) → ℝ} (hs : StrictMono s)
    (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    gridProfileInterp s y (s j) = y j := by
  change y 0 + ∑ k : Fin N, cellWeight s k (s j) * (y k.succ - y k.castSucc) = y j
  have hsum : (∑ k : Fin N, cellWeight s k (s j) * (y k.succ - y k.castSucc)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)),
        (y k.succ - y k.castSucc) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hkj
    · have hle : k.succ ≤ j := by
        rw [Fin.le_def, Fin.val_succ]
        exact Nat.succ_le_of_lt hkj
      rw [cellWeight_of_ge hs (hs.monotone hle), one_mul]
    · have hle : j ≤ k.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc]
        exact Nat.le_of_not_lt hkj
      rw [cellWeight_of_le hs (hs.monotone hle), zero_mul]
  rw [hsum]
  exact prefix_sum_sub_eq y j

/-- Left clamping: for $z \le s_0$ on a strictly increasing grid, `gridProfileInterp` equals
$y_0$. -/
theorem gridProfileInterp_of_le_first {N : ℕ} {s : Fin (N + 1) → ℝ} (hs : StrictMono s)
    (y : Fin (N + 1) → ℝ) {z : ℝ} (hz : z ≤ s 0) :
    gridProfileInterp s y z = y 0 := by
  change y 0 + ∑ k : Fin N, cellWeight s k z * (y k.succ - y k.castSucc) = y 0
  have hzero : ∀ k : Fin N, cellWeight s k z * (y k.succ - y k.castSucc) = 0 := fun k ↦ by
    have hk : z ≤ s k.castSucc := hz.trans (hs.monotone (Fin.zero_le k.castSucc))
    rw [cellWeight_of_le hs hk, zero_mul]
  simp [hzero]

/-- Right clamping: for $s_N \le z$ on a strictly increasing grid, `gridProfileInterp` equals
$y_N$. -/
theorem gridProfileInterp_of_last_le {N : ℕ} {s : Fin (N + 1) → ℝ} (hs : StrictMono s)
    (y : Fin (N + 1) → ℝ) {z : ℝ} (hz : s (Fin.last N) ≤ z) :
    gridProfileInterp s y z = y (Fin.last N) := by
  change y 0 + ∑ k : Fin N, cellWeight s k z * (y k.succ - y k.castSucc) = y (Fin.last N)
  have hone : (∑ k : Fin N, cellWeight s k z * (y k.succ - y k.castSucc)) =
      ∑ k : Fin N, (y k.succ - y k.castSucc) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : s k.succ ≤ z := (hs.monotone (Fin.le_last k.succ)).trans hz
    rw [cellWeight_of_ge hs hk, one_mul]
  rw [hone, ← filter_lt_last_eq_univ N]
  exact prefix_sum_sub_eq y (Fin.last N)

/-- Cell linearity: on each grid interval $[s_k, s_{k+1}]$ of a strictly increasing grid,
`gridProfileInterp` coincides with the affine interpolant between $(s_k, y_k)$ and
$(s_{k+1}, y_{k+1})$. -/
theorem gridProfileInterp_on_cell {N : ℕ} {s : Fin (N + 1) → ℝ} (hs : StrictMono s)
    (y : Fin (N + 1) → ℝ) (k : Fin N) {z : ℝ} (hz : z ∈ Icc (s k.castSucc) (s k.succ)) :
    gridProfileInterp s y z =
      y k.castSucc + ((z - s k.castSucc) / (s k.succ - s k.castSucc)) *
        (y k.succ - y k.castSucc) := by
  change y 0 + ∑ m : Fin N, cellWeight s m z * (y m.succ - y m.castSucc) = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), cellWeight_of_mem_Icc hs hz]
  have herase : (∑ m ∈ Finset.univ.erase k, cellWeight s m z * (y m.succ - y m.castSucc)) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (k.castSucc : ℕ)),
        (y m.succ - y m.castSucc) := by
    rw [Finset.sum_filter]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun m : Fin N ↦ if (m : ℕ) < (k.castSucc : ℕ) then y m.succ - y m.castSucc else 0)
      (Finset.mem_univ k)
    have hk0 : (if (k : ℕ) < (k.castSucc : ℕ) then y k.succ - y k.castSucc else 0) = 0 := by
      simp [Fin.val_castSucc]
    rw [hk0, zero_add] at hsplit
    rw [← hsplit]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≠ k := Finset.ne_of_mem_erase hm
    split_ifs with hlt
    · have hle : m.succ ≤ k.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        exact Nat.succ_le_of_lt (by simpa [Fin.val_castSucc] using hlt)
      rw [cellWeight_of_ge hs ((hs.monotone hle).trans hz.1), one_mul]
    · have hgt : (k : ℕ) < (m : ℕ) := by
        have hle : (k : ℕ) ≤ (m : ℕ) := Nat.le_of_not_lt (by simpa [Fin.val_castSucc] using hlt)
        exact lt_of_le_of_ne hle (fun hval ↦ hmk (Fin.ext hval.symm))
      have hle : k.succ ≤ m.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        exact Nat.succ_le_of_lt hgt
      rw [cellWeight_of_le hs (hz.2.trans (hs.monotone hle)), zero_mul]
  rw [herase]
  linarith [prefix_sum_sub_eq y k.castSucc]

/-- Negating the node profile negates `gridProfileInterp` pointwise. -/
@[simp]
theorem gridProfileInterp_neg {N : ℕ} (s y : Fin (N + 1) → ℝ) (z : ℝ) :
    gridProfileInterp s (-y) z = -gridProfileInterp s y z := by
  simp only [gridProfileInterp_def, Pi.neg_apply]
  have hterm : ∀ k : Fin N,
      max 0 (min 1 ((z - s k.castSucc) / (s k.succ - s k.castSucc))) *
        (-y k.succ - -y k.castSucc) =
      -(max 0 (min 1 ((z - s k.castSucc) / (s k.succ - s k.castSucc))) *
        (y k.succ - y k.castSucc)) := fun k ↦ by ring
  simp only [hterm, Finset.sum_neg_distrib]
  ring

/-- Orientation-preserving affine rescaling $x \mapsto a x + b$ ($a > 0$) of both the grid and the
evaluation coordinate leaves `gridProfileInterp` unchanged. -/
theorem gridProfileInterp_affine {N : ℕ} (s y : Fin (N + 1) → ℝ) {a : ℝ} (ha : 0 < a)
    (b z : ℝ) :
    gridProfileInterp (fun j ↦ a * s j + b) y (a * z + b) = gridProfileInterp s y z := by
  simp only [gridProfileInterp_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub1 : a * z + b - (a * s k.castSucc + b) = a * (z - s k.castSucc) := by ring
  have hsub2 : a * s k.succ + b - (a * s k.castSucc + b) = a * (s k.succ - s k.castSucc) := by
    ring
  rw [hsub1, hsub2, mul_div_mul_left _ _ ha.ne']

/-- Uniform integer spatial grid $j \mapsto (j : \mathbb{R})$ on $\{0, 1, \dots, N\}$. -/
def uniformGrid (N : ℕ) : Fin (N + 1) → ℝ :=
  fun j ↦ (j : ℝ)

/-- Definitional expansion of `uniformGrid`. -/
theorem uniformGrid_def (N : ℕ) : uniformGrid N = fun j : Fin (N + 1) ↦ (j : ℝ) := by
  rfl

@[simp, grind =]
theorem uniformGrid_apply (N : ℕ) (j : Fin (N + 1)) : uniformGrid N j = (j : ℝ) := by
  rfl

/-- The uniform integer spatial grid is strictly increasing. -/
theorem strictMono_uniformGrid (N : ℕ) : StrictMono (uniformGrid N) :=
  fun _ _ hij ↦ Nat.cast_lt.mpr hij

/-- Clamped piecewise-linear interpolation $\tilde{x}(z)$ of a pathway profile $(x_0, x)$ on the
uniform integer grid $\{0, 1, \dots, N\}$. -/
def uniformProfileInterp {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) (z : ℝ) : ℝ :=
  gridProfileInterp (uniformGrid N) (pathwayFullProfile x₀ x) z

/-- Definitional unfolding of `uniformProfileInterp` via `gridProfileInterp` on `uniformGrid N`. -/
theorem uniformProfileInterp_def {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) (z : ℝ) :
    uniformProfileInterp x₀ x z =
      gridProfileInterp (uniformGrid N) (pathwayFullProfile x₀ x) z := by
  rfl

/-- Continuity of the uniform-grid pathway interpolant $\tilde{x}$. -/
@[fun_prop]
theorem continuous_uniformProfileInterp {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) :
    Continuous (uniformProfileInterp x₀ x) :=
  continuous_gridProfileInterp (uniformGrid N) (pathwayFullProfile x₀ x)

@[simp, grind =]
theorem uniformProfileInterp_zero {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) :
    uniformProfileInterp x₀ x 0 = x₀ := by
  simpa [uniformProfileInterp_def] using
    gridProfileInterp_apply_node (strictMono_uniformGrid N) (pathwayFullProfile x₀ x) 0

/-- At integer node position $i + 1$, `uniformProfileInterp` evaluates to $x_i$. -/
theorem uniformProfileInterp_succ {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    uniformProfileInterp x₀ x (i.succ : ℝ) = x i := by
  simpa [uniformProfileInterp_def] using
    gridProfileInterp_apply_node (strictMono_uniformGrid N) (pathwayFullProfile x₀ x) i.succ

@[simp, grind =]
theorem uniformProfileInterp_add_one {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    uniformProfileInterp x₀ x ((i : ℝ) + 1) = x i := by
  simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using uniformProfileInterp_succ x₀ x i

/-- Left clamping of `uniformProfileInterp`: for $z \le 0$, $\tilde{x}(z) = x_0$. -/
theorem uniformProfileInterp_of_nonpos {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) {z : ℝ} (hz : z ≤ 0) :
    uniformProfileInterp x₀ x z = x₀ := by
  simpa [uniformProfileInterp_def] using
    gridProfileInterp_of_le_first (strictMono_uniformGrid N) (pathwayFullProfile x₀ x)
      (by simpa using hz)

/-- Right clamping of `uniformProfileInterp`: for $N \le z$, $\tilde{x}(z)$ equals the terminal
node value of $(x_0, x)$. -/
theorem uniformProfileInterp_of_natCast_le {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) {z : ℝ}
    (hz : (N : ℝ) ≤ z) :
    uniformProfileInterp x₀ x z = pathwayFullProfile x₀ x (Fin.last N) := by
  simpa [uniformProfileInterp_def] using
    gridProfileInterp_of_last_le (strictMono_uniformGrid N) (pathwayFullProfile x₀ x)
      (by simpa using hz)

@[simp]
theorem uniformProfileInterp_neg {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) (z : ℝ) :
    uniformProfileInterp (-x₀) (-x) z = -uniformProfileInterp x₀ x z := by
  rw [uniformProfileInterp_def, pathwayFullProfile_neg, gridProfileInterp_neg,
    ← uniformProfileInterp_def]

/-! ### 2. Reciprocal-velocity spatial rescaling -/

/-- Harmonic normalization factor $\bar{c} = (\sum_{k=0}^{N-1} c_k^{-1})^{-1}$ mapping the total
reciprocal-velocity pathway length to unity. -/
def meanNormalizedSpeed {N : ℕ} (c : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, (c k)⁻¹)⁻¹

/-- Definitional unfolding of `meanNormalizedSpeed`. -/
theorem meanNormalizedSpeed_def {N : ℕ} (c : Fin N → ℝ) :
    meanNormalizedSpeed c = (∑ k : Fin N, (c k)⁻¹)⁻¹ := by
  rfl

/-- Reciprocal-velocity internode step $\Delta s_k = \bar{c} / c_k$ for edge $k$. -/
def rescaledStep {N : ℕ} (c : Fin N → ℝ) (k : Fin N) : ℝ :=
  meanNormalizedSpeed c / c k

/-- Definitional unfolding of `rescaledStep`. -/
theorem rescaledStep_def {N : ℕ} (c : Fin N → ℝ) (k : Fin N) :
    rescaledStep c k = meanNormalizedSpeed c / c k := by
  rfl

/-- Cumulative rescaled spatial coordinate $s_j = \sum_{k < j} \Delta s_k$ of node
$j \in \{0, \dots, N\}$. -/
def rescaledCoord {N : ℕ} (c : Fin N → ℝ) (j : Fin (N + 1)) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)), rescaledStep c k

/-- Definitional unfolding of `rescaledCoord`. -/
theorem rescaledCoord_def {N : ℕ} (c : Fin N → ℝ) (j : Fin (N + 1)) :
    rescaledCoord c j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)), rescaledStep c k := by
  rfl

/-- Cumulative local transit time $\tau_j = \sum_{k < j} c_k^{-1}$ to node $j$ under edge speeds
$c_k$. -/
def arrivalTime {N : ℕ} (c : Fin N → ℝ) (j : Fin (N + 1)) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)), (c k)⁻¹

/-- Definitional unfolding of `arrivalTime`. -/
theorem arrivalTime_def {N : ℕ} (c : Fin N → ℝ) (j : Fin (N + 1)) :
    arrivalTime c j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)), (c k)⁻¹ := by
  rfl

@[simp, grind =]
theorem arrivalTime_zero {N : ℕ} (c : Fin N → ℝ) : arrivalTime c 0 = 0 := by
  simp [arrivalTime_def]

/-- Single-edge recursion $\tau_{k+1} = \tau_k + c_k^{-1}$ for cumulative local transit time. -/
theorem arrivalTime_succ {N : ℕ} (c : Fin N → ℝ) (k : Fin N) :
    arrivalTime c k.succ = arrivalTime c k.castSucc + (c k)⁻¹ := by
  have hk : k ∉ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (k : ℕ)) := by simp
  rw [arrivalTime_def, arrivalTime_def, filter_lt_succ_eq_insert, Finset.sum_insert hk,
    Fin.val_castSucc, add_comm]

/-- For $N > 0$ and strictly positive edge speeds $c_k > 0$, the normalization constant $\bar{c}$
is strictly positive. -/
theorem meanNormalizedSpeed_pos {N : ℕ} (hN : 0 < N) {c : Fin N → ℝ} (hc : ∀ k, 0 < c k) :
    0 < meanNormalizedSpeed c := by
  rw [meanNormalizedSpeed_def, inv_pos]
  exact Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hc k)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- Every rescaled edge increment $\Delta s_k$ is strictly positive when all edge speeds are
strictly positive. -/
theorem rescaledStep_pos {N : ℕ} {c : Fin N → ℝ} (hc : ∀ k, 0 < c k) (k : Fin N) :
    0 < rescaledStep c k :=
  div_pos (meanNormalizedSpeed_pos k.pos hc) (hc k)

/-- Unit-length normalization: for $N > 0$ and positive edge speeds, the rescaled increments sum
to $1$. -/
theorem sum_rescaledStep {N : ℕ} (hN : 0 < N) {c : Fin N → ℝ} (hc : ∀ k, 0 < c k) :
    ∑ k : Fin N, rescaledStep c k = 1 := by
  have hsum_pos : 0 < ∑ k : Fin N, (c k)⁻¹ :=
    Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hc k)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  simp only [rescaledStep_def, meanNormalizedSpeed_def, div_eq_mul_inv, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hsum_pos.ne'

@[simp, grind =]
theorem rescaledCoord_zero {N : ℕ} (c : Fin N → ℝ) : rescaledCoord c 0 = 0 := by
  simp [rescaledCoord_def]

/-- Recursive coordinate construction $s_{k+1} = s_k + \Delta s_k$. -/
theorem rescaledCoord_succ {N : ℕ} (c : Fin N → ℝ) (k : Fin N) :
    rescaledCoord c k.succ = rescaledCoord c k.castSucc + rescaledStep c k := by
  have hk : k ∉ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (k : ℕ)) := by simp
  rw [rescaledCoord_def, rescaledCoord_def, filter_lt_succ_eq_insert, Finset.sum_insert hk,
    Fin.val_castSucc, add_comm]

/-- For strictly positive edge speeds, the rescaled coordinate map $j \mapsto s_j$ is strictly
increasing. -/
theorem strictMono_rescaledCoord {N : ℕ} {c : Fin N → ℝ} (hc : ∀ k, 0 < c k) :
    StrictMono (rescaledCoord c) := by
  intro i j hij
  rw [rescaledCoord_def, rescaledCoord_def]
  let k₀ : Fin N := ⟨(i : ℕ), Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
  have hsub : Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (i : ℕ)) ⊆
      Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans hij
  have hk₀_mem : k₀ ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)) := by
    simpa [k₀] using hij
  have hk₀_not : k₀ ∉ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (i : ℕ)) := by
    simp [k₀]
  exact Finset.sum_lt_sum_of_subset hsub hk₀_mem hk₀_not (rescaledStep_pos hc k₀)
    (fun k _ _ ↦ (rescaledStep_pos hc k).le)

/-- Terminal unit normalization: for $N > 0$ and strictly positive edge speeds, $s_N = 1$. -/
@[simp]
theorem rescaledCoord_last {N : ℕ} (hN : 0 < N) {c : Fin N → ℝ} (hc : ∀ k, 0 < c k) :
    rescaledCoord c (Fin.last N) = 1 := by
  rw [rescaledCoord_def, filter_lt_last_eq_univ]
  exact sum_rescaledStep hN hc

/-- Every rescaled node coordinate lies in $[0, 1]$ for $N > 0$ and positive edge speeds. -/
theorem rescaledCoord_mem_Icc {N : ℕ} (hN : 0 < N) {c : Fin N → ℝ} (hc : ∀ k, 0 < c k)
    (j : Fin (N + 1)) :
    rescaledCoord c j ∈ Icc 0 1 := by
  have hmono := (strictMono_rescaledCoord hc).monotone
  refine ⟨?_, ?_⟩
  · simpa only [rescaledCoord_zero] using hmono (Fin.zero_le j)
  · simpa only [rescaledCoord_last hN hc] using hmono (Fin.le_last j)

/-- On a uniform pathway with constant edge speed $c_0 > 0$ and $N > 0$, the normalization constant
equals $c_0 / N$. -/
theorem meanNormalizedSpeed_const {N : ℕ} (hN : 0 < N) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    meanNormalizedSpeed (fun _ : Fin N ↦ c₀) = c₀ / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [meanNormalizedSpeed_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    eq_div_iff hN_ne, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hN_ne (inv_ne_zero hc₀.ne')),
    inv_mul_cancel_right₀ hc₀.ne']

/-- On a uniform pathway with constant edge speed $c_0 > 0$ and $N > 0$, every rescaled step equals
$1 / N$. -/
theorem rescaledStep_const {N : ℕ} (hN : 0 < N) {c₀ : ℝ} (hc₀ : 0 < c₀) (k : Fin N) :
    rescaledStep (fun _ : Fin N ↦ c₀) k = 1 / (N : ℝ) := by
  rw [rescaledStep_def, meanNormalizedSpeed_const hN hc₀, div_right_comm, div_self hc₀.ne']

/-- On a uniform pathway with constant edge speed $c_0 > 0$ and $N > 0$, node $j$ maps to
$j / N$. -/
theorem rescaledCoord_const {N : ℕ} (hN : 0 < N) {c₀ : ℝ} (hc₀ : 0 < c₀) (j : Fin (N + 1)) :
    rescaledCoord (fun _ : Fin N ↦ c₀) j = (j : ℝ) / (N : ℝ) := by
  have hcard : (Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ))).card = (j : ℕ) := by
    have hbij : (Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ))).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range (j : ℕ) := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      refine ⟨?_, fun hm ↦ ⟨⟨m, Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ j.isLt)⟩, hm, rfl⟩⟩
      rintro ⟨k, hk, rfl⟩
      exact hk
    simpa [Finset.card_map] using congrArg Finset.card hbij
  rw [rescaledCoord_def, Finset.sum_congr rfl fun k _ ↦ rescaledStep_const hN hc₀ k,
    Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div]

/-- Global timescale covariance: scaling every edge speed by $\kappa$ scales $\bar{c}$ by
$\kappa$. -/
theorem meanNormalizedSpeed_const_mul {N : ℕ} (κ : ℝ) (c : Fin N → ℝ) :
    meanNormalizedSpeed (fun k ↦ κ * c k) = κ * meanNormalizedSpeed c := by
  simp only [meanNormalizedSpeed_def, mul_inv, ← Finset.mul_sum, inv_inv]

/-- Global timescale invariance of rescaled steps: scaling every edge speed by $\kappa > 0$ leaves
$\Delta s_k$ unchanged. -/
theorem rescaledStep_const_mul {N : ℕ} {κ : ℝ} (hκ : 0 < κ) (c : Fin N → ℝ) :
    rescaledStep (fun k ↦ κ * c k) = rescaledStep c := by
  ext k
  rw [rescaledStep_def, rescaledStep_def, meanNormalizedSpeed_const_mul,
    mul_div_mul_left _ _ hκ.ne']

/-- Global timescale invariance of rescaled node coordinates: scaling every edge speed by
$\kappa > 0$ leaves $s_j$ unchanged. -/
theorem rescaledCoord_const_mul {N : ℕ} {κ : ℝ} (hκ : 0 < κ) (c : Fin N → ℝ) :
    rescaledCoord (fun k ↦ κ * c k) = rescaledCoord c := by
  ext j
  simp only [rescaledCoord_def, rescaledStep_const_mul hκ]

/-- Exact constant normalized speed under local transit delays: at every node $j$, the rescaled
coordinate satisfies $s_j = \bar{c} \, \tau_j$. -/
theorem rescaledCoord_eq_meanNormalizedSpeed_mul_arrivalTime {N : ℕ} (c : Fin N → ℝ)
    (j : Fin (N + 1)) :
    rescaledCoord c j = meanNormalizedSpeed c * arrivalTime c j := by
  simp only [rescaledCoord_def, rescaledStep_def, arrivalTime_def, div_eq_mul_inv,
    ← Finset.mul_sum]

/-- At every downstream node $j > 0$ under positive edge speeds, the ratio $s_j / \tau_j$ of
rescaled distance to cumulative transit delay equals $\bar{c}$. -/
theorem rescaledCoord_div_arrivalTime {N : ℕ} {c : Fin N → ℝ} (hc : ∀ k, 0 < c k)
    {j : Fin (N + 1)} (hj : 0 < (j : ℕ)) :
    rescaledCoord c j / arrivalTime c j = meanNormalizedSpeed c := by
  have hk₀ : ⟨0, Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ j.isLt)⟩ ∈
      Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)) := by
    simpa using hj
  have harr_pos : 0 < arrivalTime c j :=
    Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hc k)) ⟨_, hk₀⟩
  rw [rescaledCoord_eq_meanNormalizedSpeed_mul_arrivalTime, mul_div_cancel_right₀ _ harr_pos.ne']

/-! ### 3. Instantaneous velocity objectives -/

/-- Least-squares instantaneous velocity objective $F_j(v)$ on the original uniform integer grid
comparing downstream profile $x_{\mathrm{next}}$ against $\tilde{x}(i - v\,\delta t)$ from the
preceding profile $(x_0, x_{\mathrm{curr}})$. -/
def velocityObjective {N : ℕ} (x₀ : ℝ) (xCurr xNext : Fin N → ℝ) (δt v : ℝ) : ℝ :=
  ∑ i : Fin N, (xNext i - uniformProfileInterp x₀ xCurr ((i.succ : ℝ) - v * δt)) ^ 2

/-- Definitional unfolding of `velocityObjective`. -/
theorem velocityObjective_def {N : ℕ} (x₀ : ℝ) (xCurr xNext : Fin N → ℝ) (δt v : ℝ) :
    velocityObjective x₀ xCurr xNext δt v =
      ∑ i : Fin N, (xNext i - uniformProfileInterp x₀ xCurr ((i.succ : ℝ) - v * δt)) ^ 2 := by
  rfl

/-- Least-squares instantaneous velocity objective $\tilde{F}_j(v)$ on a general spatial grid $s$
comparing downstream profile $x_{\mathrm{next}}$ against $\tilde{x}^{(s)}(s_i - v\,\delta t)$. -/
def rescaledVelocityObjective {N : ℕ} (s : Fin (N + 1) → ℝ) (x₀ : ℝ)
    (xCurr xNext : Fin N → ℝ) (δt v : ℝ) : ℝ :=
  ∑ i : Fin N,
    (xNext i - gridProfileInterp s (pathwayFullProfile x₀ xCurr) (s i.succ - v * δt)) ^ 2

/-- Definitional unfolding of `rescaledVelocityObjective`. -/
theorem rescaledVelocityObjective_def {N : ℕ} (s : Fin (N + 1) → ℝ) (x₀ : ℝ)
    (xCurr xNext : Fin N → ℝ) (δt v : ℝ) :
    rescaledVelocityObjective s x₀ xCurr xNext δt v =
      ∑ i : Fin N,
        (xNext i - gridProfileInterp s (pathwayFullProfile x₀ xCurr) (s i.succ - v * δt)) ^ 2 := by
  rfl

/-- On the uniform integer grid `uniformGrid N`, `rescaledVelocityObjective` coincides with
`velocityObjective`. -/
theorem velocityObjective_eq_rescaledVelocityObjective_uniformGrid {N : ℕ} (x₀ : ℝ)
    (xCurr xNext : Fin N → ℝ) (δt v : ℝ) :
    velocityObjective x₀ xCurr xNext δt v =
      rescaledVelocityObjective (uniformGrid N) x₀ xCurr xNext δt v := by
  rfl

/-- `rescaledVelocityObjective` is everywhere nonnegative. -/
theorem rescaledVelocityObjective_nonneg {N : ℕ} (s : Fin (N + 1) → ℝ) (x₀ : ℝ)
    (xCurr xNext : Fin N → ℝ) (δt v : ℝ) :
    0 ≤ rescaledVelocityObjective s x₀ xCurr xNext δt v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `velocityObjective` is everywhere nonnegative. -/
theorem velocityObjective_nonneg {N : ℕ} (x₀ : ℝ) (xCurr xNext : Fin N → ℝ) (δt v : ℝ) :
    0 ≤ velocityObjective x₀ xCurr xNext δt v :=
  rescaledVelocityObjective_nonneg (uniformGrid N) x₀ xCurr xNext δt v

/-- Continuity of `rescaledVelocityObjective` with respect to the candidate speed $v$. -/
@[fun_prop]
theorem continuous_rescaledVelocityObjective {N : ℕ} (s : Fin (N + 1) → ℝ) (x₀ : ℝ)
    (xCurr xNext : Fin N → ℝ) (δt : ℝ) :
    Continuous (rescaledVelocityObjective s x₀ xCurr xNext δt) := by
  unfold rescaledVelocityObjective
  fun_prop

/-- Continuity of `velocityObjective` with respect to the candidate speed $v$. -/
@[fun_prop]
theorem continuous_velocityObjective {N : ℕ} (x₀ : ℝ) (xCurr xNext : Fin N → ℝ) (δt : ℝ) :
    Continuous (velocityObjective x₀ xCurr xNext δt) :=
  continuous_rescaledVelocityObjective (uniformGrid N) x₀ xCurr xNext δt

/-- Sign-reversal symmetry of `rescaledVelocityObjective` between complementary activation and
inhibition waves. -/
@[simp]
theorem rescaledVelocityObjective_neg {N : ℕ} (s : Fin (N + 1) → ℝ) (x₀ : ℝ)
    (xCurr xNext : Fin N → ℝ) (δt v : ℝ) :
    rescaledVelocityObjective s (-x₀) (-xCurr) (-xNext) δt v =
      rescaledVelocityObjective s x₀ xCurr xNext δt v := by
  simp only [rescaledVelocityObjective_def, Pi.neg_apply, pathwayFullProfile_neg,
    gridProfileInterp_neg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Sign-reversal symmetry of `velocityObjective` between complementary activation and inhibition
waves. -/
@[simp]
theorem velocityObjective_neg {N : ℕ} (x₀ : ℝ) (xCurr xNext : Fin N → ℝ) (δt v : ℝ) :
    velocityObjective (-x₀) (-xCurr) (-xNext) δt v =
      velocityObjective x₀ xCurr xNext δt v :=
  rescaledVelocityObjective_neg (uniformGrid N) x₀ xCurr xNext δt v

/-- Uniform-pathway velocity scaling comparison: on a pathway of length $N > 0$ with uniform edge
speed $c_0 > 0$, evaluating the normalized objective $\tilde{F}_j$ at rescaled speed $v / N$
recovers $F_j(v)$ identically. -/
theorem rescaledVelocityObjective_uniform {N : ℕ} (hN : 0 < N) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (x₀ : ℝ) (xCurr xNext : Fin N → ℝ) (δt v : ℝ) :
    rescaledVelocityObjective (rescaledCoord (fun _ : Fin N ↦ c₀)) x₀ xCurr xNext δt
        (v / (N : ℝ)) =
      velocityObjective x₀ xCurr xNext δt v := by
  have ha : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hs : rescaledCoord (fun _ : Fin N ↦ c₀) =
      fun j ↦ (N : ℝ)⁻¹ * uniformGrid N j + 0 := by
    ext j
    rw [rescaledCoord_const hN hc₀, uniformGrid_apply, add_zero, div_eq_inv_mul]
  rw [rescaledVelocityObjective_def, velocityObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hz : rescaledCoord (fun _ : Fin N ↦ c₀) i.succ - v / (N : ℝ) * δt =
      (N : ℝ)⁻¹ * ((i.succ : ℝ) - v * δt) + 0 := by
    rw [rescaledCoord_const hN hc₀]
    ring
  rw [hz, hs, gridProfileInterp_affine (uniformGrid N) (pathwayFullProfile x₀ xCurr) ha 0
    ((i.succ : ℝ) - v * δt), uniformProfileInterp_def]

/-! ### 4. Global shape residuals and reference-time comparison -/

/-- Global Shape Residual $R_j$ on the uniform grid $\{0, \dots, N\}$, defined as the infimum over
spatial shifts $\delta \in \mathbb{R}$ of the uniformly weighted squared difference between the
current profile $x_{\mathrm{curr}}$ (at $t_j$) and the interpolated reference profile
$(x_{0,\mathrm{ref}}, x_{\mathrm{ref}})$ (at $t_J$). -/
def globalShapeResidual {N : ℕ} (x₀Ref : ℝ) (xRef xCurr : Fin N → ℝ) : ℝ :=
  sInf (range fun δ : ℝ ↦
    (∑ i : Fin N, (xCurr i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - δ)) ^ 2) / (N : ℝ))

/-- Definitional unfolding of `globalShapeResidual`. -/
theorem globalShapeResidual_def {N : ℕ} (x₀Ref : ℝ) (xRef xCurr : Fin N → ℝ) :
    globalShapeResidual x₀Ref xRef xCurr =
      sInf (range fun δ : ℝ ↦
        (∑ i : Fin N,
          (xCurr i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - δ)) ^ 2) / (N : ℝ)) := by
  rfl

/-- Normalized Global Shape Residual $\tilde{R}_j$ on the reciprocal-velocity rescaled grid $s_i$,
weighted by the rescaled edge steps $\Delta s_i$, relative to the reference profile
$(x_{0,\mathrm{ref}}, x_{\mathrm{ref}})$ at $t_J$. -/
def rescaledShapeResidual {N : ℕ} (c : Fin N → ℝ) (x₀Ref : ℝ) (xRef xCurr : Fin N → ℝ) : ℝ :=
  sInf (range fun δ : ℝ ↦
    ∑ i : Fin N,
      (xCurr i - gridProfileInterp (rescaledCoord c) (pathwayFullProfile x₀Ref xRef)
        (rescaledCoord c i.succ - δ)) ^ 2 * rescaledStep c i)

/-- Definitional unfolding of `rescaledShapeResidual`. -/
theorem rescaledShapeResidual_def {N : ℕ} (c : Fin N → ℝ) (x₀Ref : ℝ)
    (xRef xCurr : Fin N → ℝ) :
    rescaledShapeResidual c x₀Ref xRef xCurr =
      sInf (range fun δ : ℝ ↦
        ∑ i : Fin N,
          (xCurr i - gridProfileInterp (rescaledCoord c) (pathwayFullProfile x₀Ref xRef)
            (rescaledCoord c i.succ - δ)) ^ 2 * rescaledStep c i) := by
  rfl

private def weightedShiftMismatch {N : ℕ} (s yRef : Fin (N + 1) → ℝ)
    (xCurr w : Fin N → ℝ) (δ : ℝ) : ℝ :=
  ∑ i : Fin N, (xCurr i - gridProfileInterp s yRef (s i.succ - δ)) ^ 2 * w i

private lemma exists_isLeast_weightedShiftMismatch {N : ℕ} {s : Fin (N + 1) → ℝ}
    (hs : StrictMono s) (yRef : Fin (N + 1) → ℝ) (xCurr w : Fin N → ℝ) :
    ∃ δ₀ : ℝ, IsLeast (range (weightedShiftMismatch s yRef xCurr w))
      (weightedShiftMismatch s yRef xCurr w δ₀) := by
  let A : ℝ := s 0 - s (Fin.last N)
  let B : ℝ := s (Fin.last N) - s 0
  have h0last : s 0 ≤ s (Fin.last N) := hs.monotone (Fin.zero_le (Fin.last N))
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have hcont : Continuous (weightedShiftMismatch s yRef xCurr w) := by
    unfold weightedShiftMismatch
    fun_prop
  obtain ⟨δ₀, hδ₀_mem, hδ₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hAB) hcont.continuousOn
  refine ⟨δ₀, ⟨δ₀, rfl⟩, ?_⟩
  rintro _ ⟨δ, rfl⟩
  rcases lt_trichotomy δ A with hlt | rfl | hgt
  · have hA_mem : A ∈ Icc A B := ⟨le_rfl, hAB⟩
    have heq : weightedShiftMismatch s yRef xCurr w δ =
        weightedShiftMismatch s yRef xCurr w A := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs0i : s 0 ≤ s i.succ := hs.monotone (Fin.zero_le i.succ)
      have h1 : s (Fin.last N) ≤ s i.succ - δ := by dsimp [A] at hlt; linarith
      have h2 : s (Fin.last N) ≤ s i.succ - A := by dsimp [A]; linarith
      rw [gridProfileInterp_of_last_le hs yRef h1, gridProfileInterp_of_last_le hs yRef h2]
    rw [heq]
    exact hδ₀_min hA_mem
  · exact hδ₀_min ⟨le_rfl, hAB⟩
  · rcases le_or_gt δ B with hleB | hgtB
    · exact hδ₀_min ⟨hgt.le, hleB⟩
    · have hB_mem : B ∈ Icc A B := ⟨hAB, le_rfl⟩
      have heq : weightedShiftMismatch s yRef xCurr w δ =
          weightedShiftMismatch s yRef xCurr w B := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hilast : s i.succ ≤ s (Fin.last N) := hs.monotone (Fin.le_last i.succ)
        have h1 : s i.succ - δ ≤ s 0 := by dsimp [B] at hgtB; linarith
        have h2 : s i.succ - B ≤ s 0 := by dsimp [B]; linarith
        rw [gridProfileInterp_of_le_first hs yRef h1, gridProfileInterp_of_le_first hs yRef h2]
      rw [heq]
      exact hδ₀_min hB_mem

/-- The shift-mismatch range defining `globalShapeResidual` is bounded below by $0$. -/
theorem bddBelow_globalShapeResidual {N : ℕ} (x₀Ref : ℝ) (xRef xCurr : Fin N → ℝ) :
    BddBelow (range fun δ : ℝ ↦
      (∑ i : Fin N, (xCurr i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - δ)) ^ 2) /
        (N : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨δ, rfl⟩
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- The shift-mismatch range defining `rescaledShapeResidual` is bounded below by $0$ when edge
speeds are positive. -/
theorem bddBelow_rescaledShapeResidual {N : ℕ} {c : Fin N → ℝ} (hc : ∀ k, 0 < c k)
    (x₀Ref : ℝ) (xRef xCurr : Fin N → ℝ) :
    BddBelow (range fun δ : ℝ ↦
      ∑ i : Fin N,
        (xCurr i - gridProfileInterp (rescaledCoord c) (pathwayFullProfile x₀Ref xRef)
          (rescaledCoord c i.succ - δ)) ^ 2 * rescaledStep c i) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨δ, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (rescaledStep_pos hc i).le

/-- Exact attainment of `globalShapeResidual`: because clamped interpolation is constant for
large $|\delta|$, there exists a shift $\delta \in \mathbb{R}$ achieving the global infimum. -/
theorem exists_eq_globalShapeResidual {N : ℕ} (x₀Ref : ℝ) (xRef xCurr : Fin N → ℝ) :
    ∃ δ : ℝ,
      (∑ i : Fin N, (xCurr i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - δ)) ^ 2) /
        (N : ℝ) = globalShapeResidual x₀Ref xRef xCurr := by
  have hfun : (fun δ : ℝ ↦
      (∑ i : Fin N, (xCurr i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - δ)) ^ 2) /
        (N : ℝ)) =
      weightedShiftMismatch (uniformGrid N) (pathwayFullProfile x₀Ref xRef) xCurr
        (fun _ ↦ (N : ℝ)⁻¹) := by
    ext δ
    simp only [weightedShiftMismatch, uniformProfileInterp_def, uniformGrid_apply,
      div_eq_mul_inv, Finset.sum_mul]
  obtain ⟨δ₀, hleast⟩ := exists_isLeast_weightedShiftMismatch (strictMono_uniformGrid N)
    (pathwayFullProfile x₀Ref xRef) xCurr (fun _ ↦ (N : ℝ)⁻¹)
  refine ⟨δ₀, ?_⟩
  rw [globalShapeResidual_def, hfun, hleast.csInf_eq]
  exact congrFun hfun δ₀

/-- Exact attainment of `rescaledShapeResidual`: for strictly positive edge speeds, there exists a
shift $\delta \in \mathbb{R}$ achieving the normalized global shape residual. -/
theorem exists_eq_rescaledShapeResidual {N : ℕ} {c : Fin N → ℝ} (hc : ∀ k, 0 < c k)
    (x₀Ref : ℝ) (xRef xCurr : Fin N → ℝ) :
    ∃ δ : ℝ,
      (∑ i : Fin N,
        (xCurr i - gridProfileInterp (rescaledCoord c) (pathwayFullProfile x₀Ref xRef)
          (rescaledCoord c i.succ - δ)) ^ 2 * rescaledStep c i) =
        rescaledShapeResidual c x₀Ref xRef xCurr := by
  obtain ⟨δ₀, hleast⟩ := exists_isLeast_weightedShiftMismatch (strictMono_rescaledCoord hc)
    (pathwayFullProfile x₀Ref xRef) xCurr (rescaledStep c)
  exact ⟨δ₀, hleast.csInf_eq.symm⟩

/-- `globalShapeResidual` is nonnegative. -/
theorem globalShapeResidual_nonneg {N : ℕ} (x₀Ref : ℝ) (xRef xCurr : Fin N → ℝ) :
    0 ≤ globalShapeResidual x₀Ref xRef xCurr := by
  obtain ⟨δ, hδ⟩ := exists_eq_globalShapeResidual x₀Ref xRef xCurr
  rw [← hδ]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- `rescaledShapeResidual` is nonnegative for positive edge speeds. -/
theorem rescaledShapeResidual_nonneg {N : ℕ} {c : Fin N → ℝ} (hc : ∀ k, 0 < c k)
    (x₀Ref : ℝ) (xRef xCurr : Fin N → ℝ) :
    0 ≤ rescaledShapeResidual c x₀Ref xRef xCurr := by
  obtain ⟨δ, hδ⟩ := exists_eq_rescaledShapeResidual hc x₀Ref xRef xCurr
  rw [← hδ]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (rescaledStep_pos hc i).le

/-- At the reference time ($x_{\mathrm{curr}} = x_{\mathrm{ref}}$), `globalShapeResidual` vanishes
via $\delta = 0$. -/
@[simp]
theorem globalShapeResidual_self {N : ℕ} (x₀Ref : ℝ) (xRef : Fin N → ℝ) :
    globalShapeResidual x₀Ref xRef xRef = 0 := by
  refine le_antisymm ?_ (globalShapeResidual_nonneg x₀Ref xRef xRef)
  have hle : globalShapeResidual x₀Ref xRef xRef ≤
      (∑ i : Fin N, (xRef i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - 0)) ^ 2) /
        (N : ℝ) :=
    csInf_le (bddBelow_globalShapeResidual x₀Ref xRef xRef) ⟨0, rfl⟩
  have hzero : (∑ i : Fin N,
      (xRef i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - 0)) ^ 2) / (N : ℝ) = 0 := by
    have hterm : ∀ i : Fin N,
        (xRef i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - 0)) ^ 2 = 0 := fun i ↦ by
      rw [sub_zero, uniformProfileInterp_succ, sub_self, sq, zero_mul]
    rw [Finset.sum_eq_zero fun i _ ↦ hterm i, zero_div]
  exact hle.trans_eq hzero

/-- At the reference time ($x_{\mathrm{curr}} = x_{\mathrm{ref}}$), `rescaledShapeResidual`
vanishes via $\delta = 0$ when edge speeds are positive. -/
@[simp]
theorem rescaledShapeResidual_self {N : ℕ} {c : Fin N → ℝ} (hc : ∀ k, 0 < c k)
    (x₀Ref : ℝ) (xRef : Fin N → ℝ) :
    rescaledShapeResidual c x₀Ref xRef xRef = 0 := by
  refine le_antisymm ?_ (rescaledShapeResidual_nonneg hc x₀Ref xRef xRef)
  have hle : rescaledShapeResidual c x₀Ref xRef xRef ≤
      ∑ i : Fin N,
        (xRef i - gridProfileInterp (rescaledCoord c) (pathwayFullProfile x₀Ref xRef)
          (rescaledCoord c i.succ - 0)) ^ 2 * rescaledStep c i :=
    csInf_le (bddBelow_rescaledShapeResidual hc x₀Ref xRef xRef) ⟨0, rfl⟩
  have hzero : (∑ i : Fin N,
      (xRef i - gridProfileInterp (rescaledCoord c) (pathwayFullProfile x₀Ref xRef)
        (rescaledCoord c i.succ - 0)) ^ 2 * rescaledStep c i) = 0 := by
    simp [sub_zero, gridProfileInterp_apply_node (strictMono_rescaledCoord hc)]
  exact hle.trans_eq hzero

/-- Exact zero-residual criterion on the uniform grid: for $N > 0$, `globalShapeResidual` vanishes
if and only if $x_{\mathrm{curr}}$ is an exact spatial translate of the interpolated reference
profile $(x_{0,\mathrm{ref}}, x_{\mathrm{ref}})$. -/
theorem globalShapeResidual_eq_zero_iff {N : ℕ} (hN : 0 < N) (x₀Ref : ℝ)
    (xRef xCurr : Fin N → ℝ) :
    globalShapeResidual x₀Ref xRef xCurr = 0 ↔
      ∃ δ : ℝ, ∀ i : Fin N, xCurr i = uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - δ) := by
  constructor
  · intro h0
    obtain ⟨δ, hδ⟩ := exists_eq_globalShapeResidual x₀Ref xRef xCurr
    rw [h0, div_eq_zero_iff] at hδ
    have hsum : ∑ i : Fin N,
        (xCurr i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - δ)) ^ 2 = 0 :=
      hδ.resolve_right (Nat.cast_ne_zero.mpr hN.ne')
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum
    exact ⟨δ, fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))⟩
  · rintro ⟨δ, hδ⟩
    refine le_antisymm ?_ (globalShapeResidual_nonneg x₀Ref xRef xCurr)
    have hle : globalShapeResidual x₀Ref xRef xCurr ≤
        (∑ i : Fin N, (xCurr i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - δ)) ^ 2) /
          (N : ℝ) :=
      csInf_le (bddBelow_globalShapeResidual x₀Ref xRef xCurr) ⟨δ, rfl⟩
    have hzero : (∑ i : Fin N,
        (xCurr i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - δ)) ^ 2) / (N : ℝ) = 0 := by
      have hterm : ∀ i : Fin N,
          (xCurr i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - δ)) ^ 2 = 0 := fun i ↦ by
        rw [hδ i, sub_self, sq, zero_mul]
      rw [Finset.sum_eq_zero fun i _ ↦ hterm i, zero_div]
    exact hle.trans_eq hzero

/-- Exact zero-residual criterion on the rescaled grid: under positive edge speeds,
`rescaledShapeResidual` vanishes if and only if $x_{\mathrm{curr}}$ is an exact rescaled translate
of the interpolated reference profile $(x_{0,\mathrm{ref}}, x_{\mathrm{ref}})$. -/
theorem rescaledShapeResidual_eq_zero_iff {N : ℕ} {c : Fin N → ℝ} (hc : ∀ k, 0 < c k)
    (x₀Ref : ℝ) (xRef xCurr : Fin N → ℝ) :
    rescaledShapeResidual c x₀Ref xRef xCurr = 0 ↔
      ∃ δ : ℝ, ∀ i : Fin N,
        xCurr i = gridProfileInterp (rescaledCoord c) (pathwayFullProfile x₀Ref xRef)
          (rescaledCoord c i.succ - δ) := by
  constructor
  · intro h0
    obtain ⟨δ, hδ⟩ := exists_eq_rescaledShapeResidual hc x₀Ref xRef xCurr
    rw [h0] at hδ
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg _) (rescaledStep_pos hc i).le).mp hδ
    refine ⟨δ, fun i ↦ ?_⟩
    have hi := (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_right
      (rescaledStep_pos hc i).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · rintro ⟨δ, hδ⟩
    refine le_antisymm ?_ (rescaledShapeResidual_nonneg hc x₀Ref xRef xCurr)
    have hle : rescaledShapeResidual c x₀Ref xRef xCurr ≤
        ∑ i : Fin N,
          (xCurr i - gridProfileInterp (rescaledCoord c) (pathwayFullProfile x₀Ref xRef)
            (rescaledCoord c i.succ - δ)) ^ 2 * rescaledStep c i :=
      csInf_le (bddBelow_rescaledShapeResidual hc x₀Ref xRef xCurr) ⟨δ, rfl⟩
    have hzero : (∑ i : Fin N,
        (xCurr i - gridProfileInterp (rescaledCoord c) (pathwayFullProfile x₀Ref xRef)
          (rescaledCoord c i.succ - δ)) ^ 2 * rescaledStep c i) = 0 := by
      have hterm : ∀ i : Fin N,
          (xCurr i - gridProfileInterp (rescaledCoord c) (pathwayFullProfile x₀Ref xRef)
            (rescaledCoord c i.succ - δ)) ^ 2 * rescaledStep c i = 0 := fun i ↦ by
        rw [hδ i, sub_self, sq, zero_mul, zero_mul]
      simp [hterm]
    exact hle.trans_eq hzero

/-- On a uniform pathway ($c_k \equiv c_0 > 0$, $N > 0$), `rescaledShapeResidual` equals
`globalShapeResidual` identically via the bijection $\delta \mapsto N \delta$. -/
theorem rescaledShapeResidual_uniform {N : ℕ} (hN : 0 < N) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (x₀Ref : ℝ) (xRef xCurr : Fin N → ℝ) :
    rescaledShapeResidual (fun _ : Fin N ↦ c₀) x₀Ref xRef xCurr =
      globalShapeResidual x₀Ref xRef xCurr := by
  have ha : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let Φ : ℝ → ℝ := fun δ ↦
    (∑ i : Fin N, (xCurr i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - δ)) ^ 2) / (N : ℝ)
  let Ψ : ℝ → ℝ := fun δ ↦
    ∑ i : Fin N,
      (xCurr i - gridProfileInterp (rescaledCoord (fun _ : Fin N ↦ c₀))
        (pathwayFullProfile x₀Ref xRef)
        (rescaledCoord (fun _ : Fin N ↦ c₀) i.succ - δ)) ^ 2 *
        rescaledStep (fun _ : Fin N ↦ c₀) i
  have hs : rescaledCoord (fun _ : Fin N ↦ c₀) =
      fun j ↦ (N : ℝ)⁻¹ * uniformGrid N j + 0 := by
    ext j
    rw [rescaledCoord_const hN hc₀, uniformGrid_apply, add_zero, div_eq_inv_mul]
  have hΨ : Ψ = Φ ∘ fun δ ↦ (N : ℝ) * δ := by
    ext δ
    change (∑ i : Fin N,
        (xCurr i - gridProfileInterp (rescaledCoord (fun _ : Fin N ↦ c₀))
          (pathwayFullProfile x₀Ref xRef)
          (rescaledCoord (fun _ : Fin N ↦ c₀) i.succ - δ)) ^ 2 *
          rescaledStep (fun _ : Fin N ↦ c₀) i) =
      (∑ i : Fin N,
        (xCurr i - uniformProfileInterp x₀Ref xRef ((i.succ : ℝ) - (N : ℝ) * δ)) ^ 2) / (N : ℝ)
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz : rescaledCoord (fun _ : Fin N ↦ c₀) i.succ - δ =
        (N : ℝ)⁻¹ * ((i.succ : ℝ) - (N : ℝ) * δ) + 0 := by
      rw [rescaledCoord_const hN hc₀]
      field_simp [hN_ne]
      ring
    rw [hz, hs, gridProfileInterp_affine (uniformGrid N) (pathwayFullProfile x₀Ref xRef) ha 0
      ((i.succ : ℝ) - (N : ℝ) * δ), uniformProfileInterp_def, rescaledStep_const hN hc₀, one_div]
  have hrange : range Ψ = range Φ := by
    rw [hΨ]
    exact (mul_left_surjective₀ hN_ne).range_comp Φ
  change sInf (range Ψ) = sInf (range Φ)
  rw [hrange]

/-- Witness for the reference-time subscript note: if the second profile in the global shape
residual is evaluated at the current profile $(x_{0,\mathrm{curr}}, x_{\mathrm{curr}})$ rather than
at a distinct reference time $t_J$, both `globalShapeResidual` and `rescaledShapeResidual` vanish
identically for every profile, whereas comparing a distorted two-node profile
$x_{\mathrm{curr}} = (1/2, 1/2) \in [-1, 1]^2$ against the reference wavefront
$(x_{0,\mathrm{ref}}, x_{\mathrm{ref}}) = (1, (0, -1))$ yields a strictly positive residual. -/
theorem shape_residual_self_time_typo_trivial :
    (∀ {N : ℕ} (x₀Curr : ℝ) (xCurr : Fin N → ℝ),
      globalShapeResidual x₀Curr xCurr xCurr = 0) ∧
    (∀ {N : ℕ} {c : Fin N → ℝ}, (∀ k, 0 < c k) → ∀ (x₀Curr : ℝ) (xCurr : Fin N → ℝ),
      rescaledShapeResidual c x₀Curr xCurr xCurr = 0) ∧
    0 < globalShapeResidual 1 ![0, -1] ![1 / 2, 1 / 2] := by
  refine ⟨fun x₀Curr xCurr ↦ globalShapeResidual_self x₀Curr xCurr,
    fun hc x₀Curr xCurr ↦ rescaledShapeResidual_self hc x₀Curr xCurr, ?_⟩
  refine lt_of_le_of_ne (globalShapeResidual_nonneg 1 ![0, -1] ![1 / 2, 1 / 2]) ?_
  intro hzero
  obtain ⟨δ, hδ⟩ :=
    (globalShapeResidual_eq_zero_iff (by decide : 0 < 2) 1 ![0, -1] ![1 / 2, 1 / 2]).mp hzero.symm
  have hval : ∀ z : ℝ,
      uniformProfileInterp 1 ![0, -1] z = 1 - max 0 (min 1 z) - max 0 (min 1 (z - 1)) := by
    intro z
    rw [uniformProfileInterp_def, gridProfileInterp_def, Fin.sum_univ_two]
    have hs0 : uniformGrid 2 (0 : Fin 2).castSucc = 0 := by simp
    have hs1 : uniformGrid 2 (0 : Fin 2).succ = 1 := by simp
    have hs1' : uniformGrid 2 (1 : Fin 2).castSucc = 1 := by simp
    have hs2 : uniformGrid 2 (1 : Fin 2).succ = 2 := by norm_num [uniformGrid]
    have hy0 : pathwayFullProfile 1 ![0, -1] 0 = 1 := pathwayFullProfile_zero 1 ![0, -1]
    have hy0c : pathwayFullProfile 1 ![0, -1] (0 : Fin 2).castSucc = 1 := hy0
    have hy1 : pathwayFullProfile 1 ![0, -1] (0 : Fin 2).succ = 0 :=
      pathwayFullProfile_succ 1 ![0, -1] 0
    have hy1c : pathwayFullProfile 1 ![0, -1] (1 : Fin 2).castSucc = 0 := hy1
    have hy2 : pathwayFullProfile 1 ![0, -1] (1 : Fin 2).succ = -1 :=
      pathwayFullProfile_succ 1 ![0, -1] 1
    rw [hy0, hy0c, hy1, hy1c, hy2, hs0, hs1, hs1', hs2]
    norm_num
    ring
  have hinj : ∀ z : ℝ, uniformProfileInterp 1 ![0, -1] z = 1 / 2 → z = 1 / 2 := by
    intro z hz
    rw [hval z] at hz
    rcases le_or_gt z 0 with hz0 | hz0
    · have h1 : max 0 (min 1 z) = 0 := by
        rw [min_eq_right (hz0.trans zero_le_one), max_eq_left hz0]
      have h2 : max 0 (min 1 (z - 1)) = 0 := by
        have hz1 : z - 1 ≤ 0 := by linarith
        rw [min_eq_right (hz1.trans zero_le_one), max_eq_left hz1]
      linarith
    · rcases le_or_gt 1 z with hz1 | hz1
      · have h1 : max 0 (min 1 z) = 1 := by
          rw [min_eq_left hz1, max_eq_right zero_le_one]
        have h2 : 0 ≤ max 0 (min 1 (z - 1)) := le_max_left 0 _
        linarith
      · have h1 : max 0 (min 1 z) = z := by
          rw [min_eq_right hz1.le, max_eq_right hz0.le]
        have h2 : max 0 (min 1 (z - 1)) = 0 := by
          have hz1' : z - 1 ≤ 0 := by linarith
          rw [min_eq_right (hz1'.trans zero_le_one), max_eq_left hz1']
        linarith
  have h0 := hinj (((0 : Fin 2).succ : ℝ) - δ) (by simpa using (hδ 0).symm)
  have h1 := hinj (((1 : Fin 2).succ : ℝ) - δ) (by simpa using (hδ 1).symm)
  norm_num at h0 h1
  linarith

/-! ### 5. Lognormal stochastic heterogeneity, ISE metrics, and bottleneck fragmentation -/

/-- Lognormal distribution $\mathrm{Lognormal}(\ln \alpha_0, \sigma^2)$ governing heterogeneous
edge timescale parameters $\alpha_i$. -/
def pathwayAlphaLaw (α₀ : ℝ) (σ : ℝ≥0) : Measure ℝ :=
  TauCeti.Probability.logNormalMeasure (Real.log α₀) (σ ^ 2)

/-- Definitional unfolding of `pathwayAlphaLaw`. -/
theorem pathwayAlphaLaw_def (α₀ : ℝ) (σ : ℝ≥0) :
    pathwayAlphaLaw α₀ σ = TauCeti.Probability.logNormalMeasure (Real.log α₀) (σ ^ 2) := by
  rfl

/-- Shifted lognormal distribution of $\beta_i = 1 + X_i$ with
$X_i \sim \mathrm{Lognormal}(\ln(\beta_0 - 1), \sigma^2)$ governing edge saturation parameters
$\beta_i > 1$. -/
def pathwayBetaLaw (β₀ : ℝ) (σ : ℝ≥0) : Measure ℝ :=
  (TauCeti.Probability.logNormalMeasure (Real.log (β₀ - 1)) (σ ^ 2)).map (fun y ↦ 1 + y)

/-- Definitional unfolding of `pathwayBetaLaw`. -/
theorem pathwayBetaLaw_def (β₀ : ℝ) (σ : ℝ≥0) :
    pathwayBetaLaw β₀ σ =
      (TauCeti.Probability.logNormalMeasure (Real.log (β₀ - 1)) (σ ^ 2)).map (fun y ↦ 1 + y) := by
  rfl

/-- `pathwayAlphaLaw α₀ σ` is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_pathwayAlphaLaw (α₀ : ℝ) (σ : ℝ≥0) :
    IsProbabilityMeasure (pathwayAlphaLaw α₀ σ) := by
  rw [pathwayAlphaLaw_def]
  infer_instance

/-- `pathwayBetaLaw β₀ σ` is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_pathwayBetaLaw (β₀ : ℝ) (σ : ℝ≥0) :
    IsProbabilityMeasure (pathwayBetaLaw β₀ σ) := by
  rw [pathwayBetaLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const_add 1).aemeasurable).2 inferInstance

/-- Draws from `pathwayAlphaLaw α₀ σ` are almost surely strictly positive. -/
theorem ae_pos_pathwayAlphaLaw (α₀ : ℝ) (σ : ℝ≥0) :
    ∀ᵐ α ∂pathwayAlphaLaw α₀ σ, 0 < α := by
  rw [pathwayAlphaLaw_def]
  exact TauCeti.Probability.ae_pos_logNormalMeasure (Real.log α₀) (σ ^ 2)

/-- Draws from `pathwayBetaLaw β₀ σ` almost surely satisfy the Michaelis--Menten threshold
$1 < \beta$. -/
theorem ae_one_lt_pathwayBetaLaw (β₀ : ℝ) (σ : ℝ≥0) :
    ∀ᵐ β ∂pathwayBetaLaw β₀ σ, 1 < β := by
  rw [pathwayBetaLaw_def, ae_map_iff (measurable_const_add 1).aemeasurable measurableSet_Ioi]
  refine (TauCeti.Probability.ae_pos_logNormalMeasure (Real.log (β₀ - 1)) (σ ^ 2)).mono ?_
  intro y hy
  change 0 < y at hy
  change 1 < 1 + y
  linarith

/-- For $\alpha_0 > 0$, the median ($1/2$-quantile) of `pathwayAlphaLaw α₀ σ` equals $\alpha_0$ for
every heterogeneity level $\sigma \ge 0$. -/
theorem quantile_pathwayAlphaLaw_half {α₀ : ℝ} (hα₀ : 0 < α₀) (σ : ℝ≥0) :
    (pathwayAlphaLaw α₀ σ).quantile (1 / 2) = α₀ := by
  have hu : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have harg : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
  rw [pathwayAlphaLaw_def, TauCeti.Probability.quantile_logNormalMeasure _ _ hu, harg,
    Real.erfInv_zero, mul_zero, add_zero, Real.exp_log hα₀]

/-- For $\beta_0 > 1$, the median ($1/2$-quantile) of `pathwayBetaLaw β₀ σ` equals $\beta_0$ for
every heterogeneity level $\sigma \ge 0$. -/
theorem quantile_pathwayBetaLaw_half {β₀ : ℝ} (hβ₀ : 1 < β₀) (σ : ℝ≥0) :
    (pathwayBetaLaw β₀ σ).quantile (1 / 2) = β₀ := by
  have hu : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have harg : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
  have hmono : Monotone (fun y : ℝ ↦ 1 + y) := fun _ _ h ↦ add_le_add_right h 1
  rw [pathwayBetaLaw_def,
    Measure.quantile_map_of_monotone hmono (continuous_const_add 1) hu.1 hu.2,
    TauCeti.Probability.quantile_logNormalMeasure _ _ hu, harg, Real.erfInv_zero, mul_zero,
    add_zero, Real.exp_log (sub_pos.mpr hβ₀), add_sub_cancel]

/-- Zero-heterogeneity limit ($\sigma = 0$): for $\alpha_0 > 0$, `pathwayAlphaLaw α₀ 0` reduces to
the Dirac mass at $\alpha_0$. -/
@[simp]
theorem pathwayAlphaLaw_zero {α₀ : ℝ} (hα₀ : 0 < α₀) :
    pathwayAlphaLaw α₀ 0 = Measure.dirac α₀ := by
  rw [pathwayAlphaLaw_def, sq, zero_mul, TauCeti.Probability.logNormalMeasure_zero_var,
    Real.exp_log hα₀]

/-- Zero-heterogeneity limit ($\sigma = 0$): for $\beta_0 > 1$, `pathwayBetaLaw β₀ 0` reduces to
the Dirac mass at $\beta_0$. -/
@[simp]
theorem pathwayBetaLaw_zero {β₀ : ℝ} (hβ₀ : 1 < β₀) :
    pathwayBetaLaw β₀ 0 = Measure.dirac β₀ := by
  rw [pathwayBetaLaw_def, sq, zero_mul, TauCeti.Probability.logNormalMeasure_zero_var,
    Measure.map_dirac' (measurable_const_add 1), Real.exp_log (sub_pos.mpr hβ₀), add_sub_cancel]

/-- Mean of the edge timescale law: for $\alpha_0 > 0$,
$\mathbb{E}[\alpha] = \alpha_0 \exp(\sigma^2 / 2)$. -/
theorem integral_id_pathwayAlphaLaw {α₀ : ℝ} (hα₀ : 0 < α₀) (σ : ℝ≥0) :
    ∫ α, α ∂pathwayAlphaLaw α₀ σ = α₀ * Real.exp ((σ : ℝ) ^ 2 / 2) := by
  rw [pathwayAlphaLaw_def, TauCeti.Probability.integral_id_logNormalMeasure, Real.exp_add,
    Real.exp_log hα₀, NNReal.coe_pow]

/-- Post-transient temporal mean $(t_{\mathrm{end}} - t_{\mathrm{start}})^{-1}
\int_{t_{\mathrm{start}}}^{t_{\mathrm{end}}} v(t)\,\mathrm{d}t$ over
$[t_{\mathrm{start}}, t_{\mathrm{end}}]$. -/
def pathwayTimeAverage (tStart tEnd : ℝ) (v : ℝ → ℝ) : ℝ :=
  (tEnd - tStart)⁻¹ * ∫ t in tStart..tEnd, v t

/-- Definitional unfolding of `pathwayTimeAverage`. -/
theorem pathwayTimeAverage_def (tStart tEnd : ℝ) (v : ℝ → ℝ) :
    pathwayTimeAverage tStart tEnd v = (tEnd - tStart)⁻¹ * ∫ t in tStart..tEnd, v t := by
  rfl

/-- Velocity Integral Square Error (VISE) measuring temporal squared deviations of $v(t)$ from its
time-averaged mean over $[t_{\mathrm{start}}, t_{\mathrm{end}}]$. -/
def velocityISE (tStart tEnd : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ t in tStart..tEnd, (v t - pathwayTimeAverage tStart tEnd v) ^ 2

/-- Definitional unfolding of `velocityISE`. -/
theorem velocityISE_def (tStart tEnd : ℝ) (v : ℝ → ℝ) :
    velocityISE tStart tEnd v =
      ∫ t in tStart..tEnd, (v t - pathwayTimeAverage tStart tEnd v) ^ 2 := by
  rfl

/-- Residual Integral Square Error (RISE) integrating the squared global shape residual $R(t)^2$
over $[t_{\mathrm{start}}, t_{\mathrm{end}}]$. -/
def residualISE (tStart tEnd : ℝ) (R : ℝ → ℝ) : ℝ :=
  ∫ t in tStart..tEnd, (R t) ^ 2

/-- Definitional unfolding of `residualISE`. -/
theorem residualISE_def (tStart tEnd : ℝ) (R : ℝ → ℝ) :
    residualISE tStart tEnd R = ∫ t in tStart..tEnd, (R t) ^ 2 := by
  rfl

/-- Over a nondegenerate window $t_{\mathrm{start}} < t_{\mathrm{end}}$, the time average of a
constant function $c$ equals $c$. -/
@[simp]
theorem pathwayTimeAverage_const {tStart tEnd : ℝ} (ht : tStart < tEnd) (c : ℝ) :
    pathwayTimeAverage tStart tEnd (fun _ ↦ c) = c := by
  have hpos : (tEnd - tStart) ≠ 0 := (sub_pos.mpr ht).ne'
  rw [pathwayTimeAverage_def, intervalIntegral.integral_const, smul_eq_mul,
    inv_mul_cancel_left₀ hpos]

/-- `velocityISE` is nonnegative whenever $t_{\mathrm{start}} \le t_{\mathrm{end}}$. -/
theorem velocityISE_nonneg {tStart tEnd : ℝ} (ht : tStart ≤ tEnd) (v : ℝ → ℝ) :
    0 ≤ velocityISE tStart tEnd v :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _

/-- `residualISE` is nonnegative whenever $t_{\mathrm{start}} \le t_{\mathrm{end}}$. -/
theorem residualISE_nonneg {tStart tEnd : ℝ} (ht : tStart ≤ tEnd) (R : ℝ → ℝ) :
    0 ≤ residualISE tStart tEnd R :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _

/-- Variance identity for `velocityISE` over $t_{\mathrm{start}} < t_{\mathrm{end}}$:
$\mathrm{VISE}(v) = \int_{t_{\mathrm{start}}}^{t_{\mathrm{end}}} v(t)^2\,\mathrm{d}t -
(t_{\mathrm{end}} - t_{\mathrm{start}})\,\bar{v}^2$. -/
theorem velocityISE_eq_sub {tStart tEnd : ℝ} (ht : tStart < tEnd) {v : ℝ → ℝ}
    (hv : IntervalIntegrable v volume tStart tEnd)
    (hv2 : IntervalIntegrable (fun t ↦ (v t) ^ 2) volume tStart tEnd) :
    velocityISE tStart tEnd v =
      (∫ t in tStart..tEnd, (v t) ^ 2) -
        (tEnd - tStart) * (pathwayTimeAverage tStart tEnd v) ^ 2 := by
  let μ : ℝ := pathwayTimeAverage tStart tEnd v
  have hlen : tEnd - tStart ≠ 0 := (sub_pos.mpr ht).ne'
  have hint_v : ∫ t in tStart..tEnd, v t = (tEnd - tStart) * μ := by
    dsimp [μ]
    rw [pathwayTimeAverage_def, mul_inv_cancel_left₀ hlen]
  have hexpand : (fun t ↦ (v t - μ) ^ 2) =
      fun t ↦ ((v t) ^ 2 - 2 * μ * v t) + μ ^ 2 := by
    ext t
    ring
  change (∫ t in tStart..tEnd, (v t - μ) ^ 2) =
    (∫ t in tStart..tEnd, (v t) ^ 2) - (tEnd - tStart) * μ ^ 2
  rw [hexpand,
    intervalIntegral.integral_add (hv2.sub (hv.const_mul (2 * μ))) intervalIntegrable_const,
    intervalIntegral.integral_sub hv2 (hv.const_mul (2 * μ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hint_v]
  ring

/-- For a continuous residual trajectory $R$ on $[t_{\mathrm{start}}, t_{\mathrm{end}}]$ with
$t_{\mathrm{start}} < t_{\mathrm{end}}$, `residualISE` vanishes if and only if $R(t) = 0$ at every
point of $[t_{\mathrm{start}}, t_{\mathrm{end}}]$. -/
theorem residualISE_eq_zero_iff_of_continuousOn {tStart tEnd : ℝ} (ht : tStart < tEnd)
    {R : ℝ → ℝ} (hR : ContinuousOn R (Icc tStart tEnd)) :
    residualISE tStart tEnd R = 0 ↔ ∀ t ∈ Icc tStart tEnd, R t = 0 := by
  constructor
  · intro hI
    have hR2 : ContinuousOn (fun t ↦ (R t) ^ 2) (Icc tStart tEnd) := hR.pow 2
    have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) (hR2.intervalIntegrable_of_Icc ht.le)).mp hI
    have heqOn : EqOn (fun t ↦ (R t) ^ 2) 0 (Icc tStart tEnd) := by
      refine EqOn.of_subset_closure (fun t ht_oo ↦ ?_) hR2 continuousOn_const
        Ioo_subset_Icc_self (closure_Ioo ht.ne).ge
      have hopen := Measure.eqOn_open_of_ae_eq
        (ae_restrict_of_ae_restrict_of_subset
          (fun s hs ↦ Or.inl (Ioo_subset_Ioc_self hs)) hae)
        isOpen_Ioo (hR2.mono Ioo_subset_Icc_self) continuousOn_const ht_oo
      simpa using hopen
    exact fun t ht_cc ↦ sq_eq_zero_iff.mp (heqOn ht_cc)
  · intro hzero
    rw [residualISE_def]
    have heq : EqOn (fun t ↦ (R t) ^ 2) 0 (uIcc tStart tEnd) := by
      rw [uIcc_of_le ht.le]
      intro t ht_cc
      simp [hzero t ht_cc]
    rw [intervalIntegral.integral_congr heq]
    simp

/-- For a continuous velocity profile $v$ on $[t_{\mathrm{start}}, t_{\mathrm{end}}]$ with
$t_{\mathrm{start}} < t_{\mathrm{end}}$, `velocityISE` vanishes if and only if $v$ equals
`pathwayTimeAverage tStart tEnd v` on $[t_{\mathrm{start}}, t_{\mathrm{end}}]$. -/
theorem velocityISE_eq_zero_iff_of_continuousOn {tStart tEnd : ℝ} (ht : tStart < tEnd)
    {v : ℝ → ℝ} (hv : ContinuousOn v (Icc tStart tEnd)) :
    velocityISE tStart tEnd v = 0 ↔
      ∀ t ∈ Icc tStart tEnd, v t = pathwayTimeAverage tStart tEnd v := by
  have hcont : ContinuousOn (fun t ↦ v t - pathwayTimeAverage tStart tEnd v)
      (Icc tStart tEnd) := hv.sub continuousOn_const
  have hiff := residualISE_eq_zero_iff_of_continuousOn ht hcont
  simpa only [velocityISE_def, residualISE_def, sub_eq_zero] using hiff

/-- Bottleneck collapse of fast rescaled steps: when a nonempty set $S$ of slow bottleneck edges
satisfies $c_k \le \varepsilon$ and every remaining edge $k \notin S$ satisfies $c_k \ge M > 0$,
the total rescaled length of all non-bottleneck edges is at most
$(|S^c| \, \varepsilon) / (|S| \, M)$. -/
theorem rescaledStep_sum_fast_le {N : ℕ} {c : Fin N → ℝ} (hc : ∀ k, 0 < c k)
    {S : Finset (Fin N)} (hS : S.Nonempty) {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hslow : ∀ k ∈ S, c k ≤ ε) (hfast : ∀ k ∉ S, M ≤ c k) :
    ∑ k ∈ Sᶜ, rescaledStep c k ≤ ((Sᶜ.card : ℝ) * ε) / ((S.card : ℝ) * M) := by
  have hS_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  obtain ⟨k₀, _⟩ := hS
  have hsum_slow : (S.card : ℝ) * ε⁻¹ ≤ ∑ k : Fin N, (c k)⁻¹ := by
    calc
      (S.card : ℝ) * ε⁻¹ = ∑ _ ∈ S, ε⁻¹ := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, (c k)⁻¹ := Finset.sum_le_sum fun k hk ↦ inv_anti₀ (hc k) (hslow k hk)
      _ ≤ ∑ k : Fin N, (c k)⁻¹ :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦ inv_nonneg.mpr (hc k).le
  have hmean_le : meanNormalizedSpeed c ≤ ε / (S.card : ℝ) := by
    have hlow_pos : 0 < (S.card : ℝ) * ε⁻¹ := mul_pos hS_pos (inv_pos.mpr hε)
    calc
      meanNormalizedSpeed c = (∑ k : Fin N, (c k)⁻¹)⁻¹ := by rw [meanNormalizedSpeed_def]
      _ ≤ ((S.card : ℝ) * ε⁻¹)⁻¹ := inv_anti₀ hlow_pos hsum_slow
      _ = ε / (S.card : ℝ) := by
        rw [mul_inv, inv_inv, div_eq_inv_mul]
  have hstep_le : ∀ k ∈ Sᶜ, rescaledStep c k ≤ ε / ((S.card : ℝ) * M) := by
    intro k hk
    have hk_not : k ∉ S := Finset.mem_compl.mp hk
    have hinv_le : (c k)⁻¹ ≤ M⁻¹ := inv_anti₀ hM (hfast k hk_not)
    calc
      rescaledStep c k = meanNormalizedSpeed c * (c k)⁻¹ := by
        rw [rescaledStep_def, div_eq_mul_inv]
      _ ≤ (ε / (S.card : ℝ)) * M⁻¹ :=
        mul_le_mul hmean_le hinv_le (inv_nonneg.mpr (hc k).le) (div_nonneg hε.le hS_pos.le)
      _ = ε / ((S.card : ℝ) * M) := by ring
  calc
    ∑ k ∈ Sᶜ, rescaledStep c k ≤ ∑ _ ∈ Sᶜ, (ε / ((S.card : ℝ) * M)) :=
      Finset.sum_le_sum hstep_le
    _ = ((Sᶜ.card : ℝ) * ε) / ((S.card : ℝ) * M) := by
      simp [nsmul_eq_mul, mul_div_assoc]

/-- Bottleneck dominance of slow rescaled steps: under the hypotheses of
`rescaledStep_sum_fast_le`, the slow bottleneck edges $S$ absorb at least
$1 - (|S^c| \, \varepsilon) / (|S| \, M)$ of the unit rescaled pathway length. -/
theorem rescaledStep_sum_slow_ge {N : ℕ} {c : Fin N → ℝ} (hc : ∀ k, 0 < c k)
    {S : Finset (Fin N)} (hS : S.Nonempty) {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hslow : ∀ k ∈ S, c k ≤ ε) (hfast : ∀ k ∉ S, M ≤ c k) :
    1 - ((Sᶜ.card : ℝ) * ε) / ((S.card : ℝ) * M) ≤ ∑ k ∈ S, rescaledStep c k := by
  have hfast_le := rescaledStep_sum_fast_le hc hS hε hM hslow hfast
  obtain ⟨k₀, _⟩ := hS
  have hpart : (∑ k ∈ S, rescaledStep c k) + (∑ k ∈ Sᶜ, rescaledStep c k) = 1 := by
    rw [Finset.sum_add_sum_compl, sum_rescaledStep k₀.pos hc]
  linarith

/-- Asymptotic fast-cluster coarsening: along any family of positive speed profiles where a fixed
nonempty bottleneck set $S$ has speeds $\le \varepsilon_n$, non-bottleneck edges have speeds
$\ge M_n$, and $\varepsilon_n / M_n \to 0$, the total rescaled coordinate length of all
non-bottleneck edges converges to $0$. -/
theorem tendsto_rescaledStep_sum_fast_zero {ι : Type*} {l : Filter ι} {N : ℕ}
    {c : ι → Fin N → ℝ} (hc : ∀ n k, 0 < c n k) {S : Finset (Fin N)} (hS : S.Nonempty)
    {ε M : ι → ℝ} (hε : ∀ n, 0 < ε n) (hM : ∀ n, 0 < M n)
    (hslow : ∀ n, ∀ k ∈ S, c n k ≤ ε n) (hfast : ∀ n, ∀ k ∉ S, M n ≤ c n k)
    (hlim : Tendsto (fun n ↦ ε n / M n) l (𝓝 0)) :
    Tendsto (fun n ↦ ∑ k ∈ Sᶜ, rescaledStep (c n) k) l (𝓝 0) := by
  have hupper : Tendsto
      (fun n ↦ ((Sᶜ.card : ℝ) / (S.card : ℝ)) * (ε n / M n)) l (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul ((Sᶜ.card : ℝ) / (S.card : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ Finset.sum_nonneg fun k _ ↦ (rescaledStep_pos (hc n) k).le) (fun n ↦ ?_)
  have hle := rescaledStep_sum_fast_le (hc n) hS (hε n) (hM n) (hslow n) (hfast n)
  have hrew : ((Sᶜ.card : ℝ) * ε n) / ((S.card : ℝ) * M n) =
      ((Sᶜ.card : ℝ) / (S.card : ℝ)) * (ε n / M n) := by ring
  exact hrew ▸ hle

/-- Asymptotic bottleneck concentration: under the hypotheses of
`tendsto_rescaledStep_sum_fast_zero`, the total rescaled coordinate length of the slow bottleneck
edges $S$ converges to $1$. -/
theorem tendsto_rescaledStep_sum_slow_one {ι : Type*} {l : Filter ι} {N : ℕ}
    {c : ι → Fin N → ℝ} (hc : ∀ n k, 0 < c n k) {S : Finset (Fin N)} (hS : S.Nonempty)
    {ε M : ι → ℝ} (hε : ∀ n, 0 < ε n) (hM : ∀ n, 0 < M n)
    (hslow : ∀ n, ∀ k ∈ S, c n k ≤ ε n) (hfast : ∀ n, ∀ k ∉ S, M n ≤ c n k)
    (hlim : Tendsto (fun n ↦ ε n / M n) l (𝓝 0)) :
    Tendsto (fun n ↦ ∑ k ∈ S, rescaledStep (c n) k) l (𝓝 1) := by
  have hfast_lim := tendsto_rescaledStep_sum_fast_zero hc hS hε hM hslow hfast hlim
  obtain ⟨k₀, _⟩ := hS
  have heq : (fun n ↦ ∑ k ∈ S, rescaledStep (c n) k) =
      fun n ↦ 1 - ∑ k ∈ Sᶜ, rescaledStep (c n) k := by
    ext n
    have hpart : (∑ k ∈ S, rescaledStep (c n) k) + (∑ k ∈ Sᶜ, rescaledStep (c n) k) = 1 := by
      rw [Finset.sum_add_sum_compl, sum_rescaledStep k₀.pos (hc n)]
    linarith
  rw [heq]
  simpa only [sub_zero] using tendsto_const_nhds.sub hfast_lim

end Papers.arxiv_2604_15716

end

end
