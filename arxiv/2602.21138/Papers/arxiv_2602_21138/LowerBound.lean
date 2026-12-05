module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Fountoulakis, David Martínez-Rubio,
   "Complexity of Classical Acceleration for $\ell_1$-Regularized PageRank",
   arXiv:2602.21138 (v2), https://arxiv.org/abs/2602.21138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Defs
public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2602_21138.FistaRate
public import Papers.arxiv_2602_21138.Objective
public import Papers.arxiv_2602_21138.WorkBound

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# FISTA Lower Bound vs. ISTA Upper Bound on Seed-at-Leaf Star Graphs

This module formalizes under standard Lean axioms the lower bound showing that standard cold-start
FISTA can incur degree-weighted work linear in the graph size while ISTA stays independent of the
graph size on the same $\ell_1$-regularized personalized PageRank (RPPR) instance:

1. **RPPR ISTA iterates, support containment, and linear rate**: `rpprIstaX` agrees with
   `TauCeti.proxGradIter`, is coordinatewise monotone and bounded by `rpprOpt`, satisfies
   `supportFinset (rpprIstaX G α ρ s k) ⊆ rpprOptSupp G α ρ s`, incurs total work
   `≤ 2 * N * G.vol (rpprOptSupp G α ρ s)`, and converges linearly at rate `(1 - α) ^ k / 2`.
2. **Seed-at-leaf star breakpoint (Lemma D.1)**: on `SimpleGraph.starGraph w` with `m + 1`
   vertices and seed at leaf `v ≠ w`, for `ρ ∈ [starLeafBreakpoint α m, 1)` the unique minimizer
   has support `{v}`, vertex boundary `{w}` of volume `m`, and center KKT slack vanishing at
   `ρ = starLeafBreakpoint α m`.
3. **Center activation criterion (Lemma D.2)**: at `ρ = starLeafBreakpoint α m`, for any `y`
   supported on `{v, w}`, `x^+_w ≠ 0 ↔ |u(y)_w| > α ρ₀ √m ↔ |y_w √m + y_v| > x*_v`.
4. **FISTA overshoot and activation at `k = 2` (Lemma D.3)**: cold-start FISTA stays supported on
   `{v}` for `k = 0, 1, 2`, satisfies `y_{2,v} - x*_v = ((1 - α) β² / 2) x*_v > 0`, and activates
   `w` strictly positively at `x_3` and `y_3`.
5. **FISTA vs. ISTA separation (Proposition D.4 & Section 4.4)**: for `m ≥ 2` and
   `0 < ε ≤ lowerBoundEps0 α`, reaching `F_{ρ₀}(x_N) - F_{ρ₀}(x*) ≤ ε` forces `4 ≤ N` and
   `2 * m ≤ rpprFistaTotalWork`, while ISTA reaches `ε` with work
   `≤ 6 * (1 / α * Real.log (1 / ε))`, independent of `m`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2602.21138v2, lines 516–523 and
1457–1938): , ,
, , ,
and .

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Matrix Set
open scoped NNReal

namespace Papers.arxiv_2602_21138

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. RPPR ISTA Iterates, Support Containment, and Linear Convergence -/

section RpprIsta

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cold-start ISTA iterates `x_k` for `rpprObj G α ρ s` with unit step size (`x_0 = 0`). -/
noncomputable def rpprIstaX (α ρ : ℝ) (s : EuclideanSpace ℝ V) : ℕ → EuclideanSpace ℝ V
  | 0 => 0
  | k + 1 => rpprProxGrad G α ρ s (rpprIstaX α ρ s k)

/-- Cold-start initialization `rpprIstaX G α ρ s 0 = 0`. -/
@[simp, grind =]
theorem rpprIstaX_zero (α ρ : ℝ) (s : EuclideanSpace ℝ V) : rpprIstaX G α ρ s 0 = 0 := by rfl

/-- Proximal-gradient recurrence `rpprIstaX G α ρ s (k + 1) = rpprProxGrad ...`. -/
@[simp, grind =]
theorem rpprIstaX_succ (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprIstaX G α ρ s (k + 1) = rpprProxGrad G α ρ s (rpprIstaX G α ρ s k) := by rfl

/-- Definitional expansion of `rpprIstaX`. -/
theorem rpprIstaX_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprIstaX G α ρ s k =
      Nat.casesOn k 0 (fun m ↦ rpprProxGrad G α ρ s (rpprIstaX G α ρ s m)) := by
  cases k <;> rfl

/-- Identification of `rpprIstaX` with `TauCeti.proxGradIter` at unit step size `1`. -/
theorem rpprIstaX_eq_proxGradIter {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprIstaX G α ρ s k =
      TauCeti.proxGradIter (pagerankGrad G α s) (pagerankErealReg G α ρ) (Real.toNNReal 1) 0 k := by
  induction k with
  | zero => simp [TauCeti.proxGradIter_zero]
  | succ k ih =>
    rw [rpprIstaX_succ, TauCeti.proxGradIter_succ, ih, proxGradStep_pagerank G zero_lt_one hα hρ,
      one_mul, ← rpprProxGrad_def]

/-- Degree-weighted work of iteration `k` of RPPR cold-start ISTA. -/
noncomputable def rpprIstaIterWork (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) : ℕ :=
  iterWork G (rpprIstaX G α ρ s k) (rpprIstaX G α ρ s (k + 1))

/-- Definitional expansion of `rpprIstaIterWork`. -/
theorem rpprIstaIterWork_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprIstaIterWork G α ρ s k =
      iterWork G (rpprIstaX G α ρ s k) (rpprIstaX G α ρ s (k + 1)) := by rfl

/-- Total degree-weighted work over `N` iterations of RPPR cold-start ISTA. -/
noncomputable def rpprIstaTotalWork (α ρ : ℝ) (s : EuclideanSpace ℝ V) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, rpprIstaIterWork G α ρ s k

/-- Definitional expansion of `rpprIstaTotalWork`. -/
theorem rpprIstaTotalWork_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) (N : ℕ) :
    rpprIstaTotalWork G α ρ s N = ∑ k ∈ Finset.range N, rpprIstaIterWork G α ρ s k := by rfl

/-- Zero iterations of ISTA incur zero total work. -/
@[simp]
theorem rpprIstaTotalWork_zero (α ρ : ℝ) (s : EuclideanSpace ℝ V) :
    rpprIstaTotalWork G α ρ s 0 = 0 := by simp [rpprIstaTotalWork_def]

/-- Successor recurrence for `rpprIstaTotalWork`. -/
theorem rpprIstaTotalWork_succ (α ρ : ℝ) (s : EuclideanSpace ℝ V) (N : ℕ) :
    rpprIstaTotalWork G α ρ s (N + 1) =
      rpprIstaTotalWork G α ρ s N + rpprIstaIterWork G α ρ s N := by
  simp [rpprIstaTotalWork_def, Finset.sum_range_succ]

private lemma rpprProxGrad_zero_nonneg {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) (i : V) :
    0 ≤ rpprProxGrad G α ρ s 0 i := by
  rw [rpprProxGrad_apply, pagerankGrad_apply]
  have hmv : (pagerankMatrix G α *ᵥ (0 : EuclideanSpace ℝ V).ofLp) i = 0 := by
    simp [Matrix.mulVec]
  rw [show (0 : EuclideanSpace ℝ V) i = 0 from rfl, hmv, zero_sub, zero_sub, neg_neg,
    softThreshold_def]
  have hlam : 0 ≤ α * ρ * Real.sqrt (G.degree i) := by positivity
  have hrhs : 0 ≤ pagerankRhs G α s i := pagerankRhs_nonneg G hα hs i
  rw [max_eq_right (by linarith : -pagerankRhs G α s i - α * ρ * Real.sqrt (G.degree i) ≤ 0),
    sub_zero]
  exact le_max_right _ 0

/-- Coordinatewise monotonicity of RPPR cold-start ISTA iterates. -/
theorem rpprIstaX_mono {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) (k : ℕ) (i : V) :
    rpprIstaX G α ρ s k i ≤ rpprIstaX G α ρ s (k + 1) i := by
  induction k generalizing i with
  | zero =>
    rw [rpprIstaX_zero, rpprIstaX_succ, rpprIstaX_zero]
    exact rpprProxGrad_zero_nonneg G hα0 hρ hs i
  | succ k ih =>
    rw [rpprIstaX_succ, rpprIstaX_succ]
    exact rpprProxGrad_mono G hα1 s _ _ ih i

/-- Nonnegativity of RPPR cold-start ISTA iterates. -/
theorem rpprIstaX_nonneg {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) (k : ℕ) (i : V) :
    0 ≤ rpprIstaX G α ρ s k i := by
  induction k with
  | zero => simp
  | succ k ih => exact ih.trans (rpprIstaX_mono G hα0 hα1 hρ hs k i)

/-- Every RPPR cold-start ISTA iterate is bounded coordinatewise by the unique minimizer. -/
theorem rpprIstaX_le_rpprOpt {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) (k : ℕ) (i : V) :
    rpprIstaX G α ρ s k i ≤ rpprOpt G α ρ s i := by
  induction k generalizing i with
  | zero => rw [rpprIstaX_zero]; exact rpprOpt_nonneg G hα0 hα1 hρ hs i
  | succ k ih =>
    rw [rpprIstaX_succ, ← rpprProxGrad_rpprOpt G hα0 hα1 hρ s]
    exact rpprProxGrad_mono G hα1 s _ _ ih i

/-- Support containment of RPPR cold-start ISTA iterates inside `rpprOptSupp`. -/
theorem supportFinset_rpprIstaX_subset_rpprOptSupp {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : 0 ≤ ρ) {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) (k : ℕ) :
    supportFinset (rpprIstaX G α ρ s k) ⊆ rpprOptSupp G α ρ s := fun i hi ↦ by
  rw [mem_supportFinset_iff] at hi
  rw [mem_rpprOptSupp_iff]
  exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (rpprIstaX_nonneg G hα0.le hα1 hρ hs k i) hi.symm)
    (rpprIstaX_le_rpprOpt G hα0 hα1 hρ hs k i))

/-- Total degree-weighted work bound for `N` iterations of RPPR cold-start ISTA. -/
theorem rpprIstaTotalWork_le {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) (N : ℕ) :
    rpprIstaTotalWork G α ρ s N ≤ 2 * N * G.vol (rpprOptSupp G α ρ s) := by
  rw [rpprIstaTotalWork_def]
  calc ∑ k ∈ Finset.range N, rpprIstaIterWork G α ρ s k
      ≤ ∑ _k ∈ Finset.range N, (2 * G.vol (rpprOptSupp G α ρ s)) := Finset.sum_le_sum fun k _ ↦ by
        rw [rpprIstaIterWork_def, iterWork_def]
        have h1 := G.vol_mono (supportFinset_rpprIstaX_subset_rpprOptSupp G hα0 hα1 hρ hs k)
        have h2 := G.vol_mono (supportFinset_rpprIstaX_subset_rpprOptSupp G hα0 hα1 hρ hs (k + 1))
        omega
    _ = 2 * N * G.vol (rpprOptSupp G α ρ s) := by simp [Finset.sum_const]; ring

/-- Linear objective convergence rate for RPPR cold-start ISTA with seed `seedVec v`. -/
theorem rppr_ista_rate_succ {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {v : V} (hv : 0 < G.degree v) (k : ℕ) :
    rpprObj G α ρ (seedVec v) (rpprIstaX G α ρ (seedVec v) (k + 1)) -
        rpprObj G α ρ (seedVec v) (rpprOpt G α ρ (seedVec v)) ≤
      (1 - α) ^ k / 2 := by
  let s := seedVec v
  let xStar := rpprOpt G α ρ s
  have hmin : ∀ y : EuclideanSpace ℝ V, pagerankErealReg G α ρ y ≠ ⊤ →
      TauCeti.compositeObj (pagerankSmooth G α s) (pagerankErealReg G α ρ) xStar ≤
        TauCeti.compositeObj (pagerankSmooth G α s) (pagerankErealReg G α ρ) y := fun y _ ↦ by
    rw [compositeObj_pagerankSmooth_pagerankErealReg]
    exact isMinOn_iff.1 (isMinOn_rpprOpt G hα0 hα1 hρ s) y (Set.mem_univ y)
  have hrate := TauCeti.compositeObj_proxGradIter_succ_sub_le
    (f := pagerankSmooth G α s) (g := pagerankGrad G α s) (ψ := pagerankErealReg G α ρ)
    (γ := Real.toNNReal 1) (L := 1) (μ := α)
    (isProper_pagerankErealReg G α ρ) (lowerSemicontinuous_pagerankErealReg G α ρ)
    (convex_epigraph_pagerankErealReg G hα0.le hρ) (Real.toNNReal_pos.mpr zero_lt_one)
    (fun x y ↦ (hasLipschitzGrad_pagerankSmooth G hα0.le hα1 s).apply_le_add_inner_add_div_norm_sq
      x y)
    (fun x z ↦ (strongConvexOn_pagerankSmooth G hα1 s).add_inner_add_half_le_of_hasFDerivAt
      (hasFDerivAt_pagerankSmooth G α s x) z)
    hα0 (by simp [hα1]) (by simp) (by simp [pagerankErealReg_def]) hmin 0 k
  rw [← rpprIstaX_eq_proxGradIter G hα0.le hρ s (k + 1),
    compositeObj_pagerankSmooth_pagerankErealReg] at hrate
  simp only [Real.coe_toNNReal 1 zero_le_one, one_mul, mul_one, zero_sub, norm_neg] at hrate
  have hsq : ‖xStar‖ ^ 2 ≤ 1 := by
    nlinarith [norm_rpprOpt_le_one G hα0 hα1 hρ hv, norm_nonneg xStar]
  have hpow : 0 ≤ (1 - α) ^ k / 2 := div_nonneg (pow_nonneg (sub_nonneg.mpr hα1) k) zero_le_two
  nlinarith

end RpprIsta

/-! ### 2. Seed-at-Leaf Star Graph Breakpoint (Lemma D.1) -/

section StarLeafBreakpoint

/-- Critical regularization breakpoint `ρ₀ = (1 - α) / (m (1 + α) + (1 - α))` for a star graph
with `m` leaves and seed at a leaf. -/
def starLeafBreakpoint (α : ℝ) (m : ℕ) : ℝ :=
  (1 - α) / ((m : ℝ) * (1 + α) + (1 - α))

/-- Definitional expansion of `starLeafBreakpoint`. -/
theorem starLeafBreakpoint_def (α : ℝ) (m : ℕ) :
    starLeafBreakpoint α m = (1 - α) / ((m : ℝ) * (1 + α) + (1 - α)) := by rfl

/-- Positivity of `starLeafBreakpoint α m` for `1 ≤ m` and `0 < α < 1`. -/
theorem starLeafBreakpoint_pos {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < starLeafBreakpoint α m := by
  rw [starLeafBreakpoint_def]
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1p : 0 < 1 + α := by linarith
  positivity

/-- Upper bound `starLeafBreakpoint α m < 1` for `1 ≤ m` and `0 < α < 1`. -/
theorem starLeafBreakpoint_lt_one {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    starLeafBreakpoint α m < 1 := by
  rw [starLeafBreakpoint_def]
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden : 0 < (m : ℝ) * (1 + α) + (1 - α) := by nlinarith
  rw [div_lt_one hden]; nlinarith

/-- For `1 ≤ m` and `0 < α < 1`, `starLeafBreakpoint α m ∈ [starLeafBreakpoint α m, 1)`. -/
theorem starLeafBreakpoint_mem_Ico {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    starLeafBreakpoint α m ∈ Set.Ico (starLeafBreakpoint α m) 1 :=
  ⟨le_rfl, starLeafBreakpoint_lt_one hm hα0 hα1⟩

private lemma mulVec_smul_seedVec (G : SimpleGraph V) [DecidableRel G.Adj] (α r : ℝ) (v i : V) :
    (pagerankMatrix G α *ᵥ (r • seedVec v).ofLp) i = pagerankMatrix G α i v * r := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single v]
  · simp [seedVec_apply_self]
  · intro j hj; simp [seedVec_apply_of_ne hj]

private lemma degree_starGraph_center_eq {m : ℕ} (hcard : Fintype.card V = m + 1) (w : V) :
    (SimpleGraph.starGraph w).degree w = m := by
  rw [SimpleGraph.degree_starGraph_center, hcard, Nat.add_sub_cancel]

private lemma pagerankGrad_starLeaf_seed (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (ρ : ℝ) :
    pagerankGrad (SimpleGraph.starGraph w) α (seedVec v)
        (((2 * α * (1 - ρ)) / (1 + α)) • seedVec v) v =
      -α * ρ * Real.sqrt ((SimpleGraph.starGraph w).degree v) := by
  have hdeg_v : (SimpleGraph.starGraph w).degree v = 1 :=
    SimpleGraph.degree_starGraph_of_ne_center hv
  have hα_ne : 1 + α ≠ 0 := by linarith
  rw [pagerankGrad_apply, mulVec_smul_seedVec,
    pagerankMatrix_apply_self_of_degree_pos _ α (by omega : 0 < (SimpleGraph.starGraph w).degree v),
    pagerankRhs_apply, seedVec_apply_self, hdeg_v]
  simp only [Nat.cast_one, Real.sqrt_one, mul_one]; field_simp; ring

private lemma pagerankGrad_starLeaf_center {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (ρ : ℝ) :
    pagerankGrad (SimpleGraph.starGraph w) α (seedVec v)
        (((2 * α * (1 - ρ)) / (1 + α)) • seedVec v) w =
      -(α * (1 - α) * (1 - ρ)) / ((1 + α) * Real.sqrt (m : ℝ)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdeg_w : (SimpleGraph.starGraph w).degree w = m := degree_starGraph_center_eq hcard w
  have hdeg_v : (SimpleGraph.starGraph w).degree v = 1 :=
    SimpleGraph.degree_starGraph_of_ne_center hv
  have hadj : (SimpleGraph.starGraph w).Adj w v :=
    SimpleGraph.starGraph_adj.mpr ⟨hv.symm, Or.inl rfl⟩
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hα_ne : 1 + α ≠ 0 := by linarith
  rw [pagerankGrad_apply, mulVec_smul_seedVec, pagerankMatrix_apply_of_adj _ α hadj,
    pagerankRhs_apply, seedVec_apply_of_ne hv.symm, hdeg_w, hdeg_v]
  simp only [Nat.cast_one, mul_one, mul_zero, sub_zero]; field_simp

private lemma pagerankGrad_starLeaf_other (w v : V) (hv : v ≠ w) (α ρ : ℝ)
    {u : V} (huw : u ≠ w) (huv : u ≠ v) :
    pagerankGrad (SimpleGraph.starGraph w) α (seedVec v)
        (((2 * α * (1 - ρ)) / (1 + α)) • seedVec v) u = 0 := by
  have hnotadj : ¬ (SimpleGraph.starGraph w).Adj u v := by rw [SimpleGraph.starGraph_adj]; tauto
  rw [pagerankGrad_apply, mulVec_smul_seedVec,
    pagerankMatrix_apply_of_ne_not_adj _ α huv hnotadj, pagerankRhs_apply, seedVec_apply_of_ne huv]
  simp

/-- Explicit formula for the unique minimizer on `SimpleGraph.starGraph w` with seed at leaf
`v ≠ w` for `0 < α < 1` and `ρ ∈ [starLeafBreakpoint α m, 1)`. -/
theorem rpprOpt_starGraph_leafSeed {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : ρ ∈ Set.Ico (starLeafBreakpoint α m) 1) :
    rpprOpt (SimpleGraph.starGraph w) α ρ (seedVec v) =
      ((2 * α * (1 - ρ)) / (1 + α)) • seedVec v := by
  let G := SimpleGraph.starGraph w
  let r : ℝ := (2 * α * (1 - ρ)) / (1 + α)
  let x : EuclideanSpace ℝ V := r • seedVec v
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1p : 0 < 1 + α := by linarith
  have hr_pos : 0 < r := by positivity
  have hρ0 : 0 ≤ ρ := (starLeafBreakpoint_pos hm hα0 hα1).le.trans hρ.1
  have hx_nonneg : ∀ i : V, 0 ≤ x i := fun i ↦ by
    change 0 ≤ (r • seedVec v) i
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hr_pos.le (seedVec_nonneg v i)
  have hx_pos : ∀ i : V, 0 < x i →
      pagerankGrad G α (seedVec v) x i = -α * ρ * Real.sqrt (G.degree i) := fun i hi ↦ by
    have hiv : i = v := by
      by_contra hne
      have hx0 : x i = 0 := by simp [x, seedVec_apply_of_ne hne]
      linarith
    subst hiv; exact pagerankGrad_starLeaf_seed w i hv hα0 ρ
  have hx_zero : ∀ i : V, x i = 0 →
      -α * ρ * Real.sqrt (G.degree i) ≤ pagerankGrad G α (seedVec v) x i ∧
        pagerankGrad G α (seedVec v) x i ≤ 0 := fun i hi ↦ by
    have hiv : i ≠ v := fun heq ↦ by
      subst heq; have hxv : x i = r := by simp [x, seedVec_apply_self]
      linarith
    by_cases hiw : i = w
    · subst hiw
      rw [pagerankGrad_starLeaf_center hm hcard i v hv hα0 ρ, degree_starGraph_center_eq hcard i]
      refine ⟨?_, by rw [neg_div, neg_nonpos]; positivity⟩
      have hden : 0 < (m : ℝ) * (1 + α) + (1 - α) := by positivity
      have hbp : 1 - α ≤ ρ * ((m : ℝ) * (1 + α) + (1 - α)) :=
        (div_le_iff₀ hden).mp (by simpa only [starLeafBreakpoint_def] using hρ.1)
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0.le
      have hdiff : -(α * (1 - α) * (1 - ρ)) / ((1 + α) * Real.sqrt (m : ℝ)) -
          (-α * ρ * Real.sqrt (m : ℝ)) =
          (α * (ρ * ((m : ℝ) * (1 + α) + (1 - α)) - (1 - α))) /
            ((1 + α) * Real.sqrt (m : ℝ)) := by field_simp; rw [hsq]; ring
      have hnonneg : 0 ≤ (α * (ρ * ((m : ℝ) * (1 + α) + (1 - α)) - (1 - α))) /
          ((1 + α) * Real.sqrt (m : ℝ)) :=
        div_nonneg (mul_nonneg hα0.le (by linarith)) (by positivity)
      linarith
    · rw [pagerankGrad_starLeaf_other w v hv α ρ hiw hiv]
      exact ⟨by nlinarith [mul_nonneg (mul_nonneg hα0.le hρ0) (Real.sqrt_nonneg (G.degree i))],
        le_rfl⟩
  exact (eq_rpprOpt_of_kkt G hα0 hα1.le hρ0 hx_nonneg hx_pos hx_zero).symm

/-- Value of the seed-at-leaf star minimizer at the seed leaf `v`. -/
theorem rpprOpt_starGraph_leaf_seed {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : ρ ∈ Set.Ico (starLeafBreakpoint α m) 1) :
    rpprOpt (SimpleGraph.starGraph w) α ρ (seedVec v) v = (2 * α * (1 - ρ)) / (1 + α) := by
  rw [rpprOpt_starGraph_leafSeed hm hcard w v hv hα0 hα1 hρ, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, seedVec_apply_self, mul_one]

/-- Vanishing of the seed-at-leaf star minimizer off the seed leaf `v`. -/
theorem rpprOpt_starGraph_leaf_of_ne {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : ρ ∈ Set.Ico (starLeafBreakpoint α m) 1) {i : V} (hi : i ≠ v) :
    rpprOpt (SimpleGraph.starGraph w) α ρ (seedVec v) i = 0 := by
  rw [rpprOpt_starGraph_leafSeed hm hcard w v hv hα0 hα1 hρ, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, seedVec_apply_of_ne hi, mul_zero]

/-- Optimal support of the seed-at-leaf star instance is `{v}`. -/
theorem rpprOptSupp_starGraph_leaf {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : ρ ∈ Set.Ico (starLeafBreakpoint α m) 1) :
    rpprOptSupp (SimpleGraph.starGraph w) α ρ (seedVec v) = {v} := by
  ext i
  rw [mem_rpprOptSupp_iff, Finset.mem_singleton]
  by_cases hi : i = v
  · subst hi
    rw [rpprOpt_starGraph_leaf_seed hm hcard w i hv hα0 hα1 hρ]
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
    have h1p : 0 < 1 + α := by linarith
    exact iff_of_true (by positivity : 0 < (2 * α * (1 - ρ)) / (1 + α)).ne' rfl
  · rw [rpprOpt_starGraph_leaf_of_ne hm hcard w v hv hα0 hα1 hρ hi]
    exact iff_of_false (not_not.mpr rfl) hi

omit [DecidableEq V] in
/-- Vertex boundary of `{v}` in `SimpleGraph.starGraph w` is `{w}`. -/
theorem vertexBoundary_starGraph_leaf (w v : V) (hv : v ≠ w) :
    (SimpleGraph.starGraph w).vertexBoundary {v} = {w} := by
  classical
  ext u
  rw [PaperLib.SimpleGraph.mem_vertexBoundary_iff, Finset.mem_singleton]
  simp only [Finset.mem_singleton, exists_eq_left, SimpleGraph.starGraph_adj]
  constructor
  · rintro ⟨_, _, rfl | rfl⟩
    · exact absurd rfl hv
    · rfl
  · rintro rfl; exact ⟨hv.symm, hv, Or.inr rfl⟩

/-- Volume of the optimal support `{v}` on the seed-at-leaf star graph equals `1`. -/
theorem vol_rpprOptSupp_starGraph_leaf {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : ρ ∈ Set.Ico (starLeafBreakpoint α m) 1) :
    (SimpleGraph.starGraph w).vol (rpprOptSupp (SimpleGraph.starGraph w) α ρ (seedVec v)) = 1 := by
  rw [rpprOptSupp_starGraph_leaf hm hcard w v hv hα0 hα1 hρ, SimpleGraph.vol_singleton,
    SimpleGraph.degree_starGraph_of_ne_center hv]

/-- Volume of the vertex boundary `{w}` of `{v}` on `SimpleGraph.starGraph w` equals `m`. -/
theorem vol_vertexBoundary_starGraph_leaf {m : ℕ} (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) :
    (SimpleGraph.starGraph w).vol ((SimpleGraph.starGraph w).vertexBoundary {v}) = m := by
  rw [vertexBoundary_starGraph_leaf w v hv, SimpleGraph.vol_singleton,
    degree_starGraph_center_eq hcard w]

/-- Degree-normalized KKT slack at the center `w` on the seed-at-leaf star graph. -/
theorem kktSlack_starGraph_leaf_center {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : ρ ∈ Set.Ico (starLeafBreakpoint α m) 1) :
    kktSlack (SimpleGraph.starGraph w) α ρ (seedVec v) w =
      (α * ((m : ℝ) * (1 + α) + (1 - α)) / ((1 + α) * (m : ℝ))) *
        (ρ - starLeafBreakpoint α m) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1p : 0 < 1 + α := by linarith
  have hgrad := pagerankGrad_starLeaf_center hm hcard w v hv hα0 ρ
  have hgrad_nonpos : pagerankGrad (SimpleGraph.starGraph w) α (seedVec v)
      (rpprOpt (SimpleGraph.starGraph w) α ρ (seedVec v)) w ≤ 0 := by
    rw [rpprOpt_starGraph_leafSeed hm hcard w v hv hα0 hα1 hρ, hgrad, neg_div, neg_nonpos]
    positivity
  have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0.le
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hden_ne : (m : ℝ) * (1 + α) + (1 - α) ≠ 0 := by positivity
  rw [kktSlack_def, degree_starGraph_center_eq hcard w, abs_of_nonpos hgrad_nonpos,
    rpprOpt_starGraph_leafSeed hm hcard w v hv hα0 hα1 hρ, hgrad, neg_div, sub_neg_eq_add,
    starLeafBreakpoint_def]
  field_simp; rw [hsq]; ring

/-- At `ρ = starLeafBreakpoint α m`, the center KKT slack vanishes. -/
theorem kktSlack_starGraph_leaf_center_breakpoint {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card V = m + 1) (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    kktSlack (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) w = 0 := by
  rw [kktSlack_starGraph_leaf_center hm hcard w v hv hα0 hα1
    (starLeafBreakpoint_mem_Ico hm hα0 hα1), sub_self, mul_zero]

end StarLeafBreakpoint

/-! ### 3. Center Activation Criterion (Lemma D.2) -/

section ActivationCriterion

private lemma rpprOpt_starLeaf_bp_seed {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v =
      (2 * α * (m : ℝ)) / ((m : ℝ) * (1 + α) + (1 - α)) := by
  rw [rpprOpt_starGraph_leaf_seed hm hcard w v hv hα0 hα1 (starLeafBreakpoint_mem_Ico hm hα0 hα1),
    starLeafBreakpoint_def]
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1p : 0 < 1 + α := by linarith
  have hden_ne : (m : ℝ) * (1 + α) + (1 - α) ≠ 0 := by positivity
  field_simp; ring

private lemma starLeaf_threshold_eq {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    α * starLeafBreakpoint α m * Real.sqrt (m : ℝ) =
      ((1 - α) / (2 * Real.sqrt (m : ℝ))) *
        rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v := by
  rw [rpprOpt_starLeaf_bp_seed hm hcard w v hv hα0 hα1, starLeafBreakpoint_def]
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1p : 0 < 1 + α := by linarith
  have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0.le
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hden_ne : (m : ℝ) * (1 + α) + (1 - α) ≠ 0 := by positivity
  field_simp; nlinarith [hsq]

private lemma rpprForward_starLeaf_center {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} {y : EuclideanSpace ℝ V} (hy : supportFinset y ⊆ {v, w}) :
    rpprForward (SimpleGraph.starGraph w) α 1 (seedVec v) y w =
      ((1 - α) / (2 * Real.sqrt (m : ℝ))) * (y w * Real.sqrt (m : ℝ) + y v) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdeg_w : (SimpleGraph.starGraph w).degree w = m := degree_starGraph_center_eq hcard w
  have hdeg_v : (SimpleGraph.starGraph w).degree v = 1 :=
    SimpleGraph.degree_starGraph_of_ne_center hv
  have hmv : (pagerankMatrix (SimpleGraph.starGraph w) α *ᵥ y.ofLp) w =
      pagerankMatrix (SimpleGraph.starGraph w) α w v * y v +
        pagerankMatrix (SimpleGraph.starGraph w) α w w * y w := by
    rw [Matrix.mulVec, dotProduct]
    have hsum : ∑ j : V, pagerankMatrix (SimpleGraph.starGraph w) α w j * y j =
        ∑ j ∈ ({v, w} : Finset V), pagerankMatrix (SimpleGraph.starGraph w) α w j * y j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have hy0 : y j = 0 := by
        by_contra hne; exact hj (hy ((mem_supportFinset_iff y j).mpr hne))
      simp [hy0]
    rw [hsum, Finset.sum_pair hv]
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hadj : (SimpleGraph.starGraph w).Adj w v :=
    SimpleGraph.starGraph_adj.mpr ⟨hv.symm, Or.inl rfl⟩
  rw [rpprForward_apply, one_mul, pagerankGrad_apply, hmv,
    pagerankMatrix_apply_of_adj _ α hadj,
    pagerankMatrix_apply_self_of_degree_pos _ α (by omega : 0 < (SimpleGraph.starGraph w).degree w),
    pagerankRhs_apply, seedVec_apply_of_ne hv.symm, hdeg_w, hdeg_v]
  simp only [Nat.cast_one, mul_one, mul_zero, sub_zero]; field_simp; ring

/-- First equivalence of Lemma D.2: `x^+_w ≠ 0 ↔ |u(y)_w| > α ρ₀ √m`. -/
theorem activation_criterion_iff_abs_forward {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (y : EuclideanSpace ℝ V) :
    rpprProxGrad (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) y w ≠ 0 ↔
      α * starLeafBreakpoint α m * Real.sqrt (m : ℝ) <
        |rpprForward (SimpleGraph.starGraph w) α 1 (seedVec v) y w| := by
  have hρ0 : 0 ≤ starLeafBreakpoint α m := (starLeafBreakpoint_pos hm hα0 hα1).le
  have hlam : 0 ≤ α * starLeafBreakpoint α m * Real.sqrt (m : ℝ) := by positivity
  rw [rpprProxGrad_apply, degree_starGraph_center_eq hcard w, ne_eq,
    softThreshold_eq_zero_iff hlam, not_le, rpprForward_apply, one_mul]

/-- Second equivalence of Lemma D.2 on `{v, w}`-supported points:
`|u(y)_w| > α ρ₀ √m ↔ |y_w √m + y_v| > x*_v`. -/
theorem abs_forward_gt_iff_starGraph_leaf {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : EuclideanSpace ℝ V} (hy : supportFinset y ⊆ {v, w}) :
    α * starLeafBreakpoint α m * Real.sqrt (m : ℝ) <
        |rpprForward (SimpleGraph.starGraph w) α 1 (seedVec v) y w| ↔
      rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v <
        |y w * Real.sqrt (m : ℝ) + y v| := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc_pos : 0 < (1 - α) / (2 * Real.sqrt (m : ℝ)) :=
    div_pos (sub_pos.mpr hα1) (by positivity)
  rw [rpprForward_starLeaf_center hm hcard w v hv hy,
    starLeaf_threshold_eq hm hcard w v hv hα0 hα1, abs_mul, abs_of_pos hc_pos,
    mul_lt_mul_iff_right₀ hc_pos]

/-- Combined center activation criterion (Lemma D.2): for `supportFinset y ⊆ {v, w}`,
`x^+_w ≠ 0 ↔ |y_w √m + y_v| > x*_v`. -/
theorem activation_criterion_iff {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : EuclideanSpace ℝ V} (hy : supportFinset y ⊆ {v, w}) :
    rpprProxGrad (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) y w ≠ 0 ↔
      rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v <
        |y w * Real.sqrt (m : ℝ) + y v| :=
  (activation_criterion_iff_abs_forward hm hcard w v hα0 hα1 y).trans
    (abs_forward_gt_iff_starGraph_leaf hm hcard w v hv hα0 hα1 hy)

/-- Positive center activation criterion: for any `y` supported on `{v, w}`,
`0 < x^+_w ↔ y_w √m + y_v > x*_v`. -/
theorem activation_criterion_pos_iff {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : EuclideanSpace ℝ V} (hy : supportFinset y ⊆ {v, w}) :
    0 < rpprProxGrad (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) y w ↔
      rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v <
        y w * Real.sqrt (m : ℝ) + y v := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hρ0 : 0 ≤ starLeafBreakpoint α m := (starLeafBreakpoint_pos hm hα0 hα1).le
  have hlam : 0 ≤ α * starLeafBreakpoint α m * Real.sqrt (m : ℝ) := by positivity
  have hc_pos : 0 < (1 - α) / (2 * Real.sqrt (m : ℝ)) :=
    div_pos (sub_pos.mpr hα1) (by positivity)
  rw [rpprProxGrad_apply, degree_starGraph_center_eq hcard w, softThreshold_pos_iff hlam,
    show y w - pagerankGrad (SimpleGraph.starGraph w) α (seedVec v) y w =
      rpprForward (SimpleGraph.starGraph w) α 1 (seedVec v) y w by simp [rpprForward_apply],
    rpprForward_starLeaf_center hm hcard w v hv hy,
    starLeaf_threshold_eq hm hcard w v hv hα0 hα1, mul_lt_mul_iff_right₀ hc_pos]

end ActivationCriterion

/-! ### 4. FISTA Overshoot and Center Activation at Step `k = 2` (Lemma D.3) -/

section FistaOvershoot

private lemma fistaMomentum_one_identities {α : ℝ} (hα0 : 0 < α) :
    (1 + fistaMomentum 1 α) * ((1 - α) / 2) - fistaMomentum 1 α =
        Real.sqrt α * fistaMomentum 1 α ∧
      (1 + fistaMomentum 1 α) * Real.sqrt α - 1 = -fistaMomentum 1 α := by
  rw [fistaMomentum_one_left hα0]
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
  have hden : 1 + Real.sqrt α ≠ 0 := by positivity
  refine ⟨?_, ?_⟩ <;> (field_simp; nlinarith [hsq])

private lemma fistaMomentum_one_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < fistaMomentum 1 α := by
  rw [fistaMomentum_one_left hα0]
  have hsq1 : Real.sqrt α < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hα1
  exact div_pos (sub_pos.mpr hsq1) (by positivity)

private lemma fistaMomentum_one_lt_one {α : ℝ} (hα0 : 0 < α) : fistaMomentum 1 α < 1 := by
  rw [fistaMomentum_one_left hα0, div_lt_one (by positivity)]
  linarith [Real.sqrt_pos.mpr hα0]

private lemma rpprProxGrad_starLeaf_step {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {y : EuclideanSpace ℝ V}
    (hy : ∀ i, i ≠ v → y i = 0) (hyv : 0 ≤ y v) :
    (∀ u, u ≠ v → u ≠ w →
      rpprProxGrad (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) y u = 0) ∧
    rpprProxGrad (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) y v -
        rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v =
      ((1 - α) / 2) *
        (y v - rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v) ∧
    0 < rpprProxGrad (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) y v := by
  let G := SimpleGraph.starGraph w
  let ρ₀ := starLeafBreakpoint α m
  have hρ0_pos : 0 < ρ₀ := starLeafBreakpoint_pos hm hα0 hα1
  have hρ0_lt : ρ₀ < 1 := starLeafBreakpoint_lt_one hm hα0 hα1
  have hdeg_v : G.degree v = 1 := SimpleGraph.degree_starGraph_of_ne_center hv
  have hmv : ∀ i : V, (pagerankMatrix G α *ᵥ y.ofLp) i = pagerankMatrix G α i v * y v := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single v]
    intro j hj; rw [hy j hj, mul_zero]
  have h_other : ∀ u, u ≠ v → u ≠ w → rpprProxGrad G α ρ₀ (seedVec v) y u = 0 := fun u huv huw ↦ by
    have hnotadj : ¬ G.Adj u v := by rw [SimpleGraph.starGraph_adj]; tauto
    rw [rpprProxGrad_apply, pagerankGrad_apply, hmv u,
      pagerankMatrix_apply_of_ne_not_adj G α huv hnotadj, pagerankRhs_apply,
      seedVec_apply_of_ne huv, hy u huv]
    simp only [zero_mul, mul_zero, sub_self]
    exact softThreshold_zero_right_of_nonneg (by positivity)
  have h_seed : rpprProxGrad G α ρ₀ (seedVec v) y v = ((1 - α) / 2) * y v + α * (1 - ρ₀) := by
    rw [rpprProxGrad_apply, pagerankGrad_apply, hmv v,
      pagerankMatrix_apply_self_of_degree_pos G α (by omega : 0 < G.degree v),
      pagerankRhs_apply, seedVec_apply_self, hdeg_v]
    simp only [Nat.cast_one, Real.sqrt_one, inv_one, mul_one]
    rw [show y v - ((1 + α) / 2 * y v - α) = ((1 - α) / 2) * y v + α by ring,
      softThreshold_of_ge (by positivity) (by nlinarith)]
    ring
  have hxstar := rpprOpt_starGraph_leaf_seed hm hcard w v hv hα0 hα1
    (starLeafBreakpoint_mem_Ico hm hα0 hα1)
  refine ⟨h_other, ?_, ?_⟩
  · rw [h_seed, hxstar]; dsimp only [ρ₀]
    have hα_ne : 1 + α ≠ 0 := by linarith
    field_simp; ring
  · rw [h_seed]; nlinarith [sub_pos.mpr hα1, sub_pos.mpr hρ0_lt]

private lemma supportFinset_subset_pair_of_zero {y : EuclideanSpace ℝ V} {v w : V}
    (hy : ∀ i, i ≠ v → y i = 0) : supportFinset y ⊆ {v, w} := fun i hi ↦ by
  rw [mem_supportFinset_iff] at hi
  by_contra hmem
  exact hi (hy i fun h ↦ hmem (by simp [h]))

private lemma fista_starLeaf_early {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let G := SimpleGraph.starGraph w
    let ρ₀ := starLeafBreakpoint α m
    let x := rpprFistaX G α ρ₀ (seedVec v)
    let y := rpprFistaY G α ρ₀ (seedVec v)
    let xv := rpprOpt G α ρ₀ (seedVec v) v
    let a := (1 - α) / 2
    let β := fistaMomentum 1 α
    (∀ i, i ≠ v → x 1 i = 0) ∧ 0 < x 1 v ∧ x 1 v - xv = -a * xv ∧
    (∀ i, i ≠ v → x 2 i = 0) ∧ 0 < x 2 v ∧ x 2 v - xv = -(a * Real.sqrt α * β) * xv ∧
    (∀ i, i ≠ v → y 2 i = 0) ∧ 0 ≤ y 2 v ∧ y 2 v - xv = a * β ^ 2 * xv := by
  intro G ρ₀ x y xv a β
  have hρ0_pos : 0 < ρ₀ := starLeafBreakpoint_pos hm hα0 hα1
  have hβ_pos : 0 < β := fistaMomentum_one_pos hα0 hα1
  have hxv_pos : 0 < xv := by
    dsimp [xv]
    rw [rpprOpt_starGraph_leaf_seed hm hcard w v hv hα0 hα1 (starLeafBreakpoint_mem_Ico hm hα0 hα1)]
    have h1ρ : 0 < 1 - ρ₀ := sub_pos.mpr (starLeafBreakpoint_lt_one hm hα0 hα1)
    have h1p : 0 < 1 + α := by linarith
    positivity
  obtain ⟨hid2, hid3⟩ := fistaMomentum_one_identities hα0
  have hy0_zero : ∀ i, i ≠ v → y 0 i = 0 := fun i _ ↦ by simp [y]
  have hy0_v : y 0 v = 0 := by simp [y]
  have hx1_eq : x 1 = rpprProxGrad G α ρ₀ (seedVec v) (y 0) :=
    rpprFistaX_succ G hα0.le hρ0_pos.le (seedVec v) 0
  obtain ⟨hx1_oth, hx1_err_raw, hx1_vpos⟩ :=
    rpprProxGrad_starLeaf_step hm hcard w v hv hα0 hα1 hy0_zero (by rw [hy0_v])
  rw [← hx1_eq] at hx1_oth hx1_err_raw hx1_vpos
  have hx1_w : x 1 w = 0 := by
    by_contra hne
    have hgt := (activation_criterion_iff hm hcard w v hv hα0 hα1
      (supportFinset_subset_pair_of_zero hy0_zero)).mp (by rwa [← hx1_eq])
    rw [hy0_zero w hv.symm, hy0_v, zero_mul, add_zero, abs_zero] at hgt; linarith
  have hx1_zero : ∀ i, i ≠ v → x 1 i = 0 := fun i hiv ↦
    if hiw : i = w then hiw ▸ hx1_w else hx1_oth i hiv hiw
  have hx1_err : x 1 v - xv = -a * xv := by rw [hx1_err_raw, hy0_v]; ring
  have hy1_apply : ∀ i, y 1 i = (1 + β) * x 1 i := fun i ↦ by
    have h := congrFun (congrArg WithLp.ofLp (rpprFistaY_succ G α ρ₀ (seedVec v) 0)) i
    change y 1 i = x 1 i + β * (x 1 i - x 0 i) at h
    have hx0i : x 0 i = 0 := by simp [x]
    rw [hx0i] at h; linarith
  have hy1_zero : ∀ i, i ≠ v → y 1 i = 0 :=
    fun i hiv ↦ by rw [hy1_apply i, hx1_zero i hiv, mul_zero]
  have hy1_vnonneg : 0 ≤ y 1 v := by rw [hy1_apply v]; nlinarith
  have hy1_err : y 1 v - xv = -(Real.sqrt α * β) * xv := by
    have h1 : y 1 v - xv = (1 + β) * (x 1 v - xv) + β * xv := by rw [hy1_apply v]; ring
    rw [h1, hx1_err, show (1 + β) * (-a * xv) + β * xv = -((1 + β) * a - β) * xv by ring, hid2]
  have hx2_eq : x 2 = rpprProxGrad G α ρ₀ (seedVec v) (y 1) :=
    rpprFistaX_succ G hα0.le hρ0_pos.le (seedVec v) 1
  obtain ⟨hx2_oth, hx2_err_raw, hx2_vpos⟩ :=
    rpprProxGrad_starLeaf_step hm hcard w v hv hα0 hα1 hy1_zero hy1_vnonneg
  rw [← hx2_eq] at hx2_oth hx2_err_raw hx2_vpos
  have hx2_w : x 2 w = 0 := by
    by_contra hne
    have hgt := (activation_criterion_iff hm hcard w v hv hα0 hα1
      (supportFinset_subset_pair_of_zero hy1_zero)).mp (by rwa [← hx2_eq])
    rw [hy1_zero w hv.symm, zero_mul, zero_add, abs_of_nonneg hy1_vnonneg] at hgt
    change xv < y 1 v at hgt
    linarith [mul_pos (mul_pos (Real.sqrt_pos.mpr hα0) hβ_pos) hxv_pos]
  have hx2_zero : ∀ i, i ≠ v → x 2 i = 0 := fun i hiv ↦
    if hiw : i = w then hiw ▸ hx2_w else hx2_oth i hiv hiw
  have hx2_err : x 2 v - xv = -(a * Real.sqrt α * β) * xv := by rw [hx2_err_raw, hy1_err]; ring
  have hy2_apply : ∀ i, y 2 i = x 2 i + β * (x 2 i - x 1 i) := fun i ↦
    congrFun (congrArg WithLp.ofLp (rpprFistaY_succ G α ρ₀ (seedVec v) 1)) i
  have hy2_zero : ∀ i, i ≠ v → y 2 i = 0 := fun i hiv ↦ by
    rw [hy2_apply i, hx2_zero i hiv, hx1_zero i hiv]; ring
  have hy2_err : y 2 v - xv = a * β ^ 2 * xv := by
    have h1 : y 2 v - xv = (1 + β) * (x 2 v - xv) - β * (x 1 v - xv) := by rw [hy2_apply v]; ring
    rw [h1, hx2_err, hx1_err, show (1 + β) * (-(a * Real.sqrt α * β) * xv) - β * (-a * xv) =
      -(a * β * ((1 + β) * Real.sqrt α - 1)) * xv by ring, hid3]
    ring
  have hy2_vnonneg : 0 ≤ y 2 v := by
    have : 0 < a * β ^ 2 * xv := by
      have : 0 < a := by dsimp [a]; linarith
      positivity
    linarith
  exact ⟨hx1_zero, hx1_vpos, hx1_err, hx2_zero, hx2_vpos, hx2_err, hy2_zero, hy2_vnonneg, hy2_err⟩

private lemma fista_starLeaf_step3 {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let G := SimpleGraph.starGraph w
    let ρ₀ := starLeafBreakpoint α m
    0 < rpprFistaX G α ρ₀ (seedVec v) 3 w ∧
    rpprFistaX G α ρ₀ (seedVec v) 3 v - rpprOpt G α ρ₀ (seedVec v) v =
      ((1 - α) / 2) ^ 2 * (fistaMomentum 1 α) ^ 2 * rpprOpt G α ρ₀ (seedVec v) v ∧
    0 < rpprFistaY G α ρ₀ (seedVec v) 3 w := by
  intro G ρ₀
  have hρ0_pos : 0 < ρ₀ := starLeafBreakpoint_pos hm hα0 hα1
  have hβ_pos : 0 < fistaMomentum 1 α := fistaMomentum_one_pos hα0 hα1
  have hxv_pos : 0 < rpprOpt G α ρ₀ (seedVec v) v := by
    rw [rpprOpt_starGraph_leaf_seed hm hcard w v hv hα0 hα1 (starLeafBreakpoint_mem_Ico hm hα0 hα1)]
    have h1ρ : 0 < 1 - ρ₀ := sub_pos.mpr (starLeafBreakpoint_lt_one hm hα0 hα1)
    have h1p : 0 < 1 + α := by linarith
    positivity
  obtain ⟨_, _, _, hx2_zero, _, _, hy2_zero, hy2_vnonneg, hy2_err⟩ :=
    fista_starLeaf_early hm hcard w v hv hα0 hα1
  have hx3_eq : rpprFistaX G α ρ₀ (seedVec v) 3 =
      rpprProxGrad G α ρ₀ (seedVec v) (rpprFistaY G α ρ₀ (seedVec v) 2) :=
    rpprFistaX_succ G hα0.le hρ0_pos.le (seedVec v) 2
  obtain ⟨_, hx3_err_raw, _⟩ :=
    rpprProxGrad_starLeaf_step hm hcard w v hv hα0 hα1 hy2_zero hy2_vnonneg
  rw [← hx3_eq] at hx3_err_raw
  have hx3_w : 0 < rpprFistaX G α ρ₀ (seedVec v) 3 w := by
    rw [hx3_eq, activation_criterion_pos_iff hm hcard w v hv hα0 hα1
      (supportFinset_subset_pair_of_zero hy2_zero),
      hy2_zero w hv.symm, zero_mul, zero_add]
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have : 0 < ((1 - α) / 2) * (fistaMomentum 1 α) ^ 2 * rpprOpt G α ρ₀ (seedVec v) v := by
      positivity
    linarith
  have hy3_w : 0 < rpprFistaY G α ρ₀ (seedVec v) 3 w := by
    have h := congrFun (congrArg WithLp.ofLp (rpprFistaY_succ G α ρ₀ (seedVec v) 2)) w
    change rpprFistaY G α ρ₀ (seedVec v) 3 w = rpprFistaX G α ρ₀ (seedVec v) 3 w +
      fistaMomentum 1 α * (rpprFistaX G α ρ₀ (seedVec v) 3 w -
        rpprFistaX G α ρ₀ (seedVec v) 2 w) at h
    rw [hx2_zero w hv.symm, sub_zero] at h; nlinarith
  exact ⟨hx3_w, by rw [hx3_err_raw, hy2_err]; ring, hy3_w⟩

/-- Exact FISTA overshoot identity at `k = 2` (Lemma D.3, ). -/
theorem fista_overshoot_exact {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    rpprFistaY (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 2 v -
        rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v =
      ((1 - α) * (fistaMomentum 1 α) ^ 2 / 2) *
        rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v ∧
    0 < rpprFistaY (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 2 v -
        rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v := by
  obtain ⟨_, _, _, _, _, _, _, _, hy2_err⟩ := fista_starLeaf_early hm hcard w v hv hα0 hα1
  have heq : rpprFistaY (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 2 v -
      rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v =
      ((1 - α) * (fistaMomentum 1 α) ^ 2 / 2) *
        rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v := by
    rw [hy2_err]; ring
  refine ⟨heq, ?_⟩
  rw [heq, rpprOpt_starGraph_leaf_seed hm hcard w v hv hα0 hα1
    (starLeafBreakpoint_mem_Ico hm hα0 hα1)]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1ρ : 0 < 1 - starLeafBreakpoint α m := sub_pos.mpr (starLeafBreakpoint_lt_one hm hα0 hα1)
  have hβ : 0 < fistaMomentum 1 α := fistaMomentum_one_pos hα0 hα1
  have h1p : 0 < 1 + α := by linarith
  positivity

/-- FISTA keeps the center `w` inactive at `x_0, x_1, x_2` and activates `w` strictly positively at
`x_3` and `y_3` (Lemma D.3). -/
theorem fista_starGraph_leaf_activates_center {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 0 w = 0 ∧
    rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 1 w = 0 ∧
    rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 2 w = 0 ∧
    0 < rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3 w ∧
    w ∈ supportFinset
      (rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3) ∧
    0 < rpprFistaY (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3 w ∧
    w ∈ supportFinset
      (rpprFistaY (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3) := by
  obtain ⟨hx1_zero, _, _, hx2_zero, _, _, _, _, _⟩ := fista_starLeaf_early hm hcard w v hv hα0 hα1
  obtain ⟨hx3_w, _, hy3_w⟩ := fista_starLeaf_step3 hm hcard w v hv hα0 hα1
  exact ⟨by simp, hx1_zero w hv.symm, hx2_zero w hv.symm, hx3_w,
    (mem_supportFinset_iff _ _).mpr hx3_w.ne', hy3_w, (mem_supportFinset_iff _ _).mpr hy3_w.ne'⟩

end FistaOvershoot

/-! ### 5. FISTA Lower Bound and ISTA Upper Bound (Proposition D.4 & Section 4.4) -/

section LowerBoundProposition

/-- Accuracy threshold `ε₀(α) = α³ (1 - α)⁴ β⁴ / (2 (3 + α)²)` from Proposition D.4. -/
def lowerBoundEps0 (α : ℝ) : ℝ :=
  α ^ 3 * (1 - α) ^ 4 * (fistaMomentum 1 α) ^ 4 / (2 * (3 + α) ^ 2)

/-- Definitional expansion of `lowerBoundEps0`. -/
theorem lowerBoundEps0_def (α : ℝ) :
    lowerBoundEps0 α = α ^ 3 * (1 - α) ^ 4 * (fistaMomentum 1 α) ^ 4 / (2 * (3 + α) ^ 2) := by rfl

/-- Positivity of `lowerBoundEps0 α` for `0 < α < 1`. -/
theorem lowerBoundEps0_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < lowerBoundEps0 α := by
  rw [lowerBoundEps0_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hβ : 0 < fistaMomentum 1 α := fistaMomentum_one_pos hα0 hα1
  have h3α : 0 < 3 + α := by linarith
  positivity

private lemma rpprObj_starLeaf_sub_eq {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {x : EuclideanSpace ℝ V}
    (hsupp : ∀ i, i ≠ v → x i = 0) (hxv : 0 ≤ x v) :
    rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) x -
        rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
          (rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)) =
      ((1 + α) / 4) *
        (x v - rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v) ^ 2 := by
  let G := SimpleGraph.starGraph w
  let ρ₀ := starLeafBreakpoint α m
  have hdeg_v : G.degree v = 1 := SimpleGraph.degree_starGraph_of_ne_center hv
  have heval : ∀ z : EuclideanSpace ℝ V, (∀ i, i ≠ v → z i = 0) → 0 ≤ z v →
      rpprObj G α ρ₀ (seedVec v) z = ((1 + α) / 4) * (z v) ^ 2 - α * (1 - ρ₀) * z v := by
    intro z hz hzv
    have hmv : (pagerankMatrix G α *ᵥ z.ofLp) v = ((1 + α) / 2) * z v := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single v]
      · rw [pagerankMatrix_apply_self_of_degree_pos G α (by omega : 0 < G.degree v)]
      · intro j hj; rw [hz j hj, mul_zero]
    have hquad : inner ℝ z (WithLp.toLp 2 (pagerankMatrix G α *ᵥ z.ofLp)) =
        ((1 + α) / 2) * (z v) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_eq_single v]
      · simp only [star_trivial]; change (pagerankMatrix G α *ᵥ z.ofLp) v * z v = _
        rw [hmv]; ring
      · intro j hj; simp [hz j hj]
    have hrhs : inner ℝ (pagerankRhs G α (seedVec v)) z = α * z v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_eq_single v]
      · simp only [star_trivial]; change z v * pagerankRhs G α (seedVec v) v = _
        rw [pagerankRhs_apply, seedVec_apply_self, hdeg_v]; simp [mul_comm]
      · intro j hj; simp [hz j hj]
    have hreg : pagerankReg G α ρ₀ z = α * ρ₀ * z v := by
      rw [pagerankReg_def, Fintype.sum_eq_single v]
      · rw [hdeg_v, Nat.cast_one, Real.sqrt_one, one_mul, abs_of_nonneg hzv]
      · intro j hj; rw [hz j hj, abs_zero, mul_zero]
    rw [rpprObj_def, pagerankSmooth_def, hquad, hrhs, hreg]; ring
  have hxstar_v := rpprOpt_starGraph_leaf_seed hm hcard w v hv hα0 hα1
    (starLeafBreakpoint_mem_Ico hm hα0 hα1)
  have hxstar_nonneg : 0 ≤ rpprOpt G α ρ₀ (seedVec v) v := by
    rw [hxstar_v]
    have h1ρ : 0 < 1 - starLeafBreakpoint α m := sub_pos.mpr (starLeafBreakpoint_lt_one hm hα0 hα1)
    have h1p : 0 < 1 + α := by linarith
    positivity
  rw [heval x hsupp hxv,
    heval _ (fun i hi ↦ rpprOpt_starGraph_leaf_of_ne hm hcard w v hv hα0 hα1
      (starLeafBreakpoint_mem_Ico hm hα0 hα1) hi) hxstar_nonneg, hxstar_v]
  have h1p_ne : 1 + α ≠ 0 := by linarith
  field_simp; ring

private lemma four_alpha_div_le_rpprOpt_starLeaf {m : ℕ} (hm : 2 ≤ m)
    (hcard : Fintype.card V = m + 1) (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    4 * α / (3 + α) ≤
      rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v := by
  rw [rpprOpt_starLeaf_bp_seed (by omega) hcard w v hv hα0 hα1]
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h3α : 0 < 3 + α := by linarith
  have hden : 0 < (m : ℝ) * (1 + α) + (1 - α) := by nlinarith
  rw [div_le_div_iff₀ h3α hden]
  nlinarith [mul_nonneg (sub_nonneg.mpr hm2) (sub_pos.mpr hα1).le]

private lemma eps0_lt_quad_k2 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    lowerBoundEps0 α <
      ((1 + α) / 4) * (((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α *
        (4 * α / (3 + α))) ^ 2 := by
  have hβ_pos : 0 < fistaMomentum 1 α := fistaMomentum_one_pos hα0 hα1
  have hβ_lt : fistaMomentum 1 α < 1 := fistaMomentum_one_lt_one hα0
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h3α : 3 + α ≠ 0 := by linarith
  have heq : ((1 + α) / 4) * (((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α *
      (4 * α / (3 + α))) ^ 2 =
      α ^ 3 * (1 + α) * (1 - α) ^ 2 * (fistaMomentum 1 α) ^ 2 / (3 + α) ^ 2 := by
    field_simp; rw [Real.sq_sqrt hα0.le]; ring
  rw [heq, lowerBoundEps0_def]
  have h1α_sq : (1 - α) ^ 2 < 1 := by nlinarith
  have hβ_sq : (fistaMomentum 1 α) ^ 2 < 1 := by nlinarith
  have hprod : (1 - α) ^ 2 * (fistaMomentum 1 α) ^ 2 < 2 * (1 + α) := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 < α ^ 3 * (1 - α) ^ 2 * (fistaMomentum 1 α) ^ 2 * (3 + α) ^ 2 := by positivity
  nlinarith

private lemma rpprObj_fista_three_gt_eps0 {m : ℕ} (hm : 2 ≤ m)
    (hcard : Fintype.card V = m + 1) (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    lowerBoundEps0 α <
      rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
          (rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3) -
        rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
          (rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)) := by
  have hm1 : 1 ≤ m := by omega
  have hρ0_pos : 0 < starLeafBreakpoint α m := starLeafBreakpoint_pos hm1 hα0 hα1
  have hsc := strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn
    (strongConvexOn_rpprObj (SimpleGraph.starGraph w) hα0.le hα1.le hρ0_pos.le (seedVec v))
    (Set.mem_univ _)
    (isMinOn_rpprOpt (SimpleGraph.starGraph w) hα0 hα1.le hρ0_pos.le (seedVec v))
    (Set.mem_univ (rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3))
  obtain ⟨hx3_w, hx3_err, _⟩ := fista_starLeaf_step3 hm1 hcard w v hv hα0 hα1
  have hxstar_w := rpprOpt_starGraph_leaf_of_ne hm1 hcard w v hv hα0 hα1
    (starLeafBreakpoint_mem_Ico hm1 hα0 hα1) hv.symm
  have hxv_ge := four_alpha_div_le_rpprOpt_starLeaf hm hcard w v hv hα0 hα1
  have hnorm_gt :
      (rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3 v -
          rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v) ^ 2 <
        ‖rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3 -
          rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpair : ∑ i ∈ ({v, w} : Finset V),
        ‖(rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3 -
          rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)) i‖ ^ 2 ≤
        ∑ i : V,
        ‖(rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3 -
          rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)) i‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    rw [Finset.sum_pair hv] at hpair
    have htv : ‖(rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3 -
        rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)) v‖ ^ 2 =
        (rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3 v -
          rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v) ^ 2 := by
      simp [Real.norm_eq_abs, sq_abs]
    have htw : 0 < ‖(rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3 -
        rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)) w‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      change 0 < (rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3 w -
        rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) w) ^ 2
      rw [hxstar_w, sub_zero]; positivity
    linarith
  set c : ℝ := ((1 - α) / 2) ^ 2 * (fistaMomentum 1 α) ^ 2
  have hc_nonneg : 0 ≤ c := by positivity
  have hge_err : c * (4 * α / (3 + α)) ≤
      rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3 v -
        rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v := by
    rw [hx3_err]; exact mul_le_mul_of_nonneg_left hxv_ge hc_nonneg
  have hsq_err : (c * (4 * α / (3 + α))) ^ 2 ≤
      (rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) 3 v -
        rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v) ^ 2 := by
    have h0 : 0 ≤ c * (4 * α / (3 + α)) := by positivity
    nlinarith
  have heq_eps0 : α / 2 * (c * (4 * α / (3 + α))) ^ 2 = lowerBoundEps0 α := by
    rw [lowerBoundEps0_def]; dsimp only [c]
    have h3α : 3 + α ≠ 0 := by linarith
    field_simp; ring
  nlinarith

private lemma rpprObj_fista_le_three_gt_eps0 {m : ℕ} (hm : 2 ≤ m)
    (hcard : Fintype.card V = m + 1) (w v : V) (hv : v ≠ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : N ≤ 3) :
    lowerBoundEps0 α <
      rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
          (rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) N) -
        rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
          (rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)) := by
  have hm1 : 1 ≤ m := by omega
  have hN_cases : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 := by omega
  rcases hN_cases with rfl | rfl | rfl | rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _⟩ := fista_starLeaf_early hm1 hcard w v hv hα0 hα1
    have hxv_ge := four_alpha_div_le_rpprOpt_starLeaf hm hcard w v hv hα0 hα1
    have hxv_pos : 0 < rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v :=
      lt_of_lt_of_le (by positivity) hxv_ge
    rw [rpprObj_starLeaf_sub_eq hm1 hcard w v hv hα0 hα1 (fun i _ ↦ by simp) (by simp)]
    simp only [rpprFistaX_zero, WithLp.ofLp_zero, Pi.zero_apply, zero_sub, neg_sq]
    have hβ_pos : 0 < fistaMomentum 1 α := fistaMomentum_one_pos hα0 hα1
    have hβ_lt : fistaMomentum 1 α < 1 := fistaMomentum_one_lt_one hα0
    have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
    have hsq_lt : Real.sqrt α < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hα1
    have hcoeff : ((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α ≤ 1 := by
      have h1 : ((1 - α) / 2) * Real.sqrt α ≤ 1 := by nlinarith
      nlinarith
    have hle : ((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α * (4 * α / (3 + α)) ≤
        rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v := by
      have h1 := mul_le_mul_of_nonneg_left hxv_ge
        (by positivity : 0 ≤ ((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α)
      nlinarith
    have hsq : (((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α * (4 * α / (3 + α))) ^ 2 ≤
        (rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v) ^ 2 := by
      have h0 : 0 ≤ ((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α * (4 * α / (3 + α)) := by
        have : 0 < 1 - α := sub_pos.mpr hα1; positivity
      nlinarith
    linarith [eps0_lt_quad_k2 hα0 hα1,
      mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ (1 + α) / 4)]
  · obtain ⟨hx1_zero, hx1_vpos, hx1_err, _, _, _, _, _, _⟩ :=
      fista_starLeaf_early hm1 hcard w v hv hα0 hα1
    have hxv_ge := four_alpha_div_le_rpprOpt_starLeaf hm hcard w v hv hα0 hα1
    rw [rpprObj_starLeaf_sub_eq hm1 hcard w v hv hα0 hα1 hx1_zero hx1_vpos.le, hx1_err]
    have hβ_pos : 0 < fistaMomentum 1 α := fistaMomentum_one_pos hα0 hα1
    have hβ_lt : fistaMomentum 1 α < 1 := fistaMomentum_one_lt_one hα0
    have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
    have hsq_lt : Real.sqrt α < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hα1
    have hle : ((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α * (4 * α / (3 + α)) ≤
        ((1 - α) / 2) *
          rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v := by
      have h1 : Real.sqrt α * fistaMomentum 1 α ≤ 1 := by nlinarith
      have h2 : ((1 - α) / 2) * (Real.sqrt α * fistaMomentum 1 α) ≤ (1 - α) / 2 := by nlinarith
      have h3 := mul_le_mul h2 hxv_ge (by positivity) (by linarith)
      linarith
    have hsq : (((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α * (4 * α / (3 + α))) ^ 2 ≤
        (-((1 - α) / 2) *
          rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v) ^ 2 := by
      have h0 : 0 ≤ ((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α * (4 * α / (3 + α)) := by
        have : 0 < 1 - α := sub_pos.mpr hα1; positivity
      nlinarith
    linarith [eps0_lt_quad_k2 hα0 hα1,
      mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ (1 + α) / 4)]
  · obtain ⟨_, _, _, hx2_zero, hx2_vpos, hx2_err, _, _, _⟩ :=
      fista_starLeaf_early hm1 hcard w v hv hα0 hα1
    have hxv_ge := four_alpha_div_le_rpprOpt_starLeaf hm hcard w v hv hα0 hα1
    rw [rpprObj_starLeaf_sub_eq hm1 hcard w v hv hα0 hα1 hx2_zero hx2_vpos.le, hx2_err]
    have hβ_pos : 0 < fistaMomentum 1 α := fistaMomentum_one_pos hα0 hα1
    have hle : ((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α * (4 * α / (3 + α)) ≤
        ((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α *
          rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v :=
      mul_le_mul_of_nonneg_left hxv_ge (by have : 0 < 1 - α := sub_pos.mpr hα1; positivity)
    have hsq : (((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α * (4 * α / (3 + α))) ^ 2 ≤
        (-((1 - α) / 2 * Real.sqrt α * fistaMomentum 1 α) *
          rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) v) ^ 2 := by
      have h0 : 0 ≤ ((1 - α) / 2) * Real.sqrt α * fistaMomentum 1 α * (4 * α / (3 + α)) := by
        have : 0 < 1 - α := sub_pos.mpr hα1; positivity
      nlinarith
    linarith [eps0_lt_quad_k2 hα0 hα1,
      mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ (1 + α) / 4)]
  · exact rpprObj_fista_three_gt_eps0 hm hcard w v hv hα0 hα1

/-- FISTA degree-weighted work lower bound on the seed-at-leaf star graph (Proposition D.4). -/
theorem fista_lower_bound_starGraph {m : ℕ} (hm : 2 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε : ε ≤ lowerBoundEps0 α) (N : ℕ)
    (hacc : rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
        (rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) N) -
      rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
        (rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)) ≤ ε) :
    4 ≤ N ∧
      2 * m ≤ rpprFistaTotalWork (SimpleGraph.starGraph w) α (starLeafBreakpoint α m)
        (seedVec v) N := by
  have hN4 : 4 ≤ N := by
    by_contra hlt
    linarith [rpprObj_fista_le_three_gt_eps0 hm hcard w v hv hα0 hα1 (by omega : N ≤ 3)]
  refine ⟨hN4, ?_⟩
  obtain ⟨_, _, _, _, hwx3, _, hwy3⟩ :=
    fista_starGraph_leaf_activates_center (by omega) hcard w v hv hα0 hα1
  have hdeg_w : (SimpleGraph.starGraph w).degree w = m := degree_starGraph_center_eq hcard w
  have hw2 : m ≤ rpprFistaIterWork (SimpleGraph.starGraph w) α (starLeafBreakpoint α m)
      (seedVec v) 2 := by
    rw [rpprFistaIterWork_def, iterWork_def]
    have hvol := (SimpleGraph.starGraph w).vol_mono (Finset.singleton_subset_iff.mpr hwx3)
    rw [SimpleGraph.vol_singleton, hdeg_w] at hvol
    exact hvol.trans (Nat.le_add_left _ _)
  have hw3 : m ≤ rpprFistaIterWork (SimpleGraph.starGraph w) α (starLeafBreakpoint α m)
      (seedVec v) 3 := by
    rw [rpprFistaIterWork_def, iterWork_def]
    have hvol := (SimpleGraph.starGraph w).vol_mono (Finset.singleton_subset_iff.mpr hwy3)
    rw [SimpleGraph.vol_singleton, hdeg_w] at hvol; omega
  rw [rpprFistaTotalWork_def]
  have hsub23 : ({2, 3} : Finset ℕ) ⊆ Finset.range N := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_range]; omega
  have hsum := Finset.sum_le_sum_of_subset hsub23 (f := rpprFistaIterWork
    (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v))
  rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at hsum; omega

/-- ISTA degree-weighted work upper bound on the seed-at-leaf star graph, independent of `m`
(Proposition D.4). -/
theorem ista_upper_bound_starGraph {m : ℕ} (hm : 2 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε : ε ≤ lowerBoundEps0 α) :
    ∃ N : ℕ,
      rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
          (rpprIstaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) N) -
        rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
          (rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)) ≤ ε ∧
      (rpprIstaTotalWork (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) N : ℝ) ≤
        6 * (1 / α * Real.log (1 / ε)) := by
  let G := SimpleGraph.starGraph w
  let ρ₀ := starLeafBreakpoint α m
  have hm1 : 1 ≤ m := by omega
  have hρ0_pos : 0 < ρ₀ := starLeafBreakpoint_pos hm1 hα0 hα1
  have hdeg_v : 0 < G.degree v := by
    rw [SimpleGraph.degree_starGraph_of_ne_center hv]; exact Nat.zero_lt_one
  have heps0_lt : lowerBoundEps0 α < 1 / 18 := by
    rw [lowerBoundEps0_def]
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hβ0 : 0 < fistaMomentum 1 α := fistaMomentum_one_pos hα0 hα1
    have hβ1 : fistaMomentum 1 α < 1 := fistaMomentum_one_lt_one hα0
    have ha3 : α ^ 3 < 1 := pow_lt_one₀ hα0.le hα1 (by decide : 3 ≠ 0)
    have h1a4 : (1 - α) ^ 4 < 1 := pow_lt_one₀ h1α.le (by linarith) (by decide : 4 ≠ 0)
    have hb4 : (fistaMomentum 1 α) ^ 4 < 1 := pow_lt_one₀ hβ0.le hβ1 (by decide : 4 ≠ 0)
    have h12 : α ^ 3 * (1 - α) ^ 4 < 1 := by
      nlinarith [pow_nonneg hα0.le 3, pow_nonneg h1α.le 4]
    have hnum : α ^ 3 * (1 - α) ^ 4 * (fistaMomentum 1 α) ^ 4 < 1 := by
      nlinarith [pow_nonneg hα0.le 3, pow_nonneg h1α.le 4, pow_nonneg hβ0.le 4]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlog_gt1 : 1 < Real.log (1 / ε) := by
    have hexp : Real.exp 1 < 18 := by linarith [Real.exp_one_lt_d9]
    have hlt : Real.exp 1 < 1 / ε := by rw [lt_div_iff₀ hε0]; nlinarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt
  set k : ℕ := Nat.ceil (Real.log (1 / ε) / α)
  refine ⟨k + 1, ?_, ?_⟩
  · have hrate := rppr_ista_rate_succ G hα0 hα1.le hρ0_pos.le hdeg_v k
    have hexp_pow : (1 - α) ^ k ≤ Real.exp (-(k : ℝ) * α) := by
      have h1 := pow_le_pow_left₀ (sub_nonneg.mpr hα1.le)
        (by linarith [Real.add_one_le_exp (-α)] : 1 - α ≤ Real.exp (-α)) k
      rw [← Real.exp_nat_mul] at h1; simpa [mul_neg, neg_mul] using h1
    have hk_ge : Real.log (1 / ε) ≤ (k : ℝ) * α := (div_le_iff₀ hα0).mp (Nat.le_ceil _)
    have hexp_le : Real.exp (-(k : ℝ) * α) ≤ ε := by
      have h1 := Real.exp_le_exp.mpr (by linarith : -(k : ℝ) * α ≤ -Real.log (1 / ε))
      rw [Real.exp_neg, Real.exp_log (div_pos one_pos hε0), one_div, inv_inv] at h1; exact h1
    linarith [hexp_pow.trans hexp_le]
  · have hwork_nat : rpprIstaTotalWork G α ρ₀ (seedVec v) (k + 1) ≤ 2 * (k + 1) := by
      have h := rpprIstaTotalWork_le G hα0 hα1.le hρ0_pos.le (seedVec_nonneg v) (k + 1)
      rw [vol_rpprOptSupp_starGraph_leaf hm1 hcard w v hv hα0 hα1
        (starLeafBreakpoint_mem_Ico hm1 hα0 hα1), mul_one] at h
      exact h
    have hwork_real : (rpprIstaTotalWork G α ρ₀ (seedVec v) (k + 1) : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
      exact_mod_cast hwork_nat
    have hceil : (k : ℝ) ≤ Real.log (1 / ε) / α + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (by linarith) hα0.le)).le
    have h1_le : 1 ≤ Real.log (1 / ε) / α := by rw [one_le_div hα0]; linarith
    have : 1 / α * Real.log (1 / ε) = Real.log (1 / ε) / α := by ring
    linarith

/-- **Proposition D.4**: on the seed-at-leaf star graph `G(m)`
(`m ≥ 2`) at `ρ₀ = starLeafBreakpoint α m`, for every `0 < ε ≤ lowerBoundEps0 α`, FISTA requires
at least `4` iterations and `2 m` total degree-weighted work, while ISTA achieves accuracy `ε` with
total work `≤ 6 * (1 / α * Real.log (1 / ε))`, independent of `m`. -/
theorem prop_lower_bound {m : ℕ} (hm : 2 ≤ m) (hcard : Fintype.card V = m + 1)
    (w v : V) (hv : v ≠ w) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε : ε ≤ lowerBoundEps0 α) :
    (∀ N : ℕ,
      rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
          (rpprFistaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) N) -
        rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
          (rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)) ≤ ε →
      4 ≤ N ∧
        2 * m ≤ rpprFistaTotalWork (SimpleGraph.starGraph w) α (starLeafBreakpoint α m)
          (seedVec v) N) ∧
    (∃ N : ℕ,
      rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
          (rpprIstaX (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) N) -
        rpprObj (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)
          (rpprOpt (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v)) ≤ ε ∧
      (rpprIstaTotalWork (SimpleGraph.starGraph w) α (starLeafBreakpoint α m) (seedVec v) N : ℝ) ≤
        6 * (1 / α * Real.log (1 / ε))) :=
  ⟨fun N hacc ↦ fista_lower_bound_starGraph hm hcard w v hv hα0 hα1 hε N hacc,
    ista_upper_bound_starGraph hm hcard w v hv hα0 hα1 hε0 hε⟩

/-- Specialization of `prop_lower_bound` to `V = Fin (m + 1)` with center `0` and seed leaf `1`. -/
theorem prop_lower_bound_fin {m : ℕ} (hm : 2 ≤ m) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε : ε ≤ lowerBoundEps0 α) :
    (∀ N : ℕ,
      rpprObj (SimpleGraph.starGraph (0 : Fin (m + 1))) α (starLeafBreakpoint α m)
          (seedVec ⟨1, by omega⟩)
          (rpprFistaX (SimpleGraph.starGraph (0 : Fin (m + 1))) α (starLeafBreakpoint α m)
            (seedVec ⟨1, by omega⟩) N) -
        rpprObj (SimpleGraph.starGraph (0 : Fin (m + 1))) α (starLeafBreakpoint α m)
          (seedVec ⟨1, by omega⟩)
          (rpprOpt (SimpleGraph.starGraph (0 : Fin (m + 1))) α (starLeafBreakpoint α m)
            (seedVec ⟨1, by omega⟩)) ≤ ε →
      4 ≤ N ∧
        2 * m ≤ rpprFistaTotalWork (SimpleGraph.starGraph (0 : Fin (m + 1))) α
          (starLeafBreakpoint α m) (seedVec ⟨1, by omega⟩) N) ∧
    (∃ N : ℕ,
      rpprObj (SimpleGraph.starGraph (0 : Fin (m + 1))) α (starLeafBreakpoint α m)
          (seedVec ⟨1, by omega⟩)
          (rpprIstaX (SimpleGraph.starGraph (0 : Fin (m + 1))) α (starLeafBreakpoint α m)
            (seedVec ⟨1, by omega⟩) N) -
        rpprObj (SimpleGraph.starGraph (0 : Fin (m + 1))) α (starLeafBreakpoint α m)
          (seedVec ⟨1, by omega⟩)
          (rpprOpt (SimpleGraph.starGraph (0 : Fin (m + 1))) α (starLeafBreakpoint α m)
            (seedVec ⟨1, by omega⟩)) ≤ ε ∧
      (rpprIstaTotalWork (SimpleGraph.starGraph (0 : Fin (m + 1))) α (starLeafBreakpoint α m)
          (seedVec ⟨1, by omega⟩) N : ℝ) ≤
        6 * (1 / α * Real.log (1 / ε))) :=
  prop_lower_bound hm (Fintype.card_fin (m + 1)) (0 : Fin (m + 1)) ⟨1, by omega⟩
    (by simp [Fin.ext_iff]) hα0 hα1 hε0 hε

/-- Concrete existential witness for Section 4.4: for every
`α ∈ (0, 1)` there exists a threshold `ε₀ > 0` independent of `m` such that for every `m ≥ 2`, the
seed-at-leaf star graph of center degree `m` separates FISTA (`≥ 2 m` work) from ISTA
(`≤ 6 * (1 / α * log (1 / ε))` work, independent of `m`) for all `ε ∈ (0, ε₀]`. -/
theorem exists_fista_worse_than_ista {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (m : ℕ), 2 ≤ m →
        ∃ (v : Fin (m + 1)) (ρ : ℝ),
          v ≠ 0 ∧ 0 < ρ ∧ ρ < 1 ∧
          (SimpleGraph.starGraph (0 : Fin (m + 1))).degree 0 = m ∧
          (SimpleGraph.starGraph (0 : Fin (m + 1))).degree v = 1 ∧
          rpprOptSupp (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec v) = {v} ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
            (∀ N : ℕ,
              rpprObj (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec v)
                  (rpprFistaX (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec v) N) -
                rpprObj (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec v)
                  (rpprOpt (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec v)) ≤ ε →
              2 * m ≤ rpprFistaTotalWork (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ
                (seedVec v) N) ∧
            (∃ N : ℕ,
              rpprObj (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec v)
                  (rpprIstaX (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec v) N) -
                rpprObj (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec v)
                  (rpprOpt (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec v)) ≤ ε ∧
              (rpprIstaTotalWork (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ
                (seedVec v) N : ℝ) ≤ 6 * (1 / α * Real.log (1 / ε))) := by
  refine ⟨lowerBoundEps0 α, lowerBoundEps0_pos hα0 hα1, fun m hm ↦ ?_⟩
  let v : Fin (m + 1) := ⟨1, by omega⟩
  have hv : v ≠ 0 := by simp [v, Fin.ext_iff]
  refine ⟨v, starLeafBreakpoint α m, hv, starLeafBreakpoint_pos (by omega) hα0 hα1,
    starLeafBreakpoint_lt_one (by omega) hα0 hα1,
    degree_starGraph_center_eq (Fintype.card_fin (m + 1)) 0,
    SimpleGraph.degree_starGraph_of_ne_center hv,
    rpprOptSupp_starGraph_leaf (by omega) (Fintype.card_fin (m + 1)) 0 v hv hα0 hα1
      (starLeafBreakpoint_mem_Ico (by omega) hα0 hα1),
    fun ε hε0 hε ↦ ?_⟩
  obtain ⟨hfista, hista⟩ := prop_lower_bound_fin hm hα0 hα1 hε0 hε
  exact ⟨fun N hacc ↦ (hfista N hacc).2, hista⟩

end LowerBoundProposition

end Papers.arxiv_2602_21138

end
