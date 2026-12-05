module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30648.Environment
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Infinite

import Papers.arxiv_2609_30648.AppendixLimits

/-!
# Weighted Half-Line Conductance Network, Crossing Moments, and Deterministic Variance Bounds

This module formalizes the weighted half-line `ℕ` conductance network and random walk together
with the deterministic crossing mean sequence `meanCross` ($\mu_k$), crossing variance sequence
`varCross` (`\label{sigma}`: $\sigma_k^2$), monotonicity in inverse step ratios, and the uniform
Condition B upper bounds (`\label{eqstar}` and $\sup_k B_k < \infty$) from Oraby and Telcs
(`arXiv:2609.30648v1`), proved entirely under standard Lean axioms. Hitting times, crossing
increments, Lemma 2's probabilistic moment identities, and the half-line speed theorem are built in
`Papers.«arxiv-2609.30648».HalfLineSpeed`.

## Main declarations

* `Papers.«arxiv-2609.30648».halfLineConductance`,
  `Papers.«arxiv-2609.30648».halfLineKernel`, `Papers.«arxiv-2609.30648».halfLineStepRatio`:
  nearest-neighbor weighted half-line conductance network, Markov kernel, and inverse step ratios.
* `Papers.«arxiv-2609.30648».etaSeq`, `Papers.«arxiv-2609.30648».meanCross`,
  `Papers.«arxiv-2609.30648».varCross`, `Papers.«arxiv-2609.30648».deterministicVarianceBound`:
  exact crossing mean $\mu_k(s)$, crossing variance $\sigma_k^2(s)$, monotonicity in $s$, and
  Condition B uniform upper bounds (`\label{eqstar}` and $\sup_k B_k < \infty$).

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2609.30648v1`):
* Section 2 (lines 165–205) and Section 3 (`\label{sigma}`, lines 333–420; `\label{eqstar}`,
  lines 398–410).

## Formalization notes

* In `\label{sigma}` (line 341), the index `j = 0` in
  $\sigma_k^2(w) = 4 \sum_{j=0}^k (1/r_j + 1/r_j^2) (\cdots)^2 \prod_{i=j+1}^k (1/r_i)$
  involves the uninitialized ratio $r_0$; with the paper's convention $w_{-1} = 0$ (line 347),
  $1/r_0 = w_{-1}/w_0 = 0$, so the `j = 0` summand vanishes and $\sigma_0^2 = 0$.
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Weighted half-line conductance network and transition kernel -/

section HalfLineNetwork

/-- Conductance kernel `c(x, y)` on `ℕ` assigning weight `u x` to edge `{x, x + 1}` and `0` to
all non-adjacent pairs. -/
def halfLineConductance (u : ℕ → ℝ≥0) (x y : ℕ) : ℝ≥0 :=
  if y = x + 1 then u x else if x = y + 1 then u y else 0

/-- Function-level unfolding of `halfLineConductance`. -/
theorem halfLineConductance_def (u : ℕ → ℝ≥0) :
    halfLineConductance u =
      fun x y ↦ if y = x + 1 then u x else if x = y + 1 then u y else 0 := by rfl

/-- Pointwise evaluation of `halfLineConductance`. -/
@[simp, grind =]
theorem halfLineConductance_apply (u : ℕ → ℝ≥0) (x y : ℕ) :
    halfLineConductance u x y =
      if y = x + 1 then u x else if x = y + 1 then u y else 0 := by rfl

theorem halfLineConductance_step_right (u : ℕ → ℝ≥0) (x : ℕ) :
    halfLineConductance u x (x + 1) = u x := by
  simp [halfLineConductance_apply]

theorem halfLineConductance_step_left (u : ℕ → ℝ≥0) (x : ℕ) :
    halfLineConductance u (x + 1) x = u x := by
  simp [halfLineConductance_apply, show x ≠ x + 2 by omega]

theorem halfLineConductance_eq_zero_of_abs_ne_one (u : ℕ → ℝ≥0) {x y : ℕ}
    (h1 : y ≠ x + 1) (h2 : x ≠ y + 1) : halfLineConductance u x y = 0 := by
  simp [halfLineConductance_apply, h1, h2]

/-- `halfLineConductance u` is always a locally finite conductance network on `ℕ`. -/
theorem isLocallyFiniteConductance_halfLine (u : ℕ → ℝ≥0) :
    IsLocallyFiniteConductance (halfLineConductance u) := by
  rw [isLocallyFiniteConductance_iff, isConductanceNetwork_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [halfLineConductance]; split_ifs <;> first | rfl | omega
  · refine (({x + 1, x - 1} : Finset ℕ).finite_toSet).subset fun y hy ↦ ?_
    simp only [Function.mem_support, halfLineConductance_apply, ne_eq] at hy
    by_cases h1 : y = x + 1
    · simp [h1]
    · by_cases h2 : x = y + 1
      · simp [show y = x - 1 by omega]
      · simp [h1, h2] at hy

/-- When every edge conductance `u k` is positive, the support graph of `halfLineConductance u` is
connected. -/
theorem connected_conductanceSupportGraph_halfLine {u : ℕ → ℝ≥0} (hu : ∀ k, 0 < u k) :
    (conductanceSupportGraph (halfLineConductance u)).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  have hreach0 : ∀ n : ℕ, (conductanceSupportGraph (halfLineConductance u)).Reachable 0 n := by
    intro n
    induction n with
    | zero => exact SimpleGraph.Reachable.refl 0
    | succ n ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [conductanceSupportGraph_adj]
      exact ⟨by omega, Or.inl (by simpa using hu n)⟩
  exact (hreach0 x).symm.trans (hreach0 y)

/-- Total vertex conductance `π_u(0) = u 0` at the origin `0`. -/
theorem infVertexConductance_halfLine_zero (u : ℕ → ℝ≥0) :
    infVertexConductance (halfLineConductance u) 0 = (u 0 : ℝ) := by
  have hsub : Function.support (halfLineConductance u 0) ⊆ ({1} : Finset ℕ) := fun y hy ↦ by
    simp only [Function.mem_support, halfLineConductance_apply, ne_eq] at hy
    by_cases h1 : y = 1
    · simp [h1]
    · simp [h1] at hy
  rw [infVertexConductance_eq_sum _ 0 hsub, Finset.sum_singleton]
  simp

/-- Total vertex conductance `π_u(k + 1) = u k + u (k + 1)` at `k + 1`. -/
theorem infVertexConductance_halfLine_succ (u : ℕ → ℝ≥0) (k : ℕ) :
    infVertexConductance (halfLineConductance u) (k + 1) = (u k : ℝ) + (u (k + 1) : ℝ) := by
  have hsub : Function.support (halfLineConductance u (k + 1)) ⊆ ({k, k + 2} : Finset ℕ) :=
    fun y hy ↦ by
      simp only [Function.mem_support, halfLineConductance_apply, ne_eq] at hy
      by_cases h1 : y = k + 2
      · simp [h1]
      · by_cases h2 : y = k
        · simp [h2]
        · exact absurd (halfLineConductance_eq_zero_of_abs_ne_one u h1 (by omega))
            (by simpa [Function.mem_support] using hy)
  rw [infVertexConductance_eq_sum _ (k + 1) hsub, Finset.sum_pair (by omega),
    halfLineConductance_step_left, halfLineConductance_step_right]

theorem infVertexConductance_halfLine_pos {u : ℕ → ℝ≥0} (hu : ∀ k, 0 < u k) (x : ℕ) :
    0 < infVertexConductance (halfLineConductance u) x := by
  cases x with
  | zero => rw [infVertexConductance_halfLine_zero]; exact NNReal.coe_pos.mpr (hu 0)
  | succ k =>
    rw [infVertexConductance_halfLine_succ]
    exact add_pos (NNReal.coe_pos.mpr (hu k)) (NNReal.coe_pos.mpr (hu (k + 1)))

/-- Nearest-neighbor Markov kernel on `ℕ` induced by edge conductances `u : ℕ → ℝ≥0`. -/
noncomputable def halfLineKernel (u : ℕ → ℝ≥0) : Kernel ℕ ℕ :=
  infConductanceKernel (halfLineConductance u)

/-- Function-level unfolding of `halfLineKernel`. -/
theorem halfLineKernel_def (u : ℕ → ℝ≥0) :
    halfLineKernel u = infConductanceKernel (halfLineConductance u) := by rfl

@[simp, grind =]
theorem halfLineKernel_apply (u : ℕ → ℝ≥0) (x : ℕ) :
    halfLineKernel u x = infConductanceKernel (halfLineConductance u) x := by rfl

/-- `halfLineKernel u` is a Markov kernel for every `u : ℕ → ℝ≥0`. -/
instance instIsMarkovKernelHalfLineKernel (u : ℕ → ℝ≥0) :
    IsMarkovKernel (halfLineKernel u) := by
  rw [halfLineKernel_def]
  infer_instance

/-- Inverse step ratios `s_0 = 0` and `s_{k+1} = u k / u (k + 1)`. -/
noncomputable def halfLineStepRatio (u : ℕ → ℝ≥0) (k : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | k + 1 => (u k : ℝ) / (u (k + 1) : ℝ)

theorem halfLineStepRatio_def (u : ℕ → ℝ≥0) :
    halfLineStepRatio u = fun k ↦ match k with
      | 0 => 0
      | k + 1 => (u k : ℝ) / (u (k + 1) : ℝ) := by rfl

@[simp, grind =]
theorem halfLineStepRatio_zero (u : ℕ → ℝ≥0) : halfLineStepRatio u 0 = 0 := by rfl

@[simp, grind =]
theorem halfLineStepRatio_succ (u : ℕ → ℝ≥0) (k : ℕ) :
    halfLineStepRatio u (k + 1) = (u k : ℝ) / (u (k + 1) : ℝ) := by rfl

theorem halfLineStepRatio_nonneg (u : ℕ → ℝ≥0) (k : ℕ) : 0 ≤ halfLineStepRatio u k := by
  cases k with
  | zero => rw [halfLineStepRatio_zero]
  | succ m => rw [halfLineStepRatio_succ]; positivity

theorem halfLineStepRatio_pos {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) {k : ℕ} (hk : 1 ≤ k) :
    0 < halfLineStepRatio u k := by
  cases k with
  | zero => omega
  | succ m =>
    rw [halfLineStepRatio_succ]
    exact div_pos (NNReal.coe_pos.mpr (hu m)) (NNReal.coe_pos.mpr (hu (m + 1)))

/-- From `0`, `halfLineKernel u` steps deterministically to `1` whenever `0 < u 0`. -/
theorem halfLineKernel_zero_of_pos {u : ℕ → ℝ≥0} (hu : 0 < u 0) :
    halfLineKernel u 0 = Measure.dirac 1 := by
  have hfin := (isLocallyFiniteConductance_halfLine u).finite_support 0
  have hpos : 0 < infVertexConductance (halfLineConductance u) 0 := by
    rw [infVertexConductance_halfLine_zero]; exact NNReal.coe_pos.mpr hu
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [halfLineKernel_apply, infConductanceKernel_apply_singleton_of_pos hfin hpos y,
    infVertexConductance_halfLine_zero]
  by_cases hy : y = 1
  · subst hy
    rw [Measure.dirac_apply' _ (measurableSet_singleton 1), Set.indicator_of_mem rfl,
      Pi.one_apply, halfLineConductance_step_right, div_self (NNReal.coe_pos.mpr hu).ne',
      ENNReal.ofReal_one]
  · rw [Measure.dirac_apply' _ (measurableSet_singleton y),
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff, eq_comm] using hy),
      halfLineConductance_eq_zero_of_abs_ne_one u hy (by omega), NNReal.coe_zero, zero_div,
      ENNReal.ofReal_zero]

/-- Real transition probability from `k + 1` to `k`. -/
theorem halfLineKernel_succ_real_left {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (k : ℕ) :
    (halfLineKernel u (k + 1)).real {k} =
      halfLineStepRatio u (k + 1) / (1 + halfLineStepRatio u (k + 1)) := by
  have hfin := (isLocallyFiniteConductance_halfLine u).finite_support (k + 1)
  have hpos := infVertexConductance_halfLine_pos hu (k + 1)
  rw [halfLineKernel_apply, infConductanceKernel_real_singleton_of_pos hfin hpos k,
    infVertexConductance_halfLine_succ, halfLineConductance_step_left, halfLineStepRatio_succ]
  have h1 : (0 : ℝ) < (u (k + 1) : ℝ) := NNReal.coe_pos.mpr (hu (k + 1))
  field_simp [h1.ne', hpos.ne']
  ring

/-- Real transition probability from `k + 1` to `k + 2`. -/
theorem halfLineKernel_succ_real_right {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (k : ℕ) :
    (halfLineKernel u (k + 1)).real {k + 2} = 1 / (1 + halfLineStepRatio u (k + 1)) := by
  have hfin := (isLocallyFiniteConductance_halfLine u).finite_support (k + 1)
  have hpos := infVertexConductance_halfLine_pos hu (k + 1)
  rw [halfLineKernel_apply, infConductanceKernel_real_singleton_of_pos hfin hpos (k + 2),
    infVertexConductance_halfLine_succ, halfLineConductance_step_right, halfLineStepRatio_succ]
  have h1 : (0 : ℝ) < (u (k + 1) : ℝ) := NNReal.coe_pos.mpr (hu (k + 1))
  field_simp [h1.ne', hpos.ne']
  ring

theorem halfLineKernel_succ_apply_left {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (k : ℕ) :
    halfLineKernel u (k + 1) {k} =
      ENNReal.ofReal (halfLineStepRatio u (k + 1) / (1 + halfLineStepRatio u (k + 1))) := by
  rw [← halfLineKernel_succ_real_left hu k, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem halfLineKernel_succ_apply_right {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (k : ℕ) :
    halfLineKernel u (k + 1) {k + 2} =
      ENNReal.ofReal (1 / (1 + halfLineStepRatio u (k + 1))) := by
  rw [← halfLineKernel_succ_real_right hu k, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem halfLineKernel_apply_singleton_eq_zero {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j)
    {x y : ℕ} (h1 : y ≠ x + 1) (h2 : x ≠ y + 1) :
    halfLineKernel u x {y} = 0 := by
  have hfin := (isLocallyFiniteConductance_halfLine u).finite_support x
  have hpos := infVertexConductance_halfLine_pos hu x
  rw [halfLineKernel_apply, infConductanceKernel_apply_singleton_of_pos hfin hpos y,
    halfLineConductance_eq_zero_of_abs_ne_one u h1 h2, NNReal.coe_zero, zero_div,
    ENNReal.ofReal_zero]

/-- For `u k = (envWeight r k ω).toNNReal`, the inverse step ratio `s_k` equals `(r k ω)⁻¹` for
`k ≥ 1` whenever `0 < r i ω` for `1 ≤ i ≤ k`. -/
theorem halfLineStepRatio_envWeight {Ω_w : Type*} {r : ℕ → Ω_w → ℝ} {ω : Ω_w} {k : ℕ}
    (hk : 1 ≤ k) (hr : ∀ i ∈ Finset.Icc 1 k, 0 < r i ω) :
    halfLineStepRatio (fun j ↦ (envWeight r j ω).toNNReal) k = (r k ω)⁻¹ := by
  cases k with
  | zero => omega
  | succ m =>
    have hw_m : 0 < envWeight r m ω := envWeight_pos fun i hi ↦
      hr i (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (by omega)⟩)
    have hr_m1 : 0 < r (m + 1) ω := hr (m + 1) (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
    have hw_m1 : 0 < envWeight r (m + 1) ω := by rw [envWeight_succ]; positivity
    rw [halfLineStepRatio_succ, Real.coe_toNNReal _ hw_m.le, Real.coe_toNNReal _ hw_m1.le,
      envWeight_succ]
    field_simp [hw_m.ne', hr_m1.ne']

end HalfLineNetwork

/-! ### 2. Crossing mean, variance, monotonicity, and Condition B deterministic bounds -/

section DeterministicSequences

/-- Auxiliary sequence `η_k(s) = ∑_{j=1}^k ∏_{i=j}^k s_i` satisfying `η_0 = 0`,
`η_{k+1} = s_{k+1} * (1 + η_k)`. -/
def etaSeq (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => s (k + 1) * (1 + etaSeq s k)

theorem etaSeq_def (s : ℕ → ℝ) :
    etaSeq s = Nat.rec 0 (fun k val ↦ s (k + 1) * (1 + val)) := by
  funext k; induction k <;> simp [etaSeq, *]

@[simp, grind =]
theorem etaSeq_zero (s : ℕ → ℝ) : etaSeq s 0 = 0 := by rfl

@[simp, grind =]
theorem etaSeq_succ (s : ℕ → ℝ) (k : ℕ) :
    etaSeq s (k + 1) = s (k + 1) * (1 + etaSeq s k) := by rfl

/-- Explicit sum-of-products formula `η_k(s) = ∑_{j=1}^k ∏_{i=j}^k s_i`. -/
theorem etaSeq_eq_sum_prod (s : ℕ → ℝ) (k : ℕ) :
    etaSeq s k = ∑ j ∈ Finset.Icc 1 k, ∏ i ∈ Finset.Icc j k, s i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [etaSeq_succ, ih, mul_add, mul_one, Finset.mul_sum]
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.Icc_self, Finset.prod_singleton]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k + 1 := (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ k)
    rw [Finset.prod_Icc_succ_top hj_le, mul_comm]

theorem etaSeq_nonneg {s : ℕ → ℝ} (hs : ∀ k ≥ 1, 0 ≤ s k) (k : ℕ) : 0 ≤ etaSeq s k := by
  induction k with
  | zero => simp
  | succ k ih => exact mul_nonneg (hs (k + 1) (by omega)) (by linarith)

theorem etaSeq_pos {s : ℕ → ℝ} (hs : ∀ k ≥ 1, 0 < s k) {k : ℕ} (hk : 1 ≤ k) :
    0 < etaSeq s k := by
  cases k with
  | zero => omega
  | succ m =>
    rw [etaSeq_succ]
    exact mul_pos (hs (m + 1) (by omega))
      (by linarith [etaSeq_nonneg (fun j hj ↦ (hs j hj).le) m])

theorem etaSeq_mono {s s' : ℕ → ℝ} (hs : ∀ k ≥ 1, 0 ≤ s k) (hle : ∀ k ≥ 1, s k ≤ s' k) (k : ℕ) :
    etaSeq s k ≤ etaSeq s' k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ 1 + etaSeq s k := by linarith [etaSeq_nonneg hs k]
    have hs' : 0 ≤ s' (k + 1) := (hs (k + 1) (by omega)).trans (hle (k + 1) (by omega))
    exact mul_le_mul (hle (k + 1) (by omega)) (by linarith) h1 hs'

/-- Exact crossing mean `μ_k(s) = 1 + 2 * η_k(s)`. -/
def meanCross (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 + 2 * etaSeq s k

theorem meanCross_def (s : ℕ → ℝ) :
    meanCross s = fun k ↦ 1 + 2 * etaSeq s k := by rfl

@[simp, grind =]
theorem meanCross_apply (s : ℕ → ℝ) (k : ℕ) :
    meanCross s k = 1 + 2 * etaSeq s k := by rfl

theorem meanCross_zero (s : ℕ → ℝ) : meanCross s 0 = 1 := by simp

theorem meanCross_succ (s : ℕ → ℝ) (k : ℕ) :
    meanCross s (k + 1) = 1 + s (k + 1) * (1 + meanCross s k) := by
  simp only [meanCross_apply, etaSeq_succ]
  ring

/-- Paper formula `\mu_k(w) = 1 + 2 \sum_{j=1}^k \prod_{i=j}^k s_i`. -/
theorem meanCross_eq_sum_prod (s : ℕ → ℝ) (k : ℕ) :
    meanCross s k = 1 + 2 * ∑ j ∈ Finset.Icc 1 k, ∏ i ∈ Finset.Icc j k, s i := by
  rw [meanCross_apply, etaSeq_eq_sum_prod]

theorem meanCross_mono {s s' : ℕ → ℝ} (hs : ∀ k ≥ 1, 0 ≤ s k) (hle : ∀ k ≥ 1, s k ≤ s' k)
    (k : ℕ) : meanCross s k ≤ meanCross s' k := by
  simp only [meanCross_apply]
  linarith [etaSeq_mono hs hle k]

theorem one_le_meanCross {s : ℕ → ℝ} (hs : ∀ k ≥ 1, 0 ≤ s k) (k : ℕ) : 1 ≤ meanCross s k := by
  simp only [meanCross_apply]
  linarith [etaSeq_nonneg hs k]

/-- Exact crossing variance `σ_k^2(s)` via the one-step variance recurrence
`σ_0^2 = 0`, `σ_{k+1}^2 = s_{k+1} σ_k^2 + (s_{k+1} + s_{k+1}^2) (1 + μ_k)^2`. -/
def varCross (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => s (k + 1) * varCross s k +
      (s (k + 1) + s (k + 1) ^ 2) * (1 + meanCross s k) ^ 2

theorem varCross_def (s : ℕ → ℝ) :
    varCross s = Nat.rec 0 (fun k val ↦
      s (k + 1) * val + (s (k + 1) + s (k + 1) ^ 2) * (1 + meanCross s k) ^ 2) := by
  funext k; induction k <;> simp [varCross, *]

@[simp, grind =]
theorem varCross_zero (s : ℕ → ℝ) : varCross s 0 = 0 := by rfl

@[simp, grind =]
theorem varCross_succ (s : ℕ → ℝ) (k : ℕ) :
    varCross s (k + 1) =
      s (k + 1) * varCross s k + (s (k + 1) + s (k + 1) ^ 2) * (1 + meanCross s k) ^ 2 := by
  rfl

/-- Exact match with Eq. `\label{sigma}` (`main__1_.tex` L341, with `j = 0` omitted via
`w_{-1} = 0`):
`σ_k^2 = 4 ∑_{j=1}^k (s_j + s_j^2) (1 + ∑_{ℓ=1}^{j-1} ∏_{m=ℓ}^{j-1} s_m)^2 ∏_{i=j+1}^k s_i`. -/
theorem varCross_eq_sum_prod (s : ℕ → ℝ) (k : ℕ) :
    varCross s k =
      4 * ∑ j ∈ Finset.Icc 1 k,
        (s j + s j ^ 2) * (1 + etaSeq s (j - 1)) ^ 2 * ∏ i ∈ Finset.Icc (j + 1) k, s i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [varCross_succ, ih, meanCross_apply]
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htop : (1 + (1 + 2 * etaSeq s k)) ^ 2 = 4 * (1 + etaSeq s (k + 1 - 1)) ^ 2 := by
      simp only [Nat.add_sub_cancel]; ring
    have hIcc_empty : Finset.Icc (k + 1 + 1) (k + 1) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [hIcc_empty, Finset.prod_empty, mul_one, htop]
    have htail :
        s (k + 1) * (4 * ∑ j ∈ Finset.Icc 1 k,
          (s j + s j ^ 2) * (1 + etaSeq s (j - 1)) ^ 2 * ∏ i ∈ Finset.Icc (j + 1) k, s i) =
        4 * ∑ j ∈ Finset.Icc 1 k,
          (s j + s j ^ 2) * (1 + etaSeq s (j - 1)) ^ 2 *
            ∏ i ∈ Finset.Icc (j + 1) (k + 1), s i := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j + 1 ≤ k + 1 := by simp only [Finset.mem_Icc] at hj; omega
      rw [Finset.prod_Icc_succ_top hj_le]
      ring
    rw [htail]
    ring

theorem varCross_nonneg {s : ℕ → ℝ} (hs : ∀ k ≥ 1, 0 ≤ s k) (k : ℕ) : 0 ≤ varCross s k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [varCross_succ]
    have hs1 := hs (k + 1) (by omega)
    have hsq : 0 ≤ (1 + meanCross s k) ^ 2 := sq_nonneg _
    nlinarith

theorem varCross_mono {s s' : ℕ → ℝ} (hs : ∀ k ≥ 1, 0 ≤ s k) (hle : ∀ k ≥ 1, s k ≤ s' k)
    (k : ℕ) : varCross s k ≤ varCross s' k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [varCross_succ, varCross_succ]
    have hs1 := hs (k + 1) (by omega)
    have hs1' : 0 ≤ s' (k + 1) := hs1.trans (hle (k + 1) (by omega))
    have hμ_ge : 0 ≤ 1 + meanCross s k := by linarith [one_le_meanCross hs k]
    have hμ_le : 1 + meanCross s k ≤ 1 + meanCross s' k := by
      linarith [meanCross_mono hs hle k]
    have h1 : s (k + 1) * varCross s k ≤ s' (k + 1) * varCross s' k :=
      mul_le_mul (hle (k + 1) (by omega)) ih (varCross_nonneg hs k) hs1'
    have h2 : s (k + 1) + s (k + 1) ^ 2 ≤ s' (k + 1) + s' (k + 1) ^ 2 := by
      nlinarith [hle (k + 1) (by omega)]
    have h3 : (1 + meanCross s k) ^ 2 ≤ (1 + meanCross s' k) ^ 2 := by nlinarith
    have h4 : (s (k + 1) + s (k + 1) ^ 2) * (1 + meanCross s k) ^ 2 ≤
        (s' (k + 1) + s' (k + 1) ^ 2) * (1 + meanCross s' k) ^ 2 :=
      mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
    exact add_le_add h1 h4

/-- Paper's `\label{eqstar}` uniform bound (`main__1_.tex` L407): if `0 ≤ s_i ≤ 1 / c_i` for all
`i ≥ 1` where `c_i → cLim > 1`, then `η_k(s) ≤ C₀` and `μ_k(s) ≤ 1 + 2 * C₀` uniformly in `k`. -/
theorem etaSeq_le_of_le_inv_seq {c : ℕ → ℝ} {cLim : ℝ} (hcLim : 1 < cLim)
    (hc_tend : Tendsto c atTop (𝓝 cLim)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (s : ℕ → ℝ),
      (∀ i ≥ 1, 0 ≤ s i) → (∀ i ≥ 1, s i ≤ (c i)⁻¹) →
      ∀ k, etaSeq s k ≤ C₀ ∧ meanCross s k ≤ 1 + 2 * C₀ := by
  let ρ₀ : ℝ := 2 / (1 + cLim)
  have hc1_pos : 0 < 1 + cLim := by linarith
  have hρ_pos : 0 < ρ₀ := by dsimp only [ρ₀]; positivity
  have hρ_lt : ρ₀ < 1 := by dsimp only [ρ₀]; rw [div_lt_one hc1_pos]; linarith
  have hinv_lt : cLim⁻¹ < ρ₀ := by
    have hc_pos_lim : 0 < cLim := zero_lt_one.trans hcLim
    rw [inv_lt_comm₀ hc_pos_lim hρ_pos]
    dsimp only [ρ₀]
    rw [inv_div]
    linarith
  have hinv_tend : Tendsto (fun i : ℕ ↦ (c i)⁻¹) atTop (𝓝 cLim⁻¹) :=
    hc_tend.inv₀ (zero_lt_one.trans hcLim).ne'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hinv_tend.eventually (gt_mem_nhds hinv_lt))
  let i₀ : ℕ := max N₀ 1
  let M : ℝ := max 1 (Finset.sup' (Finset.Icc 1 i₀) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,
    le_max_right N₀ 1⟩⟩ fun i ↦ (c i)⁻¹)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_bound : ∀ i, 1 ≤ i → i ≤ i₀ → (c i)⁻¹ ≤ M := fun i hi1 hii0 ↦
    (Finset.le_sup' (fun j ↦ (c j)⁻¹) (Finset.mem_Icc.mpr ⟨hi1, hii0⟩)).trans (le_max_right _ _)
  let C₀ : ℝ := (i₀ : ℝ) * M ^ i₀ + 1 / (1 - ρ₀)
  have hC₀_nn : 0 ≤ C₀ := by
    refine add_nonneg (mul_nonneg (Nat.cast_nonneg i₀) (pow_nonneg (by linarith) i₀)) ?_
    exact div_nonneg zero_le_one (by linarith)
  refine ⟨C₀, hC₀_nn, fun s hs0 hsc k ↦ ?_⟩
  have hs_le_M : ∀ i, 1 ≤ i → i ≤ i₀ → s i ≤ M := fun i hi1 hii0 ↦
    (hsc i hi1).trans (hM_bound i hi1 hii0)
  have hs_le_ρ : ∀ i, i₀ ≤ i → s i ≤ ρ₀ := fun i hii0 ↦
    (hsc i ((le_max_right N₀ 1).trans hii0)).trans
      (hN₀ i ((le_max_left N₀ 1).trans hii0)).le
  have hprod_le_M : ∀ j ∈ Finset.Icc 1 k, j ≤ i₀ → ∏ i ∈ Finset.Icc j k, s i ≤ M ^ i₀ := by
    intro j hj hj_le
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hsplit : Finset.Icc j k = Finset.Icc j (min k i₀) ∪ Finset.Icc (i₀ + 1) k := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc j (min k i₀)) (Finset.Icc (i₀ + 1) k) := by
      rw [Finset.disjoint_left]; intro i ha hb; simp at ha hb; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hp1 : ∏ i ∈ Finset.Icc j (min k i₀), s i ≤ M ^ i₀ := by
      have hcard : (Finset.Icc j (min k i₀)).card ≤ i₀ := by rw [Nat.card_Icc]; omega
      calc ∏ i ∈ Finset.Icc j (min k i₀), s i
          ≤ ∏ _i ∈ Finset.Icc j (min k i₀), M := Finset.prod_le_prod₀
            (fun i hi ↦ hs0 i (hj1.trans (Finset.mem_Icc.mp hi).1))
            (fun i hi ↦ hs_le_M i (hj1.trans (Finset.mem_Icc.mp hi).1)
              ((Finset.mem_Icc.mp hi).2.trans (min_le_right _ _)))
        _ = M ^ (Finset.Icc j (min k i₀)).card := Finset.prod_const _
        _ ≤ M ^ i₀ := pow_le_pow_right₀ hM_ge1 hcard
    have hp2_le : ∏ i ∈ Finset.Icc (i₀ + 1) k, s i ≤ 1 := by
      calc ∏ i ∈ Finset.Icc (i₀ + 1) k, s i
          ≤ ∏ _i ∈ Finset.Icc (i₀ + 1) k, ρ₀ := Finset.prod_le_prod₀
            (fun i hi ↦ hs0 i (by simp only [Finset.mem_Icc] at hi; omega))
            (fun i hi ↦ hs_le_ρ i (by simp only [Finset.mem_Icc] at hi; omega))
        _ = ρ₀ ^ (Finset.Icc (i₀ + 1) k).card := Finset.prod_const _
        _ ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt.le
    exact (mul_le_mul_of_nonneg_left hp2_le
      (Finset.prod_nonneg fun i hi ↦ hs0 i (hj1.trans (Finset.mem_Icc.mp hi).1))).trans
      (by simpa only [mul_one] using hp1)
  have hprod_gt : ∀ j ∈ Finset.Icc 1 k, i₀ < j →
      ∏ i ∈ Finset.Icc j k, s i ≤ ρ₀ ^ (k + 1 - j) := by
    intro j hj hj_gt
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hcard : (Finset.Icc j k).card = k + 1 - j := Nat.card_Icc j k
    calc ∏ i ∈ Finset.Icc j k, s i
        ≤ ∏ _i ∈ Finset.Icc j k, ρ₀ := Finset.prod_le_prod₀
          (fun i hi ↦ hs0 i (hj1.trans (Finset.mem_Icc.mp hi).1))
          (fun i hi ↦ hs_le_ρ i (hj_gt.le.trans (Finset.mem_Icc.mp hi).1))
      _ = ρ₀ ^ (Finset.Icc j k).card := Finset.prod_const _
      _ = ρ₀ ^ (k + 1 - j) := by rw [hcard]
  have hsplit_j : Finset.Icc 1 k =
      (Finset.Icc 1 k).filter (· ≤ i₀) ∪ (Finset.Icc 1 k).filter (i₀ < ·) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
  have hdisj_j : Disjoint ((Finset.Icc 1 k).filter (· ≤ i₀))
      ((Finset.Icc 1 k).filter (i₀ < ·)) := by
    rw [Finset.disjoint_left]; intro j ha hb; simp at ha hb; omega
  have hsum1 : ∑ j ∈ (Finset.Icc 1 k).filter (· ≤ i₀), ∏ i ∈ Finset.Icc j k, s i ≤
      (i₀ : ℝ) * M ^ i₀ := by
    have hsub : (Finset.Icc 1 k).filter (· ≤ i₀) ⊆ Finset.Icc 1 i₀ := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; exact ⟨hj.1.1, hj.2⟩
    have hcard : ((Finset.Icc 1 k).filter (· ≤ i₀)).card ≤ i₀ := by
      calc ((Finset.Icc 1 k).filter (· ≤ i₀)).card ≤ (Finset.Icc 1 i₀).card :=
            Finset.card_le_card hsub
        _ = i₀ := by rw [Nat.card_Icc]; omega
    calc ∑ j ∈ (Finset.Icc 1 k).filter (· ≤ i₀), ∏ i ∈ Finset.Icc j k, s i
        ≤ ∑ _j ∈ (Finset.Icc 1 k).filter (· ≤ i₀), M ^ i₀ := Finset.sum_le_sum fun j hj ↦
          hprod_le_M j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
      _ = (((Finset.Icc 1 k).filter (· ≤ i₀)).card : ℝ) * M ^ i₀ := by simp
      _ ≤ (i₀ : ℝ) * M ^ i₀ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hsum2 : ∑ j ∈ (Finset.Icc 1 k).filter (i₀ < ·), ∏ i ∈ Finset.Icc j k, s i ≤
      1 / (1 - ρ₀) := by
    have hle_pow : ∑ j ∈ (Finset.Icc 1 k).filter (i₀ < ·), ∏ i ∈ Finset.Icc j k, s i ≤
        ∑ j ∈ (Finset.Icc 1 k).filter (i₀ < ·), ρ₀ ^ (k + 1 - j) :=
      Finset.sum_le_sum fun j hj ↦
        hprod_gt j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    have hinj : ∑ j ∈ (Finset.Icc 1 k).filter (i₀ < ·), ρ₀ ^ (k + 1 - j) ≤
        ∑ m ∈ Finset.range (k + 1), ρ₀ ^ m := by
      refine Finset.sum_le_sum_of_injOn (fun j ↦ k + 1 - j) ?_
        (Finset.image_subset_iff.mpr fun j hj ↦ ?_) (fun _ _ ↦ le_rfl)
        fun m _ _ ↦ pow_nonneg hρ_pos.le m
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
        dsimp only at hab; omega
      · simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        simp only [Finset.mem_range]; omega
    have hgeom : ∑ m ∈ Finset.range (k + 1), ρ₀ ^ m ≤ 1 / (1 - ρ₀) := by
      rw [geom_sum_eq hρ_lt.ne]
      have h1ρ : 0 < 1 - ρ₀ := by linarith
      have hρ1 : ρ₀ - 1 ≠ 0 := by linarith
      calc (ρ₀ ^ (k + 1) - 1) / (ρ₀ - 1) = (1 - ρ₀ ^ (k + 1)) / (1 - ρ₀) := by
            field_simp [h1ρ.ne', hρ1]; ring
        _ ≤ 1 / (1 - ρ₀) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_pos.le (k + 1)])
            h1ρ.le
    exact hle_pow.trans (hinj.trans hgeom)
  have hη : etaSeq s k ≤ C₀ := by
    rw [etaSeq_eq_sum_prod, hsplit_j, Finset.sum_union hdisj_j]
    exact add_le_add hsum1 hsum2
  exact ⟨hη, by rw [meanCross_apply]; linarith⟩

/-- Deterministic variance sequence `B_k = varCross (fun i ↦ (c i)⁻¹) k`. -/
noncomputable def deterministicVarianceBound (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  varCross (fun i ↦ (c i)⁻¹) k

theorem deterministicVarianceBound_def (c : ℕ → ℝ) :
    deterministicVarianceBound c = fun k ↦ varCross (fun i ↦ (c i)⁻¹) k := by rfl

@[simp, grind =]
theorem deterministicVarianceBound_apply (c : ℕ → ℝ) (k : ℕ) :
    deterministicVarianceBound c k = varCross (fun i ↦ (c i)⁻¹) k := by rfl

private lemma partialProd_pos {c : ℕ → ℝ} (hc_pos : ∀ i ≥ 1, 0 < c i) (n : ℕ) :
    0 < ∏ i ∈ Finset.Icc 1 n, c i :=
  Finset.prod_pos fun i hi ↦ hc_pos i (Finset.mem_Icc.mp hi).1

private lemma partialProd_tendsto_atTop {c : ℕ → ℝ} {cLim : ℝ} (hcLim : 1 < cLim)
    (hc_pos : ∀ i ≥ 1, 0 < c i) (hc_tend : Tendsto c atTop (𝓝 cLim)) :
    Tendsto (fun n ↦ ∏ i ∈ Finset.Icc 1 n, c i) atTop atTop := by
  let P : ℕ → ℝ := fun n ↦ ∏ i ∈ Finset.Icc 1 n, c i
  let r : ℝ := (1 + cLim) / 2
  have hr : 1 < r := by dsimp only [r]; linarith
  have hr_lt : r < cLim := by dsimp only [r]; linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hc_tend.eventually (lt_mem_nhds hr_lt))
  let N : ℕ := max N₀ 1
  have hP_ge : ∀ m : ℕ, P N * r ^ m ≤ P (N + m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc]
      have hsucc : P (N + m + 1) = P (N + m) * c (N + m + 1) := by
        dsimp only [P]
        rw [Finset.prod_Icc_succ_top (by omega)]
      have hc_ge : r ≤ c (N + m + 1) :=
        (hN₀ (N + m + 1) ((le_max_left N₀ 1).trans (by omega))).le
      calc P N * r ^ (m + 1) = (P N * r ^ m) * r := by rw [pow_succ]; ring
        _ ≤ P (N + m) * c (N + m + 1) :=
          mul_le_mul ih hc_ge (by positivity) (partialProd_pos hc_pos (N + m)).le
        _ = P (N + m + 1) := hsucc.symm
  have hpow : Tendsto (fun m ↦ P N * r ^ m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop (partialProd_pos hc_pos N)
  have hshift : Tendsto (fun m ↦ P (N + m)) atTop atTop :=
    tendsto_atTop_mono hP_ge hpow
  exact (tendsto_add_atTop_iff_nat N).mp (hshift.congr fun m ↦ congrArg P (Nat.add_comm N m))

private lemma etaSeq_inv_tendsto_of_tendsto {c : ℕ → ℝ} {cLim : ℝ} (hcLim : 1 < cLim)
    (hc_pos : ∀ i ≥ 1, 0 < c i) (hc_tend : Tendsto c atTop (𝓝 cLim)) :
    Tendsto (fun k ↦ etaSeq (fun i ↦ (c i)⁻¹) k) atTop (𝓝 (1 / (cLim - 1))) := by
  let P : ℕ → ℝ := fun n ↦ ∏ i ∈ Finset.Icc 1 n, c i
  have hP_pos : ∀ n, 0 < P n := partialProd_pos hc_pos
  have hP_succ : ∀ n, P (n + 1) = P n * c (n + 1) := fun n ↦ by
    dsimp only [P]; rw [Finset.prod_Icc_succ_top (by omega)]
  have hP_ratio : Tendsto (fun n ↦ P (n + 1) / P n) atTop (𝓝 cLim) := by
    refine ((tendsto_add_atTop_iff_nat 1).mpr hc_tend).congr'
      (Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [hP_succ, mul_div_cancel_left₀ _ (hP_pos n).ne']
  have hsum_ratio := tendsto_div_sum_Icc_of_one_le (fun n _ ↦ hP_pos n) hcLim.le hP_ratio
  have hc_lim_ne : cLim ≠ 0 := (zero_lt_one.trans hcLim).ne'
  have hc_sub_ne : cLim - 1 ≠ 0 := by linarith
  have htarget : ((cLim - 1) / cLim)⁻¹ - 1 + 0 = 1 / (cLim - 1) := by
    field_simp [hc_lim_ne, hc_sub_ne]; ring
  have hinv_ratio : Tendsto (fun n ↦ (∑ k ∈ Finset.Icc 1 n, P k) / P n) atTop
      (𝓝 (((cLim - 1) / cLim)⁻¹)) :=
    (hsum_ratio.inv₀ (div_pos (by linarith) (zero_lt_one.trans hcLim)).ne').congr fun n ↦ by
      simp only [inv_div]
  have hinvP : Tendsto (fun n ↦ (P n)⁻¹) atTop (𝓝 0) :=
    (partialProd_tendsto_atTop hcLim hc_pos hc_tend).inv_tendsto_atTop
  have hcomb := (hinv_ratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).add hinvP
  rw [htarget] at hcomb
  refine hcomb.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hPn_ne : P n ≠ 0 := (hP_pos n).ne'
  have hbij : etaSeq (fun i ↦ (c i)⁻¹) n = (∑ k ∈ Finset.Icc 0 (n - 1), P k) / P n := by
    rw [etaSeq_eq_sum_prod, Finset.sum_div]
    refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun k hk ↦ ⟨k + 1, ?_, by omega⟩) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_Icc] at ha hb; omega
    · simp only [Finset.mem_Icc] at hk ⊢; omega
    · simp only [Finset.mem_Icc] at hj
      have hIcc : Finset.Icc 1 n = Finset.Icc 1 (j - 1) ∪ Finset.Icc j n := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (j - 1)) (Finset.Icc j n) := by
        rw [Finset.disjoint_left]; intro i ha hb; simp at ha hb; omega
      have hP_fact : P n = P (j - 1) * ∏ i ∈ Finset.Icc j n, c i := by
        dsimp only [P]; rw [hIcc, Finset.prod_union hdisj]
      have hsub_ne : (∏ i ∈ Finset.Icc j n, c i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i hi ↦
          (hc_pos i (hj.1.trans (Finset.mem_Icc.mp hi).1)).ne'
      rw [Finset.prod_inv_distrib, hP_fact]
      field_simp [(hP_pos (j - 1)).ne', hsub_ne]
  have hsplit0 : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplitn : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hP0 : P 0 = 1 := by simp [P]
  dsimp only
  rw [hbij, hsplit0, Finset.sum_insert (by simp), hP0, hsplitn, Finset.sum_insert (by simp; omega)]
  field_simp [hPn_ne]
  ring

/-- Uniform deterministic Condition B variance bound `\sup_k B_k < ∞` (`main__1_.tex` L398–401,
419): if `c_n > 0` for `n ≥ 1` and `c_n → cLim > 1`, then `deterministicVarianceBound c` is
uniformly bounded above across all `k : ℕ`. -/
theorem deterministicVarianceBound_bdd {c : ℕ → ℝ} {cLim : ℝ} (hcLim : 1 < cLim)
    (hc_pos : ∀ i ≥ 1, 0 < c i) (hc_tend : Tendsto c atTop (𝓝 cLim)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, deterministicVarianceBound c k ≤ B := by
  let P : ℕ → ℝ := fun n ↦ ∏ i ∈ Finset.Icc 1 n, c i
  let C : ℕ → ℝ := etaSeq (fun i ↦ (c i)⁻¹)
  let a : ℕ → ℝ := fun j ↦ (1 + c j) * C j ^ 2 * P j
  have hc_inv_pos : ∀ i ≥ 1, 0 < (c i)⁻¹ := fun i hi ↦ inv_pos.mpr (hc_pos i hi)
  have hC_pos : ∀ j ≥ 1, 0 < C j := fun j hj ↦ etaSeq_pos hc_inv_pos hj
  have ha_pos : ∀ j ≥ 1, 0 < a j := fun j hj ↦ by
    dsimp only [a]
    exact mul_pos (mul_pos (by linarith [hc_pos j hj]) (sq_pos_of_pos (hC_pos j hj)))
      (partialProd_pos hc_pos j)
  have hC_tend : Tendsto C atTop (𝓝 (1 / (cLim - 1))) :=
    etaSeq_inv_tendsto_of_tendsto hcLim hc_pos hc_tend
  have hcLim1 : 0 < 1 / (cLim - 1) := div_pos zero_lt_one (by linarith)
  have hfc_tend : Tendsto (fun j ↦ (1 + c j) * C j ^ 2) atTop
      (𝓝 ((1 + cLim) * (1 / (cLim - 1)) ^ 2)) :=
    (tendsto_const_nhds.add hc_tend).mul (hC_tend.pow 2)
  have hfc_pos : (1 + cLim) * (1 / (cLim - 1)) ^ 2 ≠ 0 :=
    (mul_pos (by linarith) (sq_pos_of_pos hcLim1)).ne'
  have ha_ratio : Tendsto (fun j ↦ a (j + 1) / a j) atTop (𝓝 cLim) := by
    have hq := (((tendsto_add_atTop_iff_nat 1).mpr hfc_tend).div hfc_tend hfc_pos).mul
      ((tendsto_add_atTop_iff_nat 1).mpr hc_tend)
    rw [div_self hfc_pos, one_mul] at hq
    refine hq.congr' ((eventually_ge_atTop 1).mono fun j hj ↦ ?_)
    have hP_succ : P (j + 1) = P j * c (j + 1) := by
      dsimp only [P]; rw [Finset.prod_Icc_succ_top (by omega)]
    dsimp only [a]
    simp only [Pi.div_apply]
    rw [hP_succ]
    have hPj : P j ≠ 0 := (partialProd_pos hc_pos j).ne'
    have h1cj : (1 + c j) * C j ^ 2 ≠ 0 :=
      (mul_pos (by linarith [hc_pos j hj]) (sq_pos_of_pos (hC_pos j hj))).ne'
    field_simp [hPj, h1cj]
  have ha_sum := tendsto_div_sum_Icc_of_one_le ha_pos hcLim.le ha_ratio
  have hsum_inv : Tendsto (fun k ↦ (∑ j ∈ Finset.Icc 1 k, a j) / a k) atTop
      (𝓝 (((cLim - 1) / cLim)⁻¹)) :=
    (ha_sum.inv₀ (div_pos (by linarith) (zero_lt_one.trans hcLim)).ne').congr fun k ↦ by
      simp only [inv_div]
  have hB_lim : Tendsto (deterministicVarianceBound c) atTop
      (𝓝 (4 * (((cLim - 1) / cLim)⁻¹ * ((1 + cLim) * (1 / (cLim - 1)) ^ 2)))) := by
    refine ((hsum_inv.mul hfc_tend).const_mul 4).congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hB_eq : deterministicVarianceBound c k = 4 * (∑ j ∈ Finset.Icc 1 k, a j) / P k := by
      rw [deterministicVarianceBound_apply, varCross_eq_sum_prod]
      have hsummand : ∀ j ∈ Finset.Icc 1 k,
          ((c j)⁻¹ + (c j)⁻¹ ^ 2) * (1 + C (j - 1)) ^ 2 * ∏ i ∈ Finset.Icc (j + 1) k, (c i)⁻¹ =
            a j / P k := fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj
        have hCj : C j = (c j)⁻¹ * (1 + C (j - 1)) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          exact etaSeq_succ _ m
        have hIcc : Finset.Icc 1 k = Finset.Icc 1 j ∪ Finset.Icc (j + 1) k := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) k) := by
          rw [Finset.disjoint_left]; intro i ha hb; simp at ha hb; omega
        have hP_fact : P k = P j * ∏ i ∈ Finset.Icc (j + 1) k, c i := by
          dsimp only [P]; rw [hIcc, Finset.prod_union hdisj]
        have hsub_ne : (∏ i ∈ Finset.Icc (j + 1) k, c i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i hi ↦
            (hc_pos i (by simp only [Finset.mem_Icc] at hi; omega)).ne'
        rw [Finset.prod_inv_distrib, hP_fact, inv_eq_one_div]
        have hcj_ne : c j ≠ 0 := (hc_pos j hj.1).ne'
        have hPj_ne : P j ≠ 0 := (partialProd_pos hc_pos j).ne'
        dsimp only [a]
        rw [hCj]
        field_simp [hcj_ne, hPj_ne, hsub_ne]
        ring
      rw [Finset.sum_congr rfl hsummand, ← Finset.sum_div, mul_div_assoc]
    rw [hB_eq]
    dsimp only [a]
    have hPk_ne : P k ≠ 0 := (partialProd_pos hc_pos k).ne'
    have h1c_ne : 1 + c k ≠ 0 := by linarith [hc_pos k hk]
    have hCk_ne : C k ≠ 0 := (hC_pos k hk).ne'
    field_simp [hPk_ne, h1c_ne, hCk_ne]
  obtain ⟨B, hB⟩ := hB_lim.bddAbove_range
  refine ⟨max B 0, le_max_right B 0, fun k ↦ (hB (Set.mem_range_self k)).trans (le_max_left B 0)⟩

end DeterministicSequences

end Papers.arxiv_2609_30648
