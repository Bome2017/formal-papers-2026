module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou,
   Tong Zhang, "StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large
   Language Models", arXiv:2604.15416 (v2), https://arxiv.org/abs/2604.15416. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15416.Defs
public import Papers.arxiv_2604_15416.StochasticSign
public import Papers.arxiv_2604_15416.ConvexUpper
public import Papers.arxiv_2604_15416.ConvexLower
public import Papers.arxiv_2604_15416.Stationarity
public import PaperLib.Optimization.NonsmoothOptimization.RandomScaling
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Non-smooth Non-convex StoSignSGD with Uniform Random Scaling (Goldstein Stationarity)

Formalization of Algorithm 3 (`alg:nonconvex-stosignsgd-uniform`), the uniform line-segment FTC
step identity, block diameter and Goldstein feasibility bounds (`eq:Sk-diam-as`), and the
convergence rates (`thm:nonconvex-bound-unif`) for `arXiv:2604.15416v2`.

## Main declarations

- `nonconvexUnifDeltaTraj`, `nonconvexUnifIterTraj`, `nonconvexUnifEvalPoint`,
  `nonconvexUnifBlockAvg`: Algorithm 3 trajectories and block-averaged output iterates.
- `grad_eval_memLp_two_of_condExp`, `grad_eval_l2_stats_of_condExp`, `nonconvex_unif_ftc_step`:
  automatic `L^2(P)` / variance bounds and uniform line-segment step identity under
  `IsWellBehaved f`, `HasCoordGradHistBound`, and uniform random scaling.
- `nonconvex_unif_diam_le`, `nonconvex_unif_feasible`: block `ℓ_∞`-diameter bound `N * D_∞` and
  uniform Goldstein feasibility certificate.
- `nonconvex_bound_unif_general`, `thm_nonconvex_bound_unif`,
  `thm_nonconvex_bound_unif_literal_N`: general convergence rate, repaired
  `N = ⌈441 ‖L‖₁² / (4 ε²)⌉` complexity theorem, and literal `N = ⌈81 ‖L‖₁² / (4 ε²)⌉`
  `(17 / 9) ε` stationarity theorem.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2604.15416v2`):
- Appendix D (`arxiv.tex:1507-1589`): `\label{thm:nonconvex-bound-unif}`,
  `\label{alg:nonconvex-stosignsgd-uniform}`, `\label{eq:pre-bound-as}`, `\label{eq:Sk-diam-as}`.

## Formalization notes

In `thm:nonconvex-bound-unif` (`arxiv.tex:1510`), the theorem statement writes
`N = ⌈81 ‖L‖₁² / (4 ε²)⌉`, whereas the proof (`arxiv.tex:1588`) uses `N = ⌈441 ‖L‖₁² / (4 ε²)⌉`
to achieve `(1 / 3) ε + (2 / 3) ε = ε` and the constant `1323 = 3 * 441`. We prove both the
repaired `ε`-bound (`thm_nonconvex_bound_unif`) and the `(17 / 9) ε`-bound for the literal
parameter choice (`thm_nonconvex_bound_unif_literal_N`). See
`Papers/arxiv-2604.15416/README.md#formalization-notes` for details.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2604_15416

open scoped Papers.arxiv_2604_15416

private abbrev RVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Algorithm 3: Non-smooth Non-convex StoSignSGD with Uniform Random Scaling -/

section Algorithm3

/-- Index arithmetic helper for `k * N + j < K * N`. -/
theorem nonconvexUnif_block_idx_lt {K N : ℕ} (k : Fin K) (j : Fin N) :
    k.1 * N + j.1 < K * N :=
  (Nat.add_lt_add_left j.2 (k.1 * N)).trans_le
    ((Nat.succ_mul k.1 N).symm ▸ Nat.mul_le_mul_right N k.2)

/-- Direction trajectory `(Δ_{t+1}, G_t)` of Algorithm 3 (`alg:nonconvex-stosignsgd-uniform`),
instantiating `onlineStoSignSGDTraj` on `boxBall DInf` with `η _ = 2 * DInf / √N`. -/
def nonconvexUnifDeltaTraj {d : ℕ} (DInf : ℝ) (N : ℕ)
    (Δ₀ : EuclideanSpace ℝ (Fin d)) (g n : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  onlineStoSignSGDTraj (boxBall DInf) Δ₀ g (fun _ ↦ 2 * DInf / Real.sqrt N) n

theorem nonconvexUnifDeltaTraj_def {d : ℕ} (DInf : ℝ) (N : ℕ)
    (Δ₀ : EuclideanSpace ℝ (Fin d)) (g n : ℕ → EuclideanSpace ℝ (Fin d)) :
    nonconvexUnifDeltaTraj DInf N Δ₀ g n =
      onlineStoSignSGDTraj (boxBall DInf) Δ₀ g (fun _ ↦ 2 * DInf / Real.sqrt N) n := by
  rfl

@[simp]
theorem nonconvexUnifDeltaTraj_zero {d : ℕ} (DInf : ℝ) (N : ℕ)
    (Δ₀ : EuclideanSpace ℝ (Fin d)) (g n : ℕ → EuclideanSpace ℝ (Fin d)) :
    nonconvexUnifDeltaTraj DInf N Δ₀ g n 0 = (Δ₀, 0) := by
  rw [nonconvexUnifDeltaTraj_def, onlineStoSignSGDTraj_zero]

@[simp]
theorem nonconvexUnifDeltaTraj_succ {d : ℕ} (DInf : ℝ) (N : ℕ)
    (Δ₀ : EuclideanSpace ℝ (Fin d)) (g n : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    nonconvexUnifDeltaTraj DInf N Δ₀ g n (t + 1) =
      onlineStoSignSGDStep (boxBall DInf) (nonconvexUnifDeltaTraj DInf N Δ₀ g n t)
        (g t) (2 * DInf / Real.sqrt N) (n t) := by
  rw [nonconvexUnifDeltaTraj_def, onlineStoSignSGDTraj_succ, ← nonconvexUnifDeltaTraj_def]

theorem nonconvexUnifDeltaTraj_fst_mem_boxBall {d : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf)
    (N : ℕ) {Δ₀ : EuclideanSpace ℝ (Fin d)} (hΔ₀ : Δ₀ ∈ boxBall DInf)
    (g n : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (nonconvexUnifDeltaTraj DInf N Δ₀ g n t).1 ∈ boxBall DInf := by
  have hX : IsConvexDomain (boxBall (d := d) DInf) (2 * DInf) := by
    simpa using isConvexDomain_boxBall (d := d) (mul_nonneg zero_le_two hD)
  rw [nonconvexUnifDeltaTraj_def, onlineStoSignSGDTraj_def]
  exact onlineStoSignSGDTrajFrom_mem hX hΔ₀ _ _ _ t

/-- Primal iterate sequence `x t` of Algorithm 3 (`0 ↦ x₀`, `t + 1 ↦ x t + δ t`). -/
def nonconvexUnifIterTraj {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (δ : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d) :=
  unrollTraj (fun t x ↦ x + δ t) x₀

theorem nonconvexUnifIterTraj_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (δ : ℕ → EuclideanSpace ℝ (Fin d)) :
    nonconvexUnifIterTraj x₀ δ = unrollTraj (fun t x ↦ x + δ t) x₀ := by
  rfl

@[simp]
theorem nonconvexUnifIterTraj_zero {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (δ : ℕ → EuclideanSpace ℝ (Fin d)) :
    nonconvexUnifIterTraj x₀ δ 0 = x₀ := by
  rw [nonconvexUnifIterTraj_def, unrollTraj_zero]

@[simp]
theorem nonconvexUnifIterTraj_succ {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (δ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    nonconvexUnifIterTraj x₀ δ (t + 1) = nonconvexUnifIterTraj x₀ δ t + δ t := by
  rw [nonconvexUnifIterTraj_def, unrollTraj_succ, ← nonconvexUnifIterTraj_def]

theorem nonconvexUnifIterTraj_mem_boxAround {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {δ : ℕ → EuclideanSpace ℝ (Fin d)} {DInf : ℝ}
    (t : ℕ) (hδ : ∀ m < t, δ m ∈ boxBall DInf) :
    nonconvexUnifIterTraj x₀ δ t ∈ boxAround x₀ ((t : ℝ) * DInf) := by
  induction t with
  | zero => simp
  | succ k ih =>
      have hk := ih fun m hm ↦ hδ m (Nat.lt_succ_of_lt hm)
      have hdk := hδ k (Nat.lt_succ_self k)
      rw [mem_boxAround_iff] at hk ⊢
      rw [mem_boxBall_iff] at hdk
      intro i
      rw [nonconvexUnifIterTraj_succ, PiLp.add_apply]
      calc |nonconvexUnifIterTraj x₀ δ k i + δ k i - x₀ i|
          = |(nonconvexUnifIterTraj x₀ δ k i - x₀ i) + δ k i| := by ring_nf
        _ ≤ |nonconvexUnifIterTraj x₀ δ k i - x₀ i| + |δ k i| := abs_add_le _ _
        _ ≤ (k : ℝ) * DInf + DInf := add_le_add (hk i) (hdk i)
        _ = ((k + 1 : ℕ) : ℝ) * DInf := by push_cast; ring

/-- Randomized line-segment query point `w_t = x t + s t • δ t`. -/
def nonconvexUnifEvalPoint {d T : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d))
    (δ : Fin T → EuclideanSpace ℝ (Fin d)) (s : Fin T → ℝ) (t : Fin T) :
    EuclideanSpace ℝ (Fin d) :=
  x t.1 + s t • δ t

theorem nonconvexUnifEvalPoint_def {d T : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d))
    (δ : Fin T → EuclideanSpace ℝ (Fin d)) (s : Fin T → ℝ) (t : Fin T) :
    nonconvexUnifEvalPoint x δ s t = x t.1 + s t • δ t := by
  rfl

@[simp]
theorem nonconvexUnifEvalPoint_apply {d T : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d))
    (δ : Fin T → EuclideanSpace ℝ (Fin d)) (s : Fin T → ℝ) (t : Fin T) (i : Fin d) :
    nonconvexUnifEvalPoint x δ s t i = x t.1 i + s t * δ t i := by
  rfl

/-- Block average iterate `w̄^k = (1 / N) ∑_{j < N} w_{k N + j}`. -/
def nonconvexUnifBlockAvg {d : ℕ} (K N : ℕ) (w : Fin (K * N) → EuclideanSpace ℝ (Fin d))
    (k : Fin K) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ j : Fin N, w ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩

theorem nonconvexUnifBlockAvg_def {d : ℕ} (K N : ℕ)
    (w : Fin (K * N) → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    nonconvexUnifBlockAvg K N w k =
      (N : ℝ)⁻¹ • ∑ j : Fin N, w ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ := by
  rfl

@[simp]
theorem nonconvexUnifBlockAvg_apply {d : ℕ} (K N : ℕ)
    (w : Fin (K * N) → EuclideanSpace ℝ (Fin d)) (k : Fin K) (i : Fin d) :
    nonconvexUnifBlockAvg K N w k i =
      (N : ℝ)⁻¹ * ∑ j : Fin N, w ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ i := by
  rw [nonconvexUnifBlockAvg_def, PiLp.smul_apply, smul_eq_mul]
  simp [Finset.sum_apply]

end Algorithm3

/-! ### Internal measurability, trajectory-shift, and `L^2` conditional expectation helpers -/

section Helpers

private lemma lpNorm_sum_le {d : ℕ} {ι : Type*} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (s : Finset ι) (v : ι → RVec d) :
    Convex.lpNorm q (∑ j ∈ s, v j) ≤ ∑ j ∈ s, Convex.lpNorm q (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      exact (Convex.lpNorm_add_le hq _ _).trans (add_le_add le_rfl ih)

private lemma measurable_real_sign : Measurable Real.sign := by
  rw [show Real.sign = fun r : ℝ ↦ if r < 0 then -1 else if 0 < r then 1 else 0 from rfl]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

private lemma measurable_gradient_of_differentiable {d : ℕ} {f : RVec d → ℝ}
    (hf : Differentiable ℝ f) : Measurable (gradient f) := by
  have hcoord : ∀ i : Fin d, Measurable (fun y : RVec d ↦ gradient f y i) := by
    intro i
    let e : RVec d := EuclideanSpace.single i (1 : ℝ)
    let approx : ℕ → RVec d → ℝ := fun n y ↦
      ((n : ℝ) + 1) * (f (y + ((n : ℝ) + 1)⁻¹ • e) - f y)
    have hmeas : ∀ n : ℕ, Measurable (approx n) := fun n ↦ (continuous_const.mul
      ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous)).measurable
    have htend : Tendsto approx atTop (𝓝 (fun y ↦ gradient f y i)) := by
      rw [tendsto_pi_nhds]
      intro y
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
      have hfderiv : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f y))
          ((fun t : ℝ ↦ y + t • e) 0) := by simpa using (hf y).hasGradientAt.hasFDerivAt
      have hslope := (hfderiv.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
      have hinner : (InnerProductSpace.toDual ℝ (RVec d) (gradient f y)) e = gradient f y i := by
        rw [InnerProductSpace.toDual_apply_apply]
        dsimp only [e]
        rw [EuclideanSpace.inner_single_right]
        simp
      rw [hinner] at hslope
      have hinv_nat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity))
      exact (hslope.comp hinv_nat).congr fun n ↦ by simp [approx]
    exact measurable_of_tendsto_metrizable hmeas htend
  have hfun : gradient f = fun y ↦ WithLp.toLp 2 (fun i : Fin d ↦ gradient f y i) := by
    ext y i; rfl
  rw [hfun]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (Measurable.of_eval hcoord)

private lemma memLp_two_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : Ω → ℝ} (hm : AEStronglyMeasurable φ P) (hsq : Integrable (fun ω ↦ (φ ω) ^ 2) P) :
    MemLp φ 2 P :=
  (memLp_two_iff_integrable_sq hm).2 hsq

private lemma aestronglyMeasurable_comp_measurable {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {d : ℕ}
    {P : Measure[m₀] Ω} {g : RVec d → RVec d} (hg : Measurable g) {f : Ω → RVec d}
    (hf : AEStronglyMeasurable[m] f P) :
    AEStronglyMeasurable[m] (fun ω ↦ g (f ω)) P :=
  let ⟨f', hf'_sm, hf'_eq⟩ := hf
  ⟨g ∘ f', hg.stronglyMeasurable.comp_measurable hf'_sm.measurable, hf'_eq.fun_comp g⟩

private lemma delta_aestronglyMeasurable_of_adapt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d T : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf) (N : ℕ)
    (Δ₀ : RVec d) {g n : Fin T → Ω → RVec d}
    (𝒢 : Fin T → MeasurableSpace Ω)
    (hg_adapt : ∀ u t : Fin T, u < t → AEStronglyMeasurable[𝒢 t] (g u) P)
    (hn_adapt : ∀ u t : Fin T, u < t → AEStronglyMeasurable[𝒢 t] (n u) P)
    (t : Fin T) (k : ℕ) (hk : k ≤ t.1) :
    AEStronglyMeasurable[𝒢 t]
      (fun ω ↦ nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω)
        (padSeq fun m ↦ n m ω) k) P := by
  have hX : IsConvexDomain (boxBall (d := d) DInf) (2 * DInf) := by
    simpa using isConvexDomain_boxBall (d := d) (mul_nonneg zero_le_two hD)
  simp_rw [nonconvexUnifDeltaTraj_def, onlineStoSignSGDTraj_def]
  induction k with
  | zero =>
      simpa using (aestronglyMeasurable_const :
        AEStronglyMeasurable[𝒢 t] (fun _ : Ω ↦ (Δ₀, (0 : RVec d))) P)
  | succ m ih =>
      have hm_lt : m < t.1 := hk
      have hin := (ih hm_lt.le).prodMk ((hg_adapt ⟨m, lt_trans hm_lt t.2⟩ t hm_lt).prodMk
        (hn_adapt ⟨m, lt_trans hm_lt t.2⟩ t hm_lt))
      simp only [onlineStoSignSGDTrajFrom_succ, padSeq_def, dite_eq_left (lt_trans hm_lt t.2)]
      exact ((measurable_onlineStoSignSGDStep hX
        (2 * DInf / Real.sqrt N)).stronglyMeasurable.comp_measurable
        hin.stronglyMeasurable_mk.measurable).aestronglyMeasurable.congr
        (hin.ae_eq_mk.symm.mono fun _ h ↦ by simp only [Function.comp_apply, h])

private lemma iter_aestronglyMeasurable_of_adapt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d T : ℕ} {x₀ : RVec d} {δ : Fin T → Ω → RVec d}
    (𝒢 : Fin T → MeasurableSpace Ω) (h𝒢_mono : Monotone 𝒢)
    (hδ_adapt : ∀ t : Fin T, AEStronglyMeasurable[𝒢 t] (δ t) P)
    (t : Fin T) (k : ℕ) (hk : k ≤ t.1) :
    AEStronglyMeasurable[𝒢 t]
      (fun ω ↦ nonconvexUnifIterTraj x₀ (padSeq fun m ↦ δ m ω) k) P := by
  induction k with
  | zero =>
      simpa using (aestronglyMeasurable_const : AEStronglyMeasurable[𝒢 t] (fun _ : Ω ↦ x₀) P)
  | succ m ih =>
      have hm_lt : m < t.1 := hk
      have hδm := (hδ_adapt ⟨m, lt_trans hm_lt t.2⟩).mono
        (h𝒢_mono (show (⟨m, lt_trans hm_lt t.2⟩ : Fin T) ≤ t from hm_lt.le))
      have heq : (fun ω ↦ nonconvexUnifIterTraj x₀ (padSeq fun r ↦ δ r ω) (m + 1)) =
          fun ω ↦ nonconvexUnifIterTraj x₀ (padSeq fun r ↦ δ r ω) m +
            δ ⟨m, lt_trans hm_lt t.2⟩ ω := by
        ext ω; rw [nonconvexUnifIterTraj_succ, padSeq_of_lt _ (lt_trans hm_lt t.2)]
      rw [heq]
      exact (ih hm_lt.le).add hδm

private lemma delta_traj_shift {d K N : ℕ} (DInf : ℝ) (Δ₀ : RVec d)
    (g n : Fin (K * N) → RVec d) (k : Fin K) (j : ℕ) (hj : j ≤ N) :
    let m₀ := k.1 * N
    let tr := nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq g) (padSeq n)
    let g_blk : Fin N → RVec d := fun r ↦ g ⟨m₀ + r.1, nonconvexUnif_block_idx_lt k r⟩
    let n_blk : Fin N → RVec d := fun r ↦ n ⟨m₀ + r.1, nonconvexUnif_block_idx_lt k r⟩
    onlineStoSignSGDTrajFrom (boxBall DInf) (tr m₀).1 (tr m₀).2
      (padSeq g_blk) (fun _ ↦ 2 * DInf / Real.sqrt N) (padSeq n_blk) j = tr (m₀ + j) := by
  intro m₀ tr g_blk n_blk
  induction j with
  | zero => simp [tr, m₀]
  | succ j' ih =>
      have hj'_lt : j' < N := hj
      have hm_lt : m₀ + j' < K * N := nonconvexUnif_block_idx_lt k ⟨j', hj'_lt⟩
      rw [onlineStoSignSGDTrajFrom_succ, ih hj'_lt.le,
        show m₀ + (j' + 1) = (m₀ + j') + 1 by omega]
      dsimp only [tr]
      rw [nonconvexUnifDeltaTraj_succ]
      simp [padSeq_of_lt _ hj'_lt, padSeq_of_lt _ hm_lt, g_blk, n_blk, m₀]

private lemma block_indepFun_of_global {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d K N : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf) (Δ₀ : RVec d)
    {g n : Fin (K * N) → Ω → RVec d}
    (hn_indep : ∀ t : Fin (K * N),
      IndepFun (fun ω ↦ (g t ω, fun u : Fin t ↦
        (g ⟨u.1, lt_trans u.2 t.2⟩ ω, n ⟨u.1, lt_trans u.2 t.2⟩ ω))) (n t) P)
    (k : Fin K) (j : Fin N) :
    let m₀ := k.1 * N
    let tr ω := nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω) (padSeq fun r ↦ n r ω)
    let g_blk (r : Fin N) ω := g ⟨m₀ + r.1, nonconvexUnif_block_idx_lt k r⟩ ω
    let n_blk (r : Fin N) ω := n ⟨m₀ + r.1, nonconvexUnif_block_idx_lt k r⟩ ω
    IndepFun (fun ω ↦ ((tr ω m₀).1, (tr ω m₀).2, g_blk j ω,
      fun s : Fin j ↦ (g_blk ⟨s.1, lt_trans s.2 j.2⟩ ω, n_blk ⟨s.1, lt_trans s.2 j.2⟩ ω)))
      (n_blk j) P := by
  intro m₀ tr g_blk n_blk
  have hX : IsConvexDomain (boxBall (d := d) DInf) (2 * DInf) := by
    simpa using isConvexDomain_boxBall (d := d) (mul_nonneg zero_le_two hD)
  let t : Fin (K * N) := ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩
  let Q := RVec d × (Fin t → RVec d × RVec d)
  let prePair (q : Q) (u : ℕ) : RVec d × RVec d := if h : u < t.1 then q.2 ⟨u, h⟩ else (0, 0)
  have hpre_m : Measurable prePair := measurable_pi_iff.mpr fun u ↦ by
    by_cases hu : u < t.1
    · have heq : (fun q : Q ↦ prePair q u) = fun q ↦ q.2 (⟨u, hu⟩ : Fin t) :=
        funext fun q ↦ by simp [prePair, hu]
      rw [heq]
      exact (measurable_pi_apply (⟨u, hu⟩ : Fin t)).comp measurable_snd
    · have heq : (fun q : Q ↦ prePair q u) = fun _ ↦ (0, 0) :=
        funext fun q ↦ by simp [prePair, hu]
      rw [heq]; exact measurable_const
  let st₀ (q : Q) : RVec d × RVec d :=
    onlineStoSignSGDTraj (boxBall DInf) Δ₀ (fun u ↦ (prePair q u).1)
      (fun _ ↦ 2 * DInf / Real.sqrt N) (fun u ↦ (prePair q u).2) m₀
  have hst₀_m : Measurable st₀ := by
    simp_rw [st₀, onlineStoSignSGDTraj_def]
    have hpreG_m : Measurable (fun q u ↦ (prePair q u).1) :=
      measurable_pi_iff.mpr fun u ↦ measurable_fst.comp ((measurable_pi_apply u).comp hpre_m)
    have hpreN_m : Measurable (fun q u ↦ (prePair q u).2) :=
      measurable_pi_iff.mpr fun u ↦ measurable_snd.comp ((measurable_pi_apply u).comp hpre_m)
    exact (measurable_onlineStoSignSGDTrajFrom_eval hX (fun _ ↦ 2 * DInf / Real.sqrt N) m₀).comp
      (measurable_const.prodMk (measurable_const.prodMk (hpreG_m.prodMk hpreN_m)))
  let ψ (q : Q) : RVec d × RVec d × RVec d × (Fin j → RVec d × RVec d) :=
    ((st₀ q).1, (st₀ q).2, q.1, fun s : Fin j ↦
      q.2 (⟨m₀ + s.1, Nat.add_lt_add_left s.2 m₀⟩ : Fin t))
  have hψ_m : Measurable ψ :=
    (measurable_fst.comp hst₀_m).prodMk ((measurable_snd.comp hst₀_m).prodMk
      (measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦
        (measurable_pi_apply (⟨m₀ + s.1, Nat.add_lt_add_left s.2 m₀⟩ : Fin t)).comp
          measurable_snd)))
  have hcomp : ψ ∘ (fun ω ↦ (g t ω, fun u : Fin t ↦
      (g ⟨u.1, lt_trans u.2 t.2⟩ ω, n ⟨u.1, lt_trans u.2 t.2⟩ ω))) =
      fun ω ↦ ((tr ω m₀).1, (tr ω m₀).2, g_blk j ω,
        fun s : Fin j ↦ (g_blk ⟨s.1, lt_trans s.2 j.2⟩ ω, n_blk ⟨s.1, lt_trans s.2 j.2⟩ ω)) := by
    funext ω
    have hpre_eq : st₀ (g t ω, fun u : Fin t ↦
        (g ⟨u.1, lt_trans u.2 t.2⟩ ω, n ⟨u.1, lt_trans u.2 t.2⟩ ω)) = tr ω m₀ := by
      simp only [st₀, tr, nonconvexUnifDeltaTraj_def, onlineStoSignSGDTraj_def]
      refine onlineStoSignSGDTrajFrom_eq_of_prefix (boxBall DInf) Δ₀ 0
        (fun _ ↦ 2 * DInf / Real.sqrt N) (fun u hu ↦ ?_) (fun u hu ↦ ?_) <;>
      · have hut : u < t.1 := lt_of_lt_of_le hu (Nat.le_add_right m₀ j.1)
        simp [prePair, hut, padSeq_of_lt _ (lt_trans hut t.2)]
    dsimp only [Function.comp_apply, ψ]
    rw [hpre_eq]
  have hind := (hn_indep t).comp hψ_m measurable_id
  rw [hcomp] at hind
  exact hind

private lemma sum_fin_mul_eq_sum_sum {K N : ℕ} {M : Type*} [AddCommMonoid M]
    (φ : Fin (K * N) → M) :
    ∑ t : Fin (K * N), φ t =
      ∑ k : Fin K, ∑ j : Fin N, φ ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := K) (n := N)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; ext; simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

end Helpers

/-! ### Uniform line-segment FTC step identity (`arxiv.tex:1543-1545`) -/

section UniformFTCStep

/-- Automatic `L^2(P)` membership of `gradient f (w t ·) i` derived from
`HasCoordGradHistBound P g L` and `P[g t · i | 𝒢 t] =ᵐ[P] gradient f (w t ·) i`. -/
theorem grad_eval_memLp_two_of_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d T : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g w : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (𝒢 : Fin T → MeasurableSpace Ω)
    (hg_cond : ∀ (t : Fin T) (i : Fin d),
      P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦ gradient f (w t ω) i)
    (t : Fin T) (i : Fin d) :
    MemLp (fun ω ↦ gradient f (w t ω) i) 2 P :=
  (MeasureTheory.MemLp.condExp one_le_two
    (memLp_two_of_integrable_sq
      ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable (hL.aestronglyMeasurable t))
      (hL.integrable_coord_sq t i))).ae_eq (hg_cond t i)

/-- Automatic `L^2(P)` integrability and conditional variance bounds for `gradient f (w t ·)`
derived from `HasCoordGradHistBound P g L` and `P[g t · i | 𝒢 t] =ᵐ[P] gradient f (w t ·) i`. -/
theorem grad_eval_l2_stats_of_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d T : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g w : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L)
    (𝒢 : Fin T → MeasurableSpace Ω) (h𝒢_le : ∀ t, 𝒢 t ≤ mΩ)
    (hg_cond : ∀ (t : Fin T) (i : Fin d),
      P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦ gradient f (w t ω) i) :
    (∀ (t : Fin T) (i : Fin d), MemLp (fun ω ↦ gradient f (w t ω) i) 2 P) ∧
    (∀ t : Fin T, Integrable (fun ω ↦ gradient f (w t ω)) P) ∧
    (∀ (t : Fin T) (i : Fin d), Integrable (fun ω ↦ (gradient f (w t ω) i) ^ 2) P) ∧
    (∀ (t : Fin T) (i : Fin d),
      ∫ ω, (g t ω i - gradient f (w t ω) i) ^ 2 ∂P ≤ (L i) ^ 2) := by
  have hg_m : ∀ (t : Fin T) (i : Fin d), AEStronglyMeasurable (fun ω ↦ g t ω i) P := fun t i ↦
    (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable (hL.aestronglyMeasurable t)
  have hmem_g : ∀ (t : Fin T) (i : Fin d), MemLp (fun ω ↦ g t ω i) 2 P := fun t i ↦
    memLp_two_of_integrable_sq (hg_m t i) (hL.integrable_coord_sq t i)
  have hmem_ce : ∀ (t : Fin T) (i : Fin d), MemLp (P[fun ω ↦ g t ω i | 𝒢 t]) 2 P := fun t i ↦
    MeasureTheory.MemLp.condExp one_le_two (hmem_g t i)
  have hmem_grad : ∀ (t : Fin T) (i : Fin d), MemLp (fun ω ↦ gradient f (w t ω) i) 2 P :=
    fun t i ↦ (hmem_ce t i).ae_eq (hg_cond t i)
  have hint_grad : ∀ t : Fin T, Integrable (fun ω ↦ gradient f (w t ω)) P := fun t ↦
    (integrable_piLp_iff (q := 2)).2 fun i ↦ (hmem_grad t i).integrable one_le_two
  have hsq_grad : ∀ (t : Fin T) (i : Fin d), Integrable (fun ω ↦ (gradient f (w t ω) i) ^ 2) P :=
    fun t i ↦ (memLp_two_iff_integrable_sq (hmem_grad t i).aestronglyMeasurable).1 (hmem_grad t i)
  refine ⟨hmem_grad, hint_grad, hsq_grad, fun t i ↦ ?_⟩
  let Y := P[fun ω ↦ g t ω i | 𝒢 t]
  have hY_sq : Integrable (fun ω ↦ (Y ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq (hmem_ce t i).aestronglyMeasurable).1 (hmem_ce t i)
  have hY_g : Integrable (fun ω ↦ Y ω * g t ω i) P := by
    refine (hY_sq.add (hL.integrable_coord_sq t i)).mono
      ((hmem_ce t i).aestronglyMeasurable.mul (hg_m t i)) (ae_of_all P fun ω ↦ ?_)
    have hnn : 0 ≤ (Y ω) ^ 2 + (g t ω i) ^ 2 := by positivity
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_of_nonneg hnn, abs_mul]
    nlinarith [sq_nonneg (|Y ω| - |g t ω i|), sq_abs (Y ω), sq_abs (g t ω i)]
  have hgi_int : Integrable (fun ω ↦ g t ω i) P :=
    (integrable_piLp_iff (q := 2)).1 (hL.integrable t) i
  have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_left
    (stronglyMeasurable_condExp.aestronglyMeasurable : AEStronglyMeasurable[𝒢 t] Y P) hY_g hgi_int
  have hcross : ∫ ω, Y ω * g t ω i ∂P = ∫ ω, (Y ω) ^ 2 ∂P := by
    rw [← integral_condExp (h𝒢_le t)]
    refine integral_congr_ae (hpull.mono fun ω hω ↦ ?_)
    have hω' : P[fun ω ↦ Y ω * g t ω i | 𝒢 t] ω = Y ω * P[fun ω ↦ g t ω i | 𝒢 t] ω := hω
    rw [hω']
    change Y ω * Y ω = (Y ω) ^ 2
    ring
  have hvar_Y : ∫ ω, (g t ω i - Y ω) ^ 2 ∂P ≤ ∫ ω, (g t ω i) ^ 2 ∂P := by
    have hexp : (fun ω ↦ (g t ω i - Y ω) ^ 2) =
        fun ω ↦ ((g t ω i) ^ 2 - 2 * (Y ω * g t ω i)) + (Y ω) ^ 2 := by
      ext ω; ring
    rw [hexp, integral_add (f := fun ω ↦ (g t ω i) ^ 2 - 2 * (Y ω * g t ω i))
        (g := fun ω ↦ (Y ω) ^ 2) ((hL.integrable_coord_sq t i).sub (hY_g.const_mul 2)) hY_sq,
      integral_sub (f := fun ω ↦ (g t ω i) ^ 2) (g := fun ω ↦ 2 * (Y ω * g t ω i))
        (hL.integrable_coord_sq t i) (hY_g.const_mul 2), integral_const_mul, hcross]
    have hnn : 0 ≤ ∫ ω, (Y ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hae_eq : (fun ω ↦ (g t ω i - gradient f (w t ω) i) ^ 2) =ᵐ[P]
      fun ω ↦ (g t ω i - Y ω) ^ 2 := by
    filter_upwards [hg_cond t i] with ω hω
    dsimp only [Y] at hω ⊢
    rw [hω]
  calc ∫ ω, (g t ω i - gradient f (w t ω) i) ^ 2 ∂P
      = ∫ ω, (g t ω i - Y ω) ^ 2 ∂P := integral_congr_ae hae_eq
    _ ≤ ∫ ω, (g t ω i) ^ 2 ∂P := hvar_Y
    _ ≤ ∫ ω, coordHistNorm (fun s ↦ g s ω) i ^ 2 ∂P :=
        integral_mono (hL.integrable_coord_sq t i) (hL.integrable_coordHistNorm_sq i) fun ω ↦
          sq_le_sq.mpr ((abs_apply_le_coordHistNorm (fun s ↦ g s ω) t i).trans (le_abs_self _))
    _ ≤ (L i) ^ 2 := hL.integral_coordHistNorm_sq_le i

/-- **Uniform line-segment step identity (`arxiv.tex:1543-1545`)**:
under `IsWellBehaved f`, `HasCoordGradHistBound P g L`, `s t ~ uniformMeasure 0 1` independent of
`(x t.1, δ t)`, `δ t ∈ boxBall DInf`, and `P[g t · i | 𝒢 t] =ᵐ[P] gradient f (w t ·) i`,
both `f (x (t.1 + 1)) - f (x t.1)` and `⟪g t, δ t⟫_ℝ` are `P`-integrable and have equal
expectations. -/
theorem nonconvex_unif_ftc_step {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d T : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_wb : IsWellBehaved f)
    {x₀ : EuclideanSpace ℝ (Fin d)} {DInf : ℝ} (hD : 0 ≤ DInf)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {δ g w : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {s : Fin T → Ω → ℝ} {L : Fin d → ℝ}
    (hx₀ : ∀ ω, x 0 ω = x₀)
    (hx_succ : ∀ (k : Fin T) ω, x (k.1 + 1) ω = x k.1 ω + δ k ω)
    (hδ_mem : ∀ (k : Fin T) ω, δ k ω ∈ boxBall DInf)
    (hw_eq : ∀ (k : Fin T) ω, w k ω = x k.1 ω + s k ω • δ k ω)
    (hL : HasCoordGradHistBound P g L)
    (hs_law : ∀ k : Fin T, HasLaw (s k) (uniformMeasure 0 1) P)
    (hs_indep : ∀ k : Fin T, IndepFun (fun ω ↦ (x k.1 ω, δ k ω)) (s k) P)
    (𝒢 : Fin T → MeasurableSpace Ω) (h𝒢_le : ∀ k : Fin T, 𝒢 k ≤ mΩ)
    (hδ_adapt : ∀ k : Fin T, AEStronglyMeasurable[𝒢 k] (δ k) P)
    (hg_cond : ∀ (k : Fin T) (i : Fin d),
      P[fun ω ↦ g k ω i | 𝒢 k] =ᵐ[P] fun ω ↦ gradient f (w k ω) i)
    (t : Fin T) :
    Integrable (fun ω ↦ f (x (t.1 + 1) ω) - f (x t.1 ω)) P ∧
    Integrable (fun ω ↦ ⟪g t ω, δ t ω⟫_ℝ) P ∧
    ∫ ω, (f (x (t.1 + 1) ω) - f (x t.1 ω)) ∂P = ∫ ω, ⟪g t ω, δ t ω⟫_ℝ ∂P := by
  have ⟨hf_diff, hf_line⟩ := isWellBehaved_iff.mp hf_wb
  have ⟨_, hint_grad, _, _⟩ := grad_eval_l2_stats_of_condExp hL 𝒢 h𝒢_le hg_cond
  have hδ_meas : ∀ k : Fin T, AEStronglyMeasurable (δ k) P := fun k ↦ (hδ_adapt k).mono (h𝒢_le k)
  have hx_meas : ∀ k : ℕ, k ≤ t.1 + 1 → AEStronglyMeasurable (x k) P := by
    intro k hk
    induction k with
    | zero => rw [show x 0 = fun _ ↦ x₀ from funext hx₀]; exact aestronglyMeasurable_const
    | succ m ih =>
        let um : Fin T := ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hk.trans t.2)⟩
        rw [show x (m + 1) = fun ω ↦ x m ω + δ um ω from funext (hx_succ um)]
        exact (ih (Nat.le_of_succ_le hk)).add (hδ_meas um)
  have hx_mem : ∀ k : ℕ, k ≤ t.1 + 1 → ∀ ω, x k ω ∈ boxAround x₀ ((k : ℝ) * DInf) := by
    intro k hk ω
    induction k with
    | zero => simp [hx₀ ω]
    | succ m ih =>
        let um : Fin T := ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hk.trans t.2)⟩
        have hm := ih (Nat.le_of_succ_le hk)
        have hdm := hδ_mem um ω
        rw [mem_boxAround_iff] at hm ⊢
        rw [mem_boxBall_iff] at hdm
        intro i
        rw [hx_succ um ω, PiLp.add_apply]
        calc |x m ω i + δ um ω i - x₀ i|
            = |(x m ω i - x₀ i) + δ um ω i| := by ring_nf
          _ ≤ |x m ω i - x₀ i| + |δ um ω i| := abs_add_le _ _
          _ ≤ (m : ℝ) * DInf + DInf := add_le_add (hm i) (hdm i)
          _ = ((m + 1 : ℕ) : ℝ) * DInf := by push_cast; ring
  obtain ⟨M, hM⟩ :=
    (isCompact_boxAround x₀ (((t.1 + 1 : ℕ) : ℝ) * DInf)).exists_bound_of_continuousOn
      hf_diff.continuous.continuousOn
  have hx_t_mem : ∀ ω, x t.1 ω ∈ boxAround x₀ (((t.1 + 1 : ℕ) : ℝ) * DInf) := fun ω ↦ by
    have hm := hx_mem t.1 (Nat.le_succ t.1) ω
    rw [mem_boxAround_iff] at hm ⊢
    intro i
    calc |x t.1 ω i - x₀ i| ≤ (t.1 : ℝ) * DInf := hm i
      _ ≤ ((t.1 + 1 : ℕ) : ℝ) * DInf := by
          push_cast; exact mul_le_mul_of_nonneg_right (by linarith) hD
  have hf_sub_int : Integrable (fun ω ↦ f (x (t.1 + 1) ω) - f (x t.1 ω)) P := by
    have hsm : AEStronglyMeasurable (fun ω ↦ f (x (t.1 + 1) ω) - f (x t.1 ω)) P :=
      (hf_diff.continuous.comp_aestronglyMeasurable (hx_meas (t.1 + 1) le_rfl)).sub
        (hf_diff.continuous.comp_aestronglyMeasurable (hx_meas t.1 (Nat.le_succ t.1)))
    refine (integrable_const (2 * M)).mono' hsm (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |f (x (t.1 + 1) ω) - f (x t.1 ω)|
        ≤ |f (x (t.1 + 1) ω)| + |f (x t.1 ω)| := abs_sub _ _
      _ ≤ M + M := add_le_add
          ((Real.norm_eq_abs _).symm.trans_le (hM _ (hx_mem (t.1 + 1) le_rfl ω)))
          ((Real.norm_eq_abs _).symm.trans_le (hM _ (hx_t_mem ω)))
      _ = 2 * M := by ring
  have hcoord_cond : ∀ i : Fin d,
      Integrable (fun ω ↦ δ t ω i * gradient f (w t ω) i) P ∧
      Integrable (fun ω ↦ δ t ω i * g t ω i) P ∧
      ∫ ω, δ t ω i * gradient f (w t ω) i ∂P = ∫ ω, δ t ω i * g t ω i ∂P := fun i ↦ by
    have hgi := (integrable_piLp_iff (q := 2)).1 (hL.integrable t) i
    have hgr_i := (integrable_piLp_iff (q := 2)).1 (hint_grad t) i
    have hδi_ad : AEStronglyMeasurable[𝒢 t] (fun ω ↦ δ t ω i) P :=
      (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable (hδ_adapt t)
    have hbd : ∀ᵐ ω ∂P, ‖δ t ω i‖ ≤ DInf := ae_of_all P fun ω ↦
      (Real.norm_eq_abs _).trans_le ((mem_boxBall_iff.1 (hδ_mem t ω)) i)
    have hp_g := hgi.bdd_mul (hδi_ad.mono (h𝒢_le t)) hbd
    refine ⟨hgr_i.bdd_mul (hδi_ad.mono (h𝒢_le t)) hbd, hp_g, ?_⟩
    rw [← integral_congr_ae ((condExp_mul_of_aestronglyMeasurable_left hδi_ad hp_g hgi).trans
      ((hg_cond t i).mono fun ω hω ↦ by dsimp only [Pi.mul_apply]; rw [hω])),
      integral_condExp (h𝒢_le t)]
    rfl
  have hsplit (v : Ω → RVec d) : (fun ω ↦ ⟪v ω, δ t ω⟫_ℝ) =
      fun ω ↦ ∑ i : Fin d, δ t ω i * v ω i := funext fun ω ↦
    (PiLp.inner_apply _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [Real.inner_apply, mul_comm])
  have hg_δ_int : Integrable (fun ω ↦ ⟪g t ω, δ t ω⟫_ℝ) P := by
    rw [hsplit (g t)]; exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord_cond i).2.1
  have hgr_δ_int : Integrable (fun ω ↦ ⟪gradient f (w t ω), δ t ω⟫_ℝ) P := by
    rw [hsplit (fun ω ↦ gradient f (w t ω))]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord_cond i).1
  have hcond_eq : ∫ ω, ⟪gradient f (w t ω), δ t ω⟫_ℝ ∂P = ∫ ω, ⟪g t ω, δ t ω⟫_ℝ ∂P := by
    rw [hsplit (fun ω ↦ gradient f (w t ω)), hsplit (g t),
      integral_finsetSum Finset.univ fun i _ ↦ (hcoord_cond i).1,
      integral_finsetSum Finset.univ fun i _ ↦ (hcoord_cond i).2.1]
    exact Finset.sum_congr rfl fun i _ ↦ (hcoord_cond i).2.2
  let Z : Ω → RVec d × RVec d := fun ω ↦ (x t.1 ω, δ t ω)
  have hZ_m : AEMeasurable Z P :=
    ((hx_meas t.1 (Nat.le_succ t.1)).prodMk (hδ_meas t)).aemeasurable
  let μZ : Measure (RVec d × RVec d) := Measure.map Z P
  have hμZ_prob : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hZ_m).2 inferInstance
  have hmap_prod : Measure.map (fun ω ↦ (Z ω, s t ω)) P = μZ.prod (uniformMeasure 0 1) := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hZ_m (hs_law t).aemeasurable).mp (hs_indep t)
    rwa [(hs_law t).map_eq] at h
  let Ψ : (RVec d × RVec d) × ℝ → RVec d := fun p ↦ gradient f (p.1.1 + p.2 • p.1.2)
  have hΨ_m : Measurable Ψ := (measurable_gradient_of_differentiable hf_diff).comp
    (measurable_fst.fst.add (measurable_snd.smul measurable_fst.snd))
  have hΨ_int : Integrable Ψ (μZ.prod (uniformMeasure 0 1)) := by
    rw [← hmap_prod, integrable_map_measure hΨ_m.aestronglyMeasurable
      (hZ_m.prodMk (hs_law t).aemeasurable)]
    rw [show (Ψ ∘ fun ω ↦ (Z ω, s t ω)) = fun ω ↦ gradient f (w t ω) from
      funext fun ω ↦ by simp [Ψ, Z, hw_eq t ω]]
    exact hint_grad t
  have hae_grad_int : ∀ᵐ z ∂μZ,
      Integrable (fun u : ℝ ↦ gradient f (z.1 + u • z.2)) (uniformMeasure 0 1) :=
    hΨ_int.prod_right_ae
  have hae_interval : ∀ᵐ z ∂μZ,
      IntervalIntegrable (fun u : ℝ ↦ gradient f (z.1 + u • z.2)) volume 0 1 := by
    filter_upwards [hae_grad_int] with z hz
    rw [TauCeti.Probability.uniformMeasure_eq_smul, show (1 : ℝ) - 0 = 1 by ring,
      ENNReal.ofReal_one, inv_one, one_smul] at hz
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hz
  let Φ : (RVec d × RVec d) × ℝ → ℝ := fun p ↦ ⟪gradient f (p.1.1 + p.2 • p.1.2), p.1.2⟫_ℝ
  have hΦ_m : Measurable Φ := continuous_inner.measurable.comp (hΨ_m.prodMk measurable_fst.snd)
  have hΦ_int : Integrable Φ (μZ.prod (uniformMeasure 0 1)) := by
    rw [← hmap_prod, integrable_map_measure hΦ_m.aestronglyMeasurable
      (hZ_m.prodMk (hs_law t).aemeasurable)]
    rw [show (Φ ∘ fun ω ↦ (Z ω, s t ω)) = fun ω ↦ ⟪gradient f (w t ω), δ t ω⟫_ℝ from
      funext fun ω ↦ by simp [Φ, Z, hw_eq t ω]]
    exact hgr_δ_int
  have hfubini : ∫ ω, ⟪gradient f (w t ω), δ t ω⟫_ℝ ∂P =
      ∫ ω, (f (x (t.1 + 1) ω) - f (x t.1 ω)) ∂P := by
    calc ∫ ω, ⟪gradient f (w t ω), δ t ω⟫_ℝ ∂P
        = ∫ ω, Φ (Z ω, s t ω) ∂P := integral_congr_ae (ae_of_all P fun ω ↦ by simp [Φ, Z, hw_eq])
      _ = ∫ p, Φ p ∂(Measure.map (fun ω ↦ (Z ω, s t ω)) P) :=
            (integral_map (hZ_m.prodMk (hs_law t).aemeasurable) hΦ_m.aestronglyMeasurable).symm
      _ = ∫ p, Φ p ∂(μZ.prod (uniformMeasure 0 1)) := by rw [hmap_prod]
      _ = ∫ z, (∫ u, Φ (z, u) ∂(uniformMeasure 0 1)) ∂μZ := integral_prod Φ hΦ_int
      _ = ∫ z, (f (z.1 + z.2) - f z.1) ∂μZ := by
            refine integral_congr_ae ?_
            filter_upwards [hae_grad_int, hae_interval] with z hz_int hz_iv
            let Lz : RVec d →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (RVec d) z.2
            have hcomm : ∫ u, Φ (z, u) ∂(uniformMeasure 0 1) =
                ⟪∫ u, gradient f (z.1 + u • z.2) ∂(uniformMeasure 0 1), z.2⟫_ℝ := by
              calc ∫ u, Φ (z, u) ∂(uniformMeasure 0 1)
                  = ∫ u, Lz (gradient f (z.1 + u • z.2)) ∂(uniformMeasure 0 1) := by
                      simp [Φ, Lz, InnerProductSpace.toDual_apply_apply]
                _ = Lz (∫ u, gradient f (z.1 + u • z.2) ∂(uniformMeasure 0 1)) :=
                      Lz.integral_comp_comm hz_int
                _ = ⟪∫ u, gradient f (z.1 + u • z.2) ∂(uniformMeasure 0 1), z.2⟫_ℝ := by
                      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
            rw [hcomm, ← hf_line.integral_lineSegment_uniformMeasure_eq hz_iv]
      _ = ∫ ω, (f (x t.1 ω + δ t ω) - f (x t.1 ω)) ∂P :=
            integral_map hZ_m ((hf_diff.continuous.comp (continuous_fst.add continuous_snd)).sub
              (hf_diff.continuous.comp continuous_fst)).aestronglyMeasurable
      _ = ∫ ω, (f (x (t.1 + 1) ω) - f (x t.1 ω)) ∂P :=
            integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [hx_succ t ω])
  exact ⟨hf_sub_int, hg_δ_int, hfubini.symm.trans hcond_eq⟩

end UniformFTCStep

/-! ### Block diameter and Goldstein feasibility (`eq:Sk-diam-as`) -/

section BlockGoldstein

private lemma nonconvex_unif_diam_le_of_le {d K N : ℕ}
    {x : ℕ → RVec d} {δ : Fin (K * N) → RVec d} {s : Fin (K * N) → ℝ}
    {DInf : ℝ} (hD : 0 ≤ DInf)
    (hx_succ : ∀ t : Fin (K * N), x (t.1 + 1) = x t.1 + δ t)
    (hδ_mem : ∀ t : Fin (K * N), δ t ∈ boxBall DInf)
    (hs_mem : ∀ t : Fin (K * N), s t ∈ Set.Icc 0 1)
    (k : Fin K) {n₁ n₂ : Fin N} (hn : n₁ ≤ n₂) :
    Convex.lpNorm ⊤
      (nonconvexUnifEvalPoint x δ s ⟨k.1 * N + n₁.1, nonconvexUnif_block_idx_lt k n₁⟩ -
        nonconvexUnifEvalPoint x δ s ⟨k.1 * N + n₂.1, nonconvexUnif_block_idx_lt k n₂⟩) ≤
      (N : ℝ) * DInf := by
  let t₁ : Fin (K * N) := ⟨k.1 * N + n₁.1, nonconvexUnif_block_idx_lt k n₁⟩
  let t₂ : Fin (K * N) := ⟨k.1 * N + n₂.1, nonconvexUnif_block_idx_lt k n₂⟩
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp [mul_nonneg (Nat.cast_nonneg N) hD]
  let a : ℕ := t₁.1 + 1
  let m : ℕ := t₂.1 - a
  have ha_le : a ≤ t₂.1 := Nat.add_lt_add_left hlt (k.1 * N)
  have htel : ∀ r : ℕ, a + r ≤ t₂.1 →
      x (a + r) - x a = ∑ j ∈ Finset.range r, padSeq δ (a + j) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r' ih =>
        have hr'_lt : a + r' < t₂.1 := hr
        have hm_lt : a + r' < K * N := lt_trans hr'_lt t₂.2
        rw [Finset.sum_range_succ, ← ih hr'_lt.le, show a + (r' + 1) = (a + r') + 1 by omega,
          hx_succ ⟨a + r', hm_lt⟩, padSeq_of_lt _ hm_lt]
        abel
  have htel_m : x t₂.1 - x a = ∑ j ∈ Finset.range m, padSeq δ (a + j) := by
    have heq : a + m = t₂.1 := Nat.add_sub_cancel' ha_le
    simpa only [heq] using htel m heq.le
  have hdiff : nonconvexUnifEvalPoint x δ s t₁ - nonconvexUnifEvalPoint x δ s t₂ =
      (s t₁ - 1) • δ t₁ + (-(x t₂.1 - x a)) + (-s t₂) • δ t₂ := by
    simp only [nonconvexUnifEvalPoint_def]
    have hsucc₁ : x a = x t₁.1 + δ t₁ := hx_succ t₁
    rw [sub_smul, one_smul, neg_smul, hsucc₁]
    abel
  have hpad_bd : ∀ j : ℕ, Convex.lpNorm ⊤ (padSeq δ (a + j)) ≤ DInf := fun j ↦ by
    by_cases hj : a + j < K * N
    · rw [padSeq_of_lt _ hj]
      exact (lpNorm_top_le_iff hD).2 (mem_boxBall_iff.1 (hδ_mem ⟨a + j, hj⟩))
    · rw [padSeq_of_le _ (not_lt.mp hj), Convex.lpNorm_zero]; exact hD
  have hs₁ : |s t₁ - 1| ≤ 1 := abs_le.2 ⟨by linarith [(hs_mem t₁).1], by linarith [(hs_mem t₁).2]⟩
  have hs₂ : |-s t₂| ≤ 1 := by
    rw [abs_neg]; exact abs_le.2 ⟨by linarith [(hs_mem t₂).1], by linarith [(hs_mem t₂).2]⟩
  have hδ₁ : Convex.lpNorm ⊤ (δ t₁) ≤ DInf :=
    (lpNorm_top_le_iff hD).2 (mem_boxBall_iff.1 (hδ_mem t₁))
  have hδ₂ : Convex.lpNorm ⊤ (δ t₂) ≤ DInf :=
    (lpNorm_top_le_iff hD).2 (mem_boxBall_iff.1 (hδ_mem t₂))
  have hm_bd : m + 2 ≤ N := by
    have hsub : t₂.1 - a = n₂.1 - n₁.1 - 1 := by simp [a, t₁, t₂]; omega
    omega
  calc Convex.lpNorm ⊤ (nonconvexUnifEvalPoint x δ s t₁ - nonconvexUnifEvalPoint x δ s t₂)
      = Convex.lpNorm ⊤ ((s t₁ - 1) • δ t₁ + (-(x t₂.1 - x a)) + (-s t₂) • δ t₂) := by rw [hdiff]
    _ ≤ (Convex.lpNorm ⊤ ((s t₁ - 1) • δ t₁) + Convex.lpNorm ⊤ (-(x t₂.1 - x a))) +
          Convex.lpNorm ⊤ ((-s t₂) • δ t₂) :=
          (Convex.lpNorm_add_le le_top _ _).trans
            (add_le_add (Convex.lpNorm_add_le le_top _ _) le_rfl)
    _ = |s t₁ - 1| * Convex.lpNorm ⊤ (δ t₁) + Convex.lpNorm ⊤ (x t₂.1 - x a) +
          |-s t₂| * Convex.lpNorm ⊤ (δ t₂) := by
          rw [Convex.lpNorm_smul le_top, Convex.lpNorm_neg, Convex.lpNorm_smul le_top]
    _ ≤ 1 * DInf + (∑ j ∈ Finset.range m, Convex.lpNorm ⊤ (padSeq δ (a + j))) + 1 * DInf := by
          refine add_le_add (add_le_add
            (mul_le_mul hs₁ hδ₁ (Convex.lpNorm_nonneg ⊤ _) zero_le_one) ?_)
            (mul_le_mul hs₂ hδ₂ (Convex.lpNorm_nonneg ⊤ _) zero_le_one)
          rw [htel_m]
          exact lpNorm_sum_le le_top (Finset.range m) (fun j ↦ padSeq δ (a + j))
    _ ≤ 1 * DInf + (m : ℝ) * DInf + 1 * DInf := by
          refine add_le_add (add_le_add le_rfl ?_) le_rfl
          exact (Finset.sum_le_sum fun j _ ↦ hpad_bd j).trans (by simp)
    _ = ((m + 2 : ℕ) : ℝ) * DInf := by push_cast; ring
    _ ≤ (N : ℝ) * DInf := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_bd) hD

/-- **Block `ℓ_∞`-diameter bound (`eq:Sk-diam-as`)**: any two query points `w_{kN + n₁}`,
`w_{kN + n₂}` in the `k`-th block satisfy `‖w_{kN + n₁} - w_{kN + n₂}‖_∞ ≤ N D_∞`. -/
theorem nonconvex_unif_diam_le {d K N : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {δ : Fin (K * N) → EuclideanSpace ℝ (Fin d)} {s : Fin (K * N) → ℝ}
    {DInf : ℝ} (hD : 0 ≤ DInf)
    (hx_succ : ∀ t : Fin (K * N), x (t.1 + 1) = x t.1 + δ t)
    (hδ_mem : ∀ t : Fin (K * N), δ t ∈ boxBall DInf)
    (hs_mem : ∀ t : Fin (K * N), s t ∈ Set.Icc 0 1)
    (k : Fin K) (n₁ n₂ : Fin N) :
    Convex.lpNorm ⊤
      (nonconvexUnifEvalPoint x δ s ⟨k.1 * N + n₁.1, nonconvexUnif_block_idx_lt k n₁⟩ -
        nonconvexUnifEvalPoint x δ s ⟨k.1 * N + n₂.1, nonconvexUnif_block_idx_lt k n₂⟩) ≤
      (N : ℝ) * DInf := by
  rcases le_total n₁ n₂ with h | h
  · exact nonconvex_unif_diam_le_of_le hD hx_succ hδ_mem hs_mem k h
  · rw [← Convex.lpNorm_neg ⊤, neg_sub]
    exact nonconvex_unif_diam_le_of_le hD hx_succ hδ_mem hs_mem k h

/-- **Uniform Goldstein feasibility (`arxiv.tex:1567-1577`)**: when `D_∞ = δ_stat / N`, the
`k`-th block query points `S_k` lie in `B_∞(w̄^k, δ_stat)`, certify `IsFeasibleGoldsteinUniform`,
and bound `‖∇f(w̄^k)‖_{1,∞}^{[δ_stat]_{Gs}} ≤ ‖(1/N) ∑_{j < N} ∇f(w_{kN + j})‖₁`. -/
theorem nonconvex_unif_feasible {d K N : ℕ} (hN : 1 ≤ N)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {δ : Fin (K * N) → EuclideanSpace ℝ (Fin d)} {s : Fin (K * N) → ℝ}
    {δ_stat : ℝ} (hδ_stat : 0 ≤ δ_stat)
    (hx_succ : ∀ t : Fin (K * N), x (t.1 + 1) = x t.1 + δ t)
    (hδ_mem : ∀ t : Fin (K * N), δ t ∈ boxBall (δ_stat / N))
    (hs_mem : ∀ t : Fin (K * N), s t ∈ Set.Icc 0 1)
    (k : Fin K) :
    let w := nonconvexUnifEvalPoint x δ s
    let wbar := nonconvexUnifBlockAvg K N w k
    IsFeasibleGoldsteinUniform f ⊤ δ_stat wbar N
      (fun j : Fin N ↦ w ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩) ∧
    goldsteinMeasure f 1 ⊤ δ_stat wbar ≤
      Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N,
        gradient f (w ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩)) := by
  intro w wbar
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  have hD : 0 ≤ δ_stat / N := div_nonneg hδ_stat hNpos.le
  let y : Fin N → RVec d := fun j ↦ w ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩
  have hball : ∀ j : Fin N, y j ∈ lpBall ⊤ wbar δ_stat := by
    intro j
    rw [mem_lpBall_iff]
    have hdiff : y j - wbar = (N : ℝ)⁻¹ • ∑ j' : Fin N, (y j - y j') := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
      rfl
    rw [hdiff, Convex.lpNorm_smul le_top, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * Convex.lpNorm ⊤ (∑ j' : Fin N, (y j - y j'))
        ≤ (N : ℝ)⁻¹ * ∑ j' : Fin N, Convex.lpNorm ⊤ (y j - y j') :=
            mul_le_mul_of_nonneg_left (lpNorm_sum_le le_top Finset.univ _)
              (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _j' : Fin N, (N : ℝ) * (δ_stat / N) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j' _ ↦
              nonconvex_unif_diam_le hD hx_succ hδ_mem hs_mem k j j') (inv_nonneg.mpr hNpos.le)
      _ = δ_stat := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
  have hfeas : IsFeasibleGoldsteinUniform f ⊤ δ_stat wbar N y :=
    isFeasibleGoldsteinUniform_iff.2 ⟨lt_of_lt_of_le zero_lt_one hN, hball, rfl, fun j ↦ hf (y j)⟩
  exact ⟨hfeas, goldsteinMeasure_le_of_feasible hfeas⟩

end BlockGoldstein

/-! ### General and specialized non-convex convergence theorems (`thm:nonconvex-bound-unif`) -/

section ConvergenceBounds

private lemma nonconvex_bound_unif_block_le {d K N : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : RVec d → ℝ} (hf_diff : Differentiable ℝ f)
    {Δ₀ : RVec d} {DInf : ℝ} (hD : 0 ≤ DInf) (hΔ₀ : Δ₀ ∈ boxBall DInf)
    {g n δ_fin w : Fin (K * N) → Ω → RVec d} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L)
    (hδ_eq : ∀ (t : Fin (K * N)) ω, δ_fin t ω =
      (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω) (padSeq fun r ↦ n r ω) t.1).1)
    (𝒢 : Fin (K * N) → MeasurableSpace Ω) (h𝒢_le : ∀ t, 𝒢 t ≤ mΩ) (h𝒢_mono : Monotone 𝒢)
    (hg_adapt : ∀ u t : Fin (K * N), u < t → AEStronglyMeasurable[𝒢 t] (g u) P)
    (hw_adapt : ∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (w t) P)
    (hn_law : ∀ t : Fin (K * N), HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin (K * N),
      IndepFun (fun ω ↦ (g t ω, fun u : Fin t ↦
        (g ⟨u.1, lt_trans u.2 t.2⟩ ω, n ⟨u.1, lt_trans u.2 t.2⟩ ω))) (n t) P)
    (hg_cond : ∀ (t : Fin (K * N)) (i : Fin d),
      P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦ gradient f (w t ω) i)
    (hint_grad : ∀ t : Fin (K * N), Integrable (fun ω ↦ gradient f (w t ω)) P)
    (hsq_grad : ∀ (t : Fin (K * N)) (i : Fin d),
      Integrable (fun ω ↦ (gradient f (w t ω) i) ^ 2) P)
    (hgrad_var : ∀ (t : Fin (K * N)) (i : Fin d),
      ∫ ω, (g t ω i - gradient f (w t ω) i) ^ 2 ∂P ≤ (L i) ^ 2)
    (hgδ_int : ∀ t : Fin (K * N), Integrable (fun ω ↦ ⟪g t ω, δ_fin t ω⟫_ℝ) P)
    (k : Fin K) :
    let uhat : Ω → RVec d := fun ω ↦
      ∑ j : Fin N, gradient f (w ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω)
    ∑ j : Fin N, ∫ ω, ⟪g ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω,
      δ_fin ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω⟫_ℝ ∂P ≤
      -DInf * ∫ ω, Convex.lpNorm 1 (uhat ω) ∂P + 7 * DInf * (∑ i : Fin d, L i) * Real.sqrt N := by
  intro uhat
  let m₀ := k.1 * N
  let g_k : Fin N → Ω → RVec d := fun j ω ↦ g ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩ ω
  let n_k : Fin N → Ω → RVec d := fun j ω ↦ n ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩ ω
  let w_k : Fin N → Ω → RVec d := fun j ω ↦ w ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩ ω
  let δ_k : Fin N → Ω → RVec d := fun j ω ↦ δ_fin ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩ ω
  let eps_k : Fin N → Ω → RVec d := fun j ω ↦ g_k j ω - gradient f (w_k j ω)
  let ℱ_k : Fin N → MeasurableSpace Ω := fun j ↦ 𝒢 ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩
  have huhat_int : Integrable uhat P := integrable_finsetSum Finset.univ fun j _ ↦ hint_grad _
  let u : Ω → RVec d := fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ -DInf * Real.sign (uhat ω i)
  have hu_mem : ∀ ω, u ω ∈ boxBall DInf := fun ω ↦ mem_boxBall_iff.2 fun i ↦ by
    change |-DInf * Real.sign (uhat ω i)| ≤ DInf
    rw [abs_mul, abs_neg, abs_of_nonneg hD]
    rcases Real.sign_apply_eq (uhat ω i) with h | h | h <;> norm_num [h, hD]
  have hu_meas : AEStronglyMeasurable u P := by
    let φ : RVec d → RVec d := fun v ↦ WithLp.toLp 2 fun i ↦ -DInf * Real.sign (v i)
    have hφ : Measurable φ := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ (measurable_const.mul measurable_real_sign).comp
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable)
    exact (hφ.comp_aemeasurable huhat_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have huhat_inner : ∀ ω, ⟪uhat ω, u ω⟫_ℝ = -DInf * Convex.lpNorm 1 (uhat ω) := fun ω ↦ by
    rw [PiLp.inner_apply, Convex.lpNorm_one_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change inner ℝ (uhat ω i) (-DInf * Real.sign (uhat ω i)) = -DInf * |uhat ω i|
    rw [Real.inner_apply]
    rcases lt_trichotomy (uhat ω i) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have heps_int : ∀ j : Fin N, Integrable (eps_k j) P := fun j ↦
    (hL.integrable _).sub (hint_grad _)
  have heps_sq : ∀ (j : Fin N) (i : Fin d), Integrable (fun ω ↦ (eps_k j ω i) ^ 2) P := by
    intro j i
    have hgi_sq := hL.integrable_coord_sq ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩ i
    have hgr_sq := hsq_grad ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩ i
    have hsm : AEStronglyMeasurable (fun ω ↦ (eps_k j ω i) ^ 2) P :=
      ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
        (heps_int j).aestronglyMeasurable).pow 2
    refine ((hgi_sq.add hgr_sq).const_mul 2).mono hsm (ae_of_all P fun ω ↦ ?_)
    have hnn : 0 ≤ 2 * ((g_k j ω i) ^ 2 + (gradient f (w_k j ω) i) ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (g_k j ω i - gradient f (w_k j ω) i) ^ 2 ≤
      |2 * ((g_k j ω i) ^ 2 + (gradient f (w_k j ω) i) ^ 2)|
    rw [abs_of_nonneg hnn]; nlinarith [sq_nonneg (g_k j ω i + gradient f (w_k j ω) i)]
  have hgrad_meas : Measurable (gradient f) := measurable_gradient_of_differentiable hf_diff
  have heps_adapt : ∀ (j₁ j₂ : Fin N) (i : Fin d), j₁ < j₂ →
      AEStronglyMeasurable[ℱ_k j₂] (fun ω ↦ eps_k j₁ ω i) P := by
    intro j₁ j₂ i hj₁₂
    let tj₁ : Fin (K * N) := ⟨m₀ + j₁.1, nonconvexUnif_block_idx_lt k j₁⟩
    have hlt : tj₁ < ⟨m₀ + j₂.1, nonconvexUnif_block_idx_lt k j₂⟩ := Nat.add_lt_add_left hj₁₂ m₀
    exact ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable (hg_adapt _ _ hlt)).sub
      ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
        (aestronglyMeasurable_comp_measurable hgrad_meas ((hw_adapt tj₁).mono (h𝒢_mono hlt.le))))
  have heps_mart : ∀ (j : Fin N) (i : Fin d), P[fun ω ↦ eps_k j ω i | ℱ_k j] =ᵐ[P] 0 := by
    intro j i
    let tj : Fin (K * N) := ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩
    have hgi_int := (integrable_piLp_iff (q := 2)).1 (hL.integrable tj) i
    have hgr_int := (integrable_piLp_iff (q := 2)).1 (hint_grad tj) i
    have hgr_ad : AEStronglyMeasurable[ℱ_k j] (fun ω ↦ gradient f (w_k j ω) i) P :=
      (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
        (aestronglyMeasurable_comp_measurable hgrad_meas (hw_adapt tj))
    have hce_gr := condExp_of_aestronglyMeasurable' (h𝒢_le tj) hgr_ad hgr_int
    filter_upwards [condExp_sub hgi_int hgr_int (ℱ_k j), hg_cond tj i, hce_gr] with ω h1 h2 h3
    change P[(fun ω ↦ g tj ω i) - (fun ω ↦ gradient f (w tj ω) i) | ℱ_k j] ω = 0
    dsimp only [Pi.sub_apply, ℱ_k, w_k, tj] at h1 h2 h3 ⊢
    rw [h1, h2, h3, sub_self]
  have hmart_le := expect_l1Norm_sum_martingale_le_of_condExp ℱ_k (fun j ↦ h𝒢_le _) eps_k L
    hL.nonneg heps_int heps_sq heps_adapt heps_mart (fun j i ↦ hgrad_var _ i)
  let tr ω := nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω) (padSeq fun r ↦ n r ω)
  let G_ub ω : RVec d := WithLp.toLp 2 fun i ↦ coordHistNorm (fun r : Fin (K * N) ↦ g r ω) i
  have hX : IsConvexDomain (boxBall (d := d) DInf) (2 * DInf) := by
    simpa using isConvexDomain_boxBall (d := d) (mul_nonneg zero_le_two hD)
  have htr_m : AEStronglyMeasurable (fun ω ↦ tr ω m₀) P := by
    have hm := measurable_onlineStoSignSGDTrajFrom_fin (T := K * N) hX
      (fun _ ↦ 2 * DInf / Real.sqrt N) m₀
    have harg : AEMeasurable (fun ω ↦ (Δ₀, (0 : RVec d), (fun s : Fin (K * N) ↦ g s ω),
        (fun s : Fin (K * N) ↦ n s ω))) P :=
      aemeasurable_const.prodMk (aemeasurable_const.prodMk
        ((aemeasurable_pi_iff.mpr fun s ↦ (hL.aestronglyMeasurable s).aemeasurable).prodMk
          (aemeasurable_pi_iff.mpr fun s ↦ (hn_law s).aemeasurable)))
    dsimp only [tr]; simp_rw [nonconvexUnifDeltaTraj_def, onlineStoSignSGDTraj_def]
    exact (hm.comp_aemeasurable harg).aestronglyMeasurable
  have hG_ub_bd : ∀ ω i,
      (onlineStoSignSGDTrajFrom (boxBall DInf) (tr ω m₀).1 (tr ω m₀).2 (padSeq fun j ↦ g_k j ω)
        (fun _ ↦ 2 * DInf / Real.sqrt N) (padSeq fun j ↦ n_k j ω) N).2 i ≤ G_ub ω i := by
    intro ω i
    rw [delta_traj_shift DInf Δ₀ (fun r ↦ g r ω) (fun r ↦ n r ω) k N le_rfl]
    have hmN : m₀ + N ≤ K * N :=
      (show m₀ + N = (k.1 + 1) * N by ring) ▸ Nat.mul_le_mul_right N k.2
    dsimp only [tr]; simp_rw [nonconvexUnifDeltaTraj_def, onlineStoSignSGDTraj_def]
    calc (onlineStoSignSGDTrajFrom (boxBall DInf) Δ₀ 0 (padSeq fun r ↦ g r ω)
            (fun _ ↦ 2 * DInf / Real.sqrt N) (padSeq fun r ↦ n r ω) (m₀ + N)).2 i
        ≤ (onlineStoSignSGDTrajFrom (boxBall DInf) Δ₀ 0 (padSeq fun r ↦ g r ω)
            (fun _ ↦ 2 * DInf / Real.sqrt N) (padSeq fun r ↦ n r ω) (K * N)).2 i :=
            onlineStoSignSGDTrajFrom_G_mono (boxBall DInf) Δ₀ 0 _ _ _ hmN i
      _ ≤ coordHistNorm (fun s : Fin (K * N) ↦ padSeq (fun r ↦ g r ω) s.1) i := by
            rw [← onlineStoSignSGDTraj_def]
            exact onlineStoSignSGDTraj_G_le_coordHistNorm (boxBall DInf) Δ₀ _ _ _ le_rfl i
      _ = G_ub ω i := by simp only [G_ub, padSeq_fin]
  have hG_ub_l1 : ∀ ω, Convex.lpNorm 1 (G_ub ω) = ∑ i : Fin d, coordHistNorm (fun r ↦ g r ω) i :=
    fun ω ↦ (Convex.lpNorm_one_eq _).trans (Finset.sum_congr rfl fun i _ ↦
      abs_of_nonneg (coordHistNorm_nonneg _ i))
  have hG_ub_int : Integrable (fun ω ↦ Convex.lpNorm 1 (G_ub ω)) P := by
    simp_rw [hG_ub_l1]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hL.integrable_coordHistNorm i
  have hG_ub_exp : ∫ ω, Convex.lpNorm 1 (G_ub ω) ∂P ≤ ∑ i : Fin d, L i := by
    simp_rw [hG_ub_l1]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hL.integrable_coordHistNorm i]
    exact Finset.sum_le_sum fun i _ ↦ hL.integral_coordHistNorm_le i
  have hreg := oco_block_expected_regret_bound_const hD
    (fun ω ↦ nonconvexUnifDeltaTraj_fst_mem_boxBall hD N hΔ₀ _ _ m₀)
    (continuous_fst.comp_aestronglyMeasurable htr_m)
    (continuous_snd.comp_aestronglyMeasurable htr_m)
    (fun j ↦ hL.aestronglyMeasurable _) hG_ub_bd hG_ub_int hG_ub_exp
    (fun j ↦ hn_law _) (fun j ↦ block_indepFun_of_global hD Δ₀ hn_indep k j)
  have htraj_eq : ∀ (j : Fin N) ω,
      (onlineStoSignSGDTrajFrom (boxBall DInf) (tr ω m₀).1 (tr ω m₀).2 (padSeq fun r ↦ g_k r ω)
        (fun _ ↦ 2 * DInf / Real.sqrt N) (padSeq fun r ↦ n_k r ω) j.1).1 = δ_k j ω :=
    fun j ω ↦ by
      rw [delta_traj_shift DInf Δ₀ (fun r ↦ g r ω) (fun r ↦ n r ω) k j.1 j.2.le]
      exact (hδ_eq ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω).symm
  have hgu_int : Integrable (fun ω ↦ ∑ j : Fin N, ⟪g_k j ω, u ω⟫_ℝ) P := by
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hgi := hL.integrable ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩
    have hsm : AEStronglyMeasurable (fun ω ↦ ⟪g_k j ω, u ω⟫_ℝ) P :=
      continuous_inner.comp_aestronglyMeasurable (hgi.aestronglyMeasurable.prodMk hu_meas)
    have hl1 : Integrable (fun ω ↦ Convex.lpNorm 1 (g_k j ω)) P := by
      simp_rw [Convex.lpNorm_one_eq]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        ((integrable_piLp_iff (q := 2)).1 hgi i).abs
    refine (hl1.mul_const DInf).mono' hsm (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (Convex.abs_inner_le_lpNorm_mul (p := 1) (q := ⊤) _ _).trans
      (mul_le_mul_of_nonneg_left ((lpNorm_top_le_iff hD).2 (mem_boxBall_iff.1 (hu_mem ω)))
        (Convex.lpNorm_nonneg 1 _))
  have hg_δ_k_int : Integrable (fun ω ↦ ∑ j : Fin N, ⟪g_k j ω, δ_k j ω⟫_ℝ) P :=
    integrable_finsetSum Finset.univ fun j _ ↦ hgδ_int _
  have hg_diff_int : Integrable (fun ω ↦ ∑ j : Fin N, ⟪g_k j ω, δ_k j ω - u ω⟫_ℝ) P := by
    rw [show (fun ω ↦ ∑ j : Fin N, ⟪g_k j ω, δ_k j ω - u ω⟫_ℝ) =
        fun ω ↦ (∑ j : Fin N, ⟪g_k j ω, δ_k j ω⟫_ℝ) - ∑ j : Fin N, ⟪g_k j ω, u ω⟫_ℝ from
      funext fun ω ↦ by simp [inner_sub_right, Finset.sum_sub_distrib]]
    exact hg_δ_k_int.sub hgu_int
  have hreg_le : ∫ ω, (∑ j : Fin N, ⟪g_k j ω, δ_k j ω - u ω⟫_ℝ) ∂P ≤
      6 * DInf * (∑ i : Fin d, L i) * Real.sqrt N := by
    have hreg_eq : (fun ω ↦ sSup ((fun z ↦ ∑ j : Fin N, ⟪g_k j ω, δ_k j ω - z⟫_ℝ) ''
        boxBall DInf)) = fun ω ↦ sSup ((fun z ↦ ∑ j : Fin N, ⟪g ⟨m₀ + j.1,
          nonconvexUnif_block_idx_lt k j⟩ ω, (onlineStoSignSGDTrajFrom (boxBall DInf) (tr ω m₀).1
            (tr ω m₀).2 (padSeq fun s ↦ g ⟨m₀ + s.1, nonconvexUnif_block_idx_lt k s⟩ ω)
            (fun _ ↦ 2 * DInf / Real.sqrt N) (padSeq fun s ↦ n_k s ω) j.1).1 - z⟫_ℝ) ''
        boxBall DInf) :=
      funext fun ω ↦ congrArg (sSup <| · '' boxBall DInf)
        (funext fun z ↦ Finset.sum_congr rfl fun j _ ↦ by rw [htraj_eq j ω])
    refine (integral_mono hg_diff_int (hreg_eq ▸ hreg.1) fun ω ↦ le_csSup
      ((isCompact_boxBall DInf).image (continuous_finsetSum Finset.univ fun _ _ ↦
        continuous_inner.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))
        ).bddAbove ⟨u ω, hu_mem ω, rfl⟩).trans (hreg_eq ▸ hreg.2)
  have huhat_l1_int : Integrable (fun ω ↦ Convex.lpNorm 1 (uhat ω)) P := by
    simp_rw [Convex.lpNorm_one_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_piLp_iff (q := 2)).1 huhat_int i).abs
  have heps_l1_int : Integrable (fun ω ↦ Convex.lpNorm 1 (∑ j : Fin N, eps_k j ω)) P := by
    simp_rw [Convex.lpNorm_one_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ ((integrable_piLp_iff (q := 2)).1
      (integrable_finsetSum Finset.univ fun j _ ↦ heps_int j) i).abs
  have hgu_le : ∫ ω, (∑ j : Fin N, ⟪g_k j ω, u ω⟫_ℝ) ∂P ≤
      -DInf * ∫ ω, Convex.lpNorm 1 (uhat ω) ∂P + DInf * (Real.sqrt N * ∑ i : Fin d, L i) := by
    have hpt : ∀ ω, ∑ j : Fin N, ⟪g_k j ω, u ω⟫_ℝ ≤
        -DInf * Convex.lpNorm 1 (uhat ω) +
          DInf * Convex.lpNorm 1 (∑ j : Fin N, eps_k j ω) := fun ω ↦ by
      have hsplit_u : ∑ j : Fin N, ⟪g_k j ω, u ω⟫_ℝ =
          ⟪uhat ω, u ω⟫_ℝ + ⟪∑ j : Fin N, eps_k j ω, u ω⟫_ℝ := by
        rw [← sum_inner, ← inner_add_left]
        refine congrArg (⟪·, u ω⟫_ℝ) ?_
        dsimp only [uhat, eps_k, g_k, w_k]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (add_sub_cancel _ _).symm
      rw [hsplit_u, huhat_inner ω]
      have h2 : ⟪∑ j : Fin N, eps_k j ω, u ω⟫_ℝ ≤
          DInf * Convex.lpNorm 1 (∑ j : Fin N, eps_k j ω) :=
        (le_abs_self _).trans ((Convex.abs_inner_le_lpNorm_mul (p := 1) (q := ⊤) _ _).trans <|
          (mul_le_mul_of_nonneg_left ((lpNorm_top_le_iff hD).2 (mem_boxBall_iff.1 (hu_mem ω)))
            (Convex.lpNorm_nonneg 1 _)).trans_eq (mul_comm _ _))
      linarith
    calc ∫ ω, (∑ j : Fin N, ⟪g_k j ω, u ω⟫_ℝ) ∂P
        ≤ ∫ ω, (-DInf * Convex.lpNorm 1 (uhat ω) +
            DInf * Convex.lpNorm 1 (∑ j : Fin N, eps_k j ω)) ∂P :=
            integral_mono hgu_int ((huhat_l1_int.const_mul (-DInf)).add
              (heps_l1_int.const_mul DInf)) hpt
      _ = -DInf * ∫ ω, Convex.lpNorm 1 (uhat ω) ∂P +
            DInf * ∫ ω, Convex.lpNorm 1 (∑ j : Fin N, eps_k j ω) ∂P := by
            rw [integral_add (huhat_l1_int.const_mul (-DInf)) (heps_l1_int.const_mul DInf),
              integral_const_mul, integral_const_mul]
      _ ≤ -DInf * ∫ ω, Convex.lpNorm 1 (uhat ω) ∂P + DInf * (Real.sqrt N * ∑ i : Fin d, L i) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hmart_le hD)
  have hsplit_blk : ∑ j : Fin N, ∫ ω, ⟪g_k j ω, δ_k j ω⟫_ℝ ∂P =
      ∫ ω, (∑ j : Fin N, ⟪g_k j ω, u ω⟫_ℝ) ∂P +
        ∫ ω, (∑ j : Fin N, ⟪g_k j ω, δ_k j ω - u ω⟫_ℝ) ∂P := by
    rw [← integral_add hgu_int hg_diff_int, ← integral_finsetSum Finset.univ
      fun j _ ↦ hgδ_int ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← inner_add_right, add_sub_cancel]
  dsimp only [g_k, δ_k] at hsplit_blk
  calc ∑ j : Fin N, ∫ ω, ⟪g ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩ ω,
        δ_fin ⟨m₀ + j.1, nonconvexUnif_block_idx_lt k j⟩ ω⟫_ℝ ∂P
      = ∫ ω, (∑ j : Fin N, ⟪g_k j ω, u ω⟫_ℝ) ∂P +
          ∫ ω, (∑ j : Fin N, ⟪g_k j ω, δ_k j ω - u ω⟫_ℝ) ∂P := hsplit_blk
    _ ≤ (-DInf * ∫ ω, Convex.lpNorm 1 (uhat ω) ∂P + DInf * (Real.sqrt N * ∑ i : Fin d, L i)) +
          6 * DInf * (∑ i : Fin d, L i) * Real.sqrt N := add_le_add hgu_le hreg_le
    _ = -DInf * ∫ ω, Convex.lpNorm 1 (uhat ω) ∂P +
          7 * DInf * (∑ i : Fin d, L i) * Real.sqrt N := by ring

/-- **General non-convex convergence bound (`eq:pre-bound-as`, `arxiv.tex:1564-1566`)** for
Algorithm 3 (`alg:nonconvex-stosignsgd-uniform`) with arbitrary `1 ≤ K`, `1 ≤ N`, `0 < δ_stat`,
and `D_∞ = δ_stat / N`. -/
theorem nonconvex_bound_unif_general {d K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_wb : IsWellBehaved f)
    (hf_bdd : BddBelow (Set.range f))
    {x₀ Δ₀ : EuclideanSpace ℝ (Fin d)} {δ_stat Δf : ℝ} (hδ_stat : 0 < δ_stat)
    (hΔ₀ : Δ₀ ∈ boxBall (δ_stat / N)) (hΔf : f x₀ - sInf (Set.range f) ≤ Δf)
    {g n : Fin (K * N) → Ω → EuclideanSpace ℝ (Fin d)} {s : Fin (K * N) → Ω → ℝ}
    {L : Fin d → ℝ} (hL : HasCoordGradHistBound P g L)
    (𝒢 : Fin (K * N) → MeasurableSpace Ω) (h𝒢_le : ∀ t, 𝒢 t ≤ mΩ) (h𝒢_mono : Monotone 𝒢)
    (hg_adapt : ∀ u t : Fin (K * N), u < t → AEStronglyMeasurable[𝒢 t] (g u) P)
    (hn_adapt : ∀ u t : Fin (K * N), u < t → AEStronglyMeasurable[𝒢 t] (n u) P)
    (hs_adapt : ∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (s t) P)
    (hn_law : ∀ t : Fin (K * N), HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin (K * N),
      IndepFun (fun ω ↦ (g t ω, fun u : Fin t ↦
        (g ⟨u.1, lt_trans u.2 t.2⟩ ω, n ⟨u.1, lt_trans u.2 t.2⟩ ω))) (n t) P)
    (hs_law : ∀ t : Fin (K * N), HasLaw (s t) (uniformMeasure 0 1) P)
    (hs_indep : ∀ t : Fin (K * N),
      IndepFun (fun ω ↦
        (nonconvexUnifIterTraj x₀ (fun m ↦
          (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) m).1) t.1,
         (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) t.1).1)) (s t) P)
    (hg_cond : ∀ (t : Fin (K * N)) (i : Fin d),
      P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦
        gradient f (nonconvexUnifEvalPoint
          (nonconvexUnifIterTraj x₀ (fun m ↦
            (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
              (padSeq fun r ↦ n r ω) m).1))
          (fun m ↦ (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) m.1).1)
          (fun m ↦ s m ω) t) i) :
    let δ := fun m ω ↦ (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
      (padSeq fun r ↦ n r ω) m).1
    let x := fun m ω ↦ nonconvexUnifIterTraj x₀ (fun r ↦ δ r ω) m
    let w := fun t ω ↦ nonconvexUnifEvalPoint (fun m ↦ x m ω) (fun m ↦ δ m.1 ω) (fun m ↦ s m ω) t
    let wbar := fun k ω ↦ nonconvexUnifBlockAvg K N (fun t ↦ w t ω) k
    let B := Δf / (δ_stat * K) + 7 * (∑ i : Fin d, L i) / Real.sqrt N
    (∀ k : Fin K, Integrable (fun ω ↦ Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N,
      gradient f (w ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω))) P) ∧
    ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N,
      gradient f (w ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω)) ∂P ≤ B) ∧
    ((K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
      ∫⁻ ω, ENNReal.ofReal (goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) ∂P ≤ ENNReal.ofReal B) ∧
    (∃ (ω : Ω) (k : Fin K), IsGoldsteinStationaryPoint f 1 ⊤ δ_stat B (wbar k ω)) ∧
    ((∀ k : Fin K, Integrable (fun ω ↦ goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) P) →
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω) ∂P ≤ B) := by
  intro δ x w wbar B
  let DInf := δ_stat / N
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hK)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  have hDpos : 0 < DInf := div_pos hδ_stat hNpos
  have hD : 0 ≤ DInf := hDpos.le
  let δ_fin : Fin (K * N) → Ω → RVec d := fun t ω ↦ δ t.1 ω
  have hδ_mem : ∀ (t : Fin (K * N)) ω, δ_fin t ω ∈ boxBall DInf := fun t ω ↦
    nonconvexUnifDeltaTraj_fst_mem_boxBall hD N hΔ₀ _ _ t.1
  have hx₀ : ∀ ω, x 0 ω = x₀ := fun ω ↦ nonconvexUnifIterTraj_zero x₀ _
  have hx_succ : ∀ (t : Fin (K * N)) ω, x (t.1 + 1) ω = x t.1 ω + δ_fin t ω := fun t ω ↦
    nonconvexUnifIterTraj_succ x₀ _ t.1
  have hw_eq : ∀ (t : Fin (K * N)) ω, w t ω = x t.1 ω + s t ω • δ_fin t ω := fun t ω ↦ rfl
  have hδ_adapt : ∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (δ_fin t) P := fun t ↦
    continuous_fst.comp_aestronglyMeasurable
      (delta_aestronglyMeasurable_of_adapt hD N Δ₀ 𝒢 hg_adapt hn_adapt t t.1 le_rfl)
  have hx_adapt : ∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (fun ω ↦ x t.1 ω) P := fun t ↦ by
    have heq : (fun ω ↦ x t.1 ω) =
        fun ω ↦ nonconvexUnifIterTraj x₀ (padSeq fun m ↦ δ_fin m ω) t.1 := funext fun ω ↦ by
      have hsub : ∀ k : ℕ, k ≤ t.1 → nonconvexUnifIterTraj x₀ (fun r ↦ δ r ω) k =
          nonconvexUnifIterTraj x₀ (padSeq fun m ↦ δ_fin m ω) k := fun k hk ↦ by
        induction k with
        | zero => simp
        | succ m ih =>
            have hk_lt : m < t.1 := hk
            simp only [nonconvexUnifIterTraj_succ, ih hk_lt.le,
              padSeq_of_lt _ (lt_trans hk_lt t.2), δ_fin]
      exact hsub t.1 le_rfl
    rw [heq]; exact iter_aestronglyMeasurable_of_adapt 𝒢 h𝒢_mono hδ_adapt t t.1 le_rfl
  have hw_adapt : ∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (w t) P := fun t ↦
    (hx_adapt t).add ((hs_adapt t).smul (hδ_adapt t))
  have ⟨hf_diff, _⟩ := isWellBehaved_iff.mp hf_wb
  have ⟨_, hint_grad, hsq_grad, hgrad_var⟩ := grad_eval_l2_stats_of_condExp hL 𝒢 h𝒢_le hg_cond
  have hftc := fun t ↦ nonconvex_unif_ftc_step hf_wb hD hx₀ hx_succ hδ_mem hw_eq hL hs_law
    hs_indep 𝒢 h𝒢_le hδ_adapt hg_cond t
  have hΔ_lb : -Δf ≤ ∑ k : Fin K, ∑ j : Fin N,
      ∫ ω, ⟪g ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω,
        δ_fin ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω⟫_ℝ ∂P := by
    have htel_sum : ∀ ω, f (x (K * N) ω) - f x₀ =
        ∑ t : Fin (K * N), (f (x (t.1 + 1) ω) - f (x t.1 ω)) := fun ω ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ f (x (t + 1) ω) - f (x t ω))]
      have htel_n : ∀ m : ℕ, ∑ t ∈ Finset.range m, (f (x (t + 1) ω) - f (x t ω)) =
          f (x m ω) - f x₀ := fun m ↦ by
        induction m with
        | zero => simp [hx₀ ω]
        | succ r ih => rw [Finset.sum_range_succ, ih]; ring
      exact (htel_n (K * N)).symm
    have hpt : ∀ ω, -Δf ≤ ∑ t : Fin (K * N), (f (x (t.1 + 1) ω) - f (x t.1 ω)) := fun ω ↦ by
      rw [← htel_sum ω]; linarith [csInf_le hf_bdd ⟨x (K * N) ω, rfl⟩]
    have h1 : -Δf ≤ ∑ t : Fin (K * N), ∫ ω, (f (x (t.1 + 1) ω) - f (x t.1 ω)) ∂P :=
      (show -Δf = ∫ _ω, (-Δf) ∂P from by simp).trans_le
        ((integral_mono (integrable_const _) (integrable_finsetSum Finset.univ fun t _ ↦
          (hftc t).1) hpt).trans_eq (integral_finsetSum Finset.univ fun t _ ↦ (hftc t).1))
    rw [Finset.sum_congr rfl fun t _ ↦ (hftc t).2.2] at h1
    simpa only [sum_fin_mul_eq_sum_sum] using h1
  let uhat : Fin K → Ω → RVec d := fun k ω ↦
    ∑ j : Fin N, gradient f (w ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω)
  have hblk_bd : ∀ k : Fin K,
      ∑ j : Fin N, ∫ ω, ⟪g ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω,
        δ_fin ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω⟫_ℝ ∂P ≤
      -DInf * ∫ ω, Convex.lpNorm 1 (uhat k ω) ∂P +
        7 * DInf * (∑ i : Fin d, L i) * Real.sqrt N := fun k ↦
    nonconvex_bound_unif_block_le hf_diff hD hΔ₀ hL (fun _ _ ↦ rfl) 𝒢 h𝒢_le h𝒢_mono hg_adapt
      hw_adapt hn_law hn_indep hg_cond hint_grad hsq_grad hgrad_var (fun t ↦ (hftc t).2.1) k
  have hsum_uhat : ∑ k : Fin K, ∫ ω, Convex.lpNorm 1 (uhat k ω) ∂P ≤
      (Δf + 7 * K * DInf * (∑ i : Fin d, L i) * Real.sqrt N) / DInf := by
    have hcomb : -Δf ≤ -DInf * ∑ k : Fin K, ∫ ω, Convex.lpNorm 1 (uhat k ω) ∂P +
        7 * K * DInf * (∑ i : Fin d, L i) * Real.sqrt N :=
      hΔ_lb.trans ((Finset.sum_le_sum fun k _ ↦ hblk_bd k).trans_eq <| by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring)
    rw [le_div_iff₀ hDpos]; linarith
  let U : Fin K → Ω → ℝ := fun k ω ↦ Convex.lpNorm 1 ((N : ℝ)⁻¹ • uhat k ω)
  have hU_eq : ∀ k : Fin K, U k = fun ω ↦ (N : ℝ)⁻¹ * Convex.lpNorm 1 (uhat k ω) := fun k ↦
    funext fun ω ↦ by
      simp only [U, Convex.lpNorm_smul le_rfl, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
  have hU_int : ∀ k : Fin K, Integrable (U k) P := fun k ↦ by
    rw [hU_eq k]
    have hint : Integrable (fun ω ↦ Convex.lpNorm 1 (uhat k ω)) P := by
      simp_rw [Convex.lpNorm_one_eq]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        ((integrable_piLp_iff (q := 2)).1
          (integrable_finsetSum Finset.univ fun j _ ↦ hint_grad _) i).abs
    exact hint.const_mul (N : ℝ)⁻¹
  have hU_bound : (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, U k ω ∂P ≤ B := by
    have h1 : (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, U k ω ∂P =
        (K : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, Convex.lpNorm 1 (uhat k ω) ∂P := by
      simp_rw [hU_eq, integral_const_mul, ← Finset.mul_sum]; ring
    rw [h1]
    calc (K : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, Convex.lpNorm 1 (uhat k ω) ∂P
        ≤ (K : ℝ)⁻¹ * (N : ℝ)⁻¹ *
            ((Δf + 7 * K * DInf * (∑ i : Fin d, L i) * Real.sqrt N) / DInf) := by gcongr
      _ = B := by
            have hsqrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
            dsimp only [B, DInf]; field_simp [hKpos.ne', hNpos.ne', hδ_stat.ne', hsqrt_ne]
            calc Real.sqrt N * (N * Δf + (K * 7 * δ_stat * ∑ i : Fin d, L i) * Real.sqrt N)
                = Real.sqrt N * N * Δf +
                    (K * 7 * δ_stat * ∑ i : Fin d, L i) * (Real.sqrt N * Real.sqrt N) := by ring
              _ = N * (Δf * Real.sqrt N + K * 7 * δ_stat * ∑ i : Fin d, L i) := by
                    rw [Real.mul_self_sqrt hNpos.le]; ring
  have hs_ae : ∀ᵐ ω ∂P, ∀ t : Fin (K * N), s t ω ∈ Set.Icc 0 1 := by
    rw [ae_all_iff]; intro t
    have h1 : ∀ᵐ u ∂Measure.map (s t) P, u ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [(hs_law t).map_eq]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    exact ((ae_map_iff (hs_law t).aemeasurable measurableSet_Ioc).mp h1).mono fun _ h ↦
      Set.Ioc_subset_Icc_self h
  have hfeas_ae : ∀ᵐ ω ∂P, ∀ k : Fin K, goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω) ≤ U k ω := by
    filter_upwards [hs_ae] with ω hω k
    exact (nonconvex_unif_feasible hN hf_diff hδ_stat.le (fun t ↦ hx_succ t ω)
      (fun t ↦ hδ_mem t ω) hω k).2
  have hlint : (K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
      ∫⁻ ω, ENNReal.ofReal (goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) ∂P ≤ ENNReal.ofReal B := by
    have hU_nn : ∀ k : Fin K, 0 ≤ ∫ ω, U k ω ∂P := fun k ↦
      integral_nonneg fun _ ↦ Convex.lpNorm_nonneg 1 _
    calc (K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
            ∫⁻ ω, ENNReal.ofReal (goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) ∂P
        ≤ (K : ℝ≥0∞)⁻¹ * ∑ k : Fin K, ENNReal.ofReal (∫ ω, U k ω ∂P) := by
            gcongr with k
            exact (lintegral_mono_ae (hfeas_ae.mono fun ω hω ↦
              ENNReal.ofReal_le_ofReal (hω k))).trans_eq
              (ofReal_integral_eq_lintegral_ofReal (hU_int k)
                (ae_of_all P fun _ ↦ Convex.lpNorm_nonneg 1 _)).symm
      _ = ENNReal.ofReal ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, U k ω ∂P) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hKpos.le), ENNReal.ofReal_inv_of_pos hKpos,
              ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hU_nn k)]
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hU_bound
  have hexist : ∃ (ω : Ω) (k : Fin K), IsGoldsteinStationaryPoint f 1 ⊤ δ_stat B (wbar k ω) := by
    by_contra hno; push Not at hno; simp only [isGoldsteinStationaryPoint_iff, not_le] at hno
    let avgU : Ω → ℝ := fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, U k ω
    have havgU_int : Integrable avgU P :=
      (integrable_finsetSum Finset.univ fun k _ ↦ hU_int k).const_mul (K : ℝ)⁻¹
    have havgU_gt : ∀ᵐ ω ∂P, 0 < avgU ω - B := hfeas_ae.mono fun ω hω ↦ by
      have hω' : ∀ k : Fin K, B < U k ω := fun k ↦ lt_of_lt_of_le (hno ω k) (hω k)
      have hsum_gt : (K : ℝ) * B < ∑ k : Fin K, U k ω :=
        (show (K : ℝ) * B = ∑ _k : Fin K, B from by simp).symm ▸
          Finset.sum_lt_sum (fun k _ ↦ (hω' k).le) ⟨⟨0, hK⟩, Finset.mem_univ _, hω' ⟨0, hK⟩⟩
      have hinv_gt : B < avgU ω := by
        dsimp only [avgU]; rw [← inv_mul_cancel_left₀ hKpos.ne' B]
        exact mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hKpos)
      linarith
    have hdiff_m : AEStronglyMeasurable (fun ω ↦ avgU ω - B) P :=
      havgU_int.aestronglyMeasurable.sub aestronglyMeasurable_const
    have huniv : P (Function.support (fun ω ↦ avgU ω - B)) = 1 := by
      rw [← prob_compl_eq_zero_iff₀ hdiff_m.nullMeasurableSet_support]
      refine measure_mono_null ?_ (ae_iff.1 havgU_gt)
      intro ω hω hlt
      exact hω (ne_of_gt hlt)
    have hpos_int : 0 < ∫ ω, (avgU ω - B) ∂P := by
      rw [integral_pos_iff_support_of_nonneg_ae (havgU_gt.mono fun _ h ↦ h.le)
        (havgU_int.sub (integrable_const B))]
      simp [huniv]
    rw [integral_sub havgU_int (integrable_const B), integral_const, probReal_univ, one_smul]
      at hpos_int
    have havgU_val : ∫ ω, avgU ω ∂P = (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, U k ω ∂P := by
      dsimp only [avgU]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hU_int k]
    linarith
  have hboch : (∀ k : Fin K, Integrable (fun ω ↦ goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) P) →
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω) ∂P ≤ B := fun hgm ↦
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
      integral_mono_ae (hgm k) (hU_int k) (hfeas_ae.mono fun ω hω ↦ hω k))
      (inv_nonneg.mpr hKpos.le)).trans hU_bound
  exact ⟨hU_int, hU_bound, hlint, hexist, hboch⟩

private lemma nonconvex_bound_unif_ceil_step {d K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : RVec d → ℝ} {δ_stat Δf eps normL rootC B_out : ℝ}
    (hδ_stat : 0 < δ_stat) (heps : 0 < eps) (hL_pos : 0 < normL) (hroot : 0 < rootC)
    (hK_le : 3 * Δf / (eps * δ_stat) ≤ (K : ℝ))
    (hN_le : rootC ^ 2 * normL ^ 2 / (4 * eps ^ 2) ≤ (N : ℝ))
    (hBout : (1 / 3 + 14 / rootC) * eps ≤ B_out)
    {U : Fin K → Ω → ℝ} {wbar : Fin K → Ω → RVec d}
    (h1 : (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, U k ω ∂P ≤ Δf / (δ_stat * K) + 7 * normL / Real.sqrt N)
    (h2 : (K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
      ∫⁻ ω, ENNReal.ofReal (goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) ∂P ≤
        ENNReal.ofReal (Δf / (δ_stat * K) + 7 * normL / Real.sqrt N))
    (h3 : ∃ (ω : Ω) (k : Fin K), IsGoldsteinStationaryPoint f 1 ⊤ δ_stat
      (Δf / (δ_stat * K) + 7 * normL / Real.sqrt N) (wbar k ω))
    (h4 : (∀ k : Fin K, Integrable (fun ω ↦ goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) P) →
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω) ∂P ≤
        Δf / (δ_stat * K) + 7 * normL / Real.sqrt N) :
    ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, U k ω ∂P ≤ B_out) ∧
    ((K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
      ∫⁻ ω, ENNReal.ofReal (goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) ∂P ≤ ENNReal.ofReal B_out) ∧
    (∃ (ω : Ω) (k : Fin K), IsGoldsteinStationaryPoint f 1 ⊤ δ_stat B_out (wbar k ω)) ∧
    ((∀ k : Fin K, Integrable (fun ω ↦ goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) P) →
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω) ∂P ≤ B_out) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hK)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  have hterm1 : Δf / (δ_stat * K) ≤ eps / 3 := by
    rw [div_le_iff₀ (mul_pos hδ_stat hKpos)]
    have h1' : 3 * Δf / eps ≤ δ_stat * K :=
      (div_le_iff₀ heps).2 (by linarith [(div_le_iff₀ (mul_pos heps hδ_stat)).1 hK_le])
    calc Δf = (eps / 3) * (3 * Δf / eps) := by field_simp [heps.ne']
      _ ≤ (eps / 3) * (δ_stat * K) := mul_le_mul_of_nonneg_left h1' (by positivity)
  have hterm2 : 7 * normL / Real.sqrt N ≤ (14 / rootC) * eps := by
    have hsqrt_le : rootC * normL / (2 * eps) ≤ Real.sqrt N := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ rootC * normL / (2 * eps))]
      exact Real.sqrt_le_sqrt (le_trans (by ring_nf; rfl) hN_le)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hNpos)]
    calc 7 * normL = ((14 / rootC) * eps) * (rootC * normL / (2 * eps)) := by
          field_simp [hroot.ne', heps.ne']; ring
      _ ≤ ((14 / rootC) * eps) * Real.sqrt N := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hB_le : Δf / (δ_stat * K) + 7 * normL / Real.sqrt N ≤ B_out := by linarith
  obtain ⟨ω, k, hk⟩ := h3
  exact ⟨h1.trans hB_le, h2.trans (ENNReal.ofReal_le_ofReal hB_le),
    ⟨ω, k, isGoldsteinStationaryPoint_iff.2 ((isGoldsteinStationaryPoint_iff.1 hk).trans hB_le)⟩,
    fun hI ↦ (h4 hI).trans hB_le⟩

/-- **Main non-convex uniform convergence theorem (`thm:nonconvex-bound-unif`, repaired `N`)**:
with `K = ⌈3 Δf / (ε δ_stat)⌉`, `N = ⌈441 ‖L‖₁² / (4 ε²)⌉` (from the proof at `arxiv.tex:1588`),
and `D_∞ = δ_stat / N`, Algorithm 3 achieves `(δ_stat, ε)`-Goldstein stationarity, with total
oracle complexity `K * N ≤ (3 Δf / (ε δ_stat) + 1) * (441 ‖L‖₁² / (4 ε²) + 1)` and
`K * N ≤ 1323 Δf ‖L‖₁² δ_stat⁻¹ ε⁻³` whenever both ceiling arguments are at least `1`. -/
theorem thm_nonconvex_bound_unif {d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_wb : IsWellBehaved f)
    (hf_bdd : BddBelow (Set.range f))
    {x₀ Δ₀ : EuclideanSpace ℝ (Fin d)} {δ_stat Δf eps : ℝ}
    (hδ_stat : 0 < δ_stat) (hΔf_pos : 0 < Δf) (heps : 0 < eps)
    (hΔf : f x₀ - sInf (Set.range f) ≤ Δf)
    {L : Fin d → ℝ} (hL_pos : 0 < ∑ i : Fin d, L i)
    (K : ℕ := Nat.ceil (3 * Δf / (eps * δ_stat)))
    (N : ℕ := Nat.ceil (441 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2)))
    (hK_eq : K = Nat.ceil (3 * Δf / (eps * δ_stat)) := by rfl)
    (hN_eq : N = Nat.ceil (441 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2)) := by rfl)
    (hΔ₀ : Δ₀ ∈ boxBall (δ_stat / N))
    {g n : Fin (K * N) → Ω → EuclideanSpace ℝ (Fin d)} {s : Fin (K * N) → Ω → ℝ}
    (hL : HasCoordGradHistBound P g L)
    (𝒢 : Fin (K * N) → MeasurableSpace Ω) (h𝒢_le : ∀ t, 𝒢 t ≤ mΩ) (h𝒢_mono : Monotone 𝒢)
    (hg_adapt : ∀ u t : Fin (K * N), u < t → AEStronglyMeasurable[𝒢 t] (g u) P)
    (hn_adapt : ∀ u t : Fin (K * N), u < t → AEStronglyMeasurable[𝒢 t] (n u) P)
    (hs_adapt : ∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (s t) P)
    (hn_law : ∀ t : Fin (K * N), HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin (K * N),
      IndepFun (fun ω ↦ (g t ω, fun u : Fin t ↦
        (g ⟨u.1, lt_trans u.2 t.2⟩ ω, n ⟨u.1, lt_trans u.2 t.2⟩ ω))) (n t) P)
    (hs_law : ∀ t : Fin (K * N), HasLaw (s t) (uniformMeasure 0 1) P)
    (hs_indep : ∀ t : Fin (K * N),
      IndepFun (fun ω ↦
        (nonconvexUnifIterTraj x₀ (fun m ↦
          (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) m).1) t.1,
         (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) t.1).1)) (s t) P)
    (hg_cond : ∀ (t : Fin (K * N)) (i : Fin d),
      P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦
        gradient f (nonconvexUnifEvalPoint
          (nonconvexUnifIterTraj x₀ (fun m ↦
            (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
              (padSeq fun r ↦ n r ω) m).1))
          (fun m ↦ (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) m.1).1)
          (fun m ↦ s m ω) t) i) :
    let DInf := δ_stat / N
    let δ := fun m ω ↦ (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
      (padSeq fun r ↦ n r ω) m).1
    let x := fun m ω ↦ nonconvexUnifIterTraj x₀ (fun r ↦ δ r ω) m
    let w := fun t ω ↦ nonconvexUnifEvalPoint (fun m ↦ x m ω) (fun m ↦ δ m.1 ω) (fun m ↦ s m ω) t
    let wbar := fun k ω ↦ nonconvexUnifBlockAvg K N (fun t ↦ w t ω) k
    ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N,
      gradient f (w ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω)) ∂P ≤ eps) ∧
    ((K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
      ∫⁻ ω, ENNReal.ofReal (goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) ∂P ≤ ENNReal.ofReal eps) ∧
    (∃ (ω : Ω) (k : Fin K), IsGoldsteinStationaryPoint f 1 ⊤ δ_stat eps (wbar k ω)) ∧
    ((∀ k : Fin K, Integrable (fun ω ↦ goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) P) →
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω) ∂P ≤ eps) ∧
    ((K * N : ℝ) ≤ (3 * Δf / (eps * δ_stat) + 1) *
      (441 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2) + 1)) ∧
    (1 ≤ 3 * Δf / (eps * δ_stat) → 1 ≤ 441 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2) →
      (K * N : ℝ) ≤ 1323 * Δf * (∑ i : Fin d, L i) ^ 2 * δ_stat⁻¹ * eps ^ (-3 : ℝ)) := by
  intro DInf δ x w wbar
  have hA_pos : 0 < 3 * Δf / (eps * δ_stat) := by positivity
  have hB_pos : 0 < 441 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2) := by positivity
  have hK : 1 ≤ K := hK_eq ▸ Nat.ceil_pos.mpr hA_pos
  have hN : 1 ≤ N := hN_eq ▸ Nat.ceil_pos.mpr hB_pos
  have hgen := nonconvex_bound_unif_general hK hN hf_wb hf_bdd hδ_stat hΔ₀ hΔf hL 𝒢 h𝒢_le
    h𝒢_mono hg_adapt hn_adapt hs_adapt hn_law hn_indep hs_law hs_indep hg_cond
  have hstat := nonconvex_bound_unif_ceil_step (B_out := eps) hK hN hδ_stat heps hL_pos
    (by norm_num : (0 : ℝ) < 21) (hK_eq ▸ Nat.le_ceil _)
    (by norm_num; exact hN_eq ▸ Nat.le_ceil _) (by linarith)
    hgen.2.1 hgen.2.2.1 hgen.2.2.2.1 hgen.2.2.2.2
  have hK_ub : (K : ℝ) ≤ 3 * Δf / (eps * δ_stat) + 1 := hK_eq ▸ (Nat.ceil_lt_add_one hA_pos.le).le
  have hN_ub : (N : ℝ) ≤ 441 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2) + 1 :=
    hN_eq ▸ (Nat.ceil_lt_add_one hB_pos.le).le
  refine ⟨hstat.1, hstat.2.1, hstat.2.2.1, hstat.2.2.2,
    mul_le_mul hK_ub hN_ub (Nat.cast_nonneg N) (by positivity), fun hA1 hB1 ↦ ?_⟩
  have hK2 : (K : ℝ) ≤ 2 * (3 * Δf / (eps * δ_stat)) := hK_ub.trans (by linarith)
  have hN2 : (N : ℝ) ≤ 2 * (441 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2)) :=
    hN_ub.trans (by linarith)
  calc (K * N : ℝ)
      ≤ (2 * (3 * Δf / (eps * δ_stat))) *
          (2 * (441 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2))) :=
          mul_le_mul hK2 hN2 (Nat.cast_nonneg N) (by positivity)
    _ = 1323 * Δf * (∑ i : Fin d, L i) ^ 2 * δ_stat⁻¹ * (eps ^ (3 : ℕ))⁻¹ := by
          field_simp [hδ_stat.ne', heps.ne']; ring
    _ = 1323 * Δf * (∑ i : Fin d, L i) ^ 2 * δ_stat⁻¹ * eps ^ (-3 : ℝ) := by
          rw [← Real.rpow_natCast eps 3, ← Real.rpow_neg heps.le]; norm_num

/-- **Literal-statement bound (`thm:nonconvex-bound-unif`, `arxiv.tex:1510`)**:
under `N = ⌈81 ‖L‖₁² / (4 ε²)⌉` and `K = ⌈3 Δf / (ε δ_stat)⌉`, Algorithm 3 achieves
`(δ_stat, (17 / 9) ε)`-Goldstein stationarity. -/
theorem thm_nonconvex_bound_unif_literal_N {d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_wb : IsWellBehaved f)
    (hf_bdd : BddBelow (Set.range f))
    {x₀ Δ₀ : EuclideanSpace ℝ (Fin d)} {δ_stat Δf eps : ℝ}
    (hδ_stat : 0 < δ_stat) (hΔf_pos : 0 < Δf) (heps : 0 < eps)
    (hΔf : f x₀ - sInf (Set.range f) ≤ Δf)
    {L : Fin d → ℝ} (hL_pos : 0 < ∑ i : Fin d, L i)
    (K : ℕ := Nat.ceil (3 * Δf / (eps * δ_stat)))
    (N : ℕ := Nat.ceil (81 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2)))
    (hK_eq : K = Nat.ceil (3 * Δf / (eps * δ_stat)) := by rfl)
    (hN_eq : N = Nat.ceil (81 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2)) := by rfl)
    (hΔ₀ : Δ₀ ∈ boxBall (δ_stat / N))
    {g n : Fin (K * N) → Ω → EuclideanSpace ℝ (Fin d)} {s : Fin (K * N) → Ω → ℝ}
    (hL : HasCoordGradHistBound P g L)
    (𝒢 : Fin (K * N) → MeasurableSpace Ω) (h𝒢_le : ∀ t, 𝒢 t ≤ mΩ) (h𝒢_mono : Monotone 𝒢)
    (hg_adapt : ∀ u t : Fin (K * N), u < t → AEStronglyMeasurable[𝒢 t] (g u) P)
    (hn_adapt : ∀ u t : Fin (K * N), u < t → AEStronglyMeasurable[𝒢 t] (n u) P)
    (hs_adapt : ∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (s t) P)
    (hn_law : ∀ t : Fin (K * N), HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin (K * N),
      IndepFun (fun ω ↦ (g t ω, fun u : Fin t ↦
        (g ⟨u.1, lt_trans u.2 t.2⟩ ω, n ⟨u.1, lt_trans u.2 t.2⟩ ω))) (n t) P)
    (hs_law : ∀ t : Fin (K * N), HasLaw (s t) (uniformMeasure 0 1) P)
    (hs_indep : ∀ t : Fin (K * N),
      IndepFun (fun ω ↦
        (nonconvexUnifIterTraj x₀ (fun m ↦
          (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) m).1) t.1,
         (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) t.1).1)) (s t) P)
    (hg_cond : ∀ (t : Fin (K * N)) (i : Fin d),
      P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦
        gradient f (nonconvexUnifEvalPoint
          (nonconvexUnifIterTraj x₀ (fun m ↦
            (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
              (padSeq fun r ↦ n r ω) m).1))
          (fun m ↦ (nonconvexUnifDeltaTraj (δ_stat / N) N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) m.1).1)
          (fun m ↦ s m ω) t) i) :
    let DInf := δ_stat / N
    let δ := fun m ω ↦ (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
      (padSeq fun r ↦ n r ω) m).1
    let x := fun m ω ↦ nonconvexUnifIterTraj x₀ (fun r ↦ δ r ω) m
    let w := fun t ω ↦ nonconvexUnifEvalPoint (fun m ↦ x m ω) (fun m ↦ δ m.1 ω) (fun m ↦ s m ω) t
    let wbar := fun k ω ↦ nonconvexUnifBlockAvg K N (fun t ↦ w t ω) k
    ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, Convex.lpNorm 1 ((N : ℝ)⁻¹ • ∑ j : Fin N,
      gradient f (w ⟨k.1 * N + j.1, nonconvexUnif_block_idx_lt k j⟩ ω)) ∂P ≤
        (17 / 9 : ℝ) * eps) ∧
    ((K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
      ∫⁻ ω, ENNReal.ofReal (goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) ∂P ≤
        ENNReal.ofReal ((17 / 9 : ℝ) * eps)) ∧
    (∃ (ω : Ω) (k : Fin K),
      IsGoldsteinStationaryPoint f 1 ⊤ δ_stat ((17 / 9 : ℝ) * eps) (wbar k ω)) ∧
    ((∀ k : Fin K, Integrable (fun ω ↦ goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) P) →
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω) ∂P ≤
        (17 / 9 : ℝ) * eps) := by
  intro DInf δ x w wbar
  have hK : 1 ≤ K := hK_eq ▸ Nat.ceil_pos.mpr (by positivity)
  have hN : 1 ≤ N := hN_eq ▸ Nat.ceil_pos.mpr (by positivity)
  have hgen := nonconvex_bound_unif_general hK hN hf_wb hf_bdd hδ_stat hΔ₀ hΔf hL 𝒢 h𝒢_le
    h𝒢_mono hg_adapt hn_adapt hs_adapt hn_law hn_indep hs_law hs_indep hg_cond
  exact nonconvex_bound_unif_ceil_step (B_out := (17 / 9 : ℝ) * eps) hK hN hδ_stat heps hL_pos
    (by norm_num : (0 : ℝ) < 9) (hK_eq ▸ Nat.le_ceil _) (by norm_num; exact hN_eq ▸ Nat.le_ceil _)
    (by linarith) hgen.2.1 hgen.2.2.1 hgen.2.2.2.1 hgen.2.2.2.2

end ConvergenceBounds

end Papers.arxiv_2604_15416

end
