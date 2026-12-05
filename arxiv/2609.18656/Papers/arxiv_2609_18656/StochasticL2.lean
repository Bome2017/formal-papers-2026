module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Zechao Li, Lijun Zhang,
"Revisiting Distributed Sign-Based Variance Reduction", arXiv:2609.18656 (v1),
https://arxiv.org/abs/2609.18656v1. Original paper copyright (c) 2026 Wei Jiang, Zechao Li, Lijun
Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2609_18656/README.md.
-/

public import Papers.arxiv_2609_18656.ProductMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stochastic $\ell_2$ Guarantees for Distributed Variance Reduction (DVR-Q)

Formalization of Algorithm 1 (DVR-Q), Section 3.3 ($\ell_2$ downlink),
Section 4.2, and Appendix B.3 of *Revisiting Distributed Sign-Based Variance Reduction* (Wei Jiang,
Zechao Li, Lijun Zhang, `arXiv:2609.18656v1`), using only standard Lean axioms.

DVR-Q is built recursively on the two-stage product probability space
`(DvrQHist n B₀ Ξ Ψ t, dvrQMeasure P ν B₀ t)` directly from `StochasticOracleProblem` and
`Optimization.IsUnbiasedCompressor Q ν ω`: stage one draws fresh downlink seed $\psi_t \sim \nu$
for $x_{t+1} = x_t - \eta Q(\psi_t, z_t)$, and stage two draws worker samples/uplink seeds
$(\xi_{t+1}^j, \psi_{t+1}^j) \sim \mu_j \otimes \nu$ for
$z_{t+1} = (1 - \beta) z_t + n^{-1} \sum_{j=1}^n Q(\psi_{t+1}^j, h_{t+1}^j)$.

## Main declarations

* `DvrQHist`, `DvrQPreHist`, `dvrQMeasure`, `dvrQProj`, `measurePreserving_dvrQProj`:
  two-stage product history spaces, measures, and measure-preserving projections.
* `dvrQState`, `dvrQX`, `dvrQZ`, `dvrQErr`, `dvrQXAt`, `dvrQE`, `dvrQZSq`, `dvrQAvgE`,
  `memLp_dvrQX`, `memLp_dvrQZ`, `memLp_dvrQXAt`: recursive DVR-Q trajectory and $L^2$ bounds.
* `dvrQE_zero_le`, `dvrQE_succ_le`, `dvrQAvgE_le`, `dvrQ_descent_step_le`.
* `thm_master_l2`, `thm_master_l2_drop_tracker`: **Theorem 4 (`\label{thm:master-l2}`,
  Eq. (28))**.
* `dvrQR`, `dvrQEta`, `dvrQBeta`, `dvrQB0`, `cor_rate_l2_sq`, `cor_rate_l2`,
  `cor_rate_l2_bigO_bound`: **Corollary 5 (`\label{cor:rate-l2}`, Eqs. (29)–(30))**.
* `dvrQAccuracyHorizon`, `cor_rate_l2_sq_le_sq`, `cor_rate_l2_le_eps`, `dvrQAccuracyHorizon_le`,
  `dvrQAccuracyHorizon_bigO_bound`: target-accuracy horizon (Remark Eq. (31)).
* `dvrQ_noisy_nonvacuity`: genuine noisy, randomized non-vacuity witness on
  `noisyStochasticOracleProblem`.

## Source correspondence

* `main_algorithm.tex`: `DvrQHist`, `dvrQState`.
* `main_stochastic.tex`, Section 4.2 (Theorem 4 `\label{thm:master-l2}` Eq. (28), Corollary 5
  `\label{cor:rate-l2}` Eqs. (29)–(30), Remark Eq. (31)): `thm_master_l2`, `cor_rate_l2`,
  `cor_rate_l2_bigO_bound`, `dvrQAccuracyHorizon_bigO_bound`.
* `appendix_general.tex`, Appendix B.3 (Eqs. (B.17)–(B.29)): `dvrQE_succ_le`, `dvrQAvgE_le`,
  `dvrQ_descent_step_le`, `cor_rate_l2_sq`, `cor_rate_l2_le_eps`, `dvrQAccuracyHorizon_le`,
  `dvrQAccuracyHorizon_bigO_bound`.

## Formalization notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_18656

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal ProbabilityTheory RealInnerProductSpace

universe u v

/-! ### Private Auxiliary Lemmas -/
private lemma compressor_omega_nonneg {d : ℕ} [NeZero d] {Ψ : Type*} [MeasurableSpace Ψ]
    {ν : Measure Ψ} {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω) : 0 ≤ ω :=
  let _ := nontrivial_euclideanSpace_fin (d := d); hQ.nonneg
private lemma le_of_pow_three_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 3 ≤ v ^ 3) :
    u ≤ v := by
  by_contra! hlt
  linarith [mul_pos (sub_pos.2 hlt) (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.2 hlt))
    (by positivity : 0 ≤ 3 * u * v))]
private lemma eq_of_pow_three_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 3 = v ^ 3) :
    u = v :=
  le_antisymm (le_of_pow_three_le hu hv h.le) (le_of_pow_three_le hv hu h.ge)
private lemma sqrt_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  have hsq : Real.sqrt (u + v) ^ 2 ≤ (Real.sqrt u + Real.sqrt v) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg hu hv), add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith [show 0 ≤ 2 * Real.sqrt u * Real.sqrt v by positivity]
  nlinarith [Real.sqrt_nonneg (u + v), add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]

/-! ### Two-Stage Product History Space and Measure for DVR-Q -/
/-- Two-stage product sample space for DVR-Q up to step `t` (`0` holds initialization history
$\mathcal{G}_1$; step `t + 1` appends fresh downlink seed and worker uplink samples/seeds). -/
def DvrQHist (n B₀ : ℕ) (Ξ : Type u) (Ψ : Type v) : ℕ → Type (max u v)
  | 0 => InitSample n B₀ Ξ Ψ
  | t + 1 => (DvrQHist n B₀ Ξ Ψ t × Ψ) × StepSample n Ξ Ψ
/-- Intermediate pre-uplink history space $\mathcal{F}_t = \mathcal{G}_t \times \Psi$. -/
abbrev DvrQPreHist (n B₀ : ℕ) (Ξ : Type u) (Ψ : Type v) (t : ℕ) := DvrQHist n B₀ Ξ Ψ t × Ψ
/-- Product measurable space structure on `DvrQHist n B₀ Ξ Ψ t`. -/
instance instMeasurableSpaceDvrQHist (n B₀ : ℕ) (Ξ : Type u) (Ψ : Type v)
    [MeasurableSpace Ξ] [MeasurableSpace Ψ] :
    (t : ℕ) → MeasurableSpace (DvrQHist n B₀ Ξ Ψ t)
  | 0 => inferInstanceAs (MeasurableSpace (InitSample n B₀ Ξ Ψ))
  | t + 1 =>
    let _ := instMeasurableSpaceDvrQHist n B₀ Ξ Ψ t
    inferInstanceAs (MeasurableSpace ((DvrQHist n B₀ Ξ Ψ t × Ψ) × StepSample n Ξ Ψ))
/-- Two-stage product probability measure on `DvrQHist n B₀ Ξ Ψ t` for DVR-Q. -/
def dvrQMeasure {n d : ℕ} {Ξ : Type u} {Ψ : Type v} [MeasurableSpace Ξ] [MeasurableSpace Ψ]
    (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ) (B₀ : ℕ) :
    (t : ℕ) → Measure (DvrQHist n B₀ Ξ Ψ t)
  | 0 => initMeasure P ν B₀
  | t + 1 => ((dvrQMeasure P ν B₀ t).prod ν).prod (stepMeasure P ν)
/-- `dvrQMeasure P ν B₀ t` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureDvrQMeasure {n d : ℕ} {Ξ : Type u} {Ψ : Type v}
    [MeasurableSpace Ξ] [MeasurableSpace Ψ]
    (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ) [IsProbabilityMeasure ν] (B₀ : ℕ) :
    (t : ℕ) → IsProbabilityMeasure (dvrQMeasure P ν B₀ t)
  | 0 => instIsProbabilityMeasureInitMeasure P ν B₀
  | t + 1 =>
    let _ := instIsProbabilityMeasureDvrQMeasure P ν B₀ t
    Measure.prod.instIsProbabilityMeasure _ _
/-- Canonical projection from horizon-`K` history to step-`t` history for `t ≤ K`. -/
def dvrQProj {n B₀ : ℕ} {Ξ : Type u} {Ψ : Type v} :
    {t K : ℕ} → t ≤ K → DvrQHist n B₀ Ξ Ψ K → DvrQHist n B₀ Ξ Ψ t
  | 0, 0, _ => id
  | t + 1, 0, h => absurd h (Nat.not_succ_le_zero t)
  | t, K + 1, h => if hlt : t ≤ K then fun p ↦ dvrQProj hlt p.1.1
    else (show K + 1 = t by omega) ▸ id
/-- Every history projection `dvrQProj h` is measure-preserving. -/
theorem measurePreserving_dvrQProj {n d B₀ : ℕ} {Ξ : Type u} {Ψ : Type v}
    [MeasurableSpace Ξ] [MeasurableSpace Ψ]
    (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ) [IsProbabilityMeasure ν]
    {t K : ℕ} (h : t ≤ K) :
    MeasurePreserving (dvrQProj (n := n) (B₀ := B₀) (Ξ := Ξ) (Ψ := Ψ) h)
      (dvrQMeasure P ν B₀ K) (dvrQMeasure P ν B₀ t) := by
  induction K with
  | zero =>
    cases t with
    | zero => exact MeasurePreserving.id _
    | succ t => exact absurd h (Nat.not_succ_le_zero t)
  | succ K ih =>
    by_cases hlt : t ≤ K
    · rw [show dvrQProj (n := n) (B₀ := B₀) (Ξ := Ξ) (Ψ := Ψ) h =
        (dvrQProj (n := n) (B₀ := B₀) (Ξ := Ξ) (Ψ := Ψ) hlt) ∘ Prod.fst ∘ Prod.fst by
        ext p; simp only [dvrQProj, hlt, ↓reduceDIte]; rfl]
      exact (ih hlt).comp (MeasureTheory.measurePreserving_fst.comp
        MeasureTheory.measurePreserving_fst)
    · have heq : t = K + 1 := by omega
      subst heq
      rw [show dvrQProj (n := n) (B₀ := B₀) (Ξ := Ξ) (Ψ := Ψ) h = id by ext p; simp [dvrQProj]]
      exact MeasurePreserving.id _

/-! ### Recursive Algorithm 1 (DVR-Q) State Trajectory and Moments -/
section StateDefs
variable {n d B₀ : ℕ} {Ξ : Type u} {Ψ : Type v} [MeasurableSpace Ξ]
  (P : StochasticOracleProblem n d Ξ)
  (Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x₁ : EuclideanSpace ℝ (Fin d)) (η β : ℝ)

/-- Recursive DVR-Q joint state $(x_t, z_t)$ on `DvrQHist n B₀ Ξ Ψ t`. -/
def dvrQState :
    (t : ℕ) → DvrQHist n B₀ Ξ Ψ t → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0, ω₀ => (x₁, initTracker P Q x₁ ω₀)
  | t + 1, p =>
    let st := dvrQState t p.1.1
    let xCurr := st.1 - η • Q p.1.2 st.2
    let zCurr := (1 - β) • st.2 +
      (n : ℝ)⁻¹ • ∑ j : Fin n, Q (p.2 j).2 (workerIncrement P β j xCurr st.1 (p.2 j).1)
    (xCurr, zCurr)
/-- Iterate $x_t$ generated by DVR-Q at step `t`. -/
def dvrQX (t : ℕ) (ω : DvrQHist n B₀ Ξ Ψ t) : EuclideanSpace ℝ (Fin d) :=
  (dvrQState P Q x₁ η β t ω).1
/-- Defining formula for `dvrQX`. -/
theorem dvrQX_def (t : ℕ) :
    dvrQX (B₀ := B₀) P Q x₁ η β t = fun ω ↦ (dvrQState P Q x₁ η β t ω).1 := by rfl
/-- Pointwise evaluation of `dvrQX`. -/
@[simp, grind =] theorem dvrQX_apply (t : ℕ) (ω : DvrQHist n B₀ Ξ Ψ t) :
    dvrQX P Q x₁ η β t ω = (dvrQState P Q x₁ η β t ω).1 := by rfl
/-- Initial iterate of DVR-Q is deterministic: `dvrQX P Q x₁ η β 0 ω₀ = x₁`. -/
theorem dvrQX_zero (ω₀ : DvrQHist n B₀ Ξ Ψ 0) :
    dvrQX P Q x₁ η β 0 ω₀ = x₁ := by rfl
/-- Server gradient tracker $z_t$ generated by DVR-Q at step `t`. -/
def dvrQZ (t : ℕ) (ω : DvrQHist n B₀ Ξ Ψ t) : EuclideanSpace ℝ (Fin d) :=
  (dvrQState P Q x₁ η β t ω).2
/-- Defining formula for `dvrQZ`. -/
theorem dvrQZ_def (t : ℕ) :
    dvrQZ (B₀ := B₀) P Q x₁ η β t = fun ω ↦ (dvrQState P Q x₁ η β t ω).2 := by rfl
/-- Pointwise evaluation of `dvrQZ`. -/
@[simp, grind =] theorem dvrQZ_apply (t : ℕ) (ω : DvrQHist n B₀ Ξ Ψ t) :
    dvrQZ P Q x₁ η β t ω = (dvrQState P Q x₁ η β t ω).2 := by rfl
/-- Tracking error vector $e_t = z_t - \nabla f(x_t)$ along the DVR-Q trajectory. -/
def dvrQErr (t : ℕ) (ω : DvrQHist n B₀ Ξ Ψ t) : EuclideanSpace ℝ (Fin d) :=
  dvrQZ P Q x₁ η β t ω - distGrad P.gradF (dvrQX P Q x₁ η β t ω)
/-- Defining formula for `dvrQErr`. -/
theorem dvrQErr_def (t : ℕ) :
    dvrQErr (B₀ := B₀) P Q x₁ η β t =
      fun ω ↦ dvrQZ P Q x₁ η β t ω - distGrad P.gradF (dvrQX P Q x₁ η β t ω) := by rfl
/-- Pointwise evaluation of `dvrQErr`. -/
@[simp, grind =] theorem dvrQErr_apply (t : ℕ) (ω : DvrQHist n B₀ Ξ Ψ t) :
    dvrQErr P Q x₁ η β t ω =
      dvrQZ P Q x₁ η β t ω - distGrad P.gradF (dvrQX P Q x₁ η β t ω) := by rfl
/-- Horizon-`K` lifted iterate $x_t$ on `DvrQHist n B₀ Ξ Ψ K` for `t : Fin K`. -/
def dvrQXAt (K : ℕ) (t : Fin K) (ω : DvrQHist n B₀ Ξ Ψ K) : EuclideanSpace ℝ (Fin d) :=
  dvrQX P Q x₁ η β t.1 (dvrQProj t.2.le ω)
/-- Defining formula for `dvrQXAt`. -/
theorem dvrQXAt_def (K : ℕ) (t : Fin K) :
    dvrQXAt (B₀ := B₀) P Q x₁ η β K t = fun ω ↦ dvrQX P Q x₁ η β t.1 (dvrQProj t.2.le ω) := by rfl
/-- Pointwise evaluation of `dvrQXAt`. -/
@[simp, grind =] theorem dvrQXAt_apply (K : ℕ) (t : Fin K) (ω : DvrQHist n B₀ Ξ Ψ K) :
    dvrQXAt P Q x₁ η β K t ω = dvrQX P Q x₁ η β t.1 (dvrQProj t.2.le ω) := by rfl
end StateDefs

section MomentDefs
variable {n d : ℕ} {Ξ : Type u} {Ψ : Type v} [MeasurableSpace Ξ] [MeasurableSpace Ψ]
  (P : StochasticOracleProblem n d Ξ)
  (Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x₁ : EuclideanSpace ℝ (Fin d)) (η β : ℝ) (ν : Measure Ψ)

/-- Mean-squared tracking error $E_t = \mathbb{E}\|z_t - \nabla f(x_t)\|_2^2$ at step `t`. -/
def dvrQE (B₀ t : ℕ) : ℝ := ∫ ω, ‖dvrQErr P Q x₁ η β t ω‖ ^ 2 ∂(dvrQMeasure P ν B₀ t)
/-- Defining formula for `dvrQE`. -/
theorem dvrQE_def (B₀ t : ℕ) :
    dvrQE P Q x₁ η β ν B₀ t = ∫ ω, ‖dvrQErr P Q x₁ η β t ω‖ ^ 2 ∂(dvrQMeasure P ν B₀ t) := by rfl
/-- `dvrQE` is nonnegative. -/
theorem dvrQE_nonneg (B₀ t : ℕ) : 0 ≤ dvrQE P Q x₁ η β ν B₀ t :=
  integral_nonneg fun _ ↦ sq_nonneg _
/-- Expected squared tracker norm $Z_t = \mathbb{E}\|z_t\|_2^2$ at step `t`. -/
def dvrQZSq (B₀ t : ℕ) : ℝ := ∫ ω, ‖dvrQZ P Q x₁ η β t ω‖ ^ 2 ∂(dvrQMeasure P ν B₀ t)
/-- Defining formula for `dvrQZSq`. -/
theorem dvrQZSq_def (B₀ t : ℕ) :
    dvrQZSq P Q x₁ η β ν B₀ t = ∫ ω, ‖dvrQZ P Q x₁ η β t ω‖ ^ 2 ∂(dvrQMeasure P ν B₀ t) := by rfl
/-- `dvrQZSq` is nonnegative. -/
theorem dvrQZSq_nonneg (B₀ t : ℕ) : 0 ≤ dvrQZSq P Q x₁ η β ν B₀ t :=
  integral_nonneg fun _ ↦ sq_nonneg _
/-- Time-averaged mean-squared tracking error $\overline{E}_K = \frac{1}{K}\sum_{t=0}^{K-1} E_t$. -/
def dvrQAvgE (B₀ K : ℕ) : ℝ := (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, dvrQE P Q x₁ η β ν B₀ t
/-- Defining formula for `dvrQAvgE`. -/
theorem dvrQAvgE_def (B₀ K : ℕ) :
    dvrQAvgE P Q x₁ η β ν B₀ K = (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, dvrQE P Q x₁ η β ν B₀ t := by
  rfl
/-- `dvrQAvgE` is nonnegative. -/
theorem dvrQAvgE_nonneg (B₀ K : ℕ) : 0 ≤ dvrQAvgE P Q x₁ η β ν B₀ K :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun t _ ↦ dvrQE_nonneg P Q x₁ η β ν B₀ t)
end MomentDefs

/-! ### $L^2$-Membership, Tracking Recursion, and Smooth Descent for DVR-Q -/
section TrackingAndDescent
variable {n d B₀ K : ℕ} {Ξ : Type u} {Ψ : Type v} [MeasurableSpace Ξ] [MeasurableSpace Ψ]
  {ν : Measure Ψ} [IsProbabilityMeasure ν]
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}

private lemma memLp_dvrQX_and_dvrQZ (P : StochasticOracleProblem n d Ξ)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η β : ℝ) (t : ℕ) :
    MemLp (dvrQX (B₀ := B₀) P Q x₁ η β t) 2 (dvrQMeasure P ν B₀ t) ∧
      MemLp (dvrQZ (B₀ := B₀) P Q x₁ η β t) 2 (dvrQMeasure P ν B₀ t) := by
  induction t with
  | zero => exact ⟨memLp_const x₁, memLp_initTracker P hQ hQ_meas x₁⟩
  | succ t ih =>
    have hxNextPre :
        MemLp (fun q : DvrQPreHist n B₀ Ξ Ψ t ↦
            dvrQX P Q x₁ η β t q.1 - η • Q q.2 (dvrQZ P Q x₁ η β t q.1))
          2 ((dvrQMeasure P ν B₀ t).prod ν) :=
      memLp_prod_downlink_step hQ hQ_meas ih.1 ih.2 η
    refine ⟨hxNextPre.comp_fst (stepMeasure P ν), ?_⟩
    change MemLp (fun p : DvrQPreHist n B₀ Ξ Ψ t × StepSample n Ξ Ψ ↦
        (1 - β) • dvrQZ P Q x₁ η β t p.1.1 + (n : ℝ)⁻¹ • ∑ j : Fin n,
          Q (p.2 j).2 (workerIncrement P β j
            (dvrQX P Q x₁ η β t p.1.1 - η • Q p.1.2 (dvrQZ P Q x₁ η β t p.1.1))
            (dvrQX P Q x₁ η β t p.1.1) (p.2 j).1))
      2 (((dvrQMeasure P ν B₀ t).prod ν).prod (stepMeasure P ν))
    have hstep := memLp_prod_stochastic_tracker_step (β := β) P hQ hQ_meas
      (ih.1.comp_fst ν) hxNextPre (ih.2.comp_fst ν)
    exact hstep

/-- Every DVR-Q iterate $x_t$ lies in $L^2(\mathrm{dvrQMeasure})$. -/
theorem memLp_dvrQX (P : StochasticOracleProblem n d Ξ)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η β : ℝ) (t : ℕ) :
    MemLp (dvrQX (B₀ := B₀) P Q x₁ η β t) 2 (dvrQMeasure P ν B₀ t) :=
  (memLp_dvrQX_and_dvrQZ P hQ hQ_meas x₁ η β t).1
/-- Every DVR-Q server tracker $z_t$ lies in $L^2(\mathrm{dvrQMeasure})$. -/
theorem memLp_dvrQZ (P : StochasticOracleProblem n d Ξ)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η β : ℝ) (t : ℕ) :
    MemLp (dvrQZ (B₀ := B₀) P Q x₁ η β t) 2 (dvrQMeasure P ν B₀ t) :=
  (memLp_dvrQX_and_dvrQZ P hQ hQ_meas x₁ η β t).2
/-- Every horizon-`K` lifted iterate `dvrQXAt` lies in $L^2(\mathrm{dvrQMeasure})$. -/
theorem memLp_dvrQXAt (P : StochasticOracleProblem n d Ξ)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η β : ℝ) (t : Fin K) :
    MemLp (dvrQXAt (B₀ := B₀) P Q x₁ η β K t) 2 (dvrQMeasure P ν B₀ K) :=
  (memLp_dvrQX P hQ hQ_meas x₁ η β t.1).comp_measurePreserving
    (measurePreserving_dvrQProj P ν t.2.le)

/-- Initial tracking-error variance bound $E_1 \le c H^2 / B_0$ for DVR-Q. -/
theorem dvrQE_zero_le [NeZero n] [NeZero B₀] [NeZero d]
    (P : StochasticOracleProblem n d Ξ) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η β : ℝ) :
    dvrQE P Q x₁ η β ν B₀ 0 ≤ ((1 + ω) / (n : ℝ)) * P.H ^ 2 / (B₀ : ℝ) :=
  integral_initError_norm_sq_le P hQ hQ_meas x₁

/-- One-step tracking-error recursion for DVR-Q:
$E_{t+1} \le (1 - \beta) E_t + 2 c \beta^2 H^2 + 2 c a L^2 \eta^2 Z_t$. -/
theorem dvrQE_succ_le [NeZero n] [NeZero d]
    (P : StochasticOracleProblem n d Ξ) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (t : ℕ) :
    dvrQE P Q x₁ η β ν B₀ (t + 1) ≤
      (1 - β) * dvrQE P Q x₁ η β ν B₀ t + 2 * ((1 + ω) / (n : ℝ)) * β ^ 2 * P.H ^ 2 +
        2 * ((1 + ω) / (n : ℝ)) * (1 + ω) * P.L ^ 2 * η ^ 2 * dvrQZSq P Q x₁ η β ν B₀ t := by
  have hx := memLp_dvrQX (B₀ := B₀) P hQ hQ_meas x₁ η β t
  have hz := memLp_dvrQZ (B₀ := B₀) P hQ hQ_meas x₁ η β t
  have hxNextPre : MemLp (fun q : DvrQPreHist n B₀ Ξ Ψ t ↦
      dvrQX P Q x₁ η β t q.1 - η • Q q.2 (dvrQZ P Q x₁ η β t q.1))
      2 ((dvrQMeasure P ν B₀ t).prod ν) := memLp_prod_downlink_step hQ hQ_meas hx hz η
  have htrack := integral_prod_stochastic_tracking_step_le P hβ0 hβ1 hQ hQ_meas
    (hx.comp_fst ν) hxNextPre (hz.comp_fst ν)
  have hmove := integral_prod_downlink_movement_le hQ hQ_meas (xCurr := dvrQX P Q x₁ η β t) hz η
  have herr_lp := hz.sub (memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_distObj hx)
  have hprev : ∫ ω₀ : DvrQPreHist n B₀ Ξ Ψ t,
      ‖dvrQZ P Q x₁ η β t ω₀.1 - distGrad P.gradF (dvrQX P Q x₁ η β t ω₀.1)‖ ^ 2
        ∂((dvrQMeasure P ν B₀ t).prod ν) = dvrQE P Q x₁ η β ν B₀ t :=
    integral_comp_measurePreserving (μ₁ := (dvrQMeasure P ν B₀ t).prod ν)
      (f := fun ω₀ ↦ ‖dvrQZ P Q x₁ η β t ω₀ - distGrad P.gradF (dvrQX P Q x₁ η β t ω₀)‖ ^ 2)
      MeasureTheory.measurePreserving_fst (herr_lp.aestronglyMeasurable.norm.pow 2)
  rw [hprev] at htrack
  have hω : 0 ≤ ω := compressor_omega_nonneg hQ
  have hmul := mul_le_mul_of_nonneg_left hmove
    (show 0 ≤ 2 * ((1 + ω) / (n : ℝ)) * P.L ^ 2 by positivity)
  change dvrQE P Q x₁ η β ν B₀ (t + 1) ≤ _ at htrack
  rw [← dvrQZSq_def] at hmul; linarith

/-- Average tracking-error bound for DVR-Q:
$\overline{E}_K \le \frac{c H^2}{B_0 \beta K} + 2 c \beta H^2 +
\frac{2 c a L^2 \eta^2}{\beta K} \sum_{t=0}^{K-2} Z_t$. -/
theorem dvrQAvgE_le [NeZero n] [NeZero d] [NeZero B₀] [NeZero K]
    (P : StochasticOracleProblem n d Ξ) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    dvrQAvgE P Q x₁ η β ν B₀ K ≤
      ((1 + ω) / (n : ℝ)) * P.H ^ 2 / ((B₀ : ℝ) * β * (K : ℝ)) +
        2 * ((1 + ω) / (n : ℝ)) * β * P.H ^ 2 +
        (2 * ((1 + ω) / (n : ℝ)) * (1 + ω) * P.L ^ 2 * η ^ 2 / (β * (K : ℝ))) *
          ∑ t ∈ Finset.range (K - 1), dvrQZSq P Q x₁ η β ν B₀ t := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hBpos : (0 : ℝ) < (B₀ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne B₀))
  have hω : 0 ≤ ω := compressor_omega_nonneg hQ
  have hrec := avg_tracking_error_le_of_recursion (K := K)
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne K)) hβ0 hβ1
    (show 0 ≤ 2 * ((1 + ω) / (n : ℝ)) * β ^ 2 * P.H ^ 2 by positivity)
    (E := dvrQE P Q x₁ η β ν B₀) (M := dvrQZSq P Q x₁ η β ν B₀)
    (dvrQE_nonneg P Q x₁ η β ν B₀ (K - 1))
    (fun t _ ↦ dvrQE_succ_le P hQ hQ_meas x₁ η hβ0.le hβ1 t)
  have hinit := div_le_div_of_nonneg_right (dvrQE_zero_le (B₀ := B₀) P hQ hQ_meas x₁ η β)
    (mul_pos hβ0 hKpos).le
  rw [show (((1 + ω) / (n : ℝ)) * P.H ^ 2 / (B₀ : ℝ)) / (β * (K : ℝ)) =
      ((1 + ω) / (n : ℝ)) * P.H ^ 2 / ((B₀ : ℝ) * β * (K : ℝ)) by
    field_simp [hBpos.ne', hβ0.ne', hKpos.ne']] at hinit
  rw [← dvrQAvgE_def, show (2 * ((1 + ω) / (n : ℝ)) * β ^ 2 * P.H ^ 2) / β =
      2 * ((1 + ω) / (n : ℝ)) * β * P.H ^ 2 by field_simp [hβ0.ne']] at hrec
  linarith

/-- One-step expected smooth descent for DVR-Q:
$\mathbb{E} f(x_{t+1}) \le \mathbb{E} f(x_t) - \frac{\eta}{2}\mathbb{E}\|\nabla f(x_t)\|_2^2 -
\frac{\eta}{2}(1 - L a \eta) Z_t + \frac{\eta}{2} E_t$. -/
theorem dvrQ_descent_step_le [NeZero n]
    (P : StochasticOracleProblem n d Ξ) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η β : ℝ) (t : ℕ) :
    ∫ ωh, distObj P.f (dvrQX P Q x₁ η β (t + 1) ωh) ∂(dvrQMeasure P ν B₀ (t + 1)) ≤
      (∫ ωh, distObj P.f (dvrQX P Q x₁ η β t ωh) ∂(dvrQMeasure P ν B₀ t)) -
        (η / 2) * (∫ ωh, ‖distGrad P.gradF (dvrQX P Q x₁ η β t ωh)‖ ^ 2
          ∂(dvrQMeasure P ν B₀ t)) -
        (η / 2) * (1 - P.L * (1 + ω) * η) * dvrQZSq P Q x₁ η β ν B₀ t +
        (η / 2) * dvrQE P Q x₁ η β ν B₀ t := by
  have hx := memLp_dvrQX (B₀ := B₀) P hQ hQ_meas x₁ η β t
  have hz := memLp_dvrQZ (B₀ := B₀) P hQ hQ_meas x₁ η β t
  have hxNextPre : MemLp (fun q : DvrQPreHist n B₀ Ξ Ψ t ↦
      dvrQX P Q x₁ η β t q.1 - η • Q q.2 (dvrQZ P Q x₁ η β t q.1))
      2 ((dvrQMeasure P ν B₀ t).prod ν) := memLp_prod_downlink_step hQ hQ_meas hx hz η
  have hnext : ∫ ωh, distObj P.f (dvrQX P Q x₁ η β (t + 1) ωh) ∂(dvrQMeasure P ν B₀ (t + 1)) =
      ∫ q : DvrQPreHist n B₀ Ξ Ψ t,
        distObj P.f (dvrQX P Q x₁ η β t q.1 - η • Q q.2 (dvrQZ P Q x₁ η β t q.1))
          ∂((dvrQMeasure P ν B₀ t).prod ν) :=
    integral_comp_measurePreserving (μ₁ := dvrQMeasure P ν B₀ (t + 1))
      MeasureTheory.measurePreserving_fst
      (integrable_of_hasLipschitzGrad P.hasLipschitzGrad_distObj hxNextPre).aestronglyMeasurable
  rw [hnext, dvrQZSq_def, dvrQE_def]
  exact integral_prod_downlink_descent_le P.hasLipschitzGrad_distObj hQ hQ_meas hx hz

private lemma uniformOutput_gradSq_eq_avg [NeZero n] [NeZero K]
    (P : StochasticOracleProblem n d Ξ) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η β : ℝ) :
    uniformOutputExpectation K (dvrQMeasure P ν B₀ K)
        (fun t ωh ↦ ‖distGrad P.gradF (dvrQXAt P Q x₁ η β K t ωh)‖ ^ 2) =
      (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
        ∫ ωh, ‖distGrad P.gradF (dvrQX P Q x₁ η β t ωh)‖ ^ 2 ∂(dvrQMeasure P ν B₀ t) := by
  rw [uniformOutputExpectation_eq_avg fun t ↦
    (memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_distObj
      (memLp_dvrQXAt (K := K) P hQ hQ_meas x₁ η β t)).integrable_norm_pow' (p := 2)]
  congr 1; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦
    integral_comp_measurePreserving (measurePreserving_dvrQProj P ν t.2.le)
      ((memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_distObj
        (memLp_dvrQX (B₀ := B₀) P hQ hQ_meas x₁ η β t.1)).aestronglyMeasurable.norm.pow 2)

private lemma uniformOutput_gradNorm_le_sqrt_gradSq [NeZero n] [NeZero K]
    (P : StochasticOracleProblem n d Ξ) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η β : ℝ) :
    uniformOutputExpectation K (dvrQMeasure P ν B₀ K)
        (fun t ωh ↦ ‖distGrad P.gradF (dvrQXAt P Q x₁ η β K t ωh)‖) ≤
      Real.sqrt (uniformOutputExpectation K (dvrQMeasure P ν B₀ K)
        (fun t ωh ↦ ‖distGrad P.gradF (dvrQXAt P Q x₁ η β K t ωh)‖ ^ 2)) := by
  let F : Fin K × DvrQHist n B₀ Ξ Ψ K → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ distGrad P.gradF (dvrQXAt P Q x₁ η β K p.1 p.2)
  have hF : MemLp F 2 ((uniformFinMeasure K).prod (dvrQMeasure P ν B₀ K)) := by
    rw [show F = fun p ↦ ∑ t : Fin K,
        (({t} : Set (Fin K)) ×ˢ (Set.univ : Set (DvrQHist n B₀ Ξ Ψ K))).indicator
          (fun q : Fin K × DvrQHist n B₀ Ξ Ψ K ↦
            distGrad P.gradF (dvrQXAt P Q x₁ η β K t q.2)) p by
      ext ⟨k, ωh⟩
      rw [Finset.sum_eq_single k (fun t _ htk ↦ Set.indicator_of_notMem (by simp [htk.symm]) _)
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp [F]]
    exact memLp_finsetSum Finset.univ fun t _ ↦
      ((memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_distObj
        (memLp_dvrQXAt (B₀ := B₀) (K := K) P hQ hQ_meas x₁ η β t)).comp_measurePreserving
        MeasureTheory.measurePreserving_snd).indicator
        ((measurableSet_singleton t).prod MeasurableSet.univ).nullMeasurableSet
  rw [uniformOutputExpectation_def, uniformOutputExpectation_def]
  exact integral_norm_le_sqrt_integral_norm_sq hF

/-! ### Master $\ell_2$ Convergence Guarantee for DVR-Q -/
/-- Theorem 4 (`\label{thm:master-l2}`, Eq. (28)): master $\ell_2$ convergence bound for DVR-Q
with retained tracker-norm term:
$$\mathbb{E}\|\nabla f(x_\tau)\|_2^2 +
\left(1 - L a \eta - \frac{2 c a L^2 \eta^2}{\beta}\right)
\frac{1}{K}\sum_{t=0}^{K-1}\mathbb{E}\|z_t\|_2^2 \le
\frac{2 \Delta_f}{\eta K} + \frac{c H^2}{B_0 \beta K} + 2 c \beta H^2.$$ -/
theorem thm_master_l2 [NeZero n] [NeZero d] [NeZero B₀] [NeZero K]
    (P : StochasticOracleProblem n d Ξ) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) {η β : ℝ} (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    uniformOutputExpectation K (dvrQMeasure P ν B₀ K)
        (fun t ωh ↦ ‖distGrad P.gradF (dvrQXAt P Q x₁ η β K t ωh)‖ ^ 2) +
      (1 - P.L * (1 + ω) * η -
        2 * ((1 + ω) / (n : ℝ)) * (1 + ω) * P.L ^ 2 * η ^ 2 / β) *
        ((K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, dvrQZSq P Q x₁ η β ν B₀ t) ≤
      2 * P.initGap x₁ / (η * (K : ℝ)) +
        ((1 + ω) / (n : ℝ)) * P.H ^ 2 / ((B₀ : ℝ) * β * (K : ℝ)) +
        2 * ((1 + ω) / (n : ℝ)) * β * P.H ^ 2 := by
  have htele : ∀ m : ℕ,
      (η / 2) * (∑ t ∈ Finset.range m,
          ∫ ωh, ‖distGrad P.gradF (dvrQX P Q x₁ η β t ωh)‖ ^ 2 ∂(dvrQMeasure P ν B₀ t)) +
        (η / 2) * (1 - P.L * (1 + ω) * η) *
          (∑ t ∈ Finset.range m, dvrQZSq P Q x₁ η β ν B₀ t) ≤
        (∫ ωh, distObj P.f (dvrQX P Q x₁ η β 0 ωh) ∂(dvrQMeasure P ν B₀ 0)) -
          (∫ ωh, distObj P.f (dvrQX P Q x₁ η β m ωh) ∂(dvrQMeasure P ν B₀ m)) +
          (η / 2) * ∑ t ∈ Finset.range m, dvrQE P Q x₁ η β ν B₀ t := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hstep := dvrQ_descent_step_le (B₀ := B₀) P hQ hQ_meas x₁ η β m
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have hinit : ∫ ωh, distObj P.f (dvrQX P Q x₁ η β 0 ωh) ∂(dvrQMeasure P ν B₀ 0) =
      distObj P.f x₁ := by simp_rw [dvrQX_zero]; rw [integral_const, probReal_univ, one_smul]
  have hlow : P.fStar ≤ ∫ ωh, distObj P.f (dvrQX P Q x₁ η β K ωh) ∂(dvrQMeasure P ν B₀ K) := by
    simpa using integral_mono (integrable_const P.fStar)
      (integrable_of_hasLipschitzGrad P.hasLipschitzGrad_distObj
        (memLp_dvrQX (B₀ := B₀) P hQ hQ_meas x₁ η β K))
      (fun ωh ↦ P.lower_bound (dvrQX P Q x₁ η β K ωh))
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  let S := ∑ t ∈ Finset.range K,
    ∫ ωh, ‖distGrad P.gradF (dvrQX P Q x₁ η β t ωh)‖ ^ 2 ∂(dvrQMeasure P ν B₀ t)
  let Z := ∑ t ∈ Finset.range K, dvrQZSq P Q x₁ η β ν B₀ t
  have hdiv := div_le_div_of_nonneg_right
    (show (η / 2) * S + (η / 2) * (1 - P.L * (1 + ω) * η) * Z ≤
        P.initGap x₁ + (η / 2) * ∑ t ∈ Finset.range K, dvrQE P Q x₁ η β ν B₀ t by
      rw [P.initGap_def]; linarith [htele K]) (mul_pos (half_pos hη) hKpos).le
  rw [show ((η / 2) * S + (η / 2) * (1 - P.L * (1 + ω) * η) * Z) / ((η / 2) * (K : ℝ)) =
      uniformOutputExpectation K (dvrQMeasure P ν B₀ K)
          (fun t ωh ↦ ‖distGrad P.gradF (dvrQXAt P Q x₁ η β K t ωh)‖ ^ 2) +
        (1 - P.L * (1 + ω) * η) * ((K : ℝ)⁻¹ * Z) by
        rw [uniformOutput_gradSq_eq_avg P hQ hQ_meas x₁ η β]; field_simp [hη.ne', hKpos.ne']; rfl,
      show (P.initGap x₁ + (η / 2) * ∑ t ∈ Finset.range K, dvrQE P Q x₁ η β ν B₀ t) /
          ((η / 2) * (K : ℝ)) = 2 * P.initGap x₁ / (η * (K : ℝ)) + dvrQAvgE P Q x₁ η β ν B₀ K by
        rw [dvrQAvgE_def]; field_simp [hη.ne', hKpos.ne']] at hdiv
  have havg := dvrQAvgE_le (B₀ := B₀) (K := K) P hQ hQ_meas x₁ η hβ0 hβ1
  have hω : 0 ≤ ω := compressor_omega_nonneg hQ
  have hmul := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le K 1))
      fun t _ _ ↦ dvrQZSq_nonneg P Q x₁ η β ν B₀ t)
    (show 0 ≤ 2 * ((1 + ω) / (n : ℝ)) * (1 + ω) * P.L ^ 2 * η ^ 2 / (β * (K : ℝ)) by positivity)
  linarith [show (2 * ((1 + ω) / (n : ℝ)) * (1 + ω) * P.L ^ 2 * η ^ 2 / (β * (K : ℝ))) * Z =
    (2 * ((1 + ω) / (n : ℝ)) * (1 + ω) * P.L ^ 2 * η ^ 2 / β) * ((K : ℝ)⁻¹ * Z) by ring]

/-- Theorem 4 (`\label{thm:master-l2}`, Eq. (28), tracker-dropped form): when $L a \eta \le 1/2$
and $\beta \ge 4 c a L^2 \eta^2$, the tracker-norm term in `thm_master_l2` is nonnegative and can
be dropped. -/
theorem thm_master_l2_drop_tracker [NeZero n] [NeZero d] [NeZero B₀] [NeZero K]
    (P : StochasticOracleProblem n d Ξ) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) {η β : ℝ} (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hη_le : P.L * (1 + ω) * η ≤ 1 / 2)
    (hβ_ge : 4 * ((1 + ω) / (n : ℝ)) * (1 + ω) * P.L ^ 2 * η ^ 2 ≤ β) :
    uniformOutputExpectation K (dvrQMeasure P ν B₀ K)
        (fun t ωh ↦ ‖distGrad P.gradF (dvrQXAt P Q x₁ η β K t ωh)‖ ^ 2) ≤
      2 * P.initGap x₁ / (η * (K : ℝ)) +
        ((1 + ω) / (n : ℝ)) * P.H ^ 2 / ((B₀ : ℝ) * β * (K : ℝ)) +
        2 * ((1 + ω) / (n : ℝ)) * β * P.H ^ 2 := by
  have hmaster := thm_master_l2 (B₀ := B₀) (K := K) P hQ hQ_meas x₁ hη hβ0 hβ1
  have hcoeff : 0 ≤ 1 - P.L * (1 + ω) * η -
      2 * ((1 + ω) / (n : ℝ)) * (1 + ω) * P.L ^ 2 * η ^ 2 / β := by
    have hdiv : 2 * ((1 + ω) / (n : ℝ)) * (1 + ω) * P.L ^ 2 * η ^ 2 / β ≤ 1 / 2 := by
      rw [div_le_iff₀ hβ0]; linarith
    linarith
  have havgZ : 0 ≤ (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, dvrQZSq P Q x₁ η β ν B₀ t :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg K))
      (Finset.sum_nonneg fun t _ ↦ dvrQZSq_nonneg P Q x₁ η β ν B₀ t)
  linarith [mul_nonneg hcoeff havgZ]
end TrackingAndDescent

/-! ### Parameter Schedule, Explicit Rate, and Accuracy Horizon -/
/-- Auxiliary ratio $r = (K / n^2)^{1/3}$ in the DVR-Q parameter schedule. -/
def dvrQR (n K : ℕ) : ℝ := ((K : ℝ) / (n : ℝ) ^ 2) ^ (1 / 3 : ℝ)
/-- Defining formula for `dvrQR`. -/
theorem dvrQR_def (n K : ℕ) : dvrQR n K = ((K : ℝ) / (n : ℝ) ^ 2) ^ (1 / 3 : ℝ) := by rfl
/-- Step-size schedule $\eta = \frac{1}{2 L a (1 + r)}$. -/
def dvrQEta (L a : ℝ) (n K : ℕ) : ℝ := 1 / (2 * L * a * (1 + dvrQR n K))
/-- Defining formula for `dvrQEta`. -/
theorem dvrQEta_def (L a : ℝ) (n K : ℕ) :
    dvrQEta L a n K = 1 / (2 * L * a * (1 + dvrQR n K)) := by rfl
/-- Momentum schedule $\beta = \frac{1}{n (1 + r)^2}$. -/
def dvrQBeta (n K : ℕ) : ℝ := 1 / ((n : ℝ) * (1 + dvrQR n K) ^ 2)
/-- Defining formula for `dvrQBeta`. -/
theorem dvrQBeta_def (n K : ℕ) : dvrQBeta n K = 1 / ((n : ℝ) * (1 + dvrQR n K) ^ 2) := by rfl
/-- Initialization batch-size schedule $B_0 = \lceil 1 + r \rceil$. -/
def dvrQB0 (n K : ℕ) : ℕ := Nat.ceil (1 + dvrQR n K)
/-- Defining formula for `dvrQB0`. -/
theorem dvrQB0_def (n K : ℕ) : dvrQB0 n K = Nat.ceil (1 + dvrQR n K) := by rfl
/-- Nonnegativity of $r = (K / n^2)^{1/3}$. -/
theorem dvrQR_nonneg (n K : ℕ) : 0 ≤ dvrQR n K :=
  Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg K) (sq_nonneg (n : ℝ))) _
/-- Strict positivity of $1 + r$. -/
theorem one_add_dvrQR_pos (n K : ℕ) : 0 < 1 + dvrQR n K :=
  add_pos_of_pos_of_nonneg zero_lt_one (dvrQR_nonneg n K)
/-- The scheduled initialization batch size satisfies `1 ≤ dvrQB0 n K`. -/
theorem one_le_dvrQB0 (n K : ℕ) : 1 ≤ dvrQB0 n K := by
  rw [dvrQB0_def, Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
  exact one_add_dvrQR_pos n K
/-- `dvrQB0 n K` is nonzero. -/
instance instNeZeroDvrQB0 (n K : ℕ) : NeZero (dvrQB0 n K) :=
  ⟨Nat.one_le_iff_ne_zero.1 (one_le_dvrQB0 n K)⟩
/-- Cubing identity $r^3 = K / n^2$. -/
theorem dvrQR_cube (n K : ℕ) : dvrQR n K ^ 3 = (K : ℝ) / (n : ℝ) ^ 2 := by
  rw [dvrQR_def, ← Real.rpow_mul_natCast (div_nonneg (Nat.cast_nonneg K) (sq_nonneg (n : ℝ)))]
  norm_num
/-- Scaling identity $r / K = (n K)^{-2/3}$. -/
theorem dvrQR_div_K {n K : ℕ} [NeZero n] [NeZero K] :
    dvrQR n K / (K : ℝ) = 1 / ((n : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  refine eq_of_pow_three_eq (div_nonneg (dvrQR_nonneg n K) hK.le)
    (div_nonneg zero_le_one (Real.rpow_nonneg (mul_nonneg hn.le hK.le) _)) ?_
  rw [div_pow, dvrQR_cube, div_pow, one_pow, show (((n : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 =
      ((n : ℝ) * (K : ℝ)) ^ 2 by rw [← Real.rpow_mul_natCast (mul_nonneg hn.le hK.le)]; norm_num]
  field_simp [hn.ne', hK.ne']
/-- Explicit integer iteration horizon sufficient for DVR-Q to reach $\varepsilon$-stationarity. -/
def dvrQAccuracyHorizon (L H Δ a : ℝ) (n : ℕ) (ε : ℝ) : ℕ :=
  max 1 (max (Nat.ceil (2 * a * (4 * L * Δ + H ^ 2) / ε ^ 2))
    (Nat.ceil ((2 * a * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3))))
/-- Defining formula for `dvrQAccuracyHorizon`. -/
theorem dvrQAccuracyHorizon_def (L H Δ a : ℝ) (n : ℕ) (ε : ℝ) :
    dvrQAccuracyHorizon L H Δ a n ε =
      max 1 (max (Nat.ceil (2 * a * (4 * L * Δ + H ^ 2) / ε ^ 2))
        (Nat.ceil ((2 * a * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)))) := by
  rfl
/-- `dvrQAccuracyHorizon` is always at least `1`. -/
theorem one_le_dvrQAccuracyHorizon (L H Δ a : ℝ) (n : ℕ) (ε : ℝ) :
    1 ≤ dvrQAccuracyHorizon L H Δ a n ε := le_max_left 1 _

section RateAnalysis
variable {n d K : ℕ} [NeZero n] [NeZero d] [NeZero K]
  {Ξ : Type u} {Ψ : Type v} [MeasurableSpace Ξ] [MeasurableSpace Ψ]
  {ν : Measure Ψ} [IsProbabilityMeasure ν]
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω ε : ℝ}

/-- Corollary 5 (`\label{cor:rate-l2}`, Eq. (29); Appendix B.3
Eqs. (B.17)–(B.29)): explicit squared-gradient-norm rate bound for DVR-Q under the scheduled
parameters:
$\mathbb{E}\|\nabla f(x_\tau)\|_2^2 \le a\bigl[\frac{4 L \Delta_f + H^2}{K} +
\frac{4 L \Delta_f + 3 H^2}{(n K)^{2/3}}\bigr]$. -/
theorem cor_rate_l2_sq (P : StochasticOracleProblem n d Ξ) (hL : 0 < P.L)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d)) :
    uniformOutputExpectation K (dvrQMeasure P ν (dvrQB0 n K) K)
        (fun t ωh ↦ ‖distGrad P.gradF
          (dvrQXAt P Q x₁ (dvrQEta P.L (1 + ω) n K) (dvrQBeta n K) K t ωh)‖ ^ 2) ≤
      (1 + ω) * ((4 * P.L * P.initGap x₁ + P.H ^ 2) / (K : ℝ) +
        (4 * P.L * P.initGap x₁ + 3 * P.H ^ 2) / ((n : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ)) := by
  have ha : 0 < 1 + ω := by linarith [compressor_omega_nonneg hQ]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hB : (0 : ℝ) < (dvrQB0 n K : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne (dvrQB0 n K)))
  have hr : 0 ≤ dvrQR n K := dvrQR_nonneg n K
  have h1r : 0 < 1 + dvrQR n K := one_add_dvrQR_pos n K
  have hdrop := thm_master_l2_drop_tracker (B₀ := dvrQB0 n K) (K := K) P hQ hQ_meas x₁
    (by rw [dvrQEta_def]; positivity) (by rw [dvrQBeta_def]; positivity)
    (by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne n))
      have hden : 1 ≤ (n : ℝ) * (1 + dvrQR n K) ^ 2 :=
        one_le_mul_of_one_le_of_one_le hn1 (by nlinarith)
      rw [dvrQBeta_def, div_le_iff₀ (zero_lt_one.trans_le hden)]; linarith)
    (by
      rw [dvrQEta_def, show P.L * (1 + ω) * (1 / (2 * P.L * (1 + ω) * (1 + dvrQR n K))) =
          1 / (2 * (1 + dvrQR n K)) by field_simp [hL.ne', ha.ne', h1r.ne'],
        div_le_iff₀ (mul_pos zero_lt_two h1r)]; linarith)
    (show 4 * ((1 + ω) / (n : ℝ)) * (1 + ω) * P.L ^ 2 * (dvrQEta P.L (1 + ω) n K) ^ 2 =
        dvrQBeta n K by
      rw [dvrQEta_def, dvrQBeta_def]; field_simp [hL.ne', ha.ne', hn.ne', h1r.ne']; ring).le
  have hterm1 : 2 * P.initGap x₁ / (dvrQEta P.L (1 + ω) n K * (K : ℝ)) =
      4 * P.L * (1 + ω) * P.initGap x₁ * (1 + dvrQR n K) / (K : ℝ) := by
    rw [dvrQEta_def]; field_simp [hL.ne', ha.ne', h1r.ne', hK.ne']; ring
  have hterm2 : ((1 + ω) / (n : ℝ)) * P.H ^ 2 / ((dvrQB0 n K : ℝ) * dvrQBeta n K * (K : ℝ)) ≤
      (1 + ω) * P.H ^ 2 * (1 + dvrQR n K) / (K : ℝ) := by
    rw [show ((1 + ω) / (n : ℝ)) * P.H ^ 2 / ((dvrQB0 n K : ℝ) * dvrQBeta n K * (K : ℝ)) =
        (1 + ω) * P.H ^ 2 * (1 + dvrQR n K) ^ 2 / ((dvrQB0 n K : ℝ) * (K : ℝ)) by
      rw [dvrQBeta_def]; field_simp [hn.ne', h1r.ne', hB.ne', hK.ne'],
      div_le_div_iff₀ (mul_pos hB hK) hK]
    have hceil : 1 + dvrQR n K ≤ (dvrQB0 n K : ℝ) := by rw [dvrQB0_def]; exact Nat.le_ceil _
    linarith [mul_le_mul_of_nonneg_left hceil
      (show 0 ≤ (1 + ω) * P.H ^ 2 * (1 + dvrQR n K) * (K : ℝ) by positivity)]
  have hterm3 : 2 * ((1 + ω) / (n : ℝ)) * dvrQBeta n K * P.H ^ 2 ≤
      2 * (1 + ω) * P.H ^ 2 * dvrQR n K / (K : ℝ) := by
    rw [show 2 * ((1 + ω) / (n : ℝ)) * dvrQBeta n K * P.H ^ 2 =
        2 * (1 + ω) * P.H ^ 2 * ((K : ℝ) / (n : ℝ) ^ 2) / ((K : ℝ) * (1 + dvrQR n K) ^ 2) by
      rw [dvrQBeta_def]; field_simp [hn.ne', h1r.ne', hK.ne'],
      ← dvrQR_cube, div_le_div_iff₀ (mul_pos hK (sq_pos_of_pos h1r)) hK]
    linarith [mul_le_mul_of_nonneg_left (show dvrQR n K ^ 2 ≤ (1 + dvrQR n K) ^ 2 by nlinarith)
      (show 0 ≤ 2 * (1 + ω) * P.H ^ 2 * dvrQR n K * (K : ℝ) by positivity)]
  have hsum :
      4 * P.L * (1 + ω) * P.initGap x₁ * (1 + dvrQR n K) / (K : ℝ) +
        (1 + ω) * P.H ^ 2 * (1 + dvrQR n K) / (K : ℝ) +
        2 * (1 + ω) * P.H ^ 2 * dvrQR n K / (K : ℝ) =
      (1 + ω) * ((4 * P.L * P.initGap x₁ + P.H ^ 2) / (K : ℝ) +
        (4 * P.L * P.initGap x₁ + 3 * P.H ^ 2) * (dvrQR n K / (K : ℝ))) := by ring
  rw [dvrQR_div_K, mul_one_div] at hsum; linarith

/-- Corollary 5 (`\label{cor:rate-l2}`, Eqs. (29)–(30)): explicit $\ell_2$
convergence rate for DVR-Q under the scheduled parameters:
$\mathbb{E}\|\nabla f(x_\tau)\|_2 \le
\sqrt{4 L \Delta_f + H^2}\,\sqrt{\frac{a}{K}} +
\sqrt{4 L \Delta_f + 3 H^2}\,\frac{\sqrt{a}}{(n K)^{1/3}}$. -/
theorem cor_rate_l2 (P : StochasticOracleProblem n d Ξ) (hL : 0 < P.L)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d)) :
    uniformOutputExpectation K (dvrQMeasure P ν (dvrQB0 n K) K)
        (fun t ωh ↦ ‖distGrad P.gradF
          (dvrQXAt P Q x₁ (dvrQEta P.L (1 + ω) n K) (dvrQBeta n K) K t ωh)‖) ≤
      Real.sqrt (4 * P.L * P.initGap x₁ + P.H ^ 2) * Real.sqrt ((1 + ω) / (K : ℝ)) +
        Real.sqrt (4 * P.L * P.initGap x₁ + 3 * P.H ^ 2) *
          (Real.sqrt (1 + ω) / ((n : ℝ) * (K : ℝ)) ^ (1 / 3 : ℝ)) := by
  have ha : 0 ≤ 1 + ω := by linarith [compressor_omega_nonneg hQ]
  have hnK : 0 ≤ (n : ℝ) * (K : ℝ) := mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg K)
  have hgap : 0 ≤ P.initGap x₁ := P.initGap_nonneg x₁
  have hC1 : 0 ≤ 4 * P.L * P.initGap x₁ + P.H ^ 2 := by positivity
  have hC2 : 0 ≤ 4 * P.L * P.initGap x₁ + 3 * P.H ^ 2 := by positivity
  have hsq := cor_rate_l2_sq (K := K) P hL hQ hQ_meas x₁
  rw [show (1 + ω) * ((4 * P.L * P.initGap x₁ + P.H ^ 2) / (K : ℝ) +
        (4 * P.L * P.initGap x₁ + 3 * P.H ^ 2) / ((n : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ)) =
      (4 * P.L * P.initGap x₁ + P.H ^ 2) * ((1 + ω) / (K : ℝ)) +
        (4 * P.L * P.initGap x₁ + 3 * P.H ^ 2) *
          ((1 + ω) / ((n : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ)) by ring] at hsq
  have hjensen := (uniformOutput_gradNorm_le_sqrt_gradSq (B₀ := dvrQB0 n K) (K := K)
    P hQ hQ_meas x₁ (dvrQEta P.L (1 + ω) n K) (dvrQBeta n K)).trans (Real.sqrt_le_sqrt hsq)
  have hsub := sqrt_add_le (mul_nonneg hC1 (div_nonneg ha (Nat.cast_nonneg K)))
    (mul_nonneg hC2 (div_nonneg ha (Real.rpow_nonneg hnK (2 / 3 : ℝ))))
  have hsqrt_div : Real.sqrt ((1 + ω) / ((n : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ)) =
      Real.sqrt (1 + ω) / ((n : ℝ) * (K : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_div ha, show ((n : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ) =
      (((n : ℝ) * (K : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 by
      rw [← Real.rpow_mul_natCast hnK]; norm_num, Real.sqrt_sq (Real.rpow_nonneg hnK _)]
  rw [Real.sqrt_mul hC1, Real.sqrt_mul hC2, hsqrt_div] at hsub
  exact hjensen.trans hsub

/-- Explicit uniform-constant $O\!\left(\sqrt{\frac{1+\omega}{K}} +
\frac{\sqrt{1+\omega}}{(n K)^{1/3}}\right)$ bound for Corollary 5 (`\label{cor:rate-l2}`, Eq.
(30)), with $C = \sqrt{4 L \Delta_f + 3 H^2}$ independent of
$\omega, n, K$. -/
theorem cor_rate_l2_bigO_bound (P : StochasticOracleProblem n d Ξ) (hL : 0 < P.L)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d)) :
    let C := Real.sqrt (4 * P.L * P.initGap x₁ + 3 * P.H ^ 2)
    uniformOutputExpectation K (dvrQMeasure P ν (dvrQB0 n K) K)
        (fun t ωh ↦ ‖distGrad P.gradF
          (dvrQXAt P Q x₁ (dvrQEta P.L (1 + ω) n K) (dvrQBeta n K) K t ωh)‖) ≤
      C * (Real.sqrt ((1 + ω) / (K : ℝ)) +
        Real.sqrt (1 + ω) / ((n : ℝ) * (K : ℝ)) ^ (1 / 3 : ℝ)) := by
  intro C
  have hC1_le : 4 * P.L * P.initGap x₁ + P.H ^ 2 ≤ 4 * P.L * P.initGap x₁ + 3 * P.H ^ 2 := by
    linarith [sq_nonneg P.H]
  have hsqrt_le : Real.sqrt (4 * P.L * P.initGap x₁ + P.H ^ 2) ≤ C :=
    Real.sqrt_le_sqrt hC1_le
  have hrate := cor_rate_l2 (K := K) P hL hQ hQ_meas x₁
  have hterm1 : Real.sqrt (4 * P.L * P.initGap x₁ + P.H ^ 2) * Real.sqrt ((1 + ω) / (K : ℝ)) ≤
      C * Real.sqrt ((1 + ω) / (K : ℝ)) :=
    mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
  rw [mul_add]
  exact hrate.trans (add_le_add hterm1 le_rfl)

/-- Target-accuracy squared-gradient bound (Appendix B.3 Eqs. (B.17)–(B.29)): for
$K \ge \mathrm{dvrQAccuracyHorizon}(L, H, \Delta_f, a, n, \varepsilon)$, DVR-Q achieves
$\mathbb{E}\|\nabla f(x_\tau)\|_2^2 \le \varepsilon^2$. -/
theorem cor_rate_l2_sq_le_sq (P : StochasticOracleProblem n d Ξ) (hL : 0 < P.L) (hε : 0 < ε)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    (hK : dvrQAccuracyHorizon P.L P.H (P.initGap x₁) (1 + ω) n ε ≤ K) :
    uniformOutputExpectation K (dvrQMeasure P ν (dvrQB0 n K) K)
        (fun t ωh ↦ ‖distGrad P.gradF
          (dvrQXAt P Q x₁ (dvrQEta P.L (1 + ω) n K) (dvrQBeta n K) K t ωh)‖ ^ 2) ≤ ε ^ 2 := by
  have ha : 0 < 1 + ω := by linarith [compressor_omega_nonneg hQ]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hnK : 0 < (n : ℝ) * (K : ℝ) := mul_pos hn hKpos
  have hgap : 0 ≤ P.initGap x₁ := P.initGap_nonneg x₁
  have hrate := cor_rate_l2_sq (K := K) P hL hQ hQ_meas x₁
  have hge1 : 2 * (1 + ω) * (4 * P.L * P.initGap x₁ + P.H ^ 2) / ε ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (((le_max_left _ _).trans (le_max_right 1 _)).trans hK))
  have hterm1 : (1 + ω) * ((4 * P.L * P.initGap x₁ + P.H ^ 2) / (K : ℝ)) ≤ ε ^ 2 / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hε)] at hge1
    rw [← mul_div_assoc, div_le_iff₀ hKpos]; linarith
  let A : ℝ := 2 * (1 + ω) * (4 * P.L * P.initGap x₁ + 3 * P.H ^ 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hge2 : A ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (((le_max_right _ _).trans (le_max_right 1 _)).trans hK))
  rw [div_le_iff₀ (mul_pos hn (pow_pos hε 3))] at hge2
  have hA_le := le_of_pow_three_le hA (mul_nonneg (sq_nonneg ε) (Real.rpow_nonneg hnK.le _)) <| by
    rw [← show (A ^ (3 / 2 : ℝ)) ^ 2 = A ^ 3 by rw [← Real.rpow_mul_natCast hA]; norm_num,
      show (ε ^ 2 * ((n : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 = ((K : ℝ) * ((n : ℝ) * ε ^ 3)) ^ 2 by
        rw [mul_pow, show (((n : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 = ((n : ℝ) * (K : ℝ)) ^ 2 by
          rw [← Real.rpow_mul_natCast hnK.le]; norm_num]; ring]
    nlinarith [Real.rpow_nonneg hA (3 / 2 : ℝ)]
  have hterm2 :
      (1 + ω) * ((4 * P.L * P.initGap x₁ + 3 * P.H ^ 2) / ((n : ℝ) * (K : ℝ)) ^ (2 / 3 : ℝ)) ≤
        ε ^ 2 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hnK _)]
    dsimp [A] at hA_le; linarith
  linarith

/-- Target-accuracy gradient-norm bound (Appendix B.3 Eqs. (B.17)–(B.29)): for
$K \ge \mathrm{dvrQAccuracyHorizon}(L, H, \Delta_f, a, n, \varepsilon)$, DVR-Q achieves
$\mathbb{E}\|\nabla f(x_\tau)\|_2 \le \varepsilon$. -/
theorem cor_rate_l2_le_eps (P : StochasticOracleProblem n d Ξ) (hL : 0 < P.L) (hε : 0 < ε)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    (hK : dvrQAccuracyHorizon P.L P.H (P.initGap x₁) (1 + ω) n ε ≤ K) :
    uniformOutputExpectation K (dvrQMeasure P ν (dvrQB0 n K) K)
        (fun t ωh ↦ ‖distGrad P.gradF
          (dvrQXAt P Q x₁ (dvrQEta P.L (1 + ω) n K) (dvrQBeta n K) K t ωh)‖) ≤ ε := by
  have hj := (uniformOutput_gradNorm_le_sqrt_gradSq (B₀ := dvrQB0 n K) (K := K)
    P hQ hQ_meas x₁ (dvrQEta P.L (1 + ω) n K) (dvrQBeta n K)).trans
    (Real.sqrt_le_sqrt (cor_rate_l2_sq_le_sq (K := K) P hL hε hQ hQ_meas x₁ hK))
  rwa [Real.sqrt_sq hε.le] at hj
end RateAnalysis

/-- Explicit $O(1 + a / \varepsilon^2 + a^{3/2} / (n \varepsilon^3))$ upper bound on
`dvrQAccuracyHorizon` (Remark Eq. (31), Appendix B.3
Eqs. (B.17)–(B.29)). -/
theorem dvrQAccuracyHorizon_le {L H Δ a ε : ℝ} (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) (ha : 0 ≤ a)
    (n : ℕ) (hε : 0 ≤ ε) :
    (dvrQAccuracyHorizon L H Δ a n ε : ℝ) ≤
      3 + 2 * (4 * L * Δ + H ^ 2) * (a / ε ^ 2) +
        (2 * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ) *
          (a ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) := by
  let c₁ := Nat.ceil (2 * a * (4 * L * Δ + H ^ 2) / ε ^ 2)
  let c₂ := Nat.ceil ((2 * a * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3))
  have hmax : (dvrQAccuracyHorizon L H Δ a n ε : ℝ) ≤ 1 + (c₁ : ℝ) + (c₂ : ℝ) := by
    exact_mod_cast (show dvrQAccuracyHorizon L H Δ a n ε ≤ 1 + c₁ + c₂ by
      change max 1 (max c₁ c₂) ≤ 1 + c₁ + c₂; omega)
  have hc1 : (c₁ : ℝ) ≤ 2 * a * (4 * L * Δ + H ^ 2) / ε ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hc2 : (c₂ : ℝ) ≤
      (2 * a * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))).le
  rw [show (2 * a * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ) =
      (2 * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ) * a ^ (3 / 2 : ℝ) by
    rw [show 2 * a * (4 * L * Δ + 3 * H ^ 2) = (2 * (4 * L * Δ + 3 * H ^ 2)) * a by ring,
      Real.mul_rpow (by positivity) ha]] at hc2
  linarith [show 2 * a * (4 * L * Δ + H ^ 2) / ε ^ 2 =
      2 * (4 * L * Δ + H ^ 2) * (a / ε ^ 2) by ring,
    show (2 * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ) * a ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3) =
      (2 * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ) *
        (a ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) by ring]

/-- Explicit uniform-constant $O(1 + a / \varepsilon^2 + a^{3/2} / (n \varepsilon^3))$ bound on
`dvrQAccuracyHorizon` matching Remark Eq. (31) (`\label{eq:stochastic-horizon-l2}`, Appendix B.3
Eqs. (B.17)–(B.29)). -/
theorem dvrQAccuracyHorizon_bigO_bound {L H Δ a ε : ℝ} (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) (ha : 0 ≤ a)
    (n : ℕ) [NeZero n] (hε : 0 < ε) :
    (dvrQAccuracyHorizon L H Δ a n ε : ℝ) ≤
      max 3 (max (2 * (4 * L * Δ + H ^ 2)) ((2 * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ))) *
        (1 + a / ε ^ 2 + a ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) := by
  let C : ℝ :=
    max 3 (max (2 * (4 * L * Δ + H ^ 2)) ((2 * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ)))
  have hC3 : 3 ≤ C := le_max_left _ _
  have hC1 : 2 * (4 * L * Δ + H ^ 2) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : (2 * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have ht1 : 0 ≤ a / ε ^ 2 := div_nonneg ha (sq_nonneg ε)
  have ht2 : 0 ≤ a ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3) :=
    div_nonneg (Real.rpow_nonneg ha _) (mul_nonneg hn.le (pow_nonneg hε.le 3))
  have hle := dvrQAccuracyHorizon_le hL hΔ ha n hε.le (H := H)
  have hb1 : 2 * (4 * L * Δ + H ^ 2) * (a / ε ^ 2) ≤ C * (a / ε ^ 2) :=
    mul_le_mul_of_nonneg_right hC1 ht1
  have hb2 :
      (2 * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ) * (a ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) ≤
        C * (a ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) :=
    mul_le_mul_of_nonneg_right hC2 ht2
  have hsum : 3 + 2 * (4 * L * Δ + H ^ 2) * (a / ε ^ 2) +
      (2 * (4 * L * Δ + 3 * H ^ 2)) ^ (3 / 2 : ℝ) * (a ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) ≤
      C * (1 + a / ε ^ 2 + a ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) := by
    rw [show C * (1 + a / ε ^ 2 + a ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) =
        C + C * (a / ε ^ 2) + C * (a ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) by ring]
    linarith
  exact hle.trans hsum

/-! ### Genuine Non-Degenerate Noisy and Randomized Witness -/
/-- Joint non-vacuity witness instantiating the master bound (Theorem 4)
and explicit $\ell_2$ rate (Corollary 5) directly on the genuine noisy
problem `noisyStochasticOracleProblem` with `Optimization.rademacherCompressor`. -/
theorem dvrQ_noisy_nonvacuity {K : ℕ} [NeZero K] :
    let P := noisyStochasticOracleProblem
    let Q := Optimization.rademacherCompressor (H := EuclideanSpace ℝ (Fin 2))
    let ν := Optimization.fairCoinMeasure
    let η := dvrQEta P.L (1 + 1) 2 K
    let β := dvrQBeta 2 K
    let B₀ := dvrQB0 2 K
    (uniformOutputExpectation K (dvrQMeasure P ν B₀ K)
        (fun t ωh ↦ ‖distGrad P.gradF (dvrQXAt P Q initPoint η β K t ωh)‖ ^ 2) +
      (1 - P.L * (1 + 1) * η -
        2 * ((1 + 1) / (2 : ℝ)) * (1 + 1) * P.L ^ 2 * η ^ 2 / β) *
        ((K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, dvrQZSq P Q initPoint η β ν B₀ t) ≤
      2 * P.initGap initPoint / (η * (K : ℝ)) +
        ((1 + 1) / (2 : ℝ)) * P.H ^ 2 / ((B₀ : ℝ) * β * (K : ℝ)) +
        2 * ((1 + 1) / (2 : ℝ)) * β * P.H ^ 2) ∧
    (uniformOutputExpectation K (dvrQMeasure P ν B₀ K)
        (fun t ωh ↦ ‖distGrad P.gradF (dvrQXAt P Q initPoint η β K t ωh)‖) ≤
      Real.sqrt (4 * P.L * P.initGap initPoint + P.H ^ 2) * Real.sqrt ((1 + 1) / (K : ℝ)) +
        Real.sqrt (4 * P.L * P.initGap initPoint + 3 * P.H ^ 2) *
          (Real.sqrt (1 + 1) / ((2 : ℝ) * (K : ℝ)) ^ (1 / 3 : ℝ))) ∧
    0 < P.initGap initPoint ∧
    ∫ b, ‖P.g 0 initPoint b - P.gradF 0 initPoint‖ ^ 2 ∂(P.μ 0) = 1 := by
  have hQ := Optimization.isUnbiasedCompressor_rademacherCompressor
    (H := EuclideanSpace ℝ (Fin 2))
  have hQm := Optimization.stronglyMeasurable_uncurry_rademacherCompressor
    (H := EuclideanSpace ℝ (Fin 2))
  have hL : 0 < noisyStochasticOracleProblem.L := noisyStochasticOracleProblem_L_pos
  have hη : 0 < dvrQEta noisyStochasticOracleProblem.L (1 + 1) 2 K := by
    rw [dvrQEta_def]; have := one_add_dvrQR_pos 2 K; positivity
  have hβ0 : 0 < dvrQBeta 2 K := by
    rw [dvrQBeta_def]; have := one_add_dvrQR_pos 2 K; positivity
  have hβ1 : dvrQBeta 2 K ≤ 1 := by
    have hr := dvrQR_nonneg 2 K
    rw [dvrQBeta_def, Nat.cast_ofNat, div_le_iff₀ (by nlinarith)]; nlinarith
  refine ⟨?_, ?_, ?_, noisyStochasticOracleProblem_variance_eq_one 0 initPoint⟩
  · simpa using thm_master_l2 (B₀ := dvrQB0 2 K) (K := K) noisyStochasticOracleProblem hQ hQm
      initPoint hη hβ0 hβ1
  · simpa using cor_rate_l2 (K := K) noisyStochasticOracleProblem hL hQ hQm initPoint
  · rw [noisyStochasticOracleProblem_initGap]; exact zero_lt_one

end Papers.arxiv_2609_18656

end
