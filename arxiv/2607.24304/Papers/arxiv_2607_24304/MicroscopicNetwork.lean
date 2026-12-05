module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantari Ghosh, Saumik Bhattacharya,
   Partha Pratim Chakrabarti, "Teacher Knows It Best: Spontaneous Symmetry Breaking and Tipping
   Points in Networked Langevin Dynamics AI Sycophancy", arXiv:2607.24304 (v1),
   https://arxiv.org/abs/2607.24304v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Combinatorics.SimpleGraph.MultiStar
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Concentration.MartingaleBernstein
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Microscopic Coupled Network Equations and Macroscopic Mean-Field Drift

This module formalizes the finite network partition, aware-node driving trajectory, asymmetric
bistable intrinsic drift, coupled microscopic Langevin dynamics, ensemble Taylor expansion, and
macroscopic mean-field drift from Section 2.1 (*The Microscopic Coupled Equations*) and Section 2.2
(*The Macroscopic Mean-Field Drift*) of Sayantari Ghosh, Saumik Bhattacharya, and Partha Pratim
Chakrabarti, *"Teacher Knows It Best: Spontaneous Symmetry Breaking and Tipping Points in
Networked Langevin Dynamics AI Sycophancy"* (`arXiv:2607.24304v1`).

Continuous power-law scale-free degree distributions and hub cutoffs from Section 2.1 are
formalized in `Papers.arxiv_2607_24304.ScaleFreeTopology`.

## Main declarations

* `Papers.arxiv_2607_24304.topologicalFraction`, `awareAvgDegree`, `graphEdgeWeight`,
  `omegaER`: vertex-partition fractions and degree-weighted edge incidence ratios on a canonical
  finite `SimpleGraph` using `SimpleGraph.avgDegree`.
* `Papers.arxiv_2607_24304.awareState`: unilateral constant-velocity trajectory of aware hub
  nodes and its unique initial-value ODE characterization.
* `Papers.arxiv_2607_24304.intrinsicDrift`, `microscopicRHS`,
  `covariance_brownianIncrement`, `variance_expect_brownianIncrement`: asymmetric bistable
  log-odds intrinsic drift, coupled microscopic network dynamics on `SimpleGraph.adjMatrix ℝ`,
  zero-mean noise expectation, and Kronecker–Dirac integrated white-noise covariance on
  `ProbabilityTheory.IsIndepPreBrownian`.
* `Papers.arxiv_2607_24304.localConformity`, `ensemble_taylor_intrinsicDrift`,
  `macroscopicDrift`: second-order Taylor ensemble expansion of `intrinsicDrift` on canonical
  `Finset.expect` (`𝔼`) and `ProbabilityTheory.empiricalVariance`, strong-conformity reduction,
  and the macroscopic mean-field drift `F(m_R, t)`.

## Source correspondence

* Undirected network partition and topological fraction `ρ = N_A / N`: `main.tex` L51.
* Aware-node driving ODE and trajectory: `main.tex` L432–436.
* Intrinsic drift, white-noise moments, and microscopic coupled SDE: `main.tex` L438–451, L490–493.
* Erdős–Rényi homogeneous weight `ω_ER = ρ`: `main.tex` L459–461.
* Ensemble Taylor expansion, local conformity approximation, and macroscopic mean-field drift:
  `main.tex` L488–526.

## Formalization Notes

None in the equations formalized by this module (see `ScaleFreeTopology.lean` and
`README.md#formalization-notes` for
the intermediate typographical omission on `main.tex` L483).
-/

public section

namespace Papers.arxiv_2607_24304

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators NNReal

/-! ### Finite Network Partition and Topological Interaction Weights -/

section NetworkPartition

/-- Fraction `ρ = |S_A| / |V|` of aware nodes in a finite network `V`. -/
noncomputable def topologicalFraction (V : Type*) [Fintype V] (S_A : Finset V) : ℝ :=
  (S_A.card : ℝ) / (Fintype.card V : ℝ)

lemma topologicalFraction_def (V : Type*) [Fintype V] (S_A : Finset V) :
    topologicalFraction V S_A = (S_A.card : ℝ) / (Fintype.card V : ℝ) := by rfl

/-- In a nonempty network, the topological fraction of aware nodes is nonnegative. -/
theorem topologicalFraction_nonneg (V : Type*) [Fintype V] [Nonempty V] (S_A : Finset V) :
    0 ≤ topologicalFraction V S_A := by
  unfold topologicalFraction
  positivity

/-- In a nonempty network, the topological fraction of aware nodes never exceeds `1`. -/
theorem topologicalFraction_le_one (V : Type*) [Fintype V] [Nonempty V] (S_A : Finset V) :
    topologicalFraction V S_A ≤ 1 := by
  unfold topologicalFraction
  rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact Nat.cast_le.mpr (Finset.card_le_univ S_A)

/-- In a nonempty network, the topological fraction is strictly positive iff `S_A` is nonempty. -/
theorem topologicalFraction_pos_iff (V : Type*) [Fintype V] [Nonempty V] (S_A : Finset V) :
    0 < topologicalFraction V S_A ↔ S_A.Nonempty := by
  unfold topologicalFraction
  rw [div_pos_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos), Nat.cast_pos,
    Finset.card_pos]

/-- Complementary finite vertex sets `S_R` and `S_A` have cardinalities summing to `|V|`. -/
theorem card_add_card_of_partition {V : Type*} [Fintype V] {S_R S_A : Finset V}
    (hpart : ∀ u : V, u ∈ S_R ↔ u ∉ S_A) :
    S_R.card + S_A.card = Fintype.card V := by
  classical
  have hdisj : Disjoint S_R S_A := Finset.disjoint_left.mpr fun u huR huA ↦ (hpart u).mp huR huA
  have huniv : S_R ∪ S_A = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, hpart u]
    exact Or.symm (em (u ∈ S_A))
  rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]

/-- In a nonempty network partitioned into `S_R` and `S_A`, `1 - ρ = |S_R| / |V|`. -/
theorem one_sub_topologicalFraction {V : Type*} [Fintype V] [Nonempty V] {S_R S_A : Finset V}
    (hpart : ∀ u : V, u ∈ S_R ↔ u ∉ S_A) :
    1 - topologicalFraction V S_A = (S_R.card : ℝ) / (Fintype.card V : ℝ) := by
  unfold topologicalFraction
  have hcard : (S_R.card : ℝ) + (S_A.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast card_add_card_of_partition hpart
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [one_sub_div hN, ← hcard]
  ring

/-- Average vertex degree `⟨k⟩_A` over the aware-node subset `S_A`. -/
noncomputable def awareAvgDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S_A : Finset V) : ℝ :=
  (∑ j ∈ S_A, (G.degree j : ℝ)) / (S_A.card : ℝ)

lemma awareAvgDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S_A : Finset V) :
    awareAvgDegree G S_A = (∑ j ∈ S_A, (G.degree j : ℝ)) / (S_A.card : ℝ) := by rfl

/-- Exact fraction of half-edges (directed edge incidences) incident to `S_A` in `G`. -/
noncomputable def graphEdgeWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S_A : Finset V) : ℝ :=
  (∑ j ∈ S_A, (G.degree j : ℝ)) / (∑ u : V, (G.degree u : ℝ))

lemma graphEdgeWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S_A : Finset V) :
    graphEdgeWeight G S_A = (∑ j ∈ S_A, (G.degree j : ℝ)) / (∑ u : V, (G.degree u : ℝ)) := by rfl

/-- On any finite nonempty graph with at least one edge and a nonempty aware set `S_A`, the exact
edge-incidence weight factors as `(⟨k⟩_A / ⟨k⟩) * ρ`. -/
theorem graphEdgeWeight_eq_degree_ratio_mul_fraction {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S_A : Finset V} (hSA : S_A.Nonempty)
    (hdeg : 0 < ∑ u : V, (G.degree u : ℝ)) :
    graphEdgeWeight G S_A = (awareAvgDegree G S_A / G.avgDegree) * topologicalFraction V S_A := by
  rw [graphEdgeWeight_def, awareAvgDegree_def, SimpleGraph.avgDegree_def, topologicalFraction_def]
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hA : (S_A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSA.card_ne_zero
  have hS : (∑ u : V, (G.degree u : ℝ)) ≠ 0 := ne_of_gt hdeg
  field_simp

/-- Homogeneous-network (Erdős–Rényi) topological interaction weight `ω_ER(ρ) = ρ`. -/
def omegaER (ρ : ℝ) : ℝ := ρ

@[simp]
lemma omegaER_apply (ρ : ℝ) : omegaER ρ = ρ := by rfl

/-- When the aware subset has average degree equal to the global average degree `⟨k⟩ > 0`, the
exact graph edge weight reduces to the homogeneous weight `ω_ER(ρ) = ρ`. -/
theorem graphEdgeWeight_eq_omegaER_of_eq_avgDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S_A : Finset V} (hSA : S_A.Nonempty)
    (havg : 0 < G.avgDegree) (heq : awareAvgDegree G S_A = G.avgDegree) :
    graphEdgeWeight G S_A = omegaER (topologicalFraction V S_A) := by
  have hN : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdeg : 0 < ∑ u : V, (G.degree u : ℝ) := by
    rw [SimpleGraph.avgDegree_def] at havg
    exact (div_pos_iff_of_pos_right hN).mp havg
  rw [graphEdgeWeight_eq_degree_ratio_mul_fraction G hSA hdeg, heq,
    div_self (ne_of_gt havg), one_mul, omegaER_apply]

end NetworkPartition

/-! ### Aware-Node Trajectory and Coupled Microscopic Drift -/

section MicroscopicDynamics

/-- Predetermined constant-velocity trajectory `H_A(t) = H_A(0) - v t` of aware nodes. -/
def awareState (H_A0 v t : ℝ) : ℝ :=
  H_A0 - v * t

lemma awareState_def (H_A0 v t : ℝ) : awareState H_A0 v t = H_A0 - v * t := by rfl

@[simp]
lemma awareState_zero (H_A0 v : ℝ) : awareState H_A0 v 0 = H_A0 := by
  simp [awareState]

/-- `awareState H_A0 v` has constant time derivative `-v` everywhere. -/
theorem hasDerivAt_awareState (H_A0 v t : ℝ) :
    HasDerivAt (awareState H_A0 v) (-v) t := by
  unfold awareState
  have h := (hasDerivAt_const t H_A0).sub ((hasDerivAt_id t).const_mul v)
  simpa using h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)

@[simp]
theorem deriv_awareState (H_A0 v t : ℝ) :
    deriv (awareState H_A0 v) t = -v :=
  (hasDerivAt_awareState H_A0 v t).deriv

/-- Unique initial-value ODE characterization of the aware-node trajectory: `H(t) = H_A0 - v t`
for all `t` if and only if `H(0) = H_A0` and `dH/dt = -v` for all `t`. -/
theorem eq_awareState_iff_ode {H : ℝ → ℝ} (H_A0 v : ℝ) :
    (∀ t, H t = awareState H_A0 v t) ↔ H 0 = H_A0 ∧ ∀ t, HasDerivAt H (-v) t := by
  constructor
  · intro h
    refine ⟨by simp [h 0], fun t ↦ ?_⟩
    have hfun : H = awareState H_A0 v := funext h
    rw [hfun]
    exact hasDerivAt_awareState H_A0 v t
  · rintro ⟨h0, hderiv⟩ t
    let g : ℝ → ℝ := fun s ↦ H s - awareState H_A0 v s
    have hg_deriv : ∀ s, HasDerivAt g 0 s := fun s ↦ by
      have h := (hderiv s).sub (hasDerivAt_awareState H_A0 v s)
      simpa using h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [g])
    have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
    have hg_const : g t = g 0 :=
      is_const_of_deriv_eq_zero hg_diff (fun s ↦ (hg_deriv s).deriv) t 0
    have hg0 : g 0 = 0 := by simp [g, h0]
    linarith [show H t - awareState H_A0 v t = 0 from hg_const.trans hg0]

/-- For positive driving speed `v > 0`, the aware-node state strictly decreases and enters the
reality half-line `H_A(t) < 0` precisely after `t = H_A(0) / v`. -/
theorem awareState_neg_iff {H_A0 v t : ℝ} (hv : 0 < v) :
    awareState H_A0 v t < 0 ↔ H_A0 / v < t := by
  unfold awareState
  rw [div_lt_iff₀ hv]
  constructor <;> intro h <;> linarith

/-- Asymmetric bistable intrinsic log-odds drift
`h(H) = a H - k_s μ - [(r₂ - r₁) + (r₂ - r₁) cosh(H) + (r₁ + r₂) sinh(H)]`. -/
noncomputable def intrinsicDrift (a k_s μ r₁ r₂ H : ℝ) : ℝ :=
  a * H - k_s * μ - ((r₂ - r₁) + (r₂ - r₁) * Real.cosh H + (r₁ + r₂) * Real.sinh H)

lemma intrinsicDrift_def (a k_s μ r₁ r₂ H : ℝ) :
    intrinsicDrift a k_s μ r₁ r₂ H =
      a * H - k_s * μ - ((r₂ - r₁) + (r₂ - r₁) * Real.cosh H + (r₁ + r₂) * Real.sinh H) := by rfl

/-- Exponential transition-rate form `h(H) = a H - k_s μ - (r₂ - r₁) - (r₂ e^H - r₁ e^{-H})`. -/
theorem intrinsicDrift_eq_exp (a k_s μ r₁ r₂ H : ℝ) :
    intrinsicDrift a k_s μ r₁ r₂ H =
      a * H - k_s * μ - (r₂ - r₁) - (r₂ * Real.exp H - r₁ * Real.exp (-H)) := by
  unfold intrinsicDrift
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

/-- Symmetric-rate specialization `r₁ = r₂ = r` gives `h(H) = a H - k_s μ - 2 r sinh(H)`. -/
@[simp]
theorem intrinsicDrift_same_rates (a k_s μ r H : ℝ) :
    intrinsicDrift a k_s μ r r H = a * H - k_s * μ - 2 * r * Real.sinh H := by
  unfold intrinsicDrift
  ring

/-- The intrinsic drift is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_intrinsicDrift (a k_s μ r₁ r₂ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (intrinsicDrift a k_s μ r₁ r₂) := by
  unfold intrinsicDrift
  fun_prop

/-- First derivative of `intrinsicDrift` at `H`. -/
theorem hasDerivAt_intrinsicDrift (a k_s μ r₁ r₂ H : ℝ) :
    HasDerivAt (intrinsicDrift a k_s μ r₁ r₂)
      (a - ((r₂ - r₁) * Real.sinh H + (r₁ + r₂) * Real.cosh H)) H := by
  unfold intrinsicDrift
  have h1 : HasDerivAt (fun x : ℝ ↦ a * x - k_s * μ) a H := by
    simpa using ((hasDerivAt_id H).const_mul a).sub_const (k_s * μ)
  have h2 : HasDerivAt
      (fun x : ℝ ↦ (r₂ - r₁) + (r₂ - r₁) * Real.cosh x + (r₁ + r₂) * Real.sinh x)
      ((r₂ - r₁) * Real.sinh H + (r₁ + r₂) * Real.cosh H) H := by
    have hc : HasDerivAt (fun x : ℝ ↦ (r₂ - r₁) * Real.cosh x) ((r₂ - r₁) * Real.sinh H) H :=
      (Real.hasDerivAt_cosh H).const_mul (r₂ - r₁)
    have hs : HasDerivAt (fun x : ℝ ↦ (r₁ + r₂) * Real.sinh x) ((r₁ + r₂) * Real.cosh H) H :=
      (Real.hasDerivAt_sinh H).const_mul (r₁ + r₂)
    have hsum := ((hasDerivAt_const H (r₂ - r₁)).add hc).add hs
    simpa using hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
  exact (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)

@[simp]
theorem deriv_intrinsicDrift (a k_s μ r₁ r₂ H : ℝ) :
    deriv (intrinsicDrift a k_s μ r₁ r₂) H =
      a - ((r₂ - r₁) * Real.sinh H + (r₁ + r₂) * Real.cosh H) :=
  (hasDerivAt_intrinsicDrift a k_s μ r₁ r₂ H).deriv

/-- Second derivative of `intrinsicDrift` at `H`. -/
theorem hasDerivAt_deriv_intrinsicDrift (a k_s μ r₁ r₂ H : ℝ) :
    HasDerivAt (deriv (intrinsicDrift a k_s μ r₁ r₂))
      (-((r₂ - r₁) * Real.cosh H + (r₁ + r₂) * Real.sinh H)) H := by
  have hfun : deriv (intrinsicDrift a k_s μ r₁ r₂) =
      fun x ↦ a - ((r₂ - r₁) * Real.sinh x + (r₁ + r₂) * Real.cosh x) :=
    funext (deriv_intrinsicDrift a k_s μ r₁ r₂)
  rw [hfun]
  have hs : HasDerivAt (fun x : ℝ ↦ (r₂ - r₁) * Real.sinh x) ((r₂ - r₁) * Real.cosh H) H :=
    (Real.hasDerivAt_sinh H).const_mul (r₂ - r₁)
  have hc : HasDerivAt (fun x : ℝ ↦ (r₁ + r₂) * Real.cosh x) ((r₁ + r₂) * Real.sinh H) H :=
    (Real.hasDerivAt_cosh H).const_mul (r₁ + r₂)
  have hd := (hasDerivAt_const H a).sub (hs.add hc)
  have hd' : HasDerivAt
      (fun x ↦ a - ((r₂ - r₁) * Real.sinh x + (r₁ + r₂) * Real.cosh x))
      (0 - ((r₂ - r₁) * Real.cosh H + (r₁ + r₂) * Real.sinh H)) H :=
    hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
  convert hd' using 1
  ring

@[simp]
theorem deriv_deriv_intrinsicDrift (a k_s μ r₁ r₂ H : ℝ) :
    deriv (deriv (intrinsicDrift a k_s μ r₁ r₂)) H =
      -((r₂ - r₁) * Real.cosh H + (r₁ + r₂) * Real.sinh H) :=
  (hasDerivAt_deriv_intrinsicDrift a k_s μ r₁ r₂ H).deriv

/-- Right-hand side of the coupled microscopic regular-node equation on `G : SimpleGraph V`,
combining intrinsic bistable drift, social conformity with regular neighbors `S_R` and aware hubs
`S_A` via `G.adjMatrix ℝ`, and additive noise `-k_s ε_i(t)`. -/
noncomputable def microscopicRHS {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S_R S_A : Finset V) (a k_s μ r₁ r₂ J H_A0 v : ℝ)
    (ε : V → ℝ → ℝ) (H : V → ℝ) (i : V) (t : ℝ) : ℝ :=
  intrinsicDrift a k_s μ r₁ r₂ (H i) +
    J * ∑ l ∈ S_R, G.adjMatrix ℝ i l * (H l - H i) +
    J * ∑ j ∈ S_A, G.adjMatrix ℝ i j * (awareState H_A0 v t - H i) -
    k_s * ε i t

lemma microscopicRHS_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S_R S_A : Finset V) (a k_s μ r₁ r₂ J H_A0 v : ℝ) (ε : V → ℝ → ℝ) (H : V → ℝ)
    (i : V) (t : ℝ) :
    microscopicRHS G S_R S_A a k_s μ r₁ r₂ J H_A0 v ε H i t =
      intrinsicDrift a k_s μ r₁ r₂ (H i) +
        J * ∑ l ∈ S_R, G.adjMatrix ℝ i l * (H l - H i) +
        J * ∑ j ∈ S_A, G.adjMatrix ℝ i j * (awareState H_A0 v t - H i) -
        k_s * ε i t := by rfl

/-- Under a probability measure `P` where the additive fluctuation `ε_i(t)` is integrable with
zero mean `𝔼[ε_i(t)] = 0`, the ensemble expectation of the microscopic right-hand side equals its
deterministic (noiseless) part. -/
theorem integral_microscopicRHS_of_zero_mean {Ω V : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S_R S_A : Finset V) (a k_s μ r₁ r₂ J H_A0 v : ℝ)
    (ε : Ω → V → ℝ → ℝ) (H : V → ℝ) (i : V) (t : ℝ)
    (hint : Integrable (fun ω' ↦ ε ω' i t) P)
    (hmean : ∫ ω', ε ω' i t ∂P = 0) :
    ∫ ω', microscopicRHS G S_R S_A a k_s μ r₁ r₂ J H_A0 v (ε ω') H i t ∂P =
      microscopicRHS G S_R S_A a k_s μ r₁ r₂ J H_A0 v 0 H i t := by
  unfold microscopicRHS
  set detPart : ℝ :=
    intrinsicDrift a k_s μ r₁ r₂ (H i) +
      J * ∑ l ∈ S_R, G.adjMatrix ℝ i l * (H l - H i) +
      J * ∑ j ∈ S_A, G.adjMatrix ℝ i j * (awareState H_A0 v t - H i)
  rw [integral_sub (integrable_const detPart) (hint.const_mul k_s), integral_const,
    probReal_univ, one_smul, integral_const_mul, hmean]
  simp

/-- Integrated white-noise mean and Kronecker–Dirac interval covariance for an independent
pre-Brownian family `W : V → ℝ≥0 → Ω → ℝ` (`⟨ε_i(t)⟩ = 0` and
`⟨ε_i(t) ε_j(t')⟩ = δ_{ij} δ(t - t')`): every increment `W_i(t₁) - W_i(s₁)` has zero expectation,
diagonal overlap covariance `max 0 (min t₁ t₂ - max s₁ s₂)`, and vanishing cross-node covariance
for `i ≠ j`. -/
theorem covariance_brownianIncrement {Ω V : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : V → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    {s₁ t₁ s₂ t₂ : ℝ≥0} (hs₁ : s₁ ≤ t₁) (hs₂ : s₂ ≤ t₂) (i j : V) :
    ∫ ω', (W i t₁ ω' - W i s₁ ω') ∂P = 0 ∧
    (i = j → cov[W i t₁ - W i s₁, W j t₂ - W j s₂; P] =
      max 0 (min (t₁ : ℝ) t₂ - max (s₁ : ℝ) s₂)) ∧
    (i ≠ j → cov[W i t₁ - W i s₁, W j t₂ - W j s₂; P] = 0) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hLp : ∀ (k : V) (u : ℝ≥0), MemLp (W k u) 2 P :=
    fun k u ↦ (hW.coord k).memLp_eval u (by norm_num)
  have hmean : ∫ ω', (W i t₁ ω' - W i s₁ ω') ∂P = 0 := by
    rw [integral_sub ((hW.coord i).integrable_eval t₁) ((hW.coord i).integrable_eval s₁),
      (hW.coord i).integral_eval, (hW.coord i).integral_eval, sub_self]
  have hcov_expand : cov[W i t₁ - W i s₁, W j t₂ - W j s₂; P] =
      cov[W i t₁, W j t₂; P] - cov[W i t₁, W j s₂; P] -
        cov[W i s₁, W j t₂; P] + cov[W i s₁, W j s₂; P] :=
    covariance_sub_sub (hLp i t₁) (hLp i s₁) (hLp j t₂) (hLp j s₂)
  refine ⟨hmean, ?_, ?_⟩
  · rintro rfl
    rw [hcov_expand, (hW.coord i).covariance_eval, (hW.coord i).covariance_eval,
      (hW.coord i).covariance_eval, (hW.coord i).covariance_eval]
    push_cast
    have hs₁' : (s₁ : ℝ) ≤ t₁ := NNReal.coe_le_coe.mpr hs₁
    have hs₂' : (s₂ : ℝ) ≤ t₂ := NNReal.coe_le_coe.mpr hs₂
    rcases le_total (t₁ : ℝ) t₂ with ht | ht <;>
      rcases le_total (s₁ : ℝ) s₂ with hs | hs
    · rcases le_total (t₁ : ℝ) s₂ with hts | hts
      · rw [min_eq_left ht, min_eq_left hts, min_eq_left (hs₁'.trans ht), min_eq_left hs,
          max_eq_right hs, max_eq_left (by linarith)]
        ring
      · rw [min_eq_left ht, min_eq_right hts, min_eq_left (hs₁'.trans ht), min_eq_left hs,
          max_eq_right hs, max_eq_right (by linarith)]
        ring
    · rw [min_eq_left ht, min_eq_right (hs.trans hs₁'), min_eq_left (hs₁'.trans ht),
        min_eq_right hs, max_eq_left hs, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right ht, min_eq_left (hs.trans hs₂'), min_eq_left hs,
        min_eq_right (hs₂'.trans ht), max_eq_right hs, max_eq_right (by linarith)]
      ring
    · rcases le_total (t₂ : ℝ) s₁ with hts | hts
      · rw [min_eq_right ht, min_eq_right (hs₂'.trans ht), min_eq_right hts, min_eq_right hs,
          max_eq_left hs, max_eq_left (by linarith)]
        ring
      · rw [min_eq_right ht, min_eq_right (hs₂'.trans ht), min_eq_left hts, min_eq_right hs,
          max_eq_left hs, max_eq_right (by linarith)]
        ring
  · intro hij
    rw [hcov_expand, hW.covariance_eval_of_ne hij, hW.covariance_eval_of_ne hij,
      hW.covariance_eval_of_ne hij, hW.covariance_eval_of_ne hij]
    ring

/-- Macroscopic regular-ensemble noise suppression: averaging independent node Brownian increments
`-k_s (W_i(t) - W_i(s))` over a nonempty regular population `S_R` scales the variance by
`1 / |S_R|`, yielding `k_s² (t - s) / |S_R|`. -/
theorem variance_expect_brownianIncrement {Ω V : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : V → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    {S_R : Finset V} (hSR : S_R.Nonempty) (k_s : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    Var[fun ω' ↦ 𝔼 i ∈ S_R, (-k_s * (W i t ω' - W i s ω')); P] =
      k_s ^ 2 * ((t : ℝ) - (s : ℝ)) / (S_R.card : ℝ) := by
  classical
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hcard : (S_R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSR.card_ne_zero
  have hfun : (fun ω' ↦ 𝔼 i ∈ S_R, (-k_s * (W i t ω' - W i s ω'))) =
      fun ω' ↦ (-k_s / (S_R.card : ℝ)) * ∑ i ∈ S_R, (W i t ω' - W i s ω') := by
    ext ω'
    rw [Finset.expect_eq_sum_div_card, ← Finset.mul_sum]
    ring
  have hLp : ∀ i ∈ S_R, MemLp (W i t - W i s) 2 P := fun i _ ↦
    ((hW.coord i).memLp_eval t (by norm_num)).sub ((hW.coord i).memLp_eval s (by norm_num))
  have hsum_eq : (fun ω' ↦ ∑ i ∈ S_R, (W i t ω' - W i s ω')) = ∑ i ∈ S_R, (W i t - W i s) := by
    ext ω'
    simp
  rw [hfun, variance_const_mul, hsum_eq, variance_sum' hLp]
  have hinner : ∀ i ∈ S_R, ∑ j ∈ S_R, cov[W i t - W i s, W j t - W j s; P] = (t : ℝ) - s := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · rw [(covariance_brownianIncrement hW hst hst i i).2.1 rfl, min_self, max_self,
        max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    · intro j _ hji
      exact (covariance_brownianIncrement hW hst hst i j).2.2 hji.symm
    · intro hi_not
      exact False.elim (hi_not hi)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard]

end MicroscopicDynamics

/-! ### Ensemble Taylor Expansion and Macroscopic Mean-Field Drift -/

section MacroscopicMeanField

/-- Degree-weighted local conformity approximation
`J k_i [(1 - ω) m_R + ω H_A(t) - H_i]`. -/
def localConformity (J k_i ω m_R H_At H_i : ℝ) : ℝ :=
  J * k_i * ((1 - ω) * m_R + ω * H_At - H_i)

lemma localConformity_def (J k_i ω m_R H_At H_i : ℝ) :
    localConformity J k_i ω m_R H_At H_i = J * k_i * ((1 - ω) * m_R + ω * H_At - H_i) := by rfl

/-- When all regular neighbors of node `i` sit at state `m_R`, with regular-neighbor degree sum
`k_i (1 - ω)` and aware-neighbor degree sum `k_i ω`, the exact microscopic network conformity sum
equals `localConformity J k_i ω m_R H_At (H i)`. -/
theorem microscopic_conformity_eq_localConformity {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {S_R S_A : Finset V} {H : V → ℝ} {i : V}
    {J k_i ω m_R H_At : ℝ}
    (hreg : ∀ l ∈ S_R, G.Adj i l → H l = m_R)
    (hdegR : ∑ l ∈ S_R, G.adjMatrix ℝ i l = k_i * (1 - ω))
    (hdegA : ∑ j ∈ S_A, G.adjMatrix ℝ i j = k_i * ω) :
    J * ∑ l ∈ S_R, G.adjMatrix ℝ i l * (H l - H i) +
      J * ∑ j ∈ S_A, G.adjMatrix ℝ i j * (H_At - H i) =
      localConformity J k_i ω m_R H_At (H i) := by
  have hsumR : ∑ l ∈ S_R, G.adjMatrix ℝ i l * (H l - H i) =
      (∑ l ∈ S_R, G.adjMatrix ℝ i l) * (m_R - H i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs with hadj
    · simp [hreg l hl hadj]
    · simp
  rw [hsumR, ← Finset.sum_mul, hdegR, hdegA, localConformity_def]
  ring

private lemma sum_sub_expect {V : Type*} (S_R : Finset V) (H : V → ℝ) :
    ∑ i ∈ S_R, (H i - 𝔼 j ∈ S_R, H j) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_mul_expect, sub_self]

/-- Zero empirical variance over a nonempty regular population implies exact synchronization
`H i = m_R` for all `i ∈ S_R`, so the ensemble average of any function `g(H_i)` equals `g(m_R)`. -/
theorem ensemble_avg_eq_of_empiricalVariance_eq_zero {V : Type*} {S_R : Finset V}
    (hSR : S_R.Nonempty) {H : V → ℝ}
    (hvar : ProbabilityTheory.empiricalVariance S_R H = 0) (g : ℝ → ℝ) :
    (𝔼 i ∈ S_R, g (H i)) = g (𝔼 i ∈ S_R, H i) := by
  have hcard_pos : 0 < (S_R.card : ℝ) := Nat.cast_pos.mpr hSR.card_pos
  rw [ProbabilityTheory.empiricalVariance_def] at hvar
  have hsum_zero : ∑ i ∈ S_R, (H i - 𝔼 j ∈ S_R, H j) ^ 2 = 0 := by
    have h0 := (div_eq_zero_iff.mp hvar).resolve_right hcard_pos.ne'
    rwa [← Finset.expect_eq_sum_div_card] at h0
  have hall : ∀ i ∈ S_R, H i = 𝔼 j ∈ S_R, H j := by
    intro i hi
    have hsq : (H i - 𝔼 j ∈ S_R, H j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum_zero i hi
    linarith [sq_eq_zero_iff.mp hsq]
  rw [Finset.expect_congr rfl fun i hi ↦ by rw [hall i hi], Finset.expect_const hSR]

/-- Second-order Taylor expansion of the ensemble-averaged intrinsic drift around
`m_R = 𝔼 i ∈ S_R, H i`:
`⟨h(H_i)⟩ = h(m_R) + (1 / 2) h''(m_R) σ² + O(⟨|H_i - m_R|³⟩)` for any `C³` drift `h` whose
third derivative is bounded by `M` on `[-R, R]`. -/
theorem ensemble_taylor_second_order_bound {V : Type*} {S_R : Finset V} (hSR : S_R.Nonempty)
    {h : ℝ → ℝ} {H : V → ℝ} {R M : ℝ}
    (hh : ContDiff ℝ 3 h)
    (hH : ∀ i ∈ S_R, |H i| ≤ R)
    (hderiv3 : ∀ x ∈ Icc (-R) R, ‖iteratedDeriv 3 h x‖ ≤ M) :
    |(𝔼 i ∈ S_R, h (H i)) -
        (h (𝔼 i ∈ S_R, H i) +
          1 / 2 * iteratedDeriv 2 h (𝔼 i ∈ S_R, H i) *
            ProbabilityTheory.empiricalVariance S_R H)| ≤
      (M / 6) * (𝔼 i ∈ S_R, |H i - 𝔼 j ∈ S_R, H j| ^ 3) := by
  have hcard_pos : 0 < (S_R.card : ℝ) := Nat.cast_pos.mpr hSR.card_pos
  set m_R : ℝ := 𝔼 j ∈ S_R, H j
  have hm_R_eq : m_R = (∑ j ∈ S_R, H j) / (S_R.card : ℝ) := Finset.expect_eq_sum_div_card S_R H
  have hm_R : |m_R| ≤ R := by
    rw [hm_R_eq, abs_div, Nat.abs_cast, div_le_iff₀ hcard_pos]
    calc |∑ i ∈ S_R, H i|
        ≤ ∑ i ∈ S_R, |H i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S_R, R := Finset.sum_le_sum hH
      _ = R * (S_R.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpointwise : ∀ i ∈ S_R,
      |h (H i) - (h m_R + deriv h m_R * (H i - m_R) +
          1 / 2 * iteratedDeriv 2 h m_R * (H i - m_R) ^ 2)| ≤
        (M / 6) * |H i - m_R| ^ 3 := by
    intro i hi
    rcases eq_or_ne m_R (H i) with heq | hne
    · simp [← heq]
    · have hu : UniqueDiffOn ℝ (uIcc m_R (H i)) := uniqueDiffOn_uIcc hne
      have hd_eq : ∀ k ≤ 2,
          iteratedDerivWithin k h (uIcc m_R (H i)) m_R = iteratedDeriv k h m_R := by
        intro k hk
        exact iteratedDerivWithin_eq_iteratedDeriv hu
          ((hh.of_le (by norm_cast; omega)).contDiffAt) left_mem_uIcc
      have hpoly : taylorWithinEval h 2 (uIcc m_R (H i)) m_R (H i) =
          h m_R + deriv h m_R * (H i - m_R) +
            1 / 2 * iteratedDeriv 2 h m_R * (H i - m_R) ^ 2 := by
        rw [taylor_within_apply]
        simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          Nat.factorial, Nat.cast_one, inv_one, pow_zero, one_mul, pow_one, Nat.reduceAdd]
        rw [hd_eq 0 (by omega), hd_eq 1 (by omega), hd_eq 2 (by omega),
          iteratedDeriv_zero, iteratedDeriv_one]
        ring
      rw [← hpoly]
      have hf_on : ContDiffOn ℝ (2 + 1 : ℕ) h (uIcc m_R (H i)) := by
        simpa using hh.contDiffOn
      obtain ⟨x', hx'_mem, hx'_eq⟩ :=
        taylor_mean_remainder_lagrange_iteratedDeriv hne hf_on
      rw [hx'_eq]
      have hx'_Icc : x' ∈ Icc (-R) R := by
        have h1 : m_R ∈ Icc (-R) R := abs_le.mp hm_R
        have h2 : H i ∈ Icc (-R) R := abs_le.mp (hH i hi)
        exact Icc_subset_Icc (le_min h1.1 h2.1) (max_le h1.2 h2.2)
          (Ioo_subset_Icc_self hx'_mem)
      have hx'_bound : |iteratedDeriv 3 h x'| ≤ M := by
        simpa [Real.norm_eq_abs] using hderiv3 x' hx'_Icc
      have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [show 2 + 1 = 3 from rfl, hfac, abs_div, abs_mul, abs_pow,
        show |(6 : ℝ)| = 6 by norm_num]
      calc |iteratedDeriv 3 h x'| * |H i - m_R| ^ 3 / 6
          ≤ M * |H i - m_R| ^ 3 / 6 := by gcongr
        _ = (M / 6) * |H i - m_R| ^ 3 := by ring
  have hlin_zero : ∑ i ∈ S_R, deriv h m_R * (H i - m_R) = 0 := by
    rw [← Finset.mul_sum, sum_sub_expect S_R H, mul_zero]
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  have hvar_eq : ProbabilityTheory.empiricalVariance S_R H =
      (∑ i ∈ S_R, (H i - m_R) ^ 2) / (S_R.card : ℝ) := by
    rw [ProbabilityTheory.empiricalVariance_def, ← hm_R_eq]
  have hdecomp :
      (∑ i ∈ S_R, h (H i)) / (S_R.card : ℝ) -
        (h m_R + 1 / 2 * iteratedDeriv 2 h m_R * ProbabilityTheory.empiricalVariance S_R H) =
      (∑ i ∈ S_R, (h (H i) - (h m_R + deriv h m_R * (H i - m_R) +
        1 / 2 * iteratedDeriv 2 h m_R * (H i - m_R) ^ 2))) / (S_R.card : ℝ) := by
    rw [hvar_eq]
    have hconst : ∑ _i ∈ S_R, h m_R = (S_R.card : ℝ) * h m_R := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hquad : ∑ i ∈ S_R, 1 / 2 * iteratedDeriv 2 h m_R * (H i - m_R) ^ 2 =
        1 / 2 * iteratedDeriv 2 h m_R * ∑ i ∈ S_R, (H i - m_R) ^ 2 := by
      rw [← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hconst, hlin_zero, add_zero, hquad]
    field_simp [hcard_pos.ne']
  rw [hdecomp, abs_div, Nat.abs_cast, div_le_iff₀ hcard_pos]
  calc |∑ i ∈ S_R, (h (H i) - (h m_R + deriv h m_R * (H i - m_R) +
          1 / 2 * iteratedDeriv 2 h m_R * (H i - m_R) ^ 2))|
      ≤ ∑ i ∈ S_R, |h (H i) - (h m_R + deriv h m_R * (H i - m_R) +
          1 / 2 * iteratedDeriv 2 h m_R * (H i - m_R) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S_R, (M / 6) * |H i - m_R| ^ 3 := Finset.sum_le_sum hpointwise
    _ = (M / 6) * ((∑ i ∈ S_R, |H i - m_R| ^ 3) / (S_R.card : ℝ)) * (S_R.card : ℝ) := by
        rw [← Finset.mul_sum, mul_assoc, div_mul_cancel₀ _ hcard_pos.ne']

/-- Concrete specialization of the second-order ensemble Taylor bound to `intrinsicDrift`: for any
nonempty regular population `S_R` with `|H_i| ≤ R`, the empirical mean of `intrinsicDrift` equals
`h(m_R) + (1 / 2) h''(m_R) σ²` up to `((|r₂ - r₁| + |r₁ + r₂|) cosh(R) / 6) ⟨|H_i - m_R|³⟩`. -/
theorem ensemble_taylor_intrinsicDrift {V : Type*} {S_R : Finset V} (hSR : S_R.Nonempty)
    (a k_s μ r₁ r₂ : ℝ) {H : V → ℝ} {R : ℝ} (hH : ∀ i ∈ S_R, |H i| ≤ R) :
    |(𝔼 i ∈ S_R, intrinsicDrift a k_s μ r₁ r₂ (H i)) -
        (intrinsicDrift a k_s μ r₁ r₂ (𝔼 i ∈ S_R, H i) -
          1 / 2 * ((r₂ - r₁) * Real.cosh (𝔼 i ∈ S_R, H i) +
              (r₁ + r₂) * Real.sinh (𝔼 i ∈ S_R, H i)) *
            ProbabilityTheory.empiricalVariance S_R H)| ≤
      ((|r₂ - r₁| + |r₁ + r₂|) * Real.cosh R / 6) *
        (𝔼 i ∈ S_R, |H i - 𝔼 j ∈ S_R, H j| ^ 3) := by
  have hd2 : iteratedDeriv 2 (intrinsicDrift a k_s μ r₁ r₂) =
      fun x ↦ -((r₂ - r₁) * Real.cosh x + (r₁ + r₂) * Real.sinh x) := by
    ext x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      deriv_deriv_intrinsicDrift]
  have hd3 : ∀ x, iteratedDeriv 3 (intrinsicDrift a k_s μ r₁ r₂) x =
      -((r₂ - r₁) * Real.sinh x + (r₁ + r₂) * Real.cosh x) := by
    intro x
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2]
    have hs : HasDerivAt (fun y : ℝ ↦ (r₂ - r₁) * Real.cosh y) ((r₂ - r₁) * Real.sinh x) x :=
      (Real.hasDerivAt_cosh x).const_mul (r₂ - r₁)
    have hc : HasDerivAt (fun y : ℝ ↦ (r₁ + r₂) * Real.sinh y) ((r₁ + r₂) * Real.cosh x) x :=
      (Real.hasDerivAt_sinh x).const_mul (r₁ + r₂)
    exact ((hs.add hc).neg).deriv
  have hbound : ∀ x ∈ Icc (-R) R,
      ‖iteratedDeriv 3 (intrinsicDrift a k_s μ r₁ r₂) x‖ ≤
        (|r₂ - r₁| + |r₁ + r₂|) * Real.cosh R := by
    intro x hx
    rw [Real.norm_eq_abs, hd3 x, abs_neg]
    have hcosh_le : Real.cosh x ≤ Real.cosh R := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have hle1 : Real.exp x ≤ Real.exp R := Real.exp_le_exp.mpr hx.2
      have hge1 : Real.exp (-R) ≤ Real.exp x := Real.exp_le_exp.mpr hx.1
      have hprod : (Real.exp x - Real.exp R) * (Real.exp x - Real.exp (-R)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle1) (sub_nonneg.mpr hge1)
      have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
      have hmul := mul_nonpos_of_nonpos_of_nonneg hprod hexp_pos.le
      have hexpand : (Real.exp x - Real.exp R) * (Real.exp x - Real.exp (-R)) * Real.exp (-x) =
          (Real.exp x + Real.exp (-x)) - (Real.exp R + Real.exp (-R)) := by
        calc (Real.exp x - Real.exp R) * (Real.exp x - Real.exp (-R)) * Real.exp (-x)
            = (Real.exp x * Real.exp (-x)) * Real.exp x +
                Real.exp R * Real.exp (-R) * Real.exp (-x) -
                Real.exp R * (Real.exp x * Real.exp (-x)) -
                Real.exp (-R) * (Real.exp x * Real.exp (-x)) := by ring
          _ = (Real.exp x + Real.exp (-x)) - (Real.exp R + Real.exp (-R)) := by
                rw [← Real.exp_add x (-x), ← Real.exp_add R (-R), add_neg_cancel,
                  add_neg_cancel, Real.exp_zero]
                ring
      linarith
    have hsinh_le : |Real.sinh x| ≤ Real.cosh x := by
      rw [Real.sinh_eq, Real.cosh_eq, abs_le]
      have h1 : 0 < Real.exp x := Real.exp_pos x
      have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
      exact ⟨by linarith, by linarith⟩
    calc |(r₂ - r₁) * Real.sinh x + (r₁ + r₂) * Real.cosh x|
        ≤ |(r₂ - r₁) * Real.sinh x| + |(r₁ + r₂) * Real.cosh x| := abs_add_le _ _
      _ = |r₂ - r₁| * |Real.sinh x| + |r₁ + r₂| * Real.cosh x := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.cosh_pos x)]
      _ ≤ |r₂ - r₁| * Real.cosh R + |r₁ + r₂| * Real.cosh R := by
          gcongr; exact hsinh_le.trans hcosh_le
      _ = (|r₂ - r₁| + |r₁ + r₂|) * Real.cosh R := by ring
  have hmain := ensemble_taylor_second_order_bound hSR
    (contDiff_intrinsicDrift a k_s μ r₁ r₂) hH hbound
  rw [hd2] at hmain
  convert hmain using 2
  ring

/-- Macroscopic deterministic mean-field drift of the regular population:
`F(m_R, t) = (a - J ⟨k⟩ ω) m_R - [(r₂ - r₁) cosh(m_R) + (r₁ + r₂) sinh(m_R)]`
`- (r₂ - r₁) - k_s μ + J ⟨k⟩ ω (H_A(0) - v t)`. -/
noncomputable def macroscopicDrift
    (a k_s μ r₁ r₂ J kAvg ω H_A0 v m_R t : ℝ) : ℝ :=
  (a - J * kAvg * ω) * m_R -
    ((r₂ - r₁) * Real.cosh m_R + (r₁ + r₂) * Real.sinh m_R) -
    (r₂ - r₁) - k_s * μ + J * kAvg * ω * (H_A0 - v * t)

lemma macroscopicDrift_def (a k_s μ r₁ r₂ J kAvg ω H_A0 v m_R t : ℝ) :
    macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m_R t =
      (a - J * kAvg * ω) * m_R -
        ((r₂ - r₁) * Real.cosh m_R + (r₁ + r₂) * Real.sinh m_R) -
        (r₂ - r₁) - k_s * μ + J * kAvg * ω * (H_A0 - v * t) := by rfl

/-- Algebraic reduction of `h(m_R) + J ⟨k⟩ [(1 - ω) m_R + ω H_A(t) - m_R]` to the macroscopic
mean-field drift `F(m_R, t)`. -/
theorem mean_field_drift_eq_macroscopicDrift (a k_s μ r₁ r₂ J kAvg ω H_A0 v m_R t : ℝ) :
    intrinsicDrift a k_s μ r₁ r₂ m_R +
      localConformity J kAvg ω m_R (awareState H_A0 v t) m_R =
      macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m_R t := by
  unfold intrinsicDrift localConformity awareState macroscopicDrift
  ring

/-- On any simple graph `G` where the regular population `S_R` is nonempty, noiseless, and
synchronized at state `m_R`, with average regular-to-aware degree `ω ⟨k⟩` across `S_R`, the exact
empirical average of `microscopicRHS` over `S_R` equals `macroscopicDrift`. -/
theorem ensemble_avg_microscopicRHS_eq_macroscopicDrift {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {S_R S_A : Finset V} (hSR : S_R.Nonempty)
    {H : V → ℝ} {a k_s μ r₁ r₂ J kAvg ω H_A0 v m_R t : ℝ}
    (hsync : ∀ l ∈ S_R, H l = m_R)
    (hdegA : (𝔼 i ∈ S_R, ∑ j ∈ S_A, G.adjMatrix ℝ i j) = kAvg * ω) :
    (𝔼 i ∈ S_R, microscopicRHS G S_R S_A a k_s μ r₁ r₂ J H_A0 v 0 H i t) =
      macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m_R t := by
  have hcard : (S_R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSR.card_ne_zero
  rw [Finset.expect_eq_sum_div_card] at hdegA ⊢
  have hterm : ∀ i ∈ S_R,
      microscopicRHS G S_R S_A a k_s μ r₁ r₂ J H_A0 v 0 H i t =
        intrinsicDrift a k_s μ r₁ r₂ m_R +
          J * (awareState H_A0 v t - m_R) * ∑ j ∈ S_A, G.adjMatrix ℝ i j := by
    intro i hi
    unfold microscopicRHS
    have hzeroR : ∑ l ∈ S_R, G.adjMatrix ℝ i l * (H l - H i) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [hsync l hl, hsync i hi, sub_self, mul_zero]
    have hsumA : ∑ j ∈ S_A, G.adjMatrix ℝ i j * (awareState H_A0 v t - H i) =
        (awareState H_A0 v t - m_R) * ∑ j ∈ S_A, G.adjMatrix ℝ i j := by
      rw [hsync i hi, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hzeroR, hsumA, hsync i hi]
    simp only [Pi.zero_apply, mul_zero, sub_zero]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, add_div, mul_div_cancel_left₀ _ hcard, mul_div_assoc, hdegA]
  rw [← mean_field_drift_eq_macroscopicDrift]
  unfold localConformity
  ring

end MacroscopicMeanField

end Papers.arxiv_2607_24304
