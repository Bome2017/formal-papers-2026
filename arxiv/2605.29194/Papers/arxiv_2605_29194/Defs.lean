module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Berman, Tobias Blickhan, Benjamin
   Peherstorfer, "Stochastic Lifting for Generating Trajectories of Stochastic Physical
   Systems", arXiv:2605.29194 (v1), https://arxiv.org/abs/2605.29194. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.CompProd
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Stochastic Lifting: Core Spaces, Couplings, Losses, and Metrics

Foundational carriers, Markov transition couplings, stochastically labeled datasets, empirical
mean-squared error losses, minimal discrete Lipschitz constants, structured residual and
discretized-SDE transition maps, empirical Wasserstein-2 distances, and one-dimensional pushforward
evaluation metrics for `arXiv:2605.29194v1`.

## Main declarations

* `Papers.arxiv_2605_29194.StateSpace`, `Papers.arxiv_2605_29194.LabelSpace`,
  `Papers.arxiv_2605_29194.LiftedSpace`: physical Euclidean space `ℝⁿ`, auxiliary label space
  `ℝᵈ`, and Euclidean `ℓ₂` product space `ℝⁿ × ℝᵈ`.
* `Papers.arxiv_2605_29194.unitCube`: normalized state hypercube `[0, 1]ⁿ ⊆ ℝⁿ` and its diameter
  bound `‖x - y‖ ≤ √n`.
* `Papers.arxiv_2605_29194.nextMarginal`, `Papers.arxiv_2605_29194.transitionCoupling`,
  `Papers.arxiv_2605_29194.pairedInputLaw`: time-marginal pushforward `ρ_{t+1}`, Markov
  transition coupling `π_t`, and lifted input product law `η_t = ρ_t ⊗ ν`.
* `Papers.arxiv_2605_29194.InterpolatesDataset`, `Papers.arxiv_2605_29194.InterpolatesStep`,
  `Papers.arxiv_2605_29194.empiricalMSELoss`, `Papers.arxiv_2605_29194.discreteLipschitzConst`:
  exact interpolation predicates, empirical regression loss `L(θ, D_ξ)`, and discrete Lipschitz
  constant `L(D_ξ)`.
* `Papers.arxiv_2605_29194.residualTransition`, `Papers.arxiv_2605_29194.sdeTransition`:
  structured transition maps `x + dt • R(x, ξ)` and `x + dt • b(x) + ε • σ(ξ)`.
* `Papers.arxiv_2605_29194.sampleEmpiricalMeasure`, `Papers.arxiv_2605_29194.wasserstein2Dist`,
  `Papers.arxiv_2605_29194.wasserstein2Sq`: empirical probability measures and real-valued
  2-Wasserstein distance and squared distance.
* `Papers.arxiv_2605_29194.integratedMass`, `Papers.arxiv_2605_29194.wassersteinIntegratedMass`,
  `Papers.arxiv_2605_29194.crossingTime`, `Papers.arxiv_2605_29194.wassersteinCrossingTime`:
  physics evaluation metrics `WIM` and `WCT`.

## Source correspondence

* `main.tex` (`arXiv:2605.29194v1`):
  Section 2.1 (Eqs. (1)–(2)), Section 3.1 (Eqs. (3)–(4)), Section 3.2 (Proposition 3.1,
  Corollary 3.2, Eqs. (5)–(6)), Section 3.3 (Eq. (7)), Section 3.4 (Eq. (8)),
  Appendix A.1 (Proposition A.1, Eq. (9)), Appendix A.2, and Appendix D.5.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2605_29194

/-! ### Physical, label, and Euclidean lifted spaces -/

/-- Physical state space `ℝⁿ` equipped with the Euclidean `ℓ₂` norm. -/
abbrev StateSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Auxiliary stochastic label space `ℝᵈ` equipped with the Euclidean `ℓ₂` norm. -/
abbrev LabelSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Lifted state-and-label space `ℝⁿ × ℝᵈ` equipped with the joint Euclidean `ℓ₂` norm
`‖(x, ξ)‖ = √(‖x‖² + ‖ξ‖²)`. -/
abbrev LiftedSpace (n d : ℕ) : Type := WithLp 2 (StateSpace n × LabelSpace d)

/-- Pair a physical state `x ∈ ℝⁿ` and an auxiliary label `ξ ∈ ℝᵈ` in the Euclidean lifted space. -/
def mkLifted {n d : ℕ} (x : StateSpace n) (ξ : LabelSpace d) : LiftedSpace n d :=
  WithLp.toLp 2 (x, ξ)

/-- Extract the physical state coordinate from a lifted state-label pair. -/
def fstLifted {n d : ℕ} (z : LiftedSpace n d) : StateSpace n :=
  (WithLp.ofLp z).1

/-- Extract the stochastic label coordinate from a lifted state-label pair. -/
def sndLifted {n d : ℕ} (z : LiftedSpace n d) : LabelSpace d :=
  (WithLp.ofLp z).2

theorem mkLifted_def {n d : ℕ} (x : StateSpace n) (ξ : LabelSpace d) :
    mkLifted x ξ = WithLp.toLp 2 (x, ξ) := by rfl

theorem fstLifted_def {n d : ℕ} (z : LiftedSpace n d) :
    fstLifted z = (WithLp.ofLp z).1 := by rfl

theorem sndLifted_def {n d : ℕ} (z : LiftedSpace n d) :
    sndLifted z = (WithLp.ofLp z).2 := by rfl

@[simp]
theorem fstLifted_mkLifted {n d : ℕ} (x : StateSpace n) (ξ : LabelSpace d) :
    fstLifted (mkLifted x ξ) = x := by rfl

@[simp]
theorem sndLifted_mkLifted {n d : ℕ} (x : StateSpace n) (ξ : LabelSpace d) :
    sndLifted (mkLifted x ξ) = ξ := by rfl

@[simp]
theorem mkLifted_fstLifted_sndLifted {n d : ℕ} (z : LiftedSpace n d) :
    mkLifted (fstLifted z) (sndLifted z) = z := by rfl

@[ext]
theorem liftedSpace_ext {n d : ℕ} {z₁ z₂ : LiftedSpace n d}
    (h₁ : fstLifted z₁ = fstLifted z₂) (h₂ : sndLifted z₁ = sndLifted z₂) :
    z₁ = z₂ := by
  rw [← mkLifted_fstLifted_sndLifted z₁, ← mkLifted_fstLifted_sndLifted z₂, h₁, h₂]

@[simp]
theorem fstLifted_zero {n d : ℕ} : fstLifted (0 : LiftedSpace n d) = 0 := by rfl

@[simp]
theorem sndLifted_zero {n d : ℕ} : sndLifted (0 : LiftedSpace n d) = 0 := by rfl

@[simp]
theorem mkLifted_zero {n d : ℕ} : mkLifted (0 : StateSpace n) (0 : LabelSpace d) = 0 := by rfl

@[simp]
theorem fstLifted_add {n d : ℕ} (z₁ z₂ : LiftedSpace n d) :
    fstLifted (z₁ + z₂) = fstLifted z₁ + fstLifted z₂ := by rfl

@[simp]
theorem sndLifted_add {n d : ℕ} (z₁ z₂ : LiftedSpace n d) :
    sndLifted (z₁ + z₂) = sndLifted z₁ + sndLifted z₂ := by rfl

@[simp]
theorem fstLifted_sub {n d : ℕ} (z₁ z₂ : LiftedSpace n d) :
    fstLifted (z₁ - z₂) = fstLifted z₁ - fstLifted z₂ := by rfl

@[simp]
theorem sndLifted_sub {n d : ℕ} (z₁ z₂ : LiftedSpace n d) :
    sndLifted (z₁ - z₂) = sndLifted z₁ - sndLifted z₂ := by rfl

@[simp]
theorem fstLifted_smul {n d : ℕ} (c : ℝ) (z : LiftedSpace n d) :
    fstLifted (c • z) = c • fstLifted z := by rfl

@[simp]
theorem sndLifted_smul {n d : ℕ} (c : ℝ) (z : LiftedSpace n d) :
    sndLifted (c • z) = c • sndLifted z := by rfl

@[simp]
theorem mkLifted_add {n d : ℕ} (x₁ x₂ : StateSpace n) (ξ₁ ξ₂ : LabelSpace d) :
    mkLifted (x₁ + x₂) (ξ₁ + ξ₂) = mkLifted x₁ ξ₁ + mkLifted x₂ ξ₂ := by rfl

@[simp]
theorem mkLifted_sub {n d : ℕ} (x₁ x₂ : StateSpace n) (ξ₁ ξ₂ : LabelSpace d) :
    mkLifted (x₁ - x₂) (ξ₁ - ξ₂) = mkLifted x₁ ξ₁ - mkLifted x₂ ξ₂ := by rfl

@[simp]
theorem mkLifted_smul {n d : ℕ} (c : ℝ) (x : StateSpace n) (ξ : LabelSpace d) :
    mkLifted (c • x) (c • ξ) = c • mkLifted x ξ := by rfl

/-- Squared Euclidean norm on the lifted space decomposes as `‖x‖² + ‖ξ‖²`. -/
theorem norm_sq_lifted {n d : ℕ} (z : LiftedSpace n d) :
    ‖z‖ ^ 2 = ‖fstLifted z‖ ^ 2 + ‖sndLifted z‖ ^ 2 := by
  simpa [fstLifted, sndLifted] using WithLp.prod_norm_sq_eq_of_L2 z

/-- Squared Euclidean distance between lifted points equals `‖x₁ - x₂‖² + ‖ξ₁ - ξ₂‖²`. -/
theorem norm_sq_mkLifted_sub {n d : ℕ} (x₁ x₂ : StateSpace n) (ξ₁ ξ₂ : LabelSpace d) :
    ‖mkLifted x₁ ξ₁ - mkLifted x₂ ξ₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖ξ₁ - ξ₂‖ ^ 2 := by
  rw [norm_sq_lifted, fstLifted_sub, sndLifted_sub, fstLifted_mkLifted, fstLifted_mkLifted,
    sndLifted_mkLifted, sndLifted_mkLifted]

/-- Euclidean norm of a difference of lifted points equals `√(‖x₁ - x₂‖² + ‖ξ₁ - ξ₂‖²)`. -/
theorem norm_mkLifted_sub {n d : ℕ} (x₁ x₂ : StateSpace n) (ξ₁ ξ₂ : LabelSpace d) :
    ‖mkLifted x₁ ξ₁ - mkLifted x₂ ξ₂‖ = √(‖x₁ - x₂‖ ^ 2 + ‖ξ₁ - ξ₂‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mkLifted_sub]

/-- Metric distance between lifted points equals `√(‖x₁ - x₂‖² + ‖ξ₁ - ξ₂‖²)`. -/
theorem dist_mkLifted {n d : ℕ} (x₁ x₂ : StateSpace n) (ξ₁ ξ₂ : LabelSpace d) :
    dist (mkLifted x₁ ξ₁) (mkLifted x₂ ξ₂) = √(‖x₁ - x₂‖ ^ 2 + ‖ξ₁ - ξ₂‖ ^ 2) := by
  rw [dist_eq_norm, norm_mkLifted_sub]

/-- Norm of the physical state coordinate is at most the lifted Euclidean norm. -/
theorem norm_fstLifted_le {n d : ℕ} (z : LiftedSpace n d) :
    ‖fstLifted z‖ ≤ ‖z‖ := by
  have hsq : ‖fstLifted z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_lifted]
    linarith [sq_nonneg ‖sndLifted z‖]
  nlinarith [norm_nonneg (fstLifted z), norm_nonneg z]

/-- Norm of the label coordinate is at most the lifted Euclidean norm. -/
theorem norm_sndLifted_le {n d : ℕ} (z : LiftedSpace n d) :
    ‖sndLifted z‖ ≤ ‖z‖ := by
  have hsq : ‖sndLifted z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_lifted]
    linarith [sq_nonneg ‖fstLifted z‖]
  nlinarith [norm_nonneg (sndLifted z), norm_nonneg z]

/-- Physical-state projection `fstLifted` is `1`-Lipschitz. -/
theorem lipschitzWith_fstLifted {n d : ℕ} :
    LipschitzWith 1 (@fstLifted n d) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    simpa [dist_eq_norm, ← fstLifted_sub] using norm_fstLifted_le (z₁ - z₂)

/-- Label projection `sndLifted` is `1`-Lipschitz. -/
theorem lipschitzWith_sndLifted {n d : ℕ} :
    LipschitzWith 1 (@sndLifted n d) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    simpa [dist_eq_norm, ← sndLifted_sub] using norm_sndLifted_le (z₁ - z₂)

theorem continuous_fstLifted {n d : ℕ} : Continuous (@fstLifted n d) :=
  lipschitzWith_fstLifted.continuous

theorem continuous_sndLifted {n d : ℕ} : Continuous (@sndLifted n d) :=
  lipschitzWith_sndLifted.continuous

theorem measurable_fstLifted {n d : ℕ} : Measurable (@fstLifted n d) :=
  continuous_fstLifted.measurable

theorem measurable_sndLifted {n d : ℕ} : Measurable (@sndLifted n d) :=
  continuous_sndLifted.measurable

/-- Homeomorphism between the Cartesian product `StateSpace n × LabelSpace d` and `LiftedSpace n d`.
-/
def liftedHomeomorph (n d : ℕ) : (StateSpace n × LabelSpace d) ≃ₜ LiftedSpace n d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (StateSpace n) (LabelSpace d)).symm.toHomeomorph

@[simp]
theorem liftedHomeomorph_apply {n d : ℕ} (p : StateSpace n × LabelSpace d) :
    liftedHomeomorph n d p = mkLifted p.1 p.2 := by rfl

@[simp]
theorem liftedHomeomorph_symm_apply {n d : ℕ} (z : LiftedSpace n d) :
    (liftedHomeomorph n d).symm z = (fstLifted z, sndLifted z) := by rfl

theorem continuous_uncurry_mkLifted {n d : ℕ} :
    Continuous (fun p : StateSpace n × LabelSpace d ↦ mkLifted p.1 p.2) :=
  (liftedHomeomorph n d).continuous

theorem measurable_uncurry_mkLifted {n d : ℕ} :
    Measurable (fun p : StateSpace n × LabelSpace d ↦ mkLifted p.1 p.2) :=
  continuous_uncurry_mkLifted.measurable

/-! ### Normalized state cube `[0, 1]ⁿ` -/

/-- Normalized physical state domain `𝒳 = [0, 1]ⁿ ⊆ ℝⁿ`. -/
def unitCube (n : ℕ) : Set (StateSpace n) :=
  {x | ∀ k : Fin n, x k ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube_def (n : ℕ) :
    unitCube n = {x : StateSpace n | ∀ k : Fin n, x k ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp]
theorem mem_unitCube_iff {n : ℕ} {x : StateSpace n} :
    x ∈ unitCube n ↔ ∀ k : Fin n, 0 ≤ x k ∧ x k ≤ 1 := by rfl

theorem zero_mem_unitCube (n : ℕ) : (0 : StateSpace n) ∈ unitCube n := fun _ ↦
  ⟨le_rfl, zero_le_one⟩

theorem unitCube_nonempty (n : ℕ) : (unitCube n).Nonempty :=
  ⟨0, zero_mem_unitCube n⟩

/-- The normalized state cube `[0, 1]ⁿ` is closed in `ℝⁿ`. -/
theorem isClosed_unitCube (n : ℕ) : IsClosed (unitCube n) := by
  have heq : unitCube n = ⋂ k : Fin n, (fun x : StateSpace n ↦ x k) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [unitCube]
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ k)

/-- The normalized state cube `[0, 1]ⁿ` is convex in `ℝⁿ`. -/
theorem convex_unitCube (n : ℕ) : Convex ℝ (unitCube n) := by
  intro x hx y hy a b ha hb hab k
  simp only [mem_unitCube_iff] at hx hy ⊢
  have hval : (a • x + b • y) k = a * x k + b * y k := by simp
  rw [hval]
  exact ⟨by nlinarith [(hx k).1, (hy k).1], by nlinarith [(hx k).2, (hy k).2]⟩

/-- Every pair of states in `[0, 1]ⁿ` has Euclidean distance at most `√n`. -/
theorem norm_sub_le_sqrt_of_mem_unitCube {n : ℕ} {x y : StateSpace n}
    (hx : x ∈ unitCube n) (hy : y ∈ unitCube n) :
    ‖x - y‖ ≤ √(n : ℝ) := by
  have hsq : ‖x - y‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k : Fin n, ‖(x - y) k‖ ^ 2
        ≤ ∑ _k : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hxk := mem_unitCube_iff.mp hx k
          have hyk := mem_unitCube_iff.mp hy k
          have habs : |x k - y k| ≤ 1 := abs_le.mpr ⟨by linarith [hxk.1, hyk.2],
            by linarith [hxk.2, hyk.1]⟩
          have hn : ‖(x - y) k‖ = |x k - y k| := Real.norm_eq_abs _
          rw [hn]
          nlinarith [abs_nonneg (x k - y k)]
      _ = (n : ℝ) := by simp
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-! ### Time marginals, Markov transition couplings, and paired input laws -/

/-- Next-step marginal distribution `ρ_{t+1} = ∫ ρ(· | x_t) dρ_t(x_t)` induced by a current-state
law `ρ` and Markov transition kernel `κ`. -/
noncomputable def nextMarginal {n : ℕ} (ρ : Measure (StateSpace n))
    (κ : Kernel (StateSpace n) (StateSpace n)) : Measure (StateSpace n) :=
  ρ.bind κ

theorem nextMarginal_def {n : ℕ} (ρ : Measure (StateSpace n))
    (κ : Kernel (StateSpace n) (StateSpace n)) :
    nextMarginal ρ κ = ρ.bind κ := by rfl

/-- Joint transition law `π_t(dx_t, dx_{t+1}) = κ(x_t, dx_{t+1}) ρ_t(dx_t)` coupling consecutive
states `(X_t, X_{t+1})`. -/
noncomputable def transitionCoupling {n : ℕ} (ρ : Measure (StateSpace n))
    (κ : Kernel (StateSpace n) (StateSpace n)) : Measure (StateSpace n × StateSpace n) :=
  ρ.compProd κ

theorem transitionCoupling_def {n : ℕ} (ρ : Measure (StateSpace n))
    (κ : Kernel (StateSpace n) (StateSpace n)) :
    transitionCoupling ρ κ = ρ.compProd κ := by rfl

/-- For a probability measure `ρ` and Markov kernel `κ`, `transitionCoupling ρ κ` is a genuine
transport coupling of `ρ` and `nextMarginal ρ κ`. -/
theorem isCoupling_transitionCoupling {n : ℕ} (ρ : Measure (StateSpace n)) [IsProbabilityMeasure ρ]
    (κ : Kernel (StateSpace n) (StateSpace n)) [IsMarkovKernel κ] :
    TauCeti.IsCoupling (transitionCoupling ρ κ) ρ (nextMarginal ρ κ) :=
  ⟨Measure.fst_compProd ρ κ, Measure.snd_compProd ρ κ⟩

/-- Joint law `η_t` of an independently paired state-and-label input `(x_t, ξ_t) ∈ LiftedSpace n d`
with `x_t ~ ρ` and `ξ_t ~ ν`. -/
noncomputable def pairedInputLaw {n d : ℕ} (ρ : Measure (StateSpace n))
    (ν : Measure (LabelSpace d)) : Measure (LiftedSpace n d) :=
  (ρ.prod ν).map (fun p ↦ mkLifted p.1 p.2)

theorem pairedInputLaw_def {n d : ℕ} (ρ : Measure (StateSpace n))
    (ν : Measure (LabelSpace d)) :
    pairedInputLaw ρ ν = (ρ.prod ν).map (fun p ↦ mkLifted p.1 p.2) := by rfl

instance isProbabilityMeasure_pairedInputLaw {n d : ℕ} (ρ : Measure (StateSpace n))
    (ν : Measure (LabelSpace d)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (pairedInputLaw ρ ν) :=
  Measure.isProbabilityMeasure_map_iff measurable_uncurry_mkLifted.aemeasurable |>.mpr inferInstance

@[simp]
theorem map_fstLifted_pairedInputLaw {n d : ℕ} (ρ : Measure (StateSpace n))
    (ν : Measure (LabelSpace d)) [IsProbabilityMeasure ν] :
    (pairedInputLaw ρ ν).map fstLifted = ρ := by
  rw [pairedInputLaw_def, Measure.map_map measurable_fstLifted measurable_uncurry_mkLifted]
  exact Measure.fst_prod

@[simp]
theorem map_sndLifted_pairedInputLaw {n d : ℕ} (ρ : Measure (StateSpace n))
    (ν : Measure (LabelSpace d)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    (pairedInputLaw ρ ν).map sndLifted = ν := by
  rw [pairedInputLaw_def, Measure.map_map measurable_sndLifted measurable_uncurry_mkLifted]
  exact Measure.snd_prod

/-! ### Interpolation, empirical regression loss, discrete Lipschitz constant, and updates -/

/-- Exact interpolation of an `M × T` labeled trajectory dataset `D_ξ` by `F`:
`F(x_t^i, ξ_t^i) = x_{t+1}^i` for all `i ∈ Fin M` and `t ∈ Fin T`. -/
def InterpolatesDataset {M T n d : ℕ} (F : LiftedSpace n d → StateSpace n)
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d) : Prop :=
  ∀ (i : Fin M) (t : Fin T), F (mkLifted (xCurr i t) (xi i t)) = xNext i t

@[simp]
theorem interpolatesDataset_iff {M T n d : ℕ} {F : LiftedSpace n d → StateSpace n}
    {xCurr xNext : Fin M → Fin T → StateSpace n} {xi : Fin M → Fin T → LabelSpace d} :
    InterpolatesDataset F xCurr xNext xi ↔
      ∀ (i : Fin M) (t : Fin T), F (mkLifted (xCurr i t) (xi i t)) = xNext i t := by rfl

/-- Single-step interpolation of `M` labeled transition pairs at a fixed time step `t`:
`F(x_t^i, ξ_t^i) = x_{t+1}^i` for all `i ∈ Fin M`. -/
def InterpolatesStep {M n d : ℕ} (F : LiftedSpace n d → StateSpace n)
    (xCurr xNext : Fin M → StateSpace n) (xi : Fin M → LabelSpace d) : Prop :=
  ∀ i : Fin M, F (mkLifted (xCurr i) (xi i)) = xNext i

@[simp]
theorem interpolatesStep_iff {M n d : ℕ} {F : LiftedSpace n d → StateSpace n}
    {xCurr xNext : Fin M → StateSpace n} {xi : Fin M → LabelSpace d} :
    InterpolatesStep F xCurr xNext xi ↔
      ∀ i : Fin M, F (mkLifted (xCurr i) (xi i)) = xNext i := by rfl

/-- Empirical mean-squared error regression loss over an `M × T` labeled trajectory dataset:
`L(F, D_ξ) = (M T)⁻¹ ∑_{i, t} ‖F(x_t^i, ξ_t^i) - x_{t+1}^i‖₂²`. -/
noncomputable def empiricalMSELoss {M T n d : ℕ} (F : LiftedSpace n d → StateSpace n)
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d) : ℝ :=
  ((M * T : ℕ) : ℝ)⁻¹ *
    ∑ i : Fin M, ∑ t : Fin T, ‖F (mkLifted (xCurr i t) (xi i t)) - xNext i t‖ ^ 2

theorem empiricalMSELoss_def {M T n d : ℕ} (F : LiftedSpace n d → StateSpace n)
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d) :
    empiricalMSELoss F xCurr xNext xi =
      ((M * T : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin M, ∑ t : Fin T, ‖F (mkLifted (xCurr i t) (xi i t)) - xNext i t‖ ^ 2 := by rfl

/-- Finite set of ordered distinct index pairs `((i, t), (j, s))` with `(i, t) ≠ (j, s)` in
`Fin M × Fin T`. -/
def distinctDatasetPairs (M T : ℕ) : Finset ((Fin M × Fin T) × (Fin M × Fin T)) :=
  (Finset.univ : Finset (Fin M × Fin T)).offDiag

@[simp]
theorem mem_distinctDatasetPairs_iff {M T : ℕ}
    {p : (Fin M × Fin T) × (Fin M × Fin T)} :
    p ∈ distinctDatasetPairs M T ↔ p.1 ≠ p.2 := by
  simp [distinctDatasetPairs]

/-- Pairwise difference quotient
`‖x_{t+1}^i - x_{s+1}^j‖₂ / √(‖x_t^i - x_s^j‖₂² + ‖ξ_t^i - ξ_s^j‖₂²)` for two dataset indices. -/
noncomputable def datasetPairQuotient {M T n d : ℕ}
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d)
    (u v : Fin M × Fin T) : ℝ :=
  ‖xNext u.1 u.2 - xNext v.1 v.2‖ /
    ‖mkLifted (xCurr u.1 u.2) (xi u.1 u.2) - mkLifted (xCurr v.1 v.2) (xi v.1 v.2)‖

theorem datasetPairQuotient_def {M T n d : ℕ}
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d)
    (u v : Fin M × Fin T) :
    datasetPairQuotient xCurr xNext xi u v =
      ‖xNext u.1 u.2 - xNext v.1 v.2‖ /
        √(‖xCurr u.1 u.2 - xCurr v.1 v.2‖ ^ 2 + ‖xi u.1 u.2 - xi v.1 v.2‖ ^ 2) := by
  rw [datasetPairQuotient, norm_mkLifted_sub]

theorem datasetPairQuotient_nonneg {M T n d : ℕ}
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d)
    (u v : Fin M × Fin T) :
    0 ≤ datasetPairQuotient xCurr xNext xi u v :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem datasetPairQuotient_symm {M T n d : ℕ}
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d)
    (u v : Fin M × Fin T) :
    datasetPairQuotient xCurr xNext xi u v = datasetPairQuotient xCurr xNext xi v u := by
  simp only [datasetPairQuotient, norm_sub_rev]

/-- Minimal Lipschitz constant `L(D_ξ)` over all distinct index pairs `(i, t) ≠ (j, s)` in an
`M × T` labeled trajectory dataset. -/
noncomputable def discreteLipschitzConst {M T n d : ℕ}
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d) : ℝ :=
  (distinctDatasetPairs M T).fold max 0 fun p ↦ datasetPairQuotient xCurr xNext xi p.1 p.2

theorem discreteLipschitzConst_def {M T n d : ℕ}
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d) :
    discreteLipschitzConst xCurr xNext xi =
      (distinctDatasetPairs M T).fold max 0 fun p ↦
        datasetPairQuotient xCurr xNext xi p.1 p.2 := by rfl

theorem discreteLipschitzConst_nonneg {M T n d : ℕ}
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d) :
    0 ≤ discreteLipschitzConst xCurr xNext xi := by
  rw [discreteLipschitzConst, Finset.le_fold_max]
  exact Or.inl le_rfl

theorem datasetPairQuotient_le_discreteLipschitzConst {M T n d : ℕ}
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d)
    {u v : Fin M × Fin T} (huv : u ≠ v) :
    datasetPairQuotient xCurr xNext xi u v ≤ discreteLipschitzConst xCurr xNext xi := by
  rw [discreteLipschitzConst, Finset.le_fold_max]
  exact Or.inr ⟨(u, v), mem_distinctDatasetPairs_iff.mpr huv, le_rfl⟩

theorem discreteLipschitzConst_le_iff {M T n d : ℕ}
    {xCurr xNext : Fin M → Fin T → StateSpace n} {xi : Fin M → Fin T → LabelSpace d}
    {B : ℝ} (hB : 0 ≤ B) :
    discreteLipschitzConst xCurr xNext xi ≤ B ↔
      ∀ u v : Fin M × Fin T, u ≠ v → datasetPairQuotient xCurr xNext xi u v ≤ B := by
  rw [discreteLipschitzConst, Finset.fold_max_le]
  refine ⟨fun h u v huv ↦ h.2 (u, v) (mem_distinctDatasetPairs_iff.mpr huv),
    fun h ↦ ⟨hB, fun p hp ↦ h p.1 p.2 (mem_distinctDatasetPairs_iff.mp hp)⟩⟩

/-- Residual finite-step transition map `F(x, ξ) = x + dt • R(x, ξ)`. -/
def residualTransition {n d : ℕ} (dt : ℝ) (R : LiftedSpace n d → StateSpace n)
    (z : LiftedSpace n d) : StateSpace n :=
  fstLifted z + dt • R z

theorem residualTransition_def {n d : ℕ} (dt : ℝ) (R : LiftedSpace n d → StateSpace n) :
    residualTransition dt R = fun z ↦ fstLifted z + dt • R z := by rfl

@[simp]
theorem residualTransition_apply {n d : ℕ} (dt : ℝ) (R : LiftedSpace n d → StateSpace n)
    (z : LiftedSpace n d) :
    residualTransition dt R z = fstLifted z + dt • R z := by rfl

/-- Discretized SDE-type transition map `F(x, ξ) = x + dt • b(x) + ε • σ(ξ)`. -/
def sdeTransition {n d : ℕ} (dt : ℝ) (b : StateSpace n → StateSpace n) (ε : ℝ)
    (σ : LabelSpace d → StateSpace n) (z : LiftedSpace n d) : StateSpace n :=
  fstLifted z + dt • b (fstLifted z) + ε • σ (sndLifted z)

theorem sdeTransition_def {n d : ℕ} (dt : ℝ) (b : StateSpace n → StateSpace n) (ε : ℝ)
    (σ : LabelSpace d → StateSpace n) :
    sdeTransition dt b ε σ = fun z ↦ fstLifted z + dt • b (fstLifted z) + ε • σ (sndLifted z) := by
  rfl

@[simp]
theorem sdeTransition_apply {n d : ℕ} (dt : ℝ) (b : StateSpace n → StateSpace n) (ε : ℝ)
    (σ : LabelSpace d → StateSpace n) (z : LiftedSpace n d) :
    sdeTransition dt b ε σ z = fstLifted z + dt • b (fstLifted z) + ε • σ (sndLifted z) := by rfl

/-! ### Empirical probability measures, Wasserstein-2 distances, and theorem constants -/

/-- Empirical probability measure `N⁻¹ ∑_{i=1}^N δ_{x_i}` of a nonempty finite sample
`x : Fin N → α`. -/
noncomputable def sampleEmpiricalMeasure {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    (x : Fin N → α) : Measure α :=
  (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)

theorem sampleEmpiricalMeasure_def {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    (x : Fin N → α) :
    sampleEmpiricalMeasure x = (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  rfl

instance isProbabilityMeasure_sampleEmpiricalMeasure {α : Type*} [MeasurableSpace α] {N : ℕ}
    [NeZero N] (x : Fin N → α) : IsProbabilityMeasure (sampleEmpiricalMeasure x) := by
  rw [sampleEmpiricalMeasure]
  infer_instance

theorem sampleEmpiricalMeasure_eq_sum_dirac {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    (x : Fin N → α) :
    sampleEmpiricalMeasure x = ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹ • Measure.dirac (x i)) := by
  rw [sampleEmpiricalMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  simp

theorem map_sampleEmpiricalMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {N : ℕ}
    [NeZero N] {f : α → β} (hf : Measurable f) (x : Fin N → α) :
    (sampleEmpiricalMeasure x).map f = sampleEmpiricalMeasure (f ∘ x) := by
  rw [sampleEmpiricalMeasure_def, sampleEmpiricalMeasure_def,
    ← TauCeti.Probability.map_empiricalMeasureOfFintype hf x]
  rfl

/-- Real-valued 2-Wasserstein distance `W₂(μ, ν) = (wassersteinEDist 2 μ ν).toReal`. -/
noncomputable def wasserstein2Dist {X : Type*} [MeasurableSpace X] [EDist X]
    (μ ν : Measure X) : ℝ :=
  (TauCeti.wassersteinEDist 2 μ ν).toReal

theorem wasserstein2Dist_def {X : Type*} [MeasurableSpace X] [EDist X] (μ ν : Measure X) :
    wasserstein2Dist μ ν = (TauCeti.wassersteinEDist 2 μ ν).toReal := by rfl

/-- Squared real-valued 2-Wasserstein distance `W₂(μ, ν)²`. -/
noncomputable def wasserstein2Sq {X : Type*} [MeasurableSpace X] [EDist X]
    (μ ν : Measure X) : ℝ :=
  wasserstein2Dist μ ν ^ 2

theorem wasserstein2Sq_def {X : Type*} [MeasurableSpace X] [EDist X] (μ ν : Measure X) :
    wasserstein2Sq μ ν = wasserstein2Dist μ ν ^ 2 := by rfl

@[simp]
theorem wasserstein2Dist_nonneg {X : Type*} [MeasurableSpace X] [EDist X] (μ ν : Measure X) :
    0 ≤ wasserstein2Dist μ ν :=
  ENNReal.toReal_nonneg

@[simp]
theorem wasserstein2Sq_nonneg {X : Type*} [MeasurableSpace X] [EDist X] (μ ν : Measure X) :
    0 ≤ wasserstein2Sq μ ν :=
  sq_nonneg _

/-- Dimension-independent high-probability slack constant
`c_δ = 2 (√2 / √c + √(Real.log (2 / δ) / (c * Real.log 2)))` from the spherical Lipschitz
concentration proof. -/
noncomputable def lipschitzSlackConst (c δ : ℝ) : ℝ :=
  2 * (√2 / √c + √(Real.log (2 / δ) / (c * Real.log 2)))

theorem lipschitzSlackConst_def (c δ : ℝ) :
    lipschitzSlackConst c δ = 2 * (√2 / √c + √(Real.log (2 / δ) / (c * Real.log 2))) := by rfl

/-- Effective empirical Wasserstein exponent `α = max(α_in, α_out)`. -/
def mainWassersteinExp (αIn αOut : ℝ) : ℝ :=
  max αIn αOut

theorem mainWassersteinExp_def (αIn αOut : ℝ) :
    mainWassersteinExp αIn αOut = max αIn αOut := by rfl

/-- Explicit prefactor `C = 8 max(C_in, C_out)` in the empirical Wasserstein generalization bound.
-/
def mainWassersteinConst (cIn cOut : ℝ) : ℝ :=
  8 * max cIn cOut

theorem mainWassersteinConst_def (cIn cOut : ℝ) :
    mainWassersteinConst cIn cOut = 8 * max cIn cOut := by rfl

/-! ### Low-dimensional pushforward physics metrics (`WIM` and `WCT`) -/

/-- Normalized `ℓ₁` integrated-mass observable `m(x) = n⁻¹ ∑_{k=1}^n |x_k|` on `StateSpace n`. -/
noncomputable def integratedMass {n : ℕ} (x : StateSpace n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, |x k|

theorem integratedMass_def {n : ℕ} (x : StateSpace n) :
    integratedMass x = (n : ℝ)⁻¹ * ∑ k : Fin n, |x k| := by rfl

/-- Time-averaged Wasserstein-2 mismatch of integrated mass
`WIM = T⁻¹ ∑_{t=1}^T W₂(m_# ρ̂_t, m_# ρ̃_t)`. -/
noncomputable def wassersteinIntegratedMass {T n : ℕ}
    (hatRho tildeRho : Fin T → Measure (StateSpace n)) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T,
    wasserstein2Dist ((hatRho t).map integratedMass) ((tildeRho t).map integratedMass)

theorem wassersteinIntegratedMass_def {T n : ℕ}
    (hatRho tildeRho : Fin T → Measure (StateSpace n)) :
    wassersteinIntegratedMass hatRho tildeRho =
      (T : ℝ)⁻¹ * ∑ t : Fin T,
        wasserstein2Dist ((hatRho t).map integratedMass) ((tildeRho t).map integratedMass) := by rfl

/-- Earliest discrete arrival/crossing time `τ(u) = min {t ∈ Fin T | ∃ k ∈ B, u(t, k) > c}` (cast
to `ℝ`, returning horizon `T` when the threshold `c` is never exceeded on `B`). -/
noncomputable def crossingTime {T n : ℕ} (B : Finset (Fin n)) (c : ℝ)
    (u : Fin T → StateSpace n) : ℝ :=
  let crossed := Finset.univ.filter fun t : Fin T ↦ ∃ k ∈ B, c < u t k
  if h : crossed.Nonempty then ((crossed.min' h).val : ℝ) else (T : ℝ)

theorem crossingTime_def {T n : ℕ} (B : Finset (Fin n)) (c : ℝ) (u : Fin T → StateSpace n) :
    crossingTime B c u =
      let crossed := Finset.univ.filter fun t : Fin T ↦ ∃ k ∈ B, c < u t k
      if h : crossed.Nonempty then ((crossed.min' h).val : ℝ) else (T : ℝ) := by
  classical
  rfl

/-- Wasserstein-2 crossing-time mismatch `WCT = W₂(τ_# ϱ̂, τ_# ϱ̃)` between trajectory path
measures. -/
noncomputable def wassersteinCrossingTime {T n : ℕ} (B : Finset (Fin n)) (c : ℝ)
    (hatPathLaw tildePathLaw : Measure (Fin T → StateSpace n)) : ℝ :=
  wasserstein2Dist (hatPathLaw.map (crossingTime B c)) (tildePathLaw.map (crossingTime B c))

theorem wassersteinCrossingTime_def {T n : ℕ} (B : Finset (Fin n)) (c : ℝ)
    (hatPathLaw tildePathLaw : Measure (Fin T → StateSpace n)) :
    wassersteinCrossingTime B c hatPathLaw tildePathLaw =
      wasserstein2Dist (hatPathLaw.map (crossingTime B c)) (tildePathLaw.map (crossingTime B c)) :=
  by rfl

end Papers.arxiv_2605_29194
