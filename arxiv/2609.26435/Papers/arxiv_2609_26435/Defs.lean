module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Geissler, Shreya Jha, Ricardo
   Baptista, Benjamin Peherstorfer, "One-Step Generative Surrogate Models via Block-Triangular
   Joint Drifting", arXiv:2609.26435 (v1), https://arxiv.org/abs/2609.26435v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.LinearDerivative.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.SinkhornDivergence

import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic

/-!
# Core Definitions and API for Block-Triangular Joint Drifting

Core spaces, block projections, Markov transition joint laws, block-triangular parametrizations,
quadratic Sinkhorn divergences, directional first variations in 2-Wasserstein space, and the
projected drifting field for `arXiv:2609.26435v1`.

## Main declarations

- `Papers.arxiv_2609_26435.State`, `Papers.arxiv_2609_26435.Joint`,
  `Papers.arxiv_2609_26435.firstBlockProj`, `Papers.arxiv_2609_26435.secondBlockProj`,
  `Papers.arxiv_2609_26435.blockSecondProj`: `n`-dimensional Euclidean state space,
  `2n`-dimensional `L²` product joint space, coordinate projections, and orthogonal projection onto
  the second block.
- `Papers.arxiv_2609_26435.marginalLaw`, `Papers.arxiv_2609_26435.jointTargetLaw`: recursive
  time marginals and consecutive-state joint target laws of a discrete-time Markov kernel sequence.
- `Papers.arxiv_2609_26435.blockTriangularMap`, `Papers.arxiv_2609_26435.modelJointLaw`,
  `Papers.arxiv_2609_26435.IsConditionalGenerator`: block-triangular generator parametrization,
  induced model joint law, and one-step conditional sampling property.
- `Papers.arxiv_2609_26435.quadCost`, `Papers.arxiv_2609_26435.sinkhornDiv`,
  `Papers.arxiv_2609_26435.IsFirstVariationAt`,
  `Papers.arxiv_2609_26435.wassersteinFirstVariation`, `Papers.arxiv_2609_26435.driftField`,
  `Papers.arxiv_2609_26435.projectedDriftField`: Sinkhorn divergence with quadratic cost
  `‖x - y‖² / 2`, first variation in `P₂`, unprojected drifting field, and orthogonal second-block
  projected drifting field.

## Source correspondence

- `maintext.tex` (`arXiv:2609.26435v1`):
  - Section 2.1–2.2: `State`, `marginalLaw`, `jointTargetLaw`,
    `IsConditionalGenerator`.
  - Section 3.1–3.2: `Joint`,
    `blockTriangularMap`, `modelJointLaw`.
  - Section 3.3: `quadCost`, `sinkhornDiv`, `wassersteinFirstVariation`,
    `driftField`, `projectedDriftField`, `blockSecondProj`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2609_26435

/-! ### State and joint Euclidean spaces -/

/-- `n`-dimensional Euclidean state space `ℝⁿ` with standard `L²` inner product. -/
abbrev State (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- `2n`-dimensional joint state space `ℝⁿ × ℝⁿ` equipped with the `L²` inner product. -/
abbrev Joint (n : ℕ) : Type := WithLp 2 (State n × State n)

/-- Coordinate projection `(y₁, y₂) ↦ y₁` onto the first block as a continuous linear map. -/
def firstBlockProj (n : ℕ) : Joint n →L[ℝ] State n :=
  WithLp.fstL 2 ℝ (State n) (State n)

/-- Coordinate projection `(y₁, y₂) ↦ y₂` onto the second block as a continuous linear map. -/
def secondBlockProj (n : ℕ) : Joint n →L[ℝ] State n :=
  WithLp.sndL 2 ℝ (State n) (State n)

/-- Orthogonal projection `P (y₁, y₂) = (0, y₂)` onto the second block in `Joint n`. -/
def blockSecondProj (n : ℕ) : Joint n →L[ℝ] Joint n where
  toFun y := WithLp.toLp 2 (0, (WithLp.ofLp y).2)
  map_add' x y := by
    apply (WithLp.equiv 2 (State n × State n)).injective
    simp
  map_smul' c x := by
    apply (WithLp.equiv 2 (State n × State n)).injective
    simp
  cont := (@WithLp.prod_continuous_toLp 2 (State n) (State n) _ _).comp
    (continuous_const.prodMk (@WithLp.continuous_snd 2 (State n) (State n) _ _))

/-- Definitional characterization of `firstBlockProj`. -/
theorem firstBlockProj_def (n : ℕ) :
    firstBlockProj n = WithLp.fstL 2 ℝ (State n) (State n) := (rfl)

/-- Definitional characterization of `secondBlockProj`. -/
theorem secondBlockProj_def (n : ℕ) :
    secondBlockProj n = WithLp.sndL 2 ℝ (State n) (State n) := (rfl)

/-- Definitional characterization of `blockSecondProj`. -/
theorem blockSecondProj_def (n : ℕ) (y : Joint n) :
    blockSecondProj n y = WithLp.toLp 2 (0, (WithLp.ofLp y).2) := (rfl)

theorem firstBlockProj_toLp (n : ℕ) (x y : State n) :
    firstBlockProj n (WithLp.toLp 2 (x, y)) = x := (rfl)

@[simp]
theorem firstBlockProj_apply (n : ℕ) (z : Joint n) :
    firstBlockProj n z = (WithLp.ofLp z).1 := (rfl)

theorem secondBlockProj_toLp (n : ℕ) (x y : State n) :
    secondBlockProj n (WithLp.toLp 2 (x, y)) = y := (rfl)

@[simp]
theorem secondBlockProj_apply (n : ℕ) (z : Joint n) :
    secondBlockProj n z = (WithLp.ofLp z).2 := (rfl)

@[simp]
theorem blockSecondProj_toLp (n : ℕ) (x y : State n) :
    blockSecondProj n (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (0, y) := (rfl)

@[simp]
theorem ofLp_blockSecondProj (n : ℕ) (y : Joint n) :
    WithLp.ofLp (blockSecondProj n y) = (0, (WithLp.ofLp y).2) := (rfl)

theorem firstBlockProj_blockSecondProj (n : ℕ) (y : Joint n) :
    firstBlockProj n (blockSecondProj n y) = 0 := (rfl)

theorem secondBlockProj_blockSecondProj (n : ℕ) (y : Joint n) :
    secondBlockProj n (blockSecondProj n y) = secondBlockProj n y := (rfl)

@[simp]
theorem blockSecondProj_idem (n : ℕ) (y : Joint n) :
    blockSecondProj n (blockSecondProj n y) = blockSecondProj n y := (rfl)

/-- Squared Euclidean norm on `Joint n` splits orthogonally into the sum of block norms squared. -/
theorem norm_joint_sq (n : ℕ) (y : Joint n) :
    ‖y‖ ^ 2 = ‖(WithLp.ofLp y).1‖ ^ 2 + ‖(WithLp.ofLp y).2‖ ^ 2 := by
  simpa only [← real_inner_self_eq_norm_sq] using WithLp.prod_inner_apply y y

/-- Squared norm of a `WithLp.toLp 2 (x, y)` pair in `Joint n`. -/
@[simp]
theorem norm_toLp_joint_sq (n : ℕ) (x y : State n) :
    ‖WithLp.toLp 2 (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
  norm_joint_sq n (WithLp.toLp 2 (x, y))

/-- Norm of `blockSecondProj n y` equals the norm of the second block. -/
@[simp]
theorem norm_blockSecondProj (n : ℕ) (y : Joint n) :
    ‖blockSecondProj n y‖ = ‖secondBlockProj n y‖ := by
  have hsq : ‖blockSecondProj n y‖ ^ 2 = ‖secondBlockProj n y‖ ^ 2 := by
    simp [blockSecondProj_def]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Norm nonexpansiveness of the second-block projection: `‖P y‖ ≤ ‖y‖`. -/
theorem norm_blockSecondProj_le (n : ℕ) (y : Joint n) :
    ‖blockSecondProj n y‖ ≤ ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_blockSecondProj, norm_joint_sq, secondBlockProj_apply]
  exact le_add_of_nonneg_left (sq_nonneg ‖(WithLp.ofLp y).1‖)

/-- The operator `blockSecondProj n` is self-adjoint (symmetric) on `Joint n`. -/
theorem isSelfAdjoint_blockSecondProj (n : ℕ) :
    IsSelfAdjoint (blockSecondProj n : Joint n →L[ℝ] Joint n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp [WithLp.prod_inner_apply, blockSecondProj_def]

/-- `blockSecondProj n` is idempotent as a continuous linear operator. -/
theorem blockSecondProj_comp_self (n : ℕ) :
    (blockSecondProj n).comp (blockSecondProj n) = blockSecondProj n := by
  ext y : 1
  exact blockSecondProj_idem n y

/-- `blockSecondProj n` is `1`-Lipschitz. -/
theorem lipschitzWith_blockSecondProj (n : ℕ) : LipschitzWith 1 (blockSecondProj n) := by
  intro x y
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ← ContinuousLinearMap.map_sub]
  exact ENNReal.ofReal_le_ofReal (norm_blockSecondProj_le n (x - y))

/-- Measurability of `firstBlockProj n`. -/
theorem measurable_firstBlockProj (n : ℕ) : Measurable (firstBlockProj n) :=
  (firstBlockProj n).continuous.measurable

/-- Measurability of `secondBlockProj n`. -/
theorem measurable_secondBlockProj (n : ℕ) : Measurable (secondBlockProj n) :=
  (secondBlockProj n).continuous.measurable

/-- Measurability of `blockSecondProj n`. -/
theorem measurable_blockSecondProj (n : ℕ) : Measurable (blockSecondProj n) :=
  (blockSecondProj n).continuous.measurable

/-! ### Discrete-time Markov transition laws and block-triangular models -/

/-- Recursive time marginals `μₜ` defined by `μ₀` and `μₜ₊₁ = pₜ ∘ₘ μₜ`. -/
def marginalLaw {n : ℕ} (μ₀ : Measure (State n))
    (p : ℕ → Kernel (State n) (State n)) : ℕ → Measure (State n)
  | 0 => μ₀
  | t + 1 => p t ∘ₘ marginalLaw μ₀ p t

@[simp]
theorem marginalLaw_zero {n : ℕ} (μ₀ : Measure (State n))
    (p : ℕ → Kernel (State n) (State n)) : marginalLaw μ₀ p 0 = μ₀ := (rfl)

@[simp]
theorem marginalLaw_succ {n : ℕ} (μ₀ : Measure (State n))
    (p : ℕ → Kernel (State n) (State n)) (t : ℕ) :
    marginalLaw μ₀ p (t + 1) = p t ∘ₘ marginalLaw μ₀ p t := (rfl)

/-- Probability measure instance on `marginalLaw μ₀ p t` when `μ₀` is a probability measure and
each `p t` is a Markov kernel. -/
instance instIsProbabilityMeasureMarginalLaw {n : ℕ} (μ₀ : Measure (State n))
    [IsProbabilityMeasure μ₀] (p : ℕ → Kernel (State n) (State n))
    [∀ t, IsMarkovKernel (p t)] (t : ℕ) :
    IsProbabilityMeasure (marginalLaw μ₀ p t) := by
  induction t with
  | zero => simpa only [marginalLaw_zero]
  | succ t ih => rw [marginalLaw_succ]; infer_instance

/-- Joint law `pₜ(X(t), X(t+1)) = μₜ ⊗ₘ pₜ` embedded in `Joint n`. -/
def jointTargetLaw {n : ℕ} (μ₀ : Measure (State n))
    (p : ℕ → Kernel (State n) (State n)) (t : ℕ) : Measure (Joint n) :=
  (marginalLaw μ₀ p t ⊗ₘ p t).map (WithLp.toLp 2)

/-- Definitional characterization of `jointTargetLaw`. -/
theorem jointTargetLaw_def {n : ℕ} (μ₀ : Measure (State n))
    (p : ℕ → Kernel (State n) (State n)) (t : ℕ) :
    jointTargetLaw μ₀ p t = (marginalLaw μ₀ p t ⊗ₘ p t).map (WithLp.toLp 2) := (rfl)

/-- Probability measure instance on `jointTargetLaw μ₀ p t`. -/
instance instIsProbabilityMeasureJointTargetLaw {n : ℕ} (μ₀ : Measure (State n))
    [IsProbabilityMeasure μ₀] (p : ℕ → Kernel (State n) (State n))
    [∀ t, IsMarkovKernel (p t)] (t : ℕ) :
    IsProbabilityMeasure (jointTargetLaw μ₀ p t) := by
  rw [jointTargetLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.aemeasurable (@WithLp.measurable_toLp 2 (State n × State n) _))).2 inferInstance

/-- Trajectory observation pair `(Xᵢ(t), Xᵢ(t+1))` in `Joint n`. -/
def dataPair {n N T : ℕ} (X : Fin N → Fin (T + 1) → State n) (i : Fin N) (t : Fin T) :
    Joint n :=
  WithLp.toLp 2 (X i t.castSucc, X i t.succ)

/-- Definitional characterization of `dataPair`. -/
theorem dataPair_def {n N T : ℕ} (X : Fin N → Fin (T + 1) → State n)
    (i : Fin N) (t : Fin T) :
    dataPair X i t = WithLp.toLp 2 (X i t.castSucc, X i t.succ) := (rfl)

theorem firstBlockProj_dataPair {n N T : ℕ} (X : Fin N → Fin (T + 1) → State n)
    (i : Fin N) (t : Fin T) :
    firstBlockProj n (dataPair X i t) = X i t.castSucc := (rfl)

theorem secondBlockProj_dataPair {n N T : ℕ} (X : Fin N → Fin (T + 1) → State n)
    (i : Fin N) (t : Fin T) :
    secondBlockProj n (dataPair X i t) = X i t.succ := (rfl)

/-- Block-triangular joint map `f(x, z, t) = (x, g(x, z, t))` in `Joint n`. -/
def blockTriangularMap {Z : Type*} {n : ℕ} (g : State n → Z → ℕ → State n)
    (x : State n) (z : Z) (t : ℕ) : Joint n :=
  WithLp.toLp 2 (x, g x z t)

/-- Definitional characterization of `blockTriangularMap`. -/
theorem blockTriangularMap_def {Z : Type*} {n : ℕ} (g : State n → Z → ℕ → State n)
    (x : State n) (z : Z) (t : ℕ) :
    blockTriangularMap g x z t = WithLp.toLp 2 (x, g x z t) := (rfl)

theorem firstBlockProj_blockTriangularMap {Z : Type*} {n : ℕ}
    (g : State n → Z → ℕ → State n) (x : State n) (z : Z) (t : ℕ) :
    firstBlockProj n (blockTriangularMap g x z t) = x := (rfl)

theorem secondBlockProj_blockTriangularMap {Z : Type*} {n : ℕ}
    (g : State n → Z → ℕ → State n) (x : State n) (z : Z) (t : ℕ) :
    secondBlockProj n (blockTriangularMap g x z t) = g x z t := (rfl)

@[simp]
theorem ofLp_blockTriangularMap {Z : Type*} {n : ℕ}
    (g : State n → Z → ℕ → State n) (x : State n) (z : Z) (t : ℕ) :
    WithLp.ofLp (blockTriangularMap g x z t) = (x, g x z t) := (rfl)

/-- Induced joint model distribution `q(t) = f(·, ·, t)♯(μ × π)` on `Joint n`. -/
def modelJointLaw {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z)
    (f : State n → Z → ℕ → Joint n) (t : ℕ) : Measure (Joint n) :=
  (μ.prod π).map fun q ↦ f q.1 q.2 t

/-- Definitional characterization of `modelJointLaw`. -/
theorem modelJointLaw_def {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z)
    (f : State n → Z → ℕ → Joint n) (t : ℕ) :
    modelJointLaw μ π f t = (μ.prod π).map fun q ↦ f q.1 q.2 t := (rfl)

/-- One-step conditional sampling property: `g(x, ·, t)♯ π = pₜ(· | x)` for `μ`-a.e. `x`. -/
def IsConditionalGenerator {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (π : Measure Z) (p : Kernel (State n) (State n)) (μ : Measure (State n))
    (g : State n → Z → ℕ → State n) (t : ℕ) : Prop :=
  ∀ᵐ x ∂μ, π.map (fun z ↦ g x z t) = p x

/-- Definitional characterization of `IsConditionalGenerator`. -/
theorem isConditionalGenerator_def {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (π : Measure Z) (p : Kernel (State n) (State n)) (μ : Measure (State n))
    (g : State n → Z → ℕ → State n) (t : ℕ) :
    IsConditionalGenerator π p μ g t =
      (∀ᵐ x ∂μ, π.map (fun z ↦ g x z t) = p x) := (rfl)

@[simp]
theorem isConditionalGenerator_iff {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (π : Measure Z) (p : Kernel (State n) (State n)) (μ : Measure (State n))
    (g : State n → Z → ℕ → State n) (t : ℕ) :
    IsConditionalGenerator π p μ g t ↔
      ∀ᵐ x ∂μ, π.map (fun z ↦ g x z t) = p x := Iff.rfl

/-! ### Sinkhorn divergence, first variation, and drifting field -/

/-- Underlying `Measure E` of an element of `TauCeti.WassersteinSpace 2 E`. -/
def measureOf {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : TauCeti.WassersteinSpace 2 E) : Measure E :=
  ((μ : ProbabilityMeasure E) : Measure E)

/-- Definitional characterization of `measureOf`. -/
theorem measureOf_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : TauCeti.WassersteinSpace 2 E) :
    measureOf μ = ((μ : ProbabilityMeasure E) : Measure E) := (rfl)

instance instIsProbabilityMeasureMeasureOf {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : TauCeti.WassersteinSpace 2 E) :
    IsProbabilityMeasure (measureOf μ) :=
  (μ : ProbabilityMeasure E).prop

@[simp]
theorem measureOf_inj {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ ν : TauCeti.WassersteinSpace 2 E} : measureOf μ = measureOf ν ↔ μ = ν :=
  ⟨fun h ↦ TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective h),
    fun h ↦ h ▸ rfl⟩

/-- Dirac measure `δ_x` packaged in `TauCeti.WassersteinSpace 2 E`. -/
def diracWasserstein {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (x : E) : TauCeti.WassersteinSpace 2 E :=
  TauCeti.WassersteinSpace.mk (diracProba x) (by
    have hcoe : ((diracProba x : ProbabilityMeasure E) : Measure E) = Measure.dirac x := by
      ext s hs
      rw [diracProba_toMeasure_apply' x hs, Measure.dirac_apply' x hs]
    simpa only [hcoe] using TauCeti.hasFiniteMoment_dirac 2 x)

/-- Underlying `ProbabilityMeasure` of `diracWasserstein x`. -/
@[simp]
theorem diracWasserstein_toProbabilityMeasure {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (x : E) :
    (diracWasserstein x : ProbabilityMeasure E) = diracProba x := by
  rw [diracWasserstein, TauCeti.WassersteinSpace.coe_mk]

@[simp]
theorem measureOf_diracWasserstein {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (x : E) : measureOf (diracWasserstein x) = Measure.dirac x := by
  rw [measureOf_def, diracWasserstein_toProbabilityMeasure]
  ext s hs
  rw [diracProba_toMeasure_apply' x hs, Measure.dirac_apply' x hs]

/-- Quadratic transport cost `c(x, y) = ‖x - y‖² / 2` in `ℝ≥0∞`. -/
def quadCost (E : Type*) [NormedAddCommGroup E] : E × E → ℝ≥0∞ :=
  fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)

/-- Definitional characterization of `quadCost`. -/
theorem quadCost_def (E : Type*) [NormedAddCommGroup E] (z : E × E) :
    quadCost E z = ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := (rfl)

@[simp]
theorem quadCost_apply (E : Type*) [NormedAddCommGroup E] (x y : E) :
    quadCost E (x, y) = ENNReal.ofReal (‖x - y‖ ^ 2 / 2) := (rfl)

theorem quadCost_self (E : Type*) [NormedAddCommGroup E] (x : E) :
    quadCost E (x, x) = 0 := by
  simp [quadCost]

@[simp]
theorem quadCost_comp_swap (E : Type*) [NormedAddCommGroup E] :
    quadCost E ∘ Prod.swap = quadCost E := by
  ext ⟨x, y⟩
  simp [quadCost, norm_sub_rev]

/-- Continuity of the quadratic transport cost `quadCost E`. -/
theorem continuous_quadCost (E : Type*) [NormedAddCommGroup E] :
    Continuous (quadCost E) :=
  TauCeti.continuous_ofReal_norm_sub_sq_div_two

/-- Borel measurability of the quadratic transport cost `quadCost E`. -/
theorem measurable_quadCost (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] :
    Measurable (quadCost E) :=
  (continuous_quadCost E).measurable

/-- Finiteness of `quadCost E` at every pair. -/
theorem quadCost_ne_top (E : Type*) [NormedAddCommGroup E] (z : E × E) :
    quadCost E z ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Sinkhorn divergence `S_ε(μ, ν)` for the quadratic cost `‖x - y‖² / 2`. At `ε = 0`, this
specializes to `W₂²(μ, ν) / 2`. -/
def sinkhornDiv {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ε : ℝ≥0) (μ ν : Measure E) : ℝ :=
  TauCeti.sinkhornDivergence (quadCost E) ε μ ν

/-- Definitional characterization of `sinkhornDiv`. -/
theorem sinkhornDiv_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ε : ℝ≥0) (μ ν : Measure E) :
    sinkhornDiv ε μ ν = TauCeti.sinkhornDivergence (quadCost E) ε μ ν := (rfl)

@[simp]
theorem sinkhornDiv_self {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ε : ℝ≥0) (μ : Measure E) :
    sinkhornDiv ε μ μ = 0 :=
  TauCeti.sinkhornDivergence_self (quadCost E) ε μ

/-- At `ε = 0`, `sinkhornDiv 0 (measureOf μ) (measureOf ν)` equals `dist μ ν ^ 2 / 2` on
`TauCeti.WassersteinSpace 2 E`. -/
@[simp]
theorem sinkhornDiv_zero_eq {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : TauCeti.WassersteinSpace 2 E) :
    sinkhornDiv 0 (measureOf μ) (measureOf ν) = dist μ ν ^ 2 / 2 := by
  have hcost : ∀ (ρ₁ ρ₂ : TauCeti.WassersteinSpace 2 E),
      (TauCeti.entropicTransportCost (quadCost E) 0 (measureOf ρ₁) (measureOf ρ₂)).toReal =
        dist ρ₁ ρ₂ ^ 2 / 2 := fun ρ₁ ρ₂ ↦ by
    rw [TauCeti.entropicTransportCost_zero]
    have h2 : TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        (measureOf ρ₁) (measureOf ρ₂) =
        (2 : ℝ≥0∞) * TauCeti.transportCost (quadCost E) (measureOf ρ₁) (measureOf ρ₂) := by
      have hfn : (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) =
          fun z ↦ (2 : ℝ≥0∞) * quadCost E z := by
        ext z
        exact TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two z
      rw [hfn]
      exact TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top
    have hW := TauCeti.wassersteinEDist_rpow_eq_transportCost (p := 2) measurable_edist
      two_ne_zero ENNReal.ofNat_ne_top (measureOf ρ₁) (measureOf ρ₂)
    simp only [ENNReal.toReal_ofNat] at hW
    have hdist : edist ρ₁ ρ₂ ^ (2 : ℝ) =
        TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
          (measureOf ρ₁) (measureOf ρ₂) := by
      simpa [TauCeti.WassersteinSpace.edist_def, measureOf_def] using hW
    rw [← hdist, edist_dist, ENNReal.rpow_two] at h2
    have htoReal := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htoReal
    linarith
  rw [sinkhornDiv_def, TauCeti.sinkhornDivergence_def, hcost μ ν, hcost μ μ, hcost ν ν]
  simp

/-- Predicate stating that `φ : E → ℝ` represents a directional first variation of `F` at `q`
along compactly supported perturbations in `TauCeti.WassersteinSpace 2 E`. -/
def IsFirstVariationAt {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (F : TauCeti.WassersteinSpace 2 E → ℝ) (q : TauCeti.WassersteinSpace 2 E)
    (φ : E → ℝ) : Prop :=
  ∀ ν : TauCeti.WassersteinSpace 2 E,
    IsCompact (measureOf ν).support →
      Integrable φ (measureOf ν) ∧ Integrable φ (measureOf q) ∧
      HasDerivWithinAt (fun s ↦ F (MeasureTheory.wassersteinConvexComb s q ν))
        (∫ y, φ y ∂measureOf ν - ∫ y, φ y ∂measureOf q) (Set.Icc (0 : ℝ) 1) 0

/-- Definitional characterization of `IsFirstVariationAt`. -/
theorem isFirstVariationAt_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (F : TauCeti.WassersteinSpace 2 E → ℝ) (q : TauCeti.WassersteinSpace 2 E)
    (φ : E → ℝ) :
    IsFirstVariationAt F q φ =
      (∀ ν : TauCeti.WassersteinSpace 2 E, IsCompact (measureOf ν).support →
        Integrable φ (measureOf ν) ∧ Integrable φ (measureOf q) ∧
        HasDerivWithinAt (fun s ↦ F (MeasureTheory.wassersteinConvexComb s q ν))
          (∫ y, φ y ∂measureOf ν - ∫ y, φ y ∂measureOf q) (Set.Icc (0 : ℝ) 1) 0) := (rfl)

/-- Canonical first variation `(δF / δq)(y)` normalized by Dirac directional derivatives
along `(1 - s)q + s δ_y` at `s = 0⁺`. -/
def wassersteinFirstVariation {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (F : TauCeti.WassersteinSpace 2 E → ℝ)
    (q : TauCeti.WassersteinSpace 2 E) (y : E) : ℝ :=
  derivWithin (fun s ↦ F (MeasureTheory.wassersteinConvexComb s q (diracWasserstein y)))
    (Set.Icc (0 : ℝ) 1) 0

/-- Definitional characterization of `wassersteinFirstVariation`. -/
theorem wassersteinFirstVariation_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (F : TauCeti.WassersteinSpace 2 E → ℝ)
    (q : TauCeti.WassersteinSpace 2 E) (y : E) :
    wassersteinFirstVariation F q y =
      derivWithin (fun s ↦ F (MeasureTheory.wassersteinConvexComb s q (diracWasserstein y)))
        (Set.Icc (0 : ℝ) 1) 0 := (rfl)

private theorem isCompact_support_dirac_of_t1 {E : Type*} [TopologicalSpace E] [T1Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (y : E) :
    IsCompact (Measure.dirac y).support := by
  have hsub : (Measure.dirac y).support ⊆ {y} := by
    refine Measure.support_subset_of_isClosed isClosed_singleton ?_
    rw [mem_ae_iff, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
    simp
  exact isCompact_singleton.of_isClosed_subset Measure.isClosed_support hsub

/-- Any first variation `φ` at `q` determines `wassersteinFirstVariation F q y` up to the
additive constant `∫ φ ∂q` for every `y : E`. -/
theorem wassersteinFirstVariation_eq_of_isFirstVariationAt {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {q : TauCeti.WassersteinSpace 2 E} {φ : E → ℝ} (hφ : IsFirstVariationAt F q φ) (y : E) :
    wassersteinFirstVariation F q y = φ y - ∫ z, φ z ∂measureOf q := by
  have hK : IsCompact (measureOf (diracWasserstein y)).support := by
    rw [measureOf_diracWasserstein]
    exact isCompact_support_dirac_of_t1 y
  obtain ⟨-, -, hd⟩ := hφ (diracWasserstein y) hK
  rw [measureOf_diracWasserstein, integral_dirac] at hd
  rw [wassersteinFirstVariation_def]
  exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.2 zero_le_one))

/-- Joint drifting field `V^ε_{p_t, q}(y) = -∇_y (δ S_ε(·, p_t) / δq)(y)`. -/
def driftField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (ε : ℝ≥0) (p_t q : TauCeti.WassersteinSpace 2 E) (y : E) : E :=
  - gradient (wassersteinFirstVariation
      (fun ρ ↦ sinkhornDiv ε (measureOf ρ) (measureOf p_t)) q) y

/-- Definitional characterization of `driftField`. -/
theorem driftField_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (ε : ℝ≥0) (p_t q : TauCeti.WassersteinSpace 2 E) (y : E) :
    driftField ε p_t q y =
      - gradient (wassersteinFirstVariation
          (fun ρ ↦ sinkhornDiv ε (measureOf ρ) (measureOf p_t)) q) y := (rfl)

/-- When `φ` is a first variation of `ρ ↦ S_ε(ρ, p_t)` at `q`, `driftField ε p_t q y = -∇ φ y`
for every `y : E`. -/
theorem driftField_eq_neg_gradient_of_isFirstVariationAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ε : ℝ≥0} {p_t q : TauCeti.WassersteinSpace 2 E} {φ : E → ℝ}
    (hφ : IsFirstVariationAt (fun ρ ↦ sinkhornDiv ε (measureOf ρ) (measureOf p_t)) q φ)
    (y : E) :
    driftField ε p_t q y = - gradient φ y := by
  have hfun : wassersteinFirstVariation
      (fun ρ ↦ sinkhornDiv ε (measureOf ρ) (measureOf p_t)) q =
      fun z ↦ φ z - ∫ w, φ w ∂measureOf q := by
    ext z
    exact wassersteinFirstVariation_eq_of_isFirstVariationAt hφ z
  rw [driftField_def, hfun]
  have hgrad : gradient (fun z ↦ φ z - ∫ w, φ w ∂measureOf q) y = gradient φ y := by
    simp_rw [sub_eq_add_neg]
    have hfrechet : fderiv ℝ (fun z ↦ φ z + -∫ w, φ w ∂measureOf q) y = fderiv ℝ φ y := by
      simp [fderiv_add_const]
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, toDual_gradient, hfrechet]
  rw [hgrad]

/-- Projected joint drifting field `P V^ε_{p_t, q}(y) = (0, V₂^ε(y))`. -/
def projectedDriftField {n : ℕ} (ε : ℝ≥0)
    (p_t q : TauCeti.WassersteinSpace 2 (Joint n)) (y : Joint n) : Joint n :=
  blockSecondProj n (driftField ε p_t q y)

/-- Definitional characterization of `projectedDriftField`. -/
theorem projectedDriftField_def {n : ℕ} (ε : ℝ≥0)
    (p_t q : TauCeti.WassersteinSpace 2 (Joint n)) (y : Joint n) :
    projectedDriftField ε p_t q y = blockSecondProj n (driftField ε p_t q y) := (rfl)

theorem firstBlockProj_projectedDriftField {n : ℕ} (ε : ℝ≥0)
    (p_t q : TauCeti.WassersteinSpace 2 (Joint n)) (y : Joint n) :
    firstBlockProj n (projectedDriftField ε p_t q y) = 0 := by
  rw [projectedDriftField_def, firstBlockProj_blockSecondProj]

theorem secondBlockProj_projectedDriftField {n : ℕ} (ε : ℝ≥0)
    (p_t q : TauCeti.WassersteinSpace 2 (Joint n)) (y : Joint n) :
    secondBlockProj n (projectedDriftField ε p_t q y) =
      secondBlockProj n (driftField ε p_t q y) := by
  rw [projectedDriftField_def, secondBlockProj_blockSecondProj]

end Papers.arxiv_2609_26435

end
