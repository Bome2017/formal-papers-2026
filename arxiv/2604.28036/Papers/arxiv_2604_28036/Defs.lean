module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Dymetman, "Exponential families from a
   single KL identity", arXiv:2604.28036 (v1), https://arxiv.org/abs/2604.28036v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Exponential Families from a Single KL Identity: Definitions and Basic Properties

This module establishes the foundational definitions and basic measure-theoretic and discrete
probability mass function APIs for natural exponential families on general measurable spaces and
finite or countable sample spaces.

## Main declarations

- `Papers.arxiv_2604_28036.partitionFn`: partition function
  $Z_\lambda = \int e^{\langle \lambda, \phi(y) \rangle}\, da(y)$.
- `Papers.arxiv_2604_28036.naturalParamSpace`: natural parameter space
  $\Lambda = \{\lambda : \int e^{\langle \lambda, \phi(y) \rangle}\, da(y) < \infty\}$.
- `Papers.arxiv_2604_28036.logPartitionFn`: log-partition function $A(\lambda) = \log Z_\lambda$.
- `Papers.arxiv_2604_28036.expFamilyMeasure`: exponential family member
  $p_\lambda = a.\mathrm{tilted}(\langle \lambda, \phi(\cdot) \rangle)$.
- `Papers.arxiv_2604_28036.momentVec`, `Papers.arxiv_2604_28036.expFamilyMoment`: expected
  sufficient statistic $\mu_q = \int \phi\, dq$ and $\mu_\lambda = \mu_{p_\lambda}$.
- `Papers.arxiv_2604_28036.momentSlice`, `Papers.arxiv_2604_28036.elbo`,
  `Papers.arxiv_2604_28036.logPartitionDual`, `Papers.arxiv_2604_28036.bregmanDiv`: moment slice
  $\mathcal{M}_\mu$, evidence lower bound $\mathrm{ELBO}(q, \lambda)$, Legendre dual $A^*(\mu)$,
  and Bregman divergence $B_F(x, y)$.
- `Papers.arxiv_2604_28036.discretePartitionFn`,
  `Papers.arxiv_2604_28036.discreteExpFamilyPMF`, `Papers.arxiv_2604_28036.discreteMomentVec`,
  `Papers.arxiv_2604_28036.discreteKLDiv`, `Papers.arxiv_2604_28036.shannonEntropy`: discrete
  probability mass function counterparts and bridge lemmas.

## Source correspondence

- `exponential_families_identity.tex` (`arXiv:2604.28036v1`):
  - Section 1 (Setup): `discretePartitionFn`, `naturalParamSpace`, `logPartitionFn`,
    `discreteExpFamilyPMF`, `discreteMomentVec`, `discreteKLDiv`.
  - Section 2: `shannonEntropy`.
  - Subsection 2.1 (Extension to general measurable spaces): `partitionFn`, `expFamilyMeasure`,
    `momentVec`, `expFamilyMoment`.
  - Section 3: `momentSlice`,
    `discreteMomentSlice`, `elbo`, `logPartitionDual`.
  - Section 4: `bregmanDiv`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2604_28036

section GeneralDefinitions

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}

/-- The partition function $Z_\lambda = \int_Y e^{\langle \lambda, \phi(y) \rangle}\, da(y)$
associated to a base measure $a$ and sufficient statistic $\phi : Y \to \mathbb{R}^d$. -/
noncomputable def partitionFn (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, Real.exp (inner ℝ lam (φ y)) ∂a

/-- Unfolding lemma for `partitionFn`. -/
lemma partitionFn_def (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) :
    partitionFn a φ lam = ∫ y, Real.exp (inner ℝ lam (φ y)) ∂a :=
  rfl

/-- The natural parameter space
$\Lambda = \{\lambda \in \mathbb{R}^d :
\int_Y e^{\langle \lambda, \phi(y) \rangle}\, da(y) < \infty\}$,
expressed via Bochner integrability of the positive measurable integrand
$y \mapsto e^{\langle \lambda, \phi(y) \rangle}$. -/
def naturalParamSpace (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {lam | Integrable (fun y ↦ Real.exp (inner ℝ lam (φ y))) a}

/-- Membership characterization for `naturalParamSpace`. -/
@[simp]
lemma mem_naturalParamSpace_iff {a : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)}
    {lam : EuclideanSpace ℝ (Fin d)} :
    lam ∈ naturalParamSpace a φ ↔ Integrable (fun y ↦ Real.exp (inner ℝ lam (φ y))) a :=
  Iff.rfl

/-- The log-partition function $A(\lambda) = \log Z_\lambda$. -/
noncomputable def logPartitionFn (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (partitionFn a φ lam)

/-- Unfolding lemma for `logPartitionFn`. -/
lemma logPartitionFn_def (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) :
    logPartitionFn a φ lam = Real.log (partitionFn a φ lam) :=
  rfl

/-- The exponential family member $p_\lambda$ with natural parameter $\lambda$, defined as the
exponential tilt $a.\mathrm{tilted}(y \mapsto \langle \lambda, \phi(y) \rangle)$. -/
noncomputable def expFamilyMeasure (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) : Measure Y :=
  a.tilted (fun y ↦ inner ℝ lam (φ y))

/-- Unfolding lemma for `expFamilyMeasure`. -/
lemma expFamilyMeasure_def (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) :
    expFamilyMeasure a φ lam = a.tilted (fun y ↦ inner ℝ lam (φ y)) :=
  rfl

/-- The moment vector $\mu_q = \int_Y \phi(y)\, dq(y) \in \mathbb{R}^d$ of a distribution $q$. -/
noncomputable def momentVec (φ : Y → EuclideanSpace ℝ (Fin d)) (q : Measure Y) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ y, φ y ∂q

/-- Unfolding lemma for `momentVec`. -/
lemma momentVec_def (φ : Y → EuclideanSpace ℝ (Fin d)) (q : Measure Y) :
    momentVec φ q = ∫ y, φ y ∂q :=
  rfl

/-- The mean parameter $\mu_\lambda = \mu_{p_\lambda}$ of the exponential family member
$p_\lambda$. -/
noncomputable def expFamilyMoment (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  momentVec φ (expFamilyMeasure a φ lam)

/-- Unfolding lemma for `expFamilyMoment`. -/
lemma expFamilyMoment_def (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) :
    expFamilyMoment a φ lam = momentVec φ (expFamilyMeasure a φ lam) :=
  rfl

/-- The moment slice $\mathcal{M}_\mu = \{q : \mathbb{E}_q[\phi] = \mu\}$ of probability
distributions whose sufficient statistic expectation equals $\mu$. -/
def momentSlice (φ : Y → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) :
    Set (Measure Y) :=
  {q | IsProbabilityMeasure q ∧ Integrable φ q ∧ momentVec φ q = μ}

/-- Membership characterization for `momentSlice`. -/
@[simp]
lemma mem_momentSlice_iff {φ : Y → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    {q : Measure Y} :
    q ∈ momentSlice φ μ ↔ IsProbabilityMeasure q ∧ Integrable φ q ∧ momentVec φ q = μ :=
  Iff.rfl

/-- The Evidence Lower Bound (ELBO) $\mathrm{ELBO}(q, \lambda) = \langle \lambda, \mu_q \rangle -
\mathrm{KL}(q \,\|\, a)$. -/
noncomputable def elbo (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d)) (q : Measure Y)
    (lam : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ lam (momentVec φ q) - (InformationTheory.klDiv q a).toReal

/-- Unfolding lemma for `elbo`. -/
lemma elbo_def (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d)) (q : Measure Y)
    (lam : EuclideanSpace ℝ (Fin d)) :
    elbo a φ q lam = inner ℝ lam (momentVec φ q) - (InformationTheory.klDiv q a).toReal :=
  rfl

/-- The Legendre--Fenchel dual $A^*(\mu) = \sup_{\lambda \in \Lambda} \{\langle \lambda, \mu \rangle
- A(\lambda)\}$ of the log-partition function $A$. -/
noncomputable def logPartitionDual (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun lam ↦ inner ℝ lam μ - logPartitionFn a φ lam) '' naturalParamSpace a φ)

/-- Unfolding lemma for `logPartitionDual`. -/
lemma logPartitionDual_def (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) :
    logPartitionDual a φ μ =
      sSup ((fun lam ↦ inner ℝ lam μ - logPartitionFn a φ lam) '' naturalParamSpace a φ) :=
  rfl

/-- The Bregman divergence $B_F(x, y) = F(x) - F(y) - \langle \nabla F(y), x - y \rangle$ of a
real-valued function $F$ on $\mathbb{R}^d$. -/
noncomputable def bregmanDiv (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F x - F y - inner ℝ (gradient F y) (x - y)

/-- Unfolding lemma for `bregmanDiv`. -/
lemma bregmanDiv_def (F : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    bregmanDiv F x y = F x - F y - inner ℝ (gradient F y) (x - y) :=
  rfl

end GeneralDefinitions

section BasicProperties

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}
variable {a : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)}

/-- At $\lambda = 0$, the partition function of a probability measure equals $1$. -/
@[simp]
theorem partitionFn_zero (a : Measure Y) [IsProbabilityMeasure a]
    (φ : Y → EuclideanSpace ℝ (Fin d)) :
    partitionFn a φ 0 = 1 := by
  simp [partitionFn_def]

/-- $0$ always lies in the natural parameter space $\Lambda$ of a finite measure. -/
theorem zero_mem_naturalParamSpace (a : Measure Y) [IsFiniteMeasure a]
    (φ : Y → EuclideanSpace ℝ (Fin d)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ naturalParamSpace a φ := by
  rw [mem_naturalParamSpace_iff]
  simp

/-- At $\lambda = 0$, the log-partition function of a probability measure equals $0$. -/
@[simp]
theorem logPartitionFn_zero (a : Measure Y) [IsProbabilityMeasure a]
    (φ : Y → EuclideanSpace ℝ (Fin d)) :
    logPartitionFn a φ 0 = 0 := by
  simp [logPartitionFn_def]

/-- For a nonzero measure $a$ and $\lambda \in \Lambda$, the partition function $Z_\lambda$ is
strictly positive. -/
theorem partitionFn_pos [NeZero a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ naturalParamSpace a φ) :
    0 < partitionFn a φ lam :=
  integral_exp_pos (mem_naturalParamSpace_iff.mp hlam)

/-- The natural parameter space $\Lambda$ is convex. -/
theorem convex_naturalParamSpace (a : Measure Y) (φ : Y → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (naturalParamSpace a φ) := by
  intro lam₁ hlam₁ lam₂ hlam₂ u v hu hv huv
  rw [mem_naturalParamSpace_iff] at hlam₁ hlam₂ ⊢
  refine Integrable.mono' (hlam₁.smul u |>.add (hlam₂.smul v)) ?_ ?_
  · have hmeas1 : AEMeasurable (fun y ↦ inner ℝ lam₁ (φ y)) a := by
      simpa [Real.log_exp] using hlam₁.aemeasurable.log
    have hmeas2 : AEMeasurable (fun y ↦ inner ℝ lam₂ (φ y)) a := by
      simpa [Real.log_exp] using hlam₂.aemeasurable.log
    exact ((hmeas1.const_mul u).add (hmeas2.const_mul v)).exp.aestronglyMeasurable.congr
      (ae_of_all _ fun y ↦ by
        simp only [Pi.add_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real])
  · filter_upwards with y
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real]
    have hconv := convexOn_exp.2 (Set.mem_univ (inner ℝ lam₁ (φ y)))
      (Set.mem_univ (inner ℝ lam₂ (φ y))) hu hv huv
    simpa only [smul_eq_mul] using hconv

/-- At $\lambda = 0$, the exponential family member of a probability measure equals the base
distribution $a$. -/
@[simp]
theorem expFamilyMeasure_zero (a : Measure Y) [IsProbabilityMeasure a]
    (φ : Y → EuclideanSpace ℝ (Fin d)) :
    expFamilyMeasure a φ 0 = a := by
  rw [expFamilyMeasure_def]
  have h0 : (fun y ↦ inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (φ y)) = 0 := by
    ext y; simp
  rw [h0, tilted_zero]

/-- For a nonzero base measure $a$ and $\lambda \in \Lambda$, $p_\lambda$ is a probability
measure. -/
theorem isProbabilityMeasure_expFamilyMeasure [NeZero a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ naturalParamSpace a φ) :
    IsProbabilityMeasure (expFamilyMeasure a φ lam) :=
  isProbabilityMeasure_tilted (mem_naturalParamSpace_iff.mp hlam)

/-- Every exponential family member $p_\lambda$ is absolutely continuous with respect to $a$. -/
theorem expFamilyMeasure_absolutelyContinuous_base (a : Measure Y)
    (φ : Y → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d)) :
    expFamilyMeasure a φ lam ≪ a :=
  tilted_absolutelyContinuous a _

/-- For $\lambda \in \Lambda$, the base measure $a$ is absolutely continuous with respect to
$p_\lambda$. -/
theorem base_absolutelyContinuous_expFamilyMeasure {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ naturalParamSpace a φ) :
    a ≪ expFamilyMeasure a φ lam :=
  absolutelyContinuous_tilted (mem_naturalParamSpace_iff.mp hlam)

/-- For $\lambda_1, \lambda_2 \in \Lambda$, $p_{\lambda_1}$ is absolutely continuous with respect
to $p_{\lambda_2}$. -/
theorem expFamilyMeasure_absolutelyContinuous (lam₁ : EuclideanSpace ℝ (Fin d))
    {lam₂ : EuclideanSpace ℝ (Fin d)} (hlam₂ : lam₂ ∈ naturalParamSpace a φ) :
    expFamilyMeasure a φ lam₁ ≪ expFamilyMeasure a φ lam₂ :=
  (expFamilyMeasure_absolutelyContinuous_base a φ lam₁).trans
    (base_absolutelyContinuous_expFamilyMeasure hlam₂)

/-- Tilting $p_{\lambda_1}$ by $\langle \lambda_2 - \lambda_1, \phi \rangle$ produces
$p_{\lambda_2}$. -/
theorem expFamilyMeasure_tilted_sub {lam₁ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (lam₂ : EuclideanSpace ℝ (Fin d)) :
    (expFamilyMeasure a φ lam₁).tilted (fun y ↦ inner ℝ (lam₂ - lam₁) (φ y)) =
      expFamilyMeasure a φ lam₂ := by
  rw [expFamilyMeasure_def, expFamilyMeasure_def,
    tilted_tilted (mem_naturalParamSpace_iff.mp hlam₁)]
  congr with y
  simp [inner_sub_left]

/-- A vector-valued function $\phi : Y \to \mathbb{R}^d$ is Bochner integrable with respect
to $q$ if and only if every coordinate function $y \mapsto \phi(y)_j$ is integrable with
respect to $q$. -/
theorem integrable_iff_forall_coord {q : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)} :
    Integrable φ q ↔ ∀ j : Fin d, Integrable (fun y ↦ φ y j) q := by
  constructor
  · intro hφ j
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hφ
  · intro hcoord
    have heq : φ = fun y ↦ ∑ j : Fin d, φ y j • EuclideanSpace.single j (1 : ℝ) := by
      ext y j
      simp [Pi.single_apply]
    rw [heq]
    suffices ∀ s : Finset (Fin d),
        Integrable (fun y ↦ ∑ j ∈ s, φ y j • EuclideanSpace.single j (1 : ℝ)) q from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hcoord a).smul_const _).add ih

/-- Coordinatewise evaluation of the moment vector $\mu_q$. -/
theorem momentVec_apply {q : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)}
    (hq : Integrable φ q) (j : Fin d) :
    momentVec φ q j = ∫ y, φ y j ∂q := by
  rw [momentVec_def]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hq).symm

/-- Inner product with the moment vector commutes with expectation. -/
theorem inner_momentVec {q : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)}
    (hq : Integrable φ q) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v (momentVec φ q) = ∫ y, inner ℝ v (φ y) ∂q := by
  rw [momentVec_def]
  exact ((innerSL ℝ v).integral_comp_comm hq).symm

end BasicProperties

section DiscreteDefinitions

variable {Y : Type*} {d : ℕ}

/-- The discrete partition function
$Z_\lambda = \sum_{y \in Y} a(y) e^{\langle \lambda, \phi(y) \rangle}$ for a probability mass
function $a$ on $Y$. -/
noncomputable def discretePartitionFn (a : PMF Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' y, (a y).toReal * Real.exp (inner ℝ lam (φ y))

/-- Unfolding lemma for `discretePartitionFn`. -/
lemma discretePartitionFn_def (a : PMF Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) :
    discretePartitionFn a φ lam = ∑' y, (a y).toReal * Real.exp (inner ℝ lam (φ y)) :=
  rfl

/-- The discrete moment vector $\mu_q = \sum_{y \in Y} q(y) \phi(y) \in \mathbb{R}^d$. -/
noncomputable def discreteMomentVec (φ : Y → EuclideanSpace ℝ (Fin d)) (q : PMF Y) :
    EuclideanSpace ℝ (Fin d) :=
  ∑' y, (q y).toReal • φ y

/-- Unfolding lemma for `discreteMomentVec`. -/
lemma discreteMomentVec_def (φ : Y → EuclideanSpace ℝ (Fin d)) (q : PMF Y) :
    discreteMomentVec φ q = ∑' y, (q y).toReal • φ y :=
  rfl

/-- Discrete Kullback--Leibler divergence $\mathrm{KL}(q \,\|\, p) \in \mathbb{R}_{\ge 0}^\infty$
between two probability mass functions on $Y$. -/
noncomputable def discreteKLDiv [MeasurableSpace Y] (q p : PMF Y) : ℝ≥0∞ :=
  InformationTheory.klDiv q.toMeasure p.toMeasure

/-- Unfolding lemma for `discreteKLDiv`. -/
lemma discreteKLDiv_def [MeasurableSpace Y] (q p : PMF Y) :
    discreteKLDiv q p = InformationTheory.klDiv q.toMeasure p.toMeasure :=
  rfl

/-- The discrete moment slice $\{q : \mathrm{PMF}\ Y \mid \mu_q = \mu\}$. -/
def discreteMomentSlice [MeasurableSpace Y] (φ : Y → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) : Set (PMF Y) :=
  {q | Integrable φ q.toMeasure ∧ discreteMomentVec φ q = μ}

/-- Membership characterization for `discreteMomentSlice`. -/
@[simp]
lemma mem_discreteMomentSlice_iff [MeasurableSpace Y] {φ : Y → EuclideanSpace ℝ (Fin d)}
    {μ : EuclideanSpace ℝ (Fin d)} {q : PMF Y} :
    q ∈ discreteMomentSlice φ μ ↔ Integrable φ q.toMeasure ∧ discreteMomentVec φ q = μ :=
  Iff.rfl

/-- Shannon entropy $H(q) = -\sum_{y \in Y} q(y) \log q(y)$ of a probability mass function on a
finite type. -/
noncomputable def shannonEntropy [Fintype Y] (q : PMF Y) : ℝ :=
  -∑ y : Y, (q y).toReal * Real.log (q y).toReal

/-- Unfolding lemma for `shannonEntropy`. -/
lemma shannonEntropy_def [Fintype Y] (q : PMF Y) :
    shannonEntropy q = -∑ y : Y, (q y).toReal * Real.log (q y).toReal :=
  rfl

/-- The measure-theoretic partition function with respect to `a.toMeasure` coincides with
`discretePartitionFn`. -/
theorem partitionFn_toMeasure [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (a : PMF Y) (φ : Y → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d)) :
    partitionFn a.toMeasure φ lam = discretePartitionFn a φ lam := by
  by_cases hint : Integrable (fun y ↦ Real.exp (inner ℝ lam (φ y))) a.toMeasure
  · rw [partitionFn_def, discretePartitionFn_def, integral_countable hint]
    refine tsum_congr fun y ↦ ?_
    rw [measureReal_def, PMF.toMeasure_apply_singleton a y (measurableSet_singleton y),
      smul_eq_mul, mul_comm]
  · rw [partitionFn_def, integral_undef hint, discretePartitionFn_def, tsum_eq_zero_of_not_summable]
    intro hsum
    apply hint
    refine ⟨Measurable.aestronglyMeasurable Measurable.of_discrete, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable']
    let f : Y → ℝ≥0 := fun y ↦ ⟨Real.exp (inner ℝ lam (φ y)) * (a y).toReal,
      mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg⟩
    have hf_sum : Summable f := by
      rw [← NNReal.summable_coe]
      exact hsum.congr fun y ↦ mul_comm _ _
    have hlt : (∑' y, (f y : ℝ≥0∞)) < ⊤ :=
      (ENNReal.tsum_coe_ne_top_iff_summable.mpr hf_sum).lt_top
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    refine tsum_congr fun y ↦ ?_
    rw [PMF.toMeasure_apply_singleton a y (measurableSet_singleton y),
      Real.eNorm_of_nonneg (Real.exp_nonneg _),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top a y),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_coe_nnreal (p := f y)

/-- When $Y$ is finite, the natural parameter space is all of $\mathbb{R}^d$. -/
theorem naturalParamSpace_eq_univ_of_finite [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (a : PMF Y) (φ : Y → EuclideanSpace ℝ (Fin d)) :
    naturalParamSpace a.toMeasure φ = Set.univ := by
  ext lam
  simp [Integrable.of_finite]

/-- The measure-theoretic moment vector with respect to `q.toMeasure` coincides with
`discreteMomentVec` whenever $\phi$ is integrable. -/
theorem momentVec_toMeasure [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {q : PMF Y} {φ : Y → EuclideanSpace ℝ (Fin d)} (hq : Integrable φ q.toMeasure) :
    momentVec φ q.toMeasure = discreteMomentVec φ q := by
  rw [momentVec_def, discreteMomentVec_def, integral_countable hq]
  refine tsum_congr fun y ↦ ?_
  rw [measureReal_def, PMF.toMeasure_apply_singleton q y (measurableSet_singleton y)]

/-- The discrete exponential family member $p_\lambda$ as a `PMF Y` on a countable space $Y$,
defined via `(expFamilyMeasure a.toMeasure φ lam).toPMF`. -/
noncomputable def discreteExpFamilyPMF [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (a : PMF Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) (hlam : lam ∈ naturalParamSpace a.toMeasure φ) : PMF Y :=
  let : IsProbabilityMeasure (expFamilyMeasure a.toMeasure φ lam) :=
    isProbabilityMeasure_expFamilyMeasure hlam
  (expFamilyMeasure a.toMeasure φ lam).toPMF

/-- Converting `discreteExpFamilyPMF` back to a measure yields `expFamilyMeasure`. -/
@[simp]
theorem toMeasure_discreteExpFamilyPMF [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (a : PMF Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) (hlam : lam ∈ naturalParamSpace a.toMeasure φ) :
    (discreteExpFamilyPMF a φ lam hlam).toMeasure = expFamilyMeasure a.toMeasure φ lam := by
  dsimp only [discreteExpFamilyPMF]
  let : IsProbabilityMeasure (expFamilyMeasure a.toMeasure φ lam) :=
    isProbabilityMeasure_expFamilyMeasure hlam
  exact Measure.toPMF_toMeasure _

/-- Pointwise mass formula $p_\lambda(y) = a(y) e^{\langle \lambda, \phi(y) \rangle} / Z_\lambda$
for `discreteExpFamilyPMF`. -/
theorem discreteExpFamilyPMF_apply [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (a : PMF Y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d)) (hlam : lam ∈ naturalParamSpace a.toMeasure φ) (y : Y) :
    (discreteExpFamilyPMF a φ lam hlam y).toReal =
      (a y).toReal * Real.exp (inner ℝ lam (φ y)) / discretePartitionFn a φ lam := by
  have hmeas : (discreteExpFamilyPMF a φ lam hlam).toMeasure {y} =
      expFamilyMeasure a.toMeasure φ lam {y} := by
    rw [toMeasure_discreteExpFamilyPMF]
  rw [PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y), expFamilyMeasure_def,
    tilted_apply_eq_ofReal_integral' _ (measurableSet_singleton y),
    integral_singleton, measureReal_def,
    PMF.toMeasure_apply_singleton a y (measurableSet_singleton y),
    smul_eq_mul, ← partitionFn_def, partitionFn_toMeasure] at hmeas
  have hden_pos : 0 < discretePartitionFn a φ lam := by
    rw [← partitionFn_toMeasure]
    exact partitionFn_pos hlam
  have hquot_nonneg : 0 ≤ (a y).toReal * (Real.exp (inner ℝ lam (φ y)) /
      discretePartitionFn a φ lam) :=
    mul_nonneg ENNReal.toReal_nonneg (div_nonneg (Real.exp_nonneg _) hden_pos.le)
  have htoReal := congrArg ENNReal.toReal hmeas
  rw [ENNReal.toReal_ofReal hquot_nonneg, mul_div_assoc'] at htoReal
  exact htoReal

/-- When the base distribution $a$ is strictly positive on $Y$, every member $p_\lambda$ of the
discrete exponential family is strictly positive on $Y$. -/
theorem discreteExpFamilyPMF_pos [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {a : PMF Y} (ha : ∀ y, 0 < a y)
    (φ : Y → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d))
    (hlam : lam ∈ naturalParamSpace a.toMeasure φ) (y : Y) :
    0 < discreteExpFamilyPMF a φ lam hlam y := by
  have hpos_real : 0 < (discreteExpFamilyPMF a φ lam hlam y).toReal := by
    rw [discreteExpFamilyPMF_apply]
    have hay : 0 < (a y).toReal := ENNReal.toReal_pos (ha y).ne' (PMF.apply_ne_top a y)
    have hden : 0 < discretePartitionFn a φ lam := by
      rw [← partitionFn_toMeasure]
      exact partitionFn_pos hlam
    exact div_pos (mul_pos hay (Real.exp_pos _)) hden
  exact (ENNReal.toReal_pos_iff.mp hpos_real).1

end DiscreteDefinitions

end Papers.arxiv_2604_28036
