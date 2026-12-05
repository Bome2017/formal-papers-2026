module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Rick Manzanares, Jay-Anne Bulauan, "A
   Probabilistic Interpretation of the Ball Mapper Graph", arXiv:2608.11397 (v1),
   https://arxiv.org/abs/2608.11397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11397.CoverAndKernel
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Ball Mapper: Markov Kernel, Vertex Distribution, and Soft Overlap Matrix

Formalizes the finite Markov kernel formulation, pushforward vertex distribution $\nu$, soft
overlap matrix $Q = W^\top D_\mu W$, classical overlap-count comparison, and three-point worked
example from Sections 2.3 and 2.4 of Manzanares and Bulauan, *A Probabilistic Interpretation of the
Ball Mapper Graph* (`arXiv:2608.11397v1`).

## Main declarations

- **Finite Markov kernels and Mathlib kernel bridge** (Section 2.3):
  `FinMarkovKernel`, `FinMarkovKernel.toMathlibKernelOfMeasurable`,
  `FinMarkovKernel.toMathlibKernel`, `ballMapperIndexKernel`, `ballMapperCoverKernel`,
  `isMarkovKernel_ballMapperIndexKernel`, `isMarkovKernel_ballMapperCoverKernel`.
- **Empirical data distribution and pushforward vertex distribution** (Section 2.3):
  `empiricalMeasure`, `vertexDistribution`, `vertexWeight`, `sum_vertexWeight_eq_one`,
  `vertexWeight_uniform`, `vertexWeight_radial`, `coverBallVertexDistribution`,
  `toMeasure_bind_ballMapperIndexKernel`, `toMeasure_bind_ballMapperCoverKernel`.
- **Soft overlap matrix and classical overlap comparison** (Section 2.3):
  `softOverlapMatrix`, `softOverlapMatrix_eq_transpose_mul_diagonal_mul`,
  `softOverlapMatrix_symm`, `softOverlapMatrix_transpose`, `softOverlapMatrix_isHermitian`,
  `softOverlapMatrix_nonneg`, `softOverlapMatrix_le_one`, `softOverlapMatrix_posSemidef`,
  `sum_softOverlapMatrix_row`, `sum_softOverlapMatrix_col`, `sum_softOverlapMatrix_eq_one`,
  `softOverlapMatrix_diag_le_vertexWeight`, `softOverlapProbMeasure`,
  `coverBallSoftOverlapMatrix`, `classicalOverlapCount`,
  `softOverlapMatrix_eq_zero_of_classicalOverlapCount_eq_zero`,
  `classicalOverlapCount_pos_of_softOverlapMatrix_pos`.
- **Minimal three-point worked example** (Section 2.4):
  `sampleEmpiricalMeasure`, `sampleVertexDist`, `sampleSoftOverlap`,
  `sampleVertexDist_entries`, `sampleSoftOverlap_entries`, `sampleSoftOverlap_marginals`,
  `sampleSoftOverlap_total_sum`, `sample_classicalOverlapCount_zero_one`,
  `sampleSoftOverlap_zero_one_ne_classical`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2608.11397v1`):
- Section 2.3: finite Markov kernels (`FinMarkovKernel`) and Ball Mapper Markov kernels
  (`ballMapperIndexKernel`, `ballMapperCoverKernel`, `isMarkovKernel_ballMapperCoverKernel`);
  empirical measure (`empiricalMeasure`) and pushforward vertex distribution $\nu$
  (`vertexDistribution`, `vertexWeight`, `coverBallVertexDistribution`,
  `toMeasure_bind_ballMapperIndexKernel`); uniform and radial vertex weight formulas
  (`vertexWeight_uniform`, `vertexWeight_radial`); soft overlap matrix
  $Q = W^\top D_\mu W$ (`softOverlapMatrix`, `softOverlapMatrix_eq_transpose_mul_diagonal_mul`),
  symmetry, nonnegativity, positive semidefiniteness (`softOverlapMatrix_posSemidef`), marginal
  and unit-mass identities (`sum_softOverlapMatrix_row`, `sum_softOverlapMatrix_col`,
  `sum_softOverlapMatrix_eq_one`, `softOverlapProbMeasure`), and comparison with classical
  overlap counts (`classicalOverlapCount`,
  `softOverlapMatrix_eq_zero_of_classicalOverlapCount_eq_zero`,
  `classicalOverlapCount_pos_of_softOverlapMatrix_pos`).
- Section 2.4: minimal worked example on $X = \{0, 1, 2\}$ with landmarks $\{0, 2\}$ and
  $\varepsilon = 2$ (`sampleEmpiricalMeasure`, `sampleVertexDist`, `sampleSoftOverlap`,
  `sampleVertexDist_entries`, `sampleSoftOverlap_entries`, `sampleSoftOverlap_marginals`,
  `sampleSoftOverlap_total_sum`, `sample_classicalOverlapCount_zero_one`,
  `sampleSoftOverlap_zero_one_ne_classical`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2608_11397

/-! ### 1. Finite Markov Kernels and Mathlib Kernel Bridge -/

section MarkovKernels

/-- A finite Markov kernel from $A$ to a finite type $B$ assigns to each $a \in A$ a finite
probability measure $K(a, \cdot)$ on $B$. -/
@[ext]
structure FinMarkovKernel (A B : Type*) [Fintype B] where
  /-- Fiberwise finite probability measure on $B$ assigned to each point $a \in A$. -/
  fiber : A → FinProbMeasure B

/-- Function coercion from `FinMarkovKernel A B` to `A → Finset B → ℝ`. -/
instance instCoeFunFinMarkovKernel (A B : Type*) [Fintype B] :
    CoeFun (FinMarkovKernel A B) (fun _ ↦ A → Finset B → ℝ) :=
  ⟨fun K a E ↦ K.fiber a E⟩

namespace FinMarkovKernel

variable {A B : Type*} [Fintype B]

/-- Fiberwise coercion identity for `FinMarkovKernel`. -/
lemma apply_def (K : FinMarkovKernel A B) (a : A) : ⇑(K.fiber a) = K a := rfl

/-- Evaluation of a constructed `FinMarkovKernel` on $(a, E)$. -/
@[simp]
lemma coe_mk (f : A → FinProbMeasure B) (a : A) (E : Finset B) :
    (⟨f⟩ : FinMarkovKernel A B) a E = f a E := rfl

/-- Extensionality equivalence for `FinMarkovKernel` via subset evaluation. -/
lemma ext_apply_iff {K₁ K₂ : FinMarkovKernel A B} :
    K₁ = K₂ ↔ ∀ a : A, ∀ E : Finset B, K₁ a E = K₂ a E :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦
    FinMarkovKernel.ext <| funext fun a ↦ FinProbMeasure.ext_apply_iff.mpr (h a)⟩

/-- Two finite Markov kernels coincide iff they agree on all singletons. -/
theorem ext_singleton {K₁ K₂ : FinMarkovKernel A B} (h : ∀ a : A, ∀ b : B, K₁ a {b} = K₂ a {b}) :
    K₁ = K₂ :=
  FinMarkovKernel.ext <| funext fun a ↦ FinProbMeasure.ext_singleton (h a)

/-- Every subset probability $K(a, E)$ is nonnegative. -/
lemma nonneg (K : FinMarkovKernel A B) (a : A) (E : Finset B) : 0 ≤ K a E :=
  (K.fiber a).nonneg E

/-- Every fiber of a `FinMarkovKernel` assigns mass $1$ to `Finset.univ`. -/
lemma univ (K : FinMarkovKernel A B) (a : A) : K a Finset.univ = 1 :=
  (K.fiber a).univ

/-- Every fiber of a `FinMarkovKernel` assigns mass $0$ to `∅`. -/
lemma empty (K : FinMarkovKernel A B) (a : A) : K a ∅ = 0 :=
  (K.fiber a).empty

/-- Disjoint union additivity for a `FinMarkovKernel` in its second argument. -/
lemma disjUnion (K : FinMarkovKernel A B) (a : A) {E F : Finset B} (h : Disjoint E F) :
    K a (E.disjUnion F h) = K a E + K a F :=
  (K.fiber a).disjUnion h

/-- Monotonicity of a `FinMarkovKernel` in its second argument. -/
lemma mono (K : FinMarkovKernel A B) (a : A) {E F : Finset B} (h : E ⊆ F) : K a E ≤ K a F :=
  (K.fiber a).mono h

/-- Every subset probability $K(a, E)$ is at most $1$. -/
lemma le_one (K : FinMarkovKernel A B) (a : A) (E : Finset B) : K a E ≤ 1 :=
  (K.fiber a).le_one E

/-- Every subset probability $K(a, E)$ lies in $[0, 1]$. -/
lemma mem_Icc (K : FinMarkovKernel A B) (a : A) (E : Finset B) : K a E ∈ Set.Icc 0 1 :=
  (K.fiber a).mem_Icc E

/-- Every subset probability $K(a, E)$ equals the sum of singleton weights over $b \in E$. -/
theorem eq_sum_singleton (K : FinMarkovKernel A B) (a : A) (E : Finset B) :
    K a E = ∑ b ∈ E, K a {b} :=
  (K.fiber a).eq_sum_singleton E

/-- The singleton probabilities of $K(a, \cdot)$ sum to $1$ over $B$. -/
theorem sum_singleton_univ (K : FinMarkovKernel A B) (a : A) : ∑ b : B, K a {b} = 1 :=
  (K.fiber a).sum_singleton_univ

/-- Convert a measurable `FinMarkovKernel A B` into a Mathlib `ProbabilityTheory.Kernel A B`. -/
noncomputable def toMathlibKernelOfMeasurable [MeasurableSpace A] [MeasurableSpace B]
    (K : FinMarkovKernel A B) (hK : Measurable (fun a ↦ (K.fiber a).toMeasure)) :
    ProbabilityTheory.Kernel A B where
  toFun a := (K.fiber a).toMeasure
  measurable' := hK

/-- Unfolding formula for `FinMarkovKernel.toMathlibKernelOfMeasurable`. -/
lemma toMathlibKernelOfMeasurable_def [MeasurableSpace A] [MeasurableSpace B]
    (K : FinMarkovKernel A B) (hK : Measurable (fun a ↦ (K.fiber a).toMeasure)) :
    (K.toMathlibKernelOfMeasurable hK : A → MeasureTheory.Measure B) =
      fun a ↦ (K.fiber a).toMeasure := rfl

/-- Pointwise evaluation of `FinMarkovKernel.toMathlibKernelOfMeasurable`. -/
@[simp, grind =]
lemma toMathlibKernelOfMeasurable_apply [MeasurableSpace A] [MeasurableSpace B]
    (K : FinMarkovKernel A B) (hK : Measurable (fun a ↦ (K.fiber a).toMeasure)) (a : A) :
    K.toMathlibKernelOfMeasurable hK a = (K.fiber a).toMeasure := rfl

/-- Any `FinMarkovKernel` bridged via `toMathlibKernelOfMeasurable` is a Mathlib Markov kernel. -/
instance instIsMarkovKernelToMathlibKernelOfMeasurable [MeasurableSpace A] [MeasurableSpace B]
    (K : FinMarkovKernel A B) (hK : Measurable (fun a ↦ (K.fiber a).toMeasure)) :
    ProbabilityTheory.IsMarkovKernel (K.toMathlibKernelOfMeasurable hK) :=
  ⟨fun a ↦ by rw [toMathlibKernelOfMeasurable_apply]; infer_instance⟩

/-- Convert a `FinMarkovKernel A B` on a discrete measurable space $A$ into a Mathlib
`ProbabilityTheory.Kernel A B`. -/
noncomputable def toMathlibKernel [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] (K : FinMarkovKernel A B) : ProbabilityTheory.Kernel A B :=
  K.toMathlibKernelOfMeasurable Measurable.of_discrete

/-- Unfolding formula for `FinMarkovKernel.toMathlibKernel`. -/
lemma toMathlibKernel_def [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] (K : FinMarkovKernel A B) :
    K.toMathlibKernel = K.toMathlibKernelOfMeasurable Measurable.of_discrete := rfl

/-- Pointwise evaluation of `FinMarkovKernel.toMathlibKernel`. -/
@[simp, grind =]
lemma toMathlibKernel_apply [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] (K : FinMarkovKernel A B) (a : A) :
    K.toMathlibKernel a = (K.fiber a).toMeasure := rfl

/-- Any `FinMarkovKernel` on a discrete measurable space induces a Mathlib Markov kernel. -/
instance instIsMarkovKernelToMathlibKernel [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] (K : FinMarkovKernel A B) :
    ProbabilityTheory.IsMarkovKernel K.toMathlibKernel :=
  ⟨fun a ↦ by rw [toMathlibKernel_apply]; infer_instance⟩

/-- When $B$ has measurable singletons, measurability of singleton weights $a \mapsto K(a, \{b\})$
implies measurability of the measure-valued map $a \mapsto K(a, \cdot)$. -/
theorem measurable_toMeasure_of_forall_singleton [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass B] (K : FinMarkovKernel A B)
    (hK : ∀ b : B, Measurable (fun a ↦ K a {b})) :
    Measurable (fun a ↦ (K.fiber a).toMeasure) := by
  classical
  refine MeasureTheory.Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  let E : Finset B := s.toFinite.toFinset
  have hEs : (E : Set B) = s := s.toFinite.coe_toFinset
  have hfn : (fun a ↦ (K.fiber a).toMeasure s) =
      fun a ↦ ENNReal.ofReal (∑ b ∈ E, K a {b}) := by
    ext a
    rw [← hEs, FinProbMeasure.toMeasure_apply_finset, (K.fiber a).eq_sum_singleton E]
  rw [hfn]
  exact ENNReal.measurable_ofReal.comp (Finset.measurable_fun_sum E fun b _ ↦ hK b)

end FinMarkovKernel

variable {X ι : Type*}

/-- Package an index-level probabilistic assignment $\kappa : X \to \mathrm{FinProbMeasure}\,\iota$
as a `FinMarkovKernel X ι`. -/
def ballMapperIndexKernel [Fintype ι] (κ : X → FinProbMeasure ι) : FinMarkovKernel X ι where
  fiber := κ

/-- Unfolding formula for `ballMapperIndexKernel`. -/
lemma ballMapperIndexKernel_def [Fintype ι] (κ : X → FinProbMeasure ι) :
    ballMapperIndexKernel κ = ⟨κ⟩ := rfl

/-- Evaluation of `ballMapperIndexKernel` on $(x, E)$. -/
@[simp, grind =]
lemma ballMapperIndexKernel_apply [Fintype ι] (κ : X → FinProbMeasure ι)
    (x : X) (E : Finset ι) : ballMapperIndexKernel κ x E = κ x E := rfl

/-- Fiber identity for `ballMapperIndexKernel`. -/
lemma ballMapperIndexKernel_fiber [Fintype ι] (κ : X → FinProbMeasure ι) :
    (ballMapperIndexKernel κ).fiber = κ := rfl

/-- The index-level Ball Mapper kernel induces a Mathlib Markov kernel on any discrete measurable
space $X$. -/
theorem isMarkovKernel_ballMapperIndexKernel [Fintype ι] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace ι] (κ : X → FinProbMeasure ι) :
    ProbabilityTheory.IsMarkovKernel (ballMapperIndexKernel κ).toMathlibKernel :=
  inferInstance

/-- The index-level Ball Mapper kernel induces a Mathlib Markov kernel whenever
$x \mapsto \kappa_x$ is measurable. -/
theorem isMarkovKernel_ballMapperIndexKernel_of_measurable [Fintype ι] [MeasurableSpace X]
    [MeasurableSpace ι] (κ : X → FinProbMeasure ι)
    (hκ : Measurable (fun x ↦ (κ x).toMeasure)) :
    ProbabilityTheory.IsMarkovKernel
      ((ballMapperIndexKernel κ).toMathlibKernelOfMeasurable hκ) :=
  ⟨fun x ↦ inferInstanceAs (MeasureTheory.IsProbabilityMeasure (κ x).toMeasure)⟩

/-- Package an index-level assignment $\kappa$ as a `FinMarkovKernel` from $X$ to the cover
$\mathcal{C}_\varepsilon(X) = \{C_i \mid i \in \iota\}$. -/
noncomputable def ballMapperCoverKernel [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (κ : X → FinProbMeasure ι) : FinMarkovKernel X (Set.range (coverBall c ε)) where
  fiber := toCoverBallKernel c ε hε hc κ

/-- Unfolding formula for `ballMapperCoverKernel`. -/
lemma ballMapperCoverKernel_def [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (κ : X → FinProbMeasure ι) :
    ballMapperCoverKernel c ε hε hc κ = ⟨toCoverBallKernel c ε hε hc κ⟩ := rfl

/-- Evaluation of `ballMapperCoverKernel` on a finite subset of covering balls. -/
@[simp, grind =]
lemma ballMapperCoverKernel_apply [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (κ : X → FinProbMeasure ι) (x : X) (E : Finset (Set.range (coverBall c ε))) :
    ballMapperCoverKernel c ε hε hc κ x E = toCoverBallKernel c ε hε hc κ x E := rfl

/-- Singleton evaluation of `ballMapperCoverKernel` at $\{C_i\}$ recovers $\kappa_x(\{i\})$. -/
theorem ballMapperCoverKernel_singleton [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (κ : X → FinProbMeasure ι) (x : X) (i : ι) :
    ballMapperCoverKernel c ε hε hc κ x {⟨coverBall c ε i, ⟨i, rfl⟩⟩} = κ x {i} := by
  rw [ballMapperCoverKernel_apply, toCoverBallKernel_singleton]

/-- Under a subordinate assignment, `ballMapperCoverKernel` vanishes on balls not containing $x$. -/
theorem ballMapperCoverKernel_eq_zero_of_notMem [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ) (x : X)
    (C : Set.range (coverBall c ε)) (hxC : x ∉ (C : Set X)) :
    ballMapperCoverKernel c ε hε hc κ x {C} = 0 := by
  rw [ballMapperCoverKernel_apply]
  exact toCoverBallKernel_eq_zero_of_notMem c ε hε hc hκ x C hxC

/-- The cover-level Ball Mapper kernel induces a Mathlib Markov kernel on any discrete measurable
space $X$. -/
theorem isMarkovKernel_ballMapperCoverKernel [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace (Set.range (coverBall c ε))]
    (κ : X → FinProbMeasure ι) :
    ProbabilityTheory.IsMarkovKernel (ballMapperCoverKernel c ε hε hc κ).toMathlibKernel :=
  inferInstance

/-- The cover-level Ball Mapper kernel induces a Mathlib Markov kernel whenever
$x \mapsto \kappa_x$ is measurable into `Measure`. -/
theorem isMarkovKernel_ballMapperCoverKernel_of_measurable [PseudoMetricSpace X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    [MeasurableSpace X] [MeasurableSpace (Set.range (coverBall c ε))]
    (κ : X → FinProbMeasure ι)
    (hκ : Measurable (fun x ↦ (toCoverBallKernel c ε hε hc κ x).toMeasure)) :
    ProbabilityTheory.IsMarkovKernel
      ((ballMapperCoverKernel c ε hε hc κ).toMathlibKernelOfMeasurable hκ) :=
  ⟨fun x ↦ inferInstanceAs
    (MeasureTheory.IsProbabilityMeasure (toCoverBallKernel c ε hε hc κ x).toMeasure)⟩

end MarkovKernels

/-! ### 2. Data Measure and Pushforward Vertex Distribution -/

section VertexDistribution

variable {X ι : Type*}

/-- The empirical probability measure $\mu(\{x\}) = 1 / |X|$ on a nonempty finite space $X$. -/
noncomputable def empiricalMeasure (X : Type*) [Fintype X] [Nonempty X] : FinProbMeasure X :=
  FinProbMeasure.ofWeights (fun _ ↦ (1 : ℝ) / (Fintype.card X : ℝ))
    (fun _ ↦ by positivity)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact mul_one_div_cancel hcard)

/-- Unfolding formula for `empiricalMeasure`. -/
lemma empiricalMeasure_def (X : Type*) [Fintype X] [Nonempty X] :
    empiricalMeasure X =
      FinProbMeasure.ofWeights (fun _ ↦ (1 : ℝ) / (Fintype.card X : ℝ))
        (fun _ ↦ by positivity)
        (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          exact mul_one_div_cancel hcard) := rfl

/-- Evaluation of `empiricalMeasure X` on a subset $E \subseteq X$. -/
@[simp, grind =]
theorem empiricalMeasure_apply (X : Type*) [Fintype X] [Nonempty X] (E : Finset X) :
    empiricalMeasure X E = (E.card : ℝ) / (Fintype.card X : ℝ) := by
  rw [empiricalMeasure_def, FinProbMeasure.ofWeights_apply, Finset.sum_const, nsmul_eq_mul,
    mul_one_div]

/-- Singleton probability mass $\mu(\{x\}) = 1 / |X|$ under the empirical measure. -/
@[grind =]
theorem empiricalMeasure_singleton (X : Type*) [Fintype X] [Nonempty X] (x : X) :
    empiricalMeasure X {x} = 1 / (Fintype.card X : ℝ) := by
  rw [empiricalMeasure_apply, Finset.card_singleton, Nat.cast_one]

/-- The pushforward vertex distribution $\nu(E) = \sum_{x \in X} \kappa_x(E) \mu(\{x\})$ induced
by a data measure $\mu$ and a probabilistic assignment $\kappa$. -/
def vertexDistribution [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) : FinProbMeasure ι where
  prob E := ∑ x : X, κ x E * μ {x}
  nonneg' E := Finset.sum_nonneg fun x _ ↦ mul_nonneg ((κ x).nonneg E) (μ.nonneg {x})
  univ' := by simp_rw [(κ _).univ, one_mul, μ.sum_singleton_univ]
  disjUnion' E F h := by simp_rw [(κ _).disjUnion h, add_mul, Finset.sum_add_distrib]

/-- Unfolding formula for `vertexDistribution`. -/
lemma vertexDistribution_def [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    (vertexDistribution μ κ).prob = fun E ↦ ∑ x : X, κ x E * μ {x} := rfl

/-- Evaluation of `vertexDistribution μ κ` on a subset $E \subseteq \iota$. -/
@[simp, grind =]
theorem vertexDistribution_apply [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (E : Finset ι) :
    vertexDistribution μ κ E = ∑ x : X, κ x E * μ {x} := rfl

/-- The induced vertex weight $\nu_i = \nu(\{i\}) = \sum_{x \in X} \kappa_x(\{i\}) \mu(\{x\})$
of vertex $i \in \iota$. -/
def vertexWeight [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i : ι) : ℝ :=
  vertexDistribution μ κ {i}

/-- Unfolding formula for `vertexWeight`. -/
lemma vertexWeight_def [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    vertexWeight μ κ = fun i ↦ vertexDistribution μ κ {i} := rfl

/-- Evaluation of `vertexWeight μ κ` at $i \in \iota$. -/
@[simp, grind =]
lemma vertexWeight_apply [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i : ι) :
    vertexWeight μ κ i = vertexDistribution μ κ {i} := rfl

/-- Expansion of `vertexWeight μ κ i` as a sum over $x \in X$. -/
theorem vertexWeight_eq_sum [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i : ι) :
    vertexWeight μ κ i = ∑ x : X, κ x {i} * μ {x} := rfl

/-- Every induced vertex weight $\nu_i$ is nonnegative. -/
lemma vertexWeight_nonneg [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i : ι) :
    0 ≤ vertexWeight μ κ i :=
  (vertexDistribution μ κ).nonneg {i}

/-- Every induced vertex weight $\nu_i$ is at most $1$. -/
lemma vertexWeight_le_one [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i : ι) :
    vertexWeight μ κ i ≤ 1 :=
  (vertexDistribution μ κ).le_one {i}

/-- Every induced vertex weight $\nu_i$ lies in $[0, 1]$. -/
lemma vertexWeight_mem_Icc [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i : ι) :
    vertexWeight μ κ i ∈ Set.Icc 0 1 :=
  (vertexDistribution μ κ).mem_Icc {i}

/-- The induced vertex weights $\nu_i$ sum to $1$ over $i \in \iota$. -/
theorem sum_vertexWeight_eq_one [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    ∑ i : ι, vertexWeight μ κ i = 1 :=
  (vertexDistribution μ κ).sum_singleton_univ

/-- Explicit formula for the vertex weights under the uniform-on-support rule:
$\nu_i = \sum_{x \in C_i} \mu(\{x\}) / |I_x|$. -/
theorem vertexWeight_uniform [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε))
    (μ : FinProbMeasure X) (i : ι) [DecidablePred (· ∈ coverBall c ε i)] :
    vertexWeight μ (uniformKernel c ε hcov) i =
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ coverBall c ε i),
        μ {x} / ((activeIndexSet c ε x).card : ℝ) := by
  rw [vertexWeight_eq_sum]
  symm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · have hmem : i ∈ activeIndexSet c ε x := mem_activeIndexSet_iff.mpr hx
    rw [uniformKernel_singleton_of_mem hcov hmem, one_div_mul_eq_div]
  · have hnot : i ∉ activeIndexSet c ε x := fun h ↦ hx (mem_activeIndexSet_iff.mp h)
    rw [uniformKernel_singleton_of_notMem hcov hnot, zero_mul]

/-- Explicit formula for the vertex weights under a localized radial-basis rule:
$\nu_i = \sum_{x \in C_i} \frac{\rho(d(x, c_i))}{\sum_{j \in I_x} \rho(d(x, c_j))} \mu(\{x\})$. -/
theorem vertexWeight_radial [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hcov : IsCover (coverBall c ε)) (ρ : ℝ → ℝ)
    (hρ0 : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ1 : ∀ r, 0 ≤ r → r < ε → 0 < ρ r)
    (μ : FinProbMeasure X) (i : ι) [DecidablePred (· ∈ coverBall c ε i)] :
    vertexWeight μ (radialKernel c ε hcov ρ hρ0 hρ1) i =
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ coverBall c ε i),
        (ρ (dist x (c i)) / ∑ j ∈ activeIndexSet c ε x, ρ (dist x (c j))) * μ {x} := by
  rw [vertexWeight_eq_sum]
  symm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · classical
    have hmem : i ∈ activeIndexSet c ε x := mem_activeIndexSet_iff.mpr hx
    rw [radialKernel_singleton, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hmem)]
  · classical
    have hnot : i ∉ activeIndexSet c ε x := fun h ↦ hx (mem_activeIndexSet_iff.mp h)
    rw [radialKernel_singleton, ite_eq_right_iff.mpr fun hmem ↦ False.elim (hnot hmem), zero_mul]

/-- The pushforward vertex distribution on the set of covering balls
$\mathcal{C}_\varepsilon(X)$. -/
noncomputable def coverBallVertexDistribution [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    FinProbMeasure (Set.range (coverBall c ε)) :=
  vertexDistribution μ (toCoverBallKernel c ε hε hc κ)

/-- Unfolding formula for `coverBallVertexDistribution`. -/
lemma coverBallVertexDistribution_def [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    coverBallVertexDistribution c ε hε hc μ κ =
      vertexDistribution μ (toCoverBallKernel c ε hε hc κ) := rfl

/-- Evaluation of `coverBallVertexDistribution` on a subset of covering balls. -/
@[simp, grind =]
lemma coverBallVertexDistribution_apply [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι)
    (E : Finset (Set.range (coverBall c ε))) :
    coverBallVertexDistribution c ε hε hc μ κ E =
      ∑ x : X, toCoverBallKernel c ε hε hc κ x E * μ {x} := rfl

/-- Singleton evaluation of `coverBallVertexDistribution` at $\{C_i\}$ equals $\nu_i$. -/
theorem coverBallVertexDistribution_singleton [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i : ι) :
    coverBallVertexDistribution c ε hε hc μ κ {⟨coverBall c ε i, ⟨i, rfl⟩⟩} =
      vertexWeight μ κ i := by
  rw [coverBallVertexDistribution_apply, vertexWeight_eq_sum]
  simp_rw [toCoverBallKernel_singleton]

/-- Pushing `vertexDistribution μ κ` forward along `ballCoverEquiv` recovers
`coverBallVertexDistribution`. -/
theorem coverBallVertexDistribution_eq_map [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    coverBallVertexDistribution c ε hε hc μ κ =
      (vertexDistribution μ κ).map (ballCoverEquiv c ε hε hc) := by
  refine FinProbMeasure.ext_singleton fun C ↦ ?_
  rcases C with ⟨U, i, rfl⟩
  have hmap := FinProbMeasure.map_equiv_singleton (ballCoverEquiv c ε hε hc)
    (vertexDistribution μ κ) ⟨coverBall c ε i, ⟨i, rfl⟩⟩
  have hsymm : (ballCoverEquiv c ε hε hc).symm ⟨coverBall c ε i, ⟨i, rfl⟩⟩ = i := by
    rw [ballCoverEquiv_def, Equiv.ofInjective_symm_apply]
  rw [coverBallVertexDistribution_singleton, hmap, hsymm, vertexWeight_apply]

/-- Measure-theoretic Giry monad `Measure.bind` matches `vertexDistribution` for any measurable
`FinMarkovKernel`. -/
theorem toMeasure_bind_toMathlibKernelOfMeasurable [Fintype X] [Fintype ι]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : FinProbMeasure X) (K : FinMarkovKernel X ι)
    (hK : Measurable (fun x ↦ (K.fiber x).toMeasure)) :
    (μ.toMeasure).bind (K.toMathlibKernelOfMeasurable hK) =
      (vertexDistribution μ K.fiber).toMeasure := by
  classical
  refine MeasureTheory.Measure.ext fun s _ ↦ ?_
  have hs_fin : s.Finite := Set.toFinite s
  let E : Finset ι := hs_fin.toFinset
  have hEs : (E : Set ι) = s := hs_fin.coe_toFinset
  rw [← hEs, MeasureTheory.Measure.bind_apply E.measurableSet
    (K.toMathlibKernelOfMeasurable hK).aemeasurable]
  rw [MeasureTheory.lintegral_fintype, FinProbMeasure.toMeasure_apply_finset,
    vertexDistribution_apply, ENNReal.ofReal_sum_of_nonneg
      (fun x _ ↦ mul_nonneg ((K.fiber x).nonneg E) (μ.nonneg {x}))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [FinMarkovKernel.toMathlibKernelOfMeasurable_apply,
    FinProbMeasure.toMeasure_apply_finset, ← Finset.coe_singleton x,
    FinProbMeasure.toMeasure_apply_finset, ENNReal.ofReal_mul ((K.fiber x).nonneg E)]

/-- Measure-theoretic Giry monad `Measure.bind` matches `vertexDistribution` for any
`FinMarkovKernel` on a discrete measurable space $X$. -/
theorem toMeasure_bind_toMathlibKernel [Fintype X] [Fintype ι]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : FinProbMeasure X) (K : FinMarkovKernel X ι) :
    (μ.toMeasure).bind K.toMathlibKernel = (vertexDistribution μ K.fiber).toMeasure :=
  toMeasure_bind_toMathlibKernelOfMeasurable μ K Measurable.of_discrete

/-- Binding the Mathlib measure `μ.toMeasure` with `(ballMapperIndexKernel κ).toMathlibKernel`
recovers `(vertexDistribution μ κ).toMeasure`. -/
theorem toMeasure_bind_ballMapperIndexKernel [Fintype X] [Fintype ι]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    (μ.toMeasure).bind (ballMapperIndexKernel κ).toMathlibKernel =
      (vertexDistribution μ κ).toMeasure :=
  toMeasure_bind_toMathlibKernel μ (ballMapperIndexKernel κ)

/-- Binding `μ.toMeasure` with `(ballMapperCoverKernel c ε hε hc κ).toMathlibKernel` recovers
`(coverBallVertexDistribution c ε hε hc μ κ).toMeasure`. -/
theorem toMeasure_bind_ballMapperCoverKernel [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace (Set.range (coverBall c ε))]
    [MeasurableSingletonClass (Set.range (coverBall c ε))]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    (μ.toMeasure).bind (ballMapperCoverKernel c ε hε hc κ).toMathlibKernel =
      (coverBallVertexDistribution c ε hε hc μ κ).toMeasure :=
  toMeasure_bind_toMathlibKernel μ (ballMapperCoverKernel c ε hε hc κ)

end VertexDistribution

/-! ### 3. Soft Overlap Matrix and Classical Overlap Comparison -/

section SoftOverlapMatrix

variable {X ι : Type*}

/-- The soft overlap matrix $Q = (Q_{ij})_{i,j \in \iota}$ with entries
$Q_{ij} = \sum_{x \in X} \kappa_x(\{i\}) \kappa_x(\{j\}) \mu(\{x\})$. -/
def softOverlapMatrix [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∑ x : X, κ x {i} * κ x {j} * μ {x}

/-- Unfolding formula for `softOverlapMatrix`. -/
lemma softOverlapMatrix_def [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    softOverlapMatrix μ κ = Matrix.of fun i j ↦ ∑ x : X, κ x {i} * κ x {j} * μ {x} := rfl

/-- Entrywise evaluation of `softOverlapMatrix`. -/
@[simp, grind =]
lemma softOverlapMatrix_apply [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i j : ι) :
    softOverlapMatrix μ κ i j = ∑ x : X, κ x {i} * κ x {j} * μ {x} := rfl

/-- Matrix factorization $Q = W^\top D_\mu W$ expressing `softOverlapMatrix μ κ` in terms of
`membershipMatrix κ` and the diagonal matrix of point masses $\mu(\{x\})$. -/
theorem softOverlapMatrix_eq_transpose_mul_diagonal_mul [Fintype X] [Fintype ι] [DecidableEq X]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    softOverlapMatrix μ κ =
      (membershipMatrix κ)ᵀ * Matrix.diagonal (fun x ↦ μ {x}) * membershipMatrix κ := by
  ext i j
  rw [softOverlapMatrix_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, membershipMatrix_apply, membershipMatrix_apply]
  ring

/-- Symmetry of the soft overlap matrix: $Q_{ij} = Q_{ji}$. -/
theorem softOverlapMatrix_symm [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i j : ι) :
    softOverlapMatrix μ κ i j = softOverlapMatrix μ κ j i := by
  rw [softOverlapMatrix_apply, softOverlapMatrix_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Transpose invariance of the soft overlap matrix: $Q^\top = Q$. -/
theorem softOverlapMatrix_transpose [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    (softOverlapMatrix μ κ)ᵀ = softOverlapMatrix μ κ := by
  ext i j
  rw [Matrix.transpose_apply, softOverlapMatrix_symm]

/-- The real matrix `softOverlapMatrix μ κ` is Hermitian. -/
theorem softOverlapMatrix_isHermitian [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    (softOverlapMatrix μ κ).IsHermitian :=
  softOverlapMatrix_transpose μ κ

/-- Every entry $Q_{ij}$ of the soft overlap matrix is nonnegative. -/
theorem softOverlapMatrix_nonneg [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i j : ι) :
    0 ≤ softOverlapMatrix μ κ i j := by
  rw [softOverlapMatrix_apply]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (mul_nonneg ((κ x).nonneg {i}) ((κ x).nonneg {j})) (μ.nonneg {x})

/-- Row marginal of the soft overlap matrix: $\sum_{j \in \iota} Q_{ij} = \nu_i$. -/
theorem sum_softOverlapMatrix_row [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i : ι) :
    ∑ j : ι, softOverlapMatrix μ κ i j = vertexWeight μ κ i := by
  simp_rw [softOverlapMatrix_apply]
  rw [Finset.sum_comm, vertexWeight_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hterm : ∀ j : ι, κ x {i} * κ x {j} * μ {x} = (κ x {i} * μ {x}) * κ x {j} :=
    fun j ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum, (κ x).sum_singleton_univ, mul_one]

/-- Column marginal of the soft overlap matrix: $\sum_{i \in \iota} Q_{ij} = \nu_j$. -/
theorem sum_softOverlapMatrix_col [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (j : ι) :
    ∑ i : ι, softOverlapMatrix μ κ i j = vertexWeight μ κ j := by
  simp_rw [softOverlapMatrix_symm _ _ _ j, sum_softOverlapMatrix_row]

/-- Total mass conservation: $\sum_{i \in \iota} \sum_{j \in \iota} Q_{ij} = 1$. -/
theorem sum_softOverlapMatrix_eq_one [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    ∑ i : ι, ∑ j : ι, softOverlapMatrix μ κ i j = 1 := by
  simp_rw [sum_softOverlapMatrix_row, sum_vertexWeight_eq_one]

/-- Every entry $Q_{ij}$ of the soft overlap matrix is at most $1$. -/
theorem softOverlapMatrix_le_one [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i j : ι) :
    softOverlapMatrix μ κ i j ≤ 1 := by
  have hrow : softOverlapMatrix μ κ i j ≤ ∑ k : ι, softOverlapMatrix μ κ i k :=
    Finset.single_le_sum (fun k _ ↦ softOverlapMatrix_nonneg μ κ i k) (Finset.mem_univ j)
  rw [sum_softOverlapMatrix_row] at hrow
  exact hrow.trans (vertexWeight_le_one μ κ i)

/-- Every entry $Q_{ij}$ of the soft overlap matrix lies in $[0, 1]$. -/
theorem softOverlapMatrix_mem_Icc [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i j : ι) :
    softOverlapMatrix μ κ i j ∈ Set.Icc 0 1 :=
  ⟨softOverlapMatrix_nonneg μ κ i j, softOverlapMatrix_le_one μ κ i j⟩

/-- Positive semidefiniteness of the soft overlap matrix $Q = W^\top D_\mu W$. -/
theorem softOverlapMatrix_posSemidef [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    (softOverlapMatrix μ κ).PosSemidef := by
  classical
  have hdiag : (Matrix.diagonal fun x : X ↦ μ {x}).PosSemidef :=
    Matrix.PosSemidef.diagonal fun x ↦ μ.nonneg {x}
  have hprod := hdiag.conjTranspose_mul_mul_same (membershipMatrix κ)
  have heq : (membershipMatrix κ)ᴴ * (Matrix.diagonal fun x : X ↦ μ {x}) *
      membershipMatrix κ = softOverlapMatrix μ κ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      ← softOverlapMatrix_eq_transpose_mul_diagonal_mul]
  rwa [heq] at hprod

/-- Diagonal bound $Q_{ii} \le \nu_i$ for every vertex $i \in \iota$. -/
theorem softOverlapMatrix_diag_le_vertexWeight [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i : ι) :
    softOverlapMatrix μ κ i i ≤ vertexWeight μ κ i := by
  rw [← sum_softOverlapMatrix_row μ κ i]
  exact Finset.single_le_sum (fun j _ ↦ softOverlapMatrix_nonneg μ κ i j) (Finset.mem_univ i)

/-- Bundle the soft overlap matrix $Q$ as a joint `FinProbMeasure` on ordered vertex pairs
$\iota \times \iota$. -/
def softOverlapProbMeasure [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) : FinProbMeasure (ι × ι) :=
  FinProbMeasure.ofWeights (fun p : ι × ι ↦ softOverlapMatrix μ κ p.1 p.2)
    (fun p ↦ softOverlapMatrix_nonneg μ κ p.1 p.2)
    (by rw [Fintype.sum_prod_type]; exact sum_softOverlapMatrix_eq_one μ κ)

/-- Unfolding formula for `softOverlapProbMeasure`. -/
lemma softOverlapProbMeasure_def [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    softOverlapProbMeasure μ κ =
      FinProbMeasure.ofWeights (fun p : ι × ι ↦ softOverlapMatrix μ κ p.1 p.2)
        (fun p ↦ softOverlapMatrix_nonneg μ κ p.1 p.2)
        (by rw [Fintype.sum_prod_type]; exact sum_softOverlapMatrix_eq_one μ κ) := rfl

/-- Evaluation of `softOverlapProbMeasure` on a subset of pairs $E \subseteq \iota \times \iota$. -/
@[simp, grind =]
lemma softOverlapProbMeasure_apply [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (E : Finset (ι × ι)) :
    softOverlapProbMeasure μ κ E = ∑ p ∈ E, softOverlapMatrix μ κ p.1 p.2 := rfl

/-- Singleton evaluation of `softOverlapProbMeasure` at $(i, j)$ equals $Q_{ij}$. -/
theorem softOverlapProbMeasure_singleton [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i j : ι) :
    softOverlapProbMeasure μ κ {(i, j)} = softOverlapMatrix μ κ i j := by
  rw [softOverlapProbMeasure_apply, Finset.sum_singleton]

/-- The first marginal of `softOverlapProbMeasure μ κ` is `vertexDistribution μ κ`. -/
theorem softOverlapProbMeasure_map_fst [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    (softOverlapProbMeasure μ κ).map Prod.fst = vertexDistribution μ κ := by
  classical
  refine FinProbMeasure.ext_singleton fun i ↦ ?_
  rw [FinProbMeasure.map_apply, softOverlapProbMeasure_apply]
  have hfilter : (Finset.univ.filter fun p : ι × ι ↦ p.1 ∈ ({i} : Finset ι)) =
      Finset.univ.image (fun j : ι ↦ (i, j)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [hfilter, Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).2),
    sum_softOverlapMatrix_row, vertexWeight_apply]

/-- The second marginal of `softOverlapProbMeasure μ κ` is `vertexDistribution μ κ`. -/
theorem softOverlapProbMeasure_map_snd [Fintype X] [Fintype ι]
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    (softOverlapProbMeasure μ κ).map Prod.snd = vertexDistribution μ κ := by
  classical
  refine FinProbMeasure.ext_singleton fun j ↦ ?_
  rw [FinProbMeasure.map_apply, softOverlapProbMeasure_apply]
  have hfilter : (Finset.univ.filter fun p : ι × ι ↦ p.2 ∈ ({j} : Finset ι)) =
      Finset.univ.image (fun i : ι ↦ (i, j)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [hfilter, Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).1),
    sum_softOverlapMatrix_col, vertexWeight_apply]

/-- The soft overlap matrix indexed directly by covering balls
$C_i \in \mathcal{C}_\varepsilon(X)$. -/
noncomputable def coverBallSoftOverlapMatrix [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    Matrix (Set.range (coverBall c ε)) (Set.range (coverBall c ε)) ℝ :=
  softOverlapMatrix μ (toCoverBallKernel c ε hε hc κ)

/-- Unfolding formula for `coverBallSoftOverlapMatrix`. -/
lemma coverBallSoftOverlapMatrix_def [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) :
    coverBallSoftOverlapMatrix c ε hε hc μ κ =
      softOverlapMatrix μ (toCoverBallKernel c ε hε hc κ) := rfl

/-- Entrywise evaluation of `coverBallSoftOverlapMatrix`. -/
@[simp, grind =]
lemma coverBallSoftOverlapMatrix_apply [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι)
    (U V : Set.range (coverBall c ε)) :
    coverBallSoftOverlapMatrix c ε hε hc μ κ U V =
      ∑ x : X, toCoverBallKernel c ε hε hc κ x {U} *
        toCoverBallKernel c ε hε hc κ x {V} * μ {x} := rfl

/-- Evaluating `coverBallSoftOverlapMatrix` on $(C_i, C_j)$ recovers $Q_{ij}$. -/
theorem coverBallSoftOverlapMatrix_apply_balls [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (hc : IsLandmarkFamily ε c)
    (μ : FinProbMeasure X) (κ : X → FinProbMeasure ι) (i j : ι) :
    coverBallSoftOverlapMatrix c ε hε hc μ κ
      ⟨coverBall c ε i, ⟨i, rfl⟩⟩ ⟨coverBall c ε j, ⟨j, rfl⟩⟩ =
      softOverlapMatrix μ κ i j := by
  rw [coverBallSoftOverlapMatrix_apply, softOverlapMatrix_apply]
  simp_rw [toCoverBallKernel_singleton]

/-- The classical Ball Mapper overlap count $m_{ij} = |\{x \in X \mid x \in C_i \cap C_j\}|$. -/
noncomputable def classicalOverlapCount [PseudoMetricSpace X] [Fintype X]
    (c : ι → X) (ε : ℝ) (i j : ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : X ↦ x ∈ coverBall c ε i ∧ x ∈ coverBall c ε j).card

/-- Unfolding formula for `classicalOverlapCount`. -/
lemma classicalOverlapCount_def [PseudoMetricSpace X] [Fintype X]
    (c : ι → X) (ε : ℝ) (i j : ι) :
    classicalOverlapCount c ε i j = by
      classical
      exact (Finset.univ.filter fun x : X ↦ x ∈ coverBall c ε i ∧ x ∈ coverBall c ε j).card :=
  rfl

/-- Evaluation of `classicalOverlapCount` using any `DecidablePred` instance. -/
lemma classicalOverlapCount_eq_card [PseudoMetricSpace X] [Fintype X]
    (c : ι → X) (ε : ℝ) (i j : ι)
    [DecidablePred fun x : X ↦ x ∈ coverBall c ε i ∧ x ∈ coverBall c ε j] :
    classicalOverlapCount c ε i j =
      (Finset.univ.filter fun x : X ↦ x ∈ coverBall c ε i ∧ x ∈ coverBall c ε j).card := by
  rw [classicalOverlapCount_def]
  congr 1
  ext x
  simp

/-- Symmetry of the classical overlap count: $m_{ij} = m_{ji}$. -/
theorem classicalOverlapCount_symm [PseudoMetricSpace X] [Fintype X]
    (c : ι → X) (ε : ℝ) (i j : ι) :
    classicalOverlapCount c ε i j = classicalOverlapCount c ε j i := by
  classical
  rw [classicalOverlapCount_eq_card, classicalOverlapCount_eq_card]
  congr 1
  ext x
  simp [and_comm]

/-- Distinct landmarks $i \ne j$ are adjacent in `ballMapperGraph` iff their classical overlap
count $m_{ij}$ is positive. -/
theorem ballMapperGraph_adj_iff_classicalOverlapCount_pos [PseudoMetricSpace X] [Fintype X]
    (c : ι → X) (ε : ℝ) (hε : 0 < ε) (i j : ι) :
    (ballMapperGraph c ε hε).Adj i j ↔ i ≠ j ∧ 0 < classicalOverlapCount c ε i j := by
  classical
  rw [ballMapperGraph_adj_iff, classicalOverlapCount_eq_card, Finset.card_pos]
  refine and_congr_right fun _ ↦ ?_
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and, Set.Nonempty,
    Set.mem_inter_iff]

/-- Under a subordinate assignment, if $C_i \cap C_j = \emptyset$ ($m_{ij} = 0$), then
$Q_{ij} = 0$. -/
theorem softOverlapMatrix_eq_zero_of_classicalOverlapCount_eq_zero
    [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ)
    (μ : FinProbMeasure X) {i j : ι} (hm : classicalOverlapCount c ε i j = 0) :
    softOverlapMatrix μ κ i j = 0 := by
  classical
  rw [classicalOverlapCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm
  rw [softOverlapMatrix_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hnot : ¬ (x ∈ coverBall c ε i ∧ x ∈ coverBall c ε j) := hm (Finset.mem_univ x)
  rw [not_and_or] at hnot
  rcases hnot with hxi | hxj
  · rw [hκ x i hxi, zero_mul, zero_mul]
  · rw [hκ x j hxj, mul_zero, zero_mul]

/-- Under a subordinate assignment, positive soft overlap $Q_{ij} > 0$ implies positive
classical overlap count $m_{ij} > 0$. -/
theorem classicalOverlapCount_pos_of_softOverlapMatrix_pos
    [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    {c : ι → X} {ε : ℝ} {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ)
    (μ : FinProbMeasure X) {i j : ι} (hpos : 0 < softOverlapMatrix μ κ i j) :
    0 < classicalOverlapCount c ε i j := by
  by_contra hzero
  rw [Nat.not_lt, Nat.le_zero] at hzero
  have hq : softOverlapMatrix μ κ i j = 0 :=
    softOverlapMatrix_eq_zero_of_classicalOverlapCount_eq_zero hκ μ hzero
  linarith

/-- Under a subordinate assignment, distinct vertices $i \ne j$ with $Q_{ij} > 0$ are adjacent in
the Ball Mapper graph. -/
theorem ballMapperGraph_adj_of_softOverlapMatrix_pos
    [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    {c : ι → X} {ε : ℝ} (hε : 0 < ε) {κ : X → FinProbMeasure ι} (hκ : IsSubordinate c ε κ)
    (μ : FinProbMeasure X) {i j : ι} (hne : i ≠ j) (hpos : 0 < softOverlapMatrix μ κ i j) :
    (ballMapperGraph c ε hε).Adj i j :=
  (ballMapperGraph_adj_iff_classicalOverlapCount_pos c ε hε i j).mpr
    ⟨hne, classicalOverlapCount_pos_of_softOverlapMatrix_pos hκ μ hpos⟩

end SoftOverlapMatrix

/-! ### 4. Minimal Three-Point Worked Example -/

section MinimalWorkedExample

/-- Nonemptiness witness for the three-point space `SampleSpace`. -/
local instance instNonemptySampleSpace : Nonempty SampleSpace := ⟨sampleZero⟩

private lemma sampleZero_val : (sampleZero : ℝ) = 0 := rfl
private lemma sampleOne_val : (sampleOne : ℝ) = 1 := rfl
private lemma sampleTwo_val : (sampleTwo : ℝ) = 2 := rfl

private lemma sample_ne_zero_one : sampleZero ≠ sampleOne := by
  intro h
  have hv : (sampleZero : ℝ) = (sampleOne : ℝ) := congrArg Subtype.val h
  rw [sampleZero_val, sampleOne_val] at hv
  norm_num at hv

private lemma sample_ne_zero_two : sampleZero ≠ sampleTwo := by
  intro h
  have hv : (sampleZero : ℝ) = (sampleTwo : ℝ) := congrArg Subtype.val h
  rw [sampleZero_val, sampleTwo_val] at hv
  norm_num at hv

private lemma sample_ne_one_two : sampleOne ≠ sampleTwo := by
  intro h
  have hv : (sampleOne : ℝ) = (sampleTwo : ℝ) := congrArg Subtype.val h
  rw [sampleOne_val, sampleTwo_val] at hv
  norm_num at hv

private lemma sampleSpace_cases (x : SampleSpace) :
    x = sampleZero ∨ x = sampleOne ∨ x = sampleTwo := by
  rcases x with ⟨r, hr⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl (Subtype.ext rfl)
  · exact Or.inr (Or.inl (Subtype.ext rfl))
  · exact Or.inr (Or.inr (Subtype.ext rfl))

private lemma univ_sampleSpace :
    (Finset.univ : Finset SampleSpace) = insert sampleZero (insert sampleOne {sampleTwo}) := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact sampleSpace_cases x

private lemma card_sampleSpace : Fintype.card SampleSpace = 3 := by
  rw [← Finset.card_univ, univ_sampleSpace,
    Finset.card_insert_of_notMem (by simp [sample_ne_zero_one, sample_ne_zero_two]),
    Finset.card_insert_of_notMem (by simp [sample_ne_one_two]), Finset.card_singleton]

private lemma sum_sampleSpace (f : SampleSpace → ℝ) :
    ∑ x : SampleSpace, f x = f sampleZero + f sampleOne + f sampleTwo := by
  rw [univ_sampleSpace,
    Finset.sum_insert (by simp [sample_ne_zero_one, sample_ne_zero_two]),
    Finset.sum_insert (by simp [sample_ne_one_two]), Finset.sum_singleton, add_assoc]

/-- The empirical measure on the three-point dataset $X = \{0, 1, 2\}$. -/
noncomputable def sampleEmpiricalMeasure : FinProbMeasure SampleSpace :=
  empiricalMeasure SampleSpace

/-- Unfolding formula for `sampleEmpiricalMeasure`. -/
lemma sampleEmpiricalMeasure_def : sampleEmpiricalMeasure = empiricalMeasure SampleSpace := rfl

/-- Each point of $X = \{0, 1, 2\}$ receives empirical mass $1/3$. -/
theorem sampleEmpiricalMeasure_singleton (x : SampleSpace) :
    sampleEmpiricalMeasure {x} = 1 / 3 := by
  rw [sampleEmpiricalMeasure_def, empiricalMeasure_singleton, card_sampleSpace]
  norm_num

/-- The induced vertex distribution $\nu$ in the three-point worked example. -/
noncomputable def sampleVertexDist : FinProbMeasure (Fin 2) :=
  vertexDistribution sampleEmpiricalMeasure
    (uniformKernelOfLandmark sampleLandmarks 2 isLandmarkFamily_sample)

/-- Unfolding formula for `sampleVertexDist`. -/
lemma sampleVertexDist_def :
    sampleVertexDist = vertexDistribution sampleEmpiricalMeasure
      (uniformKernelOfLandmark sampleLandmarks 2 isLandmarkFamily_sample) := rfl

/-- The soft overlap matrix $Q$ in the three-point worked example. -/
noncomputable def sampleSoftOverlap : Matrix (Fin 2) (Fin 2) ℝ :=
  softOverlapMatrix sampleEmpiricalMeasure
    (uniformKernelOfLandmark sampleLandmarks 2 isLandmarkFamily_sample)

/-- Unfolding formula for `sampleSoftOverlap`. -/
lemma sampleSoftOverlap_def :
    sampleSoftOverlap = softOverlapMatrix sampleEmpiricalMeasure
      (uniformKernelOfLandmark sampleLandmarks 2 isLandmarkFamily_sample) := rfl

private lemma sample_kernel_values :
    let κ := uniformKernelOfLandmark sampleLandmarks 2 isLandmarkFamily_sample
    κ sampleZero {0} = 1 ∧ κ sampleZero {1} = 0 ∧
      κ sampleOne {0} = 1 / 2 ∧ κ sampleOne {1} = 1 / 2 ∧
      κ sampleTwo {0} = 0 ∧ κ sampleTwo {1} = 1 := by
  have hW := sampleUniformMatrix_entries
  simp only [membershipMatrix_apply] at hW
  exact hW

/-- In the three-point worked example, the induced vertex distribution is $\nu = (1/2, 1/2)$. -/
theorem sampleVertexDist_entries :
    sampleVertexDist {0} = 1 / 2 ∧ sampleVertexDist {1} = 1 / 2 := by
  obtain ⟨h00, h01, h10, h11, h20, h21⟩ := sample_kernel_values
  rw [sampleVertexDist_def, vertexDistribution_apply, vertexDistribution_apply,
    sum_sampleSpace, sum_sampleSpace]
  simp_rw [sampleEmpiricalMeasure_singleton]
  rw [h00, h10, h20, h01, h11, h21]
  constructor <;> norm_num

/-- In the three-point worked example, the soft overlap matrix is
$Q = \begin{pmatrix} 5/12 & 1/12 \\ 1/12 & 5/12 \end{pmatrix}$. -/
theorem sampleSoftOverlap_entries :
    sampleSoftOverlap 0 0 = 5 / 12 ∧ sampleSoftOverlap 0 1 = 1 / 12 ∧
      sampleSoftOverlap 1 0 = 1 / 12 ∧ sampleSoftOverlap 1 1 = 5 / 12 := by
  obtain ⟨h00, h01, h10, h11, h20, h21⟩ := sample_kernel_values
  rw [sampleSoftOverlap_def, softOverlapMatrix_apply, softOverlapMatrix_apply,
    softOverlapMatrix_apply, softOverlapMatrix_apply,
    sum_sampleSpace, sum_sampleSpace, sum_sampleSpace, sum_sampleSpace]
  simp_rw [sampleEmpiricalMeasure_singleton]
  rw [h00, h01, h10, h11, h20, h21]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- In the three-point worked example, every row and column of $Q$ sums to the corresponding
component of $\nu$. -/
theorem sampleSoftOverlap_marginals :
    (∑ j : Fin 2, sampleSoftOverlap 0 j) = sampleVertexDist {0} ∧
      (∑ j : Fin 2, sampleSoftOverlap 1 j) = sampleVertexDist {1} ∧
      (∑ i : Fin 2, sampleSoftOverlap i 0) = sampleVertexDist {0} ∧
      (∑ i : Fin 2, sampleSoftOverlap i 1) = sampleVertexDist {1} := by
  rw [sampleSoftOverlap_def, sampleVertexDist_def]
  simp only [sum_softOverlapMatrix_row, sum_softOverlapMatrix_col, vertexWeight_apply, and_self]

/-- In the three-point worked example, the entries of $Q$ sum to $1$. -/
theorem sampleSoftOverlap_total_sum :
    (∑ i : Fin 2, ∑ j : Fin 2, sampleSoftOverlap i j) = 1 := by
  rw [sampleSoftOverlap_def, sum_softOverlapMatrix_eq_one]

/-- In the three-point worked example, the classical Ball Mapper overlap count between $C_0$ and
$C_1$ is $m_{01} = 1$. -/
theorem sample_classicalOverlapCount_zero_one :
    classicalOverlapCount sampleLandmarks 2 0 1 = 1 := by
  classical
  rw [classicalOverlapCount_eq_card]
  have hfilter :
      (Finset.univ.filter fun x : SampleSpace ↦
        x ∈ coverBall sampleLandmarks 2 0 ∧ x ∈ coverBall sampleLandmarks 2 1) =
      {sampleOne} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases sampleSpace_cases x with rfl | rfl | rfl
    · simp only [sample_ne_zero_one, iff_false, not_and]
      intro _ h01
      rw [mem_coverBall_iff, sampleLandmarks_one, Subtype.dist_eq, Real.dist_eq,
        sampleTwo_val, sampleZero_val] at h01
      norm_num at h01
    · simp only [iff_true]
      constructor
      · rw [mem_coverBall_iff, sampleLandmarks_zero, Subtype.dist_eq, Real.dist_eq,
          sampleZero_val, sampleOne_val]
        norm_num
      · rw [mem_coverBall_iff, sampleLandmarks_one, Subtype.dist_eq, Real.dist_eq,
          sampleTwo_val, sampleOne_val]
        norm_num
    · simp only [sample_ne_one_two.symm, iff_false, not_and]
      intro h20 _
      rw [mem_coverBall_iff, sampleLandmarks_zero, Subtype.dist_eq, Real.dist_eq,
        sampleZero_val, sampleTwo_val] at h20
      norm_num at h20
  rw [hfilter, Finset.card_singleton]

/-- In the three-point worked example, $Q_{01} = 1/12 \ne 1 = m_{01}$, witnessing that $Q$ is a
normalized joint probability distribution rather than a rescaled overlap count. -/
theorem sampleSoftOverlap_zero_one_ne_classical :
    sampleSoftOverlap 0 1 = 1 / 12 ∧
      sampleSoftOverlap 0 1 ≠ (classicalOverlapCount sampleLandmarks 2 0 1 : ℝ) ∧
      sampleSoftOverlap 0 1 ≠ 1 := by
  have hq : sampleSoftOverlap 0 1 = 1 / 12 := sampleSoftOverlap_entries.2.1
  have hm : (classicalOverlapCount sampleLandmarks 2 0 1 : ℝ) = 1 := by
    rw [sample_classicalOverlapCount_zero_one, Nat.cast_one]
  refine ⟨hq, ?_, ?_⟩ <;> linarith

end MinimalWorkedExample

end Papers.arxiv_2608_11397
