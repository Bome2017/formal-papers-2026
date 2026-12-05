module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishakh Bhattacharya, Arijit Chakrabarty,
   Rajat Subhra Hazra, "The Generalized Friendship Paradox for Eigenvectors", arXiv:2607.19549,
   https://arxiv.org/abs/2607.19549. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19549/README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint

/-!
# Setup, Finite-Graph Eigen Friendship Paradox, and Graphon Random-Graph Models

This module formalizes the finite-graph and graphon-limit foundations of *The Generalized Friendship
Paradox for Eigenvectors* (`arXiv:2607.19549v1`) on canonical `SimpleGraph`,
`TauCeti.DenseGraphLimits.Graphon`, `TauCeti.integralOperatorLp`, and `ProbabilityTheory.Kernel`
carriers:

1. **Finite-graph eigen-friendship bias and Lemma 2.1**:
   vertex bias `efpBias`, mean bias `avgEfpBias`, row-stochastic transition matrix
   `transitionMatrix`, empirical distribution `efpEmpiricalMeasure`, normalized principal
   eigenvector `principalEigenvector`, and the proof that connected graphs on at least two vertices
   satisfy `0 ≤ avgEfpBias G r` with equality iff `G` is regular.
2. **Continuous graphon degree functional, integral operator, and limiting law**:
   `gridPoint`, `degreeFun`, symmetric bounded linear integral operator `kernelOp` / `graphonOp`
   on `Lp ℝ 2 (volume : Measure I)`, and limiting bias function `limitBiasFn` / `limitBiasMeasure`.
3. **Inhomogeneous random graph Models A and B**:
   canonical edge-Boolean measurable equivalence `edgeGraphEquiv` and `inhomogeneousGraphMeasure`,
   `IsModelA` with canonical witness `modelACanonicalMeasure`, order statistics `orderStat`,
   `IsIIDUniform`, `IsModelBKernel` with canonical Markov kernel `modelBEdgeKernel`, and sparsity
   condition `IsSparseSequence`.

## Source correspondence

- `EFP_Arxiv1.tex` (`arXiv:2607.19549v1`), Section 2 and Section 3:
  - Eq. (2.1)–(2.5): `efpBias`, `avgEfpBias`, `transitionMatrix`,
    `avgEfpBias_nonneg_iff_inner_transition`, `efpBias_eq_lambda_div_degree_sub`,
    `efpEmpiricalMeasure`, `principalEigenvector`.
  - Lemma 2.1: `connected_avgEfpBias_nonneg`,
    `connected_avgEfpBias_eq_zero_iff_regular`.
  - Models A & B, $K(x)$, and Eq. (2.6):
    `degreeFun`, `kernelOp`, `graphonOp`, `IsModelA`, `modelACanonicalMeasure`, `orderStat`,
    `IsIIDUniform`, `IsModelBKernel`, `modelBEdgeKernel`, `IsSparseSequence`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal unitInterval

namespace Papers.arxiv_2607_19549

/-! ### 1. Finite-Graph Eigen-Friendship Bias and Lemma 2.1 -/

section FiniteGraphEFP

variable {V : Type*} [Fintype V]

/-- The eigen-friendship bias `\Delta_{i,n}^E` of vertex `i` in a finite simple graph `G` with
respect to a vertex attribute vector `r : V → ℝ` (Eq. (2.1)). -/
def efpBias (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) (i : V) : ℝ :=
  if G.degree i = 0 then 0 else (G.adjMatrix ℝ *ᵥ r) i / (G.degree i : ℝ) - r i

/-- Definitional unfolding of `efpBias`. -/
theorem efpBias_def (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) (i : V) :
    efpBias G r i =
      if G.degree i = 0 then 0 else (G.adjMatrix ℝ *ᵥ r) i / (G.degree i : ℝ) - r i :=
  rfl

/-- Evaluation of `efpBias` at an isolated vertex (`G.degree i = 0`). -/
@[simp]
theorem efpBias_of_degree_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℝ} {i : V}
    (hi : G.degree i = 0) : efpBias G r i = 0 := by
  simp [efpBias_def, hi]

/-- Evaluation of `efpBias` at a non-isolated vertex (`G.degree i ≠ 0`). -/
theorem efpBias_of_degree_ne_zero {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℝ} {i : V}
    (hi : G.degree i ≠ 0) :
    efpBias G r i = (G.adjMatrix ℝ *ᵥ r) i / (G.degree i : ℝ) - r i := by
  simp [efpBias_def, hi]

/-- The average eigen-friendship bias `\Delta_{[n]}^E` of a finite simple graph `G` (Eq. (2.2)). -/
def avgEfpBias (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, efpBias G r i

/-- Definitional unfolding of `avgEfpBias`. -/
theorem avgEfpBias_def (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) :
    avgEfpBias G r = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, efpBias G r i :=
  rfl

/-- Row-stochastic transition matrix `C_{ij} = (A_{ij} / d_i) 1_{d_i > 0}` of a simple graph. -/
def transitionMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j ↦ if G.degree i = 0 then 0 else G.adjMatrix ℝ i j / (G.degree i : ℝ)

/-- Definitional unfolding of `transitionMatrix`. -/
theorem transitionMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    transitionMatrix G i j = if G.degree i = 0 then 0 else G.adjMatrix ℝ i j / (G.degree i : ℝ) :=
  rfl

/-- When vertex `i` has positive degree, `efpBias G r i = (C *ᵥ r) i - r i`. -/
theorem efpBias_eq_transition_sub {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℝ} {i : V}
    (hi : G.degree i ≠ 0) :
    efpBias G r i = (transitionMatrix G *ᵥ r) i - r i := by
  rw [efpBias_of_degree_ne_zero hi, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  congr 1
  simp only [transitionMatrix_def, hi, ↓reduceIte, div_mul_eq_mul_div, ← Finset.sum_div]

/-- Equivalence `⟨1, C r⟩ ≥ ⟨1, r⟩ ↔ avgEfpBias G r ≥ 0` when all vertices have nonzero degree
(Eq. (2.3)). -/
theorem avgEfpBias_nonneg_iff_inner_transition [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ i, G.degree i ≠ 0) (r : V → ℝ) :
    Function.const V (1 : ℝ) ⬝ᵥ r ≤ Function.const V (1 : ℝ) ⬝ᵥ (transitionMatrix G *ᵥ r) ↔
      0 ≤ avgEfpBias G r := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ i : V, efpBias G r i =
      Function.const V (1 : ℝ) ⬝ᵥ (transitionMatrix G *ᵥ r) -
        Function.const V (1 : ℝ) ⬝ᵥ r := by
    simp_rw [efpBias_eq_transition_sub (hdeg _), Finset.sum_sub_distrib, dotProduct,
      Function.const_apply, one_mul]
  rw [avgEfpBias_def, hsum, mul_nonneg_iff_of_pos_left (inv_pos.mpr hcard), sub_nonneg]

/-- When `r` is an eigenvector of `G.adjMatrix ℝ` with eigenvalue `μ` and `G.degree i ≠ 0`,
`efpBias G r i = (μ / d_i - 1) * r i` (Eq. (2.4)). -/
theorem efpBias_eq_lambda_div_degree_sub {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℝ}
    {μ : ℝ} (heig : G.adjMatrix ℝ *ᵥ r = μ • r) {i : V} (hi : G.degree i ≠ 0) :
    efpBias G r i = (μ / (G.degree i : ℝ) - 1) * r i := by
  rw [efpBias_of_degree_ne_zero hi, heig, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every vertex in a connected finite simple graph on at least two vertices has positive degree. -/
theorem Connected.degree_ne_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (i : V) : G.degree i ≠ 0 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨w⟩ := hG i j
  cases w with
  | nil => exact absurd rfl hij
  | cons hadj _ =>
    exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset i _).mpr hadj⟩)

/-- Canonical empirical distribution `\mu_n^E = n⁻¹ ∑ δ_{\Delta_{i,n}^E}` as a
`ProbabilityMeasure ℝ` (Eq. (2.5)). -/
def efpEmpiricalMeasure [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) :
    ProbabilityMeasure ℝ where
  val := ((Fintype.card V : ℝ≥0∞)⁻¹) • ∑ i : V, Measure.dirac (efpBias G r i)
  property := by
    refine ⟨?_⟩
    have huniv : ∀ s : Finset V,
        (∑ i ∈ s, Measure.dirac (efpBias G r i)) Set.univ = (s.card : ℝ≥0∞) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_univ, Pi.one_apply, ih, Finset.card_insert_of_notMem ha, Nat.cast_add,
          Nat.cast_one, add_comm]
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, huniv Finset.univ, Finset.card_univ]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top (Fintype.card V))

/-- Integral of any function against `efpEmpiricalMeasure G r` equals the average over vertices. -/
@[simp]
theorem integral_efpEmpiricalMeasure [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(efpEmpiricalMeasure G r : Measure ℝ) =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f (efpBias G r i) := by
  have hval : (efpEmpiricalMeasure G r : Measure ℝ) =
      ((Fintype.card V : ℝ≥0∞)⁻¹) • ∑ i : V, Measure.dirac (efpBias G r i) := rfl
  have hint_sum : ∀ s : Finset V,
      Integrable f (∑ i ∈ s, Measure.dirac (efpBias G r i)) ∧
        ∫ t, f t ∂(∑ i ∈ s, Measure.dirac (efpBias G r i)) = ∑ i ∈ s, f (efpBias G r i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hdir : Integrable f (Measure.dirac (efpBias G r a)) := integrable_dirac eNorm_lt_top
      refine ⟨hdir.add_measure ih.1, ?_⟩
      rw [integral_add_measure hdir ih.1, integral_dirac, ih.2]
  rw [hval, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    (hint_sum Finset.univ).2, smul_eq_mul]

/-- Canonical nonnegative principal eigenvector of `G.adjMatrix ℝ` scaled so that
`(Fintype.card V : ℝ)⁻¹ * ∑ i, (r i) ^ 2 = 1`. -/
def principalEigenvector [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ :=
  Real.sqrt (Fintype.card V : ℝ) •
    G.exists_unit_nonneg_eigenvector_adjSpectralRadius.choose

private lemma principalEigenvector_spec [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ i, 0 ≤ principalEigenvector G i) ∧
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, (principalEigenvector G i) ^ 2 = 1 ∧
      G.adjMatrix ℝ *ᵥ principalEigenvector G = G.adjSpectralRadius • principalEigenvector G := by
  obtain ⟨hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius.choose_spec
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hs_nn : 0 ≤ Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_nonneg _
  refine ⟨fun i ↦ mul_nonneg hs_nn (hv_nn i), ?_, ?_⟩
  · have hv_sq :
        ∑ i : V, (G.exists_unit_nonneg_eigenvector_adjSpectralRadius.choose i) ^ 2 = 1 := by
      simpa only [dotProduct, sq] using hv1
    simp only [principalEigenvector, Pi.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt hcard.le, ← Finset.mul_sum, hv_sq, mul_one, inv_mul_cancel₀ hcard.ne']
  · rw [principalEigenvector, Matrix.mulVec_smul, heig, smul_comm]

theorem principalEigenvector_nonneg [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) : 0 ≤ principalEigenvector G i :=
  (principalEigenvector_spec G).1 i

theorem principalEigenvector_l2_norm [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, (principalEigenvector G i) ^ 2 = 1 :=
  (principalEigenvector_spec G).2.1

theorem principalEigenvector_mulVec [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℝ *ᵥ principalEigenvector G = G.adjSpectralRadius • principalEigenvector G :=
  (principalEigenvector_spec G).2.2

theorem principalEigenvector_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (i : V) : 0 < @principalEigenvector V _ hG.nonempty G _ i := by
  have hne : @principalEigenvector V _ hG.nonempty G _ ≠ 0 := by
    intro h0
    have hsum := @principalEigenvector_l2_norm V _ hG.nonempty G _
    rw [h0] at hsum
    simp at hsum
  exact hG.pos_of_adjMatrix_mulVec_eq_smul (@principalEigenvector_nonneg V _ hG.nonempty G _) hne
    (@principalEigenvector_mulVec V _ hG.nonempty G _) i

private lemma sum_mul_sq_eq_iff_const_ratio {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hg_pos : ∀ i ∈ s, 0 < g i) :
    (∑ i ∈ s, f i * g i) ^ 2 = (∑ i ∈ s, f i ^ 2) * ∑ i ∈ s, g i ^ 2 ↔
      ∀ i ∈ s, ∀ j ∈ s, f i / g i = f j / g j := by
  have hid : (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) - (∑ i ∈ s, f i * g i) ^ 2 =
      ((2 : ℝ)⁻¹) * ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 := by
    have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
        2 * ((∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ i ∈ s, ∑ j ∈ s, (f i * g j) ^ 2 =
          (∑ i ∈ s, f i ^ 2) * ∑ j ∈ s, g j ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      have h2 : ∑ i ∈ s, ∑ j ∈ s, 2 * (f i * g j) * (f j * g i) =
          2 * (∑ i ∈ s, f i * g i) ^ 2 := by
        have hterm : ∀ i j : ι, 2 * (f i * g j) * (f j * g i) =
            2 * ((f i * g i) * (f j * g j)) := fun i j ↦ by ring
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      have h3 : ∑ i ∈ s, ∑ j ∈ s, (f j * g i) ^ 2 =
          (∑ j ∈ s, f j ^ 2) * ∑ i ∈ s, g i ^ 2 := by
        rw [Finset.sum_comm]
        simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [h1, h2, h3]
      ring
    rw [hexp]
    ring
  constructor
  · intro heq i hi j hj
    have hzero : ∑ a ∈ s, ∑ b ∈ s, (f a * g b - f b * g a) ^ 2 = 0 := by
      have hsub0 : (∑ a ∈ s, f a ^ 2) * (∑ b ∈ s, g b ^ 2) - (∑ a ∈ s, f a * g a) ^ 2 = 0 :=
        sub_eq_zero.mpr heq.symm
      linarith
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hzero i hi
    have hb := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp ha j hj
    have hfg : f i * g j = f j * g i := sub_eq_zero.mp (sq_eq_zero_iff.mp hb)
    exact (div_eq_div_iff (hg_pos i hi).ne' (hg_pos j hj).ne').mpr hfg
  · intro hratio
    have hzero : ∀ i ∈ s, ∀ j ∈ s, (f i * g j - f j * g i) ^ 2 = 0 := by
      intro i hi j hj
      have hfg := (div_eq_div_iff (hg_pos i hi).ne' (hg_pos j hj).ne').mp (hratio i hi j hj)
      rw [sub_eq_zero.mpr hfg, sq, mul_zero]
    have hsum0 : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ hzero i hi j hj
    rw [hsum0, mul_zero] at hid
    exact (sub_eq_zero.mp hid).symm

/-- **Lemma 2.1, inequality part**: For any connected finite simple graph `G` with
at least two vertices and any nonnegative nonzero eigenvector `r` of `G.adjMatrix ℝ`, the average
eigen-friendship bias satisfies `0 ≤ avgEfpBias G r`. -/
theorem connected_avgEfpBias_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) {r : V → ℝ} {μ : ℝ}
    (hr_nn : ∀ i, 0 ≤ r i) (hr_ne : r ≠ 0) (heig : G.adjMatrix ℝ *ᵥ r = μ • r) :
    0 ≤ avgEfpBias G r := by
  have : Nonempty V := hG.nonempty
  have hdeg : ∀ i : V, 0 < (G.degree i : ℝ) := fun i ↦
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Connected.degree_ne_zero hG hcard i))
  have hr_pos : ∀ i : V, 0 < r i := hG.pos_of_adjMatrix_mulVec_eq_smul hr_nn hr_ne heig
  have hμ_eq : μ = G.adjSpectralRadius :=
    hG.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hr_nn hr_ne heig
  have hsymm : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix (α := ℝ)
  have hrd : ∑ i : V, r i * (G.degree i : ℝ) = μ * ∑ i : V, r i := by
    have h1 : (G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ)) = fun i ↦ (G.degree i : ℝ) := by
      ext i
      rw [SimpleGraph.adjMatrix_mulVec_const_apply, mul_one]
    calc ∑ i : V, r i * (G.degree i : ℝ)
        = r ⬝ᵥ (G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ)) := by
            simp only [dotProduct, h1]
      _ = (G.adjMatrix ℝ *ᵥ r) ⬝ᵥ Function.const V (1 : ℝ) := by
            rw [hsymm.dotProduct_mulVec_comm, dotProduct_comm]
      _ = (μ • r) ⬝ᵥ Function.const V (1 : ℝ) := by rw [heig]
      _ = μ * ∑ i : V, r i := by
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Function.const_apply, mul_one,
              ← Finset.mul_sum]
  let a : V → ℝ := fun i ↦ Real.sqrt (r i * (G.degree i : ℝ))
  let b : V → ℝ := fun i ↦ Real.sqrt (r i / (G.degree i : ℝ))
  have hab : ∑ i : V, a i * b i = ∑ i : V, r i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [a, b]
    rw [← Real.sqrt_mul (mul_nonneg (hr_pos i).le (hdeg i).le)]
    have hmul : r i * (G.degree i : ℝ) * (r i / (G.degree i : ℝ)) = (r i) ^ 2 := by
      field_simp [(hdeg i).ne']
    rw [hmul, Real.sqrt_sq (hr_pos i).le]
  have ha2 : ∑ i : V, a i ^ 2 = μ * ∑ i : V, r i := by
    rw [← hrd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.sq_sqrt (mul_nonneg (hr_pos i).le (hdeg i).le)
  have hb2 : ∑ i : V, b i ^ 2 = ∑ i : V, r i / (G.degree i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.sq_sqrt (div_nonneg (hr_pos i).le (hdeg i).le)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) a b
  rw [hab, ha2, hb2] at hcs
  have hsum_r_pos : 0 < ∑ i : V, r i :=
    Finset.sum_pos (fun i _ ↦ hr_pos i) Finset.univ_nonempty
  have hkey : ∑ i : V, r i ≤ μ * ∑ i : V, r i / (G.degree i : ℝ) := by
    nlinarith
  have hbias_sum : ∑ i : V, efpBias G r i =
      μ * (∑ i : V, r i / (G.degree i : ℝ)) - ∑ i : V, r i := by
    have hpt : ∀ i : V, efpBias G r i = μ * (r i / (G.degree i : ℝ)) - r i := fun i ↦ by
      rw [efpBias_eq_lambda_div_degree_sub heig (Connected.degree_ne_zero hG hcard i)]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [avgEfpBias_def, hbias_sum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sub_nonneg.mpr hkey)

/-- **Lemma 2.1, equality characterization**: Under the hypotheses of
`connected_avgEfpBias_nonneg`, equality `avgEfpBias G r = 0` holds if and only if `G` is regular
(all vertices have the same degree). -/
theorem connected_avgEfpBias_eq_zero_iff_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) {r : V → ℝ} {μ : ℝ}
    (hr_nn : ∀ i, 0 ≤ r i) (hr_ne : r ≠ 0) (heig : G.adjMatrix ℝ *ᵥ r = μ • r) :
    avgEfpBias G r = 0 ↔ ∃ d : ℕ, G.IsRegularOfDegree d := by
  have : Nonempty V := hG.nonempty
  have hdeg : ∀ i : V, 0 < (G.degree i : ℝ) := fun i ↦
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Connected.degree_ne_zero hG hcard i))
  have hr_pos : ∀ i : V, 0 < r i := hG.pos_of_adjMatrix_mulVec_eq_smul hr_nn hr_ne heig
  have hsymm : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix (α := ℝ)
  have hrd : ∑ i : V, r i * (G.degree i : ℝ) = μ * ∑ i : V, r i := by
    have h1 : (G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ)) = fun i ↦ (G.degree i : ℝ) := by
      ext i
      rw [SimpleGraph.adjMatrix_mulVec_const_apply, mul_one]
    calc ∑ i : V, r i * (G.degree i : ℝ)
        = r ⬝ᵥ (G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ)) := by simp only [dotProduct, h1]
      _ = (G.adjMatrix ℝ *ᵥ r) ⬝ᵥ Function.const V (1 : ℝ) := by
            rw [hsymm.dotProduct_mulVec_comm, dotProduct_comm]
      _ = μ * ∑ i : V, r i := by
            rw [heig]
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Function.const_apply, mul_one,
              ← Finset.mul_sum]
  let a : V → ℝ := fun i ↦ Real.sqrt (r i * (G.degree i : ℝ))
  let b : V → ℝ := fun i ↦ Real.sqrt (r i / (G.degree i : ℝ))
  have hb_pos : ∀ i ∈ (Finset.univ : Finset V), 0 < b i := fun i _ ↦
    Real.sqrt_pos.mpr (div_pos (hr_pos i) (hdeg i))
  have hab : ∑ i : V, a i * b i = ∑ i : V, r i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [a, b]
    rw [← Real.sqrt_mul (mul_nonneg (hr_pos i).le (hdeg i).le)]
    have hmul : r i * (G.degree i : ℝ) * (r i / (G.degree i : ℝ)) = (r i) ^ 2 := by
      field_simp [(hdeg i).ne']
    rw [hmul, Real.sqrt_sq (hr_pos i).le]
  have ha2 : ∑ i : V, a i ^ 2 = μ * ∑ i : V, r i := by
    rw [← hrd]
    exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (mul_nonneg (hr_pos i).le (hdeg i).le)
  have hb2 : ∑ i : V, b i ^ 2 = ∑ i : V, r i / (G.degree i : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (div_nonneg (hr_pos i).le (hdeg i).le)
  have hsum_r_pos : 0 < ∑ i : V, r i :=
    Finset.sum_pos (fun i _ ↦ hr_pos i) Finset.univ_nonempty
  have hbias_sum : ∑ i : V, efpBias G r i =
      μ * (∑ i : V, r i / (G.degree i : ℝ)) - ∑ i : V, r i := by
    have hpt : ∀ i : V, efpBias G r i = μ * (r i / (G.degree i : ℝ)) - r i := fun i ↦ by
      rw [efpBias_eq_lambda_div_degree_sub heig (Connected.degree_ne_zero hG hcard i)]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro hzero
    rw [avgEfpBias_def, hbias_sum, mul_eq_zero, inv_eq_zero] at hzero
    have hsub0 : μ * (∑ i : V, r i / (G.degree i : ℝ)) = ∑ i : V, r i :=
      sub_eq_zero.mp (hzero.resolve_left hcard_pos.ne')
    have hcs_eq : (∑ i : V, a i * b i) ^ 2 = (∑ i : V, a i ^ 2) * ∑ i : V, b i ^ 2 := by
      rw [hab, ha2, hb2]
      calc (∑ i : V, r i) ^ 2
          = (∑ i : V, r i) * (μ * ∑ i : V, r i / (G.degree i : ℝ)) := by rw [hsub0, sq]
        _ = (μ * ∑ i : V, r i) * ∑ i : V, r i / (G.degree i : ℝ) := by ring
    have hratio := (sum_mul_sq_eq_iff_const_ratio Finset.univ hb_pos).mp hcs_eq
    obtain ⟨i₀⟩ := ‹Nonempty V›
    refine ⟨G.degree i₀, fun i ↦ ?_⟩
    have hr_ij := hratio i (Finset.mem_univ i) i₀ (Finset.mem_univ i₀)
    have hdiv_eq : (G.degree i : ℝ) = (G.degree i₀ : ℝ) := by
      have hsq_eq : (a i / b i) ^ 2 = (a i₀ / b i₀) ^ 2 := congrArg (· ^ 2) hr_ij
      have hval (j : V) : (a j / b j) ^ 2 = (G.degree j : ℝ) ^ 2 := by
        dsimp only [a, b]
        rw [div_pow, Real.sq_sqrt (mul_nonneg (hr_pos j).le (hdeg j).le),
          Real.sq_sqrt (div_nonneg (hr_pos j).le (hdeg j).le),
          div_div_eq_mul_div, mul_assoc, mul_comm (r j), sq]
        exact mul_div_cancel_right₀ _ (hr_pos j).ne'
      rw [hval i, hval i₀] at hsq_eq
      exact (sq_eq_sq₀ (hdeg i).le (hdeg i₀).le).mp hsq_eq
    exact Nat.cast_injective hdiv_eq
  · rintro ⟨d, hd⟩
    have hd_pos : 0 < (d : ℝ) := by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      have hi₀ := hd i₀
      have h0 := hdeg i₀
      rw [hi₀] at h0
      exact h0
    have hr_const : G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ) =
        (d : ℝ) • Function.const V (1 : ℝ) := by
      ext i
      rw [SimpleGraph.adjMatrix_mulVec_const_apply_of_regular hd, mul_one, Pi.smul_apply,
        Function.const_apply, smul_eq_mul, mul_one]
    have hconst_ne : (Function.const V (1 : ℝ)) ≠ 0 := by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      exact Function.ne_iff.mpr ⟨i₀, by simp⟩
    have hμ_d : μ = (d : ℝ) := by
      have h1 := hG.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hr_nn hr_ne heig
      have h2 := hG.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
        (fun _ ↦ zero_le_one) hconst_ne hr_const
      exact h1.trans h2.symm
    rw [avgEfpBias_def, hbias_sum]
    have hdeg_eq : ∀ i : V, (G.degree i : ℝ) = (d : ℝ) := fun i ↦ by rw [hd i]
    simp_rw [hdeg_eq, hμ_d, ← Finset.sum_div]
    rw [mul_div_cancel₀ _ hd_pos.ne', sub_self, mul_zero]

/-- Specialization of Lemma 2.1 to the canonical `principalEigenvector`. -/
theorem connected_avgEfpBias_principalEigenvector_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 ≤ avgEfpBias G (@principalEigenvector V _ hG.nonempty G _) := by
  have hne : @principalEigenvector V _ hG.nonempty G _ ≠ 0 := fun h0 ↦ by
    have hpos := principalEigenvector_pos_of_connected hG hG.nonempty.some
    rw [h0] at hpos
    simp at hpos
  exact connected_avgEfpBias_nonneg hG hcard (@principalEigenvector_nonneg V _ hG.nonempty G _) hne
    (@principalEigenvector_mulVec V _ hG.nonempty G _)

end FiniteGraphEFP

/-! ### 2. Continuous Graphon Degree Functional, Integral Operator, and Limiting Law -/

section ContinuousGraphon

/-- Canonical grid point `((i : ℝ) + 1) / n ∈ I` for `i : Fin n` (`NeZero n`). -/
def gridPoint (n : ℕ) [NeZero n] (i : Fin n) : I :=
  ⟨((i : ℝ) + 1) / n, by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hi : (i : ℕ) + 1 ≤ n := i.isLt
    constructor
    · positivity
    · rw [div_le_one hn]
      exact_mod_cast hi⟩

@[simp]
theorem coe_gridPoint (n : ℕ) [NeZero n] (i : Fin n) :
    (gridPoint n i : ℝ) = ((i : ℝ) + 1) / n := rfl

open TauCeti.DenseGraphLimits

/-- The degree functional `K(x) = ∫ y : I, W x y ∂volume` of a unit-interval graphon `W`. -/
def degreeFun (W : Graphon I (volume : Measure I)) (x : I) : ℝ :=
  ∫ y : I, W x y

/-- Definitional unfolding of `degreeFun`. -/
theorem degreeFun_def (W : Graphon I (volume : Measure I)) (x : I) :
    degreeFun W x = ∫ y : I, W x y := rfl

theorem degreeFun_nonneg (W : Graphon I (volume : Measure I)) (x : I) : 0 ≤ degreeFun W x :=
  integral_nonneg fun y ↦ W.nonneg x y

theorem degreeFun_le_one (W : Graphon I (volume : Measure I)) (x : I) : degreeFun W x ≤ 1 := by
  have hmeas : AEStronglyMeasurable (fun y : I ↦ W x y) volume :=
    (W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hint : Integrable (fun y : I ↦ W x y) volume :=
    Integrable.of_bound hmeas 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg x y)]
      exact W.le_one x y)
  calc degreeFun W x = ∫ y : I, W x y := rfl
    _ ≤ ∫ _y : I, (1 : ℝ) := integral_mono hint (integrable_const 1) fun y ↦ W.le_one x y
    _ = 1 := by simp

/-- Continuity of `degreeFun W` when `W` is jointly continuous on `I × I`. -/
theorem continuous_degreeFun {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ))) : Continuous (degreeFun W) := by
  refine continuous_of_dominated (F := fun x y ↦ W x y) (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
  · exact fun x ↦ (hW.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine fun x ↦ ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg x y)]
    exact W.le_one x y
  · exact integrable_const 1
  · exact ae_of_all _ fun y ↦ hW.comp (continuous_id.prodMk continuous_const)

@[fun_prop]
theorem measurable_degreeFun (W : Graphon I (volume : Measure I)) : Measurable (degreeFun W) := by
  have hm : Measurable (fun p : I × I ↦ W p.1 p.2) := W.measurable
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem integral_degreeFun (W : Graphon I (volume : Measure I)) :
    ∫ x : I, degreeFun W x = ∫ p : I × I, W p.1 p.2 := by
  exact (integral_prod (fun p : I × I ↦ W p.1 p.2) W.toSymmKernel.integrable_uncurry).symm

/-- Scalar multiplication operator kernel `y ↦ (M x y) • id` for `TauCeti.integralOperatorLp`. -/
def kernelOpKernel (M : SymmKernel I (volume : Measure I)) :
    I → I → (ℝ →L[ℝ] ℝ) :=
  fun x y ↦ (M x y) • ContinuousLinearMap.id ℝ ℝ

lemma kernelOpKernel_aestronglyMeasurable (M : SymmKernel I (volume : Measure I)) :
    AEStronglyMeasurable (Function.uncurry (kernelOpKernel M))
      ((volume : Measure I).prod (volume : Measure I)) := by
  have hm : Measurable (fun p : I × I ↦ M p.1 p.2) := M.measurable
  exact (hm.stronglyMeasurable.aestronglyMeasurable.smul continuous_const.aestronglyMeasurable)

lemma kernelOpKernel_norm_bound (M : SymmKernel I (volume : Measure I)) :
    ∃ C : ℝ≥0, ∀ x y : I, ‖kernelOpKernel M x y‖ ≤ C := by
  obtain ⟨B, hB⟩ := M.exists_bound
  refine ⟨⟨max B 0, le_max_right B 0⟩, fun x y ↦ ?_⟩
  simp only [kernelOpKernel, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id,
    mul_one]
  exact (hB x y).trans (le_max_left B 0)

lemma kernelOpKernel_row_bound (M : SymmKernel I (volume : Measure I)) :
    let C := (kernelOpKernel_norm_bound M).choose
    ∀ᵐ x ∂(volume : Measure I), ∫⁻ y : I, ‖kernelOpKernel M x y‖ₑ ∂volume ≤ C := by
  let C := (kernelOpKernel_norm_bound M).choose
  have hC := (kernelOpKernel_norm_bound M).choose_spec
  refine ae_of_all _ fun x ↦ ?_
  calc ∫⁻ y : I, ‖kernelOpKernel M x y‖ₑ ∂volume
      ≤ ∫⁻ _y : I, (C : ℝ≥0∞) ∂volume := by
        refine lintegral_mono fun y ↦ ?_
        rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe]
        exact hC x y
    _ = C := by simp

lemma kernelOpKernel_col_bound (M : SymmKernel I (volume : Measure I)) :
    let C := (kernelOpKernel_norm_bound M).choose
    ∀ᵐ y ∂(volume : Measure I), ∫⁻ x : I, ‖kernelOpKernel M x y‖ₑ ∂volume ≤ C := by
  let C := (kernelOpKernel_norm_bound M).choose
  have hC := (kernelOpKernel_norm_bound M).choose_spec
  refine ae_of_all _ fun y ↦ ?_
  calc ∫⁻ x : I, ‖kernelOpKernel M x y‖ₑ ∂volume
      ≤ ∫⁻ _x : I, (C : ℝ≥0∞) ∂volume := by
        refine lintegral_mono fun x ↦ ?_
        rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe]
        exact hC x y
    _ = C := by simp

/-- The bounded linear integral operator `T_M : L²(I) →L[ℝ] L²(I)` associated with a symmetric
kernel `M` via `TauCeti.integralOperatorLp` (Eq. (2.6)). -/
def kernelOp (M : SymmKernel I (volume : Measure I)) :
    Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I) :=
  TauCeti.integralOperatorLp (kernelOpKernel M) 2 (kernelOpKernel_aestronglyMeasurable M)
    (kernelOpKernel_row_bound M) (kernelOpKernel_col_bound M)

/-- The integral operator `T_W : L²(I) →L[ℝ] L²(I)` of a graphon `W`. -/
def graphonOp (W : Graphon I (volume : Measure I)) :
    Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I) :=
  kernelOp W.toSymmKernel

/-- Pointwise a.e. action of `kernelOp M` on `u ∈ L²(I)`. -/
theorem coeFn_kernelOp (M : SymmKernel I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    kernelOp M u =ᵐ[volume] fun x : I ↦ ∫ y : I, M x y * u y := by
  filter_upwards [TauCeti.coeFn_integralOperatorLp (K := kernelOpKernel M) (p := 2) u]
    with x hx
  simpa [kernelOp, kernelOpKernel] using hx

/-- Pointwise a.e. action of `graphonOp W` on `u ∈ L²(I)`. -/
theorem coeFn_graphonOp (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    graphonOp W u =ᵐ[volume] fun x : I ↦ ∫ y : I, W x y * u y :=
  coeFn_kernelOp W.toSymmKernel u

/-- `kernelOp M` is a self-adjoint (symmetric) bounded linear operator on `L²(I)`. -/
theorem isSymmetric_kernelOp (M : SymmKernel I (volume : Measure I)) :
    (kernelOp M : Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe]
  rw [L2.inner_def, L2.inner_def]
  have h1 : (fun x : I ↦ inner ℝ ((kernelOp M u) x) (v x)) =ᵐ[volume]
      fun x : I ↦ ∫ y : I, M x y * (u y * v x) := by
    filter_upwards [coeFn_kernelOp M u] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    ring
  have h2 : (fun x : I ↦ inner ℝ (u x) ((kernelOp M v) x)) =ᵐ[volume]
      fun y : I ↦ ∫ x : I, M x y * (u y * v x) := by
    filter_upwards [coeFn_kernelOp M v] with y hy
    rw [RCLike.inner_apply, conj_trivial, hy, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [M.symm x y]
    ring
  rw [integral_congr_ae h1, integral_congr_ae h2]
  obtain ⟨B, hB⟩ := M.exists_bound
  have hu2 : MemLp (fun p : I × I ↦ u p.2) 2
      ((volume : Measure I).prod (volume : Measure I)) :=
    (Lp.memLp u).comp_measurePreserving measurePreserving_snd
  have hv2 : MemLp (fun p : I × I ↦ v p.1) 2
      ((volume : Measure I).prod (volume : Measure I)) :=
    (Lp.memLp v).comp_measurePreserving measurePreserving_fst
  have huv : Integrable (fun p : I × I ↦ u p.2 * v p.1)
      ((volume : Measure I).prod (volume : Measure I)) :=
    (hv2.integrable_mul hu2).congr (ae_of_all _ fun p ↦ mul_comm _ _)
  have hint_prod : Integrable (fun p : I × I ↦ M p.1 p.2 * (u p.2 * v p.1))
      ((volume : Measure I).prod (volume : Measure I)) :=
    huv.bdd_mul M.measurable.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hB p.1 p.2)
  exact integral_integral_swap hint_prod

/-- `graphonOp W` is a self-adjoint (symmetric) bounded linear operator on `L²(I)`. -/
theorem isSymmetric_graphonOp (W : Graphon I (volume : Measure I)) :
    (graphonOp W : Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)).IsSymmetric :=
  isSymmetric_kernelOp W.toSymmKernel

/-- Linearity of `kernelOp` in subtraction. -/
theorem kernelOp_sub (M₁ M₂ : SymmKernel I (volume : Measure I)) :
    kernelOp M₁ - kernelOp M₂ = kernelOp (M₁ - M₂) := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (kernelOp M₁ u) (kernelOp M₂ u), coeFn_kernelOp M₁ u,
    coeFn_kernelOp M₂ u, coeFn_kernelOp (M₁ - M₂) u,
    TauCeti.ae_integrable_apply_of_memLp (kernelOpKernel_aestronglyMeasurable M₁)
      (Lp.memLp u) one_le_two (kernelOpKernel_row_bound M₁) (kernelOpKernel_col_bound M₁),
    TauCeti.ae_integrable_apply_of_memLp (kernelOpKernel_aestronglyMeasurable M₂)
      (Lp.memLp u) one_le_two (kernelOpKernel_row_bound M₂) (kernelOpKernel_col_bound M₂)]
    with x hx h₁ h₂ h₁₂ hi₁ hi₂
  have hi₁' : Integrable (fun y : I ↦ M₁ x y * u y) volume := by simpa [kernelOpKernel] using hi₁
  have hi₂' : Integrable (fun y : I ↦ M₂ x y * u y) volume := by simpa [kernelOpKernel] using hi₂
  rw [sub_apply, hx, Pi.sub_apply, h₁, h₂, h₁₂, ← integral_sub hi₁' hi₂']
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [sub_mul]

/-- Scaling of `kernelOp`. -/
theorem kernelOp_smul (c : ℝ) (M : SymmKernel I (volume : Measure I)) :
    c • kernelOp M = kernelOp (c • M) := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [Lp.coeFn_smul c (kernelOp M u), coeFn_kernelOp M u,
    coeFn_kernelOp (c • M) u] with x hx hm hcm
  rw [smul_apply, hx, Pi.smul_apply, smul_eq_mul, hm, hcm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [mul_assoc]

/-- Schur bound for `‖kernelOp M‖`: if `|M x y| ≤ c` everywhere (`0 ≤ c`), then
`‖kernelOp M‖ ≤ c`. -/
theorem norm_kernelOp_le_of_abs_le {M : SymmKernel I (volume : Measure I)} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ x y : I, |M x y| ≤ c) : ‖kernelOp M‖ ≤ c := by
  let cnn : ℝ≥0 := ⟨c, hc⟩
  have hrow : ∀ᵐ x ∂(volume : Measure I), ∫⁻ y : I, ‖kernelOpKernel M x y‖ₑ ∂volume ≤ cnn :=
    ae_of_all _ fun x ↦ by
      calc ∫⁻ y : I, ‖kernelOpKernel M x y‖ₑ ∂volume
          ≤ ∫⁻ _y : I, (cnn : ℝ≥0∞) ∂volume := by
            refine lintegral_mono fun y ↦ ?_
            rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe]
            change ‖(M x y) • ContinuousLinearMap.id ℝ ℝ‖₊ ≤ cnn
            rw [← NNReal.coe_le_coe, coe_nnNorm, norm_smul, Real.norm_eq_abs,
              ContinuousLinearMap.norm_id, mul_one]
            exact hM x y
        _ = cnn := by simp
  have hcol : ∀ᵐ y ∂(volume : Measure I), ∫⁻ x : I, ‖kernelOpKernel M x y‖ₑ ∂volume ≤ cnn :=
    ae_of_all _ fun y ↦ by
      calc ∫⁻ x : I, ‖kernelOpKernel M x y‖ₑ ∂volume
          ≤ ∫⁻ _x : I, (cnn : ℝ≥0∞) ∂volume := by
            refine lintegral_mono fun x ↦ ?_
            rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe]
            change ‖(M x y) • ContinuousLinearMap.id ℝ ℝ‖₊ ≤ cnn
            rw [← NNReal.coe_le_coe, coe_nnNorm, norm_smul, Real.norm_eq_abs,
              ContinuousLinearMap.norm_id, mul_one]
            exact hM x y
        _ = cnn := by simp
  have heq : kernelOp M = TauCeti.integralOperatorLp (kernelOpKernel M) 2
      (kernelOpKernel_aestronglyMeasurable M) hrow hcol := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    filter_upwards [coeFn_kernelOp M u,
      TauCeti.coeFn_integralOperatorLp (K := kernelOpKernel M) (p := 2)
        (hA := hrow) (hB := hcol) u] with x h₁ h₂
    simpa [kernelOpKernel] using h₁.trans h₂.symm
  rw [heq]
  exact (TauCeti.norm_integralOperatorLp_le_max (K := kernelOpKernel M) (p := 2)
    (hA := hrow) (hB := hcol)).trans_eq (by
      have hmax : (max cnn cnn : ℝ≥0) = cnn := max_self cnn
      rw [hmax]
      rfl)

/-- Difference operator norm bound: if `|M₁ x y - M₂ x y| ≤ c` everywhere (`0 ≤ c`), then
`‖kernelOp M₁ - kernelOp M₂‖ ≤ c`. -/
theorem norm_kernelOp_sub_le_of_abs_le {M₁ M₂ : SymmKernel I (volume : Measure I)} {c : ℝ}
    (hc : 0 ≤ c) (hdiff : ∀ x y : I, |M₁ x y - M₂ x y| ≤ c) :
    ‖kernelOp M₁ - kernelOp M₂‖ ≤ c := by
  rw [kernelOp_sub]
  exact norm_kernelOp_le_of_abs_le hc fun x y ↦ by simpa using hdiff x y

/-- Limiting eigen-friendship bias function `h(x) = (ρ / K(x) - 1) * φ(x)` on `I`. -/
def limitBiasFn (W : Graphon I (volume : Measure I)) (ρ : ℝ) (φ : I → ℝ) (x : I) : ℝ :=
  (ρ / degreeFun W x - 1) * φ x

theorem limitBiasFn_def (W : Graphon I (volume : Measure I)) (ρ : ℝ) (φ : I → ℝ) (x : I) :
    limitBiasFn W ρ φ x = (ρ / degreeFun W x - 1) * φ x := rfl

@[fun_prop]
theorem measurable_limitBiasFn (W : Graphon I (volume : Measure I)) (ρ : ℝ) {φ : I → ℝ}
    (hφ : Measurable φ) : Measurable (limitBiasFn W ρ φ) :=
  ((measurable_const.div (measurable_degreeFun W)).sub measurable_const).mul hφ

/-- Limiting eigen-friendship bias probability measure `\mu_\infty`, defined as the law of
`h(U)` with `U ~ U(0,1)` (Theorem 2.1). -/
def limitBiasMeasure (W : Graphon I (volume : Measure I)) (ρ : ℝ) (φ : I → ℝ)
    (hφ : Measurable φ) : ProbabilityMeasure ℝ :=
  ⟨(volume : Measure I).map (limitBiasFn W ρ φ),
    (Measure.isProbabilityMeasure_map_iff (measurable_limitBiasFn W ρ hφ).aemeasurable).mpr
      inferInstance⟩

theorem limitBiasMeasure_toMeasure (W : Graphon I (volume : Measure I)) (ρ : ℝ) (φ : I → ℝ)
    (hφ : Measurable φ) :
    (limitBiasMeasure W ρ φ hφ : Measure ℝ) = (volume : Measure I).map (limitBiasFn W ρ φ) :=
  rfl

end ContinuousGraphon

/-! ### 3. Inhomogeneous Random Graph Models A and B -/

section RandomGraphModels

open TauCeti.DenseGraphLimits

/-- Non-diagonal unordered vertex pairs on `Fin n`. -/
abbrev NonDiagPair (n : ℕ) := {e : Sym2 (Fin n) // ¬e.IsDiag}

/-- Convert a Boolean configuration on non-diagonal pairs to a `SimpleGraph (Fin n)`. -/
def graphOfEdgeBool (n : ℕ) (ω : NonDiagPair n → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
  symm := { symm := fun _ _ ⟨huv, hω⟩ ↦ ⟨huv.symm, by simpa only [Sym2.eq_swap] using hω⟩ }
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Convert a `SimpleGraph (Fin n)` to a Boolean configuration on non-diagonal pairs. -/
def edgeBoolOfGraph (n : ℕ) (G : SimpleGraph (Fin n)) (e : NonDiagPair n) : Bool :=
  @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)

theorem edgeBoolOfGraph_def (n : ℕ) (G : SimpleGraph (Fin n)) (e : NonDiagPair n) :
    edgeBoolOfGraph n G e = @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _) :=
  rfl

@[simp]
theorem edgeBoolOfGraph_eq_true_iff {n : ℕ} {G : SimpleGraph (Fin n)} {e : NonDiagPair n} :
    edgeBoolOfGraph n G e = true ↔ e.1 ∈ G.edgeSet := by
  simp only [edgeBoolOfGraph_def, decide_eq_true_eq]

@[simp]
theorem edgeBoolOfGraph_eq_false_iff {n : ℕ} {G : SimpleGraph (Fin n)} {e : NonDiagPair n} :
    edgeBoolOfGraph n G e = false ↔ e.1 ∉ G.edgeSet := by
  simp only [edgeBoolOfGraph_def, decide_eq_false_iff_not]

theorem edgeBoolOfGraph_graphOfEdgeBool (n : ℕ) (ω : NonDiagPair n → Bool) :
    edgeBoolOfGraph n (graphOfEdgeBool n ω) = ω := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    simp [edgeBoolOfGraph_def, graphOfEdgeBool, huv]

theorem graphOfEdgeBool_edgeBoolOfGraph (n : ℕ) (G : SimpleGraph (Fin n)) :
    graphOfEdgeBool n (edgeBoolOfGraph n G) = G := by
  ext u v
  simp only [graphOfEdgeBool]
  constructor
  · rintro ⟨_, hω⟩
    exact edgeBoolOfGraph_eq_true_iff.mp hω
  · intro hadj
    exact ⟨G.ne_of_adj hadj, edgeBoolOfGraph_eq_true_iff.mpr hadj⟩

/-- Canonical measurable equivalence `(NonDiagPair n → Bool) ≃ᵐ SimpleGraph (Fin n)`. -/
def edgeGraphEquiv (n : ℕ) : (NonDiagPair n → Bool) ≃ᵐ SimpleGraph (Fin n) where
  toFun := graphOfEdgeBool n
  invFun := edgeBoolOfGraph n
  left_inv := edgeBoolOfGraph_graphOfEdgeBool n
  right_inv := graphOfEdgeBool_edgeBoolOfGraph n
  measurable_toFun := by
    dsimp only [Equiv.coe_fn_mk]
    rw [SimpleGraph.measurable_iff_adj]
    intro u v
    by_cases huv : u = v
    · subst huv
      have heq : (fun ω : NonDiagPair n → Bool ↦ (graphOfEdgeBool n ω).Adj u u) =
          fun _ ↦ False := by
        ext ω
        exact iff_of_false ((graphOfEdgeBool n ω).loopless.irrefl u) id
      rw [heq]
      exact measurable_const
    · have heq : (fun ω : NonDiagPair n → Bool ↦ (graphOfEdgeBool n ω).Adj u v) =
          fun ω ↦ ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true := by
        ext ω
        simp [graphOfEdgeBool, huv]
      rw [heq]
      exact (measurable_pi_apply (X := fun _ : NonDiagPair n ↦ Bool)
        ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩).eq measurable_const
  measurable_invFun := by
    dsimp only [Equiv.coe_fn_symm_mk]
    refine measurable_pi_iff.mpr fun e ↦ ?_
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have heq : (fun G : SimpleGraph (Fin n) ↦ edgeBoolOfGraph n G ⟨s(u, v), he⟩) =
          fun G ↦ by classical exact if G.Adj u v then true else false := by
        ext G
        by_cases hadj : G.Adj u v <;> simp [edgeBoolOfGraph_def, hadj]
      rw [heq]
      have hadj_meas : MeasurableSet {G : SimpleGraph (Fin n) | G.Adj u v} := by
        convert ((measurable_pi_apply v).comp
          ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)) (measurableSet_singleton True)
        simp
      exact Measurable.ite hadj_meas measurable_const measurable_const

@[simp]
theorem edgeGraphEquiv_apply (n : ℕ) (ω : NonDiagPair n → Bool) :
    edgeGraphEquiv n ω = graphOfEdgeBool n ω := rfl

@[simp]
theorem edgeGraphEquiv_symm_apply (n : ℕ) (G : SimpleGraph (Fin n)) :
    (edgeGraphEquiv n).symm G = edgeBoolOfGraph n G := rfl

/-- Measurability of the edge-presence event `{G | e.1 ∈ G.edgeSet}`. -/
theorem measurableSet_mem_edgeSet {n : ℕ} (e : NonDiagPair n) :
    MeasurableSet {G : SimpleGraph (Fin n) | e.1 ∈ G.edgeSet} := by
  have heq : {G : SimpleGraph (Fin n) | e.1 ∈ G.edgeSet} =
      (fun G : SimpleGraph (Fin n) ↦ edgeBoolOfGraph n G e) ⁻¹' {true} := by
    ext G
    simp
  rw [heq]
  exact (measurableSet_singleton true).preimage
    ((measurable_pi_apply e).comp (edgeGraphEquiv n).symm.measurable)

/-- Measurability of the Boolean edge indicator `G ↦ edgeBoolOfGraph n G e`. -/
@[fun_prop]
theorem measurable_edgeBoolOfGraph {n : ℕ} (e : NonDiagPair n) :
    Measurable (fun G : SimpleGraph (Fin n) ↦ edgeBoolOfGraph n G e) :=
  (measurable_pi_apply e).comp (edgeGraphEquiv n).symm.measurable

/-- Probability measure on `SimpleGraph (Fin n)` with independent edges `e` present with
probability `p e`. -/
def inhomogeneousGraphMeasure {n : ℕ} (p : NonDiagPair n → I) : Measure (SimpleGraph (Fin n)) :=
  (bernoulliProdMeasure p).map (edgeGraphEquiv n)

instance inhomogeneousGraphMeasure_isProbabilityMeasure {n : ℕ} (p : NonDiagPair n → I) :
    IsProbabilityMeasure (inhomogeneousGraphMeasure p) := by
  rw [inhomogeneousGraphMeasure]
  exact (Measure.isProbabilityMeasure_map_iff (edgeGraphEquiv n).measurable.aemeasurable).mpr
    inferInstance

@[simp]
theorem map_edgeBoolOfGraph_inhomogeneousGraphMeasure {n : ℕ} (p : NonDiagPair n → I) :
    (inhomogeneousGraphMeasure p).map (edgeBoolOfGraph n) = bernoulliProdMeasure p := by
  have hsymm : edgeBoolOfGraph n = (edgeGraphEquiv n).symm := rfl
  rw [hsymm, inhomogeneousGraphMeasure,
    Measure.map_map (edgeGraphEquiv n).symm.measurable (edgeGraphEquiv n).measurable]
  simp

/-- Boolean edge indicators on `NonDiagPair n` are mutually independent under
`inhomogeneousGraphMeasure p`. -/
theorem iIndepFun_edgeBool_inhomogeneousGraphMeasure {n : ℕ} (p : NonDiagPair n → I) :
    iIndepFun (fun (e : NonDiagPair n) (G : SimpleGraph (Fin n)) ↦ edgeBoolOfGraph n G e)
      (inhomogeneousGraphMeasure p) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hind := (iIndepFun_eval_bernoulliProdMeasure p).measure_inter_preimage_eq_mul S
    (fun e he ↦ hsets e he)
  have hmeas_inter : MeasurableSet
      (⋂ e ∈ S, (fun G : SimpleGraph (Fin n) ↦ edgeBoolOfGraph n G e) ⁻¹' sets e) :=
    MeasurableSet.biInter S.countable_toSet fun e he ↦
      (hsets e he).preimage (measurable_edgeBoolOfGraph e)
  rw [inhomogeneousGraphMeasure, Measure.map_apply (edgeGraphEquiv n).measurable hmeas_inter]
  have hpre : (edgeGraphEquiv n) ⁻¹'
      (⋂ e ∈ S, (fun G : SimpleGraph (Fin n) ↦ edgeBoolOfGraph n G e) ⁻¹' sets e) =
      ⋂ e ∈ S, (fun ω : NonDiagPair n → Bool ↦ ω e) ⁻¹' sets e := by
    ext ω
    simp [edgeGraphEquiv_apply, edgeBoolOfGraph_graphOfEdgeBool]
  rw [hpre, hind]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [Measure.map_apply (edgeGraphEquiv n).measurable
    ((hsets e he).preimage (measurable_edgeBoolOfGraph e))]
  congr 1
  ext ω
  simp [edgeGraphEquiv_apply, edgeBoolOfGraph_graphOfEdgeBool]

/-- Real edge indicators on `NonDiagPair n` are mutually independent under
`inhomogeneousGraphMeasure p`. -/
theorem iIndepFun_edge_inhomogeneousGraphMeasure {n : ℕ} (p : NonDiagPair n → I) :
    iIndepFun (fun (e : NonDiagPair n) (G : SimpleGraph (Fin n)) ↦
      ({G' : SimpleGraph (Fin n) | e.1 ∈ G'.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) G))
      (inhomogeneousGraphMeasure p) := by
  let ind : NonDiagPair n → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have heq : (fun (e : NonDiagPair n) (G : SimpleGraph (Fin n)) ↦
      ({G' : SimpleGraph (Fin n) | e.1 ∈ G'.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) G)) =
      fun e G ↦ ind e (edgeBoolOfGraph n G e) := by
    ext e G
    by_cases h : e.1 ∈ G.edgeSet <;> simp [ind, h]
  rw [heq]
  exact (iIndepFun_edgeBool_inhomogeneousGraphMeasure p).comp ind fun _ ↦ measurable_of_finite _

/-- Marginal probability of edge `e` under `inhomogeneousGraphMeasure p`. -/
@[simp]
theorem inhomogeneousGraphMeasure_real_edge {n : ℕ} (p : NonDiagPair n → I)
    (e : NonDiagPair n) :
    (inhomogeneousGraphMeasure p).real {G : SimpleGraph (Fin n) | e.1 ∈ G.edgeSet} =
      (p e : ℝ) := by
  have heq : {G : SimpleGraph (Fin n) | e.1 ∈ G.edgeSet} =
      (edgeGraphEquiv n).symm ⁻¹' {ω : NonDiagPair n → Bool | ω e = true} := by
    ext G
    simp
  rw [heq, measureReal_def, inhomogeneousGraphMeasure]
  have hmeas_pre : MeasurableSet
      ((edgeGraphEquiv n).symm ⁻¹' {ω : NonDiagPair n → Bool | ω e = true}) :=
    ((measurableSet_singleton true).preimage (measurable_pi_apply e)).preimage
      (edgeGraphEquiv n).symm.measurable
  rw [Measure.map_apply (edgeGraphEquiv n).measurable hmeas_pre]
  have hpre : (edgeGraphEquiv n) ⁻¹'
      ((edgeGraphEquiv n).symm ⁻¹' {ω : NonDiagPair n → Bool | ω e = true}) =
      {ω : NonDiagPair n → Bool | ω e = true} := by
    ext ω
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp [edgeGraphEquiv_apply, graphOfEdgeBool, Sym2.mk_isDiag_iff.not.mp he]
  rw [hpre, ← measureReal_def, bernoulliProdMeasure_real_eval_true]

/-- Marginal adjacency probability for distinct vertices `u ≠ v` under
`inhomogeneousGraphMeasure p`. -/
@[simp]
theorem inhomogeneousGraphMeasure_real_adj {n : ℕ} (p : NonDiagPair n → I)
    {u v : Fin n} (huv : u ≠ v) :
    (inhomogeneousGraphMeasure p).real {G : SimpleGraph (Fin n) | G.Adj u v} =
      (p ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ : ℝ) := by
  exact inhomogeneousGraphMeasure_real_edge p ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩

/-- Singleton probability formula under `inhomogeneousGraphMeasure p`. -/
@[simp]
theorem inhomogeneousGraphMeasure_singleton {n : ℕ} (p : NonDiagPair n → I)
    (G : SimpleGraph (Fin n)) :
    (inhomogeneousGraphMeasure p).real {G} =
      ∏ e : NonDiagPair n,
        by classical exact if e.1 ∈ G.edgeSet then (p e : ℝ) else 1 - (p e : ℝ) := by
  classical
  have hsing : MeasurableSet ({G} : Set (SimpleGraph (Fin n))) :=
    ((measurableSet_singleton (edgeBoolOfGraph n G)).preimage
      (edgeGraphEquiv n).symm.measurable).congr
      (by ext H; simp [← (edgeGraphEquiv n).symm.injective.eq_iff])
  rw [measureReal_def, inhomogeneousGraphMeasure,
    Measure.map_apply (edgeGraphEquiv n).measurable hsing]
  have hpre : (edgeGraphEquiv n) ⁻¹' ({G} : Set (SimpleGraph (Fin n))) = {edgeBoolOfGraph n G} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h]; simp [edgeBoolOfGraph_graphOfEdgeBool],
      fun h ↦ by rw [h]; simp [graphOfEdgeBool_edgeBoolOfGraph]⟩
  rw [hpre, ← measureReal_def, bernoulliProdMeasure_real_singleton]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases he : e.1 ∈ G.edgeSet <;> simp [he]

/-- Edge probability profile for Model A on `Fin n` induced by graphon `W`. -/
def modelAProb (W : Graphon I (volume : Measure I)) (n : ℕ) [NeZero n] (e : NonDiagPair n) : I :=
  Sym2.lift ⟨fun i j ↦ ⟨W (gridPoint n i) (gridPoint n j), W.nonneg _ _, W.le_one _ _⟩,
    fun _ _ ↦ Subtype.ext (W.symm _ _)⟩ e.1

@[simp]
theorem coe_modelAProb_mk (W : Graphon I (volume : Measure I)) (n : ℕ) [NeZero n]
    {u v : Fin n} (huv : u ≠ v) :
    (modelAProb W n ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ : ℝ) =
      W (gridPoint n u) (gridPoint n v) :=
  rfl

/-- Canonical probability measure for **Model A** on `SimpleGraph (Fin n)`. -/
def modelACanonicalMeasure (W : Graphon I (volume : Measure I)) (n : ℕ) [NeZero n] :
    Measure (SimpleGraph (Fin n)) :=
  inhomogeneousGraphMeasure (modelAProb W n)

instance modelACanonicalMeasure_isProbabilityMeasure (W : Graphon I (volume : Measure I))
    (n : ℕ) [NeZero n] : IsProbabilityMeasure (modelACanonicalMeasure W n) :=
  inhomogeneousGraphMeasure_isProbabilityMeasure _

/-- **Model A** predicate: `μ` is a probability measure on `SimpleGraph (Fin n)` with mutually
independent edge indicators and marginal probability `W ((i+1)/n) ((j+1)/n)` for `i ≠ j`. -/
def IsModelA (W : Graphon I (volume : Measure I)) (n : ℕ) [NeZero n]
    (μ : Measure (SimpleGraph (Fin n))) : Prop :=
  IsProbabilityMeasure μ ∧
    iIndepFun (fun (e : NonDiagPair n) (G : SimpleGraph (Fin n)) ↦ edgeBoolOfGraph n G e) μ ∧
    ∀ u v : Fin n, u ≠ v →
      μ.real {G : SimpleGraph (Fin n) | G.Adj u v} = W (gridPoint n u) (gridPoint n v)

theorem isModelA_def (W : Graphon I (volume : Measure I)) (n : ℕ) [NeZero n]
    (μ : Measure (SimpleGraph (Fin n))) :
    IsModelA W n μ ↔ IsProbabilityMeasure μ ∧
      iIndepFun (fun (e : NonDiagPair n) (G : SimpleGraph (Fin n)) ↦ edgeBoolOfGraph n G e) μ ∧
      ∀ u v : Fin n, u ≠ v →
        μ.real {G : SimpleGraph (Fin n) | G.Adj u v} = W (gridPoint n u) (gridPoint n v) :=
  Iff.rfl

/-- The canonical measure `modelACanonicalMeasure W n` satisfies `IsModelA W n`. -/
theorem isModelA_modelACanonicalMeasure (W : Graphon I (volume : Measure I)) (n : ℕ)
    [NeZero n] : IsModelA W n (modelACanonicalMeasure W n) := by
  refine ⟨inferInstance, iIndepFun_edgeBool_inhomogeneousGraphMeasure _, fun u v huv ↦ ?_⟩
  rw [modelACanonicalMeasure, inhomogeneousGraphMeasure_real_adj _ huv, coe_modelAProb_mk W n huv]

/-- Any measure satisfying `IsModelA W n μ` coincides with `modelACanonicalMeasure W n`. -/
theorem IsModelA.eq_modelACanonicalMeasure {W : Graphon I (volume : Measure I)} {n : ℕ}
    [NeZero n] {μ : Measure (SimpleGraph (Fin n))} (hμ : IsModelA W n μ) :
    μ = modelACanonicalMeasure W n := by
  rcases hμ with ⟨hprob, hindep, hmarg⟩
  have hm : ∀ e : NonDiagPair n,
      μ.map (fun G : SimpleGraph (Fin n) ↦ edgeBoolOfGraph n G e) =
        bernoulliMeasure true false (modelAProb W n e) := by
    intro e
    have htrue : (μ.map (fun G ↦ edgeBoolOfGraph n G e)) {true} =
        (bernoulliMeasure true false (modelAProb W n e)) {true} := by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
        have hpre : (fun G : SimpleGraph (Fin n) ↦
            edgeBoolOfGraph n G ⟨s(u, v), he⟩) ⁻¹' {true} =
            {G : SimpleGraph (Fin n) | G.Adj u v} := by
          ext G
          simp [SimpleGraph.mem_edgeSet]
        rw [Measure.map_apply (measurable_edgeBoolOfGraph _) (measurableSet_singleton true), hpre,
          bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
        have hr := hmarg u v huv
        rw [measureReal_def] at hr
        have hfin : μ {G : SimpleGraph (Fin n) | G.Adj u v} ≠ ∞ := measure_ne_top μ _
        have hof := congrArg ENNReal.ofReal hr
        rw [ENNReal.ofReal_toReal hfin] at hof
        rw [hof, ENNReal.ofReal_eq_coe_nnreal (W.nonneg _ _), ENNReal.coe_inj]
        ext
        simp [unitInterval.coe_toNNReal, coe_modelAProb_mk W n huv]
    have hprob_e : IsProbabilityMeasure
        (μ.map (fun G : SimpleGraph (Fin n) ↦ edgeBoolOfGraph n G e)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_edgeBoolOfGraph e).aemeasurable).mpr
        inferInstance
    ext s _hs
    have hs_dec : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = Set.univ := by
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
      · right; right; right; ext b; cases b <;> simp [ht, hf]
      · right; left; ext b; cases b <;> simp [ht, hf]
      · right; right; left; ext b; cases b <;> simp [ht, hf]
      · left; ext b; cases b <;> simp [ht, hf]
    rcases hs_dec with rfl | rfl | rfl | rfl
    · simp
    · exact htrue
    · have hcomp : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
      rw [hcomp, prob_compl_eq_one_sub (measurableSet_singleton true),
        prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
    · simp only [measure_univ]
  have hmap : μ.map (edgeBoolOfGraph n) = bernoulliProdMeasure (modelAProb W n) := by
    rw [bernoulliProdMeasure_eq_pi]
    have heq : μ.map (fun G e ↦ edgeBoolOfGraph n G e) =
        Measure.pi (fun e ↦ μ.map (fun G ↦ edgeBoolOfGraph n G e)) :=
      hindep.map_fun_eq_pi_map fun e ↦ (measurable_edgeBoolOfGraph e).aemeasurable
    change μ.map (edgeBoolOfGraph n) = Measure.pi (fun e ↦ μ.map (fun G ↦ edgeBoolOfGraph n G e))
      at heq
    rw [heq]
    congr 1
    funext e
    exact hm e
  have hback := congrArg (Measure.map (edgeGraphEquiv n)) hmap
  have hsymm : edgeBoolOfGraph n = (edgeGraphEquiv n).symm := rfl
  rw [hsymm, Measure.map_map (edgeGraphEquiv n).measurable (edgeGraphEquiv n).symm.measurable]
    at hback
  have hcomp : (edgeGraphEquiv n : (NonDiagPair n → Bool) → SimpleGraph (Fin n)) ∘
      (edgeGraphEquiv n).symm = id := funext (graphOfEdgeBool_edgeBoolOfGraph n)
  rw [hcomp, Measure.map_id] at hback
  exact hback

/-- Order statistic `X_{(i)}` of a finite tuple `x : Fin n → α`. -/
def orderStat {α : Type*} [LinearOrder α] {n : ℕ} (x : Fin n → α) (i : Fin n) : α :=
  x (Tuple.sort x i)

theorem orderStat_def {α : Type*} [LinearOrder α] {n : ℕ} (x : Fin n → α) (i : Fin n) :
    orderStat x i = x (Tuple.sort x i) :=
  rfl

theorem monotone_orderStat {α : Type*} [LinearOrder α] {n : ℕ} (x : Fin n → α) :
    Monotone (orderStat x) :=
  Tuple.monotone_sort x

theorem sum_comp_orderStat {α M : Type*} [LinearOrder α] [AddCommMonoid M] {n : ℕ}
    (x : Fin n → α) (f : α → M) :
    ∑ i : Fin n, f (orderStat x i) = ∑ i : Fin n, f (x i) :=
  Equiv.sum_comp (Tuple.sort x) (fun i ↦ f (x i))

theorem orderStat_le_iff_lt_card {α : Type*} [LinearOrder α] {n : ℕ} (x : Fin n → α)
    (i : Fin n) (a : α) :
    orderStat x i ≤ a ↔ (i : ℕ) < #{j : Fin n | x j ≤ a} := by
  have h1 := (Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_orderStat x)
    (j := i) (a := a)).symm
  have hcard : #{j : Fin n | orderStat x j ≤ a} = #{j : Fin n | x j ≤ a} := by
    refine Finset.card_bij (fun j _ ↦ Tuple.sort x j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2⟩
    · intro j₁ _ j₂ _ heq
      exact (Tuple.sort x).injective heq
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨(Tuple.sort x).symm j, ?_, Equiv.apply_symm_apply _ j⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [orderStat_def, Equiv.apply_symm_apply] using hj.2
  rw [hcard] at h1
  exact h1

theorem orderStat_lt_iff_lt_card {α : Type*} [LinearOrder α] {n : ℕ} (x : Fin n → α)
    (i : Fin n) (a : α) :
    orderStat x i < a ↔ (i : ℕ) < #{j : Fin n | x j < a} := by
  have h1 := (Tuple.lt_card_lt_iff_apply_lt_of_monotone (monotone_orderStat x)
    (j := i) (a := a)).symm
  have hcard : #{j : Fin n | orderStat x j < a} = #{j : Fin n | x j < a} := by
    refine Finset.card_bij (fun j _ ↦ Tuple.sort x j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2⟩
    · intro j₁ _ j₂ _ heq
      exact (Tuple.sort x).injective heq
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨(Tuple.sort x).symm j, ?_, Equiv.apply_symm_apply _ j⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [orderStat_def, Equiv.apply_symm_apply] using hj.2
  rw [hcard] at h1
  exact h1

/-- Measurability of the `i`-th order statistic on `Fin n → α`. -/
@[fun_prop]
theorem measurable_orderStat {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] {n : ℕ} (i : Fin n) :
    Measurable (fun x : Fin n → α ↦ orderStat x i) := by
  refine measurable_of_Iic fun a ↦ ?_
  have heq : (fun x : Fin n → α ↦ orderStat x i) ⁻¹' Set.Iic a =
      (fun x : Fin n → α ↦ ∑ j : Fin n,
        if x j ≤ a then (1 : ℕ) else 0) ⁻¹' Set.Ioi (i : ℕ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, orderStat_le_iff_lt_card]
    rw [Finset.card_filter]
  rw [heq]
  refine measurableSet_Ioi.preimage (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  have hpred : (fun x : Fin n → α ↦ if x j ≤ a then (1 : ℕ) else 0) =
      (Set.Iic a).indicator (fun _ ↦ (1 : ℕ)) ∘ fun x ↦ x j := by
    ext x
    simp [Set.indicator]
  rw [hpred]
  exact (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply j)

/-- A sequence `(X_k)_{k ∈ ℕ}` of random variables is i.i.d. uniform on `I = [0, 1]`. -/
def IsIIDUniform {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → I) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ iIndepFun X P ∧ ∀ k : ℕ, P.map (X k) = (volume : Measure I)

theorem isIIDUniform_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → I) (P : Measure Ω) :
    IsIIDUniform X P ↔
      IsProbabilityMeasure P ∧ iIndepFun X P ∧ ∀ k : ℕ, P.map (X k) = (volume : Measure I) :=
  Iff.rfl

/-- Canonical coordinate realization of an i.i.d. `U(0, 1)` sequence via `Measure.infinitePi`. -/
theorem isIIDUniform_infinitePi :
    IsIIDUniform (fun k (ω : ℕ → I) ↦ ω k)
      (Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I))) :=
  ⟨inferInstance,
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id),
    fun k ↦ Measure.infinitePi_map_eval _ k⟩

/-- Conditional edge probability profile for Model B given vertex positions `x : Fin n → I`. -/
def modelBProb (W : Graphon I (volume : Measure I)) (n : ℕ) (ε : I) (x : Fin n → I)
    (e : NonDiagPair n) : I :=
  Sym2.lift ⟨fun i j ↦ ⟨(ε : ℝ) * W (orderStat x i) (orderStat x j),
      mul_nonneg ε.2.1 (W.nonneg _ _),
      by nlinarith [ε.2.1, ε.2.2, W.nonneg (orderStat x i) (orderStat x j),
        W.le_one (orderStat x i) (orderStat x j)]⟩,
    fun _ _ ↦ Subtype.ext (congrArg ((ε : ℝ) * ·) (W.symm _ _))⟩ e.1

@[simp]
theorem coe_modelBProb_mk (W : Graphon I (volume : Measure I)) (n : ℕ) (ε : I) (x : Fin n → I)
    {u v : Fin n} (huv : u ≠ v) :
    (modelBProb W n ε x ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ : ℝ) =
      (ε : ℝ) * W (orderStat x u) (orderStat x v) :=
  rfl

@[fun_prop]
theorem measurable_modelBProb (W : Graphon I (volume : Measure I)) (n : ℕ) (ε : I)
    (e : NonDiagPair n) :
    Measurable (fun x : Fin n → I ↦ modelBProb W n ε x e) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have heq : (fun x : Fin n → I ↦ modelBProb W n ε x ⟨s(u, v), he⟩) =
        fun x ↦ ⟨(ε : ℝ) * W (orderStat x u) (orderStat x v),
          mul_nonneg ε.2.1 (W.nonneg _ _),
          by nlinarith [ε.2.1, ε.2.2, W.nonneg (orderStat x u) (orderStat x v),
            W.le_one (orderStat x u) (orderStat x v)]⟩ := rfl
    rw [heq]
    exact (measurable_const.mul (W.measurable.comp
      ((measurable_orderStat u).prodMk (measurable_orderStat v)))).subtype_mk

/-- Canonical Markov kernel for **Model B** conditioned on `x : Fin n → I`. -/
def modelBEdgeKernel (W : Graphon I (volume : Measure I)) (n : ℕ) (ε : I) :
    Kernel (Fin n → I) (SimpleGraph (Fin n)) where
  toFun x := inhomogeneousGraphMeasure (modelBProb W n ε x)
  measurable' := by
    rw [Measure.measurable_measure]
    intro s _hs
    classical
    have heq : (fun x : Fin n → I ↦ inhomogeneousGraphMeasure (modelBProb W n ε x) s) =
        fun x ↦ ∑' G : SimpleGraph (Fin n),
          if G ∈ s then ∏ e : NonDiagPair n,
            if e.1 ∈ G.edgeSet then (unitInterval.toNNReal (modelBProb W n ε x e) : ℝ≥0∞)
            else (unitInterval.toNNReal (σ (modelBProb W n ε x e)) : ℝ≥0∞)
          else 0 := by
      ext x
      have _ : Finite (SimpleGraph (Fin n)) :=
        Finite.of_equiv (NonDiagPair n → Bool) (edgeGraphEquiv n).toEquiv
      have _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
      rw [tsum_fintype]
      have hs_eq : s = ⋃ G ∈ (Finset.univ.filter (· ∈ s)), ({G} : Set (SimpleGraph (Fin n))) := by
        ext G; simp
      nth_rw 1 [hs_eq]
      rw [measure_biUnion_finset (fun G _ G' _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun G _ ↦ by
          have : ({G} : Set (SimpleGraph (Fin n))) =
              (edgeGraphEquiv n).symm ⁻¹' {edgeBoolOfGraph n G} := by
            ext H; simp [← (edgeGraphEquiv n).symm.injective.eq_iff]
          rw [this]
          exact (measurableSet_singleton _).preimage (edgeGraphEquiv n).symm.measurable)]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      have hsing_meas : MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
        have : ({G} : Set (SimpleGraph (Fin n))) =
            (edgeGraphEquiv n).symm ⁻¹' {edgeBoolOfGraph n G} := by
          ext H; simp [← (edgeGraphEquiv n).symm.injective.eq_iff]
        rw [this]
        exact (measurableSet_singleton _).preimage (edgeGraphEquiv n).symm.measurable
      rw [inhomogeneousGraphMeasure, Measure.map_apply (edgeGraphEquiv n).measurable hsing_meas]
      have hpre : (edgeGraphEquiv n) ⁻¹' ({G} : Set (SimpleGraph (Fin n))) =
          {edgeBoolOfGraph n G} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h]; simp [edgeBoolOfGraph_graphOfEdgeBool],
          fun h ↦ by rw [h]; simp [graphOfEdgeBool_edgeBoolOfGraph]⟩
      rw [hpre, bernoulliProdMeasure_singleton]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : e.1 ∈ G.edgeSet <;> simp [he]
    rw [heq]
    exact Measurable.tsum fun G ↦ by
      by_cases hG : G ∈ s
      · simp only [hG, ↓reduceIte]
        refine Finset.measurable_prod Finset.univ fun e _ ↦ ?_
        by_cases he : e.1 ∈ G.edgeSet
        · simp only [he, ↓reduceIte]
          have hnn : (fun x : Fin n → I ↦
              (unitInterval.toNNReal (modelBProb W n ε x e) : ℝ≥0∞)) =
              fun x ↦ ENNReal.ofReal (modelBProb W n ε x e : ℝ) := by
            ext x
            rw [ENNReal.ofReal_eq_coe_nnreal (modelBProb W n ε x e).2.1]
            rfl
          rw [hnn]
          exact ENNReal.measurable_ofReal.comp
            (measurable_subtype_coe.comp (measurable_modelBProb W n ε e))
        · simp only [he, ↓reduceIte]
          have hnn : (fun x : Fin n → I ↦
              (unitInterval.toNNReal (σ (modelBProb W n ε x e)) : ℝ≥0∞)) =
              fun x ↦ ENNReal.ofReal (1 - (modelBProb W n ε x e : ℝ)) := by
            ext x
            rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (modelBProb W n ε x e).2.2)]
            rfl
          rw [hnn]
          exact ENNReal.measurable_ofReal.comp
            (measurable_const.sub (measurable_subtype_coe.comp (measurable_modelBProb W n ε e)))
      · simp only [hG, ↓reduceIte]
        exact measurable_const

instance modelBEdgeKernel_isMarkovKernel (W : Graphon I (volume : Measure I)) (n : ℕ) (ε : I) :
    IsMarkovKernel (modelBEdgeKernel W n ε) :=
  ⟨fun x ↦ inhomogeneousGraphMeasure_isProbabilityMeasure (modelBProb W n ε x)⟩

@[simp]
theorem modelBEdgeKernel_apply (W : Graphon I (volume : Measure I)) (n : ℕ) (ε : I)
    (x : Fin n → I) :
    modelBEdgeKernel W n ε x = inhomogeneousGraphMeasure (modelBProb W n ε x) :=
  rfl

/-- **Model B** conditional Markov kernel predicate given vertex sample `x : Fin n → I`. -/
def IsModelBKernel (W : Graphon I (volume : Measure I)) (n : ℕ) (ε : I)
    (κ : Kernel (Fin n → I) (SimpleGraph (Fin n))) : Prop :=
  IsMarkovKernel κ ∧
    (∀ x : Fin n → I,
      iIndepFun (fun (e : NonDiagPair n) (G : SimpleGraph (Fin n)) ↦ edgeBoolOfGraph n G e)
        (κ x)) ∧
    ∀ x : Fin n → I, ∀ u v : Fin n, u ≠ v →
      (κ x).real {G : SimpleGraph (Fin n) | G.Adj u v} =
        (ε : ℝ) * W (orderStat x u) (orderStat x v)

theorem isModelBKernel_def (W : Graphon I (volume : Measure I)) (n : ℕ) (ε : I)
    (κ : Kernel (Fin n → I) (SimpleGraph (Fin n))) :
    IsModelBKernel W n ε κ ↔ IsMarkovKernel κ ∧
      (∀ x : Fin n → I,
        iIndepFun (fun (e : NonDiagPair n) (G : SimpleGraph (Fin n)) ↦ edgeBoolOfGraph n G e)
          (κ x)) ∧
      ∀ x : Fin n → I, ∀ u v : Fin n, u ≠ v →
        (κ x).real {G : SimpleGraph (Fin n) | G.Adj u v} =
          (ε : ℝ) * W (orderStat x u) (orderStat x v) :=
  Iff.rfl

theorem isModelBKernel_modelBEdgeKernel (W : Graphon I (volume : Measure I)) (n : ℕ) (ε : I) :
    IsModelBKernel W n ε (modelBEdgeKernel W n ε) := by
  refine ⟨inferInstance, fun x ↦ iIndepFun_edgeBool_inhomogeneousGraphMeasure _,
    fun x u v huv ↦ ?_⟩
  rw [modelBEdgeKernel_apply, inhomogeneousGraphMeasure_real_adj _ huv,
    coe_modelBProb_mk W n ε x huv]

/-- Any Markov kernel satisfying `IsModelBKernel W n ε κ` agrees pointwise with
`modelBEdgeKernel W n ε`. -/
theorem IsModelBKernel.eq_modelBEdgeKernel {W : Graphon I (volume : Measure I)} {n : ℕ} {ε : I}
    {κ : Kernel (Fin n → I) (SimpleGraph (Fin n))} (hκ : IsModelBKernel W n ε κ)
    (x : Fin n → I) : κ x = modelBEdgeKernel W n ε x := by
  rcases hκ with ⟨hmarkov, hindep, hmarg⟩
  have hprob : IsProbabilityMeasure (κ x) := inferInstance
  have hm : ∀ e : NonDiagPair n,
      (κ x).map (fun G : SimpleGraph (Fin n) ↦ edgeBoolOfGraph n G e) =
        bernoulliMeasure true false (modelBProb W n ε x e) := by
    intro e
    have htrue : ((κ x).map (fun G ↦ edgeBoolOfGraph n G e)) {true} =
        (bernoulliMeasure true false (modelBProb W n ε x e)) {true} := by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
        have hpre : (fun G : SimpleGraph (Fin n) ↦
            edgeBoolOfGraph n G ⟨s(u, v), he⟩) ⁻¹' {true} =
            {G : SimpleGraph (Fin n) | G.Adj u v} := by
          ext G; simp [SimpleGraph.mem_edgeSet]
        rw [Measure.map_apply (measurable_edgeBoolOfGraph _) (measurableSet_singleton true), hpre,
          bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
        have hr := hmarg x u v huv
        rw [measureReal_def] at hr
        have hfin : (κ x) {G : SimpleGraph (Fin n) | G.Adj u v} ≠ ∞ := measure_ne_top (κ x) _
        have hof := congrArg ENNReal.ofReal hr
        rw [ENNReal.ofReal_toReal hfin] at hof
        rw [hof, ENNReal.ofReal_eq_coe_nnreal (mul_nonneg ε.2.1 (W.nonneg _ _)), ENNReal.coe_inj]
        ext
        simp [unitInterval.coe_toNNReal, coe_modelBProb_mk W n ε x huv]
    have hprob_e : IsProbabilityMeasure
        ((κ x).map (fun G : SimpleGraph (Fin n) ↦ edgeBoolOfGraph n G e)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_edgeBoolOfGraph e).aemeasurable).mpr
        inferInstance
    ext s _hs
    have hs_dec : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = Set.univ := by
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
      · right; right; right; ext b; cases b <;> simp [ht, hf]
      · right; left; ext b; cases b <;> simp [ht, hf]
      · right; right; left; ext b; cases b <;> simp [ht, hf]
      · left; ext b; cases b <;> simp [ht, hf]
    rcases hs_dec with rfl | rfl | rfl | rfl
    · simp
    · exact htrue
    · have hcomp : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
      rw [hcomp, prob_compl_eq_one_sub (measurableSet_singleton true),
        prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
    · simp only [measure_univ]
  have hmap : (κ x).map (edgeBoolOfGraph n) = bernoulliProdMeasure (modelBProb W n ε x) := by
    rw [bernoulliProdMeasure_eq_pi]
    have heq := (hindep x).map_fun_eq_pi_map fun e ↦ (measurable_edgeBoolOfGraph e).aemeasurable
    change (κ x).map (edgeBoolOfGraph n) =
      Measure.pi (fun e ↦ (κ x).map (fun G ↦ edgeBoolOfGraph n G e)) at heq
    rw [heq]
    congr 1
    funext e
    exact hm e
  have hback := congrArg (Measure.map (edgeGraphEquiv n)) hmap
  have hsymm : edgeBoolOfGraph n = (edgeGraphEquiv n).symm := rfl
  rw [hsymm, Measure.map_map (edgeGraphEquiv n).measurable (edgeGraphEquiv n).symm.measurable]
    at hback
  have hcomp : (edgeGraphEquiv n : (NonDiagPair n → Bool) → SimpleGraph (Fin n)) ∘
      (edgeGraphEquiv n).symm = id := funext (graphOfEdgeBool_edgeBoolOfGraph n)
  rw [hcomp, Measure.map_id] at hback
  exact hback

/-- Sparsity condition for Model B: `ξ > 4`, `0 < ε_n` eventually, and
`(log n) ^ ξ / (n * ε_n) → 0`. -/
def IsSparseSequence (ε : ℕ → I) (ξ : ℝ) : Prop :=
  4 < ξ ∧ (∀ᶠ n in atTop, 0 < (ε n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (Real.log n) ^ ξ / ((n : ℝ) * (ε n : ℝ))) atTop (nhds 0)

theorem isSparseSequence_def (ε : ℕ → I) (ξ : ℝ) :
    IsSparseSequence ε ξ ↔ 4 < ξ ∧ (∀ᶠ n in atTop, 0 < (ε n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (Real.log n) ^ ξ / ((n : ℝ) * (ε n : ℝ))) atTop (nhds 0) :=
  Iff.rfl

end RandomGraphModels

end Papers.arxiv_2607_19549
