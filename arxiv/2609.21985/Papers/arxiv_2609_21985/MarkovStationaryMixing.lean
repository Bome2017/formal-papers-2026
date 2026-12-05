module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.MixingMcDiarmid
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Probability.MarkovChain.Product.Basic

import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Stationary Distributions, Mixing Time, Paulin Concentration, and Kronecker Chains

Finite-state irreducible and aperiodic Markov chains, unique positive stationary distributions,
continuity of the stationary map on stochastic matrices, total-variation mixing time
`\tau_{\mathrm{mix}}`, Paulin's Markov chain McDiarmid inequality, and Kronecker product chains.

## Main declarations

- `IsIrredStochastic`, `IsIrredAperiodicStochastic`, `stochasticToKernel`, `probDistToMeasure`:
  irreducible and primitive stochastic matrix predicates and canonical kernel/measure bridges.
- `stationaryDist`, `isProbDist_stationaryDist`, `isStationaryMeasure_stationaryDist`,
  `stationaryDist_pos`, `unique_stationaryDist`, `invariant_stationaryDist_measure`,
  `continuousOn_stationaryDist`, `continuousOn_stationaryDist_irredAperiodic`: unique positive
  stationary distribution and continuity on stochastic matrices.
- `tmix`, `one_le_tmix`, `mixingDist_tmix_le`, `paulinConst`, `paulin_markov_concentration`:
  total-variation mixing time and Paulin's Markov chain concentration inequality.
- `kronecker_pow`, `isStochasticMatrix_kronecker`, `isIrredAperiodicStochastic_kronecker`,
  `prodProbVec`, `isProbDist_prodProbVec`, `stationaryDist_kronecker`, `toKernel_kronecker`,
  `hasLaw_prod_markovChainLaw`, `hasLaw_prodMk_markovChainLaw`: Kronecker product chains and
  independent chain path laws.

## Source correspondence

- `main.tex` (Sections 2.2, 2.3, and 2.4):
  - Equation `\eqref{eq:tmix-def}`: `tmix`, `one_le_tmix`, `mixingDist_tmix_le`.
  - Equation `\eqref{eq:paulin-generic}` and `prop:concentration`: `paulinConst`,
    `paulin_markov_concentration`, Kronecker product mixing.
  - Proposition `prop:usc`: `continuousOn_stationaryDist`,
    `continuousOn_stationaryDist_irredAperiodic`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Kronecker Matrix NNReal Topology

namespace Papers.arxiv_2609_21985

/-! ### 1. Irreducible and Aperiodic Stochastic Matrices and Stationary Laws -/

section StationaryLaws

/-- A square real matrix is irreducible stochastic if it is row-stochastic and irreducible. -/
def IsIrredStochastic {V : Type*} [Fintype V] (P : Matrix V V ℝ) : Prop :=
  ProbabilityTheory.IsStochasticMatrix P ∧ P.IsIrreducible

lemma isIrredStochastic_def {V : Type*} [Fintype V] (P : Matrix V V ℝ) :
    IsIrredStochastic P = (ProbabilityTheory.IsStochasticMatrix P ∧ P.IsIrreducible) := rfl

@[simp, grind =] lemma isIrredStochastic_iff {V : Type*} [Fintype V] (P : Matrix V V ℝ) :
    IsIrredStochastic P ↔ ProbabilityTheory.IsStochasticMatrix P ∧ P.IsIrreducible := Iff.rfl

lemma IsIrredStochastic.isStochasticMatrix {V : Type*} [Fintype V] {P : Matrix V V ℝ}
    (hP : IsIrredStochastic P) : ProbabilityTheory.IsStochasticMatrix P := hP.1

lemma IsIrredStochastic.isIrreducible {V : Type*} [Fintype V] {P : Matrix V V ℝ}
    (hP : IsIrredStochastic P) : P.IsIrreducible := hP.2

lemma IsIrredStochastic.nonneg {V : Type*} [Fintype V] {P : Matrix V V ℝ}
    (hP : IsIrredStochastic P) (u v : V) : 0 ≤ P u v := hP.1.1 u v

lemma IsIrredStochastic.row_sum {V : Type*} [Fintype V] {P : Matrix V V ℝ}
    (hP : IsIrredStochastic P) (u : V) : ∑ v : V, P u v = 1 := hP.1.2 u

/-- A square real matrix is irreducible aperiodic stochastic if it is row-stochastic, irreducible,
and aperiodic. -/
def IsIrredAperiodicStochastic {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) : Prop :=
  ProbabilityTheory.IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic

lemma isIrredAperiodicStochastic_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) :
    IsIrredAperiodicStochastic P =
      (ProbabilityTheory.IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic) := rfl

@[simp, grind =] lemma isIrredAperiodicStochastic_iff {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) : IsIrredAperiodicStochastic P ↔
      ProbabilityTheory.IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic := Iff.rfl

lemma IsIrredAperiodicStochastic.toIsIrredStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsIrredAperiodicStochastic P) : IsIrredStochastic P := ⟨hP.1, hP.2.1⟩

lemma IsIrredAperiodicStochastic.isStochasticMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsIrredAperiodicStochastic P) :
    ProbabilityTheory.IsStochasticMatrix P := hP.1

lemma IsIrredAperiodicStochastic.isIrreducible {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsIrredAperiodicStochastic P) : P.IsIrreducible := hP.2.1

lemma IsIrredAperiodicStochastic.isAperiodic {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsIrredAperiodicStochastic P) : P.IsAperiodic := hP.2.2

lemma IsIrredAperiodicStochastic.isPrimitive {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsIrredAperiodicStochastic P) : P.IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr hP.2

/-- Nonnegative row-stochastic submonoid element associated with a real row-stochastic matrix. -/
def toRowStoch {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P) :
    Matrix.rowStochastic ℝ≥0 V :=
  ⟨Matrix.of fun u v ↦ ⟨P u v, hP.1 u v⟩,
    Matrix.mem_rowStochastic_iff_sum.2 ⟨fun _ _ ↦ NNReal.zero_le_coe,
      fun u ↦ NNReal.eq (by simp only [NNReal.coe_sum]; exact hP.2 u)⟩⟩

/-- Canonical Markov kernel associated with a finite row-stochastic matrix. -/
noncomputable def stochasticToKernel {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (P : Matrix V V ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P) : Kernel V V :=
  Matrix.rowStochastic.toKernel (toRowStoch P hP)

lemma stochasticToKernel_def {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (P : Matrix V V ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P) :
    stochasticToKernel P hP = Matrix.rowStochastic.toKernel (toRowStoch P hP) := rfl

instance instIsMarkovKernelStochasticToKernel {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (P : Matrix V V ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P) :
    IsMarkovKernel (stochasticToKernel P hP) := by rw [stochasticToKernel_def]; infer_instance

lemma coe_toRowStoch_pow {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P) (k : ℕ) (u v : V) :
    (((toRowStoch P hP ^ k : Matrix.rowStochastic ℝ≥0 V) : Matrix V V ℝ≥0) u v : ℝ) =
      (P ^ k) u v := by
  induction k generalizing u v with
  | zero => simp only [pow_zero, OneMemClass.coe_one, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, MulMemClass.coe_mul, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [NNReal.coe_mul, ih u z]; rfl

lemma stochasticToKernel_pow_entry {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (P : Matrix V V ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P) (k : ℕ) (u v : V) :
    ((stochasticToKernel P hP ^ k) u {v}).toReal = (P ^ k) u v := by
  rw [stochasticToKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal, coe_toRowStoch_pow]

@[simp, grind =] lemma stochasticToKernel_apply_singleton_toReal {V : Type*} [Fintype V]
    [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (P : Matrix V V ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P) (u v : V) :
    (stochasticToKernel P hP u {v}).toReal = P u v := by
  simpa using stochasticToKernel_pow_entry P hP 1 u v

/-- Canonical probability measure on a finite measurable space induced by `IsProbDist`. -/
noncomputable def probDistToMeasure {V : Type*} [Fintype V] [MeasurableSpace V]
    (μ : V → ℝ) (hμ : IsProbDist μ) : Measure V := hμ.toPMF.toMeasure

lemma probDistToMeasure_def {V : Type*} [Fintype V] [MeasurableSpace V]
    (μ : V → ℝ) (hμ : IsProbDist μ) : probDistToMeasure μ hμ = hμ.toPMF.toMeasure := rfl

instance instIsProbabilityMeasureProbDistToMeasure {V : Type*} [Fintype V] [MeasurableSpace V]
    (μ : V → ℝ) (hμ : IsProbDist μ) : IsProbabilityMeasure (probDistToMeasure μ hμ) :=
  inferInstanceAs (IsProbabilityMeasure hμ.toPMF.toMeasure)

@[simp, grind =] lemma probDistToMeasure_apply_singleton_toReal {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (μ : V → ℝ) (hμ : IsProbDist μ) (v : V) :
    (probDistToMeasure μ hμ {v}).toReal = μ v := by
  rw [probDistToMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
    IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ.nonneg v)]

theorem isIrreducible_stochasticToKernel {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {P : Matrix V V ℝ} (hP : IsIrredStochastic P) :
    (stochasticToKernel P hP.isStochasticMatrix).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro u v; obtain ⟨k, _, hk⟩ := hP.isIrreducible.hasAccess u v
  refine (Kernel.reaches_def u v).mpr ⟨k, ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_pos,
    stochasticToKernel_pow_entry]
  exact hk

theorem isAperiodic_stochasticToKernel {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {P : Matrix V V ℝ} (hP : IsIrredAperiodicStochastic P) :
    (stochasticToKernel P hP.isStochasticMatrix).IsAperiodic := by
  rw [stochasticToKernel_def, ← Matrix.isAperiodic_iff_isAperiodic_toKernel, Matrix.isAperiodic_iff]
  intro x; obtain ⟨N, hN⟩ := hP.isAperiodic x
  exact ⟨N, fun k hk ↦ by
    rw [← NNReal.coe_pos, ← SubmonoidClass.coe_pow, coe_toRowStoch_pow]; exact hN k hk⟩

private lemma exists_pos_stationary_of_isIrredStochastic {V : Type*} [Fintype V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : IsIrredStochastic P) :
    ∃ π : V → ℝ, (IsProbDist π ∧ IsStationaryMeasure P π ∧ ∀ v : V, 0 < π v) ∧
      ∀ π' : V → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π := by
  have hPt : Pᵀ.IsIrreducible := hP.isIrreducible.transpose
  obtain ⟨r, _, w, hw_pos, hPtw⟩ := hPt.exists_mulVec_eq_smul
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let S : ℝ := ∑ v : V, w v
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (hw_pos v₀) (Finset.single_le_sum (fun v _ ↦ (hw_pos v).le) (Finset.mem_univ v₀))
  have hr_eq : r = 1 := by
    have h1 : r * S = ∑ v : V, (r • w) v := by simp [S, Finset.mul_sum]
    have h2 : ∑ v : V, (r • w) v = S := by
      simp_rw [← hPtw, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_mul, hP.row_sum u, one_mul]
    exact mul_right_cancel₀ hS_pos.ne' (h1.trans h2 |>.trans (one_mul S).symm)
  rw [hr_eq] at hPtw
  let π : V → ℝ := fun v ↦ w v / S
  have hπ_pos : ∀ v : V, 0 < π v := fun v ↦ div_pos (hw_pos v) hS_pos
  have hπ_prob : IsProbDist π := ⟨fun v ↦ (hπ_pos v).le, by
    change ∑ v : V, w v / S = 1; rw [← Finset.sum_div, div_self hS_pos.ne']⟩
  have hπ_stat : IsStationaryMeasure P π := by
    ext v; simp only [Matrix.vecMul, dotProduct, π, div_mul_eq_mul_div, ← Finset.sum_div]
    have hv := congrFun hPtw v
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, one_smul] at hv
    rw [Finset.sum_congr rfl (fun u _ ↦ mul_comm (w u) (P u v)), hv]
  refine ⟨π, ⟨hπ_prob, hπ_stat, hπ_pos⟩, fun π' hπ'_prob hπ'_stat ↦ ?_⟩
  have hπ'_ne : π' ≠ 0 := fun h0 ↦ by have hsum := hπ'_prob.sum_eq_one; simp [h0] at hsum
  have hPπ' : Pᵀ *ᵥ π' = (1 : ℝ) • π' := by
    ext v; have hv := congrFun hπ'_stat v
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, one_smul] at hv ⊢
    rw [Finset.sum_congr rfl (fun u _ ↦ mul_comm (P u v) (π' u)), hv]
  obtain ⟨c, _, rfl⟩ :=
    hPt.exists_pos_eq_smul_of_mulVec_eq_smul hw_pos hPtw hπ'_prob.nonneg hπ'_ne hPπ'
  have hcS : c * S = 1 := by
    have hsum := hπ'_prob.sum_eq_one
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum; exact hsum
  ext v; simp [π, eq_inv_of_mul_eq_one_left hcS, div_eq_inv_mul]

/-- Canonical stationary probability distribution of a square matrix on a nonempty finite state
space (choosing the unique stationary probability vector when one exists). -/
noncomputable def stationaryDist {V : Type*} [Fintype V] [Nonempty V]
    (P : Matrix V V ℝ) : V → ℝ :=
  @dite _ (∃ π : V → ℝ, IsProbDist π ∧ IsStationaryMeasure P π)
    (Classical.propDecidable _) (fun h ↦ h.choose)
    (fun _ v ↦ @ite _ (v = Classical.arbitrary V) (Classical.propDecidable _) 1 0)

lemma stationaryDist_def {V : Type*} [Fintype V] [Nonempty V] (P : Matrix V V ℝ) :
    stationaryDist P =
      @dite _ (∃ π : V → ℝ, IsProbDist π ∧ IsStationaryMeasure P π)
        (Classical.propDecidable _) (fun h ↦ h.choose)
        (fun _ v ↦ @ite _ (v = Classical.arbitrary V) (Classical.propDecidable _) 1 0) := rfl

private lemma stationaryDist_spec {V : Type*} [Fintype V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : IsIrredStochastic P) :
    (IsProbDist (stationaryDist P) ∧ IsStationaryMeasure P (stationaryDist P) ∧
      ∀ v : V, 0 < stationaryDist P v) ∧
      ∀ π' : V → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = stationaryDist P := by
  obtain ⟨π, hπ, huniq⟩ := exists_pos_stationary_of_isIrredStochastic hP
  have hex : ∃ π' : V → ℝ, IsProbDist π' ∧ IsStationaryMeasure P π' := ⟨π, hπ.1, hπ.2.1⟩
  have hchoose : stationaryDist P = π := by
    rw [stationaryDist_def, dite_eq_left hex]
    exact huniq _ (@Exists.choose_spec _ _ hex).1 (@Exists.choose_spec _ _ hex).2
  rw [hchoose]; exact ⟨hπ, huniq⟩

theorem isProbDist_stationaryDist {V : Type*} [Fintype V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : IsIrredStochastic P) : IsProbDist (stationaryDist P) :=
  (stationaryDist_spec hP).1.1

theorem isStationaryMeasure_stationaryDist {V : Type*} [Fintype V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : IsIrredStochastic P) : IsStationaryMeasure P (stationaryDist P) :=
  (stationaryDist_spec hP).1.2.1

theorem stationaryDist_pos {V : Type*} [Fintype V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : IsIrredStochastic P) (v : V) : 0 < stationaryDist P v :=
  (stationaryDist_spec hP).1.2.2 v

theorem unique_stationaryDist {V : Type*} [Fintype V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : IsIrredStochastic P)
    {π : V → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) :
    π = stationaryDist P := (stationaryDist_spec hP).2 π hπ_prob hπ_stat

theorem invariant_stationaryDist_measure {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {P : Matrix V V ℝ} (hP : IsIrredStochastic P) :
    (stochasticToKernel P hP.isStochasticMatrix).Invariant
      (probDistToMeasure (stationaryDist P) (isProbDist_stationaryDist hP)) := by
  rw [stochasticToKernel_def, probDistToMeasure_def,
    Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext j
  have hcoe : ∀ (x : ℝ) (hx : 0 ≤ x), ((ENNReal.ofReal x).toNNReal : ℝ) = x := fun x hx ↦ by
    rw [ENNReal.ofReal_eq_coe_nnreal hx, ENNReal.toNNReal_coe]; rfl
  simp only [Matrix.vecMul, dotProduct, IsProbDist.toPMF_apply, NNReal.coe_sum, NNReal.coe_mul]
  simp_rw [hcoe _ ((isProbDist_stationaryDist hP).nonneg _)]
  exact congrFun (isStationaryMeasure_stationaryDist hP) j

/-- Continuity of `stationaryDist` on the set of irreducible stochastic matrices, proved via
compactness of the standard simplex and uniqueness of the stationary distribution. -/
theorem continuousOn_stationaryDist {V : Type*} [Fintype V] [Nonempty V] :
    ContinuousOn (stationaryDist (V := V)) {P : Matrix V V ℝ | IsIrredStochastic P} := by
  classical
  rw [continuousOn_iff]; intro P₀ hP₀ W hW_open hP₀_W
  let S_prob : Set (V → ℝ) := {π : V → ℝ | IsProbDist π}
  have hS_compact : IsCompact S_prob := by
    rw [show S_prob = Set.range (fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) from
      Set.ext fun _ ↦ ProbabilityTheory.isProbDist_iff_mem_stdSimplex]
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous
  let K : Set (V → ℝ) := S_prob \ W
  let Φ : Matrix V V ℝ × (V → ℝ) → (V → ℝ) := fun p ↦ p.2 ᵥ* p.1 - p.2
  have hΦ_cont : Continuous Φ := by fun_prop
  have hnhds : ∀ π ∈ K, ∃ A : Set (Matrix V V ℝ), ∃ B : Set (V → ℝ),
      IsOpen A ∧ IsOpen B ∧ P₀ ∈ A ∧ π ∈ B ∧ A ×ˢ B ⊆ Φ ⁻¹' ({(0 : V → ℝ)}ᶜ) := by
    intro π ⟨hπ_prob, hπ_notW⟩
    exact isOpen_prod_iff.mp (isOpen_compl_singleton.preimage hΦ_cont) P₀ π
      fun h ↦ hπ_notW ((unique_stationaryDist hP₀ hπ_prob (sub_eq_zero.mp h)) ▸ hP₀_W)
  choose A B hA hB hP₀A hπB hAB using hnhds
  let U : (V → ℝ) → Set (V → ℝ) := fun π ↦ if h : π ∈ K then B π h else ∅
  obtain ⟨t, ht_sub, ht_cov⟩ := (hS_compact.diff hW_open).elim_nhds_subcover U fun π hπ ↦ by
    dsimp only [U]; rw [dite_eq_left hπ]; exact (hB π hπ).mem_nhds (hπB π hπ)
  refine ⟨⋂ π ∈ t, if h : π ∈ K then A π h else Set.univ,
    isOpen_biInter_finset fun π hπ ↦ by rw [dite_eq_left (ht_sub π hπ)]; exact hA π _,
    mem_iInter₂.mpr fun π hπ ↦ by rw [dite_eq_left (ht_sub π hπ)]; exact hP₀A π _, ?_⟩
  rintro P ⟨hP_inter, hP_irred⟩; by_contra hP_notW
  obtain ⟨π, hπt, hP_U⟩ := mem_iUnion₂.mp (ht_cov ⟨isProbDist_stationaryDist hP_irred, hP_notW⟩)
  have hπK : π ∈ K := ht_sub π hπt
  dsimp only [U] at hP_U; rw [dite_eq_left hπK] at hP_U
  have hP_A : P ∈ A π hπK := by
    have h1 := mem_iInter₂.mp hP_inter π hπt; rwa [dite_eq_left hπK] at h1
  exact hAB π hπK (Set.mk_mem_prod hP_A hP_U)
    (sub_eq_zero.mpr (isStationaryMeasure_stationaryDist hP_irred))

theorem continuousOn_stationaryDist_irredAperiodic {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] :
    ContinuousOn (stationaryDist (V := V)) {P : Matrix V V ℝ | IsIrredAperiodicStochastic P} :=
  continuousOn_stationaryDist.mono fun _ h ↦ h.toIsIrredStochastic

end StationaryLaws

/-! ### 2. Mixing Time, Paulin Concentration, and Kronecker Product Chains -/

section MixingAndPaulin

/-- Total-variation mixing time `\tau_{\mathrm{mix}}(R) = \min \{t \ge 1 :
\max_{z} \|R^t(z, \cdot) - \pi\|_{\mathrm{TV}} \le 1/4\}`. -/
noncomputable def tmix {V : Type*} [Fintype V] [DecidableEq V]
    (R : Matrix V V ℝ) (π : V → ℝ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ ProbabilityTheory.mixingDist R π t ≤ 1 / 4}

lemma tmix_def {V : Type*} [Fintype V] [DecidableEq V] (R : Matrix V V ℝ) (π : V → ℝ) :
    tmix R π = sInf {t : ℕ | 1 ≤ t ∧ ProbabilityTheory.mixingDist R π t ≤ 1 / 4} := rfl

private lemma exists_mixingDist_le_quarter {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {R : Matrix V V ℝ} (hR : IsIrredAperiodicStochastic R) :
    {t : ℕ | 1 ≤ t ∧ ProbabilityTheory.mixingDist R (stationaryDist R) t ≤ 1 / 4}.Nonempty := by
  have hstat := isStationaryMeasure_stationaryDist hR.toIsIrredStochastic
  have hprob := isProbDist_stationaryDist hR.toIsIrredStochastic
  obtain ⟨t₀, ht₀⟩ := hR.isPrimitive.exists_forall_tvDistVec_vecMul_pow_le
    hR.isStochasticMatrix hstat hprob (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨max t₀ 1, le_max_right t₀ 1, (mixingDist_le_iff (by norm_num)).mpr fun x ↦ ?_⟩
  have hrow : (fun y ↦ (R ^ max t₀ 1) x y) = Pi.single x (1 : ℝ) ᵥ* R ^ max t₀ 1 := by
    ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have hrow₀ : (fun y ↦ (R ^ t₀) x y) = Pi.single x (1 : ℝ) ᵥ* R ^ t₀ := by
    ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have h1 := hR.isStochasticMatrix.tvDistVec_vecMul_pow_antitone hstat (Pi.single x 1)
    (le_max_left t₀ 1)
  have h2 : tvDistVec (Pi.single x (1 : ℝ) ᵥ* R ^ t₀) (stationaryDist R) ≤ 1 / 4 := by
    simpa [← hrow₀] using ht₀ (Pi.single x 1) (isProbDist_pi_single x)
  rw [hrow]; exact h1.trans h2

theorem one_le_tmix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {R : Matrix V V ℝ} (hR : IsIrredAperiodicStochastic R) :
    1 ≤ tmix R (stationaryDist R) := (Nat.sInf_mem (exists_mixingDist_le_quarter hR)).1

theorem mixingDist_tmix_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {R : Matrix V V ℝ} (hR : IsIrredAperiodicStochastic R) :
    ProbabilityTheory.mixingDist R (stationaryDist R) (tmix R (stationaryDist R)) ≤ 1 / 4 :=
  (Nat.sInf_mem (exists_mixingDist_le_quarter hR)).2

/-- Universal constant `C_Pau = 36` in Paulin's Markov chain McDiarmid inequality. -/
def paulinConst : ℝ := 36

lemma paulinConst_def : paulinConst = 36 := rfl

lemma paulinConst_pos : 0 < paulinConst := by norm_num [paulinConst_def]

/-- **Paulin's Markov chain McDiarmid concentration inequality** for an irreducible aperiodic
stochastic matrix `R` and arbitrary initial distribution `ν`. -/
theorem paulin_markov_concentration
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {R : Matrix V V ℝ} (hR : IsIrredAperiodicStochastic R)
    {ν : V → ℝ} (hν : IsProbDist ν)
    {n : ℕ} {f : (Fin n → V) → ℝ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hbd : ∀ x y : Fin n → V, ∀ i : Fin n, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    {s : ℝ} (hs : 0 < s) :
    let P := markovChainLaw (probDistToMeasure ν hν) (stochasticToKernel R hR.isStochasticMatrix)
    P.real {ω | s ≤ |f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P|} ≤
      2 * Real.exp (-2 * s ^ 2 / (9 * (tmix R (stationaryDist R) : ℝ) * ∑ i, c i ^ 2)) := by
  intro P
  by_cases hc_zero : ∑ i : Fin n, c i ^ 2 = 0
  · rw [markovChainLaw_measureReal_abs_sub_integral_ge_le_of_sum_sq_eq_zero _ _ hbd hc_zero hs]
    positivity
  · have hc_pos : 0 < ∑ i : Fin n, c i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)) (Ne.symm hc_zero)
    exact markovChainLaw_measureReal_abs_sub_integral_ge_le_of_mixingDist_le_quarter
      (probDistToMeasure ν hν) (stochasticToKernel R hR.isStochasticMatrix)
      (stochasticToKernel_apply_singleton_toReal R hR.isStochasticMatrix)
      (one_le_tmix hR) (mixingDist_tmix_le hR) hc hbd hs.le hc_pos

lemma kronecker_pow {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (P : Matrix V₁ V₁ ℝ) (Q : Matrix V₂ V₂ ℝ) (t : ℕ) : (P ⊗ₖ Q) ^ t = (P ^ t) ⊗ₖ (Q ^ t) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.mul_kronecker_mul]

theorem isStochasticMatrix_kronecker {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {P : Matrix V₁ V₁ ℝ} {Q : Matrix V₂ V₂ ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hQ : ProbabilityTheory.IsStochasticMatrix Q) :
    ProbabilityTheory.IsStochasticMatrix (P ⊗ₖ Q) := by
  refine ⟨fun i j ↦ mul_nonneg (hP.1 i.1 j.1) (hQ.1 i.2 j.2), fun i ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [Matrix.kroneckerMap_apply, ← Finset.mul_sum, hQ.2 i.2, mul_one, hP.2 i.1]

theorem isIrredAperiodicStochastic_kronecker
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {P : Matrix V₁ V₁ ℝ} {Q : Matrix V₂ V₂ ℝ}
    (hP : IsIrredAperiodicStochastic P) (hQ : IsIrredAperiodicStochastic Q) :
    IsIrredAperiodicStochastic (P ⊗ₖ Q) := by
  have hstoch := isStochasticMatrix_kronecker hP.isStochasticMatrix hQ.isStochasticMatrix
  obtain ⟨hPnn, k₁, hk₁, hPk₁⟩ := hP.isPrimitive
  obtain ⟨hQnn, k₂, hk₂, hQk₂⟩ := hQ.isPrimitive
  have hprim : (P ⊗ₖ Q).IsPrimitive := by
    refine ⟨hstoch.1, max k₁ k₂, lt_of_lt_of_le hk₁ (le_max_left k₁ k₂), fun i j ↦ ?_⟩
    rw [kronecker_pow, Matrix.kroneckerMap_apply]
    exact mul_pos (Matrix.pow_apply_pos_of_le hPnn hk₁ hPk₁ (le_max_left k₁ k₂) i.1 j.1)
      (Matrix.pow_apply_pos_of_le hQnn hk₂ hQk₂ (le_max_right k₁ k₂) i.2 j.2)
  exact ⟨hstoch, (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (P ⊗ₖ Q)).mp hprim⟩

/-- Product of two probability distributions on `V₁ × V₂`. -/
@[reducible] def prodProbVec {V₁ V₂ : Type*} (μ : V₁ → ℝ) (ν : V₂ → ℝ) : V₁ × V₂ → ℝ :=
  fun x ↦ μ x.1 * ν x.2

lemma prodProbVec_apply {V₁ V₂ : Type*} (μ : V₁ → ℝ) (ν : V₂ → ℝ)
    (x : V₁ × V₂) : prodProbVec μ ν x = μ x.1 * ν x.2 := rfl

lemma isProbDist_prodProbVec {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {μ : V₁ → ℝ} {ν : V₂ → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    IsProbDist (prodProbVec μ ν) := by
  refine ⟨fun x ↦ mul_nonneg (hμ.nonneg x.1) (hν.nonneg x.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [prodProbVec, ← Finset.mul_sum, hν.sum_eq_one, mul_one, hμ.sum_eq_one]

theorem stationaryDist_kronecker
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Nonempty V₁] [Nonempty V₂]
    {P : Matrix V₁ V₁ ℝ} {Q : Matrix V₂ V₂ ℝ}
    (hP : IsIrredAperiodicStochastic P) (hQ : IsIrredAperiodicStochastic Q) :
    stationaryDist (P ⊗ₖ Q) =
      fun x : V₁ × V₂ ↦ stationaryDist P x.1 * stationaryDist Q x.2 := by
  have hPQ := isIrredAperiodicStochastic_kronecker hP hQ
  have hprob := isProbDist_prodProbVec
    (isProbDist_stationaryDist hP.toIsIrredStochastic)
    (isProbDist_stationaryDist hQ.toIsIrredStochastic)
  have hstat : IsStationaryMeasure (P ⊗ₖ Q)
      (fun x : V₁ × V₂ ↦ stationaryDist P x.1 * stationaryDist Q x.2) := by
    ext j; simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
    have h1 : ∀ i₁ : V₁, ∑ i₂ : V₂,
        stationaryDist P i₁ * stationaryDist Q i₂ * (P i₁ j.1 * Q i₂ j.2) =
        (stationaryDist P i₁ * P i₁ j.1) * ∑ i₂ : V₂, stationaryDist Q i₂ * Q i₂ j.2 := fun i₁ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
    simp_rw [h1, ← Finset.sum_mul]
    have hP_j := congrFun (isStationaryMeasure_stationaryDist hP.toIsIrredStochastic) j.1
    have hQ_j := congrFun (isStationaryMeasure_stationaryDist hQ.toIsIrredStochastic) j.2
    simp only [Matrix.vecMul, dotProduct] at hP_j hQ_j; rw [hP_j, hQ_j]
  exact (unique_stationaryDist hPQ.toIsIrredStochastic hprob hstat).symm

theorem toKernel_kronecker
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [MeasurableSpace V₁] [MeasurableSpace V₂]
    [MeasurableSingletonClass V₁] [MeasurableSingletonClass V₂]
    {P : Matrix V₁ V₁ ℝ} {Q : Matrix V₂ V₂ ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hQ : ProbabilityTheory.IsStochasticMatrix Q) :
    stochasticToKernel (P ⊗ₖ Q) (isStochasticMatrix_kronecker hP hQ) =
      stochasticToKernel P hP ∥ₖ stochasticToKernel Q hQ := by
  ext a : 1; apply Measure.ext_iff_singleton.mpr; intro b
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    stochasticToKernel_apply_singleton_toReal, Matrix.kroneckerMap_apply,
    Kernel.parallelComp_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ENNReal.toReal_mul, stochasticToKernel_apply_singleton_toReal,
    stochasticToKernel_apply_singleton_toReal]

private lemma markovChainLaw_congr_kernel {V : Type*} [MeasurableSpace V]
    (ν : Measure V) {κ₁ κ₂ : Kernel V V} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h : κ₁ = κ₂) : markovChainLaw ν κ₁ = markovChainLaw ν κ₂ := by subst h; rfl

theorem hasLaw_prod_markovChainLaw
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [MeasurableSpace V₁] [MeasurableSpace V₂]
    [MeasurableSingletonClass V₁] [MeasurableSingletonClass V₂]
    {P : Matrix V₁ V₁ ℝ} {Q : Matrix V₂ V₂ ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hQ : ProbabilityTheory.IsStochasticMatrix Q)
    {μ : V₁ → ℝ} {ν : V₂ → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    HasLaw (fun ω : (ℕ → V₁) × (ℕ → V₂) ↦ fun t : ℕ ↦ (ω.1 t, ω.2 t))
      (markovChainLaw ((probDistToMeasure μ hμ).prod (probDistToMeasure ν hν))
        (stochasticToKernel (P ⊗ₖ Q) (isStochasticMatrix_kronecker hP hQ)))
      ((markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel P hP)).prod
        (markovChainLaw (probDistToMeasure ν hν) (stochasticToKernel Q hQ))) := by
  rw [markovChainLaw_congr_kernel _ (toKernel_kronecker hP hQ)]
  exact ⟨by fun_prop, (Measure.markovChainLaw_parallelComp
    (probDistToMeasure μ hμ) (probDistToMeasure ν hν)
    (stochasticToKernel P hP) (stochasticToKernel Q hQ)).symm⟩

theorem hasLaw_prodMk_markovChainLaw
    {V₁ V₂ Ω : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [MeasurableSpace V₁] [MeasurableSpace V₂] [MeasurableSpace Ω]
    [MeasurableSingletonClass V₁] [MeasurableSingletonClass V₂]
    {M : Measure Ω} {P : Matrix V₁ V₁ ℝ} {Q : Matrix V₂ V₂ ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hQ : ProbabilityTheory.IsStochasticMatrix Q)
    {μ : V₁ → ℝ} {ν : V₂ → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    {X : ℕ → Ω → V₁} {Y : ℕ → Ω → V₂}
    (hX : HasLaw (fun ω t ↦ X t ω)
      (markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel P hP)) M)
    (hY : HasLaw (fun ω t ↦ Y t ω)
      (markovChainLaw (probDistToMeasure ν hν) (stochasticToKernel Q hQ)) M)
    (hindep : IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) M) :
    HasLaw (fun ω t ↦ (X t ω, Y t ω))
      (markovChainLaw ((probDistToMeasure μ hμ).prod (probDistToMeasure ν hν))
        (stochasticToKernel (P ⊗ₖ Q) (isStochasticMatrix_kronecker hP hQ))) M := by
  rw [markovChainLaw_congr_kernel _ (toKernel_kronecker hP hQ)]
  exact ProbabilityTheory.HasLaw.prodMk_markovChainLaw hX hY hindep

end MixingAndPaulin

end Papers.arxiv_2609_21985
