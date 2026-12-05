module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyadip Ghosh, Lior Horesh, Vasileios
   Kalantzis, Yingdong Lu, Tomasz Nowicki, Shashanka Ubaru, "Counting Triangles of Graphs via
   Randomized Trace Estimation with Incomplete Matrix-Vector Products", arXiv:2606.22629 (v1),
   https://arxiv.org/abs/2606.22629. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_22629/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchMoments
public import Papers.arxiv_2606_22629.TriangleCountTrace

import Mathlib.Probability.Independence.Integration

/-!
# Incomplete Matrix-Vector Product Partial Trace Estimator and Unbiasedness

Formalizes the partial (asynchronous) randomized trace estimator for $\mathrm{Tr}(\mathbf{A}^3)$
and its unbiasedness from Soumyadip Ghosh, Lior Horesh, Vasileios Kalantzis, Yingdong Lu,
Tomasz Nowicki, and Shashanka Ubaru,
*Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete Matrix-Vector
Products* (`arXiv:2606.22629v1`, compiled text of
`Triangle_Counting_submission.tex` strictly before
`\end{document}`, Section 2 and Section 2.1, lines 415–446):

1. **Partial-trace quadratic form and sample estimator**:
   defines `partialTraceQuadForm` corresponding to
   $\mathbf{x}^\top (\mathbf{I}_{S_3} \mathbf{A}) (\mathbf{I}_{S_2} \mathbf{A})
   (\mathbf{I}_{S_1} \mathbf{A} \mathbf{x})$,
   establishes matrix-vector product, `quadForm`, and four-index sum expansions together with an
   entrywise $\ell^\infty$ bound, defines the random sample `partialTraceSample` and proves
   measurability from subset measurability, and defines both the marginal-probability estimator
   `partialTraceEstByProb` and the fixed-cardinality estimator `partialTraceEst`.
2. **Unbiasedness**:
   proves integrability and exact unbiasedness
   `∫ ω, partialTraceSample A (T 0) (T 1) (T 2) x ω ∂μ = p₁ ^ 3 * (A ^ 3).trace`
   for isotropic probes independent of three independent `IsPairwiseSymmSubset` row selections,
   specializes to Rademacher probing vectors, proves unbiasedness of `partialTraceEstByProb` and
   `partialTraceEst` (deriving `p₁ = T / N` via `IsPairwiseSymmSubset.single_eq_card_div`), and
   deduces unbiasedness of `(1 / 6) * partialTraceEst` for `(G.cliqueFinset 3).card`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_22629.partialTraceQuadForm`,
  `Papers.arxiv_2606_22629.partialTraceQuadForm_def`,
  `Papers.arxiv_2606_22629.partialTraceQuadForm_zero_matrix`,
  `Papers.arxiv_2606_22629.partialTraceQuadForm_eq_dotProduct_mulVec`,
  `Papers.arxiv_2606_22629.partialTraceQuadForm_eq_quadForm`,
  `Papers.arxiv_2606_22629.partialTraceQuadForm_eq_sum_four`,
  `Papers.arxiv_2606_22629.abs_partialTraceQuadForm_le`.
- `Papers.arxiv_2606_22629.partialTraceSample`,
  `Papers.arxiv_2606_22629.partialTraceSample_def`,
  `Papers.arxiv_2606_22629.partialTraceSample_apply`,
  `Papers.arxiv_2606_22629.partialTraceSample_zero_matrix`,
  `Papers.arxiv_2606_22629.measurable_rowBlockProj_of_measurable`,
  `Papers.arxiv_2606_22629.measurable_partialTraceSample`.
- `Papers.arxiv_2606_22629.partialTraceEstByProb`,
  `Papers.arxiv_2606_22629.partialTraceEstByProb_def`,
  `Papers.arxiv_2606_22629.partialTraceEstByProb_apply`,
  `Papers.arxiv_2606_22629.partialTraceEstByProb_zero`,
  `Papers.arxiv_2606_22629.partialTraceEstByProb_zero_matrix`,
  `Papers.arxiv_2606_22629.partialTraceEst`,
  `Papers.arxiv_2606_22629.partialTraceEst_def`,
  `Papers.arxiv_2606_22629.partialTraceEst_apply`,
  `Papers.arxiv_2606_22629.partialTraceEst_zero`,
  `Papers.arxiv_2606_22629.partialTraceEst_zero_matrix`,
  `Papers.arxiv_2606_22629.partialTraceEst_eq_partialTraceEstByProb`.
- `Papers.arxiv_2606_22629.integrable_partialTraceSample_of_isotropic`,
  `Papers.arxiv_2606_22629.integral_partialTraceSample_eq_of_isotropic`,
  `Papers.arxiv_2606_22629.integral_partialTraceSample_eq`,
  `Papers.arxiv_2606_22629.integral_partialTraceEstByProb_eq_trace`,
  `Papers.arxiv_2606_22629.integral_partialTraceEst_eq_trace`,
  `Papers.arxiv_2606_22629.integral_one_sixth_partialTraceEstByProb_eq_card_cliqueFinset`,
  `Papers.arxiv_2606_22629.integral_one_sixth_partialTraceEst_eq_card_cliqueFinset`.

## Source correspondence

Corresponds to `Triangle_Counting_submission.tex`
(`arXiv:2606.22629v1`):
- Section 2 (`\label{sec2}`, `lines 415–429`):
  - Row-selection projector
    $\mathbf{I}_T = \sum_{i \in \mathcal{T}} \mathbf{e}_i \mathbf{e}_i^\top$:
    reuses `Matrix.rowBlockProj` from `PaperLib.NumericalAnalysis.LinearAlgebra.BlockSketching`.
  - Pairwise-symmetric coordinate selection:
    reuses `ProbabilityTheory.IsPairwiseSymmSubset` from
    `PaperLib.NumericalAnalysis.LinearAlgebra.SketchMoments`.
  - Incomplete matrix-vector quadratic form and estimator $L_n$:
    `Papers.arxiv_2606_22629.partialTraceQuadForm`,
    `Papers.arxiv_2606_22629.partialTraceSample`,
    `Papers.arxiv_2606_22629.partialTraceEstByProb` (marginal-probability normalization
    $(n p_1^3)^{-1}$ for arbitrary pairwise-symmetric subset laws), and
    `Papers.arxiv_2606_22629.partialTraceEst` (fixed-cardinality normalization $N^3 / (n T^3)$).
- Section 2.1 (`\label{sec:unbiasedmess}`, `lines 434–446`, Lemma 1):
  - `Papers.arxiv_2606_22629.integral_partialTraceSample_eq_of_isotropic`,
    `Papers.arxiv_2606_22629.integral_partialTraceSample_eq`,
    `Papers.arxiv_2606_22629.integral_partialTraceEstByProb_eq_trace`,
    `Papers.arxiv_2606_22629.integral_partialTraceEst_eq_trace`, and
    `Papers.arxiv_2606_22629.integral_one_sixth_partialTraceEst_eq_card_cliqueFinset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22629

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Matrix

/-! ### 1. Partial-Trace Quadratic Form, Random Sample, and Estimators -/

section PartialTraceDefs

/-- Quadratic form `xᵀ (I_{S₃} A) (I_{S₂} A) (I_{S₁} A) x` induced by three coordinate-selection
subsets `S₁ S₂ S₃ : Finset V`. -/
def partialTraceQuadForm {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (S₁ S₂ S₃ : Finset V) (x : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V,
    (Matrix.rowBlockProj V S₃ * A * Matrix.rowBlockProj V S₂ * A *
      Matrix.rowBlockProj V S₁ * A) i j * x i * x j

/-- Definitional expansion of `partialTraceQuadForm`. -/
theorem partialTraceQuadForm_def {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (S₁ S₂ S₃ : Finset V) (x : V → ℝ) :
    partialTraceQuadForm A S₁ S₂ S₃ x =
      ∑ i : V, ∑ j : V,
        (Matrix.rowBlockProj V S₃ * A * Matrix.rowBlockProj V S₂ * A *
          Matrix.rowBlockProj V S₁ * A) i j * x i * x j := by rfl

/-- The partial-trace quadratic form of the zero matrix vanishes identically. -/
@[simp, grind =]
theorem partialTraceQuadForm_zero_matrix {V : Type*} [Fintype V] [DecidableEq V]
    (S₁ S₂ S₃ : Finset V) (x : V → ℝ) :
    partialTraceQuadForm (0 : Matrix V V ℝ) S₁ S₂ S₃ x = 0 := by
  simp [partialTraceQuadForm_def]

/-- Matrix-vector product form
`x ⬝ᵥ (I_{S₃} A) *ᵥ ((I_{S₂} A) *ᵥ ((I_{S₁} A) *ᵥ x))` of `partialTraceQuadForm`. -/
theorem partialTraceQuadForm_eq_dotProduct_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (S₁ S₂ S₃ : Finset V) (x : V → ℝ) :
    partialTraceQuadForm A S₁ S₂ S₃ x =
      x ⬝ᵥ (Matrix.rowBlockProj V S₃ * A) *ᵥ
        ((Matrix.rowBlockProj V S₂ * A) *ᵥ ((Matrix.rowBlockProj V S₁ * A) *ᵥ x)) := by
  rw [partialTraceQuadForm_def]
  have hdot (M : Matrix V V ℝ) :
      (∑ i : V, ∑ j : V, M i j * x i * x j) = x ⬝ᵥ M *ᵥ x := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

/-- Expresses `partialTraceQuadForm` as a `ProbabilityTheory.quadForm`. -/
theorem partialTraceQuadForm_eq_quadForm {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (S₁ S₂ S₃ : Finset V) (x : V → ℝ) :
    partialTraceQuadForm A S₁ S₂ S₃ x =
      quadForm
        (Matrix.rowBlockProj V S₃ * A * Matrix.rowBlockProj V S₂ * A *
          Matrix.rowBlockProj V S₁ * A)
        (fun i (_ : Unit) ↦ x i) () := by
  simp [partialTraceQuadForm_def, quadForm_def]

private lemma rowBlockProj_mul_apply {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (A : Matrix V V ℝ) (i j : V) :
    (Matrix.rowBlockProj V S * A) i j = (if i ∈ S then (1 : ℝ) else 0) * A i j := by
  rw [Matrix.rowBlockProj_def, Matrix.diagonal_mul]

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b]

/-- Four-fold index expansion of `partialTraceQuadForm`. -/
theorem partialTraceQuadForm_eq_sum_four {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (S₁ S₂ S₃ : Finset V) (x : V → ℝ) :
    partialTraceQuadForm A S₁ S₂ S₃ x =
      ∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V,
        (if i ∈ S₃ then (1 : ℝ) else 0) * (if j ∈ S₂ then (1 : ℝ) else 0) *
          (if k ∈ S₁ then (1 : ℝ) else 0) * (A i j * A j k * A k l) * (x i * x l) := by
  rw [partialTraceQuadForm_def]
  have hmat (i l : V) :
      (Matrix.rowBlockProj V S₃ * A * Matrix.rowBlockProj V S₂ * A *
          Matrix.rowBlockProj V S₁ * A) i l =
        ∑ j : V, ∑ k : V,
          (if i ∈ S₃ then (1 : ℝ) else 0) * (if j ∈ S₂ then (1 : ℝ) else 0) *
            (if k ∈ S₁ then (1 : ℝ) else 0) * (A i j * A j k * A k l) := by
    have hassoc :
        Matrix.rowBlockProj V S₃ * A * Matrix.rowBlockProj V S₂ * A *
          Matrix.rowBlockProj V S₁ * A =
        (Matrix.rowBlockProj V S₃ * A) *
          ((Matrix.rowBlockProj V S₂ * A) * (Matrix.rowBlockProj V S₁ * A)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rowBlockProj_mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rowBlockProj_mul_apply, rowBlockProj_mul_apply]
    ring
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ l : V, (Matrix.rowBlockProj V S₃ * A * Matrix.rowBlockProj V S₂ * A *
        Matrix.rowBlockProj V S₁ * A) i l * x i * x l
        = ∑ l : V, ∑ j : V, ∑ k : V,
            (if i ∈ S₃ then (1 : ℝ) else 0) * (if j ∈ S₂ then (1 : ℝ) else 0) *
              (if k ∈ S₁ then (1 : ℝ) else 0) * (A i j * A j k * A k l) * (x i * x l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hmat i l, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : V, ∑ k : V, ∑ l : V,
          (if i ∈ S₃ then (1 : ℝ) else 0) * (if j ∈ S₂ then (1 : ℝ) else 0) *
            (if k ∈ S₁ then (1 : ℝ) else 0) * (A i j * A j k * A k l) * (x i * x l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

/-- Whenever `∀ i, |x i| ≤ 1`, `|partialTraceQuadForm A S₁ S₂ S₃ x|` is bounded by
`∑ i, ∑ j, ∑ k, ∑ l, |A i j * A j k * A k l|`. -/
theorem abs_partialTraceQuadForm_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (S₁ S₂ S₃ : Finset V) {x : V → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |partialTraceQuadForm A S₁ S₂ S₃ x| ≤
      ∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V, |A i j * A j k * A k l| := by
  rw [partialTraceQuadForm_eq_sum_four]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  have hind (u : V) (S : Finset V) : |(if u ∈ S then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have h1 :
      |(if i ∈ S₃ then (1 : ℝ) else 0) * (if j ∈ S₂ then (1 : ℝ) else 0) *
          (if k ∈ S₁ then (1 : ℝ) else 0)| ≤ 1 :=
    abs_mul_le_one (abs_mul_le_one (hind i S₃) (hind j S₂)) (hind k S₁)
  have h2 : |x i * x l| ≤ 1 := abs_mul_le_one (hx i) (hx l)
  rw [abs_mul, abs_mul]
  calc
    |(if i ∈ S₃ then (1 : ℝ) else 0) * (if j ∈ S₂ then (1 : ℝ) else 0) *
        (if k ∈ S₁ then (1 : ℝ) else 0)| * |A i j * A j k * A k l| * |x i * x l|
        ≤ 1 * |A i j * A j k * A k l| * 1 := by
          gcongr
    _ = |A i j * A j k * A k l| := by ring

/-- Single-sample incomplete-product quadratic form
`ω ↦ x(ω)ᵀ (I_{T₃(ω)} A) (I_{T₂(ω)} A) (I_{T₁(ω)} A x(ω))`. -/
def partialTraceSample {V Ω : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (T₁ T₂ T₃ : Ω → Finset V) (x : V → Ω → ℝ) (ω : Ω) : ℝ :=
  partialTraceQuadForm A (T₁ ω) (T₂ ω) (T₃ ω) (fun i ↦ x i ω)

/-- Definitional expansion of `partialTraceSample`. -/
theorem partialTraceSample_def {V Ω : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (T₁ T₂ T₃ : Ω → Finset V) (x : V → Ω → ℝ) :
    partialTraceSample A T₁ T₂ T₃ x =
      fun ω ↦ partialTraceQuadForm A (T₁ ω) (T₂ ω) (T₃ ω) (fun i ↦ x i ω) := by rfl

/-- Pointwise evaluation of `partialTraceSample`. -/
@[simp, grind =]
theorem partialTraceSample_apply {V Ω : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (T₁ T₂ T₃ : Ω → Finset V) (x : V → Ω → ℝ) (ω : Ω) :
    partialTraceSample A T₁ T₂ T₃ x ω =
      partialTraceQuadForm A (T₁ ω) (T₂ ω) (T₃ ω) (fun i ↦ x i ω) := by rfl

/-- The single-sample partial-trace estimator of the zero matrix vanishes identically. -/
@[grind =]
theorem partialTraceSample_zero_matrix {V Ω : Type*} [Fintype V] [DecidableEq V]
    (T₁ T₂ T₃ : Ω → Finset V) (x : V → Ω → ℝ) (ω : Ω) :
    partialTraceSample (0 : Matrix V V ℝ) T₁ T₂ T₃ x ω = 0 := by
  simp

/-- A measurable finite-subset-valued random variable `T : Ω → Finset V` induces a measurable
row-block projector `ω ↦ Matrix.rowBlockProj V (T ω)`. -/
theorem measurable_rowBlockProj_of_measurable {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    {T : Ω → Finset V} (hT : Measurable T) :
    Measurable (fun ω ↦ Matrix.rowBlockProj V (T ω)) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · have hm : MeasurableSet {ω | i ∈ T ω} :=
      measurableSet_setOfPred.2 ((measurable_finset_mem i).comp hT)
    simpa [Matrix.rowBlockProj_apply] using Measurable.ite hm measurable_const measurable_const
  · simp [Matrix.rowBlockProj_apply, hij]

/-- Measurability of `partialTraceSample` when `T₁, T₂, T₃` and every coordinate `x i` are
measurable. -/
theorem measurable_partialTraceSample {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] (A : Matrix V V ℝ) {T₁ T₂ T₃ : Ω → Finset V} {x : V → Ω → ℝ}
    (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) (hT₃ : Measurable T₃)
    (hx : ∀ i, Measurable (x i)) :
    Measurable (partialTraceSample A T₁ T₂ T₃ x) := by
  have hmem (T : Ω → Finset V) (hT : Measurable T) (v : V) :
      Measurable (fun ω ↦ if v ∈ T ω then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_setOfPred.2 ((measurable_finset_mem v).comp hT))
      measurable_const measurable_const
  simp_rw [partialTraceSample_def, partialTraceQuadForm_eq_sum_four]
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        Finset.measurable_sum Finset.univ fun l _ ↦ ?_
  exact ((((hmem T₃ hT₃ i).mul (hmem T₂ hT₂ j)).mul (hmem T₁ hT₁ k)).mul
    measurable_const).mul ((hx i).mul (hx l))

/-- Marginal-probability normalized `n`-sample partial-trace estimator
`((n : ℝ) * p₁ ^ 3)⁻¹ * ∑ k : Fin n, partialTraceSample A (T k 0) (T k 1) (T k 2) (x k) ω`. -/
noncomputable def partialTraceEstByProb {V Ω : Type*} [Fintype V] [DecidableEq V]
    (p₁ : ℝ) (n : ℕ) (A : Matrix V V ℝ) (T : Fin n → Fin 3 → Ω → Finset V)
    (x : Fin n → V → Ω → ℝ) (ω : Ω) : ℝ :=
  ((n : ℝ) * p₁ ^ 3)⁻¹ *
    ∑ k : Fin n, partialTraceSample A (T k 0) (T k 1) (T k 2) (x k) ω

/-- Definitional expansion of `partialTraceEstByProb`. -/
theorem partialTraceEstByProb_def {V Ω : Type*} [Fintype V] [DecidableEq V]
    (p₁ : ℝ) (n : ℕ) (A : Matrix V V ℝ) (T : Fin n → Fin 3 → Ω → Finset V)
    (x : Fin n → V → Ω → ℝ) :
    partialTraceEstByProb p₁ n A T x = fun ω ↦
      ((n : ℝ) * p₁ ^ 3)⁻¹ *
        ∑ k : Fin n, partialTraceSample A (T k 0) (T k 1) (T k 2) (x k) ω := by rfl

/-- Pointwise evaluation of `partialTraceEstByProb`. -/
@[simp, grind =]
theorem partialTraceEstByProb_apply {V Ω : Type*} [Fintype V] [DecidableEq V]
    (p₁ : ℝ) (n : ℕ) (A : Matrix V V ℝ) (T : Fin n → Fin 3 → Ω → Finset V)
    (x : Fin n → V → Ω → ℝ) (ω : Ω) :
    partialTraceEstByProb p₁ n A T x ω =
      ((n : ℝ) * p₁ ^ 3)⁻¹ *
        ∑ k : Fin n, partialTraceSample A (T k 0) (T k 1) (T k 2) (x k) ω := by rfl

/-- With `n = 0` samples, `partialTraceEstByProb` vanishes identically. -/
theorem partialTraceEstByProb_zero {V Ω : Type*} [Fintype V] [DecidableEq V]
    (p₁ : ℝ) (A : Matrix V V ℝ) (T : Fin 0 → Fin 3 → Ω → Finset V)
    (x : Fin 0 → V → Ω → ℝ) (ω : Ω) :
    partialTraceEstByProb p₁ 0 A T x ω = 0 := by
  simp

/-- The marginal-probability partial-trace estimator of the zero matrix vanishes identically. -/
theorem partialTraceEstByProb_zero_matrix {V Ω : Type*} [Fintype V] [DecidableEq V]
    (p₁ : ℝ) (n : ℕ) (T : Fin n → Fin 3 → Ω → Finset V) (x : Fin n → V → Ω → ℝ) (ω : Ω) :
    partialTraceEstByProb p₁ n (0 : Matrix V V ℝ) T x ω = 0 := by
  simp

/-- Fixed-cardinality `n`-sample partial-trace estimator
`((N : ℝ) ^ 3 / ((n : ℝ) * (T : ℝ) ^ 3)) * ∑ k, partialTraceSample A ... (x k) ω`. -/
noncomputable def partialTraceEst {V Ω : Type*} [Fintype V] [DecidableEq V]
    (N T n : ℕ) (A : Matrix V V ℝ) (T_samp : Fin n → Fin 3 → Ω → Finset V)
    (x : Fin n → V → Ω → ℝ) (ω : Ω) : ℝ :=
  ((N : ℝ) ^ 3 / ((n : ℝ) * (T : ℝ) ^ 3)) *
    ∑ k : Fin n, partialTraceSample A (T_samp k 0) (T_samp k 1) (T_samp k 2) (x k) ω

/-- Definitional expansion of `partialTraceEst`. -/
theorem partialTraceEst_def {V Ω : Type*} [Fintype V] [DecidableEq V]
    (N T n : ℕ) (A : Matrix V V ℝ) (T_samp : Fin n → Fin 3 → Ω → Finset V)
    (x : Fin n → V → Ω → ℝ) :
    partialTraceEst N T n A T_samp x = fun ω ↦
      ((N : ℝ) ^ 3 / ((n : ℝ) * (T : ℝ) ^ 3)) *
        ∑ k : Fin n, partialTraceSample A (T_samp k 0) (T_samp k 1) (T_samp k 2) (x k) ω := by rfl

/-- Pointwise evaluation of `partialTraceEst`. -/
@[simp, grind =]
theorem partialTraceEst_apply {V Ω : Type*} [Fintype V] [DecidableEq V]
    (N T n : ℕ) (A : Matrix V V ℝ) (T_samp : Fin n → Fin 3 → Ω → Finset V)
    (x : Fin n → V → Ω → ℝ) (ω : Ω) :
    partialTraceEst N T n A T_samp x ω =
      ((N : ℝ) ^ 3 / ((n : ℝ) * (T : ℝ) ^ 3)) *
        ∑ k : Fin n, partialTraceSample A (T_samp k 0) (T_samp k 1) (T_samp k 2) (x k) ω := by rfl

/-- With `n = 0` samples, `partialTraceEst` vanishes identically. -/
theorem partialTraceEst_zero {V Ω : Type*} [Fintype V] [DecidableEq V]
    (N T : ℕ) (A : Matrix V V ℝ) (T_samp : Fin 0 → Fin 3 → Ω → Finset V)
    (x : Fin 0 → V → Ω → ℝ) (ω : Ω) :
    partialTraceEst N T 0 A T_samp x ω = 0 := by
  simp

/-- The fixed-cardinality partial-trace estimator of the zero matrix vanishes identically. -/
theorem partialTraceEst_zero_matrix {V Ω : Type*} [Fintype V] [DecidableEq V]
    (N T n : ℕ) (T_samp : Fin n → Fin 3 → Ω → Finset V)
    (x : Fin n → V → Ω → ℝ) (ω : Ω) :
    partialTraceEst N T n (0 : Matrix V V ℝ) T_samp x ω = 0 := by
  simp

/-- When `N ≠ 0`, `T ≠ 0`, and `p₁ = (T : ℝ) / N`, `partialTraceEst` coincides with
`partialTraceEstByProb`. -/
theorem partialTraceEst_eq_partialTraceEstByProb {V Ω : Type*} [Fintype V] [DecidableEq V]
    {N T n : ℕ} {p₁ : ℝ} (hN : N ≠ 0) (hT : T ≠ 0) (hp₁ : p₁ = (T : ℝ) / N)
    (A : Matrix V V ℝ) (T_samp : Fin n → Fin 3 → Ω → Finset V)
    (x : Fin n → V → Ω → ℝ) (ω : Ω) :
    partialTraceEst N T n A T_samp x ω = partialTraceEstByProb p₁ n A T_samp x ω := by
  rw [partialTraceEst_apply, partialTraceEstByProb_apply, hp₁]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hcoef : (N : ℝ) ^ 3 / ((n : ℝ) * (T : ℝ) ^ 3) = ((n : ℝ) * ((T : ℝ) / N) ^ 3)⁻¹ := by
      field_simp [hNr, hTr, hnr]
    rw [hcoef]

end PartialTraceDefs

/-! ### 2. Unbiasedness of the Partial-Trace Estimator -/

section Unbiasedness

private noncomputable def subsetIndProd {V Ω : Type*} (T : Fin 3 → Ω → Finset V)
    (k j i : V) (ω : Ω) : ℝ :=
  ∏ a : Fin 3, {ω' | ![k, j, i] a ∈ T a ω'}.indicator (fun _ ↦ (1 : ℝ)) ω

private lemma subsetIndProd_eq_ite {V Ω : Type*} [DecidableEq V] (T : Fin 3 → Ω → Finset V)
    (k j i : V) (ω : Ω) :
    subsetIndProd T k j i ω =
      (if i ∈ T 2 ω then (1 : ℝ) else 0) * (if j ∈ T 1 ω then (1 : ℝ) else 0) *
        (if k ∈ T 0 ω then (1 : ℝ) else 0) := by
  by_cases hi : i ∈ T 2 ω <;> by_cases hj : j ∈ T 1 ω <;> by_cases hk : k ∈ T 0 ω <;>
    simp [subsetIndProd, Fin.prod_univ_three, Set.indicator_apply, hi, hj, hk]

private lemma measurable_subsetIndProd {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Fin 3 → Ω → Finset V} {p₁ p₂ : ℝ} (hT : ∀ a : Fin 3, IsPairwiseSymmSubset μ (T a) p₁ p₂)
    (k j i : V) :
    Measurable (subsetIndProd T k j i) := by
  refine Finset.measurable_prod Finset.univ fun a _ ↦ ?_
  exact (hT a).measurable_indicator (![k, j, i] a)

private lemma abs_subsetIndProd_le_one {V Ω : Type*} (T : Fin 3 → Ω → Finset V) (k j i : V)
    (ω : Ω) : ‖subsetIndProd T k j i ω‖ ≤ 1 := by
  rw [Real.norm_eq_abs, subsetIndProd, Fin.prod_univ_three]
  have h (a : Fin 3) :
      |{ω' | ![k, j, i] a ∈ T a ω'}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
    by_cases ha : ![k, j, i] a ∈ T a ω <;> simp [ha]
  exact abs_mul_le_one (abs_mul_le_one (h 0) (h 1)) (h 2)

private lemma integrable_partialTrace_term {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Fin 3 → Ω → Finset V} {p₁ p₂ : ℝ} (hT : ∀ a : Fin 3, IsPairwiseSymmSubset μ (T a) p₁ p₂)
    {x : V → Ω → ℝ} (hx_int : ∀ i j, Integrable (fun ω ↦ x i ω * x j ω) μ)
    (c : ℝ) (i j k l : V) :
    Integrable (fun ω ↦ c * ((x i ω * x l ω) * subsetIndProd T k j i ω)) μ := by
  have hmul : Integrable (fun ω ↦ subsetIndProd T k j i ω * (x i ω * x l ω)) μ :=
    (hx_int i l).bdd_mul (measurable_subsetIndProd hT k j i).aestronglyMeasurable
      (Eventually.of_forall (abs_subsetIndProd_le_one T k j i))
  simpa [mul_comm, mul_assoc] using hmul.const_mul c

private lemma partialTraceSample_eq_sum_four_indProd {V Ω : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (T : Fin 3 → Ω → Finset V) (x : V → Ω → ℝ) (ω : Ω) :
    partialTraceSample A (T 0) (T 1) (T 2) x ω =
      ∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V,
        (A i j * A j k * A k l) * ((x i ω * x l ω) * subsetIndProd T k j i ω) := by
  rw [partialTraceSample_apply, partialTraceQuadForm_eq_sum_four]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [subsetIndProd_eq_ite]
  ring

private lemma rademacher_pair_integrable_and_iso {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} {x : V → Ω → ℝ} (hx_ind : iIndepFun x μ)
    (hx_law : ∀ i, HasLaw (x i) TauCeti.Probability.rademacherMeasure μ) :
    (∀ i j, Integrable (fun ω ↦ x i ω * x j ω) μ) ∧
      (∀ i j, ∫ ω, x i ω * x j ω ∂μ = if i = j then 1 else 0) := by
  have hprob : IsProbabilityMeasure μ := hx_ind.isProbabilityMeasure
  have hae (i : V) : ∀ᵐ ω ∂μ, x i ω = 1 ∨ x i ω = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hx_law i).map_eq
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · refine Integrable.of_bound
      ((hx_law i).aemeasurable.aestronglyMeasurable.mul
        (hx_law j).aemeasurable.aestronglyMeasurable) 1 ?_
    filter_upwards [hae i, hae j] with ω hi hj
    have h1 : |x i ω| = 1 := by rcases hi with h | h <;> simp [h]
    have h2 : |x j ω| = 1 := by rcases hj with h | h <;> simp [h]
    simp [Real.norm_eq_abs, h1, h2]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq : (fun ω ↦ x i ω * x i ω) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
        (hae i).mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
      rw [integral_congr_ae hsq, integral_const, probReal_univ, one_smul]
    · simp only [hij, ↓reduceIte]
      rw [IndepFun.integral_fun_mul_eq_mul_integral (hx_ind.indepFun hij)
        (hx_law i).aemeasurable.aestronglyMeasurable
        (hx_law j).aemeasurable.aestronglyMeasurable,
        (hx_law i).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure, zero_mul]

/-- Integrability of `partialTraceSample` when each row selection satisfies `IsPairwiseSymmSubset`
and every coordinate pair `ω ↦ x i ω * x j ω` is integrable. -/
theorem integrable_partialTraceSample_of_isotropic {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} (A : Matrix V V ℝ)
    {T : Fin 3 → Ω → Finset V} {p₁ p₂ : ℝ} (hT : ∀ a : Fin 3, IsPairwiseSymmSubset μ (T a) p₁ p₂)
    {x : V → Ω → ℝ} (hx_int : ∀ i j, Integrable (fun ω ↦ x i ω * x j ω) μ) :
    Integrable (fun ω ↦ partialTraceSample A (T 0) (T 1) (T 2) x ω) μ := by
  simp_rw [partialTraceSample_eq_sum_four_indProd]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦
          integrable_partialTrace_term hT hx_int (A i j * A j k * A k l) i j k l

/-- **Single-sample unbiasedness for isotropic probes**: if `T 0, T 1, T 2` are mutually
independent `IsPairwiseSymmSubset` selections with inclusion probability `p₁`, and `x` is
isotropic and independent of `T`, then
`∫ ω, partialTraceSample A (T 0) (T 1) (T 2) x ω ∂μ = p₁ ^ 3 * (A ^ 3).trace`. -/
theorem integral_partialTraceSample_eq_of_isotropic {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} (A : Matrix V V ℝ)
    {T : Fin 3 → Ω → Finset V} {p₁ p₂ : ℝ}
    (hT : ∀ a : Fin 3, IsPairwiseSymmSubset μ (T a) p₁ p₂)
    (hT_ind : iIndepFun T μ) {x : V → Ω → ℝ}
    (hxT_ind : IndepFun (fun ω i ↦ x i ω) (fun ω a ↦ T a ω) μ)
    (hx_int : ∀ i j, Integrable (fun ω ↦ x i ω * x j ω) μ)
    (hx_iso : ∀ i j, ∫ ω, x i ω * x j ω ∂μ = if i = j then 1 else 0) :
    ∫ ω, partialTraceSample A (T 0) (T 1) (T 2) x ω ∂μ = p₁ ^ 3 * (A ^ 3).trace := by
  have hint_prod (i j k l : V) :
      Integrable (fun ω ↦ (A i j * A j k * A k l) *
        ((x i ω * x l ω) * subsetIndProd T k j i ω)) μ :=
    integrable_partialTrace_term hT hx_int (A i j * A j k * A k l) i j k l
  have hind_term (i j k l : V) :
      IndepFun (fun ω ↦ x i ω * x l ω) (subsetIndProd T k j i) μ := by
    have hφ : Measurable (fun v : V → ℝ ↦ v i * v l) :=
      (measurable_pi_apply i).mul (measurable_pi_apply l)
    have hψ : Measurable (fun t : Fin 3 → Finset V ↦
        ∏ a : Fin 3, if ![k, j, i] a ∈ t a then (1 : ℝ) else 0) := by
      refine Finset.measurable_prod Finset.univ fun a _ ↦ ?_
      exact Measurable.ite
        (measurableSet_setOfPred.2 ((measurable_finset_mem (![k, j, i] a)).comp
          (measurable_pi_apply a)))
        measurable_const measurable_const
    have hcomp := hxT_ind.comp hφ hψ
    refine hcomp.congr EventuallyEq.rfl (Eventually.of_forall fun ω ↦ ?_)
    simp [subsetIndProd, Set.indicator_apply]
  have hint_ind (k j i : V) :
      ∫ ω, subsetIndProd T k j i ω ∂μ = p₁ ^ 3 := by
    have hind_a :
        iIndepFun (fun a ω ↦ {ω' | ![k, j, i] a ∈ T a ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
      have hmeas (a : Fin 3) :
          Measurable (fun s : Finset V ↦ if ![k, j, i] a ∈ s then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_setOfPred.2 (measurable_finset_mem _))
          measurable_const measurable_const
      refine (hT_ind.comp _ hmeas).congr fun a ↦ Eventually.of_forall fun ω ↦ ?_
      simp [Set.indicator_apply]
    simp_rw [subsetIndProd]
    rw [hind_a.integral_fun_prod_eq_prod_integral fun a ↦
        ((hT a).measurable_indicator (![k, j, i] a)).aestronglyMeasurable]
    simp_rw [fun a : Fin 3 ↦ (hT a).integral_indicator (![k, j, i] a)]
    simp
  have hterm_val (i j k l : V) :
      ∫ ω, (A i j * A j k * A k l) * ((x i ω * x l ω) * subsetIndProd T k j i ω) ∂μ =
        A i j * A j k * A k l * ((if i = l then (1 : ℝ) else 0) * p₁ ^ 3) := by
    rw [integral_const_mul,
      IndepFun.integral_fun_mul_eq_mul_integral (hind_term i j k l)
        (hx_int i l).aestronglyMeasurable (measurable_subsetIndProd hT k j i).aestronglyMeasurable,
      hx_iso i l, hint_ind k j i]
  simp_rw [partialTraceSample_eq_sum_four_indProd]
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦
          integrable_finsetSum Finset.univ fun l _ ↦ hint_prod i j k l]
  have hsum :
      (∑ i : V, ∫ ω, ∑ j : V, ∑ k : V, ∑ l : V,
          (A i j * A j k * A k l) * ((x i ω * x l ω) * subsetIndProd T k j i ω) ∂μ) =
        ∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V,
          A i j * A j k * A k l * ((if i = l then (1 : ℝ) else 0) * p₁ ^ 3) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦
          integrable_finsetSum Finset.univ fun l _ ↦ hint_prod i j k l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hint_prod i j k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint_prod i j k l]
    exact Finset.sum_congr rfl fun l _ ↦ hterm_val i j k l
  rw [hsum]
  have htrace :
      (∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V,
          A i j * A j k * A k l * ((if i = l then (1 : ℝ) else 0) * p₁ ^ 3)) =
        p₁ ^ 3 * (A ^ 3).trace := by
    simp only [pow_three, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp only [↓reduceIte, one_mul]
    ring
  exact htrace

/-- **Single-sample unbiasedness for Rademacher probes**: if `x` has independent Rademacher
coordinates, `T 0, T 1, T 2` are mutually independent `IsPairwiseSymmSubset` selections with
inclusion probability `p₁`, and `x` is independent of `T`, then
`∫ ω, partialTraceSample A (T 0) (T 1) (T 2) x ω ∂μ = p₁ ^ 3 * (A ^ 3).trace`. -/
theorem integral_partialTraceSample_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} (A : Matrix V V ℝ)
    {T : Fin 3 → Ω → Finset V} {p₁ p₂ : ℝ}
    (hT : ∀ a : Fin 3, IsPairwiseSymmSubset μ (T a) p₁ p₂)
    (hT_ind : iIndepFun T μ) {x : V → Ω → ℝ}
    (hxT_ind : IndepFun (fun ω i ↦ x i ω) (fun ω a ↦ T a ω) μ)
    (hx_ind : iIndepFun x μ)
    (hx_law : ∀ i, HasLaw (x i) TauCeti.Probability.rademacherMeasure μ) :
    ∫ ω, partialTraceSample A (T 0) (T 1) (T 2) x ω ∂μ = p₁ ^ 3 * (A ^ 3).trace := by
  obtain ⟨hx_int, hx_iso⟩ := rademacher_pair_integrable_and_iso hx_ind hx_law
  exact integral_partialTraceSample_eq_of_isotropic A hT hT_ind hxT_ind hx_int hx_iso

/-- **Unbiasedness of `partialTraceEstByProb`**: for `0 < n`, `p₁ ≠ 0`, per-sample mutually
independent `IsPairwiseSymmSubset` selections `T_samp k` with marginal probability `p₁`, and
independent Rademacher probes `x k`,
`∫ ω, partialTraceEstByProb p₁ n A T_samp x ω ∂μ = (A ^ 3).trace`. -/
theorem integral_partialTraceEstByProb_eq_trace {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {p₁ p₂ : ℝ} {n : ℕ} (hn : 0 < n) (hp₁ : p₁ ≠ 0)
    (A : Matrix V V ℝ) {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    ∫ ω, partialTraceEstByProb p₁ n A T_samp x ω ∂μ = (A ^ 3).trace := by
  have hint_pair (k : Fin n) := rademacher_pair_integrable_and_iso (hx_ind k) (hx_law k)
  have hsamp_int (k : Fin n) :
      Integrable (fun ω ↦ partialTraceSample A (T_samp k 0) (T_samp k 1) (T_samp k 2) (x k) ω) μ :=
    integrable_partialTraceSample_of_isotropic A (hT k) (hint_pair k).1
  simp_rw [partialTraceEstByProb_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hsamp_int k,
    Finset.sum_congr rfl fun k _ ↦
      integral_partialTraceSample_eq A (hT k) (hT_ind k) (hxT_ind k) (hx_ind k) (hx_law k),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hnr, hp₁]

/-- **Unbiasedness of `partialTraceEst`**: for fixed subset cardinality `1 ≤ t_card ≤ |V|`,
`0 < n`, per-sample mutually independent `IsPairwiseSymmSubset` selections `T_samp k` almost
surely of cardinality `t_card`, and independent Rademacher probes `x k`,
`∫ ω, partialTraceEst (Fintype.card V) t_card n A T_samp x ω ∂μ = (A ^ 3).trace`. -/
theorem integral_partialTraceEst_eq_trace {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {t_card n : ℕ} {p₁ p₂ : ℝ}
    (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V) (hn : 0 < n)
    (A : Matrix V V ℝ) {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hcard : ∀ k a, ∀ᵐ ω ∂μ, (T_samp k a ω).card = t_card)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    ∫ ω, partialTraceEst (Fintype.card V) t_card n A T_samp x ω ∂μ = (A ^ 3).trace := by
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le ht_pos ht_le)
  have : IsProbabilityMeasure μ := (hx_ind ⟨0, hn⟩).isProbabilityMeasure
  have hp₁_eq : p₁ = (t_card : ℝ) / Fintype.card V :=
    (hT ⟨0, hn⟩ 0).single_eq_card_div (hcard ⟨0, hn⟩ 0)
  have hN_ne : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have ht_ne : t_card ≠ 0 := by omega
  have hp₁_ne : p₁ ≠ 0 := by
    rw [hp₁_eq]
    exact div_ne_zero (Nat.cast_ne_zero.mpr ht_ne) (Nat.cast_ne_zero.mpr hN_ne)
  simp_rw [partialTraceEst_eq_partialTraceEstByProb hN_ne ht_ne hp₁_eq]
  exact integral_partialTraceEstByProb_eq_trace hn hp₁_ne A hT hT_ind hxT_ind hx_ind hx_law

/-- Unbiasedness of `(1 / 6) * partialTraceEstByProb p₁ n (G.adjMatrix ℝ) T_samp x` for the
triangle count `(G.cliqueFinset 3).card`. -/
theorem integral_one_sixth_partialTraceEstByProb_eq_card_cliqueFinset {V Ω : Type*}
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [MeasurableSpace Ω] {μ : Measure Ω} {p₁ p₂ : ℝ} {n : ℕ} (hn : 0 < n) (hp₁ : p₁ ≠ 0)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    (1 / 6 : ℝ) *
        ∫ ω, partialTraceEstByProb p₁ n (G.adjMatrix ℝ) T_samp x ω ∂μ =
      ((G.cliqueFinset 3).card : ℝ) := by
  rw [integral_partialTraceEstByProb_eq_trace hn hp₁ (G.adjMatrix ℝ) hT hT_ind hxT_ind hx_ind
      hx_law, card_cliqueFinset_three_eq_one_sixth_trace_adjMatrix_cube G]

/-- Unbiasedness of `(1 / 6) * partialTraceEst (Fintype.card V) t_card n (G.adjMatrix ℝ) T_samp x`
for the triangle count `(G.cliqueFinset 3).card`. -/
theorem integral_one_sixth_partialTraceEst_eq_card_cliqueFinset {V Ω : Type*}
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [MeasurableSpace Ω] {μ : Measure Ω} {t_card n : ℕ} {p₁ p₂ : ℝ}
    (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V) (hn : 0 < n)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hcard : ∀ k a, ∀ᵐ ω ∂μ, (T_samp k a ω).card = t_card)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    (1 / 6 : ℝ) *
        ∫ ω, partialTraceEst (Fintype.card V) t_card n (G.adjMatrix ℝ) T_samp x ω ∂μ =
      ((G.cliqueFinset 3).card : ℝ) := by
  rw [integral_partialTraceEst_eq_trace ht_pos ht_le hn (G.adjMatrix ℝ) hT hcard hT_ind hxT_ind
      hx_ind hx_law, card_cliqueFinset_three_eq_one_sixth_trace_adjMatrix_cube G]

end Unbiasedness

end Papers.arxiv_2606_22629
