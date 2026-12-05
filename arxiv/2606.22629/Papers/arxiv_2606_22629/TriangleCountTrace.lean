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

public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Triangle Counting via Adjacency Cube Trace and Classical Hutchinson Estimation

Formalizes the deterministic triangle-count trace identity, unbiasedness of Hutchinson's
classical trace estimator under isotropic and Rademacher probing vectors, evaluation metrics,
and concrete finite graph witnesses from Soumyadip Ghosh, Lior Horesh, Vasileios Kalantzis,
Yingdong Lu, Tomasz Nowicki, and Shashanka Ubaru,
*Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete Matrix-Vector
Products* (`arXiv:2606.22629v1`, compiled text of
`Triangle_Counting_submission.tex` strictly before
`\end{document}`):

1. **Triangle-count adjacency cube trace identity**:
   connects the canonical triangle-count carrier `SimpleGraph.triangleCount`
   (`G.triangleCount = #(G.cliqueFinset 3)` from `PaperLib.Combinatorics.TrianglePacking.Basic`)
   and `SimpleGraph.trace_adjMatrix_cube_eq_six_mul_triangleCount`
   (`((G.adjMatrix ℝ) ^ 3).trace = 6 * (G.triangleCount : ℝ)` from
   `PaperLib.Combinatorics.SpectralGraph.OddCycleMoments`) to the over-`ℕ` trace identity
   `((G.adjMatrix ℕ) ^ 3).trace = 6 * G.triangleCount` and the one-sixth triangle-count formula
   `(G.triangleCount : ℝ) = (1 / 6 : ℝ) * ((G.adjMatrix ℝ) ^ 3).trace` (and equivalently for
   `((G.cliqueFinset 3).card : ℝ)`).
2. **Isotropic and Rademacher classical Hutchinson estimation**:
   proves `∫ ω, quadForm M x ω ∂μ = M.trace` solely from integrability and the isotropic
   covariance condition `∫ ω, x i ω * x j ω ∂μ = if i = j then 1 else 0` (no independence
   assumed), defines the classical $n$-sample triangle trace estimator
   `classicalTriangleTraceEst`, and proves unbiasedness for both isotropic and independent
   Rademacher probes, as well as
   `∫ ω, (1 / 6 : ℝ) * classicalTriangleTraceEst (G.adjMatrix ℝ) n x ω ∂μ =`
   `((G.cliqueFinset 3).card : ℝ)`.
3. **Evaluation metrics**:
   defines relative error `triangleRelError` and 95% confidence interval half-width
   `confidenceIntervalHalfWidth` with nonnegativity and boundary identities.
4. **Concrete non-vacuity witnesses**:
   verifies all identities on the complete triangle `⊤ : SimpleGraph (Fin 3)` (together with
   its product Rademacher space `Fin 1 × Fin 3 → ℝ`), the 4-vertex diamond graph
   `diamondGraphFinFour` ($K_4$ minus edge $(0, 3)$), and the triangle-free path
   `pathGraph 3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_22629.trace_adjMatrix_cube_eq_six_mul_triangleCount_nat`,
  `Papers.arxiv_2606_22629.trace_adjMatrix_cube_eq_six_mul_card_cliqueFinset`,
  `Papers.arxiv_2606_22629.triangleCount_eq_one_sixth_trace_adjMatrix_cube`,
  `Papers.arxiv_2606_22629.card_cliqueFinset_three_eq_one_sixth_trace_adjMatrix_cube`.
- `Papers.arxiv_2606_22629.integral_quadForm_eq_trace_of_isotropic`,
  `Papers.arxiv_2606_22629.classicalTriangleTraceEst`,
  `Papers.arxiv_2606_22629.classicalTriangleTraceEst_def`,
  `Papers.arxiv_2606_22629.classicalTriangleTraceEst_apply`,
  `Papers.arxiv_2606_22629.classicalTriangleTraceEst_zero`,
  `Papers.arxiv_2606_22629.integral_classicalTriangleTraceEst_eq_trace_of_isotropic`,
  `Papers.arxiv_2606_22629.integral_classicalTriangleTraceEst_eq_trace_rademacher`,
  `Papers.arxiv_2606_22629.integral_one_sixth_classicalTriangleTraceEst_eq_triangleCount`,
  `Papers.arxiv_2606_22629.integral_one_sixth_classicalTriangleTraceEst_eq_card_cliqueFinset`.
- `Papers.arxiv_2606_22629.triangleRelError`, `Papers.arxiv_2606_22629.triangleRelError_def`,
  `Papers.arxiv_2606_22629.triangleRelError_nonneg`,
  `Papers.arxiv_2606_22629.triangleRelError_eq_zero_iff`,
  `Papers.arxiv_2606_22629.triangleRelError_self`,
  `Papers.arxiv_2606_22629.confidenceIntervalHalfWidth`,
  `Papers.arxiv_2606_22629.confidenceIntervalHalfWidth_def`,
  `Papers.arxiv_2606_22629.confidenceIntervalHalfWidth_nonneg`,
  `Papers.arxiv_2606_22629.confidenceIntervalHalfWidth_zero`.
- `Papers.arxiv_2606_22629.completeGraph_fin_three_triangle_trace_witness`,
  `Papers.arxiv_2606_22629.diamondGraphFinFour`,
  `Papers.arxiv_2606_22629.diamondGraphFinFour_def`,
  `Papers.arxiv_2606_22629.diamondGraphFinFour_adj`,
  `Papers.arxiv_2606_22629.instDecidableRelDiamondGraphFinFourAdj`,
  `Papers.arxiv_2606_22629.diamondGraphFinFour_triangle_trace_witness`,
  `Papers.arxiv_2606_22629.pathGraph_fin_three_triangle_trace_witness`.

## Source correspondence

Corresponds to `Triangle_Counting_submission.tex`
(`arXiv:2606.22629v1`):
- Section 1 (`lines 305–309`, `382–384`),
  $\Delta(\mathcal{G}) = \frac{1}{6}\mathrm{Tr}(\mathbf{A}^3)$:
  `Papers.arxiv_2606_22629.trace_adjMatrix_cube_eq_six_mul_triangleCount_nat`,
  `Papers.arxiv_2606_22629.trace_adjMatrix_cube_eq_six_mul_card_cliqueFinset`,
  `Papers.arxiv_2606_22629.triangleCount_eq_one_sixth_trace_adjMatrix_cube`,
  `Papers.arxiv_2606_22629.card_cliqueFinset_three_eq_one_sixth_trace_adjMatrix_cube`.
- Section 1 (`lines 316–320`), isotropic Hutchinson identity
  $\mathbb{E}[\mathbf{x}^\top \mathbf{M} \mathbf{x}] = \mathrm{Tr}(\mathbf{M})$:
  `Papers.arxiv_2606_22629.integral_quadForm_eq_trace_of_isotropic`.
- Section 2 (`lines 406–413`), classical Hutchinson estimator
  $K_n = \frac{1}{n}\sum_{k=1}^n \mathbf{x}_k^\top \mathbf{A}^3 \mathbf{x}_k$
  (whose expectation is $\mathrm{Tr}(\mathbf{A}^3) = 6\Delta(\mathcal{G})$, so $\frac{1}{6} K_n$ is
  unbiased for $\Delta(\mathcal{G})$):
  `Papers.arxiv_2606_22629.classicalTriangleTraceEst`,
  `Papers.arxiv_2606_22629.integral_classicalTriangleTraceEst_eq_trace_of_isotropic`,
  `Papers.arxiv_2606_22629.integral_classicalTriangleTraceEst_eq_trace_rademacher`,
  `Papers.arxiv_2606_22629.integral_one_sixth_classicalTriangleTraceEst_eq_triangleCount`,
  `Papers.arxiv_2606_22629.integral_one_sixth_classicalTriangleTraceEst_eq_card_cliqueFinset`.
- Section 4 (`lines 857–872`), relative error and 95% confidence interval half-width:
  `Papers.arxiv_2606_22629.triangleRelError`,
  `Papers.arxiv_2606_22629.confidenceIntervalHalfWidth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22629

open MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Triangle Count and Adjacency Cube Trace Identities -/

section TriangleTrace

/-- Over `ℕ`, the trace of `(G.adjMatrix ℕ) ^ 3` equals `6 * G.triangleCount` (where
`G.triangleCount = #(G.cliqueFinset 3)`). -/
theorem trace_adjMatrix_cube_eq_six_mul_triangleCount_nat {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ((G.adjMatrix ℕ) ^ 3).trace = 6 * G.triangleCount := by
  have hmat : G.adjMatrix ℝ = (G.adjMatrix ℕ).map (Nat.castRingHom ℝ) := by
    ext i j
    by_cases hij : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hij]
  have hcast : (((G.adjMatrix ℕ) ^ 3).trace : ℝ) = ((G.adjMatrix ℝ) ^ 3).trace := by
    rw [hmat, ← (Nat.castRingHom ℝ).mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply,
      ← AddMonoidHom.map_trace]
    rfl
  have hreal := G.trace_adjMatrix_cube_eq_six_mul_triangleCount
  rw [← hcast] at hreal
  exact_mod_cast hreal

/-- The trace of `(G.adjMatrix ℝ) ^ 3` equals `6 * ((G.cliqueFinset 3).card : ℝ)`. -/
theorem trace_adjMatrix_cube_eq_six_mul_card_cliqueFinset {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ) ^ 3).trace = 6 * ((G.cliqueFinset 3).card : ℝ) := by
  rw [G.trace_adjMatrix_cube_eq_six_mul_triangleCount, G.triangleCount_def]

/-- The number of triangles `(G.triangleCount : ℝ)` equals
`(1 / 6) * ((G.adjMatrix ℝ) ^ 3).trace`. -/
theorem triangleCount_eq_one_sixth_trace_adjMatrix_cube {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (G.triangleCount : ℝ) = (1 / 6 : ℝ) * ((G.adjMatrix ℝ) ^ 3).trace := by
  rw [G.trace_adjMatrix_cube_eq_six_mul_triangleCount]
  ring

/-- The number of triangles `((G.cliqueFinset 3).card : ℝ)` equals
`(1 / 6) * ((G.adjMatrix ℝ) ^ 3).trace`. -/
theorem card_cliqueFinset_three_eq_one_sixth_trace_adjMatrix_cube {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ((G.cliqueFinset 3).card : ℝ) = (1 / 6 : ℝ) * ((G.adjMatrix ℝ) ^ 3).trace := by
  rw [← G.triangleCount_def]
  exact triangleCount_eq_one_sixth_trace_adjMatrix_cube G

end TriangleTrace

/-! ### 2. Isotropic Hutchinson Identity and Classical Triangle Trace Estimator -/

section ClassicalEstimator

/-- **Isotropic Hutchinson identity**: if every coordinate pair product `ω ↦ x i ω * x j ω` is
integrable with `∫ ω, x i ω * x j ω ∂μ = if i = j then 1 else 0`, then
`∫ ω, quadForm M x ω ∂μ = M.trace` without any independence hypothesis. -/
theorem integral_quadForm_eq_trace_of_isotropic {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} (M : Matrix V V ℝ) {x : V → Ω → ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ x i ω * x j ω) μ)
    (hiso : ∀ i j, ∫ ω, x i ω * x j ω ∂μ = if i = j then 1 else 0) :
    ∫ ω, quadForm M x ω ∂μ = M.trace := by
  have hterm (i j : V) : Integrable (fun ω ↦ M i j * x i ω * x j ω) μ := by
    simpa [mul_assoc] using (hint i j).const_mul (M i j)
  simp_rw [quadForm_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm i j]
  have hrow :
      (∑ j : V, ∫ ω, M i j * x i ω * x j ω ∂μ) = ∑ j : V, M i j * (if i = j then 1 else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (fun ω ↦ M i j * x i ω * x j ω) = fun ω ↦ M i j * (x i ω * x j ω) by
      funext ω; ring, integral_const_mul, hiso i j]
  rw [hrow]
  simp [Matrix.diag_apply]

/-- Classical $n$-sample Hutchinson estimator of `Tr(A ^ 3)` using probing vectors `x`. -/
noncomputable def classicalTriangleTraceEst {V Ω : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (n : ℕ) (x : Fin n → V → Ω → ℝ) (ω : Ω) : ℝ :=
  hutchinsonSampleEst (A ^ 3) n x ω

/-- Definitional expansion of `classicalTriangleTraceEst`. -/
theorem classicalTriangleTraceEst_def {V Ω : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (n : ℕ) (x : Fin n → V → Ω → ℝ) :
    classicalTriangleTraceEst A n x = hutchinsonSampleEst (A ^ 3) n x := by rfl

/-- Evaluation of `classicalTriangleTraceEst` at `ω`. -/
@[simp, grind =]
theorem classicalTriangleTraceEst_apply {V Ω : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (n : ℕ) (x : Fin n → V → Ω → ℝ) (ω : Ω) :
    classicalTriangleTraceEst A n x ω = hutchinsonSampleEst (A ^ 3) n x ω := by rfl

/-- With `n = 0` samples, `classicalTriangleTraceEst` vanishes identically. -/
theorem classicalTriangleTraceEst_zero {V Ω : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (x : Fin 0 → V → Ω → ℝ) (ω : Ω) :
    classicalTriangleTraceEst A 0 x ω = 0 := by
  simp

/-- Unbiasedness of `classicalTriangleTraceEst` for isotropic probes (`0 < n`). -/
theorem integral_classicalTriangleTraceEst_eq_trace_of_isotropic {V Ω : Type*} [Fintype V]
    [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω} (A : Matrix V V ℝ) {n : ℕ}
    (hn : 0 < n) {x : Fin n → V → Ω → ℝ}
    (hint : ∀ k i j, Integrable (fun ω ↦ x k i ω * x k j ω) μ)
    (hiso : ∀ k i j, ∫ ω, x k i ω * x k j ω ∂μ = if i = j then 1 else 0) :
    ∫ ω, classicalTriangleTraceEst A n x ω ∂μ = (A ^ 3).trace := by
  have hquad_int (k : Fin n) : Integrable (fun ω ↦ quadForm (A ^ 3) (x k) ω) μ := by
    simp_rw [quadForm_def]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ by
        simpa [mul_assoc] using (hint k i j).const_mul ((A ^ 3) i j)
  have hfun : (fun ω ↦ classicalTriangleTraceEst A n x ω) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, quadForm (A ^ 3) (x k) ω := by
    funext ω
    rw [classicalTriangleTraceEst_apply, hutchinsonSampleEst_def]
    simp_rw [hutchinsonEst_def]
  rw [hfun, integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hquad_int k,
    Finset.sum_congr rfl fun k _ ↦
      integral_quadForm_eq_trace_of_isotropic (A ^ 3) (hint k) (hiso k),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Unbiasedness of `classicalTriangleTraceEst` for independent Rademacher probing vectors
(`0 < n`). -/
theorem integral_classicalTriangleTraceEst_eq_trace_rademacher {V Ω : Type*} [Fintype V]
    [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω} (A : Matrix V V ℝ) {n : ℕ}
    (hn : 0 < n) {x : Fin n → V → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin n × V ↦ x p.1 p.2) μ)
    (hx : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    ∫ ω, classicalTriangleTraceEst A n x ω ∂μ = (A ^ 3).trace := by
  have hprob : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hae (k : Fin n) (i : V) : ∀ᵐ ω ∂μ, x k i ω = 1 ∨ x k i ω = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hx k i).map_eq
  refine integral_classicalTriangleTraceEst_eq_trace_of_isotropic A hn (fun k i j ↦ ?_)
    (fun k i j ↦ ?_)
  · refine Integrable.of_bound
      ((hx k i).aemeasurable.aestronglyMeasurable.mul
        (hx k j).aemeasurable.aestronglyMeasurable) 1 ?_
    filter_upwards [hae k i, hae k j] with ω hi hj
    have h1 : |x k i ω| = 1 := by rcases hi with h | h <;> simp [h]
    have h2 : |x k j ω| = 1 := by rcases hj with h | h <;> simp [h]
    simp [Real.norm_eq_abs, h1, h2]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq : (fun ω ↦ x k i ω * x k i ω) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
        (hae k i).mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
      rw [integral_congr_ae hsq, integral_const, probReal_univ, one_smul]
    · simp only [hij, ↓reduceIte]
      have hind : IndepFun (x k i) (x k j) μ :=
        hindep.indepFun (show (k, i) ≠ (k, j) by simp [hij])
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind
        (hx k i).aemeasurable.aestronglyMeasurable
        (hx k j).aemeasurable.aestronglyMeasurable,
        (hx k i).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure, zero_mul]

/-- Unbiasedness of `(1 / 6) * classicalTriangleTraceEst (G.adjMatrix ℝ) n x` for the triangle
count `(G.triangleCount : ℝ)` under independent Rademacher probes (`0 < n`). -/
theorem integral_one_sixth_classicalTriangleTraceEst_eq_triangleCount {V Ω : Type*}
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} (hn : 0 < n) {x : Fin n → V → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin n × V ↦ x p.1 p.2) μ)
    (hx : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    ∫ ω, (1 / 6 : ℝ) * classicalTriangleTraceEst (G.adjMatrix ℝ) n x ω ∂μ =
      (G.triangleCount : ℝ) := by
  rw [integral_const_mul,
    integral_classicalTriangleTraceEst_eq_trace_rademacher (G.adjMatrix ℝ) hn hindep hx,
    triangleCount_eq_one_sixth_trace_adjMatrix_cube G]

/-- Unbiasedness of `(1 / 6) * classicalTriangleTraceEst (G.adjMatrix ℝ) n x` for the triangle
count `((G.cliqueFinset 3).card : ℝ)` under independent Rademacher probes (`0 < n`). -/
theorem integral_one_sixth_classicalTriangleTraceEst_eq_card_cliqueFinset {V Ω : Type*}
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} (hn : 0 < n) {x : Fin n → V → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin n × V ↦ x p.1 p.2) μ)
    (hx : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    ∫ ω, (1 / 6 : ℝ) * classicalTriangleTraceEst (G.adjMatrix ℝ) n x ω ∂μ =
      ((G.cliqueFinset 3).card : ℝ) := by
  rw [← G.triangleCount_def]
  exact integral_one_sixth_classicalTriangleTraceEst_eq_triangleCount G hn hindep hx

end ClassicalEstimator

/-! ### 3. Evaluation Metrics: Relative Error and 95% Confidence Interval Half-Width -/

section EvaluationMetrics

/-- Relative error `|est - exact| / exact` of a triangle-count estimate (`0` when `exact = 0`). -/
noncomputable def triangleRelError (est exact : ℝ) : ℝ := |est - exact| / exact

/-- Definitional unfolding of `triangleRelError`. -/
theorem triangleRelError_def (est exact : ℝ) :
    triangleRelError est exact = |est - exact| / exact := by rfl

/-- Relative error is nonnegative whenever `0 ≤ exact`. -/
theorem triangleRelError_nonneg (est : ℝ) {exact : ℝ} (hexact : 0 ≤ exact) :
    0 ≤ triangleRelError est exact := by
  rw [triangleRelError_def]
  exact div_nonneg (abs_nonneg _) hexact

/-- For nonzero `exact`, `triangleRelError est exact = 0` holds if and only if `est = exact`. -/
theorem triangleRelError_eq_zero_iff (est : ℝ) {exact : ℝ} (hexact : exact ≠ 0) :
    triangleRelError est exact = 0 ↔ est = exact := by
  rw [triangleRelError_def, div_eq_zero_iff, abs_eq_zero, sub_eq_zero, or_iff_left hexact]

/-- Relative error of an exact estimate vanishes (`exact ≠ 0`). -/
theorem triangleRelError_self {exact : ℝ} (hexact : exact ≠ 0) :
    triangleRelError exact exact = 0 :=
  (triangleRelError_eq_zero_iff exact hexact).mpr rfl

/-- Asymptotic normal 95% confidence interval half-width `(196 / 100) * s / Real.sqrt n`. -/
noncomputable def confidenceIntervalHalfWidth (s : ℝ) (n : ℕ) : ℝ :=
  (196 / 100 : ℝ) * s / Real.sqrt n

/-- Definitional unfolding of `confidenceIntervalHalfWidth`. -/
theorem confidenceIntervalHalfWidth_def (s : ℝ) (n : ℕ) :
    confidenceIntervalHalfWidth s n = (196 / 100 : ℝ) * s / Real.sqrt n := by rfl

/-- The 95% confidence interval half-width is nonnegative whenever `0 ≤ s`. -/
theorem confidenceIntervalHalfWidth_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    0 ≤ confidenceIntervalHalfWidth s n := by
  rw [confidenceIntervalHalfWidth_def]
  positivity

/-- For `n = 0` samples, `confidenceIntervalHalfWidth` evaluates to `0`. -/
theorem confidenceIntervalHalfWidth_zero (s : ℝ) :
    confidenceIntervalHalfWidth s 0 = 0 := by
  simp [confidenceIntervalHalfWidth_def]

end EvaluationMetrics

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete triangle-trace and Rademacher Hutchinson witness on `⊤ : SimpleGraph (Fin 3)`. -/
theorem completeGraph_fin_three_triangle_trace_witness :
    ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3).card = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).triangleCount = 1 ∧
      (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 3).trace = 6 ∧
      (∫ ω : Fin 1 × Fin 3 → ℝ,
        classicalTriangleTraceEst ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 1
          (fun k i ω ↦ ω (k, i)) ω
        ∂(Measure.pi fun _ : Fin 1 × Fin 3 ↦ TauCeti.Probability.rademacherMeasure) = 6) ∧
      (∫ ω : Fin 1 × Fin 3 → ℝ,
        (1 / 6 : ℝ) * classicalTriangleTraceEst ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 1
          (fun k i ω ↦ ω (k, i)) ω
        ∂(Measure.pi fun _ : Fin 1 × Fin 3 ↦ TauCeti.Probability.rademacherMeasure) = 1) := by
  have hclq : (⊤ : SimpleGraph (Fin 3)).cliqueFinset 3 = {Finset.univ} := by
    ext s
    simp only [mem_cliqueFinset_iff, isNClique_iff, IsClique.top, true_and,
      Finset.mem_singleton]
    exact ⟨fun hs ↦ Finset.eq_univ_of_card s (by simpa using hs), fun hs ↦ by simp [hs]⟩
  have hcard : ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3).card = 1 := by
    rw [hclq, Finset.card_singleton]
  have htri : (⊤ : SimpleGraph (Fin 3)).triangleCount = 1 := by
    rw [(⊤ : SimpleGraph (Fin 3)).triangleCount_def, hcard]
  have htr : (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 3).trace = 6 := by
    rw [trace_adjMatrix_cube_eq_six_mul_card_cliqueFinset, hcard]
    norm_num
  let P : Measure (Fin 1 × Fin 3 → ℝ) :=
    Measure.pi fun _ : Fin 1 × Fin 3 ↦ TauCeti.Probability.rademacherMeasure
  let x : Fin 1 → Fin 3 → (Fin 1 × Fin 3 → ℝ) → ℝ := fun k i ω ↦ ω (k, i)
  have hindep : iIndepFun (fun p : Fin 1 × Fin 3 ↦ x p.1 p.2) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hx (k : Fin 1) (i : Fin 3) : HasLaw (x k i) TauCeti.Probability.rademacherMeasure P :=
    ⟨(measurable_pi_apply (k, i)).aemeasurable, (measurePreserving_eval _ (k, i)).map_eq⟩
  refine ⟨hcard, htri, htr, ?_, ?_⟩
  · rw [integral_classicalTriangleTraceEst_eq_trace_rademacher _ Nat.one_pos hindep hx, htr]
  · rw [integral_one_sixth_classicalTriangleTraceEst_eq_card_cliqueFinset _ Nat.one_pos hindep hx,
      hcard]
    norm_num

/-- The 4-vertex diamond graph, obtained from the complete graph on `Fin 4` by deleting `{0, 3}`. -/
def diamondGraphFinFour : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `diamondGraphFinFour`. -/
theorem diamondGraphFinFour_def (u v : Fin 4) :
    diamondGraphFinFour.Adj u v ↔ u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)) := by
  rfl

/-- Characterization of adjacency in `diamondGraphFinFour`. -/
@[simp, grind =]
theorem diamondGraphFinFour_adj (u v : Fin 4) :
    diamondGraphFinFour.Adj u v ↔ u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)) := by
  rfl

/-- Decidable adjacency instance for `diamondGraphFinFour`. -/
instance instDecidableRelDiamondGraphFinFourAdj : DecidableRel diamondGraphFinFour.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)))
    (diamondGraphFinFour_adj u v).symm

/-- Concrete witness on `diamondGraphFinFour`: two triangles (`{0, 1, 2}` and `{1, 2, 3}`),
`triangleCount = 2`, and `((adjMatrix ℝ) ^ 3).trace = 12`. -/
theorem diamondGraphFinFour_triangle_trace_witness :
    (diamondGraphFinFour.cliqueFinset 3).card = 2 ∧
      diamondGraphFinFour.triangleCount = 2 ∧
      ((diamondGraphFinFour.adjMatrix ℝ) ^ 3).trace = 12 := by
  have h01 : diamondGraphFinFour.Adj 0 1 := by simp
  have h02 : diamondGraphFinFour.Adj 0 2 := by simp
  have h12 : diamondGraphFinFour.Adj 1 2 := by simp
  have h13 : diamondGraphFinFour.Adj 1 3 := by simp
  have h23 : diamondGraphFinFour.Adj 2 3 := by simp
  have hclq : diamondGraphFinFour.cliqueFinset 3 =
      ({({0, 1, 2} : Finset (Fin 4)), {1, 2, 3}} : Finset (Finset (Fin 4))) := by
    ext s
    simp only [mem_cliqueFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · have hnot : ¬ ((0 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s) := fun ⟨h0, h3⟩ ↦
        (diamondGraphFinFour_adj 0 3).mp (hs.isClique h0 h3 (by decide)) |>.2
          (Or.inl ⟨rfl, rfl⟩)
      by_cases h0 : (0 : Fin 4) ∈ s
      · have h3 : (3 : Fin 4) ∉ s := fun h3 ↦ hnot ⟨h0, h3⟩
        have hsub : s ⊆ ({0, 1, 2} : Finset (Fin 4)) := fun x hx ↦ by
          fin_cases x <;> simp_all
        exact Or.inl (Finset.eq_of_subset_of_card_le hsub (by rw [hs.card_eq]; decide))
      · have hsub : s ⊆ ({1, 2, 3} : Finset (Fin 4)) := fun x hx ↦ by
          fin_cases x <;> simp_all
        exact Or.inr (Finset.eq_of_subset_of_card_le hsub (by rw [hs.card_eq]; decide))
    · rcases hs with rfl | rfl
      · exact is3Clique_triple_iff.mpr ⟨h01, h02, h12⟩
      · exact is3Clique_triple_iff.mpr ⟨h12, h13, h23⟩
  have hne : ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3} := by decide
  have hcard : (diamondGraphFinFour.cliqueFinset 3).card = 2 := by
    rw [hclq, Finset.card_pair hne]
  refine ⟨hcard, ?_, ?_⟩
  · rw [diamondGraphFinFour.triangleCount_def, hcard]
  · rw [trace_adjMatrix_cube_eq_six_mul_card_cliqueFinset diamondGraphFinFour, hcard]
    norm_num

/-- Concrete triangle-free witness on `pathGraph 3`: `(pathGraph 3).cliqueFinset 3 = ∅`,
`(pathGraph 3).triangleCount = 0`, and `((pathGraph 3).adjMatrix ℝ ^ 3).trace = 0`. -/
theorem pathGraph_fin_three_triangle_trace_witness :
    (pathGraph 3).cliqueFinset 3 = ∅ ∧
      (pathGraph 3).triangleCount = 0 ∧
      ((pathGraph 3).adjMatrix ℝ ^ 3).trace = 0 := by
  have hfree : (pathGraph 3).CliqueFree 3 := by
    intro s hs
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by rw [hs.card_eq]; rfl)
    have h02 : (pathGraph 3).Adj (0 : Fin 3) (2 : Fin 3) :=
      hs.isClique (by simp [huniv]) (by simp [huniv]) (by decide)
    exact absurd h02 (by simp [pathGraph_adj])
  have hzero : (pathGraph 3).triangleCount = 0 :=
    ((pathGraph 3).triangleCount_eq_zero_iff).mpr hfree
  have hcard : ((pathGraph 3).cliqueFinset 3).card = 0 := by
    rwa [← (pathGraph 3).triangleCount_def]
  refine ⟨Finset.card_eq_zero.mp hcard, hzero, ?_⟩
  rw [(pathGraph 3).trace_adjMatrix_cube_eq_six_mul_triangleCount, hzero]
  norm_num

end Witnesses

end Papers.arxiv_2606_22629
