module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kennerberg, "An Extremal
   Reconstruction Principle under Covariance Domination", arXiv:2602.03330v2,
   https://arxiv.org/abs/2602.03330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Papers.arxiv_2602_03330.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Envelope Extremal Minimization, Normal Equations, and Coordinate Realizations

This module formalizes extremal cost minimization for linear representation systems under
covariance domination (`arXiv:2602.03330v2`) under standard Lean axioms:

1. **Evaluation operator, Banach-dual normal operators, and Fréchet derivative** (`evalAuxOp`,
   `normalOpDual`, `crossDual`, `hasFDerivAt_costFunctional`).
2. **Normal-equation optimality and affine minimizer structure** (`IsCostMinimizer`,
   `IsEnvelopeCostMinimizer`, `isCostMinimizer_iff_normalEq`,
   `isEnvelopeCostMinimizer_iff_normalEq`, `setOf_isCostMinimizer_eq_add_ker`,
   `ker_normalOpDual_eq_ker_evalAuxOp`, `unique_isCostMinimizer_iff`).
3. **Quadratic decomposition and $\ell^2$ coordinate operators** (`constTerm`, `linearForm`,
   `quadForm`, `costFunctional_eq_quad_decomp`, `coordRHS`, `coordCovOp`, `coordRHS_apply`,
   `inner_coordCovOp_single`).
4. **Coercive and degenerate Moore–Penrose minimizers and infinite-dimensional witnesses**
   (`existsUnique_minimizer_of_coercive`, `coordCovEquiv`, `coord_minimizer_of_coercive`,
   `existsUnique_minNorm_minimizer_of_mem_range`, `coord_minNorm_minimizer_of_mem_range`,
   `coord_minNorm_minimizer_eq_moorePenrose`, `exists_coercive_minimizer_witness_infiniteDim`,
   `exists_degenerate_minimizer_witness_infiniteDim`,
   `exists_counterexample_nonclosed_range_minimizer`).

## Source correspondence

* `SIMA__11_.tex` (`arXiv:2602.03330v2`): Section 3 (Theorem 3.1 `minim`, Corollary 3.2
  `cor:coord-min`).
-/

public section
noncomputable section

namespace Papers.arxiv_2602_03330

open Filter MeasureTheory Topology TopologicalSpace
open TauCeti (HilbertSchmidtOp)
open InnerProductSpace.StrongDual (hilbertBasis inner_hilbertBasis)
open scoped ENNReal InnerProduct InnerProductSpace InnerProductSpace.StrongDual lp

/-! ### Part 1: Evaluation operator, Banach-dual normal operators, and Fréchet derivative -/
section EvaluationAndDerivative
variable {Ω Ho H V₂ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {d : ℕ}
  (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d)

/-- Bounded linear evaluation operator $\Gamma : \mathcal{HS}(\mathsf{H}^*, \mathbb{H}_o) \to_L
L^2(\Omega; \mathbb{H}_o)$ mapping $T \mapsto T(X^A)$. -/
def evalAuxOp : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho →L[ℝ] Lp Ho 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.toContinuousLinearMap.compLp (auxOut μ sys A ξ)
      map_add' := fun T₁ T₂ ↦ DFunLike.congr_fun (ContinuousLinearMap.add_compLpL (p := 2) (μ := μ)
        T₁.toContinuousLinearMap T₂.toContinuousLinearMap) (auxOut μ sys A ξ)
      map_smul' := fun c T ↦ DFunLike.congr_fun (ContinuousLinearMap.smul_compLpL (p := 2) (μ := μ)
        c T.toContinuousLinearMap) (auxOut μ sys A ξ) }
    ‖auxOut μ sys A ξ‖ (fun T ↦ (ContinuousLinearMap.norm_compLp_le _ _).trans <|
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_hilbertSchmidtNorm T)
        (norm_nonneg _)).trans_eq (mul_comm _ _))
theorem evalAuxOp_def : (evalAuxOp μ sys A ξ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho → Lp Ho 2 μ) =
    fun T ↦ T.toContinuousLinearMap.compLp (auxOut μ sys A ξ) := by rfl
@[simp] theorem evalAuxOp_apply (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    evalAuxOp μ sys A ξ T = T.toContinuousLinearMap.compLp (auxOut μ sys A ξ) := by rfl
theorem evalAuxOp_ae (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    ∀ᵐ ω ∂μ, evalAuxOp μ sys A ξ T ω = T.toContinuousLinearMap (auxOut μ sys A ξ ω) := by
  rw [evalAuxOp_apply]; exact T.toContinuousLinearMap.coeFn_compLp (auxOut μ sys A ξ)
theorem norm_evalAuxOp_le : ‖evalAuxOp μ sys A ξ‖ ≤ ‖auxOut μ sys A ξ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
theorem residualOut_eq_targetOut_sub_evalAuxOp (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    residualOut μ sys A ξ T = targetOut μ sys A ξ - evalAuxOp μ sys A ξ T := by
  rw [residualOut_def, evalAuxOp_apply]
/-- Norm-squared representation $R_A(T) = \|\Gamma T - Y^A\|_{L^2(\Omega; \mathbb{H}_o)}^2$. -/
theorem costFunctional_eq_norm_evalAuxOp_sub (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    costFunctional μ sys A ξ T = ‖evalAuxOp μ sys A ξ T - targetOut μ sys A ξ‖ ^ 2 := by
  rw [costFunctional_def, residualOut_eq_targetOut_sub_evalAuxOp, norm_sub_rev]

/-- Banach-adjoint normal operator $C_{XX} = \Gamma^* \mathcal{R}_{\mathcal{H}} \Gamma$. -/
def normalOpDual : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho →L[ℝ]
    StrongDual ℝ (HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :=
  ((ContinuousLinearMap.compL ℝ (HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) (Lp Ho 2 μ) ℝ).flip
    (evalAuxOp μ sys A ξ)).comp ((innerSL ℝ).comp (evalAuxOp μ sys A ξ))
theorem normalOpDual_def (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    normalOpDual μ sys A ξ T = (innerSL ℝ (evalAuxOp μ sys A ξ T)).comp (evalAuxOp μ sys A ξ) := by
  rfl
@[simp] theorem normalOpDual_apply (T h : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    normalOpDual μ sys A ξ T h = ⟪evalAuxOp μ sys A ξ T, evalAuxOp μ sys A ξ h⟫_ℝ := by rfl

/-- Banach-adjoint cross-covariance functional $C_{XY} = \Gamma^* \mathcal{R}_{\mathcal{H}} Y^A$. -/
def crossDual : StrongDual ℝ (HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :=
  (innerSL ℝ (targetOut μ sys A ξ)).comp (evalAuxOp μ sys A ξ)
theorem crossDual_def :
    crossDual μ sys A ξ = (innerSL ℝ (targetOut μ sys A ξ)).comp (evalAuxOp μ sys A ξ) := by rfl
@[simp] theorem crossDual_apply (h : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    crossDual μ sys A ξ h = ⟪targetOut μ sys A ξ, evalAuxOp μ sys A ξ h⟫_ℝ := by rfl

/-- Fréchet derivative of the quadratic cost functional: $D R_A(T) = 2 (C_{XX} T - C_{XY})$. -/
theorem hasFDerivAt_costFunctional (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    HasFDerivAt (costFunctional μ sys A ξ)
      ((2 : ℝ) • (normalOpDual μ sys A ξ T - crossDual μ sys A ξ)) T := by
  rw [funext (costFunctional_eq_norm_evalAuxOp_sub μ sys A ξ)]
  have hsq := (((evalAuxOp μ sys A ξ).hasFDerivAt (x := T)).sub_const (targetOut μ sys A ξ)).norm_sq
  have hderiv_eq : (2 : ℕ) • (innerSL ℝ (evalAuxOp μ sys A ξ T - targetOut μ sys A ξ)).comp
        (evalAuxOp μ sys A ξ) = (2 : ℝ) • (normalOpDual μ sys A ξ T - crossDual μ sys A ξ) := by
    ext h; change (2 : ℕ) • ⟪evalAuxOp μ sys A ξ T - targetOut μ sys A ξ, evalAuxOp μ sys A ξ h⟫_ℝ =
      (2 : ℝ) * (⟪evalAuxOp μ sys A ξ T, evalAuxOp μ sys A ξ h⟫_ℝ -
        ⟪targetOut μ sys A ξ, evalAuxOp μ sys A ξ h⟫_ℝ)
    rw [inner_sub_left, nsmul_eq_mul, Nat.cast_ofNat]
  rwa [hderiv_eq] at hsq

theorem costFunctional_add_sub (T h : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    costFunctional μ sys A ξ (T + h) - costFunctional μ sys A ξ T =
      2 * (normalOpDual μ sys A ξ T - crossDual μ sys A ξ) h + ‖evalAuxOp μ sys A ξ h‖ ^ 2 := by
  rw [costFunctional_eq_norm_evalAuxOp_sub, costFunctional_eq_norm_evalAuxOp_sub, map_add,
    show evalAuxOp μ sys A ξ T + evalAuxOp μ sys A ξ h - targetOut μ sys A ξ =
      (evalAuxOp μ sys A ξ T - targetOut μ sys A ξ) + evalAuxOp μ sys A ξ h by abel,
    norm_add_sq_real]
  change _ = 2 * (⟪evalAuxOp μ sys A ξ T, evalAuxOp μ sys A ξ h⟫_ℝ -
      ⟪targetOut μ sys A ξ, evalAuxOp μ sys A ξ h⟫_ℝ) + ‖evalAuxOp μ sys A ξ h‖ ^ 2
  rw [← inner_sub_left]; ring

end EvaluationAndDerivative

/-! ### Part 2: Normal-equation optimality and affine minimizer structure -/

section OptimalityAndStructure

private lemma countable_of_orthonormal_real {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SeparableSpace E] {v : ι → E} (hv : Orthonormal ℝ v) :
    Countable ι := by
  have hdisj : Pairwise fun i j : ι ↦
      Disjoint (Metric.ball (v i) (1 / 2)) (Metric.ball (v j) (1 / 2)) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_left]; intro x hxi hxj; rw [Metric.mem_ball] at hxi hxj
    have hpyth := norm_sub_sq_real (v i) (v j)
    rw [hv.norm_eq_one i, hv.norm_eq_one j, hv.inner_eq_zero hij, ← dist_eq_norm] at hpyth
    have htri := dist_triangle (v i) x (v j); rw [dist_comm (v i) x] at htri
    nlinarith [dist_nonneg (x := v i) (y := v j)]
  exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.2 (by norm_num))

private lemma sSup_costFunctional_stabilitySet_eq {Ω Ho H V₂ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
    [SeparableSpace Ho] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {d : ℕ} (sys : RepresentationSystem Ho H V₂ d)
    {𝒜 : Set (SourceSpace Ω Ho μ d)} {A : SourceSpace Ω Ho μ d}
    {covξ : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho)}
    {ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d}
    (hA : A ∈ closure (stabilitySet μ A 𝒜)) (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ)
    (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A 𝒜) =
      costFunctional μ sys A (ξ A) T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ Ho
  have : Countable w := countable_of_orthonormal_real b.orthonormal
  let L := sys.residualMap T
  let cξ : ℝ := ∑' k : w, ⟪(ContinuousLinearMap.adjoint L) (b k),
    covξ ((ContinuousLinearMap.adjoint L) (b k))⟫_ℝ
  have hcost_eq : ∀ {U : SourceSpace Ω Ho μ d}, U ∈ closure 𝒜 →
      costFunctional μ sys U (ξ U) T = ‖L.compLp U‖ ^ 2 + cξ := fun {U} hU ↦ by
    obtain ⟨hcov, hcross⟩ := (isAdmissibleBaseline_iff μ).1 hξ U hU
    rw [costFunctional_def, residualOut_eq_compLp_residualMap, norm_add_sq_real]
    have hinner : ⟪L.compLp U, L.compLp (ξ U)⟫_ℝ = 0 := by
      rw [L2.inner_def]
      have hae : (∫ ω, ⟪(L.compLp U) ω, (L.compLp (ξ U)) ω⟫_ℝ ∂μ) =
          ∫ ω, ⟪L (U ω), L (ξ U ω)⟫_ℝ ∂μ := integral_congr_ae (by
        filter_upwards [L.coeFn_compLp U, L.coeFn_compLp (ξ U)] with ω h1 h2; rw [h1, h2])
      rw [hae, (MeasureTheory.integral_inner_compLp_eq_tsum μ b L U (ξ U)).2, hcross]; simp
    have hbase : ‖L.compLp (ξ U)‖ ^ 2 = cξ := by
      rw [MeasureTheory.norm_sq_compLp_eq_tsum μ b L (ξ U), hcov]
    change ‖L.compLp U‖ ^ 2 + 2 * ⟪L.compLp U, L.compLp (ξ U)⟫_ℝ + ‖L.compLp (ξ U)‖ ^ 2 = _
    rw [hinner, hbase]; ring
  have hA_cl : A ∈ closure 𝒜 := closure_mono (stabilitySet_subset μ A 𝒜) hA
  have hstab_cl : stabilitySet μ A 𝒜 ⊆ closure 𝒜 := (stabilitySet_subset μ A 𝒜).trans subset_closure
  have hub : ∀ A' ∈ stabilitySet μ A 𝒜,
      costFunctional μ sys A' (ξ A') T ≤ costFunctional μ sys A (ξ A) T := fun A' hA' ↦ by
    rw [hcost_eq (hstab_cl hA'), hcost_eq hA_cl]
    have hle := (MeasureTheory.summable_inner_compLp μ b L A').tsum_le_tsum
      (fun k ↦ ((mem_stabilitySet_iff μ).1 hA').2 ((ContinuousLinearMap.adjoint L) (b k)))
      (MeasureTheory.summable_inner_compLp μ b L A)
    rw [← MeasureTheory.norm_sq_compLp_eq_tsum μ b L A',
      ← MeasureTheory.norm_sq_compLp_eq_tsum μ b L A] at hle; linarith
  have hsup_le : sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A 𝒜) ≤
      costFunctional μ sys A (ξ A) T := csSup_le ((closure_nonempty_iff.mp ⟨A, hA⟩).image _)
    (by rintro _ ⟨A', hA', rfl⟩; exact hub A' hA')
  have hbdd : BddAbove ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A 𝒜) :=
    ⟨costFunctional μ sys A (ξ A) T, by rintro _ ⟨A', hA', rfl⟩; exact hub A' hA'⟩
  let Llp : SourceSpace Ω Ho μ d →L[ℝ] Lp Ho 2 μ := L.compLpL 2 μ
  let M : ℝ := sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A 𝒜)
  have hsub : stabilitySet μ A 𝒜 ⊆ {U : SourceSpace Ω Ho μ d | ‖Llp U‖ ^ 2 + cξ ≤ M} :=
    fun A' hA' ↦ (hcost_eq (hstab_cl hA')).symm.trans_le (le_csSup hbdd ⟨A', hA', rfl⟩)
  exact le_antisymm hsup_le ((hcost_eq hA_cl).trans_le <| closure_minimal hsub
    (isClosed_le ((Llp.continuous.norm.pow 2).add continuous_const) continuous_const) hA)

variable {Ω Ho H V₂ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {d : ℕ}

/-- Global minimizer predicate for the single-source reconstruction cost $R_A$. -/
def IsCostMinimizer (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d)
    (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) : Prop :=
  ∀ T, costFunctional μ sys A ξ T₀ ≤ costFunctional μ sys A ξ T
theorem isCostMinimizer_def (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d)
    (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) : IsCostMinimizer μ sys A ξ T₀ =
      (∀ T, costFunctional μ sys A ξ T₀ ≤ costFunctional μ sys A ξ T) := by rfl
@[simp, grind =] theorem isCostMinimizer_iff {sys : RepresentationSystem Ho H V₂ d}
    {A ξ : SourceSpace Ω Ho μ d} {T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho} :
    IsCostMinimizer μ sys A ξ T₀ ↔ ∀ T, costFunctional μ sys A ξ T₀ ≤ costFunctional μ sys A ξ T :=
  by rfl

/-- Global minimizer predicate for the worst-case envelope cost. -/
def IsEnvelopeCostMinimizer (sys : RepresentationSystem Ho H V₂ d)
    (𝒜 : Set (SourceSpace Ω Ho μ d)) (A : SourceSpace Ω Ho μ d)
    (ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d)
    (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) : Prop :=
  ∀ T, sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T₀) '' stabilitySet μ A 𝒜) ≤
    sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A 𝒜)
theorem isEnvelopeCostMinimizer_def (sys : RepresentationSystem Ho H V₂ d)
    (𝒜 : Set (SourceSpace Ω Ho μ d)) (A : SourceSpace Ω Ho μ d)
    (ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d)
    (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) : IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T₀ =
      (∀ T, sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T₀) '' stabilitySet μ A 𝒜) ≤
        sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A 𝒜)) := by rfl
@[simp, grind =] theorem isEnvelopeCostMinimizer_iff {sys : RepresentationSystem Ho H V₂ d}
    {𝒜 : Set (SourceSpace Ω Ho μ d)} {A : SourceSpace Ω Ho μ d}
    {ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d}
    {T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho} : IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T₀ ↔
      ∀ T, sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T₀) '' stabilitySet μ A 𝒜) ≤
        sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A 𝒜) := by rfl

variable (sys : RepresentationSystem Ho H V₂ d)

/-- First-order normal-equation characterization: $T_0$ minimizes $R_A$ iff $C_{XX} T_0 = C_{XY}$.
-/
theorem isCostMinimizer_iff_normalEq (A ξ : SourceSpace Ω Ho μ d)
    (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    IsCostMinimizer μ sys A ξ T₀ ↔ normalOpDual μ sys A ξ T₀ = crossDual μ sys A ξ := by
  refine ⟨fun hmin ↦ ?_, fun hnorm ↦ ?_⟩
  · have hloc : IsLocalMin (costFunctional μ sys A ξ) T₀ :=
      Filter.Eventually.of_forall ((isCostMinimizer_iff μ).1 hmin)
    have hzero := hloc.hasFDerivAt_eq_zero (hasFDerivAt_costFunctional μ sys A ξ T₀)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left two_ne_zero)
  · rw [isCostMinimizer_iff]; intro T; have hinc := costFunctional_add_sub μ sys A ξ T₀ (T - T₀)
    rw [add_sub_cancel, hnorm, sub_self, zero_apply, mul_zero, zero_add] at hinc
    linarith [sq_nonneg ‖evalAuxOp μ sys A ξ (T - T₀)‖]
theorem exists_isCostMinimizer_iff_mem_range (A ξ : SourceSpace Ω Ho μ d) :
    (∃ T₀, IsCostMinimizer μ sys A ξ T₀) ↔
      crossDual μ sys A ξ ∈ Set.range (normalOpDual μ sys A ξ) := by
  simp_rw [isCostMinimizer_iff_normalEq, Set.mem_range]
/-- Affine structure of cost minimizers: $\{T \mid \text{minimizer}\} = T_0 + \ker(C_{XX})$. -/
theorem setOf_isCostMinimizer_eq_add_ker (A ξ : SourceSpace Ω Ho μ d)
    {T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho}
    (hT₀ : normalOpDual μ sys A ξ T₀ = crossDual μ sys A ξ) :
    {T | IsCostMinimizer μ sys A ξ T} = (T₀ + ·) ''
      ((normalOpDual μ sys A ξ).ker : Set (HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho)) := by
  ext T; simp only [Set.mem_ofPred, isCostMinimizer_iff_normalEq, Set.mem_image, SetLike.mem_coe,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  exact ⟨fun hT ↦ ⟨T - T₀, by rw [map_sub, hT, hT₀, sub_self], add_sub_cancel T₀ T⟩,
    by rintro ⟨K, hK, rfl⟩; rw [map_add, hT₀, hK, add_zero]⟩
/-- Kernel coincidence $\ker(C_{XX}) = \ker(\Gamma)$. -/
theorem ker_normalOpDual_eq_ker_evalAuxOp (A ξ : SourceSpace Ω Ho μ d) :
    (normalOpDual μ sys A ξ).ker = (evalAuxOp μ sys A ξ).ker := by
  ext T; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hT ↦ by simpa using congr_arg (fun f ↦ f T) hT, fun hT ↦ ?_⟩
  ext h; rw [normalOpDual_apply, hT, inner_zero_left, zero_apply]
theorem ker_evalAuxOp_eq_bot_iff_injective_normalOpDual (A ξ : SourceSpace Ω Ho μ d) :
    (evalAuxOp μ sys A ξ).ker = ⊥ ↔ Function.Injective (normalOpDual μ sys A ξ) := by
  rw [← ker_normalOpDual_eq_ker_evalAuxOp, LinearMap.ker_eq_bot]; rfl
/-- Uniqueness characterization of a cost minimizer $T_0$ via $\ker(\Gamma) = \{0\}$. -/
theorem unique_isCostMinimizer_iff (A ξ : SourceSpace Ω Ho μ d)
    {T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho}
    (hT₀ : normalOpDual μ sys A ξ T₀ = crossDual μ sys A ξ) :
    (∀ T, IsCostMinimizer μ sys A ξ T → T = T₀) ↔ (evalAuxOp μ sys A ξ).ker = ⊥ := by
  rw [← ker_normalOpDual_eq_ker_evalAuxOp, Submodule.eq_bot_iff]
  simp_rw [isCostMinimizer_iff_normalEq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  exact ⟨fun huniq K hK ↦ add_eq_left.mp (huniq (T₀ + K) (by rw [map_add, hT₀, hK, add_zero])),
    fun hker T hT ↦ sub_eq_zero.mp (hker (T - T₀) (by rw [map_sub, hT, hT₀, sub_self]))⟩
theorem unique_isCostMinimizer_iff_injective (A ξ : SourceSpace Ω Ho μ d)
    {T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho}
    (hT₀ : normalOpDual μ sys A ξ T₀ = crossDual μ sys A ξ) :
    (∀ T, IsCostMinimizer μ sys A ξ T → T = T₀) ↔ Function.Injective (normalOpDual μ sys A ξ) :=
  (unique_isCostMinimizer_iff μ sys A ξ hT₀).trans
    (ker_evalAuxOp_eq_bot_iff_injective_normalOpDual μ sys A ξ)

section EnvelopeOptimality
variable [SeparableSpace Ho] {𝒜 : Set (SourceSpace Ω Ho μ d)} {A : SourceSpace Ω Ho μ d}
  {covξ : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho)}
  {ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d}
theorem isEnvelopeCostMinimizer_iff_isCostMinimizer
    (hA : A ∈ closure (stabilitySet μ A 𝒜)) (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ)
    (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T₀ ↔ IsCostMinimizer μ sys A (ξ A) T₀ := by
  rw [isEnvelopeCostMinimizer_iff, isCostMinimizer_iff]; refine forall_congr' fun T ↦ ?_
  rw [sSup_costFunctional_stabilitySet_eq μ sys hA hξ T₀,
    sSup_costFunctional_stabilitySet_eq μ sys hA hξ T]
/-- First-order normal-equation characterization for worst-case envelope cost minimizers. -/
theorem isEnvelopeCostMinimizer_iff_normalEq
    (hA : A ∈ closure (stabilitySet μ A 𝒜)) (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ)
    (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T₀ ↔
      normalOpDual μ sys A (ξ A) T₀ = crossDual μ sys A (ξ A) :=
  (isEnvelopeCostMinimizer_iff_isCostMinimizer μ sys hA hξ T₀).trans
    (isCostMinimizer_iff_normalEq μ sys A (ξ A) T₀)
theorem exists_isEnvelopeCostMinimizer_iff_mem_range
    (hA : A ∈ closure (stabilitySet μ A 𝒜)) (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ) :
    (∃ T₀, IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T₀) ↔
      crossDual μ sys A (ξ A) ∈ Set.range (normalOpDual μ sys A (ξ A)) := by
  simp_rw [isEnvelopeCostMinimizer_iff_normalEq μ sys hA hξ, Set.mem_range]
theorem setOf_isEnvelopeCostMinimizer_eq_add_ker
    (hA : A ∈ closure (stabilitySet μ A 𝒜)) (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ)
    {T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho}
    (hT₀ : normalOpDual μ sys A (ξ A) T₀ = crossDual μ sys A (ξ A)) :
    {T | IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T} = (T₀ + ·) ''
      ((normalOpDual μ sys A (ξ A)).ker : Set (HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho)) := by
  rw [show {T | IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T} = {T | IsCostMinimizer μ sys A (ξ A) T}
    from Set.ext fun T ↦ isEnvelopeCostMinimizer_iff_isCostMinimizer μ sys hA hξ T,
    setOf_isCostMinimizer_eq_add_ker μ sys A (ξ A) hT₀]
theorem unique_isEnvelopeCostMinimizer_iff
    (hA : A ∈ closure (stabilitySet μ A 𝒜)) (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ)
    {T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho}
    (hT₀ : normalOpDual μ sys A (ξ A) T₀ = crossDual μ sys A (ξ A)) :
    ((∀ T, IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T → T = T₀) ↔
        (evalAuxOp μ sys A (ξ A)).ker = ⊥) ∧
      ((∀ T, IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T → T = T₀) ↔
        Function.Injective (normalOpDual μ sys A (ξ A))) := by
  have hcongr : (∀ T, IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T → T = T₀) ↔
      (∀ T, IsCostMinimizer μ sys A (ξ A) T → T = T₀) :=
    forall_congr' fun T ↦ imp_congr_left (isEnvelopeCostMinimizer_iff_isCostMinimizer μ sys hA hξ T)
  exact ⟨hcongr.trans (unique_isCostMinimizer_iff μ sys A (ξ A) hT₀),
    hcongr.trans (unique_isCostMinimizer_iff_injective μ sys A (ξ A) hT₀)⟩
end EnvelopeOptimality
end OptimalityAndStructure

/-! ### Part 3: Quadratic decomposition and $\ell^2$-coordinate operators -/
section QuadraticAndCoordinates
variable {Ω Ho H V₂ ιo ιH : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {d : ℕ}
  (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d)

/-- Constant term $C_A = \int_\Omega \|Y^A\|_{\mathbb{H}_o}^2 \, d\mu$ in the expansion of $R_A$. -/
def constTerm : ℝ := ‖targetOut μ sys A ξ‖ ^ 2
theorem constTerm_def : constTerm μ sys A ξ = ‖targetOut μ sys A ξ‖ ^ 2 := by rfl
theorem constTerm_eq_integral : constTerm μ sys A ξ = ∫ ω, ‖targetOut μ sys A ξ ω‖ ^ 2 ∂μ := by
  rw [constTerm_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq _)
/-- Continuous linear form $\mathcal{L}_A : V_1 \to_L \mathbb{R}$. -/
def linearForm : StrongDual ℝ (HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) := crossDual μ sys A ξ
theorem linearForm_def : linearForm μ sys A ξ = crossDual μ sys A ξ := by rfl
@[simp] theorem linearForm_apply (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    linearForm μ sys A ξ T = ⟪targetOut μ sys A ξ, evalAuxOp μ sys A ξ T⟫_ℝ := by rfl
theorem linearForm_eq_integral (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    linearForm μ sys A ξ T =
      ∫ ω, ⟪targetOut μ sys A ξ ω, T.toContinuousLinearMap (auxOut μ sys A ξ ω)⟫_ℝ ∂μ := by
  rw [linearForm_apply, L2.inner_def]
  exact integral_congr_ae ((evalAuxOp_ae μ sys A ξ T).mono fun ω hω ↦ by dsimp only; rw [hω])
/-- Continuous symmetric positive semidefinite bilinear form $\mathcal{Q}_A$. -/
def quadForm :
    HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho →L[ℝ] HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho →L[ℝ] ℝ :=
  normalOpDual μ sys A ξ
theorem quadForm_def : quadForm μ sys A ξ = normalOpDual μ sys A ξ := by rfl
@[simp] theorem quadForm_apply (T₁ T₂ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    quadForm μ sys A ξ T₁ T₂ = ⟪evalAuxOp μ sys A ξ T₁, evalAuxOp μ sys A ξ T₂⟫_ℝ := by rfl
theorem quadForm_eq_integral (T₁ T₂ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    quadForm μ sys A ξ T₁ T₂ = ∫ ω, ⟪T₁.toContinuousLinearMap (auxOut μ sys A ξ ω),
      T₂.toContinuousLinearMap (auxOut μ sys A ξ ω)⟫_ℝ ∂μ := by
  rw [quadForm_apply, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [evalAuxOp_ae μ sys A ξ T₁, evalAuxOp_ae μ sys A ξ T₂] with ω h1 h2; rw [h1, h2]
theorem quadForm_symm (T₁ T₂ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    quadForm μ sys A ξ T₁ T₂ = quadForm μ sys A ξ T₂ T₁ := by
  rw [quadForm_apply, quadForm_apply, real_inner_comm]
theorem quadForm_self_eq_norm_sq (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    quadForm μ sys A ξ T T = ‖evalAuxOp μ sys A ξ T‖ ^ 2 := by
  rw [quadForm_apply, real_inner_self_eq_norm_sq]
theorem quadForm_self_nonneg (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    0 ≤ quadForm μ sys A ξ T T := by rw [quadForm_self_eq_norm_sq]; exact sq_nonneg _
/-- Quadratic decomposition $R_A(T) = C_A - 2 \mathcal{L}_A(T) + \mathcal{Q}_A(T, T)$. -/
theorem costFunctional_eq_quad_decomp (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    costFunctional μ sys A ξ T =
      constTerm μ sys A ξ - 2 * linearForm μ sys A ξ T + quadForm μ sys A ξ T T := by
  rw [costFunctional_def, residualOut_eq_targetOut_sub_evalAuxOp, norm_sub_sq_real,
    constTerm_def, linearForm_apply, quadForm_self_eq_norm_sq]

variable (bHo : HilbertBasis ιo ℝ Ho) (bH : HilbertBasis ιH ℝ H)
/-- Coordinate right-hand side vector $b \in \ell^2(\iota_o \times \iota_H, \mathbb{R})$. -/
def coordRHS : ℓ²(ιo × ιH, ℝ) :=
  (ContinuousLinearMap.adjoint ((evalAuxOp μ sys A ξ).comp
    (HilbertSchmidtOp.matrixEquiv (hilbertBasis bH)
      bHo).symm.toLinearIsometry.toContinuousLinearMap)) (targetOut μ sys A ξ)
theorem coordRHS_def : coordRHS μ sys A ξ bHo bH =
    (ContinuousLinearMap.adjoint ((evalAuxOp μ sys A ξ).comp
      (HilbertSchmidtOp.matrixEquiv (hilbertBasis bH)
        bHo).symm.toLinearIsometry.toContinuousLinearMap)) (targetOut μ sys A ξ) := by rfl
/-- Coordinate covariance operator $\Sigma : \ell^2(\iota_o \times \iota_H, \mathbb{R}) \to_L
\ell^2(\iota_o \times \iota_H, \mathbb{R})$. -/
def coordCovOp : ℓ²(ιo × ιH, ℝ) →L[ℝ] ℓ²(ιo × ιH, ℝ) :=
  let Γc := (evalAuxOp μ sys A ξ).comp
    (HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo).symm.toLinearIsometry.toContinuousLinearMap
  (ContinuousLinearMap.adjoint Γc).comp Γc
theorem coordCovOp_def : coordCovOp μ sys A ξ bHo bH =
    (ContinuousLinearMap.adjoint ((evalAuxOp μ sys A ξ).comp
      (HilbertSchmidtOp.matrixEquiv (hilbertBasis bH)
        bHo).symm.toLinearIsometry.toContinuousLinearMap)).comp
      ((evalAuxOp μ sys A ξ).comp (HilbertSchmidtOp.matrixEquiv (hilbertBasis bH)
        bHo).symm.toLinearIsometry.toContinuousLinearMap) := by rfl
private lemma matrixEquiv_symm_single_apply [DecidableEq (ιo × ιH)] (k : ιo) (ℓ : ιH)
    (x : StrongDual ℝ H) :
    ((HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo).symm
      (lp.single 2 (k, ℓ) (1 : ℝ))).toContinuousLinearMap x = (x (bH ℓ)) • bHo k := by
  let Φ := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
  let e : ℓ²(ιo × ιH, ℝ) := lp.single 2 (k, ℓ) (1 : ℝ)
  refine (HilbertSchmidtOp.hasSum_matrixEquiv_apply (hilbertBasis bH) bHo (Φ.symm e) x).unique ?_
  refine (hasSum_ite_eq (k, ℓ) ((x (bH ℓ)) • bHo k)).congr_fun fun p ↦ ?_
  have hp : Φ (Φ.symm e) p = e p := congr_arg (fun w : ℓ²(ιo × ιH, ℝ) ↦ w p) (Φ.apply_symm_apply e)
  rw [hp, lp.single_apply, Pi.single_apply, inner_hilbertBasis]
  split_ifs with heq
  · rcases heq with ⟨rfl, rfl⟩; simp
  · simp
theorem linearForm_eq_inner_coordRHS (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    linearForm μ sys A ξ T =
      ⟪HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T, coordRHS μ sys A ξ bHo bH⟫_ℝ := by
  let Φ := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
  rw [coordRHS_def, ContinuousLinearMap.adjoint_inner_right]
  change linearForm μ sys A ξ T = ⟪evalAuxOp μ sys A ξ (Φ.symm (Φ T)), targetOut μ sys A ξ⟫_ℝ
  rw [Φ.symm_apply_apply, real_inner_comm, linearForm_apply]
/-- Explicit entry formula $b_{k, \ell} = \int_\Omega \langle Y^A(\omega), \phi_k \rangle
\langle \psi_\ell, X^A(\omega) \rangle \, d\mu(\omega)$. -/
theorem coordRHS_apply (k : ιo) (ℓ : ιH) : coordRHS μ sys A ξ bHo bH (k, ℓ) =
    ∫ ω, ⟪targetOut μ sys A ξ ω, bHo k⟫_ℝ * (auxOut μ sys A ξ ω (bH ℓ)) ∂μ := by
  classical
  let Φ := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
  have hlin := linearForm_eq_inner_coordRHS μ sys A ξ bHo bH (Φ.symm (lp.single 2 (k, ℓ) (1 : ℝ)))
  rw [Φ.apply_symm_apply, lp.inner_single_left,
    show ⟪(1 : ℝ), coordRHS μ sys A ξ bHo bH (k, ℓ)⟫_ℝ = coordRHS μ sys A ξ bHo bH (k, ℓ) by simp]
    at hlin
  rw [← hlin, linearForm_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only
  rw [matrixEquiv_symm_single_apply bHo bH k ℓ (auxOut μ sys A ξ ω), inner_smul_right, mul_comm]
theorem quadForm_eq_inner_coordCovOp (T₁ T₂ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    quadForm μ sys A ξ T₁ T₂ = ⟪HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T₁,
      coordCovOp μ sys A ξ bHo bH (HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T₂)⟫_ℝ := by
  let Φ := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
  rw [coordCovOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change quadForm μ sys A ξ T₁ T₂ =
    ⟪evalAuxOp μ sys A ξ (Φ.symm (Φ T₁)), evalAuxOp μ sys A ξ (Φ.symm (Φ T₂))⟫_ℝ
  rw [Φ.symm_apply_apply, Φ.symm_apply_apply, quadForm_apply]
theorem isSelfAdjoint_coordCovOp : IsSelfAdjoint (coordCovOp μ sys A ξ bHo bH) := by
  change ContinuousLinearMap.adjoint (coordCovOp μ sys A ξ bHo bH) = coordCovOp μ sys A ξ bHo bH
  rw [coordCovOp_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
theorem coordCovOp_self_nonneg (v : ℓ²(ιo × ιH, ℝ)) : 0 ≤ ⟪v, coordCovOp μ sys A ξ bHo bH v⟫_ℝ := by
  rw [coordCovOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]; exact sq_nonneg _
/-- Explicit matrix entry formula $\Sigma^{(k, \ell)\,(k', \ell')} = \delta_{k, k'} \int_\Omega
\langle \psi_\ell, X^A(\omega) \rangle \langle \psi_{\ell'}, X^A(\omega) \rangle \, d\mu(\omega)$.
-/
theorem inner_coordCovOp_single [DecidableEq ιo] [DecidableEq ιH] (k k' : ιo) (ℓ ℓ' : ιH) :
    ⟪lp.single 2 (k, ℓ) (1 : ℝ), coordCovOp μ sys A ξ bHo bH (lp.single 2 (k', ℓ') (1 : ℝ))⟫_ℝ =
      if k = k' then ∫ ω, (auxOut μ sys A ξ ω (bH ℓ)) * (auxOut μ sys A ξ ω (bH ℓ')) ∂μ
      else 0 := by
  let Φ := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
  let e₁ : ℓ²(ιo × ιH, ℝ) := lp.single 2 (k, ℓ) (1 : ℝ)
  let e₂ : ℓ²(ιo × ιH, ℝ) := lp.single 2 (k', ℓ') (1 : ℝ)
  have hquad := quadForm_eq_inner_coordCovOp μ sys A ξ bHo bH (Φ.symm e₁) (Φ.symm e₂)
  rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at hquad
  change ⟪e₁, coordCovOp μ sys A ξ bHo bH e₂⟫_ℝ = _; rw [← hquad, quadForm_eq_integral]
  have hint : (∫ ω, ⟪(Φ.symm e₁).toContinuousLinearMap (auxOut μ sys A ξ ω),
        (Φ.symm e₂).toContinuousLinearMap (auxOut μ sys A ξ ω)⟫_ℝ ∂μ) =
      ∫ ω, ((auxOut μ sys A ξ ω (bH ℓ)) * (auxOut μ sys A ξ ω (bH ℓ'))) * ⟪bHo k, bHo k'⟫_ℝ ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [matrixEquiv_symm_single_apply bHo bH k ℓ (auxOut μ sys A ξ ω),
        matrixEquiv_symm_single_apply bHo bH k' ℓ' (auxOut μ sys A ξ ω),
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring)
  rw [hint, integral_mul_const, orthonormal_iff_ite.mp bHo.orthonormal k k']; split_ifs <;> ring
theorem costFunctional_eq_coord_quad_decomp (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    costFunctional μ sys A ξ T = constTerm μ sys A ξ -
      2 * ⟪HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T, coordRHS μ sys A ξ bHo bH⟫_ℝ +
      ⟪HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T,
        coordCovOp μ sys A ξ bHo bH (HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T)⟫_ℝ := by
  rw [costFunctional_eq_quad_decomp, linearForm_eq_inner_coordRHS, quadForm_eq_inner_coordCovOp]
theorem normalOpDual_eq_crossDual_iff_coordCovOp_eq (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    normalOpDual μ sys A ξ T = crossDual μ sys A ξ ↔
      coordCovOp μ sys A ξ bHo bH (HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T) =
        coordRHS μ sys A ξ bHo bH := by
  let Φ := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
  refine ⟨fun h ↦ ext_inner_left ℝ fun w ↦ ?_, fun h ↦ ?_⟩
  · have hq := quadForm_eq_inner_coordCovOp μ sys A ξ bHo bH (Φ.symm w) T
    have hl := linearForm_eq_inner_coordRHS μ sys A ξ bHo bH (Φ.symm w)
    rw [Φ.apply_symm_apply] at hq hl
    change ⟪w, coordCovOp μ sys A ξ bHo bH (Φ T)⟫_ℝ = ⟪w, coordRHS μ sys A ξ bHo bH⟫_ℝ
    rw [← hq, ← hl, quadForm_symm, quadForm_def, linearForm_def, h]
  · ext η; rw [← quadForm_def, ← linearForm_def, quadForm_symm, quadForm_eq_inner_coordCovOp,
      linearForm_eq_inner_coordRHS, h]
theorem crossDual_mem_range_iff_coordRHS_mem_range :
    crossDual μ sys A ξ ∈ Set.range (normalOpDual μ sys A ξ) ↔
      coordRHS μ sys A ξ bHo bH ∈ Set.range (coordCovOp μ sys A ξ bHo bH) := by
  let Φ := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
  exact ⟨by rintro ⟨T, hT⟩; exact ⟨Φ T,
      (normalOpDual_eq_crossDual_iff_coordCovOp_eq μ sys A ξ bHo bH T).1 hT⟩,
    by rintro ⟨v, hv⟩; exact ⟨Φ.symm v,
      (normalOpDual_eq_crossDual_iff_coordCovOp_eq μ sys A ξ bHo bH _).2
        (by rwa [Φ.apply_symm_apply])⟩⟩
end QuadraticAndCoordinates

/-! ### Part 4: Coercivity, coordinate inversion, and degenerate Moore–Penrose minimizers -/

section CoerciveAndMoorePenrose

variable {Ω Ho H V₂ ιo ιH : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {d : ℕ} (sys : RepresentationSystem Ho H V₂ d)
theorem isCoercive_quadForm_iff (A ξ : SourceSpace Ω Ho μ d) :
    IsCoercive (quadForm μ sys A ξ) ↔ ∃ c > 0, ∀ T, c * ‖T‖ ^ 2 ≤ quadForm μ sys A ξ T T := by
  simp_rw [IsCoercive, sq, mul_assoc]
theorem isCostMinimizer_iff_quadForm_eq_linearForm (A ξ : SourceSpace Ω Ho μ d)
    (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    IsCostMinimizer μ sys A ξ T₀ ↔ ∀ η, quadForm μ sys A ξ T₀ η = linearForm μ sys A ξ η := by
  rw [isCostMinimizer_iff_normalEq, DFunLike.ext_iff, ← quadForm_def, ← linearForm_def]
/-- Existence and uniqueness of the cost minimizer under coercivity of $\mathcal{Q}_A$. -/
theorem existsUnique_minimizer_of_coercive (A ξ : SourceSpace Ω Ho μ d) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ T, c * ‖T‖ ^ 2 ≤ quadForm μ sys A ξ T T) :
    ∃! T₀, IsCostMinimizer μ sys A ξ T₀ := by
  simp_rw [isCostMinimizer_iff_quadForm_eq_linearForm]
  exact ((isCoercive_quadForm_iff μ sys A ξ).2 ⟨c, hc, hcoerc⟩).existsUnique_forall_eq
    (linearForm μ sys A ξ)
/-- A priori norm bound $\|T_0\|_{V_1} \le c^{-1} \|\mathcal{L}_A\|_{V_1^*}$ under coercivity. -/
theorem norm_minimizer_le_of_coercive (A ξ : SourceSpace Ω Ho μ d) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ T, c * ‖T‖ ^ 2 ≤ quadForm μ sys A ξ T T)
    {T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho} (hT₀ : IsCostMinimizer μ sys A ξ T₀) :
    ‖T₀‖ ≤ c⁻¹ * ‖linearForm μ sys A ξ‖ := by
  by_cases hzero : ‖T₀‖ = 0
  · rw [hzero]; exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _)
  · have hpos : 0 < ‖T₀‖ := lt_of_le_of_ne (norm_nonneg T₀) (Ne.symm hzero)
    have h1 : c * ‖T₀‖ ^ 2 ≤ ‖linearForm μ sys A ξ‖ * ‖T₀‖ :=
      (hcoerc T₀).trans <| ((isCostMinimizer_iff_quadForm_eq_linearForm μ sys A ξ T₀).1 hT₀ T₀).le
        |>.trans ((le_abs_self _).trans ((linearForm μ sys A ξ).le_opNorm T₀))
    exact (le_inv_mul_iff₀ hc).2 (le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h1) hpos)
/-- Existence and uniqueness of the minimal-norm cost minimizer in the general range-solvable
regime $C_{XY} \in \mathrm{ran}(C_{XX})$ (requiring neither coercivity nor closed range). -/
theorem existsUnique_minNorm_minimizer_of_mem_range (A ξ : SourceSpace Ω Ho μ d)
    (hrange : crossDual μ sys A ξ ∈ Set.range (normalOpDual μ sys A ξ)) :
    ∃! T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho,
      IsCostMinimizer μ sys A ξ T₀ ∧ ∀ T, IsCostMinimizer μ sys A ξ T → ‖T₀‖ ≤ ‖T‖ := by
  obtain ⟨T_init, hT_init⟩ := hrange
  let K : Submodule ℝ (HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) := (normalOpDual μ sys A ξ).ker
  have : K.HasOrthogonalProjection := @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ _ _ _ _ K
    ((normalOpDual μ sys A ξ).isClosed_ker.completeSpace_coe)
  let T_opt : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho := Kᗮ.starProjection T_init
  have h_orth : T_opt ∈ Kᗮ := Submodule.starProjection_apply_mem Kᗮ T_init
  have hdiff_ker : T_init - T_opt ∈ K := by
    have hsum : K.starProjection T_init + T_opt = T_init := congr_arg (fun L ↦ L T_init)
      (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := K)).symm
    rw [(eq_sub_of_add_eq hsum).symm]; exact Submodule.starProjection_apply_mem K T_init
  have h_normEq : normalOpDual μ sys A ξ T_opt = crossDual μ sys A ξ := by
    have h0 : normalOpDual μ sys A ξ (T_init - T_opt) = 0 := hdiff_ker
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm.trans hT_init
  have h_min : IsCostMinimizer μ sys A ξ T_opt :=
    (isCostMinimizer_iff_normalEq μ sys A ξ T_opt).2 h_normEq
  have hpythag : ∀ T, IsCostMinimizer μ sys A ξ T → ‖T‖ ^ 2 = ‖T_opt‖ ^ 2 + ‖T - T_opt‖ ^ 2 :=
    fun T hT ↦ by
      have hw_ker : T - T_opt ∈ K := by
        change normalOpDual μ sys A ξ (T - T_opt) = 0
        rw [map_sub, (isCostMinimizer_iff_normalEq μ sys A ξ T).1 hT, h_normEq, sub_self]
      have hinner : ⟪T_opt, T - T_opt⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal K T_opt).1 h_orth (T - T_opt) hw_ker
      conv_lhs => rw [show T = T_opt + (T - T_opt) from (add_sub_cancel T_opt T).symm]
      rw [norm_add_sq_real, hinner]; ring
  refine ⟨T_opt, ⟨h_min, fun T hT ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by linarith [hpythag T hT, sq_nonneg ‖T - T_opt‖])⟩, fun T ⟨hT, hle⟩ ↦ ?_⟩
  have hsq_le : ‖T‖ ^ 2 ≤ ‖T_opt‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hle T_opt h_min) 2
  exact sub_eq_zero.1 (norm_eq_zero.1
    (sq_eq_zero_iff.1 (le_antisymm (by linarith [hpythag T hT]) (sq_nonneg _))))

section EnvelopeCoerciveAndRange
variable [SeparableSpace Ho] {𝒜 : Set (SourceSpace Ω Ho μ d)} {A : SourceSpace Ω Ho μ d}
  {covξ : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho)}
  {ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d}
/-- Existence, uniqueness, variational characterization, and norm bound for the worst-case envelope
cost minimizer under coercivity of $\mathcal{Q}_A$. -/
theorem existsUnique_envelopeMinimizer_of_coercive
    (hA : A ∈ closure (stabilitySet μ A 𝒜)) (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ)
    {c : ℝ} (hc : 0 < c) (hcoerc : ∀ T, c * ‖T‖ ^ 2 ≤ quadForm μ sys A (ξ A) T T) :
    (∃! T₀, IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T₀) ∧
      ∀ T₀, (IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T₀ ↔
          ∀ η, quadForm μ sys A (ξ A) T₀ η = linearForm μ sys A (ξ A) η) ∧
        (IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T₀ → ‖T₀‖ ≤ c⁻¹ * ‖linearForm μ sys A (ξ A)‖) :=
  ⟨by simp_rw [isEnvelopeCostMinimizer_iff_isCostMinimizer μ sys hA hξ]; exact
      existsUnique_minimizer_of_coercive μ sys A (ξ A) hc hcoerc, fun T₀ ↦
    ⟨(isEnvelopeCostMinimizer_iff_isCostMinimizer μ sys hA hξ T₀).trans
      (isCostMinimizer_iff_quadForm_eq_linearForm μ sys A (ξ A) T₀), fun hmin ↦
      norm_minimizer_le_of_coercive μ sys A (ξ A) hc hcoerc
        ((isEnvelopeCostMinimizer_iff_isCostMinimizer μ sys hA hξ T₀).1 hmin)⟩⟩
theorem existsUnique_minNorm_envelopeMinimizer_of_mem_range
    (hA : A ∈ closure (stabilitySet μ A 𝒜)) (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ)
    (hrange : crossDual μ sys A (ξ A) ∈ Set.range (normalOpDual μ sys A (ξ A))) :
    ∃! T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho, IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T₀ ∧
      ∀ T, IsEnvelopeCostMinimizer μ sys 𝒜 A ξ T → ‖T₀‖ ≤ ‖T‖ := by
  simp_rw [isEnvelopeCostMinimizer_iff_isCostMinimizer μ sys hA hξ]
  exact existsUnique_minNorm_minimizer_of_mem_range μ sys A (ξ A) hrange
end EnvelopeCoerciveAndRange

variable (A ξ : SourceSpace Ω Ho μ d) (bHo : HilbertBasis ιo ℝ Ho) (bH : HilbertBasis ιH ℝ H)
theorem coercive_quadForm_iff_coordCovOp (c : ℝ) :
    (∀ T, c * ‖T‖ ^ 2 ≤ quadForm μ sys A ξ T T) ↔
      (∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, coordCovOp μ sys A ξ bHo bH v⟫_ℝ) := by
  let Φ := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
  refine ⟨fun h v ↦ ?_, fun h T ↦ ?_⟩
  · have hT := h (Φ.symm v)
    rwa [Φ.symm.norm_map, quadForm_eq_inner_coordCovOp μ sys A ξ bHo bH, Φ.apply_symm_apply] at hT
  · have hv := h (Φ T)
    rwa [Φ.norm_map, ← quadForm_eq_inner_coordCovOp μ sys A ξ bHo bH] at hv
private lemma isCoercive_coordCovBilin {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ T, c * ‖T‖ ^ 2 ≤ quadForm μ sys A ξ T T) :
    IsCoercive ((innerSL ℝ).comp (coordCovOp μ sys A ξ bHo bH)) := by
  refine ⟨c, hc, fun v ↦ ?_⟩
  have hv := (coercive_quadForm_iff_coordCovOp μ sys A ξ bHo bH c).1 hcoerc v
  change c * ‖v‖ * ‖v‖ ≤ ⟪coordCovOp μ sys A ξ bHo bH v, v⟫_ℝ
  rwa [mul_assoc, ← sq, real_inner_comm]
/-- Bounded linear equivalence induced by `coordCovOp` under coercivity. -/
def coordCovEquiv {c : ℝ} (hc : 0 < c) (hcoerc : ∀ T, c * ‖T‖ ^ 2 ≤ quadForm μ sys A ξ T T) :
    ℓ²(ιo × ιH, ℝ) ≃L[ℝ] ℓ²(ιo × ιH, ℝ) :=
  (isCoercive_coordCovBilin μ sys A ξ bHo bH hc hcoerc).continuousLinearEquivOfBilin
@[simp] theorem coordCovEquiv_apply {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ T, c * ‖T‖ ^ 2 ≤ quadForm μ sys A ξ T T) (v : ℓ²(ιo × ιH, ℝ)) :
    coordCovEquiv μ sys A ξ bHo bH hc hcoerc v = coordCovOp μ sys A ξ bHo bH v :=
  ext_inner_right ℝ fun w ↦
    (isCoercive_coordCovBilin μ sys A ξ bHo bH hc hcoerc).continuousLinearEquivOfBilin_apply v w
@[simp] theorem coordCovOp_coordCovEquiv_symm {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ T, c * ‖T‖ ^ 2 ≤ quadForm μ sys A ξ T T) (w : ℓ²(ιo × ιH, ℝ)) :
    coordCovOp μ sys A ξ bHo bH ((coordCovEquiv μ sys A ξ bHo bH hc hcoerc).symm w) = w := by
  rw [← coordCovEquiv_apply μ sys A ξ bHo bH hc hcoerc, ContinuousLinearEquiv.apply_symm_apply]
@[simp] theorem coordCovEquiv_symm_coordCovOp {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ T, c * ‖T‖ ^ 2 ≤ quadForm μ sys A ξ T T) (v : ℓ²(ιo × ιH, ℝ)) :
    (coordCovEquiv μ sys A ξ bHo bH hc hcoerc).symm (coordCovOp μ sys A ξ bHo bH v) = v := by
  rw [← coordCovEquiv_apply μ sys A ξ bHo bH hc hcoerc, ContinuousLinearEquiv.symm_apply_apply]
private lemma summable_abs_sq_of_lp {α : Type*} (v : ℓ²(α, ℝ)) :
    Summable (fun p : α ↦ |v p| ^ 2) :=
  ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 v.2).congr fun p ↦ by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs]
private lemma hasSum_coord_eval (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) (x : StrongDual ℝ H) :
    HasSum (fun p : ιo × ιH ↦
      (HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T p * x (bH p.2)) • bHo p.1)
      (T.toContinuousLinearMap x) :=
  (HilbertSchmidtOp.hasSum_matrixEquiv_apply (hilbertBasis bH) bHo T x).congr_fun fun p ↦ by
    rw [inner_hilbertBasis]

/-- Coordinate inversion $v^\star = \Sigma^{-1} b$, square-summability, and unconditional series
expansion $T^\star(x) = \sum_{k, \ell} v^\star_{k, \ell} \langle \psi_\ell, x \rangle \phi_k$. -/
theorem coord_minimizer_of_coercive {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ T, c * ‖T‖ ^ 2 ≤ quadForm μ sys A ξ T T)
    {T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho} (hT₀ : IsCostMinimizer μ sys A ξ T₀) :
    let Φ := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
    Φ T₀ = (coordCovEquiv μ sys A ξ bHo bH hc hcoerc).symm (coordRHS μ sys A ξ bHo bH) ∧
      Summable (fun p : ιo × ιH ↦ |Φ T₀ p| ^ 2) ∧
      ∀ x : StrongDual ℝ H, HasSum (fun p : ιo × ιH ↦ (Φ T₀ p * x (bH p.2)) • bHo p.1)
        (T₀.toContinuousLinearMap x) := by
  intro Φ
  have hcoord : coordCovOp μ sys A ξ bHo bH (Φ T₀) = coordRHS μ sys A ξ bHo bH :=
    (normalOpDual_eq_crossDual_iff_coordCovOp_eq μ sys A ξ bHo bH T₀).1
      ((isCostMinimizer_iff_normalEq μ sys A ξ T₀).1 hT₀)
  exact ⟨by rw [← hcoord, coordCovEquiv_symm_coordCovOp],
    summable_abs_sq_of_lp (Φ T₀), hasSum_coord_eval bHo bH T₀⟩

/-- Coordinate characterization of the minimal-norm cost minimizer in the degenerate range-solvable
regime: $v^\star = \Phi T^\star \in \ker(\Sigma)^\perp$ is the unique minimal-$\ell^2$ solution of
$\Sigma v = b$, with square-summability and unconditional series convergence. -/
theorem coord_minNorm_minimizer_of_mem_range
    {T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho} (hT₀ : IsCostMinimizer μ sys A ξ T₀)
    (hminNorm : ∀ T, IsCostMinimizer μ sys A ξ T → ‖T₀‖ ≤ ‖T‖) :
    let Φ := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
    coordCovOp μ sys A ξ bHo bH (Φ T₀) = coordRHS μ sys A ξ bHo bH ∧
      Φ T₀ ∈ (coordCovOp μ sys A ξ bHo bH).kerᗮ ∧
      (∀ v, coordCovOp μ sys A ξ bHo bH v = coordRHS μ sys A ξ bHo bH → ‖Φ T₀‖ ≤ ‖v‖) ∧
      (∀ v, coordCovOp μ sys A ξ bHo bH v = coordRHS μ sys A ξ bHo bH →
        (∀ w, coordCovOp μ sys A ξ bHo bH w = coordRHS μ sys A ξ bHo bH → ‖v‖ ≤ ‖w‖) →
          v = Φ T₀) ∧
      Summable (fun p : ιo × ιH ↦ |Φ T₀ p| ^ 2) ∧
      ∀ x : StrongDual ℝ H, HasSum (fun p : ιo × ιH ↦ (Φ T₀ p * x (bH p.2)) • bHo p.1)
        (T₀.toContinuousLinearMap x) := by
  intro Φ
  have hnorm₀ := (isCostMinimizer_iff_normalEq μ sys A ξ T₀).1 hT₀
  have hcoord : coordCovOp μ sys A ξ bHo bH (Φ T₀) = coordRHS μ sys A ξ bHo bH :=
    (normalOpDual_eq_crossDual_iff_coordCovOp_eq μ sys A ξ bHo bH T₀).1 hnorm₀
  have hmin_coord : ∀ v, coordCovOp μ sys A ξ bHo bH v = coordRHS μ sys A ξ bHo bH →
      ‖Φ T₀‖ ≤ ‖v‖ := fun v hv ↦ by
    rw [Φ.norm_map, ← Φ.symm.norm_map v]; refine hminNorm (Φ.symm v) ?_
    rwa [isCostMinimizer_iff_normalEq, normalOpDual_eq_crossDual_iff_coordCovOp_eq μ sys A ξ bHo bH,
      Φ.apply_symm_apply]
  have horth : Φ T₀ ∈ (coordCovOp μ sys A ξ bHo bH).kerᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu; change coordCovOp μ sys A ξ bHo bH u = 0 at hu
    by_contra hne; have hne' : ⟪Φ T₀, u⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦ hne (by simp [h0]))
    let t : ℝ := -⟪Φ T₀, u⟫_ℝ / ‖u‖ ^ 2
    have hsol : coordCovOp μ sys A ξ bHo bH (Φ T₀ + t • u) = coordRHS μ sys A ξ bHo bH := by
      rw [map_add, map_smul, hcoord, hu, smul_zero, add_zero]
    have hle := pow_le_pow_left₀ (norm_nonneg _) (hmin_coord (Φ T₀ + t • u) hsol) 2
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hle
    have hcalc : 2 * (t * ⟪Φ T₀, u⟫_ℝ) + t ^ 2 * ‖u‖ ^ 2 = -(⟪Φ T₀, u⟫_ℝ ^ 2) / ‖u‖ ^ 2 := by
      dsimp only [t]; field_simp [hu_pos.ne']; ring
    linarith [hcalc, div_neg_of_neg_of_pos (neg_lt_zero.2 (sq_pos_of_ne_zero hne')) hu_pos]
  have huniq_coord : ∀ v, coordCovOp μ sys A ξ bHo bH v = coordRHS μ sys A ξ bHo bH →
      (∀ w, coordCovOp μ sys A ξ bHo bH w = coordRHS μ sys A ξ bHo bH → ‖v‖ ≤ ‖w‖) →
        v = Φ T₀ := fun v hv hv_min ↦ by
    obtain ⟨T_star, -, hT_uniq⟩ := existsUnique_minNorm_minimizer_of_mem_range μ sys A ξ
      ⟨T₀, hnorm₀⟩
    have hT₀_eq : T₀ = T_star := hT_uniq T₀ ⟨hT₀, hminNorm⟩
    have hv_eq : Φ.symm v = T_star := hT_uniq (Φ.symm v)
      ⟨(isCostMinimizer_iff_normalEq μ sys A ξ _).2
        ((normalOpDual_eq_crossDual_iff_coordCovOp_eq μ sys A ξ bHo bH _).2
          (by rwa [Φ.apply_symm_apply])), fun T hT ↦ by
        rw [Φ.symm.norm_map, ← Φ.norm_map T]
        exact hv_min (Φ T) ((normalOpDual_eq_crossDual_iff_coordCovOp_eq μ sys A ξ bHo bH T).1
          ((isCostMinimizer_iff_normalEq μ sys A ξ T).1 hT))⟩
    rw [hT₀_eq, ← hv_eq, Φ.apply_symm_apply]
  exact ⟨hcoord, horth, hmin_coord, huniq_coord, summable_abs_sq_of_lp (Φ T₀),
    hasSum_coord_eval bHo bH T₀⟩

/-- Moore–Penrose pseudoinverse formula $\Phi T^\star = \Sigma^\dagger b$ under closed range. -/
theorem coord_minNorm_minimizer_eq_moorePenrose
    (hClosed : IsClosed ((coordCovOp μ sys A ξ bHo bH).range : Set ℓ²(ιo × ιH, ℝ)))
    {T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho} (hT₀ : IsCostMinimizer μ sys A ξ T₀)
    (hminNorm : ∀ T, IsCostMinimizer μ sys A ξ T → ‖T₀‖ ≤ ‖T‖) :
    HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T₀ =
      (coordCovOp μ sys A ξ bHo bH).moorePenrose hClosed (coordRHS μ sys A ξ bHo bH) := by
  let Φ := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
  let M := coordCovOp μ sys A ξ bHo bH; let b := coordRHS μ sys A ξ bHo bH
  obtain ⟨hsol, horth, -, -, -, -⟩ := coord_minNorm_minimizer_of_mem_range μ sys A ξ bHo bH hT₀
    hminNorm
  have hdiff_ker : Φ T₀ - M.moorePenrose hClosed b ∈ M.ker := by
    change M (Φ T₀ - M.moorePenrose hClosed b) = 0
    rw [map_sub, hsol, M.apply_moorePenrose_of_mem_range hClosed ⟨Φ T₀, hsol⟩, sub_self]
  have hdiff_orth : Φ T₀ - M.moorePenrose hClosed b ∈ M.kerᗮ :=
    M.kerᗮ.sub_mem horth (M.moorePenrose_apply_mem_ker_orthogonal hClosed b)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 ((Submodule.mem_orthogonal M.ker _).1 hdiff_orth _
    hdiff_ker))

end CoerciveAndMoorePenrose

/-! ### Part 5: Infinite-dimensional non-vacuity witnesses -/

section InfiniteDimWitnesses

private lemma memLp_bool_count {G : Type*} [NormedAddCommGroup G] (f : Bool → G) :
    MemLp f 2 (Measure.count : Measure Bool) :=
  (memLp_top_of_bound (by fun_prop) (max ‖f false‖ ‖f true‖)
    (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp)).mono_exponent le_top

private lemma integral_bool_count (g : Bool → ℝ) :
    (∫ b : Bool, g b ∂(Measure.count : Measure Bool)) = g false + g true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, add_comm]; simp

/-- Infinite-dimensional non-vacuity witness for coercive extremal minimization on
$\mathbb{H}_o = \ell^2(\mathbb{N}, \mathbb{R})$ and $\mathsf{H} = \mathbb{R}^2$ over
$\Omega = \mathrm{Bool}$, exhibiting uniform coercivity and a nonzero unique minimizer. -/
theorem exists_coercive_minimizer_witness_infiniteDim :
    ∃ (sys : RepresentationSystem ℓ²(ℕ, ℝ) (EuclideanSpace ℝ (Fin 2))
          (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) 1)
      (A : SourceSpace Bool ℓ²(ℕ, ℝ) (Measure.count : Measure Bool) 1)
      (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ℓ²(ℕ, ℝ)),
      (∃ c > 0, ∀ T, c * ‖T‖ ^ 2 ≤ quadForm Measure.count sys A 0 T T) ∧
        IsCostMinimizer Measure.count sys A 0 T₀ ∧ T₀ ≠ 0 := by
  let bE := hilbertBasis ((EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis)
  let u₀ : ℓ²(ℕ, ℝ) := lp.single 2 0 (1 : ℝ); let u₁ : ℓ²(ℕ, ℝ) := lp.single 2 1 (1 : ℝ)
  let sys := RepresentationSystem.canonical (coordProj ℓ²(ℕ, ℝ) 1 0)
    (((innerSL ℝ u₀).smulRight (bE 0) + (innerSL ℝ u₁).smulRight (bE 1)).comp
      (coordProj ℓ²(ℕ, ℝ) 1 0))
  let fA : Bool → WithLp 2 (Fin 1 → ℓ²(ℕ, ℝ)) :=
    fun b ↦ cond b (coordEmbed ℓ²(ℕ, ℝ) 1 0 u₀) (coordEmbed ℓ²(ℕ, ℝ) 1 0 u₁)
  let A : SourceSpace Bool ℓ²(ℕ, ℝ) (Measure.count : Measure Bool) 1 :=
    (memLp_bool_count fA).toLp fA
  have hA_ae : ∀ b : Bool, A b = fA b :=
    fun b ↦ ae_iff_of_countable.1 (MemLp.coeFn_toLp (memLp_bool_count fA)) b (by simp)
  have hu0_norm : ‖u₀‖ = 1 := by simp [u₀]
  have hu1_norm : ‖u₁‖ = 1 := by simp [u₁]
  have hu01 : ⟪u₀, u₁⟫_ℝ = 0 := by
    rw [lp.inner_single_left, lp.single_apply_ne _ _ _ (by decide)]; simp
  have hu10 : ⟪u₁, u₀⟫_ℝ = 0 := by rw [real_inner_comm, hu01]
  have hY_ae : ∀ b : Bool, targetOut Measure.count sys A 0 b = cond b u₀ u₁ := fun b ↦ by
    have h1 := ae_iff_of_countable.1 (targetOut_ae Measure.count sys A 0) b (by simp)
    rw [add_zero] at h1; rw [h1, hA_ae b]; cases b <;> simp [sys, fA]
  have hX_ae : ∀ b : Bool, auxOut Measure.count sys A 0 b = cond b (bE 0) (bE 1) := fun b ↦ by
    have h1 := ae_iff_of_countable.1 (auxOut_ae Measure.count sys A 0) b (by simp)
    rw [add_zero] at h1; rw [h1, hA_ae b]
    cases b <;> simp [sys, fA, ContinuousLinearMap.smulRight_apply, hu0_norm, hu1_norm, hu01, hu10]
  have hcoerc : ∀ T, (1 : ℝ) * ‖T‖ ^ 2 ≤ quadForm Measure.count sys A 0 T T := fun T ↦ by
    rw [quadForm_eq_integral]; simp_rw [hX_ae]; rw [integral_bool_count]
    simp only [Bool.cond_false, Bool.cond_true, real_inner_self_eq_norm_sq, one_mul]
    let col := (HilbertSchmidtOp.columnEquiv bE).symm T
    have hp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) col
    rw [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype, Fin.sum_univ_two, Real.rpow_two,
      Real.rpow_two] at hp
    rw [((HilbertSchmidtOp.columnEquiv bE).symm.norm_map T).symm, hp,
      HilbertSchmidtOp.columnEquiv_symm_apply bE T 0,
      HilbertSchmidtOp.columnEquiv_symm_apply bE T 1]; linarith
  obtain ⟨T₀, hT₀, -⟩ := existsUnique_minimizer_of_coercive Measure.count sys A 0 zero_lt_one hcoerc
  refine ⟨sys, A, T₀, ⟨1, zero_lt_one, hcoerc⟩, hT₀, fun hzero ↦ ?_⟩
  have hnormEq := (isCostMinimizer_iff_quadForm_eq_linearForm Measure.count sys A 0 T₀).1 hT₀
    (HilbertSchmidtOp.rankOne (𝕜 := ℝ) (bE 0) u₀)
  rw [hzero, map_zero, zero_apply, linearForm_eq_integral] at hnormEq
  simp_rw [hY_ae, hX_ae] at hnormEq; rw [integral_bool_count] at hnormEq
  have hb00 : ⟪bE 0, bE 0⟫_ℝ = 1 := orthonormal_iff_ite.mp bE.orthonormal 0 0
  have hb01 : ⟪bE 0, bE 1⟫_ℝ = 0 := by simpa using orthonormal_iff_ite.mp bE.orthonormal 0 1
  simp only [Bool.cond_false, Bool.cond_true, HilbertSchmidtOp.toContinuousLinearMap_rankOne,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hb00, hb01, zero_smul, one_smul,
    inner_zero_right, real_inner_self_eq_norm_sq, hu0_norm] at hnormEq
  norm_num at hnormEq

/-- Infinite-dimensional non-vacuity witness for the degenerate non-coercive Moore–Penrose regime
on $\mathbb{H}_o = \ell^2(\mathbb{N}, \mathbb{R})$ and $\mathsf{H} = \ell^2(\mathbb{N}, \mathbb{R})$
over $\Omega = \mathrm{Bool}$, where coercivity fails and $\ker(\Gamma) \ne \{0\}$, yet
$C_{XY} \in \mathrm{ran}(C_{XX})$, $\mathrm{ran}(\Sigma)$ is closed, and $T^\star \ne 0$. -/
theorem exists_degenerate_minimizer_witness_infiniteDim :
    ∃ (sys : RepresentationSystem ℓ²(ℕ, ℝ) ℓ²(ℕ, ℝ) (StrongDual ℝ ℓ²(ℕ, ℝ)) 1)
      (A : SourceSpace Bool ℓ²(ℕ, ℝ) (Measure.count : Measure Bool) 1)
      (bHo : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) (bH : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ))
      (hClosed : IsClosed ((coordCovOp Measure.count sys A 0 bHo bH).range : Set ℓ²(ℕ × ℕ, ℝ)))
      (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ ℓ²(ℕ, ℝ)) ℓ²(ℕ, ℝ)),
      (¬ ∃ c > 0, ∀ T, c * ‖T‖ ^ 2 ≤ quadForm Measure.count sys A 0 T T) ∧
        crossDual Measure.count sys A 0 ∈ Set.range (normalOpDual Measure.count sys A 0) ∧
        (evalAuxOp Measure.count sys A 0).ker ≠ ⊥ ∧
        IsCostMinimizer Measure.count sys A 0 T₀ ∧
        (∀ T, IsCostMinimizer Measure.count sys A 0 T → ‖T₀‖ ≤ ‖T‖) ∧
        HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T₀ =
          (coordCovOp Measure.count sys A 0 bHo bH).moorePenrose hClosed
            (coordRHS Measure.count sys A 0 bHo bH) ∧ T₀ ≠ 0 := by
  let bNat : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ²(ℕ, ℝ))
  let bDual : HilbertBasis ℕ ℝ (StrongDual ℝ ℓ²(ℕ, ℝ)) := hilbertBasis bNat
  let u₀ : ℓ²(ℕ, ℝ) := bNat 0; let e₀ := bDual 0; let e₁ := bDual 1
  have hu₀_norm : ‖u₀‖ = 1 := bNat.orthonormal.norm_eq_one 0
  have he₀_norm : ‖e₀‖ = 1 := bDual.orthonormal.norm_eq_one 0
  have he₁_norm : ‖e₁‖ = 1 := bDual.orthonormal.norm_eq_one 1
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by simpa using orthonormal_iff_ite.mp bDual.orthonormal 1 0
  let sys := RepresentationSystem.canonical (coordProj ℓ²(ℕ, ℝ) 1 0)
    (((innerSL ℝ u₀).smulRight e₀).comp (coordProj ℓ²(ℕ, ℝ) 1 0))
  let fA : Bool → WithLp 2 (Fin 1 → ℓ²(ℕ, ℝ)) := fun b ↦ cond b (coordEmbed ℓ²(ℕ, ℝ) 1 0 u₀) 0
  let A : SourceSpace Bool ℓ²(ℕ, ℝ) (Measure.count : Measure Bool) 1 :=
    (memLp_bool_count fA).toLp fA
  have hA_ae : ∀ b : Bool, A b = fA b :=
    fun b ↦ ae_iff_of_countable.1 (MemLp.coeFn_toLp (memLp_bool_count fA)) b (by simp)
  have hY_ae : ∀ b : Bool, targetOut Measure.count sys A 0 b = cond b u₀ 0 := fun b ↦ by
    have h1 := ae_iff_of_countable.1 (targetOut_ae Measure.count sys A 0) b (by simp)
    rw [add_zero] at h1; rw [h1, hA_ae b]; cases b <;> simp [sys, fA]
  have hX_ae : ∀ b : Bool, auxOut Measure.count sys A 0 b = cond b e₀ 0 := fun b ↦ by
    have h1 := ae_iff_of_countable.1 (auxOut_ae Measure.count sys A 0) b (by simp)
    rw [add_zero] at h1; rw [h1, hA_ae b]
    cases b <;> simp [sys, fA, ContinuousLinearMap.smulRight_apply, hu₀_norm]
  have hquad_eq : ∀ T₁ T₂, quadForm Measure.count sys A 0 T₁ T₂ =
      ⟪T₁.toContinuousLinearMap e₀, T₂.toContinuousLinearMap e₀⟫_ℝ := fun T₁ T₂ ↦ by
    rw [quadForm_eq_integral]; simp_rw [hX_ae]; rw [integral_bool_count]; simp
  have hlin_eq : ∀ T, linearForm Measure.count sys A 0 T = ⟪u₀, T.toContinuousLinearMap e₀⟫_ℝ :=
    fun T ↦ by rw [linearForm_eq_integral]; simp_rw [hY_ae, hX_ae]; rw [integral_bool_count]; simp
  let T_ker := HilbertSchmidtOp.rankOne (𝕜 := ℝ) e₁ u₀
  have hT_ker_norm : ‖T_ker‖ = 1 := by simp [T_ker, he₁_norm, hu₀_norm]
  have hT_ker_quad : quadForm Measure.count sys A 0 T_ker T_ker = 0 := by
    rw [hquad_eq]; simp [T_ker, ContinuousLinearMap.smulRight_apply, he₁₀]
  have hnot_coerc : ¬ ∃ c > 0, ∀ T, c * ‖T‖ ^ 2 ≤ quadForm Measure.count sys A 0 T T := by
    rintro ⟨c, hc, hall⟩; have h := hall T_ker; rw [hT_ker_norm, hT_ker_quad] at h; linarith
  have hker_ne_bot : (evalAuxOp Measure.count sys A 0).ker ≠ ⊥ := fun hbot ↦ by
    have hmem : T_ker ∈ (evalAuxOp Measure.count sys A 0).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← norm_eq_zero, ← sq_eq_zero_iff,
        ← quadForm_self_eq_norm_sq]; exact hT_ker_quad
    rw [hbot, Submodule.mem_bot] at hmem; rw [hmem, norm_zero] at hT_ker_norm
    norm_num at hT_ker_norm
  let T_opt := HilbertSchmidtOp.rankOne (𝕜 := ℝ) e₀ u₀
  have hT_opt_norm : ‖T_opt‖ = 1 := by simp [T_opt, he₀_norm, hu₀_norm]
  have hT_opt_sol : normalOpDual Measure.count sys A 0 T_opt = crossDual Measure.count sys A 0 := by
    ext η; rw [← quadForm_def, ← linearForm_def, hquad_eq, hlin_eq]
    simp [T_opt, ContinuousLinearMap.smulRight_apply, he₀_norm]
  have hT_opt_min : IsCostMinimizer Measure.count sys A 0 T_opt :=
    (isCostMinimizer_iff_normalEq Measure.count sys A 0 T_opt).2 hT_opt_sol
  have hT_opt_minNorm : ∀ T, IsCostMinimizer Measure.count sys A 0 T → ‖T_opt‖ ≤ ‖T‖ :=
    fun T hT ↦ by
      have hTe₀ : T.toContinuousLinearMap e₀ = u₀ := ext_inner_right ℝ fun w ↦ by
        have hw := congr_arg (fun f ↦ f (HilbertSchmidtOp.rankOne (𝕜 := ℝ) e₀ w))
          ((isCostMinimizer_iff_normalEq Measure.count sys A 0 T).1 hT)
        rw [← quadForm_def, ← linearForm_def, hquad_eq, hlin_eq] at hw
        simpa [ContinuousLinearMap.smulRight_apply, he₀_norm] using hw
      calc ‖T_opt‖ = ‖T.toContinuousLinearMap e₀‖ := by rw [hT_opt_norm, hTe₀, hu₀_norm]
        _ ≤ ‖T.toContinuousLinearMap‖ * ‖e₀‖ := T.toContinuousLinearMap.le_opNorm e₀
        _ ≤ ‖T‖ := by
            rw [he₀_norm, mul_one]; exact ContinuousLinearMap.opNorm_le_hilbertSchmidtNorm T
  let M := coordCovOp Measure.count sys A 0 bNat bNat
  have hMp : ∀ (y : ℓ²(ℕ × ℕ, ℝ)) (p : ℕ × ℕ), M y p = if p.2 = 0 then y p else 0 := by
    rintro y ⟨k, ℓ⟩; let Φ := HilbertSchmidtOp.matrixEquiv bDual bNat
    let ep : ℓ²(ℕ × ℕ, ℝ) := lp.single 2 (k, ℓ) (1 : ℝ)
    have hq := quadForm_eq_inner_coordCovOp Measure.count sys A 0 bNat bNat (Φ.symm ep) (Φ.symm y)
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply, hquad_eq] at hq
    rw [show M y (k, ℓ) = ⟪ep, M y⟫_ℝ by simp [ep, lp.inner_single_left], ← hq,
      matrixEquiv_symm_single_apply bNat bNat k ℓ e₀, ← inner_hilbertBasis bNat ℓ e₀,
      orthonormal_iff_ite.mp bDual.orthonormal ℓ 0]
    split_ifs with hℓ
    · subst hℓ; simpa using HilbertSchmidtOp.matrixEquiv_symm_inner_basis bDual bNat y k 0
    · simp
  have hClosed : IsClosed (M.range : Set ℓ²(ℕ × ℕ, ℝ)) := by
    have hset : (M.range : Set ℓ²(ℕ × ℕ, ℝ)) =
        ((ContinuousLinearMap.id ℝ ℓ²(ℕ × ℕ, ℝ) - M).ker : Set ℓ²(ℕ × ℕ, ℝ)) := by
      ext y; simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
        sub_eq_zero]
      refine ⟨?_, fun hy ↦ ⟨y, hy.symm⟩⟩
      rintro ⟨v, rfl⟩; refine lp.ext (funext fun p ↦ ?_); by_cases hp : p.2 = 0 <;> simp [hMp, hp]
    rw [hset]; exact (ContinuousLinearMap.id ℝ ℓ²(ℕ × ℕ, ℝ) - M).isClosed_ker
  exact ⟨sys, A, bNat, bNat, hClosed, T_opt, hnot_coerc, ⟨T_opt, hT_opt_sol⟩, hker_ne_bot,
    hT_opt_min, hT_opt_minNorm, coord_minNorm_minimizer_eq_moorePenrose Measure.count sys A 0
      bNat bNat hClosed hT_opt_min hT_opt_minNorm,
    fun h0 ↦ by rw [h0, norm_zero] at hT_opt_norm; norm_num at hT_opt_norm⟩

private def geomHalfWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

private noncomputable def geomHalfMeasure : Measure ℕ :=
  Measure.sum fun n ↦ ENNReal.ofReal (geomHalfWeight n) • Measure.dirac n

private lemma geomHalfWeight_pos (n : ℕ) : 0 < geomHalfWeight n := by
  dsimp only [geomHalfWeight]; positivity

private lemma isProbabilityMeasure_geomHalf : IsProbabilityMeasure geomHalfMeasure := by
  have hw_sum : HasSum geomHalfWeight 1 := by
    have h := hasSum_geometric_two.div_const 2
    rw [div_self two_ne_zero] at h
    refine h.congr_fun fun n ↦ ?_
    dsimp only [geomHalfWeight]
    rw [pow_succ, one_div, div_eq_mul_inv]
  exact hw_sum.isProbabilityMeasure_sum_dirac fun n ↦ (geomHalfWeight_pos n).le

private lemma eq_of_ae_geomHalf {E : Type*} {f g : ℕ → E}
    (h : f =ᵐ[geomHalfMeasure] g) (n : ℕ) : f n = g n := by
  by_contra hne
  have hm := Measure.le_sum (fun k ↦ ENNReal.ofReal (geomHalfWeight k) • Measure.dirac k) n
    {m | f m ≠ g m}
  have h0 : geomHalfMeasure {m | f m ≠ g m} = 0 := ae_iff.1 h
  change (ENNReal.ofReal (geomHalfWeight n) • Measure.dirac n) {m | f m ≠ g m} ≤
    geomHalfMeasure {m | f m ≠ g m} at hm
  rw [h0, nonpos_iff_eq_zero, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem hne, mul_one, ENNReal.ofReal_eq_zero] at hm
  exact (geomHalfWeight_pos n).not_ge hm

private lemma memLp_coordSingle_geomHalf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → ℝ) (v : ℕ → E) (ha : Summable fun n ↦ geomHalfWeight n * ‖a n • v n‖ ^ 2) :
    MemLp (fun n ↦ a n • v n) 2 geomHalfMeasure := by
  refine (memLp_two_iff_integrable_sq_norm AEStronglyMeasurable.of_discrete).2 ?_
  exact (integrable_sum_dirac_iff fun n ↦ ENNReal.ofReal_ne_top).2 <|
    ha.congr fun n ↦ by
      rw [ENNReal.toReal_ofReal (geomHalfWeight_pos n).le, Real.norm_of_nonneg (sq_nonneg _)]

private lemma integral_geomHalf_eq_tsum {f : ℕ → ℝ}
    (hf : Summable fun n ↦ geomHalfWeight n * ‖f n‖) :
    (∫ n : ℕ, f n ∂geomHalfMeasure) = ∑' n : ℕ, geomHalfWeight n * f n := by
  have hf' : Summable fun n : ℕ ↦ (ENNReal.ofReal (geomHalfWeight n)).toReal * ‖f n‖ :=
    hf.congr fun n ↦ by rw [ENNReal.toReal_ofReal (geomHalfWeight_pos n).le]
  rw [geomHalfMeasure, integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top) hf']
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.toReal_ofReal (geomHalfWeight_pos n).le, smul_eq_mul]

private def ncBnat : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ²(ℕ, ℝ))

private def ncBdual : HilbertBasis ℕ ℝ (StrongDual ℝ ℓ²(ℕ, ℝ)) :=
  hilbertBasis ncBnat

private def ncS₂ : WithLp 2 (Fin 2 → ℓ²(ℕ, ℝ)) →L[ℝ] StrongDual ℝ ℓ²(ℕ, ℝ) :=
  (InnerProductSpace.toDual ℝ ℓ²(ℕ, ℝ)).toLinearIsometry.toContinuousLinearMap.comp
    (coordProj ℓ²(ℕ, ℝ) 2 1)

private def ncSys : RepresentationSystem ℓ²(ℕ, ℝ) ℓ²(ℕ, ℝ) (StrongDual ℝ ℓ²(ℕ, ℝ)) 2 :=
  RepresentationSystem.canonical (coordProj ℓ²(ℕ, ℝ) 2 0) ncS₂

private def ncSeq (n : ℕ) : ℝ := √((2 : ℝ) ^ (n + 1)) * ((n : ℝ) + 1)⁻¹

private lemma ncSeq_sq (n : ℕ) : geomHalfWeight n * ncSeq n ^ 2 = ((n : ℝ) + 1)⁻¹ ^ 2 := by
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
  dsimp only [geomHalfWeight, ncSeq]
  rw [mul_pow, Real.sq_sqrt h2, one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity),
    one_mul]

private lemma ncSum_inv2 : Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr one_lt_two)
  refine h.congr fun n ↦ ?_
  push_cast; simp [inv_pow]

private def ncFnA (n : ℕ) : WithLp 2 (Fin 2 → ℓ²(ℕ, ℝ)) :=
  coordEmbed ℓ²(ℕ, ℝ) 2 0 (ncSeq n • ncBnat 0) +
    coordEmbed ℓ²(ℕ, ℝ) 2 1 (ncSeq n • ncBnat n)

private lemma memLp_ncFnA : MemLp ncFnA 2 geomHalfMeasure := by
  have hf₀ : MemLp (fun n ↦ ncSeq n • ncBnat 0) 2 geomHalfMeasure :=
    memLp_coordSingle_geomHalf ncSeq (fun _ ↦ ncBnat 0) <|
      ncSum_inv2.congr fun n ↦ by
        rw [norm_smul, ncBnat.orthonormal.norm_eq_one 0, mul_one, Real.norm_eq_abs, sq_abs,
          ncSeq_sq]
  have hf₁ : MemLp (fun n ↦ ncSeq n • ncBnat n) 2 geomHalfMeasure :=
    memLp_coordSingle_geomHalf ncSeq (fun n ↦ ncBnat n) <|
      ncSum_inv2.congr fun n ↦ by
        rw [norm_smul, ncBnat.orthonormal.norm_eq_one n, mul_one, Real.norm_eq_abs, sq_abs,
          ncSeq_sq]
  exact ((coordEmbed ℓ²(ℕ, ℝ) 2 0).comp_memLp' hf₀).add
    ((coordEmbed ℓ²(ℕ, ℝ) 2 1).comp_memLp' hf₁)

private def ncSource : SourceSpace ℕ ℓ²(ℕ, ℝ) geomHalfMeasure 2 :=
  memLp_ncFnA.toLp ncFnA

private lemma ncSource_add_zero (n : ℕ) : (ncSource + 0) n = ncFnA n := by
  have hadd := eq_of_ae_geomHalf
    (Lp.coeFn_add ncSource (0 : SourceSpace ℕ ℓ²(ℕ, ℝ) geomHalfMeasure 2)) n
  have hzero := eq_of_ae_geomHalf
    (Lp.coeFn_zero (WithLp 2 (Fin 2 → ℓ²(ℕ, ℝ))) 2 geomHalfMeasure) n
  have hA := eq_of_ae_geomHalf memLp_ncFnA.coeFn_toLp n
  have hadd' : (ncSource + (0 : SourceSpace ℕ ℓ²(ℕ, ℝ) geomHalfMeasure 2)) n =
      ncSource n + (0 : SourceSpace ℕ ℓ²(ℕ, ℝ) geomHalfMeasure 2) n := hadd
  rw [hadd', hzero, Pi.zero_apply, add_zero]
  exact hA

private lemma ncSource_targetOut (n : ℕ) :
    targetOut geomHalfMeasure ncSys ncSource 0 n = ncSeq n • ncBnat 0 := by
  rw [eq_of_ae_geomHalf (targetOut_ae geomHalfMeasure ncSys ncSource 0) n, ncSource_add_zero n]
  simp [ncSys, ncFnA]

private lemma ncSource_auxOut (n : ℕ) :
    auxOut geomHalfMeasure ncSys ncSource 0 n = ncSeq n • ncBdual n := by
  rw [eq_of_ae_geomHalf (auxOut_ae geomHalfMeasure ncSys ncSource 0) n, ncSource_add_zero n]
  simp only [ncSys, RepresentationSystem.canonical_auxOp, ncFnA, map_add,
    ContinuousLinearMap.comp_apply, ncS₂, coordProj_coordEmbed_self]
  rw [coordProj_coordEmbed_ne ℓ²(ℕ, ℝ) 2 (by decide : (1 : Fin 2) ≠ 0), map_zero, zero_add]
  change InnerProductSpace.toDual ℝ ℓ²(ℕ, ℝ) (ncSeq n • ncBnat n) =
    ncSeq n • InnerProductSpace.StrongDual.hilbertBasis ncBnat n
  rw [map_smul, InnerProductSpace.StrongDual.hilbertBasis_apply]

private lemma nc_coordRHS_apply (k ℓ : ℕ) :
    coordRHS geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat (k, ℓ) =
      if k = 0 then ((ℓ : ℝ) + 1)⁻¹ ^ 2 else 0 := by
  rw [coordRHS_apply]
  have hterm (n : ℕ) :
      ⟪targetOut geomHalfMeasure ncSys ncSource 0 n, ncBnat k⟫_ℝ *
          (auxOut geomHalfMeasure ncSys ncSource 0 n (ncBnat ℓ)) =
        if k = 0 ∧ n = ℓ then ncSeq n ^ 2 else 0 := by
    rw [ncSource_targetOut n, ncSource_auxOut n, inner_smul_left, RCLike.conj_to_real, smul_apply,
      smul_eq_mul, ← inner_hilbertBasis ncBnat ℓ (ncBdual n)]
    change (ncSeq n * ⟪ncBnat 0, ncBnat k⟫_ℝ) * (ncSeq n * ⟪ncBdual ℓ, ncBdual n⟫_ℝ) = _
    rw [orthonormal_iff_ite.mp ncBnat.orthonormal 0 k,
      orthonormal_iff_ite.mp ncBdual.orthonormal ℓ n]
    by_cases hk : 0 = k <;> by_cases hℓ : ℓ = n
    · subst hk hℓ; simp [sq]
    · simp [hk, hℓ, Ne.symm hℓ]
    · simp [hk, hℓ, Ne.symm hk]
    · simp [hk, hℓ, Ne.symm hk]
  have hsum : Summable fun n : ℕ ↦
      geomHalfWeight n * ‖⟪targetOut geomHalfMeasure ncSys ncSource 0 n, ncBnat k⟫_ℝ *
        (auxOut geomHalfMeasure ncSys ncSource 0 n (ncBnat ℓ))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (geomHalfWeight_pos _).le (norm_nonneg _))
      (fun n ↦ ?_) ncSum_inv2
    rw [hterm n]
    by_cases hkn : k = 0 ∧ n = ℓ
    · rcases hkn with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Real.norm_of_nonneg (sq_nonneg _), ncSeq_sq]
      exact le_rfl
    · simp only [hkn, ↓reduceIte, norm_zero, mul_zero]; positivity
  rw [integral_geomHalf_eq_tsum hsum]
  simp_rw [hterm]
  by_cases hk : k = 0
  · subst hk
    simp only [true_and, ↓reduceIte, mul_ite, mul_zero]
    rw [tsum_eq_single ℓ (fun n hn ↦ by simp [hn])]
    simp only [↓reduceIte, ncSeq_sq]
  · simp [hk]

private lemma nc_coordCovOp_single (k k' ℓ ℓ' : ℕ) :
    ⟪lp.single 2 (k, ℓ) (1 : ℝ),
        coordCovOp geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat
          (lp.single 2 (k', ℓ') (1 : ℝ))⟫_ℝ =
      if k = k' ∧ ℓ = ℓ' then ((ℓ : ℝ) + 1)⁻¹ ^ 2 else 0 := by
  rw [inner_coordCovOp_single]
  by_cases hk : k = k'
  · subst hk; simp only [↓reduceIte]
    have hterm (n : ℕ) :
        (auxOut geomHalfMeasure ncSys ncSource 0 n (ncBnat ℓ)) *
            (auxOut geomHalfMeasure ncSys ncSource 0 n (ncBnat ℓ')) =
          if n = ℓ ∧ ℓ = ℓ' then ncSeq n ^ 2 else 0 := by
      rw [ncSource_auxOut n, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ← inner_hilbertBasis ncBnat ℓ (ncBdual n), ← inner_hilbertBasis ncBnat ℓ' (ncBdual n)]
      change (ncSeq n * ⟪ncBdual ℓ, ncBdual n⟫_ℝ) * (ncSeq n * ⟪ncBdual ℓ', ncBdual n⟫_ℝ) = _
      rw [orthonormal_iff_ite.mp ncBdual.orthonormal ℓ n,
        orthonormal_iff_ite.mp ncBdual.orthonormal ℓ' n]
      by_cases h1 : ℓ = n <;> by_cases h2 : ℓ' = n
      · subst h1 h2; simp [sq]
      · subst h1; simp [h2, Ne.symm h2]
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, Ne.symm h1]
    have hsum : Summable fun n : ℕ ↦
        geomHalfWeight n * ‖(auxOut geomHalfMeasure ncSys ncSource 0 n (ncBnat ℓ)) *
          (auxOut geomHalfMeasure ncSys ncSource 0 n (ncBnat ℓ'))‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (geomHalfWeight_pos _).le (norm_nonneg _))
        (fun n ↦ ?_) ncSum_inv2
      rw [hterm n]
      by_cases hn : n = ℓ ∧ ℓ = ℓ'
      · rcases hn with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, Real.norm_of_nonneg (sq_nonneg _), ncSeq_sq]
        exact le_rfl
      · simp only [hn, ↓reduceIte, norm_zero, mul_zero]; positivity
    rw [integral_geomHalf_eq_tsum hsum]
    simp_rw [hterm]
    by_cases hℓ : ℓ = ℓ'
    · subst hℓ
      simp only [and_true, ↓reduceIte, mul_ite, mul_zero]
      rw [tsum_eq_single ℓ (fun n hn ↦ by simp [hn])]
      simp only [↓reduceIte, ncSeq_sq]
    · simp [hℓ]
  · simp [hk]

private lemma nc_coordCovOp_apply (v : ℓ²(ℕ × ℕ, ℝ)) (k ℓ : ℕ) :
    coordCovOp geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat v (k, ℓ) =
      ((ℓ : ℝ) + 1)⁻¹ ^ 2 * v (k, ℓ) := by
  let M := coordCovOp geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat
  let ep : ℓ²(ℕ × ℕ, ℝ) := lp.single 2 (k, ℓ) (1 : ℝ)
  have hinner : M v (k, ℓ) = ⟪ep, M v⟫_ℝ := by simp [ep, lp.inner_single_left]
  have hsum : HasSum (fun p : ℕ × ℕ ↦ v p • lp.single 2 p (1 : ℝ)) v := by
    refine (lp.hasSum_single (E := fun _ : ℕ × ℕ ↦ ℝ) ENNReal.ofNat_ne_top v).congr_fun
      fun p ↦ lp.ext (funext fun q ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, lp.single_apply]
        by_cases h : q = p
        · subst h; simp
        · simp [h])
  have hMsum : HasSum (fun p : ℕ × ℕ ↦ ⟪ep, M (v p • lp.single 2 p (1 : ℝ))⟫_ℝ) ⟪ep, M v⟫_ℝ :=
    (hsum.mapL M).mapL (innerSL ℝ ep)
  have hterm (p : ℕ × ℕ) :
      ⟪ep, M (v p • lp.single 2 p (1 : ℝ))⟫_ℝ =
        if p = (k, ℓ) then ((ℓ : ℝ) + 1)⁻¹ ^ 2 * v (k, ℓ) else 0 := by
    rw [map_smul, inner_smul_right, nc_coordCovOp_single k p.1 ℓ p.2]
    rcases p with ⟨k', ℓ'⟩
    by_cases hp : (k', ℓ') = (k, ℓ)
    · rcases hp with ⟨rfl, rfl⟩; simp [mul_comm]
    · have hne : ¬ (k = k' ∧ ℓ = ℓ') := fun ⟨h1, h2⟩ ↦ hp (by simp [h1, h2])
      simp [hp, hne]
  rw [hinner]
  refine hMsum.unique ?_
  refine (hasSum_ite_eq (k, ℓ) (((ℓ : ℝ) + 1)⁻¹ ^ 2 * v (k, ℓ))).congr_fun fun p ↦ ?_
  rw [hterm p]

private lemma nc_mem_closure_range :
    coordRHS geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat ∈
      closure (Set.range (coordCovOp geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat)) := by
  let M := coordCovOp geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat
  let b := coordRHS geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  let u (N : ℕ) : ℓ²(ℕ × ℕ, ℝ) := ∑ n ∈ Finset.range N, lp.single 2 (0, n) (1 : ℝ)
  have hdiff (N : ℕ) (p : ℕ × ℕ) :
      (b - M (u N)) p = if p.1 = 0 ∧ N ≤ p.2 then ((p.2 : ℝ) + 1)⁻¹ ^ 2 else 0 := by
    rcases p with ⟨k, ℓ⟩
    rw [lp.coeFn_sub, Pi.sub_apply, nc_coordCovOp_apply, nc_coordRHS_apply k ℓ]
    have hu : u N (k, ℓ) = if k = 0 ∧ ℓ < N then 1 else 0 := by
      dsimp only [u]
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp_rw [lp.single_apply]
      by_cases hk : k = 0
      · subst hk; simp only [true_and]
        by_cases hlt : ℓ < N
        · simp only [hlt, ↓reduceIte]; rw [Finset.sum_eq_single ℓ]
          · simp
          · intro m _ hmℓ; simp [Prod.mk.injEq, hmℓ]
          · intro hmem; exact absurd (Finset.mem_range.2 hlt) hmem
        · simp only [hlt, ↓reduceIte]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hm_ne : m ≠ ℓ := fun hmeq ↦ hlt (hmeq ▸ Finset.mem_range.1 hm)
          simp [Prod.mk.injEq, hm_ne]
      · simp only [hk, false_and, ↓reduceIte]
        exact Finset.sum_eq_zero fun m _ ↦ by simp [Prod.mk.injEq, Ne.symm hk]
    rw [hu]
    by_cases hk : k = 0
    · subst hk; simp only [true_and, ↓reduceIte]
      by_cases hlt : ℓ < N <;> simp [hlt]
    · simp [hk]
  have h4 : Summable fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ 4 := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 4))
    refine h.congr fun m ↦ ?_; push_cast; simp [inv_pow]
  have heq (N : ℕ) : ‖b - M (u N)‖ ^ 2 = ∑' m : ℕ, ((m + N : ℕ) + 1 : ℝ)⁻¹ ^ 4 := by
    have hp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b - M (u N))
    rw [ENNReal.toReal_ofNat, Real.rpow_two] at hp
    have hs : Summable fun p : ℕ × ℕ ↦ ‖(b - M (u N)) p‖ ^ 2 := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (b - M (u N)).2
    have hswap : (∑' p : ℕ × ℕ, ‖(b - M (u N)) p‖ ^ 2) =
        ∑' p : ℕ × ℕ, ‖(b - M (u N)) (p.2, p.1)‖ ^ 2 :=
      ((Equiv.prodComm ℕ ℕ).tsum_eq fun p : ℕ × ℕ ↦ ‖(b - M (u N)) p‖ ^ 2).symm
    have hs' : Summable fun p : ℕ × ℕ ↦ ‖(b - M (u N)) (p.2, p.1)‖ ^ 2 :=
      (Equiv.prodComm ℕ ℕ).summable_iff.2 hs
    have hprod : (∑' p : ℕ × ℕ, ‖(b - M (u N)) p‖ ^ 2) =
        ∑' m : ℕ, if N ≤ m then ((m : ℝ) + 1)⁻¹ ^ 4 else 0 := by
      rw [hswap, hs'.tsum_prod' fun m ↦ hs.comp_injective (fun _ _ h ↦ (Prod.ext_iff.1 h).1)]
      refine tsum_congr fun m ↦ ?_
      change (∑' k : ℕ, ‖(b - M (u N)) (k, m)‖ ^ 2) = _
      have hrow : (fun k : ℕ ↦ ‖(b - M (u N)) (k, m)‖ ^ 2) =
          fun k ↦ if k = 0 then (if N ≤ m then ((m : ℝ) + 1)⁻¹ ^ 4 else 0) else 0 := by
        ext k; rw [hdiff N (k, m)]
        by_cases hk : k = 0
        · subst hk; by_cases hm : N ≤ m <;> simp [hm]; ring
        · simp [hk]
      rw [hrow, tsum_ite_eq]
    have hs_if : Summable fun m : ℕ ↦ if N ≤ m then ((m : ℝ) + 1)⁻¹ ^ 4 else 0 :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) h4
    have hs_split := hs_if.sum_add_tsum_nat_add N
    have hfin0 : ∑ m ∈ Finset.range N, (if N ≤ m then ((m : ℝ) + 1)⁻¹ ^ 4 else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by simp [not_le.2 (Finset.mem_range.1 hm)]
    rw [hfin0, zero_add] at hs_split
    calc ‖b - M (u N)‖ ^ 2 = ∑' p : ℕ × ℕ, ‖(b - M (u N)) p‖ ^ 2 := by
          simpa [Real.rpow_two] using hp
      _ = ∑' m : ℕ, if N ≤ m then ((m : ℝ) + 1)⁻¹ ^ 4 else 0 := hprod
      _ = ∑' m : ℕ, if N ≤ m + N then (((m + N : ℕ) : ℝ) + 1)⁻¹ ^ 4 else 0 := hs_split.symm
      _ = ∑' m : ℕ, ((m + N : ℕ) + 1 : ℝ)⁻¹ ^ 4 := tsum_congr fun m ↦ by
          simp [Nat.le_add_left N m]
  have htend : Tendsto (fun N : ℕ ↦ ‖b - M (u N)‖ ^ 2) atTop (𝓝 0) := by
    refine ((tendsto_sum_nat_add (f := fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ 4)).congr fun N ↦
      tsum_congr fun m ↦ by push_cast; ring).congr fun N ↦ (heq N).symm
  have htend_norm : Tendsto (fun N : ℕ ↦ ‖b - M (u N)‖) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp htend
    rw [Real.sqrt_zero] at hs
    exact hs.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 htend_norm ε hε)
  refine ⟨u N, ?_⟩
  have hN' : ‖b - M (u N)‖ < ε := by
    have hd := hN N (le_refl N)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
  change dist b (M (u N)) < ε
  rwa [dist_eq_norm]

private lemma nc_not_mem_range :
    coordRHS geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat ∉
      Set.range (coordCovOp geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat) := by
  rintro ⟨v, hv⟩
  have hv0 (ℓ : ℕ) : v (0, ℓ) = 1 := by
    have h1 : coordCovOp geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat v (0, ℓ) =
        coordRHS geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat (0, ℓ) :=
      congr_arg (fun w : ℓ²(ℕ × ℕ, ℝ) ↦ w (0, ℓ)) hv
    rw [nc_coordCovOp_apply, nc_coordRHS_apply 0 ℓ] at h1
    simp only [↓reduceIte] at h1
    exact mul_left_cancel₀ (by positivity : ((ℓ : ℝ) + 1)⁻¹ ^ 2 ≠ 0) (h1.trans (mul_one _).symm)
  have hv_sum : Summable fun p : ℕ × ℕ ↦ ‖v p‖ ^ 2 := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 v.2
  have hconst : Summable fun _ : ℕ ↦ (1 : ℝ) :=
    (hv_sum.comp_injective (fun _ _ h ↦ (Prod.ext_iff.1 h).2 :
      Function.Injective (fun ℓ : ℕ ↦ (0, ℓ)))).congr fun ℓ ↦ by simp [hv0 ℓ]
  exact one_ne_zero ((summable_const_iff (a := (1 : ℝ))).1 hconst)

/-- Counterexample to Corollary 3.2(iii) (`SIMA__11_.tex`, `arXiv:2602.03330v2`): when
$\mathrm{ran}(C_{XX})$ is not closed, there exist a
probability space $(\Omega, \mu)$, $\mathbb{H}_o = \mathsf{H} = \ell^2(\mathbb{N}, \mathbb{R})$, a
representation system `sys`, and $A \in \mathcal{V}$ such that
$C_{XY} \in \overline{\mathrm{ran}(C_{XX})}$, yet $C_{XY} \notin \mathrm{ran}(C_{XX})$ and no
cost minimizer $T \in \mathcal{HS}(\mathsf{H}^*, \mathbb{H}_o)$ exists. -/
theorem exists_counterexample_nonclosed_range_minimizer :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (sys : RepresentationSystem ℓ²(ℕ, ℝ) ℓ²(ℕ, ℝ) (StrongDual ℝ ℓ²(ℕ, ℝ)) 2)
      (A : SourceSpace Ω ℓ²(ℕ, ℝ) μ 2),
      crossDual μ sys A 0 ∈ closure (Set.range (normalOpDual μ sys A 0)) ∧
        crossDual μ sys A 0 ∉ Set.range (normalOpDual μ sys A 0) ∧
        ¬ ∃ T : HilbertSchmidtOp ℝ (StrongDual ℝ ℓ²(ℕ, ℝ)) ℓ²(ℕ, ℝ),
          IsCostMinimizer μ sys A 0 T := by
  let Φ := HilbertSchmidtOp.matrixEquiv (hilbertBasis ncBnat) ncBnat
  let M := coordCovOp geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat
  let b := coordRHS geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat
  have hnorm_clos :
      crossDual geomHalfMeasure ncSys ncSource 0 ∈
        closure (Set.range (normalOpDual geomHalfMeasure ncSys ncSource 0)) := by
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨v, hy⟩ := Metric.mem_closure_range_iff.mp nc_mem_closure_range ε hε
    have hy' : ‖b - M v‖ < ε := by
      change dist b (M v) < ε at hy
      rwa [dist_eq_norm] at hy
    refine ⟨Φ.symm v, ?_⟩
    rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (b - M v)) fun η ↦ ?_).trans_lt hy'
    rw [sub_apply]
    have hval :
        crossDual geomHalfMeasure ncSys ncSource 0 η -
          normalOpDual geomHalfMeasure ncSys ncSource 0 (Φ.symm v) η = ⟪Φ η, b - M v⟫_ℝ := by
      rw [← quadForm_def, ← linearForm_def, quadForm_symm,
        quadForm_eq_inner_coordCovOp geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat,
        linearForm_eq_inner_coordRHS geomHalfMeasure ncSys ncSource 0 ncBnat ncBnat]
      change ⟪Φ η, b⟫_ℝ - ⟪Φ η, M (Φ (Φ.symm v))⟫_ℝ = ⟪Φ η, b - M v⟫_ℝ
      rw [Φ.apply_symm_apply, inner_sub_right]
    rw [hval]
    exact (abs_real_inner_le_norm (Φ η) (b - M v)).trans <| by
      rw [Φ.norm_map, mul_comm]
  have hnorm_not :
      crossDual geomHalfMeasure ncSys ncSource 0 ∉
        Set.range (normalOpDual geomHalfMeasure ncSys ncSource 0) := fun hmem ↦
    nc_not_mem_range ((crossDual_mem_range_iff_coordRHS_mem_range geomHalfMeasure ncSys ncSource 0
      ncBnat ncBnat).1 hmem)
  exact ⟨ℕ, inferInstance, geomHalfMeasure, isProbabilityMeasure_geomHalf, ncSys, ncSource,
    hnorm_clos, hnorm_not,
    fun h ↦ hnorm_not ((exists_isCostMinimizer_iff_mem_range geomHalfMeasure ncSys ncSource 0).1 h)⟩

end InfiniteDimWitnesses

end Papers.arxiv_2602_03330

end
