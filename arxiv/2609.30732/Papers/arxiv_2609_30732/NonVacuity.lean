module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Yuchen Fang, Sen Na,
   "TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed
   Noise", arXiv:2609.30732, https://arxiv.org/abs/2609.30732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30732.CauchyTrajectory

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.MetricSpace.Polish

/-!
# Nonconvex Nonlinearly Constrained Infinite-Variance Witness for Theorem `thm:main`

Instantiates all hypotheses of Theorem `thm:main` (`IsRegularity`, `IsHeavyTailedOracle`,
`IsScheduleExponents`) jointly on a concrete `d = 2, m = 1` optimization problem with a nonconvex
smooth objective `f(x) = sin(x₀) + cos(x₁)` and a genuinely nonlinear curved equality constraint
`c(x) = x₀ - 1 + (1 / 4) sin(x₁)`, driven by i.i.d. draws from `heavyTailLaw` (`p = 3 / 2`,
`σ₀ > 0`, and **infinite second moment** `E[‖∇F - ∇f‖²] = ∞`) on an infinite product probability
space (`arXiv:2609.30732`).

## Main declarations

* **Infinite product sample space & natural iteration filtration**:
  `Papers.arxiv_2609_30732.HeavySampleSpace`, `Papers.arxiv_2609_30732.heavyMeasure`,
  `Papers.arxiv_2609_30732.heavyFiltration`.
* **Nonconvex smooth objective & nonlinear curved equality constraint**:
  `Papers.arxiv_2609_30732.witnessObj`, `Papers.arxiv_2609_30732.witnessConstr`,
  `Papers.arxiv_2609_30732.witnessProb`, `Papers.arxiv_2609_30732.witnessSchedule`,
  `Papers.arxiv_2609_30732.witnessTrajectory`,
  `Papers.arxiv_2609_30732.not_convexOn_witnessObj`,
  `Papers.arxiv_2609_30732.fderiv_witnessConstr_ne_const`.
* **Joint assumption verification & almost-sure KKT convergence witness**:
  `Papers.arxiv_2609_30732.isRegularity_witnessTrajectory`,
  `Papers.arxiv_2609_30732.isHeavyTailedOracle_witnessTrajectory`,
  `Papers.arxiv_2609_30732.isScheduleExponents_witnessSchedule`,
  `Papers.arxiv_2609_30732.exists_heavyTailed_nonconvex_trSsqp_convergence`.

## Source correspondence

* Algorithm 1, Assumptions 1–2, Remark 3.6, and Theorem 1.

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal Gradient InnerProductSpace Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2609_30732

section JointNonVacuityWitness

/-- Infinite product sample space `(ℕ × ℕ) → ℝ` (`StandardBorelSpace` via Polish product). -/
abbrev HeavySampleSpace : Type := (ℕ × ℕ) → ℝ

/-- Infinite product probability measure `∏_{(k, i)} heavyTailLaw`. -/
noncomputable def heavyMeasure : Measure HeavySampleSpace :=
  Measure.infinitePi fun _ : ℕ × ℕ ↦ heavyTailLaw

instance isProbabilityMeasure_heavyMeasure : IsProbabilityMeasure heavyMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ × ℕ ↦ heavyTailLaw))

@[irreducible]
private def heavySeq (k : ℕ) : MeasurableSpace HeavySampleSpace :=
  ⨆ (q : ℕ × ℕ) (_ : q.1 < k),
    MeasurableSpace.comap (fun ω : HeavySampleSpace ↦ ω q) inferInstance

private lemma heavySeq_def (k : ℕ) :
    heavySeq k =
      ⨆ (q : ℕ × ℕ) (_ : q.1 < k),
        MeasurableSpace.comap (fun ω : HeavySampleSpace ↦ ω q) inferInstance := by
  unfold heavySeq
  rfl

@[irreducible]
private def coordSigma (q : ℕ × ℕ) : MeasurableSpace HeavySampleSpace :=
  MeasurableSpace.comap (fun ω : HeavySampleSpace ↦ ω q) inferInstance

private lemma coordSigma_def (q : ℕ × ℕ) :
    coordSigma q = MeasurableSpace.comap (fun ω : HeavySampleSpace ↦ ω q) inferInstance := by
  unfold coordSigma
  rfl

private lemma coordSigma_le (q : ℕ × ℕ) :
    coordSigma q ≤ (inferInstance : MeasurableSpace HeavySampleSpace) := by
  rw [coordSigma_def]
  exact measurable_iff_comap_le.mp (measurable_pi_apply q)

@[irreducible]
private def setCoordSigma (S : Set (ℕ × ℕ)) : MeasurableSpace HeavySampleSpace :=
  ⨆ q ∈ S, MeasurableSpace.comap (fun ω : HeavySampleSpace ↦ ω q) inferInstance

private lemma setCoordSigma_def (S : Set (ℕ × ℕ)) :
    setCoordSigma S =
      ⨆ q ∈ S, MeasurableSpace.comap (fun ω : HeavySampleSpace ↦ ω q) inferInstance := by
  unfold setCoordSigma
  rfl

private lemma setCoordSigma_le (S : Set (ℕ × ℕ)) :
    setCoordSigma S ≤ (inferInstance : MeasurableSpace HeavySampleSpace) := by
  rw [setCoordSigma_def]
  exact iSup_le fun q ↦ iSup_le fun _ ↦ measurable_iff_comap_le.mp (measurable_pi_apply q)

/-- Natural iteration filtration `ℱ_k = σ(ω(r, j) : r < k, j ∈ ℕ)` on `HeavySampleSpace`. -/
noncomputable def heavyFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace HeavySampleSpace) where
  seq := heavySeq
  mono' _ _ hk := by
    rw [heavySeq_def, heavySeq_def]
    exact iSup_le fun q ↦ iSup_le fun hq ↦
      le_iSup₂_of_le q (lt_of_lt_of_le hq hk) le_rfl
  le' _ := by
    rw [heavySeq_def]
    exact iSup_le fun q ↦ iSup_le fun _ ↦
      measurable_iff_comap_le.mp (measurable_pi_apply q)

/-- Nonconvex smooth objective `f(x) = sin(x₀) + cos(x₁)` on `ℝ²`. -/
noncomputable def witnessObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x.ofLp 0) + Real.cos (x.ofLp 1)

theorem witnessObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessObj x = Real.sin (x.ofLp 0) + Real.cos (x.ofLp 1) := by rfl

/-- Nonlinear curved equality constraint `c(x) = (x₀ - 1 + (1 / 4) sin(x₁))` on `ℝ²` (`m = 1`). -/
noncomputable def witnessConstr (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x.ofLp 0 - 1 + (1 / 4 : ℝ) * Real.sin (x.ofLp 1)]

theorem witnessConstr_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessConstr x = WithLp.toLp 2 ![x.ofLp 0 - 1 + (1 / 4 : ℝ) * Real.sin (x.ofLp 1)] := by rfl

/-- Additive heavy-tailed stochastic gradient oracle
`∇F(x; ξ) = ![cos(x₀), -sin(x₁)] + ![0, ξ]`. -/
noncomputable def witnessGradF (x : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (x.ofLp 0), -Real.sin (x.ofLp 1) + ξ]

theorem witnessGradF_def (x : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    witnessGradF x ξ = WithLp.toLp 2 ![Real.cos (x.ofLp 0), -Real.sin (x.ofLp 1) + ξ] := by rfl

/-- Concrete equality-constrained stochastic optimization problem (`d = 2, m = 1`). -/
noncomputable def witnessProb : EqualityConstrainedStochOpt 2 1 ℝ where
  f := witnessObj
  c := witnessConstr
  gradF := witnessGradF

@[simp] theorem witnessProb_f : witnessProb.f = witnessObj := by rfl
@[simp] theorem witnessProb_c : witnessProb.c = witnessConstr := by rfl
@[simp] theorem witnessProb_gradF : witnessProb.gradF = witnessGradF := by rfl

/-- Universal online schedule (`a₁ = 1, a₂ = 1 / 2, a₃ = 0, N₀ = 1`). -/
noncomputable def witnessSchedule : TrSsqpSchedule where
  θ := 1 / 2
  η := 1
  Δ₀ := 1
  ν₀ := 1
  N₀ := 1
  a₁ := 1
  a₂ := 1 / 2
  a₃ := 0
  hθ_pos := by norm_num
  hθ_lt := by norm_num
  hη_pos := by norm_num
  hη_le := le_rfl
  hΔ₀_pos := zero_lt_one
  hν₀_pos := zero_lt_one
  hν₀_le := le_rfl
  hN₀_ge := le_rfl
  ha₁_pos := zero_lt_one
  ha₂_pos := by norm_num
  ha₃_nonneg := le_rfl

@[simp] theorem witnessSchedule_a₁ : witnessSchedule.a₁ = 1 := by rfl
@[simp] theorem witnessSchedule_a₂ : witnessSchedule.a₂ = 1 / 2 := by rfl
@[simp] theorem witnessSchedule_a₃ : witnessSchedule.a₃ = 0 := by rfl

/-- Infeasible, non-stationary initial iterate `x₀ = ![0, π / 4]`. -/
noncomputable def witnessX0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, Real.pi / 4]

theorem witnessX0_def : witnessX0 = WithLp.toLp 2 ![0, Real.pi / 4] := by rfl

/-- Genuine nonconvexity of `witnessObj` on `ℝ²`. -/
theorem not_convexOn_witnessObj : ¬ ConvexOn ℝ Set.univ witnessObj := by
  intro hconv
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -Real.pi]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.pi]
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [a, b]
  have hineq := hconv.2 (Set.mem_univ a) (Set.mem_univ b)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hineq
  simp only [smul_eq_mul] at hineq
  have hf0 : witnessObj 0 = 1 := by simp [witnessObj_def]
  have hfa : witnessObj a = -1 := by simp [witnessObj_def, a]
  have hfb : witnessObj b = -1 := by simp [witnessObj_def, b]
  linarith

private lemma hasFDerivAt_witnessObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt witnessObj
      (Real.cos (x.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
        Real.sin (x.ofLp 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y.ofLp 0))
      (Real.cos (x.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hc := (Real.hasDerivAt_sin (x.ofLp 0)).hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (x.ofLp 0))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) =
        Real.cos (x.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by
      ext v; simp [mul_comm]
    rw [hclm] at hc
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y.ofLp 1))
      ((-Real.sin (x.ofLp 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hc := (Real.hasDerivAt_cos (x.ofLp 1)).hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (x.ofLp 1))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
        (-Real.sin (x.ofLp 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
      ext v; simp [mul_comm]
    rw [hclm] at hc
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsum := h0.add h1
  rw [neg_smul, ← sub_eq_add_neg] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ witnessObj_def y)

theorem gradient_witnessObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient witnessObj x = WithLp.toLp 2 ![Real.cos (x.ofLp 0), -Real.sin (x.ofLp 1)] := by
  apply ext_inner_right ℝ
  intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_witnessObj x).fderiv]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp
  ring

private noncomputable def witnessConstrDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
    ((1 / 4 : ℝ) * Real.cos (x.ofLp 1)) •
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
    (WithLp.toLp 2 ![1])

private lemma hasFDerivAt_witnessConstr (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt witnessConstr (witnessConstrDeriv x) x := by
  let linOne : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 ![1])
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 - 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := by
    have hs := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) x)
    rw [sub_zero] at hs
    exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y.ofLp 1))
      (Real.cos (x.ofLp 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hc := (Real.hasDerivAt_sin (x.ofLp 1)).hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (x.ofLp 1))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
        Real.cos (x.ofLp 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
      ext v; simp [mul_comm]
    rw [hclm] at hc
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * Real.sin (y.ofLp 1))
      (((1 / 4 : ℝ) * Real.cos (x.ofLp 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hc := hsin.const_smul (1 / 4 : ℝ)
    rw [smul_smul] at hc
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [smul_eq_mul])
  have hcomp := linOne.hasFDerivAt.comp x (h0.add h1)
  have hclm : linOne.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        ((1 / 4 : ℝ) * Real.cos (x.ofLp 1)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) =
      witnessConstrDeriv x := by
    ext v i; fin_cases i
    simp [linOne, witnessConstrDeriv]
  rw [hclm] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  apply WithLp.ofLp_injective 2
  ext i; fin_cases i
  simp [witnessConstr_def, linOne]

/-- Genuine nonlinearity of the constraint manifold: `fderiv ℝ witnessConstr` is non-constant. -/
theorem fderiv_witnessConstr_ne_const :
    fderiv ℝ witnessConstr 0 ≠ fderiv ℝ witnessConstr (WithLp.toLp 2 ![0, Real.pi]) := by
  intro heq
  have hval := congrArg
    (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦
      (L (WithLp.toLp 2 ![0, 1])).ofLp 0) heq
  rw [(hasFDerivAt_witnessConstr 0).fderiv,
    (hasFDerivAt_witnessConstr (WithLp.toLp 2 ![0, Real.pi])).fderiv] at hval
  simp [witnessConstrDeriv] at hval
  norm_num at hval

theorem jacobianMatrix_witnessConstr (x : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix witnessConstr x =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
        if j = 0 then 1 else (1 / 4 : ℝ) * Real.cos (x.ofLp 1) := by
  rw [jacobianMatrix_def, (hasFDerivAt_witnessConstr x).fderiv]
  ext i j
  fin_cases i
  fin_cases j <;> simp [matrixOfCLM_apply, witnessConstrDeriv, EuclideanSpace.single]

theorem lipschitzOnWith_fderiv_witnessConstr :
    LipschitzOnWith 1 (fderiv ℝ witnessConstr) Set.univ := by
  refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
  change dist (fderiv ℝ witnessConstr x) (fderiv ℝ witnessConstr y) ≤ 1 * dist x y
  rw [one_mul, dist_eq_norm, dist_eq_norm,
    (hasFDerivAt_witnessConstr x).fderiv, (hasFDerivAt_witnessConstr y).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (x - y)) fun v ↦ ?_
  have happ : (witnessConstrDeriv x - witnessConstrDeriv y) v =
      (((1 / 4 : ℝ) * (Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1))) * v.ofLp 1) •
        (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i
    simp [witnessConstrDeriv]
    ring
  have hone_norm : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp
  rw [happ, norm_smul, hone_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_mul]
  have hc : |Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)| ≤ ‖x - y‖ :=
    (Real.abs_cos_sub_cos_le (x.ofLp 1) (y.ofLp 1)).trans
      (by simpa only [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using
        PiLp.norm_apply_le (x - y) (1 : Fin 2))
  have hv : |v.ofLp 1| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 2)
  have hquarter : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
  rw [hquarter]
  have hprod : |Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)| * |v.ofLp 1| ≤ ‖x - y‖ * ‖v‖ :=
    mul_le_mul hc hv (abs_nonneg _) (norm_nonneg _)
  linarith [mul_nonneg (norm_nonneg (x - y)) (norm_nonneg v)]

theorem hasGramBounds_witnessConstr (x : EuclideanSpace ℝ (Fin 2)) :
    HasGramBounds (jacobianMatrix witnessConstr x) 1 2 := by
  rw [hasGramBounds_iff, jacobianMatrix_witnessConstr]
  refine ⟨zero_lt_one, zero_lt_two, fun u ↦ ?_⟩
  simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
  have hc2_nn : 0 ≤ Real.cos (x.ofLp 1) ^ 2 := sq_nonneg _
  have hc2_le : Real.cos (x.ofLp 1) ^ 2 ≤ 1 := Real.cos_sq_le_one (x.ofLp 1)
  have hu2_nn : 0 ≤ (u 0) ^ 2 := sq_nonneg _
  constructor <;> nlinarith

private lemma continuous_uncurry_witnessGradF :
    Continuous (Function.uncurry witnessGradF) := by
  refine (PiLp.continuous_toLp 2 _).comp
    (continuous_pi <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  ·exact (Real.continuous_cos.comp
      ((continuous_apply (0 : Fin 2)).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_fst))).congr fun _ ↦ rfl
  · exact ((Real.continuous_sin.comp
      ((continuous_apply (1 : Fin 2)).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_fst))).neg.add continuous_snd).congr
      fun _ ↦ rfl

private lemma measurable_witnessConstr : Measurable witnessProb.c := by
  rw [witnessProb_c]
  have hc_cont : Continuous witnessConstr := by
    refine ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi <| Fin.forall_fin_one.mpr ?_)).congr fun x ↦ (witnessConstr_def x).symm
    exact ((((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).sub
      continuous_const).add
      (continuous_const.mul (Real.continuous_sin.comp
        ((continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 _))))).congr fun _ ↦ rfl
  exact hc_cont.measurable

private lemma measurable_jacobianMatrix_witnessConstr :
    Measurable (jacobianMatrix witnessProb.c) := by
  rw [witnessProb_c]
  refine Measurable.of_eval_matrix _ (Fin.forall_fin_one.mpr <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · have h0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        jacobianMatrix witnessConstr x 0 0) = fun _ ↦ (1 : ℝ) := by
      funext x
      rw [jacobianMatrix_witnessConstr]
      simp
    rw [h0]
    exact measurable_const
  · have h1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        jacobianMatrix witnessConstr x 0 1) =
        fun x ↦ (1 / 4 : ℝ) * Real.cos (x.ofLp 1) := by
      funext x
      rw [jacobianMatrix_witnessConstr]
      simp
    rw [h1]
    exact (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)))).measurable

/-- Constructive Cauchy-point sample-path trajectory on `(HeavySampleSpace, heavyMeasure)`. -/
noncomputable def witnessTrajectory :
    TrSsqpTrajectory witnessProb witnessSchedule HeavySampleSpace heavyMeasure heavyFiltration :=
  cauchyTrajectory witnessProb witnessSchedule heavyMeasure heavyFiltration
    witnessX0 0
    (fun k i ω ↦ ω (k, i.1))
    (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (κ₁ := 1) (κ₂ := 2)
    measurable_witnessConstr
    measurable_jacobianMatrix_witnessConstr
    (by rw [witnessProb_gradF]; exact continuous_uncurry_witnessGradF.measurable)
    (by rw [witnessProb_c]; exact hasGramBounds_witnessConstr)
    (fun k i ↦ by
      change Measurable[heavySeq (k + 1)] (fun ω : HeavySampleSpace ↦ ω (k, i.1))
      rw [heavySeq_def]
      exact measurable_iff_comap_le.mpr
        (le_iSup₂_of_le (k, i.1) (Nat.lt_succ_self k) le_rfl))
    (fun k ↦ @measurable_const _ _ _ (heavyFiltration (k + 1)) 1)

@[simp]
theorem witnessTrajectory_x₀ : witnessTrajectory.x₀ = witnessX0 := by
  unfold witnessTrajectory
  exact cauchyTrajectory_x₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _

@[simp]
theorem witnessTrajectory_ξ :
    witnessTrajectory.ξ = fun k i (ω : HeavySampleSpace) ↦ ω (k, i.1) := by
  unfold witnessTrajectory
  exact cauchyTrajectory_ξ _ _ _ _ _ _ _ _ _ _ _ _ _ _

@[simp]
theorem witnessTrajectory_B :
    witnessTrajectory.B = fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold witnessTrajectory
  exact cauchyTrajectory_B _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Trajectory-uniform constraint bound `κ_c > 0` for `witnessTrajectory`. -/
noncomputable def witnessKappaC : ℝ :=
  ‖witnessConstr witnessX0‖ +
    (1 / 2 : ℝ) * (∑' j : ℕ, scheduleRadius witnessSchedule.Δ₀ witnessSchedule.a₁ j ^ 2) + 1

theorem witnessKappaC_def :
    witnessKappaC =
      ‖witnessConstr witnessX0‖ +
        (1 / 2 : ℝ) * (∑' j : ℕ, scheduleRadius witnessSchedule.Δ₀ witnessSchedule.a₁ j ^ 2) + 1 :=
  by rfl

theorem witnessKappaC_pos : 0 < witnessKappaC := by
  have h1 : 0 ≤ ‖witnessConstr witnessX0‖ := norm_nonneg _
  have h2 : 0 ≤ ∑' j : ℕ, scheduleRadius witnessSchedule.Δ₀ witnessSchedule.a₁ j ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  rw [witnessKappaC_def]
  linarith

/-- Global regularity (`IsRegularity`) holds for `witnessTrajectory`. -/
theorem isRegularity_witnessTrajectory :
    IsRegularity witnessTrajectory Set.univ (-2) 1 1 1 witnessKappaC 2 1 2 := by
  rw [isRegularity_iff]
  refine ⟨isOpen_univ, convex_univ, (fun _ _ ↦ Set.mem_univ _),
    (fun z _ ↦ ?_), (fun z _ ↦ ?_), zero_lt_one, ?_,
    (fun z _ ↦ ?_), ?_,
    zero_lt_one, witnessKappaC_pos, zero_lt_two, zero_lt_one, zero_lt_two,
    (fun k ω ↦ ?_), (fun k ω ↦ ?_), (fun k ω ↦ ?_),
    (fun _ _ ↦ ?_)⟩
  · rw [witnessProb_f]; exact (hasFDerivAt_witnessObj z).differentiableAt
  · rw [witnessProb_f, witnessObj_def]
    linarith [Real.neg_one_le_sin (z.ofLp 0), Real.neg_one_le_cos (z.ofLp 1)]
  · rw [witnessProb_f]
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    change dist (gradient witnessObj x) (gradient witnessObj y) ≤ 1 * dist x y
    rw [one_mul, dist_eq_norm, dist_eq_norm, gradient_witnessObj, gradient_witnessObj]
    have hsq : ‖(WithLp.toLp 2 ![Real.cos (x.ofLp 0), -Real.sin (x.ofLp 1)] :
          EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![Real.cos (y.ofLp 0), -Real.sin (y.ofLp 1)]‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      have hc := Real.abs_cos_sub_cos_le (x.ofLp 0) (y.ofLp 0)
      have hs := Real.abs_sin_sub_sin_le (x.ofLp 1) (y.ofLp 1)
      have hc2 : (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)) ^ 2 ≤
          (x.ofLp 0 - y.ofLp 0) ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hc
      have hs2 : (-Real.sin (x.ofLp 1) - -Real.sin (y.ofLp 1)) ^ 2 ≤
          (x.ofLp 1 - y.ofLp 1) ^ 2 := by
        have hneg : |-Real.sin (x.ofLp 1) - -Real.sin (y.ofLp 1)| =
            |Real.sin (x.ofLp 1) - Real.sin (y.ofLp 1)| := by
          rw [← abs_neg]; ring_nf
        have h1 := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hneg.trans_le hs)
        simpa only [sq_abs] using h1
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rw [witnessProb_c]; exact (hasFDerivAt_witnessConstr z).differentiableAt
  · rw [witnessProb_c]; exact lipschitzOnWith_fderiv_witnessConstr
  · rw [witnessTrajectory_B, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖(WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp) :
      EuclideanSpace ℝ (Fin 2))‖ ≤ 1 * ‖v‖
    rw [one_mulVec, WithLp.toLp_ofLp, one_mul]
  · have ha₁ : (1 / 2 : ℝ) < witnessSchedule.a₁ := by rw [witnessSchedule_a₁]; norm_num
    have hbound := norm_constraint_le_of_lipschitzOnWith witnessTrajectory
      (by rw [witnessProb_c]; exact fun z ↦ (hasFDerivAt_witnessConstr z).differentiableAt)
      (by rw [witnessProb_c]; exact lipschitzOnWith_fderiv_witnessConstr)
      (by rw [witnessProb_c]; exact hasGramBounds_witnessConstr)
      ha₁ k ω
    rw [witnessProb_c, witnessTrajectory_x₀, NNReal.coe_one] at hbound
    rw [witnessProb_c, witnessKappaC_def]
    linarith
  · rw [witnessProb_f, gradient_witnessObj]
    have hsq : ‖(WithLp.toLp 2 ![Real.cos ((witnessTrajectory.x k ω).ofLp 0),
        -Real.sin ((witnessTrajectory.x k ω).ofLp 1)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.cos_sq_le_one ((witnessTrajectory.x k ω).ofLp 0),
        Real.sin_sq_le_one ((witnessTrajectory.x k ω).ofLp 1)]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_two).mp hsq
  · rw [witnessProb_c]; exact hasGramBounds_witnessConstr _

/-- Strictly positive heavy-tailed scale `σ₀ = (E[|ξ|^{3/2}])^{2/3} > 0`. -/
noncomputable def witnessSigma0 : ℝ :=
  (∫ z : ℝ, |z| ^ (3 / 2 : ℝ) ∂heavyTailLaw) ^ (2 / 3 : ℝ)

theorem witnessSigma0_def :
    witnessSigma0 = (∫ z : ℝ, |z| ^ (3 / 2 : ℝ) ∂heavyTailLaw) ^ (2 / 3 : ℝ) := by rfl

theorem witnessSigma0_pos : 0 < witnessSigma0 := by
  rw [witnessSigma0_def]
  exact Real.rpow_pos_of_pos integrable_rpow_three_halves_heavyTailLaw.2 (2 / 3 : ℝ)

private lemma indep_setCoordSigma_heavyFiltration (k : ℕ) (S : Set (ℕ × ℕ))
    (hS : ∀ q ∈ S, q.1 = k) :
    Indep (setCoordSigma S) (heavyFiltration k) heavyMeasure := by
  have hiid : iIndepFun (fun (q : ℕ × ℕ) (ω : HeavySampleSpace) ↦ ω q) heavyMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ heavyTailLaw) (X := fun _ z ↦ z)
      (fun _ ↦ measurable_id)
  have hdisj : Disjoint S {q : ℕ × ℕ | q.1 < k} := by
    rw [Set.disjoint_left]
    intro q hqS hqlt
    exact Nat.ne_of_lt hqlt (hS q hqS)
  change Indep (setCoordSigma S) (heavySeq k) heavyMeasure
  rw [setCoordSigma_def, heavySeq_def]
  exact indep_iSup_of_disjoint
    (fun q ↦ measurable_iff_comap_le.mp (measurable_pi_apply q)) hiid hdisj

private lemma indep_coordSigma_heavyFiltration (k j : ℕ) :
    Indep (coordSigma (k, j)) (heavyFiltration k) heavyMeasure := by
  have h := indep_setCoordSigma_heavyFiltration k {(k, j)} (fun _ hq ↦ congrArg Prod.fst hq)
  rw [setCoordSigma_def, _root_.iSup_singleton, ← coordSigma_def] at h
  exact h

private lemma map_coord_heavyMeasure (q : ℕ × ℕ) :
    heavyMeasure.map (fun ω : HeavySampleSpace ↦ ω q) = heavyTailLaw :=
  Measure.infinitePi_map_eval (μ := fun _ : ℕ × ℕ ↦ heavyTailLaw) q

private noncomputable def noiseEmbedCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 ![0, 1])

private lemma noiseEmbedCLM_apply (z : ℝ) :
    noiseEmbedCLM z = WithLp.toLp 2 ![0, z] := by
  apply WithLp.ofLp_injective 2
  ext j; fin_cases j <;> simp [noiseEmbedCLM]

private lemma norm_noiseEmbedCLM (z : ℝ) : ‖noiseEmbedCLM z‖ = |z| := by
  rw [noiseEmbedCLM_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq_eq_abs]

/-- Heavy-tailed oracle hypotheses (`IsHeavyTailedOracle`) hold for `witnessTrajectory` with
`p = 3 / 2` and `σ₀ = witnessSigma0 > 0`. -/
theorem isHeavyTailedOracle_witnessTrajectory :
    IsHeavyTailedOracle witnessTrajectory heavyTailLaw (3 / 2) witnessSigma0 := by
  have hgradF_meas : Measurable (Function.uncurry witnessProb.gradF) := by
    rw [witnessProb_gradF]
    exact continuous_uncurry_witnessGradF.measurable
  have hdiff_eq : ∀ (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ),
      witnessProb.gradF x z - gradient witnessProb.f x = noiseEmbedCLM z := by
    intro x z
    rw [witnessProb_gradF, witnessProb_f, gradient_witnessObj, witnessGradF_def,
      noiseEmbedCLM_apply]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp
  rw [isHeavyTailedOracle_iff]
  refine ⟨isProbabilityMeasure_heavyTailLaw, by norm_num, by norm_num, witnessSigma0_pos.le,
    hgradF_meas, fun k ↦ ?_⟩
  have hcond_ind : ∀ (i : Fin (scheduleBatch witnessSchedule.N₀ witnessSchedule.a₃ k))
      {B : Set ℝ} (hB : MeasurableSet B),
      heavyMeasure[(witnessTrajectory.ξ k i ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
          heavyFiltration k] =ᵐ[heavyMeasure]
        fun _ ↦ (heavyTailLaw B).toReal := fun i {B} hB ↦ by
    rw [witnessTrajectory_ξ]
    have hmeas_ind : Measurable[coordSigma (k, i.1)]
        (((fun ω : HeavySampleSpace ↦ ω (k, i.1)) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) := by
      refine Measurable.indicator (@measurable_const _ _ _ (coordSigma (k, i.1)) 1) ?_
      rw [coordSigma_def]
      exact ⟨B, hB, rfl⟩
    have hce := condExp_indep_eq (coordSigma_le (k, i.1)) (heavyFiltration.le k)
      hmeas_ind.stronglyMeasurable (indep_coordSigma_heavyFiltration k i.1)
    refine hce.trans (ae_of_all _ fun _ ↦ ?_)
    dsimp only
    have hind_eq : (((fun ω : HeavySampleSpace ↦ ω (k, i.1)) ⁻¹' B).indicator
          (fun _ : HeavySampleSpace ↦ (1 : ℝ))) =
        ((fun ω : HeavySampleSpace ↦ ω (k, i.1)) ⁻¹' B).indicator 1 := rfl
    rw [hind_eq, integral_indicator_one (measurable_pi_apply (k, i.1) hB)]
    have hmap : heavyMeasure ((fun ω : HeavySampleSpace ↦ ω (k, i.1)) ⁻¹' B) = heavyTailLaw B := by
      rw [← Measure.map_apply (measurable_pi_apply (k, i.1)) hB, map_coord_heavyMeasure]
    rw [Measure.real, hmap]
  refine ⟨?_, ?_, (fun i B hB ↦ hcond_ind i hB), ?_, ?_, ?_, ?_⟩
  · intro i
    rw [witnessTrajectory_ξ]
    change Measurable[heavySeq (k + 1)] (fun ω : HeavySampleSpace ↦ ω (k, i.1))
    rw [heavySeq_def]
    exact measurable_iff_comap_le.mpr (le_iSup₂_of_le (k, i.1) (Nat.lt_succ_self k) le_rfl)
  · -- `iCondIndepFun` given `heavyFiltration k`:
    rw [witnessTrajectory_ξ]
    rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul _ _
      (fun i ↦ measurable_pi_apply (k, i.1))]
    intro S sets hsets
    let imgS : Set (ℕ × ℕ) := (fun i : Fin (scheduleBatch witnessSchedule.N₀ witnessSchedule.a₃ k) ↦
      (k, i.1)) '' (S : Set _)
    have himg : ∀ q ∈ imgS, q.1 = k := by
      rintro q ⟨i, _, rfl⟩; rfl
    have hindS := indep_setCoordSigma_heavyFiltration k imgS himg
    have hinter_mS : MeasurableSet[setCoordSigma imgS]
        (⋂ i ∈ S, (fun ω : HeavySampleSpace ↦ ω (k, i.1)) ⁻¹' sets i) := by
      refine MeasurableSet.biInter (Finset.countable_toSet S) fun i hi ↦ ?_
      have hmem : (k, i.1) ∈ imgS := ⟨i, hi, rfl⟩
      have hle : coordSigma (k, i.1) ≤ setCoordSigma imgS := by
        rw [coordSigma_def, setCoordSigma_def]
        exact le_iSup₂_of_le (k, i.1) hmem le_rfl
      have hsingle : MeasurableSet[coordSigma (k, i.1)]
          ((fun ω : HeavySampleSpace ↦ ω (k, i.1)) ⁻¹' sets i) := by
        rw [coordSigma_def]
        exact ⟨sets i, hsets i hi, rfl⟩
      exact hle _ hsingle
    have hmeasS : Measurable[setCoordSigma imgS]
        ((⋂ i ∈ S, (fun ω : HeavySampleSpace ↦ ω (k, i.1)) ⁻¹' sets i).indicator
          (fun _ : HeavySampleSpace ↦ (1 : ℝ))) :=
      Measurable.indicator (@measurable_const _ _ _ (setCoordSigma imgS) 1) hinter_mS
    have hLHS := condExp_indep_eq (setCoordSigma_le imgS) (heavyFiltration.le k)
      hmeasS.stronglyMeasurable hindS
    have hiid_k : iIndepFun
        (fun (i : Fin (scheduleBatch witnessSchedule.N₀ witnessSchedule.a₃ k))
          (ω : HeavySampleSpace) ↦ ω (k, i.1)) heavyMeasure := by
      have hiid_all : iIndepFun (fun (q : ℕ × ℕ) (ω : HeavySampleSpace) ↦ ω q) heavyMeasure :=
        iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ heavyTailLaw) (X := fun _ z ↦ z)
          (fun _ ↦ measurable_id)
      exact hiid_all.precomp (fun i₁ i₂ h ↦ Fin.ext (Prod.mk.inj h).2)
    have hprod_meas :
        heavyMeasure (⋂ i ∈ S, (fun ω : HeavySampleSpace ↦ ω (k, i.1)) ⁻¹' sets i) =
          ∏ i ∈ S, heavyMeasure ((fun ω : HeavySampleSpace ↦ ω (k, i.1)) ⁻¹' sets i) :=
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hiid_k) S hsets
    have hRHS_all : ∀ᵐ ω ∂heavyMeasure, ∀ i ∈ S,
        heavyMeasure[((fun ω : HeavySampleSpace ↦ ω (k, i.1)) ⁻¹' sets i).indicator
            (fun _ : HeavySampleSpace ↦ (1 : ℝ)) | heavyFiltration k] ω =
          (heavyTailLaw (sets i)).toReal := by
      refine (ae_ball_iff (Finset.countable_toSet S)).mpr fun i hi ↦ ?_
      have hci := hcond_ind i (hsets i hi)
      rw [witnessTrajectory_ξ] at hci
      exact hci
    filter_upwards [hLHS, hRHS_all] with ω hL hR
    have hind_one : ((⋂ i ∈ S, (fun ω : HeavySampleSpace ↦ ω (k, i.1)) ⁻¹' sets i).indicator
          (fun _ : HeavySampleSpace ↦ (1 : ℝ))) =
        (⋂ i ∈ S, (fun ω : HeavySampleSpace ↦ ω (k, i.1)) ⁻¹' sets i).indicator 1 := rfl
    rw [hL, hind_one, integral_indicator_one (setCoordSigma_le imgS _ hinter_mS), Measure.real,
      hprod_meas, ENNReal.toReal_prod, Finset.prod_apply]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hR i hi, ← Measure.map_apply (measurable_pi_apply (k, i.1)) (hsets i hi),
      map_coord_heavyMeasure]
  · -- `L¹` integrability of `gradF`:
    intro i
    rw [witnessTrajectory_ξ]
    have hnoise_int : Integrable
        (fun ω : HeavySampleSpace ↦ noiseEmbedCLM (ω (k, i.1))) heavyMeasure := by
      have hid := integrable_and_integral_id_heavyTailLaw.1
      rw [← map_coord_heavyMeasure (k, i.1)] at hid
      have hcoord := hid.comp_measurable (measurable_pi_apply (k, i.1))
      exact (noiseEmbedCLM.integrable_comp hcoord).congr (ae_of_all _ fun _ ↦ rfl)
    have hgf_int := integrable_gradient_comp_x witnessTrajectory isRegularity_witnessTrajectory k
    refine (hgf_int.add hnoise_int).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply]
    rw [← hdiff_eq (witnessTrajectory.x k ω) (ω (k, i.1)), add_sub_cancel]
  · -- `L^p` integrability (`p = 3 / 2`):
    intro i
    rw [witnessTrajectory_ξ]
    have hp_law := integrable_rpow_three_halves_heavyTailLaw.1
    rw [← map_coord_heavyMeasure (k, i.1)] at hp_law
    have hp_coord := hp_law.comp_measurable (measurable_pi_apply (k, i.1))
    refine hp_coord.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hdiff_eq, norm_noiseEmbedCLM]
  · -- Conditional unbiasedness:
    intro i
    rw [witnessTrajectory_ξ]
    let Nvec : HeavySampleSpace → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ noiseEmbedCLM (ω (k, i.1))
    have hcoord_m : Measurable[coordSigma (k, i.1)]
        (fun ω : HeavySampleSpace ↦ ω (k, i.1)) := by
      rw [coordSigma_def]
      exact measurable_iff_comap_le.mpr le_rfl
    have hN_sm : StronglyMeasurable[coordSigma (k, i.1)] Nvec :=
      (noiseEmbedCLM.continuous.measurable.comp hcoord_m).stronglyMeasurable
    have hN_ce := condExp_indep_eq (coordSigma_le (k, i.1)) (heavyFiltration.le k)
      hN_sm (indep_coordSigma_heavyFiltration k i.1)
    have hN_int_zero : ∫ ω, Nvec ω ∂heavyMeasure = 0 := by
      have hmap_int : ∫ ω, Nvec ω ∂heavyMeasure =
          ∫ z : ℝ, noiseEmbedCLM z ∂heavyTailLaw := by
        have him := integral_map (μ := heavyMeasure)
          (φ := fun ω : HeavySampleSpace ↦ ω (k, i.1)) (f := noiseEmbedCLM)
          (measurable_pi_apply (k, i.1)).aemeasurable
          noiseEmbedCLM.continuous.measurable.aestronglyMeasurable
        rw [map_coord_heavyMeasure] at him
        exact him.symm
      have hcomm := ContinuousLinearMap.integral_comp_comm noiseEmbedCLM
        integrable_and_integral_id_heavyTailLaw.1
      dsimp only [id_eq] at hcomm
      rw [hmap_int, hcomm, integral_id_heavyTailLaw, map_zero]
    have hgf_sm := stronglyMeasurable_gradient_comp_x witnessTrajectory
      isRegularity_witnessTrajectory k
    have hgf_int := integrable_gradient_comp_x witnessTrajectory
      isRegularity_witnessTrajectory k
    have hgf_ce : heavyMeasure[fun ω ↦ gradient witnessProb.f (witnessTrajectory.x k ω) |
        heavyFiltration k] = fun ω ↦ gradient witnessProb.f (witnessTrajectory.x k ω) :=
      condExp_of_stronglyMeasurable (heavyFiltration.le k) hgf_sm hgf_int
    have hN_int : Integrable Nvec heavyMeasure := by
      have hid := integrable_and_integral_id_heavyTailLaw.1
      rw [← map_coord_heavyMeasure (k, i.1)] at hid
      have hcoord := hid.comp_measurable (measurable_pi_apply (k, i.1))
      exact (noiseEmbedCLM.integrable_comp hcoord).congr (ae_of_all _ fun _ ↦ rfl)
    have hdecomp : (fun ω : HeavySampleSpace ↦ witnessProb.gradF (witnessTrajectory.x k ω)
          (ω (k, i.1))) =
        (fun ω ↦ gradient witnessProb.f (witnessTrajectory.x k ω)) + Nvec := by
      funext ω
      simp only [Pi.add_apply, Nvec]
      rw [← hdiff_eq (witnessTrajectory.x k ω) (ω (k, i.1)), add_sub_cancel]
    rw [hdecomp]
    filter_upwards [condExp_add hgf_int hN_int (heavyFiltration k), hN_ce] with ω hadd hN0
    rw [hadd, Pi.add_apply, hgf_ce, hN0, hN_int_zero, add_zero]
  · -- Conditional `p = 3 / 2` moment bound `≤ witnessSigma0 ^ (3 / 2)`:
    intro i
    rw [witnessTrajectory_ξ]
    let Mfun : HeavySampleSpace → ℝ := fun ω ↦ |ω (k, i.1)| ^ (3 / 2 : ℝ)
    have hcoord_m : Measurable[coordSigma (k, i.1)]
        (fun ω : HeavySampleSpace ↦ ω (k, i.1)) := by
      rw [coordSigma_def]
      exact measurable_iff_comap_le.mpr le_rfl
    have hM_sm : StronglyMeasurable[coordSigma (k, i.1)] Mfun :=
      ((continuous_abs.measurable.pow_const (3 / 2 : ℝ)).comp hcoord_m).stronglyMeasurable
    have hM_ce := condExp_indep_eq (coordSigma_le (k, i.1)) (heavyFiltration.le k)
      hM_sm (indep_coordSigma_heavyFiltration k i.1)
    have hM_eq : (fun ω' : HeavySampleSpace ↦
          ‖witnessProb.gradF (witnessTrajectory.x k ω') (ω' (k, i.1)) -
            gradient witnessProb.f (witnessTrajectory.x k ω')‖ ^ (3 / 2 : ℝ)) = Mfun := by
      funext ω'
      dsimp only [Mfun]
      rw [hdiff_eq, norm_noiseEmbedCLM]
    have hpow_sigma : witnessSigma0 ^ (3 / 2 : ℝ) =
        ∫ z : ℝ, |z| ^ (3 / 2 : ℝ) ∂heavyTailLaw := by
      rw [witnessSigma0_def, ← Real.rpow_mul integrable_rpow_three_halves_heavyTailLaw.2.le]
      norm_num
    have hM_int_eq : ∫ ω, Mfun ω ∂heavyMeasure = witnessSigma0 ^ (3 / 2 : ℝ) := by
      have him := integral_map (μ := heavyMeasure)
        (φ := fun ω : HeavySampleSpace ↦ ω (k, i.1))
        (f := fun z : ℝ ↦ |z| ^ (3 / 2 : ℝ))
        (measurable_pi_apply (k, i.1)).aemeasurable
        (continuous_abs.measurable.pow_const (3 / 2 : ℝ)).aestronglyMeasurable
      rw [map_coord_heavyMeasure] at him
      rw [hpow_sigma, him]
    rw [hM_eq]
    filter_upwards [hM_ce] with ω hω
    rw [hω, hM_int_eq]

/-- Admissible exponent verification for `witnessSchedule` and `p = 3 / 2`. -/
theorem isScheduleExponents_witnessSchedule :
    IsScheduleExponents witnessSchedule.a₁ witnessSchedule.a₂ witnessSchedule.a₃ (3 / 2) := by
  rw [witnessSchedule_a₁, witnessSchedule_a₂, witnessSchedule_a₃]
  exact isScheduleExponents_universal_fixed_batch (by norm_num) (by norm_num) (by norm_num)

/-- **Joint Non-Vacuity & Infinite-Variance Convergence Witness**:
exhibits a nonconvex smooth objective `witnessObj` (`¬ ConvexOn`), a genuinely nonlinear curved
equality constraint `witnessConstr` (`fderiv ℝ witnessConstr` non-constant), an infeasible and
KKT-nonstationary initialization `witnessX0`, an infinite-variance (`E[‖∇F - ∇f‖²] = ∞`)
heavy-tailed law (`p = 3 / 2`, `σ₀ > 0`), and a constructive Cauchy-point trajectory satisfying
`IsRegularity`, `IsHeavyTailedOracle`, and `IsScheduleExponents` jointly, on which
`tendsto_kkt_residual_zero_ae` guarantees `lim_{k → ∞} (‖∇f(x_k) + G_kᵀ λ_k‖ + ‖c(x_k)‖) = 0`
almost surely. -/
theorem exists_heavyTailed_nonconvex_trSsqp_convergence :
    ¬ ConvexOn ℝ Set.univ witnessProb.f ∧
    fderiv ℝ witnessProb.c 0 ≠ fderiv ℝ witnessProb.c (WithLp.toLp 2 ![0, Real.pi]) ∧
    witnessProb.c (witnessTrajectory.x 0 (fun _ ↦ 0)) ≠ 0 ∧
    optResidual (jacobianMatrix witnessProb.c (witnessTrajectory.x 0 (fun _ ↦ 0)))
        (gradient witnessProb.f (witnessTrajectory.x 0 (fun _ ↦ 0))) ≠ 0 ∧
    0 < witnessSigma0 ∧
    ¬ Integrable (fun z : ℝ ↦
      ‖witnessProb.gradF witnessX0 z - gradient witnessProb.f witnessX0‖ ^ (2 : ℝ))
      heavyTailLaw ∧
    IsRegularity witnessTrajectory Set.univ (-2) 1 1 1 witnessKappaC 2 1 2 ∧
    IsHeavyTailedOracle witnessTrajectory heavyTailLaw (3 / 2) witnessSigma0 ∧
    IsScheduleExponents witnessSchedule.a₁ witnessSchedule.a₂ witnessSchedule.a₃ (3 / 2) ∧
    (∀ᵐ ω ∂heavyMeasure, Tendsto (fun k : ℕ ↦
      ‖gradient witnessProb.f (witnessTrajectory.x k ω) +
          WithLp.toLp 2 ((jacobianMatrix witnessProb.c (witnessTrajectory.x k ω))ᵀ *ᵥ
            (lagrangianMultiplier (jacobianMatrix witnessProb.c (witnessTrajectory.x k ω))
              (gradient witnessProb.f (witnessTrajectory.x k ω))).ofLp)‖ +
        ‖witnessProb.c (witnessTrajectory.x k ω)‖) atTop (𝓝 0)) := by
  refine ⟨by rw [witnessProb_f]; exact not_convexOn_witnessObj,
    by rw [witnessProb_c]; exact fderiv_witnessConstr_ne_const,
    ?_, ?_, witnessSigma0_pos, ?_,
    isRegularity_witnessTrajectory, isHeavyTailedOracle_witnessTrajectory,
    isScheduleExponents_witnessSchedule,
    tendsto_kkt_residual_zero_ae witnessTrajectory isRegularity_witnessTrajectory
      isHeavyTailedOracle_witnessTrajectory isScheduleExponents_witnessSchedule⟩
  · -- Initial infeasibility `c(x₀) ≠ 0`:
    rw [witnessTrajectory.x_zero, witnessTrajectory_x₀, witnessProb_c]
    intro hc0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hc0
    rw [witnessConstr_def, witnessX0_def] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.sin_pi_div_four, WithLp.ofLp_zero, Pi.zero_apply] at h0
    have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
    linarith
  · -- Initial KKT non-stationarity `optResidual G₀ (∇f(x₀)) ≠ 0`:
    rw [witnessTrajectory.x_zero, witnessTrajectory_x₀, witnessProb_c, witnessProb_f]
    intro hr0
    let G₀ := jacobianMatrix witnessConstr witnessX0
    let g₀ := gradient witnessObj witnessX0
    let lam₀ := lagrangianMultiplier G₀ g₀
    have hinj := injective_transpose_mulVec_of_hasGramBounds (hasGramBounds_witnessConstr witnessX0)
    have hdecomp := optResidual_eq_add_transpose_mul_lagrangianMultiplier hinj g₀
    change optResidual G₀ g₀ = 0 at hr0
    rw [hr0] at hdecomp
    let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 4 : ℝ) * Real.cos (Real.pi / 4), 1]
    have hGt : G₀ *ᵥ t.ofLp = 0 := by
      ext i; fin_cases i
      dsimp only [G₀]
      rw [jacobianMatrix_witnessConstr, witnessX0_def]
      simp [t, mulVec, dotProduct, Fin.sum_univ_two]
    have horth : ⟪(WithLp.toLp 2 (G₀ᵀ *ᵥ lam₀.ofLp) : EuclideanSpace ℝ (Fin 2)), t⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change t.ofLp ⬝ᵥ (G₀ᵀ *ᵥ lam₀.ofLp) = 0
      rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_transpose, hGt, zero_dotProduct]
    have hgt_zero : ⟪g₀, t⟫_ℝ = 0 := by
      have h0 : ⟪(0 : EuclideanSpace ℝ (Fin 2)), t⟫_ℝ =
          ⟪g₀ + WithLp.toLp 2 (G₀ᵀ *ᵥ lam₀.ofLp), t⟫_ℝ := congrArg (⟪·, t⟫_ℝ) hdecomp
      rw [inner_zero_left, inner_add_left, horth, add_zero] at h0
      exact h0.symm
    dsimp only [g₀] at hgt_zero
    rw [gradient_witnessObj, witnessX0_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two] at hgt_zero
    simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.cos_zero, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at hgt_zero
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    linarith
  · -- Infinite variance `¬ Integrable (‖∇F - ∇f‖ ^ 2)`:
    intro hint
    apply not_integrable_sq_heavyTailLaw
    refine hint.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hdiff : witnessProb.gradF witnessX0 z - gradient witnessProb.f witnessX0 =
        noiseEmbedCLM z := by
      rw [witnessProb_gradF, witnessProb_f, gradient_witnessObj, witnessGradF_def,
        noiseEmbedCLM_apply]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp
    rw [hdiff, norm_noiseEmbedCLM]

end JointNonVacuityWitness

end Papers.arxiv_2609_30732
