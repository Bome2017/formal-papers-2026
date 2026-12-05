module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Fukasawa, "Lagrange multipliers in
   Maximum likelihood estimations and Least squares problems with Constraints", arXiv:2606.07984
   (v1), https://arxiv.org/abs/2606.07984. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Constrained Optimization KKT Multiplier Formulas and Stochastic Order Rates

Core definitions and foundational propositions for `arXiv:2606.07984v1` (Section 2,
`\label{sec:Problem-setting}`):

1. **Sample-average objectives & active-constraint Jacobian**: `sampleAvgObj`, derivative/gradient
   identities, `activeConstraintMap`, and `kktActiveMultiplierVec`.
2. **KKT multiplier representation & vanishing under LICQ**:
   - Active-constraint square submatrix inversion formula (`\label{eq:FOC_2}`,
     `\label{eq:lambda_eq}`) in finite dimensions (`exists_isUnit_activeSubmatrix_of_hasLICQ`,
     `kktActiveMultiplierVec_eq_neg_submatrix_inv_mulVec`).
   - Quantitative Banach-space multiplier norm bound via LICQ right-inverse
     (`exists_multiplier_norm_le_opNorm_fderiv_of_hasLICQ`).
   - Vanishing of objective derivative and KKT multipliers at a zero-valued nonnegative minimum
     (`fderiv_eq_zero_of_isMinOn_nhds`, `kktMultipliers_eq_zero_of_nonneg_eq_zero`).
3. **Stochastic order notation ($O_p$) & sample-mean $O_p(N^{-1/2})$ convergence**:
   `IsBoundedInProbability`, `IsBigOInProbability`, algebraic closure lemmas, and Chebyshev/L2
   $O_p(N^{-1/2})$ convergence for sample averages of uncorrelated random vectors with finite
   variance (`isBigOInProbability_sampleAvg_sub_of_uncorrelated`).

## Main declarations

- `sampleAvgObj`, `sampleAvgObj_def`, `sampleAvgObj_apply`, `fderiv_sampleAvgObj`,
  `gradient_sampleAvgObj`.
- `activeConstraintMap`, `kktActiveMultiplierVec`, `activeConstraintMatrix`,
  `exists_isUnit_activeSubmatrix_of_hasLICQ`,
  `kktActiveMultiplierVec_eq_neg_submatrix_inv_mulVec`,
  `exists_multiplier_norm_le_opNorm_fderiv_of_hasLICQ`,
  `fderiv_eq_zero_of_isMinOn_nhds`, `kktMultipliers_eq_zero_of_nonneg_eq_zero`.
- `IsBoundedInProbability`, `isBoundedInProbability_def`, `isBoundedInProbability_iff`,
  `IsBigOInProbability`, `isBigOInProbability_def`, `isBigOInProbability_iff`,
  `isBigOInProbability_sampleAvg_sub_of_uncorrelated`.

## Source correspondence

Anchored to `Lagrangian_letters.tex` (`arXiv:2606.07984v1`):
- `\label{eq:constrained_opt_problem}`: `sampleAvgObj`.
- `\label{as:LICQ}`, `\label{eq:FOC}`, `\label{eq:FOC_2}`, `\label{eq:lambda_eq}`:
  `activeConstraintMap`, `kktActiveMultiplierVec`, `activeConstraintMatrix`,
  `exists_isUnit_activeSubmatrix_of_hasLICQ`,
  `kktActiveMultiplierVec_eq_neg_submatrix_inv_mulVec`,
  `exists_multiplier_norm_le_opNorm_fderiv_of_hasLICQ`.
- Section 2.1 (line 176): `fderiv_eq_zero_of_isMinOn_nhds`,
  `kktMultipliers_eq_zero_of_nonneg_eq_zero`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2606_07984

/-! ### 1. Sample-Average Objective and Active-Constraint Multiplier Formulas -/

section SampleObjective

variable {W E : Type*}

/-- Empirical sample-average objective $Q(\theta) = \frac{1}{N} \sum_{i=1}^N q(w_i; \theta)$. -/
@[expose] noncomputable def sampleAvgObj (q : W → E → ℝ) (N : ℕ) (w : Fin N → W) (θ : E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, q (w i) θ

/-- Definitional unfolding of `sampleAvgObj`. -/
theorem sampleAvgObj_def (q : W → E → ℝ) (N : ℕ) (w : Fin N → W) :
    sampleAvgObj q N w = fun θ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, q (w i) θ := rfl

@[simp, grind =]
theorem sampleAvgObj_apply (q : W → E → ℝ) (N : ℕ) (w : Fin N → W) (θ : E) :
    sampleAvgObj q N w θ = (N : ℝ)⁻¹ * ∑ i : Fin N, q (w i) θ := rfl

/-- Fréchet derivative of `sampleAvgObj q N w` at `θ`. -/
theorem fderiv_sampleAvgObj [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : W → E → ℝ} {N : ℕ} {w : Fin N → W} {θ : E}
    (hq : ∀ i : Fin N, DifferentiableAt ℝ (q (w i)) θ) :
    fderiv ℝ (sampleAvgObj q N w) θ = (N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (q (w i)) θ := by
  have hsum : DifferentiableAt ℝ (fun x ↦ ∑ i : Fin N, q (w i) x) θ :=
    DifferentiableAt.fun_sum fun i _ ↦ hq i
  have hderiv : HasFDerivAt (fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, q (w i) x)
      ((N : ℝ)⁻¹ • fderiv ℝ (fun x ↦ ∑ i : Fin N, q (w i) x) θ) θ :=
    hsum.hasFDerivAt.const_smul (N : ℝ)⁻¹
  rw [sampleAvgObj_def, hderiv.fderiv, fderiv_fun_sum fun i _ ↦ hq i]

/-- Gradient of `sampleAvgObj q N w` on a complete real inner product space. -/
theorem gradient_sampleAvgObj [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {q : W → E → ℝ} {N : ℕ} {w : Fin N → W} {θ : E}
    (hq : ∀ i : Fin N, DifferentiableAt ℝ (q (w i)) θ) :
    ∇ (sampleAvgObj q N w) θ = (N : ℝ)⁻¹ • ∑ i : Fin N, ∇ (q (w i)) θ := by
  have hmap : InnerProductSpace.toDual ℝ E ((N : ℝ)⁻¹ • ∑ i : Fin N, ∇ (q (w i)) θ) =
      InnerProductSpace.toDual ℝ E (∇ (sampleAvgObj q N w) θ) := by
    rw [toDual_gradient]
    simp only [map_smul, map_sum, toDual_gradient]
    exact (fderiv_sampleAvgObj hq).symm
  exact ((InnerProductSpace.toDual ℝ E).injective hmap).symm

/-- Population / infinite-sample expected objective $Q_\infty(\theta) = \mathbb{E}_w[q(w; \theta)]$
(Section 2, line 123 & Section 2.1, line 174). -/
@[expose] noncomputable def expectedObj [MeasurableSpace W] (P : Measure W)
    (q : W → E → ℝ) (θ : E) : ℝ :=
  ∫ w, q w θ ∂P

/-- Definitional unfolding of `expectedObj`. -/
theorem expectedObj_def [MeasurableSpace W] (P : Measure W) (q : W → E → ℝ) :
    expectedObj P q = fun θ ↦ ∫ w, q w θ ∂P := rfl

@[simp, grind =]
theorem expectedObj_apply [MeasurableSpace W] (P : Measure W) (q : W → E → ℝ) (θ : E) :
    expectedObj P q θ = ∫ w, q w θ ∂P := rfl

/-- At an interior local minimizer `θStar` of the infinite-sample expected objective
$Q_\infty(\theta) = \mathbb{E}_w[q(w; \theta)]$ (Section 2, line 123 & Section 2.1.2,
footnote 1, line 214), the Fréchet derivative `fderiv ℝ (expectedObj P q) θStar` vanishes. -/
theorem fderiv_expectedObj_eq_zero_of_isMinOn_nhds [MeasurableSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure W} {q : W → E → ℝ} {U : Set E} {θStar : E}
    (hU : IsOpen U) (hθ : θStar ∈ U)
    (hmin : ∀ θ ∈ U, expectedObj P q θStar ≤ expectedObj P q θ) :
    fderiv ℝ (expectedObj P q) θStar = 0 := by
  have hloc : IsLocalMin (expectedObj P q) θStar := by
    rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
    exact ⟨U, hU.mem_nhds hθ, hmin⟩
  exact IsLocalMin.fderiv_eq_zero hloc

end SampleObjective

section KKTMultipliers

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linearized active-constraint Fréchet derivative map at `θ`, bundling all equality constraints
and all active inequality constraints (`P.ineqCon j θ = 0`). -/
noncomputable def activeConstraintMap (P : Optimization.NonlinearProgram E ιEq ιIneq) (θ : E) :
    E →L[ℝ] (ιEq ⊕ {j : ιIneq // P.ineqCon j θ = 0} → ℝ) :=
  ContinuousLinearMap.pi
    (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) θ)
      (fun j : {j : ιIneq // P.ineqCon j θ = 0} ↦ fderiv ℝ (P.ineqCon j.1) θ))

/-- Active multiplier vector corresponding to `activeConstraintMap`: `-μ i` on equalities and
`-lam j` on active inequalities (matching `∇ Q(θ) + λ_A^T ∇ g_A(θ) = 0`). -/
def kktActiveMultiplierVec (P : Optimization.NonlinearProgram E ιEq ιIneq) (θ : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    ιEq ⊕ {j : ιIneq // P.ineqCon j θ = 0} → ℝ :=
  Sum.elim (fun i ↦ -μ i) (fun j ↦ -lam j.1)

/-- At any KKT point `(θ, μ, lam)` of `P` with finite constraint index sets, the active multipliers
pair with `activeConstraintMap P θ d` to equal `-fderiv ℝ P.obj θ d`. -/
theorem activeConstraintMap_pairing_eq_neg_fderiv [Fintype ιEq] [Fintype ιIneq]
    {P : Optimization.NonlinearProgram E ιEq ιIneq} {θ : E}
    [DecidablePred fun j : ιIneq ↦ P.ineqCon j θ = 0]
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint θ μ lam) (d : E) :
    (∑ k, kktActiveMultiplierVec P θ μ lam k * activeConstraintMap P θ d k) =
      -fderiv ℝ P.obj θ d := by
  have hstat := congr_arg (fun L : StrongDual ℝ E ↦ L d)
    ((P.isKKTPoint_iff θ μ lam).1 hkkt).2.2.2
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    zero_apply] at hstat
  have hinact : ∀ j : ιIneq, j ∉ P.activeSet θ → lam j = 0 := fun j hj ↦
    (mul_eq_zero.1 (((P.isKKTPoint_iff θ μ lam).1 hkkt).2.2.1 j)).resolve_right hj
  have hsum_act : (∑ j : {j : ιIneq // P.ineqCon j θ = 0},
      lam j.1 * fderiv ℝ (P.ineqCon j.1) θ d) =
      ∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) θ d := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : ιIneq ↦ P.ineqCon j θ = 0)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ ¬ P.ineqCon j θ = 0),
        lam j * fderiv ℝ (P.ineqCon j) θ d = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hinact j (by simpa [Optimization.NonlinearProgram.mem_activeSet_iff] using
          (Finset.mem_filter.1 hj).2), zero_mul]
    rw [hzero, add_zero]
    exact (Finset.sum_subtype (Finset.univ.filter (fun j : ιIneq ↦ P.ineqCon j θ = 0))
      (p := fun j : ιIneq ↦ P.ineqCon j θ = 0) (fun _ ↦ by simp)
      (fun j ↦ lam j * fderiv ℝ (P.ineqCon j) θ d)).symm
  rw [Fintype.sum_sum_type]
  simp only [kktActiveMultiplierVec, activeConstraintMap, Sum.elim_inl, Sum.elim_inr,
    ContinuousLinearMap.pi_apply, neg_mul, Finset.sum_neg_distrib, hsum_act]
  linarith

/-- Quantitative Banach-space multiplier norm bound under LICQ: there exists `C ≥ 0` depending only
on the constraint derivatives at `θ` such that for any KKT multipliers `(μ, lam)` at `θ`,
`‖μ‖ ≤ C * ‖fderiv ℝ P.obj θ‖` and `‖lam‖ ≤ C * ‖fderiv ℝ P.obj θ‖`. -/
theorem exists_multiplier_norm_le_opNorm_fderiv_of_hasLICQ [Fintype ιEq] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) {θ : E} (hlicq : P.HasLICQ θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      P.IsKKTPoint θ μ lam →
        ‖μ‖ ≤ C * ‖fderiv ℝ P.obj θ‖ ∧ ‖lam‖ ≤ C * ‖fderiv ℝ P.obj θ‖ := by
  classical
  have hrange : (activeConstraintMap P θ).range = ⊤ :=
    (P.hasLICQ_iff_range_eq_top θ).1 hlicq
  obtain ⟨R, hR⟩ := ContinuousLinearMap.exists_rightInverse_of_surjective
    (activeConstraintMap P θ) hrange
  refine ⟨‖R‖, norm_nonneg R, fun μ lam hkkt ↦ ?_⟩
  have hbound : ∀ k, |kktActiveMultiplierVec P θ μ lam k| ≤ ‖R‖ * ‖fderiv ℝ P.obj θ‖ := fun k ↦ by
    let ek : ιEq ⊕ {j : ιIneq // P.ineqCon j θ = 0} → ℝ := Pi.single k 1
    have hact_ek : activeConstraintMap P θ (R ek) = ek :=
      congr_arg (fun f ↦ f ek) hR
    have hpair := activeConstraintMap_pairing_eq_neg_fderiv hkkt (R ek)
    rw [hact_ek] at hpair
    have hsum : (∑ m, kktActiveMultiplierVec P θ μ lam m * ek m) =
        kktActiveMultiplierVec P θ μ lam k := by
      rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro m _ hm
        simp [ek, hm]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have hpair' : kktActiveMultiplierVec P θ μ lam k = -fderiv ℝ P.obj θ (R ek) :=
      hsum.symm.trans hpair
    have hek_norm : ‖ek‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro m
      simp only [ek, Pi.single_apply]
      split_ifs <;> simp
    calc |kktActiveMultiplierVec P θ μ lam k|
        = |-fderiv ℝ P.obj θ (R ek)| := by rw [hpair']
      _ = ‖fderiv ℝ P.obj θ (R ek)‖ := by rw [abs_neg, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ P.obj θ‖ * ‖R ek‖ := (fderiv ℝ P.obj θ).le_opNorm (R ek)
      _ ≤ ‖fderiv ℝ P.obj θ‖ * (‖R‖ * ‖ek‖) :=
          mul_le_mul_of_nonneg_left (R.le_opNorm ek) (norm_nonneg _)
      _ ≤ ‖fderiv ℝ P.obj θ‖ * (‖R‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hek_norm (norm_nonneg R))
            (norm_nonneg _)
      _ = ‖R‖ * ‖fderiv ℝ P.obj θ‖ := by ring
  refine ⟨(pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg R) (norm_nonneg _))).2 fun i ↦ ?_,
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg R) (norm_nonneg _))).2 fun j ↦ ?_⟩
  · simpa [kktActiveMultiplierVec] using hbound (Sum.inl i)
  · by_cases hj : P.ineqCon j θ = 0
    · simpa [kktActiveMultiplierVec] using hbound (Sum.inr ⟨j, hj⟩)
    · have hzero : lam j = 0 :=
        (mul_eq_zero.1 (((P.isKKTPoint_iff θ μ lam).1 hkkt).2.2.1 j)).resolve_right hj
      rw [hzero, Real.norm_eq_abs, abs_zero]
      exact mul_nonneg (norm_nonneg R) (norm_nonneg _)

/-- At any interior zero-valued minimum of a nonnegative function (`Q θHat = 0` and `Q θ ≥ 0` on
an open set `U` containing `θHat`), the Fréchet derivative `fderiv ℝ Q θHat` vanishes. -/
theorem fderiv_eq_zero_of_isMinOn_nhds {Q : E → ℝ} {U : Set E} {θHat : E}
    (hU : IsOpen U) (hθ : θHat ∈ U) (hnonneg : ∀ θ ∈ U, 0 ≤ Q θ) (hzero : Q θHat = 0) :
    fderiv ℝ Q θHat = 0 := by
  have hmin : IsLocalMin Q θHat := by
    rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
    exact ⟨U, hU.mem_nhds hθ, fun θ hθU ↦ by rw [hzero]; exact hnonneg θ hθU⟩
  exact IsLocalMin.fderiv_eq_zero hmin

/-- Under LICQ, if a KKT point `θHat` attains `P.obj θHat = 0` while `P.obj θ ≥ 0` on an open
neighborhood `U` of `θHat`, then all Lagrange multipliers vanish (`μ = 0` and `lam = 0`). -/
theorem kktMultipliers_eq_zero_of_nonneg_eq_zero [Fintype ιEq] [Fintype ιIneq]
    {P : Optimization.NonlinearProgram E ιEq ιIneq} {U : Set E} {θHat : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hU : IsOpen U) (hθ : θHat ∈ U)
    (hnonneg : ∀ θ ∈ U, 0 ≤ P.obj θ) (hzero : P.obj θHat = 0)
    (hlicq : P.HasLICQ θHat) (hkkt : P.IsKKTPoint θHat μ lam) :
    μ = 0 ∧ lam = 0 := by
  obtain ⟨C, _, hbound⟩ := exists_multiplier_norm_le_opNorm_fderiv_of_hasLICQ P hlicq
  have hf0 : fderiv ℝ P.obj θHat = 0 :=
    fderiv_eq_zero_of_isMinOn_nhds hU hθ hnonneg hzero
  obtain ⟨hμ, hlam⟩ := hbound μ lam hkkt
  rw [hf0, norm_zero, mul_zero, norm_le_zero_iff] at hμ hlam
  exact ⟨hμ, hlam⟩

/-- Scaling the objective of a nonlinear program by `c > 0` scales the KKT multipliers by `c`
(Section 2.1.1, line 206, relating $\frac{1}{N} \sum_{i=1}^N q_i(\theta)$ and
$\sum_{i=1}^N q_i(\theta)$). -/
theorem isKKTPoint_smul_obj [Fintype ιEq] [Fintype ιIneq]
    {P : Optimization.NonlinearProgram E ιEq ιIneq} {θ : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} {c : ℝ} (hc : 0 < c)
    (hkkt : P.IsKKTPoint θ μ lam) :
    Optimization.NonlinearProgram.IsKKTPoint
      ⟨fun x ↦ c * P.obj x, P.eqCon, P.ineqCon⟩ θ (fun i ↦ c * μ i) (fun j ↦ c * lam j) := by
  have h := (P.isKKTPoint_iff θ μ lam).1 hkkt
  rw [Optimization.NonlinearProgram.isKKTPoint_iff]
  refine ⟨h.1, fun j ↦ mul_nonneg hc.le (h.2.1 j), fun j ↦ ?_, ?_⟩
  · change c * lam j * P.ineqCon j θ = 0
    rw [mul_assoc, h.2.2.1 j, mul_zero]
  · have hobj : fderiv ℝ (fun x ↦ c * P.obj x) θ = c • fderiv ℝ P.obj θ := by
      by_cases hd : DifferentiableAt ℝ P.obj θ
      · exact (hd.hasFDerivAt.const_mul c).fderiv
      · rw [fderiv_zero_of_not_differentiableAt hd, smul_zero]
        by_cases hdc : DifferentiableAt ℝ (fun x ↦ c * P.obj x) θ
        · exfalso
          have hinv : P.obj = fun x ↦ c⁻¹ * (c * P.obj x) := by
            ext x; field_simp [hc.ne']
          rw [hinv] at hd
          exact hd (hdc.const_mul c⁻¹)
        · exact fderiv_zero_of_not_differentiableAt hdc
    rw [hobj]
    have hstat := h.2.2.2
    have hsmul : c • (fderiv ℝ P.obj θ - ∑ i : ιEq, μ i • fderiv ℝ (P.eqCon i) θ -
        ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) θ) = 0 := by
      rw [hstat, smul_zero]
    simp only [smul_sub, Finset.smul_sum, smul_smul] at hsmul
    exact hsmul

end KKTMultipliers

section ActiveSubmatrixInversion

variable {n : ℕ} {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]
  [DecidableEq ιEq] [DecidableEq ιIneq]

/-- Active-constraint Jacobian matrix $A(\theta)$ on `EuclideanSpace ℝ (Fin n)`, whose rows are
indexed by `ιEq ⊕ {j // P.ineqCon j θ = 0}` and whose columns are indexed by `Fin n`. -/
noncomputable def activeConstraintMatrix
    (P : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) ιEq ιIneq)
    (θ : EuclideanSpace ℝ (Fin n)) :
    Matrix (ιEq ⊕ {j : ιIneq // P.ineqCon j θ = 0}) (Fin n) ℝ :=
  Matrix.of fun k j ↦ activeConstraintMap P θ (EuclideanSpace.single j 1) k

/-- Under LICQ on `EuclideanSpace ℝ (Fin n)`, there exists a subset of `m_A` coordinates
`σ : m_A ↪ Fin n` (partitioning $\theta = (\theta_1, \theta_2)$ with
$\theta_2 \in \mathbb{R}^{m_A}$) such that the square active-constraint Jacobian submatrix
$\nabla_{\theta_2} g_{\mathcal{A}}(\theta)$ is invertible (`IsUnit (A.submatrix id σ)`). -/
theorem exists_isUnit_activeSubmatrix_of_hasLICQ
    (P : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) ιEq ιIneq)
    {θ : EuclideanSpace ℝ (Fin n)} (hlicq : P.HasLICQ θ) :
    ∃ σ : (ιEq ⊕ {j : ιIneq // P.ineqCon j θ = 0}) ↪ Fin n,
      IsUnit ((activeConstraintMatrix P θ).submatrix id σ) := by
  classical
  let A := activeConstraintMatrix P θ
  have hrows : LinearIndependent ℝ A.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_dual :
        (∑ k, c k • Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) θ)
          (fun j : {j : ιIneq // P.ineqCon j θ = 0} ↦ fderiv ℝ (P.ineqCon j.1) θ) k) = 0 := by
      ext v
      have hv_decomp : ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) = v := by
        ext m; simp [Pi.single_apply]
      rw [← hv_decomp, map_sum]
      simp only [zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      have hcol : (∑ k, c k • A.row k) j = 0 := congr_fun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A, activeConstraintMatrix,
        Matrix.row_apply, Matrix.of_apply, activeConstraintMap, ContinuousLinearMap.pi_apply]
        at hcol
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      rw [hcol, mul_zero]
    exact Fintype.linearIndependent_iff.1 hlicq c hsum_dual
  obtain ⟨σ, hσ⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hrows
  refine ⟨σ, (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ?_)⟩
  simpa only [Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id] using hσ

/-- Coordinate-partitioned Lagrange multiplier formula (`\label{eq:FOC_2}`, `\label{eq:lambda_eq}`):
for any invertible active-constraint Jacobian submatrix
`A₂ = (activeConstraintMatrix P θ).submatrix id σ`, the active multiplier vector satisfies
`A₂ᵀ *ᵥ λ_A = -∇_{θ₂} Q(θ)` and `λ_A = -(A₂ᵀ)⁻¹ *ᵥ ∇_{θ₂} Q(θ)`. -/
theorem kktActiveMultiplierVec_eq_neg_submatrix_inv_mulVec
    {P : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) ιEq ιIneq}
    {θ : EuclideanSpace ℝ (Fin n)}
    [DecidablePred fun j : ιIneq ↦ P.ineqCon j θ = 0]
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint θ μ lam)
    (σ : (ιEq ⊕ {j : ιIneq // P.ineqCon j θ = 0}) ↪ Fin n)
    (hunit : IsUnit ((activeConstraintMatrix P θ).submatrix id σ)) :
    kktActiveMultiplierVec P θ μ lam =
      -(((activeConstraintMatrix P θ).submatrix id σ)ᵀ)⁻¹ *ᵥ
        (fun k ↦ ∇ P.obj θ (σ k)) := by
  classical
  let A₂ := (activeConstraintMatrix P θ).submatrix id σ
  have hsys : A₂ᵀ *ᵥ kktActiveMultiplierVec P θ μ lam = -(fun k ↦ ∇ P.obj θ (σ k)) := by
    ext k
    have hpair := activeConstraintMap_pairing_eq_neg_fderiv hkkt (EuclideanSpace.single (σ k) 1)
    have hgrad : ∇ P.obj θ (σ k) = fderiv ℝ P.obj θ (EuclideanSpace.single (σ k) 1) := by
      have hinner : ⟪∇ P.obj θ, EuclideanSpace.single (σ k) (1 : ℝ)⟫_ℝ = ∇ P.obj θ (σ k) := by
        rw [EuclideanSpace.inner_single_right]
        simp
      rw [← hinner, ← toDual_gradient (𝕜 := ℝ)]
      rfl
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A₂, Matrix.submatrix_apply,
      id_eq, activeConstraintMatrix, Matrix.of_apply, Pi.neg_apply, hgrad]
    simpa [mul_comm] using hpair
  have hunitT : IsUnit A₂ᵀ := (Matrix.isUnit_transpose (A := A₂)).2 hunit
  calc kktActiveMultiplierVec P θ μ lam
      = (A₂ᵀ)⁻¹ *ᵥ (A₂ᵀ *ᵥ kktActiveMultiplierVec P θ μ lam) := by
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A₂ᵀ).1 hunitT),
          Matrix.one_mulVec]
    _ = (A₂ᵀ)⁻¹ *ᵥ (-(fun k ↦ ∇ P.obj θ (σ k))) := by rw [hsys]
    _ = -(A₂ᵀ)⁻¹ *ᵥ (fun k ↦ ∇ P.obj θ (σ k)) := by
        rw [Matrix.neg_mulVec, Matrix.mulVec_neg]

end ActiveSubmatrixInversion

/-! ### 2. Stochastic Order Notation ($O_p$) and Sample-Average $O_p(N^{-1/2})$ Rate -/

section StochasticOrder

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- Boundedness in probability ($X_N = O_p(1)$): for every $\varepsilon > 0$, there exists $K > 0$
such that $\mathbb{P}(\|X_N\| > K) < \varepsilon$ for all sufficiently large $N$. -/
@[expose] def IsBoundedInProbability (X : ℕ → Ω → E) (P : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, P.real {ω | K < ‖X N ω‖} < ε

/-- Definitional unfolding of `IsBoundedInProbability`. -/
theorem isBoundedInProbability_def (X : ℕ → Ω → E) (P : Measure Ω) :
    IsBoundedInProbability X P =
      (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, P.real {ω | K < ‖X N ω‖} < ε) := rfl

@[simp, grind =]
theorem isBoundedInProbability_iff (X : ℕ → Ω → E) (P : Measure Ω) :
    IsBoundedInProbability X P ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, P.real {ω | K < ‖X N ω‖} < ε := Iff.rfl

/-- Stochastic order $X_N = O_p(r_N)$: $r_N > 0$ eventually and $r_N^{-1} X_N = O_p(1)$. -/
@[expose] def IsBigOInProbability [NormedSpace ℝ E] (X : ℕ → Ω → E) (r : ℕ → ℝ)
    (P : Measure Ω) : Prop :=
  (∀ᶠ N in atTop, 0 < r N) ∧ IsBoundedInProbability (fun N ω ↦ (r N)⁻¹ • X N ω) P

/-- Definitional unfolding of `IsBigOInProbability`. -/
theorem isBigOInProbability_def [NormedSpace ℝ E] (X : ℕ → Ω → E) (r : ℕ → ℝ) (P : Measure Ω) :
    IsBigOInProbability X r P =
      ((∀ᶠ N in atTop, 0 < r N) ∧ IsBoundedInProbability (fun N ω ↦ (r N)⁻¹ • X N ω) P) := rfl

@[simp, grind =]
theorem isBigOInProbability_iff [NormedSpace ℝ E] (X : ℕ → Ω → E) (r : ℕ → ℝ) (P : Measure Ω) :
    IsBigOInProbability X r P ↔
      (∀ᶠ N in atTop, 0 < r N) ∧ IsBoundedInProbability (fun N ω ↦ (r N)⁻¹ • X N ω) P := Iff.rfl

/-- Comparison principle for `IsBoundedInProbability`: if `‖X N ω‖ ≤ C * ‖Y N ω‖` (`C > 0`) and
`Y = O_p(1)`, then `X = O_p(1)`. -/
theorem IsBoundedInProbability.of_norm_le_mul {F : Type*} [NormedAddCommGroup F]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {C : ℝ} (hC : 0 < C)
    (hY : IsBoundedInProbability Y P) (hle : ∀ᶠ N in atTop, ∀ ω, ‖X N ω‖ ≤ C * ‖Y N ω‖) :
    IsBoundedInProbability X P := by
  intro ε hε
  obtain ⟨K, hK, hYK⟩ := hY ε hε
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  filter_upwards [hYK, hle] with N hN hleN
  have hsub : {ω | C * K < ‖X N ω‖} ⊆ {ω | K < ‖Y N ω‖} := fun ω hω ↦ by
    have hlt : C * K < C * ‖Y N ω‖ := lt_of_lt_of_le hω (hleN ω)
    exact (mul_lt_mul_iff_right₀ hC).1 hlt
  exact lt_of_le_of_lt (measureReal_mono hsub) hN

/-- Sum of two $O_p(1)$ sequences is $O_p(1)$. -/
theorem IsBoundedInProbability.add {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℕ → Ω → E} (hX : IsBoundedInProbability X P) (hY : IsBoundedInProbability Y P) :
    IsBoundedInProbability (fun N ω ↦ X N ω + Y N ω) P := by
  intro ε hε
  obtain ⟨K₁, hK₁, hXK₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂, hYK₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨K₁ + K₂, add_pos hK₁ hK₂, ?_⟩
  filter_upwards [hXK₁, hYK₂] with N hNX hNY
  have hsub : {ω | K₁ + K₂ < ‖X N ω + Y N ω‖} ⊆ {ω | K₁ < ‖X N ω‖} ∪ {ω | K₂ < ‖Y N ω‖} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    have htri := norm_add_le (X N ω) (Y N ω)
    have hlt : K₁ + K₂ < ‖X N ω + Y N ω‖ := hω
    linarith [hnot.1, hnot.2]
  calc P.real {ω | K₁ + K₂ < ‖X N ω + Y N ω‖}
      ≤ P.real ({ω | K₁ < ‖X N ω‖} ∪ {ω | K₂ < ‖Y N ω‖}) := measureReal_mono hsub
    _ ≤ P.real {ω | K₁ < ‖X N ω‖} + P.real {ω | K₂ < ‖Y N ω‖} := measureReal_union_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hNX hNY
    _ = ε := add_halves ε

/-- Zero sequence is $O_p(r_N)$ for any eventually positive rate $r_N$. -/
theorem IsBigOInProbability.zero [NormedSpace ℝ E] {P : Measure Ω}
    {r : ℕ → ℝ} (hr : ∀ᶠ N in atTop, 0 < r N) :
    IsBigOInProbability (fun (_ : ℕ) (_ : Ω) ↦ (0 : E)) r P := by
  refine ⟨hr, fun ε hε ↦ ⟨1, zero_lt_one, Eventually.of_forall fun N ↦ ?_⟩⟩
  have hempty : {ω : Ω | (1 : ℝ) < ‖(r N)⁻¹ • (0 : E)‖} = ∅ := by
    ext ω; simp
  rw [hempty, measureReal_empty]
  exact hε

/-- Sum of two $O_p(r_N)$ sequences is $O_p(r_N)$. -/
theorem IsBigOInProbability.add [NormedSpace ℝ E] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℕ → Ω → E} {r : ℕ → ℝ}
    (hX : IsBigOInProbability X r P) (hY : IsBigOInProbability Y r P) :
    IsBigOInProbability (fun N ω ↦ X N ω + Y N ω) r P := by
  refine ⟨hX.1, ?_⟩
  have hsum := hX.2.add hY.2
  simpa only [smul_add] using hsum

/-- Comparison principle for $O_p(r_N)$: if `‖X N ω‖ ≤ C * ‖Y N ω‖` (`C > 0`) and `Y = O_p(r_N)`,
then `X = O_p(r_N)`. -/
theorem IsBigOInProbability.of_norm_le_mul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {r : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hY : IsBigOInProbability Y r P) (hle : ∀ᶠ N in atTop, ∀ ω, ‖X N ω‖ ≤ C * ‖Y N ω‖) :
    IsBigOInProbability X r P := by
  refine ⟨hY.1, hY.2.of_norm_le_mul hC ?_⟩
  filter_upwards [hY.1, hle] with N hrN hleN ω
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrN)]
  calc (r N)⁻¹ * ‖X N ω‖ ≤ (r N)⁻¹ * (C * ‖Y N ω‖) :=
        mul_le_mul_of_nonneg_left (hleN ω) (inv_nonneg.2 hrN.le)
    _ = C * ((r N)⁻¹ * ‖Y N ω‖) := by ring

/-- Chebyshev/L2 $O_p(N^{-1/2})$ convergence: if `S N` has mean-square norm bound
`∫ ω, ‖S N ω‖ ^ 2 ∂P ≤ V / N`, then `S = O_p(N^{-1/2})`. -/
theorem isBigOInProbability_rpow_neg_half_of_integral_sq_le [NormedSpace ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P]
    {S : ℕ → Ω → E} (hint : ∀ N, Integrable (fun ω ↦ ‖S N ω‖ ^ 2) P)
    {V : ℝ} (hV : 0 ≤ V) (hbound : ∀ N : ℕ, 0 < N → ∫ ω, ‖S N ω‖ ^ 2 ∂P ≤ V / (N : ℝ)) :
    IsBigOInProbability S (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P := by
  have hr_pos : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _
  refine ⟨hr_pos, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK1, hKV⟩ : ∃ K : ℝ, 1 ≤ K ∧ V / ε < K ^ 2 := by
    refine ⟨max 1 (Real.sqrt (V / ε) + 1), le_max_left _ _, ?_⟩
    have hnonneg : 0 ≤ V / ε := div_nonneg hV hε.le
    have hlt : Real.sqrt (V / ε) < max 1 (Real.sqrt (V / ε) + 1) :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    calc V / ε = Real.sqrt (V / ε) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ < max 1 (Real.sqrt (V / ε) + 1) ^ 2 :=
          sq_lt_sq.2 (by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity)]
            exact hlt)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hr_inv : ((N : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ = Real.sqrt (N : ℝ) := by
    rw [Real.rpow_neg hNpos.le, inv_inv, Real.sqrt_eq_rpow]
  have hsub : {ω | K < ‖((N : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ • S N ω‖} ⊆
      {ω | K ^ 2 / (N : ℝ) ≤ ‖S N ω‖ ^ 2} := by
    intro ω hω
    rw [mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (Real.rpow_pos_of_pos hNpos _)), hr_inv] at hω
    rw [mem_ofPred_eq, div_le_iff₀ hNpos]
    have hsq : K ^ 2 < (Real.sqrt (N : ℝ) * ‖S N ω‖) ^ 2 :=
      sq_lt_sq.2 (by rw [abs_of_pos hK, abs_of_nonneg (by positivity)]; exact hω)
    nlinarith [Real.sq_sqrt hNpos.le]
  have hc_pos : 0 < K ^ 2 / (N : ℝ) := div_pos (sq_pos_of_pos hK) hNpos
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ sq_nonneg ‖S N ω‖) (hint N) (K ^ 2 / (N : ℝ))
  have hmeas_le : P.real {ω | K ^ 2 / (N : ℝ) ≤ ‖S N ω‖ ^ 2} ≤
      (V / (N : ℝ)) / (K ^ 2 / (N : ℝ)) := by
    rw [le_div_iff₀ hc_pos, mul_comm]
    calc (K ^ 2 / (N : ℝ)) * P.real {ω | K ^ 2 / (N : ℝ) ≤ ‖S N ω‖ ^ 2}
        ≤ ∫ ω, ‖S N ω‖ ^ 2 ∂P := hmarkov
      _ ≤ V / (N : ℝ) := hbound N hN
  have hsimp : (V / (N : ℝ)) / (K ^ 2 / (N : ℝ)) = V / K ^ 2 := by
    field_simp [hNpos.ne']
  rw [hsimp] at hmeas_le
  have hVK : V / K ^ 2 < ε := by
    rw [div_lt_iff₀ (sq_pos_of_pos hK)]
    have := (div_lt_iff₀ hε).1 hKV
    linarith
  exact lt_of_le_of_lt (le_trans (measureReal_mono hsub (measure_ne_top P _)) hmeas_le) hVK

private lemma sampleAvg_coord_sq_le {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    (hmem : ∀ i k, MemLp (fun ω ↦ Z i ω k) 2 P)
    (hmean : ∀ i k, P[fun ω ↦ Z i ω k] = μ k)
    (huncorr : ∀ i j k, i ≠ j → cov[fun ω ↦ Z i ω k, fun ω ↦ Z j ω k; P] = 0)
    {σSq : Fin d → ℝ} (hvar : ∀ i k, Var[fun ω ↦ Z i ω k; P] ≤ σSq k)
    (N : ℕ) (k : Fin d) (hN : 0 < N) :
    ∫ ω, ((N : ℝ)⁻¹ * (∑ i : Fin N, Z i.1 ω k) - μ k) ^ 2 ∂P ≤ σSq k / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  let Y : Fin N → Ω → ℝ := fun i ω ↦ (N : ℝ)⁻¹ * (Z i.1 ω k - μ k)
  have hY_mem : ∀ i : Fin N, MemLp (Y i) 2 P := fun i ↦
    ((hmem i.1 k).sub (memLp_const (μ k))).const_mul (N : ℝ)⁻¹
  have hY_int : ∀ i : Fin N, Integrable (Y i) P := fun i ↦ (hY_mem i).integrable one_le_two
  have hZ_int : ∀ i : ℕ, Integrable (fun ω ↦ Z i ω k) P := fun i ↦ (hmem i k).integrable one_le_two
  have hY_mean : ∀ i : Fin N, P[Y i] = 0 := fun i ↦ by
    change ∫ ω, (N : ℝ)⁻¹ * (Z i.1 ω k - μ k) ∂P = 0
    rw [integral_const_mul, integral_sub (hZ_int i.1) (integrable_const _), integral_const,
      probReal_univ, one_smul, hmean i.1 k, sub_self, mul_zero]
  let S_k : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * (∑ i : Fin N, Z i.1 ω k) - μ k
  have hsum_eq : S_k = ∑ i : Fin N, Y i := by
    ext ω
    simp only [S_k, Y, Finset.sum_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']
  have hS_mem : MemLp S_k 2 P := by
    rw [hsum_eq]
    exact memLp_finsetSum' Finset.univ fun i _ ↦ hY_mem i
  have hS_mean : P[S_k] = 0 := by
    rw [hsum_eq]
    change ∫ ω, (∑ i : Fin N, Y i) ω ∂P = 0
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ hY_int i]
    simp [hY_mean]
  have hvar_sum : Var[S_k; P] = ∑ i : Fin N, Var[Y i; P] := by
    rw [hsum_eq, variance_sum hY_mem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · exact covariance_self (hY_mem i).aemeasurable
    · intro j _ hji
      have hcov : cov[Y i, Y j; P] =
          (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * cov[fun ω ↦ Z i.1 ω k, fun ω ↦ Z j.1 ω k; P]) := by
        simp only [Y]
        rw [covariance_const_mul_left, covariance_const_mul_right,
          covariance_sub_const_left (hZ_int i.1) (μ k),
          covariance_sub_const_right (hZ_int j.1) (μ k)]
      rw [hcov, huncorr i.1 j.1 k (Fin.val_ne_of_ne hji.symm), mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hvar_eq_int : Var[S_k; P] = ∫ ω, (S_k ω) ^ 2 ∂P := by
    rw [variance_eq_integral hS_mem.aemeasurable, hS_mean]
    simp
  change ∫ ω, (S_k ω) ^ 2 ∂P ≤ σSq k / (N : ℝ)
  rw [← hvar_eq_int, hvar_sum]
  calc ∑ i : Fin N, Var[Y i; P]
      = ∑ i : Fin N, ((N : ℝ)⁻¹) ^ 2 * Var[fun ω ↦ Z i.1 ω k; P] := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Y]
        rw [variance_const_mul, variance_sub_const ((hmem i.1 k).aestronglyMeasurable)]
    _ ≤ ∑ i : Fin N, ((N : ℝ)⁻¹) ^ 2 * σSq k :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hvar i.1 k) (sq_nonneg _)
    _ = σSq k / (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

/-- Sample-average $O_p(N^{-1/2})$ convergence for uncorrelated random vectors in
`EuclideanSpace ℝ (Fin d)` with common mean `μ` and finite coordinate variances:
$\frac{1}{N} \sum_{i=1}^N Z_i - \mu = O_p(N^{-1/2})$. -/
theorem isBigOInProbability_sampleAvg_sub_of_uncorrelated {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    (hmem : ∀ i k, MemLp (fun ω ↦ Z i ω k) 2 P)
    (hmean : ∀ i k, P[fun ω ↦ Z i ω k] = μ k)
    (huncorr : ∀ i j k, i ≠ j → cov[fun ω ↦ Z i ω k, fun ω ↦ Z j ω k; P] = 0)
    {σSq : Fin d → ℝ} (hvar : ∀ i k, Var[fun ω ↦ Z i ω k; P] ≤ σSq k) :
    IsBigOInProbability (fun N ω ↦ (N : ℝ)⁻¹ • (∑ i : Fin N, Z i ω) - μ)
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P := by
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun N ω ↦ (N : ℝ)⁻¹ • (∑ i : Fin N, Z i ω) - μ
  let Sk : ℕ → Fin d → Ω → ℝ :=
    fun N k ω ↦ (N : ℝ)⁻¹ * (∑ i : Fin N, Z i.1 ω k) - μ k
  have hS_coord : ∀ (N : ℕ) (k : Fin d) (ω : Ω), S N ω k = Sk N k ω := fun N k ω ↦ by
    have hsum_k : (∑ i : Fin N, Z i.1 ω) k = ∑ i : Fin N, Z i.1 ω k := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    change (N : ℝ)⁻¹ * (∑ i : Fin N, Z i.1 ω) k - μ k = Sk N k ω
    rw [hsum_k]
  have hint_coord : ∀ (N : ℕ) (k : Fin d), Integrable (fun ω ↦ (Sk N k ω) ^ 2) P := fun N k ↦ by
    have hsum_mem : MemLp (∑ i : Fin N, fun ω ↦ Z i.1 ω k) 2 P :=
      memLp_finsetSum' Finset.univ fun i _ ↦ hmem i.1 k
    have hmem_k : MemLp (Sk N k) 2 P := by
      have h1 : MemLp (fun ω ↦ (N : ℝ)⁻¹ * (∑ i : Fin N, (fun ω' ↦ Z i.1 ω' k)) ω - μ k) 2 P :=
        (hsum_mem.const_mul (N : ℝ)⁻¹).sub (memLp_const (μ k))
      simpa only [Sk, Finset.sum_apply] using h1
    exact hmem_k.integrable_sq
  have hnorm_sq : ∀ N ω, ‖S N ω‖ ^ 2 = ∑ k : Fin d, (Sk N k ω) ^ 2 := fun N ω ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, hS_coord N k ω]
  have hint_S : ∀ N, Integrable (fun ω ↦ ‖S N ω‖ ^ 2) P := fun N ↦ by
    have hsum_int : Integrable (fun ω ↦ ∑ k : Fin d, (Sk N k ω) ^ 2) P :=
      integrable_finsetSum Finset.univ fun k _ ↦ hint_coord N k
    exact hsum_int.congr (ae_of_all _ fun ω ↦ (hnorm_sq N ω).symm)
  have hV_nonneg : 0 ≤ ∑ k : Fin d, σSq k :=
    Finset.sum_nonneg fun k _ ↦ le_trans (variance_nonneg _ _) (hvar 0 k)
  refine isBigOInProbability_rpow_neg_half_of_integral_sq_le hint_S hV_nonneg fun N hN ↦ ?_
  have hint_eq : ∫ ω, ‖S N ω‖ ^ 2 ∂P = ∫ ω, ∑ k : Fin d, (Sk N k ω) ^ 2 ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ hnorm_sq N ω)
  rw [hint_eq, integral_finsetSum Finset.univ fun k _ ↦ hint_coord N k, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact sampleAvg_coord_sq_le hmem hmean huncorr hvar N k hN

/-- Rescaling an $O_p(N^{-1/2})$ sequence by $N$ yields an $O_p(N^{1/2})$ sequence
(Aitchison & Silvey 1958 scaling comparison in `\label{subsec:MLE}`, line 206). -/
theorem isBigOInProbability_natCast_smul_rpow_half [NormedSpace ℝ E]
    {P : Measure Ω} {X : ℕ → Ω → E}
    (hX : IsBigOInProbability X (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P) :
    IsBigOInProbability (fun N ω ↦ (N : ℝ) • X N ω)
      (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ)) P := by
  have hr_pos : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _
  refine ⟨hr_pos, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK, hXK⟩ := hX.2 ε hε
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hXK] with N hN hXN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hscalar : ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (N : ℝ) = ((N : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    rw [Real.rpow_neg hNpos.le, inv_inv, inv_mul_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hNpos _).ne',
      ← Real.rpow_add hNpos]
    norm_num
  have hset : {ω | K < ‖((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ • ((N : ℝ) • X N ω)‖} =
      {ω | K < ‖((N : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ • X N ω‖} := by
    ext ω
    simp only [mem_ofPred_eq, smul_smul, hscalar]
  rw [hset]
  exact hXN

end StochasticOrder

end Papers.arxiv_2606_07984
