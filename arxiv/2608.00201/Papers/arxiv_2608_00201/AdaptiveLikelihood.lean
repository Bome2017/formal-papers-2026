module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Lee, Xiaoou Li, "On the
   Asymptotics of Item Selection in Multidimensional Computerized Adaptive Testing",
   arXiv:2608.00201, https://arxiv.org/abs/2608.00201. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00201.Criteria
public import Papers.arxiv_2608_00201.Model

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Adaptive Finite-Horizon M2PL Likelihood Family and Structural Errata

This module establishes the adaptive finite-horizon multidimensional two-parameter logistic (M2PL)
likelihood family and formalizes two structural errata in `main.tex`:

1. **Adaptive Finite-Horizon M2PL Likelihood Family**: canonical trajectory item map
   `adaptiveItem`, full-history adapter `adaptiveRuleOfHist`, trajectory probability mass
   `m2plAdaptiveProb`, adaptive probability law `m2plAdaptiveLaw` on `Fin t → Bool`, exact
   expectation formula `integral_m2plAdaptiveLaw`, zero-mean score identity `E_θ[S_t(θ)] = 0`,
   covariance-Fisher identity `E_θ[S_t(θ) S_t(θ)ᵀ] = E_θ[Λ_t(θ)]`, and automatic Fréchet
   differentiability of `θ ↦ E_θ[θ_hat]`.
2. **Erratum 1 (Initialization of weighted A-optimality for `d ≥ 2`)**: extended-real and
   totalized one-step selection scores `waSelectionScoreWithTop` and `waSelectionScore`, the
   `d = 3` uninitialized counterexample `erratum_waOptimal_uninitialized_counterexample` satisfying
   Assumptions 1, 3, and 4 while degenerating to `(1, 0, 0) ≠ (1/3, 1/3, 1/3)` and violating
   eigen-growth and asymptotic optimality, and deterministic full-rank warm-start construction
   `exists_fullRank_warmStart_of_spanning`.
3. **Erratum 2 (Vacuity of finite-sample unbiasedness)**:
   `not_exists_unbiased_m2plEstimator_of_nonempty_interior` proves via complex analytic continuation
   on a strip around `ℝ` that no estimator on `Fin T → Bool` can be unbiased on any set with
   nonempty interior when `0 < d_I`.

## Main declarations

- `Papers.«arxiv-2608.00201».adaptiveItem`, `Papers.«arxiv-2608.00201».adaptiveRuleOfHist`,
  `Papers.«arxiv-2608.00201».m2plAdaptiveProb`, `Papers.«arxiv-2608.00201».m2plAdaptiveLaw`,
  `Papers.«arxiv-2608.00201».isProbabilityMeasure_m2plAdaptiveLaw`,
  `Papers.«arxiv-2608.00201».integral_m2plAdaptiveLaw`,
  `Papers.«arxiv-2608.00201».m2plAdaptiveScore`, `Papers.«arxiv-2608.00201».m2plAdaptiveCumInfo`,
  `Papers.«arxiv-2608.00201».integral_m2plAdaptiveScore_eq_zero`,
  `Papers.«arxiv-2608.00201».integral_vecMulVec_m2plAdaptiveScore_eq`,
  `Papers.«arxiv-2608.00201».mean_m2plAdaptiveEstimator_hasFDerivAt`.
- `Papers.«arxiv-2608.00201».waSelectionScoreWithTop`, `Papers.«arxiv-2608.00201».waSelectionScore`,
  `Papers.«arxiv-2608.00201».m2plEmpFreq`, `Papers.«arxiv-2608.00201».m2plSimplexOptVal`,
  `Papers.«arxiv-2608.00201».erratum_waOptimal_uninitialized_counterexample`,
  `Papers.«arxiv-2608.00201».exists_fullRank_warmStart_of_spanning`.
- `Papers.«arxiv-2608.00201».not_exists_unbiased_m2plEstimator_of_nonempty_interior`.

## Source correspondence

- `main.tex` (`arXiv:2608.00201v1`):
  - `\label{sub:itemselection}`, `\label{e:cumulative_fisher}`, `\label{e:wa-optimal}`
  - `\label{ass:r1}`, `\label{ass:compact}`, `\label{ass:dimension}`, `\label{ass:information1}`
  - `\label{thm:optimality}`(2), `\label{eq:freqlimit}`, `\label{eq:upperbound}`,
    `\label{rem:unbiased}`
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_00201

open ProbabilityTheory

/-! ### 1. Adaptive Finite-Horizon M2PL Likelihood Family -/

section AdaptiveLikelihood

variable {J ι : Type*} [Fintype ι]

/-- Item selected at step `s : Fin t` along response trajectory `y : Fin t → Bool` by a
deterministic adaptive selection rule `rule : (k : ℕ) → (Fin k → Bool) → J`. -/
def adaptiveItem (rule : (k : ℕ) → (Fin k → Bool) → J) {t : ℕ} (s : Fin t)
    (y : Fin t → Bool) : J :=
  rule s.1 (fun k : Fin s.1 ↦ y ⟨k.1, lt_trans k.isLt s.isLt⟩)

theorem adaptiveItem_def (rule : (k : ℕ) → (Fin k → Bool) → J) {t : ℕ} (s : Fin t)
    (y : Fin t → Bool) :
    adaptiveItem rule s y = rule s.1 (fun k : Fin s.1 ↦ y ⟨k.1, lt_trans k.isLt s.isLt⟩) := rfl

@[simp, grind =]
theorem adaptiveItem_castSucc_snoc (rule : (k : ℕ) → (Fin k → Bool) → J) {t : ℕ}
    (y : Fin t → Bool) (bLast : Bool) (s : Fin t) :
    adaptiveItem rule (Fin.castSucc s) (Fin.snoc y bLast) = adaptiveItem rule s y := by
  simp only [adaptiveItem_def, Fin.val_castSucc]
  congr 1; ext k
  exact Fin.snoc_castSucc (α := fun _ ↦ Bool) bLast y ⟨k.1, lt_trans k.isLt s.isLt⟩

@[simp, grind =]
theorem adaptiveItem_last_snoc (rule : (k : ℕ) → (Fin k → Bool) → J) {t : ℕ}
    (y : Fin t → Bool) (bLast : Bool) :
    adaptiveItem rule (Fin.last t) (Fin.snoc y bLast) = rule t y := by
  simp only [adaptiveItem_def, Fin.val_last]
  congr 1; ext k; exact Fin.snoc_castSucc (α := fun _ ↦ Bool) bLast y k

/-- Converts a full-history deterministic selection rule `(k : ℕ) → (Fin k → J × Bool) → J`
into a response-indexed deterministic rule `(k : ℕ) → (Fin k → Bool) → J`. -/
def adaptiveRuleOfHist (ruleH : (k : ℕ) → (Fin k → J × Bool) → J) :
    (k : ℕ) → (Fin k → Bool) → J
  | k, y => ruleH k fun i ↦
      (adaptiveRuleOfHist ruleH i.1 (fun m ↦ y ⟨m.1, lt_trans m.isLt i.isLt⟩), y i)

theorem adaptiveRuleOfHist_eq (ruleH : (k : ℕ) → (Fin k → J × Bool) → J) (k : ℕ)
    (y : Fin k → Bool) :
    adaptiveRuleOfHist ruleH k y =
      ruleH k fun i ↦ (adaptiveRuleOfHist ruleH i.1
        (fun m ↦ y ⟨m.1, lt_trans m.isLt i.isLt⟩), y i) := by
  rw [adaptiveRuleOfHist]

section ProbAndLaw

variable (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)

private lemma measure_sum_apply {Ω κ : Type*} [MeasurableSpace Ω] (s : Finset κ)
    (f : κ → Measure Ω) (A : Set Ω) : (∑ x ∈ s, f x) A = ∑ x ∈ s, f x A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih => simp [Finset.sum_insert hk, ih]

/-- Trajectory probability mass `∏ s : Fin t, m2plDensity α b (adaptiveItem rule s y) θ (y s)`
under an adaptive selection rule `rule` at parameter `θ`. -/
def m2plAdaptiveProb (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) : ℝ :=
  ∏ s : Fin t, m2plDensity α b (adaptiveItem rule s y) θ (y s)

theorem m2plAdaptiveProb_def (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) :
    m2plAdaptiveProb α b rule t θ y =
      ∏ s : Fin t, m2plDensity α b (adaptiveItem rule s y) θ (y s) := rfl

theorem m2plAdaptiveProb_pos (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) :
    0 < m2plAdaptiveProb α b rule t θ y :=
  Finset.prod_pos fun s _ ↦ m2plDensity_pos α b _ θ (y s)

theorem m2plAdaptiveProb_nonneg (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) :
    0 ≤ m2plAdaptiveProb α b rule t θ y :=
  (m2plAdaptiveProb_pos α b rule t θ y).le

@[simp, grind =]
theorem m2plAdaptiveProb_zero (rule : (k : ℕ) → (Fin k → Bool) → J)
    (θ : EuclideanSpace ℝ ι) (y : Fin 0 → Bool) :
    m2plAdaptiveProb α b rule 0 θ y = 1 := by
  simp [m2plAdaptiveProb_def]

theorem m2plAdaptiveProb_snoc (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) (bLast : Bool) :
    m2plAdaptiveProb α b rule (t + 1) θ (Fin.snoc y bLast) =
      m2plAdaptiveProb α b rule t θ y * m2plDensity α b (rule t y) θ bLast := by
  rw [m2plAdaptiveProb_def, Fin.prod_univ_castSucc, m2plAdaptiveProb_def]
  simp only [adaptiveItem_castSucc_snoc, adaptiveItem_last_snoc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma sum_fin_succ_snoc {E : Type*} [AddCommMonoid E] (t : ℕ)
    (f : (Fin (t + 1) → Bool) → E) :
    ∑ y : Fin (t + 1) → Bool, f y =
      ∑ y : Fin t → Bool, (f (Fin.snoc y true) + f (Fin.snoc y false)) := by
  let e : (Fin t → Bool) × Bool ≃ (Fin (t + 1) → Bool) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun y ↦ (Fin.init y, y (Fin.last t))
      left_inv := fun ⟨y, b⟩ ↦ by ext i <;> simp [Fin.init_snoc]
      right_inv := fun y ↦ Fin.snoc_init_self y }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [e]

private lemma m2plDensity_true_add_false (j : J) (θ : EuclideanSpace ℝ ι) :
    m2plDensity α b j θ true + m2plDensity α b j θ false = 1 := by
  simp [m2plDensity_true, m2plDensity_false]

theorem sum_m2plAdaptiveProb_eq_one (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    ∑ y : Fin t → Bool, m2plAdaptiveProb α b rule t θ y = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_fin_succ_snoc]
    simp_rw [m2plAdaptiveProb_snoc, ← mul_add, m2plDensity_true_add_false, mul_one, ih]

/-- Finite-horizon adaptive M2PL probability measure on `Fin t → Bool`. -/
def m2plAdaptiveLaw (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) : Measure (Fin t → Bool) :=
  ∑ y : Fin t → Bool, ENNReal.ofReal (m2plAdaptiveProb α b rule t θ y) • Measure.dirac y

theorem m2plAdaptiveLaw_def (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    m2plAdaptiveLaw α b rule t θ =
      ∑ y : Fin t → Bool, ENNReal.ofReal (m2plAdaptiveProb α b rule t θ y) • Measure.dirac y :=
  rfl

@[simp, grind =]
theorem m2plAdaptiveLaw_apply_singleton (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) :
    m2plAdaptiveLaw α b rule t θ {y} = ENNReal.ofReal (m2plAdaptiveProb α b rule t θ y) := by
  rw [m2plAdaptiveLaw_def, measure_sum_apply]
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton y), Set.indicator_apply, eq_comm]

theorem isProbabilityMeasure_m2plAdaptiveLaw (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) : IsProbabilityMeasure (m2plAdaptiveLaw α b rule t θ) := by
  refine ⟨?_⟩
  rw [m2plAdaptiveLaw_def, measure_sum_apply]
  simp only [smul_apply, Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ m2plAdaptiveProb_nonneg α b rule t θ y,
    sum_m2plAdaptiveProb_eq_one, ENNReal.ofReal_one]

theorem integral_m2plAdaptiveLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ) (θ : EuclideanSpace ℝ ι)
    (f : (Fin t → Bool) → E) :
    ∫ y, f y ∂(m2plAdaptiveLaw α b rule t θ) =
      ∑ y : Fin t → Bool, m2plAdaptiveProb α b rule t θ y • f y := by
  have _ : IsProbabilityMeasure (m2plAdaptiveLaw α b rule t θ) :=
    isProbabilityMeasure_m2plAdaptiveLaw α b rule t θ
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real_def, m2plAdaptiveLaw_apply_singleton,
    ENNReal.toReal_ofReal (m2plAdaptiveProb_nonneg α b rule t θ y)]

/-- Adaptive M2PL trajectory score vector
`S_t(θ, y) = ∑ s : Fin t, ((if y s then 1 else 0) - p_{j_s(y)}(θ)) • α_{j_s(y)}`. -/
def m2plAdaptiveScore (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) : EuclideanSpace ℝ ι :=
  ∑ s : Fin t, ((if y s then (1 : ℝ) else 0) - m2plProb α b (adaptiveItem rule s y) θ) •
    α (adaptiveItem rule s y)

theorem m2plAdaptiveScore_def (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) :
    m2plAdaptiveScore α b rule t θ y = ∑ s : Fin t,
      ((if y s then (1 : ℝ) else 0) - m2plProb α b (adaptiveItem rule s y) θ) •
        α (adaptiveItem rule s y) := rfl

@[simp, grind =]
theorem m2plAdaptiveScore_zero (rule : (k : ℕ) → (Fin k → Bool) → J)
    (θ : EuclideanSpace ℝ ι) (y : Fin 0 → Bool) :
    m2plAdaptiveScore α b rule 0 θ y = 0 := by
  simp [m2plAdaptiveScore_def]

theorem m2plAdaptiveScore_snoc (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) (bLast : Bool) :
    m2plAdaptiveScore α b rule (t + 1) θ (Fin.snoc y bLast) =
      m2plAdaptiveScore α b rule t θ y +
        ((if bLast then (1 : ℝ) else 0) - m2plProb α b (rule t y) θ) • α (rule t y) := by
  rw [m2plAdaptiveScore_def, Fin.sum_univ_castSucc, m2plAdaptiveScore_def]
  simp only [adaptiveItem_castSucc_snoc, adaptiveItem_last_snoc, Fin.snoc_castSucc, Fin.snoc_last]

/-- Adaptive cumulative Fisher information matrix
`Λ_t(θ, y) = ∑ s : Fin t, I_{j_s(y)}(θ)`. -/
def m2plAdaptiveCumInfo (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) : Matrix ι ι ℝ :=
  ∑ s : Fin t, m2plItemInfo α b (adaptiveItem rule s y) θ

theorem m2plAdaptiveCumInfo_def (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) :
    m2plAdaptiveCumInfo α b rule t θ y =
      ∑ s : Fin t, m2plItemInfo α b (adaptiveItem rule s y) θ := rfl

@[simp, grind =]
theorem m2plAdaptiveCumInfo_zero (rule : (k : ℕ) → (Fin k → Bool) → J)
    (θ : EuclideanSpace ℝ ι) (y : Fin 0 → Bool) :
    m2plAdaptiveCumInfo α b rule 0 θ y = 0 := by
  simp [m2plAdaptiveCumInfo_def]

theorem m2plAdaptiveCumInfo_snoc (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) (bLast : Bool) :
    m2plAdaptiveCumInfo α b rule (t + 1) θ (Fin.snoc y bLast) =
      m2plAdaptiveCumInfo α b rule t θ y + m2plItemInfo α b (rule t y) θ := by
  rw [m2plAdaptiveCumInfo_def, Fin.sum_univ_castSucc, m2plAdaptiveCumInfo_def]
  simp only [adaptiveItem_castSucc_snoc, adaptiveItem_last_snoc]

theorem m2plAdaptiveCumInfo_posSemidef (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) :
    (m2plAdaptiveCumInfo α b rule t θ y).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ ↦ m2plItemInfo_posSemidef α b _ θ

theorem m2plAdaptiveCumInfo_isHermitian (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) :
    (m2plAdaptiveCumInfo α b rule t θ y).IsHermitian :=
  (m2plAdaptiveCumInfo_posSemidef α b rule t θ y).isHermitian

/-- Exact Fréchet derivative of the adaptive trajectory probability
`θ ↦ m2plAdaptiveProb α b rule t θ y`. -/
theorem m2plAdaptiveProb_hasFDerivAt (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (y : Fin t → Bool) :
    HasFDerivAt (fun v ↦ m2plAdaptiveProb α b rule t v y)
      ((m2plAdaptiveProb α b rule t θ y) •
        (innerSL ℝ (m2plAdaptiveScore α b rule t θ y))) θ := by
  classical
  have heq : (fun v ↦ m2plAdaptiveProb α b rule t v y) =
      fun v ↦ Real.exp (∑ s : Fin t, m2plLogLik α b (adaptiveItem rule s y) v (y s)) := by
    ext v
    rw [m2plAdaptiveProb_def, Real.exp_sum]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [← log_m2plDensity_eq_m2plLogLik, Real.exp_log (m2plDensity_pos α b _ v (y s))]
  rw [heq]
  have hsum : HasFDerivAt
      (fun v ↦ ∑ s : Fin t, m2plLogLik α b (adaptiveItem rule s y) v (y s))
      (innerSL ℝ (m2plAdaptiveScore α b rule t θ y)) θ := by
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun s (_ : s ∈ Finset.univ) ↦
        (m2plLogLik_hasGradientAt α b (adaptiveItem rule s y) θ (y s)).hasFDerivAt)
    refine h1.congr_fderiv ?_
    ext v
    simp [m2plAdaptiveScore_def]
  have hcomp := (Real.hasDerivAt_exp
    (∑ s : Fin t, m2plLogLik α b (adaptiveItem rule s y) θ (y s))).comp_hasFDerivAt θ hsum
  refine hcomp.congr_fderiv ?_
  have hprob := congrFun heq θ
  change Real.exp (∑ s : Fin t, m2plLogLik α b (adaptiveItem rule s y) θ (y s)) • _ = _
  rw [← hprob]

/-- Zero-mean score identity: `E_θ[S_t(θ)] = 0` under `m2plAdaptiveLaw α b rule t θ`. -/
theorem integral_m2plAdaptiveScore_eq_zero (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    ∫ y, m2plAdaptiveScore α b rule t θ y ∂(m2plAdaptiveLaw α b rule t θ) = 0 := by
  rw [integral_m2plAdaptiveLaw]
  have hsum_deriv := HasFDerivAt.fun_sum (u := Finset.univ)
    fun y (_ : y ∈ Finset.univ) ↦ m2plAdaptiveProb_hasFDerivAt α b rule t θ y
  have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ))
      (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ) θ := hasFDerivAt_const (1 : ℝ) θ
  have huniq := (hsum_deriv.congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ (sum_m2plAdaptiveProb_eq_one α b rule t v).symm)).unique
      hconst
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left]
  have hv := DFunLike.congr_fun huniq v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, zero_apply] at hv
  rw [sum_inner]
  exact (Finset.sum_congr rfl fun y _ ↦ real_inner_smul_left _ _ _).trans hv

/-- Exact covariance-Fisher identity:
`E_θ[S_t(θ) S_t(θ)ᵀ] = E_θ[Λ_t(θ)]` under `m2plAdaptiveLaw α b rule t θ`. -/
theorem integral_vecMulVec_m2plAdaptiveScore_eq [DecidableEq ι]
    (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ) (θ : EuclideanSpace ℝ ι) :
    ∫ y, Matrix.vecMulVec (m2plAdaptiveScore α b rule t θ y).ofLp
        (m2plAdaptiveScore α b rule t θ y).ofLp ∂(m2plAdaptiveLaw α b rule t θ) =
      ∫ y, m2plAdaptiveCumInfo α b rule t θ y ∂(m2plAdaptiveLaw α b rule t θ) := by
  rw [integral_m2plAdaptiveLaw, integral_m2plAdaptiveLaw]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_fin_succ_snoc, sum_fin_succ_snoc]
    have hstep : ∀ y : Fin t → Bool,
        m2plAdaptiveProb α b rule (t + 1) θ (Fin.snoc y true) •
          Matrix.vecMulVec (m2plAdaptiveScore α b rule (t + 1) θ (Fin.snoc y true)).ofLp
            (m2plAdaptiveScore α b rule (t + 1) θ (Fin.snoc y true)).ofLp +
        m2plAdaptiveProb α b rule (t + 1) θ (Fin.snoc y false) •
          Matrix.vecMulVec (m2plAdaptiveScore α b rule (t + 1) θ (Fin.snoc y false)).ofLp
            (m2plAdaptiveScore α b rule (t + 1) θ (Fin.snoc y false)).ofLp =
        m2plAdaptiveProb α b rule t θ y •
          Matrix.vecMulVec (m2plAdaptiveScore α b rule t θ y).ofLp
            (m2plAdaptiveScore α b rule t θ y).ofLp +
        m2plAdaptiveProb α b rule t θ y • m2plItemInfo α b (rule t y) θ := fun y ↦ by
      set p := m2plProb α b (rule t y) θ
      set w := m2plAdaptiveProb α b rule t θ y
      set S := m2plAdaptiveScore α b rule t θ y
      set a := α (rule t y)
      ext i k
      simp only [m2plAdaptiveProb_snoc, m2plAdaptiveScore_snoc, m2plDensity_true,
        m2plDensity_false, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, m2plItemInfo_apply, m2plScalarFisher_def]
      change w * p * ((S i + (1 - p) * a i) * (S k + (1 - p) * a k)) +
          w * (1 - p) * ((S i + (0 - p) * a i) * (S k + (0 - p) * a k)) =
        w * (S i * S k) + w * (p * (1 - p) * (a i * a k))
      ring
    have hrhs : ∀ y : Fin t → Bool,
        m2plAdaptiveProb α b rule (t + 1) θ (Fin.snoc y true) •
          m2plAdaptiveCumInfo α b rule (t + 1) θ (Fin.snoc y true) +
        m2plAdaptiveProb α b rule (t + 1) θ (Fin.snoc y false) •
          m2plAdaptiveCumInfo α b rule (t + 1) θ (Fin.snoc y false) =
        m2plAdaptiveProb α b rule t θ y • m2plAdaptiveCumInfo α b rule t θ y +
        m2plAdaptiveProb α b rule t θ y • m2plItemInfo α b (rule t y) θ := fun y ↦ by
      simp only [m2plAdaptiveProb_snoc, m2plAdaptiveCumInfo_snoc, m2plDensity_true,
        m2plDensity_false]
      ext i k
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simp_rw [hstep, hrhs, Finset.sum_add_distrib, ih]

/-- Automatic Fréchet differentiability of the expectation `θ ↦ E_θ[θ_hat]` of any estimator
`θ_hat : (Fin t → Bool) → E` under `m2plAdaptiveLaw α b rule t θ`. -/
theorem mean_m2plAdaptiveEstimator_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (θ_hat : (Fin t → Bool) → E) :
    HasFDerivAt (fun v ↦ ∫ y, θ_hat y ∂(m2plAdaptiveLaw α b rule t v))
      (∑ y : Fin t → Bool,
        ((m2plAdaptiveProb α b rule t θ y) •
          (innerSL ℝ (m2plAdaptiveScore α b rule t θ y))).smulRight
          (θ_hat y - ∫ u, θ_hat u ∂(m2plAdaptiveLaw α b rule t θ))) θ := by
  have heq : (fun v ↦ ∫ y, θ_hat y ∂(m2plAdaptiveLaw α b rule t v)) =
      fun v ↦ ∑ y : Fin t → Bool, m2plAdaptiveProb α b rule t v y • θ_hat y :=
    funext fun v ↦ integral_m2plAdaptiveLaw α b rule t v θ_hat
  rw [heq]
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ)
    fun y (_ : y ∈ Finset.univ) ↦ (m2plAdaptiveProb_hasFDerivAt α b rule t θ y).smul_const
      (θ_hat y)
  refine hsum.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul]
  have hzero : ∑ y : Fin t → Bool,
      m2plAdaptiveProb α b rule t θ y * ⟪m2plAdaptiveScore α b rule t θ y, v⟫_ℝ = 0 := by
    have hscore := integral_m2plAdaptiveScore_eq_zero α b rule t θ
    rw [integral_m2plAdaptiveLaw] at hscore
    have hv := congrArg (fun x ↦ ⟪x, v⟫_ℝ) hscore
    simpa [sum_inner, real_inner_smul_left] using hv
  rw [hzero, zero_smul, sub_zero]

theorem mean_m2plAdaptiveEstimator_fderiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (rule : (k : ℕ) → (Fin k → Bool) → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) (θ_hat : (Fin t → Bool) → E) (v : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun u ↦ ∫ y, θ_hat y ∂(m2plAdaptiveLaw α b rule t u)) θ v =
      ∫ y, ⟪m2plAdaptiveScore α b rule t θ y, v⟫_ℝ •
        (θ_hat y - ∫ u, θ_hat u ∂(m2plAdaptiveLaw α b rule t θ))
        ∂(m2plAdaptiveLaw α b rule t θ) := by
  rw [(mean_m2plAdaptiveEstimator_hasFDerivAt α b rule t θ θ_hat).fderiv]
  simp_rw [integral_m2plAdaptiveLaw, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, smul_smul]

end ProbAndLaw

end AdaptiveLikelihood

/-! ### 2. Erratum 1: Uninitialized Weighted A-Optimality and Full-Rank Warm-Start -/

section Erratum1

/-- Extended-real one-step weighted A-optimality selection score: equals
`Φ_{1, δ}((Λ + I_j(θ))⁻¹)` when `Λ + I_j(θ)` is positive definite, and `⊤` otherwise. -/
def waSelectionScoreWithTop {J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ) (δ : ℝ)
    (Λ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) (j : J)
    (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : WithTop ℝ := by
  classical
  exact if (Λ + m2plItemInfo α b j θ).PosDef then
    (weightedAOptCriterion δ (Λ + m2plItemInfo α b j θ)⁻¹ : ℝ)
  else ⊤

theorem waSelectionScoreWithTop_def {J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ) (δ : ℝ)
    (Λ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) (j : J)
    (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    waSelectionScoreWithTop α b δ Λ j θ =
      @ite (WithTop ℝ) ((Λ + m2plItemInfo α b j θ).PosDef) (Classical.propDecidable _)
        (weightedAOptCriterion δ (Λ + m2plItemInfo α b j θ)⁻¹ : ℝ) ⊤ := rfl

theorem waSelectionScoreWithTop_of_posDef {J : Type*} {d_I d_N : ℕ}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ} (δ : ℝ)
    {Λ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} {j : J}
    {θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hpd : (Λ + m2plItemInfo α b j θ).PosDef) :
    waSelectionScoreWithTop α b δ Λ j θ =
      (weightedAOptCriterion δ (Λ + m2plItemInfo α b j θ)⁻¹ : ℝ) := by
  classical
  rw [waSelectionScoreWithTop_def, ite_eq_left_iff]
  exact fun h ↦ absurd hpd h

theorem waSelectionScoreWithTop_of_not_posDef {J : Type*} {d_I d_N : ℕ}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ} (δ : ℝ)
    {Λ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} {j : J}
    {θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hnpd : ¬ (Λ + m2plItemInfo α b j θ).PosDef) :
    waSelectionScoreWithTop α b δ Λ j θ = ⊤ := by
  classical
  rw [waSelectionScoreWithTop_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hnpd

/-- Real one-step weighted A-optimality selection score under Lean's totalized matrix inverse:
`Φ_{1, δ}((Λ + I_j(θ))⁻¹)`. -/
def waSelectionScore {J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ) (δ : ℝ)
    (Λ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) (j : J)
    (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : ℝ :=
  weightedAOptCriterion δ (Λ + m2plItemInfo α b j θ)⁻¹

theorem waSelectionScore_def {J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ) (δ : ℝ)
    (Λ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) (j : J)
    (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    waSelectionScore α b δ Λ j θ = weightedAOptCriterion δ (Λ + m2plItemInfo α b j θ)⁻¹ := rfl

theorem waSelectionScore_eq_zero_of_det_eq_zero {J : Type*} {d_I d_N : ℕ}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ} (δ : ℝ)
    {Λ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} {j : J}
    {θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hdet : (Λ + m2plItemInfo α b j θ).det = 0) :
    waSelectionScore α b δ Λ j θ = 0 := by
  rw [waSelectionScore_def,
    Matrix.nonsing_inv_apply_not_isUnit (A := Λ + m2plItemInfo α b j θ)
      (fun hu ↦ not_isUnit_zero (hdet ▸ hu)),
    weightedAOptCriterion_eq_trace_mul δ Matrix.PosSemidef.zero, Matrix.mul_zero,
    Matrix.trace_zero]

/-- Empirical selection frequency vector `T⁻¹ ∑_{s=1}^T 1_{seq s = a}` for `M` item types. -/
def m2plEmpFreq {M : ℕ} (seq : ℕ → Fin M) (T : ℕ) (a : Fin M) : ℝ :=
  (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, if seq s = a then (1 : ℝ) else 0

theorem m2plEmpFreq_def {M : ℕ} (seq : ℕ → Fin M) (T : ℕ) (a : Fin M) :
    m2plEmpFreq seq T a =
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, if seq s = a then (1 : ℝ) else 0 := rfl

theorem m2plEmpFreq_nonneg {M : ℕ} (seq : ℕ → Fin M) (T : ℕ) (a : Fin M) :
    0 ≤ m2plEmpFreq seq T a := by
  rw [m2plEmpFreq_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

theorem sum_m2plEmpFreq_eq_one {M : ℕ} (seq : ℕ → Fin M) {T : ℕ} (hT : 0 < T) :
    ∑ a : Fin M, m2plEmpFreq seq T a = 1 := by
  simp_rw [m2plEmpFreq_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∑ s ∈ Finset.Icc 1 T, ∑ a : Fin M, (if seq s = a then (1 : ℝ) else 0) =
      (T : ℝ) := by
    simp [Finset.sum_ite_eq, Nat.card_Icc]
  rw [hinner, inv_mul_cancel₀ (Nat.cast_pos.mpr hT).ne']

/-- Optimal weighted A-optimality value over the positive-definite convex hull of
`{m2plItemInfo α b a θ | a : Fin M}`:
`inf_{π ∈ S^{M-1}, (∑ π_a I_a(θ)).PosDef} Φ_{1, δ}((∑ π_a I_a(θ))⁻¹)`. -/
def m2plSimplexOptVal {M d_I d_N : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ) (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : ℝ :=
  sInf ((fun A ↦ weightedAOptCriterion δ A⁻¹) ''
    {A ∈ convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)) | A.PosDef})

theorem m2plSimplexOptVal_def {M d_I d_N : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ) (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    m2plSimplexOptVal α b δ θ = sInf ((fun A ↦ weightedAOptCriterion δ A⁻¹) ''
      {A ∈ convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)) | A.PosDef}) := rfl

theorem sum_m2plItemInfo_posDef_of_span {M : ℕ} {ι : Type*} [Fintype ι]
    (α : Fin M → EuclideanSpace ℝ ι) (b : Fin M → ℝ)
    (hspan : Submodule.span ℝ (Set.range α) = ⊤) (θ : EuclideanSpace ℝ ι) :
    (∑ a : Fin M, m2plItemInfo α b a θ).PosDef := by
  classical
  have hsum_herm : (∑ a : Fin M, m2plItemInfo α b a θ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (m2plItemInfo_isHermitian α b a θ).eq
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsum_herm, fun {w} hw ↦ ?_⟩
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  have hv_ne : v ≠ 0 := fun h0 ↦ hw (congrArg WithLp.ofLp h0)
  have hex : ∃ a : Fin M, ⟪α a, v⟫_ℝ ≠ 0 := by
    by_contra hall; push Not at hall
    have hv_orth : v ∈ (Submodule.span ℝ (Set.range α))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      refine Submodule.span_induction ?_ (inner_zero_left v)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
      rintro _ ⟨a, rfl⟩; exact hall a
    rw [hspan, Submodule.top_orthogonal_eq_bot] at hv_orth
    exact hv_ne ((Submodule.mem_bot ℝ).mp hv_orth)
  obtain ⟨a₀, ha₀⟩ := hex
  have hinner : star w ⬝ᵥ ((∑ a : Fin M, m2plItemInfo α b a θ) *ᵥ w) =
      ∑ a : Fin M, m2plScalarFisher α b a θ * ⟪α a, v⟫_ℝ ^ 2 := by
    rw [star_trivial]
    simp_rw [Matrix.sum_mulVec, dotProduct_sum, dotProduct_m2plItemInfo_mulVec]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [v, EuclideanSpace.inner_eq_star_dotProduct]
  rw [hinner]
  have hterm : 0 < m2plScalarFisher α b a₀ θ * ⟪α a₀, v⟫_ℝ ^ 2 :=
    mul_pos (m2plScalarFisher_pos α b a₀ θ) (sq_pos_of_ne_zero ha₀)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun a : Fin M ↦ m2plScalarFisher α b a θ * ⟪α a, v⟫_ℝ ^ 2)
    (fun a _ ↦ mul_nonneg (m2plScalarFisher_nonneg α b a θ) (sq_nonneg ⟪α a, v⟫_ℝ))
    (Finset.mem_univ a₀))

theorem m2plSimplexOptVal_isLeast_and_eq_optimal {M d_I d_N : ℕ}
    [Nonempty (Fin d_I ⊕ Fin d_N)]
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (hspan : (∑ a : Fin M, m2plItemInfo α b a θ).PosDef) :
    ∃! M_star, M_star ∈ convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)) ∧
      M_star.PosDef ∧
      IsMinOn (fun A ↦ weightedAOptCriterion δ A⁻¹)
        {A ∈ convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)) | A.PosDef}
        M_star ∧
      weightedAOptCriterion δ M_star⁻¹ = m2plSimplexOptVal α b δ θ ∧
      IsLeast ((fun A ↦ weightedAOptCriterion δ A⁻¹) ''
        {A ∈ convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)) | A.PosDef})
        (m2plSimplexOptVal α b δ θ) := by
  obtain ⟨M_star, ⟨hM_mem, hM_pd, hM_min⟩, hM_uniq⟩ :=
    existsUnique_optimalInfoMatrix_of_spanning
      (fun a : Fin M ↦ m2plItemInfo α b a θ) hspan hδ0 hδ1
  have hleast : IsLeast ((fun A ↦ weightedAOptCriterion δ A⁻¹) ''
      {A ∈ convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)) | A.PosDef})
      (weightedAOptCriterion δ M_star⁻¹) := by
    refine ⟨⟨M_star, ⟨hM_mem, hM_pd⟩, rfl⟩, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    exact hM_min hA
  have hsInf : m2plSimplexOptVal α b δ θ = weightedAOptCriterion δ M_star⁻¹ := by
    rw [m2plSimplexOptVal_def]; exact hleast.csInf_eq
  refine ⟨M_star, ⟨hM_mem, hM_pd, hM_min, hsInf.symm, hsInf ▸ hleast⟩, ?_⟩
  intro B ⟨hB_mem, hB_pd, hB_min, _⟩
  exact hM_uniq B ⟨hB_mem, hB_pd, hB_min⟩

theorem m2plSimplexOptVal_le_of_posDef {M d_I d_N : ℕ} [Nonempty (Fin d_I ⊕ Fin d_N)]
    {α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : Fin M → ℝ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hspan : (∑ a : Fin M, m2plItemInfo α b a θ).PosDef)
    {A : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hA_mem : A ∈ convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)))
    (hA_pd : A.PosDef) :
    m2plSimplexOptVal α b δ θ ≤ weightedAOptCriterion δ A⁻¹ := by
  obtain ⟨M_star, ⟨_, _, _, _, hleast⟩, _⟩ :=
    m2plSimplexOptVal_isLeast_and_eq_optimal α b hδ0 hδ1 θ hspan
  exact hleast.2 ⟨A, ⟨hA_mem, hA_pd⟩, rfl⟩

theorem m2plSimplexOptVal_le_of_simplex {M d_I d_N : ℕ} [Nonempty (Fin d_I ⊕ Fin d_N)]
    {α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : Fin M → ℝ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hspan : (∑ a : Fin M, m2plItemInfo α b a θ).PosDef)
    {π : Fin M → ℝ} (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1)
    (hpd : (∑ a : Fin M, π a • m2plItemInfo α b a θ).PosDef) :
    m2plSimplexOptVal α b δ θ ≤
      weightedAOptCriterion δ (∑ a : Fin M, π a • m2plItemInfo α b a θ)⁻¹ := by
  have hmem : (∑ a : Fin M, π a • m2plItemInfo α b a θ) ∈
      convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)) :=
    (convex_convexHull ℝ _).sum_mem (fun a _ ↦ hπ0 a) hπ1
      fun a _ ↦ subset_convexHull ℝ _ ⟨a, rfl⟩
  exact m2plSimplexOptVal_le_of_posDef hδ0 hδ1 hspan hmem hpd

theorem m2plSimplexOptVal_eq_sInf_simplex {M d_I d_N : ℕ} [Nonempty (Fin d_I ⊕ Fin d_N)]
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (hspan : (∑ a : Fin M, m2plItemInfo α b a θ).PosDef) :
    m2plSimplexOptVal α b δ θ =
      sInf ((fun π : Fin M → ℝ ↦
        weightedAOptCriterion δ (∑ a : Fin M, π a • m2plItemInfo α b a θ)⁻¹) ''
        {π : Fin M → ℝ | (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧
          (∑ a : Fin M, π a • m2plItemInfo α b a θ).PosDef}) := by
  obtain ⟨M_star, ⟨hM_mem, hM_pd, _, hM_val, _⟩, _⟩ :=
    m2plSimplexOptVal_isLeast_and_eq_optimal α b hδ0 hδ1 θ hspan
  have hmem_simp := hM_mem
  rw [mem_convexHull_iff_exists_fintype (R := ℝ)] at hmem_simp
  obtain ⟨κ, _, w, z, hw0, hw1, hz, hz_eq⟩ := hmem_simp
  choose idx hidx using hz
  let π : Fin M → ℝ := fun a ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ idx k = a), w k
  have hπ0 : ∀ a, 0 ≤ π a := fun a ↦ Finset.sum_nonneg fun k _ ↦ hw0 k
  have hπ1 : ∑ a : Fin M, π a = 1 := by
    simp_rw [π, Finset.sum_filter]; rw [Finset.sum_comm]; simpa [Finset.mem_univ] using hw1
  have hπ_eq : ∑ a : Fin M, π a • m2plItemInfo α b a θ = M_star := by
    rw [← hz_eq]; simp_rw [π, Finset.sum_filter, Finset.sum_smul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp [hidx k]
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · exact ⟨_, ⟨π, ⟨hπ0, hπ1, hπ_eq ▸ hM_pd⟩, rfl⟩⟩
    · rintro _ ⟨π', ⟨hπ'0, hπ'1, hπ'pd⟩, rfl⟩
      exact m2plSimplexOptVal_le_of_simplex hδ0 hδ1 hspan hπ'0 hπ'1 hπ'pd
  · refine csInf_le ?_ ⟨π, ⟨hπ0, hπ1, hπ_eq ▸ hM_pd⟩, by dsimp only; rw [hπ_eq, hM_val]⟩
    exact ⟨m2plSimplexOptVal α b δ θ, by
      rintro _ ⟨π', ⟨hπ'0, hπ'1, hπ'pd⟩, rfl⟩
      exact m2plSimplexOptVal_le_of_simplex hδ0 hδ1 hspan hπ'0 hπ'1 hπ'pd⟩

theorem m2plSimplexOptVal_pos {M d_I d_N : ℕ} [Nonempty (Fin d_I ⊕ Fin d_N)]
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (hspan : (∑ a : Fin M, m2plItemInfo α b a θ).PosDef) :
    0 < m2plSimplexOptVal α b δ θ := by
  obtain ⟨M_star, ⟨_, hM_pd, _, hM_val, _⟩, _⟩ :=
    m2plSimplexOptVal_isLeast_and_eq_optimal α b hδ0 hδ1 θ hspan
  rw [← hM_val, weightedAOptCriterion_eq_trace_mul δ hM_pd.inv.posSemidef]
  have hm : 0 < min (1 : ℝ) δ := lt_min zero_lt_one hδ0
  have hle : min (1 : ℝ) δ * M_star⁻¹.trace ≤ (weightSqDiag d_I d_N δ * M_star⁻¹).trace := by
    simp only [weightSqDiag_def, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right ?_ hM_pd.inv.posSemidef.diag_nonneg
    cases i <;> simp
  exact lt_of_lt_of_le (mul_pos hm hM_pd.inv.trace_pos) hle

/-- **Deterministic full-rank warm-start construction**: whenever `{α j}` spans
`EuclideanSpace ℝ ι` (Assumption 4), there exists a deterministic prefix `seq` of length
`t₀ ≤ Fintype.card ι` using distinct items whose cumulative Fisher information matrix
`m2plCumInfo α b seq t₀ θ` is positive definite for all `θ`. -/
theorem exists_fullRank_warmStart_of_spanning {J ι : Type*} [Fintype ι] [Nonempty ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)
    (hspan : Submodule.span ℝ (Set.range α) = ⊤) :
    ∃ (t₀ : ℕ) (seq : ℕ → J), t₀ ≤ Fintype.card ι ∧
      Set.InjOn seq (Finset.Icc 1 t₀) ∧ ∀ θ, (m2plCumInfo α b seq t₀ θ).PosDef := by
  classical
  have hJ_ne : Nonempty J := by
    by_contra hJ
    have hemp : Set.range α = ∅ := Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hJ)
    rw [hemp, Submodule.span_empty] at hspan
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
    have hv : v ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ ι)) := hspan ▸ trivial
    have hv0 := congrArg (fun x : EuclideanSpace ℝ ι ↦ x i₀) ((Submodule.mem_bot ℝ).mp hv)
    simp [v] at hv0
  obtain ⟨j₀⟩ := hJ_ne
  obtain ⟨s, hs_sub, hs_span_eq, hs_li⟩ := exists_linearIndependent ℝ (Set.range α)
  have hs_span : Submodule.span ℝ s = ⊤ := hs_span_eq.trans hspan
  have : Finite s := hs_li.finite
  let _ : Fintype s := (Set.toFinite s).fintype
  have hcard : Fintype.card s ≤ Fintype.card ι := by
    simpa only [finrank_euclideanSpace] using hs_li.fintype_card_le_finrank
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  choose jFun hjFun using fun k : Fin (Fintype.card s) ↦ hs_sub (e k).2
  let t₀ : ℕ := Fintype.card s
  let seq : ℕ → J := fun n ↦
    if h : 1 ≤ n ∧ n ≤ t₀ then jFun ⟨n - 1, by omega⟩ else j₀
  have hseq_eval : ∀ n (hn : 1 ≤ n ∧ n ≤ t₀), seq n = jFun ⟨n - 1, by omega⟩ := by
    intro n hn; simp [seq, hn]
  refine ⟨t₀, seq, hcard, ?_, fun θ ↦ ?_⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hn₁ hn₂
    rw [hseq_eval n₁ hn₁, hseq_eval n₂ hn₂] at heq
    have hαeq : (e ⟨n₁ - 1, by omega⟩ : EuclideanSpace ℝ ι) =
        (e ⟨n₂ - 1, by omega⟩ : EuclideanSpace ℝ ι) := by
      rw [← hjFun ⟨n₁ - 1, by omega⟩, ← hjFun ⟨n₂ - 1, by omega⟩, heq]
    have hval := congrArg Fin.val (e.injective (Subtype.ext hαeq))
    dsimp at hval; omega
  · rw [m2plCumInfo_posDef_iff_span]
    have him : α '' (seq '' (Finset.Icc 1 t₀ : Set ℕ)) = s := by
      ext x; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        rw [hseq_eval n hn, hjFun]; exact (e ⟨n - 1, by omega⟩).2
      · intro hx
        obtain ⟨k, hk⟩ := e.surjective ⟨x, hx⟩
        have hkn : 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ t₀ := ⟨Nat.succ_pos _, k.isLt⟩
        refine ⟨jFun k, ⟨k.1 + 1, hkn, ?_⟩, ?_⟩
        · rw [hseq_eval (k.1 + 1) hkn]; congr 1
        · rw [hjFun, hk]
    rw [him, hs_span]

private lemma exAlpha_dot_eq (a : Fin 3) (i : Fin 3 ⊕ Fin 0) :
    (WithLp.toLp 2 (Sum.elim (Pi.single a (1 : ℝ)) Fin.elim0 : Fin 3 ⊕ Fin 0 → ℝ)) i =
      match i with | Sum.inl j => if j = a then 1 else 0 | Sum.inr k => k.elim0 := by
  cases i with
  | inl j => simp [Pi.single_apply, eq_comm]
  | inr k => exact k.elim0

private lemma exItemInfo_apply_ne (a : Fin 3) (b : Fin 3 → ℝ)
    (θ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0)) (i : Fin 3 ⊕ Fin 0) {k₀ : Fin 3} (hk₀ : k₀ ≠ a) :
    let α : Fin 3 → EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) :=
      fun c ↦ WithLp.toLp 2 (Sum.elim (Pi.single c (1 : ℝ)) Fin.elim0)
    m2plItemInfo α b a θ i (Sum.inl k₀) = 0 := by
  simp [m2plItemInfo_apply, hk₀]

private lemma ex_cumInfo_plus_itemInfo_det_zero (t : ℕ) (j : Fin 3)
    (θ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0)) :
    let α : Fin 3 → EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) :=
      fun a ↦ WithLp.toLp 2 (Sum.elim (Pi.single a (1 : ℝ)) Fin.elim0)
    let b : Fin 3 → ℝ := 0
    (m2plCumInfo α b (fun _ ↦ 0) t θ + m2plItemInfo α b j θ).det = 0 := by
  intro α b
  have hcol : ∃ k₀ : Fin 3, k₀ ≠ 0 ∧ k₀ ≠ j := by
    fin_cases j
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  obtain ⟨k₀, hk0_0, hk0_j⟩ := hcol
  set M := m2plCumInfo α b (fun _ ↦ 0) t θ + m2plItemInfo α b j θ
  have hzero : M *ᵥ Pi.single (Sum.inl k₀) (1 : ℝ) = 0 := by
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.add_apply, m2plCumInfo_def,
      Matrix.sum_apply, Pi.zero_apply]
    rw [Finset.sum_eq_zero (fun _ _ ↦ exItemInfo_apply_ne 0 b θ i hk0_0),
      exItemInfo_apply_ne j b θ i hk0_j, add_zero]
  by_contra hdet
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hsing := congrArg (M⁻¹ *ᵥ ·) hzero
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hsing
  have h1 := congrFun hsing (Sum.inl k₀)
  simp at h1

/-- **Erratum 1 Counterexample (`\label{e:wa-optimal}`)**:
Constructs a genuine M2PL instance (`d_I = 3`, `d_N = 0`, `M = 3`, `α_a = e_a`, `b_a = 0`,
`Θ = [-1, 1]^3`, `θ_star = 0 ∈ interior Θ`, `δ = 1`, `T r = r + 1`, `J r = 3 * (r + 1)`)
satisfying Assumptions 1, 3, and 4 such that:
1. Under both `waSelectionScoreWithTop` and `waSelectionScore`, the degenerate constant sequence
   `seq _ := 0` is an argmin at every step `t ≥ 1` for every parameter estimate `θ`.
2. Its empirical frequency is `Pi.single 0 1 ≠ fun _ ↦ 1 / 3` (the unique optimal mixture at
   `θ_star = 0`, with optimal value `36`), violating `\eqref{eq:freqlimit}`.
3. `(T r)⁻¹ • Λ_{T r}(θ)` is singular with smallest eigenvalue `≤ 0` for all `r` and `θ`,
   violating Assumption 5.
4. There exists a valid MLE sequence under `seq _ := 0` whose scaled `WMSE_1` at `θ_star = 0`
   diverges to `+∞ ≠ 36`, and in fact NO estimator sequence can achieve `\eqref{eq:upperbound}`
   simultaneously at `0` and `(0, 1/2, 0) ∈ interior Θ`. -/
theorem erratum_waOptimal_uninitialized_counterexample :
    let d_I : ℕ := 3
    let d_N : ℕ := 0
    let M : ℕ := 3
    let α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) :=
      fun a ↦ WithLp.toLp 2 (Sum.elim (Pi.single a (1 : ℝ)) Fin.elim0)
    let b : Fin M → ℝ := 0
    let Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) := {θ | ∀ i, θ i ∈ Set.Icc (-1 : ℝ) 1}
    let θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) := 0
    let δ : ℝ := 1
    let T : ℕ → ℕ := fun r ↦ r + 1
    let J : ℕ → ℕ := fun r ↦ 3 * (r + 1)
    let seq : ℕ → Fin M := fun _ ↦ 0
    (∀ r, M ∣ J r ∧ T r ≤ J r / M) ∧ Monotone T ∧ Tendsto T atTop atTop ∧ Tendsto J atTop atTop ∧
    (Θ.Nonempty ∧ IsCompact Θ ∧ Convex ℝ Θ ∧ θ_star ∈ interior Θ) ∧
    (Submodule.span ℝ (Set.range α) = ⊤ ∧ ∀ θ, (∑ a, m2plItemInfo α b a θ).PosDef) ∧
    (∀ t ≥ 1, ∀ θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N), ∀ j : Fin M,
      ¬ (m2plCumInfo α b seq (t - 1) θ + m2plItemInfo α b j θ).PosDef ∧
      waSelectionScoreWithTop α b δ (m2plCumInfo α b seq (t - 1) θ) 0 θ ≤
        waSelectionScoreWithTop α b δ (m2plCumInfo α b seq (t - 1) θ) j θ ∧
      waSelectionScore α b δ (m2plCumInfo α b seq (t - 1) θ) 0 θ ≤
        waSelectionScore α b δ (m2plCumInfo α b seq (t - 1) θ) j θ) ∧
    (let π_star : Fin M → ℝ := fun _ ↦ 1 / 3
     (∀ a, 0 ≤ π_star a) ∧ ∑ a, π_star a = 1 ∧
     m2plSimplexOptVal α b δ θ_star = 36 ∧
     weightedAOptCriterion δ (∑ a, π_star a • m2plItemInfo α b a θ_star)⁻¹ = 36 ∧
     (∀ π : Fin M → ℝ, (∀ a, 0 ≤ π a) → ∑ a, π a = 1 →
       (∑ a, π a • m2plItemInfo α b a θ_star).PosDef →
       weightedAOptCriterion δ (∑ a, π a • m2plItemInfo α b a θ_star)⁻¹ = 36 → π = π_star) ∧
     (∀ r, m2plEmpFreq seq (T r) = Pi.single 0 1) ∧
     ¬ Tendsto (fun r ↦ m2plEmpFreq seq (T r)) atTop (𝓝 π_star)) ∧
    (∀ r, ∀ θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N),
      ¬ ((T r : ℝ)⁻¹ • m2plCumInfo α b seq (T r) θ).PosDef ∧
      ((m2plCumInfo_isHermitian α b seq (T r) θ).smul (star_trivial (T r : ℝ)⁻¹)).eigenvalues₀
        ⟨2, by decide⟩ ≤ 0) ∧
    ((∃ θ_hat : (r : ℕ) → (Fin (T r) → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N),
      (∀ r y, IsM2PLMaxLik α b Θ seq
        (fun s ↦ if h : 1 ≤ s ∧ s ≤ T r then y ⟨s - 1, by omega⟩ else false) (T r)
        (θ_hat r y)) ∧
      Tendsto (fun r ↦ (T r : ℝ) *
        m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star) δ (θ_hat r) θ_star)
        atTop atTop) ∧
     (∀ θ_hat : (r : ℕ) → (Fin (T r) → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N),
      let θ₁ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) :=
        WithLp.toLp 2 (Sum.elim ![0, (1 / 2 : ℝ), 0] Fin.elim0)
      θ₁ ∈ interior Θ ∧
      ∃ θ ∈ ({θ_star, θ₁} : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))),
        ¬ Tendsto (fun r ↦ (T r : ℝ) *
          m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ) δ (θ_hat r) θ)
          atTop (𝓝 (m2plSimplexOptVal α b δ θ)))) := by
  dsimp only
  set α : Fin 3 → EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) :=
    fun a ↦ WithLp.toLp 2 (Sum.elim (Pi.single a (1 : ℝ)) Fin.elim0)
  set b : Fin 3 → ℝ := 0
  set Θ : Set (EuclideanSpace ℝ (Fin 3 ⊕ Fin 0)) := {θ | ∀ i, θ i ∈ Set.Icc (-1 : ℝ) 1}
  set θ_star : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) := 0
  set T : ℕ → ℕ := fun r ↦ r + 1
  set J : ℕ → ℕ := fun r ↦ 3 * (r + 1)
  set seq : ℕ → Fin 3 := fun _ ↦ 0
  have hR1 : (∀ r, 3 ∣ J r ∧ T r ≤ J r / 3) ∧ Monotone T ∧ Tendsto T atTop atTop ∧
      Tendsto J atTop atTop :=
    ⟨fun r ↦ ⟨⟨r + 1, rfl⟩, by simp [J, T]⟩, fun _ _ h ↦ Nat.add_le_add_right h 1,
      tendsto_add_atTop_nat 1,
      tendsto_atTop_mono (fun r ↦ show r + 1 ≤ 3 * (r + 1) by omega) (tendsto_add_atTop_nat 1)⟩
  have hΘ_ne : Θ.Nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hΘ_eq : Θ = (EuclideanSpace.equiv (Fin 3 ⊕ Fin 0) ℝ) ⁻¹'
      Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := by
    ext θ; simp only [Θ, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_ofPred_eq]; rfl
  have hΘ_cpt : IsCompact Θ := by
    rw [hΘ_eq]
    exact (EuclideanSpace.equiv (Fin 3 ⊕ Fin 0) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hΘ_conv : Convex ℝ Θ := fun θ₁ h₁ θ₂ h₂ u v hu hv huv i ↦ by
    have h1 := h₁ i; have h2 := h₂ i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc] at h1 h2 ⊢
    constructor <;> nlinarith
  have hIoo_sub : {θ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) | ∀ i, θ i ∈ Set.Ioo (-1 : ℝ) 1} ⊆ Θ :=
    fun θ h i ↦ Set.Ioo_subset_Icc_self (h i)
  have hIoo_open : IsOpen
      {θ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) | ∀ i, θ i ∈ Set.Ioo (-1 : ℝ) 1} := by
    have heq : {θ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) | ∀ i, θ i ∈ Set.Ioo (-1 : ℝ) 1} =
        (EuclideanSpace.equiv (Fin 3 ⊕ Fin 0) ℝ) ⁻¹'
          Set.pi Set.univ fun _ ↦ Set.Ioo (-1 : ℝ) 1 := by
      ext θ; simp
    rw [heq]
    exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (EuclideanSpace.equiv (Fin 3 ⊕ Fin 0) ℝ).continuous
  have hθ_star_int : θ_star ∈ interior Θ :=
    interior_maximal hIoo_sub hIoo_open fun i ↦ by simp [θ_star]
  have hspan : Submodule.span ℝ (Set.range α) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv_sum : v = ∑ a : Fin 3, v (Sum.inl a) • α a := by
      ext i; cases i with
      | inl k => simp [α, Finset.sum_apply, Pi.single_apply]
      | inr r => exact r.elim0
    rw [hv_sum]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hsum_pd : ∀ θ, (∑ a : Fin 3, m2plItemInfo α b a θ).PosDef :=
    sum_m2plItemInfo_posDef_of_span α b hspan
  have hargmin : ∀ t ≥ 1, ∀ θ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0), ∀ j : Fin 3,
      ¬ (m2plCumInfo α b seq (t - 1) θ + m2plItemInfo α b j θ).PosDef ∧
      waSelectionScoreWithTop α b 1 (m2plCumInfo α b seq (t - 1) θ) 0 θ ≤
        waSelectionScoreWithTop α b 1 (m2plCumInfo α b seq (t - 1) θ) j θ ∧
      waSelectionScore α b 1 (m2plCumInfo α b seq (t - 1) θ) 0 θ ≤
        waSelectionScore α b 1 (m2plCumInfo α b seq (t - 1) θ) j θ := fun t _ θ j ↦ by
    have hdet : ∀ k : Fin 3, (m2plCumInfo α b seq (t - 1) θ + m2plItemInfo α b k θ).det = 0 :=
      fun k ↦ ex_cumInfo_plus_itemInfo_det_zero (t - 1) k θ
    have hnpd : ∀ k : Fin 3, ¬ (m2plCumInfo α b seq (t - 1) θ + m2plItemInfo α b k θ).PosDef :=
      fun k hpd ↦ hpd.det_pos.ne' (hdet k)
    refine ⟨hnpd j, ?_, ?_⟩
    · rw [waSelectionScoreWithTop_of_not_posDef 1 (hnpd 0),
        waSelectionScoreWithTop_of_not_posDef 1 (hnpd j)]
    · rw [waSelectionScore_eq_zero_of_det_eq_zero 1 (hdet 0),
        waSelectionScore_eq_zero_of_det_eq_zero 1 (hdet j)]
  have hI0 : ∀ a : Fin 3, m2plItemInfo α b a θ_star =
      (1 / 4 : ℝ) • Matrix.vecMulVec (α a).ofLp (α a).ofLp := fun a ↦ by
    rw [m2plItemInfo_def, m2plScalarFisher_def, m2plProb_def]
    simp [θ_star, b, Real.sigmoid_zero]; norm_num
  have hmix_diag : ∀ π : Fin 3 → ℝ,
      ∑ a : Fin 3, π a • m2plItemInfo α b a θ_star =
        Matrix.diagonal (Sum.elim (fun a ↦ (1 / 4 : ℝ) * π a) Fin.elim0) := fun π ↦ by
    ext i k
    rcases i with i | i <;> [rcases k with k | k; exact i.elim0]
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hI0, Matrix.vecMulVec_apply,
        α, Matrix.diagonal_apply, Sum.inl.injEq, Sum.elim_inl]
      fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> ring
    · exact k.elim0
  have hmix_val : ∀ π : Fin 3 → ℝ, (∀ a, 0 ≤ π a) → ∑ a, π a = 1 →
      (∑ a, π a • m2plItemInfo α b a θ_star).PosDef →
      (∀ a, 0 < π a) ∧
        weightedAOptCriterion 1 (∑ a, π a • m2plItemInfo α b a θ_star)⁻¹ =
          4 * ∑ a : Fin 3, (π a)⁻¹ := fun π _ _ hpd ↦ by
    rw [hmix_diag, Matrix.posDef_diagonal_iff] at hpd
    have hπ_pos : ∀ a, 0 < π a := fun a ↦ by
      have ha := hpd (Sum.inl a); simp only [Sum.elim_inl] at ha; linarith
    have hinv : (∑ a : Fin 3, π a • m2plItemInfo α b a θ_star)⁻¹ =
        Matrix.diagonal (Sum.elim (fun a ↦ 4 * (π a)⁻¹) Fin.elim0) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hmix_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; cases i with
      | inl a => simp only [Sum.elim_inl]; field_simp [(hπ_pos a).ne']
      | inr k => exact k.elim0
    refine ⟨hπ_pos, ?_⟩
    rw [weightedAOptCriterion_one_eq_aOptCriterion
        ((hmix_diag π ▸ Matrix.posDef_diagonal_iff.mpr hpd).inv.posSemidef),
      aOptCriterion_def, hinv, Matrix.trace_diagonal]
    simp [Fintype.sum_sum_type, Finset.mul_sum]
  let π_star : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hπ_star_pos : (∑ a : Fin 3, π_star a • m2plItemInfo α b a θ_star).PosDef := by
    rw [hmix_diag, Matrix.posDef_diagonal_iff]
    intro i; cases i with | inl a => norm_num [π_star] | inr k => exact k.elim0
  have hπ_star_val : weightedAOptCriterion 1
      (∑ a : Fin 3, π_star a • m2plItemInfo α b a θ_star)⁻¹ = 36 := by
    rw [(hmix_val π_star (fun _ ↦ by norm_num) (by norm_num [π_star]) hπ_star_pos).2]
    norm_num [π_star, Fin.sum_univ_three]
  have h_amhm : ∀ π : Fin 3 → ℝ, (∀ a, 0 < π a) → ∑ a, π a = 1 →
      36 ≤ 4 * ∑ a : Fin 3, (π a)⁻¹ ∧
      (4 * ∑ a : Fin 3, (π a)⁻¹ = 36 → π = π_star) := fun π hpos hsum ↦ by
    have hsq : 0 ≤ ∑ a : Fin 3, (3 * π a - 1) ^ 2 / π a :=
      Finset.sum_nonneg fun a _ ↦ div_nonneg (sq_nonneg _) (hpos a).le
    have hid : ∑ a : Fin 3, (3 * π a - 1) ^ 2 / π a = (∑ a : Fin 3, (π a)⁻¹) - 9 := by
      have hterm : ∀ a : Fin 3, (3 * π a - 1) ^ 2 / π a = 9 * π a - 6 + (π a)⁻¹ := fun a ↦ by
        field_simp [(hpos a).ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
      norm_num; ring
    rw [hid] at hsq
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have hzero : ∑ a : Fin 3, (3 * π a - 1) ^ 2 / π a = 0 := by rw [hid]; linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
      div_nonneg (sq_nonneg _) (hpos a).le)).mp hzero
    ext a
    rcases div_eq_zero_iff.mp (hall a (Finset.mem_univ a)) with ha0 | ha0
    · have h1 : 3 * π a - 1 = 0 := sq_eq_zero_iff.mp ha0
      dsimp only [π_star]; linarith
    · exact absurd ha0 (hpos a).ne'
  have hopt_eq : m2plSimplexOptVal α b 1 θ_star = 36 := by
    rw [m2plSimplexOptVal_eq_sInf_simplex α b zero_lt_one le_rfl θ_star (hsum_pd θ_star)]
    refine IsLeast.csInf_eq ⟨⟨π_star, ⟨fun _ ↦ by norm_num, by norm_num [π_star], hπ_star_pos⟩,
      hπ_star_val⟩, ?_⟩
    rintro _ ⟨π, ⟨hπ0, hπ1, hpd⟩, rfl⟩
    obtain ⟨hpos, hval⟩ := hmix_val π hπ0 hπ1 hpd
    dsimp only; rw [hval]; exact (h_amhm π hpos hπ1).1
  have hemp_freq : ∀ r, m2plEmpFreq seq (T r) = Pi.single 0 1 := fun r ↦ by
    ext a; rw [m2plEmpFreq_def]
    fin_cases a
    · have hTne : ((r : ℝ) + 1) ≠ 0 := by positivity
      simp [seq, Nat.card_Icc, T, inv_mul_cancel₀ hTne]
    · simp [seq]
    · simp [seq]
  have hnlim : ¬ Tendsto (fun r ↦ m2plEmpFreq seq (T r)) atTop (𝓝 π_star) := by
    intro hlim
    have h0 := (continuous_apply (0 : Fin 3)).continuousAt.tendsto.comp hlim
    simp_rw [Function.comp_def, hemp_freq, Pi.single_eq_same] at h0
    have h1 := tendsto_nhds_unique h0 tendsto_const_nhds
    norm_num [π_star] at h1
  have heigen : ∀ r, ∀ θ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0),
      ¬ ((T r : ℝ)⁻¹ • m2plCumInfo α b seq (T r) θ).PosDef ∧
      ((m2plCumInfo_isHermitian α b seq (T r) θ).smul (star_trivial (T r : ℝ)⁻¹)).eigenvalues₀
        ⟨2, by decide⟩ ≤ 0 := fun r θ ↦ by
    let A := (T r : ℝ)⁻¹ • m2plCumInfo α b seq (T r) θ
    have hA1 : A *ᵥ Pi.single (Sum.inl 1) (1 : ℝ) = 0 := by
      ext i
      simp only [A, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
        m2plCumInfo_def, Matrix.sum_apply, Pi.zero_apply]
      rw [Finset.sum_eq_zero (fun _ _ ↦ exItemInfo_apply_ne 0 b θ i (by decide)), mul_zero]
    have hnpd : ¬ A.PosDef := fun hpd ↦ by
      have hpos := hpd.dotProduct_mulVec_pos (x := Pi.single (Sum.inl 1) (1 : ℝ))
        (by intro h0; have := congrFun h0 (Sum.inl 1); simp at this)
      rw [hA1, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    refine ⟨hnpd, ?_⟩
    by_contra hgt; push Not at hgt
    let hAh := (m2plCumInfo_isHermitian α b seq (T r) θ).smul (star_trivial (T r : ℝ)⁻¹)
    have heig_pos : ∀ i : Fin 3 ⊕ Fin 0, 0 < hAh.eigenvalues i := fun i ↦ by
      let k : Fin (Fintype.card (Fin 3 ⊕ Fin 0)) :=
        (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i
      have hk_lt : (k : ℕ) ≤ 2 := by
        have hk3 : k.1 < Fintype.card (Fin 3 ⊕ Fin 0) := k.isLt
        have hcard3 : Fintype.card (Fin 3 ⊕ Fin 0) = 3 := by simp
        omega
      have hle : hAh.eigenvalues₀ ⟨2, by decide⟩ ≤ hAh.eigenvalues₀ k :=
        hAh.eigenvalues₀_antitone (a := k) (b := ⟨2, by decide⟩) (by simpa [Fin.le_def] using hk_lt)
      have heq : hAh.eigenvalues i = hAh.eigenvalues₀ k := rfl
      linarith
    exact hnpd ((Matrix.IsHermitian.posDef_iff_eigenvalues_pos hAh).mpr heig_pos)
  have hupper_mle : ∃ θ_hat : (r : ℕ) → (Fin (T r) → Bool) → EuclideanSpace ℝ (Fin 3 ⊕ Fin 0),
      (∀ r y, IsM2PLMaxLik α b Θ seq
        (fun s ↦ if h : 1 ≤ s ∧ s ≤ T r then y ⟨s - 1, by omega⟩ else false) (T r)
        (θ_hat r y)) ∧
      Tendsto (fun r ↦ (T r : ℝ) *
        m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star) 1 (θ_hat r) θ_star)
        atTop atTop := by
    let shift : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) → EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) :=
      fun v ↦ WithLp.toLp 2 (Sum.elim ![v (Sum.inl 0), 1, 1] Fin.elim0)
    let θ_hat : (r : ℕ) → (Fin (T r) → Bool) → EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) :=
      fun r y ↦ shift (m2plCanonMLE α b Θ hΘ_ne hΘ_cpt seq
        (fun s ↦ if h : 1 ≤ s ∧ s ≤ T r then y ⟨s - 1, by omega⟩ else false) (T r))
    have hshift_mem : ∀ v ∈ Θ, shift v ∈ Θ := fun v hv i ↦ by
      rcases i with i | i
      · fin_cases i
        · simpa [shift] using hv (Sum.inl 0)
        · simp [shift]
        · simp [shift]
      · exact i.elim0
    have hll_shift : ∀ resp t v,
        m2plTotalLogLik α b seq resp t (shift v) = m2plTotalLogLik α b seq resp t v := by
      intro resp t v; simp only [m2plTotalLogLik_def, m2plLogLik_def, seq]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hinner : ⟪α 0, shift v⟫_ℝ = ⟪α 0, v⟫_ℝ := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three, α, shift]
      rw [hinner]
    refine ⟨θ_hat, fun r y ↦ ?_, ?_⟩
    · set resp : ℕ → Bool := fun s ↦ if h : 1 ≤ s ∧ s ≤ T r then y ⟨s - 1, by omega⟩ else false
      have hcanon := isM2PLMaxLik_m2plCanonMLE α b Θ hΘ_ne hΘ_cpt seq resp (T r)
      refine ⟨hshift_mem _ hcanon.1, fun θ hθ ↦ ?_⟩
      rw [Set.mem_ofPred_eq, hll_shift]; exact hcanon.2 hθ
    · have hnorm : ∀ r y, 2 ≤ ‖m2plIntentionalPart (θ_hat r y - θ_star)‖ ^ 2 := fun r y ↦ by
        simp only [EuclideanSpace.real_norm_sq_eq, m2plIntentionalPart_apply,
          θ_hat, shift, θ_star, sub_zero, Fin.sum_univ_three]
        have h0 : 0 ≤ (m2plCanonMLE α b Θ hΘ_ne hΘ_cpt seq
            (fun s ↦ if h : 1 ≤ s ∧ s ≤ T r then y ⟨s - 1, by omega⟩ else false) (T r)
            (Sum.inl 0)) ^ 2 := sq_nonneg _
        norm_num; linarith
      have hwmse_ge : ∀ r, 2 ≤ m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star) 1
          (θ_hat r) θ_star := fun r ↦ by
        have _ := isProbabilityMeasure_m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star
        rw [m2plWMSE_def, m2plMSEI_def, m2plMSEN_def]
        have h1 : 2 ≤ ∫ y, ‖m2plIntentionalPart (θ_hat r y - θ_star)‖ ^ 2
            ∂(m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star) := by
          simpa using integral_mono (μ := m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star)
            (integrable_const (2 : ℝ)) Integrable.of_finite (hnorm r)
        have h2 : 0 ≤ ∫ y, ‖m2plNuisancePart (θ_hat r y - θ_star)‖ ^ 2
            ∂(m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star) :=
          integral_nonneg fun _ ↦ sq_nonneg _
        linarith
      refine tendsto_atTop_mono (fun r ↦ ?_)
        ((tendsto_natCast_atTop_atTop.comp hR1.2.2.1).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hwmse_ge r) (Nat.cast_nonneg _)
  have hupper_any : ∀ θ_hat : (r : ℕ) → (Fin (T r) → Bool) → EuclideanSpace ℝ (Fin 3 ⊕ Fin 0),
      let θ₁ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) :=
        WithLp.toLp 2 (Sum.elim ![0, (1 / 2 : ℝ), 0] Fin.elim0)
      θ₁ ∈ interior Θ ∧
      ∃ θ ∈ ({θ_star, θ₁} : Set (EuclideanSpace ℝ (Fin 3 ⊕ Fin 0))),
        ¬ Tendsto (fun r ↦ (T r : ℝ) *
          m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ) 1 (θ_hat r) θ)
          atTop (𝓝 (m2plSimplexOptVal α b 1 θ)) := by
    intro θ_hat
    let θ₁ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) :=
      WithLp.toLp 2 (Sum.elim ![0, (1 / 2 : ℝ), 0] Fin.elim0)
    have hθ₁_int : θ₁ ∈ interior Θ := interior_maximal hIoo_sub hIoo_open fun i ↦ by
      rcases i with i | i
      · fin_cases i <;> simp [θ₁]; norm_num
      · exact i.elim0
    refine ⟨hθ₁_int, ?_⟩
    have hlaw_eq : ∀ r, m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ₁ =
        m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star := fun r ↦ by
      ext s _; rw [m2plAdaptiveLaw_def, m2plAdaptiveLaw_def]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
      congr 2; rw [m2plAdaptiveProb_def, m2plAdaptiveProb_def]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hp : m2plProb α b 0 θ₁ = m2plProb α b 0 θ_star := by
        simp only [m2plProb_def, b, θ_star, θ₁]
        have hi : ⟪α 0, θ₁⟫_ℝ = ⟪α 0, θ_star⟫_ℝ := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type,
            Fin.sum_univ_three, α, θ₁, θ_star]
        rw [hi]
      simp only [adaptiveItem_def, m2plDensity_def, hp]
    have hsum_wmse : ∀ r, (1 / 8 : ℝ) ≤
          m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star) 1 (θ_hat r) θ_star +
          m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ₁) 1 (θ_hat r) θ₁ := fun r ↦ by
      rw [hlaw_eq r]
      set μ := m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star
      have _ := isProbabilityMeasure_m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star
      rw [m2plWMSE_one_eq _ _ _ Integrable.of_finite Integrable.of_finite,
        m2plWMSE_one_eq _ _ _ Integrable.of_finite Integrable.of_finite,
        ← integral_add Integrable.of_finite Integrable.of_finite]
      have hpt : ∀ y, (1 / 8 : ℝ) ≤ ‖θ_hat r y - θ_star‖ ^ 2 + ‖θ_hat r y - θ₁‖ ^ 2 := fun y ↦ by
        have h1 : (1 / 8 : ℝ) ≤ ((θ_hat r y) (Sum.inl 1) - 0) ^ 2 +
            ((θ_hat r y) (Sum.inl 1) - 1 / 2) ^ 2 := by
          nlinarith [sq_nonneg ((θ_hat r y) (Sum.inl 1) - 1 / 4)]
        have hle1 : ((θ_hat r y) (Sum.inl 1) - 0) ^ 2 ≤ ‖θ_hat r y - θ_star‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simpa [θ_star] using Finset.single_le_sum
            (f := fun i : Fin 3 ⊕ Fin 0 ↦ ((θ_hat r y - θ_star) i) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (Sum.inl (1 : Fin 3)))
        have hle2 : ((θ_hat r y) (Sum.inl 1) - 1 / 2) ^ 2 ≤ ‖θ_hat r y - θ₁‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simpa [θ₁] using Finset.single_le_sum
            (f := fun i : Fin 3 ⊕ Fin 0 ↦ ((θ_hat r y - θ₁) i) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (Sum.inl (1 : Fin 3)))
        linarith
      simpa using integral_mono (μ := μ) (integrable_const (1 / 8 : ℝ)) Integrable.of_finite hpt
    by_contra hall; push Not at hall
    have hadd := (hall θ_star (by simp)).add (hall θ₁ (by simp [θ₁]))
    have hdiv : Tendsto (fun r ↦
        m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star) 1 (θ_hat r) θ_star +
        m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ₁) 1 (θ_hat r) θ₁) atTop (𝓝 0) := by
      have hev : ∀ᶠ r in atTop,
          m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star) 1 (θ_hat r) θ_star +
          m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ₁) 1 (θ_hat r) θ₁ =
          ((T r : ℝ)⁻¹) * ((T r : ℝ) *
            m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ_star) 1 (θ_hat r) θ_star +
            (T r : ℝ) *
            m2plWMSE (m2plAdaptiveLaw α b (fun _ _ ↦ 0) (T r) θ₁) 1 (θ_hat r) θ₁) := by
        filter_upwards with r
        have hTne : (T r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos r)).ne'
        field_simp [hTne]
      have hinv : Tendsto (fun r ↦ (T r : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hR1.2.2.1)
      simpa using (tendsto_congr' hev).mpr (hinv.mul hadd)
    have hge := le_of_tendsto_of_tendsto' tendsto_const_nhds hdiv hsum_wmse
    norm_num at hge
  exact ⟨hR1.1, hR1.2.1, hR1.2.2.1, hR1.2.2.2, ⟨hΘ_ne, hΘ_cpt, hΘ_conv, hθ_star_int⟩,
    ⟨hspan, hsum_pd⟩, hargmin,
    ⟨fun _ ↦ by norm_num, by norm_num, hopt_eq, hπ_star_val,
      fun π hπ0 hπ1 hpd heq ↦
        (h_amhm π (hmix_val π hπ0 hπ1 hpd).1 hπ1).2 (by linarith [(hmix_val π hπ0 hπ1 hpd).2]),
      hemp_freq, hnlim⟩,
    heigen, hupper_mle, hupper_any⟩

end Erratum1

/-! ### 3. Erratum 2: Vacuity of Finite-Sample Unbiasedness -/

section Erratum2

/-- **Erratum 2 (`\label{thm:optimality}`(2), `\label{rem:unbiased}`)**:
For any `0 < d_I`, any item pool `(α, b)`, any parameter set `Θ` with `(interior Θ).Nonempty`,
any finite horizon `T : ℕ`, any adaptive selection rule `rule`, and any estimator
`θ_hat : (Fin T → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)`, it is FALSE that
`∀ θ ∈ Θ, E_θ[θ_hat] = θ`. -/
theorem not_exists_unbiased_m2plEstimator_of_nonempty_interior {J : Type*} {d_I d_N : ℕ}
    (hdI : 0 < d_I) (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))} (hΘ_int : (interior Θ).Nonempty)
    (T : ℕ) (rule : (k : ℕ) → (Fin k → Bool) → J)
    (θ_hat : (Fin T → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    ¬ (∀ θ ∈ Θ, ∫ y, θ_hat y ∂(m2plAdaptiveLaw α b rule T θ) = θ) := by
  intro hunb
  obtain ⟨θ₀, hθ₀_int⟩ := hΘ_int
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hθ₀_int)
  let e₀ : Fin d_I ⊕ Fin d_N := Sum.inl ⟨0, hdI⟩
  let v : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) := WithLp.toLp 2 (Pi.single e₀ (1 : ℝ))
  have hv_norm : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [v, Pi.single_apply, Finset.sum_ite_eq']
  have hv_inner : ⟪v, v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
  let u : Fin T → (Fin T → Bool) → ℝ := fun s y ↦ ⟪α (adaptiveItem rule s y), v⟫_ℝ
  let c : Fin T → (Fin T → Bool) → ℝ := fun s y ↦ ⟪α (adaptiveItem rule s y), θ₀⟫_ℝ -
    b (adaptiveItem rule s y)
  let C : ℝ := 1 + ∑ p : Fin T × (Fin T → Bool), |u p.1 p.2|
  have hC_pos : 0 < C := by positivity
  have hu_lt_C : ∀ s y, |u s y| < C := fun s y ↦ by
    have hle : |u s y| ≤ ∑ p : Fin T × (Fin T → Bool), |u p.1 p.2| :=
      Finset.single_le_sum (f := fun p : Fin T × (Fin T → Bool) ↦ |u p.1 p.2|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (s, y))
    dsimp only [C]; linarith
  let U : Set ℂ := {z : ℂ | |z.im| * C < Real.pi / 2}
  have hU_open : IsOpen U := isOpen_lt
    ((Complex.continuous_im.abs).mul continuous_const) continuous_const
  have hU_conv : Convex ℝ U := fun z₁ hz₁ z₂ hz₂ a b₁ ha hb₁ hab ↦ by
    dsimp only [U, Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
    have him : (a • z₁ + b₁ • z₂).im = a * z₁.im + b₁ * z₂.im := by
      simp [Complex.add_im, Complex.real_smul]
    change |(a • z₁ + b₁ • z₂).im| * C < Real.pi / 2
    rw [him]
    have htri : |a * z₁.im + b₁ * z₂.im| * C ≤ (a * |z₁.im| + b₁ * |z₂.im|) * C :=
      mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb₁])) hC_pos.le
    have hlt : (a * |z₁.im| + b₁ * |z₂.im|) * C < Real.pi / 2 := by
      rw [add_mul, mul_assoc, mul_assoc]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b₁ = 1 := by linarith
        simpa [hb1] using hz₂
      · rcases eq_or_lt_of_le hb₁ with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          simpa [ha1] using hz₁
        · have h1 := mul_lt_mul_of_pos_left hz₁ ha_pos
          have h2 := mul_lt_mul_of_pos_left hz₂ hb_pos
          have hpi : a * (Real.pi / 2) + b₁ * (Real.pi / 2) = Real.pi / 2 := by
            rw [← add_mul, hab, one_mul]
          linarith
    exact lt_of_le_of_lt htri hlt
  have hreal_mem : ∀ t : ℝ, (t : ℂ) ∈ U := fun t ↦ by
    change |(t : ℂ).im| * C < Real.pi / 2; simp [Real.pi_pos]
  have hU_pre : IsPreconnected U :=
    (hU_conv.isPathConnected ⟨(0 : ℂ), by simpa using hreal_mem 0⟩).isConnected.isPreconnected
  have hden_ne : ∀ z ∈ U, ∀ s y, 1 + Complex.exp ((c s y : ℂ) + (u s y : ℂ) * z) ≠ 0 :=
    fun z hz s y h0 ↦ by
      have him_lt : |((c s y : ℂ) + (u s y : ℂ) * z).im| < Real.pi / 2 := by
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          zero_mul, add_zero, abs_mul]
        calc |u s y| * |z.im| ≤ C * |z.im| :=
              mul_le_mul_of_nonneg_right (hu_lt_C s y).le (abs_nonneg z.im)
          _ = |z.im| * C := mul_comm _ _
          _ < Real.pi / 2 := hz
      have hcos : 0 < Real.cos ((c s y : ℂ) + (u s y : ℂ) * z).im :=
        Real.cos_pos_of_mem_Ioo (abs_lt.mp him_lt)
      have hre : 0 < (1 + Complex.exp ((c s y : ℂ) + (u s y : ℂ) * z)).re := by
        rw [Complex.add_re, Complex.one_re, Complex.exp_re]
        linarith [mul_pos (Real.exp_pos ((c s y : ℂ) + (u s y : ℂ) * z).re) hcos]
      rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  let Φ : ℂ → ℂ := fun z ↦ ∑ y : Fin T → Bool,
    (∏ s : Fin T, (if y s then Complex.exp ((c s y : ℂ) + (u s y : ℂ) * z) else 1) /
      (1 + Complex.exp ((c s y : ℂ) + (u s y : ℂ) * z))) * (⟪θ_hat y, v⟫_ℝ : ℂ)
  let Ψ : ℂ → ℂ := fun z ↦ (⟪θ₀, v⟫_ℝ : ℂ) + z
  have hΦ_diff : DifferentiableOn ℂ Φ U := fun z hz ↦ by
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.fun_sum fun y _ ↦
      DifferentiableAt.mul ?_ (differentiableAt_const _))
    have hprod : ∀ S : Finset (Fin T), DifferentiableAt ℂ
        (fun w ↦ ∏ s ∈ S, (if y s then Complex.exp ((c s y : ℂ) + (u s y : ℂ) * w) else 1) /
          (1 + Complex.exp ((c s y : ℂ) + (u s y : ℂ) * w))) z := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp [differentiableAt_const]
      | insert a S ha ih =>
        have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ (c a y : ℂ) + (u a y : ℂ) * w) z :=
          (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
        have hnum : DifferentiableAt ℂ
            (fun w : ℂ ↦ if y a then Complex.exp ((c a y : ℂ) + (u a y : ℂ) * w) else 1) z := by
          cases y a
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact differentiableAt_const _
          · simp only [↓reduceIte]; exact hlin.cexp
        have hfac : DifferentiableAt ℂ
            (fun w ↦ (if y a then Complex.exp ((c a y : ℂ) + (u a y : ℂ) * w) else 1) /
              (1 + Complex.exp ((c a y : ℂ) + (u a y : ℂ) * w))) z :=
          hnum.div ((differentiableAt_const _).add hlin.cexp) (hden_ne z hz a y)
        simpa only [Finset.prod_insert ha] using hfac.fun_mul ih
    exact hprod Finset.univ
  have hΨ_diff : DifferentiableOn ℂ Ψ U :=
    ((differentiable_const _).add differentiable_id).differentiableOn
  have hΦ_real : ∀ t : ℝ, Φ (t : ℂ) =
      ((∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T (θ₀ + t • v) y * ⟪θ_hat y, v⟫_ℝ : ℝ) :
        ℂ) := fun t ↦ by
    simp only [Φ, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1
    rw [m2plAdaptiveProb_def, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have harg_real : c s y + u s y * t =
        ⟪α (adaptiveItem rule s y), θ₀ + t • v⟫_ℝ - b (adaptiveItem rule s y) := by
      simp only [c, u, inner_add_right, real_inner_smul_right]; ring
    have harg : (c s y : ℂ) + (u s y : ℂ) * (t : ℂ) =
        ((⟪α (adaptiveItem rule s y), θ₀ + t • v⟫_ℝ - b (adaptiveItem rule s y) : ℝ) : ℂ) := by
      rw [← harg_real]; push_cast; rfl
    rw [harg, ← Complex.ofReal_exp]
    cases hy : y s
    · rw [ite_eq_right_iff.mpr (fun h ↦ by simp at h), m2plDensity_false,
        one_sub_m2plProb_eq_inv]
      push_cast; rw [one_div]
    · rw [ite_eq_left_iff.mpr (fun h ↦ by simp at h), m2plDensity_true, m2plProb_eq_exp_div]
      push_cast; rfl
  have hΦ_eq_Ψ_Ioo : ∀ t ∈ Set.Ioo (-r) r, Φ (t : ℂ) = Ψ (t : ℂ) := fun t ht ↦ by
    have hmem : θ₀ + t • v ∈ Θ := hr_ball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        hv_norm, mul_one]
      exact abs_lt.mpr ht
    have hunb_t := congrArg (fun x ↦ ⟪x, v⟫_ℝ) (hunb (θ₀ + t • v) hmem)
    rw [integral_m2plAdaptiveLaw, sum_inner] at hunb_t
    simp_rw [real_inner_smul_left] at hunb_t
    rw [inner_add_left, real_inner_smul_left, hv_inner, mul_one] at hunb_t
    rw [hΦ_real, hunb_t]; simp [Ψ]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Φ z = Ψ z := by
    rw [Filter.frequently_iff]; intro U' hU'; rw [mem_nhdsWithin] at hU'
    obtain ⟨V, hV_open, h0V, hVU'⟩ := hU'
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    set t : ℝ := min (r / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr_pos) (half_pos hδ_pos)
    have ht_Ioo : t ∈ Set.Ioo (-r) r :=
      ⟨by linarith, (min_le_left _ _).trans_lt (half_lt_self hr_pos)⟩
    have ht_mem : (t : ℂ) ∈ V ∩ ({0}ᶜ : Set ℂ) := by
      refine ⟨hball ?_, by simp [ht_pos.ne']⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    exact ⟨(t : ℂ), hVU' ht_mem, hΦ_eq_Ψ_Ioo t ht_Ioo⟩
  have heq_on : Set.EqOn Φ Ψ U :=
    (hΦ_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
      (hΨ_diff.analyticOnNhd hU_open) hU_pre (hreal_mem 0) hfreq
  have heq_real : ∀ t : ℝ,
      ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T (θ₀ + t • v) y * ⟪θ_hat y, v⟫_ℝ =
        ⟪θ₀, v⟫_ℝ + t := fun t ↦ by
    have hz := congrArg Complex.re (heq_on (hreal_mem t))
    rw [hΦ_real t] at hz; simpa [Ψ] using hz
  let B : ℝ := ∑ y : Fin T → Bool, |⟪θ_hat y, v⟫_ℝ|
  have hbdd : ∀ t : ℝ,
      ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T (θ₀ + t • v) y * ⟪θ_hat y, v⟫_ℝ ≤ B :=
    fun t ↦ Finset.sum_le_sum fun y _ ↦ by
      have hw1 : m2plAdaptiveProb α b rule T (θ₀ + t • v) y ≤ 1 := by
        rw [← sum_m2plAdaptiveProb_eq_one α b rule T (θ₀ + t • v)]
        exact Finset.single_le_sum (fun y' _ ↦ m2plAdaptiveProb_nonneg α b rule T (θ₀ + t • v) y')
          (Finset.mem_univ y)
      calc m2plAdaptiveProb α b rule T (θ₀ + t • v) y * ⟪θ_hat y, v⟫_ℝ
          ≤ m2plAdaptiveProb α b rule T (θ₀ + t • v) y * |⟪θ_hat y, v⟫_ℝ| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (m2plAdaptiveProb_nonneg α b rule T _ y)
        _ ≤ 1 * |⟪θ_hat y, v⟫_ℝ| := mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
        _ = |⟪θ_hat y, v⟫_ℝ| := one_mul _
  have hbad := hbdd (B - ⟪θ₀, v⟫_ℝ + 1)
  rw [heq_real] at hbad; linarith

end Erratum2

end Papers.arxiv_2608_00201
