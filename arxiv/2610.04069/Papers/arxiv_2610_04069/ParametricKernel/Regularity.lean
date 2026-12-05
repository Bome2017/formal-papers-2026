module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2610_04069.KnownKernel.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Parametric Look-Ahead Estimators: Residual Norm and Regularity Conditions

Formalizes Section 3.2 (`subsec:parametric-mse-expansion`, `sec-theory-parametric-kernel.tex`)
and Appendix B.1 (`app:proof-regularity-finite`, `appendix2.tex`) in `arXiv:2610.04069v1`:

* **Residual 2-norm** (`residualNorm`, `HasResidualNormBound`): `⨆_{μ ≠ ν} ‖(μ - ν) Q‖₂ / ‖μ - ν‖₂`,
  submultiplicativity (`l2Norm_bind_diff_sub_le`, `l2DistMeasure_bind_sub_le`), and finite-space
  bounds (`residualNorm_le_frobenius`, `residualNorm_le_l2OpNorm`).
* **Remark 3.1** (`rem:residual-norm`): every uniformly ergodic Markov kernel (`k ≥ 1`) on a
  countably infinite space has unbounded `ℓ²` operator norm
  (`rem_3_1_unbounded_l2_opNorm_of_isUniformlyErgodic`), witnessed by `constZeroKernel` on `ℕ`.
* **Conditions A & B** (`ConditionA`, `ConditionB`): uniform boundedness/Lipschitz regularity in
  `residualNorm`, dominated gradient interchange (`hasGradientAt_bind_of_dominated`), and global
  cubic remainder expansion via `kernelPiGradMatrix` trace (`tsum_inner_sq_eq_trace`).
* **Remark 3.2 & Proposition 3.1** (`rem:relaxed-parameter-space`, `prop:regularity-finite`):
  `C²` propagation (`contDiffOn_lookAheadContrib_pow`), convexity + uniform gradient/Hessian
  bounds (`rem_3_2_regularity_of_convex_bounded_hessian`), and compact-convex sufficiency
  (`prop_3_1_regularity_finite`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Gradient InnerProductSpace Matrix NNReal
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Residual 2-Norm on Countable State Spaces -/

section ResidualNorm

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Euclidean `ℓ²` distance `‖μ - ν‖₂ = √(∑' y, (μ.real {y} - ν.real {y})²)`. -/
def l2DistMeasure (μ ν : Measure 𝒳) : ℝ :=
  Real.sqrt (∑' y : 𝒳, (μ.real {y} - ν.real {y}) ^ 2)

theorem l2DistMeasure_def (μ ν : Measure 𝒳) :
    l2DistMeasure μ ν = Real.sqrt (∑' y : 𝒳, (μ.real {y} - ν.real {y}) ^ 2) := by rfl

theorem l2DistMeasure_nonneg (μ ν : Measure 𝒳) : 0 ≤ l2DistMeasure μ ν := Real.sqrt_nonneg _

@[simp]
theorem l2DistMeasure_self (μ : Measure 𝒳) : l2DistMeasure μ μ = 0 := by simp [l2DistMeasure_def]

theorem l2DistMeasure_symm (μ ν : Measure 𝒳) : l2DistMeasure μ ν = l2DistMeasure ν μ := by
  simp only [l2DistMeasure_def]
  exact congr_arg Real.sqrt (tsum_congr fun y ↦ (sub_sq _ _).trans (by rw [sub_sq]; ring))

private lemma tsum_apply_singleton_eq_univ [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    (π : Measure 𝒳) : ∑' x : 𝒳, π {x} = π Set.univ := by
  conv_rhs => rw [← Measure.sum_smul_dirac π]
  rw [Measure.sum_apply _ MeasurableSet.univ]
  exact (tsum_congr fun x ↦ by simp).symm

private lemma summable_singleton_real [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    (π : Measure 𝒳) [IsFiniteMeasure π] : Summable (fun x : 𝒳 ↦ π.real {x}) := by
  simpa only [Measure.real] using ENNReal.summable_toReal (f := fun x : 𝒳 ↦ π {x})
    (by rw [tsum_apply_singleton_eq_univ]; exact measure_ne_top π Set.univ)

private lemma tsum_singleton_real_of_prob [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    (π : Measure 𝒳) [IsProbabilityMeasure π] : ∑' x : 𝒳, π.real {x} = 1 := by
  have h := ENNReal.tsum_toReal_eq (fun x : 𝒳 ↦ measure_ne_top π {x})
  rw [tsum_apply_singleton_eq_univ, measure_univ, ENNReal.toReal_one] at h
  simpa only [Measure.real] using h.symm

private lemma sum_singleton_real_of_prob [Fintype 𝒳] [MeasurableSingletonClass 𝒳]
    (π : Measure 𝒳) [IsProbabilityMeasure π] : ∑ x : 𝒳, π.real {x} = 1 := by
  simpa only [tsum_fintype] using tsum_singleton_real_of_prob π

/-- For finite measures on a countable space, `(μ.real {y} - ν.real {y})²` is summable. -/
theorem summable_sq_measureReal_sub [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    (μ ν : Measure 𝒳) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Summable fun y : 𝒳 ↦ (μ.real {y} - ν.real {y}) ^ 2 := by
  have h1 : Summable fun y : 𝒳 ↦ |μ.real {y} - ν.real {y}| :=
    summable_abs_measureReal_singleton_sub
  let C : ℝ := μ.real Set.univ + ν.real Set.univ
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun y ↦ ?_) (h1.mul_left C)
  have hle : |μ.real {y} - ν.real {y}| ≤ C := (abs_sub _ _).trans (add_le_add
    (by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _))
    (by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _)))
  rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Distinct probability measures on a countable space have strictly positive `ℓ²` distance. -/
theorem l2DistMeasure_pos_of_ne [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    {μ ν : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hne : μ ≠ ν) :
    0 < l2DistMeasure μ ν := by
  rw [l2DistMeasure_def, Real.sqrt_pos]
  by_contra hle; push Not at hle
  have hpt (y : 𝒳) : (μ.real {y} - ν.real {y}) ^ 2 = 0 := le_antisymm
    (((summable_sq_measureReal_sub μ ν).le_tsum y fun _ _ ↦ sq_nonneg _).trans hle) (sq_nonneg _)
  apply hne; rw [← Measure.sum_smul_dirac μ, ← Measure.sum_smul_dirac ν]; congr 1; ext y
  have hreal : μ.real {y} = ν.real {y} := sub_eq_zero.mp (sq_eq_zero_iff.mp (hpt y))
  rw [Measure.real, Measure.real] at hreal
  rw [(ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ {y}) (measure_ne_top ν {y})).mp hreal]

/-- Extended real sum of squares `∑' x, ((μ - ν) Q)(x)²`, returning `⊤` if any row diverges. -/
def kernelApplyDiffSqSum (Q : 𝒳 → 𝒳 → ℝ) (μ ν : Measure 𝒳) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (∀ x : 𝒳, Summable (fun y : 𝒳 ↦ (μ.real {y} - ν.real {y}) * Q x y))
    (Classical.propDecidable _)
    (∑' x : 𝒳, ENNReal.ofReal ((∑' y : 𝒳, (μ.real {y} - ν.real {y}) * Q x y) ^ 2)) ⊤

theorem kernelApplyDiffSqSum_def (Q : 𝒳 → 𝒳 → ℝ) (μ ν : Measure 𝒳) :
    kernelApplyDiffSqSum Q μ ν =
      @ite ℝ≥0∞ (∀ x : 𝒳, Summable (fun y : 𝒳 ↦ (μ.real {y} - ν.real {y}) * Q x y))
        (Classical.propDecidable _)
        (∑' x : 𝒳, ENNReal.ofReal ((∑' y : 𝒳, (μ.real {y} - ν.real {y}) * Q x y) ^ 2))
        ⊤ := by rfl

private lemma kernelApplyDiffSqSum_of_summable {Q : 𝒳 → 𝒳 → ℝ} {μ ν : Measure 𝒳}
    (h : ∀ x : 𝒳, Summable fun y : 𝒳 ↦ (μ.real {y} - ν.real {y}) * Q x y) :
    kernelApplyDiffSqSum Q μ ν =
      ∑' x : 𝒳, ENNReal.ofReal ((∑' y : 𝒳, (μ.real {y} - ν.real {y}) * Q x y) ^ 2) := by
  rw [kernelApplyDiffSqSum_def]
  exact @ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true h)

private lemma kernelApplyDiffSqSum_of_not_summable {Q : 𝒳 → 𝒳 → ℝ} {μ ν : Measure 𝒳}
    (h : ¬ ∀ x : 𝒳, Summable fun y : 𝒳 ↦ (μ.real {y} - ν.real {y}) * Q x y) :
    kernelApplyDiffSqSum Q μ ν = ⊤ := by
  rw [kernelApplyDiffSqSum_def]
  exact @ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false h)

/-- **Residual 2-norm** `|||Q|||_{2,\mathrm{res}}` (`sec-theory-parametric-kernel.tex`, L70–78). -/
def residualNorm (Q : 𝒳 → 𝒳 → ℝ) : ℝ≥0∞ :=
  ⨆ (μ : Measure 𝒳) (ν : Measure 𝒳) (_ : IsProbabilityMeasure μ)
    (_ : IsProbabilityMeasure ν) (_ : μ ≠ ν),
    (kernelApplyDiffSqSum Q μ ν) ^ (1 / 2 : ℝ) / ENNReal.ofReal (l2DistMeasure μ ν)

theorem residualNorm_def (Q : 𝒳 → 𝒳 → ℝ) :
    residualNorm Q = ⨆ (μ : Measure 𝒳) (ν : Measure 𝒳) (_ : IsProbabilityMeasure μ)
      (_ : IsProbabilityMeasure ν) (_ : μ ≠ ν),
      (kernelApplyDiffSqSum Q μ ν) ^ (1 / 2 : ℝ) / ENNReal.ofReal (l2DistMeasure μ ν) := by rfl

/-- Matrix entry `((P ^ k) y).real {x}` matching `lookAheadContrib P k x y`. -/
def kernelEntry (P : Kernel 𝒳 𝒳) (k : ℕ) (x y : 𝒳) : ℝ := lookAheadContrib P k x y

theorem kernelEntry_def (P : Kernel 𝒳 𝒳) (k : ℕ) (x y : 𝒳) :
    kernelEntry P k x y = lookAheadContrib P k x y := by rfl

/-- Matrix entrywise difference `((P₁ ^ k) y).real {x} - ((P₂ ^ k) y).real {x}`. -/
def kernelDiff (P₁ P₂ : Kernel 𝒳 𝒳) (k : ℕ) (x y : 𝒳) : ℝ :=
  lookAheadContrib P₁ k x y - lookAheadContrib P₂ k x y

theorem kernelDiff_def (P₁ P₂ : Kernel 𝒳 𝒳) (k : ℕ) (x y : 𝒳) :
    kernelDiff P₁ P₂ k x y = lookAheadContrib P₁ k x y - lookAheadContrib P₂ k x y := by rfl

/-- Finite upper bound `L` on `residualNorm Q` with explicit row-sum and `ℓ²` convergence. -/
def HasResidualNormBound (Q : 𝒳 → 𝒳 → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ (μ ν : Measure 𝒳), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    (∀ x : 𝒳, Summable fun y : 𝒳 ↦ (μ.real {y} - ν.real {y}) * Q x y) ∧
    Summable (fun x : 𝒳 ↦ (∑' y : 𝒳, (μ.real {y} - ν.real {y}) * Q x y) ^ 2) ∧
    Real.sqrt (∑' x : 𝒳, (∑' y : 𝒳, (μ.real {y} - ν.real {y}) * Q x y) ^ 2) ≤
      L * l2DistMeasure μ ν

theorem hasResidualNormBound_def (Q : 𝒳 → 𝒳 → ℝ) (L : ℝ) :
    HasResidualNormBound Q L = (0 ≤ L ∧ ∀ (μ ν : Measure 𝒳),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      (∀ x : 𝒳, Summable fun y : 𝒳 ↦ (μ.real {y} - ν.real {y}) * Q x y) ∧
      Summable (fun x : 𝒳 ↦ (∑' y : 𝒳, (μ.real {y} - ν.real {y}) * Q x y) ^ 2) ∧
      Real.sqrt (∑' x : 𝒳, (∑' y : 𝒳, (μ.real {y} - ν.real {y}) * Q x y) ^ 2) ≤
        L * l2DistMeasure μ ν) := by rfl

omit [MeasurableSpace 𝒳] in
private lemma summable_of_tsum_ofReal_ne_top {f : 𝒳 → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hne : ∑' x : 𝒳, ENNReal.ofReal (f x) ≠ ⊤) : Summable f :=
  (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
    (by simpa only [ENNReal.ofReal] using hne))).congr fun x ↦ Real.coe_toNNReal (f x) (hf x)

private lemma enr_ofReal_sqrt_eq_rpow {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (Real.sqrt a) = (ENNReal.ofReal a) ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg ha (by norm_num)]

/-- Equivalence between `residualNorm Q ≤ ENNReal.ofReal L` and `HasResidualNormBound Q L`. -/
theorem residualNorm_le_iff [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    (Q : 𝒳 → 𝒳 → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    residualNorm Q ≤ ENNReal.ofReal L ↔ HasResidualNormBound Q L := by
  constructor
  · intro hres; refine ⟨hL, fun μ ν hμ hν ↦ ?_⟩
    by_cases heq : μ = ν
    · subst heq; simp [sub_self, l2DistMeasure_self]
    · have hpos : 0 < l2DistMeasure μ ν := l2DistMeasure_pos_of_ne heq
      have hterm : (kernelApplyDiffSqSum Q μ ν) ^ (1 / 2 : ℝ) /
          ENNReal.ofReal (l2DistMeasure μ ν) ≤ ENNReal.ofReal L := le_trans (le_iSup_of_le μ
        (le_iSup_of_le ν (le_iSup_of_le hμ (le_iSup_of_le hν (le_iSup (fun _ : μ ≠ ν ↦
          (kernelApplyDiffSqSum Q μ ν) ^ (1 / 2 : ℝ) / ENNReal.ofReal (l2DistMeasure μ ν)) heq)))))
        (by rwa [← residualNorm_def])
      have hmul : (kernelApplyDiffSqSum Q μ ν) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (L * l2DistMeasure μ ν) := by
        rw [ENNReal.ofReal_mul hL]
        exact (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top).mp
          hterm
      have hsq_ne_top : kernelApplyDiffSqSum Q μ ν ≠ ⊤ := fun htop ↦ by
        have hlt := lt_of_le_of_lt hmul ENNReal.ofReal_lt_top
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
      have hinner : ∀ x : 𝒳, Summable fun y : 𝒳 ↦ (μ.real {y} - ν.real {y}) * Q x y := by
        by_contra hnot; exact hsq_ne_top (kernelApplyDiffSqSum_of_not_summable hnot)
      have houter : Summable fun x : 𝒳 ↦ (∑' y : 𝒳, (μ.real {y} - ν.real {y}) * Q x y) ^ 2 :=
        summable_of_tsum_ofReal_ne_top (fun _ ↦ sq_nonneg _)
          (by rwa [← kernelApplyDiffSqSum_of_summable hinner])
      rw [kernelApplyDiffSqSum_of_summable hinner,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) houter,
        ← enr_ofReal_sqrt_eq_rpow (tsum_nonneg fun _ ↦ sq_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL hpos.le)] at hmul
      exact ⟨hinner, houter, hmul⟩
  · rintro ⟨_, hbound⟩; rw [residualNorm_def]
    refine iSup_le fun μ ↦ iSup_le fun ν ↦ iSup_le fun hμ ↦ iSup_le fun hν ↦
      iSup_le fun hne ↦ ?_
    obtain ⟨hinner, houter, hle⟩ := hbound μ ν hμ hν
    rw [ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr (l2DistMeasure_pos_of_ne hne))
        ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hL, kernelApplyDiffSqSum_of_summable hinner,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) houter,
      ← enr_ofReal_sqrt_eq_rpow (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hle

/-- When `residualNorm Q < ⊤`, `Q` satisfies `HasResidualNormBound Q (residualNorm Q).toReal`. -/
theorem hasResidualNormBound_toReal [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    {Q : 𝒳 → 𝒳 → ℝ} (hQ : residualNorm Q < ⊤) :
    HasResidualNormBound Q (residualNorm Q).toReal :=
  (residualNorm_le_iff Q ENNReal.toReal_nonneg).mp (by rw [ENNReal.ofReal_toReal hQ.ne])

/-- Measure-bind singleton evaluation:
`((P ^ k : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} = ∑' y, μ.real {y} * lookAheadContrib P k x y`. -/
theorem bind_pow_real_singleton [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] (k : ℕ) (μ : Measure 𝒳) [IsFiniteMeasure μ] (x : 𝒳) :
    ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} = ∑' y : 𝒳, μ.real {y} * lookAheadContrib P k x y := by
  have hbind : ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ μ) {x} = ∑' y : 𝒳, (P ^ k) y {x} * μ {y} := by
    rw [Measure.bind_apply (measurableSet_singleton x) (P ^ k).aemeasurable, lintegral_countable']
  rw [Measure.real, hbind, ENNReal.tsum_toReal_eq fun y ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  exact tsum_congr fun y ↦ by
    simp only [ENNReal.toReal_mul, mul_comm, Measure.real, lookAheadContrib_def]

private lemma summable_mul_lookAheadContrib [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] (k : ℕ) (μ : Measure 𝒳) [IsFiniteMeasure μ] (x : 𝒳) :
    Summable fun y : 𝒳 ↦ μ.real {y} * lookAheadContrib P k x y :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg (lookAheadContrib_nonneg _ _ _ _))
    (fun _ ↦ mul_le_of_le_one_right measureReal_nonneg (lookAheadContrib_le_one _ _ _ _))
    (summable_singleton_real μ)

private lemma tsum_sub_mul_lookAheadContrib [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] (k : ℕ) (μ ν : Measure 𝒳)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (x : 𝒳) :
    ∑' y : 𝒳, (μ.real {y} - ν.real {y}) * lookAheadContrib P k x y =
      ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ ν).real {x} := by
  simp_rw [sub_mul]
  rw [(summable_mul_lookAheadContrib P k μ x).tsum_sub
    (summable_mul_lookAheadContrib P k ν x), bind_pow_real_singleton, bind_pow_real_singleton]

/-- Submultiplicative bound in `l2DistMeasure` for the action of `P₁ ^ k - P₂ ^ k`. -/
theorem l2Norm_bind_diff_sub_le [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    {P₁ P₂ : Kernel 𝒳 𝒳} [IsMarkovKernel P₁] [IsMarkovKernel P₂] {k : ℕ}
    (hres : residualNorm (kernelDiff P₁ P₂ k) < ⊤) (μ ν : Measure 𝒳)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Summable (fun x : 𝒳 ↦
      ((((P₁ ^ k : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - ((P₁ ^ k : Kernel 𝒳 𝒳) ∘ₘ ν).real {x}) -
      (((P₂ ^ k : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - ((P₂ ^ k : Kernel 𝒳 𝒳) ∘ₘ ν).real {x})) ^ 2) ∧
    Real.sqrt (∑' x : 𝒳,
      ((((P₁ ^ k : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - ((P₁ ^ k : Kernel 𝒳 𝒳) ∘ₘ ν).real {x}) -
      (((P₂ ^ k : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - ((P₂ ^ k : Kernel 𝒳 𝒳) ∘ₘ ν).real {x})) ^ 2) ≤
      (residualNorm (kernelDiff P₁ P₂ k)).toReal * l2DistMeasure μ ν := by
  obtain ⟨_, houter, hle⟩ := (hasResidualNormBound_toReal hres).2 μ ν inferInstance inferInstance
  have hcongr (x : 𝒳) : ∑' y : 𝒳, (μ.real {y} - ν.real {y}) * kernelDiff P₁ P₂ k x y =
      (((P₁ ^ k : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - ((P₁ ^ k : Kernel 𝒳 𝒳) ∘ₘ ν).real {x}) -
      (((P₂ ^ k : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - ((P₂ ^ k : Kernel 𝒳 𝒳) ∘ₘ ν).real {x}) := by
    have hs1 :=
      (summable_mul_lookAheadContrib P₁ k μ x).sub (summable_mul_lookAheadContrib P₁ k ν x)
    have hs2 :=
      (summable_mul_lookAheadContrib P₂ k μ x).sub (summable_mul_lookAheadContrib P₂ k ν x)
    simp_rw [kernelDiff_def, mul_sub]
    rw [(hs1.congr fun y ↦ (sub_mul _ _ _).symm).tsum_sub
      (hs2.congr fun y ↦ (sub_mul _ _ _).symm),
      tsum_sub_mul_lookAheadContrib, tsum_sub_mul_lookAheadContrib]
  simp_rw [← hcongr]; exact ⟨houter, hle⟩

/-- Submultiplicative inequality `‖(μ - ν) P^k‖₂ ≤ ‖P^k‖_{2,res} ‖μ - ν‖₂`. -/
theorem l2DistMeasure_bind_sub_le [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {k : ℕ}
    (hres : residualNorm (kernelEntry P k) < ⊤) (μ ν : Measure 𝒳)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    l2DistMeasure ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ μ) ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ ν) ≤
      (residualNorm (kernelEntry P k)).toReal * l2DistMeasure μ ν := by
  obtain ⟨_, _, hle⟩ := (hasResidualNormBound_toReal hres).2 μ ν inferInstance inferInstance
  have hcongr (x : 𝒳) : ∑' y : 𝒳, (μ.real {y} - ν.real {y}) * kernelEntry P k x y =
      ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ ν).real {x} := by
    simp_rw [kernelEntry_def]; exact tsum_sub_mul_lookAheadContrib P k μ ν x
  rw [l2DistMeasure_def]; simpa only [hcongr] using hle

/-- On a finite state space, `residualNorm Q` is bounded by the Frobenius norm. -/
theorem residualNorm_le_frobenius [Fintype 𝒳] [MeasurableSingletonClass 𝒳] (Q : 𝒳 → 𝒳 → ℝ) :
    residualNorm Q ≤ ENNReal.ofReal (Real.sqrt (∑ x : 𝒳, ∑ y : 𝒳, Q x y ^ 2)) := by
  rw [residualNorm_le_iff Q (Real.sqrt_nonneg _)]
  refine ⟨Real.sqrt_nonneg _, fun μ ν _ _ ↦ ⟨fun _ ↦ Summable.of_finite, Summable.of_finite, ?_⟩⟩
  simp_rw [tsum_fintype]
  have hsq : ∑ x : 𝒳, (∑ y : 𝒳, (μ.real {y} - ν.real {y}) * Q x y) ^ 2 ≤
      (∑ x : 𝒳, ∑ y : 𝒳, Q x y ^ 2) * ∑ y : 𝒳, (μ.real {y} - ν.real {y}) ^ 2 :=
    (Finset.sum_le_sum fun x _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y ↦ μ.real {y} - ν.real {y}) (fun y ↦ Q x y)).trans_eq
      (by rw [← Finset.mul_sum, mul_comm])
  rw [l2DistMeasure_def, tsum_fintype, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

section OpNormFinite

open scoped Matrix.Norms.L2Operator

/-- On a finite state space, `residualNorm Q ≤ ‖Matrix.of Q‖` (`appendix2.tex`, L12). -/
theorem residualNorm_le_l2OpNorm [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSingletonClass 𝒳]
    (Q : 𝒳 → 𝒳 → ℝ) : residualNorm Q ≤ ENNReal.ofReal ‖Matrix.of Q‖ := by
  have hnorm_nn : 0 ≤ ‖Matrix.of Q‖ := norm_nonneg (Matrix.of Q)
  rw [residualNorm_le_iff Q hnorm_nn]
  refine ⟨hnorm_nn, fun μ ν _ _ ↦ ⟨fun _ ↦ Summable.of_finite, Summable.of_finite, ?_⟩⟩
  simp_rw [tsum_fintype]
  let u : EuclideanSpace ℝ 𝒳 := (EuclideanSpace.equiv 𝒳 ℝ).symm fun y ↦ μ.real {y} - ν.real {y}
  have hu_norm : ‖u‖ = l2DistMeasure μ ν := by
    rw [EuclideanSpace.norm_eq, l2DistMeasure_def, tsum_fintype]
    exact congr_arg Real.sqrt (Finset.sum_congr rfl fun y _ ↦ by
      change ‖μ.real {y} - ν.real {y}‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs])
  have hmul : ‖(EuclideanSpace.equiv 𝒳 ℝ).symm (Matrix.mulVec (Matrix.of Q) u.ofLp)‖ ≤
      ‖Matrix.of Q‖ * ‖u‖ := Matrix.l2_opNorm_mulVec (Matrix.of Q) u
  have hlhs : ‖(EuclideanSpace.equiv 𝒳 ℝ).symm (Matrix.mulVec (Matrix.of Q) u.ofLp)‖ =
      Real.sqrt (∑ x : 𝒳, (∑ y : 𝒳, (μ.real {y} - ν.real {y}) * Q x y) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congr_arg Real.sqrt (Finset.sum_congr rfl fun x _ ↦ ?_)
    have hcomp : ((EuclideanSpace.equiv 𝒳 ℝ).symm (Matrix.mulVec (Matrix.of Q) u.ofLp)) x =
        ∑ y : 𝒳, (μ.real {y} - ν.real {y}) * Q x y := by
      change ∑ y : 𝒳, Q x y * (μ.real {y} - ν.real {y}) = _
      exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    rw [hcomp, Real.norm_eq_abs, sq_abs]
  rwa [← hlhs, ← hu_norm]

end OpNormFinite

end ResidualNorm

/-! ### 2. Remark 3.1: Unbounded `ℓ²` Operator Norm of Uniformly Ergodic Kernels -/

section Remark3_1

/-- `Q : 𝒳 → 𝒳 → ℝ` defines a bounded operator on `ℓ²(𝒳)` with norm at most `M`. -/
def HasBoundedL2OpNorm {𝒳 : Type*} (Q : 𝒳 → 𝒳 → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ u : lp (fun _ : 𝒳 ↦ ℝ) 2,
    (∀ x : 𝒳, Summable fun y : 𝒳 ↦ u y * Q x y) ∧
    Summable (fun x : 𝒳 ↦ (∑' y : 𝒳, u y * Q x y) ^ 2) ∧
    Real.sqrt (∑' x : 𝒳, (∑' y : 𝒳, u y * Q x y) ^ 2) ≤ M * ‖u‖

theorem hasBoundedL2OpNorm_def {𝒳 : Type*} (Q : 𝒳 → 𝒳 → ℝ) (M : ℝ) :
    HasBoundedL2OpNorm Q M = (0 ≤ M ∧ ∀ u : lp (fun _ : 𝒳 ↦ ℝ) 2,
      (∀ x : 𝒳, Summable fun y : 𝒳 ↦ u y * Q x y) ∧
      Summable (fun x : 𝒳 ↦ (∑' y : 𝒳, u y * Q x y) ^ 2) ∧
      Real.sqrt (∑' x : 𝒳, (∑' y : 𝒳, u y * Q x y) ^ 2) ≤ M * ‖u‖) := by rfl

private lemma lookAheadContrib_pow_mul {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] (m n : ℕ) (y z : 𝒳) :
    Summable (fun x : 𝒳 ↦ lookAheadContrib P m x y * lookAheadContrib P n z x) ∧
    ∑' x : 𝒳, lookAheadContrib P m x y * lookAheadContrib P n z x =
      lookAheadContrib P (m + n) z y := by
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (lookAheadContrib_nonneg _ _ _ _)
      (lookAheadContrib_nonneg _ _ _ _)) (fun _ ↦ mul_le_of_le_one_right
        (lookAheadContrib_nonneg _ _ _ _) (lookAheadContrib_le_one _ _ _ _))
      (by simpa only [lookAheadContrib_def] using summable_singleton_real ((P ^ m) y)), ?_⟩
  have hck := Kernel.pow_add_apply_eq_lintegral P m n y (measurableSet_singleton z)
  rw [lintegral_countable'] at hck
  have hts : ∑' x : 𝒳, ((P ^ n) x {z} * (P ^ m) y {x}).toReal = ((P ^ (m + n)) y {z}).toReal := by
    rw [hck, ENNReal.tsum_toReal_eq fun x ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top _ _)]
  rw [lookAheadContrib_def, Measure.real, ← hts]
  exact tsum_congr fun x ↦ by
    simp only [lookAheadContrib_def, Measure.real, ENNReal.toReal_mul, mul_comm]

private lemma norm_lp_real_eq_sqrt {𝒳 : Type*} (u : lp (fun _ : 𝒳 ↦ ℝ) 2) :
    ‖u‖ = Real.sqrt (∑' x : 𝒳, (u x) ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp u, Real.sqrt_eq_rpow]; norm_num

private lemma abs_apply_le_norm_lp {𝒳 : Type*} (u : lp (fun _ : 𝒳 ↦ ℝ) 2) (x : 𝒳) :
    |u x| ≤ ‖u‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [norm_lp_real_eq_sqrt]
  refine Real.abs_le_sqrt (Summable.le_tsum ?_ x fun _ _ ↦ sq_nonneg _)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] using
    (lp.memℓp u).summable hp

/-- **Remark 3.1 (`rem:residual-norm`)**: every uniformly ergodic Markov kernel `P` on a
countably infinite space `𝒳` has infinite `ℓ²(𝒳)` operator norm for every `k ≥ 1`. -/
theorem rem_3_1_unbounded_l2_opNorm_of_isUniformlyErgodic
    {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [Infinite 𝒳] [MeasurableSingletonClass 𝒳]
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hUE : IsUniformlyErgodic P π) {k : ℕ} (hk : 0 < k) :
    ¬ ∃ M : ℝ, HasBoundedL2OpNorm (kernelEntry P k) M := by
  classical
  rintro ⟨M, hM, hop⟩
  obtain ⟨C, hC, ρ, hρ0, hρ1, hbound⟩ := isUniformlyErgodic_iff_forall_dirac.mp hUE
  have hpi_ex : ∃ x₀ : 𝒳, 0 < π.real {x₀} := by
    by_contra hall; push Not at hall
    have h1 := tsum_singleton_real_of_prob π
    simp_rw [fun x ↦ le_antisymm (hall x) measureReal_nonneg, tsum_zero] at h1; norm_num at h1
  obtain ⟨x₀, hx₀⟩ := hpi_ex
  have hlim : Tendsto (fun r : ℕ ↦ C * ρ ^ (k * r)) atTop (𝓝 0) := by
    simpa only [mul_zero, ← pow_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (pow_nonneg hρ0 k) (pow_lt_one₀ hρ0 hρ1 hk.ne')).const_mul C
  obtain ⟨r, hr⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (π.real {x₀}) hx₀)
  have hminor (y : 𝒳) : π.real {x₀} / 2 ≤ lookAheadContrib P (k * r) x₀ y := by
    have htv := (abs_measureReal_sub_le_tvDist_div_two (by simp)
      (measurableSet_singleton x₀)).trans
      (div_le_div_of_nonneg_right (hbound (k * r) y) (by norm_num))
    have hsub := (abs_sub_le_iff.mp htv).2; have hr_lt := hr r le_rfl
    rw [lookAheadContrib_def]; linarith
  let δ : ℝ := π.real {x₀} / 2
  have hδ : 0 < δ := half_pos hx₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((M ^ r / δ) ^ 2 + 1)
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    subst hN0; linarith [sq_nonneg (M ^ r / δ)]
  obtain ⟨s, hs_card⟩ := Infinite.exists_subset_card_eq 𝒳 N
  let T : lp (fun _ : 𝒳 ↦ ℝ) 2 → lp (fun _ : 𝒳 ↦ ℝ) 2 := fun v ↦
    ⟨fun x ↦ ∑' y : 𝒳, v y * kernelEntry P k x y, by
      change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num)]
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] using (hop v).2.1⟩
  let u0 : lp (fun _ : 𝒳 ↦ ℝ) 2 := ⟨fun y ↦ if y ∈ s then (Real.sqrt N)⁻¹ else 0, by
    change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num)]
    exact summable_of_ne_finset_zero (s := s) fun y hy ↦ by simp [hy]⟩
  have hu0_app (y : 𝒳) : u0 y = if y ∈ s then (Real.sqrt N)⁻¹ else 0 := rfl
  have hu0_norm : ‖u0‖ = 1 := by
    rw [norm_lp_real_eq_sqrt, tsum_eq_sum (s := s) fun y hy ↦ by simp [hu0_app y, hy]]
    have hsum : ∑ y ∈ s, (u0 y) ^ 2 = (N : ℝ) * ((Real.sqrt N)⁻¹) ^ 2 :=
      (Finset.sum_congr rfl fun y hy ↦ by
        rw [hu0_app y, ite_eq_left_iff.mpr fun h ↦ absurd hy h]).trans
        (by rw [Finset.sum_const, hs_card, nsmul_eq_mul])
    rw [hsum, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne'), Real.sqrt_one]
  have hT_pow_norm (m : ℕ) : ‖(T^[m]) u0‖ ≤ M ^ m * ‖u0‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc ‖T ((T^[m]) u0)‖ ≤ M * ‖(T^[m]) u0‖ := by rw [norm_lp_real_eq_sqrt]; exact (hop _).2.2
        _ ≤ M * (M ^ m * ‖u0‖) := mul_le_mul_of_nonneg_left ih hM
        _ = M * M ^ m * ‖u0‖ := (mul_assoc _ _ _).symm
  have hT_pow_eq (m : ℕ) (x : 𝒳) :
      ((T^[m]) u0) x = ∑ y ∈ s, u0 y * lookAheadContrib P (k * m) x y := by
    induction m generalizing x with
    | zero =>
      simp only [Function.iterate_zero_apply, mul_zero, pow_zero, lookAheadContrib_def,
        Kernel.one_def, Kernel.id_apply]
      by_cases hxs : x ∈ s
      · rw [Finset.sum_eq_single x (fun y _ hyx ↦ by
            simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x), hyx.symm])
          (fun hx ↦ absurd hxs hx)]; simp [Measure.real]
      · rw [Finset.sum_eq_zero fun y hy ↦ by
          have hyx : y ≠ x := fun h ↦ hxs (h ▸ hy)
          simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x), hyx]]
        simp [hu0_app, hxs]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change ∑' z : 𝒳, ((T^[m]) u0) z * kernelEntry P k x z = _
      simp_rw [ih, Finset.sum_mul, kernelEntry_def]
      rw [Summable.tsum_finsetSum fun y _ ↦ by simpa only [mul_assoc] using
        (lookAheadContrib_pow_mul P (k * m) k y x).1.mul_left (u0 y)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp_rw [mul_assoc, tsum_mul_left, (lookAheadContrib_pow_mul P (k * m) k y x).2,
        mul_add, mul_one]
  have hval : Real.sqrt N * δ ≤ ((T^[r]) u0) x₀ := by
    rw [hT_pow_eq r x₀]
    calc Real.sqrt N * δ
        = (N : ℝ) * ((Real.sqrt N)⁻¹ * δ) := by
          have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)
          field_simp [hspos.ne']; rw [Real.sq_sqrt (Nat.cast_nonneg N)]
      _ = ∑ y ∈ s, (Real.sqrt N)⁻¹ * δ := by rw [Finset.sum_const, hs_card, nsmul_eq_mul]
      _ ≤ ∑ y ∈ s, u0 y * lookAheadContrib P (k * r) x₀ y := Finset.sum_le_sum fun y hy ↦ by
          rw [hu0_app y, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
          exact mul_le_mul_of_nonneg_left (hminor y) (inv_nonneg.mpr (Real.sqrt_nonneg N))
  have hlt : M ^ r < Real.sqrt N * δ := (div_lt_iff₀ hδ).mp (by
    rw [← Real.sqrt_sq (div_nonneg (pow_nonneg hM r) hδ.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_trans (lt_add_one _) hN))
  have hle_norm : ((T^[r]) u0) x₀ ≤ M ^ r := (le_abs_self _).trans
    ((abs_apply_le_norm_lp _ x₀).trans ((hT_pow_norm r).trans_eq (by rw [hu0_norm, mul_one])))
  linarith

/-- Explicit constant-zero Markov kernel `P(· | y) = δ_0` on `ℕ` witnessing Remark 3.1. -/
def constZeroKernel : Kernel ℕ ℕ where
  toFun _ := Measure.dirac 0
  measurable' := measurable_const

theorem constZeroKernel_def (y : ℕ) : constZeroKernel y = Measure.dirac 0 := by rfl

instance instIsMarkovKernelConstZeroKernel : IsMarkovKernel constZeroKernel where
  isProbabilityMeasure y := by rw [constZeroKernel_def]; infer_instance

theorem constZeroKernel_invariant : constZeroKernel.Invariant (Measure.dirac 0) := by
  rw [Kernel.Invariant, Measure.dirac_bind constZeroKernel.measurable, constZeroKernel_def]

private lemma constZeroKernel_pow_eq {n : ℕ} (hn : 0 < n) :
    (constZeroKernel ^ n : Kernel ℕ ℕ) = constZeroKernel := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  ext y s hs; rw [Kernel.pow_succ_apply_eq_lintegral _ m y hs]
  simp_rw [constZeroKernel_def]; rw [lintegral_const, measure_univ, mul_one]

theorem isUniformlyErgodic_constZeroKernel :
    IsUniformlyErgodic constZeroKernel (Measure.dirac 0) := by
  rw [isUniformlyErgodic_iff]
  refine ⟨2, by norm_num, 1 / 2, by norm_num, by norm_num, fun n μ hμ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, Kernel.one_def, Measure.id_comp, mul_one]
    exact tvDist_le_add.trans_eq (by simp [probReal_univ]; norm_num)
  · have hcomp : (constZeroKernel ^ n : Kernel ℕ ℕ) ∘ₘ μ = Measure.dirac 0 := by
      rw [constZeroKernel_pow_eq hn]; ext s hs
      rw [Measure.bind_apply hs constZeroKernel.aemeasurable]
      simp_rw [constZeroKernel_def]; rw [lintegral_const, measure_univ, mul_one]
    rw [hcomp, tvDist_self]; positivity

/-- The explicit witness `constZeroKernel` has finite residual norm `≤ 1` for every `k : ℕ`. -/
theorem residualNorm_constZeroKernel_le_one (k : ℕ) :
    residualNorm (kernelEntry constZeroKernel k) ≤ 1 := by
  rw [← ENNReal.ofReal_one, residualNorm_le_iff _ zero_le_one]
  refine ⟨zero_le_one, fun μ ν hμ hν ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcongr (x : ℕ) :
        (fun y : ℕ ↦ (μ.real {y} - ν.real {y}) * kernelEntry constZeroKernel 0 x y) =
          fun y ↦ if y = x then μ.real {x} - ν.real {x} else 0 := by
      ext y; simp only [kernelEntry_def, lookAheadContrib_def, pow_zero, Kernel.one_def,
        Kernel.id_apply, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x)]
      by_cases hyx : y = x <;> simp [hyx]
    have hval (x : ℕ) : ∑' y : ℕ, (μ.real {y} - ν.real {y}) * kernelEntry constZeroKernel 0 x y =
        μ.real {x} - ν.real {x} := by
      rw [hcongr x, tsum_eq_single x (fun y hy ↦ by simp [hy]), ite_eq_left_iff.mpr (by tauto)]
    refine ⟨fun x ↦ ?_, by simp_rw [hval]; exact summable_sq_measureReal_sub μ ν,
      by simp_rw [hval, one_mul, l2DistMeasure_def]; exact le_rfl⟩
    rw [hcongr x]
    exact summable_of_ne_finset_zero (s := {x}) fun y hy ↦ by simp [Finset.mem_singleton.not.mp hy]
  · have hconst (x y : ℕ) :
        kernelEntry constZeroKernel k x y = (Measure.dirac (0 : ℕ)).real {x} := by
      simp only [kernelEntry_def, lookAheadContrib_def, constZeroKernel_pow_eq hk,
        constZeroKernel_def]
    have hzero (x : ℕ) :
        ∑' y : ℕ, (μ.real {y} - ν.real {y}) * kernelEntry constZeroKernel k x y = 0 := by
      simp_rw [hconst x, tsum_mul_right]
      rw [(summable_singleton_real μ).tsum_sub (summable_singleton_real ν),
        tsum_singleton_real_of_prob μ, tsum_singleton_real_of_prob ν, sub_self, zero_mul]
    refine ⟨fun x ↦ ?_, by simp_rw [hzero, zero_pow (by norm_num : 2 ≠ 0), summable_zero],
      by simp_rw [hzero, zero_pow (by norm_num : 2 ≠ 0), tsum_zero, Real.sqrt_zero, one_mul]
         exact l2DistMeasure_nonneg μ ν⟩
    simp_rw [hconst x]
    exact ((summable_singleton_real μ).sub (summable_singleton_real ν)).mul_right _

/-- The explicit uniformly ergodic witness `constZeroKernel` has unbounded `ℓ²(ℕ)` operator norm
for every `k ≥ 1`. -/
theorem not_hasBoundedL2OpNorm_constZeroKernel {k : ℕ} (hk : 0 < k) :
    ¬ ∃ M : ℝ, HasBoundedL2OpNorm (kernelEntry constZeroKernel k) M :=
  rem_3_1_unbounded_l2_opNorm_of_isUniformlyErgodic isUniformlyErgodic_constZeroKernel hk

end Remark3_1

/-! ### 3. Regularity Conditions A & B and Trace Representation -/

section ConditionsAAndB

variable {d : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Condition A (`ass:regularity1`)**: `θ ↦ ‖P_θ^k‖_{2,\mathrm{res}}` is uniformly bounded on
`Θ`, and `θ ↦ P_θ^k` is Lipschitz at `θ_star` in the residual 2-norm on `Θ`. -/
def ConditionA (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (θ_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) : Prop :=
  (∃ M : ℝ, ∀ θ ∈ Θ, residualNorm (kernelEntry (P θ) k) ≤ ENNReal.ofReal M) ∧
    (∃ Lip > (0 : ℝ), ∀ θ ∈ Θ,
      residualNorm (kernelDiff (P θ) (P θ_star) k) ≤ ENNReal.ofReal (Lip * ‖θ - θ_star‖))

theorem conditionA_def (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (θ_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ConditionA P Θ θ_star k =
      ((∃ M : ℝ, ∀ θ ∈ Θ, residualNorm (kernelEntry (P θ) k) ≤ ENNReal.ofReal M) ∧
        (∃ Lip > (0 : ℝ), ∀ θ ∈ Θ, residualNorm (kernelDiff (P θ) (P θ_star) k) ≤
          ENNReal.ofReal (Lip * ‖θ - θ_star‖))) := by rfl

theorem ConditionA.exists_pos_residualNorm_bound
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ_star : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hA : ConditionA P Θ θ_star k) :
    ∃ M > (0 : ℝ), ∀ θ ∈ Θ, residualNorm (kernelEntry (P θ) k) ≤ ENNReal.ofReal M := by
  obtain ⟨⟨M, hM⟩, _⟩ := hA
  exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun θ hθ ↦ (hM θ hθ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩

/-- Gradient vector `∇ (π P_θ^k)(x) ∈ ℝ^d` at parameter `θ`. -/
def kernelPiGrad (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : 𝒳) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun ϑ ↦ ((P ϑ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) θ

theorem kernelPiGrad_def (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : 𝒳) :
    kernelPiGrad P π k θ x =
      gradient (fun ϑ ↦ ((P ϑ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) θ := by rfl

/-- Sensitivity matrix `∇(π P_θ^k)` of shape `Fin d × 𝒳` (`sec-theory-parametric-kernel.tex`). -/
def kernelPiGradMatrix (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) 𝒳 ℝ :=
  Matrix.of fun i x ↦ kernelPiGrad P π k θ x i

theorem kernelPiGradMatrix_def (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳)
    (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    kernelPiGradMatrix P π k θ = Matrix.of fun i x ↦ kernelPiGrad P π k θ x i := by rfl

omit [MeasurableSpace 𝒳] in
/-- The `i`-th coordinate of `∇ f θ` equals `fderiv ℝ f θ (EuclideanSpace.single i 1)`. -/
theorem gradient_apply_eq_fderiv_single {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f θ) (i : Fin d) :
    (∇ f θ) i = fderiv ℝ f θ (EuclideanSpace.single i 1) := by
  have hg := hf.hasGradientAt.hasFDerivAt
  rw [hg.fderiv, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]; simp

omit [MeasurableSpace 𝒳] in
/-- Trace identity `∑ x, ⟪g x, v⟫_ℝ² = Tr(Gᵀ (v vᵀ) G)` (`sec-theory-parametric-kernel.tex`). -/
theorem tsum_inner_sq_eq_trace [Fintype 𝒳] (g : 𝒳 → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∑ x : 𝒳, ⟪g x, v⟫_ℝ ^ 2 =
      ((Matrix.of fun i x ↦ g x i)ᵀ * Matrix.vecMulVec v.ofLp v.ofLp *
        (Matrix.of fun i x ↦ g x i)).trace := by
  classical
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc (∑ i : Fin d, v i * g x i) ^ 2
      = (∑ i : Fin d, g x i * v i) * (∑ j : Fin d, g x j * v j) := by
        rw [sq]; simp_rw [mul_comm (v _) (g x _)]
    _ = ∑ i : Fin d, (∑ j : Fin d, g x j * (v j * v i)) * g x i := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Trace identity specializing `tsum_inner_sq_eq_trace` to `kernelPiGradMatrix`. -/
theorem sum_inner_kernelPiGrad_sq_eq_trace [Fintype 𝒳]
    (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ)
    (θ v : EuclideanSpace ℝ (Fin d)) :
    ∑ x : 𝒳, ⟪kernelPiGrad P π k θ x, v⟫_ℝ ^ 2 =
      ((kernelPiGradMatrix P π k θ)ᵀ * Matrix.vecMulVec v.ofLp v.ofLp *
        kernelPiGradMatrix P π k θ).trace := by
  simpa only [kernelPiGradMatrix_def] using tsum_inner_sq_eq_trace (kernelPiGrad P π k θ) v

/-- **Condition B (`ass:regularity2`)**: pointwise differentiability of `θ ↦ P_θ^k(x | y)` at
`θ_star`, `π`-weighted gradient summability, gradient interchange for `π P_θ^k`, and the
global cubic remainder expansion of `‖π (P_θ^k - P_{θ*}^k)‖₂²` on `Θ`. -/
def ConditionB (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (θ_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) : Prop :=
  (∀ x y : 𝒳, DifferentiableAt ℝ (fun θ ↦ lookAheadContrib (P θ) k x y) θ_star) ∧
  (∀ x : 𝒳, Summable fun y : 𝒳 ↦
    π.real {y} * ‖∇ (fun θ ↦ lookAheadContrib (P θ) k x y) θ_star‖) ∧
  (∀ x : 𝒳, HasGradientAt (fun θ ↦ ((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x})
    (∑' y : 𝒳, π.real {y} • ∇ (fun θ ↦ lookAheadContrib (P θ) k x y) θ_star) θ_star) ∧
  (∃ C > (0 : ℝ), ∀ θ ∈ Θ,
    Summable (fun x : 𝒳 ↦ (((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} -
      ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ^ 2) ∧
    Summable (fun x : 𝒳 ↦ ⟪kernelPiGrad P π k θ_star x, θ - θ_star⟫_ℝ ^ 2) ∧
    |∑' x : 𝒳, (((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} -
        ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ^ 2 -
      ∑' x : 𝒳, ⟪kernelPiGrad P π k θ_star x, θ - θ_star⟫_ℝ ^ 2| ≤ C * ‖θ - θ_star‖ ^ 3)

theorem conditionB_def (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (θ_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ConditionB P π Θ θ_star k =
      ((∀ x y : 𝒳, DifferentiableAt ℝ (fun θ ↦ lookAheadContrib (P θ) k x y) θ_star) ∧
      (∀ x : 𝒳, Summable fun y : 𝒳 ↦
        π.real {y} * ‖∇ (fun θ ↦ lookAheadContrib (P θ) k x y) θ_star‖) ∧
      (∀ x : 𝒳, HasGradientAt (fun θ ↦ ((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x})
        (∑' y : 𝒳, π.real {y} • ∇ (fun θ ↦ lookAheadContrib (P θ) k x y) θ_star) θ_star) ∧
      (∃ C > (0 : ℝ), ∀ θ ∈ Θ,
        Summable (fun x : 𝒳 ↦ (((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} -
          ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ^ 2) ∧
        Summable (fun x : 𝒳 ↦ ⟪kernelPiGrad P π k θ_star x, θ - θ_star⟫_ℝ ^ 2) ∧
        |∑' x : 𝒳, (((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} -
            ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ^ 2 -
          ∑' x : 𝒳, ⟪kernelPiGrad P π k θ_star x, θ - θ_star⟫_ℝ ^ 2| ≤
            C * ‖θ - θ_star‖ ^ 3)) := by rfl

theorem ConditionB.kernelPiGrad_eq_tsum {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳}
    {π : Measure 𝒳} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hB : ConditionB P π Θ θ_star k) (x : 𝒳) :
    kernelPiGrad P π k θ_star x =
      ∑' y : 𝒳, π.real {y} • ∇ (fun θ ↦ lookAheadContrib (P θ) k x y) θ_star :=
  (hB.2.2.1 x).gradient

/-- Dominated differentiation of `θ ↦ ((P θ ^ k) ∘ₘ π).real {x}` on countable state spaces. -/
theorem hasGradientAt_bind_of_dominated [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {θ_star : EuclideanSpace ℝ (Fin d)} {k : ℕ} {x : 𝒳} {r : ℝ} (hr : 0 < r)
    (hMarkov : ∀ θ ∈ Metric.ball θ_star r, IsMarkovKernel (P θ))
    (hdiff : ∀ y : 𝒳, ∀ θ ∈ Metric.ball θ_star r,
      DifferentiableAt ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ)
    {u : 𝒳 → ℝ} (hu : Summable u)
    (hbound : ∀ y : 𝒳, ∀ θ ∈ Metric.ball θ_star r,
      π.real {y} * ‖∇ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ‖ ≤ u y) :
    HasGradientAt (fun θ ↦ ((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x})
      (∑' y : 𝒳, π.real {y} • ∇ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ_star) θ_star := by
  have hθ0 : θ_star ∈ Metric.ball θ_star r := Metric.mem_ball_self hr
  let f : 𝒳 → EuclideanSpace ℝ (Fin d) → ℝ := fun y θ ↦ π.real {y} * lookAheadContrib (P θ) k x y
  let f' : 𝒳 → EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun y θ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
      (π.real {y} • ∇ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ)
  have hf : ∀ y : 𝒳, ∀ θ ∈ Metric.ball θ_star r, HasFDerivAt (f y) (f' y θ) θ := fun y θ hθ ↦
    ((hdiff y θ hθ).hasGradientAt.hasFDerivAt.const_smul (π.real {y})).congr_fderiv
      (by ext v; simp [f'])
  have hf' : ∀ y : 𝒳, ∀ θ ∈ Metric.ball θ_star r, ‖f' y θ‖ ≤ u y := fun y θ hθ ↦ by
    simp only [f', LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg measureReal_nonneg]; exact hbound y θ hθ
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball θ_star r).isPreconnected hf hf' hθ0
    (by have := hMarkov θ_star hθ0; exact summable_mul_lookAheadContrib (P θ_star) k π x) hθ0
  have hcongr : (fun θ ↦ ((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) =ᶠ[𝓝 θ_star]
      (fun θ ↦ ∑' y : 𝒳, f y θ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hθ0] with θ hθ
    have := hMarkov θ hθ; exact bind_pow_real_singleton (P θ) k π x
  have hsum_vec : Summable fun y : 𝒳 ↦
      π.real {y} • ∇ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ_star :=
    Summable.of_norm_bounded hu fun y ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact hbound y θ_star hθ0
  rw [hasGradientAt_iff_hasFDerivAt,
    (hsum_vec.map_tsum _ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous)]
  exact htsum.congr_of_eventuallyEq hcongr

end ConditionsAAndB

/-! ### 4. Proposition 3.1 and Remark 3.2: Finite-State-Space Regularity -/

section Proposition3_1_And_Remark3_2

variable {d : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `C²` regularity propagation on finite state spaces from `P θ` to `P θ ^ k`. -/
theorem contDiffOn_lookAheadContrib_pow [Finite 𝒳] [MeasurableSingletonClass 𝒳]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hMarkov : ∀ θ ∈ U, IsMarkovKernel (P θ))
    (hC2 : ∀ x y : 𝒳, ContDiffOn ℝ 2 (fun θ ↦ (P θ x).real {y}) U) (k : ℕ) (x y : 𝒳) :
    ContDiffOn ℝ 2 (fun θ ↦ lookAheadContrib (P θ) k x y) U := by
  cases nonempty_fintype 𝒳
  induction k generalizing x y with
  | zero =>
    rw [show (fun θ ↦ lookAheadContrib (P θ) 0 x y) = fun _ ↦ (Measure.dirac y).real {x} by
      ext θ; rw [lookAheadContrib_def, pow_zero, Kernel.one_def, Kernel.id_apply]]
    exact contDiffOn_const
  | succ k ih =>
    have hstep : Set.EqOn (fun θ ↦ lookAheadContrib (P θ) (k + 1) x y)
        (fun θ ↦ ∑ z : 𝒳, lookAheadContrib (P θ) k z y * (P θ z).real {x}) U := by
      intro θ hθ; have := hMarkov θ hθ
      have hck := Kernel.pow_succ_apply_eq_lintegral (P θ) k y (measurableSet_singleton x)
      rw [lintegral_fintype] at hck
      simp only [lookAheadContrib_def, Measure.real] at hck ⊢
      rw [hck, ENNReal.toReal_sum fun z _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
        (measure_ne_top _ _)]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [ENNReal.toReal_mul, mul_comm]
    exact ContDiffOn.congr (ContDiffOn.sum fun z _ ↦ (ih z y).mul (hC2 z x)) hstep

private lemma conditionA_of_convex_grad_bound [Finite 𝒳] [MeasurableSingletonClass 𝒳]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳}
    {Θ U : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    (hconv : Convex ℝ Θ) (hθ_star : θ_star ∈ Θ) (hU_open : IsOpen U) (hΘU : Θ ⊆ U)
    (hMarkov : ∀ θ ∈ U, IsMarkovKernel (P θ))
    (hCk : ∀ x y : 𝒳, ContDiffOn ℝ 2 (fun θ ↦ lookAheadContrib (P θ) k x y) U)
    {M₁ : ℝ} (hM₁_nn : 0 ≤ M₁)
    (hgrad_unif : ∀ x y : 𝒳, ∀ θ ∈ Θ, ‖fderiv ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ‖ ≤ M₁) :
    ConditionA P Θ θ_star k := by
  cases nonempty_fintype 𝒳
  have hdiff_k : ∀ x y : 𝒳, ∀ θ ∈ U,
      DifferentiableAt ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ := fun x y θ hθ ↦
    ((hCk x y).differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hθ)
  refine ⟨⟨Fintype.card 𝒳, fun θ hθ ↦ ?_⟩,
    ⟨(Fintype.card 𝒳 : ℝ) * M₁ + 1, by positivity, fun θ hθ ↦ ?_⟩⟩
  · have := hMarkov θ (hΘU hθ)
    refine (residualNorm_le_frobenius _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq : ∑ x : 𝒳, ∑ y : 𝒳, kernelEntry (P θ) k x y ^ 2 ≤ (Fintype.card 𝒳 : ℝ) ^ 2 :=
      calc ∑ x : 𝒳, ∑ y : 𝒳, kernelEntry (P θ) k x y ^ 2
          ≤ ∑ _x : 𝒳, ∑ _y : 𝒳, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
            by rw [kernelEntry_def]
               nlinarith [lookAheadContrib_nonneg (P θ) k x y, lookAheadContrib_le_one (P θ) k x y]
        _ = (Fintype.card 𝒳 : ℝ) ^ 2 := by simp [sq]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  · refine (residualNorm_le_frobenius _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpt (x y : 𝒳) : |kernelDiff (P θ) (P θ_star) k x y| ≤ M₁ * ‖θ - θ_star‖ := by
      simpa only [kernelDiff_def, Real.norm_eq_abs] using hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun ϑ hϑ ↦ hdiff_k x y ϑ (hΘU hϑ)) (hgrad_unif x y) hθ_star hθ
    have hsq : ∑ x : 𝒳, ∑ y : 𝒳, kernelDiff (P θ) (P θ_star) k x y ^ 2 ≤
        ((Fintype.card 𝒳 : ℝ) * (M₁ * ‖θ - θ_star‖)) ^ 2 :=
      calc ∑ x : 𝒳, ∑ y : 𝒳, kernelDiff (P θ) (P θ_star) k x y ^ 2
          ≤ ∑ _x : 𝒳, ∑ _y : 𝒳, (M₁ * ‖θ - θ_star‖) ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt x y) 2
        _ = ((Fintype.card 𝒳 : ℝ) * (M₁ * ‖θ - θ_star‖)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    calc Real.sqrt (∑ x : 𝒳, ∑ y : 𝒳, kernelDiff (P θ) (P θ_star) k x y ^ 2)
        ≤ (Fintype.card 𝒳 : ℝ) * (M₁ * ‖θ - θ_star‖) := (Real.sqrt_le_sqrt hsq).trans_eq
          (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hM₁_nn (norm_nonneg _))))
      _ ≤ ((Fintype.card 𝒳 : ℝ) * M₁ + 1) * ‖θ - θ_star‖ := by
          rw [← mul_assoc, add_mul, one_mul]; exact le_add_of_nonneg_right (norm_nonneg _)

private lemma fderiv_sum_measureReal_mul [Fintype 𝒳]
    {f : 𝒳 → EuclideanSpace ℝ (Fin d) → ℝ} (π : Measure 𝒳) {ϑ : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ y : 𝒳, DifferentiableAt ℝ (f y) ϑ) :
    fderiv ℝ (fun t ↦ ∑ y : 𝒳, π.real {y} * f y t) ϑ =
      ∑ y : 𝒳, π.real {y} • fderiv ℝ (f y) ϑ :=
  (HasFDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) ↦
    ((hf y).hasFDerivAt.const_smul (π.real {y}))).fderiv

private lemma conditionB_of_convex_hessian_bound [Finite 𝒳] [MeasurableSingletonClass 𝒳]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {Θ U : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    (hconv : Convex ℝ Θ) (hθ_star : θ_star ∈ Θ) (hU_open : IsOpen U) (hΘU : Θ ⊆ U)
    (hMarkov : ∀ θ ∈ U, IsMarkovKernel (P θ))
    (hCk : ∀ x y : 𝒳, ContDiffOn ℝ 2 (fun θ ↦ lookAheadContrib (P θ) k x y) U)
    {M₁ M₂ : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hgrad_unif : ∀ x y : 𝒳, ∀ θ ∈ Θ, ‖fderiv ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ‖ ≤ M₁)
    (hhess_unif : ∀ x y : 𝒳, ∀ θ ∈ Θ,
      ‖fderiv ℝ (fderiv ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y)) θ‖ ≤ M₂) :
    ConditionB P π Θ θ_star k := by
  cases nonempty_fintype 𝒳
  have hdiff_k : ∀ x y : 𝒳, ∀ θ ∈ U,
      DifferentiableAt ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ := fun x y θ hθ ↦
    ((hCk x y).differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hθ)
  have hdiff_fk : ∀ x y : 𝒳, ∀ θ ∈ U,
      DifferentiableAt ℝ (fderiv ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y)) θ := fun x y θ hθ ↦
    (((hCk x y).fderiv_of_isOpen hU_open (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hU_open.mem_nhds hθ)
  have hdiff_star (x y : 𝒳) : DifferentiableAt ℝ (fun θ ↦ lookAheadContrib (P θ) k x y) θ_star :=
    hdiff_k x y θ_star (hΘU hθ_star)
  have hgrad_bind (x : 𝒳) :
      HasGradientAt (fun θ ↦ ((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x})
        (∑' y : 𝒳, π.real {y} • ∇ (fun θ ↦ lookAheadContrib (P θ) k x y) θ_star) θ_star := by
    have hcongr : (fun θ ↦ ((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) =ᶠ[𝓝 θ_star]
        (fun θ ↦ ∑ y : 𝒳, π.real {y} * lookAheadContrib (P θ) k x y) := by
      filter_upwards [hU_open.mem_nhds (hΘU hθ_star)] with θ hθ
      have := hMarkov θ hθ; rw [bind_pow_real_singleton (P θ) k π x, tsum_fintype]
    rw [hasGradientAt_iff_hasFDerivAt, tsum_fintype, map_sum]
    refine (HasFDerivAt.fun_sum fun y _ ↦ ((hdiff_star x y).hasGradientAt.hasFDerivAt.const_smul
      (π.real {y})).congr_fderiv (by ext v; simp)).congr_of_eventuallyEq hcongr
  let C : ℝ := (Fintype.card 𝒳 : ℝ) * (2 * M₁ * M₂) + 1
  refine ⟨hdiff_star, fun _ ↦ Summable.of_finite, hgrad_bind,
    ⟨C, by positivity, fun θ hθ ↦ ⟨Summable.of_finite, Summable.of_finite, ?_⟩⟩⟩
  simp_rw [tsum_fintype]
  have hf_diff (x : 𝒳) : ∀ ϑ ∈ U,
      DifferentiableAt ℝ (fun t ↦ ∑ y : 𝒳, π.real {y} * lookAheadContrib (P t) k x y) ϑ :=
    fun ϑ hϑ ↦ DifferentiableAt.fun_sum fun y _ ↦ (hdiff_k x y ϑ hϑ).const_mul _
  have hf_grad_bound (x : 𝒳) : ∀ ϑ ∈ Θ,
      ‖fderiv ℝ (fun t ↦ ∑ y : 𝒳, π.real {y} * lookAheadContrib (P t) k x y) ϑ‖ ≤ M₁ := by
    intro ϑ hϑ
    rw [fderiv_sum_measureReal_mul π fun y ↦ hdiff_k x y ϑ (hΘU hϑ)]
    calc ‖∑ y : 𝒳, π.real {y} • fderiv ℝ (fun t ↦ lookAheadContrib (P t) k x y) ϑ‖
        ≤ ∑ y : 𝒳, π.real {y} * ‖fderiv ℝ (fun t ↦ lookAheadContrib (P t) k x y) ϑ‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg])
      _ ≤ ∑ y : 𝒳, π.real {y} * M₁ := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hgrad_unif x y ϑ hϑ) measureReal_nonneg
      _ = M₁ := by rw [← Finset.sum_mul, sum_singleton_real_of_prob π, one_mul]
  have hrem_x (x : 𝒳) :
      |(((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} -
          ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ^ 2 -
        ⟪kernelPiGrad P π k θ_star x, θ - θ_star⟫_ℝ ^ 2| ≤ (2 * M₁ * M₂) * ‖θ - θ_star‖ ^ 3 := by
    let fx : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t ↦ ∑ y : 𝒳, π.real {y} * lookAheadContrib (P t) k x y
    have hfx_eq (ϑ : EuclideanSpace ℝ (Fin d)) (hϑ : ϑ ∈ Θ) :
        ((P ϑ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} = fx ϑ := by
      have := hMarkov ϑ (hΘU hϑ); rw [bind_pow_real_singleton (P ϑ) k π x, tsum_fintype]
    have hlin : ⟪kernelPiGrad P π k θ_star x, θ - θ_star⟫_ℝ = fderiv ℝ fx θ_star (θ - θ_star) := by
      have hcongr : (fun ϑ ↦ ((P ϑ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) =ᶠ[𝓝 θ_star] fx := by
        filter_upwards [hU_open.mem_nhds (hΘU hθ_star)] with ϑ hϑ
        have := hMarkov ϑ hϑ; rw [bind_pow_real_singleton (P ϑ) k π x, tsum_fintype]
      have heq := ((hgrad_bind x).hasFDerivAt.congr_of_eventuallyEq hcongr.symm).unique
        (hf_diff x θ_star (hΘU hθ_star)).hasFDerivAt
      rw [kernelPiGrad_def, (hgrad_bind x).gradient, ← InnerProductSpace.toDual_apply_apply]
      exact congr_arg (· (θ - θ_star)) heq
    have hΔ : |fx θ - fx θ_star| ≤ M₁ * ‖θ - θ_star‖ := by
      simpa only [Real.norm_eq_abs] using hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun ϑ hϑ ↦ hf_diff x ϑ (hΘU hϑ)) (hf_grad_bound x) hθ_star hθ
    have hL : |fderiv ℝ fx θ_star (θ - θ_star)| ≤ M₁ * ‖θ - θ_star‖ := by
      simpa only [Real.norm_eq_abs] using (fderiv ℝ fx θ_star).le_opNorm (θ - θ_star) |>.trans
        (mul_le_mul_of_nonneg_right (hf_grad_bound x θ_star hθ_star) (norm_nonneg _))
    have hsum_abs : |fx θ - fx θ_star + fderiv ℝ fx θ_star (θ - θ_star)| ≤ 2 * M₁ * ‖θ - θ_star‖ :=
      (abs_add_le _ _).trans ((add_le_add hΔ hL).trans_eq (by ring))
    have hseg_sub : segment ℝ θ_star θ ⊆ Θ := hconv.segment_subset hθ_star hθ
    have hfd_sub (t : EuclideanSpace ℝ (Fin d)) (ht : t ∈ segment ℝ θ_star θ) :
        ‖fderiv ℝ fx t - fderiv ℝ fx θ_star‖ ≤ M₂ * ‖θ - θ_star‖ := by
      have hsub_t : ‖fderiv ℝ fx t - fderiv ℝ fx θ_star‖ ≤
          ∑ y : 𝒳, π.real {y} * ‖fderiv ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) t -
              fderiv ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ_star‖ := by
        rw [fderiv_sum_measureReal_mul π fun y ↦ hdiff_k x y t (hΘU (hseg_sub ht)),
          fderiv_sum_measureReal_mul π fun y ↦ hdiff_k x y θ_star (hΘU hθ_star),
          ← Finset.sum_sub_distrib]
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ ↦ by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg])
      have ht_norm : ‖t - θ_star‖ ≤ ‖θ - θ_star‖ := by
        rw [segment_eq_image] at ht; obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := ht
        rw [show (1 - s) • θ_star + s • θ - θ_star = s • (θ - θ_star) by
          rw [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        exact mul_le_of_le_one_left (norm_nonneg _) hs1
      calc ‖fderiv ℝ fx t - fderiv ℝ fx θ_star‖
          ≤ ∑ y : 𝒳, π.real {y} * (M₂ * ‖t - θ_star‖) :=
            hsub_t.trans (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
              (hconv.norm_image_sub_le_of_norm_fderiv_le (fun ϑ hϑ ↦ hdiff_fk x y ϑ (hΘU hϑ))
                (hhess_unif x y) hθ_star (hseg_sub ht)) measureReal_nonneg)
        _ = M₂ * ‖t - θ_star‖ := by rw [← Finset.sum_mul, sum_singleton_real_of_prob π, one_mul]
        _ ≤ M₂ * ‖θ - θ_star‖ := mul_le_mul_of_nonneg_left ht_norm hM₂_nn
    have hquad : |fx θ - fx θ_star - fderiv ℝ fx θ_star (θ - θ_star)| ≤ M₂ * ‖θ - θ_star‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq, mul_assoc] using
        (convex_segment θ_star θ).norm_image_sub_le_of_norm_fderiv_le'
          (fun t ht ↦ hf_diff x t (hΘU (hseg_sub ht))) hfd_sub
          (left_mem_segment ℝ θ_star θ) (right_mem_segment ℝ θ_star θ)
    rw [hfx_eq θ hθ, hfx_eq θ_star hθ_star, hlin, sq_sub_sq, abs_mul, mul_comm]
    calc |fx θ - fx θ_star - fderiv ℝ fx θ_star (θ - θ_star)| *
          |fx θ - fx θ_star + fderiv ℝ fx θ_star (θ - θ_star)|
        ≤ (M₂ * ‖θ - θ_star‖ ^ 2) * (2 * M₁ * ‖θ - θ_star‖) :=
          mul_le_mul hquad hsum_abs (abs_nonneg _) (mul_nonneg hM₂_nn (sq_nonneg _))
      _ = 2 * M₁ * M₂ * ‖θ - θ_star‖ ^ 3 := by ring
  calc |∑ x : 𝒳, (((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} -
          ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ^ 2 -
        ∑ x : 𝒳, ⟪kernelPiGrad P π k θ_star x, θ - θ_star⟫_ℝ ^ 2|
      ≤ ∑ x : 𝒳, |(((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} -
          ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ^ 2 -
        ⟪kernelPiGrad P π k θ_star x, θ - θ_star⟫_ℝ ^ 2| := by
          rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : 𝒳, (2 * M₁ * M₂) * ‖θ - θ_star‖ ^ 3 := Finset.sum_le_sum fun x _ ↦ hrem_x x
    _ = (Fintype.card 𝒳 : ℝ) * (2 * M₁ * M₂) * ‖θ - θ_star‖ ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ C * ‖θ - θ_star‖ ^ 3 := mul_le_mul_of_nonneg_right
        (by simp only [C, le_add_iff_nonneg_right, zero_le_one]) (pow_nonneg (norm_nonneg _) 3)

/-- **Remark 3.2 (`rem:relaxed-parameter-space`)**: on a finite state space, if `Θ ⊆ U` is
convex, `U` is open with `P θ` Markov and `C²` on `U`, and the gradient and Hessian of
`θ ↦ ((P θ ^ k) y).real {x}` are uniformly bounded on `Θ`, then `ConditionA` and `ConditionB`
hold. -/
theorem rem_3_2_regularity_of_convex_bounded_hessian [Finite 𝒳] [MeasurableSingletonClass 𝒳]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {Θ U : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hconv : Convex ℝ Θ) (hθ_star : θ_star ∈ Θ) (hU_open : IsOpen U) (hΘU : Θ ⊆ U)
    (hMarkov : ∀ θ ∈ U, IsMarkovKernel (P θ))
    (hC2 : ∀ x y : 𝒳, ContDiffOn ℝ 2 (fun θ ↦ (P θ x).real {y}) U) (k : ℕ)
    (hgrad : ∀ x y : 𝒳, ∃ M₁ : ℝ, ∀ θ ∈ Θ,
      ‖fderiv ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ‖ ≤ M₁)
    (hhess : ∀ x y : 𝒳, ∃ M₂ : ℝ, ∀ θ ∈ Θ,
      ‖fderiv ℝ (fderiv ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y)) θ‖ ≤ M₂) :
    ConditionA P Θ θ_star k ∧ ConditionB P π Θ θ_star k := by
  cases nonempty_fintype 𝒳
  have hCk : ∀ x y : 𝒳, ContDiffOn ℝ 2 (fun θ ↦ lookAheadContrib (P θ) k x y) U :=
    fun x y ↦ contDiffOn_lookAheadContrib_pow hMarkov hC2 k x y
  have hbounds : ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ x y : 𝒳, ∀ θ ∈ Θ, ‖fderiv ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ‖ ≤ M₁) ∧
      (∀ x y : 𝒳, ∀ θ ∈ Θ,
        ‖fderiv ℝ (fderiv ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y)) θ‖ ≤ M₂) := by
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure π
    have hne : (Finset.univ : Finset (𝒳 × 𝒳)).Nonempty := ⟨(x₀, x₀), Finset.mem_univ _⟩
    choose M₁_fn hM₁_fn using hgrad; choose M₂_fn hM₂_fn using hhess
    refine ⟨Finset.univ.sup' hne (fun p : 𝒳 × 𝒳 ↦ max (M₁_fn p.1 p.2) 0),
      Finset.univ.sup' hne (fun p : 𝒳 × 𝒳 ↦ max (M₂_fn p.1 p.2) 0),
      le_trans (le_max_right _ _)
        (Finset.le_sup' (fun p : 𝒳 × 𝒳 ↦ max (M₁_fn p.1 p.2) 0) (Finset.mem_univ (x₀, x₀))),
      le_trans (le_max_right _ _)
        (Finset.le_sup' (fun p : 𝒳 × 𝒳 ↦ max (M₂_fn p.1 p.2) 0) (Finset.mem_univ (x₀, x₀))),
      fun x y θ hθ ↦ (hM₁_fn x y θ hθ).trans ((le_max_left _ _).trans
        (Finset.le_sup' (fun p : 𝒳 × 𝒳 ↦ max (M₁_fn p.1 p.2) 0) (Finset.mem_univ (x, y)))),
      fun x y θ hθ ↦ (hM₂_fn x y θ hθ).trans ((le_max_left _ _).trans
        (Finset.le_sup' (fun p : 𝒳 × 𝒳 ↦ max (M₂_fn p.1 p.2) 0) (Finset.mem_univ (x, y))))⟩
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hgrad_unif, hhess_unif⟩ := hbounds
  exact ⟨conditionA_of_convex_grad_bound k hconv hθ_star hU_open hΘU hMarkov hCk hM₁_nn hgrad_unif,
    conditionB_of_convex_hessian_bound k hconv hθ_star hU_open hΘU hMarkov hCk hM₁_nn hM₂_nn
      hgrad_unif hhess_unif⟩

/-- **Proposition 3.1 (`prop:regularity-finite`)**: on a finite state space, if `Θ ⊆ U` is
convex and compact, `U` is open with `P θ` Markov and `C²` on `U`, then both `ConditionA` and
`ConditionB` hold for every `k : ℕ` and `θ_star ∈ Θ`. -/
theorem prop_3_1_regularity_finite [Finite 𝒳] [MeasurableSingletonClass 𝒳]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {Θ U : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hconv : Convex ℝ Θ) (hcomp : IsCompact Θ) (hθ_star : θ_star ∈ Θ) (hU_open : IsOpen U)
    (hΘU : Θ ⊆ U) (hMarkov : ∀ θ ∈ U, IsMarkovKernel (P θ))
    (hC2 : ∀ x y : 𝒳, ContDiffOn ℝ 2 (fun θ ↦ (P θ x).real {y}) U) (k : ℕ) :
    ConditionA P Θ θ_star k ∧ ConditionB P π Θ θ_star k := by
  have hCk : ∀ x y : 𝒳, ContDiffOn ℝ 2 (fun θ ↦ lookAheadContrib (P θ) k x y) U :=
    fun x y ↦ contDiffOn_lookAheadContrib_pow hMarkov hC2 k x y
  have hgrad : ∀ x y : 𝒳, ∃ M₁ : ℝ, ∀ θ ∈ Θ,
      ‖fderiv ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y) θ‖ ≤ M₁ := fun x y ↦ by
    obtain ⟨M₁, hM₁⟩ := (hcomp.image_of_continuousOn
      (((hCk x y).continuousOn_fderiv_of_isOpen hU_open (by norm_num)).norm.mono hΘU)).bddAbove
    exact ⟨M₁, fun θ hθ ↦ hM₁ ⟨θ, hθ, rfl⟩⟩
  have hhess : ∀ x y : 𝒳, ∃ M₂ : ℝ, ∀ θ ∈ Θ,
      ‖fderiv ℝ (fderiv ℝ (fun ϑ ↦ lookAheadContrib (P ϑ) k x y)) θ‖ ≤ M₂ := fun x y ↦ by
    obtain ⟨M₂, hM₂⟩ := (hcomp.image_of_continuousOn
      ((((hCk x y).fderiv_of_isOpen hU_open (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
        hU_open (by norm_num)).norm.mono hΘU)).bddAbove
    exact ⟨M₂, fun θ hθ ↦ hM₂ ⟨θ, hθ, rfl⟩⟩
  exact rem_3_2_regularity_of_convex_bounded_hessian hconv hθ_star hU_open hΘU hMarkov hC2 k
    hgrad hhess

end Proposition3_1_And_Remark3_2

end Papers.arxiv_2610_04069

end
