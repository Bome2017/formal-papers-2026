module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptEMA: Adaptive Exponential
   Moving Average for Stochastic Optimization with Zero-Noise Optimality", arXiv:2603.09923,
   https://arxiv.org/abs/2603.09923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AverageSmoothness
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# OptEMA Core Definitions, Assumptions, and Algorithm Trajectories

Core mathematical definitions and API for Ganzhao Yuan,
*OptEMA: Adaptive Exponential Moving Average for Stochastic Optimization with Zero-Noise
Optimality* (`arXiv:2603.09923`).

## Main declarations

* **Elementwise Euclidean operations**: `vecMul`, `vecSq`, `vecSqrt`, `vecDiv`, `scalarAddVec`,
  `vecSupNorm`, together with coordinatewise evaluation and norm/inner-product inequalities.
* **Standing assumptions**: `IsLowerBounded`, `IsStochGradOracle`, `IsAdaptedIIDNoise`,
  `HasBoundedStochGrad` (paired with `Optimization.IsLipschitzGrad`).
* **Corrected AdaGrad-Norm schedule**: `gradEnergy`, `maxGradNorm`, `correctedRho`.
* **OptEMA trajectories**: unified closed-loop trajectory functions `optEMAX`, `optEMAM`,
  `optEMAV`, `optEMAG`, `optEMAGradEnergy`, `optEMAMNormSum`, `optEMARho`, `optEMAAlpha`,
  `optEMABeta`, `optEMAGamma`, and their specializations `optEMAM*` (OptEMA-M) and `optEMAV*`
  (OptEMA-V).

## Source correspondence

* Section 2: elementwise vector notation, Assumptions `\label{ass:F}`, `\label{ass:BG}`.
* Section 3: Algorithm 1, closed-loop schedule
  `\rho_t`, OptEMA-M, and OptEMA-V.
* Section 4: cumulative sums `\GGG_t`, `\MMM_t`, running max norm
  `\hat{g}_t`, and filtration `\FF_{t-1}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2603_09923

/-! ### Elementwise operations on `EuclideanSpace ℝ (Fin n)` -/

section ElementwiseVec

variable {n : ℕ}

/-- Elementwise (Hadamard) product `x ⊙ y` on `EuclideanSpace ℝ (Fin n)`. -/
def vecMul (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x i * y i)

/-- Definitional unfolding of `vecMul`. -/
theorem vecMul_def (x y : EuclideanSpace ℝ (Fin n)) :
    vecMul x y = WithLp.toLp 2 (fun i ↦ x i * y i) := by
  rfl

@[simp, grind =]
theorem vecMul_apply (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecMul x y i = x i * y i := by
  rfl

/-- Elementwise square `x ⊙ x` on `EuclideanSpace ℝ (Fin n)`. -/
def vecSq (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x i ^ 2)

/-- Definitional unfolding of `vecSq`. -/
theorem vecSq_def (x : EuclideanSpace ℝ (Fin n)) :
    vecSq x = WithLp.toLp 2 (fun i ↦ x i ^ 2) := by
  rfl

@[simp, grind =]
theorem vecSq_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecSq x i = x i ^ 2 := by
  rfl

/-- Elementwise square root `√v` on `EuclideanSpace ℝ (Fin n)`. -/
def vecSqrt (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt (v i))

/-- Definitional unfolding of `vecSqrt`. -/
theorem vecSqrt_def (v : EuclideanSpace ℝ (Fin n)) :
    vecSqrt v = WithLp.toLp 2 (fun i ↦ Real.sqrt (v i)) := by
  rfl

@[simp, grind =]
theorem vecSqrt_apply (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecSqrt v i = Real.sqrt (v i) := by
  rfl

/-- Elementwise division `x / y` on `EuclideanSpace ℝ (Fin n)`. -/
def vecDiv (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x i / y i)

/-- Definitional unfolding of `vecDiv`. -/
theorem vecDiv_def (x y : EuclideanSpace ℝ (Fin n)) :
    vecDiv x y = WithLp.toLp 2 (fun i ↦ x i / y i) := by
  rfl

@[simp, grind =]
theorem vecDiv_apply (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecDiv x y i = x i / y i := by
  rfl

@[simp]
theorem vecDiv_zero_left (y : EuclideanSpace ℝ (Fin n)) :
    vecDiv (0 : EuclideanSpace ℝ (Fin n)) y = 0 := by
  ext i
  simp

/-- Coordinatewise scalar shift `c + v` on `EuclideanSpace ℝ (Fin n)`. -/
def scalarAddVec (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ c + v i)

/-- Definitional unfolding of `scalarAddVec`. -/
theorem scalarAddVec_def (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    scalarAddVec c v = WithLp.toLp 2 (fun i ↦ c + v i) := by
  rfl

@[simp, grind =]
theorem scalarAddVec_apply (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    scalarAddVec c v i = c + v i := by
  rfl

/-- Coordinatewise `ℓ_∞` norm `‖v‖_∞ = max_i |v_i|` on `EuclideanSpace ℝ (Fin n)`. -/
def vecSupNorm (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((Finset.univ.sup (fun i : Fin n ↦ ‖v i‖₊) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `vecSupNorm`. -/
theorem vecSupNorm_def (v : EuclideanSpace ℝ (Fin n)) :
    vecSupNorm v = ((Finset.univ.sup (fun i : Fin n ↦ ‖v i‖₊) : ℝ≥0) : ℝ) := by
  rfl

/-- `vecSupNorm v` is always nonnegative. -/
theorem vecSupNorm_nonneg (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ vecSupNorm v := by
  rw [vecSupNorm_def]
  exact NNReal.coe_nonneg _

/-- Every coordinate magnitude `|v i|` is bounded by `vecSupNorm v`. -/
theorem abs_apply_le_vecSupNorm (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v i| ≤ vecSupNorm v := by
  rw [vecSupNorm_def]
  have hle : ‖v i‖₊ ≤ Finset.univ.sup (fun j : Fin n ↦ ‖v j‖₊) :=
    Finset.le_sup (f := fun j : Fin n ↦ ‖v j‖₊) (Finset.mem_univ i)
  simpa [Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr hle)

/-- `vecSupNorm v` is bounded by `‖v‖` on `EuclideanSpace ℝ (Fin n)`. -/
theorem vecSupNorm_le_norm (v : EuclideanSpace ℝ (Fin n)) : vecSupNorm v ≤ ‖v‖ := by
  rw [vecSupNorm_def]
  have hnn : Finset.univ.sup (fun i : Fin n ↦ ‖v i‖₊) ≤ ‖v‖₊ := by
    refine Finset.sup_le fun i _ ↦ ?_
    exact_mod_cast PiLp.norm_apply_le v i
  simpa using (NNReal.coe_le_coe.mpr hnn)

/-- Upper bound on `vecSupNorm` from a uniform coordinatewise bound. -/
theorem vecSupNorm_le_of_forall {v : EuclideanSpace ℝ (Fin n)} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i : Fin n, |v i| ≤ M) : vecSupNorm v ≤ M := by
  rw [vecSupNorm_def]
  have hle : Finset.univ.sup (fun i : Fin n ↦ ‖v i‖₊) ≤ Real.toNNReal M := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM]
    simpa [Real.norm_eq_abs] using hv i
  simpa [Real.coe_toNNReal M hM] using (NNReal.coe_le_coe.mpr hle)

/-- `‖x ⊙ x‖ ≤ ‖x‖ ^ 2` for the elementwise square on `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_vecSq_le (x : EuclideanSpace ℝ (Fin n)) : ‖vecSq x‖ ≤ ‖x‖ ^ 2 := by
  have hsq : ‖vecSq x‖ ^ 2 ≤ (‖x‖ ^ 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [vecSq_apply, Real.norm_eq_abs, sq_abs]
    have hpow : ∑ i : Fin n, (x i ^ 2) ^ 2 ≤ (∑ i : Fin n, x i ^ 2) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ sq_nonneg (x i)
    simpa [pow_mul] using hpow
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (sq_nonneg _) two_ne_zero).1 hsq

/-- `‖u / (ε + √v)‖ ≤ ‖u‖ / ε` whenever `0 < ε`. -/
theorem norm_vecDiv_scalarAddVec_sqrt_le {ε : ℝ} (hε : 0 < ε)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ‖vecDiv u (scalarAddVec ε (vecSqrt v))‖ ≤ ‖u‖ / ε := by
  have hsq : ‖vecDiv u (scalarAddVec ε (vecSqrt v))‖ ^ 2 ≤ (‖u‖ / ε) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, div_pow, PiLp.norm_sq_eq_of_L2, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [vecDiv_apply, scalarAddVec_apply, vecSqrt_apply, Real.norm_eq_abs, sq_abs, div_pow]
    have hden : ε ≤ ε + Real.sqrt (v i) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hden_sq : ε ^ 2 ≤ (ε + Real.sqrt (v i)) ^ 2 := by nlinarith [hε, Real.sqrt_nonneg (v i)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hε) hden_sq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hε.le) two_ne_zero).1
    hsq

/-- Lower bound on `⟪u, u / (ε + √v)⟫` when `0 < ε`. -/
theorem inner_vecDiv_scalarAddVec_sqrt_ge {ε : ℝ} (hε : 0 < ε)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ‖u‖ ^ 2 / (ε + Real.sqrt (vecSupNorm v)) ≤
      inner ℝ u (vecDiv u (scalarAddVec ε (vecSqrt v))) := by
  rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, vecDiv_apply, scalarAddVec_apply,
    vecSqrt_apply, Real.norm_eq_abs, sq_abs]
  have hden_pos : 0 < ε + Real.sqrt (v i) := by positivity
  have hsup : v i ≤ vecSupNorm v := (le_abs_self (v i)).trans (abs_apply_le_vecSupNorm v i)
  have hden_le : ε + Real.sqrt (v i) ≤ ε + Real.sqrt (vecSupNorm v) := by gcongr
  have hmul_div : u i / (ε + Real.sqrt (v i)) * u i = u i ^ 2 / (ε + Real.sqrt (v i)) := by
    ring
  rw [hmul_div]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le

/-- Pointwise reciprocal-sqrt Lipschitz bound: for `a ≥ 0`, `b ≥ 0`, and `ε > 0`,
`(1 / (ε + √a) - 1 / (ε + √b)) ^ 2 ≤ |a - b| / ε ^ 4`. -/
theorem inv_add_sqrt_sub_sq_le {ε a b : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 / (ε + Real.sqrt a) - 1 / (ε + Real.sqrt b)) ^ 2 ≤ |a - b| / ε ^ 4 := by
  have hda : 0 < ε + Real.sqrt a := by positivity
  have hdb : 0 < ε + Real.sqrt b := by positivity
  have hdiff :
      1 / (ε + Real.sqrt a) - 1 / (ε + Real.sqrt b) =
        (Real.sqrt b - Real.sqrt a) / ((ε + Real.sqrt a) * (ε + Real.sqrt b)) := by
    field_simp [hda.ne', hdb.ne']
    ring
  rw [hdiff, div_pow]
  have hnum : (Real.sqrt b - Real.sqrt a) ^ 2 ≤ |a - b| := by
    have hprod :
        |Real.sqrt b - Real.sqrt a| * (Real.sqrt b + Real.sqrt a) = |b - a| := by
      have hnonneg : 0 ≤ Real.sqrt b + Real.sqrt a := by positivity
      calc |Real.sqrt b - Real.sqrt a| * (Real.sqrt b + Real.sqrt a)
          = |Real.sqrt b - Real.sqrt a| * |Real.sqrt b + Real.sqrt a| := by
            rw [abs_of_nonneg hnonneg]
        _ = |(Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a)| := (abs_mul _ _).symm
        _ = |b - a| := by
            congr 1
            nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hle_sum : |Real.sqrt b - Real.sqrt a| ≤ Real.sqrt b + Real.sqrt a := by
      simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using abs_sub (Real.sqrt b) (Real.sqrt a)
    calc (Real.sqrt b - Real.sqrt a) ^ 2
        = |Real.sqrt b - Real.sqrt a| * |Real.sqrt b - Real.sqrt a| := by
          rw [← sq_abs, sq]
      _ ≤ |Real.sqrt b - Real.sqrt a| * (Real.sqrt b + Real.sqrt a) :=
          mul_le_mul_of_nonneg_left hle_sum (abs_nonneg _)
      _ = |b - a| := hprod
      _ = |a - b| := abs_sub_comm b a
  have hden : ε ^ 4 ≤ ((ε + Real.sqrt a) * (ε + Real.sqrt b)) ^ 2 := by
    have h1 : ε ≤ ε + Real.sqrt a := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have h2 : ε ≤ ε + Real.sqrt b := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have h3 : ε * ε ≤ (ε + Real.sqrt a) * (ε + Real.sqrt b) :=
      mul_le_mul h1 h2 hε.le hda.le
    calc ε ^ 4 = (ε * ε) ^ 2 := by ring
      _ ≤ ((ε + Real.sqrt a) * (ε + Real.sqrt b)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3 2
  have hdiv1 :
      (Real.sqrt b - Real.sqrt a) ^ 2 / ((ε + Real.sqrt a) * (ε + Real.sqrt b)) ^ 2 ≤
        |a - b| / ((ε + Real.sqrt a) * (ε + Real.sqrt b)) ^ 2 :=
    div_le_div_of_nonneg_right hnum (sq_nonneg _)
  have hdiv2 :
      |a - b| / ((ε + Real.sqrt a) * (ε + Real.sqrt b)) ^ 2 ≤ |a - b| / ε ^ 4 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hε 4) hden
  exact hdiv1.trans hdiv2

/-- Squared-norm sensitivity of elementwise division by `ε + √v` for nonnegative vectors `u, v`. -/
theorem norm_vecDiv_scalarAddVec_sub_sq_le {ε : ℝ} (hε : 0 < ε)
    (m u v : EuclideanSpace ℝ (Fin n)) (hu : ∀ i : Fin n, 0 ≤ u i) (hv : ∀ i : Fin n, 0 ≤ v i) :
    ‖vecDiv m (scalarAddVec ε (vecSqrt u)) - vecDiv m (scalarAddVec ε (vecSqrt v))‖ ^ 2 ≤
      ‖m‖ ^ 2 * vecSupNorm (u - v) / ε ^ 4 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, vecDiv_apply, scalarAddVec_apply, vecSqrt_apply, Real.norm_eq_abs,
    sq_abs]
  have hsplit :
      m i / (ε + Real.sqrt (u i)) - m i / (ε + Real.sqrt (v i)) =
        m i * (1 / (ε + Real.sqrt (u i)) - 1 / (ε + Real.sqrt (v i))) := by
    ring
  rw [hsplit, mul_pow]
  have hdiff : (1 / (ε + Real.sqrt (u i)) - 1 / (ε + Real.sqrt (v i))) ^ 2 ≤
      vecSupNorm (u - v) / ε ^ 4 := by
    have hpt := inv_add_sqrt_sub_sq_le hε (hu i) (hv i)
    have hsup : |u i - v i| ≤ vecSupNorm (u - v) := by
      simpa [PiLp.sub_apply] using abs_apply_le_vecSupNorm (u - v) i
    exact hpt.trans (div_le_div_of_nonneg_right hsup (pow_nonneg hε.le 4))
  calc m i ^ 2 * (1 / (ε + Real.sqrt (u i)) - 1 / (ε + Real.sqrt (v i))) ^ 2
      ≤ m i ^ 2 * (vecSupNorm (u - v) / ε ^ 4) :=
        mul_le_mul_of_nonneg_left hdiff (sq_nonneg _)
    _ = m i ^ 2 * vecSupNorm (u - v) / ε ^ 4 := by ring

end ElementwiseVec

/-! ### Standing assumptions (Section 2) -/

section Assumptions

variable {n : ℕ} {Ω Ξ : Type*}

/-- Assumption `\label{ass:F}`: `f` is bounded below by `fStar`. -/
def IsLowerBounded (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStar : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), fStar ≤ f x

theorem isLowerBounded_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStar : ℝ) :
    IsLowerBounded f fStar = ∀ x, fStar ≤ f x := by
  rfl

@[simp, grind =]
theorem isLowerBounded_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStar : ℝ} :
    IsLowerBounded f fStar ↔ ∀ x, fStar ≤ f x := by
  exact Iff.rfl

/-- Assumption `\label{ass:sigma}`: `stochGrad` is jointly measurable, square-integrable in
noise against `D`, unbiased (`E_D[stochGrad x ξ] = ∇f(x)`), with variance bounded by `σ^2`. -/
def IsStochGradOracle [MeasurableSpace Ξ]
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (D : Measure Ξ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ StronglyMeasurable (Function.uncurry stochGrad) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), MemLp (stochGrad x) 2 D) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ∫ y, stochGrad x y ∂D = gradient f x) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), ∫ y, ‖stochGrad x y - gradient f x‖ ^ 2 ∂D ≤ σ ^ 2

theorem isStochGradOracle_def [MeasurableSpace Ξ]
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (D : Measure Ξ) (σ : ℝ) :
    IsStochGradOracle f stochGrad D σ =
      (0 ≤ σ ∧ StronglyMeasurable (Function.uncurry stochGrad) ∧
        (∀ x, MemLp (stochGrad x) 2 D) ∧
        (∀ x, ∫ y, stochGrad x y ∂D = gradient f x) ∧
        ∀ x, ∫ y, ‖stochGrad x y - gradient f x‖ ^ 2 ∂D ≤ σ ^ 2) := by
  rfl

@[simp]
theorem isStochGradOracle_iff [MeasurableSpace Ξ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {D : Measure Ξ} {σ : ℝ} :
    IsStochGradOracle f stochGrad D σ ↔
      0 ≤ σ ∧ StronglyMeasurable (Function.uncurry stochGrad) ∧
        (∀ x, MemLp (stochGrad x) 2 D) ∧
        (∀ x, ∫ y, stochGrad x y ∂D = gradient f x) ∧
        ∀ x, ∫ y, ‖stochGrad x y - gradient f x‖ ^ 2 ∂D ≤ σ ^ 2 := by
  exact Iff.rfl

/-- Adapted i.i.d. sampling assumption for `(ξ_t)_{t ≥ 1}` relative to `(ℱ, μ)` with law `D`. -/
def IsAdaptedIIDNoise {mΩ : MeasurableSpace Ω} [mΞ : MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (D : Measure Ξ) : Prop :=
  (∀ t : ℕ, 1 ≤ t → Measurable[ℱ t] (ξ t)) ∧
    (∀ t : ℕ, 1 ≤ t → Indep (mΞ.comap (ξ t)) (ℱ (t - 1)) μ) ∧
    ∀ t : ℕ, 1 ≤ t → μ.map (ξ t) = D

theorem isAdaptedIIDNoise_def {mΩ : MeasurableSpace Ω} [mΞ : MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (D : Measure Ξ) :
    IsAdaptedIIDNoise ξ ℱ μ D =
      ((∀ t, 1 ≤ t → Measurable[ℱ t] (ξ t)) ∧
        (∀ t, 1 ≤ t → Indep (mΞ.comap (ξ t)) (ℱ (t - 1)) μ) ∧
        ∀ t, 1 ≤ t → μ.map (ξ t) = D) := by
  rfl

@[simp]
theorem isAdaptedIIDNoise_iff {mΩ : MeasurableSpace Ω} [mΞ : MeasurableSpace Ξ]
    {ξ : ℕ → Ω → Ξ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {D : Measure Ξ} :
    IsAdaptedIIDNoise ξ ℱ μ D ↔
      (∀ t, 1 ≤ t → Measurable[ℱ t] (ξ t)) ∧
        (∀ t, 1 ≤ t → Indep (mΞ.comap (ξ t)) (ℱ (t - 1)) μ) ∧
        ∀ t, 1 ≤ t → μ.map (ξ t) = D := by
  exact Iff.rfl

/-- Assumption `\label{ass:BG}`: almost-sure uniform stochastic gradient bound `‖g_t‖ ≤ \hat{G}`
with `\hat{G} > 0` for all `t ≥ 1`. -/
def HasBoundedStochGrad {mΩ : MeasurableSpace Ω}
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (gHat : ℝ) : Prop :=
  0 < gHat ∧ ∀ t : ℕ, 1 ≤ t → ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ gHat

theorem hasBoundedStochGrad_def {mΩ : MeasurableSpace Ω}
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (gHat : ℝ) :
    HasBoundedStochGrad g μ gHat =
      (0 < gHat ∧ ∀ t, 1 ≤ t → ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ gHat) := by
  rfl

@[simp]
theorem hasBoundedStochGrad_iff {mΩ : MeasurableSpace Ω}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω} {gHat : ℝ} :
    HasBoundedStochGrad g μ gHat ↔
      0 < gHat ∧ ∀ t, 1 ≤ t → ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ gHat := by
  exact Iff.rfl

end Assumptions

/-! ### Corrected AdaGrad-Norm statistics and schedule -/

section CorrectedSchedule

variable {n : ℕ}

/-- Accumulated squared stochastic gradient norm `G_t := ∑_{i=1}^t ‖g_i‖^2` (`G_0 = 0`). -/
def gradEnergy (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, ‖g i‖ ^ 2

theorem gradEnergy_def (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    gradEnergy g t = ∑ i ∈ Finset.Icc 1 t, ‖g i‖ ^ 2 := by
  rfl

@[simp]
theorem gradEnergy_zero (g : ℕ → EuclideanSpace ℝ (Fin n)) : gradEnergy g 0 = 0 := by
  simp [gradEnergy_def]

theorem gradEnergy_succ (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    gradEnergy g (t + 1) = gradEnergy g t + ‖g (t + 1)‖ ^ 2 := by
  simp [gradEnergy_def, Finset.sum_Icc_succ_top (Nat.succ_pos t)]

theorem gradEnergy_nonneg (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    0 ≤ gradEnergy g t := by
  rw [gradEnergy_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem gradEnergy_mono {g : ℕ → EuclideanSpace ℝ (Fin n)} {s t : ℕ} (hst : s ≤ t) :
    gradEnergy g s ≤ gradEnergy g t := by
  rw [gradEnergy_def, gradEnergy_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hst)
    fun _ _ _ ↦ sq_nonneg _

/-- Running maximum gradient norm `\hat{g}_t := \max_{1 ≤ i ≤ t} ‖g_i‖` (`\hat{g}_0 = 0`). -/
def maxGradNorm (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  ((Finset.Icc 1 t).sup (fun i ↦ ‖g i‖₊) : ℝ≥0)

theorem maxGradNorm_def (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    maxGradNorm g t = ((Finset.Icc 1 t).sup (fun i ↦ ‖g i‖₊) : ℝ≥0) := by
  rfl

@[simp]
theorem maxGradNorm_zero (g : ℕ → EuclideanSpace ℝ (Fin n)) : maxGradNorm g 0 = 0 := by
  rw [maxGradNorm_def]
  simp

theorem maxGradNorm_nonneg (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    0 ≤ maxGradNorm g t := by
  rw [maxGradNorm_def]
  exact NNReal.coe_nonneg _

theorem norm_le_maxGradNorm {g : ℕ → EuclideanSpace ℝ (Fin n)} {i t : ℕ}
    (hi : 1 ≤ i) (hit : i ≤ t) : ‖g i‖ ≤ maxGradNorm g t := by
  rw [maxGradNorm_def]
  have hle : ‖g i‖₊ ≤ (Finset.Icc 1 t).sup (fun j ↦ ‖g j‖₊) :=
    Finset.le_sup (f := fun j ↦ ‖g j‖₊) (Finset.mem_Icc.mpr ⟨hi, hit⟩)
  exact_mod_cast hle

theorem maxGradNorm_mono {g : ℕ → EuclideanSpace ℝ (Fin n)} {s t : ℕ} (hst : s ≤ t) :
    maxGradNorm g s ≤ maxGradNorm g t := by
  rw [maxGradNorm_def, maxGradNorm_def]
  exact_mod_cast Finset.sup_mono (Finset.Icc_subset_Icc_right hst)

theorem maxGradNorm_le_of_forall {g : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ i, 1 ≤ i → i ≤ t → ‖g i‖ ≤ M) : maxGradNorm g t ≤ M := by
  rw [maxGradNorm_def]
  have hle : (Finset.Icc 1 t).sup (fun i ↦ ‖g i‖₊) ≤ Real.toNNReal M := by
    refine Finset.sup_le fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM]
    exact hg i hi'.1 hi'.2
  simpa [Real.coe_toNNReal M hM] using (NNReal.coe_le_coe.mpr hle)

/-- Corrected AdaGrad-Norm coefficient `\rho_t` (`\rho_0 = 1`). -/
def correctedRho (τ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  if t = 0 then 1
  else Real.sqrt ((1 + (τ / (t : ℝ)) * gradEnergy g t) / (1 + gradEnergy g t))

theorem correctedRho_def (τ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    correctedRho τ g t =
      if t = 0 then 1
      else Real.sqrt ((1 + (τ / (t : ℝ)) * gradEnergy g t) / (1 + gradEnergy g t)) := by
  rfl

@[simp]
theorem correctedRho_zero (τ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin n)) :
    correctedRho τ g 0 = 1 := by
  simp [correctedRho_def]

theorem correctedRho_succ (τ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    correctedRho τ g (t + 1) =
      Real.sqrt ((1 + (τ / ((t + 1 : ℕ) : ℝ)) * gradEnergy g (t + 1)) /
        (1 + gradEnergy g (t + 1))) := by
  simp [correctedRho_def]

theorem correctedRho_pos {τ : ℝ} (hτ : 0 ≤ τ) (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    0 < correctedRho τ g t := by
  cases t with
  | zero => simp
  | succ k =>
    rw [correctedRho_succ]
    refine Real.sqrt_pos.mpr (div_pos ?_ ?_)
    · have hG := gradEnergy_nonneg g (k + 1)
      have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hterm : 0 ≤ τ / ((k + 1 : ℕ) : ℝ) * gradEnergy g (k + 1) := by positivity
      linarith
    · linarith [gradEnergy_nonneg g (k + 1)]

end CorrectedSchedule

/-! ### Unified closed-loop OptEMA trajectory and OptEMA-M / OptEMA-V variants -/

section OptEMARecurrence

variable {n : ℕ} {Ξ : Type*}

private structure StepVec (n : ℕ) where
  x : EuclideanSpace ℝ (Fin n)
  m : EuclideanSpace ℝ (Fin n)
  v : EuclideanSpace ℝ (Fin n)
  g : EuclideanSpace ℝ (Fin n)
  gradEn : ℝ
  momEn : ℝ
  rho : ℝ
  alpha : ℝ
  beta : ℝ
  gamma : ℝ

private def optEMAStep (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε τ : ℝ)
    (chooseAlpha : ℕ → ℝ → ℝ) (chooseBeta : ℕ → ℝ → ℝ) (chooseGamma : ℝ → ℝ → ℝ) :
    ℕ → StepVec n
  | 0 => ⟨x₁, 0, 0, 0, 0, 0, 1, 1, 1, 1⟩
  | k + 1 =>
    let prev := optEMAStep stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma k
    let xNext := prev.x - (θ * prev.gamma) • vecDiv prev.m (scalarAddVec ε (vecSqrt prev.v))
    let gNext := stochGrad xNext (ξ (k + 1))
    let gradEnNext := prev.gradEn + ‖gNext‖ ^ 2
    let rhoNext := Real.sqrt ((1 + (τ / ((k + 1 : ℕ) : ℝ)) * gradEnNext) / (1 + gradEnNext))
    let alphaNext := chooseAlpha (k + 1) rhoNext
    let betaNext := chooseBeta (k + 1) rhoNext
    let mNext := (1 - alphaNext) • prev.m + alphaNext • gNext
    let vNext := (1 - betaNext) • prev.v + betaNext • vecSq gNext
    let momEnNext := prev.momEn + ‖mNext‖ ^ 2
    let gammaNext := chooseGamma alphaNext momEnNext
    ⟨xNext, mNext, vNext, gNext, gradEnNext, momEnNext, rhoNext, alphaNext, betaNext, gammaNext⟩

section GenericTrajectory

variable (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
  (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε τ : ℝ)
  (chooseAlpha : ℕ → ℝ → ℝ) (chooseBeta : ℕ → ℝ → ℝ) (chooseGamma : ℝ → ℝ → ℝ)

/-- Parameter iterate `x_t` of the unified OptEMA recurrence (`x_0 = x_1`). -/
def optEMAX (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (optEMAStep stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t).x

/-- First-moment iterate `m_t` (`m_0 = 0`). -/
def optEMAM (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (optEMAStep stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t).m

/-- Second-moment iterate `v_t` (`v_0 = 0`). -/
def optEMAV (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (optEMAStep stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t).v

/-- Stochastic gradient iterate `g_t` (`g_0 = 0`). -/
def optEMAG (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (optEMAStep stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t).g

/-- Accumulated squared gradient energy `G_t = ∑_{i=1}^t ‖g_i‖^2` (`G_0 = 0`). -/
def optEMAGradEnergy (t : ℕ) : ℝ :=
  (optEMAStep stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t).gradEn

/-- Accumulated squared momentum energy `M_t = ∑_{j=1}^t ‖m_j‖^2` (`M_0 = 0`). -/
def optEMAMNormSum (t : ℕ) : ℝ :=
  (optEMAStep stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t).momEn

/-- Corrected AdaGrad-Norm feedback statistic `ρ_t` (`ρ_0 = 1`). -/
def optEMARho (t : ℕ) : ℝ :=
  (optEMAStep stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t).rho

/-- First-moment EMA coefficient `α_t` (`α_0 = 1`). -/
def optEMAAlpha (t : ℕ) : ℝ :=
  (optEMAStep stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t).alpha

/-- Second-moment EMA coefficient `β_t` (`β_0 = 1`). -/
def optEMABeta (t : ℕ) : ℝ :=
  (optEMAStep stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t).beta

/-- Effective stepsize `γ_t` (`γ_0 = 1`). -/
def optEMAGamma (t : ℕ) : ℝ :=
  (optEMAStep stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t).gamma

@[simp]
theorem optEMAX_zero :
    optEMAX stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma 0 = x₁ := by
  rfl

@[simp]
theorem optEMAM_zero :
    optEMAM stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma 0 = 0 := by
  rfl

@[simp]
theorem optEMAV_zero :
    optEMAV stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma 0 = 0 := by
  rfl

@[simp]
theorem optEMAG_zero :
    optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma 0 = 0 := by
  rfl

@[simp]
theorem optEMAGradEnergy_zero :
    optEMAGradEnergy stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma 0 = 0 := by
  rfl

@[simp]
theorem optEMAMNormSum_zero :
    optEMAMNormSum stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma 0 = 0 := by
  rfl

@[simp]
theorem optEMARho_zero :
    optEMARho stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma 0 = 1 := by
  rfl

@[simp]
theorem optEMAAlpha_zero :
    optEMAAlpha stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma 0 = 1 := by
  rfl

@[simp]
theorem optEMABeta_zero :
    optEMABeta stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma 0 = 1 := by
  rfl

@[simp]
theorem optEMAGamma_zero :
    optEMAGamma stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma 0 = 1 := by
  rfl

theorem optEMAX_succ (k : ℕ) :
    optEMAX stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) =
      optEMAX stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma k -
        (θ * optEMAGamma stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma k) •
          vecDiv (optEMAM stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma k)
            (scalarAddVec ε
              (vecSqrt (optEMAV stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma k))) := by
  rfl

@[simp]
theorem optEMAX_one :
    optEMAX stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma 1 = x₁ := by
  rw [optEMAX_succ, optEMAX_zero, optEMAM_zero, vecDiv_zero_left, smul_zero, sub_zero]

theorem optEMAG_succ (k : ℕ) :
    optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) =
      stochGrad (optEMAX stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1))
        (ξ (k + 1)) := by
  rfl

theorem optEMAGradEnergy_succ (k : ℕ) :
    optEMAGradEnergy stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) =
      optEMAGradEnergy stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma k +
        ‖optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)‖ ^ 2 := by
  rfl

theorem optEMARho_succ (k : ℕ) :
    optEMARho stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) =
      Real.sqrt ((1 + (τ / ((k + 1 : ℕ) : ℝ)) *
        optEMAGradEnergy stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)) /
        (1 + optEMAGradEnergy stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta
          chooseGamma (k + 1))) := by
  rfl

theorem optEMAAlpha_succ (k : ℕ) :
    optEMAAlpha stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) =
      chooseAlpha (k + 1)
        (optEMARho stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)) := by
  rfl

theorem optEMABeta_succ (k : ℕ) :
    optEMABeta stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) =
      chooseBeta (k + 1)
        (optEMARho stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)) := by
  rfl

theorem optEMAM_succ (k : ℕ) :
    optEMAM stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) =
      (1 - optEMAAlpha stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)) •
          optEMAM stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma k +
        optEMAAlpha stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) •
          optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) := by
  rfl

theorem optEMAV_succ (k : ℕ) :
    optEMAV stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) =
      (1 - optEMABeta stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)) •
          optEMAV stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma k +
        optEMABeta stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) •
          vecSq (optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)) := by
  rfl

theorem optEMAMNormSum_succ (k : ℕ) :
    optEMAMNormSum stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) =
      optEMAMNormSum stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma k +
        ‖optEMAM stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)‖ ^ 2 := by
  rfl

theorem optEMAGamma_succ (k : ℕ) :
    optEMAGamma stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) =
      chooseGamma
        (optEMAAlpha stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1))
        (optEMAMNormSum stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)) := by
  rfl

theorem optEMAGradEnergy_eq_gradEnergy (t : ℕ) :
    optEMAGradEnergy stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t =
      gradEnergy (optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma) t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [optEMAGradEnergy_succ, ih, gradEnergy_succ]

theorem optEMARho_eq_correctedRho (t : ℕ) :
    optEMARho stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t =
      correctedRho τ (optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma) t := by
  cases t with
  | zero => simp
  | succ k =>
    rw [optEMARho_succ, correctedRho_succ, optEMAGradEnergy_eq_gradEnergy]

theorem optEMAMNormSum_eq_sum (t : ℕ) :
    optEMAMNormSum stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t =
      ∑ j ∈ Finset.Icc 1 t,
        ‖optEMAM stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma j‖ ^ 2 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [optEMAMNormSum_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos k)]

theorem optEMAGradEnergy_nonneg (t : ℕ) :
    0 ≤ optEMAGradEnergy stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t := by
  rw [optEMAGradEnergy_eq_gradEnergy]
  exact gradEnergy_nonneg _ t

theorem optEMAMNormSum_nonneg (t : ℕ) :
    0 ≤ optEMAMNormSum stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t := by
  rw [optEMAMNormSum_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem optEMAV_coord_nonneg
    (hβ0 : ∀ k r, 0 ≤ r → r ≤ 1 → 0 ≤ chooseBeta (k + 1) r)
    (hβ1 : ∀ k r, 0 ≤ r → r ≤ 1 → chooseBeta (k + 1) r ≤ 1)
    {hτ0 : 0 ≤ τ} {hτ1 : τ ≤ 1} (t : ℕ) (i : Fin n) :
    0 ≤ optEMAV stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t i := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [optEMAV_succ]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecSq_apply]
    have hrho_eq :=
      optEMARho_eq_correctedRho stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)
    have hr0 :
        0 ≤ optEMARho stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) :=
      hrho_eq ▸ (correctedRho_pos hτ0 _ (k + 1)).le
    have hr1 : optEMARho stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) ≤ 1 := by
      rw [optEMARho_succ]
      refine Real.sqrt_le_one.mpr ?_
      have hG := optEMAGradEnergy_nonneg stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma
        (k + 1)
      have hdiv : τ / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hτ1.trans (by exact_mod_cast Nat.succ_pos k)
      exact div_le_one_of_le₀ (by nlinarith) (by linarith)
    have hβk0 :
        0 ≤ optEMABeta stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) := by
      rw [optEMABeta_succ]; exact hβ0 k _ hr0 hr1
    have hβk1 :
        optEMABeta stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) ≤ 1 := by
      rw [optEMABeta_succ]; exact hβ1 k _ hr0 hr1
    have h1 :
        0 ≤ (1 - optEMABeta stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)) *
          optEMAV stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma k i :=
      mul_nonneg (sub_nonneg.mpr hβk1) ih
    have h2 :
        0 ≤ optEMABeta stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) *
          optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) i ^ 2 :=
      mul_nonneg hβk0 (sq_nonneg _)
    linarith

end GenericTrajectory

section Variants

/-- OptEMA-M update rule for `γ_t = min (α_t) (√α_t / √(1 + M_t))`. -/
def optEMAMGammaRule (a M : ℝ) : ℝ :=
  min a (Real.sqrt a / Real.sqrt (1 + M))

@[simp]
theorem optEMAMGammaRule_def (a M : ℝ) :
    optEMAMGammaRule a M = min a (Real.sqrt a / Real.sqrt (1 + M)) := by
  rfl

/-- OptEMA-M parameter iterate `x_t` (`α_t = ρ_t`, `β_t = βFix`). -/
def optEMAMX (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  optEMAX stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t

/-- OptEMA-M momentum iterate `m_t`. -/
def optEMAMM (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  optEMAM stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t

/-- OptEMA-M second-moment iterate `v_t`. -/
def optEMAMV (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  optEMAV stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t

/-- OptEMA-M stochastic gradient `g_t`. -/
def optEMAMG (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  optEMAG stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t

/-- OptEMA-M adaptive first-moment coefficient `α_t = ρ_t`. -/
def optEMAMAlpha (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) : ℝ :=
  optEMAAlpha stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t

/-- OptEMA-M effective stepsize `γ_t`. -/
def optEMAMGamma (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) : ℝ :=
  optEMAGamma stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t

/-- OptEMA-M gradient energy `G_t = ∑_{i=1}^t ‖g_i‖^2`. -/
def optEMAMGradEnergy (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) : ℝ :=
  optEMAGradEnergy stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t

/-- OptEMA-M momentum energy `M_t = ∑_{j=1}^t ‖m_j‖^2`. -/
def optEMAMMNormSum (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) : ℝ :=
  optEMAMNormSum stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t

theorem optEMAMX_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    optEMAMX stochGrad x₁ ξ θ ε βFix τ t =
      optEMAX stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t := by
  rfl

theorem optEMAMM_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    optEMAMM stochGrad x₁ ξ θ ε βFix τ t =
      optEMAM stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t := by
  rfl

theorem optEMAMV_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    optEMAMV stochGrad x₁ ξ θ ε βFix τ t =
      optEMAV stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t := by
  rfl

theorem optEMAMG_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    optEMAMG stochGrad x₁ ξ θ ε βFix τ t =
      optEMAG stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t := by
  rfl

theorem optEMAMAlpha_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    optEMAMAlpha stochGrad x₁ ξ θ ε βFix τ t =
      optEMAAlpha stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t := by
  rfl

theorem optEMAMGamma_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    optEMAMGamma stochGrad x₁ ξ θ ε βFix τ t =
      optEMAGamma stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t := by
  rfl

theorem optEMAMGradEnergy_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    optEMAMGradEnergy stochGrad x₁ ξ θ ε βFix τ t =
      optEMAGradEnergy stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix)
        optEMAMGammaRule t := by
  rfl

theorem optEMAMMNormSum_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    optEMAMMNormSum stochGrad x₁ ξ θ ε βFix τ t =
      optEMAMNormSum stochGrad x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t := by
  rfl

/-- OptEMA-V update rule for `γ_t = 1 / √(1 + M_t)`. -/
def optEMAVGammaRule (_ M : ℝ) : ℝ :=
  1 / Real.sqrt (1 + M)

@[simp]
theorem optEMAVGammaRule_def (a M : ℝ) :
    optEMAVGammaRule a M = 1 / Real.sqrt (1 + M) := by
  rfl

/-- OptEMA-V parameter iterate `x_t` (`α_t = αSeq t`, `β_t = ρ_t`). -/
def optEMAVX (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  optEMAX stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t

/-- OptEMA-V momentum iterate `m_t`. -/
def optEMAVM (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  optEMAM stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t

/-- OptEMA-V second-moment iterate `v_t`. -/
def optEMAVV (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  optEMAV stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t

/-- OptEMA-V stochastic gradient `g_t`. -/
def optEMAVG (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  optEMAG stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t

/-- OptEMA-V adaptive second-moment coefficient `β_t = ρ_t`. -/
def optEMAVBeta (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) : ℝ :=
  optEMABeta stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t

/-- OptEMA-V effective stepsize `γ_t = (1 + M_t)^{-1/2}`. -/
def optEMAVGamma (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) : ℝ :=
  optEMAGamma stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t

/-- OptEMA-V gradient energy `G_t = ∑_{i=1}^t ‖g_i‖^2`. -/
def optEMAVGradEnergy (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) : ℝ :=
  optEMAGradEnergy stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t

/-- OptEMA-V momentum energy `M_t = ∑_{j=1}^t ‖m_j‖^2`. -/
def optEMAVMNormSum (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) : ℝ :=
  optEMAMNormSum stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t

theorem optEMAVX_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    optEMAVX stochGrad x₁ ξ θ ε αSeq τ t =
      optEMAX stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t := by
  rfl

theorem optEMAVM_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    optEMAVM stochGrad x₁ ξ θ ε αSeq τ t =
      optEMAM stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t := by
  rfl

theorem optEMAVV_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    optEMAVV stochGrad x₁ ξ θ ε αSeq τ t =
      optEMAV stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t := by
  rfl

theorem optEMAVG_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    optEMAVG stochGrad x₁ ξ θ ε αSeq τ t =
      optEMAG stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t := by
  rfl

theorem optEMAVBeta_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    optEMAVBeta stochGrad x₁ ξ θ ε αSeq τ t =
      optEMABeta stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t := by
  rfl

theorem optEMAVGamma_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ t =
      optEMAGamma stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t := by
  rfl

theorem optEMAVGradEnergy_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    optEMAVGradEnergy stochGrad x₁ ξ θ ε αSeq τ t =
      optEMAGradEnergy stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r)
        optEMAVGammaRule t := by
  rfl

theorem optEMAVMNormSum_eq (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    optEMAVMNormSum stochGrad x₁ ξ θ ε αSeq τ t =
      optEMAMNormSum stochGrad x₁ ξ θ ε τ (fun k _ ↦ αSeq k) (fun _ r ↦ r) optEMAVGammaRule t := by
  rfl

end Variants

end OptEMARecurrence

end Papers.arxiv_2603_09923
