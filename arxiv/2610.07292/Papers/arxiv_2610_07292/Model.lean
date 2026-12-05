module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyotishka Ray Choudhury, Kabir Aladin
   Verchand, Richard J. Samworth, Ashwin Pananjady, "Assumption-lean logistic regression with
   missing covariates", arXiv:2610.07292 (v1), https://arxiv.org/abs/2610.07292. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Distributions.Bernoulli.Measurability

/-!
# Logistic Model, Covariate Class, and MCAR Observation Channel

Core statistical carriers for assumption-lean logistic regression with missing-completely-at-random
(MCAR) covariates (`arXiv:2610.07292v1`, Section 2):

- Binary response encoding `respSign` paired with `Real.sigmoid` / `unitInterval.sigmoid`.
- Assumption-lean covariate distribution class $\mathcal{P}_\mu$ (`IsCovariateLaw`) on
  `EuclideanSpace ℝ (Fin d)` built on `ProbabilityTheory.secondMomentMatrix P_X id`, quadratic-form
  characterization (`isCovariateLaw_iff_forall_inner_sq`), the dimension-curvature bound
  $d \mu \le \mathrm{tr}(\mathbb{E}[X X^\top]) = \mathbb{E}\|X\|_2^2 \le 1$
  (`dim_mul_mu_le_one`), and non-vacuity witness on the standard basis
  (`exists_isCovariateLaw_of_dim_mul_mu_le_one`).
- Well-specified logistic regression channel (`logisticKernel`, `completeLaw`,
  `IsWellSpecifiedLogistic`) and coordinate-wise MCAR observed-data law (`mcarMaskMeasure`,
  `maskVec`, `toObservation`, `observedLawOfComplete`, `observedLaw`, `iidObservedLaw`).

## Main declarations

- `Papers.arxiv_2610_07292.respSign`, `Papers.arxiv_2610_07292.IsCovariateLaw`
- `Papers.arxiv_2610_07292.dim_mul_mu_le_one`,
  `Papers.arxiv_2610_07292.exists_isCovariateLaw_of_dim_mul_mu_le_one`
- `Papers.arxiv_2610_07292.logisticKernel`, `Papers.arxiv_2610_07292.completeLaw`,
  `Papers.arxiv_2610_07292.IsWellSpecifiedLogistic`
- `Papers.arxiv_2610_07292.mcarMaskMeasure`, `Papers.arxiv_2610_07292.maskVec`,
  `Papers.arxiv_2610_07292.observedLaw`, `Papers.arxiv_2610_07292.iidObservedLaw`

## Source correspondence

- `main.tex` (`arXiv:2610.07292v1`), Section 2:
  - , , :
    `IsCovariateLaw`, `dim_mul_mu_le_one`, `logisticKernel`, `completeLaw`,
    `IsWellSpecifiedLogistic`.
  - : `mcarMaskMeasure`, `maskVec`, `toObservation`,
    `observedLawOfComplete`, `observedLaw`, `iidObservedLaw`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix

/-! ### Binary response encoding and hyperbolic sigmoid helper -/

/-- Binary response sign encoding `Bool → {-1, +1} ⊂ ℝ`, sending `true ↦ 1` and `false ↦ -1`. -/
def respSign (y : Bool) : ℝ := if y then 1 else -1

lemma respSign_def (y : Bool) : respSign y = if y then 1 else -1 := rfl

@[simp, grind =] lemma respSign_true : respSign true = 1 := rfl

@[simp, grind =] lemma respSign_false : respSign false = -1 := rfl

@[simp, grind =] lemma respSign_not (y : Bool) : respSign (!y) = -respSign y := by
  cases y <;> simp [respSign]

@[simp, grind =] lemma respSign_sq (y : Bool) : respSign y ^ 2 = 1 := by
  cases y <;> norm_num [respSign]

@[simp, grind =] lemma respSign_mul_self (y : Bool) : respSign y * respSign y = 1 := by
  cases y <;> norm_num [respSign]

@[simp, grind =] lemma abs_respSign (y : Bool) : |respSign y| = 1 := by
  cases y <;> norm_num [respSign]

private lemma sigmoid_eq_exp_div_two_mul_cosh (t : ℝ) :
    Real.sigmoid t = Real.exp (t / 2) / (2 * Real.cosh (t / 2)) := by
  rw [Real.sigmoid_def, one_div (1 + Real.exp (-t)) |>.symm, Real.cosh_eq]
  have hpos1 : 0 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
  have hpos2 : 0 < Real.exp (t / 2) + Real.exp (-(t / 2)) := by
    linarith [Real.exp_pos (t / 2), Real.exp_pos (-(t / 2))]
  have hmul : Real.exp (t / 2) * (1 + Real.exp (-t)) =
      Real.exp (t / 2) + Real.exp (-(t / 2)) := by
    rw [mul_add, mul_one, ← Real.exp_add, show t / 2 + -t = -(t / 2) by ring]
  rw [show 2 * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) =
      Real.exp (t / 2) + Real.exp (-(t / 2)) by ring]
  rw [div_eq_div_iff hpos1.ne' hpos2.ne', one_mul, hmul.symm, mul_comm]

/-! ### Covariate law class $\mathcal{P}_\mu$ and dimension-curvature relation -/

/-- Assumption-lean covariate distribution class $\mathcal{P}_\mu$:
probability laws on `EuclideanSpace ℝ (Fin d)` supported a.s. on the unit Euclidean ball with
$\mathbb{E}[X X^\top] \succeq \mu I_d$. -/
structure IsCovariateLaw {d : ℕ} (μ : ℝ) (P_X : Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- `P_X` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
  isProb : IsProbabilityMeasure P_X
  /-- Covariates satisfy $\|X\|_2 \le 1$ almost surely. -/
  norm_le_one : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1
  /-- Second-moment curvature lower bound $\mathbb{E}[X X^\top] - \mu I_d \succeq 0$. -/
  secondMoment_ge :
    (secondMomentMatrix P_X id - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef

private lemma abs_coord_le_one_ae {d : ℕ} {P_X : Measure (EuclideanSpace ℝ (Fin d))}
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (j : Fin d) : ∀ᵐ x ∂P_X, |x j| ≤ 1 := by
  filter_upwards [hnorm] with x hx
  exact (Real.norm_eq_abs (x j) ▸ PiLp.norm_apply_le x j).trans hx

private lemma integrable_coord_mul {d : ℕ} {P_X : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P_X] (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (j k : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x j * x k) P_X := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [abs_coord_le_one_ae hnorm j, abs_coord_le_one_ae hnorm k] with x hxj hxk
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [abs_nonneg (x j), abs_nonneg (x k)]

private lemma integrable_norm_sq {d : ℕ} {P_X : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P_X] (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) P_X := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hnorm] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg ‖x‖)]
  nlinarith [norm_nonneg x]

private lemma memLp_two_id_of_norm_le_one {d : ℕ} {P_X : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P_X] (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 P_X :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr (integrable_norm_sq hnorm)

/-- Every $P_X \in \mathcal{P}_\mu$ has square-integrable identity random vector
`MemLp id 2 P_X`. -/
lemma IsCovariateLaw.memLp_two {d : ℕ} {μ : ℝ} {P_X : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsCovariateLaw μ P_X) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 P_X := by
  let _ := hP.isProb
  exact memLp_two_id_of_norm_le_one hP.norm_le_one

/-- Every $P_X \in \mathcal{P}_\mu$ has integrable coordinate second moments `x ↦ x j ^ 2`. -/
lemma IsCovariateLaw.integrable_coord_sq {d : ℕ} {μ : ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsCovariateLaw μ P_X) (j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x j ^ 2) P_X := by
  let _ := hP.isProb
  simpa only [sq] using integrable_coord_mul hP.norm_le_one j j

private lemma dotProduct_secondMomentMatrix_id_eq {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (v : EuclideanSpace ℝ (Fin d)) :
    (WithLp.ofLp v) ⬝ᵥ (secondMomentMatrix P_X id *ᵥ WithLp.ofLp v) =
      ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂P_X := by
  rw [ProbabilityTheory.dotProduct_secondMomentMatrix_mulVec (memLp_two_id_of_norm_le_one hnorm)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [id_eq]
  congr 1

/-- Quadratic-form equivalence for `IsCovariateLaw`: under `IsProbabilityMeasure P_X` and
`‖x‖ ≤ 1` a.s., `IsCovariateLaw μ P_X` holds iff `μ * ‖v‖ ^ 2 ≤ ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂P_X` for all
`v : EuclideanSpace ℝ (Fin d)`. -/
theorem isCovariateLaw_iff_forall_inner_sq {d : ℕ} {μ : ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [hprob : IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) :
    IsCovariateLaw μ P_X ↔
      ∀ v : EuclideanSpace ℝ (Fin d), μ * ‖v‖ ^ 2 ≤ ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂P_X := by
  have hsymm : (secondMomentMatrix P_X id - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
    ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, secondMomentMatrix_apply, id_eq, mul_comm, eq_comm]
  constructor
  · intro hcov v
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hcov.secondMoment_ge).2
      (WithLp.ofLp v)
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.dotProduct_ofLp_self] at hpsd
    rw [dotProduct_secondMomentMatrix_id_eq hnorm v] at hpsd
    linarith
  · intro hquad
    refine ⟨hprob, hnorm, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun w ↦ ?_⟩⟩
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
    have hv := hquad v
    have hdot : w ⬝ᵥ (secondMomentMatrix P_X id *ᵥ w) = ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂P_X :=
      dotProduct_secondMomentMatrix_id_eq hnorm v
    have hnormv : w ⬝ᵥ w = ‖v‖ ^ 2 := EuclideanSpace.dotProduct_ofLp_self v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hnormv, hdot]
    linarith

/-- Quadratic-form criterion for `IsCovariateLaw` directly in terms of
`ProbabilityTheory.secondMomentMatrix P_X id`. -/
theorem isCovariateLaw_of_forall_dotProduct_secondMomentMatrix {d : ℕ} {μ : ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1)
    (hquad : ∀ v : EuclideanSpace ℝ (Fin d),
      μ * ‖v‖ ^ 2 ≤ WithLp.ofLp v ⬝ᵥ (secondMomentMatrix P_X id *ᵥ WithLp.ofLp v)) :
    IsCovariateLaw μ P_X :=
  (isCovariateLaw_iff_forall_inner_sq hnorm).mpr fun v ↦
    (hquad v).trans_eq (dotProduct_secondMomentMatrix_id_eq hnorm v)

/-- Each coordinate second moment satisfies $\mathbb{E}[X_j^2] \ge \mu$ for $P_X \in
\mathcal{P}_\mu$. -/
lemma IsCovariateLaw.mu_le_coord_sq {d : ℕ} {μ : ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsCovariateLaw μ P_X) (j : Fin d) :
    μ ≤ ∫ x, x j ^ 2 ∂P_X := by
  let _ := hP.isProb
  have hv := (isCovariateLaw_iff_forall_inner_sq hP.norm_le_one).mp hP
    (EuclideanSpace.single j 1)
  have hnorm1 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
  rw [hnorm1, one_pow, mul_one] at hv
  refine hv.trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only
  rw [EuclideanSpace.inner_single_right]
  simp

/-- Dimension-curvature relation: for every
$P_X \in \mathcal{P}_\mu$ in dimension $d$,
$d \cdot \mu \le \mathrm{tr}(\mathbb{E}[X X^\top]) = \mathbb{E}\|X\|_2^2 \le 1$. -/
theorem dim_mul_mu_le_one {d : ℕ} {μ : ℝ} {P_X : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsCovariateLaw μ P_X) :
    (d : ℝ) * μ ≤ (secondMomentMatrix P_X id).trace ∧
      (secondMomentMatrix P_X id).trace = ∫ x, ‖x‖ ^ 2 ∂P_X ∧
      (∫ x, ‖x‖ ^ 2 ∂P_X) ≤ 1 := by
  let _ := hP.isProb
  have htr : (secondMomentMatrix P_X id).trace = ∫ x, ‖x‖ ^ 2 ∂P_X := by
    simp only [Matrix.trace, Matrix.diag, secondMomentMatrix_apply, id_eq, ← sq]
    rw [← integral_finsetSum _ fun j _ ↦ hP.integrable_coord_sq j]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [EuclideanSpace.real_norm_sq_eq]
  refine ⟨?_, htr, ?_⟩
  · calc (d : ℝ) * μ = ∑ _j : Fin d, μ := by simp
      _ ≤ ∑ j : Fin d, ∫ x, x j ^ 2 ∂P_X := Finset.sum_le_sum fun j _ ↦ hP.mu_le_coord_sq j
      _ = (secondMomentMatrix P_X id).trace := by
          simp [Matrix.trace, Matrix.diag, secondMomentMatrix_apply, sq]
  · calc (∫ x, ‖x‖ ^ 2 ∂P_X) ≤ ∫ _x, (1 : ℝ) ∂P_X := by
          refine integral_mono_ae (integrable_norm_sq hP.norm_le_one) (integrable_const 1) ?_
          filter_upwards [hP.norm_le_one] with x hx
          nlinarith [norm_nonneg x]
      _ = 1 := by simp

/-! ### Well-specified logistic model and MCAR observed-data law -/

/-- Markov kernel of the well-specified logistic regression response model
$\mathbb{P}(Y = 1 \mid X = x) = \sigma(\langle x, \theta^\star \rangle)$. -/
noncomputable def logisticKernel {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) :
    Kernel (EuclideanSpace ℝ (Fin d)) Bool where
  toFun x := bernoulliMeasure true false (unitInterval.sigmoid ⟪x, θStar⟫_ℝ)
  measurable' := by
    exact Measurable.bernoulliMeasure measurable_const measurable_const
      (unitInterval.continuous_sigmoid.comp (continuous_id.inner continuous_const)).measurable

instance instIsMarkovKernelLogisticKernel {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (logisticKernel θStar) :=
  ⟨fun x ↦ by dsimp [logisticKernel]; infer_instance⟩

lemma logisticKernel_apply {d : ℕ} (θStar x : EuclideanSpace ℝ (Fin d)) :
    logisticKernel θStar x =
      bernoulliMeasure true false (unitInterval.sigmoid ⟪x, θStar⟫_ℝ) :=
  rfl

/-- Exact conditional PMF of `logisticKernel`: for both `y = true` (`+1`) and `y = false` (`-1`),
$\mathbb{P}(Y = y \mid X = x) = \sigma(y \langle x, \theta^\star \rangle)$. -/
lemma logisticKernel_real_singleton {d : ℕ} (θStar x : EuclideanSpace ℝ (Fin d)) (y : Bool) :
    (logisticKernel θStar x).real {y} = Real.sigmoid (respSign y * ⟪x, θStar⟫_ℝ) := by
  rw [logisticKernel_apply]
  cases y
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) rfl]
    change 1 - Real.sigmoid ⟪x, θStar⟫_ℝ = _
    simp [respSign, Real.sigmoid_neg]
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by simp)]
    change Real.sigmoid ⟪x, θStar⟫_ℝ = _
    simp [respSign]

/-- Symmetric hyperbolic conditional PMF of `logisticKernel`:
$\mathbb{P}(Y = y \mid X = x) =
\frac{\exp(y \langle x, \theta^\star \rangle / 2)}{2 \cosh(\langle x, \theta^\star \rangle / 2)}$.
-/
lemma logisticKernel_real_singleton_eq_exp_div_two_mul_cosh {d : ℕ}
    (θStar x : EuclideanSpace ℝ (Fin d)) (y : Bool) :
    (logisticKernel θStar x).real {y} =
      Real.exp (respSign y * ⟪x, θStar⟫_ℝ / 2) / (2 * Real.cosh (⟪x, θStar⟫_ℝ / 2)) := by
  rw [logisticKernel_real_singleton, sigmoid_eq_exp_div_two_mul_cosh]
  congr 2
  cases y <;> simp [respSign, neg_div, Real.cosh_neg]

/-- Complete-data joint distribution $P = P_X \otimes P_{Y \mid X}$ of `(X, Y)` on
`EuclideanSpace ℝ (Fin d) × Bool`. -/
noncomputable def completeLaw {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (θStar : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d) × Bool) :=
  P_X ⊗ₘ logisticKernel θStar

lemma completeLaw_def {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (θStar : EuclideanSpace ℝ (Fin d)) :
    completeLaw P_X θStar = P_X ⊗ₘ logisticKernel θStar := rfl

instance instIsProbabilityMeasureCompleteLaw {d : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    (θStar : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (completeLaw P_X θStar) := by
  rw [completeLaw_def]; infer_instance

/-- Predicate stating that a complete-data law `P` on `EuclideanSpace ℝ (Fin d) × Bool` is a
well-specified logistic regression model with true parameter `θStar`. -/
def IsWellSpecifiedLogistic {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d) × Bool)) : Prop :=
  IsProbabilityMeasure P ∧ P = completeLaw P.fst θStar

lemma isWellSpecifiedLogistic_def {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d) × Bool)) :
    IsWellSpecifiedLogistic θStar P = (IsProbabilityMeasure P ∧ P = completeLaw P.fst θStar) :=
  rfl

@[simp] lemma isWellSpecifiedLogistic_completeLaw {d : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    (θStar : EuclideanSpace ℝ (Fin d)) :
    IsWellSpecifiedLogistic θStar (completeLaw P_X θStar) := by
  refine ⟨inferInstance, ?_⟩
  rw [completeLaw_def, Measure.fst_compProd, ← completeLaw_def]

/-- Coordinate-wise independent MCAR mask distribution $\bigotimes_{j=1}^d \mathrm{Ber}(q_j)$ on
`Fin d → Bool` (clamping `q j` to `[0, 1]` outside the unit interval). -/
noncomputable def mcarMaskMeasure {d : ℕ} (q : Fin d → ℝ) : Measure (Fin d → Bool) :=
  Measure.pi fun j : Fin d ↦ bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q j))

lemma mcarMaskMeasure_def {d : ℕ} (q : Fin d → ℝ) :
    mcarMaskMeasure q =
      Measure.pi fun j : Fin d ↦
        bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q j)) := rfl

instance instIsProbabilityMeasureMcarMask {d : ℕ} (q : Fin d → ℝ) :
    IsProbabilityMeasure (mcarMaskMeasure q) := by
  rw [mcarMaskMeasure_def]; infer_instance

/-- Hadamard masking map $Z = M \odot X$ sending `(m, x)` to the zero-imputed covariate vector with
$j$-th entry `x j` when `m j = true` and `0` when `m j = false`. -/
noncomputable def maskVec {d : ℕ} (m : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ if m j then x j else 0

@[simp, grind =] lemma maskVec_apply {d : ℕ} (m : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    maskVec m x j = if m j then x j else 0 := rfl

lemma norm_maskVec_le {d : ℕ} (m : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    ‖maskVec m x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hm : m j <;> simp [hm, sq_nonneg]

@[fun_prop] lemma measurable_maskVec {d : ℕ} :
    Measurable fun p : (Fin d → Bool) × EuclideanSpace ℝ (Fin d) ↦ maskVec p.1 p.2 := by
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp ?_
  rw [measurable_pi_iff]
  intro j
  have hmj : MeasurableSet {p : (Fin d → Bool) × EuclideanSpace ℝ (Fin d) | p.1 j = true} :=
    measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst) measurable_const
  have hxj : Measurable fun p : (Fin d → Bool) × EuclideanSpace ℝ (Fin d) ↦ p.2 j :=
    ((measurable_pi_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable).comp
      measurable_snd
  exact Measurable.ite hmj hxj measurable_const

/-- Observation map sending complete data `((x, y), m)` to the observed triple `(y, m, m ⊙ x)`. -/
noncomputable def toObservation {d : ℕ}
    (p : (EuclideanSpace ℝ (Fin d) × Bool) × (Fin d → Bool)) :
    Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d) :=
  (p.1.2, p.2, maskVec p.2 p.1.1)

lemma toObservation_def {d : ℕ}
    (p : (EuclideanSpace ℝ (Fin d) × Bool) × (Fin d → Bool)) :
    toObservation p = (p.1.2, p.2, maskVec p.2 p.1.1) := rfl

@[fun_prop] lemma measurable_toObservation {d : ℕ} :
    Measurable (toObservation (d := d)) :=
  (measurable_snd.comp measurable_fst).prodMk
    (measurable_snd.prodMk (measurable_maskVec.comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))

/-- Observed-data law $\mathsf{Law}(Y, M, Z)$ induced by any complete-data distribution `P` on
`EuclideanSpace ℝ (Fin d) × Bool` and independent MCAR observation probabilities `q`. -/
noncomputable def observedLawOfComplete {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × Bool)) (q : Fin d → ℝ) :
    Measure (Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) :=
  (P.prod (mcarMaskMeasure q)).map toObservation

lemma observedLawOfComplete_def {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × Bool)) (q : Fin d → ℝ) :
    observedLawOfComplete P q = (P.prod (mcarMaskMeasure q)).map toObservation := rfl

instance instIsProbabilityMeasureObservedLawOfComplete {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × Bool)) [IsProbabilityMeasure P] (q : Fin d → ℝ) :
    IsProbabilityMeasure (observedLawOfComplete P q) :=
  (Measure.isProbabilityMeasure_map_iff measurable_toObservation.aemeasurable).mpr inferInstance

/-- Observed-data law $P^{(\theta^\star)} = \mathsf{Law}(Y, M, Z)$ under covariate law `P_X`, true
logistic parameter `θStar`, and MCAR observation probability vector `q`. -/
noncomputable def observedLaw {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (θStar : EuclideanSpace ℝ (Fin d)) (q : Fin d → ℝ) :
    Measure (Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) :=
  observedLawOfComplete (completeLaw P_X θStar) q

lemma observedLaw_def {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (θStar : EuclideanSpace ℝ (Fin d)) (q : Fin d → ℝ) :
    observedLaw P_X θStar q = observedLawOfComplete (completeLaw P_X θStar) q := rfl

instance instIsProbabilityMeasureObservedLaw {d : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    (θStar : EuclideanSpace ℝ (Fin d)) (q : Fin d → ℝ) :
    IsProbabilityMeasure (observedLaw P_X θStar q) := by
  rw [observedLaw_def]; infer_instance

/-- $n$-sample i.i.d. observed-data distribution $(P^{(\theta^\star)})^{\otimes n}$ on
`Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def iidObservedLaw {d : ℕ} (n : ℕ)
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) (θStar : EuclideanSpace ℝ (Fin d))
    (q : Fin d → ℝ) :
    Measure (Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦ observedLaw P_X θStar q

lemma iidObservedLaw_def {d : ℕ} (n : ℕ)
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) (θStar : EuclideanSpace ℝ (Fin d))
    (q : Fin d → ℝ) :
    iidObservedLaw n P_X θStar q = Measure.pi fun _ : Fin n ↦ observedLaw P_X θStar q := rfl

instance instIsProbabilityMeasureIidObservedLaw {d : ℕ} (n : ℕ)
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    (θStar : EuclideanSpace ℝ (Fin d)) (q : Fin d → ℝ) :
    IsProbabilityMeasure (iidObservedLaw n P_X θStar q) := by
  unfold iidObservedLaw; infer_instance

/-! ### Non-vacuity witness for `IsCovariateLaw` -/

/-- Uniform standard-basis distribution on `EuclideanSpace ℝ (Fin d)`: whenever `1 ≤ d` and
`d * μ ≤ 1`, `IsCovariateLaw μ` is inhabited on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_isCovariateLaw_of_dim_mul_mu_le_one {d : ℕ} (hd : 1 ≤ d) {μ : ℝ}
    (hμ : (d : ℝ) * μ ≤ 1) :
    ∃ P_X : Measure (EuclideanSpace ℝ (Fin d)), IsCovariateLaw μ P_X := by
  let unif : Measure (Fin d) :=
    Measure.sum fun j : Fin d ↦ ((d : ℝ≥0∞)⁻¹) • Measure.dirac j
  have hd_pos : 0 < d := hd
  have hd_ne : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hunif_prob : IsProbabilityMeasure unif := by
    refine ⟨?_⟩
    rw [Measure.sum_apply_of_countable]
    simp only [tsum_fintype, smul_apply, Measure.dirac_apply' _ .univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hd_ne (ENNReal.natCast_ne_top d)
  let emb : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  have hemb_meas : Measurable emb := Measurable.of_discrete
  let P_X : Measure (EuclideanSpace ℝ (Fin d)) := unif.map emb
  have _ : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff hemb_meas.aemeasurable).mpr hunif_prob
  have hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1 := by
    rw [ae_map_iff hemb_meas.aemeasurable
      (measurableSet_le continuous_norm.measurable measurable_const)]
    exact ae_of_all _ fun j ↦ by simp [emb]
  refine ⟨P_X, (isCovariateLaw_iff_forall_inner_sq hnorm).mpr fun v ↦ ?_⟩
  rw [integral_map hemb_meas.aemeasurable (by fun_prop)]
  have hint_unif : ∫ j, ⟪emb j, v⟫_ℝ ^ 2 ∂unif = (1 / (d : ℝ)) * ‖v‖ ^ 2 := by
    rw [integral_fintype Integrable.of_finite]
    have hsing : ∀ j : Fin d, unif.real {j} = 1 / (d : ℝ) := fun j ↦ by
      rw [measureReal_def, Measure.sum_apply_of_countable]
      simp only [tsum_fintype, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton j), smul_eq_mul]
      rw [Finset.sum_eq_single j
        (fun k _ hkj ↦ by
          rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hkj), mul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp [ENNReal.toReal_inv, one_div]
    simp_rw [smul_eq_mul, hsing, ← Finset.mul_sum]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [emb]
    rw [real_inner_comm, EuclideanSpace.inner_single_right]
    simp
  rw [hint_unif]
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hmu_le : μ ≤ 1 / (d : ℝ) := (le_div_iff₀' hd_real_pos).mpr hμ
  exact mul_le_mul_of_nonneg_right hmu_le (sq_nonneg ‖v‖)

end Papers.arxiv_2610_07292
