module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar, "Wasserstein
   Distributionally Robust Risk-Sensitive Estimation via Conditional Value-at-Risk",
   arXiv:2604.18546 (v2), https://arxiv.org/abs/2604.18546. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Problem Formulation: Wasserstein Distributionally Robust Risk-Sensitive Estimation

Formalization of Section `\label{sec:formulation}` of Feras Al Taha and Eilyan Bitar,
*Wasserstein Distributionally Robust Risk-Sensitive Estimation via Conditional Value-at-Risk*
(`arXiv:2604.18546v2`):

1. **Euclidean joint signal-observation space and second-moment probability measures**:
   concatenation and projections between `EuclideanSpace ℝ (Fin n)`,
   `EuclideanSpace ℝ (Fin m)`, and `EuclideanSpace ℝ (Fin (n + m))`, together with the collection
   `IsFiniteSecondMomentProb` of Borel probability measures with finite second moments.
2. **Type-2 Wasserstein distance and ambiguity ball**: `wasserstein2DistSq`, `wasserstein2Dist`,
   and the ambiguity set `wasserstein2Ball P₀ r = {P | IsFiniteSecondMomentProb P ∧ W₂(P, P₀) ≤ r}`,
   including convexity, second-moment bounds across the ball, and zero-radius singleton collapse.
3. **Affine estimators and squared error loss**: `AffineEstimator n m` (`ψ(y) = A y + b`) and
   `squaredErrorLoss ψ z = ‖x - ψ(y)‖ ^ 2`.
4. **Conditional Value-at-Risk (CVaR) and worst-case risk-sensitive estimation**: `cvar P α ℓ` for
   `α ∈ (0, 1]`, its bridge to `ProbabilityTheory.rvExpectedShortfall` on `(0, 1)` and expectation
   at `α = 1`, `worstCaseCVaR`, and the minimax estimation problem `drRiskSensitiveEstOpt`.

## Main declarations

- `Papers.«arxiv-2604.18546».concatVec`, `Papers.«arxiv-2604.18546».fstVec`,
  `Papers.«arxiv-2604.18546».sndVec`, `Papers.«arxiv-2604.18546».norm_concatVec_sq`.
- `Papers.«arxiv-2604.18546».IsFiniteSecondMomentProb`,
  `Papers.«arxiv-2604.18546».IsFiniteSecondMomentProb.integrable_norm_sq`.
- `Papers.«arxiv-2604.18546».wasserstein2DistSq`, `Papers.«arxiv-2604.18546».wasserstein2Dist`,
  `Papers.«arxiv-2604.18546».wasserstein2Ball`,
  `Papers.«arxiv-2604.18546».wasserstein2Ball_zero_eq_singleton`,
  `Papers.«arxiv-2604.18546».convex_wasserstein2Ball`,
  `Papers.«arxiv-2604.18546».integral_norm_sq_le_of_mem_wasserstein2Ball`.
- `Papers.«arxiv-2604.18546».AffineEstimator`, `Papers.«arxiv-2604.18546».AffineEstimator.eval`,
  `Papers.«arxiv-2604.18546».squaredErrorLoss`.
- `Papers.«arxiv-2604.18546».cvar`, `Papers.«arxiv-2604.18546».cvar_eq_rvExpectedShortfall`,
  `Papers.«arxiv-2604.18546».cvar_one_eq_integral`, `Papers.«arxiv-2604.18546».cvar_add_const`,
  `Papers.«arxiv-2604.18546».worstCaseCVaR`, `Papers.«arxiv-2604.18546».drRiskSensitiveEstOpt`.

## Source correspondence

Source file: `Formulation.tex` (`\label{sec:formulation}`):

- Notation (`Formulation.tex:1-9`): `IsFiniteSecondMomentProb`, `concatVec`, `fstVec`, `sndVec`.
- Definition 1 (`Formulation.tex:16-22`): `wasserstein2DistSq`, `wasserstein2Dist`.
- Equation `\eqref{eq:amb_set}` (`Formulation.tex:25-27`): `wasserstein2Ball`,
  `wasserstein2Ball_zero_eq_singleton`.
- Equations (2)-(3) (`Formulation.tex:31-38`): `AffineEstimator`, `AffineEstimator.eval`,
  `squaredErrorLoss`.
- Definition 2 (`Formulation.tex:42-46`): `cvar`, `cvar_eq_rvExpectedShortfall`,
  `cvar_one_eq_integral`.
- Equation `\eqref{eq:drrae}` (`Formulation.tex:49-51`): `worstCaseCVaR`, `drRiskSensitiveEstOpt`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2604_18546

/-! ### 1. Joint signal-observation vectors in Euclidean space -/

section VectorSplitting

/-- Concatenation `(x, y) ∈ ℝ^{n + m}` of a target vector `x ∈ ℝ^n` and an observation vector
`y ∈ ℝ^m` in `EuclideanSpace ℝ (Fin (n + m))`. -/
def concatVec {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (n + m)) :=
  WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp ∘ finSumFinEquiv.symm)

/-- Target-coordinate projection `z ↦ x ∈ ℝ^n` of a joint vector `z ∈ ℝ^{n + m}`. -/
def fstVec {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (finSumFinEquiv (Sum.inl i)))

/-- Observation-coordinate projection `z ↦ y ∈ ℝ^m` of a joint vector `z ∈ ℝ^{n + m}`. -/
def sndVec {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m ↦ z.ofLp (finSumFinEquiv (Sum.inr j)))

/-- Definitional unfolding of `concatVec`. -/
theorem concatVec_def {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    concatVec x y = WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp ∘ finSumFinEquiv.symm) :=
  rfl

/-- Definitional unfolding of `fstVec`. -/
theorem fstVec_def {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) :
    fstVec z = WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (finSumFinEquiv (Sum.inl i))) :=
  rfl

/-- Definitional unfolding of `sndVec`. -/
theorem sndVec_def {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) :
    sndVec z = WithLp.toLp 2 (fun j : Fin m ↦ z.ofLp (finSumFinEquiv (Sum.inr j))) :=
  rfl

@[simp, grind =]
theorem fstVec_concatVec {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    fstVec (concatVec x y) = x := by
  ext i
  simp [fstVec, concatVec]

@[simp, grind =]
theorem sndVec_concatVec {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    sndVec (concatVec x y) = y := by
  ext j
  simp [sndVec, concatVec]

@[simp, grind =]
theorem concatVec_fstVec_sndVec {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) :
    concatVec (fstVec z) (sndVec z) = z := by
  ext k
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
  cases u <;> simp [concatVec, fstVec, sndVec]

/-- Pythagorean identity `‖concatVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
@[simp, grind =]
theorem norm_concatVec_sq {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ‖concatVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp [concatVec, Fintype.sum_sum_type]

/-- `fstVec` is continuous. -/
@[fun_prop]
theorem continuous_fstVec {n m : ℕ} :
    Continuous (fstVec : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) := by
  unfold fstVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)

/-- `sndVec` is continuous. -/
@[fun_prop]
theorem continuous_sndVec {n m : ℕ} :
    Continuous (sndVec : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin m)) := by
  unfold sndVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)

/-- `concatVec` is jointly continuous. -/
@[fun_prop]
theorem continuous_concatVec {n m : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      concatVec p.1 p.2) := by
  unfold concatVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
  cases u with
  | inl i =>
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  | inr j =>
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

/-- `concatVec` is jointly Borel measurable. -/
@[fun_prop]
theorem measurable_concatVec {n m : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      concatVec p.1 p.2) :=
  continuous_concatVec.measurable

end VectorSplitting

/-! ### 2. Borel probability measures with finite second moments and type-2 Wasserstein ball -/

section WassersteinBall

/-- The collection `ℳ(ℝ^d)` of Borel probability measures on `EuclideanSpace ℝ (Fin d)` with
finite second moments. -/
def IsFiniteSecondMomentProb {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P

/-- Definitional unfolding of `IsFiniteSecondMomentProb`. -/
theorem isFiniteSecondMomentProb_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) :
    IsFiniteSecondMomentProb P = (IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P) :=
  rfl

/-- Characterization of `IsFiniteSecondMomentProb`. -/
@[simp, grind =]
theorem isFiniteSecondMomentProb_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} :
    IsFiniteSecondMomentProb P ↔ IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P :=
  Iff.rfl

/-- A measure in `IsFiniteSecondMomentProb` is a probability measure. -/
theorem IsFiniteSecondMomentProb.isProbabilityMeasure {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsFiniteSecondMomentProb P) :
    IsProbabilityMeasure P :=
  hP.1

/-- A measure in `IsFiniteSecondMomentProb` has finite second moment. -/
theorem IsFiniteSecondMomentProb.hasFiniteMoment_two {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsFiniteSecondMomentProb P) :
    TauCeti.HasFiniteMoment 2 P :=
  hP.2

/-- A measure in `IsFiniteSecondMomentProb` has `z ↦ ‖z‖ ^ 2` Bochner-integrable. -/
theorem IsFiniteSecondMomentProb.integrable_norm_sq {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsFiniteSecondMomentProb P) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) P := by
  have : IsProbabilityMeasure P := hP.1
  exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 hP.2.memLp_id

/-- A measure in `IsFiniteSecondMomentProb` has `z ↦ ‖z‖` Bochner-integrable. -/
theorem IsFiniteSecondMomentProb.integrable_norm {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsFiniteSecondMomentProb P) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) P := by
  have : IsProbabilityMeasure P := hP.1
  exact (hP.2.memLp_id.integrable one_le_two).norm

/-- A finite uniform empirical measure on `EuclideanSpace ℝ (Fin d)` lies in `ℳ(ℝ^d)` when
`0 < N`. -/
theorem isFiniteSecondMomentProb_uniformProbMeasure {d N : ℕ} (hN : 0 < N)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFiniteSecondMomentProb (MeasureTheory.uniformProbMeasure z) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  exact ⟨MeasureTheory.isProbabilityMeasure_uniformProbMeasure z,
    MeasureTheory.hasFiniteMoment_finiteProbMeasure 2 z _⟩

/-- Squared type-2 Wasserstein distance `W₂(P₁, P₂)^2` in `ℝ≥0∞` as the infimum of
`∫⁻ (z₁, z₂), ENNReal.ofReal (‖z₁ - z₂‖ ^ 2) ∂π` over all couplings `π ∈ Π(P₁, P₂)`. -/
def wasserstein2DistSq {d : ℕ} (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (_ : TauCeti.IsCoupling π P₁ P₂),
    ∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π

/-- Definitional unfolding of `wasserstein2DistSq`. -/
theorem wasserstein2DistSq_def {d : ℕ} (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))) :
    wasserstein2DistSq P₁ P₂ =
      ⨅ (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (_ : TauCeti.IsCoupling π P₁ P₂),
        ∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π :=
  rfl

/-- Bridge connecting `wasserstein2DistSq P₁ P₂` to `TauCeti.wassersteinEDist 2 P₁ P₂ ^ 2`. -/
theorem wasserstein2DistSq_eq_wassersteinEDist_sq {d : ℕ}
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))) :
    wasserstein2DistSq P₁ P₂ = TauCeti.wassersteinEDist 2 P₁ P₂ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hcost : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) =
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) := by
    ext z
    rw [h2, edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.rpow_two]
  have htr := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist
    (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.coe_ne_top P₁ P₂
  rw [wasserstein2DistSq_def, hcost, ← TauCeti.transportCost_def, ← htr, h2, ENNReal.rpow_two]

/-- Real-valued Wasserstein distance `W₂(P₁, P₂) := (TauCeti.wassersteinEDist 2 P₁ P₂).toReal`
between measures in `ℳ(ℝ^d)`. -/
def wasserstein2Dist {d : ℕ} (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (TauCeti.wassersteinEDist 2 P₁ P₂).toReal

/-- Definitional unfolding of `wasserstein2Dist`. -/
theorem wasserstein2Dist_def {d : ℕ} (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))) :
    wasserstein2Dist P₁ P₂ = (TauCeti.wassersteinEDist 2 P₁ P₂).toReal :=
  rfl

/-- `wasserstein2Dist P₁ P₂` is nonnegative. -/
theorem wasserstein2Dist_nonneg {d : ℕ} (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ wasserstein2Dist P₁ P₂ :=
  ENNReal.toReal_nonneg

/-- For measures with finite second moments, `TauCeti.wassersteinEDist 2 P₁ P₂ ≠ ⊤`. -/
theorem wassersteinEDist_two_ne_top {d : ℕ} {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₁ : IsFiniteSecondMomentProb P₁) (hP₂ : IsFiniteSecondMomentProb P₂) :
    TauCeti.wassersteinEDist 2 P₁ P₂ ≠ ⊤ := by
  have : IsProbabilityMeasure P₁ := hP₁.1
  have : IsProbabilityMeasure P₂ := hP₂.1
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hP₁.2).mp hP₂.2

/-- For measures with finite second moments and `0 ≤ r`, `wasserstein2Dist P₁ P₂ ≤ r` iff
`TauCeti.wassersteinEDist 2 P₁ P₂ ≤ ENNReal.ofReal r`. -/
theorem wasserstein2Dist_le_iff {d : ℕ} {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₁ : IsFiniteSecondMomentProb P₁) (hP₂ : IsFiniteSecondMomentProb P₂) {r : ℝ} (hr : 0 ≤ r) :
    wasserstein2Dist P₁ P₂ ≤ r ↔ TauCeti.wassersteinEDist 2 P₁ P₂ ≤ ENNReal.ofReal r := by
  rw [wasserstein2Dist_def]
  exact ⟨fun h ↦ (ENNReal.ofReal_toReal (wassersteinEDist_two_ne_top hP₁ hP₂)) ▸
      ENNReal.ofReal_le_ofReal h,
    fun h ↦ ENNReal.toReal_le_of_le_ofReal hr h⟩

/-- `wasserstein2Dist P₁ P₂ ^ 2` equals the real value of `wasserstein2DistSq P₁ P₂`. -/
theorem wasserstein2Dist_sq_eq_toReal {d : ℕ} (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))) :
    wasserstein2Dist P₁ P₂ ^ 2 = (wasserstein2DistSq P₁ P₂).toReal := by
  rw [wasserstein2Dist_def, wasserstein2DistSq_eq_wassersteinEDist_sq, ENNReal.toReal_pow]

/-- The type-2 Wasserstein ambiguity ball `𝒫 := {P ∈ ℳ(ℝ^d) | W₂(P, P₀) ≤ r}` centered at `P₀`
with radius `r`. -/
def wasserstein2Ball {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {P | IsFiniteSecondMomentProb P ∧ TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r}

/-- Definitional unfolding of `wasserstein2Ball`. -/
theorem wasserstein2Ball_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    wasserstein2Ball P₀ r =
      {P | IsFiniteSecondMomentProb P ∧ TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r} :=
  rfl

/-- Membership characterization for `wasserstein2Ball`. -/
@[simp, grind =]
theorem mem_wasserstein2Ball_iff {d : ℕ} {P₀ P : Measure (EuclideanSpace ℝ (Fin d))} {r : ℝ} :
    P ∈ wasserstein2Ball P₀ r ↔
      IsFiniteSecondMomentProb P ∧ TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r :=
  Iff.rfl

/-- When `P₀ ∈ ℳ(ℝ^d)`, finite second moment of `P` is automatic from `W₂(P, P₀) ≤ r`. -/
theorem mem_wasserstein2Ball_iff_of_isFiniteSecondMomentProb {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} :
    P ∈ wasserstein2Ball P₀ r ↔
      IsProbabilityMeasure P ∧ TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r := by
  rw [mem_wasserstein2Ball_iff]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hprob, hW⟩ ↦ ?_⟩
  have : IsProbabilityMeasure P := hprob
  have : IsProbabilityMeasure P₀ := hP₀.1
  have hne : TauCeti.wassersteinEDist 2 P₀ P ≠ ⊤ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
  have hmom := (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hP₀.2).mpr hne
  exact ⟨⟨hprob, hmom⟩, hW⟩

/-- Characterization of `wasserstein2Ball P₀ r` in terms of the real distance `wasserstein2Dist`
when `P₀ ∈ ℳ(ℝ^d)` and `0 ≤ r`. -/
theorem mem_wasserstein2Ball_iff_wasserstein2Dist_le {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    (hr : 0 ≤ r) {P : Measure (EuclideanSpace ℝ (Fin d))} :
    P ∈ wasserstein2Ball P₀ r ↔ IsFiniteSecondMomentProb P ∧ wasserstein2Dist P P₀ ≤ r := by
  rw [mem_wasserstein2Ball_iff]
  exact and_congr_right fun hP ↦ (wasserstein2Dist_le_iff hP hP₀ hr).symm

/-- Bridge connecting `wasserstein2Ball P₀ r` to `ChanceConstrained.wassersteinAmbiguityBall 2 univ`
when `P₀ ∈ ℳ(ℝ^d)`. -/
theorem wasserstein2Ball_eq_chanceConstrained {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) (r : ℝ) :
    wasserstein2Ball P₀ r = ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r := by
  ext P
  rw [mem_wasserstein2Ball_iff_of_isFiniteSecondMomentProb hP₀,
    ChanceConstrained.mem_wassersteinAmbiguityBall_iff]
  simp

/-- The nominal distribution `P₀ ∈ ℳ(ℝ^d)` belongs to `wasserstein2Ball P₀ r` for any `r : ℝ`. -/
theorem self_mem_wasserstein2Ball {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) (r : ℝ) :
    P₀ ∈ wasserstein2Ball P₀ r := by
  rw [wasserstein2Ball_eq_chanceConstrained hP₀]
  have : IsProbabilityMeasure P₀ := hP₀.1
  exact ChanceConstrained.self_mem_wassersteinAmbiguityBall 2 Set.univ P₀ r (by simp)

/-- When `r = 0` and `P₀ ∈ ℳ(ℝ^d)`, the ambiguity ball collapses to `{P₀}`. -/
theorem wasserstein2Ball_zero_eq_singleton {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) :
    wasserstein2Ball P₀ 0 = {P₀} := by
  rw [wasserstein2Ball_eq_chanceConstrained hP₀]
  have : IsProbabilityMeasure P₀ := hP₀.1
  exact ChanceConstrained.wassersteinAmbiguityBall_zero_eq_singleton 2 Set.univ P₀
    (by norm_num) (by simp)

/-- Convexity of the type-2 Wasserstein ambiguity ball `wasserstein2Ball P₀ r` for
`P₀ ∈ ℳ(ℝ^d)`. -/
theorem convex_wasserstein2Ball {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))} (hP₁ : P₁ ∈ wasserstein2Ball P₀ r)
    (hP₂ : P₂ ∈ wasserstein2Ball P₀ r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂ ∈ wasserstein2Ball P₀ r := by
  rw [mem_wasserstein2Ball_iff_of_isFiniteSecondMomentProb hP₀] at hP₁ hP₂ ⊢
  have : IsProbabilityMeasure P₁ := hP₁.1
  have : IsProbabilityMeasure P₂ := hP₂.1
  have : IsProbabilityMeasure P₀ := hP₀.1
  have hprob : IsProbabilityMeasure (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) := by
    refine ⟨?_⟩
    simp [← ENNReal.ofReal_add ha hb, hab]
  refine ⟨hprob, ?_⟩
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  have hab_e : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hconv := TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := 2) measurable_edist
    hab_e P₀ P₁ P₂
  rw [h2, ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two] at hconv
  have hd₁ : TauCeti.wassersteinEDist 2 P₀ P₁ ≤ ENNReal.ofReal r := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact hP₁.2
  have hd₂ : TauCeti.wassersteinEDist 2 P₀ P₂ ≤ ENNReal.ofReal r := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact hP₂.2
  have hsq : TauCeti.wassersteinEDist 2 P₀ (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) ^ 2 ≤
      ENNReal.ofReal r ^ 2 := by
    calc TauCeti.wassersteinEDist 2 P₀ (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) ^ 2
        ≤ ENNReal.ofReal a * TauCeti.wassersteinEDist 2 P₀ P₁ ^ 2 +
            ENNReal.ofReal b * TauCeti.wassersteinEDist 2 P₀ P₂ ^ 2 := hconv
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal r ^ 2 + ENNReal.ofReal b * ENNReal.ofReal r ^ 2 := by
          gcongr
      _ = (ENNReal.ofReal a + ENNReal.ofReal b) * ENNReal.ofReal r ^ 2 := by ring
      _ = ENNReal.ofReal r ^ 2 := by rw [hab_e, one_mul]
  have hrpow := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hrpow

/-- Uniform second-moment upper bound across the type-2 Wasserstein ball: for `0 ≤ r` and
`P ∈ wasserstein2Ball P₀ r`, `∫ z, ‖z‖ ^ 2 ∂P ≤ 2 * r ^ 2 + 2 * ∫ z, ‖z‖ ^ 2 ∂P₀`. -/
theorem integral_norm_sq_le_of_mem_wasserstein2Ball {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    (hr : 0 ≤ r) {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : P ∈ wasserstein2Ball P₀ r) :
    ∫ z, ‖z‖ ^ 2 ∂P ≤ 2 * r ^ 2 + 2 * ∫ z, ‖z‖ ^ 2 ∂P₀ := by
  have : IsProbabilityMeasure P := hP.1.1
  have : IsProbabilityMeasure P₀ := hP₀.1
  have hint_P : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) P := hP.1.integrable_norm_sq
  have hint_P₀ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) P₀ :=
    hP₀.integrable_norm_sq
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsq_le : TauCeti.wassersteinEDist 2 P P₀ ^ 2 ≤ ENNReal.ofReal (r ^ 2) := by
    calc TauCeti.wassersteinEDist 2 P P₀ ^ 2 ≤ ENNReal.ofReal r ^ 2 := by gcongr; exact hP.2
      _ = ENNReal.ofReal (r ^ 2) := (ENNReal.ofReal_pow hr 2).symm
  have hsq_lt : TauCeti.wassersteinEDist 2 P P₀ ^ 2 < ENNReal.ofReal (r ^ 2 + δ / 2) :=
    hsq_le.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith))
  have hlt_rpow :
      TauCeti.wassersteinEDist 2 P P₀ < ENNReal.ofReal (r ^ 2 + δ / 2) ^ ((1 / 2 : ℝ)) := by
    have h1 := ENNReal.rpow_lt_rpow hsq_lt (by norm_num : (0 : ℝ) < 1 / 2)
    simpa only [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using h1
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt_rpow
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hπ_fst : π.fst = P := hπ.1
  have hπ_snd : π.snd = P₀ := hπ.2
  have hint_diff : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1 - z.2‖ ^ 2) π :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hπ_fst ▸ hP.1.2) (hπ_snd ▸ hP₀.2)
  have hlin_lt : ∫⁻ z, edist z.1 z.2 ^ 2 ∂π < ENNReal.ofReal (r ^ 2 + δ / 2) := by
    have h1 := ENNReal.rpow_lt_rpow hπ_lt (by norm_num : (0 : ℝ) < 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h1
    have hle_e := TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
      (f := fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2)
      (μ := π) measurable_edist.aemeasurable
    rw [h2] at hle_e
    have heq_lint : eLpNorm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        edist z.1 z.2) 2 π ^ (2 : ℝ) = ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
      rw [hle_e]
      refine lintegral_congr fun z ↦ ?_
      simp
    rwa [heq_lint] at h1
  rw [TauCeti.lintegral_edist_sq_eq_ofReal_integral hint_diff] at hlin_lt
  have hint_diff_le : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π ≤ r ^ 2 + δ / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlin_lt |>.le
  have hint_z1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1‖ ^ 2) π := hπ.integrable_comp_fst hint_P
  have hint_z2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.2‖ ^ 2) π := hπ.integrable_comp_snd hint_P₀
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖z.1‖ ^ 2 ≤ 2 * ‖z.1 - z.2‖ ^ 2 + 2 * ‖z.2‖ ^ 2 := fun z ↦ by
    have htri : ‖z.1‖ ≤ ‖z.1 - z.2‖ + ‖z.2‖ := by
      simpa [sub_add_cancel] using norm_add_le (z.1 - z.2) z.2
    have hsq1 : ‖z.1‖ ^ 2 ≤ (‖z.1 - z.2‖ + ‖z.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖z.1 - z.2‖ - ‖z.2‖)]
  have hint_mono := integral_mono hint_z1 ((hint_diff.const_mul 2).add (hint_z2.const_mul 2)) hpt
  change ∫ z, ‖z.1‖ ^ 2 ∂π ≤ ∫ z, (2 * ‖z.1 - z.2‖ ^ 2 + 2 * ‖z.2‖ ^ 2) ∂π at hint_mono
  rw [integral_add (hint_diff.const_mul 2) (hint_z2.const_mul 2), integral_const_mul,
    integral_const_mul, hπ.integral_comp_fst hint_P.aestronglyMeasurable,
    hπ.integral_comp_snd hint_P₀.aestronglyMeasurable] at hint_mono
  linarith

end WassersteinBall

/-! ### 3. Affine estimators and squared error loss -/

section AffineEstimators

/-- An affine estimator `ψ(y) = A y + b` mapping observations `y ∈ ℝ^m` to estimates in `ℝ^n`,
parameterized by `weight : Matrix (Fin n) (Fin m) ℝ` and `bias : EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure AffineEstimator (n m : ℕ) where
  /-- Linear gain matrix `A ∈ ℝ^{n × m}`. -/
  weight : Matrix (Fin n) (Fin m) ℝ
  /-- Bias vector `b ∈ ℝ^n`. -/
  bias : EuclideanSpace ℝ (Fin n)

/-- Evaluation `ψ(y) = A y + b` of an `AffineEstimator n m` at an observation vector `y ∈ ℝ^m`. -/
def AffineEstimator.eval {n m : ℕ} (ψ : AffineEstimator n m) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (ψ.weight *ᵥ y.ofLp) + ψ.bias

/-- Definitional unfolding of `AffineEstimator.eval`. -/
theorem AffineEstimator.eval_def {n m : ℕ} (ψ : AffineEstimator n m)
    (y : EuclideanSpace ℝ (Fin m)) :
    ψ.eval y = WithLp.toLp 2 (ψ.weight *ᵥ y.ofLp) + ψ.bias :=
  rfl

/-- Evaluation of `AffineEstimator.eval`. -/
@[simp, grind =]
theorem AffineEstimator.eval_apply {n m : ℕ} (ψ : AffineEstimator n m)
    (y : EuclideanSpace ℝ (Fin m)) :
    ψ.eval y = WithLp.toLp 2 (ψ.weight *ᵥ y.ofLp) + ψ.bias :=
  rfl

/-- `AffineEstimator.eval ψ` is continuous. -/
@[fun_prop]
theorem AffineEstimator.continuous_eval {n m : ℕ} (ψ : AffineEstimator n m) :
    Continuous ψ.eval := by
  refine Continuous.add ?_ continuous_const
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))

/-- Squared error loss `ℓ_ψ(z) := ‖x - ψ(y)‖ ^ 2` of an affine estimator `ψ` at a joint
signal-observation realization `z = (x, y) ∈ ℝ^{n + m}`. -/
def squaredErrorLoss {n m : ℕ} (ψ : AffineEstimator n m) (z : EuclideanSpace ℝ (Fin (n + m))) :
    ℝ :=
  ‖fstVec z - ψ.eval (sndVec z)‖ ^ 2

/-- Definitional unfolding of `squaredErrorLoss`. -/
theorem squaredErrorLoss_def {n m : ℕ} (ψ : AffineEstimator n m)
    (z : EuclideanSpace ℝ (Fin (n + m))) :
    squaredErrorLoss ψ z = ‖fstVec z - ψ.eval (sndVec z)‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `squaredErrorLoss`. -/
@[simp, grind =]
theorem squaredErrorLoss_apply {n m : ℕ} (ψ : AffineEstimator n m)
    (z : EuclideanSpace ℝ (Fin (n + m))) :
    squaredErrorLoss ψ z = ‖fstVec z - ψ.eval (sndVec z)‖ ^ 2 :=
  rfl

/-- `squaredErrorLoss ψ` is nonnegative everywhere. -/
theorem squaredErrorLoss_nonneg {n m : ℕ} (ψ : AffineEstimator n m)
    (z : EuclideanSpace ℝ (Fin (n + m))) :
    0 ≤ squaredErrorLoss ψ z :=
  sq_nonneg _

/-- `squaredErrorLoss ψ` is continuous. -/
@[fun_prop]
theorem continuous_squaredErrorLoss {n m : ℕ} (ψ : AffineEstimator n m) :
    Continuous (squaredErrorLoss ψ) := by
  unfold squaredErrorLoss
  fun_prop

/-- `squaredErrorLoss ψ` is Borel measurable. -/
@[fun_prop]
theorem measurable_squaredErrorLoss {n m : ℕ} (ψ : AffineEstimator n m) :
    Measurable (squaredErrorLoss ψ) :=
  (continuous_squaredErrorLoss ψ).measurable

/-- `squaredErrorLoss ψ` is Bochner-integrable against any `P ∈ ℳ(ℝ^{n + m})`. -/
theorem integrable_squaredErrorLoss {n m : ℕ} (ψ : AffineEstimator n m)
    {P : Measure (EuclideanSpace ℝ (Fin (n + m)))} (hP : IsFiniteSecondMomentProb P) :
    Integrable (squaredErrorLoss ψ) P := by
  have : IsProbabilityMeasure P := hP.1
  let C : ℝ := 3 * (1 + ∑ i : Fin n, ∑ j : Fin m, ψ.weight i j ^ 2) + 3 * ‖ψ.bias‖ ^ 2
  have hC_int : Integrable (fun z : EuclideanSpace ℝ (Fin (n + m)) ↦ C * (1 + ‖z‖ ^ 2)) P :=
    ((integrable_const 1).add hP.integrable_norm_sq).const_mul C
  refine hC_int.mono' (measurable_squaredErrorLoss ψ).aestronglyMeasurable
    (ae_of_all P fun z ↦ ?_)
  rw [Real.norm_of_nonneg (squaredErrorLoss_nonneg ψ z), squaredErrorLoss_apply,
    AffineEstimator.eval_apply ψ (sndVec z)]
  set x : EuclideanSpace ℝ (Fin n) := fstVec z
  set y : EuclideanSpace ℝ (Fin m) := sndVec z
  set Ay : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (ψ.weight *ᵥ y.ofLp)
  have h1 : ‖x - (Ay + ψ.bias)‖ ≤ ‖x‖ + ‖Ay‖ + ‖ψ.bias‖ := by
    linarith [norm_sub_le x (Ay + ψ.bias), norm_add_le Ay ψ.bias]
  have hsq : ‖x - (Ay + ψ.bias)‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖Ay‖ ^ 2 + ‖ψ.bias‖ ^ 2) := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖x‖ - ‖Ay‖), sq_nonneg (‖x‖ - ‖ψ.bias‖), sq_nonneg (‖Ay‖ - ‖ψ.bias‖)]
  have hx_le : ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      simpa [x, y] using norm_concatVec_sq x y
    linarith [sq_nonneg ‖y‖]
  have hy_le : ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      simpa [x, y] using norm_concatVec_sq x y
    linarith [sq_nonneg ‖x‖]
  have hAy_sq : ‖Ay‖ ^ 2 ≤ (∑ i : Fin n, ∑ j : Fin m, ψ.weight i j ^ 2) * ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Ay, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
      (fun j ↦ |ψ.weight i j|) (fun j ↦ |y.ofLp j|)
    have habs : |∑ j : Fin m, ψ.weight i j * y.ofLp j| ≤
        Real.sqrt (∑ j : Fin m, ψ.weight i j ^ 2) * Real.sqrt (∑ j : Fin m, y.ofLp j ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [abs_mul, sq_abs] using hcs
    have hsq' := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)] at hsq'
    have hy_norm : ∑ j : Fin m, y.ofLp j ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rwa [hy_norm] at hsq'
  have hAy_le : ‖Ay‖ ^ 2 ≤ (∑ i : Fin n, ∑ j : Fin m, ψ.weight i j ^ 2) * ‖z‖ ^ 2 :=
    hAy_sq.trans (mul_le_mul_of_nonneg_left hy_le
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
  have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin m, ψ.weight i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  dsimp only [C]
  nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖ψ.bias‖]

end AffineEstimators

/-! ### 4. Conditional Value-at-Risk (CVaR) and worst-case risk-sensitive estimation -/

section CVaR

/-- Conditional Value-at-Risk `CVaR_P^α(ℓ)` of a real-valued loss `ℓ : Ω → ℝ` under measure `P` at
risk level `α ∈ (0, 1]`, defined via the Rockafellar–Uryasev variational formula:
`inf_{τ ∈ ℝ} { τ + α⁻¹ * E_P[(ℓ - τ)_+] }`. -/
def cvar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) (ℓ : Ω → ℝ) : ℝ :=
  sInf (Set.range fun τ : ℝ ↦ τ + α⁻¹ * ∫ ω, max (ℓ ω - τ) 0 ∂P)

/-- Definitional unfolding of `cvar`. -/
theorem cvar_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) (ℓ : Ω → ℝ) :
    cvar P α ℓ = sInf (Set.range fun τ : ℝ ↦ τ + α⁻¹ * ∫ ω, max (ℓ ω - τ) 0 ∂P) :=
  rfl

/-- Lower bound `∫ ω, ℓ ω ∂P ≤ τ + α⁻¹ * ∫ ω, max (ℓ ω - τ) 0 ∂P` for `α ∈ (0, 1]`. -/
theorem integral_le_cvar_obj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ : Ω → ℝ} (hℓ : Integrable ℓ P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (τ : ℝ) :
    ∫ ω, ℓ ω ∂P ≤ τ + α⁻¹ * ∫ ω, max (ℓ ω - τ) 0 ∂P := by
  have hinv : 1 ≤ α⁻¹ := (one_le_inv₀ hα0).mpr hα1
  have hint_sub : Integrable (fun ω ↦ ℓ ω - τ) P := hℓ.sub (integrable_const τ)
  have hint_pos : Integrable (fun ω ↦ max (ℓ ω - τ) 0) P := hint_sub.sup (integrable_const 0)
  have hpt : ∀ ω, ℓ ω - τ ≤ α⁻¹ * max (ℓ ω - τ) 0 := fun ω ↦ by
    calc ℓ ω - τ ≤ max (ℓ ω - τ) 0 := le_max_left _ _
      _ = 1 * max (ℓ ω - τ) 0 := (one_mul _).symm
      _ ≤ α⁻¹ * max (ℓ ω - τ) 0 := mul_le_mul_of_nonneg_right hinv (le_max_right _ _)
  have hint_le : ∫ ω, (ℓ ω - τ) ∂P ≤ ∫ ω, α⁻¹ * max (ℓ ω - τ) 0 ∂P :=
    integral_mono hint_sub (hint_pos.const_mul α⁻¹) hpt
  rw [integral_sub hℓ (integrable_const τ), integral_const, probReal_univ, one_smul,
    integral_const_mul] at hint_le
  linarith

/-- The variational range in `cvar P α ℓ` is bounded below by `∫ ω, ℓ ω ∂P` for `α ∈ (0, 1]`. -/
theorem bddBelow_cvar_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ : Ω → ℝ} (hℓ : Integrable ℓ P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    BddBelow (Set.range fun τ : ℝ ↦ τ + α⁻¹ * ∫ ω, max (ℓ ω - τ) 0 ∂P) := by
  refine ⟨∫ ω, ℓ ω ∂P, ?_⟩
  rintro _ ⟨τ, rfl⟩
  exact integral_le_cvar_obj hℓ hα0 hα1 τ

/-- Expectation lower bound `∫ ω, ℓ ω ∂P ≤ cvar P α ℓ` for `α ∈ (0, 1]`. -/
theorem integral_le_cvar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ : Ω → ℝ} (hℓ : Integrable ℓ P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    ∫ ω, ℓ ω ∂P ≤ cvar P α ℓ :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨τ, rfl⟩; exact integral_le_cvar_obj hℓ hα0 hα1 τ)

/-- Variational upper bound `cvar P α ℓ ≤ τ + α⁻¹ * ∫ ω, max (ℓ ω - τ) 0 ∂P` for any `τ : ℝ`
when `α ∈ (0, 1]` and `Integrable ℓ P`. -/
theorem cvar_le_obj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℓ : Ω → ℝ} (hℓ : Integrable ℓ P) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (τ : ℝ) :
    cvar P α ℓ ≤ τ + α⁻¹ * ∫ ω, max (ℓ ω - τ) 0 ∂P :=
  csInf_le (bddBelow_cvar_range hℓ hα0 hα1) ⟨τ, rfl⟩

/-- Bridge connecting `cvar P α ℓ` to `ProbabilityTheory.rvExpectedShortfall P (1 - α) ℓ` for
`α ∈ (0, 1)`. -/
theorem cvar_eq_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ : Ω → ℝ} (hℓ : Integrable ℓ P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    cvar P α ℓ = ProbabilityTheory.rvExpectedShortfall P (1 - α) ℓ := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα1, sub_lt_self 1 hα0⟩
  have hprob_map : IsProbabilityMeasure (P.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).mpr inferInstance
  have hid : Integrable id (P.map ℓ) :=
    (integrable_map_measure aestronglyMeasurable_id hℓ.aemeasurable).mpr hℓ
  have hleast := ProbabilityTheory.isLeast_range_rockafellarUryasevObj hid h1α
  have hrange : (Set.range fun τ : ℝ ↦ τ + α⁻¹ * ∫ ω, max (ℓ ω - τ) 0 ∂P) =
      Set.range (ProbabilityTheory.rockafellarUryasevObj (P.map ℓ) (1 - α)) := by
    ext y
    constructor
    · rintro ⟨τ, rfl⟩
      refine ⟨τ, ?_⟩
      rw [ProbabilityTheory.rockafellarUryasevObj_apply,
        integral_map hℓ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
        sub_sub_cancel]
    · rintro ⟨τ, rfl⟩
      refine ⟨τ, ?_⟩
      rw [ProbabilityTheory.rockafellarUryasevObj_apply,
        integral_map hℓ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
        sub_sub_cancel]
  rw [cvar_def, hrange, hleast.csInf_eq, ProbabilityTheory.rvExpectedShortfall_apply]

/-- At `α = 1`, `cvar P 1 ℓ` coincides with the expectation `∫ ω, ℓ ω ∂P`. -/
theorem cvar_one_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ : Ω → ℝ} (hℓ : Integrable ℓ P) :
    cvar P 1 ℓ = ∫ ω, ℓ ω ∂P := by
  refine le_antisymm ?_ (integral_le_cvar hℓ zero_lt_one le_rfl)
  let g : ℕ → Ω → ℝ := fun n ω ↦ max (ℓ ω) (-(n : ℝ))
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) P := fun n ↦
    hℓ.aestronglyMeasurable.sup aestronglyMeasurable_const
  have hg_bound : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖g n ω‖ ≤ ‖ℓ ω‖ := fun n ↦
    ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp only [g]
      rcases le_or_gt (-(n : ℝ)) (ℓ ω) with hle | hlt
      · rw [max_eq_left hle]
      · rw [max_eq_right hlt.le, abs_neg, Nat.abs_cast]
        have hpos : (n : ℝ) < -ℓ ω := by linarith
        exact hpos.le.trans (neg_le_abs (ℓ ω))
  have hg_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ g n ω) atTop (𝓝 (ℓ ω)) :=
    ae_of_all P fun ω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (-ℓ ω)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      exact max_eq_left (by linarith)
  have htend := tendsto_integral_of_dominated_convergence (fun ω ↦ ‖ℓ ω‖) hg_meas hℓ.norm
    hg_bound hg_tendsto
  refine ge_of_tendsto' htend fun n ↦ ?_
  have hterm : ∫ ω, g n ω ∂P = (-(n : ℝ)) + (1 : ℝ)⁻¹ * ∫ ω, max (ℓ ω - (-(n : ℝ))) 0 ∂P := by
    have hpt : (fun ω ↦ g n ω) = fun ω ↦ max (ℓ ω - (-(n : ℝ))) 0 + (-(n : ℝ)) := by
      ext ω
      dsimp only [g]
      rcases le_or_gt (-(n : ℝ)) (ℓ ω) with hle | hlt
      · rw [max_eq_left hle, max_eq_left (by linarith), sub_neg_eq_add, add_neg_cancel_right]
      · rw [max_eq_right hlt.le, max_eq_right (by linarith), zero_add]
    have hint_max : Integrable (fun ω ↦ max (ℓ ω - (-(n : ℝ))) 0) P :=
      (hℓ.sub (integrable_const _)).sup (integrable_const 0)
    rw [hpt, integral_add hint_max (integrable_const _), integral_const, probReal_univ, one_smul]
    ring
  rw [hterm]
  exact cvar_le_obj hℓ zero_lt_one le_rfl (-(n : ℝ))

/-- Cash-translation equivariance of `cvar`: `cvar P α (fun ω ↦ ℓ ω + c) = cvar P α ℓ + c` for
`α ∈ (0, 1]`. -/
theorem cvar_add_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℓ : Ω → ℝ} (hℓ : Integrable ℓ P) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (c : ℝ) :
    cvar P α (fun ω ↦ ℓ ω + c) = cvar P α ℓ + c := by
  have hℓc : Integrable (fun ω ↦ ℓ ω + c) P := hℓ.add (integrable_const c)
  have hshift : ∀ τ : ℝ, (τ + c) + α⁻¹ * ∫ ω, max ((ℓ ω + c) - (τ + c)) 0 ∂P =
      (τ + α⁻¹ * ∫ ω, max (ℓ ω - τ) 0 ∂P) + c := fun τ ↦ by
    have hsub : (fun ω ↦ max ((ℓ ω + c) - (τ + c)) 0) = fun ω ↦ max (ℓ ω - τ) 0 := by
      ext ω; congr 1; ring
    rw [hsub]; ring
  refine le_antisymm ?_ ?_
  · refine sub_le_iff_le_add.mp (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨τ, rfl⟩
    refine sub_le_iff_le_add.mpr ?_
    rw [← hshift τ]
    exact cvar_le_obj hℓc hα0 hα1 (τ + c)
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨τ', rfl⟩
    dsimp only
    have hτ : τ' = (τ' - c) + c := by ring
    rw [hτ, hshift (τ' - c)]
    linarith [cvar_le_obj hℓ hα0 hα1 (τ' - c)]

/-- Worst-case CVaR `sup_{P ∈ 𝒫} CVaR_P^α(ℓ)` over the type-2 Wasserstein ambiguity ball
`wasserstein2Ball P₀ r`. -/
def worstCaseCVaR {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r α : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun P ↦ cvar P α ℓ) '' wasserstein2Ball P₀ r)

/-- Definitional unfolding of `worstCaseCVaR`. -/
theorem worstCaseCVaR_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r α : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) :
    worstCaseCVaR P₀ r α ℓ = sSup ((fun P ↦ cvar P α ℓ) '' wasserstein2Ball P₀ r) :=
  rfl

/-- At radius `r = 0`, `worstCaseCVaR P₀ 0 α ℓ` collapses to the nominal `cvar P₀ α ℓ`. -/
theorem worstCaseCVaR_zero {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) (α : ℝ) (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) :
    worstCaseCVaR P₀ 0 α ℓ = cvar P₀ α ℓ := by
  rw [worstCaseCVaR_def, wasserstein2Ball_zero_eq_singleton hP₀, Set.image_singleton,
    csSup_singleton]

/-- Optimal value `inf_{ψ ∈ 𝒜} sup_{P ∈ 𝒫} CVaR_P^α(ℓ_ψ)` of the distributionally robust
risk-sensitive affine estimation problem \eqref{eq:drrae}. -/
def drRiskSensitiveEstOpt {n m : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin (n + m)))) (r α : ℝ) :
    ℝ :=
  sInf (Set.range fun ψ : AffineEstimator n m ↦ worstCaseCVaR P₀ r α (squaredErrorLoss ψ))

/-- Definitional unfolding of `drRiskSensitiveEstOpt`. -/
theorem drRiskSensitiveEstOpt_def {n m : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin (n + m))))
    (r α : ℝ) :
    drRiskSensitiveEstOpt P₀ r α =
      sInf (Set.range fun ψ : AffineEstimator n m ↦ worstCaseCVaR P₀ r α (squaredErrorLoss ψ)) :=
  rfl

end CVaR

end Papers.arxiv_2604_18546
