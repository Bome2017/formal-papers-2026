/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alekos Cecchin, Luca Di Persio, Nicola
   Fraccarolo, "A uniqueness result for finite-state mean field games with non-separable
   Hamiltonian", arXiv:2607.22537, https://arxiv.org/abs/2607.22537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.PathRealization
public import Papers.arxiv_2607_22537.MFGSystem

import TauCeti.Analysis.Matrix.Normed

/-!
# Controlled CTMC Generators, Expected Cost Functional, Value Function, and Lemma 1

Formalization of the representative agent's controlled continuous-time Markov chain generator,
path-space law, expected cost functional $J^\mu$, value function $u^\mu$, and time-horizon
discrete gradient bound (`gradSupNorm_valueFun_le`) from Alekos Cecchin, Luca Di Persio, and
Nicola Fraccarolo, *A uniqueness result for finite-state mean field games with non-separable
Hamiltonian* (`arXiv:2607.22537`, `Submission_arXiv.tex`).

## Main declarations

* **Controlled CTMC generators and path law**:
  `Papers.arxiv_2607_22537.extendGeneratorOnIcc`, `Papers.arxiv_2607_22537.controlledMatrix`,
  `Papers.arxiv_2607_22537.controlledGenerator`, `Papers.arxiv_2607_22537.IsAdmissibleFeedback`,
  `Papers.arxiv_2607_22537.isLocallyIntegrableGenerator_extendGeneratorOnIcc`,
  `Papers.arxiv_2607_22537.isLocallyIntegrableGenerator_controlledGenerator`,
  `Papers.arxiv_2607_22537.controlledProcessLaw`,
  `Papers.arxiv_2607_22537.isProbabilityMeasure_controlledProcessLaw`,
  `Papers.arxiv_2607_22537.integral_eval_controlledProcessLaw`.
* **Simplex sup-norm, expected cost, value function, and Lemma 1**:
  `Papers.arxiv_2607_22537.simplexSupNorm`, `Papers.arxiv_2607_22537.IsBoundedControlFlow`,
  `Papers.arxiv_2607_22537.expectedCostEReal`, `Papers.arxiv_2607_22537.expectedCost`,
  `Papers.arxiv_2607_22537.expectedCost_eq_real`,
  `Papers.arxiv_2607_22537.expectedCost_eq_pathIntegral`, `Papers.arxiv_2607_22537.valueFun`,
  `Papers.arxiv_2607_22537.zero_isAdmissibleFeedback`,
  `Papers.arxiv_2607_22537.expectedCostEReal_ge_neg_bound`,
  `Papers.arxiv_2607_22537.expectedCost_zero_le_bound`,
  `Papers.arxiv_2607_22537.valueFun_le_expectedCost`, `Papers.arxiv_2607_22537.abs_valueFun_le`,
  `Papers.arxiv_2607_22537.gradSupNorm_valueFun_le`.

## Source correspondence

Read against `Submission_arXiv.tex` (`arXiv:2607.22537`):

* Section 2.1 (lines 196–221): `controlledMatrix`, `controlledGenerator`,
  `IsAdmissibleFeedback`, `controlledProcessLaw`, `expectedCostEReal`, `expectedCost`,
  `expectedCost_eq_pathIntegral`, `valueFun`.
* Section 2.4 (lines 614–656): `simplexSupNorm`, `abs_valueFun_le`,
  `gradSupNorm_valueFun_le`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2607_22537

/-! ### 1. Controlled CTMC generators and path-space process -/

section ControlledGenerators

variable {S : Type*}

/-- Extending a time-dependent matrix family `Q` by `0` outside `[0, T]`. -/
def extendGeneratorOnIcc (T : ℝ) (Q : ℝ → Matrix S S ℝ) (s : ℝ) : Matrix S S ℝ :=
  if s ∈ Set.Icc 0 T then Q s else 0

/-- Definitional unfolding of `extendGeneratorOnIcc`. -/
theorem extendGeneratorOnIcc_def (T : ℝ) (Q : ℝ → Matrix S S ℝ) (s : ℝ) :
    extendGeneratorOnIcc T Q s = if s ∈ Set.Icc 0 T then Q s else 0 := rfl

/-- Evaluation of `extendGeneratorOnIcc` on `Set.Icc 0 T`. -/
theorem extendGeneratorOnIcc_of_mem {T : ℝ} (Q : ℝ → Matrix S S ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 T) : extendGeneratorOnIcc T Q s = Q s :=
  by rw [extendGeneratorOnIcc_def, ite_eq_left hs]

/-- Evaluation of `extendGeneratorOnIcc` outside `Set.Icc 0 T`. -/
theorem extendGeneratorOnIcc_of_notMem {T : ℝ} (Q : ℝ → Matrix S S ℝ) {s : ℝ}
    (hs : s ∉ Set.Icc 0 T) : extendGeneratorOnIcc T Q s = 0 :=
  by rw [extendGeneratorOnIcc_def, ite_eq_right hs]

variable [Fintype S] [DecidableEq S]

/-- Instantaneous controlled CTMC rate matrix at time `s`: off-diagonal entries (`y ≠ x`) equal
`α s x y + b x (μ s)` and diagonal entries equal `-∑ y ≠ x, (α s x y + b x (μ s))`. -/
def controlledMatrix (α : ℝ → S → S → ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y ↦
    if x = y then -∑ z ∈ Finset.univ.erase x, (α s x z + b x (μ s)) else α s x y + b x (μ s)

/-- Definitional unfolding of `controlledMatrix`. -/
theorem controlledMatrix_def (α : ℝ → S → S → ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) :
    controlledMatrix α b μ s = Matrix.of fun x y ↦
      if x = y then -∑ z ∈ Finset.univ.erase x, (α s x z + b x (μ s))
      else α s x y + b x (μ s) := rfl

@[simp, grind =] theorem controlledMatrix_diag (α : ℝ → S → S → ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) (x : S) :
    controlledMatrix α b μ s x x = -∑ z ∈ Finset.univ.erase x, (α s x z + b x (μ s)) :=
  by rw [controlledMatrix_def, Matrix.of_apply, ite_eq_left rfl]

@[simp, grind =] theorem controlledMatrix_of_ne (α : ℝ → S → S → ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) {x y : S} (hy : y ≠ x) :
    controlledMatrix α b μ s x y = α s x y + b x (μ s) :=
  by rw [controlledMatrix_def, Matrix.of_apply, ite_eq_right hy.symm]

/-- Every row of `controlledMatrix` sums to `0`. -/
theorem controlledMatrix_row_sum (α : ℝ → S → S → ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) (x : S) :
    ∑ y : S, controlledMatrix α b μ s x y = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), controlledMatrix_diag,
    Finset.sum_congr rfl fun y hy ↦ controlledMatrix_of_ne α b μ s (Finset.ne_of_mem_erase hy),
    neg_add_cancel]

/-- Total off-diagonal rate of `controlledMatrix`. -/
theorem totalOffDiagRate_controlledMatrix (α : ℝ → S → S → ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) :
    Matrix.totalOffDiagRate (controlledMatrix α b μ s) =
      ∑ x : S, ∑ y ∈ Finset.univ.erase x, (α s x y + b x (μ s)) := by
  rw [Matrix.totalOffDiagRate_def]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦
    controlledMatrix_of_ne α b μ s (Finset.ne_of_mem_erase hy)

/-- `controlledMatrix` is a Markov generator whenever all off-diagonal transition rates
`α s x y + b x (μ s)` (`y ≠ x`) are nonnegative. -/
theorem isMarkovGenerator_controlledMatrix {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S} {s : ℝ}
    (hnonneg : ∀ x y : S, y ≠ x → 0 ≤ α s x y + b x (μ s)) :
    (controlledMatrix α b μ s).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  exact ⟨fun x y hxy ↦ (controlledMatrix_of_ne α b μ s hxy.symm).symm ▸ hnonneg x y hxy.symm,
    controlledMatrix_row_sum α b μ s⟩

/-- Controlled generator on `[0, ∞)`, equal to `controlledMatrix α b μ` on `[0, T]` and `0`
outside `[0, T]`. -/
def controlledGenerator (T : ℝ) (α : ℝ → S → S → ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) : ℝ → Matrix S S ℝ :=
  extendGeneratorOnIcc T (controlledMatrix α b μ)

/-- Definitional unfolding of `controlledGenerator`. -/
theorem controlledGenerator_def (T : ℝ) (α : ℝ → S → S → ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) :
    controlledGenerator T α b μ = extendGeneratorOnIcc T (controlledMatrix α b μ) := rfl

/-- Evaluation of `controlledGenerator` on `Set.Icc 0 T`. -/
theorem controlledGenerator_of_mem {T : ℝ} (α : ℝ → S → S → ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    controlledGenerator T α b μ s = controlledMatrix α b μ s :=
  controlledGenerator_def T α b μ ▸ extendGeneratorOnIcc_of_mem _ hs

/-- Evaluation of `controlledGenerator` outside `Set.Icc 0 T`. -/
theorem controlledGenerator_of_notMem {T : ℝ} (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) {s : ℝ}
    (hs : s ∉ Set.Icc 0 T) : controlledGenerator T α b μ s = 0 :=
  controlledGenerator_def T α b μ ▸ extendGeneratorOnIcc_of_notMem _ hs

/-- Admissibility of a feedback control `α` on `[0, T]`: off-diagonal rates are measurable,
nonnegative on `[0, T]`, and yield an integrable total off-diagonal jump rate on `[0, T]`. -/
def IsAdmissibleFeedback (T : ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (α : ℝ → S → S → ℝ) : Prop :=
  (∀ x y : S, y ≠ x → Measurable (fun s ↦ α s x y)) ∧
    (∀ s ∈ Set.Icc 0 T, ∀ x y : S, y ≠ x → 0 ≤ α s x y) ∧
    IntegrableOn (fun s ↦ Matrix.totalOffDiagRate (controlledMatrix α b μ s)) (Set.Icc 0 T)

/-- Definitional characterization of `IsAdmissibleFeedback`. -/
theorem isAdmissibleFeedback_def (T : ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (α : ℝ → S → S → ℝ) :
    IsAdmissibleFeedback T b μ α = ((∀ x y : S, y ≠ x → Measurable (fun s ↦ α s x y)) ∧
      (∀ s ∈ Set.Icc 0 T, ∀ x y : S, y ≠ x → 0 ≤ α s x y) ∧
      IntegrableOn (fun s ↦ Matrix.totalOffDiagRate (controlledMatrix α b μ s)) (Set.Icc 0 T)) :=
  rfl

@[simp, grind =] theorem isAdmissibleFeedback_iff {T : ℝ} {b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {α : ℝ → S → S → ℝ} :
    IsAdmissibleFeedback T b μ α ↔ (∀ x y : S, y ≠ x → Measurable (fun s ↦ α s x y)) ∧
      (∀ s ∈ Set.Icc 0 T, ∀ x y : S, y ≠ x → 0 ≤ α s x y) ∧
      IntegrableOn (fun s ↦ Matrix.totalOffDiagRate (controlledMatrix α b μ s)) (Set.Icc 0 T) :=
  Iff.rfl

/-- Extract off-diagonal measurability from `IsAdmissibleFeedback`. -/
theorem IsAdmissibleFeedback.measurable_offDiag {T : ℝ} {b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {α : ℝ → S → S → ℝ} (hα : IsAdmissibleFeedback T b μ α)
    {x y : S} (hy : y ≠ x) : Measurable (fun s ↦ α s x y) := hα.1 x y hy

/-- Extract nonnegativity on `[0, T]` from `IsAdmissibleFeedback`. -/
theorem IsAdmissibleFeedback.nonneg {T : ℝ} {b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {α : ℝ → S → S → ℝ} (hα : IsAdmissibleFeedback T b μ α)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) {x y : S} (hy : y ≠ x) : 0 ≤ α s x y := hα.2.1 s hs x y hy

/-- Extract `L¹([0, T])` integrability of `totalOffDiagRate` from `IsAdmissibleFeedback`. -/
theorem IsAdmissibleFeedback.integrableOn_totalOffDiagRate {T : ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S} {α : ℝ → S → S → ℝ}
    (hα : IsAdmissibleFeedback T b μ α) :
    IntegrableOn (fun s ↦ Matrix.totalOffDiagRate (controlledMatrix α b μ s)) (Set.Icc 0 T) :=
  hα.2.2

/-- Extending a measurable family of Markov generators on `[0, T]` with integrable total
off-diagonal rate by `0` outside `[0, T]` yields a locally integrable Markov generator. -/
theorem isLocallyIntegrableGenerator_extendGeneratorOnIcc {T : ℝ} {Q : ℝ → Matrix S S ℝ}
    (hQ_meas : Measurable Q) (hQ_gen : ∀ s ∈ Set.Icc 0 T, (Q s).IsMarkovGenerator)
    (hQ_int : IntegrableOn (fun s ↦ Matrix.totalOffDiagRate (Q s)) (Set.Icc 0 T)) :
    Matrix.IsLocallyIntegrableGenerator (extendGeneratorOnIcc T Q) := by
  rw [Matrix.isLocallyIntegrableGenerator_iff]
  refine ⟨Measurable.ite measurableSet_Icc hQ_meas measurable_const, fun t _ ↦ ?_, fun K _ ↦ ?_⟩
  · by_cases ht : t ∈ Set.Icc 0 T
    · rw [extendGeneratorOnIcc_of_mem Q ht]; exact hQ_gen t ht
    · rw [extendGeneratorOnIcc_of_notMem Q ht]; exact Matrix.isMarkovGenerator_zero
  · rw [show (fun t ↦ Matrix.totalOffDiagRate (extendGeneratorOnIcc T Q t)) =
        (Set.Icc 0 T).indicator (fun s ↦ Matrix.totalOffDiagRate (Q s)) from funext fun t ↦ by
      by_cases ht : t ∈ Set.Icc 0 T
      · rw [extendGeneratorOnIcc_of_mem Q ht, Set.indicator_of_mem ht]
      · rw [extendGeneratorOnIcc_of_notMem Q ht, Matrix.totalOffDiagRate_zero,
          Set.indicator_of_notMem ht]]
    exact ((integrable_indicator_iff measurableSet_Icc).2 hQ_int).integrableOn

/-- Any admissible feedback `α` induces a locally integrable Markov generator
`controlledGenerator T α b μ`. -/
theorem isLocallyIntegrableGenerator_controlledGenerator {T : ℝ} {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_nonneg : ∀ x : S, ∀ m ∈ Convex.probSimplex S, 0 ≤ b x m)
    (hb_meas : ∀ x : S, Measurable (fun s ↦ b x (μ s))) :
    Matrix.IsLocallyIntegrableGenerator (controlledGenerator T α b μ) := by
  have hQ_meas : Measurable (controlledMatrix α b μ) := by
    rw [Matrix.measurable_iff]; intro x y; by_cases hxy : x = y
    · subst hxy; simp_rw [controlledMatrix_diag]
      exact (Finset.measurable_sum _ fun z hz ↦
        (hα.measurable_offDiag (Finset.ne_of_mem_erase hz)).add (hb_meas x)).neg
    · simp_rw [controlledMatrix_of_ne α b μ _ (Ne.symm hxy)]
      exact (hα.measurable_offDiag (Ne.symm hxy)).add (hb_meas x)
  exact isLocallyIntegrableGenerator_extendGeneratorOnIcc hQ_meas
    (fun s hs ↦ isMarkovGenerator_controlledMatrix fun x y hy ↦
      add_nonneg (hα.nonneg hs hy) (hb_nonneg x (μ s) (hμ s hs)))
    hα.integrableOn_totalOffDiagRate

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Path-space probability law on `∀ s : Set.Ici t, S` of the controlled CTMC started at `x` at
time `t` under feedback `α`, drift `b`, and population flow `μ`. -/
def controlledProcessLaw (T : ℝ) (α : ℝ → S → S → ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (t : ℝ) (x : S) : Measure (∀ _ : Set.Ici t, S) :=
  Matrix.markovPathLaw (controlledGenerator T α b μ) t (Measure.dirac x)

/-- Definitional unfolding of `controlledProcessLaw`. -/
theorem controlledProcessLaw_def (T : ℝ) (α : ℝ → S → S → ℝ) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (t : ℝ) (x : S) :
    controlledProcessLaw T α b μ t x =
      Matrix.markovPathLaw (controlledGenerator T α b μ) t (Measure.dirac x) := rfl

/-- `controlledProcessLaw T α b μ t x` is a probability measure for `0 ≤ t` and admissible `α`. -/
theorem isProbabilityMeasure_controlledProcessLaw {T : ℝ} {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_nonneg : ∀ x : S, ∀ m ∈ Convex.probSimplex S, 0 ≤ b x m)
    (hb_meas : ∀ x : S, Measurable (fun s ↦ b x (μ s))) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    IsProbabilityMeasure (controlledProcessLaw T α b μ t x) :=
  Matrix.isProbabilityMeasure_markovPathLaw
    (isLocallyIntegrableGenerator_controlledGenerator hα hμ hb_nonneg hb_meas) ht (Measure.dirac x)

/-- One-time observable expectation under `controlledProcessLaw T α b μ t x`. -/
theorem integral_eval_controlledProcessLaw {T : ℝ} {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_nonneg : ∀ x : S, ∀ m ∈ Convex.probSimplex S, 0 ≤ b x m)
    (hb_meas : ∀ x : S, Measurable (fun s ↦ b x (μ s))) {t : ℝ} (ht : 0 ≤ t) (x : S)
    (s : Set.Ici t) (φ : S → ℝ) :
    ∫ ω, φ (ω s) ∂(controlledProcessLaw T α b μ t x) =
      ∑ z : S, Matrix.markovEvolution (controlledGenerator T α b μ) t s.1 x z * φ z :=
  Matrix.integral_eval_markovPathLaw_dirac
    (isLocallyIntegrableGenerator_controlledGenerator hα hμ hb_nonneg hb_meas) ht x s φ

end ControlledGenerators

/-! ### 2. Simplex sup-norm, expected cost `J^μ`, value function `u^μ`, and Lemma 1 -/

section SimplexSupNorm

variable {S : Type*} [Fintype S]

/-- Uniform supremum norm `‖f‖_∞` of a function `f : S → EuclideanSpace ℝ S → ℝ` over `S` and the
probability simplex `Convex.probSimplex S`. -/
def simplexSupNorm (f : S → EuclideanSpace ℝ S → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : S, ∃ μ ∈ Convex.probSimplex S, r = |f x μ|}

/-- Definitional unfolding of `simplexSupNorm`. -/
theorem simplexSupNorm_def (f : S → EuclideanSpace ℝ S → ℝ) :
    simplexSupNorm f = sSup {r : ℝ | ∃ x : S, ∃ μ ∈ Convex.probSimplex S, r = |f x μ|} := rfl

/-- Nonnegativity of `simplexSupNorm`. -/
theorem simplexSupNorm_nonneg (f : S → EuclideanSpace ℝ S → ℝ) : 0 ≤ simplexSupNorm f :=
  simplexSupNorm_def f ▸ Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Pointwise bound `|f x μ| ≤ simplexSupNorm f` for bounded `f` and `μ ∈ Convex.probSimplex S`. -/
theorem abs_le_simplexSupNorm {f : S → EuclideanSpace ℝ S → ℝ}
    (hf : ∃ C : ℝ, ∀ x : S, ∀ μ ∈ Convex.probSimplex S, |f x μ| ≤ C)
    (x : S) {μ : EuclideanSpace ℝ S} (hμ : μ ∈ Convex.probSimplex S) :
    |f x μ| ≤ simplexSupNorm f := by
  obtain ⟨C, hC⟩ := hf
  exact simplexSupNorm_def f ▸
    le_csSup ⟨C, fun _ ⟨z, ν, hν, hr⟩ ↦ hr ▸ hC z ν hν⟩ ⟨x, μ, hμ, rfl⟩

/-- Upper bound criterion for `simplexSupNorm`. -/
theorem simplexSupNorm_le_of_forall {f : S → EuclideanSpace ℝ S → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ x : S, ∀ μ ∈ Convex.probSimplex S, |f x μ| ≤ C) :
    simplexSupNorm f ≤ C :=
  simplexSupNorm_def f ▸ Real.sSup_le (fun _ ⟨x, μ, hμ, hr⟩ ↦ hr ▸ hle x μ hμ) hC

/-- Continuity on `Convex.probSimplex S` implies uniform boundedness on `S × Convex.probSimplex S`.
-/
theorem exists_abs_le_of_continuousOn {f : S → EuclideanSpace ℝ S → ℝ}
    (hf : ∀ x : S, ContinuousOn (f x) (Convex.probSimplex S)) :
    ∃ C : ℝ, ∀ x : S, ∀ μ ∈ Convex.probSimplex S, |f x μ| ≤ C := by
  have hpair (x : S) : ∃ M : ℝ, 0 ≤ M ∧ ∀ μ ∈ Convex.probSimplex S, |f x μ| ≤ M := by
    obtain ⟨M₀, hM₀⟩ := (Convex.isCompact_probSimplex S).bddAbove_image (hf x).abs
    exact ⟨max M₀ 0, le_max_right M₀ 0, fun μ hμ ↦ (hM₀ ⟨μ, hμ, rfl⟩).trans (le_max_left M₀ 0)⟩
  choose M hM_nonneg hM_le using hpair
  exact ⟨∑ x : S, M x, fun x μ hμ ↦
    (hM_le x μ hμ).trans (Finset.single_le_sum (fun z _ ↦ hM_nonneg z) (Finset.mem_univ x))⟩

/-- Bundled regularity hypotheses on `(T, f, g, b, μ)` for optimal control and HJB verification:
`μ` maps `[0, T]` into `Convex.probSimplex S`, `b` is nonnegative on the simplex with measurable
and integrable composition along `μ`, and `f`, `g` are uniformly bounded on the simplex with
`f · (μ ·)` measurable. -/
structure IsBoundedControlFlow (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) : Prop where
  /-- Population trajectory stays in `Convex.probSimplex S` on `[0, T]`. -/
  mem_probSimplex : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S
  /-- Interaction rate `b` is nonnegative on `Convex.probSimplex S`. -/
  b_nonneg : ∀ z : S, ∀ m ∈ Convex.probSimplex S, 0 ≤ b z m
  /-- Composition `s ↦ b z (μ s)` is measurable for every `z : S`. -/
  b_measurable : ∀ z : S, Measurable (fun s ↦ b z (μ s))
  /-- Composition `s ↦ b z (μ s)` is integrable on `[0, T]` for every `z : S`. -/
  b_integrableOn : ∀ z : S, IntegrableOn (fun s ↦ b z (μ s)) (Set.Icc 0 T)
  /-- Composition `s ↦ f z (μ s)` is measurable for every `z : S`. -/
  f_measurable : ∀ z : S, Measurable (fun s ↦ f z (μ s))
  /-- Running cost `f` is uniformly bounded on `S × Convex.probSimplex S`. -/
  f_bdd : ∃ C : ℝ, ∀ z : S, ∀ m ∈ Convex.probSimplex S, |f z m| ≤ C
  /-- Terminal cost `g` is uniformly bounded on `S × Convex.probSimplex S`. -/
  g_bdd : ∃ C : ℝ, ∀ z : S, ∀ m ∈ Convex.probSimplex S, |g z m| ≤ C

/-- Integrability of `s ↦ f x (μ s)` on `[0, T]` under `IsBoundedControlFlow`. -/
theorem IsBoundedControlFlow.f_integrableOn {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} (hD : IsBoundedControlFlow T f g b μ) (x : S) :
    IntegrableOn (fun s ↦ f x (μ s)) (Set.Icc 0 T) := by
  refine (integrableOn_const (C := simplexSupNorm f) (hs := measure_Icc_lt_top.ne)).mono'
    (hD.f_measurable x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs]; exact abs_le_simplexSupNorm hD.f_bdd x (hD.mem_probSimplex s hs)

end SimplexSupNorm

section CostAndValue

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Integrability of `s ↦ ∑ z, P_{x,z}(t, s) φ(s, z)` on `[t, T]` when `φ(·, z)` is integrable. -/
theorem integrableOn_markovEvolution_mul_fun {T : ℝ} {a : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator a) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : S)
    {φ : ℝ → S → ℝ} (hφ_int : ∀ z : S, IntegrableOn (fun s ↦ φ s z) (Set.Icc t T)) :
    IntegrableOn (fun s ↦ ∑ z : S, Matrix.markovEvolution a t s x z * φ s z) (Set.Icc t T) := by
  refine integrable_finsetSum _ fun z _ ↦ ?_
  have hcont : ContinuousOn (fun s ↦ Matrix.markovEvolution a t s x z) (Set.Icc t T) :=
    (continuous_apply_apply x z).comp_continuousOn
      (Matrix.continuousOn_markovEvolution ha ht.1 ht.2)
  refine (hφ_int z).norm.mono'
    ((hcont.aestronglyMeasurable measurableSet_Icc).mul (hφ_int z).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hstoc := Matrix.isStochasticMatrix_markovEvolution ha ht.1 hs.1
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hstoc.nonneg x z)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (by linarith [Finset.single_le_sum (fun w _ ↦ hstoc.nonneg x w) (Finset.mem_univ z),
      hstoc.row_sum x])

/-- Interval integrability of the running cost expectation on `t..T`. -/
theorem intervalIntegrable_runningCost {T : ℝ} {a : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator a) {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) (ht : t ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ) :
    IntervalIntegrable (fun s ↦ ∑ z : S, Matrix.markovEvolution a t s x z * f z (μ s))
      volume t T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).2
    (integrableOn_markovEvolution_mul_fun ha ht x fun z ↦
      (hD.f_integrableOn z).mono_set (Set.Icc_subset_Icc_left ht.1))

/-- Upper bound on a stochastic-matrix weighted expectation from a pointwise upper bound. -/
theorem sum_markovEvolution_mul_le {a : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator a) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (x : S) {φ : S → ℝ} {C : ℝ} (hC : ∀ z : S, φ z ≤ C) :
    ∑ z : S, Matrix.markovEvolution a t s x z * φ z ≤ C := by
  have hstoc := Matrix.isStochasticMatrix_markovEvolution ha ht hts
  exact (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hC z) (hstoc.nonneg x z)).trans_eq
    (by rw [← Finset.sum_mul, hstoc.row_sum x, one_mul])

/-- Lower bound on a stochastic-matrix weighted expectation from a pointwise lower bound. -/
theorem le_sum_markovEvolution_mul {a : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator a) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (x : S) {φ : S → ℝ} {C : ℝ} (hC : ∀ z : S, C ≤ φ z) :
    C ≤ ∑ z : S, Matrix.markovEvolution a t s x z * φ z := by
  have hstoc := Matrix.isStochasticMatrix_markovEvolution ha ht hts
  exact (by rw [← Finset.sum_mul, hstoc.row_sum x, one_mul] :
    C = ∑ z : S, Matrix.markovEvolution a t s x z * C).trans_le
    (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hC z) (hstoc.nonneg x z))

/-- Expected cost functional `J^μ(t, x, α)` in `EReal`: control cost as an `ℝ≥0∞` Lebesgue integral
on `(t, T]`, plus the running state cost interval integral on `[t, T]` and terminal cost at `T`. -/
def expectedCostEReal (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (t : ℝ) (x : S) (α : ℝ → S → S → ℝ) : EReal :=
  ((∫⁻ s in Set.Ioc t T, ENNReal.ofReal (∑ z : S,
      Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * controlCost z (α s z))) :
      EReal) +
    ((∫ s in t..T, ∑ z : S,
        Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * f z (μ s) : ℝ) : EReal) +
    ((∑ z : S, Matrix.markovEvolution (controlledGenerator T α b μ) t T x z * g z (μ T) : ℝ) :
      EReal)

/-- Definitional unfolding of `expectedCostEReal`. -/
theorem expectedCostEReal_def (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (t : ℝ) (x : S) (α : ℝ → S → S → ℝ) :
    expectedCostEReal T f g b μ t x α =
      ((∫⁻ s in Set.Ioc t T, ENNReal.ofReal (∑ z : S,
          Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * controlCost z (α s z))) :
          EReal) +
        ((∫ s in t..T, ∑ z : S,
            Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * f z (μ s) : ℝ) : EReal) +
        ((∑ z : S, Matrix.markovEvolution (controlledGenerator T α b μ) t T x z * g z (μ T) : ℝ) :
          EReal) := rfl

/-- Real-valued expected cost `J^μ(t, x, α) = (expectedCostEReal T f g b μ t x α).toReal`. -/
def expectedCost (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (t : ℝ) (x : S) (α : ℝ → S → S → ℝ) : ℝ :=
  (expectedCostEReal T f g b μ t x α).toReal

/-- Definitional unfolding of `expectedCost`. -/
theorem expectedCost_def (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (t : ℝ) (x : S) (α : ℝ → S → S → ℝ) :
    expectedCost T f g b μ t x α = (expectedCostEReal T f g b μ t x α).toReal := rfl

/-- When the running control cost is integrable on `(t, T]`, `expectedCostEReal` coincides with the
coercion of the sum of the real integrals and terminal expectation. -/
theorem expectedCostEReal_eq_real {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} {x : S} {α : ℝ → S → S → ℝ} (ht : t ∈ Set.Icc 0 T)
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_nonneg : ∀ z : S, ∀ m ∈ Convex.probSimplex S, 0 ≤ b z m)
    (hb_meas : ∀ z : S, Measurable (fun s ↦ b z (μ s)))
    (hc_int : IntegrableOn (fun s ↦ ∑ z : S,
      Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * controlCost z (α s z))
      (Set.Ioc t T)) :
    expectedCostEReal T f g b μ t x α =
      (((∫ s in t..T, ∑ z : S, Matrix.markovEvolution (controlledGenerator T α b μ) t s x z *
            controlCost z (α s z)) +
          (∫ s in t..T, ∑ z : S, Matrix.markovEvolution (controlledGenerator T α b μ) t s x z *
            f z (μ s)) +
          ∑ z : S, Matrix.markovEvolution (controlledGenerator T α b μ) t T x z * g z (μ T) : ℝ) :
        EReal) := by
  have ha := isLocallyIntegrableGenerator_controlledGenerator hα hμ hb_nonneg hb_meas
  have hc_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc t T)] (fun s ↦ ∑ z : S,
      Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * controlCost z (α s z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg
      ((Matrix.isStochasticMatrix_markovEvolution ha ht.1 hs.1.le).nonneg x z)
      (controlCost_nonneg z (α s z))
  rw [expectedCostEReal_def, intervalIntegral.integral_of_le ht.2,
    ← ofReal_integral_eq_lintegral_ofReal hc_int hc_nn, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae hc_nn), ← intervalIntegral.integral_of_le ht.2,
    ← EReal.coe_add, ← EReal.coe_add]

/-- Real-valued formula for `expectedCost` when the running control cost is integrable on `(t, T]`.
-/
theorem expectedCost_eq_real {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} {x : S} {α : ℝ → S → S → ℝ} (ht : t ∈ Set.Icc 0 T)
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_nonneg : ∀ z : S, ∀ m ∈ Convex.probSimplex S, 0 ≤ b z m)
    (hb_meas : ∀ z : S, Measurable (fun s ↦ b z (μ s)))
    (hc_int : IntegrableOn (fun s ↦ ∑ z : S,
      Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * controlCost z (α s z))
      (Set.Ioc t T)) :
    expectedCost T f g b μ t x α =
      (∫ s in t..T, ∑ z : S,
        Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * controlCost z (α s z)) +
      (∫ s in t..T, ∑ z : S,
        Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * f z (μ s)) +
      ∑ z : S, Matrix.markovEvolution (controlledGenerator T α b μ) t T x z * g z (μ T) := by
  rw [expectedCost_def, expectedCostEReal_eq_real ht hα hμ hb_nonneg hb_meas hc_int,
    EReal.toReal_coe]

/-- A feedback control that is uniformly bounded on `[0, T]` has integrable running control cost on
`(t, T]`. -/
theorem integrableOn_controlCost_of_bdd {T : ℝ} {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S)
    (ht : t ∈ Set.Icc 0 T) (hα : IsAdmissibleFeedback T b μ α)
    (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_nonneg : ∀ z : S, ∀ m ∈ Convex.probSimplex S, 0 ≤ b z m)
    (hb_meas : ∀ z : S, Measurable (fun s ↦ b z (μ s)))
    {M : ℝ} (hM : ∀ s ∈ Set.Icc 0 T, ∀ z y : S, y ≠ z → |α s z y| ≤ M) :
    IntegrableOn (fun s ↦ ∑ z : S, Matrix.markovEvolution (controlledGenerator T α b μ) t s x z *
      controlCost z (α s z)) (Set.Ioc t T) := by
  refine (integrableOn_markovEvolution_mul_fun
    (isLocallyIntegrableGenerator_controlledGenerator hα hμ hb_nonneg hb_meas) ht x
    fun z ↦ ?_).mono_set Set.Ioc_subset_Icc_self
  have hm : Measurable (fun s ↦ controlCost z (α s z)) := by
    simp_rw [controlCost_def]
    exact measurable_const.mul (Finset.measurable_sum _ fun y hy ↦
      (hα.measurable_offDiag (Finset.ne_of_mem_erase hy)).pow_const 2)
  refine (integrableOn_const (C := (1 / 2 : ℝ) * (Fintype.card S : ℝ) * max M 0 ^ 2)
    (hs := measure_Icc_lt_top.ne)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (controlCost_nonneg z (α s z)), controlCost_def]
  have hsum_le : ∑ y ∈ Finset.univ.erase z, (α s z y) ^ 2 ≤
      (Fintype.card S : ℝ) * max M 0 ^ 2 :=
    (Finset.sum_le_sum fun y hy ↦ (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) ((hM s ⟨ht.1.trans hs.1, hs.2⟩ z y
        (Finset.ne_of_mem_erase hy)).trans (le_max_left M 0)) 2)).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast Finset.card_erase_le)
  linarith [mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]

section PathSpaceBridge

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma intervalIntegral_markovEvolution_eq_path {T : ℝ} {α : ℝ → S → S → ℝ}
    {b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S)
    (ht : t ∈ Set.Icc 0 T) (hα : IsAdmissibleFeedback T b μ α)
    (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_nonneg : ∀ z : S, ∀ m ∈ Convex.probSimplex S, 0 ≤ b z m)
    (hb_meas : ∀ z : S, Measurable (fun s ↦ b z (μ s))) (φ : ℝ → S → ℝ) :
    (∫ s in t..T, ∑ z : S, Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * φ s z) =
      ∫ s in t..T, ∫ ω, (if h : t ≤ s then φ s (ω ⟨s, h⟩) else 0)
        ∂(controlledProcessLaw T α b μ t x) := by
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le ht.2] at hs; have hts : t ≤ s := hs.1.le
  rw [show (fun ω : (∀ _ : Set.Ici t, S) ↦ if h : t ≤ s then φ s (ω ⟨s, h⟩) else 0) =
      fun ω ↦ φ s (ω ⟨s, hts⟩) from funext fun _ ↦ dite_eq_left hts,
    integral_eval_controlledProcessLaw hα hμ hb_nonneg hb_meas ht.1 x ⟨s, hts⟩ (φ s)]

/-- Path-space integral representation of `expectedCostEReal` in terms of `controlledProcessLaw`.
-/
theorem expectedCostEReal_eq_pathIntegral {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} {x : S} {α : ℝ → S → S → ℝ} (ht : t ∈ Set.Icc 0 T)
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_nonneg : ∀ z : S, ∀ m ∈ Convex.probSimplex S, 0 ≤ b z m)
    (hb_meas : ∀ z : S, Measurable (fun s ↦ b z (μ s))) :
    expectedCostEReal T f g b μ t x α =
      ((∫⁻ s in Set.Ioc t T, ENNReal.ofReal (∫ ω,
          (if h : t ≤ s then controlCost (ω ⟨s, h⟩) (α s (ω ⟨s, h⟩)) else 0)
            ∂(controlledProcessLaw T α b μ t x))) : EReal) +
        ((∫ s in t..T, ∫ ω, (if h : t ≤ s then f (ω ⟨s, h⟩) (μ s) else 0)
            ∂(controlledProcessLaw T α b μ t x) : ℝ) : EReal) +
        ((∫ ω, g (ω ⟨T, ht.2⟩) (μ T) ∂(controlledProcessLaw T α b μ t x) : ℝ) : EReal) := by
  rw [expectedCostEReal_def, show ∫⁻ s in Set.Ioc t T, ENNReal.ofReal (∑ z : S,
        Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * controlCost z (α s z)) =
      ∫⁻ s in Set.Ioc t T, ENNReal.ofReal (∫ ω,
        (if h : t ≤ s then controlCost (ω ⟨s, h⟩) (α s (ω ⟨s, h⟩)) else 0)
          ∂(controlledProcessLaw T α b μ t x)) from
    setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have hts : t ≤ s := hs.1.le
      rw [show (fun ω : (∀ _ : Set.Ici t, S) ↦
          if h : t ≤ s then controlCost (ω ⟨s, h⟩) (α s (ω ⟨s, h⟩)) else 0) =
          fun ω ↦ controlCost (ω ⟨s, hts⟩) (α s (ω ⟨s, hts⟩)) from funext fun _ ↦ dite_eq_left hts,
        integral_eval_controlledProcessLaw hα hμ hb_nonneg hb_meas ht.1 x
          ⟨s, hts⟩ (fun z ↦ controlCost z (α s z))],
    intervalIntegral_markovEvolution_eq_path x ht hα hμ hb_nonneg hb_meas (fun s z ↦ f z (μ s)),
    (integral_eval_controlledProcessLaw hα hμ hb_nonneg hb_meas ht.1 x
      ⟨T, ht.2⟩ (fun z ↦ g z (μ T))).symm]

/-- Path-space integral representation of `expectedCost` when the running control cost is
integrable on `(t, T]`. -/
theorem expectedCost_eq_pathIntegral {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} {x : S} {α : ℝ → S → S → ℝ} (ht : t ∈ Set.Icc 0 T)
    (hα : IsAdmissibleFeedback T b μ α) (hμ : ∀ s ∈ Set.Icc 0 T, μ s ∈ Convex.probSimplex S)
    (hb_nonneg : ∀ z : S, ∀ m ∈ Convex.probSimplex S, 0 ≤ b z m)
    (hb_meas : ∀ z : S, Measurable (fun s ↦ b z (μ s)))
    (hc_int : IntegrableOn (fun s ↦ ∑ z : S,
      Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * controlCost z (α s z))
      (Set.Ioc t T)) :
    expectedCost T f g b μ t x α =
      (∫ s in t..T, ∫ ω, (if h : t ≤ s then controlCost (ω ⟨s, h⟩) (α s (ω ⟨s, h⟩)) else 0)
        ∂(controlledProcessLaw T α b μ t x)) +
        (∫ s in t..T, ∫ ω, (if h : t ≤ s then f (ω ⟨s, h⟩) (μ s) else 0)
            ∂(controlledProcessLaw T α b μ t x)) +
        ∫ ω, g (ω ⟨T, ht.2⟩) (μ T) ∂(controlledProcessLaw T α b μ t x) := by
  rw [expectedCost_eq_real ht hα hμ hb_nonneg hb_meas hc_int,
    intervalIntegral_markovEvolution_eq_path x ht hα hμ hb_nonneg hb_meas
      (fun s z ↦ controlCost z (α s z)),
    intervalIntegral_markovEvolution_eq_path x ht hα hμ hb_nonneg hb_meas (fun s z ↦ f z (μ s)),
    (integral_eval_controlledProcessLaw hα hμ hb_nonneg hb_meas ht.1 x
      ⟨T, ht.2⟩ (fun z ↦ g z (μ T))).symm]

end PathSpaceBridge

/-- Value function `u^μ(t, x) = inf_α J^μ(t, x, α)` over all admissible feedback controls `α`. -/
def valueFun (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (t : ℝ) (x : S) : ℝ :=
  (sInf {c : EReal | ∃ α, IsAdmissibleFeedback T b μ α ∧
    c = expectedCostEReal T f g b μ t x α}).toReal

/-- Definitional unfolding of `valueFun`. -/
theorem valueFun_def (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (t : ℝ) (x : S) :
    valueFun T f g b μ t x = (sInf {c : EReal | ∃ α, IsAdmissibleFeedback T b μ α ∧
      c = expectedCostEReal T f g b μ t x α}).toReal := rfl

/-- The identically zero control `α = 0` is admissible whenever `s ↦ b x (μ s)` is integrable
on `[0, T]` for every `x : S`. -/
theorem zero_isAdmissibleFeedback {T : ℝ} {b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S}
    (hb_int : ∀ x : S, IntegrableOn (fun s ↦ b x (μ s)) (Set.Icc 0 T)) :
    IsAdmissibleFeedback T b μ 0 := by
  refine isAdmissibleFeedback_iff.2 ⟨fun _ _ _ ↦ measurable_const, fun _ _ _ _ _ ↦ le_rfl, ?_⟩
  simp_rw [totalOffDiagRate_controlledMatrix]
  exact integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun _ _ ↦
    integrableOn_zero.add (hb_int x)

private lemma running_add_terminal_abs_le {T : ℝ} {a : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator a) {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) (ht : t ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ) :
    |(∫ s in t..T, ∑ z : S, Matrix.markovEvolution a t s x z * f z (μ s)) +
        ∑ z : S, Matrix.markovEvolution a t T x z * g z (μ T)| ≤
      T * simplexSupNorm f + simplexSupNorm g := by
  have hrun_ii := intervalIntegrable_runningCost ha x ht hD
  have hrun_hi := intervalIntegral.integral_mono_on ht.2 hrun_ii intervalIntegrable_const
    fun s hs ↦ sum_markovEvolution_mul_le ha ht.1 hs.1 x fun z ↦
      (le_abs_self _).trans
        (abs_le_simplexSupNorm hD.f_bdd z (hD.mem_probSimplex s ⟨ht.1.trans hs.1, hs.2⟩))
  have hrun_lo := intervalIntegral.integral_mono_on ht.2 intervalIntegrable_const hrun_ii
    fun s hs ↦ le_sum_markovEvolution_mul ha ht.1 hs.1 x fun z ↦
      neg_le_of_abs_le
        (abs_le_simplexSupNorm hD.f_bdd z (hD.mem_probSimplex s ⟨ht.1.trans hs.1, hs.2⟩))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hrun_hi hrun_lo
  have hT_mem : μ T ∈ Convex.probSimplex S := hD.mem_probSimplex T ⟨ht.1.trans ht.2, le_rfl⟩
  have hterm_hi := sum_markovEvolution_mul_le ha ht.1 ht.2 x fun z ↦
    (le_abs_self _).trans (abs_le_simplexSupNorm hD.g_bdd z hT_mem)
  have hterm_lo := le_sum_markovEvolution_mul ha ht.1 ht.2 x fun z ↦
    neg_le_of_abs_le (abs_le_simplexSupNorm hD.g_bdd z hT_mem)
  exact abs_le.2 ⟨by nlinarith [ht.1, simplexSupNorm_nonneg f],
    by nlinarith [ht.1, simplexSupNorm_nonneg f]⟩

/-- Uniform lower bound `-(T * ‖f‖_∞ + ‖g‖_∞) ≤ expectedCostEReal T f g b μ t x α` for any
admissible feedback `α`. -/
theorem expectedCostEReal_ge_neg_bound {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) {α : ℝ → S → S → ℝ} (ht : t ∈ Set.Icc 0 T)
    (hα : IsAdmissibleFeedback T b μ α) (hD : IsBoundedControlFlow T f g b μ) :
    ((-(T * simplexSupNorm f + simplexSupNorm g) : ℝ) : EReal) ≤
      expectedCostEReal T f g b μ t x α := by
  have ha := isLocallyIntegrableGenerator_controlledGenerator hα hD.mem_probSimplex hD.b_nonneg
    hD.b_measurable
  have hbd := (abs_le.1 (running_add_terminal_abs_le ha x ht hD)).1
  rw [expectedCostEReal_def]
  exact (show ((-(T * simplexSupNorm f + simplexSupNorm g) : ℝ) : EReal) ≤ (0 : EReal) +
      ((∫ s in t..T, ∑ z : S,
        Matrix.markovEvolution (controlledGenerator T α b μ) t s x z * f z (μ s) : ℝ) : EReal) +
      ((∑ z : S, Matrix.markovEvolution (controlledGenerator T α b μ) t T x z * g z (μ T) : ℝ) :
        EReal) by rw [zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith).trans
    (add_le_add (add_le_add (EReal.coe_ennreal_nonneg _) le_rfl) le_rfl)

/-- Upper bound `expectedCostEReal T f g b μ t x 0 ≤ T * ‖f‖_∞ + ‖g‖_∞` at the zero control. -/
theorem expectedCostEReal_zero_le_bound {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) (ht : t ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ) :
    expectedCostEReal T f g b μ t x 0 ≤
      ((T * simplexSupNorm f + simplexSupNorm g : ℝ) : EReal) := by
  have h0 := zero_isAdmissibleFeedback hD.b_integrableOn
  have ha := isLocallyIntegrableGenerator_controlledGenerator h0 hD.mem_probSimplex hD.b_nonneg
    hD.b_measurable
  have hctrl0 : ∀ s, (∑ z : S, Matrix.markovEvolution (controlledGenerator T 0 b μ) t s x z *
      controlCost z ((0 : ℝ → S → S → ℝ) s z)) = 0 :=
    fun s ↦ Finset.sum_eq_zero fun z _ ↦ by simp [controlCost_def]
  rw [expectedCostEReal_eq_real ht h0 hD.mem_probSimplex hD.b_nonneg hD.b_measurable
    (by simp_rw [hctrl0]; exact integrableOn_zero), EReal.coe_le_coe_iff]
  simp_rw [hctrl0]; rw [intervalIntegral.integral_zero, zero_add]
  exact (abs_le.1 (running_add_terminal_abs_le ha x ht hD)).2

/-- Real-valued upper bound `expectedCost T f g b μ t x 0 ≤ T * ‖f‖_∞ + ‖g‖_∞`. -/
theorem expectedCost_zero_le_bound {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) (ht : t ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ) :
    expectedCost T f g b μ t x 0 ≤ T * simplexSupNorm f + simplexSupNorm g := by
  have hge := expectedCostEReal_ge_neg_bound x ht (zero_isAdmissibleFeedback hD.b_integrableOn) hD
  have hle := expectedCostEReal_zero_le_bound x ht hD
  rw [expectedCost_def]
  rwa [← EReal.coe_toReal (x := expectedCostEReal T f g b μ t x 0)
    (fun htop ↦ EReal.coe_ne_top _ (top_le_iff.1 (htop ▸ hle)))
    (fun hbot ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (hbot ▸ hge))), EReal.coe_le_coe_iff] at hle

private lemma valueFun_sInf_bounds {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) (ht : t ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ) :
    ((-(T * simplexSupNorm f + simplexSupNorm g) : ℝ) : EReal) ≤
        sInf {c : EReal | ∃ α, IsAdmissibleFeedback T b μ α ∧
          c = expectedCostEReal T f g b μ t x α} ∧
      sInf {c : EReal | ∃ α, IsAdmissibleFeedback T b μ α ∧
          c = expectedCostEReal T f g b μ t x α} ≤
        ((T * simplexSupNorm f + simplexSupNorm g : ℝ) : EReal) :=
  ⟨le_sInf fun _ ⟨_, hα, h⟩ ↦ h ▸ expectedCostEReal_ge_neg_bound x ht hα hD,
    (sInf_le (show expectedCostEReal T f g b μ t x 0 ∈
      {c : EReal | ∃ α, IsAdmissibleFeedback T b μ α ∧ c = expectedCostEReal T f g b μ t x α} from
      ⟨0, zero_isAdmissibleFeedback hD.b_integrableOn, rfl⟩)).trans
      (expectedCostEReal_zero_le_bound x ht hD)⟩

/-- Coercion identity `(valueFun T f g b μ t x : EReal) = sInf ...` when the cost set is bounded
below and inhabited. -/
theorem coe_valueFun_eq_sInf {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} {x : S} (ht : t ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ) :
    ((valueFun T f g b μ t x : ℝ) : EReal) =
      sInf {c : EReal | ∃ α, IsAdmissibleFeedback T b μ α ∧
        c = expectedCostEReal T f g b μ t x α} := by
  obtain ⟨hlo, hhi⟩ := valueFun_sInf_bounds x ht hD
  rw [valueFun_def, EReal.coe_toReal
    (fun htop ↦ EReal.coe_ne_top _ (top_le_iff.1 (htop ▸ hhi)))
    (fun hbot ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (hbot ▸ hlo)))]

/-- Minimality of `valueFun` against `expectedCostEReal` for every admissible control `α`. -/
theorem valueFun_le_expectedCostEReal {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) {α : ℝ → S → S → ℝ} (ht : t ∈ Set.Icc 0 T)
    (hα : IsAdmissibleFeedback T b μ α) (hD : IsBoundedControlFlow T f g b μ) :
    ((valueFun T f g b μ t x : ℝ) : EReal) ≤ expectedCostEReal T f g b μ t x α := by
  rw [coe_valueFun_eq_sInf ht hD]; exact sInf_le ⟨α, hα, rfl⟩

/-- Minimality of `valueFun` against `expectedCost` for every admissible control `α` with finite
expected cost (`expectedCostEReal T f g b μ t x α ≠ ⊤`). -/
theorem valueFun_le_expectedCost {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} {x : S} {α : ℝ → S → S → ℝ} (ht : t ∈ Set.Icc 0 T)
    (hα : IsAdmissibleFeedback T b μ α) (hD : IsBoundedControlFlow T f g b μ)
    (hfin : expectedCostEReal T f g b μ t x α ≠ ⊤) :
    valueFun T f g b μ t x ≤ expectedCost T f g b μ t x α := by
  have hge := expectedCostEReal_ge_neg_bound x ht hα hD
  have hle := valueFun_le_expectedCostEReal x ht hα hD
  rw [expectedCost_def]
  rwa [← EReal.coe_toReal hfin (fun hbot ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (hbot ▸ hge))),
    EReal.coe_le_coe_iff] at hle

/-- Uniform pointwise bound on `|valueFun T f g b μ t x|` for `t ∈ [0, T]`. -/
theorem abs_valueFun_le {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} {x : S} (ht : t ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ) :
    |valueFun T f g b μ t x| ≤ T * simplexSupNorm f + simplexSupNorm g := by
  obtain ⟨hlo, hhi⟩ := valueFun_sInf_bounds x ht hD
  rw [← coe_valueFun_eq_sInf ht hD, EReal.coe_le_coe_iff] at hlo hhi
  exact abs_le.2 ⟨hlo, hhi⟩

/-- Time-horizon uniform discrete gradient estimate (Lemma 1):
`gradSupNorm T (valueFun T f g b μ) ≤ 2 * (T * simplexSupNorm f + simplexSupNorm g)`. -/
theorem gradSupNorm_valueFun_le {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} (hT : 0 ≤ T) (hD : IsBoundedControlFlow T f g b μ) :
    gradSupNorm T (valueFun T f g b μ) ≤ 2 * (T * simplexSupNorm f + simplexSupNorm g) := by
  have hC : 0 ≤ 2 * (T * simplexSupNorm f + simplexSupNorm g) := by
    have h1 := mul_nonneg hT (simplexSupNorm_nonneg f); linarith [simplexSupNorm_nonneg g]
  refine gradSupNorm_le_of_forall hC fun t ht x y ↦ ?_
  rw [finDiff_def]
  have hy := abs_valueFun_le (x := y) ht hD
  have hx := abs_valueFun_le (x := x) ht hD
  exact (abs_sub _ _).trans (by linarith)

end CostAndValue

end Papers.arxiv_2607_22537
