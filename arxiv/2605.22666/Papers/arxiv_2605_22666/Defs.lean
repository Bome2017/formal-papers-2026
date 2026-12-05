module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Balázs Szegedy,
"Holographic functions and neural networks", arXiv:2605.22666 (v1),
https://arxiv.org/abs/2605.22666. Original paper copyright (c) 2026 Balázs Szegedy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Order.Extension.Linear

/-!
# Foundations for Holographic Fuzzy Boolean Functions, Bounded Polynomials, and Neural DAGs

Foundational definitions and structural APIs for fuzzy Boolean functions
$f : \{0, 1\}^n \to [0, 1]$, $(k, \varepsilon)$-holography and identically sampled holography,
qualitative implication and equivalence of two-parameter complexity properties, coordinate linear
forms and the $\ell^1$-norm on multivariate polynomials, the $(K, \varepsilon)$-polynomial
property, clipped activations $\chi$ and $\psi$, directed acyclic neural networks (`NeuralDAG`)
and their bounded-Lipschitz complexity, and the $(K, \varepsilon)$-bounded neural-network
property.

## Main declarations

- **Fuzzy Boolean cube (`BooleanFunction`)**: `BooleanFunction.boolToReal`,
  `BooleanFunction.IsFuzzyBoolean`, `BooleanFunction.norm_sub_le_iff`.
- **Holographic property and finite product measures (`BooleanFunction`)**:
  `BooleanFunction.IsHolographic`, `BooleanFunction.IsIdSampledHolographic`,
  `BooleanFunction.isHolographic_iff_forall_iIndepFun`,
  `BooleanFunction.measureReal_pi_singleton`, `BooleanFunction.measureReal_pi_eq_sum`,
  `BooleanFunction.integral_pi_fintype`, `BooleanFunction.probMeasureOfWeights`.
- **Qualitative complexity equivalence (`BooleanFunction`)**:
  `BooleanFunction.QualitativelyImplies`, `BooleanFunction.QualitativelyEquivalent`.
- **Linear coordinate forms and polynomial property (`BooleanFunction`)**:
  `BooleanFunction.coordLinearForm`, `BooleanFunction.mvPolyL1Norm`,
  `BooleanFunction.HasPolynomialProperty`.
- **Clipped activations and neural DAGs (`NeuralNetwork`, `BooleanFunction`)**:
  `NeuralNetwork.clipIcc`, `NeuralNetwork.clipSq`, `NeuralNetwork.NeuralDAG`,
  `NeuralNetwork.NeuralDAG.Edge`, `NeuralNetwork.NeuralDAG.NonInputEdge`,
  `NeuralNetwork.NeuralDAG.IsAcyclic`, `NeuralNetwork.NeuralDAG.IsAcyclic.exists_equiv_fin_lt`,
  `NeuralNetwork.NeuralDAG.evalVertex`, `NeuralNetwork.NeuralDAG.evalReal`,
  `NeuralNetwork.NeuralDAG.eval`, `NeuralNetwork.NeuralDAG.reindex`,
  `NeuralNetwork.NeuralDAG.IsBoundedLipschitz`, `NeuralNetwork.NeuralDAG.HasComplexityLe`,
  `BooleanFunction.HasBoundedNNProperty`, `BooleanFunction.hasBoundedNNProperty_iff_norm_sub_le`.

## Source correspondence

- `holoarxiv.tex` (`arXiv:2605.22666v1`):
  - Section 1 (fuzzy Boolean cube): `BooleanFunction.boolToReal`,
    `BooleanFunction.IsFuzzyBoolean`, `BooleanFunction.norm_sub_le_iff`.
  - Section 1 (Holographic functions): `BooleanFunction.IsHolographic`,
    `BooleanFunction.isHolographic_iff_forall_iIndepFun`.
  - Section 7 (`Identically sampled holography`): `BooleanFunction.IsIdSampledHolographic`,
    `BooleanFunction.IsIdSampledHolographic.isHolographic`.
  - Section 1: `BooleanFunction.QualitativelyImplies`,
    `BooleanFunction.QualitativelyEquivalent`.
  - Section 1 (`Polynomial property`): `BooleanFunction.coordLinearForm`,
    `BooleanFunction.mvPolyL1Norm`, `BooleanFunction.HasPolynomialProperty`.
  - Section 4:
    `NeuralNetwork.clipIcc`, `NeuralNetwork.clipSq`, `NeuralNetwork.abs_sub_clipIcc_le`.
  - Section 1 (`Bounded Lipschitz neural networks`, `Bounded neural-network property`):
    `NeuralNetwork.NeuralDAG`, `NeuralNetwork.NeuralDAG.IsAcyclic`,
    `NeuralNetwork.NeuralDAG.eval`, `NeuralNetwork.NeuralDAG.IsBoundedLipschitz`,
    `NeuralNetwork.NeuralDAG.HasComplexityLe`, `BooleanFunction.HasBoundedNNProperty`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace BooleanFunction

open scoped BigOperators

/-! ### Bit-to-Real Encoding and Fuzzy Boolean Functions -/

section FuzzyBoolean

/-- Real indicator encoding of a Boolean bit (`true ↦ 1`, `false ↦ 0`). -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

lemma boolToReal_def (b : Bool) : boolToReal b = if b then 1 else 0 := rfl

@[simp, grind =]
lemma boolToReal_true : boolToReal true = 1 := rfl

@[simp, grind =]
lemma boolToReal_false : boolToReal false = 0 := rfl

/-- `boolToReal` is always nonnegative. -/
lemma boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> norm_num

/-- `boolToReal` is at most `1`. -/
lemma boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> norm_num

/-- `boolToReal` takes values in `[0, 1]`. -/
lemma boolToReal_mem_Icc (b : Bool) : boolToReal b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨boolToReal_nonneg b, boolToReal_le_one b⟩

/-- `boolToReal b` equals the real cast of `b.toNat`. -/
lemma boolToReal_eq_natCast_toNat (b : Bool) : boolToReal b = (b.toNat : ℝ) := by
  cases b <;> simp

/-- `boolToReal b = 1` if and only if `b = true`. -/
lemma boolToReal_eq_one_iff (b : Bool) : boolToReal b = 1 ↔ b = true := by
  cases b <;> norm_num

/-- `boolToReal b = 0` if and only if `b = false`. -/
lemma boolToReal_eq_zero_iff (b : Bool) : boolToReal b = 0 ↔ b = false := by
  cases b <;> norm_num

/-- A function `f : (Fin n → Bool) → ℝ` is fuzzy Boolean if all its values lie in `[0, 1]`. -/
def IsFuzzyBoolean {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x, f x ∈ Set.Icc (0 : ℝ) 1

lemma isFuzzyBoolean_def {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    IsFuzzyBoolean f = (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) := rfl

@[simp, grind =]
lemma isFuzzyBoolean_iff {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    IsFuzzyBoolean f ↔ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Values of a fuzzy Boolean function are nonnegative. -/
lemma IsFuzzyBoolean.nonneg {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsFuzzyBoolean f)
    (x : Fin n → Bool) : 0 ≤ f x :=
  (hf x).1

/-- Values of a fuzzy Boolean function are at most `1`. -/
lemma IsFuzzyBoolean.le_one {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsFuzzyBoolean f)
    (x : Fin n → Bool) : f x ≤ 1 :=
  (hf x).2

/-- The distance between a fuzzy Boolean function value and any number in `[0, 1]` is at
most `1`. -/
lemma IsFuzzyBoolean.abs_sub_le_one {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsFuzzyBoolean f)
    (x : Fin n → Bool) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : |f x - y| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [hf.nonneg x, hf.le_one x, hy.1, hy.2]

/-- Any constant function taking a value in `[0, 1]` is fuzzy Boolean. -/
lemma isFuzzyBoolean_const {n : ℕ} {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    IsFuzzyBoolean (fun _ : Fin n → Bool ↦ c) :=
  fun _ ↦ hc

/-- Each real-valued coordinate projection `x ↦ boolToReal (x i)` is fuzzy Boolean. -/
lemma isFuzzyBoolean_coord {n : ℕ} (i : Fin n) :
    IsFuzzyBoolean (fun x : Fin n → Bool ↦ boolToReal (x i)) :=
  fun x ↦ boolToReal_mem_Icc (x i)

/-- Equivalence between the sup-norm bound `‖f - g‖ ≤ ε` and the pointwise bound
`∀ x, |f x - g x| ≤ ε` on `(Fin n → Bool) → ℝ` when `0 ≤ ε`. -/
lemma norm_sub_le_iff {n : ℕ} {f g : (Fin n → Bool) → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    ‖f - g‖ ≤ ε ↔ ∀ x, |f x - g x| ≤ ε := by
  simpa [Real.norm_eq_abs] using pi_norm_le_iff_of_nonneg (x := f - g) hε

end FuzzyBoolean

/-! ### Finite Product Measure Helpers and Holographic Functions -/

section ProductMeasures

/-- For a finite product of `SigmaFinite` measures `μ`, the real measure of a singleton `{s}` is
the product of the coordinate singleton measures. -/
lemma measureReal_pi_singleton {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, MeasureTheory.Measure (α i))
    [∀ i, MeasureTheory.SigmaFinite (μ i)] (s : ∀ i, α i) :
    (MeasureTheory.Measure.pi μ).real {s} = ∏ i : ι, (μ i).real {s i} := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

/-- For a finite product of `SigmaFinite` measures `μ` on finite measurable spaces, the real
measure of any set `A` equals the sum over `s` in `A` of the product weights
`∏ i, (μ i).real {s i}`. -/
lemma measureReal_pi_eq_sum {ι : Type*} [Fintype ι] {α : ι → Type*}
    [Fintype (∀ i, α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    (μ : ∀ i, MeasureTheory.Measure (α i)) [∀ i, MeasureTheory.SigmaFinite (μ i)]
    (A : Set (∀ i, α i)) :
    (MeasureTheory.Measure.pi μ).real A =
      ∑ s : ∀ i, α i, A.indicator (fun s ↦ ∏ i : ι, (μ i).real {s i}) s := by
  classical
  have hA : A = ((Finset.univ.filter (· ∈ A) : Finset (∀ i, α i)) : Set (∀ i, α i)) := by
    ext s
    simp
  conv_lhs => rw [hA]
  rw [← MeasureTheory.sum_measureReal_singleton (Finset.univ.filter (· ∈ A)),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s ∈ A
  · simp [hs, measureReal_pi_singleton]
  · simp [hs]

/-- The Bochner integral of any function `g` on a finite product space against `Measure.pi μ`
equals the finite sum of `(∏ i, (μ i).real {s i}) • g s`. -/
theorem integral_pi_fintype {ι : Type*} [Fintype ι] {α : ι → Type*}
    [Fintype (∀ i, α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : ∀ i, MeasureTheory.Measure (α i)) [∀ i, MeasureTheory.IsFiniteMeasure (μ i)]
    (g : (∀ i, α i) → E) :
    ∫ s, g s ∂MeasureTheory.Measure.pi μ =
      ∑ s : ∀ i, α i, (∏ i : ι, (μ i).real {s i}) • g s := by
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [measureReal_pi_singleton]

/-- Construct a probability measure on a finite measurable space `α` from nonnegative real
weights summing to `1`. -/
def probMeasureOfWeights {α : Type*} [Fintype α] [MeasurableSpace α]
    (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1) :
    MeasureTheory.Measure α :=
  (PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw_nonneg a), hw_sum,
      ENNReal.ofReal_one])).toMeasure

lemma probMeasureOfWeights_def {α : Type*} [Fintype α] [MeasurableSpace α]
    (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1) :
    probMeasureOfWeights w hw_nonneg hw_sum =
      (PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw_nonneg a), hw_sum,
          ENNReal.ofReal_one])).toMeasure := rfl

/-- `probMeasureOfWeights` is a probability measure. -/
instance instIsProbabilityMeasureProbMeasureOfWeights {α : Type*} [Fintype α]
    [MeasurableSpace α] (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1) :
    MeasureTheory.IsProbabilityMeasure (probMeasureOfWeights w hw_nonneg hw_sum) :=
  PMF.toMeasure.isProbabilityMeasure _

@[simp]
lemma probMeasureOfWeights_real_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a, w a = 1) (a : α) :
    (probMeasureOfWeights w hw_nonneg hw_sum).real {a} = w a := by
  rw [probMeasureOfWeights_def, MeasureTheory.measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nonneg a)]

end ProductMeasures

section Holographic

/-- A function `f : (Fin n → Bool) → ℝ` is `(k, ε)`-holographic if there exist sampling
probability measures `μ₁, ..., μₖ` on `Fin n` and `[0, 1]`-valued test functions `fs` such
that for every `x`, under `Measure.pi μ`, the recovered estimate `fs s (x ∘ s)` lies within
`ε` of `f x` with probability at least `1 - ε`. -/
def IsHolographic (k : ℕ) (ε : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∃ (μ : Fin k → MeasureTheory.Measure (Fin n))
    (_ : ∀ j, MeasureTheory.IsProbabilityMeasure (μ j))
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ),
    (∀ s α, fs s α ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x : Fin n → Bool,
        1 - ε ≤ (MeasureTheory.Measure.pi μ).real {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε}

/-- A function `f : (Fin n → Bool) → ℝ` is identically sampled `(k, ε)`-holographic if it
satisfies `(k, ε)`-holography with a single common sampling probability measure `μ` across all
`k` query positions. -/
def IsIdSampledHolographic (k : ℕ) (ε : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∃ (μ : MeasureTheory.Measure (Fin n)) (_ : MeasureTheory.IsProbabilityMeasure μ)
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ),
    (∀ s α, fs s α ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x : Fin n → Bool,
        1 - ε ≤ (MeasureTheory.Measure.pi (fun _ : Fin k ↦ μ)).real
          {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε}

lemma isHolographic_def (k : ℕ) (ε : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    IsHolographic k ε f =
      (∃ (μ : Fin k → MeasureTheory.Measure (Fin n))
        (_ : ∀ j, MeasureTheory.IsProbabilityMeasure (μ j))
        (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ),
        (∀ s α, fs s α ∈ Set.Icc (0 : ℝ) 1) ∧
          ∀ x : Fin n → Bool,
            1 - ε ≤ (MeasureTheory.Measure.pi μ).real
              {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε}) := rfl

lemma isIdSampledHolographic_def (k : ℕ) (ε : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    IsIdSampledHolographic k ε f =
      (∃ (μ : MeasureTheory.Measure (Fin n)) (_ : MeasureTheory.IsProbabilityMeasure μ)
        (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ),
        (∀ s α, fs s α ∈ Set.Icc (0 : ℝ) 1) ∧
          ∀ x : Fin n → Bool,
            1 - ε ≤ (MeasureTheory.Measure.pi (fun _ : Fin k ↦ μ)).real
              {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε}) := rfl

/-- Identically sampled `(k, ε)`-holography implies `(k, ε)`-holography. -/
theorem IsIdSampledHolographic.isHolographic {k n : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (h : IsIdSampledHolographic k ε f) : IsHolographic k ε f := by
  obtain ⟨μ, hμ, fs, hfs, hprob⟩ := h
  exact ⟨fun _ ↦ μ, fun _ ↦ hμ, fs, hfs, hprob⟩

/-- `(k, ε)`-holography is monotone in the error tolerance `ε`. -/
theorem IsHolographic.mono_eps {k n : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → Bool) → ℝ}
    (h : IsHolographic k ε₁ f) (hε : ε₁ ≤ ε₂) : IsHolographic k ε₂ f := by
  obtain ⟨μ, hμ, fs, hfs, hprob⟩ := h
  refine ⟨μ, hμ, fs, hfs, fun x ↦ ?_⟩
  have hsub : {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε₁} ⊆
      {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε₂} :=
    fun _ hs ↦ hs.trans hε
  calc 1 - ε₂ ≤ 1 - ε₁ := by linarith
    _ ≤ (MeasureTheory.Measure.pi μ).real {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε₁} :=
      hprob x
    _ ≤ (MeasureTheory.Measure.pi μ).real {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε₂} :=
      MeasureTheory.measureReal_mono hsub

/-- Identically sampled `(k, ε)`-holography is monotone in the error tolerance `ε`. -/
theorem IsIdSampledHolographic.mono_eps {k n : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → Bool) → ℝ}
    (h : IsIdSampledHolographic k ε₁ f) (hε : ε₁ ≤ ε₂) : IsIdSampledHolographic k ε₂ f := by
  obtain ⟨μ, hμ, fs, hfs, hprob⟩ := h
  refine ⟨μ, hμ, fs, hfs, fun x ↦ ?_⟩
  have hsub : {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε₁} ⊆
      {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε₂} :=
    fun _ hs ↦ hs.trans hε
  calc 1 - ε₂ ≤ 1 - ε₁ := by linarith
    _ ≤ (MeasureTheory.Measure.pi (fun _ : Fin k ↦ μ)).real
          {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε₁} := hprob x
    _ ≤ (MeasureTheory.Measure.pi (fun _ : Fin k ↦ μ)).real
          {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε₂} :=
      MeasureTheory.measureReal_mono hsub

/-- If `0 < k` and `f : (Fin n → Bool) → ℝ` is `(k, ε)`-holographic, then `0 < n` since `Fin n`
carries a probability measure. -/
theorem IsHolographic.pos_of_pos {k n : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hk : 0 < k) (h : IsHolographic k ε f) : 0 < n := by
  obtain ⟨μ, hμ, -, -, -⟩ := h
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  have h1 : (μ ⟨0, hk⟩) Set.univ = 1 := (hμ ⟨0, hk⟩).measure_univ
  have hempty : (Set.univ : Set (Fin 0)) = ∅ := Set.eq_empty_of_isEmpty _
  rw [hempty, MeasureTheory.measure_empty] at h1
  exact zero_ne_one h1

/-- Universal random-variable characterization of `IsHolographic`: `f` is `(k, ε)`-holographic
if and only if there exist sampling probability measures `μ` on `Fin n` and `[0, 1]`-valued test
functions `fs` such that for every measurable space `Ω`, probability law, and independent random
variables `S : Fin k → Ω → Fin n` with `S j` having law `μ j`, the recovery bound holds with
probability at least `1 - ε`. -/
theorem isHolographic_iff_forall_iIndepFun {k n : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ} :
    IsHolographic k ε f ↔
      ∃ (μ : Fin k → MeasureTheory.Measure (Fin n))
        (_ : ∀ j, MeasureTheory.IsProbabilityMeasure (μ j))
        (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ),
        (∀ s α, fs s α ∈ Set.Icc (0 : ℝ) 1) ∧
          ∀ {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
            (S : Fin k → Ω → Fin n),
            ProbabilityTheory.iIndepFun S P →
            (∀ j, ProbabilityTheory.HasLaw (S j) (μ j) P) →
            ∀ x : Fin n → Bool,
              1 - ε ≤ P.real {ω | |f x - fs (fun j ↦ S j ω) (fun j ↦ x (S j ω))| ≤ ε} := by
  constructor
  · rintro ⟨μ, hμ, fs, hfs, hprob⟩
    refine ⟨μ, hμ, fs, hfs, fun P S hind hlaw x ↦ ?_⟩
    have hpi : ProbabilityTheory.HasLaw (fun ω j ↦ S j ω) (MeasureTheory.Measure.pi μ) P :=
      hind.hasLaw_pi hlaw
    have heq' : P.real {ω | |f x - fs (fun j ↦ S j ω) (fun j ↦ x (S j ω))| ≤ ε} =
        (MeasureTheory.Measure.pi μ).real {s | |f x - fs s (x ∘ s)| ≤ ε} :=
      hpi.measureReal_eq (p := fun s : Fin k → Fin n ↦ |f x - fs s (x ∘ s)| ≤ ε)
        MeasurableSet.of_discrete
    rw [heq']
    exact hprob x
  · rintro ⟨μ, hμ, fs, hfs, h⟩
    refine ⟨μ, hμ, fs, hfs, fun x ↦ ?_⟩
    have hind : ProbabilityTheory.iIndepFun (fun j (s : Fin k → Fin n) ↦ s j)
        (MeasureTheory.Measure.pi μ) :=
      ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    have hlaw : ∀ j, ProbabilityTheory.HasLaw (fun (s : Fin k → Fin n) ↦ s j) (μ j)
        (MeasureTheory.Measure.pi μ) :=
      fun j ↦ (MeasureTheory.measurePreserving_eval μ j).hasLaw
    simpa [Function.comp_def] using h (MeasureTheory.Measure.pi μ) (fun j s ↦ s j) hind hlaw x

end Holographic

/-! ### Qualitative Implication and Equivalence -/

section Qualitative

/-- A two-parameter property `P` qualitatively implies `Q` (`P ⪯ Q`) if every `ε > 0` admits
`δ > 0` such that every complexity bound `K` admits `K'` with `P K δ ⊆ Q K' ε` on fuzzy Boolean
functions in positive dimension `n > 0`. -/
def QualitativelyImplies
    (P Q : ℕ → ℝ → ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → Prop) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ K : ℕ, ∃ K' : ℕ,
    ∀ {n : ℕ}, 0 < n → ∀ {f : (Fin n → Bool) → ℝ},
      IsFuzzyBoolean f → P K δ f → Q K' ε f

/-- Two-parameter properties `P` and `Q` are qualitatively equivalent if each qualitatively
implies the other. -/
def QualitativelyEquivalent
    (P Q : ℕ → ℝ → ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → Prop) : Prop :=
  QualitativelyImplies P Q ∧ QualitativelyImplies Q P

lemma qualitativelyImplies_def
    (P Q : ℕ → ℝ → ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → Prop) :
    QualitativelyImplies P Q =
      (∀ ε > 0, ∃ δ > 0, ∀ K : ℕ, ∃ K' : ℕ,
        ∀ {n : ℕ}, 0 < n → ∀ {f : (Fin n → Bool) → ℝ},
          IsFuzzyBoolean f → P K δ f → Q K' ε f) := rfl

lemma qualitativelyEquivalent_def
    (P Q : ℕ → ℝ → ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → Prop) :
    QualitativelyEquivalent P Q =
      (QualitativelyImplies P Q ∧ QualitativelyImplies Q P) := rfl

/-- Reflexivity of qualitative implication. -/
theorem QualitativelyImplies.refl
    (P : ℕ → ℝ → ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → Prop) :
    QualitativelyImplies P P :=
  fun ε hε ↦ ⟨ε, hε, fun K ↦ ⟨K, fun {_} _ {_} _ hP ↦ hP⟩⟩

/-- Transitivity of qualitative implication. -/
theorem QualitativelyImplies.trans
    {P Q R : ℕ → ℝ → ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → Prop}
    (hPQ : QualitativelyImplies P Q) (hQR : QualitativelyImplies Q R) :
    QualitativelyImplies P R := by
  intro ε hε
  obtain ⟨η, hη, h2⟩ := hQR ε hε
  obtain ⟨δ, hδ, h1⟩ := hPQ η hη
  refine ⟨δ, hδ, fun K ↦ ?_⟩
  obtain ⟨K', hK'⟩ := h1 K
  obtain ⟨K'', hK''⟩ := h2 K'
  exact ⟨K'', fun {_} hn {_} hf hP ↦ hK'' hn hf (hK' hn hf hP)⟩

/-- Reflexivity of qualitative equivalence. -/
theorem QualitativelyEquivalent.refl
    (P : ℕ → ℝ → ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → Prop) :
    QualitativelyEquivalent P P :=
  ⟨QualitativelyImplies.refl P, QualitativelyImplies.refl P⟩

/-- Symmetry of qualitative equivalence. -/
theorem QualitativelyEquivalent.symm
    {P Q : ℕ → ℝ → ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → Prop}
    (h : QualitativelyEquivalent P Q) :
    QualitativelyEquivalent Q P :=
  ⟨h.2, h.1⟩

/-- Transitivity of qualitative equivalence. -/
theorem QualitativelyEquivalent.trans
    {P Q R : ℕ → ℝ → ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → Prop}
    (hPQ : QualitativelyEquivalent P Q) (hQR : QualitativelyEquivalent Q R) :
    QualitativelyEquivalent P R :=
  ⟨hPQ.1.trans hQR.1, hQR.2.trans hPQ.2⟩

end Qualitative

/-! ### Linear Coordinate Forms, Multivariate Polynomial $\ell^1$-Norm, and Polynomial Property -/

section PolynomialProperty

/-- Linear coordinate form `L_w(x) = ∑ j, w j * boolToReal (x j)` on `{0, 1}^n`. -/
def coordLinearForm {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, w j * boolToReal (x j)

lemma coordLinearForm_def {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Bool) :
    coordLinearForm w x = ∑ j : Fin n, w j * boolToReal (x j) := rfl

@[simp]
lemma coordLinearForm_zero {n : ℕ} (x : Fin n → Bool) :
    coordLinearForm (0 : Fin n → ℝ) x = 0 := by
  simp [coordLinearForm]

/-- A linear coordinate form is bounded in absolute value by the $\ell^1$-norm of its weight
vector. -/
theorem abs_coordLinearForm_le_sum_abs {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Bool) :
    |coordLinearForm w x| ≤ ∑ j : Fin n, |w j| := by
  rw [coordLinearForm_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (boolToReal_nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (boolToReal_le_one _)

/-- The coefficient $\ell^1$-norm of a real multivariate polynomial in the standard monomial
basis: `∑ d ∈ p.support, |p.coeff d|`. -/
def mvPolyL1Norm {σ : Type*} (p : MvPolynomial σ ℝ) : ℝ :=
  ∑ d ∈ p.support, |p.coeff d|

lemma mvPolyL1Norm_def {σ : Type*} (p : MvPolynomial σ ℝ) :
    mvPolyL1Norm p = ∑ d ∈ p.support, |p.coeff d| := rfl

private lemma mvPolyL1Norm_eq_sum_of_support_subset {σ : Type*} {p : MvPolynomial σ ℝ}
    {S : Finset (σ →₀ ℕ)} (hS : p.support ⊆ S) :
    mvPolyL1Norm p = ∑ d ∈ S, |p.coeff d| := by
  rw [mvPolyL1Norm_def]
  refine Finset.sum_subset hS fun d _ hd ↦ ?_
  rw [MvPolynomial.notMem_support_iff.mp hd, abs_zero]

@[simp]
lemma mvPolyL1Norm_zero {σ : Type*} : mvPolyL1Norm (0 : MvPolynomial σ ℝ) = 0 := by
  simp [mvPolyL1Norm]

/-- `mvPolyL1Norm` is always nonnegative. -/
lemma mvPolyL1Norm_nonneg {σ : Type*} (p : MvPolynomial σ ℝ) : 0 ≤ mvPolyL1Norm p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell^1$-norm of a single monomial `monomial s a` is `|a|`. -/
lemma mvPolyL1Norm_monomial {σ : Type*} (s : σ →₀ ℕ) (a : ℝ) :
    mvPolyL1Norm (MvPolynomial.monomial s a : MvPolynomial σ ℝ) = |a| := by
  classical
  by_cases ha : a = 0
  · subst ha
    simp
  · simp [mvPolyL1Norm_def, MvPolynomial.support_monomial, MvPolynomial.coeff_monomial, ha]

@[simp]
lemma mvPolyL1Norm_C {σ : Type*} (a : ℝ) :
    mvPolyL1Norm (MvPolynomial.C a : MvPolynomial σ ℝ) = |a| := by
  rw [MvPolynomial.C_apply, mvPolyL1Norm_monomial]

@[simp]
lemma mvPolyL1Norm_one {σ : Type*} : mvPolyL1Norm (1 : MvPolynomial σ ℝ) = 1 := by
  simpa using mvPolyL1Norm_C (σ := σ) 1

@[simp]
lemma mvPolyL1Norm_X {σ : Type*} (i : σ) :
    mvPolyL1Norm (MvPolynomial.X i : MvPolynomial σ ℝ) = 1 := by
  rw [mvPolyL1Norm_def, MvPolynomial.support_X, Finset.sum_singleton,
    MvPolynomial.coeff_X_same, abs_one]

@[simp]
lemma mvPolyL1Norm_neg {σ : Type*} (p : MvPolynomial σ ℝ) :
    mvPolyL1Norm (-p) = mvPolyL1Norm p := by
  have hsupp : (-p).support = p.support := by
    ext d
    simp [MvPolynomial.mem_support_iff]
  simp [mvPolyL1Norm_def, hsupp]

/-- Homogeneity of `mvPolyL1Norm` under scalar multiplication. -/
lemma mvPolyL1Norm_smul {σ : Type*} (a : ℝ) (p : MvPolynomial σ ℝ) :
    mvPolyL1Norm (a • p) = |a| * mvPolyL1Norm p := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [mvPolyL1Norm_def, MvPolynomial.support_smul_eq ha, mvPolyL1Norm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, abs_mul]

/-- Subadditivity of `mvPolyL1Norm`. -/
theorem mvPolyL1Norm_add_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    mvPolyL1Norm (p + q) ≤ mvPolyL1Norm p + mvPolyL1Norm q := by
  classical
  rw [mvPolyL1Norm_eq_sum_of_support_subset (MvPolynomial.support_add),
    mvPolyL1Norm_eq_sum_of_support_subset Finset.subset_union_left,
    mvPolyL1Norm_eq_sum_of_support_subset Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  change |p.coeff d + q.coeff d| ≤ |p.coeff d| + |q.coeff d|
  exact abs_add_le _ _

/-- Triangle inequality for subtraction in `mvPolyL1Norm`. -/
theorem mvPolyL1Norm_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    mvPolyL1Norm (p - q) ≤ mvPolyL1Norm p + mvPolyL1Norm q := by
  rw [sub_eq_add_neg]
  simpa only [mvPolyL1Norm_neg] using mvPolyL1Norm_add_le p (-q)

/-- Finite-sum triangle inequality for `mvPolyL1Norm`. -/
theorem mvPolyL1Norm_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    mvPolyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvPolyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mvPolyL1Norm_add_le _ _).trans (by gcongr)

/-- Submultiplicativity of `mvPolyL1Norm`. -/
theorem mvPolyL1Norm_mul_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    mvPolyL1Norm (p * q) ≤ mvPolyL1Norm p * mvPolyL1Norm q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  refine (mvPolyL1Norm_sum_le _ _).trans ?_
  simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul_monomial]
  calc ∑ d ∈ p.support, mvPolyL1Norm
        (∑ e ∈ q.support, MvPolynomial.monomial (d + e) (p.coeff d * q.coeff e))
      ≤ ∑ d ∈ p.support, ∑ e ∈ q.support,
          mvPolyL1Norm (MvPolynomial.monomial (d + e) (p.coeff d * q.coeff e)) :=
        Finset.sum_le_sum fun d _ ↦ mvPolyL1Norm_sum_le _ _
    _ = ∑ d ∈ p.support, ∑ e ∈ q.support, |p.coeff d| * |q.coeff e| := by
        refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
        rw [mvPolyL1Norm_monomial, abs_mul]
    _ = mvPolyL1Norm p * mvPolyL1Norm q := by
        rw [mvPolyL1Norm_def, mvPolyL1Norm_def, Finset.sum_mul_sum]

/-- Submultiplicativity of `mvPolyL1Norm` over finite products. -/
theorem mvPolyL1Norm_prod_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    mvPolyL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvPolyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mvPolyL1Norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (mvPolyL1Norm_nonneg _))

/-- Power bound for `mvPolyL1Norm`. -/
theorem mvPolyL1Norm_pow_le {σ : Type*} (p : MvPolynomial σ ℝ) (k : ℕ) :
    mvPolyL1Norm (p ^ k) ≤ mvPolyL1Norm p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mvPolyL1Norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (mvPolyL1Norm_nonneg _))

/-- A function `f : (Fin n → Bool) → ℝ` has the `(K, ε)`-polynomial property if there exist
`1 ≤ m ≤ K`, coordinate linear forms `w : Fin m → Fin n → ℝ` each of $\ell^1$-norm at most `K`,
and a polynomial `p` in `m` variables of total degree at most `K` and coefficient $\ell^1$-norm at
most `K` uniformly approximating `f` within `ε`. -/
def HasPolynomialProperty (K : ℕ) (ε : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∃ m : ℕ, (1 ≤ m ∧ m ≤ K) ∧
    ∃ (w : Fin m → Fin n → ℝ) (p : MvPolynomial (Fin m) ℝ),
      (∀ i : Fin m, ∑ j : Fin n, |w i j| ≤ K) ∧
        p.totalDegree ≤ K ∧
        mvPolyL1Norm p ≤ K ∧
        ∀ x : Fin n → Bool,
          |f x - MvPolynomial.eval (fun i ↦ coordLinearForm (w i) x) p| ≤ ε

lemma hasPolynomialProperty_def (K : ℕ) (ε : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    HasPolynomialProperty K ε f =
      (∃ m : ℕ, (1 ≤ m ∧ m ≤ K) ∧
        ∃ (w : Fin m → Fin n → ℝ) (p : MvPolynomial (Fin m) ℝ),
          (∀ i : Fin m, ∑ j : Fin n, |w i j| ≤ K) ∧
            p.totalDegree ≤ K ∧
            mvPolyL1Norm p ≤ K ∧
            ∀ x : Fin n → Bool,
              |f x - MvPolynomial.eval (fun i ↦ coordLinearForm (w i) x) p| ≤ ε) := rfl

/-- No function satisfies `HasPolynomialProperty 0 ε`. -/
theorem not_hasPolynomialProperty_zero {n : ℕ} (ε : ℝ) (f : (Fin n → Bool) → ℝ) :
    ¬ HasPolynomialProperty 0 ε f := by
  rintro ⟨m, ⟨hm1, hm0⟩, -⟩
  omega

/-- Monotonicity of `HasPolynomialProperty` in both `K` and `ε`. -/
theorem HasPolynomialProperty.mono {K₁ K₂ n : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → Bool) → ℝ}
    (hK : K₁ ≤ K₂) (hε : ε₁ ≤ ε₂) (hf : HasPolynomialProperty K₁ ε₁ f) :
    HasPolynomialProperty K₂ ε₂ f := by
  obtain ⟨m, ⟨hm1, hm2⟩, w, p, hw, hdeg, hl1, happ⟩ := hf
  have hKc : (K₁ : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hK
  exact ⟨m, ⟨hm1, hm2.trans hK⟩, w, p, fun i ↦ (hw i).trans hKc, hdeg.trans hK,
    hl1.trans hKc, fun x ↦ (happ x).trans hε⟩

end PolynomialProperty

end BooleanFunction

/-! ### Clipped Activations and Directed Acyclic Neural Networks -/

namespace NeuralNetwork

/-! #### Clipped Identity and Clipped Square Activations -/

section ClippedActivations

/-- Clipped identity activation $\chi(t) = \min(1, \max(0, t))$, the metric projection onto
`[0, 1]`. -/
def clipIcc (t : ℝ) : ℝ := min 1 (max 0 t)

lemma clipIcc_def (t : ℝ) : clipIcc t = min 1 (max 0 t) := rfl

/-- `clipIcc t` is always nonnegative. -/
lemma clipIcc_nonneg (t : ℝ) : 0 ≤ clipIcc t :=
  le_min zero_le_one (le_max_left 0 t)

/-- `clipIcc t` is always at most `1`. -/
lemma clipIcc_le_one (t : ℝ) : clipIcc t ≤ 1 :=
  min_le_left 1 _

/-- `clipIcc` maps `ℝ` into `[0, 1]`. -/
lemma clipIcc_mem_Icc (t : ℝ) : clipIcc t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨clipIcc_nonneg t, clipIcc_le_one t⟩

@[simp]
lemma clipIcc_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clipIcc t = t := by
  rw [clipIcc_def, max_eq_right ht.1, min_eq_right ht.2]

/-- `clipIcc` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_clipIcc : LipschitzWith 1 clipIcc :=
  (LipschitzWith.id.const_max 0).const_min 1

/-- Metric-projection contraction onto `[0, 1]`: for `a ∈ [0, 1]` and `t : ℝ`,
`|a - clipIcc t| ≤ |a - t|`. -/
theorem abs_sub_clipIcc_le {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    |a - clipIcc t| ≤ |a - t| := by
  rcases le_total t 0 with ht0 | ht0
  · have hclip : clipIcc t = 0 := by rw [clipIcc_def, max_eq_left ht0, min_eq_right zero_le_one]
    rw [hclip, sub_zero, abs_of_nonneg ha.1]
    exact le_trans (by linarith) (le_abs_self (a - t))
  · rcases le_total t 1 with ht1 | ht1
    · rw [clipIcc_of_mem_Icc ⟨ht0, ht1⟩]
    · have hclip : clipIcc t = 1 := by
        rw [clipIcc_def, max_eq_right (zero_le_one.trans ht1), min_eq_left ht1]
      rw [hclip, abs_sub_comm a 1, abs_sub_comm a t, abs_of_nonneg (sub_nonneg.mpr ha.2)]
      exact le_trans (by linarith [ht1]) (le_abs_self (t - a))

/-- Clipped square activation $\psi(t) = \chi(t)^2$. -/
def clipSq (t : ℝ) : ℝ := (clipIcc t) ^ 2

lemma clipSq_def (t : ℝ) : clipSq t = (clipIcc t) ^ 2 := rfl

/-- `clipSq` maps `ℝ` into `[0, 1]`. -/
lemma clipSq_mem_Icc (t : ℝ) : clipSq t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [clipSq_def]
  exact ⟨sq_nonneg _, by nlinarith [clipIcc_nonneg t, clipIcc_le_one t]⟩

@[simp]
lemma clipSq_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clipSq t = t ^ 2 := by
  rw [clipSq_def, clipIcc_of_mem_Icc ht]

/-- `clipSq` is `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_clipSq : LipschitzWith 2 clipSq := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq, clipSq_def, clipSq_def, sq_sub_sq, abs_mul]
  have hsum : |clipIcc x + clipIcc y| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (clipIcc_nonneg x) (clipIcc_nonneg y))]
    linarith [clipIcc_le_one x, clipIcc_le_one y]
  have hlip : |clipIcc x - clipIcc y| ≤ |x - y| := by
    simpa [Real.dist_eq] using lipschitzWith_clipIcc.dist_le_mul x y
  calc |clipIcc x + clipIcc y| * |clipIcc x - clipIcc y|
      ≤ 2 * |clipIcc x - clipIcc y| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    _ ≤ 2 * |x - y| := mul_le_mul_of_nonneg_left hlip (by norm_num)

end ClippedActivations

/-! #### Directed Acyclic Neural Networks -/

section NeuralDAGs

/-- A neural network architecture on `n` Boolean (or real) input coordinates with non-input
vertex type `V`, storing incoming predecessor finsets, biases, incoming weights, real-valued
activation functions, and a distinguished output vertex. -/
@[ext]
structure NeuralDAG (n : ℕ) (V : Type*) where
  /-- Incoming predecessor vertices (input `Sum.inl i` or non-input `Sum.inr u`) for each
  non-input vertex `v`. -/
  preds : V → Finset (Fin n ⊕ V)
  /-- Bias term at each non-input vertex `v`. -/
  bias : V → ℝ
  /-- Incoming weight from `u` to `v`. -/
  weight : V → (Fin n ⊕ V) → ℝ
  /-- Activation function at each non-input vertex `v`. -/
  act : V → ℝ → ℝ
  /-- Distinguished non-input output vertex. -/
  output : V

section Acyclicity

variable {n : ℕ} {V : Type*}

/-- Directed edge `a ≺ b` in `net`, meaning `b = Sum.inr v` is a non-input vertex and
`a ∈ net.preds v`. -/
def NeuralDAG.Edge (net : NeuralDAG n V) (a b : Fin n ⊕ V) : Prop :=
  match b with
  | Sum.inl _ => False
  | Sum.inr v => a ∈ net.preds v

@[simp]
lemma NeuralDAG.edge_inl_iff (net : NeuralDAG n V) (a : Fin n ⊕ V) (i : Fin n) :
    net.Edge a (Sum.inl i) ↔ False := Iff.rfl

@[simp]
lemma NeuralDAG.edge_inr_iff (net : NeuralDAG n V) (a : Fin n ⊕ V) (v : V) :
    net.Edge a (Sum.inr v) ↔ a ∈ net.preds v := Iff.rfl

/-- Directed edge `u ≺ v` restricted to non-input vertices `V`. -/
def NeuralDAG.NonInputEdge (net : NeuralDAG n V) (u v : V) : Prop :=
  Sum.inr u ∈ net.preds v

lemma NeuralDAG.nonInputEdge_iff (net : NeuralDAG n V) (u v : V) :
    net.NonInputEdge u v ↔ Sum.inr u ∈ net.preds v := Iff.rfl

/-- A `NeuralDAG` is acyclic if its transitive reachability relation `Relation.TransGen net.Edge`
is irreflexive. -/
def NeuralDAG.IsAcyclic (net : NeuralDAG n V) : Prop :=
  ∀ u : Fin n ⊕ V, ¬ Relation.TransGen net.Edge u u

lemma NeuralDAG.isAcyclic_def (net : NeuralDAG n V) :
    net.IsAcyclic = ∀ u : Fin n ⊕ V, ¬ Relation.TransGen net.Edge u u := rfl

private lemma transGen_nonInputEdge_to_edge {net : NeuralDAG n V} {u v : V}
    (h : Relation.TransGen net.NonInputEdge u v) :
    Relation.TransGen net.Edge (Sum.inr u) (Sum.inr v) := by
  induction h with
  | single hstep => exact Relation.TransGen.single hstep
  | tail _ hstep ih => exact ih.tail hstep

private lemma transGen_edge_inr_of_inr {net : NeuralDAG n V} {u : V} {b : Fin n ⊕ V}
    (h : Relation.TransGen net.Edge (Sum.inr u) b) :
    ∃ v : V, b = Sum.inr v ∧ Relation.TransGen net.NonInputEdge u v := by
  induction h with
  | @single c hc =>
    cases c with
    | inl i => exact False.elim hc
    | inr v => exact ⟨v, rfl, Relation.TransGen.single hc⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨x, rfl, hux⟩
    cases d with
    | inl i => exact False.elim hcd
    | inr v => exact ⟨v, rfl, hux.tail hcd⟩

/-- Acyclicity of `net.Edge` on `Fin n ⊕ V` is equivalent to acyclicity of `net.NonInputEdge`
on `V`. -/
theorem NeuralDAG.isAcyclic_iff_nonInput {net : NeuralDAG n V} :
    net.IsAcyclic ↔ ∀ v : V, ¬ Relation.TransGen net.NonInputEdge v v := by
  constructor
  · intro h v hv
    exact h (Sum.inr v) (transGen_nonInputEdge_to_edge hv)
  · intro h u hu
    cases u with
    | inl i =>
      obtain ⟨y, -, hyi⟩ := Relation.TransGen.tail'_iff.mp hu
      exact hyi
    | inr v =>
      obtain ⟨w, hvw, htrans⟩ := transGen_edge_inr_of_inr hu
      cases hvw
      exact h v htrans

/-- On a finite vertex type `V`, acyclicity implies well-foundedness of `net.Edge`. -/
theorem NeuralDAG.IsAcyclic.wellFounded [Finite V] {net : NeuralDAG n V}
    (h : net.IsAcyclic) : WellFounded net.Edge := by
  have hirr : Std.Irrefl (Relation.TransGen net.Edge) := ⟨h⟩
  exact Subrelation.wf Relation.TransGen.single
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen net.Edge))

/-- On a finite vertex type `V`, acyclicity implies well-foundedness of `net.NonInputEdge`. -/
theorem NeuralDAG.IsAcyclic.wellFounded_nonInput [Finite V] {net : NeuralDAG n V}
    (h : net.IsAcyclic) : WellFounded net.NonInputEdge := by
  have hirr : Std.Irrefl (Relation.TransGen net.NonInputEdge) :=
    ⟨NeuralDAG.isAcyclic_iff_nonInput.mp h⟩
  exact Subrelation.wf Relation.TransGen.single
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen net.NonInputEdge))

/-- Finite topological ordering: every acyclic `NeuralDAG` on a `Fintype V` admits a bijection
`e : Fin (Fintype.card V) ≃ V` along which every non-input edge strictly increases index. -/
theorem NeuralDAG.IsAcyclic.exists_equiv_fin_lt [Fintype V] {net : NeuralDAG n V}
    (h : net.IsAcyclic) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), Sum.inr (e i) ∈ net.preds (e j) → i < j := by
  classical
  have hni : ∀ v : V, ¬ Relation.TransGen net.NonInputEdge v v :=
    NeuralDAG.isAcyclic_iff_nonInput.mp h
  have hpo : IsPartialOrder V (Relation.ReflTransGen net.NonInputEdge) :=
    { refl := fun _ ↦ Relation.ReflTransGen.refl
      trans := fun _ _ _ ↦ Relation.ReflTransGen.trans
      antisymm := fun a b hab hba ↦ by
        by_contra hne
        have h1 : Relation.TransGen net.NonInputEdge a b :=
          (Relation.reflTransGen_iff_eq_or_transGen.mp hab).resolve_left (Ne.symm hne)
        have h2 : Relation.TransGen net.NonInputEdge b a :=
          (Relation.reflTransGen_iff_eq_or_transGen.mp hba).resolve_left hne
        exact hni a (h1.trans h2) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder (Relation.ReflTransGen net.NonInputEdge)
  let l : LinearOrder V :=
    { le := s
      le_refl := hs.1.1.1.1
      le_trans := hs.1.1.2.1
      le_antisymm := hs.1.2.1
      le_total := hs.2.1
      toDecidableLE := Classical.decRel s }
  let e := (@Fintype.orderIsoFinOfCardEq V l _ (Fintype.card V) rfl)
  refine ⟨e.toEquiv, fun i j hij ↦ ?_⟩
  have hle : l.le (e i) (e j) := hrs _ _ (Relation.ReflTransGen.single hij)
  have hne : e i ≠ e j := by
    intro heq
    have hloop : NeuralDAG.NonInputEdge net (e i) (e i) := by
      rw [NeuralDAG.nonInputEdge_iff]
      simpa [heq] using hij
    exact hni (e i) (Relation.TransGen.single hloop)
  have hlt : @LT.lt V l.toLT (e i) (e j) :=
    @lt_of_le_of_ne V l.toPartialOrder (e i) (e j) hle hne
  exact e.lt_iff_lt.mp hlt

end Acyclicity

section Evaluation

variable {n : ℕ} {V : Type*}

/-- Evaluate `net` at every vertex (input or non-input) on a real input vector `x : Fin n → ℝ`.
Returns `x i` on input vertices `Sum.inl i`, evaluates non-input vertices recursively when
`net.IsAcyclic ∧ Finite V`, and defaults to `0` otherwise. -/
def NeuralDAG.evalVertex (net : NeuralDAG n V) (x : Fin n → ℝ) : (Fin n ⊕ V) → ℝ
  | Sum.inl i => x i
  | Sum.inr v => by
    classical
    exact if h : net.IsAcyclic ∧ Finite V then
      (@NeuralDAG.IsAcyclic.wellFounded n V h.2 net h.1).fix (fun b rec ↦
        match b with
        | Sum.inl i => x i
        | Sum.inr w => net.act w (net.bias w +
            ∑ p ∈ (net.preds w).attach, net.weight w p.1 * rec p.1 p.2)) (Sum.inr v)
    else 0

@[simp]
lemma NeuralDAG.evalVertex_inl (net : NeuralDAG n V) (x : Fin n → ℝ) (i : Fin n) :
    net.evalVertex x (Sum.inl i) = x i := rfl

/-- One-step recursive evaluation equation at a non-input vertex `v` of an acyclic finite
`NeuralDAG`. -/
theorem NeuralDAG.IsAcyclic.evalVertex_inr [Finite V] {net : NeuralDAG n V}
    (h : net.IsAcyclic) (x : Fin n → ℝ) (v : V) :
    net.evalVertex x (Sum.inr v) =
      net.act v (net.bias v + ∑ u ∈ net.preds v, net.weight v u * net.evalVertex x u) := by
  classical
  let wf := h.wellFounded
  let F : (b : Fin n ⊕ V) → ((y : Fin n ⊕ V) → net.Edge y b → ℝ) → ℝ := fun b rec ↦
    match b with
    | Sum.inl i => x i
    | Sum.inr w => net.act w (net.bias w +
        ∑ p ∈ (net.preds w).attach, net.weight w p.1 * rec p.1 p.2)
  have hfix : ∀ u : Fin n ⊕ V, wf.fix F u = net.evalVertex x u := by
    intro u
    cases u with
    | inl i =>
      rw [WellFounded.fix_eq]
      rfl
    | inr w =>
      rw [NeuralDAG.evalVertex]
      split_ifs with h'
      · rfl
      · exact False.elim (h' ⟨h, ‹Finite V›⟩)
  rw [← hfix (Sum.inr v), WellFounded.fix_eq]
  simp only [F]
  congr 2
  have hattach : (∑ p ∈ (net.preds v).attach, net.weight v p.1 * wf.fix F p.1) =
      ∑ p ∈ (net.preds v).attach, net.weight v p.1 * net.evalVertex x p.1 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hfix p.1]
  rw [hattach]
  exact Finset.sum_attach (net.preds v) (fun u ↦ net.weight v u * net.evalVertex x u)

/-- Real-input output evaluation `net.evalReal x = net.evalVertex x (Sum.inr net.output)`. -/
def NeuralDAG.evalReal (net : NeuralDAG n V) (x : Fin n → ℝ) : ℝ :=
  net.evalVertex x (Sum.inr net.output)

lemma NeuralDAG.evalReal_def (net : NeuralDAG n V) (x : Fin n → ℝ) :
    net.evalReal x = net.evalVertex x (Sum.inr net.output) := rfl

/-- Boolean-input evaluation `net.eval x = net.evalReal (fun i ↦ boolToReal (x i))`. -/
def NeuralDAG.eval (net : NeuralDAG n V) (x : Fin n → Bool) : ℝ :=
  net.evalReal (fun i ↦ BooleanFunction.boolToReal (x i))

lemma NeuralDAG.eval_def (net : NeuralDAG n V) (x : Fin n → Bool) :
    net.eval x = net.evalReal (fun i ↦ BooleanFunction.boolToReal (x i)) := rfl

end Evaluation

section Reindex

variable {n : ℕ} {V₁ V₂ : Type*}

/-- Transport a `NeuralDAG` along a vertex equivalence `e : V₁ ≃ V₂`. -/
def NeuralDAG.reindex (net : NeuralDAG n V₁) (e : V₁ ≃ V₂) : NeuralDAG n V₂ where
  preds v₂ := (net.preds (e.symm v₂)).map ((Equiv.refl (Fin n)).sumCongr e).toEmbedding
  bias v₂ := net.bias (e.symm v₂)
  weight v₂ u₂ := net.weight (e.symm v₂) (((Equiv.refl (Fin n)).sumCongr e).symm u₂)
  act v₂ := net.act (e.symm v₂)
  output := e net.output

private lemma edge_reindex_iff (net : NeuralDAG n V₁) (e : V₁ ≃ V₂) (a b : Fin n ⊕ V₁) :
    (net.reindex e).Edge ((Equiv.refl (Fin n)).sumCongr e a)
      ((Equiv.refl (Fin n)).sumCongr e b) ↔ net.Edge a b := by
  cases b with
  | inl i => simp [NeuralDAG.Edge]
  | inr v =>
    simp [NeuralDAG.Edge, NeuralDAG.reindex, Equiv.sumCongr_apply]

private lemma transGen_edge_reindex_iff (net : NeuralDAG n V₁) (e : V₁ ≃ V₂)
    (a b : Fin n ⊕ V₁) :
    Relation.TransGen (net.reindex e).Edge ((Equiv.refl (Fin n)).sumCongr e a)
        ((Equiv.refl (Fin n)).sumCongr e b) ↔
      Relation.TransGen net.Edge a b := by
  let φ := (Equiv.refl (Fin n)).sumCongr e
  constructor
  · intro h
    have h' : ∀ {x y : Fin n ⊕ V₂}, Relation.TransGen (net.reindex e).Edge x y →
        Relation.TransGen net.Edge (φ.symm x) (φ.symm y) := by
      intro x y hxy
      induction hxy with
      | single hstep =>
        refine Relation.TransGen.single ?_
        rw [← edge_reindex_iff net e]
        simpa [φ] using hstep
      | tail _ hyz ih =>
        refine ih.tail ?_
        rw [← edge_reindex_iff net e]
        simpa [φ] using hyz
    simpa [φ] using h' h
  · intro h
    induction h with
    | single hstep =>
      exact Relation.TransGen.single ((edge_reindex_iff net e _ _).mpr hstep)
    | tail _ hstep ih =>
      exact ih.tail ((edge_reindex_iff net e _ _).mpr hstep)

@[simp]
lemma NeuralDAG.isAcyclic_reindex (net : NeuralDAG n V₁) (e : V₁ ≃ V₂) :
    (net.reindex e).IsAcyclic ↔ net.IsAcyclic := by
  let φ := (Equiv.refl (Fin n)).sumCongr e
  constructor
  · intro h a ha
    exact h (φ a) ((transGen_edge_reindex_iff net e a a).mpr ha)
  · intro h b hb
    have hb' : Relation.TransGen (net.reindex e).Edge (φ (φ.symm b)) (φ (φ.symm b)) := by
      simpa [φ] using hb
    exact h (φ.symm b) ((transGen_edge_reindex_iff net e _ _).mp hb')

/-- Reindexing preserves acyclicity. -/
theorem NeuralDAG.IsAcyclic.reindex {net : NeuralDAG n V₁} (h : net.IsAcyclic) (e : V₁ ≃ V₂) :
    (net.reindex e).IsAcyclic :=
  (NeuralDAG.isAcyclic_reindex net e).mpr h

/-- Reindexing commutes with vertex evaluation. -/
theorem NeuralDAG.evalVertex_reindex (net : NeuralDAG n V₁) (e : V₁ ≃ V₂) (x : Fin n → ℝ)
    (u : Fin n ⊕ V₁) :
    (net.reindex e).evalVertex x ((Equiv.refl (Fin n)).sumCongr e u) = net.evalVertex x u := by
  let φ := (Equiv.refl (Fin n)).sumCongr e
  by_cases hcond : net.IsAcyclic ∧ Finite V₁
  · obtain ⟨hacyc, hfin1⟩ := hcond
    have hfin2 : Finite V₂ := Finite.of_equiv V₁ e
    have hacyc2 : (net.reindex e).IsAcyclic := hacyc.reindex e
    refine (@NeuralDAG.IsAcyclic.wellFounded n V₁ hfin1 net hacyc).induction
      (C := fun u ↦ (net.reindex e).evalVertex x ((Equiv.refl (Fin n)).sumCongr e u) =
        net.evalVertex x u) u fun a ih ↦ ?_
    cases a with
    | inl i => simp
    | inr v =>
      have hφ : φ (Sum.inr v) = Sum.inr (e v) := rfl
      rw [hφ, hacyc2.evalVertex_inr x (e v), hacyc.evalVertex_inr x v]
      have hsum : ∑ u₂ ∈ (net.reindex e).preds (e v),
          (net.reindex e).weight (e v) u₂ * (net.reindex e).evalVertex x u₂ =
          ∑ b ∈ net.preds v, net.weight v b * net.evalVertex x b := by
        rw [show (net.reindex e).preds (e v) = (net.preds v).map φ.toEmbedding by
          simp [NeuralDAG.reindex, φ]]
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hw : (net.reindex e).weight (e v) (φ b) = net.weight v b := by
          simp [NeuralDAG.reindex, φ]
        exact congrArg₂ (· * ·) hw (ih b hb)
      rw [hsum]
      simp [NeuralDAG.reindex]
  · cases u with
    | inl i => simp
    | inr v =>
      have hcond2 : ¬ ((net.reindex e).IsAcyclic ∧ Finite V₂) := by
        rintro ⟨hacyc2, hfin2⟩
        exact hcond ⟨(NeuralDAG.isAcyclic_reindex net e).mp hacyc2, Finite.of_equiv V₂ e.symm⟩
      have hφ : φ (Sum.inr v) = Sum.inr (e v) := rfl
      rw [hφ, NeuralDAG.evalVertex, NeuralDAG.evalVertex]
      split_ifs
      rfl

@[simp]
lemma NeuralDAG.evalReal_reindex (net : NeuralDAG n V₁) (e : V₁ ≃ V₂) (x : Fin n → ℝ) :
    (net.reindex e).evalReal x = net.evalReal x := by
  simpa [NeuralDAG.evalReal, NeuralDAG.reindex] using
    net.evalVertex_reindex e x (Sum.inr net.output)

@[simp]
lemma NeuralDAG.eval_reindex (net : NeuralDAG n V₁) (e : V₁ ≃ V₂) (x : Fin n → Bool) :
    (net.reindex e).eval x = net.eval x := by
  simp [NeuralDAG.eval]

end Reindex

section Complexity

variable {n : ℕ}

/-- A `NeuralDAG` has complexity at most `K` if it is acyclic, has at most `K` non-input
vertices, every activation function takes values in `[0, 1]` and is `K`-Lipschitz, and every
non-input vertex has incoming affine $\ell^1$-norm at most `K`. -/
def NeuralDAG.HasComplexityLe {V : Type*} [Fintype V] (net : NeuralDAG n V) (K : ℕ) : Prop :=
  net.IsAcyclic ∧
    Fintype.card V ≤ K ∧
    (∀ v : V, ∀ t : ℝ, net.act v t ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ v : V, |net.bias v| + ∑ u ∈ net.preds v, |net.weight v u| ≤ (K : ℝ)) ∧
    (∀ v : V, LipschitzWith (K : NNReal) (net.act v))

lemma NeuralDAG.hasComplexityLe_def {V : Type*} [Fintype V] (net : NeuralDAG n V) (K : ℕ) :
    net.HasComplexityLe K =
      (net.IsAcyclic ∧
        Fintype.card V ≤ K ∧
        (∀ v : V, ∀ t : ℝ, net.act v t ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ v : V, |net.bias v| + ∑ u ∈ net.preds v, |net.weight v u| ≤ (K : ℝ)) ∧
        (∀ v : V, LipschitzWith (K : NNReal) (net.act v))) := rfl

/-- A finite `NeuralDAG` is bounded Lipschitz if it has finite complexity `HasComplexityLe K`
for some `K : ℕ`. -/
def NeuralDAG.IsBoundedLipschitz {V : Type*} [Fintype V] (net : NeuralDAG n V) : Prop :=
  ∃ K : ℕ, net.HasComplexityLe K

lemma NeuralDAG.isBoundedLipschitz_def {V : Type*} [Fintype V] (net : NeuralDAG n V) :
    net.IsBoundedLipschitz = ∃ K : ℕ, net.HasComplexityLe K := rfl

/-- Characterization of `IsBoundedLipschitz` as acyclicity together with `[0, 1]`-valued and
individually Lipschitz activations. -/
theorem NeuralDAG.isBoundedLipschitz_iff {V : Type*} [Fintype V] (net : NeuralDAG n V) :
    net.IsBoundedLipschitz ↔
      net.IsAcyclic ∧
        (∀ v : V, ∀ t : ℝ, net.act v t ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ v : V, ∃ L : NNReal, LipschitzWith L (net.act v)) := by
  classical
  constructor
  · rintro ⟨K, hacyc, -, hrange, -, hlip⟩
    exact ⟨hacyc, hrange, fun v ↦ ⟨(K : NNReal), hlip v⟩⟩
  · rintro ⟨hacyc, hrange, hlip⟩
    choose L hL using hlip
    let K₁ : ℕ := Fintype.card V
    let K₂ : ℕ := Finset.univ.sup fun v : V ↦
      Nat.ceil (|net.bias v| + ∑ u ∈ net.preds v, |net.weight v u|)
    let K₃ : ℕ := Finset.univ.sup fun v : V ↦ Nat.ceil ((L v : ℝ))
    let K : ℕ := max K₁ (max K₂ K₃)
    refine ⟨K, hacyc, le_max_left _ _, hrange, fun v ↦ ?_, fun v ↦ ?_⟩
    · have hceil : |net.bias v| + ∑ u ∈ net.preds v, |net.weight v u| ≤
          (Nat.ceil (|net.bias v| + ∑ u ∈ net.preds v, |net.weight v u|) : ℝ) :=
        Nat.le_ceil _
      have hsup : Nat.ceil (|net.bias v| + ∑ u ∈ net.preds v, |net.weight v u|) ≤ K₂ :=
        Finset.le_sup (f := fun v : V ↦
          Nat.ceil (|net.bias v| + ∑ u ∈ net.preds v, |net.weight v u|)) (Finset.mem_univ v)
      have hK2 : K₂ ≤ K := (le_max_left K₂ K₃).trans (le_max_right K₁ _)
      exact hceil.trans (Nat.cast_le.mpr (hsup.trans hK2))
    · have hceil : (L v : ℝ) ≤ (Nat.ceil (L v : ℝ) : ℝ) := Nat.le_ceil _
      have hsup : Nat.ceil (L v : ℝ) ≤ K₃ :=
        Finset.le_sup (f := fun v : V ↦ Nat.ceil (L v : ℝ)) (Finset.mem_univ v)
      have hK3 : K₃ ≤ K := (le_max_right K₂ K₃).trans (le_max_right K₁ _)
      have hLle : L v ≤ (K : NNReal) := by
        rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
        exact hceil.trans (Nat.cast_le.mpr (hsup.trans hK3))
      exact (hL v).weaken hLle

/-- Any `NeuralDAG` of complexity at most `K` satisfies `IsBoundedLipschitz`. -/
theorem NeuralDAG.HasComplexityLe.isBoundedLipschitz {V : Type*} [Fintype V]
    {net : NeuralDAG n V} {K : ℕ} (h : net.HasComplexityLe K) : net.IsBoundedLipschitz :=
  ⟨K, h⟩

/-- A `NeuralDAG` of complexity at most `K` satisfies `0 < K` because `net.output : V` witnesses
nonemptiness of `V`. -/
theorem NeuralDAG.HasComplexityLe.pos {V : Type*} [Fintype V] {net : NeuralDAG n V} {K : ℕ}
    (h : net.HasComplexityLe K) : 0 < K := by
  have : Nonempty V := ⟨net.output⟩
  exact lt_of_lt_of_le Fintype.card_pos h.2.1

/-- Monotonicity of `HasComplexityLe` in `K`. -/
theorem NeuralDAG.HasComplexityLe.mono {V : Type*} [Fintype V] {net : NeuralDAG n V}
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (h : net.HasComplexityLe K₁) :
    net.HasComplexityLe K₂ := by
  rcases h with ⟨hacyc, hcard, hrange, hweight, hlip⟩
  exact ⟨hacyc, hcard.trans hK, hrange, fun v ↦ (hweight v).trans (Nat.cast_le.mpr hK),
    fun v ↦ (hlip v).weaken (Nat.cast_le.mpr hK)⟩

/-- Complexity bounds are preserved by vertex reindexing. -/
theorem NeuralDAG.HasComplexityLe.reindex {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {net : NeuralDAG n V₁} {K : ℕ} (h : net.HasComplexityLe K) (e : V₁ ≃ V₂) :
    (net.reindex e).HasComplexityLe K := by
  rcases h with ⟨hacyc, hcard, hrange, hweight, hlip⟩
  refine ⟨hacyc.reindex e, ?_, fun v₂ t ↦ hrange (e.symm v₂) t, fun v₂ ↦ ?_,
    fun v₂ ↦ hlip (e.symm v₂)⟩
  · rw [Fintype.card_congr e.symm]
    exact hcard
  · simpa [NeuralDAG.reindex, Finset.sum_map] using hweight (e.symm v₂)

/-- Every non-input vertex evaluation of a `HasComplexityLe` network lies in `[0, 1]`. -/
theorem NeuralDAG.HasComplexityLe.evalVertex_inr_mem_Icc {V : Type*} [Fintype V]
    {net : NeuralDAG n V} {K : ℕ} (h : net.HasComplexityLe K) (x : Fin n → ℝ) (v : V) :
    net.evalVertex x (Sum.inr v) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [h.1.evalVertex_inr x v]
  exact h.2.2.1 v _

/-- The real-input output of a `HasComplexityLe` network lies in `[0, 1]`. -/
theorem NeuralDAG.HasComplexityLe.evalReal_mem_Icc {V : Type*} [Fintype V]
    {net : NeuralDAG n V} {K : ℕ} (h : net.HasComplexityLe K) (x : Fin n → ℝ) :
    net.evalReal x ∈ Set.Icc (0 : ℝ) 1 :=
  h.evalVertex_inr_mem_Icc x net.output

/-- The Boolean-input function computed by a `HasComplexityLe` network is fuzzy Boolean. -/
theorem NeuralDAG.HasComplexityLe.isFuzzyBoolean_eval {V : Type*} [Fintype V]
    {net : NeuralDAG n V} {K : ℕ} (h : net.HasComplexityLe K) :
    BooleanFunction.IsFuzzyBoolean net.eval :=
  fun x ↦ h.evalReal_mem_Icc (fun i ↦ BooleanFunction.boolToReal (x i))

end Complexity

end NeuralDAGs

end NeuralNetwork

namespace BooleanFunction

/-- A function `f : (Fin n → Bool) → ℝ` has the `(K, ε)`-bounded neural-network property if
there exists a finite directed acyclic neural network of complexity at most `K` computing a
function within `ε` of `f` at every Boolean input. -/
def HasBoundedNNProperty (K : ℕ) (ε : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (net : NeuralNetwork.NeuralDAG n V),
    net.HasComplexityLe K ∧ ∀ x : Fin n → Bool, |f x - net.eval x| ≤ ε

lemma hasBoundedNNProperty_def (K : ℕ) (ε : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    HasBoundedNNProperty K ε f =
      (∃ (V : Type) (_ : Fintype V) (net : NeuralNetwork.NeuralDAG n V),
        net.HasComplexityLe K ∧ ∀ x : Fin n → Bool, |f x - net.eval x| ≤ ε) := rfl

/-- No function satisfies `HasBoundedNNProperty 0 ε`. -/
theorem not_hasBoundedNNProperty_zero {n : ℕ} (ε : ℝ) (f : (Fin n → Bool) → ℝ) :
    ¬ HasBoundedNNProperty 0 ε f := by
  rintro ⟨V, hfin, net, hnet, -⟩
  exact Nat.not_lt_zero 0 hnet.pos

/-- Monotonicity of `HasBoundedNNProperty` in both `K` and `ε`. -/
theorem HasBoundedNNProperty.mono {K₁ K₂ n : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → Bool) → ℝ}
    (hK : K₁ ≤ K₂) (hε : ε₁ ≤ ε₂) (hf : HasBoundedNNProperty K₁ ε₁ f) :
    HasBoundedNNProperty K₂ ε₂ f := by
  obtain ⟨V, hfin, net, hnet, happ⟩ := hf
  exact ⟨V, hfin, net, hnet.mono hK, fun x ↦ (happ x).trans hε⟩

/-- Uniform sup-norm characterization of `HasBoundedNNProperty` for `0 ≤ ε`. -/
theorem hasBoundedNNProperty_iff_norm_sub_le {K n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {f : (Fin n → Bool) → ℝ} :
    HasBoundedNNProperty K ε f ↔
      ∃ (V : Type) (_ : Fintype V) (net : NeuralNetwork.NeuralDAG n V),
        net.HasComplexityLe K ∧ ‖f - net.eval‖ ≤ ε := by
  simp only [HasBoundedNNProperty, norm_sub_le_iff hε]

end BooleanFunction
