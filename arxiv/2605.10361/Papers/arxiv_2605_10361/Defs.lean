module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser, Julia
   Überbacher, "Limit shape of single-source stochastic sandpiles with $p$-topplings on
   $\mathbb{Z}$", arXiv:2605.10361v1, https://arxiv.org/abs/2605.10361v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Stochastic Sandpiles with $p$-Topplings on $\mathbb{Z}$: Definitions and Stack Space

This module defines the Diaconis–Fulton stack-wise probability space, $p$-toppling instructions,
local toppling transition, leftmost unstable vertex selection, iterative stabilization dynamics,
center of mass, square center of mass, stabilization stopping time, final stable configuration, and
left/right boundaries for the single-source stochastic sandpile model on $\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2605_10361.ToppleInstr`: four-element toppling instruction type
  `none | left | right | both` (`\{\varnothing, \leftarrow, \rightarrow, \leftrightarrow\}`),
  equipped with `Fintype`, `DecidableEq`, discrete `MeasurableSpace`, and `toppleInstrEquivFin4`.
* `Papers.arxiv_2605_10361.IsStableSite`,
  `Papers.arxiv_2605_10361.IsStableConfig`: stability predicates $\eta(v) \le 1$.
* `Papers.arxiv_2605_10361.diracConfig`,
  `Papers.arxiv_2605_10361.initialConfig`: point-mass configuration $\delta_x$ and
  single-source initial configuration $\eta_0^{(n)} = n \delta_0$.
* `Papers.arxiv_2605_10361.toppleAt`: single-site toppling update on
  $\mathbb{Z} \to \mathbb{N}$.
* `Papers.arxiv_2605_10361.topplePMF`,
  `Papers.arxiv_2605_10361.toppleMeasure`,
  `Papers.arxiv_2605_10361.sandpileMeasure`: single-site $p$-toppling distribution and
  i.i.d. infinite-product measure on the Diaconis–Fulton stack space
  $(\mathbb{Z} \times \mathbb{N}) \to \mathrm{ToppleInstr}$.
* `Papers.arxiv_2605_10361.leftmostUnstable`,
  `Papers.arxiv_2605_10361.stepFrom`,
  `Papers.arxiv_2605_10361.sandpileStateFrom`,
  `Papers.arxiv_2605_10361.sandpileConfig`,
  `Papers.arxiv_2605_10361.sandpileOdom`: iterative leftmost-unstable stabilization
  $(\eta_k^{(n)}, u_k^{(n)})$ via odometer increments.
* `Papers.arxiv_2605_10361.centerOfMass`,
  `Papers.arxiv_2605_10361.sqCenterOfMass`,
  `Papers.arxiv_2605_10361.stabTime`,
  `Papers.arxiv_2605_10361.finalConfig`,
  `Papers.arxiv_2605_10361.leftBoundary`,
  `Papers.arxiv_2605_10361.rightBoundary`,
  `Papers.arxiv_2605_10361.limitShape`: center of mass $M_k$, square center of mass
  $S_k$, stabilization stopping time $K_n \in \mathbb{N}_\infty$, final configuration
  $\eta_{K_n}^{(n)}$, boundaries $\mathtt{l}_n, \mathtt{r}_n$, and limit shape interval
  $\mathcal{S}_n = [\mathtt{l}_n, \mathtt{r}_n] \cap \mathbb{Z}$.

## Source correspondence

Corresponds to Sections 1–3 of `single-source-paper.tex`:
* `\label{eq:boundary}`: `leftBoundary`, `rightBoundary`, `limitShape`.
* `\label{eq:toppling_probabilities}`: `ToppleInstr`, `topplePMF`, `toppleMeasure`,
  `sandpileMeasure`.
* `\label{eq:center-of-mass}`: `centerOfMass`.
* `\label{eq:Kn}`: `stabTime`.
* `\label{eq:square-center}`: `sqCenterOfMass`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_10361

/-! ### Configurations, Stability, and Single-Source Initial States -/

/-- A vertex `v : ℤ` is **stable** in configuration `η : ℤ → ℕ` if `η v ≤ 1`. -/
def IsStableSite (η : ℤ → ℕ) (v : ℤ) : Prop :=
  η v ≤ 1

/-- Definitional unfolding of `IsStableSite`. -/
theorem isStableSite_def (η : ℤ → ℕ) (v : ℤ) : IsStableSite η v = (η v ≤ 1) := rfl

/-- Equivalence characterization of `IsStableSite`. -/
@[simp, grind =]
theorem isStableSite_iff (η : ℤ → ℕ) (v : ℤ) : IsStableSite η v ↔ η v ≤ 1 := Iff.rfl

instance (η : ℤ → ℕ) (v : ℤ) : Decidable (IsStableSite η v) :=
  inferInstanceAs (Decidable (η v ≤ 1))

/-- A sandpile configuration `η : ℤ → ℕ` is **stable** if every site `v : ℤ` satisfies `η v ≤ 1`.
-/
def IsStableConfig (η : ℤ → ℕ) : Prop :=
  ∀ v : ℤ, η v ≤ 1

/-- Definitional unfolding of `IsStableConfig`. -/
theorem isStableConfig_def (η : ℤ → ℕ) : IsStableConfig η = (∀ v : ℤ, η v ≤ 1) := rfl

/-- Equivalence characterization of `IsStableConfig`. -/
@[simp, grind =]
theorem isStableConfig_iff (η : ℤ → ℕ) : IsStableConfig η ↔ ∀ v : ℤ, η v ≤ 1 := Iff.rfl

/-- Single-particle configuration `δ_x` supported at `x : ℤ`. -/
def diracConfig (x : ℤ) : ℤ → ℕ :=
  fun v ↦ if v = x then 1 else 0

/-- Definitional unfolding of `diracConfig`. -/
theorem diracConfig_def (x v : ℤ) : diracConfig x v = if v = x then 1 else 0 := rfl

/-- Evaluation of `diracConfig x` at `x`. -/
@[simp, grind =]
theorem diracConfig_self (x : ℤ) : diracConfig x x = 1 := by simp [diracConfig_def]

/-- Evaluation of `diracConfig x` away from `x`. -/
@[simp, grind =]
theorem diracConfig_ne {x v : ℤ} (h : v ≠ x) : diracConfig x v = 0 := by
  simp [diracConfig_def, h]

/-- Single-source initial configuration `η_0^{(n)} = n δ_0` placing `n` particles at `0 : ℤ`. -/
def initialConfig (n : ℕ) : ℤ → ℕ :=
  fun v ↦ if v = 0 then n else 0

/-- Definitional unfolding of `initialConfig`. -/
theorem initialConfig_def (n : ℕ) (v : ℤ) : initialConfig n v = if v = 0 then n else 0 := rfl

/-- Evaluation of `initialConfig n` at the origin `0`. -/
@[simp, grind =]
theorem initialConfig_zero (n : ℕ) : initialConfig n 0 = n := by simp [initialConfig_def]

/-- Evaluation of `initialConfig n` at nonzero vertices `v ≠ 0`. -/
@[simp, grind =]
theorem initialConfig_ne (n : ℕ) {v : ℤ} (hv : v ≠ 0) : initialConfig n v = 0 := by
  simp [initialConfig_def, hv]

/-! ### Toppling Instructions and Diaconis–Fulton Product Space -/

/-- Outcome of a stochastic $p$-toppling at a single vertex on $\mathbb{Z}$: `none` ($\varnothing$),
`left` ($\leftarrow$), `right` ($\rightarrow$), or `both` ($\leftrightarrow$). -/
inductive ToppleInstr : Type
  | none
  | left
  | right
  | both
  deriving DecidableEq, Repr

/-- Explicit equivalence between `ToppleInstr` and `Fin 4`. -/
def toppleInstrEquivFin4 : ToppleInstr ≃ Fin 4 where
  toFun
    | .none => 0
    | .left => 1
    | .right => 2
    | .both => 3
  invFun
    | 0 => .none
    | 1 => .left
    | 2 => .right
    | 3 => .both
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp]
theorem toppleInstrEquivFin4_none : toppleInstrEquivFin4 .none = 0 := rfl

@[simp]
theorem toppleInstrEquivFin4_left : toppleInstrEquivFin4 .left = 1 := rfl

@[simp]
theorem toppleInstrEquivFin4_right : toppleInstrEquivFin4 .right = 2 := rfl

@[simp]
theorem toppleInstrEquivFin4_both : toppleInstrEquivFin4 .both = 3 := rfl

@[simp]
theorem toppleInstrEquivFin4_symm_zero : toppleInstrEquivFin4.symm 0 = .none := rfl

@[simp]
theorem toppleInstrEquivFin4_symm_one : toppleInstrEquivFin4.symm 1 = .left := rfl

@[simp]
theorem toppleInstrEquivFin4_symm_two : toppleInstrEquivFin4.symm 2 = .right := rfl

@[simp]
theorem toppleInstrEquivFin4_symm_three : toppleInstrEquivFin4.symm 3 = .both := rfl

instance : Fintype ToppleInstr :=
  Fintype.ofEquiv (Fin 4) toppleInstrEquivFin4.symm

instance : MeasurableSpace ToppleInstr := ⊤

instance : MeasurableSingletonClass ToppleInstr := ⟨fun _ ↦ trivial⟩

/-- Number of elements of `ToppleInstr`. -/
@[simp]
theorem card_toppleInstr : Fintype.card ToppleInstr = 4 :=
  (Fintype.card_congr toppleInstrEquivFin4).trans (Fintype.card_fin 4)

/-- Space `(ℤ × ℕ) → ToppleInstr` of Diaconis–Fulton instruction stacks `(ξ_{x,i})_{x∈ℤ, i∈ℕ}`. -/
abbrev StackSpace : Type := (ℤ × ℕ) → ToppleInstr

/-- Update of a configuration `η : ℤ → ℕ` after executing toppling instruction `ι` at site `x`. -/
def toppleAt (x : ℤ) (ι : ToppleInstr) (η : ℤ → ℕ) : ℤ → ℕ :=
  match ι with
  | .none => η
  | .left => fun v ↦ if v = x then η x - 1 else if v = x - 1 then η (x - 1) + 1 else η v
  | .right => fun v ↦ if v = x then η x - 1 else if v = x + 1 then η (x + 1) + 1 else η v
  | .both => fun v ↦
      if v = x then η x - 2
      else if v = x - 1 then η (x - 1) + 1
      else if v = x + 1 then η (x + 1) + 1
      else η v

/-- Definitional unfolding of `toppleAt`. -/
theorem toppleAt_def (x : ℤ) (ι : ToppleInstr) (η : ℤ → ℕ) :
    toppleAt x ι η =
      match ι with
      | .none => η
      | .left => fun v ↦ if v = x then η x - 1 else if v = x - 1 then η (x - 1) + 1 else η v
      | .right => fun v ↦ if v = x then η x - 1 else if v = x + 1 then η (x + 1) + 1 else η v
      | .both => fun v ↦
          if v = x then η x - 2
          else if v = x - 1 then η (x - 1) + 1
          else if v = x + 1 then η (x + 1) + 1
          else η v := rfl

@[simp, grind =]
theorem toppleAt_none (x : ℤ) (η : ℤ → ℕ) : toppleAt x .none η = η := rfl

@[simp, grind =]
theorem toppleAt_left_self (x : ℤ) (η : ℤ → ℕ) : toppleAt x .left η x = η x - 1 := by
  simp [toppleAt_def]

@[simp, grind =]
theorem toppleAt_left_sub_one (x : ℤ) (η : ℤ → ℕ) :
    toppleAt x .left η (x - 1) = η (x - 1) + 1 := by
  simp [toppleAt_def, show x - 1 ≠ x by omega]

@[simp, grind =]
theorem toppleAt_left_of_ne (x : ℤ) (η : ℤ → ℕ) {v : ℤ} (h1 : v ≠ x) (h2 : v ≠ x - 1) :
    toppleAt x .left η v = η v := by
  simp [toppleAt_def, h1, h2]

@[simp, grind =]
theorem toppleAt_right_self (x : ℤ) (η : ℤ → ℕ) : toppleAt x .right η x = η x - 1 := by
  simp [toppleAt_def]

@[simp, grind =]
theorem toppleAt_right_add_one (x : ℤ) (η : ℤ → ℕ) :
    toppleAt x .right η (x + 1) = η (x + 1) + 1 := by
  simp [toppleAt_def, show x + 1 ≠ x by omega]

@[simp, grind =]
theorem toppleAt_right_of_ne (x : ℤ) (η : ℤ → ℕ) {v : ℤ} (h1 : v ≠ x) (h2 : v ≠ x + 1) :
    toppleAt x .right η v = η v := by
  simp [toppleAt_def, h1, h2]

@[simp, grind =]
theorem toppleAt_both_self (x : ℤ) (η : ℤ → ℕ) : toppleAt x .both η x = η x - 2 := by
  simp [toppleAt_def]

@[simp, grind =]
theorem toppleAt_both_sub_one (x : ℤ) (η : ℤ → ℕ) :
    toppleAt x .both η (x - 1) = η (x - 1) + 1 := by
  simp [toppleAt_def, show x - 1 ≠ x by omega]

@[simp, grind =]
theorem toppleAt_both_add_one (x : ℤ) (η : ℤ → ℕ) :
    toppleAt x .both η (x + 1) = η (x + 1) + 1 := by
  simp [toppleAt_def, show x + 1 ≠ x by omega, show x + 1 ≠ x - 1 by omega]

@[simp, grind =]
theorem toppleAt_both_of_ne (x : ℤ) (η : ℤ → ℕ) {v : ℤ} (h1 : v ≠ x) (h2 : v ≠ x - 1)
    (h3 : v ≠ x + 1) : toppleAt x .both η v = η v := by
  simp [toppleAt_def, h1, h2, h3]

/-- Weight function `ToppleInstr → ℝ≥0` for $p$-topplings with `0 ≤ p ≤ 1`. -/
noncomputable def toppleWeight (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ToppleInstr → ℝ≥0
  | .none => ⟨(1 - p) ^ 2, sq_nonneg _⟩
  | .left => ⟨p * (1 - p), mul_nonneg hp0 (sub_nonneg.mpr hp1)⟩
  | .right => ⟨p * (1 - p), mul_nonneg hp0 (sub_nonneg.mpr hp1)⟩
  | .both => ⟨p ^ 2, sq_nonneg _⟩

/-- Definitional unfolding of `toppleWeight`. -/
theorem toppleWeight_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ι : ToppleInstr) :
    (toppleWeight p hp0 hp1 ι : ℝ) = match ι with
      | .none => (1 - p) ^ 2
      | .left => p * (1 - p)
      | .right => p * (1 - p)
      | .both => p ^ 2 := by
  cases ι <;> rfl

@[simp, grind =]
theorem toppleWeight_none (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (toppleWeight p hp0 hp1 .none : ℝ) = (1 - p) ^ 2 := rfl

@[simp, grind =]
theorem toppleWeight_left (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (toppleWeight p hp0 hp1 .left : ℝ) = p * (1 - p) := rfl

@[simp, grind =]
theorem toppleWeight_right (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (toppleWeight p hp0 hp1 .right : ℝ) = p * (1 - p) := rfl

@[simp, grind =]
theorem toppleWeight_both (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (toppleWeight p hp0 hp1 .both : ℝ) = p ^ 2 := rfl

/-- Total weight of `toppleWeight p hp0 hp1` across all four instructions in `ToppleInstr`. -/
theorem sum_toppleWeight_eq_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ ι : ToppleInstr, (toppleWeight p hp0 hp1 ι : ℝ≥0∞) = 1 := by
  have huniv : (Finset.univ : Finset ToppleInstr) = {.none, .left, .right, .both} := by
    ext x; cases x <;> simp
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, reduceCtorEq, or_self]
  have hreal : (1 - p) ^ 2 + (p * (1 - p) + (p * (1 - p) + p ^ 2)) = 1 := by ring
  have hcoe_fn (x : ℝ≥0) : (x : ℝ≥0∞) = ENNReal.ofReal (x : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  have hcoe : (toppleWeight p hp0 hp1 .none : ℝ≥0∞) +
      ((toppleWeight p hp0 hp1 .left : ℝ≥0∞) +
        ((toppleWeight p hp0 hp1 .right : ℝ≥0∞) +
          (toppleWeight p hp0 hp1 .both : ℝ≥0∞))) =
      ENNReal.ofReal ((1 - p) ^ 2 + (p * (1 - p) + (p * (1 - p) + p ^ 2))) := by
    rw [hcoe_fn, hcoe_fn, hcoe_fn, hcoe_fn,
      ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (by positivity)]
    simp only [toppleWeight_none, toppleWeight_left, toppleWeight_right, toppleWeight_both]
  rw [hcoe, hreal, ENNReal.ofReal_one]

/-- Probability mass function of a single $p$-toppling instruction in `ToppleInstr`. -/
noncomputable def topplePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF ToppleInstr :=
  ⟨fun ι ↦ (toppleWeight p hp0 hp1 ι : ℝ≥0∞),
    (sum_toppleWeight_eq_one p hp0 hp1) ▸ hasSum_fintype _⟩

/-- Definitional unfolding of `topplePMF`. -/
theorem topplePMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ι : ToppleInstr) :
    topplePMF p hp0 hp1 ι = (toppleWeight p hp0 hp1 ι : ℝ≥0∞) := rfl

/-- Single-site $p$-toppling probability measure on `ToppleInstr`. -/
noncomputable def toppleMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure ToppleInstr :=
  (topplePMF p hp0 hp1).toMeasure

/-- Definitional unfolding of `toppleMeasure`. -/
theorem toppleMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    toppleMeasure p hp0 hp1 = (topplePMF p hp0 hp1).toMeasure := rfl

instance (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (toppleMeasure p hp0 hp1) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Product probability measure on the Diaconis–Fulton stack space `(ℤ × ℕ) → ToppleInstr` with
i.i.d. coordinates distributed according to `toppleMeasure p hp0 hp1`. -/
noncomputable def sandpileMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure StackSpace :=
  Measure.infinitePi (fun _ : ℤ × ℕ ↦ toppleMeasure p hp0 hp1)

/-- Definitional unfolding of `sandpileMeasure`. -/
theorem sandpileMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sandpileMeasure p hp0 hp1 =
      Measure.infinitePi (fun _ : ℤ × ℕ ↦ toppleMeasure p hp0 hp1) := rfl

instance (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (sandpileMeasure p hp0 hp1) := by
  rw [sandpileMeasure_def]; infer_instance

/-! ### Leftmost-Unstable Stabilization, Stopping Time, and Observables -/

/-- Leftmost unstable vertex `inf {v ∈ ℤ | η v > 1}` (returning the `sInf` default `0` only when
`{v ∈ ℤ | 1 < η v}` is empty or unbounded below). -/
noncomputable def leftmostUnstable (η : ℤ → ℕ) : ℤ :=
  sInf {v : ℤ | 1 < η v}

/-- Definitional unfolding of `leftmostUnstable`. -/
theorem leftmostUnstable_def (η : ℤ → ℕ) : leftmostUnstable η = sInf {v : ℤ | 1 < η v} := rfl

/-- Single leftmost-unstable stabilization step `(η_k, u_k) ↦ (η_{k+1}, u_{k+1})` given stack
realization `ω : StackSpace`: if `η` is stable, both `(η, u)` remain fixed; otherwise topple
`leftmostUnstable η` using instruction `ω (x, u x)` and increment `u` at `x`. -/
noncomputable def stepFrom (ω : StackSpace) (s : (ℤ → ℕ) × (ℤ → ℕ)) :
    (ℤ → ℕ) × (ℤ → ℕ) :=
  @ite _ (IsStableConfig s.1) (Classical.propDecidable _) s
    (let x := leftmostUnstable s.1
    (toppleAt x (ω (x, s.2 x)) s.1, fun v ↦ if v = x then s.2 x + 1 else s.2 v))

/-- Definitional unfolding of `stepFrom`. -/
theorem stepFrom_def (ω : StackSpace) (s : (ℤ → ℕ) × (ℤ → ℕ)) :
    stepFrom ω s =
      @ite _ (IsStableConfig s.1) (Classical.propDecidable _) s
        (let x := leftmostUnstable s.1
        (toppleAt x (ω (x, s.2 x)) s.1, fun v ↦ if v = x then s.2 x + 1 else s.2 v)) := rfl

theorem stepFrom_of_isStableConfig {ω : StackSpace} {s : (ℤ → ℕ) × (ℤ → ℕ)}
    (hs : IsStableConfig s.1) : stepFrom ω s = s :=
  @ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hs)

theorem stepFrom_of_not_isStableConfig {ω : StackSpace} {s : (ℤ → ℕ) × (ℤ → ℕ)}
    (hs : ¬ IsStableConfig s.1) :
    stepFrom ω s =
      (toppleAt (leftmostUnstable s.1)
        (ω (leftmostUnstable s.1, s.2 (leftmostUnstable s.1))) s.1,
        fun v ↦ if v = leftmostUnstable s.1 then s.2 (leftmostUnstable s.1) + 1 else s.2 v) :=
  @ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hs)

/-- Iterative leftmost-unstable stabilization state `(η_k, u_k)` starting from `(η₀, 0)` at time
`k : ℕ`. -/
noncomputable def sandpileStateFrom (η₀ : ℤ → ℕ) : ℕ → StackSpace → (ℤ → ℕ) × (ℤ → ℕ)
  | 0, _ => (η₀, fun _ ↦ 0)
  | k + 1, ω => stepFrom ω (sandpileStateFrom η₀ k ω)

@[simp, grind =]
theorem sandpileStateFrom_zero (η₀ : ℤ → ℕ) (ω : StackSpace) :
    sandpileStateFrom η₀ 0 ω = (η₀, fun _ ↦ 0) := rfl

@[simp, grind =]
theorem sandpileStateFrom_succ (η₀ : ℤ → ℕ) (k : ℕ) (ω : StackSpace) :
    sandpileStateFrom η₀ (k + 1) ω = stepFrom ω (sandpileStateFrom η₀ k ω) := rfl

/-- Intermediate sandpile configuration `η_k^{(n)}` after `k` steps of leftmost-unstable
stabilization starting from `n δ_0`. -/
noncomputable def sandpileConfig (n k : ℕ) (ω : StackSpace) : ℤ → ℕ :=
  (sandpileStateFrom (initialConfig n) k ω).1

/-- Definitional unfolding of `sandpileConfig`. -/
theorem sandpileConfig_def (n k : ℕ) (ω : StackSpace) :
    sandpileConfig n k ω = (sandpileStateFrom (initialConfig n) k ω).1 := rfl

@[simp, grind =]
theorem sandpileConfig_zero (n : ℕ) (ω : StackSpace) :
    sandpileConfig n 0 ω = initialConfig n := rfl

@[simp, grind =]
theorem sandpileConfig_succ (n k : ℕ) (ω : StackSpace) :
    sandpileConfig n (k + 1) ω = (stepFrom ω (sandpileStateFrom (initialConfig n) k ω)).1 := rfl

/-- Odometer function `u_k^{(n)} : ℤ → ℕ` recording the number of topplings at each site during the
first `k` steps of stabilizing `n δ_0`. -/
noncomputable def sandpileOdom (n k : ℕ) (ω : StackSpace) : ℤ → ℕ :=
  (sandpileStateFrom (initialConfig n) k ω).2

/-- Definitional unfolding of `sandpileOdom`. -/
theorem sandpileOdom_def (n k : ℕ) (ω : StackSpace) :
    sandpileOdom n k ω = (sandpileStateFrom (initialConfig n) k ω).2 := rfl

@[simp, grind =]
theorem sandpileOdom_zero (n : ℕ) (ω : StackSpace) :
    sandpileOdom n 0 ω = fun _ ↦ 0 := rfl

@[simp, grind =]
theorem sandpileOdom_succ (n k : ℕ) (ω : StackSpace) :
    sandpileOdom n (k + 1) ω = (stepFrom ω (sandpileStateFrom (initialConfig n) k ω)).2 := rfl

/-- Center of mass `∑' x : ℤ, (x : ℝ) * (η x : ℝ)` of a configuration `η : ℤ → ℕ` (guarded via
finite support of `η` in downstream theorems). -/
noncomputable def centerOfMass (η : ℤ → ℕ) : ℝ :=
  ∑' x : ℤ, (x : ℝ) * (η x : ℝ)

/-- Definitional unfolding of `centerOfMass`. -/
theorem centerOfMass_def (η : ℤ → ℕ) :
    centerOfMass η = ∑' x : ℤ, (x : ℝ) * (η x : ℝ) := rfl

/-- Square center of mass `∑' x : ℤ, (x : ℝ) ^ 2 * (η x : ℝ)` of a configuration `η : ℤ → ℕ`. -/
noncomputable def sqCenterOfMass (η : ℤ → ℕ) : ℝ :=
  ∑' x : ℤ, (x : ℝ) ^ 2 * (η x : ℝ)

/-- Definitional unfolding of `sqCenterOfMass`. -/
theorem sqCenterOfMass_def (η : ℤ → ℕ) :
    sqCenterOfMass η = ∑' x : ℤ, (x : ℝ) ^ 2 * (η x : ℝ) := rfl

/-- Stabilization time `K_n = inf {k ∈ ℕ∞ | ∃ m : ℕ, k = m ∧ IsStableConfig (η_m^{(n)})}` (`⊤`
if never reached). -/
noncomputable def stabTime (n : ℕ) (ω : StackSpace) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, k = m ∧ IsStableConfig (sandpileConfig n m ω)}

/-- Definitional unfolding of `stabTime`. -/
theorem stabTime_def (n : ℕ) (ω : StackSpace) :
    stabTime n ω = sInf {k : ℕ∞ | ∃ m : ℕ, k = m ∧ IsStableConfig (sandpileConfig n m ω)} := rfl

/-- Final configuration `η_{K_n}^{(n)}` at the stabilization time `K_n` (returning `0` on the
probability-zero event `stabTime n ω = ⊤`). -/
noncomputable def finalConfig (n : ℕ) (ω : StackSpace) : ℤ → ℕ :=
  WithTop.recTopCoe (fun _ ↦ 0) (fun k ↦ sandpileConfig n k ω) (stabTime n ω)

/-- Definitional unfolding of `finalConfig`. -/
theorem finalConfig_def (n : ℕ) (ω : StackSpace) :
    finalConfig n ω =
      WithTop.recTopCoe (fun _ ↦ 0) (fun k ↦ sandpileConfig n k ω) (stabTime n ω) := rfl

/-- When stabilization occurs at finite time `k : ℕ`, `finalConfig n ω` equals
`sandpileConfig n k ω`. -/
theorem finalConfig_of_stabTime_eq_coe {n : ℕ} {ω : StackSpace} {k : ℕ}
    (hk : stabTime n ω = k) : finalConfig n ω = sandpileConfig n k ω := by
  rw [finalConfig_def, hk]; rfl

/-- Left boundary vertex `l_n = sInf {v : ℤ | 0 < η v}` of a configuration `η : ℤ → ℕ`. -/
noncomputable def leftBoundary (η : ℤ → ℕ) : ℤ :=
  sInf {v : ℤ | 0 < η v}

/-- Definitional unfolding of `leftBoundary`. -/
theorem leftBoundary_def (η : ℤ → ℕ) : leftBoundary η = sInf {v : ℤ | 0 < η v} := rfl

/-- Right boundary vertex `r_n = sSup {v : ℤ | 0 < η v}` of a configuration `η : ℤ → ℕ`. -/
noncomputable def rightBoundary (η : ℤ → ℕ) : ℤ :=
  sSup {v : ℤ | 0 < η v}

/-- Definitional unfolding of `rightBoundary`. -/
theorem rightBoundary_def (η : ℤ → ℕ) : rightBoundary η = sSup {v : ℤ | 0 < η v} := rfl

/-- Discrete limit shape interval `S_n = [l_n, r_n] ∩ ℤ` of the final configuration for `n`
particles started at the origin. -/
noncomputable def limitShape (n : ℕ) (ω : StackSpace) : Set ℤ :=
  Set.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω))

/-- Definitional unfolding of `limitShape`. -/
theorem limitShape_def (n : ℕ) (ω : StackSpace) :
    limitShape n ω =
      Set.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω)) := rfl

end Papers.arxiv_2605_10361

end
