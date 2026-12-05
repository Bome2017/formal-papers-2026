module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Della Fiore, "Pareto-type
   finite-block optimality for source codes: a constrained Markov example", arXiv:2605.03552
   (v1), https://arxiv.org/abs/2605.03552. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Constrained Four-Symbol Markov Source and Dyadic Information Cost

Formalization of the constrained four-symbol Markov source $(X_i)_{i \ge 1}$ over
$\mathcal X = \{A, B, C, D\}$, its admissible language $\mathcal A \subset \mathcal X^+$, dyadic
block probabilities, information cost $K(u)$, finite-block entropy, and the binomial law of the
$\{C, D\}$-transition count $M(X_1^n)$.

## Main declarations

- `Symbol`, `isCD`, `transitionAllowed` — the ordered four-symbol alphabet $A < B < C < D$ and
  allowed transitions $A \to \{A, C\}$, $B \to \{B, D\}$, $C, D \to \mathcal X$.
- `initPMF`, `stepPMF`, `markovKernel`, `sourcePathMeasure`, `sourceRV`, `sourceBlock`,
  `uniform_marginal` — uniform initial distribution, transition kernel, Ionescu–Tulcea path law on
  `ℕ → Symbol`, and stationarity of the uniform one-dimensional marginals.
- `IsAdmissible`, `AdmissibleWord`, `cdCount`, `blockProb`, `blockProb_admissible`,
  `blockProb_eq_zero_of_not_admissible`, `ae_isAdmissible_sourceBlock`, `infoCost`, `infoCostNat`,
  `infoCost_eq_formula`, `infoCost_eq_nat` — admissible words, dyadic block probabilities, and
  information cost formula.
- `admissibleWordsOfLength`, `admissibleBlockPMF`, `integral_block_eq_sum`,
  `measure_block_pred_eq_sum`, `expected_infoCost_eq`, `blockEntropy_eq`,
  `blockShannonEntropy_eq`, `cdCount_binomial_law`, `card_admissibleWordsOfLength_cdCount`,
  `card_admissibleWordsOfLength_cdCount_of_le`, `card_admissibleWordsOfLength_cdCount_eq` —
  finite-block expectations, block entropy $\frac{3}{2} n + \frac{1}{2}$, binomial law of
  $M(X_1^n)$, and enumeration by $\{C, D\}$-count.

## Source correspondence

In `arXiv:2605.03552v1` (Stefano Della Fiore, Section 2 and Section 4):
- Section 2: `Symbol`, `initPMF`, `stepPMF`, `markovKernel`,
  `sourcePathMeasure`, `sourceRV`, `sourceBlock`, `uniform_marginal`, `IsAdmissible`,
  `AdmissibleWord`, `cdCount`, `blockProb`, `blockProb_admissible`,
  `blockProb_eq_zero_of_not_admissible`, `ae_isAdmissible_sourceBlock`, `infoCost`, `infoCostNat`,
  `infoCost_eq_formula`, `infoCost_eq_nat`.
- Section 4: `admissibleWordsOfLength`, `admissibleBlockPMF`,
  `integral_block_eq_sum`, `measure_block_pred_eq_sum`, `expected_infoCost_eq`, `blockEntropy_eq`,
  `blockShannonEntropy_eq`, `cdCount_binomial_law`, `card_admissibleWordsOfLength_cdCount`,
  `card_admissibleWordsOfLength_cdCount_of_le`, `card_admissibleWordsOfLength_cdCount_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_03552

/-! ### Alphabet $\mathcal X = \{A, B, C, D\}$ -/

/-- The four-symbol source alphabet $\mathcal X = \{A, B, C, D\}$. -/
inductive Symbol
  | A
  | B
  | C
  | D
  deriving DecidableEq, Repr, Inhabited

/-- Canonical index of a source symbol in `Fin 4` (`A ↦ 0`, `B ↦ 1`, `C ↦ 2`, `D ↦ 3`). -/
def Symbol.toFin : Symbol → Fin 4
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3

/-- Definitional unfolding of `Symbol.toFin`. -/
lemma Symbol.toFin_def (x : Symbol) :
    x.toFin = match x with | .A => 0 | .B => 1 | .C => 2 | .D => 3 := rfl

lemma Symbol.toFin_injective : Function.Injective Symbol.toFin := by
  intro x y h
  cases x <;> cases y <;> simp_all [Symbol.toFin]

instance : LinearOrder Symbol :=
  LinearOrder.lift' Symbol.toFin Symbol.toFin_injective

@[simp] lemma symbol_A_lt_B : Symbol.A < Symbol.B := by decide
@[simp] lemma symbol_B_lt_C : Symbol.B < Symbol.C := by decide
@[simp] lemma symbol_C_lt_D : Symbol.C < Symbol.D := by decide
@[simp] lemma symbol_A_lt_C : Symbol.A < Symbol.C := by decide
@[simp] lemma symbol_A_lt_D : Symbol.A < Symbol.D := by decide
@[simp] lemma symbol_B_lt_D : Symbol.B < Symbol.D := by decide

lemma symbol_le_iff (x y : Symbol) : x ≤ y ↔ x.toFin ≤ y.toFin := Iff.rfl
lemma symbol_lt_iff (x y : Symbol) : x < y ↔ x.toFin < y.toFin := Iff.rfl

instance : Fintype Symbol where
  elems := {.A, .B, .C, .D}
  complete x := by cases x <;> simp

/-- The source alphabet has cardinality $4$. -/
@[simp]
theorem card_symbol : Fintype.card Symbol = 4 := rfl

lemma sum_symbol {M : Type*} [AddCommMonoid M] (f : Symbol → M) :
    ∑ x : Symbol, f x = f .A + f .B + f .C + f .D := by
  change ({.A, .B, .C, .D} : Finset Symbol).sum f = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

instance : MeasurableSpace Symbol := ⊤

/-- Indicator predicate for symbols in $\{C, D\}$, which incur two bits of transition cost. -/
def isCD : Symbol → Bool
  | .A => false
  | .B => false
  | .C => true
  | .D => true

/-- Definitional unfolding of `isCD`. -/
lemma isCD_def (x : Symbol) :
    isCD x = match x with | .A => false | .B => false | .C => true | .D => true := rfl

@[simp, grind =] lemma isCD_A : isCD .A = false := rfl
@[simp, grind =] lemma isCD_B : isCD .B = false := rfl
@[simp, grind =] lemma isCD_C : isCD .C = true := rfl
@[simp, grind =] lemma isCD_D : isCD .D = true := rfl

/-- Allowed one-step transitions in the constrained Markov source:
$A \to \{A, C\}$, $B \to \{B, D\}$, and $C, D \to \{A, B, C, D\}$. -/
def transitionAllowed : Symbol → Symbol → Bool
  | .A, .A => true
  | .A, .C => true
  | .A, _ => false
  | .B, .B => true
  | .B, .D => true
  | .B, _ => false
  | .C, _ => true
  | .D, _ => true

/-- Definitional unfolding of `transitionAllowed`. -/
lemma transitionAllowed_def (x y : Symbol) :
    transitionAllowed x y =
      match x, y with
      | .A, .A => true
      | .A, .C => true
      | .A, _ => false
      | .B, .B => true
      | .B, .D => true
      | .B, _ => false
      | .C, _ => true
      | .D, _ => true := rfl

@[simp, grind =] lemma transitionAllowed_A_A : transitionAllowed .A .A = true := rfl
@[simp, grind =] lemma transitionAllowed_A_B : transitionAllowed .A .B = false := rfl
@[simp, grind =] lemma transitionAllowed_A_C : transitionAllowed .A .C = true := rfl
@[simp, grind =] lemma transitionAllowed_A_D : transitionAllowed .A .D = false := rfl
@[simp, grind =] lemma transitionAllowed_B_A : transitionAllowed .B .A = false := rfl
@[simp, grind =] lemma transitionAllowed_B_B : transitionAllowed .B .B = true := rfl
@[simp, grind =] lemma transitionAllowed_B_C : transitionAllowed .B .C = false := rfl
@[simp, grind =] lemma transitionAllowed_B_D : transitionAllowed .B .D = true := rfl
@[simp, grind =] lemma transitionAllowed_C (y : Symbol) : transitionAllowed .C y = true := rfl
@[simp, grind =] lemma transitionAllowed_D (y : Symbol) : transitionAllowed .D y = true := rfl

/-! ### Constrained Markov source $(X_i)_{i \ge 1}$ -/

private lemma inv_four_add_four_ennreal :
    (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 1 := by
  have h : ((4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ : ℝ≥0) = 1 := by norm_num
  simpa using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h

private lemma inv_two_mul_inv_two_ennreal :
    (1 / 2 : ℝ≥0∞) * (1 / 2) = 1 / 4 := by
  have h : ((1 / 2 : ℝ≥0) * (1 / 2) : ℝ≥0) = 1 / 4 := by norm_num
  simpa using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h

/-- Sum of uniform weights `1 / 4` over `Symbol`. -/
lemma initPMF_sum : ∑ _x : Symbol, (1 / 4 : ℝ≥0∞) = 1 := by
  rw [sum_symbol]
  simpa [one_div] using inv_four_add_four_ennreal

/-- Uniform initial distribution on $\mathcal X = \{A, B, C, D\}$ assigning mass $1/4$ to each
symbol. -/
noncomputable def initPMF : PMF Symbol :=
  PMF.ofFintype (fun _ ↦ 1 / 4) initPMF_sum

/-- Definitional unfolding of `initPMF`. -/
lemma initPMF_def : initPMF = PMF.ofFintype (fun _ ↦ 1 / 4) initPMF_sum := rfl

@[simp, grind =]
theorem initPMF_apply (x : Symbol) : initPMF x = 1 / 4 := rfl

/-- Raw transition weight from `x` to `y` in `ℝ≥0∞`. -/
noncomputable def stepWeight (x y : Symbol) : ℝ≥0∞ :=
  if transitionAllowed x y then (if isCD x then 1 / 4 else 1 / 2) else 0

/-- Row-sum normalization of `stepWeight`. -/
lemma stepWeight_sum (x : Symbol) : ∑ y : Symbol, stepWeight x y = 1 := by
  rw [sum_symbol]
  cases x <;> simp [stepWeight, ENNReal.inv_two_add_inv_two, inv_four_add_four_ennreal]

/-- One-step transition probability mass function of the constrained Markov source:
$A \to \{A, C\}$ with $(1/2, 1/2)$, $B \to \{B, D\}$ with $(1/2, 1/2)$, and $C, D \to \mathcal X$
uniformly with $(1/4, 1/4, 1/4, 1/4)$. -/
noncomputable def stepPMF (x : Symbol) : PMF Symbol :=
  PMF.ofFintype (stepWeight x) (stepWeight_sum x)

/-- Definitional unfolding of `stepPMF`. -/
lemma stepPMF_def (x : Symbol) :
    stepPMF x = PMF.ofFintype (stepWeight x) (stepWeight_sum x) := rfl

lemma stepPMF_apply (x y : Symbol) :
    stepPMF x y = if transitionAllowed x y then (if isCD x then 1 / 4 else 1 / 2) else 0 := by
  rw [stepPMF_def, PMF.ofFintype_apply, stepWeight]

@[simp, grind =] lemma stepPMF_A_A : stepPMF .A .A = 1 / 2 := by simp [stepPMF_apply]
@[simp, grind =] lemma stepPMF_A_B : stepPMF .A .B = 0 := by simp [stepPMF_apply]
@[simp, grind =] lemma stepPMF_A_C : stepPMF .A .C = 1 / 2 := by simp [stepPMF_apply]
@[simp, grind =] lemma stepPMF_A_D : stepPMF .A .D = 0 := by simp [stepPMF_apply]
@[simp, grind =] lemma stepPMF_B_A : stepPMF .B .A = 0 := by simp [stepPMF_apply]
@[simp, grind =] lemma stepPMF_B_B : stepPMF .B .B = 1 / 2 := by simp [stepPMF_apply]
@[simp, grind =] lemma stepPMF_B_C : stepPMF .B .C = 0 := by simp [stepPMF_apply]
@[simp, grind =] lemma stepPMF_B_D : stepPMF .B .D = 1 / 2 := by simp [stepPMF_apply]
@[simp, grind =] lemma stepPMF_C (y : Symbol) : stepPMF .C y = 1 / 4 := by simp [stepPMF_apply]
@[simp, grind =] lemma stepPMF_D (y : Symbol) : stepPMF .D y = 1 / 4 := by simp [stepPMF_apply]

/-- Transition Markov kernel of the constrained four-symbol source. -/
noncomputable def markovKernel : Kernel Symbol Symbol :=
  ProbabilityTheory.Kernel.ofPMF stepPMF

/-- Definitional unfolding of `markovKernel`. -/
lemma markovKernel_def : markovKernel = ProbabilityTheory.Kernel.ofPMF stepPMF := rfl

instance : IsMarkovKernel markovKernel := by
  rw [markovKernel_def]
  infer_instance

@[simp, grind =]
theorem markovKernel_apply_singleton (x y : Symbol) :
    markovKernel x {y} = stepPMF x y := by
  rw [markovKernel_def, ProbabilityTheory.Kernel.ofPMF_apply_singleton]

/-- Path measure on `ℕ → Symbol` of the homogeneous constrained Markov source started from
`initPMF`. -/
noncomputable def sourcePathMeasure : Measure (ℕ → Symbol) :=
  TauCeti.Probability.markovChainLaw initPMF.toMeasure markovKernel

/-- Definitional unfolding of `sourcePathMeasure`. -/
lemma sourcePathMeasure_def :
    sourcePathMeasure = TauCeti.Probability.markovChainLaw initPMF.toMeasure markovKernel := rfl

instance : IsProbabilityMeasure sourcePathMeasure := by
  rw [sourcePathMeasure_def]
  infer_instance

/-- The $i$-th source symbol $X_i$ ($i \ge 1$), indexed by `ω (i - 1)`. -/
def sourceRV (i : ℕ) (ω : ℕ → Symbol) : Symbol := ω (i - 1)

/-- Definitional unfolding of `sourceRV`. -/
lemma sourceRV_def (i : ℕ) (ω : ℕ → Symbol) : sourceRV i ω = ω (i - 1) := rfl

@[simp, grind =]
lemma sourceRV_apply (i : ℕ) (ω : ℕ → Symbol) : sourceRV i ω = ω (i - 1) := rfl

/-- The length-$n$ prefix block $X_1^n = (X_1, \dots, X_n)$ of the source path. -/
def sourceBlock (n : ℕ) (ω : ℕ → Symbol) : List Symbol :=
  List.ofFn (fun j : Fin n ↦ ω j.1)

/-- Definitional unfolding of `sourceBlock`. -/
lemma sourceBlock_def (n : ℕ) (ω : ℕ → Symbol) :
    sourceBlock n ω = List.ofFn (fun j : Fin n ↦ ω j.1) := rfl

@[simp, grind =]
lemma sourceBlock_length (n : ℕ) (ω : ℕ → Symbol) : (sourceBlock n ω).length = n :=
  List.length_ofFn

@[simp, grind =]
lemma sourceBlock_zero (ω : ℕ → Symbol) : sourceBlock 0 ω = [] := rfl

@[simp, grind =]
lemma sourceBlock_getElem (n : ℕ) (ω : ℕ → Symbol) (i : ℕ) (hi : i < n) :
    (sourceBlock n ω)[i]'(by simpa using hi) = ω i := by
  simp [sourceBlock_def]

lemma sourceBlock_succ (n : ℕ) (ω : ℕ → Symbol) :
    sourceBlock (n + 1) ω = sourceBlock n ω ++ [ω n] := by
  rw [sourceBlock_def, List.ofFn_succ', List.concat_eq_append]
  rfl

private lemma initPMF_bind_stepPMF : initPMF.bind stepPMF = initPMF := by
  ext y
  rw [PMF.bind_apply, tsum_fintype, sum_symbol]
  simp only [initPMF_apply]
  have h1 : ((4 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ * 0 +
      (4 : ℝ≥0)⁻¹ * (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ * (4 : ℝ≥0)⁻¹ : ℝ≥0) = (4 : ℝ≥0)⁻¹ := by
    norm_num
  have h2 : ((4 : ℝ≥0)⁻¹ * 0 + (4 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ +
      (4 : ℝ≥0)⁻¹ * (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ * (4 : ℝ≥0)⁻¹ : ℝ≥0) = (4 : ℝ≥0)⁻¹ := by
    norm_num
  cases y
  · simpa [one_div] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h1
  · simpa [one_div] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h2
  · simpa [one_div] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h1
  · simpa [one_div] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h2

private lemma sourcePathMeasure_map_coord (k : ℕ) :
    sourcePathMeasure.map (fun ω : ℕ → Symbol ↦ ω k) = initPMF.toMeasure := by
  rw [sourcePathMeasure_def]
  induction k with
  | zero => exact TauCeti.Probability.markovChainLaw_map_eval_zero _ _
  | succ k ih =>
    rw [TauCeti.Probability.markovChainLaw_map_eval_succ, ih, markovKernel_def,
      ← PMF.toMeasure_bind, initPMF_bind_stepPMF]

/-- Every one-dimensional marginal $X_i$ ($i \ge 1$) of the constrained Markov source is uniform on
$\mathcal X = \{A, B, C, D\}$. -/
theorem uniform_marginal (i : ℕ) (hi : 1 ≤ i) (x : Symbol) :
    sourcePathMeasure {ω | sourceRV i ω = x} = 1 / 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hpre : {ω : ℕ → Symbol | sourceRV (k + 1) ω = x} =
      (fun ω : ℕ → Symbol ↦ ω k) ⁻¹' {x} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton x),
    sourcePathMeasure_map_coord k,
    PMF.toMeasure_apply_singleton initPMF x (measurableSet_singleton x), initPMF_apply]

/-- Real-valued form of `uniform_marginal`: $\mathbb{P}(X_i = x) = 1/4$ for all $i \ge 1$. -/
theorem uniform_marginal_toReal (i : ℕ) (hi : 1 ≤ i) (x : Symbol) :
    (sourcePathMeasure {ω | sourceRV i ω = x}).toReal = 1 / 4 := by
  rw [uniform_marginal i hi x]
  simp [one_div]

/-! ### Admissible strings $\mathcal A \subset \mathcal X^+$ and information cost $K(u)$ -/

/-- A finite word over $\mathcal X$ is admissible if it is nonempty and every adjacent pair
$(u_i, u_{i+1})$ is an allowed transition of the Markov source. -/
def IsAdmissible (u : List Symbol) : Prop :=
  u ≠ [] ∧ ∀ i (hi : i + 1 < u.length), transitionAllowed u[i] u[i + 1] = true

/-- Definitional unfolding of `IsAdmissible`. -/
lemma isAdmissible_def (u : List Symbol) :
    IsAdmissible u =
      (u ≠ [] ∧ ∀ i (hi : i + 1 < u.length), transitionAllowed u[i] u[i + 1] = true) := rfl

@[simp]
lemma isAdmissible_nil : ¬ IsAdmissible [] := fun h ↦ h.1 rfl

@[simp]
lemma isAdmissible_singleton (x : Symbol) : IsAdmissible [x] :=
  ⟨by simp, fun i hi ↦ by simp at hi⟩

@[simp, grind =]
lemma isAdmissible_cons_cons (x y : Symbol) (u : List Symbol) :
    IsAdmissible (x :: y :: u) ↔ transitionAllowed x y = true ∧ IsAdmissible (y :: u) := by
  constructor
  · rintro ⟨_, h⟩
    refine ⟨h 0 (by simp), ⟨by simp, fun i hi ↦ ?_⟩⟩
    exact h (i + 1) (by simpa using hi)
  · rintro ⟨hxy, _, hu⟩
    refine ⟨by simp, fun i hi ↦ ?_⟩
    rcases i with _ | j
    · simpa using hxy
    · exact hu j (by simpa using hi)

/-- Structural Boolean decision procedure for `IsAdmissible`. -/
def isAdmissibleBool : List Symbol → Bool
  | [] => false
  | [_] => true
  | x :: y :: rest => transitionAllowed x y && isAdmissibleBool (y :: rest)

lemma isAdmissible_iff_isAdmissibleBool (u : List Symbol) :
    IsAdmissible u ↔ isAdmissibleBool u = true := by
  match u with
  | [] => simp [isAdmissibleBool]
  | [x] => simp [isAdmissibleBool]
  | x :: y :: rest =>
    simp [isAdmissibleBool, isAdmissible_cons_cons, isAdmissible_iff_isAdmissibleBool (y :: rest)]

instance : DecidablePred IsAdmissible :=
  fun u ↦ decidable_of_iff (isAdmissibleBool u = true) (isAdmissible_iff_isAdmissibleBool u).symm

lemma isAdmissible_ne_nil {u : List Symbol} (hu : IsAdmissible u) : u ≠ [] := hu.1

lemma isAdmissible_length_pos {u : List Symbol} (hu : IsAdmissible u) : 0 < u.length :=
  List.length_pos_of_ne_nil hu.1

lemma isAdmissible_append_singleton_of_ne_nil {u : List Symbol} (hu : u ≠ []) (y : Symbol) :
    IsAdmissible (u ++ [y]) ↔ IsAdmissible u ∧ transitionAllowed (u.getLast hu) y = true := by
  induction u with
  | nil => exact False.elim (hu rfl)
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b rest =>
      have hne : b :: rest ≠ [] := by simp
      change IsAdmissible (a :: (b :: (rest ++ [y]))) ↔ _
      rw [isAdmissible_cons_cons, isAdmissible_cons_cons, ← List.cons_append, ih hne,
        List.getLast_cons hne]
      tauto

@[simp]
lemma isAdmissible_append_singleton (u : List Symbol) (y : Symbol) :
    IsAdmissible (u ++ [y]) ↔
      if hu : u = [] then True else IsAdmissible u ∧ transitionAllowed (u.getLast hu) y = true := by
  by_cases hu : u = []
  · subst hu; simp
  · simp [hu, isAdmissible_append_singleton_of_ne_nil hu]

lemma IsAdmissible.dropLast {u : List Symbol} (hu : IsAdmissible u) (h2 : 2 ≤ u.length) :
    IsAdmissible u.dropLast := by
  have hne : u ≠ [] := hu.1
  have hdl : u.dropLast ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hu' : IsAdmissible (u.dropLast ++ [u.getLast hne]) := by
    simpa [List.dropLast_append_getLast hne] using hu
  exact ((isAdmissible_append_singleton_of_ne_nil hdl _).mp hu').1

@[simp]
lemma isAdmissible_dropLast_of_isAdmissible {u : List Symbol} (hu : IsAdmissible u) :
    IsAdmissible u.dropLast ↔ 2 ≤ u.length := by
  refine ⟨fun hdl ↦ ?_, hu.dropLast⟩
  have hpos : 0 < u.dropLast.length := List.length_pos_of_ne_nil hdl.1
  simp only [List.length_dropLast] at hpos
  omega

lemma isAdmissible_cons (x : Symbol) (u : List Symbol) :
    IsAdmissible (x :: u) ↔
      match u with
      | [] => True
      | y :: rest => transitionAllowed x y = true ∧ IsAdmissible (y :: rest) := by
  cases u <;> simp

/-- The subtype of admissible nonempty finite strings over $\mathcal X$. -/
abbrev AdmissibleWord := { u : List Symbol // IsAdmissible u }

@[simp]
lemma isAdmissible_replicate_A (n : ℕ) : IsAdmissible (List.replicate (n + 1) Symbol.A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ]
    cases n with
    | zero => simp
    | succ m =>
      rw [List.replicate_succ] at ih ⊢
      exact (isAdmissible_cons_cons .A .A _).mpr ⟨rfl, ih⟩

instance : Infinite AdmissibleWord :=
  Infinite.of_injective
    (fun n : ℕ ↦ ⟨List.replicate (n + 1) Symbol.A, isAdmissible_replicate_A n⟩)
    fun m n h ↦ by
      have hlen := congrArg (fun w : AdmissibleWord ↦ w.1.length) h
      simpa using hlen

/-- Number of positions $i \in \{1, \dots, n - 1\}$ in $u = x_1^n$ with $x_i \in \{C, D\}$. -/
def cdCount (u : List Symbol) : ℕ := u.dropLast.countP (fun s ↦ isCD s)

/-- Definitional unfolding of `cdCount`. -/
lemma cdCount_def (u : List Symbol) : cdCount u = u.dropLast.countP (fun s ↦ isCD s) := rfl

@[simp, grind =] lemma cdCount_nil : cdCount [] = 0 := rfl
@[simp, grind =] lemma cdCount_singleton (x : Symbol) : cdCount [x] = 0 := rfl

@[simp, grind =]
lemma cdCount_cons_cons (x y : Symbol) (u : List Symbol) :
    cdCount (x :: y :: u) = (if isCD x then 1 else 0) + cdCount (y :: u) := by
  simp [cdCount_def, List.dropLast_cons_of_ne_nil, List.countP_cons, add_comm]

@[simp]
lemma cdCount_append_singleton (u : List Symbol) (y : Symbol) :
    cdCount (u ++ [y]) = u.countP (fun s ↦ isCD s) := by
  simp [cdCount_def]

lemma cdCount_append_singleton_of_ne_nil {u : List Symbol} (hu : u ≠ []) (y : Symbol) :
    cdCount (u ++ [y]) = cdCount u + (if isCD (u.getLast hu) then 1 else 0) := by
  rw [cdCount_append_singleton]
  conv_lhs => rw [← List.dropLast_append_getLast hu]
  rw [List.countP_append, List.countP_singleton, cdCount_def]

lemma cdCount_le_length_sub_one (u : List Symbol) : cdCount u ≤ u.length - 1 := by
  simpa [cdCount_def] using List.countP_le_length (l := u.dropLast) (p := fun s ↦ isCD s)

lemma cdCount_eq_sum_fin (u : List Symbol) :
    cdCount u = ∑ i : Fin (u.length - 1), if isCD u[i.1] then 1 else 0 := by
  rw [cdCount_def]
  have hlen : u.dropLast.length = u.length - 1 := List.length_dropLast
  have hcount : ∀ (l : List Symbol) (p : Symbol → Bool),
      l.countP p = ∑ i : Fin l.length, if p l[i.1] then 1 else 0 := by
    intro l p
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.countP_cons]
      change List.countP p t + (if p a = true then 1 else 0) =
        ∑ i : Fin (t.length + 1), if p (a :: t)[i.1] = true then 1 else 0
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [← ih, add_comm]
      by_cases hpa : p a = true <;> simp [hpa]
  rw [hcount]
  refine Finset.sum_equiv (Fin.castOrderIso hlen).toEquiv (by simp) fun i _ ↦ ?_
  simp [List.getElem_dropLast]

/-- Block probability $\mathbb{P}(X_1^{|u|} = u)$ for a finite word $u$ over $\mathcal X$. -/
noncomputable def blockProb (u : List Symbol) : ℝ :=
  (sourcePathMeasure {ω | sourceBlock u.length ω = u}).toReal

/-- Definitional unfolding of `blockProb`. -/
lemma blockProb_def (u : List Symbol) :
    blockProb u = (sourcePathMeasure {ω | sourceBlock u.length ω = u}).toReal := rfl

lemma blockProb_nonneg (u : List Symbol) : 0 ≤ blockProb u :=
  ENNReal.toReal_nonneg

@[simp]
lemma blockProb_nil : blockProb [] = 1 := by
  simp [blockProb_def]

private lemma sourcePathMeasure_block_eq_prod {m : ℕ} {u : List Symbol} (hu : u.length = m + 1) :
    sourcePathMeasure {ω | sourceBlock u.length ω = u} =
      initPMF u[0] * ∏ i : Fin m, stepPMF u[i.1] u[i.1 + 1] := by
  let w : Fin (m + 1) → Symbol := fun i ↦ u[i.1]'(by omega)
  let proj : (ℕ → Symbol) → (Fin (m + 1) → Symbol) := fun ω i ↦ ω i.1
  have hpre : {ω : ℕ → Symbol | sourceBlock u.length ω = u} = proj ⁻¹' {w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hu]
    constructor
    · intro h
      funext i
      have hi := congrArg (fun l : List Symbol ↦ l[i.1]?) h
      rw [List.getElem?_eq_getElem (by have := i.2; simp; omega),
        List.getElem?_eq_getElem (by have := i.2; omega), Option.some.injEq] at hi
      rw [sourceBlock_getElem (m + 1) ω i.1 i.2] at hi
      exact hi
    · intro h
      refine List.ext_getElem (by simp [hu]) fun i hi1 hi2 ↦ ?_
      have hi := congrFun h ⟨i, by simpa using hi1⟩
      rw [sourceBlock_getElem (m + 1) ω i (by omega)]
      exact hi
  have hproj : Measurable proj := by fun_prop
  rw [hpre, ← Measure.map_apply hproj (measurableSet_singleton w), sourcePathMeasure_def,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
    PMF.toMeasure_apply_singleton initPMF (w 0) (measurableSet_singleton (w 0))]
  simp [w]

private lemma stepPMF_of_transitionAllowed {x y : Symbol}
    (h : transitionAllowed x y = true) :
    stepPMF x y = (1 / 2 : ℝ≥0∞) ^ (if isCD x then 2 else 1) := by
  rw [stepPMF_apply]
  simp only [h, ↓reduceIte]
  cases hx : isCD x
  · simp
  · simp only [↓reduceIte]
    rw [pow_two, inv_two_mul_inv_two_ennreal]

private lemma stepPMF_eq_zero_of_not_transitionAllowed {x y : Symbol}
    (h : transitionAllowed x y ≠ true) :
    stepPMF x y = 0 := by
  have hf : transitionAllowed x y = false := Bool.eq_false_iff.mpr h
  simp [stepPMF_apply, hf]

private lemma sourcePathMeasure_block_admissible {u : List Symbol} (hu : IsAdmissible u) :
    sourcePathMeasure {ω | sourceBlock u.length ω = u} =
      (1 / 2 : ℝ≥0∞) ^ (u.length + 1 + cdCount u) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (isAdmissible_length_pos hu).ne'
  rw [sourcePathMeasure_block_eq_prod hm]
  have hinit : initPMF u[0] = (1 / 2 : ℝ≥0∞) ^ 2 := by
    rw [initPMF_apply, pow_two, inv_two_mul_inv_two_ennreal]
  have hprod : (∏ i : Fin m, stepPMF u[i.1] u[i.1 + 1]) =
      (1 / 2 : ℝ≥0∞) ^ (∑ i : Fin m, if isCD u[i.1] then 2 else 1) := by
    have hterm : ∀ i : Fin m,
        stepPMF u[i.1] u[i.1 + 1] = (1 / 2 : ℝ≥0∞) ^ (if isCD u[i.1] then 2 else 1) :=
      fun i ↦ stepPMF_of_transitionAllowed (hu.2 i.1 (by omega))
    simp_rw [hterm, Finset.prod_pow_eq_pow_sum]
  rw [hinit, hprod, ← pow_add]
  congr 1
  have hsum_split : (∑ i : Fin m, if isCD u[i.1] then 2 else 1) =
      m + ∑ i : Fin m, if isCD u[i.1] then 1 else 0 := by
    have hcongr : ∀ i : Fin m,
        (if isCD u[i.1] then 2 else 1) = 1 + (if isCD u[i.1] then 1 else 0) := by
      intro i; split_ifs <;> omega
    simp_rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one]
  have hcd : cdCount u = ∑ i : Fin m, if isCD u[i.1] then 1 else 0 := by
    rw [cdCount_eq_sum_fin]
    have hm' : u.length - 1 = m := by omega
    refine Finset.sum_equiv (Fin.castOrderIso hm').toEquiv (by simp) fun i _ ↦ rfl
  omega

private lemma sourcePathMeasure_block_eq_zero_of_not_admissible {u : List Symbol}
    (hne : u ≠ []) (hnot : ¬ IsAdmissible u) :
    sourcePathMeasure {ω | sourceBlock u.length ω = u} = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hne).ne'
  rw [sourcePathMeasure_block_eq_prod hm]
  rw [isAdmissible_def, not_and_or] at hnot
  rcases hnot with h | h
  · exact False.elim (h hne)
  · push Not at h
    obtain ⟨i, hi, htrans⟩ := h
    let j : Fin m := ⟨i, by omega⟩
    have hj : stepPMF u[j.1] u[j.1 + 1] = 0 :=
      stepPMF_eq_zero_of_not_transitionAllowed htrans
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]

private lemma toReal_one_div_two_pow (k : ℕ) :
    ((1 / 2 : ℝ≥0∞) ^ k).toReal = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [ENNReal.toReal_pow, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    zpow_neg, zpow_natCast, inv_pow]

/-- Exact dyadic probability of an admissible block $u$:
$\mathbb{P}(X_1^{|u|} = u) = 2^{-(|u| + 1 + M(u))}$. -/
theorem blockProb_admissible {u : List Symbol} (hu : IsAdmissible u) :
    blockProb u = (2 : ℝ) ^ (-((u.length + 1 + cdCount u : ℕ) : ℤ)) := by
  rw [blockProb_def, sourcePathMeasure_block_admissible hu, toReal_one_div_two_pow]

/-- Every nonempty inadmissible block has probability zero under `sourcePathMeasure`. -/
theorem blockProb_eq_zero_of_not_admissible {u : List Symbol}
    (hne : u ≠ []) (hnot : ¬ IsAdmissible u) :
    blockProb u = 0 := by
  rw [blockProb_def, sourcePathMeasure_block_eq_zero_of_not_admissible hne hnot,
    ENNReal.toReal_zero]

/-- For every block length $n \ge 1$, the source block $X_1^n$ is almost surely admissible. -/
theorem ae_isAdmissible_sourceBlock {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂sourcePathMeasure, IsAdmissible (sourceBlock n ω) := by
  rw [ae_iff]
  let bad : Finset (Fin n → Symbol) :=
    Finset.univ.filter (fun w : Fin n → Symbol ↦ ¬ IsAdmissible (List.ofFn w))
  have hsub : {ω : ℕ → Symbol | ¬ IsAdmissible (sourceBlock n ω)} ⊆
      ⋃ w ∈ bad, {ω : ℕ → Symbol | sourceBlock n ω = List.ofFn w} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    refine ⟨fun j : Fin n ↦ ω j.1, ?_, rfl⟩
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hω
  refine measure_mono_null hsub
    ((measure_biUnion_null_iff bad.countable_toSet).mpr fun w hw ↦ ?_)
  have hnot : ¬ IsAdmissible (List.ofFn w) := (Finset.mem_filter.mp hw).2
  have hne : List.ofFn w ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hlen : (List.ofFn w).length = n := List.length_ofFn
  simpa [hlen] using sourcePathMeasure_block_eq_zero_of_not_admissible hne hnot

/-- Information cost $K(u) := -\log_2 \mathbb{P}(X_1^{|u|} = u)$ of a finite word $u$. -/
noncomputable def infoCost (u : List Symbol) : ℝ := -Real.logb 2 (blockProb u)

/-- Definitional unfolding of `infoCost`. -/
lemma infoCost_def (u : List Symbol) : infoCost u = -Real.logb 2 (blockProb u) := rfl

/-- Integer-valued information cost $K_{\mathbb{N}}(u) := |u| + 1 + M(u)$ on admissible words. -/
def infoCostNat (u : List Symbol) : ℕ := u.length + 1 + cdCount u

/-- Definitional unfolding of `infoCostNat`. -/
lemma infoCostNat_def (u : List Symbol) : infoCostNat u = u.length + 1 + cdCount u := rfl

@[simp, grind =]
lemma infoCostNat_singleton (x : Symbol) : infoCostNat [x] = 2 := rfl

@[simp]
lemma infoCostNat_append_singleton {u : List Symbol} (hu : u ≠ []) (y : Symbol) :
    infoCostNat (u ++ [y]) = infoCostNat u + (if isCD (u.getLast hu) then 2 else 1) := by
  rw [infoCostNat_def, infoCostNat_def, List.length_append, List.length_singleton,
    cdCount_append_singleton_of_ne_nil hu y]
  split_ifs <;> omega

/-- On admissible words $u$, `infoCost u` equals the integer cost `(infoCostNat u : ℝ)`. -/
theorem infoCost_eq_nat {u : List Symbol} (hu : IsAdmissible u) :
    infoCost u = (infoCostNat u : ℝ) := by
  rw [infoCost_def, blockProb_admissible hu, ← infoCostNat_def, zpow_neg, zpow_natCast,
    Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

/-- Additive transition-cost formula for $K(u)$ on admissible words:
$K(x_1^n) = 2 + \sum_{i=1}^{n-1} \bigl(\mathbf{1}_{\{x_i \in \{A,B\}\}} +
2 \mathbf{1}_{\{x_i \in \{C,D\}\}}\bigr)$. -/
theorem infoCost_eq_formula {u : List Symbol} (hu : IsAdmissible u) :
    infoCost u = 2 + ∑ i : Fin (u.length - 1), (if isCD u[i.1] then (2 : ℝ) else 1) := by
  rw [infoCost_eq_nat hu, infoCostNat_def, cdCount_eq_sum_fin]
  have hlen : 1 ≤ u.length := isAdmissible_length_pos hu
  have hsum : ∑ i : Fin (u.length - 1), (if isCD u[i.1] then (2 : ℝ) else 1) =
      ((u.length - 1 : ℕ) : ℝ) +
        ∑ i : Fin (u.length - 1), (if isCD u[i.1] then (1 : ℝ) else 0) := by
    have hcongr : ∀ i : Fin (u.length - 1),
        (if isCD u[i.1] then (2 : ℝ) else 1) = 1 + (if isCD u[i.1] then (1 : ℝ) else 0) := by
      intro i; split_ifs <;> norm_num
    simp_rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
  rw [hsum]
  have hsub : ((u.length - 1 : ℕ) : ℝ) = (u.length : ℝ) - 1 := by
    rw [Nat.cast_sub hlen, Nat.cast_one]
  have hite : ((∑ i : Fin (u.length - 1), if isCD u[i.1] then 1 else 0 : ℕ) : ℝ) =
      ∑ i : Fin (u.length - 1), (if isCD u[i.1] then (1 : ℝ) else 0) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [Nat.cast_add, Nat.cast_add, hite, hsub]
  ring

/-! ### Finite-block expectations, block entropy, and binomial law of $M(X_1^n)$ -/

/-- Embedding from filtered tuples `Fin n → Symbol` into `AdmissibleWord`. -/
def ofFnEmbedding (n : ℕ) :
    ↥(Finset.univ.filter (fun w : Fin n → Symbol ↦ IsAdmissible (List.ofFn w))) ↪
      AdmissibleWord where
  toFun w := ⟨List.ofFn w.1, (Finset.mem_filter.mp w.2).2⟩
  inj' w₁ w₂ h := by
    ext i
    exact congrFun (List.ofFn_injective (Subtype.ext_iff.mp h)) i

@[simp]
lemma ofFnEmbedding_apply (n : ℕ)
    (w : ↥(Finset.univ.filter (fun w : Fin n → Symbol ↦ IsAdmissible (List.ofFn w)))) :
    (ofFnEmbedding n w).1 = List.ofFn w.1 := rfl

/-- Finite set of all admissible words of length `n`. -/
def admissibleWordsOfLength (n : ℕ) : Finset AdmissibleWord :=
  (Finset.univ.filter (fun w : Fin n → Symbol ↦ IsAdmissible (List.ofFn w))).attach.map
    (ofFnEmbedding n)

/-- Definitional unfolding of `admissibleWordsOfLength`. -/
lemma admissibleWordsOfLength_def (n : ℕ) :
    admissibleWordsOfLength n =
      (Finset.univ.filter (fun w : Fin n → Symbol ↦ IsAdmissible (List.ofFn w))).attach.map
        (ofFnEmbedding n) := rfl

@[simp, grind =]
theorem mem_admissibleWordsOfLength (n : ℕ) (u : AdmissibleWord) :
    u ∈ admissibleWordsOfLength n ↔ u.1.length = n := by
  rw [admissibleWordsOfLength_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨w, hw⟩, _, rfl⟩
    simp
  · intro hlen
    let w : Fin n → Symbol := fun i ↦ u.1[i.1]'(by omega)
    have hlist : List.ofFn w = u.1 :=
      List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp [w]
    have hw : w ∈ Finset.univ.filter (fun w : Fin n → Symbol ↦ IsAdmissible (List.ofFn w)) := by
      simp [hlist, u.2]
    exact ⟨⟨w, hw⟩, Finset.mem_attach _ _, Subtype.ext hlist⟩

private lemma sum_finFun_eq_sum_admissibleWords {M : Type*} [AddCommMonoid M]
    (n : ℕ) (F : List Symbol → M)
    (hzero : ∀ u : List Symbol, u.length = n → ¬ IsAdmissible u → F u = 0) :
    (∑ w : Fin n → Symbol, F (List.ofFn w)) = ∑ u ∈ admissibleWordsOfLength n, F u.1 := by
  rw [admissibleWordsOfLength_def, Finset.sum_map]
  simp only [ofFnEmbedding_apply]
  have hcoe : (∑ x ∈ (Finset.univ.filter
      (fun w : Fin n → Symbol ↦ IsAdmissible (List.ofFn w))).attach, F (List.ofFn x.1)) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Symbol ↦ IsAdmissible (List.ofFn w)),
        F (List.ofFn w) :=
    Finset.sum_attach
      (Finset.univ.filter (fun w : Fin n → Symbol ↦ IsAdmissible (List.ofFn w)))
      (fun w ↦ F (List.ofFn w))
  rw [hcoe]
  exact (Finset.sum_filter_of_ne fun w _ hne ↦ by
    by_contra hadm
    exact hne (hzero (List.ofFn w) List.length_ofFn hadm)).symm

/-- Bochner integral of any block function $f(X_1^n)$ ($n \ge 1$) equals the dyadic-weighted sum
over `admissibleWordsOfLength n`. -/
theorem integral_block_eq_sum {n : ℕ} (hn : 1 ≤ n) (f : List Symbol → ℝ) :
    ∫ ω, f (sourceBlock n ω) ∂sourcePathMeasure =
      ∑ u ∈ admissibleWordsOfLength n, (2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) * f u.1 := by
  let Φ : (ℕ → Symbol) → (Fin n → Symbol) := fun ω j ↦ ω j.1
  have hΦ : Measurable Φ := by fun_prop
  let g : (Fin n → Symbol) → ℝ := fun w ↦ f (List.ofFn w)
  have hg_meas : Measurable g := measurable_of_countable g
  have hmap : ∫ ω, g (Φ ω) ∂sourcePathMeasure = ∫ w, g w ∂(sourcePathMeasure.map Φ) :=
    (integral_map hΦ.aemeasurable hg_meas.stronglyMeasurable.aestronglyMeasurable).symm
  have : IsFiniteMeasure (sourcePathMeasure.map Φ) := Measure.isFiniteMeasure_map _ _
  change (∫ ω, g (Φ ω) ∂sourcePathMeasure) = _
  rw [hmap, integral_fintype Integrable.of_finite]
  have hterm : ∀ w : Fin n → Symbol,
      (sourcePathMeasure.map Φ).real {w} • g w =
        if IsAdmissible (List.ofFn w) then
          (2 : ℝ) ^ (-(infoCostNat (List.ofFn w) : ℤ)) * f (List.ofFn w)
        else 0 := by
    intro w
    have hpre : Φ ⁻¹' {w} = {ω : ℕ → Symbol | sourceBlock n ω = List.ofFn w} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, sourceBlock_def]
      exact ⟨fun h ↦ by subst h; rfl,
        fun h ↦ funext fun j ↦ by
          have hj := congrArg (fun l : List Symbol ↦ l[j.1]?) h
          simpa using hj⟩
    have hlen : (List.ofFn w).length = n := List.length_ofFn
    rw [Measure.real, Measure.map_apply hΦ (measurableSet_singleton w), hpre, smul_eq_mul]
    split_ifs with hadm
    · have hb : ((sourcePathMeasure {ω | sourceBlock n ω = List.ofFn w}).toReal) =
          (2 : ℝ) ^ (-(infoCostNat (List.ofFn w) : ℤ)) := by
        simpa [hlen, blockProb_def, infoCostNat_def] using blockProb_admissible hadm
      rw [hb]
    · have hne : List.ofFn w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hb : sourcePathMeasure {ω | sourceBlock n ω = List.ofFn w} = 0 := by
        simpa [hlen] using sourcePathMeasure_block_eq_zero_of_not_admissible hne hadm
      rw [hb, ENNReal.toReal_zero, zero_mul]
  simp_rw [hterm]
  have h1 := sum_finFun_eq_sum_admissibleWords n
    (fun u ↦ if IsAdmissible u then (2 : ℝ) ^ (-(infoCostNat u : ℤ)) * f u else 0)
    (fun u _ hadm ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hadm h))
  refine h1.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
  have hadm : IsAdmissible u.1 := u.2
  simp only [hadm, ↓reduceIte]

/-- Event probability $\mathbb{P}(P(X_1^n))$ ($n \ge 1$) equals the dyadic-weighted sum over
admissible words of length $n$ satisfying $P$. -/
theorem measure_block_pred_eq_sum {n : ℕ} (hn : 1 ≤ n) (P : List Symbol → Prop)
    [DecidablePred P] :
    (sourcePathMeasure {ω | P (sourceBlock n ω)}).toReal =
      ∑ u ∈ admissibleWordsOfLength n,
        if P u.1 then (2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) else 0 := by
  let Φ : (ℕ → Symbol) → (Fin n → Symbol) := fun ω j ↦ ω j.1
  have hΦ : Measurable Φ := by fun_prop
  have hmeas : MeasurableSet {ω : ℕ → Symbol | P (sourceBlock n ω)} := by
    have hpre : {ω : ℕ → Symbol | P (sourceBlock n ω)} =
        Φ ⁻¹' {w : Fin n → Symbol | P (List.ofFn w)} := rfl
    rw [hpre]
    exact hΦ MeasurableSet.of_discrete
  have hint := integral_block_eq_sum hn (fun u ↦ if P u then (1 : ℝ) else 0)
  have hind : (fun ω : ℕ → Symbol ↦ if P (sourceBlock n ω) then (1 : ℝ) else 0) =
      ({ω : ℕ → Symbol | P (sourceBlock n ω)} : Set (ℕ → Symbol)).indicator 1 := by
    ext ω
    simp [Set.indicator]
  rw [hind, integral_indicator_one hmeas] at hint
  change (sourcePathMeasure {ω | P (sourceBlock n ω)}).toReal = _ at hint
  rw [hint]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs <;> simp

private lemma sum_admissibleWords_dyadic_ennreal {n : ℕ} (hn : 1 ≤ n) :
    ∑ u ∈ admissibleWordsOfLength n, (1 / 2 : ℝ≥0∞) ^ infoCostNat u.1 = 1 := by
  let Φ : (ℕ → Symbol) → (Fin n → Symbol) := fun ω j ↦ ω j.1
  have hΦ : Measurable Φ := by fun_prop
  have hsum1 : (∑ w : Fin n → Symbol, (sourcePathMeasure.map Φ) {w}) = 1 := by
    have hbi : (⋃ w ∈ (Finset.univ : Finset (Fin n → Symbol)), ({w} : Set (Fin n → Symbol))) =
        Set.univ := by ext w; simp
    rw [← measure_univ (μ := sourcePathMeasure), ← Set.preimage_univ (f := Φ),
      ← Measure.map_apply hΦ MeasurableSet.univ, ← hbi,
      measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun w _ ↦ measurableSet_singleton w)]
  have hterm : ∀ w : Fin n → Symbol,
      (sourcePathMeasure.map Φ) {w} =
        if IsAdmissible (List.ofFn w) then (1 / 2 : ℝ≥0∞) ^ infoCostNat (List.ofFn w) else 0 := by
    intro w
    have hpre : Φ ⁻¹' {w} = {ω : ℕ → Symbol | sourceBlock n ω = List.ofFn w} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, sourceBlock_def]
      exact ⟨fun h ↦ by subst h; rfl,
        fun h ↦ funext fun j ↦ by
          have hj := congrArg (fun l : List Symbol ↦ l[j.1]?) h
          simpa using hj⟩
    have hlen : (List.ofFn w).length = n := List.length_ofFn
    rw [Measure.map_apply hΦ (measurableSet_singleton w), hpre]
    split_ifs with hadm
    · simpa [hlen, infoCostNat_def] using sourcePathMeasure_block_admissible hadm
    · have hne : List.ofFn w ≠ [] := List.ne_nil_of_length_pos (by omega)
      simpa [hlen] using sourcePathMeasure_block_eq_zero_of_not_admissible hne hadm
  simp_rw [hterm] at hsum1
  have hsum2 : (∑ w : Fin n → Symbol,
      if IsAdmissible (List.ofFn w) then (1 / 2 : ℝ≥0∞) ^ infoCostNat (List.ofFn w) else 0) =
      ∑ u ∈ admissibleWordsOfLength n, (1 / 2 : ℝ≥0∞) ^ infoCostNat u.1 := by
    refine (sum_finFun_eq_sum_admissibleWords n
      (fun u ↦ if IsAdmissible u then (1 / 2 : ℝ≥0∞) ^ infoCostNat u else 0)
      (fun u _ hadm ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hadm h))).trans
      (Finset.sum_congr rfl fun u _ ↦ ?_)
    have hadm : IsAdmissible u.1 := u.2
    simp only [hadm, ↓reduceIte]
  exact hsum2.symm.trans (by convert hsum1)

/-- Normalization of `admissibleBlockPMF` over `admissibleWordsOfLength n`. -/
lemma admissibleBlockPMF_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ u ∈ admissibleWordsOfLength n,
      (if u.1.length = n then (1 / 2 : ℝ≥0∞) ^ infoCostNat u.1 else 0) = 1 := by
  have hcongr : ∑ u ∈ admissibleWordsOfLength n,
      (if u.1.length = n then (1 / 2 : ℝ≥0∞) ^ infoCostNat u.1 else 0) =
      ∑ u ∈ admissibleWordsOfLength n, (1 / 2 : ℝ≥0∞) ^ infoCostNat u.1 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp [(mem_admissibleWordsOfLength n u).mp hu]
  rw [hcongr]
  exact sum_admissibleWords_dyadic_ennreal hn

/-- Finite-block probability mass function on `AdmissibleWord` induced by the length-$n$ block
$X_1^n$ ($n \ge 1$). -/
noncomputable def admissibleBlockPMF (n : ℕ) (hn : 1 ≤ n) : PMF AdmissibleWord :=
  PMF.ofFinset
    (fun u : AdmissibleWord ↦ if u.1.length = n then (1 / 2 : ℝ≥0∞) ^ infoCostNat u.1 else 0)
    (admissibleWordsOfLength n)
    (admissibleBlockPMF_sum hn)
    (fun u hu ↦ by simp [(mem_admissibleWordsOfLength n u).not.mp hu])

/-- Definitional unfolding of `admissibleBlockPMF`. -/
lemma admissibleBlockPMF_def (n : ℕ) (hn : 1 ≤ n) :
    admissibleBlockPMF n hn =
      PMF.ofFinset
        (fun u : AdmissibleWord ↦ if u.1.length = n then (1 / 2 : ℝ≥0∞) ^ infoCostNat u.1 else 0)
        (admissibleWordsOfLength n)
        (admissibleBlockPMF_sum hn)
        (fun u hu ↦ by simp [(mem_admissibleWordsOfLength n u).not.mp hu]) := rfl

@[simp, grind =]
theorem admissibleBlockPMF_apply (n : ℕ) (hn : 1 ≤ n) (u : AdmissibleWord) :
    admissibleBlockPMF n hn u =
      if u.1.length = n then (1 / 2 : ℝ≥0∞) ^ infoCostNat u.1 else 0 := rfl

@[simp]
theorem support_admissibleBlockPMF (n : ℕ) (hn : 1 ≤ n) :
    (admissibleBlockPMF n hn).support = (admissibleWordsOfLength n : Set AdmissibleWord) := by
  ext u
  rw [PMF.mem_support_iff, admissibleBlockPMF_apply, Finset.mem_coe, mem_admissibleWordsOfLength]
  split_ifs with h
  · simp [h]
  · simp [h]

noncomputable instance instFintypeSupportAdmissibleBlockPMF (n : ℕ) (hn : 1 ≤ n) :
    Fintype (admissibleBlockPMF n hn).support :=
  Fintype.ofFinset (admissibleWordsOfLength n) fun u ↦ by
    rw [support_admissibleBlockPMF, Finset.mem_coe]

private lemma integrable_and_integral_sum_isCD (m : ℕ) :
    Integrable (fun ω : ℕ → Symbol ↦ ∑ i : Fin m, (if isCD (ω i.1) then (2 : ℝ) else 1))
      sourcePathMeasure ∧
    ∫ ω : ℕ → Symbol, (∑ i : Fin m, (if isCD (ω i.1) then (2 : ℝ) else 1))
      ∂sourcePathMeasure = (m : ℝ) * (3 / 2 : ℝ) := by
  have hsingle : ∀ k : ℕ,
      Integrable (fun ω : ℕ → Symbol ↦ if isCD (ω k) then (2 : ℝ) else 1) sourcePathMeasure ∧
      ∫ ω : ℕ → Symbol, (if isCD (ω k) then (2 : ℝ) else 1) ∂sourcePathMeasure = 3 / 2 := by
    intro k
    let g : Symbol → ℝ := fun x ↦ if isCD x then 2 else 1
    have hg : Measurable g := measurable_of_countable g
    have hint : Integrable (fun ω : ℕ → Symbol ↦ g (ω k)) sourcePathMeasure :=
      Integrable.of_bound (hg.comp (measurable_pi_apply k)).aestronglyMeasurable 2
        (ae_of_all _ fun ω ↦ by simp only [g]; split_ifs <;> norm_num)
    have hmap : ∫ ω : ℕ → Symbol, g (ω k) ∂sourcePathMeasure =
        ∫ x : Symbol, g x ∂(sourcePathMeasure.map (fun ω ↦ ω k)) :=
      (integral_map (measurable_pi_apply k).aemeasurable
        hg.stronglyMeasurable.aestronglyMeasurable).symm
    have hmass : ∀ x : Symbol, initPMF.toMeasure.real {x} = 1 / 4 := fun x ↦ by
      rw [Measure.real, PMF.toMeasure_apply_singleton initPMF x (measurableSet_singleton x),
        initPMF_apply]
      simp [one_div]
    refine ⟨hint, ?_⟩
    change (∫ ω : ℕ → Symbol, g (ω k) ∂sourcePathMeasure) = 3 / 2
    rw [hmap, sourcePathMeasure_map_coord k, integral_fintype Integrable.of_finite, sum_symbol]
    simp only [smul_eq_mul, hmass, g]
    norm_num
  induction m with
  | zero => simp
  | succ m ih =>
    have hcongr :
        (fun ω : ℕ → Symbol ↦ ∑ i : Fin (m + 1), if isCD (ω i.1) then (2 : ℝ) else 1) =
        (fun ω : ℕ → Symbol ↦ (∑ i : Fin m, if isCD (ω i.1) then (2 : ℝ) else 1) +
          (if isCD (ω m) then (2 : ℝ) else 1)) := by
      ext ω
      rw [Fin.sum_univ_castSucc]
      simp
    rw [hcongr]
    obtain ⟨hint1, hi1⟩ := ih
    obtain ⟨hint2, hi2⟩ := hsingle m
    refine ⟨hint1.add hint2, ?_⟩
    rw [integral_add hint1 hint2, hi1, hi2]
    push_cast
    ring

/-- Expected information cost of a length-$n$ block ($n \ge 1$):
$\mathbb{E}[K(X_1^n)] = \frac{3}{2} n + \frac{1}{2}$. -/
theorem expected_infoCost_eq {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, infoCost (sourceBlock n ω) ∂sourcePathMeasure = (3 / 2 : ℝ) * n + 1 / 2 := by
  have hae : (fun ω : ℕ → Symbol ↦ infoCost (sourceBlock n ω)) =ᵐ[sourcePathMeasure]
      fun ω : ℕ → Symbol ↦ 2 + ∑ i : Fin (n - 1), (if isCD (ω i.1) then (2 : ℝ) else 1) := by
    filter_upwards [ae_isAdmissible_sourceBlock hn] with ω hω
    rw [infoCost_eq_formula hω]
    congr 1
    have hlen : (sourceBlock n ω).length = n := sourceBlock_length n ω
    refine Finset.sum_equiv (Fin.castOrderIso (by rw [hlen])).toEquiv (by simp) fun i _ ↦ ?_
    have hi : i.1 < n := by have := i.2; omega
    simp [sourceBlock_getElem n ω i.1 hi]
  rw [integral_congr_ae hae]
  obtain ⟨hint_sum, hi_sum⟩ := integrable_and_integral_sum_isCD (n - 1)
  rw [integral_add (integrable_const 2) hint_sum, integral_const, probReal_univ, one_smul, hi_sum]
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hsub]
  ring

private lemma negMulLog_two_zpow_neg (k : ℕ) :
    Real.negMulLog ((2 : ℝ) ^ (-(k : ℤ))) =
      Real.log 2 * ((2 : ℝ) ^ (-(k : ℤ)) * (k : ℝ)) := by
  rw [Real.negMulLog_def, zpow_neg, zpow_natCast]
  dsimp only
  rw [Real.log_inv, Real.log_pow]
  ring

/-- Base-$2$ Shannon entropy of the length-$n$ block distribution ($n \ge 1$):
$H_2(X_1^n) = \frac{3}{2} n + \frac{1}{2}$. -/
theorem blockEntropy_eq {n : ℕ} (hn : 1 ≤ n) :
    InformationTheory.pmfEntropyBase 2 (admissibleBlockPMF n hn).restrictSupport =
      (3 / 2 : ℝ) * n + 1 / 2 := by
  rw [InformationTheory.pmfEntropyBase_def]
  let e : ↥(admissibleBlockPMF n hn).support ≃ ↥(admissibleWordsOfLength n) :=
    { toFun := fun u ↦ ⟨u.1, by
        have hu := (PMF.mem_support_iff (admissibleBlockPMF n hn) u.1).mp u.2
        rw [admissibleBlockPMF_apply] at hu
        refine (mem_admissibleWordsOfLength n u.1).mpr ?_
        by_contra hlen
        simp [hlen] at hu⟩
      invFun := fun u ↦ ⟨u.1, by
        have hu := (mem_admissibleWordsOfLength n u.1).mp u.2
        rw [PMF.mem_support_iff, admissibleBlockPMF_apply]
        simp [hu]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum1 : ∑ u : ↥(admissibleBlockPMF n hn).support,
      Real.negMulLog ((admissibleBlockPMF n hn).restrictSupport u).toReal =
      ∑ u ∈ admissibleWordsOfLength n,
        Real.negMulLog (admissibleBlockPMF n hn u).toReal := by
    rw [← Finset.sum_coe_sort (admissibleWordsOfLength n)]
    exact Fintype.sum_equiv e _ _ fun u ↦ rfl
  have hsum2 : ∑ u ∈ admissibleWordsOfLength n,
      Real.negMulLog (admissibleBlockPMF n hn u).toReal =
      Real.log 2 * ((3 / 2 : ℝ) * n + 1 / 2) := by
    have hterm : ∀ u ∈ admissibleWordsOfLength n,
        Real.negMulLog (admissibleBlockPMF n hn u).toReal =
          Real.log 2 * ((2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) * infoCost u.1) := by
      intro u hu
      have hlen : u.1.length = n := (mem_admissibleWordsOfLength n u).mp hu
      rw [admissibleBlockPMF_apply]
      simp only [hlen, ↓reduceIte]
      rw [toReal_one_div_two_pow, negMulLog_two_zpow_neg, infoCost_eq_nat u.2]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← integral_block_eq_sum hn infoCost,
      expected_infoCost_eq hn]
  rw [hsum1, hsum2, Nat.cast_ofNat, mul_div_cancel_left₀ _ (Real.log_pos (by norm_num)).ne']

/-- Base-$e$ Shannon entropy of the length-$n$ block distribution `admissibleBlockPMF n hn`
($n \ge 1$): $H_1(X_1^n) = (\ln 2) \bigl(\frac{3}{2} n + \frac{1}{2}\bigr)$. -/
theorem blockShannonEntropy_eq {n : ℕ} (hn : 1 ≤ n) :
    InformationTheory.pmfShannonEntropy (admissibleBlockPMF n hn) =
      ENNReal.ofReal (Real.log 2 * ((3 / 2 : ℝ) * n + 1 / 2)) := by
  rw [InformationTheory.pmfShannonEntropy_def]
  have hzero : ∀ u ∉ admissibleWordsOfLength n,
      ENNReal.ofReal (-(admissibleBlockPMF n hn u).toReal *
        Real.log (admissibleBlockPMF n hn u).toReal) = 0 := by
    intro u hu
    have hlen : u.1.length ≠ n := (mem_admissibleWordsOfLength n u).not.mp hu
    simp [admissibleBlockPMF_apply, hlen]
  rw [tsum_eq_sum hzero]
  have hterm : ∀ u ∈ admissibleWordsOfLength n,
      -(admissibleBlockPMF n hn u).toReal * Real.log (admissibleBlockPMF n hn u).toReal =
        Real.log 2 * ((2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) * (infoCostNat u.1 : ℝ)) := by
    intro u hu
    have hlen : u.1.length = n := (mem_admissibleWordsOfLength n u).mp hu
    rw [admissibleBlockPMF_apply]
    simp only [hlen, ↓reduceIte, toReal_one_div_two_pow]
    have hlog := negMulLog_two_zpow_neg (infoCostNat u.1)
    rw [Real.negMulLog_def] at hlog
    dsimp only at hlog
    exact hlog
  have hnonneg : ∀ u ∈ admissibleWordsOfLength n,
      0 ≤ -(admissibleBlockPMF n hn u).toReal * Real.log (admissibleBlockPMF n hn u).toReal := by
    intro u hu
    rw [hterm u hu]
    exact mul_nonneg (Real.log_nonneg (by norm_num))
      (mul_nonneg (zpow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg]
  congr 1
  have hterm' : ∀ u ∈ admissibleWordsOfLength n,
      -(admissibleBlockPMF n hn u).toReal * Real.log (admissibleBlockPMF n hn u).toReal =
        Real.log 2 * ((2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) * infoCost u.1) := fun u hu ↦ by
    rw [hterm u hu, infoCost_eq_nat u.2]
  rw [Finset.sum_congr rfl hterm', ← Finset.mul_sum, ← integral_block_eq_sum hn infoCost,
    expected_infoCost_eq hn]

private def flipSymbol : Symbol → Symbol
  | .A => .C
  | .B => .D
  | .C => .A
  | .D => .B

private lemma flipSymbol_involutive (x : Symbol) : flipSymbol (flipSymbol x) = x := by
  cases x <;> rfl

private lemma isCD_flipSymbol (x : Symbol) : isCD (flipSymbol x) = !isCD x := by
  cases x <;> rfl

private lemma transitionAllowed_flipSymbol (x y : Symbol) :
    transitionAllowed x (flipSymbol y) = transitionAllowed x y := by
  cases x <;> cases y <;> rfl

private def flipLast (u : AdmissibleWord) : AdmissibleWord :=
  ⟨u.1.dropLast ++ [flipSymbol (u.1.getLast (isAdmissible_ne_nil u.2))], by
    by_cases h : u.1.dropLast = []
    · rw [h, List.nil_append]
      exact isAdmissible_singleton _
    · rw [isAdmissible_append_singleton_of_ne_nil h]
      have hu_eq : u.1 = u.1.dropLast ++ [u.1.getLast (isAdmissible_ne_nil u.2)] :=
        (List.dropLast_append_getLast (isAdmissible_ne_nil u.2)).symm
      have hu' : IsAdmissible (u.1.dropLast ++ [u.1.getLast (isAdmissible_ne_nil u.2)]) :=
        hu_eq ▸ u.2
      obtain ⟨hdl, htrans⟩ := (isAdmissible_append_singleton_of_ne_nil h _).mp hu'
      exact ⟨hdl, by simpa [transitionAllowed_flipSymbol] using htrans⟩⟩

private lemma flipLast_length (u : AdmissibleWord) : (flipLast u).1.length = u.1.length := by
  simp [flipLast, Nat.sub_add_cancel (isAdmissible_length_pos u.2)]

private lemma cdCount_flipLast (u : AdmissibleWord) : cdCount (flipLast u).1 = cdCount u.1 := by
  simp [flipLast, cdCount_def]

private lemma getLast_flipLast (u : AdmissibleWord) :
    (flipLast u).1.getLast (isAdmissible_ne_nil (flipLast u).2) =
      flipSymbol (u.1.getLast (isAdmissible_ne_nil u.2)) := by
  simp [flipLast]

private lemma isCD_getLast_flipLast (u : AdmissibleWord) :
    isCD ((flipLast u).1.getLast (isAdmissible_ne_nil (flipLast u).2)) =
      !isCD (u.1.getLast (isAdmissible_ne_nil u.2)) := by
  rw [getLast_flipLast, isCD_flipSymbol]

private lemma flipLast_involutive (u : AdmissibleWord) : flipLast (flipLast u) = u := by
  ext1
  change (flipLast u).1.dropLast ++
    [flipSymbol ((flipLast u).1.getLast (isAdmissible_ne_nil (flipLast u).2))] = u.1
  have hdl : (flipLast u).1.dropLast = u.1.dropLast := by simp [flipLast]
  rw [hdl, getLast_flipLast, flipSymbol_involutive,
    List.dropLast_append_getLast (isAdmissible_ne_nil u.2)]

private lemma card_filter_cdCount_last_eq (m k : ℕ) :
    ((admissibleWordsOfLength m).filter
      (fun u ↦ cdCount u.1 = k ∧ isCD (u.1.getLast (isAdmissible_ne_nil u.2)) = false)).card =
    ((admissibleWordsOfLength m).filter
      (fun u ↦ cdCount u.1 = k ∧ isCD (u.1.getLast (isAdmissible_ne_nil u.2)) = true)).card := by
  refine Finset.card_bij (fun u _ ↦ flipLast u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, mem_admissibleWordsOfLength] at hu ⊢
    rcases hu with ⟨hlen, hcd, hlast⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [flipLast_length, hlen]
    · rw [cdCount_flipLast, hcd]
    · rw [isCD_getLast_flipLast, hlast]; rfl
  · intro u₁ _ u₂ _ h
    simpa [flipLast_involutive] using congrArg flipLast h
  · intro v hv
    simp only [Finset.mem_filter, mem_admissibleWordsOfLength] at hv
    rcases hv with ⟨hlen, hcd, hlast⟩
    refine ⟨flipLast v, ?_, flipLast_involutive v⟩
    simp only [Finset.mem_filter, mem_admissibleWordsOfLength]
    refine ⟨?_, ?_, ?_⟩
    · rw [flipLast_length, hlen]
    · rw [cdCount_flipLast, hcd]
    · rw [isCD_getLast_flipLast, hlast]; rfl

private lemma two_mul_card_filter_cdCount_false (m k : ℕ) :
    2 * ((admissibleWordsOfLength m).filter
      (fun u ↦ cdCount u.1 = k ∧ isCD (u.1.getLast (isAdmissible_ne_nil u.2)) = false)).card =
    ((admissibleWordsOfLength m).filter (fun u ↦ cdCount u.1 = k)).card := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (admissibleWordsOfLength m).filter (fun u ↦ cdCount u.1 = k))
    (fun u : AdmissibleWord ↦ isCD (u.1.getLast (isAdmissible_ne_nil u.2)) = false)
  simp only [Finset.filter_filter, Bool.not_eq_false] at hpart
  rw [← card_filter_cdCount_last_eq m k] at hpart
  omega

private lemma two_mul_card_filter_cdCount_true (m k : ℕ) :
    2 * ((admissibleWordsOfLength m).filter
      (fun u ↦ cdCount u.1 = k ∧ isCD (u.1.getLast (isAdmissible_ne_nil u.2)) = true)).card =
    ((admissibleWordsOfLength m).filter (fun u ↦ cdCount u.1 = k)).card := by
  rw [← card_filter_cdCount_last_eq m k]
  exact two_mul_card_filter_cdCount_false m k

private def allowedExtensions (m : ℕ) : Finset (AdmissibleWord × Symbol) :=
  ((admissibleWordsOfLength m) ×ˢ (Finset.univ : Finset Symbol)).filter
    (fun p ↦ transitionAllowed (p.1.1.getLast (isAdmissible_ne_nil p.1.2)) p.2 = true)

private def extendWord (p : AdmissibleWord × Symbol)
    (hp : transitionAllowed (p.1.1.getLast (isAdmissible_ne_nil p.1.2)) p.2 = true) :
    AdmissibleWord :=
  ⟨p.1.1 ++ [p.2],
    (isAdmissible_append_singleton_of_ne_nil (isAdmissible_ne_nil p.1.2) p.2).mpr ⟨p.1.2, hp⟩⟩

private lemma card_allowed_next (x : Symbol) :
    ((Finset.univ : Finset Symbol).filter (fun y ↦ transitionAllowed x y = true)).card =
      if isCD x then 4 else 2 := by
  cases x <;> decide

private lemma card_filter_admissibleWordsOfLength_succ {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ((admissibleWordsOfLength (m + 1)).filter (fun v ↦ cdCount v.1 = j)).card =
      ∑ u ∈ admissibleWordsOfLength m,
        if cdCount u.1 + (if isCD (u.1.getLast (isAdmissible_ne_nil u.2)) then 1 else 0) = j then
          (if isCD (u.1.getLast (isAdmissible_ne_nil u.2)) then 4 else 2)
        else 0 := by
  let S := (allowedExtensions m).filter
    (fun p ↦ cdCount p.1.1 +
      (if isCD (p.1.1.getLast (isAdmissible_ne_nil p.1.2)) then 1 else 0) = j)
  have hbij : S.card =
      ((admissibleWordsOfLength (m + 1)).filter (fun v ↦ cdCount v.1 = j)).card := by
    refine Finset.card_bij
      (fun p hp ↦ extendWord p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) ?_ ?_ ?_
    · intro p hp
      simp only [S, allowedExtensions, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, mem_admissibleWordsOfLength] at hp ⊢
      rcases hp with ⟨⟨hlen, _⟩, hcd⟩
      refine ⟨by simp [extendWord, hlen], ?_⟩
      simpa [extendWord, cdCount_append_singleton_of_ne_nil (isAdmissible_ne_nil p.1.2) p.2]
        using hcd
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [S, allowedExtensions, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, mem_admissibleWordsOfLength] at hp₁ hp₂
      have heq := Subtype.ext_iff.mp h
      simp only [extendWord] at heq
      obtain ⟨hu_eq, hy_eq⟩ := List.append_inj heq (by simp [hp₁.1.1, hp₂.1.1])
      exact Prod.ext (Subtype.ext hu_eq) (by simpa using hy_eq)
    · intro v hv
      simp only [Finset.mem_filter, mem_admissibleWordsOfLength] at hv
      rcases hv with ⟨hlen, hcd⟩
      have hdl_ne : v.1.dropLast ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      let y := v.1.getLast (isAdmissible_ne_nil v.2)
      have hv_eq : v.1 = v.1.dropLast ++ [y] :=
        (List.dropLast_append_getLast (isAdmissible_ne_nil v.2)).symm
      have hv' : IsAdmissible (v.1.dropLast ++ [y]) := hv_eq ▸ v.2
      obtain ⟨hdl_adm, htrans⟩ := (isAdmissible_append_singleton_of_ne_nil hdl_ne y).mp hv'
      let u : AdmissibleWord := ⟨v.1.dropLast, hdl_adm⟩
      refine ⟨(u, y), ?_, Subtype.ext hv_eq.symm⟩
      simp only [S, allowedExtensions, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, mem_admissibleWordsOfLength]
      refine ⟨⟨by simp [u, hlen], htrans⟩, ?_⟩
      have hcd' : cdCount (u.1 ++ [y]) = j := by
        change cdCount (v.1.dropLast ++ [y]) = j
        rw [← hv_eq]
        exact hcd
      rwa [cdCount_append_singleton_of_ne_nil (isAdmissible_ne_nil u.2) y] at hcd'
  rw [← hbij]
  have hcard : S.card = ∑ u ∈ admissibleWordsOfLength m,
      ∑ y : Symbol, if transitionAllowed (u.1.getLast (isAdmissible_ne_nil u.2)) y = true ∧
        cdCount u.1 + (if isCD (u.1.getLast (isAdmissible_ne_nil u.2)) then 1 else 0) = j then
        1 else 0 := by
    have hS : S = ((admissibleWordsOfLength m) ×ˢ (Finset.univ : Finset Symbol)).filter
        (fun p ↦ transitionAllowed (p.1.1.getLast (isAdmissible_ne_nil p.1.2)) p.2 = true ∧
          cdCount p.1.1 +
            (if isCD (p.1.1.getLast (isAdmissible_ne_nil p.1.2)) then 1 else 0) = j) :=
      Finset.filter_filter _ _ _
    rw [hS, Finset.card_filter, Finset.sum_product]
  rw [hcard]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hcd :
      cdCount u.1 + (if isCD (u.1.getLast (isAdmissible_ne_nil u.2)) then 1 else 0) = j
  · simp only [hcd, ↓reduceIte, and_true, ← Finset.card_filter, card_allowed_next]
  · simp only [hcd, ↓reduceIte, and_false, Finset.sum_const_zero]

private lemma card_admissibleWordsOfLength_one :
    (admissibleWordsOfLength 1).card = 4 := by
  let wA : AdmissibleWord := ⟨[.A], isAdmissible_singleton .A⟩
  let wB : AdmissibleWord := ⟨[.B], isAdmissible_singleton .B⟩
  let wC : AdmissibleWord := ⟨[.C], isAdmissible_singleton .C⟩
  let wD : AdmissibleWord := ⟨[.D], isAdmissible_singleton .D⟩
  have hset : admissibleWordsOfLength 1 = {wA, wB, wC, wD} := by
    ext u
    simp only [mem_admissibleWordsOfLength, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff]
    rcases u with ⟨l, hl⟩
    rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp at hl
    · cases x <;> simp [wA, wB, wC, wD]
    · simp [wA, wB, wC, wD]
  rw [hset, Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
    Finset.card_insert_of_notMem (by decide), Finset.card_singleton]

private lemma card_filter_admissibleWordsOfLength_succ_eq (m j : ℕ) :
    ((admissibleWordsOfLength (m + 1)).filter (fun u ↦ cdCount u.1 = j)).card =
      4 * Nat.choose m j * 2 ^ j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero =>
      have hsub : (admissibleWordsOfLength 1).filter (fun u ↦ cdCount u.1 = 0) =
          admissibleWordsOfLength 1 := by
        ext u
        simp only [Finset.mem_filter, mem_admissibleWordsOfLength, and_iff_left_iff_imp]
        intro hu
        have hle := cdCount_le_length_sub_one u.1
        omega
      rw [hsub, card_admissibleWordsOfLength_one]
      simp
    | succ k =>
      have hsub : (admissibleWordsOfLength 1).filter (fun u ↦ cdCount u.1 = k + 1) = ∅ := by
        ext u
        simp only [Finset.mem_filter, mem_admissibleWordsOfLength, Finset.notMem_empty, iff_false,
          not_and]
        intro hu
        have hle := cdCount_le_length_sub_one u.1
        omega
      rw [hsub, Finset.card_empty]
      simp
  | succ m ih =>
    have hm : 1 ≤ m + 1 := by omega
    rw [card_filter_admissibleWordsOfLength_succ hm j]
    cases j with
    | zero =>
      have hcongr : ∀ u : AdmissibleWord,
          (if cdCount u.1 +
              (if isCD (u.1.getLast (isAdmissible_ne_nil u.2)) then 1 else 0) = 0 then
            (if isCD (u.1.getLast (isAdmissible_ne_nil u.2)) then 4 else 2) else 0) =
          if cdCount u.1 = 0 ∧ isCD (u.1.getLast (isAdmissible_ne_nil u.2)) = false then
            2 else 0 := by
        intro u
        cases hlast : isCD (u.1.getLast (isAdmissible_ne_nil u.2)) <;> simp
      simp_rw [hcongr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm _ 2,
        two_mul_card_filter_cdCount_false (m + 1) 0, ih 0]
      simp
    | succ k =>
      have hcongr : ∀ u : AdmissibleWord,
          (if cdCount u.1 +
              (if isCD (u.1.getLast (isAdmissible_ne_nil u.2)) then 1 else 0) = k + 1 then
            (if isCD (u.1.getLast (isAdmissible_ne_nil u.2)) then 4 else 2) else 0) =
          (if cdCount u.1 = k + 1 ∧ isCD (u.1.getLast (isAdmissible_ne_nil u.2)) = false then
            2 else 0) +
          (if cdCount u.1 = k ∧ isCD (u.1.getLast (isAdmissible_ne_nil u.2)) = true then
            4 else 0) := by
        intro u
        cases hlast : isCD (u.1.getLast (isAdmissible_ne_nil u.2))
        · simp
        · by_cases hcd : cdCount u.1 = k <;> simp [hcd]
      simp_rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have h1 : ((admissibleWordsOfLength (m + 1)).filter
          (fun u ↦ cdCount u.1 = k + 1 ∧
            isCD (u.1.getLast (isAdmissible_ne_nil u.2)) = false)).card * 2 =
          ((admissibleWordsOfLength (m + 1)).filter (fun u ↦ cdCount u.1 = k + 1)).card := by
        rw [mul_comm, two_mul_card_filter_cdCount_false]
      have h2 : ((admissibleWordsOfLength (m + 1)).filter
          (fun u ↦ cdCount u.1 = k ∧
            isCD (u.1.getLast (isAdmissible_ne_nil u.2)) = true)).card * 4 =
          2 * ((admissibleWordsOfLength (m + 1)).filter (fun u ↦ cdCount u.1 = k)).card := by
        have ht := two_mul_card_filter_cdCount_true (m + 1) k
        omega
      rw [h1, h2, ih (k + 1), ih k, Nat.choose_succ_succ, pow_succ]
      ring

/-- Unconditional enumeration of admissible words of length `l ≥ 1` with `cdCount u.1 = j` for
all `j : ℕ`: there are $4 \binom{l - 1}{j} 2^j$ such words (which vanishes when `j ≥ l`). -/
theorem card_admissibleWordsOfLength_cdCount_eq {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    ((admissibleWordsOfLength l).filter (fun u ↦ cdCount u.1 = j)).card =
      4 * Nat.choose (l - 1) j * 2 ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact card_filter_admissibleWordsOfLength_succ_eq m j

/-- Enumeration of admissible words of length `l ≥ 1` with `cdCount u.1 = j` (`j ≤ l - 1`):
there are $4 \binom{l - 1}{j} 2^j$ such words. -/
theorem card_admissibleWordsOfLength_cdCount {l j : ℕ} (hl : 1 ≤ l) (hj : j ≤ l - 1) :
    ((admissibleWordsOfLength l).filter (fun u ↦ cdCount u.1 = j)).card =
      4 * Nat.choose (l - 1) j * 2 ^ j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  have h := card_admissibleWordsOfLength_cdCount_eq hl j
  omega

/-- For `j ≥ l` (`1 ≤ l`), no admissible word of length `l` has `cdCount u.1 = j`. -/
theorem card_admissibleWordsOfLength_cdCount_of_le {l j : ℕ} (hl : 1 ≤ l) (hj : l ≤ j) :
    ((admissibleWordsOfLength l).filter (fun u ↦ cdCount u.1 = j)).card = 0 := by
  rw [card_admissibleWordsOfLength_cdCount_eq hl j, Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- Binomial distribution $\mathrm{Bin}(n - 1, 1/2)$ of $M(X_1^n)$ for $n \ge 1$. -/
theorem cdCount_binomial_law {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    (sourcePathMeasure {ω | cdCount (sourceBlock n ω) = x}).toReal =
      if x ≤ n - 1 then
        (Nat.choose (n - 1) x : ℝ) * (2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ))
      else 0 := by
  rw [measure_block_pred_eq_sum hn (fun u ↦ cdCount u = x), ← Finset.sum_filter]
  have hcongr : ∀ u ∈ (admissibleWordsOfLength n).filter (fun u ↦ cdCount u.1 = x),
      (2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) = (2 : ℝ) ^ (-((n + 1 + x : ℕ) : ℤ)) := by
    intro u hu
    simp only [Finset.mem_filter, mem_admissibleWordsOfLength] at hu
    rw [infoCostNat_def, hu.1, hu.2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  by_cases hx : x ≤ n - 1
  · simp only [hx, ↓reduceIte]
    rw [card_admissibleWordsOfLength_cdCount hn hx]
    push_cast
    have hexp : (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (x : ℤ) * (2 : ℝ) ^ (-((n + 1 + x : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) := by
      have hne : (2 : ℝ) ≠ 0 := by norm_num
      rw [← zpow_add₀ hne, ← zpow_add₀ hne]
      congr 1
      omega
    calc
      (4 * (Nat.choose (n - 1) x : ℝ) * (2 : ℝ) ^ x) * (2 : ℝ) ^ (-((n + 1 + x : ℕ) : ℤ))
        = (Nat.choose (n - 1) x : ℝ) *
            ((2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (x : ℤ) * (2 : ℝ) ^ (-((n + 1 + x : ℕ) : ℤ))) := by
          norm_num; ring
      _ = (Nat.choose (n - 1) x : ℝ) * (2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) := by rw [hexp]
  · simp only [hx, ↓reduceIte]
    rw [card_admissibleWordsOfLength_cdCount_of_le hn (by omega)]
    simp

/-! ### Non-vacuity sanity checks on concrete words -/

/-- Sanity check: the single-symbol word `[A]` has block probability `1 / 4`. -/
theorem blockProb_singleton_A : blockProb [Symbol.A] = 1 / 4 := by
  rw [blockProb_admissible (isAdmissible_singleton .A)]
  norm_num

/-- Sanity check: the single-symbol word `[A]` has information cost `2`. -/
theorem infoCost_singleton_A : infoCost [Symbol.A] = 2 := by
  rw [infoCost_eq_nat (isAdmissible_singleton .A)]
  norm_num

/-- Sanity check: the admissible two-symbol word `[A, C]` has block probability `1 / 8`. -/
theorem blockProb_AC : blockProb [Symbol.A, Symbol.C] = 1 / 8 := by
  have hadm : IsAdmissible [Symbol.A, Symbol.C] := by decide
  rw [blockProb_admissible hadm]
  norm_num

/-- Sanity check: the admissible two-symbol word `[A, C]` has information cost `3`. -/
theorem infoCost_AC : infoCost [Symbol.A, Symbol.C] = 3 := by
  have hadm : IsAdmissible [Symbol.A, Symbol.C] := by decide
  rw [infoCost_eq_nat hadm]
  norm_num [infoCostNat_def]

/-- Sanity check: the inadmissible two-symbol word `[A, B]` has block probability `0`. -/
theorem blockProb_AB : blockProb [Symbol.A, Symbol.B] = 0 := by
  have hnot : ¬ IsAdmissible [Symbol.A, Symbol.B] := by decide
  exact blockProb_eq_zero_of_not_admissible (by simp) hnot

end Papers.arxiv_2605_03552
