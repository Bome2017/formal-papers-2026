module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2604_11212.SymbolicMeasures

/-!
# Bernoulli Measures, Topological Support, and `k`-Step Markov Measures

This module formalizes the second half of Section 2 (*Preliminaries*, lines 234–238 and 270–291)
of Marie-Pierre Béal, Vincent Jugé, Eugene Gilburg, Jean Mairesse, and Dominique Perrin, *Sofic
measures* (`arXiv:2604.11212v2`):
- Bernoulli measures (`IsBernoulliMeasure`).
- Topological support `Sup(μ)` (`measureSupport`) as a closed shift-invariant subshift of `X`
  carrying the full mass and induced probability measure of `μ` (`measureSupport_le`,
  `measureSupport_compl_eq_zero`, `exists_shiftInvariantMeasure_measureSupport`).
- `1`-step Markov measures defined by `(v, M)` on `X_M` (`IsMarkovPair`,
  `IsMarkovPairUnrestricted`, `markovSubshift`, `markovTransitionProd`, `markovWordFun`,
  `exists_markovMeasure`, `IsOneStepMarkovMeasure`, `IsOneStepMarkovMeasureUnrestricted`).
- `k`-block presentation `X^{(k)} = γ_k(X)` over `ℒ_k(X)` (`higherBlockSubshift`,
  `higherBlockHomeomorph`), `k`-step Markov measures (`IsKStepMarkovMeasure`,
  `IsKStepMarkovMeasureUnrestricted`), equation (2.4) (`\label{eqhatnu}`,
  `wordMeasure_higherBlockSubshift_singleton`, `wordMeasure_twoSidedHigherBlock_singleton`),
  irreducible-factor lifting (`IsKStepMarkovMeasure.toUnrestricted`,
  `isKStepMarkovMeasure_of_unrestricted_of_irreducible`,
  `factor_of_markovSubshift_irreducible_fullSupport`), and the Golden Mean `k = 2` witness
  (`goldenMean_isKStepMarkovMeasure_two`).

## Source correspondence
* `soficMeasures.tex`, Section 2 (`Preliminaries`):
  - Higher-block code `γ_k` and `k`-block presentation `X^{(k)}` over `ℒ_k(X)` (lines 234–238):
    `higherBlockSubshift`, `higherBlockHomeomorph`.
  - Bernoulli measure (line 270): `IsBernoulliMeasure`.
  - Support `Sup(μ)` (lines 272–273): `measureSupport`, `measureSupport_le`,
    `measureSupport_compl_eq_zero`, `exists_shiftInvariantMeasure_measureSupport`.
  - `1`-step Markov measure `(v, M)` and SFT `X_M` (lines 275–284): `ProbabilityTheory.IsProbDist`,
    `ProbabilityTheory.IsStochasticMatrix`, `ProbabilityTheory.IsStationaryMeasure`,
    `IsMarkovPair`, `IsMarkovPairUnrestricted`, `markovSubshift`, `markovWordFun`,
    `exists_markovMeasure`, `IsOneStepMarkovMeasure`, `IsOneStepMarkovMeasureUnrestricted`.
  - `k`-step Markov measure and equation (2.4) (`\label{eqhatnu}`, lines 286–291):
    `IsKStepMarkovMeasure`, `IsKStepMarkovMeasureUnrestricted`,
    `wordMeasure_higherBlockSubshift_singleton`, `wordMeasure_twoSidedHigherBlock_singleton`,
    `IsKStepMarkovMeasure.toUnrestricted`, `isKStepMarkovMeasure_of_unrestricted_of_irreducible`,
    `factor_of_markovSubshift_irreducible_fullSupport`, `goldenMean_isKStepMarkovMeasure_two`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set SymbolicDynamics.FullShift

namespace Papers.arxiv_2604_11212

/-! ### Bernoulli Measures, Topological Support, and Markov Measures -/

section BernoulliSupportMarkov

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A]

omit [Fintype A] in
/-- A probability measure `μ` on `A^ℤ` is **Bernoulli** if it is shift-invariant and `μ̂` is a
monoid homomorphism from `A*` into `[0, 1]` (i.e., `μ̂(uv) = μ̂(u) μ̂(v)` for all `u, v ∈ A*`). -/
def IsBernoulliMeasure (μ : Measure (ℤ → A)) : Prop :=
  IsShiftInvariantFullMeasure μ ∧
    ∀ u v : List A, μ.real (fullCylinder (u ++ v)) =
      μ.real (fullCylinder u) * μ.real (fullCylinder v)

omit [Fintype A] in
/-- The **topological support** `Sup(μ)` of a probability measure `μ` on `X`, consisting of
sequences `x ∈ A^ℤ` every finite factor of which has positive `μ̂`-measure. -/
def measureSupport (X : Subshift A ℤ) (μ : Measure X) : Subshift A ℤ where
  carrier := {x : ℤ → A | ∀ (i : ℤ) (n : ℕ),
    0 < wordMeasure μ (List.ofFn fun j : Fin n ↦ x (i + (j.1 : ℤ)))}
  isClosed := by
    rw [isClosed_iff_forall_filter]
    intro x l _ hlim hx i n
    by_contra hle
    push Not at hle
    have hzero : wordMeasure μ (List.ofFn fun j : Fin n ↦ x (i + (j.1 : ℤ))) = 0 :=
      le_antisymm hle (wordMeasure_nonneg μ _)
    let U : Set (ℤ → A) :=
      {y | ∀ j : Fin n, y (i + (j.1 : ℤ)) = x (i + (j.1 : ℤ))}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ j : Fin n,
          (fun y : ℤ → A ↦ y (i + (j.1 : ℤ))) ⁻¹' {x (i + (j.1 : ℤ))} := by
        ext y
        simp [U]
      rw [heq]
      exact isOpen_iInter_of_finite fun j ↦
        (isOpen_discrete _).preimage (continuous_apply _)
    have hxU : x ∈ U := fun _ ↦ rfl
    have hev : ∀ᶠ y in l, y ∈ U := hx (hU_open.mem_nhds hxU)
    have hmem : ∀ᶠ y in l, y ∈ {x : ℤ → A | ∀ (i : ℤ) (n : ℕ),
        0 < wordMeasure μ (List.ofFn fun j : Fin n ↦ x (i + (j.1 : ℤ)))} := hlim (by simp)
    rcases (hev.and hmem).exists with ⟨y, hyU, hySupp⟩
    have hword_eq : (List.ofFn fun j : Fin n ↦ y (i + (j.1 : ℤ))) =
        List.ofFn fun j : Fin n ↦ x (i + (j.1 : ℤ)) :=
      List.ext_getElem (by simp) fun j hj _ ↦ by
        simp only [List.getElem_ofFn]
        exact hyU ⟨j, by simp at hj; omega⟩
    have hpos := hySupp i n
    rw [hword_eq, hzero] at hpos
    exact lt_irrefl 0 hpos
  mapsTo := by
    intro k x hx i n
    have h := hx (k + i) n
    have hword_eq : (List.ofFn fun j : Fin n ↦ (shift k x) (i + (j.1 : ℤ))) =
        List.ofFn fun j : Fin n ↦ x (k + i + (j.1 : ℤ)) :=
      List.ext_getElem (by simp) fun j _ _ ↦ by
        simp only [List.getElem_ofFn, shift_apply]
        congr 1
        omega
    rw [hword_eq]
    exact h

/-- Unrestricted Markov pair `(v, M)` consisting of a stochastic matrix `M` and a stationary
probability distribution `v` (`v M = v`). -/
structure IsMarkovPairUnrestricted (v : A → ℝ) (M : Matrix A A ℝ) : Prop where
  probDist : ProbabilityTheory.IsProbDist v
  stochasticMat : ProbabilityTheory.IsStochasticMatrix M
  stationary : ProbabilityTheory.IsStationaryMeasure M v

/-- A Markov pair `(v, M)` as defined in Section 2 of Béal–Jugé–Mairesse–Perrin: `M` is an
irreducible stochastic matrix and `v` is a stationary probability distribution (`v M = v`). -/
structure IsMarkovPair (v : A → ℝ) (M : Matrix A A ℝ) : Prop extends
    IsMarkovPairUnrestricted v M where
  irreducible : M.IsIrreducible

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- The topological Markov shift `X_M = {x ∈ A^ℤ | M_{x_i, x_{i+1}} > 0 for all i ∈ ℤ}`. -/
def markovSubshift (M : Matrix A A ℝ) : Subshift A ℤ where
  carrier := {x : ℤ → A | ∀ i : ℤ, 0 < M (x i) (x (i + 1))}
  isClosed := by
    have heq : {x : ℤ → A | ∀ i : ℤ, 0 < M (x i) (x (i + 1))} =
        ⋂ i : ℤ, {x : ℤ → A | 0 < M (x i) (x (i + 1))} := by
      ext x
      simp
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    have hcomp : ({x : ℤ → A | 0 < M (x i) (x (i + 1))})ᶜ =
        ⋃ (a : A) (b : A) (_ : ¬ 0 < M a b),
          {x : ℤ → A | x i = a} ∩ {x : ℤ → A | x (i + 1) = b} := by
      ext x
      simp
    rw [← isOpen_compl_iff, hcomp]
    refine isOpen_iUnion fun a ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ ?_
    exact ((isOpen_discrete ({a} : Set A)).preimage
        (continuous_apply (ι := ℤ) (A := fun _ ↦ A) i)).inter
      ((isOpen_discrete ({b} : Set A)).preimage
        (continuous_apply (ι := ℤ) (A := fun _ ↦ A) (i + 1)))
  mapsTo := by
    intro k x hx i
    simpa [shift_apply, add_assoc] using hx (k + i)

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype A] in
/-- The transition product `M_{a, b₁} M_{b₁, b₂} ⋯ M_{b_{n-1}, b_n}` starting from state `a`. -/
def markovTransitionProd (M : Matrix A A ℝ) (a : A) : List A → ℝ
  | [] => 1
  | b :: w => M a b * markovTransitionProd M b w

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype A] in
/-- The word probability function `π(a₁ ⋯ a_n) = v_{a₁} M_{a₁, a₂} ⋯ M_{a_{n-1}, a_n}`
defined by a Markov pair `(v, M)` (`π(ε) = 1`). -/
def markovWordFun (v : A → ℝ) (M : Matrix A A ℝ) : List A → ℝ
  | [] => 1
  | a :: w => v a * markovTransitionProd M a w

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype A] in
@[simp]
theorem markovTransitionProd_nil (M : Matrix A A ℝ) (a : A) :
    markovTransitionProd M a [] = 1 := rfl

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype A] in
@[simp]
theorem markovTransitionProd_cons (M : Matrix A A ℝ) (a b : A) (w : List A) :
    markovTransitionProd M a (b :: w) = M a b * markovTransitionProd M b w := rfl

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype A] in
@[simp]
theorem markovWordFun_nil (v : A → ℝ) (M : Matrix A A ℝ) :
    markovWordFun v M [] = 1 := rfl

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype A] in
@[simp]
theorem markovWordFun_cons (v : A → ℝ) (M : Matrix A A ℝ) (a : A) (w : List A) :
    markovWordFun v M (a :: w) = v a * markovTransitionProd M a w := rfl

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype A] in
theorem markovTransitionProd_append_singleton (M : Matrix A A ℝ) (a : A) (w : List A) (c : A) :
    markovTransitionProd M a (w ++ [c]) =
      markovTransitionProd M a w * M (w.getLastD a) c := by
  induction w generalizing a with
  | nil => simp
  | cons b w ih =>
    simp only [List.cons_append, markovTransitionProd_cons, ih b, List.getLastD_cons]
    ring

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype A] in
theorem markovWordFun_append_singleton (v : A → ℝ) (M : Matrix A A ℝ) (w : List A) (c : A) :
    markovWordFun v M (w ++ [c]) =
      match w with
      | [] => v c
      | a :: w' => markovWordFun v M (a :: w') * M ((a :: w').getLastD a) c := by
  cases w with
  | nil => simp
  | cons a w' =>
    simp only [List.cons_append, markovWordFun_cons, markovTransitionProd_append_singleton,
      List.getLastD_cons]
    ring

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] in
theorem markovTransitionProd_nonneg {M : Matrix A A ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    (a : A) (w : List A) : 0 ≤ markovTransitionProd M a w := by
  induction w generalizing a with
  | nil => simp
  | cons b w ih =>
    exact mul_nonneg (hM.nonneg a b) (ih b)

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] in
theorem markovWordFun_nonneg {v : A → ℝ} {M : Matrix A A ℝ}
    (hp : IsMarkovPairUnrestricted v M) (w : List A) : 0 ≤ markovWordFun v M w := by
  cases w with
  | nil => simp
  | cons a w =>
    exact mul_nonneg (hp.probDist.nonneg a) (markovTransitionProd_nonneg hp.stochasticMat a w)

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] in
theorem markovWordFun_conditions {v : A → ℝ} {M : Matrix A A ℝ}
    (hp : IsMarkovPairUnrestricted v M) : WordMeasureConditions (markovWordFun v M) where
  nonneg := markovWordFun_nonneg hp
  nil := rfl
  sum_append w := by
    cases w with
    | nil =>
      simpa using hp.probDist.sum_eq_one.symm
    | cons a w' =>
      simp_rw [markovWordFun_append_singleton]
      rw [← Finset.mul_sum, hp.stochasticMat.row_sum, mul_one]
  sum_prepend w := by
    cases w with
    | nil =>
      simpa using hp.probDist.sum_eq_one.symm
    | cons b w' =>
      simp only [markovWordFun_cons, markovTransitionProd_cons, ← mul_assoc, ← Finset.sum_mul]
      have hstat : ∑ a : A, v a * M a b = v b := by
        simpa [Matrix.vecMul, dotProduct] using congrFun hp.stationary b
      rw [hstat]

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] in
private lemma exists_pred_of_pos {v : A → ℝ} {M : Matrix A A ℝ}
    (hp : IsMarkovPairUnrestricted v M) {a : A} (ha : 0 < v a) :
    ∃ s : A, 0 < v s ∧ 0 < M s a := by
  classical
  have hstat : ∑ s : A, v s * M s a = v a := by
    simpa [Matrix.vecMul, dotProduct] using congrFun hp.stationary a
  by_contra hall
  push Not at hall
  have hle : ∑ s : A, v s * M s a ≤ 0 := by
    refine Finset.sum_nonpos fun s _ ↦ ?_
    by_cases hvs : 0 < v s
    · exact mul_nonpos_of_nonneg_of_nonpos hvs.le (hall s hvs)
    · push Not at hvs
      have hv0 : v s = 0 := le_antisymm hvs (hp.probDist.nonneg s)
      simp [hv0]
  linarith

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] in
private lemma exists_succ_of_stochastic {M : Matrix A A ℝ}
    (hM : ProbabilityTheory.IsStochasticMatrix M) (a : A) :
    ∃ b : A, 0 < M a b := by
  classical
  by_contra hall
  push Not at hall
  have hle : ∑ b : A, M a b ≤ 0 := Finset.sum_nonpos fun b _ ↦ hall b
  linarith [hM.row_sum a]

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] in
private lemma markovTransitionProd_pos_iff {M : Matrix A A ℝ}
    (hM : ProbabilityTheory.IsStochasticMatrix M) (a : A) (w : List A) :
    0 < markovTransitionProd M a w ↔
      ∀ (i : ℕ) (hi : i < w.length), 0 < M ((a :: w)[i]'(by simp; omega)) (w[i]'hi) := by
  induction w generalizing a with
  | nil => simp
  | cons b w ih =>
    simp only [markovTransitionProd_cons, List.length_cons]
    constructor
    · intro hpos
      have h1 : 0 < M a b := by
        by_contra hle
        push Not at hle
        have h0 : M a b = 0 := le_antisymm hle (hM.nonneg a b)
        simp [h0] at hpos
      have h2 : 0 < markovTransitionProd M b w := by
        by_contra hle
        push Not at hle
        have h0 : markovTransitionProd M b w = 0 :=
          le_antisymm hle (markovTransitionProd_nonneg hM b w)
        simp [h0] at hpos
      intro i hi
      cases i with
      | zero => simpa using h1
      | succ i => simpa using (ih b).mp h2 i (by omega)
    · intro hall
      have h1 : 0 < M a b := by simpa using hall 0 (by omega)
      have h2 : 0 < markovTransitionProd M b w := by
        refine (ih b).mpr fun i hi ↦ ?_
        have hi' := hall (i + 1) (by omega)
        simpa using hi'
      exact mul_pos h1 h2

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] in
theorem markovWordFun_eq_zero_of_not_mem_subshiftLang {v : A → ℝ} {M : Matrix A A ℝ}
    (hp : IsMarkovPairUnrestricted v M) {w : List A} (hw : w ∉ subshiftLang (markovSubshift M)) :
    markovWordFun v M w = 0 := by
  classical
  have hex_v : ∃ a₀ : A, 0 < v a₀ := by
    by_contra hall
    push Not at hall
    have hle : ∑ a : A, v a ≤ 0 := Finset.sum_nonpos fun a _ ↦ hall a
    linarith [hp.probDist.sum_eq_one]
  obtain ⟨a₀, ha₀⟩ := hex_v
  let prev : A → A :=
    fun s ↦ if hs : 0 < v s then Classical.choose (exists_pred_of_pos hp hs) else s
  have hprev : ∀ s : A, 0 < v s → 0 < v (prev s) ∧ 0 < M (prev s) s := by
    intro s hs
    have hspec := Classical.choose_spec (exists_pred_of_pos hp hs)
    simpa [prev, hs] using hspec
  have hprev_iter : ∀ (k : ℕ) (s : A), 0 < v s →
      0 < v (prev^[k] s) ∧ 0 < M (prev^[k + 1] s) (prev^[k] s) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      simpa using ⟨hs, (hprev s hs).2⟩
    | succ k ih =>
      intro s hs
      obtain ⟨hvk, _⟩ := ih s hs
      have hstep := hprev (prev^[k] s) hvk
      refine ⟨?_, ?_⟩
      · simpa [Function.iterate_succ_apply'] using hstep.1
      · rw [show k + 1 + 1 = (k + 1) + 1 from rfl, Function.iterate_succ_apply' prev (k + 1) s,
          Function.iterate_succ_apply' prev k s]
        have hvk1 : 0 < v (prev (prev^[k] s)) := by
          simpa [Function.iterate_succ_apply'] using hstep.1
        exact (hprev (prev (prev^[k] s)) hvk1).2
  let next : A → A := fun s ↦ Classical.choose (exists_succ_of_stochastic hp.stochasticMat s)
  have hnext : ∀ s : A, 0 < M s (next s) :=
    fun s ↦ Classical.choose_spec (exists_succ_of_stochastic hp.stochasticMat s)
  cases w with
  | nil =>
    exfalso
    apply hw
    let x : ℤ → A := fun z ↦
      if z < 0 then prev^[(-z).toNat] a₀ else next^[z.toNat] a₀
    have hx : x ∈ markovSubshift M := fun i ↦ by
      by_cases hi1 : i + 1 < 0
      · simpa [x, show i < 0 by omega, hi1, show (-i).toNat = (-(i + 1)).toNat + 1 by omega] using
          (hprev_iter (-(i + 1)).toNat a₀ ha₀).2
      · by_cases hi0 : i < 0
        · simpa [x, hi0, hi1, show i + 1 = 0 by omega, show (-i).toNat = 1 by omega] using
            (hprev a₀ ha₀).2
        · simpa [x, hi0, hi1, show (i + 1).toNat = i.toNat + 1 by omega,
            Function.iterate_succ_apply'] using hnext (next^[i.toNat] a₀)
    exact ⟨⟨x, hx⟩, by simp [subshiftCylinder_nil]⟩
  | cons a w' =>
    by_contra hne
    have hpos : 0 < markovWordFun v M (a :: w') :=
      lt_of_le_of_ne (markovWordFun_nonneg hp (a :: w')) (Ne.symm hne)
    simp only [markovWordFun_cons] at hpos
    have hva : 0 < v a := by
      by_contra hle; push Not at hle; simp [le_antisymm hle (hp.probDist.nonneg a)] at hpos
    have htr : 0 < markovTransitionProd M a w' := by
      by_contra hle; push Not at hle
      simp [le_antisymm hle (markovTransitionProd_nonneg hp.stochasticMat a w')] at hpos
    have hadj := (markovTransitionProd_pos_iff hp.stochasticMat a w').mp htr
    let w := a :: w'; let lastA : A := w[w.length - 1]'(by simp [w])
    let x : ℤ → A := fun z ↦
      if hz0 : z < 0 then prev^[(-z).toNat] a
      else if hzw : z.toNat < w.length then w[z.toNat]'hzw
      else next^[(z.toNat - (w.length - 1))] lastA
    have hx : x ∈ markovSubshift M := fun i ↦ by
      by_cases hi1 : i + 1 < 0
      · have hi0 : i < 0 := by omega
        dsimp only [x]; split_ifs
        rw [show (-i).toNat = (-(i + 1)).toNat + 1 by omega]
        exact (hprev_iter (-(i + 1)).toNat a hva).2
      · by_cases hi0 : i < 0
        · have hi1_eq : i + 1 = 0 := by omega
          have hi_eq : (-i).toNat = 1 := by omega
          have hi1w : (i + 1).toNat < w.length := by simp [w, hi1_eq]
          dsimp only [x]; split_ifs; simp [hi_eq, hi1_eq, w, (hprev a hva).2]
        · by_cases hi1w : (i + 1).toNat < w.length
          · have hi0w : i.toNat < w.length := by omega
            have hlt_w' : i.toNat < w'.length := by simp only [w, List.length_cons] at hi1w; omega
            have hleft :
                x i = (a :: w')[i.toNat]'(by simp [hlt_w'.trans (Nat.lt_succ_self _)]) := by
              dsimp only [x]; split_ifs; rfl
            have hright : x (i + 1) = w'[i.toNat]'hlt_w' := by
              dsimp only [x]; split_ifs; simp [w, show (i + 1).toNat = i.toNat + 1 by omega]
            rw [hleft, hright]; exact hadj i.toNat hlt_w'
          · by_cases hi0w : i.toNat < w.length
            · have hi0_eq : i.toNat = w.length - 1 := by omega
              have hi1_sub : (i + 1).toNat - (w.length - 1) = 1 := by omega
              have hleft : x i = lastA := by dsimp only [x]; split_ifs; simp [lastA, hi0_eq]
              have hright : x (i + 1) = next lastA := by
                dsimp only [x]; split_ifs; simp [hi1_sub]
              rw [hleft, hright]; exact hnext lastA
            · have hidx : (i + 1).toNat - (w.length - 1) = (i.toNat - (w.length - 1)) + 1 := by
                omega
              have hleft : x i = next^[i.toNat - (w.length - 1)] lastA := by
                dsimp only [x]; split_ifs; rfl
              have hright : x (i + 1) = next (next^[i.toNat - (w.length - 1)] lastA) := by
                dsimp only [x]; split_ifs; rw [hidx, Function.iterate_succ_apply']
              rw [hleft, hright]; exact hnext _
    exact hw ⟨⟨x, hx⟩, fun j hj ↦ by
      have hj0 : ¬ (j : ℤ) < 0 := by omega
      have hjw : (j : ℤ).toNat < w.length := by simpa [w] using hj
      dsimp only [x]; split_ifs; simp [w]⟩

omit [SecondCountableTopology A] in
/-- Existence of the `1`-step Markov measure defined by `(v, M)` on `X_M` (and on any shift
space `X` containing `X_M`). -/
theorem exists_markovMeasure {v : A → ℝ} {M : Matrix A A ℝ}
    (hp : IsMarkovPairUnrestricted v M) (X : Subshift A ℤ) (hXM : markovSubshift M ≤ X) :
    ∃ μ : Measure X, IsShiftInvariantMeasure X μ ∧
      ∀ w : List A, wordMeasure μ w = markovWordFun v M w := by
  refine exists_shiftInvariantMeasure_subshift X (markovWordFun_conditions hp) fun w hw ↦ ?_
  apply markovWordFun_eq_zero_of_not_mem_subshiftLang hp
  intro ⟨x, hx⟩
  exact hw ⟨⟨x.1, hXM x.2⟩, hx⟩

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- Membership characterization for `markovSubshift M`. -/
@[simp]
theorem mem_markovSubshift_iff {M : Matrix A A ℝ} {x : ℤ → A} :
    x ∈ markovSubshift M ↔ ∀ i : ℤ, 0 < M (x i) (x (i + 1)) :=
  Iff.rfl

omit [Fintype A] in
/-- `Sup(μ)` has full `μ`-measure (`μ(X \ Sup(μ)) = 0`), so `μ` defines a probability measure on
`Sup(μ)`. -/
theorem measureSupport_compl_eq_zero [Finite A] {X : Subshift A ℤ} {μ : Measure X}
    (hμ : IsShiftInvariantMeasure X μ) :
    μ (Subtype.val ⁻¹' (measureSupport X μ : Set (ℤ → A))ᶜ) = 0 := by
  classical
  have hprob := hμ.isProbability
  have hcov : (Subtype.val ⁻¹' (measureSupport X μ : Set (ℤ → A))ᶜ : Set X) ⊆
      ⋃ (i : ℤ) (n : ℕ) (w : Fin n → A) (_ : wordMeasure μ (List.ofFn w) = 0),
        X.restrictShift i ⁻¹' subshiftCylinder X (List.ofFn w) := by
    intro x hx
    change ¬ ∀ (i : ℤ) (n : ℕ),
      0 < wordMeasure μ (List.ofFn fun j : Fin n ↦ x.1 (i + (j.1 : ℤ))) at hx
    push Not at hx
    obtain ⟨i, n, hle⟩ := hx
    have hzero : wordMeasure μ (List.ofFn fun j : Fin n ↦ x.1 (i + (j.1 : ℤ))) = 0 :=
      le_antisymm hle (wordMeasure_nonneg μ _)
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨i, n, fun j : Fin n ↦ x.1 (i + (j.1 : ℤ)), hzero, fun j hj ↦ ?_⟩
    simp [Subshift.coe_restrictShift, shift_apply]
  refine measure_mono_null hcov ?_
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun n ↦
    measure_iUnion_null fun w ↦ measure_iUnion_null fun hzero ↦ ?_
  have hsh := hμ.shift_invariant_int i (subshiftCylinder X (List.ofFn w))
    (measurableSet_subshiftCylinder X (List.ofFn w))
  rw [hsh]
  rw [wordMeasure_def, measureReal_def] at hzero
  exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top μ _)

omit [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- The topological support `Sup(μ)` is contained in the host shift space `X`. -/
theorem measureSupport_le (X : Subshift A ℤ) (μ : Measure X) :
    measureSupport X μ ≤ X := by
  classical
  intro x hx
  by_contra hxnot
  obtain ⟨U, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem X.isClosed hxnot
  let a : ℤ := if hU : U.Nonempty then U.min' hU else 0
  let b : ℤ := if hU : U.Nonempty then U.max' hU else 0
  let m : ℕ := (b - a + 1).toNat
  let w : List A := List.ofFn fun j : Fin m ↦ x (a + (j.1 : ℤ))
  have hpos : 0 < wordMeasure μ w := hx a m
  have hne : (subshiftCylinder X w).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : wordMeasure μ w = 0 := by simp [wordMeasure_def, hemp]
    linarith
  obtain ⟨y, hy⟩ := hne
  let y' : X := X.restrictShift (-a) y
  have hy_cyl : y'.1 ∈ SymbolicDynamics.FullShift.cylinder U x := by
    intro k hk
    have hU : U.Nonempty := ⟨k, hk⟩
    have hak : a ≤ k := by simpa [a, hU] using U.min'_le k hk
    have hkb : k ≤ b := by simpa [b, hU] using U.le_max' k hk
    let idx : ℕ := (k - a).toNat
    have hidx : idx < m := by dsimp [idx, m]; omega
    have hy_idx := hy idx (by simp [w, hidx])
    have hcast1 : -a + k = (idx : ℤ) := by dsimp [idx]; omega
    have hcast2 : a + (idx : ℤ) = k := by dsimp [idx]; omega
    change y.1 (-a + k) = x k
    rw [hcast1, hy_idx]
    simpa [w, List.getElem_ofFn] using congrArg x hcast2
  exact hdisj.le_bot ⟨hy_cyl, y'.2⟩

omit [Fintype A] in
/-- Every shift-invariant Borel probability measure `μ` on `X` restricts to a shift-invariant
Borel probability measure `ν` on `Sup(μ)` pushing forward to `μ` and agreeing on all word
measures. -/
theorem exists_shiftInvariantMeasure_measureSupport [Finite A] {X : Subshift A ℤ} {μ : Measure X}
    (hμ : IsShiftInvariantMeasure X μ) :
    ∃ ν : Measure (measureSupport X μ),
      IsShiftInvariantMeasure (measureSupport X μ) ν ∧
      ν.map (Set.inclusion (measureSupport_le X μ)) = μ ∧
      ∀ w : List A, wordMeasure ν w = wordMeasure μ w := by
  let f : measureSupport X μ → X := Set.inclusion (measureSupport_le X μ)
  have hf_cont : Continuous f := continuous_inclusion (measureSupport_le X μ)
  have hf_emb : Topology.IsEmbedding f :=
    Topology.IsEmbedding.of_comp hf_cont continuous_subtype_val Topology.IsEmbedding.subtypeVal
  have hrange : Set.range f = Subtype.val ⁻¹' (measureSupport X μ : Set (ℤ → A)) := by
    ext x
    simp only [Set.mem_range, Set.mem_preimage, SetLike.mem_coe, f]
    constructor
    · rintro ⟨z, rfl⟩
      exact z.2
    · intro hx
      exact ⟨⟨x.1, hx⟩, rfl⟩
  have hf_closed : Topology.IsClosedEmbedding f :=
    ⟨hf_emb, hrange ▸ (measureSupport X μ).isClosed.preimage continuous_subtype_val⟩
  have hf_meas : MeasurableEmbedding f := hf_closed.measurableEmbedding
  have hf_null : μ (Set.range f)ᶜ = 0 := by
    rw [hrange]
    exact measureSupport_compl_eq_zero hμ
  let ν : Measure (measureSupport X μ) := μ.comap f
  have hprob_μ : IsProbabilityMeasure μ := hμ.isProbability
  have hmap_eq : ν.map f = μ := by
    ext s hs
    rw [Measure.map_apply hf_cont.measurable hs, hf_meas.comap_apply,
      Set.image_preimage_eq_inter_range, ← Set.sdiff_compl, measure_sdiff_null hf_null]
  have hprob_ν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hf_meas.comap_apply, Set.image_univ, ← Set.inter_univ (Set.range f), Set.inter_comm,
      ← Set.sdiff_compl, measure_sdiff_null hf_null]
    exact measure_univ
  refine ⟨ν, ⟨hprob_ν, fun U hU ↦ ?_⟩, hmap_eq, fun w ↦ ?_⟩
  · have himg : f '' ((measureSupport X μ).restrictShift 1 ⁻¹' U) =
        (X.restrictShift 1 ⁻¹' (f '' U)) ∩ Set.range f := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_range]
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨(measureSupport X μ).restrictShift 1 z, hz, rfl⟩, z, rfl⟩
      · rintro ⟨⟨z, hzU, hfz⟩, z', rfl⟩
        have hcomm : f ((measureSupport X μ).restrictShift 1 z') = X.restrictShift 1 (f z') := rfl
        rw [← hcomm] at hfz
        have hzz : z = (measureSupport X μ).restrictShift 1 z' := hf_meas.injective hfz
        refine ⟨z', ?_, rfl⟩
        simpa [Set.mem_preimage, hzz] using hzU
    rw [hf_meas.comap_apply, hf_meas.comap_apply, himg, ← Set.sdiff_compl,
      measure_sdiff_null hf_null]
    exact hμ.shift_invariant (f '' U) (hf_meas.measurableSet_image.mpr hU)
  · conv_rhs => rw [← hmap_eq]
    rw [wordMeasure_def, wordMeasure_def, measureReal_def, measureReal_def,
      Measure.map_apply hf_cont.measurable (measurableSet_subshiftCylinder X w)]
    congr 1

/-- A probability measure `μ` on a subshift `X` is a **1-step Markov measure** if it is defined
by an irreducible Markov pair `(v, M)` with `X_M ⊆ X`. -/
def IsOneStepMarkovMeasure (X : Subshift A ℤ) (μ : Measure X) : Prop :=
  IsShiftInvariantMeasure X μ ∧
    ∃ (v : A → ℝ) (M : Matrix A A ℝ),
      IsMarkovPair v M ∧ markovSubshift M ≤ X ∧
      ∀ w : List A, wordMeasure μ w = markovWordFun v M w

/-- Unrestricted `1`-step Markov measure (without requiring `M` to be irreducible). -/
def IsOneStepMarkovMeasureUnrestricted (X : Subshift A ℤ) (μ : Measure X) : Prop :=
  IsShiftInvariantMeasure X μ ∧
    ∃ (v : A → ℝ) (M : Matrix A A ℝ),
      IsMarkovPairUnrestricted v M ∧ markovSubshift M ≤ X ∧
      ∀ w : List A, wordMeasure μ w = markovWordFun v M w

omit [BorelSpace A] [SecondCountableTopology A] in
/-- Definitional characterization of `IsOneStepMarkovMeasure`. -/
theorem isOneStepMarkovMeasure_iff {X : Subshift A ℤ} {μ : Measure X} :
    IsOneStepMarkovMeasure X μ ↔
      IsShiftInvariantMeasure X μ ∧
        ∃ (v : A → ℝ) (M : Matrix A A ℝ),
          IsMarkovPair v M ∧ markovSubshift M ≤ X ∧
          ∀ w : List A, wordMeasure μ w = markovWordFun v M w := Iff.rfl

omit [BorelSpace A] [SecondCountableTopology A] in
/-- Definitional characterization of `IsOneStepMarkovMeasureUnrestricted`. -/
theorem isOneStepMarkovMeasureUnrestricted_iff {X : Subshift A ℤ} {μ : Measure X} :
    IsOneStepMarkovMeasureUnrestricted X μ ↔
      IsShiftInvariantMeasure X μ ∧
        ∃ (v : A → ℝ) (M : Matrix A A ℝ),
          IsMarkovPairUnrestricted v M ∧ markovSubshift M ≤ X ∧
          ∀ w : List A, wordMeasure μ w = markovWordFun v M w := Iff.rfl

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- The **`k`-block presentation** `X^{(k)} = γ_k(X)` (`soficMeasures.tex:234–238`) as a
subshift over the allowed-block alphabet `{u : Fin k → A // List.ofFn u ∈ subshiftLang X}`
(`≅ ℒ_k(X)`). -/
def higherBlockSubshift (X : Subshift A ℤ) {k : ℕ} (hk : 0 < k) :
    Subshift {u : Fin k → A // List.ofFn u ∈ subshiftLang X} ℤ where
  carrier :=
    (fun z : ℤ → {u : Fin k → A // List.ofFn u ∈ subshiftLang X} ↦ fun i ↦ (z i).1) ⁻¹'
      (X.twoSidedHigherBlock hk : Set (ℤ → Fin k → A))
  isClosed :=
    (X.twoSidedHigherBlock hk).isClosed.preimage
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))
  mapsTo g _ hz := (X.twoSidedHigherBlock hk).mapsTo g hz

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- Definitional expansion of `higherBlockSubshift`. -/
theorem higherBlockSubshift_def (X : Subshift A ℤ) {k : ℕ} (hk : 0 < k) :
    (higherBlockSubshift X hk :
        Set (ℤ → {u : Fin k → A // List.ofFn u ∈ subshiftLang X})) =
      (fun z : ℤ → {u : Fin k → A // List.ofFn u ∈ subshiftLang X} ↦ fun i ↦ (z i).1) ⁻¹'
        (X.twoSidedHigherBlock hk : Set (ℤ → Fin k → A)) := rfl

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- Membership characterization for `higherBlockSubshift`. -/
@[simp]
theorem mem_higherBlockSubshift_iff {X : Subshift A ℤ} {k : ℕ} {hk : 0 < k}
    {z : ℤ → {u : Fin k → A // List.ofFn u ∈ subshiftLang X}} :
    z ∈ higherBlockSubshift X hk ↔ (fun i ↦ (z i).1) ∈ X.twoSidedHigherBlock hk := Iff.rfl

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- The **`k`-th higher block code** `γ_k : X ≃ₜ X^{(k)}` (`soficMeasures.tex:234–238`),
mapping `x ∈ X` to `i ↦ ⟨twoSidedHigherBlockMap k x.1 i, ...⟩` over `ℒ_k(X)`. -/
def higherBlockHomeomorph (X : Subshift A ℤ) {k : ℕ} (hk : 0 < k) :
    X ≃ₜ higherBlockSubshift X hk where
  toFun x :=
    ⟨fun i ↦ ⟨twoSidedHigherBlockMap k x.1 i, ⟨X.restrictShift i x, fun j hj ↦ by
      simp only [List.length_ofFn] at hj
      simp only [Subshift.coe_restrictShift, shift_apply, List.getElem_ofFn,
        twoSidedHigherBlockMap_apply]⟩⟩,
     ⟨x.1, x.2, rfl⟩⟩
  invFun z :=
    ⟨twoSidedHigherBlockProj hk (fun i ↦ (z.1 i).1),
      (Subshift.mem_twoSidedHigherBlock_iff_overlap_and_proj.mp
        (mem_higherBlockSubshift_iff.mp z.2)).2⟩
  left_inv x := Subtype.ext (twoSidedHigherBlockProj_twoSidedHigherBlockMap hk x.1)
  right_inv z := Subtype.ext <| funext fun i ↦ Subtype.ext <|
    congrFun (twoSidedHigherBlockMap_twoSidedHigherBlockProj_of_mem hk
      (Subshift.mem_twoSidedHigherBlock_iff_overlap_and_proj.mp
        (mem_higherBlockSubshift_iff.mp z.2)).1) i
  continuous_toFun :=
    (continuous_pi fun i ↦
      (((continuous_apply i).comp (continuous_twoSidedHigherBlockMap k)).comp
        continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_twoSidedHigherBlockProj hk).comp
      ((continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).comp
        continuous_subtype_val)).subtype_mk _

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- Definitional expansion of `higherBlockHomeomorph`. -/
theorem higherBlockHomeomorph_def (X : Subshift A ℤ) {k : ℕ} (hk : 0 < k) (x : X) :
    higherBlockHomeomorph X hk x =
      ⟨fun i ↦ ⟨twoSidedHigherBlockMap k x.1 i, ⟨X.restrictShift i x, fun j hj ↦ by
        simp only [List.length_ofFn] at hj
        simp only [Subshift.coe_restrictShift, shift_apply, List.getElem_ofFn,
          twoSidedHigherBlockMap_apply]⟩⟩,
       ⟨x.1, x.2, rfl⟩⟩ := rfl

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- Coordinate coercion of `higherBlockHomeomorph X hk x` recovers `twoSidedHigherBlockMap`. -/
@[simp]
theorem coe_higherBlockHomeomorph_apply (X : Subshift A ℤ) {k : ℕ} (hk : 0 < k) (x : X)
    (i : ℤ) : ((higherBlockHomeomorph X hk x).1 i).1 = twoSidedHigherBlockMap k x.1 i := rfl

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- Coercion of `(higherBlockHomeomorph X hk).symm z` equals `twoSidedHigherBlockProj`. -/
@[simp]
theorem coe_higherBlockHomeomorph_symm_apply (X : Subshift A ℤ) {k : ℕ} (hk : 0 < k)
    (z : higherBlockSubshift X hk) :
    (((higherBlockHomeomorph X hk).symm z : X) : ℤ → A) =
      twoSidedHigherBlockProj hk (fun i ↦ (z.1 i).1) := rfl

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- `higherBlockHomeomorph` intertwines the restricted shifts on `X` and
`higherBlockSubshift X hk`. -/
theorem higherBlockHomeomorph_restrictShift (X : Subshift A ℤ) {k : ℕ} (hk : 0 < k)
    (g : ℤ) (x : X) :
    higherBlockHomeomorph X hk (X.restrictShift g x) =
      (higherBlockSubshift X hk).restrictShift g (higherBlockHomeomorph X hk x) := by
  ext i j
  simp [twoSidedHigherBlockMap_apply, Subshift.coe_restrictShift, shift_apply, add_assoc]

omit [Fintype A] in
/-- Equation (2.4): if `ν` is the image of `μ` under the `k`-th higher block
code `γ_k : X → X^{(k)}` over `ℒ_k(X)`, then `ν̂([u]) = μ̂(u)` for every `u ∈ ℒ_k(X)`. -/
theorem wordMeasure_higherBlockSubshift_singleton (X : Subshift A ℤ) (μ : Measure X)
    {k : ℕ} (hk : 0 < k) (u : {u : Fin k → A // List.ofFn u ∈ subshiftLang X}) :
    wordMeasure (μ.map (higherBlockHomeomorph X hk)) [u] = wordMeasure μ (List.ofFn u.1) := by
  have hcont := (higherBlockHomeomorph X hk).continuous
  have hmeas_cyl : MeasurableSet (subshiftCylinder (higherBlockSubshift X hk) [u]) :=
    ((isClosed_fullCylinder [u]).preimage continuous_subtype_val).measurableSet
  rw [wordMeasure_def, measureReal_def, Measure.map_apply hcont.measurable hmeas_cyl,
    ← measureReal_def, wordMeasure_def]
  congr 1; ext x; simp only [Set.mem_preimage, mem_subshiftCylinder_iff, mem_fullCylinder_iff,
    List.length_singleton, List.length_ofFn, List.getElem_ofFn]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa [coe_higherBlockHomeomorph_apply, twoSidedHigherBlockMap_apply] using
      congrFun (congrArg Subtype.val (h 0 Nat.zero_lt_one)) ⟨i, hi⟩
  · obtain rfl : i = 0 := by omega
    exact Subtype.ext <| funext fun j ↦
      by simpa [coe_higherBlockHomeomorph_apply, twoSidedHigherBlockMap_apply] using h j.1 j.2

/-- A probability measure `μ` on a subshift `X` is **`k`-step Markov** (`k ≥ 1`) if its image
under the `k`-th higher block code `γ_k : X → X^{(k)}` (with alphabet `ℒ_k(X)`) is a `1`-step
Markov measure `ν` on `X^{(k)}`. -/
def IsKStepMarkovMeasure (X : Subshift A ℤ) (μ : Measure X) (k : ℕ) : Prop :=
  ∃ hk : 0 < k,
    let _ : DecidablePred (fun u : Fin k → A ↦ List.ofFn u ∈ subshiftLang X) :=
      Classical.decPred _
    IsOneStepMarkovMeasure (higherBlockSubshift X hk) (μ.map (higherBlockHomeomorph X hk))

/-- Unrestricted `k`-step Markov measure (`k ≥ 1`). -/
def IsKStepMarkovMeasureUnrestricted (X : Subshift A ℤ) (μ : Measure X) (k : ℕ) : Prop :=
  ∃ hk : 0 < k,
    IsOneStepMarkovMeasureUnrestricted (X.twoSidedHigherBlock hk)
      (μ.map (X.twoSidedHigherBlockHomeomorph hk))

omit [BorelSpace A] [SecondCountableTopology A] in
/-- Definitional characterization of `IsKStepMarkovMeasure`. -/
theorem isKStepMarkovMeasure_iff {X : Subshift A ℤ} {μ : Measure X} {k : ℕ} :
    IsKStepMarkovMeasure X μ k ↔
      ∃ hk : 0 < k,
        let _ : DecidablePred (fun u : Fin k → A ↦ List.ofFn u ∈ subshiftLang X) :=
          Classical.decPred _
        IsOneStepMarkovMeasure (higherBlockSubshift X hk)
          (μ.map (higherBlockHomeomorph X hk)) := Iff.rfl

omit [BorelSpace A] [SecondCountableTopology A] in
/-- Definitional characterization of `IsKStepMarkovMeasureUnrestricted`. -/
theorem isKStepMarkovMeasureUnrestricted_iff {X : Subshift A ℤ} {μ : Measure X} {k : ℕ} :
    IsKStepMarkovMeasureUnrestricted X μ k ↔
      ∃ hk : 0 < k,
        IsOneStepMarkovMeasureUnrestricted (X.twoSidedHigherBlock hk)
          (μ.map (X.twoSidedHigherBlockHomeomorph hk)) := Iff.rfl

omit [Fintype A] in
/-- Equation (2.4): if `ν` is the image of `μ` under the `k`-th higher block
code `γ_k`, then `ν̂([u]) = μ̂(u)` for every word `u` of length `k`. -/
theorem wordMeasure_twoSidedHigherBlock_singleton (X : Subshift A ℤ) (μ : Measure X)
    {k : ℕ} (hk : 0 < k) (u : Fin k → A) :
    wordMeasure (μ.map (X.twoSidedHigherBlockHomeomorph hk)) [u] =
      wordMeasure μ (List.ofFn u) := by
  have hcont := (X.twoSidedHigherBlockHomeomorph hk).continuous
  have hmeas_cyl : MeasurableSet (subshiftCylinder (X.twoSidedHigherBlock hk) [u]) :=
    ((isClosed_fullCylinder [u]).preimage continuous_subtype_val).measurableSet
  rw [wordMeasure_def, measureReal_def, Measure.map_apply hcont.measurable hmeas_cyl,
    ← measureReal_def, wordMeasure_def]
  congr 1; ext x
  simp only [Set.mem_preimage, mem_subshiftCylinder_iff, mem_fullCylinder_iff,
    List.length_singleton, List.length_ofFn, Subshift.coe_twoSidedHigherBlockHomeomorph_apply,
    List.getElem_ofFn]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa [twoSidedHigherBlockMap_apply] using congrFun (h 0 Nat.zero_lt_one) ⟨i, hi⟩
  · obtain rfl : i = 0 := by omega
    funext j; simpa [twoSidedHigherBlockMap_apply] using h j.1 j.2

private lemma sum_subtype_eq_sum_of_zero {α : Type*} [Fintype α] {P : α → Prop}
    [DecidablePred P] (f : α → ℝ) (hf : ∀ x, ¬ P x → f x = 0) :
    (∑ x : {x : α // P x}, f x.1) = ∑ x : α, f x := by
  have h := Fintype.sum_subtype_add_sum_subtype P f
  rw [Finset.sum_eq_zero (fun (x : {x : α // ¬ P x}) _ ↦ hf x.1 x.2), add_zero] at h; exact h

private lemma markovWordFun_eq_lift {B : Type*} [DecidableEq B] {P : B → Prop} [DecidablePred P]
    (v : {b : B // P b} → ℝ) (M : Matrix {b : B // P b} {b : B // P b} ℝ) (b₀ : {b : B // P b}) :
    let vExt : B → ℝ := fun b ↦ if hb : P b then v ⟨b, hb⟩ else 0
    let MExt : Matrix B B ℝ := Matrix.of fun b₁ b₂ ↦
      if h₁ : P b₁ then if h₂ : P b₂ then M ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ else 0
      else if b₂ = b₀.1 then 1 else 0
    ∀ (w : List {b : B // P b}),
      markovWordFun vExt MExt (w.map Subtype.val) = markovWordFun v M w := by
  intro vExt MExt w; cases w with
  | nil => simp
  | cons a w =>
    have htr : ∀ (c : {b : B // P b}) (l : List {b : B // P b}),
        markovTransitionProd MExt c.1 (l.map Subtype.val) = markovTransitionProd M c l := by
      intro c l; induction l generalizing c with
      | nil => simp
      | cons d l ih =>
        simp only [List.map_cons, markovTransitionProd_cons, MExt, Matrix.of_apply, c.2, d.2,
          ↓reduceDIte, ih d]
    simp only [List.map_cons, markovWordFun_cons, vExt, a.2, ↓reduceDIte, htr a w]

private lemma markovWordFun_eq_restrict {B : Type*} {P : B → Prop}
    (v : B → ℝ) (M : Matrix B B ℝ) (w : List {b : B // P b}) :
    markovWordFun (fun b : {b : B // P b} ↦ v b.1) (Matrix.of fun b₁ b₂ ↦ M b₁.1 b₂.1) w =
      markovWordFun v M (w.map Subtype.val) := by
  cases w with
  | nil => simp
  | cons a w =>
    have htr : ∀ (c : {b : B // P b}) (l : List {b : B // P b}),
        markovTransitionProd (Matrix.of fun b₁ b₂ ↦ M b₁.1 b₂.1) c l =
          markovTransitionProd M c.1 (l.map Subtype.val) := by
      intro c l; induction l generalizing c with
      | nil => simp | cons d l ih => simp [markovTransitionProd_cons, ih d]
    simp [markovWordFun_cons, htr a w]

private lemma markovTransitionProd_ext_zero_of_exists_not {B : Type*} [DecidableEq B]
    {P : B → Prop} [DecidablePred P] (M : Matrix {b : B // P b} {b : B // P b} ℝ)
    (b₀ : {b : B // P b}) :
    let MExt : Matrix B B ℝ := Matrix.of fun b₁ b₂ ↦
      if h₁ : P b₁ then if h₂ : P b₂ then M ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ else 0
      else if b₂ = b₀.1 then 1 else 0
    ∀ (c : B), P c → ∀ (l : List B), (∃ b ∈ l, ¬ P b) →
      markovTransitionProd MExt c l = 0 := by
  intro MExt c hc l hex; induction l generalizing c with
  | nil => rcases hex with ⟨_, hmem, _⟩; simp at hmem
  | cons d l ih =>
    simp only [markovTransitionProd_cons]
    by_cases hd : P d
    · rcases hex with ⟨b, hb, hnb⟩; rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hd hnb
      · rw [ih d hd ⟨b, hb, hnb⟩, mul_zero]
    · simp only [MExt, Matrix.of_apply, hc, hd, ↓reduceDIte, zero_mul]

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
private lemma continuous_higherBlockToTwoSided (X : Subshift A ℤ) {k : ℕ} (hk : 0 < k) :
    Continuous (fun z : higherBlockSubshift X hk ↦
      (⟨fun i ↦ (z.1 i).1, z.2⟩ : X.twoSidedHigherBlock hk)) :=
  ((continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).comp
    continuous_subtype_val).subtype_mk _

omit [Fintype A] in
private lemma wordMeasure_higherBlock_map_eq (X : Subshift A ℤ) (μ : Measure X) {k : ℕ}
    (hk : 0 < k) (W : List {u : Fin k → A // List.ofFn u ∈ subshiftLang X}) :
    wordMeasure (μ.map (higherBlockHomeomorph X hk)) W =
      wordMeasure (μ.map (X.twoSidedHigherBlockHomeomorph hk)) (W.map Subtype.val) := by
  let ι : higherBlockSubshift X hk → X.twoSidedHigherBlock hk := fun z ↦ ⟨fun i ↦ (z.1 i).1, z.2⟩
  have hι_cont := continuous_higherBlockToTwoSided X hk
  have hmap : (μ.map (higherBlockHomeomorph X hk)).map ι =
      μ.map (X.twoSidedHigherBlockHomeomorph hk) := by
    rw [Measure.map_map hι_cont.measurable (higherBlockHomeomorph X hk).continuous.measurable]
    congr 1
  have hcyl : ι ⁻¹' subshiftCylinder (X.twoSidedHigherBlock hk) (W.map Subtype.val) =
      subshiftCylinder (higherBlockSubshift X hk) W := by
    ext z; simp only [Set.mem_preimage, mem_subshiftCylinder_iff, mem_fullCylinder_iff,
      List.length_map, ι]
    exact ⟨fun hz i hi ↦ Subtype.ext (by simpa using hz i hi),
      fun hz i hi ↦ by simpa using congrArg Subtype.val (hz i hi)⟩
  rw [← hmap]; simp only [wordMeasure_def, measureReal_def]
  rw [Measure.map_apply hι_cont.measurable (measurableSet_subshiftCylinder _ _), hcyl]

/-- Every `k`-step Markov measure on `X` is also an unrestricted `k`-step Markov measure on
`X.twoSidedHigherBlock hk` (extending `(v, M)` from `ℒ_k(X)` to `Fin k → A` with `0` on
forbidden blocks and no incoming transitions into forbidden states). -/
theorem IsKStepMarkovMeasure.toUnrestricted {X : Subshift A ℤ} {μ : Measure X} {k : ℕ}
    (h : IsKStepMarkovMeasure X μ k) :
    IsKStepMarkovMeasureUnrestricted X μ k := by
  classical
  rcases h with ⟨hk, hν_inv, v, M, hp, hXM, hword⟩
  let P : (Fin k → A) → Prop := fun u ↦ List.ofFn u ∈ subshiftLang X
  let _ : DecidablePred P := Classical.decPred P; let Ak := {u : Fin k → A // P u}
  obtain ⟨u₀, _⟩ := hp.probDist.exists_pos
  let vExt : (Fin k → A) → ℝ := fun u ↦ if hu : P u then v ⟨u, hu⟩ else 0
  let MExt : Matrix (Fin k → A) (Fin k → A) ℝ := Matrix.of fun u₁ u₂ ↦
    if h₁ : P u₁ then if h₂ : P u₂ then M ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ else 0
    else if u₂ = u₀.1 then 1 else 0
  have hmap_eq : μ.map (X.twoSidedHigherBlockHomeomorph hk) =
      (μ.map (higherBlockHomeomorph X hk)).map (fun z : higherBlockSubshift X hk ↦
        (⟨fun i ↦ (z.1 i).1, z.2⟩ : X.twoSidedHigherBlock hk)) := by
    rw [Measure.map_map (continuous_higherBlockToTwoSided X hk).measurable
      (higherBlockHomeomorph X hk).continuous.measurable]; congr 1
  have hν'_inv : IsShiftInvariantMeasure (X.twoSidedHigherBlock hk)
      (μ.map (X.twoSidedHigherBlockHomeomorph hk)) :=
    hmap_eq ▸ isShiftInvariantMeasure_map hν_inv (continuous_higherBlockToTwoSided X hk) fun _ ↦ rfl
  have hv_nonneg : ∀ u : Fin k → A, 0 ≤ vExt u := fun u ↦ by
    dsimp only [vExt]; split_ifs <;> [exact hp.probDist.nonneg _; exact le_rfl]
  have hv_sum : ∑ u : Fin k → A, vExt u = 1 := by
    rw [← sum_subtype_eq_sum_of_zero (P := P) vExt fun u hu ↦ by simp [vExt, hu],
      Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦
        show vExt x.1 = v x by simp [vExt, show P x.1 from x.2]]
    convert hp.probDist.sum_eq_one
  have hM_nonneg : ∀ u₁ u₂ : Fin k → A, 0 ≤ MExt u₁ u₂ := fun u₁ u₂ ↦ by
    dsimp only [MExt, Matrix.of_apply]
    split_ifs <;> [exact hp.stochasticMat.nonneg _ _; exact le_rfl; exact zero_le_one; exact le_rfl]
  have hM_row : ∀ u₁ : Fin k → A, ∑ u₂ : Fin k → A, MExt u₁ u₂ = 1 := fun u₁ ↦ by
    by_cases h₁ : P u₁
    · rw [← sum_subtype_eq_sum_of_zero (P := P) (fun u₂ ↦ MExt u₁ u₂)
          fun u₂ hu₂ ↦ by simp [MExt, h₁, hu₂],
        Finset.sum_congr rfl fun u₂ (_ : u₂ ∈ Finset.univ) ↦
          show MExt u₁ u₂.1 = M ⟨u₁, h₁⟩ u₂ by
            simp only [MExt, Matrix.of_apply, h₁, show P u₂.1 from u₂.2, ↓reduceDIte]]
      convert hp.stochasticMat.row_sum ⟨u₁, h₁⟩
    · simp [MExt, h₁]
  have hstat : ProbabilityTheory.IsStationaryMeasure MExt vExt := by
    ext u₂; simp only [Matrix.vecMul, dotProduct]
    by_cases h₂ : P u₂
    · have hs := congrFun hp.stationary ⟨u₂, h₂⟩; simp only [Matrix.vecMul, dotProduct] at hs
      rw [← sum_subtype_eq_sum_of_zero (P := P) (fun u₁ ↦ vExt u₁ * MExt u₁ u₂)
          fun u₁ hu₁ ↦ by simp [vExt, hu₁],
        Finset.sum_congr rfl fun u₁ (_ : u₁ ∈ Finset.univ) ↦
          show vExt u₁.1 * MExt u₁.1 u₂ = v u₁ * M u₁ ⟨u₂, h₂⟩ by
            simp only [vExt, MExt, Matrix.of_apply, show P u₁.1 from u₁.2, h₂, ↓reduceDIte],
        show vExt u₂ = v ⟨u₂, h₂⟩ by simp only [vExt, h₂, ↓reduceDIte]]
      convert hs
    · have hz : ∀ u₁ : Fin k → A, vExt u₁ * MExt u₁ u₂ = 0 := fun u₁ ↦ by
        by_cases h₁ : P u₁ <;> simp [vExt, MExt, h₁, h₂]
      simp [hz, vExt, h₂]
  have hXM_ext : markovSubshift MExt ≤ X.twoSidedHigherBlock hk := fun x hx ↦ by
    have hP : ∀ i : ℤ, P (x i) := fun i ↦ by
      have hs := hx (i - 1); rw [show i - 1 + 1 = i by omega] at hs
      dsimp only [MExt, Matrix.of_apply] at hs
      split_ifs at hs with h1 h2 h3 <;>
        first | exact h2 | exact h3 ▸ u₀.2 | exact absurd hs (lt_irrefl 0)
    exact hXM fun i ↦ by simpa [MExt, hP i, hP (i + 1)] using hx i
  refine ⟨hk, hν'_inv, vExt, MExt, ⟨⟨hv_nonneg, hv_sum⟩, ⟨hM_nonneg, hM_row⟩, hstat⟩, hXM_ext,
    fun W ↦ ?_⟩
  cases W with | nil => rw [wordMeasure_nil hν'_inv, markovWordFun_nil] | cons u W' =>
    by_cases hW : ∀ a ∈ u :: W', P a
    · let W_sub : List Ak :=
        List.ofFn fun i : Fin (u :: W').length ↦ ⟨(u :: W')[i.1], hW _ (List.getElem_mem i.2)⟩
      have hW_map : W_sub.map Subtype.val = u :: W' := List.ext_getElem (by simp [W_sub])
        fun i _ _ ↦ by simp only [W_sub, List.map_ofFn, List.getElem_ofFn]; rfl
      rw [← hW_map, ← wordMeasure_higherBlock_map_eq X μ hk W_sub, hword W_sub]
      exact (markovWordFun_eq_lift v M u₀ W_sub).symm
    · have hemp : subshiftCylinder (X.twoSidedHigherBlock hk) (u :: W') = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; intro z hz; apply hW; intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha; obtain ⟨x, hx_mem, hzx⟩ := z.2
        have hzi := hz i hi; rw [← hzx] at hzi
        refine ⟨X.restrictShift (i : ℤ) ⟨x, hx_mem⟩, fun j hj ↦ ?_⟩
        simp only [List.length_ofFn] at hj
        simpa [Subshift.coe_restrictShift, shift_apply, twoSidedHigherBlockMap_apply,
          List.getElem_ofFn] using congrFun hzi ⟨j, hj⟩
      have hlhs : wordMeasure (μ.map (X.twoSidedHigherBlockHomeomorph hk)) (u :: W') = 0 := by
        simp [wordMeasure_def, hemp]
      have hrhs : markovWordFun vExt MExt (u :: W') = 0 := by
        rw [markovWordFun_cons]; by_cases hu : P u
        · push Not at hW; rcases hW with ⟨a, ha, hna⟩; rcases List.mem_cons.mp ha with rfl | ha
          · exact absurd hu hna
          · rw [markovTransitionProd_ext_zero_of_exists_not M u₀ u hu W' ⟨a, ha, hna⟩, mul_zero]
        · simp [vExt, hu]
      rw [hlhs, hrhs]

/-- Lifting an unrestricted `k`-step Markov measure on `X` to a genuine `k`-step Markov measure
(with an irreducible transition matrix on `ℒ_k(X)`) whenever `μ` has full word support on `ℒ(X)`
and `X` is topologically irreducible (mixing/transitive across arbitrary words). -/
theorem isKStepMarkovMeasure_of_unrestricted_of_irreducible {X : Subshift A ℤ} {μ : Measure X}
    {k : ℕ} (hunres : IsKStepMarkovMeasureUnrestricted X μ k)
    (hpos : ∀ w : List A, w ∈ subshiftLang X → 0 < wordMeasure μ w)
    (hirr : ∀ u₁ ∈ subshiftLang X, ∀ u₂ ∈ subshiftLang X,
      ∃ z : List A, u₁ ++ z ++ u₂ ∈ subshiftLang X) :
    IsKStepMarkovMeasure X μ k := by
  classical
  rcases hunres with ⟨hk, hν_inv, v, M, hp, hXM, hword⟩
  let P : (Fin k → A) → Prop := fun u ↦ List.ofFn u ∈ subshiftLang X
  let _ : DecidablePred P := Classical.decPred P; let Ak := {u : Fin k → A // P u}
  let vRes : Ak → ℝ := fun u ↦ v u.1; let MRes : Matrix Ak Ak ℝ := Matrix.of fun u₁ u₂ ↦ M u₁.1 u₂.1
  have hv_zero : ∀ u : Fin k → A, ¬ P u → v u = 0 := fun u hu ↦ by
    have h1 := hword [u]
    rw [wordMeasure_twoSidedHigherBlock_singleton X μ hk u, markovWordFun_cons,
      markovTransitionProd_nil, mul_one] at h1
    rw [← h1]; exact wordMeasure_eq_zero_of_not_mem_subshiftLang μ hu
  have hv_pos : ∀ u : Ak, 0 < vRes u := fun u ↦ by
    have h1 := hword [u.1]
    rw [wordMeasure_twoSidedHigherBlock_singleton X μ hk u.1, markovWordFun_cons,
      markovTransitionProd_nil, mul_one] at h1
    rw [show vRes u = v u.1 from rfl, ← h1]; exact hpos (List.ofFn u.1) u.2
  have hM_zero : ∀ (u₁ : Ak) (u₂ : Fin k → A), ¬ P u₂ → M u₁.1 u₂ = 0 := fun u₁ u₂ hu₂ ↦ by
    have hstat := congrFun hp.stationary u₂; simp only [Matrix.vecMul, dotProduct] at hstat
    rw [hv_zero u₂ hu₂] at hstat
    have hprod0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      mul_nonneg (hp.probDist.nonneg u) (hp.stochasticMat.nonneg u u₂)).mp hstat u₁.1
      (Finset.mem_univ _)
    exact (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt (hv_pos u₁))
  have hv_res_sum : ∑ u : Ak, vRes u = 1 := by
    rw [show (∑ u : Ak, vRes u) = ∑ u : Fin k → A, v u from
      sum_subtype_eq_sum_of_zero v hv_zero, hp.probDist.sum_eq_one]
  have hM_res_row : ∀ u₁ : Ak, ∑ u₂ : Ak, MRes u₁ u₂ = 1 := fun u₁ ↦ by
    rw [show (∑ u₂ : Ak, MRes u₁ u₂) = ∑ u₂ : Fin k → A, M u₁.1 u₂ from
      sum_subtype_eq_sum_of_zero (fun u₂ ↦ M u₁.1 u₂) (hM_zero u₁), hp.stochasticMat.row_sum]
  have hM_res_stat : ProbabilityTheory.IsStationaryMeasure MRes vRes := by
    ext u₂; simp only [Matrix.vecMul, dotProduct]
    rw [show (∑ u₁ : Ak, vRes u₁ * MRes u₁ u₂) = ∑ u₁ : Fin k → A, v u₁ * M u₁ u₂.1 from
      sum_subtype_eq_sum_of_zero (fun u₁ ↦ v u₁ * M u₁ u₂.1) fun u₁ hu₁ ↦ by simp [hv_zero u₁ hu₁]]
    simpa [Matrix.vecMul, dotProduct, vRes] using congrFun hp.stationary u₂.1
  have hM_res_nonneg : ∀ u₁ u₂ : Ak, 0 ≤ MRes u₁ u₂ := fun u₁ u₂ ↦ hp.stochasticMat.nonneg u₁.1 u₂.1
  have hM_res_irr : MRes.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hM_res_nonneg]; intro u₁ u₂
    obtain ⟨z, hw_mem⟩ := hirr (List.ofFn u₁.1) u₁.2 (List.ofFn u₂.1) u₂.2
    let w : List A := List.ofFn u₁.1 ++ z ++ List.ofFn u₂.1
    have hw_len : w.length = k + z.length + k := by simp [w]; omega
    obtain ⟨x, hx⟩ := hw_mem; have hw_mem' : w ∈ subshiftLang X := ⟨x, hx⟩
    let t : ℕ := k + z.length; have ht_pos : 0 < t := by omega
    let b : ℕ → Ak := fun m ↦ (higherBlockHomeomorph X hk x).1 (m : ℤ)
    have hb_get : ∀ (m : ℕ) (hm : m < t + 1) (j : Fin k),
        (b m).1 j = w[m + j.1]'(by rw [hw_len]; omega) := fun m _ j ↦ by
      dsimp only [b, coe_higherBlockHomeomorph_apply, twoSidedHigherBlockMap_apply]
      rw [show (m : ℤ) + (j.1 : ℤ) = ((m + j.1 : ℕ) : ℤ) by omega]
      exact hx (m + j.1) (by rw [hw_len]; omega)
    have hb0 : b 0 = u₁ := Subtype.ext <| funext fun j ↦ by
      rw [hb_get 0 (Nat.succ_pos t) j]
      simp [w, List.append_assoc,
        List.getElem_append_left (by simp : j.1 < (List.ofFn u₁.1).length)]
    have hbt : b t = u₂ := Subtype.ext <| funext fun j ↦ by
      rw [hb_get t (lt_add_one t) j]; dsimp only [w]
      rw [List.getElem_append_right (by simp [t])]; simp [t]
    let BList : List (Fin k → A) := List.ofFn fun m : Fin (t + 1) ↦ (b m.1).1
    have hsub : subshiftCylinder X w ⊆ (X.twoSidedHigherBlockHomeomorph hk) ⁻¹'
        subshiftCylinder (X.twoSidedHigherBlock hk) BList := by
      intro x' hx' m hm; funext j; have hm' : m < t + 1 := by simpa [BList] using hm
      simp only [Subshift.coe_twoSidedHigherBlockHomeomorph_apply, twoSidedHigherBlockMap_apply,
        BList, List.getElem_ofFn]
      rw [show (m : ℤ) + (j.1 : ℤ) = ((m + j.1 : ℕ) : ℤ) by omega,
        hx' (m + j.1) (by rw [hw_len]; omega), hb_get m hm' j]
    have hprob_nu := hν_inv.isProbability
    have hwm_pos : 0 < wordMeasure (μ.map (X.twoSidedHigherBlockHomeomorph hk)) BList := by
      have hmeas := measurableSet_subshiftCylinder (X.twoSidedHigherBlock hk) BList
      have hne : μ ((X.twoSidedHigherBlockHomeomorph hk) ⁻¹'
          subshiftCylinder (X.twoSidedHigherBlock hk) BList) ≠ ⊤ := by
        rw [← Measure.map_apply (X.twoSidedHigherBlockHomeomorph hk).continuous.measurable hmeas]
        exact measure_ne_top _ _
      rw [wordMeasure_def, measureReal_def,
        Measure.map_apply (X.twoSidedHigherBlockHomeomorph hk).continuous.measurable hmeas]
      exact lt_of_lt_of_le (by simpa [wordMeasure_def, measureReal_def] using hpos w hw_mem')
        (ENNReal.toReal_mono hne (measure_mono hsub))
    rw [hword BList, show BList = (b 0).1 :: List.ofFn (fun m : Fin t ↦ (b (m.1 + 1)).1) by
      simp [BList, List.ofFn_succ], markovWordFun_cons] at hwm_pos
    have htr_pos :
        0 < markovTransitionProd M (b 0).1 (List.ofFn fun m : Fin t ↦ (b (m.1 + 1)).1) := by
      by_contra hle; push Not at hle
      simp [le_antisymm hle (markovTransitionProd_nonneg hp.stochasticMat _ _)] at hwm_pos
    have hadj := (markovTransitionProd_pos_iff hp.stochasticMat _ _).mp htr_pos
    have hstep_pos : ∀ (m : ℕ) (hm : m < t), 0 < MRes (b m) (b (m + 1)) := fun m hm ↦ by
      have h1 := hadj m (by simp [hm])
      have hleft : ((b 0).1 :: List.ofFn (fun m : Fin t ↦ (b (m.1 + 1)).1))[m]'
          (by simp; omega) = (b m).1 := by cases m <;> simp
      have hright : (List.ofFn (fun m : Fin t ↦ (b (m.1 + 1)).1))[m]'(by simp [hm]) =
          (b (m + 1)).1 := by simp
      rw [hleft, hright] at h1; exact h1
    have hpow_pos : ∀ m : ℕ, 0 < m → m ≤ t → 0 < (MRes ^ m) (b 0) (b m) := by
      intro m hm hle
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hstep_pos 0 ht_pos
        | succ m' =>
          rw [pow_succ, Matrix.mul_apply]
          exact lt_of_lt_of_le
            (mul_pos (ih (Nat.succ_pos m') (by omega)) (hstep_pos (m' + 1) (by omega)))
            (Finset.single_le_sum
              (f := fun c ↦ (MRes ^ (m' + 1)) (b 0) c * MRes c (b (m' + 1 + 1)))
              (fun _ _ ↦ mul_nonneg
                (Matrix.pow_apply_nonneg hM_res_nonneg _ _ _) (hM_res_nonneg _ _))
              (Finset.mem_univ (b (m' + 1))))
    exact ⟨t, ht_pos, by rw [← hb0, ← hbt]; exact hpow_pos t ht_pos le_rfl⟩
  let γ : X.twoSidedHigherBlock hk → higherBlockSubshift X hk :=
    fun z ↦ (higherBlockHomeomorph X hk) ((X.twoSidedHigherBlockHomeomorph hk).symm z)
  have hγ_cont : Continuous γ := (higherBlockHomeomorph X hk).continuous.comp
    (X.twoSidedHigherBlockHomeomorph hk).continuous_invFun
  have hγ_comm : ∀ z : X.twoSidedHigherBlock hk,
      γ ((X.twoSidedHigherBlock hk).restrictShift 1 z) =
        (higherBlockSubshift X hk).restrictShift 1 (γ z) := fun z ↦ by
    obtain ⟨x, rfl⟩ := (X.twoSidedHigherBlockHomeomorph hk).surjective z
    dsimp only [γ]
    rw [← Subshift.twoSidedHigherBlockHomeomorph_restrictShift,
      Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
      higherBlockHomeomorph_restrictShift]
  have hmap_eq : μ.map (higherBlockHomeomorph X hk) =
      (μ.map (X.twoSidedHigherBlockHomeomorph hk)).map γ := by
    rw [Measure.map_map hγ_cont.measurable
      (X.twoSidedHigherBlockHomeomorph hk).continuous.measurable]
    congr 1; funext x; dsimp only [Function.comp_apply, γ]; rw [Homeomorph.symm_apply_apply]
  have hν'_inv : IsShiftInvariantMeasure (higherBlockSubshift X hk)
      (μ.map (higherBlockHomeomorph X hk)) :=
    hmap_eq ▸ isShiftInvariantMeasure_map hν_inv hγ_cont hγ_comm
  refine ⟨hk, hν'_inv, vRes, MRes,
    { probDist := ⟨fun u ↦ hp.probDist.nonneg u.1, hv_res_sum⟩
      stochasticMat := ⟨hM_res_nonneg, hM_res_row⟩
      stationary := hM_res_stat
      irreducible := hM_res_irr },
    fun z hz ↦ hXM fun i ↦ by simpa [MRes] using hz i, fun W ↦ ?_⟩
  rw [wordMeasure_higherBlock_map_eq X μ hk W, hword (W.map Subtype.val)]
  exact (markovWordFun_eq_restrict v M W).symm

private lemma exists_positive_transition_chain {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M) :
    ∀ (t : ℕ) (_ht : 0 < t) (b₁ b₂ : B), 0 < (M ^ t) b₁ b₂ →
      ∃ p : List B, p.length = t - 1 ∧ 0 < markovTransitionProd M b₁ (p ++ [b₂]) := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro _ b₁ b₂ hpos
    cases t with
    | zero => exact ⟨[], rfl, by simpa using hpos⟩
    | succ t' =>
      rw [pow_succ, Matrix.mul_apply] at hpos
      obtain ⟨c, _, hc⟩ := (Finset.sum_pos_iff_of_nonneg fun c _ ↦
        mul_nonneg (Matrix.pow_apply_nonneg hM.nonneg _ _ _) (hM.nonneg _ _)).mp hpos
      have hc1 : 0 < (M ^ (t' + 1)) b₁ c := by
        by_contra hle; push Not at hle
        simp [le_antisymm hle (Matrix.pow_apply_nonneg hM.nonneg _ _ _)] at hc
      have hc2 : 0 < M c b₂ := by
        by_contra hle; push Not at hle; simp [le_antisymm hle (hM.nonneg _ _)] at hc
      obtain ⟨p, hplen, hp_pos⟩ := ih (Nat.succ_pos t') b₁ c hc1
      have hlast : (p ++ [c]).getLastD b₁ = c := by
        clear * -; induction p generalizing b₁ with
        | nil => rfl
        | cons x xs ihp => rw [List.cons_append, List.getLastD_cons]; exact ihp x
      exact ⟨p ++ [c], by simp [hplen], by
        rw [markovTransitionProd_append_singleton, hlast]; exact mul_pos hp_pos hc2⟩

omit [Fintype A] in
/-- Every `1`-block factor of an irreducible `1`-step Markov shift `(markovSubshift M, μX)` has
strictly positive word measure on `ℒ(Y)` and is topologically irreducible on `ℒ(Y)`. -/
theorem factor_of_markovSubshift_irreducible_fullSupport
    {B : Type*} [TopologicalSpace B] [DiscreteTopology B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [Fintype B]
    {v : B → ℝ} {M : Matrix B B ℝ} (hp : IsMarkovPair v M)
    {μX : Measure (markovSubshift M)} (hμX : IsShiftInvariantMeasure (markovSubshift M) μX)
    (hword : ∀ w : List B, wordMeasure μX w = markovWordFun v M w) (lbl : B → A) :
    let X := markovSubshift M; let Φ : X → (ℤ → A) := fun x ↦ oneBlockCode lbl x.1
    let Y : Subshift A ℤ := X.imageOfMorphism Φ
      ((continuous_oneBlockCode_of_discrete lbl).comp continuous_subtype_val)
      (fun k x ↦ oneBlockCode_shift lbl k x.1)
    let ϕ : X → Y := Set.rangeFactorization Φ
    (∀ w ∈ subshiftLang Y, 0 < wordMeasure (μX.map ϕ) w) ∧
      (∀ u₁ ∈ subshiftLang Y, ∀ u₂ ∈ subshiftLang Y,
        ∃ z : List A, u₁ ++ z ++ u₂ ∈ subshiftLang Y) := by
  classical
  intro X Φ Y ϕ
  have hv_all_pos : ∀ b : B, 0 < v b := fun b ↦ by
    obtain ⟨b₀, hb₀⟩ := hp.probDist.exists_pos
    obtain ⟨t, _, ht⟩ :=
      (Matrix.isIrreducible_iff_exists_pow_pos hp.stochasticMat.nonneg).mp hp.irreducible b₀ b
    have hstat_pow : ∀ m : ℕ, Matrix.vecMul v (M ^ m) = v := fun m ↦ by
      induction m with | zero => simp | succ m ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hp.stationary]
    have hle : v b₀ * (M ^ t) b₀ b ≤ Matrix.vecMul v (M ^ t) b := by
      simp only [Matrix.vecMul, dotProduct]
      exact Finset.single_le_sum (f := fun s ↦ v s * (M ^ t) s b) (fun s _ ↦
        mul_nonneg (hp.probDist.nonneg s) (Matrix.pow_apply_nonneg hp.stochasticMat.nonneg _ _ _))
        (Finset.mem_univ b₀)
    rw [hstat_pow t] at hle; exact lt_of_lt_of_le (mul_pos hb₀ ht) hle
  have hX_word_pos : ∀ c : List B, c ∈ subshiftLang X → 0 < wordMeasure μX c := fun c hc ↦ by
    rw [hword c]; cases c with | nil => simp | cons b c' =>
      obtain ⟨x, hx⟩ := hc
      refine mul_pos (hv_all_pos b) ((markovTransitionProd_pos_iff hp.stochasticMat b c').mpr ?_)
      intro i hi; have hmem := x.2 (i : ℤ)
      rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega, hx (i + 1) (by simp; omega),
        hx i (by simp; omega)] at hmem; exact hmem
  have hϕ_cont : Continuous ϕ := (X.isFactorMap_rangeFactorization Φ
    ((continuous_oneBlockCode_of_discrete lbl).comp continuous_subtype_val)
    (fun k x ↦ oneBlockCode_shift lbl k x.1)).1.1
  constructor
  · intro w hw; obtain ⟨y, hy⟩ := hw; obtain ⟨x, hx_eq⟩ := Subshift.mem_imageOfMorphism_iff.mp y.2
    let u : Fin w.length → B := fun i ↦ x.1 (i.1 : ℤ)
    have hu_map : List.ofFn (fun i : Fin w.length ↦ lbl (u i)) = w := List.ext_getElem (by simp)
      fun i _ hi₂ ↦ by
        have hval : lbl (x.1 (i : ℤ)) = y.1 (i : ℤ) := congrFun hx_eq (i : ℤ)
        simp only [List.getElem_ofFn, u]; rw [hval]; exact hy i hi₂
    rw [wordMeasure_map_oneBlock hμX lbl hϕ_cont (fun _ _ ↦ rfl) w]
    let f : (Fin w.length → B) → ℝ := fun u' ↦
      if List.ofFn (fun i ↦ lbl (u' i)) = w then wordMeasure μX (List.ofFn u') else 0
    have hterm : 0 < f u := by
      dsimp only [f]; simp only [hu_map, ↓reduceIte]
      exact hX_word_pos (List.ofFn u) ⟨x, fun i _ ↦ by simp [u]⟩
    exact lt_of_lt_of_le hterm <| Finset.single_le_sum (f := f) (fun u' _ ↦ by
      dsimp only [f]; split_ifs <;> [exact wordMeasure_nonneg μX _; exact le_rfl])
      (Finset.mem_univ u)
  · intro u₁ hu₁ u₂ hu₂
    cases hu₁_eq : u₁ with
    | nil => exact ⟨[], by simpa using hu₂⟩
    | cons a₁ u₁' =>
      cases hu₂_eq : u₂ with
      | nil => exact ⟨[], by simpa [← hu₁_eq] using hu₁⟩
      | cons a₂ u₂' =>
        subst hu₁_eq; subst hu₂_eq
        obtain ⟨y₁, hy₁⟩ := hu₁; obtain ⟨y₂, hy₂⟩ := hu₂
        obtain ⟨x₁, hx₁⟩ := Subshift.mem_imageOfMorphism_iff.mp y₁.2
        obtain ⟨x₂, hx₂⟩ := Subshift.mem_imageOfMorphism_iff.mp y₂.2
        let L₁ : ℕ := (a₁ :: u₁').length
        let b₁ : B := x₁.1 ((L₁ - 1 : ℕ) : ℤ); let b₂ : B := x₂.1 0
        obtain ⟨t, ht_pos, ht_entry⟩ :=
          (Matrix.isIrreducible_iff_exists_pow_pos hp.stochasticMat.nonneg).mp hp.irreducible b₁ b₂
        obtain ⟨p, _, hp_pos⟩ :=
          exists_positive_transition_chain hp.stochasticMat t ht_pos b₁ b₂ ht_entry
        have hadj := (markovTransitionProd_pos_iff hp.stochasticMat b₁ (p ++ [b₂])).mp hp_pos
        let m : ℕ := p.length
        let x : ℤ → B := fun i ↦ if hi1 : i < (L₁ : ℤ) then x₁.1 i
          else if hi2 : i < (L₁ + m : ℤ) then p[(i - (L₁ : ℤ)).toNat]'(by omega)
          else x₂.1 (i - (L₁ + m : ℤ))
        have hx : x ∈ markovSubshift M := fun i ↦ by
          by_cases h1 : i + 1 < (L₁ : ℤ)
          · simp only [x, show i < (L₁ : ℤ) by omega, h1, ↓reduceDIte]; exact x₁.2 i
          · by_cases h2 : i + 1 = (L₁ : ℤ)
            · have hleft : x i = b₁ := by
                have hL₁_pos : 0 < L₁ := by simp [L₁]
                have hi_eq : i = ((L₁ - 1 : ℕ) : ℤ) := by omega
                simp only [x, show i < (L₁ : ℤ) by omega, ↓reduceDIte]; rw [hi_eq]
              have hright : x (i + 1) = (p ++ [b₂])[0]'(by simp) := by
                simp only [x, h1, ↓reduceDIte]
                by_cases hm0 : m = 0
                · simp only [show ¬ i + 1 < (L₁ + m : ℤ) by omega, ↓reduceDIte,
                    show i + 1 - (L₁ + m : ℤ) = 0 by omega]
                  have hp0 : p = [] := List.length_eq_zero_iff.mp (by dsimp [m] at hm0; exact hm0)
                  simp [hp0, b₂]
                · simp only [show i + 1 < (L₁ + m : ℤ) by omega, ↓reduceDIte,
                    show (i + 1 - (L₁ : ℤ)).toNat = 0 by omega,
                    List.getElem_append_left (Nat.pos_of_ne_zero hm0)]
              rw [hleft, hright]; exact hadj 0 (by simp)
            · by_cases h3 : i + 1 < (L₁ + m : ℤ)
              · let idx := (i - (L₁ : ℤ)).toNat
                have hidx_lt : idx + 1 < p.length := by dsimp [idx, m] at h3 ⊢; omega
                have hleft : x i = (b₁ :: (p ++ [b₂]))[idx + 1]'(by simp; omega) := by
                  rw [List.getElem_cons_succ,
                    List.getElem_append_left (lt_trans (Nat.lt_succ_self _) hidx_lt)]
                  simp only [x, show ¬ i < (L₁ : ℤ) by omega, show i < (L₁ + m : ℤ) by omega,
                    ↓reduceDIte, idx]
                have hright : x (i + 1) = (p ++ [b₂])[idx + 1]'(by simp; omega) := by
                  rw [List.getElem_append_left hidx_lt]
                  simp only [x, h1, h3, ↓reduceDIte]; congr 1; dsimp [idx]; omega
                rw [hleft, hright]; exact hadj (idx + 1) (by simp; omega)
              · by_cases h4 : i + 1 = (L₁ + m : ℤ)
                · have hm0 : m ≠ 0 := by omega
                  have hleft : x i = (b₁ :: (p ++ [b₂]))[p.length]'(by simp) := by
                    rcases Nat.exists_eq_succ_of_ne_zero hm0 with ⟨q, hq⟩
                    have hq' : p.length = q + 1 := hq
                    simp only [hq', List.getElem_cons_succ,
                      List.getElem_append_left (by omega : q < p.length), x,
                      show ¬ i < (L₁ : ℤ) by omega, show i < (L₁ + m : ℤ) by omega, ↓reduceDIte]
                    congr 1; dsimp [m] at *; omega
                  have hright : x (i + 1) = (p ++ [b₂])[p.length]'(by simp) := by
                    rw [List.getElem_append_right (le_refl p.length), List.getElem_singleton]
                    simp only [x, h1, h3, ↓reduceDIte, show i + 1 - (L₁ + m : ℤ) = 0 by omega, b₂]
                  rw [hleft, hright]; exact hadj p.length (by simp)
                · simp only [x, show ¬ i < (L₁ : ℤ) by omega, show ¬ i < (L₁ + m : ℤ) by omega,
                    h1, h3, ↓reduceDIte, show i + 1 - (L₁ + m : ℤ) = i - (L₁ + m : ℤ) + 1 by omega]
                  exact x₂.2 (i - (L₁ + m : ℤ))
        refine ⟨p.map lbl, ϕ ⟨x, hx⟩, fun i hi ↦ ?_⟩
        have hi' : i < ((a₁ :: u₁') ++ p.map lbl ++ (a₂ :: u₂')).length := by simpa using hi
        change lbl (x (i : ℤ)) = ((a₁ :: u₁') ++ p.map lbl ++ (a₂ :: u₂'))[i]'hi'
        have hx₁_i : ∀ z : ℤ, lbl (x₁.1 z) = y₁.1 z := fun z ↦ congrFun hx₁ z
        have hx₂_i : ∀ z : ℤ, lbl (x₂.1 z) = y₂.1 z := fun z ↦ congrFun hx₂ z
        have hL₁p : ((a₁ :: u₁') ++ p.map lbl).length = L₁ + m := by simp [L₁, m]; omega
        dsimp only [x]; split_ifs with hi1 hi2
        · have hi_L : i < L₁ := by omega
          rw [hx₁_i (i : ℤ), hy₁ i hi_L, List.getElem_append_left (by rw [hL₁p]; omega),
            List.getElem_append_left (by simpa [L₁] using hi_L)]
        · have hi_L : L₁ ≤ i := by omega
          have hi2_nat : i < L₁ + m := by omega
          have hidx_to : ((i : ℤ) - (L₁ : ℤ)).toNat = i - L₁ := by omega
          rw [List.getElem_append_left (by rw [hL₁p]; exact hi2_nat),
            List.getElem_append_right (by simpa [L₁] using hi_L)]
          simp only [List.getElem_map, hidx_to, L₁]
        · have hge_pm : ((a₁ :: u₁') ++ p.map lbl).length ≤ i := by rw [hL₁p]; omega
          have hlen_hi : i < L₁ + m + (a₂ :: u₂').length := by
            rw [← hL₁p, ← List.length_append]; exact hi'
          have hlt_u2 : i - (L₁ + m) < (a₂ :: u₂').length := by omega
          rw [show (i : ℤ) - (L₁ + m : ℤ) = ((i - (L₁ + m) : ℕ) : ℤ) by omega,
            hx₂_i ((i - (L₁ + m) : ℕ) : ℤ), hy₂ (i - (L₁ + m)) hlt_u2,
            List.getElem_append_right hge_pm]; simp only [hL₁p]

/-- Unconditional non-degenerate witness for `IsKStepMarkovMeasure` at `k = 2`: the Golden Mean
`1`-step Markov shift `X_GM` (a proper nonempty subshift of `⊤ : Subshift Bool ℤ` with
`[true, true] ∉ subshiftLang X_GM`) carries a shift-invariant probability measure `μ_GM` which is
`1`-step Markov (`IsOneStepMarkovMeasure`) and `2`-step Markov (`IsKStepMarkovMeasure`). -/
theorem goldenMean_isKStepMarkovMeasure_two :
    ∃ (X_GM : Subshift Bool ℤ) (μ_GM : Measure X_GM),
      ⊥ < X_GM ∧ X_GM < ⊤ ∧ [true, true] ∉ subshiftLang X_GM ∧
      IsOneStepMarkovMeasure X_GM μ_GM ∧ IsKStepMarkovMeasure X_GM μ_GM 2 := by
  classical
  let v : Bool → ℝ := fun b ↦ if b then 1 / 3 else 2 / 3
  let M : Matrix Bool Bool ℝ := Matrix.of fun a b ↦ if a then (if b then 0 else 1) else 1 / 2
  have hp : IsMarkovPair v M :=
    { probDist := ⟨fun b ↦ by cases b <;> norm_num [v], by norm_num [Fintype.sum_bool, v]⟩
      stochasticMat := ⟨fun a b ↦ by cases a <;> cases b <;> norm_num [M],
        fun a ↦ by cases a <;> norm_num [Fintype.sum_bool, M]⟩
      stationary := by ext b; cases b <;> simp [Matrix.vecMul, dotProduct, v, M] <;> norm_num
      irreducible := by
        have hM_nn : ∀ a b : Bool, 0 ≤ M a b := fun a b ↦ by cases a <;> cases b <;> norm_num [M]
        rw [Matrix.isIrreducible_iff_exists_pow_pos hM_nn]; intro a b
        cases a with
        | false => exact ⟨1, Nat.one_pos, by cases b <;> norm_num [M]⟩
        | true => cases b with
          | false => exact ⟨1, Nat.one_pos, by norm_num [M]⟩
          | true => exact ⟨2, by omega, by simp [pow_two, Matrix.mul_apply, M]⟩ }
  let X_GM : Subshift Bool ℤ := markovSubshift M
  have hbot : ⊥ < X_GM := bot_lt_iff_ne_bot.mpr <| Subshift.coe_nonempty.mp
    ⟨fun _ ↦ false, fun i ↦ by norm_num [M]⟩
  have hnot_tt : [true, true] ∉ subshiftLang X_GM := by
    rintro ⟨x, hx⟩; have hmem : 0 < M (x.1 0) (x.1 1) := by simpa using x.2 0
    have hx0 : x.1 0 = true := hx 0 (by simp); have hx1 : x.1 1 = true := hx 1 (by simp)
    rw [hx0, hx1] at hmem; norm_num [M] at hmem
  have htop : X_GM < ⊤ := lt_top_iff_ne_top.mpr fun hEq ↦
    hnot_tt ⟨⟨fun _ ↦ true, hEq ▸ Subshift.mem_top _⟩, fun i hi ↦ by
      rcases show i = 0 ∨ i = 1 by simp at hi; omega with rfl | rfl <;> rfl⟩
  obtain ⟨μ_GM, hμ_inv, hμ_word⟩ := exists_markovMeasure hp.toIsMarkovPairUnrestricted X_GM le_rfl
  let hk₂ : 0 < 2 := by omega
  let P : (Fin 2 → Bool) → Prop := fun u ↦ List.ofFn u ∈ subshiftLang X_GM
  let _ : DecidablePred P := Classical.decPred P; let B₂ := {u : Fin 2 → Bool // P u}
  have hnot_tt_block : ∀ u : B₂, ¬ (u.1 0 = true ∧ u.1 1 = true) := by
    rintro u ⟨h0, h1⟩; apply hnot_tt
    have hlist : List.ofFn u.1 = [true, true] := List.ext_getElem (by simp) fun i hi _ ↦ by
      rcases show i = 0 ∨ i = 1 by simp at hi; omega with rfl | rfl <;> simp [h0, h1]
    exact hlist ▸ u.2
  have halt_mem : (fun z : ℤ ↦ decide (z % 2 = 0)) ∈ X_GM := fun i ↦ by
    rcases Int.emod_two_eq_zero_or_one i with h | h <;>
      simp [M, h, show (i + 1) % 2 = if i % 2 = 0 then 1 else 0 by omega]
  let b0 : B₂ := ⟨![false, false], ⟨⟨fun _ ↦ false, fun _ ↦ by norm_num [M]⟩, fun i hi ↦ by
    rcases show i = 0 ∨ i = 1 by simp at hi; omega with rfl | rfl <;> rfl⟩⟩
  let b1 : B₂ := ⟨![false, true], ⟨X_GM.restrictShift 1 ⟨_, halt_mem⟩, fun i hi ↦ by
    rcases show i = 0 ∨ i = 1 by simp at hi; omega with rfl | rfl <;> simp [shift_apply]⟩⟩
  let b2 : B₂ := ⟨![true, false], ⟨⟨_, halt_mem⟩, fun i hi ↦ by
    rcases show i = 0 ∨ i = 1 by simp at hi; omega with rfl | rfl <;> simp⟩⟩
  let e : Fin 3 ≃ B₂ :=
    { toFun := ![b0, b1, b2]
      invFun := fun u ↦ match u.1 0, u.1 1 with
        | false, false => 0 | false, true => 1 | true, false => 2 | true, true => 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun u ↦ Subtype.ext <| funext fun j ↦ by
        have hnt := hnot_tt_block u
        fin_cases j <;> cases h0 : u.1 0 <;> cases h1 : u.1 1 <;> simp_all [b0, b1, b2] }
  let v₂ : B₂ → ℝ := fun u ↦ v (u.1 0) * M (u.1 0) (u.1 1)
  let M₂ : Matrix B₂ B₂ ℝ := Matrix.of fun u₁ u₂ ↦
    if u₁.1 1 = u₂.1 0 then M (u₂.1 0) (u₂.1 1) else 0
  have hv₂_val : ∀ u : B₂, v₂ u = 1 / 3 := fun u ↦ by
    obtain ⟨i, rfl⟩ := e.surjective u; fin_cases i <;> simp [e, b0, b1, b2, v₂, v, M] <;> norm_num
  have hp₂ : IsMarkovPair v₂ M₂ :=
    { probDist := ⟨fun u ↦ by rw [hv₂_val u]; norm_num, by rw [← e.sum_comp]; simp [hv₂_val]⟩
      stochasticMat :=
        ⟨fun u₁ u₂ ↦ by dsimp only [M₂, Matrix.of_apply]; split_ifs <;>
            [exact hp.stochasticMat.nonneg _ _; exact le_rfl],
         fun u₁ ↦ by
           rw [← e.sum_comp]; obtain ⟨i, rfl⟩ := e.surjective u₁
           fin_cases i <;> simp [Fin.sum_univ_three, e, b0, b1, b2, M₂, M] <;> norm_num⟩
      stationary := by
        ext u₂; simp only [Matrix.vecMul, dotProduct]; rw [← e.sum_comp, hv₂_val u₂]
        obtain ⟨i, rfl⟩ := e.surjective u₂
        fin_cases i <;> simp [Fin.sum_univ_three, e, b0, b1, b2, hv₂_val, M₂, M] <;> norm_num
      irreducible := by
        have hM₂_nn : ∀ u₁ u₂ : B₂, 0 ≤ M₂ u₁ u₂ := fun u₁ u₂ ↦ by
          dsimp only [M₂, Matrix.of_apply]; split_ifs <;>
            [exact hp.stochasticMat.nonneg _ _; exact le_rfl]
        have h2_nn (a b : B₂) : 0 ≤ (M₂ * M₂) a b := by
          rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hM₂_nn _ _)
            (hM₂_nn _ _)
        rw [Matrix.isIrreducible_iff_exists_pow_pos hM₂_nn]; intro u₁ u₂
        let m1 : B₂ := if u₁.1 1 then b2 else b0; let m2 : B₂ := if u₂.1 0 then b1 else b0
        have hm1 : 0 < M₂ u₁ m1 := by cases h1 : u₁.1 1 <;> simp [m1, b0, b2, M₂, M, h1]
        have hm12 : 0 < M₂ m1 m2 := by
          cases h1 : u₁.1 1 <;> cases h2 : u₂.1 0 <;> simp [m1, m2, b0, b1, b2, M₂, M, h1, h2]
        have hm2 : 0 < M₂ m2 u₂ := by
          have hnt := hnot_tt_block u₂
          cases h2 : u₂.1 0 <;> cases h3 : u₂.1 1 <;> simp_all [m2, b0, b1, M₂, M]
        have h2s : 0 < (M₂ * M₂) u₁ m2 := by
          rw [Matrix.mul_apply]; exact lt_of_lt_of_le (mul_pos hm1 hm12)
            (Finset.single_le_sum (f := fun j ↦ M₂ u₁ j * M₂ j m2)
              (fun _ _ ↦ mul_nonneg (hM₂_nn _ _) (hM₂_nn _ _)) (Finset.mem_univ m1))
        refine ⟨3, by omega, by
          rw [pow_succ, sq, Matrix.mul_apply]; exact lt_of_lt_of_le (mul_pos h2s hm2)
            (Finset.single_le_sum (f := fun j ↦ (M₂ * M₂) u₁ j * M₂ j u₂)
              (fun _ _ ↦ mul_nonneg (h2_nn _ _) (hM₂_nn _ _)) (Finset.mem_univ m2))⟩ }
  have hν_inv : IsShiftInvariantMeasure (higherBlockSubshift X_GM hk₂)
      (μ_GM.map (higherBlockHomeomorph X_GM hk₂)) :=
    isShiftInvariantMeasure_map hμ_inv (higherBlockHomeomorph X_GM hk₂).continuous
      (fun x ↦ higherBlockHomeomorph_restrictShift X_GM hk₂ 1 x)
  have hXM₂ : markovSubshift M₂ ≤ higherBlockSubshift X_GM hk₂ := fun z hz ↦ by
    have hov : (fun i ↦ (z i).1) ∈ twoSidedHigherBlockOverlapSet 2 := fun n j hj ↦ by
      obtain rfl : j = 0 := by omega
      have hpos := hz n; dsimp only [M₂, Matrix.of_apply] at hpos
      split_ifs at hpos with heq <;> [exact heq; exact absurd hpos (lt_irrefl 0)]
    have hproj : twoSidedHigherBlockProj hk₂ (fun i ↦ (z i).1) ∈ X_GM := fun i ↦ by
      have hp1 := hz i; have hp0 := hz (i - 1); rw [show i - 1 + 1 = i by omega] at hp0
      dsimp only [M₂, Matrix.of_apply] at hp1 hp0
      split_ifs at hp1 with heq <;> [skip; exact absurd hp1 (lt_irrefl 0)]
      split_ifs at hp0 with heq_i <;> [skip; exact absurd hp0 (lt_irrefl 0)]
      change 0 < M ((z i).1 0) ((z (i + 1)).1 0); rw [← heq]; exact hp0
    exact Subshift.mem_twoSidedHigherBlock_iff_overlap_and_proj.mpr ⟨hov, hproj⟩
  have hword₂ : ∀ W : List B₂,
      wordMeasure (μ_GM.map (higherBlockHomeomorph X_GM hk₂)) W = markovWordFun v₂ M₂ W := by
    intro W; cases W with
    | nil => rw [wordMeasure_nil hν_inv, markovWordFun_nil]
    | cons u W' =>
      by_cases hval : ∀ (t : ℕ) (ht : t + 1 < (u :: W').length),
          ((u :: W')[t]'(Nat.lt_of_succ_lt ht)).1 1 = ((u :: W')[t + 1]'ht).1 0
      · let projW : List Bool := u.1 0 :: u.1 1 :: W'.map (fun b ↦ b.1 1)
        have hcyl_eq : (higherBlockHomeomorph X_GM hk₂) ⁻¹'
            subshiftCylinder (higherBlockSubshift X_GM hk₂) (u :: W') =
            subshiftCylinder X_GM projW := by
          ext x; simp only [Set.mem_preimage, mem_subshiftCylinder_iff, mem_fullCylinder_iff]
          refine ⟨fun hx i hi ↦ ?_, fun hx t ht ↦ Subtype.ext <| funext fun j ↦ ?_⟩
          · cases i with
            | zero =>
              have h0 := congrFun (congrArg Subtype.val (hx 0 (by simp))) 0
              simp only [List.getElem_cons_zero] at h0
              simpa [twoSidedHigherBlockMap_apply, projW] using h0
            | succ i' =>
              have hx_i := congrFun (congrArg Subtype.val (hx i' (by
                simp only [projW, List.length_cons, List.length_map] at hi ⊢; omega))) 1
              simp only [coe_higherBlockHomeomorph_apply, twoSidedHigherBlockMap_apply,
                show (i' : ℤ) + ((1 : Fin 2).1 : ℤ) = ((i' + 1 : ℕ) : ℤ) by omega] at hx_i
              rw [hx_i]; cases i' with | zero => rfl | succ j => simp [projW]
          · fin_cases j
            · have h0 : ((u :: W')[t]'ht).1 0 = projW[t]'(by simp [projW]; simp at ht; omega) := by
                cases t with | zero => rfl | succ t' =>
                  rw [← hval t' (by simp at ht ⊢; omega)]
                  cases t' with | zero => rfl | succ s => simp [projW]
              simpa [twoSidedHigherBlockMap_apply, h0] using
                hx t (by simp [projW]; simp at ht; omega)
            · have h1 : ((u :: W')[t]'ht).1 1 =
                  projW[t + 1]'(by simp [projW]; simp at ht; omega) := by
                cases t with | zero => rfl | succ t' => simp [projW]
              simpa [twoSidedHigherBlockMap_apply, h1, add_comm] using
                hx (t + 1) (by simp [projW]; simp at ht; omega)
        have hm := (higherBlockHomeomorph X_GM hk₂).continuous.measurable
        rw [wordMeasure_def, measureReal_def,
          Measure.map_apply hm (measurableSet_subshiftCylinder _ _), hcyl_eq, ← measureReal_def,
          ← wordMeasure_def, hμ_word projW]
        have htr : ∀ (a : B₂) (l : List B₂),
            (∀ (t : ℕ) (ht : t + 1 < (a :: l).length),
              ((a :: l)[t]'(Nat.lt_of_succ_lt ht)).1 1 = ((a :: l)[t + 1]'ht).1 0) →
            markovTransitionProd M (a.1 1) (l.map (fun b ↦ b.1 1)) =
              markovTransitionProd M₂ a l := by
          intro a l; induction l generalizing a with | nil => intro _; simp | cons b l' ih =>
            intro h
            have h0 := h 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
            simp only [List.map_cons, markovTransitionProd_cons,
              ih b (fun t ht ↦ h (t + 1) (by simpa using ht)), M₂, Matrix.of_apply,
              h0, ↓reduceIte]
        simp only [projW, markovWordFun_cons, markovTransitionProd_cons, htr u W' hval, v₂,
          ← mul_assoc]
      · push Not at hval
        have hemp : (higherBlockHomeomorph X_GM hk₂) ⁻¹'
            subshiftCylinder (higherBlockSubshift X_GM hk₂) (u :: W') = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]; intro x hx; obtain ⟨t, ht, hne⟩ := hval; apply hne
          have h1 := congrFun (congrArg Subtype.val (hx t (Nat.lt_of_succ_lt ht))) 1
          have h2 := congrFun (congrArg Subtype.val (hx (t + 1) ht)) 0
          simp only [coe_higherBlockHomeomorph_apply, twoSidedHigherBlockMap_apply,
            Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.zero_mod, CharP.cast_eq_zero, add_zero] at h1 h2
          have hc : (t : ℤ) + ((1 : ℕ) : ℤ) = ((t + 1 : ℕ) : ℤ) := by omega
          rw [hc] at h1; rw [← h1, ← h2]
        have hlhs : wordMeasure (μ_GM.map (higherBlockHomeomorph X_GM hk₂)) (u :: W') = 0 := by
          have hm := (higherBlockHomeomorph X_GM hk₂).continuous.measurable
          rw [wordMeasure_def, measureReal_def,
            Measure.map_apply hm (measurableSet_subshiftCylinder _ _), hemp]; simp
        have htr0 : ∀ (a : B₂) (l : List B₂),
            (∃ (t : ℕ) (ht : t + 1 < (a :: l).length),
              ((a :: l)[t]'(Nat.lt_of_succ_lt ht)).1 1 ≠ ((a :: l)[t + 1]'ht).1 0) →
            markovTransitionProd M₂ a l = 0 := by
          intro a l ⟨t, ht, hne⟩; induction l generalizing a t with
          | nil => simp at ht
          | cons b l' ih =>
            rw [markovTransitionProd_cons]; cases t with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hne; simp [M₂, hne]
            | succ t' => rw [ih b t' (by simpa using ht) (by simpa using hne), mul_zero]
        rw [hlhs, markovWordFun_cons, htr0 u W' hval, mul_zero]
  exact ⟨X_GM, μ_GM, hbot, htop, hnot_tt, ⟨hμ_inv, v, M, hp, le_rfl, hμ_word⟩,
    hk₂, hν_inv, v₂, M₂, hp₂, hXM₂, hword₂⟩

end BernoulliSupportMarkov

end Papers.arxiv_2604_11212
