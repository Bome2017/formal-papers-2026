module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Cira E G Otiniano, Carolyne
   Brito, Enzo Brasil, "Conditional copula representations and extremal bounds for multivariate
   statistical functionals", arXiv:2607.26256, https://arxiv.org/abs/2607.26256. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.CopulaCoupling
public import PaperLib.Probability.Decision.RiskMeasure
public import Papers.arxiv_2607_26256.Defs

import PaperLib.Probability.Copula.Multivariate.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extremal Bounds for Multivariate Copula Functionals and Applications

Formalizes Sections 3 and 4 of `arXiv:2607.26256` (*Conditional copula representations and
extremal bounds for multivariate statistical functionals*) under standard Lean axioms:

* **Iterated FTC** (`Remark \ref{rem-antitonic}`): expresses `iterFinDiff a b g x` as the iterated
  interval integral of the mixed partial derivative and characterizes `IsDeltaAntitonicTop g` by
  its nonnegativity for `C^n` functions.
* **Multivariate comonotone diagonal formula** (`Theorem \ref{main-result-multivariate}`):
  identifies `multivariateCopulaFunctional μ g (MultivariateCopula.frechetUpper n)` with
  `∫ u in (0 : ℝ)..1, g (fun i ↦ (μ i).quantile u)`.
* **Bivariate and multivariate concordance extremal bounds** (`Proposition \ref{antitonic}`,
  `Theorem \ref{main-result-multivariate}`, `Remark \ref{rem-W2}`): proves concordance order
  monotonicity and exact `W₂`/`M₂` attainment for `n = 2`, and the general-`n` comonotone upper
  and lower bounds under `IsAlternatingDeltaAntitonic`.
* **Applications** (`Section 4`): Expected Shortfall tail-indicator identity, best- and worst-case
  dependence bounds for portfolio Expected Shortfall and basket call payoffs, and stochastic
  superiority `ℙ(X < Y)`.

## Main declarations

* `Papers.«arxiv-2607.26256».iterFinDiff_eq_iterCoordInt`,
  `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_iff_iterCoordDeriv_nonneg`
* `Papers.«arxiv-2607.26256».multivariateCopulaFunctional_frechetUpper`
* `Papers.«arxiv-2607.26256».copulaFunctional_mono`,
  `Papers.«arxiv-2607.26256».copulaFunctional_frechetLower_le_and_le_frechetUpper`
* `Papers.«arxiv-2607.26256».multivariateCopulaFunctional_le_frechetUpper`
* `Papers.«arxiv-2607.26256».rvExpectedShortfall_eq_tail_integral`,
  `Papers.«arxiv-2607.26256».expectedShortfall_copulaCoupling_bounds`,
  `Papers.«arxiv-2607.26256».basketCallOption_copulaFunctional_bounds`,
  `Papers.«arxiv-2607.26256».probReal_lt_eq_integral_stochSuperiorityPayoff`

## Source correspondence

* Section 3 (`\label{sect:3}`), Remark `\label{rem-antitonic}` (lines 921–959):
  `iterFinDiff_eq_iterCoordInt`, `isDeltaAntitonicTop_iff_iterCoordDeriv_nonneg`.
* Section 3 (`\label{sect:3}`), Proposition `\label{antitonic}`, Theorem
  `\label{main-result-multivariate}`, Remark `\label{rem-W2}` (lines 993–1170):
  `multivariateCopulaFunctional_frechetUpper`, `copulaFunctional_mono`,
  `copulaFunctional_frechetLower_le_and_le_frechetUpper`,
  `multivariateCopulaFunctional_le_frechetUpper`.
* Section 4 (`\label{sect:4}`, lines 1441–1496): `portfolioTailLoss`,
  `rvExpectedShortfall_eq_tail_integral`, `expectedShortfall_copulaCoupling_bounds`,
  `basketCallOption_copulaFunctional_bounds`, `stochSuperiorityPayoff`,
  `probReal_lt_eq_integral_stochSuperiorityPayoff`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2607_26256

/-! ### 1. Iterated Fundamental Theorem of Calculus (`Remark \ref{rem-antitonic}`) -/

/-- Coordinate partial derivative `∂_i f(x) = d/dt|_{t = x_i} f(x[i ↦ t])`. -/
def coordDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t ↦ f (Function.update x i t)) (x i)

/-- Definitional unfolding of `coordDeriv`. -/
theorem coordDeriv_def {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDeriv i f x = deriv (fun t ↦ f (Function.update x i t)) (x i) := (rfl)

/-- Pointwise evaluation of `coordDeriv`. -/
@[simp, grind =] theorem coordDeriv_apply {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : coordDeriv i f x = deriv (fun t ↦ f (Function.update x i t)) (x i) := (rfl)

/-- Iterated coordinate partial derivative along a list `L` of coordinates. -/
def iterCoordDeriv {n : ℕ} : List (Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], g => g
  | i :: L, g => coordDeriv i (iterCoordDeriv L g)

/-- Empty-list base case for `iterCoordDeriv`. -/
@[simp, grind =] theorem iterCoordDeriv_nil {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    iterCoordDeriv [] g = g := (rfl)

/-- Cons step for `iterCoordDeriv`. -/
@[simp, grind =] theorem iterCoordDeriv_cons {n : ℕ} (i : Fin n) (L : List (Fin n))
    (g : (Fin n → ℝ) → ℝ) : iterCoordDeriv (i :: L) g = coordDeriv i (iterCoordDeriv L g) := (rfl)

/-- Coordinate interval integral `∫_{a}^{b} f(x[i ↦ t]) dt`. -/
def coordInt {n : ℕ} (i : Fin n) (a b : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ t in a..b, f (Function.update x i t)

/-- Definitional unfolding of `coordInt`. -/
theorem coordInt_def {n : ℕ} (i : Fin n) (a b : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordInt i a b f x = ∫ t in a..b, f (Function.update x i t) := (rfl)

/-- Pointwise evaluation of `coordInt`. -/
@[simp, grind =] theorem coordInt_apply {n : ℕ} (i : Fin n) (a b : ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : coordInt i a b f x = ∫ t in a..b, f (Function.update x i t) := (rfl)

/-- Iterated coordinate interval integral along a list `L` of coordinates. -/
def iterCoordInt {n : ℕ} :
    List (Fin n) → (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], _, _, f => f
  | i :: L, a, b, f => iterCoordInt L a b (coordInt i (a i) (b i) f)

/-- Empty-list base case for `iterCoordInt`. -/
@[simp, grind =] theorem iterCoordInt_nil {n : ℕ} (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    iterCoordInt [] a b f = f := (rfl)

/-- Cons step for `iterCoordInt`. -/
@[simp, grind =] theorem iterCoordInt_cons {n : ℕ} (i : Fin n) (L : List (Fin n))
    (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    iterCoordInt (i :: L) a b f = iterCoordInt L a b (coordInt i (a i) (b i) f) := (rfl)

/-- Inductively specified continuity and existence of iterated coordinate partial derivatives
along a list `L`. -/
def HasIterCoordDeriv {n : ℕ} : List (Fin n) → ((Fin n → ℝ) → ℝ) → Prop
  | [], g => Continuous g
  | i :: L, g =>
      HasIterCoordDeriv L g ∧
        (∀ x : Fin n → ℝ, HasDerivAt (fun t ↦ iterCoordDeriv L g (Function.update x i t))
          (iterCoordDeriv (i :: L) g x) (x i)) ∧
        Continuous (iterCoordDeriv (i :: L) g)

/-- Empty-list base case for `HasIterCoordDeriv`. -/
@[simp, grind =] theorem hasIterCoordDeriv_nil {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    HasIterCoordDeriv [] g ↔ Continuous g := Iff.rfl

/-- Cons characterization for `HasIterCoordDeriv`. -/
@[simp, grind =] theorem hasIterCoordDeriv_cons {n : ℕ} (i : Fin n) (L : List (Fin n))
    (g : (Fin n → ℝ) → ℝ) :
    HasIterCoordDeriv (i :: L) g ↔
      HasIterCoordDeriv L g ∧
        (∀ x : Fin n → ℝ, HasDerivAt (fun t ↦ iterCoordDeriv L g (Function.update x i t))
          (iterCoordDeriv (i :: L) g x) (x i)) ∧
        Continuous (iterCoordDeriv (i :: L) g) := Iff.rfl

private lemma HasIterCoordDeriv.continuous_iterCoordDeriv {n : ℕ} {L : List (Fin n)}
    {g : (Fin n → ℝ) → ℝ} (hg : HasIterCoordDeriv L g) : Continuous (iterCoordDeriv L g) := by
  cases L with | nil => exact hg | cons _ _ => exact hg.2.2

private lemma continuous_coordInt {n : ℕ} (i : Fin n) (a b : ℝ) {h : (Fin n → ℝ) → ℝ}
    (hh : Continuous h) : Continuous (coordInt i a b h) := by
  have harg : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ Function.update p.1 i p.2) :=
    continuous_pi fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · simpa using continuous_snd
      · simp only [Function.update_of_ne hji]; exact (continuous_apply j).comp continuous_fst
  have hunc : Continuous (Function.uncurry fun (x : Fin n → ℝ) (t : ℝ) ↦
      h (Function.update x i t)) := hh.comp harg
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc a b

private lemma finDiffCoord_coordInt_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a b : Fin n → ℝ) {h : (Fin n → ℝ) → ℝ} (hh : Continuous h) (x : Fin n → ℝ) :
    finDiffCoord i (a i) (b i) (coordInt j (a j) (b j) h) x =
      coordInt j (a j) (b j) (finDiffCoord i (a i) (b i) h) x := by
  simp only [finDiffCoord_def, coordInt_apply]
  have hint (y : ℝ) : IntervalIntegrable (fun t ↦ h (Function.update (Function.update x i y) j t))
      volume (a j) (b j) :=
    (hh.comp (continuous_const.update j continuous_id)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (hint (b i)) (hint (a i))]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [Function.update_comm hij, Function.update_comm hij]

private lemma finDiffCoord_iterCoordInt_comm {n : ℕ} {i : Fin n} {L : List (Fin n)} (hi : i ∉ L)
    (a b : Fin n → ℝ) {h : (Fin n → ℝ) → ℝ} (hh : Continuous h) (x : Fin n → ℝ) :
    finDiffCoord i (a i) (b i) (iterCoordInt L a b h) x =
      iterCoordInt L a b (finDiffCoord i (a i) (b i) h) x := by
  induction L generalizing h with
  | nil => rfl
  | cons j L ih =>
    simp only [iterCoordInt_cons, ih (fun hm ↦ hi (List.mem_cons.mpr (Or.inr hm)))
      (continuous_coordInt j (a j) (b j) hh)]
    congr 1; ext y
    exact finDiffCoord_coordInt_comm (fun hEq ↦ hi (List.mem_cons.mpr (Or.inl hEq))) a b hh y

private lemma finDiffCoord_eq_coordInt_of_hasDerivAt {n : ℕ} (i : Fin n) (a b : ℝ)
    {h : (Fin n → ℝ) → ℝ}
    (hderiv : ∀ y : Fin n → ℝ, HasDerivAt (fun t ↦ h (Function.update y i t))
      (coordDeriv i h y) (y i))
    (hcont : Continuous (coordDeriv i h)) (x : Fin n → ℝ) :
    finDiffCoord i a b h x = coordInt i a b (coordDeriv i h) x := by
  rw [finDiffCoord_def, coordInt_apply]
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ h (Function.update x i s))
        (coordDeriv i h (Function.update x i t)) t := fun t _ ↦ by
    simpa only [Function.update_idem, Function.update_self] using hderiv (Function.update x i t)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hcont.comp (continuous_const.update i continuous_id)).intervalIntegrable a b)).symm

/-- Iterated Fundamental Theorem of Calculus along a duplicate-free list `L` of coordinates. -/
theorem subsetFinDiff_toFinset_eq_iterCoordInt {n : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    (a b : Fin n → ℝ) {g : (Fin n → ℝ) → ℝ} (hg : HasIterCoordDeriv L g) (x : Fin n → ℝ) :
    subsetFinDiff L.toFinset a b g x = iterCoordInt L a b (iterCoordDeriv L g) x := by
  induction L generalizing x with
  | nil => simp
  | cons i L ih =>
    rw [List.nodup_cons] at hL; rw [hasIterCoordDeriv_cons] at hg
    have hi : i ∉ L.toFinset := by simpa using hL.1
    simp only [List.toFinset_cons, subsetFinDiff_insert hi, iterCoordInt_cons, iterCoordDeriv_cons]
    rw [show subsetFinDiff L.toFinset a b g = iterCoordInt L a b (iterCoordDeriv L g) from
        funext fun y ↦ ih hL.2 hg.1 y,
      finDiffCoord_iterCoordInt_comm hL.1 a b hg.1.continuous_iterCoordDeriv]
    congr 1; ext y; exact finDiffCoord_eq_coordInt_of_hasDerivAt i (a i) (b i) hg.2.1 hg.2.2 y

/-- Iterated Fundamental Theorem of Calculus for the top-order finite difference `iterFinDiff`. -/
theorem iterFinDiff_eq_iterCoordInt {n : ℕ} (a b : Fin n → ℝ) {g : (Fin n → ℝ) → ℝ}
    (hg : HasIterCoordDeriv (List.finRange n) g) (x : Fin n → ℝ) :
    iterFinDiff a b g x =
      iterCoordInt (List.finRange n) a b (iterCoordDeriv (List.finRange n) g) x := by
  rw [iterFinDiff_def, ← List.toFinset_finRange]
  exact subsetFinDiff_toFinset_eq_iterCoordInt (List.finRange n) (List.nodup_finRange n) a b hg x

private lemma contDiff_coordDeriv {n m : ℕ} (i : Fin n) {h : (Fin n → ℝ) → ℝ}
    (hh : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) h) :
    (∀ x : Fin n → ℝ, HasDerivAt (fun t ↦ h (Function.update x i t)) (coordDeriv i h x) (x i)) ∧
      ContDiff ℝ (m : WithTop ℕ∞) (coordDeriv i h) := by
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hupd_diff (x : Fin n → ℝ) : Differentiable ℝ (fun t : ℝ ↦ Function.update x i t) :=
    differentiable_pi.mpr fun j ↦ by
      rcases eq_or_ne j i with rfl | hji <;> simp [Function.update_of_ne, *]
  refine ⟨fun x ↦
    ((hdiff (Function.update x i (x i))).comp (x i) (hupd_diff x (x i))).hasDerivAt, ?_⟩
  have hformula : coordDeriv i h = fun x ↦ fderiv ℝ h x (Pi.single i 1) := by
    ext x
    have hupd_eq : (fun t : ℝ ↦ Function.update x i t) =
        fun t : ℝ ↦ Function.update x i 0 + t • Pi.single i 1 := by
      ext t j; rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
    have hline : HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i 1) (x i) := by
      rw [hupd_eq]
      simpa using ((hasDerivAt_id (x i)).smul_const (Pi.single i (1 : ℝ))).const_add
        (Function.update x i 0)
    have hcomp := (hdiff (Function.update x i (x i))).hasFDerivAt.comp_hasDerivAt (x i) hline
    rw [Function.update_eq_self] at hcomp; exact hcomp.deriv
  rw [hformula]; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv] at hh
  exact hh.2.2.clm_apply contDiff_const

private lemma hasIterCoordDeriv_and_contDiff {n : ℕ} (L : List (Fin n)) {k : ℕ}
    (hk : L.length ≤ k) {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ (k : WithTop ℕ∞) g) :
    HasIterCoordDeriv L g ∧ ContDiff ℝ ((k - L.length : ℕ) : WithTop ℕ∞) (iterCoordDeriv L g) := by
  induction L with
  | nil => exact ⟨hg.continuous, by simpa using hg⟩
  | cons i L ih =>
    simp only [List.length_cons] at hk
    obtain ⟨hiter, hcd⟩ := ih (Nat.le_of_succ_le hk)
    rw [show k - L.length = (k - (L.length + 1)) + 1 by omega] at hcd
    obtain ⟨hderiv, hcd'⟩ := contDiff_coordDeriv i hcd
    exact ⟨⟨hiter, hderiv, hcd'.continuous⟩, hcd'⟩

/-- Every `C^n` function `g : (Fin n → ℝ) → ℝ` satisfies `HasIterCoordDeriv (List.finRange n) g`. -/
theorem hasIterCoordDeriv_of_contDiff {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ (n : WithTop ℕ∞) g) : HasIterCoordDeriv (List.finRange n) g :=
  (hasIterCoordDeriv_and_contDiff (List.finRange n) (by simp) hg).1

private lemma iterCoordInt_nonneg {n : ℕ} (L : List (Fin n)) {a b : Fin n → ℝ}
    (hab : ∀ i ∈ L, a i ≤ b i) {f : (Fin n → ℝ) → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Fin n → ℝ) :
    0 ≤ iterCoordInt L a b f x := by
  induction L generalizing f x with
  | nil => exact hf x
  | cons i L ih =>
    exact ih (fun j hj ↦ hab j (List.mem_cons_of_mem i hj))
      (fun y ↦ intervalIntegral.integral_nonneg (hab i (List.mem_cons_self ..)) fun _ _ ↦ hf _) x

private lemma iterCoordInt_neg_of_le_neg {n : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    {a b : Fin n → ℝ} (hab : ∀ i ∈ L, a i < b i) {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ y : Fin n → ℝ, (∀ i ∈ L, y i ∈ Set.Icc (a i) (b i)) → f y ≤ -ε)
    {x : Fin n → ℝ} (hx : ∀ i ∈ L, x i ∈ Set.Icc (a i) (b i)) :
    iterCoordInt L a b f x < 0 := by
  induction L generalizing f ε x with
  | nil => simp only [iterCoordInt_nil]; linarith [hbound x (fun _ h ↦ by simp at h)]
  | cons i L ih =>
    rw [List.nodup_cons] at hL; have hai : a i < b i := hab i (List.mem_cons_self ..)
    refine ih hL.2 (fun j hj ↦ hab j (List.mem_cons_of_mem i hj))
      (continuous_coordInt i (a i) (b i) hf) (mul_pos hε (sub_pos.mpr hai)) (fun y hy ↦ ?_)
      (fun j hj ↦ hx j (List.mem_cons_of_mem i hj))
    have hle : coordInt i (a i) (b i) f y ≤ ∫ _ in a i..b i, (-ε) :=
      intervalIntegral.integral_mono_on hai.le
        ((hf.comp (continuous_const.update i continuous_id)).intervalIntegrable (a i) (b i))
        intervalIntegrable_const fun t ht ↦ hbound (Function.update y i t) fun j hj ↦ by
          rcases List.mem_cons.mp hj with rfl | hjL
          · simpa using ht
          · have hji : j ≠ i := fun hEq ↦ hL.1 (hEq ▸ hjL); simpa [hji] using hy j hjL
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith

/-- If the mixed partial derivative is nonnegative everywhere, then `IsDeltaAntitonicTop g`. -/
theorem isDeltaAntitonicTop_of_iterCoordDeriv_nonneg {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : HasIterCoordDeriv (List.finRange n) g)
    (hnonneg : ∀ x : Fin n → ℝ, 0 ≤ iterCoordDeriv (List.finRange n) g x) :
    IsDeltaAntitonicTop g := by
  rw [isDeltaAntitonicTop_def]; intro a b hab x; rw [iterFinDiff_eq_iterCoordInt a b hg x]
  exact iterCoordInt_nonneg (List.finRange n) (fun i _ ↦ (hab i).le) hnonneg x

/-- Conversely, if `IsDeltaAntitonicTop g` holds and the mixed partial derivative is continuous,
then the mixed partial derivative is nonnegative everywhere. -/
theorem iterCoordDeriv_nonneg_of_isDeltaAntitonicTop {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : HasIterCoordDeriv (List.finRange n) g)
    (hcont : Continuous (iterCoordDeriv (List.finRange n) g))
    (hant : IsDeltaAntitonicTop g) (x : Fin n → ℝ) :
    0 ≤ iterCoordDeriv (List.finRange n) g x := by
  by_contra hlt; push Not at hlt; set D := iterCoordDeriv (List.finRange n) g
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) x
    (show D x < D x / 2 by linarith)
  let a : Fin n → ℝ := fun i ↦ x i - δ / 2; let b : Fin n → ℝ := fun i ↦ x i + δ / 2
  have hab : ∀ i : Fin n, a i < b i := fun i ↦ by dsimp [a, b]; linarith
  have hneg : iterFinDiff a b g x < 0 := by
    rw [iterFinDiff_eq_iterCoordInt a b hg x]
    refine iterCoordInt_neg_of_le_neg (List.finRange n) (List.nodup_finRange n)
      (fun i _ ↦ hab i) hcont (ε := -(D x) / 2) (by linarith) (fun y hy ↦ ?_)
      (fun i _ ↦ ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩)
    have hDy : D y < D x / 2 := hball ((dist_pi_lt_iff hδpos).mpr fun i ↦ by
      have hi := hy i (List.mem_finRange i); simp only [Set.mem_Icc] at hi; dsimp [a, b] at hi
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    linarith
  exact not_lt_of_ge ((isDeltaAntitonicTop_def g).mp hant hab x) hneg

/-- Remark `\label{rem-antitonic}`: characterization of `IsDeltaAntitonicTop g` via nonnegativity
of the mixed partial derivative. -/
theorem isDeltaAntitonicTop_iff_iterCoordDeriv_nonneg {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : HasIterCoordDeriv (List.finRange n) g)
    (hcont : Continuous (iterCoordDeriv (List.finRange n) g)) :
    IsDeltaAntitonicTop g ↔ ∀ x : Fin n → ℝ, 0 ≤ iterCoordDeriv (List.finRange n) g x :=
  ⟨iterCoordDeriv_nonneg_of_isDeltaAntitonicTop hg hcont,
    isDeltaAntitonicTop_of_iterCoordDeriv_nonneg hg⟩

/-! ### 2. Comonotone Diagonal Formula and Bivariate Extremal Bounds -/

/-- Multivariate comonotone diagonal formula (`Theorem \ref{main-result-multivariate}`):
for every `n ≥ 1` (`[NeZero n]`), `multivariateCopulaFunctional μ g` evaluated at
`MultivariateCopula.frechetUpper n` equals `∫ u in (0 : ℝ)..1, g (fun i ↦ (μ i).quantile u)`. -/
theorem multivariateCopulaFunctional_frechetUpper {n : ℕ} [NeZero n]
    (μ : Fin n → Measure ℝ) {g : (Fin n → ℝ) → ℝ}
    (hg : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ g (fun i ↦ (μ i).quantile (x i)))
      (MultivariateCopula.frechetUpper n).measure) :
    multivariateCopulaFunctional μ g (MultivariateCopula.frechetUpper n) =
      ∫ u in (0 : ℝ)..1, g (fun i ↦ (μ i).quantile u) := by
  have hdiag : Measurable (fun (t : ℝ) (_ : Fin n) ↦ t) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  rw [MultivariateCopula.measure_frechetUpper] at hg
  rw [multivariateCopulaFunctional_def, MultivariateCopula.measure_frechetUpper,
    integral_map hdiag.aemeasurable hg, integral_unitUniformMeasure]

/-- Bivariate comonotone diagonal attainment (`Remark \ref{rem-W2}`):
`copulaFunctional μ ν g Copula.frechetUpper = ∫ u in (0 : ℝ)..1, g (μ.quantile u, ν.quantile u)`. -/
theorem copulaFunctional_frechetUpper (μ ν : Measure ℝ) {g : ℝ × ℝ → ℝ}
    (hg : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g (μ.quantile p.1, ν.quantile p.2))
      Copula.frechetUpper.measure) :
    copulaFunctional μ ν g Copula.frechetUpper =
      ∫ u in (0 : ℝ)..1, g (μ.quantile u, ν.quantile u) := by
  have hdiag : Measurable (fun u : ℝ ↦ (u, u)) := measurable_id.prodMk measurable_id
  rw [Copula.measure_frechetUpper] at hg
  rw [copulaFunctional_def, Copula.measure_frechetUpper,
    integral_map hdiag.aemeasurable hg, integral_unitUniformMeasure]

/-- Bivariate countermonotonic anti-diagonal attainment (`Remark \ref{rem-W2}`):
`copulaFunctional μ ν g Copula.frechetLower` equals
`∫ u in (0 : ℝ)..1, g (μ.quantile u, ν.quantile (1 - u))`. -/
theorem copulaFunctional_frechetLower (μ ν : Measure ℝ) {g : ℝ × ℝ → ℝ}
    (hg : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g (μ.quantile p.1, ν.quantile p.2))
      Copula.frechetLower.measure) :
    copulaFunctional μ ν g Copula.frechetLower =
      ∫ u in (0 : ℝ)..1, g (μ.quantile u, ν.quantile (1 - u)) := by
  have hanti : Measurable (fun u : ℝ ↦ (u, 1 - u)) :=
    measurable_id.prodMk (measurable_const.sub measurable_id)
  rw [Copula.measure_frechetLower] at hg
  rw [copulaFunctional_def, Copula.measure_frechetLower,
    integral_map hanti.aemeasurable hg, integral_unitUniformMeasure]

private lemma copula_frechetLower_le (C : Copula) : Copula.frechetLower ≤ C := fun u v ↦
  (Copula.frechetLower_apply u v).trans_le (Copula.frechetLower_le C u v)

private lemma copula_le_frechetUpper (C : Copula) : C ≤ Copula.frechetUpper := fun u v ↦
  (Copula.le_frechetUpper C u v).trans_eq (Copula.frechetUpper_apply u v).symm

/-- Bivariate concordance order monotonicity (`Proposition \ref{antitonic}`, bounded form). -/
theorem copulaFunctional_mono_of_bounded {C₁ C₂ : Copula} (hC : C₁ ≤ C₂)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : ℝ × ℝ → ℝ} (hgc : Continuous g)
    (hgant : IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ g (x 0, x 1)))
    (hbound : ∃ B : ℝ, ∀ z : ℝ × ℝ, |g z| ≤ B) :
    copulaFunctional μ ν g C₁ ≤ copulaFunctional μ ν g C₂ := by
  rw [copulaFunctional_def, copulaFunctional_def,
    ← integral_copulaCoupling C₁ μ ν hgc.aestronglyMeasurable,
    ← integral_copulaCoupling C₂ μ ν hgc.aestronglyMeasurable]
  exact integral_copulaCoupling_mono_of_bounded hC (by fun_prop)
    ((isDeltaAntitonicTop_two_iff_isSupermodular2D _).mp hgant)
    ⟨hbound.choose, fun x y ↦ hbound.choose_spec (x, y)⟩

/-- Bivariate concordance order monotonicity (`Proposition \ref{antitonic}`). -/
theorem copulaFunctional_mono {C₁ C₂ : Copula} (hC : C₁ ≤ C₂)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : ℝ × ℝ → ℝ} (hgc : Continuous g)
    (hgant : IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ g (x 0, x 1)))
    (hg₁ : Integrable g (copulaCoupling C₁ μ ν))
    (hg₂ : Integrable g (copulaCoupling C₂ μ ν))
    (hslice : ∃ x₀ y₀ : ℝ,
      Integrable (fun x ↦ g (x, y₀)) μ ∧ Integrable (fun y ↦ g (x₀, y)) ν) :
    copulaFunctional μ ν g C₁ ≤ copulaFunctional μ ν g C₂ := by
  rw [copulaFunctional_def, copulaFunctional_def,
    ← integral_copulaCoupling C₁ μ ν hgc.aestronglyMeasurable,
    ← integral_copulaCoupling C₂ μ ν hgc.aestronglyMeasurable]
  exact integral_copulaCoupling_mono hC (by fun_prop)
    ((isDeltaAntitonicTop_two_iff_isSupermodular2D _).mp hgant) hg₁ hg₂ hslice

/-- Bivariate Fréchet–Hoeffding extremal bounds with exact attainment at `W₂` and `M₂`
(`Theorem \ref{main-result-multivariate}` and `Remark \ref{rem-W2}`, bounded form). -/
theorem copulaFunctional_frechetLower_le_and_le_frechetUpper_of_bounded
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : ℝ × ℝ → ℝ} (hgc : Continuous g)
    (hgant : IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ g (x 0, x 1)))
    (hbound : ∃ B : ℝ, ∀ z : ℝ × ℝ, |g z| ≤ B) (C : Copula) :
    (∫ u in (0 : ℝ)..1, g (μ.quantile u, ν.quantile (1 - u))) =
        copulaFunctional μ ν g Copula.frechetLower ∧
      copulaFunctional μ ν g Copula.frechetLower ≤ copulaFunctional μ ν g C ∧
      copulaFunctional μ ν g C ≤ copulaFunctional μ ν g Copula.frechetUpper ∧
      copulaFunctional μ ν g Copula.frechetUpper =
        ∫ u in (0 : ℝ)..1, g (μ.quantile u, ν.quantile u) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) := by fun_prop
  exact ⟨(copulaFunctional_frechetLower μ ν (hgc.measurable.comp hmeas).aestronglyMeasurable).symm,
    copulaFunctional_mono_of_bounded (copula_frechetLower_le C) hgc hgant hbound,
    copulaFunctional_mono_of_bounded (copula_le_frechetUpper C) hgc hgant hbound,
    copulaFunctional_frechetUpper μ ν (hgc.measurable.comp hmeas).aestronglyMeasurable⟩

/-- Bivariate Fréchet–Hoeffding extremal bounds with exact attainment at `W₂` and `M₂`
(`Theorem \ref{main-result-multivariate}` and `Remark \ref{rem-W2}`). -/
theorem copulaFunctional_frechetLower_le_and_le_frechetUpper
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : ℝ × ℝ → ℝ} (hgc : Continuous g)
    (hgant : IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ g (x 0, x 1)))
    (C : Copula)
    (hgW : Integrable g (copulaCoupling Copula.frechetLower μ ν))
    (hgC : Integrable g (copulaCoupling C μ ν))
    (hgM : Integrable g (copulaCoupling Copula.frechetUpper μ ν))
    (hslice : ∃ x₀ y₀ : ℝ,
      Integrable (fun x ↦ g (x, y₀)) μ ∧ Integrable (fun y ↦ g (x₀, y)) ν) :
    (∫ u in (0 : ℝ)..1, g (μ.quantile u, ν.quantile (1 - u))) =
        copulaFunctional μ ν g Copula.frechetLower ∧
      copulaFunctional μ ν g Copula.frechetLower ≤ copulaFunctional μ ν g C ∧
      copulaFunctional μ ν g C ≤ copulaFunctional μ ν g Copula.frechetUpper ∧
      copulaFunctional μ ν g Copula.frechetUpper =
        ∫ u in (0 : ℝ)..1, g (μ.quantile u, ν.quantile u) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) := by fun_prop
  exact ⟨(copulaFunctional_frechetLower μ ν (hgc.measurable.comp hmeas).aestronglyMeasurable).symm,
    copulaFunctional_mono (copula_frechetLower_le C) hgc hgant hgW hgC hslice,
    copulaFunctional_mono (copula_le_frechetUpper C) hgc hgant hgC hgM hslice,
    copulaFunctional_frechetUpper μ ν (hgc.measurable.comp hmeas).aestronglyMeasurable⟩

/-- Symmetric bivariate Fréchet–Hoeffding bounds when `-g` is `Δ`-antitonic
(`Remark \ref{rem-W2}`): `M₂` attains the lower bound and `W₂` attains the upper bound. -/
theorem copulaFunctional_frechetUpper_le_and_le_frechetLower_of_neg
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : ℝ × ℝ → ℝ} (hgc : Continuous g)
    (hgant : IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ -g (x 0, x 1)))
    (C : Copula)
    (hgW : Integrable g (copulaCoupling Copula.frechetLower μ ν))
    (hgC : Integrable g (copulaCoupling C μ ν))
    (hgM : Integrable g (copulaCoupling Copula.frechetUpper μ ν))
    (hslice : ∃ x₀ y₀ : ℝ,
      Integrable (fun x ↦ g (x, y₀)) μ ∧ Integrable (fun y ↦ g (x₀, y)) ν) :
    (∫ u in (0 : ℝ)..1, g (μ.quantile u, ν.quantile u)) =
        copulaFunctional μ ν g Copula.frechetUpper ∧
      copulaFunctional μ ν g Copula.frechetUpper ≤ copulaFunctional μ ν g C ∧
      copulaFunctional μ ν g C ≤ copulaFunctional μ ν g Copula.frechetLower ∧
      copulaFunctional μ ν g Copula.frechetLower =
        ∫ u in (0 : ℝ)..1, g (μ.quantile u, ν.quantile (1 - u)) := by
  obtain ⟨x₀, y₀, hx₀, hy₀⟩ := hslice
  have hneg := copulaFunctional_frechetLower_le_and_le_frechetUpper (g := fun z ↦ -g z)
    hgc.neg hgant C hgW.neg hgC.neg hgM.neg ⟨x₀, y₀, hx₀.neg, hy₀.neg⟩
  have hneg_eq (D : Copula) : copulaFunctional μ ν (fun z ↦ -g z) D =
      -copulaFunctional μ ν g D := by simp only [copulaFunctional_def, integral_neg]
  simp only [hneg_eq, intervalIntegral.integral_neg] at hneg
  exact ⟨by linarith [hneg.1], by linarith [hneg.2.1], by linarith [hneg.2.2.1],
    by linarith [hneg.2.2.2]⟩

/-- Bridge identifying `multivariateCopulaFunctional` in dimension `2` with `copulaFunctional`
via `MultivariateCopula.equivBivariate`. -/
theorem multivariateCopulaFunctional_two_eq (μ : Fin 2 → Measure ℝ) {g : (Fin 2 → ℝ) → ℝ}
    (hg : Continuous g) (C : MultivariateCopula 2) :
    multivariateCopulaFunctional μ g C =
      copulaFunctional (μ 0) (μ 1) (fun p ↦ g ![p.1, p.2])
        (MultivariateCopula.equivBivariate C) := by
  have hmeas_proj : Measurable (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hprob : IsProbabilityMeasure (C.measure.map (fun x : Fin 2 → ℝ ↦ (x 0, x 1))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_proj.aemeasurable).mpr inferInstance
  have hmeasure_eq : (MultivariateCopula.equivBivariate C).measure =
      C.measure.map (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) := by
    symm; rw [Copula.eq_measure_iff_jointCdf]; intro x y
    rw [jointCdf_def, map_measureReal_apply hmeas_proj (measurableSet_Iic.prod measurableSet_Iic)]
    have hpre : (fun z : Fin 2 → ℝ ↦ (z 0, z 1)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) =
        Set.Iic ![x, y] := by
      ext z; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Pi.le_def]
      exact ⟨fun ⟨hx, hy⟩ i ↦ by fin_cases i <;> simp [hx, hy],
        fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩⟩
    rw [hpre, C.measureReal_Iic, Copula.cdf_def, MultivariateCopula.equivBivariate_apply]
    congr 1; ext i; fin_cases i <;> simp
  have hmeas_int : Measurable (fun p : ℝ × ℝ ↦ g ![((μ 0).quantile p.1), ((μ 1).quantile p.2)]) :=
    hg.measurable.comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact (μ 0).measurable_quantile.comp measurable_fst
      · exact (μ 1).measurable_quantile.comp measurable_snd)
  rw [multivariateCopulaFunctional_def, copulaFunctional_def, hmeasure_eq,
    integral_map hmeas_proj.aemeasurable hmeas_int.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; congr 1; ext i; fin_cases i <;> simp

/-! ### 3. General-`n` Multivariate Comonotone Extremal Bounds (`Proposition \ref{antitonic}` and
`Theorem \ref{main-result-multivariate}`) -/

private def gPt (m : ℕ) (r : Fin (m + 2)) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((r : ℝ) / ((m : ℝ) + 1))
private lemma coe_gPt (m : ℕ) (r : Fin (m + 2)) : (gPt m r : ℝ) = (r : ℝ) / ((m : ℝ) + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg (Nat.cast_nonneg _) hm.le,
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ r.isLt) hm.le⟩)
private lemma gPt_zero (m : ℕ) : gPt m 0 = 0 := by ext; simp [coe_gPt]
private lemma gPt_last (m : ℕ) : gPt m (Fin.last (m + 1)) = 1 := by
  ext; rw [coe_gPt]; simp [div_self (by positivity : ((m : ℝ) + 1) ≠ 0)]
private def gLo {d : ℕ} (m : ℕ) (k : Fin d → Fin (m + 1)) : Fin d → unitInterval :=
  fun i ↦ gPt m (k i).castSucc
private def gHi {d : ℕ} (m : ℕ) (k : Fin d → Fin (m + 1)) : Fin d → unitInterval :=
  fun i ↦ gPt m (k i).succ
private def gHiR {d : ℕ} (m : ℕ) (k : Fin d → Fin (m + 1)) : Fin d → ℝ := fun i ↦ (gHi m k i : ℝ)
private lemma gLo_le_gHi {d : ℕ} (m : ℕ) (k : Fin d → Fin (m + 1)) : gLo m k ≤ gHi m k := by
  intro i; rw [← Subtype.coe_le_coe, gLo, gHi, coe_gPt, coe_gPt]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
private def boxDiffF {d m : ℕ} :
    List (Fin d) → ((Fin d → Fin (m + 2)) → ℝ) → (Fin d → Fin (m + 1)) →
      (Fin d → Fin (m + 2)) → ℝ
  | [], F, _, s => F s
  | i :: L, F, k, s =>
      boxDiffF L F k (Function.update s i (k i).succ) -
        boxDiffF L F k (Function.update s i (k i).castSucc)

private lemma boxDiffF_eq_sum {d m : ℕ} (L : List (Fin d)) (hL : L.Nodup)
    (F : (Fin d → Fin (m + 2)) → ℝ) (k : Fin d → Fin (m + 1)) (s : Fin d → Fin (m + 2)) :
    boxDiffF L F k s =
      ∑ S ∈ L.toFinset.powerset, (-1 : ℝ) ^ S.card *
        F (fun j ↦ if j ∈ S then (k j).castSucc
          else if j ∈ L.toFinset then (k j).succ else s j) := by
  induction L generalizing s with
  | nil => simp [boxDiffF]
  | cons i L ih =>
    rw [List.nodup_cons] at hL; have hi : i ∉ L.toFinset := by simpa using hL.1
    simp only [boxDiffF, List.toFinset_cons]
    rw [ih hL.2, ih hL.2, Finset.powerset_insert, Finset.sum_union]
    · have h1 :
          ∑ S ∈ L.toFinset.powerset, (-1 : ℝ) ^ S.card *
            F (fun j ↦ if j ∈ S then (k j).castSucc else
              if j ∈ insert i L.toFinset then (k j).succ else s j) =
          ∑ S ∈ L.toFinset.powerset, (-1 : ℝ) ^ S.card *
            F (fun j ↦ if j ∈ S then (k j).castSucc else
              if j ∈ L.toFinset then (k j).succ else Function.update s i (k i).succ j) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_; congr 2; ext j
        by_cases hj : j = i
        · subst hj; simp [show j ∉ S from fun hm ↦ hi (Finset.mem_powerset.mp hS hm), hi]
        · simp [hj]
      have h2 :
          ∑ S ∈ L.toFinset.powerset.image (insert i), (-1 : ℝ) ^ S.card *
            F (fun j ↦ if j ∈ S then (k j).castSucc else
              if j ∈ insert i L.toFinset then (k j).succ else s j) =
          -∑ S ∈ L.toFinset.powerset, (-1 : ℝ) ^ S.card *
            F (fun j ↦ if j ∈ S then (k j).castSucc else
              if j ∈ L.toFinset then (k j).succ else Function.update s i (k i).castSucc j) := by
        rw [Finset.sum_image, ← Finset.sum_neg_distrib]
        · refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [Finset.card_insert_of_notMem (fun hm ↦ hi (Finset.mem_powerset.mp hS hm)),
            pow_succ', neg_one_mul, neg_mul]
          congr 3; ext j; rcases eq_or_ne j i with rfl | hj <;> simp [*]
        · intro S₁ hS₁ S₂ hS₂ hEq
          simpa [Finset.erase_insert (fun hm ↦ hi (Finset.mem_powerset.mp hS₁ hm)),
            Finset.erase_insert (fun hm ↦ hi (Finset.mem_powerset.mp hS₂ hm))] using
            congrArg (fun T ↦ T.erase i) hEq
      rw [h1, h2]; ring
    · exact Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
        rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
        exact hi (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self i T))

private lemma boxDiffF_finRange_eq_hyperrectVol {d : ℕ} (C : MultivariateCopula d) (m : ℕ)
    (k : Fin d → Fin (m + 1)) :
    boxDiffF (List.finRange d) (fun s ↦ C (fun i ↦ gPt m (s i))) k 0 =
      hyperrectVol C (gLo m k) (gHi m k) := by
  rw [boxDiffF_eq_sum _ (List.nodup_finRange d), List.toFinset_finRange, hyperrectVol_def (↑C)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_; congr 2; ext i
  by_cases hi : i ∈ S <;> simp [hi, gLo, gHi, boxVertex_apply]

private lemma sum_fin_succ_sub_mul {m : ℕ} (a : Fin (m + 2) → ℝ) (ha0 : a 0 = 0)
    (b : Fin (m + 1) → ℝ) :
    ∑ r : Fin (m + 1), (a r.succ - a r.castSucc) * b r =
      a (Fin.last (m + 1)) * b (Fin.last m) +
        ∑ j : Fin m, a j.castSucc.succ * (b j.castSucc - b j.succ) := by
  simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last, ha0, zero_mul, zero_add]
  rw [add_sub_right_comm, add_comm _ (a (Fin.last m.succ) * _), ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private def aGrid {d : ℕ} (m : ℕ) (j : Fin d → Fin m) : Fin d → ℝ :=
  fun i ↦ ((j i : ℝ) + 1) / ((m : ℝ) + 1)
private def bGrid {d : ℕ} (m : ℕ) (j : Fin d → Fin m) : Fin d → ℝ :=
  fun i ↦ ((j i : ℝ) + 2) / ((m : ℝ) + 1)
private lemma aGrid_lt_bGrid {d : ℕ} (m : ℕ) (j : Fin d → Fin m) (i : Fin d) :
    aGrid m j i < bGrid m j i := by
  dsimp [aGrid, bGrid]; exact div_lt_div_of_pos_right (by linarith) (by positivity)
private def gridIdx {d m : ℕ} (I : Finset (Fin d)) (j : Fin d → Fin m) : Fin d → Fin (m + 2) :=
  fun i ↦ if i ∈ I then (j i).castSucc.succ else Fin.last (m + 1)
private def rightPt {d m : ℕ} (I : Finset (Fin d)) (j : Fin d → Fin m)
    (k₀ : Fin d → Fin (m + 1)) : Fin d → Fin (m + 1) :=
  fun i ↦ if i ∈ I then (j i).succ else k₀ i
private def gridAltTerm {d : ℕ} (m : ℕ) (I : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → Fin m) (k₀ : Fin d → Fin (m + 1)) : ℝ :=
  (-1 : ℝ) ^ I.card * subsetFinDiff I (aGrid m j) (bGrid m j) f (gHiR m (rightPt I j k₀))

private lemma gridAltTerm_insert {d : ℕ} (m : ℕ) {I : Finset (Fin d)} {i : Fin d} (hi : i ∉ I)
    (f : (Fin d → ℝ) → ℝ) (j : Fin d → Fin m) (k₀ : Fin d → Fin (m + 1)) (ji : Fin m) :
    gridAltTerm m I f j (Function.update k₀ i ji.castSucc) -
        gridAltTerm m I f j (Function.update k₀ i ji.succ) =
      gridAltTerm m (insert i I) f (Function.update j i ji) k₀ := by
  simp only [gridAltTerm, subsetFinDiff_insert hi, finDiffCoord_def,
    Finset.card_insert_of_notMem hi, pow_succ']
  have hsub_eq :
      subsetFinDiff I (aGrid m (Function.update j i ji)) (bGrid m (Function.update j i ji)) f =
        subsetFinDiff I (aGrid m j) (bGrid m j) f := by
    ext x; simp only [subsetFinDiff_def]; refine Finset.sum_congr rfl fun S hS ↦ ?_; congr 2; ext r
    by_cases hrI : r ∈ I
    · have hri : r ≠ i := fun hEq ↦ hi (hEq ▸ hrI)
      by_cases hrS : r ∈ S <;> simp [subsetBoxPoint_def, hrS, hrI, aGrid, bGrid, hri]
    · simp [subsetBoxPoint_def, show r ∉ S from fun hm ↦ hrI (Finset.mem_powerset.mp hS hm), hrI]
  rw [hsub_eq,
    show Function.update (gHiR m (rightPt (insert i I) (Function.update j i ji) k₀)) i
        (bGrid m (Function.update j i ji) i) =
      gHiR m (rightPt I j (Function.update k₀ i ji.succ)) by
      ext r; rcases eq_or_ne r i with rfl | hr <;> simp [gHiR, rightPt, bGrid, gHi, coe_gPt, *]
      ring,
    show Function.update (gHiR m (rightPt (insert i I) (Function.update j i ji) k₀)) i
        (aGrid m (Function.update j i ji) i) =
      gHiR m (rightPt I j (Function.update k₀ i ji.castSucc)) by
      ext r; rcases eq_or_ne r i with rfl | hr <;> simp [gHiR, rightPt, aGrid, gHi, coe_gPt, *]]
  ring

private abbrev zeroOutside {d m : ℕ} [NeZero m] (I : Finset (Fin d)) : Finset (Fin d → Fin m) :=
  Finset.univ.filter fun j ↦ ∀ r ∉ I, j r = 0

private lemma abel_grid_list {d m : ℕ} [NeZero m] (L : List (Fin d)) (hL : L.Nodup)
    (F : (Fin d → Fin (m + 2)) → ℝ) (hF0 : ∀ s, (∃ i ∈ L, s i = 0) → F s = 0)
    (f : (Fin d → ℝ) → ℝ) (k₀ : Fin d → Fin (m + 1)) (hk₀ : ∀ i ∈ L, k₀ i = Fin.last m)
    (s₀ : Fin d → Fin (m + 2)) (hs₀ : ∀ i ∉ L, s₀ i = Fin.last (m + 1)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin d → Fin (m + 1) ↦ ∀ r ∉ L, k r = k₀ r),
        boxDiffF L F k s₀ * f (gHiR m k) =
      ∑ I ∈ L.toFinset.powerset,
        ∑ j ∈ zeroOutside I, F (gridIdx I j) * gridAltTerm m I f j k₀ := by
  induction L generalizing F k₀ s₀ with
  | nil =>
    have hk_filt : Finset.univ.filter (fun k : Fin d → Fin (m + 1) ↦
        ∀ r ∉ ([] : List (Fin d)), k r = k₀ r) = {k₀} := by ext k; simp [funext_iff]
    have hj_filt : zeroOutside (∅ : Finset (Fin d)) = {(0 : Fin d → Fin m)} := by
      ext j; simp [funext_iff]
    have hs_eq : s₀ = gridIdx ∅ (0 : Fin d → Fin m) := by ext i; simp [gridIdx, hs₀ i (by simp)]
    have hrp : rightPt ∅ (0 : Fin d → Fin m) k₀ = k₀ := by ext i; simp [rightPt]
    rw [hk_filt]; simp [List.toFinset_nil, Finset.powerset_empty, hj_filt, boxDiffF, hs_eq,
      gridAltTerm, hrp]
  | cons i L ih =>
    rw [List.nodup_cons] at hL; have hi : i ∉ L.toFinset := by simpa using hL.1
    let K_L (r : Fin (m + 1)) : Finset (Fin d → Fin (m + 1)) :=
      Finset.univ.filter (fun k ↦ ∀ u ∉ L, k u = Function.update k₀ i r u)
    have hdisj : ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint
        K_L := fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun k hk1 hk2 ↦ hne <| by
      have h1 := (Finset.mem_filter.mp hk1).2 i hL.1
      have h2 := (Finset.mem_filter.mp hk2).2 i hL.1
      simp only [Function.update_self] at h1 h2; exact h1.symm.trans h2
    have hbi : (Finset.univ : Finset (Fin (m + 1))).biUnion K_L =
        Finset.univ.filter (fun k : Fin d → Fin (m + 1) ↦ ∀ u ∉ (i :: L), k u = k₀ u) := by
      ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        List.mem_cons, not_or, K_L]
      exact ⟨fun ⟨r, hk⟩ u ⟨hui, huL⟩ ↦ by simpa [hui] using hk u huL,
        fun hk ↦ ⟨k i, fun u huL ↦ by rcases eq_or_ne u i with rfl | hui <;> simp [*]⟩⟩
    have hinner (r : Fin (m + 1)) :
        ∑ k ∈ K_L r, (boxDiffF L F k (Function.update s₀ i r.succ) -
            boxDiffF L F k (Function.update s₀ i r.castSucc)) * f (gHiR m k) =
          ∑ I ∈ L.toFinset.powerset, ∑ j ∈ zeroOutside I,
            (F (Function.update (gridIdx I j) i r.succ) -
              F (Function.update (gridIdx I j) i r.castSucc)) *
                gridAltTerm m I f j (Function.update k₀ i r) := by
      have hk₀' : ∀ u ∈ L, Function.update k₀ i r u = Fin.last m := fun u hu ↦ by
        have hui : u ≠ i := fun hEq ↦ hL.1 (hEq ▸ hu); simp [hui, hk₀ u (List.mem_cons_of_mem i hu)]
      have hs_last : ∀ u ∉ L, Function.update s₀ i (Fin.last (m + 1)) u = Fin.last (m + 1) :=
        fun u hu ↦ by rcases eq_or_ne u i with rfl | hui <;> simp [*]
      have hF0_upd (t : Fin (m + 2)) : ∀ s, (∃ u ∈ L, s u = 0) → F (Function.update s i t) = 0 :=
        fun s ⟨u, huL, hu0⟩ ↦ hF0 _ ⟨u, List.mem_cons_of_mem i huL, by
          have hui : u ≠ i := fun hEq ↦ hL.1 (hEq ▸ huL); simp [hui, hu0]⟩
      have hbox_upd (t : Fin (m + 2)) (k : Fin d → Fin (m + 1)) :
          boxDiffF L (fun s ↦ F (Function.update s i t)) k
              (Function.update s₀ i (Fin.last (m + 1))) =
            boxDiffF L F k (Function.update s₀ i t) := by
        rw [boxDiffF_eq_sum _ hL.2, boxDiffF_eq_sum _ hL.2]
        refine Finset.sum_congr rfl fun S hS ↦ ?_; congr 2; ext u
        rcases eq_or_ne u i with rfl | hui
        · simp [show u ∉ S from fun hm ↦ hi (Finset.mem_powerset.mp hS hm), hi]
        · simp [hui]
      have hF₁ := ih hL.2 (fun s ↦ F (Function.update s i r.succ)) (hF0_upd r.succ)
        (Function.update k₀ i r) hk₀' (Function.update s₀ i (Fin.last (m + 1))) hs_last
      have hF₂ := ih hL.2 (fun s ↦ F (Function.update s i r.castSucc)) (hF0_upd r.castSucc)
        (Function.update k₀ i r) hk₀' (Function.update s₀ i (Fin.last (m + 1))) hs_last
      simp_rw [hbox_upd] at hF₁ hF₂; have hsub := congrArg₂ (· - ·) hF₁ hF₂
      rw [← Finset.sum_sub_distrib] at hsub; simp_rw [← sub_mul] at hsub
      rw [hsub, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hstep :
        ∑ r : Fin (m + 1), ∑ k ∈ K_L r, boxDiffF (i :: L) F k s₀ * f (gHiR m k) =
          ∑ r : Fin (m + 1), ∑ k ∈ K_L r, (boxDiffF L F k (Function.update s₀ i r.succ) -
            boxDiffF L F k (Function.update s₀ i r.castSucc)) * f (gHiR m k) :=
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k hk ↦ by
        have hki : k i = r := by simpa using (Finset.mem_filter.mp hk).2 i hL.1
        simp [boxDiffF, hki]
    rw [← hbi, Finset.sum_biUnion hdisj, hstep]; simp_rw [hinner]; rw [Finset.sum_comm]
    have hsplit_I :
        ∑ I ∈ L.toFinset.powerset, ∑ r : Fin (m + 1), ∑ j ∈ zeroOutside I,
          (F (Function.update (gridIdx I j) i r.succ) -
            F (Function.update (gridIdx I j) i r.castSucc)) *
              gridAltTerm m I f j (Function.update k₀ i r) =
        ∑ I ∈ L.toFinset.powerset,
          ((∑ j ∈ zeroOutside I, F (gridIdx I j) * gridAltTerm m I f j k₀) +
            ∑ j ∈ zeroOutside (insert i I),
              F (gridIdx (insert i I) j) * gridAltTerm m (insert i I) f j k₀) := by
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      have hiI : i ∉ I := fun hm ↦ hi (Finset.mem_powerset.mp hI hm); rw [Finset.sum_comm]
      have h1 :
          ∑ j ∈ zeroOutside I, ∑ r : Fin (m + 1),
            (F (Function.update (gridIdx I j) i r.succ) -
              F (Function.update (gridIdx I j) i r.castSucc)) *
                gridAltTerm m I f j (Function.update k₀ i r) =
          (∑ j ∈ zeroOutside I, F (gridIdx I j) * gridAltTerm m I f j k₀) +
          ∑ j ∈ zeroOutside I, ∑ ji : Fin m,
            F (gridIdx (insert i I) (Function.update j i ji)) *
              gridAltTerm m (insert i I) f (Function.update j i ji) k₀ := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_fin_succ_sub_mul (fun t ↦ F (Function.update (gridIdx I j) i t))
          (hF0 _ ⟨i, List.mem_cons_self .., by simp⟩)
          (fun r ↦ gridAltTerm m I f j (Function.update k₀ i r)),
          show Function.update (gridIdx I j) i (Fin.last (m + 1)) = gridIdx I j from
            funext fun u ↦ by rcases eq_or_ne u i with rfl | hui <;> simp [gridIdx, *],
          Function.update_eq_self_iff.mpr (hk₀ i (List.mem_cons_self ..)).symm]
        congr 1; refine Finset.sum_congr rfl fun ji _ ↦ ?_
        rw [show Function.update (gridIdx I j) i ji.castSucc.succ =
            gridIdx (insert i I) (Function.update j i ji) by
          ext u; rcases eq_or_ne u i with rfl | hui <;> simp [gridIdx, *],
          gridAltTerm_insert m hiI f j k₀ ji]
      rw [h1]; congr 1; rw [← Finset.sum_product']
      refine Finset.sum_bij (fun (p : (Fin d → Fin m) × Fin m) _ ↦ Function.update p.1 i p.2)
        (fun ⟨j, ji⟩ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu ↦ by
          simp only [Finset.mem_insert, not_or] at hu; rw [Function.update_of_ne hu.1]
          exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 u hu.2⟩)
        (fun ⟨j₁, ji₁⟩ hp₁ ⟨j₂, ji₂⟩ hp₂ hEq ↦ Prod.ext
          (funext fun u ↦ by
            rcases eq_or_ne u i with rfl | hui
            · rw [(Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2 u hiI,
                (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2 u hiI]
            · simpa [hui] using congrFun hEq u)
          (by simpa using congrFun hEq i))
        (fun j' hj' ↦ ⟨(Function.update j' i 0, j' i), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu ↦ by
            rcases eq_or_ne u i with rfl | hui
            · simp
            · simp [hui, (Finset.mem_filter.mp hj').2 u (by simp [hui, hu])]⟩, Finset.mem_univ _⟩,
          funext fun u ↦ by rcases eq_or_ne u i with rfl | hui <;> simp [*]⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit_I, Finset.sum_add_distrib]
    simp only [List.toFinset_cons, Finset.powerset_insert]; rw [Finset.sum_union]
    · congr 1; rw [Finset.sum_image]; intro I₁ hI₁ I₂ hI₂ hEq
      simpa [Finset.erase_insert (fun hm ↦ hi (Finset.mem_powerset.mp hI₁ hm)),
        Finset.erase_insert (fun hm ↦ hi (Finset.mem_powerset.mp hI₂ hm))] using
        congrArg (fun T ↦ T.erase i) hEq
    · exact Finset.disjoint_left.mpr fun I hI₁ hI₂ ↦ by
        rcases Finset.mem_image.mp hI₂ with ⟨T, _, rfl⟩
        exact hi (Finset.mem_powerset.mp hI₁ (Finset.mem_insert_self i T))

private lemma abel_grid_sum_le {d : ℕ} [NeZero d] (C : MultivariateCopula d) (m : ℕ) [NeZero m]
    {f : (Fin d → ℝ) → ℝ} (hf : IsAlternatingDeltaAntitonic f) :
    (∑ k : Fin d → Fin (m + 1), hyperrectVol C (gLo m k) (gHi m k) * f (gHiR m k)) ≤
      ∑ k : Fin d → Fin (m + 1),
        hyperrectVol (MultivariateCopula.frechetUpper d) (gLo m k) (gHi m k) * f (gHiR m k) := by
  let k₀ : Fin d → Fin (m + 1) := fun _ ↦ Fin.last m
  have h_abel (D : MultivariateCopula d) :
      (∑ k : Fin d → Fin (m + 1), hyperrectVol D (gLo m k) (gHi m k) * f (gHiR m k)) =
        ∑ I : Finset (Fin d), ∑ j ∈ zeroOutside I,
          D (fun i ↦ gPt m (gridIdx I j i)) * gridAltTerm m I f j k₀ := by
    have h1 := abel_grid_list (List.finRange d) (List.nodup_finRange d)
      (fun s ↦ D (fun i ↦ gPt m (s i)))
      (fun s ⟨i, _, hi⟩ ↦ D.map_eq_zero_of_apply_eq_zero (i := i) (by simp [hi, gPt_zero]))
      f k₀ (fun _ _ ↦ rfl) 0 (fun i hi ↦ (hi (List.mem_finRange i)).elim)
    rw [show Finset.univ.filter (fun k : Fin d → Fin (m + 1) ↦
        ∀ r ∉ List.finRange d, k r = k₀ r) = Finset.univ by ext; simp,
      List.toFinset_finRange] at h1
    exact (Finset.sum_congr rfl fun k _ ↦ boxDiffF_finRange_eq_hyperrectVol D m k ▸ rfl).trans h1
  rw [h_abel C, h_abel (MultivariateCopula.frechetUpper d)]
  refine Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · have h1 : (fun i : Fin d ↦ gPt m (gridIdx ∅ j i)) = 1 := by ext i; simp [gridIdx, gPt_last]
    simp [h1, MultivariateCopula.map_one]
  · exact mul_le_mul_of_nonneg_right (C.le_frechetUpper _)
      ((isAlternatingDeltaAntitonic_def f).mp hf hIne
        (fun i _ ↦ aGrid_lt_bGrid m j i) (gHiR m (rightPt I j k₀)))

private def gBox {d : ℕ} (m : ℕ) (k : Fin d → Fin (m + 1)) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ i, (gLo m k i : ℝ) < x i ∧ x i ≤ (gHi m k i : ℝ)}

private lemma measurableSet_gBox {d : ℕ} (m : ℕ) (k : Fin d → Fin (m + 1)) :
    MeasurableSet (gBox m k) := by
  rw [show gBox m k = ⋂ i : Fin d,
      (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Ioc (gLo m k i : ℝ) (gHi m k i : ℝ) by ext; simp [gBox]]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ioc.preimage (measurable_pi_apply i)

private lemma gBox_pairwiseDisjoint {d : ℕ} (m : ℕ) :
    (Set.univ : Set (Fin d → Fin (m + 1))).PairwiseDisjoint (gBox m) := by
  intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  apply hne; ext i; have h1 := hx₁ i; have h2 := hx₂ i
  rw [gLo, gHi, coe_gPt, coe_gPt] at h1 h2; simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1a := (div_lt_iff₀ hm).mp h1.1; have h1b := (le_div_iff₀ hm).mp h1.2
  have h2a := (div_lt_iff₀ hm).mp h2.1; have h2b := (le_div_iff₀ hm).mp h2.2
  push_cast at h1b h2b
  have hk12 : (k₁ i : ℕ) < (k₂ i : ℕ) + 1 :=
    Nat.cast_lt.mp (by push_cast; linarith : ((k₁ i : ℕ) : ℝ) < ((k₂ i : ℕ) + 1 : ℕ))
  have hk21 : (k₂ i : ℕ) < (k₁ i : ℕ) + 1 :=
    Nat.cast_lt.mp (by push_cast; linarith : ((k₂ i : ℕ) : ℝ) < ((k₁ i : ℕ) + 1 : ℕ))
  omega

private lemma iUnion_gBox {d : ℕ} (m : ℕ) :
    (⋃ k : Fin d → Fin (m + 1), gBox m k) = {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
  ext x; simp only [Set.mem_iUnion, gBox, Set.mem_ofPred_eq, Set.mem_Ioc]
  refine ⟨fun ⟨k, hk⟩ i ↦ ⟨(gLo m k i).2.1.trans_lt (hk i).1, (hk i).2.trans (gHi m k i).2.2⟩,
    fun hx ↦ ?_⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hex (i : Fin d) : ∃ r : Fin (m + 1), (gLo m (fun _ ↦ r) i : ℝ) < x i ∧
      x i ≤ (gHi m (fun _ ↦ r) i : ℝ) := by
    let n : ℕ := Nat.ceil (x i * ((m : ℝ) + 1)) - 1
    have hpos : 0 < x i * ((m : ℝ) + 1) := mul_pos (hx i).1 hm
    have hc1 : 1 ≤ Nat.ceil (x i * ((m : ℝ) + 1)) := Nat.ceil_pos.mpr hpos
    have hc2 : Nat.ceil (x i * ((m : ℝ) + 1)) ≤ m + 1 :=
      Nat.ceil_le.mpr (by push_cast; nlinarith [(hx i).2])
    have hn : (n : ℝ) + 1 = (Nat.ceil (x i * ((m : ℝ) + 1)) : ℝ) := by
      have hcast := congrArg (Nat.cast : ℕ → ℝ) (Nat.sub_add_cancel hc1)
      push_cast at hcast; exact hcast
    refine ⟨⟨n, by omega⟩, ?_, ?_⟩
    · simp only [gLo, coe_gPt, Fin.val_castSucc]; rw [div_lt_iff₀ hm]
      linarith [Nat.ceil_lt_add_one hpos.le]
    · simp only [gHi, coe_gPt, Fin.val_succ]; rw [le_div_iff₀ hm, Nat.cast_add_one, hn]
      exact Nat.le_ceil _
  choose k hk using hex; exact ⟨k, hk⟩

private lemma measureReal_gBox {d : ℕ} [NeZero d] (C : MultivariateCopula d) (m : ℕ)
    (k : Fin d → Fin (m + 1)) :
    C.measure.real (gBox m k) = hyperrectVol C (gLo m k) (gHi m k) := by
  rw [gBox, ← hyperrectVol_measureReal_sublevel C.measure (fun i x ↦ x i)
    (fun i ↦ measurable_pi_apply i) (gLo_le_gHi m k)]
  simp_rw [C.measureReal_forall_le]

private lemma integral_le_frechetUpper_of_continuous {d : ℕ} [NeZero d]
    (C : MultivariateCopula d) {f : (Fin d → ℝ) → ℝ} (hfc : Continuous f)
    (hfant : IsAlternatingDeltaAntitonic f) :
    (∫ x, f x ∂C.measure) ≤ ∫ x, f x ∂(MultivariateCopula.frechetUpper d).measure := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have huc : UniformContinuousOn f K := hK.uniformContinuousOn_of_continuous hfc.continuousOn
  have hae_Ioc (D : MultivariateCopula d) (m : ℕ) :
      (⋃ k : Fin d → Fin (m + 1), gBox m k) =ᵐ[D.measure] Set.univ := by
    rw [ae_eq_univ, iUnion_gBox]
    filter_upwards [D.ae_mem_Ioo_measure] with x hx i; exact Set.Ioo_subset_Ioc_self (hx i)
  have happrox (D : MultivariateCopula d) (m : ℕ) :
      |∫ x, f x ∂D.measure -
          ∑ k : Fin d → Fin (m + 1), hyperrectVol D (gLo m k) (gHi m k) * f (gHiR m k)| ≤
        ∑ k : Fin d → Fin (m + 1), ∫ x in gBox m k, |f x - f (gHiR m k)| ∂D.measure := by
    have hint_f : Integrable f D.measure := by
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hfc.continuousOn
      refine Integrable.of_bound hfc.aestronglyMeasurable B ?_
      filter_upwards [D.ae_mem_Icc_measure] with x hx
      rw [Real.norm_eq_abs]; exact hB x fun i _ ↦ hx i
    have hint_eq : (∫ x, f x ∂D.measure) =
        ∑ k : Fin d → Fin (m + 1), ∫ x in gBox m k, f x ∂D.measure := by
      rw [← setIntegral_univ, ← setIntegral_congr_set (hae_Ioc D m)]
      simpa only [Finset.mem_univ, Set.iUnion_true] using MeasureTheory.integral_biUnion_finset
        (Finset.univ : Finset (Fin d → Fin (m + 1))) (fun k _ ↦ measurableSet_gBox m k)
        (fun k₁ _ k₂ _ hne ↦ gBox_pairwiseDisjoint m (Set.mem_univ k₁) (Set.mem_univ k₂) hne)
        (fun k _ ↦ hint_f.integrableOn)
    rw [hint_eq]; simp_rw [fun k ↦ show hyperrectVol D (gLo m k) (gHi m k) * f (gHiR m k) =
        ∫ _ in gBox m k, f (gHiR m k) ∂D.measure by
      rw [setIntegral_const, smul_eq_mul, measureReal_gBox]]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← integral_sub hint_f.integrableOn (integrableOn_const (by simp))]
    exact abs_integral_le_integral_abs
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [Metric.uniformContinuousOn_iff] at huc; obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (by linarith)
  obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt hδpos; let m : ℕ := m0 + 1
  have hm : 1 / ((m : ℝ) + 1) < δ :=
    (one_div_le_one_div_of_le (by positivity) (by dsimp [m]; push_cast; linarith)).trans_lt hm0
  have hsum_err (D : MultivariateCopula d) :
      (∑ k : Fin d → Fin (m + 1), ∫ x in gBox m k, |f x - f (gHiR m k)| ∂D.measure) ≤ ε / 2 := by
    have hterm (k : Fin d → Fin (m + 1)) :
        (∫ x in gBox m k, |f x - f (gHiR m k)| ∂D.measure) ≤
          D.measure.real (gBox m k) * (ε / 2) := by
      have hsubK : gBox m k ⊆ K := fun x hx i _ ↦
        ⟨le_trans (gLo m k i).2.1 (hx i).1.le, le_trans (hx i).2 (gHi m k i).2.2⟩
      refine (setIntegral_mono_on
        ((((hfc.sub continuous_const).abs.continuousOn).integrableOn_compact hK).mono_set hsubK)
        (integrableOn_const (hs := by simp) : IntegrableOn (fun _ ↦ ε / 2) (gBox m k) D.measure)
        (measurableSet_gBox m k) fun x hx ↦ ?_).trans_eq (by rw [setIntegral_const, smul_eq_mul])
      have hdist : dist x (gHiR m k) < δ := by
        refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun i ↦ ?_) hm
        have h1 := hx i; rw [gLo, gHi, coe_gPt, coe_gPt] at h1
        dsimp [gHiR, gHi]; rw [coe_gPt, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h1.2)]
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 ⊢
        rw [neg_sub, sub_le_iff_le_add, add_div, add_comm]; exact add_le_add_right h1.1.le _
      simpa [Real.dist_eq] using
        (hδ x (hsubK hx) (gHiR m k) (fun i _ ↦ ⟨(gHi m k i).2.1, (gHi m k i).2.2⟩) hdist).le
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
    rw [← Finset.sum_mul, ← MeasureTheory.measureReal_biUnion_finset (μ := D.measure)
      (fun k₁ _ k₂ _ hne ↦ gBox_pairwiseDisjoint m (Set.mem_univ k₁) (Set.mem_univ k₂) hne)
      (fun k _ ↦ measurableSet_gBox m k)]
    simp only [Finset.mem_univ, Set.iUnion_true]
    rw [measureReal_congr (hae_Ioc D m), probReal_univ, one_mul]
  have h1 := abs_le.mp ((happrox C m).trans (hsum_err C))
  have h2 := abs_le.mp ((happrox (MultivariateCopula.frechetUpper d) m).trans
    (hsum_err (MultivariateCopula.frechetUpper d)))
  have h3 := abel_grid_sum_le C m hfant; linarith

private lemma isAlternatingDeltaAntitonic_comp_monotone {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : IsAlternatingDeltaAntitonic g) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, Monotone (φ i)) :
    IsAlternatingDeltaAntitonic (fun u ↦ g (fun i ↦ φ i (u i))) := by
  rw [isAlternatingDeltaAntitonic_def] at hg ⊢; intro I hI a b hab u
  by_cases hstrict : ∀ i ∈ I, φ i (a i) < φ i (b i)
  · have hbox : subsetFinDiff I a b (fun v ↦ g (fun i ↦ φ i (v i))) u =
        subsetFinDiff I (fun i ↦ φ i (a i)) (fun i ↦ φ i (b i)) g (fun i ↦ φ i (u i)) := by
      simp only [subsetFinDiff_def]; refine Finset.sum_congr rfl fun S _ ↦ ?_; congr 2; ext i
      by_cases hiS : i ∈ S <;> by_cases hiI : i ∈ I <;> simp [subsetBoxPoint_def, hiS, hiI]
    rw [hbox]; exact hg hI hstrict (fun i ↦ φ i (u i))
  · push Not at hstrict; obtain ⟨i, hiI, hle⟩ := hstrict
    have heq : φ i (a i) = φ i (b i) := le_antisymm (hφ i (hab i hiI).le) hle
    rw [← Finset.insert_erase hiI, subsetFinDiff_insert (Finset.notMem_erase i I), finDiffCoord_def,
      subsetFinDiff_def, subsetFinDiff_def, ← Finset.sum_sub_distrib, Finset.sum_eq_zero, mul_zero]
    intro S hS; rw [sub_eq_zero]; congr 2; ext j
    have hiS : i ∉ S := fun hm ↦ Finset.notMem_erase i I (Finset.mem_powerset.mp hS hm)
    rcases eq_or_ne j i with rfl | hji <;> simp [subsetBoxPoint_def, *]

private def steklovBack (ψ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ((k : ℝ) + 1) * ∫ s in (t - 1 / ((k : ℝ) + 1))..t, ψ s
private lemma continuous_steklovBack {ψ : ℝ → ℝ} (hmono : Monotone ψ) (k : ℕ) :
    Continuous (steklovBack ψ k) := by
  have hprim : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, ψ s) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hmono.intervalIntegrable) 0
  rw [show steklovBack ψ k = fun t : ℝ ↦ ((k : ℝ) + 1) * ((∫ s in (0 : ℝ)..t, ψ s) -
      ∫ s in (0 : ℝ)..(t - 1 / ((k : ℝ) + 1)), ψ s) by
    ext t; dsimp [steklovBack]
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0)
      (b := t - 1 / ((k : ℝ) + 1)) (c := t) hmono.intervalIntegrable hmono.intervalIntegrable]
    ring]
  fun_prop
private lemma monotone_steklovBack {ψ : ℝ → ℝ} (hmono : Monotone ψ) (k : ℕ) :
    Monotone (steklovBack ψ k) := by
  intro t₁ t₂ ht; dsimp [steklovBack]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hshift (t : ℝ) : (∫ s in (t - 1 / ((k : ℝ) + 1))..t, ψ s) =
      ∫ u in (-1 / ((k : ℝ) + 1))..(0 : ℝ), ψ (u + t) := by
    rw [intervalIntegral.integral_comp_add_right ψ t, zero_add, neg_div, neg_add_eq_sub]
  rw [hshift t₁, hshift t₂]
  exact intervalIntegral.integral_mono_on
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    ((hmono.comp (monotone_id.add_const t₁)).intervalIntegrable)
    ((hmono.comp (monotone_id.add_const t₂)).intervalIntegrable) fun u _ ↦ hmono (by linarith)
private lemma steklovBack_bounds {ψ : ℝ → ℝ} (hmono : Monotone ψ) (k : ℕ) (t : ℝ) :
    ψ (t - 1 / ((k : ℝ) + 1)) ≤ steklovBack ψ k t ∧ steklovBack ψ k t ≤ ψ t := by
  dsimp [steklovBack]; have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle : t - 1 / ((k : ℝ) + 1) ≤ t := by
    linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]
  have hlow := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
    hmono.intervalIntegrable fun _ hs ↦ hmono hs.1
  have hhigh := intervalIntegral.integral_mono_on hle hmono.intervalIntegrable
    (intervalIntegrable_const (μ := volume)) fun _ hs ↦ hmono hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hlow hhigh
  exact ⟨by have := mul_le_mul_of_nonneg_left hlow hk.le; rwa [← mul_assoc,
      mul_one_div_cancel hk.ne', one_mul] at this,
    (mul_le_mul_of_nonneg_left hhigh hk.le).trans_eq (by
      rw [← mul_assoc, mul_one_div_cancel hk.ne', one_mul])⟩
private lemma abs_steklovBack_le {ψ : ℝ → ℝ} (hmono : Monotone ψ) {B : ℝ} (hB : ∀ t, |ψ t| ≤ B)
    (k : ℕ) (t : ℝ) : |steklovBack ψ k t| ≤ B := by
  obtain ⟨h1, h2⟩ := steklovBack_bounds hmono k t
  exact abs_le.mpr ⟨(abs_le.mp (hB _)).1.trans h1, h2.trans (abs_le.mp (hB t)).2⟩
private lemma tendsto_steklovBack {ψ : ℝ → ℝ} (hmono : Monotone ψ) {t : ℝ}
    (hcont : ContinuousWithinAt ψ (Set.Iio t) t) :
    Tendsto (fun k : ℕ ↦ steklovBack ψ k t) atTop (𝓝 (ψ t)) := by
  have ht_seq : Tendsto (fun k : ℕ ↦ t - 1 / ((k : ℝ) + 1)) atTop (𝓝[<] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ sub_lt_self t (by positivity)⟩
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hcont.tendsto.comp ht_seq) tendsto_const_nhds
    (fun k ↦ (steklovBack_bounds hmono k t).1) (fun k ↦ (steklovBack_bounds hmono k t).2)
private def clampUnit (δ t : ℝ) : ℝ := max δ (min (1 - δ) t)
private lemma monotone_clampUnit (δ : ℝ) : Monotone (clampUnit δ) := fun _ _ h ↦
  max_le_max le_rfl (min_le_min le_rfl h)

private lemma clampUnit_mem_Ioo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (t : ℝ) :
    clampUnit δ t ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp [clampUnit]; refine ⟨lt_of_lt_of_le hδ0 (le_max_left _ _), ?_⟩
  rw [max_lt_iff]; exact ⟨by linarith, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩

private lemma clampUnit_eq_self {δ t : ℝ} (ht1 : δ ≤ t) (ht2 : t ≤ 1 - δ) :
    clampUnit δ t = t := by dsimp [clampUnit]; rw [min_eq_right ht2, max_eq_right ht1]

private lemma continuousWithinAt_Iio_clampUnit_quantile (ν : Measure ℝ) {δ t : ℝ}
    (hδ1 : δ < 1 / 2) (ht1 : t < 1) :
    ContinuousWithinAt (fun s ↦ ν.quantile (clampUnit δ s)) (Set.Iio t) t := by
  rcases le_or_gt t δ with h1 | h1
  · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_ rfl
    filter_upwards [self_mem_nhdsWithin] with s hs; dsimp [clampUnit]
    rw [min_eq_right (by linarith [hs.out]), max_eq_left (by linarith [hs.out]),
      min_eq_right (by linarith), max_eq_left h1]
  · rcases le_or_gt t (1 - δ) with h2 | h2
    · have hev : (fun s ↦ ν.quantile (clampUnit δ s)) =ᶠ[𝓝[<] t] ν.quantile := by
        filter_upwards [Ioo_mem_nhdsLT h1] with s hs
        rw [clampUnit_eq_self hs.1.le (hs.2.le.trans h2)]
      rw [ContinuousWithinAt, clampUnit_eq_self h1.le h2]
      exact (ν.continuousWithinAt_Iio_quantile ht1).tendsto.congr' hev.symm
    · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_ rfl
      filter_upwards [Ioo_mem_nhdsLT h2] with s hs; dsimp [clampUnit]
      rw [min_eq_left hs.1.le, max_eq_right (by linarith),
        min_eq_left h2.le, max_eq_right (by linarith)]

private lemma integral_clampUnit_le_frechetUpper {d : ℕ} [NeZero d]
    (μ : Fin d → Measure ℝ) (C : MultivariateCopula d) {g : (Fin d → ℝ) → ℝ}
    (hgc : Continuous g) (hgant : IsAlternatingDeltaAntitonic g)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (∫ u, g (fun i ↦ (μ i).quantile (clampUnit δ (u i))) ∂C.measure) ≤
      ∫ u, g (fun i ↦ (μ i).quantile (clampUnit δ (u i)))
        ∂(MultivariateCopula.frechetUpper d).measure := by
  let ψ (i : Fin d) (t : ℝ) : ℝ := (μ i).quantile (clampUnit δ t)
  have hψ_mono (i : Fin d) : Monotone (ψ i) := fun s t hst ↦
    (μ i).monotoneOn_quantile (clampUnit_mem_Ioo hδ0 hδ1 s) (clampUnit_mem_Ioo hδ0 hδ1 t)
      (monotone_clampUnit δ hst)
  let B_i (i : Fin d) : ℝ := max |(μ i).quantile δ| |(μ i).quantile (1 - δ)|
  have hψ_bound (i : Fin d) (t : ℝ) : |ψ i t| ≤ B_i i := by
    have hlow := (μ i).monotoneOn_quantile ⟨hδ0, by linarith⟩ (clampUnit_mem_Ioo hδ0 hδ1 t)
      (le_max_left _ _)
    have hhigh := (μ i).monotoneOn_quantile (clampUnit_mem_Ioo hδ0 hδ1 t) ⟨by linarith, by linarith⟩
      (max_le (by linarith) (min_le_left _ _))
    rw [abs_le]; refine ⟨?_, hhigh.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    linarith [neg_abs_le ((μ i).quantile δ),
      le_max_left |(μ i).quantile δ| |(μ i).quantile (1 - δ)|]
  obtain ⟨M_g, hM_g⟩ :=
    (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc).exists_bound_of_continuousOn
      (f := g) (s := Set.pi Set.univ fun i : Fin d ↦ Set.Icc (-B_i i) (B_i i)) hgc.continuousOn
  have hlim (D : MultivariateCopula d) :
      Tendsto (fun k : ℕ ↦ ∫ u, g (fun i ↦ steklovBack (ψ i) k (u i)) ∂D.measure) atTop
        (𝓝 (∫ u, g (fun i ↦ ψ i (u i)) ∂D.measure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_g)
      (fun k ↦ (hgc.comp (continuous_pi fun i ↦
        (continuous_steklovBack (hψ_mono i) k).comp (continuous_apply i))).aestronglyMeasurable)
      (integrable_const M_g) (fun k ↦ Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]
        exact hM_g _ fun i _ ↦ abs_le.mp (abs_steklovBack_le (hψ_mono i) (hψ_bound i) k (u i))) ?_
    filter_upwards [D.ae_mem_Ioo_measure] with u hu
    exact hgc.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun i ↦ tendsto_steklovBack (hψ_mono i)
      (continuousWithinAt_Iio_clampUnit_quantile (μ i) hδ1 (hu i).2))
  exact le_of_tendsto_of_tendsto (hlim C) (hlim (MultivariateCopula.frechetUpper d))
    (Eventually.of_forall fun k ↦ integral_le_frechetUpper_of_continuous C
      (hgc.comp (continuous_pi fun i ↦ (continuous_steklovBack (hψ_mono i) k).comp
        (continuous_apply i)))
      (isAlternatingDeltaAntitonic_comp_monotone hgant fun i ↦ monotone_steklovBack (hψ_mono i) k))

private lemma ae_tendsto_clampUnit {d : ℕ} [NeZero d] (μ : Fin d → Measure ℝ)
    (g : (Fin d → ℝ) → ℝ) (D : MultivariateCopula d) :
    ∀ᵐ u ∂D.measure,
      Tendsto (fun m : ℕ ↦ g (fun i ↦ (μ i).quantile (clampUnit (1 / ((m : ℝ) + 3)) (u i))))
        atTop (𝓝 (g (fun i ↦ (μ i).quantile (u i)))) := by
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 3)
  filter_upwards [D.ae_mem_Ioo_measure] with u hu
  have hev : (fun m : ℕ ↦ g (fun i ↦ (μ i).quantile (clampUnit (δ m) (u i)))) =ᶠ[atTop]
      fun _ ↦ g (fun i ↦ (μ i).quantile (u i)) := by
    have hex (i : Fin d) : ∃ M_i : ℕ, δ M_i ≤ u i ∧ u i ≤ 1 - δ M_i := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min (hu i).1 (sub_pos.mpr (hu i).2))
      have hN' : δ N < min (u i) (1 - u i) :=
        (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hN
      exact ⟨N, (hN'.trans_le (min_le_left _ _)).le, by linarith [hN'.trans_le (min_le_right _ _)]⟩
    choose M_i hM_i using hex
    filter_upwards [eventually_ge_atTop (Finset.univ.sup M_i)] with m hm; congr 1; ext i
    have hdec : δ m ≤ δ (M_i i) := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right ((Finset.le_sup (Finset.mem_univ i)).trans hm) 3)
    rw [clampUnit_eq_self (hdec.trans (hM_i i).1) ((hM_i i).2.trans (by linarith))]
  exact tendsto_const_nhds.congr' hev.symm

private lemma multivariateCopulaFunctional_le_frechetUpper_of_dom {d : ℕ} [NeZero d]
    (μ : Fin d → Measure ℝ) {g : (Fin d → ℝ) → ℝ} (hgc : Continuous g)
    (hgant : IsAlternatingDeltaAntitonic g) (dom : (Fin d → ℝ) → ℝ)
    (hdom_int : ∀ D : MultivariateCopula d, Integrable dom D.measure)
    (hdom_bound : ∀ (D : MultivariateCopula d) (m : ℕ),
      ∀ᵐ u ∂D.measure, ‖g (fun i ↦ (μ i).quantile (clampUnit (1 / ((m : ℝ) + 3)) (u i)))‖ ≤ dom u)
    (C : MultivariateCopula d) :
    multivariateCopulaFunctional μ g C ≤ ∫ u in (0 : ℝ)..1, g (fun i ↦ (μ i).quantile u) := by
  have hmeas_q : Measurable (fun u : Fin d → ℝ ↦ fun i : Fin d ↦ (μ i).quantile (u i)) :=
    measurable_pi_iff.mpr fun i ↦ (μ i).measurable_quantile.comp (measurable_pi_apply i)
  rw [← multivariateCopulaFunctional_frechetUpper μ
    (hgc.measurable.comp hmeas_q).aestronglyMeasurable]
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 3)
  have hlim (D : MultivariateCopula d) :
      Tendsto (fun m : ℕ ↦ ∫ u, g (fun i ↦ (μ i).quantile (clampUnit (δ m) (u i))) ∂D.measure)
        atTop (𝓝 (multivariateCopulaFunctional μ g D)) := by
    rw [multivariateCopulaFunctional_def]
    refine tendsto_integral_of_dominated_convergence dom
      (fun m ↦ (hgc.measurable.comp (measurable_pi_iff.mpr fun i ↦
        (μ i).measurable_quantile.comp ((monotone_clampUnit (δ m)).measurable.comp
          (measurable_pi_apply i)))).aestronglyMeasurable)
      (hdom_int D) (hdom_bound D) (ae_tendsto_clampUnit μ g D)
  refine le_of_tendsto_of_tendsto (hlim C) (hlim (MultivariateCopula.frechetUpper d))
    (Eventually.of_forall fun m ↦ integral_clampUnit_le_frechetUpper μ C hgc hgant
      (by dsimp [δ]; positivity) ?_)
  dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- General-`n` multivariate comonotone upper bound (`Proposition \ref{antitonic}` and
`Theorem \ref{main-result-multivariate}`, bounded form): under multi-order alternating
`Δ`-antitonicity (`IsAlternatingDeltaAntitonic`), `multivariateCopulaFunctional μ g C` is bounded
above by the comonotone diagonal integral `∫ u in (0 : ℝ)..1, g (fun i ↦ (μ i).quantile u)`. -/
theorem multivariateCopulaFunctional_le_frechetUpper_of_bounded {d : ℕ} [NeZero d]
    (μ : Fin d → Measure ℝ) {g : (Fin d → ℝ) → ℝ} (hgc : Continuous g)
    (hgant : IsAlternatingDeltaAntitonic g) (hbound : ∃ B : ℝ, ∀ x : Fin d → ℝ, |g x| ≤ B)
    (C : MultivariateCopula d) :
    multivariateCopulaFunctional μ g C ≤ ∫ u in (0 : ℝ)..1, g (fun i ↦ (μ i).quantile u) := by
  obtain ⟨B, hB⟩ := hbound
  exact multivariateCopulaFunctional_le_frechetUpper_of_dom μ hgc hgant (fun _ ↦ B)
    (fun _ ↦ integrable_const B)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hB _) C

private lemma abs_pow_le_two_pow_sum {a y b : ℝ} {p : ℕ} (h1 : a ≤ y) (h2 : y ≤ b) :
    |y| ^ p ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by
  have ha0 : (0 : ℝ) ≤ |a| := abs_nonneg a; have hb0 : (0 : ℝ) ≤ |b| := abs_nonneg b
  have habs : |y| ≤ 2 * max |a| |b| := by
    have h1' : |y| ≤ |a| + |b| :=
      abs_le.mpr ⟨by linarith [neg_abs_le a], h2.trans ((le_abs_self b).trans (by linarith))⟩
    linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  calc |y| ^ p ≤ (2 * max |a| |b|) ^ p := pow_le_pow_left₀ (abs_nonneg y) habs p
    _ = (2 : ℝ) ^ p * (max |a| |b|) ^ p := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total |a| |b| with hm | hm
      · rw [max_eq_right hm]; exact le_add_of_nonneg_left (pow_nonneg ha0 p)
      · rw [max_eq_left hm]; exact le_add_of_nonneg_right (pow_nonneg hb0 p)

/-- General-`n` multivariate comonotone upper bound (`Proposition \ref{antitonic}` and
`Theorem \ref{main-result-multivariate}`): for continuous `g` with polynomial/power growth
`|g x| ≤ A + B * ∑ i, |x i| ^ p` (`p ≥ 1`) under `p`-integrable marginals `μ i`,
`IsAlternatingDeltaAntitonic g` implies
`multivariateCopulaFunctional μ g C ≤ ∫ u in (0 : ℝ)..1, g (fun i ↦ (μ i).quantile u)`. -/
theorem multivariateCopulaFunctional_le_frechetUpper {d : ℕ} [NeZero d]
    (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (Fin d → ℝ) → ℝ} (hgc : Continuous g) (hgant : IsAlternatingDeltaAntitonic g)
    {A B : ℝ} {p : ℕ}
    (hgrowth : ∀ x : Fin d → ℝ, |g x| ≤ A + B * ∑ i : Fin d, |x i| ^ p)
    (hint : ∀ i : Fin d, Integrable (fun y : ℝ ↦ |y| ^ p) (μ i))
    (C : MultivariateCopula d) :
    multivariateCopulaFunctional μ g C ≤ ∫ u in (0 : ℝ)..1, g (fun i ↦ (μ i).quantile u) := by
  let B' := max B 0; let A' := max A 0; let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 3)
  have hδ0 (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  have hδ1 (m : ℕ) : δ m < 1 / 2 := by
    dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let dom (u : Fin d → ℝ) : ℝ := A' + B' * ∑ i : Fin d, (2 : ℝ) ^ p *
    (|(μ i).quantile (1 / 2)| ^ p + |(μ i).quantile (u i)| ^ p)
  refine multivariateCopulaFunctional_le_frechetUpper_of_dom μ hgc hgant dom (fun D ↦ ?_)
    (fun D m ↦ ?_) C
  · have hterm_int (i : Fin d) : Integrable (fun u : Fin d → ℝ ↦
        (2 : ℝ) ^ p * (|(μ i).quantile (1 / 2)| ^ p + |(μ i).quantile (u i)| ^ p)) D.measure := by
      have hmap_i : D.measure.map (fun u : Fin d → ℝ ↦ (μ i).quantile (u i)) = μ i := by
        change D.measure.map ((μ i).quantile ∘ (fun u : Fin d → ℝ ↦ u i)) = μ i
        rw [← Measure.map_map (μ i).measurable_quantile (measurable_pi_apply i),
          D.map_eval_measure i, unitUniformMeasure_eq_Ioo, (μ i).map_quantile_volume_Ioo]
      have hint_i : Integrable (fun y : ℝ ↦ |y| ^ p)
          (D.measure.map (fun u : Fin d → ℝ ↦ (μ i).quantile (u i))) := hmap_i.symm ▸ hint i
      exact Integrable.const_mul ((integrable_const _).add ((integrable_map_measure (by fun_prop)
        ((μ i).measurable_quantile.comp (measurable_pi_apply i)).aemeasurable).mp hint_i)) _
    have hsum_int : ∀ s : Finset (Fin d), Integrable (fun u : Fin d → ℝ ↦ ∑ i ∈ s,
        (2 : ℝ) ^ p * (|(μ i).quantile (1 / 2)| ^ p + |(μ i).quantile (u i)| ^ p)) D.measure := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (hterm_int i).add ih
    exact (integrable_const A').add ((hsum_int Finset.univ).const_mul B')
  · filter_upwards [D.ae_mem_Ioo_measure] with u hu
    rw [Real.norm_eq_abs]; refine (hgrowth _).trans ?_
    have hsum_le : (∑ i : Fin d, |(μ i).quantile (clampUnit (δ m) (u i))| ^ p) ≤
        ∑ i : Fin d, (2 : ℝ) ^ p * (|(μ i).quantile (1 / 2)| ^ p + |(μ i).quantile (u i)| ^ p) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hmid := clampUnit_mem_Ioo (hδ0 m) (hδ1 m) (u i)
      rcases le_total (u i) (1 / 2) with hle | hle
      · exact (abs_pow_le_two_pow_sum ((μ i).monotoneOn_quantile (hu i) hmid
            (le_max_of_le_right (le_min (by linarith [hδ1 m, (hu i).2]) le_rfl)))
          ((μ i).monotoneOn_quantile hmid ⟨by norm_num, by norm_num⟩
            (max_le (hδ1 m).le ((min_le_right _ _).trans hle)))).trans_eq (by ring)
      · exact abs_pow_le_two_pow_sum ((μ i).monotoneOn_quantile ⟨by norm_num, by norm_num⟩ hmid
            (le_max_of_le_right (le_min (by linarith [hδ1 m]) hle)))
          ((μ i).monotoneOn_quantile hmid (hu i)
            (max_le ((hδ1 m).le.trans hle) (min_le_right _ _)))
    calc A + B * ∑ i : Fin d, |(μ i).quantile (clampUnit (δ m) (u i))| ^ p
        ≤ A' + B' * ∑ i : Fin d, |(μ i).quantile (clampUnit (δ m) (u i))| ^ p :=
          add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _))
      _ ≤ dom u := add_le_add_right (mul_le_mul_of_nonneg_left hsum_le (le_max_right _ _)) A'

/-- Dual general-`n` multivariate comonotone lower bound (`Theorem \ref{main-result-multivariate}`):
when `-g` satisfies `IsAlternatingDeltaAntitonic`, `multivariateCopulaFunctional μ g C` is bounded
below by the comonotone diagonal integral `∫ u in (0 : ℝ)..1, g (fun i ↦ (μ i).quantile u)`. -/
theorem frechetUpper_le_multivariateCopulaFunctional_of_neg {d : ℕ} [NeZero d]
    (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (Fin d → ℝ) → ℝ} (hgc : Continuous g)
    (hgant : IsAlternatingDeltaAntitonic (fun x ↦ -g x))
    {A B : ℝ} {p : ℕ}
    (hgrowth : ∀ x : Fin d → ℝ, |g x| ≤ A + B * ∑ i : Fin d, |x i| ^ p)
    (hint : ∀ i : Fin d, Integrable (fun y : ℝ ↦ |y| ^ p) (μ i))
    (C : MultivariateCopula d) :
    (∫ u in (0 : ℝ)..1, g (fun i ↦ (μ i).quantile u)) ≤
      multivariateCopulaFunctional μ g C := by
  have hneg := multivariateCopulaFunctional_le_frechetUpper μ hgc.neg hgant
    (fun x ↦ by simpa [abs_neg] using hgrowth x) hint C
  simp only [multivariateCopulaFunctional_def, Pi.neg_apply, integral_neg,
    intervalIntegral.integral_neg] at hneg
  rw [multivariateCopulaFunctional_def]; linarith

/-! ### 4. Illustrative Risk, Option-Pricing, and Stochastic Superiority Applications
(`Section \ref{sect:4}`) -/

/-- Portfolio tail-loss payoff `g(x) = (∑ i, x i) * 𝟙_{∑ i, x i > v}` used in the Expected
Shortfall copula representation (`Section \ref{sect:4}`). -/
def portfolioTailLoss {n : ℕ} (v : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) * Set.indicator (Set.Ioi v) 1 (∑ i : Fin n, x i)

/-- Definitional unfolding of `portfolioTailLoss`. -/
theorem portfolioTailLoss_def {n : ℕ} (v : ℝ) (x : Fin n → ℝ) :
    portfolioTailLoss v x =
      (∑ i : Fin n, x i) * Set.indicator (Set.Ioi v) 1 (∑ i : Fin n, x i) := (rfl)

/-- Pointwise evaluation of `portfolioTailLoss`. -/
@[simp, grind =] theorem portfolioTailLoss_apply {n : ℕ} (v : ℝ) (x : Fin n → ℝ) :
    portfolioTailLoss v x =
      (∑ i : Fin n, x i) * Set.indicator (Set.Ioi v) 1 (∑ i : Fin n, x i) := (rfl)

/-- Expected Shortfall tail-indicator identity (`Section \ref{sect:4}`): when `L` has a continuous
distribution (`NullSingletonClass (P.map L)`) and `α ∈ (0, 1)`,
`ES_α(L) = (1 - α)⁻¹ * 𝔼[L * 𝟙_{L > VaR_α(L)}]`. -/
theorem rvExpectedShortfall_eq_tail_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Measurable L)
    [NullSingletonClass (P.map L)] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    rvExpectedShortfall P α L =
      (1 - α)⁻¹ * ∫ ω, L ω * Set.indicator (Set.Ioi (rvValueAtRisk P α L)) 1 (L ω) ∂P := by
  let μ : Measure ℝ := P.map L
  have hprob_μ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  let f : ℝ → ℝ := fun y ↦ y * Set.indicator (Set.Ioi (μ.quantile α)) 1 y
  have hf_meas : Measurable f := measurable_id.mul (measurable_const.indicator measurableSet_Ioi)
  rw [rvExpectedShortfall_apply, expectedShortfall_apply, rvValueAtRisk_apply, valueAtRisk_apply]
  congr 1
  have hcongr : Set.EqOn (fun u ↦ f (μ.quantile u)) (Set.indicator (Set.Ioo α 1) μ.quantile)
      (Set.Ioo (0 : ℝ) 1) := by
    intro u hu; dsimp [f]
    by_cases hlt : α < u
    · simp [Set.mem_Ioi.mpr (μ.strictMonoOn_quantile_of_noAtoms hα hu hlt),
        Set.mem_Ioo.mpr ⟨hlt, hu.2⟩]
    · push Not at hlt; simp [not_lt_of_ge (μ.monotoneOn_quantile hu hα hlt), hlt]
  change _ = ∫ ω, f (L ω) ∂P
  rw [← integral_map hL.aemeasurable hf_meas.aestronglyMeasurable]
  change ∫ u in Set.Ioo α 1, μ.quantile u = ∫ y, f y ∂μ
  conv_rhs => rw [← μ.map_quantile_volume_Ioo]
  rw [integral_map μ.measurable_quantile.aemeasurable hf_meas.aestronglyMeasurable,
    setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Ioo,
    Set.Ioo_inter_Ioo, max_eq_right hα.1.le, min_eq_left le_rfl]

/-- Portfolio Expected Shortfall representation `ES_α(∑ᵢ Xᵢ) = (1 - α)⁻¹ * 𝔼[g(X)]`
(`Section \ref{sect:4}`). -/
theorem rvExpectedShortfall_sum_eq_portfolioTailLoss {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    [NullSingletonClass (P.map fun ω ↦ ∑ i : Fin n, X i ω)]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    rvExpectedShortfall P α (fun ω ↦ ∑ i : Fin n, X i ω) =
      (1 - α)⁻¹ *
        ∫ ω, portfolioTailLoss (rvValueAtRisk P α (fun ω ↦ ∑ i : Fin n, X i ω))
          (fun i ↦ X i ω) ∂P := by
  have hL : Measurable (fun ω ↦ ∑ i : Fin n, X i ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hX i
  rw [rvExpectedShortfall_eq_tail_integral hL hα]; rfl

private lemma isSupermodular2D_max_add_sub (t : ℝ) :
    IsSupermodular2D (fun x y : ℝ ↦ max (x + y - t) 0) := by
  rw [isSupermodular2D_iff]; intro x₁ x₂ y₁ y₂ hx hy
  rcases le_total (x₁ + y₁) t with ht1 | ht1
  · rcases le_total (x₁ + y₂) t with ht2 | ht2
    · rcases le_total (x₂ + y₁) t with ht3 | ht3
      · rw [max_eq_right (sub_nonpos.mpr ht2), max_eq_right (sub_nonpos.mpr ht3), add_zero]
        exact add_nonneg (le_max_right _ _) (le_max_right _ _)
      · rw [max_eq_right (sub_nonpos.mpr ht2), zero_add]
        exact le_add_of_nonneg_of_le (le_max_right _ _) (max_le_max_right 0 (by linarith))
    · rcases le_total (x₂ + y₁) t with ht3 | ht3
      · rw [max_eq_right (sub_nonpos.mpr ht3), add_zero]
        exact le_add_of_nonneg_of_le (le_max_right _ _) (max_le_max_right 0 (by linarith))
      · rw [max_eq_left (sub_nonneg.mpr ht2), max_eq_left (sub_nonneg.mpr ht3)]
        linarith [le_max_left (x₂ + y₂ - t) (0 : ℝ), le_max_right (x₁ + y₁ - t) (0 : ℝ)]
  · rw [max_eq_left (sub_nonneg.mpr ht1), max_eq_left (sub_nonneg.mpr (by linarith)),
      max_eq_left (sub_nonneg.mpr (by linarith)), max_eq_left (sub_nonneg.mpr (by linarith))]
    linarith

private lemma integrable_sum_copulaCoupling (D : Copula) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2) (copulaCoupling D μ ν) := by
  have hc := isCoupling_copulaCoupling D μ ν
  exact ((integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp
    (by rwa [← Measure.fst, hc.fst_eq])).add
    ((integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (by rwa [← Measure.snd, hc.snd_eq]))

private lemma integrable_max_add_const {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsFiniteMeasure P] {f : X → ℝ} (hf : Integrable f P) (c : ℝ) :
    Integrable (fun x ↦ max (f x + c) 0) P := by
  refine Integrable.mono' (hf.norm.add (integrable_const |c|))
    (hf.aestronglyMeasurable.add_const c |>.sup aestronglyMeasurable_const)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
    max_le_iff]
  exact ⟨by linarith [le_abs_self (f x), le_abs_self c], add_nonneg (abs_nonneg _) (abs_nonneg _)⟩

private lemma integrable_max_sub_copulaCoupling (D : Copula) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ max (p.1 + p.2 - t) 0) (copulaCoupling D μ ν) := by
  simpa [sub_eq_add_neg] using integrable_max_add_const (integrable_sum_copulaCoupling D hμ hν) (-t)

/-- Best- and worst-case dependence bounds for bivariate portfolio Expected Shortfall
(`Section \ref{sect:4}`): under fixed integrable marginals `μ` and `ν`, `ES_α(X + Y)` is
minimized at the countermonotonic copula `W₂` and maximized at the comonotone copula `M₂`. -/
theorem expectedShortfall_copulaCoupling_bounds {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (C : Copula) :
    expectedShortfall ((copulaCoupling Copula.frechetLower μ ν).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) α ≤
        expectedShortfall ((copulaCoupling C μ ν).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) α ∧
      expectedShortfall ((copulaCoupling C μ ν).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) α ≤
        expectedShortfall
          ((copulaCoupling Copula.frechetUpper μ ν).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) α := by
  let sumP : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  have hsum_meas : Measurable sumP := measurable_fst.add measurable_snd
  have hprob (D : Copula) : IsProbabilityMeasure ((copulaCoupling D μ ν).map sumP) :=
    (Measure.isProbabilityMeasure_map_iff hsum_meas.aemeasurable).mpr inferInstance
  have hint_id (D : Copula) : Integrable id ((copulaCoupling D μ ν).map sumP) :=
    (integrable_map_measure aestronglyMeasurable_id hsum_meas.aemeasurable).mpr
      (integrable_sum_copulaCoupling D hμ hν)
  have hru_mono (D₁ D₂ : Copula) (hD : D₁ ≤ D₂) (t : ℝ) :
      rockafellarUryasevObj ((copulaCoupling D₁ μ ν).map sumP) α t ≤
        rockafellarUryasevObj ((copulaCoupling D₂ μ ν).map sumP) α t := by
    have hru_eq (D : Copula) : rockafellarUryasevObj ((copulaCoupling D μ ν).map sumP) α t =
        t + (1 - α)⁻¹ * ∫ p, max (p.1 + p.2 - t) 0 ∂(copulaCoupling D μ ν) := by
      rw [rockafellarUryasevObj_apply, integral_map hsum_meas.aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ max (x - t) 0).aestronglyMeasurable]
    rw [hru_eq D₁, hru_eq D₂]
    have hcont : Continuous (Function.uncurry fun x y : ℝ ↦ max (x + y - t) 0) := by
      change Continuous fun p : ℝ × ℝ ↦ max (p.1 + p.2 - t) 0; fun_prop
    have hint_le := integral_copulaCoupling_mono hD hcont (isSupermodular2D_max_add_sub t)
      (integrable_max_sub_copulaCoupling D₁ hμ hν t) (integrable_max_sub_copulaCoupling D₂ hμ hν t)
      ⟨0, 0, by simpa [sub_eq_add_neg] using integrable_max_add_const hμ (0 - t),
        by simpa [zero_add, sub_eq_add_neg] using integrable_max_add_const hν (-t)⟩
    linarith [mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (sub_pos.mpr hα.2).le)]
  let _ := hprob Copula.frechetLower; let _ := hprob C; let _ := hprob Copula.frechetUpper
  refine ⟨?_, ?_⟩
  · set tC := valueAtRisk ((copulaCoupling C μ ν).map sumP) α
    exact (expectedShortfall_le_rockafellarUryasevObj (hint_id Copula.frechetLower) hα tC).trans
      ((hru_mono Copula.frechetLower C (copula_frechetLower_le C) tC).trans_eq
        (rockafellarUryasevObj_valueAtRisk (hint_id C) hα))
  · set tM := valueAtRisk ((copulaCoupling Copula.frechetUpper μ ν).map sumP) α
    exact (expectedShortfall_le_rockafellarUryasevObj (hint_id C) hα tM).trans
      ((hru_mono C Copula.frechetUpper (copula_le_frechetUpper C) tM).trans_eq
        (rockafellarUryasevObj_valueAtRisk (hint_id Copula.frechetUpper) hα))

/-- Nonnegative-weighted basket call payoff `Φ(x, y) = max(w₁ x + w₂ y - K, 0)` is
2D supermodular (`Section \ref{sect:4}` option pricing under dependence uncertainty). -/
theorem isSupermodular2D_basketCallPayoff {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (K : ℝ) :
    IsSupermodular2D (fun x y : ℝ ↦ max (w₁ * x + w₂ * y - K) 0) := by
  simpa using (isSupermodular2D_max_add_sub K).comp_monotone
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hw₁) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hw₂)

/-- Best- and worst-case option price bounds for basket call payoffs under dependence
uncertainty (`Section \ref{sect:4}`). -/
theorem basketCallOption_copulaFunctional_bounds {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (K : ℝ) (C : Copula)
    (hgW : Integrable (fun p : ℝ × ℝ ↦ max (w₁ * p.1 + w₂ * p.2 - K) 0)
      (copulaCoupling Copula.frechetLower μ ν))
    (hgC : Integrable (fun p : ℝ × ℝ ↦ max (w₁ * p.1 + w₂ * p.2 - K) 0)
      (copulaCoupling C μ ν))
    (hgM : Integrable (fun p : ℝ × ℝ ↦ max (w₁ * p.1 + w₂ * p.2 - K) 0)
      (copulaCoupling Copula.frechetUpper μ ν))
    (hslice : ∃ x₀ y₀ : ℝ,
      Integrable (fun x ↦ max (w₁ * x + w₂ * y₀ - K) 0) μ ∧
      Integrable (fun y ↦ max (w₁ * x₀ + w₂ * y - K) 0) ν) :
    (∫ u in (0 : ℝ)..1, max (w₁ * μ.quantile u + w₂ * ν.quantile (1 - u) - K) 0) =
        copulaFunctional μ ν (fun p ↦ max (w₁ * p.1 + w₂ * p.2 - K) 0) Copula.frechetLower ∧
      copulaFunctional μ ν (fun p ↦ max (w₁ * p.1 + w₂ * p.2 - K) 0) Copula.frechetLower ≤
        copulaFunctional μ ν (fun p ↦ max (w₁ * p.1 + w₂ * p.2 - K) 0) C ∧
      copulaFunctional μ ν (fun p ↦ max (w₁ * p.1 + w₂ * p.2 - K) 0) C ≤
        copulaFunctional μ ν (fun p ↦ max (w₁ * p.1 + w₂ * p.2 - K) 0) Copula.frechetUpper ∧
      copulaFunctional μ ν (fun p ↦ max (w₁ * p.1 + w₂ * p.2 - K) 0) Copula.frechetUpper =
        ∫ u in (0 : ℝ)..1, max (w₁ * μ.quantile u + w₂ * ν.quantile u - K) 0 := by
  have hant : IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ max (w₁ * x 0 + w₂ * x 1 - K) 0) := by
    rw [isDeltaAntitonicTop_two_iff_isSupermodular2D]
    simpa using isSupermodular2D_basketCallPayoff hw₁ hw₂ K
  exact copulaFunctional_frechetLower_le_and_le_frechetUpper (by fun_prop) hant C hgW hgC hgM hslice

/-- Indicator payoff `g(x, y) = 𝟙_{x < y}` for the probability of stochastic superiority
`ℙ(X < Y)` (`Section \ref{sect:4}`). -/
def stochSuperiorityPayoff (p : ℝ × ℝ) : ℝ := Set.indicator {q : ℝ × ℝ | q.1 < q.2} 1 p

/-- Definitional unfolding of `stochSuperiorityPayoff`. -/
theorem stochSuperiorityPayoff_def (p : ℝ × ℝ) :
    stochSuperiorityPayoff p = Set.indicator {q : ℝ × ℝ | q.1 < q.2} 1 p := (rfl)

/-- Pointwise evaluation of `stochSuperiorityPayoff`. -/
@[simp, grind =] theorem stochSuperiorityPayoff_apply (p : ℝ × ℝ) :
    stochSuperiorityPayoff p = Set.indicator {q : ℝ × ℝ | q.1 < q.2} 1 p := (rfl)

/-- Stochastic superiority probability representation `ℙ(X < Y) = 𝔼[𝟙_{X < Y}]`
(`Section \ref{sect:4}`). -/
theorem probReal_lt_eq_integral_stochSuperiorityPayoff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    P.real {ω : Ω | X ω < Y ω} = ∫ ω, stochSuperiorityPayoff (X ω, Y ω) ∂P := by
  rw [show (fun ω ↦ stochSuperiorityPayoff (X ω, Y ω)) = Set.indicator {ω : Ω | X ω < Y ω} 1 by
      ext ω; simp [stochSuperiorityPayoff_apply, Set.indicator_apply],
    integral_indicator_one (measurableSet_lt hX hY)]

/-- Copula functional representation of stochastic superiority `ℙ_C(X < Y)`
(`Section \ref{sect:4}`). -/
theorem copulaFunctional_stochSuperiorityPayoff_eq (μ ν : Measure ℝ) (C : Copula) :
    copulaFunctional μ ν stochSuperiorityPayoff C =
      (copulaCoupling C μ ν).real {p : ℝ × ℝ | p.1 < p.2} := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hst : stochSuperiorityPayoff = Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 := rfl
  rw [copulaFunctional_def, ← integral_copulaCoupling C μ ν
    (by rw [hst]; exact (measurable_const.indicator hmeas).aestronglyMeasurable),
    hst, integral_indicator_one hmeas]

/-- Under equal marginals `μ = ν`, the comonotone copula `M₂` yields zero probability of strict
stochastic superiority `ℙ_{M₂}(X < Y) = 0` (`Section \ref{sect:4}`). -/
theorem copulaFunctional_stochSuperiorityPayoff_frechetUpper_self (μ : Measure ℝ) :
    copulaFunctional μ μ stochSuperiorityPayoff Copula.frechetUpper = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hst : stochSuperiorityPayoff = Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 := rfl
  have hq : Measurable (fun p : ℝ × ℝ ↦ (μ.quantile p.1, μ.quantile p.2)) :=
    (μ.measurable_quantile.comp measurable_fst).prodMk (μ.measurable_quantile.comp measurable_snd)
  rw [copulaFunctional_frechetUpper μ μ
    (by rw [hst]; exact ((measurable_const.indicator hmeas).comp hq).aestronglyMeasurable), hst]
  simp

end Papers.arxiv_2607_26256

end

end
