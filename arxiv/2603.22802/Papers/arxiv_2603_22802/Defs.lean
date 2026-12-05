module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Garg, "Equivalence of Finite- and
   Fixed-time Stability to Asymptotic Stability", arXiv:2603.22802,
   https://arxiv.org/abs/2603.22802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.ODE.ClarkeLieDerivative
public import PaperLib.Analysis.ODE.FilippovSolution
public import PaperLib.Analysis.ODE.FixedTimeStability
public import PaperLib.Analysis.ODE.NonsmoothLaSalle
public import PaperLib.Analysis.Real.DiniDeriv
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Shared Definitions for Finite- and Fixed-Time Stability (`arXiv:2603.22802`)

Canonical carrier abbreviations and core definitions for Kunal Garg, *"Equivalence of Finite- and
Fixed-time Stability to Asymptotic Stability"* (`arXiv:2603.22802`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_22802

open scoped Matrix

/-! ### 1. Solutions, Regularity, Derivatives, and Invariance -/

/-- Global autonomous forward solution of $\dot{x} = f(x)$ on $[0, \infty)$ (Section II). -/
abbrev IsOdeSolution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop := ODE.IsGlobalAutoODESol f x

/-- Filippov convexification
$F(x) = \bigcap_{\delta > 0} \bigcap_{\mu(N) = 0}
\overline{\mathrm{co}}\, f(B_\delta(x) \setminus N)$ (Section II). -/
noncomputable abbrev filippovRegularization {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  ODE.filippovSet MeasureTheory.volume f x

/-- Global Filippov solution starting at $t = 0$ for $\dot{x} \in F(x)$ (Section II). -/
abbrev IsFilippovSolution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop := ODE.IsFilippovSolFrom MeasureTheory.volume f 0 x

/-- Local Lipschitzness and Clarke regularity of $V : \mathbb{R}^n \to \mathbb{R}$ at $x$
(Definition 2). -/
abbrev IsClarkeRegularAt {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  VariationalAnalysis.IsLocallyLipschitzAt V x ∧ VariationalAnalysis.IsClarkeRegularAt V x

/-- Everywhere local Lipschitzness and Clarke regularity of $V : \mathbb{R}^n \to \mathbb{R}$
(Definition 2). -/
abbrev IsClarkeRegular {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x, IsClarkeRegularAt V x

/-- Extended-real upper-right Dini derivative $D^+ g(t)$ of $g : \mathbb{R} \to \mathbb{R}$
(Section II). -/
noncomputable abbrev upperRightDiniDeriv (g : ℝ → ℝ) (t : ℝ) : EReal := Real.upperRightDini g t

/-- Classical Lie derivative $L_f V(x) = \langle \nabla V(x), f(x) \rangle$ of a smooth function
$V$ along $f$ (Section II). -/
@[expose] noncomputable def smoothLieDeriv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ (gradient V x) (f x)

/-- Defining equality for `Papers.arxiv_2603_22802.smoothLieDeriv`. -/
theorem smoothLieDeriv_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothLieDeriv f V x = inner ℝ (gradient V x) (f x) := rfl

/-- Set-valued Clarke Lie derivative
$\tilde{L}_f V(x) = \{\langle \eta, f(x) \rangle : \eta \in \partial V(x)\}$ (Section II). -/
noncomputable abbrev setValuedLieDeriv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  ODE.clarkeLieDeriv f V x

/-- Uniqueness of global forward ODE solutions from every initial state $x_0 \in \mathbb{R}^n$
(Section II). -/
@[expose] def HasUniqueForwardSolutions {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ (Fin n),
    (∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x ∧ x 0 = x₀) ∧
    ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n),
      IsOdeSolution f x₁ → x₁ 0 = x₀ → IsOdeSolution f x₂ → x₂ 0 = x₀ →
      Set.EqOn x₁ x₂ (Set.Ici 0)

/-- Defining equality for `Papers.arxiv_2603_22802.HasUniqueForwardSolutions`. -/
theorem hasUniqueForwardSolutions_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    HasUniqueForwardSolutions f =
      (∀ x₀ : EuclideanSpace ℝ (Fin n),
        (∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x ∧ x 0 = x₀) ∧
        ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n),
          IsOdeSolution f x₁ → x₁ 0 = x₀ → IsOdeSolution f x₂ → x₂ 0 = x₀ →
          Set.EqOn x₁ x₂ (Set.Ici 0)) := rfl

/-- Chosen global forward solution trajectory starting at $x_0$ for a forward-unique field $f$
(Section II). -/
@[expose] noncomputable def flowOfUnique {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : HasUniqueForwardSolutions f) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℝ → EuclideanSpace ℝ (Fin n) := (hf x₀).1.choose

/-- Defining equality for `Papers.arxiv_2603_22802.flowOfUnique`. -/
theorem flowOfUnique_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : HasUniqueForwardSolutions f) (x₀ : EuclideanSpace ℝ (Fin n)) :
    flowOfUnique f hf x₀ = (hf x₀).1.choose := rfl

/-- Strong positive invariance of $S \subseteq \mathbb{R}^n$ under $\dot{x} = f(x)$ (Section II). -/
abbrev IsStronglyInvariant {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop := ODE.IsStronglyInvariant f S

/-- Largest strongly positively invariant subset $\mathcal{I}_f(A) \subseteq A$ (Section III). -/
noncomputable abbrev largestInvariantSubset {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  ODE.largestStronglyInvariantSubset f A

/-! ### 2. Stability Definitions (Definition 1) and Domain of Attraction -/

/-- Lyapunov stability of the origin for $\dot{x} = f(x)$ (Definition 1(1)). -/
@[expose] def IsLyapunovStable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
    IsOdeSolution f x → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε

theorem isLyapunovStable_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsLyapunovStable f = (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsOdeSolution f x → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) := rfl

/-- Asymptotic stability of the origin on a domain `D` containing `0` in its interior
(Definition 1(2)). -/
@[expose] def IsAsymptoticallyStableOn {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n)) ∈ interior D ∧ IsLyapunovStable f ∧
    ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 ∈ D →
      Filter.Tendsto x Filter.atTop (nhds 0)

theorem isAsymptoticallyStableOn_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    IsAsymptoticallyStableOn f D =
      ((0 : EuclideanSpace ℝ (Fin n)) ∈ interior D ∧ IsLyapunovStable f ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 ∈ D →
          Filter.Tendsto x Filter.atTop (nhds 0)) := rfl

/-- Local asymptotic stability of the origin (Definition 1(2)). -/
@[expose] def IsAsymptoticallyStable {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ D : Set (EuclideanSpace ℝ (Fin n)), IsAsymptoticallyStableOn f D

theorem isAsymptoticallyStable_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsAsymptoticallyStable f =
      (∃ D : Set (EuclideanSpace ℝ (Fin n)), IsAsymptoticallyStableOn f D) := rfl

/-- Global asymptotic stability of the origin on $\mathbb{R}^n$ (Definition 1(2)). -/
@[expose] def IsGloballyAsymptoticallyStable {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsAsymptoticallyStableOn f Set.univ

theorem isGloballyAsymptoticallyStable_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsGloballyAsymptoticallyStable f = IsAsymptoticallyStableOn f Set.univ := rfl

/-- Exponential stability of the origin on a domain `D` containing `0` in its interior
(Definition 1(3)). -/
@[expose] def IsExponentiallyStableOn {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n)) ∈ interior D ∧
    ∃ k > 0, ∃ lam > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsOdeSolution f x → x 0 ∈ D → ∀ t ≥ 0, ‖x t‖ ≤ lam * ‖x 0‖ * Real.exp (-k * t)

theorem isExponentiallyStableOn_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    IsExponentiallyStableOn f D =
      ((0 : EuclideanSpace ℝ (Fin n)) ∈ interior D ∧
        ∃ k > 0, ∃ lam > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          IsOdeSolution f x → x 0 ∈ D → ∀ t ≥ 0, ‖x t‖ ≤ lam * ‖x 0‖ * Real.exp (-k * t)) := rfl

/-- Local exponential stability of the origin (Definition 1(3)). -/
@[expose] def IsExponentiallyStable {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ D : Set (EuclideanSpace ℝ (Fin n)), IsExponentiallyStableOn f D

theorem isExponentiallyStable_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsExponentiallyStable f =
      (∃ D : Set (EuclideanSpace ℝ (Fin n)), IsExponentiallyStableOn f D) := rfl

/-- Global exponential stability of the origin on $\mathbb{R}^n$ (Definition 1(3)). -/
@[expose] def IsGloballyExponentiallyStable {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsExponentiallyStableOn f Set.univ

theorem isGloballyExponentiallyStable_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsGloballyExponentiallyStable f = IsExponentiallyStableOn f Set.univ := rfl

/-- Finite-time stability of the origin on an open neighborhood `U` of `0` (Definition 1(4)). -/
@[expose] def IsFiniteTimeStableOn {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ U ∧ IsLyapunovStable f ∧
    ∃ T : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x₀ ∈ U, 0 ≤ T x₀) ∧
      ∀ x₀ ∈ U, ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 = x₀ →
        Filter.Tendsto x (nhdsWithin (T x₀) (Set.Ici 0)) (nhds 0) ∧ ∀ t ≥ T x₀, x t = 0

theorem isFiniteTimeStableOn_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsFiniteTimeStableOn f U =
      (IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ U ∧ IsLyapunovStable f ∧
        ∃ T : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x₀ ∈ U, 0 ≤ T x₀) ∧
          ∀ x₀ ∈ U, ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 = x₀ →
            Filter.Tendsto x (nhdsWithin (T x₀) (Set.Ici 0)) (nhds 0) ∧
              ∀ t ≥ T x₀, x t = 0) := rfl

/-- Global finite-time stability of the origin on $\mathbb{R}^n$ (Definition 1(4)). -/
@[expose] def IsFiniteTimeStable {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsFiniteTimeStableOn f Set.univ

theorem isFiniteTimeStable_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsFiniteTimeStable f = IsFiniteTimeStableOn f Set.univ := rfl

/-- Global fixed-time stability of the origin on $\mathbb{R}^n$ with a uniform settling-time
bound `T_M > 0` (Definition 1(5)). -/
@[expose] def IsFixedTimeStable {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLyapunovStable f ∧ ∃ T : EuclideanSpace ℝ (Fin n) → ℝ, ∃ T_M > 0,
    (∀ x₀, 0 ≤ T x₀ ∧ T x₀ ≤ T_M) ∧
    ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsOdeSolution f x → x 0 = x₀ →
        Filter.Tendsto x (nhdsWithin (T x₀) (Set.Ici 0)) (nhds 0) ∧ ∀ t ≥ T x₀, x t = 0

theorem isFixedTimeStable_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsFixedTimeStable f =
      (IsLyapunovStable f ∧ ∃ T : EuclideanSpace ℝ (Fin n) → ℝ, ∃ T_M > 0,
        (∀ x₀, 0 ≤ T x₀ ∧ T x₀ ≤ T_M) ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          IsOdeSolution f x → x 0 = x₀ →
            Filter.Tendsto x (nhdsWithin (T x₀) (Set.Ici 0)) (nhds 0) ∧
              ∀ t ≥ T x₀, x t = 0) := rfl

/-- Domain of attraction of the origin for $\dot{x} = f(x)$. -/
@[expose] def domainOfAttraction {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x₀ | ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
    IsOdeSolution f x → x 0 = x₀ → Filter.Tendsto x Filter.atTop (nhds 0)}

@[simp] theorem mem_domainOfAttraction_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ domainOfAttraction f ↔ ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsOdeSolution f x → x 0 = x₀ → Filter.Tendsto x Filter.atTop (nhds 0) := Iff.rfl

/-! ### 3. Modified Dynamics, Spectral Conditions, and Potential (Section IV) -/

/-- Two-power norm-normalized vector field of Eq. (4) (`\eqref{eq: norm sys}`). -/
@[expose] noncomputable def normPowerField {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if x = 0 then 0 else ((‖f x‖ ^ p)⁻¹ + (‖f x‖ ^ q)⁻¹) • f x

@[simp] theorem normPowerField_zero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p q : ℝ) :
    normPowerField f p q 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp] theorem normPowerField_of_ne {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p q : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    normPowerField f p q x = ((‖f x‖ ^ p)⁻¹ + (‖f x‖ ^ q)⁻¹) • f x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Piecewise norm-normalized vector field of Eq. (5) (`\eqref{eq: norm piecewise}`). -/
@[expose] noncomputable def piecewiseNormField {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α β c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if x = 0 then 0 else if ‖f x‖ ≤ 1 then (c * (‖f x‖ ^ α)⁻¹) • f x
    else (c * (‖f x‖ ^ β)⁻¹) • f x

@[simp] theorem piecewiseNormField_zero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α β c : ℝ) :
    piecewiseNormField f α β c 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp] theorem piecewiseNormField_of_ne_of_le_one {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α β c : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hfx : ‖f x‖ ≤ 1) :
    piecewiseNormField f α β c x = (c * (‖f x‖ ^ α)⁻¹) • f x :=
  (ite_eq_right_iff.mpr fun h ↦ absurd h hx).trans (ite_eq_left_iff.mpr fun h ↦ absurd hfx h)

@[simp] theorem piecewiseNormField_of_ne_of_one_lt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α β c : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hfx : 1 < ‖f x‖) :
    piecewiseNormField f α β c x = (c * (‖f x‖ ^ β)⁻¹) • f x :=
  (ite_eq_right_iff.mpr fun h ↦ absurd h hx).trans
    (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hfx))

/-- Comparison exponent $p = \frac{2 - 2\alpha}{2 - \alpha}$ in Theorem 5 (`main.tex:497`). -/
@[expose] noncomputable def piecewiseExponentP (α : ℝ) : ℝ := (2 - 2 * α) / (2 - α)

theorem piecewiseExponentP_def (α : ℝ) :
    piecewiseExponentP α = (2 - 2 * α) / (2 - α) := rfl

/-- Comparison exponent $q = \frac{2 - 2\beta}{2 - \beta}$ in Theorem 5 (`main.tex:497`). -/
@[expose] noncomputable def piecewiseExponentQ (β : ℝ) : ℝ := (2 - 2 * β) / (2 - β)

theorem piecewiseExponentQ_def (β : ℝ) :
    piecewiseExponentQ β = (2 - 2 * β) / (2 - β) := rfl

/-- Matching scaling gain $c = \left(\frac{2 - \beta}{2 - \alpha}\right)^{1 / (p - q)}$ in
Eq. (5) (`main.tex:495`). -/
@[expose] noncomputable def piecewiseMatchConst (α β : ℝ) : ℝ :=
  ((2 - β) / (2 - α)) ^ (1 / (piecewiseExponentP α - piecewiseExponentQ β))

theorem piecewiseMatchConst_def (α β : ℝ) :
    piecewiseMatchConst α β =
      ((2 - β) / (2 - α)) ^ (1 / (piecewiseExponentP α - piecewiseExponentQ β)) := rfl

/-- Jacobian matrix $\nabla f(x)$ represented in standard Euclidean coordinates on `Fin n`. -/
@[expose] noncomputable def jacobianMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm (fderiv ℝ f x)

@[simp] theorem toEuclideanCLM_jacobianMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (jacobianMatrix f x) = fderiv ℝ f x :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).apply_symm_apply (fderiv ℝ f x)

/-- Symmetric negative Jacobian $H(x) = -(\nabla f(x) + \nabla f(x)^T)$ from Theorem 4
(`main.tex:426`). -/
@[expose] noncomputable def symNegJacobian {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  -(jacobianMatrix f x + (jacobianMatrix f x)ᵀ)

theorem symNegJacobian_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    symNegJacobian f x = -(jacobianMatrix f x + (jacobianMatrix f x)ᵀ) := rfl

/-- Half symmetric negative Jacobian $H(x) = -\frac{1}{2}(\nabla f(x) + \nabla f(x)^T)$ from
Theorem 5 (`main.tex:500`). -/
@[expose] noncomputable def halfSymNegJacobian {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  -((1 / 2 : ℝ) • (jacobianMatrix f x + (jacobianMatrix f x)ᵀ))

theorem halfSymNegJacobian_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    halfSymNegJacobian f x = -((1 / 2 : ℝ) • (jacobianMatrix f x + (jacobianMatrix f x)ᵀ)) := rfl

/-- Uniform positive-definite spectral condition `(i)` of Theorems 4 and 5: $H(x)$ is symmetric
with smallest eigenvalue uniformly bounded below by $\lambda_0 > 0$ away from the origin. -/
@[expose] def IsUniformPosDefSpectral {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (lam₀ : ℝ) : Prop :=
  ∃ (hn : 1 ≤ n), 0 < lam₀ ∧ ∀ x ≠ 0, ∃ hH : (H x).IsHermitian,
    lam₀ ≤ hH.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, by simp; omega⟩

theorem isUniformPosDefSpectral_def {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (lam₀ : ℝ) :
    IsUniformPosDefSpectral H lam₀ =
      (∃ (hn : 1 ≤ n), 0 < lam₀ ∧ ∀ x ≠ 0, ∃ hH : (H x).IsHermitian,
        lam₀ ≤ hH.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, by simp; omega⟩) := rfl

/-- Uniform positive-semidefinite spectral condition `(ii)` of Theorems 4 and 5: $H(x)$ is PSD
with constant zero-eigenvalue multiplicity, kernel orthogonal to $f(x)$, and second-smallest
eigenvalue uniformly at least $\lambda_0 > 0$. -/
@[expose] def IsUniformSecondEigOrthogonalKernel {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) : Prop :=
  ∃ (hn : 2 ≤ n), 0 < lam₀ ∧ (∀ x, (H x).IsHermitian) ∧ (∀ x ≠ 0, (H x).PosSemidef) ∧
    (∃ m : ℕ, 1 ≤ m ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (hH : (H x).IsHermitian),
      Fintype.card {k : Fin (Fintype.card (Fin n)) // hH.eigenvalues₀ k = 0} = m) ∧
    (∀ x v, Matrix.toEuclideanLin (H x) v = 0 → inner ℝ (f x) v = 0) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (hH : (H x).IsHermitian),
      lam₀ ≤ hH.eigenvalues₀ ⟨Fintype.card (Fin n) - 2, by simp; omega⟩)

theorem isUniformSecondEigOrthogonalKernel_def {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) :
    IsUniformSecondEigOrthogonalKernel H f lam₀ =
      (∃ (hn : 2 ≤ n), 0 < lam₀ ∧ (∀ x, (H x).IsHermitian) ∧ (∀ x ≠ 0, (H x).PosSemidef) ∧
        (∃ m : ℕ, 1 ≤ m ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (hH : (H x).IsHermitian),
          Fintype.card {k : Fin (Fintype.card (Fin n)) // hH.eigenvalues₀ k = 0} = m) ∧
        (∀ x v, Matrix.toEuclideanLin (H x) v = 0 → inner ℝ (f x) v = 0) ∧
        (∀ (x : EuclideanSpace ℝ (Fin n)) (hH : (H x).IsHermitian),
          lam₀ ≤ hH.eigenvalues₀ ⟨Fintype.card (Fin n) - 2, by simp; omega⟩)) := rfl

/-- Negative gradient field predicate: $f = -\nabla U$ everywhere for some scalar potential $U$. -/
@[expose] def IsGradientField {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ U : EuclideanSpace ℝ (Fin n) → ℝ, ∀ x, HasGradientAt U (-f x) x

theorem isGradientField_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsGradientField f = (∃ U : EuclideanSpace ℝ (Fin n) → ℝ, ∀ x, HasGradientAt U (-f x) x) :=
  rfl

/-- Radial line-integral potential $V(x) = -\int_0^1 \langle f(s x), x \rangle\,ds$ used in
Theorem 5 (`main.tex:512`). -/
@[expose] noncomputable def lineIntegralPotential {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := -∫ s in (0 : ℝ)..1, inner ℝ (f (s • x)) x

theorem lineIntegralPotential_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    lineIntegralPotential f x = -∫ s in (0 : ℝ)..1, inner ℝ (f (s • x)) x := rfl

@[simp] theorem lineIntegralPotential_zero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    lineIntegralPotential f 0 = 0 := by simp [lineIntegralPotential]

end Papers.arxiv_2603_22802
