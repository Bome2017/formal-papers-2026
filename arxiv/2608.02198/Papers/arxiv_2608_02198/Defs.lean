/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.C2DistanceFunction
public import PaperLib.Analysis.Viscosity.EllipticComparison
public import PaperLib.Analysis.Viscosity.OrderedEigenvalue
public import PaperLib.Analysis.Viscosity.Perron
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Core Definitions, Operators, and Structural Properties (`arXiv:2608.02198`)

Shared definitions, canonical operators, boundary conditions, constants, and structural invariance
properties for the formalization of Isabeau Birindelli, Giulio Galise, and Hitoshi Ishii,
*Balance between degenerate elliptic operators and coercive Hamiltonians* (`arXiv:2608.02198`).

## Main declarations

* `eigVal`, `eigOp`, `scaledEigOp`, `generalOp`, `weightedSubTopOp`: the degenerate elliptic
  operators $-\lambda_i(D^2 u) + |Du|^p + \gamma u - f(x)$ and their generalizations on
  `EuclideanSpace ℝ (Fin N)`.
* `IsAdmissibleOperator`: positively $1$-homogeneous, degenerate elliptic, Lipschitz operators
  satisfying conditions (F0)–(F2).
* `IsDirichletSolution`, `TendsToInfinityOnBoundary`, `IsBlowUpSolution`, `HasInteriorSphereAt`,
  `IsRadialOn`: boundary-value problem formulations and geometric conditions.
* `radialGamma`, `radialGammaMin`, `radialGammaArgmin`, `radEigOp`: one-dimensional radial
  reductions and algebraic thresholds.
* `integralConst`, `ergodicThreshold`, `blowUpExp`, `blowUpRateFn`, `blowUpRateConst`:
  the integral constant $\int_0^\infty (1 + t^p)^{-1}\,dt$, generalized ergodic threshold
  $\mu_i^*(\Omega, f)$, and exact boundary blow-up profile constants.
* `comparison_eigOp_proper`, `comparison_eigOp_strict`,
  `existsUnique_dirichlet_eigOp_of_barriers`: specializations of elliptic comparison and Perron
  existence to `eigOp`.

## Source correspondence

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`):
* Section 1 (*Notations and preliminaries*, `\label{F0}`–`\label{F2}`): `eigOp`,
  `IsAdmissibleOperator`,
  `IsDirichletSolution`, `TendsToInfinityOnBoundary`, `IsBlowUpSolution`, `HasInteriorSphereAt`.
* Section 3:
  `radialGamma`, `radialGammaMin`, `weightedSubTopOp`, `radEigOp`.
* Section 5:
  `integralConst`, `ergodicThreshold`, `blowUpExp`, `blowUpRateFn`, `blowUpRateConst`,
  `radialGammaMin_lt_integralConst_pow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open Filter MeasureTheory Metric Set Topology
open scoped Gradient InnerProductSpace

/-! ### Section 1: Ordered-Eigenvalue Operators and Structural Properties -/

section Operators

variable {N : ℕ}

/-- The $i$-th nondecreasingly ordered eigenvalue of a linear operator on
`EuclideanSpace ℝ (Fin N)`. -/
def eigVal (i : Fin N)
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ :=
  Viscosity.orderedEig (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i X

/-- Unfolding equality for `eigVal`. -/
theorem eigVal_def (i : Fin N)
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    eigVal i X = Viscosity.orderedEig (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i X := by
  rw [eigVal]

/-- The main degenerate elliptic operator
$F(x, r, q, X) = -\lambda_i(X) + |q|^p + \gamma r - f(x)$ on `EuclideanSpace ℝ (Fin N)`. -/
def eigOp (i : Fin N) (p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ :=
  -eigVal i X + ‖q‖ ^ p + γ * r - f x

/-- Unfolding equality for `eigOp`. -/
theorem eigOp_def (i : Fin N) (p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    eigOp i p γ f = fun x r q X ↦ -eigVal i X + ‖q‖ ^ p + γ * r - f x := by
  funext x r q X; rw [eigOp]

/-- Pointwise evaluation of `eigOp`. -/
@[simp, grind =]
theorem eigOp_apply (i : Fin N) (p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    eigOp i p γ f x r q X = -eigVal i X + ‖q‖ ^ p + γ * r - f x := by
  rw [eigOp]

/-- The general operator $F_{\mathrm{gen}}(x, r, q, X) = -F(X) + b |q|^p + \gamma r - f(x)$. -/
def generalOp
    (F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ)
    (b p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ :=
  -F X + b * ‖q‖ ^ p + γ * r - f x

/-- Unfolding equality for `generalOp`. -/
theorem generalOp_def
    (F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ)
    (b p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    generalOp F b p γ f = fun x r q X ↦ -F X + b * ‖q‖ ^ p + γ * r - f x := by
  funext x r q X; rw [generalOp]

/-- Pointwise evaluation of `generalOp`. -/
@[simp, grind =]
theorem generalOp_apply
    (F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ)
    (b p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    generalOp F b p γ f x r q X = -F X + b * ‖q‖ ^ p + γ * r - f x := by
  rw [generalOp]

/-- The scaled eigenvalue operator $-a \lambda_i(X) + b |q|^p + \gamma r - f(x)$. -/
def scaledEigOp (i : Fin N) (a b p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ :=
  generalOp (fun X ↦ a * eigVal i X) b p γ f x r q X

/-- Pointwise evaluation of `scaledEigOp`. -/
@[simp, grind =]
theorem scaledEigOp_apply (i : Fin N) (a b p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    scaledEigOp i a b p γ f x r q X = -(a * eigVal i X) + b * ‖q‖ ^ p + γ * r - f x := by
  rw [scaledEigOp, generalOp_apply]

/-- `eigOp` is the unit-coefficient special case of `scaledEigOp`. -/
theorem scaledEigOp_one_one (i : Fin N) (p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    scaledEigOp i 1 1 p γ f = eigOp i p γ f := by
  funext x r q X; simp

/-- Weighted partial sum of the sub-top eigenvalues $-\sum_{j < N - 1} a_j \lambda_j(X)
+ |q|^p - f(x)$. -/
def weightedSubTopOp (a : Fin N → ℝ) (p : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (_r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ :=
  -(∑ j : Fin N with j.1 + 1 < N, a j * eigVal j X) + ‖q‖ ^ p - f x

/-- Pointwise evaluation of `weightedSubTopOp`. -/
@[simp, grind =]
theorem weightedSubTopOp_apply (a : Fin N → ℝ) (p : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    weightedSubTopOp a p f x r q X =
      -(∑ j : Fin N with j.1 + 1 < N, a j * eigVal j X) + ‖q‖ ^ p - f x := by
  rw [weightedSubTopOp]

/-- An operator $F$ on linear endomorphisms of $\mathbb{R}^N$ is admissible with Lipschitz constant
$a$ if on symmetric operators it is positively $1$-homogeneous, degenerate elliptic (monotone in
the Loewner order), and $a$-Lipschitz in the operator norm. -/
def IsAdmissibleOperator (a : ℝ)
    (F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ∀ X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
    X.IsSymmetric → F (t • X) = t * F X) ∧
  (∀ X Y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
    X.IsSymmetric → Y.IsSymmetric →
    (∀ v, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → F X ≤ F Y) ∧
  (∀ X Y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
    X.IsSymmetric → Y.IsSymmetric → |F X - F Y| ≤ a * ‖X - Y‖)

/-- Unfolding equivalence for `IsAdmissibleOperator`. -/
@[simp, grind =]
theorem isAdmissibleOperator_iff (a : ℝ)
    (F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ) :
    IsAdmissibleOperator a F ↔
      (∀ t : ℝ, 0 ≤ t → ∀ X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
        X.IsSymmetric → F (t • X) = t * F X) ∧
      (∀ X Y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
        X.IsSymmetric → Y.IsSymmetric →
        (∀ v, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → F X ≤ F Y) ∧
      (∀ X Y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
        X.IsSymmetric → Y.IsSymmetric → |F X - F Y| ≤ a * ‖X - Y‖) := by
  rw [IsAdmissibleOperator]

/-- For any $a \ge 0$ and $i \in \mathrm{Fin}\,N$, the scaled ordered-eigenvalue operator
$X \mapsto a \lambda_i(X)$ is admissible with Lipschitz constant $a$. -/
theorem isAdmissibleOperator_scaled_eigVal {a : ℝ} (ha : 0 ≤ a) (i : Fin N) :
    IsAdmissibleOperator a (fun X ↦ a * eigVal i X) := by
  rw [isAdmissibleOperator_iff]
  refine ⟨fun t ht X _ ↦ ?_, fun X Y _ _ hle ↦ ?_, fun X Y _ _ ↦ ?_⟩
  · rw [eigVal_def, eigVal_def, Viscosity.orderedEig_smul_nonneg _ i ht]; ring
  · exact mul_le_mul_of_nonneg_left
      (by rw [eigVal_def, eigVal_def]; exact Viscosity.orderedEig_mono _ i hle) ha
  · rw [← mul_sub, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left
      (by rw [eigVal_def, eigVal_def]; exact Viscosity.abs_orderedEig_sub_le_norm _ i X Y) ha

/-- `eigOp i p γ f` is degenerate elliptic in the sense of `TauCeti.PDE.IsDegenerateElliptic`. -/
theorem isDegenerateElliptic_eigOp (i : Fin N) (p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    TauCeti.PDE.IsDegenerateElliptic (eigOp i p γ f) := by
  rw [TauCeti.PDE.isDegenerateElliptic_iff]
  intro x r q X Y _ _ hle
  simp only [eigOp_apply]
  have h := Viscosity.orderedEig_mono (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i hle
  linarith [eigVal_def i X, eigVal_def i Y]

/-- `generalOp F b p γ f` is degenerate elliptic whenever `F` is monotone on symmetric
operators. -/
theorem isDegenerateElliptic_generalOp
    {F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ}
    (hF : ∀ X Y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
      X.IsSymmetric → Y.IsSymmetric →
      (∀ v, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → F X ≤ F Y)
    (b p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    TauCeti.PDE.IsDegenerateElliptic (generalOp F b p γ f) := by
  rw [TauCeti.PDE.isDegenerateElliptic_iff]
  intro x r q X Y hX hY hle
  simp only [generalOp_apply]
  linarith [hF X Y hX hY hle]

/-- `eigOp i p γ f` is continuous on $\Omega \times \mathbb{R} \times \mathbb{R}^N \times
\mathcal{L}(\mathbb{R}^N)$ whenever $p > 0$ and $f$ is continuous on $\Omega$. -/
theorem continuousOn_eigOp {Ω : Set (EuclideanSpace ℝ (Fin N))} (i : Fin N) {p : ℝ} (hp : 0 < p)
    (γ : ℝ) {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f Ω) :
    ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) ×
          (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
        eigOp i p γ f q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ) := by
  have h1 : Continuous
      (fun q : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) ×
          (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
        -eigVal i q.2.2.2 + ‖q.2.2.1‖ ^ p + γ * q.2.1) := by
    have heig : Continuous (fun X ↦ eigVal i X) := by
      simpa [eigVal] using
        Viscosity.continuous_orderedEig (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i
    have hpow : Continuous (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ p) :=
      Continuous.rpow_const continuous_norm fun _ ↦ Or.inr hp.le
    exact ((heig.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).neg.add
      (hpow.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).add
      (continuous_const.mul (continuous_fst.comp continuous_snd))
  have h2 : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) ×
          (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦ f q.1)
      (Ω ×ˢ Set.univ) :=
    hf.comp continuous_fst.continuousOn (fun _ h ↦ h.1)
  have hsub := h1.continuousOn.sub h2
  exact hsub.congr fun q _ ↦ by simp [eigOp_apply]

/-- The principal part $(q, X) \mapsto -\lambda_i(X) + |q|^p$ is continuous for $p > 0$. -/
theorem continuous_eigPrincipal (i : Fin N) {p : ℝ} (hp : 0 < p) :
    Continuous (fun q : EuclideanSpace ℝ (Fin N) ×
        (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
      -eigVal i q.2 + ‖q.1‖ ^ p) := by
  have heig : Continuous (fun X ↦ eigVal i X) := by
    simpa [eigVal] using
      Viscosity.continuous_orderedEig (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i
  have hpow : Continuous (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ p) :=
    Continuous.rpow_const continuous_norm fun _ ↦ Or.inr hp.le
  exact (heig.comp continuous_snd).neg.add (hpow.comp continuous_fst)

/-- The principal part $(q, X) \mapsto -\lambda_i(X) + |q|^p$ is degenerate elliptic. -/
theorem isDegenerateElliptic_eigPrincipal (i : Fin N) (p : ℝ) :
    TauCeti.PDE.IsDegenerateElliptic
      (fun (_ : EuclideanSpace ℝ (Fin N)) (_ : ℝ) (q : EuclideanSpace ℝ (Fin N))
          (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
        -eigVal i X + ‖q‖ ^ p) := by
  rw [TauCeti.PDE.isDegenerateElliptic_iff]
  intro _ _ q X Y _ _ hle
  have h := Viscosity.orderedEig_mono (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i hle
  linarith [eigVal_def i X, eigVal_def i Y]

end Operators

/-! ### Section 2: Boundary Value Problems, Blow-Up, and Geometric Conditions -/

section BoundaryProblems

variable {N : ℕ}

/-- A continuous viscosity solution $u \in C(\overline\Omega)$ to the homogeneous Dirichlet problem
$-\lambda_i(D^2 u) + |Du|^p + \gamma u = f(x)$ in $\Omega$, $u = 0$ on $\partial\Omega$. -/
def IsDirichletSolution (Ω : Set (EuclideanSpace ℝ (Fin N))) (i : Fin N) (p γ : ℝ)
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧
    Viscosity.IsSolutionOn Ω (eigOp i p γ f) u ∧
    ∀ x ∈ frontier Ω, u x = 0

/-- Unfolding equivalence for `IsDirichletSolution`. -/
@[simp, grind =]
theorem isDirichletSolution_iff {Ω : Set (EuclideanSpace ℝ (Fin N))} {i : Fin N} {p γ : ℝ}
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsDirichletSolution Ω i p γ f u ↔
      ContinuousOn u (closure Ω) ∧
        Viscosity.IsSolutionOn Ω (eigOp i p γ f) u ∧
        ∀ x ∈ frontier Ω, u x = 0 := by
  rw [IsDirichletSolution]

/-- A function $u$ blows up uniformly on $\partial\Omega$: $\lim_{d(x) \to 0} u(x) = +\infty$. -/
def TendsToInfinityOnBoundary (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ M : ℝ, ∃ δ > 0, ∀ x ∈ Ω, Metric.infDist x (frontier Ω) < δ → M ≤ u x

/-- Unfolding equivalence for `TendsToInfinityOnBoundary`. -/
@[simp, grind =]
theorem tendsToInfinityOnBoundary_iff {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    TendsToInfinityOnBoundary Ω u ↔
      ∀ M : ℝ, ∃ δ > 0, ∀ x ∈ Ω, Metric.infDist x (frontier Ω) < δ → M ≤ u x := by
  rw [TendsToInfinityOnBoundary]

/-- Filter characterization of `TendsToInfinityOnBoundary`: if $u$ blows up on $\partial\Omega$,
then $u(x) \to +\infty$ as $x \to x_0$ inside $\Omega$ for every $x_0 \in \partial\Omega$. -/
theorem TendsToInfinityOnBoundary.tendsto_atTop_of_mem_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : TendsToInfinityOnBoundary Ω u) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ frontier Ω) :
    Tendsto u (𝓝[Ω] x₀) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨δ, hδ, hM⟩ := h M
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ), self_mem_nhdsWithin] with
    x hxb hxΩ
  refine hM x hxΩ ?_
  calc Metric.infDist x (frontier Ω) ≤ dist x x₀ := Metric.infDist_le_dist_of_mem hx₀
    _ < δ := by simpa [Metric.mem_ball] using hxb

/-- A continuous viscosity solution $u \in C(\Omega)$ to the boundary blow-up problem
$-\lambda_i(D^2 u) + |Du|^p + \gamma u = f(x)$ in $\Omega$, $u = +\infty$ on $\partial\Omega$. -/
def IsBlowUpSolution (Ω : Set (EuclideanSpace ℝ (Fin N))) (i : Fin N) (p γ : ℝ)
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn u Ω ∧
    Viscosity.IsSolutionOn Ω (eigOp i p γ f) u ∧
    TendsToInfinityOnBoundary Ω u

/-- Unfolding equivalence for `IsBlowUpSolution`. -/
@[simp, grind =]
theorem isBlowUpSolution_iff {Ω : Set (EuclideanSpace ℝ (Fin N))} {i : Fin N} {p γ : ℝ}
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsBlowUpSolution Ω i p γ f u ↔
      ContinuousOn u Ω ∧
        Viscosity.IsSolutionOn Ω (eigOp i p γ f) u ∧
        TendsToInfinityOnBoundary Ω u := by
  rw [IsBlowUpSolution]

/-- An open set $\Omega \subseteq \mathbb{R}^N$ satisfies the interior sphere condition at
$x_0 \in \partial\Omega$ if there exists an open ball $B_R(y_0) \subseteq \Omega$ with
$x_0 \in \partial B_R(y_0)$. -/
def HasInteriorSphereAt (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (x₀ : EuclideanSpace ℝ (Fin N)) : Prop :=
  x₀ ∈ frontier Ω ∧
    ∃ (y₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ),
      0 < R ∧ Metric.ball y₀ R ⊆ Ω ∧ x₀ ∈ Metric.sphere y₀ R

/-- Unfolding equivalence for `HasInteriorSphereAt`. -/
@[simp, grind =]
theorem hasInteriorSphereAt_iff {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} :
    HasInteriorSphereAt Ω x₀ ↔
      x₀ ∈ frontier Ω ∧
        ∃ (y₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ),
          0 < R ∧ Metric.ball y₀ R ⊆ Ω ∧ x₀ ∈ Metric.sphere y₀ R := by
  rw [HasInteriorSphereAt]

/-- A function $u$ is radial around $y_0$ on $\Omega$ if $u(x) = U(\|x - y_0\|)$ for some profile
$U : \mathbb{R} \to \mathbb{R}$ and all $x \in \Omega$. -/
def IsRadialOn (y₀ : EuclideanSpace ℝ (Fin N)) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ U : ℝ → ℝ, ∀ x ∈ Ω, u x = U ‖x - y₀‖

/-- Unfolding equivalence for `IsRadialOn`. -/
@[simp, grind =]
theorem isRadialOn_iff {y₀ : EuclideanSpace ℝ (Fin N)} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsRadialOn y₀ Ω u ↔ ∃ U : ℝ → ℝ, ∀ x ∈ Ω, u x = U ‖x - y₀‖ := by
  rw [IsRadialOn]

end BoundaryProblems

/-! ### Section 3: Radial Reductions, Integral Constant, and Thresholds -/

section Thresholds

/-- The radial auxiliary function $\gamma(r, z) = -z / r + |z|^p$. -/
def radialGamma (p r z : ℝ) : ℝ :=
  -z / r + |z| ^ p

/-- Unfolding equality for `radialGamma`. -/
@[simp, grind =]
theorem radialGamma_def (p r z : ℝ) : radialGamma p r z = -z / r + |z| ^ p := by
  rw [radialGamma]

/-- The sharp minimum value $\min_{z \in \mathbb{R}} \gamma(r, z) = -(p - 1) / (p r)^{p/(p-1)}$. -/
def radialGammaMin (p r : ℝ) : ℝ :=
  -(p - 1) / (p * r) ^ (p / (p - 1))

/-- Unfolding equality for `radialGammaMin`. -/
theorem radialGammaMin_def (p r : ℝ) :
    radialGammaMin p r = -(p - 1) / (p * r) ^ (p / (p - 1)) := by
  rw [radialGammaMin]

/-- The minimizing slope $z_{\min}(r) = (p r)^{-1/(p-1)}$. -/
def radialGammaArgmin (p r : ℝ) : ℝ :=
  (1 / (p * r)) ^ (1 / (p - 1))

/-- Unfolding equality for `radialGammaArgmin`. -/
theorem radialGammaArgmin_def (p r : ℝ) :
    radialGammaArgmin p r = (1 / (p * r)) ^ (1 / (p - 1)) := by
  rw [radialGammaArgmin]

/-- Evaluation of `radialGamma` at `radialGammaArgmin`. -/
theorem radialGamma_argmin {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    radialGamma p r (radialGammaArgmin p r) = radialGammaMin p r := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpr : 0 < p * r := mul_pos hp0 hr
  have hz_pos : 0 < radialGammaArgmin p r := by
    rw [radialGammaArgmin_def]; positivity
  rw [radialGamma_def, abs_of_pos hz_pos, radialGammaMin_def]
  have hz_eq : radialGammaArgmin p r = (p * r) ^ (-(1 / (p - 1))) := by
    rw [radialGammaArgmin_def, one_div, Real.inv_rpow hpr.le, ← Real.rpow_neg hpr.le]
  have hz_pow : (radialGammaArgmin p r) ^ p = (p * r) ^ (-(p / (p - 1))) := by
    rw [hz_eq, ← Real.rpow_mul hpr.le]
    congr 1; ring
  have hz_div : radialGammaArgmin p r / r = p * (p * r) ^ (-(p / (p - 1))) := by
    rw [hz_eq]
    calc (p * r) ^ (-(1 / (p - 1))) / r
        = p * ((p * r) ^ (-(1 / (p - 1))) / (p * r)) := by field_simp [hp0.ne', hr.ne']
      _ = p * ((p * r) ^ (-(1 / (p - 1))) * (p * r) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ = p * (p * r) ^ (-(1 / (p - 1)) + (-1 : ℝ)) := by
          rw [← Real.rpow_add hpr]
      _ = p * (p * r) ^ (-(p / (p - 1))) := by
          congr 2; field_simp [hp1.ne']; ring
  have hneg : (p * r) ^ (-(p / (p - 1))) = ((p * r) ^ (p / (p - 1)))⁻¹ :=
    Real.rpow_neg hpr.le _
  rw [neg_div, hz_div, hz_pow, hneg]
  ring

/-- Global lower bound $\gamma(r, z) \ge -(p - 1) / (p r)^{p/(p-1)}$ for all $z \in \mathbb{R}$,
$p > 1$, $r > 0$ (by Young's inequality). -/
theorem radialGammaMin_le_radialGamma {p r : ℝ} (hp : 1 < p) (hr : 0 < r) (z : ℝ) :
    radialGammaMin p r ≤ radialGamma p r z := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hconj : p.HolderConjugate (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    field_simp [hp0.ne', hp1.ne']
    ring
  set a : ℝ := p ^ (1 / p) * |z|
  set b : ℝ := p ^ (-(1 / p)) / r
  have ha : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hp0.le _) (abs_nonneg z)
  have hb : 0 ≤ b := div_nonneg (Real.rpow_nonneg hp0.le _) hr.le
  have hy := Real.young_inequality_of_nonneg ha hb hconj
  have hab : a * b = |z| / r := by
    simp only [a, b]
    calc p ^ (1 / p) * |z| * (p ^ (-(1 / p)) / r)
        = (p ^ (1 / p) * p ^ (-(1 / p))) * (|z| / r) := by ring
      _ = p ^ (1 / p + -(1 / p)) * (|z| / r) := by rw [← Real.rpow_add hp0]
      _ = |z| / r := by simp
  have hap : a ^ p / p = |z| ^ p := by
    simp only [a]
    rw [Real.mul_rpow (Real.rpow_nonneg hp0.le _) (abs_nonneg z), ← Real.rpow_mul hp0.le,
      one_div_mul_cancel hp0.ne', Real.rpow_one, mul_div_cancel_left₀ _ hp0.ne']
  have hbq : b ^ (p / (p - 1)) / (p / (p - 1)) = (p - 1) / (p * r) ^ (p / (p - 1)) := by
    simp only [b]
    rw [Real.div_rpow (Real.rpow_nonneg hp0.le _) hr.le, ← Real.rpow_mul hp0.le,
      Real.mul_rpow hp0.le hr.le]
    have hexp : -(1 / p) * (p / (p - 1)) = -(1 / (p - 1)) := by field_simp [hp0.ne', hp1.ne']
    have hexp2 : p * p ^ (1 / (p - 1)) = p ^ (p / (p - 1)) := by
      conv_rhs => rw [show p / (p - 1) = 1 + 1 / (p - 1) by field_simp [hp1.ne']; ring]
      rw [Real.rpow_add hp0, Real.rpow_one]
    rw [hexp, Real.rpow_neg hp0.le, ← hexp2]
    have h1p : 0 < p ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hp0 _
    have h2r : 0 < r ^ (p / (p - 1)) := Real.rpow_pos_of_pos hr _
    field_simp [hp0.ne', hp1.ne', h1p.ne', h2r.ne']
  rw [hab, hap, hbq] at hy
  have hz_le : z / r ≤ |z| / r := div_le_div_of_nonneg_right (le_abs_self z) hr.le
  rw [radialGammaMin_def, radialGamma_def, neg_div, neg_div]
  linarith

/-- One-dimensional radial eigenvalue operator $\bar\lambda_i(r, x, y)$. -/
def radEigOp {N : ℕ} (i : Fin N) (r x y : ℝ) : ℝ :=
  if 1 < N then
    if i.1 = 0 then min x (y / r)
    else if i.1 + 1 = N then max x (y / r)
    else y / r
  else x

/-- Unfolding equality for `radEigOp`. -/
theorem radEigOp_def {N : ℕ} (i : Fin N) (r x y : ℝ) :
    radEigOp i r x y =
      if 1 < N then
        if i.1 = 0 then min x (y / r)
        else if i.1 + 1 = N then max x (y / r)
        else y / r
      else x := by
  rw [radEigOp]

/-- For $N \ge 2$ and $i = 0$ ($\lambda_1$), `radEigOp` equals $\min(x, y/r)$. -/
@[simp]
theorem radEigOp_first {N : ℕ} (hN : 1 < N) (r x y : ℝ) :
    radEigOp (⟨0, by omega⟩ : Fin N) r x y = min x (y / r) := by
  simp [radEigOp_def, hN]

/-- For $N \ge 2$ and $i = N - 1$ ($\lambda_N$), `radEigOp` equals $\max(x, y/r)$. -/
@[simp]
theorem radEigOp_last {N : ℕ} (hN : 1 < N) (r x y : ℝ) :
    radEigOp (⟨N - 1, by omega⟩ : Fin N) r x y = max x (y / r) := by
  have h1 : N - 1 ≠ 0 := by omega
  have h2 : N - 1 + 1 = N := by omega
  simp [radEigOp_def, hN, h1, h2]

/-- For $1 < i_{\mathrm{paper}} < N$ (i.e. `0 < i.1 ∧ i.1 + 1 < N`), `radEigOp` equals $y / r$. -/
theorem radEigOp_middle {N : ℕ} {i : Fin N} (h0 : 0 < i.1) (hN : i.1 + 1 < N) (r x y : ℝ) :
    radEigOp i r x y = y / r := by
  have h1 : 1 < N := by omega
  have h2 : i.1 ≠ 0 := by omega
  have h3 : i.1 + 1 ≠ N := by omega
  simp [radEigOp_def, h1, h2, h3]

/-- For any sub-top index `i.1 + 1 < N`, `radEigOp i r x y ≤ y / r`. -/
theorem radEigOp_le_div {N : ℕ} {i : Fin N} (hi : i.1 + 1 < N) (r x y : ℝ) :
    radEigOp i r x y ≤ y / r := by
  have h1 : 1 < N := by omega
  have h3 : i.1 + 1 ≠ N := by omega
  by_cases h0 : i.1 = 0
  · simp [radEigOp_def, h1, h0]
  · simp [radEigOp_def, h1, h0, h3]

/-- The integral constant $I_p = \int_0^{+\infty} \frac{dt}{1 + t^p}$ for $p > 1$. -/
def integralConst (p : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (1 + t ^ p)⁻¹

/-- Unfolding equality for `integralConst`. -/
theorem integralConst_def (p : ℝ) :
    integralConst p = ∫ t in Set.Ioi (0 : ℝ), (1 + t ^ p)⁻¹ := by
  rw [integralConst]

/-- Integrability of $(1 + t^p)^{-1}$ on $(0, \infty)$ for $p > 1$. -/
theorem integrableOn_inv_one_add_rpow {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ ↦ (1 + t ^ p)⁻¹) (Set.Ioi 0) volume := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases h : t ≤ 1
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t ^ p)⁻¹) (Set.Icc 0 1) := by
      refine ContinuousOn.inv₀ (continuousOn_const.add ?_) fun t ht ↦ ?_
      · exact (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith)).continuousOn
      · linarith [Real.rpow_nonneg ht.1 p]
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-p)) (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) zero_lt_one
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.inv₀ (continuousOn_const.add ?_) fun t ht ↦ ?_
      · exact (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith)).continuousOn
      · linarith [Real.rpow_nonneg (le_trans zero_le_one (le_of_lt ht)) p]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hpos : 0 < t ^ p := Real.rpow_pos_of_pos ht0 p
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), Real.rpow_neg ht0.le]
      exact inv_anti₀ hpos (by linarith)

/-- Positivity of `integralConst p` for $p > 1$. -/
theorem integralConst_pos {p : ℝ} (hp : 1 < p) : 0 < integralConst p := by
  have hint := integrableOn_inv_one_add_rpow hp
  have hsub : (1 / 2 : ℝ) ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ := by
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ (1 + t ^ p)⁻¹ := fun t ht ↦ by
      have htp : t ^ p ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
      have hpos : 0 < 1 + t ^ p := by linarith [Real.rpow_nonneg ht.1.le p]
      rw [one_div]; exact inv_anti₀ hpos (by linarith)
    calc (1 / 2 : ℝ) = ∫ _ in Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ) := by simp
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ :=
        setIntegral_mono_on (integrableOn_const (by simp))
          (hint.mono_set (fun t ht ↦ ht.1)) measurableSet_Ioc hle
  have hmono : ∫ t in Set.Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ ≤ integralConst p := by
    rw [integralConst_def]
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall fun t ht ↦ ht.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.mpr (by linarith [Real.rpow_nonneg ht.le p])
  linarith

/-- For $1 < p \le 2$, $\int_0^{+\infty} (1 + t^p)^{-1}\,dt \ge \frac{2 + \pi}{4} > 1$. -/
theorem one_lt_integralConst_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    1 < integralConst p := by
  have hint := integrableOn_inv_one_add_rpow hp1
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases h : t ≤ 1
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hadd : integralConst p =
      (∫ t in Set.Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹) +
      (∫ t in Set.Ioi (1 : ℝ), (1 + t ^ p)⁻¹) := by
    rw [integralConst_def, hsplit,
      setIntegral_union hdisj measurableSet_Ioi
        (hint.mono_set fun _ h ↦ h.1) (hint.mono_set fun _ h ↦ lt_trans zero_lt_one h)]
  have hpart1 : (1 / 2 : ℝ) ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ := by
    calc (1 / 2 : ℝ) = ∫ _ in Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ) := by simp
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ :=
        setIntegral_mono_on (integrableOn_const (by simp))
          (hint.mono_set fun _ h ↦ h.1) measurableSet_Ioc fun t ht ↦ by
            have htp : t ^ p ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
            rw [one_div]; exact inv_anti₀ (by linarith [Real.rpow_nonneg ht.1.le p]) (by linarith)
  have hint2 : IntegrableOn (fun t : ℝ ↦ (1 + t ^ (2 : ℕ))⁻¹) (Set.Ioi 1) volume := by
    have h := integrableOn_inv_one_add_rpow (by norm_num : (1 : ℝ) < 2)
    refine (h.mono_set fun _ ht ↦ lt_trans zero_lt_one ht).congr_fun (fun t _ ↦ ?_)
      measurableSet_Ioi
    simp
  have hpart2 : (∫ t in Set.Ioi (1 : ℝ), (1 + t ^ (2 : ℕ))⁻¹) ≤
      ∫ t in Set.Ioi (1 : ℝ), (1 + t ^ p)⁻¹ := by
    refine setIntegral_mono_on hint2 (hint.mono_set fun _ h ↦ lt_trans zero_lt_one h)
      measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have hpow : t ^ p ≤ t ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hp2
    rw [Real.rpow_two] at hpow
    exact inv_anti₀ (by linarith [Real.rpow_nonneg (le_trans zero_le_one ht1) p]) (by linarith)
  have harctan : ∫ t in Set.Ioi (1 : ℝ), (1 + t ^ (2 : ℕ))⁻¹ = Real.pi / 4 := by
    have hlim : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := (1 : ℝ)) (f := Real.arctan) (f' := fun t ↦ (1 + t ^ (2 : ℕ))⁻¹)
      (fun t _ ↦ by simpa only [one_div] using Real.hasDerivAt_arctan t) hint2 hlim
    rw [hftc, Real.arctan_one]; ring
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith

/-- Strict sharpness inequality for the integral constant:
$(p - 1) / p^{p/(p-1)} < I_p^{p/(p-1)}$ for $p \in (1, 2]$. -/
theorem radialGammaMin_lt_integralConst_pow {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    (p - 1) / p ^ (p / (p - 1)) < (integralConst p) ^ (p / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  have hI : 1 < integralConst p := one_lt_integralConst_of_le_two hp1 hp2
  have hbase : (p - 1) ^ ((p - 1) / p) / p < 1 := by
    have h1 : (p - 1) ^ ((p - 1) / p) ≤ 1 :=
      Real.rpow_le_one hp1'.le (by linarith) (by positivity)
    rw [div_lt_one hp0]; linarith
  have hlt : (p - 1) ^ ((p - 1) / p) / p < integralConst p := lt_trans hbase hI
  have hpos_lhs : 0 ≤ (p - 1) ^ ((p - 1) / p) / p := by positivity
  have hpow := Real.rpow_lt_rpow hpos_lhs hlt (by positivity : 0 < p / (p - 1))
  have hlhs : ((p - 1) ^ ((p - 1) / p) / p) ^ (p / (p - 1)) =
      (p - 1) / p ^ (p / (p - 1)) := by
    rw [Real.div_rpow (Real.rpow_nonneg hp1'.le _) hp0.le, ← Real.rpow_mul hp1'.le]
    have hmul : (p - 1) / p * (p / (p - 1)) = 1 := by field_simp [hp0.ne', hp1'.ne']
    rw [hmul, Real.rpow_one]
  rwa [hlhs] at hpow

/-- The generalized ergodic threshold $\mu_i^*(\Omega, f)$ defined as the infimum of
$\mu \in \mathbb{R}$ admitting a continuous viscosity subsolution $\varphi \in C(\overline\Omega)$
to $-\lambda_i(D^2 \varphi) + |D\varphi|^p \le f + \mu$ in $\Omega$. -/
def ergodicThreshold {N : ℕ} (i : Fin N) (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  sInf {μ : ℝ | ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContinuousOn φ (closure Ω) ∧
      Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun x ↦ f x + μ)) φ}

/-- Unfolding equality for `ergodicThreshold`. -/
theorem ergodicThreshold_def {N : ℕ} (i : Fin N) (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    ergodicThreshold i p Ω f =
      sInf {μ : ℝ | ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContinuousOn φ (closure Ω) ∧
          Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun x ↦ f x + μ)) φ} := by
  rw [ergodicThreshold]

/-- The boundary blow-up exponent $\gamma(p) = (2 - p) / (p - 1)$ for $p \in (1, 2]$. -/
def blowUpExp (p : ℝ) : ℝ :=
  (2 - p) / (p - 1)

/-- Unfolding equality for `blowUpExp`. -/
theorem blowUpExp_def (p : ℝ) : blowUpExp p = (2 - p) / (p - 1) := by
  rw [blowUpExp]

/-- The algebraic blow-up profile function $h_\gamma(t)$ associated with $p \in (1, 2]$. -/
def blowUpRateFn (p t : ℝ) : ℝ :=
  let γ := blowUpExp p
  if γ > 0 then -γ * (γ + 1) * t + (γ * |t|) ^ p else -t + t ^ 2

/-- Unfolding equality for `blowUpRateFn`. -/
theorem blowUpRateFn_def (p t : ℝ) :
    blowUpRateFn p t =
      let γ := blowUpExp p
      if γ > 0 then -γ * (γ + 1) * t + (γ * |t|) ^ p else -t + t ^ 2 := by
  rw [blowUpRateFn]

/-- The minimizer $t_{\min}(p)$ of $h_\gamma(t)$ on $\mathbb{R}$. -/
def blowUpRateMinArg (p : ℝ) : ℝ :=
  let γ := blowUpExp p
  if γ > 0 then γ⁻¹ * ((γ + 1) / p) ^ (1 / (p - 1)) else 1 / 2

/-- Unfolding equality for `blowUpRateMinArg`. -/
theorem blowUpRateMinArg_def (p : ℝ) :
    blowUpRateMinArg p =
      let γ := blowUpExp p
      if γ > 0 then γ⁻¹ * ((γ + 1) / p) ^ (1 / (p - 1)) else 1 / 2 := by
  rw [blowUpRateMinArg]

/-- The unique blow-up rate constant $C_L > t_{\min}(p)$ solving $h_\gamma(C_L) = L$
for $L \ge 0$. -/
def blowUpRateConst (p L : ℝ) : ℝ :=
  sSup {t : ℝ | blowUpRateMinArg p < t ∧ blowUpRateFn p t ≤ L}

/-- Unfolding equality for `blowUpRateConst`. -/
theorem blowUpRateConst_def (p L : ℝ) :
    blowUpRateConst p L = sSup {t : ℝ | blowUpRateMinArg p < t ∧ blowUpRateFn p t ≤ L} := by
  rw [blowUpRateConst]

end Thresholds

/-! ### Section 4: Invariance, Comparison, and Perron Specializations for `eigOp` -/

section Specializations

variable {N : ℕ}

/-- Translation invariance for viscosity subsolutions of `eigOp`. -/
theorem isSubsolutionOn_eigOp_comp_add {Ω : Set (EuclideanSpace ℝ (Fin N))} (i : Fin N)
    (p γ : ℝ) {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hsub : Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) u)
    (a : EuclideanSpace ℝ (Fin N)) :
    Viscosity.IsSubsolutionOn ((· + a) ⁻¹' Ω) (eigOp i p γ (fun x ↦ f (x + a)))
      (fun x ↦ u (x + a)) :=
  (Viscosity.isSubsolutionOn_comp_add (F := eigOp i p γ f) a).mpr hsub

/-- Orthogonal invariance for viscosity subsolutions of `eigOp`. -/
theorem isSubsolutionOn_eigOp_comp_linearIsometryEquiv {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (i : Fin N) (p γ : ℝ) {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hsub : Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) u)
    (U : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    Viscosity.IsSubsolutionOn (U ⁻¹' Ω) (eigOp i p γ (fun x ↦ f (U x))) (fun x ↦ u (U x)) := by
  have h := (Viscosity.isSubsolutionOn_comp_linearIsometryEquiv (F := eigOp i p γ f) U).mpr hsub
  refine h.congr (fun x _ r q X ↦ ?_) (fun _ _ ↦ rfl)
  simp only [eigOp_apply, eigVal_def, LinearIsometryEquiv.norm_map]
  have hU :
      ((U.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L X ∘L
        (U.symm.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) =
      U.toLinearIsometry.toContinuousLinearMap ∘L X ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap := by
    ext v; rfl
  rw [hU, Viscosity.orderedEig_conj_linearIsometryEquiv]

/-- Orthogonal invariance for viscosity solutions of `eigOp`. -/
theorem isSolutionOn_eigOp_comp_linearIsometryEquiv {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (i : Fin N) (p γ : ℝ) {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hsol : Viscosity.IsSolutionOn Ω (eigOp i p γ f) u)
    (U : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    Viscosity.IsSolutionOn (U ⁻¹' Ω) (eigOp i p γ (fun x ↦ f (U x))) (fun x ↦ u (U x)) := by
  refine ⟨isSubsolutionOn_eigOp_comp_linearIsometryEquiv i p γ hsol.1 U, ?_⟩
  have h := (Viscosity.isSupersolutionOn_comp_linearIsometryEquiv (F := eigOp i p γ f) U).mpr
    hsol.2
  refine h.congr (fun x _ r q X ↦ ?_) (fun _ _ ↦ rfl)
  simp only [eigOp_apply, eigVal_def, LinearIsometryEquiv.norm_map]
  have hU :
      ((U.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L X ∘L
        (U.symm.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) =
      U.toLinearIsometry.toContinuousLinearMap ∘L X ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap := by
    ext v; rfl
  rw [hU, Viscosity.orderedEig_conj_linearIsometryEquiv]

/-- Comparison principle for proper `eigOp` ($\gamma > 0$) between USC subsolutions and
LSC supersolutions on a bounded open domain $\Omega \subseteq \mathbb{R}^N$. -/
theorem comparison_eigOp_proper {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (i : Fin N)
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    {f u v : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f Ω)
    (hu_usc : UpperSemicontinuousOn u (closure Ω)) (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_sub : Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) u)
    (hv_sup : Viscosity.IsSupersolutionOn Ω (eigOp i p γ f) v)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x :=
  Viscosity.comparison_of_proper_elliptic hΩ_open hΩ_bdd
    (G := fun q X ↦ -eigVal i X + ‖q‖ ^ p)
    (continuous_eigPrincipal i hp) (isDegenerateElliptic_eigPrincipal i p)
    hγ hf hu_usc hv_lsc hu_sub hv_sup hbdry

/-- Strict comparison principle for `eigOp` ($\gamma = 0$) between a strict USC subsolution
and an LSC supersolution on a bounded open domain $\Omega \subseteq \mathbb{R}^N$. -/
theorem comparison_eigOp_strict {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (i : Fin N)
    {p η : ℝ} (hp : 0 < p) (hη : 0 < η)
    {f u v : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f Ω)
    (hu_usc : UpperSemicontinuousOn u (closure Ω)) (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_sub : Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun x ↦ f x - η)) u)
    (hv_sup : Viscosity.IsSupersolutionOn Ω (eigOp i p 0 f) v)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  have hu' : Viscosity.IsSubsolutionOn Ω
      (fun x _ q X ↦ (-eigVal i X + ‖q‖ ^ p) - f x + η) u :=
    hu_sub.congr (fun x _ r q X ↦ by simp [eigOp_apply]; ring) (fun _ _ ↦ rfl)
  have hv' : Viscosity.IsSupersolutionOn Ω
      (fun x _ q X ↦ (-eigVal i X + ‖q‖ ^ p) - f x) v :=
    hv_sup.congr (fun x _ r q X ↦ by simp [eigOp_apply]) (fun _ _ ↦ rfl)
  exact Viscosity.comparison_of_strict_subsolution hΩ_open hΩ_bdd
    (G := fun q X ↦ -eigVal i X + ‖q‖ ^ p)
    (continuous_eigPrincipal i hp) (isDegenerateElliptic_eigPrincipal i p)
    hf hη hu_usc hv_lsc hu' hv' hbdry

/-- Perron existence and uniqueness for the Dirichlet problem for `eigOp` ($\gamma > 0$) given
continuous sub- and supersolution barriers vanishing on $\partial\Omega$. -/
theorem existsUnique_dirichlet_eigOp_of_barriers {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (i : Fin N)
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    {f uLow uHigh : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f Ω)
    (hLow_cont : ContinuousOn uLow (closure Ω)) (hHigh_cont : ContinuousOn uHigh (closure Ω))
    (hle : ∀ x ∈ closure Ω, uLow x ≤ uHigh x)
    (hLow_sub : Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) uLow)
    (hHigh_sup : Viscosity.IsSupersolutionOn Ω (eigOp i p γ f) uHigh)
    (hLow_bdry : ∀ x ∈ frontier Ω, uLow x = 0) (hHigh_bdry : ∀ x ∈ frontier Ω, uHigh x = 0) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IsDirichletSolution Ω i p γ f u ∧
      (∀ x ∈ closure Ω, uLow x ≤ u x ∧ u x ≤ uHigh x) ∧
      ∀ v : EuclideanSpace ℝ (Fin N) → ℝ,
        IsDirichletSolution Ω i p γ f v → ∀ x ∈ closure Ω, v x = u x := by
  obtain ⟨u, hu_cont, hu_sol, hu_bdry, hu_sand, hu_uniq⟩ :=
    Viscosity.existsUnique_dirichlet_solution_of_proper hΩ_open hΩ_bdd
      (G := fun q X ↦ -eigVal i X + ‖q‖ ^ p)
      (continuous_eigPrincipal i hp) (isDegenerateElliptic_eigPrincipal i p)
      hγ (g := fun _ ↦ 0) hf hLow_cont hHigh_cont hle hLow_bdry hHigh_bdry hLow_sub hHigh_sup
  exact ⟨u, ⟨hu_cont, hu_sol, hu_bdry⟩, hu_sand, fun v hv ↦ hu_uniq v hv.1 hv.2.1 hv.2.2⟩

end Specializations

end Papers.arxiv_2608_02198
