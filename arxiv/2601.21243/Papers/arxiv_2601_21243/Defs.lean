module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Tyler Summers, Iman Shames, "Solving the Offline and Online Min-Max Problem of
   Non-smooth Submodular-Concave Functions: A Zeroth-Order Approach", arXiv:2601.21243 (v5),
   https://arxiv.org/abs/2601.21243. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.IsStrictlyPositiveOnCube.Basic
public import PaperLib.Optimization.Combinatorial.Greedy
public import PaperLib.Optimization.Combinatorial.LovaszExtension
public import PaperLib.Optimization.FirstOrder.StochasticVI
public import PaperLib.Optimization.Minimax.SaddleOperator
public import PaperLib.Optimization.NonsmoothOptimization.GaussianSmoothing
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Order.Lattice.Submodular

import PaperLib.Optimization.Combinatorial.SubmodularSampling

/-!
# Core Definitions for Zeroth-Order Submodular-Concave Minimax Optimization

Canonical carriers, Lovász extensions, saddle points, duality and restricted gaps, structural
assumptions, greedy chain subgradients, and the offline/online zeroth-order extragradient (`ZO-EG`)
algorithm from Farzin–Pun–Braun–Summers–Shames (`arXiv:2601.21243v5`).

## Main declarations

* `unitHypercube`, `indicatorLp`, `levelSet`: $[0,1]^n \subset \mathbb{R}^n$, `{0,1}`-indicators
  in `EuclideanSpace ℝ (Fin n)`, and threshold level sets $\{i \in [n] \mid t < x_i\}$.
* `setFnLovasz`, `lovaszKernel`: shifted Lovász extension `f ∅ + lovaszExtension f x` matching
  the paper's convex-combination definition on $[0,1]^n$ and agreeing with `f` at vertices.
* `IsDiscreteSaddlePoint`, `discretePhiBar`, `discretePhiUnder`, `discreteDualityGap`,
  `IsEpsSaddlePoint`, `discreteRestrictedGap`, `lovaszDualityGap`, `lovaszRestrictedGap`,
  `tauDualityGap`: saddle points and discrete/continuous/random-threshold gaps.
* `IsSubmodularConcave`, `IsLipschitzInSecond`: submodular-concave and $y$-Lipschitz hypotheses.
* `canonicalGreedySubgrad`, `zoegOracle`, `zoegSmoothField`, `zoegStepMeasure`, `zoegMeasure`,
  `zoegOnlineStates`: canonical measurable greedy subgradient selector and `ZO-EG` trajectory over
  the infinite product standard Gaussian probability space.
* `onlineDualityGap`, `onlineRestrictedGap`, `lovaszOnlineDualityGap`, `lovaszOnlineRestrictedGap`,
  `tauOnlineDualityGap`, `pathLength`: online gaps and path length.

## Source correspondence

* `mm_subm_conc.tex` (`arXiv:2601.21243v5`):
  * `\label{def:saddle}`, `\label{eq:RG}`: `IsDiscreteSaddlePoint`,
    `discretePhiBar`, `discretePhiUnder`, `discreteDualityGap`, `IsEpsSaddlePoint`,
    `discreteRestrictedGap`.
  * `\label{def:lovae}`, `\label{assum:main}`: `setFnLovasz`,
    `lovaszKernel`, `levelSet`, `IsSubmodularConcave`.
  * `\label{def:subg}`, `\label{assum:lipsch}`:
    `canonicalGreedySubgrad`, `zoegOracle`, `zoegSmoothField`, `zoegMeasure`, `zoegOnlineStates`,
    `IsLipschitzInSecond`.
  * `\label{def:on_dp}`, `\label{eq:pathl}`: `onlineDualityGap`,
    `onlineRestrictedGap`, `pathLength`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2601_21243

/-! ### Unit hypercube, indicator vectors, and level sets -/

section Hypercube

/-- The unit hypercube $[0, 1]^n$ inside `EuclideanSpace ℝ (Fin n)`. -/
abbrev unitHypercube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  PaperLib.MeasureTheory.unitHypercube n

theorem mem_unitHypercube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitHypercube n ↔ ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1 :=
  PaperLib.MeasureTheory.mem_unitHypercube_iff

theorem zero_mem_unitHypercube (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitHypercube n :=
  mem_unitHypercube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩

theorem nonempty_unitHypercube (n : ℕ) : (unitHypercube n).Nonempty :=
  PaperLib.MeasureTheory.nonempty_unitHypercube n

theorem convex_unitHypercube (n : ℕ) : Convex ℝ (unitHypercube n) :=
  PaperLib.MeasureTheory.convex_unitHypercube n

theorem isClosed_unitHypercube (n : ℕ) : IsClosed (unitHypercube n) :=
  PaperLib.MeasureTheory.isClosed_unitHypercube n

theorem isComplete_unitHypercube (n : ℕ) : IsComplete (unitHypercube n) :=
  (isClosed_unitHypercube n).isComplete

theorem isCompact_unitHypercube (n : ℕ) : IsCompact (unitHypercube n) :=
  PaperLib.MeasureTheory.isCompact_unitHypercube n

/-- `{0, 1}`-characteristic vector of `S : Finset (Fin n)` inside `EuclideanSpace ℝ (Fin n)`. -/
def indicatorLp {n : ℕ} (S : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0)

theorem indicatorLp_def {n : ℕ} (S : Finset (Fin n)) :
    indicatorLp S = WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0) := (rfl)

theorem indicatorLp_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    indicatorLp S i = if i ∈ S then 1 else 0 := (rfl)

@[simp]
theorem indicatorLp_empty (n : ℕ) : indicatorLp (∅ : Finset (Fin n)) = 0 := by
  ext i
  simp [indicatorLp_apply]

theorem indicatorLp_mem_unitHypercube {n : ℕ} (S : Finset (Fin n)) :
    indicatorLp S ∈ unitHypercube n := by
  rw [mem_unitHypercube_iff]
  intro i
  rw [indicatorLp_apply]
  by_cases hi : i ∈ S <;> simp [hi]

/-- Upper threshold level set $S_\tau = \{i \in [n] \mid x_i > \tau\}$. -/
noncomputable def levelSet {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ t < x i)

theorem levelSet_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    levelSet x t = Finset.univ.filter (fun i : Fin n ↦ t < x i) := (rfl)

@[simp]
theorem mem_levelSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} {i : Fin n} :
    i ∈ levelSet x t ↔ t < x i := by
  simp [levelSet_def]

end Hypercube

/-! ### Shifted Lovász extension matching the paper's convex-combination definition -/

section LovaszDef

/-- The Lovász extension of `f : Finset (Fin n) → ℝ` shifted by `f ∅` so that
`setFnLovasz f (indicatorLp S) = f S` for every `S : Finset (Fin n)`, matching `\label{eq:eqle1}`
and `\label{eq:eqle2}` even when `f ∅ ≠ 0`. -/
noncomputable def setFnLovasz {n : ℕ} (f : Finset (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f ∅ + lovaszExtension f (WithLp.ofLp x)

theorem setFnLovasz_def {n : ℕ} (f : Finset (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    setFnLovasz f x = f ∅ + lovaszExtension f (WithLp.ofLp x) := (rfl)

@[simp]
theorem setFnLovasz_zero {n : ℕ} (f : Finset (Fin n) → ℝ) :
    setFnLovasz f (0 : EuclideanSpace ℝ (Fin n)) = f ∅ := by
  rw [setFnLovasz_def]
  change f ∅ + lovaszExtension f (0 : Fin n → ℝ) = f ∅
  rw [lovaszExtension_zero, add_zero]

@[simp]
theorem setFnLovasz_indicator {n : ℕ} (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    setFnLovasz f (indicatorLp S) = f S := by
  rw [setFnLovasz_def]
  change f ∅ + lovaszExtension f (fun e ↦ if e ∈ S then 1 else 0) = f S
  rw [lovaszExtension_indicator, add_sub_cancel]

theorem setFnLovasz_eq_sub_const {n : ℕ} (f : Finset (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    setFnLovasz f x = f ∅ + lovaszExtension (fun S ↦ f S - f ∅) (WithLp.ofLp x) := by
  rw [setFnLovasz_def, lovaszExtension_sub_const_left]

/-- Lovász extension $f^L(x, y)$ of $f : 2^{[n]} \times \mathbb{R}^m \to \mathbb{R}$ with
respect to its first argument. -/
noncomputable def lovaszKernel {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  setFnLovasz (fun S ↦ f S y) x

theorem lovaszKernel_def {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    lovaszKernel f x y = setFnLovasz (fun S ↦ f S y) x := (rfl)

@[simp]
theorem lovaszKernel_indicator {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    lovaszKernel f (indicatorLp S) y = f S y :=
  setFnLovasz_indicator (fun T ↦ f T y) S

@[simp]
theorem lovaszKernel_zero_left {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    lovaszKernel f 0 y = f ∅ y :=
  setFnLovasz_zero (fun T ↦ f T y)

end LovaszDef

/-! ### Saddle points and duality / restricted gaps -/

section SaddleAndGaps

/-- Discrete saddle point `(S*, y*)` of `f` on `2^{[n]} × Y`. -/
def IsDiscreteSaddlePoint {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (SStar : Finset (Fin n)) (yStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  yStar ∈ Y ∧ IsSaddlePointOn (Set.univ : Set (Finset (Fin n))) Y f SStar yStar

theorem isDiscreteSaddlePoint_def {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (SStar : Finset (Fin n)) (yStar : EuclideanSpace ℝ (Fin m)) :
    IsDiscreteSaddlePoint Y f SStar yStar =
      (yStar ∈ Y ∧ IsSaddlePointOn (Set.univ : Set (Finset (Fin n))) Y f SStar yStar) := (rfl)

theorem isDiscreteSaddlePoint_iff {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {SStar : Finset (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)} :
    IsDiscreteSaddlePoint Y f SStar yStar ↔
      yStar ∈ Y ∧ ∀ (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin m)), y ∈ Y →
        f SStar y ≤ f SStar yStar ∧ f SStar yStar ≤ f S yStar := by
  rw [isDiscreteSaddlePoint_def]
  refine ⟨fun ⟨hy, h⟩ ↦ ⟨hy, fun S y hy' ↦ ⟨h SStar trivial y hy', h S trivial yStar hy⟩⟩,
    fun ⟨hy, h⟩ ↦ ⟨hy, fun S _ y hy' ↦ (h S y hy').1.trans (h S y hy').2⟩⟩

/-- Upper envelope $\bar{\phi}(S) = \sup_{y \in \mathcal{Y}} f(S, y)$. -/
noncomputable def discretePhiBar {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (S : Finset (Fin n)) : ℝ :=
  sSup ((fun y ↦ f S y) '' Y)

theorem discretePhiBar_def {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (S : Finset (Fin n)) :
    discretePhiBar Y f S = sSup ((fun y ↦ f S y) '' Y) := (rfl)

/-- Lower envelope $\underline{\phi}(y) = \min_{S \subset [n]} f(S, y)$. -/
noncomputable def discretePhiUnder {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sInf ((fun S ↦ f S y) '' (Set.univ : Set (Finset (Fin n))))

theorem discretePhiUnder_def {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    discretePhiUnder f y = sInf ((fun S ↦ f S y) '' (Set.univ : Set (Finset (Fin n)))) := (rfl)

/-- Discrete duality gap $D(S, y) = \bar{\phi}(S) - \underline{\phi}(y)$. -/
noncomputable def discreteDualityGap {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  discretePhiBar Y f S - discretePhiUnder f y

theorem discreteDualityGap_def {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    discreteDualityGap Y f S y = discretePhiBar Y f S - discretePhiUnder f y := (rfl)

/-- Approximate $\varepsilon$-saddle point. -/
def IsEpsSaddlePoint {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  y ∈ Y ∧ discreteDualityGap Y f S y ≤ ε

theorem isEpsSaddlePoint_def {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    IsEpsSaddlePoint Y f ε S y = (y ∈ Y ∧ discreteDualityGap Y f S y ≤ ε) := (rfl)

theorem isEpsSaddlePoint_iff {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {ε : ℝ}
    {S : Finset (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    IsEpsSaddlePoint Y f ε S y ↔ y ∈ Y ∧ discreteDualityGap Y f S y ≤ ε := by rfl

/-- Discrete restricted gap $R(\bar{S}, \bar{y}) = f(\bar{S}, y^*) - f(S^*, \bar{y})$. -/
def discreteRestrictedGap {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (SStar : Finset (Fin n)) (yStar : EuclideanSpace ℝ (Fin m))
    (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f S yStar - f SStar y

theorem discreteRestrictedGap_def {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (SStar : Finset (Fin n)) (yStar : EuclideanSpace ℝ (Fin m))
    (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    discreteRestrictedGap f SStar yStar S y = f S yStar - f SStar y := (rfl)

/-- Lovász duality gap $D^L(\bar{z}) = \sup_{y \in \mathcal{Y}} f^L(\bar{x}, y) -
\inf_{x \in [0,1]^n} f^L(x, \bar{y})$. -/
noncomputable def lovaszDualityGap {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) : ℝ :=
  sSup ((fun y ↦ lovaszKernel f z.fst y) '' Y) -
    sInf ((fun x ↦ lovaszKernel f x z.snd) '' unitHypercube n)

theorem lovaszDualityGap_def {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    lovaszDualityGap Y f z =
      sSup ((fun y ↦ lovaszKernel f z.fst y) '' Y) -
        sInf ((fun x ↦ lovaszKernel f x z.snd) '' unitHypercube n) := (rfl)

/-- Lovász restricted gap $R^L(\bar{z}) = f^L(\bar{x}, y^*) - f^L(x^*, \bar{y})$. -/
noncomputable def lovaszRestrictedGap {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (zStar z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) : ℝ :=
  lovaszKernel f z.fst zStar.snd - lovaszKernel f zStar.fst z.snd

theorem lovaszRestrictedGap_def {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (zStar z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    lovaszRestrictedGap f zStar z =
      lovaszKernel f z.fst zStar.snd - lovaszKernel f zStar.fst z.snd := (rfl)

/-- Random-threshold duality gap
$D_\tau(S, y) = \sup_{y' \in \mathcal{Y}} \int_0^1 f(S(\tau), y')\,\mathrm{d}\tau -
\underline{\phi}(y)$. -/
noncomputable def tauDualityGap {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : ℝ → Finset (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup ((fun y' ↦ ∫ t in (0 : ℝ)..1, f (S t) y') '' Y) - discretePhiUnder f y

theorem tauDualityGap_def {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : ℝ → Finset (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    tauDualityGap Y f S y =
      sSup ((fun y' ↦ ∫ t in (0 : ℝ)..1, f (S t) y') '' Y) - discretePhiUnder f y := (rfl)

end SaddleAndGaps

/-! ### Structural and Lipschitz assumptions -/

section Assumptions

/-- Submodular-concave structure: $f(\cdot, y)$ is submodular for all
$y \in \mathbb{R}^m$ and $f(S, \cdot)$ is concave on $\mathbb{R}^m$ for all $S \subset [n]$. -/
def IsSubmodularConcave {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  (∀ y : EuclideanSpace ℝ (Fin m), TauCeti.IsSubmodular (fun S ↦ f S y)) ∧
    (∀ S : Finset (Fin n), ConcaveOn ℝ Set.univ (fun y ↦ f S y))

theorem isSubmodularConcave_def {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsSubmodularConcave f =
      ((∀ y : EuclideanSpace ℝ (Fin m), TauCeti.IsSubmodular (fun S ↦ f S y)) ∧
        (∀ S : Finset (Fin n), ConcaveOn ℝ Set.univ (fun y ↦ f S y))) := (rfl)

theorem isSubmodularConcave_iff {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} :
    IsSubmodularConcave f ↔
      (∀ y : EuclideanSpace ℝ (Fin m), TauCeti.IsSubmodular (fun S ↦ f S y)) ∧
        (∀ S : Finset (Fin n), ConcaveOn ℝ Set.univ (fun y ↦ f S y)) := by rfl

/-- Uniform Lipschitz continuity in the second variable. -/
def IsLipschitzInSecond {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (L0y : ℝ≥0) : Prop :=
  ∀ S : Finset (Fin n), LipschitzWith L0y (fun y ↦ f S y)

theorem isLipschitzInSecond_def {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (L0y : ℝ≥0) :
    IsLipschitzInSecond f L0y = ∀ S : Finset (Fin n), LipschitzWith L0y (fun y ↦ f S y) := (rfl)

theorem isLipschitzInSecond_iff {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0} :
    IsLipschitzInSecond f L0y ↔ ∀ S : Finset (Fin n), LipschitzWith L0y (fun y ↦ f S y) := by rfl

end Assumptions

/-! ### Greedy subgradients, Gaussian random oracle, and ZO-EG algorithm -/

section Algorithm

/-- Canonical Borel-measurable greedy subgradient selector of `setFnLovasz f` at `x`, induced by
the stable nonincreasing permutation `Tuple.sortDesc (WithLp.ofLp x)`. -/
noncomputable def canonicalGreedySubgrad {n : ℕ} (f : Finset (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (greedyVec f (Tuple.sortDesc (WithLp.ofLp x)))

theorem canonicalGreedySubgrad_def {n : ℕ} (f : Finset (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    canonicalGreedySubgrad f x =
      WithLp.toLp 2 (greedyVec f (Tuple.sortDesc (WithLp.ofLp x))) := (rfl)

theorem canonicalGreedySubgrad_apply {n : ℕ} (f : Finset (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    canonicalGreedySubgrad f x i = greedyVec f (Tuple.sortDesc (WithLp.ofLp x)) i := (rfl)

/-- Batch one-point zeroth-order saddle operator `G(z)` (`\label{eq:G_definition}`,
`\label{alg:ZOEG}` Lines 5–7): `[g_x(z), -(1/t) ∑_{i=1}^t g_{\mu_y}^i(z)]`. -/
noncomputable def zoegOracle {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2
    (canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst,
      -((t : ℝ)⁻¹ • ∑ i : Fin t,
        NonsmoothOptimization.gaussianOnePointEst
          (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i)))

theorem zoegOracle_def {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    zoegOracle f μ z u =
      WithLp.toLp 2
        (canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst,
          -((t : ℝ)⁻¹ • ∑ i : Fin t,
            NonsmoothOptimization.gaussianOnePointEst
              (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i))) := (rfl)

@[simp]
theorem zoegOracle_fst {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    (zoegOracle f μ z u).fst = canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst := (rfl)

theorem zoegOracle_snd {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    (zoegOracle f μ z u).snd =
      -((t : ℝ)⁻¹ • ∑ i : Fin t,
        NonsmoothOptimization.gaussianOnePointEst
          (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i)) := (rfl)

/-- Expected smoothed saddle operator `\hat{F}(z) = [g_x(z), -\nabla_y f_\mu^L(z)]`. -/
noncomputable def zoegSmoothField {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2
    (canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst,
      -(gradient (NonsmoothOptimization.gaussianSmoothedFun μ
        (fun y ↦ lovaszKernel f z.fst y)) z.snd))

theorem zoegSmoothField_def {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    zoegSmoothField f μ z =
      WithLp.toLp 2
        (canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst,
          -(gradient (NonsmoothOptimization.gaussianSmoothedFun μ
            (fun y ↦ lovaszKernel f z.fst y)) z.snd)) := (rfl)

@[simp]
theorem zoegSmoothField_fst {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (zoegSmoothField f μ z).fst = canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst := (rfl)

@[simp]
theorem zoegSmoothField_snd {n m : ℕ}
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (zoegSmoothField f μ z).snd =
      -(gradient (NonsmoothOptimization.gaussianSmoothedFun μ
        (fun y ↦ lovaszKernel f z.fst y)) z.snd) := (rfl)

/-- Single-iteration sample space `(u_k, \hat{u}_k)` with `t_k` standard Gaussian vectors each. -/
abbrev ZoegStepSample (m t : ℕ) : Type :=
  (Fin t → EuclideanSpace ℝ (Fin m)) × (Fin t → EuclideanSpace ℝ (Fin m))

/-- Single-iteration Gaussian product law for `(u_k, \hat{u}_k)`. -/
noncomputable def zoegStepMeasure (m t : ℕ) : Measure (ZoegStepSample m t) :=
  (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))).prod
    (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m)))

theorem zoegStepMeasure_def (m t : ℕ) :
    zoegStepMeasure m t =
      (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) := (rfl)

noncomputable scoped instance instIsProbabilityMeasureZoegStepMeasure (m t : ℕ) :
    IsProbabilityMeasure (zoegStepMeasure m t) := by
  rw [zoegStepMeasure_def]
  infer_instance

/-- Infinite-horizon probability law over `∀ k : ℕ, ZoegStepSample m (t k)` for `ZO-EG`. -/
noncomputable def zoegMeasure (m : ℕ) (t : ℕ → ℕ) : Measure (∀ k : ℕ, ZoegStepSample m (t k)) :=
  Measure.infinitePi (fun k ↦ zoegStepMeasure m (t k))

theorem zoegMeasure_def (m : ℕ) (t : ℕ → ℕ) :
    zoegMeasure m t = Measure.infinitePi (fun k ↦ zoegStepMeasure m (t k)) := (rfl)

noncomputable scoped instance instIsProbabilityMeasureZoegMeasure (m : ℕ) (t : ℕ → ℕ) :
    IsProbabilityMeasure (zoegMeasure m t) := by
  rw [zoegMeasure_def]
  infer_instance

/-- Online `ZO-EG` trajectory returning `(z_k, \hat{z}_k)` at each step
`k : ℕ`, with offline `ZO-EG` recovered by taking constant `fun _ ↦ f`. -/
noncomputable def zoegOnlineStates {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) :
    ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
  | 0 =>
    let zHat := Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
      (h1 0) z0 (zoegOracle (f 0) μ z0 (ω 0).1)
    (z0, zHat)
  | k + 1 =>
    let prev := zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω k
    let z := Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
      (h2 k) prev.1 (zoegOracle (f k) μ prev.2 (ω k).2)
    let zHat := Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
      (h1 (k + 1)) z (zoegOracle (f (k + 1)) μ z (ω (k + 1)).1)
    (z, zHat)

@[simp]
theorem zoegOnlineStates_zero_fst {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) :
    (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω 0).1 = z0 := (rfl)

@[simp]
theorem zoegOnlineStates_zero_snd {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) :
    (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω 0).2 =
      Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
        (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
        (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
        (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
        (h1 0) z0 (zoegOracle (f 0) μ z0 (ω 0).1) := (rfl)

@[simp]
theorem zoegOnlineStates_succ_fst {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) (k : ℕ) :
    (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω (k + 1)).1 =
      Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
        (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
        (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
        (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
        (h2 k) (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω k).1
        (zoegOracle (f k) μ (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω k).2 (ω k).2) :=
  (rfl)

theorem zoegOnlineStates_succ_snd {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) (k : ℕ) :
    (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω (k + 1)).2 =
      Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
        (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
        (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
        (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
        (h1 (k + 1)) (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω (k + 1)).1
        (zoegOracle (f (k + 1)) μ
          (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω (k + 1)).1 (ω (k + 1)).1) :=
  (rfl)

theorem zoegOnlineStates_fst_mem {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) (k : ℕ) :
    (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω k).1 ∈
      Optimization.prodSetLp (unitHypercube n) Y := by
  cases k with
  | zero => rw [zoegOnlineStates_zero_fst]; exact hz0
  | succ k => rw [zoegOnlineStates_succ_fst]; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _

theorem zoegOnlineStates_snd_mem {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) (k : ℕ) :
    (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω k).2 ∈
      Optimization.prodSetLp (unitHypercube n) Y := by
  cases k with
  | zero => rw [zoegOnlineStates_zero_snd]; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _
  | succ k => rw [zoegOnlineStates_succ_snd]; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _

end Algorithm

/-! ### Online duality/restricted gaps and path length -/

section OnlineDefs

/-- Online discrete duality gap $\mathrm{Dual\text{-}Gap}_N$. -/
noncomputable def onlineDualityGap {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : ℕ → Finset (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), discreteDualityGap Y (f k) (S k) (y k)

theorem onlineDualityGap_def {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : ℕ → Finset (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) (N : ℕ) :
    onlineDualityGap Y f S y N =
      ∑ k ∈ Finset.range (N + 1), discreteDualityGap Y (f k) (S k) (y k) := (rfl)

/-- Online discrete restricted gap $\mathrm{RD\text{-}Gap}_N$. -/
def onlineRestrictedGap {n m : ℕ}
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (SStar : ℕ → Finset (Fin n)) (yStar : ℕ → EuclideanSpace ℝ (Fin m))
    (S : ℕ → Finset (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), discreteRestrictedGap (f k) (SStar k) (yStar k) (S k) (y k)

theorem onlineRestrictedGap_def {n m : ℕ}
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (SStar : ℕ → Finset (Fin n)) (yStar : ℕ → EuclideanSpace ℝ (Fin m))
    (S : ℕ → Finset (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) (N : ℕ) :
    onlineRestrictedGap f SStar yStar S y N =
      ∑ k ∈ Finset.range (N + 1),
        discreteRestrictedGap (f k) (SStar k) (yStar k) (S k) (y k) := (rfl)

/-- Online Lovász duality gap $\mathrm{Dual\text{-}Gap}_N^L$. -/
noncomputable def lovaszOnlineDualityGap {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (z : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), lovaszDualityGap Y (f k) (z k)

theorem lovaszOnlineDualityGap_def {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (z : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (N : ℕ) :
    lovaszOnlineDualityGap Y f z N =
      ∑ k ∈ Finset.range (N + 1), lovaszDualityGap Y (f k) (z k) := (rfl)

/-- Online Lovász restricted gap $\mathrm{RD\text{-}Gap}_N^L$. -/
noncomputable def lovaszOnlineRestrictedGap {n m : ℕ}
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (zStar z : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), lovaszRestrictedGap (f k) (zStar k) (z k)

theorem lovaszOnlineRestrictedGap_def {n m : ℕ}
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (zStar z : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (N : ℕ) :
    lovaszOnlineRestrictedGap f zStar z N =
      ∑ k ∈ Finset.range (N + 1), lovaszRestrictedGap (f k) (zStar k) (z k) := (rfl)

/-- Online random-threshold duality gap $\mathrm{Dual\text{-}Gap}_{\tau, N}$. -/
noncomputable def tauOnlineDualityGap {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : ℕ → ℝ → Finset (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), tauDualityGap Y (f k) (S k) (y k)

theorem tauOnlineDualityGap_def {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : ℕ → ℝ → Finset (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) (N : ℕ) :
    tauOnlineDualityGap Y f S y N =
      ∑ k ∈ Finset.range (N + 1), tauDualityGap Y (f k) (S k) (y k) := (rfl)

/-- Total path length $P_N(z_0, \dots, z_N) = \sum_{i=1}^N \|z_i - z_{i-1}\|$. -/
noncomputable def pathLength {E : Type*} [SeminormedAddCommGroup E] (z : ℕ → E) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, ‖z (k + 1) - z k‖

theorem pathLength_def {E : Type*} [SeminormedAddCommGroup E] (z : ℕ → E) (N : ℕ) :
    pathLength z N = ∑ k ∈ Finset.range N, ‖z (k + 1) - z k‖ := (rfl)

end OnlineDefs

end Papers.arxiv_2601_21243
