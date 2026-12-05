module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Core Definitions for Smooth-Function Law of the Iterated Logarithm

This module defines the upper half-space domain $\mathbb{R}^{d+1}_+$, gauge functions
$\psi, \varepsilon : (0, 1] \to (0, \infty)$, the smoothness and derivative-growth classes
$\mathcal{B}_\psi$, $\mathcal{B}_{\psi,\varepsilon}$, and $\mathcal{K}_{\psi,\eta}$, the square
function $\Psi(y) = \int_y^1 \psi(t)^2 t^{-1} \, dt$, the modified function
$T(x, y) = u(x, y) - y \partial_y u(x, y) - \int_y^1 h \Delta u(x, h) \, dh$, cube averages, and
dyadic cube partitions on $[0, 1)^d$.

## Main declarations

* `Papers.«arxiv-2605.20018».UpperHalfSpaceRd`: the open upper half-space in
  `EuclideanSpace ℝ (Fin d) × ℝ`.
* `Papers.«arxiv-2605.20018».halfSpaceEquiv`: canonical continuous linear equivalence between
  `EuclideanSpace ℝ (Fin d) × ℝ` and `EuclideanSpace ℝ (Fin (d + 1))`.
* `Papers.«arxiv-2605.20018».InBClass`, `Papers.«arxiv-2605.20018».InBEClass`,
  `Papers.«arxiv-2605.20018».InKClass`: smoothness and weighted gradient/Laplacian classes.
* `Papers.«arxiv-2605.20018».squareFunctionPsi`: the square function $\Psi(y)$.
* `Papers.«arxiv-2605.20018».operatorT`: the auxiliary function $T(x, y)$ whose cube averages
  converge to a dyadic martingale.

## Source correspondence

* Section 1 (`main.tex`, lines 181–241, 293–297): definitions of $\mathbb{R}^{d+1}_+$,
  $\mathcal{B}_\psi$, $\mathcal{B}_{\psi,\varepsilon}$, gauge conditions (1.2)–(1.6), $T(x, y)$,
  and $\mathcal{K}_{\psi,\eta}$.
* Section 2 (`main.tex`, lines 400–415): cubes $Q \subset \mathbb{R}^d$ and cube averages of $T$.
* Section 3 (`main.tex`, lines 560–587): dyadic cubes $\mathcal{D}_n$ on $Q_0 = [0, 1)^d$.
-/

public section

namespace Papers.arxiv_2605_20018

open InnerProductSpace MeasureTheory Set
open scoped InnerProductSpace Laplacian

/-- Canonical continuous linear equivalence between `EuclideanSpace ℝ (Fin d) × ℝ` and
`EuclideanSpace ℝ (Fin (d + 1))`, identifying `(x, y)` with `Fin.snoc x y`. -/
noncomputable def halfSpaceEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun p ↦ WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2)
       invFun := fun v ↦ (WithLp.toLp 2 (Fin.init v.ofLp), v.ofLp (Fin.last d))
       left_inv := fun p ↦ by
         ext i
         · simp [Fin.init_snoc]
         · simp [Fin.snoc_last]
       right_inv := fun v ↦ by
         ext i
         refine Fin.lastCases ?_ ?_ i
         · simp
         · intro j
           simp [Fin.init_def]
       map_add' := fun p q ↦ by
         ext i
         simp only [WithLp.ofLp_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
         change (Fin.snoc (p.1.ofLp + q.1.ofLp) (p.2 + q.2) : Fin (d + 1) → ℝ) i =
           (Fin.snoc p.1.ofLp p.2 : Fin (d + 1) → ℝ) i +
             (Fin.snoc q.1.ofLp q.2 : Fin (d + 1) → ℝ) i
         refine Fin.lastCases ?_ ?_ i <;> simp
       map_smul' := fun c p ↦ by
         ext i
         simp only [WithLp.ofLp_smul, Pi.smul_apply, Prod.smul_def, smul_eq_mul, RingHom.id_apply]
         change (Fin.snoc (c • p.1.ofLp) (c * p.2) : Fin (d + 1) → ℝ) i =
           c * (Fin.snoc p.1.ofLp p.2 : Fin (d + 1) → ℝ) i
         refine Fin.lastCases ?_ ?_ i <;> simp } :
      (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))

theorem halfSpaceEquiv_apply_castSucc (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) (i : Fin d) :
    halfSpaceEquiv d (x, y) (Fin.castSucc i) = x i := by
  simp [halfSpaceEquiv]

theorem halfSpaceEquiv_apply_last (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    halfSpaceEquiv d (x, y) (Fin.last d) = y := by
  simp [halfSpaceEquiv]

/-- The open upper half-space $\mathbb{R}^{d+1}_+ = \{(x, y) \in \mathbb{R}^d \times \mathbb{R}
: y > 0\}$. -/
def UpperHalfSpaceRd (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | 0 < p.2}

@[simp]
theorem mem_upperHalfSpaceRd {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ UpperHalfSpaceRd d ↔ 0 < p.2 :=
  Iff.rfl

theorem isOpen_upperHalfSpaceRd (d : ℕ) : IsOpen (UpperHalfSpaceRd d) :=
  isOpen_lt continuous_const continuous_snd

/-- Transfer a function on `EuclideanSpace ℝ (Fin d) × ℝ` to `EuclideanSpace ℝ (Fin (d + 1))`
via `(halfSpaceEquiv d).symm`. -/
noncomputable def liftHalfSpace {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
  u ∘ (halfSpaceEquiv d).symm

theorem liftHalfSpace_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    liftHalfSpace u = u ∘ (halfSpaceEquiv d).symm := by
  rfl

@[simp]
theorem liftHalfSpace_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    liftHalfSpace u v = u ((halfSpaceEquiv d).symm v) := by
  rfl

/-- Vertical partial derivative $\partial_y u(x, y)$. -/
noncomputable def partialY {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  fderiv ℝ u (x, y) (0, 1)

theorem partialY_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    partialY u x y = fderiv ℝ u (x, y) (0, 1) := by
  rfl

/-- Euclidean norm of the full gradient $|\nabla u(x, y)|$ in $\mathbb{R}^{d+1}$. -/
noncomputable def gradNormHalfSpace {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  ‖fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, y))‖

theorem gradNormHalfSpace_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    gradNormHalfSpace u x y = ‖fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, y))‖ := by
  rfl

/-- Euclidean Laplacian $\Delta u(x, y)$ in $\mathbb{R}^{d+1}$. -/
noncomputable def laplacianHalfSpace {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  Δ (liftHalfSpace u) (halfSpaceEquiv d (x, y))

theorem laplacianHalfSpace_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    laplacianHalfSpace u x y = Δ (liftHalfSpace u) (halfSpaceEquiv d (x, y)) := by
  rfl

/-- Euclidean norm of the gradient of the Laplacian $|\nabla \Delta u(x, y)|$ in
$\mathbb{R}^{d+1}$. -/
noncomputable def gradLaplacianNormHalfSpace {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  ‖fderiv ℝ (Δ (liftHalfSpace u)) (halfSpaceEquiv d (x, y))‖

theorem gradLaplacianNormHalfSpace_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    gradLaplacianNormHalfSpace u x y =
      ‖fderiv ℝ (Δ (liftHalfSpace u)) (halfSpaceEquiv d (x, y))‖ := by
  rfl

/-- Gauge function positivity and non-increasing condition on `(0, 1]`. -/
def IsNonincreasingGauge (ψ : ℝ → ℝ) : Prop :=
  (∀ y ∈ Ioc (0 : ℝ) 1, 0 < ψ y) ∧ AntitoneOn ψ (Ioc (0 : ℝ) 1)

theorem isNonincreasingGauge_iff (ψ : ℝ → ℝ) :
    IsNonincreasingGauge ψ ↔
      (∀ y ∈ Ioc (0 : ℝ) 1, 0 < ψ y) ∧ AntitoneOn ψ (Ioc (0 : ℝ) 1) := by
  exact Iff.rfl

/-- Pointwise dominance $\varepsilon(y) \leq \psi(y)$ on `(0, 1]`. -/
def IsGaugeDominated (ε ψ : ℝ → ℝ) : Prop :=
  ∀ y ∈ Ioc (0 : ℝ) 1, ε y ≤ ψ y

theorem isGaugeDominated_iff (ε ψ : ℝ → ℝ) :
    IsGaugeDominated ε ψ ↔ ∀ y ∈ Ioc (0 : ℝ) 1, ε y ≤ ψ y := by
  exact Iff.rfl

/-- Integral average condition $\frac{1}{y} \int_0^y \psi(t) \, dt \leq A \psi(y)$ on `(0, 1]`. -/
def HasIntegralAverageBound (ψ : ℝ → ℝ) (A : ℝ) : Prop :=
  0 < A ∧ ∀ y ∈ Ioc (0 : ℝ) 1, IntervalIntegrable ψ volume 0 y ∧
    (1 / y) * ∫ t in (0 : ℝ)..y, ψ t ≤ A * ψ y

theorem hasIntegralAverageBound_iff (ψ : ℝ → ℝ) (A : ℝ) :
    HasIntegralAverageBound ψ A ↔
      0 < A ∧ ∀ y ∈ Ioc (0 : ℝ) 1, IntervalIntegrable ψ volume 0 y ∧
        (1 / y) * ∫ t in (0 : ℝ)..y, ψ t ≤ A * ψ y := by
  exact Iff.rfl

/-- Dyadic doubling condition $\psi(y / 2) \leq 2 A \psi(y)$ on `(0, 1]`. -/
def HasDoublingBound (ψ : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ y ∈ Ioc (0 : ℝ) 1, ψ (y / 2) ≤ 2 * A * ψ y

theorem hasDoublingBound_iff (ψ : ℝ → ℝ) (A : ℝ) :
    HasDoublingBound ψ A ↔ ∀ y ∈ Ioc (0 : ℝ) 1, ψ (y / 2) ≤ 2 * A * ψ y := by
  exact Iff.rfl

/-- Square function $\Psi(y) = \int_y^1 \frac{\psi^2(t)}{t} \, dt$ for $0 < y \leq 1$. -/
noncomputable def squareFunctionPsi (ψ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ t in y..1, ψ t ^ 2 / t

theorem squareFunctionPsi_def (ψ : ℝ → ℝ) (y : ℝ) :
    squareFunctionPsi ψ y = ∫ t in y..1, ψ t ^ 2 / t := by
  rfl

/-- The class $\mathcal{B}_\psi$ of $C^1(\mathbb{R}^{d+1}_+)$ functions satisfying
$y |\nabla u(x, y)| \leq \psi(y)$ for all $x \in \mathbb{R}^d$ and $0 < y \leq 1$. -/
def InBClass {d : ℕ} (ψ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (UpperHalfSpaceRd d) ∧
    ∀ (x : EuclideanSpace ℝ (Fin d)) {y : ℝ}, y ∈ Ioc (0 : ℝ) 1 →
      y * gradNormHalfSpace u x y ≤ ψ y

theorem inBClass_iff {d : ℕ} (ψ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    InBClass ψ u ↔ ContDiffOn ℝ 1 u (UpperHalfSpaceRd d) ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) {y : ℝ}, y ∈ Ioc (0 : ℝ) 1 →
        y * gradNormHalfSpace u x y ≤ ψ y := by
  exact Iff.rfl

/-- The class $\mathcal{B}_{\psi,\varepsilon}$ of $C^3(\mathbb{R}^{d+1}_+)$ functions in
$\mathcal{B}_\psi$ satisfying $y^3 |\nabla \Delta u(x, y)| \leq \varepsilon(y)$ for all
$x \in \mathbb{R}^d$ and $0 < y \leq 1$. -/
def InBEClass {d : ℕ} (ψ ε : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 u (UpperHalfSpaceRd d) ∧ InBClass ψ u ∧
    ∀ (x : EuclideanSpace ℝ (Fin d)) {y : ℝ}, y ∈ Ioc (0 : ℝ) 1 →
      y ^ 3 * gradLaplacianNormHalfSpace u x y ≤ ε y

theorem inBEClass_iff {d : ℕ} (ψ ε : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    InBEClass ψ ε u ↔ ContDiffOn ℝ 3 u (UpperHalfSpaceRd d) ∧ InBClass ψ u ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) {y : ℝ}, y ∈ Ioc (0 : ℝ) 1 →
        y ^ 3 * gradLaplacianNormHalfSpace u x y ≤ ε y := by
  exact Iff.rfl

/-- The class $\mathcal{K}_{\psi,\eta}$ of $C^2(\mathbb{R}^{d+1}_+)$ functions in
$\mathcal{B}_\psi$ satisfying $y^2 |\Delta u(x, y)| \leq \eta(y)$. -/
def InKClass {d : ℕ} (ψ η : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (UpperHalfSpaceRd d) ∧ InBClass ψ u ∧
    ∀ (x : EuclideanSpace ℝ (Fin d)) {y : ℝ}, y ∈ Ioc (0 : ℝ) 1 →
      y ^ 2 * |laplacianHalfSpace u x y| ≤ η y

theorem inKClass_iff {d : ℕ} (ψ η : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    InKClass ψ η u ↔ ContDiffOn ℝ 2 u (UpperHalfSpaceRd d) ∧ InBClass ψ u ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) {y : ℝ}, y ∈ Ioc (0 : ℝ) 1 →
        y ^ 2 * |laplacianHalfSpace u x y| ≤ η y := by
  exact Iff.rfl

/-- The auxiliary function
$T(x, y) = u(x, y) - y \partial_y u(x, y) - \int_y^1 h \Delta u(x, h) \, dh$. -/
noncomputable def operatorT {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  u (x, y) - y * partialY u x y - ∫ h in y..1, h * laplacianHalfSpace u x h

theorem operatorT_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    operatorT u x y =
      u (x, y) - y * partialY u x y - ∫ h in y..1, h * laplacianHalfSpace u x h := by
  rfl

/-- Closed axis-aligned cube $\prod_{j=1}^d [a_j, a_j + l]$ in `EuclideanSpace ℝ (Fin d)`. -/
def closedCubeRd {d : ℕ} (a : Fin d → ℝ) (l : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Icc (a j) (a j + l)}

@[simp]
theorem mem_closedCubeRd {d : ℕ} {a : Fin d → ℝ} {l : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCubeRd a l ↔ ∀ j : Fin d, x j ∈ Icc (a j) (a j + l) := by
  exact Iff.rfl

/-- Half-open axis-aligned cube $\prod_{j=1}^d [a_j, a_j + l)$ in `EuclideanSpace ℝ (Fin d)`. -/
def halfOpenCubeRd {d : ℕ} (a : Fin d → ℝ) (l : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Ico (a j) (a j + l)}

@[simp]
theorem mem_halfOpenCubeRd {d : ℕ} {a : Fin d → ℝ} {l : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ halfOpenCubeRd a l ↔ ∀ j : Fin d, x j ∈ Ico (a j) (a j + l) := by
  exact Iff.rfl

/-- Average $\fint_Q T(x, t) \, dx = l^{-d} \int_Q T(x, t) \, dx$ over a cube $Q$ of sidelength
$l > 0$. -/
noncomputable def cubeAvgT {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (a : Fin d → ℝ) (l t : ℝ) : ℝ :=
  l⁻¹ ^ d * ∫ x in closedCubeRd a l, operatorT u x t

theorem cubeAvgT_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (a : Fin d → ℝ) (l t : ℝ) :
    cubeAvgT u a l t = l⁻¹ ^ d * ∫ x in closedCubeRd a l, operatorT u x t := by
  rfl

/-- Dyadic cube $Q_{n, k} = \prod_{j=1}^d [k_j 2^{-n}, (k_j + 1) 2^{-n})$ in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def dyadicCubeRd {d : ℕ} (n : ℕ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  halfOpenCubeRd (fun j ↦ (k j : ℝ) * (2 : ℝ)⁻¹ ^ n) ((2 : ℝ)⁻¹ ^ n)

theorem dyadicCubeRd_def {d : ℕ} (n : ℕ) (k : Fin d → ℤ) :
    dyadicCubeRd n k =
      halfOpenCubeRd (fun j ↦ (k j : ℝ) * (2 : ℝ)⁻¹ ^ n) ((2 : ℝ)⁻¹ ^ n) := by
  rfl

/-- The unit cube $Q_0 = [0, 1)^d$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def unitCubeRd (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  dyadicCubeRd 0 0

theorem unitCubeRd_def (d : ℕ) : unitCubeRd d = dyadicCubeRd 0 0 := by
  rfl

/-- Dyadic cell index of $x \in \mathbb{R}^d$ at generation $n$: $k_j(x) = \lfloor 2^n x_j \rfloor$.
-/
noncomputable def dyadicCellIndex {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun j ↦ ⌊x j * (2 : ℝ) ^ n⌋

theorem dyadicCellIndex_apply {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    dyadicCellIndex n x j = ⌊x j * (2 : ℝ) ^ n⌋ := by
  rfl

end Papers.arxiv_2605_20018
