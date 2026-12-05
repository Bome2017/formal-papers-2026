module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Blaž Mojškerc,
   Nik Stopar, "Random discrete copulas", arXiv:2603.13953, https://arxiv.org/abs/2603.13953,
   DOI: https://doi.org/10.1016/j.fss.2026.110101. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Checkerboard
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Equidistant Meshes, Discrete Copulas, and Bistochastic Matrix Equivalence

This module formalizes the equidistant partition `\delta_k` and mesh `\Delta_k` over `[0, 1]²`,
bivariate discrete copulas (`DiscreteCopula k` and mesh-function characterization
`IsMeshDiscreteCopula k`), planar rectangle `C`-volumes, discrete Fréchet–Hoeffding bounds,
piecewise bilinear checkerboard extensions to `ProbabilityTheory.Copula`, and the canonical
bijection with `k × k` doubly stochastic matrices (`doublyStochastic ℝ (Fin k)`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.13953».discreteGrid`, `Papers.«arxiv-2603.13953».discreteMesh`,
  `Papers.«arxiv-2603.13953».gridVertexIndex`: equidistant partition `\delta_k`, mesh `\Delta_k`,
  and exact vertex index inversion on `unitInterval`.
* `Papers.«arxiv-2603.13953».IsDiscreteCopula`, `Papers.«arxiv-2603.13953».DiscreteCopula`,
  `Papers.«arxiv-2603.13953».IsMeshDiscreteCopula`,
  `Papers.«arxiv-2603.13953».discreteCopulaEquivMeshCopula`: discrete copula predicates, bundled
  carrier, and exact equivalence with `\Delta_k → \mathbb{I}` mesh copulas.
* `Papers.«arxiv-2603.13953».DiscreteCopula.rectVol`,
  `Papers.«arxiv-2603.13953».DiscreteCopula.evalMesh`,
  `Papers.«arxiv-2603.13953».DiscreteCopula.meshRectVol`: discrete rectangle `C`-volume, mesh
  point evaluation, monotonicity, and discrete Fréchet–Hoeffding bounds.
* `Papers.«arxiv-2603.13953».DiscreteCopula.ofCopula`,
  `Papers.«arxiv-2603.13953».DiscreteCopula.weightMatrix`,
  `Papers.«arxiv-2603.13953».DiscreteCopula.checkerboard`,
  `Papers.«arxiv-2603.13953».discreteCopulaEquivDoublyStochastic`: discretization of continuous
  copulas, cell-mass matrices, checkerboard copula extension `\widehat{C}`, and canonical
  bijection with the Birkhoff polytope `\mathscr{B}_k`.

## Source correspondence

* Section 2 (`Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`): Definition
  2.1 (reused canonically via `ProbabilityTheory.Copula` and `ProbabilityTheory.IsCopula`),
  equidistant mesh `\Delta_k`, Definition 2.2 (`IsMeshDiscreteCopula` and `DiscreteCopula`), and
  checkerboard copula extension `\widehat{C}`.
* Section 4 (`Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`): one-to-one
  correspondence between `\mathcal{B}_k` (`DiscreteCopula k`) and the Birkhoff polytope
  `\mathscr{B}_k` (`doublyStochastic ℝ (Fin k)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_13953

open Finset Function Matrix MeasureTheory ProbabilityTheory Set

/-! ### 1. Equidistant Partition `\delta_k`, Mesh `\Delta_k`, and Vertex Index Inversion -/

section DiscreteGrid

/-- The equidistant `(k + 1)`-point partition `\delta_k = {0, 1 / k, ..., 1}` of `unitInterval`. -/
def discreteGrid (k : ℕ) [NeZero k] : Set unitInterval :=
  Set.range (copulaGridPoint k)

/-- Definitional unfolding of `discreteGrid`. -/
theorem discreteGrid_def (k : ℕ) [NeZero k] :
    discreteGrid k = Set.range (copulaGridPoint k) := (rfl)

/-- Membership characterization for `discreteGrid`. -/
@[simp, grind =] theorem mem_discreteGrid_iff (k : ℕ) [NeZero k] {u : unitInterval} :
    u ∈ discreteGrid k ↔ ∃ i : Fin (k + 1), copulaGridPoint k i = u := Iff.rfl

/-- Every uniform grid vertex belongs to `discreteGrid k`. -/
theorem copulaGridPoint_mem_discreteGrid (k : ℕ) [NeZero k] (i : Fin (k + 1)) :
    copulaGridPoint k i ∈ discreteGrid k := ⟨i, rfl⟩

/-- The left endpoint `0` belongs to `discreteGrid k`. -/
theorem zero_mem_discreteGrid (k : ℕ) [NeZero k] :
    (0 : unitInterval) ∈ discreteGrid k :=
  ⟨0, copulaGridPoint_zero k⟩

/-- The right endpoint `1` belongs to `discreteGrid k`. -/
theorem one_mem_discreteGrid (k : ℕ) [NeZero k] :
    (1 : unitInterval) ∈ discreteGrid k :=
  ⟨Fin.last k, copulaGridPoint_last k⟩

/-- For any `u : unitInterval`, the scaled floor `⌊(k : ℝ) * u⌋₊` is strictly less than `k + 1`. -/
theorem floor_mul_lt_succ (k : ℕ) (u : unitInterval) : ⌊(k : ℝ) * u⌋₊ < k + 1 := by
  have h0 : 0 ≤ (k : ℝ) * u := mul_nonneg (Nat.cast_nonneg k) (unitInterval.nonneg u)
  have hle : (k : ℝ) * u ≤ k := by
    simpa using mul_le_mul_of_nonneg_left (unitInterval.le_one u) (Nat.cast_nonneg k)
  exact (Nat.floor_lt h0).mpr (by push_cast; linarith)

/-- Vertex index map `u ↦ ⟨⌊k u⌋₊, _⟩ : Fin (k + 1)`, inverting `copulaGridPoint k` on
`discreteGrid k`. -/
def gridVertexIndex (k : ℕ) (u : unitInterval) : Fin (k + 1) :=
  ⟨⌊(k : ℝ) * u⌋₊, floor_mul_lt_succ k u⟩

/-- Underlying natural value of `gridVertexIndex k u`. -/
@[simp] theorem coe_gridVertexIndex (k : ℕ) (u : unitInterval) :
    (gridVertexIndex k u : ℕ) = ⌊(k : ℝ) * u⌋₊ := (rfl)

/-- `gridVertexIndex k` is a left inverse to `copulaGridPoint k` at every `i : Fin (k + 1)`. -/
@[simp] theorem gridVertexIndex_copulaGridPoint (k : ℕ) [NeZero k] (i : Fin (k + 1)) :
    gridVertexIndex k (copulaGridPoint k i) = i := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  ext
  simp [coe_gridVertexIndex, coe_copulaGridPoint, mul_div_cancel₀ _ hk]

/-- At `u = 0`, `gridVertexIndex k 0` is `0`. -/
@[simp] theorem gridVertexIndex_zero (k : ℕ) : gridVertexIndex k 0 = 0 := by
  ext; simp

/-- At `u = 1`, `gridVertexIndex k 1` is `Fin.last k`. -/
@[simp] theorem gridVertexIndex_one (k : ℕ) : gridVertexIndex k 1 = Fin.last k := by
  ext; simp

/-- Every `u ∈ discreteGrid k` is recovered from its `gridVertexIndex`. -/
theorem copulaGridPoint_gridVertexIndex {k : ℕ} [NeZero k] {u : unitInterval}
    (hu : u ∈ discreteGrid k) :
    copulaGridPoint k (gridVertexIndex k u) = u := by
  rcases hu with ⟨i, rfl⟩
  rw [gridVertexIndex_copulaGridPoint]

/-- For `u ∈ discreteGrid k`, `(k : ℝ) * u` equals the natural cast `(gridVertexIndex k u : ℕ)`. -/
theorem mul_coe_eq_gridVertexIndex {k : ℕ} [NeZero k] {u : unitInterval}
    (hu : u ∈ discreteGrid k) :
    (k : ℝ) * (u : ℝ) = ((gridVertexIndex k u : ℕ) : ℝ) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rcases hu with ⟨i, rfl⟩
  rw [gridVertexIndex_copulaGridPoint, coe_copulaGridPoint, mul_div_cancel₀ _ hk]

/-- The equidistant mesh `\Delta_k = \delta_k × \delta_k` in `unitInterval × unitInterval`. -/
def discreteMesh (k : ℕ) [NeZero k] : Set (unitInterval × unitInterval) :=
  discreteGrid k ×ˢ discreteGrid k

/-- Definitional unfolding of `discreteMesh`. -/
theorem discreteMesh_def (k : ℕ) [NeZero k] :
    discreteMesh k = discreteGrid k ×ˢ discreteGrid k := (rfl)

/-- Membership characterization for `discreteMesh`. -/
@[simp, grind =] theorem mem_discreteMesh_iff (k : ℕ) [NeZero k]
    {p : unitInterval × unitInterval} :
    p ∈ discreteMesh k ↔ p.1 ∈ discreteGrid k ∧ p.2 ∈ discreteGrid k := Iff.rfl

/-- Canonical mesh point `(i / k, j / k) ∈ discreteMesh k` for `i, j : Fin (k + 1)`. -/
def meshVertex (k : ℕ) [NeZero k] (i j : Fin (k + 1)) : discreteMesh k :=
  ⟨(copulaGridPoint k i, copulaGridPoint k j),
    mem_discreteMesh_iff k |>.mpr
      ⟨copulaGridPoint_mem_discreteGrid k i, copulaGridPoint_mem_discreteGrid k j⟩⟩

/-- Underlying coordinate pair of `meshVertex k i j`. -/
@[simp] theorem coe_meshVertex (k : ℕ) [NeZero k] (i j : Fin (k + 1)) :
    (meshVertex k i j : unitInterval × unitInterval) =
      (copulaGridPoint k i, copulaGridPoint k j) := (rfl)

/-- Predicate asserting that `C : Fin (k + 1) → Fin (k + 1) → ℝ` is a bivariate **discrete copula**
on the `k`-mesh: grounded along `0`, having uniform marginals at `Fin.last k`, and `2`-increasing on
every elementary grid square. -/
def IsDiscreteCopula (k : ℕ) [NeZero k] (C : Fin (k + 1) → Fin (k + 1) → ℝ) : Prop :=
  (∀ i : Fin (k + 1), C i 0 = 0) ∧ (∀ j : Fin (k + 1), C 0 j = 0) ∧
    (∀ i : Fin (k + 1), C i (Fin.last k) = (copulaGridPoint k i : ℝ)) ∧
    (∀ j : Fin (k + 1), C (Fin.last k) j = (copulaGridPoint k j : ℝ)) ∧
    (∀ i j : Fin k, 0 ≤ C i.succ j.succ + C i.castSucc j.castSucc -
      C i.castSucc j.succ - C i.succ j.castSucc)

/-- Characterization of `IsDiscreteCopula` by groundedness, uniform marginals, and nonnegative
elementary cell masses. -/
@[simp, grind =] theorem isDiscreteCopula_iff {k : ℕ} [NeZero k]
    {C : Fin (k + 1) → Fin (k + 1) → ℝ} :
    IsDiscreteCopula k C ↔
      (∀ i : Fin (k + 1), C i 0 = 0) ∧ (∀ j : Fin (k + 1), C 0 j = 0) ∧
        (∀ i : Fin (k + 1), C i (Fin.last k) = (copulaGridPoint k i : ℝ)) ∧
        (∀ j : Fin (k + 1), C (Fin.last k) j = (copulaGridPoint k j : ℝ)) ∧
        (∀ i j : Fin k, 0 ≤ C i.succ j.succ + C i.castSucc j.castSucc -
          C i.castSucc j.succ - C i.succ j.castSucc) := Iff.rfl

/-- Mesh-domain predicate asserting directly on `C : discreteMesh k → unitInterval` that `C` is
grounded, has uniform marginals, and is `2`-increasing on every elementary mesh square. -/
def IsMeshDiscreteCopula (k : ℕ) [NeZero k] (C : discreteMesh k → unitInterval) : Prop :=
  (∀ i : Fin (k + 1), (C (meshVertex k i 0) : ℝ) = 0) ∧
    (∀ j : Fin (k + 1), (C (meshVertex k 0 j) : ℝ) = 0) ∧
    (∀ i : Fin (k + 1),
      (C (meshVertex k i (Fin.last k)) : ℝ) = (copulaGridPoint k i : ℝ)) ∧
    (∀ j : Fin (k + 1),
      (C (meshVertex k (Fin.last k) j) : ℝ) = (copulaGridPoint k j : ℝ)) ∧
    (∀ i j : Fin k,
      0 ≤ (C (meshVertex k i.succ j.succ) : ℝ) +
          (C (meshVertex k i.castSucc j.castSucc) : ℝ) -
          (C (meshVertex k i.castSucc j.succ) : ℝ) -
          (C (meshVertex k i.succ j.castSucc) : ℝ))

/-- Characterization of `IsMeshDiscreteCopula`. -/
@[simp] theorem isMeshDiscreteCopula_iff {k : ℕ} [NeZero k]
    {C : discreteMesh k → unitInterval} :
    IsMeshDiscreteCopula k C ↔
      (∀ i : Fin (k + 1), (C (meshVertex k i 0) : ℝ) = 0) ∧
        (∀ j : Fin (k + 1), (C (meshVertex k 0 j) : ℝ) = 0) ∧
        (∀ i : Fin (k + 1),
          (C (meshVertex k i (Fin.last k)) : ℝ) = (copulaGridPoint k i : ℝ)) ∧
        (∀ j : Fin (k + 1),
          (C (meshVertex k (Fin.last k) j) : ℝ) = (copulaGridPoint k j : ℝ)) ∧
        (∀ i j : Fin k,
          0 ≤ (C (meshVertex k i.succ j.succ) : ℝ) +
              (C (meshVertex k i.castSucc j.castSucc) : ℝ) -
              (C (meshVertex k i.castSucc j.succ) : ℝ) -
              (C (meshVertex k i.succ j.castSucc) : ℝ)) := Iff.rfl

end DiscreteGrid

/-! ### 2. Bundled Discrete Copulas, Rectangle Volume, and Monotonicity Bounds -/

/-- A bundled **bivariate discrete copula** on the uniform `(k + 1) × (k + 1)` mesh over
`unitInterval × unitInterval`. -/
structure DiscreteCopula (k : ℕ) [NeZero k] where
  /-- The underlying grid function `Fin (k + 1) → Fin (k + 1) → ℝ`. -/
  toFun : Fin (k + 1) → Fin (k + 1) → ℝ
  /-- Groundedness along the lower boundary `j = 0`. -/
  zero_right' : ∀ i : Fin (k + 1), toFun i 0 = 0
  /-- Groundedness along the left boundary `i = 0`. -/
  zero_left' : ∀ j : Fin (k + 1), toFun 0 j = 0
  /-- Uniform first marginal along the upper boundary `j = Fin.last k`. -/
  one_right' : ∀ i : Fin (k + 1), toFun i (Fin.last k) = (copulaGridPoint k i : ℝ)
  /-- Uniform second marginal along the right boundary `i = Fin.last k`. -/
  one_left' : ∀ j : Fin (k + 1), toFun (Fin.last k) j = (copulaGridPoint k j : ℝ)
  /-- Nonnegativity of the mass of every elementary grid cell `[i, i + 1] × [j, j + 1]`. -/
  cellMass_nonneg' : ∀ i j : Fin k,
    0 ≤ toFun i.succ j.succ + toFun i.castSucc j.castSucc -
      toFun i.castSucc j.succ - toFun i.succ j.castSucc

namespace DiscreteCopula

/-- Discrete measurable space structure on `DiscreteCopula k` supporting finite uniform measures
over permutation discrete copulas `\mathcal{P}_k`. -/
instance instMeasurableSpace (k : ℕ) [NeZero k] : MeasurableSpace (DiscreteCopula k) := ⊤

/-- Discrete measurable space typeclass on `DiscreteCopula k`. -/
instance instDiscreteMeasurableSpace (k : ℕ) [NeZero k] :
    DiscreteMeasurableSpace (DiscreteCopula k) := ⟨fun _ ↦ trivial⟩

private lemma fin_sum_sub_lt {G : Type*} [AddCommGroup G] {m : ℕ}
    (f : Fin (m + 1) → G) (p : Fin (m + 1)) :
    (∑ i : Fin m, if (i : ℕ) < (p : ℕ) then f i.succ - f i.castSucc else 0) = f p - f 0 := by
  refine Fin.cases (by simp) (fun a ↦ ?_) p
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < (a.succ : ℕ)) = Finset.Iic a := by
    ext i; simp
  rw [← Finset.sum_filter, hfilt, Fin.sum_Iic_sub]

private lemma fin_sum_sub_ico {G : Type*} [AddCommGroup G] {m : ℕ}
    (f : Fin (m + 1) → G) {p₁ p₂ : Fin (m + 1)} (hp : p₁ ≤ p₂) :
    (∑ i : Fin m,
      if (p₁ : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (p₂ : ℕ) then f i.succ - f i.castSucc else 0) =
      f p₂ - f p₁ := by
  have hp' : (p₁ : ℕ) ≤ (p₂ : ℕ) := hp
  have hsplit (i : Fin m) :
      (if (p₁ : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (p₂ : ℕ) then f i.succ - f i.castSucc else 0) =
        (if (i : ℕ) < (p₂ : ℕ) then f i.succ - f i.castSucc else 0) -
          (if (i : ℕ) < (p₁ : ℕ) then f i.succ - f i.castSucc else 0) := by
    by_cases h1 : (i : ℕ) < (p₁ : ℕ)
    · by_cases h2 : (i : ℕ) < (p₂ : ℕ)
      · simp [h1, h2]
      · exact absurd (h1.trans_le hp') h2
    · by_cases h2 : (i : ℕ) < (p₂ : ℕ)
      · simp [h1, Nat.le_of_not_lt h1, h2]
      · simp [h1, h2]
  simp_rw [hsplit, Finset.sum_sub_distrib, fin_sum_sub_lt]
  abel

private lemma fin_sum_sub_univ {G : Type*} [AddCommGroup G] {m : ℕ}
    (f : Fin (m + 1) → G) :
    (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
  simpa [Fin.val_last] using fin_sum_sub_lt f (Fin.last m)

section CoreAPI

/-- Underlying function projection of a bundled discrete copula for coercion. -/
@[coe] def coeFn {k : ℕ} [NeZero k] (C : DiscreteCopula k) :
    Fin (k + 1) → Fin (k + 1) → ℝ := C.toFun

/-- Coercion of a bundled discrete copula to `Fin (k + 1) → Fin (k + 1) → ℝ`. -/
instance instCoeFun (k : ℕ) [NeZero k] :
    CoeFun (DiscreteCopula k) (fun _ ↦ Fin (k + 1) → Fin (k + 1) → ℝ) :=
  ⟨DiscreteCopula.coeFn⟩

/-- The underlying function field `C.toFun` agrees with the function coercion of `C`. -/
@[simp, grind =] theorem toFun_eq_coe {k : ℕ} [NeZero k] (C : DiscreteCopula k) :
    C.toFun = C := (rfl)

/-- Two discrete copulas on the same mesh are equal iff they agree at every grid vertex. -/
@[ext] theorem ext {k : ℕ} [NeZero k] {C₁ C₂ : DiscreteCopula k}
    (h : ∀ p q, C₁ p q = C₂ p q) : C₁ = C₂ := by
  cases C₁; cases C₂; congr; ext p q; exact h p q

/-- Every bundled `DiscreteCopula k` satisfies `IsDiscreteCopula k`. -/
theorem isDiscreteCopula {k : ℕ} [NeZero k] (C : DiscreteCopula k) : IsDiscreteCopula k C :=
  ⟨C.zero_right', C.zero_left', C.one_right', C.one_left', C.cellMass_nonneg'⟩

/-- Construct a bundled `DiscreteCopula k` from a function satisfying `IsDiscreteCopula k`. -/
def ofIsDiscreteCopula {k : ℕ} [NeZero k] (C : Fin (k + 1) → Fin (k + 1) → ℝ)
    (hC : IsDiscreteCopula k C) : DiscreteCopula k :=
  ⟨C, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩

/-- Pointwise evaluation of `DiscreteCopula.ofIsDiscreteCopula`. -/
@[simp, grind =] theorem ofIsDiscreteCopula_apply {k : ℕ} [NeZero k]
    (C : Fin (k + 1) → Fin (k + 1) → ℝ) (hC : IsDiscreteCopula k C) (p q : Fin (k + 1)) :
    ofIsDiscreteCopula C hC p q = C p q := (rfl)

/-- Groundedness along the lower boundary `j = 0`. -/
@[simp, grind =] theorem zero_right {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    (i : Fin (k + 1)) : C i 0 = 0 := C.zero_right' i

/-- Groundedness along the left boundary `i = 0`. -/
@[simp, grind =] theorem zero_left {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    (j : Fin (k + 1)) : C 0 j = 0 := C.zero_left' j

/-- Uniform first marginal along the upper boundary `j = Fin.last k`. -/
@[simp, grind =] theorem one_right {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    (i : Fin (k + 1)) : C i (Fin.last k) = (copulaGridPoint k i : ℝ) := C.one_right' i

/-- Uniform second marginal along the right boundary `i = Fin.last k`. -/
@[simp, grind =] theorem one_left {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    (j : Fin (k + 1)) : C (Fin.last k) j = (copulaGridPoint k j : ℝ) := C.one_left' j

/-- Value of any discrete copula at the upper-right corner `(Fin.last k, Fin.last k)`. -/
@[grind =] theorem one_one {k : ℕ} [NeZero k] (C : DiscreteCopula k) :
    C (Fin.last k) (Fin.last k) = 1 := by simp

/-- Nonnegativity of the elementary grid-cell mass of `C` at `(i, j)`. -/
theorem cellMass_nonneg {k : ℕ} [NeZero k] (C : DiscreteCopula k) (i j : Fin k) :
    0 ≤ C i.succ j.succ + C i.castSucc j.castSucc -
      C i.castSucc j.succ - C i.succ j.castSucc :=
  C.cellMass_nonneg' i j

/-- Evaluation of a discrete copula `C` at coordinates `(u, v) : unitInterval × unitInterval` via
`gridVertexIndex`, agreeing directly with `C(i, j)` at `(u, v) = (i / k, j / k) ∈ \Delta_k`. -/
def evalMesh {k : ℕ} [NeZero k] (C : DiscreteCopula k) (u v : unitInterval) : ℝ :=
  C (gridVertexIndex k u) (gridVertexIndex k v)

/-- Definitional unfolding of `DiscreteCopula.evalMesh`. -/
theorem evalMesh_def {k : ℕ} [NeZero k] (C : DiscreteCopula k) (u v : unitInterval) :
    C.evalMesh u v = C (gridVertexIndex k u) (gridVertexIndex k v) := (rfl)

/-- Evaluation of `C.evalMesh` at grid points `(copulaGridPoint k i, copulaGridPoint k j)`. -/
@[simp] theorem evalMesh_copulaGridPoint {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    (i j : Fin (k + 1)) :
    C.evalMesh (copulaGridPoint k i) (copulaGridPoint k j) = C i j := by
  simp [evalMesh_def]

/-- Planar discrete `C`-volume `C(i₂, j₂) - C(i₂, j₁) - C(i₁, j₂) + C(i₁, j₁)` of the grid
rectangle `[i₁, i₂] × [j₁, j₂]`. -/
def rectVol {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    (i₁ i₂ j₁ j₂ : Fin (k + 1)) : ℝ :=
  C i₂ j₂ - C i₂ j₁ - C i₁ j₂ + C i₁ j₁

/-- Definitional unfolding of `DiscreteCopula.rectVol`. -/
theorem rectVol_def {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    (i₁ i₂ j₁ j₂ : Fin (k + 1)) :
    C.rectVol i₁ i₂ j₁ j₂ = C i₂ j₂ - C i₂ j₁ - C i₁ j₂ + C i₁ j₁ := (rfl)

/-- Planar `C`-volume `\mathrm{V}_C([x₁, x₂] × [y₁, y₂])` of a mesh rectangle with vertices in
`\delta_k`. -/
def meshRectVol {k : ℕ} [NeZero k] (C : DiscreteCopula k) (x₁ x₂ y₁ y₂ : unitInterval) : ℝ :=
  C.evalMesh x₂ y₂ - C.evalMesh x₂ y₁ - C.evalMesh x₁ y₂ + C.evalMesh x₁ y₁

/-- Definitional unfolding of `DiscreteCopula.meshRectVol`. -/
theorem meshRectVol_def {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    (x₁ x₂ y₁ y₂ : unitInterval) :
    C.meshRectVol x₁ x₂ y₁ y₂ =
      C.evalMesh x₂ y₂ - C.evalMesh x₂ y₁ - C.evalMesh x₁ y₂ + C.evalMesh x₁ y₁ := (rfl)

/-- `C.meshRectVol` agrees with `C.rectVol` via `gridVertexIndex`. -/
theorem meshRectVol_eq_rectVol {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    (x₁ x₂ y₁ y₂ : unitInterval) :
    C.meshRectVol x₁ x₂ y₁ y₂ =
      C.rectVol (gridVertexIndex k x₁) (gridVertexIndex k x₂)
        (gridVertexIndex k y₁) (gridVertexIndex k y₂) := (rfl)

/-- The `C`-volume of `[0, u] × [0, v]` equals `C.evalMesh u v`. -/
@[simp] theorem meshRectVol_zero_left {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    (u v : unitInterval) :
    C.meshRectVol 0 u 0 v = C.evalMesh u v := by
  simp [meshRectVol_def, evalMesh_def]

private lemma rectVol_eq_sum {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    {i₁ i₂ j₁ j₂ : Fin (k + 1)} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    C.rectVol i₁ i₂ j₁ j₂ = ∑ a : Fin k, ∑ b : Fin k,
      if (i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ) ∧
          (j₁ : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) < (j₂ : ℕ) then
        C a.succ b.succ + C a.castSucc b.castSucc - C a.castSucc b.succ - C a.succ b.castSucc
      else 0 := by
  have hinner (a : Fin k) :
      (∑ b : Fin k,
        if (i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ) ∧
            (j₁ : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) < (j₂ : ℕ) then
          C a.succ b.succ + C a.castSucc b.castSucc - C a.castSucc b.succ - C a.succ b.castSucc
        else 0) =
      if (i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ) then
        (C a.succ j₂ - C a.succ j₁) - (C a.castSucc j₂ - C a.castSucc j₁)
      else 0 := by
    by_cases ha : (i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ)
    · simp only [ha, true_and, ↓reduceIte]
      have hterm (b : Fin k) :
          (if (j₁ : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) < (j₂ : ℕ) then
            C a.succ b.succ + C a.castSucc b.castSucc - C a.castSucc b.succ - C a.succ b.castSucc
          else 0) =
          if (j₁ : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) < (j₂ : ℕ) then
            (C a.succ b.succ - C a.castSucc b.succ) -
              (C a.succ b.castSucc - C a.castSucc b.castSucc)
          else 0 := by split_ifs <;> ring
      simp_rw [hterm]
      rw [fin_sum_sub_ico (fun q ↦ C a.succ q - C a.castSucc q) hj]
      ring
    · have hnot (b : Fin k) : ¬ ((i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ) ∧
          (j₁ : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) < (j₂ : ℕ)) := fun h ↦ ha ⟨h.1, h.2.1⟩
      simp [ha, hnot]
  simp_rw [hinner]
  rw [fin_sum_sub_ico (fun p ↦ C p j₂ - C p j₁) hi, rectVol_def]
  ring

/-- Every grid subrectangle `[i₁, i₂] × [j₁, j₂]` with `i₁ ≤ i₂` and `j₁ ≤ j₂` has nonnegative
discrete `C`-volume. -/
theorem rectVol_nonneg {k : ℕ} [NeZero k] (C : DiscreteCopula k) {i₁ i₂ j₁ j₂ : Fin (k + 1)}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) : 0 ≤ C.rectVol i₁ i₂ j₁ j₂ := by
  rw [C.rectVol_eq_sum hi hj]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
  split_ifs
  · exact C.cellMass_nonneg a b
  · exact le_rfl

/-- A discrete copula is nondecreasing in its first grid coordinate. -/
theorem mono_left {k : ℕ} [NeZero k] (C : DiscreteCopula k) {i₁ i₂ : Fin (k + 1)}
    (hi : i₁ ≤ i₂) (j : Fin (k + 1)) : C i₁ j ≤ C i₂ j := by
  have h := C.rectVol_nonneg hi (Fin.zero_le j)
  rw [rectVol_def, zero_right, zero_right] at h; linarith

/-- A discrete copula is nondecreasing in its second grid coordinate. -/
theorem mono_right {k : ℕ} [NeZero k] (C : DiscreteCopula k) (i : Fin (k + 1))
    {j₁ j₂ : Fin (k + 1)} (hj : j₁ ≤ j₂) : C i j₁ ≤ C i j₂ := by
  have h := C.rectVol_nonneg (Fin.zero_le i) hj
  rw [rectVol_def, zero_left, zero_left] at h; linarith

/-- Joint coordinatewise monotonicity of a discrete copula. -/
theorem mono {k : ℕ} [NeZero k] (C : DiscreteCopula k) {i₁ i₂ j₁ j₂ : Fin (k + 1)}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) : C i₁ j₁ ≤ C i₂ j₂ :=
  (C.mono_left hi j₁).trans (C.mono_right i₂ hj)

/-- Every discrete copula is nonnegative at all grid points. -/
theorem nonneg {k : ℕ} [NeZero k] (C : DiscreteCopula k) (i j : Fin (k + 1)) :
    0 ≤ C i j := by
  simpa using C.mono_left (Fin.zero_le i) j

/-- Upper bound `C(i, j) ≤ i / k` from monotonicity and the right marginal. -/
theorem le_left {k : ℕ} [NeZero k] (C : DiscreteCopula k) (i j : Fin (k + 1)) :
    C i j ≤ (copulaGridPoint k i : ℝ) := by
  simpa using C.mono_right i (Fin.le_last j)

/-- Upper bound `C(i, j) ≤ j / k` from monotonicity and the top marginal. -/
theorem le_right {k : ℕ} [NeZero k] (C : DiscreteCopula k) (i j : Fin (k + 1)) :
    C i j ≤ (copulaGridPoint k j : ℝ) := by
  simpa using C.mono_left (Fin.le_last i) j

/-- Every discrete copula is bounded above by `1`. -/
theorem le_one {k : ℕ} [NeZero k] (C : DiscreteCopula k) (i j : Fin (k + 1)) : C i j ≤ 1 :=
  (C.le_left i j).trans (unitInterval.le_one _)

/-- Every discrete copula maps `Fin (k + 1) × Fin (k + 1)` into `Set.Icc 0 1`. -/
theorem mem_Icc {k : ℕ} [NeZero k] (C : DiscreteCopula k) (i j : Fin (k + 1)) :
    C i j ∈ Set.Icc 0 1 :=
  ⟨C.nonneg i j, C.le_one i j⟩

/-- **Discrete Fréchet–Hoeffding lower bound**: `max(i / k + j / k - 1, 0) ≤ C(i, j)`. -/
theorem frechetLower_le {k : ℕ} [NeZero k] (C : DiscreteCopula k) (i j : Fin (k + 1)) :
    max ((copulaGridPoint k i : ℝ) + (copulaGridPoint k j : ℝ) - 1) 0 ≤ C i j := by
  refine max_le ?_ (C.nonneg i j)
  have h := C.rectVol_nonneg (Fin.le_last i) (Fin.le_last j)
  rw [rectVol_def, one_one, one_left, one_right] at h; linarith

/-- **Discrete Fréchet–Hoeffding upper bound**: `C(i, j) ≤ min(i / k, j / k)`. -/
theorem le_frechetUpper {k : ℕ} [NeZero k] (C : DiscreteCopula k) (i j : Fin (k + 1)) :
    C i j ≤ min (copulaGridPoint k i : ℝ) (copulaGridPoint k j : ℝ) :=
  le_min (C.le_left i j) (C.le_right i j)

/-- The **concordance partial order** on discrete copulas: `C₁ ≤ C₂` iff `C₁ p q ≤ C₂ p q` at
every grid vertex. -/
instance instPartialOrder (k : ℕ) [NeZero k] : PartialOrder (DiscreteCopula k) where
  le C₁ C₂ := ∀ p q, C₁ p q ≤ C₂ p q
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ p q := (h₁₂ p q).trans (h₂₃ p q)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun p q ↦ le_antisymm (h₁₂ p q) (h₂₁ p q)

/-- Pointwise characterization of the concordance partial order on `DiscreteCopula`. -/
@[simp, grind =] theorem le_def {k : ℕ} [NeZero k] {C₁ C₂ : DiscreteCopula k} :
    C₁ ≤ C₂ ↔ ∀ p q, C₁ p q ≤ C₂ p q := Iff.rfl

end CoreAPI

end DiscreteCopula

/-- Canonical equivalence between `DiscreteCopula k` and mesh-domain functions
`C : discreteMesh k → unitInterval` satisfying `IsMeshDiscreteCopula k C`. -/
def discreteCopulaEquivMeshCopula (k : ℕ) [NeZero k] :
    DiscreteCopula k ≃ {C : discreteMesh k → unitInterval // IsMeshDiscreteCopula k C} where
  toFun C := ⟨fun p ↦ ⟨C.evalMesh p.1.1 p.1.2, C.mem_Icc _ _⟩,
    ⟨fun i ↦ by simp [meshVertex, DiscreteCopula.evalMesh_def],
     fun j ↦ by simp [meshVertex, DiscreteCopula.evalMesh_def],
     fun i ↦ by simp [meshVertex, DiscreteCopula.evalMesh_def],
     fun j ↦ by simp [meshVertex, DiscreteCopula.evalMesh_def],
     fun i j ↦ by simpa [meshVertex, DiscreteCopula.evalMesh_def] using C.cellMass_nonneg i j⟩⟩
  invFun C := DiscreteCopula.ofIsDiscreteCopula
    (fun i j ↦ (C.1 (meshVertex k i j) : ℝ))
    (isDiscreteCopula_iff.mpr (isMeshDiscreteCopula_iff.mp C.2))
  left_inv C := by
    ext i j
    simp [meshVertex, DiscreteCopula.evalMesh_def]
  right_inv C := by
    ext ⟨⟨u, v⟩, hp⟩
    rcases (mem_discreteMesh_iff k).mp hp with ⟨hu, hv⟩
    dsimp only
    rw [DiscreteCopula.evalMesh_def, DiscreteCopula.ofIsDiscreteCopula_apply]
    have hm : meshVertex k (gridVertexIndex k u) (gridVertexIndex k v) = ⟨(u, v), hp⟩ := by
      ext <;> simp [meshVertex, copulaGridPoint_gridVertexIndex hu,
        copulaGridPoint_gridVertexIndex hv]
    rw [hm]

/-! ### 3. Bridges with `Copula`, Doubly Stochastic Matrices, and Checkerboard Extensions -/

namespace DiscreteCopula

section CheckerboardBridge

/-- Restrict any continuous bivariate copula `C : Copula` to the uniform `(k + 1) × (k + 1)` mesh
to obtain a `DiscreteCopula k`. -/
def ofCopula (k : ℕ) [NeZero k] (C : Copula) : DiscreteCopula k where
  toFun i j := C (copulaGridPoint k i) (copulaGridPoint k j)
  zero_right' i := by rw [copulaGridPoint_zero, C.zero_right]
  zero_left' j := by rw [copulaGridPoint_zero, C.zero_left]
  one_right' i := by rw [copulaGridPoint_last, C.one_right]
  one_left' j := by rw [copulaGridPoint_last, C.one_left]
  cellMass_nonneg' i j := by
    have h := C.rectVol_nonneg (monotone_copulaGridPoint k (Fin.castSucc_le_succ i))
      (monotone_copulaGridPoint k (Fin.castSucc_le_succ j))
    rw [Copula.rectVol_def] at h
    linarith

/-- Pointwise evaluation of `DiscreteCopula.ofCopula`. -/
@[simp, grind =] theorem ofCopula_apply (k : ℕ) [NeZero k] (C : Copula) (i j : Fin (k + 1)) :
    ofCopula k C i j = C (copulaGridPoint k i) (copulaGridPoint k j) := (rfl)

/-- The `k × k` **cell-mass weight matrix** of a discrete copula `C`, whose `(i, j)` entry is
`C.rectVol i.castSucc i.succ j.castSucc j.succ`. -/
def weightMatrix {k : ℕ} [NeZero k] (C : DiscreteCopula k) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ C.rectVol i.castSucc i.succ j.castSucc j.succ

/-- Definitional unfolding of `DiscreteCopula.weightMatrix`. -/
theorem weightMatrix_def {k : ℕ} [NeZero k] (C : DiscreteCopula k) :
    C.weightMatrix = Matrix.of fun i j ↦ C.rectVol i.castSucc i.succ j.castSucc j.succ := (rfl)

/-- Entrywise evaluation of `DiscreteCopula.weightMatrix`. -/
@[simp, grind =] theorem weightMatrix_apply {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    (i j : Fin k) :
    C.weightMatrix i j = C.rectVol i.castSucc i.succ j.castSucc j.succ := (rfl)

/-- Every discrete copula's cell-mass matrix is a checkerboard weight matrix. -/
theorem isCheckerboardWeightMatrix_weightMatrix {k : ℕ} [NeZero k] (C : DiscreteCopula k) :
    IsCheckerboardWeightMatrix C.weightMatrix := by
  refine isCheckerboardWeightMatrix_iff.mpr
    ⟨fun i j ↦ C.rectVol_nonneg (Fin.castSucc_le_succ i) (Fin.castSucc_le_succ j),
      fun i ↦ ?_, fun j ↦ ?_⟩
  · have htel : (∑ j : Fin k, C.weightMatrix i j) = ∑ j : Fin k,
        ((C i.succ j.succ - C i.castSucc j.succ) -
          (C i.succ j.castSucc - C i.castSucc j.castSucc)) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [weightMatrix_apply, rectVol_def]; ring
    rw [htel, fin_sum_sub_univ (fun q ↦ C i.succ q - C i.castSucc q),
      one_right, one_right, zero_right, zero_right, sub_zero, sub_zero,
      coe_copulaGridPoint_succ_sub_castSucc]
  · have htel : (∑ i : Fin k, C.weightMatrix i j) = ∑ i : Fin k,
        ((C i.succ j.succ - C i.succ j.castSucc) -
          (C i.castSucc j.succ - C i.castSucc j.castSucc)) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [weightMatrix_apply, rectVol_def]; ring
    rw [htel, fin_sum_sub_univ (fun p ↦ C p j.succ - C p j.castSucc),
      one_left, one_left, zero_left, zero_left, sub_zero, sub_zero,
      coe_copulaGridPoint_succ_sub_castSucc]

/-- Decomposition of a grid subrectangle's `C`-volume as the sum of elementary cell weights
`C.weightMatrix a b` over cells `(a, b)` inside `[i₁, i₂) × [j₁, j₂)`. -/
theorem rectVol_eq_sum_weightMatrix {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    {i₁ i₂ j₁ j₂ : Fin (k + 1)} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    C.rectVol i₁ i₂ j₁ j₂ = ∑ a : Fin k, ∑ b : Fin k,
      if (i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ) ∧
          (j₁ : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) < (j₂ : ℕ) then
        C.weightMatrix a b
      else 0 := by
  rw [C.rectVol_eq_sum hi hj]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs
  · rw [weightMatrix_apply, rectVol_def]; ring
  · rfl

/-- Weight matrix of `ofCopula k C` equals `C.gridWeightMatrix k`. -/
theorem weightMatrix_ofCopula (k : ℕ) [NeZero k] (C : Copula) :
    (ofCopula k C).weightMatrix = C.gridWeightMatrix k := by
  ext i j
  rw [weightMatrix_apply, rectVol_def, Copula.gridWeightMatrix_apply, Copula.rectVol_def]
  simp only [ofCopula_apply]

/-- The **piecewise bilinear checkerboard extension** `\widehat{C}` of a discrete copula `C` to
`unitInterval × unitInterval`. -/
def checkerboard {k : ℕ} [NeZero k] (C : DiscreteCopula k) : Copula :=
  Copula.checkerboardOfMatrix C.weightMatrix C.isCheckerboardWeightMatrix_weightMatrix

/-- Definitional unfolding of `DiscreteCopula.checkerboard`. -/
theorem checkerboard_def {k : ℕ} [NeZero k] (C : DiscreteCopula k) :
    C.checkerboard =
      Copula.checkerboardOfMatrix C.weightMatrix C.isCheckerboardWeightMatrix_weightMatrix := (rfl)

/-- **Exact grid-vertex interpolation**: the checkerboard extension `C.checkerboard` agrees with
`C` at every mesh vertex `(p / k, q / k)`. -/
@[simp] theorem checkerboard_copulaGridPoint {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    (p q : Fin (k + 1)) :
    C.checkerboard (copulaGridPoint k p) (copulaGridPoint k q) = C p q := by
  rw [checkerboard_def, Copula.checkerboardOfMatrix_apply, checkerboardFun_def]
  have hcov (r : Fin (k + 1)) (a : Fin k) :
      (cellCoverage k a (copulaGridPoint k r) : ℝ) = if (a : ℕ) < (r : ℕ) then 1 else 0 := by
    rw [cellCoverage_copulaGridPoint]; split_ifs <;> simp
  simp_rw [hcov p, hcov q]
  have hterm (a b : Fin k) :
      C.weightMatrix a b * (if (a : ℕ) < (p : ℕ) then (1 : ℝ) else 0) *
          (if (b : ℕ) < (q : ℕ) then (1 : ℝ) else 0) =
        if (0 : Fin (k + 1)).val ≤ (a : ℕ) ∧ (a : ℕ) < (p : ℕ) ∧
            (0 : Fin (k + 1)).val ≤ (b : ℕ) ∧ (b : ℕ) < (q : ℕ) then
          C a.succ b.succ + C a.castSucc b.castSucc - C a.castSucc b.succ - C a.succ b.castSucc
        else 0 := by
    simp only [Fin.val_zero, Nat.zero_le, true_and]
    by_cases h1 : (a : ℕ) < (p : ℕ)
    · by_cases h2 : (b : ℕ) < (q : ℕ)
      · simp only [h1, h2, true_and, ↓reduceIte, mul_one, weightMatrix_apply, rectVol_def]; ring
      · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
    · by_cases h2 : (b : ℕ) < (q : ℕ) <;>
        simp only [h1, h2, false_and, ↓reduceIte, mul_zero, zero_mul]
  simp_rw [hterm, ← C.rectVol_eq_sum (Fin.zero_le p) (Fin.zero_le q), rectVol_def,
    zero_right, zero_left]
  ring

/-- At every mesh point `(u, v) ∈ \Delta_k`, `C.checkerboard u v` equals `C.evalMesh u v`. -/
theorem checkerboard_eq_evalMesh_of_mem {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    {u v : unitInterval} (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) :
    C.checkerboard u v = C.evalMesh u v := by
  rcases hu with ⟨i, rfl⟩
  rcases hv with ⟨j, rfl⟩
  simp

/-- The `k`-grid discretization matrix of `C.checkerboard` recovers `C.weightMatrix`. -/
theorem checkerboard_gridWeightMatrix {k : ℕ} [NeZero k] (C : DiscreteCopula k) :
    C.checkerboard.gridWeightMatrix k = C.weightMatrix := by
  ext i j
  rw [Copula.gridWeightMatrix_apply, Copula.rectVol_def, checkerboard_copulaGridPoint,
    checkerboard_copulaGridPoint, checkerboard_copulaGridPoint, checkerboard_copulaGridPoint,
    weightMatrix_apply, rectVol_def]

/-- The checkerboard extension of `DiscreteCopula.ofCopula k C` is `C.checkerboardApprox k`. -/
theorem checkerboard_ofCopula (k : ℕ) [NeZero k] (C : Copula) :
    (ofCopula k C).checkerboard = C.checkerboardApprox k := by
  rw [checkerboard_def, Copula.checkerboardApprox_def]
  simp only [weightMatrix_ofCopula]

/-- Restricting the checkerboard extension `C.checkerboard` back to the `k`-mesh recovers `C`. -/
theorem ofCopula_checkerboard {k : ℕ} [NeZero k] (C : DiscreteCopula k) :
    ofCopula k C.checkerboard = C := by
  ext p q; simp

/-- The checkerboard extension map `C ↦ C.checkerboard` is injective on `DiscreteCopula k`. -/
theorem checkerboard_injective {k : ℕ} [NeZero k] :
    Function.Injective (checkerboard (k := k)) := by
  intro C₁ C₂ h
  have h' := congrArg (ofCopula k) h
  simpa only [ofCopula_checkerboard] using h'

private lemma cellCoverage_copulaGridPoint_sub {m : ℕ} [NeZero m] (a i : Fin m) :
    (cellCoverage m a (copulaGridPoint m i.succ) : ℝ) -
      (cellCoverage m a (copulaGridPoint m i.castSucc) : ℝ) = if a = i then 1 else 0 := by
  rw [cellCoverage_copulaGridPoint, cellCoverage_copulaGridPoint]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rcases lt_trichotomy (a : ℕ) (i : ℕ) with h | h | h
  · have hne : a ≠ i := fun h' ↦ h.ne (congrArg Fin.val h')
    have hs : (a : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_lt h
    simp [h, hs, hne]
  · have heq : a = i := Fin.ext h
    subst heq; simp
  · have hne : a ≠ i := fun h' ↦ h.ne' (congrArg Fin.val h')
    have h1 : ¬ (a : ℕ) < (i : ℕ) := not_lt.mpr h.le
    have h2 : ¬ (a : ℕ) < (i : ℕ) + 1 := not_lt.mpr (Nat.succ_le_of_lt h)
    simp [h1, h2, hne]

/-- Discretizing `Copula.checkerboardOfMatrix A hA` on the `m`-mesh recovers `A`. -/
theorem gridWeightMatrix_checkerboardOfMatrix {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : IsCheckerboardWeightMatrix A) :
    (Copula.checkerboardOfMatrix A hA).gridWeightMatrix m = A := by
  ext i j
  rw [Copula.gridWeightMatrix_apply, Copula.rectVol_def, Copula.checkerboardOfMatrix_apply,
    Copula.checkerboardOfMatrix_apply, Copula.checkerboardOfMatrix_apply,
    Copula.checkerboardOfMatrix_apply, checkerboardFun_rectVol_eq]
  simp_rw [cellCoverage_copulaGridPoint_sub]
  have hinner (a : Fin m) :
      (∑ b : Fin m, A a b * (if a = i then (1 : ℝ) else 0) * (if b = j then (1 : ℝ) else 0)) =
        if a = i then A i j else 0 := by
    by_cases ha : a = i
    · subst ha
      have hb (b : Fin m) : A a b * 1 * (if b = j then (1 : ℝ) else 0) =
          if b = j then A a b else 0 := by split_ifs <;> simp
      simp only [↓reduceIte]
      simp_rw [hb, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    · simp [ha]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ]
  simp

end CheckerboardBridge

end DiscreteCopula

/-- Canonical equivalence between discrete copulas on the `k`-mesh and `k × k` doubly stochastic
matrices (`\mathcal{B}_k ≃ \mathscr{B}_k`), sending `C` to `k • C.weightMatrix`. -/
def discreteCopulaEquivDoublyStochastic (k : ℕ) [NeZero k] :
    DiscreteCopula k ≃ {P : Matrix (Fin k) (Fin k) ℝ // P ∈ doublyStochastic ℝ (Fin k)} where
  toFun C := ⟨(k : ℝ) • C.weightMatrix,
    isCheckerboardWeightMatrix_iff_smul_mem_doublyStochastic.mp
      C.isCheckerboardWeightMatrix_weightMatrix⟩
  invFun P := DiscreteCopula.ofCopula k (Copula.checkerboardOfDoublyStochastic P.1 P.2)
  left_inv C := by
    ext p q
    dsimp only
    rw [DiscreteCopula.ofCopula_apply,
      Copula.checkerboardOfDoublyStochastic_smul C.weightMatrix
        C.isCheckerboardWeightMatrix_weightMatrix,
      ← DiscreteCopula.checkerboard_def, DiscreteCopula.checkerboard_copulaGridPoint]
  right_inv P := by
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    ext i j
    dsimp only
    rw [Matrix.smul_apply, smul_eq_mul, DiscreteCopula.weightMatrix_ofCopula,
      Copula.checkerboardOfDoublyStochastic_def,
      DiscreteCopula.gridWeightMatrix_checkerboardOfMatrix, Matrix.smul_apply, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hk, one_mul]

/-- Evaluation of `discreteCopulaEquivDoublyStochastic` on a discrete copula `C`. -/
@[simp] theorem discreteCopulaEquivDoublyStochastic_apply {k : ℕ} [NeZero k]
    (C : DiscreteCopula k) :
    discreteCopulaEquivDoublyStochastic k C =
      ⟨(k : ℝ) • C.weightMatrix,
        isCheckerboardWeightMatrix_iff_smul_mem_doublyStochastic.mp
          C.isCheckerboardWeightMatrix_weightMatrix⟩ := (rfl)

/-- Evaluation of the inverse of `discreteCopulaEquivDoublyStochastic` on a doubly stochastic
matrix `P`. -/
@[simp] theorem discreteCopulaEquivDoublyStochastic_symm_apply {k : ℕ} [NeZero k]
    (P : {P : Matrix (Fin k) (Fin k) ℝ // P ∈ doublyStochastic ℝ (Fin k)}) :
    (discreteCopulaEquivDoublyStochastic k).symm P =
      DiscreteCopula.ofCopula k (Copula.checkerboardOfDoublyStochastic P.1 P.2) := (rfl)

end Papers.arxiv_2603_13953
