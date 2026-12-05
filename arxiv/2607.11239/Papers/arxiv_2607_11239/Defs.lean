module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Borie, Fabian Bastin, Stéphane
   Dellacherie, "An augmented Lagrangian algorithm for constrained nonlinear least-squares",
   arXiv:2607.11239v1, https://arxiv.org/abs/2607.11239v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.PolyhedralFace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for the TRAULLS Augmented Lagrangian Framework

Canonical carriers, problem data, polyhedral linear constraint sets, augmented Lagrangian
objectives, tangent subspaces, active constraint index sets, and standing assumptions for
Pierre Borie, Fabian Bastin, and Stéphane Dellacherie, "An augmented Lagrangian algorithm for
constrained nonlinear least-squares" (`arXiv:2607.11239v1`).

## Main declarations

- `Papers.arxiv_2607_11239.CNLSProblem`: constrained nonlinear least-squares problem data
  `(r, c, A, b, l, u)` on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2607_11239.linearPolyhedron`: polyhedral feasible set
  `{x | A *ᵥ x.ofLp = b.ofLp ∧ ∀ i, l i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i}`.
- `Papers.arxiv_2607_11239.polyhedralRepOfLinear`: `Optimization.PolyhedralRep` realization of
  `linearPolyhedron`, proving convexity, closedness, and `TauCeti.IsConvexPolyhedron`.
- `Papers.arxiv_2607_11239.lsObj`, `Papers.arxiv_2607_11239.lagrangian`,
  `Papers.arxiv_2607_11239.augLagrangian`, `Papers.arxiv_2607_11239.firstOrderMult`.
- `Papers.arxiv_2607_11239.activeUpperBounds`, `Papers.arxiv_2607_11239.activeLowerBounds`,
  `Papers.arxiv_2607_11239.activeBounds`, `Papers.arxiv_2607_11239.tangentSubspace`,
  `Papers.arxiv_2607_11239.augmentedConstraintMatrix`.
- `Papers.arxiv_2607_11239.FunctionsC2`, `Papers.arxiv_2607_11239.FullRowRankA`,
  `Papers.arxiv_2607_11239.FeasibleLinearCons`, `Papers.arxiv_2607_11239.FullRankActive`,
  `Papers.arxiv_2607_11239.IsCriticalPoint`, `Papers.arxiv_2607_11239.isCriticalPoint_tfae`.

## Source correspondence

- Sections 1 and 2.1 of `main.tex` (Problem (1.1), Eq. (1.2), Assumptions 1--4,
  Eqs. (2.1)--(2.2), and Eqs. (2.7)--(2.8)).
-/

public section

open Filter Matrix Set
open scoped BigOperators ContDiff InnerProductSpace

namespace Papers.arxiv_2607_11239

/-! ### Constrained Nonlinear Least-Squares Problem and Linear Polyhedron -/

/-- Constrained nonlinear least-squares problem data:
`min_{x ∈ ℝ^n} (1/2) ‖r(x)‖^2` subject to `c(x) = 0` and `x ∈ Ω`, where
`Ω = {x | A *ᵥ x = b ∧ l ≤ x ≤ u}` with `l, u : Fin n → EReal`. -/
@[ext]
structure CNLSProblem (n nR nC m : ℕ) where
  /-- Residual vector map `r : ℝ^n → ℝ^{n_r}`. -/
  r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR)
  /-- Nonlinear equality constraint map `c : ℝ^n → ℝ^{n_c}`. -/
  c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC)
  /-- Linear equality constraint matrix `A ∈ ℝ^{m × n}`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Linear equality right-hand side `b ∈ ℝ^m`. -/
  b : EuclideanSpace ℝ (Fin m)
  /-- Lower variable bounds `l ∈ (ℝ ∪ {±∞})^n`. -/
  l : Fin n → EReal
  /-- Upper variable bounds `u ∈ (ℝ ∪ {±∞})^n`. -/
  u : Fin n → EReal

/-- Polyhedral linear constraint set `Ω = {x ∈ ℝ^n | A x = b, l ≤ x ≤ u}`. -/
@[expose] def linearPolyhedron {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | A *ᵥ x.ofLp = b.ofLp ∧ ∀ i : Fin n, l i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i}

lemma linearPolyhedron_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal) :
    linearPolyhedron A b l u =
      {x | A *ᵥ x.ofLp = b.ofLp ∧ ∀ i : Fin n, l i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i} := rfl

@[simp]
lemma mem_linearPolyhedron_iff {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ linearPolyhedron A b l u ↔
      A *ᵥ x.ofLp = b.ofLp ∧ ∀ i : Fin n, l i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i := Iff.rfl

/-- Helper: real dot product with row `i` of `A` as Euclidean inner product. -/
private lemma row_inner_eq_mulVec {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ⟪WithLp.toLp 2 (A i), x⟫_ℝ = (A *ᵥ x.ofLp) i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- Helper: finite half-space presentation (`Optimization.PolyhedralRep`) of
`linearPolyhedron A b l u`. -/
noncomputable def polyhedralRepOfLinear {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal) :
    Optimization.PolyhedralRep (EuclideanSpace ℝ (Fin n)) := by
  classical
  refine if hbot : (∃ j : Fin n, l j = ⊤ ∨ u j = ⊥) then
    ⟨{(0, -1)}⟩
  else
    let eqPos : Finset (EuclideanSpace ℝ (Fin n) × ℝ) :=
      Finset.univ.image fun i : Fin m ↦ (WithLp.toLp 2 (A i), b i)
    let eqNeg : Finset (EuclideanSpace ℝ (Fin n) × ℝ) :=
      Finset.univ.image fun i : Fin m ↦ (-WithLp.toLp 2 (A i), -(b i))
    let lbSet : Finset (EuclideanSpace ℝ (Fin n) × ℝ) :=
      (Finset.univ.filter fun j : Fin n ↦ l j ≠ ⊥).image
        fun j : Fin n ↦ (-EuclideanSpace.single j (1 : ℝ), -(l j).toReal)
    let ubSet : Finset (EuclideanSpace ℝ (Fin n) × ℝ) :=
      (Finset.univ.filter fun j : Fin n ↦ u j ≠ ⊤).image
        fun j : Fin n ↦ (EuclideanSpace.single j (1 : ℝ), (u j).toReal)
    ⟨eqPos ∪ eqNeg ∪ lbSet ∪ ubSet⟩

lemma carrier_polyhedralRepOfLinear {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal) :
    (polyhedralRepOfLinear A b l u).carrier = linearPolyhedron A b l u := by
  classical
  unfold polyhedralRepOfLinear
  split_ifs with hbot
  · ext x
    simp only [Optimization.PolyhedralRep.mem_carrier_iff, Finset.mem_singleton, forall_eq,
      inner_zero_left, mem_linearPolyhedron_iff]
    constructor
    · intro h; linarith
    · rintro ⟨_, hlu⟩
      obtain ⟨j, hj | hj⟩ := hbot
      · have hle := (hlu j).1
        rw [hj] at hle
        exact absurd hle (not_le_of_gt (EReal.coe_lt_top (x j)))
      · have hle := (hlu j).2
        rw [hj] at hle
        exact absurd hle (not_le_of_gt (EReal.bot_lt_coe (x j)))
  · push Not at hbot
    ext x
    simp only [Optimization.PolyhedralRep.mem_carrier_iff, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      mem_linearPolyhedron_iff]
    constructor
    · intro h
      refine ⟨funext fun i ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩
      · have h1 := h (WithLp.toLp 2 (A i), b i)
          (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
        have h2 := h (-WithLp.toLp 2 (A i), -(b i))
          (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
        rw [row_inner_eq_mulVec] at h1
        rw [inner_neg_left, row_inner_eq_mulVec, neg_le_neg_iff] at h2
        exact le_antisymm h1 h2
      · by_cases hlb : l j = ⊥
        · simp [hlb]
        · have hle := h (-EuclideanSpace.single j (1 : ℝ), -(l j).toReal)
            (Or.inl (Or.inr ⟨j, hlb, rfl⟩))
          rw [inner_neg_left, EuclideanSpace.inner_single_left] at hle
          simp only [conj_trivial, one_mul, neg_le_neg_iff] at hle
          have hcoe : l j = ((l j).toReal : EReal) :=
            (EReal.coe_toReal (hbot j).1 hlb).symm
          rw [hcoe]
          exact EReal.coe_le_coe_iff.mpr hle
      · by_cases hub : u j = ⊤
        · simp [hub]
        · have hle := h (EuclideanSpace.single j (1 : ℝ), (u j).toReal)
            (Or.inr ⟨j, hub, rfl⟩)
          rw [EuclideanSpace.inner_single_left] at hle
          simp only [conj_trivial, one_mul] at hle
          have hcoe : u j = ((u j).toReal : EReal) :=
            (EReal.coe_toReal hub (hbot j).2).symm
          rw [hcoe]
          exact EReal.coe_le_coe_iff.mpr hle
    · rintro ⟨hAx, hlu⟩ c (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, hlb, rfl⟩) | ⟨j, hub, rfl⟩)
      · rw [row_inner_eq_mulVec, hAx]
      · rw [inner_neg_left, row_inner_eq_mulVec, hAx, neg_le_neg_iff]
      · rw [inner_neg_left, EuclideanSpace.inner_single_left]
        simp only [conj_trivial, one_mul, neg_le_neg_iff]
        have hle := (hlu j).1
        rw [← EReal.coe_toReal (hbot j).1 hlb] at hle
        exact EReal.coe_le_coe_iff.mp hle
      · rw [EuclideanSpace.inner_single_left]
        simp only [conj_trivial, one_mul]
        have hle := (hlu j).2
        rw [← EReal.coe_toReal hub (hbot j).2] at hle
        exact EReal.coe_le_coe_iff.mp hle

lemma isConvexPolyhedron_linearPolyhedron {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal) :
    TauCeti.IsConvexPolyhedron (linearPolyhedron A b l u) := by
  rw [← carrier_polyhedralRepOfLinear A b l u]
  exact (polyhedralRepOfLinear A b l u).isConvexPolyhedron_carrier

lemma isClosed_linearPolyhedron {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal) :
    IsClosed (linearPolyhedron A b l u) :=
  (isConvexPolyhedron_linearPolyhedron A b l u).isClosed

lemma convex_linearPolyhedron {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal) :
    Convex ℝ (linearPolyhedron A b l u) :=
  (isConvexPolyhedron_linearPolyhedron A b l u).convex

/-! ### Least-Squares Objective, Lagrangian, and Augmented Lagrangian -/

/-- Least-squares objective `f(x) = (1 / 2) * ‖r(x)‖^2`. -/
@[expose] noncomputable def lsObj {n nR : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖r x‖ ^ 2

lemma lsObj_def {n nR : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (x : EuclideanSpace ℝ (Fin n)) :
    lsObj r x = (1 / 2 : ℝ) * ‖r x‖ ^ 2 := rfl

@[simp]
lemma lsObj_apply {n nR : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (x : EuclideanSpace ℝ (Fin n)) :
    lsObj r x = (1 / 2 : ℝ) * ‖r x‖ ^ 2 := rfl

/-- Nonlinear-constraint Lagrangian `L(x, λ) = (1 / 2) * ‖r(x)‖^2 + ⟪λ, c(x)⟫_ℝ`. -/
@[expose] noncomputable def lagrangian {n nR nC : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin nC)) : ℝ :=
  lsObj r x + ⟪lam, c x⟫_ℝ

lemma lagrangian_def {n nR nC : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin nC)) :
    lagrangian r c x lam = lsObj r x + ⟪lam, c x⟫_ℝ := rfl

@[simp]
lemma lagrangian_apply {n nR nC : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin nC)) :
    lagrangian r c x lam = lsObj r x + ⟪lam, c x⟫_ℝ := rfl

/-- Augmented Lagrangian function (eq:al):
`Φ(x, λ, μ) = (1 / 2) * ‖r(x)‖^2 + ⟪λ, c(x)⟫_ℝ + (μ / 2) * ‖c(x)‖^2`. -/
@[expose] noncomputable def augLagrangian {n nR nC : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) : ℝ :=
  lsObj r x + ⟪lam, c x⟫_ℝ + (μ / 2) * ‖c x‖ ^ 2

lemma augLagrangian_def {n nR nC : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) :
    augLagrangian r c x lam μ = lsObj r x + ⟪lam, c x⟫_ℝ + (μ / 2) * ‖c x‖ ^ 2 := rfl

@[simp]
lemma augLagrangian_apply {n nR nC : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) :
    augLagrangian r c x lam μ = lsObj r x + ⟪lam, c x⟫_ℝ + (μ / 2) * ‖c x‖ ^ 2 := rfl

/-- First-order multiplier estimate (eq:1st_order_mult): `λ̄(x, λ, μ) = λ + μ • c(x)`. -/
@[expose] def firstOrderMult {n nC : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) :
    EuclideanSpace ℝ (Fin nC) :=
  lam + μ • c x

lemma firstOrderMult_def {n nC : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) :
    firstOrderMult c x lam μ = lam + μ • c x := rfl

@[simp]
lemma firstOrderMult_apply {n nC : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) :
    firstOrderMult c x lam μ = lam + μ • c x := rfl

/-! ### Active Bounds, Tangent Space, and Augmented Constraint Matrix -/

/-- Indices of active upper bounds `A⁺(x) = {i | (x i : EReal) = u i}`. -/
@[expose] noncomputable def activeUpperBounds {n : ℕ} (u : Fin n → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ (x i : EReal) = u i) (Classical.decPred _) Finset.univ

lemma activeUpperBounds_def {n : ℕ} (u : Fin n → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeUpperBounds u x =
      @Finset.filter (Fin n) (fun i ↦ (x i : EReal) = u i) (Classical.decPred _) Finset.univ :=
  rfl

@[simp]
lemma mem_activeUpperBounds_iff {n : ℕ} {u : Fin n → EReal}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ activeUpperBounds u x ↔ (x i : EReal) = u i := by
  simp [activeUpperBounds_def]

/-- Indices of active lower bounds `A⁻(x) = {i | (x i : EReal) = l i}`. -/
@[expose] noncomputable def activeLowerBounds {n : ℕ} (l : Fin n → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ (x i : EReal) = l i) (Classical.decPred _) Finset.univ

lemma activeLowerBounds_def {n : ℕ} (l : Fin n → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeLowerBounds l x =
      @Finset.filter (Fin n) (fun i ↦ (x i : EReal) = l i) (Classical.decPred _) Finset.univ :=
  rfl

@[simp]
lemma mem_activeLowerBounds_iff {n : ℕ} {l : Fin n → EReal}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ activeLowerBounds l x ↔ (x i : EReal) = l i := by
  simp [activeLowerBounds_def]

/-- Active bound index set `A(x) = A⁺(x) ∪ A⁻(x)`. -/
@[expose] noncomputable def activeBounds {n : ℕ} (l u : Fin n → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  activeUpperBounds u x ∪ activeLowerBounds l x

lemma activeBounds_def {n : ℕ} (l u : Fin n → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    activeBounds l u x = activeUpperBounds u x ∪ activeLowerBounds l x := rfl

@[simp]
lemma mem_activeBounds_iff {n : ℕ} {l u : Fin n → EReal}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ activeBounds l u x ↔ (x i : EReal) = u i ∨ (x i : EReal) = l i := by
  simp [activeBounds_def]

/-- Tangent subspace `T(x) = {d ∈ ℝ^n | A *ᵥ d = 0 ∧ ∀ i ∈ A(x), d i = 0}` (eq:tangent_space). -/
@[expose] noncomputable def tangentSubspaceOfAct {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (act : Finset (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {d | A *ᵥ d.ofLp = 0 ∧ ∀ i ∈ act, d i = 0}
  zero_mem' := ⟨mulVec_zero A, fun _ _ ↦ rfl⟩
  add_mem' := fun {d₁ d₂} h₁ h₂ ↦
    ⟨by rw [WithLp.ofLp_add, mulVec_add, h₁.1, h₂.1, add_zero],
      fun i hi ↦ by simp [h₁.2 i hi, h₂.2 i hi]⟩
  smul_mem' := fun c {d} hd ↦
    ⟨by rw [WithLp.ofLp_smul, mulVec_smul, hd.1, smul_zero],
      fun i hi ↦ by simp [hd.2 i hi]⟩

@[simp]
lemma mem_tangentSubspaceOfAct_iff {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {act : Finset (Fin n)} {d : EuclideanSpace ℝ (Fin n)} :
    d ∈ tangentSubspaceOfAct A act ↔ A *ᵥ d.ofLp = 0 ∧ ∀ i ∈ act, d i = 0 := Iff.rfl

lemma tangentSubspaceOfAct_antitone {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {act₁ act₂ : Finset (Fin n)} (hsub : act₁ ⊆ act₂) :
    tangentSubspaceOfAct A act₂ ≤ tangentSubspaceOfAct A act₁ :=
  fun _ hd ↦ ⟨hd.1, fun i hi ↦ hd.2 i (hsub hi)⟩

/-- Tangent subspace `T(x)` at `x` with respect to `(A, l, u)` (eq:tangent_space). -/
@[expose] noncomputable def tangentSubspace {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  tangentSubspaceOfAct A (activeBounds l u x)

lemma tangentSubspace_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    tangentSubspace A l u x = tangentSubspaceOfAct A (activeBounds l u x) := rfl

@[simp]
lemma mem_tangentSubspace_iff {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {l u : Fin n → EReal} {x d : EuclideanSpace ℝ (Fin n)} :
    d ∈ tangentSubspace A l u x ↔ A *ᵥ d.ofLp = 0 ∧ ∀ i ∈ activeBounds l u x, d i = 0 :=
  Iff.rfl

/-- Augmented active constraint matrix `Ã` (eq:matrix_tangent_space) stacking `A` over `E_Aᵀ`
with row index type `Fin m ⊕ {i : Fin n // i ∈ act}`. -/
@[expose] def augmentedConstraintMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (act : Finset (Fin n)) : Matrix (Fin m ⊕ {i : Fin n // i ∈ act}) (Fin n) ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl i => A i j
    | Sum.inr i => if i.1 = j then 1 else 0

lemma augmentedConstraintMatrix_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (act : Finset (Fin n)) :
    augmentedConstraintMatrix A act = Matrix.of (fun r j ↦ match r with
      | Sum.inl i => A i j
      | Sum.inr i => if i.1 = j then 1 else 0) := rfl

@[simp]
lemma augmentedConstraintMatrix_inl {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (act : Finset (Fin n)) (i : Fin m) (j : Fin n) :
    augmentedConstraintMatrix A act (Sum.inl i) j = A i j := rfl

@[simp]
lemma augmentedConstraintMatrix_inr {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (act : Finset (Fin n)) (i : {i : Fin n // i ∈ act}) (j : Fin n) :
    augmentedConstraintMatrix A act (Sum.inr i) j = if i.1 = j then 1 else 0 := rfl

/-- Full row rank condition for a matrix `M : Matrix κ ι ℝ`, expressed as injectivity of
`Mᵀ.mulVec`. -/
@[expose] def IsFullRowRank {κ ι : Type*} [Fintype κ] (M : Matrix κ ι ℝ) : Prop :=
  Function.Injective Mᵀ.mulVec

lemma isFullRowRank_def {κ ι : Type*} [Fintype κ] (M : Matrix κ ι ℝ) :
    IsFullRowRank M = Function.Injective Mᵀ.mulVec := rfl

@[simp]
lemma isFullRowRank_iff {κ ι : Type*} [Fintype κ] (M : Matrix κ ι ℝ) :
    IsFullRowRank M ↔ Function.Injective Mᵀ.mulVec := Iff.rfl

/-! ### Standing Assumptions and First-Order Criticality -/

/-- Assumption 1 (assumption:functions_C2): `r` and `c` are twice continuously differentiable. -/
@[expose] def FunctionsC2 {n nR nC : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC)) : Prop :=
  ContDiff ℝ 2 r ∧ ContDiff ℝ 2 c

@[simp]
lemma functionsC2_iff {n nR nC : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC)) :
    FunctionsC2 r c ↔ ContDiff ℝ 2 r ∧ ContDiff ℝ 2 c := Iff.rfl

/-- Assumption 2 (assumption:full_rank_A): `A` has full row rank. -/
@[expose] def FullRowRankA {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsFullRowRank A

@[simp]
lemma fullRowRankA_iff {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    FullRowRankA A ↔ Function.Injective Aᵀ.mulVec := Iff.rfl

/-- Assumption 3 (assumption:feasible_linear_cons): `Ω` is nonempty. -/
@[expose] def FeasibleLinearCons {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal) : Prop :=
  (linearPolyhedron A b l u).Nonempty

@[simp]
lemma feasibleLinearCons_iff {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal) :
    FeasibleLinearCons A b l u ↔ (linearPolyhedron A b l u).Nonempty := Iff.rfl

/-- Assumption 4 (assumption:full_rank_active): for every `x ∈ Ω`, `Ã(x)` has full row rank. -/
@[expose] def FullRankActive {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal) : Prop :=
  ∀ x ∈ linearPolyhedron A b l u, IsFullRowRank (augmentedConstraintMatrix A (activeBounds l u x))

@[simp]
lemma fullRankActive_iff {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal) :
    FullRankActive A b l u ↔
      ∀ x ∈ linearPolyhedron A b l u,
        Function.Injective (augmentedConstraintMatrix A (activeBounds l u x))ᵀ.mulVec := Iff.rfl

/-- Full row rank of active constraints implies full row rank of `A` when `Ω` is nonempty. -/
lemma FullRankActive.fullRowRankA {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal}
    (hne : FeasibleLinearCons A b l u) (hact : FullRankActive A b l u) :
    FullRowRankA A := by
  obtain ⟨x, hx⟩ := hne
  intro u₁ u₂ heq
  have hinj := hact x hx
  have hlift : (augmentedConstraintMatrix A (activeBounds l u x))ᵀ *ᵥ (Sum.elim u₁ 0) =
      (augmentedConstraintMatrix A (activeBounds l u x))ᵀ *ᵥ (Sum.elim u₂ 0) := by
    ext j
    simp [Matrix.mulVec, dotProduct, Sum.elim_inl, Sum.elim_inr]
    simpa [Matrix.mulVec, dotProduct] using congrFun heq j
  have hsum := hinj hlift
  exact funext fun i ↦ congrFun hsum (Sum.inl i)

/-- First-order critical point `(x_*, λ_*)` of the CNLS problem (Section 1):
`x_* ∈ Ω`, `c(x_*) = 0`, and `P_Ω[x_* - ∇_x L(x_*, λ_*)] = x_*`. -/
@[expose] noncomputable def IsCriticalPoint {n nR nC m : ℕ} (P : CNLSProblem n nR nC m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin nC)) : Prop :=
  xStar ∈ linearPolyhedron P.A P.b P.l P.u ∧ P.c xStar = 0 ∧
    Optimization.metricProj (linearPolyhedron P.A P.b P.l P.u)
      (xStar - gradient (fun x ↦ lagrangian P.r P.c x lamStar) xStar) = xStar

lemma isCriticalPoint_def {n nR nC m : ℕ} (P : CNLSProblem n nR nC m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin nC)) :
    IsCriticalPoint P xStar lamStar =
      (xStar ∈ linearPolyhedron P.A P.b P.l P.u ∧ P.c xStar = 0 ∧
        Optimization.metricProj (linearPolyhedron P.A P.b P.l P.u)
          (xStar - gradient (fun x ↦ lagrangian P.r P.c x lamStar) xStar) = xStar) := rfl

@[simp]
lemma isCriticalPoint_iff {n nR nC m : ℕ} (P : CNLSProblem n nR nC m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin nC)) :
    IsCriticalPoint P xStar lamStar ↔
      xStar ∈ linearPolyhedron P.A P.b P.l P.u ∧ P.c xStar = 0 ∧
        Optimization.metricProj (linearPolyhedron P.A P.b P.l P.u)
          (xStar - gradient (fun x ↦ lagrangian P.r P.c x lamStar) xStar) = xStar := Iff.rfl

/-- Four-way characterization of `IsCriticalPoint` via `Optimization.criticality_tfae`:
projection fixed point, variational inequality, normal-cone inclusion, and projected gradient. -/
theorem isCriticalPoint_tfae {n nR nC m : ℕ} (P : CNLSProblem n nR nC m)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ linearPolyhedron P.A P.b P.l P.u)
    (lamStar : EuclideanSpace ℝ (Fin nC)) :
    let Ω := linearPolyhedron P.A P.b P.l P.u
    let g := gradient (fun x ↦ lagrangian P.r P.c x lamStar) xStar
    List.TFAE
      [ Optimization.metricProj Ω (xStar - g) = xStar,
        ∀ y ∈ Ω, 0 ≤ ⟪g, y - xStar⟫_ℝ,
        -g ∈ Optimization.normalCone Ω xStar,
        Optimization.projectedGradient Ω g xStar = 0 ] :=
  Optimization.criticality_tfae
    (isClosed_linearPolyhedron P.A P.b P.l P.u)
    (convex_linearPolyhedron P.A P.b P.l P.u)
    hx (gradient (fun x ↦ lagrangian P.r P.c x lamStar) xStar)

end Papers.arxiv_2607_11239
