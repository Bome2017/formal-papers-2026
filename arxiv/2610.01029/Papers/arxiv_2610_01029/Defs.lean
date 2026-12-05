module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Trung Hieu, "A connectedness result for
   convex polynomial multi-objective optimization without boundedness", arXiv:2610.01029,
   https://arxiv.org/abs/2610.01029. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.Optimization.Multiobjective.Simplicial
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Core Definitions for Convex Polynomial Multi-Objective Optimization

This module establishes the basic definitions and structural lemmas for multi-objective
optimization problems with convex polynomial objectives and constraints on `Fin n → ℝ`,
following Section 1 and Section 2 of `arXiv:2610.01029`:

- Polynomial evaluation `polyEval`, convexity predicate `IsConvexPoly`, feasible set
  `polyConstraintSet`, weighted scalarization `weightedPoly`, argmin set `argminSet`,
  scalarization solution mapping `scalarSolutionMap`, and effective domain `effectiveDomain`.
- Recession function `polyRecessionFun` built on `TauCeti.recessionFun`, and the common
  constancy cone `commonConstancyCone` built on `Set.recessionCone`.
- Bicriteria scalarized family `bicriteriaPoly`, minimizer slices `bicriteriaSlice`, and
  slice unions `bicriteriaUnion`.
- Elementary connectedness lemmas `(T1)`, `(T2)`, and `(T3)` used throughout the proof.

## Main declarations

- `Papers.«arxiv-2610.01029».polyEval`
- `Papers.«arxiv-2610.01029».IsConvexPoly`
- `Papers.«arxiv-2610.01029».polyConstraintSet`
- `Papers.«arxiv-2610.01029».weightedPoly`
- `Papers.«arxiv-2610.01029».argminSet`
- `Papers.«arxiv-2610.01029».scalarSolutionMap`
- `Papers.«arxiv-2610.01029».effectiveDomain`
- `Papers.«arxiv-2610.01029».polyRecessionFun`
- `Papers.«arxiv-2610.01029».commonConstancyCone`
- `Papers.«arxiv-2610.01029».bicriteriaPoly`
- `Papers.«arxiv-2610.01029».bicriteriaSlice`
- `Papers.«arxiv-2610.01029».bicriteriaUnion`

## Source correspondence

- `\label{eq:K}` (`connected.tex:80-82`): `polyConstraintSet`.
- Section 1 (`connected.tex:85-91`): `weightedPoly`, `scalarSolutionMap`, `effectiveDomain`,
  reusing `Multiobjective.weakParetoSet`, `Multiobjective.stdSimplexSet`, and `Set.recessionCone`.
- Section 2 (`connected.tex:125-127`, `(T1)`–`(T3)`): `isConnected_iUnion_of_common`,
  `homeomorph_isConnected_iff`, `isConnected_prod_Ici_iff`, `isConnected_prod_univ_real_iff`.
- `\label{eq:rec}` (`connected.tex:141-144`): `polyRecessionFun`.
- Section 3.1 (`connected.tex:223-232`): `bicriteriaPoly`, `bicriteriaSlice`, `bicriteriaUnion`,
  `commonConstancyCone`.
-/

@[expose] public section

namespace Papers.arxiv_2610_01029

open Set Filter Topology MvPolynomial

/-! ### Polynomials, Feasible Sets, and Scalarization -/

section PolynomialSetup

variable {n m s : ℕ}

/-- Evaluation of a real multivariate polynomial `p : MvPolynomial (Fin n) ℝ` on `Fin n → ℝ`. -/
noncomputable def polyEval (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval x p

/-- Definitional equality for `polyEval`. -/
theorem polyEval_def (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polyEval p x = MvPolynomial.eval x p := rfl

@[simp, grind =]
theorem polyEval_C (c : ℝ) (x : Fin n → ℝ) : polyEval (C c) x = c := by
  simp [polyEval_def]

@[simp, grind =]
theorem polyEval_X (i : Fin n) (x : Fin n → ℝ) : polyEval (X i) x = x i := by
  simp [polyEval_def]

@[simp, grind =]
theorem polyEval_add (p q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polyEval (p + q) x = polyEval p x + polyEval q x := by
  simp [polyEval_def]

@[simp, grind =]
theorem polyEval_sub (p q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polyEval (p - q) x = polyEval p x - polyEval q x := by
  simp [polyEval_def]

@[simp, grind =]
theorem polyEval_smul (c : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polyEval (c • p) x = c * polyEval p x := by
  simp [polyEval_def]

@[simp, grind =]
theorem polyEval_mul (p q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polyEval (p * q) x = polyEval p x * polyEval q x := by
  simp [polyEval_def]

@[simp, grind =]
theorem polyEval_sum {ι : Type*} (I : Finset ι) (p : ι → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) :
    polyEval (∑ i ∈ I, p i) x = ∑ i ∈ I, polyEval (p i) x := by
  simp [polyEval_def]

/-- Continuity of `polyEval p` on `Fin n → ℝ`. -/
theorem continuous_polyEval (p : MvPolynomial (Fin n) ℝ) : Continuous (polyEval p) :=
  MvPolynomial.continuous_eval p

/-- A polynomial `p : MvPolynomial (Fin n) ℝ` is convex if its evaluation function is convex on
all of `Fin n → ℝ`. -/
def IsConvexPoly (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ConvexOn ℝ Set.univ (polyEval p)

/-- Definitional equality for `IsConvexPoly`. -/
theorem isConvexPoly_def (p : MvPolynomial (Fin n) ℝ) :
    IsConvexPoly p = ConvexOn ℝ Set.univ (polyEval p) := rfl

@[simp, grind =]
theorem isConvexPoly_iff {p : MvPolynomial (Fin n) ℝ} :
    IsConvexPoly p ↔ ConvexOn ℝ Set.univ (polyEval p) := Iff.rfl

/-- Nonnegative linear combinations of convex polynomials are convex. -/
theorem isConvexPoly_sum {ι : Type*} (I : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) {p : ι → MvPolynomial (Fin n) ℝ}
    (hp : ∀ i ∈ I, IsConvexPoly (p i)) :
    IsConvexPoly (∑ i ∈ I, w i • p i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, isConvexPoly_iff]
    have hzero : polyEval (0 : MvPolynomial (Fin n) ℝ) = fun _ ↦ (0 : ℝ) := by
      ext x; simp [polyEval_def]
    rw [hzero]
    exact convexOn_const 0 convex_univ
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha, isConvexPoly_iff]
    have hadd : polyEval (w a • p a + ∑ i ∈ I, w i • p i) =
        w a • polyEval (p a) + polyEval (∑ i ∈ I, w i • p i) := by
      ext x; simp
    rw [hadd]
    have ha_conv : ConvexOn ℝ Set.univ (w a • polyEval (p a)) :=
      (hp a (Finset.mem_insert_self a I)).smul (hw a (Finset.mem_insert_self a I))
    have hI_conv := ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
    exact ha_conv.add hI_conv

/-- Subtracting a constant from a convex polynomial preserves convexity. -/
theorem IsConvexPoly.sub_C {p : MvPolynomial (Fin n) ℝ} (hp : IsConvexPoly p) (c : ℝ) :
    IsConvexPoly (p - C c) := by
  rw [isConvexPoly_iff] at hp ⊢
  have hfun : polyEval (p - C c) = fun x ↦ polyEval p x + (-c) := by
    ext x; simp [polyEval_def, sub_eq_add_neg]
  rw [hfun]
  exact hp.add_const (-c)

/-- The polynomial constraint set `K = {x : Fin n → ℝ | ∀ j, g j x ≤ 0}`. -/
def polyConstraintSet (g : Fin s → MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ j, polyEval (g j) x ≤ 0}

/-- Definitional equality for `polyConstraintSet`. -/
theorem polyConstraintSet_def (g : Fin s → MvPolynomial (Fin n) ℝ) :
    polyConstraintSet g = {x | ∀ j, polyEval (g j) x ≤ 0} := rfl

@[simp, grind =]
theorem mem_polyConstraintSet_iff {g : Fin s → MvPolynomial (Fin n) ℝ} {x : Fin n → ℝ} :
    x ∈ polyConstraintSet g ↔ ∀ j, polyEval (g j) x ≤ 0 := Iff.rfl

/-- `polyConstraintSet g` is closed in `Fin n → ℝ`. -/
theorem isClosed_polyConstraintSet (g : Fin s → MvPolynomial (Fin n) ℝ) :
    IsClosed (polyConstraintSet g) := by
  have heq : polyConstraintSet g = ⋂ j, {x | polyEval (g j) x ≤ 0} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_le (continuous_polyEval (g j)) continuous_const

/-- `polyConstraintSet g` is convex when every `g j` is a convex polynomial. -/
theorem convex_polyConstraintSet {g : Fin s → MvPolynomial (Fin n) ℝ}
    (hg : ∀ j, IsConvexPoly (g j)) : Convex ℝ (polyConstraintSet g) := by
  have heq : polyConstraintSet g = ⋂ j, {x | polyEval (g j) x ≤ 0} := by ext x; simp
  rw [heq]
  refine convex_iInter fun j ↦ ?_
  have hle := (hg j).convex_le 0
  simpa only [mem_univ, true_and] using hle

/-- Weighted-sum scalarized polynomial `f_ξ = ∑ i, ξ i • f i`. -/
noncomputable def weightedPoly (ξ : Fin m → ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i, ξ i • f i

/-- Definitional equality for `weightedPoly`. -/
theorem weightedPoly_def (ξ : Fin m → ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    weightedPoly ξ f = ∑ i, ξ i • f i := rfl

@[simp, grind =]
theorem polyEval_weightedPoly (ξ : Fin m → ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) :
    polyEval (weightedPoly ξ f) x =
      Multiobjective.weightedObj ξ (fun y i ↦ polyEval (f i) y) x := by
  simp [weightedPoly_def, Multiobjective.weightedObj_apply]

/-- For `ξ ∈ stdSimplexSet m` and convex polynomials `f`, `weightedPoly ξ f` is convex. -/
theorem isConvexPoly_weightedPoly {ξ : Fin m → ℝ} (hξ : ξ ∈ Multiobjective.stdSimplexSet m)
    {f : Fin m → MvPolynomial (Fin n) ℝ} (hf : ∀ i, IsConvexPoly (f i)) :
    IsConvexPoly (weightedPoly ξ f) :=
  isConvexPoly_sum Finset.univ (fun i _ ↦ hξ.1 i) (fun i _ ↦ hf i)

/-- The set `argmin_K φ` of global minimizers of `φ : E → ℝ` over `K : Set E`. -/
def argminSet {E : Type*} (K : Set E) (φ : E → ℝ) : Set E :=
  {x ∈ K | IsMinOn φ K x}

/-- Definitional equality for `argminSet`. -/
theorem argminSet_def {E : Type*} (K : Set E) (φ : E → ℝ) :
    argminSet K φ = {x ∈ K | IsMinOn φ K x} := rfl

@[simp, grind =]
theorem mem_argminSet_iff {E : Type*} {K : Set E} {φ : E → ℝ} {x : E} :
    x ∈ argminSet K φ ↔ x ∈ K ∧ IsMinOn φ K x := Iff.rfl

theorem argminSet_subset {E : Type*} (K : Set E) (φ : E → ℝ) : argminSet K φ ⊆ K :=
  fun _ hx ↦ hx.1

/-- `argminSet K φ` is closed whenever `K` is closed and `φ` is continuous. -/
theorem isClosed_argminSet {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsClosed K)
    {φ : E → ℝ} (hφ : Continuous φ) : IsClosed (argminSet K φ) := by
  have heq : argminSet K φ = K ∩ ⋂ y ∈ K, {x | φ x ≤ φ y} := by
    ext x; simp [IsMinOn, IsMinFilter]
  rw [heq]
  exact hK.inter (isClosed_biInter fun y _ ↦ isClosed_le hφ continuous_const)

/-- `argminSet K φ` is convex whenever `K` is convex and `φ` is convex on `K`. -/
theorem convex_argminSet {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : Set E}
    (hK : Convex ℝ K) {φ : E → ℝ} (hφ : ConvexOn ℝ K φ) : Convex ℝ (argminSet K φ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hK hx.1 hy.1 ha hb hab, fun z hz ↦ ?_⟩
  calc φ (a • x + b • y)
      ≤ a * φ x + b * φ y := hφ.2 hx.1 hy.1 ha hb hab
    _ ≤ a * φ z + b * φ z := add_le_add (mul_le_mul_of_nonneg_left (hx.2 hz) ha)
        (mul_le_mul_of_nonneg_left (hy.2 hz) hb)
    _ = φ z := by rw [← add_mul, hab, one_mul]

/-- The scalarization solution mapping `Θ(ξ) = argmin_{x ∈ K} f_ξ(x)`. -/
noncomputable def scalarSolutionMap (K : Set (Fin n → ℝ)) (f : Fin m → MvPolynomial (Fin n) ℝ)
    (ξ : Fin m → ℝ) : Set (Fin n → ℝ) :=
  argminSet K (polyEval (weightedPoly ξ f))

/-- Definitional equality for `scalarSolutionMap`. -/
theorem scalarSolutionMap_def (K : Set (Fin n → ℝ)) (f : Fin m → MvPolynomial (Fin n) ℝ)
    (ξ : Fin m → ℝ) :
    scalarSolutionMap K f ξ = argminSet K (polyEval (weightedPoly ξ f)) := rfl

@[simp, grind =]
theorem mem_scalarSolutionMap_iff {K : Set (Fin n → ℝ)} {f : Fin m → MvPolynomial (Fin n) ℝ}
    {ξ : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ scalarSolutionMap K f ξ ↔ x ∈ K ∧ IsMinOn (polyEval (weightedPoly ξ f)) K x := Iff.rfl

/-- Every `Θ(ξ)` is closed when `K` is closed. -/
theorem isClosed_scalarSolutionMap {K : Set (Fin n → ℝ)} (hK : IsClosed K)
    (f : Fin m → MvPolynomial (Fin n) ℝ) (ξ : Fin m → ℝ) :
    IsClosed (scalarSolutionMap K f ξ) :=
  isClosed_argminSet hK (continuous_polyEval _)

/-- Every `Θ(ξ)` is convex when `K` is convex, `ξ ∈ stdSimplexSet m`, and `f` is convex. -/
theorem convex_scalarSolutionMap {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    {f : Fin m → MvPolynomial (Fin n) ℝ} (hf : ∀ i, IsConvexPoly (f i))
    {ξ : Fin m → ℝ} (hξ : ξ ∈ Multiobjective.stdSimplexSet m) :
    Convex ℝ (scalarSolutionMap K f ξ) :=
  convex_argminSet hK ((isConvexPoly_weightedPoly hξ hf).subset (subset_univ K) hK)

/-- The effective domain `Λ = dom Θ = {ξ ∈ Δ | Θ(ξ) ≠ ∅}` of the scalarization mapping. -/
def effectiveDomain (K : Set (Fin n → ℝ)) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (Fin m → ℝ) :=
  {ξ ∈ Multiobjective.stdSimplexSet m | (scalarSolutionMap K f ξ).Nonempty}

/-- Definitional equality for `effectiveDomain`. -/
theorem effectiveDomain_def (K : Set (Fin n → ℝ)) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    effectiveDomain K f =
      {ξ ∈ Multiobjective.stdSimplexSet m | (scalarSolutionMap K f ξ).Nonempty} :=
  rfl

@[simp, grind =]
theorem mem_effectiveDomain_iff {K : Set (Fin n → ℝ)} {f : Fin m → MvPolynomial (Fin n) ℝ}
    {ξ : Fin m → ℝ} :
    ξ ∈ effectiveDomain K f ↔
      ξ ∈ Multiobjective.stdSimplexSet m ∧ (scalarSolutionMap K f ξ).Nonempty := Iff.rfl

/-! ### Recession Function and Bicriteria Setup -/

/-- The recession (asymptotic) function `p^∞ : (Fin n → ℝ) → EReal` of a polynomial `p`. -/
noncomputable def polyRecessionFun (p : MvPolynomial (Fin n) ℝ) (d : Fin n → ℝ) : EReal :=
  TauCeti.recessionFun (fun x ↦ (polyEval p x : EReal)) d

/-- Definitional equality for `polyRecessionFun`. -/
theorem polyRecessionFun_def (p : MvPolynomial (Fin n) ℝ) (d : Fin n → ℝ) :
    polyRecessionFun p d = TauCeti.recessionFun (fun x ↦ (polyEval p x : EReal)) d := rfl

/-- The pointed convex cone `D` of recession directions of `K` along which both `u` and `v` are
constant (`\label{rmk:D}`). -/
def commonConstancyCone (K : Set (Fin n → ℝ)) (u v : MvPolynomial (Fin n) ℝ) :
    PointedCone ℝ (Fin n → ℝ) where
  carrier := {d ∈ Set.recessionCone ℝ K |
    (∀ (x : Fin n → ℝ) (σ : ℝ), polyEval u (x + σ • d) = polyEval u x) ∧
    (∀ (x : Fin n → ℝ) (σ : ℝ), polyEval v (x + σ • d) = polyEval v x)}
  zero_mem' := by
    refine ⟨(Set.recessionCone ℝ K).zero_mem, fun x σ ↦ ?_, fun x σ ↦ ?_⟩ <;> simp
  add_mem' := by
    rintro d₁ d₂ ⟨hd₁K, hu₁, hv₁⟩ ⟨hd₂K, hu₂, hv₂⟩
    refine ⟨(Set.recessionCone ℝ K).add_mem hd₁K hd₂K, fun x (σ : ℝ) ↦ ?_, fun x (σ : ℝ) ↦ ?_⟩
    · have hadd : x + σ • (d₁ + d₂) = (x + σ • d₂) + σ • d₁ := by
        rw [smul_add, add_comm (σ • d₁), ← add_assoc]
      rw [hadd, hu₁, hu₂]
    · have hadd : x + σ • (d₁ + d₂) = (x + σ • d₂) + σ • d₁ := by
        rw [smul_add, add_comm (σ • d₁), ← add_assoc]
      rw [hadd, hv₁, hv₂]
  smul_mem' := by
    rintro ⟨c, hc⟩ d ⟨hdK, hu, hv⟩
    refine ⟨(Set.recessionCone ℝ K).smul_mem hc hdK, fun x (σ : ℝ) ↦ ?_, fun x (σ : ℝ) ↦ ?_⟩
    · change polyEval u (x + σ • (c • d)) = polyEval u x
      rw [smul_smul]; exact hu x (σ * c)
    · change polyEval v (x + σ • (c • d)) = polyEval v x
      rw [smul_smul]; exact hv x (σ * c)

@[simp, grind =]
theorem mem_commonConstancyCone_iff {K : Set (Fin n → ℝ)} {u v : MvPolynomial (Fin n) ℝ}
    {d : Fin n → ℝ} :
    d ∈ commonConstancyCone K u v ↔
      d ∈ Set.recessionCone ℝ K ∧
      (∀ (x : Fin n → ℝ) (σ : ℝ), polyEval u (x + σ • d) = polyEval u x) ∧
      (∀ (x : Fin n → ℝ) (σ : ℝ), polyEval v (x + σ • d) = polyEval v x) := Iff.rfl

/-- The convex combination polynomial `p_t = (1 - t) • u + t • v` (`\label{eq:WT}`). -/
noncomputable def bicriteriaPoly (u v : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    MvPolynomial (Fin n) ℝ :=
  (1 - t) • u + t • v

/-- Definitional equality for `bicriteriaPoly`. -/
theorem bicriteriaPoly_def (u v : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    bicriteriaPoly u v t = (1 - t) • u + t • v := rfl

@[simp, grind =]
theorem polyEval_bicriteriaPoly (u v : MvPolynomial (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    polyEval (bicriteriaPoly u v t) x = (1 - t) * polyEval u x + t * polyEval v x := by
  simp [bicriteriaPoly]

/-- Convexity of `p_t` for `t ∈ [0, 1]`. -/
theorem isConvexPoly_bicriteriaPoly {u v : MvPolynomial (Fin n) ℝ}
    (hu : IsConvexPoly u) (hv : IsConvexPoly v) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsConvexPoly (bicriteriaPoly u v t) := by
  rw [isConvexPoly_iff] at hu hv ⊢
  have hfun : polyEval (bicriteriaPoly u v t) = (1 - t) • polyEval u + t • polyEval v := by
    ext x; simp
  rw [hfun]
  exact (hu.smul (sub_nonneg.mpr ht.2)).add (hv.smul ht.1)

/-- The minimizer slice `W_t = argmin_K p_t` (`\label{eq:WT}`). -/
noncomputable def bicriteriaSlice (K : Set (Fin n → ℝ)) (u v : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    Set (Fin n → ℝ) :=
  argminSet K (polyEval (bicriteriaPoly u v t))

/-- Definitional equality for `bicriteriaSlice`. -/
theorem bicriteriaSlice_def (K : Set (Fin n → ℝ)) (u v : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    bicriteriaSlice K u v t = argminSet K (polyEval (bicriteriaPoly u v t)) := rfl

@[simp, grind =]
theorem mem_bicriteriaSlice_iff {K : Set (Fin n → ℝ)} {u v : MvPolynomial (Fin n) ℝ}
    {t : ℝ} {x : Fin n → ℝ} :
    x ∈ bicriteriaSlice K u v t ↔ x ∈ K ∧ IsMinOn (polyEval (bicriteriaPoly u v t)) K x :=
  Iff.rfl

/-- At `t = 0`, `W_0 = argmin_K u`. -/
@[simp]
theorem bicriteriaSlice_zero (K : Set (Fin n → ℝ)) (u v : MvPolynomial (Fin n) ℝ) :
    bicriteriaSlice K u v 0 = argminSet K (polyEval u) := by
  ext x; simp [bicriteriaSlice, bicriteriaPoly]

/-- At `t = 1`, `W_1 = argmin_K v`. -/
@[simp]
theorem bicriteriaSlice_one (K : Set (Fin n → ℝ)) (u v : MvPolynomial (Fin n) ℝ) :
    bicriteriaSlice K u v 1 = argminSet K (polyEval v) := by
  ext x; simp [bicriteriaSlice, bicriteriaPoly]

/-- The union `W_T = ⋃_{t ∈ T} W_t` (`\label{eq:WT}`). -/
noncomputable def bicriteriaUnion (K : Set (Fin n → ℝ)) (u v : MvPolynomial (Fin n) ℝ)
    (T : Set ℝ) : Set (Fin n → ℝ) :=
  ⋃ t ∈ T, bicriteriaSlice K u v t

@[simp, grind =]
theorem mem_bicriteriaUnion_iff {K : Set (Fin n → ℝ)} {u v : MvPolynomial (Fin n) ℝ}
    {T : Set ℝ} {x : Fin n → ℝ} :
    x ∈ bicriteriaUnion K u v T ↔ ∃ t ∈ T, x ∈ bicriteriaSlice K u v t := by
  simp only [bicriteriaUnion, mem_iUnion, exists_prop]

end PolynomialSetup

/-! ### Topological Lemmas `(T1)`–`(T3)` -/

section TopologicalFacts

/-- `(T1)`: A union of connected sets sharing a common point `x₀` is connected. -/
theorem isConnected_iUnion_of_common {ι : Type*} [Nonempty ι] {X : Type*} [TopologicalSpace X]
    {S : ι → Set X} (hS : ∀ i, IsConnected (S i)) {x₀ : X} (hx₀ : ∀ i, x₀ ∈ S i) :
    IsConnected (⋃ i, S i) := by
  refine ⟨⟨x₀, mem_iUnion.mpr ⟨Classical.arbitrary ι, hx₀ _⟩⟩, ?_⟩
  rw [← sUnion_range]
  exact isPreconnected_sUnion x₀ (range S) (by rintro _ ⟨i, rfl⟩; exact hx₀ i)
    (by rintro _ ⟨i, rfl⟩; exact (hS i).isPreconnected)

/-- `(T2)`: Connectedness is preserved under homeomorphisms. -/
theorem homeomorph_isConnected_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ConnectedSpace X ↔ ConnectedSpace Y :=
  e.connectedSpace_iff

/-- `(T3)` for `[0, ∞)`: `X × Set.Ici (0 : ℝ)` is connected iff `X` is connected. -/
theorem isConnected_prod_Ici_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    IsConnected (S ×ˢ Set.Ici (0 : ℝ)) ↔ IsConnected S := by
  constructor
  · intro h
    simpa [Set.fst_image_prod S nonempty_Ici] using h.image _ continuous_fst.continuousOn
  · intro h
    exact h.prod isConnected_Ici

/-- `(T3)` for `ℝ`: `X × ℝ` is connected iff `X` is connected. -/
theorem isConnected_prod_univ_real_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    IsConnected (S ×ˢ (Set.univ : Set ℝ)) ↔ IsConnected S := by
  constructor
  · intro h
    simpa [Set.fst_image_prod S Set.univ_nonempty] using h.image _ continuous_fst.continuousOn
  · intro h
    exact h.prod isConnected_univ

end TopologicalFacts

end Papers.arxiv_2610_01029
