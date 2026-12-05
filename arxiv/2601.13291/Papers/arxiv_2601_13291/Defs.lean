/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Core Definitions for Periodic Reflection BVPs with Piecewise Constant Arguments

Defines the shared mathematical objects from Sections 3–7 of Cabada–Cambeses-Franco
(`arXiv:2601.13291v1`):

* Involutions (`IsInvolutionOn`, `IsStrongInvolution`) and the piecewise-constant truncation
  argument `[t]` (`piecewiseArgInt`, `piecewiseArg`) on `I = [-T, T]`.
* The piecewise continuous function space `LambdaSpace` ($\Lambda$) and second-order Sobolev spaces
  `IsW21On` ($W^{2,1}(I)$) and `Omega2Space` ($\Omega^2$).
* Linear periodic boundary value problems with reflection and piecewise-constant arguments
  (`IsLinearBVP1Sol`, `IsLinearSolW21`) and the reflection-only special case `IsSimpBVP1Sol`.
* Explicit Green's function `greensGm` ($G_m$), matrix `greensMatrix` ($A$), and `greensHmm`
  ($H_{m,M}$), plus the Green's kernel characterization `IsGreensKernelTot1`.
* Associated Dirichlet eigenvalue problems `IsDirichletEigenShift`, `IsDirichletEigenSimp`,
  `IsDirichletEigenFull`, and `IsDirichletEigenPiecewise`, plus Carathéodory conditions
  `IsCaratheodoryFun`, nonlinear problem `IsNonlinearBVPSol`, and stationary NLS equation
  `IsNonlocalNLSSol`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

/-! ### Section 1: Symmetric interval, involutions, and piecewise-constant argument `[t]` -/

/-- The closed symmetric interval `I = [-T, T]`. -/
def symInterval (T : ℝ) : Set ℝ := Set.Icc (-T) T

lemma symInterval_def (T : ℝ) : symInterval T = Set.Icc (-T) T := by rw [symInterval]

@[simp] lemma mem_symInterval_iff {T t : ℝ} : t ∈ symInterval T ↔ -T ≤ t ∧ t ≤ T := Iff.rfl

/-- An involution on `A ⊆ ℝ` with `|A| > 1` is a map `f : A → A` not equal to `id` satisfying
`f (f x) = x` on `A` (Definition in Section 3). -/
def IsInvolutionOn (A : Set ℝ) (f : ℝ → ℝ) : Prop :=
  A.Nontrivial ∧ MapsTo f A A ∧ ¬ Set.EqOn f id A ∧ ∀ x ∈ A, f (f x) = x

lemma isInvolutionOn_def (A : Set ℝ) (f : ℝ → ℝ) : IsInvolutionOn A f =
    (A.Nontrivial ∧ MapsTo f A A ∧ ¬ Set.EqOn f id A ∧ ∀ x ∈ A, f (f x) = x) := by
  rw [IsInvolutionOn]

@[simp] lemma isInvolutionOn_iff {A : Set ℝ} {f : ℝ → ℝ} :
    IsInvolutionOn A f ↔
      A.Nontrivial ∧ MapsTo f A A ∧ ¬ Set.EqOn f id A ∧ ∀ x ∈ A, f (f x) = x :=
  Iff.rfl

/-- A strong involution is an involution on all of `ℝ`. -/
def IsStrongInvolution (f : ℝ → ℝ) : Prop := IsInvolutionOn Set.univ f

lemma isStrongInvolution_def (f : ℝ → ℝ) : IsStrongInvolution f = IsInvolutionOn Set.univ f := by
  rw [IsStrongInvolution]

@[simp] lemma isStrongInvolution_iff {f : ℝ → ℝ} :
    IsStrongInvolution f ↔ IsInvolutionOn Set.univ f := Iff.rfl

/-- Integer-valued piecewise-constant argument `[t]`: equals `n` on `[n, n+1)` and `-n` on
`(-n-1, -n]` (`n ∈ ℕ`), i.e. truncation toward zero. -/
def piecewiseArgInt (t : ℝ) : ℤ :=
  if 0 ≤ t then ⌊t⌋ else -⌊-t⌋

lemma piecewiseArgInt_def (t : ℝ) :
    piecewiseArgInt t = if 0 ≤ t then ⌊t⌋ else -⌊-t⌋ := by rw [piecewiseArgInt]

/-- Real-valued piecewise-constant argument `[t]`. -/
def piecewiseArg (t : ℝ) : ℝ := (piecewiseArgInt t : ℝ)

lemma piecewiseArg_def (t : ℝ) : piecewiseArg t = (piecewiseArgInt t : ℝ) := by rw [piecewiseArg]

@[simp] lemma piecewiseArg_zero : piecewiseArg 0 = 0 := by
  simp [piecewiseArg, piecewiseArgInt]

@[simp] lemma piecewiseArgInt_zero : piecewiseArgInt 0 = 0 := by
  simp [piecewiseArgInt]

@[simp] lemma piecewiseArgInt_neg (t : ℝ) : piecewiseArgInt (-t) = -piecewiseArgInt t := by
  unfold piecewiseArgInt
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 : 0 ≤ -t := by linarith
    have h2 : ¬ 0 ≤ t := not_le.mpr ht
    simp [h1, h2]
  · simp
  · have h1 : ¬ 0 ≤ -t := not_le.mpr (by linarith)
    have h2 : 0 ≤ t := ht.le
    simp [h1, h2]

@[simp] lemma piecewiseArg_neg (t : ℝ) : piecewiseArg (-t) = -piecewiseArg t := by
  simp [piecewiseArg]

/-- The finite set `D = {-[T], ..., 0, ..., [T]}` of integer jump points inside `[-T, T]`. -/
def jumpIndices (T : ℝ) : Finset ℤ := Finset.Icc (-⌊T⌋) ⌊T⌋

lemma jumpIndices_def (T : ℝ) : jumpIndices T = Finset.Icc (-⌊T⌋) ⌊T⌋ := by rw [jumpIndices]

@[simp] lemma mem_jumpIndices_iff {T : ℝ} {j : ℤ} :
    j ∈ jumpIndices T ↔ -⌊T⌋ ≤ j ∧ j ≤ ⌊T⌋ :=
  Finset.mem_Icc

/-- Real image of `D = {-[T], ..., 0, ..., [T]}` as a subset of `ℝ`. -/
def jumpPoints (T : ℝ) : Set ℝ := (fun j : ℤ ↦ (j : ℝ)) '' (jumpIndices T : Set ℤ)

lemma jumpPoints_def (T : ℝ) :
    jumpPoints T = (fun j : ℤ ↦ (j : ℝ)) '' (jumpIndices T : Set ℤ) := by rw [jumpPoints]

/-- Augmented singular set `D_t = D ∪ {t, -t}`. -/
def jumpPointsWith (T t : ℝ) : Set ℝ := jumpPoints T ∪ {t, -t}

lemma jumpPointsWith_def (T t : ℝ) : jumpPointsWith T t = jumpPoints T ∪ {t, -t} := by
  rw [jumpPointsWith]

/-- Cell `J_j = {r ∈ [-T, T] | [r] = j}` for `j ∈ ℤ`. -/
def piecewiseCell (T : ℝ) (j : ℤ) : Set ℝ :=
  {r ∈ symInterval T | piecewiseArgInt r = j}

lemma piecewiseCell_def (T : ℝ) (j : ℤ) :
    piecewiseCell T j = {r ∈ symInterval T | piecewiseArgInt r = j} := by rw [piecewiseCell]

@[simp] lemma mem_piecewiseCell_iff {T : ℝ} {j : ℤ} {r : ℝ} :
    r ∈ piecewiseCell T j ↔ r ∈ symInterval T ∧ piecewiseArgInt r = j := Iff.rfl

/-! ### Section 2: Function spaces `Λ`, `W^{2,1}(I)`, `Ω²`, and linear BVPs -/

/-- The space `Λ` of piecewise continuous functions on `I = [-T, T]` that are continuous away
from `D \ {0}`, right-continuous at `k ∈ D \ {0}` (`k < T`), and admit finite left limits at
`k ∈ D \ {0}` (`-T < k`). -/
def LambdaSpace (T : ℝ) : Set (ℝ → ℝ) :=
  {v : ℝ → ℝ |
    (∀ t ∈ symInterval T, t ∉ jumpPoints T \ {0} → ContinuousWithinAt v (symInterval T) t) ∧
    (∀ k : ℤ, k ∈ jumpIndices T → k ≠ 0 → -T < (k : ℝ) →
      ∃ l : ℝ, Tendsto v (𝓝[<] (k : ℝ)) (𝓝 l)) ∧
    (∀ k : ℤ, k ∈ jumpIndices T → k ≠ 0 → (k : ℝ) < T →
      Tendsto v (𝓝[>] (k : ℝ)) (𝓝 (v k)))}

lemma lambdaSpace_def (T : ℝ) : LambdaSpace T =
    {v : ℝ → ℝ |
      (∀ t ∈ symInterval T, t ∉ jumpPoints T \ {0} → ContinuousWithinAt v (symInterval T) t) ∧
      (∀ k : ℤ, k ∈ jumpIndices T → k ≠ 0 → -T < (k : ℝ) →
        ∃ l : ℝ, Tendsto v (𝓝[<] (k : ℝ)) (𝓝 l)) ∧
      (∀ k : ℤ, k ∈ jumpIndices T → k ≠ 0 → (k : ℝ) < T →
        Tendsto v (𝓝[>] (k : ℝ)) (𝓝 (v k)))} := by
  rw [LambdaSpace]

/-- The Sobolev space `W^{2,1}([-T, T]) = {v ∈ C¹([-T, T]) | v' ∈ AC([-T, T])}` (Section 3),
where `v'` agrees with the true derivative on `I`. -/
def IsW21On (T : ℝ) (v : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 v (symInterval T) ∧
    AbsolutelyContinuousOnInterval (deriv v) (-T) T

lemma isW21On_def (T : ℝ) (v : ℝ → ℝ) : IsW21On T v =
    (ContDiffOn ℝ 1 v (symInterval T) ∧
      AbsolutelyContinuousOnInterval (deriv v) (-T) T) := by
  rw [IsW21On]

@[simp] lemma isW21On_iff {T : ℝ} {v : ℝ → ℝ} :
    IsW21On T v ↔
      ContDiffOn ℝ 1 v (symInterval T) ∧
        AbsolutelyContinuousOnInterval (deriv v) (-T) T :=
  Iff.rfl

/-- The solution space `Ω² = {v ∈ W^{2,1}(I) | ∃ g ∈ Λ, v'' = g a.e. on I}`. -/
def Omega2Space (T : ℝ) : Set (ℝ → ℝ) :=
  {v : ℝ → ℝ | IsW21On T v ∧
    ∃ g ∈ LambdaSpace T,
      ∀ᵐ t ∂volume.restrict (symInterval T), HasDerivAt (deriv v) (g t) t}

lemma omega2Space_def (T : ℝ) : Omega2Space T =
    {v : ℝ → ℝ | IsW21On T v ∧
      ∃ g ∈ LambdaSpace T,
        ∀ᵐ t ∂volume.restrict (symInterval T), HasDerivAt (deriv v) (g t) t} := by
  rw [Omega2Space]

/-- Solution of Problem (tot1) in `W^{2,1}([-T, T])` for general `σ ∈ L¹(I)`:
`v''(t) + m v(-t) + M v([t]) = σ(t)` a.e. `t ∈ I`, `v(T) = v(-T)`, `v'(-T) = v'(T)`. -/
def IsLinearSolW21 (T m M : ℝ) (σ v : ℝ → ℝ) : Prop :=
  IsW21On T v ∧
    (∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv v) (σ t - m * v (-t) - M * v (piecewiseArg t)) t) ∧
    v T = v (-T) ∧ deriv v (-T) = deriv v T

lemma isLinearSolW21_def (T m M : ℝ) (σ v : ℝ → ℝ) : IsLinearSolW21 T m M σ v =
    (IsW21On T v ∧
      (∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv v) (σ t - m * v (-t) - M * v (piecewiseArg t)) t) ∧
      v T = v (-T) ∧ deriv v (-T) = deriv v T) := by
  rw [IsLinearSolW21]

@[simp] lemma isLinearSolW21_iff {T m M : ℝ} {σ v : ℝ → ℝ} :
    IsLinearSolW21 T m M σ v ↔
      IsW21On T v ∧
        (∀ᵐ t ∂volume.restrict (symInterval T),
          HasDerivAt (deriv v) (σ t - m * v (-t) - M * v (piecewiseArg t)) t) ∧
        v T = v (-T) ∧ deriv v (-T) = deriv v T :=
  Iff.rfl

/-- Solution of Problem (tot1) in `Ω²` (`v ∈ Ω²` satisfying the periodic BVP). -/
def IsLinearBVP1Sol (T m M : ℝ) (σ v : ℝ → ℝ) : Prop :=
  v ∈ Omega2Space T ∧
    (∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv v) (σ t - m * v (-t) - M * v (piecewiseArg t)) t) ∧
    v T = v (-T) ∧ deriv v (-T) = deriv v T

lemma isLinearBVP1Sol_def (T m M : ℝ) (σ v : ℝ → ℝ) : IsLinearBVP1Sol T m M σ v =
    (v ∈ Omega2Space T ∧
      (∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv v) (σ t - m * v (-t) - M * v (piecewiseArg t)) t) ∧
      v T = v (-T) ∧ deriv v (-T) = deriv v T) := by
  rw [IsLinearBVP1Sol]

/-- Solution of the reduced problem (simp1), `v''(t) + m v(-t) = σ(t)`, with periodic BCs. -/
def IsSimpBVP1Sol (T m : ℝ) (σ v : ℝ → ℝ) : Prop :=
  IsLinearSolW21 T m 0 σ v

lemma isSimpBVP1Sol_def (T m : ℝ) (σ v : ℝ → ℝ) :
    IsSimpBVP1Sol T m σ v = IsLinearSolW21 T m 0 σ v := by rw [IsSimpBVP1Sol]

@[simp] lemma isSimpBVP1Sol_iff {T m : ℝ} {σ v : ℝ → ℝ} :
    IsSimpBVP1Sol T m σ v ↔ IsLinearSolW21 T m 0 σ v := Iff.rfl

/-! ### Section 3: Explicit Green's functions `G_m` and `H_{m,M}` -/

/-- Non-resonance hypothesis `|m| ≠ (k π / T)²` for `k ∈ ℕ`. -/
def IsNonResonantSimp (T m : ℝ) : Prop :=
  ∀ k : ℕ, |m| ≠ (k * Real.pi / T) ^ 2

lemma isNonResonantSimp_def (T m : ℝ) :
    IsNonResonantSimp T m = ∀ k : ℕ, |m| ≠ (k * Real.pi / T) ^ 2 := by rw [IsNonResonantSimp]

@[simp] lemma isNonResonantSimp_iff {T m : ℝ} :
    IsNonResonantSimp T m ↔ ∀ k : ℕ, |m| ≠ (k * Real.pi / T) ^ 2 := Iff.rfl

/-- Canonical symmetry reduction sending `(t, s)` into the triangle `-t ≤ s ≤ t` using
`(t, s) ↦ (s, t)` and `(t, s) ↦ (-t, -s)`. -/
def foldTriangle (t s : ℝ) : ℝ × ℝ :=
  if -t ≤ s ∧ s ≤ t then (t, s)
  else if -s ≤ t ∧ t ≤ s then (s, t)
  else if t ≤ s ∧ s ≤ -t then (-t, -s)
  else (-s, -t)

lemma foldTriangle_def (t s : ℝ) : foldTriangle t s =
    (if -t ≤ s ∧ s ≤ t then (t, s)
    else if -s ≤ t ∧ t ≤ s then (s, t)
    else if t ≤ s ∧ s ≤ -t then (-t, -s)
    else (-s, -t)) := by rw [foldTriangle]

/-- Formula `(gexplicita)` for `G_m(t, s)` on `-t ≤ s ≤ t` when `m > 0`. -/
def greensGmTriPos (T m t s : ℝ) : ℝ :=
  let β := Real.sqrt m
  (Real.cos (β * s) * Real.cos (β * (t - T)) / Real.sin (β * T) +
    Real.sinh (β * s) * Real.sinh (β * (t - T)) / Real.sinh (β * T)) / (2 * β)

lemma greensGmTriPos_def (T m t s : ℝ) : greensGmTriPos T m t s =
    (Real.cos (Real.sqrt m * s) * Real.cos (Real.sqrt m * (t - T)) / Real.sin (Real.sqrt m * T) +
      Real.sinh (Real.sqrt m * s) * Real.sinh (Real.sqrt m * (t - T)) /
        Real.sinh (Real.sqrt m * T)) / (2 * Real.sqrt m) := by rw [greensGmTriPos]

/-- Formula `(expgnegativa)` for `G_m(t, s)` on `-t ≤ s ≤ t` when `m < 0`. -/
def greensGmTriNeg (T m t s : ℝ) : ℝ :=
  let α := Real.sqrt (-m)
  (Real.sin (α * s) * Real.sin (α * (t - T)) / Real.sin (α * T) -
    Real.cosh (α * s) * Real.cosh (α * (t - T)) / Real.sinh (α * T)) / (2 * α)

lemma greensGmTriNeg_def (T m t s : ℝ) : greensGmTriNeg T m t s =
    (Real.sin (Real.sqrt (-m) * s) * Real.sin (Real.sqrt (-m) * (t - T)) /
        Real.sin (Real.sqrt (-m) * T) -
      Real.cosh (Real.sqrt (-m) * s) * Real.cosh (Real.sqrt (-m) * (t - T)) /
        Real.sinh (Real.sqrt (-m) * T)) / (2 * Real.sqrt (-m)) := by rw [greensGmTriNeg]

/-- Green's function `G_m(t, s)` for Problem `(simp1)` extended by symmetry. -/
def greensGm (T m t s : ℝ) : ℝ :=
  let p := foldTriangle t s
  if 0 < m then greensGmTriPos T m p.1 p.2
  else if m < 0 then greensGmTriNeg T m p.1 p.2
  else 0

lemma greensGm_def (T m t s : ℝ) : greensGm T m t s =
    let p := foldTriangle t s
    if 0 < m then greensGmTriPos T m p.1 p.2
    else if m < 0 then greensGmTriNeg T m p.1 p.2
    else 0 := by rw [greensGm]

/-- Coupling matrix `A` (`L605–622`) indexed by `D = jumpIndices T` with entries
`δ_{l, j} + M ∫_{J_j} G_m(l, r) dr`. -/
def greensMatrix (T m M : ℝ) : Matrix (jumpIndices T) (jumpIndices T) ℝ :=
  fun l j ↦
    (if l = j then (1 : ℝ) else 0) +
      M * ∫ r in (-T)..T, if piecewiseArgInt r = (j : ℤ) then greensGm T m (l : ℝ) r else 0

lemma greensMatrix_def (T m M : ℝ) (l j : jumpIndices T) : greensMatrix T m M l j =
    (if l = j then (1 : ℝ) else 0) +
      M * ∫ r in (-T)..T,
        if piecewiseArgInt r = (j : ℤ) then greensGm T m (l : ℝ) r else 0 := by
  rw [greensMatrix]

/-- Explicit Green's function `H_{m, M}(t, s)` built from `G_m` and `A⁻¹` (`L592`) when
`IsNonResonantSimp T m` and `Invertible (greensMatrix T m M)`. -/
def greensHmmExplicit (T m M t s : ℝ) : ℝ :=
  let Ainv := (greensMatrix T m M)⁻¹
  greensGm T m t s -
    M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
      greensGm T m (j : ℝ) s * Ainv i j *
        ∫ r in (-T)..T, if piecewiseArgInt r = (i : ℤ) then greensGm T m t r else 0

lemma greensHmmExplicit_def (T m M t s : ℝ) : greensHmmExplicit T m M t s =
    greensGm T m t s -
      M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        greensGm T m (j : ℝ) s * (greensMatrix T m M)⁻¹ i j *
          ∫ r in (-T)..T, if piecewiseArgInt r = (i : ℤ) then greensGm T m t r else 0 := by
  rw [greensHmmExplicit]

/-- Explicit Green's function `H_{0, M}(t, s)` when `m = 0`, `M ≠ 0`, and `T ∈ (0, 1]`. -/
def greensHmmZeroSmall (T M t s : ℝ) : ℝ :=
  1 / (2 * M * T) +
    (if s < t then t - s else 0) - (if s < 0 then -s else 0) -
    (t ^ 2 + 2 * t * T) / (4 * T) + (t * s) / (2 * T)

lemma greensHmmZeroSmall_def (T M t s : ℝ) : greensHmmZeroSmall T M t s =
    1 / (2 * M * T) +
      (if s < t then t - s else 0) - (if s < 0 then -s else 0) -
      (t ^ 2 + 2 * t * T) / (4 * T) + (t * s) / (2 * T) := by
  rw [greensHmmZeroSmall]

/-- Predicate stating that `H : ℝ → ℝ → ℝ` is the continuous Green's kernel of Problem
`(tot1)`: continuous on `I × I`, and for every `σ ∈ L¹(I)`, the integral operator with kernel `H`
gives a `W^{2,1}(I)` periodic solution and reproduces every `W^{2,1}(I)` periodic solution. -/
def IsGreensKernelTot1 (T m M : ℝ) (H : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧
    ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T) ∧
    (∀ σ : ℝ → ℝ, IntegrableOn σ (symInterval T) →
      IsLinearSolW21 T m M σ (fun t ↦ ∫ s in (-T)..T, H t s * σ s)) ∧
    (∀ σ v : ℝ → ℝ, IntegrableOn σ (symInterval T) → IsLinearSolW21 T m M σ v →
      ∀ t ∈ symInterval T, v t = ∫ s in (-T)..T, H t s * σ s)

lemma isGreensKernelTot1_def (T m M : ℝ) (H : ℝ → ℝ → ℝ) : IsGreensKernelTot1 T m M H =
    (0 < T ∧
      ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T) ∧
      (∀ σ : ℝ → ℝ, IntegrableOn σ (symInterval T) →
        IsLinearSolW21 T m M σ (fun t ↦ ∫ s in (-T)..T, H t s * σ s)) ∧
      (∀ σ v : ℝ → ℝ, IntegrableOn σ (symInterval T) → IsLinearSolW21 T m M σ v →
        ∀ t ∈ symInterval T, v t = ∫ s in (-T)..T, H t s * σ s)) := by
  rw [IsGreensKernelTot1]

@[simp] lemma isGreensKernelTot1_iff {T m M : ℝ} {H : ℝ → ℝ → ℝ} :
    IsGreensKernelTot1 T m M H ↔
      0 < T ∧
        ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T) ∧
        (∀ σ : ℝ → ℝ, IntegrableOn σ (symInterval T) →
          IsLinearSolW21 T m M σ (fun t ↦ ∫ s in (-T)..T, H t s * σ s)) ∧
        (∀ σ v : ℝ → ℝ, IntegrableOn σ (symInterval T) → IsLinearSolW21 T m M σ v →
          ∀ t ∈ symInterval T, v t = ∫ s in (-T)..T, H t s * σ s) := Iff.rfl

/-- Canonical Green's function `H_{m, M}` of Problem `(tot1)`: equals `greensHmmExplicit` when
`G_m` exists and `greensMatrix T m M` is invertible, `greensHmmZeroSmall` when `m = 0, M ≠ 0,
T ≤ 1`, and any existing Green's kernel otherwise. -/
def greensHmm (T m M : ℝ) : ℝ → ℝ → ℝ := by
  classical
  exact if h : IsNonResonantSimp T m ∧ IsUnit (greensMatrix T m M).det then
    greensHmmExplicit T m M
  else if h0 : m = 0 ∧ M ≠ 0 ∧ 0 < T ∧ T ≤ 1 then
    greensHmmZeroSmall T M
  else if hex : ∃ H : ℝ → ℝ → ℝ, IsGreensKernelTot1 T m M H then
    hex.choose
  else fun _ _ ↦ 0

lemma greensHmm_of_nonResonant {T m M : ℝ} (hm : IsNonResonantSimp T m)
    (hdet : IsUnit (greensMatrix T m M).det) :
    greensHmm T m M = greensHmmExplicit T m M := by
  classical
  rw [greensHmm, dite_eq_left ⟨hm, hdet⟩]

lemma greensHmm_of_zero_small {T m M : ℝ} (hm : m = 0) (hM : M ≠ 0) (hT0 : 0 < T) (hT1 : T ≤ 1) :
    greensHmm T m M = greensHmmZeroSmall T M := by
  classical
  have hnot : ¬ (IsNonResonantSimp T m ∧ IsUnit (greensMatrix T m M).det) := by
    intro h
    exact (h.1 0) (by simp [hm])
  rw [greensHmm, dite_eq_right hnot, dite_eq_left ⟨hm, hM, hT0, hT1⟩]

lemma greensHmm_of_isGreensKernel {T m M : ℝ} {H : ℝ → ℝ → ℝ}
    (hnot : ¬ (IsNonResonantSimp T m ∧ IsUnit (greensMatrix T m M).det))
    (hnot0 : ¬ (m = 0 ∧ M ≠ 0 ∧ 0 < T ∧ T ≤ 1))
    (hH : IsGreensKernelTot1 T m M H) :
    IsGreensKernelTot1 T m M (greensHmm T m M) := by
  classical
  have hex : ∃ K : ℝ → ℝ → ℝ, IsGreensKernelTot1 T m M K := ⟨H, hH⟩
  rw [greensHmm, dite_eq_right hnot, dite_eq_right hnot0, dite_eq_left hex]
  exact hex.choose_spec

/-! ### Section 4: Dirichlet eigenvalue problems from Section 6 -/

/-- Shifted Dirichlet operator equation `(znoentero)` (`s₀ ∉ ℕ`) / `(zentero)` (`s₀ ∈ ℕ`):
written uniformly in piecewise form matching `L930–957`. -/
def dirichletShiftRHS (T m M s₀ : ℝ) (z : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if ∃ n : ℕ, s₀ = (n : ℝ) then
    if t < -s₀ then
      -m * z (-t - 2 * s₀) - M * z (-T + piecewiseArg (T + t + s₀) - s₀)
    else if t < T - 2 * s₀ then
      -m * z (-t - 2 * s₀) - M * z (T + piecewiseArg (-T + t + s₀) - s₀)
    else
      -m * z (-t - 2 * s₀ + 2 * T) - M * z (T + piecewiseArg (-T + t + s₀) - s₀)
  else
    let cut := min (piecewiseArg s₀ + 1 - s₀ - T) (-s₀)
    if t < cut then
      -m * z (-t - 2 * s₀) - M * z (T + piecewiseArg (T + t + s₀) - s₀)
    else if t < -s₀ then
      -m * z (-t - 2 * s₀) - M * z (-T + piecewiseArg (T + t + s₀) - s₀)
    else if t < T - 2 * s₀ then
      -m * z (-t - 2 * s₀) - M * z (T + piecewiseArg (-T + t + s₀) - s₀)
    else
      -m * z (-t - 2 * s₀ + 2 * T) - M * z (T + piecewiseArg (-T + t + s₀) - s₀)

lemma dirichletShiftRHS_of_nat {T m M s₀ : ℝ} (hn : ∃ n : ℕ, s₀ = (n : ℝ)) (z : ℝ → ℝ) (t : ℝ) :
    dirichletShiftRHS T m M s₀ z t =
      if t < -s₀ then
        -m * z (-t - 2 * s₀) - M * z (-T + piecewiseArg (T + t + s₀) - s₀)
      else if t < T - 2 * s₀ then
        -m * z (-t - 2 * s₀) - M * z (T + piecewiseArg (-T + t + s₀) - s₀)
      else
        -m * z (-t - 2 * s₀ + 2 * T) - M * z (T + piecewiseArg (-T + t + s₀) - s₀) := by
  classical
  rw [dirichletShiftRHS, ite_eq_left hn]

lemma dirichletShiftRHS_of_not_nat {T m M s₀ : ℝ} (hn : ¬ ∃ n : ℕ, s₀ = (n : ℝ))
    (z : ℝ → ℝ) (t : ℝ) :
    dirichletShiftRHS T m M s₀ z t =
      let cut := min (piecewiseArg s₀ + 1 - s₀ - T) (-s₀)
      if t < cut then
        -m * z (-t - 2 * s₀) - M * z (T + piecewiseArg (T + t + s₀) - s₀)
      else if t < -s₀ then
        -m * z (-t - 2 * s₀) - M * z (-T + piecewiseArg (T + t + s₀) - s₀)
      else if t < T - 2 * s₀ then
        -m * z (-t - 2 * s₀) - M * z (T + piecewiseArg (-T + t + s₀) - s₀)
      else
        -m * z (-t - 2 * s₀ + 2 * T) - M * z (T + piecewiseArg (-T + t + s₀) - s₀) := by
  classical
  rw [dirichletShiftRHS, ite_eq_right hn]

/-- `M` is a Dirichlet eigenvalue of the shifted problem `(znoentero)`/`(zentero)` at parameter
`s₀ ∈ [0, T]` if there exists a nontrivial `W^{2,1}(I)` function `z` with `z(-T) = z(T) = 0` and
`z''(t) = dirichletShiftRHS T m M s₀ z t` a.e. on `I`. -/
def IsDirichletEigenShift (T m s₀ M : ℝ) : Prop :=
  ∃ z : ℝ → ℝ, IsW21On T z ∧ (∃ t ∈ symInterval T, z t ≠ 0) ∧
    z (-T) = 0 ∧ z T = 0 ∧
    (∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv z) (dirichletShiftRHS T m M s₀ z t) t)

lemma isDirichletEigenShift_def (T m s₀ M : ℝ) : IsDirichletEigenShift T m s₀ M =
    (∃ z : ℝ → ℝ, IsW21On T z ∧ (∃ t ∈ symInterval T, z t ≠ 0) ∧
      z (-T) = 0 ∧ z T = 0 ∧
      (∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv z) (dirichletShiftRHS T m M s₀ z t) t)) := by
  rw [IsDirichletEigenShift]

/-- `M` is a Dirichlet eigenvalue of `(ausim)`: `z''(t) = -m z(-t) - M z([t])`,
`z(-T) = z(T) = 0`. -/
def IsDirichletEigenFull (T m M : ℝ) : Prop :=
  ∃ z : ℝ → ℝ, IsW21On T z ∧ (∃ t ∈ symInterval T, z t ≠ 0) ∧
    z (-T) = 0 ∧ z T = 0 ∧
    (∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv z) (-m * z (-t) - M * z (piecewiseArg t)) t)

lemma isDirichletEigenFull_def (T m M : ℝ) : IsDirichletEigenFull T m M =
    (∃ z : ℝ → ℝ, IsW21On T z ∧ (∃ t ∈ symInterval T, z t ≠ 0) ∧
      z (-T) = 0 ∧ z T = 0 ∧
      (∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv z) (-m * z (-t) - M * z (piecewiseArg t)) t)) := by
  rw [IsDirichletEigenFull]

/-- `m` is a Dirichlet eigenvalue of `(autovalorm)`: `z''(t) = -m z(-t)`, `z(-T) = z(T) = 0`. -/
def IsDirichletEigenSimp (T m : ℝ) : Prop := IsDirichletEigenFull T m 0

lemma isDirichletEigenSimp_def (T m : ℝ) :
    IsDirichletEigenSimp T m = IsDirichletEigenFull T m 0 := by rw [IsDirichletEigenSimp]

@[simp] lemma isDirichletEigenSimp_iff {T m : ℝ} :
    IsDirichletEigenSimp T m ↔ IsDirichletEigenFull T m 0 := Iff.rfl

/-- `M` is a Dirichlet eigenvalue of `(zsinxelo)`: `z''(t) = -M z([t])`, `z(-T) = z(T) = 0`. -/
def IsDirichletEigenPiecewise (T M : ℝ) : Prop := IsDirichletEigenFull T 0 M

lemma isDirichletEigenPiecewise_def (T M : ℝ) :
    IsDirichletEigenPiecewise T M = IsDirichletEigenFull T 0 M := by
  rw [IsDirichletEigenPiecewise]

@[simp] lemma isDirichletEigenPiecewise_iff {T M : ℝ} :
    IsDirichletEigenPiecewise T M ↔ IsDirichletEigenFull T 0 M := Iff.rfl

/-! ### Section 5: Carathéodory conditions and nonlinear problem `(nolinear2)` -/

/-- Standard Carathéodory conditions (`L1534–1543` with `|z| < R` included) for
`f : ℝ → ℝ → ℝ → ℝ → ℝ` on `I = [-T, T]`: `2T`-periodic in `t`, continuous in `(x, y, z)` a.e.,
measurable in `t`, and locally `L¹`-bounded on `|x|, |y|, |z| < R`. -/
def IsCaratheodoryFun (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t x y z, f (t + 2 * T) x y z = f t x y z) ∧
  (∀ᵐ t ∂volume.restrict (symInterval T),
    Continuous (fun p : ℝ × ℝ × ℝ ↦ f t p.1 p.2.1 p.2.2)) ∧
  (∀ x y z : ℝ, AEStronglyMeasurable (fun t ↦ f t x y z) (volume.restrict (symInterval T))) ∧
  (∀ R : ℝ, 0 < R → ∃ h : ℝ → ℝ, IntegrableOn h (symInterval T) ∧
    ∀ᵐ t ∂volume.restrict (symInterval T),
      ∀ x y z : ℝ, |x| < R → |y| < R → |z| < R → |f t x y z| ≤ h t)

lemma isCaratheodoryFun_def (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : IsCaratheodoryFun T f =
    ((∀ t x y z, f (t + 2 * T) x y z = f t x y z) ∧
    (∀ᵐ t ∂volume.restrict (symInterval T),
      Continuous (fun p : ℝ × ℝ × ℝ ↦ f t p.1 p.2.1 p.2.2)) ∧
    (∀ x y z : ℝ, AEStronglyMeasurable (fun t ↦ f t x y z) (volume.restrict (symInterval T))) ∧
    (∀ R : ℝ, 0 < R → ∃ h : ℝ → ℝ, IntegrableOn h (symInterval T) ∧
      ∀ᵐ t ∂volume.restrict (symInterval T),
        ∀ x y z : ℝ, |x| < R → |y| < R → |z| < R → |f t x y z| ≤ h t)) := by
  rw [IsCaratheodoryFun]

/-- Solution of the nonlinear periodic problem `(nolinear2)`:
`v''(t) = f(t, v(t), v(-t), v([t]))` a.e. `t ∈ I`, `v(-T) = v(T)`, `v'(-T) = v'(T)`. -/
def IsNonlinearBVPSol (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) (v : ℝ → ℝ) : Prop :=
  IsW21On T v ∧
    (∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv v) (f t (v t) (v (-t)) (v (piecewiseArg t))) t) ∧
    v (-T) = v T ∧ deriv v (-T) = deriv v T

lemma isNonlinearBVPSol_def (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) (v : ℝ → ℝ) :
    IsNonlinearBVPSol T f v =
      (IsW21On T v ∧
        (∀ᵐ t ∂volume.restrict (symInterval T),
          HasDerivAt (deriv v) (f t (v t) (v (-t)) (v (piecewiseArg t))) t) ∧
        v (-T) = v T ∧ deriv v (-T) = deriv v T) := by
  rw [IsNonlinearBVPSol]

@[simp] lemma isNonlinearBVPSol_iff {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ → ℝ} {v : ℝ → ℝ} :
    IsNonlinearBVPSol T f v ↔
      IsW21On T v ∧
        (∀ᵐ t ∂volume.restrict (symInterval T),
          HasDerivAt (deriv v) (f t (v t) (v (-t)) (v (piecewiseArg t))) t) ∧
        v (-T) = v T ∧ deriv v (-T) = deriv v T :=
  Iff.rfl

/-- Stationary nonlocal nonlinear Schrödinger equation `(prorixi)` with reflection and
piecewise-constant argument:
`μ ϕ(x) = -(ħ² / (2 m_p)) ϕ''(x) + α |ϕ([x])|² ϕ(x) + β ϕ(-x)`. -/
def IsNonlocalNLSSol (T hbar mp alpha beta mu : ℝ) (phi : ℝ → ℝ) : Prop :=
  IsW21On T phi ∧
    (∀ᵐ x ∂volume.restrict (symInterval T),
      HasDerivAt (deriv phi)
        ((alpha * (phi (piecewiseArg x)) ^ 2 * phi x - mu * phi x + beta * phi (-x)) /
          (hbar ^ 2 / (2 * mp))) x) ∧
    phi (-T) = phi T ∧ deriv phi (-T) = deriv phi T

lemma isNonlocalNLSSol_def (T hbar mp alpha beta mu : ℝ) (phi : ℝ → ℝ) :
    IsNonlocalNLSSol T hbar mp alpha beta mu phi =
      (IsW21On T phi ∧
        (∀ᵐ x ∂volume.restrict (symInterval T),
          HasDerivAt (deriv phi)
            ((alpha * (phi (piecewiseArg x)) ^ 2 * phi x - mu * phi x + beta * phi (-x)) /
              (hbar ^ 2 / (2 * mp))) x) ∧
        phi (-T) = phi T ∧ deriv phi (-T) = deriv phi T) := by
  rw [IsNonlocalNLSSol]

end Papers.arxiv_2601_13291
