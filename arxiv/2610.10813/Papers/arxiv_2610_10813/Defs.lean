module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Core Definitions for Boarotto's Strong Legendre Analysis (`arXiv:2610.10813`)

Foundational types, canonical carriers, predicates, and `@[simp]` / `_def` APIs for
*Strong Legendre regularity and short-time analysis of abnormal curves* (`arXiv:2610.10813`),
using standard Lean axioms.

## Main declarations

* `splitFirst`, `splitTail`, `joinSplit`, `e1Vec`, `splitLinearEquiv`, `primitive`,
  `controlLength`, `controlEnergy`, `hNormSq`, `hNorm`, `IsAdmissibleVariation`.
* `KSpace`, `H1Space`, `H1Space.eval`, `H1Space.toLp`, `H1Space.toKSpace`,
  `H1Space.norm_sq_eq`, `H1Space.inner_eq`.
* `controlField`, `distributionOfFrame`, `IsControlledCurve`, `HasControlledTrajectory`,
  `controlledTrajectory`, `endpointMap`, `IsUnitSpeedOn`, `IsLebesguePointOn`.
* `IsAdjointLift`, `IsAbnormalLift`, `SatisfiesGoh`, `legendreFormAt`,
  `SatisfiesStrongLegendre`.
* `bracketTrilinear`, `legendreMatrix`, `gohMap`, `borderedMatrix`,
  `essentialPointSet`, `essentialGraph₀`, `essentialGraph`.

## Source correspondence

* `Legendre_paper.tex`: Sections 1--4.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Bundle Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

public section

/-! ### Control space `ℝ^d`, splitting `ℝ ⊕ ℝ^{d-1}`, and `H¹` / `K` Hilbert carriers -/

section ControlVectors

/-- Canonical first basis vector `e₁ ∈ ℝ^d` (`0` when `d = 0`). -/
def e1Vec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if h : 0 < d then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0

lemma e1Vec_def (d : ℕ) :
    e1Vec d = if h : 0 < d then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0 := by rfl

@[simp, grind =]
lemma norm_e1Vec {d : ℕ} (hd : 0 < d) : ‖e1Vec d‖ = 1 := by
  simp only [e1Vec, hd, ↓reduceDIte, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖(EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [EuclideanSpace.single]
    · intro b _ hb
      simp [EuclideanSpace.single, hb]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hsum, Real.sqrt_one]

/-- First scalar component `w₁` of a control vector `w ∈ ℝ^d` (`0` when `d = 0`). -/
def splitFirst {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : 0 < d then w ⟨0, h⟩ else 0

lemma splitFirst_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    splitFirst w = if h : 0 < d then w ⟨0, h⟩ else 0 := by rfl

@[grind =]
lemma splitFirst_apply {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    splitFirst w = w ⟨0, hd⟩ := by
  simp [splitFirst, hd]

@[simp]
lemma splitFirst_zero (d : ℕ) : splitFirst (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [splitFirst]

@[simp]
lemma splitFirst_add {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    splitFirst (u + v) = splitFirst u + splitFirst v := by
  by_cases hd : 0 < d <;> simp [splitFirst, hd]

@[simp]
lemma splitFirst_sub {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    splitFirst (u - v) = splitFirst u - splitFirst v := by
  by_cases hd : 0 < d <;> simp [splitFirst, hd]

@[simp]
lemma splitFirst_smul {d : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    splitFirst (c • w) = c * splitFirst w := by
  by_cases hd : 0 < d <;> simp [splitFirst, hd]

@[simp]
lemma splitFirst_e1Vec {d : ℕ} (hd : 0 < d) : splitFirst (e1Vec d) = 1 := by
  simp [splitFirst, e1Vec, hd, EuclideanSpace.single]

/-- Transverse components `(w₂, …, w_d) ∈ ℝ^{d-1}` of a control vector `w ∈ ℝ^d`. -/
def splitTail {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d - 1)) :=
  WithLp.toLp 2 (fun j : Fin (d - 1) ↦ w ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)

lemma splitTail_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    splitTail w = WithLp.toLp 2 (fun j : Fin (d - 1) ↦ w ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) := by
  rfl

@[simp, grind =]
lemma splitTail_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (j : Fin (d - 1)) :
    splitTail w j = w ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by rfl

@[simp]
lemma splitTail_zero (d : ℕ) : splitTail (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext j; simp

@[simp]
lemma splitTail_add {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    splitTail (u + v) = splitTail u + splitTail v := by
  ext j; simp

@[simp]
lemma splitTail_sub {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    splitTail (u - v) = splitTail u - splitTail v := by
  ext j; simp

@[simp]
lemma splitTail_smul {d : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    splitTail (c • w) = c • splitTail w := by
  ext j; simp

@[simp]
lemma splitTail_e1Vec (d : ℕ) : splitTail (e1Vec d) = 0 := by
  ext j
  by_cases hd : 0 < d
  · simp [e1Vec, hd, EuclideanSpace.single, Fin.ext_iff]
  · simp [e1Vec, hd]

/-- Reassemble `(w₁, w') ∈ ℝ × ℝ^{d-1}` into `w ∈ ℝ^d`. -/
def joinSplit {d : ℕ} (w₁ : ℝ) (w' : EuclideanSpace ℝ (Fin (d - 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if h : i.1 = 0 then w₁ else w' ⟨i.1 - 1, by omega⟩

lemma joinSplit_def {d : ℕ} (w₁ : ℝ) (w' : EuclideanSpace ℝ (Fin (d - 1))) :
    joinSplit w₁ w' = WithLp.toLp 2 fun i : Fin d ↦
      if h : i.1 = 0 then w₁ else w' ⟨i.1 - 1, by omega⟩ := by rfl

@[simp, grind =]
lemma joinSplit_splitFirst_splitTail {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    joinSplit (splitFirst w) (splitTail w) = w := by
  ext i
  by_cases hi : i.1 = 0
  · simp only [joinSplit, PiLp.toLp_apply, hi, ↓reduceDIte, splitFirst_apply hd]
    exact congrArg w (Fin.ext hi.symm)
  · simp only [joinSplit, PiLp.toLp_apply, hi, ↓reduceDIte, splitTail_apply]
    exact congrArg w (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)))

@[simp, grind =]
lemma splitFirst_joinSplit {d : ℕ} (hd : 0 < d) (w₁ : ℝ)
    (w' : EuclideanSpace ℝ (Fin (d - 1))) : splitFirst (joinSplit w₁ w') = w₁ := by
  simp [splitFirst, hd, joinSplit]

@[simp, grind =]
lemma splitTail_joinSplit {d : ℕ} (w₁ : ℝ) (w' : EuclideanSpace ℝ (Fin (d - 1))) :
    splitTail (joinSplit w₁ w') = w' := by
  ext j; simp [joinSplit]

private lemma norm_sq_split_aux {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    splitFirst w ^ 2 + ∑ j : Fin (d - 1), splitTail w j ^ 2 = ∑ i : Fin d, w i ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Fin.sum_univ_succ, splitFirst_apply hd]
  congr 1

/-- Orthogonal splitting equivalence
`EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))` for `0 < d`. -/
def splitLinearEquiv {d : ℕ} (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) where
  toFun w := WithLp.toLp 2 (splitFirst w, splitTail w)
  invFun p := joinSplit p.fst p.snd
  left_inv w := joinSplit_splitFirst_splitTail hd w
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext1
    · exact splitFirst_joinSplit hd p.fst p.snd
    · exact splitTail_joinSplit p.fst p.snd
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    ext1 <;> simp
  map_smul' c u := by
    apply WithLp.ofLp_injective 2
    ext1 <;> simp
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.fst, WithLp.snd, Real.norm_eq_abs, sq_abs,
      EuclideanSpace.real_norm_sq_eq]
    exact norm_sq_split_aux hd w

@[simp]
lemma splitLinearEquiv_fst {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    (splitLinearEquiv hd w).fst = splitFirst w := by rfl

@[simp]
lemma splitLinearEquiv_snd {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    (splitLinearEquiv hd w).snd = splitTail w := by rfl

lemma norm_sq_split {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ^ 2 = splitFirst w ^ 2 + ‖splitTail w‖ ^ 2 := by
  have h := (splitLinearEquiv hd).norm_map w
  have hsq : ‖splitLinearEquiv hd w‖ ^ 2 = ‖w‖ ^ 2 := by rw [h]
  rw [← hsq, WithLp.prod_norm_sq_eq_of_L2, splitLinearEquiv_fst, splitLinearEquiv_snd,
    Real.norm_eq_abs, sq_abs]

lemma inner_split {d : ℕ} (hd : 0 < d) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = splitFirst u * splitFirst v + ⟪splitTail u, splitTail v⟫_ℝ := by
  have h := (splitLinearEquiv hd).inner_map_map u v
  rw [WithLp.prod_inner_apply] at h
  change ⟪splitFirst u, splitFirst v⟫_ℝ + ⟪splitTail u, splitTail v⟫_ℝ = ⟪u, v⟫_ℝ at h
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial] at h
  linarith [h]

lemma inner_e1Vec_eq_zero_iff {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    ⟪w, e1Vec d⟫_ℝ = 0 ↔ splitFirst w = 0 := by
  rw [inner_split hd, splitFirst_e1Vec hd, splitTail_e1Vec, inner_zero_right, add_zero, mul_one]

lemma mem_orthogonal_e1Vec_iff {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    ⟪w, e1Vec d⟫_ℝ = 0 ↔ ∃ w' : EuclideanSpace ℝ (Fin (d - 1)), w = joinSplit 0 w' := by
  rw [inner_e1Vec_eq_zero_iff hd]
  refine ⟨fun h ↦ ⟨splitTail w, by rw [← h, joinSplit_splitFirst_splitTail hd]⟩, ?_⟩
  rintro ⟨w', rfl⟩
  exact splitFirst_joinSplit hd 0 w'

end ControlVectors

/-! ### Primitives, length, energy, `‖·‖_H` norm, and admissible variations -/

section FunctionalNorms

variable {d : ℕ}

/-- Primitive `V(τ) = ∫ θ in 0..τ, v(θ)` of a control variation `v`. -/
def primitive (v : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∫ θ in (0 : ℝ)..τ, v θ

lemma primitive_def (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    primitive v = fun τ ↦ ∫ θ in (0 : ℝ)..τ, v θ := by rfl

@[grind =]
lemma primitive_apply (v : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    primitive v τ = ∫ θ in (0 : ℝ)..τ, v θ := by rfl

@[simp]
lemma primitive_zero (v : ℝ → EuclideanSpace ℝ (Fin d)) : primitive v 0 = 0 := by
  simp [primitive]

lemma splitFirst_primitive (hd : 0 < d) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    {τ : ℝ} (hv : IntervalIntegrable v volume 0 τ) :
    splitFirst (primitive v τ) = ∫ θ in (0 : ℝ)..τ, splitFirst (v θ) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd⟩
  have hL : ∀ w, L w = splitFirst w := fun w ↦ by simp [L, splitFirst, hd]
  rw [primitive_apply, ← hL, ← L.intervalIntegral_comp_comm hv]
  exact intervalIntegral.integral_congr fun θ _ ↦ hL (v θ)

lemma splitTail_primitive {v : ℝ → EuclideanSpace ℝ (Fin d)}
    {τ : ℝ} (hv : IntervalIntegrable v volume 0 τ) :
    splitTail (primitive v τ) = ∫ θ in (0 : ℝ)..τ, splitTail (v θ) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    (EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin (d - 1) ↦
        EuclideanSpace.proj ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)
  have hL : ∀ w, L w = splitTail w := fun w ↦ by ext j; simp [L]
  rw [primitive_apply, ← hL, ← L.intervalIntegral_comp_comm hv]
  exact intervalIntegral.integral_congr fun θ _ ↦ hL (v θ)

/-- Control `L¹` length `L(u) = ∫ τ in 0..t, ‖u τ‖`. -/
def controlLength (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ τ in (0 : ℝ)..t, ‖u τ‖

lemma controlLength_def (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    controlLength t u = ∫ τ in (0 : ℝ)..t, ‖u τ‖ := by rfl

@[simp, grind =]
lemma controlLength_apply (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    controlLength t u = ∫ τ in (0 : ℝ)..t, ‖u τ‖ := by rfl

lemma controlLength_nonneg {t : ℝ} (ht : 0 ≤ t) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ controlLength t u :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _

/-- Kinetic energy functional `J(u) = (1/2) ‖u‖²_{L²([0,1], ℝ^d)}`. -/
def controlEnergy (u : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..1, ‖u τ‖ ^ 2

lemma controlEnergy_def (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    controlEnergy u = (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..1, ‖u τ‖ ^ 2 := by rfl

@[simp, grind =]
lemma controlEnergy_apply (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    controlEnergy u = (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..1, ‖u τ‖ ^ 2 := by rfl

/-- Squared weak norm `‖x‖²_H = |x(t)|² + ∫₀ᵗ |x(τ)|² dτ` on `[0, t]`. -/
def hNormSq (t : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x t‖ ^ 2 + ∫ τ in (0 : ℝ)..t, ‖x τ‖ ^ 2

lemma hNormSq_def (t : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    hNormSq t x = ‖x t‖ ^ 2 + ∫ τ in (0 : ℝ)..t, ‖x τ‖ ^ 2 := by rfl

@[simp, grind =]
lemma hNormSq_apply (t : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    hNormSq t x = ‖x t‖ ^ 2 + ∫ τ in (0 : ℝ)..t, ‖x τ‖ ^ 2 := by rfl

lemma hNormSq_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ hNormSq t x :=
  add_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)

/-- Weak norm `‖x‖_H = √(|x(t)|² + ∫₀ᵗ |x(τ)|² dτ)` on `[0, t]`. -/
def hNorm (t : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (hNormSq t x)

lemma hNorm_def (t : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    hNorm t x = Real.sqrt (hNormSq t x) := by rfl

@[simp, grind =]
lemma hNorm_apply (t : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    hNorm t x = Real.sqrt (hNormSq t x) := by rfl

lemma hNorm_nonneg (t : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) : 0 ≤ hNorm t x :=
  Real.sqrt_nonneg _

lemma hNorm_sq {t : ℝ} (ht : 0 ≤ t) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    hNorm t x ^ 2 = hNormSq t x :=
  Real.sq_sqrt (hNormSq_nonneg ht x)

/-- Admissible variation `v ∈ L²([0, t], ℝ^d)` satisfying `(1 + v₁(τ))² + |v'(τ)|² ≤ 1` a.e.
on `[0, t]`, i.e., `‖e₁ + v(τ)‖ ≤ 1` a.e. on `[0, t]`. -/
def IsAdmissibleVariation (t : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemLp v 2 (volume.restrict (Icc 0 t)) ∧
    ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖e1Vec d + v τ‖ ≤ 1

lemma isAdmissibleVariation_def (t : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleVariation t v = (MemLp v 2 (volume.restrict (Icc 0 t)) ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖e1Vec d + v τ‖ ≤ 1) := by rfl

@[simp, grind =]
lemma isAdmissibleVariation_iff (t : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleVariation t v ↔ MemLp v 2 (volume.restrict (Icc 0 t)) ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖e1Vec d + v τ‖ ≤ 1 := by rfl

lemma isAdmissibleVariation_iff_split (hd : 0 < d) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleVariation t v ↔ MemLp v 2 (volume.restrict (Icc 0 t)) ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t),
        (1 + splitFirst (v τ)) ^ 2 + ‖splitTail (v τ)‖ ^ 2 ≤ 1 := by
  rw [isAdmissibleVariation_iff]
  refine and_congr_right fun _ ↦ eventually_congr (Filter.Eventually.of_forall fun τ ↦ ?_)
  have hnorm : ‖e1Vec d + v τ‖ ^ 2 = (1 + splitFirst (v τ)) ^ 2 + ‖splitTail (v τ)‖ ^ 2 := by
    rw [norm_sq_split hd (e1Vec d + v τ), splitFirst_add, splitTail_add, splitFirst_e1Vec hd,
      splitTail_e1Vec, zero_add]
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, hnorm]

lemma isAdmissibleVariation_zero (t : ℝ) :
    IsAdmissibleVariation t (0 : ℝ → EuclideanSpace ℝ (Fin d)) := by
  refine ⟨MemLp.zero, Filter.Eventually.of_forall fun τ ↦ ?_⟩
  by_cases hd : 0 < d
  · simp [norm_e1Vec hd]
  · simp [e1Vec, hd]

end FunctionalNorms

/-! ### Sobolev space `H¹([0, t], ℝ^d)` with `‖·‖_H` and Hilbert completion `K` -/

section HilbertSpaces

/-- The product Hilbert space `K = ℝ^d ⊕ L²([0, t], ℝ^d)`. -/
abbrev KSpace (d : ℕ) (t : ℝ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) ×
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 t)))

/-- The Sobolev space `H¹([0, t], ℝ^d)` as `d`-tuples of `TauCeti.W1p` elements on `(0, t)`,
endowed with the `‖·‖_H` inner product structure for `0 < t`. -/
@[ext]
structure H1Space (d : ℕ) (t : ℝ) (ht : 0 < t) where
  /-- Componentwise `W^{1,2}((0, t))` representative. -/
  toW1p : Fin d → TauCeti.W1p volume ⟨Ioo 0 t, isOpen_Ioo⟩ 2

namespace H1Space

variable {d : ℕ} {t : ℝ} {ht : 0 < t}

instance : AddCommGroup (H1Space d t ht) where
  add x y := ⟨x.toW1p + y.toW1p⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toW1p⟩
  sub x y := ⟨x.toW1p - y.toW1p⟩
  nsmul n x := ⟨n • x.toW1p⟩
  zsmul n x := ⟨n • x.toW1p⟩
  sub_eq_add_neg a b := by apply H1Space.ext; funext i; exact sub_eq_add_neg _ _
  add_assoc a b c := by apply H1Space.ext; funext i; exact add_assoc _ _ _
  zero_add a := by apply H1Space.ext; funext i; exact zero_add _
  add_zero a := by apply H1Space.ext; funext i; exact add_zero _
  nsmul_zero a := by apply H1Space.ext; funext i; exact zero_nsmul _
  nsmul_succ n a := by apply H1Space.ext; funext i; exact succ_nsmul _ _
  zsmul_zero' a := by apply H1Space.ext; funext i; exact zero_zsmul _
  zsmul_succ' n a := by apply H1Space.ext; funext i; exact succ_nsmul _ _
  zsmul_neg' n a := by apply H1Space.ext; funext i; exact SubNegMonoid.zsmul_neg' n (a.toW1p i)
  neg_add_cancel a := by apply H1Space.ext; funext i; exact neg_add_cancel _
  add_comm a b := by apply H1Space.ext; funext i; exact add_comm _ _

instance : Module ℝ (H1Space d t ht) where
  smul c x := ⟨c • x.toW1p⟩
  one_smul a := by apply H1Space.ext; funext i; exact one_smul ℝ _
  mul_smul c₁ c₂ a := by apply H1Space.ext; funext i; exact mul_smul c₁ c₂ _
  smul_zero c := by apply H1Space.ext; funext i; exact smul_zero c
  smul_add c a b := by apply H1Space.ext; funext i; exact smul_add c _ _
  add_smul c₁ c₂ a := by apply H1Space.ext; funext i; exact add_smul c₁ c₂ _
  zero_smul a := by apply H1Space.ext; funext i; exact zero_smul ℝ _

@[simp] lemma toW1p_zero : (0 : H1Space d t ht).toW1p = 0 := by rfl
@[simp] lemma toW1p_add (x y : H1Space d t ht) : (x + y).toW1p = x.toW1p + y.toW1p := by rfl
@[simp] lemma toW1p_sub (x y : H1Space d t ht) : (x - y).toW1p = x.toW1p - y.toW1p := by rfl
@[simp] lemma toW1p_neg (x : H1Space d t ht) : (-x).toW1p = -x.toW1p := by rfl
@[simp] lemma toW1p_smul (c : ℝ) (x : H1Space d t ht) : (c • x).toW1p = c • x.toW1p := by rfl

/-- Continuous representative of `x : H1Space d t ht` evaluated at `τ ∈ [0, t]`
(clamped outside `[0, t]` via `Set.projIcc`). -/
def eval (x : H1Space d t ht) (τ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    TauCeti.W1p.intervalRepresentativeL ht (x.toW1p i) (Set.projIcc 0 t ht.le τ)

lemma eval_def (x : H1Space d t ht) :
    x.eval = fun τ ↦ WithLp.toLp 2 fun i ↦
      TauCeti.W1p.intervalRepresentativeL ht (x.toW1p i) (Set.projIcc 0 t ht.le τ) := by rfl

@[simp, grind =]
lemma eval_apply (x : H1Space d t ht) (τ : ℝ) (i : Fin d) :
    x.eval τ i =
      TauCeti.W1p.intervalRepresentativeL ht (x.toW1p i) (Set.projIcc 0 t ht.le τ) := by rfl

/-- Linear evaluation `x ↦ x(τ)` at `τ ∈ [0, t]`. -/
def evalL (d : ℕ) (t : ℝ) (ht : 0 < t) (τ : ℝ) :
    H1Space d t ht →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := x.eval τ
  map_add' x y := by ext i; simp [eval_apply]
  map_smul' c x := by ext i; simp [eval_apply]

@[simp]
lemma evalL_apply (τ : ℝ) (x : H1Space d t ht) : evalL d t ht τ x = x.eval τ := by rfl

lemma continuousOn_eval (x : H1Space d t ht) : ContinuousOn x.eval (Icc 0 t) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcoord : Continuous (fun s : Icc (0 : ℝ) t ↦ fun i : Fin d ↦ x.eval s.1 i) := by
    refine continuous_pi fun i ↦ ?_
    have hproj : Continuous (fun s : Icc (0 : ℝ) t ↦ Set.projIcc 0 t ht.le s.1) :=
      continuous_projIcc.comp continuous_subtype_val
    simpa only [Function.comp_def, eval_apply] using
      (TauCeti.W1p.intervalRepresentativeL ht (x.toW1p i)).continuous.comp hproj
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hcoord

/-- Pointwise a.e. representative `(fun τ ↦ x.eval τ)` is `MemLp 2` on `Ioo 0 t`. -/
private lemma memLp_eval (x : H1Space d t ht) :
    MemLp x.eval 2 (volume.restrict (Ioo 0 t)) := by
  have hcont := continuousOn_eval x
  have hmeas : AEStronglyMeasurable x.eval (volume.restrict (Ioo 0 t)) :=
    (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound hmeas M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  exact hM τ (Ioo_subset_Icc_self hτ)

/-- Embed `x : H1Space d t ht` into `L²((0, t), ℝ^d)`. -/
def toLp (x : H1Space d t ht) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 t)) :=
  (memLp_eval x).toLp x.eval

lemma toLp_ae_eq (x : H1Space d t ht) :
    (x.toLp : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Ioo 0 t)] x.eval :=
  MemLp.coeFn_toLp (memLp_eval x)

private def toLpLinearMap (d : ℕ) (t : ℝ) (ht : 0 < t) :
    H1Space d t ht →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 t)) where
  toFun := toLp
  map_add' x y := by
    apply MeasureTheory.Lp.ext
    filter_upwards [toLp_ae_eq (x + y), MeasureTheory.Lp.coeFn_add x.toLp y.toLp, toLp_ae_eq x,
      toLp_ae_eq y] with τ hxy hadd hx hy
    rw [hxy, hadd, Pi.add_apply, hx, hy]
    ext i; simp [eval_apply]
  map_smul' c x := by
    apply MeasureTheory.Lp.ext
    filter_upwards [toLp_ae_eq (c • x), MeasureTheory.Lp.coeFn_smul c x.toLp,
      toLp_ae_eq x] with τ hcx hsmul hx
    simp only [RingHom.id_apply] at *
    rw [hcx, hsmul, Pi.smul_apply, hx]
    ext i; simp [eval_apply]

/-- Canonical isometric linear map `Φ(x) = (x(t), x) : H¹([0, t], ℝ^d) → K`. -/
def toKSpace (d : ℕ) (t : ℝ) (ht : 0 < t) : H1Space d t ht →ₗ[ℝ] KSpace d t where
  toFun x := WithLp.toLp 2 (x.eval t, x.toLp)
  map_add' x y := by
    have h1 : (x + y).eval t = x.eval t + y.eval t := (evalL d t ht t).map_add x y
    have h2 : (x + y).toLp = x.toLp + y.toLp := (toLpLinearMap d t ht).map_add x y
    apply WithLp.ofLp_injective 2
    ext1
    · exact h1
    · exact h2
  map_smul' c x := by
    have h1 : (c • x).eval t = c • x.eval t := (evalL d t ht t).map_smul c x
    have h2 : (c • x).toLp = c • x.toLp := (toLpLinearMap d t ht).map_smul c x
    apply WithLp.ofLp_injective 2
    ext1
    · exact h1
    · exact h2

@[simp, grind =]
lemma toKSpace_fst (x : H1Space d t ht) : (toKSpace d t ht x).fst = x.eval t := by rfl

@[simp, grind =]
lemma toKSpace_snd (x : H1Space d t ht) : (toKSpace d t ht x).snd = x.toLp := by rfl

lemma toKSpace_injective (d : ℕ) (t : ℝ) (ht : 0 < t) :
    Function.Injective (toKSpace d t ht) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hlp : x.toLp = 0 := congrArg (fun p : KSpace d t ↦ p.snd) hx
  have hae : x.eval =ᵐ[volume.restrict (Ioo 0 t)] 0 := by
    have hcoe : (x.toLp : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Ioo 0 t)]
        ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 t))) :
          ℝ → EuclideanSpace ℝ (Fin d)) := by
      rw [hlp]
    filter_upwards [toLp_ae_eq x, hcoe, MeasureTheory.Lp.coeFn_zero
      (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 t))] with τ h1 h2 h3
    exact h1.symm.trans (h2.trans h3)
  apply H1Space.ext; funext i
  apply TauCeti.W1p.ext_value
  apply MeasureTheory.Lp.ext
  have hw1p : TauCeti.W1p.value (x.toW1p i) =ᵐ[volume.restrict (Ioo 0 t)]
      fun τ ↦ TauCeti.W1p.intervalRepresentativeL ht (x.toW1p i) (Set.projIcc 0 t ht.le τ) :=
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL ht (x.toW1p i)
  have h0val : TauCeti.W1p.value (0 : TauCeti.W1p volume ⟨Ioo 0 t, isOpen_Ioo⟩ 2) =
      (0 : Lp ℝ 2 (volume.restrict (Ioo 0 t))) := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have hzero : (TauCeti.W1p.value (x.toW1p i) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 t)]
      ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 t))) : ℝ → ℝ) := by
    filter_upwards [hw1p, hae, MeasureTheory.Lp.coeFn_zero ℝ 2
      (volume.restrict (Ioo 0 t))] with τ h1 h2 h3
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h2
    simp only [Pi.zero_apply, PiLp.zero_apply] at hcoord
    rw [h1, ← eval_apply, hcoord, h3, Pi.zero_apply]
  rw [toW1p_zero, Pi.zero_apply, h0val]
  exact hzero

instance instNormedAddCommGroup (d : ℕ) (t : ℝ) (ht : 0 < t) :
    NormedAddCommGroup (H1Space d t ht) :=
  NormedAddCommGroup.induced (H1Space d t ht) (KSpace d t)
    (toKSpace d t ht) (toKSpace_injective d t ht)

instance instInnerProductSpace (d : ℕ) (t : ℝ) (ht : 0 < t) :
    InnerProductSpace ℝ (H1Space d t ht) :=
  InnerProductSpace.induced (toKSpace d t ht)

lemma norm_eq_toKSpace (x : H1Space d t ht) : ‖x‖ = ‖toKSpace d t ht x‖ := by rfl

lemma inner_eq_toKSpace (x y : H1Space d t ht) :
    ⟪x, y⟫_ℝ = ⟪toKSpace d t ht x, toKSpace d t ht y⟫_ℝ := by rfl

lemma norm_sq_eq (x : H1Space d t ht) : ‖x‖ ^ 2 = hNormSq t x.eval := by
  rw [norm_eq_toKSpace, WithLp.prod_norm_sq_eq_of_L2, toKSpace_fst, toKSpace_snd,
    ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq x.toLp, hNormSq_apply]
  congr 1
  rw [intervalIntegral.integral_of_le ht.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [toLp_ae_eq x] with τ hτ
  rw [hτ]

lemma inner_eq (x y : H1Space d t ht) :
    ⟪x, y⟫_ℝ = ⟪x.eval t, y.eval t⟫_ℝ + ∫ τ in (0 : ℝ)..t, ⟪x.eval τ, y.eval τ⟫_ℝ := by
  rw [inner_eq_toKSpace, WithLp.prod_inner_apply]
  change ⟪x.eval t, y.eval t⟫_ℝ + ∫ a in Ioo 0 t, ⟪x.toLp a, y.toLp a⟫_ℝ =
    ⟪x.eval t, y.eval t⟫_ℝ + ∫ τ in (0 : ℝ)..t, ⟪x.eval τ, y.eval τ⟫_ℝ
  congr 1
  rw [intervalIntegral.integral_of_le ht.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [toLp_ae_eq x, toLp_ae_eq y] with τ hx hy
  rw [hx, hy]

end H1Space

end HilbertSpaces

/-! ### Manifold control systems, endpoint map, adjoint lifts, Goh & Legendre conditions -/

section ManifoldControl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Controlled tangent vector field `X_w(x) = ∑ i, w_i X_i(x)`. -/
def controlField {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (w : EuclideanSpace ℝ (Fin d)) (x : M) : TangentSpace I x :=
  ∑ i : Fin d, w i • X i x

lemma controlField_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) :
    controlField X = fun w x ↦ ∑ i : Fin d, w i • X i x := by rfl

@[grind =]
lemma controlField_apply {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (w : EuclideanSpace ℝ (Fin d)) (x : M) :
    controlField X w x = ∑ i : Fin d, w i • X i x := by rfl

@[simp]
lemma controlField_zero {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (x : M) :
    controlField X 0 x = 0 := by
  simp [controlField]

@[simp]
lemma controlField_add {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u v : EuclideanSpace ℝ (Fin d)) (x : M) :
    controlField X (u + v) x = controlField X u x + controlField X v x := by
  simp [controlField, add_smul, Finset.sum_add_distrib]

@[simp]
lemma controlField_smul {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (x : M) :
    controlField X (c • w) x = c • controlField X w x := by
  simp [controlField, smul_smul, Finset.smul_sum]

@[simp]
lemma controlField_single {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (i : Fin d) (x : M) :
    controlField X (EuclideanSpace.single i (1 : ℝ)) x = X i x := by
  simp [controlField, EuclideanSpace.single]

/-- Distribution `Δ_x = span{X₁(x), …, X_d(x)}` spanned by the frame `X`. -/
def distributionOfFrame {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  Submodule.span ℝ (Set.range fun i ↦ X i x)

lemma distributionOfFrame_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (x : M) :
    distributionOfFrame X x = Submodule.span ℝ (Set.range fun i ↦ X i x) := by rfl

/-- A curve `γ : ℝ → M` is controlled on `[a, b]` by `u ∈ L²([a, b], ℝ^d)` starting at `q₀`
if `γ a = q₀`, `γ` is continuous on `[a, b]`, and for every `C^∞` test function `f : M → ℝ`,
`f (γ s) = f q₀ + ∫ τ in a..s, d(f)_{γ(τ)}(X_{u(τ)}(γ(τ)))` for all `s ∈ [a, b]`. -/
def IsControlledCurve {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q₀ : M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (γ : ℝ → M) : Prop :=
  a ≤ b ∧ MemLp u 2 (volume.restrict (Icc a b)) ∧ γ a = q₀ ∧ ContinuousOn γ (Icc a b) ∧
    ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∀ s ∈ Icc a b,
      f (γ s) = f q₀ + ∫ τ in a..s, mvfderiv I f (γ τ) (controlField X (u τ) (γ τ))

lemma isControlledCurve_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q₀ : M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (γ : ℝ → M) :
    IsControlledCurve X q₀ u a b γ = (a ≤ b ∧ MemLp u 2 (volume.restrict (Icc a b)) ∧
      γ a = q₀ ∧ ContinuousOn γ (Icc a b) ∧
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∀ s ∈ Icc a b,
        f (γ s) = f q₀ + ∫ τ in a..s, mvfderiv I f (γ τ) (controlField X (u τ) (γ τ))) := by
  rfl

@[simp, grind =]
lemma isControlledCurve_iff {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q₀ : M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (γ : ℝ → M) :
    IsControlledCurve X q₀ u a b γ ↔ a ≤ b ∧ MemLp u 2 (volume.restrict (Icc a b)) ∧
      γ a = q₀ ∧ ContinuousOn γ (Icc a b) ∧
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∀ s ∈ Icc a b,
        f (γ s) = f q₀ + ∫ τ in a..s, mvfderiv I f (γ τ) (controlField X (u τ) (γ τ)) := by
  rfl

/-- Domain predicate: a controlled curve from `q₀` driven by `u` exists on `[a, b]`. -/
def HasControlledTrajectory {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q₀ : M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : Prop :=
  ∃ γ : ℝ → M, IsControlledCurve X q₀ u a b γ

lemma hasControlledTrajectory_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (q₀ : M) (u : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    HasControlledTrajectory X q₀ u a b = ∃ γ : ℝ → M, IsControlledCurve X q₀ u a b γ := by
  rfl

@[simp, grind =]
lemma hasControlledTrajectory_iff {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (q₀ : M) (u : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    HasControlledTrajectory X q₀ u a b ↔ ∃ γ : ℝ → M, IsControlledCurve X q₀ u a b γ := by
  rfl

/-- Canonical controlled trajectory on `[a, b]` (returns `q₀` when undefined). -/
def controlledTrajectory {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q₀ : M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : ℝ → M :=
  by
    classical
    exact if h : HasControlledTrajectory X q₀ u a b then Classical.choose h else fun _ ↦ q₀

lemma isControlledCurve_controlledTrajectory {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h : HasControlledTrajectory X q₀ u a b) :
    IsControlledCurve X q₀ u a b (controlledTrajectory X q₀ u a b) := by
  classical
  simp only [controlledTrajectory, h, ↓reduceDIte]
  exact Classical.choose_spec h

lemma controlledTrajectory_of_not {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h : ¬ HasControlledTrajectory X q₀ u a b) (s : ℝ) :
    controlledTrajectory X q₀ u a b s = q₀ := by
  classical
  simp only [controlledTrajectory, h, ↓reduceDIte]

/-- Time-`t` endpoint map `F^t_{q₀}(u)`. -/
def endpointMap {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q₀ : M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : M :=
  controlledTrajectory X q₀ u 0 t t

lemma endpointMap_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q₀ : M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    endpointMap X q₀ u t = controlledTrajectory X q₀ u 0 t t := by rfl

/-- Arclength parametrization condition `|u(τ)| = 1` a.e. on `[a, b]`. -/
def IsUnitSpeedOn {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : Prop :=
  ∀ᵐ τ ∂volume.restrict (Icc a b), ‖u τ‖ = 1

lemma isUnitSpeedOn_def {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    IsUnitSpeedOn u a b = ∀ᵐ τ ∂volume.restrict (Icc a b), ‖u τ‖ = 1 := by rfl

@[simp, grind =]
lemma isUnitSpeedOn_iff {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    IsUnitSpeedOn u a b ↔ ∀ᵐ τ ∂volume.restrict (Icc a b), ‖u τ‖ = 1 := by rfl

/-- `t ∈ [0, 1]` is a Lebesgue point of `u` relative to Lebesgue measure on `[0, 1]`. -/
def IsLebesguePointOn {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  t ∈ Icc (0 : ℝ) 1 ∧
    Tendsto (fun r : ℝ ↦ ⨍ τ in Metric.ball t r, ‖u τ - u t‖ ∂(volume.restrict (Icc (0 : ℝ) 1)))
      (𝓝[>] 0) (𝓝 0)

lemma isLebesguePointOn_def {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsLebesguePointOn u t = (t ∈ Icc (0 : ℝ) 1 ∧
      Tendsto (fun r : ℝ ↦ ⨍ τ in Metric.ball t r, ‖u τ - u t‖ ∂(volume.restrict (Icc (0 : ℝ) 1)))
        (𝓝[>] 0) (𝓝 0)) := by rfl

@[simp, grind =]
lemma isLebesguePointOn_iff {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsLebesguePointOn u t ↔ t ∈ Icc (0 : ℝ) 1 ∧
      Tendsto (fun r : ℝ ↦ ⨍ τ in Metric.ball t r, ‖u τ - u t‖ ∂(volume.restrict (Icc (0 : ℝ) 1)))
        (𝓝[>] 0) (𝓝 0) := by rfl

section AdjointLifts

variable [IsManifold I 1 M]

/-- Coordinate-free adjoint lift `λ : [a, b] → T^*M` over `q` satisfying
`d/dt ⟨λ(t), Y(q(t))⟩ = ⟨λ(t), [X_{u(t)}, Y](q(t))⟩` in integral form for all smooth `Y`. -/
def IsAdjointLift {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (lam : ℝ → TauCeti.CotangentBundle I M) : Prop :=
  a ≤ b ∧ MemLp u 2 (volume.restrict (Icc a b)) ∧
    (∀ t ∈ Icc a b, (lam t).proj = q t) ∧ ContinuousOn lam (Icc a b) ∧
    ∀ Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent ∞ (T% Y) → ∀ t ∈ Icc a b,
      (lam t).2 (Y (q t)) = (lam a).2 (Y (q a)) +
        ∫ τ in a..t, (lam τ).2 (VectorField.mlieBracket I (controlField X (u τ)) Y (q τ))

lemma isAdjointLift_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (lam : ℝ → TauCeti.CotangentBundle I M) :
    IsAdjointLift X q u a b lam = (a ≤ b ∧ MemLp u 2 (volume.restrict (Icc a b)) ∧
      (∀ t ∈ Icc a b, (lam t).proj = q t) ∧ ContinuousOn lam (Icc a b) ∧
      ∀ Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent ∞ (T% Y) → ∀ t ∈ Icc a b,
        (lam t).2 (Y (q t)) = (lam a).2 (Y (q a)) +
          ∫ τ in a..t, (lam τ).2 (VectorField.mlieBracket I (controlField X (u τ)) Y (q τ))) := by
  rfl

/-- Nonzero abnormal adjoint lift on `[0, 1]`, annihilating `Δ_{q(t)}` everywhere. -/
def IsAbnormalLift {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) : Prop :=
  IsAdjointLift X q u 0 1 lam ∧ (∀ t ∈ Icc (0 : ℝ) 1, (lam t).2 ≠ 0) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin d, (lam t).2 (X i (q t)) = 0

lemma isAbnormalLift_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) :
    IsAbnormalLift X q u lam = (IsAdjointLift X q u 0 1 lam ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (lam t).2 ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin d, (lam t).2 (X i (q t)) = 0) := by rfl

end AdjointLifts

section CotangentOperators

/-- Goh condition `⟨λ(t), [X_i, X_j](q(t))⟩ = 0` for all `t ∈ [0, 1]` and `i, j`. -/
def SatisfiesGoh {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (lam : ℝ → TauCeti.CotangentBundle I M) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : Fin d, (lam t).2 (VectorField.mlieBracket I (X i) (X j) (q t)) = 0

lemma satisfiesGoh_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (lam : ℝ → TauCeti.CotangentBundle I M) :
    SatisfiesGoh X q lam =
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : Fin d,
        (lam t).2 (VectorField.mlieBracket I (X i) (X j) (q t)) = 0 := by rfl

@[simp, grind =]
lemma satisfiesGoh_iff {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (lam : ℝ → TauCeti.CotangentBundle I M) :
    SatisfiesGoh X q lam ↔
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : Fin d,
        (lam t).2 (VectorField.mlieBracket I (X i) (X j) (q t)) = 0 := by rfl

/-- Trilinear length-three bracket form `T_z(a, b, c) = ⟨λ, [[X_a, X_b], X_c](q)⟩`. -/
def bracketTrilinear {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (a b c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  z.2 (VectorField.mlieBracket I
    (VectorField.mlieBracket I (controlField X a) (controlField X b)) (controlField X c) z.proj)

lemma bracketTrilinear_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (a b c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z a b c = z.2 (VectorField.mlieBracket I
      (VectorField.mlieBracket I (controlField X a) (controlField X b))
      (controlField X c) z.proj) := by rfl

/-- Legendre quadratic form `Q(w) = ⟨λ, [[X_{u₀}, X_w], X_w](q)⟩` at `z = (q, λ)`. -/
def legendreFormAt {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (u₀ w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  bracketTrilinear X z u₀ w w

lemma legendreFormAt_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (u₀ w : EuclideanSpace ℝ (Fin d)) :
    legendreFormAt X z u₀ w = bracketTrilinear X z u₀ w w := by rfl

/-- Strong generalized Legendre condition: `c > 0` and `Q^t(w) ≥ c |w|²` for all `w ⊥ u(t)` at
every Lebesgue point `t` of `u`. -/
def SatisfiesStrongLegendre {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (c : ℝ) : Prop :=
  0 < c ∧ ∀ t : ℝ, IsLebesguePointOn u t → ∀ w : EuclideanSpace ℝ (Fin d),
    ⟪w, u t⟫_ℝ = 0 → c * ‖w‖ ^ 2 ≤ legendreFormAt X (lam t) (u t) w

lemma satisfiesStrongLegendre_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (c : ℝ) :
    SatisfiesStrongLegendre X u lam c = (0 < c ∧ ∀ t : ℝ, IsLebesguePointOn u t →
      ∀ w : EuclideanSpace ℝ (Fin d), ⟪w, u t⟫_ℝ = 0 →
        c * ‖w‖ ^ 2 ≤ legendreFormAt X (lam t) (u t) w) := by rfl

/-- Legendre matrix `R(q, λ, w)_{ij} = T_z(w, e_i, e_j)` for `z = (q, λ)`. -/
def legendreMatrix {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    bracketTrilinear X z w (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

lemma legendreMatrix_apply {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    legendreMatrix X z w i j = bracketTrilinear X z w
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Differentiated Goh operator `(B(z) a)_{ij} = T_z(a, e_i, e_j) - T_z(a, e_j, e_i)`. -/
def gohMap {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (a : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    bracketTrilinear X z a (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) -
      bracketTrilinear X z a (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))

lemma gohMap_apply {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (a : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    gohMap X z a i j =
      bracketTrilinear X z a (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) -
        bracketTrilinear X z a (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Bordered matrix `M(q, λ, w) = [[R(q, λ, w), w], [w^T, 0]]`. -/
def borderedMatrix {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | Sum.inl i, Sum.inl j => legendreMatrix X z w i j
    | Sum.inl i, Sum.inr _ => w i
    | Sum.inr _, Sum.inl j => w j
    | Sum.inr _, Sum.inr _ => 0

lemma borderedMatrix_inl_inl {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    borderedMatrix X z w (Sum.inl i) (Sum.inl j) = legendreMatrix X z w i j := by rfl

lemma borderedMatrix_inl_inr {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) (k : Fin 1) :
    borderedMatrix X z w (Sum.inl i) (Sum.inr k) = w i := by rfl

lemma borderedMatrix_inr_inl {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) (k : Fin 1) (j : Fin d) :
    borderedMatrix X z w (Sum.inr k) (Sum.inl j) = w j := by rfl

lemma borderedMatrix_inr_inr {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) (k l : Fin 1) :
    borderedMatrix X z w (Sum.inr k) (Sum.inr l) = 0 := by rfl

/-- Full-measure essential set `E ⊂ [0, 1]` of Lebesgue points of `u` where `|u(t)| = 1`,
`gohMap X (λ t) (u t) = 0`, and strong Legendre holds at `t` with constant `c`. -/
def essentialPointSet {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (c : ℝ) :
    Set ℝ :=
  { t : ℝ | IsLebesguePointOn u t ∧ ‖u t‖ = 1 ∧ gohMap X (lam t) (u t) = 0 ∧
    ∀ w : EuclideanSpace ℝ (Fin d), ⟪w, u t⟫_ℝ = 0 →
      c * ‖w‖ ^ 2 ≤ legendreFormAt X (lam t) (u t) w }

lemma essentialPointSet_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (c : ℝ) :
    essentialPointSet X u lam c = { t : ℝ | IsLebesguePointOn u t ∧ ‖u t‖ = 1 ∧
      gohMap X (lam t) (u t) = 0 ∧ ∀ w : EuclideanSpace ℝ (Fin d), ⟪w, u t⟫_ℝ = 0 →
        c * ‖w‖ ^ 2 ≤ legendreFormAt X (lam t) (u t) w } := by rfl

/-- Essential graph before closure `G₀ = {(λ(t), u(t)) | t ∈ E}`. -/
def essentialGraph₀ {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (c : ℝ) :
    Set (TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d)) :=
  (fun t ↦ (lam t, u t)) '' essentialPointSet X u lam c

lemma essentialGraph₀_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (c : ℝ) :
    essentialGraph₀ X u lam c = (fun t ↦ (lam t, u t)) '' essentialPointSet X u lam c := by rfl

/-- Closed essential graph `G = closure G₀ ⊂ T^*M × ℝ^d`. -/
def essentialGraph [IsManifold I 1 M] {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (c : ℝ) :
    Set (TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d)) :=
  closure (essentialGraph₀ X u lam c)

lemma essentialGraph_def [IsManifold I 1 M] {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (c : ℝ) :
    essentialGraph X u lam c = closure (essentialGraph₀ X u lam c) := by rfl

end CotangentOperators

end ManifoldControl

end
end Papers.arxiv_2610_10813
