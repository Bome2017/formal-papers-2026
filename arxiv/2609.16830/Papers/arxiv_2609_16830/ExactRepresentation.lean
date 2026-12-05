module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarthak Sourav Dash, Abhinav Jha,
   "Bilinearity Preserving Algebraic Flux Correction", arXiv:2609.16830,
   https://arxiv.org/abs/2609.16830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16830.Defs
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Representation of Bilinear Functions on Mapped `Q_1` Finite Element Meshes

Formalizes Section 3.2.1 (`sec:exacrep`) of Dash and Jha (arXiv:2609.16830):

* `9`-point `refSquare = [-1, 1]^2` biquadratic polynomial unisolvence and exactness predicates
  (`IsExactlyRepresentedOnAffine`, `IsExactlyRepresentedOnIso`, `IsInMappedAffineSpace`,
  `IsInMappedIsoSpace`, `mappedAffineSpace`, `mappedIsoSpace`).
* The `π/4` rotation counterexample (`piQuarterRotMap`, `piQuarterRot_pullback_xy`,
  `not_isExactlyRepresentedOnAffine_piQuarterRot`).
* Necessary and sufficient characterization of exact representation on affinely mapped `Q_1`
  meshes (`q1Poly2D_comp_affineQuadMap`, `exactRep_q1_affine_iff`, `mem_mappedAffineSpace_q1_iff`)
  together with exact representability of linear functions (`p1Poly_isExactlyRepresentedOnAffine`).
* Counterexample and sharp repair for the isoparametric mapping class `Bi(K̂)`
  (`corIsoparametric_counterexample`, `IsoparametricQuadMap.IsAxisAlignedAffine`,
  `corIsoparametric_sharp_iff`, `mem_mappedIsoSpace_q1_iff`, `not_exactRep_iso_of_nonAffine`).
* Exactness of consistent uniquely-solvable Galerkin discretizations (`corGalerkinExact`,
  `corGalerkinExact_of_posDef`, `corGalerkinExact_isCoercive`) and concrete `IsCoercive`
  instantiations on a 6-dimensional quadratic polynomial Hilbert space.

All results depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `Bilinearity_Preserving.tex` (`arXiv:2609.16830`,
  2026-09-15), Section 3.2.1 (`\label{sec:exacrep}`):
  * `\label{fig:rotation}` (`π/4` rotation example): `piQuarterRotMap`,
    `piQuarterRot_pullback_xy`, `not_isExactlyRepresentedOnAffine_piQuarterRot`.
  * `\label{thm:exactrep}` (`\label{eq:expansion}`, `\label{eq:terms}`):
    `q1Poly2D_comp_affineQuadMap`, `exactRep_q1_affine_iff`, `mem_mappedAffineSpace_q1_iff`,
    `p1Poly_isExactlyRepresentedOnAffine`.
  * `\label{Cor:Isoparametric}`: `corIsoparametric_counterexample`,
    `IsoparametricQuadMap.IsAxisAlignedAffine`, `corIsoparametric_sharp_iff`,
    `not_exactRep_iso_of_nonAffine`.
  * `\label{Cor:GalerkinExact}`: `corGalerkinExact`, `corGalerkinExact_of_posDef`,
    `corGalerkinExact_isCoercive`.

## Formalization notes

See `README.md#formalization-notes` regarding Corollary 17: because
`Aff(K̂) ⊆ Bi(K̂)` includes axis-aligned affine maps such as the identity map (`idAffineMap`),
non-affine maps fail to represent `d x y` (`d ≠ 0`), while the exact representable class inside
`Bi(K̂)` is `IsAxisAlignedAffine`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16830

open scoped InnerProductSpace

/-! ### 1. Exact Representation Predicates and Reference-Square Unisolvence -/

section PullbackExactness

/-- A function `u : ℝ² → ℝ` is **exactly represented** on an affine quadrilateral element
`F ∈ Aff(K̂)` if its pullback `u ∘ F.toFun` agrees on `refSquare = [-1, 1]^2` with some
reference bilinear polynomial `q ∈ q1Space2D`. -/
def IsExactlyRepresentedOnAffine (u : EuclideanSpace ℝ (Fin 2) → ℝ) (F : AffineQuadMap) :
    Prop :=
  ∃ q ∈ q1Space2D, Set.EqOn (u ∘ F.toFun) q refSquare

/-- Definitional unfolding of `IsExactlyRepresentedOnAffine`. -/
theorem isExactlyRepresentedOnAffine_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (F : AffineQuadMap) :
    IsExactlyRepresentedOnAffine u F ↔ ∃ q ∈ q1Space2D, Set.EqOn (u ∘ F.toFun) q refSquare := by
  rfl

/-- A function `u : ℝ² → ℝ` is **exactly represented** on an isoparametric quadrilateral element
`F ∈ Bi(K̂)` if its pullback `u ∘ F.toFun` agrees on `refSquare = [-1, 1]^2` with some
reference bilinear polynomial `q ∈ q1Space2D`. -/
def IsExactlyRepresentedOnIso (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (F : IsoparametricQuadMap) : Prop :=
  ∃ q ∈ q1Space2D, Set.EqOn (u ∘ F.toFun) q refSquare

/-- Definitional unfolding of `IsExactlyRepresentedOnIso`. -/
theorem isExactlyRepresentedOnIso_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (F : IsoparametricQuadMap) :
    IsExactlyRepresentedOnIso u F ↔ ∃ q ∈ q1Space2D, Set.EqOn (u ∘ F.toFun) q refSquare := by
  rfl

/-- A function `u : ℝ² → ℝ` belongs to the global affinely mapped `Q_1` finite element space
over `mesh : ι → AffineQuadMap` if it is exactly represented on every element `mesh e`. -/
def IsInMappedAffineSpace {ι : Type*} (mesh : ι → AffineQuadMap)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ e, IsExactlyRepresentedOnAffine u (mesh e)

/-- Definitional unfolding of `IsInMappedAffineSpace`. -/
theorem isInMappedAffineSpace_def {ι : Type*} (mesh : ι → AffineQuadMap)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsInMappedAffineSpace mesh u ↔ ∀ e, IsExactlyRepresentedOnAffine u (mesh e) := by
  rfl

/-- A function `u : ℝ² → ℝ` belongs to the global isoparametrically mapped `Q_1` finite element
space over `mesh : ι → IsoparametricQuadMap` if it is exactly represented on every `mesh e`. -/
def IsInMappedIsoSpace {ι : Type*} (mesh : ι → IsoparametricQuadMap)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ e, IsExactlyRepresentedOnIso u (mesh e)

/-- Definitional unfolding of `IsInMappedIsoSpace`. -/
theorem isInMappedIsoSpace_def {ι : Type*} (mesh : ι → IsoparametricQuadMap)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsInMappedIsoSpace mesh u ↔ ∀ e, IsExactlyRepresentedOnIso u (mesh e) := by
  rfl

/-- The global affinely mapped `Q_1` finite element space `V_h` as a real linear subspace of
`EuclideanSpace ℝ (Fin 2) → ℝ`. -/
def mappedAffineSpace {ι : Type*} (mesh : ι → AffineQuadMap) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {u | IsInMappedAffineSpace mesh u}
  zero_mem' := fun _ ↦ ⟨0, q1Space2D.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' := by
    intro u v hu hv e
    obtain ⟨qu, hqu, hqu_eq⟩ := hu e
    obtain ⟨qv, hqv, hqv_eq⟩ := hv e
    refine ⟨qu + qv, q1Space2D.add_mem hqu hqv, fun ξ hξ ↦ ?_⟩
    exact congrArg₂ (· + ·) (hqu_eq hξ) (hqv_eq hξ)
  smul_mem' := by
    intro r u hu e
    obtain ⟨qu, hqu, hqu_eq⟩ := hu e
    refine ⟨r • qu, q1Space2D.smul_mem r hqu, fun ξ hξ ↦ ?_⟩
    exact congrArg (r * ·) (hqu_eq hξ)

/-- Membership characterization of `mappedAffineSpace`. -/
@[simp]
theorem mem_mappedAffineSpace_iff {ι : Type*} (mesh : ι → AffineQuadMap)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    u ∈ mappedAffineSpace mesh ↔ IsInMappedAffineSpace mesh u := by
  rfl

/-- The global isoparametrically mapped `Q_1` finite element space `V_h` as a real linear subspace
of `EuclideanSpace ℝ (Fin 2) → ℝ`. -/
def mappedIsoSpace {ι : Type*} (mesh : ι → IsoparametricQuadMap) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {u | IsInMappedIsoSpace mesh u}
  zero_mem' := fun _ ↦ ⟨0, q1Space2D.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' := by
    intro u v hu hv e
    obtain ⟨qu, hqu, hqu_eq⟩ := hu e
    obtain ⟨qv, hqv, hqv_eq⟩ := hv e
    refine ⟨qu + qv, q1Space2D.add_mem hqu hqv, fun ξ hξ ↦ ?_⟩
    exact congrArg₂ (· + ·) (hqu_eq hξ) (hqv_eq hξ)
  smul_mem' := by
    intro r u hu e
    obtain ⟨qu, hqu, hqu_eq⟩ := hu e
    refine ⟨r • qu, q1Space2D.smul_mem r hqu, fun ξ hξ ↦ ?_⟩
    exact congrArg (r * ·) (hqu_eq hξ)

/-- Membership characterization of `mappedIsoSpace`. -/
@[simp]
theorem mem_mappedIsoSpace_iff {ι : Type*} (mesh : ι → IsoparametricQuadMap)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    u ∈ mappedIsoSpace mesh ↔ IsInMappedIsoSpace mesh u := by
  rfl

private def refPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma refPt_mem_refSquare {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    refPt x y ∈ refSquare := by
  rw [mem_refSquare_iff]
  exact ⟨hx, hy⟩

/-- **Nine-point `Q_2` unisolvence on `refSquare = [-1, 1]^2`**: if a biquadratic polynomial
vanishes at the nine lattice nodes `{-1, 0, 1}^2 ⊆ refSquare`, all nine coefficients vanish. -/
theorem q2Poly_eq_zero_of_lattice (a b c d c₂₀ c₀₂ c₂₁ c₁₂ c₂₂ : ℝ)
    (h : ∀ ξ ∈ refSquare,
      a + b * ξ 0 + c * ξ 1 + d * (ξ 0 * ξ 1) +
        c₂₀ * ξ 0 ^ 2 + c₀₂ * ξ 1 ^ 2 + c₂₁ * (ξ 0 ^ 2 * ξ 1) +
        c₁₂ * (ξ 0 * ξ 1 ^ 2) + c₂₂ * (ξ 0 ^ 2 * ξ 1 ^ 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧
      c₂₀ = 0 ∧ c₀₂ = 0 ∧ c₂₁ = 0 ∧ c₁₂ = 0 ∧ c₂₂ = 0 := by
  have h00 := h (refPt 0 0) (refPt_mem_refSquare (by norm_num) (by norm_num))
  have h10 := h (refPt 1 0) (refPt_mem_refSquare (by norm_num) (by norm_num))
  have hm10 := h (refPt (-1) 0) (refPt_mem_refSquare (by norm_num) (by norm_num))
  have h01 := h (refPt 0 1) (refPt_mem_refSquare (by norm_num) (by norm_num))
  have h0m1 := h (refPt 0 (-1)) (refPt_mem_refSquare (by norm_num) (by norm_num))
  have h11 := h (refPt 1 1) (refPt_mem_refSquare (by norm_num) (by norm_num))
  have hm11 := h (refPt (-1) 1) (refPt_mem_refSquare (by norm_num) (by norm_num))
  have h1m1 := h (refPt 1 (-1)) (refPt_mem_refSquare (by norm_num) (by norm_num))
  have hm1m1 := h (refPt (-1) (-1)) (refPt_mem_refSquare (by norm_num) (by norm_num))
  simp only [refPt, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10 hm10
  simp only [refPt, Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h0m1 h11 hm11 h1m1 hm1m1
  norm_num at h00 h10 hm10 h01 h0m1 h11 hm11 h1m1 hm1m1
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Nine-point `refSquare` unisolvence characterization for `Q_1` representability**: a
biquadratic perturbation `q₀ + c₂₀ ξ₀² + c₀₂ ξ₁² + c₂₁ ξ₀² ξ₁ + c₁₂ ξ₀ ξ₁² + c₂₂ ξ₀² ξ₁²`
with `q₀ ∈ q1Space2D` agrees on `refSquare` with some `q ∈ q1Space2D` if and only if all five
higher-order coefficients vanish. -/
theorem eqOn_refSquare_q1Space2D_iff {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hq₀ : q₀ ∈ q1Space2D)
    (c₂₀ c₀₂ c₂₁ c₁₂ c₂₂ : ℝ) :
    (∃ q ∈ q1Space2D, Set.EqOn
      (fun ξ ↦ q₀ ξ + c₂₀ * ξ 0 ^ 2 + c₀₂ * ξ 1 ^ 2 + c₂₁ * (ξ 0 ^ 2 * ξ 1) +
        c₁₂ * (ξ 0 * ξ 1 ^ 2) + c₂₂ * (ξ 0 ^ 2 * ξ 1 ^ 2)) q refSquare) ↔
      c₂₀ = 0 ∧ c₀₂ = 0 ∧ c₂₁ = 0 ∧ c₁₂ = 0 ∧ c₂₂ = 0 := by
  constructor
  · rintro ⟨q, hq, heq⟩
    obtain ⟨a₀, b₀, c₀, d₀, hq₀_eq⟩ := mem_q1Space2D_iff.mp hq₀
    obtain ⟨a₁, b₁, c₁, d₁, hq_eq⟩ := mem_q1Space2D_iff.mp hq
    have hvan : ∀ ξ ∈ refSquare,
        (a₀ - a₁) + (b₀ - b₁) * ξ 0 + (c₀ - c₁) * ξ 1 + (d₀ - d₁) * (ξ 0 * ξ 1) +
          c₂₀ * ξ 0 ^ 2 + c₀₂ * ξ 1 ^ 2 + c₂₁ * (ξ 0 ^ 2 * ξ 1) +
          c₁₂ * (ξ 0 * ξ 1 ^ 2) + c₂₂ * (ξ 0 ^ 2 * ξ 1 ^ 2) = 0 := by
      intro ξ hξ
      have hξ_eq := heq hξ
      dsimp only at hξ_eq
      rw [hq₀_eq ξ, hq_eq ξ] at hξ_eq
      linarith
    obtain ⟨_, _, _, _, hc20, hc02, hc21, hc12, hc22⟩ :=
      q2Poly_eq_zero_of_lattice _ _ _ _ c₂₀ c₀₂ c₂₁ c₁₂ c₂₂ hvan
    exact ⟨hc20, hc02, hc21, hc12, hc22⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨q₀, hq₀, fun ξ _ ↦ ?_⟩
    ring

/-- **Four-corner `Q_1` uniqueness on `refSquare`**: two functions in `q1Space2D` that agree on
`refSquare = [-1, 1]^2` are identically equal on `ℝ²`. -/
theorem eq_of_eqOn_refSquare_q1Space2D {q₁ q₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq₁ : q₁ ∈ q1Space2D) (hq₂ : q₂ ∈ q1Space2D) (heq : Set.EqOn q₁ q₂ refSquare) :
    q₁ = q₂ := by
  obtain ⟨a₁, b₁, c₁, d₁, hq₁_eq⟩ := mem_q1Space2D_iff.mp hq₁
  obtain ⟨a₂, b₂, c₂, d₂, hq₂_eq⟩ := mem_q1Space2D_iff.mp hq₂
  have hvan : ∀ ξ ∈ refSquare,
      (a₁ - a₂) + (b₁ - b₂) * ξ 0 + (c₁ - c₂) * ξ 1 + (d₁ - d₂) * (ξ 0 * ξ 1) +
        0 * ξ 0 ^ 2 + 0 * ξ 1 ^ 2 + 0 * (ξ 0 ^ 2 * ξ 1) +
        0 * (ξ 0 * ξ 1 ^ 2) + 0 * (ξ 0 ^ 2 * ξ 1 ^ 2) = 0 := by
    intro ξ hξ
    have hξ_eq := heq hξ
    rw [hq₁_eq ξ, hq₂_eq ξ] at hξ_eq
    linarith
  obtain ⟨ha, hb, hc, hd, _⟩ := q2Poly_eq_zero_of_lattice _ _ _ _ 0 0 0 0 0 hvan
  ext ξ
  rw [hq₁_eq ξ, hq₂_eq ξ, sub_eq_zero.mp ha, sub_eq_zero.mp hb,
    sub_eq_zero.mp hc, sub_eq_zero.mp hd]

end PullbackExactness

/-! ### 2. The `π/4` Rotation Example (`fig:rotation`) -/

section PiQuarterRotation

/-- The `π/4` anti-clockwise rotation affine map `F(ξ, η) = (1/√2)(ξ - η, ξ + η)` from
`Aff(K̂)` (`fig:rotation`). -/
def piQuarterRotMap : AffineQuadMap where
  c₁ := 0
  c₂ := 0
  a₁ := 1 / Real.sqrt 2
  a₂ := -(1 / Real.sqrt 2)
  b₁ := 1 / Real.sqrt 2
  b₂ := 1 / Real.sqrt 2
  jac_ne_zero := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : Real.sqrt 2 ≠ 0 := by positivity
    have h : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) - -(1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 := by
      field_simp
      linarith
    rw [h]
    exact one_ne_zero

@[simp]
theorem piQuarterRotMap_c₁ : piQuarterRotMap.c₁ = 0 := by rfl

@[simp]
theorem piQuarterRotMap_c₂ : piQuarterRotMap.c₂ = 0 := by rfl

@[simp]
theorem piQuarterRotMap_a₁ : piQuarterRotMap.a₁ = 1 / Real.sqrt 2 := by rfl

@[simp]
theorem piQuarterRotMap_a₂ : piQuarterRotMap.a₂ = -(1 / Real.sqrt 2) := by rfl

@[simp]
theorem piQuarterRotMap_b₁ : piQuarterRotMap.b₁ = 1 / Real.sqrt 2 := by rfl

@[simp]
theorem piQuarterRotMap_b₂ : piQuarterRotMap.b₂ = 1 / Real.sqrt 2 := by rfl

@[grind =]
theorem piQuarterRotMap_toFun_zero (ξ : EuclideanSpace ℝ (Fin 2)) :
    piQuarterRotMap.toFun ξ 0 = (ξ 0 - ξ 1) / Real.sqrt 2 := by
  rw [AffineQuadMap.toFun_apply_zero, piQuarterRotMap_c₁, piQuarterRotMap_a₁, piQuarterRotMap_a₂]
  ring

@[grind =]
theorem piQuarterRotMap_toFun_one (ξ : EuclideanSpace ℝ (Fin 2)) :
    piQuarterRotMap.toFun ξ 1 = (ξ 0 + ξ 1) / Real.sqrt 2 := by
  rw [AffineQuadMap.toFun_apply_one, piQuarterRotMap_c₂, piQuarterRotMap_b₁, piQuarterRotMap_b₂]
  ring

/-- The four corner vertices of `refSquare = [-1, 1]^2` map under `piQuarterRotMap` to the rotated
square vertices `(0, -√2)`, `(√2, 0)`, `(0, √2)`, `(-√2, 0)` shown in `fig:rotation`. -/
theorem piQuarterRotMap_vertices :
    piQuarterRotMap.toFun (WithLp.toLp 2 ![-1, -1]) = WithLp.toLp 2 ![0, -Real.sqrt 2] ∧
      piQuarterRotMap.toFun (WithLp.toLp 2 ![1, -1]) = WithLp.toLp 2 ![Real.sqrt 2, 0] ∧
      piQuarterRotMap.toFun (WithLp.toLp 2 ![1, 1]) = WithLp.toLp 2 ![0, Real.sqrt 2] ∧
      piQuarterRotMap.toFun (WithLp.toLp 2 ![-1, 1]) = WithLp.toLp 2 ![-Real.sqrt 2, 0] := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext i
      fin_cases i <;>
        · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one]
          first
          | rw [piQuarterRotMap_toFun_zero]
          | rw [piQuarterRotMap_toFun_one]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp
          linarith

/-- `piQuarterRotMap` is not axis-aligned. -/
theorem not_piQuarterRotMap_isAxisAligned : ¬ piQuarterRotMap.IsAxisAligned := by
  rw [AffineQuadMap.isAxisAligned_def, piQuarterRotMap_a₁, piQuarterRotMap_a₂]
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith

/-- Pullback of `u(x, y) = xy` (`q1Poly2D 0 0 0 1`) under the `π/4` rotation map equals
`(1 / 2) * (ξ² - η²)`. -/
theorem piQuarterRot_pullback_xy (ξ : EuclideanSpace ℝ (Fin 2)) :
    (q1Poly2D 0 0 0 1 ∘ piQuarterRotMap.toFun) ξ = (1 / 2) * (ξ 0 ^ 2 - ξ 1 ^ 2) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  simp only [Function.comp_apply, q1Poly2D_apply, piQuarterRotMap_toFun_zero,
    piQuarterRotMap_toFun_one]
  field_simp
  nlinarith

/-- The bilinear monomial `u(x, y) = xy` (`q1Poly2D 0 0 0 1`) is not exactly represented on the
`π/4`-rotated element `piQuarterRotMap`. -/
theorem not_isExactlyRepresentedOnAffine_piQuarterRot :
    ¬ IsExactlyRepresentedOnAffine (q1Poly2D 0 0 0 1) piQuarterRotMap := by
  rw [isExactlyRepresentedOnAffine_def]
  have hcomp : (q1Poly2D 0 0 0 1 ∘ piQuarterRotMap.toFun) =
      fun ξ ↦ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ξ + (1 / 2) * ξ 0 ^ 2 + (-1 / 2) * ξ 1 ^ 2 +
        0 * (ξ 0 ^ 2 * ξ 1) + 0 * (ξ 0 * ξ 1 ^ 2) + 0 * (ξ 0 ^ 2 * ξ 1 ^ 2) := by
    ext ξ
    rw [piQuarterRot_pullback_xy ξ]
    simp only [Pi.zero_apply]
    ring
  rw [hcomp, eqOn_refSquare_q1Space2D_iff q1Space2D.zero_mem]
  norm_num

end PiQuarterRotation

/-! ### 3. Exact Representation Theorem for Affine Meshes (`thm:exactrep`) -/

section AffineExactRepresentation

/-- Pullback expansion (`eq:expansion` / `eq:terms`) of `u(x, y) = a + bx + cy + dxy` along an
affine quadrilateral map `F ∈ Aff(K̂)` into a `Q_1` component plus `d a₁ b₁ ξ² + d a₂ b₂ η²`. -/
theorem q1Poly2D_comp_affineQuadMap (a b c d : ℝ) (F : AffineQuadMap)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    (q1Poly2D a b c d ∘ F.toFun) ξ =
      q1Poly2D
        (a + b * F.c₁ + c * F.c₂ + d * (F.c₁ * F.c₂))
        (b * F.a₁ + c * F.b₁ + d * (F.c₁ * F.b₁ + F.a₁ * F.c₂))
        (b * F.a₂ + c * F.b₂ + d * (F.c₁ * F.b₂ + F.a₂ * F.c₂))
        (d * (F.a₁ * F.b₂ + F.a₂ * F.b₁)) ξ +
      (d * F.a₁ * F.b₁) * ξ 0 ^ 2 + (d * F.a₂ * F.b₂) * ξ 1 ^ 2 := by
  simp only [Function.comp_apply, q1Poly2D_apply, AffineQuadMap.toFun_apply_zero,
    AffineQuadMap.toFun_apply_one]
  ring

/-- **Theorem (`thm:exactrep`, element-level)**: for a non-degenerate bilinear polynomial
`u = q1Poly2D a b c d` with `d ≠ 0`, `u` is exactly represented on `F ∈ Aff(K̂)` if and only if
`F` maps `K̂` to an axis-aligned rectangle (`F.IsAxisAligned`). -/
theorem exactRep_q1_affine_iff (a b c : ℝ) {d : ℝ} (hd : d ≠ 0) (F : AffineQuadMap) :
    IsExactlyRepresentedOnAffine (q1Poly2D a b c d) F ↔ F.IsAxisAligned := by
  let q₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    q1Poly2D
      (a + b * F.c₁ + c * F.c₂ + d * (F.c₁ * F.c₂))
      (b * F.a₁ + c * F.b₁ + d * (F.c₁ * F.b₁ + F.a₁ * F.c₂))
      (b * F.a₂ + c * F.b₂ + d * (F.c₁ * F.b₂ + F.a₂ * F.c₂))
      (d * (F.a₁ * F.b₂ + F.a₂ * F.b₁))
  have hq₀ : q₀ ∈ q1Space2D := q1Poly2D_mem_q1Space2D _ _ _ _
  have hcomp : (q1Poly2D a b c d ∘ F.toFun) =
      fun ξ ↦ q₀ ξ + (d * F.a₁ * F.b₁) * ξ 0 ^ 2 + (d * F.a₂ * F.b₂) * ξ 1 ^ 2 +
        0 * (ξ 0 ^ 2 * ξ 1) + 0 * (ξ 0 * ξ 1 ^ 2) + 0 * (ξ 0 ^ 2 * ξ 1 ^ 2) := by
    ext ξ
    rw [q1Poly2D_comp_affineQuadMap]
    dsimp only [q₀]
    ring
  rw [isExactlyRepresentedOnAffine_def, hcomp, eqOn_refSquare_q1Space2D_iff hq₀,
    AffineQuadMap.isAxisAligned_def]
  constructor
  · rintro ⟨hd1, hd2, _⟩
    have h1 : F.a₁ * F.b₁ = 0 := by
      have : d * (F.a₁ * F.b₁) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hd
    have h2 : F.a₂ * F.b₂ = 0 := by
      have : d * (F.a₂ * F.b₂) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hd
    have hjac := F.jac_ne_zero
    rcases mul_eq_zero.mp h1 with ha1 | hb1
    · right
      have ha2 : F.a₂ ≠ 0 := fun ha2 ↦ hjac (by simp [ha1, ha2])
      have hb2 : F.b₂ = 0 := (mul_eq_zero.mp h2).resolve_left ha2
      exact ⟨ha1, hb2⟩
    · left
      have hb2 : F.b₂ ≠ 0 := fun hb2 ↦ hjac (by simp [hb1, hb2])
      have ha2 : F.a₂ = 0 := (mul_eq_zero.mp h2).resolve_right hb2
      exact ⟨ha2, hb1⟩
  · rintro (⟨ha2, hb1⟩ | ⟨ha1, hb2⟩)
    · exact ⟨by simp [hb1], by simp [ha2], rfl, rfl, rfl⟩
    · exact ⟨by simp [ha1], by simp [hb2], rfl, rfl, rfl⟩

/-- **Theorem (`thm:exactrep`, global-mesh)**: on an affinely mapped `Q_1` mesh `mesh`, a
bilinear function `u = q1Poly2D a b c d` with `d ≠ 0` belongs to `IsInMappedAffineSpace mesh` if
and only if every element `mesh e` is axis-aligned. -/
theorem mem_mappedAffineSpace_q1_iff {ι : Type*} (mesh : ι → AffineQuadMap)
    (a b c : ℝ) {d : ℝ} (hd : d ≠ 0) :
    IsInMappedAffineSpace mesh (q1Poly2D a b c d) ↔ ∀ e, (mesh e).IsAxisAligned := by
  rw [isInMappedAffineSpace_def]
  exact forall_congr' fun e ↦ exactRep_q1_affine_iff a b c hd (mesh e)

/-- **Linear functions (`d = 0`) are unconditionally representable**: every affinely mapped `Q_1`
element represents `q1Poly2D a b c 0` exactly. -/
theorem p1Poly_isExactlyRepresentedOnAffine (a b c : ℝ) (F : AffineQuadMap) :
    IsExactlyRepresentedOnAffine (q1Poly2D a b c 0) F := by
  rw [isExactlyRepresentedOnAffine_def]
  refine ⟨q1Poly2D (a + b * F.c₁ + c * F.c₂) (b * F.a₁ + c * F.b₁)
    (b * F.a₂ + c * F.b₂) 0, q1Poly2D_mem_q1Space2D _ _ _ _, fun ξ _ ↦ ?_⟩
  rw [q1Poly2D_comp_affineQuadMap]
  ring_nf

/-- Every affine function `u ∈ p1Space 2` belongs to `mappedAffineSpace mesh` for an arbitrary
affine quadrilateral mesh. -/
theorem mem_p1Space_mappedAffineSpace {ι : Type*} (mesh : ι → AffineQuadMap)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : u ∈ p1Space 2) :
    u ∈ mappedAffineSpace mesh := by
  obtain ⟨a, b, hu_eq⟩ := mem_p1Space_iff.mp hu
  have hu_q1 : u = q1Poly2D a (b 0) (b 1) 0 := by
    ext x
    rw [hu_eq x, q1Poly2D_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hu_q1, mem_mappedAffineSpace_iff, isInMappedAffineSpace_def]
  exact fun e ↦ p1Poly_isExactlyRepresentedOnAffine a (b 0) (b 1) (mesh e)

end AffineExactRepresentation

/-! ### 4. Isoparametric Mapping Class (`Cor:Isoparametric`) — Counterexample and Sharp Repair -/

section IsoparametricExactRepresentation

/-- The identity affine quadrilateral map `F(ξ, η) = (ξ, η)` in `Aff(K̂)`. -/
def idAffineMap : AffineQuadMap where
  c₁ := 0
  c₂ := 0
  a₁ := 1
  a₂ := 0
  b₁ := 0
  b₂ := 1
  jac_ne_zero := by norm_num

@[simp]
theorem idAffineMap_c₁ : idAffineMap.c₁ = 0 := by rfl

@[simp]
theorem idAffineMap_c₂ : idAffineMap.c₂ = 0 := by rfl

@[simp]
theorem idAffineMap_a₁ : idAffineMap.a₁ = 1 := by rfl

@[simp]
theorem idAffineMap_a₂ : idAffineMap.a₂ = 0 := by rfl

@[simp]
theorem idAffineMap_b₁ : idAffineMap.b₁ = 0 := by rfl

@[simp]
theorem idAffineMap_b₂ : idAffineMap.b₂ = 1 := by rfl

@[simp, grind =]
theorem idAffineMap_toFun (ξ : EuclideanSpace ℝ (Fin 2)) : idAffineMap.toFun ξ = ξ := by
  ext i
  fin_cases i <;>
    simp [AffineQuadMap.toFun_apply_zero, AffineQuadMap.toFun_apply_one]

/-- `idAffineMap` is axis-aligned. -/
theorem idAffineMap_isAxisAligned : idAffineMap.IsAxisAligned := by
  rw [AffineQuadMap.isAxisAligned_def]
  left
  exact ⟨rfl, rfl⟩

/-- An isoparametric map `F ∈ Bi(K̂)` is **axis-aligned affine** if its bilinear distortion terms
vanish (`a₃ = 0 ∧ b₃ = 0`) and its linear part is axis-aligned
(`(a₂ = 0 ∧ b₁ = 0) ∨ (a₁ = 0 ∧ b₂ = 0)`). -/
def IsoparametricQuadMap.IsAxisAlignedAffine (F : IsoparametricQuadMap) : Prop :=
  F.a₃ = 0 ∧ F.b₃ = 0 ∧ ((F.a₂ = 0 ∧ F.b₁ = 0) ∨ (F.a₁ = 0 ∧ F.b₂ = 0))

/-- Definitional unfolding of `IsoparametricQuadMap.IsAxisAlignedAffine`. -/
theorem IsoparametricQuadMap.isAxisAlignedAffine_def (F : IsoparametricQuadMap) :
    F.IsAxisAlignedAffine ↔
      F.a₃ = 0 ∧ F.b₃ = 0 ∧ ((F.a₂ = 0 ∧ F.b₁ = 0) ∨ (F.a₁ = 0 ∧ F.b₂ = 0)) := by
  rfl

private lemma toIsoparametricQuadMap_zero_fields (F : AffineQuadMap) :
    F.toIsoparametricQuadMap.c₁ = F.c₁ ∧ F.toIsoparametricQuadMap.a₁ = F.a₁ ∧
      F.toIsoparametricQuadMap.a₂ = F.a₂ ∧ F.toIsoparametricQuadMap.a₃ = 0 := by
  have hvan : ∀ ξ ∈ refSquare,
      (F.toIsoparametricQuadMap.c₁ - F.c₁) +
        (F.toIsoparametricQuadMap.a₁ - F.a₁) * ξ 0 +
        (F.toIsoparametricQuadMap.a₂ - F.a₂) * ξ 1 +
        F.toIsoparametricQuadMap.a₃ * (ξ 0 * ξ 1) +
        0 * ξ 0 ^ 2 + 0 * ξ 1 ^ 2 + 0 * (ξ 0 ^ 2 * ξ 1) +
        0 * (ξ 0 * ξ 1 ^ 2) + 0 * (ξ 0 ^ 2 * ξ 1 ^ 2) = 0 := by
    intro ξ _
    have h0 : F.toIsoparametricQuadMap.toFun ξ 0 = F.toFun ξ 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
        (AffineQuadMap.toFun_toIsoparametricQuadMap F ξ)
    rw [IsoparametricQuadMap.toFun_apply_zero, AffineQuadMap.toFun_apply_zero] at h0
    linarith
  obtain ⟨hc, ha1, ha2, ha3, _⟩ := q2Poly_eq_zero_of_lattice _ _ _ _ 0 0 0 0 0 hvan
  exact ⟨sub_eq_zero.mp hc, sub_eq_zero.mp ha1, sub_eq_zero.mp ha2, ha3⟩

private lemma toIsoparametricQuadMap_one_fields (F : AffineQuadMap) :
    F.toIsoparametricQuadMap.c₂ = F.c₂ ∧ F.toIsoparametricQuadMap.b₁ = F.b₁ ∧
      F.toIsoparametricQuadMap.b₂ = F.b₂ ∧ F.toIsoparametricQuadMap.b₃ = 0 := by
  have hvan : ∀ ξ ∈ refSquare,
      (F.toIsoparametricQuadMap.c₂ - F.c₂) +
        (F.toIsoparametricQuadMap.b₁ - F.b₁) * ξ 0 +
        (F.toIsoparametricQuadMap.b₂ - F.b₂) * ξ 1 +
        F.toIsoparametricQuadMap.b₃ * (ξ 0 * ξ 1) +
        0 * ξ 0 ^ 2 + 0 * ξ 1 ^ 2 + 0 * (ξ 0 ^ 2 * ξ 1) +
        0 * (ξ 0 * ξ 1 ^ 2) + 0 * (ξ 0 ^ 2 * ξ 1 ^ 2) = 0 := by
    intro ξ _
    have h1 : F.toIsoparametricQuadMap.toFun ξ 1 = F.toFun ξ 1 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
        (AffineQuadMap.toFun_toIsoparametricQuadMap F ξ)
    rw [IsoparametricQuadMap.toFun_apply_one, AffineQuadMap.toFun_apply_one] at h1
    linarith
  obtain ⟨hc, hb1, hb2, hb3, _⟩ := q2Poly_eq_zero_of_lattice _ _ _ _ 0 0 0 0 0 hvan
  exact ⟨sub_eq_zero.mp hc, sub_eq_zero.mp hb1, sub_eq_zero.mp hb2, hb3⟩

/-- An embedded affine map `F.toIsoparametricQuadMap` is axis-aligned affine iff `F` is
axis-aligned. -/
@[simp]
theorem AffineQuadMap.isAxisAlignedAffine_toIsoparametricQuadMap (F : AffineQuadMap) :
    F.toIsoparametricQuadMap.IsAxisAlignedAffine ↔ F.IsAxisAligned := by
  obtain ⟨_, ha1, ha2, ha3⟩ := toIsoparametricQuadMap_zero_fields F
  obtain ⟨_, hb1, hb2, hb3⟩ := toIsoparametricQuadMap_one_fields F
  rw [IsoparametricQuadMap.isAxisAlignedAffine_def, AffineQuadMap.isAxisAligned_def,
    ha1, ha2, ha3, hb1, hb2, hb3]
  simp

/-- **Counterexample to literal `Cor:Isoparametric`**: the identity map
`idAffineMap.toIsoparametricQuadMap ∈ Bi(K̂)` exactly represents `u(x, y) = xy` (`d = 1 ≠ 0`) on
`refSquare`. -/
theorem corIsoparametric_counterexample :
    IsExactlyRepresentedOnIso (q1Poly2D 0 0 0 1) idAffineMap.toIsoparametricQuadMap := by
  rw [isExactlyRepresentedOnIso_def]
  refine ⟨q1Poly2D 0 0 0 1, q1Poly2D_mem_q1Space2D 0 0 0 1, fun ξ _ ↦ ?_⟩
  rw [Function.comp_apply, AffineQuadMap.toFun_toIsoparametricQuadMap, idAffineMap_toFun]

/-- Global-mesh counterexample to literal `Cor:Isoparametric`: on a mesh of identity maps in
`Bi(K̂)`, `u(x, y) = xy` belongs to `IsInMappedIsoSpace`. -/
theorem corIsoparametric_mesh_counterexample (ι : Type*) :
    IsInMappedIsoSpace (fun _ : ι ↦ idAffineMap.toIsoparametricQuadMap) (q1Poly2D 0 0 0 1) := by
  rw [isInMappedIsoSpace_def]
  exact fun _ ↦ corIsoparametric_counterexample

/-- Explicit pullback expansion of `q1Poly2D a b c d` along an isoparametric map `F ∈ Bi(K̂)`
into a `Q_1` component plus the five higher-order terms `ξ²`, `η²`, `ξ²η`, `ξη²`, `ξ²η²`. -/
theorem q1Poly2D_comp_isoparametricQuadMap (a b c d : ℝ) (F : IsoparametricQuadMap)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    (q1Poly2D a b c d ∘ F.toFun) ξ =
      q1Poly2D
        (a + b * F.c₁ + c * F.c₂ + d * (F.c₁ * F.c₂))
        (b * F.a₁ + c * F.b₁ + d * (F.c₁ * F.b₁ + F.a₁ * F.c₂))
        (b * F.a₂ + c * F.b₂ + d * (F.c₁ * F.b₂ + F.a₂ * F.c₂))
        (b * F.a₃ + c * F.b₃ +
          d * (F.c₁ * F.b₃ + F.a₃ * F.c₂ + F.a₁ * F.b₂ + F.a₂ * F.b₁)) ξ +
      (d * F.a₁ * F.b₁) * ξ 0 ^ 2 +
      (d * F.a₂ * F.b₂) * ξ 1 ^ 2 +
      (d * (F.a₁ * F.b₃ + F.a₃ * F.b₁)) * (ξ 0 ^ 2 * ξ 1) +
      (d * (F.a₂ * F.b₃ + F.a₃ * F.b₂)) * (ξ 0 * ξ 1 ^ 2) +
      (d * F.a₃ * F.b₃) * (ξ 0 ^ 2 * ξ 1 ^ 2) := by
  simp only [Function.comp_apply, q1Poly2D_apply, IsoparametricQuadMap.toFun_apply_zero,
    IsoparametricQuadMap.toFun_apply_one]
  ring

/-- **Sharp repair of `Cor:Isoparametric` (element-level)**: for `u = q1Poly2D a b c d` with
`d ≠ 0`, `u` is exactly represented on `F ∈ Bi(K̂)` if and only if `F` is axis-aligned affine
(`F.IsAxisAlignedAffine`). -/
theorem corIsoparametric_sharp_iff (a b c : ℝ) {d : ℝ} (hd : d ≠ 0)
    (F : IsoparametricQuadMap) :
    IsExactlyRepresentedOnIso (q1Poly2D a b c d) F ↔ F.IsAxisAlignedAffine := by
  let q₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    q1Poly2D
      (a + b * F.c₁ + c * F.c₂ + d * (F.c₁ * F.c₂))
      (b * F.a₁ + c * F.b₁ + d * (F.c₁ * F.b₁ + F.a₁ * F.c₂))
      (b * F.a₂ + c * F.b₂ + d * (F.c₁ * F.b₂ + F.a₂ * F.c₂))
      (b * F.a₃ + c * F.b₃ +
        d * (F.c₁ * F.b₃ + F.a₃ * F.c₂ + F.a₁ * F.b₂ + F.a₂ * F.b₁))
  have hq₀ : q₀ ∈ q1Space2D := q1Poly2D_mem_q1Space2D _ _ _ _
  have hcomp : (q1Poly2D a b c d ∘ F.toFun) = fun ξ ↦
      q₀ ξ +
        (d * F.a₁ * F.b₁) * ξ 0 ^ 2 +
        (d * F.a₂ * F.b₂) * ξ 1 ^ 2 +
        (d * (F.a₁ * F.b₃ + F.a₃ * F.b₁)) * (ξ 0 ^ 2 * ξ 1) +
        (d * (F.a₂ * F.b₃ + F.a₃ * F.b₂)) * (ξ 0 * ξ 1 ^ 2) +
        (d * F.a₃ * F.b₃) * (ξ 0 ^ 2 * ξ 1 ^ 2) := by
    ext ξ
    exact q1Poly2D_comp_isoparametricQuadMap a b c d F ξ
  rw [isExactlyRepresentedOnIso_def, hcomp, eqOn_refSquare_q1Space2D_iff hq₀,
    IsoparametricQuadMap.isAxisAlignedAffine_def]
  constructor
  · rintro ⟨hc20, hc02, hc21, hc12, hc22⟩
    have h11 : F.a₁ * F.b₁ = 0 :=
      (mul_eq_zero.mp (by linarith : d * (F.a₁ * F.b₁) = 0)).resolve_left hd
    have h22 : F.a₂ * F.b₂ = 0 :=
      (mul_eq_zero.mp (by linarith : d * (F.a₂ * F.b₂) = 0)).resolve_left hd
    have h13 : F.a₁ * F.b₃ + F.a₃ * F.b₁ = 0 := (mul_eq_zero.mp hc21).resolve_left hd
    have h23 : F.a₂ * F.b₃ + F.a₃ * F.b₂ = 0 := (mul_eq_zero.mp hc12).resolve_left hd
    have h33 : F.a₃ * F.b₃ = 0 :=
      (mul_eq_zero.mp (by linarith : d * (F.a₃ * F.b₃) = 0)).resolve_left hd
    have hjac0 : F.a₁ * F.b₂ - F.a₂ * F.b₁ ≠ 0 := by
      have hz := F.jac_ne_zero (0 : EuclideanSpace ℝ (Fin 2))
        (by rw [mem_refSquare_iff]; constructor <;> norm_num)
      simpa using hz
    have ha3b3 : F.a₃ = 0 ∧ F.b₃ = 0 := by
      rcases mul_eq_zero.mp h33 with ha3 | hb3
      · refine ⟨ha3, ?_⟩
        by_contra hb3
        have ha1 : F.a₁ = 0 := (mul_eq_zero.mp (by simpa [ha3] using h13)).resolve_right hb3
        have ha2 : F.a₂ = 0 := (mul_eq_zero.mp (by simpa [ha3] using h23)).resolve_right hb3
        exact hjac0 (by simp [ha1, ha2])
      · refine ⟨?_, hb3⟩
        by_contra ha3
        have hb1 : F.b₁ = 0 := (mul_eq_zero.mp (by simpa [hb3] using h13)).resolve_left ha3
        have hb2 : F.b₂ = 0 := (mul_eq_zero.mp (by simpa [hb3] using h23)).resolve_left ha3
        exact hjac0 (by simp [hb1, hb2])
    refine ⟨ha3b3.1, ha3b3.2, ?_⟩
    rcases mul_eq_zero.mp h11 with ha1 | hb1
    · right
      have ha2 : F.a₂ ≠ 0 := fun ha2 ↦ hjac0 (by simp [ha1, ha2])
      exact ⟨ha1, (mul_eq_zero.mp h22).resolve_left ha2⟩
    · left
      have hb2 : F.b₂ ≠ 0 := fun hb2 ↦ hjac0 (by simp [hb1, hb2])
      exact ⟨(mul_eq_zero.mp h22).resolve_right hb2, hb1⟩
  · rintro ⟨ha3, hb3, halign⟩
    rcases halign with ⟨ha2, hb1⟩ | ⟨ha1, hb2⟩
    · exact ⟨by simp [hb1], by simp [ha2],
        by simp [ha3, hb1, hb3], by simp [ha2, ha3, hb3], by simp [ha3, hb3]⟩
    · exact ⟨by simp [ha1], by simp [hb2],
        by simp [ha1, ha3, hb3], by simp [ha3, hb2, hb3], by simp [ha3, hb3]⟩

/-- **Sharp repair of `Cor:Isoparametric` (global-mesh)**: for `d ≠ 0`, `q1Poly2D a b c d`
belongs to `IsInMappedIsoSpace mesh` if and only if every element `mesh e` is axis-aligned
affine. -/
theorem mem_mappedIsoSpace_q1_iff {ι : Type*} (mesh : ι → IsoparametricQuadMap)
    (a b c : ℝ) {d : ℝ} (hd : d ≠ 0) :
    IsInMappedIsoSpace mesh (q1Poly2D a b c d) ↔ ∀ e, (mesh e).IsAxisAlignedAffine := by
  rw [isInMappedIsoSpace_def]
  exact forall_congr' fun e ↦ corIsoparametric_sharp_iff a b c hd (mesh e)

/-- **Non-affine isoparametric impossibility**: any genuinely bilinear (non-affine) isoparametric
element `F ∈ Bi(K̂)` with `F.a₃ ≠ 0 ∨ F.b₃ ≠ 0` fails to represent `q1Poly2D a b c d` whenever
`d ≠ 0`. -/
theorem not_exactRep_iso_of_nonAffine (a b c : ℝ) {d : ℝ} (hd : d ≠ 0)
    {F : IsoparametricQuadMap} (hnon : F.a₃ ≠ 0 ∨ F.b₃ ≠ 0) :
    ¬ IsExactlyRepresentedOnIso (q1Poly2D a b c d) F := by
  rw [corIsoparametric_sharp_iff a b c hd F, IsoparametricQuadMap.isAxisAlignedAffine_def]
  rintro ⟨ha3, hb3, _⟩
  rcases hnon with h | h <;> contradiction

/-- A non-affine trapezoidal isoparametric map `F(ξ, η) = (ξ + (1/4) ξη, η)` in `Bi(K̂)`. -/
def nonAffineTrapezoidIsoMap : IsoparametricQuadMap where
  c₁ := 0
  c₂ := 0
  a₁ := 1
  a₂ := 0
  a₃ := 1 / 4
  b₁ := 0
  b₂ := 1
  b₃ := 0
  jac_ne_zero ξ hξ := by
    rw [mem_refSquare_iff] at hξ
    linarith [hξ.2.1]

@[simp]
theorem nonAffineTrapezoidIsoMap_a₃ : nonAffineTrapezoidIsoMap.a₃ = 1 / 4 := by rfl

@[simp]
theorem nonAffineTrapezoidIsoMap_b₃ : nonAffineTrapezoidIsoMap.b₃ = 0 := by rfl

/-- The non-affine trapezoidal isoparametric element `nonAffineTrapezoidIsoMap` cannot exactly
represent `u(x, y) = xy` (`q1Poly2D 0 0 0 1`). -/
theorem not_exactRep_iso_nonAffineTrapezoid :
    ¬ IsExactlyRepresentedOnIso (q1Poly2D 0 0 0 1) nonAffineTrapezoidIsoMap := by
  refine not_exactRep_iso_of_nonAffine 0 0 0 one_ne_zero (Or.inl ?_)
  rw [nonAffineTrapezoidIsoMap_a₃]
  norm_num

end IsoparametricExactRepresentation

/-! ### 5. Exactness of Galerkin Finite Element Solutions (`Cor:GalerkinExact`) -/

section GalerkinExactness

/-- **Corollary (`Cor:GalerkinExact`)**: if a consistent Galerkin finite element problem on
`mappedAffineSpace mesh` has a unique discrete solution `u_h` and analytical solution
`u = q1Poly2D a b c d` with `d ≠ 0`, then `u_h = u` if and only if every mesh element `mesh e`
is axis-aligned. -/
theorem corGalerkinExact {ι : Type*} (mesh : ι → AffineQuadMap)
    (B : (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] ℝ)
    (ℓ : (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] ℝ)
    (a b c : ℝ) {d : ℝ} (hd : d ≠ 0) {u_h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_h_mem : u_h ∈ mappedAffineSpace mesh)
    (hdiscrete : ∀ v ∈ mappedAffineSpace mesh, B u_h v = ℓ v)
    (hconsistent : ∀ v ∈ mappedAffineSpace mesh, B (q1Poly2D a b c d) v = ℓ v)
    (huniq : ∀ w₁ ∈ mappedAffineSpace mesh, ∀ w₂ ∈ mappedAffineSpace mesh,
      (∀ v ∈ mappedAffineSpace mesh, B w₁ v = B w₂ v) → w₁ = w₂) :
    u_h = q1Poly2D a b c d ↔ ∀ e, (mesh e).IsAxisAligned := by
  constructor
  · intro heq
    have hu_mem : q1Poly2D a b c d ∈ mappedAffineSpace mesh := heq ▸ hu_h_mem
    rw [mem_mappedAffineSpace_iff] at hu_mem
    exact (mem_mappedAffineSpace_q1_iff mesh a b c hd).mp hu_mem
  · intro halign
    have hu_mem : q1Poly2D a b c d ∈ mappedAffineSpace mesh := by
      rw [mem_mappedAffineSpace_iff]
      exact (mem_mappedAffineSpace_q1_iff mesh a b c hd).mpr halign
    refine huniq u_h hu_h_mem (q1Poly2D a b c d) hu_mem fun v hv ↦ ?_
    rw [hdiscrete v hv, hconsistent v hv]

/-- **Corollary (`Cor:GalerkinExact`, positive-definite form)**: positive definiteness of `B` on
`mappedAffineSpace mesh` implies discrete uniqueness and hence `u_h = u` iff `mesh` is
axis-aligned. -/
theorem corGalerkinExact_of_posDef {ι : Type*} (mesh : ι → AffineQuadMap)
    (B : (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] ℝ)
    (ℓ : (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] ℝ)
    (a b c : ℝ) {d : ℝ} (hd : d ≠ 0) {u_h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_h_mem : u_h ∈ mappedAffineSpace mesh)
    (hdiscrete : ∀ v ∈ mappedAffineSpace mesh, B u_h v = ℓ v)
    (hconsistent : ∀ v ∈ mappedAffineSpace mesh, B (q1Poly2D a b c d) v = ℓ v)
    (hpos : ∀ v ∈ mappedAffineSpace mesh, v ≠ 0 → 0 < B v v) :
    u_h = q1Poly2D a b c d ↔ ∀ e, (mesh e).IsAxisAligned := by
  refine corGalerkinExact mesh B ℓ a b c hd hu_h_mem hdiscrete hconsistent ?_
  intro w₁ hw₁ w₂ hw₂ heq
  by_contra hne
  have hsub_mem : w₁ - w₂ ∈ mappedAffineSpace mesh :=
    (mappedAffineSpace mesh).sub_mem hw₁ hw₂
  have hsub_ne : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
  have hlt : 0 < B (w₁ - w₂) (w₁ - w₂) := hpos (w₁ - w₂) hsub_mem hsub_ne
  have hzero : B (w₁ - w₂) (w₁ - w₂) = 0 := by
    rw [show B (w₁ - w₂) = B w₁ - B w₂ from map_sub B w₁ w₂, LinearMap.sub_apply,
      heq (w₁ - w₂) hsub_mem, sub_self]
  linarith

/-- **`IsCoercive.galerkinSolution` form of `Cor:GalerkinExact`**: on any real Hilbert space `V`
with coercive bilinear form `hB : IsCoercive B`, function evaluation map `Φ`, and discrete
subspace `W = (mappedAffineSpace mesh).comap Φ`, the Lax–Milgram Galerkin solution equals the
exact solution `u = hB.solutionOfFunctional ℓ` (assuming `Φ u = q1Poly2D a b c d` with `d ≠ 0`)
if and only if every element of `mesh` is axis-aligned. -/
theorem corGalerkinExact_isCoercive {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (Φ : V →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ)) (mesh : ι → AffineQuadMap)
    [CompleteSpace ((mappedAffineSpace mesh).comap Φ)]
    (ℓ : StrongDual ℝ V) (a b c : ℝ) {d : ℝ} (hd : d ≠ 0)
    (hu : Φ (hB.solutionOfFunctional ℓ) = q1Poly2D a b c d) :
    (hB.galerkinSolution ((mappedAffineSpace mesh).comap Φ) ℓ : V) =
        hB.solutionOfFunctional ℓ ↔
      ∀ e, (mesh e).IsAxisAligned := by
  let W : Submodule ℝ V := (mappedAffineSpace mesh).comap Φ
  rw [hB.coe_galerkinSolution_eq_galerkinProjector W ℓ,
    hB.galerkinProjector_eq_self_iff W (hB.solutionOfFunctional ℓ)]
  change hB.solutionOfFunctional ℓ ∈ (mappedAffineSpace mesh).comap Φ ↔
    ∀ e, (mesh e).IsAxisAligned
  rw [Submodule.mem_comap, hu, mem_mappedAffineSpace_iff]
  exact mem_mappedAffineSpace_q1_iff mesh a b c hd

/-- Evaluation embedding of `EuclideanSpace ℝ (Fin 6)` onto quadratic polynomials spanned by
`{1, x, y, xy, x², y²}`. -/
def quadBasisEval : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) where
  toFun c x :=
    c 0 + c 1 * x 0 + c 2 * x 1 + c 3 * (x 0 * x 1) + c 4 * x 0 ^ 2 + c 5 * x 1 ^ 2
  map_add' c₁ c₂ := by
    ext x
    simp only [Pi.add_apply, PiLp.add_apply]
    ring
  map_smul' r c := by
    ext x
    simp only [RingHom.id_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Definitional unfolding of `quadBasisEval`. -/
theorem quadBasisEval_def :
    quadBasisEval =
      { toFun := fun (c : EuclideanSpace ℝ (Fin 6)) (x : EuclideanSpace ℝ (Fin 2)) ↦
          c 0 + c 1 * x 0 + c 2 * x 1 + c 3 * (x 0 * x 1) + c 4 * x 0 ^ 2 + c 5 * x 1 ^ 2
        map_add' := fun c₁ c₂ ↦ by ext x; simp; ring
        map_smul' := fun r c ↦ by ext x; simp; ring } := by
  rfl

/-- Coordinate evaluation formula for `quadBasisEval`. -/
@[simp, grind =]
theorem quadBasisEval_apply (c : EuclideanSpace ℝ (Fin 6)) (x : EuclideanSpace ℝ (Fin 2)) :
    quadBasisEval c x =
      c 0 + c 1 * x 0 + c 2 * x 1 + c 3 * (x 0 * x 1) + c 4 * x 0 ^ 2 + c 5 * x 1 ^ 2 := by
  rfl

/-- `quadBasisEval` is injective: distinct coefficient vectors induce distinct functions on `ℝ²`.
-/
theorem quadBasisEval_injective : Function.Injective quadBasisEval := by
  intro c₁ c₂ heq
  have hsub : ∀ ξ ∈ refSquare,
      (c₁ 0 - c₂ 0) + (c₁ 1 - c₂ 1) * ξ 0 + (c₁ 2 - c₂ 2) * ξ 1 +
        (c₁ 3 - c₂ 3) * (ξ 0 * ξ 1) + (c₁ 4 - c₂ 4) * ξ 0 ^ 2 +
        (c₁ 5 - c₂ 5) * ξ 1 ^ 2 + 0 * (ξ 0 ^ 2 * ξ 1) + 0 * (ξ 0 * ξ 1 ^ 2) +
        0 * (ξ 0 ^ 2 * ξ 1 ^ 2) = 0 := by
    intro ξ _
    have hval := congrFun heq ξ
    simp only [quadBasisEval_apply] at hval
    linarith
  obtain ⟨h0, h1, h2, h3, h4, h5, _⟩ := q2Poly_eq_zero_of_lattice _ _ _ _ _ _ 0 0 0 hsub
  ext i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
  · exact sub_eq_zero.mp h2
  · exact sub_eq_zero.mp h3
  · exact sub_eq_zero.mp h4
  · exact sub_eq_zero.mp h5

/-- The standard inner product continuous bilinear form `innerSL ℝ` is coercive on any real inner
product space (`α = 1`). -/
theorem isCoercive_innerSL (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    IsCoercive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) := by
  refine ⟨1, one_pos, fun v ↦ ?_⟩
  change 1 * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫_ℝ
  rw [real_inner_self_eq_norm_mul_norm, one_mul]

/-- Concrete `IsCoercive` instantiation on `EuclideanSpace ℝ (Fin 6)` with an axis-aligned
identity mesh: the Galerkin solution in `W = (mappedAffineSpace mesh).comap quadBasisEval`
reproduces `u(x, y) = xy` (`q1Poly2D 0 0 0 1`) exactly. -/
theorem galerkinSolution_innerSL_id_mesh_eq :
    let V := EuclideanSpace ℝ (Fin 6)
    let hB := isCoercive_innerSL V
    let mesh : Unit → AffineQuadMap := fun _ ↦ idAffineMap
    let W : Submodule ℝ V := (mappedAffineSpace mesh).comap quadBasisEval
    let u₀ : V := WithLp.toLp 2 ![0, 0, 0, 1, 0, 0]
    let ℓ : StrongDual ℝ V := (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) u₀
    quadBasisEval (hB.galerkinSolution W ℓ : V) = q1Poly2D 0 0 0 1 := by
  intro V hB mesh W u₀ ℓ
  have hu_sol : hB.solutionOfFunctional ℓ = u₀ := by
    symm
    exact hB.eq_solutionOfFunctional fun _ ↦ rfl
  have hu_eval : quadBasisEval (hB.solutionOfFunctional ℓ) = q1Poly2D 0 0 0 1 := by
    rw [hu_sol]
    ext x
    simp [u₀]
  have hiff := corGalerkinExact_isCoercive hB quadBasisEval mesh ℓ 0 0 0 one_ne_zero hu_eval
  have heq : (hB.galerkinSolution W ℓ : V) = hB.solutionOfFunctional ℓ :=
    hiff.mpr fun _ ↦ idAffineMap_isAxisAligned
  rw [heq, hu_eval]

/-- Concrete `IsCoercive` non-exactness witness on `EuclideanSpace ℝ (Fin 6)` with the `π/4`
rotated mesh: the Galerkin solution fails to reproduce `u(x, y) = xy` (`q1Poly2D 0 0 0 1`). -/
theorem galerkinSolution_innerSL_piQuarterRot_mesh_ne :
    let V := EuclideanSpace ℝ (Fin 6)
    let hB := isCoercive_innerSL V
    let mesh : Unit → AffineQuadMap := fun _ ↦ piQuarterRotMap
    let W : Submodule ℝ V := (mappedAffineSpace mesh).comap quadBasisEval
    let u₀ : V := WithLp.toLp 2 ![0, 0, 0, 1, 0, 0]
    let ℓ : StrongDual ℝ V := (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) u₀
    quadBasisEval (hB.galerkinSolution W ℓ : V) ≠ q1Poly2D 0 0 0 1 := by
  intro V hB mesh W u₀ ℓ heq
  have hu_sol : hB.solutionOfFunctional ℓ = u₀ := by
    symm
    exact hB.eq_solutionOfFunctional fun _ ↦ rfl
  have hu_eval : quadBasisEval (hB.solutionOfFunctional ℓ) = q1Poly2D 0 0 0 1 := by
    rw [hu_sol]
    ext x
    simp [u₀]
  have hiff := corGalerkinExact_isCoercive hB quadBasisEval mesh ℓ 0 0 0 one_ne_zero hu_eval
  have hsol_eq : (hB.galerkinSolution W ℓ : V) = hB.solutionOfFunctional ℓ :=
    quadBasisEval_injective (heq.trans hu_eval.symm)
  exact not_piQuarterRotMap_isAxisAligned (hiff.mp hsol_eq ())

end GalerkinExactness

end Papers.arxiv_2609_16830

end
