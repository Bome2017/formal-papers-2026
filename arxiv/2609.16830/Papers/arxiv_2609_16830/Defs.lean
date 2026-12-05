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

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Bilinearity Preserving Algebraic Flux Correction

Shared polynomial spaces (`P_1`, `Q_1` in 2D and 3D), centered evaluations, stencil extrema,
quadratic lifting maps, Bilinear Maximum Principle and Bilinear Convexity predicates,
affine and isoparametric reference-to-physical quadrilateral mappings, and linear eccentricity
for `Papers.«arxiv-2609.16830»`.

## Main declarations

* `Papers.«arxiv-2609.16830».p1Space`, `Papers.«arxiv-2609.16830».q1Space2D`,
  `Papers.«arxiv-2609.16830».q1Space3D`, `Papers.«arxiv-2609.16830».q1Poly2D`,
  `Papers.«arxiv-2609.16830».q1Poly3D`, `Papers.«arxiv-2609.16830».mem_p1Space_iff`,
  `Papers.«arxiv-2609.16830».mem_q1Space2D_iff`, `Papers.«arxiv-2609.16830».mem_q1Space3D_iff`.
* `Papers.«arxiv-2609.16830».patchMin`, `Papers.«arxiv-2609.16830».patchMax`,
  `Papers.«arxiv-2609.16830».closedPatchMin`, `Papers.«arxiv-2609.16830».closedPatchMax`.
* `Papers.«arxiv-2609.16830».liftBilinear2D`, `Papers.«arxiv-2609.16830».liftTrilinear3D`.
* `Papers.«arxiv-2609.16830».SatisfiesWeakBMP`, `Papers.«arxiv-2609.16830».SatisfiesStrictBMP`,
  `Papers.«arxiv-2609.16830».SatisfiesZeroBMP`,
  `Papers.«arxiv-2609.16830».SatisfiesBilinearMuBound`,
  `Papers.«arxiv-2609.16830».IsBilinearlyConvex`,
  `Papers.«arxiv-2609.16830».IsStrictlyBilinearlyConvex`,
  `Papers.«arxiv-2609.16830».IsQ1Spanning`.
* `Papers.«arxiv-2609.16830».refSquare`, `Papers.«arxiv-2609.16830».AffineQuadMap`,
  `Papers.«arxiv-2609.16830».IsoparametricQuadMap`,
  `Papers.«arxiv-2609.16830».linearEccentricity`.

## Source correspondence

* `Bilinearity_Preserving.tex` (`arXiv:2609.16830`,
  2026-09-15):
  * `\label{eq:S_i}`, `\label{def:minmax}`, `\label{eq:condition}`,
    `\label{eq:conditionQ_1}`: `patchMin`, `patchMax`, `closedPatchMin`, `closedPatchMax`,
    `SatisfiesBilinearMuBound`.
  * `\label{Def:BilMax}` (`\label{eq:BMP}`): `SatisfiesWeakBMP`, `SatisfiesStrictBMP`.
  * `\label{eq:BMP2}`: `SatisfiesZeroBMP`.
  * `\label{Def:BilConv}` (`\label{eq:convexrep}`): `liftBilinear2D`, `IsBilinearlyConvex`,
    `IsStrictlyBilinearlyConvex`.
  * `\label{eq:Aff_map_class}`, `\label{eq:Bi_map_class}`: `refSquare`, `AffineQuadMap`,
    `IsoparametricQuadMap`.
  * Section 3.2.2 definition of linear eccentricity: `linearEccentricity`, `liftTrilinear3D`.

## Formalization notes

See `README.md#formalization-notes` for discrepancies formalized in downstream modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16830

open scoped InnerProductSpace

/-! ### 1. Finite Element Polynomial Spaces (`P_1`, `Q_1` in 2D and 3D) -/

section PolynomialSpaces

/-- The space `P_1(ℝ^d)` of affine functions on `EuclideanSpace ℝ (Fin d)`. -/
def p1Space (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  FiniteElement.totalDegreePolySubmodule d 1

/-- Definitional unfolding of `p1Space`. -/
theorem p1Space_def (d : ℕ) :
    p1Space d = FiniteElement.totalDegreePolySubmodule d 1 := by rfl

/-- Construct the affine function `x ↦ a + ⟪b, x⟫_ℝ` on `EuclideanSpace ℝ (Fin d)`. -/
def p1Poly (d : ℕ) (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x ↦ a + ⟪b, x⟫_ℝ

/-- Definitional unfolding of `p1Poly`. -/
theorem p1Poly_def (d : ℕ) (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    p1Poly d a b = fun x ↦ a + ⟪b, x⟫_ℝ := by rfl

/-- Evaluation formula for `p1Poly`. -/
@[simp, grind =]
theorem p1Poly_apply (d : ℕ) (a : ℝ) (b x : EuclideanSpace ℝ (Fin d)) :
    p1Poly d a b x = a + ⟪b, x⟫_ℝ := by rfl

/-- Every `p1Poly d a b` belongs to `p1Space d`. -/
theorem p1Poly_mem_p1Space (d : ℕ) (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    p1Poly d a b ∈ p1Space d := by
  rw [p1Space_def, FiniteElement.totalDegreePolySubmodule_def]
  have h0 : FiniteElement.monomialFun (0 : Fin d → ℕ) ∈
      FiniteElement.totalDegreePolySubmodule d 1 :=
    FiniteElement.monomialFun_mem_totalDegreePolySubmodule (by simp)
  have hcoord : ∀ i : Fin d,
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ∈
        FiniteElement.totalDegreePolySubmodule d 1 := fun i ↦ by
    let α : Fin d → ℕ := fun j ↦ if j = i then 1 else 0
    have hα : ∑ j : Fin d, α j ≤ 1 := by
      simp [α]
    have hmon : FiniteElement.monomialFun α = fun x : EuclideanSpace ℝ (Fin d) ↦ x i := by
      ext x
      rw [FiniteElement.monomialFun_def]
      simp [α]
    rw [← hmon]
    exact FiniteElement.monomialFun_mem_totalDegreePolySubmodule hα
  have hfun : p1Poly d a b =
      a • FiniteElement.monomialFun (0 : Fin d → ℕ) +
        ∑ i : Fin d, (b i) • (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := by
    ext x
    simp only [p1Poly_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      FiniteElement.monomialFun_def, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [PiLp.inner_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← FiniteElement.totalDegreePolySubmodule_def, hfun]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a h0)
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (b i) (hcoord i))

/-- Characterization of `p1Space d` as functions `x ↦ a + ⟪b, x⟫_ℝ`. -/
theorem mem_p1Space_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    p ∈ p1Space d ↔ ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin d)), ∀ x, p x = a + ⟪b, x⟫_ℝ := by
  constructor
  · intro hp
    rw [p1Space_def, FiniteElement.totalDegreePolySubmodule_def] at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨α, hα, rfl⟩
      by_cases hzero : ∀ i, α i = 0
      · refine ⟨1, 0, fun x ↦ ?_⟩
        rw [FiniteElement.monomialFun_def]
        simp [hzero]
      · push Not at hzero
        obtain ⟨i, hi⟩ := hzero
        have hi_one : α i = 1 := by
          have hle : α i ≤ ∑ j : Fin d, α j :=
            Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hother : ∀ j, j ≠ i → α j = 0 := fun j hj ↦ by
          have hsum2 : α i + α j ≤ ∑ k : Fin d, α k := by
            have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := α) hsub
              fun _ _ _ ↦ Nat.zero_le _
            simpa [Finset.sum_pair hj.symm] using hle
          omega
        refine ⟨0, WithLp.toLp 2 (fun j ↦ if j = i then 1 else 0), fun x ↦ ?_⟩
        rw [FiniteElement.monomialFun_def, zero_add, PiLp.inner_apply]
        have hprod : ∏ j : Fin d, x j ^ α j = x i := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ x j ^ α j) (Finset.mem_univ i)]
          have herase : ∏ j ∈ Finset.univ.erase i, x j ^ α j = 1 :=
            Finset.prod_eq_one fun j hj ↦ by
              rw [hother j (Finset.ne_of_mem_erase hj), pow_zero]
          rw [hi_one, pow_one, herase, mul_one]
        have hsum : ∑ j : Fin d,
            ⟪(WithLp.toLp 2 (fun k : Fin d ↦ if k = i then (1 : ℝ) else 0)) j, x j⟫_ℝ =
            x i := by
          simp [RCLike.inner_apply]
        exact hprod.trans hsum.symm
    · exact ⟨0, 0, fun _ ↦ by simp⟩
    · rintro f g _ _ ⟨a₁, b₁, hf⟩ ⟨a₂, b₂, hg⟩
      refine ⟨a₁ + a₂, b₁ + b₂, fun x ↦ ?_⟩
      simp [hf x, hg x, inner_add_left]
      ring
    · rintro c f _ ⟨a, b, hf⟩
      refine ⟨c * a, c • b, fun x ↦ ?_⟩
      simp [hf x, inner_smul_left]
      ring
  · rintro ⟨a, b, hp⟩
    have hfun : p = p1Poly d a b := funext hp
    rw [hfun]
    exact p1Poly_mem_p1Space d a b

/-- Constant functions belong to `p1Space d`. -/
theorem const_mem_p1Space (d : ℕ) (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ p1Space d :=
  mem_p1Space_iff.mpr ⟨c, 0, fun _ ↦ by simp⟩

/-- The space `Q_1(ℝ^2)` of bilinear polynomials on `EuclideanSpace ℝ (Fin 2)`. -/
def q1Space2D : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 1)

/-- Definitional unfolding of `q1Space2D`. -/
theorem q1Space2D_def :
    q1Space2D = FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 1) := by rfl

/-- Construct the 2D bilinear polynomial `x ↦ a + b * x 0 + c * x 1 + d * (x 0 * x 1)`. -/
def q1Poly2D (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a + b * x 0 + c * x 1 + d * (x 0 * x 1)

/-- Definitional unfolding of `q1Poly2D`. -/
theorem q1Poly2D_def (a b c d : ℝ) :
    q1Poly2D a b c d = fun x ↦ a + b * x 0 + c * x 1 + d * (x 0 * x 1) := by rfl

/-- Evaluation formula for `q1Poly2D`. -/
@[simp, grind =]
theorem q1Poly2D_apply (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    q1Poly2D a b c d x = a + b * x 0 + c * x 1 + d * (x 0 * x 1) := by rfl

/-- Every `q1Poly2D a b c d` belongs to `q1Space2D`. -/
theorem q1Poly2D_mem_q1Space2D (a b c d : ℝ) : q1Poly2D a b c d ∈ q1Space2D := by
  rw [q1Space2D_def]
  have m00 : FiniteElement.monomialFun ![0, 0] ∈
      FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 1) :=
    FiniteElement.monomialFun_mem_coordPolySubmodule fun i ↦ by fin_cases i <;> decide
  have m10 : FiniteElement.monomialFun ![1, 0] ∈
      FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 1) :=
    FiniteElement.monomialFun_mem_coordPolySubmodule fun i ↦ by fin_cases i <;> decide
  have m01 : FiniteElement.monomialFun ![0, 1] ∈
      FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 1) :=
    FiniteElement.monomialFun_mem_coordPolySubmodule fun i ↦ by fin_cases i <;> decide
  have m11 : FiniteElement.monomialFun ![1, 1] ∈
      FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 1) :=
    FiniteElement.monomialFun_mem_coordPolySubmodule fun i ↦ by fin_cases i <;> decide
  have hfun : q1Poly2D a b c d =
      a • FiniteElement.monomialFun ![0, 0] +
        b • FiniteElement.monomialFun ![1, 0] +
        c • FiniteElement.monomialFun ![0, 1] +
        d • FiniteElement.monomialFun ![1, 1] := by
    ext x
    simp [q1Poly2D_apply, FiniteElement.monomialFun_def, Fin.prod_univ_two]
  rw [hfun]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ a m00) (Submodule.smul_mem _ b m10))
    (Submodule.smul_mem _ c m01)) (Submodule.smul_mem _ d m11)

/-- Characterization of `q1Space2D` as bilinear polynomials `a + b x₀ + c x₁ + d x₀ x₁`. -/
theorem mem_q1Space2D_iff {p : EuclideanSpace ℝ (Fin 2) → ℝ} :
    p ∈ q1Space2D ↔
      ∃ a b c d : ℝ, ∀ x, p x = a + b * x 0 + c * x 1 + d * (x 0 * x 1) := by
  constructor
  · intro hp
    rw [q1Space2D_def, FiniteElement.coordPolySubmodule_def] at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨α, hα, rfl⟩
      have h0 : α 0 = 0 ∨ α 0 = 1 := by have := hα 0; omega
      have h1 : α 1 = 0 ∨ α 1 = 1 := by have := hα 1; omega
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · refine ⟨1, 0, 0, 0, fun x ↦ ?_⟩
        simp [FiniteElement.monomialFun_def, Fin.prod_univ_two, h0, h1]
      · refine ⟨0, 0, 1, 0, fun x ↦ ?_⟩
        simp [FiniteElement.monomialFun_def, Fin.prod_univ_two, h0, h1]
      · refine ⟨0, 1, 0, 0, fun x ↦ ?_⟩
        simp [FiniteElement.monomialFun_def, Fin.prod_univ_two, h0, h1]
      · refine ⟨0, 0, 0, 1, fun x ↦ ?_⟩
        simp [FiniteElement.monomialFun_def, Fin.prod_univ_two, h0, h1]
    · exact ⟨0, 0, 0, 0, fun _ ↦ by simp⟩
    · rintro f g _ _ ⟨a₁, b₁, c₁, d₁, hf⟩ ⟨a₂, b₂, c₂, d₂, hg⟩
      refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, fun x ↦ ?_⟩
      simp [hf x, hg x]
      ring
    · rintro r f _ ⟨a, b, c, d, hf⟩
      refine ⟨r * a, r * b, r * c, r * d, fun x ↦ ?_⟩
      simp [hf x]
      ring
  · rintro ⟨a, b, c, d, hp⟩
    have hfun : p = q1Poly2D a b c d := funext hp
    rw [hfun]
    exact q1Poly2D_mem_q1Space2D a b c d

/-- `p1Space 2` is contained in `q1Space2D`. -/
theorem p1Space_two_le_q1Space2D : p1Space 2 ≤ q1Space2D :=
  FiniteElement.totalDegreePolySubmodule_le_coordPolySubmodule fun _ ↦ le_rfl

/-- Constant functions belong to `q1Space2D`. -/
theorem const_mem_q1Space2D (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) ∈ q1Space2D :=
  mem_q1Space2D_iff.mpr ⟨c, 0, 0, 0, fun _ ↦ by ring⟩

/-- A `q1Poly2D a b c d` is globally constant if and only if `b = 0 ∧ c = 0 ∧ d = 0`. -/
theorem q1Poly2D_eq_const_iff (a b c d : ℝ) :
    (∃ k : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), q1Poly2D a b c d x = k) ↔
      b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    have h00 := hk (WithLp.toLp 2 ![0, 0])
    have h10 := hk (WithLp.toLp 2 ![1, 0])
    have h01 := hk (WithLp.toLp 2 ![0, 1])
    have h11 := hk (WithLp.toLp 2 ![1, 1])
    simp only [q1Poly2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10 h01 h11
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨a, fun _ ↦ by simp⟩

/-- Centered expansion of any `p ∈ q1Space2D` around `x₀ : EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_coeff_of_mem_q1Space2D_centered {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : p ∈ q1Space2D) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ b c d : ℝ,
      ∀ x, p x = p x₀ + b * (x 0 - x₀ 0) + c * (x 1 - x₀ 1) +
        d * ((x 0 - x₀ 0) * (x 1 - x₀ 1)) := by
  obtain ⟨a, b₀, c₀, d₀, h⟩ := mem_q1Space2D_iff.mp hp
  refine ⟨b₀ + d₀ * x₀ 1, c₀ + d₀ * x₀ 0, d₀, fun x ↦ ?_⟩
  rw [h x, h x₀]
  ring

/-- A function `p ∈ q1Space2D` is globally constant iff its centered coefficients `(b, c, d)`
vanish. -/
theorem q1Space2D_const_iff_of_centered {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {b c d : ℝ}
    (hp : ∀ x, p x = p x₀ + b * (x 0 - x₀ 0) + c * (x 1 - x₀ 1) +
      d * ((x 0 - x₀ 0) * (x 1 - x₀ 1))) :
    (∃ k : ℝ, ∀ x, p x = k) ↔ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    have hp_eq : ∀ y : EuclideanSpace ℝ (Fin 2), q1Poly2D (p x₀) b c d y = k := fun y ↦ by
      have hy := hk (x₀ + y)
      have hx := hp (x₀ + y)
      simp only [PiLp.add_apply, add_sub_cancel_left] at hx
      simpa [q1Poly2D_apply, hx] using hy
    exact (q1Poly2D_eq_const_iff (p x₀) b c d).mp ⟨k, hp_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨p x₀, fun x ↦ by simp [hp x]⟩

/-- The space `Q_1(ℝ^3)` of trilinear polynomials on `EuclideanSpace ℝ (Fin 3)`. -/
def q1Space3D : Submodule ℝ (EuclideanSpace ℝ (Fin 3) → ℝ) :=
  FiniteElement.coordPolySubmodule (fun _ : Fin 3 ↦ 1)

/-- Definitional unfolding of `q1Space3D`. -/
theorem q1Space3D_def :
    q1Space3D = FiniteElement.coordPolySubmodule (fun _ : Fin 3 ↦ 1) := by rfl

/-- Construct a 3D trilinear polynomial on `EuclideanSpace ℝ (Fin 3)`. -/
def q1Poly3D (a bx by_ bz cxy cxz cyz dxyz : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a + bx * x 0 + by_ * x 1 + bz * x 2 +
    cxy * (x 0 * x 1) + cxz * (x 0 * x 2) + cyz * (x 1 * x 2) +
    dxyz * (x 0 * x 1 * x 2)

/-- Definitional unfolding of `q1Poly3D`. -/
theorem q1Poly3D_def (a bx by_ bz cxy cxz cyz dxyz : ℝ) :
    q1Poly3D a bx by_ bz cxy cxz cyz dxyz = fun x ↦
      a + bx * x 0 + by_ * x 1 + bz * x 2 +
        cxy * (x 0 * x 1) + cxz * (x 0 * x 2) + cyz * (x 1 * x 2) +
        dxyz * (x 0 * x 1 * x 2) := by rfl

/-- Evaluation formula for `q1Poly3D`. -/
@[simp, grind =]
theorem q1Poly3D_apply (a bx by_ bz cxy cxz cyz dxyz : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    q1Poly3D a bx by_ bz cxy cxz cyz dxyz x =
      a + bx * x 0 + by_ * x 1 + bz * x 2 +
        cxy * (x 0 * x 1) + cxz * (x 0 * x 2) + cyz * (x 1 * x 2) +
        dxyz * (x 0 * x 1 * x 2) := by rfl

/-- Every `q1Poly3D` belongs to `q1Space3D`. -/
theorem q1Poly3D_mem_q1Space3D (a bx by_ bz cxy cxz cyz dxyz : ℝ) :
    q1Poly3D a bx by_ bz cxy cxz cyz dxyz ∈ q1Space3D := by
  rw [q1Space3D_def]
  have memMon : ∀ (i₀ i₁ i₂ : ℕ), i₀ ≤ 1 → i₁ ≤ 1 → i₂ ≤ 1 →
      FiniteElement.monomialFun ![i₀, i₁, i₂] ∈
        FiniteElement.coordPolySubmodule (fun _ : Fin 3 ↦ 1) :=
    fun i₀ i₁ i₂ h0 h1 h2 ↦ FiniteElement.monomialFun_mem_coordPolySubmodule fun i ↦ by
      fin_cases i <;> assumption
  have hfun : q1Poly3D a bx by_ bz cxy cxz cyz dxyz =
      a • FiniteElement.monomialFun ![0, 0, 0] +
        bx • FiniteElement.monomialFun ![1, 0, 0] +
        by_ • FiniteElement.monomialFun ![0, 1, 0] +
        bz • FiniteElement.monomialFun ![0, 0, 1] +
        cxy • FiniteElement.monomialFun ![1, 1, 0] +
        cxz • FiniteElement.monomialFun ![1, 0, 1] +
        cyz • FiniteElement.monomialFun ![0, 1, 1] +
        dxyz • FiniteElement.monomialFun ![1, 1, 1] := by
    ext x
    simp [q1Poly3D_apply, FiniteElement.monomialFun_def, Fin.prod_univ_three]
  rw [hfun]
  repeat' first
    | refine Submodule.add_mem _ ?_ ?_
    | exact Submodule.smul_mem _ _ (memMon _ _ _ (by decide) (by decide) (by decide))

/-- Characterization of `q1Space3D`. -/
theorem mem_q1Space3D_iff {p : EuclideanSpace ℝ (Fin 3) → ℝ} :
    p ∈ q1Space3D ↔
      ∃ a bx by_ bz cxy cxz cyz dxyz : ℝ,
        ∀ x, p x = q1Poly3D a bx by_ bz cxy cxz cyz dxyz x := by
  constructor
  · intro hp
    rw [q1Space3D_def, FiniteElement.coordPolySubmodule_def] at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨α, hα, rfl⟩
      have h0 : α 0 = 0 ∨ α 0 = 1 := by have := hα 0; omega
      have h1 : α 1 = 0 ∨ α 1 = 1 := by have := hα 1; omega
      have h2 : α 2 = 0 ∨ α 2 = 1 := by have := hα 2; omega
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · refine ⟨1, 0, 0, 0, 0, 0, 0, 0, fun x ↦ ?_⟩
        simp [FiniteElement.monomialFun_def, Fin.prod_univ_three, h0, h1, h2]
      · refine ⟨0, 0, 0, 1, 0, 0, 0, 0, fun x ↦ ?_⟩
        simp [FiniteElement.monomialFun_def, Fin.prod_univ_three, h0, h1, h2]
      · refine ⟨0, 0, 1, 0, 0, 0, 0, 0, fun x ↦ ?_⟩
        simp [FiniteElement.monomialFun_def, Fin.prod_univ_three, h0, h1, h2]
      · refine ⟨0, 0, 0, 0, 0, 0, 1, 0, fun x ↦ ?_⟩
        simp [FiniteElement.monomialFun_def, Fin.prod_univ_three, h0, h1, h2]
      · refine ⟨0, 1, 0, 0, 0, 0, 0, 0, fun x ↦ ?_⟩
        simp [FiniteElement.monomialFun_def, Fin.prod_univ_three, h0, h1, h2]
      · refine ⟨0, 0, 0, 0, 0, 1, 0, 0, fun x ↦ ?_⟩
        simp [FiniteElement.monomialFun_def, Fin.prod_univ_three, h0, h1, h2]
      · refine ⟨0, 0, 0, 0, 1, 0, 0, 0, fun x ↦ ?_⟩
        simp [FiniteElement.monomialFun_def, Fin.prod_univ_three, h0, h1, h2]
      · refine ⟨0, 0, 0, 0, 0, 0, 0, 1, fun x ↦ ?_⟩
        simp [FiniteElement.monomialFun_def, Fin.prod_univ_three, h0, h1, h2]
    · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, fun _ ↦ by simp⟩
    · rintro f g _ _ ⟨a1, bx1, by1, bz1, cxy1, cxz1, cyz1, d1, hf⟩
        ⟨a2, bx2, by2, bz2, cxy2, cxz2, cyz2, d2, hg⟩
      refine ⟨a1 + a2, bx1 + bx2, by1 + by2, bz1 + bz2, cxy1 + cxy2, cxz1 + cxz2,
        cyz1 + cyz2, d1 + d2, fun x ↦ ?_⟩
      simp only [Pi.add_apply, hf x, hg x, q1Poly3D_apply]
      ring
    · rintro r f _ ⟨a, bx, by_, bz, cxy, cxz, cyz, dxyz, hf⟩
      refine ⟨r * a, r * bx, r * by_, r * bz, r * cxy, r * cxz, r * cyz, r * dxyz, fun x ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hf x, q1Poly3D_apply]
      ring
  · rintro ⟨a, bx, by_, bz, cxy, cxz, cyz, dxyz, hp⟩
    have hfun : p = q1Poly3D a bx by_ bz cxy cxz cyz dxyz := funext hp
    rw [hfun]
    exact q1Poly3D_mem_q1Space3D a bx by_ bz cxy cxz cyz dxyz

/-- Constant functions belong to `q1Space3D`. -/
theorem const_mem_q1Space3D (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) ∈ q1Space3D :=
  mem_q1Space3D_iff.mpr ⟨c, 0, 0, 0, 0, 0, 0, 0, fun _ ↦ by simp⟩

/-- Centered expansion of `p ∈ q1Space3D` around `x₀ : EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_coeff_of_mem_q1Space3D_centered {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : p ∈ q1Space3D) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ bx by_ bz cxy cxz cyz dxyz : ℝ,
      ∀ x, p x = p x₀ +
        bx * (x 0 - x₀ 0) + by_ * (x 1 - x₀ 1) + bz * (x 2 - x₀ 2) +
        cxy * ((x 0 - x₀ 0) * (x 1 - x₀ 1)) +
        cxz * ((x 0 - x₀ 0) * (x 2 - x₀ 2)) +
        cyz * ((x 1 - x₀ 1) * (x 2 - x₀ 2)) +
        dxyz * ((x 0 - x₀ 0) * (x 1 - x₀ 1) * (x 2 - x₀ 2)) := by
  obtain ⟨a, bx0, by0, bz0, cxy0, cxz0, cyz0, d0, h⟩ := mem_q1Space3D_iff.mp hp
  refine ⟨bx0 + cxy0 * x₀ 1 + cxz0 * x₀ 2 + d0 * (x₀ 1 * x₀ 2),
    by0 + cxy0 * x₀ 0 + cyz0 * x₀ 2 + d0 * (x₀ 0 * x₀ 2),
    bz0 + cxz0 * x₀ 0 + cyz0 * x₀ 1 + d0 * (x₀ 0 * x₀ 1),
    cxy0 + d0 * x₀ 2, cxz0 + d0 * x₀ 1, cyz0 + d0 * x₀ 0, d0, fun x ↦ ?_⟩
  rw [h x, h x₀]
  simp only [q1Poly3D_apply]
  ring

end PolynomialSpaces

/-! ### 2. Stencil Extrema (`S_i` and `S_i ∪ {i}`) -/

section StencilExtrema

variable {ι : Type*}

/-- Minimum value `p_i^{min} = min_{j ∈ S_i} u_j` over surrounding nodes `S`. -/
def patchMin (S : Finset ι) (hS : S.Nonempty) (u : ι → ℝ) : ℝ :=
  S.inf' hS u

/-- Definitional unfolding of `patchMin`. -/
theorem patchMin_def (S : Finset ι) (hS : S.Nonempty) (u : ι → ℝ) :
    patchMin S hS u = S.inf' hS u := by rfl

/-- Maximum value `p_i^{max} = max_{j ∈ S_i} u_j` over surrounding nodes `S`. -/
def patchMax (S : Finset ι) (hS : S.Nonempty) (u : ι → ℝ) : ℝ :=
  S.sup' hS u

/-- Definitional unfolding of `patchMax`. -/
theorem patchMax_def (S : Finset ι) (hS : S.Nonempty) (u : ι → ℝ) :
    patchMax S hS u = S.sup' hS u := by rfl

theorem patchMin_le_apply {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ) {j : ι} (hj : j ∈ S) :
    patchMin S hS u ≤ u j := by
  rw [patchMin_def]
  exact Finset.inf'_le u hj

theorem apply_le_patchMax {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ) {j : ι} (hj : j ∈ S) :
    u j ≤ patchMax S hS u := by
  rw [patchMax_def]
  exact Finset.le_sup' u hj

theorem le_patchMin_iff {S : Finset ι} (hS : S.Nonempty) {u : ι → ℝ} {c : ℝ} :
    c ≤ patchMin S hS u ↔ ∀ j ∈ S, c ≤ u j := by
  rw [patchMin_def]
  exact Finset.le_inf'_iff hS u

theorem patchMax_le_iff {S : Finset ι} (hS : S.Nonempty) {u : ι → ℝ} {c : ℝ} :
    patchMax S hS u ≤ c ↔ ∀ j ∈ S, u j ≤ c := by
  rw [patchMax_def]
  exact Finset.sup'_le_iff hS u

theorem patchMin_lt_iff {S : Finset ι} (hS : S.Nonempty) {u : ι → ℝ} {c : ℝ} :
    patchMin S hS u < c ↔ ∃ j ∈ S, u j < c := by
  rw [patchMin_def]
  exact Finset.inf'_lt_iff hS

theorem lt_patchMax_iff {S : Finset ι} (hS : S.Nonempty) {u : ι → ℝ} {c : ℝ} :
    c < patchMax S hS u ↔ ∃ j ∈ S, c < u j := by
  rw [patchMax_def]
  exact Finset.lt_sup'_iff hS

theorem exists_mem_eq_patchMin {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ) :
    ∃ j ∈ S, u j = patchMin S hS u := by
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hS u
  exact ⟨j, hj, by rw [patchMin_def, hjeq]⟩

theorem exists_mem_eq_patchMax {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ) :
    ∃ j ∈ S, u j = patchMax S hS u := by
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hS u
  exact ⟨j, hj, by rw [patchMax_def, hjeq]⟩

theorem patchMin_le_patchMax {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ) :
    patchMin S hS u ≤ patchMax S hS u := by
  have ⟨j, hj⟩ := hS
  exact (patchMin_le_apply hS u hj).trans (apply_le_patchMax hS u hj)

@[simp]
theorem patchMin_sub_const {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ) (c : ℝ) :
    patchMin S hS (fun j ↦ u j - c) = patchMin S hS u - c := by
  apply le_antisymm
  · obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_patchMin hS u
    exact (patchMin_le_apply hS (fun k ↦ u k - c) hj).trans (by rw [hjeq])
  · rw [le_patchMin_iff]
    intro j hj
    exact sub_le_sub_right (patchMin_le_apply hS u hj) c

@[simp]
theorem patchMax_sub_const {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ) (c : ℝ) :
    patchMax S hS (fun j ↦ u j - c) = patchMax S hS u - c := by
  apply le_antisymm
  · rw [patchMax_le_iff]
    intro j hj
    exact sub_le_sub_right (apply_le_patchMax hS u hj) c
  · obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_patchMax hS u
    exact (by rw [hjeq] : patchMax S hS u - c ≤ u j - c).trans
      (apply_le_patchMax hS (fun k ↦ u k - c) hj)

@[simp]
theorem patchMin_neg {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ) :
    patchMin S hS (fun j ↦ -u j) = -patchMax S hS u := by
  apply le_antisymm
  · obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_patchMax hS u
    exact (patchMin_le_apply hS (fun k ↦ -u k) hj).trans (by rw [hjeq])
  · rw [le_patchMin_iff]
    intro j hj
    exact neg_le_neg (apply_le_patchMax hS u hj)

@[simp]
theorem patchMax_neg {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ) :
    patchMax S hS (fun j ↦ -u j) = -patchMin S hS u := by
  apply le_antisymm
  · rw [patchMax_le_iff]
    intro j hj
    exact neg_le_neg (patchMin_le_apply hS u hj)
  · obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_patchMin hS u
    exact (by rw [hjeq] : -patchMin S hS u ≤ -u j).trans
      (apply_le_patchMax hS (fun k ↦ -u k) hj)

theorem patchMin_smul_of_nonneg {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    patchMin S hS (fun j ↦ c * u j) = c * patchMin S hS u := by
  apply le_antisymm
  · obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_patchMin hS u
    exact (patchMin_le_apply hS (fun k ↦ c * u k) hj).trans (by rw [hjeq])
  · rw [le_patchMin_iff]
    intro j hj
    exact mul_le_mul_of_nonneg_left (patchMin_le_apply hS u hj) hc

theorem patchMax_smul_of_nonneg {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    patchMax S hS (fun j ↦ c * u j) = c * patchMax S hS u := by
  apply le_antisymm
  · rw [patchMax_le_iff]
    intro j hj
    exact mul_le_mul_of_nonneg_left (apply_le_patchMax hS u hj) hc
  · obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_patchMax hS u
    exact (by rw [hjeq] : c * patchMax S hS u ≤ c * u j).trans
      (apply_le_patchMax hS (fun k ↦ c * u k) hj)

/-- Minimum value `u_i^{min} = min_{j ∈ S_i ∪ {i}} u_j` over the closed patch `insert i S`. -/
def closedPatchMin [DecidableEq ι] (S : Finset ι) (i : ι) (u : ι → ℝ) : ℝ :=
  (insert i S).inf' (Finset.insert_nonempty i S) u

/-- Definitional unfolding of `closedPatchMin`. -/
theorem closedPatchMin_def [DecidableEq ι] (S : Finset ι) (i : ι) (u : ι → ℝ) :
    closedPatchMin S i u = (insert i S).inf' (Finset.insert_nonempty i S) u := by rfl

/-- Maximum value `u_i^{max} = max_{j ∈ S_i ∪ {i}} u_j` over the closed patch `insert i S`. -/
def closedPatchMax [DecidableEq ι] (S : Finset ι) (i : ι) (u : ι → ℝ) : ℝ :=
  (insert i S).sup' (Finset.insert_nonempty i S) u

/-- Definitional unfolding of `closedPatchMax`. -/
theorem closedPatchMax_def [DecidableEq ι] (S : Finset ι) (i : ι) (u : ι → ℝ) :
    closedPatchMax S i u = (insert i S).sup' (Finset.insert_nonempty i S) u := by rfl

theorem closedPatchMin_le_self [DecidableEq ι] (S : Finset ι) (i : ι) (u : ι → ℝ) :
    closedPatchMin S i u ≤ u i := by
  rw [closedPatchMin_def]
  exact Finset.inf'_le u (Finset.mem_insert_self i S)

theorem closedPatchMin_le_of_mem [DecidableEq ι] {S : Finset ι} (i : ι) (u : ι → ℝ)
    {j : ι} (hj : j ∈ S) :
    closedPatchMin S i u ≤ u j := by
  rw [closedPatchMin_def]
  exact Finset.inf'_le u (Finset.mem_insert_of_mem hj)

theorem self_le_closedPatchMax [DecidableEq ι] (S : Finset ι) (i : ι) (u : ι → ℝ) :
    u i ≤ closedPatchMax S i u := by
  rw [closedPatchMax_def]
  exact Finset.le_sup' u (Finset.mem_insert_self i S)

theorem le_closedPatchMax_of_mem [DecidableEq ι] {S : Finset ι} (i : ι) (u : ι → ℝ)
    {j : ι} (hj : j ∈ S) :
    u j ≤ closedPatchMax S i u := by
  rw [closedPatchMax_def]
  exact Finset.le_sup' u (Finset.mem_insert_of_mem hj)

theorem le_closedPatchMin_iff [DecidableEq ι] (S : Finset ι) (i : ι) {u : ι → ℝ} {c : ℝ} :
    c ≤ closedPatchMin S i u ↔ c ≤ u i ∧ ∀ j ∈ S, c ≤ u j := by
  rw [closedPatchMin_def, Finset.le_inf'_iff]
  simp [Finset.mem_insert]

theorem closedPatchMax_le_iff [DecidableEq ι] (S : Finset ι) (i : ι) {u : ι → ℝ} {c : ℝ} :
    closedPatchMax S i u ≤ c ↔ u i ≤ c ∧ ∀ j ∈ S, u j ≤ c := by
  rw [closedPatchMax_def, Finset.sup'_le_iff]
  simp [Finset.mem_insert]

@[simp]
theorem closedPatchMin_neg [DecidableEq ι] (S : Finset ι) (i : ι) (u : ι → ℝ) :
    closedPatchMin S i (fun j ↦ -u j) = -closedPatchMax S i u := by
  apply le_antisymm
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty i S) u
    rw [closedPatchMin_def, closedPatchMax_def]
    exact (Finset.inf'_le (fun k ↦ -u k) hj).trans (by rw [hjeq])
  · rw [le_closedPatchMin_iff]
    exact ⟨neg_le_neg (self_le_closedPatchMax S i u),
      fun j hj ↦ neg_le_neg (le_closedPatchMax_of_mem i u hj)⟩

@[simp]
theorem closedPatchMax_neg [DecidableEq ι] (S : Finset ι) (i : ι) (u : ι → ℝ) :
    closedPatchMax S i (fun j ↦ -u j) = -closedPatchMin S i u := by
  apply le_antisymm
  · rw [closedPatchMax_le_iff]
    exact ⟨neg_le_neg (closedPatchMin_le_self S i u),
      fun j hj ↦ neg_le_neg (closedPatchMin_le_of_mem i u hj)⟩
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' (Finset.insert_nonempty i S) u
    rw [closedPatchMax_def, closedPatchMin_def]
    exact (by rw [hjeq] : -(insert i S).inf' (Finset.insert_nonempty i S) u ≤ -u j).trans
      (Finset.le_sup' (fun k ↦ -u k) hj)

theorem closedPatchMin_eq_min_patchMin [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty)
    (i : ι) (u : ι → ℝ) :
    closedPatchMin S i u = min (u i) (patchMin S hS u) := by
  apply le_antisymm
  · exact le_min (closedPatchMin_le_self S i u)
      ((le_patchMin_iff hS).mpr fun j hj ↦ closedPatchMin_le_of_mem i u hj)
  · rw [le_closedPatchMin_iff]
    exact ⟨min_le_left _ _, fun j hj ↦ (min_le_right _ _).trans (patchMin_le_apply hS u hj)⟩

theorem closedPatchMax_eq_max_patchMax [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty)
    (i : ι) (u : ι → ℝ) :
    closedPatchMax S i u = max (u i) (patchMax S hS u) := by
  apply le_antisymm
  · rw [closedPatchMax_le_iff]
    exact ⟨le_max_left _ _, fun j hj ↦ (apply_le_patchMax hS u hj).trans (le_max_right _ _)⟩
  · exact max_le (self_le_closedPatchMax S i u)
      ((patchMax_le_iff hS).mpr fun j hj ↦ le_closedPatchMax_of_mem i u hj)

theorem closedPatchMin_eq_patchMin_of_le [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty)
    (i : ι) {u : ι → ℝ} (h : patchMin S hS u ≤ u i) :
    closedPatchMin S i u = patchMin S hS u := by
  rw [closedPatchMin_eq_min_patchMin hS, min_eq_right h]

theorem closedPatchMax_eq_patchMax_of_le [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty)
    (i : ι) {u : ι → ℝ} (h : u i ≤ patchMax S hS u) :
    closedPatchMax S i u = patchMax S hS u := by
  rw [closedPatchMax_eq_max_patchMax hS, max_eq_right h]

end StencilExtrema

/-! ### 3. Quadratic Lifting Maps, BMP, and Bilinear Convexity -/

section LiftingAndBMP

/-- Quadratic lifting map `(x - x₀, y - y₀, (x - x₀)(y - y₀))` from `ℝ²` into `ℝ³`. -/
def liftBilinear2D (x₀ x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 - x₀ 0, x 1 - x₀ 1, (x 0 - x₀ 0) * (x 1 - x₀ 1)]

/-- Definitional unfolding of `liftBilinear2D`. -/
theorem liftBilinear2D_def (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    liftBilinear2D x₀ x =
      WithLp.toLp 2 ![x 0 - x₀ 0, x 1 - x₀ 1, (x 0 - x₀ 0) * (x 1 - x₀ 1)] := by rfl

@[simp, grind =]
theorem liftBilinear2D_apply_zero (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    liftBilinear2D x₀ x 0 = x 0 - x₀ 0 := by rfl

@[simp, grind =]
theorem liftBilinear2D_apply_one (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    liftBilinear2D x₀ x 1 = x 1 - x₀ 1 := by rfl

@[simp, grind =]
theorem liftBilinear2D_apply_two (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    liftBilinear2D x₀ x 2 = (x 0 - x₀ 0) * (x 1 - x₀ 1) := by rfl

@[simp]
theorem liftBilinear2D_self (x₀ : EuclideanSpace ℝ (Fin 2)) :
    liftBilinear2D x₀ x₀ = 0 := by
  ext i
  fin_cases i <;> simp

/-- Inner product with `liftBilinear2D x₀ x` evaluates `v₀ Δx + v₁ Δy + v₂ Δx Δy`. -/
theorem inner_liftBilinear2D_eq (v : EuclideanSpace ℝ (Fin 3))
    (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, liftBilinear2D x₀ x⟫_ℝ =
      v 0 * (x 0 - x₀ 0) + v 1 * (x 1 - x₀ 1) +
        v 2 * ((x 0 - x₀ 0) * (x 1 - x₀ 1)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, liftBilinear2D_apply_zero,
    liftBilinear2D_apply_one, liftBilinear2D_apply_two]
  ring

/-- Cubic lifting map `(Δx, Δy, Δz, ΔxΔy, ΔxΔz, ΔyΔz, ΔxΔyΔz)` from `ℝ³` into `ℝ⁷`. -/
def liftTrilinear3D (x₀ x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 7) :=
  let dx := x 0 - x₀ 0
  let dy := x 1 - x₀ 1
  let dz := x 2 - x₀ 2
  WithLp.toLp 2 ![dx, dy, dz, dx * dy, dx * dz, dy * dz, dx * dy * dz]

/-- Definitional unfolding of `liftTrilinear3D`. -/
theorem liftTrilinear3D_def (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    liftTrilinear3D x₀ x =
      WithLp.toLp 2
        ![x 0 - x₀ 0, x 1 - x₀ 1, x 2 - x₀ 2,
          (x 0 - x₀ 0) * (x 1 - x₀ 1), (x 0 - x₀ 0) * (x 2 - x₀ 2),
          (x 1 - x₀ 1) * (x 2 - x₀ 2),
          (x 0 - x₀ 0) * (x 1 - x₀ 1) * (x 2 - x₀ 2)] := by rfl

@[simp, grind =]
theorem liftTrilinear3D_apply_zero (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    liftTrilinear3D x₀ x 0 = x 0 - x₀ 0 := by rfl

@[simp, grind =]
theorem liftTrilinear3D_apply_one (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    liftTrilinear3D x₀ x 1 = x 1 - x₀ 1 := by rfl

@[simp, grind =]
theorem liftTrilinear3D_apply_two (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    liftTrilinear3D x₀ x 2 = x 2 - x₀ 2 := by rfl

@[simp, grind =]
theorem liftTrilinear3D_apply_three (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    liftTrilinear3D x₀ x 3 = (x 0 - x₀ 0) * (x 1 - x₀ 1) := by rfl

@[simp, grind =]
theorem liftTrilinear3D_apply_four (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    liftTrilinear3D x₀ x 4 = (x 0 - x₀ 0) * (x 2 - x₀ 2) := by rfl

@[simp, grind =]
theorem liftTrilinear3D_apply_five (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    liftTrilinear3D x₀ x 5 = (x 1 - x₀ 1) * (x 2 - x₀ 2) := by rfl

@[simp, grind =]
theorem liftTrilinear3D_apply_six (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    liftTrilinear3D x₀ x 6 = (x 0 - x₀ 0) * (x 1 - x₀ 1) * (x 2 - x₀ 2) := by rfl

section PatchPredicates

variable {ι : Type*}

/-- Weak bilinear maximum principle on a patch `(S, x, x₀)`: `p_i^{min} ≤ p_i ≤ p_i^{max}` over `S`
for every `p ∈ Q_1(ℝ^2)`. -/
def SatisfiesWeakBMP (S : Finset ι) (hS : S.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ p ∈ q1Space2D,
    patchMin S hS (fun j ↦ p (x j)) ≤ p x₀ ∧ p x₀ ≤ patchMax S hS (fun j ↦ p (x j))

/-- Definitional unfolding of `SatisfiesWeakBMP`. -/
theorem satisfiesWeakBMP_def (S : Finset ι) (hS : S.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesWeakBMP S hS x x₀ ↔
      ∀ p ∈ q1Space2D,
        patchMin S hS (fun j ↦ p (x j)) ≤ p x₀ ∧ p x₀ ≤ patchMax S hS (fun j ↦ p (x j)) := by
  rfl

/-- Strict bilinear maximum principle (`Def:BilMax`): weak BMP holds and equality in either bound
occurs if and only if `p` is globally constant. -/
def SatisfiesStrictBMP (S : Finset ι) (hS : S.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  SatisfiesWeakBMP S hS x x₀ ∧
    ∀ p ∈ q1Space2D,
      (p x₀ = patchMin S hS (fun j ↦ p (x j)) ↔ ∃ c : ℝ, ∀ z, p z = c) ∧
        (p x₀ = patchMax S hS (fun j ↦ p (x j)) ↔ ∃ c : ℝ, ∀ z, p z = c)

/-- Definitional unfolding of `SatisfiesStrictBMP`. -/
theorem satisfiesStrictBMP_def (S : Finset ι) (hS : S.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesStrictBMP S hS x x₀ ↔
      SatisfiesWeakBMP S hS x x₀ ∧
        ∀ p ∈ q1Space2D,
          (p x₀ = patchMin S hS (fun j ↦ p (x j)) ↔ ∃ c : ℝ, ∀ z, p z = c) ∧
            (p x₀ = patchMax S hS (fun j ↦ p (x j)) ↔ ∃ c : ℝ, ∀ z, p z = c) := by
  rfl

/-- Zero-normalized weak bilinear maximum principle (`eq:BMP2`): every `p ∈ Q_1(ℝ^2)` vanishing at
`x₀` satisfies `p_i^{min} ≤ 0 ≤ p_i^{max}` over `S`. -/
def SatisfiesZeroBMP (S : Finset ι) (hS : S.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ p ∈ q1Space2D, p x₀ = 0 →
    patchMin S hS (fun j ↦ p (x j)) ≤ 0 ∧ 0 ≤ patchMax S hS (fun j ↦ p (x j))

/-- Definitional unfolding of `SatisfiesZeroBMP`. -/
theorem satisfiesZeroBMP_def (S : Finset ι) (hS : S.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesZeroBMP S hS x x₀ ↔
      ∀ p ∈ q1Space2D, p x₀ = 0 →
        patchMin S hS (fun j ↦ p (x j)) ≤ 0 ∧ 0 ≤ patchMax S hS (fun j ↦ p (x j)) := by
  rfl

/-- Parameter bound `p_i - p_i^{min} ≤ μ (p_i^{max} - p_i)` over the closed patch `S ∪ {x₀}` for
all `p ∈ Q_1(ℝ^2)` (`eq:conditionQ_1`). -/
def SatisfiesBilinearMuBound (S : Finset ι) (hS : S.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) (μ : ℝ) : Prop :=
  ∀ p ∈ q1Space2D,
    p x₀ - min (p x₀) (patchMin S hS fun j ↦ p (x j)) ≤
      μ * (max (p x₀) (patchMax S hS fun j ↦ p (x j)) - p x₀)

/-- Definitional unfolding of `SatisfiesBilinearMuBound`. -/
theorem satisfiesBilinearMuBound_def (S : Finset ι) (hS : S.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) (μ : ℝ) :
    SatisfiesBilinearMuBound S hS x x₀ μ ↔
      ∀ p ∈ q1Space2D,
        p x₀ - min (p x₀) (patchMin S hS fun j ↦ p (x j)) ≤
          μ * (max (p x₀) (patchMax S hS fun j ↦ p (x j)) - p x₀) := by
  rfl

/-- Equivalence between `SatisfiesBilinearMuBound` and `closedPatchMin`/`closedPatchMax`. -/
theorem satisfiesBilinearMuBound_iff_closedPatch [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty)
    (i : ι) {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx : x i = x₀) (μ : ℝ) :
    SatisfiesBilinearMuBound S hS x x₀ μ ↔
      ∀ p ∈ q1Space2D,
        p x₀ - closedPatchMin S i (fun j ↦ p (x j)) ≤
          μ * (closedPatchMax S i (fun j ↦ p (x j)) - p x₀) := by
  simp [satisfiesBilinearMuBound_def, closedPatchMin_eq_min_patchMin hS,
    closedPatchMax_eq_max_patchMax hS, hx]

/-- A patch `(S, x, x₀)` is **bilinearly convex** (`Def:BilConv`) if the origin of `ℝ³` lies in
the convex hull of the lifted neighbor nodes `liftBilinear2D x₀ (x j)`. -/
def IsBilinearlyConvex (S : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin 3)) ∈
    convexHull ℝ ((fun j ↦ liftBilinear2D x₀ (x j)) '' (S : Set ι))

/-- Definitional unfolding of `IsBilinearlyConvex`. -/
theorem isBilinearlyConvex_def (S : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsBilinearlyConvex S x x₀ ↔
      (0 : EuclideanSpace ℝ (Fin 3)) ∈
        convexHull ℝ ((fun j ↦ liftBilinear2D x₀ (x j)) '' (S : Set ι)) := by
  rfl

/-- Convex-combination characterization of `IsBilinearlyConvex`. -/
theorem isBilinearlyConvex_iff_exists_weights (S : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsBilinearlyConvex S x x₀ ↔
      ∃ α : ι → ℝ, (∀ j ∈ S, 0 ≤ α j) ∧ ∑ j ∈ S, α j = 1 ∧
        ∑ j ∈ S, α j • liftBilinear2D x₀ (x j) = 0 := by
  classical
  rw [isBilinearlyConvex_def]
  let g : ι → EuclideanSpace ℝ (Fin 3) := fun j ↦ liftBilinear2D x₀ (x j)
  have himg : (g '' (S : Set ι)) = ↑(S.image g) := by simp
  rw [himg, Finset.convexHull_eq]
  have hmaps : ∀ j ∈ S, g j ∈ S.image g := fun j hj ↦ Finset.mem_image_of_mem g hj
  constructor
  · rintro ⟨w, hw0, hw1, hsum⟩
    let fiberSum : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦
      ∑ j ∈ S with g j = p, (1 : ℝ)
    let α : ι → ℝ := fun j ↦
      if g j ∈ S.image g then w (g j) / fiberSum (g j) else 0
    have hfiber_pos : ∀ p ∈ S.image g, 0 < fiberSum p := by
      intro p hp
      obtain ⟨j, hjS, hjp⟩ := Finset.mem_image.mp hp
      have hjmem : j ∈ S.filter (fun k ↦ g k = p) := Finset.mem_filter.mpr ⟨hjS, hjp⟩
      have hcard : 0 < (S.filter (fun k ↦ g k = p)).card := Finset.card_pos.mpr ⟨j, hjmem⟩
      simpa [fiberSum] using Nat.cast_pos (α := ℝ).mpr hcard
    have hα_simp : ∀ j ∈ S, α j = w (g j) / fiberSum (g j) := fun j hj ↦ by
      dsimp [α]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hmaps j hj) hnot
    refine ⟨α, fun j hj ↦ ?_, ?_, ?_⟩
    · rw [hα_simp j hj]
      exact div_nonneg (hw0 _ (hmaps j hj)) (hfiber_pos _ (hmaps j hj)).le
    · calc ∑ j ∈ S, α j
          = ∑ p ∈ S.image g, ∑ j ∈ S with g j = p, α j :=
              (Finset.sum_fiberwise_of_maps_to hmaps α).symm
        _ = ∑ p ∈ S.image g, w p := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hne : fiberSum p ≠ 0 := (hfiber_pos p hp).ne'
              calc ∑ j ∈ S with g j = p, α j
                  = ∑ j ∈ S with g j = p, w p / fiberSum p := by
                      refine Finset.sum_congr rfl fun j hj ↦ ?_
                      obtain ⟨hjS, hjp⟩ := Finset.mem_filter.mp hj
                      rw [hα_simp j hjS, hjp]
                _ = fiberSum p * (w p / fiberSum p) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                      simp [fiberSum]
                _ = w p := by field_simp
        _ = 1 := hw1
    · calc ∑ j ∈ S, α j • g j
          = ∑ p ∈ S.image g, ∑ j ∈ S with g j = p, α j • g j :=
              (Finset.sum_fiberwise_of_maps_to hmaps (fun j ↦ α j • g j)).symm
        _ = ∑ p ∈ S.image g, w p • p := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hne : fiberSum p ≠ 0 := (hfiber_pos p hp).ne'
              calc ∑ j ∈ S with g j = p, α j • g j
                  = ∑ j ∈ S with g j = p, (w p / fiberSum p) • p := by
                      refine Finset.sum_congr rfl fun j hj ↦ ?_
                      obtain ⟨hjS, hjp⟩ := Finset.mem_filter.mp hj
                      rw [hα_simp j hjS, hjp]
                _ = (∑ j ∈ S with g j = p, (w p / fiberSum p)) • p := by
                      rw [← Finset.sum_smul]
                _ = (fiberSum p * (w p / fiberSum p)) • p := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                      simp [fiberSum]
                _ = w p • p := by congr 1; field_simp
        _ = 0 := by
              simpa [Finset.centerMass, hw1] using hsum
  · rintro ⟨α, hα0, hα1, hαsum⟩
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦
      ∑ j ∈ S with g j = p, α j
    have hwsum1 : ∑ p ∈ S.image g, w p = 1 := by
      calc ∑ p ∈ S.image g, w p
          = ∑ p ∈ S.image g, ∑ j ∈ S with g j = p, α j := rfl
        _ = ∑ j ∈ S, α j := Finset.sum_fiberwise_of_maps_to hmaps α
        _ = 1 := hα1
    refine ⟨w, fun p _ ↦ Finset.sum_nonneg fun j hj ↦ hα0 j (Finset.mem_filter.mp hj).1,
      hwsum1, ?_⟩
    rw [Finset.centerMass, hwsum1, inv_one, one_smul]
    calc ∑ p ∈ S.image g, w p • p
        = ∑ p ∈ S.image g, ∑ j ∈ S with g j = p, α j • g j := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            dsimp [w]
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ j ∈ S, α j • g j :=
            Finset.sum_fiberwise_of_maps_to hmaps (fun j ↦ α j • g j)
      _ = 0 := hαsum

/-- A patch `(S, x, x₀)` is **strictly bilinearly convex** (`Def:BilConv`) if there exist
strictly positive weights `α_j > 0` (`j ∈ S`) summing to `1` representing `0` in `ℝ³`. -/
def IsStrictlyBilinearlyConvex (S : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ α : ι → ℝ, (∀ j ∈ S, 0 < α j) ∧ ∑ j ∈ S, α j = 1 ∧
    ∑ j ∈ S, α j • liftBilinear2D x₀ (x j) = 0

/-- Definitional unfolding of `IsStrictlyBilinearlyConvex`. -/
theorem isStrictlyBilinearlyConvex_def (S : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsStrictlyBilinearlyConvex S x x₀ ↔
      ∃ α : ι → ℝ, (∀ j ∈ S, 0 < α j) ∧ ∑ j ∈ S, α j = 1 ∧
        ∑ j ∈ S, α j • liftBilinear2D x₀ (x j) = 0 := by
  rfl

/-- Strict bilinear convexity implies bilinear convexity. -/
theorem IsStrictlyBilinearlyConvex.isBilinearlyConvex {S : Finset ι}
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (h : IsStrictlyBilinearlyConvex S x x₀) :
    IsBilinearlyConvex S x x₀ := by
  rw [isBilinearlyConvex_iff_exists_weights]
  obtain ⟨α, hpos, h1, h0⟩ := h
  exact ⟨α, fun j hj ↦ (hpos j hj).le, h1, h0⟩

/-- Full-rank condition on the lifted patch: `span {liftBilinear2D x₀ (x j) | j ∈ S} = ℝ³`
(equivalently, no non-constant bilinear function in `Q_1(ℝ^2)` is constant on `S ∪ {x₀}`). -/
def IsQ1Spanning (S : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Submodule.span ℝ ((fun j ↦ liftBilinear2D x₀ (x j)) '' (S : Set ι)) = ⊤

/-- Definitional unfolding of `IsQ1Spanning`. -/
theorem isQ1Spanning_def (S : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsQ1Spanning S x x₀ ↔
      Submodule.span ℝ ((fun j ↦ liftBilinear2D x₀ (x j)) '' (S : Set ι)) = ⊤ := by
  rfl

/-- `IsQ1Spanning` holds iff any `p ∈ Q_1(ℝ^2)` constant on `S ∪ {x₀}` is globally constant. -/
theorem isQ1Spanning_iff_forall_q1 {S : Finset ι}
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)} :
    IsQ1Spanning S x x₀ ↔
      ∀ p ∈ q1Space2D, (∀ j ∈ S, p (x j) = p x₀) → ∃ c : ℝ, ∀ z, p z = c := by
  rw [isQ1Spanning_def]
  constructor
  · intro hspan p hp hconst
    obtain ⟨b, c, d, hcent⟩ := exists_coeff_of_mem_q1Space2D_centered hp x₀
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![b, c, d]
    have hv_orth : ∀ w ∈ Submodule.span ℝ ((fun j ↦ liftBilinear2D x₀ (x j)) '' (S : Set ι)),
        ⟪v, w⟫_ℝ = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, hj, rfl⟩
        rw [inner_liftBilinear2D_eq]
        have h1 : p (x j) - p x₀ = 0 := sub_eq_zero.mpr (hconst j hj)
        have h2 := hcent (x j)
        have hv0 : v 0 = b := rfl
        have hv1 : v 1 = c := rfl
        have hv2 : v 2 = d := rfl
        rw [hv0, hv1, hv2]
        linarith
      · simp
      · intro u₁ u₂ _ _ hu₁ hu₂
        rw [inner_add_right, hu₁, hu₂, add_zero]
      · intro r u _ hu
        rw [inner_smul_right, hu, mul_zero]
    have hv_zero : v = 0 := by
      have hv_mem : v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := Submodule.mem_top
      rw [← hspan] at hv_mem
      have hself := hv_orth v hv_mem
      exact inner_self_eq_zero.mp hself
    have hbcd : b = 0 ∧ c = 0 ∧ d = 0 :=
      ⟨congrFun (congrArg WithLp.ofLp hv_zero) 0,
       congrFun (congrArg WithLp.ofLp hv_zero) 1,
       congrFun (congrArg WithLp.ofLp hv_zero) 2⟩
    exact (q1Space2D_const_iff_of_centered hcent).mpr hbcd
  · intro hq1
    by_contra hne
    let K := Submodule.span ℝ ((fun j ↦ liftBilinear2D x₀ (x j)) '' (S : Set ι))
    have hKbot : Kᗮ ≠ ⊥ := fun hbot ↦ hne (Submodule.orthogonal_eq_bot_iff.mp hbot)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKbot
    have hv_orth : ∀ w ∈ K, ⟪v, w⟫_ℝ = 0 := fun w hw ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal K v).mp hv_mem w hw
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      v 0 * (z 0 - x₀ 0) + v 1 * (z 1 - x₀ 1) + v 2 * ((z 0 - x₀ 0) * (z 1 - x₀ 1))
    have hp_mem : p ∈ q1Space2D := by
      rw [mem_q1Space2D_iff]
      refine ⟨-v 0 * x₀ 0 - v 1 * x₀ 1 + v 2 * (x₀ 0 * x₀ 1),
        v 0 - v 2 * x₀ 1, v 1 - v 2 * x₀ 0, v 2, fun z ↦ ?_⟩
      dsimp [p]
      ring
    have hp_zero : ∀ j ∈ S, p (x j) = p x₀ := fun j hj ↦ by
      have hx₀ : p x₀ = 0 := by simp [p]
      rw [hx₀]
      have hmem : liftBilinear2D x₀ (x j) ∈ K :=
        Submodule.subset_span ⟨j, hj, rfl⟩
      have horth := hv_orth (liftBilinear2D x₀ (x j)) hmem
      rw [inner_liftBilinear2D_eq] at horth
      simpa [p] using horth
    obtain ⟨c, hc⟩ := hq1 p hp_mem hp_zero
    have hcent : ∀ z, p z = p x₀ + v 0 * (z 0 - x₀ 0) + v 1 * (z 1 - x₀ 1) +
        v 2 * ((z 0 - x₀ 0) * (z 1 - x₀ 1)) := fun z ↦ by
      dsimp [p]
      ring
    obtain ⟨hv0, hv1, hv2⟩ := (q1Space2D_const_iff_of_centered hcent).mp ⟨c, hc⟩
    apply hv_ne
    ext i
    fin_cases i <;> simp [hv0, hv1, hv2]

end PatchPredicates

end LiftingAndBMP

/-! ### 4. Mapping Classes (`Aff(K̂)` and `Bi(K̂)`) and Linear Eccentricity -/

section MappingClassesAndEccentricity

/-- The standard reference square `K̂ = [-1, 1]^2` inside `EuclideanSpace ℝ (Fin 2)`. -/
def refSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | ξ 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ ξ 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `refSquare`. -/
theorem refSquare_def :
    refSquare = {ξ : EuclideanSpace ℝ (Fin 2) |
      ξ 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ ξ 1 ∈ Set.Icc (-1 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_refSquare_iff {ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ refSquare ↔ ξ 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ ξ 1 ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Non-degenerate affine quadrilateral map `F ∈ Aff(K̂)` (`eq:Aff_map_class`). -/
@[ext]
structure AffineQuadMap where
  /-- Constant x-shift `c₁`. -/
  c₁ : ℝ
  /-- Constant y-shift `c₂`. -/
  c₂ : ℝ
  /-- Coefficient `a₁` of `ξ` in `x(ξ, η)`. -/
  a₁ : ℝ
  /-- Coefficient `a₂` of `η` in `x(ξ, η)`. -/
  a₂ : ℝ
  /-- Coefficient `b₁` of `ξ` in `y(ξ, η)`. -/
  b₁ : ℝ
  /-- Coefficient `b₂` of `η` in `y(ξ, η)`. -/
  b₂ : ℝ
  /-- Non-vanishing Jacobian determinant `a₁ b₂ - a₂ b₁ ≠ 0`. -/
  jac_ne_zero : a₁ * b₂ - a₂ * b₁ ≠ 0

/-- Evaluate an `AffineQuadMap` at reference coordinates `ξ : EuclideanSpace ℝ (Fin 2)`. -/
def AffineQuadMap.toFun (F : AffineQuadMap) (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![F.c₁ + F.a₁ * ξ 0 + F.a₂ * ξ 1, F.c₂ + F.b₁ * ξ 0 + F.b₂ * ξ 1]

theorem AffineQuadMap.toFun_def (F : AffineQuadMap) (ξ : EuclideanSpace ℝ (Fin 2)) :
    F.toFun ξ =
      WithLp.toLp 2 ![F.c₁ + F.a₁ * ξ 0 + F.a₂ * ξ 1, F.c₂ + F.b₁ * ξ 0 + F.b₂ * ξ 1] := by
  rfl

@[simp, grind =]
theorem AffineQuadMap.toFun_apply_zero (F : AffineQuadMap) (ξ : EuclideanSpace ℝ (Fin 2)) :
    F.toFun ξ 0 = F.c₁ + F.a₁ * ξ 0 + F.a₂ * ξ 1 := by rfl

@[simp, grind =]
theorem AffineQuadMap.toFun_apply_one (F : AffineQuadMap) (ξ : EuclideanSpace ℝ (Fin 2)) :
    F.toFun ξ 1 = F.c₂ + F.b₁ * ξ 0 + F.b₂ * ξ 1 := by rfl

/-- An affine map `F ∈ Aff(K̂)` maps `K̂` to a rectangle with edges parallel to the coordinate
axes iff `(a₂ = 0 ∧ b₁ = 0) ∨ (a₁ = 0 ∧ b₂ = 0)`. -/
def AffineQuadMap.IsAxisAligned (F : AffineQuadMap) : Prop :=
  (F.a₂ = 0 ∧ F.b₁ = 0) ∨ (F.a₁ = 0 ∧ F.b₂ = 0)

theorem AffineQuadMap.isAxisAligned_def (F : AffineQuadMap) :
    F.IsAxisAligned ↔ (F.a₂ = 0 ∧ F.b₁ = 0) ∨ (F.a₁ = 0 ∧ F.b₂ = 0) := by rfl

/-- Isoparametric bilinear map `F ∈ Bi(K̂)` (`eq:Bi_map_class`) with non-vanishing Jacobian on
`K̂ = [-1, 1]^2`. -/
@[ext]
structure IsoparametricQuadMap where
  /-- Constant x-shift `c₁`. -/
  c₁ : ℝ
  /-- Constant y-shift `c₂`. -/
  c₂ : ℝ
  /-- Coefficient `a₁` of `ξ` in `x(ξ, η)`. -/
  a₁ : ℝ
  /-- Coefficient `a₂` of `η` in `x(ξ, η)`. -/
  a₂ : ℝ
  /-- Bilinear coefficient `a₃` of `ξη` in `x(ξ, η)`. -/
  a₃ : ℝ
  /-- Coefficient `b₁` of `ξ` in `y(ξ, η)`. -/
  b₁ : ℝ
  /-- Coefficient `b₂` of `η` in `y(ξ, η)`. -/
  b₂ : ℝ
  /-- Bilinear coefficient `b₃` of `ξη` in `y(ξ, η)`. -/
  b₃ : ℝ
  /-- Non-vanishing Jacobian determinant `(a₁ + a₃ η)(b₂ + b₃ ξ) - (a₂ + a₃ ξ)(b₁ + b₃ η) ≠ 0`
  at every point of `refSquare`. -/
  jac_ne_zero : ∀ ξ ∈ refSquare,
    (a₁ + a₃ * ξ 1) * (b₂ + b₃ * ξ 0) - (a₂ + a₃ * ξ 0) * (b₁ + b₃ * ξ 1) ≠ 0

/-- Evaluate an `IsoparametricQuadMap` at `ξ : EuclideanSpace ℝ (Fin 2)`. -/
def IsoparametricQuadMap.toFun (F : IsoparametricQuadMap) (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![F.c₁ + F.a₁ * ξ 0 + F.a₂ * ξ 1 + F.a₃ * (ξ 0 * ξ 1),
      F.c₂ + F.b₁ * ξ 0 + F.b₂ * ξ 1 + F.b₃ * (ξ 0 * ξ 1)]

theorem IsoparametricQuadMap.toFun_def (F : IsoparametricQuadMap)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    F.toFun ξ = WithLp.toLp 2
      ![F.c₁ + F.a₁ * ξ 0 + F.a₂ * ξ 1 + F.a₃ * (ξ 0 * ξ 1),
        F.c₂ + F.b₁ * ξ 0 + F.b₂ * ξ 1 + F.b₃ * (ξ 0 * ξ 1)] := by rfl

@[simp, grind =]
theorem IsoparametricQuadMap.toFun_apply_zero (F : IsoparametricQuadMap)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    F.toFun ξ 0 = F.c₁ + F.a₁ * ξ 0 + F.a₂ * ξ 1 + F.a₃ * (ξ 0 * ξ 1) := by rfl

@[simp, grind =]
theorem IsoparametricQuadMap.toFun_apply_one (F : IsoparametricQuadMap)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    F.toFun ξ 1 = F.c₂ + F.b₁ * ξ 0 + F.b₂ * ξ 1 + F.b₃ * (ξ 0 * ξ 1) := by rfl

/-- Natural inclusion `Aff(K̂) ↪ Bi(K̂)` setting `a₃ = b₃ = 0`. -/
def AffineQuadMap.toIsoparametricQuadMap (F : AffineQuadMap) : IsoparametricQuadMap where
  c₁ := F.c₁
  c₂ := F.c₂
  a₁ := F.a₁
  a₂ := F.a₂
  a₃ := 0
  b₁ := F.b₁
  b₂ := F.b₂
  b₃ := 0
  jac_ne_zero _ _ := by simpa using F.jac_ne_zero

@[simp]
theorem AffineQuadMap.toFun_toIsoparametricQuadMap (F : AffineQuadMap)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    F.toIsoparametricQuadMap.toFun ξ = F.toFun ξ := by
  ext i
  fin_cases i <;> simp [toIsoparametricQuadMap]

/-- Linear eccentricity `R_x = min(a, c) / (a + c)` of an axis-aligned split `(-c, 0, a)`. -/
def linearEccentricity (a c : ℝ) : ℝ :=
  min a c / (a + c)

/-- Definitional unfolding of `linearEccentricity`. -/
theorem linearEccentricity_def (a c : ℝ) :
    linearEccentricity a c = min a c / (a + c) := by rfl

theorem linearEccentricity_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < linearEccentricity a c := by
  rw [linearEccentricity_def]
  exact div_pos (lt_min ha hc) (add_pos ha hc)

theorem linearEccentricity_le_half {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    linearEccentricity a c ≤ 1 / 2 := by
  rw [linearEccentricity_def, div_le_div_iff₀ (add_pos ha hc) (by norm_num)]
  have h1 : min a c ≤ a := min_le_left a c
  have h2 : min a c ≤ c := min_le_right a c
  linarith

@[simp]
theorem linearEccentricity_self {a : ℝ} (ha : 0 < a) :
    linearEccentricity a a = 1 / 2 := by
  rw [linearEccentricity_def, min_self]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp
  ring

end MappingClassesAndEccentricity

end Papers.arxiv_2609_16830

end
