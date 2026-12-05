module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Wang, Chun Liu, Wenrui Hao, "Learning
   the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under
   Data Quantity--Quality Trade-offs", arXiv:2607.07919, https://arxiv.org/abs/2607.07919.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2607_07919.BenchmarkPotential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Gene and Three-Gene Regulatory Motifs and Reduced Projection Potential

This module formalizes the positive-feedback two-gene regulatory motif (`\label{eq:12}`, Section
3.2), its non-gradient rotational character (Discussions, line 468), and the three-gene regulatory
motif with Table 1 coefficients and reduced projection potential
from `arXiv:2607.07919` (`v1`).

## Main declarations

* `Papers.arxiv_2607_07919.TwoGeneMotif`, `Papers.arxiv_2607_07919.twoGeneDefaultMotif`, and
  `Papers.arxiv_2607_07919.twoGeneDrift`: two-gene positive-feedback regulatory ODE drift, `C^∞`
  regularity, `ℤ₂` gene-swap equivariance, inward box dissipativity, `x₁ + x₂ = 2` equilibrium
  sum invariant, progenitor spectral stability at `(1, 1)`, existence of three distinct attractors
  (`exists_three_attractors_twoGeneDefault`), and non-gradient curl character
  (`not_exists_potential_twoGeneDefault`).
* `Papers.arxiv_2607_07919.ThreeGeneMotif`, `Papers.arxiv_2607_07919.threeGeneTableMotif`,
  `Papers.arxiv_2607_07919.threeGeneDrift`, and `Papers.arxiv_2607_07919.projectionPotential`:
  three-gene regulatory ODE drift under Table 1 parameters, `x₁`--`x₂` symmetry breaking, exact
  `x₃`-subsystem equilibria `{0, 1 / 2, 2}`, and reduced projection potential
  `Ψ(x₁, x₂) = inf_{x₃ ∈ S₃} Ψ(x₁, x₂, x₃)` with attainment and continuity on compact sets.

## Source correspondence

* Two-gene positive-feedback motif and circulating non-gradient flux (`arXiv:2607.07919`,
  `ws-m3as.tex`, Section 3.2, lines 365--369; Discussions, line 468):
  `TwoGeneMotif`, `twoGeneDefaultMotif`, `twoGeneDrift`, `exists_three_attractors_twoGeneDefault`,
  `not_exists_potential_twoGeneDefault`.
* Three-gene motif, Table 1 simulation parameters, and reduced projection potential
  (`arXiv:2607.07919`, `ws-m3as.tex`, Section 3.2, lines 387--407; Appendix A.2,
  `\label{tab:1}` / `\label{tab:gene_params}`, lines 550--575): `ThreeGeneMotif`,
  `threeGeneTableMotif`, `threeGeneDrift`, `threeGeneDrift_table_symmetry_breaking`,
  `threeGeneDrift_table_coord2_eq_zero_iff`, `projectionPotential`,
  `continuous_projectionPotential_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07919

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix

/-! ### Coordinate Helpers for Low-Dimensional Euclidean Spaces -/

section CoordHelpers

private lemma contDiff_coord {d : ℕ} {n : WithTop ℕ∞} (i : Fin d) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

private lemma hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt

private lemma contDiff_toLp_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f₀ f₁ : E → ℝ}
    (hf₀ : ContDiff ℝ n f₀) (hf₁ : ContDiff ℝ n f₁) :
    ContDiff ℝ n (fun x : E ↦ (WithLp.toLp 2 ![f₀ x, f₁ x] : EuclideanSpace ℝ (Fin 2))) := by
  have hpi : ContDiff ℝ n (fun x : E ↦ (![f₀ x, f₁ x] : Fin 2 → ℝ)) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact hf₀
    · exact hf₁
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma contDiff_toLp_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f₀ f₁ f₂ : E → ℝ}
    (hf₀ : ContDiff ℝ n f₀) (hf₁ : ContDiff ℝ n f₁) (hf₂ : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun x : E ↦ (WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x] : EuclideanSpace ℝ (Fin 3))) := by
  have hpi : ContDiff ℝ n (fun x : E ↦ (![f₀ x, f₁ x, f₂ x] : Fin 3 → ℝ)) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact hf₀
    · exact hf₁
    · exact hf₂
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

private lemma euclid2_eq_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  refine ⟨fun h ↦ ⟨congr_arg (· 0) h, congr_arg (· 1) h⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i; fin_cases i
  · exact h0
  · exact h1

end CoordHelpers

/-! ### 3. Two-Gene Positive-Feedback Regulatory Motif and Non-Gradient Circulating Flux -/

section TwoGeneMotif

/-- Spatial Jacobian matrix `Du(x)` of a vector field `u` on `EuclideanSpace ℝ (Fin d)` in the
standard orthonormal basis. -/
noncomputable def euclideanJacobian {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fderiv ℝ u x).toLinearMap

/-- Definitional formula for `euclideanJacobian`. -/
theorem euclideanJacobian_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanJacobian u x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fderiv ℝ u x).toLinearMap := by rfl

@[simp, grind =]
theorem euclideanJacobian_apply {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    euclideanJacobian u x i j = (fderiv ℝ u x (EuclideanSpace.single j 1)) i := by
  simp [euclideanJacobian_def, LinearMap.toMatrix_apply]

/-- Parameters `(a₁, a₂, b₁, b₂, k₁, k₂, S, n)` of the two-gene positive-feedback regulatory
motif `dx₁/dt = a₁ x₁ⁿ / (Sⁿ + x₁ⁿ) + b₁ Sⁿ / (Sⁿ + x₂ⁿ) - k₁ x₁`,
`dx₂/dt = a₂ x₂ⁿ / (Sⁿ + x₂ⁿ) + b₂ Sⁿ / (Sⁿ + x₁ⁿ) - k₂ x₂`. -/
@[ext]
structure TwoGeneMotif where
  /-- Self-activation rate of gene `x₁`. -/
  a₁ : ℝ
  /-- Self-activation rate of gene `x₂`. -/
  a₂ : ℝ
  /-- Mutual inhibition amplitude of `x₂` on `x₁`. -/
  b₁ : ℝ
  /-- Mutual inhibition amplitude of `x₁` on `x₂`. -/
  b₂ : ℝ
  /-- Linear degradation rate of gene `x₁`. -/
  k₁ : ℝ
  /-- Linear degradation rate of gene `x₂`. -/
  k₂ : ℝ
  /-- Hill half-saturation threshold `S`. -/
  S : ℝ
  /-- Hill cooperativity exponent `n`. -/
  n : ℕ

/-- Benchmark symmetric parameter setting `a₁ = a₂ = b₁ = b₂ = k₁ = k₂ = 1`, `S = 1 / 2`, `n = 4`
for the two-gene Waddington landscape. -/
noncomputable def twoGeneDefaultMotif : TwoGeneMotif :=
  { a₁ := 1, a₂ := 1, b₁ := 1, b₂ := 1, k₁ := 1, k₂ := 1, S := 1 / 2, n := 4 }

/-- Definitional formula for `twoGeneDefaultMotif`. -/
theorem twoGeneDefaultMotif_def :
    twoGeneDefaultMotif =
      { a₁ := 1, a₂ := 1, b₁ := 1, b₂ := 1, k₁ := 1, k₂ := 1, S := 1 / 2, n := 4 } := by rfl

/-- Deterministic drift field `a(x) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` of the
two-gene positive-feedback regulatory motif. -/
noncomputable def twoGeneDrift (P : TwoGeneMotif)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![P.a₁ * x 0 ^ P.n / (P.S ^ P.n + x 0 ^ P.n) +
        P.b₁ * P.S ^ P.n / (P.S ^ P.n + x 1 ^ P.n) - P.k₁ * x 0,
      P.a₂ * x 1 ^ P.n / (P.S ^ P.n + x 1 ^ P.n) +
        P.b₂ * P.S ^ P.n / (P.S ^ P.n + x 0 ^ P.n) - P.k₂ * x 1]

/-- Definitional formula for `twoGeneDrift`. -/
theorem twoGeneDrift_def (P : TwoGeneMotif) (x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneDrift P x =
      WithLp.toLp 2
        ![P.a₁ * x 0 ^ P.n / (P.S ^ P.n + x 0 ^ P.n) +
            P.b₁ * P.S ^ P.n / (P.S ^ P.n + x 1 ^ P.n) - P.k₁ * x 0,
          P.a₂ * x 1 ^ P.n / (P.S ^ P.n + x 1 ^ P.n) +
            P.b₂ * P.S ^ P.n / (P.S ^ P.n + x 0 ^ P.n) - P.k₂ * x 1] := by rfl

@[simp, grind =]
theorem twoGeneDrift_zero (P : TwoGeneMotif) (x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneDrift P x 0 =
      P.a₁ * x 0 ^ P.n / (P.S ^ P.n + x 0 ^ P.n) +
        P.b₁ * P.S ^ P.n / (P.S ^ P.n + x 1 ^ P.n) - P.k₁ * x 0 := by rfl

@[simp, grind =]
theorem twoGeneDrift_one (P : TwoGeneMotif) (x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneDrift P x 1 =
      P.a₂ * x 1 ^ P.n / (P.S ^ P.n + x 1 ^ P.n) +
        P.b₂ * P.S ^ P.n / (P.S ^ P.n + x 0 ^ P.n) - P.k₂ * x 1 := by rfl

/-- Coordinate swap involution `(x₁, x₂) ↦ (x₂, x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def geneSwap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, x 0]

/-- Definitional formula for `geneSwap`. -/
theorem geneSwap_def (x : EuclideanSpace ℝ (Fin 2)) :
    geneSwap x = WithLp.toLp 2 ![x 1, x 0] := by rfl

@[simp, grind =]
theorem geneSwap_zero (x : EuclideanSpace ℝ (Fin 2)) : geneSwap x 0 = x 1 := by rfl
@[simp, grind =]
theorem geneSwap_one (x : EuclideanSpace ℝ (Fin 2)) : geneSwap x 1 = x 0 := by rfl

@[simp]
theorem geneSwap_involutive (x : EuclideanSpace ℝ (Fin 2)) : geneSwap (geneSwap x) = x := by
  rw [euclid2_eq_iff]; simp

/-- Central symmetric progenitor state `x_B = (1, 1)` of the default two-gene motif. -/
noncomputable def twoGeneProgenitor : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Definitional formula for `twoGeneProgenitor`. -/
theorem twoGeneProgenitor_def : twoGeneProgenitor = WithLp.toLp 2 ![1, 1] := by rfl

@[simp, grind =] theorem twoGeneProgenitor_zero : twoGeneProgenitor 0 = 1 := by rfl
@[simp, grind =] theorem twoGeneProgenitor_one : twoGeneProgenitor 1 = 1 := by rfl

private lemma hillDenom_pos (u : ℝ) : 0 < (1 / 2 : ℝ) ^ 4 + u ^ 4 := by
  have hnonneg : 0 ≤ u ^ 4 := by positivity
  linarith

private lemma hasDerivAt_hillAct (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 4 / ((1 / 2 : ℝ) ^ 4 + t ^ 4))
      (4 * u ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + u ^ 4) ^ 2) u := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * u ^ 3) u := by
    exact (hasDerivAt_pow 4 u).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) ^ 4 + t ^ 4) (4 * u ^ 3) u :=
    hnum.const_add ((1 / 2 : ℝ) ^ 4)
  exact (hnum.div hden (hillDenom_pos u).ne').congr_deriv (by ring)

private lemma hasDerivAt_hillInh (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + t ^ 4))
      (-4 * u ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + u ^ 4) ^ 2) u := by
  have hnum : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ) ^ 4) 0 u :=
    hasDerivAt_const u ((1 / 2 : ℝ) ^ 4)
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * u ^ 3) u := by
    exact (hasDerivAt_pow 4 u).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) ^ 4 + t ^ 4) (4 * u ^ 3) u :=
    hpow.const_add ((1 / 2 : ℝ) ^ 4)
  exact (hnum.div hden (hillDenom_pos u).ne').congr_deriv (by ring)

/-- Global `C^∞` smoothness of `twoGeneDrift twoGeneDefaultMotif` on all of
`EuclideanSpace ℝ (Fin 2)` (since `(1 / 2)⁴ + u⁴ ≥ 1 / 16 > 0` everywhere on `ℝ`). -/
theorem contDiff_twoGeneDrift_default :
    ContDiff ℝ ∞ (twoGeneDrift twoGeneDefaultMotif) := by
  have hx0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := contDiff_coord 0
  have hx1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := contDiff_coord 1
  have hden0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) ^ 4 + x 0 ^ 4) :=
    contDiff_const.add (hx0.pow 4)
  have hden1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) ^ 4 + x 1 ^ 4) :=
    contDiff_const.add (hx1.pow 4)
  have hf0 : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ twoGeneDrift twoGeneDefaultMotif x 0) := by
    change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 * x 0 ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 0 ^ 4) +
        1 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 1 ^ 4) - 1 * x 0)
    exact (((contDiff_const.mul (hx0.pow 4)).div hden0 fun x ↦ (hillDenom_pos (x 0)).ne').add
      (contDiff_const.div hden1 fun x ↦ (hillDenom_pos (x 1)).ne')).sub (contDiff_const.mul hx0)
  have hf1 : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ twoGeneDrift twoGeneDefaultMotif x 1) := by
    change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 * x 1 ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 1 ^ 4) +
        1 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 0 ^ 4) - 1 * x 1)
    exact (((contDiff_const.mul (hx1.pow 4)).div hden1 fun x ↦ (hillDenom_pos (x 1)).ne').add
      (contDiff_const.div hden0 fun x ↦ (hillDenom_pos (x 0)).ne')).sub (contDiff_const.mul hx1)
  exact contDiff_toLp_two hf0 hf1

/-- `ℤ₂` gene-exchange equivariance of `twoGeneDrift twoGeneDefaultMotif` under `geneSwap`. -/
theorem twoGeneDrift_default_geneSwap (x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneDrift twoGeneDefaultMotif (geneSwap x) =
      geneSwap (twoGeneDrift twoGeneDefaultMotif x) := by
  rw [euclid2_eq_iff]; simp [twoGeneDefaultMotif_def]

/-- Strict inward-pointing dissipativity of `twoGeneDrift twoGeneDefaultMotif` on the boundary of
the concentration box `[0, 2]²`: the normal drift is strictly positive on `x_i = 0` and strictly
negative on `x_i = 2`. -/
theorem twoGeneDrift_default_inward_box (x : EuclideanSpace ℝ (Fin 2)) :
    (x 0 = 0 → 0 < twoGeneDrift twoGeneDefaultMotif x 0) ∧
      (x 0 = 2 → twoGeneDrift twoGeneDefaultMotif x 0 < 0) ∧
      (x 1 = 0 → 0 < twoGeneDrift twoGeneDefaultMotif x 1) ∧
      (x 1 = 2 → twoGeneDrift twoGeneDefaultMotif x 1 < 0) := by
  have hd0 : 0 < (1 / 2 : ℝ) ^ 4 + x 0 ^ 4 := hillDenom_pos (x 0)
  have hd1 : 0 < (1 / 2 : ℝ) ^ 4 + x 1 ^ 4 := hillDenom_pos (x 1)
  have hp0 : 0 ≤ x 0 ^ 4 := by positivity
  have hp1 : 0 ≤ x 1 ^ 4 := by positivity
  have hle0 : (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 0 ^ 4) ≤ 1 := by
    rw [div_le_one hd0]; linarith
  have hle1 : (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 1 ^ 4) ≤ 1 := by
    rw [div_le_one hd1]; linarith
  refine ⟨fun hx0 ↦ ?_, fun hx0 ↦ ?_, fun hx1 ↦ ?_, fun hx1 ↦ ?_⟩
  · simp only [twoGeneDrift_zero, twoGeneDefaultMotif_def, hx0]
    linarith [div_pos (by norm_num : (0 : ℝ) < (1 / 2) ^ 4) hd1]
  · simp only [twoGeneDrift_zero, twoGeneDefaultMotif_def, hx0]
    have hval : 1 * (2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + 2 ^ 4) = 256 / 257 := by norm_num
    linarith
  · simp only [twoGeneDrift_one, twoGeneDefaultMotif_def, hx1]
    linarith [div_pos (by norm_num : (0 : ℝ) < (1 / 2) ^ 4) hd0]
  · simp only [twoGeneDrift_one, twoGeneDefaultMotif_def, hx1]
    have hval : 1 * (2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + 2 ^ 4) = 256 / 257 := by norm_num
    linarith

/-- Exact coordinate-sum identity `a₁(x) + a₂(x) = 2 - (x₁ + x₂)` for the default two-gene drift:
mutual Hill activation and inhibition sum identically to `1` across each gene pair. -/
theorem twoGeneDrift_default_coord_sum (x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneDrift twoGeneDefaultMotif x 0 + twoGeneDrift twoGeneDefaultMotif x 1 =
      2 - (x 0 + x 1) := by
  simp only [twoGeneDrift_zero, twoGeneDrift_one, twoGeneDefaultMotif_def]
  have hd0 : (1 / 2 : ℝ) ^ 4 + x 0 ^ 4 ≠ 0 := (hillDenom_pos (x 0)).ne'
  have hd1 : (1 / 2 : ℝ) ^ 4 + x 1 ^ 4 ≠ 0 := (hillDenom_pos (x 1)).ne'
  field_simp [hd0, hd1]; ring

/-- Every equilibrium of `twoGeneDrift twoGeneDefaultMotif` lies on the invariant line
`x₁ + x₂ = 2`. -/
theorem twoGeneDrift_default_sum_eq_two_of_eq_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : twoGeneDrift twoGeneDefaultMotif x = 0) :
    x 0 + x 1 = 2 := by
  have hsum := twoGeneDrift_default_coord_sum x
  have h0 : twoGeneDrift twoGeneDefaultMotif x 0 = 0 := by rw [hx]; rfl
  have h1 : twoGeneDrift twoGeneDefaultMotif x 1 = 0 := by rw [hx]; rfl
  linarith

private lemma fderiv_twoGeneDrift_default_coord (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ twoGeneDrift twoGeneDefaultMotif y 0) x
        (EuclideanSpace.single 0 1) =
        4 * x 0 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 0 ^ 4) ^ 2 - 1) ∧
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ twoGeneDrift twoGeneDefaultMotif y 0) x
        (EuclideanSpace.single 1 1) =
        -4 * x 1 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 1 ^ 4) ^ 2) ∧
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ twoGeneDrift twoGeneDefaultMotif y 1) x
        (EuclideanSpace.single 0 1) =
        -4 * x 0 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 0 ^ 4) ^ 2) ∧
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ twoGeneDrift twoGeneDefaultMotif y 1) x
        (EuclideanSpace.single 1 1) =
        4 * x 1 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 1 ^ 4) ^ 2 - 1) := by
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hact (i : Fin 2) : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * y i ^ 4 / ((1 / 2 : ℝ) ^ 4 + y i ^ 4))
      ((4 * x i ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x i ^ 4) ^ 2) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    ((hasDerivAt_hillAct (x i)).comp_hasFDerivAt x (hasFDerivAt_coord i x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp)
  have hinh (i : Fin 2) : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + y i ^ 4))
      ((-4 * x i ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x i ^ 4) ^ 2) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    ((hasDerivAt_hillInh (x i)).comp_hasFDerivAt x (hasFDerivAt_coord i x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp)
  have hlin (i : Fin 2) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (hasFDerivAt_coord i x).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
  have hcoord0 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ twoGeneDrift twoGeneDefaultMotif y 0)
      (((4 * x 0 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 0 ^ 4) ^ 2) • proj0 +
        (-4 * x 1 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 1 ^ 4) ^ 2) • proj1) - proj0) x :=
    HasFDerivAt.sub
      (f := fun y : EuclideanSpace ℝ (Fin 2) ↦
        1 * y 0 ^ 4 / ((1 / 2 : ℝ) ^ 4 + y 0 ^ 4) +
          1 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + y 1 ^ 4))
      (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * y 0)
      (HasFDerivAt.add
        (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * y 0 ^ 4 / ((1 / 2 : ℝ) ^ 4 + y 0 ^ 4))
        (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + y 1 ^ 4))
        (hact 0) (hinh 1))
      (hlin 0)
  have hcoord1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ twoGeneDrift twoGeneDefaultMotif y 1)
      (((4 * x 1 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 1 ^ 4) ^ 2) • proj1 +
        (-4 * x 0 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 0 ^ 4) ^ 2) • proj0) - proj1) x :=
    HasFDerivAt.sub
      (f := fun y : EuclideanSpace ℝ (Fin 2) ↦
        1 * y 1 ^ 4 / ((1 / 2 : ℝ) ^ 4 + y 1 ^ 4) +
          1 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + y 0 ^ 4))
      (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * y 1)
      (HasFDerivAt.add
        (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * y 1 ^ 4 / ((1 / 2 : ℝ) ^ 4 + y 1 ^ 4))
        (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + y 0 ^ 4))
        (hact 1) (hinh 0))
      (hlin 1)
  rw [hcoord0.fderiv, hcoord1.fderiv]
  have hs00 : proj0 (EuclideanSpace.single 0 1) = 1 := by simp [proj0]
  have hs01 : proj0 (EuclideanSpace.single 1 1) = 0 := by simp [proj0]
  have hs10 : proj1 (EuclideanSpace.single 0 1) = 0 := by simp [proj1]
  have hs11 : proj1 (EuclideanSpace.single 1 1) = 1 := by simp [proj1]
  exact ⟨by simp [hs00, hs10], by simp [hs01, hs11], by simp [hs00, hs10], by simp [hs01, hs11]⟩

/-- Explicit entries of the spatial Jacobian matrix `euclideanJacobian` of
`twoGeneDrift twoGeneDefaultMotif` at any point `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem jacobian_twoGeneDefault_entries (x : EuclideanSpace ℝ (Fin 2)) :
    (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x 0 0 =
        4 * x 0 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 0 ^ 4) ^ 2 - 1) ∧
      (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x 0 1 =
        -4 * x 1 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 1 ^ 4) ^ 2) ∧
      (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x 1 0 =
        -4 * x 0 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 0 ^ 4) ^ 2) ∧
      (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x 1 1 =
        4 * x 1 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 1 ^ 4) ^ 2 - 1) := by
  have hdiff : DifferentiableAt ℝ (twoGeneDrift twoGeneDefaultMotif) x :=
    contDiff_twoGeneDrift_default.differentiable (by simp) x
  have hproj (i j : Fin 2) :
      (fderiv ℝ (twoGeneDrift twoGeneDefaultMotif) x (EuclideanSpace.single j 1)) i =
        fderiv ℝ (fun y ↦ twoGeneDrift twoGeneDefaultMotif y i) x (EuclideanSpace.single j 1) := by
    have hcomp : HasFDerivAt (fun y ↦ twoGeneDrift twoGeneDefaultMotif y i)
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
          (fderiv ℝ (twoGeneDrift twoGeneDefaultMotif) x)) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp x
        hdiff.hasFDerivAt
    rw [hcomp.fderiv]; rfl
  obtain ⟨h00, h01, h10, h11⟩ := fderiv_twoGeneDrift_default_coord x
  simp only [euclideanJacobian_apply, hproj]
  exact ⟨h00, h01, h10, h11⟩

/-- The central symmetric progenitor state `twoGeneProgenitor = (1, 1)` is an exact equilibrium of
`twoGeneDrift twoGeneDefaultMotif`. -/
@[simp, grind =]
theorem twoGeneDrift_default_progenitor :
    twoGeneDrift twoGeneDefaultMotif twoGeneProgenitor = 0 := by
  rw [euclid2_eq_iff]; norm_num [twoGeneDefaultMotif_def, twoGeneProgenitor_def]

/-- Exact Jacobian matrix, negative trace `-450 / 289 < 0`, and positive determinant `161 / 289 > 0`
of `twoGeneDrift twoGeneDefaultMotif` at the central progenitor state `(1, 1)`. -/
theorem jacobian_twoGeneDefault_progenitor :
    euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) twoGeneProgenitor =
        Matrix.of ![![(-225 / 289 : ℝ), -64 / 289], ![-64 / 289, -225 / 289]] ∧
      (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) twoGeneProgenitor).trace =
        -450 / 289 ∧
      (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) twoGeneProgenitor).det =
        161 / 289 := by
  obtain ⟨h00, h01, h10, h11⟩ := jacobian_twoGeneDefault_entries twoGeneProgenitor
  have hJ : euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) twoGeneProgenitor =
      Matrix.of ![![(-225 / 289 : ℝ), -64 / 289], ![-64 / 289, -225 / 289]] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [twoGeneProgenitor_def] using h00.trans (by norm_num)
    · simpa [twoGeneProgenitor_def] using h01.trans (by norm_num)
    · simpa [twoGeneProgenitor_def] using h10.trans (by norm_num)
    · simpa [twoGeneProgenitor_def] using h11.trans (by norm_num)
  refine ⟨hJ, ?_, ?_⟩
  · rw [hJ, Matrix.trace_fin_two]; norm_num
  · rw [hJ, Matrix.det_fin_two]; norm_num

/-- Both `-1` and `-161 / 289` are strictly negative eigenvalues of the linearized drift
`(fderiv ℝ (twoGeneDrift twoGeneDefaultMotif) twoGeneProgenitor).toLinearMap` at the central
progenitor well `(1, 1)` (with symmetric and antisymmetric eigenvectors `(1, 1)` and `(1, -1)`). -/
theorem hasEigenvalues_twoGeneDefault_progenitor :
    Module.End.HasEigenvalue
        (fderiv ℝ (twoGeneDrift twoGeneDefaultMotif) twoGeneProgenitor).toLinearMap (-1) ∧
      Module.End.HasEigenvalue
        (fderiv ℝ (twoGeneDrift twoGeneDefaultMotif) twoGeneProgenitor).toLinearMap
        (-161 / 289) := by
  let L := (fderiv ℝ (twoGeneDrift twoGeneDefaultMotif) twoGeneProgenitor).toLinearMap
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hM : LinearMap.toMatrix b b L =
      Matrix.of ![![(-225 / 289 : ℝ), -64 / 289], ![-64 / 289, -225 / 289]] :=
    jacobian_twoGeneDefault_progenitor.1
  have happly0 (v : EuclideanSpace ℝ (Fin 2)) :
      (L v) 0 = (-225 / 289 : ℝ) * v 0 + (-64 / 289 : ℝ) * v 1 := by
    have hi := congr_fun (LinearMap.toMatrix_mulVec_repr b b L v) 0
    simpa [b, hM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi.symm
  have happly1 (v : EuclideanSpace ℝ (Fin 2)) :
      (L v) 1 = (-64 / 289 : ℝ) * v 0 + (-225 / 289 : ℝ) * v 1 := by
    have hi := congr_fun (LinearMap.toMatrix_mulVec_repr b b L v) 1
    simpa [b, hM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi.symm
  constructor
  · apply Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 ![1, 1])
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [euclid2_eq_iff]
      have h0 : (L (WithLp.toLp 2 ![1, 1])) 0 = -1 := by rw [happly0]; norm_num
      have h1 : (L (WithLp.toLp 2 ![1, 1])) 1 = -1 := by rw [happly1]; norm_num
      exact ⟨h0.trans (by norm_num), h1.trans (by norm_num)⟩
    · rw [Ne, euclid2_eq_iff]; norm_num
  · apply Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 ![1, -1])
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [euclid2_eq_iff]
      have h0 : (L (WithLp.toLp 2 ![1, -1])) 0 = -161 / 289 := by rw [happly0]; norm_num
      have h1 : (L (WithLp.toLp 2 ![1, -1])) 1 = 161 / 289 := by rw [happly1]; norm_num
      exact ⟨h0.trans (by norm_num), h1.trans (by norm_num)⟩
    · rw [Ne, euclid2_eq_iff]; norm_num

private lemma jacobian_trace_det_twoGeneDefault_asymmetric {x : EuclideanSpace ℝ (Fin 2)}
    (hx0_nonneg : 0 ≤ x 0) (hx0_le : x 0 ≤ 1 / 16) (hx_sum : x 0 + x 1 = 2) :
    (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x).trace < 0 ∧
      0 < (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x).det := by
  obtain ⟨h00, h01, h10, h11⟩ := jacobian_twoGeneDefault_entries x
  set α : ℝ := 4 * x 0 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 0 ^ 4) ^ 2
  set β : ℝ := 4 * x 1 ^ 3 * (1 / 2 : ℝ) ^ 4 / ((1 / 2 : ℝ) ^ 4 + x 1 ^ 4) ^ 2
  have htr : (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x).trace = α + β - 2 := by
    rw [Matrix.trace_fin_two, h00, h11]; ring
  have hdet : (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x).det = 1 - α - β := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]; ring
  have hα_le : α ≤ 1 / 64 := by
    have hx3 : x 0 ^ 3 ≤ (1 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ hx0_nonneg hx0_le 3
    have hnum_le : 4 * x 0 ^ 3 * (1 / 2 : ℝ) ^ 4 ≤ (1 / 16384 : ℝ) := by linarith
    have hx4 : 0 ≤ x 0 ^ 4 := by positivity
    have hbase : (1 / 16 : ℝ) ≤ (1 / 2 : ℝ) ^ 4 + x 0 ^ 4 := by linarith
    have hden_ge : (1 / 256 : ℝ) ≤ ((1 / 2 : ℝ) ^ 4 + x 0 ^ 4) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hx1_ge1 : (1 : ℝ) ≤ x 1 := by linarith
  have hβ_le : β ≤ 1 / 4 := by
    have hx1_5 : x 1 ^ 3 ≤ x 1 ^ 8 := pow_le_pow_right₀ hx1_ge1 (by norm_num)
    have hx4 : 0 ≤ x 1 ^ 4 := by positivity
    have hden_ge : x 1 ^ 8 ≤ ((1 / 2 : ℝ) ^ 4 + x 1 ^ 4) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [htr, hdet]
  exact ⟨by linarith, by linarith⟩

private lemma jacobian_trace_det_twoGeneDefault_geneSwap (x : EuclideanSpace ℝ (Fin 2)) :
    (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) (geneSwap x)).trace =
        (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x).trace ∧
      (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) (geneSwap x)).det =
        (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x).det := by
  obtain ⟨h00, h01, h10, h11⟩ := jacobian_twoGeneDefault_entries x
  obtain ⟨s00, s01, s10, s11⟩ := jacobian_twoGeneDefault_entries (geneSwap x)
  simp only [geneSwap_zero, geneSwap_one] at s00 s01 s10 s11
  exact ⟨by rw [Matrix.trace_fin_two, Matrix.trace_fin_two, s00, s11, h00, h11]; ring,
    by rw [Matrix.det_fin_two, Matrix.det_fin_two, s00, s01, s10, s11, h00, h01, h10, h11]; ring⟩

/-- **Existence of three distinct stable-branch attractors** for the positive-feedback two-gene
regulatory motif under `twoGeneDefaultMotif`: alongside the central symmetric progenitor state
`x_B = (1, 1)`, there exist two distinct asymmetric equilibria `x_A` (with
`x_A 0 ∈ (0, 1 / 4)` and `x_A 1 = 2 - x_A 0`) and `x_C = geneSwap x_A` solving
`twoGeneDrift twoGeneDefaultMotif = 0`, all three exhibiting strictly negative Jacobian trace and
strictly positive Jacobian determinant. -/
theorem exists_three_attractors_twoGeneDefault :
    ∃ x_A x_C : EuclideanSpace ℝ (Fin 2),
      x_A 0 ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
      x_A 1 = 2 - x_A 0 ∧
      x_C = geneSwap x_A ∧
      x_A ≠ twoGeneProgenitor ∧
      x_C ≠ twoGeneProgenitor ∧
      x_A ≠ x_C ∧
      twoGeneDrift twoGeneDefaultMotif x_A = 0 ∧
      twoGeneDrift twoGeneDefaultMotif twoGeneProgenitor = 0 ∧
      twoGeneDrift twoGeneDefaultMotif x_C = 0 ∧
      (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x_A).trace < 0 ∧
      0 < (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x_A).det ∧
      (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) twoGeneProgenitor).trace < 0 ∧
      0 < (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) twoGeneProgenitor).det ∧
      (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x_C).trace < 0 ∧
      0 < (euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) x_C).det := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 2 - t]
  let g : ℝ → ℝ := fun t ↦ twoGeneDrift twoGeneDefaultMotif (γ t) 0
  have hγ_cont : Continuous γ :=
    (contDiff_toLp_two (n := 1) contDiff_id (contDiff_const.sub contDiff_id)).continuous
  have hg_cont : Continuous g :=
    (contDiff_coord 0 (n := 1)).continuous.comp
      (contDiff_twoGeneDrift_default.continuous.comp hγ_cont)
  have hg0 : 0 < g 0 := by
    change 0 < twoGeneDrift twoGeneDefaultMotif (WithLp.toLp 2 ![0, 2 - 0]) 0
    simp only [twoGeneDrift_zero, twoGeneDefaultMotif_def]; norm_num
  have hg16 : g (1 / 16) < 0 := by
    change twoGeneDrift twoGeneDefaultMotif (WithLp.toLp 2 ![1 / 16, 2 - 1 / 16]) 0 < 0
    simp only [twoGeneDrift_zero, twoGeneDefaultMotif_def]; norm_num
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 16)
    hg_cont.continuousOn ⟨hg16.le, hg0.le⟩
  have ht₀_pos : 0 < t₀ := (eq_or_lt_of_le ht₀_mem.1).resolve_left fun h ↦ by subst h; linarith
  have ht₀_lt16 : t₀ < 1 / 16 :=
    (eq_or_lt_of_le ht₀_mem.2).resolve_left fun h ↦ by subst h; linarith
  let x_A : EuclideanSpace ℝ (Fin 2) := γ t₀
  let x_C : EuclideanSpace ℝ (Fin 2) := geneSwap x_A
  have hxA0_eq : x_A 0 = t₀ := rfl
  have hxA1_eq : x_A 1 = 2 - t₀ := rfl
  have hxA_sum : x_A 0 + x_A 1 = 2 := by rw [hxA0_eq, hxA1_eq]; ring
  have hxA_zero : twoGeneDrift twoGeneDefaultMotif x_A = 0 := by
    rw [euclid2_eq_iff]
    have hsum := twoGeneDrift_default_coord_sum x_A
    have h0 : twoGeneDrift twoGeneDefaultMotif x_A 0 = 0 := ht₀_eq
    have h1 : twoGeneDrift twoGeneDefaultMotif x_A 1 = 0 := by linarith
    exact ⟨h0, h1⟩
  have hxC_zero : twoGeneDrift twoGeneDefaultMotif x_C = 0 := by
    dsimp [x_C]
    rw [twoGeneDrift_default_geneSwap, hxA_zero, euclid2_eq_iff]; simp
  have hxA_stab := jacobian_trace_det_twoGeneDefault_asymmetric (x := x_A)
    (by rw [hxA0_eq]; exact ht₀_pos.le) (by rw [hxA0_eq]; exact ht₀_lt16.le) hxA_sum
  obtain ⟨htr_eq, hdet_eq⟩ := jacobian_trace_det_twoGeneDefault_geneSwap x_A
  obtain ⟨_, htr_B, hdet_B⟩ := jacobian_twoGeneDefault_progenitor
  refine ⟨x_A, x_C, ⟨by rw [hxA0_eq]; exact ht₀_pos, by rw [hxA0_eq]; linarith⟩,
    by rw [hxA1_eq, hxA0_eq], rfl, ?_, ?_, ?_,
    hxA_zero, twoGeneDrift_default_progenitor, hxC_zero, hxA_stab.1, hxA_stab.2,
    by rw [htr_B]; norm_num, by rw [hdet_B]; norm_num,
    htr_eq.trans_lt hxA_stab.1, by linarith [hxA_stab.2]⟩
  · intro hEq
    have h0 : t₀ = 1 := congr_arg (fun p ↦ p 0) hEq
    linarith
  · intro hEq
    have h1 : t₀ = 1 := congr_arg (fun p ↦ p 1) hEq
    linarith
  · intro hEq
    have h0 : t₀ = 2 - t₀ := congr_arg (fun p ↦ p 0) hEq
    linarith

/-- Non-symmetry of the Jacobian of `twoGeneDrift twoGeneDefaultMotif` at `(0, 1)`:
`∂a₁/∂x₂(0, 1) = -64 / 289` while `∂a₂/∂x₁(0, 1) = 0`, witnessing non-vanishing rotational curl. -/
theorem jacobian_twoGeneDefault_asymmetric_at_zero_one :
    euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) (WithLp.toLp 2 ![0, 1]) 0 1 =
        -64 / 289 ∧
      euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) (WithLp.toLp 2 ![0, 1]) 1 0 = 0 := by
  obtain ⟨_, h01, h10, _⟩ := jacobian_twoGeneDefault_entries (WithLp.toLp 2 ![0, 1])
  exact ⟨by rw [h01]; norm_num, by rw [h10]; norm_num⟩

/-- **Non-gradient / circulating-flux theorem** for the positive-feedback two-gene regulatory motif:
there exists no `C²` scalar potential `Φ : EuclideanSpace ℝ (Fin 2) → ℝ` whose gradient equals
`twoGeneDrift twoGeneDefaultMotif`. -/
theorem not_exists_potential_twoGeneDefault :
    ¬ ∃ Φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 2 Φ ∧ twoGeneDrift twoGeneDefaultMotif = gradient Φ := by
  rintro ⟨Φ, hΦ, hgrad⟩
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hsymm : IsSymmSndFDerivAt ℝ Φ p := hΦ.contDiffAt.isSymmSndFDerivAt (by simp)
  have htoDual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) ∘
      twoGeneDrift twoGeneDefaultMotif = fderiv ℝ Φ := by
    rw [hgrad]; exact toDual_comp_gradient
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
  have hdiff_drift : DifferentiableAt ℝ (twoGeneDrift twoGeneDefaultMotif) p :=
    contDiff_twoGeneDrift_default.differentiable (by simp) p
  have hfderiv2 : fderiv ℝ (fderiv ℝ Φ) p =
      D.comp (fderiv ℝ (twoGeneDrift twoGeneDefaultMotif) p) := by
    rw [← htoDual]; exact (D.hasFDerivAt.comp p hdiff_drift.hasFDerivAt).fderiv
  have heq := hsymm.eq e₀ e₁
  rw [hfderiv2] at heq
  have hinn : inner ℝ (fderiv ℝ (twoGeneDrift twoGeneDefaultMotif) p e₀) e₁ =
      inner ℝ (fderiv ℝ (twoGeneDrift twoGeneDefaultMotif) p e₁) e₀ := by
    simpa [D, InnerProductSpace.toDual_apply_apply] using heq
  have hlhs : inner ℝ (fderiv ℝ (twoGeneDrift twoGeneDefaultMotif) p e₀) e₁ =
      euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) p 1 0 := by
    simp [e₀, e₁, euclideanJacobian_apply, PiLp.inner_apply]
  have hrhs : inner ℝ (fderiv ℝ (twoGeneDrift twoGeneDefaultMotif) p e₁) e₀ =
      euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) p 0 1 := by
    simp [e₀, e₁, euclideanJacobian_apply, PiLp.inner_apply]
  rw [hlhs, hrhs] at hinn
  obtain ⟨h01, h10⟩ := jacobian_twoGeneDefault_asymmetric_at_zero_one
  change euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) (WithLp.toLp 2 ![0, 1]) 1 0 =
    euclideanJacobian (twoGeneDrift twoGeneDefaultMotif) (WithLp.toLp 2 ![0, 1]) 0 1 at hinn
  rw [h10, h01] at hinn
  norm_num at hinn

end TwoGeneMotif

/-! ### 4. Three-Gene Regulatory Motif and Reduced Projection Potential -/

section ThreeGeneAndProjection

/-- Parameters `(α₁, γ₁, α₂, γ₂, α₃, γ₃, δ₁, δ₂, δ₃, η₁, η₂, η₃, ηd, β)` of the three-gene
regulatory motif and its simulation noise specification (Table 1). -/
@[ext]
structure ThreeGeneMotif where
  /-- Self-activation strength for `x₁`. -/
  α₁ : ℝ
  /-- Cross-inhibition strength exerted by `x₁` on `x₂`. -/
  γ₁ : ℝ
  /-- Self-activation strength for `x₂`. -/
  α₂ : ℝ
  /-- Cross-inhibition strength exerted by `x₂` on `x₁`. -/
  γ₂ : ℝ
  /-- Self-activation strength for `x₃`. -/
  α₃ : ℝ
  /-- Inhibition coupling weight for `x₃` on `x₁` and `x₂`. -/
  γ₃ : ℝ
  /-- Degradation rate for `x₁`. -/
  δ₁ : ℝ
  /-- Degradation rate for `x₂`. -/
  δ₂ : ℝ
  /-- Degradation rate for `x₃`. -/
  δ₃ : ℝ
  /-- Intrinsic noise intensity for `x₁`. -/
  η₁ : ℝ
  /-- Intrinsic noise intensity for `x₂`. -/
  η₂ : ℝ
  /-- Intrinsic noise intensity for `x₃`. -/
  η₃ : ℝ
  /-- Perturbation noise intensity during cell division. -/
  ηd : ℝ
  /-- Basal external activating signal for `x₁` and `x₂`. -/
  β : ℝ

/-- Simulation parameters for the three-gene regulatory motif from Appendix A.2, Table 1. -/
noncomputable def threeGeneTableMotif : ThreeGeneMotif :=
  { α₁ := 1 / 2, γ₁ := 1 / 2, α₂ := 1, γ₂ := 1, α₃ := 1, γ₃ := 10,
    δ₁ := 2 / 5, δ₂ := 2 / 5, δ₃ := 2 / 5, η₁ := 1 / 20, η₂ := 1 / 20,
    η₃ := 1 / 100, ηd := 7 / 500, β := 1 }

/-- Definitional formula for `threeGeneTableMotif`. -/
theorem threeGeneTableMotif_def :
    threeGeneTableMotif =
      { α₁ := 1 / 2, γ₁ := 1 / 2, α₂ := 1, γ₂ := 1, α₃ := 1, γ₃ := 10,
        δ₁ := 2 / 5, δ₂ := 2 / 5, δ₃ := 2 / 5, η₁ := 1 / 20, η₂ := 1 / 20,
        η₃ := 1 / 100, ηd := 7 / 500, β := 1 } := by rfl

/-- Deterministic drift field `a(x) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)` of the
three-gene regulatory motif:
* `dx₁/dt = (α₁ x₁² + β) / (1 + α₁ x₁² + γ₂ x₂² + γ₃ x₃² + β) - δ₁ x₁`,
* `dx₂/dt = (α₂ x₂² + β) / (1 + γ₁ x₁² + α₂ x₂² + γ₃ x₃² + β) - δ₂ x₂`,
* `dx₃/dt = α₃ x₃² / (1 + α₃ x₃²) - δ₃ x₃`. -/
noncomputable def threeGeneDrift (P : ThreeGeneMotif)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(P.α₁ * x 0 ^ 2 + P.β) /
        (1 + P.α₁ * x 0 ^ 2 + P.γ₂ * x 1 ^ 2 + P.γ₃ * x 2 ^ 2 + P.β) - P.δ₁ * x 0,
      (P.α₂ * x 1 ^ 2 + P.β) /
        (1 + P.γ₁ * x 0 ^ 2 + P.α₂ * x 1 ^ 2 + P.γ₃ * x 2 ^ 2 + P.β) - P.δ₂ * x 1,
      P.α₃ * x 2 ^ 2 / (1 + P.α₃ * x 2 ^ 2) - P.δ₃ * x 2]

/-- Definitional formula for `threeGeneDrift`. -/
theorem threeGeneDrift_def (P : ThreeGeneMotif) (x : EuclideanSpace ℝ (Fin 3)) :
    threeGeneDrift P x =
      WithLp.toLp 2
        ![(P.α₁ * x 0 ^ 2 + P.β) /
            (1 + P.α₁ * x 0 ^ 2 + P.γ₂ * x 1 ^ 2 + P.γ₃ * x 2 ^ 2 + P.β) - P.δ₁ * x 0,
          (P.α₂ * x 1 ^ 2 + P.β) /
            (1 + P.γ₁ * x 0 ^ 2 + P.α₂ * x 1 ^ 2 + P.γ₃ * x 2 ^ 2 + P.β) - P.δ₂ * x 1,
          P.α₃ * x 2 ^ 2 / (1 + P.α₃ * x 2 ^ 2) - P.δ₃ * x 2] := by rfl

@[simp, grind =]
theorem threeGeneDrift_zero (P : ThreeGeneMotif) (x : EuclideanSpace ℝ (Fin 3)) :
    threeGeneDrift P x 0 =
      (P.α₁ * x 0 ^ 2 + P.β) /
        (1 + P.α₁ * x 0 ^ 2 + P.γ₂ * x 1 ^ 2 + P.γ₃ * x 2 ^ 2 + P.β) - P.δ₁ * x 0 := by rfl

@[simp, grind =]
theorem threeGeneDrift_one (P : ThreeGeneMotif) (x : EuclideanSpace ℝ (Fin 3)) :
    threeGeneDrift P x 1 =
      (P.α₂ * x 1 ^ 2 + P.β) /
        (1 + P.γ₁ * x 0 ^ 2 + P.α₂ * x 1 ^ 2 + P.γ₃ * x 2 ^ 2 + P.β) - P.δ₂ * x 1 := by rfl

@[simp, grind =]
theorem threeGeneDrift_two (P : ThreeGeneMotif) (x : EuclideanSpace ℝ (Fin 3)) :
    threeGeneDrift P x 2 = P.α₃ * x 2 ^ 2 / (1 + P.α₃ * x 2 ^ 2) - P.δ₃ * x 2 := by rfl

/-- Global `C^∞` smoothness of `threeGeneDrift threeGeneTableMotif` on all of
`EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_threeGeneDrift_table :
    ContDiff ℝ ∞ (threeGeneDrift threeGeneTableMotif) := by
  have hx0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := contDiff_coord 0
  have hx1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) := contDiff_coord 1
  have hx2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) := contDiff_coord 2
  have hden0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      1 + (1 / 2 : ℝ) * x 0 ^ 2 + 1 * x 1 ^ 2 + 10 * x 2 ^ 2 + 1) :=
    ((((contDiff_const.add (contDiff_const.mul (hx0.pow 2))).add
      (contDiff_const.mul (hx1.pow 2))).add (contDiff_const.mul (hx2.pow 2))).add contDiff_const)
  have hden2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 + 1 * x 2 ^ 2) :=
    contDiff_const.add (contDiff_const.mul (hx2.pow 2))
  have hpos0 (x : EuclideanSpace ℝ (Fin 3)) :
      1 + (1 / 2 : ℝ) * x 0 ^ 2 + 1 * x 1 ^ 2 + 10 * x 2 ^ 2 + 1 ≠ 0 := by
    linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hpos2 (x : EuclideanSpace ℝ (Fin 3)) : 1 + 1 * x 2 ^ 2 ≠ 0 := by
    linarith [sq_nonneg (x 2)]
  have hf0 : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ threeGeneDrift threeGeneTableMotif x 0) := by
    change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ((1 / 2 : ℝ) * x 0 ^ 2 + 1) /
        (1 + (1 / 2 : ℝ) * x 0 ^ 2 + 1 * x 1 ^ 2 + 10 * x 2 ^ 2 + 1) - (2 / 5 : ℝ) * x 0)
    exact (((contDiff_const.mul (hx0.pow 2)).add contDiff_const).div hden0 hpos0).sub
      (contDiff_const.mul hx0)
  have hf1 : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ threeGeneDrift threeGeneTableMotif x 1) := by
    change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 * x 1 ^ 2 + 1) /
        (1 + (1 / 2 : ℝ) * x 0 ^ 2 + 1 * x 1 ^ 2 + 10 * x 2 ^ 2 + 1) - (2 / 5 : ℝ) * x 1)
    exact (((contDiff_const.mul (hx1.pow 2)).add contDiff_const).div hden0 hpos0).sub
      (contDiff_const.mul hx1)
  have hf2 : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ threeGeneDrift threeGeneTableMotif x 2) := by
    change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      1 * x 2 ^ 2 / (1 + 1 * x 2 ^ 2) - (2 / 5 : ℝ) * x 2)
    exact ((contDiff_const.mul (hx2.pow 2)).div hden2 hpos2).sub (contDiff_const.mul hx2)
  exact contDiff_toLp_three hf0 hf1 hf2

/-- **Symmetry breaking** between genes `x₁` and `x₂` under `threeGeneTableMotif`: at the
symmetric concentration state `(1, 1, 0)` (since `α₁ = γ₁ = 1 / 2` while `α₂ = γ₂ = 1`), the two
gene drifts take distinct values `1 / 35 ≠ 6 / 35`. -/
theorem threeGeneDrift_table_symmetry_breaking :
    threeGeneDrift threeGeneTableMotif (WithLp.toLp 2 ![1, 1, 0]) 0 = 1 / 35 ∧
      threeGeneDrift threeGeneTableMotif (WithLp.toLp 2 ![1, 1, 0]) 1 = 6 / 35 ∧
      threeGeneDrift threeGeneTableMotif (WithLp.toLp 2 ![1, 1, 0]) 0 ≠
        threeGeneDrift threeGeneTableMotif (WithLp.toLp 2 ![1, 1, 0]) 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [threeGeneTableMotif_def]

/-- Autonomous one-dimensional `x₃`-subsystem drift `f₃(u) = u² / (1 + u²) - (2 / 5) u` of
`threeGeneDrift threeGeneTableMotif`. -/
noncomputable def threeGeneX3Subsystem (u : ℝ) : ℝ :=
  u ^ 2 / (1 + u ^ 2) - (2 / 5 : ℝ) * u

/-- Definitional formula for `threeGeneX3Subsystem`. -/
theorem threeGeneX3Subsystem_def (u : ℝ) :
    threeGeneX3Subsystem u = u ^ 2 / (1 + u ^ 2) - (2 / 5 : ℝ) * u := by rfl

/-- Specialization of coordinate `2` of `threeGeneDrift threeGeneTableMotif` to
`threeGeneX3Subsystem`. -/
theorem threeGeneDrift_table_coord2_eq (x : EuclideanSpace ℝ (Fin 3)) :
    threeGeneDrift threeGeneTableMotif x 2 = threeGeneX3Subsystem (x 2) := by
  simp [threeGeneTableMotif_def, threeGeneX3Subsystem_def]

/-- Exact cubic factorization of the `x₃`-subsystem equilibria of `threeGeneTableMotif`:
`(threeGeneDrift threeGeneTableMotif x) 2 = 0` if and only if `x 2 ∈ {0, 1 / 2, 2}`. -/
theorem threeGeneDrift_table_coord2_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    threeGeneDrift threeGeneTableMotif x 2 = 0 ↔
      x 2 = 0 ∨ x 2 = 1 / 2 ∨ x 2 = 2 := by
  rw [threeGeneDrift_table_coord2_eq, threeGeneX3Subsystem_def]
  have hden : 1 + x 2 ^ 2 ≠ 0 := by linarith [sq_nonneg (x 2)]
  have hfac : x 2 ^ 2 / (1 + x 2 ^ 2) - (2 / 5 : ℝ) * x 2 =
      -(2 / 5 : ℝ) * x 2 * (x 2 - 1 / 2) * (x 2 - 2) / (1 + x 2 ^ 2) := by
    field_simp [hden]; ring
  rw [hfac, div_eq_zero_iff]
  constructor
  · rintro (hnum | hfalse)
    · rcases mul_eq_zero.mp hnum with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · rcases mul_eq_zero.mp h1 with hc | hx0
          · norm_num at hc
          · exact Or.inl hx0
        · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    · exact absurd hfalse hden
  · rintro (hx | hx | hx) <;> left <;> rw [hx] <;> ring

/-- Exact derivative formula `f₃'(u) = 2 u / (1 + u²)² - 2 / 5` for `threeGeneX3Subsystem`. -/
theorem hasDerivAt_threeGeneX3Subsystem (u : ℝ) :
    HasDerivAt threeGeneX3Subsystem (2 * u / (1 + u ^ 2) ^ 2 - 2 / 5) u := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
    exact (hasDerivAt_pow 2 u).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := hsq.const_add 1
  have hden_ne : 1 + u ^ 2 ≠ 0 := by linarith [sq_nonneg u]
  have hquot : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2)) (2 * u / (1 + u ^ 2) ^ 2) u := by
    exact (hsq.div hden hden_ne).congr_deriv (by ring)
  have hlin : HasDerivAt (fun t : ℝ ↦ (2 / 5 : ℝ) * t) (2 / 5) u := by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
    exact (hid.const_mul (2 / 5 : ℝ)).congr_deriv (by ring)
  exact HasDerivAt.sub
    (f := fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2))
    (g := fun t : ℝ ↦ (2 / 5 : ℝ) * t) hquot hlin

/-- Exact 1D linearized derivatives and bistable stability profile of `threeGeneX3Subsystem` at its
three equilibria `0` (stable, `-2 / 5 < 0`), `1 / 2` (unstable threshold, `+6 / 25 > 0`), and `2`
(stable high-`x₃` inhibitory state, `-6 / 25 < 0`). -/
theorem deriv_threeGeneX3Subsystem_equilibria :
    (deriv threeGeneX3Subsystem 0 = -2 / 5 ∧ deriv threeGeneX3Subsystem 0 < 0) ∧
      (deriv threeGeneX3Subsystem (1 / 2) = 6 / 25 ∧ 0 < deriv threeGeneX3Subsystem (1 / 2)) ∧
      (deriv threeGeneX3Subsystem 2 = -6 / 25 ∧ deriv threeGeneX3Subsystem 2 < 0) := by
  have h0 := (hasDerivAt_threeGeneX3Subsystem 0).deriv
  have hhalf := (hasDerivAt_threeGeneX3Subsystem (1 / 2)).deriv
  have h2 := (hasDerivAt_threeGeneX3Subsystem 2).deriv
  exact ⟨⟨by rw [h0]; norm_num, by rw [h0]; norm_num⟩,
    ⟨by rw [hhalf]; norm_num, by rw [hhalf]; norm_num⟩,
    ⟨by rw [h2]; norm_num, by rw [h2]; norm_num⟩⟩

/-- Reduced two-dimensional **projection potential**
`Ψ_proj(x₁, x₂) = inf_{x₃ ∈ S₃} Ψ(x₁, x₂, x₃)` obtained by minimizing a three-dimensional
potential landscape `Ψ : EuclideanSpace ℝ (Fin 3) → ℝ` over `x₃ ∈ S₃`. -/
noncomputable def projectionPotential (S₃ : Set ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf ((fun x₃ : ℝ ↦ Ψ (WithLp.toLp 2 ![x 0, x 1, x₃])) '' S₃)

/-- Definitional formula for `projectionPotential`. -/
theorem projectionPotential_def (S₃ : Set ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    projectionPotential S₃ Ψ x =
      sInf ((fun x₃ : ℝ ↦ Ψ (WithLp.toLp 2 ![x 0, x 1, x₃])) '' S₃) := by rfl

@[simp, grind =]
theorem projectionPotential_apply (S₃ : Set ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    projectionPotential S₃ Ψ x =
      sInf ((fun x₃ : ℝ ↦ Ψ (WithLp.toLp 2 ![x 0, x 1, x₃])) '' S₃) := by rfl

/-- Pointwise lower-bound property `projectionPotential S₃ Ψ x ≤ Ψ(x₁, x₂, x₃)` whenever `x₃ ∈ S₃`
and the fiber image is bounded below. -/
theorem projectionPotential_le {S₃ : Set ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {x₃ : ℝ} (hx₃ : x₃ ∈ S₃)
    (hbdd : BddBelow ((fun z : ℝ ↦ Ψ (WithLp.toLp 2 ![x 0, x 1, z])) '' S₃)) :
    projectionPotential S₃ Ψ x ≤ Ψ (WithLp.toLp 2 ![x 0, x 1, x₃]) :=
  csInf_le hbdd (mem_image_of_mem _ hx₃)

/-- Attainment of the minimum (`IsLeast`) in `projectionPotential S₃ Ψ x` when `S₃` is compact and
nonempty and `Ψ` is continuous. -/
theorem isLeast_projectionPotential {S₃ : Set ℝ} (hK : IsCompact S₃) (hne : S₃.Nonempty)
    {Ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΨ : Continuous Ψ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsLeast ((fun x₃ : ℝ ↦ Ψ (WithLp.toLp 2 ![x 0, x 1, x₃])) '' S₃)
      (projectionPotential S₃ Ψ x) := by
  have hslice_cont : Continuous (fun x₃ : ℝ ↦ Ψ (WithLp.toLp 2 ![x 0, x 1, x₃])) :=
    hΨ.comp (contDiff_toLp_three (n := 1) contDiff_const contDiff_const contDiff_id).continuous
  exact (hK.image hslice_cont).isLeast_sInf (hne.image _)

/-- Pointwise monotonicity of `projectionPotential S₃` with respect to `Ψ₁ ≤ Ψ₂` on compact
nonempty fiber domains `S₃` for continuous potentials `Ψ₁`, `Ψ₂`. -/
theorem projectionPotential_mono {S₃ : Set ℝ} (hK : IsCompact S₃) (hne : S₃.Nonempty)
    {Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΨ₁ : Continuous Ψ₁) (hΨ₂ : Continuous Ψ₂)
    (hle : ∀ x₃ ∈ S₃, ∀ x : EuclideanSpace ℝ (Fin 2),
      Ψ₁ (WithLp.toLp 2 ![x 0, x 1, x₃]) ≤ Ψ₂ (WithLp.toLp 2 ![x 0, x 1, x₃]))
    (x : EuclideanSpace ℝ (Fin 2)) :
    projectionPotential S₃ Ψ₁ x ≤ projectionPotential S₃ Ψ₂ x := by
  have hleast₁ := isLeast_projectionPotential hK hne hΨ₁ x
  have hleast₂ := isLeast_projectionPotential hK hne hΨ₂ x
  obtain ⟨z, hz_mem, hz_eq⟩ := hleast₂.1
  exact (hleast₁.2 (mem_image_of_mem _ hz_mem)).trans ((hle z hz_mem x).trans_eq hz_eq)

/-- Continuity of `projectionPotential S₃ Ψ` on `EuclideanSpace ℝ (Fin 2)` for any compact `S₃` and
continuous `Ψ : EuclideanSpace ℝ (Fin 3) → ℝ`. -/
theorem continuous_projectionPotential {S₃ : Set ℝ} (hK : IsCompact S₃)
    {Ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΨ : Continuous Ψ) :
    Continuous (projectionPotential S₃ Ψ) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x x₃ ↦ Ψ (WithLp.toLp 2 ![x 0, x 1, x₃])
  have hemb : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (WithLp.toLp 2 ![p.1 0, p.1 1, p.2] : EuclideanSpace ℝ (Fin 3))) :=
    (contDiff_toLp_three (n := 1) ((contDiff_coord 0).comp contDiff_fst)
      ((contDiff_coord 1).comp contDiff_fst) contDiff_snd).continuous
  exact hK.continuous_sInf (f := f) (hΨ.comp hemb)

/-- Continuity of the reduced projection potential `projectionPotential (Set.Icc a₃ b₃) Ψ` on
`EuclideanSpace ℝ (Fin 2)` when `a₃ ≤ b₃` and `Ψ` is continuous (`a₃ ≤ b₃` also guarantees
nonemptiness and attainment of the minimum on `[a₃, b₃]`). -/
theorem continuous_projectionPotential_Icc {a₃ b₃ : ℝ} (hab : a₃ ≤ b₃)
    {Ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΨ : Continuous Ψ) :
    Continuous (projectionPotential (Set.Icc a₃ b₃) Ψ) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        IsLeast ((fun x₃ : ℝ ↦ Ψ (WithLp.toLp 2 ![x 0, x 1, x₃])) '' Set.Icc a₃ b₃)
          (projectionPotential (Set.Icc a₃ b₃) Ψ x) :=
  ⟨continuous_projectionPotential isCompact_Icc hΨ,
    isLeast_projectionPotential isCompact_Icc (nonempty_Icc.mpr hab) hΨ⟩

end ThreeGeneAndProjection

end Papers.arxiv_2607_07919
