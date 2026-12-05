module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Goncalo Oliveira, "Critical points of point charge potentials along lines", arXiv:2609.00336,
https://arxiv.org/abs/2609.00336. Original paper copyright (c) 2026 Goncalo Oliveira, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2609_00336/README.md. -/

public import Papers.arxiv_2609_00336.Defs
public import Papers.arxiv_2609_00336.Homogeneous

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Papers.arxiv_2609_00336.Harmonic

/-!
# Vanishing Order, Leading Homogeneous Taylor Polynomial, and PDE Models

Local Taylor expansion and PDE characterization for critical points `z₀ ∈ collinearDomain x` of
the collinear point-charge potential `collinearPotential q x p`:

1. Defines `Papers.arxiv_2609_00336.vanishingOrder` as the least `k ≥ 1` with nonvanishing
   `k`-th iterated Fréchet derivative, proving `2 ≤ k` at critical points and `3 ≤ k` when the
   Hessian vanishes.
2. Extracts the first nonconstant homogeneous Taylor polynomial
   `Papers.arxiv_2609_00336.taylorHomogPoly` of degree `k`, proving non-vanishing, homogeneity,
   and Taylor remainder estimates for `U`, `fderiv ℝ U`, and `fderiv ℝ (fderiv ℝ U)`.
3. Proves harmonicity off the axis (`Papers.arxiv_2609_00336.laplacian_taylorHomogPoly_eq_zero`),
   membership in `weinsteinHomogSubmodule k p` on the axis
   (`Papers.arxiv_2609_00336.taylorHomogPoly_mem_weinsteinHomogSubmodule`), and the resulting
   non-vanishing gradient and `1 - k` unit-circle mapping degree.

## Main declarations

- `Papers.arxiv_2609_00336.vanishingOrder`, `Papers.arxiv_2609_00336.vanishingOrder_def`:
  vanishing order of a planar function at a point.
- `Papers.arxiv_2609_00336.two_le_vanishingOrder_collinearPotential`,
  `Papers.arxiv_2609_00336.three_le_vanishingOrder_of_hessian_eq_zero`,
  `Papers.arxiv_2609_00336.one_le_sub_one_vanishingOrder`,
  `Papers.arxiv_2609_00336.two_le_sub_one_vanishingOrder_of_hessian_eq_zero`: lower bounds on
  `vanishingOrder` and `vanishingOrder - 1` at critical and degenerate critical points.
- `Papers.arxiv_2609_00336.multilinearToMvPoly`, `Papers.arxiv_2609_00336.taylorHomogPoly`,
  `Papers.arxiv_2609_00336.taylorHomogPoly_def`,
  `Papers.arxiv_2609_00336.collinearPotential_taylor_isBigO`: first nonconstant homogeneous
  Taylor polynomial and Taylor remainder estimate.
- `Papers.arxiv_2609_00336.laplacian_taylorHomogPoly_eq_zero`,
  `Papers.arxiv_2609_00336.taylorHomogPoly_mem_weinsteinHomogSubmodule`,
  `Papers.arxiv_2609_00336.taylorHomogPoly_mvPolyGrad_ne_zero_and_circleDegree`: PDE models and
  unit-circle gradient degree for the leading homogeneous Taylor polynomial.

## Source correspondence

Corresponds to `line_restriction.tex`, Section 2:
- `\label{eq:Taylor}`: `Papers.arxiv_2609_00336.taylorHomogPoly`,
  `Papers.arxiv_2609_00336.collinearPotential_taylor_isBigO`.
- Local Taylor and PDE analysis for `\label{prop:local-perturbation}`:
  `Papers.arxiv_2609_00336.one_le_sub_one_vanishingOrder`,
  `Papers.arxiv_2609_00336.two_le_sub_one_vanishingOrder_of_hessian_eq_zero`,
  `Papers.arxiv_2609_00336.laplacian_taylorHomogPoly_eq_zero`,
  `Papers.arxiv_2609_00336.taylorHomogPoly_mem_weinsteinHomogSubmodule`.

## Formalization Notes

None. -/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00336

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Matrix

/-! ### 1. Vanishing order at critical points -/

section VanishingOrder

/-- The vanishing order of `f : EuclideanSpace ℝ (Fin 2) → ℝ` at `z₀`: the smallest `k ≥ 1`
such that `iteratedFDeriv ℝ k f z₀ ≠ 0` (and `0` if all higher derivatives vanish). -/
def vanishingOrder (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ iteratedFDeriv ℝ k f z₀ ≠ 0}

/-- Definitional unfolding of `vanishingOrder`. -/
theorem vanishingOrder_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    vanishingOrder f z₀ = sInf {k : ℕ | 1 ≤ k ∧ iteratedFDeriv ℝ k f z₀ ≠ 0} := rfl

private lemma exists_pos_iteratedFDeriv_ne_zero_of_analyticAt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hf : AnalyticAt ℝ f z₀)
    (hnc : ¬ (f =ᶠ[𝓝 z₀] fun _ ↦ f z₀)) :
    ∃ k : ℕ, 1 ≤ k ∧ iteratedFDeriv ℝ k f z₀ ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨ps, r, hball⟩ := hf
  have hzero : ∀ n ≥ 1, ∀ y : EuclideanSpace ℝ (Fin 2), ps n (fun _ ↦ y) = 0 := fun n hn y ↦ by
    have hsmul : (Nat.factorial n : ℝ) * ps n (fun _ ↦ y) = 0 := by
      simpa [h n hn, smul_eq_mul] using hball.factorial_smul y n
    exact (mul_eq_zero.mp hsmul).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hev : f =ᶠ[𝓝 z₀] fun _ ↦ f z₀ := by
    obtain ⟨r', hr'0, hr'lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hball.r_pos
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball z₀ r',
      Metric.ball_mem_nhds z₀ (mod_cast hr'0 : (0 : ℝ) < r'), fun z hz ↦ ?_⟩
    have hlt : ‖z - z₀‖ < (r' : ℝ) := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hlt' : ‖z - z₀‖₊ < r' := NNReal.coe_lt_coe.mp (by simpa [coe_nnNorm] using hlt)
    have hy : z - z₀ ∈ Metric.eball (0 : EuclideanSpace ℝ (Fin 2)) r := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact (ENNReal.coe_lt_coe.mpr hlt').trans hr'lt
    have hs1 := hball.hasSum hy
    rw [add_sub_cancel] at hs1
    have hs2 : HasSum (fun n ↦ ps n (fun _ ↦ z - z₀)) (f z₀) := by
      rw [← show ps 0 (fun _ ↦ z - z₀) = f z₀ by simpa using hball.coeff_zero (fun _ ↦ z - z₀)]
      exact hasSum_single 0 fun n hn ↦ hzero n (Nat.one_le_iff_ne_zero.mpr hn) (z - z₀)
    exact hs1.unique hs2
  exact hnc hev

private lemma one_le_vanishingOrder_collinearPotential {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) :
    1 ≤ vanishingOrder (collinearPotential q x p) z₀ ∧
      iteratedFDeriv ℝ (vanishingOrder (collinearPotential q x p) z₀)
        (collinearPotential q x p) z₀ ≠ 0 ∧
      ∀ j : ℕ, 1 ≤ j → j < vanishingOrder (collinearPotential q x p) z₀ →
        iteratedFDeriv ℝ j (collinearPotential q x p) z₀ = 0 := by
  obtain ⟨k₀, hk₀⟩ := exists_pos_iteratedFDeriv_ne_zero_of_analyticAt
    (analyticOnNhd_collinearPotential q x p z₀ hz₀)
    (not_eventuallyEq_const_collinearPotential hm hx hq hp hz₀ _)
  have hmem := Nat.sInf_mem (⟨k₀, hk₀⟩ : ({k : ℕ | 1 ≤ k ∧
    iteratedFDeriv ℝ k (collinearPotential q x p) z₀ ≠ 0}).Nonempty)
  refine ⟨hmem.1, hmem.2, fun j hj1 hjlt ↦ ?_⟩
  by_contra hne0
  exact absurd (Nat.sInf_le (s := {k : ℕ | 1 ≤ k ∧
    iteratedFDeriv ℝ k (collinearPotential q x p) z₀ ≠ 0}) ⟨hj1, hne0⟩) (not_le_of_gt hjlt)

private lemma iteratedFDeriv_one_eq_zero_iff {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin 2)} :
    iteratedFDeriv ℝ 1 f z₀ = 0 ↔ fderiv ℝ f z₀ = 0 := by
  rw [← norm_eq_zero, norm_iteratedFDeriv_one, norm_eq_zero]

/-- Equivalence between vanishing of `Matrix.hessianMatrix f z₀` and vanishing of the second Fréchet
derivative `fderiv ℝ (fderiv ℝ f) z₀`. -/
theorem hessianMatrix_eq_zero_iff_fderiv_fderiv_eq_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Matrix.hessianMatrix f z₀ = 0 ↔ fderiv ℝ (fderiv ℝ f) z₀ = 0 := by
  constructor
  · intro h
    ext v w
    have hcoord (u : EuclideanSpace ℝ (Fin 2)) :
        u = u 0 • EuclideanSpace.single (0 : Fin 2) 1 +
          u 1 • EuclideanSpace.single (1 : Fin 2) 1 := by ext i; fin_cases i <;> simp
    have hij (i j : Fin 2) : fderiv ℝ (fderiv ℝ f) z₀
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
      rw [← Matrix.hessianMatrix_apply, h, Matrix.zero_apply]
    conv_lhs => rw [hcoord v, hcoord w]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hij, mul_zero, add_zero,
      zero_apply]
  · intro h; ext i j; rw [Matrix.hessianMatrix_apply, h]; simp

private lemma iteratedFDeriv_two_eq_zero_iff {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin 2)} :
    iteratedFDeriv ℝ 2 f z₀ = 0 ↔ fderiv ℝ (fderiv ℝ f) z₀ = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, norm_eq_zero]

/-- At any critical point `z₀ ∈ collinearDomain x` of `collinearPotential q x p`, the vanishing
order is at least `2`. -/
theorem two_le_vanishingOrder_collinearPotential {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (hcrit : fderiv ℝ (collinearPotential q x p) z₀ = 0) :
    2 ≤ vanishingOrder (collinearPotential q x p) z₀ := by
  have ⟨hk1, hk_ne, _⟩ := one_le_vanishingOrder_collinearPotential hm hx hq hp hz₀
  have hne1 : vanishingOrder (collinearPotential q x p) z₀ ≠ 1 := fun h1 ↦ by
    rw [h1] at hk_ne; exact hk_ne (iteratedFDeriv_one_eq_zero_iff.mpr hcrit)
  omega

/-- At any critical point `z₀ ∈ collinearDomain x` of `collinearPotential q x p` where the
Hessian matrix vanishes, the vanishing order is at least `3`. -/
theorem three_le_vanishingOrder_of_hessian_eq_zero {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (hcrit : fderiv ℝ (collinearPotential q x p) z₀ = 0)
    (hhess : Matrix.hessianMatrix (collinearPotential q x p) z₀ = 0) :
    3 ≤ vanishingOrder (collinearPotential q x p) z₀ := by
  have h2 := two_le_vanishingOrder_collinearPotential hm hx hq hp hz₀ hcrit
  have ⟨_, hk_ne, _⟩ := one_le_vanishingOrder_collinearPotential hm hx hq hp hz₀
  have hne2 : vanishingOrder (collinearPotential q x p) z₀ ≠ 2 := fun h2' ↦ by
    rw [h2'] at hk_ne
    exact hk_ne (iteratedFDeriv_two_eq_zero_iff.mpr
      ((hessianMatrix_eq_zero_iff_fderiv_fderiv_eq_zero _ _).mp hhess))
  omega

/-- At any critical point `z₀ ∈ collinearDomain x` of `collinearPotential q x p`,
`1 ≤ vanishingOrder (collinearPotential q x p) z₀ - 1`. -/
theorem one_le_sub_one_vanishingOrder {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (hcrit : fderiv ℝ (collinearPotential q x p) z₀ = 0) :
    1 ≤ vanishingOrder (collinearPotential q x p) z₀ - 1 := by
  have h2 := two_le_vanishingOrder_collinearPotential hm hx hq hp hz₀ hcrit
  omega

/-- At any critical point `z₀ ∈ collinearDomain x` of `collinearPotential q x p` with vanishing
Hessian, `2 ≤ vanishingOrder (collinearPotential q x p) z₀ - 1`. -/
theorem two_le_sub_one_vanishingOrder_of_hessian_eq_zero {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (hcrit : fderiv ℝ (collinearPotential q x p) z₀ = 0)
    (hhess : Matrix.hessianMatrix (collinearPotential q x p) z₀ = 0) :
    2 ≤ vanishingOrder (collinearPotential q x p) z₀ - 1 := by
  have h3 := three_le_vanishingOrder_of_hessian_eq_zero hm hx hq hp hz₀ hcrit hhess
  omega

end VanishingOrder

/-! ### 2. Homogeneous Taylor model and Taylor Big-O estimates -/

section TaylorModel

/-- Convert a `k`-multilinear functional `M` on `EuclideanSpace ℝ (Fin 2)` to the homogeneous
degree-`k` polynomial `P ∈ ℝ[X₀, X₁]` satisfying `P(a, b) = M(pt2 a b, ..., pt2 a b)`. -/
def multilinearToMvPoly {k : ℕ} (M : (EuclideanSpace ℝ (Fin 2)) [×k]→L[ℝ] ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ s : Fin k → Fin 2,
    MvPolynomial.C (M (fun i ↦ EuclideanSpace.single (s i) 1)) * ∏ i : Fin k, MvPolynomial.X (s i)

/-- Definitional unfolding of `multilinearToMvPoly`. -/
theorem multilinearToMvPoly_def {k : ℕ} (M : (EuclideanSpace ℝ (Fin 2)) [×k]→L[ℝ] ℝ) :
    multilinearToMvPoly M = ∑ s : Fin k → Fin 2,
      MvPolynomial.C (M (fun i ↦ EuclideanSpace.single (s i) 1)) *
        ∏ i : Fin k, MvPolynomial.X (s i) := rfl

private lemma eval_multilinearToMvPoly {k : ℕ}
    (M : (EuclideanSpace ℝ (Fin 2)) [×k]→L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval ![y 0, y 1] (multilinearToMvPoly M) = M (fun _ ↦ y) := by
  rw [multilinearToMvPoly_def, map_sum]
  have hvec : (fun _ : Fin k ↦ y) =
      fun _ : Fin k ↦ ∑ j : Fin 2, (![y 0, y 1] j) • EuclideanSpace.single j (1 : ℝ) := by
    ext _ i; fin_cases i <;> simp [Fin.sum_univ_two]
  rw [hvec, ContinuousMultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
    ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  ring

private lemma isHomogeneous_multilinearToMvPoly {k : ℕ}
    (M : (EuclideanSpace ℝ (Fin 2)) [×k]→L[ℝ] ℝ) :
    (multilinearToMvPoly M).IsHomogeneous k := by
  rw [multilinearToMvPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ ↦ ?_
  have hprod : (∏ i : Fin k, MvPolynomial.X (R := ℝ) (s i)).IsHomogeneous k := by
    simpa using MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin k))
      (fun i ↦ MvPolynomial.X (R := ℝ) (s i)) (fun _ ↦ 1)
      (fun i _ ↦ MvPolynomial.isHomogeneous_X ℝ (s i))
  have hC : (MvPolynomial.C (M (fun i ↦ EuclideanSpace.single (s i) 1))).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 2) _
  simpa only [zero_add] using hC.mul hprod

private lemma exists_apply_diag_ne_zero_of_symm {k : ℕ} (hk : 1 ≤ k)
    {M : (EuclideanSpace ℝ (Fin 2)) [×k]→L[ℝ] ℝ} (hM : M ≠ 0)
    (hsym : ∀ (v : Fin k → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin k)),
      M (v ∘ σ) = M v) :
    ∃ y : EuclideanSpace ℝ (Fin 2), M (fun _ ↦ y) ≠ 0 := by
  by_contra h
  push Not at h
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ M (fun _ ↦ y)) = fun _ ↦ 0 := funext h
  apply hM
  ext v
  have hdiag := ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal M 0 v
  have hdiag0 :
      (iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ (Fin 2) ↦ M (fun _ ↦ y)) 0) v = 0 := by
    rw [hfun, iteratedFDeriv_const_of_ne (by omega : k ≠ 0)]
    simp only [Pi.zero_apply, zero_apply]
  rw [hdiag0] at hdiag
  have hsum : (∑ σ : Equiv.Perm (Fin k), M (fun i ↦ v (σ i))) =
      (Nat.factorial k : ℝ) * M v := by
    have hconst : ∀ σ : Equiv.Perm (Fin k), M (fun i ↦ v (σ i)) = M v := fun σ ↦ hsym v σ
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum] at hdiag
  exact (mul_eq_zero.mp hdiag.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- First nonconstant homogeneous Taylor polynomial of `f` at `z₀`, of degree
`vanishingOrder f z₀`. -/
def taylorHomogPoly (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : MvPolynomial (Fin 2) ℝ :=
  multilinearToMvPoly ((Nat.factorial (vanishingOrder f z₀) : ℝ)⁻¹ •
    iteratedFDeriv ℝ (vanishingOrder f z₀) f z₀)

/-- Definitional unfolding of `taylorHomogPoly`. -/
theorem taylorHomogPoly_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    taylorHomogPoly f z₀ = multilinearToMvPoly ((Nat.factorial (vanishingOrder f z₀) : ℝ)⁻¹ •
      iteratedFDeriv ℝ (vanishingOrder f z₀) f z₀) := rfl

/-- `taylorHomogPoly f z₀` is homogeneous of degree `vanishingOrder f z₀`. -/
theorem isHomogeneous_taylorHomogPoly (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    (taylorHomogPoly f z₀).IsHomogeneous (vanishingOrder f z₀) :=
  isHomogeneous_multilinearToMvPoly _

/-- At any `z₀ ∈ collinearDomain x` (with `0 < m`, distinct `x`, nonzero `q`, `0 < p`), the
leading Taylor polynomial `taylorHomogPoly (collinearPotential q x p) z₀` is nonzero. -/
theorem taylorHomogPoly_ne_zero {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) :
    taylorHomogPoly (collinearPotential q x p) z₀ ≠ 0 := by
  set U := collinearPotential q x p
  set k := vanishingOrder U z₀
  set M : (EuclideanSpace ℝ (Fin 2)) [×k]→L[ℝ] ℝ :=
    (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k U z₀
  have ⟨hk1, hk_ne, _⟩ := one_le_vanishingOrder_collinearPotential hm hx hq hp hz₀
  have hM_ne : M ≠ 0 :=
    smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))) hk_ne
  have hU_cd : ContDiffAt ℝ ω U z₀ := contDiffAt_collinearPotential q x p ω hz₀
  have hM_sym : ∀ (v : Fin k → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin k)),
      M (v ∘ σ) = M v := fun v σ ↦ by
    simp only [M, smul_apply, smul_eq_mul]
    congr 1; exact hU_cd.iteratedFDeriv_comp_perm v σ
  obtain ⟨y, hy⟩ := exists_apply_diag_ne_zero_of_symm hk1 hM_ne hM_sym
  intro h0
  have hev := congrArg (MvPolynomial.eval ![y 0, y 1]) h0
  rw [taylorHomogPoly_def, eval_multilinearToMvPoly, map_zero] at hev
  exact hy hev

private lemma isBigO_pow_of_analyticAt_of_iteratedFDeriv_eq_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {h : EuclideanSpace ℝ (Fin 2) → F} (hh : AnalyticAt ℝ h 0) (N : ℕ)
    (hzero : ∀ j < N, iteratedFDeriv ℝ j h 0 = 0) :
    h =O[𝓝 0] (fun y ↦ ‖y‖ ^ N) := by
  obtain ⟨ps, hps⟩ := hh
  have hsum_zero : ∀ y : EuclideanSpace ℝ (Fin 2), ps.partialSum N y = 0 := fun y ↦ by
    rw [FormalMultilinearSeries.partialSum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨r, hr⟩ := hps
    have hsmul : (Nat.factorial j : ℝ) • ps j (fun _ ↦ y) = 0 := by
      simpa [hzero j (Finset.mem_range.mp hj), Nat.cast_smul_eq_nsmul] using hr.factorial_smul y j
    exact (smul_eq_zero.mp hsmul).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  simpa [hsum_zero] using hps.isBigO_sub_partialSum_pow N

private lemma hasFiniteFPowerSeriesOnBall_multilinear_diag {k : ℕ}
    (M : (EuclideanSpace ℝ (Fin 2)) [×k]→L[ℝ] ℝ) :
    HasFiniteFPowerSeriesOnBall (fun y ↦ M (fun _ ↦ y))
      (fun n ↦ if h : k = n then (h ▸ M) else 0) 0 (k + 1) ⊤ := by
  refine HasFiniteFPowerSeriesOnBall.mk' (fun n hn ↦ by simp [show k ≠ n by omega])
    (by simp) fun y _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))
    fun i _ hi ↦ by simp [hi.symm]]
  simp

private lemma iteratedFDeriv_multilinear_diag_lt {k j : ℕ} (hjk : j < k)
    (M : (EuclideanSpace ℝ (Fin 2)) [×k]→L[ℝ] ℝ) :
    iteratedFDeriv ℝ j (fun y ↦ M (fun _ ↦ y)) 0 = 0 := by
  ext v
  have hs := (hasFiniteFPowerSeriesOnBall_multilinear_diag M).toHasFPowerSeriesOnBall
  rw [hs.iteratedFDeriv_eq_sum_of_completeSpace v]
  simp [show k ≠ j by omega]

private lemma iteratedFDeriv_multilinear_diag_self {k : ℕ}
    {M : (EuclideanSpace ℝ (Fin 2)) [×k]→L[ℝ] ℝ}
    (hsym : ∀ (v : Fin k → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin k)),
      M (v ∘ σ) = M v) :
    iteratedFDeriv ℝ k (fun y ↦ M (fun _ ↦ y)) 0 = (Nat.factorial k : ℝ) • M := by
  ext v
  rw [ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal M 0 v]
  have hconst : ∀ σ : Equiv.Perm (Fin k), M (fun i ↦ v (σ i)) = M v := fun σ ↦ hsym v σ
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_apply, nsmul_eq_mul, smul_eq_mul]

private lemma taylor_remainder_vanishing_derivatives {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) :
    let U := collinearPotential q x p
    let k := vanishingOrder U z₀
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ U (z₀ + y) - U z₀ - MvPolynomial.eval ![y 0, y 1] (taylorHomogPoly U z₀)
    AnalyticAt ℝ g 0 ∧ ∀ j < k + 1, iteratedFDeriv ℝ j g 0 = 0 := by
  intro U k g
  set M : (EuclideanSpace ℝ (Fin 2)) [×k]→L[ℝ] ℝ :=
    (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k U z₀
  have ⟨hk1, _, hk_lt⟩ := one_le_vanishingOrder_collinearPotential hm hx hq hp hz₀
  have hU_shift_an : AnalyticAt ℝ (fun y ↦ U (z₀ + y)) 0 := by
    change AnalyticAt ℝ (fun y ↦ collinearPotential q x p (z₀ + y)) 0
    simpa [add_comm, sub_neg_eq_add] using
      (analyticOnNhd_collinearPotential q x p z₀ hz₀).comp_sub (-z₀)
  have hM_an : AnalyticAt ℝ (fun y ↦ M (fun _ ↦ y)) 0 :=
    (hasFiniteFPowerSeriesOnBall_multilinear_diag M).analyticAt
  have hg_eq : g = ((fun y ↦ U (z₀ + y)) - (fun _ ↦ U z₀)) - (fun y ↦ M (fun _ ↦ y)) := by
    ext y; simp only [g, Pi.sub_apply, taylorHomogPoly_def, eval_multilinearToMvPoly]; rfl
  refine ⟨hg_eq ▸ (hU_shift_an.sub analyticAt_const).sub hM_an, fun j hj ↦ ?_⟩
  rw [hg_eq]
  ext v
  rw [iteratedFDeriv_sub_apply ((hU_shift_an.sub analyticAt_const).contDiffAt.of_le le_top)
      (hM_an.contDiffAt.of_le le_top),
    iteratedFDeriv_sub_apply (hU_shift_an.contDiffAt.of_le le_top) contDiffAt_const]
  simp only [sub_apply, zero_apply]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have hM0 : M (fun _ ↦ 0) = 0 := M.map_coord_zero ⟨0, hk1⟩ (by simp)
    simp [hM0]
  · rw [iteratedFDeriv_const_of_ne hjpos.ne', iteratedFDeriv_comp_add_left j z₀ 0, add_zero]
    simp only [Pi.zero_apply, zero_apply, sub_zero]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
    · rw [hk_lt j hjpos hjlt, iteratedFDeriv_multilinear_diag_lt hjlt M, zero_apply, sub_self]
    · have hU_cd : ContDiffAt ℝ ω U z₀ := contDiffAt_collinearPotential q x p ω hz₀
      have hM_sym : ∀ (w : Fin k → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin k)),
          M (w ∘ σ) = M w := fun w σ ↦ by
        simp only [M, smul_apply, smul_eq_mul]; congr 1; exact hU_cd.iteratedFDeriv_comp_perm w σ
      rw [iteratedFDeriv_multilinear_diag_self hM_sym, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul, sub_self]

/-- **Taylor expansion at a point:** around `z₀ ∈ collinearDomain x`,
`U(z₀ + y) - U(z₀) - P_k(y) = O(‖y‖^(k + 1))` as `y → 0`. -/
theorem collinearPotential_taylor_isBigO {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦
      collinearPotential q x p (z₀ + y) - collinearPotential q x p z₀ -
        MvPolynomial.eval ![y 0, y 1] (taylorHomogPoly (collinearPotential q x p) z₀))
      =O[𝓝 0] (fun y ↦ ‖y‖ ^ (vanishingOrder (collinearPotential q x p) z₀ + 1)) := by
  obtain ⟨hg_an, hg_zero⟩ := taylor_remainder_vanishing_derivatives hm hx hq hp hz₀
  exact isBigO_pow_of_analyticAt_of_iteratedFDeriv_eq_zero hg_an _ hg_zero

/-- First-derivative Taylor remainder estimate `fderiv ℝ g = O(‖y‖ ^ k)` near `0`. -/
theorem fderiv_taylor_remainder_isBigO {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) :
    let U := collinearPotential q x p
    let k := vanishingOrder U z₀
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ U (z₀ + y) - U z₀ - MvPolynomial.eval ![y 0, y 1] (taylorHomogPoly U z₀)
    fderiv ℝ g =O[𝓝 0] (fun y ↦ ‖y‖ ^ k) := by
  intro U k g
  obtain ⟨hg_an, hg_zero⟩ := taylor_remainder_vanishing_derivatives hm hx hq hp hz₀
  refine isBigO_pow_of_analyticAt_of_iteratedFDeriv_eq_zero
    (AnalyticAt.fderiv hg_an) k fun j hj ↦ ?_
  have hj' : j + 1 < k + 1 := Nat.add_lt_add_right hj 1
  rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, hg_zero (j + 1) hj', norm_zero]

private lemma snd_fderiv_taylor_remainder_isBigO {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (hcrit : fderiv ℝ (collinearPotential q x p) z₀ = 0) :
    let U := collinearPotential q x p
    let k := vanishingOrder U z₀
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ U (z₀ + y) - U z₀ - MvPolynomial.eval ![y 0, y 1] (taylorHomogPoly U z₀)
    fderiv ℝ (fderiv ℝ g) =O[𝓝 0] (fun y ↦ ‖y‖ ^ (k - 1)) := by
  intro U k g
  have hk2 : 2 ≤ k := two_le_vanishingOrder_collinearPotential hm hx hq hp hz₀ hcrit
  obtain ⟨hg_an, hg_zero⟩ := taylor_remainder_vanishing_derivatives hm hx hq hp hz₀
  refine isBigO_pow_of_analyticAt_of_iteratedFDeriv_eq_zero
    (AnalyticAt.fderiv (AnalyticAt.fderiv hg_an)) (k - 1) fun j hj ↦ ?_
  have hj' : j + 2 < k + 1 := by omega
  rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv,
    hg_zero (j + 2) hj', norm_zero]

end TaylorModel

/-! ### 3. PDE characterization and circle degree of the leading Taylor polynomial -/

section TaylorPDE

private lemma hasFDerivAt_eval_mvPoly_plane (P : MvPolynomial (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval ![w 0, w 1] P)
      (MvPolynomial.eval ![y 0, y 1] (MvPolynomial.pderiv 0 P) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        MvPolynomial.eval ![y 0, y 1] (MvPolynomial.pderiv 1 P) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  induction P using MvPolynomial.induction_on with
  | C r => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const r y
  | add P Q hP hQ =>
    simp only [map_add, add_smul]
    convert hP.add hQ using 1
    ext v; simp; ring
  | mul_X P i hP =>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have hp' := (hP.mul (p0.hasFDerivAt (x := y))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ show
          MvPolynomial.eval ![w 0, w 1] (P * MvPolynomial.X 0) =
            MvPolynomial.eval ![w 0, w 1] P * p0 w by simp [p0])
      refine hp'.congr_fderiv ?_
      ext v
      simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), p0]
      ring
    · have hp' := (hP.mul (p1.hasFDerivAt (x := y))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ show
          MvPolynomial.eval ![w 0, w 1] (P * MvPolynomial.X 1) =
            MvPolynomial.eval ![w 0, w 1] P * p1 w by simp [p1])
      refine hp'.congr_fderiv ?_
      ext v
      simp [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), p1]
      ring

private lemma fderiv_eval_mvPoly_plane (P : MvPolynomial (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval ![w 0, w 1] P) y =
      MvPolynomial.eval ![y 0, y 1] (MvPolynomial.pderiv 0 P) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        MvPolynomial.eval ![y 0, y 1] (MvPolynomial.pderiv 1 P) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  (hasFDerivAt_eval_mvPoly_plane P y).fderiv

/-- Identification of the Euclidean gradient of a bivariate polynomial evaluation with
`mvPolyGrad P y`. -/
theorem gradient_eval_mvPoly_plane (P : MvPolynomial (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    complexEquivPlane.symm
      (gradient (fun w : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval ![w 0, w 1] P) y) =
        mvPolyGrad P y := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ MvPolynomial.eval ![w 0, w 1] P
  have hcomp (v : EuclideanSpace ℝ (Fin 2)) : ⟪gradient f y, v⟫_ℝ = fderiv ℝ f y v :=
    inner_gradient_left
  have h0 : gradient f y 0 = MvPolynomial.eval ![y 0, y 1] (MvPolynomial.pderiv 0 P) := by
    have hin := hcomp (pt2 1 0)
    rw [show ⟪gradient f y, pt2 1 0⟫_ℝ = gradient f y 0 from by
      conv_lhs => rw [← pt2_eta (gradient f y), inner_pt2]
      simp only [mul_one, mul_zero, add_zero],
      fderiv_eval_mvPoly_plane P y] at hin
    simpa [f] using hin
  have h1 : gradient f y 1 = MvPolynomial.eval ![y 0, y 1] (MvPolynomial.pderiv 1 P) := by
    have hin := hcomp (pt2 0 1)
    rw [show ⟪gradient f y, pt2 0 1⟫_ℝ = gradient f y 1 from by
      conv_lhs => rw [← pt2_eta (gradient f y), inner_pt2]
      simp only [mul_zero, mul_one, zero_add],
      fderiv_eval_mvPoly_plane P y] at hin
    simpa [f] using hin
  apply Complex.ext
  · rw [complexEquivPlane_symm_apply, mvPolyGrad_re]; exact h0
  · rw [complexEquivPlane_symm_apply, mvPolyGrad_im]; exact h1

private lemma hessian_eval_mvPoly_plane (P : MvPolynomial (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    Matrix.hessianMatrix
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval ![w 0, w 1] P) y i j =
      MvPolynomial.eval ![y 0, y 1] (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hfd : HasFDerivAt
      (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval ![w 0, w 1] P))
      (((MvPolynomial.eval ![y 0, y 1] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P)) • p0 +
          MvPolynomial.eval ![y 0, y 1] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 P)) •
            p1).smulRight p0) +
        ((MvPolynomial.eval ![y 0, y 1] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 P)) • p0 +
          MvPolynomial.eval ![y 0, y 1] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) •
            p1).smulRight p1)) y := by
    have h0 := (hasFDerivAt_eval_mvPoly_plane (MvPolynomial.pderiv 0 P) y).smul_const p0
    have h1 := (hasFDerivAt_eval_mvPoly_plane (MvPolynomial.pderiv 1 P) y).smul_const p1
    exact (h0.add h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ fderiv_eval_mvPoly_plane P w)
  rw [Matrix.hessianMatrix_apply, hfd.fderiv]
  fin_cases i <;> fin_cases j <;> simp [p0, p1, MvPolynomial.pderiv_comm]

/-- Neighborhood derivative identities for the Taylor remainder around `z₀ ∈ collinearDomain x`. -/
theorem taylor_remainder_eq_nhds {m : ℕ} {q x : Fin m → ℝ} {p : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ collinearDomain x) :
    let U := collinearPotential q x p
    let Pfun : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun w ↦ MvPolynomial.eval ![w 0, w 1] (taylorHomogPoly U z₀)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ U (z₀ + y) - U z₀ - Pfun y
    ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      z₀ + y ∈ collinearDomain x ∧
      fderiv ℝ g y = fderiv ℝ U (z₀ + y) - fderiv ℝ Pfun y ∧
      fderiv ℝ (fderiv ℝ g) y = fderiv ℝ (fderiv ℝ U) (z₀ + y) - fderiv ℝ (fderiv ℝ Pfun) y := by
  intro U Pfun g
  have hopen : collinearDomain x ∈ 𝓝 z₀ := (isOpen_collinearDomain x).mem_nhds hz₀
  have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ z₀ + y) 0 := by fun_prop
  have hpre : {y : EuclideanSpace ℝ (Fin 2) | z₀ + y ∈ collinearDomain x} ∈ 𝓝 0 :=
    hcont.preimage_mem_nhds (by simpa using hopen)
  have hP_cd : ContDiff ℝ ω Pfun := by
    let M : (EuclideanSpace ℝ (Fin 2)) [×vanishingOrder U z₀]→L[ℝ] ℝ :=
      (Nat.factorial (vanishingOrder U z₀) : ℝ)⁻¹ • iteratedFDeriv ℝ (vanishingOrder U z₀) U z₀
    rw [show Pfun = fun w ↦ M (fun _ ↦ w) from
      funext fun w ↦ eval_multilinearToMvPoly M w]
    exact M.contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)
  have hfg1 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ g y = fderiv ℝ U (z₀ + y) - fderiv ℝ Pfun y := by
    filter_upwards [hpre] with y hy
    have hU_has : HasFDerivAt (fun w ↦ U (z₀ + w) - U z₀) (fderiv ℝ U (z₀ + y)) y := by
      have h1 := ((contDiffAt_collinearPotential q x p 1 hy |>.differentiableAt
        one_ne_zero).hasFDerivAt.comp y ((hasFDerivAt_id y).const_add z₀)).sub_const (U z₀)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ rfl)
    exact (hU_has.sub (hP_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hfg2 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ g =ᶠ[𝓝 y] fun w ↦ fderiv ℝ U (z₀ + w) - fderiv ℝ Pfun w :=
    eventually_eventually_nhds.mpr hfg1
  filter_upwards [hpre, hfg1, hfg2] with y hy h1 h2
  refine ⟨hy, h1, ?_⟩
  have hU_has2 : HasFDerivAt (fun w ↦ fderiv ℝ U (z₀ + w))
      (fderiv ℝ (fderiv ℝ U) (z₀ + y)) y := by
    have hcomp := (((contDiffAt_collinearPotential q x p 2 hy).fderiv_right
      (m := 1) le_rfl).differentiableAt one_ne_zero |>.hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_add z₀))
    have hcomp' : HasFDerivAt (fun w ↦ fderiv ℝ U (z₀ + w))
        (fderiv ℝ (fderiv ℝ U) (z₀ + y) ∘L ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        y :=
      hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp [U])
    simpa using hcomp'
  have hP_diff2 : DifferentiableAt ℝ (fderiv ℝ Pfun) y :=
    (hP_cd.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  rw [h2.fderiv_eq, fderiv_fun_sub hU_has2.differentiableAt hP_diff2, hU_has2.fderiv]

private lemma eq_zero_of_abs_le_mul_eventually_pos {c C : ℝ}
    (h : ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → |c| ≤ C * t) : c = 0 := by
  obtain ⟨δ, hδ, hle⟩ := h
  by_contra hc
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  set C' := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  set t := min (δ / 2) (|c| / (2 * C'))
  have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos hc_pos (by positivity))
  have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have h1 : |c| ≤ C * t := hle t ht_pos ht_lt
  have h2 : C * t ≤ C' * t := mul_le_mul_of_nonneg_right (le_max_left C 1) ht_pos.le
  have h3 : C' * t ≤ C' * (|c| / (2 * C')) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hC'_pos.le
  have h4 : C' * (|c| / (2 * C')) = |c| / 2 := by field_simp [hC'_pos.ne']
  linarith

private lemma taylor_hessian_fderiv_bound {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (hcrit : fderiv ℝ (collinearPotential q x p) z₀ = 0)
    (a b : ℝ) :
    let U := collinearPotential q x p
    let k := vanishingOrder U z₀
    let P := taylorHomogPoly U z₀
    ∃ C ≥ 0, ∃ r₁ > 0, ∀ t : ℝ, 0 < t → t < r₁ → t < 1 →
      z₀ + t • pt2 a b ∈ collinearDomain x ∧
      |Matrix.hessianMatrix U (z₀ + t • pt2 a b) 0 0 +
          Matrix.hessianMatrix U (z₀ + t • pt2 a b) 1 1 -
          t ^ (k - 2) * MvPolynomial.eval ![a, b]
            (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
              MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P))| ≤ C * t ^ (k - 1) ∧
      |fderiv ℝ U (z₀ + t • pt2 a b) (pt2 0 1) -
          t ^ (k - 1) * MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 P)| ≤ C * t ^ k := by
  intro U k P
  let Pfun : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ MvPolynomial.eval ![w 0, w 1] P
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ U (z₀ + y) - U z₀ - Pfun y
  let y₀ : EuclideanSpace ℝ (Fin 2) := pt2 a b
  have hP_hom : P.IsHomogeneous k := isHomogeneous_taylorHomogPoly U z₀
  have hL_hom : (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)).IsHomogeneous (k - 2) :=
    (isHomogeneous_pderiv (isHomogeneous_pderiv hP_hom 0) 0).add
      (isHomogeneous_pderiv (isHomogeneous_pderiv hP_hom 1) 1)
  have hP1_hom : (MvPolynomial.pderiv 1 P).IsHomogeneous (k - 1) :=
    isHomogeneous_pderiv hP_hom 1
  obtain ⟨C₁, hC₁⟩ := (fderiv_taylor_remainder_isBigO hm hx hq hp hz₀).bound
  obtain ⟨C₂, hC₂⟩ := (snd_fderiv_taylor_remainder_isBigO hm hx hq hp hz₀ hcrit).bound
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp
    ((taylor_remainder_eq_nhds (q := q) (x := x) (p := p) hz₀).and (hC₁.and hC₂))
  set C := max (2 * |C₂| * ‖y₀‖ ^ (k - 1)) (|C₁| * ‖y₀‖ ^ k)
  refine ⟨C, by positivity, r₀ / (‖y₀‖ + 1), div_pos hr₀ (by positivity),
    fun t ht_pos ht_lt _ ↦ ?_⟩
  have hdist : dist (t • y₀) 0 < r₀ := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖y₀‖ < (r₀ / (‖y₀‖ + 1)) * (‖y₀‖ + 1) := by gcongr; linarith
      _ = r₀ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨⟨hdom, hfd1, hfd2⟩, hbd1, hbd2⟩ := hball hdist
  have hn_norm : ‖t • y₀‖ = t * ‖y₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), hn_norm, mul_pow] at hbd1 hbd2
  have hbd1'' : ‖fderiv ℝ g (t • y₀)‖ ≤ C₁ * (t ^ k * ‖y₀‖ ^ k) := hbd1
  have hbd2'' : ‖fderiv ℝ (fderiv ℝ g) (t • y₀)‖ ≤ C₂ * (t ^ (k - 1) * ‖y₀‖ ^ (k - 1)) := hbd2
  have hbd1' : ‖fderiv ℝ g (t • y₀)‖ ≤ |C₁| * ‖y₀‖ ^ k * t ^ k :=
    hbd1''.trans (by
      calc C₁ * (t ^ k * ‖y₀‖ ^ k) ≤ |C₁| * (t ^ k * ‖y₀‖ ^ k) :=
            mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)
        _ = |C₁| * ‖y₀‖ ^ k * t ^ k := by ring)
  have hbd2' : ‖fderiv ℝ (fderiv ℝ g) (t • y₀)‖ ≤ |C₂| * ‖y₀‖ ^ (k - 1) * t ^ (k - 1) :=
    hbd2''.trans (by
      calc C₂ * (t ^ (k - 1) * ‖y₀‖ ^ (k - 1)) ≤ |C₂| * (t ^ (k - 1) * ‖y₀‖ ^ (k - 1)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity)
        _ = |C₂| * ‖y₀‖ ^ (k - 1) * t ^ (k - 1) := by ring)
  refine ⟨hdom, ?_, ?_⟩
  · have hH_eq (i : Fin 2) : Matrix.hessianMatrix U (z₀ + t • y₀) i i =
        Matrix.hessianMatrix Pfun (t • y₀) i i +
          fderiv ℝ (fderiv ℝ g) (t • y₀) (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) := by
      rw [Matrix.hessianMatrix_apply, Matrix.hessianMatrix_apply,
        show fderiv ℝ (fderiv ℝ U) (z₀ + t • y₀) =
          fderiv ℝ (fderiv ℝ Pfun) (t • y₀) + fderiv ℝ (fderiv ℝ g) (t • y₀) by rw [hfd2]; abel]
      simp
    have hP_lap :
        Matrix.hessianMatrix Pfun (t • y₀) 0 0 + Matrix.hessianMatrix Pfun (t • y₀) 1 1 =
          t ^ (k - 2) * MvPolynomial.eval ![a, b]
            (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
              MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) := by
      rw [hessian_eval_mvPoly_plane, hessian_eval_mvPoly_plane, ← map_add]
      have hsc : (![(t • y₀) 0, (t • y₀) 1] : Fin 2 → ℝ) = ![t * a, t * b] := by
        ext i; fin_cases i <;> simp [y₀]
      rw [hsc, eval_smul_of_isHomogeneous hL_hom]
    rw [hH_eq 0, hH_eq 1, show Matrix.hessianMatrix Pfun (t • y₀) 0 0 +
        fderiv ℝ (fderiv ℝ g) (t • y₀) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        (Matrix.hessianMatrix Pfun (t • y₀) 1 1 +
        fderiv ℝ (fderiv ℝ g) (t • y₀) (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)) -
        t ^ (k - 2) * MvPolynomial.eval ![a, b]
          (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
            MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) =
        fderiv ℝ (fderiv ℝ g) (t • y₀) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        fderiv ℝ (fderiv ℝ g) (t • y₀) (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) by
      rw [← hP_lap]; ring]
    have hterm (i : Fin 2) : |fderiv ℝ (fderiv ℝ g) (t • y₀) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ (fderiv ℝ g) (t • y₀)‖ := by
      have hnorm1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        simp [PiLp.norm_single]
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hnorm1, mul_one]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hnorm1, mul_one])
    calc |fderiv ℝ (fderiv ℝ g) (t • y₀) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
          fderiv ℝ (fderiv ℝ g) (t • y₀) (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)|
        ≤ ‖fderiv ℝ (fderiv ℝ g) (t • y₀)‖ + ‖fderiv ℝ (fderiv ℝ g) (t • y₀)‖ :=
          (abs_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))
      _ ≤ (2 * |C₂| * ‖y₀‖ ^ (k - 1)) * t ^ (k - 1) := by linarith [hbd2']
      _ ≤ C * t ^ (k - 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hP_d1 : fderiv ℝ Pfun (t • y₀) (pt2 0 1) =
        t ^ (k - 1) * MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 P) := by
      rw [fderiv_eval_mvPoly_plane]
      simp only [add_apply, smul_apply, smul_eq_mul]
      change MvPolynomial.eval ![(t • y₀) 0, (t • y₀) 1] (MvPolynomial.pderiv 0 P) * (pt2 0 1) 0 +
          MvPolynomial.eval ![(t • y₀) 0, (t • y₀) 1] (MvPolynomial.pderiv 1 P) * (pt2 0 1) 1 = _
      have hsc : (![(t • y₀) 0, (t • y₀) 1] : Fin 2 → ℝ) = ![t * a, t * b] := by
        ext i; fin_cases i <;> simp [y₀]
      rw [hsc, eval_smul_of_isHomogeneous hP1_hom]
      simp
    rw [show fderiv ℝ U (z₀ + t • y₀) (pt2 0 1) =
        fderiv ℝ Pfun (t • y₀) (pt2 0 1) + fderiv ℝ g (t • y₀) (pt2 0 1) by
        rw [show fderiv ℝ U (z₀ + t • y₀) = fderiv ℝ Pfun (t • y₀) + fderiv ℝ g (t • y₀) by
          rw [hfd1]; abel]; simp,
      hP_d1, add_sub_cancel_left, ← Real.norm_eq_abs]
    have hnorm_pt : ‖pt2 0 1‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_pt2_sq]; norm_num
    calc ‖fderiv ℝ g (t • y₀) (pt2 0 1)‖
        ≤ ‖fderiv ℝ g (t • y₀)‖ * ‖pt2 0 1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ |C₁| * ‖y₀‖ ^ k * t ^ k := by rw [hnorm_pt, mul_one]; exact hbd1'
      _ ≤ C * t ^ k := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Off the charge axis (`z₀ 1 ≠ 0`), the leading homogeneous Taylor polynomial
`taylorHomogPoly (collinearPotential q x p) z₀` is harmonic. -/
theorem laplacian_taylorHomogPoly_eq_zero {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (hcrit : fderiv ℝ (collinearPotential q x p) z₀ = 0)
    (hoff : z₀ 1 ≠ 0) :
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0
        (taylorHomogPoly (collinearPotential q x p) z₀)) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1
        (taylorHomogPoly (collinearPotential q x p) z₀)) = 0 := by
  set U := collinearPotential q x p
  set k := vanishingOrder U z₀
  set P := taylorHomogPoly U z₀
  have hk2 : 2 ≤ k := two_le_vanishingOrder_collinearPotential hm hx hq hp hz₀ hcrit
  rw [laplacian_eq_zero_iff_eval]
  intro a b
  obtain ⟨C, hC, r₁, hr₁, hbd⟩ := taylor_hessian_fderiv_bound hm hx hq hp hz₀ hcrit a b
  have hb_pos : 0 < |z₀ 1| := abs_pos.mpr hoff
  set δ := min (min r₁ 1) (|z₀ 1| / (2 * (|b| + 1)))
  set L_val := MvPolynomial.eval ![a, b]
    (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P))
  set P1_val := MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 P)
  set C_tot := C + (2 * p / |z₀ 1|) * (|P1_val| + C)
  refine eq_zero_of_abs_le_mul_eventually_pos (C := C_tot)
    ⟨δ, lt_min (lt_min hr₁ zero_lt_one) (div_pos hb_pos (by positivity)), fun t ht_pos ht_lt ↦ ?_⟩
  have ht1 : t < 1 := lt_of_lt_of_le ht_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  obtain ⟨hdom, hbd_hess, hbd_fd⟩ := hbd t ht_pos
    (lt_of_lt_of_le ht_lt (le_trans (min_le_left _ _) (min_le_left _ _))) ht1
  have hzb : |t * b| < |z₀ 1| / 2 := by
    rw [abs_mul, abs_of_pos ht_pos]
    calc t * |b| ≤ t * (|b| + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      _ < (|z₀ 1| / (2 * (|b| + 1))) * (|b| + 1) := by
          gcongr; exact lt_of_lt_of_le ht_lt (min_le_right _ _)
      _ = |z₀ 1| / 2 := by field_simp [(by positivity : |b| + 1 ≠ 0)]
  have hz1_half : |z₀ 1| / 2 < |z₀ 1 + t * b| := by
    have htri := abs_sub_abs_le_abs_sub (z₀ 1) (-(t * b))
    rw [sub_neg_eq_add, abs_neg] at htri; linarith
  have hzeq : pt2 (z₀ 0 + t * a) (z₀ 1 + t * b) = z₀ + t • pt2 a b := by
    ext i; fin_cases i <;> simp
  have hpde := weinsteinPDE_collinearPotential q x p (z₀ 0 + t * a) (z₀ 1 + t * b)
    (fun h0 ↦ by rw [h0, abs_zero] at hz1_half; linarith) (by rw [hzeq]; exact hdom)
  rw [hzeq] at hpde
  have hp_bd : |p / (z₀ 1 + t * b)| ≤ 2 * p / |z₀ 1| := by
    rw [abs_div, abs_of_pos hp]
    exact (div_le_div_of_nonneg_left hp.le (half_pos hb_pos) hz1_half.le).trans_eq (by ring)
  have hfd_abs : |fderiv ℝ U (z₀ + t • pt2 a b) (pt2 0 1)| ≤ (|P1_val| + C) * t ^ (k - 1) := by
    have h1 := abs_sub_abs_le_abs_sub (fderiv ℝ U (z₀ + t • pt2 a b) (pt2 0 1))
      (t ^ (k - 1) * P1_val)
    have htk : C * t ^ k ≤ C * t ^ (k - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht_pos.le ht1.le (by omega)) hC
    have h2 : |t ^ (k - 1) * P1_val| = |P1_val| * t ^ (k - 1) := by
      rw [abs_mul, abs_of_pos (pow_pos ht_pos _), mul_comm]
    linarith
  have heq : t ^ (k - 2) * L_val =
      -(Matrix.hessianMatrix U (z₀ + t • pt2 a b) 0 0 +
          Matrix.hessianMatrix U (z₀ + t • pt2 a b) 1 1 -
          t ^ (k - 2) * L_val) -
        (p / (z₀ 1 + t * b)) * fderiv ℝ U (z₀ + t • pt2 a b) (pt2 0 1) := by linarith [hpde]
  have hkey : t ^ (k - 2) * |L_val| ≤ t ^ (k - 2) * (C_tot * t) := by
    rw [show t ^ (k - 2) * |L_val| = |t ^ (k - 2) * L_val| by
        rw [abs_mul, abs_of_pos (pow_pos ht_pos _)],
      show t ^ (k - 2) * (C_tot * t) = C_tot * t ^ (k - 1) by
        rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring, heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul]
    calc |Matrix.hessianMatrix U (z₀ + t • pt2 a b) 0 0 +
            Matrix.hessianMatrix U (z₀ + t • pt2 a b) 1 1 -
            t ^ (k - 2) * L_val| +
          |p / (z₀ 1 + t * b)| * |fderiv ℝ U (z₀ + t • pt2 a b) (pt2 0 1)|
        ≤ C * t ^ (k - 1) + (2 * p / |z₀ 1|) * ((|P1_val| + C) * t ^ (k - 1)) :=
          add_le_add hbd_hess (mul_le_mul hp_bd hfd_abs (abs_nonneg _) (by positivity))
      _ = C_tot * t ^ (k - 1) := by simp only [C_tot]; ring
  exact le_of_mul_le_mul_left hkey (pow_pos ht_pos _)

/-- On the charge axis (`z₀ 1 = 0`), the leading homogeneous Taylor polynomial
`taylorHomogPoly (collinearPotential q x p) z₀` belongs to `weinsteinHomogSubmodule k p`. -/
theorem taylorHomogPoly_mem_weinsteinHomogSubmodule {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (hcrit : fderiv ℝ (collinearPotential q x p) z₀ = 0)
    (hon : z₀ 1 = 0) :
    taylorHomogPoly (collinearPotential q x p) z₀ ∈
      weinsteinHomogSubmodule (vanishingOrder (collinearPotential q x p) z₀) p := by
  set U := collinearPotential q x p
  set k := vanishingOrder U z₀
  set P := taylorHomogPoly U z₀
  have hk2 : 2 ≤ k := two_le_vanishingOrder_collinearPotential hm hx hq hp hz₀ hcrit
  have hP_hom : P.IsHomogeneous k := isHomogeneous_taylorHomogPoly U z₀
  refine mem_weinsteinHomogSubmodule.mpr ⟨hP_hom, fun a b ↦ ?_, fun a b hb ↦ ?_⟩
  · obtain ⟨C₀, hC₀⟩ := (collinearPotential_taylor_isBigO hm hx hq hp hz₀).bound
    obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hC₀
    let y₀ : EuclideanSpace ℝ (Fin 2) := pt2 a b
    have hnorm_neg : ‖pt2 a (-b)‖ = ‖y₀‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pt2_sq, norm_pt2_sq]; ring
    set δ := r₀ / (‖y₀‖ + 1)
    suffices hdiff : MvPolynomial.eval ![a, -b] P - MvPolynomial.eval ![a, b] P = 0 from
      sub_eq_zero.mp hdiff
    refine eq_zero_of_abs_le_mul_eventually_pos
      (C := 2 * |C₀| * ‖y₀‖ ^ (k + 1)) ⟨δ, div_pos hr₀ (by positivity), fun t ht_pos ht_lt ↦ ?_⟩
    have hdist1 : dist (t • y₀) 0 < r₀ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖y₀‖ < δ * (‖y₀‖ + 1) := by gcongr; linarith
        _ = r₀ := div_mul_cancel₀ _ (by positivity)
    have hdist2 : dist (t • pt2 a (-b)) 0 < r₀ := by
      rwa [dist_zero_right, norm_smul, hnorm_neg, ← norm_smul, ← dist_zero_right]
    have hb1 := hball hdist1
    have hb2 := hball hdist2
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow] at hb1 hb2
    rw [hnorm_neg] at hb2
    have hb1'' : |U (z₀ + t • y₀) - U z₀ - MvPolynomial.eval ![(t • y₀) 0, (t • y₀) 1] P| ≤
        C₀ * (t ^ (k + 1) * ‖y₀‖ ^ (k + 1)) := hb1
    have hb2'' : |U (z₀ + t • pt2 a (-b)) - U z₀ -
          MvPolynomial.eval ![(t • pt2 a (-b)) 0, (t • pt2 a (-b)) 1] P| ≤
        C₀ * (t ^ (k + 1) * ‖y₀‖ ^ (k + 1)) := hb2
    have hU_eq : U (z₀ + t • pt2 a (-b)) = U (z₀ + t • y₀) := by
      have hz_eq : z₀ = pt2 (z₀ 0) 0 := by rw [← hon, pt2_eta]
      rw [hz_eq, pt2_smul, pt2_smul, pt2_add, pt2_add, zero_add, zero_add, mul_neg]
      dsimp only [U]; rw [collinearPotential_even_snd]
    have hP_pos : MvPolynomial.eval ![(t • y₀) 0, (t • y₀) 1] P =
        t ^ k * MvPolynomial.eval ![a, b] P := by
      have hsc : (![(t • y₀) 0, (t • y₀) 1] : Fin 2 → ℝ) = ![t * a, t * b] := by
        ext i; fin_cases i <;> simp [y₀]
      rw [hsc, eval_smul_of_isHomogeneous hP_hom]
    have hP_neg : MvPolynomial.eval ![(t • pt2 a (-b)) 0, (t • pt2 a (-b)) 1] P =
        t ^ k * MvPolynomial.eval ![a, -b] P := by
      have hsc : (![(t • pt2 a (-b)) 0, (t • pt2 a (-b)) 1] : Fin 2 → ℝ) =
          ![t * a, t * (-b)] := by ext i; fin_cases i <;> simp
      rw [hsc, eval_smul_of_isHomogeneous hP_hom]
    have hrem : t ^ k * (MvPolynomial.eval ![a, -b] P - MvPolynomial.eval ![a, b] P) =
        (U (z₀ + t • y₀) - U z₀ - MvPolynomial.eval ![(t • y₀) 0, (t • y₀) 1] P) -
          (U (z₀ + t • pt2 a (-b)) - U z₀ -
            MvPolynomial.eval ![(t • pt2 a (-b)) 0, (t • pt2 a (-b)) 1] P) := by
      rw [hU_eq, hP_pos, hP_neg]; ring
    have hkey : t ^ k * |MvPolynomial.eval ![a, -b] P - MvPolynomial.eval ![a, b] P| ≤
        t ^ k * ((2 * |C₀| * ‖y₀‖ ^ (k + 1)) * t) := by
      rw [show t ^ k * ((2 * |C₀| * ‖y₀‖ ^ (k + 1)) * t) =
          (2 * |C₀| * ‖y₀‖ ^ (k + 1)) * t ^ (k + 1) by rw [pow_succ t]; ring,
        ← abs_of_pos (pow_pos ht_pos k), ← abs_mul, hrem]
      have h1 : |U (z₀ + t • y₀) - U z₀ - MvPolynomial.eval ![(t • y₀) 0, (t • y₀) 1] P| ≤
          |C₀| * ‖y₀‖ ^ (k + 1) * t ^ (k + 1) :=
        hb1''.trans (by
          calc C₀ * (t ^ (k + 1) * ‖y₀‖ ^ (k + 1)) ≤ |C₀| * (t ^ (k + 1) * ‖y₀‖ ^ (k + 1)) :=
                mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
            _ = |C₀| * ‖y₀‖ ^ (k + 1) * t ^ (k + 1) := by ring)
      have h2 : |U (z₀ + t • pt2 a (-b)) - U z₀ -
            MvPolynomial.eval ![(t • pt2 a (-b)) 0, (t • pt2 a (-b)) 1] P| ≤
          |C₀| * ‖y₀‖ ^ (k + 1) * t ^ (k + 1) :=
        hb2''.trans (by
          calc C₀ * (t ^ (k + 1) * ‖y₀‖ ^ (k + 1)) ≤ |C₀| * (t ^ (k + 1) * ‖y₀‖ ^ (k + 1)) :=
                mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
            _ = |C₀| * ‖y₀‖ ^ (k + 1) * t ^ (k + 1) := by ring)
      exact (abs_sub _ _).trans (by linarith)
    exact le_of_mul_le_mul_left hkey (pow_pos ht_pos k)
  · obtain ⟨C, hC, r₁, hr₁, hbd⟩ := taylor_hessian_fderiv_bound hm hx hq hp hz₀ hcrit a b
    set δ := min r₁ 1
    set L_val := MvPolynomial.eval ![a, b]
      (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P))
    set P1_val := MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 P)
    set C_tot := C + (p / |b|) * C
    refine eq_zero_of_abs_le_mul_eventually_pos
      (C := C_tot) ⟨δ, lt_min hr₁ zero_lt_one, fun t ht_pos ht_lt ↦ ?_⟩
    obtain ⟨hdom, hbd_hess, hbd_fd⟩ := hbd t ht_pos (lt_of_lt_of_le ht_lt (min_le_left _ _))
      (lt_of_lt_of_le ht_lt (min_le_right _ _))
    have hbd_hess' : |Matrix.hessianMatrix U (z₀ + t • pt2 a b) 0 0 +
        Matrix.hessianMatrix U (z₀ + t • pt2 a b) 1 1 - t ^ (k - 2) * L_val| ≤ C * t ^ (k - 1) :=
      hbd_hess
    have hbd_fd' : |fderiv ℝ U (z₀ + t • pt2 a b) (pt2 0 1) - t ^ (k - 1) * P1_val| ≤ C * t ^ k :=
      hbd_fd
    have hzeq : pt2 (z₀ 0 + t * a) (t * b) = z₀ + t • pt2 a b := by
      ext i; fin_cases i <;> simp [hon]
    have hpde := weinsteinPDE_collinearPotential q x p (z₀ 0 + t * a) (t * b)
      (mul_ne_zero ht_pos.ne' hb) (by rwa [hzeq])
    rw [hzeq] at hpde
    have hp_alg : (p / (t * b)) * (t ^ (k - 1) * P1_val) = t ^ (k - 2) * ((p / b) * P1_val) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; field_simp [ht_pos.ne', hb]
    have heq : t ^ (k - 2) * (L_val + (p / b) * P1_val) =
        -(Matrix.hessianMatrix U (z₀ + t • pt2 a b) 0 0 +
            Matrix.hessianMatrix U (z₀ + t • pt2 a b) 1 1 -
            t ^ (k - 2) * L_val) -
          (p / (t * b)) * (fderiv ℝ U (z₀ + t • pt2 a b) (pt2 0 1) - t ^ (k - 1) * P1_val) := by
      linear_combination hpde - hp_alg
    have hrem2 : |(p / (t * b)) * (fderiv ℝ U (z₀ + t • pt2 a b) (pt2 0 1) -
          t ^ (k - 1) * P1_val)| ≤ (p / |b|) * C * t ^ (k - 1) := by
      rw [abs_mul, abs_div, abs_of_pos hp, abs_mul, abs_of_pos ht_pos]
      calc (p / (t * |b|)) * |fderiv ℝ U (z₀ + t • pt2 a b) (pt2 0 1) - t ^ (k - 1) * P1_val|
          ≤ (p / (t * |b|)) * (C * t ^ k) := mul_le_mul_of_nonneg_left hbd_fd' (by positivity)
        _ = (p / |b|) * C * t ^ (k - 1) := by
            nth_rw 1 [show k = (k - 1) + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm]
            rw [pow_succ]
            field_simp [ht_pos.ne', (abs_pos.mpr hb).ne']
    have hkey : t ^ (k - 2) * |L_val + (p / b) * P1_val| ≤ t ^ (k - 2) * (C_tot * t) := by
      rw [show t ^ (k - 2) * |L_val + (p / b) * P1_val| =
          |t ^ (k - 2) * (L_val + (p / b) * P1_val)| by
          rw [abs_mul, abs_of_pos (pow_pos ht_pos _)],
        show t ^ (k - 2) * (C_tot * t) = C_tot * t ^ (k - 1) by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring, heq]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      calc |Matrix.hessianMatrix U (z₀ + t • pt2 a b) 0 0 +
              Matrix.hessianMatrix U (z₀ + t • pt2 a b) 1 1 -
              t ^ (k - 2) * L_val| +
            |(p / (t * b)) * (fderiv ℝ U (z₀ + t • pt2 a b) (pt2 0 1) - t ^ (k - 1) * P1_val)|
          ≤ C * t ^ (k - 1) + (p / |b|) * C * t ^ (k - 1) := add_le_add hbd_hess' hrem2
        _ = C_tot * t ^ (k - 1) := by simp only [C_tot]; ring
    exact le_of_mul_le_mul_left hkey (pow_pos ht_pos _)

/-- At any critical point `z₀ ∈ collinearDomain x` of `collinearPotential q x p`, the gradient
of its leading Taylor polynomial vanishes nowhere off the origin and has unit-circle degree
`1 - vanishingOrder U z₀`. -/
theorem taylorHomogPoly_mvPolyGrad_ne_zero_and_circleDegree {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (hcrit : fderiv ℝ (collinearPotential q x p) z₀ = 0) :
    let U := collinearPotential q x p
    let k := vanishingOrder U z₀
    let P := taylorHomogPoly U z₀
    ∃ hgrad : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 → mvPolyGrad P y ≠ 0,
      (mvPolyUnitGrad P hgrad).circleDegree = 1 - (k : ℤ) := by
  intro U k P
  have hk2 : 2 ≤ k := two_le_vanishingOrder_collinearPotential hm hx hq hp hz₀ hcrit
  have hk1 : 1 ≤ k := by omega
  have hP_hom : P.IsHomogeneous k := isHomogeneous_taylorHomogPoly U z₀
  have hP_ne : P ≠ 0 := taylorHomogPoly_ne_zero hm hx hq hp hz₀
  by_cases hon : z₀ 1 = 0
  · have hmem := taylorHomogPoly_mem_weinsteinHomogSubmodule hm hx hq hp hz₀ hcrit hon
    have hgrad : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 → mvPolyGrad P y ≠ 0 :=
      mvPolyGrad_ne_zero_of_mem_weinsteinHomogSubmodule hk1 hp.le hmem hP_ne
    exact ⟨hgrad,
      circleDegree_mvPolyUnitGrad_of_mem_weinsteinHomogSubmodule hk1 hp.le hmem hP_ne hgrad⟩
  · have hharm := laplacian_taylorHomogPoly_eq_zero hm hx hq hp hz₀ hcrit hon
    have hgrad : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 → mvPolyGrad P y ≠ 0 :=
      mvPolyGrad_ne_zero_of_harmonic_isHomogeneous hk1 hP_hom hP_ne hharm
    exact ⟨hgrad,
      circleDegree_mvPolyUnitGrad_of_harmonic_isHomogeneous hk1 hP_hom hP_ne hharm hgrad⟩

end TaylorPDE

end Papers.arxiv_2609_00336

end
