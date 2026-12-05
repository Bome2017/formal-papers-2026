module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remi Abgrall, Yongle Liu, Mario Ricchiuto,
   "On the involution preserving properties of semi-discrete Active Flux methods on simplex",
   arXiv:2610.04349, https://arxiv.org/abs/2610.04349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Stokes
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.LobattoNodes

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Active Flux Simplicial Approximation Spaces and Unisolvency

Formalization of Section 2 and Appendix A (`\ref{app:lemma}`) of Abgrall, Liu, and Ricchiuto,
*"On the involution preserving properties of semi-discrete Active Flux methods on simplex"*
(`arXiv:2610.04349`), proved under standard Lean axioms on canonical `Mathlib` and `PaperLib`
finite-element carriers:

1. **Low-order ($k \le 2$) bubble-enriched Lagrange approximation (`\eqref{approx:pression}`)**:
   the normalized cubic bubble `normalizedTriBubble T x = 60 * triBubble T x` with boundary
   vanishing and unit cell average, bubble-corrected nodal basis functions `bubbleCorrectedBasis`
   with zero cell integral and preserved boundary interpolation, and the exact cell-average and
   boundary trace formulas for `\eqref{approx:pression}`.
2. **Higher-order Active Flux space $V_k(K)$ and degrees of freedom
   (`\eqref{linear forms}`)**:
   the moment multi-index set `afMomentIndexSet k` ($\{(0,0,0)\}$ for $k \le 2$ and
   $\{\mu \in \mathbb{N}^3 \mid |\mu| = k - 2\}$ for $k > 2$), bubble-monomial generators
   `afBubbleGenerator T μ`, the local space `afPolySpace T k = P^k(T) + b_T P^m(T)`, its exact
   dimension `3 * k + (afMomentIndexSet k).card` for all `1 ≤ k`, boundary GLL point
   evaluations `afBoundaryDoF` (`\eqref{linear form points}`), and interior barycentric moment
   functionals `afMomentDoF` (`\eqref{linear forms moment}`).
3. **Unisolvency (`\ref{lem:unisolv}` and Appendix A `\ref{app:lemma}`)**:
   `isUnisolvent_afDoFFamily` proving `Submodule.IsUnisolvent (⊤ : Submodule ℝ (afPolySpace T k))`
   for all `1 ≤ k` and every nondegenerate planar triangle `T` via GLL edge vanishing, cubic
   bubble factorization, and bubble-weighted $L^2(T)$ positive definiteness.

## Main declarations

* `Papers.arxiv_2610_04349.normalizedTriBubble`,
  `Papers.arxiv_2610_04349.bubbleCorrectedBasis`,
  `Papers.arxiv_2610_04349.inv_triArea_mul_integral_lowOrderApprox`.
* `Papers.arxiv_2610_04349.afMomentDegree`, `Papers.arxiv_2610_04349.afMomentIndexSet`,
  `Papers.arxiv_2610_04349.card_afMomentIndexSet`,
  `Papers.arxiv_2610_04349.afBubbleGenerator`, `Papers.arxiv_2610_04349.afPolySpace`,
  `Papers.arxiv_2610_04349.finrank_afPolySpace`.
* `Papers.arxiv_2610_04349.afBoundaryDoF`, `Papers.arxiv_2610_04349.afMomentDoF`,
  `Papers.arxiv_2610_04349.afDoFFamily`, `Papers.arxiv_2610_04349.isUnisolvent_afDoFFamily`.

## Source correspondence

* `paperV5.tex`:
  * Section 2, lines 182–194 (`\eqref{approx:pression}`): `normalizedTriBubble`,
    `bubbleCorrectedBasis`, `integral_bubbleCorrectedBasis`,
    `inv_triArea_mul_integral_lowOrderApprox`, `lowOrderApprox_edgeParam`.
  * Section 2.1, lines 202–245 (`\eqref{linear forms}`, `\eqref{linear form points}`,
    `\eqref{linear forms moment}`): `afMomentDegree`, `afMomentIndexSet`, `card_afMomentIndexSet`,
    `afBubbleGenerator`, `afPolySpace`, `finrank_afPolySpace`, `afBoundaryDoF`, `afMomentDoF`,
    `afDoFFamily`.
  * Lemma `\ref{lem:unisolv}` (line 246) and Appendix A `\ref{app:lemma}` (lines 783–813):
    `eq_zero_of_forall_afDoFFamily_eq_zero`, `isUnisolvent_afDoFFamily`.
  * Section 2.1, lines 263–276 and Appendix A, lines 814–828 (cubic `k = 3` dual moment basis):
    formalized in `Papers.arxiv_2610_04349.CubicDualMoments`.

## Formalization Notes

* In `paperV5.tex`, Appendix A (`\ref{app:lemma}`, lines 816–822),
  the $k = 3$ bubble-weighted moment Gram matrix $A_{ij} = |K|^{-1} \int_K b\,\lambda_i\lambda_j$
  is written with prefactor $1 / 6! = 1 / 720$ instead of
  $2 / 7! = 2 / 5040 = (2 / 7) \cdot (1 / 6!)$ (missing the simplex Jacobian factor $2 = 2!$
  and dividing by $6!$ instead of $(3 + 2 + 2)! = 7!$).
  Consequently, solving $A X = (1, 0, 0)^T$ yields $X = (900, -360, -360)^T$ rather than
  $(1800/7, -720/7, -720/7)^T$. See `cubicPaperMomentPoly_moment_ne_one`.
-/

@[expose] public section

namespace Papers.arxiv_2610_04349

open Finset MeasureTheory Set
open scoped Polynomial

/-! ### 1. Low-Order (`k ≤ 2`) Bubble-Enriched Lagrange Basis -/

section LowOrderBubble

/-- Normalized cubic bubble `φ̄(x) = 60 λ_0(x) λ_1(x) λ_2(x)` on a planar triangle `T`. -/
noncomputable def normalizedTriBubble (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  60 * FiniteElement.triBubble T x

theorem normalizedTriBubble_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    normalizedTriBubble T x = 60 * FiniteElement.triBubble T x := rfl

@[fun_prop]
theorem continuous_normalizedTriBubble (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Continuous (normalizedTriBubble T) := by
  have hb : Continuous (FiniteElement.triBubble T) := by
    rw [show FiniteElement.triBubble T = FiniteElement.barycentricMonomial T (fun _ ↦ 1) from
      funext (FiniteElement.triBubble_eq_barycentricMonomial T)]
    exact FiniteElement.continuous_barycentricMonomial T (fun _ ↦ 1)
  exact continuous_const.mul hb

/-- `normalizedTriBubble T` vanishes identically along every edge of `T`. -/
@[simp, grind =]
theorem normalizedTriBubble_edgeParam (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) (t : ℝ) :
    normalizedTriBubble T (FiniteElement.edgeParam T i t) = 0 := by
  rw [normalizedTriBubble_def, FiniteElement.triBubble_edgeParam, mul_zero]

/-- `normalizedTriBubble T` vanishes at every vertex of `T`. -/
@[simp, grind =]
theorem normalizedTriBubble_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    normalizedTriBubble T (T.points i) = 0 := by
  rw [normalizedTriBubble_def, FiniteElement.triBubble_points, mul_zero]

/-- Integral of `normalizedTriBubble T` over `T.closedSimplex` equals `triArea T`. -/
theorem integral_normalizedTriBubble (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∫ x in T.closedSimplex, normalizedTriBubble T x = FiniteElement.triArea T := by
  simp_rw [normalizedTriBubble_def]
  rw [integral_const_mul, FiniteElement.integral_triBubble]
  ring

/-- Cell average of `normalizedTriBubble T` over `T.closedSimplex` equals `1`. -/
theorem inv_triArea_mul_integral_normalizedTriBubble
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (FiniteElement.triArea T)⁻¹ * ∫ x in T.closedSimplex, normalizedTriBubble T x = 1 := by
  rw [integral_normalizedTriBubble, inv_mul_cancel₀ (FiniteElement.triArea_ne_zero T)]

/-- Zero-mean bubble-corrected Lagrange basis function
`φ_i(x) = ψ_i(x) - (|T|⁻¹ ∫_T ψ_i) φ̄(x)` (`paperV5.tex`, line 188). -/
noncomputable def bubbleCorrectedBasis (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ψ x - ((FiniteElement.triArea T)⁻¹ * ∫ y in T.closedSimplex, ψ y) * normalizedTriBubble T x

theorem bubbleCorrectedBasis_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bubbleCorrectedBasis T ψ x =
      ψ x - ((FiniteElement.triArea T)⁻¹ * ∫ y in T.closedSimplex, ψ y) *
        normalizedTriBubble T x := rfl

/-- `bubbleCorrectedBasis T ψ` preserves values of `ψ` along every edge of `T`. -/
@[simp, grind =]
theorem bubbleCorrectedBasis_edgeParam (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 3) (t : ℝ) :
    bubbleCorrectedBasis T ψ (FiniteElement.edgeParam T i t) =
      ψ (FiniteElement.edgeParam T i t) := by
  rw [bubbleCorrectedBasis_def, normalizedTriBubble_edgeParam, mul_zero, sub_zero]

/-- `bubbleCorrectedBasis T ψ` preserves nodal values of `ψ` at every vertex of `T`. -/
@[simp, grind =]
theorem bubbleCorrectedBasis_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 3) :
    bubbleCorrectedBasis T ψ (T.points i) = ψ (T.points i) := by
  rw [bubbleCorrectedBasis_def, normalizedTriBubble_points, mul_zero, sub_zero]

/-- Every bubble-corrected basis function `bubbleCorrectedBasis T ψ` has zero mass on `T`. -/
theorem integral_bubbleCorrectedBasis (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IntegrableOn ψ T.closedSimplex) :
    ∫ x in T.closedSimplex, bubbleCorrectedBasis T ψ x = 0 := by
  have hb_int : IntegrableOn (normalizedTriBubble T) T.closedSimplex :=
    (continuous_normalizedTriBubble T).continuousOn.integrableOn_compact
      T.isCompact_closedSimplex
  have hfun : (fun x ↦ bubbleCorrectedBasis T ψ x) =
      fun x ↦ ψ x - ((FiniteElement.triArea T)⁻¹ * ∫ y in T.closedSimplex, ψ y) *
        normalizedTriBubble T x := rfl
  rw [hfun, integral_sub hψ (hb_int.const_mul _), integral_const_mul,
    integral_normalizedTriBubble]
  have hA : FiniteElement.triArea T ≠ 0 := FiniteElement.triArea_ne_zero T
  calc
    (∫ x in T.closedSimplex, ψ x) -
        (FiniteElement.triArea T)⁻¹ * (∫ y in T.closedSimplex, ψ y) * FiniteElement.triArea T
      = (∫ x in T.closedSimplex, ψ x) *
          (1 - (FiniteElement.triArea T)⁻¹ * FiniteElement.triArea T) := by ring
    _ = 0 := by rw [inv_mul_cancel₀ hA, sub_self, mul_zero]

private lemma integrableOn_finset_sum_closedSimplex {ι : Type*} (s : Finset ι)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) T.closedSimplex) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) T.closedSimplex := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Boundary trace of the low-order Active Flux expansion `\eqref{approx:pression}` matches the
underlying nodal interpolant `∑ i ∈ s, u i * ψ i`. -/
theorem lowOrderApprox_edgeParam {ι : Type*} (s : Finset ι)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (u : ι → ℝ)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (uBar : ℝ) (r : Fin 3) (t : ℝ) :
    (∑ i ∈ s, u i * bubbleCorrectedBasis T (ψ i) (FiniteElement.edgeParam T r t) +
        uBar * normalizedTriBubble T (FiniteElement.edgeParam T r t)) =
      ∑ i ∈ s, u i * ψ i (FiniteElement.edgeParam T r t) := by
  simp

/-- Cell average of the low-order Active Flux expansion `\eqref{approx:pression}` recovers the
independent cell-average degree of freedom `uBar`. -/
theorem inv_triArea_mul_integral_lowOrderApprox {ι : Type*} (s : Finset ι)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (u : ι → ℝ)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hψ : ∀ i ∈ s, IntegrableOn (ψ i) T.closedSimplex) (uBar : ℝ) :
    (FiniteElement.triArea T)⁻¹ *
        ∫ x in T.closedSimplex,
          (∑ i ∈ s, u i * bubbleCorrectedBasis T (ψ i) x + uBar * normalizedTriBubble T x) =
      uBar := by
  have hb_int : IntegrableOn (normalizedTriBubble T) T.closedSimplex :=
    (continuous_normalizedTriBubble T).continuousOn.integrableOn_compact
      T.isCompact_closedSimplex
  have hterm : ∀ i ∈ s,
      IntegrableOn (fun x ↦ u i * bubbleCorrectedBasis T (ψ i) x) T.closedSimplex := fun i hi ↦
    ((hψ i hi).sub (hb_int.const_mul _)).const_mul (u i)
  have hsum_int : IntegrableOn (fun x ↦ ∑ i ∈ s, u i * bubbleCorrectedBasis T (ψ i) x)
      T.closedSimplex :=
    integrableOn_finset_sum_closedSimplex s T _ hterm
  rw [integral_add hsum_int (hb_int.const_mul uBar), integral_finsetSum s hterm,
    integral_const_mul]
  have hzero : ∑ i ∈ s, ∫ x in T.closedSimplex, u i * bubbleCorrectedBasis T (ψ i) x = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [integral_const_mul, integral_bubbleCorrectedBasis T (hψ i hi), mul_zero]
  rw [hzero, zero_add, ← mul_assoc, mul_comm (FiniteElement.triArea T)⁻¹ uBar, mul_assoc,
    inv_triArea_mul_integral_normalizedTriBubble, mul_one]

end LowOrderBubble

/-! ### 2. Higher-Order Active Flux Space `V_k(K)` and Degrees of Freedom -/

section ActiveFluxSpace

/-- Degree `m` of the bubble-multiplier polynomial space `P^m(T)`: `0` for `k ≤ 2`, and `k - 2`
for `k > 2` (`paperV5.tex`, lines 216–225). -/
def afMomentDegree (k : ℕ) : ℕ :=
  if k ≤ 2 then 0 else k - 2

theorem afMomentDegree_def (k : ℕ) : afMomentDegree k = if k ≤ 2 then 0 else k - 2 := rfl

@[simp, grind =]
theorem afMomentDegree_of_le_two {k : ℕ} (hk : k ≤ 2) : afMomentDegree k = 0 :=
  ite_eq_left_iff.mpr fun h ↦ (h hk).elim

@[simp, grind =]
theorem afMomentDegree_of_two_lt {k : ℕ} (hk : 2 < k) : afMomentDegree k = k - 2 :=
  ite_eq_right_iff.mpr fun h ↦ (Nat.not_le.mpr hk h).elim

/-- Homogeneous multi-index set `ℐ_k = {μ : Fin 3 → ℕ | ∑ i, μ i = afMomentDegree k}`
indexing the interior bubble generators and moment functionals (`paperV5.tex`, line 222). -/
def afMomentIndexSet (k : ℕ) : Finset (Fin 3 → ℕ) :=
  {μ ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (afMomentDegree k + 1)) |
    ∑ i : Fin 3, μ i = afMomentDegree k}

theorem afMomentIndexSet_def (k : ℕ) :
    afMomentIndexSet k =
      {μ ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (afMomentDegree k + 1)) |
        ∑ i : Fin 3, μ i = afMomentDegree k} := rfl

@[simp, grind =]
theorem mem_afMomentIndexSet_iff {k : ℕ} {μ : Fin 3 → ℕ} :
    μ ∈ afMomentIndexSet k ↔ ∑ i : Fin 3, μ i = afMomentDegree k := by
  rw [afMomentIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hi : μ i ≤ ∑ j : Fin 3, μ j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Bijection between `afMomentIndexSet k` and `MvPolynomial.PrincipalLattice 2 (afMomentDegree k)`
by dropping the first barycentric exponent `μ 0`. -/
private def afMomentIndexEquivPrincipalLattice (k : ℕ) :
    afMomentIndexSet k ≃ MvPolynomial.PrincipalLattice 2 (afMomentDegree k) where
  toFun μ := ⟨fun j : Fin 2 ↦ μ.1 j.succ, by
    have hsum := mem_afMomentIndexSet_iff.mp μ.2
    rw [Fin.sum_univ_succ] at hsum
    dsimp only
    omega⟩
  invFun α := ⟨Fin.cons (afMomentDegree k - ∑ j : Fin 2, α.1 j) α.1, by
    rw [mem_afMomentIndexSet_iff, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact Nat.sub_add_cancel α.2⟩
  left_inv μ := by
    ext i
    cases i using Fin.cases with
    | zero =>
      have hsum := mem_afMomentIndexSet_iff.mp μ.2
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.cons_zero]
      omega
    | succ j => rfl
  right_inv α := by
    ext j; rfl

/-- Exact cardinality `(afMomentIndexSet k).card = (2 + afMomentDegree k).choose (afMomentDegree k)`
for every `k : ℕ`. -/
theorem card_afMomentIndexSet (k : ℕ) :
    (afMomentIndexSet k).card = (2 + afMomentDegree k).choose (afMomentDegree k) := by
  rw [← Fintype.card_coe, Fintype.card_congr (afMomentIndexEquivPrincipalLattice k),
    MvPolynomial.card_principalLattice]

/-- For `k ≤ 2`, `(afMomentIndexSet k).card = 1`. -/
theorem card_afMomentIndexSet_of_le_two {k : ℕ} (hk : k ≤ 2) :
    (afMomentIndexSet k).card = 1 := by
  rw [card_afMomentIndexSet, afMomentDegree_of_le_two hk]; norm_num

/-- For `2 < k`, `(afMomentIndexSet k).card = k.choose 2`. -/
theorem card_afMomentIndexSet_of_two_lt {k : ℕ} (hk : 2 < k) :
    (afMomentIndexSet k).card = k.choose 2 := by
  rw [card_afMomentIndexSet, afMomentDegree_of_two_lt hk, show 2 + (k - 2) = k by omega]
  exact Nat.choose_symm (by omega : 2 ≤ k)

/-- Interior bubble-monomial generator `ψ_μ(x) = b_T(x) λ^μ(x)` (`paperV5.tex`, line 213). -/
noncomputable def afBubbleGenerator (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (μ : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  FiniteElement.triBubble T x * FiniteElement.barycentricMonomial T μ x

theorem afBubbleGenerator_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (μ : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    afBubbleGenerator T μ x =
      FiniteElement.triBubble T x * FiniteElement.barycentricMonomial T μ x := rfl

@[simp, grind =]
theorem afBubbleGenerator_edgeParam (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (μ : Fin 3 → ℕ) (i : Fin 3) (t : ℝ) :
    afBubbleGenerator T μ (FiniteElement.edgeParam T i t) = 0 := by
  rw [afBubbleGenerator_def, FiniteElement.triBubble_edgeParam, zero_mul]

/-- Local Active Flux polynomial space
`V_k(T) = P^k(T) + span { b_T λ^μ | μ ∈ ℐ_k }` (`paperV5.tex`, lines 233–234). -/
noncomputable def afPolySpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k ⊔
    Submodule.span ℝ (Set.range fun μ : afMomentIndexSet k ↦ afBubbleGenerator T μ.1)

theorem afPolySpace_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    afPolySpace T k =
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k ⊔
        Submodule.span ℝ (Set.range fun μ : afMomentIndexSet k ↦ afBubbleGenerator T μ.1) := rfl

private noncomputable def mulTriBubbleLM (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) where
  toFun q x := FiniteElement.triBubble T x * q x
  map_add' p q := by ext x; simp [mul_add]
  map_smul' c q := by ext x; simp [mul_left_comm]

private lemma mulTriBubbleLM_injective_on_polyFunSubmodule
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ) :
    Set.InjOn (mulTriBubbleLM T) (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m) := by
  intro p hp q hq hpq
  have hdiff : p - q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m :=
    Submodule.sub_mem _ hp hq
  have hzero : ∀ x ∈ T.openSimplex, (p - q) x = 0 := by
    intro x hx
    have hval := congrFun hpq x
    change FiniteElement.triBubble T x * p x = FiniteElement.triBubble T x * q x at hval
    have hbpos : 0 < FiniteElement.triBubble T x :=
      FiniteElement.triBubble_pos_of_mem_openSimplex hx
    exact sub_eq_zero.mpr (mul_left_cancel₀ hbpos.ne' hval)
  have hInt : (interior T.openSimplex).Nonempty := by
    rw [T.isOpen_openSimplex.interior_eq]; exact T.openSimplex_nonempty
  exact sub_eq_zero.mp (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hInt hdiff hzero)

private lemma barycentricMonomial_mem_span_homogeneous
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ) :
    ∀ (r : ℕ) (ν : Fin 3 → ℕ), ∑ i : Fin 3, ν i + r = m →
      FiniteElement.barycentricMonomial T ν ∈
        Submodule.span ℝ {f : EuclideanSpace ℝ (Fin 2) → ℝ | ∃ μ : Fin 3 → ℕ,
          ∑ i : Fin 3, μ i = m ∧ f = FiniteElement.barycentricMonomial T μ} := by
  intro r
  induction r with
  | zero =>
    intro ν hν
    exact Submodule.subset_span ⟨ν, by omega, rfl⟩
  | succ r ih =>
    intro ν hν
    have hdecomp : FiniteElement.barycentricMonomial T ν =
        FiniteElement.barycentricMonomial T (ν + Pi.single 0 1) +
          FiniteElement.barycentricMonomial T (ν + Pi.single 1 1) +
          FiniteElement.barycentricMonomial T (ν + Pi.single 2 1) := by
      ext x
      simp only [Pi.add_apply, FiniteElement.barycentricMonomial_add,
        FiniteElement.barycentricMonomial_single_one]
      have hsum := FiniteElement.sum_barycentricCoord T x
      rw [Fin.sum_univ_three] at hsum
      calc
        FiniteElement.barycentricMonomial T ν x
          = FiniteElement.barycentricMonomial T ν x *
              (FiniteElement.barycentricCoord T 0 x + FiniteElement.barycentricCoord T 1 x +
                FiniteElement.barycentricCoord T 2 x) := by rw [hsum, mul_one]
        _ = _ := by ring
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine ih _ ?_
      simp [Fin.sum_univ_three] at hν ⊢; omega
    · refine ih _ ?_
      simp [Fin.sum_univ_three] at hν ⊢; omega
    · refine ih _ ?_
      simp [Fin.sum_univ_three] at hν ⊢; omega

private lemma barycentricCoord_symm_refAffineEquiv
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (y : Fin 2 → ℝ) :
    FiniteElement.barycentricCoord T 0 (T.refAffineEquiv finrank_euclideanSpace_fin y) = y 0 ∧
      FiniteElement.barycentricCoord T 1 (T.refAffineEquiv finrank_euclideanSpace_fin y) = y 1 ∧
      FiniteElement.barycentricCoord T 2 (T.refAffineEquiv finrank_euclideanSpace_fin y) =
        1 - y 0 - y 1 := by
  have hx := T.refAffineEquiv_apply_eq_barycentric finrank_euclideanSpace_fin y
  let w : Fin 3 → ℝ := Fin.snoc y (1 - ∑ j : Fin 2, y j)
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel, w]
  have hx_aff : T.refAffineEquiv finrank_euclideanSpace_fin y =
      Finset.univ.affineCombination ℝ (FiniteElement.simplexAffineBasis T) w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_castSucc]
    simp only [FiniteElement.simplexAffineBasis_apply, Fin.snoc_castSucc, Fin.snoc_last, w]
    rw [add_comm]
    exact hx
  have hcoord (i : Fin 3) :
      FiniteElement.barycentricCoord T i (T.refAffineEquiv finrank_euclideanSpace_fin y) = w i := by
    rw [FiniteElement.barycentricCoord_def, hx_aff]
    exact (FiniteElement.simplexAffineBasis T).coord_apply_combination_of_mem
      (Finset.mem_univ i) hw_sum
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoord 0]
    dsimp only [w]
    rw [show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl, Fin.snoc_castSucc]
  · rw [hcoord 1]
    dsimp only [w]
    rw [show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl, Fin.snoc_castSucc]
  · rw [hcoord 2]
    dsimp only [w]
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last, Fin.sum_univ_two]
    ring

/-- Degree-`m` homogeneous barycentric monomials on a planar triangle `T` span
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m`. -/
theorem span_homogeneous_barycentricMonomial_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ) :
    Submodule.span ℝ {f : EuclideanSpace ℝ (Fin 2) → ℝ | ∃ μ : Fin 3 → ℕ,
        ∑ i : Fin 3, μ i = m ∧ f = FiniteElement.barycentricMonomial T μ} =
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨μ, hμ, rfl⟩
    exact FiniteElement.barycentricMonomial_mem_polyFunSubmodule T (le_of_eq hμ)
  · intro f hf
    let e := (T.refAffineEquiv finrank_euclideanSpace_fin).symm
    obtain ⟨p, hp, hfp⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hf
    have hf_sum : f = ∑ s ∈ p.support,
        p.coeff s • FiniteElement.barycentricMonomial T
          (Fin.snoc (fun j : Fin 2 ↦ s j) 0) := by
      ext x
      rw [hfp x]
      conv_lhs => rw [p.as_sum]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul,
        FiniteElement.barycentricMonomial_def, Fin.prod_univ_three]
      have hx_eq : T.refAffineEquiv finrank_euclideanSpace_fin (e x) = x :=
        (T.refAffineEquiv finrank_euclideanSpace_fin).apply_symm_apply x
      have hb := barycentricCoord_symm_refAffineEquiv T (e x)
      rw [hx_eq] at hb
      have hs0 : (Fin.snoc (fun j : Fin 2 ↦ s j) 0 : Fin 3 → ℕ) 0 = s 0 := by
        rw [show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl, Fin.snoc_castSucc]
      have hs1 : (Fin.snoc (fun j : Fin 2 ↦ s j) 0 : Fin 3 → ℕ) 1 = s 1 := by
        rw [show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl, Fin.snoc_castSucc]
      have hs2 : (Fin.snoc (fun j : Fin 2 ↦ s j) 0 : Fin 3 → ℕ) 2 = 0 := by
        rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
      rw [hs0, hs1, hs2, hb.1, hb.2.1, hb.2.2, pow_zero, mul_one]
    rw [hf_sum]
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
    have hs_deg : ∑ j : Fin 2, s j ≤ m := by
      have hm := (MvPolynomial.mem_restrictTotalDegree (Fin 2) m p).mp hp
      have hle := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
      exact hle.trans hm
    refine barycentricMonomial_mem_span_homogeneous T m (m - ∑ j : Fin 2, s j) _ ?_
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, add_zero]
    omega

private lemma span_afBubbleGenerator_eq_map
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Submodule.span ℝ (Set.range fun μ : afMomentIndexSet k ↦ afBubbleGenerator T μ.1) =
      (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) (afMomentDegree k)).map
        (mulTriBubbleLM T) := by
  have hrange : (Set.range fun μ : afMomentIndexSet k ↦ afBubbleGenerator T μ.1) =
      (mulTriBubbleLM T) '' {f : EuclideanSpace ℝ (Fin 2) → ℝ | ∃ μ : Fin 3 → ℕ,
        ∑ i : Fin 3, μ i = afMomentDegree k ∧ f = FiniteElement.barycentricMonomial T μ} := by
    ext g
    simp only [Set.mem_range, Subtype.exists, mem_afMomentIndexSet_iff, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨FiniteElement.barycentricMonomial T μ, ⟨μ, hμ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
      exact ⟨μ, hμ, rfl⟩
  rw [hrange, ← Submodule.map_span, span_homogeneous_barycentricMonomial_eq]

private lemma totalDegree_X_zero_mul {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) :
    (MvPolynomial.X 0 * P).totalDegree = P.totalDegree + 1 := by
  apply le_antisymm
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
    omega
  · obtain ⟨s, hs, hs_deg⟩ :=
      Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP)
        fun u : Fin 2 →₀ ℕ ↦ u.sum fun _ e ↦ e
    have hs'_mem : Finsupp.single (0 : Fin 2) 1 + s ∈ (MvPolynomial.X 0 * P).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul]
      exact MvPolynomial.mem_support_iff.mp hs
    have hle := MvPolynomial.le_totalDegree hs'_mem
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      at hle
    rw [MvPolynomial.totalDegree, hs_deg]
    omega

private noncomputable def swapVarsAlgEquiv :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)

private lemma swapVarsAlgEquiv_symm_apply (P : MvPolynomial (Fin 2) ℝ) :
    swapVarsAlgEquiv.symm P = swapVarsAlgEquiv P := rfl

private lemma swapVarsAlgEquiv_totalDegree_le (P : MvPolynomial (Fin 2) ℝ) :
    (swapVarsAlgEquiv P).totalDegree ≤ P.totalDegree := by
  have hmem : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ P.totalDegree :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) P.totalDegree P).mpr le_rfl
  have hX : ∀ i : Fin 2, (MvPolynomial.X (Equiv.swap (0 : Fin 2) 1 i) :
      MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_X _).le
  have hdeg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) P.totalDegree _).mp
    (MvPolynomial.aeval_mem_restrictTotalDegree hX hmem)
  rwa [swapVarsAlgEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_eq_aeval]

private lemma totalDegree_X_one_mul {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) :
    (MvPolynomial.X 1 * P).totalDegree = P.totalDegree + 1 := by
  apply le_antisymm
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
    omega
  · have hswapP : swapVarsAlgEquiv P ≠ 0 := fun h0 ↦ hP (by
      have h := congrArg swapVarsAlgEquiv.symm h0
      rwa [swapVarsAlgEquiv.symm_apply_apply, map_zero] at h)
    have hdeg0 := totalDegree_X_zero_mul hswapP
    have hmap : swapVarsAlgEquiv (MvPolynomial.X 1 * P) =
        MvPolynomial.X 0 * swapVarsAlgEquiv P := by
      simp [swapVarsAlgEquiv]
    have hle1 : (swapVarsAlgEquiv (MvPolynomial.X 1 * P)).totalDegree ≤
        (MvPolynomial.X 1 * P).totalDegree := swapVarsAlgEquiv_totalDegree_le _
    have hle2 : P.totalDegree ≤ (swapVarsAlgEquiv P).totalDegree := by
      have h := swapVarsAlgEquiv_totalDegree_le (swapVarsAlgEquiv P)
      rwa [← swapVarsAlgEquiv_symm_apply, swapVarsAlgEquiv.symm_apply_apply] at h
    rw [hmap, hdeg0] at hle1
    omega

private noncomputable def flipZeroAlgEquiv :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![1 - MvPolynomial.X 0 - MvPolynomial.X 1,
    MvPolynomial.X 1]
  have hinv : (MvPolynomial.aeval f).comp (MvPolynomial.aeval f) =
      AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [f]; ring
    · simp [f]
  AlgEquiv.ofAlgHom (MvPolynomial.aeval f) (MvPolynomial.aeval f) hinv hinv

private lemma flipZeroAlgEquiv_symm_apply (P : MvPolynomial (Fin 2) ℝ) :
    flipZeroAlgEquiv.symm P = flipZeroAlgEquiv P := rfl

private lemma flipZeroAlgEquiv_totalDegree_le (P : MvPolynomial (Fin 2) ℝ) :
    (flipZeroAlgEquiv P).totalDegree ≤ P.totalDegree := by
  have hmem : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ P.totalDegree :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) P.totalDegree P).mpr le_rfl
  have hf : ∀ i : Fin 2,
      (![1 - MvPolynomial.X 0 - MvPolynomial.X 1, MvPolynomial.X 1] i :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := fun i ↦ by
    fin_cases i
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (MvPolynomial.totalDegree_X 1).le)
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (MvPolynomial.totalDegree_X 0).le)
      rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1
    · exact (MvPolynomial.totalDegree_X 1).le
  exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) P.totalDegree _).mp
    (MvPolynomial.aeval_mem_restrictTotalDegree hf hmem)

private lemma totalDegree_one_sub_X_mul {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) :
    ((1 - MvPolynomial.X 0 - MvPolynomial.X 1) * P).totalDegree = P.totalDegree + 1 := by
  apply le_antisymm
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 :
        (1 - MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree
          ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (MvPolynomial.totalDegree_X 1).le)
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (MvPolynomial.totalDegree_X 0).le)
      rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1
    omega
  · have hflipP : flipZeroAlgEquiv P ≠ 0 := fun h0 ↦ hP (by
      have h := congrArg flipZeroAlgEquiv.symm h0
      rwa [flipZeroAlgEquiv.symm_apply_apply, map_zero] at h)
    have hdeg0 := totalDegree_X_zero_mul hflipP
    have hmap : flipZeroAlgEquiv ((1 - MvPolynomial.X 0 - MvPolynomial.X 1) * P) =
        MvPolynomial.X 0 * flipZeroAlgEquiv P := by
      rw [map_mul]
      congr 1
      dsimp only [flipZeroAlgEquiv]
      simp; ring
    have hle1 : (flipZeroAlgEquiv ((1 - MvPolynomial.X 0 - MvPolynomial.X 1) * P)).totalDegree ≤
        ((1 - MvPolynomial.X 0 - MvPolynomial.X 1) * P).totalDegree :=
      flipZeroAlgEquiv_totalDegree_le _
    have hle2 : P.totalDegree ≤ (flipZeroAlgEquiv P).totalDegree := by
      have h := flipZeroAlgEquiv_totalDegree_le (flipZeroAlgEquiv P)
      rwa [← flipZeroAlgEquiv_symm_apply, flipZeroAlgEquiv.symm_apply_apply] at h
    rw [hmap, hdeg0] at hle1
    omega

private lemma degree_bound_of_triBubble_mul_mem
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {k m : ℕ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m)
    (hmul : (fun x ↦ FiniteElement.triBubble T x * q x) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) :
    (k < 3 → q = 0) ∧
      (3 ≤ k → q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) (k - 3)) := by
  let e := (T.refAffineEquiv finrank_euclideanSpace_fin).symm
  obtain ⟨Q, _, hQ_eval⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hq
  obtain ⟨R, hR, hR_eval⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hmul
  have hb_eval : ∀ y : Fin 2 → ℝ,
      FiniteElement.triBubble T (e.symm y) =
        MvPolynomial.eval y ((1 - MvPolynomial.X 0 - MvPolynomial.X 1) *
          MvPolynomial.X 0 * MvPolynomial.X 1) := fun y ↦ by
    change FiniteElement.triBubble T (T.refAffineEquiv finrank_euclideanSpace_fin y) = _
    rw [FiniteElement.triBubble_def]
    have hb := barycentricCoord_symm_refAffineEquiv T y
    rw [hb.1, hb.2.1, hb.2.2]
    simp; ring
  have hpoly_eq : (1 - MvPolynomial.X 0 - MvPolynomial.X 1) *
      MvPolynomial.X 0 * MvPolynomial.X 1 * Q = R := by
    apply MvPolynomial.evalFunLM_injective e
    ext x
    simp only [MvPolynomial.evalFunLM_apply, map_mul, ← hQ_eval x, ← hR_eval x]
    have hb := hb_eval (e x)
    rw [e.symm_apply_apply] at hb
    simp only [map_mul] at hb
    rw [← hb]
  by_cases hQ0 : Q = 0
  · have hq0 : q = 0 := by ext x; rw [hQ_eval x, hQ0, map_zero]; rfl
    exact ⟨fun _ ↦ hq0, fun _ ↦ hq0 ▸ Submodule.zero_mem _⟩
  · have hX1Q : MvPolynomial.X 1 * Q ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) hQ0
    have hX01Q : MvPolynomial.X 0 * (MvPolynomial.X 1 * Q) ≠ 0 :=
      mul_ne_zero (MvPolynomial.X_ne_zero _) hX1Q
    have hdeg_prod : R.totalDegree = Q.totalDegree + 3 := by
      rw [← hpoly_eq,
        show (1 - MvPolynomial.X 0 - MvPolynomial.X 1) * MvPolynomial.X 0 * MvPolynomial.X 1 * Q =
          (1 - MvPolynomial.X 0 - MvPolynomial.X 1) * (MvPolynomial.X 0 * (MvPolynomial.X 1 * Q))
          from by ring,
        totalDegree_one_sub_X_mul hX01Q, totalDegree_X_zero_mul hX1Q, totalDegree_X_one_mul hQ0]
    have hRk : R.totalDegree ≤ k := (MvPolynomial.mem_restrictTotalDegree (Fin 2) k R).mp hR
    refine ⟨fun hk3 ↦ by omega, fun hk3 ↦ ?_⟩
    rw [Module.mem_polyFunSubmodule_iff_of_affineEquiv e]
    refine ⟨Q, (MvPolynomial.mem_restrictTotalDegree (Fin 2) (k - 3) Q).mpr (by omega), hQ_eval⟩

private lemma exists_X_zero_mul_of_eval_zero {R : MvPolynomial (Fin 2) ℝ}
    (h0 : ∀ t : ℝ, MvPolynomial.eval ![0, t] R = 0) :
    ∃ R₁ : MvPolynomial (Fin 2) ℝ, R = MvPolynomial.X 0 * R₁ := by
  classical
  have hs0 : ∀ s ∈ R.support, 1 ≤ s 0 := by
    intro s hs
    by_contra hlt
    have hs_zero : s 0 = 0 := by omega
    let P₀ : ℝ[X] := ∑ u ∈ R.support with u 0 = 0, Polynomial.monomial (u 1) (R.coeff u)
    have hP₀_eval : ∀ t : ℝ, P₀.eval t = 0 := fun t ↦ by
      rw [← h0 t]
      conv_rhs => rw [R.as_sum]
      rw [← Polynomial.coe_evalRingHom, map_sum, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with hu0
      · simp [Polynomial.eval_monomial, MvPolynomial.eval_monomial, Fin.prod_univ_two, hu0]
      · have hne : u 0 ≠ 0 := hu0
        simp [MvPolynomial.eval_monomial, Fin.prod_univ_two, zero_pow hne]
    have hP₀_zero : P₀ = 0 := Polynomial.funext fun t ↦ by rw [hP₀_eval t, Polynomial.eval_zero]
    have hcoeff_s : P₀.coeff (s 1) = R.coeff s := by
      have h1 : P₀.coeff (s 1) =
          ∑ u ∈ R.support with u 0 = 0, (Polynomial.monomial (u 1) (R.coeff u)).coeff (s 1) := by
        dsimp only [P₀]
        simp only [← Polynomial.lcoeff_apply, map_sum]
      rw [h1, Finset.sum_eq_single s]
      · simp
      · intro u hu hne
        have hu_f := Finset.mem_filter.mp hu
        have hu1 : u 1 ≠ s 1 := fun h1 ↦ hne (Finsupp.ext fun j ↦ by
          fin_cases j
          · exact hu_f.2.trans hs_zero.symm
          · exact h1)
        simp [Polynomial.coeff_monomial, hu1]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hs, hs_zero⟩) hnot
    rw [hP₀_zero, Polynomial.coeff_zero] at hcoeff_s
    exact MvPolynomial.mem_support_iff.mp hs hcoeff_s.symm
  let dec0 : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) :=
    fun s ↦ Finsupp.equivFunOnFinite.symm ![s 0 - 1, s 1]
  refine ⟨∑ s ∈ R.support, MvPolynomial.monomial (dec0 s) (R.coeff s), ?_⟩
  calc
    R = ∑ s ∈ R.support, MvPolynomial.monomial s (R.coeff s) := R.as_sum
    _ = ∑ s ∈ R.support, MvPolynomial.X 0 * MvPolynomial.monomial (dec0 s) (R.coeff s) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          congr 2
          refine Finsupp.ext fun j ↦ ?_
          have h1 := hs0 s hs
          fin_cases j
          · simp [dec0]; omega
          · simp [dec0]
    _ = MvPolynomial.X 0 * ∑ s ∈ R.support, MvPolynomial.monomial (dec0 s) (R.coeff s) := by
          rw [Finset.mul_sum]

private lemma exists_X_one_mul_of_eval_zero {R : MvPolynomial (Fin 2) ℝ}
    (h1 : ∀ t : ℝ, MvPolynomial.eval ![t, 0] R = 0) :
    ∃ R₁ : MvPolynomial (Fin 2) ℝ, R = MvPolynomial.X 1 * R₁ := by
  have h0 : ∀ t : ℝ, MvPolynomial.eval ![0, t] (swapVarsAlgEquiv R) = 0 := fun t ↦ by
    have hev : MvPolynomial.eval ![0, t] (swapVarsAlgEquiv R) = MvPolynomial.eval ![t, 0] R := by
      rw [swapVarsAlgEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
      congr 2; ext j; fin_cases j <;> simp
    rw [hev, h1 t]
  obtain ⟨S₁, hS₁⟩ := exists_X_zero_mul_of_eval_zero h0
  refine ⟨swapVarsAlgEquiv.symm S₁, ?_⟩
  have hmap := congrArg swapVarsAlgEquiv.symm hS₁
  rw [swapVarsAlgEquiv.symm_apply_apply, map_mul] at hmap
  have hX : swapVarsAlgEquiv.symm (MvPolynomial.X 0) = MvPolynomial.X 1 := by
    simp [swapVarsAlgEquiv]
  rwa [hX] at hmap

private lemma exists_one_sub_X_mul_of_eval_zero {R : MvPolynomial (Fin 2) ℝ}
    (h10 : ∀ t : ℝ, MvPolynomial.eval ![1 - t, t] R = 0) :
    ∃ R₁ : MvPolynomial (Fin 2) ℝ,
      R = (1 - MvPolynomial.X 0 - MvPolynomial.X 1) * R₁ := by
  have h0 : ∀ t : ℝ, MvPolynomial.eval ![0, t] (flipZeroAlgEquiv R) = 0 := fun t ↦ by
    have hev : MvPolynomial.eval ![0, t] (flipZeroAlgEquiv R) =
        MvPolynomial.eval ![1 - t, t] R := by
      dsimp only [flipZeroAlgEquiv]
      rw [AlgEquiv.ofAlgHom_apply, ← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
      simp_rw [MvPolynomial.aeval_eq_eval]
      congr 2; ext j; fin_cases j <;> simp
    rw [hev, h10 t]
  obtain ⟨S₁, hS₁⟩ := exists_X_zero_mul_of_eval_zero h0
  refine ⟨flipZeroAlgEquiv.symm S₁, ?_⟩
  have hmap := congrArg flipZeroAlgEquiv.symm hS₁
  rw [flipZeroAlgEquiv.symm_apply_apply, map_mul] at hmap
  have hX : flipZeroAlgEquiv.symm (MvPolynomial.X 0) =
      1 - MvPolynomial.X 0 - MvPolynomial.X 1 := by
    simp [flipZeroAlgEquiv]
  rwa [hX] at hmap

private noncomputable def mulTriBubbleEquiv
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m ≃ₗ[ℝ]
      (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m).map (mulTriBubbleLM T) :=
  LinearEquiv.ofBijective
    ((mulTriBubbleLM T).restrict fun _ hq ↦ Submodule.mem_map_of_mem hq)
    ⟨fun p q h ↦ Subtype.ext (mulTriBubbleLM_injective_on_polyFunSubmodule T m p.2 q.2
      (congrArg Subtype.val h)),
     fun z ↦ let ⟨x, hx, hxy⟩ := Submodule.mem_map.mp z.2; ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

/-- **Exact dimension of the local Active Flux space `afPolySpace T k`**:
`finrank ℝ (afPolySpace T k) = 3 * k + (afMomentIndexSet k).card` for every `1 ≤ k` and every
planar triangle `T` (`paperV5.tex`, line 202). -/
theorem finrank_afPolySpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (afPolySpace T k) = 3 * k + (afMomentIndexSet k).card := by
  let P_k : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k
  let B_m : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
    (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) (afMomentDegree k)).map
      (mulTriBubbleLM T)
  have hsp : afPolySpace T k = P_k ⊔ B_m := by
    rw [afPolySpace_def, span_afBubbleGenerator_eq_map]
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq P_k B_m
  have hfin_Pk : Module.finrank ℝ P_k = (2 + k).choose k := by
    simpa [P_k, finrank_euclideanSpace_fin] using
      Module.finrank_polyFunSubmodule (E := EuclideanSpace ℝ (Fin 2)) k
  have hfin_Bm : Module.finrank ℝ B_m = (afMomentIndexSet k).card := by
    rw [← (mulTriBubbleEquiv T (afMomentDegree k)).finrank_eq, card_afMomentIndexSet]
    simpa [finrank_euclideanSpace_fin] using
      Module.finrank_polyFunSubmodule (E := EuclideanSpace ℝ (Fin 2)) (afMomentDegree k)
  by_cases hk2 : k ≤ 2
  · have hinf : P_k ⊓ B_m = ⊥ := by
      rw [eq_bot_iff]
      rintro f ⟨hfP, hfB⟩
      obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hfB
      have hq0 := (degree_bound_of_triBubble_mul_mem hq hfP).1 (by omega)
      rw [Submodule.mem_bot]
      ext x
      simp [mulTriBubbleLM, hq0]
    rw [hsp]
    have hinf_dim : Module.finrank ℝ ↥(P_k ⊓ B_m) = 0 := by
      rw [hinf]; exact finrank_bot ℝ (EuclideanSpace ℝ (Fin 2) → ℝ)
    rw [hinf_dim, add_zero, hfin_Pk, hfin_Bm, card_afMomentIndexSet_of_le_two hk2] at hdim_sum
    rw [card_afMomentIndexSet_of_le_two hk2]
    interval_cases k <;>
      simp only [Nat.choose, Nat.reduceMul, Nat.reduceAdd, mul_one] at hdim_sum ⊢ <;>
      exact hdim_sum
  · have hk3 : 3 ≤ k := by omega
    have hinf : P_k ⊓ B_m =
        (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) (k - 3)).map
          (mulTriBubbleLM T) := by
      apply le_antisymm
      · rintro f ⟨hfP, hfB⟩
        obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hfB
        exact Submodule.mem_map_of_mem ((degree_bound_of_triBubble_mul_mem hq hfP).2 hk3)
      · rintro f hf
        obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hf
        have hk_le : k - 3 ≤ afMomentDegree k := by
          rw [afMomentDegree_of_two_lt (by omega)]; omega
        refine ⟨?_, Submodule.mem_map_of_mem (Module.polyFunSubmodule_mono hk_le hq)⟩
        change (mulTriBubbleLM T) q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k
        let e := (T.refAffineEquiv finrank_euclideanSpace_fin).symm
        obtain ⟨Q, hQ, hQ_eval⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hq
        rw [Module.mem_polyFunSubmodule_iff_of_affineEquiv e]
        let bPoly : MvPolynomial (Fin 2) ℝ :=
          (1 - MvPolynomial.X 0 - MvPolynomial.X 1) * MvPolynomial.X 0 * MvPolynomial.X 1
        refine ⟨bPoly * Q, (MvPolynomial.mem_restrictTotalDegree (Fin 2) k _).mpr ?_, fun x ↦ ?_⟩
        · have hb_deg : bPoly.totalDegree ≤ 3 := by
            have h1 :
                (1 - MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree
                  ≤ 1 := by
              refine (MvPolynomial.totalDegree_sub _ _).trans
                (max_le ?_ (MvPolynomial.totalDegree_X 1).le)
              refine (MvPolynomial.totalDegree_sub _ _).trans
                (max_le ?_ (MvPolynomial.totalDegree_X 0).le)
              rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            refine Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add h1 (MvPolynomial.totalDegree_X 0).le))
              (MvPolynomial.totalDegree_X 1).le
          have hQ_deg : Q.totalDegree ≤ k - 3 :=
            (MvPolynomial.mem_restrictTotalDegree (Fin 2) (k - 3) Q).mp hQ
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          omega
        · change FiniteElement.triBubble T x * q x = MvPolynomial.eval (e x) (bPoly * Q)
          have hx_eq : T.refAffineEquiv finrank_euclideanSpace_fin (e x) = x :=
            (T.refAffineEquiv finrank_euclideanSpace_fin).apply_symm_apply x
          have hb := barycentricCoord_symm_refAffineEquiv T (e x)
          rw [hx_eq] at hb
          rw [FiniteElement.triBubble_def, hb.1, hb.2.1, hb.2.2, hQ_eval x]
          simp only [bPoly, map_mul, map_sub, map_one, MvPolynomial.eval_X]
          ring
    have hfin_inf : Module.finrank ℝ ↥(P_k ⊓ B_m) = (k - 1).choose 2 := by
      rw [hinf, ← (mulTriBubbleEquiv T (k - 3)).finrank_eq]
      have hfin_k3 := Module.finrank_polyFunSubmodule (E := EuclideanSpace ℝ (Fin 2)) (k - 3)
      rw [finrank_euclideanSpace_fin, show 2 + (k - 3) = k - 1 by omega] at hfin_k3
      exact hfin_k3.trans (Nat.choose_symm (by omega : 2 ≤ k - 1))
    have hfin_Pk' : Module.finrank ℝ P_k = (k + 2).choose 2 := by
      rw [hfin_Pk, add_comm 2 k, Nat.choose_symm_add]
    rw [hsp]
    rw [hfin_Pk', hfin_Bm, hfin_inf, card_afMomentIndexSet_of_two_lt (by omega)] at hdim_sum
    have hpascal : k.choose 2 = (k - 1).choose 2 + (k - 1).choose 1 := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hk3
      rw [show m' + 3 - 1 = m' + 2 by omega, Nat.choose_succ_succ (m' + 2) 1]
      ring
    have hchoose_k2 : (k + 2).choose 2 = (k + 2) * (k + 1) / 2 := Nat.choose_two_right (k + 2)
    have hchoose_k : k.choose 2 = k * (k - 1) / 2 := Nat.choose_two_right k
    have hchoose_k1 : (k - 1).choose 1 = k - 1 := Nat.choose_one_right (k - 1)
    have hprod_even : 2 ∣ (k + 2) * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      · exact ⟨(2 * r + 3) * (r + 1), by ring⟩
    have hprod_k_even : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rcases r with _ | r
        · simp
        · refine ⟨(r + 1) * (2 * r + 1), ?_⟩
          have hsub : r + 1 + (r + 1) - 1 = 2 * r + 1 := by omega
          rw [hsub]; ring
      · refine ⟨(2 * r + 1) * r, ?_⟩
        have hsub : 2 * r + 1 - 1 = 2 * r := by omega
        rw [hsub]; ring
    obtain ⟨q₁, hq₁⟩ := hprod_even
    obtain ⟨q₂, hq₂⟩ := hprod_k_even
    have hdiv₁ : (k + 2) * (k + 1) / 2 = q₁ := by omega
    have hdiv₂ : k * (k - 1) / 2 = q₂ := by omega
    have hq_rel : q₁ = q₂ + 2 * k + 1 := by
      have hsq : 2 * q₁ = 2 * (q₂ + 2 * k + 1) := by
        rw [← hq₁, mul_add, mul_add, mul_add, ← hq₂]
        zify [show 1 ≤ k by omega]
        ring
      omega
    rw [hchoose_k2, hdiv₁, hpascal, hchoose_k1] at hdim_sum
    rw [card_afMomentIndexSet_of_two_lt (by omega)]
    dsimp only [P_k, B_m] at hdim_sum ⊢
    omega

instance instModuleFiniteAfPolySpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Module.Finite ℝ (afPolySpace T k) := by
  rw [afPolySpace_def, span_afBubbleGenerator_eq_map]
  infer_instance

/-- Every polynomial function in `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m` is
continuous. -/
theorem continuous_of_mem_polyFunSubmodule {m : ℕ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m) : Continuous q :=
  (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous

/-- Every element of the local Active Flux space `afPolySpace T k` is continuous. -/
theorem continuous_of_mem_afPolySpace {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {k : ℕ} {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : f ∈ afPolySpace T k) : Continuous f := by
  rw [afPolySpace_def, span_afBubbleGenerator_eq_map, Submodule.mem_sup] at hf
  obtain ⟨p, hp, g, hg, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hg
  have hp_cont : Continuous p :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
  have hq_cont : Continuous q :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous
  have hb_cont : Continuous (FiniteElement.triBubble T) := by
    rw [show FiniteElement.triBubble T = FiniteElement.barycentricMonomial T (fun _ ↦ 1) from
      funext (FiniteElement.triBubble_eq_barycentricMonomial T)]
    exact FiniteElement.continuous_barycentricMonomial T (fun _ ↦ 1)
  exact hp_cont.add (hb_cont.mul hq_cont)

/-- Boundary Gauss–Lobatto–Legendre point evaluation degree of freedom
`⟨δ_σ, p⟩ = p(σ)` (`paperV5.tex`, `\eqref{linear form points}`). -/
noncomputable def afBoundaryDoF (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (σ : FiniteElement.triBoundaryGLLSet k T) : afPolySpace T k →ₗ[ℝ] ℝ where
  toFun p := p.1 σ.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem afBoundaryDoF_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (σ : FiniteElement.triBoundaryGLLSet k T) (p : afPolySpace T k) :
    afBoundaryDoF T k σ p = p.1 σ.1 := rfl

@[simp, grind =]
theorem afBoundaryDoF_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (σ : FiniteElement.triBoundaryGLLSet k T) (p : afPolySpace T k) :
    afBoundaryDoF T k σ p = p.1 σ.1 := rfl

/-- Interior barycentric moment degree of freedom
`⟨m_μ, p⟩ = |T|⁻¹ ∫_T λ^μ(x) p(x) dx` (`paperV5.tex`, `\eqref{linear forms moment}`). -/
noncomputable def afMomentDoF (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (μ : afMomentIndexSet k) : afPolySpace T k →ₗ[ℝ] ℝ where
  toFun p := (FiniteElement.triArea T)⁻¹ *
    ∫ x in T.closedSimplex, FiniteElement.barycentricMonomial T μ.1 x * p.1 x
  map_add' p q := by
    have hp : ContinuousOn p.1 T.closedSimplex :=
      (continuous_of_mem_afPolySpace p.2).continuousOn
    have hq : ContinuousOn q.1 T.closedSimplex :=
      (continuous_of_mem_afPolySpace q.2).continuousOn
    have hm : ContinuousOn (FiniteElement.barycentricMonomial T μ.1) T.closedSimplex :=
      (FiniteElement.continuous_barycentricMonomial T μ.1).continuousOn
    have hfun : (fun x ↦ FiniteElement.barycentricMonomial T μ.1 x * (p + q).1 x) =
        fun x ↦ FiniteElement.barycentricMonomial T μ.1 x * p.1 x +
          FiniteElement.barycentricMonomial T μ.1 x * q.1 x := by
      ext x; simp only [Submodule.coe_add, Pi.add_apply]; ring
    have hint := MeasureTheory.integral_add
      (μ := MeasureTheory.volume.restrict T.closedSimplex)
      (f := fun x ↦ FiniteElement.barycentricMonomial T μ.1 x * p.1 x)
      (g := fun x ↦ FiniteElement.barycentricMonomial T μ.1 x * q.1 x)
      ((hm.mul hp).integrableOn_compact T.isCompact_closedSimplex)
      ((hm.mul hq).integrableOn_compact T.isCompact_closedSimplex)
    rw [hfun, hint, mul_add]
  map_smul' c p := by
    have hfun : (fun x ↦ FiniteElement.barycentricMonomial T μ.1 x * (c • p).1 x) =
        fun x ↦ c * (FiniteElement.barycentricMonomial T μ.1 x * p.1 x) := by
      ext x; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun, integral_const_mul, smul_eq_mul, RingHom.id_apply]
    ring

theorem afMomentDoF_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (μ : afMomentIndexSet k) (p : afPolySpace T k) :
    afMomentDoF T k μ p = (FiniteElement.triArea T)⁻¹ *
      ∫ x in T.closedSimplex, FiniteElement.barycentricMonomial T μ.1 x * p.1 x := rfl

@[simp, grind =]
theorem afMomentDoF_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (μ : afMomentIndexSet k) (p : afPolySpace T k) :
    afMomentDoF T k μ p = (FiniteElement.triArea T)⁻¹ *
      ∫ x in T.closedSimplex, FiniteElement.barycentricMonomial T μ.1 x * p.1 x := rfl

/-- Index type for the local Active Flux degrees of freedom on `T` at order `k`. -/
abbrev AFDoFIndex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Type :=
  FiniteElement.triBoundaryGLLSet k T ⊕ afMomentIndexSet k

/-- Combined Active Flux degree-of-freedom family `\eqref{linear forms}` on `afPolySpace T k`. -/
noncomputable def afDoFFamily (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    AFDoFIndex T k → (afPolySpace T k →ₗ[ℝ] ℝ) :=
  Sum.elim (afBoundaryDoF T k) (afMomentDoF T k)

theorem afDoFFamily_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    afDoFFamily T k = Sum.elim (afBoundaryDoF T k) (afMomentDoF T k) := rfl

@[simp, grind =]
theorem afDoFFamily_inl (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (σ : FiniteElement.triBoundaryGLLSet k T) :
    afDoFFamily T k (Sum.inl σ) = afBoundaryDoF T k σ := rfl

@[simp, grind =]
theorem afDoFFamily_inr (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (μ : afMomentIndexSet k) :
    afDoFFamily T k (Sum.inr μ) = afMomentDoF T k μ := rfl

end ActiveFluxSpace

/-! ### 3. Unisolvency (`\ref{lem:unisolv}` and Appendix A `\ref{app:lemma}`) -/

section Unisolvency

private lemma edgeParam_eq_lineMap (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) (t : ℝ) :
    FiniteElement.edgeParam T i t =
      AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) t := by
  rw [FiniteElement.edgeParam_def, AffineMap.lineMap_apply_module]
  fin_cases i <;> simp

private lemma continuous_mvPolynomial_eval (P : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun y : Fin 2 → ℝ ↦ MvPolynomial.eval y P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    have hfun : (fun y : Fin 2 → ℝ ↦ MvPolynomial.eval y (MvPolynomial.monomial s c)) =
        fun y ↦ c * (y 0 ^ s 0 * y 1 ^ s 1) := by
      ext y; simp [MvPolynomial.eval_monomial, Fin.prod_univ_two]
    rw [hfun]
    fun_prop
  | add p q ihp ihq =>
    have hfun : (fun y : Fin 2 → ℝ ↦ MvPolynomial.eval y (p + q)) =
        fun y ↦ MvPolynomial.eval y p + MvPolynomial.eval y q := by
      ext y; simp
    rw [hfun]
    exact ihp.add ihq

private lemma eval_aeval_mvPolynomial (lin : Fin 2 → ℝ[X]) (P : MvPolynomial (Fin 2) ℝ)
    (t : ℝ) :
    (MvPolynomial.aeval lin P).eval t = MvPolynomial.eval (fun j ↦ (lin j).eval t) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    simp [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial]
  | add p q ihp ihq =>
    simp [ihp, ihq]

private lemma eq_zero_on_edgeParam_of_forall_gll_eq_zero
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {p₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp₀ : p₀ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) (i : Fin 3)
    (hgll : ∀ j : Fin (k + 1),
      p₀ (FiniteElement.segmentGLLNode (T.points (i + 1)) (T.points (i + 2)) k j) = 0) :
    ∀ t : ℝ, p₀ (FiniteElement.edgeParam T i t) = 0 := by
  classical
  let e := (T.refAffineEquiv finrank_euclideanSpace_fin).symm
  obtain ⟨P, hP, hP_eval⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hp₀
  let a : Fin 2 → ℝ := e (T.points (i + 1))
  let b : Fin 2 → ℝ := e (T.points (i + 2))
  let lin : Fin 2 → ℝ[X] := fun j ↦
    Polynomial.C (a j) + Polynomial.C (b j - a j) * Polynomial.X
  let Q : ℝ[X] := MvPolynomial.aeval lin P
  have hQ_eval : ∀ t : ℝ, Q.eval t = p₀ (FiniteElement.edgeParam T i t) := fun t ↦ by
    have he_edge : e (FiniteElement.edgeParam T i t) = fun j : Fin 2 ↦ (lin j).eval t := by
      ext j
      rw [edgeParam_eq_lineMap]
      have hmap := e.toAffineMap.apply_lineMap (T.points (i + 1)) (T.points (i + 2)) t
      have hval := congrFun hmap j
      change e (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) t) j =
        AffineMap.lineMap (e (T.points (i + 1))) (e (T.points (i + 2))) t j at hval
      rw [hval, AffineMap.lineMap_apply_module]
      dsimp only [lin, a, b]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [hP_eval, he_edge]
    exact eval_aeval_mvPolynomial lin P t
  have hQ_deg : Q.natDegree ≤ k := by
    have hP_sum : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) := P.as_sum
    dsimp only [Q]
    rw [hP_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le k, fun s hs ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le Finset.univ fun j : Fin 2 ↦ lin j ^ s j).trans ?_
    have hlin_deg : ∀ j : Fin 2, (lin j).natDegree ≤ 1 := fun j ↦ by
      dsimp only [lin]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X]
    have hs_sum : ∑ j : Fin 2, s j ≤ k := by
      have hm := (MvPolynomial.mem_restrictTotalDegree (Fin 2) k P).mp hP
      have hle := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
      exact hle.trans hm
    calc
      ∑ j : Fin 2, (lin j ^ s j).natDegree
        ≤ ∑ j : Fin 2, s j * (lin j).natDegree :=
            Finset.sum_le_sum fun j _ ↦ Polynomial.natDegree_pow_le
      _ ≤ ∑ j : Fin 2, s j := Finset.sum_le_sum fun j _ ↦ by
            simpa only [mul_one] using Nat.mul_le_mul_left (s j) (hlin_deg j)
      _ ≤ k := hs_sum
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    let nodes : Fin (k + 1) → ℝ := Quadrature.gaussLobattoUnitNodes k
    have hroots : ∀ j : Fin (k + 1), nodes j ∈ Q.roots.toFinset := fun j ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot, hQ_eval,
        edgeParam_eq_lineMap]
      exact hgll j
    have hsub : Finset.univ.image nodes ⊆ Q.roots.toFinset := by
      intro t ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
      exact hroots j
    have hcard_ge : k + 1 ≤ Q.roots.toFinset.card := by
      calc
        k + 1 = (Finset.univ.image nodes).card := by
          rw [Finset.card_image_of_injective _ (Quadrature.injective_gaussLobattoUnitNodes k),
            Finset.card_univ, Fintype.card_fin]
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    have hcard_le : Q.roots.toFinset.card ≤ k :=
      (Multiset.toFinset_card_le Q.roots).trans ((Polynomial.card_roots' Q).trans hQ_deg)
    omega
  intro t
  rw [← hQ_eval t, hQ_zero, Polynomial.eval_zero]

private lemma exists_triBubble_mul_of_eq_zero_on_edges
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {p₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp₀ : p₀ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k)
    (hedges : ∀ (i : Fin 3) (t : ℝ), p₀ (FiniteElement.edgeParam T i t) = 0) :
    ∃ q₁ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) (afMomentDegree k),
      p₀ = fun x ↦ FiniteElement.triBubble T x * q₁ x := by
  let e := (T.refAffineEquiv finrank_euclideanSpace_fin).symm
  obtain ⟨R, _, hR_eval⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hp₀
  have hR_edge0 : ∀ t : ℝ, MvPolynomial.eval ![0, t] R = 0 := fun t ↦ by
    have hpt : e.symm ![0, t] = FiniteElement.edgeParam T 0 (1 - t) := by
      change T.refAffineEquiv finrank_euclideanSpace_fin ![0, t] =
        FiniteElement.edgeParam T 0 (1 - t)
      rw [T.refAffineEquiv_apply_eq_barycentric finrank_euclideanSpace_fin,
        Fin.sum_univ_two, FiniteElement.edgeParam_def, FiniteElement.edgeStart_zero,
        FiniteElement.edgeEnd_zero]
      simp [sub_smul, sub_sub_cancel]
      module
    have he := hR_eval (e.symm ![0, t])
    rw [e.apply_symm_apply, hpt, hedges 0 (1 - t)] at he
    exact he.symm
  obtain ⟨R₁, rfl⟩ := exists_X_zero_mul_of_eval_zero hR_edge0
  have hR_edge1 : ∀ t : ℝ, MvPolynomial.eval ![t, 0] R₁ = 0 := fun t ↦ by
    have hpt : ∀ s : ℝ, e.symm ![s, 0] = FiniteElement.edgeParam T 1 s := fun s ↦ by
      change T.refAffineEquiv finrank_euclideanSpace_fin ![s, 0] =
        FiniteElement.edgeParam T 1 s
      rw [T.refAffineEquiv_apply_eq_barycentric finrank_euclideanSpace_fin,
        Fin.sum_univ_two, FiniteElement.edgeParam_def, FiniteElement.edgeStart_one,
        FiniteElement.edgeEnd_one]
      simp [sub_smul]
    have hcont : Continuous (fun s : ℝ ↦ MvPolynomial.eval ![s, 0] R₁) :=
      (continuous_mvPolynomial_eval R₁).comp
        (continuous_pi fun j ↦ by fin_cases j <;> fun_prop)
    have hne0 : ∀ s : ℝ, s ≠ 0 → MvPolynomial.eval ![s, 0] R₁ = 0 := fun s hs ↦ by
      have he := hR_eval (e.symm ![s, 0])
      rw [e.apply_symm_apply, hpt s, hedges 1 s] at he
      simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hs
    have hdense : Dense {s : ℝ | s ≠ 0} := by
      refine Metric.dense_iff.mpr fun s ε hε ↦ ?_
      by_cases hs0 : s = 0
      · refine ⟨ε / 2, Metric.mem_ball.mpr ?_, (half_pos hε).ne'⟩
        rw [hs0, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      · exact ⟨s, Metric.mem_ball_self hε, hs0⟩
    exact congrFun (Continuous.ext_on hdense hcont continuous_const hne0) t
  obtain ⟨R₂, rfl⟩ := exists_X_one_mul_of_eval_zero hR_edge1
  have hR_edge2 : ∀ t : ℝ, MvPolynomial.eval ![1 - t, t] R₂ = 0 := fun t ↦ by
    have hpt : ∀ s : ℝ, e.symm ![1 - s, s] = FiniteElement.edgeParam T 2 s := fun s ↦ by
      change T.refAffineEquiv finrank_euclideanSpace_fin ![1 - s, s] =
        FiniteElement.edgeParam T 2 s
      rw [T.refAffineEquiv_apply_eq_barycentric finrank_euclideanSpace_fin,
        Fin.sum_univ_two, FiniteElement.edgeParam_def, FiniteElement.edgeStart_two,
        FiniteElement.edgeEnd_two]
      simp [sub_smul]
    have hcont : Continuous (fun s : ℝ ↦ MvPolynomial.eval ![1 - s, s] R₂) :=
      (continuous_mvPolynomial_eval R₂).comp
        (continuous_pi fun j ↦ by fin_cases j <;> fun_prop)
    have hne01 : ∀ s : ℝ, s ≠ 0 → s ≠ 1 → MvPolynomial.eval ![1 - s, s] R₂ = 0 :=
      fun s hs0 hs1 ↦ by
        have he := hR_eval (e.symm ![1 - s, s])
        rw [e.apply_symm_apply, hpt s, hedges 2 s] at he
        simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one] at he
        have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
        exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left h1s)).resolve_left hs0
    have hdense : Dense {s : ℝ | s ≠ 0 ∧ s ≠ 1} := by
      refine Metric.dense_iff.mpr fun s ε hε ↦ ?_
      let δ := min (ε / 2) (1 / 4 : ℝ)
      have hδ : 0 < δ := by positivity
      have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
      have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      by_cases hs0 : s = 0
      · refine ⟨δ, Metric.mem_ball.mpr ?_, ⟨by linarith, by linarith⟩⟩
        rw [hs0, Real.dist_eq, sub_zero, abs_of_pos hδ]
        exact hδ_lt
      · by_cases hs1 : s = 1
        · refine ⟨1 - δ, Metric.mem_ball.mpr ?_, ⟨by linarith, by linarith⟩⟩
          rw [hs1, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
          exact hδ_lt
        · exact ⟨s, Metric.mem_ball_self hε, ⟨hs0, hs1⟩⟩
    exact congrFun (Continuous.ext_on hdense hcont continuous_const fun s hs ↦ hne01 s hs.1 hs.2) t
  obtain ⟨Q, rfl⟩ := exists_one_sub_X_mul_of_eval_zero hR_edge2
  let q₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ MvPolynomial.eval (e x) Q
  have hq₁_poly : q₁ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) Q.totalDegree := by
    rw [Module.mem_polyFunSubmodule_iff_of_affineEquiv e]
    exact ⟨Q, (MvPolynomial.mem_restrictTotalDegree (Fin 2) Q.totalDegree Q).mpr le_rfl,
      fun _ ↦ rfl⟩
  have hp₀_eq : p₀ = fun x ↦ FiniteElement.triBubble T x * q₁ x := by
    ext x
    rw [hR_eval x]
    have hx_eq : T.refAffineEquiv finrank_euclideanSpace_fin (e x) = x :=
      (T.refAffineEquiv finrank_euclideanSpace_fin).apply_symm_apply x
    have hb := barycentricCoord_symm_refAffineEquiv T (e x)
    rw [hx_eq] at hb
    rw [FiniteElement.triBubble_def, hb.1, hb.2.1, hb.2.2]
    dsimp [q₁]
    simp; ring
  have hdeg_b := degree_bound_of_triBubble_mul_mem hq₁_poly (hp₀_eq ▸ hp₀)
  by_cases hk3 : k < 3
  · have hq₁0 := hdeg_b.1 hk3
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [hp₀_eq, hq₁0]
  · have hk3' : 3 ≤ k := by omega
    have hq₁_k3 := hdeg_b.2 hk3'
    have hk_le : k - 3 ≤ afMomentDegree k := by
      rw [afMomentDegree_of_two_lt (by omega)]; omega
    exact ⟨q₁, Module.polyFunSubmodule_mono hk_le hq₁_k3, hp₀_eq⟩

/-- **Trivial joint kernel of `afDoFFamily T k`** (`paperV5.tex`, Appendix A `\ref{app:lemma}`):
any `p ∈ afPolySpace T k` (`1 ≤ k`) annihilated by all boundary GLL evaluations and all
interior barycentric moments vanishes identically. -/
theorem eq_zero_of_forall_afDoFFamily_eq_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (_hk : 1 ≤ k)
    (p : afPolySpace T k) (hzero : ∀ idx : AFDoFIndex T k, afDoFFamily T k idx p = 0) :
    p = 0 := by
  have hp_mem : p.1 ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k ⊔
      Submodule.span ℝ (Set.range fun μ : afMomentIndexSet k ↦ afBubbleGenerator T μ.1) := p.2
  rw [span_afBubbleGenerator_eq_map, Submodule.mem_sup] at hp_mem
  obtain ⟨p₀, hp₀, g, hg, hp_decomp⟩ := hp_mem
  obtain ⟨q₀, hq₀, rfl⟩ := Submodule.mem_map.mp hg
  have hedges : ∀ (i : Fin 3) (t : ℝ), p₀ (FiniteElement.edgeParam T i t) = 0 := by
    intro i t
    refine eq_zero_on_edgeParam_of_forall_gll_eq_zero (T := T) hp₀ i (fun j ↦ ?_) t
    have hmem_gll : FiniteElement.segmentGLLNode (T.points (i + 1)) (T.points (i + 2)) k j ∈
        FiniteElement.triBoundaryGLLSet k T :=
      FiniteElement.mem_triBoundaryGLLSet_iff.mpr ⟨i, j, rfl⟩
    have hp_val := hzero (Sum.inl ⟨_, hmem_gll⟩)
    rw [afDoFFamily_inl, afBoundaryDoF_apply, ← hp_decomp] at hp_val
    change p₀ (FiniteElement.segmentGLLNode (T.points (i + 1)) (T.points (i + 2)) k j) +
        FiniteElement.triBubble T
          (FiniteElement.segmentGLLNode (T.points (i + 1)) (T.points (i + 2)) k j) *
          q₀ (FiniteElement.segmentGLLNode (T.points (i + 1)) (T.points (i + 2)) k j) = 0
      at hp_val
    rw [FiniteElement.segmentGLLNode_def, ← edgeParam_eq_lineMap,
      FiniteElement.triBubble_edgeParam, zero_mul, add_zero] at hp_val
    rw [FiniteElement.segmentGLLNode_def, ← edgeParam_eq_lineMap]
    exact hp_val
  obtain ⟨q₁, hq₁, hp₀_eq⟩ := exists_triBubble_mul_of_eq_zero_on_edges hp₀ hedges
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := q₁ + q₀
  have hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) (afMomentDegree k) :=
    Submodule.add_mem _ hq₁ hq₀
  have hp_bubble : p.1 = fun x ↦ FiniteElement.triBubble T x * q x := by
    ext x
    rw [← hp_decomp, hp₀_eq]
    change FiniteElement.triBubble T x * q₁ x + FiniteElement.triBubble T x * q₀ x = _
    dsimp [q]; ring
  have hq_span : q ∈ Submodule.span ℝ {f : EuclideanSpace ℝ (Fin 2) → ℝ | ∃ μ : Fin 3 → ℕ,
      ∑ i : Fin 3, μ i = afMomentDegree k ∧ f = FiniteElement.barycentricMonomial T μ} := by
    rw [span_homogeneous_barycentricMonomial_eq]; exact hq
  have hint_prod : ∫ x in T.closedSimplex, FiniteElement.triBubble T x * (q x) ^ 2 = 0 := by
    have hfun_sq : (fun x ↦ FiniteElement.triBubble T x * (q x) ^ 2) =
        fun x ↦ q x * p.1 x := by
      ext x; rw [hp_bubble]; ring
    rw [hfun_sq]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq_span
    · rintro _ ⟨μ, hμ, rfl⟩
      have hm_zero := hzero (Sum.inr ⟨μ, mem_afMomentIndexSet_iff.mpr hμ⟩)
      rw [afDoFFamily_inr, afMomentDoF_apply] at hm_zero
      exact (mul_eq_zero.mp hm_zero).resolve_left (inv_ne_zero (FiniteElement.triArea_ne_zero T))
    · simp
    · intro f g hf hg hintf hintg
      have hfun : (fun x ↦ (f + g) x * p.1 x) =
          fun x ↦ f x * p.1 x + g x * p.1 x := by ext x; simp [add_mul]
      have hp_cont : ContinuousOn p.1 T.closedSimplex :=
        (continuous_of_mem_afPolySpace p.2).continuousOn
      have hf_cont : ContinuousOn f T.closedSimplex :=
        (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (span_homogeneous_barycentricMonomial_eq T _ ▸ hf)).1.continuous.continuousOn
      have hg_cont : ContinuousOn g T.closedSimplex :=
        (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (span_homogeneous_barycentricMonomial_eq T _ ▸ hg)).1.continuous.continuousOn
      have hint := MeasureTheory.integral_add
        (μ := MeasureTheory.volume.restrict T.closedSimplex)
        (f := fun x ↦ f x * p.1 x) (g := fun x ↦ g x * p.1 x)
        ((hf_cont.mul hp_cont).integrableOn_compact T.isCompact_closedSimplex)
        ((hg_cont.mul hp_cont).integrableOn_compact T.isCompact_closedSimplex)
      rw [hfun, hint, hintf, hintg, add_zero]
    · intro c f _ hintf
      have hsmul : (fun x ↦ (c • f) x * p.1 x) = fun x ↦ c * (f x * p.1 x) := by
        ext x; simp [mul_assoc]
      rw [hsmul, integral_const_mul, hintf, mul_zero]
  have hq_zero : q = 0 := by
    refine FiniteElement.eq_zero_of_integral_triBubble_mul_sq_eq_zero T hq ?_
    simpa [FiniteElement.triBubble_def] using hint_prod
  apply Subtype.ext
  rw [hp_bubble, hq_zero]
  ext x; simp

/-- **Lemma 2.1 (`\ref{lem:unisolv}`) & Appendix A (`\ref{app:lemma}`)**:
for every `1 ≤ k` and every nondegenerate planar triangle `T`, the Active Flux degree-of-freedom
family `afDoFFamily T k` is unisolvent on `afPolySpace T k`. -/
theorem isUnisolvent_afDoFFamily (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    Submodule.IsUnisolvent (⊤ : Submodule ℝ (afPolySpace T k)) (afDoFFamily T k) := by
  have hdim : Module.finrank ℝ (⊤ : Submodule ℝ (afPolySpace T k)) =
      Fintype.card (AFDoFIndex T k) := by
    rw [finrank_top, finrank_afPolySpace T hk, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_coe, FiniteElement.card_triBoundaryGLLSet hk T]
  rw [Submodule.isUnisolvent_iff_forall_eq_zero (afDoFFamily T k) hdim]
  intro p _ hzero
  exact eq_zero_of_forall_afDoFFamily_eq_zero T hk p hzero

end Unisolvency

end Papers.arxiv_2610_04349
