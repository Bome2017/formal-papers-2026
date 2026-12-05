module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Qi Zhang, "Revisiting Positive Exponent
   power weighted Stein-Weiss inequalities in $L^1$", arXiv:2610.11048,
   https://arxiv.org/abs/2610.11048. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import PaperLib.Analysis.MvPolynomial.MultiIndexDeriv
public import Papers.arxiv_2610_11048.Prelims

import PaperLib.Analysis.MvPolynomial.FischerInner.Orthogonal
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Homogeneous Differential Operators, Cocanceling, and Polyharmonic Moments

This module formalizes constant-coefficient homogeneous linear differential operators, Van
Schaftingen's cocanceling condition, polynomial moments and moment polynomials, the Euclidean
polyharmonic bridge for polynomial evaluations, and the equivalence between polyharmonic moment
vanishing and polynomial divisibility by powers of the Euclidean squared norm `|ξ|^2`.

1. **Homogeneous linear differential operators and cocanceling (`HomogDiffOperator`)**:
   operators `L(D)` of order `m` on `ℝ^n` from `E` to `F`, their principal symbols `L.symbol ξ`,
   positive homogeneity `L.symbol (t • ξ) = t ^ m • L.symbol ξ`, action `L.apply f x`, the
   cocanceling condition `⨅ ξ ≠ 0, ker (L.symbol ξ) = ⊥`, and concrete non-degenerate
   witnesses: the divergence operator `divOperator n` (cocanceling) and the coordinate partial
   operator `partialZeroOperator` on `ℝ² → ℝ²` (not cocanceling).
2. **Polyharmonic bridge (`MvPolynomial.eval_laplacian_iterate`,
   `MvPolynomial.polyharmonicOnNhd_eval_iff`)**: intertwines algebraic `MvPolynomial.laplacian^[k]`
   with `InnerProductSpace.iteratedLaplacian k` and `InnerProductSpace.PolyharmonicOnNhd k` on
   `ℝ^n`.
3. **Moments, moment polynomials, and `Lemma equiv` (`equiv_tfae`)**: positive and alternating
   moments `momentPos` and `momentNeg`, continuity under linear maps, the degree-`ℓ` moment
   polynomial `momentPoly f ℓ`, the pairing identity
   `diffOp (momentPoly f ℓ) h = C ((-1)^ℓ ∫ h f)`, and the three-way `List.TFAE` equivalence
   between `|ξ|^{2k}` divisibility of `momentPoly f ℓ`, orthogonality of `f` to `k`-polyharmonic
   homogeneous polynomials of degree `ℓ`, and the kernel inclusion
   `ker(Δ^k) ≤ ker(diffOp (momentPoly f ℓ))` on `homogeneousSubmodule (Fin n) ℝ ℓ`.
4. **Vector-valued moment conditions (`VanishingMomentCond`, `PolyharmonicMomentCond`)**:
   closure under continuous linear maps, automatic vanishing of moments of degree `< 2k`, and
   characterization of `PolyharmonicMomentCond` via dual functionals `L : E →L[ℝ] ℝ` and
   `momentPoly`.

## Main declarations

* `Papers.arxiv_2610_11048.HomogDiffOperator`, `Papers.arxiv_2610_11048.HomogDiffOperator.symbol`,
  `Papers.arxiv_2610_11048.HomogDiffOperator.symbol_def`,
  `Papers.arxiv_2610_11048.HomogDiffOperator.symbol_smul`,
  `Papers.arxiv_2610_11048.HomogDiffOperator.apply`,
  `Papers.arxiv_2610_11048.HomogDiffOperator.apply_def`,
  `Papers.arxiv_2610_11048.HomogDiffOperator.IsCocanceling`,
  `Papers.arxiv_2610_11048.HomogDiffOperator.isCocanceling_iff`
* `Papers.arxiv_2610_11048.divOperator`, `Papers.arxiv_2610_11048.divOperator_symbol_apply`,
  `Papers.arxiv_2610_11048.divOperator_apply`,
  `Papers.arxiv_2610_11048.isCocanceling_divOperator`,
  `Papers.arxiv_2610_11048.partialZeroOperator`,
  `Papers.arxiv_2610_11048.partialZeroOperator_symbol_apply`,
  `Papers.arxiv_2610_11048.partialZeroOperator_apply`,
  `Papers.arxiv_2610_11048.not_isCocanceling_partialZeroOperator`
* `Papers.arxiv_2610_11048.eval_laplacian_iterate`,
  `Papers.arxiv_2610_11048.polyharmonicOnNhd_eval_iff`
* `Papers.arxiv_2610_11048.momentPos`, `Papers.arxiv_2610_11048.momentPos_def`,
  `Papers.arxiv_2610_11048.momentNeg`, `Papers.arxiv_2610_11048.momentNeg_def`,
  `Papers.arxiv_2610_11048.momentNeg_eq_neg_one_pow_smul_momentPos`,
  `Papers.arxiv_2610_11048.momentNeg_eq_zero_iff_momentPos_eq_zero`,
  `Papers.arxiv_2610_11048.momentPos_smul`,
  `Papers.arxiv_2610_11048.ContinuousLinearMap.map_momentNeg`,
  `Papers.arxiv_2610_11048.ContinuousLinearMap.map_momentPos`
* `Papers.arxiv_2610_11048.momentPoly`, `Papers.arxiv_2610_11048.isHomogeneous_momentPoly`,
  `Papers.arxiv_2610_11048.momentPoly_coeff`,
  `Papers.arxiv_2610_11048.diffOp_momentPoly_eq_C_integral`
* `Papers.arxiv_2610_11048.equiv_tfae`,
  `Papers.arxiv_2610_11048.momentPoly_eq_mul_normSq_pow_iff`,
  `Papers.arxiv_2610_11048.polyharmonic_integral_iff_ker_laplacian_le_ker_diffOp`,
  `Papers.arxiv_2610_11048.momentPoly_eq_mul_normSq_pow_iff_ker`
* `Papers.arxiv_2610_11048.VanishingMomentCond`,
  `Papers.arxiv_2610_11048.vanishingMomentCond_def`,
  `Papers.arxiv_2610_11048.vanishingMomentCond_iff_momentNeg`,
  `Papers.arxiv_2610_11048.vanishingMomentCond_comp_clm`
* `Papers.arxiv_2610_11048.PolyharmonicMomentCond`,
  `Papers.arxiv_2610_11048.polyharmonicMomentCond_def`,
  `Papers.arxiv_2610_11048.polyharmonicMomentCond_lt_momentNeg_eq_zero`,
  `Papers.arxiv_2610_11048.polyharmonicMomentCond_comp_clm`,
  `Papers.arxiv_2610_11048.polyharmonicMomentCond_iff_momentPoly`

## Source correspondence

* Source: `Nececessity_paper_v9.2.tex` (`arXiv:2610.11048`, Wen Qi Zhang).
* Definition `cocancel_defn`: `Papers.arxiv_2610_11048.HomogDiffOperator`,
  `Papers.arxiv_2610_11048.HomogDiffOperator.symbol`,
  `Papers.arxiv_2610_11048.HomogDiffOperator.apply`,
  `Papers.arxiv_2610_11048.HomogDiffOperator.IsCocanceling`,
  `Papers.arxiv_2610_11048.divOperator`,
  `Papers.arxiv_2610_11048.isCocanceling_divOperator`.
* Lemma `equiv`: `Papers.arxiv_2610_11048.equiv_tfae`,
  `Papers.arxiv_2610_11048.momentPoly_eq_mul_normSq_pow_iff`,
  `Papers.arxiv_2610_11048.polyharmonic_integral_iff_ker_laplacian_le_ker_diffOp`,
  `Papers.arxiv_2610_11048.momentPoly_eq_mul_normSq_pow_iff_ker`.
* Moment conditions in Theorems `newSW`, `newSW_even`, and Proposition `necessity_mean_0`:
  `Papers.arxiv_2610_11048.momentPos`, `Papers.arxiv_2610_11048.momentNeg`,
  `Papers.arxiv_2610_11048.momentPoly`, `Papers.arxiv_2610_11048.VanishingMomentCond`,
  `Papers.arxiv_2610_11048.PolyharmonicMomentCond`,
  `Papers.arxiv_2610_11048.polyharmonicMomentCond_iff_momentPoly`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory MvPolynomial TauCeti
open scoped ContDiff Laplacian Topology

namespace Papers.arxiv_2610_11048

/-! ### Section 1: Homogeneous Differential Operators and Cocanceling -/

section HomogDiffOperator

/-- A constant-coefficient homogeneous linear differential operator of order `m` on `ℝ^n` acting
on `E`-valued maps and taking values in `F`. -/
@[ext]
structure HomogDiffOperator (n m : ℕ) (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- Continuous linear coefficient map `E →L[ℝ] F` attached to each weight-`m` multi-index. -/
  coeff : {α : Fin n →₀ ℕ // α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) m} → (E →L[ℝ] F)

namespace HomogDiffOperator

variable {n m : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The symbol `L(ξ) : E →L[ℝ] F` of a homogeneous differential operator `L` of order `m`,
defined by `∑_{|α|=m} ξ^α • L.coeff α`. -/
noncomputable def symbol (L : HomogDiffOperator n m E F)
    (ξ : EuclideanSpace ℝ (Fin n)) : E →L[ℝ] F :=
  ∑ α : MvPolynomial.multiIndexDegEqFinset (Fin n) m,
    (∏ i : Fin n, ξ i ^ α.1 i) • L.coeff α

/-- Definitional expansion of `HomogDiffOperator.symbol`. -/
theorem symbol_def (L : HomogDiffOperator n m E F) (ξ : EuclideanSpace ℝ (Fin n)) :
    L.symbol ξ = ∑ α : MvPolynomial.multiIndexDegEqFinset (Fin n) m,
      (∏ i : Fin n, ξ i ^ α.1 i) • L.coeff α := rfl

/-- The symbol of an order-`m` homogeneous differential operator is positively homogeneous of
degree `m` with respect to scalar scaling `t • ξ`. -/
theorem symbol_smul (L : HomogDiffOperator n m E F) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    L.symbol (t • ξ) = t ^ m • L.symbol ξ := by
  rw [symbol_def, symbol_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hdeg : ∑ i : Fin n, α.1 i = m := MvPolynomial.mem_multiIndexDegEqFinset.mp α.2
  have hprod : (∏ i : Fin n, (t • ξ) i ^ α.1 i) =
      t ^ m * ∏ i : Fin n, ξ i ^ α.1 i := by
    calc (∏ i : Fin n, (t • ξ) i ^ α.1 i)
        = ∏ i : Fin n, (t ^ α.1 i * ξ i ^ α.1 i) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [PiLp.smul_apply, smul_eq_mul, mul_pow]
      _ = (∏ i : Fin n, t ^ α.1 i) * (∏ i : Fin n, ξ i ^ α.1 i) := Finset.prod_mul_distrib
      _ = t ^ (∑ i : Fin n, α.1 i) * ∏ i : Fin n, ξ i ^ α.1 i := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = t ^ m * ∏ i : Fin n, ξ i ^ α.1 i := by rw [hdeg]
  rw [hprod, mul_smul]

/-- Action `L(D) f(x)` of a homogeneous differential operator `L` on `f : ℝ^n → E` at `x`. -/
noncomputable def apply (L : HomogDiffOperator n m E F)
    (f : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) : F :=
  ∑ α : MvPolynomial.multiIndexDegEqFinset (Fin n) m,
    L.coeff α (MvPolynomial.partialDerivFun α.1 f x)

/-- Definitional expansion of `HomogDiffOperator.apply`. -/
theorem apply_def (L : HomogDiffOperator n m E F)
    (f : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    L.apply f x = ∑ α : MvPolynomial.multiIndexDegEqFinset (Fin n) m,
      L.coeff α (MvPolynomial.partialDerivFun α.1 f x) := rfl

/-- Van Schaftingen's cocanceling condition: the intersection of `ker L(ξ)` over all nonzero
frequencies `ξ ∈ ℝ^n \ {0}` is `{0}`. -/
def IsCocanceling (L : HomogDiffOperator n m E F) : Prop :=
  (⨅ (ξ : EuclideanSpace ℝ (Fin n)) (_ : ξ ≠ 0),
    LinearMap.ker (L.symbol ξ).toLinearMap) = ⊥

/-- Definitional unfolding of `HomogDiffOperator.IsCocanceling`. -/
theorem isCocanceling_def (L : HomogDiffOperator n m E F) :
    L.IsCocanceling ↔
      (⨅ (ξ : EuclideanSpace ℝ (Fin n)) (_ : ξ ≠ 0),
        LinearMap.ker (L.symbol ξ).toLinearMap) = ⊥ := Iff.rfl

/-- Elementwise characterization of `HomogDiffOperator.IsCocanceling`. -/
@[simp, grind =]
theorem isCocanceling_iff (L : HomogDiffOperator n m E F) :
    L.IsCocanceling ↔
      ∀ v : E, (∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → L.symbol ξ v = 0) → v = 0 := by
  rw [isCocanceling_def, Submodule.eq_bot_iff]
  refine ⟨fun h v hv ↦ h v ?_, fun h v hv ↦ h v ?_⟩
  · simpa [Submodule.mem_iInf, LinearMap.mem_ker] using hv
  · simpa [Submodule.mem_iInf, LinearMap.mem_ker] using hv

end HomogDiffOperator

private lemma sum_multiIndexDegEqOne_eq {n : ℕ} {M : Type*} [AddCommMonoid M]
    (g : (Fin n →₀ ℕ) → M) :
    (∑ α : MvPolynomial.multiIndexDegEqFinset (Fin n) 1, g α.1) =
      ∑ i : Fin n, g (Finsupp.single i 1) := by
  classical
  let φ : Fin n → MvPolynomial.multiIndexDegEqFinset (Fin n) 1 := fun i ↦
    ⟨Finsupp.single i 1, MvPolynomial.mem_multiIndexDegEqFinset.mpr
      (by simp [Finsupp.single_apply])⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun i j hij ↦ ?_, fun α ↦ ?_⟩
    · have hval := congrArg (fun x : MvPolynomial.multiIndexDegEqFinset (Fin n) 1 ↦ x.1 i) hij
      by_contra hne
      simp [φ, hne] at hval
    · obtain ⟨i, α', hα', hsum⟩ :=
        MvPolynomial.exists_add_single_of_mem_multiIndexDegEqFinset (d := 0) α.2
      have hα'0 : α' = 0 := by
        ext j
        have hsum0 : ∑ k : Fin n, α' k = 0 := MvPolynomial.mem_multiIndexDegEqFinset.mp hα'
        have hle := Finset.single_le_sum (f := fun k ↦ α' k) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)
        simp only [Finsupp.coe_zero, Pi.zero_apply] at hle ⊢
        omega
      refine ⟨i, Subtype.ext ?_⟩
      simpa [φ, hα'0] using hsum
  exact (Fintype.sum_bijective φ hbij (fun i ↦ g (Finsupp.single i 1))
    (fun α ↦ g α.1) (fun _ ↦ rfl)).symm

/-- The divergence operator `div` on `ℝ^n → ℝ^n`, modeled as a first-order homogeneous
differential operator using `Finsupp.single` for weight-`1` multi-indices. -/
noncomputable def divOperator (n : ℕ) :
    HomogDiffOperator n 1 (EuclideanSpace ℝ (Fin n)) ℝ where
  coeff α := ∑ i : Fin n,
    if α.1 = Finsupp.single i 1 then EuclideanSpace.proj i else 0

@[simp]
private theorem divOperator_coeff (n : ℕ)
    (α : MvPolynomial.multiIndexDegEqFinset (Fin n) 1) :
    (divOperator n).coeff α =
      ∑ i : Fin n, if α.1 = Finsupp.single i 1 then EuclideanSpace.proj i else 0 := rfl

/-- The symbol of `divOperator n` at `ξ` evaluated on `v` equals the Euclidean inner product
`⟪ξ, v⟫_ℝ`. -/
theorem divOperator_symbol_apply (n : ℕ) (ξ v : EuclideanSpace ℝ (Fin n)) :
    (divOperator n).symbol ξ v = ⟪ξ, v⟫_ℝ := by
  classical
  rw [HomogDiffOperator.symbol_def, sum_apply]
  simp only [smul_apply, smul_eq_mul, divOperator_coeff, FunLike.coe_sum, Finset.sum_apply]
  rw [sum_multiIndexDegEqOne_eq (fun α ↦ (∏ j : Fin n, ξ j ^ α j) *
    (∑ k : Fin n, (if α = Finsupp.single k 1 then (EuclideanSpace.proj k :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) else 0) v))]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : (∏ j : Fin n, ξ j ^ (Finsupp.single i 1) j) = ξ i := by
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), Finsupp.single_eq_same, pow_one]
  have hcoeff : (∑ k : Fin n, (if Finsupp.single i 1 = Finsupp.single k 1 then
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) else 0) v) = v i := by
    rw [Finset.sum_eq_single i (fun k _ hk ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    · simp [EuclideanSpace.proj]
    · have hne : Finsupp.single i 1 ≠ Finsupp.single k 1 := fun heq ↦ by
        have hv := congrArg (fun f : Fin n →₀ ℕ ↦ f i) heq
        simp [hk.symm] at hv
      simp [hne]
  rw [hprod, hcoeff, mul_comm]
  rfl

/-- The action of `divOperator n` on `f : ℝ^n → ℝ^n` at `x` is the divergence
`∑ i, fderiv ℝ f x (EuclideanSpace.single i 1) i`. -/
theorem divOperator_apply (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (divOperator n).apply f x = ∑ i : Fin n, fderiv ℝ f x (EuclideanSpace.single i 1) i := by
  classical
  rw [HomogDiffOperator.apply_def]
  simp only [divOperator_coeff, sum_apply]
  rw [sum_multiIndexDegEqOne_eq (fun α ↦ ∑ k : Fin n, (if α = Finsupp.single k 1 then
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) else 0)
    (MvPolynomial.partialDerivFun α f x))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun k _ hk ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  · simp [EuclideanSpace.proj, MvPolynomial.partialDerivFun_single]
  · have hne : Finsupp.single i 1 ≠ Finsupp.single k 1 := fun heq ↦ by
      have hv := congrArg (fun g : Fin n →₀ ℕ ↦ g i) heq
      simp [hk.symm] at hv
    simp [hne]

/-- The divergence operator `divOperator n` is cocanceling for every dimension `n : ℕ`. -/
theorem isCocanceling_divOperator (n : ℕ) : (divOperator n).IsCocanceling := by
  rw [HomogDiffOperator.isCocanceling_iff]
  intro v hv
  by_cases hv0 : v = 0
  · exact hv0
  · have hvv := hv v hv0
    rw [divOperator_symbol_apply, inner_self_eq_zero] at hvv
    exact hvv

/-- The single coordinate partial derivative operator `f ↦ ∂₀ f₀` on `ℝ² → ℝ²`. -/
noncomputable def partialZeroOperator :
    HomogDiffOperator 2 1 (EuclideanSpace ℝ (Fin 2)) ℝ where
  coeff α :=
    if α.1 = Finsupp.single (0 : Fin 2) 1 then EuclideanSpace.proj (0 : Fin 2) else 0

@[simp]
private theorem partialZeroOperator_coeff
    (α : MvPolynomial.multiIndexDegEqFinset (Fin 2) 1) :
    partialZeroOperator.coeff α =
      if α.1 = Finsupp.single (0 : Fin 2) 1 then EuclideanSpace.proj (0 : Fin 2) else 0 := rfl

private lemma single_one_ne_single_zero_fin2 :
    Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := fun heq ↦ by
  have hv := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
  simp at hv

/-- The symbol of `partialZeroOperator` at `ξ` evaluated on `v` is `ξ 0 * v 0`. -/
theorem partialZeroOperator_symbol_apply (ξ v : EuclideanSpace ℝ (Fin 2)) :
    partialZeroOperator.symbol ξ v = ξ 0 * v 0 := by
  classical
  rw [HomogDiffOperator.symbol_def, sum_apply]
  simp only [smul_apply, smul_eq_mul, partialZeroOperator_coeff]
  rw [sum_multiIndexDegEqOne_eq (fun α ↦ (∏ j : Fin 2, ξ j ^ α j) *
    ((if α = Finsupp.single (0 : Fin 2) 1 then (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) else 0) v)), Fin.sum_univ_two]
  simp [single_one_ne_single_zero_fin2, EuclideanSpace.proj, Fin.prod_univ_two]

/-- The action of `partialZeroOperator` on `f : ℝ² → ℝ²` at `x` is `∂₀ f₀(x)`. -/
theorem partialZeroOperator_apply (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    partialZeroOperator.apply f x = fderiv ℝ f x (EuclideanSpace.single 0 1) 0 := by
  classical
  rw [HomogDiffOperator.apply_def]
  simp only [partialZeroOperator_coeff]
  rw [sum_multiIndexDegEqOne_eq (fun α ↦ (if α = Finsupp.single (0 : Fin 2) 1 then
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) else 0)
    (MvPolynomial.partialDerivFun α f x)), Fin.sum_univ_two]
  simp [single_one_ne_single_zero_fin2, EuclideanSpace.proj, MvPolynomial.partialDerivFun_single]

/-- The operator `partialZeroOperator` is not cocanceling: the vector `e₁` lies in the common
kernel of all nonzero symbols. -/
theorem not_isCocanceling_partialZeroOperator : ¬ partialZeroOperator.IsCocanceling := by
  rw [HomogDiffOperator.isCocanceling_iff]
  push Not
  refine ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℝ), fun ξ _ ↦ ?_, ?_⟩
  · rw [partialZeroOperator_symbol_apply]
    simp [EuclideanSpace.single]
  · intro h0
    have hv := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
    simp [EuclideanSpace.single] at hv

end HomogDiffOperator

/-! ### Section 2: Polyharmonic Bridge for Polynomial Evaluations -/

/-- Evaluation on `EuclideanSpace ℝ (Fin n)` intertwines the `k`-fold formal polynomial
Laplacian `MvPolynomial.laplacian^[k]` with `InnerProductSpace.iteratedLaplacian k`. -/
theorem eval_laplacian_iterate {n : ℕ} (k : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.iteratedLaplacian k
      (fun y : EuclideanSpace ℝ (Fin n) ↦ eval (fun i ↦ y i) p) x =
      eval (fun i ↦ x i) (MvPolynomial.laplacian^[k] p) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [InnerProductSpace.iteratedLaplacian_succ', Function.iterate_succ_apply]
    have hlap : Laplacian.laplacian
        (fun y : EuclideanSpace ℝ (Fin n) ↦ eval (fun i ↦ y i) p) =
        fun y : EuclideanSpace ℝ (Fin n) ↦ eval (fun i ↦ y i) (MvPolynomial.laplacian p) :=
      laplacian_eval_euclidean p
    rw [hlap, ih (MvPolynomial.laplacian p)]

/-- A real multivariate polynomial `h` evaluates to a globally `k`-polyharmonic function on
`EuclideanSpace ℝ (Fin n)` if and only if `MvPolynomial.laplacian^[k] h = 0`. -/
theorem polyharmonicOnNhd_eval_iff {n : ℕ} (k : ℕ) (h : MvPolynomial (Fin n) ℝ) :
    InnerProductSpace.PolyharmonicOnNhd k
      (fun x : EuclideanSpace ℝ (Fin n) ↦ eval (fun i ↦ x i) h) Set.univ ↔
      MvPolynomial.laplacian^[k] h = 0 := by
  constructor
  · intro hpoly
    apply MvPolynomial.funext
    intro x
    let y : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm x
    have hy := (hpoly y (Set.mem_univ y)).iteratedLaplacian_eq_zero
    rw [eval_laplacian_iterate] at hy
    simpa [y] using hy
  · intro hlap x _
    have hcd : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦ eval (fun i ↦ y i) h) :=
      ((AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap h).contDiff).of_le le_top
    refine ⟨hcd.contDiffAt.of_le le_top, ?_⟩
    filter_upwards with y
    rw [eval_laplacian_iterate, hlap, map_zero, Pi.zero_apply]

/-! ### Section 3: Moments, Moment Polynomials, and `Lemma equiv` -/

section Moments

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Positive polynomial moment `∫ x, (∏ i, x i ^ γ i) • f x` of `f : ℝ^n → E`. -/
noncomputable def momentPos (f : EuclideanSpace ℝ (Fin n) → E) (γ : Fin n →₀ ℕ) : E :=
  ∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, x i ^ γ i) • f x

/-- Definitional expansion of `momentPos`. -/
theorem momentPos_def (f : EuclideanSpace ℝ (Fin n) → E) (γ : Fin n →₀ ℕ) :
    momentPos f γ = ∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, x i ^ γ i) • f x := rfl

/-- Alternating polynomial moment `M_γ(f) = ∫ x, (∏ i, (-x i) ^ γ i) • f x` of `f : ℝ^n → E`. -/
noncomputable def momentNeg (f : EuclideanSpace ℝ (Fin n) → E) (γ : Fin n →₀ ℕ) : E :=
  ∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, (-x i) ^ γ i) • f x

/-- Definitional expansion of `momentNeg`. -/
theorem momentNeg_def (f : EuclideanSpace ℝ (Fin n) → E) (γ : Fin n →₀ ℕ) :
    momentNeg f γ = ∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, (-x i) ^ γ i) • f x := rfl

private lemma prod_neg_pow_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (γ : Fin n →₀ ℕ) :
    (∏ i : Fin n, (-x i) ^ γ i) =
      (-1 : ℝ) ^ (∑ i : Fin n, γ i) * ∏ i : Fin n, x i ^ γ i := by
  calc (∏ i : Fin n, (-x i) ^ γ i)
      = ∏ i : Fin n, ((-1 : ℝ) ^ γ i * x i ^ γ i) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [← neg_one_mul, mul_pow]
    _ = (∏ i : Fin n, (-1 : ℝ) ^ γ i) * ∏ i : Fin n, x i ^ γ i := Finset.prod_mul_distrib
    _ = (-1 : ℝ) ^ (∑ i : Fin n, γ i) * ∏ i : Fin n, x i ^ γ i := by
        rw [Finset.prod_pow_eq_pow_sum]

/-- Alternating moments relate to positive moments via `(-1) ^ |γ|`. -/
theorem momentNeg_eq_neg_one_pow_smul_momentPos (f : EuclideanSpace ℝ (Fin n) → E)
    (γ : Fin n →₀ ℕ) :
    momentNeg f γ = (-1 : ℝ) ^ (∑ i : Fin n, γ i) • momentPos f γ := by
  rw [momentNeg_def, momentPos_def, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [prod_neg_pow_eq, mul_smul]

/-- Alternating moments vanish if and only if the corresponding positive moments vanish. -/
theorem momentNeg_eq_zero_iff_momentPos_eq_zero (f : EuclideanSpace ℝ (Fin n) → E)
    (γ : Fin n →₀ ℕ) :
    momentNeg f γ = 0 ↔ momentPos f γ = 0 := by
  rw [momentNeg_eq_neg_one_pow_smul_momentPos, smul_eq_zero,
    or_iff_right (pow_ne_zero _ (by norm_num))]

/-- Positive moments of the zero function vanish. -/
@[simp] theorem momentPos_zero (γ : Fin n →₀ ℕ) :
    momentPos (0 : EuclideanSpace ℝ (Fin n) → E) γ = 0 := by simp [momentPos_def]

/-- Alternating moments of the zero function vanish. -/
@[simp] theorem momentNeg_zero (γ : Fin n →₀ ℕ) :
    momentNeg (0 : EuclideanSpace ℝ (Fin n) → E) γ = 0 := by simp [momentNeg_def]

/-- Positive moments commute with function negation. -/
@[simp] theorem momentPos_neg (f : EuclideanSpace ℝ (Fin n) → E) (γ : Fin n →₀ ℕ) :
    momentPos (-f) γ = -momentPos f γ := by simp [momentPos_def, integral_neg]

/-- Alternating moments commute with function negation. -/
@[simp] theorem momentNeg_neg (f : EuclideanSpace ℝ (Fin n) → E) (γ : Fin n →₀ ℕ) :
    momentNeg (-f) γ = -momentNeg f γ := by simp [momentNeg_def, integral_neg]

/-- Positive moments commute with scalar multiplication. -/
@[simp] theorem momentPos_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) (γ : Fin n →₀ ℕ) :
    momentPos (c • f) γ = c • momentPos f γ := by
  simp only [momentPos_def, Pi.smul_apply, smul_comm _ c]; exact integral_smul c _

/-- Alternating moments commute with scalar multiplication. -/
@[simp] theorem momentNeg_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) (γ : Fin n →₀ ℕ) :
    momentNeg (c • f) γ = c • momentNeg f γ := by
  simp only [momentNeg_def, Pi.smul_apply, smul_comm _ c]; exact integral_smul c _

/-- Polynomial-weighted integrability of `f ∈ C^∞_c(ℝ^n, E)`. -/
theorem IsSmoothCompactSupp.integrable_eval_smul {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) (h : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (MvPolynomial.eval (fun i ↦ x i) h) • f x) volume :=
  (((AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap h).continuous).smul
      hf.continuous).integrable_of_hasCompactSupport hf.hasCompactSupport.smul_left

/-- Monomial-weighted integrability of `f ∈ C^∞_c(ℝ^n, E)`. -/
theorem IsSmoothCompactSupp.integrable_prod_pow_smul {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) (γ : Fin n →₀ ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ i : Fin n, x i ^ γ i) • f x) volume := by
  simpa [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)] using
    hf.integrable_eval_smul (MvPolynomial.monomial γ 1)

/-- Alternating monomial-weighted integrability of `f ∈ C^∞_c(ℝ^n, E)`. -/
theorem IsSmoothCompactSupp.integrable_prod_neg_pow_smul {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) (γ : Fin n →₀ ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (∏ i : Fin n, (-x i) ^ γ i) • f x) volume := by
  simp_rw [prod_neg_pow_eq, mul_smul]
  exact (hf.integrable_prod_pow_smul γ).smul ((-1 : ℝ) ^ (∑ i : Fin n, γ i))

/-- Additivity of `momentPos` on `C^∞_c(ℝ^n, E)`. -/
theorem momentPos_add {f g : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) (hg : IsSmoothCompactSupp g) (γ : Fin n →₀ ℕ) :
    momentPos (f + g) γ = momentPos f γ + momentPos g γ := by
  simp only [momentPos_def, Pi.add_apply, smul_add]
  exact integral_add (hf.integrable_prod_pow_smul γ) (hg.integrable_prod_pow_smul γ)

/-- Additivity of `momentNeg` on `C^∞_c(ℝ^n, E)`. -/
theorem momentNeg_add {f g : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) (hg : IsSmoothCompactSupp g) (γ : Fin n →₀ ℕ) :
    momentNeg (f + g) γ = momentNeg f γ + momentNeg g γ := by
  simp only [momentNeg_def, Pi.add_apply, smul_add]
  exact integral_add (hf.integrable_prod_neg_pow_smul γ) (hg.integrable_prod_neg_pow_smul γ)

/-- Continuous `ℝ`-linear maps commute with `momentPos` for `f ∈ C^∞_c(ℝ^n, E)`. -/
theorem ContinuousLinearMap.map_momentPos [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (γ : Fin n →₀ ℕ) :
    L (momentPos f γ) = momentPos (fun x ↦ L (f x)) γ := by
  rw [momentPos_def, momentPos_def, ← L.integral_comp_comm (hf.integrable_prod_pow_smul γ)]
  simp_rw [L.map_smul]

/-- Continuous `ℝ`-linear maps commute with `momentNeg` for `f ∈ C^∞_c(ℝ^n, E)`. -/
theorem ContinuousLinearMap.map_momentNeg [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (γ : Fin n →₀ ℕ) :
    L (momentNeg f γ) = momentNeg (fun x ↦ L (f x)) γ := by
  rw [momentNeg_def, momentNeg_def, ← L.integral_comp_comm (hf.integrable_prod_neg_pow_smul γ)]
  simp_rw [L.map_smul]

end Moments

section MomentPoly

variable {n : ℕ}

/-- The homogeneous degree-`ℓ` moment polynomial
`∑_{|γ|=ℓ} (M_γ(f) / γ!) • X^γ` attached to `f : ℝ^n → ℝ`. -/
noncomputable def momentPoly (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓ : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ γ ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
    ((MvPolynomial.multiFactorial γ : ℝ)⁻¹ * momentNeg f γ) • MvPolynomial.monomial γ 1

/-- Definitional expansion of `momentPoly`. -/
theorem momentPoly_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓ : ℕ) :
    momentPoly f ℓ =
      ∑ γ ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
        ((MvPolynomial.multiFactorial γ : ℝ)⁻¹ * momentNeg f γ) •
          MvPolynomial.monomial γ 1 := rfl

/-- The moment polynomial `momentPoly f ℓ` is homogeneous of degree `ℓ`. -/
theorem isHomogeneous_momentPoly (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓ : ℕ) :
    (momentPoly f ℓ).IsHomogeneous ℓ := by
  rw [momentPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun γ hγ ↦ ?_
  have hdeg : γ.degree = ℓ := by
    rw [Finsupp.degree_eq_sum]
    exact MvPolynomial.mem_multiIndexDegEqFinset.mp hγ
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  exact MvPolynomial.isHomogeneous_monomial _ hdeg

/-- Coefficient extraction for `momentPoly f ℓ`. -/
theorem momentPoly_coeff (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓ : ℕ) (γ : Fin n →₀ ℕ) :
    (momentPoly f ℓ).coeff γ =
      if ∑ i, γ i = ℓ then (MvPolynomial.multiFactorial γ : ℝ)⁻¹ * momentNeg f γ else 0 := by
  classical
  rw [momentPoly_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
  by_cases hmem : γ ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ
  · have hdeg : ∑ i, γ i = ℓ := MvPolynomial.mem_multiIndexDegEqFinset.mp hmem
    rw [ite_eq_left hdeg, Finset.sum_eq_single γ
      (fun α _ hαγ ↦ by simp [hαγ])
      (fun hnot ↦ (hnot hmem).elim)]
    simp
  · have hdeg : ∑ i, γ i ≠ ℓ := fun h ↦ hmem (MvPolynomial.mem_multiIndexDegEqFinset.mpr h)
    rw [ite_eq_right hdeg]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hne : α ≠ γ := fun h ↦ hmem (h ▸ hα)
    simp [hne]

/-- Vanishing of `momentPoly f ℓ` is equivalent to vanishing of all degree-`ℓ` alternating
moments. -/
theorem momentPoly_eq_zero_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓ : ℕ) :
    momentPoly f ℓ = 0 ↔ ∀ γ : Fin n →₀ ℕ, ∑ i, γ i = ℓ → momentNeg f γ = 0 := by
  refine ⟨fun h γ hγ ↦ ?_, fun h ↦ MvPolynomial.ext _ _ fun γ ↦ ?_⟩
  · have hc := congrArg (fun r : MvPolynomial (Fin n) ℝ ↦ r.coeff γ) h
    rw [momentPoly_coeff, ite_eq_left hγ] at hc
    simp only [Finsupp.coe_zero, Pi.zero_apply, AddMonoidAlgebra.coeff_zero, mul_eq_zero] at hc
    exact hc.resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero γ)))
  · rw [momentPoly_coeff]
    split_ifs with hγ
    · simp [h γ hγ]
    · simp

private lemma fischerBilin_momentPoly_eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsSmoothCompactSupp f) {ℓ : ℕ} {h : MvPolynomial (Fin n) ℝ} (hh : h.IsHomogeneous ℓ) :
    MvPolynomial.fischerBilin (Fin n) ℝ (momentPoly f ℓ) h =
      (-1 : ℝ) ^ ℓ * ∫ x : EuclideanSpace ℝ (Fin n), MvPolynomial.eval (fun i ↦ x i) h * f x := by
  classical
  let s := MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ
  have hsupp_P : (momentPoly f ℓ).support ⊆ s := by
    intro γ hγ
    rw [MvPolynomial.mem_support_iff, momentPoly_coeff] at hγ
    by_contra hnot
    have hne : ∑ i, γ i ≠ ℓ := fun he ↦ hnot (MvPolynomial.mem_multiIndexDegEqFinset.mpr he)
    exact hγ (ite_eq_right hne)
  have hsupp_h : h.support ⊆ s := by
    intro γ hγ
    rw [MvPolynomial.mem_multiIndexDegEqFinset, ← Finsupp.degree_eq_sum,
      Finsupp.degree_eq_weight_one]
    exact hh (MvPolynomial.mem_support_iff.mp hγ)
  rw [MvPolynomial.fischerBilin_def, Finset.sum_subset hsupp_P
      (fun γ _ hγ ↦ by rw [MvPolynomial.notMem_support_iff.mp hγ, mul_zero, zero_mul])]
  have hterm : ∀ γ ∈ s, (MvPolynomial.multiFactorial γ : ℝ) *
      (momentPoly f ℓ).coeff γ * h.coeff γ =
      (-1 : ℝ) ^ ℓ * (h.coeff γ * ∫ x : EuclideanSpace ℝ (Fin n), (∏ i, x i ^ γ i) * f x) := by
    intro γ hγ
    have hdeg : ∑ i, γ i = ℓ := MvPolynomial.mem_multiIndexDegEqFinset.mp hγ
    have hm_ne : (MvPolynomial.multiFactorial γ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero γ)
    rw [momentPoly_coeff, ite_eq_left hdeg, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul,
      momentNeg_eq_neg_one_pow_smul_momentPos, hdeg, momentPos_def, smul_eq_mul]
    simp only [smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hsum_int :
      ∑ γ ∈ s, h.coeff γ * ∫ x : EuclideanSpace ℝ (Fin n), (∏ i, x i ^ γ i) * f x =
        ∫ x : EuclideanSpace ℝ (Fin n),
          ∑ γ ∈ s, h.coeff γ * ((∏ i, x i ^ γ i) * f x) := by
    have hcongr : ∀ γ ∈ s, h.coeff γ * ∫ x : EuclideanSpace ℝ (Fin n), (∏ i, x i ^ γ i) * f x =
        ∫ x : EuclideanSpace ℝ (Fin n), h.coeff γ * ((∏ i, x i ^ γ i) * f x) := fun γ _ ↦
      (integral_const_mul (h.coeff γ) _).symm
    rw [Finset.sum_congr rfl hcongr, integral_finsetSum]
    intro γ _
    exact (hf.integrable_prod_pow_smul γ).const_mul (h.coeff γ)
  rw [hsum_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have heval : MvPolynomial.eval (fun i ↦ x i) h =
      ∑ γ ∈ s, h.coeff γ * ∏ i, x i ^ γ i := by
    rw [MvPolynomial.eval_eq]
    have hprod_eq : ∀ γ ∈ h.support, (∏ i ∈ γ.support, x i ^ γ i) = ∏ i : Fin n, x i ^ γ i :=
      fun γ _ ↦ Finset.prod_subset (Finset.subset_univ γ.support)
        (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
    rw [Finset.sum_congr rfl (fun γ hγ ↦ by rw [hprod_eq γ hγ])]
    refine Finset.sum_subset hsupp_h fun γ _ hγ ↦ ?_
    rw [MvPolynomial.notMem_support_iff.mp hγ, zero_mul]
  rw [heval, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ ↦ by ring

private lemma diffOp_eq_C_fischerBilin_of_isHomogeneous {p q : MvPolynomial (Fin n) ℝ} {ℓ : ℕ}
    (hp : p.IsHomogeneous ℓ) (hq : q.IsHomogeneous ℓ) :
    MvPolynomial.diffOp p q = MvPolynomial.C (MvPolynomial.fischerBilin (Fin n) ℝ p q) := by
  ext m
  by_cases hm : m = 0
  · subst hm
    simpa [MvPolynomial.constantCoeff_eq] using
      MvPolynomial.constantCoeff_diffOp_eq_fischerBilin p q
  · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]
    rw [p.as_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [MvPolynomial.diffOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul ℝ, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
      smul_eq_mul, smul_eq_mul, MvPolynomial.hasseDeriv_coeff]
    have hdeg_m : 0 < ∑ i : Fin n, m i := by
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩
    have hdeg_α : α.degree = ℓ := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (MvPolynomial.mem_support_iff.mp hα)
    have hdeg_add : (m + α).degree ≠ ℓ := by
      rw [Finsupp.degree_eq_weight_one, map_add, ← Finsupp.degree_eq_weight_one,
        hdeg_α, Finsupp.degree_eq_sum]
      omega
    rw [hq.coeff_eq_zero hdeg_add, mul_zero, mul_zero, mul_zero]

/-- Differential pairing identity for the moment polynomial: for any `h` homogeneous of degree `ℓ`
and `f ∈ C^∞_c(ℝ^n, ℝ)`,
`MvPolynomial.diffOp (momentPoly f ℓ) h = MvPolynomial.C ((-1)^ℓ * ∫ x, eval x h * f x)`. -/
theorem diffOp_momentPoly_eq_C_integral {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsSmoothCompactSupp f) {ℓ : ℕ} {h : MvPolynomial (Fin n) ℝ} (hh : h.IsHomogeneous ℓ) :
    MvPolynomial.diffOp (momentPoly f ℓ) h =
      MvPolynomial.C ((-1 : ℝ) ^ ℓ *
        ∫ x : EuclideanSpace ℝ (Fin n), MvPolynomial.eval (fun i ↦ x i) h * f x) := by
  rw [diffOp_eq_C_fischerBilin_of_isHomogeneous (isHomogeneous_momentPoly f ℓ) hh,
    fischerBilin_momentPoly_eq hf hh]

end MomentPoly

section EquivLemma

private lemma diffOp_normSq_eq_laplacian (n : ℕ) :
    MvPolynomial.diffOp (MvPolynomial.normSq (Fin n) ℝ) =
      MvPolynomial.laplacian (σ := Fin n) (R := ℝ) := by
  rw [MvPolynomial.normSq_def, map_sum]
  refine LinearMap.ext fun p ↦ ?_
  rw [LinearMap.coe_sum, Finset.sum_apply, MvPolynomial.laplacian_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_pow, MvPolynomial.diffOp_X, sq, mul_apply_eq_comp]
  rfl

private lemma laplacian_iterate_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (j : ℕ) :
    (MvPolynomial.laplacian^[j] p).IsHomogeneous (d - 2 * j) := by
  induction j with
  | zero => simpa using hp
  | succ j ih =>
    rw [Function.iterate_succ_apply', show d - 2 * (j + 1) = (d - 2 * j) - 2 by omega]
    exact ih.laplacian

private lemma laplacian_iterate_eq_zero_of_two_mul_gt {n d j : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hj : d < 2 * j) : MvPolynomial.laplacian^[j] p = 0 := by
  have hj0 : d / 2 + 1 ≤ j := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj0
  have hmid : (MvPolynomial.laplacian^[d / 2] p).IsHomogeneous (d - 2 * (d / 2)) :=
    laplacian_iterate_isHomogeneous hp (d / 2)
  have h1 : MvPolynomial.laplacian (MvPolynomial.laplacian^[d / 2] p) = 0 :=
    hmid.laplacian_eq_zero_of_le_one (by omega)
  have hsucc : MvPolynomial.laplacian^[d / 2 + 1] p = 0 := by
    rw [Function.iterate_succ_apply', h1]
  rw [Function.iterate_add_apply, hsucc,
    Function.iterate_fixed (map_zero (MvPolynomial.laplacian (σ := Fin n) (R := ℝ))) r]

private lemma fischerInner_normSq_pow_mul_left (n k : ℕ) (p q : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.fischerInner (MvPolynomial.normSq (Fin n) ℝ ^ k * p) q =
      MvPolynomial.fischerInner p (MvPolynomial.laplacian^[k] q) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, ih (MvPolynomial.normSq (Fin n) ℝ * p),
      MvPolynomial.fischerInner_normSq_mul_left,
      ← Function.iterate_succ_apply' MvPolynomial.laplacian k q]

private lemma integral_eq_zero_of_diffOp_momentPoly_eq_zero {n ℓ : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothCompactSupp f)
    {h : MvPolynomial (Fin n) ℝ} (hh : h.IsHomogeneous ℓ)
    (hzero : MvPolynomial.diffOp (momentPoly f ℓ) h = 0) :
    ∫ x : EuclideanSpace ℝ (Fin n), MvPolynomial.eval (fun i ↦ x i) h * f x = 0 := by
  have hdiff := diffOp_momentPoly_eq_C_integral hf hh
  rw [hzero] at hdiff
  have hc := congrArg MvPolynomial.constantCoeff hdiff.symm
  rw [MvPolynomial.constantCoeff_C, map_zero, mul_eq_zero] at hc
  exact hc.resolve_left (pow_ne_zero _ (by norm_num))

private lemma ofFischer_mem_homogeneousSubmodule {n d : ℕ}
    {u : MvPolynomial.FischerSpace (Fin n) ℝ}
    (hu : u ∈ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ d).map
      (MvPolynomial.FischerSpace.equiv (σ := Fin n) (𝕜 := ℝ)).toLinearMap) :
    u.ofFischer ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ d := by
  obtain ⟨p, hp, hpu⟩ := hu
  rwa [← hpu, LinearEquiv.coe_coe, MvPolynomial.FischerSpace.equiv_apply,
    MvPolynomial.FischerSpace.ofFischer_toFischer]

/-- **Equivalence of polyharmonic moment conditions**: for `2 * k ≤ ℓ` and
`f ∈ C^∞_c(ℝ^n, ℝ)`, the following are equivalent:
(i) `momentPoly f ℓ = W * |ξ|^{2k}` for some homogeneous `W` of degree `ℓ - 2k`;
(ii) `∫ h(x) f(x) dx = 0` for all `k`-polyharmonic homogeneous polynomials `h` of degree `ℓ`;
(iii) `ker(Δ^k) ≤ ker(diffOp (momentPoly f ℓ))` on `homogeneousSubmodule (Fin n) ℝ ℓ`. -/
theorem equiv_tfae {n k ℓ : ℕ} (hℓ : 2 * k ≤ ℓ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsSmoothCompactSupp f) :
    [∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k) ∧
        momentPoly f ℓ = W * MvPolynomial.normSq (Fin n) ℝ ^ k,
      ∀ h : MvPolynomial (Fin n) ℝ, h.IsHomogeneous ℓ → MvPolynomial.laplacian^[k] h = 0 →
        ∫ x : EuclideanSpace ℝ (Fin n), MvPolynomial.eval (fun i ↦ x i) h * f x = 0,
      LinearMap.ker ((MvPolynomial.laplacian (σ := Fin n) (R := ℝ) ^ k).comp
        (MvPolynomial.homogeneousSubmodule (Fin n) ℝ ℓ).subtype) ≤
        LinearMap.ker ((MvPolynomial.diffOp (momentPoly f ℓ)).comp
          (MvPolynomial.homogeneousSubmodule (Fin n) ℝ ℓ).subtype)].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨W, -, hP⟩ h hh hlap
    refine integral_eq_zero_of_diffOp_momentPoly_eq_zero hf hh ?_
    rw [hP, map_mul, mul_apply_eq_comp, map_pow, diffOp_normSq_eq_laplacian,
      pow_apply_eq_iterate, hlap, map_zero]
  tfae_have 2 → 3 := by
    intro hii h hh
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      pow_apply_eq_iterate] at hh
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
    have hh_hom : (h : MvPolynomial (Fin n) ℝ).IsHomogeneous ℓ :=
      (MvPolynomial.mem_homogeneousSubmodule ℓ h.1).mp h.2
    rw [diffOp_momentPoly_eq_C_integral hf hh_hom, hii h.1 hh_hom hh, mul_zero, map_zero]
  tfae_have 3 → 1 := by
    intro hiii
    let V : Submodule ℝ (MvPolynomial.FischerSpace (Fin n) ℝ) :=
      (MvPolynomial.homogeneousSubmodule (Fin n) ℝ ℓ).map
        (MvPolynomial.FischerSpace.equiv (σ := Fin n) (𝕜 := ℝ)).toLinearMap
    let U : Submodule ℝ (MvPolynomial.FischerSpace (Fin n) ℝ) :=
      (MvPolynomial.homogeneousSubmodule (Fin n) ℝ (ℓ - 2 * k)).map
        (MvPolynomial.FischerSpace.equiv (σ := Fin n) (𝕜 := ℝ)).toLinearMap
    have hfinV : FiniteDimensional ℝ V :=
      Module.Finite.map (MvPolynomial.homogeneousSubmodule (Fin n) ℝ ℓ) _
    have hfinU : FiniteDimensional ℝ U :=
      Module.Finite.map (MvPolynomial.homogeneousSubmodule (Fin n) ℝ (ℓ - 2 * k)) _
    let T : ↥V →ₗ[ℝ] ↥U :=
      { toFun := fun q ↦ ⟨MvPolynomial.FischerSpace.toFischer
            (MvPolynomial.laplacian^[k] q.1.ofFischer),
          ⟨MvPolynomial.laplacian^[k] q.1.ofFischer,
            (MvPolynomial.mem_homogeneousSubmodule (ℓ - 2 * k) _).mpr <|
              laplacian_iterate_isHomogeneous ((MvPolynomial.mem_homogeneousSubmodule ℓ _).mp
                (ofFischer_mem_homogeneousSubmodule q.2)) k, rfl⟩⟩
        map_add' := fun q₁ q₂ ↦ Subtype.ext <| MvPolynomial.FischerSpace.ext <| by
          change MvPolynomial.laplacian^[k] (q₁.1.ofFischer + q₂.1.ofFischer) =
            MvPolynomial.laplacian^[k] q₁.1.ofFischer + MvPolynomial.laplacian^[k] q₂.1.ofFischer
          rw [← pow_apply_eq_iterate, ← pow_apply_eq_iterate, ← pow_apply_eq_iterate, map_add]
        map_smul' := fun c q ↦ Subtype.ext <| MvPolynomial.FischerSpace.ext <| by
          change MvPolynomial.laplacian^[k] (c • q.1.ofFischer) =
            c • MvPolynomial.laplacian^[k] q.1.ofFischer
          rw [← pow_apply_eq_iterate, ← pow_apply_eq_iterate, map_smul] }
    let S : ↥U →ₗ[ℝ] ↥V :=
      { toFun := fun w ↦ ⟨MvPolynomial.FischerSpace.toFischer
            (MvPolynomial.normSq (Fin n) ℝ ^ k * w.1.ofFischer),
          ⟨MvPolynomial.normSq (Fin n) ℝ ^ k * w.1.ofFischer,
            (MvPolynomial.mem_homogeneousSubmodule ℓ _).mpr <| by
              have hw_hom := (MvPolynomial.mem_homogeneousSubmodule (ℓ - 2 * k) _).mp
                (ofFischer_mem_homogeneousSubmodule w.2)
              simpa [show 2 * k + (ℓ - 2 * k) = ℓ by omega] using
                ((MvPolynomial.isHomogeneous_normSq (Fin n) ℝ).pow k).mul hw_hom, rfl⟩⟩
        map_add' := fun w₁ w₂ ↦ Subtype.ext <| MvPolynomial.FischerSpace.ext <| by
          change MvPolynomial.normSq (Fin n) ℝ ^ k * (w₁.1.ofFischer + w₂.1.ofFischer) = _
          rw [mul_add]; rfl
        map_smul' := fun c w ↦ Subtype.ext <| MvPolynomial.FischerSpace.ext <| by
          change MvPolynomial.normSq (Fin n) ℝ ^ k * (c • w.1.ofFischer) = _
          rw [mul_smul_comm]; rfl }
    have hS_adj : S = LinearMap.adjoint T := by
      rw [LinearMap.eq_adjoint_iff]
      intro w q
      rw [Submodule.coe_inner, Submodule.coe_inner]
      change ⟪MvPolynomial.FischerSpace.toFischer
          (MvPolynomial.normSq (Fin n) ℝ ^ k * w.1.ofFischer),
          MvPolynomial.FischerSpace.toFischer q.1.ofFischer⟫_ℝ =
        ⟪MvPolynomial.FischerSpace.toFischer w.1.ofFischer,
          MvPolynomial.FischerSpace.toFischer (MvPolynomial.laplacian^[k] q.1.ofFischer)⟫_ℝ
      rw [MvPolynomial.FischerSpace.inner_toFischer, MvPolynomial.FischerSpace.inner_toFischer]
      exact fischerInner_normSq_pow_mul_left n k w.1.ofFischer q.1.ofFischer
    let pV : ↥V := ⟨MvPolynomial.FischerSpace.toFischer (momentPoly f ℓ),
      ⟨momentPoly f ℓ, (MvPolynomial.mem_homogeneousSubmodule ℓ _).mpr
        (isHomogeneous_momentPoly f ℓ), rfl⟩⟩
    have hpV_orth : pV ∈ (LinearMap.ker T)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro q hq
      rw [LinearMap.mem_ker] at hq
      have hq_lap : MvPolynomial.laplacian^[k] q.1.ofFischer = 0 := by
        have hzero : (0 : MvPolynomial.FischerSpace (Fin n) ℝ).ofFischer = 0 := rfl
        simpa [T, hzero] using congrArg (fun x : ↥U ↦ x.1.ofFischer) hq
      have hq_ker : (⟨q.1.ofFischer, ofFischer_mem_homogeneousSubmodule q.2⟩ :
          MvPolynomial.homogeneousSubmodule (Fin n) ℝ ℓ) ∈
          LinearMap.ker ((MvPolynomial.laplacian (σ := Fin n) (R := ℝ) ^ k).comp
            (MvPolynomial.homogeneousSubmodule (Fin n) ℝ ℓ).subtype) := by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
          pow_apply_eq_iterate, hq_lap]
      have hq_diff := hiii hq_ker
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype] at hq_diff
      have hfb : MvPolynomial.fischerBilin (Fin n) ℝ (momentPoly f ℓ) q.1.ofFischer = 0 := by
        rw [← MvPolynomial.constantCoeff_diffOp_eq_fischerBilin, hq_diff, map_zero]
      have hfi : MvPolynomial.fischerInner (momentPoly f ℓ) q.1.ofFischer = 0 := by
        have hmap_id : MvPolynomial.map (starRingEnd ℝ) (momentPoly f ℓ) = momentPoly f ℓ := by
          ext α; rw [MvPolynomial.coeff_map, starRingEnd_apply, star_trivial]
        rw [MvPolynomial.fischerInner_eq_fischerBilin_map_conj, hmap_id, hfb]
      rw [real_inner_comm, Submodule.coe_inner]
      change ⟪MvPolynomial.FischerSpace.toFischer (momentPoly f ℓ),
        MvPolynomial.FischerSpace.toFischer q.1.ofFischer⟫_ℝ = 0
      rwa [MvPolynomial.FischerSpace.inner_toFischer]
    rw [LinearMap.orthogonal_ker T, ← hS_adj, LinearMap.mem_range] at hpV_orth
    obtain ⟨w, hw⟩ := hpV_orth
    have hw_hom : w.1.ofFischer.IsHomogeneous (ℓ - 2 * k) :=
      (MvPolynomial.mem_homogeneousSubmodule (ℓ - 2 * k) _).mp
        (ofFischer_mem_homogeneousSubmodule w.2)
    have hmul_eq : MvPolynomial.normSq (Fin n) ℝ ^ k * w.1.ofFischer = momentPoly f ℓ := by
      simpa [S, pV] using congrArg (fun x : ↥V ↦ x.1.ofFischer) hw
    exact ⟨w.1.ofFischer, hw_hom, hmul_eq.symm.trans (mul_comm _ _)⟩
  tfae_finish

/-- Equivalence between `|ξ|^{2k}` divisibility of `momentPoly f ℓ` and vanishing of integrals
against `k`-polyharmonic homogeneous polynomials of degree `ℓ`. -/
theorem momentPoly_eq_mul_normSq_pow_iff {n k ℓ : ℕ} (hℓ : 2 * k ≤ ℓ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothCompactSupp f) :
    (∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k) ∧
        momentPoly f ℓ = W * MvPolynomial.normSq (Fin n) ℝ ^ k) ↔
      ∀ h : MvPolynomial (Fin n) ℝ, h.IsHomogeneous ℓ → MvPolynomial.laplacian^[k] h = 0 →
        ∫ x : EuclideanSpace ℝ (Fin n), MvPolynomial.eval (fun i ↦ x i) h * f x = 0 :=
  (equiv_tfae hℓ hf).out 1 2

/-- Equivalence between vanishing of integrals against `k`-polyharmonic homogeneous polynomials of
degree `ℓ` and the kernel inclusion `ker(Δ^k) ≤ ker(diffOp (momentPoly f ℓ))`. -/
theorem polyharmonic_integral_iff_ker_laplacian_le_ker_diffOp {n k ℓ : ℕ} (hℓ : 2 * k ≤ ℓ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothCompactSupp f) :
    (∀ h : MvPolynomial (Fin n) ℝ, h.IsHomogeneous ℓ → MvPolynomial.laplacian^[k] h = 0 →
        ∫ x : EuclideanSpace ℝ (Fin n), MvPolynomial.eval (fun i ↦ x i) h * f x = 0) ↔
      LinearMap.ker ((MvPolynomial.laplacian (σ := Fin n) (R := ℝ) ^ k).comp
        (MvPolynomial.homogeneousSubmodule (Fin n) ℝ ℓ).subtype) ≤
        LinearMap.ker ((MvPolynomial.diffOp (momentPoly f ℓ)).comp
          (MvPolynomial.homogeneousSubmodule (Fin n) ℝ ℓ).subtype) :=
  (equiv_tfae hℓ hf).out 2 3

/-- Equivalence between `|ξ|^{2k}` divisibility of `momentPoly f ℓ` and the kernel inclusion
`ker(Δ^k) ≤ ker(diffOp (momentPoly f ℓ))`. -/
theorem momentPoly_eq_mul_normSq_pow_iff_ker {n k ℓ : ℕ} (hℓ : 2 * k ≤ ℓ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothCompactSupp f) :
    (∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k) ∧
        momentPoly f ℓ = W * MvPolynomial.normSq (Fin n) ℝ ^ k) ↔
      LinearMap.ker ((MvPolynomial.laplacian (σ := Fin n) (R := ℝ) ^ k).comp
        (MvPolynomial.homogeneousSubmodule (Fin n) ℝ ℓ).subtype) ≤
        LinearMap.ker ((MvPolynomial.diffOp (momentPoly f ℓ)).comp
          (MvPolynomial.homogeneousSubmodule (Fin n) ℝ ℓ).subtype) :=
  (equiv_tfae hℓ hf).out 1 3

end EquivLemma

/-! ### Section 4: Vanishing and Polyharmonic Moment Conditions -/

section MomentConditions

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The vanishing moment condition of order `m`: all moments `∫ x^γ f(x) dx` with `|γ| ≤ m`
vanish. -/
def VanishingMomentCond (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → E) : Prop :=
  ∀ γ : Fin n →₀ ℕ, ∑ i, γ i ≤ m → momentPos f γ = 0

/-- Definitional characterization of `VanishingMomentCond`. -/
theorem vanishingMomentCond_def (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → E) :
    VanishingMomentCond m f ↔ ∀ γ : Fin n →₀ ℕ, ∑ i, γ i ≤ m → momentPos f γ = 0 := Iff.rfl

/-- `VanishingMomentCond m f` expressed in terms of alternating moments `momentNeg`. -/
theorem vanishingMomentCond_iff_momentNeg (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → E) :
    VanishingMomentCond m f ↔ ∀ γ : Fin n →₀ ℕ, ∑ i, γ i ≤ m → momentNeg f γ = 0 := by
  simp only [vanishingMomentCond_def, momentNeg_eq_zero_iff_momentPos_eq_zero]

/-- Continuous linear maps preserve `VanishingMomentCond` on `C^∞_c(ℝ^n, E)`. -/
theorem vanishingMomentCond_comp_clm [CompleteSpace E] (L : E →L[ℝ] F) {m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (h : VanishingMomentCond m f) :
    VanishingMomentCond m (fun x ↦ L (f x)) := by
  intro γ hγ
  by_cases hF : CompleteSpace F
  · rw [← ContinuousLinearMap.map_momentPos L hf γ, h γ hγ, L.map_zero]
  · simp [momentPos_def, integral_of_not_completeSpace hF]

/-- The `k`-polyharmonic moment condition of order `m`: `f` integrates to `0` against every
`k`-polyharmonic homogeneous polynomial of degree `ℓ ≤ m`. -/
def PolyharmonicMomentCond (k m : ℕ) (f : EuclideanSpace ℝ (Fin n) → E) : Prop :=
  ∀ ℓ ≤ m, ∀ h : MvPolynomial (Fin n) ℝ, h.IsHomogeneous ℓ → MvPolynomial.laplacian^[k] h = 0 →
    ∫ x : EuclideanSpace ℝ (Fin n), (MvPolynomial.eval (fun i ↦ x i) h) • f x = 0

/-- Definitional characterization of `PolyharmonicMomentCond`. -/
theorem polyharmonicMomentCond_def (k m : ℕ) (f : EuclideanSpace ℝ (Fin n) → E) :
    PolyharmonicMomentCond k m f ↔
      ∀ ℓ ≤ m, ∀ h : MvPolynomial (Fin n) ℝ, h.IsHomogeneous ℓ → MvPolynomial.laplacian^[k] h = 0 →
        ∫ x : EuclideanSpace ℝ (Fin n), (MvPolynomial.eval (fun i ↦ x i) h) • f x = 0 :=
  Iff.rfl

/-- Under `PolyharmonicMomentCond k m f`, every alternating moment of degree `|γ| ≤ m` and
`|γ| < 2 * k` vanishes. -/
theorem polyharmonicMomentCond_lt_momentNeg_eq_zero {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : PolyharmonicMomentCond k m f)
    {γ : Fin n →₀ ℕ} (hγm : ∑ i, γ i ≤ m) (hγk : ∑ i, γ i < 2 * k) :
    momentNeg f γ = 0 := by
  rw [momentNeg_eq_zero_iff_momentPos_eq_zero]
  let ℓ := ∑ i, γ i
  have hhom : (MvPolynomial.monomial γ (1 : ℝ)).IsHomogeneous ℓ :=
    MvPolynomial.isHomogeneous_monomial 1 (by simp [ℓ, Finsupp.degree_eq_sum])
  have hlap : MvPolynomial.laplacian^[k] (MvPolynomial.monomial γ (1 : ℝ)) = 0 :=
    laplacian_iterate_eq_zero_of_two_mul_gt hhom hγk
  have hint := hf ℓ hγm (MvPolynomial.monomial γ (1 : ℝ)) hhom hlap
  simpa [momentPos_def, MvPolynomial.eval_monomial] using hint

/-- Continuous linear maps preserve `PolyharmonicMomentCond` on `C^∞_c(ℝ^n, E)`. -/
theorem polyharmonicMomentCond_comp_clm [CompleteSpace E] (L : E →L[ℝ] F) {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (h : PolyharmonicMomentCond k m f) :
    PolyharmonicMomentCond k m (fun x ↦ L (f x)) := by
  intro ℓ hℓ p hp hlap
  by_cases hF : CompleteSpace F
  · have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (MvPolynomial.eval (fun i ↦ x i) p) • L (f x)) =
        fun x ↦ L ((MvPolynomial.eval (fun i ↦ x i) p) • f x) := by
      ext x
      rw [L.map_smul]
    rw [heq, L.integral_comp_comm (hf.integrable_eval_smul p), h ℓ hℓ p hp hlap, L.map_zero]
  · simp [integral_of_not_completeSpace hF]

/-- Characterization of `PolyharmonicMomentCond k m f` for `C^∞_c(ℝ^n, E)` via dual functionals
`L : E →L[ℝ] ℝ` and factorization of `momentPoly (fun x ↦ L (f x)) ℓ` by `|ξ|^{2k}`. -/
theorem polyharmonicMomentCond_iff_momentPoly [CompleteSpace E] {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f) :
    PolyharmonicMomentCond k m f ↔
      ∀ L : E →L[ℝ] ℝ, ∀ ℓ ≤ m,
        (ℓ < 2 * k → momentPoly (fun x ↦ L (f x)) ℓ = 0) ∧
        (2 * k ≤ ℓ → ∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k) ∧
          momentPoly (fun x ↦ L (f x)) ℓ = W * MvPolynomial.normSq (Fin n) ℝ ^ k) := by
  constructor
  · intro hcond L ℓ hℓ
    have hLcond : PolyharmonicMomentCond k m (fun x ↦ L (f x)) :=
      polyharmonicMomentCond_comp_clm L hf hcond
    refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
    · rw [momentPoly_eq_zero_iff]
      intro γ hγ
      exact polyharmonicMomentCond_lt_momentNeg_eq_zero hLcond (hγ ▸ hℓ) (hγ ▸ hlt)
    · refine (momentPoly_eq_mul_normSq_pow_iff hge (hf.comp_clm L)).mpr fun h hh hlap ↦ ?_
      simpa only [smul_eq_mul] using hLcond ℓ hℓ h hh hlap
  · intro hdual ℓ hℓ h hh hlap
    rw [SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ)]
    intro L
    rw [← L.integral_comp_comm (hf.integrable_eval_smul h)]
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        L ((MvPolynomial.eval (fun i ↦ x i) h) • f x)) =
        fun x ↦ MvPolynomial.eval (fun i ↦ x i) h * L (f x) := by
      ext x
      rw [L.map_smul, smul_eq_mul]
    rw [heq]
    rcases lt_or_ge ℓ (2 * k) with hlt | hge
    · refine integral_eq_zero_of_diffOp_momentPoly_eq_zero (hf.comp_clm L) hh ?_
      rw [(hdual L ℓ hℓ).1 hlt, map_zero, LinearMap.zero_apply]
    · exact (momentPoly_eq_mul_normSq_pow_iff hge (hf.comp_clm L)).mp
        ((hdual L ℓ hℓ).2 hge) h hh hlap

end MomentConditions

end Papers.arxiv_2610_11048
