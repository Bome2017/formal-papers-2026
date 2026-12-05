module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Quantitative universality for
   products of i.i.d. random matrices", arXiv:2609.10899, https://arxiv.org/abs/2609.10899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Papers.arxiv_2609_10899.RectangularUniversality

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Papers.arxiv_2609_10899.FlagUniversality
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Quantitative Universality over General Finite Local Rings and Quotients `R / 𝔪^a`

This module formalizes Subsection 2.6 of `arXiv:2609.10899` (`RandomMatrixProducts-FinalDraft.tex`)
and provides concrete intended-domain non-vacuity witnesses on `ZMod (3 ^ 2)` and
`DualNumber (ZMod 3)`.

## Main declarations

* `Papers.arxiv_2609_10899.telescopingTuplePMF_map_listProd_eq`,
  `Papers.arxiv_2609_10899.localRing_square_telescoping_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_square_prod_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_square_prod_invariant_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_square_prod_cokernel_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_square_prod_det_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_square_prod_colSpan_tvDist_lt`: Subsection 2.6
  universality for products of square i.i.d. random matrices over finite commutative local rings.
* `Papers.arxiv_2609_10899.localRing_square_partialProd_invariant_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_square_partialProd_cokernel_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_square_partialProd_det_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_square_partialProd_colSpan_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_square_partialProd_joint_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_square_colSpanFlag_tvDist_lt`,
  `Papers.arxiv_2609_10899.exists_localRing_square_partialProd_exp_decay_of_lvov`: Subsection 2.6
  joint universality for partial products and flags over finite local rings.
* `Papers.arxiv_2609_10899.rectLocalRingErrorBound`,
  `Papers.arxiv_2609_10899.localRing_rect_telescoping_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_rect_prod_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_rect_partialProd_invariant_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_rect_prod_invariant_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_rect_cokernel_flag_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_rect_colSpan_flag_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_rect_colSpanFlag_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_rect_prod_cokernel_tvDist_lt`,
  `Papers.arxiv_2609_10899.localRing_rect_prod_colSpan_tvDist_lt`: Subsection 2.6 rectangular
  analogues over general finite local rings.
* `Papers.arxiv_2609_10899.QuotMaxPow`, `Papers.arxiv_2609_10899.quotMaxPowResidueFieldEquiv`,
  `Papers.arxiv_2609_10899.quotMaxPow_residue_norms_invariant`,
  `Papers.arxiv_2609_10899.kConstantUpperBound_quotMaxPow_mono`,
  `Papers.arxiv_2609_10899.maxNonUnitFourierNorm_quotMaxPow_mono`,
  `Papers.arxiv_2609_10899.kConstantDecayExponent_quotMaxPow_mono`: Observation 2.6.1 on
  quotients `R ⧸ 𝔪^a` as `a` increases.
* `Papers.arxiv_2609_10899.nonVacuity_zmod_nine`,
  `Papers.arxiv_2609_10899.nonVacuity_dualNumber_zmod_three`,
  `Papers.arxiv_2609_10899.nonVacuity_zmod_nine_colSpanFlag_strict`: intended-domain non-vacuity
  and sharpness witnesses on `ZMod (3 ^ 2)` and `DualNumber (ZMod 3)`.

## Source correspondence

* Subsection 2.6 (`RandomMatrixProducts-FinalDraft.tex`, lines 669–689): finite local ring
  analogues of the square, partial-product, and rectangular universality theorems, together with
  Observation 2.6.1 for quotients `R ⧸ 𝔪^a`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_10899

open scoped BigOperators ENNReal MatrixGroups
open ProbabilityTheory

section SquareLocalRings

private lemma residueField_ringChar_prime_general
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] :
    Nat.Prime (ringChar (IsLocalRing.ResidueField R)) := by
  have _ : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective (IsLocalRing.residue R) Ideal.Quotient.mk_surjective
  have hne0 : ringChar (IsLocalRing.ResidueField R) ≠ 0 := by
    intro h0
    have hsub : ∀ a b : ℕ, a ≤ b →
        (a : IsLocalRing.ResidueField R) = (b : IsLocalRing.ResidueField R) → a = b := by
      intro a b hab heq
      have hsub0 : ((b - a : ℕ) : IsLocalRing.ResidueField R) = 0 := by
        rw [Nat.cast_sub hab, heq, sub_self]
      have hdvd : ringChar (IsLocalRing.ResidueField R) ∣ b - a :=
        (ringChar.spec (IsLocalRing.ResidueField R) (b - a)).mp hsub0
      rw [h0] at hdvd
      omega
    have hinj : Function.Injective (Nat.cast : ℕ → IsLocalRing.ResidueField R) := by
      intro m n hmn
      rcases le_total m n with hle | hle
      · exact hsub m n hle hmn
      · exact (hsub n m hle hmn.symm).symm
    exact not_injective_infinite_finite (Nat.cast : ℕ → IsLocalRing.ResidueField R) hinj
  have _ : NeZero (ringChar (IsLocalRing.ResidueField R)) := ⟨hne0⟩
  have _ : Fact (0 < ringChar (IsLocalRing.ResidueField R)) := ⟨Nat.pos_of_ne_zero hne0⟩
  exact (CharP.char_is_prime_of_pos (IsLocalRing.ResidueField R)
    (ringChar (IsLocalRing.ResidueField R))).out

/-- Pushing `telescopingTuplePMF k N H ξ` forward along `(List.ofFn ·).prod` yields the
distribution of `(M_1 ⋯ M_k) * G` where `Ms ~ iidMatrixTuplePMF k N ξ` and
`G ~ haarSubgroupPMF H`. -/
theorem telescopingTuplePMF_map_listProd_eq
    {R : Type*} [Ring R] [Finite R] {k N : ℕ} (hk : 0 < k)
    (H : Subgroup (GL (Fin N) R)) (ξ : PMF R) :
    (telescopingTuplePMF k N H ξ).map (fun Xs => (List.ofFn Xs).prod) =
      (iidMatrixProdPMF k N ξ).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val := by
  classical
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ m =>
      let _ : Fintype R := Fintype.ofFinite R
      let _ : Fintype (GL (Fin N) R) := Fintype.ofFinite _
      rw [telescopingTuplePMF_def, iidMatrixProdPMF_def, PMF.map_bind, PMF.bind_map]
      refine congrArg (PMF.bind (iidMatrixTuplePMF (m + 1) N ξ)) (funext fun Ms => ?_)
      rw [PMF.map_comp]
      have hprod : ∀ Gs : Fin (m + 1) → GL (Fin N) R,
          (List.ofFn (telescopingTuple Ms Gs)).prod =
            (List.ofFn Ms).prod * (Gs (Fin.last m) : Matrix (Fin N) (Fin N) R) := fun Gs => by
        rw [← partialProd_last_eq_listProd, partialProd_telescopingTuple,
          partialProd_last_eq_listProd]
      simp_rw [Function.comp_def, hprod]
      have hcomp := PMF.map_comp (p := prodPMF fun _ : Fin (m + 1) => haarSubgroupPMF H)
        (f := fun Gs : Fin (m + 1) → GL (Fin N) R => Gs (Fin.last m))
        (fun g : GL (Fin N) R => (List.ofFn Ms).prod * g.val)
      rw [map_eval_prodPMF (fun _ : Fin (m + 1) => haarSubgroupPMF H) (Fin.last m)] at hcomp
      exact hcomp.symm

/-- Quantitative total variation bound for the square telescoping tuple
`(M_1 G_1, G_1⁻¹ M_2 G_2, ..., G_{k-1}⁻¹ M_k G_k)` against `k` independent uniform `N × N`
matrices over a finite local commutative ring `R`. -/
theorem localRing_square_telescoping_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k N : ℕ}
    (hk : 0 < k) (hN : 0 < N) {H : Subgroup (GL (Fin N) R)}
    (hEH : TauCeti.elementarySubgroup (Fin N) R ≤ H) :
    pmfTvDist (telescopingTuplePMF k N H ξ) (uniformMatrixTuplePMF R k N) <
      (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ N +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ N +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N) := by
  let _ : Fintype R := Fintype.ofFinite R
  have h1 := singleMatrixLocalRingEst_of_subgroup hest hN H hEH N
  rw [show ε * ((N : ℝ) + (N : ℝ)) = 2 * ε * (N : ℝ) by ring,
    show max ((N : ℤ) - (N : ℤ)) 0 = 0 by simp, zpow_zero, mul_one] at h1
  simpa only [mul_assoc] using telescopingTuplePMF_tvDist_lt hk H ξ h1

/-- Quantitative universality for products `(M_1 ⋯ M_k) * G` of `k` independent i.i.d. `N × N`
random matrices over a finite local commutative ring `R` and `G ~ haarSubgroupPMF H` with
`E_N(R) ≤ H`. -/
theorem localRing_square_prod_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k N : ℕ}
    (hk : 0 < k) (hN : 0 < N) {H : Subgroup (GL (Fin N) R)}
    (hEH : TauCeti.elementarySubgroup (Fin N) R ≤ H) :
    pmfTvDist ((iidMatrixProdPMF k N ξ).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val)
        (uniformMatrixProdPMF R k N) <
      (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ N +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ N +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N) := by
  rw [← telescopingTuplePMF_map_listProd_eq hk H ξ, uniformMatrixProdPMF_def]
  exact (pmfTvDist_map_le _ _ _).trans_lt (localRing_square_telescoping_tvDist_lt hest hk hN hEH)

/-- Quantitative universality for joint right-`SL`-invariant partial-product statistics
`j ↦ f (M_1 ⋯ M_j)` over a finite local commutative ring `R`. -/
theorem localRing_square_partialProd_invariant_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k N : ℕ}
    (hk : 0 < k) (hN : 0 < N) {α : Type*} (f : Matrix (Fin N) (Fin N) R → α)
    (hf : IsRightSLInvariant f) :
    pmfTvDist ((iidMatrixTuplePMF k N ξ).map (fun Ms j => f (partialProd Ms j)))
        ((uniformMatrixTuplePMF R k N).map (fun Us j => f (partialProd Us j))) <
      (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ N +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ N +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N) := by
  rw [← telescopingTuplePMF_map_partialProd_eq k N
    (Matrix.specialLinearSubgroup N R) le_rfl ξ f hf]
  exact (pmfTvDist_map_le _ _ _).trans_lt (localRing_square_telescoping_tvDist_lt hest hk hN
    (Matrix.elementarySubgroup_le_specialLinearSubgroup N R))

/-- Quantitative universality for any right-`SL_N(R)`-invariant statistic `f (M_1 ⋯ M_k)` of a
product of `k` independent i.i.d. `N × N` matrices over a finite local commutative ring `R`. -/
theorem localRing_square_prod_invariant_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k N : ℕ}
    (hk : 0 < k) (hN : 0 < N) {α : Type*} (f : Matrix (Fin N) (Fin N) R → α)
    (hf : IsRightSLInvariant f) :
    pmfTvDist ((iidMatrixProdPMF k N ξ).map f) ((uniformMatrixProdPMF R k N).map f) <
      (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ N +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ N +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N) := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ m =>
      have hmap_eq : ∀ P : PMF (Fin (m + 1) → Matrix (Fin N) (Fin N) R),
          (P.map fun Ms => (List.ofFn Ms).prod).map f =
            (P.map fun Ms j => f (partialProd Ms j)).map (fun v => v (Fin.last m)) := fun P => by
        rw [PMF.map_comp, PMF.map_comp]
        congr 1
        ext Ms
        simp only [Function.comp_def, partialProd_last_eq_listProd]
      rw [iidMatrixProdPMF_def, uniformMatrixProdPMF_def, hmap_eq, hmap_eq]
      exact (pmfTvDist_map_le (fun v : Fin (m + 1) → α => v (Fin.last m)) _ _).trans_lt
        (localRing_square_partialProd_invariant_tvDist_lt hest hk hN f hf)

/-- Quantitative universality of cokernels `coker(M_1 ⋯ M_k)` over a finite local commutative
ring `R`. -/
theorem localRing_square_prod_cokernel_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K)
    {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    pmfTvDist ((iidMatrixProdPMF k N ξ).map cokernelIsoClass)
        ((uniformMatrixProdPMF R k N).map cokernelIsoClass) <
      (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ N +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ N +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N) :=
  localRing_square_prod_invariant_tvDist_lt hest hk hN cokernelIsoClass
    (cokernelIsoClass_isRightGLInvariant N N).isRightSLInvariant

/-- Quantitative universality of determinants `det(M_1 ⋯ M_k)` over a finite local commutative
ring `R`. -/
theorem localRing_square_prod_det_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K)
    {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    pmfTvDist ((iidMatrixProdPMF k N ξ).map Matrix.det)
        ((uniformMatrixProdPMF R k N).map Matrix.det) <
      (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ N +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ N +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N) :=
  localRing_square_prod_invariant_tvDist_lt hest hk hN Matrix.det (det_isRightSLInvariant N)

/-- Quantitative universality of column spans `im(M_1 ⋯ M_k)` over a finite local commutative
ring `R`. -/
theorem localRing_square_prod_colSpan_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K)
    {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    pmfTvDist ((iidMatrixProdPMF k N ξ).map colSpan)
        ((uniformMatrixProdPMF R k N).map colSpan) <
      (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ N +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ N +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N) :=
  localRing_square_prod_invariant_tvDist_lt hest hk hN colSpan
    (colSpan_isRightGLInvariant N N).isRightSLInvariant

/-- Joint quantitative universality for partial-product cokernels
`j ↦ cokernelIsoClass (M_1 ⋯ M_j)` over a finite local commutative ring `R`. -/
theorem localRing_square_partialProd_cokernel_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K)
    {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    pmfTvDist ((iidMatrixTuplePMF k N ξ).map (fun Ms j => cokernelIsoClass (partialProd Ms j)))
        ((uniformMatrixTuplePMF R k N).map (fun Us j => cokernelIsoClass (partialProd Us j))) <
      (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ N +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ N +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N) :=
  localRing_square_partialProd_invariant_tvDist_lt hest hk hN cokernelIsoClass
    (cokernelIsoClass_isRightGLInvariant N N).isRightSLInvariant

/-- Joint quantitative universality for partial-product determinants `j ↦ det(M_1 ⋯ M_j)` over a
finite local commutative ring `R`. -/
theorem localRing_square_partialProd_det_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K)
    {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    pmfTvDist ((iidMatrixTuplePMF k N ξ).map (fun Ms j => (partialProd Ms j).det))
        ((uniformMatrixTuplePMF R k N).map (fun Us j => (partialProd Us j).det)) <
      (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ N +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ N +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N) :=
  localRing_square_partialProd_invariant_tvDist_lt hest hk hN Matrix.det
    (det_isRightSLInvariant N)

/-- Joint quantitative universality for partial-product column spans `j ↦ colSpan(M_1 ⋯ M_j)`
over a finite local commutative ring `R`. -/
theorem localRing_square_partialProd_colSpan_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K)
    {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    pmfTvDist ((iidMatrixTuplePMF k N ξ).map (fun Ms j => colSpan (partialProd Ms j)))
        ((uniformMatrixTuplePMF R k N).map (fun Us j => colSpan (partialProd Us j))) <
      (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ N +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ N +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N) :=
  localRing_square_partialProd_invariant_tvDist_lt hest hk hN colSpan
    (colSpan_isRightGLInvariant N N).isRightSLInvariant

/-- Joint quantitative universality for the triple `(colSpan, cokernelIsoClass, det)` across all
partial products `M_1 ⋯ M_j` over a finite local commutative ring `R`. -/
theorem localRing_square_partialProd_joint_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K)
    {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    pmfTvDist
        ((iidMatrixTuplePMF k N ξ).map fun Ms j =>
          (colSpan (partialProd Ms j), cokernelIsoClass (partialProd Ms j),
            Matrix.det (partialProd Ms j)))
        ((uniformMatrixTuplePMF R k N).map fun Us j =>
          (colSpan (partialProd Us j), cokernelIsoClass (partialProd Us j),
            Matrix.det (partialProd Us j))) <
      (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ N +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ N +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N) :=
  localRing_square_partialProd_invariant_tvDist_lt hest hk hN _
    (colSpan_cokernel_det_isRightSLInvariant R N)

/-- Quantitative universality of the nested column-span flag `colSpanFlag` over a finite local
commutative ring `R`. -/
theorem localRing_square_colSpanFlag_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K)
    {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    pmfTvDist ((iidMatrixTuplePMF k N ξ).map colSpanFlag)
        ((uniformMatrixTuplePMF R k N).map colSpanFlag) <
      (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ N +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ N +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N) := by
  have hinv : (telescopingTuplePMF k N (Matrix.specialLinearSubgroup N R) ξ).map colSpanFlag =
      (iidMatrixTuplePMF k N ξ).map colSpanFlag := by
    let _ : Fintype R := Fintype.ofFinite R
    let _ : Fintype (GL (Fin N) R) := Fintype.ofFinite _
    rw [telescopingTuplePMF_def, PMF.map_bind]
    conv_rhs => rw [← PMF.bind_pure (iidMatrixTuplePMF k N ξ), PMF.map_bind]
    refine congrArg (PMF.bind (iidMatrixTuplePMF k N ξ)) (funext fun Ms => ?_)
    have hconst : (colSpanFlag ∘ fun Gs : Fin k → GL (Fin N) R => telescopingTuple Ms Gs) =
        fun _ => colSpanFlag Ms := funext fun Gs =>
      (colSpanFlag_eq_iff (telescopingTuple Ms Gs) Ms).mpr fun j => by
        rw [partialProd_telescopingTuple, colSpan_mul_gl]
    rw [PMF.map_comp, hconst, PMF.pure_map]
    ext y
    rw [PMF.map_apply]
    classical
    by_cases hy : y = colSpanFlag Ms
    · simp only [hy, ↓reduceIte, PMF.pure_apply_self]
      exact PMF.tsum_coe _
    · simp [hy]
  rw [← hinv]
  exact (pmfTvDist_map_le colSpanFlag _ _).trans_lt (localRing_square_telescoping_tvDist_lt
    hest hk hN (Matrix.elementarySubgroup_le_specialLinearSubgroup N R))

/-- Conditional exponential universality in Subsection 2.6 for partial products of square i.i.d.
matrices over any finite local commutative ring `R`, assuming
`LvovLocalRingUniversalityHypothesis`, two support points differing by a unit, and non-affinity
in proper subrings. -/
theorem exists_localRing_square_partialProd_exp_decay_of_lvov.{v, w}
    (hlvov : LvovLocalRingUniversalityHypothesis.{v})
    {R : Type v} [CommRing R] [IsLocalRing R] [Finite R]
    (ξ : PMF R)
    (hunit : ∃ x₁ ∈ ξ.support, ∃ x₂ ∈ ξ.support, IsUnit (x₁ - x₂))
    (haff : NotAffineProperSubring R ξ) :
    let _ : Fintype R := Fintype.ofFinite R
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (k N : ℕ), 0 < k → 0 < N →
      ∀ {α : Type w} (f : Matrix (Fin N) (Fin N) R → α), IsRightSLInvariant f →
        pmfTvDist ((iidMatrixTuplePMF k N ξ).map (fun Ms j => f (partialProd Ms j)))
            ((uniformMatrixTuplePMF R k N).map (fun Us j => f (partialProd Us j))) <
          (k : ℝ) * C * Real.exp (-c * (N : ℝ)) := by
  let _ : Fintype R := Fintype.ofFinite R
  have _ : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective (IsLocalRing.residue R) Ideal.Quotient.mk_surjective
  let _ : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  have hp_prime : Nat.Prime (ringChar (IsLocalRing.ResidueField R)) :=
    residueField_ringChar_prime_general R
  have hp_pos : (0 : ℝ) < (ringChar (IsLocalRing.ResidueField R) : ℝ) :=
    Nat.cast_pos.mpr hp_prime.pos
  have hp_inv_lt1 : 1 / (ringChar (IsLocalRing.ResidueField R) : ℝ) < 1 := by
    rw [div_lt_one hp_pos]
    exact_mod_cast hp_prime.one_lt
  let l2 : ℝ := pmfL2Norm (ξ.map (IsLocalRing.residue R))
  let linf : ℝ := pmfLInfNorm (ξ.map (IsLocalRing.residue R))
  let r : ℝ := max l2 (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ))
  have hr_pos : 0 < r := lt_of_lt_of_le (div_pos zero_lt_one hp_pos) (le_max_right _ _)
  have hnc : NotConcentratedModMaximalIdeal R ξ :=
    (notConcentratedModMaximalIdeal_iff_exists_unit_diff R ξ).mpr hunit
  have hl2_lt1 : l2 < 1 := (notConcentratedModMaximalIdeal_iff_pmfL2Norm_lt_one R ξ).mp hnc
  have hr_lt1 : r < 1 := max_lt hl2_lt1 hp_inv_lt1
  let ε : ℝ := -Real.log r / 4
  let c : ℝ := -Real.log r / 2
  have hε_pos : 0 < ε := by have := Real.log_neg hr_pos hr_lt1; dsimp [ε]; linarith
  have hc_pos : 0 < c := by have := Real.log_neg hr_pos hr_lt1; dsimp [c]; linarith
  obtain ⟨hgen, _⟩ := lvovLocalRingUniversalityHypothesis_iff.mp hlvov
  obtain ⟨K, hKpos, hest, _⟩ := hgen ξ haff hε_pos
  refine ⟨3 * K, by positivity, c, hc_pos, fun k N hk hN α f hf => ?_⟩
  have hbase := localRing_square_partialProd_invariant_tvDist_lt hest hk hN f hf
  have hl2_le : l2 ≤ r := le_max_left _ _
  have hlinf_le : linf ≤ r := (pmfLInfNorm_le_pmfL2Norm _).trans hl2_le
  have hp_le : 1 / (ringChar (IsLocalRing.ResidueField R) : ℝ) ≤ r := le_max_right _ _
  have hsum_pow : l2 ^ N + linf ^ N + (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N ≤
      3 * r ^ N := by
    have h1 : l2 ^ N ≤ r ^ N := pow_le_pow_left₀ (pmfL2Norm_nonneg _) hl2_le N
    have h2 : linf ^ N ≤ r ^ N := pow_le_pow_left₀ (pmfLInfNorm_nonneg _) hlinf_le N
    have h3 : (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N ≤ r ^ N :=
      pow_le_pow_left₀ (by positivity) hp_le N
    linarith
  have hexp_eq : Real.exp (2 * ε * (N : ℝ)) * r ^ N = Real.exp (-c * (N : ℝ)) := by
    rw [← Real.rpow_natCast r N, Real.rpow_def_of_pos hr_pos, ← Real.exp_add]
    congr 1
    dsimp [ε, c]
    ring
  refine hbase.trans_le ?_
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hexp_nn : 0 ≤ Real.exp (2 * ε * (N : ℝ)) := Real.exp_nonneg _
  calc
    (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) *
        (l2 ^ N + linf ^ N + (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N)
      ≤ (k : ℝ) * K * Real.exp (2 * ε * (N : ℝ)) * (3 * r ^ N) := by
          gcongr
    _ = (k : ℝ) * (3 * K) * (Real.exp (2 * ε * (N : ℝ)) * r ^ N) := by ring
    _ = (k : ℝ) * (3 * K) * Real.exp (-c * (N : ℝ)) := by rw [hexp_eq]

end SquareLocalRings

section RectangularLocalRings

/-- Clamped rectangular error bound over a finite local commutative ring `R`:
`K * ∑ i, exp(ε (m_i + n_i)) * (#R)^{max(m_i - n_i, 0)} *
  (‖ξ mod 𝔪‖_2^{m_i} + ‖ξ mod 𝔪‖_∞^{n_i} + p^{-m_i})`. -/
noncomputable def rectLocalRingErrorBound
    (R : Type*) [CommRing R] [IsLocalRing R]
    [Fintype (IsLocalRing.ResidueField R)] {k : ℕ} (dims : Fin (k + 1) → ℕ)
    (ξ : PMF R) (ε K : ℝ) : ℝ :=
  K * ∑ i : Fin k,
    Real.exp (ε * ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℝ) +
      dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) *
    (Nat.card R : ℝ) ^ max ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℤ) -
      dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) 0 *
    (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ +
      pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ +
      (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

/-- Definitional unfolding of `rectLocalRingErrorBound`. -/
lemma rectLocalRingErrorBound_def
    (R : Type*) [CommRing R] [IsLocalRing R]
    [Fintype (IsLocalRing.ResidueField R)] {k : ℕ} (dims : Fin (k + 1) → ℕ)
    (ξ : PMF R) (ε K : ℝ) :
    rectLocalRingErrorBound R dims ξ ε K =
      K * ∑ i : Fin k,
        Real.exp (ε * ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℝ) +
          dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) *
        (Nat.card R : ℝ) ^ max ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℤ) -
          dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) 0 *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^
            dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := by
  unfold rectLocalRingErrorBound
  rfl

/-- Quantitative total variation bound for composable rectangular telescoping tuples over an
arbitrary finite local commutative ring `R`. -/
theorem localRing_rect_telescoping_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k : ℕ} (hk : 0 < k)
    (dims : Fin (k + 1) → ℕ) (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    (H : ∀ i : Fin k, Subgroup (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R))
    (hEH : ∀ i : Fin k,
      TauCeti.elementarySubgroup (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R ≤ H i) :
    pmfTvDist (rectTelescopingTuplePMF dims H (fun _ => ξ)) (rectUniformMatrixTuplePMF R dims) <
      rectLocalRingErrorBound R dims ξ ε K := by
  let _ : Fintype R := Fintype.ofFinite R
  rw [rectLocalRingErrorBound_def, Finset.mul_sum]
  refine pmfTvDist_rectTelescopingTuplePMF_lt hk dims H (fun _ => ξ) _ fun i => ?_
  simpa only [mul_assoc] using singleMatrixLocalRingEst_of_subgroup hest (hdims i) (H i) (hEH i)
    (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

/-- Quantitative universality for the final product `(M_1 ⋯ M_k) * G_k` of composable rectangular
i.i.d. random matrices over a finite local commutative ring `R`. -/
theorem localRing_rect_prod_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k : ℕ} (hk : 0 < k)
    (dims : Fin (k + 1) → ℕ) (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    (H : ∀ i : Fin k, Subgroup (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R))
    (hEH : ∀ i : Fin k,
      TauCeti.elementarySubgroup (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R ≤ H i) :
    pmfTvDist
        ((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).bind fun M =>
          (haarSubgroupPMF (H ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)).map fun g => M * g.val)
        (rectUniformMatrixProdPMF R hk dims) <
      rectLocalRingErrorBound R dims ξ ε K := by
  rw [← rectTelescopingTuplePMF_map_finalProd_eq hk dims H (fun _ => ξ),
    rectUniformMatrixProdPMF_def]
  exact (pmfTvDist_map_le _ _ _).trans_lt
    (localRing_rect_telescoping_tvDist_lt hest hk dims hdims H hEH)

/-- Quantitative universality for dependent right-`SL`-invariant partial-product statistics of
rectangular i.i.d. random matrices over a finite local commutative ring `R`. -/
theorem localRing_rect_partialProd_invariant_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k : ℕ} (hk : 0 < k)
    (dims : Fin (k + 1) → ℕ) (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    {α : Fin k → Type*}
    (f : ∀ j : Fin k, Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
      (Fin (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) R → α j)
    (hf : ∀ j : Fin k, IsRightSLInvariant (f j)) :
    pmfTvDist
        ((rectIIDMatrixTuplePMF dims (fun _ => ξ)).map (fun Ms j => f j (rectPartialProd Ms j)))
        ((rectUniformMatrixTuplePMF R dims).map (fun Us j => f j (rectPartialProd Us j))) <
      rectLocalRingErrorBound R dims ξ ε K := by
  rw [← rectTelescopingTuplePMF_map_partialProd_eq dims
    (fun i => Matrix.specialLinearSubgroup (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) R)
    (fun _ => le_rfl) (fun _ => ξ) f hf]
  exact (pmfTvDist_map_le _ _ _).trans_lt (localRing_rect_telescoping_tvDist_lt hest hk dims hdims
    _ (fun i => Matrix.elementarySubgroup_le_specialLinearSubgroup _ R))

/-- Quantitative universality for any right-`SL_{dims k}`-invariant statistic `f (M_1 ⋯ M_k)` of a
product of composable rectangular i.i.d. random matrices over a finite local commutative ring `R`.
-/
theorem localRing_rect_prod_invariant_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k : ℕ} (hk : 0 < k)
    (dims : Fin (k + 1) → ℕ) (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    {α : Type*}
    (f : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
      (Fin (dims ⟨(k - 1) + 1, Nat.succ_lt_succ (Nat.sub_lt hk zero_lt_one)⟩)) R → α)
    (hf : IsRightSLInvariant f) :
    pmfTvDist
        ((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).map f)
        ((rectUniformMatrixProdPMF R hk dims).map f) <
      rectLocalRingErrorBound R dims ξ ε K := by
  classical
  let jLast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  let f_j : ∀ j : Fin k, Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
      (Fin (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) R → Option α := fun j M =>
    if h : j = jLast then
      some (f (cast (congrArg (fun idx : Fin k =>
        Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
          (Fin (dims ⟨idx.1 + 1, Nat.succ_lt_succ idx.2⟩)) R) h) M))
    else none
  have hinv_j : ∀ j : Fin k, IsRightSLInvariant (f_j j) := by
    intro j
    rw [isRightSLInvariant_iff]
    intro M g
    dsimp only [f_j]
    split_ifs with h
    · subst h
      congr 1
      exact (isRightSLInvariant_iff f).mp hf M g
    · rfl
  let unwrap : (∀ j : Fin k, Option α) → Option α := fun v => v jLast
  have hwrap : ∀ P : PMF (RectTuple R dims),
      ((P.map fun Ms => rectPartialProd Ms jLast).map f).map some =
        (P.map fun Ms j => f_j j (rectPartialProd Ms j)).map unwrap := by
    intro P
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1
    funext Ms
    dsimp [Function.comp_def, unwrap, f_j]
    rw [dite_eq_left rfl]
    rfl
  have htv_some :
      pmfTvDist ((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).map f)
          ((rectUniformMatrixProdPMF R hk dims).map f) =
        pmfTvDist
          (((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).map f).map some)
          (((rectUniformMatrixProdPMF R hk dims).map f).map some) := by
    classical
    obtain ⟨a₀, _⟩ := ((rectUniformMatrixProdPMF R hk dims).map f).support_nonempty
    refine le_antisymm ?_ (pmfTvDist_map_le some _ _)
    have hinv_map : ∀ μ : PMF α,
        (μ.map some).map (fun o => o.elim a₀ id) = μ := by
      intro μ
      rw [PMF.map_comp]
      ext x
      have hcomp : (fun o : Option α => o.elim a₀ id) ∘ some = id := rfl
      rw [hcomp]
      simp
    have hle := pmfTvDist_map_le (fun o : Option α => o.elim a₀ id)
      (((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).map f).map some)
      (((rectUniformMatrixProdPMF R hk dims).map f).map some)
    rwa [hinv_map, hinv_map] at hle
  rw [htv_some, rectIIDMatrixProdPMF_def, rectUniformMatrixProdPMF_def, hwrap, hwrap]
  exact (pmfTvDist_map_le unwrap _ _).trans_lt
    (localRing_rect_partialProd_invariant_tvDist_lt hest hk dims hdims f_j hinv_j)

/-- Joint quantitative universality for partial-product cokernel isomorphism classes of
composable rectangular matrices over a finite local ring `R`. -/
theorem localRing_rect_cokernel_flag_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k : ℕ} (hk : 0 < k)
    (dims : Fin (k + 1) → ℕ) (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) :
    pmfTvDist
        ((rectIIDMatrixTuplePMF dims (fun _ => ξ)).map
          (fun Ms j => cokernelIsoClass (rectPartialProd Ms j)))
        ((rectUniformMatrixTuplePMF R dims).map
          (fun Us j => cokernelIsoClass (rectPartialProd Us j))) <
      rectLocalRingErrorBound R dims ξ ε K :=
  localRing_rect_partialProd_invariant_tvDist_lt hest hk dims hdims (fun _ M => cokernelIsoClass M)
    (fun _ => (cokernelIsoClass_isRightGLInvariant _ _).isRightSLInvariant)

/-- Joint quantitative universality for partial-product column spans of composable rectangular
matrices over a finite local commutative ring `R`. -/
theorem localRing_rect_colSpan_flag_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k : ℕ} (hk : 0 < k)
    (dims : Fin (k + 1) → ℕ) (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) :
    pmfTvDist
        ((rectIIDMatrixTuplePMF dims (fun _ => ξ)).map
          (fun Ms j => colSpan (rectPartialProd Ms j)))
        ((rectUniformMatrixTuplePMF R dims).map (fun Us j => colSpan (rectPartialProd Us j))) <
      rectLocalRingErrorBound R dims ξ ε K :=
  localRing_rect_partialProd_invariant_tvDist_lt hest hk dims hdims (fun _ M => colSpan M)
    (fun _ => (colSpan_isRightGLInvariant _ _).isRightSLInvariant)

/-- Quantitative universality for the antitone nested flag `rectColSpanFlag` of composable
rectangular matrices over a finite local commutative ring `R`. -/
theorem localRing_rect_colSpanFlag_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k : ℕ} (hk : 0 < k)
    (dims : Fin (k + 1) → ℕ) (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) :
    pmfTvDist
        ((rectIIDMatrixTuplePMF dims (fun _ => ξ)).map rectColSpanFlag)
        ((rectUniformMatrixTuplePMF R dims).map rectColSpanFlag) <
      rectLocalRingErrorBound R dims ξ ε K := by
  classical
  let liftFlag : (Fin k → Submodule R (Fin (dims ⟨0, Nat.zero_lt_succ k⟩) → R)) →
      { S : Fin k → Submodule R (Fin (dims ⟨0, Nat.zero_lt_succ k⟩) → R) // Antitone S } :=
    fun S => if h : ∃ Ms : RectTuple R dims,
        (fun j => colSpan (rectPartialProd Ms j)) = S then
      rectColSpanFlag (Classical.choose h)
    else
      ⟨fun _ => ⊥, antitone_const⟩
  have hcomp : rectColSpanFlag = liftFlag ∘ fun Ms : RectTuple R dims =>
      fun j => colSpan (rectPartialProd Ms j) := by
    ext Ms : 1
    dsimp [Function.comp_def, liftFlag]
    have hex : ∃ Ms' : RectTuple R dims,
        (fun j => colSpan (rectPartialProd Ms' j)) =
          (fun j => colSpan (rectPartialProd Ms j)) := ⟨Ms, rfl⟩
    refine Eq.trans ?_ (dite_eq_left
      (c := ∃ Ms' : RectTuple R dims,
        (fun j => colSpan (rectPartialProd Ms' j)) =
          (fun j => colSpan (rectPartialProd Ms j)))
      (t := fun h => rectColSpanFlag (Classical.choose h))
      (e := fun _ => ⟨fun _ => ⊥, antitone_const⟩) hex).symm
    exact ((rectColSpanFlag_eq_iff (Classical.choose hex) Ms).mpr
      (fun j => congrFun (Classical.choose_spec hex) j)).symm
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp]
  exact (pmfTvDist_map_le liftFlag _ _).trans_lt
    (localRing_rect_colSpan_flag_tvDist_lt hest hk dims hdims)

/-- Quantitative universality for the cokernel isomorphism class of the final rectangular product
`M_1 ⋯ M_k` over a finite local commutative ring `R`. -/
theorem localRing_rect_prod_cokernel_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k : ℕ} (hk : 0 < k)
    (dims : Fin (k + 1) → ℕ) (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) :
    pmfTvDist
        ((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).map cokernelIsoClass)
        ((rectUniformMatrixProdPMF R hk dims).map cokernelIsoClass) <
      rectLocalRingErrorBound R dims ξ ε K :=
  localRing_rect_prod_invariant_tvDist_lt hest hk dims hdims cokernelIsoClass
    (cokernelIsoClass_isRightGLInvariant _ _).isRightSLInvariant

/-- Quantitative universality for the column span of the final rectangular product `M_1 ⋯ M_k`
over a finite local commutative ring `R`. -/
theorem localRing_rect_prod_colSpan_tvDist_lt
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K) {k : ℕ} (hk : 0 < k)
    (dims : Fin (k + 1) → ℕ) (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) :
    pmfTvDist
        ((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).map colSpan)
        ((rectUniformMatrixProdPMF R hk dims).map colSpan) <
      rectLocalRingErrorBound R dims ξ ε K :=
  localRing_rect_prod_invariant_tvDist_lt hest hk dims hdims colSpan
    (colSpan_isRightGLInvariant _ _).isRightSLInvariant

end RectangularLocalRings

section QuotientMaximalPowers

/-- The quotient ring `R ⧸ 𝔪^a` of a commutative local ring `(R, 𝔪)` modulo the `a`-th power of
its maximal ideal. -/
abbrev QuotMaxPow (R : Type*) [CommRing R] [IsLocalRing R] (a : ℕ) : Type _ :=
  R ⧸ (IsLocalRing.maximalIdeal R ^ a)

/-- For every `a ≠ 0`, `R ⧸ 𝔪^a` is a local ring. -/
scoped instance instIsLocalRingQuotMaxPow (R : Type*) [CommRing R] [IsLocalRing R]
    (a : ℕ) [NeZero a] : IsLocalRing (QuotMaxPow R a) := by
  have hne : IsLocalRing.maximalIdeal R ^ a ≠ ⊤ := ne_top_of_le_ne_top
    (Ideal.IsMaximal.ne_top inferInstance) (Ideal.pow_le_self (NeZero.ne a))
  have : Nontrivial (QuotMaxPow R a) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ a))
    Ideal.Quotient.mk_surjective

/-- The quotient projection `R →+* R ⧸ 𝔪^a` is a local ring homomorphism for `a ≠ 0`. -/
private instance instIsLocalHomMkQuotMaxPow (R : Type*) [CommRing R] [IsLocalRing R]
    (a : ℕ) [NeZero a] :
    IsLocalHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ a)) where
  map_nonunit r hr := by
    by_contra hnu
    have hmem : r ∈ IsLocalRing.maximalIdeal R :=
      by_contra fun hnot => hnu (IsLocalRing.notMem_maximalIdeal.mp hnot)
    obtain ⟨u, hu⟩ := hr
    have hu_eq : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ a) r * u.inv = 1 :=
      hu ▸ u.mul_inv
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective u.inv
    rw [← hs, ← map_mul, ← map_one (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ a)),
      Ideal.Quotient.eq] at hu_eq
    have hsub : r * s - 1 ∈ IsLocalRing.maximalIdeal R := Ideal.pow_le_self (NeZero.ne a) hu_eq
    have hone : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have h1 := Ideal.sub_mem _ (Ideal.mul_mem_right s _ hmem) hsub
      simp at h1
    exact (Ideal.IsMaximal.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

private theorem bijective_residueFieldMap_quotMaxPow
    (R : Type*) [CommRing R] [IsLocalRing R] (a : ℕ) [NeZero a] :
    Function.Bijective
      (IsLocalRing.ResidueField.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ a))) :=
  ⟨RingHom.injective _, fun y => by
    obtain ⟨q, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨IsLocalRing.residue R r,
      IsLocalRing.ResidueField.map_residue
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ a)) r⟩⟩

/-- Canonical ring isomorphism between the residue field of `R ⧸ 𝔪^a` and the residue field of
`R` for `a ≠ 0`. -/
noncomputable def quotMaxPowResidueFieldEquiv
    (R : Type*) [CommRing R] [IsLocalRing R] (a : ℕ) [NeZero a] :
    IsLocalRing.ResidueField (QuotMaxPow R a) ≃+* IsLocalRing.ResidueField R :=
  (RingEquiv.ofBijective
    (IsLocalRing.ResidueField.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ a)))
    (bijective_residueFieldMap_quotMaxPow R a)).symm

/-- Pushing a residue class in `QuotMaxPow R a` across `quotMaxPowResidueFieldEquiv` commutes
with the quotient map `Ideal.Quotient.mk (maximalIdeal R ^ a)`. -/
@[simp]
theorem quotMaxPowResidueFieldEquiv_residue
    (R : Type*) [CommRing R] [IsLocalRing R] (a : ℕ) [NeZero a] (r : R) :
    quotMaxPowResidueFieldEquiv R a (IsLocalRing.residue (QuotMaxPow R a)
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ a) r)) =
      IsLocalRing.residue R r := by
  dsimp only [quotMaxPowResidueFieldEquiv]
  refine (RingEquiv.ofBijective
    (IsLocalRing.ResidueField.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ a)))
    (bijective_residueFieldMap_quotMaxPow R a)).injective ?_
  simp only [RingEquiv.apply_symm_apply]
  exact IsLocalRing.ResidueField.map_residue
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ a)) r

/-- For every `a ≠ 0`, the residue field of `R ⧸ 𝔪^a` has the exact same ring characteristic as
the residue field of `R`. -/
theorem ringChar_quotMaxPow_residueField
    (R : Type*) [CommRing R] [IsLocalRing R] (a : ℕ) [NeZero a] :
    ringChar (IsLocalRing.ResidueField (QuotMaxPow R a)) =
      ringChar (IsLocalRing.ResidueField R) :=
  ringChar.eq_iff.mpr (RingHom.charP (quotMaxPowResidueFieldEquiv R a).toRingHom
    (RingHom.injective _) (ringChar (IsLocalRing.ResidueField R)))

/-- For `1 ≤ a ≤ b` and any compatible pair
`ξ_a = ξ_b.map (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab)`, the `ℓ^2` norm, `ℓ^∞`
norm, and `1 / ringChar` base terms modulo the maximal ideal are equal at levels `a` and `b`. -/
theorem quotMaxPow_residue_norms_invariant
    (R : Type*) [CommRing R] [IsLocalRing R] [Fintype (IsLocalRing.ResidueField R)]
    {a b : ℕ} [NeZero a] [NeZero b] (hab : a ≤ b) (ξ_b : PMF (QuotMaxPow R b)) :
    let _ : Fintype (IsLocalRing.ResidueField (QuotMaxPow R a)) :=
      Fintype.ofEquiv _ (quotMaxPowResidueFieldEquiv R a).symm.toEquiv
    let _ : Fintype (IsLocalRing.ResidueField (QuotMaxPow R b)) :=
      Fintype.ofEquiv _ (quotMaxPowResidueFieldEquiv R b).symm.toEquiv
    let ξ_a : PMF (QuotMaxPow R a) :=
      ξ_b.map (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab)
    pmfL2Norm (ξ_a.map (IsLocalRing.residue (QuotMaxPow R a))) =
        pmfL2Norm (ξ_b.map (IsLocalRing.residue (QuotMaxPow R b))) ∧
      pmfLInfNorm (ξ_a.map (IsLocalRing.residue (QuotMaxPow R a))) =
        pmfLInfNorm (ξ_b.map (IsLocalRing.residue (QuotMaxPow R b))) ∧
      (1 / (ringChar (IsLocalRing.ResidueField (QuotMaxPow R a)) : ℝ)) =
        (1 / (ringChar (IsLocalRing.ResidueField (QuotMaxPow R b)) : ℝ)) := by
  let _ : Fintype (IsLocalRing.ResidueField (QuotMaxPow R a)) :=
    Fintype.ofEquiv _ (quotMaxPowResidueFieldEquiv R a).symm.toEquiv
  let _ : Fintype (IsLocalRing.ResidueField (QuotMaxPow R b)) :=
    Fintype.ofEquiv _ (quotMaxPowResidueFieldEquiv R b).symm.toEquiv
  let ξ_a : PMF (QuotMaxPow R a) :=
    ξ_b.map (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab)
  let e := (quotMaxPowResidueFieldEquiv R b).trans (quotMaxPowResidueFieldEquiv R a).symm
  have hcomp : (IsLocalRing.residue (QuotMaxPow R a) ∘
      Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab) =
      e ∘ IsLocalRing.residue (QuotMaxPow R b) := by
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    dsimp only [Function.comp_def, e]
    change IsLocalRing.residue (QuotMaxPow R a)
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right hab)
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ b) r)) =
      (quotMaxPowResidueFieldEquiv R a).symm (quotMaxPowResidueFieldEquiv R b
        (IsLocalRing.residue (QuotMaxPow R b)
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ b) r)))
    rw [Ideal.Quotient.factor_mk, quotMaxPowResidueFieldEquiv_residue]
    exact (RingEquiv.symm_apply_eq (quotMaxPowResidueFieldEquiv R a)).mpr
      (quotMaxPowResidueFieldEquiv_residue R a r).symm
  have hmap : ξ_a.map (IsLocalRing.residue (QuotMaxPow R a)) =
      (ξ_b.map (IsLocalRing.residue (QuotMaxPow R b))).map e := by
    dsimp only [ξ_a]
    rw [PMF.map_comp, hcomp, ← PMF.map_comp]
  have heval : ∀ y : IsLocalRing.ResidueField (QuotMaxPow R b),
      ((ξ_b.map (IsLocalRing.residue (QuotMaxPow R b))).map e) (e y) =
        (ξ_b.map (IsLocalRing.residue (QuotMaxPow R b))) y := fun y => by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      simp [show e y ≠ e x from fun h => hx (e.injective h).symm]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  refine ⟨?_, ?_, ?_⟩
  · rw [hmap, pmfL2Norm_def, pmfL2Norm_def]
    congr 1
    refine Eq.trans (e.toEquiv.sum_comp (fun z =>
      (((ξ_b.map (IsLocalRing.residue (QuotMaxPow R b))).map e) z).toReal ^ 2)).symm ?_
    exact Finset.sum_congr rfl fun y _ => by rw [← heval y]; rfl
  · rw [hmap]
    refine le_antisymm ?_ ?_
    · rw [pmfLInfNorm_def, Finset.sup'_le_iff]
      intro z _
      rw [show ((ξ_b.map (IsLocalRing.residue (QuotMaxPow R b))).map e) z =
        (ξ_b.map (IsLocalRing.residue (QuotMaxPow R b))) (e.symm z) by
          simpa using heval (e.symm z)]
      exact pmf_toReal_le_pmfLInfNorm _ (e.symm z)
    · rw [pmfLInfNorm_def, Finset.sup'_le_iff]
      intro y _
      rw [← heval y]
      exact pmf_toReal_le_pmfLInfNorm _ (e y)
  · rw [ringChar_quotMaxPow_residueField R a, ringChar_quotMaxPow_residueField R b]

private lemma finite_quotMaxPow_of_le
    (R : Type*) [CommRing R] [IsLocalRing R] {a b : ℕ} (hab : a ≤ b)
    [Finite (QuotMaxPow R b)] :
    Finite (QuotMaxPow R a) :=
  Finite.of_surjective (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab)
    (Ideal.Quotient.factor_surjective _)

/-- For `a ≤ b` with `QuotMaxPow R b` finite, `0 < ε`, and `T₁ ≤ T₂` with `0 ≤ T₂`, the upper
bound `kConstantUpperBound (QuotMaxPow R a) T₁ ε` is monotone nondecreasing in `a` and `T`. -/
theorem kConstantUpperBound_quotMaxPow_mono
    (R : Type*) [CommRing R] [IsLocalRing R] {a b : ℕ} (hab : a ≤ b) [Finite (QuotMaxPow R b)]
    {T₁ T₂ ε : ℝ} (hT : T₁ ≤ T₂) (hT₂ : 0 ≤ T₂) (hε : 0 < ε) :
    let _ : Finite (QuotMaxPow R a) := Finite.of_surjective
      (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab)
      (Ideal.Quotient.factor_surjective _)
    kConstantUpperBound (QuotMaxPow R a) T₁ ε ≤
      kConstantUpperBound (QuotMaxPow R b) T₂ ε := by
  let _ : Finite (QuotMaxPow R a) := finite_quotMaxPow_of_le R hab
  let _ : Fintype (QuotMaxPow R a) := Fintype.ofFinite _
  let _ : Fintype (QuotMaxPow R b) := Fintype.ofFinite _
  have hsurj : Function.Surjective (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab) :=
    Ideal.Quotient.factor_surjective _
  have hcard_le : Nat.card (QuotMaxPow R a) ≤ Nat.card (QuotMaxPow R b) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective _ hsurj
  have hsub_le : Nat.card (AddSubgroup (QuotMaxPow R a)) ≤
      Nat.card (AddSubgroup (QuotMaxPow R b)) := by
    let φ : AddSubgroup (QuotMaxPow R a) → AddSubgroup (QuotMaxPow R b) :=
      fun H => H.comap (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab).toAddMonoidHom
    let _ : Nonempty (AddSubgroup (QuotMaxPow R b)) := ⟨⊥⟩
    refine @Finite.card_le_of_injective' _ _ φ (fun H₁ H₂ heq => ?_)
      (fun h0 => False.elim (Nat.card_pos.ne' h0))
    ext x
    obtain ⟨y, rfl⟩ := hsurj x
    simpa [φ] using (show y ∈ φ H₁ ↔ y ∈ φ H₂ by rw [heq])
  refine (kConstantUpperBound_mono_T (QuotMaxPow R a) hT hε).trans ?_
  rw [kConstantUpperBound_def, kConstantUpperBound_def]
  have hcard_r : (Nat.card (QuotMaxPow R a) : ℝ) ≤ (Nat.card (QuotMaxPow R b) : ℝ) := by
    exact_mod_cast hcard_le
  have hsub_r : (Nat.card (AddSubgroup (QuotMaxPow R a)) : ℝ) ≤
      (Nat.card (AddSubgroup (QuotMaxPow R b)) : ℝ) := by exact_mod_cast hsub_le
  have hpow_le := Real.rpow_le_rpow (by positivity) hcard_r hT₂
  have hsup_nn : 0 ≤ polyOverExpSup T₂ ε := polyOverExpSup_nonneg hε
  gcongr

/-- For `a ≤ b` and `ξ_a = ξ_b.map (Ideal.Quotient.factorPow _ hab)`, every additive-character
Fourier coefficient of `ξ_a` pulls back to a Fourier coefficient of `ξ_b` with the same value,
so `maxNonUnitFourierNorm ξ_a ≤ maxNonUnitFourierNorm ξ_b`. -/
theorem maxNonUnitFourierNorm_quotMaxPow_mono
    (R : Type*) [CommRing R] [IsLocalRing R] {a b : ℕ} (hab : a ≤ b) [Finite (QuotMaxPow R b)]
    (ξ_b : PMF (QuotMaxPow R b)) :
    let _ : Finite (QuotMaxPow R a) := Finite.of_surjective
      (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab)
      (Ideal.Quotient.factor_surjective _)
    maxNonUnitFourierNorm (ξ_b.map (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab)) ≤
      maxNonUnitFourierNorm ξ_b := by
  classical
  let _ : Finite (QuotMaxPow R a) := finite_quotMaxPow_of_le R hab
  let _ : Fintype (QuotMaxPow R a) := Fintype.ofFinite _
  let _ : Fintype (QuotMaxPow R b) := Fintype.ofFinite _
  let π := Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab
  let ξ_a := ξ_b.map π
  have hpull : ∀ χ : AddChar (QuotMaxPow R a) ℂ,
      pmfAddCharExpect ξ_a χ = pmfAddCharExpect ξ_b (χ.compAddMonoidHom π.toAddMonoidHom) := by
    intro χ
    rw [pmfAddCharExpect_def, pmfAddCharExpect_def]
    have hterm : ∀ x : QuotMaxPow R a,
        ((ξ_a x).toReal : ℂ) * χ x =
          ∑ y ∈ Finset.univ.filter (fun y => π y = x),
            ((ξ_b y).toReal : ℂ) * (χ.compAddMonoidHom π.toAddMonoidHom) y := by
      intro x
      dsimp only [ξ_a]
      rw [PMF.map_apply, tsum_fintype]
      have hite : (∑ y : QuotMaxPow R b, if x = π y then ξ_b y else 0) =
          ∑ y ∈ Finset.univ.filter (fun y => π y = x), ξ_b y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : π y = x
        · simp [hy]
        · simp [hy, Ne.symm hy]
      rw [hite, ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top ξ_b y), Complex.ofReal_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hπy : π y = x := (Finset.mem_filter.mp hy).2
      rw [AddChar.compAddMonoidHom_apply]
      change ((ξ_b y).toReal : ℂ) * χ x = ((ξ_b y).toReal : ℂ) * χ (π y)
      rw [hπy]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (QuotMaxPow R b)) π
      (fun y => ((ξ_b y).toReal : ℂ) * (χ.compAddMonoidHom π.toAddMonoidHom) y)]
  refine maxNonUnitFourierNorm_le ξ_a (maxNonUnitFourierNorm_mem_Ico ξ_b).1 fun χ hlt => ?_
  have hlt' : ‖pmfAddCharExpect ξ_b (χ.compAddMonoidHom π.toAddMonoidHom)‖ < 1 := by
    rwa [← hpull χ]
  rw [hpull χ]
  exact norm_pmfAddCharExpect_le_maxNonUnitFourierNorm ξ_b hlt'

/-- Observation 2.6.1 (monotonicity of `kConstantDecayExponent` in `a`): for `1 ≤ a ≤ b` with
`QuotMaxPow R b` finite and `ξ_a = ξ_b.map (factorPow hab)` having `0 < maxNonUnitFourierNorm ξ_a`,
the decay exponent `T` is monotone nondecreasing in `a`, and hence so is
`kConstantUpperBound (QuotMaxPow R a) (kConstantDecayExponent ...) ε`. -/
theorem kConstantDecayExponent_quotMaxPow_mono
    (R : Type*) [CommRing R] [IsLocalRing R] {a b : ℕ} [NeZero a] [NeZero b] (hab : a ≤ b)
    [Finite (QuotMaxPow R b)] (ξ_b : PMF (QuotMaxPow R b)) {ε : ℝ} (hε : 0 < ε)
    (hρ_pos :
      let _ : Finite (QuotMaxPow R a) := Finite.of_surjective
        (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab)
        (Ideal.Quotient.factor_surjective _)
      0 < maxNonUnitFourierNorm
        (ξ_b.map (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab))) :
    let _ : Finite (QuotMaxPow R a) := Finite.of_surjective
      (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab)
      (Ideal.Quotient.factor_surjective _)
    let _ : Fintype (QuotMaxPow R a) := Fintype.ofFinite _
    let _ : Fintype (QuotMaxPow R b) := Fintype.ofFinite _
    let ξ_a := ξ_b.map (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab)
    kConstantDecayExponent (QuotMaxPow R a) ξ_a ε ≤
        kConstantDecayExponent (QuotMaxPow R b) ξ_b ε ∧
      kConstantUpperBound (QuotMaxPow R a) (kConstantDecayExponent (QuotMaxPow R a) ξ_a ε) ε ≤
        kConstantUpperBound (QuotMaxPow R b) (kConstantDecayExponent (QuotMaxPow R b) ξ_b ε) ε := by
  let _ : Finite (QuotMaxPow R a) := finite_quotMaxPow_of_le R hab
  let _ : Fintype (QuotMaxPow R a) := Fintype.ofFinite _
  let _ : Fintype (QuotMaxPow R b) := Fintype.ofFinite _
  let ξ_a := ξ_b.map (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab)
  have hsurj : Function.Surjective (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal R) hab) :=
    Ideal.Quotient.factor_surjective _
  have hcard_le : Fintype.card (QuotMaxPow R a) ≤ Fintype.card (QuotMaxPow R b) :=
    Fintype.card_le_of_surjective _ hsurj
  have hcard_a_pos : (0 : ℝ) < Fintype.card (QuotMaxPow R a) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_a_ge1 : (1 : ℝ) ≤ Fintype.card (QuotMaxPow R a) := by
    exact_mod_cast Fintype.card_pos
  have hcard_r_le : (Fintype.card (QuotMaxPow R a) : ℝ) ≤ Fintype.card (QuotMaxPow R b) := by
    exact_mod_cast hcard_le
  have hρ_le : maxNonUnitFourierNorm ξ_a ≤ maxNonUnitFourierNorm ξ_b :=
    maxNonUnitFourierNorm_quotMaxPow_mono R hab ξ_b
  have hρa_lt1 : maxNonUnitFourierNorm ξ_a < 1 := (maxNonUnitFourierNorm_mem_Ico ξ_a).2
  have hρb_pos : 0 < maxNonUnitFourierNorm ξ_b := lt_of_lt_of_le hρ_pos hρ_le
  have hρb_lt1 : maxNonUnitFourierNorm ξ_b < 1 := (maxNonUnitFourierNorm_mem_Ico ξ_b).2
  have hp_char_eq : ringChar (IsLocalRing.ResidueField (QuotMaxPow R a)) =
      ringChar (IsLocalRing.ResidueField (QuotMaxPow R b)) := by
    rw [ringChar_quotMaxPow_residueField R a, ringChar_quotMaxPow_residueField R b]
  have hp_prime : Nat.Prime (ringChar (IsLocalRing.ResidueField (QuotMaxPow R a))) :=
    residueField_ringChar_prime_general (QuotMaxPow R a)
  have hlogp_pos : 0 < Real.log (ringChar (IsLocalRing.ResidueField (QuotMaxPow R a))) := by
    apply Real.log_pos
    exact_mod_cast hp_prime.one_lt
  have hlog_card_nn : 0 ≤ Real.log (Fintype.card (QuotMaxPow R a)) :=
    Real.log_nonneg hcard_a_ge1
  have hlog_card_le : Real.log (Fintype.card (QuotMaxPow R a)) ≤
      Real.log (Fintype.card (QuotMaxPow R b)) :=
    Real.log_le_log hcard_a_pos hcard_r_le
  have hbase_le :
      Real.log (Fintype.card (QuotMaxPow R a)) /
          Real.log (ringChar (IsLocalRing.ResidueField (QuotMaxPow R a))) ≤
        Real.log (Fintype.card (QuotMaxPow R b)) /
          Real.log (ringChar (IsLocalRing.ResidueField (QuotMaxPow R b))) := by
    rw [← hp_char_eq]
    exact div_le_div_of_nonneg_right hlog_card_le hlogp_pos.le
  have hceil_le :
      ⌈Real.log (ε / Fintype.card (QuotMaxPow R a)) / Real.log (maxNonUnitFourierNorm ξ_a)⌉₊ ≤
        ⌈Real.log (ε / Fintype.card (QuotMaxPow R b)) / Real.log (maxNonUnitFourierNorm ξ_b)⌉₊ := by
    by_cases hεa : (Fintype.card (QuotMaxPow R a) : ℝ) ≤ ε
    · have hquot_ge1 : 1 ≤ ε / Fintype.card (QuotMaxPow R a) :=
        (one_le_div hcard_a_pos).mpr hεa
      have hnum_nn : 0 ≤ Real.log (ε / Fintype.card (QuotMaxPow R a)) :=
        Real.log_nonneg hquot_ge1
      have hden_neg : Real.log (maxNonUnitFourierNorm ξ_a) < 0 :=
        Real.log_neg hρ_pos hρa_lt1
      have hdiv_le0 :
          Real.log (ε / Fintype.card (QuotMaxPow R a)) / Real.log (maxNonUnitFourierNorm ξ_a) ≤
            0 :=
        div_nonpos_of_nonneg_of_nonpos hnum_nn hden_neg.le
      rw [Nat.ceil_eq_zero.mpr hdiv_le0]
      exact Nat.zero_le _
    · push Not at hεa
      have hεb : ε < Fintype.card (QuotMaxPow R b) := lt_of_lt_of_le hεa hcard_r_le
      have hnum_a_neg : Real.log (ε / Fintype.card (QuotMaxPow R a)) < 0 :=
        Real.log_neg (div_pos hε hcard_a_pos) ((div_lt_one hcard_a_pos).mpr hεa)
      have hnum_b_le : Real.log (ε / Fintype.card (QuotMaxPow R b)) ≤
          Real.log (ε / Fintype.card (QuotMaxPow R a)) := by
        refine Real.log_le_log (div_pos hε (by linarith)) ?_
        exact div_le_div_of_nonneg_left hε.le hcard_a_pos hcard_r_le
      have hden_a_neg : Real.log (maxNonUnitFourierNorm ξ_a) < 0 :=
        Real.log_neg hρ_pos hρa_lt1
      have hden_b_neg : Real.log (maxNonUnitFourierNorm ξ_b) < 0 :=
        Real.log_neg hρb_pos hρb_lt1
      have hden_le : -Real.log (maxNonUnitFourierNorm ξ_b) ≤
          -Real.log (maxNonUnitFourierNorm ξ_a) := by
        linarith [Real.log_le_log hρ_pos hρ_le]
      have hratio_le :
          Real.log (ε / Fintype.card (QuotMaxPow R a)) / Real.log (maxNonUnitFourierNorm ξ_a) ≤
            Real.log (ε / Fintype.card (QuotMaxPow R b)) /
              Real.log (maxNonUnitFourierNorm ξ_b) := by
        calc
          Real.log (ε / Fintype.card (QuotMaxPow R a)) / Real.log (maxNonUnitFourierNorm ξ_a)
            = (-Real.log (ε / Fintype.card (QuotMaxPow R a))) /
                (-Real.log (maxNonUnitFourierNorm ξ_a)) := (neg_div_neg_eq _ _).symm
          _ ≤ (-Real.log (ε / Fintype.card (QuotMaxPow R b))) /
                (-Real.log (maxNonUnitFourierNorm ξ_b)) :=
              div_le_div₀ (by linarith) (by linarith) (by linarith) hden_le
          _ = Real.log (ε / Fintype.card (QuotMaxPow R b)) /
                Real.log (maxNonUnitFourierNorm ξ_b) := neg_div_neg_eq _ _
      exact Nat.ceil_mono hratio_le
  have hT_le : kConstantDecayExponent (QuotMaxPow R a) ξ_a ε ≤
      kConstantDecayExponent (QuotMaxPow R b) ξ_b ε := by
    rw [kConstantDecayExponent_def, kConstantDecayExponent_def]
    have hbase_nn : 0 ≤ Real.log (Fintype.card (QuotMaxPow R a)) /
        Real.log (ringChar (IsLocalRing.ResidueField (QuotMaxPow R a))) :=
      div_nonneg hlog_card_nn hlogp_pos.le
    have hceil_r : (⌈Real.log (ε / Fintype.card (QuotMaxPow R a)) /
          Real.log (maxNonUnitFourierNorm ξ_a)⌉₊ : ℝ) ≤
        (⌈Real.log (ε / Fintype.card (QuotMaxPow R b)) /
          Real.log (maxNonUnitFourierNorm ξ_b)⌉₊ : ℝ) := by
      exact_mod_cast hceil_le
    exact mul_le_mul hbase_le hceil_r (Nat.cast_nonneg _)
      (le_trans hbase_nn hbase_le)
  have hTb_nn : 0 ≤ kConstantDecayExponent (QuotMaxPow R b) ξ_b ε := by
    rw [kConstantDecayExponent_def]
    refine mul_nonneg (div_nonneg ?_ ?_) (Nat.cast_nonneg _)
    · apply Real.log_nonneg
      exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    · rw [← hp_char_eq]
      exact hlogp_pos.le
  exact ⟨hT_le, kConstantUpperBound_quotMaxPow_mono R hab hT_le hTb_nn hε⟩

end QuotientMaximalPowers

section NonVacuityWitnesses

/-- Uniform distribution on two distinct elements `a ≠ b` of a finite type `α`. -/
private noncomputable def twoPointUniformPMFLocal {α : Type*}
    (a b : α) (_hab : a ≠ b) : PMF α :=
  (PMF.uniformFintype Bool).map fun t => if t then a else b

@[simp]
private lemma twoPointUniformPMFLocal_apply {α : Type*} [DecidableEq α]
    (a b : α) (hab : a ≠ b) (x : α) :
    twoPointUniformPMFLocal a b hab x = if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0 := by
  classical
  unfold twoPointUniformPMFLocal
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases hxa : x = a
  · subst hxa
    simp [hab]
  · by_cases hxb : x = b
    · subst hxb
      simp [Ne.symm hab]
    · simp [hxa, hxb]

/-- Concrete intended-domain non-vacuity witness on the non-field local ring `ZMod (3 ^ 2)`:
the uniform distribution `ξ` on `{0, 1}` satisfies `NotConcentratedModMaximalIdeal`,
`NotAffineProperSubring`, `pmfL2Norm (ξ mod 3) = Real.sqrt (1 / 2) < 1`, and
`0 < maxNonUnitFourierNorm ξ`. -/
theorem nonVacuity_zmod_nine :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : NeZero (3 ^ 2) := NeZero.pow
    ∃ ξ : PMF (ZMod (3 ^ 2)),
      NotConcentratedModMaximalIdeal (ZMod (3 ^ 2)) ξ ∧
      NotAffineProperSubring (ZMod (3 ^ 2)) ξ ∧
      pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self 3 (NeZero.ne 2)) (ZMod 3))) =
        Real.sqrt (1 / 2) ∧
      pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self 3 (NeZero.ne 2)) (ZMod 3))) < 1 ∧
      0 < maxNonUnitFourierNorm ξ := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : NeZero (3 ^ 2) := NeZero.pow
  let ξ : PMF (ZMod (3 ^ 2)) := twoPointUniformPMFLocal (0 : ZMod (3 ^ 2)) 1 zero_ne_one
  have hξ0 : ξ 0 = (1 / 2 : ℝ≥0∞) := by simp [ξ]
  have hξ1 : ξ 1 = (1 / 2 : ℝ≥0∞) := by simp [ξ]
  have h0_supp : (0 : ZMod (3 ^ 2)) ∈ ξ.support := by rw [PMF.mem_support_iff, hξ0]; norm_num
  have h1_supp : (1 : ZMod (3 ^ 2)) ∈ ξ.support := by rw [PMF.mem_support_iff, hξ1]; norm_num
  let π : ZMod (3 ^ 2) →+* ZMod 3 := ZMod.castHom (dvd_pow_self 3 (NeZero.ne 2)) (ZMod 3)
  have hπ_sum : ∀ y : ZMod 3, (ξ.map π) y =
      (if y = π 0 then (1 / 2 : ℝ≥0∞) else 0) + (if y = π 1 then (1 / 2 : ℝ≥0∞) else 0) :=
    fun y => by
    rw [PMF.map_apply, tsum_fintype,
      ← Finset.sum_subset (Finset.subset_univ ({(0 : ZMod (3 ^ 2)), 1} : Finset (ZMod (3 ^ 2))))]
    · rw [Finset.sum_pair (zero_ne_one : (0 : ZMod (3 ^ 2)) ≠ 1), hξ0, hξ1]
      convert rfl
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [ξ, hx.1, hx.2]
  have hl2 : pmfL2Norm (ξ.map π) = Real.sqrt (1 / 2) := by
    rw [pmfL2Norm_def]
    congr 1
    change ∑ i : Fin 3, (((ξ.map π) i).toReal) ^ 2 = 1 / 2
    rw [Fin.sum_univ_three]
    change (((ξ.map π) 0).toReal) ^ 2 + (((ξ.map π) 1).toReal) ^ 2 +
      (((ξ.map π) 2).toReal) ^ 2 = 1 / 2
    have h2ne0 : (2 : ZMod 3) ≠ 0 := fun h => by
      have hv := congrArg ZMod.val h
      change (2 : Fin 3).val = (0 : Fin 3).val at hv
      omega
    have h2ne1 : (2 : ZMod 3) ≠ 1 := fun h => by
      have hv := congrArg ZMod.val h
      change (2 : Fin 3).val = (1 : Fin 3).val at hv
      omega
    rw [show (ξ.map π) 0 = 1 / 2 by rw [hπ_sum]; simp [π],
      show (ξ.map π) 1 = 1 / 2 by rw [hπ_sum]; simp [π],
      show (ξ.map π) 2 = 0 by rw [hπ_sum, map_zero, map_one]; simp [h2ne0, h2ne1]]
    norm_num
  have hρ_pos : 0 < maxNonUnitFourierNorm ξ := by
    let χ : AddChar (ZMod (3 ^ 2)) ℂ := ZMod.stdAddChar.mulShift (1 : ZMod (3 ^ 2))
    have hχ_ne0 : χ ≠ 0 := fun h => (ZMod.isPrimitive_stdAddChar (3 ^ 2)) (by decide) h
    have hexp_val : pmfAddCharExpect ξ χ =
        ((1 / 2 : ℝ) : ℂ) * (1 + Complex.exp (2 * Real.pi * Complex.I / 9)) := by
      rw [pmfAddCharExpect_def]
      have hsum : ∑ x : ZMod (3 ^ 2), ((ξ x).toReal : ℂ) * χ x =
          ∑ x ∈ ({(0 : ZMod (3 ^ 2)), 1} : Finset (ZMod (3 ^ 2))), ((ξ x).toReal : ℂ) * χ x := by
        refine (Finset.sum_subset
          (Finset.subset_univ ({(0 : ZMod (3 ^ 2)), 1} : Finset (ZMod (3 ^ 2))))
          fun x _ hx => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [ξ, hx.1, hx.2]
      have hχ1 : χ 1 = Complex.exp (2 * Real.pi * Complex.I / 9) := by
        dsimp only [χ]
        rw [AddChar.mulShift_apply, mul_one]
        change ZMod.stdAddChar ((1 : ℤ) : ZMod (3 ^ 2)) = _
        rw [ZMod.stdAddChar_coe]
        push_cast
        ring_nf
      rw [hsum, Finset.sum_pair (zero_ne_one : (0 : ZMod (3 ^ 2)) ≠ 1),
        hξ0, hξ1, AddChar.map_zero_eq_one, hχ1]
      norm_num
      ring
    have hne0 : pmfAddCharExpect ξ χ ≠ 0 := by
      rw [hexp_val]
      intro hzero
      have hre := congrArg Complex.re ((mul_eq_zero.mp hzero).resolve_left (by norm_num))
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      rw [show (Complex.exp (2 * Real.pi * Complex.I / 9)).re = Real.cos (2 * Real.pi / 9) by
        rw [show 2 * Real.pi * Complex.I / 9 = ((2 * Real.pi / 9 : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_ofReal_mul_I_re]] at hre
      have hcos_pos : 0 < Real.cos (2 * Real.pi / 9) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      linarith
    exact (norm_pos_iff.mpr hne0).trans_le (norm_pmfAddCharExpect_le_maxNonUnitFourierNorm ξ
      (norm_pmfAddCharExpect_lt_one_of_isUnit_diff ⟨1, h1_supp, 0, h0_supp, by simp⟩ hχ_ne0))
  exact ⟨ξ, (notConcentratedModMaximalIdeal_iff_exists_unit_diff _ _).mpr
      ⟨1, h1_supp, 0, h0_supp, by simp⟩,
    notAffineProperSubring_zmod (3 ^ 2) ξ, hl2,
    by rw [hl2, Real.sqrt_lt' zero_lt_one]; norm_num, hρ_pos⟩

/-- Concrete intended-domain non-vacuity witness on the finite local ring `DualNumber (ZMod 3)`
(`𝔽_3[ε]/(ε^2)`, of cardinality `9` and not isomorphic to `ZMod 9`):
1. `ξ_sub` supported uniformly on `{0, 1}` satisfies `NotConcentratedModMaximalIdeal` yet fails
   `NotAffineProperSubring` because `{0, 1}` lies inside the proper subring `ZMod 3`;
2. `ξ_full` supported uniformly on `{0, 1, DualNumber.eps}` satisfies BOTH
   `NotConcentratedModMaximalIdeal` and `NotAffineProperSubring`. -/
theorem nonVacuity_dualNumber_zmod_three :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    IsLocalRing (DualNumber (ZMod 3)) ∧
    (∃ ξ_sub : PMF (DualNumber (ZMod 3)),
      NotConcentratedModMaximalIdeal (DualNumber (ZMod 3)) ξ_sub ∧
      ¬ NotAffineProperSubring (DualNumber (ZMod 3)) ξ_sub) ∧
    (∃ ξ_full : PMF (DualNumber (ZMod 3)),
      NotConcentratedModMaximalIdeal (DualNumber (ZMod 3)) ξ_full ∧
      NotAffineProperSubring (DualNumber (ZMod 3)) ξ_full) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype (DualNumber (ZMod 3)) := inferInstanceAs (Fintype (ZMod 3 × ZMod 3))
  let ξ_sub : PMF (DualNumber (ZMod 3)) :=
    twoPointUniformPMFLocal (0 : DualNumber (ZMod 3)) 1 zero_ne_one
  have hsub0 : ξ_sub 0 = (1 / 2 : ℝ≥0∞) := by simp [ξ_sub]
  have hsub1 : ξ_sub 1 = (1 / 2 : ℝ≥0∞) := by simp [ξ_sub]
  have hsub_not_aff : ¬ NotAffineProperSubring (DualNumber (ZMod 3)) ξ_sub := by
    rw [notAffineProperSubring_iff, not_forall]
    refine ⟨(TrivSqZeroExt.inlHom (ZMod 3) (ZMod 3)).range, ?_⟩
    rw [not_forall]
    refine ⟨0, ?_⟩
    rw [not_imp, not_not]
    refine ⟨fun htop => ?_, fun x hx => ?_⟩
    · rcases (htop ▸ trivial : (DualNumber.eps : DualNumber (ZMod 3)) ∈
          (TrivSqZeroExt.inlHom (ZMod 3) (ZMod 3)).range) with ⟨r, hr⟩
      have hsnd := congrArg TrivSqZeroExt.snd hr
      rw [DualNumber.snd_eps] at hsnd
      simp [TrivSqZeroExt.inlHom] at hsnd
    · rw [PMF.mem_support_iff] at hx
      have hx01 : x = 0 ∨ x = 1 := by
        by_contra hnot
        push Not at hnot
        exact hx (by simp [ξ_sub, hnot.1, hnot.2])
      rcases hx01 with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  let elems : Fin 3 → DualNumber (ZMod 3) := ![0, 1, DualNumber.eps]
  let ξ_full : PMF (DualNumber (ZMod 3)) := (PMF.uniformFintype (Fin 3)).map elems
  have hfull_supp : ∀ i : Fin 3, elems i ∈ ξ_full.support := fun i => by
    dsimp only [ξ_full]
    rw [PMF.support_map]
    exact ⟨i, by simp, rfl⟩
  have hfull_aff : NotAffineProperSubring (DualNumber (ZMod 3)) ξ_full := by
    rw [notAffineProperSubring_iff]
    intro S c hne hsub
    have he_mem : (DualNumber.eps : DualNumber (ZMod 3)) ∈ S := by
      simpa [elems] using S.sub_mem (hsub (hfull_supp 2)) (hsub (hfull_supp 0))
    have hinl_mem : ∀ r : ZMod 3, TrivSqZeroExt.inl r ∈ S := fun r => by
      have hcast : ((r.val : ℤ) : DualNumber (ZMod 3)) = TrivSqZeroExt.inl r := by
        simpa [ZMod.natCast_zmod_val] using
          (map_intCast (TrivSqZeroExt.inlHom (ZMod 3) (ZMod 3)) (r.val : ℤ)).symm
      rw [← hcast]
      exact intCast_mem S (r.val : ℤ)
    apply hne
    ext z
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rw [show z = TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inl z.snd * DualNumber.eps by
      apply TrivSqZeroExt.ext <;> simp]
    exact S.add_mem (hinl_mem z.fst) (S.mul_mem (hinl_mem z.snd) he_mem)
  exact ⟨inferInstance,
    ⟨ξ_sub, (notConcentratedModMaximalIdeal_iff_exists_unit_diff _ _).mpr
      ⟨1, by rw [PMF.mem_support_iff, hsub1]; norm_num,
       0, by rw [PMF.mem_support_iff, hsub0]; norm_num, by simp⟩, hsub_not_aff⟩,
    ⟨ξ_full, (notConcentratedModMaximalIdeal_iff_exists_unit_diff _ _).mpr
      ⟨elems 1, hfull_supp 1, elems 0, hfull_supp 0, by simp [elems]⟩, hfull_aff⟩⟩

/-- Concrete non-degenerate flag witness over `ZMod (3 ^ 2)`: a pair of `2 × 2` matrices
`(M_0, M_1)` giving a strictly decreasing column-span flag `im(M_0 * M_1) < im(M_0)` and a
surjective transition map `coker(M_0 * M_1) →ₗ[ZMod 9] coker(M_0)` whose kernel is nontrivial.
-/
theorem nonVacuity_zmod_nine_colSpanFlag_strict :
    ∃ Ms : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 9),
      colSpan (partialProd Ms 1) < colSpan (partialProd Ms 0) ∧
      Function.Surjective (cokernelPartialProdTransition Ms (by decide : (0 : Fin 2) ≤ 1)) ∧
      ¬ Function.Injective (cokernelPartialProdTransition Ms (by decide : (0 : Fin 2) ≤ 1)) := by
  let M₀ : Matrix (Fin 2) (Fin 2) (ZMod 9) := 1
  let M₁ : Matrix (Fin 2) (Fin 2) (ZMod 9) := Matrix.of fun i j => if i = 0 ∧ j = 0 then 3 else 0
  let Ms : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 9) := ![M₀, M₁]
  have hle : colSpan (partialProd Ms 1) ≤ colSpan (partialProd Ms 0) :=
    colSpan_partialProd_anti Ms (by decide : (0 : Fin 2) ≤ 1)
  have hne : colSpan (partialProd Ms 1) ≠ colSpan (partialProd Ms 0) := by
    intro heq
    have h0 : partialProd Ms 0 = M₀ := by simp [Ms]
    have h1 : partialProd Ms 1 = M₀ * M₁ := by
      change partialProd Ms ⟨0 + 1, by decide⟩ = _
      rw [partialProd_succ Ms 0 (by decide), show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
        partialProd_zero]
      simp [Ms]
    have he₁_in : (fun i : Fin 2 => if i = 0 then (1 : ZMod 9) else 0) ∈
        colSpan (partialProd Ms 0) := by
      rw [h0, colSpan_def, LinearMap.mem_range]
      refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
      ext i
      simp [M₀]
    rw [← heq, h1, colSpan_def, LinearMap.mem_range] at he₁_in
    obtain ⟨w, hw⟩ := he₁_in
    have hw0 := congrFun hw 0
    simp only [Matrix.mulVecLin_apply, M₀, Matrix.one_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, M₁, Matrix.of_apply] at hw0
    norm_num at hw0
    have hdvd : (3 : ZMod 9) * w 0 = 1 := by simpa using hw0
    have := congrArg (fun x : ZMod 9 => x.val % 3) hdvd
    have h1val : (1 : ZMod 9).val = 1 := by decide
    have hmul : ((3 : ZMod 9) * w 0).val = (3 * (w 0).val) % 9 := by
      rw [ZMod.val_mul]
      rfl
    rw [hmul, h1val] at this
    omega
  have hsurj := cokernelPartialProdTransition_surjective Ms (by decide : (0 : Fin 2) ≤ 1)
  refine ⟨Ms, lt_of_le_of_ne hle hne, hsurj, ?_⟩
  intro hinj
  have htop0 : colSpan (partialProd Ms 0) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [partialProd_zero, colSpan_def, LinearMap.mem_range]
    exact ⟨v, by simp [Ms, M₀]⟩
  have _ := cokernelMod_subsingleton_of_colSpan_eq_top htop0
  have _ : Subsingleton (CokernelMod (partialProd Ms 1)) :=
    Function.Injective.subsingleton hinj
  have hmem : (fun i : Fin 2 => if i = 0 then (1 : ZMod 9) else 0) ∈
      colSpan (partialProd Ms 1) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact Subsingleton.elim _ 0
  have h1 : partialProd Ms 1 = M₀ * M₁ := by
    change partialProd Ms ⟨0 + 1, by decide⟩ = _
    rw [partialProd_succ Ms 0 (by decide), show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
      partialProd_zero]
    simp [Ms]
  rw [h1, colSpan_def, LinearMap.mem_range] at hmem
  obtain ⟨w, hw⟩ := hmem
  have hw0 := congrFun hw 0
  simp only [Matrix.mulVecLin_apply, M₀, Matrix.one_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, M₁, Matrix.of_apply] at hw0
  norm_num at hw0
  have hdvd : (3 : ZMod 9) * w 0 = 1 := by simpa using hw0
  have := congrArg (fun x : ZMod 9 => x.val % 3) hdvd
  have h1val : (1 : ZMod 9).val = 1 := by decide
  have hmul : ((3 : ZMod 9) * w 0).val = (3 * (w 0).val) % 9 := by
    rw [ZMod.val_mul]
    rfl
  rw [hmul, h1val] at this
  omega

end NonVacuityWitnesses

end Papers.arxiv_2609_10899
