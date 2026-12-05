module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wang, Guodong Zhou, "A Symmetric
   Counterexample to the Snashall--Solberg Conjecture", arXiv:2608.17706,
   https://arxiv.org/abs/2608.17706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17706.BarHomotopy
public import Papers.arxiv_2608_17706.KoszulMonomials

import Mathlib.RingTheory.Noetherian.Basic

/-!
# Koszul Comparison Isomorphism for `XuSnashallAlgebra K` Modulo Nilpotents

This module combines the contracting bar-to-Koszul homotopy (`BarHomotopy`) with the target
homomorphisms and monomial surjectivity (`CohomologyToTarget`, `KoszulMonomials`) to prove
radical nilpotence of shuffle-vanishing cocycles, identify the kernel of `cohomologyToMvPolyAlgHom`
with the homogeneous nilpotence ideal, construct the graded `K`-algebra equivalences
`xuSnashallCohomologyModNilEquivCharTwo` and `xuSnashallCohomologyModNilEquivCharNeTwo`, and deduce
that `HH^*(XuSnashallAlgebra K) / 𝒩` is neither finitely generated as a `K`-algebra nor
Noetherian.

## Main definitions

* `Papers.arxiv_2608_17706.xuSnashallCohomologyModNilEquivCharTwo`: graded `K`-algebra
  isomorphism `HH^*(A) / 𝒩 ≃ₐᵍ[K] XuSnashallTargetCharTwo K` when `(2 : K) = 0`.
* `Papers.arxiv_2608_17706.xuSnashallCohomologyModNilEquivCharNeTwo`: graded `K`-algebra
  isomorphism `HH^*(A) / 𝒩 ≃ₐᵍ[K] XuSnashallTargetCharNeTwo K` when `(2 : K) ≠ 0`.

## Main results

* `Papers.arxiv_2608_17706.isNilpotent_mkDeg_of_shuffleCoeff_zero`: every cocycle whose
  `(p, q)`-shuffle coefficients all vanish represents a nilpotent cohomology class.
* `Papers.arxiv_2608_17706.ker_cohomologyToTargetCharTwo_le`,
  `Papers.arxiv_2608_17706.ker_cohomologyToTargetCharNeTwo_le`: kernel containment inside the
  homogeneous nilpotence ideal.
* `Papers.arxiv_2608_17706.not_finiteType_xuSnashall_modNil`,
  `Papers.arxiv_2608_17706.not_isNoetherianRing_xuSnashall_modNil`: non-finite-generation and
  non-Noetherianness of `HH^*(XuSnashallAlgebra K) / 𝒩` over any field `K`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Formalizes `thm:xu-snashall` (`Counterexample.tex`, lines 86--100)
and the non-Noetherian consequence at line 102.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open RingTheory
open scoped GradedAlgebra

/-! ### 1. Radical nilpotence for shuffle-vanishing cocycles -/

private theorem mkDeg_sub {K : Type*} [CommRing K] (n : ℕ)
    {f₁ f₂ : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf₁ : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f₁ = 0)
    (hf₂ : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f₂ = 0) :
    HochschildCohomology.mkDeg n (f₁ - f₂) (by rw [map_sub, hf₁, hf₂, sub_zero]) =
      HochschildCohomology.mkDeg n f₁ hf₁ - HochschildCohomology.mkDeg n f₂ hf₂ := by
  have hneg : HochschildCohomology.mkDeg n ((-1 : K) • f₂) (by rw [map_smul, hf₂, smul_zero]) =
      -HochschildCohomology.mkDeg n f₂ hf₂ := by
    rw [HochschildCohomology.mkDeg_smul, neg_one_smul]
  have hadd := HochschildCohomology.mkDeg_add n hf₁ (by rw [map_smul, hf₂, smul_zero] :
    hochschildCoboundaryDeg K (XuSnashallAlgebra K) n ((-1 : K) • f₂) = 0)
  rw [hneg, ← sub_eq_add_neg] at hadd
  convert hadd using 2
  rw [sub_eq_add_neg, neg_one_smul]

/-- Any Hochschild cocycle of `XuSnashallAlgebra K` whose `(p, q)`-shuffle coefficients all vanish
represents a nilpotent class in `HochschildCohomology K (XuSnashallAlgebra K)`. -/
theorem isNilpotent_mkDeg_of_shuffleCoeff_zero {K : Type*} [CommRing K] {n : ℕ}
    {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0)
    (h0 : ∀ p q, p + q = n → shuffleCoeff p q f = 0) :
    IsNilpotent (HochschildCohomology.mkDeg n f hf) := by
  cases n with
  | zero => exact isNilpotent_mkDeg_zero_of_shuffleCoeff_zero hf (h0 0 0 rfl)
  | succ m =>
    let g : KoszulCochain K (m + 1) := hochschildToKoszul K (m + 1) f
    let f' : HochschildCochain K (XuSnashallAlgebra K) (m + 1) := koszulToHochschild K (m + 1) g
    have hsub := koszulToHochschild_hochschildToKoszul_sub_mem_coboundariesDeg m hf
    have hf'_eq : f' = f - hochschildCoboundaryDeg K (XuSnashallAlgebra K) m
        (barHomotopyDual K m f) := by
      rw [hochschildCoboundaryDeg_barHomotopyDual m hf, sub_sub_cancel]
    have hf' : hochschildCoboundaryDeg K (XuSnashallAlgebra K) (m + 1) f' = 0 := by
      rw [hf'_eq, map_sub, hf, hochschildCoboundaryDeg_hochschildCoboundaryDeg, sub_zero]
    have hmk : HochschildCohomology.mkDeg (m + 1) f hf =
        HochschildCohomology.mkDeg (m + 1) f' hf' := by
      have hzero : HochschildCohomology.mkDeg (m + 1) (f - f')
          (by rw [map_sub, hf, hf', sub_zero]) = 0 :=
        (HochschildCohomology.mkDeg_eq_zero_iff (m + 1) (f - f') _).mpr hsub
      rw [mkDeg_sub (m + 1) hf hf', sub_eq_zero] at hzero
      exact hzero
    have hgG : ∀ q : Fin (m + 2), (g.rep.1 q).1 ∈ xuSnashallRad K := fun q ↦ by
      rw [mem_xuSnashallRad_iff]
      refine ⟨?_, ?_⟩
      · have hcob : shuffleCoeff (m + 1 - (q : ℕ)) (q : ℕ) (f - f') = 0 :=
          shuffleCoeff_eq_zero_of_mem_coboundariesDeg _ _ hsub
        rw [shuffleCoeff_sub, h0 _ _ (by have := q.isLt; omega), zero_sub, neg_eq_zero] at hcob
        have hshuf := shuffleCoeff_koszulToHochschild K
          (by have := q.isLt; omega : (m + 1 - (q : ℕ)) + (q : ℕ) = m + 1) g
        have hfin : (⟨(q : ℕ), by omega⟩ : Fin (m + 2)) = q := Fin.ext rfl
        rw [hfin] at hshuf
        exact hshuf.symm.trans hcob
      · have hx1 := (mem_idempCorner.mp (g.rep.1 q).2).1
        rw [vertexIdemp_one] at hx1
        have h := congrArg (fun z ↦ (xuSnashallModelEquiv K z).e2) hx1
        simpa using h.symm
    have hgK : g.rep.2.1 ∈ xuSnashallRad K := idempCorner_one_two_mem_rad g.rep.2
    have hrad : ∀ t : Fin (m + 1) → XuSnashallAlgebra K,
        koszulToHochschild K (m + 1) g t ∈ xuSnashallRad K := fun t ↦ by
      rw [koszulToHochschild_apply]
      nth_rw 1 [koszulChain_succ_eq_sum m (barToKoszul K (m + 1) t)]
      rw [map_add]
      refine (xuSnashallRad K).add_mem ?_ ?_
      · rw [map_sum]
        refine Finset.sum_induction _ (· ∈ xuSnashallRad K)
          (fun _ _ ↦ (xuSnashallRad K).add_mem) (xuSnashallRad K).zero_mem fun q _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_induction _ (· ∈ xuSnashallRad K)
          (fun _ _ ↦ (xuSnashallRad K).add_mem) (xuSnashallRad K).zero_mem fun idx _ ↦ ?_
        rw [koszulCochainEval_smul_left, koszulCochainEval_smul_right, koszulCochainEval_koszulGenG]
        exact (xuSnashallRad K).mul_mem_left _ _ ((xuSnashallRad K).mul_mem_right _ _ (hgG q))
      · rw [map_sum]
        refine Finset.sum_induction _ (· ∈ xuSnashallRad K)
          (fun _ _ ↦ (xuSnashallRad K).add_mem) (xuSnashallRad K).zero_mem fun idx _ ↦ ?_
        rw [koszulCochainEval_smul_left, koszulCochainEval_smul_right, koszulCochainEval_koszulGenK]
        exact (xuSnashallRad K).mul_mem_left _ _ ((xuSnashallRad K).mul_mem_right _ _ hgK)
    rw [hmk]
    exact isNilpotent_mkDeg_of_mem_xuSnashallRad hf' hrad

/-! ### 2. Kernel identification and graded cohomology equivalences -/

private theorem mem_homogeneousNilpotentIdeal_of_forall_mkDeg {K Λ : Type*} [CommRing K] [Ring Λ]
    [Algebra K Λ] (x : HochschildCohomology K Λ)
    (hx : ∀ (n : ℕ) (f : HochschildCochain K Λ n) (hf : hochschildCoboundaryDeg K Λ n f = 0),
      HochschildCohomology.mkDeg n f hf =
        (DirectSum.decompose (hochschildCohomologyGrading K Λ) x (n : ℤ) :
          HochschildCohomology K Λ) →
      IsNilpotent (HochschildCohomology.mkDeg n f hf)) :
    x ∈ (GradedAlgebra.homogeneousNilpotentIdeal (hochschildCohomologyGrading K Λ)).asIdeal := by
  classical
  rw [← DirectSum.sum_support_decompose (hochschildCohomologyGrading K Λ) x]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  cases i with
  | negSucc k =>
    have hxi := (DirectSum.decompose (hochschildCohomologyGrading K Λ) x (Int.negSucc k)).2
    rw [HochschildCohomology.eq_zero_of_mem_grading_negSucc k hxi]
    exact Ideal.zero_mem _
  | ofNat n =>
    have hxi : (DirectSum.decompose (hochschildCohomologyGrading K Λ) x (Int.ofNat n) :
        HochschildCohomology K Λ) ∈ hochschildCohomologyGrading K Λ (n : ℤ) := by
      simp only [Int.ofNat_eq_natCast, SetLike.coe_mem]
    obtain ⟨f, hf, hmk⟩ := HochschildCohomology.exists_mkDeg_of_mem_grading n hxi
    rw [← hmk]
    refine TwoSidedIdeal.mem_asIdeal.mp (GradedAlgebra.mem_homogeneousNilpotentIdeal_of_mem
      (HochschildCohomology.mkDeg_mem_grading n f hf) (hx n f hf ?_))
    simpa only [Int.ofNat_eq_natCast] using hmk

/-- The kernel of `cohomologyToTargetCharTwo K` lies inside the homogeneous nilpotence ideal of
`HochschildCohomology K (XuSnashallAlgebra K)`. -/
theorem ker_cohomologyToTargetCharTwo_le (K : Type*) [CommRing K] [IsCancelMulZero K] :
    RingHom.ker (cohomologyToTargetCharTwo K).toRingHom ≤
      (GradedAlgebra.homogeneousNilpotentIdeal
        (hochschildCohomologyGrading K (XuSnashallAlgebra K))).asIdeal := by
  intro x hx
  refine mem_homogeneousNilpotentIdeal_of_forall_mkDeg x fun n f hf hmk ↦ ?_
  refine isNilpotent_mkDeg_of_shuffleCoeff_zero hf
    (shuffleCoeff_eq_zero_of_cohomologyToMvPoly_mkDeg_eq_zero (hf := hf) ?_)
  rw [hmk]
  exact (mem_ker_cohomologyToTargetCharTwo_iff).mp
    (decompose_mem_ker_cohomologyToTargetCharTwo hx n)

/-- The kernel of `cohomologyToTargetCharNeTwo K h2` lies inside the homogeneous nilpotence ideal
of `HochschildCohomology K (XuSnashallAlgebra K)`. -/
theorem ker_cohomologyToTargetCharNeTwo_le (K : Type*) [CommRing K] [IsCancelMulZero K]
    (h2 : (2 : K) ≠ 0) :
    RingHom.ker (cohomologyToTargetCharNeTwo K h2).toRingHom ≤
      (GradedAlgebra.homogeneousNilpotentIdeal
        (hochschildCohomologyGrading K (XuSnashallAlgebra K))).asIdeal := by
  intro x hx
  refine mem_homogeneousNilpotentIdeal_of_forall_mkDeg x fun n f hf hmk ↦ ?_
  refine isNilpotent_mkDeg_of_shuffleCoeff_zero hf
    (shuffleCoeff_eq_zero_of_cohomologyToMvPoly_mkDeg_eq_zero (hf := hf) ?_)
  rw [hmk]
  exact (mem_ker_cohomologyToTargetCharNeTwo_iff h2).mp
    (decompose_mem_ker_cohomologyToTargetCharNeTwo h2 hx n)

private theorem isReduced_of_isCancelMulZero {K : Type*} [CommRing K] [IsCancelMulZero K] :
    IsReduced K := by
  refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
  revert hn
  induction n with
  | zero =>
    intro hn
    rw [pow_zero] at hn
    have hx1 : x = x * 1 := (mul_one x).symm
    rw [hx1, hn, mul_zero]
  | succ k ih =>
    intro hn
    rw [pow_succ'] at hn
    rcases mul_eq_zero.mp hn with hx | hk
    · exact hx
    · exact ih hk

/-- Graded `K`-algebra isomorphism `HH^*(A) / 𝒩 ≃ₐᵍ[K] K ⊕ K[x, y] y` when `(2 : K) = 0`. -/
noncomputable def xuSnashallCohomologyModNilEquivCharTwo (K : Type*) [CommRing K]
    [IsCancelMulZero K] (h2 : (2 : K) = 0) :
    GradedAlgebra.modHomogeneousNilpotentGrading
        (hochschildCohomologyGrading K (XuSnashallAlgebra K)) ≃ₐᵍ[K]
      xuSnashallTargetCharTwoGrading K :=
  have : IsReduced K := isReduced_of_isCancelMulZero
  GradedAlgebra.gradedAlgEquivOfKerModHomogeneousNilpotentOfIsReduced
    (cohomologyToTargetCharTwo K)
    (cohomologyToTargetCharTwo_surjective h2)
    (ker_cohomologyToTargetCharTwo_le K)

/-- Graded `K`-algebra isomorphism `HH^*(A) / 𝒩 ≃ₐᵍ[K] K ⊕ K[x², y²] y²` when `(2 : K) ≠ 0`. -/
noncomputable def xuSnashallCohomologyModNilEquivCharNeTwo (K : Type*) [CommRing K]
    [IsCancelMulZero K] (h2 : (2 : K) ≠ 0) :
    GradedAlgebra.modHomogeneousNilpotentGrading
        (hochschildCohomologyGrading K (XuSnashallAlgebra K)) ≃ₐᵍ[K]
      xuSnashallTargetCharNeTwoGrading K :=
  have : IsReduced K := isReduced_of_isCancelMulZero
  GradedAlgebra.gradedAlgEquivOfKerModHomogeneousNilpotentOfIsReduced
    (cohomologyToTargetCharNeTwo K h2)
    (cohomologyToTargetCharNeTwo_surjective h2)
    (ker_cohomologyToTargetCharNeTwo_le K h2)

/-! ### 3. Non-finite-generation and non-Noetherianness of `HH*(A) / 𝒩` -/

/-- Over any field `K` (in fact any nontrivial cancel-zero commutative ring), `HH^*(A) / 𝒩` is not
finitely generated as a `K`-algebra. -/
theorem not_finiteType_xuSnashall_modNil (K : Type*) [CommRing K] [IsCancelMulZero K]
    [Nontrivial K] :
    ¬ Algebra.FiniteType K
      (GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading K (XuSnashallAlgebra K))) := by
  intro hft
  by_cases h2 : (2 : K) = 0
  · exact not_finiteType_xuSnashallTargetCharTwo K
      (Algebra.FiniteType.equiv hft (xuSnashallCohomologyModNilEquivCharTwo K h2).toAlgEquiv)
  · exact not_finiteType_xuSnashallTargetCharNeTwo K
      (Algebra.FiniteType.equiv hft (xuSnashallCohomologyModNilEquivCharNeTwo K h2).toAlgEquiv)

/-- Over any field `K` (in fact any nontrivial cancel-zero commutative ring), `HH^*(A) / 𝒩` is not
a Noetherian ring. -/
theorem not_isNoetherianRing_xuSnashall_modNil (K : Type*) [CommRing K] [IsCancelMulZero K]
    [Nontrivial K] :
    ¬ IsNoetherianRing
      (GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading K (XuSnashallAlgebra K))) := by
  intro hnoeth
  by_cases h2 : (2 : K) = 0
  · exact not_isNoetherianRing_xuSnashallTargetCharTwo K
      (isNoetherianRing_of_ringEquiv _
        (xuSnashallCohomologyModNilEquivCharTwo K h2).toAlgEquiv.toRingEquiv)
  · exact not_isNoetherianRing_xuSnashallTargetCharNeTwo K
      (isNoetherianRing_of_ringEquiv _
        (xuSnashallCohomologyModNilEquivCharNeTwo K h2).toAlgEquiv.toRingEquiv)

end Papers.arxiv_2608_17706
