module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Kai Wang and Guodong Zhou, "A Symmetric Counterexample to
the Snashall--Solberg Conjecture", arXiv:2608.17706 (2026-08-18),
https://arxiv.org/abs/2608.17706. Original paper copyright (c) 2026 Kai Wang
and Guodong Zhou, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2608_17706/README.md. -/

public import PaperLib.RingTheory.HochschildCohomology.LowDegree
public import PaperLib.RingTheory.HochschildCohomology.NilpotenceIdeal
public import Papers.arxiv_2608_17706.BarHomomorphism
public import Papers.arxiv_2608_17706.TargetAlgebra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Graded Algebra Homomorphisms from `HH*(A)` to the Polynomial Target Algebras

This module lifts the signed `(a, b)`-shuffle functional `shuffleCoeff` on Hochschild cochains of
`XuSnashallAlgebra K` to degree-`n` polynomial evaluation `cochainToPoly`, to an algebra
homomorphism `cohomologyToMvPolyAlgHom` from `HochschildCohomology K (XuSnashallAlgebra K)` to
`MvPolynomial (Fin 2) K`, and to the two graded `K`-algebra homomorphisms into
`XuSnashallTargetCharTwo K` (valid for all `[CommRing K] [IsCancelMulZero K]`) and
`XuSnashallTargetCharNeTwo K` (when `(2 : K) ≠ 0`). It also establishes degree-`0` kernel
nilpotence, monomial-span decompositions of both target algebras, monomial image criteria, and
homogeneous decomposition of both kernels.

## Main definitions

* `Papers.arxiv_2608_17706.cochainToPoly`: degree-`n` `K`-linear map sending a Hochschild
  `n`-cochain `f` to `∑ p + q = n, shuffleCoeff p q f • x^p y^q`.
* `Papers.arxiv_2608_17706.cohomologyToMvPolyAlgHom`: `K`-algebra homomorphism
  `HochschildCohomology K (XuSnashallAlgebra K) →ₐ[K] MvPolynomial (Fin 2) K`.
* `Papers.arxiv_2608_17706.cohomologyToTargetCharTwo`: graded `K`-algebra homomorphism
  `hochschildCohomologyGrading K (XuSnashallAlgebra K) →ₐᵍ[K] xuSnashallTargetCharTwoGrading K`.
* `Papers.arxiv_2608_17706.cohomologyToTargetCharNeTwo`: graded `K`-algebra homomorphism
  `hochschildCohomologyGrading K (XuSnashallAlgebra K) →ₐᵍ[K] xuSnashallTargetCharNeTwoGrading K`
  assuming `(2 : K) ≠ 0`.

## Main results

* `Papers.arxiv_2608_17706.coeff_cochainToPoly`,
  `Papers.arxiv_2608_17706.isHomogeneous_cochainToPoly`,
  `Papers.arxiv_2608_17706.cochainToPoly_eq_zero_of_mem_coboundariesDeg`,
  `Papers.arxiv_2608_17706.cochainToPoly_one`,
  `Papers.arxiv_2608_17706.cochainToPoly_cupProduct_of_cocycle`: coefficient extraction,
  homogeneity, coboundary vanishing, unit, and multiplicativity for `cochainToPoly`.
* `Papers.arxiv_2608_17706.cochainToPoly_mem_targetCharTwo_of_cocycle`,
  `Papers.arxiv_2608_17706.cochainToPoly_mem_targetCharNeTwo_of_cocycle`: target subalgebra
  membership for cocycles.
* `Papers.arxiv_2608_17706.isNilpotent_mkDeg_zero_of_shuffleCoeff_zero`: unconditional
  degree-`0` kernel nilpotence.
* `Papers.arxiv_2608_17706.eq_algebraMap_add_sum_targetCharTwoMonomial`,
  `Papers.arxiv_2608_17706.span_targetCharTwoMonomial_eq_top`,
  `Papers.arxiv_2608_17706.eq_algebraMap_add_sum_targetCharNeTwoMonomial`,
  `Papers.arxiv_2608_17706.span_targetCharNeTwoMonomial_eq_top`: monomial decompositions and
  spans of both target algebras.
* `Papers.arxiv_2608_17706.cohomologyToTargetCharTwo_mkDeg_eq_monomial`,
  `Papers.arxiv_2608_17706.cohomologyToTargetCharNeTwo_mkDeg_eq_monomial`: monomial image
  criteria on cocycles.
* `Papers.arxiv_2608_17706.shuffleCoeff_eq_zero_of_cohomologyToMvPoly_mkDeg_eq_zero`,
  `Papers.arxiv_2608_17706.isHomogeneous_ker_cohomologyToTargetCharTwo`,
  `Papers.arxiv_2608_17706.decompose_mem_ker_cohomologyToTargetCharTwo`,
  `Papers.arxiv_2608_17706.isHomogeneous_ker_cohomologyToTargetCharNeTwo`,
  `Papers.arxiv_2608_17706.decompose_mem_ker_cohomologyToTargetCharNeTwo`: kernel coefficient
  vanishing and homogeneous decomposition.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Supports `thm:xu-snashall` (`Counterexample.tex`, lines 86--100)
by constructing the graded comparison homomorphisms from `HH*(A)` to `K ⊕ K[x, y] y` and
`K ⊕ K[x^2, y^2] y^2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open RingTheory
open scoped DirectSum

/-! ### 1. Degree-`n` cochain-to-polynomial map -/

section CochainToPoly

private theorem fin2_eq_single_add_single (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i; fin_cases i <;> simp

private theorem single_add_single_eq_iff (p q : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) p + Finsupp.single 1 q = m ↔ p = m 0 ∧ q = m 1 := by
  constructor
  · intro h
    exact ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩
    exact (fin2_eq_single_add_single m).symm

private theorem degree_single_add_single (p q : ℕ) :
    (Finsupp.single (0 : Fin 2) p + Finsupp.single 1 q).degree = p + q := by
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

private theorem subalgebra_coe_sum {K : Type*} [CommSemiring K]
    (S : Subalgebra K (MvPolynomial (Fin 2) K)) {ι : Type*} (s : Finset ι)
    (g : ι → S) :
    ((∑ i ∈ s, g i : S) : MvPolynomial (Fin 2) K) =
      ∑ i ∈ s, (g i : MvPolynomial (Fin 2) K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Subalgebra.coe_add, ih]

/-- Degree-`n` `K`-linear map from Hochschild `n`-cochains of `XuSnashallAlgebra K` to
`MvPolynomial (Fin 2) K` sending `f` to `∑ p + q = n, shuffleCoeff p q f • x^p y^q`. -/
noncomputable def cochainToPoly (K : Type*) [CommRing K] (n : ℕ) :
    HochschildCochain K (XuSnashallAlgebra K) n →ₗ[K] MvPolynomial (Fin 2) K where
  toFun f :=
    ∑ pq ∈ Finset.antidiagonal n,
      MvPolynomial.monomial (Finsupp.single 0 pq.1 + Finsupp.single 1 pq.2)
        (shuffleCoeff pq.1 pq.2 f)
  map_add' f g := by
    simp only [shuffleCoeff_add, map_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [shuffleCoeff_smul, RingHom.id_apply, ← MvPolynomial.smul_monomial,
      Finset.smul_sum]

/-- Definitional unfolding of `cochainToPoly`. -/
theorem cochainToPoly_def (K : Type*) [CommRing K] (n : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    cochainToPoly K n f =
      ∑ pq ∈ Finset.antidiagonal n,
        MvPolynomial.monomial (Finsupp.single 0 pq.1 + Finsupp.single 1 pq.2)
          (shuffleCoeff pq.1 pq.2 f) := by
  rfl

/-- Coefficient of a monomial `m` in `cochainToPoly K n f`. -/
@[simp]
theorem coeff_cochainToPoly {K : Type*} [CommRing K] (n : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) (m : Fin 2 →₀ ℕ) :
    (cochainToPoly K n f).coeff m =
      if m 0 + m 1 = n then shuffleCoeff (m 0) (m 1) f else 0 := by
  rw [cochainToPoly_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, single_add_single_eq_iff]
  by_cases hm : m 0 + m 1 = n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Finset.sum_eq_single (m 0, m 1)]
    · simp
    · intro pq _ hpq
      rw [ite_eq_right_iff.mpr fun ⟨h0, h1⟩ ↦ absurd (Prod.ext h0 h1) hpq]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.2 hm) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    rw [ite_eq_right_iff.mpr fun ⟨h0, h1⟩ ↦ absurd (by rw [← h0, ← h1, hpq]) hm]

/-- `cochainToPoly K n f` is homogeneous of total degree `n`. -/
theorem isHomogeneous_cochainToPoly {K : Type*} [CommRing K] (n : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    MvPolynomial.IsHomogeneous (cochainToPoly K n f) n := by
  rw [cochainToPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun pq hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq
  exact MvPolynomial.isHomogeneous_monomial _ (by rw [degree_single_add_single, hpq])

/-- Every degree-`n` Hochschild coboundary maps to `0` under `cochainToPoly K n`. -/
theorem cochainToPoly_eq_zero_of_mem_coboundariesDeg {K : Type*} [CommRing K] {n : ℕ}
    {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : f ∈ hochschildCoboundariesDeg K (XuSnashallAlgebra K) n) :
    cochainToPoly K n f = 0 := by
  ext m
  rw [coeff_cochainToPoly, shuffleCoeff_eq_zero_of_mem_coboundariesDeg (m 0) (m 1) hf,
    ite_self]
  simp

/-- `cochainToPoly K 0` sends the unit `0`-cochain `HochschildCochain.one` to `1`. -/
@[simp]
theorem cochainToPoly_one (K : Type*) [CommRing K] :
    cochainToPoly K 0
      (HochschildCochain.one : HochschildCochain K (XuSnashallAlgebra K) 0) = 1 := by
  rw [cochainToPoly_def, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [Finsupp.single_zero, add_zero, shuffleCoeff_self_zero]
  have h1 : (HochschildCochain.one : HochschildCochain K (XuSnashallAlgebra K) 0)
      (fun _ ↦ XuSnashallAlgebra.a) = 1 := HochschildCochain.one_apply _
  rw [h1, map_one, MvPolynomial.monomial_zero', map_one]

/-- Over any `[CommRing K]` with `[IsCancelMulZero K]`, `cochainToPoly` turns the cup product
with a left cocycle into polynomial multiplication. -/
theorem cochainToPoly_cupProduct_of_cocycle {K : Type*} [CommRing K] [IsCancelMulZero K]
    {m n : ℕ} {f : HochschildCochain K (XuSnashallAlgebra K) m}
    (g : HochschildCochain K (XuSnashallAlgebra K) n)
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) m f = 0) :
    cochainToPoly K (m + n) (f.cupProduct g) = cochainToPoly K m f * cochainToPoly K n g := by
  ext μ
  rw [coeff_cochainToPoly, MvPolynomial.coeff_mul]
  have hlhs :
      (if μ 0 + μ 1 = m + n then shuffleCoeff (μ 0) (μ 1) (f.cupProduct g) else 0) =
        shuffleCoeff (μ 0) (μ 1) (f.cupProduct g) := by
    by_cases hμ : μ 0 + μ 1 = m + n
    · simp [hμ]
    · simp [hμ, shuffleCoeff_eq_zero_of_add_ne hμ]
  rw [hlhs, shuffleCoeff_cupProduct_of_cocycle g hf (μ 0) (μ 1)]
  refine Finset.sum_bij
    (fun uv _ ↦
      (Finsupp.single 0 uv.1.1 + Finsupp.single 1 uv.2.1,
        Finsupp.single 0 uv.1.2 + Finsupp.single 1 uv.2.2))
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ huv
    simp only [Finset.mem_product, Finset.mem_antidiagonal] at huv ⊢
    ext i; fin_cases i <;> simp [huv.1, huv.2]
  · rintro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ _ ⟨⟨p₁', p₂'⟩, ⟨q₁', q₂'⟩⟩ _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hp1 : p₁ = p₁' := by simpa using DFunLike.congr_fun h1 0
    have hq1 : q₁ = q₁' := by simpa using DFunLike.congr_fun h1 1
    have hp2 : p₂ = p₂' := by simpa using DFunLike.congr_fun h2 0
    have hq2 : q₂ = q₂' := by simpa using DFunLike.congr_fun h2 1
    subst hp1; subst hq1; subst hp2; subst hq2; rfl
  · rintro ⟨α, β⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    refine ⟨((α 0, β 0), (α 1, β 1)), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_antidiagonal]
      exact ⟨by simpa using DFunLike.congr_fun hab 0,
        by simpa using DFunLike.congr_fun hab 1⟩
    · exact Prod.ext (fin2_eq_single_add_single α).symm (fin2_eq_single_add_single β).symm
  · rintro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ _
    simp only [coeff_cochainToPoly, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
    by_cases hm : p₁ + q₁ = m <;> by_cases hn : p₂ + q₂ = n
    · simp [hm, hn]
    · simp [hm, hn, shuffleCoeff_eq_zero_of_add_ne hn]
    · simp [hm, hn, shuffleCoeff_eq_zero_of_add_ne hm]
    · simp [hm, hn, shuffleCoeff_eq_zero_of_add_ne hm]

/-- Over any commutative ring `K`, `cochainToPoly K n f` for a cocycle `f` belongs to
`xuSnashallTargetCharTwoSubalgebra K`. -/
theorem cochainToPoly_mem_targetCharTwo_of_cocycle {K : Type*} [CommRing K] {n : ℕ}
    {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) :
    cochainToPoly K n f ∈ xuSnashallTargetCharTwoSubalgebra K := by
  rw [mem_xuSnashallTargetCharTwoSubalgebra_iff_support]
  intro m hm
  have hcoeff : (cochainToPoly K n f).coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  rw [coeff_cochainToPoly] at hcoeff
  by_cases hadd : m 0 + m 1 = n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadd h)] at hcoeff
    cases n with
    | zero =>
      left
      exact fin2_eq_single_add_single m |>.trans (by
        have h0 : m 0 = 0 := by omega
        have h1 : m 1 = 0 := by omega
        simp [h0, h1])
    | succ k =>
      right
      by_contra hlt
      have hm1 : m 1 = 0 := by omega
      rw [hm1] at hcoeff
      exact hcoeff (shuffleCoeff_zero_right_of_cocycle (Nat.succ_pos k) (m 0) hf)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hadd)] at hcoeff
    exact absurd rfl hcoeff

/-- Over `[CommRing K] [IsCancelMulZero K]` with `(2 : K) ≠ 0`, `cochainToPoly K n f` for a
cocycle `f` belongs to `xuSnashallTargetCharNeTwoSubalgebra K`. -/
theorem cochainToPoly_mem_targetCharNeTwo_of_cocycle {K : Type*} [CommRing K] [IsCancelMulZero K]
    (h2 : (2 : K) ≠ 0) {n : ℕ} {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) :
    cochainToPoly K n f ∈ xuSnashallTargetCharNeTwoSubalgebra K := by
  rw [mem_xuSnashallTargetCharNeTwoSubalgebra_iff_support]
  intro m hm
  have hcoeff : (cochainToPoly K n f).coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  rw [coeff_cochainToPoly] at hcoeff
  by_cases hadd : m 0 + m 1 = n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadd h)] at hcoeff
    have he0 : Even (m 0) := Nat.not_odd_iff_even.mp fun hodd ↦
      hcoeff (shuffleCoeff_eq_zero_of_odd_left h2 (m 0) (m 1) hf hodd)
    have he1 : Even (m 1) := Nat.not_odd_iff_even.mp fun hodd ↦
      hcoeff (shuffleCoeff_eq_zero_of_odd_right h2 (m 0) (m 1) hf hodd)
    cases n with
    | zero =>
      left
      exact (fin2_eq_single_add_single m).trans (by
        have h0 : m 0 = 0 := by omega
        have h1 : m 1 = 0 := by omega
        simp [h0, h1])
    | succ k =>
      right
      refine ⟨he0, he1, ?_⟩
      have hm1_ne : m 1 ≠ 0 := fun hm1 ↦ by
        rw [hm1] at hcoeff
        exact hcoeff (shuffleCoeff_zero_right_of_cocycle (Nat.succ_pos k) (m 0) hf)
      obtain ⟨t, ht⟩ := he1
      omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hadd)] at hcoeff
    exact absurd rfl hcoeff

end CochainToPoly

/-! ### 2. Graded `K`-algebra homomorphisms on `HochschildCohomology` -/

section GradedHomomorphisms

private noncomputable def cohomologyDegToPoly (K : Type*) [CommRing K] (n : ℕ) :
    HochschildCohomologyDeg K (XuSnashallAlgebra K) n →ₗ[K] MvPolynomial (Fin 2) K :=
  Submodule.liftQ _
    ((cochainToPoly K n).comp
      (LinearMap.ker (hochschildCoboundaryDeg K (XuSnashallAlgebra K) n)).subtype)
    (fun _ hf ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hf
      exact cochainToPoly_eq_zero_of_mem_coboundariesDeg hf)

private noncomputable def gradingPieceToPoly (K : Type*) [CommRing K] :
    (i : ℤ) → ↥(hochschildCohomologyGrading K (XuSnashallAlgebra K) i) →ₗ[K]
      MvPolynomial (Fin 2) K
  | Int.ofNat n =>
      (cohomologyDegToPoly K n).comp
        (HochschildCohomology.gradingEquivDeg K (XuSnashallAlgebra K) n).toLinearMap
  | Int.negSucc _ => 0

private noncomputable def cohomologyToMvPolyLinear (K : Type*) [CommRing K] :
    HochschildCohomology K (XuSnashallAlgebra K) →ₗ[K] MvPolynomial (Fin 2) K :=
  (DirectSum.toModule K ℤ (MvPolynomial (Fin 2) K) (gradingPieceToPoly K)).comp
    (DirectSum.decomposeAlgEquiv
      (hochschildCohomologyGrading K (XuSnashallAlgebra K))).toLinearMap

private theorem cohomologyToMvPolyLinear_mkDeg {K : Type*} [CommRing K] (n : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n)
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) :
    cohomologyToMvPolyLinear K (HochschildCohomology.mkDeg n f hf) = cochainToPoly K n f := by
  dsimp only [cohomologyToMvPolyLinear, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    DirectSum.decomposeAlgEquiv_apply]
  have hdec := DirectSum.decompose_of_mem (hochschildCohomologyGrading K (XuSnashallAlgebra K))
    (HochschildCohomology.mkDeg_mem_grading n f hf)
  have hlof := DirectSum.lof_eq_of K ℤ
    (fun i ↦ ↥(hochschildCohomologyGrading K (XuSnashallAlgebra K) i)) (n : ℤ)
    ⟨HochschildCohomology.mkDeg n f hf, HochschildCohomology.mkDeg_mem_grading n f hf⟩
  have h1 := congrArg (DirectSum.toModule K ℤ (MvPolynomial (Fin 2) K) (gradingPieceToPoly K))
    (hdec.trans hlof.symm)
  have h2 := DirectSum.toModule_lof K (n : ℤ) (φ := gradingPieceToPoly K)
    ⟨HochschildCohomology.mkDeg n f hf, HochschildCohomology.mkDeg_mem_grading n f hf⟩
  refine (h1.trans h2).trans ?_
  change cohomologyDegToPoly K n
    (HochschildCohomology.gradingEquivDeg K (XuSnashallAlgebra K) n
      ⟨HochschildCohomology.mkDeg n f hf, HochschildCohomology.mkDeg_mem_grading n f hf⟩) = _
  rw [HochschildCohomology.gradingEquivDeg_mkDeg]
  rfl

private theorem exists_mkDeg_xuSnashall {K : Type*} [CommRing K] (m : ℕ)
    {a : HochschildCohomology K (XuSnashallAlgebra K)}
    (ha : a ∈ hochschildCohomologyGrading K (XuSnashallAlgebra K) (Int.ofNat m)) :
    ∃ (f : HochschildCochain K (XuSnashallAlgebra K) m)
      (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) m f = 0),
      HochschildCohomology.mkDeg m f hf = a :=
  HochschildCohomology.exists_mkDeg_of_mem_grading m (Int.ofNat_eq_natCast m ▸ ha)

private theorem cohomologyToMvPolyLinear_mul_of_mkDeg {K : Type*} [CommRing K] [IsCancelMulZero K]
    (m n : ℕ) (f : HochschildCochain K (XuSnashallAlgebra K) m)
    (g : HochschildCochain K (XuSnashallAlgebra K) n)
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) m f = 0)
    (hg : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n g = 0) :
    cohomologyToMvPolyLinear K
        (HochschildCohomology.mkDeg m f hf * HochschildCohomology.mkDeg n g hg) =
      cohomologyToMvPolyLinear K (HochschildCohomology.mkDeg m f hf) *
        cohomologyToMvPolyLinear K (HochschildCohomology.mkDeg n g hg) :=
  (congrArg (cohomologyToMvPolyLinear K) (HochschildCohomology.mkDeg_cupProduct hf hg).symm).trans
    ((cohomologyToMvPolyLinear_mkDeg (m + n) (f.cupProduct g) _).trans
      ((cochainToPoly_cupProduct_of_cocycle g hf).trans
        (by rw [cohomologyToMvPolyLinear_mkDeg, cohomologyToMvPolyLinear_mkDeg])))

private theorem cohomologyToMvPolyLinear_mul_of_mem {K : Type*} [CommRing K] [IsCancelMulZero K]
    (i j : ℤ) (a b : HochschildCohomology K (XuSnashallAlgebra K))
    (ha : a ∈ hochschildCohomologyGrading K (XuSnashallAlgebra K) i)
    (hb : b ∈ hochschildCohomologyGrading K (XuSnashallAlgebra K) j) :
    cohomologyToMvPolyLinear K (a * b) =
      cohomologyToMvPolyLinear K a * cohomologyToMvPolyLinear K b := by
  cases i with
  | negSucc k =>
    have ha0 : a = 0 := HochschildCohomology.eq_zero_of_mem_grading_negSucc k ha
    subst ha0; simp
  | ofNat m =>
    cases j with
    | negSucc l =>
      have hb0 : b = 0 := HochschildCohomology.eq_zero_of_mem_grading_negSucc l hb
      subst hb0; simp
    | ofNat n =>
      have hA := exists_mkDeg_xuSnashall m ha
      have hB := exists_mkDeg_xuSnashall n hb
      rcases hA with ⟨f, hf, hfa⟩
      rcases hB with ⟨g, hg, hgb⟩
      rw [← hfa, ← hgb]
      exact cohomologyToMvPolyLinear_mul_of_mkDeg m n f g hf hg

private theorem cohomologyToMvPolyLinear_mul {K : Type*} [CommRing K] [IsCancelMulZero K]
    (x y : HochschildCohomology K (XuSnashallAlgebra K)) :
    cohomologyToMvPolyLinear K (x * y) =
      cohomologyToMvPolyLinear K x * cohomologyToMvPolyLinear K y := by
  induction x using DirectSum.Decomposition.inductionOn
      (hochschildCohomologyGrading K (XuSnashallAlgebra K)) with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]
  | homogeneous a =>
    induction y using DirectSum.Decomposition.inductionOn
        (hochschildCohomologyGrading K (XuSnashallAlgebra K)) with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
    | homogeneous b => exact cohomologyToMvPolyLinear_mul_of_mem _ _ a.1 b.1 a.2 b.2

/-- `K`-algebra homomorphism from `HochschildCohomology K (XuSnashallAlgebra K)` to
`MvPolynomial (Fin 2) K` induced by `cochainToPoly` in each degree. -/
noncomputable def cohomologyToMvPolyAlgHom (K : Type*) [CommRing K] [IsCancelMulZero K] :
    HochschildCohomology K (XuSnashallAlgebra K) →ₐ[K] MvPolynomial (Fin 2) K :=
  AlgHom.ofLinearMap (cohomologyToMvPolyLinear K)
    (by
      have h1 : (1 : HochschildCohomology K (XuSnashallAlgebra K)) =
          HochschildCohomology.mkDeg 0 HochschildCochain.one
            HochschildCohomology.hochschildCoboundaryDeg_one_eq_zero :=
        HochschildCohomology.mkDeg_one.symm
      rw [h1, cohomologyToMvPolyLinear_mkDeg, cochainToPoly_one])
    cohomologyToMvPolyLinear_mul

/-- Evaluation of `cohomologyToMvPolyAlgHom K` on a homogeneous cohomology class
`mkDeg n f hf`. -/
@[simp]
theorem cohomologyToMvPolyAlgHom_mkDeg {K : Type*} [CommRing K] [IsCancelMulZero K] (n : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n)
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) :
    cohomologyToMvPolyAlgHom K (HochschildCohomology.mkDeg n f hf) = cochainToPoly K n f :=
  cohomologyToMvPolyLinear_mkDeg n f hf

/-- Every element in the image of `cohomologyToMvPolyAlgHom K` lies in
`xuSnashallTargetCharTwoSubalgebra K`. -/
theorem cohomologyToMvPolyAlgHom_mem_targetCharTwo (K : Type*) [CommRing K] [IsCancelMulZero K]
    (x : HochschildCohomology K (XuSnashallAlgebra K)) :
    cohomologyToMvPolyAlgHom K x ∈ xuSnashallTargetCharTwoSubalgebra K := by
  induction x using DirectSum.Decomposition.inductionOn
      (hochschildCohomologyGrading K (XuSnashallAlgebra K)) with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add]
    exact Subalgebra.add_mem _ hx₁ hx₂
  | homogeneous a =>
    rcases a with ⟨x, hx⟩
    dsimp only
    rename_i i
    cases i with
    | negSucc k =>
      rw [HochschildCohomology.eq_zero_of_mem_grading_negSucc k hx, map_zero]
      exact Subalgebra.zero_mem _
    | ofNat n =>
      have hfx' := exists_mkDeg_xuSnashall n hx
      rcases hfx' with ⟨f, hf, hfx⟩
      rw [← hfx, cohomologyToMvPolyAlgHom_mkDeg]
      exact cochainToPoly_mem_targetCharTwo_of_cocycle hf

/-- Graded `K`-algebra homomorphism from `HochschildCohomology K (XuSnashallAlgebra K)` to
`XuSnashallTargetCharTwo K`, valid over any `[CommRing K] [IsCancelMulZero K]`. -/
noncomputable def cohomologyToTargetCharTwo (K : Type*) [CommRing K] [IsCancelMulZero K] :
    hochschildCohomologyGrading K (XuSnashallAlgebra K) →ₐᵍ[K]
      xuSnashallTargetCharTwoGrading K where
  __ := (cohomologyToMvPolyAlgHom K).codRestrict (xuSnashallTargetCharTwoSubalgebra K)
    (cohomologyToMvPolyAlgHom_mem_targetCharTwo K)
  map_mem {i x} hx := by
    cases i with
    | negSucc k =>
      rw [HochschildCohomology.eq_zero_of_mem_grading_negSucc k hx, map_zero]
      exact (xuSnashallTargetCharTwoGrading K _).zero_mem
    | ofNat n =>
      have hfx' := exists_mkDeg_xuSnashall n hx
      rcases hfx' with ⟨f, hf, hfx⟩
      rw [Int.ofNat_eq_natCast, mem_xuSnashallTargetCharTwoGrading_ofNat]
      change MvPolynomial.IsHomogeneous (cohomologyToMvPolyAlgHom K x) n
      rw [← hfx, cohomologyToMvPolyAlgHom_mkDeg]
      exact isHomogeneous_cochainToPoly n f

/-- Definitional coercion of `cohomologyToTargetCharTwo K` to `MvPolynomial (Fin 2) K`. -/
theorem cohomologyToTargetCharTwo_def (K : Type*) [CommRing K] [IsCancelMulZero K]
    (x : HochschildCohomology K (XuSnashallAlgebra K)) :
    (cohomologyToTargetCharTwo K x : MvPolynomial (Fin 2) K) = cohomologyToMvPolyAlgHom K x := by
  rfl

/-- Coerced evaluation of `cohomologyToTargetCharTwo K` on `mkDeg n f hf`. -/
@[simp]
theorem coe_cohomologyToTargetCharTwo_mkDeg {K : Type*} [CommRing K] [IsCancelMulZero K]
    (n : ℕ) (f : HochschildCochain K (XuSnashallAlgebra K) n)
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) :
    (cohomologyToTargetCharTwo K (HochschildCohomology.mkDeg n f hf) :
      MvPolynomial (Fin 2) K) = cochainToPoly K n f := by
  rw [cohomologyToTargetCharTwo_def, cohomologyToMvPolyAlgHom_mkDeg]

/-- Every element in the image of `cohomologyToMvPolyAlgHom K` lies in
`xuSnashallTargetCharNeTwoSubalgebra K` when `(2 : K) ≠ 0`. -/
theorem cohomologyToMvPolyAlgHom_mem_targetCharNeTwo (K : Type*) [CommRing K] [IsCancelMulZero K]
    (h2 : (2 : K) ≠ 0) (x : HochschildCohomology K (XuSnashallAlgebra K)) :
    cohomologyToMvPolyAlgHom K x ∈ xuSnashallTargetCharNeTwoSubalgebra K := by
  induction x using DirectSum.Decomposition.inductionOn
      (hochschildCohomologyGrading K (XuSnashallAlgebra K)) with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add]
    exact Subalgebra.add_mem _ hx₁ hx₂
  | homogeneous a =>
    rcases a with ⟨x, hx⟩
    dsimp only
    rename_i i
    cases i with
    | negSucc k =>
      rw [HochschildCohomology.eq_zero_of_mem_grading_negSucc k hx, map_zero]
      exact Subalgebra.zero_mem _
    | ofNat n =>
      have hfx' := exists_mkDeg_xuSnashall n hx
      rcases hfx' with ⟨f, hf, hfx⟩
      rw [← hfx, cohomologyToMvPolyAlgHom_mkDeg]
      exact cochainToPoly_mem_targetCharNeTwo_of_cocycle h2 hf

/-- Graded `K`-algebra homomorphism from `HochschildCohomology K (XuSnashallAlgebra K)` to
`XuSnashallTargetCharNeTwo K` when `(2 : K) ≠ 0`. -/
noncomputable def cohomologyToTargetCharNeTwo (K : Type*) [CommRing K] [IsCancelMulZero K]
    (h2 : (2 : K) ≠ 0) :
    hochschildCohomologyGrading K (XuSnashallAlgebra K) →ₐᵍ[K]
      xuSnashallTargetCharNeTwoGrading K where
  __ := (cohomologyToMvPolyAlgHom K).codRestrict (xuSnashallTargetCharNeTwoSubalgebra K)
    (cohomologyToMvPolyAlgHom_mem_targetCharNeTwo K h2)
  map_mem {i x} hx := by
    cases i with
    | negSucc k =>
      rw [HochschildCohomology.eq_zero_of_mem_grading_negSucc k hx, map_zero]
      exact (xuSnashallTargetCharNeTwoGrading K _).zero_mem
    | ofNat n =>
      have hfx' := exists_mkDeg_xuSnashall n hx
      rcases hfx' with ⟨f, hf, hfx⟩
      rw [Int.ofNat_eq_natCast, mem_xuSnashallTargetCharNeTwoGrading_ofNat]
      change MvPolynomial.IsHomogeneous (cohomologyToMvPolyAlgHom K x) n
      rw [← hfx, cohomologyToMvPolyAlgHom_mkDeg]
      exact isHomogeneous_cochainToPoly n f

/-- Definitional coercion of `cohomologyToTargetCharNeTwo K h2` to `MvPolynomial (Fin 2) K`. -/
theorem cohomologyToTargetCharNeTwo_def (K : Type*) [CommRing K] [IsCancelMulZero K]
    (h2 : (2 : K) ≠ 0) (x : HochschildCohomology K (XuSnashallAlgebra K)) :
    (cohomologyToTargetCharNeTwo K h2 x : MvPolynomial (Fin 2) K) =
      cohomologyToMvPolyAlgHom K x := by
  rfl

/-- Coerced evaluation of `cohomologyToTargetCharNeTwo K h2` on `mkDeg n f hf`. -/
@[simp]
theorem coe_cohomologyToTargetCharNeTwo_mkDeg {K : Type*} [CommRing K] [IsCancelMulZero K]
    (h2 : (2 : K) ≠ 0) (n : ℕ) (f : HochschildCochain K (XuSnashallAlgebra K) n)
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) :
    (cohomologyToTargetCharNeTwo K h2 (HochschildCohomology.mkDeg n f hf) :
      MvPolynomial (Fin 2) K) = cochainToPoly K n f := by
  rw [cohomologyToTargetCharNeTwo_def, cohomologyToMvPolyAlgHom_mkDeg]

end GradedHomomorphisms

/-! ### 3. Degree-`0` kernel nilpotence, monomial spans, and homogeneous kernels -/

section KernelAndSpan

/-- Over any commutative ring `K`, a degree-`0` cocycle `f` with `shuffleCoeff 0 0 f = 0`
represents a nilpotent cohomology class (in fact, of cube zero). -/
theorem isNilpotent_mkDeg_zero_of_shuffleCoeff_zero {K : Type*} [CommRing K]
    {f : HochschildCochain K (XuSnashallAlgebra K) 0}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) 0 f = 0)
    (h0 : shuffleCoeff 0 0 f = 0) :
    IsNilpotent (HochschildCohomology.mkDeg 0 f hf) := by
  have hf_eq : f = HochschildCochain.constOfIsEmpty K (XuSnashallAlgebra K) (f 0) := by
    conv_lhs =>
      rw [← (HochschildCochain.constOfIsEmpty K (XuSnashallAlgebra K)).apply_symm_apply f]
    rw [HochschildCochain.constOfIsEmpty_symm_apply]
  have hcenter : f 0 ∈ Subalgebra.center K (XuSnashallAlgebra K) := by
    rw [← hochschildCoboundaryDeg_constOfIsEmpty_eq_zero_iff (R := K), ← hf_eq]
    exact hf
  have hproj : vertexOneProj K (f 0) = 0 := by
    have hself := shuffleCoeff_self_zero f
    have ha : (fun _ : Fin 0 ↦ (XuSnashallAlgebra.a : XuSnashallAlgebra K)) = 0 :=
      Subsingleton.elim _ _
    rw [ha, h0] at hself
    exact hself.symm
  have hrad0 : f 0 ∈ xuSnashallRad K :=
    mem_xuSnashallRad_of_mem_center_of_vertexOneProj_eq_zero hcenter hproj
  refine isNilpotent_mkDeg_of_mem_xuSnashallRad hf fun a ↦ ?_
  have ha : a = 0 := Subsingleton.elim a 0
  simpa [ha] using hrad0

private theorem eq_algebraMap_add_sum_erase_monomial {K : Type*} [CommSemiring K]
    (P : MvPolynomial (Fin 2) K) :
    algebraMap K (MvPolynomial (Fin 2) K) (P.coeff 0) +
      ∑ m ∈ P.support.erase 0, MvPolynomial.monomial m (P.coeff m) = P := by
  rw [MvPolynomial.algebraMap_eq, ← MvPolynomial.monomial_zero']
  by_cases h0 : (0 : Fin 2 →₀ ℕ) ∈ P.support
  · rw [Finset.add_sum_erase P.support (fun m ↦ MvPolynomial.monomial m (P.coeff m)) h0,
      MvPolynomial.support_sum_monomial_coeff P]
  · rw [MvPolynomial.notMem_support_iff.mp h0, MvPolynomial.monomial_zero', map_zero, zero_add,
      Finset.erase_eq_of_notMem h0, MvPolynomial.support_sum_monomial_coeff P]

/-- Every element of `XuSnashallTargetCharTwo K` decomposes as a scalar plus a `K`-linear
combination of `targetCharTwoMonomial K p q hq` (`q ≥ 1`). -/
theorem eq_algebraMap_add_sum_targetCharTwoMonomial {K : Type*} [CommSemiring K]
    (y : XuSnashallTargetCharTwo K) :
    y = algebraMap K (XuSnashallTargetCharTwo K) (y.1.coeff 0) +
      ∑ m ∈ (y.1.support.erase 0).attach,
        y.1.coeff m.1 •
          targetCharTwoMonomial K (m.1 0) (m.1 1)
            ((mem_xuSnashallTargetCharTwoSubalgebra_iff_support.mp y.2 m.1
              (Finset.mem_erase.mp m.2).2).resolve_left (Finset.mem_erase.mp m.2).1) := by
  apply Subtype.ext
  rw [Subalgebra.coe_add, Subalgebra.coe_algebraMap,
    subalgebra_coe_sum (xuSnashallTargetCharTwoSubalgebra K)]
  have hfun :
      ∀ m ∈ (y.1.support.erase 0).attach,
        ((y.1.coeff m.1 •
          targetCharTwoMonomial K (m.1 0) (m.1 1)
            ((mem_xuSnashallTargetCharTwoSubalgebra_iff_support.mp y.2 m.1
              (Finset.mem_erase.mp m.2).2).resolve_left
                (Finset.mem_erase.mp m.2).1) : XuSnashallTargetCharTwo K) :
          MvPolynomial (Fin 2) K) =
          MvPolynomial.monomial m.1 (y.1.coeff m.1) := by
    intro m _
    rw [SetLike.val_smul, coe_targetCharTwoMonomial, polyX_def, polyY_def,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one, ← fin2_eq_single_add_single m.1]
  rw [Finset.sum_congr rfl hfun,
    Finset.sum_attach (y.1.support.erase 0) (fun m ↦ MvPolynomial.monomial m (y.1.coeff m)),
    eq_algebraMap_add_sum_erase_monomial]

/-- `XuSnashallTargetCharTwo K` is spanned as a `K`-module by `{1}` together with all
`targetCharTwoMonomial K p q hq`. -/
theorem span_targetCharTwoMonomial_eq_top (K : Type*) [CommSemiring K] :
    Submodule.span K
      (insert (1 : XuSnashallTargetCharTwo K)
        {z | ∃ (p q : ℕ) (hq : 1 ≤ q), z = targetCharTwoMonomial K p q hq}) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rw [eq_algebraMap_add_sum_targetCharTwoMonomial y]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ ?_)
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  · exact Submodule.subset_span
      (Set.mem_insert_of_mem _ ⟨m.1 0, m.1 1, _, rfl⟩)

/-- Every element of `XuSnashallTargetCharNeTwo K` decomposes as a scalar plus a `K`-linear
combination of `targetCharNeTwoMonomial K i j hj` (`j ≥ 1`). -/
theorem eq_algebraMap_add_sum_targetCharNeTwoMonomial {K : Type*} [CommSemiring K]
    (y : XuSnashallTargetCharNeTwo K) :
    y = algebraMap K (XuSnashallTargetCharNeTwo K) (y.1.coeff 0) +
      ∑ m ∈ (y.1.support.erase 0).attach,
        y.1.coeff m.1 •
          targetCharNeTwoMonomial K (m.1 0 / 2) (m.1 1 / 2)
            (by
              have hm := Finset.mem_erase.mp m.2
              have hsup := (mem_xuSnashallTargetCharNeTwoSubalgebra_iff_support.mp y.2 m.1
                hm.2).resolve_left hm.1
              omega) := by
  apply Subtype.ext
  rw [Subalgebra.coe_add, Subalgebra.coe_algebraMap,
    subalgebra_coe_sum (xuSnashallTargetCharNeTwoSubalgebra K)]
  have hfun :
      ∀ m ∈ (y.1.support.erase 0).attach,
        ((y.1.coeff m.1 •
          targetCharNeTwoMonomial K (m.1 0 / 2) (m.1 1 / 2)
            (by
              have hm := Finset.mem_erase.mp m.2
              have hsup := (mem_xuSnashallTargetCharNeTwoSubalgebra_iff_support.mp y.2 m.1
                hm.2).resolve_left hm.1
              omega) : XuSnashallTargetCharNeTwo K) :
          MvPolynomial (Fin 2) K) =
          MvPolynomial.monomial m.1 (y.1.coeff m.1) := by
    intro m _
    have hm := Finset.mem_erase.mp m.2
    obtain ⟨he0, he1, _⟩ := (mem_xuSnashallTargetCharNeTwoSubalgebra_iff_support.mp y.2 m.1
      hm.2).resolve_left hm.1
    obtain ⟨a, ha⟩ := he0
    obtain ⟨b, hb⟩ := he1
    have h0 : 2 * (m.1 0 / 2) = m.1 0 := by omega
    have h1 : 2 * (m.1 1 / 2) = m.1 1 := by omega
    rw [SetLike.val_smul, coe_targetCharNeTwoMonomial, polyX_def, polyY_def,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, h0, h1, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one, ← fin2_eq_single_add_single m.1]
  rw [Finset.sum_congr rfl hfun,
    Finset.sum_attach (y.1.support.erase 0) (fun m ↦ MvPolynomial.monomial m (y.1.coeff m)),
    eq_algebraMap_add_sum_erase_monomial]

/-- `XuSnashallTargetCharNeTwo K` is spanned as a `K`-module by `{1}` together with all
`targetCharNeTwoMonomial K i j hj`. -/
theorem span_targetCharNeTwoMonomial_eq_top (K : Type*) [CommSemiring K] :
    Submodule.span K
      (insert (1 : XuSnashallTargetCharNeTwo K)
        {z | ∃ (i j : ℕ) (hj : 1 ≤ j), z = targetCharNeTwoMonomial K i j hj}) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rw [eq_algebraMap_add_sum_targetCharNeTwoMonomial y]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ ?_)
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  · exact Submodule.subset_span
      (Set.mem_insert_of_mem _ ⟨m.1 0 / 2, m.1 1 / 2, _, rfl⟩)

private theorem cochainToPoly_eq_monomial_of_shuffleCoeff {K : Type*} [CommRing K]
    {p q : ℕ} {f : HochschildCochain K (XuSnashallAlgebra K) (p + q)}
    (hcoeff : ∀ p' q', p' + q' = p + q →
      shuffleCoeff p' q' f = if p' = p ∧ q' = q then 1 else 0) :
    cochainToPoly K (p + q) f = polyX K ^ p * polyY K ^ q := by
  rw [polyX_def, polyY_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]
  ext m
  rw [coeff_cochainToPoly, MvPolynomial.coeff_monomial]
  split_ifs with hm hsing hsing'
  · rw [hcoeff (m 0) (m 1) hm]
    have hpq := (single_add_single_eq_iff p q m).1 hsing
    split_ifs with heq
    · rfl
    · exact absurd ⟨hpq.1.symm, hpq.2.symm⟩ heq
  · rw [hcoeff (m 0) (m 1) hm]
    split_ifs with heq
    · exact absurd ((single_add_single_eq_iff p q m).2 ⟨heq.1.symm, heq.2.symm⟩) hsing
    · rfl
  · exfalso
    have hpq := (single_add_single_eq_iff p q m).1 hsing'
    exact hm (by rw [← hpq.1, ← hpq.2])
  · rfl

/-- Criterion for `cohomologyToTargetCharTwo K` to send a `(p + q)`-cocycle to the basis
monomial `x^p y^q`. -/
theorem cohomologyToTargetCharTwo_mkDeg_eq_monomial {K : Type*} [CommRing K] [IsCancelMulZero K]
    {p q : ℕ} (hq : 1 ≤ q) {f : HochschildCochain K (XuSnashallAlgebra K) (p + q)}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) (p + q) f = 0)
    (hcoeff : ∀ p' q', p' + q' = p + q →
      shuffleCoeff p' q' f = if p' = p ∧ q' = q then 1 else 0) :
    cohomologyToTargetCharTwo K (HochschildCohomology.mkDeg (p + q) f hf) =
      targetCharTwoMonomial K p q hq :=
  Subtype.ext <| by
    rw [coe_cohomologyToTargetCharTwo_mkDeg, coe_targetCharTwoMonomial]
    exact cochainToPoly_eq_monomial_of_shuffleCoeff hcoeff

/-- Criterion for `cohomologyToTargetCharNeTwo K h2` to send a `(2 * i + 2 * j)`-cocycle to the
basis monomial `x^(2i) y^(2j)`. -/
theorem cohomologyToTargetCharNeTwo_mkDeg_eq_monomial {K : Type*} [CommRing K]
    [IsCancelMulZero K] (h2 : (2 : K) ≠ 0) {i j : ℕ} (hj : 1 ≤ j)
    {f : HochschildCochain K (XuSnashallAlgebra K) (2 * i + 2 * j)}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) (2 * i + 2 * j) f = 0)
    (hcoeff : ∀ p' q', p' + q' = 2 * i + 2 * j →
      shuffleCoeff p' q' f = if p' = 2 * i ∧ q' = 2 * j then 1 else 0) :
    cohomologyToTargetCharNeTwo K h2 (HochschildCohomology.mkDeg (2 * i + 2 * j) f hf) =
      targetCharNeTwoMonomial K i j hj :=
  Subtype.ext <| by
    rw [coe_cohomologyToTargetCharNeTwo_mkDeg, coe_targetCharNeTwoMonomial]
    exact cochainToPoly_eq_monomial_of_shuffleCoeff hcoeff

/-- If `cohomologyToMvPolyAlgHom K` annihilates `mkDeg n f hf`, then all `(p, q)`-shuffle
coefficients of `f` with `p + q = n` vanish. -/
theorem shuffleCoeff_eq_zero_of_cohomologyToMvPoly_mkDeg_eq_zero {K : Type*} [CommRing K]
    [IsCancelMulZero K] {n : ℕ} {f : HochschildCochain K (XuSnashallAlgebra K) n}
    {hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0}
    (h0 : cohomologyToMvPolyAlgHom K (HochschildCohomology.mkDeg n f hf) = 0) :
    ∀ p q, p + q = n → shuffleCoeff p q f = 0 := by
  intro p q hpq
  rw [cohomologyToMvPolyAlgHom_mkDeg] at h0
  have hc := congrArg
    (fun P : MvPolynomial (Fin 2) K ↦ P.coeff (Finsupp.single 0 p + Finsupp.single 1 q)) h0
  rw [coeff_cochainToPoly] at hc
  simpa [hpq] using hc

private theorem mem_ker_toRingHom_iff {ι R A B : Type*} [DecidableEq ι]
    [AddMonoid ι] [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ι → Submodule R A} {ℬ : ι → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (φ : 𝒜 →ₐᵍ[R] ℬ) (x : A) :
    x ∈ RingHom.ker (φ : A →ₐ[R] B).toRingHom ↔ φ x = 0 :=
  RingHom.mem_ker

private theorem mem_ker_gradedAlgHom_subalgebra_iff {ι R A B : Type*} [DecidableEq ι]
    [AddMonoid ι] [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {S : Subalgebra R B} {𝒜 : ι → Submodule R A} {ℬ : ι → Submodule R S}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (φ : 𝒜 →ₐᵍ[R] ℬ) (ψ : A →ₐ[R] B)
    (hψ : ∀ y, (φ y : B) = ψ y) (x : A) :
    x ∈ RingHom.ker (φ : A →ₐ[R] S).toRingHom ↔ ψ x = 0 := by
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, GradedAlgHom.coe_toAlgHom,
    Subtype.ext_iff, ZeroMemClass.coe_zero, hψ]

/-- Membership in `RingHom.ker (cohomologyToTargetCharTwo K).toRingHom` is equivalent to
vanishing under `cohomologyToMvPolyAlgHom K`. -/
theorem mem_ker_cohomologyToTargetCharTwo_iff {K : Type*} [CommRing K] [IsCancelMulZero K]
    {x : HochschildCohomology K (XuSnashallAlgebra K)} :
    x ∈ RingHom.ker (cohomologyToTargetCharTwo K).toRingHom ↔
      cohomologyToMvPolyAlgHom K x = 0 :=
  mem_ker_gradedAlgHom_subalgebra_iff (cohomologyToTargetCharTwo K)
    (cohomologyToMvPolyAlgHom K) (cohomologyToTargetCharTwo_def K) x

/-- Membership in `RingHom.ker (cohomologyToTargetCharNeTwo K h2).toRingHom` is equivalent to
vanishing under `cohomologyToMvPolyAlgHom K`. -/
theorem mem_ker_cohomologyToTargetCharNeTwo_iff {K : Type*} [CommRing K] [IsCancelMulZero K]
    (h2 : (2 : K) ≠ 0) {x : HochschildCohomology K (XuSnashallAlgebra K)} :
    x ∈ RingHom.ker (cohomologyToTargetCharNeTwo K h2).toRingHom ↔
      cohomologyToMvPolyAlgHom K x = 0 :=
  mem_ker_gradedAlgHom_subalgebra_iff (cohomologyToTargetCharNeTwo K h2)
    (cohomologyToMvPolyAlgHom K) (cohomologyToTargetCharNeTwo_def K h2) x

private theorem decompose_map_eq_zero_of_gradedAlgHom {ι R A B : Type*} [DecidableEq ι]
    [AddMonoid ι] [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    {𝒜 : ι → Submodule R A} {ℬ : ι → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (φ : 𝒜 →ₐᵍ[R] ℬ) {x : A} (hx : φ x = 0) (i : ι) :
    φ (DirectSum.decompose 𝒜 x i : A) = 0 := by
  classical
  have hsum :
      ∑ j ∈ (DirectSum.decompose 𝒜 x).support,
        DirectSum.of (fun k : ι ↦ ↥(ℬ k)) j
          ⟨φ (DirectSum.decompose 𝒜 x j : A),
            φ.map_mem (DirectSum.decompose 𝒜 x j).2⟩ = 0 := by
    have hdec :
        DirectSum.decompose ℬ (φ x) =
          ∑ j ∈ (DirectSum.decompose 𝒜 x).support,
            DirectSum.of (fun k : ι ↦ ↥(ℬ k)) j
              ⟨φ (DirectSum.decompose 𝒜 x j : A),
                φ.map_mem (DirectSum.decompose 𝒜 x j).2⟩ := by
      conv_lhs =>
        rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum, DirectSum.decompose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact DirectSum.decompose_of_mem ℬ (φ.map_mem (DirectSum.decompose 𝒜 x j).2)
    rw [← hdec, hx, DirectSum.decompose_zero]
  by_cases hi : i ∈ (DirectSum.decompose 𝒜 x).support
  · have hcoord := congrArg (fun d : ⨁ k, ℬ k ↦ (d i : B)) hsum
    rw [DirectSum.sum_apply, Submodule.coe_sum, Finset.sum_eq_single i] at hcoord
    · simpa [DirectSum.of_eq_same] using hcoord
    · intro j _ hji
      rw [DirectSum.coe_of_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hji),
        ZeroMemClass.coe_zero]
    · intro hni; exact absurd hi hni
  · have h0 : (DirectSum.decompose 𝒜 x i : A) = 0 := by
      rw [DFinsupp.notMem_support_iff.mp hi, ZeroMemClass.coe_zero]
    rw [h0, map_zero]

private theorem isHomogeneous_ker_of_gradedAlgHom {ι R A B : Type*} [DecidableEq ι]
    [AddMonoid ι] [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ι → Submodule R A} {ℬ : ι → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (φ : 𝒜 →ₐᵍ[R] ℬ) :
    (RingHom.ker (φ : A →ₐ[R] B).toRingHom).IsHomogeneous 𝒜 := by
  intro i x hx
  rw [mem_ker_toRingHom_iff] at hx ⊢
  exact decompose_map_eq_zero_of_gradedAlgHom φ hx i

/-- The kernel of `cohomologyToTargetCharTwo K` is a homogeneous ideal with respect to
`hochschildCohomologyGrading`. -/
theorem isHomogeneous_ker_cohomologyToTargetCharTwo (K : Type*) [CommRing K]
    [IsCancelMulZero K] :
    (RingHom.ker (cohomologyToTargetCharTwo K).toRingHom).IsHomogeneous
      (hochschildCohomologyGrading K (XuSnashallAlgebra K)) :=
  isHomogeneous_ker_of_gradedAlgHom (cohomologyToTargetCharTwo K)

/-- Homogeneous decomposition of `RingHom.ker (cohomologyToTargetCharTwo K).toRingHom`. -/
theorem decompose_mem_ker_cohomologyToTargetCharTwo {K : Type*} [CommRing K] [IsCancelMulZero K]
    {x : HochschildCohomology K (XuSnashallAlgebra K)}
    (hx : x ∈ RingHom.ker (cohomologyToTargetCharTwo K).toRingHom) (i : ℤ) :
    (DirectSum.decompose (hochschildCohomologyGrading K (XuSnashallAlgebra K)) x i :
      HochschildCohomology K (XuSnashallAlgebra K)) ∈
        RingHom.ker (cohomologyToTargetCharTwo K).toRingHom :=
  isHomogeneous_ker_cohomologyToTargetCharTwo K i hx

/-- The kernel of `cohomologyToTargetCharNeTwo K h2` is a homogeneous ideal with respect to
`hochschildCohomologyGrading`. -/
theorem isHomogeneous_ker_cohomologyToTargetCharNeTwo (K : Type*) [CommRing K]
    [IsCancelMulZero K] (h2 : (2 : K) ≠ 0) :
    (RingHom.ker (cohomologyToTargetCharNeTwo K h2).toRingHom).IsHomogeneous
      (hochschildCohomologyGrading K (XuSnashallAlgebra K)) :=
  isHomogeneous_ker_of_gradedAlgHom (cohomologyToTargetCharNeTwo K h2)

/-- Homogeneous decomposition of `RingHom.ker (cohomologyToTargetCharNeTwo K h2).toRingHom`. -/
theorem decompose_mem_ker_cohomologyToTargetCharNeTwo {K : Type*} [CommRing K]
    [IsCancelMulZero K] (h2 : (2 : K) ≠ 0)
    {x : HochschildCohomology K (XuSnashallAlgebra K)}
    (hx : x ∈ RingHom.ker (cohomologyToTargetCharNeTwo K h2).toRingHom) (i : ℤ) :
    (DirectSum.decompose (hochschildCohomologyGrading K (XuSnashallAlgebra K)) x i :
      HochschildCohomology K (XuSnashallAlgebra K)) ∈
        RingHom.ker (cohomologyToTargetCharNeTwo K h2).toRingHom :=
  isHomogeneous_ker_cohomologyToTargetCharNeTwo K h2 i hx

/-- Any degree-`0` cohomology class annihilated by `cohomologyToMvPolyAlgHom K` lies in
`homogeneousNilpotentIdeal`. -/
theorem mem_homogeneousNilpotentIdeal_of_mkDeg_zero_of_cohomologyToMvPoly_eq_zero
    {K : Type*} [CommRing K] [IsCancelMulZero K]
    {f : HochschildCochain K (XuSnashallAlgebra K) 0}
    {hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) 0 f = 0}
    (h0 : cohomologyToMvPolyAlgHom K (HochschildCohomology.mkDeg 0 f hf) = 0) :
    HochschildCohomology.mkDeg 0 f hf ∈
      GradedAlgebra.homogeneousNilpotentIdeal
        (hochschildCohomologyGrading K (XuSnashallAlgebra K)) :=
  GradedAlgebra.mem_homogeneousNilpotentIdeal_of_mem
    (HochschildCohomology.mkDeg_mem_grading 0 f hf)
    (isNilpotent_mkDeg_zero_of_shuffleCoeff_zero hf
      (shuffleCoeff_eq_zero_of_cohomologyToMvPoly_mkDeg_eq_zero h0 0 0 rfl))

end KernelAndSpan

end Papers.arxiv_2608_17706
