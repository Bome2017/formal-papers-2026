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

public import PaperLib.RingTheory.HochschildCohomology.Gerstenhaber
public import PaperLib.RingTheory.HochschildCohomology.SnashallSolberg
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2608_17706.KoszulComparison

import PaperLib.RingTheory.HochschildCohomology.TrivialExtensionSection
import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Main Theorems for `arXiv:2608.17706`: Symmetric Counterexample to Snashall--Solberg

This module collects the complete faithful formalization of Kai Wang and Guodong Zhou's
*"A Symmetric Counterexample to the Snashall--Solberg Conjecture"* (`arXiv:2608.17706`),
assembling:

* **Quiver relations and 14-dimensional trivial extension** (`xuSnashallAlgebra_relations`,
  `finrank_trivialExtension_xuSnashall`);
* **Theorem A (`thm:xu-snashall`) & non-Noetherianness** (`thm_xu_snashall_charTwo`,
  `thm_xu_snashall_charNeTwo`, `thm_xu_snashall`, `thm_xu_snashall_nonNoetherian`);
* **Section 2 Hochschild machinery and trivial-extension comparison** (`defn_hochschildComplex`,
  `defn_cupProduct`, `prop_hochschildComplex_dga`, `prop_cochain_projection`,
  `rem_gerstenhaber_nonpreservation`, `thm_trivialExtension_symmetric`,
  `thm_surjection_hochschild_cohomology`);
* **Theorem B (`Theorem: selfinjective counterexample`)**
  (`not_isNoetherianRing_trivialExtension_xuSnashall_modNil`,
  `theorem_selfinjective_counterexample`);
* **Concrete nontrivial witnesses** (`zmod2_charTwo_xuSnashall_witness` in characteristic `2` and
  `rat_charNeTwo_xuSnashall_witness` in characteristic `0`).

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Formalizes all numbered and named mathematical items in
`Counterexample.tex` (`arXiv:2608.17706`):
* Quiver & relations (`lines 78--85`),
* `thm:xu-snashall` (`lines 86--100`) and non-Noetherian remark (`line 102`),
* `Theorem: selfinjective counterexample` (`lines 106--114`),
* `Definition` of Hochschild complex (`lines 124--140`) and cup product (`lines 142--149`),
* `Proposition` [Ger63] DG-algebra / graded algebra (`lines 151--153`),
* `prop:cochain-projection` [AGST16, Thm. 2.3] (`lines 168--180`),
* `rem:gerstenhaber` [AGST16, Ex. 2.5] (`lines 184--186`),
* Trivial extension symmetric Frobenius pairing (`lines 190--208`),
* `Theorem: surjection of Hochschild cohomology` [AGST16, Thm. A] (`lines 212--218`),
* Proof of main theorem (`lines 222--232`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open RingTheory
open scoped DirectSum GradedAlgebra

/-! ### 1. Quiver relations and 14-dimensional trivial extension -/

section DimensionAndRelations

/-- The Xu--Snashall algebra `A = KQ / (a^2, b^2, ab - ba, ac)` satisfies the defining quiver
relations and orthogonal idempotent decomposition `e₁ + e₂ = 1`. -/
theorem xuSnashallAlgebra_relations (K : Type*) [CommRing K] :
    (XuSnashallAlgebra.e₁ : XuSnashallAlgebra K) + XuSnashallAlgebra.e₂ = 1 ∧
      (XuSnashallAlgebra.a : XuSnashallAlgebra K) ^ 2 = 0 ∧
      (XuSnashallAlgebra.b : XuSnashallAlgebra K) ^ 2 = 0 ∧
      (XuSnashallAlgebra.a : XuSnashallAlgebra K) * XuSnashallAlgebra.b =
        XuSnashallAlgebra.b * XuSnashallAlgebra.a ∧
      (XuSnashallAlgebra.a : XuSnashallAlgebra K) * XuSnashallAlgebra.c = 0 :=
  ⟨XuSnashallAlgebra.e₁_add_e₂, XuSnashallAlgebra.a_pow_two, XuSnashallAlgebra.b_pow_two,
    by rw [XuSnashallAlgebra.a_mul_b, XuSnashallAlgebra.b_mul_a], XuSnashallAlgebra.a_mul_c⟩

private def trivialExtensionEquivProdDual (K Λ : Type*) [CommRing K] [Ring Λ] [Algebra K Λ] :
    TrivialExtension K Λ ≃ₗ[K] Λ × Module.Dual K Λ where
  toFun x := (x.fst, TrivialExtensionDual.linearEquivDual K Λ x.snd)
  invFun p := TrivSqZeroExt.inl p.1 +
    TrivSqZeroExt.inr ((TrivialExtensionDual.linearEquivDual K Λ).symm p.2)
  left_inv x := by
    change TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd = x
    exact TrivSqZeroExt.inl_fst_add_inr_snd_eq x
  right_inv p := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- Over any field `K`, the trivial extension `T(A)` of the 7-dimensional Xu--Snashall algebra
`A` has `K`-dimension `14`. -/
theorem finrank_trivialExtension_xuSnashall (K : Type*) [Field K] :
    Module.finrank K (TrivialExtension K (XuSnashallAlgebra K)) = 14 := by
  rw [(trivialExtensionEquivProdDual K (XuSnashallAlgebra K)).finrank_eq, Module.finrank_prod,
    Subspace.dual_finrank_eq, finrank_xuSnashallAlgebra]

end DimensionAndRelations

/-! ### 2. Theorem A (`thm:xu-snashall`) and non-Noetherianness -/

section TheoremA

/-- Over any nontrivial commutative ring `K`, `(2 : K) = 0` holds if and only if `ringChar K = 2`.
-/
theorem two_eq_zero_iff_ringChar_eq_two {K : Type*} [CommRing K] [Nontrivial K] :
    (2 : K) = 0 ↔ ringChar K = 2 := by
  constructor
  · intro h2
    have hdvd : ringChar K ∣ 2 := ringChar.dvd (by simpa using h2)
    have hpos : 0 < ringChar K := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hle : ringChar K ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : ringChar K ≠ 1 := by
      intro h1
      have hone : ((1 : ℕ) : K) = 0 := (ringChar.spec (R := K) 1).2 (by rw [h1])
      simp at hone
    omega
  · intro hchar
    have h2' : ((2 : ℕ) : K) = 0 := (ringChar.spec (R := K) 2).2 (by rw [hchar])
    simpa using h2'

private theorem targetCharTwoMonomial_ne_zero {K : Type*} [CommSemiring K] [Nontrivial K]
    (p q : ℕ) (hq : 1 ≤ q) : targetCharTwoMonomial K p q hq ≠ 0 := by
  intro h0
  have hc := congrArg (fun z : XuSnashallTargetCharTwo K ↦
    (z : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 p + Finsupp.single 1 q)) h0
  rw [coe_targetCharTwoMonomial, polyX_def, polyY_def, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero] at hc
  exact one_ne_zero hc

private theorem targetCharNeTwoMonomial_ne_zero {K : Type*} [CommSemiring K] [Nontrivial K]
    (i j : ℕ) (hj : 1 ≤ j) : targetCharNeTwoMonomial K i j hj ≠ 0 := by
  intro h0
  have hc := congrArg (fun z : XuSnashallTargetCharNeTwo K ↦
    (z : MvPolynomial (Fin 2) K).coeff
      (Finsupp.single 0 (2 * i) + Finsupp.single 1 (2 * j))) h0
  rw [coe_targetCharNeTwoMonomial, polyX_def, polyY_def, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero] at hc
  exact one_ne_zero hc

private theorem exists_cocycle_preimage_of_gradedEquiv
    {K Λ B : Type*} [CommRing K] [Ring Λ] [Ring B] [Algebra K Λ] [Algebra K B]
    {ℬ : ℤ → Submodule K B} [GradedAlgebra ℬ]
    (e : GradedAlgebra.modHomogeneousNilpotentGrading
      (hochschildCohomologyGrading K Λ) ≃ₐᵍ[K] ℬ)
    (n : ℕ) {y : B} (hy : y ∈ ℬ (n : ℤ)) :
    ∃ (f : HochschildCochain K Λ n) (hf : hochschildCoboundaryDeg K Λ n f = 0),
      e (GradedAlgebra.quotientMkModNil (hochschildCohomologyGrading K Λ)
        (HochschildCohomology.mkDeg n f hf)) = y := by
  have hy' : (GradedAlgEquiv.symm e) y ∈
      GradedAlgebra.modHomogeneousNilpotentGrading (hochschildCohomologyGrading K Λ) (n : ℤ) :=
    (GradedAlgEquiv.symm e).map_mem hy
  obtain ⟨z, hz, hzq⟩ := GradedAlgebra.mem_modHomogeneousNilpotentGrading_iff.mp hy'
  obtain ⟨f, hf, rfl⟩ := HochschildCohomology.exists_mkDeg_of_mem_grading n hz
  refine ⟨f, hf, ?_⟩
  rw [GradedAlgebra.quotientMkModNil_apply, hzq]
  exact GradedAlgEquiv.apply_symm_apply e y

/-- **Theorem A (`thm:xu-snashall`, characteristic `2` case)**: if `ringChar K = 2`, then
`HH^*(A) / 𝒩 ≃ₐᵍ[K] K ⊕ K[x, y] y` as graded `K`-algebras, with `y` nonzero in cohomological
degree `1` and `x y` nonzero in cohomological degree `2`, and the target algebra is neither of
finite type over `K` nor Noetherian. -/
theorem thm_xu_snashall_charTwo (K : Type*) [Field K] (hchar : ringChar K = 2) :
    Nonempty
        (GradedAlgebra.modHomogeneousNilpotentGrading
          (hochschildCohomologyGrading K (XuSnashallAlgebra K)) ≃ₐᵍ[K]
          xuSnashallTargetCharTwoGrading K) ∧
      (targetCharTwoY K ∈ xuSnashallTargetCharTwoGrading K 1 ∧ targetCharTwoY K ≠ 0) ∧
      (targetCharTwoXY K ∈ xuSnashallTargetCharTwoGrading K 2 ∧ targetCharTwoXY K ≠ 0) ∧
      (∃ (f₁ : HochschildCochain K (XuSnashallAlgebra K) 1)
          (hf₁ : hochschildCoboundaryDeg K (XuSnashallAlgebra K) 1 f₁ = 0),
        xuSnashallCohomologyModNilEquivCharTwo K
            (two_eq_zero_iff_ringChar_eq_two.mpr hchar)
            (GradedAlgebra.quotientMkModNil _ (HochschildCohomology.mkDeg 1 f₁ hf₁)) =
          targetCharTwoY K) ∧
      (∃ (f₂ : HochschildCochain K (XuSnashallAlgebra K) 2)
          (hf₂ : hochschildCoboundaryDeg K (XuSnashallAlgebra K) 2 f₂ = 0),
        xuSnashallCohomologyModNilEquivCharTwo K
            (two_eq_zero_iff_ringChar_eq_two.mpr hchar)
            (GradedAlgebra.quotientMkModNil _ (HochschildCohomology.mkDeg 2 f₂ hf₂)) =
          targetCharTwoXY K) ∧
      ¬ Algebra.FiniteType K (XuSnashallTargetCharTwo K) ∧
      ¬ IsNoetherianRing (XuSnashallTargetCharTwo K) := by
  have h2 : (2 : K) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr hchar
  let e := xuSnashallCohomologyModNilEquivCharTwo K h2
  refine ⟨⟨e⟩, ⟨targetCharTwoY_mem_grading_one K, by
      rw [targetCharTwoY_def]; exact targetCharTwoMonomial_ne_zero 0 1 le_rfl⟩,
    ⟨targetCharTwoXY_mem_grading_two K, by
      rw [targetCharTwoXY_def]; exact targetCharTwoMonomial_ne_zero 1 1 le_rfl⟩,
    exists_cocycle_preimage_of_gradedEquiv e 1 (targetCharTwoY_mem_grading_one K),
    exists_cocycle_preimage_of_gradedEquiv e 2 (targetCharTwoXY_mem_grading_two K),
    not_finiteType_xuSnashallTargetCharTwo K, not_isNoetherianRing_xuSnashallTargetCharTwo K⟩

/-- **Theorem A (`thm:xu-snashall`, characteristic `≠ 2` case)**: if `ringChar K ≠ 2`, then
`HH^*(A) / 𝒩 ≃ₐᵍ[K] K ⊕ K[x^2, y^2] y^2` as graded `K`-algebras, with `y^2` nonzero in
cohomological degree `2` and `x^2 y^2` nonzero in cohomological degree `4`, and the target algebra
is neither of finite type over `K` nor Noetherian. -/
theorem thm_xu_snashall_charNeTwo (K : Type*) [Field K] (hchar : ringChar K ≠ 2) :
    Nonempty
        (GradedAlgebra.modHomogeneousNilpotentGrading
          (hochschildCohomologyGrading K (XuSnashallAlgebra K)) ≃ₐᵍ[K]
          xuSnashallTargetCharNeTwoGrading K) ∧
      (targetCharNeTwoYSq K ∈ xuSnashallTargetCharNeTwoGrading K 2 ∧
        targetCharNeTwoYSq K ≠ 0) ∧
      (targetCharNeTwoXSqYSq K ∈ xuSnashallTargetCharNeTwoGrading K 4 ∧
        targetCharNeTwoXSqYSq K ≠ 0) ∧
      (∃ (f₂ : HochschildCochain K (XuSnashallAlgebra K) 2)
          (hf₂ : hochschildCoboundaryDeg K (XuSnashallAlgebra K) 2 f₂ = 0),
        xuSnashallCohomologyModNilEquivCharNeTwo K
            (fun h ↦ hchar (two_eq_zero_iff_ringChar_eq_two.mp h))
            (GradedAlgebra.quotientMkModNil _ (HochschildCohomology.mkDeg 2 f₂ hf₂)) =
          targetCharNeTwoYSq K) ∧
      (∃ (f₄ : HochschildCochain K (XuSnashallAlgebra K) 4)
          (hf₄ : hochschildCoboundaryDeg K (XuSnashallAlgebra K) 4 f₄ = 0),
        xuSnashallCohomologyModNilEquivCharNeTwo K
            (fun h ↦ hchar (two_eq_zero_iff_ringChar_eq_two.mp h))
            (GradedAlgebra.quotientMkModNil _ (HochschildCohomology.mkDeg 4 f₄ hf₄)) =
          targetCharNeTwoXSqYSq K) ∧
      ¬ Algebra.FiniteType K (XuSnashallTargetCharNeTwo K) ∧
      ¬ IsNoetherianRing (XuSnashallTargetCharNeTwo K) := by
  have h2 : (2 : K) ≠ 0 := fun h ↦ hchar (two_eq_zero_iff_ringChar_eq_two.mp h)
  let e := xuSnashallCohomologyModNilEquivCharNeTwo K h2
  refine ⟨⟨e⟩, ⟨targetCharNeTwoYSq_mem_grading_two K, by
      rw [targetCharNeTwoYSq_def]; exact targetCharNeTwoMonomial_ne_zero 0 1 le_rfl⟩,
    ⟨targetCharNeTwoXSqYSq_mem_grading_four K, by
      rw [targetCharNeTwoXSqYSq_def]; exact targetCharNeTwoMonomial_ne_zero 1 1 le_rfl⟩,
    exists_cocycle_preimage_of_gradedEquiv e 2 (targetCharNeTwoYSq_mem_grading_two K),
    exists_cocycle_preimage_of_gradedEquiv e 4 (targetCharNeTwoXSqYSq_mem_grading_four K),
    not_finiteType_xuSnashallTargetCharNeTwo K, not_isNoetherianRing_xuSnashallTargetCharNeTwo K⟩

/-- **Theorem A (`thm:xu-snashall`)**: over any field `K`, `HH^*(XuSnashallAlgebra K) / 𝒩` is
graded `K`-algebra isomorphic to `K ⊕ K[x, y] y` when `char K = 2` (with `deg y = 1`, `deg xy = 2`)
and to `K ⊕ K[x^2, y^2] y^2` when `char K ≠ 2` (with `deg y^2 = 2`, `deg x^2 y^2 = 4`), and is
neither finitely generated over `K` nor Noetherian. -/
theorem thm_xu_snashall (K : Type*) [Field K] :
    (ringChar K = 2 →
      Nonempty
        (GradedAlgebra.modHomogeneousNilpotentGrading
          (hochschildCohomologyGrading K (XuSnashallAlgebra K)) ≃ₐᵍ[K]
          xuSnashallTargetCharTwoGrading K)) ∧
      (ringChar K ≠ 2 →
        Nonempty
          (GradedAlgebra.modHomogeneousNilpotentGrading
            (hochschildCohomologyGrading K (XuSnashallAlgebra K)) ≃ₐᵍ[K]
            xuSnashallTargetCharNeTwoGrading K)) ∧
      (targetCharTwoY K ∈ xuSnashallTargetCharTwoGrading K 1 ∧
        targetCharTwoXY K ∈ xuSnashallTargetCharTwoGrading K 2) ∧
      (targetCharNeTwoYSq K ∈ xuSnashallTargetCharNeTwoGrading K 2 ∧
        targetCharNeTwoXSqYSq K ∈ xuSnashallTargetCharNeTwoGrading K 4) ∧
      ¬ Algebra.FiniteType K (GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading K (XuSnashallAlgebra K))) ∧
      ¬ IsNoetherianRing (GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading K (XuSnashallAlgebra K))) :=
  ⟨fun hc ↦ (thm_xu_snashall_charTwo K hc).1, fun hc ↦ (thm_xu_snashall_charNeTwo K hc).1,
    ⟨targetCharTwoY_mem_grading_one K, targetCharTwoXY_mem_grading_two K⟩,
    ⟨targetCharNeTwoYSq_mem_grading_two K, targetCharNeTwoXSqYSq_mem_grading_four K⟩,
    not_finiteType_xuSnashall_modNil K, not_isNoetherianRing_xuSnashall_modNil K⟩

/-- Both target algebras `K ⊕ K[x, y] y` and `K ⊕ K[x^2, y^2] y^2`, as well as
`HH^*(XuSnashallAlgebra K) / 𝒩`, fail to be Noetherian over any field `K`. -/
theorem thm_xu_snashall_nonNoetherian (K : Type*) [Field K] :
    ¬ IsNoetherianRing (XuSnashallTargetCharTwo K) ∧
      ¬ IsNoetherianRing (XuSnashallTargetCharNeTwo K) ∧
      ¬ IsNoetherianRing (GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading K (XuSnashallAlgebra K))) :=
  ⟨not_isNoetherianRing_xuSnashallTargetCharTwo K,
    not_isNoetherianRing_xuSnashallTargetCharNeTwo K, not_isNoetherianRing_xuSnashall_modNil K⟩

end TheoremA

/-! ### 3. Section 2 Hochschild machinery, retraction, Gerstenhaber, and trivial extension -/

section SectionTwo

open scoped TauCeti.DualBimodule

/-- **Definition (Hochschild cochain complex, [Hoc45])**: `HochschildCochain R Λ n` identifies with
`R`-linear maps out of the `n`-fold tensor power, `hochschildCoboundaryDeg R Λ n` satisfies the
alternating Hochschild coboundary formula, and `hochschildDifferential R Λ` squares to zero on
`HochschildComplex R Λ := ⨁ n, HochschildCochain R Λ n`. -/
theorem defn_hochschildComplex (R Λ : Type*) [CommRing R] [Ring Λ] [Algebra R Λ] :
    (∀ n : ℕ, Nonempty (HochschildCochain R Λ n ≃ₗ[R]
        (PiTensorProduct R (fun _ : Fin n ↦ Λ) →ₗ[R] Λ))) ∧
      (∀ (n : ℕ) (f : HochschildCochain R Λ n) (a : Fin (n + 1) → Λ),
        hochschildCoboundaryDeg R Λ n f a =
          (-1 : ℤ) ^ (n + 1) • (a 0 * f (Fin.tail a)) +
            (∑ j : Fin n, (-1 : ℤ) ^ (n - (j : ℕ)) •
              f (Fin.contractNth j.castSucc (· * ·) a)) +
            f (Fin.init a) * a (Fin.last n)) ∧
      (∀ (n : ℕ) (f : HochschildCochain R Λ n),
        hochschildCoboundaryDeg R Λ (n + 1) (hochschildCoboundaryDeg R Λ n f) = 0) ∧
      (∀ x : HochschildComplex R Λ,
        hochschildDifferential R Λ (hochschildDifferential R Λ x) = 0) :=
  ⟨fun n ↦ ⟨HochschildCochain.piTensorEquiv R Λ n⟩, fun _ f a ↦ hochschildCoboundaryDeg_apply f a,
    fun _ f ↦ hochschildCoboundaryDeg_hochschildCoboundaryDeg f,
    hochschildDifferential_hochschildDifferential⟩

/-- **Definition (Cup product)**: for `f ∈ C^m(Λ)` and `g ∈ C^n(Λ)`, the signed cup product
`f.cupProduct g ∈ C^{m+n}(Λ)` acts by `(f ⌣ g)(a) = (-1)^(mn) • f(a₀, …, a_{m-1}) g(a_m, …)`,
and descends to multiplication in `HochschildCohomology R Λ`. -/
theorem defn_cupProduct (R Λ : Type*) [CommRing R] [Ring Λ] [Algebra R Λ] :
    (∀ {m n : ℕ} (f : HochschildCochain R Λ m) (g : HochschildCochain R Λ n)
        (a : Fin (m + n) → Λ),
      f.cupProduct g a =
        (-1 : ℤ) ^ (m * n) • (f (a ∘ Fin.castAdd n) * g (a ∘ Fin.natAdd m))) ∧
      (∀ {m n : ℕ} {f : HochschildCochain R Λ m} {g : HochschildCochain R Λ n}
          (hf : hochschildCoboundaryDeg R Λ m f = 0)
          (hg : hochschildCoboundaryDeg R Λ n g = 0),
        HochschildCohomology.mkDeg (m + n) (f.cupProduct g)
            (HochschildCohomology.hochschildCoboundaryDeg_cupProduct_eq_zero hf hg) =
          HochschildCohomology.mkDeg m f hf * HochschildCohomology.mkDeg n g hg) :=
  ⟨fun f g a ↦ HochschildCochain.cupProduct_apply f g a,
    fun hf hg ↦ HochschildCohomology.mkDeg_cupProduct hf hg⟩

/-- **Proposition ([Ger63])**: `(HochschildComplex R Λ, hochschildDifferential R Λ, ⌣)` is a
differential graded `R`-algebra (`TauCeti.IsDGAlgebra`), and hence `HochschildCohomology R Λ`
with `hochschildCohomologyGrading R Λ` is a `ℤ`-graded `R`-algebra. -/
theorem prop_hochschildComplex_dga (R Λ : Type*) [CommRing R] [Ring Λ] [Algebra R Λ] :
    TauCeti.IsDGAlgebra (hochschildGrading R Λ) (hochschildDifferential R Λ) ∧
      (∀ {m n : ℕ} (f : HochschildCochain R Λ m) (g : HochschildCochain R Λ n),
        hochschildDifferential R Λ
            (HochschildComplex.of R Λ m f * HochschildComplex.of R Λ n g) =
          hochschildDifferential R Λ (HochschildComplex.of R Λ m f) *
              HochschildComplex.of R Λ n g +
            (m : ℤ).negOnePow •
              (HochschildComplex.of R Λ m f *
                hochschildDifferential R Λ (HochschildComplex.of R Λ n g))) ∧
      (1 : HochschildCohomology R Λ) ∈ hochschildCohomologyGrading R Λ 0 ∧
      (∀ (i j : ℤ) {x y : HochschildCohomology R Λ},
        x ∈ hochschildCohomologyGrading R Λ i → y ∈ hochschildCohomologyGrading R Λ j →
        x * y ∈ hochschildCohomologyGrading R Λ (i + j)) :=
  ⟨isDGAlgebra_hochschildComplex R Λ, fun f g ↦ hochschildDifferential_of_mul_of f g,
    SetLike.one_mem_graded _, fun _ _ _ _ hx hy ↦ SetLike.mul_mem_graded hx hy⟩

/-- **Proposition (`prop:cochain-projection`, [AGST16, Theorem 2.3])**: a split retraction
`p : Γ →ₐ[R] Λ`, `ι : Λ →ₐ[R] Γ` satisfying `p ∘ ι = id` induces a differential graded
`R`-algebra morphism `cochainRetractComplexHom p ι hpι` (given by `f ↦ p ∘ f ∘ ι^{⊗ n}` in
degrees `n ≥ 1` and `p` in degree `0`) and hence a graded `R`-algebra morphism
`cohomologyRetractHom p ι hpι : HH^*(Γ) →ₐᵍ[R] HH^*(Λ)`. -/
theorem prop_cochain_projection {R Λ Γ : Type*} [CommRing R] [Ring Λ] [Ring Γ]
    [Algebra R Λ] [Algebra R Γ] (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) :
    (∀ (m : ℕ) (f : HochschildCochain R Γ (m + 1)),
        cochainRetractComplexHom p ι hpι (HochschildComplex.of R Γ (m + 1) f) =
          HochschildComplex.of R Λ (m + 1) (HochschildCochain.retractMap p ι (m + 1) f) ∧
          ∀ a : Fin (m + 1) → Λ, HochschildCochain.retractMap p ι (m + 1) f a =
            p (f (fun i ↦ ι (a i)))) ∧
      (∀ x : Γ,
        HochschildCochain.retractMap p ι 0 (HochschildCochain.constOfIsEmpty R Γ x) =
          HochschildCochain.constOfIsEmpty R Λ (p x)) ∧
      (∀ (n : ℕ) (f : HochschildCochain R Γ n),
        hochschildCoboundaryDeg R Λ n (HochschildCochain.retractMap p ι n f) =
          HochschildCochain.retractMap p ι (n + 1) (hochschildCoboundaryDeg R Γ n f)) ∧
      (∀ {m n : ℕ} (f : HochschildCochain R Γ m) (g : HochschildCochain R Γ n),
        HochschildCochain.retractMap p ι (m + n) (f.cupProduct g) =
          (HochschildCochain.retractMap p ι m f).cupProduct
            (HochschildCochain.retractMap p ι n g)) ∧
      (∀ (n : ℕ) (f : HochschildCochain R Γ n) (hf : hochschildCoboundaryDeg R Γ n f = 0),
        cohomologyRetractHom p ι hpι (HochschildCohomology.mkDeg n f hf) =
          HochschildCohomology.mkDeg n (HochschildCochain.retractMap p ι n f)
            (hochschildCoboundaryDeg_retractMap_eq_zero p ι hpι hf)) :=
  ⟨fun m f ↦ ⟨cochainRetractComplexHom_of p ι hpι (m + 1) f,
      fun a ↦ HochschildCochain.retractMap_apply p ι (m + 1) f a⟩,
    fun x ↦ HochschildCochain.retractMap_constOfIsEmpty p ι x,
    fun n f ↦ HochschildCochain.retractMap_coboundary p ι hpι n f,
    fun f g ↦ HochschildCochain.retractMap_cupProduct p ι f g,
    fun n f hf ↦ cohomologyRetractHom_mkDeg p ι hpι n f hf⟩

/-- **Remark (`rem:gerstenhaber`, [AGST16, Example 2.5])**: over every nontrivial commutative
ring `R`, the Hochschild projection along a split trivial extension need not commute with the
Gerstenhaber bracket on cochains or on `(1, 0)`-cohomology classes. -/
theorem rem_gerstenhaber_nonpreservation (R : Type*) [CommRing R] [Nontrivial R] :
    (HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
          (gerstenhaberCounterexampleInl R) 0
          ((gerstenhaberCounterexampleOneCocycle R).gerstenhaberBracket
            (gerstenhaberCounterexampleZeroCocycle R)) ≠
        (HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
            (gerstenhaberCounterexampleInl R) 1
            (gerstenhaberCounterexampleOneCocycle R)).gerstenhaberBracket
          (HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
            (gerstenhaberCounterexampleInl R) 0
            (gerstenhaberCounterexampleZeroCocycle R))) ∧
      (let gClass : HochschildCohomologyDeg R (GerstenhaberCounterexampleExt R) 1 :=
        Submodule.Quotient.mk ⟨gerstenhaberCounterexampleOneCocycle R,
          hochschildCoboundaryDeg_gerstenhaberCounterexampleOneCocycle R⟩
      let fClass : HochschildCohomologyDeg R (GerstenhaberCounterexampleExt R) 0 :=
        Submodule.Quotient.mk ⟨gerstenhaberCounterexampleZeroCocycle R,
          hochschildCoboundaryDeg_gerstenhaberCounterexampleZeroCocycle R⟩
      cohomologyRetractDegHom (gerstenhaberCounterexampleProj R)
          (gerstenhaberCounterexampleInl R) (gerstenhaberCounterexampleProj_comp_inl R) 0
          (gerstenhaberBracketOneZero gClass fClass) ≠
        gerstenhaberBracketOneZero
          (cohomologyRetractDegHom (gerstenhaberCounterexampleProj R)
            (gerstenhaberCounterexampleInl R) (gerstenhaberCounterexampleProj_comp_inl R) 1
            gClass)
          (cohomologyRetractDegHom (gerstenhaberCounterexampleProj R)
            (gerstenhaberCounterexampleInl R) (gerstenhaberCounterexampleProj_comp_inl R) 0
            fClass)) :=
  ⟨retractMap_gerstenhaberBracket_ne_counterexample R,
    cohomologyRetractDegHom_gerstenhaberBracketOneZero_ne R⟩

/-- **Trivial extension symmetric Frobenius structure**: for any finite-dimensional `K`-algebra
`Λ` over a field `K`, `TrivialExtension K Λ` is a finite-dimensional symmetric Frobenius algebra
via the trace functional `x ↦ x.snd 1` (yielding `⟨(a, f), (b, g)⟩ = f b + g a`), hence
quasi-Frobenius and two-sided self-injective, and `(fstHom K Λ, inlAlgHom K Λ)` satisfies
`p ∘ ι = id`. -/
theorem thm_trivialExtension_symmetric (K Λ : Type*) [Field K] [Ring Λ] [Algebra K Λ]
    [FiniteDimensional K Λ] :
    FiniteDimensional K (TrivialExtension K Λ) ∧
      (∀ x y : TrivialExtension K Λ,
        TrivialExtension.frobeniusFunctional K Λ (x * y) = x.snd y.fst + y.snd x.fst) ∧
      (TrivialExtension.frobeniusFunctional K Λ).IsSymmetricFrobeniusFunctional ∧
      Ring.IsQuasiFrobenius (TrivialExtension K Λ) ∧
      Ring.IsSelfInjective (TrivialExtension K Λ) ∧
      (TrivialExtension.fstHom K Λ).comp (TrivialExtension.inlAlgHom K Λ) = AlgHom.id K Λ :=
  ⟨inferInstance, TrivialExtension.frobeniusFunctional_mul,
    TrivialExtension.isSymmetricFrobeniusFunctional_frobeniusFunctional K Λ,
    TrivialExtension.isQuasiFrobenius_trivialExtension K Λ,
    TrivialExtension.isSelfInjective_trivialExtension K Λ,
    TrivialExtension.fstHom_comp_inlAlgHom K Λ⟩

/-- **Theorem (`Theorem: surjection of Hochschild cohomology`, [AGST16, Theorem A])**: for any
associative unital `K`-algebra `Λ` over a commutative ring `K` (generalizing the
finite-dimensional field case), the retraction `cohomologyRetractHom` from `HH^*(T(Λ))` to
`HH^*(Λ)` is a surjective graded `K`-algebra homomorphism, inducing surjections in every degree
and modulo homogeneous nilpotents. -/
theorem thm_surjection_hochschild_cohomology (K Λ : Type*) [CommRing K] [Ring Λ] [Algebra K Λ] :
    Function.Surjective (cohomologyRetractHom (TrivialExtension.fstHom K Λ)
        (TrivialExtension.inlAlgHom K Λ) (TrivialExtension.fstHom_comp_inlAlgHom K Λ)) ∧
      (∀ n : ℕ, Function.Surjective (cohomologyRetractDegHom (TrivialExtension.fstHom K Λ)
        (TrivialExtension.inlAlgHom K Λ) (TrivialExtension.fstHom_comp_inlAlgHom K Λ) n)) ∧
      Function.Surjective (cohomologyRetractModNilHom (TrivialExtension.fstHom K Λ)
        (TrivialExtension.inlAlgHom K Λ) (TrivialExtension.fstHom_comp_inlAlgHom K Λ)) :=
  ⟨TrivialExtension.cohomologyRetractHom_trivialExtension_surjective K Λ,
    TrivialExtension.cohomologyRetractDegHom_trivialExtension_surjective K Λ,
    TrivialExtension.cohomologyRetractModNilHom_trivialExtension_surjective K Λ⟩

end SectionTwo

/-! ### 4. Theorem B (`Theorem: selfinjective counterexample`) -/

section TheoremB

private theorem not_isNoetherianRing_trivialExtension_modNil_of_not_isNoetherianRing
    (K Λ : Type*) [CommRing K] [Ring Λ] [Algebra K Λ]
    (hnot : ¬ IsNoetherianRing
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))) :
    ¬ IsNoetherianRing (GradedAlgebra.ModHomogeneousNilpotent
      (hochschildCohomologyGrading K (TrivialExtension K Λ))) := by
  intro hnoeth
  let φ : GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading K (TrivialExtension K Λ)) →+*
      GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ) :=
    (cohomologyRetractModNilHom (TrivialExtension.fstHom K Λ)
      (TrivialExtension.inlAlgHom K Λ)
      (TrivialExtension.fstHom_comp_inlAlgHom K Λ)).toAlgHom.toRingHom
  exact hnot (isNoetherianRing_of_surjective _ _ φ
    (TrivialExtension.cohomologyRetractModNilHom_trivialExtension_surjective K Λ))

/-- Over any field `K`, `HH^*(T(A)) / 𝒩` is not a Noetherian ring for the Xu--Snashall algebra
`A`. -/
theorem not_isNoetherianRing_trivialExtension_xuSnashall_modNil (K : Type*) [Field K] :
    ¬ IsNoetherianRing (GradedAlgebra.ModHomogeneousNilpotent
      (hochschildCohomologyGrading K (TrivialExtension K (XuSnashallAlgebra K)))) :=
  not_isNoetherianRing_trivialExtension_modNil_of_not_isNoetherianRing K (XuSnashallAlgebra K)
    (not_isNoetherianRing_xuSnashall_modNil K)

/-- **Theorem B (`Theorem: selfinjective counterexample`)**: for any field `K` of arbitrary
characteristic, the trivial extension `T(A)` of the 7-dimensional Xu--Snashall algebra `A` is a
14-dimensional symmetric Frobenius, quasi-Frobenius, two-sided self-injective `K`-algebra whose
Hochschild cohomology ring modulo homogeneous nilpotents `HH^*(T(A)) / 𝒩` is neither finitely
generated as a `K`-algebra nor Noetherian, refuting the symmetric, self-injective, and general
Snashall--Solberg conjectures over `K`. -/
theorem theorem_selfinjective_counterexample (K : Type*) [Field K] :
    Module.finrank K (XuSnashallAlgebra K) = 7 ∧
      FiniteDimensional K (TrivialExtension K (XuSnashallAlgebra K)) ∧
      Module.finrank K (TrivialExtension K (XuSnashallAlgebra K)) = 14 ∧
      (TrivialExtension.frobeniusFunctional K
        (XuSnashallAlgebra K)).IsSymmetricFrobeniusFunctional ∧
      Ring.IsQuasiFrobenius (TrivialExtension K (XuSnashallAlgebra K)) ∧
      Ring.IsSelfInjective (TrivialExtension K (XuSnashallAlgebra K)) ∧
      ¬ Algebra.FiniteType K (GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading K (TrivialExtension K (XuSnashallAlgebra K)))) ∧
      ¬ IsNoetherianRing (GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading K (TrivialExtension K (XuSnashallAlgebra K)))) ∧
      ¬ SnashallSolbergSymmetricConjecture K ∧
      ¬ SnashallSolbergSelfInjectiveConjecture K ∧
      ¬ SnashallSolbergConjecture K := by
  have hpkg := @trivialExtension_symmetricCounterexample_of_base_not_finiteType K _
    (XuSnashallAlgebra K) _ _ _ (not_finiteType_xuSnashall_modNil K)
  exact ⟨finrank_xuSnashallAlgebra K, hpkg.1, finrank_trivialExtension_xuSnashall K, hpkg.2.1,
    hpkg.2.2.1, hpkg.2.2.2.1, hpkg.2.2.2.2.1,
    not_isNoetherianRing_trivialExtension_xuSnashall_modNil K,
    hpkg.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2⟩

end TheoremB

/-! ### 5. Concrete nontrivial field witnesses (`ZMod 2` and `ℚ`) -/

section ConcreteWitnesses

/-- **Concrete characteristic-`2` counterexample witness (`K = ZMod 2`)**: `T(A)` over `𝔽₂` is a
14-dimensional symmetric self-injective algebra with `HH^*(A)/𝒩 ≃ₐᵍ[𝔽₂] 𝔽₂ ⊕ 𝔽₂[x, y] y`,
refuting all three variants of the Snashall--Solberg conjecture over `ZMod 2`. -/
theorem zmod2_charTwo_xuSnashall_witness :
    ringChar (ZMod 2) = 2 ∧
      (2 : ZMod 2) = 0 ∧
      Module.finrank (ZMod 2) (XuSnashallAlgebra (ZMod 2)) = 7 ∧
      Module.finrank (ZMod 2) (TrivialExtension (ZMod 2) (XuSnashallAlgebra (ZMod 2))) = 14 ∧
      Nonempty
        (GradedAlgebra.modHomogeneousNilpotentGrading
          (hochschildCohomologyGrading (ZMod 2) (XuSnashallAlgebra (ZMod 2))) ≃ₐᵍ[ZMod 2]
          xuSnashallTargetCharTwoGrading (ZMod 2)) ∧
      (TrivialExtension.frobeniusFunctional (ZMod 2)
        (XuSnashallAlgebra (ZMod 2))).IsSymmetricFrobeniusFunctional ∧
      Ring.IsSelfInjective (TrivialExtension (ZMod 2) (XuSnashallAlgebra (ZMod 2))) ∧
      ¬ Algebra.FiniteType (ZMod 2) (GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading (ZMod 2)
          (TrivialExtension (ZMod 2) (XuSnashallAlgebra (ZMod 2))))) ∧
      ¬ IsNoetherianRing (GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading (ZMod 2)
          (TrivialExtension (ZMod 2) (XuSnashallAlgebra (ZMod 2))))) ∧
      ¬ SnashallSolbergSymmetricConjecture (ZMod 2) ∧
      ¬ SnashallSolbergSelfInjectiveConjecture (ZMod 2) ∧
      ¬ SnashallSolbergConjecture (ZMod 2) := by
  have hchar : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hnot := not_finiteType_xuSnashall_modNil (ZMod 2)
  have hfin7 : Module.finrank (ZMod 2) (XuSnashallAlgebra (ZMod 2)) = 7 := by
    rw [Module.finrank_eq_card_basis (xuSnashallBasis (ZMod 2)), card_xuSnashallBasis]
  have hfin14 : Module.finrank (ZMod 2) (TrivialExtension (ZMod 2) (XuSnashallAlgebra (ZMod 2))) =
      14 := by
    rw [(trivialExtensionEquivProdDual (ZMod 2) (XuSnashallAlgebra (ZMod 2))).finrank_eq,
      Module.finrank_prod, Subspace.dual_finrank_eq, hfin7]
  exact ⟨hchar, h2, hfin7, hfin14, ⟨xuSnashallCohomologyModNilEquivCharTwo (ZMod 2) h2⟩,
    TrivialExtension.isSymmetricFrobeniusFunctional_frobeniusFunctional (ZMod 2)
      (XuSnashallAlgebra (ZMod 2)),
    TrivialExtension.isSelfInjective_trivialExtension (ZMod 2) (XuSnashallAlgebra (ZMod 2)),
    TrivialExtension.not_finiteType_trivialExtension_modNil_of_not_finiteType (ZMod 2)
      (XuSnashallAlgebra (ZMod 2)) hnot,
    not_isNoetherianRing_trivialExtension_modNil_of_not_isNoetherianRing (ZMod 2)
      (XuSnashallAlgebra (ZMod 2)) (not_isNoetherianRing_xuSnashall_modNil (ZMod 2)),
    not_snashallSolbergSymmetricConjecture_of_base_not_finiteType hnot,
    not_snashallSolbergSelfInjectiveConjecture_of_base_not_finiteType hnot,
    not_snashallSolbergConjecture_of_base_not_finiteType hnot⟩

/-- **Concrete characteristic-`0` counterexample witness (`K = ℚ`)**: `T(A)` over `ℚ` is a
14-dimensional symmetric self-injective algebra with `HH^*(A)/𝒩 ≃ₐᵍ[ℚ] ℚ ⊕ ℚ[x^2, y^2] y^2`,
refuting all three variants of the Snashall--Solberg conjecture over `ℚ`. -/
theorem rat_charNeTwo_xuSnashall_witness :
    ringChar ℚ = 0 ∧
      (2 : ℚ) ≠ 0 ∧
      Module.finrank ℚ (XuSnashallAlgebra ℚ) = 7 ∧
      Module.finrank ℚ (TrivialExtension ℚ (XuSnashallAlgebra ℚ)) = 14 ∧
      Nonempty
        (GradedAlgebra.modHomogeneousNilpotentGrading
          (hochschildCohomologyGrading ℚ (XuSnashallAlgebra ℚ)) ≃ₐᵍ[ℚ]
          xuSnashallTargetCharNeTwoGrading ℚ) ∧
      (TrivialExtension.frobeniusFunctional ℚ
        (XuSnashallAlgebra ℚ)).IsSymmetricFrobeniusFunctional ∧
      Ring.IsSelfInjective (TrivialExtension ℚ (XuSnashallAlgebra ℚ)) ∧
      ¬ Algebra.FiniteType ℚ (GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading ℚ (TrivialExtension ℚ (XuSnashallAlgebra ℚ)))) ∧
      ¬ IsNoetherianRing (GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading ℚ (TrivialExtension ℚ (XuSnashallAlgebra ℚ)))) ∧
      ¬ SnashallSolbergSymmetricConjecture ℚ ∧
      ¬ SnashallSolbergSelfInjectiveConjecture ℚ ∧
      ¬ SnashallSolbergConjecture ℚ := by
  have hchar : ringChar ℚ = 0 := ringChar.eq_zero
  have h2 : (2 : ℚ) ≠ 0 := two_ne_zero
  have hnot := not_finiteType_xuSnashall_modNil ℚ
  have hconj := theorem_selfinjective_counterexample ℚ
  exact ⟨hchar, h2, finrank_xuSnashallAlgebra ℚ, finrank_trivialExtension_xuSnashall ℚ,
    ⟨xuSnashallCohomologyModNilEquivCharNeTwo ℚ h2⟩,
    TrivialExtension.isSymmetricFrobeniusFunctional_frobeniusFunctional ℚ (XuSnashallAlgebra ℚ),
    TrivialExtension.isSelfInjective_trivialExtension ℚ (XuSnashallAlgebra ℚ),
    TrivialExtension.not_finiteType_trivialExtension_modNil_of_not_finiteType ℚ
      (XuSnashallAlgebra ℚ) hnot,
    not_isNoetherianRing_trivialExtension_modNil_of_not_isNoetherianRing ℚ
      (XuSnashallAlgebra ℚ) (not_isNoetherianRing_xuSnashall_modNil ℚ),
    hconj.2.2.2.2.2.2.2.2.1, hconj.2.2.2.2.2.2.2.2.2.1, hconj.2.2.2.2.2.2.2.2.2.2⟩

end ConcreteWitnesses

end Papers.arxiv_2608_17706
