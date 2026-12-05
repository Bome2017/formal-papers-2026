module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shota Maehara, "On an exponent-preserving
   duality for Coxeter multiarrangements of type $B_2$", arXiv:2610.36547,
   https://arxiv.org/abs/2610.36547. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperplaneArrangement.Multiarrangement
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Graded Logarithmic Derivation Modules and Kernel Characterization

Formalizes the graded structure of polynomial rings, derivations, and logarithmic derivation
modules together with the kernel characterization via `Ψ` and `Ψ_n` (`arXiv:2610.36547v1`,
Section 2).

## Main declarations

* `Papers.arxiv_2610_36547.finrank_homogeneousSubmodule`:
  `dim_K S_n = choose (n + ℓ - 1) (ℓ - 1)` for `1 ≤ ℓ`.
* `Papers.arxiv_2610_36547.homogDerivSubmodule`, `Papers.arxiv_2610_36547.homogDerivEquiv`,
  `Papers.arxiv_2610_36547.finrank_homogDerivSubmodule`:
  the degree-`n` derivation space `(Der S)_n ≃ₗ[K] (σ → S_n)`.
* `Papers.arxiv_2610_36547.logDerHomogSubmodule`, `Papers.arxiv_2610_36547.homogLogDerDim`,
  `Papers.arxiv_2610_36547.logDerZDim`,
  `Papers.arxiv_2610_36547.isInternal_logDerMultiSubmodule`:
  graded pieces `D(A, m)_n` and internal direct sum `D(A, m) = ⨁_{n ≥ 0} D(A, m)_n`.
* `Papers.arxiv_2610_36547.psiMap`, `Papers.arxiv_2610_36547.ker_psiMap_eq`,
  `Papers.arxiv_2610_36547.kerPsiEquiv`, `Papers.arxiv_2610_36547.kerPsiEquiv_apply`:
  `S`-module homomorphism `Ψ` with `ker Ψ ≃ₗ[S] D(A, m)`.
* `Papers.arxiv_2610_36547.dvd_homog_iff_exists_homog_mul`,
  `Papers.arxiv_2610_36547.homogMulIdealSubmodule`,
  `Papers.arxiv_2610_36547.finrank_quot_homogMulIdealSubmodule`:
  homogeneous principal ideal pieces `α^k S_{n-k} ⊆ S_n` and quotient dimension.
* `Papers.arxiv_2610_36547.psiHomogMap`, `Papers.arxiv_2610_36547.ker_psiHomogMap_eq`,
  `Papers.arxiv_2610_36547.kerPsiHomogEquiv`,
  `Papers.arxiv_2610_36547.kerPsiHomogEquiv_apply`,
  `Papers.arxiv_2610_36547.finrank_ker_psiHomogMap_eq`:
  `K`-linear map `Ψ_n` for `n ≥ max_{H ∈ A} m H` with `ker Ψ_n ≃ₗ[K] D(A, m)_n`.

## Source correspondence

- `200_section2.tex`: Definition `definition:derivation module`,
  Proposition `proposition:kernel-characterization-of-log-derivation-modules`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36547

open scoped LinearAlgebra.Projectivization Finset
open HyperplaneArrangement
open Module (Dual finrank)
open MvPolynomial (C X pderiv homogeneousComponent homogeneousSubmodule)

/-! ### 1. Graded pieces `S_n`, `(Der S)_n`, and `D(A, m)_n` -/

section GradedSpaces

private def homogIndexEquivSym (σ : Type*) [Fintype σ] [DecidableEq σ] (n : ℕ) :
    {d : σ →₀ ℕ // ∑ i : σ, d i = n} ≃ Sym σ n where
  toFun d := ⟨d.1.toMultiset, by
    simpa [Finsupp.card_toMultiset, Finsupp.sum_fintype] using d.2⟩
  invFun s := ⟨s.1.toFinsupp, by simp⟩
  left_inv d := Subtype.ext (Finsupp.toMultiset_toFinsupp d.1)
  right_inv s := Subtype.ext (Multiset.toFinsupp_toMultiset s.1)

private noncomputable def homogPolyBasis (K σ : Type*) [Field K] [Fintype σ] (n : ℕ) :
    Module.Basis {d : σ →₀ ℕ // ∑ i : σ, d i = n} K (homogeneousSubmodule σ K n) := by
  classical
  let _ : Fintype {d : σ →₀ ℕ // ∑ i : σ, d i = n} :=
    Fintype.ofEquiv (Sym σ n) (homogIndexEquivSym σ n).symm
  refine Module.Basis.mk
    (v := fun d ↦ ⟨MvPolynomial.monomial d.1 1, (MvPolynomial.mem_homogeneousSubmodule n _).mpr
      (MvPolynomial.isHomogeneous_monomial (1 : K)
        (by simpa [Finsupp.degree_eq_sum] using d.2))⟩)
    ?_ ?_
  · rw [linearIndependent_iff']
    intro s c hc d hd
    have hcoeff := congrArg
      (fun p : homogeneousSubmodule σ K n ↦ (p : MvPolynomial σ K).coeff d.1) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_monomial] at hcoeff
    change (∑ x ∈ s, c x * if x.1 = d.1 then (1 : K) else 0) = 0 at hcoeff
    rw [Finset.sum_eq_single d] at hcoeff
    · simpa using hcoeff
    · intro d' _ hd'
      have hne : d'.1 ≠ d.1 := fun h ↦ hd' (Subtype.ext h)
      simp [hne]
    · intro hni; exact (hni hd).elim
  · rintro ⟨p, hp⟩ _
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    have hmem : ∀ d ∈ p.support, ∑ i : σ, d i = n := fun d hd ↦ by
      have h1 := hp (MvPolynomial.mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
      simpa using h1
    rw [Submodule.mem_span_range_iff_exists_fun]
    let c : {d : σ →₀ ℕ // ∑ i : σ, d i = n} → K := fun d ↦ p.coeff d.1
    refine ⟨c, Subtype.ext ?_⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, c]
    ext μ
    rw [MvPolynomial.coeff_sum]
    by_cases hμ : ∑ i : σ, μ i = n
    · rw [Finset.sum_eq_single ⟨μ, hμ⟩]
      · simp [MvPolynomial.coeff_monomial]
      · intro x _ hx
        have hne : x.1 ≠ μ := fun h ↦ hx (Subtype.ext h)
        simp [MvPolynomial.coeff_monomial, hne]
      · intro hni
        exact (hni (Finset.mem_univ (⟨μ, hμ⟩ : {d : σ →₀ ℕ // ∑ i : σ, d i = n}))).elim
    · rw [Finset.sum_eq_zero]
      · by_contra h0
        exact hμ (hmem μ (MvPolynomial.mem_support_iff.mpr (Ne.symm h0)))
      · intro x _
        have hne : x.1 ≠ μ := fun h ↦ hμ (h ▸ x.2)
        simp [MvPolynomial.coeff_monomial, hne]

/-- Finite-dimensionality of `homogeneousSubmodule σ K n`. -/
scoped instance instModuleFiniteHomogeneousSubmodule (K σ : Type*) [Field K] [Finite σ] (n : ℕ) :
    Module.Finite K (homogeneousSubmodule σ K n) := by
  classical
  cases nonempty_fintype σ
  let _ : Fintype {d : σ →₀ ℕ // ∑ i : σ, d i = n} :=
    Fintype.ofEquiv (Sym σ n) (homogIndexEquivSym σ n).symm
  exact Module.Finite.of_basis (homogPolyBasis K σ n)

/-- The `K`-vector space `(Der S)_n` of homogeneous derivations of degree `n`. -/
noncomputable def homogDerivSubmodule (K σ : Type*) [Field K] (n : ℕ) :
    Submodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) where
  carrier := {θ | IsHomogeneousDeriv θ n}
  add_mem' h₁ h₂ := isHomogeneousDeriv_add h₁ h₂
  zero_mem' := isHomogeneousDeriv_zero n
  smul_mem' c θ hθ := by
    change IsHomogeneousDeriv (c • θ) n
    rw [isHomogeneousDeriv_iff]
    intro i
    rw [FunLike.coe_smul, Pi.smul_apply, MvPolynomial.smul_eq_C_mul]
    exact (isHomogeneousDeriv_iff.mp hθ i).C_mul c

@[simp, grind =] theorem mem_homogDerivSubmodule_iff (K σ : Type*) [Field K]
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {n : ℕ} :
    θ ∈ homogDerivSubmodule K σ n ↔ IsHomogeneousDeriv θ n := by
  rw [homogDerivSubmodule]
  rfl

/-- Canonical `K`-linear isomorphism `(Der S)_n ≃ₗ[K] (σ → S_n)`. -/
noncomputable def homogDerivEquiv (K σ : Type*) [Field K] [Fintype σ] (n : ℕ) :
    homogDerivSubmodule K σ n ≃ₗ[K] (σ → homogeneousSubmodule σ K n) where
  toFun θ i := ⟨θ.1 (X i), (MvPolynomial.mem_homogeneousSubmodule n _).mpr
    ((isHomogeneousDeriv_iff.mp ((mem_homogDerivSubmodule_iff K σ).mp θ.2)) i)⟩
  invFun f := ⟨coordDeriv (fun i ↦ (f i : MvPolynomial σ K)),
    (mem_homogDerivSubmodule_iff K σ).mpr (isHomogeneousDeriv_iff.mpr fun i ↦ by
      rw [coordDeriv_X]
      exact (MvPolynomial.mem_homogeneousSubmodule n _).mp (f i).2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv θ := Subtype.ext (deriv_ext_X fun i ↦ by simp)
  right_inv f := funext fun i ↦ Subtype.ext (by simp)

@[simp] theorem homogDerivEquiv_apply {K σ : Type*} [Field K] [Fintype σ] (n : ℕ)
    (θ : homogDerivSubmodule K σ n) (i : σ) :
    (homogDerivEquiv K σ n θ i : MvPolynomial σ K) = θ.1 (X i) := by
  rw [homogDerivEquiv]
  rfl

@[simp] theorem homogDerivEquiv_symm_apply {K σ : Type*} [Field K] [Fintype σ] (n : ℕ)
    (f : σ → homogeneousSubmodule σ K n) :
    (homogDerivEquiv K σ n).symm f =
      ⟨coordDeriv (fun i ↦ (f i : MvPolynomial σ K)),
        (mem_homogDerivSubmodule_iff K σ).mpr (isHomogeneousDeriv_iff.mpr fun i ↦ by
          rw [coordDeriv_X]
          exact (MvPolynomial.mem_homogeneousSubmodule n _).mp (f i).2)⟩ := by
  rw [homogDerivEquiv]
  rfl

/-- Finite-dimensionality of `homogDerivSubmodule K σ n`. -/
instance instModuleFiniteHomogDerivSubmodule (K σ : Type*) [Field K] [Finite σ] (n : ℕ) :
    Module.Finite K (homogDerivSubmodule K σ n) := by
  cases nonempty_fintype σ
  exact Module.Finite.equiv (homogDerivEquiv K σ n).symm

/-- The degree-`n` homogeneous component `D(A, m)_n` of `D(A, m)`, viewed as a `K`-subspace
of `(Der S)_n`. -/
noncomputable def logDerHomogSubmodule (K σ : Type*) [Field K] [Fintype σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℕ) :
    Submodule K (homogDerivSubmodule K σ n) :=
  ((logDerMultiSubmodule A m).restrictScalars K).comap (homogDerivSubmodule K σ n).subtype

@[simp, grind =] theorem mem_logDerHomogSubmodule_iff {K σ : Type*} [Field K] [Fintype σ]
    {A : Finset (ℙ K (Dual K (σ → K)))} {m : ℙ K (Dual K (σ → K)) → ℕ} {n : ℕ}
    {θ : homogDerivSubmodule K σ n} :
    θ ∈ logDerHomogSubmodule K σ A m n ↔ θ.1 ∈ logDerMultiSubmodule A m := by
  rw [logDerHomogSubmodule]
  rfl

/-- Finite-dimensionality of `logDerHomogSubmodule K σ A m n`. -/
instance instModuleFiniteLogDerHomogSubmodule (K σ : Type*) [Field K] [Fintype σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℕ) :
    Module.Finite K (logDerHomogSubmodule K σ A m n) :=
  inferInstance

/-- Dimension `dim_K D(A, m)_n` of the degree-`n` logarithmic derivation space. -/
noncomputable def homogLogDerDim (K σ : Type*) [Field K] [Fintype σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℕ) : ℕ :=
  Module.finrank K (logDerHomogSubmodule K σ A m n)

lemma homogLogDerDim_def (K σ : Type*) [Field K] [Fintype σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℕ) :
    homogLogDerDim K σ A m n = Module.finrank K (logDerHomogSubmodule K σ A m n) := by
  rw [homogLogDerDim]

/-- Integer-indexed dimension `dim_K D(A, m)_n` for `n : ℤ` (vanishing for `n < 0`). -/
noncomputable def logDerZDim (K σ : Type*) [Field K] [Fintype σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then homogLogDerDim K σ A m n.toNat else 0

lemma logDerZDim_def (K σ : Type*) [Field K] [Fintype σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℤ) :
    logDerZDim K σ A m n = if 0 ≤ n then homogLogDerDim K σ A m n.toNat else 0 := by
  rw [logDerZDim]

@[simp] theorem logDerZDim_natCast (K σ : Type*) [Field K] [Fintype σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℕ) :
    logDerZDim K σ A m (n : ℤ) = homogLogDerDim K σ A m n := by
  simp [logDerZDim_def]

@[simp] theorem logDerZDim_neg_one (K σ : Type*) [Field K] [Fintype σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) (m : ℙ K (Dual K (σ → K)) → ℕ) :
    logDerZDim K σ A m (-1 : ℤ) = 0 := by
  simp [logDerZDim_def]

private lemma deriv_sum_apply {R A M ι : Type*} [CommSemiring R] [CommSemiring A]
    [AddCommMonoid M] [Algebra R A] [Module A M] [Module R M]
    (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]

private lemma homogComponentDeriv_sum {K σ ι : Type*} [CommSemiring K] [Fintype σ]
    (d : ℕ) (s : Finset ι) (f : ι → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    homogComponentDeriv d (∑ i ∈ s, f i) = ∑ i ∈ s, homogComponentDeriv d (f i) := by
  refine deriv_ext_X fun j ↦ ?_
  rw [homogComponentDeriv_X, deriv_sum_apply, map_sum, deriv_sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (homogComponentDeriv_X d (f i) j).symm

/-- Graded direct sum decomposition `D(A, m) = ⨁_{n ≥ 0} D(A, m)_n`. -/
theorem isInternal_logDerMultiSubmodule (K σ : Type*) [Field K] [Fintype σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) (m : ℙ K (Dual K (σ → K)) → ℕ) :
    DirectSum.IsInternal (fun n : ℕ ↦
      (homogDerivSubmodule K σ n).comap
        ((logDerMultiSubmodule A m).restrictScalars K).subtype) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_imp_eq]
    intro s v w hvw hsum n hn
    have hdiff : ∑ d ∈ s,
        ((v d : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) -
          (w d : Derivation K (MvPolynomial σ K) (MvPolynomial σ K))) = 0 := by
      have hsub : ∑ d ∈ s, (v d - w d) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, sub_self]
      have hcoe := congrArg Subtype.val hsub
      simpa [Submodule.coe_sum] using hcoe
    have hcomp := congrArg (homogComponentDeriv n) hdiff
    rw [homogComponentDeriv_sum] at hcomp
    have hzero : homogComponentDeriv n (0 : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) =
        0 := deriv_ext_X fun i ↦ by simp [homogComponentDeriv_X]
    rw [hzero] at hcomp
    have hterm : ∀ d ∈ s, homogComponentDeriv n
        ((v d : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) -
          (w d : Derivation K (MvPolynomial σ K) (MvPolynomial σ K))) =
        if d = n then
          (v d : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) -
            (w d : Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
        else 0 := by
      intro d hd
      have hd_hom : IsHomogeneousDeriv
          ((v d : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) -
            (w d : Derivation K (MvPolynomial σ K) (MvPolynomial σ K))) d :=
        (mem_homogDerivSubmodule_iff K σ).mp
          ((homogDerivSubmodule K σ d).sub_mem (hvw d hd).1 (hvw d hd).2)
      refine deriv_ext_X fun i ↦ ?_
      rw [homogComponentDeriv_X,
        MvPolynomial.homogeneousComponent_of_mem ((isHomogeneousDeriv_iff.mp hd_hom) i)]
      by_cases hdn : d = n
      · subst hdn; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hdn,
          ite_eq_right_iff.mpr fun h ↦ absurd h hdn]
        rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcomp
    split_ifs at hcomp
    exact Subtype.ext (sub_eq_zero.mp hcomp)
  · rw [eq_top_iff]
    rintro ⟨θ, hθ⟩ _
    let N := Finset.univ.sup fun i : σ ↦ (θ (X i)).totalDegree
    have hsum : θ = ∑ d ∈ Finset.range (N + 1), homogComponentDeriv d θ :=
      (sum_homogComponentDeriv_sup θ).symm
    have hmem : ∀ d : ℕ, (⟨homogComponentDeriv d θ,
        homogComponentDeriv_mem_logDerMultiSubmodule hθ d⟩ :
          ↥((logDerMultiSubmodule A m).restrictScalars K)) ∈
        (homogDerivSubmodule K σ d).comap ((logDerMultiSubmodule A m).restrictScalars K).subtype :=
      fun d ↦ (mem_homogDerivSubmodule_iff K σ).mpr (isHomogeneousDeriv_homogComponentDeriv d θ)
    have hsub : (⟨θ, hθ⟩ : ↥((logDerMultiSubmodule A m).restrictScalars K)) =
        ∑ d ∈ Finset.range (N + 1),
          ⟨homogComponentDeriv d θ, homogComponentDeriv_mem_logDerMultiSubmodule hθ d⟩ :=
      Subtype.ext (by simpa [Submodule.coe_sum] using hsum)
    rw [hsub]
    exact Submodule.sum_mem _ fun d _ ↦ Submodule.mem_iSup_of_mem d (hmem d)

/-- For `1 ≤ ℓ`, `dim_K S_n = choose (n + ℓ - 1) (ℓ - 1)`. -/
theorem finrank_homogeneousSubmodule (K : Type*) [Field K] (ℓ n : ℕ) (hℓ : 1 ≤ ℓ) :
    Module.finrank K (homogeneousSubmodule (Fin ℓ) K n) = Nat.choose (n + ℓ - 1) (ℓ - 1) := by
  let b := homogPolyBasis K (Fin ℓ) n
  let _ : Fintype {d : Fin ℓ →₀ ℕ // ∑ i : Fin ℓ, d i = n} :=
    Fintype.ofEquiv (Sym (Fin ℓ) n) (homogIndexEquivSym (Fin ℓ) n).symm
  rw [Module.finrank_eq_card_basis b, Fintype.card_congr (homogIndexEquivSym (Fin ℓ) n),
    Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show ℓ + n - 1 = n + (ℓ - 1) by omega, Nat.choose_symm_add,
    show n + (ℓ - 1) = n + ℓ - 1 by omega]

/-- For `1 ≤ ℓ`, `dim_K (Der S)_n = ℓ * choose (n + ℓ - 1) (ℓ - 1)`. -/
theorem finrank_homogDerivSubmodule (K : Type*) [Field K] (ℓ n : ℕ) (hℓ : 1 ≤ ℓ) :
    Module.finrank K (homogDerivSubmodule K (Fin ℓ) n) =
      ℓ * Nat.choose (n + ℓ - 1) (ℓ - 1) := by
  rw [(homogDerivEquiv K (Fin ℓ) n).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    finrank_homogeneousSubmodule K ℓ n hℓ]

end GradedSpaces

/-! ### 2. Maps `Ψ` and `Ψ_n` and kernel characterization -/

section HomogDivisibility
variable {K σ : Type*} [Field K]

/-- For homogeneous `P` of degree `k` and `f` of degree `n` with `k ≤ n`, `P ∣ f` if and only
if `f = P * h` for some homogeneous `h ∈ S_{n - k}`. -/
theorem dvd_homog_iff_exists_homog_mul {P f : MvPolynomial σ K} {k n : ℕ}
    (hP : P.IsHomogeneous k) (hf : f.IsHomogeneous n) (hkn : k ≤ n) :
    P ∣ f ↔ ∃ h ∈ homogeneousSubmodule σ K (n - k), f = P * h := by
  classical
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨h, _, hh⟩ ↦ ⟨h, hh⟩⟩
  refine ⟨homogeneousComponent (n - k) q,
    (MvPolynomial.mem_homogeneousSubmodule (n - k) _).mpr
      (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
    ?_⟩
  have h1 := congrArg (homogeneousComponent n) hq
  rw [MvPolynomial.homogeneousComponent_of_mem hf] at h1
  simp only [↓reduceIte] at h1
  conv_rhs at h1 => rw [← MvPolynomial.sum_homogeneousComponent (φ := q), Finset.mul_sum, map_sum]
  have hterm : ∀ r : ℕ, homogeneousComponent n (P * homogeneousComponent r q) =
      if r = n - k then P * homogeneousComponent (n - k) q else 0 := fun r ↦ by
    have hmul : (P * homogeneousComponent r q).IsHomogeneous (k + r) :=
      hP.mul (MvPolynomial.homogeneousComponent_isHomogeneous r q)
    rw [MvPolynomial.homogeneousComponent_of_mem hmul]
    split_ifs with hkr heq heq
    · subst heq; rfl
    · omega
    · omega
    · rfl
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_ite_eq'] at h1
  split_ifs at h1 with hnk
  · exact h1
  · rw [Finset.mem_range, not_lt] at hnk
    rw [MvPolynomial.homogeneousComponent_eq_zero (n - k) q (by omega), mul_zero]
    exact h1

end HomogDivisibility

section HomogIdeal
variable (K σ : Type*) [Field K] [Fintype σ]

private noncomputable def homogMulLinearMap
    (α : Dual K (σ → K)) (k n : ℕ) (hkn : k ≤ n) :
    homogeneousSubmodule σ K (n - k) →ₗ[K] homogeneousSubmodule σ K n where
  toFun h := ⟨linearPoly α ^ k * (h : MvPolynomial σ K),
    (MvPolynomial.mem_homogeneousSubmodule n _).mpr (by
      have h1 := (isHomogeneous_linearPoly α).pow k
      have h2 := (MvPolynomial.mem_homogeneousSubmodule (n - k) _).mp h.property
      simpa [show k + (n - k) = n by omega] using h1.mul h2)⟩
  map_add' x y := Subtype.ext (by simp [mul_add])
  map_smul' c x := Subtype.ext (by simp [Algebra.smul_def, mul_left_comm])

/-- The subspace `α^k S_{n-k} ⊆ S_n` for `k ≤ n` (or `⊥` if `n < k`). -/
noncomputable def homogMulIdealSubmodule
    (α : Dual K (σ → K)) (k n : ℕ) : Submodule K (homogeneousSubmodule σ K n) :=
  if hkn : k ≤ n then
    LinearMap.range (homogMulLinearMap K σ α k n hkn)
  else ⊥

end HomogIdeal

section KernelCharacterization
variable {K σ : Type*} [Field K] [Fintype σ]

/-- The `S`-module homomorphism `Ψ : Der S →ₗ[S] ⨁_{H ∈ A} S / α_H^{m(H)} S`. -/
noncomputable def psiMap (A : Finset (ℙ K (Dual K (σ → K))))
    (m : ℙ K (Dual K (σ → K)) → ℕ) :
    Derivation K (MvPolynomial σ K) (MvPolynomial σ K) →ₗ[MvPolynomial σ K]
      ∀ H : A, MvPolynomial σ K ⧸ Ideal.span {linearPoly H.1.rep ^ m H.1} where
  toFun θ H := Ideal.Quotient.mk _ (θ (linearPoly H.1.rep))
  map_add' θ₁ θ₂ := funext fun H ↦ by simp [map_add]
  map_smul' p θ := funext fun H ↦ by
    rw [Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
      ← Ideal.Quotient.mk_eq_mk, ← Ideal.Quotient.mk_eq_mk, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq]
    rfl

@[simp] theorem psiMap_apply (A : Finset (ℙ K (Dual K (σ → K))))
    (m : ℙ K (Dual K (σ → K)) → ℕ)
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (H : A) :
    psiMap A m θ H = Ideal.Quotient.mk _ (θ (linearPoly H.1.rep)) := by
  rw [psiMap]
  rfl

/-- `ker Ψ = D(A, m)` as submodules of `Der S`. -/
theorem ker_psiMap_eq (A : Finset (ℙ K (Dual K (σ → K))))
    (m : ℙ K (Dual K (σ → K)) → ℕ) :
    LinearMap.ker (psiMap A m) = logDerMultiSubmodule A m := by
  ext θ
  simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, psiMap_apply,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mem_logDerMultiSubmodule_iff,
    Subtype.forall]

/-- Bundle isomorphism `ker Ψ ≃ₗ[S] D(A, m)`. -/
noncomputable def kerPsiEquiv (A : Finset (ℙ K (Dual K (σ → K))))
    (m : ℙ K (Dual K (σ → K)) → ℕ) :
    LinearMap.ker (psiMap A m) ≃ₗ[MvPolynomial σ K] logDerMultiSubmodule A m :=
  LinearEquiv.ofEq _ _ (ker_psiMap_eq A m)

@[simp] theorem kerPsiEquiv_apply (A : Finset (ℙ K (Dual K (σ → K))))
    (m : ℙ K (Dual K (σ → K)) → ℕ)
    (θ : LinearMap.ker (psiMap A m)) :
    (kerPsiEquiv A m θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) = θ.1 := by
  rw [kerPsiEquiv]
  rfl

@[simp] theorem mem_homogMulIdealSubmodule_iff (α : Dual K (σ → K)) {k n : ℕ} (hkn : k ≤ n)
    (f : homogeneousSubmodule σ K n) :
    f ∈ homogMulIdealSubmodule K σ α k n ↔ linearPoly α ^ k ∣ (f : MvPolynomial σ K) := by
  rw [homogMulIdealSubmodule]
  split_ifs
  simp only [LinearMap.mem_range, homogMulLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    Subtype.exists]
  have h1 : (linearPoly α ^ k).IsHomogeneous k := by
    simpa using (isHomogeneous_linearPoly α).pow k
  have h2 := (MvPolynomial.mem_homogeneousSubmodule n _).mp f.property
  rw [dvd_homog_iff_exists_homog_mul h1 h2 hkn]
  constructor
  · rintro ⟨h, hh, heq⟩
    exact ⟨h, hh, (congrArg Subtype.val heq).symm⟩
  · rintro ⟨h, hh, heq⟩
    exact ⟨h, hh, Subtype.ext heq.symm⟩

end KernelCharacterization

/-- For `1 ≤ ℓ`, `α ≠ 0`, and `k ≤ n`, `dim_K (S_n / α^k S_{n-k}) =
choose (n + ℓ - 1) (ℓ - 1) - choose (n - k + ℓ - 1) (ℓ - 1)`. -/
theorem finrank_quot_homogMulIdealSubmodule (K : Type*) [Field K] (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    {α : Dual K (Fin ℓ → K)} (hα : α ≠ 0) {k n : ℕ} (hkn : k ≤ n) :
    Module.finrank K
        (homogeneousSubmodule (Fin ℓ) K n ⧸ homogMulIdealSubmodule K (Fin ℓ) α k n) =
      Nat.choose (n + ℓ - 1) (ℓ - 1) - Nat.choose (n - k + ℓ - 1) (ℓ - 1) := by
  let φ := homogMulLinearMap K (Fin ℓ) α k n hkn
  have hinj : Function.Injective φ := fun x y hxy ↦ Subtype.ext <|
    mul_left_cancel₀ (pow_ne_zero k (mt linearPoly_eq_zero_iff.mp hα))
      (congrArg Subtype.val hxy)
  have hrange : LinearMap.range φ = homogMulIdealSubmodule K (Fin ℓ) α k n := by
    rw [homogMulIdealSubmodule]
    split_ifs
    rfl
  have hsub : Module.finrank K (homogMulIdealSubmodule K (Fin ℓ) α k n) =
      Nat.choose (n - k + ℓ - 1) (ℓ - 1) := by
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_homogeneousSubmodule K ℓ (n - k) hℓ]
  have hadd := Submodule.finrank_quotient_add_finrank (homogMulIdealSubmodule K (Fin ℓ) α k n)
  rw [finrank_homogeneousSubmodule K ℓ n hℓ, hsub] at hadd
  omega

section KernelCharacterizationHomog
variable {K σ : Type*} [Field K] [Fintype σ]

/-- The `K`-linear map `Ψ_n : (Der S)_n →ₗ[K] ⨁_{H ∈ A} S_n / α_H^{m(H)} S_{n - m(H)}` for
`n ≥ max_{H ∈ A} m(H)`. -/
noncomputable def psiHomogMap (A : Finset (ℙ K (Dual K (σ → K))))
    (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℕ) :
    homogDerivSubmodule K σ n →ₗ[K]
      ∀ H : A, homogeneousSubmodule σ K n ⧸ homogMulIdealSubmodule K σ H.1.rep (m H.1) n where
  toFun θ H := Submodule.Quotient.mk
    ⟨θ.1 (linearPoly H.1.rep), (MvPolynomial.mem_homogeneousSubmodule n _).mpr
      (isHomogeneousDeriv_apply_linearPoly ((mem_homogDerivSubmodule_iff K σ).mp θ.2) H.1.rep)⟩
  map_add' θ₁ θ₂ := funext fun H ↦ by
    rw [Pi.add_apply, ← Submodule.Quotient.mk_add]
    rfl
  map_smul' c θ := funext fun H ↦ by
    rw [Pi.smul_apply, RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    rfl

@[simp] theorem psiHomogMap_apply (A : Finset (ℙ K (Dual K (σ → K))))
    (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℕ)
    (θ : homogDerivSubmodule K σ n) (H : A) :
    psiHomogMap A m n θ H = Submodule.Quotient.mk
      ⟨θ.1 (linearPoly H.1.rep), (MvPolynomial.mem_homogeneousSubmodule n _).mpr
        (isHomogeneousDeriv_apply_linearPoly
          ((mem_homogDerivSubmodule_iff K σ).mp θ.2) H.1.rep)⟩ := by
  rw [psiHomogMap]
  rfl

/-- `ker Ψ_n = D(A, m)_n` as subspaces of `(Der S)_n`. -/
theorem ker_psiHomogMap_eq (A : Finset (ℙ K (Dual K (σ → K))))
    (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℕ) (hn : ∀ H ∈ A, m H ≤ n) :
    LinearMap.ker (psiHomogMap A m n) = logDerHomogSubmodule K σ A m n := by
  ext θ
  simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, psiHomogMap_apply,
    Submodule.Quotient.mk_eq_zero, mem_logDerHomogSubmodule_iff, mem_logDerMultiSubmodule_iff]
  refine ⟨fun h H hH ↦ ?_, fun h ⟨H, hH⟩ ↦ ?_⟩
  · exact (mem_homogMulIdealSubmodule_iff H.rep (hn H hH) _).mp (h ⟨H, hH⟩)
  · exact (mem_homogMulIdealSubmodule_iff H.rep (hn H hH) _).mpr (h H hH)

/-- Bundle isomorphism `ker Ψ_n ≃ₗ[K] D(A, m)_n`. -/
noncomputable def kerPsiHomogEquiv (A : Finset (ℙ K (Dual K (σ → K))))
    (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℕ) (hn : ∀ H ∈ A, m H ≤ n) :
    LinearMap.ker (psiHomogMap A m n) ≃ₗ[K] logDerHomogSubmodule K σ A m n :=
  LinearEquiv.ofEq _ _ (ker_psiHomogMap_eq A m n hn)

@[simp] theorem kerPsiHomogEquiv_apply (A : Finset (ℙ K (Dual K (σ → K))))
    (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℕ) (hn : ∀ H ∈ A, m H ≤ n)
    (θ : LinearMap.ker (psiHomogMap A m n)) :
    (kerPsiHomogEquiv A m n hn θ : homogDerivSubmodule K σ n) = θ.1 := by
  rw [kerPsiHomogEquiv]
  rfl

/-- `dim_K (ker Ψ_n) = dim_K D(A, m)_n`. -/
theorem finrank_ker_psiHomogMap_eq (A : Finset (ℙ K (Dual K (σ → K))))
    (m : ℙ K (Dual K (σ → K)) → ℕ) (n : ℕ) (hn : ∀ H ∈ A, m H ≤ n) :
    Module.finrank K (LinearMap.ker (psiHomogMap A m n)) = homogLogDerDim K σ A m n := by
  rw [homogLogDerDim_def, (kerPsiHomogEquiv A m n hn).finrank_eq]

end KernelCharacterizationHomog

end Papers.arxiv_2610_36547
