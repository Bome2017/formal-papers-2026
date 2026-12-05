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

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2610_36547.GradedDerivations

import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Linear-Algebraic Duality and the `σ` Map for Multiarrangements

Formalizes the finite-dimensional bilinear duality framework and the linear map `σ` connecting
logarithmic derivation spaces to perpendicular complements (`arXiv:2610.36547`, Section 1 and
Section 3).

## Main declarations

* `Papers.arxiv_2610_36547.piBilinForm`,
  `Papers.arxiv_2610_36547.nondegenerate_piBilinForm`:
  the product bilinear form `B^ι` on `ι → X` and preservation of non-degeneracy.
* `Papers.arxiv_2610_36547.leftOrthogonal`,
  `Papers.arxiv_2610_36547.perpendicularComplementEquiv`:
  left orthogonal complement `Y^⊥` and canonical isomorphism `(X ⧸ Y)^* ≃ₗ[K] Y^⊥`.
* `Papers.arxiv_2610_36547.orthoSumEquiv`, `Papers.arxiv_2610_36547.piDualEquiv`,
  `Papers.arxiv_2610_36547.dualBilinEquiv`:
  the four canonical linear maps building the factorization of `σ`.
* `Papers.arxiv_2610_36547.sigmaMap`, `Papers.arxiv_2610_36547.sigmaMap_eq_comp`,
  `Papers.arxiv_2610_36547.finrank_range_sigmaMap`:
  the `K`-linear map `σ`, its factorization `v ∘ Ψ_n^* ∘ u ∘ ⨁ Φ`, and `rank σ = rank Ψ_n`.
* `Papers.arxiv_2610_36547.homogLogDerDim_eq_of_sigmaMap`,
  `Papers.arxiv_2610_36547.homogLogDerDim_dimTwo_eq_int`,
  `Papers.arxiv_2610_36547.homogLogDerDim_dimTwo_eq`:
  the dimension formula for `dim_K D(A, m)_n` in terms of `dim_K ker σ`.

## Source correspondence

- `300_section3.tex`: Definitions `definition:linear-maps`,
  `definition:sigma`; Lemmas `lemma:billinear`, `lemma:PerpendicularComplement`,
  `lemma:composition`.
- `100_section1.tex`: Proposition `lemma:main`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36547

open scoped LinearAlgebra.Projectivization Finset Papers.arxiv_2610_36547
open HyperplaneArrangement
open Module (Dual finrank)
open MvPolynomial (X pderiv homogeneousSubmodule)

/-! ### 1. Bilinear forms `B^ι` and perpendicular complements -/

section BilinearDuality
variable {K X ι : Type*} [Field K] [AddCommGroup X] [Module K X]

/-- The direct-sum bilinear form `B^ι(x, y) = ∑ i, B(x i, y i)` on `ι → X`. -/
noncomputable def piBilinForm [Fintype ι] (B : LinearMap.BilinForm K X) :
    LinearMap.BilinForm K (ι → X) :=
  LinearMap.mk₂ K (fun x y ↦ ∑ i : ι, B (x i) (y i))
    (fun x₁ x₂ y ↦ by simp [Finset.sum_add_distrib])
    (fun c x y ↦ by simp [Finset.mul_sum])
    (fun x y₁ y₂ ↦ by simp [Finset.sum_add_distrib])
    (fun c x y ↦ by simp [Finset.mul_sum])

@[simp, grind =] theorem piBilinForm_apply [Fintype ι] (B : LinearMap.BilinForm K X)
    (x y : ι → X) : piBilinForm B x y = ∑ i : ι, B (x i) (y i) := by
  rw [piBilinForm]
  rfl

/-- If `B` is non-degenerate on `X`, then `B^ι` is non-degenerate on `ι → X`. -/
theorem nondegenerate_piBilinForm [Fintype ι] {B : LinearMap.BilinForm K X}
    (hB : B.Nondegenerate) : (piBilinForm (ι := ι) B).Nondegenerate := by
  classical
  refine ⟨fun x hx ↦ funext fun k ↦ hB.1 (x k) fun z ↦ ?_,
    fun y hy ↦ funext fun k ↦ hB.2 (y k) fun z ↦ ?_⟩
  · have h := hx (Pi.single k z)
    rw [piBilinForm_apply, Finset.sum_eq_single k] at h
    · simpa using h
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · intro hni
      exact (hni (Finset.mem_univ k)).elim
  · have h := hy (Pi.single k z)
    rw [piBilinForm_apply, Finset.sum_eq_single k] at h
    · simpa using h
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · intro hni
      exact (hni (Finset.mem_univ k)).elim

/-- The left orthogonal complement `Y^⊥ = {x ∈ X | ∀ y ∈ Y, B x y = 0}` of a subspace
`Y ⊆ X`. -/
def leftOrthogonal (B : LinearMap.BilinForm K X) (Y : Submodule K X) : Submodule K X where
  carrier := {x | ∀ y ∈ Y, B x y = 0}
  add_mem' hx₁ hx₂ y hy := by simp [hx₁ y hy, hx₂ y hy]
  zero_mem' y _ := by simp
  smul_mem' c x hx y hy := by simp [hx y hy]

@[simp, grind =] theorem mem_leftOrthogonal_iff (B : LinearMap.BilinForm K X)
    (Y : Submodule K X) {x : X} : x ∈ leftOrthogonal B Y ↔ ∀ y ∈ Y, B x y = 0 := by
  rw [leftOrthogonal]
  rfl

/-- Canonical isomorphism `(X ⧸ Y)^* ≃ₗ[K] Y^⊥` induced by a non-degenerate bilinear form `B`
on a finite-dimensional space `X`. -/
noncomputable def perpendicularComplementEquiv [Module.Finite K X]
    {B : LinearMap.BilinForm K X} (hB : B.Nondegenerate) (Y : Submodule K X) :
    Module.Dual K (X ⧸ Y) ≃ₗ[K] leftOrthogonal B Y where
  toFun φ := ⟨(B.toDual hB).symm (φ.comp Y.mkQ), (mem_leftOrthogonal_iff B Y).mpr fun y hy ↦ by
    rw [B.apply_toDual_symm_apply]
    simp [(Submodule.Quotient.mk_eq_zero Y).mpr hy]⟩
  invFun x := Y.liftQ (B.toDual hB x.1) fun y hy ↦ by
    rw [LinearMap.mem_ker, B.toDual_def]
    exact (mem_leftOrthogonal_iff B Y).mp x.2 y hy
  map_add' φ₁ φ₂ := Subtype.ext (by simp [LinearMap.add_comp])
  map_smul' c φ := Subtype.ext (by simp [LinearMap.smul_comp])
  left_inv φ := LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    simp only [LinearEquiv.apply_symm_apply]
    exact Y.liftQ_apply _ x
  right_inv x := Subtype.ext ((B.toDual hB).injective (LinearMap.ext fun y ↦ by simp))

@[simp] theorem perpendicularComplementEquiv_apply [Module.Finite K X]
    {B : LinearMap.BilinForm K X} (hB : B.Nondegenerate) (Y : Submodule K X)
    (φ : Module.Dual K (X ⧸ Y)) :
    (perpendicularComplementEquiv hB Y φ : X) = (B.toDual hB).symm (φ.comp Y.mkQ) := by
  rw [perpendicularComplementEquiv]
  rfl

@[simp] theorem perpendicularComplementEquiv_symm_apply [Module.Finite K X]
    {B : LinearMap.BilinForm K X} (hB : B.Nondegenerate) (Y : Submodule K X)
    (x : leftOrthogonal B Y) (q : X) :
    (perpendicularComplementEquiv hB Y).symm x (Submodule.Quotient.mk q) = B x.1 q := by
  rw [perpendicularComplementEquiv]
  rfl

end BilinearDuality

/-! ### 2. Canonical linear maps, `σ`, factorization, and dimension formulas -/

section SigmaDuality
variable {K : Type*} [Field K]

/-- Canonical isomorphism `⨁_{i} M_i^* ≃ₗ[K] (⨁_{i} M_i)^*` for finite `ι`. -/
noncomputable def piDualEquiv {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] :
    (∀ i : ι, Module.Dual K (M i)) ≃ₗ[K] Module.Dual K (∀ i : ι, M i) := by
  classical
  exact
    { toFun := fun φ ↦ ∑ i : ι, (φ i).comp (LinearMap.proj i)
      invFun := fun ψ i ↦ ψ.comp (LinearMap.single K M i)
      map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun x ↦ by
        simp [Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ LinearMap.ext fun x ↦ by
        simp [Finset.mul_sum]
      left_inv := fun φ ↦ funext fun i ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
          LinearMap.proj_apply, LinearMap.single_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hni; exact (hni (Finset.mem_univ i)).elim
      right_inv := fun ψ ↦ LinearMap.ext fun x ↦ by
        have hx : x = ∑ i : ι, Pi.single i (x i) := (Finset.univ_sum_single x).symm
        conv_rhs => rw [hx, map_sum]
        simp [Pi.single] }

@[simp] theorem piDualEquiv_apply {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (φ : ∀ i : ι, Module.Dual K (M i)) (x : ∀ i : ι, M i) :
    piDualEquiv M φ x = ∑ i : ι, φ i (x i) := by
  rw [piDualEquiv]
  simp

@[simp] theorem piDualEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (ψ : Module.Dual K (∀ i : ι, M i)) (i : ι) (m : M i) :
    (piDualEquiv M).symm ψ i m = ψ (Pi.single i m) := by
  rw [piDualEquiv]
  dsimp only [LinearEquiv.coe_symm_mk, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.single_apply]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp [Pi.single_eq_same]
  · have h_ne (d : DecidableEq ι) : @Pi.single ι M _ d i m j = 0 :=
      @Pi.single_eq_of_ne ι M _ d _ _ h m
    rw [h_ne, h_ne]

/-- Canonical isomorphism
`⨁_{H ∈ A} (α_H^{m(H)} S_{n-m(H)})^⊥ ≃ₗ[K] ⨁_{H ∈ A} (S_n / α_H^{m(H)} S_{n-m(H)})^*`. -/
noncomputable def orthoSumEquiv {ℓ : ℕ} (A : Finset (ℙ K (Dual K (Fin ℓ → K))))
    (m : ℙ K (Dual K (Fin ℓ → K)) → ℕ) (n : ℕ)
    {B : LinearMap.BilinForm K (homogeneousSubmodule (Fin ℓ) K n)} (hB : B.Nondegenerate) :
    (∀ H : A, leftOrthogonal B (homogMulIdealSubmodule K (Fin ℓ) H.1.rep (m H.1) n)) ≃ₗ[K]
      (∀ H : A, Module.Dual K
        (homogeneousSubmodule (Fin ℓ) K n ⧸
          homogMulIdealSubmodule K (Fin ℓ) H.1.rep (m H.1) n)) :=
  LinearEquiv.piCongrRight fun H ↦
    (perpendicularComplementEquiv hB (homogMulIdealSubmodule K (Fin ℓ) H.1.rep (m H.1) n)).symm

@[simp] theorem orthoSumEquiv_apply {ℓ : ℕ} (A : Finset (ℙ K (Dual K (Fin ℓ → K))))
    (m : ℙ K (Dual K (Fin ℓ → K)) → ℕ) (n : ℕ)
    {B : LinearMap.BilinForm K (homogeneousSubmodule (Fin ℓ) K n)} (hB : B.Nondegenerate)
    (f : ∀ H : A, leftOrthogonal B (homogMulIdealSubmodule K (Fin ℓ) H.1.rep (m H.1) n))
    (H : A) :
    orthoSumEquiv A m n hB f H =
      (perpendicularComplementEquiv hB
        (homogMulIdealSubmodule K (Fin ℓ) H.1.rep (m H.1) n)).symm (f H) := by
  rw [orthoSumEquiv]
  rfl

@[simp] theorem orthoSumEquiv_symm_apply {ℓ : ℕ} (A : Finset (ℙ K (Dual K (Fin ℓ → K))))
    (m : ℙ K (Dual K (Fin ℓ → K)) → ℕ) (n : ℕ)
    {B : LinearMap.BilinForm K (homogeneousSubmodule (Fin ℓ) K n)} (hB : B.Nondegenerate)
    (φ : ∀ H : A, Module.Dual K
      (homogeneousSubmodule (Fin ℓ) K n ⧸
        homogMulIdealSubmodule K (Fin ℓ) H.1.rep (m H.1) n))
    (H : A) :
    (orthoSumEquiv A m n hB).symm φ H =
      perpendicularComplementEquiv hB
        (homogMulIdealSubmodule K (Fin ℓ) H.1.rep (m H.1) n) (φ H) := by
  rw [orthoSumEquiv]
  rfl

/-- Canonical isomorphism `Module.Dual K (Fin ℓ → S_n) ≃ₗ[K] (Fin ℓ → S_n)` induced by
`B^ℓ`. -/
noncomputable def dualBilinEquiv {ℓ n : ℕ}
    {B : LinearMap.BilinForm K (homogeneousSubmodule (Fin ℓ) K n)} (hB : B.Nondegenerate) :
    Module.Dual K (Fin ℓ → homogeneousSubmodule (Fin ℓ) K n) ≃ₗ[K]
      (Fin ℓ → homogeneousSubmodule (Fin ℓ) K n) :=
  ((piBilinForm (ι := Fin ℓ) B).toDual (nondegenerate_piBilinForm hB)).symm

lemma dualBilinEquiv_def {ℓ n : ℕ}
    {B : LinearMap.BilinForm K (homogeneousSubmodule (Fin ℓ) K n)} (hB : B.Nondegenerate) :
    dualBilinEquiv hB =
      ((piBilinForm (ι := Fin ℓ) B).toDual (nondegenerate_piBilinForm hB)).symm := by
  rw [dualBilinEquiv]

/-- Defining property of `dualBilinEquiv`: `B^ℓ(v(ω), x) = ω(x)`. -/
theorem piBilinForm_dualBilinEquiv {ℓ n : ℕ}
    {B : LinearMap.BilinForm K (homogeneousSubmodule (Fin ℓ) K n)} (hB : B.Nondegenerate)
    (ω : Module.Dual K (Fin ℓ → homogeneousSubmodule (Fin ℓ) K n))
    (x : Fin ℓ → homogeneousSubmodule (Fin ℓ) K n) :
    piBilinForm B (dualBilinEquiv hB ω) x = ω x := by
  rw [dualBilinEquiv]
  exact (piBilinForm (ι := Fin ℓ) B).apply_toDual_symm_apply ω x

@[simp] theorem dualBilinEquiv_symm_apply {ℓ n : ℕ}
    {B : LinearMap.BilinForm K (homogeneousSubmodule (Fin ℓ) K n)} (hB : B.Nondegenerate)
    (x y : Fin ℓ → homogeneousSubmodule (Fin ℓ) K n) :
    (dualBilinEquiv hB).symm x y = piBilinForm B x y := by
  rw [dualBilinEquiv]
  rfl

private lemma deriv_linearPoly_eq_sum_pderiv {ℓ n : ℕ}
    (α : Dual K (Fin ℓ → K)) (h : Fin ℓ → homogeneousSubmodule (Fin ℓ) K n) :
    (coordDeriv (fun i ↦ (h i : MvPolynomial (Fin ℓ) K))) (linearPoly α) =
      ∑ i : Fin ℓ, (pderiv i (linearPoly α)) * (h i : MvPolynomial (Fin ℓ) K) := by
  rw [coordDeriv_linearPoly]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pderiv_linearPoly]

/-- The `K`-linear map `σ` mapping `⨁_{H ∈ A} (α_H^{m(H)} S_{n-m(H)})^⊥ →ₗ[K] S_n^{⊕ ℓ}`. -/
noncomputable def sigmaMap {ℓ : ℕ} (A : Finset (ℙ K (Dual K (Fin ℓ → K))))
    (m : ℙ K (Dual K (Fin ℓ → K)) → ℕ) (n : ℕ)
    (B : LinearMap.BilinForm K (homogeneousSubmodule (Fin ℓ) K n)) :
    (∀ H : A, leftOrthogonal B (homogMulIdealSubmodule K (Fin ℓ) H.1.rep (m H.1) n)) →ₗ[K]
      (Fin ℓ → homogeneousSubmodule (Fin ℓ) K n) where
  toFun f i := ⟨∑ H : A, (f H : MvPolynomial (Fin ℓ) K) * pderiv i (linearPoly H.1.rep),
    Submodule.sum_mem _ fun H _ ↦ by
      rw [pderiv_linearPoly, mul_comm, ← MvPolynomial.smul_eq_C_mul]
      exact (homogeneousSubmodule (Fin ℓ) K n).smul_mem _ (f H).1.2⟩
  map_add' f₁ f₂ := funext fun i ↦ Subtype.ext (by
    simp [add_mul, Finset.sum_add_distrib])
  map_smul' c f := funext fun i ↦ Subtype.ext (by
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply,
      MvPolynomial.smul_eq_C_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun H _ ↦ by ring)

@[simp] theorem sigmaMap_apply {ℓ : ℕ} (A : Finset (ℙ K (Dual K (Fin ℓ → K))))
    (m : ℙ K (Dual K (Fin ℓ → K)) → ℕ) (n : ℕ)
    (B : LinearMap.BilinForm K (homogeneousSubmodule (Fin ℓ) K n))
    (f : ∀ H : A, leftOrthogonal B (homogMulIdealSubmodule K (Fin ℓ) H.1.rep (m H.1) n))
    (i : Fin ℓ) :
    (sigmaMap A m n B f i : MvPolynomial (Fin ℓ) K) =
      ∑ H : A, (f H : MvPolynomial (Fin ℓ) K) * pderiv i (linearPoly H.1.rep) := by
  rw [sigmaMap]
  rfl

/-- Factorization of `σ` as `v ∘ Ψ_n^* ∘ u ∘ ⨁ Φ`. -/
theorem sigmaMap_eq_comp {ℓ : ℕ} (A : Finset (ℙ K (Dual K (Fin ℓ → K))))
    (m : ℙ K (Dual K (Fin ℓ → K)) → ℕ) (n : ℕ)
    {B : LinearMap.BilinForm K (homogeneousSubmodule (Fin ℓ) K n)} (hB : B.Nondegenerate) :
    sigmaMap A m n B =
      (dualBilinEquiv hB).toLinearMap.comp
        (((psiHomogMap A m n).comp
            (homogDerivEquiv K (Fin ℓ) n).symm.toLinearMap).dualMap.comp
          ((piDualEquiv _).toLinearMap.comp (orthoSumEquiv A m n hB).toLinearMap)) := by
  refine LinearMap.ext fun f ↦ ?_
  refine sub_eq_zero.mp ((nondegenerate_piBilinForm (ι := Fin ℓ) hB).1 _ fun g ↦ ?_)
  rw [LinearMap.BilinForm.sub_left, sub_eq_zero]
  change piBilinForm B (sigmaMap A m n B f) g =
    piBilinForm B (dualBilinEquiv hB
      (((psiHomogMap A m n).comp
          (homogDerivEquiv K (Fin ℓ) n).symm.toLinearMap).dualMap
        (piDualEquiv _ (orthoSumEquiv A m n hB f)))) g
  have hrhs : piBilinForm B (dualBilinEquiv hB
      (((psiHomogMap A m n).comp
          (homogDerivEquiv K (Fin ℓ) n).symm.toLinearMap).dualMap
        (piDualEquiv _ (orthoSumEquiv A m n hB f)))) g =
      ∑ H : A, B (f H).1 ⟨((homogDerivEquiv K (Fin ℓ) n).symm g).1 (linearPoly H.1.rep),
        (MvPolynomial.mem_homogeneousSubmodule n _).mpr
          (isHomogeneousDeriv_apply_linearPoly
            ((mem_homogDerivSubmodule_iff K (Fin ℓ)).mp
              ((homogDerivEquiv K (Fin ℓ) n).symm g).2)
            H.1.rep)⟩ := by
    rw [piBilinForm_dualBilinEquiv, LinearMap.dualMap_apply, piDualEquiv_apply]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, orthoSumEquiv_apply, psiHomogMap_apply]
    exact perpendicularComplementEquiv_symm_apply hB _ (f H) _
  rw [hrhs, piBilinForm_apply]
  have hterm : ∀ H : A,
      B (f H).1 ⟨((homogDerivEquiv K (Fin ℓ) n).symm g).1 (linearPoly H.1.rep),
        (MvPolynomial.mem_homogeneousSubmodule n _).mpr
          (isHomogeneousDeriv_apply_linearPoly
            ((mem_homogDerivSubmodule_iff K (Fin ℓ)).mp
              ((homogDerivEquiv K (Fin ℓ) n).symm g).2)
            H.1.rep)⟩ =
      ∑ j : Fin ℓ, B ⟨(f H : MvPolynomial (Fin ℓ) K) * pderiv j (linearPoly H.1.rep),
        by
          rw [pderiv_linearPoly, mul_comm, ← MvPolynomial.smul_eq_C_mul]
          exact (homogeneousSubmodule (Fin ℓ) K n).smul_mem _ (f H).1.2⟩ (g j) := by
    intro H
    have hdecomp : (⟨((homogDerivEquiv K (Fin ℓ) n).symm g).1 (linearPoly H.1.rep),
        (MvPolynomial.mem_homogeneousSubmodule n _).mpr
          (isHomogeneousDeriv_apply_linearPoly
            ((mem_homogDerivSubmodule_iff K (Fin ℓ)).mp
              ((homogDerivEquiv K (Fin ℓ) n).symm g).2)
            H.1.rep)⟩ : homogeneousSubmodule (Fin ℓ) K n) =
        ∑ j : Fin ℓ, (H.1.rep (Pi.single j 1)) • g j := by
      refine Subtype.ext ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul,
        homogDerivEquiv_symm_apply]
      rw [deriv_linearPoly_eq_sum_pderiv]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pderiv_linearPoly]
    rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul]
    have hlhs : (⟨(f H : MvPolynomial (Fin ℓ) K) * pderiv j (linearPoly H.1.rep),
        by
          rw [pderiv_linearPoly, mul_comm, ← MvPolynomial.smul_eq_C_mul]
          exact (homogeneousSubmodule (Fin ℓ) K n).smul_mem _ (f H).1.2⟩ :
        homogeneousSubmodule (Fin ℓ) K n) =
        (H.1.rep (Pi.single j 1)) • (f H).1 := by
      refine Subtype.ext ?_
      simp [pderiv_linearPoly, MvPolynomial.smul_eq_C_mul, mul_comm]
    rw [hlhs, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun H _ ↦ hterm H, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsig : sigmaMap A m n B f j = ∑ H : A,
      (⟨(f H : MvPolynomial (Fin ℓ) K) * pderiv j (linearPoly H.1.rep),
        by
          rw [pderiv_linearPoly, mul_comm, ← MvPolynomial.smul_eq_C_mul]
          exact (homogeneousSubmodule (Fin ℓ) K n).smul_mem _ (f H).1.2⟩ :
        homogeneousSubmodule (Fin ℓ) K n) := by
    refine Subtype.ext ?_
    simp [sigmaMap_apply]
  rw [hsig, map_sum]
  simp

/-- Rank equality `rank σ = rank Ψ_n`. -/
theorem finrank_range_sigmaMap {ℓ : ℕ} (A : Finset (ℙ K (Dual K (Fin ℓ → K))))
    (m : ℙ K (Dual K (Fin ℓ → K)) → ℕ) (n : ℕ)
    {B : LinearMap.BilinForm K (homogeneousSubmodule (Fin ℓ) K n)} (hB : B.Nondegenerate) :
    Module.finrank K (LinearMap.range (sigmaMap A m n B)) =
      Module.finrank K (LinearMap.range (psiHomogMap A m n)) := by
  let ψ := (psiHomogMap A m n).comp (homogDerivEquiv K (Fin ℓ) n).symm.toLinearMap
  have hrange_ψ : LinearMap.range ψ = LinearMap.range (psiHomogMap A m n) :=
    LinearMap.range_comp_of_range_eq_top _ (homogDerivEquiv K (Fin ℓ) n).symm.range
  have hdual : Module.finrank K (LinearMap.range ψ.dualMap) =
      Module.finrank K (LinearMap.range ψ) := by
    rw [LinearMap.finrank_range_dualMap_eq_finrank_range]
  have hcomp : sigmaMap A m n B =
      (dualBilinEquiv hB).toLinearMap.comp
        (ψ.dualMap.comp ((piDualEquiv _).toLinearMap.comp (orthoSumEquiv A m n hB).toLinearMap)) :=
    sigmaMap_eq_comp A m n hB
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq, hdual, hrange_ψ]

end SigmaDuality

/-- Dimension formula for arbitrary `ℓ ≥ 1` and `n ≥ max_{H ∈ A} m(H)`:
`dim_K D(A, m)_n = dim_K ker σ + ℓ * choose (n + ℓ - 1) (ℓ - 1) -
∑ H ∈ A, (choose (n + ℓ - 1) (ℓ - 1) - choose (n - m H + ℓ - 1) (ℓ - 1))`. -/
theorem homogLogDerDim_eq_of_sigmaMap (K : Type*) [Field K] (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (A : Finset (ℙ K (Dual K (Fin ℓ → K)))) (m : ℙ K (Dual K (Fin ℓ → K)) → ℕ)
    (n : ℕ) (hn : ∀ H ∈ A, m H ≤ n)
    {B : LinearMap.BilinForm K (homogeneousSubmodule (Fin ℓ) K n)} (hB : B.Nondegenerate) :
    (homogLogDerDim K (Fin ℓ) A m n : ℤ) =
      (Module.finrank K (LinearMap.ker (sigmaMap A m n B)) : ℤ) +
        (ℓ : ℤ) * (Nat.choose (n + ℓ - 1) (ℓ - 1) : ℤ) -
        ∑ H ∈ A, ((Nat.choose (n + ℓ - 1) (ℓ - 1) : ℤ) -
          (Nat.choose (n - m H + ℓ - 1) (ℓ - 1) : ℤ)) := by
  classical
  have hrk_psi := LinearMap.finrank_range_add_finrank_ker (psiHomogMap A m n)
  rw [finrank_ker_psiHomogMap_eq A m n hn, finrank_homogDerivSubmodule K ℓ n hℓ] at hrk_psi
  have hrk_sig := LinearMap.finrank_range_add_finrank_ker (sigmaMap A m n B)
  have hdom_sig : Module.finrank K
      (∀ H : A, leftOrthogonal B (homogMulIdealSubmodule K (Fin ℓ) H.1.rep (m H.1) n)) =
      ∑ H ∈ A, (Nat.choose (n + ℓ - 1) (ℓ - 1) - Nat.choose (n - m H + ℓ - 1) (ℓ - 1)) := by
    rw [Module.finrank_pi_fintype]
    have hterm : ∀ H : A, Module.finrank K
        (leftOrthogonal B (homogMulIdealSubmodule K (Fin ℓ) H.1.rep (m H.1) n)) =
        Nat.choose (n + ℓ - 1) (ℓ - 1) - Nat.choose (n - m H.1 + ℓ - 1) (ℓ - 1) := fun H ↦ by
      rw [← (perpendicularComplementEquiv hB
          (homogMulIdealSubmodule K (Fin ℓ) H.1.rep (m H.1) n)).finrank_eq,
        Subspace.dual_finrank_eq,
        finrank_quot_homogMulIdealSubmodule K ℓ hℓ H.1.rep_ne_zero (hn H.1 H.2)]
    rw [Finset.sum_congr rfl fun H _ ↦ hterm H]
    exact Finset.sum_coe_sort A
      (fun H ↦ Nat.choose (n + ℓ - 1) (ℓ - 1) - Nat.choose (n - m H + ℓ - 1) (ℓ - 1))
  rw [finrank_range_sigmaMap A m n hB, hdom_sig] at hrk_sig
  have hle : ∀ H ∈ A, Nat.choose (n - m H + ℓ - 1) (ℓ - 1) ≤ Nat.choose (n + ℓ - 1) (ℓ - 1) :=
    fun H hH ↦ Nat.choose_le_choose (ℓ - 1) (by have := hn H hH; omega)
  have hsum_cast : (∑ H ∈ A, (Nat.choose (n + ℓ - 1) (ℓ - 1) -
      Nat.choose (n - m H + ℓ - 1) (ℓ - 1)) : ℕ) =
      ∑ H ∈ A, ((Nat.choose (n + ℓ - 1) (ℓ - 1) : ℤ) -
        (Nat.choose (n - m H + ℓ - 1) (ℓ - 1) : ℤ)) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun H hH ↦ Nat.cast_sub (hle H hH)
  omega

/-- Specialization of the dimension formula to `ℓ = 2`:
`dim_K D(A, m)_n = dim_K ker σ + (2 * (n + 1) - |m|)` (integer form). -/
theorem homogLogDerDim_dimTwo_eq_int (K : Type*) [Field K]
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (m : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    (n : ℕ) (hn : ∀ H ∈ A, m H ≤ n)
    {B : LinearMap.BilinForm K (homogeneousSubmodule (Fin 2) K n)} (hB : B.Nondegenerate) :
    (homogLogDerDim K (Fin 2) A m n : ℤ) =
      (Module.finrank K (LinearMap.ker (sigmaMap A m n B)) : ℤ) +
        (2 * ((n : ℤ) + 1) - ((∑ H ∈ A, m H : ℕ) : ℤ)) := by
  have h := homogLogDerDim_eq_of_sigmaMap K 2 (by omega) A m n hn hB
  have h21 : (2 - 1 : ℕ) = 1 := rfl
  rw [h21] at h
  simp only [Nat.choose_one_right, Nat.cast_ofNat] at h
  have hsum : ∑ H ∈ A, (((n + 2 - 1 : ℕ) : ℤ) - ((n - m H + 2 - 1 : ℕ) : ℤ)) =
      ((∑ H ∈ A, m H : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun H hH ↦ ?_
    have hm : m H ≤ n := hn H hH
    omega
  rw [h, hsum, show n + 2 - 1 = n + 1 by omega, Nat.cast_add, Nat.cast_one]
  ring

/-- Natural-number specialization of the dimension formula for `ℓ = 2` when `|m| ≤ 2 * (n + 1)`. -/
theorem homogLogDerDim_dimTwo_eq (K : Type*) [Field K]
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (m : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    (n : ℕ) (hn : ∀ H ∈ A, m H ≤ n) (hsum : ∑ H ∈ A, m H ≤ 2 * (n + 1))
    {B : LinearMap.BilinForm K (homogeneousSubmodule (Fin 2) K n)} (hB : B.Nondegenerate) :
    homogLogDerDim K (Fin 2) A m n =
      Module.finrank K (LinearMap.ker (sigmaMap A m n B)) + (2 * (n + 1) - ∑ H ∈ A, m H) := by
  have hint := homogLogDerDim_dimTwo_eq_int K A m n hn hB
  omega

end Papers.arxiv_2610_36547
