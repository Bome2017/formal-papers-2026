module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Jiefeng Liu, Liwen
   Zhang, "Hyper relative differential operators on Lie algebras", arXiv:2604.18927,
   https://arxiv.org/abs/2604.18927v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2604_18927.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hessian Structures on Low-Dimensional Pre-Lie Algebras

Formalization of the low-dimensional pre-Lie algebra examples and Hessian structure computations in
Section 2 of Sofiane Bouarroudj, Jiefeng Liu, and Liwen Zhang, *Hyper relative differential
operators on Lie algebras*, `arXiv:2604.18927v1`, proved under standard Lean axioms:

1. **Two-dimensional left pre-Lie algebra $I_2$ (`PreLieI2`)**:
   Defined by $e_1 \cdot e_1 = 2 e_1$, $e_1 \cdot e_2 = e_2$, $e_2 \cdot e_2 = e_1$. Over every
   field $K$ of characteristic not $2$ (in particular $K = \mathbb{R}$), `PreLieI2 K` is a
   $2$-dimensional non-abelian left pre-Lie algebra admitting the Hessian structure
   $\mathscr{B} = 2 e_1^* \otimes e_1^* + e_2^* \otimes e_2^*$ (`preLieI2HessianForm`).
2. **Four-dimensional left pre-Lie algebra $I_4$ (`PreLieI4`)**:
   Defined by $e_1 \cdot e_1 = 2 e_1$, $e_1 \cdot e_j = e_j$, and $e_j \cdot e_j = e_1$ for
   $j = 2, 3, 4$, admitting the Hessian structure
   $\mathscr{B} = 2 e_1^* \otimes e_1^* + e_2^* \otimes e_2^* + e_3^* \otimes e_3^* +
   e_4^* \otimes e_4^*$ (`preLieI4HessianForm`) over every field of characteristic not $2$.
3. **Four-dimensional left pre-Lie algebra $B_4$ (`PreLieB4`)**:
   Defined by $e_1 \cdot e_2 = e_2 \cdot e_1 = e_4$, $e_2 \cdot e_3 = 2 e_1$,
   $e_3 \cdot e_2 = e_1$, $e_4 \cdot e_2 = -e_2$, $e_4 \cdot e_3 = e_3$, $e_4 \cdot e_4 = -e_4$;
   proved to admit no Hessian structure over any field of characteristic not $2$
   (`not_isHessianStructure_preLieB4`).
4. **Four-dimensional left pre-Lie algebra family $A_4(\alpha_1, \alpha_2)$ (`PreLieA4`)**:
   Defined with $\alpha_3 = \alpha_1 / 2$ and $\alpha_4 = \alpha_1 - \alpha_2$; the symmetric
   bilinear form $\mathscr{B} = \alpha_1 e_1^* \otimes e_1^* + e_2^* \otimes e_4^* +
   e_4^* \otimes e_2^* + e_3^* \otimes e_3^*$ (`preLieA4HessianForm`) is a Hessian structure if
   and only if $\alpha_1 \neq 0$ (`isHessianStructure_preLieA4_iff`).

## Main declarations

- `Papers.arxiv_2604_18927.PreLieI2`, `preLieI2HessianForm`,
  `isHessianStructure_preLieI2HessianForm`, `exists_two_dim_real_preLie_hessian`
- `Papers.arxiv_2604_18927.PreLieI4`, `preLieI4HessianForm`,
  `isHessianStructure_preLieI4HessianForm`, `isHessianStructure_preLieI4HessianForm_real`
- `Papers.arxiv_2604_18927.PreLieB4`, `not_isHessianStructure_preLieB4`,
  `not_isHessianStructure_preLieB4_real`
- `Papers.arxiv_2604_18927.PreLieA4`, `preLieA4HessianForm`,
  `isHessianStructure_preLieA4_iff`, `isHessianStructure_preLieA4_real`

## Source correspondence

Formalizes compiled Example 2.4(i)–(iv) (lines 369–396) of
`Hyper-differential-operators0120-2.tex` (`arXiv:2604.18927v1`).

## Formalization Notes

Compiled Example 2.4(i) (line 371) states that none of the two-dimensional pre-Lie algebras
classified by Burde admits a Hessian structure. In fact, the $2$-dimensional simple pre-Lie
algebra $I_2$ ($e_1 \cdot e_1 = 2 e_1$, $e_1 \cdot e_2 = e_2$, $e_2 \cdot e_2 = e_1$) over
$\mathbb{R}$ admits the Hessian structure
$\mathscr{B} = 2 e_1^* \otimes e_1^* + e_2^* \otimes e_2^*$ (`exists_two_dim_real_preLie_hessian`),
the $n = 2$ member of the same $I_n$ family as $I_4$ in Example 2.4(ii). Also in Example 2.4(iv)
(lines 387–394), nondegeneracy of $\mathscr{B}$ holds sharply if and only if $\alpha_1 \neq 0$
(`isHessianStructure_preLieA4_iff`).
-/

public section

namespace Papers.arxiv_2604_18927

/-! ### Internal Coordinate and Bilinear-Form Helpers -/

section Helpers

private def vec2 {α : Type*} (a₀ a₁ : α) : Fin 2 → α := ![a₀, a₁]

@[simp] private lemma vec2_0 {α : Type*} (a₀ a₁ : α) : vec2 a₀ a₁ 0 = a₀ := rfl
@[simp] private lemma vec2_1 {α : Type*} (a₀ a₁ : α) : vec2 a₀ a₁ 1 = a₁ := rfl

private lemma fin2_ext {α : Type*} {u v : Fin 2 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma sum_fin2 {R : Type*} [AddCommMonoid R] (f : Fin 2 → R) :
    (∑ i : Fin 2, f i) = f 0 + f 1 :=
  Fin.sum_univ_two f

private def vec4 {α : Type*} (a₀ a₁ a₂ a₃ : α) : Fin 4 → α := ![a₀, a₁, a₂, a₃]

@[simp] private lemma vec4_0 {α : Type*} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 0 = a₀ := rfl
@[simp] private lemma vec4_1 {α : Type*} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 1 = a₁ := rfl
@[simp] private lemma vec4_2 {α : Type*} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 2 = a₂ := rfl
@[simp] private lemma vec4_3 {α : Type*} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 3 = a₃ := rfl

private lemma fin4_ext {α : Type*} {u v : Fin 4 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma sum_fin4 {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) :
    (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_four]

private def dualEquivVec {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {n : ℕ}
    (eA : A ≃ₗ[R] (Fin n → R)) : (Fin n → R) ≃ₗ[R] Module.Dual R A where
  toFun u :=
    { toFun := fun y ↦ ∑ j : Fin n, u j * eA y j
      map_add' := fun y z ↦ by
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  invFun ξ j := ξ (eA.symm (Pi.single j 1))
  left_inv u := by
    ext j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  right_inv ξ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hy : y = ∑ j : Fin n, eA y j • eA.symm (Pi.single j 1) := by
      apply eA.injective
      rw [map_sum]
      ext k
      simp only [map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    conv_rhs => rw [hy, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  map_add' u v := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      LinearMap.add_apply]
  map_smul' r u := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private def bilinOfEnd {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {n : ℕ}
    (eA : A ≃ₗ[R] (Fin n → R)) (M : Module.End R (Fin n → R)) : LinearMap.BilinForm R A :=
  LinearMap.mk₂ R (fun x y ↦ ∑ j : Fin n, M (eA x) j * eA y j)
    (fun x₁ x₂ y ↦ by
      simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r x y ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring)
    (fun x y₁ y₂ ↦ by
      simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun r x y ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring)

@[simp] private lemma bilinOfEnd_apply {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {n : ℕ} (eA : A ≃ₗ[R] (Fin n → R)) (M : Module.End R (Fin n → R)) (x y : A) :
    bilinOfEnd eA M x y = ∑ j : Fin n, M (eA x) j * eA y j := by
  simp [bilinOfEnd]

private def sympEquivOfAuto {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {n : ℕ}
    (eA : A ≃ₗ[R] (Fin n → R)) (φ : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    A ≃ₗ[R] Module.Dual R A :=
  eA.trans (φ.trans (dualEquivVec eA))

private lemma separatingLeft_bilinOfAuto {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {n : ℕ} (eA : A ≃ₗ[R] (Fin n → R)) (φ : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    (bilinOfEnd eA φ.toLinearMap).SeparatingLeft := by
  intro x hx
  apply (sympEquivOfAuto eA φ).injective
  rw [map_zero]
  ext y
  simpa [sympEquivOfAuto, dualEquivVec] using hx y

private lemma nondegenerate_bilinOfAuto_of_isSymm {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] {n : ℕ} (eA : A ≃ₗ[R] (Fin n → R)) (φ : (Fin n → R) ≃ₗ[R] (Fin n → R))
    (hsymm : (bilinOfEnd eA φ.toLinearMap).IsSymm) :
    (bilinOfEnd eA φ.toLinearMap).Nondegenerate := by
  have hsep := separatingLeft_bilinOfAuto eA φ
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ (hsymm.eq y x).trans (hy x)⟩

end Helpers

/-! ### 1. Example 2.4(i) Counterexample: $2$-Dimensional Pre-Lie Algebra $I_2$ -/

section PreLieI2

/-- Bilinear multiplication of the $2$-dimensional left pre-Lie algebra $I_2$ defined by
$e_1 \cdot e_1 = 2 e_1$, $e_1 \cdot e_2 = e_2$, $e_2 \cdot e_2 = e_1$. -/
def preLieI2Mul (R : Type*) [CommRing R] : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  LinearMap.mk₂ R (fun u v ↦ vec2 (2 * u 0 * v 0 + u 1 * v 1) (u 0 * v 1))
    (fun _ _ _ ↦ by refine fin2_ext ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin2_ext ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin2_ext ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin2_ext ?_ ?_ <;> simp <;> ring)

/-- First coordinate of `preLieI2Mul`. -/
@[simp, grind =]
theorem preLieI2Mul_apply_zero {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    preLieI2Mul R u v 0 = 2 * u 0 * v 0 + u 1 * v 1 := by
  simp [preLieI2Mul]

/-- Second coordinate of `preLieI2Mul`. -/
@[simp, grind =]
theorem preLieI2Mul_apply_one {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    preLieI2Mul R u v 1 = u 0 * v 1 := by
  simp [preLieI2Mul]

/-- `preLieI2Mul` is left-symmetric over every commutative ring. -/
theorem isLeftSymmetric_preLieI2Mul (R : Type*) [CommRing R] :
    LinearMap.IsLeftSymmetric (preLieI2Mul R) := by
  intro u v w
  refine fin2_ext ?_ ?_ <;> simp [LinearMap.mulAssociator_apply] <;> ring

/-- The $2$-dimensional left pre-Lie algebra $I_2$ over $R$. -/
abbrev PreLieI2 (R : Type*) [CommRing R] := LinearMap.BilinAlg (preLieI2Mul R)

/-- `LeftPreLieRing` instance on `PreLieI2 R`. -/
instance instLeftPreLieRingPreLieI2 (R : Type*) [CommRing R] : LeftPreLieRing (PreLieI2 R) :=
  LinearMap.BilinAlg.leftPreLieRing (isLeftSymmetric_preLieI2Mul R)

/-- `LeftPreLieAlgebra` instance on `PreLieI2 R`. -/
instance instLeftPreLieAlgebraPreLieI2 (R : Type*) [CommRing R] :
    LeftPreLieAlgebra R (PreLieI2 R) :=
  LinearMap.BilinAlg.leftPreLieAlgebra (isLeftSymmetric_preLieI2Mul R)

/-- `FiniteDimensional` instance on `PreLieI2 K`. -/
instance instFiniteDimensionalPreLieI2 (K : Type*) [Field K] :
    FiniteDimensional K (PreLieI2 K) :=
  Module.Finite.equiv (LinearMap.toBilinAlg (preLieI2Mul K))

/-- `PreLieI2 K` has dimension $2$ over $K$. -/
theorem finrank_preLieI2 (K : Type*) [Field K] : Module.finrank K (PreLieI2 K) = 2 := by
  rw [← (LinearMap.toBilinAlg (preLieI2Mul K)).finrank_eq, Module.finrank_fin_fun]

/-- `PreLieI2 R` has non-abelian sub-adjacent Lie algebra over any nontrivial ring. -/
theorem not_isLieAbelian_preLieI2 (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLieAbelian (PreLieI2 R) := by
  intro hab
  let e0 : PreLieI2 R := ⟨vec2 1 0⟩
  let e1 : PreLieI2 R := ⟨vec2 0 1⟩
  have h := LieModule.IsTrivial.trivial (L := PreLieI2 R) (M := PreLieI2 R) e0 e1
  have hbr : ⁅e0, e1⁆ = e0 * e1 - e1 * e0 := rfl
  rw [hbr] at h
  have h1 := congrArg (fun x : PreLieI2 R ↦ x.val 1) h
  simp [e0, e1] at h1

private def preLieI2HessAuto (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) where
  toFun u := vec2 (2 * u 0) (u 1)
  invFun w := vec2 (w 0 / 2) (w 1)
  left_inv u := by refine fin2_ext ?_ ?_ <;> simp [h2]
  right_inv w := by refine fin2_ext (by simp [mul_div_cancel₀, h2]) (by simp)
  map_add' _ _ := by refine fin2_ext (by simp; ring) (by simp)
  map_smul' _ _ := by refine fin2_ext (by simp; ring) (by simp)

/-- The symmetric bilinear form $\mathscr{B} = 2 e_1^* \otimes e_1^* + e_2^* \otimes e_2^*$ on
`PreLieI2 R`. -/
def preLieI2HessianForm (R : Type*) [CommRing R] : LinearMap.BilinForm R (PreLieI2 R) :=
  LinearMap.mk₂ R (fun x y ↦ 2 * x.val 0 * y.val 0 + x.val 1 * y.val 1)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

/-- Definitional unfolding of `preLieI2HessianForm`. -/
theorem preLieI2HessianForm_def (R : Type*) [CommRing R] (x y : PreLieI2 R) :
    preLieI2HessianForm R x y = 2 * x.val 0 * y.val 0 + x.val 1 * y.val 1 := by
  simp [preLieI2HessianForm]

/-- Pointwise evaluation of `preLieI2HessianForm`. -/
@[simp, grind =]
theorem preLieI2HessianForm_apply {R : Type*} [CommRing R] (x y : PreLieI2 R) :
    preLieI2HessianForm R x y = 2 * x.val 0 * y.val 0 + x.val 1 * y.val 1 :=
  preLieI2HessianForm_def R x y

/-- Over any field $K$ with $(2 : K) \neq 0$, `preLieI2HessianForm K` is a Hessian structure on
the $2$-dimensional left pre-Lie algebra `PreLieI2 K`. -/
theorem isHessianStructure_preLieI2HessianForm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsHessianStructure (preLieI2HessianForm K) := by
  have heq : preLieI2HessianForm K =
      bilinOfEnd (LinearMap.ofBilinAlg (preLieI2Mul K)) (preLieI2HessAuto K h2).toLinearMap := by
    ext x y
    simp [preLieI2HessAuto]
  have hsymm : (preLieI2HessianForm K).IsSymm :=
    ⟨fun x y ↦ by simp only [preLieI2HessianForm_apply]; ring⟩
  refine ⟨hsymm, heq ▸ nondegenerate_bilinOfAuto_of_isSymm _ _ (heq ▸ hsymm), fun x y z ↦ ?_⟩
  simp only [preLieI2HessianForm_apply, LinearMap.BilinAlg.mul_val, preLieI2Mul_apply_zero,
    preLieI2Mul_apply_one]
  ring

/-- The $2$-dimensional real pre-Lie algebra `PreLieI2 ℝ` is non-abelian and admits the Hessian
structure `preLieI2HessianForm ℝ`. -/
theorem exists_two_dim_real_preLie_hessian :
    Module.finrank ℝ (PreLieI2 ℝ) = 2 ∧
      ¬ IsLieAbelian (PreLieI2 ℝ) ∧
      IsHessianStructure (preLieI2HessianForm ℝ) :=
  ⟨finrank_preLieI2 ℝ, not_isLieAbelian_preLieI2 ℝ,
    isHessianStructure_preLieI2HessianForm two_ne_zero⟩

end PreLieI2

/-! ### 2. Example 2.4(ii): $4$-Dimensional Pre-Lie Algebra $I_4$ -/

section PreLieI4

/-- Bilinear multiplication of the $4$-dimensional left pre-Lie algebra $I_4$ defined by
$e_1 \cdot e_1 = 2 e_1$, $e_1 \cdot e_j = e_j$, and $e_j \cdot e_j = e_1$ for $j = 2, 3, 4$. -/
def preLieI4Mul (R : Type*) [CommRing R] : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R
    (fun u v ↦ vec4 (2 * u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3)
      (u 0 * v 1) (u 0 * v 2) (u 0 * v 3))
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)

/-- First coordinate of `preLieI4Mul`. -/
@[simp, grind =]
theorem preLieI4Mul_apply_zero {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    preLieI4Mul R u v 0 = 2 * u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [preLieI4Mul]

/-- Second coordinate of `preLieI4Mul`. -/
@[simp, grind =]
theorem preLieI4Mul_apply_one {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    preLieI4Mul R u v 1 = u 0 * v 1 := by
  simp [preLieI4Mul]

/-- Third coordinate of `preLieI4Mul`. -/
@[simp, grind =]
theorem preLieI4Mul_apply_two {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    preLieI4Mul R u v 2 = u 0 * v 2 := by
  simp [preLieI4Mul]

/-- Fourth coordinate of `preLieI4Mul`. -/
@[simp, grind =]
theorem preLieI4Mul_apply_three {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    preLieI4Mul R u v 3 = u 0 * v 3 := by
  simp [preLieI4Mul]

/-- `preLieI4Mul` is left-symmetric over every commutative ring. -/
theorem isLeftSymmetric_preLieI4Mul (R : Type*) [CommRing R] :
    LinearMap.IsLeftSymmetric (preLieI4Mul R) := by
  intro u v w
  refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [LinearMap.mulAssociator_apply] <;> ring

/-- The $4$-dimensional left pre-Lie algebra $I_4$ over $R$. -/
abbrev PreLieI4 (R : Type*) [CommRing R] := LinearMap.BilinAlg (preLieI4Mul R)

/-- `LeftPreLieRing` instance on `PreLieI4 R`. -/
instance instLeftPreLieRingPreLieI4 (R : Type*) [CommRing R] : LeftPreLieRing (PreLieI4 R) :=
  LinearMap.BilinAlg.leftPreLieRing (isLeftSymmetric_preLieI4Mul R)

/-- `LeftPreLieAlgebra` instance on `PreLieI4 R`. -/
instance instLeftPreLieAlgebraPreLieI4 (R : Type*) [CommRing R] :
    LeftPreLieAlgebra R (PreLieI4 R) :=
  LinearMap.BilinAlg.leftPreLieAlgebra (isLeftSymmetric_preLieI4Mul R)

/-- `FiniteDimensional` instance on `PreLieI4 K`. -/
instance instFiniteDimensionalPreLieI4 (K : Type*) [Field K] :
    FiniteDimensional K (PreLieI4 K) :=
  Module.Finite.equiv (LinearMap.toBilinAlg (preLieI4Mul K))

/-- `PreLieI4 K` has dimension $4$ over $K$. -/
theorem finrank_preLieI4 (K : Type*) [Field K] : Module.finrank K (PreLieI4 K) = 4 := by
  rw [← (LinearMap.toBilinAlg (preLieI4Mul K)).finrank_eq, Module.finrank_fin_fun]

/-- `PreLieI4 R` has non-abelian sub-adjacent Lie algebra over any nontrivial ring. -/
theorem not_isLieAbelian_preLieI4 (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLieAbelian (PreLieI4 R) := by
  intro hab
  let e0 : PreLieI4 R := ⟨vec4 1 0 0 0⟩
  let e1 : PreLieI4 R := ⟨vec4 0 1 0 0⟩
  have h := LieModule.IsTrivial.trivial (L := PreLieI4 R) (M := PreLieI4 R) e0 e1
  have hbr : ⁅e0, e1⁆ = e0 * e1 - e1 * e0 := rfl
  rw [hbr] at h
  have h1 := congrArg (fun x : PreLieI4 R ↦ x.val 1) h
  simp [e0, e1] at h1

private def preLieI4HessAuto (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) where
  toFun u := vec4 (2 * u 0) (u 1) (u 2) (u 3)
  invFun w := vec4 (w 0 / 2) (w 1) (w 2) (w 3)
  left_inv u := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [h2]
  right_inv w := by
    refine fin4_ext (by simp [mul_div_cancel₀, h2]) (by simp) (by simp) (by simp)
  map_add' _ _ := by refine fin4_ext (by simp; ring) (by simp) (by simp) (by simp)
  map_smul' _ _ := by refine fin4_ext (by simp; ring) (by simp) (by simp) (by simp)

/-- The Hessian bilinear form
$\mathscr{B} = 2 e_1^* \otimes e_1^* + e_2^* \otimes e_2^* + e_3^* \otimes e_3^* +
e_4^* \otimes e_4^*$ on `PreLieI4 R`. -/
def preLieI4HessianForm (R : Type*) [CommRing R] : LinearMap.BilinForm R (PreLieI4 R) :=
  LinearMap.mk₂ R
    (fun x y ↦ 2 * x.val 0 * y.val 0 + x.val 1 * y.val 1 + x.val 2 * y.val 2 + x.val 3 * y.val 3)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

/-- Definitional unfolding of `preLieI4HessianForm`. -/
theorem preLieI4HessianForm_def (R : Type*) [CommRing R] (x y : PreLieI4 R) :
    preLieI4HessianForm R x y =
      2 * x.val 0 * y.val 0 + x.val 1 * y.val 1 + x.val 2 * y.val 2 + x.val 3 * y.val 3 := by
  simp [preLieI4HessianForm]

/-- Pointwise evaluation of `preLieI4HessianForm`. -/
@[simp, grind =]
theorem preLieI4HessianForm_apply {R : Type*} [CommRing R] (x y : PreLieI4 R) :
    preLieI4HessianForm R x y =
      2 * x.val 0 * y.val 0 + x.val 1 * y.val 1 + x.val 2 * y.val 2 + x.val 3 * y.val 3 :=
  preLieI4HessianForm_def R x y

/-- Over any field $K$ with $(2 : K) \neq 0$, `preLieI4HessianForm K` is a Hessian structure on
`PreLieI4 K`. -/
theorem isHessianStructure_preLieI4HessianForm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsHessianStructure (preLieI4HessianForm K) := by
  have heq : preLieI4HessianForm K =
      bilinOfEnd (LinearMap.ofBilinAlg (preLieI4Mul K)) (preLieI4HessAuto K h2).toLinearMap := by
    ext x y
    simp [preLieI4HessAuto, sum_fin4]
  have hsymm : (preLieI4HessianForm K).IsSymm :=
    ⟨fun x y ↦ by simp only [preLieI4HessianForm_apply]; ring⟩
  refine ⟨hsymm, heq ▸ nondegenerate_bilinOfAuto_of_isSymm _ _ (heq ▸ hsymm), fun x y z ↦ ?_⟩
  simp only [preLieI4HessianForm_apply, LinearMap.BilinAlg.mul_val, preLieI4Mul_apply_zero,
    preLieI4Mul_apply_one, preLieI4Mul_apply_two, preLieI4Mul_apply_three]
  ring

/-- Specialization to $\mathbb{R}$: `preLieI4HessianForm ℝ` is a Hessian structure on `PreLieI4 ℝ`.
-/
theorem isHessianStructure_preLieI4HessianForm_real :
    IsHessianStructure (preLieI4HessianForm ℝ) :=
  isHessianStructure_preLieI4HessianForm two_ne_zero

end PreLieI4

/-! ### 3. Example 2.4(iii): $4$-Dimensional Pre-Lie Algebra $B_4$ -/

section PreLieB4

/-- Bilinear multiplication of the $4$-dimensional left pre-Lie algebra $B_4$ defined by
$e_1 \cdot e_2 = e_2 \cdot e_1 = e_4$, $e_2 \cdot e_3 = 2 e_1$, $e_3 \cdot e_2 = e_1$,
$e_4 \cdot e_2 = -e_2$, $e_4 \cdot e_3 = e_3$, $e_4 \cdot e_4 = -e_4$. -/
def preLieB4Mul (R : Type*) [CommRing R] : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R
    (fun u v ↦ vec4 (2 * u 1 * v 2 + u 2 * v 1) (-u 3 * v 1) (u 3 * v 2)
      (u 0 * v 1 + u 1 * v 0 - u 3 * v 3))
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)

/-- First coordinate of `preLieB4Mul`. -/
@[simp, grind =]
theorem preLieB4Mul_apply_zero {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    preLieB4Mul R u v 0 = 2 * u 1 * v 2 + u 2 * v 1 := by
  simp [preLieB4Mul]

/-- Second coordinate of `preLieB4Mul`. -/
@[simp, grind =]
theorem preLieB4Mul_apply_one {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    preLieB4Mul R u v 1 = -u 3 * v 1 := by
  simp [preLieB4Mul]

/-- Third coordinate of `preLieB4Mul`. -/
@[simp, grind =]
theorem preLieB4Mul_apply_two {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    preLieB4Mul R u v 2 = u 3 * v 2 := by
  simp [preLieB4Mul]

/-- Fourth coordinate of `preLieB4Mul`. -/
@[simp, grind =]
theorem preLieB4Mul_apply_three {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    preLieB4Mul R u v 3 = u 0 * v 1 + u 1 * v 0 - u 3 * v 3 := by
  simp [preLieB4Mul]

/-- `preLieB4Mul` is left-symmetric over every commutative ring. -/
theorem isLeftSymmetric_preLieB4Mul (R : Type*) [CommRing R] :
    LinearMap.IsLeftSymmetric (preLieB4Mul R) := by
  intro u v w
  refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [LinearMap.mulAssociator_apply] <;> ring

/-- The $4$-dimensional left pre-Lie algebra $B_4$ over $R$. -/
abbrev PreLieB4 (R : Type*) [CommRing R] := LinearMap.BilinAlg (preLieB4Mul R)

/-- `LeftPreLieRing` instance on `PreLieB4 R`. -/
instance instLeftPreLieRingPreLieB4 (R : Type*) [CommRing R] : LeftPreLieRing (PreLieB4 R) :=
  LinearMap.BilinAlg.leftPreLieRing (isLeftSymmetric_preLieB4Mul R)

/-- `LeftPreLieAlgebra` instance on `PreLieB4 R`. -/
instance instLeftPreLieAlgebraPreLieB4 (R : Type*) [CommRing R] :
    LeftPreLieAlgebra R (PreLieB4 R) :=
  LinearMap.BilinAlg.leftPreLieAlgebra (isLeftSymmetric_preLieB4Mul R)

/-- `FiniteDimensional` instance on `PreLieB4 K`. -/
instance instFiniteDimensionalPreLieB4 (K : Type*) [Field K] :
    FiniteDimensional K (PreLieB4 K) :=
  Module.Finite.equiv (LinearMap.toBilinAlg (preLieB4Mul K))

/-- `PreLieB4 K` has dimension $4$ over $K$. -/
theorem finrank_preLieB4 (K : Type*) [Field K] : Module.finrank K (PreLieB4 K) = 4 := by
  rw [← (LinearMap.toBilinAlg (preLieB4Mul K)).finrank_eq, Module.finrank_fin_fun]

/-- `PreLieB4 R` has non-abelian sub-adjacent Lie algebra over any nontrivial ring. -/
theorem not_isLieAbelian_preLieB4 (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLieAbelian (PreLieB4 R) := by
  intro hab
  let e3 : PreLieB4 R := ⟨vec4 0 0 0 1⟩
  let e2 : PreLieB4 R := ⟨vec4 0 0 1 0⟩
  have h := LieModule.IsTrivial.trivial (L := PreLieB4 R) (M := PreLieB4 R) e3 e2
  have hbr : ⁅e3, e2⁆ = e3 * e2 - e2 * e3 := rfl
  rw [hbr] at h
  have h2 := congrArg (fun x : PreLieB4 R ↦ x.val 2) h
  simp [e3, e2] at h2

/-- Over any field $K$ with $(2 : K) \neq 0$, `PreLieB4 K` admits no Hessian structure. -/
theorem not_isHessianStructure_preLieB4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (B : LinearMap.BilinForm K (PreLieB4 K)) : ¬ IsHessianStructure B := by
  rintro ⟨hsymm, hnd, hcoc⟩
  let e0 : PreLieB4 K := ⟨vec4 1 0 0 0⟩
  let e1 : PreLieB4 K := ⟨vec4 0 1 0 0⟩
  let e2 : PreLieB4 K := ⟨vec4 0 0 1 0⟩
  let e3 : PreLieB4 K := ⟨vec4 0 0 0 1⟩
  have hm_30 : e3 * e0 = 0 := by ext i; fin_cases i <;> simp [e3, e0]
  have hm_03 : e0 * e3 = 0 := by ext i; fin_cases i <;> simp [e0, e3]
  have hm_02 : e0 * e2 = 0 := by ext i; fin_cases i <;> simp [e0, e2]
  have hm_20 : e2 * e0 = 0 := by ext i; fin_cases i <;> simp [e2, e0]
  have hm_32 : e3 * e2 = e2 := by ext i; fin_cases i <;> simp [e3, e2]
  have hm_33 : e3 * e3 = -e3 := by ext i; fin_cases i <;> simp [e3]
  have hm_21 : e2 * e1 = e0 := by ext i; fin_cases i <;> simp [e2, e1, e0]
  have hm_01 : e0 * e1 = e3 := by ext i; fin_cases i <;> simp [e0, e1, e3]
  have hm_10 : e1 * e0 = e3 := by ext i; fin_cases i <;> simp [e1, e0, e3]
  have hm_12 : e1 * e2 = (2 : K) • e0 := by ext i; fin_cases i <;> simp [e1, e2, e0]
  have hm_22 : e2 * e2 = 0 := by ext i; fin_cases i <;> simp [e2]
  have hb02 : B e0 e2 = 0 := by
    have h := hcoc e3 e0 e2
    rw [hm_30, hm_03, hm_02, hm_32] at h
    simpa using h.symm
  have hb03 : B e0 e3 = 0 := by
    have h := hcoc e3 e0 e3
    rw [hm_30, hm_03, hm_33] at h
    simpa using h.symm
  have hb23_eq : B e2 e3 = B e0 e0 := by
    have h := hcoc e0 e2 e1
    rw [hm_02, hm_20, hm_21, hm_01] at h
    simpa using h.symm
  have hb00 : B e0 e0 = 0 := by
    have h := hcoc e1 e2 e0
    rw [hm_12, hm_20, hm_21, hm_10, map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero,
      sub_zero, hb23_eq] at h
    exact mul_eq_zero.mp (show (2 : K) * B e0 e0 = 0 by linear_combination h) |>.resolve_left h2
  have hb23 : B e2 e3 = 0 := hb23_eq.trans hb00
  have hb22 : B e2 e2 = 0 := by
    have h := hcoc e3 e2 e2
    rw [hm_32, hm_22] at h
    have h' : B e2 e2 - B e3 0 = B (e2 * e3) e2 - B e2 e2 := h
    have hm_23 : e2 * e3 = 0 := by ext i; fin_cases i <;> simp [e2, e3]
    rw [hm_23, map_zero, map_zero, LinearMap.zero_apply, sub_zero, zero_sub] at h'
    exact mul_eq_zero.mp (show (2 : K) * B e2 e2 = 0 by linear_combination h') |>.resolve_left h2
  have hexp (y : PreLieB4 K) :
      y = y.val 0 • e0 + y.val 1 • e1 + y.val 2 • e2 + y.val 3 • e3 := by
    ext i; fin_cases i <;> simp [e0, e1, e2, e3]
  by_cases hb01 : B e0 e1 = 0
  · have hrad : ∀ y : PreLieB4 K, B e0 y = 0 := fun y ↦ by
      rw [hexp y]
      simp [hb00, hb01, hb02, hb03]
    have he0 : e0 = 0 := hnd.1 e0 hrad
    have h1 : (1 : K) = 0 := congrArg (fun x : PreLieB4 K ↦ x.val 0) he0
    exact one_ne_zero h1
  · let v : PreLieB4 K := B e2 e1 • e0 - B e0 e1 • e2
    have hb20 : B e2 e0 = 0 := (hsymm.eq e2 e0).trans hb02
    have hrad : ∀ y : PreLieB4 K, B v y = 0 := fun y ↦ by
      rw [hexp y]
      simp only [v, map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hb00, hb02, hb03, hb20, hb22, hb23]
      ring
    have hv0 : v = 0 := hnd.1 v hrad
    have hv2 : -B e0 e1 = 0 := by
      simpa [v, e0, e2] using congrArg (fun x : PreLieB4 K ↦ x.val 2) hv0
    exact hb01 (neg_eq_zero.mp hv2)

/-- Specialization to $\mathbb{R}$: `PreLieB4 ℝ` admits no Hessian structure. -/
theorem not_isHessianStructure_preLieB4_real (B : LinearMap.BilinForm ℝ (PreLieB4 ℝ)) :
    ¬ IsHessianStructure B :=
  not_isHessianStructure_preLieB4 two_ne_zero B

end PreLieB4

/-! ### 4. Example 2.4(iv): $4$-Dimensional Pre-Lie Algebra Family $A_4(\alpha_1, \alpha_2)$ -/

section PreLieA4

/-- Bilinear multiplication of the $4$-dimensional pre-Lie algebra $A_4(\alpha_1, \alpha_2)$ with
$\alpha_3 = \alpha_1 / 2$ and $\alpha_4 = \alpha_1 - \alpha_2$. -/
def preLieA4Mul (K : Type*) [Field K] (α₁ α₂ : K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.mk₂ K
    (fun u v ↦ vec4 (α₁ * u 0 * v 0 + u 1 * v 3 + u 2 * v 2 + u 3 * v 1)
      (α₂ * u 0 * v 1) ((α₁ / 2) * u 0 * v 2) ((α₁ - α₂) * u 0 * v 3))
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)

/-- First coordinate of `preLieA4Mul`. -/
@[simp, grind =]
theorem preLieA4Mul_apply_zero {K : Type*} [Field K] (α₁ α₂ : K) (u v : Fin 4 → K) :
    preLieA4Mul K α₁ α₂ u v 0 = α₁ * u 0 * v 0 + u 1 * v 3 + u 2 * v 2 + u 3 * v 1 := by
  simp [preLieA4Mul]

/-- Second coordinate of `preLieA4Mul`. -/
@[simp, grind =]
theorem preLieA4Mul_apply_one {K : Type*} [Field K] (α₁ α₂ : K) (u v : Fin 4 → K) :
    preLieA4Mul K α₁ α₂ u v 1 = α₂ * u 0 * v 1 := by
  simp [preLieA4Mul]

/-- Third coordinate of `preLieA4Mul`. -/
@[simp, grind =]
theorem preLieA4Mul_apply_two {K : Type*} [Field K] (α₁ α₂ : K) (u v : Fin 4 → K) :
    preLieA4Mul K α₁ α₂ u v 2 = (α₁ / 2) * u 0 * v 2 := by
  simp [preLieA4Mul]

/-- Fourth coordinate of `preLieA4Mul`. -/
@[simp, grind =]
theorem preLieA4Mul_apply_three {K : Type*} [Field K] (α₁ α₂ : K) (u v : Fin 4 → K) :
    preLieA4Mul K α₁ α₂ u v 3 = (α₁ - α₂) * u 0 * v 3 := by
  simp [preLieA4Mul]

/-- Over any field $K$ with $(2 : K) \neq 0$, `preLieA4Mul K α₁ α₂` is left-symmetric. -/
theorem isLeftSymmetric_preLieA4Mul {K : Type*} [Field K] [NeZero (2 : K)] (α₁ α₂ : K) :
    LinearMap.IsLeftSymmetric (preLieA4Mul K α₁ α₂) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  intro u v w
  refine fin4_ext ?_ ?_ ?_ ?_
  · simp only [LinearMap.mulAssociator_apply, Pi.sub_apply, preLieA4Mul_apply_zero,
      preLieA4Mul_apply_one, preLieA4Mul_apply_two, preLieA4Mul_apply_three]
    field_simp
    ring
  · simp [LinearMap.mulAssociator_apply]; ring
  · simp [LinearMap.mulAssociator_apply]; ring
  · simp [LinearMap.mulAssociator_apply]; ring

/-- The $4$-dimensional left pre-Lie algebra $A_4(\alpha_1, \alpha_2)$ over $K$. -/
abbrev PreLieA4 (K : Type*) [Field K] (α₁ α₂ : K) := LinearMap.BilinAlg (preLieA4Mul K α₁ α₂)

/-- `LeftPreLieRing` instance on `PreLieA4 K α₁ α₂` when `(2 : K) ≠ 0`. -/
instance instLeftPreLieRingPreLieA4 (K : Type*) [Field K] [NeZero (2 : K)] (α₁ α₂ : K) :
    LeftPreLieRing (PreLieA4 K α₁ α₂) :=
  LinearMap.BilinAlg.leftPreLieRing (isLeftSymmetric_preLieA4Mul α₁ α₂)

/-- `LeftPreLieAlgebra` instance on `PreLieA4 K α₁ α₂` when `(2 : K) ≠ 0`. -/
instance instLeftPreLieAlgebraPreLieA4 (K : Type*) [Field K] [NeZero (2 : K)] (α₁ α₂ : K) :
    LeftPreLieAlgebra K (PreLieA4 K α₁ α₂) :=
  LinearMap.BilinAlg.leftPreLieAlgebra (isLeftSymmetric_preLieA4Mul α₁ α₂)

/-- `FiniteDimensional` instance on `PreLieA4 K α₁ α₂`. -/
instance instFiniteDimensionalPreLieA4 (K : Type*) [Field K] (α₁ α₂ : K) :
    FiniteDimensional K (PreLieA4 K α₁ α₂) :=
  Module.Finite.equiv (LinearMap.toBilinAlg (preLieA4Mul K α₁ α₂))

/-- `PreLieA4 K α₁ α₂` has dimension $4$ over $K$. -/
theorem finrank_preLieA4 (K : Type*) [Field K] (α₁ α₂ : K) :
    Module.finrank K (PreLieA4 K α₁ α₂) = 4 := by
  rw [← (LinearMap.toBilinAlg (preLieA4Mul K α₁ α₂)).finrank_eq, Module.finrank_fin_fun]

private def preLieA4HessAuto {K : Type*} [Field K] {α₁ : K} (hα₁ : α₁ ≠ 0) :
    (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) where
  toFun u := vec4 (α₁ * u 0) (u 3) (u 2) (u 1)
  invFun w := vec4 (w 0 / α₁) (w 3) (w 2) (w 1)
  left_inv u := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [hα₁]
  right_inv w := by
    refine fin4_ext (by simp [mul_div_cancel₀, hα₁]) (by simp) (by simp) (by simp)
  map_add' _ _ := by refine fin4_ext (by simp; ring) (by simp) (by simp) (by simp)
  map_smul' _ _ := by refine fin4_ext (by simp; ring) (by simp) (by simp) (by simp)

/-- Symmetric bilinear form $\mathscr{B} = \alpha_1 e_1^* \otimes e_1^* + e_2^* \otimes e_4^* +
e_4^* \otimes e_2^* + e_3^* \otimes e_3^*$ on `PreLieA4 K α₁ α₂`. -/
def preLieA4HessianForm (K : Type*) [Field K] (α₁ α₂ : K) :
    LinearMap.BilinForm K (PreLieA4 K α₁ α₂) :=
  LinearMap.mk₂ K
    (fun x y ↦ α₁ * x.val 0 * y.val 0 + x.val 1 * y.val 3 + x.val 3 * y.val 1 + x.val 2 * y.val 2)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

/-- Definitional unfolding of `preLieA4HessianForm`. -/
theorem preLieA4HessianForm_def (K : Type*) [Field K] (α₁ α₂ : K) (x y : PreLieA4 K α₁ α₂) :
    preLieA4HessianForm K α₁ α₂ x y =
      α₁ * x.val 0 * y.val 0 + x.val 1 * y.val 3 + x.val 3 * y.val 1 + x.val 2 * y.val 2 := by
  simp [preLieA4HessianForm]

/-- Pointwise evaluation of `preLieA4HessianForm`. -/
@[simp, grind =]
theorem preLieA4HessianForm_apply {K : Type*} [Field K] (α₁ α₂ : K) (x y : PreLieA4 K α₁ α₂) :
    preLieA4HessianForm K α₁ α₂ x y =
      α₁ * x.val 0 * y.val 0 + x.val 1 * y.val 3 + x.val 3 * y.val 1 + x.val 2 * y.val 2 :=
  preLieA4HessianForm_def K α₁ α₂ x y

/-- Over any field $K$ with $(2 : K) \neq 0$, `preLieA4HessianForm K α₁ α₂` is a Hessian structure
on `PreLieA4 K α₁ α₂` if and only if $\alpha_1 \neq 0$. -/
theorem isHessianStructure_preLieA4_iff {K : Type*} [Field K] [NeZero (2 : K)] (α₁ α₂ : K) :
    IsHessianStructure (preLieA4HessianForm K α₁ α₂) ↔ α₁ ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  constructor
  · rintro ⟨_, hnd, _⟩ rfl
    have he0 : (⟨vec4 1 0 0 0⟩ : PreLieA4 K 0 α₂) = 0 :=
      hnd.1 ⟨vec4 1 0 0 0⟩ fun y ↦ by simp
    exact one_ne_zero (congrArg (fun x : PreLieA4 K 0 α₂ ↦ x.val 0) he0)
  · intro hα₁
    have heq : preLieA4HessianForm K α₁ α₂ =
        bilinOfEnd (LinearMap.ofBilinAlg (preLieA4Mul K α₁ α₂))
          (preLieA4HessAuto hα₁).toLinearMap := by
      ext x y
      simp only [preLieA4HessianForm_apply, bilinOfEnd_apply, LinearMap.ofBilinAlg_apply,
        preLieA4HessAuto, LinearMap.coe_mk, AddHom.coe_mk, sum_fin4, vec4_0, vec4_1, vec4_2,
        vec4_3]
      ring
    have hsymm : (preLieA4HessianForm K α₁ α₂).IsSymm :=
      ⟨fun x y ↦ by simp only [preLieA4HessianForm_apply]; ring⟩
    refine ⟨hsymm, heq ▸ nondegenerate_bilinOfAuto_of_isSymm _ _ (heq ▸ hsymm), fun x y z ↦ ?_⟩
    simp only [preLieA4HessianForm_apply, LinearMap.BilinAlg.mul_val, preLieA4Mul_apply_zero,
      preLieA4Mul_apply_one, preLieA4Mul_apply_two, preLieA4Mul_apply_three]
    field_simp
    ring

/-- Specialization to $\mathbb{R}$: `preLieA4HessianForm ℝ α₁ α₂` is a Hessian structure whenever
$\alpha_1 \neq 0$. -/
theorem isHessianStructure_preLieA4_real {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) :
    IsHessianStructure (preLieA4HessianForm ℝ α₁ α₂) :=
  (isHessianStructure_preLieA4_iff α₁ α₂).mpr hα₁

end PreLieA4

end Papers.arxiv_2604_18927
