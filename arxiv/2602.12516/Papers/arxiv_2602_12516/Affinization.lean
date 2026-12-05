module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "Jacobi
   algebras and Jacobi Novikov-Poisson algebras", arXiv:2602.12516,
   https://arxiv.org/abs/2602.12516. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12516/README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2602_12516.Defs
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

/-!
# Affinization of Jacobi Novikov-Poisson Algebras and Section 2.3 Constructions

This module formalizes the relationships between Jacobi Novikov-Poisson algebras and Jacobi
algebras (Section 2.1, together with the Balinsky–Novikov affinization theorem in Section 1) and
all Section 2.3 constructions of Jacobi Novikov-Poisson algebras from known ones.

## Main declarations

- `laurentDeriv`, `laurentRightJNPA`, `isRightJacobiNovikovPoisson_laurentRightJNPA`,
  `isRightNovikov_laurentRightJNPA`: the Laurent polynomial derivative `d/dt` (bridging
  `LaurentPolynomial.derivative'`) and its right Jacobi Novikov-Poisson structure
  `T m ⋄ T n = m • T (m + n - 1)`.
- `tensorNovikovBracket`, `isLieBracket_tensorNovikovBracket`, `affCoeff`, `affBracket`,
  `isLieBracket_affBracket_iff`: general tensor-product Lie bracket of a Novikov algebra with a
  right Novikov algebra, and Theorem 1.1 (Balinsky–Novikov affinization characterization).
- `IsJacobiNovikovPoisson.isJacobiBracket_commBracket`,
  `IsJacobiNovikovPoisson.isTransposedPoissonBracket_commBracket`, `IsBilinDerivation`,
  `derivCommBracket`, `IsJacobiNovikovPoisson.isJacobiBracket_derivCommBracket`: Theorem 2.6(1),
  Remark 2.7, and Theorem 2.6(2).
- `IsUnitalCommAssoc`, `IsBilinJacobiAlg`, `IsBilinJNPA`, `affMul`,
  `isBilinJacobiAlg_aff_iff`: Theorem 2.8 (affinization characterization of Jacobi Novikov-Poisson
  algebras as Jacobi algebras on `A ⊗ k[t, t⁻¹]`) with bridges to `LinearMap.IsJacobiBracket` and
  `IsJacobiNovikovPoisson`.
- `isLieBracket_tensorJacobiBracket`, `isJacobiBracket_tensorJacobiBracket`: Theorem 2.9 (Jacobi
  algebra on the tensor product of a JNPA and a right JNPA).
- `tensorJNPA`, `isJacobiNovikovPoisson_tensorJNPA`, `IsJacobiNovikovPoisson.shiftMul`,
  `corollary_constr`, `polyDerivCirc`, `polyShiftCirc`, `not_isDiffNovikovPoisson_polyShiftCirc`,
  `IsJacobiNovikovPoisson.kantorProduct`, `IsRightJacobiNovikovPoisson.rightConformalDeform`,
  `Ex220Alg`, `ex220Circ`, `isUnit_ex220Alg_iff`, `isDiffNovikovPoisson_kantorProduct_ex220Circ`,
  `tensorUnits`, `tensorJacobiBracket_conformalDeform`: Propositions 2.14, 2.15, 2.18, 2.21,
  Corollary 2.16, Remark 2.19, and Examples 2.17, 2.20.

## Source correspondence

From `arXiv:2602.12516`
`Jacobi_algebras_and_Jacobi_Novikov_Poisson_algebras_Lu_Hong_Final_add.tex` (`arXiv:2602.12516`):
- Theorem 1.1 (`\label{thmm0}`, lines 316–321): `affBracket`,
  `isLieBracket_affBracket_iff`.
- Theorem 2.6(1)–(2) (`\label{com}`, lines 554–652) & Remark 2.7 (lines 654–656):
  `IsJacobiNovikovPoisson.isJacobiBracket_commBracket`,
  `IsJacobiNovikovPoisson.isTransposedPoissonBracket_commBracket`, `IsBilinDerivation`,
  `derivCommBracket`, `IsJacobiNovikovPoisson.isJacobiBracket_derivCommBracket`.
- Theorem 2.8 (`\label{affi1}`, lines 660–697): `IsUnitalCommAssoc`,
  `IsBilinJacobiAlg`, `IsBilinJNPA`, `affMul`, `isBilinJacobiAlg_aff_iff`.
- Laurent right JNPA (lines 701–704): `laurentDeriv`, `laurentRightJNPA`,
  `isRightJacobiNovikovPoisson_laurentRightJNPA`.
- Theorem 2.9 (`\label{affi2}`, lines 706–758):
  `isLieBracket_tensorJacobiBracket`, `isJacobiBracket_tensorJacobiBracket`.
- Proposition 2.14 (`\label{tensor}`, lines 993–1033): `tensorJNPA`,
  `isJacobiNovikovPoisson_tensorJNPA`.
- Proposition 2.15 (`\label{times}`, lines 1036–1075): `IsJacobiNovikovPoisson.shiftMul`.
- Corollary 2.16 (`\label{constr}`, lines 1077–1084): `corollary_constr`.
- Example 2.17 (lines 1085–1090): `polyDerivCirc`, `polyShiftCirc`,
  `isDiffNovikovPoisson_polyDerivCirc`, `isJacobiNovikovPoisson_polyShiftCirc`,
  `not_isDiffNovikovPoisson_polyShiftCirc`.
- Proposition 2.18 (`\label{a-star-b}`, lines 1091–1119) & Remark 2.19 (lines 1120–1124):
  `IsJacobiNovikovPoisson.kantorProduct`, `IsRightJacobiNovikovPoisson.rightConformalDeform`.
- Example 2.20 (lines 1175–1187): `Ex220Alg`, `ex220Circ`, `isJacobiNovikovPoisson_ex220Circ`,
  `not_isDiffNovikovPoisson_ex220Circ`, `isUnit_ex220Alg_iff`,
  `isDiffNovikovPoisson_kantorProduct_ex220Circ`.
- Proposition 2.21 (lines 1193–1218): `tensorUnits`, `tensorJacobiBracket_conformalDeform`.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2602_12516

/-! ### 1. Laurent Polynomial Derivative and Right JNPA -/

section LaurentRightJNPA

variable (R : Type*) [CommRing R]

/-- The formal derivative `d/dt : R[t, t⁻¹] → R[t, t⁻¹]` (via `LaurentPolynomial.derivative'`). -/
noncomputable def laurentDeriv : Derivation R (LaurentPolynomial R) (LaurentPolynomial R) :=
  LaurentPolynomial.derivative' R

/-- Definitional unfolding of `laurentDeriv`. -/
theorem laurentDeriv_def : laurentDeriv R = LaurentPolynomial.derivative' R := by
  rfl

/-- Evaluation of `laurentDeriv` on a monomial `T m`: `d/dt (T m) = m • T (m - 1)`. -/
@[simp]
theorem laurentDeriv_T (m : ℤ) :
    laurentDeriv R (LaurentPolynomial.T m) = (m : R) • LaurentPolynomial.T (m - 1) := by
  rw [laurentDeriv_def, LaurentPolynomial.derivative'_apply, LaurentPolynomial.derivative_T,
    LaurentPolynomial.smul_eq_C_mul, map_intCast]

/-- Evaluation of `laurentDeriv` on constants `C r`: `d/dt (C r) = 0`. -/
@[simp]
theorem laurentDeriv_C (r : R) : laurentDeriv R (LaurentPolynomial.C r) = 0 := by
  rw [laurentDeriv_def, LaurentPolynomial.derivative'_apply, LaurentPolynomial.derivative_C]

/-- The right Jacobi Novikov-Poisson product `f ⋄ g = (d/dt f) * g` on `LaurentPolynomial R`
(lines 701–704). -/
noncomputable def laurentRightJNPA :
    LaurentPolynomial R →ₗ[R] LaurentPolynomial R →ₗ[R] LaurentPolynomial R :=
  LinearMap.mk₂ R (fun f g ↦ laurentDeriv R f * g)
    (fun _ _ _ ↦ by rw [(laurentDeriv R).map_add, add_mul])
    (fun _ _ _ ↦ by rw [(laurentDeriv R).map_smul, smul_mul_assoc])
    (fun _ _ _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ mul_smul_comm _ _ _)

/-- Definitional unfolding of `laurentRightJNPA`. -/
theorem laurentRightJNPA_def (f g : LaurentPolynomial R) :
    laurentRightJNPA R f g = laurentDeriv R f * g := by
  rfl

/-- Pointwise evaluation of `laurentRightJNPA`. -/
@[simp]
theorem laurentRightJNPA_apply (f g : LaurentPolynomial R) :
    laurentRightJNPA R f g = laurentDeriv R f * g := by
  rfl

/-- Evaluation of `laurentRightJNPA` on Laurent monomials: `T m ⋄ T n = m • T (m + n - 1)`. -/
theorem laurentRightJNPA_T (m n : ℤ) :
    laurentRightJNPA R (LaurentPolynomial.T m) (LaurentPolynomial.T n) =
      (m : R) • LaurentPolynomial.T (m + n - 1) := by
  rw [laurentRightJNPA_apply, laurentDeriv_T, smul_mul_assoc, ← LaurentPolynomial.T_add]
  congr 2
  omega

/-- The flip of `laurentRightJNPA R` is `derivationJNPA (laurentDeriv R)`. -/
theorem laurentRightJNPA_flip :
    (laurentRightJNPA R).flip = derivationJNPA (laurentDeriv R) := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_
  rw [LinearMap.flip_apply, laurentRightJNPA_apply, derivationJNPA_apply, mul_comm]

/-- `(R[t, t⁻¹], ·, ⋄)` is a right Jacobi Novikov-Poisson algebra (lines 701–704). -/
theorem isRightJacobiNovikovPoisson_laurentRightJNPA :
    IsRightJacobiNovikovPoisson (laurentRightJNPA R) := by
  rw [isRightJacobiNovikovPoisson_def, laurentRightJNPA_flip]
  exact isJacobiNovikovPoisson_derivationJNPA (laurentDeriv R)

/-- `(R[t, t⁻¹], ⋄)` is a right Novikov algebra. -/
theorem isRightNovikov_laurentRightJNPA : IsRightNovikov (laurentRightJNPA R) :=
  ((isRightJacobiNovikovPoisson_iff _).mp (isRightJacobiNovikovPoisson_laurentRightJNPA R)).1

end LaurentRightJNPA

/-! ### 2. Tensor-Product Lie Bracket and Theorem 1.1 (Balinsky–Novikov) -/

section TensorNovikovLie

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The bilinear tensor bracket `[a₁ ⊗ a₂, b₁ ⊗ b₂] = (a₁ ∘ b₁) ⊗ (a₂ ⋄ b₂) - (b₁ ∘ a₁) ⊗ (b₂ ⋄ a₂)`
defined on `V ⊗[R] W` for arbitrary `R`-modules `V, W`. -/
def tensorNovikovBracket (circ : V →ₗ[R] V →ₗ[R] V) (diamond : W →ₗ[R] W →ₗ[R] W) :
    (V ⊗[R] W) →ₗ[R] (V ⊗[R] W) →ₗ[R] (V ⊗[R] W) :=
  TensorProduct.map₂ circ diamond - TensorProduct.map₂ circ.flip diamond.flip

/-- Definitional unfolding of `tensorNovikovBracket`. -/
theorem tensorNovikovBracket_def (circ : V →ₗ[R] V →ₗ[R] V) (diamond : W →ₗ[R] W →ₗ[R] W) :
    tensorNovikovBracket circ diamond =
      TensorProduct.map₂ circ diamond - TensorProduct.map₂ circ.flip diamond.flip := by
  rfl

/-- Evaluation of `tensorNovikovBracket` on pure tensors. -/
@[simp]
theorem tensorNovikovBracket_tmul (circ : V →ₗ[R] V →ₗ[R] V) (diamond : W →ₗ[R] W →ₗ[R] W)
    (a₁ b₁ : V) (a₂ b₂ : W) :
    tensorNovikovBracket circ diamond (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂) =
      circ a₁ b₁ ⊗ₜ[R] diamond a₂ b₂ - circ b₁ a₁ ⊗ₜ[R] diamond b₂ a₂ := by
  simp only [tensorNovikovBracket_def, LinearMap.sub_apply, TensorProduct.map₂_apply_tmul,
    TensorProduct.map_tmul, LinearMap.flip_apply]

private lemma tensorNovikovBracket_add_swap (circ : V →ₗ[R] V →ₗ[R] V)
    (diamond : W →ₗ[R] W →ₗ[R] W) (x y : V ⊗[R] W) :
    tensorNovikovBracket circ diamond x y + tensorNovikovBracket circ diamond y x = 0 := by
  refine TensorProduct.inductionOn x (fun a₁ a₂ ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · refine TensorProduct.inductionOn y (fun b₁ b₂ ↦ ?_) (fun y₁ y₂ hy₁ hy₂ ↦ ?_)
    · simp only [tensorNovikovBracket_tmul]; abel
    · simp only [map_add, LinearMap.add_apply]
      calc _ = (tensorNovikovBracket circ diamond (a₁ ⊗ₜ[R] a₂) y₁ +
            tensorNovikovBracket circ diamond y₁ (a₁ ⊗ₜ[R] a₂)) +
          (tensorNovikovBracket circ diamond (a₁ ⊗ₜ[R] a₂) y₂ +
            tensorNovikovBracket circ diamond y₂ (a₁ ⊗ₜ[R] a₂)) := by abel
        _ = 0 := by rw [hy₁, hy₂, add_zero]
  · simp only [map_add, LinearMap.add_apply]
    calc _ = (tensorNovikovBracket circ diamond x₁ y + tensorNovikovBracket circ diamond y x₁) +
        (tensorNovikovBracket circ diamond x₂ y + tensorNovikovBracket circ diamond y x₂) := by abel
      _ = 0 := by rw [hx₁, hx₂, add_zero]

private lemma tensorNovikovBracket_self (circ : V →ₗ[R] V →ₗ[R] V) (diamond : W →ₗ[R] W →ₗ[R] W)
    (x : V ⊗[R] W) : tensorNovikovBracket circ diamond x x = 0 := by
  refine TensorProduct.inductionOn x (fun a₁ a₂ ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · simp only [tensorNovikovBracket_tmul, sub_self]
  · simp only [map_add, LinearMap.add_apply, hx₁, hx₂, zero_add, add_zero]
    exact tensorNovikovBracket_add_swap circ diamond x₂ x₁

private lemma tensorNovikovBracket_jacobi_tmul {circ : V →ₗ[R] V →ₗ[R] V}
    {diamond : W →ₗ[R] W →ₗ[R] W} (hA : IsNovikov circ) (hB : IsRightNovikov diamond)
    (a₁ b₁ c₁ : V) (a₂ b₂ c₂ : W) :
    tensorNovikovBracket circ diamond (a₁ ⊗ₜ[R] a₂)
        (tensorNovikovBracket circ diamond (b₁ ⊗ₜ[R] b₂) (c₁ ⊗ₜ[R] c₂)) +
      tensorNovikovBracket circ diamond (b₁ ⊗ₜ[R] b₂)
        (tensorNovikovBracket circ diamond (c₁ ⊗ₜ[R] c₂) (a₁ ⊗ₜ[R] a₂)) +
      tensorNovikovBracket circ diamond (c₁ ⊗ₜ[R] c₂)
        (tensorNovikovBracket circ diamond (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂)) = 0 := by
  simp only [tensorNovikovBracket_tmul, map_sub]
  have hB1 : diamond (diamond a₂ c₂) b₂ - diamond (diamond a₂ b₂) c₂ =
      diamond c₂ (diamond a₂ b₂) - diamond a₂ (diamond b₂ c₂) := by
    have h := sub_eq_zero.mpr (hB.right_symm a₂ b₂ c₂)
    rw [hB.left_comm a₂ c₂ b₂] at h
    exact sub_eq_zero.mp (by rw [← neg_zero, ← h]; abel)
  have hB2 : diamond (diamond b₂ a₂) c₂ - diamond (diamond b₂ c₂) a₂ =
      diamond a₂ (diamond b₂ c₂) - diamond b₂ (diamond c₂ a₂) := by
    have h := sub_eq_zero.mpr (hB.right_symm b₂ c₂ a₂)
    rw [hB.left_comm b₂ a₂ c₂] at h
    exact sub_eq_zero.mp (by rw [← neg_zero, ← h]; abel)
  have hB3 : diamond (diamond c₂ b₂) a₂ - diamond (diamond c₂ a₂) b₂ =
      diamond b₂ (diamond c₂ a₂) - diamond c₂ (diamond a₂ b₂) := by
    have h := sub_eq_zero.mpr (hB.right_symm c₂ a₂ b₂)
    rw [hB.left_comm c₂ b₂ a₂] at h
    exact sub_eq_zero.mp (by rw [← neg_zero, ← h]; abel)
  have hA1 : circ a₁ (circ b₁ c₁) - circ b₁ (circ a₁ c₁) -
      circ (circ a₁ b₁) c₁ + circ (circ b₁ c₁) a₁ = 0 := by
    have h := sub_eq_zero.mpr (hA.left_symm a₁ b₁ c₁)
    rw [hA.right_comm b₁ a₁ c₁] at h
    rw [← neg_zero, ← h]; abel
  have hA2 : circ b₁ (circ c₁ a₁) - circ c₁ (circ b₁ a₁) -
      circ (circ b₁ c₁) a₁ + circ (circ c₁ b₁) a₁ = 0 := by
    have h := sub_eq_zero.mpr (hA.left_symm b₁ c₁ a₁)
    rw [← neg_zero, ← h]; abel
  have hA3 : circ c₁ (circ a₁ b₁) - circ a₁ (circ c₁ b₁) -
      circ (circ c₁ b₁) a₁ + circ (circ a₁ b₁) c₁ = 0 := by
    have h := sub_eq_zero.mpr (hA.left_symm c₁ a₁ b₁)
    rw [hA.right_comm c₁ a₁ b₁, hA.right_comm a₁ c₁ b₁] at h
    rw [← neg_zero, ← h]; abel
  rw [hB.left_comm b₂ a₂ c₂, hB.left_comm c₂ b₂ a₂, hB.left_comm a₂ c₂ b₂,
    hA.right_comm a₁ c₁ b₁, hA.right_comm b₁ a₁ c₁, hA.right_comm c₁ a₁ b₁]
  calc _ = (circ a₁ (circ b₁ c₁) - circ b₁ (circ a₁ c₁)) ⊗ₜ[R] diamond a₂ (diamond b₂ c₂) +
        (circ b₁ (circ c₁ a₁) - circ c₁ (circ b₁ a₁)) ⊗ₜ[R] diamond b₂ (diamond c₂ a₂) +
        (circ c₁ (circ a₁ b₁) - circ a₁ (circ c₁ b₁)) ⊗ₜ[R] diamond c₂ (diamond a₂ b₂) +
        circ (circ a₁ b₁) c₁ ⊗ₜ[R] (diamond (diamond a₂ c₂) b₂ - diamond (diamond a₂ b₂) c₂) +
        circ (circ b₁ c₁) a₁ ⊗ₜ[R] (diamond (diamond b₂ a₂) c₂ - diamond (diamond b₂ c₂) a₂) +
        circ (circ c₁ b₁) a₁ ⊗ₜ[R] (diamond (diamond c₂ b₂) a₂ - diamond (diamond c₂ a₂) b₂) := by
          simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
    _ = (circ a₁ (circ b₁ c₁) - circ b₁ (circ a₁ c₁) -
          circ (circ a₁ b₁) c₁ + circ (circ b₁ c₁) a₁) ⊗ₜ[R] diamond a₂ (diamond b₂ c₂) +
        (circ b₁ (circ c₁ a₁) - circ c₁ (circ b₁ a₁) -
          circ (circ b₁ c₁) a₁ + circ (circ c₁ b₁) a₁) ⊗ₜ[R] diamond b₂ (diamond c₂ a₂) +
        (circ c₁ (circ a₁ b₁) - circ a₁ (circ c₁ b₁) -
          circ (circ c₁ b₁) a₁ + circ (circ a₁ b₁) c₁) ⊗ₜ[R] diamond c₂ (diamond a₂ b₂) := by
          rw [hB1, hB2, hB3]
          simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
    _ = 0 := by rw [hA1, hA2, hA3]; simp

/-- The tensor product of a Novikov algebra `(V, ∘)` and a right Novikov algebra `(W, ⋄)` carries a
natural Lie bracket `tensorNovikovBracket circ diamond`. -/
theorem isLieBracket_tensorNovikovBracket {circ : V →ₗ[R] V →ₗ[R] V}
    {diamond : W →ₗ[R] W →ₗ[R] W} (hA : IsNovikov circ) (hB : IsRightNovikov diamond) :
    (tensorNovikovBracket circ diamond).IsLieBracket := by
  rw [LinearMap.isLieBracket_iff]
  refine ⟨tensorNovikovBracket_self circ diamond, fun x y z ↦ ?_⟩
  let B := tensorNovikovBracket circ diamond
  change B x (B y z) + B y (B z x) + B z (B x y) = 0
  refine TensorProduct.inductionOn x (fun a₁ a₂ ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · refine TensorProduct.inductionOn y (fun b₁ b₂ ↦ ?_) (fun y₁ y₂ hy₁ hy₂ ↦ ?_)
    · refine TensorProduct.inductionOn z (fun c₁ c₂ ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
      · exact tensorNovikovBracket_jacobi_tmul hA hB a₁ b₁ c₁ a₂ b₂ c₂
      · simp only [map_add, LinearMap.add_apply]
        calc _ = (B (a₁ ⊗ₜ[R] a₂) (B (b₁ ⊗ₜ[R] b₂) z₁) + B (b₁ ⊗ₜ[R] b₂) (B z₁ (a₁ ⊗ₜ[R] a₂)) +
              B z₁ (B (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂))) +
            (B (a₁ ⊗ₜ[R] a₂) (B (b₁ ⊗ₜ[R] b₂) z₂) + B (b₁ ⊗ₜ[R] b₂) (B z₂ (a₁ ⊗ₜ[R] a₂)) +
              B z₂ (B (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂))) := by abel
          _ = 0 := by rw [hz₁, hz₂, add_zero]
    · simp only [map_add, LinearMap.add_apply]
      calc _ = (B (a₁ ⊗ₜ[R] a₂) (B y₁ z) + B y₁ (B z (a₁ ⊗ₜ[R] a₂)) +
            B z (B (a₁ ⊗ₜ[R] a₂) y₁)) +
          (B (a₁ ⊗ₜ[R] a₂) (B y₂ z) + B y₂ (B z (a₁ ⊗ₜ[R] a₂)) +
            B z (B (a₁ ⊗ₜ[R] a₂) y₂)) := by abel
        _ = 0 := by rw [hy₁, hy₂, add_zero]
  · simp only [map_add, LinearMap.add_apply]
    calc _ = (B x₁ (B y z) + B y (B z x₁) + B z (B x₁ y)) +
        (B x₂ (B y z) + B y (B z x₂) + B z (B x₂ y)) := by abel
      _ = 0 := by rw [hx₁, hx₂, add_zero]

end TensorNovikovLie

section BalinskyNovikov

/-- Coefficient extraction `affCoeff R n (a ⊗ₜ f) = f.coeff n • a` on `A ⊗[R] LaurentPolynomial R`.
-/
noncomputable def affCoeff (R : Type*) [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]
    (n : ℤ) : (A ⊗[R] LaurentPolynomial R) →ₗ[R] A :=
  TensorProduct.lift <|
    LinearMap.mk₂ R (fun (a : A) (f : LaurentPolynomial R) ↦ f.coeff n • a)
      (fun _ _ _ ↦ smul_add _ _ _)
      (fun _ _ _ ↦ smul_comm _ _ _)
      (fun _ _ _ ↦ by simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul])
      (fun _ _ _ ↦ by simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        mul_smul])

/-- Evaluation of `affCoeff` on a pure tensor `a ⊗ₜ f`. -/
@[simp]
theorem affCoeff_tmul {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] (n : ℤ) (a : A)
    (f : LaurentPolynomial R) : affCoeff R n (a ⊗ₜ[R] f) = f.coeff n • a := by
  rfl

/-- Evaluation of `affCoeff` on `a ⊗ₜ T n` recovers `a`. -/
theorem affCoeff_tmul_T_self {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] (n : ℤ)
    (a : A) : affCoeff R n (a ⊗ₜ[R] LaurentPolynomial.T n) = a := by
  simp [LaurentPolynomial.T_apply]

/-- Theorem 1.1 / Eq. `aff`: The affinization bracket
`[a ⊗ t^m, b ⊗ t^n] = m (a ∘ b) ⊗ t^{m+n-1} - n (b ∘ a) ⊗ t^{m+n-1}` on `A ⊗[R] R[t, t⁻¹]`. -/
noncomputable def affBracket {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (circ : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] LaurentPolynomial R) →ₗ[R]
      (A ⊗[R] LaurentPolynomial R) →ₗ[R] (A ⊗[R] LaurentPolynomial R) :=
  tensorNovikovBracket circ (laurentRightJNPA R)

/-- Definitional unfolding of `affBracket`. -/
theorem affBracket_def {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (circ : A →ₗ[R] A →ₗ[R] A) :
    affBracket circ = tensorNovikovBracket circ (laurentRightJNPA R) := by
  rfl

/-- Evaluation of `affBracket` on pure tensors. -/
@[simp]
theorem affBracket_tmul {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (circ : A →ₗ[R] A →ₗ[R] A) (a b : A) (f g : LaurentPolynomial R) :
    affBracket circ (a ⊗ₜ[R] f) (b ⊗ₜ[R] g) =
      circ a b ⊗ₜ[R] laurentRightJNPA R f g - circ b a ⊗ₜ[R] laurentRightJNPA R g f :=
  tensorNovikovBracket_tmul circ (laurentRightJNPA R) a b f g

/-- Evaluation of `affBracket` on Laurent monomials (Eq. `aff`):
`[a ⊗ T m, b ⊗ T n] = m • (a ∘ b ⊗ T (m+n-1)) - n • (b ∘ a ⊗ T (m+n-1))`. -/
theorem affBracket_tmul_T {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (circ : A →ₗ[R] A →ₗ[R] A) (a b : A) (m n : ℤ) :
    affBracket circ (a ⊗ₜ[R] LaurentPolynomial.T m) (b ⊗ₜ[R] LaurentPolynomial.T n) =
      (m : R) • (circ a b ⊗ₜ[R] LaurentPolynomial.T (m + n - 1)) -
        (n : R) • (circ b a ⊗ₜ[R] LaurentPolynomial.T (m + n - 1)) := by
  rw [affBracket_tmul, laurentRightJNPA_T, laurentRightJNPA_T, add_comm n m,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul]

/-- Theorem 1.1 (`thmm0`, Balinsky–Novikov): Over a field `k` of characteristic `0`,
`(A ⊗ k[t, t⁻¹], affBracket circ)` is a Lie algebra if and only if `(A, circ)` is a Novikov
algebra. -/
theorem isLieBracket_affBracket_iff {k A : Type*} [Field k] [CharZero k] [AddCommGroup A]
    [Module k A] (circ : A →ₗ[k] A →ₗ[k] A) :
    (affBracket circ).IsLieBracket ↔ IsNovikov circ := by
  constructor
  · intro hLie
    rw [LinearMap.isLieBracket_iff] at hLie
    rw [isNovikov_iff]
    have hNA1 : ∀ a b c : A,
        circ (circ a b) c - circ a (circ b c) = circ (circ b a) c - circ b (circ a c) := by
      intro a b c
      have hj := congrArg (affCoeff k 0)
        (hLie.2 (a ⊗ₜ[k] LaurentPolynomial.T 1) (b ⊗ₜ[k] LaurentPolynomial.T 1)
          (c ⊗ₜ[k] LaurentPolynomial.T 0))
      simp only [affBracket_tmul_T, Int.cast_one, Int.cast_zero, one_smul, zero_smul, sub_zero,
        zero_sub, map_neg, map_sub, map_add, map_zero] at hj
      norm_num [affBracket_tmul_T, affCoeff_tmul_T_self] at hj
      exact sub_eq_zero.mp (by rw [← neg_zero, ← hj]; abel)
    refine ⟨hNA1, fun a b c ↦ ?_⟩
    have hj := congrArg (affCoeff k 1)
      (hLie.2 (a ⊗ₜ[k] LaurentPolynomial.T 2) (b ⊗ₜ[k] LaurentPolynomial.T 1)
        (c ⊗ₜ[k] LaurentPolynomial.T 0))
    have h1 : affBracket circ (b ⊗ₜ[k] LaurentPolynomial.T 1) (c ⊗ₜ[k] LaurentPolynomial.T 0) =
        circ b c ⊗ₜ[k] LaurentPolynomial.T 0 := by
      rw [affBracket_tmul_T]; simp
    have h2 : affBracket circ (c ⊗ₜ[k] LaurentPolynomial.T 0) (a ⊗ₜ[k] LaurentPolynomial.T 2) =
        -((2 : k) • (circ a c ⊗ₜ[k] LaurentPolynomial.T 1)) := by
      rw [affBracket_tmul_T]; simp
    have h3 : affBracket circ (a ⊗ₜ[k] LaurentPolynomial.T 2) (b ⊗ₜ[k] LaurentPolynomial.T 1) =
        (2 : k) • (circ a b ⊗ₜ[k] LaurentPolynomial.T 2) -
          circ b a ⊗ₜ[k] LaurentPolynomial.T 2 := by
      rw [affBracket_tmul_T]; simp
    rw [h1, h2, h3] at hj
    simp only [map_neg, map_smul, map_sub, map_add, map_zero, affBracket_tmul_T] at hj
    norm_num [affCoeff_tmul_T_self] at hj
    have hna0 : circ (circ a b) c - circ a (circ b c) -
        (circ (circ b a) c - circ b (circ a c)) = 0 := sub_eq_zero.mpr (hNA1 a b c)
    have hdiff : (2 : k) • (circ (circ a c) b - circ (circ a b) c) = 0 := by
      have hcomb :
          ((2 : k) • circ a (circ b c) + -((2 : k) • (circ b (circ a c) - circ (circ a c) b)) +
            (-((2 : k) • (2 : k) • circ (circ a b) c) + (2 : k) • circ (circ b a) c)) +
          (2 : k) • (circ (circ a b) c - circ a (circ b c) -
            (circ (circ b a) c - circ b (circ a c))) = 0 := by
        rw [hj, hna0, smul_zero, add_zero]
      rw [← hcomb]
      module
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left two_ne_zero)).symm
  · intro hNov
    exact isLieBracket_tensorNovikovBracket hNov (isRightNovikov_laurentRightJNPA k)

end BalinskyNovikov

/-! ### 3. Theorem 2.6 and Remark 2.7 -/

section Theorem26AndRemark27

variable {R A : Type*} [CommRing R]

/-- A linear map `P : V →ₗ[R] V` is a derivation of a bilinear product `circ : V →ₗ[R] V →ₗ[R] V`
if `P (circ a b) = circ (P a) b + circ a (P b)` for all `a, b`. -/
def IsBilinDerivation {V : Type*} [AddCommGroup V] [Module R V] (circ : V →ₗ[R] V →ₗ[R] V)
    (P : V →ₗ[R] V) : Prop :=
  ∀ a b : V, P (circ a b) = circ (P a) b + circ a (P b)

/-- Definitional unfolding of `IsBilinDerivation`. -/
theorem isBilinDerivation_def {V : Type*} [AddCommGroup V] [Module R V]
    (circ : V →ₗ[R] V →ₗ[R] V) (P : V →ₗ[R] V) :
    IsBilinDerivation circ P = ∀ a b : V, P (circ a b) = circ (P a) b + circ a (P b) := by
  rfl

/-- Characterization of `IsBilinDerivation`. -/
@[simp]
theorem isBilinDerivation_iff {V : Type*} [AddCommGroup V] [Module R V]
    (circ : V →ₗ[R] V →ₗ[R] V) (P : V →ₗ[R] V) :
    IsBilinDerivation circ P ↔ ∀ a b : V, P (circ a b) = circ (P a) b + circ a (P b) := by
  rfl

variable [CommRing A] [Algebra R A]

/-- Theorem 2.6(1) (`com`): The commutator bracket `[a, b] = a ∘ b - b ∘ a` of a Jacobi
Novikov-Poisson algebra `(A, ·, ∘)` defines a Jacobi algebra `(A, ·, [·, ·])`. -/
theorem IsJacobiNovikovPoisson.isJacobiBracket_commBracket {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsJacobiNovikovPoisson circ) : (LinearMap.commBracket circ).IsJacobiBracket := by
  have hLS : LinearMap.IsLeftSymmetric circ :=
    (LinearMap.isLeftSymmetric_iff circ).mpr h.isNovikov.left_symm
  have hLie := hLS.isLieAdmissible.isLieBracket_commBracket
  rw [LinearMap.isJacobiBracket_iff_leibniz]
  refine ⟨hLie.1, hLie.2, fun c a b ↦ ?_⟩
  simp only [LinearMap.commBracket_apply, h.circ_mul a b c]
  rw [h.eq_mul_one_circ (a * b) c, h.eq_mul_one_circ b c, h.eq_mul_one_circ a c]
  ring

/-- Remark 2.7: The commutator bracket `[a, b] = a ∘ b - b ∘ a` of a Jacobi Novikov-Poisson algebra
also defines a transposed Poisson algebra `(A, ·, [·, ·])`. -/
theorem IsJacobiNovikovPoisson.isTransposedPoissonBracket_commBracket {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsJacobiNovikovPoisson circ) :
    (LinearMap.commBracket circ).IsTransposedPoissonBracket := by
  have hLS : LinearMap.IsLeftSymmetric circ :=
    (LinearMap.isLeftSymmetric_iff circ).mpr h.isNovikov.left_symm
  refine ⟨hLS.isLieAdmissible.isLieBracket_commBracket, fun a b c ↦ ?_⟩
  simp only [LinearMap.commBracket_apply, two_nsmul, h.circ_mul c a b, h.circ_mul c b a]
  rw [h.eq_mul_one_circ (c * a) b, h.eq_mul_one_circ (c * b) a, h.eq_mul_one_circ a b,
    h.eq_mul_one_circ b a, h.eq_mul_one_circ a c, h.eq_mul_one_circ b c,
    h.eq_mul_one_circ a 1, h.eq_mul_one_circ b 1]
  ring

/-- Theorem 2.6(2): The derivation-twisted commutator bracket `[a, b] = P(a) ∘ b - P(b) ∘ a`
associated to a bilinear product `circ` and a derivation `P : Derivation R A A`. -/
def derivCommBracket (circ : A →ₗ[R] A →ₗ[R] A) (P : Derivation R A A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun a b ↦ circ (P a) b - circ (P b) a)
    (fun a₁ a₂ b ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun r a b ↦ by rw [P.map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_sub])
    (fun a b₁ b₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun r a b ↦ by rw [P.map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_sub])

/-- Definitional unfolding of `derivCommBracket`. -/
theorem derivCommBracket_def (circ : A →ₗ[R] A →ₗ[R] A) (P : Derivation R A A) (a b : A) :
    derivCommBracket circ P a b = circ (P a) b - circ (P b) a := by
  rfl

/-- Pointwise evaluation of `derivCommBracket`. -/
@[simp]
theorem derivCommBracket_apply (circ : A →ₗ[R] A →ₗ[R] A) (P : Derivation R A A) (a b : A) :
    derivCommBracket circ P a b = circ (P a) b - circ (P b) a := by
  rfl

/-- Theorem 2.6(2): If `(A, ·, ∘)` is a Jacobi Novikov-Poisson algebra and `P : Derivation R A A`
is also a derivation of `(A, ∘)`, then `[a, b] = P(a) ∘ b - P(b) ∘ a` is a Jacobi bracket on `A`.
-/
theorem IsJacobiNovikovPoisson.isJacobiBracket_derivCommBracket {circ : A →ₗ[R] A →ₗ[R] A}
    {P : Derivation R A A} (h : IsJacobiNovikovPoisson circ)
    (hP : IsBilinDerivation circ P.toLinearMap) :
    (derivCommBracket circ P).IsJacobiBracket := by
  rw [LinearMap.isJacobiBracket_iff_leibniz]
  refine ⟨fun a ↦ sub_self _, fun a b c ↦ ?_, fun c a b ↦ ?_⟩
  · have hP' : ∀ x y : A, P (circ x y) = circ (P x) y + circ x (P y) := hP
    simp only [derivCommBracket_apply, map_sub, hP', map_add, LinearMap.add_apply]
    have h1 := h.isNovikov.left_symm (P a) (P b) c
    have h2 := h.isNovikov.left_symm (P b) (P c) a
    have h3 := h.isNovikov.left_symm (P c) (P a) b
    have hr1 := h.isNovikov.right_comm (P (P a)) b c
    have hr2 := h.isNovikov.right_comm (P (P b)) c a
    have hr3 := h.isNovikov.right_comm (P (P c)) a b
    linear_combination -h1 - h2 - h3 - hr1 - hr2 - hr3
  · simp only [derivCommBracket_apply, Derivation.leibniz, Derivation.map_one_eq_zero,
      smul_eq_mul, map_zero, LinearMap.zero_apply, map_add, LinearMap.add_apply,
      h.mul_circ, h.circ_mul a b (P c)]
    ring

end Theorem26AndRemark27

/-! ### 4. Theorem 2.8 (Affinization Characterization) -/

section Theorem28

section BilinPreds

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A bilinear multiplication `mul : A →ₗ[R] A →ₗ[R] A` with element `oneA : A` forms a unital
commutative associative algebra. -/
def IsUnitalCommAssoc (mul : A →ₗ[R] A →ₗ[R] A) (oneA : A) : Prop :=
  (∀ a b c : A, mul (mul a b) c = mul a (mul b c)) ∧
    (∀ a b : A, mul a b = mul b a) ∧
    (∀ a : A, mul oneA a = a) ∧
    (∀ a : A, mul a oneA = a)

/-- Definitional unfolding of `IsUnitalCommAssoc`. -/
theorem isUnitalCommAssoc_def (mul : A →ₗ[R] A →ₗ[R] A) (oneA : A) :
    IsUnitalCommAssoc mul oneA =
      ((∀ a b c : A, mul (mul a b) c = mul a (mul b c)) ∧
        (∀ a b : A, mul a b = mul b a) ∧
        (∀ a : A, mul oneA a = a) ∧
        (∀ a : A, mul a oneA = a)) := by
  rfl

/-- Characterization of `IsUnitalCommAssoc`. -/
@[simp]
theorem isUnitalCommAssoc_iff (mul : A →ₗ[R] A →ₗ[R] A) (oneA : A) :
    IsUnitalCommAssoc mul oneA ↔
      (∀ a b c : A, mul (mul a b) c = mul a (mul b c)) ∧
        (∀ a b : A, mul a b = mul b a) ∧
        (∀ a : A, mul oneA a = a) ∧
        (∀ a : A, mul a oneA = a) := by
  rfl

/-- A triple `(mul, br, oneA)` of bilinear maps on a module `A` forms a Jacobi algebra: `mul` is
unital commutative associative with unit `oneA`, `br` is a Lie bracket, and Eq. `Jac` holds. -/
def IsBilinJacobiAlg (mul br : A →ₗ[R] A →ₗ[R] A) (oneA : A) : Prop :=
  IsUnitalCommAssoc mul oneA ∧ br.IsLieBracket ∧
    ∀ a b c : A, br c (mul a b) = mul (br c a) b + mul a (br c b) + mul (mul a b) (br oneA c)

/-- Definitional unfolding of `IsBilinJacobiAlg`. -/
theorem isBilinJacobiAlg_def (mul br : A →ₗ[R] A →ₗ[R] A) (oneA : A) :
    IsBilinJacobiAlg mul br oneA =
      (IsUnitalCommAssoc mul oneA ∧ br.IsLieBracket ∧
        ∀ a b c : A,
          br c (mul a b) = mul (br c a) b + mul a (br c b) + mul (mul a b) (br oneA c)) := by
  rfl

/-- Characterization of `IsBilinJacobiAlg`. -/
@[simp]
theorem isBilinJacobiAlg_iff (mul br : A →ₗ[R] A →ₗ[R] A) (oneA : A) :
    IsBilinJacobiAlg mul br oneA ↔
      IsUnitalCommAssoc mul oneA ∧ br.IsLieBracket ∧
        ∀ a b c : A,
          br c (mul a b) = mul (br c a) b + mul a (br c b) + mul (mul a b) (br oneA c) := by
  rfl

/-- A triple `(mul, circ, oneA)` of bilinear maps on a module `A` forms a Jacobi Novikov-Poisson
algebra: `mul` is unital commutative associative with unit `oneA`, `circ` is Novikov, and Eqs.
`JNPA1` and `JNPA2` hold. -/
def IsBilinJNPA (mul circ : A →ₗ[R] A →ₗ[R] A) (oneA : A) : Prop :=
  IsUnitalCommAssoc mul oneA ∧ IsNovikov circ ∧
    (∀ a b c : A, circ (mul a b) c = mul a (circ b c)) ∧
    (∀ a b c : A,
      circ c (mul a b) = mul (circ c a) b + mul a (circ c b) - mul (mul a b) (circ c oneA))

/-- Definitional unfolding of `IsBilinJNPA`. -/
theorem isBilinJNPA_def (mul circ : A →ₗ[R] A →ₗ[R] A) (oneA : A) :
    IsBilinJNPA mul circ oneA =
      (IsUnitalCommAssoc mul oneA ∧ IsNovikov circ ∧
        (∀ a b c : A, circ (mul a b) c = mul a (circ b c)) ∧
        (∀ a b c : A,
          circ c (mul a b) =
            mul (circ c a) b + mul a (circ c b) - mul (mul a b) (circ c oneA))) := by
  rfl

/-- Characterization of `IsBilinJNPA`. -/
@[simp]
theorem isBilinJNPA_iff (mul circ : A →ₗ[R] A →ₗ[R] A) (oneA : A) :
    IsBilinJNPA mul circ oneA ↔
      IsUnitalCommAssoc mul oneA ∧ IsNovikov circ ∧
        (∀ a b c : A, circ (mul a b) c = mul a (circ b c)) ∧
        (∀ a b c : A,
          circ c (mul a b) =
            mul (circ c a) b + mul a (circ c b) - mul (mul a b) (circ c oneA)) := by
  rfl

/-- Eq. `luolang1`: The affinization multiplication `(a ⊗ f) · (b ⊗ g) = (mul a b) ⊗ (f * g)` on
`A ⊗[R] R[t, t⁻¹]`. -/
noncomputable def affMul (mul : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] LaurentPolynomial R) →ₗ[R]
      (A ⊗[R] LaurentPolynomial R) →ₗ[R] (A ⊗[R] LaurentPolynomial R) :=
  TensorProduct.map₂ mul (LinearMap.mul R (LaurentPolynomial R))

/-- Definitional unfolding of `affMul`. -/
theorem affMul_def (mul : A →ₗ[R] A →ₗ[R] A) :
    affMul mul = TensorProduct.map₂ mul (LinearMap.mul R (LaurentPolynomial R)) := by
  rfl

/-- Evaluation of `affMul` on pure tensors. -/
@[simp]
theorem affMul_tmul (mul : A →ₗ[R] A →ₗ[R] A) (a b : A) (f g : LaurentPolynomial R) :
    affMul mul (a ⊗ₜ[R] f) (b ⊗ₜ[R] g) = mul a b ⊗ₜ[R] (f * g) := by
  simp only [affMul_def, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul,
    LinearMap.mul_apply']

/-- Evaluation of `affMul` on Laurent monomials (Eq. `luolang1`):
`(a ⊗ T m) · (b ⊗ T n) = (mul a b) ⊗ T (m + n)`. -/
theorem affMul_tmul_T (mul : A →ₗ[R] A →ₗ[R] A) (a b : A) (m n : ℤ) :
    affMul mul (a ⊗ₜ[R] LaurentPolynomial.T m) (b ⊗ₜ[R] LaurentPolynomial.T n) =
      mul a b ⊗ₜ[R] LaurentPolynomial.T (m + n) := by
  rw [affMul_tmul, LaurentPolynomial.T_add]

private lemma affJacobi_defect_tmul_T (mul circ : A →ₗ[R] A →ₗ[R] A) (oneA : A)
    (a b c : A) (m n l : ℤ) :
    affBracket circ (c ⊗ₜ[R] LaurentPolynomial.T l)
        (affMul mul (a ⊗ₜ[R] LaurentPolynomial.T m) (b ⊗ₜ[R] LaurentPolynomial.T n)) -
      affMul mul (affBracket circ (c ⊗ₜ[R] LaurentPolynomial.T l) (a ⊗ₜ[R] LaurentPolynomial.T m))
        (b ⊗ₜ[R] LaurentPolynomial.T n) -
      affMul mul (a ⊗ₜ[R] LaurentPolynomial.T m)
        (affBracket circ (c ⊗ₜ[R] LaurentPolynomial.T l) (b ⊗ₜ[R] LaurentPolynomial.T n)) -
      affMul mul (affMul mul (a ⊗ₜ[R] LaurentPolynomial.T m) (b ⊗ₜ[R] LaurentPolynomial.T n))
        (affBracket circ (oneA ⊗ₜ[R] (1 : LaurentPolynomial R))
          (c ⊗ₜ[R] LaurentPolynomial.T l)) =
      ((l : R) • (circ c (mul a b) - mul (circ c a) b - mul a (circ c b) +
            mul (mul a b) (circ c oneA)) +
          (m : R) • (mul (circ a c) b - circ (mul a b) c) +
          (n : R) • (mul a (circ b c) - circ (mul a b) c)) ⊗ₜ[R]
        LaurentPolynomial.T (m + n + l - 1) := by
  have he1 : l + (m + n) - 1 = m + n + l - 1 := by omega
  have he2 : l + m - 1 + n = m + n + l - 1 := by omega
  have he3 : m + (l + n - 1) = m + n + l - 1 := by omega
  have he4 : m + n + (0 + l - 1) = m + n + l - 1 := by omega
  rw [← LaurentPolynomial.T_zero]
  simp only [affMul_tmul_T, affBracket_tmul_T, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, Int.cast_zero, zero_smul, zero_sub, map_neg, Int.cast_add,
    he1, he2, he3, he4]
  simp only [TensorProduct.smul_tmul', TensorProduct.add_tmul, TensorProduct.sub_tmul,
    smul_add, smul_sub, add_smul]
  abel

end BilinPreds

section Bridges

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- On a commutative `R`-algebra `A`, `LinearMap.mul R A` is unital commutative associative. -/
theorem isUnitalCommAssoc_mul : IsUnitalCommAssoc (LinearMap.mul R A) (1 : A) :=
  ⟨fun a b c ↦ mul_assoc a b c, fun a b ↦ mul_comm a b, fun a ↦ one_mul a, fun a ↦ mul_one a⟩

/-- Bridge between `IsBilinJacobiAlg` and `LinearMap.IsJacobiBracket` on a commutative `R`-algebra.
-/
theorem isBilinJacobiAlg_mul_iff (br : A →ₗ[R] A →ₗ[R] A) :
    IsBilinJacobiAlg (LinearMap.mul R A) br (1 : A) ↔ br.IsJacobiBracket := by
  rw [isBilinJacobiAlg_iff, LinearMap.isJacobiBracket_iff_leibniz, LinearMap.isLieBracket_iff]
  constructor
  · rintro ⟨_, ⟨hself, hjac⟩, hleib⟩
    refine ⟨hself, hjac, fun c a b ↦ ?_⟩
    have hskew : br 1 c = -br c 1 := LinearMap.IsLieBracket.skew ⟨hself, hjac⟩ c 1
    have h := hleib a b c
    simp only [LinearMap.mul_apply', hskew] at h
    rw [h]; ring
  · rintro ⟨hself, hjac, hleib⟩
    refine ⟨isUnitalCommAssoc_mul, ⟨hself, hjac⟩, fun a b c ↦ ?_⟩
    have hskew : br 1 c = -br c 1 := LinearMap.IsLieBracket.skew ⟨hself, hjac⟩ c 1
    simp only [LinearMap.mul_apply', hskew, hleib c a b]
    ring

/-- Bridge between `IsBilinJNPA` and `IsJacobiNovikovPoisson` on a commutative `R`-algebra. -/
theorem isBilinJNPA_mul_iff (circ : A →ₗ[R] A →ₗ[R] A) :
    IsBilinJNPA (LinearMap.mul R A) circ (1 : A) ↔ IsJacobiNovikovPoisson circ := by
  rw [isBilinJNPA_iff, isJacobiNovikovPoisson_iff]
  simp only [LinearMap.mul_apply', isUnitalCommAssoc_mul, true_and]

end Bridges

section AffinizationThm

variable {k A : Type*} [Field k] [CharZero k] [AddCommGroup A] [Module k A]

omit [CharZero k] in
private lemma isUnitalCommAssoc_affMul_iff (mul : A →ₗ[k] A →ₗ[k] A) (oneA : A) :
    IsUnitalCommAssoc (affMul mul) (oneA ⊗ₜ[k] (1 : LaurentPolynomial k)) ↔
      IsUnitalCommAssoc mul oneA := by
  rw [isUnitalCommAssoc_iff, isUnitalCommAssoc_iff]
  constructor
  · rintro ⟨hassoc, hcomm, honeL, honeR⟩
    refine ⟨fun a b c ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · have h := congrArg (affCoeff k 0) (hassoc (a ⊗ₜ[k] 1) (b ⊗ₜ[k] 1) (c ⊗ₜ[k] 1))
      simp only [affMul_tmul, mul_one] at h
      rw [← LaurentPolynomial.T_zero, affCoeff_tmul_T_self, affCoeff_tmul_T_self] at h
      exact h
    · have h := congrArg (affCoeff k 0) (hcomm (a ⊗ₜ[k] 1) (b ⊗ₜ[k] 1))
      rw [affMul_tmul, affMul_tmul, mul_one, ← LaurentPolynomial.T_zero, affCoeff_tmul_T_self,
        affCoeff_tmul_T_self] at h
      exact h
    · have h := congrArg (affCoeff k 0) (honeL (a ⊗ₜ[k] 1))
      rw [affMul_tmul, mul_one, ← LaurentPolynomial.T_zero, affCoeff_tmul_T_self,
        affCoeff_tmul_T_self] at h
      exact h
    · have h := congrArg (affCoeff k 0) (honeR (a ⊗ₜ[k] 1))
      rw [affMul_tmul, mul_one, ← LaurentPolynomial.T_zero, affCoeff_tmul_T_self,
        affCoeff_tmul_T_self] at h
      exact h
  · rintro ⟨hassoc, hcomm, honeL, honeR⟩
    refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · refine TensorProduct.inductionOn x (fun a f ↦ ?_) (fun _ _ h₁ h₂ ↦ by
        simp only [map_add, LinearMap.add_apply, h₁, h₂])
      refine TensorProduct.inductionOn y (fun b g ↦ ?_) (fun _ _ h₁ h₂ ↦ by
        simp only [map_add, LinearMap.add_apply, h₁, h₂])
      refine TensorProduct.inductionOn z (fun c h ↦ ?_) (fun _ _ h₁ h₂ ↦ by
        simp only [map_add, h₁, h₂])
      simp only [affMul_tmul, hassoc, mul_assoc]
    · refine TensorProduct.inductionOn x (fun a f ↦ ?_) (fun _ _ h₁ h₂ ↦ by
        simp only [map_add, LinearMap.add_apply, h₁, h₂])
      refine TensorProduct.inductionOn y (fun b g ↦ ?_) (fun _ _ h₁ h₂ ↦ by
        simp only [map_add, LinearMap.add_apply, h₁, h₂])
      simp only [affMul_tmul, hcomm a b, mul_comm f g]
    · refine TensorProduct.inductionOn x (fun a f ↦ ?_) (fun _ _ h₁ h₂ ↦ by
        simp only [map_add, h₁, h₂])
      simp only [affMul_tmul, honeL a, one_mul]
    · refine TensorProduct.inductionOn x (fun a f ↦ ?_) (fun _ _ h₁ h₂ ↦ by
        simp only [map_add, LinearMap.add_apply, h₁, h₂])
      simp only [affMul_tmul, honeR a, mul_one]

/-- Theorem 2.8 (`affi1`): Over a field `k` of characteristic `0`,
`(A ⊗ k[t, t⁻¹], affMul mul, affBracket circ)` is a Jacobi algebra with unit `oneA ⊗ 1` if and
only if `(A, mul, circ)` is a Jacobi Novikov-Poisson algebra with unit `oneA`. -/
theorem isBilinJacobiAlg_aff_iff (mul circ : A →ₗ[k] A →ₗ[k] A) (oneA : A) :
    IsBilinJacobiAlg (affMul mul) (affBracket circ) (oneA ⊗ₜ[k] (1 : LaurentPolynomial k)) ↔
      IsBilinJNPA mul circ oneA := by
  rw [isBilinJacobiAlg_iff, isBilinJNPA_iff, isUnitalCommAssoc_affMul_iff,
    isLieBracket_affBracket_iff]
  refine and_congr_right fun hmul ↦ and_congr_right fun _ ↦ ?_
  have hsub : ∀ p q r s : A ⊗[k] LaurentPolynomial k, p = q + r + s → p - q - r - s = 0 :=
    fun _ _ _ _ hp ↦ by rw [hp]; abel
  constructor
  · intro hJac
    refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · have h0 := hJac (a ⊗ₜ[k] LaurentPolynomial.T 0) (b ⊗ₜ[k] LaurentPolynomial.T 1)
        (c ⊗ₜ[k] LaurentPolynomial.T 0)
      have hd := affJacobi_defect_tmul_T mul circ oneA a b c 0 1 0
      rw [hsub _ _ _ _ h0] at hd
      have hc := congrArg (affCoeff k 0) hd.symm
      simp only [Int.cast_zero, Int.cast_one, zero_smul, one_smul, zero_add, add_zero, sub_self,
        affCoeff_tmul_T_self, map_zero] at hc
      exact (sub_eq_zero.mp hc).symm
    · have h0 := hJac (a ⊗ₜ[k] LaurentPolynomial.T 0) (b ⊗ₜ[k] LaurentPolynomial.T 0)
        (c ⊗ₜ[k] LaurentPolynomial.T 1)
      have hd := affJacobi_defect_tmul_T mul circ oneA a b c 0 0 1
      rw [hsub _ _ _ _ h0] at hd
      have hc := congrArg (affCoeff k 0) hd.symm
      simp only [Int.cast_zero, Int.cast_one, zero_smul, one_smul, zero_add, add_zero, sub_self,
        affCoeff_tmul_T_self, map_zero] at hc
      exact sub_eq_zero.mp (by rw [← hc]; abel)
  · rintro ⟨hJNPA1, hJNPA2⟩ x y z
    have hmon : ∀ (a b c : A) (m n l : ℤ),
        affBracket circ (c ⊗ₜ[k] LaurentPolynomial.T l)
          (affMul mul (a ⊗ₜ[k] LaurentPolynomial.T m) (b ⊗ₜ[k] LaurentPolynomial.T n)) =
        affMul mul
          (affBracket circ (c ⊗ₜ[k] LaurentPolynomial.T l) (a ⊗ₜ[k] LaurentPolynomial.T m))
          (b ⊗ₜ[k] LaurentPolynomial.T n) +
        affMul mul (a ⊗ₜ[k] LaurentPolynomial.T m)
          (affBracket circ (c ⊗ₜ[k] LaurentPolynomial.T l) (b ⊗ₜ[k] LaurentPolynomial.T n)) +
        affMul mul
          (affMul mul (a ⊗ₜ[k] LaurentPolynomial.T m) (b ⊗ₜ[k] LaurentPolynomial.T n))
          (affBracket circ (oneA ⊗ₜ[k] 1) (c ⊗ₜ[k] LaurentPolynomial.T l)) := by
      intro a b c m n l
      have hd := affJacobi_defect_tmul_T mul circ oneA a b c m n l
      have h1 : circ c (mul a b) - mul (circ c a) b - mul a (circ c b) +
          mul (mul a b) (circ c oneA) = 0 := by rw [hJNPA2 a b c]; abel
      have h2 : mul (circ a c) b - circ (mul a b) c = 0 := by
        rw [hmul.2.1 (circ a c) b, hmul.2.1 a b, hJNPA1 b a c, sub_self]
      have h3 : mul a (circ b c) - circ (mul a b) c = 0 := by rw [hJNPA1 a b c, sub_self]
      rw [h1, h2, h3, smul_zero, smul_zero, smul_zero, add_zero, add_zero,
        TensorProduct.zero_tmul] at hd
      exact sub_eq_zero.mp (by rw [← hd]; abel)
    have htmul : ∀ (a b c : A) (f g h : LaurentPolynomial k),
        affBracket circ (c ⊗ₜ[k] h) (affMul mul (a ⊗ₜ[k] f) (b ⊗ₜ[k] g)) =
        affMul mul (affBracket circ (c ⊗ₜ[k] h) (a ⊗ₜ[k] f)) (b ⊗ₜ[k] g) +
        affMul mul (a ⊗ₜ[k] f) (affBracket circ (c ⊗ₜ[k] h) (b ⊗ₜ[k] g)) +
        affMul mul (affMul mul (a ⊗ₜ[k] f) (b ⊗ₜ[k] g))
          (affBracket circ (oneA ⊗ₜ[k] 1) (c ⊗ₜ[k] h)) := by
      intro a b c f g h
      induction f using LaurentPolynomial.induction_on' with
      | add f₁ f₂ hf₁ hf₂ =>
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hf₁, hf₂]; abel
      | C_mul_T m r =>
        rw [← LaurentPolynomial.smul_eq_C_mul, TensorProduct.tmul_smul]
        simp only [map_smul, LinearMap.smul_apply]; rw [← smul_add, ← smul_add]; congr 1
        induction g using LaurentPolynomial.induction_on' with
        | add g₁ g₂ hg₁ hg₂ =>
          simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hg₁, hg₂]; abel
        | C_mul_T n s =>
          rw [← LaurentPolynomial.smul_eq_C_mul, TensorProduct.tmul_smul]
          simp only [map_smul, LinearMap.smul_apply]; rw [← smul_add, ← smul_add]; congr 1
          induction h using LaurentPolynomial.induction_on' with
          | add h₁ h₂ hh₁ hh₂ =>
            simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hh₁, hh₂]; abel
          | C_mul_T l t =>
            rw [← LaurentPolynomial.smul_eq_C_mul, TensorProduct.tmul_smul]
            simp only [map_smul, LinearMap.smul_apply]; rw [← smul_add, ← smul_add]; congr 1
            exact hmon a b c m n l
    refine TensorProduct.inductionOn x (fun a f ↦ ?_) (fun _ _ h₁ h₂ ↦ by
      simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel)
    refine TensorProduct.inductionOn y (fun b g ↦ ?_) (fun _ _ h₁ h₂ ↦ by
      simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel)
    refine TensorProduct.inductionOn z (fun c h ↦ htmul a b c f g h) (fun _ _ h₁ h₂ ↦ by
      simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel)

end AffinizationThm

end Theorem28

/-! ### 5. Theorem 2.9 (Tensor Product Jacobi Algebra) -/

section Theorem29

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The tensor bracket `tensorJacobiBracket circ diamond` of a Novikov algebra and a right Novikov
algebra is a Lie bracket on `A ⊗[R] B`. -/
theorem isLieBracket_tensorJacobiBracket {circ : A →ₗ[R] A →ₗ[R] A} {diamond : B →ₗ[R] B →ₗ[R] B}
    (hA : IsNovikov circ) (hB : IsRightNovikov diamond) :
    (tensorJacobiBracket circ diamond).IsLieBracket := by
  rw [tensorJacobiBracket_def]
  exact isLieBracket_tensorNovikovBracket hA hB

/-- Theorem 2.9 (`affi2`, Eqs. `af1`, `af2`): The tensor product `A ⊗[R] B` of a Jacobi
Novikov-Poisson algebra `(A, ·, ∘)` and a right Jacobi Novikov-Poisson algebra `(B, ·, ⋄)` carries
a natural Jacobi algebra structure with bracket `tensorJacobiBracket circ diamond`. -/
theorem isJacobiBracket_tensorJacobiBracket {circ : A →ₗ[R] A →ₗ[R] A}
    {diamond : B →ₗ[R] B →ₗ[R] B} (hA : IsJacobiNovikovPoisson circ)
    (hB : IsRightJacobiNovikovPoisson diamond) :
    (tensorJacobiBracket circ diamond).IsJacobiBracket := by
  have hB' := (isRightJacobiNovikovPoisson_iff diamond).mp hB
  have hLie := isLieBracket_tensorJacobiBracket hA.isNovikov hB'.1
  rw [LinearMap.isJacobiBracket_iff_leibniz]
  refine ⟨hLie.1, hLie.2, fun z x y ↦ ?_⟩
  refine TensorProduct.inductionOn x (fun a₁ a₂ ↦ ?_) (fun _ _ h₁ h₂ ↦ by
    simp only [mul_add, add_mul, map_add, h₁, h₂]; abel)
  refine TensorProduct.inductionOn y (fun b₁ b₂ ↦ ?_) (fun _ _ h₁ h₂ ↦ by
    simp only [mul_add, add_mul, map_add, h₁, h₂]; abel)
  refine TensorProduct.inductionOn z (fun c₁ c₂ ↦ ?_) (fun _ _ h₁ h₂ ↦ by
    simp only [map_add, LinearMap.add_apply, mul_add, h₁, h₂]; abel)
  change tensorJacobiBracket circ diamond (c₁ ⊗ₜ[R] c₂) ((a₁ ⊗ₜ[R] a₂) * (b₁ ⊗ₜ[R] b₂)) =
    (a₁ ⊗ₜ[R] a₂) * tensorJacobiBracket circ diamond (c₁ ⊗ₜ[R] c₂) (b₁ ⊗ₜ[R] b₂) +
    (b₁ ⊗ₜ[R] b₂) * tensorJacobiBracket circ diamond (c₁ ⊗ₜ[R] c₂) (a₁ ⊗ₜ[R] a₂) -
    (a₁ ⊗ₜ[R] a₂) * (b₁ ⊗ₜ[R] b₂) * tensorJacobiBracket circ diamond (c₁ ⊗ₜ[R] c₂) (1 ⊗ₜ[R] 1)
  simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorJacobiBracket_tmul, mul_sub]
  have hA1 : circ (a₁ * b₁) c₁ = a₁ * circ b₁ c₁ := hA.mul_circ a₁ b₁ c₁
  have hA2 : b₁ * circ a₁ c₁ = a₁ * circ b₁ c₁ := by
    rw [← hA.mul_circ b₁ a₁ c₁, mul_comm b₁ a₁, hA.mul_circ a₁ b₁ c₁]
  have hA3 : a₁ * b₁ * circ 1 c₁ = a₁ * circ b₁ c₁ := by
    rw [← hA.eq_mul_one_circ (a₁ * b₁) c₁, hA.mul_circ a₁ b₁ c₁]
  have hB1 : diamond c₂ (a₂ * b₂) = a₂ * diamond c₂ b₂ := hB'.2.1 a₂ b₂ c₂
  have hB2 : b₂ * diamond c₂ a₂ = a₂ * diamond c₂ b₂ := by
    rw [← hB'.2.1 b₂ a₂ c₂, mul_comm b₂ a₂, hB'.2.1 a₂ b₂ c₂]
  have hB3 : a₂ * b₂ * diamond c₂ 1 = a₂ * diamond c₂ b₂ := by
    rw [mul_comm (a₂ * b₂) (diamond c₂ 1), ← hB.eq_diamond_one_mul c₂ (a₂ * b₂), hB'.2.1 a₂ b₂ c₂]
  rw [hA.circ_mul a₁ b₁ c₁, hB'.2.2 a₂ b₂ c₂, hA1, hA2, hA3, hB1, hB2, hB3,
    mul_comm (circ c₁ a₁) b₁, mul_comm (diamond a₂ c₂) b₂]
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_sub]
  abel

end Theorem29

/-! ### 6. Section 2.3 Constructions -/

section Section23

section TensorJNPA

variable {R A₁ A₂ : Type*} [CommRing R] [CommRing A₁] [Algebra R A₁] [CommRing A₂] [Algebra R A₂]

/-- Proposition 2.14 (`tensor`): The tensor-product Novikov operation
`(a₁ ⊗ a₂) ∘ (b₁ ⊗ b₂) = (a₁ ∘₁ b₁) ⊗ (a₂ * b₂) + (a₁ * b₁) ⊗ (a₂ ∘₂ b₂)` on `A₁ ⊗[R] A₂`. -/
def tensorJNPA (circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) :=
  TensorProduct.map₂ circ₁ (LinearMap.mul R A₂) + TensorProduct.map₂ (LinearMap.mul R A₁) circ₂

/-- Definitional unfolding of `tensorJNPA`. -/
theorem tensorJNPA_def (circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    tensorJNPA circ₁ circ₂ =
      TensorProduct.map₂ circ₁ (LinearMap.mul R A₂) +
        TensorProduct.map₂ (LinearMap.mul R A₁) circ₂ := by
  rfl

/-- Evaluation of `tensorJNPA` on pure tensors. -/
@[simp]
theorem tensorJNPA_tmul (circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂)
    (a₁ b₁ : A₁) (a₂ b₂ : A₂) :
    tensorJNPA circ₁ circ₂ (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂) =
      circ₁ a₁ b₁ ⊗ₜ[R] (a₂ * b₂) + (a₁ * b₁) ⊗ₜ[R] circ₂ a₂ b₂ := by
  simp only [tensorJNPA_def, LinearMap.add_apply, TensorProduct.map₂_apply_tmul,
    TensorProduct.map_tmul, LinearMap.mul_apply']

/-- Proposition 2.14 (`tensor`): The tensor product of two Jacobi Novikov-Poisson algebras is a
Jacobi Novikov-Poisson algebra with product `tensorJNPA circ₁ circ₂`. -/
theorem isJacobiNovikovPoisson_tensorJNPA {circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} (h₁ : IsJacobiNovikovPoisson circ₁)
    (h₂ : IsJacobiNovikovPoisson circ₂) :
    IsJacobiNovikovPoisson (tensorJNPA circ₁ circ₂) := by
  let P : Derivation R (A₁ ⊗[R] A₂) (A₁ ⊗[R] A₂) :=
    Derivation.tensorAdd (derivationOfJNPA h₁) (derivationOfJNPA h₂)
  let ξ : A₁ ⊗[R] A₂ := shiftOfJNPA circ₁ ⊗ₜ[R] 1 + 1 ⊗ₜ[R] shiftOfJNPA circ₂
  have heq : tensorJNPA circ₁ circ₂ = shiftMul ξ (derivationJNPA P) := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    refine TensorProduct.inductionOn x (fun a₁ a₂ ↦ ?_) (fun _ _ hx₁ hx₂ ↦ by
      simp only [map_add, LinearMap.add_apply, hx₁, hx₂])
    refine TensorProduct.inductionOn y (fun b₁ b₂ ↦ ?_) (fun _ _ hy₁ hy₂ ↦ by
      simp only [map_add, hy₁, hy₂])
    rw [tensorJNPA_tmul, shiftMul_apply, derivationJNPA_apply]
    have hc1 : circ₁ a₁ b₁ = a₁ * derivationOfJNPA h₁ b₁ + shiftOfJNPA circ₁ * a₁ * b₁ := by
      rw [h₁.eq_mul_one_circ a₁ b₁, derivationOfJNPA_apply, shiftOfJNPA_def]; ring
    have hc2 : circ₂ a₂ b₂ = a₂ * derivationOfJNPA h₂ b₂ + shiftOfJNPA circ₂ * a₂ * b₂ := by
      rw [h₂.eq_mul_one_circ a₂ b₂, derivationOfJNPA_apply, shiftOfJNPA_def]; ring
    rw [hc1, hc2, Derivation.tensorAdd_tmul]
    simp only [ξ, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  rw [heq]
  exact isJacobiNovikovPoisson_shiftMul_derivationJNPA P ξ

end TensorJNPA

section ShiftAndConformal

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Proposition 2.15 (`times`): Shifting a Jacobi Novikov-Poisson product `circ` by `ξ : A` gives
a Jacobi Novikov-Poisson algebra `(A, ·, shiftMul ξ circ)`. -/
theorem IsJacobiNovikovPoisson.shiftMul {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsJacobiNovikovPoisson circ) (ξ : A) :
    IsJacobiNovikovPoisson (arxiv_2602_12516.shiftMul ξ circ) := by
  have heq : arxiv_2602_12516.shiftMul ξ circ =
      arxiv_2602_12516.shiftMul (shiftOfJNPA circ + ξ) (derivationJNPA (derivationOfJNPA h)) := by
    ext a b
    simp only [shiftMul_apply, derivationJNPA_apply, derivationOfJNPA_apply, shiftOfJNPA_def,
      h.eq_mul_one_circ a b]
    ring
  rw [heq]
  exact isJacobiNovikovPoisson_shiftMul_derivationJNPA _ _

/-- Corollary 2.16 (`constr`): For any derivation `P : Derivation R A A` and `ξ : A`, the product
`a × b = a * P b + ξ * a * b` defines a Jacobi Novikov-Poisson algebra. -/
theorem corollary_constr (P : Derivation R A A) (ξ : A) :
    IsJacobiNovikovPoisson (shiftMul ξ (derivationJNPA P)) :=
  (isJacobiNovikovPoisson_derivationJNPA P).shiftMul ξ

/-- Proposition 2.18 (`a-star-b`, Eq. `*-Kantor`): For any `u : A`, the Kantor product
`a ∘_u b = a ∘ (u * b)` of a Jacobi Novikov-Poisson algebra `(A, ·, ∘)` is again a Jacobi
Novikov-Poisson algebra. -/
theorem IsJacobiNovikovPoisson.kantorProduct {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsJacobiNovikovPoisson circ) (u : A) :
    IsJacobiNovikovPoisson (arxiv_2602_12516.kantorProduct u circ) := by
  have heq : arxiv_2602_12516.kantorProduct u circ =
      arxiv_2602_12516.shiftMul (derivationOfJNPA h u + shiftOfJNPA circ * u)
        (derivationJNPA (u • derivationOfJNPA h)) := by
    ext a b
    have hrec : circ a (u * b) =
        a * derivationOfJNPA h (u * b) + shiftOfJNPA circ * a * (u * b) := by
      rw [h.eq_mul_one_circ a (u * b), derivationOfJNPA_apply, shiftOfJNPA_def]; ring
    simp only [kantorProduct_apply, shiftMul_apply, derivationJNPA_apply, hrec,
      Derivation.leibniz, smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact isJacobiNovikovPoisson_shiftMul_derivationJNPA _ _

/-- Remark 2.19: For any `v : A`, the right conformal deformation `a ⋄_v b = (v * a) ⋄ b` of a
right Jacobi Novikov-Poisson algebra `(A, ·, ⋄)` is again a right Jacobi Novikov-Poisson algebra.
-/
theorem IsRightJacobiNovikovPoisson.rightConformalDeform {diamond : A →ₗ[R] A →ₗ[R] A}
    (h : IsRightJacobiNovikovPoisson diamond) (v : A) :
    IsRightJacobiNovikovPoisson (arxiv_2602_12516.rightConformalDeform v diamond) := by
  rw [isRightJacobiNovikovPoisson_def] at h ⊢
  have hflip : (arxiv_2602_12516.rightConformalDeform v diamond).flip =
      arxiv_2602_12516.kantorProduct v diamond.flip := by
    ext a b
    simp only [LinearMap.flip_apply, rightConformalDeform_apply, kantorProduct_apply]
  rw [hflip]
  exact h.kantorProduct v

end ShiftAndConformal

section Example217

variable (R : Type*) [CommRing R]

/-- Example 2.17: The differential Novikov-Poisson product `f ∘ g = f * g'` on `Polynomial R`. -/
noncomputable def polyDerivCirc : Polynomial R →ₗ[R] Polynomial R →ₗ[R] Polynomial R :=
  derivationJNPA (Polynomial.derivative' (R := R))

/-- Definitional unfolding of `polyDerivCirc`. -/
theorem polyDerivCirc_def :
    polyDerivCirc R = derivationJNPA (Polynomial.derivative' (R := R)) := by
  rfl

/-- Example 2.17: The shifted product `f × g = f * g' + X * f * g` on `Polynomial R`. -/
noncomputable def polyShiftCirc : Polynomial R →ₗ[R] Polynomial R →ₗ[R] Polynomial R :=
  shiftMul Polynomial.X (polyDerivCirc R)

/-- Definitional unfolding of `polyShiftCirc`. -/
theorem polyShiftCirc_def : polyShiftCirc R = shiftMul Polynomial.X (polyDerivCirc R) := by
  rfl

/-- Example 2.17: Evaluation `X^m ∘ X^n = n • X^(m + n - 1)` for `polyDerivCirc`. -/
theorem polyDerivCirc_X_pow (m n : ℕ) :
    polyDerivCirc R (Polynomial.X ^ m) (Polynomial.X ^ n) =
      (n : R) • (Polynomial.X : Polynomial R) ^ (m + n - 1) := by
  rw [polyDerivCirc_def, derivationJNPA_apply]
  change Polynomial.X ^ m * Polynomial.derivative (Polynomial.X ^ n) = _
  rw [Polynomial.derivative_X_pow, Polynomial.smul_eq_C_mul]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_succ]
    rw [mul_left_comm, ← pow_add, Nat.add_succ, Nat.succ_sub_one]

/-- Example 2.17: Evaluation `X^m × X^n = n • X^(m + n - 1) + X^(m + n + 1)` for `polyShiftCirc`.
-/
theorem polyShiftCirc_X_pow (m n : ℕ) :
    polyShiftCirc R (Polynomial.X ^ m) (Polynomial.X ^ n) =
      (n : R) • (Polynomial.X : Polynomial R) ^ (m + n - 1) +
        (Polynomial.X : Polynomial R) ^ (m + n + 1) := by
  rw [polyShiftCirc_def, shiftMul_apply, polyDerivCirc_X_pow]
  congr 1
  calc Polynomial.X * Polynomial.X ^ m * Polynomial.X ^ n
      = Polynomial.X ^ (m + n) * Polynomial.X := by rw [pow_add]; ring
    _ = Polynomial.X ^ (m + n + 1) := (pow_succ Polynomial.X (m + n)).symm

/-- Example 2.17: `X × 1 = X ^ 2` for `polyShiftCirc`. -/
theorem polyShiftCirc_X_one :
    polyShiftCirc R Polynomial.X 1 = (Polynomial.X : Polynomial R) ^ 2 := by
  rw [polyShiftCirc_def, shiftMul_apply, polyDerivCirc_def, derivationJNPA_apply,
    Derivation.map_one_eq_zero, mul_zero, zero_add, mul_one, sq]

/-- Example 2.17: `(R[X], ·, polyDerivCirc)` is a unital differential Novikov-Poisson algebra. -/
theorem isDiffNovikovPoisson_polyDerivCirc : IsDiffNovikovPoisson (polyDerivCirc R) :=
  isDiffNovikovPoisson_derivationJNPA (Polynomial.derivative' (R := R))

/-- Example 2.17: `(R[X], ·, polyDerivCirc)` is a Jacobi Novikov-Poisson algebra. -/
theorem isJacobiNovikovPoisson_polyDerivCirc : IsJacobiNovikovPoisson (polyDerivCirc R) :=
  (isDiffNovikovPoisson_polyDerivCirc R).isJacobiNovikovPoisson

/-- Example 2.17: `(R[X], ·, polyShiftCirc)` is a Jacobi Novikov-Poisson algebra. -/
theorem isJacobiNovikovPoisson_polyShiftCirc : IsJacobiNovikovPoisson (polyShiftCirc R) :=
  corollary_constr (Polynomial.derivative' (R := R)) Polynomial.X

/-- Example 2.17: Over any nontrivial commutative ring `R`, `(R[X], ·, polyShiftCirc)` is not a
unital differential Novikov-Poisson algebra, because `X × 1 = X ^ 2 ≠ 0`. -/
theorem not_isDiffNovikovPoisson_polyShiftCirc [Nontrivial R] :
    ¬ IsDiffNovikovPoisson (polyShiftCirc R) := by
  intro h
  have h0 := h.apply_one Polynomial.X
  rw [polyShiftCirc_X_one] at h0
  have hc := congrArg (fun p : Polynomial R ↦ p.coeff 2) h0
  simp [Polynomial.coeff_X_pow] at hc

end Example217

section Example220

/-- Example 2.20: The 3-dimensional commutative associative algebra `R e₁ ⊕ R e₂ ⊕ R e₃` with
`e₁ = 1`, `e₂² = e₂`, `e₂ e₃ = e₃² = 0`, with coordinates `(c0, c1, c2)` indexed by `Fin 3`. -/
@[ext]
structure Ex220Alg (R : Type*) where
  /-- Coordinate of `e₁`. -/
  c0 : R
  /-- Coordinate of `e₂`. -/
  c1 : R
  /-- Coordinate of `e₃`. -/
  c2 : R

/-- Coercion of `Ex220Alg R` to its coordinate function `Fin 3 → R`. -/
instance instFunLikeEx220Alg {R : Type*} : FunLike (Ex220Alg R) (Fin 3) R where
  coe x i := match i with | ⟨0, _⟩ => x.c0 | ⟨1, _⟩ => x.c1 | ⟨2, _⟩ => x.c2
  coe_injective _ _ h := Ex220Alg.ext (congrFun h 0) (congrFun h 1) (congrFun h 2)

/-- Evaluation at index `0` recovers `c0`. -/
@[simp]
theorem Ex220Alg.apply_zero {R : Type*} (x : Ex220Alg R) : x 0 = x.c0 := by
  rfl

/-- Evaluation at index `1` recovers `c1`. -/
@[simp]
theorem Ex220Alg.apply_one {R : Type*} (x : Ex220Alg R) : x 1 = x.c1 := by
  rfl

/-- Evaluation at index `2` recovers `c2`. -/
@[simp]
theorem Ex220Alg.apply_two {R : Type*} (x : Ex220Alg R) : x 2 = x.c2 := by
  rfl

/-- Commutative ring structure on `Ex220Alg R` with `e₁ = 1`, `e₂² = e₂`, `e₂ e₃ = e₃² = 0`. -/
instance instCommRingEx220Alg {R : Type*} [CommRing R] : CommRing (Ex220Alg R) where
  zero := ⟨0, 0, 0⟩
  one := ⟨1, 0, 0⟩
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
  neg x := ⟨-x.c0, -x.c1, -x.c2⟩
  sub x y := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
  nsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2⟩
  zsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2⟩
  mul x y := ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c1, x.c0 * y.c2 + x.c2 * y.c0⟩
  add_assoc _ _ _ := Ex220Alg.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Ex220Alg.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := Ex220Alg.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero _ := Ex220Alg.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Ex220Alg.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := Ex220Alg.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ :=
    Ex220Alg.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
      (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ :=
    Ex220Alg.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
      (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Ex220Alg.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Ex220Alg.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := Ex220Alg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _)
  left_distrib a b c := Ex220Alg.ext (left_distrib a.c0 b.c0 c.c0)
    (by
      change a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) + a.c1 * (b.c1 + c.c1) =
        (a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1) + (a.c0 * c.c1 + a.c1 * c.c0 + a.c1 * c.c1)
      ring)
    (by
      change a.c0 * (b.c2 + c.c2) + a.c2 * (b.c0 + c.c0) =
        (a.c0 * b.c2 + a.c2 * b.c0) + (a.c0 * c.c2 + a.c2 * c.c0)
      ring)
  right_distrib a b c := Ex220Alg.ext (right_distrib a.c0 b.c0 c.c0)
    (by
      change (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 + (a.c1 + b.c1) * c.c1 =
        (a.c0 * c.c1 + a.c1 * c.c0 + a.c1 * c.c1) + (b.c0 * c.c1 + b.c1 * c.c0 + b.c1 * c.c1)
      ring)
    (by
      change (a.c0 + b.c0) * c.c2 + (a.c2 + b.c2) * c.c0 =
        (a.c0 * c.c2 + a.c2 * c.c0) + (b.c0 * c.c2 + b.c2 * c.c0)
      ring)
  zero_mul a := Ex220Alg.ext (zero_mul a.c0)
    (by change 0 * a.c1 + 0 * a.c0 + 0 * a.c1 = 0; ring)
    (by change 0 * a.c2 + 0 * a.c0 = 0; ring)
  mul_zero a := Ex220Alg.ext (mul_zero a.c0)
    (by change a.c0 * 0 + a.c1 * 0 + a.c1 * 0 = 0; ring)
    (by change a.c0 * 0 + a.c2 * 0 = 0; ring)
  mul_assoc a b c := Ex220Alg.ext (mul_assoc a.c0 b.c0 c.c0)
    (by
      change (a.c0 * b.c0) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1) * c.c0 +
        (a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1) * c.c1 =
        a.c0 * (b.c0 * c.c1 + b.c1 * c.c0 + b.c1 * c.c1) + a.c1 * (b.c0 * c.c0) +
        a.c1 * (b.c0 * c.c1 + b.c1 * c.c0 + b.c1 * c.c1)
      ring)
    (by
      change (a.c0 * b.c0) * c.c2 + (a.c0 * b.c2 + a.c2 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c2 + b.c2 * c.c0) + a.c2 * (b.c0 * c.c0)
      ring)
  one_mul a := Ex220Alg.ext (one_mul a.c0)
    (by change 1 * a.c1 + 0 * a.c0 + 0 * a.c1 = a.c1; ring)
    (by change 1 * a.c2 + 0 * a.c0 = a.c2; ring)
  mul_one a := Ex220Alg.ext (mul_one a.c0)
    (by change a.c0 * 0 + a.c1 * 1 + a.c1 * 0 = a.c1; ring)
    (by change a.c0 * 0 + a.c2 * 1 = a.c2; ring)
  mul_comm a b := Ex220Alg.ext (mul_comm a.c0 b.c0)
    (by
      change a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1 = b.c0 * a.c1 + b.c1 * a.c0 + b.c1 * a.c1
      ring)
    (by change a.c0 * b.c2 + a.c2 * b.c0 = b.c0 * a.c2 + b.c2 * a.c0; ring)

section Ex220RingLemmas

variable {R : Type*} [CommRing R]

/-- Zero coordinate `c0`. -/
@[simp] theorem Ex220Alg.zero_c0 : (0 : Ex220Alg R).c0 = 0 := by rfl
/-- Zero coordinate `c1`. -/
@[simp] theorem Ex220Alg.zero_c1 : (0 : Ex220Alg R).c1 = 0 := by rfl
/-- Zero coordinate `c2`. -/
@[simp] theorem Ex220Alg.zero_c2 : (0 : Ex220Alg R).c2 = 0 := by rfl
/-- Unit coordinate `c0`. -/
@[simp] theorem Ex220Alg.one_c0 : (1 : Ex220Alg R).c0 = 1 := by rfl
/-- Unit coordinate `c1`. -/
@[simp] theorem Ex220Alg.one_c1 : (1 : Ex220Alg R).c1 = 0 := by rfl
/-- Unit coordinate `c2`. -/
@[simp] theorem Ex220Alg.one_c2 : (1 : Ex220Alg R).c2 = 0 := by rfl
/-- Addition coordinate `c0`. -/
@[simp] theorem Ex220Alg.add_c0 (x y : Ex220Alg R) : (x + y).c0 = x.c0 + y.c0 := by rfl
/-- Addition coordinate `c1`. -/
@[simp] theorem Ex220Alg.add_c1 (x y : Ex220Alg R) : (x + y).c1 = x.c1 + y.c1 := by rfl
/-- Addition coordinate `c2`. -/
@[simp] theorem Ex220Alg.add_c2 (x y : Ex220Alg R) : (x + y).c2 = x.c2 + y.c2 := by rfl
/-- Negation coordinate `c0`. -/
@[simp] theorem Ex220Alg.neg_c0 (x : Ex220Alg R) : (-x).c0 = -x.c0 := by rfl
/-- Negation coordinate `c1`. -/
@[simp] theorem Ex220Alg.neg_c1 (x : Ex220Alg R) : (-x).c1 = -x.c1 := by rfl
/-- Negation coordinate `c2`. -/
@[simp] theorem Ex220Alg.neg_c2 (x : Ex220Alg R) : (-x).c2 = -x.c2 := by rfl
/-- Subtraction coordinate `c0`. -/
@[simp] theorem Ex220Alg.sub_c0 (x y : Ex220Alg R) : (x - y).c0 = x.c0 - y.c0 := by rfl
/-- Subtraction coordinate `c1`. -/
@[simp] theorem Ex220Alg.sub_c1 (x y : Ex220Alg R) : (x - y).c1 = x.c1 - y.c1 := by rfl
/-- Subtraction coordinate `c2`. -/
@[simp] theorem Ex220Alg.sub_c2 (x y : Ex220Alg R) : (x - y).c2 = x.c2 - y.c2 := by rfl
/-- Multiplication coordinate `c0`. -/
@[simp] theorem Ex220Alg.mul_c0 (x y : Ex220Alg R) : (x * y).c0 = x.c0 * y.c0 := by rfl
/-- Multiplication coordinate `c1`. -/
@[simp] theorem Ex220Alg.mul_c1 (x y : Ex220Alg R) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c1 := by
  rfl
/-- Multiplication coordinate `c2`. -/
@[simp] theorem Ex220Alg.mul_c2 (x y : Ex220Alg R) :
    (x * y).c2 = x.c0 * y.c2 + x.c2 * y.c0 := by
  rfl

end Ex220RingLemmas

/-- `R`-algebra structure on `Ex220Alg R`. -/
instance instAlgebraEx220Alg {R : Type*} [CommRing R] : Algebra R (Ex220Alg R) where
  smul r x := ⟨r * x.c0, r * x.c1, r * x.c2⟩
  algebraMap :=
    { toFun r := ⟨r, 0, 0⟩
      map_one' := Ex220Alg.ext (by simp) (by simp) (by simp)
      map_mul' _ _ := Ex220Alg.ext (by simp) (by simp) (by simp)
      map_zero' := Ex220Alg.ext (by simp) (by simp) (by simp)
      map_add' _ _ := Ex220Alg.ext (by simp) (by simp) (by simp) }
  commutes' _ _ := mul_comm _ _
  smul_def' r x := Ex220Alg.ext
    (by change r * x.c0 = _; simp)
    (by change r * x.c1 = _; simp)
    (by change r * x.c2 = _; simp)

/-- Scalar multiplication coordinate `c0`. -/
@[simp] theorem Ex220Alg.smul_c0 {R : Type*} [CommRing R] (r : R) (x : Ex220Alg R) :
    (r • x).c0 = r * x.c0 := by
  rfl

/-- Scalar multiplication coordinate `c1`. -/
@[simp] theorem Ex220Alg.smul_c1 {R : Type*} [CommRing R] (r : R) (x : Ex220Alg R) :
    (r • x).c1 = r * x.c1 := by
  rfl

/-- Scalar multiplication coordinate `c2`. -/
@[simp] theorem Ex220Alg.smul_c2 {R : Type*} [CommRing R] (r : R) (x : Ex220Alg R) :
    (r • x).c2 = r * x.c2 := by
  rfl

/-- First basis vector `e₁ = (1, 0, 0) = 1` of `Ex220Alg R`. -/
def ex220E1 (R : Type*) [CommRing R] : Ex220Alg R := ⟨1, 0, 0⟩

/-- Second basis vector `e₂ = (0, 1, 0)` of `Ex220Alg R`. -/
def ex220E2 (R : Type*) [CommRing R] : Ex220Alg R := ⟨0, 1, 0⟩

/-- Third basis vector `e₃ = (0, 0, 1)` of `Ex220Alg R`. -/
def ex220E3 (R : Type*) [CommRing R] : Ex220Alg R := ⟨0, 0, 1⟩

/-- Example 2.20: Basis multiplication `e₂ * e₂ = e₂`. -/
theorem ex220E2_mul_self (R : Type*) [CommRing R] : ex220E2 R * ex220E2 R = ex220E2 R :=
  Ex220Alg.ext (by simp [ex220E2]) (by simp [ex220E2]) (by simp [ex220E2])

/-- Example 2.20: Basis multiplication `e₂ * e₃ = 0`. -/
theorem ex220E2_mul_e3 (R : Type*) [CommRing R] : ex220E2 R * ex220E3 R = 0 :=
  Ex220Alg.ext (by simp [ex220E2, ex220E3]) (by simp [ex220E2, ex220E3])
    (by simp [ex220E2, ex220E3])

/-- Example 2.20: Basis multiplication `e₃ * e₃ = 0`. -/
theorem ex220E3_mul_self (R : Type*) [CommRing R] : ex220E3 R * ex220E3 R = 0 :=
  Ex220Alg.ext (by simp [ex220E3]) (by simp [ex220E3]) (by simp [ex220E3])

/-- Example 2.20: The Novikov product `x ∘ y = x 0 * (y 0 - y 2) • e₃` with nonzero basis products
`e₁ ∘ e₁ = e₃` and `e₁ ∘ e₃ = -e₃`. -/
def ex220Circ (R : Type*) [CommRing R] : Ex220Alg R →ₗ[R] Ex220Alg R →ₗ[R] Ex220Alg R :=
  LinearMap.mk₂ R (fun x y ↦ ⟨0, 0, x.c0 * (y.c0 - y.c2)⟩)
    (fun _ _ _ ↦ Ex220Alg.ext (by simp) (by simp) (by simp; ring))
    (fun _ _ _ ↦ Ex220Alg.ext (by simp) (by simp) (by simp; ring))
    (fun _ _ _ ↦ Ex220Alg.ext (by simp) (by simp) (by simp; ring))
    (fun _ _ _ ↦ Ex220Alg.ext (by simp) (by simp) (by simp; ring))

/-- Pointwise evaluation of `ex220Circ`. -/
@[simp]
theorem ex220Circ_apply {R : Type*} [CommRing R] (x y : Ex220Alg R) :
    ex220Circ R x y = ⟨0, 0, x.c0 * (y.c0 - y.c2)⟩ := by
  rfl

/-- Basis evaluation `e₁ ∘ e₁ = e₃` of `ex220Circ`. -/
theorem ex220Circ_e1_e1 (R : Type*) [CommRing R] :
    ex220Circ R (ex220E1 R) (ex220E1 R) = ex220E3 R :=
  Ex220Alg.ext (by simp [ex220E3]) (by simp [ex220E3]) (by simp [ex220E1, ex220E3])

/-- Basis evaluation `e₁ ∘ e₃ = -e₃` of `ex220Circ`. -/
theorem ex220Circ_e1_e3 (R : Type*) [CommRing R] :
    ex220Circ R (ex220E1 R) (ex220E3 R) = -ex220E3 R :=
  Ex220Alg.ext (by simp [ex220E3]) (by simp [ex220E3]) (by simp [ex220E1, ex220E3])

/-- Example 2.20: `(Ex220Alg R, ·, ex220Circ R)` is a Jacobi Novikov-Poisson algebra. -/
theorem isJacobiNovikovPoisson_ex220Circ (R : Type*) [CommRing R] :
    IsJacobiNovikovPoisson (ex220Circ R) := by
  rw [isJacobiNovikovPoisson_iff, isNovikov_iff]
  refine ⟨⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · exact Ex220Alg.ext (by simp) (by simp) (by simp; ring)
  · exact Ex220Alg.ext (by simp) (by simp) (by simp)
  · exact Ex220Alg.ext (by simp) (by simp) (by simp; ring)
  · exact Ex220Alg.ext (by simp) (by simp) (by simp; ring)

/-- Example 2.20: Over any nontrivial commutative ring `R`, `(Ex220Alg R, ·, ex220Circ R)` is not
a unital differential Novikov-Poisson algebra. -/
theorem not_isDiffNovikovPoisson_ex220Circ (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsDiffNovikovPoisson (ex220Circ R) := by
  intro h
  have h0 := congrArg Ex220Alg.c2 (h.apply_one (ex220E1 R))
  simp [ex220E1] at h0

/-- Example 2.20: Characterization of units in `Ex220Alg k` over a field `k`:
`IsUnit u ↔ u 0 ≠ 0 ∧ u 0 + u 1 ≠ 0`. -/
theorem isUnit_ex220Alg_iff {k : Type*} [Field k] (u : Ex220Alg k) :
    IsUnit u ↔ u 0 ≠ 0 ∧ u 0 + u 1 ≠ 0 := by
  simp only [Ex220Alg.apply_zero, Ex220Alg.apply_one]
  constructor
  · rintro ⟨w, rfl⟩
    let w' : Ex220Alg k := ↑(w⁻¹ : (Ex220Alg k)ˣ)
    have hmul : (w : Ex220Alg k) * w' = 1 := w.mul_inv
    have h0 : (w : Ex220Alg k).c0 * w'.c0 = 1 := by simpa using congrArg Ex220Alg.c0 hmul
    have h1 : (w : Ex220Alg k).c0 * w'.c1 + (w : Ex220Alg k).c1 * w'.c0 +
        (w : Ex220Alg k).c1 * w'.c1 = 0 := by simpa using congrArg Ex220Alg.c1 hmul
    have h01 : ((w : Ex220Alg k).c0 + (w : Ex220Alg k).c1) * (w'.c0 + w'.c1) = 1 := by
      linear_combination h0 + h1
    exact ⟨left_ne_zero_of_mul_eq_one h0, left_ne_zero_of_mul_eq_one h01⟩
  · rintro ⟨h0, h01⟩
    let v : Ex220Alg k :=
      ⟨(u.c0)⁻¹, (u.c0 + u.c1)⁻¹ - (u.c0)⁻¹, -((u.c0)⁻¹ * (u.c0)⁻¹ * u.c2)⟩
    have huv : u * v = 1 := by
      refine Ex220Alg.ext ?_ ?_ ?_
      · simp [v, mul_inv_cancel₀ h0]
      · simp only [Ex220Alg.mul_c1, Ex220Alg.one_c1, v]
        field_simp [h0, h01]; ring
      · simp only [Ex220Alg.mul_c2, Ex220Alg.one_c2, v]
        field_simp [h0]; ring
    exact isUnit_iff_exists_inv.mpr ⟨v, huv⟩

/-- Example 2.20: Explicit formula for the Kantor / `u`-conformal deformation
`kantorProduct u (ex220Circ R)`. -/
theorem kantorProduct_ex220Circ_apply {R : Type*} [CommRing R] (u x y : Ex220Alg R) :
    kantorProduct u (ex220Circ R) x y = ⟨0, 0, x.c0 * ((u.c0 - u.c2) * y.c0 - u.c0 * y.c2)⟩ := by
  rw [kantorProduct_apply]
  exact Ex220Alg.ext (by simp) (by simp) (by simp; ring)

/-- Example 2.20: Basis evaluation `e₁ ∘_u e₁ = (u 0 - u 2) • e₃`. -/
theorem kantorProduct_ex220Circ_e1_e1 {R : Type*} [CommRing R] (u : Ex220Alg R) :
    kantorProduct u (ex220Circ R) (ex220E1 R) (ex220E1 R) = (u 0 - u 2) • ex220E3 R := by
  rw [kantorProduct_ex220Circ_apply]
  exact Ex220Alg.ext (by simp [ex220E3]) (by simp [ex220E3]) (by simp [ex220E1, ex220E3])

/-- Example 2.20: Basis evaluation `e₁ ∘_u e₃ = (-u 0) • e₃`. -/
theorem kantorProduct_ex220Circ_e1_e3 {R : Type*} [CommRing R] (u : Ex220Alg R) :
    kantorProduct u (ex220Circ R) (ex220E1 R) (ex220E3 R) = (-u 0) • ex220E3 R := by
  rw [kantorProduct_ex220Circ_apply]
  exact Ex220Alg.ext (by simp [ex220E3]) (by simp [ex220E3]) (by simp [ex220E1, ex220E3])

/-- Example 2.20: When `u 2 = u 0`, the conformal deformation `kantorProduct u (ex220Circ R)` is a
unital differential Novikov-Poisson algebra (in particular for any unit `u` with `u 0 ≠ 0`,
`u 0 + u 1 ≠ 0`, `u 2 = u 0`). -/
theorem isDiffNovikovPoisson_kantorProduct_ex220Circ {R : Type*} [CommRing R] {u : Ex220Alg R}
    (hu : u 2 = u 0) : IsDiffNovikovPoisson (kantorProduct u (ex220Circ R)) := by
  rw [isDiffNovikovPoisson_iff_isJacobiNovikovPoisson_apply_one]
  refine ⟨(isJacobiNovikovPoisson_ex220Circ R).kantorProduct u, fun a ↦ ?_⟩
  rw [kantorProduct_ex220Circ_apply]
  simp only [Ex220Alg.apply_two, Ex220Alg.apply_zero] at hu
  exact Ex220Alg.ext (by simp) (by simp) (by simp [hu])

end Example220

section Proposition221

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The tensor-product unit `u ⊗ v : (A ⊗[R] B)ˣ` built from units `u : Aˣ` and `v : Bˣ`. -/
def tensorUnits (u : Aˣ) (v : Bˣ) : (A ⊗[R] B)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom.toMonoidHom u *
    Units.map (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom.toMonoidHom v

/-- Underlying value of `tensorUnits u v` is `(u : A) ⊗ₜ[R] (v : B)`. -/
@[simp]
theorem tensorUnits_val (u : Aˣ) (v : Bˣ) :
    ((tensorUnits (R := R) u v : (A ⊗[R] B)ˣ) : A ⊗[R] B) = (u : A) ⊗ₜ[R] (v : B) := by
  simp [tensorUnits, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- Underlying value of `(tensorUnits u v)⁻¹` is `(u⁻¹ : A) ⊗ₜ[R] (v⁻¹ : B)`. -/
@[simp]
theorem tensorUnits_inv_val (u : Aˣ) (v : Bˣ) :
    (((tensorUnits (R := R) u v)⁻¹ : (A ⊗[R] B)ˣ) : A ⊗[R] B) =
      ((u⁻¹ : Aˣ) : A) ⊗ₜ[R] ((v⁻¹ : Bˣ) : B) := by
  simp [tensorUnits, mul_inv_rev, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- Proposition 2.21: The tensor-product Jacobi bracket formed from the `u`-conformal deformation of
`(A, ·, ∘)` and the `v`-conformal deformation of `(B, ·, ⋄)` coincides with the `(u ⊗ v)`-conformal
gauge deformation `LinearMap.jacobiConformalGauge` of `tensorJacobiBracket circ diamond`. -/
theorem tensorJacobiBracket_conformalDeform {circ : A →ₗ[R] A →ₗ[R] A}
    {diamond : B →ₗ[R] B →ₗ[R] B} (hA : IsJacobiNovikovPoisson circ)
    (hB : IsRightJacobiNovikovPoisson diamond) (u : Aˣ) (v : Bˣ) :
    tensorJacobiBracket (kantorProduct (u : A) circ) (rightConformalDeform (v : B) diamond) =
      LinearMap.jacobiConformalGauge (tensorJacobiBracket circ diamond)
        (tensorUnits (R := R) u v) := by
  have hB1 : ∀ x y z : B, diamond z (x * y) = x * diamond z y :=
    ((isRightJacobiNovikovPoisson_iff diamond).mp hB).2.1
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  refine TensorProduct.inductionOn x (fun a₁ a₂ ↦ ?_) (fun _ _ hx₁ hx₂ ↦ by
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂])
  refine TensorProduct.inductionOn y (fun b₁ b₂ ↦ ?_) (fun _ _ hy₁ hy₂ ↦ by
    simp only [map_add, hy₁, hy₂])
  simp only [LinearMap.jacobiConformalGauge_apply, tensorUnits_val, tensorUnits_inv_val,
    Algebra.TensorProduct.tmul_mul_tmul, tensorJacobiBracket_tmul, kantorProduct_apply,
    rightConformalDeform_apply, mul_sub]
  rw [hA.mul_circ (u : A) a₁ ((u : A) * b₁), hA.mul_circ (u : A) b₁ ((u : A) * a₁),
    hB1 (v : B) b₂ ((v : B) * a₂), hB1 (v : B) a₂ ((v : B) * b₂)]
  simp only [← mul_assoc, u.inv_mul, v.inv_mul, one_mul]

end Proposition221

end Section23

end Papers.arxiv_2602_12516
