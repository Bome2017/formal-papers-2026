module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing-Sheng Lin, Tai-Hua Heng, "Deformation
   quantization for systems with second-class constraints in deformed fermionic phase space",
   arXiv:2603.23411, https://arxiv.org/abs/2603.23411, DOI:
   https://doi.org/10.1142/S0217732322501073. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
public import Papers.arxiv_2603_23411.OddPhaseSpace

/-!
# Dirac Brackets for Second-Class Constraints and Moyal Cliffordization

This module formalizes the Dirac bracket for second-class constraints and the Moyal star-product
Cliffordization on odd phase spaces from Sections 2 and 3 of Lin and Heng, *Deformation
quantization for systems with second-class constraints in deformed fermionic phase space*
(`arXiv:2603.23411`).

1. **Dirac bracket (`diracBracket`)**: given an odd super-Poisson bracket `B` on
   `ExteriorAlgebra R (Fin m → R)`, second-class constraints
   `χ : Fin l → ExteriorAlgebra R (Fin m → R)`, and inverse constraint-bracket matrix
   `Cinv : Matrix (Fin l) (Fin l) R`, we define
   `{F, G}_D = B F G - ∑ α, ∑ β, Cinv α β • (B F (χ α) * B (χ β) G)`, prove strong constraint
   annihilation `{F, χ_γ}_D = 0` and `{χ_γ, G}_D = 0`, and establish that `diracBracket B χ Cinv`
   preserves `Superalgebra.IsSuperPoissonBracket` for odd second-class constraints with symmetric
   `Cinv`.
2. **Moyal Cliffordization (`moyalStar`)**: when `2` is invertible in `R` and `A` is symmetric, we
   transport the Clifford multiplication of `CliffordAlgebra (moyalQuadraticForm A)` along
   `CliffordAlgebra.equivExterior (moyalQuadraticForm A)`, proving associativity, unitality,
   Clifford anticommutation `{θ_i, θ_j}_* = algebraMap R _ (A i j)`, left/right generator
   expansions, and the sign comparison with `rawExpMoyalStar A := moyalStar (-A)`.

## Main declarations

- `Papers.arxiv_2603_23411.diracBracket`,
  `Papers.arxiv_2603_23411.diracBracket_constraint_right`,
  `Papers.arxiv_2603_23411.diracBracket_constraint_left`,
  `Papers.arxiv_2603_23411.isSuperPoissonBracket_diracBracket`: Dirac bracket for second-class
  constraints, strong constraint annihilation, and super-Poisson bracket structure.
- `Papers.arxiv_2603_23411.moyalBilinForm`, `Papers.arxiv_2603_23411.moyalQuadraticForm`,
  `Papers.arxiv_2603_23411.moyalStar`, `Papers.arxiv_2603_23411.moyalStar_assoc`,
  `Papers.arxiv_2603_23411.moyalStar_anticomm_gen`,
  `Papers.arxiv_2603_23411.moyalStar_grassmannGen_mul`,
  `Papers.arxiv_2603_23411.moyalStar_mul_grassmannGen`,
  `Papers.arxiv_2603_23411.rawExpMoyalStar`: Moyal star-product Cliffordization on
  `ExteriorAlgebra R (Fin m → R)` and generator anticommutation laws.

## Source correspondence

- `DeformNAC.tex`:
  - Dirac bracket for second-class constraints (Eq. (9)):
    `diracBracket`, `diracBracket_constraint_right`, `diracBracket_constraint_left`,
    `isSuperPoissonBracket_diracBracket`.
  - Moyal star-product Cliffordization (Eqs. (10)–(11) and Eqs. (22)–(24)):
    `moyalQuadraticForm`, `moyalStar`, `moyalStar_assoc`, `moyalStar_anticomm_gen`,
    `moyalStar_grassmannGen_mul`, `moyalStar_mul_grassmannGen`, `rawExpMoyalStar`.

## Formalization Notes

- In Section 2, Eq. (10) writes the Moyal star product with exponent `-(i ħ / 2) A_{ij} ←∂_{z_i}
  →∂_{z_j}`, whose linear term matches `+(i ħ / 2) {F, G}_{df}` under the right-derivative sign
  convention `θ_β ←∂_{θ_α} = -δ_{αβ}` of Eq. (6). In Section 3, Eqs. (22)–(24) omit the minus sign
  in the exponent `exp(+(1/2) ←∂_{θ_α} A_{αβ} →∂_{θ_β})` while asserting `{θ_i, θ_j}_* = +A_{ij}`.
  Here `moyalStar A` realizes the Cliffordization with `{θ_i, θ_j}_* = +A_{ij}`, while
  `rawExpMoyalStar A := moyalStar (-A)` captures the literal `+1/2` exponent sign convention.
-/

@[expose] public section

namespace Papers.arxiv_2603_23411

open PaperLib

/-! ### 1. Dirac bracket for second-class constraints -/

section DiracBracket

variable {R : Type*} [CommRing R] {m l : ℕ}

private lemma units_smul_mul_left_dm {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    (u • a) * b = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mul_units_smul_right_dm {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma smul_units_smul_comm_dm {M : Type*} [AddCommGroup M] [Module R M]
    (r : R) (u : ℤˣ) (x : M) :
    r • (u • x) = u • (r • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul_dm {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) :
    f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The Dirac bracket
`{F, G}_D = B F G - ∑ α, ∑ β, Cinv α β • (B F (χ α) * B (χ β) G)`
associated to an odd Poisson bracket `B`, second-class constraints `χ : Fin l → ...`, and inverse
constraint-bracket matrix `Cinv : Matrix (Fin l) (Fin l) R`. -/
def diracBracket
    (B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R))
    (χ : Fin l → ExteriorAlgebra R (Fin m → R))
    (Cinv : Matrix (Fin l) (Fin l) R) :
    ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R) :=
  LinearMap.mk₂ R
    (fun F G ↦ B F G - ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B F (χ α) * B (χ β) G))
    (fun F₁ F₂ G ↦ by
      simp only [map_add, LinearMap.add_apply, add_mul, smul_add, Finset.sum_add_distrib,
        sub_add_sub_comm])
    (fun r F G ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_comm (Cinv _ _) r,
        ← Finset.smul_sum, smul_sub])
    (fun F G₁ G₂ ↦ by
      simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib, sub_add_sub_comm])
    (fun r F G ↦ by
      simp only [map_smul, mul_smul_comm, smul_comm (Cinv _ _) r, ← Finset.smul_sum, smul_sub])

/-- Definitional unfolding of `diracBracket B χ Cinv`. -/
theorem diracBracket_def
    (B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R))
    (χ : Fin l → ExteriorAlgebra R (Fin m → R))
    (Cinv : Matrix (Fin l) (Fin l) R) :
    diracBracket B χ Cinv =
      LinearMap.mk₂ R
        (fun F G ↦ B F G - ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B F (χ α) * B (χ β) G))
        (fun F₁ F₂ G ↦ by
          simp only [map_add, LinearMap.add_apply, add_mul, smul_add, Finset.sum_add_distrib,
            sub_add_sub_comm])
        (fun r F G ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_comm (Cinv _ _) r,
            ← Finset.smul_sum, smul_sub])
        (fun F G₁ G₂ ↦ by
          simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib, sub_add_sub_comm])
        (fun r F G ↦ by
          simp only [map_smul, mul_smul_comm, smul_comm (Cinv _ _) r, ← Finset.smul_sum,
            smul_sub]) := rfl

/-- Pointwise evaluation of `diracBracket B χ Cinv F G`. -/
@[simp, grind =]
theorem diracBracket_apply
    (B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R))
    (χ : Fin l → ExteriorAlgebra R (Fin m → R))
    (Cinv : Matrix (Fin l) (Fin l) R)
    (F G : ExteriorAlgebra R (Fin m → R)) :
    diracBracket B χ Cinv F G =
      B F G - ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B F (χ α) * B (χ β) G) := rfl

/-- Every second-class constraint `χ γ` has vanishing right Dirac bracket `{F, χ_γ}_D = 0`. -/
theorem diracBracket_constraint_right
    {B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R)}
    {χ : Fin l → ExteriorAlgebra R (Fin m → R)}
    {C Cinv : Matrix (Fin l) (Fin l) R}
    (hC : ∀ α β : Fin l, B (χ α) (χ β) = algebraMap R _ (C α β))
    (hCinv : Cinv * C = 1)
    (F : ExteriorAlgebra R (Fin m → R)) (γ : Fin l) :
    diracBracket B χ Cinv F (χ γ) = 0 := by
  rw [diracBracket_apply, sub_eq_zero]
  simp only [hC, ← Algebra.commutes (C _ _), ← Algebra.smul_def, smul_smul]
  have hrow : ∀ α : Fin l,
      (∑ β : Fin l, (Cinv α β * C β γ) • B F (χ α)) =
        (if α = γ then (1 : R) else 0) • B F (χ α) := by
    intro α
    rw [← Finset.sum_smul]
    have hmul : (∑ β : Fin l, Cinv α β * C β γ) = (Cinv * C) α γ := rfl
    rw [hmul, hCinv, Matrix.one_apply]
  simp_rw [hrow, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Every second-class constraint `χ γ` has vanishing left Dirac bracket `{χ_γ, G}_D = 0`. -/
theorem diracBracket_constraint_left
    {B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R)}
    {χ : Fin l → ExteriorAlgebra R (Fin m → R)}
    {C Cinv : Matrix (Fin l) (Fin l) R}
    (hC : ∀ α β : Fin l, B (χ α) (χ β) = algebraMap R _ (C α β))
    (hCinv : C * Cinv = 1)
    (γ : Fin l) (G : ExteriorAlgebra R (Fin m → R)) :
    diracBracket B χ Cinv (χ γ) G = 0 := by
  rw [diracBracket_apply, sub_eq_zero]
  simp only [hC, ← Algebra.smul_def, smul_smul]
  rw [Finset.sum_comm]
  have hcol : ∀ β : Fin l,
      (∑ α : Fin l, (Cinv α β * C γ α) • B (χ β) G) =
        (if γ = β then (1 : R) else 0) • B (χ β) G := by
    intro β
    rw [← Finset.sum_smul]
    have hmul : (∑ α : Fin l, Cinv α β * C γ α) = (C * Cinv) γ β := by
      change (∑ α : Fin l, Cinv α β * C γ α) = ∑ α : Fin l, C γ α * Cinv α β
      exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
    rw [hmul, hCinv, Matrix.one_apply]
  have hsum :
      (∑ β : Fin l, ∑ α : Fin l, (Cinv α β * C γ α) • B (χ β) G) =
        ∑ β : Fin l, (if γ = β then (1 : R) else 0) • B (χ β) G :=
    Finset.sum_congr rfl fun β _ ↦ hcol β
  rw [hsum]
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp

private lemma diracBracket_mem
    {B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R)}
    (hB : Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R))) B)
    {χ : Fin l → ExteriorAlgebra R (Fin m → R)}
    (hχ : ∀ α : Fin l, χ α ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) 1)
    (Cinv : Matrix (Fin l) (Fin l) R)
    {p q : ZMod 2} {a b : ExteriorAlgebra R (Fin m → R)}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q) :
    diracBracket B χ Cinv a b ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) (p + q) := by
  rw [diracBracket_apply]
  refine sub_mem (hB.mem ha hb) (Submodule.sum_mem _ fun α _ ↦ Submodule.sum_mem _ fun β _ ↦
    Submodule.smul_mem _ _ ?_)
  have hpq : (p + 1) + (1 + q) = p + q := by
    rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one q with rfl | rfl <;> decide
  exact hpq ▸ SetLike.mul_mem_graded (hB.mem ha (hχ α)) (hB.mem (hχ β) hb)

private lemma diracBracket_skew
    {B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R)}
    (hB : Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R))) B)
    {χ : Fin l → ExteriorAlgebra R (Fin m → R)}
    (hχ : ∀ α : Fin l, χ α ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) 1)
    {Cinv : Matrix (Fin l) (Fin l) R} (hCinvSymm : Cinv.IsSymm)
    {p q : ZMod 2} {a b : ExteriorAlgebra R (Fin m → R)}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q) :
    diracBracket B χ Cinv a b =
      -(Superalgebra.koszulSign p q • diracBracket B χ Cinv b a) := by
  rw [diracBracket_apply, diracBracket_apply, hB.skew ha hb, smul_sub, neg_sub, sub_eq_add_neg,
    sub_eq_add_neg, add_comm]
  congr 1
  rw [neg_eq_iff_add_eq_zero, Finset.smul_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [hB.skew ha (hχ β), hB.skew (hχ α) hb, neg_mul, mul_neg, neg_neg,
    units_smul_mul_left_dm, mul_units_smul_right_dm, smul_smul,
    Superalgebra.IsSuperCommutative.mul_comm_koszul
      (hB.mem (hχ β) ha) (hB.mem hb (hχ α)),
    smul_smul, ← smul_units_smul_comm_dm, hCinvSymm.apply α β, ← smul_add]
  have hzero :
      (Superalgebra.koszulSign p 1 * Superalgebra.koszulSign 1 q *
        Superalgebra.koszulSign (1 + p) (q + 1)) • (B b (χ α) * B (χ β) a) +
      Superalgebra.koszulSign p q • (B b (χ α) * B (χ β) a) = 0 := by
    simp only [Units.smul_def, Units.val_mul]
    rw [← add_smul]
    have hsign : ((Superalgebra.koszulSign p 1 * Superalgebra.koszulSign 1 q *
        Superalgebra.koszulSign (1 + p) (q + 1)) : ℤ) +
        (Superalgebra.koszulSign p q : ℤ) = 0 := by
      rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one q with rfl | rfl <;> decide
    rw [hsign, zero_smul]
  rw [hzero, smul_zero]

private lemma diracBracket_leibniz_right
    {B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R)}
    (hB : Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R))) B)
    {χ : Fin l → ExteriorAlgebra R (Fin m → R)}
    (hχ : ∀ α : Fin l, χ α ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) 1)
    (Cinv : Matrix (Fin l) (Fin l) R)
    {p q : ZMod 2} {a b : ExteriorAlgebra R (Fin m → R)}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q)
    (c : ExteriorAlgebra R (Fin m → R)) :
    diracBracket B χ Cinv a (b * c) =
      diracBracket B χ Cinv a b * c +
        Superalgebra.koszulSign p q • (b * diracBracket B χ Cinv a c) := by
  rw [diracBracket_apply, diracBracket_apply, diracBracket_apply, hB.leibniz_right ha hb c,
    sub_mul, mul_sub, smul_sub, sub_add_sub_comm]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hB.leibniz_right (hχ β) hb c, mul_add, mul_units_smul_right_dm,
    ← mul_assoc (B a (χ α)) b,
    Superalgebra.IsSuperCommutative.mul_comm_koszul (hB.mem ha (hχ α)) hb,
    units_smul_mul_left_dm, mul_assoc, smul_smul, smul_add, smul_mul_assoc,
    smul_units_smul_comm_dm, mul_smul_comm]
  have hsign : Superalgebra.koszulSign 1 q * Superalgebra.koszulSign (p + 1) q =
      Superalgebra.koszulSign p q := by
    rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one q with rfl | rfl <;> decide
  rw [← mul_assoc (B a (χ α)), hsign]

private noncomputable def diracJacobiSingle
    (B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R))
    (χ : Fin l → ExteriorAlgebra R (Fin m → R)) (Cinv : Matrix (Fin l) (Fin l) R)
    (x y z : ExteriorAlgebra R (Fin m → R)) : ExteriorAlgebra R (Fin m → R) :=
  ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B (B x y) (χ α) * B (χ β) z)

private noncomputable def diracJacobiDouble1
    (B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R))
    (χ : Fin l → ExteriorAlgebra R (Fin m → R)) (Cinv : Matrix (Fin l) (Fin l) R)
    (x y z : ExteriorAlgebra R (Fin m → R)) : ExteriorAlgebra R (Fin m → R) :=
  ∑ α : Fin l, ∑ β : Fin l, ∑ γ : Fin l, ∑ δ : Fin l,
    (Cinv α β * Cinv γ δ) • ((B (B x (χ α)) (χ γ) * B (χ β) y) * B (χ δ) z)

private noncomputable def diracJacobiDouble2
    (B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R))
    (χ : Fin l → ExteriorAlgebra R (Fin m → R)) (Cinv : Matrix (Fin l) (Fin l) R)
    (x y z : ExteriorAlgebra R (Fin m → R)) : ExteriorAlgebra R (Fin m → R) :=
  ∑ α : Fin l, ∑ β : Fin l, ∑ γ : Fin l, ∑ δ : Fin l,
    (Cinv α β * Cinv γ δ) • (B x (χ α) * (B (B (χ β) y) (χ γ) * B (χ δ) z))

private lemma sum4_γδαβ_to_αβγδ {M : Type*} [AddCommMonoid M]
    (f : Fin l → Fin l → Fin l → Fin l → M) :
    (∑ γ : Fin l, ∑ δ : Fin l, ∑ α : Fin l, ∑ β : Fin l, f α β γ δ) =
      ∑ α : Fin l, ∑ β : Fin l, ∑ γ : Fin l, ∑ δ : Fin l, f α β γ δ := by
  have h1 : (∑ γ : Fin l, ∑ δ : Fin l, ∑ α : Fin l, ∑ β : Fin l, f α β γ δ) =
      ∑ γ : Fin l, ∑ α : Fin l, ∑ δ : Fin l, ∑ β : Fin l, f α β γ δ :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h2 : (∑ γ : Fin l, ∑ α : Fin l, ∑ δ : Fin l, ∑ β : Fin l, f α β γ δ) =
      ∑ γ : Fin l, ∑ α : Fin l, ∑ β : Fin l, ∑ δ : Fin l, f α β γ δ :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h3 : (∑ γ : Fin l, ∑ α : Fin l, ∑ β : Fin l, ∑ δ : Fin l, f α β γ δ) =
      ∑ α : Fin l, ∑ γ : Fin l, ∑ β : Fin l, ∑ δ : Fin l, f α β γ δ :=
    Finset.sum_comm
  have h4 : (∑ α : Fin l, ∑ γ : Fin l, ∑ β : Fin l, ∑ δ : Fin l, f α β γ δ) =
      ∑ α : Fin l, ∑ β : Fin l, ∑ γ : Fin l, ∑ δ : Fin l, f α β γ δ :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, h2, h3, h4]

private lemma sum4_δγαβ_to_αβγδ {M : Type*} [AddCommMonoid M]
    (f : Fin l → Fin l → Fin l → Fin l → M) :
    (∑ δ : Fin l, ∑ γ : Fin l, ∑ α : Fin l, ∑ β : Fin l, f α β γ δ) =
      ∑ α : Fin l, ∑ β : Fin l, ∑ γ : Fin l, ∑ δ : Fin l, f α β γ δ := by
  rw [Finset.sum_comm]
  exact sum4_γδαβ_to_αβγδ f

private lemma diracBracket_nested_hom
    {B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R)}
    (hB : Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R))) B)
    {χ : Fin l → ExteriorAlgebra R (Fin m → R)}
    (hχ : ∀ α : Fin l, χ α ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) 1)
    (Cinv : Matrix (Fin l) (Fin l) R)
    {p q r : ZMod 2} {a b c : ExteriorAlgebra R (Fin m → R)}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q)
    (hc : c ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) r) :
    diracBracket B χ Cinv (diracBracket B χ Cinv a b) c =
      B (B a b) c -
        diracJacobiSingle B χ Cinv a b c -
        ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B a (χ α) * B (B (χ β) b) c) -
        Superalgebra.koszulSign (1 + q) r •
          ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B (B a (χ α)) c * B (χ β) b) +
        Superalgebra.koszulSign (1 + q) 1 • diracJacobiDouble1 B χ Cinv a b c +
        diracJacobiDouble2 B χ Cinv a b c := by
  rw [diracBracket_apply, diracBracket_apply, map_sub, LinearMap.sub_apply]
  simp only [map_sum, LinearMap.sub_apply, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  have hleft :
      B (B a b) c -
        ∑ α : Fin l, ∑ β : Fin l, Cinv α β • B (B a (χ α) * B (χ β) b) c =
      B (B a b) c -
        ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B a (χ α) * B (B (χ β) b) c) -
        Superalgebra.koszulSign (1 + q) r •
          ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B (B a (χ α)) c * B (χ β) b) := by
    have hsum :
        (∑ α : Fin l, ∑ β : Fin l, Cinv α β • B (B a (χ α) * B (χ β) b) c) =
        (∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B a (χ α) * B (B (χ β) b) c)) +
          Superalgebra.koszulSign (1 + q) r •
            ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B (B a (χ α)) c * B (χ β) b) := by
      calc
        (∑ α : Fin l, ∑ β : Fin l, Cinv α β • B (B a (χ α) * B (χ β) b) c)
          = ∑ α : Fin l, ∑ β : Fin l,
              (Cinv α β • (B a (χ α) * B (B (χ β) b) c) +
                Superalgebra.koszulSign (1 + q) r •
                  (Cinv α β • (B (B a (χ α)) c * B (χ β) b))) := by
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
            rw [hB.leibniz_left (hB.mem ha (hχ α)) (hB.mem (hχ β) hb) hc, smul_add,
              smul_units_smul_comm_dm]
        _ = (∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B a (χ α) * B (B (χ β) b) c)) +
              Superalgebra.koszulSign (1 + q) r •
                ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B (B a (χ α)) c * B (χ β) b) := by
            simp only [Finset.sum_add_distrib, Finset.smul_sum]
    rw [hsum, sub_add_eq_sub_sub]
  have hright :
      ∑ γ : Fin l, ∑ δ : Fin l, Cinv γ δ •
        ((B (B a b) (χ γ) -
          ∑ α : Fin l, ∑ β : Fin l, Cinv α β • B (B a (χ α) * B (χ β) b) (χ γ)) *
          B (χ δ) c) =
      diracJacobiSingle B χ Cinv a b c -
        Superalgebra.koszulSign (1 + q) 1 • diracJacobiDouble1 B χ Cinv a b c -
        diracJacobiDouble2 B χ Cinv a b c := by
    have hsplit :
        (∑ γ : Fin l, ∑ δ : Fin l, Cinv γ δ •
          ((B (B a b) (χ γ) -
            ∑ α : Fin l, ∑ β : Fin l, Cinv α β • B (B a (χ α) * B (χ β) b) (χ γ)) *
            B (χ δ) c)) =
        diracJacobiSingle B χ Cinv a b c -
          ∑ γ : Fin l, ∑ δ : Fin l, ∑ α : Fin l, ∑ β : Fin l,
            (Cinv γ δ * Cinv α β) • (B (B a (χ α) * B (χ β) b) (χ γ) * B (χ δ) c) := by
      simp only [sub_mul, smul_sub, Finset.sum_mul, smul_mul_assoc, Finset.sum_sub_distrib,
        smul_smul, Finset.smul_sum, diracJacobiSingle]
    have h4 :
        (∑ γ : Fin l, ∑ δ : Fin l, ∑ α : Fin l, ∑ β : Fin l,
          (Cinv γ δ * Cinv α β) • (B (B a (χ α) * B (χ β) b) (χ γ) * B (χ δ) c)) =
        Superalgebra.koszulSign (1 + q) 1 • diracJacobiDouble1 B χ Cinv a b c +
          diracJacobiDouble2 B χ Cinv a b c := by
      rw [sum4_γδαβ_to_αβγδ (fun α β γ δ ↦
        (Cinv γ δ * Cinv α β) • (B (B a (χ α) * B (χ β) b) (χ γ) * B (χ δ) c))]
      calc
        (∑ α : Fin l, ∑ β : Fin l, ∑ γ : Fin l, ∑ δ : Fin l,
            (Cinv γ δ * Cinv α β) • (B (B a (χ α) * B (χ β) b) (χ γ) * B (χ δ) c))
          = ∑ α : Fin l, ∑ β : Fin l, ∑ γ : Fin l, ∑ δ : Fin l,
              (Superalgebra.koszulSign (1 + q) 1 •
                ((Cinv α β * Cinv γ δ) • ((B (B a (χ α)) (χ γ) * B (χ β) b) * B (χ δ) c)) +
                (Cinv α β * Cinv γ δ) • (B a (χ α) * (B (B (χ β) b) (χ γ) * B (χ δ) c))) := by
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
              Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
            rw [hB.leibniz_left (hB.mem ha (hχ α)) (hB.mem (hχ β) hb) (hχ γ), add_mul,
              units_smul_mul_left_dm, smul_add, smul_units_smul_comm_dm, mul_comm (Cinv γ δ),
              mul_assoc (B a (χ α)), add_comm]
        _ = Superalgebra.koszulSign (1 + q) 1 • diracJacobiDouble1 B χ Cinv a b c +
              diracJacobiDouble2 B χ Cinv a b c := by
            simp only [Finset.sum_add_distrib, Finset.smul_sum, diracJacobiDouble1,
              diracJacobiDouble2]
    rw [hsplit, h4, sub_add_eq_sub_sub]
  rw [hright, hleft]
  abel

private lemma dirac_single_cyclic_cancel
    {B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R)}
    (hB : Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R))) B)
    {χ : Fin l → ExteriorAlgebra R (Fin m → R)}
    (hχ : ∀ α : Fin l, χ α ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) 1)
    {Cinv : Matrix (Fin l) (Fin l) R} (hCinvSymm : Cinv.IsSymm)
    {p q r : ZMod 2} {x y z : ExteriorAlgebra R (Fin m → R)}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (hy : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q)
    (hz : z ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) r) :
    Superalgebra.koszulSign p r • diracJacobiSingle B χ Cinv x y z +
      Superalgebra.koszulSign q p •
        (Superalgebra.koszulSign (1 + r) p •
          ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B (B y (χ α)) x * B (χ β) z)) +
      Superalgebra.koszulSign r q •
        ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B z (χ α) * B (B (χ β) x) y) = 0 := by
  have h3swap :
      ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B z (χ α) * B (B (χ β) x) y) =
      ∑ α : Fin l, ∑ β : Fin l, Cinv α β • (B z (χ β) * B (B (χ α) x) y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hCinvSymm.apply β α]
  rw [h3swap]
  simp only [diracJacobiSingle, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
  have hbc_mem : B (B (χ α) x) y ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) ((1 + p) + q) :=
    hB.mem (hB.mem (hχ α) hx) hy
  have hcomm := Superalgebra.IsSuperCommutative.mul_comm_koszul
    (hB.mem hz (hχ β)) hbc_mem
  have hj := hB.jacobi hx hy (hχ α)
  rw [hcomm, hB.skew hz (hχ β), mul_neg, mul_units_smul_right_dm,
    ← smul_units_smul_comm_dm, ← smul_units_smul_comm_dm, ← smul_units_smul_comm_dm,
    ← smul_units_smul_comm_dm, ← smul_add, ← smul_add]
  have hzero :
      Superalgebra.koszulSign p r • (B (B x y) (χ α) * B (χ β) z) +
        (Superalgebra.koszulSign q p • Superalgebra.koszulSign (1 + r) p •
          (B (B y (χ α)) x * B (χ β) z)) +
        (Superalgebra.koszulSign r q • Superalgebra.koszulSign (r + 1) ((1 + p) + q) •
          -(Superalgebra.koszulSign r 1 • (B (B (χ α) x) y * B (χ β) z))) = 0 := by
    simp only [smul_neg, smul_smul]
    have hcoeff2 : Superalgebra.koszulSign q p * Superalgebra.koszulSign (1 + r) p =
        (Superalgebra.koszulSign p r * Superalgebra.koszulSign p 1) *
          Superalgebra.koszulSign q p := by
      rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one q with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one r with rfl | rfl <;> decide
    have hcoeff3 : -(Superalgebra.koszulSign r q *
        (Superalgebra.koszulSign (r + 1) ((1 + p) + q) * Superalgebra.koszulSign r 1)) =
        (Superalgebra.koszulSign p r * Superalgebra.koszulSign p 1) *
          Superalgebra.koszulSign 1 q := by
      rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one q with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one r with rfl | rfl <;> decide
    rw [← Units.neg_smul, hcoeff2, hcoeff3, ← units_smul_mul_left_dm,
      ← units_smul_mul_left_dm, ← units_smul_mul_left_dm, ← add_mul, ← add_mul]
    have hsum : Superalgebra.koszulSign p r • B (B x y) (χ α) +
      ((Superalgebra.koszulSign p r * Superalgebra.koszulSign p 1) *
        Superalgebra.koszulSign q p) • B (B y (χ α)) x +
      ((Superalgebra.koszulSign p r * Superalgebra.koszulSign p 1) *
        Superalgebra.koszulSign 1 q) • B (B (χ α) x) y = 0 := by
      have hj' := congrArg ((Superalgebra.koszulSign p r * Superalgebra.koszulSign p 1) • ·) hj
      simpa only [smul_add, smul_smul, mul_assoc, Superalgebra.koszulSign_mul_self, mul_one,
        smul_zero] using hj'
    rw [hsum, zero_mul]
  rw [hzero, smul_zero]

private lemma dirac_double_cancel
    {B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R)}
    (hB : Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R))) B)
    {χ : Fin l → ExteriorAlgebra R (Fin m → R)}
    (hχ : ∀ α : Fin l, χ α ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) 1)
    {C : Matrix (Fin l) (Fin l) R}
    (hC : ∀ α β : Fin l, B (χ α) (χ β) = algebraMap R _ (C α β))
    {Cinv : Matrix (Fin l) (Fin l) R} (hCinvSymm : Cinv.IsSymm)
    {p q r : ZMod 2} {x y z : ExteriorAlgebra R (Fin m → R)}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (hy : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q)
    (hz : z ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) r) :
    Superalgebra.koszulSign p r •
        (Superalgebra.koszulSign (1 + q) 1 • diracJacobiDouble1 B χ Cinv x y z) +
      Superalgebra.koszulSign r q • diracJacobiDouble2 B χ Cinv z x y = 0 := by
  have hanti : ∀ (α γ : Fin l), B (B x (χ α)) (χ γ) = -B (B x (χ γ)) (χ α) := by
    intro α γ
    have hja1 := hB.jacobi_adjoint hx (hχ α) (χ γ)
    rw [hC α γ, hB.apply_algebraMap_right x (C α γ)] at hja1
    have h1 := eq_neg_of_add_eq_zero_left hja1.symm
    have hs : Superalgebra.koszulSign p 1 * Superalgebra.koszulSign (p + 1) 1 = -1 := by
      rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;> decide
    rw [h1, hB.skew (hχ α) (hB.mem hx (hχ γ)), smul_neg, smul_smul,
      Superalgebra.koszulSign_comm 1 (p + 1), hs, Units.neg_smul, one_smul, neg_neg]
  have hr : Superalgebra.koszulSign r q • diracJacobiDouble2 B χ Cinv z x y =
      ∑ α : Fin l, ∑ β : Fin l, ∑ γ : Fin l, ∑ δ : Fin l,
        Superalgebra.koszulSign r q •
          ((Cinv α β * Cinv γ δ) •
            (B z (χ δ) * (B (B (χ γ) x) (χ α) * B (χ β) y))) := by
    simp only [diracJacobiDouble2, Finset.smul_sum]
    rw [sum4_δγαβ_to_αβγδ (fun α β γ δ ↦
      Superalgebra.koszulSign r q •
        ((Cinv δ γ * Cinv α β) • (B z (χ δ) * (B (B (χ γ) x) (χ α) * B (χ β) y))))]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [(mul_comm (Cinv δ γ) (Cinv α β)).trans (congrArg (Cinv α β * ·) (hCinvSymm.apply γ δ))]
  rw [hr]
  simp only [diracJacobiDouble1, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦
    Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun δ _ ↦ ?_
  have hxy_mem :
      B (B x (χ α)) (χ γ) * B (χ β) y ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) (p + (1 + q)) := by
    have hp11 : (p + 1) + 1 = p := by
      rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;> decide
    exact SetLike.mul_mem_graded (hp11 ▸ hB.mem (hB.mem hx (hχ α)) (hχ γ))
      (hB.mem (hχ β) hy)
  have hcomm := Superalgebra.IsSuperCommutative.mul_comm_koszul hxy_mem
    (hB.mem (hχ δ) hz)
  rw [hcomm, hB.skew (hχ δ) hz, hanti α γ, hB.skew hx (hχ γ), map_neg, map_units_smul_dm]
  simp only [LinearMap.neg_apply, LinearMap.smul_apply,
    units_smul_mul_left_dm, mul_units_smul_right_dm, smul_units_smul_comm_dm, smul_smul,
    neg_mul, neg_neg]
  simp only [Units.smul_def, smul_comm (Cinv α β * Cinv γ δ), smul_smul, smul_neg,
    Units.val_mul, mul_assoc]
  rw [← neg_smul, ← add_smul]
  have hsign : -((Superalgebra.koszulSign p r * (Superalgebra.koszulSign (1 + q) 1 *
      (Superalgebra.koszulSign (p + (1 + q)) (1 + r) * (Superalgebra.koszulSign p 1 *
        Superalgebra.koszulSign 1 r)))) : ℤ) +
      (Superalgebra.koszulSign r q : ℤ) = 0 := by
    rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one q with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one r with rfl | rfl <;> decide
  rw [hsign, zero_smul]

private lemma diracBracket_jacobi_cyclic
    {B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R)}
    (hB : Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R))) B)
    {χ : Fin l → ExteriorAlgebra R (Fin m → R)}
    (hχ : ∀ α : Fin l, χ α ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) 1)
    {C Cinv : Matrix (Fin l) (Fin l) R}
    (hC : ∀ α β : Fin l, B (χ α) (χ β) = algebraMap R _ (C α β))
    (hCinvSymm : Cinv.IsSymm)
    {p q r : ZMod 2} {a b c : ExteriorAlgebra R (Fin m → R)}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q)
    (hc : c ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) r) :
    Superalgebra.koszulSign p r • diracBracket B χ Cinv (diracBracket B χ Cinv a b) c +
      Superalgebra.koszulSign q p • diracBracket B χ Cinv (diracBracket B χ Cinv b c) a +
      Superalgebra.koszulSign r q • diracBracket B χ Cinv (diracBracket B χ Cinv c a) b = 0 := by
  have h1 := diracBracket_nested_hom hB hχ Cinv ha hb hc
  have h2 := diracBracket_nested_hom hB hχ Cinv hb hc ha
  have h3 := diracBracket_nested_hom hB hχ Cinv hc ha hb
  have hBjac := hB.jacobi ha hb hc
  have hd1 := dirac_double_cancel hB hχ hC hCinvSymm ha hb hc
  have hd2 := dirac_double_cancel hB hχ hC hCinvSymm hb hc ha
  have hd3 := dirac_double_cancel hB hχ hC hCinvSymm hc ha hb
  have hs1 := dirac_single_cyclic_cancel hB hχ hCinvSymm ha hb hc
  have hs2 := dirac_single_cyclic_cancel hB hχ hCinvSymm hb hc ha
  have hs3 := dirac_single_cyclic_cancel hB hχ hCinvSymm hc ha hb
  rw [h1, h2, h3]
  simp only [smul_add, smul_sub, smul_smul]
  linear_combination (norm := abel_nf) hBjac - hs1 - hs2 - hs3 + hd1 + hd2 + hd3
  simp only [Units.smul_def, Units.val_mul, smul_smul, neg_mul, one_mul, neg_smul]
  abel

/-- For odd second-class constraints `χ α ∈ evenOdd 0 1` with symmetric invertible constraint
matrix `C`, the Dirac bracket `diracBracket B χ Cinv` is a super-Poisson bracket whenever `B` is.
-/
theorem isSuperPoissonBracket_diracBracket
    {B : ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R)}
    (hB : Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R))) B)
    {χ : Fin l → ExteriorAlgebra R (Fin m → R)}
    (hχ : ∀ α : Fin l, χ α ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) 1)
    {C Cinv : Matrix (Fin l) (Fin l) R}
    (hC : ∀ α β : Fin l, B (χ α) (χ β) = algebraMap R _ (C α β))
    (hCinvSymm : Cinv.IsSymm) :
    Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R))) (diracBracket B χ Cinv) := by
  rw [Superalgebra.isSuperPoissonBracket_iff]
  exact ⟨fun _ _ _ _ ha hb ↦ diracBracket_mem hB hχ Cinv ha hb,
    fun _ _ _ _ ha hb ↦ diracBracket_skew hB hχ hCinvSymm ha hb,
    fun _ _ _ _ ha hb c ↦ diracBracket_leibniz_right hB hχ Cinv ha hb c,
    fun _ _ _ _ _ _ ha hb hc ↦ diracBracket_jacobi_cyclic hB hχ hC hCinvSymm ha hb hc⟩

end DiracBracket

/-! ### 2. Moyal Cliffordization via `CliffordAlgebra.equivExterior` -/

section MoyalCliffordization

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {m : ℕ}

/-- The symmetric bilinear form `(u, v) ↦ (1/2) ∑ i, ∑ j, A i j * u i * v j` on `Fin m → R`
associated to an `m × m` matrix `A`. -/
def moyalBilinForm (A : Matrix (Fin m) (Fin m) R) : LinearMap.BilinForm R (Fin m → R) :=
  LinearMap.mk₂ R
    (fun (u v : Fin m → R) ↦ ⅟(2 : R) * ∑ i : Fin m, ∑ j : Fin m, A i j * u i * v j)
    (fun u₁ u₂ v ↦ by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun r u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    (fun u v₁ v₂ ↦ by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun r u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Pointwise evaluation of `moyalBilinForm A u v`. -/
@[simp, grind =]
theorem moyalBilinForm_apply (A : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) :
    moyalBilinForm A u v = ⅟(2 : R) * ∑ i : Fin m, ∑ j : Fin m, A i j * u i * v j := rfl

/-- When `A` is symmetric, `moyalBilinForm A` is a symmetric bilinear form. -/
theorem moyalBilinForm_isSymm {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm) :
    (moyalBilinForm A).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [moyalBilinForm_apply]
  refine congrArg (⅟(2 : R) * ·) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply i j]
  ring

/-- The Moyal quadratic form `v ↦ (1/2) ∑ i, ∑ j, A i j * v i * v j` on `Fin m → R`. -/
def moyalQuadraticForm (A : Matrix (Fin m) (Fin m) R) : QuadraticForm R (Fin m → R) :=
  (moyalBilinForm A).toQuadraticMap

/-- Definitional unfolding of `moyalQuadraticForm A`. -/
theorem moyalQuadraticForm_def (A : Matrix (Fin m) (Fin m) R) :
    moyalQuadraticForm A = (moyalBilinForm A).toQuadraticMap := rfl

/-- Pointwise evaluation of `moyalQuadraticForm A v`. -/
@[simp, grind =]
theorem moyalQuadraticForm_apply (A : Matrix (Fin m) (Fin m) R) (v : Fin m → R) :
    moyalQuadraticForm A v = ⅟(2 : R) * ∑ i : Fin m, ∑ j : Fin m, A i j * v i * v j := rfl

/-- For symmetric `A`, the polar bilinear form of `moyalQuadraticForm A` evaluates to
`∑ i, ∑ j, A i j * u i * v j`. -/
theorem polar_moyalQuadraticForm {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm)
    (u v : Fin m → R) :
    QuadraticMap.polar (moyalQuadraticForm A) u v =
      ∑ i : Fin m, ∑ j : Fin m, A i j * u i * v j := by
  change moyalQuadraticForm A (u + v) - moyalQuadraticForm A u - moyalQuadraticForm A v = _
  rw [moyalQuadraticForm_apply, moyalQuadraticForm_apply, moyalQuadraticForm_apply]
  have hswap : ∑ i : Fin m, ∑ j : Fin m, A i j * v i * u j =
      ∑ i : Fin m, ∑ j : Fin m, A i j * u i * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA.apply i j]
    ring
  have h1 : ⅟(2 : R) * ∑ i : Fin m, ∑ j : Fin m, A i j * (u + v) i * (u + v) j -
      ⅟(2 : R) * ∑ i : Fin m, ∑ j : Fin m, A i j * u i * u j -
      ⅟(2 : R) * ∑ i : Fin m, ∑ j : Fin m, A i j * v i * v j =
      (⅟(2 : R) * 2) * ∑ i : Fin m, ∑ j : Fin m, A i j * u i * v j := by
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    linear_combination (norm := ring) ⅟(2 : R) * hswap
  rw [h1, invOf_mul_self, one_mul]

/-- For symmetric `A`, the bilinear form associated to `moyalQuadraticForm A` is
`moyalBilinForm A`. -/
theorem associated_moyalQuadraticForm {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm) :
    QuadraticMap.associated (moyalQuadraticForm A) = moyalBilinForm A := by
  refine LinearMap.ext₂ fun u v ↦ ?_
  change ⅟(2 : R) • QuadraticMap.polar (moyalQuadraticForm A) u v = moyalBilinForm A u v
  rw [polar_moyalQuadraticForm hA, moyalBilinForm_apply, smul_eq_mul]

private lemma associated_moyalQuadraticForm_single_left {A : Matrix (Fin m) (Fin m) R}
    (hA : A.IsSymm) (i : Fin m) :
    QuadraticMap.associated (moyalQuadraticForm A) (Pi.single i 1) =
      ⅟(2 : R) • ∑ j : Fin m, A i j • grassmannCoordDual R j := by
  refine LinearMap.ext fun v ↦ ?_
  rw [associated_moyalQuadraticForm hA, moyalBilinForm_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma associated_moyalQuadraticForm_single_right {A : Matrix (Fin m) (Fin m) R}
    (hA : A.IsSymm) (j : Fin m) :
    QuadraticMap.associated (moyalQuadraticForm A) (Pi.single j 1) =
      ⅟(2 : R) • ∑ i : Fin m, A i j • grassmannCoordDual R i := by
  rw [associated_moyalQuadraticForm_single_left hA j]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hA.apply i j]

/-- The Moyal star product `F * G` on `ExteriorAlgebra R (Fin m → R)`, defined by transporting the
Clifford multiplication of `CliffordAlgebra (moyalQuadraticForm A)` along
`CliffordAlgebra.equivExterior (moyalQuadraticForm A)`. -/
noncomputable def moyalStar (A : Matrix (Fin m) (Fin m) R) :
    ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R) :=
  LinearMap.mk₂ R
    (fun (F G : ExteriorAlgebra R (Fin m → R)) ↦
      CliffordAlgebra.equivExterior (moyalQuadraticForm A)
        ((CliffordAlgebra.equivExterior (moyalQuadraticForm A)).symm F *
          (CliffordAlgebra.equivExterior (moyalQuadraticForm A)).symm G))
    (fun F₁ F₂ G ↦ by
      simp only [map_add, add_mul])
    (fun r F G ↦ by
      simp only [map_smul, smul_mul_assoc])
    (fun F G₁ G₂ ↦ by
      simp only [map_add, mul_add])
    (fun r F G ↦ by
      simp only [map_smul, mul_smul_comm])

/-- Pointwise evaluation of `moyalStar A F G`. -/
@[simp, grind =]
theorem moyalStar_apply (A : Matrix (Fin m) (Fin m) R)
    (F G : ExteriorAlgebra R (Fin m → R)) :
    moyalStar A F G =
      CliffordAlgebra.equivExterior (moyalQuadraticForm A)
        ((CliffordAlgebra.equivExterior (moyalQuadraticForm A)).symm F *
          (CliffordAlgebra.equivExterior (moyalQuadraticForm A)).symm G) := rfl

private lemma equivExterior_symm_one (A : Matrix (Fin m) (Fin m) R) :
    (CliffordAlgebra.equivExterior (moyalQuadraticForm A)).symm 1 = 1 :=
  (CliffordAlgebra.equivExterior (moyalQuadraticForm A)).injective (by simp)

private lemma equivExterior_symm_grassmannGen (A : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    (CliffordAlgebra.equivExterior (moyalQuadraticForm A)).symm (grassmannGen R i) =
      CliffordAlgebra.ι (moyalQuadraticForm A) (Pi.single i 1) :=
  (CliffordAlgebra.equivExterior (moyalQuadraticForm A)).injective (by
    simp [grassmannGen_def])

/-- Associativity of the Moyal star product: `(F * G) * H = F * (G * H)`. -/
theorem moyalStar_assoc (A : Matrix (Fin m) (Fin m) R)
    (F G H : ExteriorAlgebra R (Fin m → R)) :
    moyalStar A (moyalStar A F G) H = moyalStar A F (moyalStar A G H) := by
  simp only [moyalStar_apply, LinearEquiv.symm_apply_apply, mul_assoc]

/-- Left unit law for the Moyal star product: `1 * G = G`. -/
@[grind =]
theorem one_moyalStar (A : Matrix (Fin m) (Fin m) R) (G : ExteriorAlgebra R (Fin m → R)) :
    moyalStar A 1 G = G := by
  rw [moyalStar_apply, equivExterior_symm_one, one_mul, LinearEquiv.apply_symm_apply]

/-- Right unit law for the Moyal star product: `F * 1 = F`. -/
@[grind =]
theorem moyalStar_one (A : Matrix (Fin m) (Fin m) R) (F : ExteriorAlgebra R (Fin m → R)) :
    moyalStar A F 1 = F := by
  rw [moyalStar_apply, equivExterior_symm_one, mul_one, LinearEquiv.apply_symm_apply]

/-- Clifford anticommutation of Grassmann generators under the Moyal star product:
`{θ_i, θ_j}_* = θ_i * θ_j + θ_j * θ_i = algebraMap R _ (A i j)`. -/
@[grind =]
theorem moyalStar_anticomm_gen {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm) (i j : Fin m) :
    moyalStar A (grassmannGen R i) (grassmannGen R j) +
      moyalStar A (grassmannGen R j) (grassmannGen R i) =
      algebraMap R (ExteriorAlgebra R (Fin m → R)) (A i j) := by
  rw [moyalStar_apply, moyalStar_apply, ← map_add,
    equivExterior_symm_grassmannGen, equivExterior_symm_grassmannGen,
    CliffordAlgebra.ι_mul_ι_add_swap, polar_moyalQuadraticForm hA]
  simp only [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply,
    CliffordAlgebra.changeForm_algebraMap]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Left Moyal star multiplication by a Grassmann coordinate generator:
`θ_i * G = θ_i ∧ G + (1/2) ∑ j, A i j • (→∂_{θ_j} G)`. -/
theorem moyalStar_grassmannGen_mul {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm)
    (i : Fin m) (G : ExteriorAlgebra R (Fin m → R)) :
    moyalStar A (grassmannGen R i) G =
      grassmannGen R i * G +
        ⅟(2 : R) • ∑ j : Fin m, A i j • grassmannLeftDeriv R j G := by
  rw [moyalStar_apply, equivExterior_symm_grassmannGen,
    CliffordAlgebra.equivExterior_ι_mul, LinearEquiv.apply_symm_apply, ← grassmannGen_def,
    map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, sub_neg_eq_add,
    associated_moyalQuadraticForm_single_left hA i, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, grassmannLeftDeriv_apply]

/-- Right Moyal star multiplication by a Grassmann coordinate generator:
`F * θ_j = F ∧ θ_j - (1/2) ∑ i, A i j • (F ←∂_{θ_i})`. -/
theorem moyalStar_mul_grassmannGen {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm)
    (F : ExteriorAlgebra R (Fin m → R)) (j : Fin m) :
    moyalStar A F (grassmannGen R j) =
      F * grassmannGen R j -
        ⅟(2 : R) • ∑ i : Fin m, A i j • grassmannRightDeriv R i F := by
  rw [moyalStar_apply, equivExterior_symm_grassmannGen,
    CliffordAlgebra.equivExterior_mul_ι, LinearEquiv.apply_symm_apply, ← grassmannGen_def,
    map_neg, LinearMap.neg_apply, map_neg, sub_neg_eq_add,
    associated_moyalQuadraticForm_single_right hA j]
  simp only [map_smul, map_sum, grassmannRightDeriv_apply, ExteriorAlgebra.rightOddDeriv_apply,
    smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- The raw exponential Moyal star product `rawExpMoyalStar A := moyalStar (-A)` corresponding to
the literal `+1/2` exponent `exp(+(1/2) ←∂_{θ_i} A_{ij} →∂_{θ_j})` under the right-derivative sign
convention `θ_j ←∂_{θ_i} = -δ_{ij}`. -/
noncomputable def rawExpMoyalStar (A : Matrix (Fin m) (Fin m) R) :
    ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R) :=
  moyalStar (-A)

/-- Definitional unfolding of `rawExpMoyalStar A`. -/
theorem rawExpMoyalStar_def (A : Matrix (Fin m) (Fin m) R) :
    rawExpMoyalStar A = moyalStar (-A) := rfl

/-- Associativity of `rawExpMoyalStar A`. -/
theorem rawExpMoyalStar_assoc (A : Matrix (Fin m) (Fin m) R)
    (F G H : ExteriorAlgebra R (Fin m → R)) :
    rawExpMoyalStar A (rawExpMoyalStar A F G) H =
      rawExpMoyalStar A F (rawExpMoyalStar A G H) :=
  moyalStar_assoc (-A) F G H

/-- Generator anticommutation for `rawExpMoyalStar A`:
`{θ_i, θ_j}_{*_{raw}} = -algebraMap R _ (A i j)`. -/
@[simp, grind =]
theorem rawExpMoyalStar_anticomm_gen {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm)
    (i j : Fin m) :
    rawExpMoyalStar A (grassmannGen R i) (grassmannGen R j) +
      rawExpMoyalStar A (grassmannGen R j) (grassmannGen R i) =
      -algebraMap R (ExteriorAlgebra R (Fin m → R)) (A i j) := by
  have hnegA : (-A).IsSymm := by
    ext a b
    simp [hA.apply a b]
  rw [rawExpMoyalStar_def, moyalStar_anticomm_gen hnegA, Matrix.neg_apply, map_neg]

/-- Left generator star multiplication for `rawExpMoyalStar A`. -/
theorem rawExpMoyalStar_grassmannGen_mul {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm)
    (i : Fin m) (G : ExteriorAlgebra R (Fin m → R)) :
    rawExpMoyalStar A (grassmannGen R i) G =
      grassmannGen R i * G -
        ⅟(2 : R) • ∑ j : Fin m, A i j • grassmannLeftDeriv R j G := by
  have hnegA : (-A).IsSymm := by
    ext a b
    simp [hA.apply a b]
  rw [rawExpMoyalStar_def, moyalStar_grassmannGen_mul hnegA]
  simp only [Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib, smul_neg, ← sub_eq_add_neg]

/-- Right generator star multiplication for `rawExpMoyalStar A`. -/
theorem rawExpMoyalStar_mul_grassmannGen {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm)
    (F : ExteriorAlgebra R (Fin m → R)) (j : Fin m) :
    rawExpMoyalStar A F (grassmannGen R j) =
      F * grassmannGen R j +
        ⅟(2 : R) • ∑ i : Fin m, A i j • grassmannRightDeriv R i F := by
  have hnegA : (-A).IsSymm := by
    ext a b
    simp [hA.apply a b]
  rw [rawExpMoyalStar_def, moyalStar_mul_grassmannGen hnegA]
  simp only [Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib, smul_neg, sub_neg_eq_add]

end MoyalCliffordization

end Papers.arxiv_2603_23411
