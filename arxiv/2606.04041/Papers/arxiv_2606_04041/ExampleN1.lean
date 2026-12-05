module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Sun, Zeyu Hao, Ziyi Zhang, Liangyun
   Chen, "$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations",
   arXiv:2606.04041 (v1), https://arxiv.org/abs/2606.04041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2606.04041/README.md.
-/

public import Papers.arxiv_2606_04041.SymmetricSolutions
public import Papers.arxiv_2606_04041.Classification3DModels
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases

/-!
# Symmetric Solutions of the $u$-Generalized $S$-Equation on $N1_2$ (Example 4.8)

This module formalizes Example 4.8 (`ex:N1-type1-type2-S-equation`) of Y. Sun, Z. Hao, Z. Zhang,
and L. Chen, *$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations*
(`arXiv:2606.04041v1`).

On the three-dimensional complex pre-Lie algebra `A = span {u, e₂, e₃}` of type `N1_2` with
nonzero basis products `e₃ · e₂ = e₂` and `e₃ · e₃ = 2 e₃` (realized on `Fin 3 → ℂ`), we prove:

1. `A` is a non-abelian pre-Lie algebra with `Ann(A) = ℂ u`, and with the generalized Hessian
   form `γ_κ(u, e₃) = 2`, `γ_κ(e₂, e₂) = 1`, `γ_κ(e₃, e₃) = κ` it is explicitly isomorphic via
   `e₁ = (1/2) u` to the classification model `Model3D.n1 κ`.
2. Complete characterization of all nonzero symmetric solutions of `genSEq exN1Mul exN1U r = 0`:
   either `r_ρ = ρ (u ⊗ u)` (`ρ ≠ 0`) or
   `r(A, B, C) = A (u ⊗ u) + B (e₂ ⊗ e₂) + C (e₃ ⊗ e₃) + (1/2) (u ⊗ e₃ + e₃ ⊗ u)` with `B * C = 0`.
3. Complete characterization of `Aut(A, u)`: the automorphisms of `A` fixing `u` are precisely
   `ψ_λ(u) = u`, `ψ_λ(e₂) = λ e₂`, `ψ_λ(e₃) = e₃` (`λ ∈ ℂˣ`).
4. Normal forms up to `Aut(A, u)`: every nonzero symmetric solution is `Aut(A, u)`-equivalent to
   `r_ρ` (`ρ ≠ 0`), `r_μ^{nd}` (`μ ∈ ℂ`), or `r_{μ,ν}^0` (`μ, ν ∈ ℂ`).
5. Exact Type 1 vs Type 2 split, including the identification of `r_μ^{nd}` with the inverse
   tensor of `γ_κ` for `μ = -κ / 4`, and the subspace/subalgebra behavior of `r_{μ,ν}^0` when
   `μ * ν ≠ 1/4` (Type 1) vs `μ * ν = 1/4` (Type 2).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_04041

open TensorProduct LinearMap

/-! ### 1. The $N1_2$ Pre-Lie Algebra, Annihilator, and Isomorphism with `Model3D.n1 κ` -/

/-- The distinguished annihilator basis element `u = e₀` of the `N1_2` algebra on `Fin 3 → ℂ`. -/
def exN1U : Fin 3 → ℂ := Pi.single 0 1

/-- The second standard basis element `e₂` of the `N1_2` algebra on `Fin 3 → ℂ`. -/
def exN1E2 : Fin 3 → ℂ := Pi.single 1 1

/-- The third standard basis element `e₃` of the `N1_2` algebra on `Fin 3 → ℂ`. -/
def exN1E3 : Fin 3 → ℂ := Pi.single 2 1

/-- Definitional unfolding of `exN1U`. -/
theorem exN1U_def : exN1U = Pi.single 0 1 := by rfl

/-- Definitional unfolding of `exN1E2`. -/
theorem exN1E2_def : exN1E2 = Pi.single 1 1 := by rfl

/-- Definitional unfolding of `exN1E3`. -/
theorem exN1E3_def : exN1E3 = Pi.single 2 1 := by rfl

@[simp]
theorem exN1U_apply (i : Fin 3) : exN1U i = (Pi.single 0 1 : Fin 3 → ℂ) i := by rfl

@[simp]
theorem exN1E2_apply (i : Fin 3) : exN1E2 i = (Pi.single 1 1 : Fin 3 → ℂ) i := by rfl

@[simp]
theorem exN1E3_apply (i : Fin 3) : exN1E3 i = (Pi.single 2 1 : Fin 3 → ℂ) i := by rfl

/-- Pre-Lie multiplication on `Fin 3 → ℂ` of type `N1_2`, with nonzero basis products
`e₃ · e₂ = e₂` and `e₃ · e₃ = 2 e₃`. -/
def exN1Mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y => ![0, x 2 * y 1, 2 * x 2 * y 2])
    (fun _ _ _ => by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ => by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ => by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ => by ext i; fin_cases i <;> simp <;> ring)

@[simp]
theorem exN1Mul_apply (x y : Fin 3 → ℂ) :
    exN1Mul x y = ![0, x 2 * y 1, 2 * x 2 * y 2] := by rfl

/-- Basis product `e₃ · e₂ = e₂`. -/
theorem exN1Mul_e3_e2 : exN1Mul exN1E3 exN1E2 = exN1E2 := by
  ext i; fin_cases i <;> simp

/-- Basis product `e₃ · e₃ = 2 e₃`. -/
theorem exN1Mul_e3_e3 : exN1Mul exN1E3 exN1E3 = (2 : ℂ) • exN1E3 := by
  ext i; fin_cases i <;> simp

/-- The `N1_2` pre-Lie algebra is left-symmetric. -/
theorem exN1Mul_isLeftSymmetric : IsLeftSymmetric exN1Mul :=
  (isLeftSymmetric_iff (mul := exN1Mul)).mpr fun x y z => by
    ext i; fin_cases i <;> simp <;> ring

/-- The `N1_2` pre-Lie algebra is non-abelian (non-commutative). -/
theorem exN1Mul_not_comm : ¬ (∀ x y : Fin 3 → ℂ, exN1Mul x y = exN1Mul y x) := by
  intro h; have h1 := congr_fun (h exN1E3 exN1E2) 1; simp at h1

/-- The annihilator of `exN1Mul` is precisely `ℂ u`. -/
theorem exN1_annihilator :
    annihilator exN1Mul = Submodule.span ℂ ({exN1U} : Set (Fin 3 → ℂ)) := by
  ext a
  rw [mem_annihilator, Submodule.mem_span_singleton]
  constructor
  · intro ha
    have h1 : a 1 = 0 := by simpa using congr_fun (ha exN1E3).2 1
    have h2 : 2 * a 2 = 0 := by simpa using congr_fun (ha exN1E3).2 2
    have ha2 : a 2 = 0 := by linear_combination h2 / 2
    exact ⟨a 0, by ext i; fin_cases i <;> simp [h1, ha2]⟩
  · rintro ⟨c, rfl⟩ x
    exact ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩

/-- The distinguished element `exN1U` lies in `annihilator exN1Mul`. -/
theorem exN1U_mem_annihilator : exN1U ∈ annihilator exN1Mul := by
  rw [exN1_annihilator]; exact Submodule.subset_span rfl

/-- The generalized Hessian bilinear form `γ_κ` on `Fin 3 → ℂ` in the basis `{u, e₂, e₃}`,
determined by `γ_κ(u, e₃) = 2`, `γ_κ(e₂, e₂) = 1`, `γ_κ(e₃, e₃) = κ`. -/
def exN1Gamma (κ : ℂ) : LinearMap.BilinForm ℂ (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y => 2 * (x 0 * y 2 + x 2 * y 0) + x 1 * y 1 + κ * x 2 * y 2)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

@[simp]
theorem exN1Gamma_apply (κ : ℂ) (x y : Fin 3 → ℂ) :
    exN1Gamma κ x y = 2 * (x 0 * y 2 + x 2 * y 0) + x 1 * y 1 + κ * x 2 * y 2 := by rfl

/-- Explicit basis values `γ_κ(u, e₃) = 2`, `γ_κ(e₂, e₂) = 1`, `γ_κ(e₃, e₃) = κ`. -/
theorem exN1Gamma_basis_values (κ : ℂ) :
    exN1Gamma κ exN1U exN1E3 = 2 ∧
      exN1Gamma κ exN1E2 exN1E2 = 1 ∧
      exN1Gamma κ exN1E3 exN1E3 = κ :=
  ⟨by simp, by simp, by simp⟩

/-- Explicit isomorphism of `u`-generalized Hessian pre-Lie algebras between
`(exN1Mul, exN1U, exN1Gamma κ)` and `Model3D.n1 κ`, corresponding to `e₁ = (1/2) u`
(equivalently `u = 2 e₁`). -/
noncomputable def exN1EquivModelN1 (κ : ℂ) :
    GenHessianPreLieEquiv exN1Mul exN1U (exN1Gamma κ)
      (Model3D.n1 κ).mul (Model3D.n1 κ).u (Model3D.n1 κ).gamma where
  toLinearEquiv :=
    { toFun := fun x => ![2 * x 0, x 1, x 2]
      invFun := fun x => ![(1 / 2 : ℂ) * x 0, x 1, x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp; ring
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }
  map_mul' x y := by ext i; fin_cases i <;> simp
  map_u' := by ext i; fin_cases i <;> simp
  map_gamma' x y := by simp; ring

/-- Under `exN1EquivModelN1 κ`, the first basis vector `e₁` of `Model3D.n1 κ` corresponds to
`(1/2) u`. -/
theorem exN1EquivModelN1_symm_e1 (κ : ℂ) :
    (exN1EquivModelN1 κ).toLinearEquiv.symm (Pi.single 0 1) = (1 / 2 : ℂ) • exN1U := by
  ext i; fin_cases i <;> simp [exN1EquivModelN1]

/-- For every `κ ∈ ℂ`, `(exN1Mul, exN1U, exN1Gamma κ)` is a `u`-generalized Hessian pre-Lie
algebra. -/
theorem exN1_isGenHessianPreLie (κ : ℂ) :
    IsGenHessianPreLie exN1Mul exN1U (exN1Gamma κ) := by
  rw [isGenHessianPreLie_iff]
  have hsym : (exN1Gamma κ).IsSymm :=
    LinearMap.BilinForm.isSymm_def.mpr fun x y => by simp; ring
  have hinj : Function.Injective (exN1Gamma κ) := by
    intro x y hxy
    have h0 : 2 * x 2 = 2 * y 2 := by simpa using LinearMap.congr_fun hxy exN1U
    have h1 : x 1 = y 1 := by simpa using LinearMap.congr_fun hxy exN1E2
    have h2 : 2 * x 0 + κ * x 2 = 2 * y 0 + κ * y 2 := by
      simpa using LinearMap.congr_fun hxy exN1E3
    have hx2 : x 2 = y 2 := by linear_combination h0 / 2
    have hx0 : x 0 = y 0 := by linear_combination (h2 - κ * hx2) / 2
    ext i; fin_cases i <;> assumption
  have hnd : (exN1Gamma κ).Nondegenerate := by
    have hL : (exN1Gamma κ).SeparatingLeft :=
      LinearMap.separatingLeft_iff_ker_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hinj)
    exact ⟨hL, fun y hy => hL y fun x => by rw [hsym.eq]; exact hy x⟩
  exact ⟨exN1Mul_isLeftSymmetric, exN1U_mem_annihilator, hsym, hnd,
    isGenHessianCocycle_iff.mpr fun x y z => by simp; ring⟩

/-! ### 2. Symmetric Solution Families and Complete Classification -/

/-- Rank-one symmetric solution family `r_ρ = ρ (u ⊗ u)`. -/
noncomputable def exN1SolRank1 (ρ : ℂ) : (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) :=
  ρ • (exN1U ⊗ₜ[ℂ] exN1U)

/-- Main symmetric solution family
`r(A, B, C) = A (u ⊗ u) + B (e₂ ⊗ e₂) + C (e₃ ⊗ e₃) + (1/2) (u ⊗ e₃ + e₃ ⊗ u)`. -/
noncomputable def exN1SolMain (A B C : ℂ) : (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) :=
  A • (exN1U ⊗ₜ[ℂ] exN1U) + B • (exN1E2 ⊗ₜ[ℂ] exN1E2) + C • (exN1E3 ⊗ₜ[ℂ] exN1E3) +
    (1 / 2 : ℂ) • (exN1U ⊗ₜ[ℂ] exN1E3 + exN1E3 ⊗ₜ[ℂ] exN1U)

/-- Nondegenerate normal form
`r_μ^{nd} = μ (u ⊗ u) + e₂ ⊗ e₂ + (1/2) (u ⊗ e₃ + e₃ ⊗ u)`. -/
noncomputable def exN1SolNd (μ : ℂ) : (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) :=
  exN1SolMain μ 1 0

/-- Degenerate normal form
`r_{μ,ν}^0 = μ (u ⊗ u) + ν (e₃ ⊗ e₃) + (1/2) (u ⊗ e₃ + e₃ ⊗ u)`. -/
noncomputable def exN1SolDeg (μ ν : ℂ) : (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) :=
  exN1SolMain μ 0 ν

/-- Definitional unfolding of `exN1SolRank1`. -/
theorem exN1SolRank1_def (ρ : ℂ) : exN1SolRank1 ρ = ρ • (exN1U ⊗ₜ[ℂ] exN1U) := by rfl

/-- Definitional unfolding of `exN1SolMain`. -/
theorem exN1SolMain_def (A B C : ℂ) :
    exN1SolMain A B C =
      A • (exN1U ⊗ₜ[ℂ] exN1U) + B • (exN1E2 ⊗ₜ[ℂ] exN1E2) + C • (exN1E3 ⊗ₜ[ℂ] exN1E3) +
        (1 / 2 : ℂ) • (exN1U ⊗ₜ[ℂ] exN1E3 + exN1E3 ⊗ₜ[ℂ] exN1U) := by rfl

/-- Definitional unfolding of `exN1SolNd`. -/
theorem exN1SolNd_def (μ : ℂ) : exN1SolNd μ = exN1SolMain μ 1 0 := by rfl

/-- Definitional unfolding of `exN1SolDeg`. -/
theorem exN1SolDeg_def (μ ν : ℂ) : exN1SolDeg μ ν = exN1SolMain μ 0 ν := by rfl

private theorem dual_eval_three (ξ : Module.Dual ℂ (Fin 3 → ℂ)) (v : Fin 3 → ℂ) :
    ξ v = v 0 * ξ exN1U + v 1 * ξ exN1E2 + v 2 * ξ exN1E3 := by
  have hv : v = v 0 • exN1U + v 1 • exN1E2 + v 2 • exN1E3 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

private theorem dual_eq_comb (ξ : Module.Dual ℂ (Fin 3 → ℂ)) :
    let b := Pi.basisFun ℂ (Fin 3)
    ξ = ξ exN1U • b.dualBasis 0 + ξ exN1E2 • b.dualBasis 1 + ξ exN1E3 • b.dualBasis 2 := by
  intro b; apply LinearMap.ext; intro v; rw [dual_eval_three ξ v]; simp [b]; ring

@[simp]
theorem rMinus_exN1SolRank1_apply (ρ : ℂ) (ξ : Module.Dual ℂ (Fin 3 → ℂ)) :
    rMinus (exN1SolRank1 ρ) ξ = ![ρ * ξ exN1U, 0, 0] := by
  ext i; fin_cases i <;> simp [exN1SolRank1_def]

@[simp]
theorem rMinus_exN1SolMain_apply (A B C : ℂ) (ξ : Module.Dual ℂ (Fin 3 → ℂ)) :
    rMinus (exN1SolMain A B C) ξ =
      ![A * ξ exN1U + (1 / 2 : ℂ) * ξ exN1E3, B * ξ exN1E2,
        (1 / 2 : ℂ) * ξ exN1U + C * ξ exN1E3] := by
  ext i; fin_cases i <;> simp [exN1SolMain_def]; ring

@[simp]
theorem rMinus_exN1SolNd_apply (μ : ℂ) (ξ : Module.Dual ℂ (Fin 3 → ℂ)) :
    rMinus (exN1SolNd μ) ξ =
      ![μ * ξ exN1U + (1 / 2 : ℂ) * ξ exN1E3, ξ exN1E2, (1 / 2 : ℂ) * ξ exN1U] := by
  ext i; fin_cases i <;> simp [exN1SolNd_def]

@[simp]
theorem rMinus_exN1SolDeg_apply (μ ν : ℂ) (ξ : Module.Dual ℂ (Fin 3 → ℂ)) :
    rMinus (exN1SolDeg μ ν) ξ =
      ![μ * ξ exN1U + (1 / 2 : ℂ) * ξ exN1E3, 0, (1 / 2 : ℂ) * ξ exN1U + ν * ξ exN1E3] := by
  ext i; fin_cases i <;> simp [exN1SolDeg_def]

private theorem exN1_coreg_arg (x y : Fin 3 → ℂ) (ξ η : Module.Dual ℂ (Fin 3 → ℂ)) :
    let b := Pi.basisFun ℂ (Fin 3)
    coadjointOp exN1Mul x η - rightDualOp exN1Mul y ξ =
      (-(x 2 * η exN1E2)) • b.dualBasis 1 +
        (x 1 * η exN1E2 + y 1 * ξ exN1E2 + 2 * y 2 * ξ exN1E3) • b.dualBasis 2 := by
  intro b; apply LinearMap.ext; intro v
  simp only [LinearMap.sub_apply, coadjointOp_apply_apply, rightDualOp_apply_apply,
    commBracket_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.dualBasis_apply, sub_neg_eq_add]
  rw [dual_eval_three η (exN1Mul x v - exN1Mul v x), dual_eval_three ξ (exN1Mul v y)]
  simp [b]; ring

private theorem exists_symm_coords (r : (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) (hr : IsSymmetricTensor r) :
    ∃ a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℂ, ∀ ξ : Module.Dual ℂ (Fin 3 → ℂ),
      rMinus r ξ =
        ![a₁₁ * ξ exN1U + a₁₂ * ξ exN1E2 + a₁₃ * ξ exN1E3,
          a₁₂ * ξ exN1U + a₂₂ * ξ exN1E2 + a₂₃ * ξ exN1E3,
          a₁₃ * ξ exN1U + a₂₃ * ξ exN1E2 + a₃₃ * ξ exN1E3] := by
  let b := Pi.basisFun ℂ (Fin 3)
  let a₁₁ := rMinus r (b.dualBasis 0) 0; let a₁₂ := rMinus r (b.dualBasis 1) 0
  let a₁₃ := rMinus r (b.dualBasis 2) 0; let a₂₂ := rMinus r (b.dualBasis 1) 1
  let a₂₃ := rMinus r (b.dualBasis 2) 1; let a₃₃ := rMinus r (b.dualBasis 2) 2
  refine ⟨a₁₁, a₁₂, a₁₃, a₂₂, a₂₃, a₃₃, fun ξ => ?_⟩
  have h10 : rMinus r (b.dualBasis 0) 1 = a₁₂ := by
    simpa [a₁₂, b] using hr.apply_rMinus_symm (b.dualBasis 1) (b.dualBasis 0)
  have h20 : rMinus r (b.dualBasis 0) 2 = a₁₃ := by
    simpa [a₁₃, b] using hr.apply_rMinus_symm (b.dualBasis 2) (b.dualBasis 0)
  have h21 : rMinus r (b.dualBasis 1) 2 = a₂₃ := by
    simpa [a₂₃, b] using hr.apply_rMinus_symm (b.dualBasis 2) (b.dualBasis 1)
  conv_lhs => rw [dual_eq_comb ξ]
  simp only [map_add, map_smul]
  ext i; fin_cases i
  · change ξ exN1U * a₁₁ + ξ exN1E2 * a₁₂ + ξ exN1E3 * a₁₃ = _; simp; ring
  · change ξ exN1U * rMinus r (b.dualBasis 0) 1 + ξ exN1E2 * a₂₂ + ξ exN1E3 * a₂₃ = _
    rw [h10]; simp; ring
  · change ξ exN1U * rMinus r (b.dualBasis 0) 2 + ξ exN1E2 * rMinus r (b.dualBasis 1) 2 +
      ξ exN1E3 * a₃₃ = _
    rw [h20, h21]; simp; ring

private theorem exN1SolRank1_isSymmetric (ρ : ℂ) : IsSymmetricTensor (exN1SolRank1 ρ) := by
  rw [isSymmetricTensor_iff, exN1SolRank1_def, map_smul]; rfl

private theorem exN1SolMain_isSymmetric (A B C : ℂ) : IsSymmetricTensor (exN1SolMain A B C) := by
  rw [isSymmetricTensor_iff, exN1SolMain_def, map_add, map_add, map_add, map_smul, map_smul,
    map_smul, map_smul, map_add]
  change A • (exN1U ⊗ₜ[ℂ] exN1U) + B • (exN1E2 ⊗ₜ[ℂ] exN1E2) + C • (exN1E3 ⊗ₜ[ℂ] exN1E3) +
      (1 / 2 : ℂ) • (exN1E3 ⊗ₜ[ℂ] exN1U + exN1U ⊗ₜ[ℂ] exN1E3) = _
  rw [add_comm (exN1E3 ⊗ₜ[ℂ] exN1U)]

private theorem exN1SolRank1_genSEq (ρ : ℂ) : genSEq exN1Mul exN1U (exN1SolRank1 ρ) = 0 := by
  rw [genSEq_eq_zero_iff_isGenRelRotaBaxterCoreg exN1Mul exN1U (exN1SolRank1_isSymmetric ρ),
    isGenRelRotaBaxterCoreg_iff]
  intro ξ η
  rw [exN1_coreg_arg, rMinus_exN1SolRank1_apply, rMinus_exN1SolRank1_apply,
    rMinus_exN1SolRank1_apply, dual_eval_three ξ ![ρ * η exN1U, 0, 0]]
  ext i; fin_cases i <;> simp; ring

private theorem exN1SolMain_genSEq {A B C : ℂ} (hBC : B * C = 0) :
    genSEq exN1Mul exN1U (exN1SolMain A B C) = 0 := by
  rw [genSEq_eq_zero_iff_isGenRelRotaBaxterCoreg exN1Mul exN1U (exN1SolMain_isSymmetric A B C),
    isGenRelRotaBaxterCoreg_iff]
  intro ξ η
  rw [exN1_coreg_arg, rMinus_exN1SolMain_apply, rMinus_exN1SolMain_apply,
    rMinus_exN1SolMain_apply, dual_eval_three ξ ![A * η exN1U + (1 / 2 : ℂ) * η exN1E3,
      B * η exN1E2, (1 / 2 : ℂ) * η exN1U + C * η exN1E3]]
  ext i; fin_cases i
  · simp; ring
  · simp; linear_combination 2 * ξ exN1E3 * η exN1E2 * hBC
  · simp; linear_combination -2 * ξ exN1E2 * η exN1E2 * hBC

/-- Every tensor `exN1SolMain A B C` is nonzero. -/
theorem exN1SolMain_ne_zero (A B C : ℂ) : exN1SolMain A B C ≠ 0 := by
  intro h
  have h2 := congr_fun (congrArg (fun t => rMinus t ((Pi.basisFun ℂ (Fin 3)).dualBasis 0)) h) 2
  simp at h2

/-- Complete characterization of nonzero symmetric solutions of `genSEq exN1Mul exN1U r = 0`:
`r` is either `r_ρ = ρ (u ⊗ u)` (`ρ ≠ 0`) or `r(A, B, C)` with `B * C = 0`. -/
theorem exN1_nonzero_symmGenSEqSol_iff (r : (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) :
    (IsSymmetricTensor r ∧ r ≠ 0 ∧ genSEq exN1Mul exN1U r = 0) ↔
      (∃ ρ : ℂ, ρ ≠ 0 ∧ r = exN1SolRank1 ρ) ∨
        (∃ A B C : ℂ, B * C = 0 ∧ r = exN1SolMain A B C) := by
  constructor
  · rintro ⟨hr_symm, hr_ne, hr_sol⟩
    have hRB := isGenRelRotaBaxterCoreg_iff.mp
      ((genSEq_eq_zero_iff_isGenRelRotaBaxterCoreg exN1Mul exN1U hr_symm).mp hr_sol)
    let b := Pi.basisFun ℂ (Fin 3)
    rcases exists_symm_coords r hr_symm with ⟨a₁₁, a₁₂, a₁₃, a₂₂, a₂₃, a₃₃, hT⟩
    have h00 := hRB (b.dualBasis 0) (b.dualBasis 0)
    simp_rw [exN1_coreg_arg, hT] at h00
    have h00_1 : a₁₃ * a₁₂ = a₁₂ := by simpa [b] using congr_fun h00 1
    have h00_2 : 2 * a₁₃ * a₁₃ = a₁₃ := by simpa [b] using congr_fun h00 2
    have ha13_eq : a₁₃ * (2 * a₁₃ - 1) = 0 := by linear_combination h00_2
    have ha12_eq : a₁₂ * (a₁₃ - 1) = 0 := by linear_combination h00_1
    have ha12 : a₁₂ = 0 := by
      rcases mul_eq_zero.mp ha13_eq with h0 | h1
      · rw [h0] at ha12_eq; linear_combination -ha12_eq
      · have h1' : a₁₃ = 1 / 2 := by linear_combination h1 / 2
        rw [h1'] at ha12_eq; linear_combination -2 * ha12_eq
    have h01 := hRB (b.dualBasis 0) (b.dualBasis 1)
    simp_rw [exN1_coreg_arg, hT] at h01
    have h01_1 : a₁₃ * a₂₂ = -(a₂₂ * a₁₃) + a₂₂ := by simpa [b, ha12] using congr_fun h01 1
    have h01_2 : 2 * a₁₃ * a₂₃ = -(a₂₃ * a₁₃) + a₂₃ := by simpa [b, ha12] using congr_fun h01 2
    have ha22_eq : (2 * a₁₃ - 1) * a₂₂ = 0 := by linear_combination h01_1
    have ha23_eq : (3 * a₁₃ - 1) * a₂₃ = 0 := by linear_combination h01_2
    have ha23 : a₂₃ = 0 := by
      rcases mul_eq_zero.mp ha13_eq with h0 | h1
      · rw [h0] at ha23_eq; linear_combination -ha23_eq
      · have h1' : a₁₃ = 1 / 2 := by linear_combination h1 / 2
        rw [h1'] at ha23_eq; linear_combination 2 * ha23_eq
    have h02 := hRB (b.dualBasis 0) (b.dualBasis 2)
    simp_rw [exN1_coreg_arg, hT] at h02
    have h02_2 : 2 * a₁₃ * a₃₃ = a₃₃ := by simpa [b, ha12, ha23] using congr_fun h02 2
    have ha33_eq : (2 * a₁₃ - 1) * a₃₃ = 0 := by linear_combination h02_2
    have h11 := hRB (b.dualBasis 1) (b.dualBasis 1)
    simp_rw [exN1_coreg_arg, hT] at h11
    have h11_2 : (0 : ℂ) = a₃₃ * (a₂₂ + a₂₂) := by simpa [b, ha12, ha23] using congr_fun h11 2
    have ha2233 : a₂₂ * a₃₃ = 0 := by linear_combination -h11_2 / 2
    rcases mul_eq_zero.mp ha13_eq with ha13_zero | ha13_half
    · have ha22 : a₂₂ = 0 := by rw [ha13_zero] at ha22_eq; linear_combination -ha22_eq
      have ha33 : a₃₃ = 0 := by rw [ha13_zero] at ha33_eq; linear_combination -ha33_eq
      have hreq : r = exN1SolRank1 a₁₁ := by
        rw [← tensorOfLinearMap_rMinus b r, ← tensorOfLinearMap_rMinus b (exN1SolRank1 a₁₁)]
        congr 1; apply LinearMap.ext; intro ξ; ext i
        rw [hT, rMinus_exN1SolRank1_apply]
        fin_cases i <;> simp [ha12, ha13_zero, ha22, ha23, ha33]
      have ha11_ne : a₁₁ ≠ 0 := by
        intro h0; apply hr_ne; rw [hreq, h0, exN1SolRank1_def, zero_smul]
      exact Or.inl ⟨a₁₁, ha11_ne, hreq⟩
    · have ha13_val : a₁₃ = 1 / 2 := by linear_combination ha13_half / 2
      have hreq : r = exN1SolMain a₁₁ a₂₂ a₃₃ := by
        rw [← tensorOfLinearMap_rMinus b r,
          ← tensorOfLinearMap_rMinus b (exN1SolMain a₁₁ a₂₂ a₃₃)]
        congr 1; apply LinearMap.ext; intro ξ; ext i
        rw [hT, rMinus_exN1SolMain_apply]
        fin_cases i <;> simp [ha12, ha13_val, ha23]
      exact Or.inr ⟨a₁₁, a₂₂, a₃₃, ha2233, hreq⟩
  · rintro (⟨ρ, hρ, rfl⟩ | ⟨A, B, C, hBC, rfl⟩)
    · refine ⟨exN1SolRank1_isSymmetric ρ, ?_, exN1SolRank1_genSEq ρ⟩
      intro h0
      have h : ρ = 0 := by
        simpa using congr_fun
          (congrArg (fun t => rMinus t ((Pi.basisFun ℂ (Fin 3)).dualBasis 0)) h0) 0
      exact hρ h
    · exact ⟨exN1SolMain_isSymmetric A B C, exN1SolMain_ne_zero A B C, exN1SolMain_genSEq hBC⟩

/-! ### 3. Automorphism Group $\mathrm{Aut}(A, u)$ and Normal Forms -/

/-- The automorphism `ψ_λ` of `(A, u)` given by `u ↦ u`, `e₂ ↦ λ e₂`, `e₃ ↦ e₃`. -/
noncomputable def exN1Aut (lam : ℂˣ) : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x 0, (lam : ℂ) * x 1, x 2]
  invFun x := ![x 0, (lam⁻¹ : ℂ) * x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp; ring
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

@[simp]
theorem exN1Aut_apply (lam : ℂˣ) (x : Fin 3 → ℂ) :
    exN1Aut lam x = ![x 0, (lam : ℂ) * x 1, x 2] := by rfl

/-- Action of `exN1Aut lam` on the basis `{u, e₂, e₃}`. -/
theorem exN1Aut_basis (lam : ℂˣ) :
    exN1Aut lam exN1U = exN1U ∧
      exN1Aut lam exN1E2 = (lam : ℂ) • exN1E2 ∧
      exN1Aut lam exN1E3 = exN1E3 :=
  ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp,
   by ext i; fin_cases i <;> simp⟩

/-- Every `exN1Aut lam` preserves `exN1Mul` and fixes `exN1U`. -/
theorem exN1Aut_isAut (lam : ℂˣ) :
    (∀ x y : Fin 3 → ℂ, exN1Aut lam (exN1Mul x y) = exN1Mul (exN1Aut lam x) (exN1Aut lam y)) ∧
      exN1Aut lam exN1U = exN1U :=
  ⟨fun x y => by ext i; fin_cases i <;> simp [mul_left_comm], (exN1Aut_basis lam).1⟩

/-- Complete characterization of `Aut(A, u)`: a linear equivalence `ψ` of `Fin 3 → ℂ` preserves
`exN1Mul` and fixes `exN1U` if and only if there exists `lam : ℂˣ` such that
`ψ u = u`, `ψ e₂ = lam • e₂`, and `ψ e₃ = e₃`. -/
theorem exN1_aut_iff (ψ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) :
    ((∀ x y : Fin 3 → ℂ, ψ (exN1Mul x y) = exN1Mul (ψ x) (ψ y)) ∧ ψ exN1U = exN1U) ↔
      ∃ lam : ℂˣ, ψ exN1U = exN1U ∧ ψ exN1E2 = (lam : ℂ) • exN1E2 ∧ ψ exN1E3 = exN1E3 := by
  constructor
  · rintro ⟨hmul, hu⟩
    have he22 : exN1Mul (ψ exN1E2) (ψ exN1E2) = 0 := by
      rw [← hmul]
      have h0 : exN1Mul exN1E2 exN1E2 = 0 := by ext i; fin_cases i <;> simp
      rw [h0, map_zero]
    have hc : ψ exN1E2 2 = 0 := by
      have h2 : 2 * ψ exN1E2 2 * ψ exN1E2 2 = 0 := by simpa using congr_fun he22 2
      have hsq : ψ exN1E2 2 * ψ exN1E2 2 = 0 := by linear_combination h2 / 2
      exact mul_self_eq_zero.mp hsq
    have he33 : exN1Mul (ψ exN1E3) (ψ exN1E3) = (2 : ℂ) • ψ exN1E3 := by
      rw [← hmul, exN1Mul_e3_e3, map_smul]
    have hd : ψ exN1E3 0 = 0 := by
      have h0 : (0 : ℂ) = 2 * ψ exN1E3 0 := by simpa using congr_fun he33 0
      linear_combination -h0 / 2
    have h2_33 : 2 * ψ exN1E3 2 * ψ exN1E3 2 = 2 * ψ exN1E3 2 := by
      simpa using congr_fun he33 2
    have hf_eq : ψ exN1E3 2 * (ψ exN1E3 2 - 1) = 0 := by linear_combination h2_33 / 2
    have h1_33 : ψ exN1E3 2 * ψ exN1E3 1 = 2 * ψ exN1E3 1 := by
      simpa using congr_fun he33 1
    have hf : ψ exN1E3 2 = 1 := by
      rcases mul_eq_zero.mp hf_eq with hf0 | hf1
      · exfalso
        have he0 : ψ exN1E3 1 = 0 := by rw [hf0, zero_mul] at h1_33; linear_combination -h1_33 / 2
        have hψ3 : ψ exN1E3 = 0 := by ext i; fin_cases i <;> simp [hd, he0, hf0]
        have h := congr_fun (ψ.injective (hψ3.trans (map_zero ψ).symm)) 2
        simp at h
      · exact sub_eq_zero.mp hf1
    have he : ψ exN1E3 1 = 0 := by rw [hf, one_mul] at h1_33; linear_combination -h1_33
    have hψe3 : ψ exN1E3 = exN1E3 := by ext i; fin_cases i <;> simp [hd, he, hf]
    have he32 : exN1Mul (ψ exN1E3) (ψ exN1E2) = ψ exN1E2 := by rw [← hmul, exN1Mul_e3_e2]
    have ha : ψ exN1E2 0 = 0 := (by simpa using congr_fun he32 0 : (0 : ℂ) = ψ exN1E2 0).symm
    have hb_ne : ψ exN1E2 1 ≠ 0 := by
      intro hb0
      have hψ2 : ψ exN1E2 = 0 := by ext i; fin_cases i <;> simp [ha, hb0, hc]
      have h := congr_fun (ψ.injective (hψ2.trans (map_zero ψ).symm)) 1
      simp at h
    exact ⟨Units.mk0 (ψ exN1E2 1) hb_ne, hu, by ext i; fin_cases i <;> simp [ha, hc], hψe3⟩
  · rintro ⟨lam, hu, he2, he3⟩
    have hψ : ψ = exN1Aut lam := by
      apply LinearEquiv.ext; intro x
      have hx : x = x 0 • exN1U + x 1 • exN1E2 + x 2 • exN1E3 := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hx]
      simp only [map_add, map_smul, hu, he2, he3]
      ext i; fin_cases i <;> simp [mul_comm]
    rw [hψ]; exact exN1Aut_isAut lam

/-- Action of `exN1Aut lam` on the main solution family `exN1SolMain A B C`. -/
theorem exN1Aut_map_solMain (lam : ℂˣ) (A B C : ℂ) :
    TensorProduct.map (exN1Aut lam).toLinearMap (exN1Aut lam).toLinearMap (exN1SolMain A B C) =
      exN1SolMain A ((lam : ℂ) ^ 2 * B) C := by
  rcases exN1Aut_basis lam with ⟨hu, he2, he3⟩
  simp only [exN1SolMain_def, map_add, map_smul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    hu, he2, he3, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul, sq]
  ring_nf

private theorem exists_sq_eq_complex (z : ℂ) : ∃ w : ℂ, w * w = z := by
  rcases IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2) with ⟨w, hw⟩
  exact ⟨w, by simpa [sq] using hw⟩

/-- Normal-form classification up to `Aut(A, u)`: every nonzero symmetric solution of
`genSEq exN1Mul exN1U r = 0` is equivalent under an automorphism of `(A, u)` to one of
`exN1SolRank1 ρ` (`ρ ≠ 0`), `exN1SolNd μ`, or `exN1SolDeg μ ν`. -/
theorem exN1_nonzero_symmGenSEqSol_normal_form {r : (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)}
    (hr_symm : IsSymmetricTensor r) (hr_ne : r ≠ 0) (hr_sol : genSEq exN1Mul exN1U r = 0) :
    ∃ ψ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ),
      (∀ x y : Fin 3 → ℂ, ψ (exN1Mul x y) = exN1Mul (ψ x) (ψ y)) ∧
      ψ exN1U = exN1U ∧
      ((∃ ρ : ℂ, ρ ≠ 0 ∧
          TensorProduct.map ψ.toLinearMap ψ.toLinearMap r = exN1SolRank1 ρ) ∨
        (∃ μ : ℂ, TensorProduct.map ψ.toLinearMap ψ.toLinearMap r = exN1SolNd μ) ∨
        (∃ μ ν : ℂ, TensorProduct.map ψ.toLinearMap ψ.toLinearMap r = exN1SolDeg μ ν)) := by
  rcases (exN1_nonzero_symmGenSEqSol_iff r).mp ⟨hr_symm, hr_ne, hr_sol⟩ with
    ⟨ρ, hρ, rfl⟩ | ⟨A, B, C, hBC, rfl⟩
  · exact ⟨LinearEquiv.refl ℂ (Fin 3 → ℂ), fun _ _ => rfl, rfl,
      Or.inl ⟨ρ, hρ, LinearMap.congr_fun TensorProduct.map_id _⟩⟩
  · by_cases hB : B = 0
    · subst hB
      refine ⟨LinearEquiv.refl ℂ (Fin 3 → ℂ), fun _ _ => rfl, rfl, Or.inr (Or.inr ⟨A, C, ?_⟩)⟩
      rw [exN1SolDeg_def]
      exact LinearMap.congr_fun TensorProduct.map_id _
    · have hC : C = 0 := (mul_eq_zero.mp hBC).resolve_left hB
      subst hC
      obtain ⟨w, hw⟩ := exists_sq_eq_complex B⁻¹
      have hw_ne : w ≠ 0 := by
        intro hw0; rw [hw0, zero_mul] at hw; exact inv_ne_zero hB hw.symm
      let lam : ℂˣ := Units.mk0 w hw_ne
      refine ⟨exN1Aut lam, (exN1Aut_isAut lam).1, (exN1Aut_isAut lam).2, Or.inr (Or.inl ⟨A, ?_⟩)⟩
      rw [exN1Aut_map_solMain, exN1SolNd_def]
      have hlamB : (lam : ℂ) ^ 2 * B = 1 := by
        change w ^ 2 * B = 1; rw [sq, hw, inv_mul_cancel₀ hB]
      rw [hlamB]

/-! ### 4. Type 1 vs Type 2 Split and Generalized Hessian Correspondence -/

/-- For `ρ ≠ 0`, the range of `(r_ρ)^♯` is `span ℂ {u}`. -/
theorem exN1SolRank1_range {ρ : ℂ} (hρ : ρ ≠ 0) :
    LinearMap.range (rMinus (exN1SolRank1 ρ)) = Submodule.span ℂ ({exN1U} : Set (Fin 3 → ℂ)) := by
  ext x
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨ξ, rfl⟩; exact ⟨ρ * ξ exN1U, by ext i; fin_cases i <;> simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨(c / ρ) • (Pi.basisFun ℂ (Fin 3)).dualBasis 0,
      by ext i; fin_cases i <;> simp [div_mul_cancel₀ _ hρ]⟩

/-- For `ρ ≠ 0`, `r_ρ = ρ (u ⊗ u)` is a Type 1 symmetric solution. -/
theorem exN1SolRank1_isType1 {ρ : ℂ} (hρ : ρ ≠ 0) :
    IsType1SymmSol exN1Mul exN1U (exN1SolRank1 ρ) := by
  rw [isType1SymmSol_iff]
  refine ⟨exN1SolRank1_isSymmetric ρ, exN1SolRank1_genSEq ρ, ?_⟩
  rw [exN1SolRank1_range hρ]; exact Submodule.subset_span rfl

/-- The `3 × 3` matrix of `(r_μ^{nd})^♯` in the basis `{u, e₂, e₃}`. -/
noncomputable def exN1SolNdMatrix (μ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![μ, 0, (1 / 2 : ℂ); 0, 1, 0; (1 / 2 : ℂ), 0, 0]

/-- The determinant of `exN1SolNdMatrix μ` is `-1/4`. -/
theorem exN1SolNdMatrix_det (μ : ℂ) : (exN1SolNdMatrix μ).det = -(1 / 4 : ℂ) := by
  simp [exN1SolNdMatrix, Matrix.det_fin_three]; ring

/-- Matrix representation of `rMinus (exN1SolNd μ)` in the basis `{u, e₂, e₃}`. -/
theorem rMinus_exN1SolNd_eq_mulVec (μ : ℂ) (ξ : Module.Dual ℂ (Fin 3 → ℂ)) :
    rMinus (exN1SolNd μ) ξ =
      (exN1SolNdMatrix μ).mulVec (fun i => ξ (Pi.basisFun ℂ (Fin 3) i)) := by
  ext i; fin_cases i <;>
    simp [exN1SolNdMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      exN1U_def, exN1E2_def, exN1E3_def]

/-- For every `μ ∈ ℂ`, `r_μ^{nd}` is nondegenerate (`rMinus (exN1SolNd μ)` is bijective). -/
theorem exN1SolNd_bijective (μ : ℂ) : Function.Bijective (rMinus (exN1SolNd μ)) := by
  let b := Pi.basisFun ℂ (Fin 3)
  constructor
  · intro ξ₁ ξ₂ h
    have h0 : μ * ξ₁ exN1U + (1 / 2 : ℂ) * ξ₁ exN1E3 =
        μ * ξ₂ exN1U + (1 / 2 : ℂ) * ξ₂ exN1E3 := by simpa using congr_fun h 0
    have h1 : ξ₁ exN1E2 = ξ₂ exN1E2 := by simpa using congr_fun h 1
    have h2 : (1 / 2 : ℂ) * ξ₁ exN1U = (1 / 2 : ℂ) * ξ₂ exN1U := by simpa using congr_fun h 2
    have hu : ξ₁ exN1U = ξ₂ exN1U := by linear_combination 2 * h2
    have he3 : ξ₁ exN1E3 = ξ₂ exN1E3 := by linear_combination 2 * (h0 - μ * hu)
    apply LinearMap.ext; intro v
    rw [dual_eval_three ξ₁ v, dual_eval_three ξ₂ v, hu, h1, he3]
  · intro x
    refine ⟨(2 * x 2) • b.dualBasis 0 + x 1 • b.dualBasis 1 +
        (2 * x 0 - 4 * μ * x 2) • b.dualBasis 2, ?_⟩
    rw [rMinus_exN1SolNd_apply]
    ext i; fin_cases i <;> simp [b]; ring

/-- For every `μ ∈ ℂ`, `range (rMinus (exN1SolNd μ)) = ⊤`. -/
theorem exN1SolNd_range (μ : ℂ) : LinearMap.range (rMinus (exN1SolNd μ)) = ⊤ :=
  LinearMap.range_eq_top.mpr (exN1SolNd_bijective μ).2

/-- For every `μ ∈ ℂ`, `r_μ^{nd}` is a nondegenerate Type 1 symmetric solution. -/
theorem exN1SolNd_isType1 (μ : ℂ) : IsType1SymmSol exN1Mul exN1U (exN1SolNd μ) := by
  rw [isType1SymmSol_iff]
  refine ⟨exN1SolMain_isSymmetric μ 1 0, exN1SolMain_genSEq (by norm_num), ?_⟩
  rw [exN1SolNd_range μ]; trivial

/-- The inverse tensor of the generalized Hessian form `exN1Gamma κ` equals `exN1SolNd (-κ / 4)`. -/
theorem exN1Gamma_invTensor_eq_solNd (κ : ℂ) :
    let hnd := (isGenHessianPreLie_iff.mp (exN1_isGenHessianPreLie κ)).2.2.2.1
    tensorOfLinearMap (Pi.basisFun ℂ (Fin 3))
        (bilinToDualEquiv (exN1Gamma κ) hnd).symm.toLinearMap =
      exN1SolNd (-κ / 4) := by
  intro hnd
  let b := Pi.basisFun ℂ (Fin 3)
  rw [← tensorOfLinearMap_rMinus b (exN1SolNd (-κ / 4))]
  congr 1; apply LinearMap.ext; intro ξ
  apply (bilinToDualEquiv (exN1Gamma κ) hnd).injective
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext; intro y
  rw [bilinToDualEquiv_apply, dual_eval_three ξ y]; simp; ring

private theorem mem_span_u_e3_iff (x : Fin 3 → ℂ) :
    x ∈ Submodule.span ℂ ({exN1U, exN1E3} : Set (Fin 3 → ℂ)) ↔ x 1 = 0 := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, c, rfl⟩; simp
  · intro hx1; exact ⟨x 0, x 2, by ext i; fin_cases i <;> simp [hx1]⟩

/-- The subspace `span ℂ {u, e₃}` is a pre-Lie subalgebra of `A` (closed under `exN1Mul`). -/
theorem exN1_span_u_e3_closed :
    ∀ x ∈ Submodule.span ℂ ({exN1U, exN1E3} : Set (Fin 3 → ℂ)),
      ∀ y ∈ Submodule.span ℂ ({exN1U, exN1E3} : Set (Fin 3 → ℂ)),
        exN1Mul x y ∈ Submodule.span ℂ ({exN1U, exN1E3} : Set (Fin 3 → ℂ)) := by
  intro x hx y hy; rw [mem_span_u_e3_iff] at hx hy ⊢; simp [hy]

/-- When `μ * ν ≠ 1/4`, the range of `(r_{μ,ν}^0)^♯` is `span ℂ {u, e₃}`. -/
theorem exN1SolDeg_range_of_ne {μ ν : ℂ} (h : μ * ν ≠ (1 / 4 : ℂ)) :
    LinearMap.range (rMinus (exN1SolDeg μ ν)) =
      Submodule.span ℂ ({exN1U, exN1E3} : Set (Fin 3 → ℂ)) := by
  let b := Pi.basisFun ℂ (Fin 3)
  have hΔ : 4 * μ * ν - 1 ≠ 0 := fun h0 => h (by linear_combination h0 / 4)
  ext x
  rw [LinearMap.mem_range, mem_span_u_e3_iff]
  constructor
  · rintro ⟨ξ, rfl⟩; simp
  · intro hx1
    refine ⟨((4 * ν * x 0 - 2 * x 2) / (4 * μ * ν - 1)) • b.dualBasis 0 +
        ((-2 * x 0 + 4 * μ * x 2) / (4 * μ * ν - 1)) • b.dualBasis 2, ?_⟩
    rw [rMinus_exN1SolDeg_apply]
    have h0 : μ * ((4 * ν * x 0 - 2 * x 2) / (4 * μ * ν - 1)) +
        (1 / 2 : ℂ) * ((-2 * x 0 + 4 * μ * x 2) / (4 * μ * ν - 1)) = x 0 := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hΔ]; ring
    have h2 : (1 / 2 : ℂ) * ((4 * ν * x 0 - 2 * x 2) / (4 * μ * ν - 1)) +
        ν * ((-2 * x 0 + 4 * μ * x 2) / (4 * μ * ν - 1)) = x 2 := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hΔ]; ring
    ext i; fin_cases i
    · simpa [b] using h0
    · simp [hx1]
    · simpa [b] using h2

/-- When `μ * ν = 1/4`, the range of `(r_{μ,ν}^0)^♯` is `span ℂ {μ • u + (1/2) • e₃}`. -/
theorem exN1SolDeg_range_of_eq {μ ν : ℂ} (h : μ * ν = (1 / 4 : ℂ)) :
    LinearMap.range (rMinus (exN1SolDeg μ ν)) =
      Submodule.span ℂ ({μ • exN1U + (1 / 2 : ℂ) • exN1E3} : Set (Fin 3 → ℂ)) := by
  let b := Pi.basisFun ℂ (Fin 3)
  ext x
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨ξ, rfl⟩
    refine ⟨ξ exN1U + 2 * ν * ξ exN1E3, ?_⟩
    ext i; fin_cases i
    · simp; linear_combination 2 * ξ exN1E3 * h
    · simp
    · simp; ring
  · rintro ⟨c, rfl⟩
    refine ⟨c • b.dualBasis 0, ?_⟩
    ext i; fin_cases i <;> simp [b]

/-- Exact Type 1 criterion for `r_{μ,ν}^0`: it is Type 1 if and only if `μ * ν ≠ 1/4`. -/
theorem exN1SolDeg_isType1_iff (μ ν : ℂ) :
    IsType1SymmSol exN1Mul exN1U (exN1SolDeg μ ν) ↔ μ * ν ≠ (1 / 4 : ℂ) := by
  rw [isType1SymmSol_iff]
  constructor
  · rintro ⟨_, _, hu⟩ hEq
    rw [exN1SolDeg_range_of_eq hEq, Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, hc⟩
    have h0 : c * μ = 1 := by simpa using congr_fun hc 0
    have h2 : c * (1 / 2 : ℂ) = 0 := by simpa using congr_fun hc 2
    have hc0 : c = 0 := by linear_combination 2 * h2
    rw [hc0, zero_mul] at h0; exact zero_ne_one h0
  · intro hNe
    refine ⟨exN1SolMain_isSymmetric μ 0 ν, exN1SolMain_genSEq (by simp), ?_⟩
    rw [exN1SolDeg_range_of_ne hNe, mem_span_u_e3_iff]; simp

/-- Exact Type 2 criterion for `r_{μ,ν}^0`: it is Type 2 if and only if `μ * ν = 1/4`. -/
theorem exN1SolDeg_isType2_iff (μ ν : ℂ) :
    IsType2SymmSol exN1Mul exN1U (exN1SolDeg μ ν) ↔ μ * ν = (1 / 4 : ℂ) := by
  have h1 := exN1SolDeg_isType1_iff μ ν
  have hsym : IsSymmetricTensor (exN1SolDeg μ ν) := exN1SolMain_isSymmetric μ 0 ν
  have hsol : genSEq exN1Mul exN1U (exN1SolDeg μ ν) = 0 := exN1SolMain_genSEq (by simp)
  simp only [isType1SymmSol_iff, isType2SymmSol_iff, hsym, hsol, true_and] at h1 ⊢
  rw [h1, not_not]

/-- For `v_μ = μ • u + (1/2) • e₃`, we have `v_μ · v_μ = (1/2) • e₃`. -/
theorem exN1Mul_vMu_self (μ : ℂ) :
    exN1Mul (μ • exN1U + (1 / 2 : ℂ) • exN1E3) (μ • exN1U + (1 / 2 : ℂ) • exN1E3) =
      (1 / 2 : ℂ) • exN1E3 := by
  ext i; fin_cases i <;> simp

/-- For any Type 2 solution `r_{μ,ν}^0` (`μ * ν = 1/4`), `range (rMinus (exN1SolDeg μ ν))`
is not closed under `exN1Mul`. -/
theorem exN1SolDeg_range_not_closed_of_eq {μ ν : ℂ} (h : μ * ν = (1 / 4 : ℂ)) :
    ¬ (∀ x ∈ LinearMap.range (rMinus (exN1SolDeg μ ν)),
        ∀ y ∈ LinearMap.range (rMinus (exN1SolDeg μ ν)),
          exN1Mul x y ∈ LinearMap.range (rMinus (exN1SolDeg μ ν))) := by
  intro hclosed
  have hμ : μ ≠ 0 := by intro h0; rw [h0, zero_mul] at h; norm_num at h
  let v := μ • exN1U + (1 / 2 : ℂ) • exN1E3
  have hv : v ∈ LinearMap.range (rMinus (exN1SolDeg μ ν)) := by
    rw [exN1SolDeg_range_of_eq h]; exact Submodule.subset_span rfl
  have hvv := hclosed v hv v hv
  rw [exN1Mul_vMu_self μ, exN1SolDeg_range_of_eq h, Submodule.mem_span_singleton] at hvv
  rcases hvv with ⟨c, hc⟩
  have h0 : c * μ = 0 := by simpa using congr_fun hc 0
  have h2 : c * (1 / 2 : ℂ) = 1 / 2 := by simpa using congr_fun hc 2
  have hc1 : c = 1 := by linear_combination 2 * h2
  rw [hc1, one_mul] at h0; exact hμ h0

/-- For any Type 2 solution `r_{μ,ν}^0` (`μ * ν = 1/4`), adjoining `span ℂ {u}` yields the
pre-Lie subalgebra `span ℂ {u, e₃}`. -/
theorem exN1SolDeg_range_sup_u_of_eq {μ ν : ℂ} (h : μ * ν = (1 / 4 : ℂ)) :
    LinearMap.range (rMinus (exN1SolDeg μ ν)) ⊔ Submodule.span ℂ ({exN1U} : Set (Fin 3 → ℂ)) =
      Submodule.span ℂ ({exN1U, exN1E3} : Set (Fin 3 → ℂ)) := by
  rw [exN1SolDeg_range_of_eq h]
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, mem_span_u_e3_iff]; simp
    · rw [Submodule.span_singleton_le_iff_mem, mem_span_u_e3_iff]; simp
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    · let S := Submodule.span ℂ ({μ • exN1U + (1 / 2 : ℂ) • exN1E3} : Set (Fin 3 → ℂ)) ⊔
          Submodule.span ℂ ({exN1U} : Set (Fin 3 → ℂ))
      have hv : μ • exN1U + (1 / 2 : ℂ) • exN1E3 ∈ S :=
        Submodule.mem_sup_left (Submodule.subset_span rfl)
      have hu : exN1U ∈ S := Submodule.mem_sup_right (Submodule.subset_span rfl)
      have he3 : (2 : ℂ) • (μ • exN1U + (1 / 2 : ℂ) • exN1E3) - (2 * μ) • exN1U = exN1E3 := by
        ext i; fin_cases i <;> simp
      have hmem : (2 : ℂ) • (μ • exN1U + (1 / 2 : ℂ) • exN1E3) - (2 * μ) • exN1U ∈ S :=
        Submodule.sub_mem S (Submodule.smul_mem S _ hv) (Submodule.smul_mem S _ hu)
      rwa [he3] at hmem

end Papers.arxiv_2606_04041
