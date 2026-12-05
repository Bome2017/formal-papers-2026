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

public import Papers.arxiv_2606_04041.StructureTheory
public import Papers.arxiv_2606_04041.Classification3DModels
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Completeness of the Three-Dimensional Complex Classification

This file completes the proof of Theorem 4.7 (`thm:classification-3d-GHLSA`) of
Y. Sun, Z. Hao, Z. Zhang, and L. Chen,
*$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations*
(`arXiv:2606.04041v1`), showing that every three-dimensional complex `u`-generalized Hessian pre-Lie
algebra with `u ≠ 0` is isomorphic to a unique (up to `Model3D.ParamEq`) model in the 13-family
catalogue `Model3D`:

- **Part A (`γ u u = 0`)**: By `exists_doubleExt_equiv`, any isotropic 3D algebra is a double
  extension of a 1D Hessian pre-Lie algebra `(A₀, star, γ₀)`. Solving the compatibility equations
  of `DoubleExtData` over `ℂ` yields exactly the isotropic branches `(3)`, `(5)`, `(7)[c = 1]`,
  `(8)[f = 0]`, `(9)`, and `(13)`.
- **Part B (`γ u u ≠ 0`)**: By `exists_nonisotropic_equiv`, any non-isotropic 3D algebra is an
  annihilator extension of a 2D Hessian pre-Lie algebra `(V, star, f)`. Classifying commutative
  and non-commutative 2D complex Hessian pre-Lie algebras yields exactly the non-isotropic
  branches `(1)`, `(2)`, `(4)`, `(6)`, `(7)`, `(8)`, `(10)`, `(11)`, and `(12)`.

All results are proved from scratch under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_04041

open LinearMap

/-! ### 1. Complex Root Extraction and Basis-Equivalence Helpers -/

private theorem exists_sq_eq (z : ℂ) : ∃ r : ℂ, r * r = z := by
  rcases IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2) with ⟨r, hr⟩
  exact ⟨r, by simpa [sq] using hr⟩

private theorem exists_cube_eq (z : ℂ) : ∃ r : ℂ, r * r * r = z := by
  rcases IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 3) with ⟨r, hr⟩
  exact ⟨r, by linear_combination hr⟩

private def basisMap3 {B : Type*} [AddCommGroup B] [Module ℂ B] (b₀ b₁ b₂ : B) :
    (Fin 3 → ℂ) →ₗ[ℂ] B where
  toFun x := x 0 • b₀ + x 1 • b₁ + x 2 • b₂
  map_add' x y := by simp only [Pi.add_apply]; module
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module

@[simp]
private theorem basisMap3_apply {B : Type*} [AddCommGroup B] [Module ℂ B]
    (b₀ b₁ b₂ : B) (x : Fin 3 → ℂ) :
    basisMap3 b₀ b₁ b₂ x = x 0 • b₀ + x 1 • b₁ + x 2 • b₂ := rfl

private theorem equiv_to_model_direct
    {B : Type*} [AddCommGroup B] [Module ℂ B] [Module.Finite ℂ B]
    (hdim : Module.finrank ℂ B = 3)
    {mul : B →ₗ[ℂ] B →ₗ[ℂ] B} {u : B} {γ : LinearMap.BilinForm ℂ B}
    (m : Model3D) (b₀ b₁ b₂ : B)
    (hmul : ∀ x y : Fin 3 → ℂ,
      basisMap3 b₀ b₁ b₂ (m.mul x y) = mul (basisMap3 b₀ b₁ b₂ x) (basisMap3 b₀ b₁ b₂ y))
    (hu : basisMap3 b₀ b₁ b₂ m.u = u)
    (hγ : ∀ x y : Fin 3 → ℂ, γ (basisMap3 b₀ b₁ b₂ x) (basisMap3 b₀ b₁ b₂ y) = m.gamma x y) :
    Nonempty (GenHessianPreLieEquiv mul u γ m.mul m.u m.gamma) := by
  let ψ : (Fin 3 → ℂ) →ₗ[ℂ] B := basisMap3 b₀ b₁ b₂
  have hmnondeg : m.gamma.Nondegenerate :=
    (isGenHessianPreLie_iff.mp m.isGenHessianPreLie).2.2.2.1
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply hmnondeg.1
    intro y
    rw [← hγ x y, hx, map_zero, LinearMap.zero_apply]
  have hfin : Module.finrank ℂ (Fin 3 → ℂ) = Module.finrank ℂ B := by
    rw [Module.finrank_fin_fun, hdim]
  have hsurj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  let e : GenHessianPreLieEquiv m.mul m.u m.gamma mul u γ :=
    { toLinearEquiv := LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩
      map_mul' := hmul
      map_u' := hu
      map_gamma' := hγ }
  exact ⟨e.symm⟩

/-! ### 2. Part A: Isotropic 3D Completeness (`γ u u = 0`) -/

private theorem doubleExt_1d_s_zero
    {A₀ : Type*} [AddCommGroup A₀] [Module ℂ A₀] [Module.Finite ℂ A₀]
    (hdim₀ : Module.finrank ℂ A₀ = 1)
    {star : A₀ →ₗ[ℂ] A₀ →ₗ[ℂ] A₀} {γ₀ : LinearMap.BilinForm ℂ A₀}
    (data : DoubleExtData star γ₀)
    {e : A₀} (he : e ≠ 0) (hspan : ∀ x : A₀, ∃ c : ℂ, x = c • e)
    (hs : star e e = 0) (hg : γ₀ e e = 1) :
    ∃ m : Model3D, Nonempty (GenHessianPreLieEquiv
      (doubleExtMul star data) doubleExtU (doubleExtForm γ₀) m.mul m.u m.gamma) := by
  have hdim3 : Module.finrank ℂ (ℂ × A₀ × ℂ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim₀]
  rcases hspan (data.D e) with ⟨d, hD⟩
  rcases hspan (data.E e) with ⟨E, hE⟩
  rcases hspan data.b₀ with ⟨b₀, hb₀⟩
  have hG1 : (2 * d - E - 1) - data.β e e = 0 := by
    have h := data.G1 e e
    rw [hD, hE] at h; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hg, mul_one] at h
    linear_combination h
  have hG2 : data.del e - 2 * data.ρ e + b₀ = 0 := by
    have h := data.G2 e
    rw [hb₀] at h; simp only [map_smul, smul_eq_mul, hg, mul_one] at h
    linear_combination h
  have hL5 : (2 * d - E) * data.β e e = 0 := by
    have h := data.L5 e e
    rw [hD, hE, hs] at h
    simp only [map_zero, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    linear_combination h
  have hL6 : E * (1 - E) = 0 := by
    have h := data.L6 e
    rw [hD, hE, hb₀] at h; simp only [map_smul, hs, smul_zero, add_zero] at h
    rw [hD, hE] at h
    have hsm : (E * (1 - E)) • e = 0 := by
      have : (E * (1 - E)) • e =
          d • (E • e) - E • (d • e) - E • (E • e) + E • e := by module
      rw [this, h]
    exact (smul_eq_zero.mp hsm).resolve_right he
  have hL7 : (d - E + 1) * data.ρ e - E * data.del e + b₀ * data.β e e = 0 := by
    have h := data.L7 e
    rw [hD, hE, hb₀] at h; simp only [map_smul, smul_eq_mul] at h
    linear_combination h
  have hE_cases : E = 0 ∨ E = 1 := by
    rcases mul_eq_zero.mp hL6 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linear_combination -h1)
  have h2dE_cases : 2 * d - E = 0 ∨ data.β e e = 0 := mul_eq_zero.mp hL5
  rcases hE_cases with rfl | rfl
  · rcases h2dE_cases with hd0 | hb0
    · -- Subcase A1a: E = 0, d = 0, β = -1, del = ρ = b₀ → (7)[c=1] or (8)[f=0]
      have hd : d = 0 := by linear_combination hd0 / 2
      have hb : data.β e e = -1 := by linear_combination -hG1 + hd0
      have hr : data.ρ e = b₀ := by rw [hd, hb] at hL7; linear_combination hL7
      have hp : data.del e = b₀ := by linear_combination hG2 + 2 * hr
      let b1 : ℂ × A₀ × ℂ := (data.μ + b₀ * b₀, b₀ • e, 1)
      let b2 : ℂ × A₀ × ℂ := (-(Complex.I * b₀), Complex.I • e, 0)
      let b3 : ℂ × A₀ × ℂ := (1, 0, 0)
      have hmul_c : ∀ x y : Fin 3 → ℂ,
          basisMap3 b1 b2 b3 ![x 0 * y 0, 0, x 1 * y 1] =
            doubleExtMul star data (basisMap3 b1 b2 b3 x) (basisMap3 b1 b2 b3 y) := by
        intro x y
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [b1, b2, b3, hb, hp, hr]; linear_combination (x 1 * y 1) * Complex.I_sq
        · simp [b1, b2, b3, hs, hD, hE, hb₀, hd]
        · simp [b1, b2, b3]
      by_cases hα : 3 * b₀ * b₀ + 2 * data.μ = 0
      · refine ⟨.cPlusA22II 0, equiv_to_model_direct hdim3 (.cPlusA22II 0) b1 b2 b3
          (fun x y => by simpa using hmul_c x y)
          (by simp [b1, b2, b3, doubleExtU_def]) fun x y => ?_⟩
        simp [b1, b2, b3, hg]
        linear_combination (x 0 * y 0) * hα + (x 1 * y 1) * Complex.I_sq
      · let αu : ℂˣ := Units.mk0 (3 * b₀ * b₀ + 2 * data.μ) hα
        refine ⟨.cPlusA22I αu 1, equiv_to_model_direct hdim3 (.cPlusA22I αu 1) b1 b2 b3
          (fun x y => by simpa using hmul_c x y)
          (by simp [b1, b2, b3, doubleExtU_def]) fun x y => ?_⟩
        simp [b1, b2, b3, αu, hg]
        linear_combination (x 1 * y 1) * Complex.I_sq
    · -- Subcase A1b: E = 0, β = 0, d = 1/2, ρ = 0, del = -b₀ → (9) n1
      have hd : d = (1 : ℂ) / 2 := by linear_combination (hG1 + hb0) / 2
      have hr : data.ρ e = 0 := by rw [hd, hb0] at hL7; linear_combination (2 / 3 : ℂ) * hL7
      have hp : data.del e = -b₀ := by linear_combination hG2 + 2 * hr
      let b1 : ℂ × A₀ × ℂ := ((1 : ℂ) / 2, 0, 0)
      let b2 : ℂ × A₀ × ℂ := (-(2 * b₀), e, 0)
      let b3 : ℂ × A₀ × ℂ := (2 * data.μ - 4 * b₀ * b₀, (4 * b₀) • e, 2)
      refine ⟨.n1 (8 * data.μ), equiv_to_model_direct hdim3 (.n1 (8 * data.μ)) b1 b2 b3
        (fun x y => ?_) ?_ (fun x y => ?_)⟩
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [b1, b2, b3, hb0, hp, hr]; ring
        · simp [b1, b2, b3, hs, hD, hE, hb₀, hd]; module
        · simp [b1, b2, b3]; ring
      · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [b1, b2, b3, doubleExtU_def]
      · simp [b1, b2, b3, hg]; ring
  · rcases h2dE_cases with hd1 | hb0
    · -- Subcase A1c: E = 1, d = 1/2, β = -1, ρ = 0, del = -b₀ → (13) n44Iso
      have hd : d = (1 : ℂ) / 2 := by linear_combination hd1 / 2
      have hb : data.β e e = -1 := by linear_combination -hG1 + hd1
      have hr : data.ρ e = 0 := by rw [hd, hb] at hL7; linear_combination -(2 / 3 : ℂ) * (hL7 + hG2)
      have hp : data.del e = -b₀ := by linear_combination hG2 + 2 * hr
      let b1 : ℂ × A₀ × ℂ := (-1, 0, 0)
      let b2 : ℂ × A₀ × ℂ := (2 * b₀, e, 0)
      let b3 : ℂ × A₀ × ℂ := (4 * b₀ * b₀ - 2 * data.μ, (4 * b₀) • e, -2)
      refine ⟨.n44Iso (8 * data.μ), equiv_to_model_direct hdim3 (.n44Iso (8 * data.μ)) b1 b2 b3
        (fun x y => ?_) ?_ (fun x y => ?_)⟩
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [b1, b2, b3, hb, hp, hr]; ring
        · simp [b1, b2, b3, hs, hD, hE, hb₀, hd]; module
        · simp [b1, b2, b3]; ring
      · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [b1, b2, b3, doubleExtU_def]
      · simp [b1, b2, b3, hg]; ring
    · -- Subcase A1d: E = 1, β = 0, d = 1, del = ρ = b₀ → (3) dualNumI
      have hd : d = 1 := by linear_combination (hG1 + hb0) / 2
      have hr : data.ρ e = b₀ := by rw [hd, hb0] at hL7; linear_combination -hL7 - hG2
      have hp : data.del e = b₀ := by linear_combination hG2 + 2 * hr
      let b1 : ℂ × A₀ × ℂ := (data.μ - 2 * b₀ * b₀, (-b₀) • e, 1)
      let b2 : ℂ × A₀ × ℂ := (b₀, e, 0)
      let b3 : ℂ × A₀ × ℂ := (1, 0, 0)
      refine ⟨.dualNumI (2 * data.μ - 3 * b₀ * b₀),
        equiv_to_model_direct hdim3 (.dualNumI (2 * data.μ - 3 * b₀ * b₀)) b1 b2 b3
          (fun x y => ?_) (by simp [b1, b2, b3, doubleExtU_def]) (fun x y => ?_)⟩
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [b1, b2, b3, hb0, hp, hr]; ring
        · simp [b1, b2, b3, hs, hD, hE, hb₀, hd]; module
        · simp [b1, b2, b3]
      · simp [b1, b2, b3, hg]; ring

private theorem doubleExt_1d_s_one
    {A₀ : Type*} [AddCommGroup A₀] [Module ℂ A₀] [Module.Finite ℂ A₀]
    (hdim₀ : Module.finrank ℂ A₀ = 1)
    {star : A₀ →ₗ[ℂ] A₀ →ₗ[ℂ] A₀} {γ₀ : LinearMap.BilinForm ℂ A₀}
    (data : DoubleExtData star γ₀)
    {e : A₀} (he : e ≠ 0) (hspan : ∀ x : A₀, ∃ c : ℂ, x = c • e)
    (hs : star e e = e) (hg : γ₀ e e ≠ 0) :
    ∃ m : Model3D, Nonempty (GenHessianPreLieEquiv
      (doubleExtMul star data) doubleExtU (doubleExtForm γ₀) m.mul m.u m.gamma) := by
  have hdim3 : Module.finrank ℂ (ℂ × A₀ × ℂ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim₀]
  rcases hspan (data.D e) with ⟨d, hD⟩
  rcases hspan (data.E e) with ⟨E, hE⟩
  rcases hspan data.b₀ with ⟨b₀, hb₀⟩
  have hL4 : d - E = 0 := by
    have h := data.L4 e e
    rw [hD, hE, hs] at h; simp only [map_smul, LinearMap.smul_apply, hs, hD] at h
    have hsm : (d - E) • e = 0 := by
      have : (d - E) • e = d • e - d • e - E • e + d • e := by module
      rw [this, h]
    exact (smul_eq_zero.mp hsm).resolve_right he
  have hEd : E = d := by linear_combination -hL4
  have hG1 : data.β e e = (d - 1) * γ₀ e e := by
    have h := data.G1 e e
    rw [hD, hE, hEd] at h; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    linear_combination -h
  have hL6 : b₀ = d * (d - 1) := by
    have h := data.L6 e
    rw [hD, hE, hEd, hb₀] at h; simp only [map_smul, hs] at h; rw [hD, hE, hEd] at h
    have hsm : (b₀ - d * (d - 1)) • e = 0 := by
      have : (b₀ - d * (d - 1)) • e =
          d • (d • e) - d • (d • e) - d • (d • e) + b₀ • e + d • e := by module
      rw [this, h]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_right he)
  have hL5 : data.del e = d * (d - 1) * γ₀ e e := by
    have h := data.L5 e e
    rw [hD, hE, hEd, hs] at h; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    linear_combination -h + d * hG1
  have hG2 : data.ρ e = d * (d - 1) * γ₀ e e := by
    have h := data.G2 e
    rw [hb₀] at h; simp only [map_smul, smul_eq_mul] at h
    linear_combination (hL5 + γ₀ e e * hL6 - h) / 2
  let α : ℂ := 2 * data.μ + d * d * (3 - 2 * d) * γ₀ e e
  let βu : ℂˣ := Units.mk0 (-(γ₀ e e)) (neg_ne_zero.mpr hg)
  let b1 : ℂ × A₀ × ℂ := (data.μ - d * d * (d - 1) * γ₀ e e, (-d) • e, 1)
  let b2 : ℂ × A₀ × ℂ := ((d - 1) * γ₀ e e, e, 0)
  let b3 : ℂ × A₀ × ℂ := (1, 0, 0)
  refine ⟨.splitIso α βu, equiv_to_model_direct hdim3 (.splitIso α βu) b1 b2 b3
    (fun x y => ?_) (by simp [b1, b2, b3, doubleExtU_def]) (fun x y => ?_)⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [b1, b2, b3, hG1, hL5, hG2]; ring
    · simp [b1, b2, b3, hs, hD, hE, hEd, hb₀, hL6]; module
    · simp [b1, b2, b3]
  · simp [b1, b2, b3, α, βu]; ring

private theorem classification_3d_isotropic
    {A : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
    (hdim : Module.finrank ℂ A = 3)
    {mul : A →ₗ[ℂ] A →ₗ[ℂ] A} {u : A} {γ : LinearMap.BilinForm ℂ A}
    (hA : IsGenHessianPreLie mul u γ) (hu : u ≠ 0) (huu : γ u u = 0) :
    ∃ m : Model3D, Nonempty (GenHessianPreLieEquiv mul u γ m.mul m.u m.gamma) := by
  rcases exists_doubleExt_equiv (two_ne_zero : (2 : ℂ) ≠ 0) hA hu huu with
    ⟨A₀, star, γ₀, data, hHess, hdim₀_add, ⟨e_de⟩⟩
  have hdim₀ : Module.finrank ℂ A₀ = 1 := by
    have h := hdim₀_add
    omega
  let bas := Module.finBasisOfFinrankEq ℂ A₀ hdim₀
  let e : A₀ := bas 0
  have he : e ≠ 0 := bas.ne_zero 0
  have hspan : ∀ x : A₀, ∃ c : ℂ, x = c • e := fun x =>
    ⟨bas.repr x 0, by have h := (bas.sum_repr x).symm; rw [Fin.sum_univ_one] at h; exact h⟩
  have hg₀ : γ₀ e e ≠ 0 := by
    intro h0; apply he
    apply (isHessianPreLie_iff.mp hHess).2.2.1.1
    intro y; rcases hspan y with ⟨c, rfl⟩; simp [h0]
  rcases hspan (star e e) with ⟨s, hs⟩
  by_cases hs0 : s = 0
  · rw [hs0, zero_smul] at hs
    rcases exists_sq_eq (γ₀ e e) with ⟨w, hw⟩
    have hw0 : w ≠ 0 := fun h => hg₀ (by rw [← hw, h, mul_zero])
    let e' : A₀ := w⁻¹ • e
    have he' : e' ≠ 0 := smul_ne_zero (inv_ne_zero hw0) he
    have hspan' : ∀ x : A₀, ∃ c : ℂ, x = c • e' := fun x => by
      rcases hspan x with ⟨c, rfl⟩
      exact ⟨c * w, by simp [e', smul_smul, mul_assoc, mul_inv_cancel₀ hw0]⟩
    have hs' : star e' e' = 0 := by simp [e', hs]
    have hg' : γ₀ e' e' = 1 := by
      simp only [e', map_smul, LinearMap.smul_apply, smul_eq_mul, ← hw]
      field_simp [hw0]
    rcases doubleExt_1d_s_zero hdim₀ data he' hspan' hs' hg' with ⟨m, ⟨em⟩⟩
    exact ⟨m, ⟨e_de.trans em⟩⟩
  · let e' : A₀ := s⁻¹ • e
    have he' : e' ≠ 0 := smul_ne_zero (inv_ne_zero hs0) he
    have hspan' : ∀ x : A₀, ∃ c : ℂ, x = c • e' := fun x => by
      rcases hspan x with ⟨c, rfl⟩
      exact ⟨c * s, by simp [e', smul_smul, mul_assoc, mul_inv_cancel₀ hs0]⟩
    have hs' : star e' e' = e' := by
      simp only [e', map_smul, LinearMap.smul_apply, hs, smul_smul]
      congr 1; field_simp [hs0]
    have hg' : γ₀ e' e' ≠ 0 := by
      simp only [e', map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hs0) (mul_ne_zero (inv_ne_zero hs0) hg₀)
    rcases doubleExt_1d_s_one hdim₀ data he' hspan' hs' hg' with ⟨m, ⟨em⟩⟩
    exact ⟨m, ⟨e_de.trans em⟩⟩

/-! ### 3. Two-Dimensional Linear Algebra and Bilinear-Form Helpers -/

private theorem span2_of_indep {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (hdim : Module.finrank ℂ V = 2) {v₁ v₂ : V}
    (hindep : ∀ a b : ℂ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0) :
    ∀ x : V, ∃ a b : ℂ, x = a • v₁ + b • v₂ := by
  let φ : (Fin 2 → ℂ) →ₗ[ℂ] V :=
    { toFun := fun p => p 0 • v₁ + p 1 • v₂
      map_add' := fun p q => by simp only [Pi.add_apply]; module
      map_smul' := fun c p => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rcases hindep (p 0) (p 1) hp with ⟨h0, h1⟩
    ext i; fin_cases i <;> assumption
  have hfin : Module.finrank ℂ (Fin 2 → ℂ) = Module.finrank ℂ V := by
    rw [Module.finrank_fin_fun, hdim]
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  intro x
  rcases hsurj x with ⟨p, rfl⟩
  exact ⟨p 0, p 1, rfl⟩

private theorem exists_complement_vec_2d
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (hdim : Module.finrank ℂ V = 2) {v : V} (hv : v ≠ 0) :
    ∃ w : V, ∀ a b : ℂ, a • v + b • w = 0 → a = 0 ∧ b = 0 := by
  let b := Module.finBasisOfFinrankEq ℂ V hdim
  let c0 : ℂ := b.repr v 0
  let c1 : ℂ := b.repr v 1
  have hv_eq : v = c0 • b 0 + c1 • b 1 := by
    have h := (b.sum_repr v).symm; rw [Fin.sum_univ_two] at h; exact h
  by_cases h0 : c0 ≠ 0
  · refine ⟨b 1, fun p q h => ?_⟩
    have h' : (p * c0) • b 0 + (p * c1 + q) • b 1 = 0 := by
      calc (p * c0) • b 0 + (p * c1 + q) • b 1 = p • (c0 • b 0 + c1 • b 1) + q • b 1 := by module
        _ = p • v + q • b 1 := by rw [← hv_eq]
        _ = 0 := h
    have hc0 : p * c0 = 0 := by
      have := congrArg (fun x => b.repr x 0) h'; simpa [Finsupp.single_apply] using this
    have hp : p = 0 := (mul_eq_zero.mp hc0).resolve_right h0
    have hc1 : p * c1 + q = 0 := by
      have := congrArg (fun x => b.repr x 1) h'; simpa [Finsupp.single_apply] using this
    exact ⟨hp, by rw [hp, zero_mul, zero_add] at hc1; exact hc1⟩
  · push Not at h0
    have h1 : c1 ≠ 0 := by intro h1; apply hv; rw [hv_eq, h0, h1]; simp
    refine ⟨b 0, fun p q h => ?_⟩
    have h' : q • b 0 + (p * c1) • b 1 = 0 := by
      calc q • b 0 + (p * c1) • b 1 = p • (c0 • b 0 + c1 • b 1) + q • b 0 := by rw [h0]; module
        _ = p • v + q • b 0 := by rw [← hv_eq]
        _ = 0 := h
    have hq : q = 0 := by
      have := congrArg (fun x => b.repr x 0) h'; simpa [Finsupp.single_apply] using this
    have hc1 : p * c1 = 0 := by
      have := congrArg (fun x => b.repr x 1) h'; simpa [Finsupp.single_apply] using this
    exact ⟨(mul_eq_zero.mp hc1).resolve_right h1, hq⟩

private theorem exists_orthonormal_with_first
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (hdim : Module.finrank ℂ V = 2) {f : LinearMap.BilinForm ℂ V}
    (hsymm : f.IsSymm) (hnondeg : f.Nondegenerate) {v₁ : V} (hv₁ : f v₁ v₁ = 1) :
    ∃ v₂ : V, f v₁ v₂ = 0 ∧ f v₂ v₂ = 1 := by
  have hv₁_ne : v₁ ≠ 0 := fun h => by rw [h] at hv₁; simp at hv₁
  rcases exists_complement_vec_2d hdim hv₁_ne with ⟨w, hw⟩
  let y : V := w - f v₁ w • v₁
  have hy_orth : f v₁ y = 0 := by simp [y, hv₁]
  have hy_ne : y ≠ 0 := by
    intro h0
    have hlin : (-f v₁ w) • v₁ + (1 : ℂ) • w = 0 := by
      have : (-f v₁ w) • v₁ + (1 : ℂ) • w = y := by simp only [y]; module
      rw [this, h0]
    exact one_ne_zero (hw _ _ hlin).2
  have hindep : ∀ a b : ℂ, a • v₁ + b • y = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have h1 := congrArg (f v₁) h
    simp only [map_add, map_smul, smul_eq_mul, hv₁, hy_orth, mul_one, mul_zero, add_zero,
      map_zero] at h1
    rw [h1, zero_smul, zero_add] at h
    exact ⟨h1, (smul_eq_zero.mp h).resolve_right hy_ne⟩
  have hspan := span2_of_indep hdim hindep
  have hyy : f y y ≠ 0 := by
    intro h0; apply hy_ne; apply hnondeg.1; intro z
    rcases hspan z with ⟨a, b, rfl⟩
    simp only [map_add, map_smul, smul_eq_mul, h0, mul_zero, add_zero]
    rw [hsymm.eq y v₁, hy_orth, mul_zero]
  rcases exists_sq_eq (f y y) with ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun h => hyy (by rw [← hr, h, mul_zero])
  refine ⟨r⁻¹ • y, by simp [hy_orth], ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hr]
  field_simp [hr0]

private theorem exists_orthonormal_basis_2d
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (hdim : Module.finrank ℂ V = 2) {f : LinearMap.BilinForm ℂ V}
    (hsymm : f.IsSymm) (hnondeg : f.Nondegenerate) :
    ∃ v₁ v₂ : V, f v₁ v₁ = 1 ∧ f v₁ v₂ = 0 ∧ f v₂ v₂ = 1 := by
  have hex : ∃ x : V, f x x ≠ 0 := by
    by_contra h
    push Not at h
    let b := Module.finBasisOfFinrankEq ℂ V hdim
    apply b.ne_zero 0; apply hnondeg.1; intro y
    have hpol := h (b 0 + y)
    simp only [map_add, LinearMap.add_apply, h (b 0), h y, hsymm.eq y (b 0), zero_add, add_zero]
      at hpol
    linear_combination hpol / 2
  rcases hex with ⟨x, hx⟩
  rcases exists_sq_eq (f x x) with ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun h => hx (by rw [← hr, h, mul_zero])
  let v₁ : V := r⁻¹ • x
  have hv₁ : f v₁ v₁ = 1 := by
    simp only [v₁, map_smul, LinearMap.smul_apply, smul_eq_mul, ← hr]
    field_simp [hr0]
  rcases exists_orthonormal_with_first hdim hsymm hnondeg hv₁ with ⟨v₂, h12, h22⟩
  exact ⟨v₁, v₂, hv₁, h12, h22⟩

/-! ### 4. Part B: Non-Isotropic 3D Completeness (`γ u u ≠ 0`) -/

private theorem noniso_two_orth_idemp
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (hdim : Module.finrank ℂ V = 2)
    {star : V →ₗ[ℂ] V →ₗ[ℂ] V} {f : LinearMap.BilinForm ℂ V} {c : ℂ}
    (hV : IsHessianPreLie star f) (hc : c ≠ 0)
    (hcomm : ∀ x y : V, star x y = star y x)
    (hfassoc : ∀ x y z : V, f (star x y) z = f x (star y z))
    {e₁ e₂ : V} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (h11 : star e₁ e₁ = e₁) (h22 : star e₂ e₂ = e₂) (h12 : star e₁ e₂ = 0) :
    ∃ m : Model3D, Nonempty (GenHessianPreLieEquiv
      (nonisotropicMul star f) nonisotropicU (nonisotropicForm f c) m.mul m.u m.gamma) := by
  have hdim3 : Module.finrank ℂ (V × ℂ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]
  have hfsymm := (isHessianPreLie_iff.mp hV).2.1
  have hfnondeg := (isHessianPreLie_iff.mp hV).2.2.1
  have h21 : star e₂ e₁ = 0 := by rw [hcomm, h12]
  have hindep : ∀ a b : ℂ, a • e₁ + b • e₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have h1 := congrArg (star e₁) h
    simp only [map_add, map_smul, h11, h12, smul_zero, add_zero, map_zero] at h1
    have ha : a = 0 := (smul_eq_zero.mp h1).resolve_right he₁
    rw [ha, zero_smul, zero_add] at h
    exact ⟨ha, (smul_eq_zero.mp h).resolve_right he₂⟩
  have hspan := span2_of_indep hdim hindep
  have hf12 : f e₁ e₂ = 0 := by
    calc f e₁ e₂ = f (star e₁ e₁) e₂ := by rw [h11]
    _ = f e₁ (star e₁ e₂) := hfassoc e₁ e₁ e₂
    _ = 0 := by rw [h12, map_zero]
  have hf21 : f e₂ e₁ = 0 := by rw [hfsymm.eq, hf12]
  have hf11 : f e₁ e₁ ≠ 0 := by
    intro h0; apply he₁; apply hfnondeg.1; intro z
    rcases hspan z with ⟨a, b, rfl⟩; simp [h0, hf12]
  have hf22 : f e₂ e₂ ≠ 0 := by
    intro h0; apply he₂; apply hfnondeg.1; intro z
    rcases hspan z with ⟨a, b, rfl⟩; simp [h0, hf21]
  let cu : ℂˣ := Units.mk0 (-(c * f e₁ e₁)) (neg_ne_zero.mpr (mul_ne_zero hc hf11))
  let du : ℂˣ := Units.mk0 (-(c * f e₂ e₂)) (neg_ne_zero.mpr (mul_ne_zero hc hf22))
  let fu : ℂˣ := Units.mk0 c hc
  let b1 : V × ℂ := (e₁, -f e₁ e₁)
  let b2 : V × ℂ := (e₂, -f e₂ e₂)
  let b3 : V × ℂ := (0, 1)
  refine ⟨.splitNonIso cu du fu,
    equiv_to_model_direct hdim3 (.splitNonIso cu du fu) b1 b2 b3
      (fun x y => ?_) (by simp [b1, b2, b3, nonisotropicU_def]) (fun x y => ?_)⟩
  · refine Prod.ext ?_ ?_
    · simp [b1, b2, b3, h11, h12, h21, h22]; module
    · simp [b1, b2, b3, hf12, hf21]; ring
  · simp [b1, b2, b3, cu, du, fu, hf12, hf21]; field_simp [hc]; ring

private theorem noniso_2d_comm
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (hdim : Module.finrank ℂ V = 2)
    {star : V →ₗ[ℂ] V →ₗ[ℂ] V} {f : LinearMap.BilinForm ℂ V} {c : ℂ}
    (hV : IsHessianPreLie star f) (hc : c ≠ 0)
    (hcomm : ∀ x y : V, star x y = star y x) :
    ∃ m : Model3D, Nonempty (GenHessianPreLieEquiv
      (nonisotropicMul star f) nonisotropicU (nonisotropicForm f c) m.mul m.u m.gamma) := by
  have hdim3 : Module.finrank ℂ (V × ℂ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]
  rcases isHessianPreLie_iff.mp hV with ⟨hls, hfsymm, hfnondeg, hfcoc⟩
  rw [isLeftSymmetric_iff] at hls
  have hassoc : ∀ x y z : V, star (star x y) z = star x (star y z) := by
    intro x y z
    have h1 := hls z x y
    rw [hcomm z x] at h1
    have h2 : star z (star x y) = star x (star z y) := by
      have hsub := sub_eq_zero.mpr h1
      apply sub_eq_zero.mp
      have h3 : star z (star x y) - star x (star z y) =
          -(star (star x z) y - star z (star x y) - (star (star x z) y - star x (star z y))) := by
        abel
      rw [h3, hsub, neg_zero]
    rw [hcomm (star x y) z, h2, hcomm z y]
  have hfassoc : ∀ x y z : V, f (star x y) z = f x (star y z) := by
    intro x y z
    have h1 := hfcoc z x y
    rw [hcomm z x] at h1
    have h2 : f z (star x y) = f x (star z y) := by linear_combination -h1
    rw [hfsymm.eq (star x y) z, h2, hcomm z y]
  by_cases hid : ∃ e : V, e ≠ 0 ∧ star e e = e
  · rcases hid with ⟨e, he, hee⟩
    by_cases hunital : ∀ x : V, star e x = x
    · -- Unital 2D commutative associative algebra: ℂ ⊕ ℂ or ℂ[ε]/ε²
      rcases exists_complement_vec_2d hdim he with ⟨v, hv⟩
      have hspan_ev := span2_of_indep hdim hv
      rcases hspan_ev (star v v) with ⟨p, q, hvv⟩
      let w : V := v - (q / 2) • e
      have hw_indep : ∀ a b : ℂ, a • e + b • w = 0 → a = 0 ∧ b = 0 := by
        intro a b h
        have h' : (a - b * (q / 2)) • e + b • v = 0 := by
          have : (a - b * (q / 2)) • e + b • v = a • e + b • w := by simp only [w]; module
          rw [this, h]
        rcases hv _ _ h' with ⟨h1, h2⟩
        exact ⟨by rw [h2, zero_mul, sub_zero] at h1; exact h1, h2⟩
      have hspan_ew := span2_of_indep hdim hw_indep
      have hww : star w w = (p + q * q / 4) • e := by
        simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hunital,
          hcomm v e, hvv]
        module
      by_cases hlam : p + q * q / 4 = 0
      · -- Dual numbers ℂ[ε]/ε² → (4) dualNumII
        rw [hlam, zero_smul] at hww
        have hw_ne : w ≠ 0 := fun h0 =>
          one_ne_zero (hw_indep 0 1 (by rw [h0, zero_smul, smul_zero, add_zero])).2
        have hfww : f w w = 0 := by
          calc f w w = f (star e w) w := by rw [hunital w]
          _ = f e (star w w) := hfassoc e w w
          _ = 0 := by rw [hww, map_zero]
        have hfew : f e w ≠ 0 := by
          intro h0; apply hw_ne; apply hfnondeg.1; intro z
          rcases hspan_ew z with ⟨a, b, rfl⟩; simp [hfsymm.eq w e, h0, hfww]
        let k : ℂ := -(c * f e w)⁻¹
        let fu : ℂˣ := Units.mk0 c hc
        let b1 : V × ℂ := (e, -f e e)
        let b2 : V × ℂ := (k • w, c⁻¹)
        let b3 : V × ℂ := (0, 1)
        refine ⟨.dualNumII (-(c * f e e)) fu,
          equiv_to_model_direct hdim3 (.dualNumII (-(c * f e e)) fu) b1 b2 b3
            (fun x y => ?_) (by simp [b1, b2, b3, nonisotropicU_def]) (fun x y => ?_)⟩
        · refine Prod.ext ?_ ?_
          · simp [b1, b2, b3, hunital, hcomm w e, hww]; module
          · simp [b1, b2, b3, hfsymm.eq w e, hfww, k]; field_simp [hc, hfew]; ring
        · simp [b1, b2, b3, fu, hfsymm.eq w e, hfww, k]; field_simp [hc, hfew]; ring
      · -- Split ℂ ⊕ ℂ via square root of λ = p + q²/4 → (6) splitNonIso
        rcases exists_sq_eq (p + q * q / 4) with ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h => hlam (by rw [← hr, h, mul_zero])
        let e₁ : V := ((1 : ℂ) / 2) • e + (1 / (2 * r)) • w
        let e₂ : V := ((1 : ℂ) / 2) • e - (1 / (2 * r)) • w
        have he₁ : e₁ ≠ 0 := fun h => by have := (hw_indep _ _ h).1; norm_num at this
        have he₂ : e₂ ≠ 0 := fun h => by
          have h' : ((1 : ℂ) / 2) • e + (-(1 / (2 * r))) • w = 0 := by
            have : ((1 : ℂ) / 2) • e + (-(1 / (2 * r))) • w = e₂ := by simp only [e₂]; module
            rw [this, h]
          have := (hw_indep _ _ h').1; norm_num at this
        have h11 : star e₁ e₁ = e₁ := by
          have h1 : (1 : ℂ) / 2 * (1 / 2) + 1 / (2 * r) * (1 / (2 * r) * (r * r)) = 1 / 2 := by
            field_simp [hr0]; ring
          have h2 : (1 : ℂ) / 2 * (1 / (2 * r)) + 1 / (2 * r) * (1 / 2) = 1 / (2 * r) := by
            field_simp [hr0]; ring
          calc
            star e₁ e₁ = ((1 : ℂ) / 2 * (1 / 2) + 1 / (2 * r) * (1 / (2 * r) * (r * r))) • e +
                ((1 : ℂ) / 2 * (1 / (2 * r)) + 1 / (2 * r) * (1 / 2)) • w := by
              simp only [e₁, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hunital,
                hcomm w e, hww, ← hr]
              module
            _ = e₁ := by rw [h1, h2]
        have h22 : star e₂ e₂ = e₂ := by
          have h1 : (1 : ℂ) / 2 * (1 / 2) + 1 / (2 * r) * (1 / (2 * r) * (r * r)) = 1 / 2 := by
            field_simp [hr0]; ring
          have h2 : (1 : ℂ) / 2 * (1 / (2 * r)) + 1 / (2 * r) * (1 / 2) = 1 / (2 * r) := by
            field_simp [hr0]; ring
          calc
            star e₂ e₂ = ((1 : ℂ) / 2 * (1 / 2) + 1 / (2 * r) * (1 / (2 * r) * (r * r))) • e -
                ((1 : ℂ) / 2 * (1 / (2 * r)) + 1 / (2 * r) * (1 / 2)) • w := by
              simp only [e₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hunital,
                hcomm w e, hww, ← hr]
              module
            _ = e₂ := by rw [h1, h2]
        have h12 : star e₁ e₂ = 0 := by
          have h1 : (1 : ℂ) / 2 * (1 / 2) - 1 / (2 * r) * (1 / (2 * r) * (r * r)) = 0 := by
            field_simp [hr0]; ring
          calc
            star e₁ e₂ = ((1 : ℂ) / 2 * (1 / 2) - 1 / (2 * r) * (1 / (2 * r) * (r * r))) • e := by
              simp only [e₁, e₂, map_add, map_sub, map_smul, LinearMap.add_apply,
                LinearMap.smul_apply, hunital, hcomm w e, hww, ← hr]
              module
            _ = 0 := by rw [h1, zero_smul]
        exact noniso_two_orth_idemp hdim hV hc hcomm hfassoc he₁ he₂ h11 h22 h12
    · -- Non-unital with idempotent e: exists y ≠ 0 with e * y = 0
      push Not at hunital
      rcases hunital with ⟨z, hz⟩
      let y : V := z - star e z
      have hy_ne : y ≠ 0 := fun h => hz (sub_eq_zero.mp h).symm
      have hey : star e y = 0 := by simp only [y, map_sub, ← hassoc, hee, sub_self]
      have hindep : ∀ a b : ℂ, a • e + b • y = 0 → a = 0 ∧ b = 0 := by
        intro a b h
        have h1 := congrArg (star e) h
        simp only [map_add, map_smul, hee, hey, smul_zero, add_zero, map_zero] at h1
        have ha : a = 0 := (smul_eq_zero.mp h1).resolve_right he
        rw [ha, zero_smul, zero_add] at h
        exact ⟨ha, (smul_eq_zero.mp h).resolve_right hy_ne⟩
      have hspan := span2_of_indep hdim hindep
      rcases hspan (star y y) with ⟨p, q, hyy⟩
      have hp : p = 0 := by
        have h1 := congrArg (star e) hyy
        rw [← hassoc, hey, map_zero, LinearMap.zero_apply] at h1
        simp only [map_add, map_smul, hee, hey, smul_zero, add_zero] at h1
        exact (smul_eq_zero.mp h1.symm).resolve_right he
      rw [hp, zero_smul, zero_add] at hyy
      by_cases hq : q = 0
      · -- ℂ ⊕ 0 → (7) cPlusA22I or (8) cPlusA22II
        rw [hq, zero_smul] at hyy
        have hfey : f e y = 0 := by
          calc f e y = f (star e e) y := by rw [hee]
          _ = f e (star e y) := hfassoc e e y
          _ = 0 := by rw [hey, map_zero]
        have hfee : f e e ≠ 0 := by
          intro h0; apply he; apply hfnondeg.1; intro w
          rcases hspan w with ⟨a, b, rfl⟩; simp [h0, hfey]
        have hfyy : f y y ≠ 0 := by
          intro h0; apply hy_ne; apply hfnondeg.1; intro w
          rcases hspan w with ⟨a, b, rfl⟩; simp [h0, hfsymm.eq y e, hfey]
        rcases exists_sq_eq (-(f y y)) with ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h => by
          rw [h, mul_zero] at hr; exact hfyy (by linear_combination hr)
        let y' : V := r⁻¹ • y
        have hey' : star e y' = 0 := by simp [y', hey]
        have hy'e : star y' e = 0 := by rw [hcomm, hey']
        have hy'y' : star y' y' = 0 := by simp [y', hyy]
        have hfey' : f e y' = 0 := by simp [y', hfey]
        have hfy'e : f y' e = 0 := by rw [hfsymm.eq, hfey']
        have hfy'y' : f y' y' = -1 := by
          simp only [y', map_smul, LinearMap.smul_apply, smul_eq_mul]
          have hfy : f y y = -(r * r) := by linear_combination hr
          rw [hfy]; field_simp [hr0]
        let b1 : V × ℂ := (e, -f e e)
        let b2 : V × ℂ := (y', 0)
        let b3 : V × ℂ := (0, 1)
        have hmul_c : ∀ x y : Fin 3 → ℂ,
            basisMap3 b1 b2 b3 ![x 0 * y 0, 0, x 1 * y 1] =
              nonisotropicMul star f (basisMap3 b1 b2 b3 x) (basisMap3 b1 b2 b3 y) := by
          intro x y
          refine Prod.ext ?_ ?_
          · simp [b1, b2, b3, hee, hey', hy'e, hy'y']; module
          · simp [b1, b2, b3, hfey', hfy'e, hfy'y']; ring
        by_cases hα : f e e * (1 + f e e * c) = 0
        · have hca : -(c * f e e) = 1 := by
            have h1 : 1 + f e e * c = 0 := (mul_eq_zero.mp hα).resolve_left hfee
            linear_combination -h1
          refine ⟨.cPlusA22II c, equiv_to_model_direct hdim3 (.cPlusA22II c) b1 b2 b3
            (fun x y => by simpa using hmul_c x y)
            (by simp [b1, b2, b3, nonisotropicU_def]) fun x y => ?_⟩
          simp [b1, b2, b3, hfey', hfy'e, hfy'y']
          linear_combination (x 0 * y 0) * hα + (x 0 * y 2 + x 2 * y 0) * hca
        · have h1ca : 1 + f e e * c ≠ 0 := right_ne_zero_of_mul hα
          let αu : ℂˣ := Units.mk0 (f e e * (1 + f e e * c)) hα
          let cu : ℂˣ := Units.mk0 (-(c * f e e)) (neg_ne_zero.mpr (mul_ne_zero hc hfee))
          refine ⟨.cPlusA22I αu cu, equiv_to_model_direct hdim3 (.cPlusA22I αu cu) b1 b2 b3
            (fun x y => by simpa using hmul_c x y)
            (by simp [b1, b2, b3, nonisotropicU_def]) fun x y => ?_⟩
          simp [b1, b2, b3, αu, cu, hfey', hfy'e, hfy'y']
          field_simp [hfee, h1ca]; ring
      · -- q ≠ 0: rescale y to a second orthogonal idempotent → (6) splitNonIso
        let e₂ : V := q⁻¹ • y
        have he₂ : e₂ ≠ 0 := smul_ne_zero (inv_ne_zero hq) hy_ne
        have h22 : star e₂ e₂ = e₂ := by
          simp only [e₂, map_smul, LinearMap.smul_apply, hyy, smul_smul]
          congr 1; field_simp [hq]
        have h12 : star e e₂ = 0 := by simp [e₂, hey]
        exact noniso_two_orth_idemp hdim hV hc hcomm hfassoc he he₂ hee h22 h12
  · -- No nonzero idempotent in (V, star)
    push Not at hid
    by_cases hsq : ∀ x : V, star x x = 0
    · -- Zero product → (2) a34
      have hzero : ∀ x y : V, star x y = 0 := by
        intro x y
        have hpol := hsq (x + y)
        simp only [map_add, LinearMap.add_apply, hsq x, hsq y, hcomm y x, zero_add, add_zero]
          at hpol
        have h2 : (2 : ℂ) • star x y = 0 := by
          have : (2 : ℂ) • star x y = star x y + star x y := by module
          rw [this, hpol]
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      rcases exists_orthonormal_basis_2d hdim hfsymm hfnondeg with ⟨v₁, v₂, h11, h12, h22⟩
      have h21 : f v₂ v₁ = 0 := by rw [hfsymm.eq, h12]
      let b1 : V × ℂ := (Complex.I • v₁, 0)
      let b2 : V × ℂ := (Complex.I • v₂, 0)
      let b3 : V × ℂ := (0, 1)
      let κu : ℂˣ := Units.mk0 c hc
      refine ⟨.a34 κu, equiv_to_model_direct hdim3 (.a34 κu) b1 b2 b3
        (fun x y => ?_) (by simp [b1, b2, b3, nonisotropicU_def]) (fun x y => ?_)⟩
      · refine Prod.ext ?_ ?_
        · simp [b1, b2, b3, hzero]
        · simp [b1, b2, b3, h11, h12, h21, h22]
          linear_combination (x 0 * y 0 + x 1 * y 1) * Complex.I_sq
      · simp [b1, b2, b3, κu, h11, h12, h21, h22]
        linear_combination (x 0 * y 0 + x 1 * y 1) * Complex.I_sq
    · -- Nonzero nilpotent commutative algebra (x² ≠ 0, x³ = 0) → (1) a33
      push Not at hsq
      rcases hsq with ⟨x, hxx⟩
      let y : V := star x x
      have hx_ne : x ≠ 0 := fun h => hxx (by simp [h])
      have hindep : ∀ a b : ℂ, a • x + b • y = 0 → a = 0 ∧ b = 0 := by
        intro a b h
        by_cases hb : b = 0
        · rw [hb, zero_smul, add_zero] at h
          exact ⟨(smul_eq_zero.mp h).resolve_right hx_ne, hb⟩
        · exfalso
          have hy_eq : star x x = (-a / b) • x := by
            have h1 : b • y = (-a) • x := by
              apply sub_eq_zero.mp
              have : b • y - (-a) • x = a • x + b • y := by module
              rw [this, h]
            have h2 := congrArg (fun v => b⁻¹ • v) h1
            simp only [smul_smul, inv_mul_cancel₀ hb, one_smul] at h2
            simpa [y, div_eq_inv_mul] using h2
          have hk : -a / b ≠ 0 := fun h0 => hxx (by rw [hy_eq, h0, zero_smul])
          let e := (-a / b)⁻¹ • x
          have he : e ≠ 0 := smul_ne_zero (inv_ne_zero hk) hx_ne
          have hee : star e e = e := by
            simp only [e, map_smul, LinearMap.smul_apply, hy_eq, smul_smul]
            congr 1; field_simp [hk]
          exact hid e he hee
      have hspan := span2_of_indep hdim hindep
      rcases hspan (star x y) with ⟨p, q, hxy⟩
      have hpq : p = 0 ∧ q = 0 := by
        by_contra hne
        rcases exists_sq_eq (q * q + 4 * p) with ⟨δ, hδ⟩
        have hlam_ex : ∃ lam : ℂ, lam ≠ 0 ∧ lam * lam = q * lam + p := by
          by_cases h1 : (q + δ) / 2 ≠ 0
          · exact ⟨(q + δ) / 2, h1, by linear_combination hδ / 4⟩
          · push Not at h1
            have h2 : (q - δ) / 2 ≠ 0 := by
              intro h2
              apply hne
              have hq0 : q = 0 := by linear_combination h1 + h2
              have hδ0 : δ = 0 := by linear_combination h1 - h2
              rw [hq0, hδ0] at hδ
              exact ⟨by linear_combination -hδ / 4, hq0⟩
            exact ⟨(q - δ) / 2, h2, by linear_combination hδ / 4⟩
        rcases hlam_ex with ⟨lam, hlam0, hlam_eq⟩
        by_cases h2lam : 2 * lam - q = 0
        · have hq_eq : q = 2 * lam := by linear_combination -h2lam
          have hp_eq : p = -(lam * lam) := by linear_combination -hlam_eq - lam * hq_eq
          let e : V := (2 / lam) • x + (-(1 / (lam * lam))) • y
          have he : e ≠ 0 := fun h => (div_ne_zero two_ne_zero hlam0) (hindep _ _ h).1
          have hex : star e x = x := by
            have h1 : -(1 / (lam * lam)) * -(lam * lam) = 1 := by field_simp [hlam0]
            have h2 : 2 / lam + -(1 / (lam * lam)) * (2 * lam) = 0 := by field_simp [hlam0]; ring
            calc
              star e x = (-(1 / (lam * lam)) * -(lam * lam)) • x +
                  (2 / lam + -(1 / (lam * lam)) * (2 * lam)) • y := by
                simp only [e, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
                  hcomm y x, hxy, hp_eq, hq_eq]
                module
              _ = x := by rw [h1, h2, one_smul, zero_smul, add_zero]
          have hey : star e y = y := by
            calc
              star e y = star (star e x) x := (hassoc e x x).symm
              _ = y := by rw [hex]
          have hee : star e e = e := by
            calc
              star e e = (2 / lam) • star e x + (-(1 / (lam * lam))) • star e y := by
                simp only [e, map_add, map_smul]
              _ = e := by rw [hex, hey]
          exact hid e he hee
        · let k : ℂ := lam * (2 * lam - q)
          have hk0 : k ≠ 0 := mul_ne_zero hlam0 h2lam
          let z : V := y - (q - lam) • x
          have hxz : star x z = lam • z := by
            have h1 : p = -(lam * (q - lam)) := by linear_combination -hlam_eq
            calc
              star x z = (-(lam * (q - lam))) • x + lam • y := by
                simp only [z, map_sub, map_smul, hxy, h1]; module
              _ = lam • z := by simp only [z]; module
          have hyz : star y z = (lam * lam) • z := by
            simp only [y, hassoc, hxz, map_smul, smul_smul]
          have hzz : star z z = k • z := by
            calc
              star z z = star (y - (q - lam) • x) z := rfl
              _ = star y z - (q - lam) • star x z := by
                simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
              _ = k • z := by rw [hyz, hxz]; simp only [k]; module
          let e : V := k⁻¹ • z
          have he : e ≠ 0 := fun h => by
            have hz0 : z = 0 := (smul_eq_zero.mp h).resolve_left (inv_ne_zero hk0)
            have hlin : (-(q - lam)) • x + (1 : ℂ) • y = 0 := by
              have : (-(q - lam)) • x + (1 : ℂ) • y = z := by simp only [z]; module
              rw [this, hz0]
            exact one_ne_zero (hindep _ _ hlin).2
          have hee : star e e = e := by
            simp only [e, map_smul, LinearMap.smul_apply, hzz, smul_smul]
            congr 1; field_simp [hk0]
          exact hid e he hee
      rw [hpq.1, hpq.2, zero_smul, zero_smul, add_zero] at hxy
      have hyx : star y x = 0 := by rw [hcomm, hxy]
      have hyy : star y y = 0 := by simp only [y, hassoc, hxy, map_zero]
      have hfyy : f y y = 0 := by simp only [y, hfassoc, hxy, map_zero]
      have hfxy : f x y ≠ 0 := by
        intro h0; apply hxx; apply hfnondeg.1; intro w
        rcases hspan w with ⟨a, b, rfl⟩
        change f y (a • x + b • y) = 0
        simp [hfsymm.eq y x, h0, hfyy]
      let x₁ : V := x - (f x x / (2 * f x y)) • y
      have hx₁x₁ : star x₁ x₁ = y := by simp [x₁, hxy, hyx, hyy, y]
      have hfx₁x₁ : f x₁ x₁ = 0 := by
        simp only [x₁, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hfsymm.eq y x, hfyy]
        field_simp [hfxy]; ring
      have hfx₁y : f x₁ y = f x y := by simp [x₁, hfyy]
      rcases exists_cube_eq (-(f x y)⁻¹) with ⟨t, ht⟩
      let x₂ : V := t • x₁
      let y₂ : V := (t * t) • y
      have hx₂x₂ : star x₂ x₂ = y₂ := by simp [x₂, y₂, hx₁x₁, smul_smul]
      have hx₂y₂ : star x₂ y₂ = 0 := by simp [x₂, y₂, x₁, hxy, hyy]
      have hy₂x₂ : star y₂ x₂ = 0 := by rw [hcomm, hx₂y₂]
      have hy₂y₂ : star y₂ y₂ = 0 := by simp [y₂, hyy]
      have hfx₂x₂ : f x₂ x₂ = 0 := by simp [x₂, hfx₁x₁]
      have hfx₂y₂ : f x₂ y₂ = -1 := by
        simp only [x₂, y₂, map_smul, LinearMap.smul_apply, smul_eq_mul, hfx₁y]
        calc t * t * (t * f x y) = (t * t * t) * f x y := by ring
          _ = -(f x y)⁻¹ * f x y := by rw [ht]
          _ = -1 := by field_simp [hfxy]
      have hfy₂x₂ : f y₂ x₂ = -1 := by rw [hfsymm.eq, hfx₂y₂]
      have hfy₂y₂ : f y₂ y₂ = 0 := by simp [y₂, hfyy]
      let b1 : V × ℂ := (x₂, 0)
      let b2 : V × ℂ := (y₂, 0)
      let b3 : V × ℂ := (0, 1)
      let κu : ℂˣ := Units.mk0 c hc
      refine ⟨.a33 κu, equiv_to_model_direct hdim3 (.a33 κu) b1 b2 b3
        (fun x y => ?_) (by simp [b1, b2, b3, nonisotropicU_def]) (fun x y => ?_)⟩
      · refine Prod.ext ?_ ?_
        · simp [b1, b2, b3, hx₂x₂, hx₂y₂, hy₂x₂, hy₂y₂]; module
        · simp [b1, b2, b3, hfx₂x₂, hfx₂y₂, hfy₂x₂, hfy₂y₂]; ring
      · simp [b1, b2, b3, κu, hfx₂x₂, hfx₂y₂, hfy₂x₂, hfy₂y₂]; ring

private theorem noniso_2d_noncomm_noniso_w
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (hdim : Module.finrank ℂ V = 2)
    {star : V →ₗ[ℂ] V →ₗ[ℂ] V} {f : LinearMap.BilinForm ℂ V} {c : ℂ}
    (hV : IsHessianPreLie star f) (hc : c ≠ 0)
    {e₁ e₂ : V} (h11 : f e₁ e₁ = 1) (h12 : f e₁ e₂ = 0) (h22 : f e₂ e₂ = 1)
    {k : ℂ} (hk : k ≠ 0) (hbr : star e₁ e₂ - star e₂ e₁ = k • e₁) :
    ∃ m : Model3D, Nonempty (GenHessianPreLieEquiv
      (nonisotropicMul star f) nonisotropicU (nonisotropicForm f c) m.mul m.u m.gamma) := by
  have hdim3 : Module.finrank ℂ (V × ℂ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]
  rcases isHessianPreLie_iff.mp hV with ⟨hls, hfsymm, _, hfcoc⟩
  rw [isLeftSymmetric_iff] at hls
  have h21 : f e₂ e₁ = 0 := by rw [hfsymm.eq, h12]
  have hindep : ∀ a b : ℂ, a • e₁ + b • e₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have h1 := congrArg (f e₁) h
    have h2 := congrArg (f e₂) h
    simp only [map_add, map_smul, smul_eq_mul, h11, h12, h21, h22, mul_one, mul_zero,
      add_zero, zero_add, map_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hspan := span2_of_indep hdim hindep
  rcases hspan (star e₁ e₁) with ⟨a₁, a₂, he11⟩
  rcases hspan (star e₁ e₂) with ⟨b₁, b₂, he12⟩
  rcases hspan (star e₂ e₁) with ⟨c₁, c₂, he21⟩
  rcases hspan (star e₂ e₂) with ⟨d₁, d₂, he22⟩
  have hbr_eq : (b₁ - c₁ - k) • e₁ + (b₂ - c₂) • e₂ = 0 := by
    have h1 : star e₁ e₂ - star e₂ e₁ - k • e₁ = 0 := sub_eq_zero.mpr hbr
    rw [he12, he21] at h1; rw [← h1]; module
  rcases hindep _ _ hbr_eq with ⟨hbc1, hbc2⟩
  have hb₁ : b₁ = c₁ + k := by linear_combination hbc1
  have hb₂ : b₂ = c₂ := sub_eq_zero.mp hbc2
  have hH1 : a₂ = c₁ - k := by
    have h := hfcoc e₁ e₂ e₁
    rw [he11, he12, he21] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h11, h12, h21, h22, mul_one, mul_zero, add_zero, zero_add] at h
    linear_combination h - hb₁
  have hH2 : d₁ = c₂ := by
    have h := hfcoc e₁ e₂ e₂
    rw [he12, he21, he22] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h11, h12, h21, h22, mul_one, mul_zero, add_zero, zero_add] at h
    linear_combination -h + 2 * hb₂
  have hL1 : (k * a₁ - c₁ * a₁ - c₂ * b₁ + a₁ * c₁ + a₂ * d₁) • e₁ +
      (k * a₂ - c₁ * a₂ - c₂ * b₂ + a₁ * c₂ + a₂ * d₂) • e₂ = 0 := by
    have h := sub_eq_zero.mpr (hls e₁ e₂ e₁)
    have h' : star (star e₁ e₂ - star e₂ e₁) e₁ -
        star e₁ (star e₂ e₁) + star e₂ (star e₁ e₁) = 0 := by
      simp only [map_sub, LinearMap.sub_apply]; rw [← h]; abel
    rw [hbr, map_smul, LinearMap.smul_apply, he21, he11] at h'
    simp only [map_add, map_smul, he11, he12, he21, he22] at h'
    rw [← h']; module
  have hL2 : (k * b₁ - d₁ * a₁ - d₂ * b₁ + b₁ * c₁ + b₂ * d₁) • e₁ +
      (k * b₂ - d₁ * a₂ - d₂ * b₂ + b₁ * c₂ + b₂ * d₂) • e₂ = 0 := by
    have h := sub_eq_zero.mpr (hls e₁ e₂ e₂)
    have h' : star (star e₁ e₂ - star e₂ e₁) e₂ -
        star e₁ (star e₂ e₂) + star e₂ (star e₁ e₂) = 0 := by
      simp only [map_sub, LinearMap.sub_apply]; rw [← h]; abel
    rw [hbr, map_smul, LinearMap.smul_apply, he22, he12] at h'
    simp only [map_add, map_smul, he11, he12, he21, he22] at h'
    rw [← h']; module
  rcases hindep _ _ hL1 with ⟨hL11, hL12⟩
  rcases hindep _ _ hL2 with ⟨hL21, hL22⟩
  have ha₁ : a₁ = 2 * c₂ := by
    have h : k * (a₁ - 2 * c₂) = 0 := by
      rw [hb₁, hH1, hH2] at hL11; linear_combination hL11
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk)
  have hc₂ : c₂ = 0 := by
    have h : 3 * k * c₂ = 0 := by
      rw [hb₁, hb₂, hH1, hH2] at hL22; linear_combination hL22
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hk)
  rw [hc₂] at ha₁ hb₂ hH2
  simp only [mul_zero] at ha₁
  have hEq2 : (d₂ - c₁ + k) * (c₁ - k) = 0 := by
    rw [ha₁, hb₂, hH1, hc₂] at hL12; linear_combination hL12
  have hEq3 : (c₁ + k - d₂) * (c₁ + k) = 0 := by
    rw [ha₁, hb₁, hb₂, hH2] at hL21; linear_combination hL21
  rcases mul_eq_zero.mp hEq2 with hd2_1 | hc1_k
  · -- c₁ = -k, d₂ = -2k, b₁ = 0, a₂ = -2k → (10) n20
    have hc₁ : c₁ = -k := by
      have h : 2 * k * (c₁ + k) = 0 := by linear_combination hEq3 + (c₁ + k) * hd2_1
      have h2 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hk)
      linear_combination h2
    have hd₂ : d₂ = -2 * k := by linear_combination hd2_1 + hc₁
    have hb1_0 : b₁ = 0 := by linear_combination hb₁ + hc₁
    have ha2_eq : a₂ = -2 * k := by linear_combination hH1 + hc₁
    rw [ha₁, ha2_eq, zero_smul, zero_add] at he11
    rw [hb1_0, hb₂, zero_smul, zero_smul, add_zero] at he12
    rw [hc₁, hc₂, zero_smul, add_zero] at he21
    rw [hH2, hd₂, zero_smul, zero_add] at he22
    rcases exists_sq_eq (2 : ℂ) with ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h => by rw [h, mul_zero] at hr; exact two_ne_zero hr.symm
    let t : ℂ := (r * k)⁻¹
    have ht2 : t * t = (2 * k * k)⁻¹ := by
      simp only [t]; rw [← hr]; field_simp [hr0, hk]
    have htsq : 2 * k ^ 2 * t ^ 2 = 1 := by
      have : t ^ 2 = (2 * k * k)⁻¹ := by simpa [sq] using ht2
      rw [this]; field_simp [hk]
    let αu : ℂˣ := Units.mk0 (4 * k ^ 4 / c)
      (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hk)) hc)
    let du : ℂˣ := Units.mk0 (2 * k * k)⁻¹
      (inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hk) hk))
    let b1 : V × ℂ := (0, -(2 * k * k) / c)
    let b2 : V × ℂ := (t • e₁, 0)
    let b3 : V × ℂ := ((-k⁻¹) • e₂, -(2 * k * k)⁻¹)
    refine ⟨.n20 αu du, equiv_to_model_direct hdim3 (.n20 αu du) b1 b2 b3
      (fun x y => ?_) ?_ (fun x y => ?_)⟩
    · refine Prod.ext ?_ ?_
      · simp only [basisMap3_apply, b1, b2, b3, nonisotropicMul_apply, Prod.fst_add, Prod.smul_fst,
          map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
          LinearMap.zero_apply, he11, he12, he21, he22, Model3D.mul_n20_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        have h1 : x 2 * (y 1 * t) = (x 2 * -k⁻¹) * (y 1 * t * -k) := by field_simp [hk]
        have h2 : (x 1 * y 1 + 2 * x 2 * y 2) * -k⁻¹ =
            (x 1 * t) * (y 1 * t * (-2 * k)) + (x 2 * -k⁻¹) * (y 2 * -k⁻¹ * (-2 * k)) := by
          have : (x 1 * t) * (y 1 * t * (-2 * k)) = (x 1 * y 1) * (t * t) * (-2 * k) := by ring
          rw [this, ht2]; field_simp [hk]; ring
        calc
          (0 : ℂ) • (0 : V) + (x 2 * y 1) • (t • e₁) +
              (x 1 * y 1 + 2 * x 2 * y 2) • ((-k⁻¹) • e₂)
            = (x 2 * (y 1 * t)) • e₁ + ((x 1 * y 1 + 2 * x 2 * y 2) * -k⁻¹) • e₂ := by module
          _ = ((x 2 * -k⁻¹) * (y 1 * t * -k)) • e₁ +
                ((x 1 * t) * (y 1 * t * (-2 * k)) +
                  (x 2 * -k⁻¹) * (y 2 * -k⁻¹ * (-2 * k))) • e₂ := by rw [h1, h2]
          _ = _ := by module
      · simp [b1, b2, b3, h11, h12, h21, h22]; field_simp [hk]
        linear_combination (x 1 * y 1) * htsq
    · refine Prod.ext ?_ ?_
      · simp [b1, b2, b3, nonisotropicU_def]
      · simp [b1, b2, b3, αu, du, nonisotropicU_def]; field_simp [hk, hc]; ring
    · simp [b1, b2, b3, αu, du, h11, h12, h21, h22]; field_simp [hk, hc]
      linear_combination (8 * k ^ 2 * c * x 1 * y 1) * htsq
  · -- c₁ = k, d₂ = 2k, b₁ = 2k, a₂ = 0 → (12) n44NonIso
    have hc₁ : c₁ = k := sub_eq_zero.mp hc1_k
    have hd₂ : d₂ = 2 * k := by
      have h : (2 * k - d₂) * (2 * k) = 0 := by rw [hc₁] at hEq3; linear_combination hEq3
      have h2 := (mul_eq_zero.mp h).resolve_right (mul_ne_zero two_ne_zero hk)
      linear_combination -h2
    have hb1_eq : b₁ = 2 * k := by linear_combination hb₁ + hc₁
    have ha2_0 : a₂ = 0 := by linear_combination hH1 + hc₁
    rw [ha₁, ha2_0, zero_smul, zero_smul, add_zero] at he11
    rw [hb1_eq, hb₂, zero_smul, add_zero] at he12
    rw [hc₁, hc₂, zero_smul, add_zero] at he21
    rw [hH2, hd₂, zero_smul, zero_add] at he22
    let αu : ℂˣ := Units.mk0 c hc
    let βu : ℂˣ := Units.mk0 (-(c / (2 * k * k)))
      (neg_ne_zero.mpr (div_ne_zero hc (mul_ne_zero (mul_ne_zero two_ne_zero hk) hk)))
    let b1 : V × ℂ := (0, -1)
    let b2 : V × ℂ := (e₁, 0)
    let b3 : V × ℂ := ((-k⁻¹) • e₂, (2 * k * k)⁻¹)
    refine ⟨.n44NonIso αu βu, equiv_to_model_direct hdim3 (.n44NonIso αu βu) b1 b2 b3
      (fun x y => ?_) (by refine Prod.ext ?_ ?_ <;> simp [b1, b2, b3, nonisotropicU_def])
      (fun x y => ?_)⟩
    · refine Prod.ext ?_ ?_
      · simp only [basisMap3_apply, b1, b2, b3, nonisotropicMul_apply, Prod.fst_add, Prod.smul_fst,
          map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
          LinearMap.zero_apply, he11, he12, he21, he22, Model3D.mul_n44NonIso_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        have h1 : -2 * x 1 * y 2 - x 2 * y 1 =
            x 1 * (y 2 * -k⁻¹ * (2 * k)) + (x 2 * -k⁻¹) * (y 1 * k) := by field_simp [hk]; ring
        have h2 : -2 * x 2 * y 2 * -k⁻¹ = (x 2 * -k⁻¹) * (y 2 * -k⁻¹ * (2 * k)) := by
          field_simp [hk]
        calc
          (x 1 * y 1) • (0 : V) + (-2 * x 1 * y 2 - x 2 * y 1) • e₁ +
              (-2 * x 2 * y 2) • ((-k⁻¹) • e₂)
            = (-2 * x 1 * y 2 - x 2 * y 1) • e₁ + (-2 * x 2 * y 2 * -k⁻¹) • e₂ := by module
          _ = (x 1 * (y 2 * -k⁻¹ * (2 * k)) + (x 2 * -k⁻¹) * (y 1 * k)) • e₁ +
                ((x 2 * -k⁻¹) * (y 2 * -k⁻¹ * (2 * k))) • e₂ := by rw [h1, h2]
          _ = _ := by module
      · simp [b1, b2, b3, h11, h12, h21, h22]; field_simp [hk]; ring
    · simp [b1, b2, b3, αu, βu, h11, h12, h21, h22]; field_simp [hk, hc]; ring

private theorem noniso_2d_noncomm_iso_w
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (hdim : Module.finrank ℂ V = 2)
    {star : V →ₗ[ℂ] V →ₗ[ℂ] V} {f : LinearMap.BilinForm ℂ V} {c : ℂ}
    (hV : IsHessianPreLie star f) (hc : c ≠ 0)
    {w₁ w₂ : V} (h11 : f w₁ w₁ = 0) (h12 : f w₁ w₂ = 1) (h22 : f w₂ w₂ = 0)
    {k : ℂ} (hk : k ≠ 0) (hbr : star w₁ w₂ - star w₂ w₁ = k • w₁) :
    ∃ m : Model3D, Nonempty (GenHessianPreLieEquiv
      (nonisotropicMul star f) nonisotropicU (nonisotropicForm f c) m.mul m.u m.gamma) := by
  have hdim3 : Module.finrank ℂ (V × ℂ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]
  rcases isHessianPreLie_iff.mp hV with ⟨hls, hfsymm, _, hfcoc⟩
  rw [isLeftSymmetric_iff] at hls
  have h21 : f w₂ w₁ = 1 := by rw [hfsymm.eq, h12]
  have hindep : ∀ a b : ℂ, a • w₁ + b • w₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have h1 := congrArg (f w₁) h
    have h2 := congrArg (f w₂) h
    simp only [map_add, map_smul, smul_eq_mul, h11, h12, h21, h22, mul_one, mul_zero,
      add_zero, zero_add, map_zero] at h1 h2
    exact ⟨h2, h1⟩
  have hspan := span2_of_indep hdim hindep
  rcases hspan (star w₁ w₁) with ⟨a₁, a₂, hw11⟩
  rcases hspan (star w₁ w₂) with ⟨b₁, b₂, hw12⟩
  rcases hspan (star w₂ w₁) with ⟨c₁, c₂, hw21⟩
  rcases hspan (star w₂ w₂) with ⟨d₁, d₂, hw22⟩
  have hbr_eq : (b₁ - c₁ - k) • w₁ + (b₂ - c₂) • w₂ = 0 := by
    have h1 : star w₁ w₂ - star w₂ w₁ - k • w₁ = 0 := sub_eq_zero.mpr hbr
    rw [hw12, hw21] at h1; rw [← h1]; module
  rcases hindep _ _ hbr_eq with ⟨hbc1, hbc2⟩
  have hb₁ : b₁ = c₁ + k := by linear_combination hbc1
  have hb₂ : b₂ = c₂ := sub_eq_zero.mp hbc2
  have hH1 : a₁ = c₂ := by
    have h := hfcoc w₁ w₂ w₁
    rw [hw11, hw12, hw21] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h11, h12, h21, h22, mul_one, mul_zero, add_zero, zero_add] at h
    linear_combination h - hb₂
  have hH2 : d₂ = c₁ + 2 * k := by
    have h := hfcoc w₁ w₂ w₂
    rw [hw12, hw21, hw22] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h11, h12, h21, h22, mul_one, mul_zero, add_zero, zero_add] at h
    linear_combination -h + 2 * hb₁
  have hL1 : (k * a₁ - c₁ * a₁ - c₂ * b₁ + a₁ * c₁ + a₂ * d₁) • w₁ +
      (k * a₂ - c₁ * a₂ - c₂ * b₂ + a₁ * c₂ + a₂ * d₂) • w₂ = 0 := by
    have h := sub_eq_zero.mpr (hls w₁ w₂ w₁)
    have h' : star (star w₁ w₂ - star w₂ w₁) w₁ -
        star w₁ (star w₂ w₁) + star w₂ (star w₁ w₁) = 0 := by
      simp only [map_sub, LinearMap.sub_apply]; rw [← h]; abel
    rw [hbr, map_smul, LinearMap.smul_apply, hw21, hw11] at h'
    simp only [map_add, map_smul, hw11, hw12, hw21, hw22] at h'
    rw [← h']; module
  have hL2 : (k * b₁ - d₁ * a₁ - d₂ * b₁ + b₁ * c₁ + b₂ * d₁) • w₁ +
      (k * b₂ - d₁ * a₂ - d₂ * b₂ + b₁ * c₂ + b₂ * d₂) • w₂ = 0 := by
    have h := sub_eq_zero.mpr (hls w₁ w₂ w₂)
    have h' : star (star w₁ w₂ - star w₂ w₁) w₂ -
        star w₁ (star w₂ w₂) + star w₂ (star w₁ w₂) = 0 := by
      simp only [map_sub, LinearMap.sub_apply]; rw [← h]; abel
    rw [hbr, map_smul, LinearMap.smul_apply, hw22, hw12] at h'
    simp only [map_add, map_smul, hw11, hw12, hw21, hw22] at h'
    rw [← h']; module
  rcases hindep _ _ hL1 with ⟨hL11, hL12⟩
  rcases hindep _ _ hL2 with ⟨hL21, hL22⟩
  have ha₂ : a₂ = 0 := by
    have h : 3 * k * a₂ = 0 := by
      rw [hH1, hb₂, hH2] at hL12; linear_combination hL12
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hk)
  have hc₂ : c₂ = 0 := by
    have h1 : -(c₁ * c₂) = 0 := by
      rw [ha₂, hH1, hb₁] at hL11; linear_combination hL11
    have h2 : (c₁ + 2 * k) * c₂ = 0 := by
      rw [ha₂, hb₁, hb₂] at hL22; linear_combination hL22
    have h3 : 2 * k * c₂ = 0 := by linear_combination h2 + h1
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero hk)
  have hb1_0 : b₁ = 0 := by
    have h : -(k * b₁) = 0 := by
      rw [hH1, hb₂, hc₂, hH2] at hL21
      linear_combination hL21
    exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left hk
  have hc₁ : c₁ = -k := by linear_combination -hb₁ + hb1_0
  have hd₂ : d₂ = k := by linear_combination hH2 + hc₁
  rw [hH1, hc₂, ha₂, zero_smul, zero_smul, add_zero] at hw11
  rw [hb1_0, hb₂, hc₂, zero_smul, zero_smul, add_zero] at hw12
  rw [hc₁, hc₂, zero_smul, add_zero] at hw21
  rw [hd₂] at hw22
  let t : ℂ := -(d₁ / (2 * k * k))
  let v₃ : V := (-k⁻¹) • w₂ + t • w₁
  let s₃ : ℂ := d₁ / (k * k * k)
  let αu : ℂˣ := Units.mk0 c hc
  let β : ℂ := -(c * s₃)
  let b1 : V × ℂ := (0, -1)
  let b2 : V × ℂ := ((-k) • w₁, 0)
  let b3 : V × ℂ := (v₃, s₃)
  refine ⟨.n21 αu β, equiv_to_model_direct hdim3 (.n21 αu β) b1 b2 b3
    (fun x y => ?_) (by refine Prod.ext ?_ ?_ <;> simp [b1, b2, b3, nonisotropicU_def])
    (fun x y => ?_)⟩
  · refine Prod.ext ?_ ?_
    · simp only [basisMap3_apply, b1, b2, b3, v₃, nonisotropicMul_apply, Prod.fst_add,
        Prod.smul_fst, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
        LinearMap.zero_apply, hw11, hw12, hw21, hw22, Model3D.mul_n21_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h1 : x 2 * y 1 * -k + -(x 2 * y 2) * t =
          (x 2 * -k⁻¹) * (y 1 * -k * -k) + (x 2 * -k⁻¹) * (y 2 * t * -k) +
            (x 2 * -k⁻¹) * (y 2 * -k⁻¹ * d₁) := by
        simp only [t]; field_simp [hk]; ring
      have h2 : -(x 2 * y 2) * -k⁻¹ = (x 2 * -k⁻¹) * (y 2 * -k⁻¹ * k) := by field_simp [hk]
      calc
        (x 1 * y 2 + x 2 * y 1) • (0 : V) + (x 2 * y 1) • ((-k) • w₁) +
            (-(x 2 * y 2)) • ((-k⁻¹) • w₂ + t • w₁)
          = (x 2 * y 1 * -k + -(x 2 * y 2) * t) • w₁ + (-(x 2 * y 2) * -k⁻¹) • w₂ := by module
        _ = ((x 2 * -k⁻¹) * (y 1 * -k * -k) + (x 2 * -k⁻¹) * (y 2 * t * -k) +
              (x 2 * -k⁻¹) * (y 2 * -k⁻¹ * d₁)) • w₁ +
              ((x 2 * -k⁻¹) * (y 2 * -k⁻¹ * k)) • w₂ := by rw [h1, h2]
        _ = _ := by module
    · simp [b1, b2, b3, v₃, h11, h12, h21, h22, t, s₃]; field_simp [hk]; ring
  · simp [b1, b2, b3, v₃, αu, β, h11, h12, h21, h22, t, s₃]; field_simp [hk, hc]; ring

private theorem noniso_2d_noncomm
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (hdim : Module.finrank ℂ V = 2)
    {star : V →ₗ[ℂ] V →ₗ[ℂ] V} {f : LinearMap.BilinForm ℂ V} {c : ℂ}
    (hV : IsHessianPreLie star f) (hc : c ≠ 0)
    (hnc : ¬ ∀ x y : V, star x y = star y x) :
    ∃ m : Model3D, Nonempty (GenHessianPreLieEquiv
      (nonisotropicMul star f) nonisotropicU (nonisotropicForm f c) m.mul m.u m.gamma) := by
  rcases isHessianPreLie_iff.mp hV with ⟨_, hfsymm, hfnondeg, _⟩
  rcases exists_orthonormal_basis_2d hdim hfsymm hfnondeg with ⟨v₁, v₂, hv11, hv12, hv22⟩
  have hv21 : f v₂ v₁ = 0 := by rw [hfsymm.eq, hv12]
  have hindep_v : ∀ a b : ℂ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have h1 := congrArg (f v₁) h
    have h2 := congrArg (f v₂) h
    simp only [map_add, map_smul, smul_eq_mul, hv11, hv12, hv21, hv22, mul_one, mul_zero,
      add_zero, zero_add, map_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hspan_v := span2_of_indep hdim hindep_v
  let w : V := star v₁ v₂ - star v₂ v₁
  have hbr_any : ∀ x y : V, ∃ t : ℂ, star x y - star y x = t • w := by
    intro x y
    rcases hspan_v x with ⟨x₁, x₂, rfl⟩
    rcases hspan_v y with ⟨y₁, y₂, rfl⟩
    refine ⟨x₁ * y₂ - x₂ * y₁, ?_⟩
    simp only [w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    module
  have hw_ne : w ≠ 0 := by
    intro h0; apply hnc; intro x y
    rcases hbr_any x y with ⟨t, ht⟩
    rw [h0, smul_zero] at ht; exact sub_eq_zero.mp ht
  by_cases hww : f w w = 0
  · rcases exists_isotropic_dual hfsymm hfnondeg two_ne_zero hw_ne hww with ⟨w₂, hw12, hw22⟩
    have hw21 : f w₂ w = 1 := by rw [hfsymm.eq, hw12]
    have hindep_w : ∀ a b : ℂ, a • w + b • w₂ = 0 → a = 0 ∧ b = 0 := by
      intro a b h
      have h1 := congrArg (f w) h
      have h2 := congrArg (f w₂) h
      simp only [map_add, map_smul, smul_eq_mul, hww, hw12, hw21, hw22, mul_one, mul_zero,
        add_zero, zero_add, map_zero] at h1 h2
      exact ⟨h2, h1⟩
    have hspan_w := span2_of_indep hdim hindep_w
    rcases hbr_any w w₂ with ⟨k, hk_eq⟩
    have hk : k ≠ 0 := by
      intro hk0; rw [hk0, zero_smul] at hk_eq
      apply hnc; intro x y
      rcases hspan_w x with ⟨x₁, x₂, rfl⟩
      rcases hspan_w y with ⟨y₁, y₂, rfl⟩
      have hcomm_w : star w w₂ = star w₂ w := sub_eq_zero.mp hk_eq
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hcomm_w]
      module
    exact noniso_2d_noncomm_iso_w hdim hV hc hww hw12 hw22 hk hk_eq
  · rcases exists_sq_eq (f w w) with ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h => hww (by rw [← hr, h, mul_zero])
    let e₁ : V := r⁻¹ • w
    have he11 : f e₁ e₁ = 1 := by
      simp only [e₁, map_smul, LinearMap.smul_apply, smul_eq_mul, ← hr]
      field_simp [hr0]
    rcases exists_orthonormal_with_first hdim hfsymm hfnondeg he11 with ⟨e₂, he12, he22⟩
    have he21 : f e₂ e₁ = 0 := by rw [hfsymm.eq, he12]
    have hindep_e : ∀ a b : ℂ, a • e₁ + b • e₂ = 0 → a = 0 ∧ b = 0 := by
      intro a b h
      have h1 := congrArg (f e₁) h
      have h2 := congrArg (f e₂) h
      simp only [map_add, map_smul, smul_eq_mul, he11, he12, he21, he22, mul_one, mul_zero,
        add_zero, zero_add, map_zero] at h1 h2
      exact ⟨h1, h2⟩
    have hspan_e := span2_of_indep hdim hindep_e
    rcases hbr_any e₁ e₂ with ⟨t, ht_eq⟩
    have hw_eq : w = r • e₁ := by simp [e₁, smul_smul, mul_inv_cancel₀ hr0]
    rw [hw_eq, smul_smul] at ht_eq
    have hk : t * r ≠ 0 := by
      intro hk0; rw [hk0, zero_smul] at ht_eq
      apply hnc; intro x y
      rcases hspan_e x with ⟨x₁, x₂, rfl⟩
      rcases hspan_e y with ⟨y₁, y₂, rfl⟩
      have hcomm_e : star e₁ e₂ = star e₂ e₁ := sub_eq_zero.mp ht_eq
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hcomm_e]
      module
    exact noniso_2d_noncomm_noniso_w hdim hV hc he11 he12 he22 hk ht_eq

private theorem classification_3d_nonisotropic
    {A : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
    (hdim : Module.finrank ℂ A = 3)
    {mul : A →ₗ[ℂ] A →ₗ[ℂ] A} {u : A} {γ : LinearMap.BilinForm ℂ A}
    (hA : IsGenHessianPreLie mul u γ) (hc : γ u u ≠ 0) :
    ∃ m : Model3D, Nonempty (GenHessianPreLieEquiv mul u γ m.mul m.u m.gamma) := by
  rcases exists_nonisotropic_equiv hA hc with ⟨star, f, hV, ⟨e_ni⟩⟩
  have hdimV : Module.finrank ℂ (LinearMap.ker (γ u)) = 2 := by
    have h := finrank_nonisotropic_ker γ u hc
    omega
  by_cases hcomm : ∀ x y : LinearMap.ker (γ u), star x y = star y x
  · rcases noniso_2d_comm hdimV hV hc hcomm with ⟨m, ⟨em⟩⟩
    exact ⟨m, ⟨e_ni.trans em⟩⟩
  · rcases noniso_2d_noncomm hdimV hV hc hcomm with ⟨m, ⟨em⟩⟩
    exact ⟨m, ⟨e_ni.trans em⟩⟩

/-! ### 5. Headline Theorem 4.7 (`thm:classification-3d-GHLSA`) -/

/-- Completeness and irredundancy of the 13-family classification of three-dimensional complex
`u`-generalized Hessian pre-Lie algebras with `u ≠ 0` (`thm:classification-3d-GHLSA`): every such
algebra is isomorphic to a model `m : Model3D`, and any two models isomorphic to it satisfy
`Model3D.ParamEq`. -/
theorem classification_3d_genHessianPreLie
    {A : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
    (hdim : Module.finrank ℂ A = 3)
    {mul : A →ₗ[ℂ] A →ₗ[ℂ] A} {u : A} {γ : LinearMap.BilinForm ℂ A}
    (h : IsGenHessianPreLie mul u γ) (hu : u ≠ 0) :
    ∃ m : Model3D,
      Nonempty (GenHessianPreLieEquiv mul u γ m.mul m.u m.gamma) ∧
        ∀ m' : Model3D,
          Nonempty (GenHessianPreLieEquiv mul u γ m'.mul m'.u m'.gamma) → m.ParamEq m' := by
  have hex : ∃ m : Model3D, Nonempty (GenHessianPreLieEquiv mul u γ m.mul m.u m.gamma) := by
    by_cases huu : γ u u = 0
    · exact classification_3d_isotropic hdim h hu huu
    · exact classification_3d_nonisotropic hdim h huu
  rcases hex with ⟨m, ⟨e⟩⟩
  exact ⟨m, ⟨e⟩, fun m' ⟨e'⟩ => (model3D_iso_iff m m').mp ⟨e.symm.trans e'⟩⟩

end Papers.arxiv_2606_04041
