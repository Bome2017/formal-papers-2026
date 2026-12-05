module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Áron Juhász, Mihály Weiner,
   "Schatten norms and determinants of linear combinations of matrix tensor powers via virtual
   representations", arXiv:2609.04341, https://arxiv.org/abs/2609.04341. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04341.PolyExtension

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.InnerProductSpace.BlockSum
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Additive and multiplicative virtual-representation functionals

This module formalizes Section 3 of `arXiv:2609.04341`:

* Unitary polar decomposition of `U(d)`-intertwiners via Lagrange interpolation on the spectrum
  of `φ* ∘ φ` (`unitaryEquiv_of_intertwining`), yielding core independence
  (`Phi_p_eq_schattenRpowWithCore`), isomorphism invariance (`Phi_p_eq_of_equiv`,
  `Phi_p_eq_of_iso`), direct-sum additivity (`Phi_p_prod`, `Phi_p_biprod`), and the unique
  group homomorphism `Phi_pK0 : polyRepK0 d →+ ℝ` together with its virtual-difference formula
  `Phi_pK0_sub` (`prop:additive-functional`).
* Invariance and biproduct multiplicativity of `Delta` and `charpolyDelta`, polynomial-ring
  cancellation of the monic auxiliary characteristic polynomial (`charpolyDelta_virtual_eq`), and
  evaluation at `0` with dimension balancing to deduce the cross-multiplied and quotient
  determinant formulas `Delta_virtual_cross` and `Delta_virtual_quotient`
  (`prop:multiplicative-functional`).

## Main declarations

* `unitaryEquiv_of_intertwining`, `schattenRpowWithCore_eq_of_equiv`,
  `Phi_p_eq_schattenRpowWithCore`: unitary polar decomposition and `U(d)`-core independence.
* `Phi_p_eq_of_equiv`, `Phi_p_eq_of_iso`, `Phi_p_prod`, `Phi_p_biprod`,
  `Phi_pAdditiveInvariant`, `Phi_pK0`, `Phi_pK0_of`, `Phi_pK0_unique`, `Phi_pK0_sub`:
  additivity and `K₀` homomorphism extension of `Φ_p`.
* `Delta_eq_of_equiv`, `Delta_eq_of_iso`, `Delta_prod`, `Delta_biprod`,
  `charpolyDelta_eq_of_equiv`, `charpolyDelta_eq_of_iso`, `charpolyDelta_prod`,
  `charpolyDelta_biprod`: invariance and multiplicativity of `Δ` and `charpolyDelta`.
* `charpolyDelta_virtual_eq`, `charpolyDelta_virtual_div`,
  `charpolyDelta_virtual_eval_quotient`, `Delta_virtual_cross`, `Delta_virtual_quotient`:
  cross-multiplied and quotient virtual determinant identities.

## Source correspondence

Corresponds to `final_version.tex`, Section 3 (`L344–475`):
* `\label{prop:additive-functional}`: `Phi_p_eq_of_equiv`, `Phi_p_biprod`, `Phi_pK0`,
  `Phi_pK0_unique`, `Phi_pK0_sub`.
* `\label{prop:multiplicative-functional}`, `\label{eq:det-quotient}`: `charpolyDelta_virtual_eq`,
  `charpolyDelta_virtual_eval_quotient`, `Delta_virtual_cross`, `Delta_virtual_quotient`.

## Formalization Notes

None.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject Module
open scoped ComplexOrder InnerProductSpace Matrix
open scoped Papers.arxiv_2609_04341

namespace Papers.arxiv_2609_04341

section AdditiveFunctional

private theorem pow_apply_of_apply_eq_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (H : Module.End ℂ E) {v : E} {c : ℂ} (hv : H v = c • v) :
    ∀ k : ℕ, (H ^ k) v = c ^ k • v
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', mul_apply_eq_comp,
        pow_apply_of_apply_eq_smul H hv k, map_smul, hv, smul_smul, mul_comm, ← pow_succ']

private theorem aeval_apply_of_apply_eq_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (H : Module.End ℂ E) (P : Polynomial ℂ) {v : E} {c : ℂ} (hv : H v = c • v) :
    Polynomial.aeval H P v = P.eval c • v := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, pow_apply_of_apply_eq_smul H hv,
    smul_smul, Finset.sum_smul]

private theorem commute_aeval_of_commute {E : Type*} [AddCommGroup E] [Module ℂ E]
    {H T : Module.End ℂ E} (hHT : Commute H T) (P : Polynomial ℂ) :
    Commute (Polynomial.aeval H P) T := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Commute.sum_left _ _ _ fun k _ ↦ (hHT.pow_left k).smul_left _

/-- Given any `U(d)`-equivariant linear isomorphism `φ : V ≃ₗ[ℂ] W` between polynomial
representations equipped with `U(d)`-invariant Hermitian cores `cV` and `cW`, polar
decomposition of `φ` produces a `U(d)`-equivariant unitary isomorphism `u : V ≃ₗ[ℂ] W`. -/
theorem unitaryEquiv_of_intertwining {d : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ)
    (cV : InnerProductSpace.Core ℂ V) (hcV : IsUnitaryCore ρ cV)
    (cW : InnerProductSpace.Core ℂ W) (hcW : IsUnitaryCore σ cW)
    (φ : V ≃ₗ[ℂ] W)
    (hφ : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      (φ : V →ₗ[ℂ] W) ∘ₗ ρ (Unitary.toUnits U) = σ (Unitary.toUnits U) ∘ₗ (φ : V →ₗ[ℂ] W)) :
    ∃ u : V ≃ₗ[ℂ] W,
      (∀ x y : V, cW.inner (u x) (u y) = cV.inner x y) ∧
      (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        (u : V →ₗ[ℂ] W) ∘ₗ ρ (Unitary.toUnits U) = σ (Unitary.toUnits U) ∘ₗ (u : V →ₗ[ℂ] W)) := by
  classical
  have : Module.Finite ℂ V := hρ.finite
  have : Module.Finite ℂ W := hσ.finite
  let _ : NormedAddCommGroup V := cV.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore cV.toCore
  let _ : NormedAddCommGroup W := cW.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ W := InnerProductSpace.ofCore cW.toCore
  let φL : V →ₗ[ℂ] W := φ.toLinearMap
  let H : Module.End ℂ V := φL.adjoint ∘ₗ φL
  have hH_symm : H.IsSymmetric := φL.isSymmetric_adjoint_comp_self
  have hH_pos : ∀ x : V, x ≠ 0 → 0 < RCLike.re ⟪x, H x⟫_ℂ := fun x hx ↦ by
    have hinner : ⟪x, H x⟫_ℂ = ⟪φ x, φ x⟫_ℂ := by
      simp [H, φL, LinearMap.adjoint_inner_right]
    rw [hinner, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr (φ.map_ne_zero_iff.mpr hx))
  let b := hH_symm.eigenvectorBasis rfl
  let μ := hH_symm.eigenvalues rfl
  have hHb : ∀ i, H (b i) = (μ i : ℂ) • b i := hH_symm.apply_eigenvectorBasis rfl
  have hμ_pos : ∀ i : Fin (Module.finrank ℂ V), 0 < μ i := fun i ↦
    eigenvalue_pos_of_pos (hH_symm.hasEigenvalue_eigenvalues rfl i) hH_pos
  have hH_comm : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, Commute H (ρ (Unitary.toUnits U)) := by
    intro U
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    have hφU : φL (ρ (Unitary.toUnits U) x) = σ (Unitary.toUnits U) (φL x) :=
      LinearMap.congr_fun (hφ U) x
    have hφUinv : φL (ρ (Unitary.toUnits U⁻¹) y) = σ (Unitary.toUnits U⁻¹) (φL y) :=
      LinearMap.congr_fun (hφ U⁻¹) y
    have hinvV : ρ (Unitary.toUnits U) (ρ (Unitary.toUnits U⁻¹) y) = y := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
        mul_inv_cancel, map_one, map_one, one_apply_eq_self]
    have hinvW : σ (Unitary.toUnits U) (σ (Unitary.toUnits U⁻¹) (φL y)) = φL y := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
        mul_inv_cancel, map_one, map_one, one_apply_eq_self]
    calc
      ⟪y, (H ∘ₗ ρ (Unitary.toUnits U)) x⟫_ℂ
          = ⟪φL y, σ (Unitary.toUnits U) (φL x)⟫_ℂ := by
            simp only [H, LinearMap.comp_apply, LinearMap.adjoint_inner_right, hφU]
      _ = ⟪σ (Unitary.toUnits U) (σ (Unitary.toUnits U⁻¹) (φL y)),
            σ (Unitary.toUnits U) (φL x)⟫_ℂ := by
            rw [hinvW]
      _ = ⟪φL (ρ (Unitary.toUnits U⁻¹) y), φL x⟫_ℂ := by
            rw [hφUinv]
            exact (isUnitaryCore_iff σ cW).mp hcW U (σ (Unitary.toUnits U⁻¹) (φL y)) (φL x)
      _ = ⟪ρ (Unitary.toUnits U⁻¹) y, H x⟫_ℂ := by
            simp only [H, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      _ = ⟪ρ (Unitary.toUnits U) (ρ (Unitary.toUnits U⁻¹) y),
            ρ (Unitary.toUnits U) (H x)⟫_ℂ :=
            ((isUnitaryCore_iff ρ cV).mp hcV U (ρ (Unitary.toUnits U⁻¹) y) (H x)).symm
      _ = ⟪y, (ρ (Unitary.toUnits U) ∘ₗ H) x⟫_ℂ := by
            rw [hinvV]; rfl
  let nodes : Finset ℂ := Finset.univ.image fun i : Fin (Module.finrank ℂ V) ↦ (μ i : ℂ)
  let r : ℂ → ℂ := fun z ↦ ((Real.sqrt z.re)⁻¹ : ℝ)
  let P : Polynomial ℂ := Lagrange.interpolate nodes id r
  let S : Module.End ℂ V := Polynomial.aeval H P
  have hS_basis (i : Fin (Module.finrank ℂ V)) :
      S (b i) = (((Real.sqrt (μ i))⁻¹ : ℝ) : ℂ) • b i := by
    have hi : (μ i : ℂ) ∈ nodes := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hev : P.eval (μ i : ℂ) = (((Real.sqrt (μ i))⁻¹ : ℝ) : ℂ) :=
      (Lagrange.eval_interpolate_at_node r Function.injective_id.injOn hi).trans (by simp [r])
    rw [← hev]
    exact aeval_apply_of_apply_eq_smul H P (hHb i)
  have hS_symm : S.IsSymmetric := fun x y ↦ by
    conv_lhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
    conv_rhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
    simp only [map_sum, map_smul, hS_basis, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, Complex.conj_ofReal,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hSHS : S ∘ₗ H ∘ₗ S = LinearMap.id := b.toBasis.ext fun i ↦ by
    have hsq : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos i)).ne'
    have h1 : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ_pos i).le
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.id_apply,
      hS_basis, hHb, map_smul, smul_smul]
    conv_rhs => rw [← one_smul ℂ (b i)]
    congr 1
    norm_cast
    field_simp [hsq]
    linarith
  have hHSS : (H ∘ₗ S) ∘ₗ S = LinearMap.id := b.toBasis.ext fun i ↦ by
    have hsq : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos i)).ne'
    have h1 : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ_pos i).le
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.id_apply,
      hS_basis, hHb, map_smul, smul_smul]
    conv_rhs => rw [← one_smul ℂ (b i)]
    congr 1
    norm_cast
    field_simp [hsq]
    linarith
  let Se : V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap S (H ∘ₗ S) hSHS hHSS
  let u : V ≃ₗ[ℂ] W := Se.trans φ
  refine ⟨u, fun x y ↦ ?_, fun U ↦ ?_⟩
  · change ⟪φL (S x), φL (S y)⟫_ℂ = ⟪x, y⟫_ℂ
    calc
      ⟪φL (S x), φL (S y)⟫_ℂ = ⟪S x, H (S y)⟫_ℂ := by
        simp [H, LinearMap.adjoint_inner_right]
      _ = ⟪x, S (H (S y))⟫_ℂ := hS_symm x (H (S y))
      _ = ⟪x, y⟫_ℂ := by
        change ⟪x, (S ∘ₗ H ∘ₗ S) y⟫_ℂ = ⟪x, y⟫_ℂ
        rw [hSHS, LinearMap.id_apply]
  · have hS_comm : S ∘ₗ ρ (Unitary.toUnits U) = ρ (Unitary.toUnits U) ∘ₗ S := by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
      exact (commute_aeval_of_commute (hH_comm U) P).eq
    change (φL ∘ₗ S) ∘ₗ ρ (Unitary.toUnits U) = σ (Unitary.toUnits U) ∘ₗ (φL ∘ₗ S)
    rw [LinearMap.comp_assoc, hS_comm, ← LinearMap.comp_assoc, hφ U, LinearMap.comp_assoc]

/-- Any `U(d)`-equivariant isomorphism between polynomial representations preserves
`schattenRpowWithCore` for arbitrary `U(d)`-invariant Hermitian cores and all `p : ℝ`. -/
theorem schattenRpowWithCore_eq_of_equiv {d s : ℕ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ)
    (cV : InnerProductSpace.Core ℂ V) (hcV : IsUnitaryCore ρ cV)
    (cW : InnerProductSpace.Core ℂ W) (hcW : IsUnitaryCore σ cW)
    (φ : V ≃ₗ[ℂ] W)
    (hφ : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      (φ : V →ₗ[ℂ] W) ∘ₗ ρ (Unitary.toUnits U) = σ (Unitary.toUnits U) ∘ₗ (φ : V →ₗ[ℂ] W))
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (p : ℝ) :
    have : Module.Finite ℂ V := hρ.finite
    have : Module.Finite ℂ W := hσ.finite
    schattenRpowWithCore p cV (∑ i : Fin s, t i • polyExtension hρ (A i)) =
      schattenRpowWithCore p cW (∑ i : Fin s, t i • polyExtension hσ (A i)) := by
  dsimp only
  have : Module.Finite ℂ V := hρ.finite
  have : Module.Finite ℂ W := hσ.finite
  obtain ⟨u, hu_inner, hu_inter⟩ :=
    unitaryEquiv_of_intertwining hρ hσ cV hcV cW hcW φ hφ
  let _ : NormedAddCommGroup W := cW.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ W := InnerProductSpace.ofCore cW.toCore
  rw [schattenRpowWithCore_eq_opSchattenRpow p cV u hu_inner]
  have hconj :
      (u : V →ₗ[ℂ] W) ∘ₗ (∑ i : Fin s, t i • polyExtension hρ (A i)) ∘ₗ (u.symm : W →ₗ[ℂ] V) =
        ∑ i : Fin s, t i • polyExtension hσ (A i) := by
    ext w
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hi := LinearMap.congr_fun
      (polyExtension_intertwines hρ hσ (u : V →ₗ[ℂ] W) hu_inter (A i)) (u.symm w)
    simpa using hi
  rw [hconj, schattenRpowWithCore_eq_opSchattenRpow p cW (LinearEquiv.refl ℂ W) (fun _ _ ↦ rfl)]
  simp

/-- `Phi_p` is independent of the choice of `U(d)`-invariant Hermitian inner product. -/
theorem Phi_p_eq_schattenRpowWithCore {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (p : ℝ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ)
    (c : InnerProductSpace.Core ℂ V) (hc : IsUnitaryCore ρ c) :
    have : Module.Finite ℂ V := hρ.finite
    Phi_p A t p hρ = schattenRpowWithCore p c (∑ i : Fin s, t i • polyExtension hρ (A i)) := by
  dsimp only
  rw [Phi_p_def]
  exact schattenRpowWithCore_eq_of_equiv hρ hρ (exists_isUnitaryCore hρ).choose
    (exists_isUnitaryCore hρ).choose_spec c hc (LinearEquiv.refl ℂ V) (fun _ ↦ rfl) A t p

/-- `Phi_p` is invariant under equivalence of polynomial representations
(`prop:additive-functional`). -/
theorem Phi_p_eq_of_equiv {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (p : ℝ)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ)
    (e : Representation.Equiv ρ σ) :
    Phi_p A t p hρ = Phi_p A t p hσ := by
  rw [Phi_p_def, Phi_p_def]
  refine schattenRpowWithCore_eq_of_equiv hρ hσ (exists_isUnitaryCore hρ).choose
    (exists_isUnitaryCore hρ).choose_spec (exists_isUnitaryCore hσ).choose
    (exists_isUnitaryCore hσ).choose_spec e.toLinearEquiv (fun U ↦ ?_) A t p
  ext x
  simpa using LinearMap.congr_fun (e.isIntertwining' (Unitary.toUnits U)) x

/-- `Phi_p` depends only on the isomorphism class in `PolyRep d`. -/
theorem Phi_p_eq_of_iso {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (p : ℝ)
    {X Y : PolyRep d} (e : X ≅ Y) :
    Phi_p A t p (polyRep_isPolynomialRep X) = Phi_p A t p (polyRep_isPolynomialRep Y) :=
  Phi_p_eq_of_equiv A t p (polyRep_isPolynomialRep X) (polyRep_isPolynomialRep Y)
    (FDRep.isoToEquiv ((polyRepProp d).ι.mapIso e))

/-- Product of two polynomial representations of `GL(d, ℂ)` is polynomial. -/
theorem isPolynomialRep_prod {d : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ) :
    TauCeti.IsPolynomialRep (ρ.prod σ) := by
  have : Module.Finite ℂ V := hρ.finite
  have : Module.Finite ℂ W := hσ.finite
  let bV := Module.finBasis ℂ V
  let bW := Module.finBasis ℂ W
  have hbV := (TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions bV).mp hρ
  have hbW := (TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions bW).mp hσ
  refine (TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions (bV.prod bW)).mpr
    fun i j ↦ ?_
  have hentry : (fun g : GL (Fin d) ℂ ↦ LinearMap.toMatrix (bV.prod bW) (bV.prod bW)
      (Representation.prod ρ σ g) i j) =
      match i, j with
      | Sum.inl i₁, Sum.inl j₁ => fun g ↦ LinearMap.toMatrix bV bV (ρ g) i₁ j₁
      | Sum.inr i₂, Sum.inr j₂ => fun g ↦ LinearMap.toMatrix bW bW (σ g) i₂ j₂
      | _, _ => 0 := by
    ext g
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl,
        Module.Basis.prod_repr_inr]
  rw [hentry]
  cases i <;> cases j
  · exact hbV _ _
  · exact zero_mem _
  · exact zero_mem _
  · exact hbW _ _

private theorem polyExtension_prod {d : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    polyExtension (isPolynomialRep_prod hρ hσ) A =
      (polyExtension hρ A).prodMap (polyExtension hσ A) := by
  have hinl := polyExtension_intertwines hρ (isPolynomialRep_prod hρ hσ)
    (LinearMap.inl ℂ V W) (fun _ ↦ LinearMap.ext fun _ ↦ by simp) A
  have hinr := polyExtension_intertwines hσ (isPolynomialRep_prod hρ hσ)
    (LinearMap.inr ℂ V W) (fun _ ↦ LinearMap.ext fun _ ↦ by simp) A
  refine LinearMap.ext fun ⟨v, w⟩ ↦ Prod.ext ?_ ?_
  · have h1 := congrArg Prod.fst (LinearMap.congr_fun hinl v)
    have h2 := congrArg Prod.fst (LinearMap.congr_fun hinr w)
    rw [show (v, w) = LinearMap.inl ℂ V W v + LinearMap.inr ℂ V W w by simp, map_add]
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply] at h1 h2
    simp [← h1, ← h2]
  · have h1 := congrArg Prod.snd (LinearMap.congr_fun hinl v)
    have h2 := congrArg Prod.snd (LinearMap.congr_fun hinr w)
    rw [show (v, w) = LinearMap.inl ℂ V W v + LinearMap.inr ℂ V W w by simp, map_add]
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply] at h1 h2
    simp [← h1, ← h2]

private theorem linComb_prod {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ) :
    (∑ i : Fin s, t i • polyExtension (isPolynomialRep_prod hρ hσ) (A i)) =
      (∑ i : Fin s, t i • polyExtension hρ (A i)).prodMap
        (∑ i : Fin s, t i • polyExtension hσ (A i)) := by
  refine LinearMap.ext fun ⟨v, w⟩ ↦ Prod.ext ?_ ?_ <;>
    · simp_rw [LinearMap.sum_apply, LinearMap.smul_apply, polyExtension_prod hρ hσ]
      simp [Prod.fst_sum, Prod.snd_sum]

private noncomputable def biprodRepresentationEquiv {d : ℕ} (X Y : PolyRep d) :
    Representation.Equiv (Representation.prod X.obj.ρ Y.obj.ρ) (X ⊞ Y).obj.ρ := by
  let inl : X.obj ⟶ (X ⊞ Y).obj := (biprod.inl : X ⟶ X ⊞ Y).hom
  let inr : Y.obj ⟶ (X ⊞ Y).obj := (biprod.inr : Y ⟶ X ⊞ Y).hom
  let fst : (X ⊞ Y).obj ⟶ X.obj := (biprod.fst : X ⊞ Y ⟶ X).hom
  let snd : (X ⊞ Y).obj ⟶ Y.obj := (biprod.snd : X ⊞ Y ⟶ Y).hom
  let inlL : X.obj →ₗ[ℂ] (X ⊞ Y).obj := inl.hom.hom.hom
  let inrL : Y.obj →ₗ[ℂ] (X ⊞ Y).obj := inr.hom.hom.hom
  let fstL : (X ⊞ Y).obj →ₗ[ℂ] X.obj := fst.hom.hom.hom
  let sndL : (X ⊞ Y).obj →ₗ[ℂ] Y.obj := snd.hom.hom.hom
  have htot : inlL ∘ₗ fstL + inrL ∘ₗ sndL = LinearMap.id :=
    congrArg (fun t : X ⊞ Y ⟶ X ⊞ Y ↦ t.hom.hom.hom.hom) (biprod.total (X := X) (Y := Y))
  have hfst_inl : fstL ∘ₗ inlL = LinearMap.id :=
    congrArg (fun t : X ⟶ X ↦ t.hom.hom.hom.hom) (biprod.inl_fst (X := X) (Y := Y))
  have hfst_inr : fstL ∘ₗ inrL = 0 :=
    congrArg (fun t : Y ⟶ X ↦ t.hom.hom.hom.hom) (biprod.inr_fst (X := X) (Y := Y))
  have hsnd_inl : sndL ∘ₗ inlL = 0 :=
    congrArg (fun t : X ⟶ Y ↦ t.hom.hom.hom.hom) (biprod.inl_snd (X := X) (Y := Y))
  have hsnd_inr : sndL ∘ₗ inrL = LinearMap.id :=
    congrArg (fun t : Y ⟶ Y ↦ t.hom.hom.hom.hom) (biprod.inr_snd (X := X) (Y := Y))
  let f : (↥X.obj × ↥Y.obj) ≃ₗ[ℂ] ↥(X ⊞ Y).obj :=
    LinearEquiv.ofLinearMap (inlL.coprod inrL) (fstL.prod sndL)
      (LinearMap.ext fun z ↦ by simpa using LinearMap.congr_fun htot z)
      (LinearMap.ext fun p ↦ Prod.ext
        (by
          have hx := LinearMap.congr_fun hfst_inl p.1
          have hy := LinearMap.congr_fun hfst_inr p.2
          simpa using congrArg₂ (· + ·) hx hy)
        (by
          have hx := LinearMap.congr_fun hsnd_inl p.1
          have hy := LinearMap.congr_fun hsnd_inr p.2
          simpa using congrArg₂ (· + ·) hx hy))
  refine Representation.Equiv.mk f fun g ↦ LinearMap.ext fun p ↦ ?_
  have h1 := LinearMap.congr_fun (FDRep.hom_hom_hom_comm inl g) p.1
  have h2 := LinearMap.congr_fun (FDRep.hom_hom_hom_comm inr g) p.2
  simp only [LinearMap.comp_apply] at h1 h2
  change inlL (X.obj.ρ g p.1) + inrL (Y.obj.ρ g p.2) = (X ⊞ Y).obj.ρ g (inlL p.1 + inrL p.2)
  rw [map_add, ← h1, ← h2]

private theorem pos_of_mem_sv_image {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} {s : ℝ}
    (hs : s ∈ T.singularValues.support.image T.singularValues) : 0 < s := by
  obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp hs
  exact eq ▸ lt_of_le_of_ne (T.singularValues_nonneg i)
    (Ne.symm (Finsupp.mem_support_iff.mp hi))

private theorem opSchattenRpow_eq_sum_ncard {p : ℝ} (hp : 0 < p) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (S : Finset ℝ)
    (hsub : T.singularValues.support.image T.singularValues ⊆ S) :
    opSchattenRpow p T =
      ∑ s ∈ S, ({i | T.singularValues i = s}.ncard : ℝ) * s ^ p := by
  rw [opSchattenRpow_def, LinearMap.sum_fin_singularValues T (fun s ↦ s ^ p)
    (Real.zero_rpow hp.ne'), Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to fun i hi ↦
      hsub (Finset.mem_image_of_mem _ hi)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
    nsmul_eq_mul,
    show ({i ∈ T.singularValues.support | T.singularValues i = s} : Finset ℕ).card =
      {i | T.singularValues i = s}.ncard from by
    by_cases hs0 : s = 0
    · subst hs0
      rw [show ({i ∈ T.singularValues.support | T.singularValues i = 0} : Finset ℕ) = ∅ by
          ext i
          simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq, Finset.notMem_empty,
            iff_false]
          exact fun h ↦ h.1 h.2,
        Finset.card_empty]
      refine (Set.infinite_iff_exists_gt.mpr fun N ↦ ?_).ncard.symm
      exact ⟨max N (Module.finrank ℂ E) + 1, T.singularValues_of_finrank_le (by omega), by omega⟩
    · rw [← Set.ncard_coe_finset]
      congr 1
      ext i
      simp only [Finset.mem_coe, Finset.mem_filter, Finsupp.mem_support_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hs0, h⟩⟩]

private theorem opSchattenRpow_prodMap_withLpMap {p : ℝ} (hp : 0 < p) {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    (T₁ : E₁ →ₗ[ℂ] E₁) (T₂ : E₂ →ₗ[ℂ] E₂) :
    opSchattenRpow p ((T₁.prodMap T₂).withLpMap 2) =
      opSchattenRpow p T₁ + opSchattenRpow p T₂ := by
  let T := (T₁.prodMap T₂).withLpMap 2
  let S := T.singularValues.support.image T.singularValues ∪
    T₁.singularValues.support.image T₁.singularValues ∪
    T₂.singularValues.support.image T₂.singularValues
  rw [opSchattenRpow_eq_sum_ncard hp T S (Finset.subset_union_left.trans Finset.subset_union_left),
    opSchattenRpow_eq_sum_ncard hp T₁ S (Finset.subset_union_right.trans Finset.subset_union_left),
    opSchattenRpow_eq_sum_ncard hp T₂ S Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [LinearMap.ncard_ofPred_singularValues_prodMap_withLpMap T₁ T₂, Nat.cast_add, add_mul]

/-- Direct-sum additivity of `Phi_p` on product representations (`0 < p`). -/
theorem Phi_p_prod {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {p : ℝ} (hp : 0 < p) {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ) :
    Phi_p A t p (isPolynomialRep_prod hρ hσ) = Phi_p A t p hρ + Phi_p A t p hσ := by
  have : Module.Finite ℂ V := hρ.finite
  have : Module.Finite ℂ W := hσ.finite
  obtain ⟨cV, hcV⟩ := exists_isUnitaryCore hρ
  obtain ⟨cW, hcW⟩ := exists_isUnitaryCore hσ
  let _ : NormedAddCommGroup V := cV.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore cV.toCore
  let _ : NormedAddCommGroup W := cW.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ W := InnerProductSpace.ofCore cW.toCore
  let eLp : (V × W) ≃ₗ[ℂ] WithLp 2 (V × W) := (WithLp.linearEquiv 2 ℂ (V × W)).symm
  let cProd : InnerProductSpace.Core ℂ (V × W) :=
    { inner := fun x y ↦ ⟪eLp x, eLp y⟫_ℂ
      conj_inner_symm := fun x y ↦ inner_conj_symm _ _
      re_inner_nonneg := fun x ↦ inner_self_nonneg
      definite := fun x hx ↦ eLp.injective (inner_self_eq_zero.mp hx)
      add_left := fun x y z ↦ by rw [map_add, inner_add_left]
      smul_left := fun x y r ↦ by rw [map_smul, inner_smul_left] }
  have hcProd : IsUnitaryCore (ρ.prod σ) cProd := (isUnitaryCore_iff _ _).mpr fun U x y ↦ by
    change ⟪eLp (ρ (Unitary.toUnits U) x.1, σ (Unitary.toUnits U) x.2),
        eLp (ρ (Unitary.toUnits U) y.1, σ (Unitary.toUnits U) y.2)⟫_ℂ = ⟪eLp x, eLp y⟫_ℂ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪ρ (Unitary.toUnits U) x.1, ρ (Unitary.toUnits U) y.1⟫_ℂ +
        ⟪σ (Unitary.toUnits U) x.2, σ (Unitary.toUnits U) y.2⟫_ℂ =
      ⟪x.1, y.1⟫_ℂ + ⟪x.2, y.2⟫_ℂ
    rw [(isUnitaryCore_iff ρ cV).mp hcV U x.1 y.1,
      (isUnitaryCore_iff σ cW).mp hcW U x.2 y.2]
  rw [Phi_p_eq_schattenRpowWithCore A t p (isPolynomialRep_prod hρ hσ) cProd hcProd,
    Phi_p_eq_schattenRpowWithCore A t p hρ cV hcV,
    Phi_p_eq_schattenRpowWithCore A t p hσ cW hcW,
    schattenRpowWithCore_eq_opSchattenRpow p cProd eLp (fun _ _ ↦ rfl),
    schattenRpowWithCore_eq_opSchattenRpow p cV (LinearEquiv.refl ℂ V) (fun _ _ ↦ rfl),
    schattenRpowWithCore_eq_opSchattenRpow p cW (LinearEquiv.refl ℂ W) (fun _ _ ↦ rfl)]
  let T₁ : V →ₗ[ℂ] V := ∑ i : Fin s, t i • polyExtension hρ (A i)
  let T₂ : W →ₗ[ℂ] W := ∑ i : Fin s, t i • polyExtension hσ (A i)
  have hconj :
      (eLp : V × W →ₗ[ℂ] WithLp 2 (V × W)) ∘ₗ (T₁.prodMap T₂) ∘ₗ
          (eLp.symm : WithLp 2 (V × W) →ₗ[ℂ] V × W) =
        (T₁.prodMap T₂).withLpMap 2 := by
    ext x; rfl
  simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, LinearMap.id_comp,
    LinearMap.comp_id, linComb_prod A t hρ hσ]
  change opSchattenRpow p ((eLp : V × W →ₗ[ℂ] WithLp 2 (V × W)) ∘ₗ (T₁.prodMap T₂) ∘ₗ
    (eLp.symm : WithLp 2 (V × W) →ₗ[ℂ] V × W)) = opSchattenRpow p T₁ + opSchattenRpow p T₂
  rw [hconj]
  exact opSchattenRpow_prodMap_withLpMap hp T₁ T₂

/-- `Phi_p` is additive on biproducts in `PolyRep d` (`prop:additive-functional`). -/
theorem Phi_p_biprod {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {p : ℝ} (hp : 0 < p) (X Y : PolyRep d) :
    Phi_p A t p (polyRep_isPolynomialRep (X ⊞ Y)) =
      Phi_p A t p (polyRep_isPolynomialRep X) + Phi_p A t p (polyRep_isPolynomialRep Y) := by
  rw [← Phi_p_eq_of_equiv A t p
    (isPolynomialRep_prod (polyRep_isPolynomialRep X) (polyRep_isPolynomialRep Y))
    (polyRep_isPolynomialRep (X ⊞ Y)) (biprodRepresentationEquiv X Y)]
  exact Phi_p_prod A t hp (polyRep_isPolynomialRep X) (polyRep_isPolynomialRep Y)

/-- `Phi_p` packaged as an `AdditiveInvariant` on `PolyRep d` (`0 < p`). -/
noncomputable def Phi_pAdditiveInvariant {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (p : ℝ) (hp : 0 < p) :
    TauCeti.SplitK0.AdditiveInvariant (PolyRep d) ℝ where
  obj X := Phi_p A t p (polyRep_isPolynomialRep X)
  map_iso _ _ e := Phi_p_eq_of_iso A t p e
  map_biprod X Y := Phi_p_biprod A t hp X Y

/-- Object evaluation of `Phi_pAdditiveInvariant`. -/
@[simp]
theorem Phi_pAdditiveInvariant_obj {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (p : ℝ) (hp : 0 < p)
    (X : PolyRep d) :
    (Phi_pAdditiveInvariant A t p hp).obj X = Phi_p A t p (polyRep_isPolynomialRep X) :=
  (rfl)

/-- The unique extension of `Phi_p` to a group homomorphism on `polyRepK0 d`
(`prop:additive-functional`). -/
noncomputable def Phi_pK0 {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (p : ℝ) (hp : 0 < p) :
    polyRepK0 d →+ ℝ :=
  TauCeti.SplitK0.lift (Phi_pAdditiveInvariant A t p hp)

/-- Definitional expansion of `Phi_pK0`. -/
theorem Phi_pK0_def {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (p : ℝ) (hp : 0 < p) :
    Phi_pK0 A t p hp = TauCeti.SplitK0.lift (Phi_pAdditiveInvariant A t p hp) :=
  (rfl)

/-- Evaluation of `Phi_pK0` on the class of a polynomial representation. -/
@[simp]
theorem Phi_pK0_of {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (p : ℝ) (hp : 0 < p)
    (X : PolyRep d) :
    Phi_pK0 A t p hp (TauCeti.SplitK0.of X) = Phi_p A t p (polyRep_isPolynomialRep X) :=
  TauCeti.SplitK0.lift_of (Phi_pAdditiveInvariant A t p hp) X

/-- Uniqueness of the additive extension `Phi_pK0` (`prop:additive-functional`). -/
theorem Phi_pK0_unique {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (p : ℝ) (hp : 0 < p)
    (f : polyRepK0 d →+ ℝ)
    (hf : ∀ X : PolyRep d, f (TauCeti.SplitK0.of X) = Phi_p A t p (polyRep_isPolynomialRep X)) :
    f = Phi_pK0 A t p hp :=
  TauCeti.SplitK0.lift_unique (Phi_pAdditiveInvariant A t p hp) f hf

/-- Evaluation of `Phi_pK0` on a virtual difference `[ρ_+] - [ρ_-]`. -/
theorem Phi_pK0_sub {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (p : ℝ) (hp : 0 < p)
    (Xpos Xneg : PolyRep d) :
    Phi_pK0 A t p hp (TauCeti.SplitK0.of Xpos - TauCeti.SplitK0.of Xneg) =
      Phi_p A t p (polyRep_isPolynomialRep Xpos) - Phi_p A t p (polyRep_isPolynomialRep Xneg) := by
  simp only [map_sub, Phi_pK0_of]

end AdditiveFunctional

section MultiplicativeInvariants

private theorem linComb_conj_of_equiv {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ)
    (e : Representation.Equiv ρ σ) :
    (e.toLinearEquiv : V →ₗ[ℂ] W) ∘ₗ (∑ i : Fin s, t i • polyExtension hρ (A i)) ∘ₗ
        (e.toLinearEquiv.symm : W →ₗ[ℂ] V) =
      ∑ i : Fin s, t i • polyExtension hσ (A i) := by
  have he : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      (e.toLinearEquiv : V →ₗ[ℂ] W) ∘ₗ ρ (Unitary.toUnits U) =
        σ (Unitary.toUnits U) ∘ₗ (e.toLinearEquiv : V →ₗ[ℂ] W) := fun U ↦ by
    ext x
    simpa using LinearMap.congr_fun (e.isIntertwining' (Unitary.toUnits U)) x
  ext w
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hi := LinearMap.congr_fun
    (polyExtension_intertwines hρ hσ (e.toLinearEquiv : V →ₗ[ℂ] W) he (A i))
    (e.toLinearEquiv.symm w)
  change (e.toLinearEquiv : V →ₗ[ℂ] W)
      ((polyExtension hρ (A i)) (e.toLinearEquiv.symm w)) =
    (polyExtension hσ (A i)) w
  simp only [LinearMap.comp_apply] at hi
  exact hi.trans (congrArg _ (e.toLinearEquiv.apply_symm_apply w))

/-- `Delta` is invariant under equivalence of polynomial representations. -/
theorem Delta_eq_of_equiv {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ)
    (e : Representation.Equiv ρ σ) :
    Delta A t hρ = Delta A t hσ := by
  rw [Delta_def, Delta_def, ← linComb_conj_of_equiv A t hρ hσ e, LinearMap.det_conj]

/-- `Delta` depends only on the isomorphism class in `PolyRep d`. -/
theorem Delta_eq_of_iso {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {X Y : PolyRep d} (e : X ≅ Y) :
    Delta A t (polyRep_isPolynomialRep X) = Delta A t (polyRep_isPolynomialRep Y) :=
  Delta_eq_of_equiv A t (polyRep_isPolynomialRep X) (polyRep_isPolynomialRep Y)
    (FDRep.isoToEquiv ((polyRepProp d).ι.mapIso e))

/-- `charpolyDelta` is invariant under equivalence of polynomial representations. -/
theorem charpolyDelta_eq_of_equiv {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ)
    (e : Representation.Equiv ρ σ) :
    charpolyDelta A t hρ = charpolyDelta A t hσ := by
  have : Module.Finite ℂ V := hρ.finite
  have : Module.Finite ℂ W := hσ.finite
  rw [charpolyDelta_def, charpolyDelta_def, ← linComb_conj_of_equiv A t hρ hσ e]
  exact (e.toLinearEquiv.charpoly_conj _).symm

/-- `charpolyDelta` depends only on the isomorphism class in `PolyRep d`. -/
theorem charpolyDelta_eq_of_iso {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {X Y : PolyRep d} (e : X ≅ Y) :
    charpolyDelta A t (polyRep_isPolynomialRep X) =
      charpolyDelta A t (polyRep_isPolynomialRep Y) :=
  charpolyDelta_eq_of_equiv A t (polyRep_isPolynomialRep X) (polyRep_isPolynomialRep Y)
    (FDRep.isoToEquiv ((polyRepProp d).ι.mapIso e))

/-- `charpolyDelta` is monic. -/
theorem charpolyDelta_monic {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    (charpolyDelta A t hρ).Monic := by
  have : Module.Finite ℂ V := hρ.finite
  rw [charpolyDelta_def]
  exact LinearMap.charpoly_monic _

/-- `charpolyDelta` is always nonzero in `Polynomial ℂ`. -/
theorem charpolyDelta_ne_zero {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    charpolyDelta A t hρ ≠ 0 :=
  (charpolyDelta_monic A t hρ).ne_zero

/-- Evaluation of `charpolyDelta` at `z : ℂ`. -/
theorem charpolyDelta_eval {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) (z : ℂ) :
    (charpolyDelta A t hρ).eval z =
      LinearMap.det (algebraMap ℂ (Module.End ℂ V) z -
        ∑ i : Fin s, t i • polyExtension hρ (A i)) := by
  have : Module.Finite ℂ V := hρ.finite
  rw [charpolyDelta_def, LinearMap.eval_charpoly]

/-- Evaluation of `charpolyDelta` at `0` recovers `(-1) ^ dim * Delta`. -/
theorem charpolyDelta_eval_zero {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    have : Module.Finite ℂ V := hρ.finite
    (charpolyDelta A t hρ).eval 0 = (-1) ^ Module.finrank ℂ V * Delta A t hρ := by
  dsimp only
  have : Module.Finite ℂ V := hρ.finite
  rw [charpolyDelta_eval, map_zero, zero_sub, ← neg_one_smul ℂ, LinearMap.det_smul, Delta_def]

/-- `Delta` equals `1` on a subsingleton (zero-dimensional) representation. -/
theorem Delta_eq_one_of_subsingleton {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Subsingleton V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    Delta A t hρ = 1 := by
  rw [Delta_def, Subsingleton.elim (∑ i : Fin s, t i • polyExtension hρ (A i)) LinearMap.id,
    LinearMap.det_id]

/-- `charpolyDelta` equals `1` on a subsingleton (zero-dimensional) representation. -/
theorem charpolyDelta_eq_one_of_subsingleton {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Subsingleton V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    charpolyDelta A t hρ = 1 := by
  have : Module.Finite ℂ V := hρ.finite
  rw [charpolyDelta_def, Subsingleton.elim (∑ i : Fin s, t i • polyExtension hρ (A i)) 0,
    LinearMap.charpoly_zero, Module.finrank_zero_of_subsingleton, pow_zero]

/-- Multiplicativity of `Delta` on product representations. -/
theorem Delta_prod {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ) :
    Delta A t (isPolynomialRep_prod hρ hσ) = Delta A t hρ * Delta A t hσ := by
  have : Module.Finite ℂ V := hρ.finite
  have : Module.Finite ℂ W := hσ.finite
  let bV := Module.finBasis ℂ V
  let bW := Module.finBasis ℂ W
  rw [Delta_def, Delta_def, Delta_def, linComb_prod A t hρ hσ, ← LinearMap.det_toMatrix bV,
    ← LinearMap.det_toMatrix bW, ← LinearMap.det_toMatrix (bV.prod bW),
    LinearMap.toMatrix_prodMap, Matrix.det_fromBlocks_zero₁₂]

/-- Multiplicativity of `Delta` on biproducts in `PolyRep d`. -/
theorem Delta_biprod {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    (X Y : PolyRep d) :
    Delta A t (polyRep_isPolynomialRep (X ⊞ Y)) =
      Delta A t (polyRep_isPolynomialRep X) * Delta A t (polyRep_isPolynomialRep Y) := by
  rw [← Delta_eq_of_equiv A t
    (isPolynomialRep_prod (polyRep_isPolynomialRep X) (polyRep_isPolynomialRep Y))
    (polyRep_isPolynomialRep (X ⊞ Y)) (biprodRepresentationEquiv X Y)]
  exact Delta_prod A t (polyRep_isPolynomialRep X) (polyRep_isPolynomialRep Y)

/-- Multiplicativity of `charpolyDelta` on product representations. -/
theorem charpolyDelta_prod {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ) :
    charpolyDelta A t (isPolynomialRep_prod hρ hσ) =
      charpolyDelta A t hρ * charpolyDelta A t hσ := by
  have : Module.Finite ℂ V := hρ.finite
  have : Module.Finite ℂ W := hσ.finite
  rw [charpolyDelta_def, charpolyDelta_def, charpolyDelta_def, linComb_prod A t hρ hσ]
  exact LinearMap.charpoly_prodMap _ _

/-- Multiplicativity of `charpolyDelta` on biproducts in `PolyRep d`. -/
theorem charpolyDelta_biprod {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    (X Y : PolyRep d) :
    charpolyDelta A t (polyRep_isPolynomialRep (X ⊞ Y)) =
      charpolyDelta A t (polyRep_isPolynomialRep X) *
        charpolyDelta A t (polyRep_isPolynomialRep Y) := by
  rw [← charpolyDelta_eq_of_equiv A t
    (isPolynomialRep_prod (polyRep_isPolynomialRep X) (polyRep_isPolynomialRep Y))
    (polyRep_isPolynomialRep (X ⊞ Y)) (biprodRepresentationEquiv X Y)]
  exact charpolyDelta_prod A t (polyRep_isPolynomialRep X) (polyRep_isPolynomialRep Y)

private theorem finrank_biprod {d : ℕ} (X Y : PolyRep d) :
    Module.finrank ℂ (X ⊞ Y).obj = Module.finrank ℂ X.obj + Module.finrank ℂ Y.obj := by
  have h := (biprodRepresentationEquiv X Y).toLinearEquiv.finrank_eq
  simpa [Module.finrank_prod] using h.symm

private theorem subsingleton_zero_obj {d : ℕ} : Subsingleton (0 : PolyRep d).obj := by
  have hid : (𝟙 (0 : PolyRep d) : (0 : PolyRep d) ⟶ 0) = 0 :=
    (Limits.isZero_zero (PolyRep d)).eq_of_src _ _
  refine ⟨fun x y ↦ ?_⟩
  have h0 : ∀ z : (0 : PolyRep d).obj, z = 0 := fun z ↦
    congrArg (fun f : (0 : PolyRep d) ⟶ (0 : PolyRep d) ↦ f.hom.hom.hom.hom z) hid
  rw [h0 x, h0 y]

private theorem exists_biprod_nsmul {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (Y : PolyRep d) :
    ∀ k : ℕ, ∃ P : PolyRep d,
      TauCeti.SplitK0.of P = (k : ℤ) • TauCeti.SplitK0.of Y ∧
      charpolyDelta A t (polyRep_isPolynomialRep P) =
        charpolyDelta A t (polyRep_isPolynomialRep Y) ^ k ∧
      Module.finrank ℂ P.obj = k * Module.finrank ℂ Y.obj
  | 0 => by
      have : Subsingleton (0 : PolyRep d).obj := subsingleton_zero_obj
      exact ⟨0, by simp,
        charpolyDelta_eq_one_of_subsingleton A t (polyRep_isPolynomialRep (0 : PolyRep d)),
        by simp [Module.finrank_zero_of_subsingleton]⟩
  | k + 1 => by
      obtain ⟨P, hK, hcp, hdim⟩ := exists_biprod_nsmul A t Y k
      exact ⟨Y ⊞ P,
        by rw [TauCeti.SplitK0.of_biprod, hK, Nat.cast_succ, add_zsmul, one_zsmul, add_comm],
        by rw [charpolyDelta_biprod, hcp, pow_succ'],
        by rw [finrank_biprod, hdim, Nat.succ_mul, add_comm]⟩

private theorem exists_biprod_finset {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) {ι : Type*} (S : Finset ι) (m : ι → ℕ) (Y : ι → PolyRep d) :
    ∃ P : PolyRep d,
      TauCeti.SplitK0.of P = ∑ j ∈ S, (m j : ℤ) • TauCeti.SplitK0.of (Y j) ∧
      charpolyDelta A t (polyRep_isPolynomialRep P) =
        ∏ j ∈ S, charpolyDelta A t (polyRep_isPolynomialRep (Y j)) ^ m j ∧
      Module.finrank ℂ P.obj = ∑ j ∈ S, m j * Module.finrank ℂ (Y j).obj := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have : Subsingleton (0 : PolyRep d).obj := subsingleton_zero_obj
      exact ⟨0, by simp,
        charpolyDelta_eq_one_of_subsingleton A t (polyRep_isPolynomialRep (0 : PolyRep d)),
        by simp [Module.finrank_zero_of_subsingleton]⟩
  | insert a S ha ih =>
      obtain ⟨Q, hQK, hQcp, hQdim⟩ := exists_biprod_nsmul A t (Y a) (m a)
      obtain ⟨P, hPK, hPcp, hPdim⟩ := ih
      exact ⟨Q ⊞ P, by rw [TauCeti.SplitK0.of_biprod, hQK, hPK, Finset.sum_insert ha],
        by rw [charpolyDelta_biprod, hQcp, hPcp, Finset.prod_insert ha],
        by rw [finrank_biprod, hQdim, hPdim, Finset.sum_insert ha]⟩

private theorem splitK0_sum_pos_sub_neg {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℤ) (Y : ι → PolyRep d) :
    (∑ j : ι, c j • TauCeti.SplitK0.of (Y j)) =
      (∑ j ∈ Finset.univ.filter fun j ↦ 0 < c j,
          ((c j).natAbs : ℤ) • TauCeti.SplitK0.of (Y j)) -
        (∑ j ∈ Finset.univ.filter fun j ↦ c j < 0,
          ((-c j).natAbs : ℤ) • TauCeti.SplitK0.of (Y j)) := by
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (c j) 0 with hj | hj | hj
  · simp only [hj, not_lt.mpr hj.le, ↓reduceIte, zero_sub,
      Int.natAbs_of_nonneg (neg_nonneg.mpr hj.le), neg_smul, neg_neg]
  · simp [hj]
  · simp only [hj, not_lt.mpr hj.le, ↓reduceIte, sub_zero, Int.natAbs_of_nonneg hj.le]

private theorem virtual_exists_iso {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) {ι : Type*} [Fintype ι]
    (X : PolyRep d) (Y : ι → PolyRep d) (c : ι → ℤ)
    (hrel : TauCeti.SplitK0.of X = ∑ j : ι, c j • TauCeti.SplitK0.of (Y j)) :
    ∃ (Pneg Ppos Z : PolyRep d),
      Nonempty ((X ⊞ Pneg) ⊞ Z ≅ Ppos ⊞ Z) ∧
      charpolyDelta A t (polyRep_isPolynomialRep Pneg) =
        ∏ j ∈ Finset.univ.filter (fun j ↦ c j < 0),
          charpolyDelta A t (polyRep_isPolynomialRep (Y j)) ^ (-c j).natAbs ∧
      charpolyDelta A t (polyRep_isPolynomialRep Ppos) =
        ∏ j ∈ Finset.univ.filter (fun j ↦ 0 < c j),
          charpolyDelta A t (polyRep_isPolynomialRep (Y j)) ^ (c j).natAbs ∧
      Module.finrank ℂ Pneg.obj =
        ∑ j ∈ Finset.univ.filter (fun j ↦ c j < 0),
          (-c j).natAbs * Module.finrank ℂ (Y j).obj ∧
      Module.finrank ℂ Ppos.obj =
        ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < c j),
          (c j).natAbs * Module.finrank ℂ (Y j).obj := by
  obtain ⟨Pneg, hnegK, hnegcp, hnegdim⟩ :=
    exists_biprod_finset A t (Finset.univ.filter fun j ↦ c j < 0) (fun j ↦ (-c j).natAbs) Y
  obtain ⟨Ppos, hposK, hposcp, hposdim⟩ :=
    exists_biprod_finset A t (Finset.univ.filter fun j ↦ 0 < c j) (fun j ↦ (c j).natAbs) Y
  have hK0 : TauCeti.SplitK0.of (X ⊞ Pneg) = TauCeti.SplitK0.of Ppos := by
    rw [TauCeti.SplitK0.of_biprod, hrel, splitK0_sum_pos_sub_neg c Y, ← hnegK, ← hposK,
      sub_add_cancel]
  obtain ⟨Z, hZ⟩ := TauCeti.SplitK0.of_eq_of_iff.mp hK0
  exact ⟨Pneg, Ppos, Z, hZ, hnegcp, hposcp, hnegdim, hposdim⟩

private theorem prod_zpow_mul_neg_eq_pos {ι : Type*} [Fintype ι]
    (c : ι → ℤ) (v : ι → ℂ) (hv : ∀ j : ι, c j < 0 → v j ≠ 0) :
    (∏ j : ι, v j ^ c j) *
        (∏ j ∈ Finset.univ.filter (fun j ↦ c j < 0), v j ^ (-c j).natAbs) =
      ∏ j ∈ Finset.univ.filter (fun j ↦ 0 < c j), v j ^ (c j).natAbs := by
  rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (c j) 0 with hj | hj | hj
  · have hc : c j = -((-c j).natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg (neg_nonneg.mpr hj.le), neg_neg]
    simp only [hj, not_lt.mpr hj.le, ↓reduceIte]
    nth_rw 1 [hc]
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (hv j hj))]
  · simp [hj]
  · have hc : c j = ((c j).natAbs : ℤ) := (Int.natAbs_of_nonneg hj.le).symm
    simp only [hj, not_lt.mpr hj.le, ↓reduceIte, mul_one]
    nth_rw 1 [hc]
    rw [zpow_natCast]

/-- Cross-multiplied characteristic-polynomial virtual identity
(`prop:multiplicative-functional`, characteristic-polynomial variant of
`eq:det-cross-multiplied`). -/
theorem charpolyDelta_virtual_eq {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {ι : Type*} [Fintype ι]
    (X : PolyRep d) (Y : ι → PolyRep d) (c : ι → ℤ)
    (hrel : TauCeti.SplitK0.of X = ∑ j : ι, c j • TauCeti.SplitK0.of (Y j)) :
    charpolyDelta A t (polyRep_isPolynomialRep X) *
        ∏ j ∈ Finset.univ.filter (fun j ↦ c j < 0),
          charpolyDelta A t (polyRep_isPolynomialRep (Y j)) ^ (-c j).natAbs =
      ∏ j ∈ Finset.univ.filter (fun j ↦ 0 < c j),
        charpolyDelta A t (polyRep_isPolynomialRep (Y j)) ^ (c j).natAbs := by
  obtain ⟨Pneg, Ppos, Z, ⟨e⟩, hnegcp, hposcp, -, -⟩ := virtual_exists_iso A t X Y c hrel
  have heq := charpolyDelta_eq_of_iso A t e
  rw [charpolyDelta_biprod, charpolyDelta_biprod, charpolyDelta_biprod, hnegcp, hposcp] at heq
  exact mul_right_cancel₀ (charpolyDelta_ne_zero A t (polyRep_isPolynomialRep Z)) heq

/-- Polynomial quotient form of the characteristic-polynomial virtual identity in `Polynomial ℂ`,
valid unconditionally since the denominator is monic (`prop:multiplicative-functional`). -/
theorem charpolyDelta_virtual_div {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {ι : Type*} [Fintype ι]
    (X : PolyRep d) (Y : ι → PolyRep d) (c : ι → ℤ)
    (hrel : TauCeti.SplitK0.of X = ∑ j : ι, c j • TauCeti.SplitK0.of (Y j)) :
    charpolyDelta A t (polyRep_isPolynomialRep X) =
      (∏ j ∈ Finset.univ.filter (fun j ↦ 0 < c j),
          charpolyDelta A t (polyRep_isPolynomialRep (Y j)) ^ (c j).natAbs) /
        (∏ j ∈ Finset.univ.filter (fun j ↦ c j < 0),
          charpolyDelta A t (polyRep_isPolynomialRep (Y j)) ^ (-c j).natAbs) := by
  have hden : (∏ j ∈ Finset.univ.filter (fun j ↦ c j < 0),
      charpolyDelta A t (polyRep_isPolynomialRep (Y j)) ^ (-c j).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero _ (charpolyDelta_ne_zero A t (polyRep_isPolynomialRep (Y j)))
  rw [← charpolyDelta_virtual_eq A t X Y c hrel, mul_div_cancel_right₀ _ hden]

/-- Pointwise quotient formula for `charpolyDelta` at `z : ℂ` when all negative-exponent factors
are nonzero at `z` (`prop:multiplicative-functional`). -/
theorem charpolyDelta_virtual_eval_quotient {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {ι : Type*} [Fintype ι]
    (X : PolyRep d) (Y : ι → PolyRep d) (c : ι → ℤ)
    (hrel : TauCeti.SplitK0.of X = ∑ j : ι, c j • TauCeti.SplitK0.of (Y j))
    (z : ℂ)
    (hz : ∀ j : ι, c j < 0 → (charpolyDelta A t (polyRep_isPolynomialRep (Y j))).eval z ≠ 0) :
    (charpolyDelta A t (polyRep_isPolynomialRep X)).eval z =
      ∏ j : ι, ((charpolyDelta A t (polyRep_isPolynomialRep (Y j))).eval z) ^ c j := by
  have hcross := congrArg (fun P : Polynomial ℂ ↦ P.eval z)
    (charpolyDelta_virtual_eq A t X Y c hrel)
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow] at hcross
  have hden : (∏ j ∈ Finset.univ.filter (fun j : ι ↦ c j < 0),
      ((charpolyDelta A t (polyRep_isPolynomialRep (Y j))).eval z) ^ (-c j).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _ (hz j (Finset.mem_filter.mp hj).2)
  refine mul_right_cancel₀ hden ?_
  rw [hcross]
  exact (prod_zpow_mul_neg_eq_pos c
    (fun j ↦ (charpolyDelta A t (polyRep_isPolynomialRep (Y j))).eval z) hz).symm

/-- Cross-multiplied determinant virtual identity (`prop:multiplicative-functional`,
`eq:det-cross-multiplied`). -/
theorem Delta_virtual_cross {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {ι : Type*} [Fintype ι]
    (X : PolyRep d) (Y : ι → PolyRep d) (c : ι → ℤ)
    (hrel : TauCeti.SplitK0.of X = ∑ j : ι, c j • TauCeti.SplitK0.of (Y j)) :
    Delta A t (polyRep_isPolynomialRep X) *
        ∏ j ∈ Finset.univ.filter (fun j ↦ c j < 0),
          Delta A t (polyRep_isPolynomialRep (Y j)) ^ (-c j).natAbs =
      ∏ j ∈ Finset.univ.filter (fun j ↦ 0 < c j),
        Delta A t (polyRep_isPolynomialRep (Y j)) ^ (c j).natAbs := by
  obtain ⟨Pneg, Ppos, Z, ⟨e⟩, -, -, hnegdim, hposdim⟩ := virtual_exists_iso A t X Y c hrel
  have hdim_iso :
      Module.finrank ℂ ((X ⊞ Pneg) ⊞ Z).obj = Module.finrank ℂ (Ppos ⊞ Z).obj :=
    (FDRep.isoToEquiv ((polyRepProp d).ι.mapIso e)).toLinearEquiv.finrank_eq
  rw [finrank_biprod, finrank_biprod, finrank_biprod, hnegdim, hposdim] at hdim_iso
  have hdim := Nat.add_right_cancel hdim_iso
  have hev := congrArg (fun P : Polynomial ℂ ↦ P.eval 0)
    (charpolyDelta_virtual_eq A t X Y c hrel)
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
    charpolyDelta_eval_zero, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum] at hev
  simp_rw [mul_comm (Module.finrank ℂ _)] at hev
  have hev' : (-1 : ℂ) ^ (Module.finrank ℂ X.obj +
        ∑ j ∈ Finset.univ.filter (fun j ↦ c j < 0), (-c j).natAbs * Module.finrank ℂ (Y j).obj) *
      (Delta A t (polyRep_isPolynomialRep X) *
        ∏ j ∈ Finset.univ.filter (fun j ↦ c j < 0),
          Delta A t (polyRep_isPolynomialRep (Y j)) ^ (-c j).natAbs) =
      (-1 : ℂ) ^ (∑ j ∈ Finset.univ.filter (fun j ↦ 0 < c j),
          (c j).natAbs * Module.finrank ℂ (Y j).obj) *
        ∏ j ∈ Finset.univ.filter (fun j ↦ 0 < c j),
          Delta A t (polyRep_isPolynomialRep (Y j)) ^ (c j).natAbs := by
    rw [pow_add]
    linear_combination hev
  rw [hdim] at hev'
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hev'

/-- Quotient determinant virtual identity when all negative-exponent factors are nonzero
(`prop:multiplicative-functional`, `eq:det-quotient`). -/
theorem Delta_virtual_quotient {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {ι : Type*} [Fintype ι]
    (X : PolyRep d) (Y : ι → PolyRep d) (c : ι → ℤ)
    (hrel : TauCeti.SplitK0.of X = ∑ j : ι, c j • TauCeti.SplitK0.of (Y j))
    (hneg : ∀ j : ι, c j < 0 → Delta A t (polyRep_isPolynomialRep (Y j)) ≠ 0) :
    Delta A t (polyRep_isPolynomialRep X) =
      ∏ j : ι, Delta A t (polyRep_isPolynomialRep (Y j)) ^ c j := by
  have hden : (∏ j ∈ Finset.univ.filter (fun j : ι ↦ c j < 0),
      Delta A t (polyRep_isPolynomialRep (Y j)) ^ (-c j).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _ (hneg j (Finset.mem_filter.mp hj).2)
  refine mul_right_cancel₀ hden ?_
  rw [Delta_virtual_cross A t X Y c hrel]
  exact (prod_zpow_mul_neg_eq_pos c (fun j ↦ Delta A t (polyRep_isPolynomialRep (Y j))) hneg).symm

end MultiplicativeInvariants

end Papers.arxiv_2609_04341
