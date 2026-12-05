module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Oleksandr O. Pypka,
   Mykola M. Semko, "Automorphism Groups of Three-Dimensional Leibniz Algebras: A Complete
   Description", arXiv:2609.24320, https://arxiv.org/abs/2609.24320. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24320.Models
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Automorphism Groups of Non-Nilpotent 3D Leibniz Algebras with 1D Leibniz Kernel

This module formalizes Section 4 (`thm:L7`, `thm:L8`, `cor:L8`, `thm:L9`, `thm:L10`, `thm:L11`) and
the final remark on parameter discrimination in `L₁₀(r)` from `arXiv:2609.24320`, under standard
Lean axioms.

## Main declarations

- `unitScalarMulAct`, `unitSqMulAct`, `semidirectMulEquivOfAct`, `xiSubgroup`,
  `xiSubgroupMulEquiv`, `affSubgroup`, `affSemidirectMulEquiv`: canonical actions of `Fˣ` on
  `Multiplicative F` (`F⁺`), internal semidirect product constructor, and matrix-image subgroup
  builders.
- `matL7`, `xi_L7_mem_iff`, `autL7InternalDirectMulEquiv`, `autL7MulEquiv`: exact matrix
  characterization and decomposition `Aut(L₇) ≃* F⁺ × (F⁺ ⋊ Fˣ)` (`thm:L7`).
- `matL8`, `xi_L8_mem_iff`, `autL8MulEquivOfNotIsSquare`, `equivL8ZeroOfIsSquare`,
  `autL8MulEquivOfIsSquare`: matrix characterization and dichotomy for `L₈(λ)` in characteristic
  `2` (`thm:L8`, `cor:L8`).
- `matL9`, `xi_L9_mem_iff`, `autL9InternalDirectMulEquiv`, `autL9MulEquiv`: matrix
  characterization and decomposition `Aut(L₉) ≃* (F⁺ ⋊ Fˣ) × Fˣ` over an arbitrary field `F`
  (`thm:L9`).
- `matL10`, `xi_L10_mem_iff`, `autL10InternalDirectMulEquiv`, `autL10MulEquiv`, `autL10Congr`,
  `not_leibnizEquiv_L10_of_ne`: matrix characterization and decomposition
  `Aut(L₁₀(r)) ≃* (F⁺ ⋊ Fˣ) × Fˣ` for `r ≠ 0`, isomorphism of `Aut(L₁₀(r))` across nonzero `r`
  (`thm:L10`), and pairwise non-isomorphism of `L₁₀(r)` for distinct nonzero parameters.
- `matL11`, `xi_L11_mem_iff`, `autL11MulEquiv`: matrix characterization and decomposition
  `Aut(L₁₁) ≃* F⁺ ⋊ Fˣ` when `char F ≠ 2` (`thm:L11`).

## Source correspondence

- `automorphism_groups_3d_leibniz.tex`, :
  `matL7`, `xi_L7_mem_iff`, `autL7InternalDirectMulEquiv`, `autL7MulEquiv`.
- `automorphism_groups_3d_leibniz.tex`, ,
  : `matL8`, `xi_L8_mem_iff`, `autL8MulEquivOfNotIsSquare`,
  `equivL8ZeroOfIsSquare`, `autL8MulEquivOfIsSquare`.
- `automorphism_groups_3d_leibniz.tex`, :
  `matL9`, `xi_L9_mem_iff`, `autL9InternalDirectMulEquiv`, `autL9MulEquiv`.
- `automorphism_groups_3d_leibniz.tex`,  and final
  remark: `matL10`, `xi_L10_mem_iff`, `autL10InternalDirectMulEquiv`, `autL10MulEquiv`,
  `autL10Congr`, `not_leibnizEquiv_L10_of_ne`.
- `automorphism_groups_3d_leibniz.tex`, :
  `matL11`, `xi_L11_mem_iff`, `autL11MulEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24320

universe u

/-! ### Shared actions, matrix-subgroup builders, and semidirect product constructor -/

section Helpers

section
variable (F : Type u) [Field F]

/-- Ordinary scalar multiplication action `u • b = u * b` of `Fˣ` on `Multiplicative F` (`F⁺`). -/
def unitScalarMulAct : Fˣ →* MulAut (Multiplicative F) where
  toFun u :=
    { toFun := fun b ↦ Multiplicative.ofAdd ((u : F) * Multiplicative.toAdd b)
      invFun := fun b ↦ Multiplicative.ofAdd (((u⁻¹ : Fˣ) : F) * Multiplicative.toAdd b)
      left_inv := fun b ↦ by
        apply Multiplicative.toAdd.injective
        simp only [Units.val_inv_eq_inv_val, toAdd_ofAdd, ← mul_assoc,
          inv_mul_cancel₀ u.ne_zero, one_mul]
      right_inv := fun b ↦ by
        apply Multiplicative.toAdd.injective
        simp only [Units.val_inv_eq_inv_val, toAdd_ofAdd, ← mul_assoc,
          mul_inv_cancel₀ u.ne_zero, one_mul]
      map_mul' := fun b₁ b₂ ↦ by simp [toAdd_mul, mul_add, ofAdd_add] }
  map_one' := MulEquiv.ext fun b ↦ by simp
  map_mul' u₁ u₂ := MulEquiv.ext fun b ↦ by simp [mul_assoc]

/-- Quadratic scalar action `u • c = u² * c` of `Fˣ` on `Multiplicative F` (`F⁺`). -/
def unitSqMulAct : Fˣ →* MulAut (Multiplicative F) where
  toFun u :=
    { toFun := fun c ↦ Multiplicative.ofAdd ((u : F) ^ 2 * Multiplicative.toAdd c)
      invFun := fun c ↦ Multiplicative.ofAdd (((u⁻¹ : Fˣ) : F) ^ 2 * Multiplicative.toAdd c)
      left_inv := fun c ↦ by
        simp only [Units.val_inv_eq_inv_val, toAdd_ofAdd, ← mul_assoc]
        have hu : (u : F)⁻¹ ^ 2 * (u : F) ^ 2 = 1 := by field_simp
        rw [hu, one_mul, ofAdd_toAdd]
      right_inv := fun c ↦ by
        simp only [Units.val_inv_eq_inv_val, toAdd_ofAdd, ← mul_assoc]
        have hu : (u : F) ^ 2 * (u : F)⁻¹ ^ 2 = 1 := by field_simp
        rw [hu, one_mul, ofAdd_toAdd]
      map_mul' := fun c₁ c₂ ↦ by simp [toAdd_mul, mul_add, ofAdd_add] }
  map_one' := MulEquiv.ext fun c ↦ by simp
  map_mul' u₁ u₂ := MulEquiv.ext fun c ↦ by simp [mul_pow, mul_assoc]

end

variable {F : Type u} [Field F]

/-- Build an external semidirect product isomorphism `(A ⋊[φ] B) ≃* G` from an internal
semidirect product `G = N ⋊ H` and isomorphisms `eN : A ≃* N`, `eH : B ≃* H` intertwining `φ`
with conjugation in `G`. -/
@[expose] noncomputable def semidirectMulEquivOfAct {G A B : Type u} [Group G] [Group A] [Group B]
    {N H : Subgroup G} (_hN : N.Normal) (hdisj : Disjoint N H)
    (hmul : ∀ g : G, ∃ n ∈ N, ∃ h ∈ H, n * h = g) (eN : A ≃* N) (eH : B ≃* H)
    {φ : B →* MulAut A}
    (hact : ∀ (b : B) (a : A), (eN (φ b a) : G) = (eH b : G) * (eN a : G) * (eH b : G)⁻¹) :
    (A ⋊[φ] B) ≃* G := by
  let f : (A ⋊[φ] B) →* G :=
    SemidirectProduct.lift (N.subtype.comp eN.toMonoidHom) (H.subtype.comp eH.toMonoidHom)
      fun b ↦ MonoidHom.ext fun a ↦ hact b a
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have hmul_eq : (eN a₁ : G) * (eH b₁ : G) = (eN a₂ : G) * (eH b₂ : G) := heq
    have hcommon : (((eN a₂)⁻¹ * eN a₁ : N) : G) = (((eH b₂) * (eH b₁)⁻¹ : H) : G) := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      calc (eN a₂ : G)⁻¹ * (eN a₁ : G)
          = (eN a₂ : G)⁻¹ * (((eN a₁ : G) * (eH b₁ : G)) * (eH b₁ : G)⁻¹) := by group
        _ = (eN a₂ : G)⁻¹ * (((eN a₂ : G) * (eH b₂ : G)) * (eH b₁ : G)⁻¹) := by rw [hmul_eq]
        _ = (eH b₂ : G) * (eH b₁ : G)⁻¹ := by group
    have h1 : (((eN a₂)⁻¹ * eN a₁ : N) : G) = 1 :=
      Subgroup.disjoint_def.mp hdisj ((eN a₂)⁻¹ * eN a₁).2 (hcommon ▸ ((eH b₂) * (eH b₁)⁻¹).2)
    have ha : a₁ = a₂ := eN.injective (inv_mul_eq_one.mp (Subtype.ext h1)).symm
    subst ha
    exact congrArg (SemidirectProduct.mk a₁) (eH.injective (Subtype.ext (mul_left_cancel hmul_eq)))
  · intro g; rcases hmul g with ⟨n, hn, h, hh, rfl⟩
    exact ⟨⟨eN.symm ⟨n, hn⟩, eH.symm ⟨h, hh⟩⟩, by simp [f]⟩

@[simp] theorem semidirectMulEquivOfAct_apply {G A B : Type u} [Group G] [Group A] [Group B]
    {N H : Subgroup G} (hN : N.Normal) (hdisj : Disjoint N H)
    (hmul : ∀ g : G, ∃ n ∈ N, ∃ h ∈ H, n * h = g) (eN : A ≃* N) (eH : B ≃* H)
    {φ : B →* MulAut A}
    (hact : ∀ (b : B) (a : A), (eN (φ b a) : G) = (eH b : G) * (eN a : G) * (eH b : G)⁻¹)
    (a : A) (b : B) :
    semidirectMulEquivOfAct hN hdisj hmul eN eH hact (SemidirectProduct.mk a b) =
      (eN a : G) * (eH b : G) := rfl

/-- Compute `(ξ g⁻¹).val` from `(ξ g).val = M` and `M * M_inv = 1`. -/
theorem xi_inv_eq {G : Type u} [Group G] (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F)
    {g : G} {M M_inv : Matrix (Fin 3) (Fin 3) F} (hg : (ξ g).val = M) (hMM : M * M_inv = 1) :
    (ξ g⁻¹).val = M_inv := by
  have hv : (ξ g).val * (ξ g⁻¹).val = 1 := by
    have h : ξ g * ξ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val h
  calc (ξ g⁻¹).val = 1 * (ξ g⁻¹).val := (one_mul _).symm
    _ = (M_inv * M) * (ξ g⁻¹).val := by rw [mul_eq_one_comm.mp hMM]
    _ = M_inv * ((ξ g).val * (ξ g⁻¹).val) := by rw [hg, Matrix.mul_assoc]
    _ = M_inv := by rw [hv, Matrix.mul_one]

/-- Subgroup `{f : G | ∃ a : A, (ξ f).val = mat a}` induced by a homomorphism `ξ : G →* GL 3 F`
and a multiplicative matrix family `mat : A → Matrix (Fin 3) (Fin 3) F`. -/
noncomputable def xiSubgroup {G A : Type u} [Group G] [Group A]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (mat : A → Matrix (Fin 3) (Fin 3) F)
    (h_one : mat 1 = 1) (h_mul : ∀ a b : A, mat (a * b) = mat a * mat b) : Subgroup G where
  carrier := {f | ∃ a : A, (ξ f).val = mat a}
  one_mem' := ⟨1, by rw [map_one, Units.val_one, h_one]⟩
  mul_mem' := by rintro f g ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a * b, by simp [map_mul, ha, hb, h_mul]⟩
  inv_mem' := by
    rintro f ⟨a, ha⟩; exact ⟨a⁻¹, xi_inv_eq ξ ha (by rw [← h_mul, mul_inv_cancel, h_one])⟩

/-- Group isomorphism `A ≃* xiSubgroup ξ mat h_one h_mul`. -/
noncomputable def xiSubgroupMulEquiv {G A : Type u} [Group G] [Group A]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (hξ : Function.Injective ξ)
    (mat : A → Matrix (Fin 3) (Fin 3) F) (h_one : mat 1 = 1)
    (h_mul : ∀ a b : A, mat (a * b) = mat a * mat b) (h_ex : ∀ a : A, ∃ f : G, (ξ f).val = mat a)
    (h_inj : Function.Injective mat) : A ≃* xiSubgroup ξ mat h_one h_mul where
  toFun a := ⟨(h_ex a).choose, a, (h_ex a).choose_spec⟩
  invFun f := f.2.choose
  left_inv a := h_inj ((⟨(h_ex a).choose, a, (h_ex a).choose_spec⟩ :
    xiSubgroup ξ mat h_one h_mul).2.choose_spec.symm.trans (h_ex a).choose_spec)
  right_inv f := Subtype.ext (hξ (Units.ext ((h_ex _).choose_spec.trans f.2.choose_spec.symm)))
  map_mul' a b := Subtype.ext (hξ (Units.ext ((h_ex _).choose_spec.trans
    (by simp [map_mul, (h_ex a).choose_spec, (h_ex b).choose_spec, h_mul]))))

@[simp] theorem xiSubgroupMulEquiv_apply_val {G A : Type u} [Group G] [Group A]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (hξ : Function.Injective ξ)
    (mat : A → Matrix (Fin 3) (Fin 3) F) (h_one : mat 1 = 1)
    (h_mul : ∀ a b : A, mat (a * b) = mat a * mat b) (h_ex : ∀ a : A, ∃ f : G, (ξ f).val = mat a)
    (h_inj : Function.Injective mat) (a : A) :
    (ξ (xiSubgroupMulEquiv ξ hξ mat h_one h_mul h_ex h_inj a : G)).val = mat a :=
  (h_ex a).choose_spec

/-- Subgroup `{g : G | ∃ (b : F) (u : Fˣ), (ξ g).val = mat b (u : F)}` for a two-parameter affine
matrix family `mat b u`. -/
noncomputable def affSubgroup {G : Type u} [Group G]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (mat : F → F → Matrix (Fin 3) (Fin 3) F)
    (h_one : mat 0 1 = 1)
    (h_mul : ∀ b₁ u₁ b₂ u₂ : F, mat b₁ u₁ * mat b₂ u₂ = mat (b₁ + u₁ * b₂) (u₁ * u₂)) :
    Subgroup G where
  carrier := {g | ∃ (b : F) (u : Fˣ), (ξ g).val = mat b (u : F)}
  one_mem' := ⟨0, 1, by simp [h_one]⟩
  mul_mem' := by
    rintro f g ⟨b₁, u₁, hb₁⟩ ⟨b₂, u₂, hb₂⟩
    exact ⟨b₁ + (u₁ : F) * b₂, u₁ * u₂, by simp [map_mul, hb₁, hb₂, h_mul]⟩
  inv_mem' := by
    rintro f ⟨b, u, hb⟩
    refine ⟨-((u⁻¹ : Fˣ) : F) * b, u⁻¹, xi_inv_eq ξ hb ?_⟩
    have h0 : b + (u : F) * (-(u : F)⁻¹ * b) = 0 := by field_simp; ring
    rw [h_mul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ u.ne_zero, h0, h_one]

/-- Normal translation subgroup `N ≅ Multiplicative F` inside `affSubgroup`. -/
noncomputable def affNormSubgroup {G : Type u} [Group G]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (mat : F → F → Matrix (Fin 3) (Fin 3) F)
    (h_one : mat 0 1 = 1)
    (h_mul : ∀ b₁ u₁ b₂ u₂ : F, mat b₁ u₁ * mat b₂ u₂ = mat (b₁ + u₁ * b₂) (u₁ * u₂)) :
    Subgroup (affSubgroup ξ mat h_one h_mul) :=
  xiSubgroup (ξ.comp (affSubgroup ξ mat h_one h_mul).subtype)
    (fun b : Multiplicative F ↦ mat (Multiplicative.toAdd b) 1) h_one
    (fun a b ↦ by rw [h_mul, one_mul, one_mul, toAdd_mul])

/-- Diagonal dilation subgroup `D ≅ Fˣ` inside `affSubgroup`. -/
noncomputable def affDiagSubgroup {G : Type u} [Group G]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (mat : F → F → Matrix (Fin 3) (Fin 3) F)
    (h_one : mat 0 1 = 1)
    (h_mul : ∀ b₁ u₁ b₂ u₂ : F, mat b₁ u₁ * mat b₂ u₂ = mat (b₁ + u₁ * b₂) (u₁ * u₂)) :
    Subgroup (affSubgroup ξ mat h_one h_mul) :=
  xiSubgroup (ξ.comp (affSubgroup ξ mat h_one h_mul).subtype) (fun u : Fˣ ↦ mat 0 (u : F))
    (by rw [Units.val_one, h_one]) (fun a b ↦ by rw [h_mul, mul_zero, add_zero, Units.val_mul])

/-- `affNormSubgroup` is normal in `affSubgroup`. -/
theorem affNormSubgroup_normal {G : Type u} [Group G]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (mat : F → F → Matrix (Fin 3) (Fin 3) F)
    (h_one : mat 0 1 = 1)
    (h_mul : ∀ b₁ u₁ b₂ u₂ : F, mat b₁ u₁ * mat b₂ u₂ = mat (b₁ + u₁ * b₂) (u₁ * u₂)) :
    (affNormSubgroup ξ mat h_one h_mul).Normal where
  conj_mem n hn g := by
    rcases hn with ⟨b, hb⟩; rcases g with ⟨g, b₀, u, hg⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hb
    refine ⟨Multiplicative.ofAdd ((u : F) * Multiplicative.toAdd b), ?_⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_mul, InvMemClass.coe_inv]
    have hginv : (ξ g⁻¹).val = mat (-((u⁻¹ : Fˣ) : F) * b₀) ((u⁻¹ : Fˣ) : F) := by
      refine xi_inv_eq ξ hg ?_
      have h0 : b₀ + (u : F) * (-(u : F)⁻¹ * b₀) = 0 := by field_simp; ring
      rw [h_mul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ u.ne_zero, h0, h_one]
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hg, hb, hginv, h_mul, h_mul,
      Units.val_inv_eq_inv_val, mul_one, mul_inv_cancel₀ u.ne_zero, toAdd_ofAdd]
    congr 1; field_simp; ring

/-- Group isomorphism `Multiplicative F ≃* affNormSubgroup ξ mat h_one h_mul`. -/
noncomputable def affNormMulEquiv {G : Type u} [Group G]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (hξ : Function.Injective ξ)
    (mat : F → F → Matrix (Fin 3) (Fin 3) F) (h_one : mat 0 1 = 1)
    (h_mul : ∀ b₁ u₁ b₂ u₂ : F, mat b₁ u₁ * mat b₂ u₂ = mat (b₁ + u₁ * b₂) (u₁ * u₂))
    (h_ex : ∀ (b : F) (u : Fˣ), ∃ g : G, (ξ g).val = mat b (u : F))
    (h_inj_b : ∀ b₁ b₂ : F, mat b₁ 1 = mat b₂ 1 → b₁ = b₂) :
    Multiplicative F ≃* affNormSubgroup ξ mat h_one h_mul :=
  xiSubgroupMulEquiv (ξ.comp (affSubgroup ξ mat h_one h_mul).subtype)
    (hξ.comp Subtype.val_injective) (fun b : Multiplicative F ↦ mat (Multiplicative.toAdd b) 1)
    h_one (fun a b ↦ by rw [h_mul, one_mul, one_mul, toAdd_mul])
    (fun b ↦ by
      rcases h_ex (Multiplicative.toAdd b) 1 with ⟨g, hg⟩; rw [Units.val_one] at hg
      exact ⟨⟨g, Multiplicative.toAdd b, 1, by rw [Units.val_one]; exact hg⟩, hg⟩)
    (fun b₁ b₂ h ↦ Multiplicative.toAdd.injective (h_inj_b _ _ h))

/-- Group isomorphism `Fˣ ≃* affDiagSubgroup ξ mat h_one h_mul`. -/
noncomputable def affDiagMulEquiv {G : Type u} [Group G]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (hξ : Function.Injective ξ)
    (mat : F → F → Matrix (Fin 3) (Fin 3) F) (h_one : mat 0 1 = 1)
    (h_mul : ∀ b₁ u₁ b₂ u₂ : F, mat b₁ u₁ * mat b₂ u₂ = mat (b₁ + u₁ * b₂) (u₁ * u₂))
    (h_ex : ∀ (b : F) (u : Fˣ), ∃ g : G, (ξ g).val = mat b (u : F))
    (h_inj_u : ∀ u₁ u₂ : Fˣ, mat 0 (u₁ : F) = mat 0 (u₂ : F) → u₁ = u₂) :
    Fˣ ≃* affDiagSubgroup ξ mat h_one h_mul :=
  xiSubgroupMulEquiv (ξ.comp (affSubgroup ξ mat h_one h_mul).subtype)
    (hξ.comp Subtype.val_injective) (fun u : Fˣ ↦ mat 0 (u : F)) (by rw [Units.val_one, h_one])
    (fun a b ↦ by rw [h_mul, mul_zero, add_zero, Units.val_mul])
    (fun u ↦ by rcases h_ex 0 u with ⟨g, hg⟩; exact ⟨⟨g, 0, u, hg⟩, hg⟩) h_inj_u

/-- Construct `(Multiplicative F ⋊[φ] Fˣ) ≃* G` from normal `N ≃* Multiplicative F` and
complement `H ≃* Fˣ` realized by a two-parameter matrix family `mat b u`. -/
noncomputable def semiMulActMulEquiv {G : Type u} [Group G]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (hξ : Function.Injective ξ)
    {N H : Subgroup G} (hN : N.Normal) (eN : Multiplicative F ≃* N) (eH : Fˣ ≃* H)
    {φ : Fˣ →* MulAut (Multiplicative F)} (mat : F → F → Matrix (Fin 3) (Fin 3) F)
    (h_one : mat 0 1 = 1)
    (h_mul : ∀ (b₁ : F) (u₁ : Fˣ) (b₂ : F) (u₂ : Fˣ),
      mat b₁ (u₁ : F) * mat b₂ (u₂ : F) =
        mat (b₁ + Multiplicative.toAdd (φ u₁ (Multiplicative.ofAdd b₂))) ((u₁ * u₂ : Fˣ) : F))
    (heN : ∀ c : Multiplicative F, (ξ (eN c : G)).val = mat (Multiplicative.toAdd c) 1)
    (heH : ∀ u : Fˣ, (ξ (eH u : G)).val = mat 0 (u : F))
    (h_all : ∀ g : G, ∃ (b : F) (u : Fˣ), (ξ g).val = mat b (u : F))
    (h_disj : ∀ (b : F) (u : Fˣ), mat b 1 = mat 0 (u : F) → b = 0) :
    (Multiplicative F ⋊[φ] Fˣ) ≃* G :=
  semidirectMulEquivOfAct hN
    (Subgroup.disjoint_def.mpr fun {g} hn hh ↦ by
      rcases eN.surjective ⟨g, hn⟩ with ⟨c, hc⟩; rcases eH.surjective ⟨g, hh⟩ with ⟨u, hu⟩
      have hcg : (eN c : G) = g := congrArg Subtype.val hc
      have hug : (eH u : G) = g := congrArg Subtype.val hu
      apply hξ; apply Units.ext
      have hb0 : Multiplicative.toAdd c = 0 :=
        h_disj _ u ((heN c).symm.trans (by rw [hcg, ← hug, heH u]))
      rw [← hcg, heN c, hb0, h_one, map_one, Units.val_one])
    (fun g ↦ by
      rcases h_all g with ⟨b, u, hg⟩
      refine ⟨(eN (Multiplicative.ofAdd b)).1, (eN _).2, (eH u).1, (eH u).2, ?_⟩
      apply hξ; apply Units.ext
      rw [map_mul, Units.val_mul, heN, heH, toAdd_ofAdd, hg, ← Units.val_one, h_mul,
        ofAdd_zero, map_one (φ _), toAdd_one, add_zero, one_mul])
    eN eH
    (fun u c ↦ by
      apply hξ; apply Units.ext
      have hinv := xi_inv_eq ξ (heH u) (M_inv := mat 0 ((u⁻¹ : Fˣ) : F)) (by
        rw [h_mul, ofAdd_zero, map_one (φ u), toAdd_one, add_zero, mul_inv_cancel,
          Units.val_one, h_one])
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, heN, heN, heH, hinv, ← Units.val_one,
        h_mul, ofAdd_toAdd, zero_add, mul_one, h_mul, ofAdd_zero, map_one (φ u), toAdd_one,
        add_zero, mul_inv_cancel])

/-- Semidirect product isomorphism `(Multiplicative F ⋊[unitScalarMulAct F] Fˣ) ≃* affSubgroup`. -/
noncomputable def affSemidirectMulEquiv {G : Type u} [Group G]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (hξ : Function.Injective ξ)
    (mat : F → F → Matrix (Fin 3) (Fin 3) F) (h_one : mat 0 1 = 1)
    (h_mul : ∀ b₁ u₁ b₂ u₂ : F, mat b₁ u₁ * mat b₂ u₂ = mat (b₁ + u₁ * b₂) (u₁ * u₂))
    (h_ex : ∀ (b : F) (u : Fˣ), ∃ g : G, (ξ g).val = mat b (u : F))
    (h_inj_b : ∀ b₁ b₂ : F, mat b₁ 1 = mat b₂ 1 → b₁ = b₂)
    (h_inj_u : ∀ u₁ u₂ : Fˣ, mat 0 (u₁ : F) = mat 0 (u₂ : F) → u₁ = u₂)
    (h_disj : ∀ (b : F) (u : Fˣ), mat b 1 = mat 0 (u : F) → b = 0) :
    (Multiplicative F ⋊[unitScalarMulAct F] Fˣ) ≃* affSubgroup ξ mat h_one h_mul :=
  semiMulActMulEquiv (ξ.comp (affSubgroup ξ mat h_one h_mul).subtype)
    (hξ.comp Subtype.val_injective) (affNormSubgroup_normal ξ mat h_one h_mul)
    (affNormMulEquiv ξ hξ mat h_one h_mul h_ex h_inj_b)
    (affDiagMulEquiv ξ hξ mat h_one h_mul h_ex h_inj_u) mat h_one
    (fun b₁ u₁ b₂ u₂ ↦ by simp [h_mul, unitScalarMulAct])
    (fun c ↦ xiSubgroupMulEquiv_apply_val
      (ξ.comp (affSubgroup ξ mat h_one h_mul).subtype) _ _ _ _ _ _ c)
    (fun u ↦ xiSubgroupMulEquiv_apply_val
      (ξ.comp (affSubgroup ξ mat h_one h_mul).subtype) _ _ _ _ _ _ u)
    (fun ⟨_, b, u, hg⟩ ↦ ⟨b, u, hg⟩) h_disj

/-- The `ξ`-matrix of `(b, u)` under `affSemidirectMulEquiv` is `mat b (u : F)`. -/
theorem affSemidirectMulEquiv_val {G : Type u} [Group G]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (hξ : Function.Injective ξ)
    (mat : F → F → Matrix (Fin 3) (Fin 3) F) (h_one : mat 0 1 = 1)
    (h_mul : ∀ b₁ u₁ b₂ u₂ : F, mat b₁ u₁ * mat b₂ u₂ = mat (b₁ + u₁ * b₂) (u₁ * u₂))
    (h_ex : ∀ (b : F) (u : Fˣ), ∃ g : G, (ξ g).val = mat b (u : F))
    (h_inj_b : ∀ b₁ b₂ : F, mat b₁ 1 = mat b₂ 1 → b₁ = b₂)
    (h_inj_u : ∀ u₁ u₂ : Fˣ, mat 0 (u₁ : F) = mat 0 (u₂ : F) → u₁ = u₂)
    (h_disj : ∀ (b : F) (u : Fˣ), mat b 1 = mat 0 (u : F) → b = 0) (b : F) (u : Fˣ) :
    (ξ ((affSemidirectMulEquiv ξ hξ mat h_one h_mul h_ex h_inj_b h_inj_u h_disj
      (SemidirectProduct.mk (Multiplicative.ofAdd b) u)).1 : G)).val = mat b (u : F) := by
  dsimp only [affSemidirectMulEquiv, semiMulActMulEquiv]
  rw [semidirectMulEquivOfAct_apply, Subgroup.coe_mul, map_mul, Units.val_mul]
  have hN : (ξ ((affNormMulEquiv ξ hξ mat h_one h_mul h_ex h_inj_b
      (Multiplicative.ofAdd b)).1 : G)).val = mat b 1 :=
    (xiSubgroupMulEquiv_apply_val (ξ.comp (affSubgroup ξ mat h_one h_mul).subtype)
      _ _ _ _ _ _ (Multiplicative.ofAdd b)).trans (congrArg (mat · 1) (toAdd_ofAdd b))
  have hD : (ξ ((affDiagMulEquiv ξ hξ mat h_one h_mul h_ex h_inj_u u).1 : G)).val =
      mat 0 (u : F) :=
    xiSubgroupMulEquiv_apply_val (ξ.comp (affSubgroup ξ mat h_one h_mul).subtype) _ _ _ _ _ _ u
  rw [hN, hD, h_mul, mul_zero, add_zero, one_mul]

/-- Internal direct product `(C₁ × C₂) ≃* G` for `C₁` realized by `mat b u 1` and `C₂` realized
by `mat 0 1 t`. -/
noncomputable def affDirectDiagInternalMulEquiv {G : Type u} [Group G]
    (ξ : G →* Matrix.GeneralLinearGroup (Fin 3) F) (hξ : Function.Injective ξ)
    {C1 C2 : Subgroup G}
    (e1 : (Multiplicative F ⋊[unitScalarMulAct F] Fˣ) ≃* C1) (e2 : Fˣ ≃* C2)
    (mat : F → F → F → Matrix (Fin 3) (Fin 3) F) (h_one : mat 0 1 1 = 1)
    (h_mul : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : F,
      mat a₁ b₁ c₁ * mat a₂ b₂ c₂ = mat (a₁ + b₁ * a₂) (b₁ * b₂) (c₁ * c₂))
    (hC1 : ∀ g ∈ C1, ∃ (b : F) (u : Fˣ), (ξ g).val = mat b (u : F) 1)
    (hC2 : ∀ g ∈ C2, ∃ t : Fˣ, (ξ g).val = mat 0 1 (t : F))
    (he1 : ∀ (b : F) (u : Fˣ),
      (ξ (e1 (SemidirectProduct.mk (Multiplicative.ofAdd b) u) : G)).val = mat b (u : F) 1)
    (he2 : ∀ t : Fˣ, (ξ (e2 t : G)).val = mat 0 1 (t : F))
    (h_all : ∀ g : G, ∃ (a : F) (u t : Fˣ), (ξ g).val = mat a (u : F) (t : F))
    (h_disj : ∀ (b : F) (u t : Fˣ), mat b (u : F) 1 = mat 0 1 (t : F) → (t : F) = 1) :
    (C1 × C2) ≃* G :=
  (internalDirectMulEquiv
    (fun a ha k hk ↦ by
      rcases hC1 a ha with ⟨b, u, ha'⟩; rcases hC2 k hk with ⟨t, hk'⟩
      apply hξ; apply Units.ext
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ha', hk', h_mul, h_mul]; simp)
    (Subgroup.disjoint_def.mpr fun {g} hg1 hg2 ↦ by
      rcases hC1 g hg1 with ⟨b, u, hu⟩; rcases hC2 g hg2 with ⟨t, ht⟩
      apply hξ; apply Units.ext
      rw [ht, map_one, Units.val_one, h_disj b u t (hu.symm.trans ht), h_one])
    (fun g ↦ by
      rcases h_all g with ⟨a, u, t, hg⟩
      refine ⟨(e1 (SemidirectProduct.mk (Multiplicative.ofAdd a) u)).1, (e1 _).2,
        (e2 t).1, (e2 t).2, ?_⟩
      apply hξ; apply Units.ext
      rw [map_mul, Units.val_mul, he1, he2, hg, h_mul]; simp) : (C1 × C2) ≃* G)

private theorem hlie_entry {c₁ c₂ : Fin 3 → Fin 3 → Fin 3 → F} {M : Matrix (Fin 3) (Fin 3) F}
    (hlie : ∀ i j : Fin 3, ⁅(⟨M.col i⟩ : Leibniz3 F c₂), (⟨M.col j⟩ : Leibniz3 F c₂)⁆ =
      Leibniz3.mk (Matrix.mulVec M (fun k ↦ c₁ i j k))) (i j m : Fin 3) :
    ∑ p : Fin 3, ∑ q : Fin 3, M p i * M q j * c₂ p q m =
      M m 0 * c₁ i j 0 + M m 1 * c₁ i j 1 + M m 2 * c₁ i j 2 := by
  simpa [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Matrix.col_apply, Fin.sum_univ_three]
    using congrArg (fun v ↦ v.vec m) (hlie i j)

end Helpers

/-! ### The Leibniz algebra `L₇` (`thm:L7`) -/

section L7Section

variable {F : Type u} [Field F]

@[simp] private theorem cL7_zero (i j : Fin 3) : cL7 F i j 0 = 0 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] private theorem cL7_one (i j : Fin 3) :
    cL7 F i j 1 = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] private theorem cL7_two (i j : Fin 3) :
    cL7 F i j 2 = if i = 0 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Canonical matrix form `![![1, 0, 0], ![α₂, β₂, 0], ![α₃, 0, 1]]` for `Ξ(Aut(L₇))`. -/
def matL7 (α₂ β₂ α₃ : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![1, 0, 0], ![α₂, β₂, 0], ![α₃, 0, 1]]

@[simp] theorem matL7_one : matL7 (0 : F) 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL7]

@[simp] theorem matL7_mul (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    matL7 a₁ b₁ c₁ * matL7 a₂ b₂ c₂ = matL7 (a₁ + b₁ * a₂) (b₁ * b₂) (c₁ + c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL7, Matrix.mul_apply, Fin.sum_univ_three]

/-- Exact matrix characterization of `Ξ(Aut(L₇))` (`thm:L7`). -/
theorem xi_L7_mem_iff (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L7 F) (L7 F),
      (Leibniz3.xi (cL7 F) (hjacL7 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      ∃ (α₂ β₂ α₃ : F), β₂ ≠ 0 ∧ M = matL7 α₂ β₂ α₃ := by
  rw [Leibniz3.xi_mem_iff]; constructor
  · rintro ⟨hdet, hlie⟩
    have h02 : M 0 2 = 0 := mul_self_eq_zero.mp (by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrArg (fun v : L7 F ↦ v.vec 2) (hlie 2 2))
    have h01 : M 0 1 = 0 := mul_self_eq_zero.mp (by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrArg (fun v : L7 F ↦ v.vec 2) (hlie 1 1))
    have e02_1 : M 0 0 * M 1 2 - M 1 0 * M 0 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using
        congrArg (fun v : L7 F ↦ v.vec 1) (hlie 0 2)
    have hdet' : M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) ≠ 0 := by
      rw [Matrix.det_fin_three, h01, h02] at hdet; convert hdet using 1; ring
    have h12 : M 1 2 = 0 := by
      rw [h02, mul_zero, sub_zero] at e02_1
      exact (mul_eq_zero.mp e02_1).resolve_left (left_ne_zero_of_mul hdet')
    have hdet'' : M 0 0 * M 1 1 * M 2 2 ≠ 0 := by
      rw [Matrix.det_fin_three, h01, h02, h12] at hdet; convert hdet using 1; ring
    have h11_ne : M 1 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hdet'')
    have h00 : M 0 0 = 1 := by
      have h := hlie_entry hlie 1 0 1
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL7_zero, cL7_one, cL7_two,
        and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
      rw [h01] at h; have h' : M 1 1 * M 0 0 = M 1 1 * 1 := by linear_combination (norm := ring) -h
      exact mul_left_cancel₀ h11_ne h'
    have h21 : M 2 1 = 0 := by
      have h := hlie_entry hlie 1 0 2
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL7_zero, cL7_one, cL7_two,
        and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
      rw [h01] at h; linear_combination (norm := ring) h
    have h22 : M 2 2 = 1 := by
      have h := hlie_entry hlie 0 0 2
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL7_zero, cL7_one, cL7_two,
        and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
      rw [h00] at h; linear_combination (norm := ring) -h
    refine ⟨M 1 0, M 1 1, M 2 0, h11_ne, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [matL7, h00, h01, h02, h12, h21, h22]
  · rintro ⟨α₂, β₂, α₃, hβ₂, rfl⟩
    refine ⟨by simp [Matrix.det_fin_three, matL7, hβ₂], fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
      simp [matL7, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

variable (F) in
/-- Direct factor `C₁ ≅ F⁺` of `Aut(L₇)` with matrices `matL7 0 1 c`. -/
noncomputable def subC1L7 : Subgroup (LeibnizEquiv F (L7 F) (L7 F)) :=
  xiSubgroup (Leibniz3.xi (cL7 F) (hjacL7 F))
    (fun c : Multiplicative F ↦ matL7 0 1 (Multiplicative.toAdd c)) (by simp) (by simp [toAdd_mul])

variable (F) in
/-- Direct factor `C₂ ≅ F⁺ ⋊ Fˣ` of `Aut(L₇)` with matrices `matL7 b u 0`. -/
noncomputable def subC2L7 : Subgroup (LeibnizEquiv F (L7 F) (L7 F)) :=
  affSubgroup (Leibniz3.xi (cL7 F) (hjacL7 F)) (fun b u ↦ matL7 b u 0) (by simp) (by simp)

variable (F) in
/-- Isomorphism `Multiplicative F ≃* subC1L7 F`. -/
noncomputable def equivSubC1L7 : Multiplicative F ≃* subC1L7 F :=
  xiSubgroupMulEquiv (Leibniz3.xi (cL7 F) (hjacL7 F)) (Leibniz3.xi_injective _ _)
    (fun c : Multiplicative F ↦ matL7 0 1 (Multiplicative.toAdd c)) (by simp) (by simp [toAdd_mul])
    (fun c ↦ (xi_L7_mem_iff _).mpr ⟨0, 1, Multiplicative.toAdd c, one_ne_zero, rfl⟩)
    (fun c₁ c₂ h ↦ Multiplicative.toAdd.injective (by simpa [matL7] using congrFun₂ h 2 0))

variable (F) in
/-- Semidirect product isomorphism `(Multiplicative F ⋊[unitScalarMulAct F] Fˣ) ≃* subC2L7 F`. -/
noncomputable def equivSubC2L7 :
    (Multiplicative F ⋊[unitScalarMulAct F] Fˣ) ≃* subC2L7 F :=
  affSemidirectMulEquiv (Leibniz3.xi (cL7 F) (hjacL7 F)) (Leibniz3.xi_injective _ _)
    (fun b u ↦ matL7 b u 0) (by simp) (by simp)
    (fun b u ↦ (xi_L7_mem_iff _).mpr ⟨b, (u : F), 0, u.ne_zero, rfl⟩)
    (fun b₁ b₂ h ↦ by simpa [matL7] using congrFun₂ h 1 0)
    (fun u₁ u₂ h ↦ Units.ext (by simpa [matL7] using congrFun₂ h 1 1))
    (fun b u h ↦ by simpa [matL7] using congrFun₂ h 1 0)

@[simp] theorem equivSubC1L7_apply_val (c : Multiplicative F) :
    (Leibniz3.xi (cL7 F) (hjacL7 F) (equivSubC1L7 F c : LeibnizEquiv F (L7 F) (L7 F)) :
      Matrix.GeneralLinearGroup (Fin 3) F).val = matL7 0 1 (Multiplicative.toAdd c) :=
  xiSubgroupMulEquiv_apply_val _ _ _ _ _ _ _ c

theorem equivSubC2L7_apply_val (b : F) (u : Fˣ) :
    (Leibniz3.xi (cL7 F) (hjacL7 F)
      (equivSubC2L7 F (SemidirectProduct.mk (Multiplicative.ofAdd b) u) :
        LeibnizEquiv F (L7 F) (L7 F)) :
      Matrix.GeneralLinearGroup (Fin 3) F).val = matL7 b (u : F) 0 :=
  affSemidirectMulEquiv_val _ _ _ _ _ _ _ _ _ b u

variable (F) in
/-- Internal direct product decomposition `subC1L7 F × subC2L7 F ≃* Aut(L₇)` (`thm:L7`). -/
noncomputable def autL7InternalDirectMulEquiv :
    (subC1L7 F × subC2L7 F) ≃* LeibnizEquiv F (L7 F) (L7 F) :=
  (internalDirectMulEquiv
    (fun a ⟨c, hc⟩ k ⟨b, u, hk⟩ ↦ by
      apply Leibniz3.xi_injective (cL7 F) (hjacL7 F); apply Units.ext
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hc, hk, matL7_mul, matL7_mul]
      simp [add_comm])
    (Subgroup.disjoint_def.mpr fun {g} ⟨c, hc⟩ ⟨b, u, hu⟩ ↦ by
      apply Leibniz3.xi_injective (cL7 F) (hjacL7 F); apply Units.ext
      dsimp only at hc hu
      have hc0 : Multiplicative.toAdd c = 0 := by
        simpa [matL7] using congrFun₂ (hc.symm.trans hu) 2 0
      rw [hc, hc0, matL7_one, map_one, Units.val_one])
    (fun g ↦ by
      rcases (xi_L7_mem_iff _).mp ⟨g, rfl⟩ with ⟨α₂, β₂, α₃, hβ₂, hg⟩
      let u : Fˣ := Units.mk0 β₂ hβ₂
      refine ⟨(equivSubC1L7 F (Multiplicative.ofAdd α₃)).1, (equivSubC1L7 F _).2,
        (equivSubC2L7 F (SemidirectProduct.mk (Multiplicative.ofAdd α₂) u)).1,
        (equivSubC2L7 F _).2, ?_⟩
      apply Leibniz3.xi_injective (cL7 F) (hjacL7 F); apply Units.ext
      rw [map_mul, Units.val_mul, equivSubC1L7_apply_val, equivSubC2L7_apply_val, hg, matL7_mul]
      simp [u]) : (subC1L7 F × subC2L7 F) ≃* LeibnizEquiv F (L7 F) (L7 F))

variable (F) in
/-- Complete group isomorphism `(F⁺ × (F⁺ ⋊ Fˣ)) ≃* Aut(L₇)` (`thm:L7`). -/
noncomputable def autL7MulEquiv :
    (Multiplicative F × (Multiplicative F ⋊[unitScalarMulAct F] Fˣ)) ≃*
      LeibnizEquiv F (L7 F) (L7 F) :=
  (MulEquiv.prodCongr (equivSubC1L7 F) (equivSubC2L7 F)).trans (autL7InternalDirectMulEquiv F)

end L7Section

/-! ### The characteristic-two algebra `L₈(λ)` (`thm:L8`, `cor:L8`) -/

section L8Section

variable {F : Type u} [Field F]

@[simp] private theorem cL8_zero (lam : F) (i j : Fin 3) : cL8 lam i j 0 = 0 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] private theorem cL8_one (lam : F) (i j : Fin 3) :
    cL8 lam i j 1 = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] private theorem cL8_two (lam : F) (i j : Fin 3) :
    cL8 lam i j 2 = if i = 0 ∧ j = 0 then lam else if i = 1 ∧ j = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Canonical matrix form `![![1, 0, 0], ![α₂, β₂, 0], ![α₃, α₂ * β₂, β₂ ^ 2]]` for
`Ξ(Aut(L₈(λ)))` in characteristic `2`. -/
def matL8 (α₂ β₂ α₃ : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![1, 0, 0], ![α₂, β₂, 0], ![α₃, α₂ * β₂, β₂ ^ 2]]

@[simp] theorem matL8_one : matL8 (0 : F) 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL8]

@[simp] theorem matL8_zero_mul (u₁ c₁ u₂ c₂ : F) :
    matL8 0 u₁ c₁ * matL8 0 u₂ c₂ = matL8 0 (u₁ * u₂) (c₁ + u₁ ^ 2 * c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL8, Matrix.mul_apply, Fin.sum_univ_three, mul_pow]

/-- Exact matrix characterization of `Ξ(Aut(L₈(λ)))` in characteristic `2` (`thm:L8`). -/
theorem xi_L8_mem_iff [CharP F 2] (lam : F) (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L8 F lam) (L8 F lam),
      (Leibniz3.xi (cL8 lam) (hjacL8 lam) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      ∃ (α₂ β₂ α₃ : F), β₂ ≠ 0 ∧ α₂ ^ 2 = lam * (β₂ ^ 2 - 1) ∧ M = matL8 α₂ β₂ α₃ := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [Leibniz3.xi_mem_iff]; constructor
  · rintro ⟨hdet, hlie⟩
    have e01_0 : M 0 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        (congrArg (fun v : L8 F lam ↦ v.vec 0) (hlie 0 1)).symm
    have e02_1 : M 0 0 * M 1 2 + M 1 0 * M 0 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrArg (fun v : L8 F lam ↦ v.vec 1) (hlie 0 2)
    have e12_1 : M 1 1 * M 0 2 = 0 := by
      have h : M 0 1 * M 1 2 + M 1 1 * M 0 2 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congrArg (fun v : L8 F lam ↦ v.vec 1) (hlie 1 2)
      rwa [e01_0, zero_mul, zero_add] at h
    have e12_2 : M 1 1 * M 1 2 = 0 := by
      have h : M 0 1 * M 0 2 * lam + M 1 1 * M 1 2 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congrArg (fun v : L8 F lam ↦ v.vec 2) (hlie 1 2)
      rwa [e01_0, zero_mul, zero_mul, zero_add] at h
    have h11_ne : M 1 1 ≠ 0 := by
      intro h11; apply hdet; rw [Matrix.det_fin_three, e01_0, h11]
      linear_combination (norm := ring) M 2 1 * e02_1 - M 0 0 * M 1 2 * M 2 1 * h2
    have h02 : M 0 2 = 0 := (mul_eq_zero.mp e12_1).resolve_left h11_ne
    have h12 : M 1 2 = 0 := (mul_eq_zero.mp e12_2).resolve_left h11_ne
    have e01_1 : M 0 0 * M 1 1 + M 1 0 * M 0 1 = M 1 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrArg (fun v : L8 F lam ↦ v.vec 1) (hlie 0 1)
    have h00 : M 0 0 = 1 := by
      rw [e01_0, mul_zero, add_zero] at e01_1
      exact mul_right_cancel₀ h11_ne (e01_1.trans (one_mul _).symm)
    have h21 : M 2 1 = M 1 0 * M 1 1 := by
      have h : M 0 0 * M 0 1 * lam + M 1 0 * M 1 1 = M 2 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congrArg (fun v : L8 F lam ↦ v.vec 2) (hlie 0 1)
      rw [e01_0, mul_zero, zero_mul, zero_add] at h; exact h.symm
    have h22 : M 2 2 = M 1 1 ^ 2 := by
      have h : M 0 1 * M 0 1 * lam + M 1 1 * M 1 1 = M 2 2 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congrArg (fun v : L8 F lam ↦ v.vec 2) (hlie 1 1)
      rw [e01_0, zero_mul, zero_mul, zero_add] at h; linear_combination (norm := ring) -h
    have hcond : M 1 0 ^ 2 = lam * (M 1 1 ^ 2 - 1) := by
      have h : M 0 0 * M 0 0 * lam + M 1 0 * M 1 0 = M 2 2 * lam := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congrArg (fun v : L8 F lam ↦ v.vec 2) (hlie 0 0)
      rw [h00, h22] at h; linear_combination (norm := ring) h
    refine ⟨M 1 0, M 1 1, M 2 0, h11_ne, hcond, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [matL8, h00, e01_0, h02, h12, h21, h22]
  · rintro ⟨α₂, β₂, α₃, hβ₂, hcond, rfl⟩
    refine ⟨by simp [Matrix.det_fin_three, matL8, hβ₂], fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
      simp [matL8, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · linear_combination (norm := ring) α₂ * h2
    · linear_combination (norm := ring) hcond
    · ring
    · ring

/-- When `λ` is not a square in `F` (`char F = 2`), `Aut(L₈(λ)) ≃* Multiplicative F`
(`cor:L8`, part 1). -/
noncomputable def autL8MulEquivOfNotIsSquare [CharP F 2] {lam : F} (hlam : ¬ IsSquare lam) :
    Multiplicative F ≃* LeibnizEquiv F (L8 F lam) (L8 F lam) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hex : ∀ c : Multiplicative F, ∃ f : LeibnizEquiv F (L8 F lam) (L8 F lam),
      (Leibniz3.xi (cL8 lam) (hjacL8 lam) f : Matrix.GeneralLinearGroup (Fin 3) F).val =
        matL8 0 1 (Multiplicative.toAdd c) := fun c ↦
    (xi_L8_mem_iff lam (matL8 0 1 (Multiplicative.toAdd c))).mpr
      ⟨0, 1, Multiplicative.toAdd c, one_ne_zero, by ring, rfl⟩
  let toF (c : Multiplicative F) : LeibnizEquiv F (L8 F lam) (L8 F lam) := (hex c).choose
  refine
    { toFun := toF
      invFun := fun f ↦ Multiplicative.ofAdd
        ((Leibniz3.xi (cL8 lam) (hjacL8 lam) f : Matrix.GeneralLinearGroup (Fin 3) F).val 2 0)
      left_inv := fun c ↦ by dsimp only; rw [(hex c).choose_spec]; simp [matL8]
      right_inv := fun f ↦ by
        rcases (xi_L8_mem_iff lam _).mp ⟨f, rfl⟩ with ⟨α₂, β₂, α₃, hβ₂, hcond, hf⟩
        have hβ1 : β₂ = 1 := by
          by_contra hne
          have hsub : β₂ - 1 ≠ 0 := sub_ne_zero.mpr hne
          apply hlam; refine ⟨α₂ / (β₂ - 1), ?_⟩
          have hsq : β₂ ^ 2 - 1 = (β₂ - 1) ^ 2 := by
            linear_combination (norm := ring) (β₂ - 1) * h2
          have hdiv : (α₂ / (β₂ - 1)) ^ 2 = lam := by
            rw [div_pow, div_eq_iff (pow_ne_zero 2 hsub), ← hsq, hcond]
          simpa [sq] using hdiv.symm
        have hα0 : α₂ = 0 := by
          rw [hβ1, one_pow, sub_self, mul_zero] at hcond; exact sq_eq_zero_iff.mp hcond
        have h20 :
            (Leibniz3.xi (cL8 lam) (hjacL8 lam) f : Matrix.GeneralLinearGroup (Fin 3) F).val 2 0 =
              α₃ := by simpa [matL8] using congrFun₂ hf 2 0
        apply Leibniz3.xi_injective (cL8 lam) (hjacL8 lam); apply Units.ext
        rw [(hex _).choose_spec, toAdd_ofAdd, h20, hf, hβ1, hα0]
      map_mul' := fun c₁ c₂ ↦ by
        apply Leibniz3.xi_injective (cL8 lam) (hjacL8 lam); apply Units.ext
        rw [map_mul, Units.val_mul, (hex (c₁ * c₂)).choose_spec, (hex c₁).choose_spec,
          (hex c₂).choose_spec, matL8_zero_mul]
        simp [toAdd_mul] }

/-- Explicit isomorphism `L₈(λ) ≃ L₈(0)` in characteristic `2` when `λ` is a square
(`cor:L8`, part 2). -/
noncomputable def equivL8ZeroOfIsSquare [CharP F 2] {lam : F} (hlam : IsSquare lam) :
    LeibnizEquiv F (L8 F lam) (L8 F 0) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let t : F := hlam.choose
  have hzero : (t * t + t ^ 2) / (1 : F) ^ 2 = 0 := by
    have hnum : t * t + t ^ 2 = 0 := by linear_combination (norm := ring) t ^ 2 * h2
    rw [hnum, zero_div]
  exact hlam.choose_spec.symm ▸ hzero ▸ equivL8Param (t * t) t one_ne_zero

/-- Existence of an isomorphism `L₈(λ) ≃ L₈(0)` in characteristic `2` when `λ` is a square
(`cor:L8`, part 2). -/
theorem nonempty_equivL8ZeroOfIsSquare [CharP F 2] {lam : F} (hlam : IsSquare lam) :
    Nonempty (LeibnizEquiv F (L8 F lam) (L8 F 0)) :=
  ⟨equivL8ZeroOfIsSquare hlam⟩

variable (F) in
/-- Normal subgroup `C ≅ F⁺` of `Aut(L₈(0))` with matrices `matL8 0 1 c`. -/
noncomputable def subCL8Zero [CharP F 2] :
    Subgroup (LeibnizEquiv F (L8 F 0) (L8 F 0)) :=
  xiSubgroup (Leibniz3.xi (cL8 (0 : F)) (hjacL8 (0 : F)))
    (fun c : Multiplicative F ↦ matL8 0 1 (Multiplicative.toAdd c))
    (by simp) (fun a b ↦ by simp [toAdd_mul])

variable (F) in
/-- Complement subgroup `D ≅ Fˣ` of `Aut(L₈(0))` with matrices `matL8 0 u 0`. -/
noncomputable def subDL8Zero [CharP F 2] :
    Subgroup (LeibnizEquiv F (L8 F 0) (L8 F 0)) :=
  xiSubgroup (Leibniz3.xi (cL8 (0 : F)) (hjacL8 (0 : F)))
    (fun u : Fˣ ↦ matL8 0 (u : F) 0) (by simp) (fun a b ↦ by simp)

variable (F) in
/-- `subCL8Zero F` is normal in `Aut(L₈(0))`. -/
theorem subCL8Zero_normal [CharP F 2] : (subCL8Zero F).Normal where
  conj_mem n hn g := by
    rcases hn with ⟨c, hc⟩
    rcases (xi_L8_mem_iff (0 : F) _).mp ⟨g, rfl⟩ with ⟨α₂, β₂, α₃, hβ₂, hcond, hg⟩
    have hα₂ : α₂ = 0 := by rw [zero_mul] at hcond; exact sq_eq_zero_iff.mp hcond
    rw [hα₂] at hg
    refine ⟨Multiplicative.ofAdd (β₂ ^ 2 * Multiplicative.toAdd c), ?_⟩
    dsimp only
    have hginv := xi_inv_eq (Leibniz3.xi (cL8 (0 : F)) (hjacL8 (0 : F))) hg (by
      have h1 : α₃ + β₂ ^ 2 * (-α₃ / β₂ ^ 2) = 0 := by field_simp; ring
      rw [matL8_zero_mul, h1, mul_inv_cancel₀ hβ₂, matL8_one])
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hg, hc, hginv, matL8_zero_mul,
      matL8_zero_mul]
    congr 1; · field_simp
    · simp only [toAdd_ofAdd]; field_simp; ring

variable (F) in
/-- Group isomorphism `Multiplicative F ≃* subCL8Zero F` in characteristic `2`. -/
noncomputable def equivSubCL8Zero [CharP F 2] : Multiplicative F ≃* subCL8Zero F :=
  xiSubgroupMulEquiv (Leibniz3.xi (cL8 (0 : F)) (hjacL8 (0 : F))) (Leibniz3.xi_injective _ _)
    (fun c : Multiplicative F ↦ matL8 0 1 (Multiplicative.toAdd c))
    (by simp) (fun a b ↦ by simp [toAdd_mul])
    (fun c ↦
      (xi_L8_mem_iff (0 : F) _).mpr ⟨0, 1, Multiplicative.toAdd c, one_ne_zero, by ring, rfl⟩)
    (fun c₁ c₂ h ↦ Multiplicative.toAdd.injective (by simpa [matL8] using congrFun₂ h 2 0))

variable (F) in
/-- Group isomorphism `Fˣ ≃* subDL8Zero F` in characteristic `2`. -/
noncomputable def equivSubDL8Zero [CharP F 2] : Fˣ ≃* subDL8Zero F :=
  xiSubgroupMulEquiv (Leibniz3.xi (cL8 (0 : F)) (hjacL8 (0 : F))) (Leibniz3.xi_injective _ _)
    (fun u : Fˣ ↦ matL8 0 (u : F) 0) (by simp) (fun a b ↦ by simp)
    (fun u ↦ (xi_L8_mem_iff (0 : F) _).mpr ⟨0, (u : F), 0, u.ne_zero, by ring, rfl⟩)
    (fun u₁ u₂ h ↦ Units.ext (by simpa [matL8] using congrFun₂ h 1 1))

@[simp] theorem equivSubCL8Zero_apply_val [CharP F 2] (c : Multiplicative F) :
    (Leibniz3.xi (cL8 (0 : F)) (hjacL8 (0 : F))
      (equivSubCL8Zero F c : LeibnizEquiv F (L8 F 0) (L8 F 0)) :
      Matrix.GeneralLinearGroup (Fin 3) F).val = matL8 0 1 (Multiplicative.toAdd c) :=
  xiSubgroupMulEquiv_apply_val _ _ _ _ _ _ _ c

@[simp] theorem equivSubDL8Zero_apply_val [CharP F 2] (u : Fˣ) :
    (Leibniz3.xi (cL8 (0 : F)) (hjacL8 (0 : F))
      (equivSubDL8Zero F u : LeibnizEquiv F (L8 F 0) (L8 F 0)) :
      Matrix.GeneralLinearGroup (Fin 3) F).val = matL8 0 (u : F) 0 :=
  xiSubgroupMulEquiv_apply_val _ _ _ _ _ _ _ u

variable (F) in
/-- Semidirect product isomorphism `(Multiplicative F ⋊[unitSqMulAct F] Fˣ) ≃* Aut(L₈(0))`
in characteristic `2` (`cor:L8`, part 2). -/
noncomputable def autL8ZeroMulEquiv [CharP F 2] :
    (Multiplicative F ⋊[unitSqMulAct F] Fˣ) ≃* LeibnizEquiv F (L8 F 0) (L8 F 0) :=
  semiMulActMulEquiv (Leibniz3.xi (cL8 (0 : F)) (hjacL8 (0 : F))) (Leibniz3.xi_injective _ _)
    (subCL8Zero_normal F) (equivSubCL8Zero F) (equivSubDL8Zero F)
    (fun b u ↦ matL8 0 u b) (by simp)
    (fun b₁ u₁ b₂ u₂ ↦ by simp [unitSqMulAct, Units.val_mul])
    (equivSubCL8Zero_apply_val) (equivSubDL8Zero_apply_val)
    (fun g ↦ by
      rcases (xi_L8_mem_iff (0 : F) _).mp ⟨g, rfl⟩ with ⟨α₂, β₂, α₃, hβ₂, hcond, hg⟩
      have hα₂ : α₂ = 0 := by rw [zero_mul] at hcond; exact sq_eq_zero_iff.mp hcond
      exact ⟨α₃, Units.mk0 β₂ hβ₂, by simpa [hα₂] using hg⟩)
    (fun b u h ↦ by simpa [matL8] using congrFun₂ h 2 0)

/-- Normal subgroup `C ≅ F⁺` of `Aut(L₈(λ))` when `λ` is a square in characteristic `2`
(`cor:L8`, part 2). -/
noncomputable def subCL8OfIsSquare [CharP F 2] {lam : F} (hlam : IsSquare lam) :
    Subgroup (LeibnizEquiv F (L8 F lam) (L8 F lam)) :=
  Subgroup.map (autCongr (equivL8ZeroOfIsSquare hlam)).symm.toMonoidHom (subCL8Zero F)

/-- Complement subgroup `D ≅ Fˣ` of `Aut(L₈(λ))` when `λ` is a square in characteristic `2`
(`cor:L8`, part 2). -/
noncomputable def subDL8OfIsSquare [CharP F 2] {lam : F} (hlam : IsSquare lam) :
    Subgroup (LeibnizEquiv F (L8 F lam) (L8 F lam)) :=
  Subgroup.map (autCongr (equivL8ZeroOfIsSquare hlam)).symm.toMonoidHom (subDL8Zero F)

/-- `subCL8OfIsSquare hlam` is normal in `Aut(L₈(λ))` (`cor:L8`, part 2). -/
theorem subCL8OfIsSquare_normal [CharP F 2] {lam : F} (hlam : IsSquare lam) :
    (subCL8OfIsSquare hlam).Normal :=
  Subgroup.Normal.map (subCL8Zero_normal F)
    (autCongr (equivL8ZeroOfIsSquare hlam)).symm.toMonoidHom
    (autCongr (equivL8ZeroOfIsSquare hlam)).symm.surjective

/-- Semidirect product isomorphism `(Multiplicative F ⋊[unitSqMulAct F] Fˣ) ≃* Aut(L₈(λ))`
when `λ` is a square in characteristic `2` (`cor:L8`, part 2). -/
noncomputable def autL8MulEquivOfIsSquare [CharP F 2] {lam : F} (hlam : IsSquare lam) :
    (Multiplicative F ⋊[unitSqMulAct F] Fˣ) ≃* LeibnizEquiv F (L8 F lam) (L8 F lam) :=
  (autL8ZeroMulEquiv F).trans (autCongr (equivL8ZeroOfIsSquare hlam)).symm

end L8Section

/-! ### The Leibniz algebra `L₉` (`thm:L9`) -/

section L9Section

variable {F : Type u} [Field F]

@[simp] private theorem cL9_zero (i j : Fin 3) : cL9 F i j 0 = 0 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] private theorem cL9_one (i j : Fin 3) : cL9 F i j 1 = 0 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] private theorem cL9_two (i j : Fin 3) :
    cL9 F i j 2 = if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Canonical matrix form `![![1, 0, 0], ![α₂, β₂, 0], ![γ₃ - 1, 0, γ₃]]` for `Ξ(Aut(L₉))`. -/
def matL9 (α₂ β₂ γ₃ : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![1, 0, 0], ![α₂, β₂, 0], ![γ₃ - 1, 0, γ₃]]

@[simp] theorem matL9_one : matL9 (0 : F) 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL9]

@[simp] theorem matL9_mul (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    matL9 a₁ b₁ c₁ * matL9 a₂ b₂ c₂ = matL9 (a₁ + b₁ * a₂) (b₁ * b₂) (c₁ * c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL9, Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- Exact matrix characterization of `Ξ(Aut(L₉))` over an arbitrary field `F` (`thm:L9`). -/
theorem xi_L9_mem_iff (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L9 F) (L9 F),
      (Leibniz3.xi (cL9 F) (hjacL9 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      ∃ (α₂ β₂ γ₃ : F), β₂ ≠ 0 ∧ γ₃ ≠ 0 ∧ M = matL9 α₂ β₂ γ₃ := by
  rw [Leibniz3.xi_mem_iff]; constructor
  · rintro ⟨hdet, hlie⟩
    have h12 : M 1 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        (congrArg (fun v : L9 F ↦ v.vec 1) (hlie 0 2)).symm
    have h012 (i : Fin 3) : M 0 i * (M 0 1 + M 2 1) = 0 := by
      have h := hlie_entry hlie i 1 2
      fin_cases i <;>
        (simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL9_zero, cL9_one, cL9_two,
           and_self, and_false, false_and, or_true, or_false, ↓reduceIte, mul_zero,
           add_zero] at h;
         linear_combination (norm := ring) h)
    have hsum1 : M 0 1 + M 2 1 = 0 := by
      by_contra hsum1_ne
      have h00 : M 0 0 = 0 := (mul_eq_zero.mp (h012 0)).resolve_right hsum1_ne
      have h01 : M 0 1 = 0 := (mul_eq_zero.mp (h012 1)).resolve_right hsum1_ne
      have h02 : M 0 2 = 0 := (mul_eq_zero.mp (h012 2)).resolve_right hsum1_ne
      apply hdet; rw [Matrix.det_fin_three, h00, h01, h02]; ring
    have e10_2 : M 0 1 * (M 0 0 + M 2 0) = 0 := by
      have h := hlie_entry hlie 1 0 2
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL9_zero, cL9_one, cL9_two,
        and_self, and_false, false_and, or_true, or_false, ↓reduceIte, mul_zero, add_zero] at h
      linear_combination (norm := ring) h
    have e12_2 : M 0 1 * (M 0 2 + M 2 2) = 0 := by
      have h := hlie_entry hlie 1 2 2
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL9_zero, cL9_one, cL9_two,
        and_self, and_false, false_and, or_true, or_false, ↓reduceIte, mul_zero, add_zero] at h
      linear_combination (norm := ring) h
    have h01 : M 0 1 = 0 := by
      by_contra h01_ne
      have hsum0 : M 0 0 + M 2 0 = 0 := (mul_eq_zero.mp e10_2).resolve_left h01_ne
      have hsum2 : M 0 2 + M 2 2 = 0 := (mul_eq_zero.mp e12_2).resolve_left h01_ne
      apply hdet; rw [Matrix.det_fin_three]
      linear_combination (norm := ring) (M 1 1 * M 2 2 - M 1 2 * M 2 1) * hsum0 +
        (M 1 2 * M 2 0 - M 1 0 * M 2 2) * hsum1 + (M 1 0 * M 2 1 - M 1 1 * M 2 0) * hsum2
    have h21 : M 2 1 = 0 := by rw [h01, zero_add] at hsum1; exact hsum1
    have hdet' : M 1 1 * (M 0 0 * M 2 2 - M 0 2 * M 2 0) ≠ 0 := by
      rw [Matrix.det_fin_three, h01, h21] at hdet; convert hdet using 1; ring
    have e20_2 : M 0 2 * (M 0 0 + M 2 0) = 0 := by
      have h := hlie_entry hlie 2 0 2
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL9_zero, cL9_one, cL9_two,
        and_self, and_false, false_and, or_true, or_false, ↓reduceIte, mul_zero, add_zero] at h
      linear_combination (norm := ring) h
    have e22_2 : M 0 2 * (M 0 2 + M 2 2) = 0 := by
      have h := hlie_entry hlie 2 2 2
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL9_zero, cL9_one, cL9_two,
        and_self, and_false, false_and, or_true, or_false, ↓reduceIte, mul_zero, add_zero] at h
      linear_combination (norm := ring) h
    have h02 : M 0 2 = 0 := by
      by_contra h02_ne
      have hsum0 : M 0 0 + M 2 0 = 0 := (mul_eq_zero.mp e20_2).resolve_left h02_ne
      have hsum2 : M 0 2 + M 2 2 = 0 := (mul_eq_zero.mp e22_2).resolve_left h02_ne
      apply hdet'; linear_combination (norm := ring) M 1 1 * M 2 2 * hsum0 - M 1 1 * M 2 0 * hsum2
    have hdet'' : M 0 0 * M 1 1 * M 2 2 ≠ 0 := by
      rw [Matrix.det_fin_three, h01, h21, h02, h12] at hdet; convert hdet using 1; ring
    have h11_ne : M 1 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hdet'')
    have h22_ne : M 2 2 ≠ 0 := right_ne_zero_of_mul hdet''
    have h00 : M 0 0 = 1 := by
      have h : M 0 0 * M 0 2 + M 0 0 * M 2 2 = M 2 2 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congrArg (fun v : L9 F ↦ v.vec 2) (hlie 0 2)
      rw [h02, mul_zero, zero_add] at h
      exact mul_right_cancel₀ h22_ne (h.trans (one_mul _).symm)
    have h20 : M 2 0 = M 2 2 - 1 := by
      have h : M 0 0 * M 0 0 + M 0 0 * M 2 0 = M 2 2 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congrArg (fun v : L9 F ↦ v.vec 2) (hlie 0 0)
      rw [h00] at h; linear_combination (norm := ring) h
    refine ⟨M 1 0, M 1 1, M 2 2, h11_ne, h22_ne, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [matL9, h00, h01, h02, h12, h20, h21]
  · rintro ⟨α₂, β₂, γ₃, hβ₂, hγ₃, rfl⟩
    refine ⟨by simp [Matrix.det_fin_three, matL9, hβ₂, hγ₃], fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
      simp [matL9, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

variable (F) in
/-- Direct factor `C₁ ≅ F⁺ ⋊ Fˣ` of `Aut(L₉)` with matrices `matL9 b u 1`. -/
noncomputable def subC1L9 : Subgroup (LeibnizEquiv F (L9 F) (L9 F)) :=
  affSubgroup (Leibniz3.xi (cL9 F) (hjacL9 F)) (fun b u ↦ matL9 b u 1)
    (by simp) (fun b₁ u₁ b₂ u₂ ↦ by simp)

variable (F) in
/-- Direct factor `C₂ ≅ Fˣ` of `Aut(L₉)` with matrices `matL9 0 1 t`. -/
noncomputable def subC2L9 : Subgroup (LeibnizEquiv F (L9 F) (L9 F)) :=
  xiSubgroup (Leibniz3.xi (cL9 F) (hjacL9 F))
    (fun t : Fˣ ↦ matL9 0 1 (t : F)) (by simp) (fun a b ↦ by simp)

variable (F) in
/-- Semidirect product isomorphism `(Multiplicative F ⋊[unitScalarMulAct F] Fˣ) ≃* subC1L9 F`. -/
noncomputable def equivSubC1L9 :
    (Multiplicative F ⋊[unitScalarMulAct F] Fˣ) ≃* subC1L9 F :=
  affSemidirectMulEquiv (Leibniz3.xi (cL9 F) (hjacL9 F)) (Leibniz3.xi_injective _ _)
    (fun b u ↦ matL9 b u 1) (by simp) (fun b₁ u₁ b₂ u₂ ↦ by simp)
    (fun b u ↦ (xi_L9_mem_iff _).mpr ⟨b, (u : F), 1, u.ne_zero, one_ne_zero, rfl⟩)
    (fun b₁ b₂ h ↦ by simpa [matL9] using congrFun₂ h 1 0)
    (fun u₁ u₂ h ↦ Units.ext (by simpa [matL9] using congrFun₂ h 1 1))
    (fun b u h ↦ by simpa [matL9] using congrFun₂ h 1 0)

variable (F) in
/-- Isomorphism `Fˣ ≃* subC2L9 F`. -/
noncomputable def equivSubC2L9 : Fˣ ≃* subC2L9 F :=
  xiSubgroupMulEquiv (Leibniz3.xi (cL9 F) (hjacL9 F)) (Leibniz3.xi_injective _ _)
    (fun t : Fˣ ↦ matL9 0 1 (t : F)) (by simp) (fun a b ↦ by simp)
    (fun t ↦ (xi_L9_mem_iff _).mpr ⟨0, 1, (t : F), one_ne_zero, t.ne_zero, rfl⟩)
    (fun t₁ t₂ h ↦ Units.ext (by simpa [matL9] using congrFun₂ h 2 2))

theorem equivSubC1L9_apply_val (b : F) (u : Fˣ) :
    (Leibniz3.xi (cL9 F) (hjacL9 F)
      (equivSubC1L9 F (SemidirectProduct.mk (Multiplicative.ofAdd b) u) :
        LeibnizEquiv F (L9 F) (L9 F)) :
      Matrix.GeneralLinearGroup (Fin 3) F).val = matL9 b (u : F) 1 :=
  affSemidirectMulEquiv_val _ _ _ _ _ _ _ _ _ b u

@[simp] theorem equivSubC2L9_apply_val (t : Fˣ) :
    (Leibniz3.xi (cL9 F) (hjacL9 F) (equivSubC2L9 F t : LeibnizEquiv F (L9 F) (L9 F)) :
      Matrix.GeneralLinearGroup (Fin 3) F).val = matL9 0 1 (t : F) :=
  xiSubgroupMulEquiv_apply_val _ _ _ _ _ _ _ t

variable (F) in
/-- Internal direct product decomposition `subC1L9 F × subC2L9 F ≃* Aut(L₉)` (`thm:L9`). -/
noncomputable def autL9InternalDirectMulEquiv :
    (subC1L9 F × subC2L9 F) ≃* LeibnizEquiv F (L9 F) (L9 F) :=
  affDirectDiagInternalMulEquiv (Leibniz3.xi (cL9 F) (hjacL9 F)) (Leibniz3.xi_injective _ _)
    (equivSubC1L9 F) (equivSubC2L9 F) matL9 matL9_one matL9_mul
    (fun _ h ↦ h) (fun _ h ↦ h) (equivSubC1L9_apply_val) (equivSubC2L9_apply_val)
    (fun g ↦ by
      rcases (xi_L9_mem_iff _).mp ⟨g, rfl⟩ with ⟨α₂, β₂, γ₃, hβ₂, hγ₃, hg⟩
      exact ⟨α₂, Units.mk0 β₂ hβ₂, Units.mk0 γ₃ hγ₃, hg⟩)
    (fun b u t h ↦ Eq.symm (by simpa [matL9] using congrFun₂ h 2 2))

variable (F) in
/-- Complete group isomorphism `((F⁺ ⋊ Fˣ) × Fˣ) ≃* Aut(L₉)` over an arbitrary field `F`
(`thm:L9`). -/
noncomputable def autL9MulEquiv :
    ((Multiplicative F ⋊[unitScalarMulAct F] Fˣ) × Fˣ) ≃* LeibnizEquiv F (L9 F) (L9 F) :=
  (MulEquiv.prodCongr (equivSubC1L9 F) (equivSubC2L9 F)).trans (autL9InternalDirectMulEquiv F)

end L9Section

/-! ### The Leibniz algebra `L₁₀(r)` (`thm:L10` and final remark) -/

section L10Section

variable {F : Type u} [Field F]

@[simp] private theorem cL10_zero (r : F) (i j : Fin 3) : cL10 r i j 0 = 0 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] private theorem cL10_one (r : F) (i j : Fin 3) :
    cL10 r i j 1 = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] private theorem cL10_two (r : F) (i j : Fin 3) :
    cL10 r i j 2 = if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 2 then r else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Canonical matrix form `![![1, 0, 0], ![α₂, β₂, 0], ![(γ₃ - 1) / r, 0, γ₃]]` for
`Ξ(Aut(L₁₀(r)))`. -/
def matL10 (r α₂ β₂ γ₃ : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![1, 0, 0], ![α₂, β₂, 0], ![(γ₃ - 1) / r, 0, γ₃]]

@[simp] theorem matL10_one (r : F) : matL10 r 0 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL10]

@[simp] theorem matL10_mul {r : F} (hr : r ≠ 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    matL10 r a₁ b₁ c₁ * matL10 r a₂ b₂ c₂ = matL10 r (a₁ + b₁ * a₂) (b₁ * b₂) (c₁ * c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL10, Matrix.mul_apply, Fin.sum_univ_three]; field_simp; ring

private theorem l10_matrix_constraints {r₁ r₂ : F} (hr₁ : r₁ ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) F} (hdet : M.det ≠ 0)
    (hlie : ∀ i j : Fin 3,
      ⁅(⟨M.col i⟩ : L10 F r₂), (⟨M.col j⟩ : L10 F r₂)⁆ =
        Leibniz3.mk (Matrix.mulVec M (fun k ↦ cL10 r₁ i j k))) :
    r₂ = r₁ ∧ M 1 1 ≠ 0 ∧ M 2 2 ≠ 0 ∧ M = matL10 r₂ (M 1 0) (M 1 1) (M 2 2) := by
  have h12 : M 1 2 = 0 := by
    have h := hlie_entry hlie 0 0 1
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL10_zero, cL10_one, cL10_two,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
    linear_combination (norm := ring) -h
  have e22_2 : M 0 2 * (M 0 2 + r₂ * M 2 2) = 0 := by
    have h := hlie_entry hlie 2 2 2
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL10_zero, cL10_one, cL10_two,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero] at h
    linear_combination (norm := ring) h
  have e02_2 : M 0 0 * (M 0 2 + r₂ * M 2 2) = r₁ * M 2 2 := by
    have h := hlie_entry hlie 0 2 2
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL10_zero, cL10_one, cL10_two,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
    linear_combination (norm := ring) h
  have h02 : M 0 2 = 0 := by
    by_contra h02_ne
    have hsum : M 0 2 + r₂ * M 2 2 = 0 := (mul_eq_zero.mp e22_2).resolve_left h02_ne
    rw [hsum, mul_zero, eq_comm] at e02_2
    have h22 : M 2 2 = 0 := (mul_eq_zero.mp e02_2).resolve_left hr₁
    rw [h22, mul_zero, add_zero] at hsum; exact h02_ne hsum
  have h01 : M 0 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      (congrArg (fun v : L10 F r₂ ↦ v.vec 0) (hlie 1 0)).symm
  have hdet' : M 0 0 * M 1 1 * M 2 2 ≠ 0 := by
    rw [Matrix.det_fin_three, h01, h02, h12] at hdet; convert hdet using 1; ring
  have h11_ne : M 1 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hdet')
  have h22_ne : M 2 2 ≠ 0 := right_ne_zero_of_mul hdet'
  have h00 : M 0 0 = 1 := by
    have h := hlie_entry hlie 1 0 1
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL10_zero, cL10_one, cL10_two,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
    rw [h01] at h; have h' : M 1 1 * M 0 0 = M 1 1 * 1 := by linear_combination (norm := ring) -h
    exact mul_left_cancel₀ h11_ne h'
  have h21 : M 2 1 = 0 := by
    have h := hlie_entry hlie 1 0 2
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL10_zero, cL10_one, cL10_two,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
    rw [h01] at h; linear_combination (norm := ring) h
  have hr_eq : r₂ = r₁ := by
    rw [h02, zero_add, h00, one_mul] at e02_2; exact mul_right_cancel₀ h22_ne e02_2
  have h20 : M 2 0 = (M 2 2 - 1) / r₂ := by
    have h := hlie_entry hlie 0 0 2
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL10_zero, cL10_one, cL10_two,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
    have hr₂ : r₂ ≠ 0 := hr_eq ▸ hr₁
    rw [h00] at h; field_simp; linear_combination (norm := ring) h
  refine ⟨hr_eq, h11_ne, h22_ne, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL10, h00, h01, h02, h12, h20, h21]

/-- Exact matrix characterization of `Ξ(Aut(L₁₀(r)))` for `r ≠ 0` (`thm:L10`). -/
theorem xi_L10_mem_iff {r : F} (hr : r ≠ 0) (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L10 F r) (L10 F r),
      (Leibniz3.xi (cL10 r) (hjacL10 r) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      ∃ (α₂ β₂ γ₃ : F), β₂ ≠ 0 ∧ γ₃ ≠ 0 ∧ M = matL10 r α₂ β₂ γ₃ := by
  rw [Leibniz3.xi_mem_iff]; constructor
  · rintro ⟨hdet, hlie⟩
    rcases l10_matrix_constraints hr hdet hlie with ⟨_, h11, h22, hM⟩
    exact ⟨M 1 0, M 1 1, M 2 2, h11, h22, hM⟩
  · rintro ⟨α₂, β₂, γ₃, hβ₂, hγ₃, rfl⟩
    refine ⟨by simp [Matrix.det_fin_three, matL10, hβ₂, hγ₃], fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
      simp [matL10, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp; ring

/-- Direct factor `C₁ ≅ F⁺ ⋊ Fˣ` of `Aut(L₁₀(r))` (`r ≠ 0`) with matrices `matL10 r b u 1`. -/
noncomputable def subC1L10 {r : F} (hr : r ≠ 0) : Subgroup (LeibnizEquiv F (L10 F r) (L10 F r)) :=
  affSubgroup (Leibniz3.xi (cL10 r) (hjacL10 r)) (fun b u ↦ matL10 r b u 1)
    (by simp) (fun b₁ u₁ b₂ u₂ ↦ by simp [matL10_mul hr])

/-- Direct factor `C₂ ≅ Fˣ` of `Aut(L₁₀(r))` (`r ≠ 0`) with matrices `matL10 r 0 1 t`. -/
noncomputable def subC2L10 {r : F} (hr : r ≠ 0) : Subgroup (LeibnizEquiv F (L10 F r) (L10 F r)) :=
  xiSubgroup (Leibniz3.xi (cL10 r) (hjacL10 r))
    (fun t : Fˣ ↦ matL10 r 0 1 (t : F)) (by simp) (fun a b ↦ by simp [matL10_mul hr])

/-- Semidirect product isomorphism `(Multiplicative F ⋊[unitScalarMulAct F] Fˣ) ≃* subC1L10 hr`
for `r ≠ 0`. -/
noncomputable def equivSubC1L10 {r : F} (hr : r ≠ 0) :
    (Multiplicative F ⋊[unitScalarMulAct F] Fˣ) ≃* subC1L10 hr :=
  affSemidirectMulEquiv (Leibniz3.xi (cL10 r) (hjacL10 r)) (Leibniz3.xi_injective _ _)
    (fun b u ↦ matL10 r b u 1) (by simp) (fun b₁ u₁ b₂ u₂ ↦ by simp [matL10_mul hr])
    (fun b u ↦ (xi_L10_mem_iff hr _).mpr ⟨b, (u : F), 1, u.ne_zero, one_ne_zero, rfl⟩)
    (fun b₁ b₂ h ↦ by simpa [matL10] using congrFun₂ h 1 0)
    (fun u₁ u₂ h ↦ Units.ext (by simpa [matL10] using congrFun₂ h 1 1))
    (fun b u h ↦ by simpa [matL10] using congrFun₂ h 1 0)

/-- Isomorphism `Fˣ ≃* subC2L10 hr` for `r ≠ 0`. -/
noncomputable def equivSubC2L10 {r : F} (hr : r ≠ 0) : Fˣ ≃* subC2L10 hr :=
  xiSubgroupMulEquiv (Leibniz3.xi (cL10 r) (hjacL10 r)) (Leibniz3.xi_injective _ _)
    (fun t : Fˣ ↦ matL10 r 0 1 (t : F)) (by simp) (fun a b ↦ by simp [matL10_mul hr])
    (fun t ↦ (xi_L10_mem_iff hr _).mpr ⟨0, 1, (t : F), one_ne_zero, t.ne_zero, rfl⟩)
    (fun t₁ t₂ h ↦ Units.ext (by simpa [matL10] using congrFun₂ h 2 2))

theorem equivSubC1L10_apply_val {r : F} (hr : r ≠ 0) (b : F) (u : Fˣ) :
    (Leibniz3.xi (cL10 r) (hjacL10 r)
      (equivSubC1L10 hr (SemidirectProduct.mk (Multiplicative.ofAdd b) u) :
        LeibnizEquiv F (L10 F r) (L10 F r)) :
      Matrix.GeneralLinearGroup (Fin 3) F).val = matL10 r b (u : F) 1 :=
  affSemidirectMulEquiv_val _ _ _ _ _ _ _ _ _ b u

@[simp] theorem equivSubC2L10_apply_val {r : F} (hr : r ≠ 0) (t : Fˣ) :
    (Leibniz3.xi (cL10 r) (hjacL10 r) (equivSubC2L10 hr t : LeibnizEquiv F (L10 F r) (L10 F r)) :
      Matrix.GeneralLinearGroup (Fin 3) F).val = matL10 r 0 1 (t : F) :=
  xiSubgroupMulEquiv_apply_val _ _ _ _ _ _ _ t

/-- Internal direct product decomposition `subC1L10 hr × subC2L10 hr ≃* Aut(L₁₀(r))` for `r ≠ 0`
(`thm:L10`). -/
noncomputable def autL10InternalDirectMulEquiv {r : F} (hr : r ≠ 0) :
    (subC1L10 hr × subC2L10 hr) ≃* LeibnizEquiv F (L10 F r) (L10 F r) :=
  affDirectDiagInternalMulEquiv (Leibniz3.xi (cL10 r) (hjacL10 r)) (Leibniz3.xi_injective _ _)
    (equivSubC1L10 hr) (equivSubC2L10 hr) (matL10 r) (matL10_one r) (matL10_mul hr)
    (fun _ h ↦ h) (fun _ h ↦ h) (equivSubC1L10_apply_val hr) (equivSubC2L10_apply_val hr)
    (fun g ↦ by
      rcases (xi_L10_mem_iff hr _).mp ⟨g, rfl⟩ with ⟨α₂, β₂, γ₃, hβ₂, hγ₃, hg⟩
      exact ⟨α₂, Units.mk0 β₂ hβ₂, Units.mk0 γ₃ hγ₃, hg⟩)
    (fun b u t h ↦ Eq.symm (by simpa [matL10] using congrFun₂ h 2 2))

/-- Complete group isomorphism `((F⁺ ⋊ Fˣ) × Fˣ) ≃* Aut(L₁₀(r))` for `r ≠ 0` (`thm:L10`). -/
noncomputable def autL10MulEquiv {r : F} (hr : r ≠ 0) :
    ((Multiplicative F ⋊[unitScalarMulAct F] Fˣ) × Fˣ) ≃* LeibnizEquiv F (L10 F r) (L10 F r) :=
  (MulEquiv.prodCongr (equivSubC1L10 hr) (equivSubC2L10 hr)).trans (autL10InternalDirectMulEquiv hr)

/-- Explicit abstract group isomorphism `Aut(L₁₀(r₁)) ≃* Aut(L₁₀(r₂))` for all nonzero
parameters `r₁, r₂ ∈ Fˣ` (`thm:L10`). -/
noncomputable def autL10Congr {r₁ r₂ : F} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    LeibnizEquiv F (L10 F r₁) (L10 F r₁) ≃* LeibnizEquiv F (L10 F r₂) (L10 F r₂) :=
  (autL10MulEquiv hr₁).symm.trans (autL10MulEquiv hr₂)

/-- Existence of a group isomorphism `Aut(L₁₀(r₁)) ≃* Aut(L₁₀(r₂))` for all nonzero
parameters `r₁, r₂ ∈ Fˣ` (`thm:L10`). -/
theorem nonempty_autL10Congr {r₁ r₂ : F} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    Nonempty (LeibnizEquiv F (L10 F r₁) (L10 F r₁) ≃* LeibnizEquiv F (L10 F r₂) (L10 F r₂)) :=
  ⟨autL10Congr hr₁ hr₂⟩

/-- Pairwise non-isomorphism of `L₁₀(r₁)` and `L₁₀(r₂)` for distinct nonzero parameters
`r₁ ≠ r₂`, showing that `Aut(L)` does not determine the isomorphism type of a 3D Leibniz
algebra (final remark). -/
theorem not_leibnizEquiv_L10_of_ne {r₁ r₂ : F} (hr₁ : r₁ ≠ 0) (_hr₂ : r₂ ≠ 0) (hne : r₁ ≠ r₂) :
    IsEmpty (LeibnizEquiv F (L10 F r₁) (L10 F r₂)) := by
  refine ⟨fun f ↦ ?_⟩
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j : Fin 3 ↦ (f (Leibniz3.stdBasis j)).vec i
  let M' : Matrix (Fin 3) (Fin 3) F :=
    Matrix.of fun i j : Fin 3 ↦ (f.symm (Leibniz3.stdBasis j)).vec i
  have hM_mul : ∀ x : L10 F r₁, (f x).vec = Matrix.mulVec M x.vec := by
    intro x; conv_lhs => rw [Leibniz3.eq_sum_stdBasis x]
    ext i; simp [M, map_add, map_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hM'_mul : ∀ y : L10 F r₂, (f.symm y).vec = Matrix.mulVec M' y.vec := by
    intro y; conv_lhs => rw [Leibniz3.eq_sum_stdBasis y]
    ext i; simp [M', map_add, map_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hMM' : M' * M = 1 := by
    ext i j
    have h1 := congrArg (fun v : L10 F r₁ ↦ v.vec i) (f.symm_apply_apply (Leibniz3.stdBasis j))
    rw [hM'_mul, hM_mul, Matrix.mulVec_mulVec] at h1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Leibniz3.stdBasis_vec, Pi.single_apply,
      Matrix.one_apply, eq_comm] using h1
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 : (M' * M).det = (1 : Matrix (Fin 3) (Fin 3) F).det := congrArg Matrix.det hMM'
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1; exact zero_ne_one h1
  have hlie : ∀ i j : Fin 3,
      ⁅(⟨M.col i⟩ : L10 F r₂), (⟨M.col j⟩ : L10 F r₂)⁆ =
        Leibniz3.mk (Matrix.mulVec M (fun k ↦ cL10 r₁ i j k)) := by
    intro i j
    have hcol_i : (⟨M.col i⟩ : L10 F r₂) = f (Leibniz3.stdBasis i) :=
      Leibniz3.ext <| funext fun k ↦ by simp [M]
    have hcol_j : (⟨M.col j⟩ : L10 F r₂) = f (Leibniz3.stdBasis j) :=
      Leibniz3.ext <| funext fun k ↦ by simp [M]
    have hbr : (⁅Leibniz3.stdBasis i, Leibniz3.stdBasis j⁆ : L10 F r₁) =
        Leibniz3.mk (fun k ↦ cL10 r₁ i j k) :=
      Leibniz3.ext (funext fun k ↦ Leibniz3.bracket_stdBasis_vec i j k)
    rw [hcol_i, hcol_j, ← f.map_lie, hbr]; ext k; exact congrFun (hM_mul _) k
  exact hne (l10_matrix_constraints hr₁ hdet hlie).1.symm

end L10Section

/-! ### The Leibniz algebra `L₁₁` (`thm:L11`) -/

section L11Section

variable {F : Type u} [Field F]

@[simp] private theorem cL11_zero (i j : Fin 3) : cL11 F i j 0 = 0 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] private theorem cL11_one (i j : Fin 3) :
    cL11 F i j 1 = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] private theorem cL11_two (i j : Fin 3) :
    cL11 F i j 2 = if i = 1 ∧ j = 1 then 1 else if i = 0 ∧ j = 2 then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Canonical matrix form `![![1, 0, 0], ![α₂, β₂, 0], ![-(α₂ ^ 2) / 2, -α₂ * β₂, β₂ ^ 2]]` for
`Ξ(Aut(L₁₁))` when `char F ≠ 2`. -/
def matL11 (α₂ β₂ : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![1, 0, 0], ![α₂, β₂, 0], ![-(α₂ ^ 2) / 2, -α₂ * β₂, β₂ ^ 2]]

@[simp] theorem matL11_one : matL11 (0 : F) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL11]

@[simp] theorem matL11_mul (h2 : (2 : F) ≠ 0) (a₁ b₁ a₂ b₂ : F) :
    matL11 a₁ b₁ * matL11 a₂ b₂ = matL11 (a₁ + b₁ * a₂) (b₁ * b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL11, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

/-- Exact matrix characterization of `Ξ(Aut(L₁₁))` when `(2 : F) ≠ 0` (`thm:L11`). -/
theorem xi_L11_mem_iff (h2 : (2 : F) ≠ 0) (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L11 F) (L11 F),
      (Leibniz3.xi (cL11 F) (hjacL11 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      ∃ (α₂ β₂ : F), β₂ ≠ 0 ∧ M = matL11 α₂ β₂ := by
  rw [Leibniz3.xi_mem_iff]; constructor
  · rintro ⟨hdet, hlie⟩
    have h12 : M 1 2 = 0 := by
      have h := hlie_entry hlie 1 1 1
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL11_zero, cL11_one, cL11_two,
        and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
      linear_combination (norm := ring) -h
    have e02_1 : -(M 1 0 * M 0 2) = 0 := by
      have h := hlie_entry hlie 0 2 1
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL11_zero, cL11_one, cL11_two,
        and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
      rw [h12] at h; linear_combination (norm := ring) h
    have e12_1 : -(M 1 1 * M 0 2) = 0 := by
      have h := hlie_entry hlie 1 2 1
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL11_zero, cL11_one, cL11_two,
        and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
      rw [h12] at h; linear_combination (norm := ring) h
    have h02 : M 0 2 = 0 := by
      by_contra h02_ne
      have h10 : M 1 0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp e02_1)).resolve_right h02_ne
      have h11 : M 1 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp e12_1)).resolve_right h02_ne
      apply hdet; rw [Matrix.det_fin_three, h10, h11, h12]; ring
    have e01_0 : M 0 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        (congrArg (fun v : L11 F ↦ v.vec 0) (hlie 0 1)).symm
    have hdet' : M 0 0 * M 1 1 * M 2 2 ≠ 0 := by
      rw [Matrix.det_fin_three, e01_0, h02, h12] at hdet; convert hdet using 1; ring
    have h11_ne : M 1 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hdet')
    have e11_2 : M 1 1 ^ 2 = M 2 2 := by
      have h := hlie_entry hlie 1 1 2
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL11_zero, cL11_one, cL11_two,
        and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
      rw [e01_0] at h; linear_combination (norm := ring) h
    have h00 : M 0 0 = 1 := by
      have h := hlie_entry hlie 0 1 1
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL11_zero, cL11_one, cL11_two,
        and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
      rw [e01_0] at h
      have h' : M 1 1 * M 0 0 = M 1 1 * 1 := by linear_combination (norm := ring) h
      exact mul_left_cancel₀ h11_ne h'
    have h21 : M 2 1 = -M 1 0 * M 1 1 := by
      have h := hlie_entry hlie 0 1 2
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL11_zero, cL11_one, cL11_two,
        and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
      rw [h00] at h; linear_combination (norm := ring) h
    have h20 : M 2 0 = -(M 1 0 ^ 2) / 2 := by
      have h := hlie_entry hlie 0 0 2
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, cL11_zero, cL11_one, cL11_two,
        and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add] at h
      rw [h00] at h; field_simp; linear_combination (norm := ring) h
    refine ⟨M 1 0, M 1 1, h11_ne, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [matL11, h00, e01_0, h02, h12, h20, h21, e11_2]
  · rintro ⟨α₂, β₂, hβ₂, rfl⟩
    refine ⟨by simp [Matrix.det_fin_three, matL11, hβ₂], fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
      simp [matL11, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring

/-- Normal subgroup `C ≅ F⁺` of `Aut(L₁₁)` (`(2 : F) ≠ 0`) with matrices `matL11 b 1`. -/
noncomputable def subCL11 (h2 : (2 : F) ≠ 0) : Subgroup (LeibnizEquiv F (L11 F) (L11 F)) :=
  xiSubgroup (Leibniz3.xi (cL11 F) (hjacL11 F))
    (fun b : Multiplicative F ↦ matL11 (Multiplicative.toAdd b) 1)
    (by simp) (fun a b ↦ by simp [matL11_mul h2, toAdd_mul])

/-- Complement subgroup `D ≅ Fˣ` of `Aut(L₁₁)` with matrices `matL11 0 u`. -/
noncomputable def subDL11 (h2 : (2 : F) ≠ 0) : Subgroup (LeibnizEquiv F (L11 F) (L11 F)) :=
  xiSubgroup (Leibniz3.xi (cL11 F) (hjacL11 F))
    (fun u : Fˣ ↦ matL11 0 (u : F)) (by simp) (fun a b ↦ by simp [matL11_mul h2])

/-- `subCL11 h2` is normal in `Aut(L₁₁)` when `(2 : F) ≠ 0`. -/
theorem subCL11_normal (h2 : (2 : F) ≠ 0) : (subCL11 h2).Normal where
  conj_mem n hn g := by
    rcases hn with ⟨b, hb⟩
    rcases (xi_L11_mem_iff h2 _).mp ⟨g, rfl⟩ with ⟨α₂, β₂, hβ₂, hg⟩
    refine ⟨Multiplicative.ofAdd (β₂ * Multiplicative.toAdd b), ?_⟩
    dsimp only
    have hginv := xi_inv_eq (Leibniz3.xi (cL11 F) (hjacL11 F)) hg (by
      have h1 : α₂ + β₂ * (-α₂ / β₂) = 0 := by field_simp; ring
      rw [matL11_mul h2, h1, mul_inv_cancel₀ hβ₂, matL11_one])
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hg, hb, hginv, matL11_mul h2,
      matL11_mul h2]
    congr 1; · simp only [toAdd_ofAdd]; field_simp; ring
    · field_simp

/-- Group isomorphism `Multiplicative F ≃* subCL11 h2` when `(2 : F) ≠ 0`. -/
noncomputable def equivSubCL11 (h2 : (2 : F) ≠ 0) : Multiplicative F ≃* subCL11 h2 :=
  xiSubgroupMulEquiv (Leibniz3.xi (cL11 F) (hjacL11 F)) (Leibniz3.xi_injective _ _)
    (fun b : Multiplicative F ↦ matL11 (Multiplicative.toAdd b) 1)
    (by simp) (fun a b ↦ by simp [matL11_mul h2, toAdd_mul])
    (fun b ↦ (xi_L11_mem_iff h2 _).mpr ⟨Multiplicative.toAdd b, 1, one_ne_zero, rfl⟩)
    (fun b₁ b₂ h ↦ Multiplicative.toAdd.injective (by simpa [matL11] using congrFun₂ h 1 0))

/-- Group isomorphism `Fˣ ≃* subDL11 h2` when `(2 : F) ≠ 0`. -/
noncomputable def equivSubDL11 (h2 : (2 : F) ≠ 0) : Fˣ ≃* subDL11 h2 :=
  xiSubgroupMulEquiv (Leibniz3.xi (cL11 F) (hjacL11 F)) (Leibniz3.xi_injective _ _)
    (fun u : Fˣ ↦ matL11 0 (u : F)) (by simp) (fun a b ↦ by simp [matL11_mul h2])
    (fun u ↦ (xi_L11_mem_iff h2 _).mpr ⟨0, (u : F), u.ne_zero, rfl⟩)
    (fun u₁ u₂ h ↦ Units.ext (by simpa [matL11] using congrFun₂ h 1 1))

@[simp] theorem equivSubCL11_apply_val (h2 : (2 : F) ≠ 0) (b : Multiplicative F) :
    (Leibniz3.xi (cL11 F) (hjacL11 F) (equivSubCL11 h2 b : LeibnizEquiv F (L11 F) (L11 F)) :
      Matrix.GeneralLinearGroup (Fin 3) F).val = matL11 (Multiplicative.toAdd b) 1 :=
  xiSubgroupMulEquiv_apply_val _ _ _ _ _ _ _ b

@[simp] theorem equivSubDL11_apply_val (h2 : (2 : F) ≠ 0) (u : Fˣ) :
    (Leibniz3.xi (cL11 F) (hjacL11 F) (equivSubDL11 h2 u : LeibnizEquiv F (L11 F) (L11 F)) :
      Matrix.GeneralLinearGroup (Fin 3) F).val = matL11 0 (u : F) :=
  xiSubgroupMulEquiv_apply_val _ _ _ _ _ _ _ u

/-- Semidirect product isomorphism `(Multiplicative F ⋊[unitScalarMulAct F] Fˣ) ≃* Aut(L₁₁)`
when `(2 : F) ≠ 0` (`thm:L11`). -/
noncomputable def autL11MulEquiv (h2 : (2 : F) ≠ 0) :
    (Multiplicative F ⋊[unitScalarMulAct F] Fˣ) ≃* LeibnizEquiv F (L11 F) (L11 F) :=
  semiMulActMulEquiv (Leibniz3.xi (cL11 F) (hjacL11 F)) (Leibniz3.xi_injective _ _)
    (subCL11_normal h2) (equivSubCL11 h2) (equivSubDL11 h2)
    matL11 (by simp)
    (fun b₁ u₁ b₂ u₂ ↦ by simp [matL11_mul h2, unitScalarMulAct, Units.val_mul])
    (equivSubCL11_apply_val h2) (equivSubDL11_apply_val h2)
    (fun g ↦ by
      rcases (xi_L11_mem_iff h2 _).mp ⟨g, rfl⟩ with ⟨α₂, β₂, hβ₂, hg⟩
      exact ⟨α₂, Units.mk0 β₂ hβ₂, hg⟩)
    (fun b u h ↦ by simpa [matL11] using congrFun₂ h 1 0)

end L11Section

end Papers.arxiv_2609_24320
