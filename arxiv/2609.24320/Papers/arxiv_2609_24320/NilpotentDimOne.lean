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
# Automorphism Groups of Nilpotent 3D Left Leibniz Algebras (`L₁`, `L₂`, `L₃(α)`, `L₄`)

This module formalizes the exact matrix descriptions `Ξ(Aut(L)) ≤ GL 3 F` and abstract semidirect
product decompositions for the four split nilpotent three-dimensional non-Lie left Leibniz algebras
with one-dimensional Leibniz kernel (`L₁`, `L₂`, `L₃(α)`, and `L₄`) over an arbitrary field `F`,
along with the common unitriangular normal subgroup infrastructure shared with `L₅(β)` and `L₆(δ)`.

## Main declarations

- `unitriangularMat`, `addProdMulAut`, `autSemidirectOfComplement`: the common unitriangular
  normal subgroup `C = C_Aut(L)(L / F a₃) ≅ F⁺ × F⁺` and general semidirect product constructor.
- `matL1`, `xi_L1_mem_iff`, `autL1SubAct`, `autL1Act`, `autL1_mulEquiv`: matrix description and
  semidirect decomposition `Aut(L₁) ≃* (F⁺ × F⁺) ⋊ (F⁺ ⋊ (Fˣ × Fˣ))`.
- `matL2`, `xi_L2_mem_iff`, `autL2Act`, `autL2_mulEquiv`: matrix description and semidirect
  decomposition `Aut(L₂) ≃* (F⁺ × F⁺) ⋊ (Fˣ × Fˣ)`.
- `matL3Generic`, `matL3Exceptional`, `xi_L3_mem_iff_of_ne_one`, `autL3GenericAct`,
  `autL3_mulEquiv_of_ne_one`, `xi_L3_one_mem_iff`, `autL3SwapAct`, `autL3OneAct`,
  `autL3_one_mulEquiv`: matrix descriptions and semidirect decompositions for `L₃(α)`
  (`α ≠ 0, -1`), including the exceptional `α = 1` branch (`char F ≠ 2`).
- `matL4`, `xi_L4_mem_iff`, `autL4Act`, `autL4_mulEquiv`: characteristic-free matrix description
  and semidirect decomposition `Aut(L₄) ≃* (F⁺ × F⁺) ⋊ (F⁺ × Fˣ)`.

## Source correspondence

- `automorphism_groups_3d_leibniz.tex`, :
  `xi_L3_mem_iff_of_ne_one`, `autL3_mulEquiv_of_ne_one`, `xi_L3_one_mem_iff`,
  `autL3_one_mulEquiv`.
- `automorphism_groups_3d_leibniz.tex`, :
  `xi_L4_mem_iff`, `autL4_mulEquiv`.
- `automorphism_groups_3d_leibniz.tex`, :
  `xi_L1_mem_iff`, `autL1_mulEquiv`, `xi_L2_mem_iff`, `autL2_mulEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24320

universe u

section Helpers
variable {F : Type u} [Field F]

/-- Left Leibniz identity on structure constants over `Fin 3`. -/
abbrev IsJacobi3 (c : Fin 3 → Fin 3 → Fin 3 → F) : Prop :=
  ∀ i j k m : Fin 3, ∑ p : Fin 3, c j k p * c i p m =
    ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m

/-- Automorphism group `Aut(Leibniz3 F c)`. -/
abbrev AutLeibniz3 {c : Fin 3 → Fin 3 → Fin 3 → F} (hjac : IsJacobi3 c) :=
  @LeibnizEquiv F (Leibniz3 F c) (Leibniz3 F c) _
    (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac)
    (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac)

/-- Underlying `3 × 3` matrix of `Ξ(f)` for `f ∈ Aut(Leibniz3 F c)`. -/
noncomputable def xiMat {c : Fin 3 → Fin 3 → Fin 3 → F} {hjac : IsJacobi3 c}
    (f : AutLeibniz3 hjac) : Matrix (Fin 3) (Fin 3) F :=
  (Leibniz3.xi c hjac f : Matrix.GeneralLinearGroup (Fin 3) F)

theorem xi_eq_of_xiMat_eq {c : Fin 3 → Fin 3 → Fin 3 → F} {hjac : IsJacobi3 c}
    {f₁ f₂ : AutLeibniz3 hjac} (h : xiMat f₁ = xiMat f₂) : f₁ = f₂ :=
  Leibniz3.xi_injective c hjac (Units.ext h)

/-- Invertibility and structure-constant preservation for a `3 × 3` matrix on `Leibniz3 F c`. -/
abbrev IsAutMat (c : Fin 3 → Fin 3 → Fin 3 → F) (M : Matrix (Fin 3) (Fin 3) F) : Prop :=
  M.det ≠ 0 ∧ ∀ i j : Fin 3, ⁅(⟨M.col i⟩ : Leibniz3 F c), (⟨M.col j⟩ : Leibniz3 F c)⁆ =
    Leibniz3.mk (Matrix.mulVec M (fun k ↦ c i j k))

/-- Transport a semidirect product along a propositional equality of action homomorphisms. -/
def semidirectMulEquivOfActEq {A B : Type u} [Group A] [Group B]
    {φ₁ φ₂ : B →* MulAut A} (hφ : φ₁ = φ₂) : (A ⋊[φ₁] B) ≃* (A ⋊[φ₂] B) where
  toFun x := ⟨x.left, x.right⟩; invFun x := ⟨x.left, x.right⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := by subst hφ; rfl

private theorem mat3_mul_apply (A B : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem det_mul_entry22_ne_zero {M : Matrix (Fin 3) (Fin 3) F} (hdet : M.det ≠ 0)
    (hm02 : M 0 2 = 0) (hm12 : M 1 2 = 0) : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * M 2 2 ≠ 0 := by
  convert hdet using 1; rw [Matrix.det_fin_three]; simp [hm02, hm12]; ring

theorem solve2x2_right {m00 m01 m10 m11 d c₀ c₁ : F} (hd : m00 * m11 - m01 * m10 = d)
    (hd0 : d ≠ 0) :
    ((c₀ * m11 - c₁ * m10) / d) * m00 + ((m00 * c₁ - m01 * c₀) / d) * m10 = c₀ ∧
    ((c₀ * m11 - c₁ * m10) / d) * m01 + ((m00 * c₁ - m01 * c₀) / d) * m11 = c₁ := by
  subst hd
  refine ⟨?_, ?_⟩ <;> (rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd0]; ring)

/-- Structure-constant vanishing condition for a nilpotent 3D left Leibniz algebra whose
derived ideal lies in `F a₃` with `a₃` central. -/
def IsNilpDimOneStructConst (c : Fin 3 → Fin 3 → Fin 3 → F) : Prop :=
  (∀ i j, c i j 0 = 0) ∧ (∀ i j, c i j 1 = 0) ∧ (∀ j k, c 2 j k = 0) ∧ (∀ i k, c i 2 k = 0)

theorem isNilpDimOne_mk {c : Fin 3 → Fin 3 → Fin 3 → F}
    (h : ∀ i j k, k = 0 ∨ k = 1 ∨ i = 2 ∨ j = 2 → c i j k = 0) : IsNilpDimOneStructConst c :=
  ⟨fun i j ↦ h i j 0 (.inl rfl), fun i j ↦ h i j 1 (.inr (.inl rfl)),
   fun j k ↦ h 2 j k (.inr (.inr (.inl rfl))), fun i k ↦ h i 2 k (.inr (.inr (.inr rfl)))⟩

theorem bracket_col_entry {c : Fin 3 → Fin 3 → Fin 3 → F} {M : Matrix (Fin 3) (Fin 3) F}
    (hlie : ∀ i j : Fin 3, ⁅(⟨M.col i⟩ : Leibniz3 F c), (⟨M.col j⟩ : Leibniz3 F c)⁆ =
      Leibniz3.mk (Matrix.mulVec M (fun k ↦ c i j k))) (i j m : Fin 3) :
    ∑ p : Fin 3, ∑ q : Fin 3, M p i * M q j * c p q m =
      M m 0 * c i j 0 + M m 1 * c i j 1 + M m 2 * c i j 2 := by
  simpa [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Matrix.col_apply,
    Fin.sum_univ_three] using congrFun (congrArg Leibniz3.vec (hlie i j)) m

/-- Unified Lie-bracket preservation criterion for `3 × 3` matrices over a nilpotent
three-dimensional left Leibniz algebra whose products lie in `F a₃` with `a₃` central. -/
theorem mat3_bracket_col {c : Fin 3 → Fin 3 → Fin 3 → F} (hc : IsNilpDimOneStructConst c)
    (M : Matrix (Fin 3) (Fin 3) F) (hm02 : M 0 2 = 0) (hm12 : M 1 2 = 0)
    (h00 : M 0 0 ^ 2 * c 0 0 2 + M 0 0 * M 1 0 * (c 0 1 2 + c 1 0 2) +
      M 1 0 ^ 2 * c 1 1 2 = M 2 2 * c 0 0 2)
    (h01 : M 0 0 * M 0 1 * c 0 0 2 + M 0 0 * M 1 1 * c 0 1 2 +
      M 1 0 * M 0 1 * c 1 0 2 + M 1 0 * M 1 1 * c 1 1 2 = M 2 2 * c 0 1 2)
    (h10 : M 0 1 * M 0 0 * c 0 0 2 + M 0 1 * M 1 0 * c 0 1 2 +
      M 1 1 * M 0 0 * c 1 0 2 + M 1 1 * M 1 0 * c 1 1 2 = M 2 2 * c 1 0 2)
    (h11 : M 0 1 ^ 2 * c 0 0 2 + M 0 1 * M 1 1 * (c 0 1 2 + c 1 0 2) +
      M 1 1 ^ 2 * c 1 1 2 = M 2 2 * c 1 1 2) (i j : Fin 3) :
    ⁅(⟨M.col i⟩ : Leibniz3 F c), (⟨M.col j⟩ : Leibniz3 F c)⁆ =
      Leibniz3.mk (Matrix.mulVec M (fun k ↦ c i j k)) := by
  rcases hc with ⟨hc0, hc1, hc2l, hc2r⟩; ext m
  simp only [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Matrix.col_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases m
  all_goals simp [hc0, hc1, hc2l, hc2r, hm02, hm12]
  · linear_combination h00
  · linear_combination h01
  · linear_combination h10
  · linear_combination h11

theorem mat_hom_one_eq_one {G : Type u} [Group G] (φ : G → Matrix (Fin 3) (Fin 3) F)
    (hφ_mul : ∀ g₁ g₂, φ (g₁ * g₂) = φ g₁ * φ g₂) (hφ_det1 : (φ 1).det ≠ 0) : φ 1 = 1 := by
  rcases (Matrix.isUnit_iff_isUnit_det (φ 1)).mpr (Ne.isUnit hφ_det1) with ⟨u, hu⟩
  have h11 : u * u = u := Units.ext (by rw [Units.val_mul, hu, ← hφ_mul 1 1, mul_one])
  exact hu.symm.trans (congrArg Units.val (mul_left_cancel (h11.trans (mul_one u).symm)))

theorem xi_val_one (c : Fin 3 → Fin 3 → Fin 3 → F) (hjac : IsJacobi3 c) :
    xiMat (1 : AutLeibniz3 hjac) = 1 := by simp [xiMat]

theorem xi_val_mul (c : Fin 3 → Fin 3 → Fin 3 → F) (hjac : IsJacobi3 c)
    (f₁ f₂ : AutLeibniz3 hjac) : xiMat (f₁ * f₂) = xiMat f₁ * xiMat f₂ := by simp [xiMat]

theorem xi_equivOfMatrix_val (c : Fin 3 → Fin 3 → Fin 3 → F) (hjac : IsJacobi3 c)
    (M : Matrix (Fin 3) (Fin 3) F) (hdet : M.det ≠ 0)
    (hlie : ∀ i j : Fin 3, ⁅(⟨M.col i⟩ : Leibniz3 F c), (⟨M.col j⟩ : Leibniz3 F c)⁆ =
      Leibniz3.mk (Matrix.mulVec M (fun k ↦ c i j k))) :
    xiMat (Leibniz3.equivOfMatrix hjac hjac M hdet hlie) = M := by
  ext i j
  simp [xiMat, Leibniz3.equivOfMatrix_apply_vec, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Subgroup of `Aut(Leibniz3 F c)` parameterized faithfully by a group `G` via `φ`. -/
def subgroupOfMatHom (c : Fin 3 → Fin 3 → Fin 3 → F) (hjac : IsJacobi3 c)
    {G : Type u} [Group G] (φ : G → Matrix (Fin 3) (Fin 3) F)
    (hφ_mul : ∀ g₁ g₂, φ (g₁ * g₂) = φ g₁ * φ g₂) (hφ_det1 : (φ 1).det ≠ 0) :
    Subgroup (AutLeibniz3 hjac) where
  carrier := {f | ∃ g, φ g = xiMat f}
  one_mem' := ⟨1, by rw [xi_val_one, mat_hom_one_eq_one φ hφ_mul hφ_det1]⟩
  mul_mem' := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₁ * g₂, by rw [xi_val_mul, hφ_mul, hg₁, hg₂]⟩
  inv_mem' {f} := by
    rintro ⟨g, hg⟩; refine ⟨g⁻¹, ?_⟩
    have h1 : φ g⁻¹ * φ g = 1 := by
      rw [← hφ_mul g⁻¹ g, inv_mul_cancel, mat_hom_one_eq_one φ hφ_mul hφ_det1]
    have h2 : xiMat f * xiMat f⁻¹ = 1 := by rw [← xi_val_mul, mul_inv_cancel, xi_val_one]
    calc φ g⁻¹ = φ g⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = φ g⁻¹ * (xiMat f * xiMat f⁻¹) := by rw [h2]
      _ = (φ g⁻¹ * φ g) * xiMat f⁻¹ := by rw [hg, Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.one_mul]

/-- Canonical isomorphism `G ≃* subgroupOfMatHom ...`. -/
noncomputable def mulEquivSubgroupOfMatHom (c : Fin 3 → Fin 3 → Fin 3 → F) (hjac : IsJacobi3 c)
    {G : Type u} [Group G] (φ : G → Matrix (Fin 3) (Fin 3) F)
    (hφ_mul : ∀ g₁ g₂, φ (g₁ * g₂) = φ g₁ * φ g₂) (hφ_inj : Function.Injective φ)
    (hφ_aut : ∀ g, IsAutMat c (φ g)) : G ≃* subgroupOfMatHom c hjac φ hφ_mul (hφ_aut 1).1 := by
  let H := subgroupOfMatHom c hjac φ hφ_mul (hφ_aut 1).1
  let toAut : G → AutLeibniz3 hjac :=
    fun g ↦ Leibniz3.equivOfMatrix hjac hjac (φ g) (hφ_aut g).1 (hφ_aut g).2
  have hxi : ∀ g, xiMat (toAut g) = φ g :=
    fun g ↦ xi_equivOfMatrix_val c hjac (φ g) (hφ_aut g).1 (hφ_aut g).2
  let hom : G →* H :=
    { toFun := fun g ↦ ⟨toAut g, ⟨g, (hxi g).symm⟩⟩
      map_one' := Subtype.ext (xi_eq_of_xiMat_eq (by
        rw [OneMemClass.coe_one, hxi 1, xi_val_one, mat_hom_one_eq_one φ hφ_mul (hφ_aut 1).1]))
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (xi_eq_of_xiMat_eq (by
        rw [Subgroup.coe_mul, xi_val_mul, hxi (g₁ * g₂), hxi g₁, hxi g₂, hφ_mul])) }
  refine MulEquiv.ofBijective hom
    ⟨fun g₁ g₂ h ↦ hφ_inj (by
      have h' := congrArg (fun x : H ↦ xiMat x.1) h; simpa [hom, hxi] using h'),
     fun ⟨f, ⟨g, hg⟩⟩ ↦ ⟨g, Subtype.ext (xi_eq_of_xiMat_eq (by
       change xiMat (toAut g) = xiMat f; rw [hxi g, hg]))⟩⟩

theorem mulEquivSubgroupOfMatHom_apply_xi (c : Fin 3 → Fin 3 → Fin 3 → F) (hjac : IsJacobi3 c)
    {G : Type u} [Group G] (φ : G → Matrix (Fin 3) (Fin 3) F)
    (hφ_mul : ∀ g₁ g₂, φ (g₁ * g₂) = φ g₁ * φ g₂) (hφ_inj : Function.Injective φ)
    (hφ_aut : ∀ g, IsAutMat c (φ g)) (g : G) :
    xiMat (mulEquivSubgroupOfMatHom c hjac φ hφ_mul hφ_inj hφ_aut g).1 = φ g :=
  xi_equivOfMatrix_val c hjac (φ g) (hφ_aut g).1 (hφ_aut g).2
end Helpers

/-! ### Common unitriangular normal subgroup `C ≅ F⁺ × F⁺` and general semidirect product -/

section Unitriangular
variable {F : Type u} [Field F]

/-- The unitriangular matrix `C(r, u) = ![![1, 0, 0], ![0, 1, 0], ![r, u, 1]]` representing an
element of `C_Aut(L)(L / F a₃)`. -/
@[expose] def unitriangularMat (r u : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![1, 0, 0], ![0, 1, 0], ![r, u, 1]]

theorem unitriangularMat_def (r u : F) :
    unitriangularMat r u = ![![1, 0, 0], ![0, 1, 0], ![r, u, 1]] := rfl

theorem unitriangularMat_mul (r u s v : F) :
    unitriangularMat r u * unitriangularMat s v = unitriangularMat (r + s) (u + v) := by
  ext i j; rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;> simp [unitriangularMat]

theorem unitriangularMat_det (r u : F) : (unitriangularMat r u).det ≠ 0 := by
  rw [Matrix.det_fin_three]; simp [unitriangularMat]

/-- Automorphism of `Multiplicative F × Multiplicative F` induced by an invertible `2 × 2` matrix
`![![m00, m01], ![m10, m11]]` on `F × F`. -/
@[expose] def addProdMulAut (m00 m01 m10 m11 : F) (hdet : m00 * m11 - m01 * m10 ≠ 0) :
    MulAut (Multiplicative F × Multiplicative F) :=
  let d := m00 * m11 - m01 * m10
  { toFun := fun x ↦
      (Multiplicative.ofAdd (m00 * Multiplicative.toAdd x.1 + m01 * Multiplicative.toAdd x.2),
       Multiplicative.ofAdd (m10 * Multiplicative.toAdd x.1 + m11 * Multiplicative.toAdd x.2))
    invFun := fun y ↦
      (Multiplicative.ofAdd ((m11 * Multiplicative.toAdd y.1 - m01 * Multiplicative.toAdd y.2) / d),
       Multiplicative.ofAdd
         ((-m10 * Multiplicative.toAdd y.1 + m00 * Multiplicative.toAdd y.2) / d))
    left_inv := fun _ ↦ by
      have hd : d ≠ 0 := hdet; ext <;> simp only [toAdd_ofAdd] <;> field_simp <;> ring
    right_inv := fun _ ↦ by
      have hd : d ≠ 0 := hdet; ext <;> simp only [toAdd_ofAdd] <;> field_simp <;> ring
    map_mul' := fun _ _ ↦ by
      ext <;> simp only [toAdd_ofAdd, toAdd_mul, Prod.fst_mul, Prod.snd_mul] <;> ring }

@[simp] theorem addProdMulAut_apply_fst (m00 m01 m10 m11 : F) (hdet : m00 * m11 - m01 * m10 ≠ 0)
    (x : Multiplicative F × Multiplicative F) :
    (addProdMulAut m00 m01 m10 m11 hdet x).1 =
      Multiplicative.ofAdd (m00 * Multiplicative.toAdd x.1 + m01 * Multiplicative.toAdd x.2) := rfl

@[simp] theorem addProdMulAut_apply_snd (m00 m01 m10 m11 : F) (hdet : m00 * m11 - m01 * m10 ≠ 0)
    (x : Multiplicative F × Multiplicative F) :
    (addProdMulAut m00 m01 m10 m11 hdet x).2 =
      Multiplicative.ofAdd (m10 * Multiplicative.toAdd x.1 + m11 * Multiplicative.toAdd x.2) := rfl

/-- Semidirect product decomposition `Aut(Leibniz3 F c) ≃* (F⁺ × F⁺) ⋊[act] G` given a faithful
matrix parameterization `φD : G → Matrix (Fin 3) (Fin 3) F` of a complement `H` to `C`. -/
noncomputable def autSemidirectOfComplement (c : Fin 3 → Fin 3 → Fin 3 → F) (hjac : IsJacobi3 c)
    (hc : IsNilpDimOneStructConst c) {G : Type u} [Group G] (φD : G → Matrix (Fin 3) (Fin 3) F)
    (hφ_mul : ∀ g₁ g₂, φD (g₁ * g₂) = φD g₁ * φD g₂) (hφ_inj : Function.Injective φD)
    (hφ_aut : ∀ g, IsAutMat c (φD g))
    (hφ_disj : ∀ {r u g}, unitriangularMat r u = φD g → g = 1)
    (hfactor : ∀ M : Matrix (Fin 3) (Fin 3) F, IsAutMat c M →
      ∃ (r u : F) (g : G), unitriangularMat r u * φD g = M)
    (act : G →* MulAut (Multiplicative F × Multiplicative F))
    (hcomm : ∀ g (r u : F), φD g * unitriangularMat r u = unitriangularMat
      (Multiplicative.toAdd (act g (Multiplicative.ofAdd r, Multiplicative.ofAdd u)).1)
      (Multiplicative.toAdd (act g (Multiplicative.ofAdd r, Multiplicative.ofAdd u)).2) *
      φD g) : ((Multiplicative F × Multiplicative F) ⋊[act] G) ≃* AutLeibniz3 hjac := by
  let ψN : (Multiplicative F × Multiplicative F) → Matrix (Fin 3) (Fin 3) F :=
    fun p ↦ unitriangularMat (Multiplicative.toAdd p.1) (Multiplicative.toAdd p.2)
  have hψN_mul : ∀ p q, ψN (p * q) = ψN p * ψN q := fun p q ↦ (unitriangularMat_mul _ _ _ _).symm
  have hψN_inj : Function.Injective ψN := fun p q h ↦ Prod.ext
    (Multiplicative.toAdd.injective (by simpa [ψN, unitriangularMat] using congrFun₂ h 2 0))
    (Multiplicative.toAdd.injective (by simpa [ψN, unitriangularMat] using congrFun₂ h 2 1))
  have hψN_aut : ∀ p, IsAutMat c (ψN p) := fun p ↦
    ⟨unitriangularMat_det _ _, mat3_bracket_col hc _ (by simp [ψN, unitriangularMat])
      (by simp [ψN, unitriangularMat]) (by simp [ψN, unitriangularMat])
      (by simp [ψN, unitriangularMat]) (by simp [ψN, unitriangularMat])
      (by simp [ψN, unitriangularMat])⟩
  have hφ1 : φD 1 = 1 := mat_hom_one_eq_one φD hφ_mul (hφ_aut 1).1
  have hact_eq : ∀ g (r u : F), φD g * unitriangularMat r u * φD g⁻¹ = unitriangularMat
      (Multiplicative.toAdd (act g (Multiplicative.ofAdd r, Multiplicative.ofAdd u)).1)
      (Multiplicative.toAdd (act g (Multiplicative.ofAdd r, Multiplicative.ofAdd u)).2) :=
    fun g r u ↦ by rw [hcomm g r u, Matrix.mul_assoc, ← hφ_mul, mul_inv_cancel, hφ1, Matrix.mul_one]
  let N := subgroupOfMatHom c hjac ψN hψN_mul (hψN_aut 1).1
  let eN := mulEquivSubgroupOfMatHom c hjac ψN hψN_mul hψN_inj hψN_aut
  let H := subgroupOfMatHom c hjac φD hφ_mul (hφ_aut 1).1
  let eH := mulEquivSubgroupOfMatHom c hjac φD hφ_mul hφ_inj hφ_aut
  have hxi_eH : ∀ g : G, xiMat (eH g).1 = φD g :=
    mulEquivSubgroupOfMatHom_apply_xi c hjac φD hφ_mul hφ_inj hφ_aut
  have hxi_eN : ∀ y : Multiplicative F × Multiplicative F,
      xiMat (eN y).1 = unitriangularMat (Multiplicative.toAdd y.1) (Multiplicative.toAdd y.2) :=
    mulEquivSubgroupOfMatHom_apply_xi c hjac ψN hψN_mul hψN_inj hψN_aut
  have hdisj : Disjoint N H := by
    rw [Subgroup.disjoint_def]; rintro f ⟨p, hfp⟩ ⟨g, hfg⟩
    apply xi_eq_of_xiMat_eq
    rw [← hfg, hφ_disj (hfp.trans hfg.symm), hφ1, xi_val_one]
  have hmul : ∀ f, ∃ n ∈ N, ∃ h ∈ H, n * h = f := by
    intro f
    rcases hfactor _ ((Leibniz3.xi_mem_iff c hjac (xiMat f)).mp ⟨f, rfl⟩) with ⟨r, u, g, hM⟩
    refine ⟨(eN (Multiplicative.ofAdd r, Multiplicative.ofAdd u)).1,
      (eN (Multiplicative.ofAdd r, Multiplicative.ofAdd u)).2, (eH g).1, (eH g).2, ?_⟩
    apply xi_eq_of_xiMat_eq
    rw [xi_val_mul, hxi_eN, hxi_eH, toAdd_ofAdd, toAdd_ofAdd, hM]
  have hN : N.Normal := by
    constructor; intro n hn f; rcases hmul f with ⟨n₀, hn₀, h₀, hh₀, rfl⟩
    have hconj_H : h₀ * n * h₀⁻¹ ∈ N := by
      rcases hh₀ with ⟨g, hg⟩; rcases hn with ⟨p, hp⟩
      have hg_val : h₀ = (eH g).1 := xi_eq_of_xiMat_eq (hg.symm.trans (hxi_eH g).symm)
      refine ⟨act g p, ?_⟩
      have hhi : xiMat h₀⁻¹ = φD g⁻¹ := by rw [hg_val, ← InvMemClass.coe_inv, ← map_inv eH, hxi_eH]
      rw [xi_val_mul, xi_val_mul, ← hg, ← hp, hhi, hact_eq]; rfl
    have hrew : n₀ * h₀ * n * (n₀ * h₀)⁻¹ = n₀ * (h₀ * n * h₀⁻¹) * n₀⁻¹ := by group
    rw [hrew]; exact N.mul_mem (N.mul_mem hn₀ hconj_H) (N.inv_mem hn₀)
  have hact : transportedConjAct hN eN eH = act := by
    refine MonoidHom.ext fun g ↦ MulEquiv.ext fun x ↦ ?_
    apply eN.injective; apply Subtype.ext; apply xi_eq_of_xiMat_eq
    have hconj : (eN (transportedConjAct hN eN eH g x)).1 =
        (eH g).1 * (eN x).1 * ((eH g)⁻¹ : H).1 := by
      rw [transportedConjAct_apply, InvMemClass.coe_inv]
    have hxi_eHi : xiMat ((eH g)⁻¹ : H).1 = φD g⁻¹ := by rw [← map_inv eH, hxi_eH]
    rw [hconj, xi_val_mul, xi_val_mul, hxi_eH, hxi_eN, hxi_eHi, hxi_eN]
    exact hact_eq g (Multiplicative.toAdd x.1) (Multiplicative.toAdd x.2)
  exact (semidirectMulEquivOfActEq hact).symm.trans (semidirectMulEquivOfEquiv hN hdisj hmul eN eH)
end Unitriangular

/-! ### `L₁`: `[a₁, a₁] = a₃` -/

section CaseL1
variable {F : Type u} [Field F]

/-- Parametric matrix in `Ξ(Aut(L₁))`. -/
def matL1 (a d b c e : F) : Matrix (Fin 3) (Fin 3) F := ![![a, 0, 0], ![b, d, 0], ![c, e, a ^ 2]]

private theorem hcL1 : IsNilpDimOneStructConst (cL1 F) :=
  isNilpDimOne_mk fun i j k _ ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cL1_apply]

private theorem matL1_aut {a d : F} (ha : a ≠ 0) (hd : d ≠ 0) (b c e : F) :
    IsAutMat (cL1 F) (matL1 a d b c e) :=
  ⟨by rw [Matrix.det_fin_three]; simp [matL1, ha, hd],
   mat3_bracket_col hcL1 _ (by simp [matL1]) (by simp [matL1]) (by simp [matL1, cL1_apply])
     (by simp [matL1, cL1_apply]) (by simp [matL1, cL1_apply]) (by simp [matL1, cL1_apply])⟩

/-- Exact matrix description of `Ξ(Aut(L₁))` (`Table 2`). -/
theorem xi_L1_mem_iff (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L1 F) (L1 F),
      (Leibniz3.xi (cL1 F) (hjacL1 F) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
      ∃ (a d b c e : F), a ≠ 0 ∧ d ≠ 0 ∧ M = matL1 a d b c e := by
  rw [Leibniz3.xi_mem_iff]; constructor
  · rintro ⟨hdet, hlie⟩
    have h00_0 := bracket_col_entry hlie 0 0 0; have h00_1 := bracket_col_entry hlie 0 0 1
    have h00_2 := bracket_col_entry hlie 0 0 2; have h01_2 := bracket_col_entry hlie 0 1 2
    simp only [Fin.sum_univ_three, Fin.isValue, cL1_apply, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one] at h00_0 h00_1 h00_2 h01_2
    have hm02 : M 0 2 = 0 := h00_0.symm; have hm12 : M 1 2 = 0 := h00_1.symm
    have hm22 : M 2 2 = M 0 0 ^ 2 := by linear_combination -h00_2
    have hdet' := det_mul_entry22_ne_zero hdet hm02 hm12
    have hm00_ne : M 0 0 ≠ 0 := fun h0 ↦ right_ne_zero_of_mul hdet' (by rw [hm22, h0]; ring)
    have hm01 : M 0 1 = 0 := (mul_eq_zero.mp h01_2).resolve_left hm00_ne
    have hm11_ne : M 1 1 ≠ 0 := fun h0 ↦ hdet' (by rw [hm01, h0]; ring)
    refine ⟨M 0 0, M 1 1, M 1 0, M 2 0, M 2 1, hm00_ne, hm11_ne, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [matL1, hm01, hm02, hm12, hm22]
  · rintro ⟨a, d, b, c, e, ha, hd, rfl⟩; exact matL1_aut ha hd b c e

/-- Conjugation action of `Fˣ × Fˣ` on `Multiplicative F` inside the complement of `Aut(L₁)`. -/
@[expose] def autL1SubAct : (Fˣ × Fˣ) →* MulAut (Multiplicative F) where
  toFun p :=
    { toFun := fun b ↦ Multiplicative.ofAdd ((p.2 : F) * (p.1 : F)⁻¹ * Multiplicative.toAdd b)
      invFun := fun b ↦ Multiplicative.ofAdd ((p.1 : F) * (p.2 : F)⁻¹ * Multiplicative.toAdd b)
      left_inv := fun b ↦ by
        apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd]
        have h1 : (p.1 : F) ≠ 0 := p.1.ne_zero; have h2 : (p.2 : F) ≠ 0 := p.2.ne_zero; field_simp
      right_inv := fun b ↦ by
        apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd]
        have h1 : (p.1 : F) ≠ 0 := p.1.ne_zero; have h2 : (p.2 : F) ≠ 0 := p.2.ne_zero; field_simp
      map_mul' := fun b₁ b₂ ↦ by
        apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd, toAdd_mul]; ring }
  map_one' := MulEquiv.ext fun b ↦ by apply Multiplicative.toAdd.injective; simp
  map_mul' p q := MulEquiv.ext fun b ↦ by
    apply Multiplicative.toAdd.injective
    simp only [MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd,
      Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_inv_rev]; ring

@[simp] theorem autL1SubAct_apply (p : Fˣ × Fˣ) (b : Multiplicative F) :
    autL1SubAct p b = Multiplicative.ofAdd ((p.2 : F) * (p.1 : F)⁻¹ * Multiplicative.toAdd b) :=
  rfl

/-- Conjugation action of `Multiplicative F ⋊[autL1SubAct] (Fˣ × Fˣ)` on
`Multiplicative F × Multiplicative F` inside `Aut(L₁)`. -/
def autL1Act : (Multiplicative F ⋊[autL1SubAct] (Fˣ × Fˣ)) →*
    MulAut (Multiplicative F × Multiplicative F) where
  toFun g := addProdMulAut g.right.1
    (-((g.right.1 : F) ^ 2) * (g.right.2 : F)⁻¹ * Multiplicative.toAdd g.left)
    0 ((g.right.1 : F) ^ 2 * (g.right.2 : F)⁻¹) (by simp [g.right.1.ne_zero, g.right.2.ne_zero])
  map_one' := MulEquiv.ext fun x ↦ by ext <;> simp
  map_mul' g₁ g₂ := MulEquiv.ext fun x ↦ by
    have ha₁ : (g₁.right.1 : F) ≠ 0 := g₁.right.1.ne_zero
    have hd₁ : (g₁.right.2 : F) ≠ 0 := g₁.right.2.ne_zero
    have ha₂ : (g₂.right.1 : F) ≠ 0 := g₂.right.1.ne_zero
    have hd₂ : (g₂.right.2 : F) ≠ 0 := g₂.right.2.ne_zero
    ext <;> simp [MulAut.mul_apply] <;> field_simp; ring

/-- Abstract semidirect product decomposition
`Aut(L₁) ≃* (F⁺ × F⁺) ⋊ (F⁺ ⋊ (Fˣ × Fˣ))` (`Table 2`). -/
noncomputable def autL1_mulEquiv :
    ((Multiplicative F × Multiplicative F) ⋊[autL1Act]
      (Multiplicative F ⋊[autL1SubAct] (Fˣ × Fˣ))) ≃* LeibnizEquiv F (L1 F) (L1 F) :=
  autSemidirectOfComplement (cL1 F) (hjacL1 F) hcL1
    (G := Multiplicative F ⋊[autL1SubAct] (Fˣ × Fˣ))
    (fun g ↦ matL1 g.right.1 g.right.2 ((g.right.1 : F) * Multiplicative.toAdd g.left) 0 0)
    (fun g₁ g₂ ↦ by
      have ha₁ : (g₁.right.1 : F) ≠ 0 := g₁.right.1.ne_zero
      ext i j; rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [matL1] <;> field_simp)
    (fun g₁ g₂ h ↦ by
      have ha : g₁.right.1 = g₂.right.1 := Units.ext (by simpa [matL1] using congrFun₂ h 0 0)
      have hd : g₁.right.2 = g₂.right.2 := Units.ext (by simpa [matL1] using congrFun₂ h 1 1)
      have hb : (g₁.right.1 : F) * Multiplicative.toAdd g₁.left =
          (g₂.right.1 : F) * Multiplicative.toAdd g₂.left := by
        simpa [matL1] using congrFun₂ h 1 0
      rw [ha] at hb
      exact SemidirectProduct.ext
        (Multiplicative.toAdd.injective (mul_left_cancel₀ g₂.right.1.ne_zero hb))
        (Prod.ext ha hd))
    (fun g ↦ matL1_aut g.right.1.ne_zero g.right.2.ne_zero _ 0 0)
    (fun {r u g} hM ↦ by
      have ha : g.right.1 = 1 := Units.ext (by
        simpa [unitriangularMat, matL1] using (congrFun₂ hM 0 0).symm)
      have hd : g.right.2 = 1 := Units.ext (by
        simpa [unitriangularMat, matL1] using (congrFun₂ hM 1 1).symm)
      have hb : (g.right.1 : F) * Multiplicative.toAdd g.left = 0 := by
        simpa [unitriangularMat, matL1] using (congrFun₂ hM 1 0).symm
      rw [ha, Units.val_one, one_mul] at hb
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective hb) (Prod.ext ha hd))
    (fun M hM ↦ by
      rcases (xi_L1_mem_iff M).mp ((Leibniz3.xi_mem_iff (cL1 F) (hjacL1 F) M).mpr hM) with
        ⟨a, d, b, c, e, ha, hd, rfl⟩
      refine ⟨(c * d - b * e) / (a * d), e / d,
        ⟨Multiplicative.ofAdd (b / a), (Units.mk0 a ha, Units.mk0 d hd)⟩, ?_⟩
      ext i j; rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [unitriangularMat, matL1] <;> field_simp; ring)
    autL1Act
    (fun g r u ↦ by
      have ha : (g.right.1 : F) ≠ 0 := g.right.1.ne_zero
      have hd : (g.right.2 : F) ≠ 0 := g.right.2.ne_zero
      ext i j; rw [mat3_mul_apply, mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [matL1, unitriangularMat, autL1Act] <;> field_simp; ring)
end CaseL1

/-! ### `L₂`: `[a₁, a₁] = [a₁, a₂] = a₃` -/

section CaseL2
variable {F : Type u} [Field F]

/-- Parametric matrix in `Ξ(Aut(L₂))`. -/
def matL2 (a b c d : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![a, 0, 0], ![b, a + b, 0], ![c, d, a * (a + b)]]

private theorem hcL2 : IsNilpDimOneStructConst (cL2 F) :=
  isNilpDimOne_mk fun i j k _ ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cL2_apply]

private theorem matL2_aut {a b : F} (hab : a * (a + b) ≠ 0) (c d : F) :
    IsAutMat (cL2 F) (matL2 a b c d) :=
  ⟨by rw [Matrix.det_fin_three]; simp [matL2, hab],
   mat3_bracket_col hcL2 _ (by simp [matL2]) (by simp [matL2]) (by simp [matL2, cL2_apply]; ring)
     (by simp [matL2, cL2_apply]) (by simp [matL2, cL2_apply]) (by simp [matL2, cL2_apply])⟩

/-- Exact matrix description of `Ξ(Aut(L₂))` (`Table 2`). -/
theorem xi_L2_mem_iff (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L2 F) (L2 F),
      (Leibniz3.xi (cL2 F) (hjacL2 F) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
      ∃ (a b c d : F), a * (a + b) ≠ 0 ∧ M = matL2 a b c d := by
  rw [Leibniz3.xi_mem_iff]; constructor
  · rintro ⟨hdet, hlie⟩
    have h22 := bracket_col_entry hlie 2 2 2; have h02 := bracket_col_entry hlie 0 2 2
    have h12 := bracket_col_entry hlie 1 2 2; have h00_0 := bracket_col_entry hlie 0 0 0
    have h00_1 := bracket_col_entry hlie 0 0 1; have h00_2 := bracket_col_entry hlie 0 0 2
    have h10_2 := bracket_col_entry hlie 1 0 2; have h01_2 := bracket_col_entry hlie 0 1 2
    simp only [Fin.sum_univ_three, Fin.isValue, cL2_apply, Fin.reduceEq, and_self, and_false,
      false_and, or_true, or_false, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
      at h22 h02 h12 h00_0 h00_1 h00_2 h10_2 h01_2
    have hs : M 0 2 + M 1 2 = 0 := by
      by_contra hs
      have hm00 : M 0 0 = 0 :=
        (mul_eq_zero.mp (by linear_combination h02 : M 0 0 * (M 0 2 + M 1 2) = 0)).resolve_right hs
      have hm01 : M 0 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination h12 : M 0 1 * (M 0 2 + M 1 2) = 0)).resolve_right hs
      have hm02 : M 0 2 = 0 :=
        (mul_eq_zero.mp (by linear_combination h22 : M 0 2 * (M 0 2 + M 1 2) = 0)).resolve_right hs
      apply hdet; rw [Matrix.det_fin_three]; simp [hm00, hm01, hm02]
    have hm02 : M 0 2 = 0 := h00_0.symm; have hm12 : M 1 2 = 0 := h00_1.symm
    have hm22 : M 2 2 = M 0 0 * (M 0 0 + M 1 0) := by linear_combination -h00_2
    have hab_ne : M 0 0 * (M 0 0 + M 1 0) ≠ 0 :=
      hm22 ▸ right_ne_zero_of_mul (det_mul_entry22_ne_zero hdet hm02 hm12)
    have hm01 : M 0 1 = 0 := (mul_eq_zero.mp (by
      linear_combination h10_2 : M 0 1 * (M 0 0 + M 1 0) = 0)).resolve_right
      (right_ne_zero_of_mul hab_ne)
    have hm11 : M 1 1 = M 0 0 + M 1 0 := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination h01_2 + hm22 - M 0 0 * hm01 :
        M 0 0 * (M 1 1 - (M 0 0 + M 1 0)) = 0)).resolve_left (left_ne_zero_of_mul hab_ne))
    refine ⟨M 0 0, M 1 0, M 2 0, M 2 1, hab_ne, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [matL2, hm01, hm02, hm11, hm12, hm22]
  · rintro ⟨a, b, c, d, hab, rfl⟩; exact matL2_aut hab c d

/-- Conjugation action of `Fˣ × Fˣ` on `Multiplicative F × Multiplicative F` inside `Aut(L₂)`. -/
def autL2Act : (Fˣ × Fˣ) →* MulAut (Multiplicative F × Multiplicative F) where
  toFun p := addProdMulAut p.2 (-((p.2 : F) - p.1)) 0 p.1
    (by simp [mul_ne_zero p.2.ne_zero p.1.ne_zero])
  map_one' := MulEquiv.ext fun x ↦ by ext <;> simp
  map_mul' p q := MulEquiv.ext fun x ↦ by
    ext <;> simp only [MulAut.mul_apply, addProdMulAut_apply_fst, addProdMulAut_apply_snd,
      toAdd_ofAdd, Prod.fst_mul, Prod.snd_mul, Units.val_mul] <;> ring

/-- Abstract semidirect product decomposition `Aut(L₂) ≃* (F⁺ × F⁺) ⋊ (Fˣ × Fˣ)` (`Table 2`). -/
noncomputable def autL2_mulEquiv :
    ((Multiplicative F × Multiplicative F) ⋊[autL2Act] (Fˣ × Fˣ)) ≃*
      LeibnizEquiv F (L2 F) (L2 F) :=
  autSemidirectOfComplement (cL2 F) (hjacL2 F) hcL2 (fun p ↦ matL2 p.1 ((p.2 : F) - p.1) 0 0)
    (fun p q ↦ by
      ext i j; rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;> simp [matL2] <;> ring)
    (fun p q h ↦ Prod.ext (Units.ext (by simpa [matL2] using congrFun₂ h 0 0))
      (Units.ext (by simpa [matL2] using congrFun₂ h 1 1)))
    (fun p ↦ matL2_aut (by
      have h : (p.1 : F) * ((p.1 : F) + ((p.2 : F) - p.1)) = (p.1 : F) * p.2 := by ring
      rw [h]; exact mul_ne_zero p.1.ne_zero p.2.ne_zero) 0 0)
    (fun {r u p} hM ↦ Prod.ext
      (Units.ext (by simpa [unitriangularMat, matL2] using (congrFun₂ hM 0 0).symm))
      (Units.ext (by simpa [unitriangularMat, matL2] using (congrFun₂ hM 1 1).symm)))
    (fun M hM ↦ by
      rcases (xi_L2_mem_iff M).mp ((Leibniz3.xi_mem_iff (cL2 F) (hjacL2 F) M).mpr hM) with
        ⟨a, b, c, d, hab, rfl⟩
      have ha : a ≠ 0 := left_ne_zero_of_mul hab
      have hab' : a + b ≠ 0 := right_ne_zero_of_mul hab
      refine ⟨(c * (a + b) - b * d) / (a * (a + b)), d / (a + b),
        (Units.mk0 a ha, Units.mk0 (a + b) hab'), ?_⟩
      ext i j; rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [unitriangularMat, matL2] <;> field_simp; ring)
    autL2Act
    (fun p r u ↦ by
      have hp1 : (p.1 : F) ≠ 0 := p.1.ne_zero; have hp2 : (p.2 : F) ≠ 0 := p.2.ne_zero
      ext i j; rw [mat3_mul_apply, mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [matL2, unitriangularMat, autL2Act] <;> field_simp; ring)
end CaseL2

/-! ### `L₃(α)`: `[a₁, a₁] = [a₂, a₁] = a₃`, `[a₁, a₂] = α a₃` (`α ≠ 0, -1`) -/

section CaseL3
variable {F : Type u} [Field F]

/-- Generic parametric matrix in `Ξ(Aut(L₃(α)))`. -/
def matL3Generic (α α₁ β₂ α₃ β₃ : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![α₁, 0, 0], ![(β₂ - α₁) / (1 + α), β₂, 0], ![α₃, β₃, α₁ * β₂]]

/-- Exceptional parametric matrix in `Ξ(Aut(L₃(1)))` (`char F ≠ 2`). -/
def matL3Exceptional (α₁ α₂ α₃ β₃ : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![α₁, 2 * α₁, 0], ![α₂, -α₁, 0], ![α₃, β₃, α₁ * (α₁ + 2 * α₂)]]

private theorem hcL3 (α : F) : IsNilpDimOneStructConst (cL3 α) :=
  isNilpDimOne_mk fun i j k _ ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cL3_apply]

/-- In a field `F`, `(1 : F) ≠ -1` implies `(2 : F) ≠ 0`. -/
theorem two_ne_zero_of_one_ne_neg_one (h : (1 : F) ≠ -1) : (2 : F) ≠ 0 :=
  fun h2 ↦ h (by linear_combination h2)

private theorem matL3Generic_aut {α α₁ β₂ : F} (hα1 : α ≠ -1) (hα₁ : α₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (α₃ β₃ : F) : IsAutMat (cL3 α) (matL3Generic α α₁ β₂ α₃ β₃) := by
  have h1α : 1 + α ≠ 0 := fun h ↦ hα1 (by linear_combination h)
  exact ⟨by rw [Matrix.det_fin_three]; simp [matL3Generic, hα₁, hβ₂],
    mat3_bracket_col (hcL3 α) _ (by simp [matL3Generic]) (by simp [matL3Generic])
      (by simp [matL3Generic, cL3_apply]; field_simp; ring)
      (by simp [matL3Generic, cL3_apply])
      (by simp [matL3Generic, cL3_apply]; ring)
      (by simp [matL3Generic, cL3_apply])⟩

private theorem matL3Exceptional_aut {α₁ α₂ : F} (h : α₁ * (α₁ + 2 * α₂) ≠ 0) (α₃ β₃ : F) :
    IsAutMat (cL3 (1 : F)) (matL3Exceptional α₁ α₂ α₃ β₃) :=
  ⟨by rw [Matrix.det_fin_three]; convert neg_ne_zero.mpr (pow_ne_zero 2 h) using 1
      simp [matL3Exceptional]; ring,
   mat3_bracket_col (hcL3 (1 : F)) _ (by simp [matL3Exceptional]) (by simp [matL3Exceptional])
     (by simp [matL3Exceptional, cL3_apply]; ring) (by simp [matL3Exceptional, cL3_apply]; ring)
     (by simp [matL3Exceptional, cL3_apply]; ring) (by simp [matL3Exceptional, cL3_apply]; ring)⟩

private theorem xi_L3_char {α : F} (hα0 : α ≠ 0) (hα1 : α ≠ -1) (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L3 F α) (L3 F α),
      (Leibniz3.xi (cL3 α) (hjacL3 α) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
      (∃ (α₁ β₂ α₃ β₃ : F), α₁ ≠ 0 ∧ β₂ ≠ 0 ∧ M = matL3Generic α α₁ β₂ α₃ β₃) ∨
        (α = 1 ∧ ∃ (α₁ α₂ α₃ β₃ : F), α₁ * (α₁ + 2 * α₂) ≠ 0 ∧
          M = matL3Exceptional α₁ α₂ α₃ β₃) := by
  have h1α : 1 + α ≠ 0 := fun h ↦ hα1 (by linear_combination h)
  rw [Leibniz3.xi_mem_iff]; constructor
  · rintro ⟨hdet, hlie⟩
    have h22 := bracket_col_entry hlie 2 2 2; have h12 := bracket_col_entry hlie 1 2 2
    have h02 := bracket_col_entry hlie 0 2 2; have h00_2 := bracket_col_entry hlie 0 0 2
    have h10_2 := bracket_col_entry hlie 1 0 2; have h01_2 := bracket_col_entry hlie 0 1 2
    have h11_2 := bracket_col_entry hlie 1 1 2
    simp only [Fin.sum_univ_three, Fin.isValue, cL3_apply, Fin.reduceEq, and_self, and_false,
      false_and, or_true, or_false, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
      at h22 h12 h02 h00_2 h10_2 h01_2 h11_2
    have hm02 : M 0 2 = 0 := by
      by_contra hm02
      have hrel2 : M 0 2 + (1 + α) * M 1 2 = 0 := (mul_eq_zero.mp
        (by linear_combination h22 : M 0 2 * (M 0 2 + (1 + α) * M 1 2) = 0)).resolve_left hm02
      have hrel0 : (1 + α) * M 1 0 + M 0 0 = 0 := (mul_eq_zero.mp (by
        linear_combination (1 + α) * h02 - α * M 0 0 * hrel2 :
        M 0 2 * ((1 + α) * M 1 0 + M 0 0) = 0)).resolve_left hm02
      have hrel1 : (1 + α) * M 1 1 + M 0 1 = 0 := (mul_eq_zero.mp (by
        linear_combination (1 + α) * h12 - α * M 0 1 * hrel2 :
        M 0 2 * ((1 + α) * M 1 1 + M 0 1) = 0)).resolve_left hm02
      apply hdet; rw [Matrix.det_fin_three]
      linear_combination (M 1 1 * M 2 2 - M 1 2 * M 2 1) * hrel0 -
        (M 1 0 * M 2 2 - M 1 2 * M 2 0) * hrel1 + (M 1 0 * M 2 1 - M 1 1 * M 2 0) * hrel2
    have hm12 : M 1 2 = 0 := by
      by_contra hm12
      have hm00 : M 0 0 = 0 := (mul_eq_zero.mp (by
        linear_combination h02 - (M 0 0 + M 1 0) * hm02 :
        (α * M 1 2) * M 0 0 = 0)).resolve_left (mul_ne_zero hα0 hm12)
      have hm01 : M 0 1 = 0 := (mul_eq_zero.mp (by
        linear_combination h12 - (M 0 1 + M 1 1) * hm02 :
        (α * M 1 2) * M 0 1 = 0)).resolve_left (mul_ne_zero hα0 hm12)
      apply hdet; rw [Matrix.det_fin_three]; simp [hm00, hm01, hm02]
    have hdet' := det_mul_entry22_ne_zero hdet hm02 hm12
    have hm22_ne : M 2 2 ≠ 0 := right_ne_zero_of_mul hdet'
    have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := left_ne_zero_of_mul hdet'
    rcases mul_eq_zero.mp (by linear_combination h11_2 : M 0 1 * (M 0 1 + (1 + α) * M 1 1) = 0)
      with hm01 | hbeta_rel
    · have hm00_ne : M 0 0 ≠ 0 := fun h0 ↦ hdet2 (by rw [h0, hm01]; ring)
      have hm11_ne : M 1 1 ≠ 0 := fun h0 ↦ hdet2 (by rw [h0, hm01]; ring)
      have hm22 : M 2 2 = M 0 0 * M 1 1 :=
        by linear_combination -h10_2 + (M 0 0 + α * M 1 0) * hm01
      have hm10 : M 1 0 = (M 1 1 - M 0 0) / (1 + α) := eq_div_of_mul_eq h1α (by
        have h1 : (1 + α) * M 1 0 = M 1 1 - M 0 0 := sub_eq_zero.mp ((mul_eq_zero.mp
          (by linear_combination h00_2 + hm22 :
            M 0 0 * ((1 + α) * M 1 0 - (M 1 1 - M 0 0)) = 0)).resolve_left hm00_ne)
        linear_combination h1)
      left; refine ⟨M 0 0, M 1 1, M 2 0, M 2 1, hm00_ne, hm11_ne, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [matL3Generic, hm01, hm02, hm10, hm12, hm22]
    · have hm01_eq : M 0 1 = -(1 + α) * M 1 1 := by linear_combination hbeta_rel
      have hm11_ne : M 1 1 ≠ 0 := fun h0 ↦ hdet2 (by rw [hm01_eq, h0]; ring)
      have hlin_ne : M 0 0 + (1 + α) * M 1 0 ≠ 0 := fun h0 ↦ hdet2 (by
        have h : M 0 0 * M 1 1 - M 0 1 * M 1 0 = M 1 1 * (M 0 0 + (1 + α) * M 1 0) := by
          rw [hm01_eq]; ring
        rw [h, h0, mul_zero])
      have hm00_eq : M 0 0 = -α * M 1 1 := by
        have hz : M 0 0 + α * M 1 1 = 0 := (mul_eq_zero.mp (by
          have hd : (M 0 0 + α * M 1 1) * (M 0 0 + (1 + α) * M 1 0) =
              (M 0 0 ^ 2 + M 0 0 * M 1 0 + α * M 0 0 * M 1 0 - M 2 2) -
              (M 0 1 * M 0 0 + α * M 0 1 * M 1 0 + M 1 1 * M 0 0 - M 2 2) +
              (M 0 0 + α * M 1 0) * (M 0 1 + (1 + α) * M 1 1) := by ring
          rw [hd]
          linear_combination h00_2 - h10_2 + (M 0 0 + α * M 1 0) * hbeta_rel)).resolve_right
          hlin_ne
        linear_combination hz
      have hα_eq : α = 1 := by
        have h : M 1 1 * (α - 1) * (1 + α) * (M 0 0 + (1 + α) * M 1 0) = 0 := by
          have h1 := h01_2; have h2 := h00_2
          rw [hm00_eq, hm01_eq] at h1; rw [hm00_eq] at h2 ⊢
          linear_combination h1 - α * h2
        exact sub_eq_zero.mp (((mul_eq_zero.mp (((mul_eq_zero.mp
          ((mul_eq_zero.mp h).resolve_right hlin_ne)).resolve_right h1α))).resolve_left hm11_ne))
      have hm11_eq : M 1 1 = -M 0 0 := by rw [hm00_eq, hα_eq]; ring
      have hm01_eq' : M 0 1 = 2 * M 0 0 := by rw [hm01_eq, hm11_eq, hα_eq]; ring
      have hm22_eq : M 2 2 = M 0 0 * (M 0 0 + 2 * M 1 0) := by
        have hd : M 2 2 - M 0 0 * (M 0 0 + 2 * M 1 0) =
            -(M 0 0 ^ 2 + M 0 0 * M 1 0 + α * M 0 0 * M 1 0 - M 2 2) +
            (α - 1) * M 0 0 * M 1 0 := by ring
        linear_combination hd - h00_2 + M 0 0 * M 1 0 * hα_eq
      right; refine ⟨hα_eq, M 0 0, M 1 0, M 2 0, M 2 1, hm22_eq ▸ hm22_ne, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matL3Exceptional, hm01_eq', hm02, hm11_eq, hm12, hm22_eq]
  · rintro (⟨α₁, β₂, α₃, β₃, hα₁, hβ₂, rfl⟩ | ⟨rfl, α₁, α₂, α₃, β₃, hcond, rfl⟩)
    · exact matL3Generic_aut hα1 hα₁ hβ₂ α₃ β₃
    · exact matL3Exceptional_aut hcond α₃ β₃

/-- Exact matrix description of `Ξ(Aut(L₃(α)))` for `α ≠ 0, -1, 1` (`Theorem 3.1`). -/
theorem xi_L3_mem_iff_of_ne_one {α : F} (hα0 : α ≠ 0) (hα1 : α ≠ -1) (hα : α ≠ 1)
    (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L3 F α) (L3 F α),
      (Leibniz3.xi (cL3 α) (hjacL3 α) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
      ∃ (α₁ β₂ α₃ β₃ : F), α₁ ≠ 0 ∧ β₂ ≠ 0 ∧ M = matL3Generic α α₁ β₂ α₃ β₃ := by
  rw [xi_L3_char hα0 hα1]; exact ⟨fun h ↦ h.resolve_right fun ⟨h1, _⟩ ↦ hα h1, Or.inl⟩

/-- Exact matrix description of `Ξ(Aut(L₃(1)))` when `char F ≠ 2` (`Theorem 3.1`). -/
theorem xi_L3_one_mem_iff (h2 : (2 : F) ≠ 0) (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L3 F 1) (L3 F 1),
      (Leibniz3.xi (cL3 (1 : F)) (hjacL3 (1 : F)) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
      (∃ (α₁ β₂ α₃ β₃ : F), α₁ ≠ 0 ∧ β₂ ≠ 0 ∧ M = matL3Generic 1 α₁ β₂ α₃ β₃) ∨
        (∃ (α₁ α₂ α₃ β₃ : F), α₁ * (α₁ + 2 * α₂) ≠ 0 ∧
          M = matL3Exceptional α₁ α₂ α₃ β₃) := by
  have h11 : (1 : F) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  rw [xi_L3_char one_ne_zero h11]; simp

/-- Conjugation action of `Fˣ × Fˣ` on `Multiplicative F × Multiplicative F` inside
`Aut(L₃(α))` (`α ≠ -1`). -/
def autL3GenericAct {α : F} (hα1 : α ≠ -1) :
    (Fˣ × Fˣ) →* MulAut (Multiplicative F × Multiplicative F) where
  toFun p := addProdMulAut p.2 (-(((p.2 : F) - p.1) / (1 + α))) 0 p.1
    (by simp [mul_ne_zero p.2.ne_zero p.1.ne_zero])
  map_one' := MulEquiv.ext fun x ↦ by ext <;> simp
  map_mul' p q := MulEquiv.ext fun x ↦ by
    have h1α : 1 + α ≠ 0 := fun h ↦ hα1 (by linear_combination h)
    ext <;> simp only [MulAut.mul_apply, addProdMulAut_apply_fst, addProdMulAut_apply_snd,
      toAdd_ofAdd, Prod.fst_mul, Prod.snd_mul, Units.val_mul] <;> field_simp <;> ring

private theorem matL3Generic_comp_mul {α : F} (hα1 : α ≠ -1) (p q : Fˣ × Fˣ) :
    matL3Generic α ((p * q).1 : F) ((p * q).2 : F) 0 0 =
      matL3Generic α (p.1 : F) (p.2 : F) 0 0 * matL3Generic α (q.1 : F) (q.2 : F) 0 0 := by
  have h1α : 1 + α ≠ 0 := fun h ↦ hα1 (by linear_combination h)
  ext i j; rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
    simp [matL3Generic] <;> field_simp; ring

private theorem matL3Generic_factor {α : F} (hα0 : α ≠ 0) (hα1 : α ≠ -1) (hα : α ≠ 1)
    (M : Matrix (Fin 3) (Fin 3) F) (hM : IsAutMat (cL3 α) M) :
    ∃ (r u : F) (p : Fˣ × Fˣ),
      unitriangularMat r u * matL3Generic α (p.1 : F) (p.2 : F) 0 0 = M := by
  have h1α : 1 + α ≠ 0 := fun h ↦ hα1 (by linear_combination h)
  rcases (xi_L3_mem_iff_of_ne_one hα0 hα1 hα M).mp
    ((Leibniz3.xi_mem_iff (cL3 α) (hjacL3 α) M).mpr hM) with
    ⟨α₁, β₂, α₃, β₃, hα₁, hβ₂, rfl⟩
  refine ⟨(α₃ * β₂ * (1 + α) - β₃ * (β₂ - α₁)) / (α₁ * β₂ * (1 + α)), β₃ / β₂,
    (Units.mk0 α₁ hα₁, Units.mk0 β₂ hβ₂), ?_⟩
  ext i j; rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
    simp [unitriangularMat, matL3Generic] <;> field_simp; ring

private theorem matL3Generic_comm {α : F} (hα1 : α ≠ -1) (p : Fˣ × Fˣ) (r u : F) :
    matL3Generic α (p.1 : F) (p.2 : F) 0 0 * unitriangularMat r u = unitriangularMat
      (Multiplicative.toAdd
        (autL3GenericAct hα1 p (Multiplicative.ofAdd r, Multiplicative.ofAdd u)).1)
      (Multiplicative.toAdd
        (autL3GenericAct hα1 p (Multiplicative.ofAdd r, Multiplicative.ofAdd u)).2) *
      matL3Generic α (p.1 : F) (p.2 : F) 0 0 := by
  have h1α : 1 + α ≠ 0 := fun h ↦ hα1 (by linear_combination h)
  have hp1 : (p.1 : F) ≠ 0 := p.1.ne_zero; have hp2 : (p.2 : F) ≠ 0 := p.2.ne_zero
  ext i j; rw [mat3_mul_apply, mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
    simp [matL3Generic, unitriangularMat, autL3GenericAct] <;> field_simp; ring

/-- Abstract semidirect product decomposition `Aut(L₃(α)) ≃* (F⁺ × F⁺) ⋊ (Fˣ × Fˣ)` for
`α ≠ 0, -1, 1` (`Theorem 3.1`). -/
noncomputable def autL3_mulEquiv_of_ne_one {α : F} (hα0 : α ≠ 0) (hα1 : α ≠ -1) (hα : α ≠ 1) :
    ((Multiplicative F × Multiplicative F) ⋊[autL3GenericAct hα1] (Fˣ × Fˣ)) ≃*
      LeibnizEquiv F (L3 F α) (L3 F α) :=
  autSemidirectOfComplement (cL3 α) (hjacL3 α) (hcL3 α) (G := Fˣ × Fˣ)
    (fun p : Fˣ × Fˣ ↦ matL3Generic α (p.1 : F) (p.2 : F) 0 0)
    (matL3Generic_comp_mul hα1)
    (fun p q h ↦ Prod.ext (Units.ext (by simpa [matL3Generic] using congrFun₂ h 0 0))
      (Units.ext (by simpa [matL3Generic] using congrFun₂ h 1 1)))
    (fun p ↦ matL3Generic_aut hα1 p.1.ne_zero p.2.ne_zero 0 0)
    (fun {r u p} hM ↦ Prod.ext
      (Units.ext (by simpa [unitriangularMat, matL3Generic] using (congrFun₂ hM 0 0).symm))
      (Units.ext (by simpa [unitriangularMat, matL3Generic] using (congrFun₂ hM 1 1).symm)))
    (matL3Generic_factor hα0 hα1 hα)
    (autL3GenericAct hα1)
    (matL3Generic_comm hα1)

/-- Action of the order-two group `ℤˣ` interchanging the two `Fˣ` factors in `Aut(L₃(1))`. -/
@[expose] def autL3SwapAct : ℤˣ →* MulAut (Fˣ × Fˣ) where
  toFun σ :=
    { toFun := fun p ↦ if σ = 1 then p else (p.2, p.1)
      invFun := fun p ↦ if σ = 1 then p else (p.2, p.1)
      left_inv := fun p ↦ by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
      right_inv := fun p ↦ by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
      map_mul' := fun p q ↦ by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp }
  map_one' := MulEquiv.ext fun p ↦ by simp
  map_mul' σ₁ σ₂ := MulEquiv.ext fun p ↦ by
    rcases Int.units_eq_one_or σ₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or σ₂ with rfl | rfl <;> simp

@[simp] theorem autL3SwapAct_apply (σ : ℤˣ) (p : Fˣ × Fˣ) :
    autL3SwapAct σ p = if σ = 1 then p else (p.2, p.1) := rfl

/-- Conjugation action of `(Fˣ × Fˣ) ⋊[autL3SwapAct] ℤˣ` on
`Multiplicative F × Multiplicative F` inside `Aut(L₃(1))` (`char F ≠ 2`). -/
def autL3OneAct (h2 : (2 : F) ≠ 0) :
    ((Fˣ × Fˣ) ⋊[autL3SwapAct] ℤˣ) →* MulAut (Multiplicative F × Multiplicative F) where
  toFun g :=
    let l : F := g.left.1; let m : F := g.left.2
    addProdMulAut (if g.right = 1 then m else l)
      (if g.right = 1 then -((m - l) / 2) else (m - l) / 2)
      (if g.right = 1 then 0 else 2 * l) (if g.right = 1 then l else -l)
      (by
        have hl : l ≠ 0 := g.left.1.ne_zero; have hm : m ≠ 0 := g.left.2.ne_zero
        split_ifs
        · simpa using mul_ne_zero hm hl
        · have heq : l * -l - (m - l) / 2 * (2 * l) = -(l * m) := by field_simp; ring
          rw [heq]; exact neg_ne_zero.mpr (mul_ne_zero hl hm))
  map_one' := MulEquiv.ext fun x ↦ by ext <;> simp
  map_mul' g₁ g₂ := MulEquiv.ext fun x ↦ by
    rcases g₁ with ⟨⟨l₁, m₁⟩, σ₁⟩; rcases g₂ with ⟨⟨l₂, m₂⟩, σ₂⟩
    rcases Int.units_eq_one_or σ₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or σ₂ with rfl | rfl <;>
      (ext <;> simp [MulAut.mul_apply] <;> field_simp <;> ring)

/-- Matrix representative in `Ξ(Aut(L₃(1)))` of an element of `(Fˣ × Fˣ) ⋊ ℤˣ`. -/
def matL3OneComp (g : (Fˣ × Fˣ) ⋊[autL3SwapAct] ℤˣ) : Matrix (Fin 3) (Fin 3) F :=
  if g.right = 1 then
    ![![g.left.1, 0, 0], ![((g.left.2 : F) - g.left.1) / 2, g.left.2, 0],
      ![0, 0, (g.left.1 : F) * g.left.2]]
  else
    ![![g.left.1, 2 * g.left.1, 0], ![((g.left.2 : F) - g.left.1) / 2, -g.left.1, 0],
      ![0, 0, (g.left.1 : F) * g.left.2]]

private theorem matL3OneComp_one (l m : Fˣ) :
    matL3OneComp ⟨(l, m), 1⟩ = matL3Generic 1 (l : F) (m : F) 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL3OneComp, matL3Generic]
  ring

private theorem matL3OneComp_neg_one (h2 : (2 : F) ≠ 0) (l m : Fˣ) :
    matL3OneComp ⟨(l, m), -1⟩ = matL3Exceptional (l : F) (((m : F) - (l : F)) / 2) 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL3OneComp, matL3Exceptional]
  field_simp; ring

/-- Abstract semidirect product decomposition
`Aut(L₃(1)) ≃* (F⁺ × F⁺) ⋊ ((Fˣ × Fˣ) ⋊ C₂)` (`Theorem 3.1`). -/
noncomputable def autL3_one_mulEquiv (h2 : (2 : F) ≠ 0) :
    ((Multiplicative F × Multiplicative F) ⋊[autL3OneAct h2]
      ((Fˣ × Fˣ) ⋊[autL3SwapAct] ℤˣ)) ≃* LeibnizEquiv F (L3 F 1) (L3 F 1) := by
  have h11 : (1 : F) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  refine autSemidirectOfComplement (cL3 (1 : F)) (hjacL3 (1 : F)) (hcL3 (1 : F)) matL3OneComp
    (fun ⟨⟨l₁, m₁⟩, σ₁⟩ ⟨⟨l₂, m₂⟩, σ₂⟩ ↦ by
      rcases Int.units_eq_one_or σ₁ with rfl | rfl <;> rcases Int.units_eq_one_or σ₂ with rfl | rfl
      · have h : (⟨(l₁, m₁), 1⟩ : (Fˣ × Fˣ) ⋊[autL3SwapAct] ℤˣ) * ⟨(l₂, m₂), 1⟩ =
            ⟨(l₁ * l₂, m₁ * m₂), 1⟩ := SemidirectProduct.ext (by simp) (by simp)
        rw [h, matL3OneComp_one, matL3OneComp_one, matL3OneComp_one]; ext i j; rw [mat3_mul_apply]
        fin_cases i <;> fin_cases j <;> simp [matL3Generic, one_add_one_eq_two] <;> field_simp; ring
      · have h : (⟨(l₁, m₁), 1⟩ : (Fˣ × Fˣ) ⋊[autL3SwapAct] ℤˣ) * ⟨(l₂, m₂), -1⟩ =
            ⟨(l₁ * l₂, m₁ * m₂), -1⟩ := SemidirectProduct.ext (by simp) (by simp)
        rw [h, matL3OneComp_one, matL3OneComp_neg_one h2, matL3OneComp_neg_one h2]; ext i j
        rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
          simp [matL3Generic, matL3Exceptional, one_add_one_eq_two] <;> field_simp <;> ring
      · have h : (⟨(l₁, m₁), -1⟩ : (Fˣ × Fˣ) ⋊[autL3SwapAct] ℤˣ) * ⟨(l₂, m₂), 1⟩ =
            ⟨(l₁ * m₂, m₁ * l₂), -1⟩ := SemidirectProduct.ext (by simp) (by simp)
        rw [h, matL3OneComp_neg_one h2, matL3OneComp_one, matL3OneComp_neg_one h2]; ext i j
        rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
          simp [matL3Generic, matL3Exceptional, one_add_one_eq_two] <;> field_simp <;> ring
      · have h : (⟨(l₁, m₁), -1⟩ : (Fˣ × Fˣ) ⋊[autL3SwapAct] ℤˣ) * ⟨(l₂, m₂), -1⟩ =
            ⟨(l₁ * m₂, m₁ * l₂), 1⟩ := SemidirectProduct.ext (by simp) (by simp)
        rw [h, matL3OneComp_neg_one h2, matL3OneComp_neg_one h2, matL3OneComp_one]; ext i j
        rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
          simp [matL3Generic, matL3Exceptional, one_add_one_eq_two] <;> field_simp <;> ring)
    (fun ⟨⟨l₁, m₁⟩, σ₁⟩ ⟨⟨l₂, m₂⟩, σ₂⟩ h ↦ by
      have h01 := congrFun₂ h 0 1
      rcases Int.units_eq_one_or σ₁ with rfl | rfl <;> rcases Int.units_eq_one_or σ₂ with rfl | rfl
      · exact SemidirectProduct.ext (Prod.ext
          (Units.ext (by simpa [matL3OneComp] using congrFun₂ h 0 0))
          (Units.ext (by simpa [matL3OneComp] using congrFun₂ h 1 1))) rfl
      · exfalso; exact mul_ne_zero h2 l₂.ne_zero (by simpa [matL3OneComp] using h01)
      · exfalso; exact mul_ne_zero h2 l₁.ne_zero (by simpa [matL3OneComp] using h01)
      · have hl : l₁ = l₂ := Units.ext (by simpa [matL3OneComp] using congrFun₂ h 0 0)
        have hlm : (l₁ : F) * m₁ = (l₂ : F) * m₂ := by simpa [matL3OneComp] using congrFun₂ h 2 2
        rw [hl] at hlm
        exact SemidirectProduct.ext (Prod.ext hl
          (Units.ext (mul_left_cancel₀ l₂.ne_zero hlm))) rfl)
    (fun ⟨⟨l, m⟩, σ⟩ ↦ by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [matL3OneComp_one]; exact matL3Generic_aut h11 l.ne_zero m.ne_zero 0 0
      · rw [matL3OneComp_neg_one h2]
        have hc : (l : F) * ((l : F) + 2 * (((m : F) - (l : F)) / 2)) ≠ 0 := by
          have h : (l : F) * ((l : F) + 2 * (((m : F) - (l : F)) / 2)) = (l : F) * (m : F) := by
            field_simp; ring
          rw [h]; exact mul_ne_zero l.ne_zero m.ne_zero
        exact matL3Exceptional_aut hc 0 0)
    (fun {r u} ⟨⟨l, m⟩, σ⟩ hM ↦ by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact SemidirectProduct.ext (Prod.ext
          (Units.ext (by simpa [unitriangularMat, matL3OneComp] using (congrFun₂ hM 0 0).symm))
          (Units.ext (by simpa [unitriangularMat, matL3OneComp] using (congrFun₂ hM 1 1).symm))) rfl
      · exfalso; exact mul_ne_zero h2 l.ne_zero
          (by simpa [unitriangularMat, matL3OneComp] using (congrFun₂ hM 0 1).symm))
    (fun M hM ↦ by
      rcases (xi_L3_one_mem_iff h2 M).mp
        ((Leibniz3.xi_mem_iff (cL3 (1 : F)) (hjacL3 (1 : F)) M).mpr hM) with
        ⟨α₁, β₂, α₃, β₃, hα₁, hβ₂, rfl⟩ | ⟨α₁, α₂, α₃, β₃, hc, rfl⟩
      · refine ⟨(α₃ - (β₃ / β₂) * ((β₂ - α₁) / (1 + 1))) / α₁, β₃ / β₂,
          ⟨(Units.mk0 α₁ hα₁, Units.mk0 β₂ hβ₂), 1⟩, ?_⟩
        ext i j; rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
          simp [unitriangularMat, matL3OneComp, matL3Generic, one_add_one_eq_two] <;>
          field_simp; ring
      · have ha : α₁ ≠ 0 := left_ne_zero_of_mul hc
        have hs : α₁ + 2 * α₂ ≠ 0 := right_ne_zero_of_mul hc
        have hs' : α₁ + α₂ * 2 ≠ 0 := fun h ↦ hs (by linear_combination h)
        refine ⟨(α₁ * α₃ + α₂ * β₃) / (α₁ * (α₁ + 2 * α₂)), (2 * α₃ - β₃) / (α₁ + 2 * α₂),
          ⟨(Units.mk0 α₁ ha, Units.mk0 (α₁ + 2 * α₂) hs), -1⟩, ?_⟩
        ext i j; rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
          simp [unitriangularMat, matL3OneComp, matL3Exceptional] <;> field_simp <;> ring)
    (autL3OneAct h2)
    (fun ⟨⟨l, m⟩, σ⟩ r u ↦ by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [matL3OneComp_one]; ext i j; rw [mat3_mul_apply, mat3_mul_apply]
        fin_cases i <;> fin_cases j <;>
          simp [matL3Generic, unitriangularMat, autL3OneAct, one_add_one_eq_two] <;>
          field_simp; ring
      · rw [matL3OneComp_neg_one h2]; ext i j; rw [mat3_mul_apply, mat3_mul_apply]
        fin_cases i <;> fin_cases j <;>
          simp [matL3Exceptional, unitriangularMat, autL3OneAct] <;> ring)
end CaseL3

/-! ### `L₄`: `[a₁, a₁] = [a₂, a₁] = a₃`, `[a₁, a₂] = -a₃` -/

section CaseL4
variable {F : Type u} [Field F]

/-- Parametric matrix in `Ξ(Aut(L₄))`. -/
def matL4 (α₁ α₂ α₃ β₃ : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![α₁, 0, 0], ![α₂, α₁, 0], ![α₃, β₃, α₁ ^ 2]]

private theorem hcL4 : IsNilpDimOneStructConst (cL4 F) :=
  isNilpDimOne_mk fun i j k _ ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cL4_apply]

private theorem matL4_aut {α₁ : F} (hα₁ : α₁ ≠ 0) (α₂ α₃ β₃ : F) :
    IsAutMat (cL4 F) (matL4 α₁ α₂ α₃ β₃) :=
  ⟨by rw [Matrix.det_fin_three]; simp [matL4, hα₁],
   mat3_bracket_col hcL4 _ (by simp [matL4]) (by simp [matL4]) (by simp [matL4, cL4_apply])
     (by simp [matL4, cL4_apply]; ring) (by simp [matL4, cL4_apply]; ring)
     (by simp [matL4, cL4_apply])⟩

/-- Exact matrix description of `Ξ(Aut(L₄))` in every characteristic (`Theorem 3.2`). -/
theorem xi_L4_mem_iff (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L4 F) (L4 F),
      (Leibniz3.xi (cL4 F) (hjacL4 F) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
      ∃ (α₁ α₂ α₃ β₃ : F), α₁ ≠ 0 ∧ M = matL4 α₁ α₂ α₃ β₃ := by
  rw [Leibniz3.xi_mem_iff]; constructor
  · rintro ⟨hdet, hlie⟩
    have h22 := bracket_col_entry hlie 2 2 2; have h02 := bracket_col_entry hlie 0 2 2
    have h12 := bracket_col_entry hlie 1 2 2; have h11 := bracket_col_entry hlie 1 1 2
    have h00_2 := bracket_col_entry hlie 0 0 2; have h10_2 := bracket_col_entry hlie 1 0 2
    simp only [Fin.sum_univ_three, Fin.isValue, cL4_apply, Fin.reduceEq, and_self, and_false,
      false_and, or_true, or_false, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one,
      mul_neg] at h22 h02 h12 h11 h00_2 h10_2
    have hm02 : M 0 2 = 0 := sq_eq_zero_iff.mp (by linear_combination h22 : M 0 2 ^ 2 = 0)
    have hm12 : M 1 2 = 0 := by
      by_contra hm12
      have hm00 : M 0 0 = 0 := (mul_eq_zero.mp (by
        linear_combination -h02 + (M 0 0 + M 1 0) * hm02 : M 0 0 * M 1 2 = 0)).resolve_right hm12
      have hm01 : M 0 1 = 0 := (mul_eq_zero.mp (by
        linear_combination -h12 + (M 0 1 + M 1 1) * hm02 : M 0 1 * M 1 2 = 0)).resolve_right hm12
      apply hdet; rw [Matrix.det_fin_three]; simp [hm00, hm01, hm02]
    have hm01 : M 0 1 = 0 := sq_eq_zero_iff.mp (by linear_combination h11 : M 0 1 ^ 2 = 0)
    have hdet' : M 0 0 * M 1 1 * M 2 2 ≠ 0 := by
      convert det_mul_entry22_ne_zero hdet hm02 hm12 using 1; rw [hm01]; ring
    have hm00_ne : M 0 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hdet')
    have hm22 : M 2 2 = M 0 0 ^ 2 := by linear_combination -h00_2
    rw [hm01] at h10_2
    have hm11 : M 1 1 = M 0 0 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination h10_2 + hm22 :
        M 0 0 * (M 1 1 - M 0 0) = 0)).resolve_left hm00_ne)
    refine ⟨M 0 0, M 1 0, M 2 0, M 2 1, hm00_ne, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [matL4, hm01, hm02, hm11, hm12, hm22]
  · rintro ⟨α₁, α₂, α₃, β₃, hα₁, rfl⟩; exact matL4_aut hα₁ α₂ α₃ β₃

/-- Conjugation action of `Multiplicative F × Fˣ` on `Multiplicative F × Multiplicative F`
inside `Aut(L₄)`. -/
def autL4Act : (Multiplicative F × Fˣ) →* MulAut (Multiplicative F × Multiplicative F) where
  toFun p := addProdMulAut p.2 (-(p.2 : F) * Multiplicative.toAdd p.1) 0 p.2
    (by simp [mul_ne_zero p.2.ne_zero p.2.ne_zero])
  map_one' := MulEquiv.ext fun x ↦ by ext <;> simp
  map_mul' p q := MulEquiv.ext fun x ↦ by
    ext <;> simp only [MulAut.mul_apply, addProdMulAut_apply_fst, addProdMulAut_apply_snd,
      toAdd_ofAdd, toAdd_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul] <;> ring

/-- Abstract semidirect product decomposition `Aut(L₄) ≃* (F⁺ × F⁺) ⋊ (F⁺ × Fˣ)` in every
characteristic (`Theorem 3.2`). -/
noncomputable def autL4_mulEquiv :
    ((Multiplicative F × Multiplicative F) ⋊[autL4Act] (Multiplicative F × Fˣ)) ≃*
      LeibnizEquiv F (L4 F) (L4 F) :=
  autSemidirectOfComplement (cL4 F) (hjacL4 F) hcL4
    (fun p ↦ matL4 p.2 (Multiplicative.toAdd p.1 * p.2) 0 0)
    (fun p q ↦ by
      ext i j; rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;> simp [matL4] <;> ring)
    (fun p q h ↦ by
      have h2 : p.2 = q.2 := Units.ext (by simpa [matL4] using congrFun₂ h 0 0)
      have h10 : Multiplicative.toAdd p.1 * (p.2 : F) = Multiplicative.toAdd q.1 * (q.2 : F) := by
        simpa [matL4] using congrFun₂ h 1 0
      rw [h2] at h10
      exact Prod.ext (Multiplicative.toAdd.injective (mul_right_cancel₀ q.2.ne_zero h10)) h2)
    (fun p ↦ matL4_aut p.2.ne_zero _ 0 0)
    (fun {r u p} hM ↦ by
      have h2 : p.2 = 1 := Units.ext (by
        simpa [unitriangularMat, matL4] using (congrFun₂ hM 0 0).symm)
      have h10 : Multiplicative.toAdd p.1 * (p.2 : F) = 0 := by
        simpa [unitriangularMat, matL4] using (congrFun₂ hM 1 0).symm
      rw [h2, Units.val_one, mul_one] at h10
      exact Prod.ext (Multiplicative.toAdd.injective h10) h2)
    (fun M hM ↦ by
      rcases (xi_L4_mem_iff M).mp ((Leibniz3.xi_mem_iff (cL4 F) (hjacL4 F) M).mpr hM) with
        ⟨α₁, α₂, α₃, β₃, hα₁, rfl⟩
      have hα₁2 : α₁ ^ 2 ≠ 0 := pow_ne_zero 2 hα₁
      refine ⟨(α₁ * α₃ - α₂ * β₃) / α₁ ^ 2, β₃ / α₁,
        (Multiplicative.ofAdd (α₂ / α₁), Units.mk0 α₁ hα₁), ?_⟩
      ext i j; rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [unitriangularMat, matL4] <;> field_simp; ring)
    autL4Act
    (fun p r u ↦ by
      have hl : (p.2 : F) ≠ 0 := p.2.ne_zero
      ext i j; rw [mat3_mul_apply, mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [matL4, unitriangularMat, autL4Act] <;> field_simp; ring)
end CaseL4

end Papers.arxiv_2609_24320
