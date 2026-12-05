module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson Porto, Marcelo Veloso, "On the
   Isotropy Groups of Locally Finite Derivations of Laurent Polynomial Algebras",
   arXiv:2610.12777, https://arxiv.org/abs/2610.12777v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.Laurent
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Section 1: Automorphisms and Locally Finite Derivations of Laurent Polynomial Algebras

Formalization of Section 1 of Anderson Porto and Marcelo Veloso, *"On the Isotropy Groups of
Locally Finite Derivations of Laurent Polynomial Algebras"* (`arXiv:2610.12777`, 2026-10-08):

1. **Units and induced action on the exponent lattice**:
   `laurentAlgebra_isUnit_iff` shows `(A_n)ˣ = {λ x^α | λ ∈ kˣ, α ∈ ℤ^n}`,
   `laurentScalarUnitsSubgroup` identifies the scalar unit subgroup `kˣ ⊆ (A_n)ˣ`,
   and `laurentUnitsQuotientEquiv` exhibits
   `(A_n)ˣ / kˣ ≃* Multiplicative (Fin n → ℤ)` on which `ρ ∈ Aut_k(A_n)` acts via
   `laurentAutMatrixHom k (Fin n) ρ`.
2. **Automorphism classification and two-dimensional example**:
   `existsUnique_laurentAlgebraAut` proves every `k`-algebra automorphism `ρ` of
   `A_n = AddMonoidAlgebra k (Fin n → ℤ)` is uniquely `laurentAut λ M_ρ`, acting on arbitrary
   monomials by `ρ(x^α) = λ^α x^{M_ρ α}`; `laurentAutFinTwoMat`,
   `exists_params_laurentAut_finTwo`, and `exists_laurentAut_finTwo_iff` formalize the
   two-dimensional determinant `±1` characterization.
3. **Locally finite derivations**: `thm_locallyFinite_laurentDeriv` (`th:LFD-Laurent`)
   characterizes locally finite `k`-derivations over characteristic-zero fields as weighted Euler
   derivations `D_μ = ∑ i, μ_i E_i`, proves diagonal monomial action
   `D_μ(x^α) = (μ^T α) x^α`, constructs the finite-dimensional `D_μ`-invariant support span
   `supportMonomialSubspace`, and establishes full isotropy for `μ = 0`.
4. **Domain witnesses** over `ℚ[x_0^{±1}, x_1^{±1}]` and `ℚ[x_0^{±1}, x_1^{±1}, x_2^{±1}]`.

## Main declarations

- `Papers.arxiv_2610_12777.laurentAlgebra_isUnit_iff`,
  `Papers.arxiv_2610_12777.laurentScalarUnitsSubgroup`,
  `Papers.arxiv_2610_12777.laurentUnitsQuotientEquiv`,
  `Papers.arxiv_2610_12777.laurentAut_quotient_action`: units of `A_n`, quotient
  `(A_n)ˣ / kˣ ≃ ℤ^n`, and induced matrix action.
- `Papers.arxiv_2610_12777.existsUnique_laurentAlgebraAut`,
  `Papers.arxiv_2610_12777.laurentAut_apply_monomial`,
  `Papers.arxiv_2610_12777.laurentAutFinTwoMat`,
  `Papers.arxiv_2610_12777.exists_params_laurentAut_finTwo`,
  `Papers.arxiv_2610_12777.exists_laurentAut_finTwo_iff`: monomial–matrix classification of
  `Aut_k(A_n)` and explicit `n = 2` example.
- `Papers.arxiv_2610_12777.thm_locallyFinite_laurentDeriv`,
  `Papers.arxiv_2610_12777.existsUnique_weight_of_isLocallyFinite`,
  `Papers.arxiv_2610_12777.supportMonomialSubspace`,
  `Papers.arxiv_2610_12777.isotropySubgroup_zero_weight`: Zhao's classification,
  finite-dimensional invariant support subspaces, and `μ = 0` isotropy.

## Source correspondence

- `Iso-LFD-Laurent.tex` (`arXiv:2610.12777`), Section 1:
  - Subsection 1.1 (`lines 203–230`): `laurentAlgebra_isUnit_iff`, `laurentScalarUnitsSubgroup`,
    `laurentUnitsQuotientEquiv`, `laurentAut_quotient_action`, `existsUnique_laurentAlgebraAut`,
    `laurentAut_apply_monomial`.
  - Example (`lines 232–243`): `laurentAutFinTwoMat`, `exists_params_laurentAut_finTwo`,
    `exists_laurentAut_finTwo_iff`, `existsUnique_laurentAut_finTwo`.
  - Subsection 1.2 & Theorem `\label{th:LFD-Laurent}` (`lines 247–277`):
    `laurentEulerDeriv_apply_monomial`, `thm_locallyFinite_laurentDeriv`,
    `existsUnique_weight_of_isLocallyFinite`, `laurentWeightedEulerDeriv_apply_monomial`,
    `supportMonomialSubspace`, `laurentWeightedEulerDeriv_mem_supportMonomialSubspace`,
    `isotropySubgroup_zero_weight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12777

open AddMonoidAlgebra
open scoped Matrix

/-! ### 1.1 Units, exponent quotient, and automorphisms of `A_n` -/

section Automorphisms

variable (k : Type*) (n : ℕ) [Field k]

/-- The normal subgroup of scalar units `kˣ` embedded inside `(AddMonoidAlgebra k (Fin n → ℤ))ˣ`. -/
noncomputable def laurentScalarUnitsSubgroup :
    Subgroup (AddMonoidAlgebra k (Fin n → ℤ))ˣ :=
  (Units.map (Algebra.ofId k (AddMonoidAlgebra k (Fin n → ℤ))).toMonoidHom).range

/-- Definitional unfolding of `laurentScalarUnitsSubgroup`. -/
theorem laurentScalarUnitsSubgroup_def :
    laurentScalarUnitsSubgroup k n =
      (Units.map (Algebra.ofId k (AddMonoidAlgebra k (Fin n → ℤ))).toMonoidHom).range := by
  rfl

instance instNormalLaurentScalarUnitsSubgroup :
    (laurentScalarUnitsSubgroup k n).Normal :=
  ⟨fun g hg h ↦ by
    rw [mul_comm h g, mul_assoc, mul_inv_cancel, mul_one]
    exact hg⟩

@[simp, grind =]
theorem mem_laurentScalarUnitsSubgroup_iff {u : (AddMonoidAlgebra k (Fin n → ℤ))ˣ} :
    u ∈ laurentScalarUnitsSubgroup k n ↔
      ∃ c : kˣ, (u : AddMonoidAlgebra k (Fin n → ℤ)) =
        (c : k) • (1 : AddMonoidAlgebra k (Fin n → ℤ)) := by
  rw [laurentScalarUnitsSubgroup_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    simp [Algebra.algebraMap_eq_smul_one]
  · rintro ⟨c, hc⟩
    refine ⟨c, Units.ext ?_⟩
    simpa [Algebra.algebraMap_eq_smul_one] using hc.symm

/-- Every unit of `A_n = AddMonoidAlgebra k (Fin n → ℤ)` is a nonzero scalar multiple of a Laurent
monomial. -/
theorem laurentAlgebra_isUnit_iff (f : AddMonoidAlgebra k (Fin n → ℤ)) :
    IsUnit f ↔ ∃ (c : kˣ) (α : Fin n → ℤ), f = (c : k) • single α 1 :=
  laurent_isUnit_iff_exists_smul_single k f

/-- Canonical group isomorphism `(A_n)ˣ / kˣ ≃* Multiplicative (Fin n → ℤ)` identifying the
quotient of Laurent units modulo scalars with the exponent lattice `ℤ^n`. -/
noncomputable def laurentUnitsQuotientEquiv :
    ((AddMonoidAlgebra k (Fin n → ℤ))ˣ ⧸ laurentScalarUnitsSubgroup k n) ≃*
      Multiplicative (Fin n → ℤ) where
  toFun := QuotientGroup.lift (laurentScalarUnitsSubgroup k n)
    ((MonoidHom.snd kˣ (Multiplicative (Fin n → ℤ))).comp (laurentUnitsEquiv k).toMonoidHom)
    (fun u hu ↦ by
      rw [mem_laurentScalarUnitsSubgroup_iff] at hu
      obtain ⟨c, hc⟩ := hu
      have hcoe : (u : AddMonoidAlgebra k (Fin n → ℤ)) = (c : k) • single (0 : Fin n → ℤ) 1 := by
        rw [hc, one_def]
      have hu_eq : u = (laurentUnitsEquiv k).symm (c, Multiplicative.ofAdd 0) :=
        Units.ext (by rw [laurentUnitsEquiv_symm_apply, hcoe])
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hu_eq,
        MulEquiv.apply_symm_apply]
      rfl)
  invFun α := QuotientGroup.mk (laurentUnit k (Multiplicative.toAdd α))
  left_inv q := QuotientGroup.induction_on q fun u ↦ by
    rw [QuotientGroup.lift_mk, QuotientGroup.eq, mem_laurentScalarUnitsSubgroup_iff]
    set p := laurentUnitsEquiv k u
    have hu_eq :
        u = (laurentUnitsEquiv k).symm (p.1, Multiplicative.ofAdd (Multiplicative.toAdd p.2)) :=
      ((laurentUnitsEquiv k).symm_apply_apply u).symm
    have hcoe : (u : AddMonoidAlgebra k (Fin n → ℤ)) =
        (p.1 : k) • single (Multiplicative.toAdd p.2) 1 := by
      conv_lhs => rw [hu_eq, laurentUnitsEquiv_symm_apply]
    refine ⟨p.1, ?_⟩
    have h2 : (((MonoidHom.snd kˣ (Multiplicative (Fin n → ℤ))).comp
        (laurentUnitsEquiv k).toMonoidHom) u) = p.2 := rfl
    rw [h2, Units.val_mul, ← laurentUnit_neg, coe_laurentUnit, hcoe, mul_smul_comm,
      single_mul_single, neg_add_cancel, mul_one, one_def]
  right_inv α := by
    change ((laurentUnitsEquiv k) (laurentUnit k (Multiplicative.toAdd α))).2 = α
    have hcoe : (laurentUnit k (Multiplicative.toAdd α) : AddMonoidAlgebra k (Fin n → ℤ)) =
        (1 : kˣ).1 • single (Multiplicative.toAdd α) 1 := by
      rw [coe_laurentUnit, Units.val_one, one_smul]
    have hu : laurentUnit k (Multiplicative.toAdd α) =
        (laurentUnitsEquiv k).symm (1, Multiplicative.ofAdd (Multiplicative.toAdd α)) :=
      Units.ext (by rw [laurentUnitsEquiv_symm_apply, hcoe])
    rw [hu, MulEquiv.apply_symm_apply]
    exact ofAdd_toAdd α
  map_mul' x y := by
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b => simp only [← QuotientGroup.mk_mul, QuotientGroup.lift_mk, map_mul]

@[simp]
theorem laurentUnitsQuotientEquiv_mk_laurentUnit (α : Fin n → ℤ) :
    laurentUnitsQuotientEquiv k n (QuotientGroup.mk (laurentUnit k α)) =
      Multiplicative.ofAdd α := by
  change ((laurentUnitsEquiv k) (laurentUnit k α)).2 = Multiplicative.ofAdd α
  have hcoe : (laurentUnit k α : AddMonoidAlgebra k (Fin n → ℤ)) = (1 : kˣ).1 • single α 1 := by
    rw [coe_laurentUnit, Units.val_one, one_smul]
  have hu : laurentUnit k α = (laurentUnitsEquiv k).symm (1, Multiplicative.ofAdd α) :=
    Units.ext (by rw [laurentUnitsEquiv_symm_apply, hcoe])
  rw [hu, MulEquiv.apply_symm_apply]

@[simp]
theorem laurentUnitsQuotientEquiv_symm_apply (α : Fin n → ℤ) :
    (laurentUnitsQuotientEquiv k n).symm (Multiplicative.ofAdd α) =
      QuotientGroup.mk (laurentUnit k α) := by
  apply (laurentUnitsQuotientEquiv k n).injective
  rw [MulEquiv.apply_symm_apply, laurentUnitsQuotientEquiv_mk_laurentUnit]

/-- Every `k`-algebra automorphism `ρ` of `A_n` induces multiplication by `M_ρ` on the unit
quotient `(A_n)ˣ / kˣ ≃ ℤ^n`. -/
theorem laurentAut_quotient_action
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ))
    (α : Fin n → ℤ) :
    laurentUnitsQuotientEquiv k n
        (QuotientGroup.mk (Units.map (ρ : AddMonoidAlgebra k (Fin n → ℤ) →* _)
          (laurentUnit k α))) =
      Multiplicative.ofAdd ((laurentAutMatrixHom k (Fin n) ρ).val *ᵥ α) := by
  let scale := laurentAutScale k (Fin n) ρ
  let M := laurentAutMatrixHom k (Fin n) ρ
  have hρ : ρ = laurentAut scale M := eq_laurentAut_scale_matrix k (Fin n) ρ
  let u₀ : (AddMonoidAlgebra k (Fin n → ℤ))ˣ :=
    Units.map (Algebra.ofId k (AddMonoidAlgebra k (Fin n → ℤ))).toMonoidHom (scalePow scale α)
  have hu : Units.map (ρ : AddMonoidAlgebra k (Fin n → ℤ) →* _) (laurentUnit k α) =
      u₀ * laurentUnit k (M.val *ᵥ α) := by
    apply Units.ext
    rw [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul, coe_laurentUnit, coe_laurentUnit]
    change ρ (single α 1) =
      algebraMap k (AddMonoidAlgebra k (Fin n → ℤ)) (scalePow scale α : k) *
        single (M.val *ᵥ α) 1
    rw [hρ, laurentAut_single, one_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hu, QuotientGroup.mk_mul, map_mul]
  have hu₀ : u₀ ∈ laurentScalarUnitsSubgroup k n := ⟨scalePow scale α, rfl⟩
  rw [(QuotientGroup.eq_one_iff u₀).mpr hu₀, map_one, one_mul,
    laurentUnitsQuotientEquiv_mk_laurentUnit]

/-- Every `k`-algebra automorphism `ρ` of `A_n` has the monomial–matrix form `laurentAut λ M`
for a unique scaling tuple `λ : Fin n → kˣ` and unimodular matrix `M ∈ GL (Fin n) ℤ`. -/
theorem existsUnique_laurentAlgebraAut
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    ∃! p : (Fin n → kˣ) × Matrix.GeneralLinearGroup (Fin n) ℤ, ρ = laurentAut p.1 p.2 :=
  existsUnique_laurentAut k (Fin n) ρ

/-- An automorphism `ρ : Aut_k(A_n)` equals `laurentAut scale M` if and only if it maps each
generator `x_i` to `(scale i) • x^{M e_i}`. -/
theorem laurentAut_eq_iff_on_laurentX
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ))
    (scale : Fin n → kˣ) (M : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    ρ = laurentAut scale M ↔
      ∀ i : Fin n, ρ (laurentX k i) = (scale i : k) • single (M.val.col i) 1 := by
  refine ⟨fun h i ↦ h ▸ laurentAut_laurentX scale M i, fun h ↦ ?_⟩
  obtain ⟨⟨s, M'⟩, rfl, -⟩ := existsUnique_laurentAlgebraAut k n ρ
  have hcol : ∀ i : Fin n, s i = scale i ∧ M'.val.col i = M.val.col i := fun i ↦ by
    have hi := h i
    rw [laurentAut_laurentX, smul_single, smul_single, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one] at hi
    obtain ⟨hm, hc⟩ := (single_inj.mp hi).resolve_right (fun hc ↦ (s i).ne_zero hc.1)
    exact ⟨Units.ext hc, hm⟩
  have hs : s = scale := funext fun i ↦ (hcol i).1
  have hM : M' = M := Matrix.GeneralLinearGroup.ext fun r c ↦ congrFun (hcol c).2 r
  rw [hs, hM]

/-- Monomial action formula `ρ(x^α) = (∏ i, λ_i^{α_i}) • x^{M_ρ α}` for any
`ρ ∈ Aut_k(A_n)` and `α ∈ ℤ^n`. -/
theorem laurentAut_apply_monomial
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ))
    (α : Fin n → ℤ) :
    ρ (single α 1) =
      (((∏ i : Fin n, laurentAutScale k (Fin n) ρ i ^ α i : kˣ) : k)) •
        single ((laurentAutMatrixHom k (Fin n) ρ).val *ᵥ α) 1 := by
  have hρ : ρ = laurentAut (laurentAutScale k (Fin n) ρ) (laurentAutMatrixHom k (Fin n) ρ) :=
    eq_laurentAut_scale_matrix k (Fin n) ρ
  conv_lhs => rw [hρ, laurentAut_single, one_mul, scalePow_def]

end Automorphisms

/-! ### 1.1 Example in dimension two -/

section ExampleTwoDim

/-- Unimodular `2 × 2` integer matrix `[[a, b], [c, d]]` determined by `a * d - b * c = ±1`. -/
def laurentAutFinTwoMat (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
  inv := Matrix.of fun i j : Fin 2 ↦
    (a * d - b * c) * (if i = 0 then (if j = 0 then d else -b) else (if j = 0 then -c else a))
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
        rcases hdet with h | h <;> nlinarith
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
        rcases hdet with h | h <;> nlinarith

/-- Definitional unfolding of `laurentAutFinTwoMat`. -/
theorem laurentAutFinTwoMat_def (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) (i j : Fin 2) :
    (laurentAutFinTwoMat a b c d hdet).val i j =
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := by
  rfl

@[simp, grind =]
theorem laurentAutFinTwoMat_apply_zero_zero (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (laurentAutFinTwoMat a b c d hdet).val 0 0 = a := by
  rfl

@[simp, grind =]
theorem laurentAutFinTwoMat_apply_zero_one (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (laurentAutFinTwoMat a b c d hdet).val 0 1 = b := by
  rfl

@[simp, grind =]
theorem laurentAutFinTwoMat_apply_one_zero (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (laurentAutFinTwoMat a b c d hdet).val 1 0 = c := by
  rfl

@[simp, grind =]
theorem laurentAutFinTwoMat_apply_one_one (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (laurentAutFinTwoMat a b c d hdet).val 1 1 = d := by
  rfl

@[simp, grind =]
theorem laurentAutFinTwoMat_col_zero (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (laurentAutFinTwoMat a b c d hdet).val.col 0 = ![a, c] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem laurentAutFinTwoMat_col_one (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (laurentAutFinTwoMat a b c d hdet).val.col 1 = ![b, d] := by
  ext i; fin_cases i <;> rfl

/-- Explicit determinant `±1` formula for `laurentAutFinTwoMat`. -/
theorem det_laurentAutFinTwoMat (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (laurentAutFinTwoMat a b c d hdet).val.det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  rfl

/-- Explicit characterization of `Aut_k(A_2)`: automorphisms of `AddMonoidAlgebra k (Fin 2 → ℤ)`
are precisely the maps `x_0 ↦ s₁ x_0^a x_1^c`, `x_1 ↦ s₂ x_0^b x_1^d` with
`s₁, s₂ ∈ kˣ` and `a d - b c = ±1`. -/
theorem exists_params_laurentAut_finTwo {k : Type*} [Field k]
    (ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ)) :
    ∃ (s₁ s₂ : kˣ) (a b c d : ℤ),
      (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
        ρ (laurentX k 0) = (s₁ : k) • single ![a, c] 1 ∧
        ρ (laurentX k 1) = (s₂ : k) • single ![b, d] 1 := by
  obtain ⟨⟨scale, M⟩, rfl, -⟩ := existsUnique_laurentAlgebraAut k 2 ρ
  have hdet_u : IsUnit (M.val.det) := (Matrix.GeneralLinearGroup.det M).isUnit
  have hdet_pm : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 ∨
      M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = -1 := by
    rw [← Matrix.det_fin_two M.val]
    exact Int.isUnit_iff.mp hdet_u
  refine ⟨scale 0, scale 1, M.val 0 0, M.val 0 1, M.val 1 0, M.val 1 1, hdet_pm, ?_, ?_⟩
  · rw [laurentAut_laurentX]
    congr 2; ext i; fin_cases i <;> rfl
  · rw [laurentAut_laurentX]
    congr 2; ext i; fin_cases i <;> rfl

/-- Conversely, every tuple `(s₁, s₂, a, b, c, d)` with `a d - b c = ±1` yields a `k`-algebra
automorphism of `A_2` acting by `x_0 ↦ s₁ x_0^a x_1^c` and `x_1 ↦ s₂ x_0^b x_1^d`. -/
theorem existsUnique_laurentAut_finTwo {k : Type*} [Field k] (s₁ s₂ : kˣ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    ∃! ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ),
      ρ (laurentX k 0) = (s₁ : k) • single ![a, c] 1 ∧
        ρ (laurentX k 1) = (s₂ : k) • single ![b, d] 1 := by
  let M := laurentAutFinTwoMat a b c d hdet
  refine ⟨laurentAut ![s₁, s₂] M, ⟨?_, ?_⟩, fun ρ ⟨h0, h1⟩ ↦ ?_⟩
  · simp [M]
  · simp [M]
  · rw [laurentAut_eq_iff_on_laurentX]
    intro i; fin_cases i
    · simpa [M] using h0
    · simpa [M] using h1

/-- Two Laurent polynomials `(f₀, f₁)` are the images of `(x_0, x_1)` under some `k`-algebra
automorphism of `A_2` if and only if they have the unimodular monomial form
`f₀ = s₁ x_0^a x_1^c`, `f₁ = s₂ x_0^b x_1^d` with `s₁, s₂ ∈ kˣ` and `a d - b c = ±1`. -/
theorem exists_laurentAut_finTwo_iff {k : Type*} [Field k]
    (f₀ f₁ : AddMonoidAlgebra k (Fin 2 → ℤ)) :
    (∃ ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ),
        ρ (laurentX k 0) = f₀ ∧ ρ (laurentX k 1) = f₁) ↔
      ∃ (s₁ s₂ : kˣ) (a b c d : ℤ),
        (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
          f₀ = (s₁ : k) • single ![a, c] 1 ∧ f₁ = (s₂ : k) • single ![b, d] 1 := by
  constructor
  · rintro ⟨ρ, rfl, rfl⟩
    exact exists_params_laurentAut_finTwo ρ
  · rintro ⟨s₁, s₂, a, b, c, d, hdet, rfl, rfl⟩
    obtain ⟨ρ, hρ, -⟩ := existsUnique_laurentAut_finTwo s₁ s₂ a b c d hdet
    exact ⟨ρ, hρ⟩

end ExampleTwoDim

/-! ### 1.2 Locally finite derivations, Zhao's theorem, and `μ = 0` isotropy -/

section LocallyFiniteDerivations

variable {k : Type*} [Field k] {n : ℕ}

/-- Each coordinate Euler derivation `E_i = laurentEulerDeriv k i` acts diagonally on the Laurent
monomial basis via `E_i(x^α) = α_i x^α`. -/
theorem laurentEulerDeriv_apply_monomial (i : Fin n) (α : Fin n → ℤ) :
    laurentEulerDeriv k i (single α 1) = (α i : k) • single α 1 := by
  rw [laurentEulerDeriv_single, one_mul, smul_single, smul_eq_mul, mul_one]

/-- Every weighted Euler derivation `D_μ` acts diagonally on monomials by
`D_μ(x^α) = (∑ i, μ_i α_i) x^α`. -/
theorem laurentWeightedEulerDeriv_apply_monomial (μ : Fin n → k) (α : Fin n → ℤ) :
    laurentWeightedEulerDeriv k μ (single α 1) = (∑ i : Fin n, μ i * (α i : k)) • single α 1 :=
  laurentWeightedEulerDeriv_single_one k μ α

/-- Finite-dimensional `k`-subspace spanned by the Laurent monomials appearing in the support of
`f : AddMonoidAlgebra k (Fin n → ℤ)`. -/
noncomputable def supportMonomialSubspace (f : AddMonoidAlgebra k (Fin n → ℤ)) :
    Submodule k (AddMonoidAlgebra k (Fin n → ℤ)) :=
  Submodule.span k
    (Set.image (fun α : Fin n → ℤ ↦ single α (1 : k)) (f.coeff.support : Set (Fin n → ℤ)))

/-- Definitional unfolding of `supportMonomialSubspace`. -/
theorem supportMonomialSubspace_def (f : AddMonoidAlgebra k (Fin n → ℤ)) :
    supportMonomialSubspace f =
      Submodule.span k
        (Set.image (fun α : Fin n → ℤ ↦ single α (1 : k))
          (f.coeff.support : Set (Fin n → ℤ))) := by
  rfl

/-- Every Laurent polynomial `f` lies in `supportMonomialSubspace f`. -/
theorem mem_supportMonomialSubspace_self (f : AddMonoidAlgebra k (Fin n → ℤ)) :
    f ∈ supportMonomialSubspace f := by
  have hf : f = ∑ α ∈ f.coeff.support, f.coeff α • single α (1 : k) := by
    conv_lhs => rw [← f.sum_coeff_single]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_single, smul_eq_mul, mul_one]
  suffices h : (∑ α ∈ f.coeff.support, f.coeff α • single α (1 : k)) ∈ supportMonomialSubspace f
    from (congrArg (· ∈ supportMonomialSubspace f) hf).mpr h
  refine Submodule.sum_mem (supportMonomialSubspace f) fun α hα ↦ ?_
  rw [supportMonomialSubspace_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hα))

/-- `supportMonomialSubspace f` is finite-dimensional over `k`. -/
instance instFiniteDimensionalSupportMonomialSubspace (f : AddMonoidAlgebra k (Fin n → ℤ)) :
    FiniteDimensional k (supportMonomialSubspace f) := by
  rw [supportMonomialSubspace_def]
  exact FiniteDimensional.span_of_finite k
    (Set.Finite.image _ (Finset.finite_toSet f.coeff.support))

/-- `supportMonomialSubspace f` is invariant under every weighted Euler derivation `D_μ`. -/
theorem laurentWeightedEulerDeriv_mem_supportMonomialSubspace (μ : Fin n → k)
    {f g : AddMonoidAlgebra k (Fin n → ℤ)} (hg : g ∈ supportMonomialSubspace f) :
    laurentWeightedEulerDeriv k μ g ∈ supportMonomialSubspace f := by
  rw [supportMonomialSubspace_def] at hg ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨α, hα, rfl⟩
    rw [laurentWeightedEulerDeriv_single_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hα, rfl⟩)
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [Derivation.map_smul]
    exact Submodule.smul_mem _ _ ha

/-- Direct characterization of local finiteness via finite-dimensionality of `k`-trajectories
`span_k {D^[m] a | m ≥ 0}`. -/
theorem isLocallyFinite_iff_forall_traj_finiteDimensional
    (D : Derivation k (AddMonoidAlgebra k (Fin n → ℤ)) (AddMonoidAlgebra k (Fin n → ℤ))) :
    D.IsLocallyFiniteDeriv ↔
      ∀ a : AddMonoidAlgebra k (Fin n → ℤ),
        FiniteDimensional k (Submodule.span k (Set.range fun m : ℕ ↦ (⇑D)^[m] a)) :=
  Derivation.isLocallyFiniteDeriv_iff_forall_finiteDimensional

/-- Over a characteristic-zero field `k`, a `k`-derivation `D` of
`A_n = AddMonoidAlgebra k (Fin n → ℤ)` is locally finite if and only if
`D = ∑ i, μ_i E_i` for some weight vector `μ : Fin n → k`. -/
theorem thm_locallyFinite_laurentDeriv [CharZero k]
    (D : Derivation k (AddMonoidAlgebra k (Fin n → ℤ)) (AddMonoidAlgebra k (Fin n → ℤ))) :
    D.IsLocallyFiniteDeriv ↔ ∃ μ : Fin n → k, D = laurentWeightedEulerDeriv k μ :=
  isLocallyFiniteDeriv_iff_exists_eq_laurentWeightedEulerDeriv D

/-- Uniqueness of the weight vector representing a locally finite derivation on `A_n` in
characteristic zero. -/
theorem existsUnique_weight_of_isLocallyFinite [CharZero k]
    {D : Derivation k (AddMonoidAlgebra k (Fin n → ℤ)) (AddMonoidAlgebra k (Fin n → ℤ))}
    (hD : D.IsLocallyFiniteDeriv) :
    ∃! μ : Fin n → k, D = laurentWeightedEulerDeriv k μ :=
  existsUnique_eq_laurentWeightedEulerDeriv_of_isLocallyFiniteDeriv hD

end LocallyFiniteDerivations

/-- When `μ = 0`, every `k`-algebra automorphism of `A_n` commutes with `D_0`, so the isotropy
subgroup is the whole automorphism group `(Fin n → kˣ) ⋊ GL (Fin n) ℤ`. -/
theorem isotropySubgroup_zero_weight (k : Type*) (n : ℕ) [Field k] :
    (laurentWeightedEulerDeriv k (0 : Fin n → k)).autIsotropySubgroup = ⊤ ∧
      Nonempty ((laurentWeightedEulerDeriv k (0 : Fin n → k)).autIsotropySubgroup ≃*
        (Fin n → kˣ) ⋊[laurentAutAction k (Fin n)] Matrix.GeneralLinearGroup (Fin n) ℤ) := by
  have htop : (laurentWeightedEulerDeriv k (0 : Fin n → k)).autIsotropySubgroup = ⊤ := by
    rw [laurentWeightedEulerDeriv_zero, Derivation.autIsotropySubgroup_zero]
  refine ⟨htop, ⟨?_⟩⟩
  rw [htop]
  exact Subgroup.topEquiv.trans (laurentAutMulEquivSemidirect k (Fin n)).symm

/-! ### 1.3 Concrete witnesses in dimensions two and three -/

section Witnesses

/-- In dimension two over `ℚ`, the unimodular shear matrix `[[1, 2], [0, 1]]` defines a
non-diagonal automorphism of `ℚ[x_0^{±1}, x_1^{±1}]` whose matrix has determinant `1`. -/
theorem witness_finTwo_shear_rat :
    let hdet : (1 : ℤ) * 1 - 2 * 0 = 1 ∨ (1 : ℤ) * 1 - 2 * 0 = -1 := Or.inl rfl
    let M := laurentAutFinTwoMat 1 2 0 1 hdet
    let ρ := laurentAut (R := ℚ) ![1, Units.mk0 3 three_ne_zero] M
    ρ (laurentX ℚ 0) = single ![1, 0] 1 ∧
      ρ (laurentX ℚ 1) = (3 : ℚ) • single ![2, 1] 1 ∧
      M.val.det = 1 := by
  intro hdet M ρ
  refine ⟨?_, ?_, ?_⟩
  · simp [ρ, M]
  · simp [ρ, M]
  · rw [det_laurentAutFinTwoMat]
    norm_num

/-- In dimension three over `ℚ`, `D_0` has full isotropy containing non-diagonal coordinate
permutations, whereas `D_{(1, 2, 0)}` is a nonzero locally finite derivation. -/
theorem witness_finThree_zero_vs_nonzero_rat :
    let perm : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
      ⟨Matrix.of fun i j : Fin 3 ↦ if j = i + 1 then 1 else 0,
        Matrix.of fun i j : Fin 3 ↦ if i = j + 1 then 1 else 0,
        by ext i j; fin_cases i <;> fin_cases j <;> decide,
        by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
    let σ := laurentAut (R := ℚ) 1 perm
    σ ∈ (laurentWeightedEulerDeriv ℚ (0 : Fin 3 → ℚ)).autIsotropySubgroup ∧
      (laurentWeightedEulerDeriv ℚ ![1, 2, 0]).IsLocallyFiniteDeriv ∧
      σ ∉ (laurentWeightedEulerDeriv ℚ ![1, 2, 0]).autIsotropySubgroup := by
  intro perm σ
  refine ⟨?_, laurentWeightedEulerDeriv_isLocallyFiniteDeriv ℚ _, fun h ↦ ?_⟩
  · rw [(isotropySubgroup_zero_weight ℚ 3).1]
    trivial
  · rw [laurentAut_mem_autIsotropySubgroup_iff] at h
    have h0 := h 0
    simp [perm, Fin.sum_univ_three] at h0

end Witnesses

end Papers.arxiv_2610_12777
end
