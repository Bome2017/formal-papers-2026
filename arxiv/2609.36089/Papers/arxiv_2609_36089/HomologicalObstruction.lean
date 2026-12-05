module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chencheng Zhang, "A note on inverse limits
   of injective modules", arXiv:2609.36089, https://arxiv.org/abs/2609.36089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_36089/README.md.
-/

public import PaperLib.RingTheory.Flat.WeakGlobalDimension
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
public import Papers.arxiv_2609_36089.Defs

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Homological Obstruction and Countable Projective Colimit Orthogonality (Lemmas 3.1 and 3.2)

Following Section 3 of Chencheng Zhang, *A note on inverse limits of
injective modules* (`arXiv:2609.36089`), this module proves:

1. **Lemma 3.1**:
   - Over any associative ring `R`, every module in `𝓛_R` and every module in `𝓒_R` has injective
     dimension at most `1` (`hasInjectiveDimensionLE_one_of_mem_classL`,
     `hasInjectiveDimensionLE_one_of_mem_classC`).
   - Over any associative ring `R`, if `Cot(R) ⊆ 𝓒_R`, then every submodule of a Govorov–Lazard
     flat left `R`-module (`Module.IsFlat R`) is again flat
     (`submodule_isFlat_of_cotorsion_subset_classC`).
   - Over a commutative ring `R`, if `Cot(R) ⊆ 𝓒_R`, then every submodule of a flat `R`-module
     (`Module.Flat R`) is flat (`submodule_flat_of_cotorsion_subset_classC`) and
     `Ring.weakGlobalDimension R ≤ 1` (`weakGlobalDimension_le_one_of_cotorsion_subset_classC`).
2. **Lemma 3.2**:
   - Over any associative ring `R`, if `P` is a countable directed union of projective submodules
     (or a countably indexed filtered colimit `G : ℕ ⥤ ModuleCat.{u} R` of projective objects with
     monomorphic transition maps), then `Ext¹_R(P, L)` is a subsingleton for every `L ∈ 𝓛_R` (and
     consequently for every `C ∈ 𝓒_R`).

## Main declarations

- `Papers.arxiv_2609_36089.hasInjectiveDimensionLE_one_of_mem_classL`
- `Papers.arxiv_2609_36089.hasInjectiveDimensionLE_one_of_mem_classC`
- `Papers.arxiv_2609_36089.submodule_isFlat_of_cotorsion_subset_classC`
- `Papers.arxiv_2609_36089.submodule_flat_of_cotorsion_subset_classC`
- `Papers.arxiv_2609_36089.weakGlobalDimension_le_one_of_cotorsion_subset_classC`
- `Papers.arxiv_2609_36089.ext_one_subsingleton_of_countable_projective_iSup`
- `Papers.arxiv_2609_36089.ext_one_subsingleton_of_countable_projective_iSup_mem_classC`
- `Papers.arxiv_2609_36089.ext_one_subsingleton_of_countable_mono_colimit_projective`
-/

public section

namespace Papers.arxiv_2609_36089

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/-! ### 1. Lemma 3.1 (`\label{lem:dimension-obstruction}`, `inverse_limits_note.tex:L243-249`) -/

section HomologicalObstruction

private theorem injective_pi_nat_moduleCat {R : Type u} [Ring R]
    (Z : ℕ → ModuleCat.{u} R) (hZ : ∀ n, CategoryTheory.Injective (Z n)) :
    CategoryTheory.Injective (∏ᶜ Z) where
  factors g f hf := by
    choose h hh using fun n ↦ @Injective.factors _ _ (Z n) (hZ n) _ _ (g ≫ Pi.π Z n) f hf
    refine ⟨Pi.lift h, Limits.Pi.hom_ext _ _ fun n ↦ ?_⟩
    simp [hh n]

/-- **Lemma 3.1, first part for `𝓛_R`** (`\label{lem:dimension-obstruction}`,
`inverse_limits_note.tex:L243-260`): over any associative ring `R`, every left `R`-module `L` in
`𝓛_R` (`IsCountableSurjectiveInjectiveLimit R L`) has injective dimension at most `1`. -/
theorem hasInjectiveDimensionLE_one_of_mem_classL {R L : Type u} [Ring R]
    [AddCommGroup L] [Module R L] (hL : IsCountableSurjectiveInjectiveLimit R L) :
    HasInjectiveDimensionLE (ModuleCat.of R L) 1 ∧
      injectiveDimension (ModuleCat.of R L) ≤ 1 := by
  suffices hLE : HasInjectiveDimensionLE (ModuleCat.of R L) 1 from
    ⟨hLE, (injectiveDimension_le_iff (ModuleCat.of R L) 1).mpr hLE⟩
  rcases (isCountableSurjectiveInjectiveLimit_iff R L).mp hL with ⟨F, hInj, hEpi, ⟨iso⟩⟩
  have hS := shortExact_towerDifference_of_epi F hEpi
  have hInjPi : CategoryTheory.Injective (∏ᶜ fun n : ℕ ↦ F.obj (op n)) :=
    injective_pi_nat_moduleCat (fun n ↦ F.obj (op n)) hInj
  have hDimLim : HasInjectiveDimensionLE (limit F) 1 := by
    let S := ShortComplex.mk (Pi.lift fun n : ℕ ↦ limit.π F (op n)) F.towerDifference
      (F.lift_π_app_towerDifference (limit.cone F))
    have _ : CategoryTheory.Injective S.X₃ := hInjPi
    exact (hS.hasInjectiveDimensionLT_X₃_iff 0 hInjPi).mp inferInstance
  exact @CategoryTheory.hasInjectiveDimensionLT_of_iso _ _ _ _ _ iso.symm 2 hDimLim

/-- **Lemma 3.1, first part** (`\label{lem:dimension-obstruction}`,
`inverse_limits_note.tex:L243-261`): over any associative ring `R`, every left `R`-module `C` in
`𝓒_R` (`IsSummandOfCountableSurjectiveInjectiveLimit R C`) has injective dimension at most `1`. -/
theorem hasInjectiveDimensionLE_one_of_mem_classC {R C : Type u} [Ring R]
    [AddCommGroup C] [Module R C]
    (hC : IsSummandOfCountableSurjectiveInjectiveLimit R C) :
    HasInjectiveDimensionLE (ModuleCat.of R C) 1 ∧
      injectiveDimension (ModuleCat.of R C) ≤ 1 := by
  suffices hLE : HasInjectiveDimensionLE (ModuleCat.of R C) 1 from
    ⟨hLE, (injectiveDimension_le_iff (ModuleCat.of R C) 1).mpr hLE⟩
  rcases (isSummandOfCountableSurjectiveInjectiveLimit_iff R C).mp hC with
    ⟨L, _, _, hL, i, r, hri⟩
  have _ : HasInjectiveDimensionLT (ModuleCat.of R L) 2 :=
    (hasInjectiveDimensionLE_one_of_mem_classL hL).1
  let ret : Retract (ModuleCat.of R C) (ModuleCat.of R L) :=
    { i := ModuleCat.ofHom i
      r := ModuleCat.ofHom r
      retract := ModuleCat.hom_ext hri }
  exact ret.hasInjectiveDimensionLT 2

/-- Private left `R`-module carrier `Hom_ℤ(N, ℚ/ℤ)` for a right `R`-module (`Rᵐᵒᵖ`-module) `N`,
used in the character-dual proof of Lemma 3.1 (`inverse_limits_note.tex:L265-276`). -/
private structure OppChar (R : Type u) [Ring R] (N : Type u) [AddCommGroup N] [Module Rᵐᵒᵖ N] :
    Type u where
  hom : N →+ AddCircle (1 : ℚ)

@[ext]
private theorem OppChar.ext {R : Type u} [Ring R] {N : Type u} [AddCommGroup N] [Module Rᵐᵒᵖ N]
    {φ ψ : OppChar R N} (h : ∀ q : N, φ.hom q = ψ.hom q) : φ = ψ := by
  cases φ; cases ψ; congr 1; exact AddMonoidHom.ext h

@[reducible]
private instance instAddCommGroupOppChar {R : Type u} [Ring R] {N : Type u}
    [AddCommGroup N] [Module Rᵐᵒᵖ N] : AddCommGroup (OppChar R N) where
  zero := ⟨0⟩
  add φ ψ := ⟨φ.hom + ψ.hom⟩
  neg φ := ⟨-φ.hom⟩
  sub φ ψ := ⟨φ.hom - ψ.hom⟩
  nsmul n φ := ⟨n • φ.hom⟩
  zsmul z φ := ⟨z • φ.hom⟩
  add_assoc _ _ _ := OppChar.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := OppChar.ext fun _ ↦ zero_add _
  add_zero _ := OppChar.ext fun _ ↦ add_zero _
  nsmul_zero φ := OppChar.ext fun q ↦ by
    change ((0 : ℕ) • φ.hom) q = 0
    simp
  nsmul_succ _ _ := OppChar.ext fun _ ↦ succ_nsmul _ _
  sub_eq_add_neg _ _ := OppChar.ext fun _ ↦ sub_eq_add_neg _ _
  zsmul_zero' φ := OppChar.ext fun q ↦ by
    change ((0 : ℤ) • φ.hom) q = 0
    simp
  zsmul_succ' n φ := OppChar.ext fun q ↦ by
    change (((n : ℤ) + 1) • φ.hom) q = ((n : ℤ) • φ.hom) q + φ.hom q
    rw [add_zsmul, one_zsmul]
    rfl
  zsmul_neg' n φ := OppChar.ext fun q ↦ by
    change (Int.negSucc n • φ.hom) q = -(((n : ℤ) + 1) • φ.hom) q
    rw [negSucc_zsmul]
    rfl
  neg_add_cancel _ := OppChar.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := OppChar.ext fun _ ↦ add_comm _ _

@[simp]
private theorem OppChar.zero_hom {R : Type u} [Ring R] {N : Type u}
    [AddCommGroup N] [Module Rᵐᵒᵖ N] : (0 : OppChar R N).hom = 0 :=
  rfl

@[simp]
private theorem OppChar.add_hom {R : Type u} [Ring R] {N : Type u}
    [AddCommGroup N] [Module Rᵐᵒᵖ N] (φ ψ : OppChar R N) :
    (φ + ψ).hom = φ.hom + ψ.hom :=
  rfl

@[simp]
private theorem OppChar.sum_hom {R : Type u} [Ring R] {N : Type u}
    [AddCommGroup N] [Module Rᵐᵒᵖ N] {ι : Type*} (s : Finset ι) (F : ι → OppChar R N) :
    (∑ i ∈ s, F i).hom = ∑ i ∈ s, (F i).hom :=
  map_sum ({ toFun := OppChar.hom, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    OppChar R N →+ (N →+ AddCircle (1 : ℚ))) F s

private theorem OppChar.sum_hom_apply {R : Type u} [Ring R] {N : Type u}
    [AddCommGroup N] [Module Rᵐᵒᵖ N] {ι : Type*} (s : Finset ι) (F : ι → OppChar R N) (q : N) :
    (∑ i ∈ s, F i).hom q = ∑ i ∈ s, (F i).hom q :=
  map_sum
    ({ toFun := fun φ : OppChar R N ↦ φ.hom q, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      OppChar R N →+ AddCircle (1 : ℚ))
    F s

@[reducible]
private instance instModuleOppChar {R : Type u} [Ring R] {N : Type u}
    [AddCommGroup N] [Module Rᵐᵒᵖ N] : Module R (OppChar R N) where
  smul r φ :=
    ⟨{ toFun := fun q ↦ φ.hom (MulOpposite.op r • q)
       map_zero' := by rw [smul_zero, map_zero]
       map_add' := fun q₁ q₂ ↦ by rw [smul_add, map_add] }⟩
  one_smul φ := OppChar.ext fun q ↦ by change φ.hom (1 • q) = φ.hom q; rw [one_smul]
  mul_smul r s φ := OppChar.ext fun q ↦ by
    change φ.hom (MulOpposite.op (r * s) • q) =
      φ.hom (MulOpposite.op s • (MulOpposite.op r • q))
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero r := OppChar.ext fun _ ↦ rfl
  smul_add r φ ψ := OppChar.ext fun _ ↦ rfl
  add_smul r s φ := OppChar.ext fun q ↦ by
    change φ.hom (MulOpposite.op (r + s) • q) =
      φ.hom (MulOpposite.op r • q) + φ.hom (MulOpposite.op s • q)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul φ := OppChar.ext fun q ↦ by
    change φ.hom (MulOpposite.op (0 : R) • q) = 0
    rw [MulOpposite.op_zero, zero_smul, map_zero]

@[simp]
private theorem OppChar.smul_hom_apply {R : Type u} [Ring R] {N : Type u}
    [AddCommGroup N] [Module Rᵐᵒᵖ N] (r : R) (φ : OppChar R N) (q : N) :
    (r • φ).hom q = φ.hom (MulOpposite.op r • q) :=
  rfl

private theorem pi_eq_sum_single {m : ℕ} {M : Type*} [AddCommMonoid M] (y : Fin m → M) :
    (∑ j : Fin m, Pi.single j (y j)) = y := by
  ext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

private theorem pi_ring_eq_sum_smul_single {R : Type u} [Ring R] {m : ℕ} (v : Fin m → R) :
    (∑ j : Fin m, v j • Pi.single j (1 : R)) = v := by
  have hsingle : ∀ j : Fin m, v j • Pi.single j (1 : R) = Pi.single j (v j) := fun j ↦ by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj]
  simp_rw [hsingle]
  exact pi_eq_sum_single v

private def matAddHom {R : Type u} [Ring R] {m n : ℕ} (a : Fin m → Fin n → R)
    (X : Type u) [AddCommGroup X] [Module R X] : (Fin n → X) →+ (Fin m → X) where
  toFun x j := ∑ i : Fin n, a j i • x i
  map_zero' := by ext j; simp
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

private abbrev matOppSubmodule {R : Type u} [Ring R] {m n : ℕ} (a : Fin m → Fin n → R) :
    Submodule Rᵐᵒᵖ (Fin m → Rᵐᵒᵖ) :=
  Submodule.span Rᵐᵒᵖ (Set.range fun i : Fin n ↦ fun j : Fin m ↦ MulOpposite.op (a j i))

private abbrev matOppQuotient {R : Type u} [Ring R] {m n : ℕ} (a : Fin m → Fin n → R) :
    Type u :=
  (Fin m → Rᵐᵒᵖ) ⧸ matOppSubmodule a

private def oppCharToTupleHom {R : Type u} [Ring R] {m n : ℕ} (a : Fin m → Fin n → R)
    {X : Type u} [AddCommGroup X] [Module R X]
    (Φ : X →ₗ[R] OppChar R (matOppQuotient a)) :
    (Fin m → X) →+ AddCircle (1 : ℚ) where
  toFun y := ∑ j : Fin m,
    (Φ (y j)).hom (Submodule.Quotient.mk (Pi.single j (MulOpposite.op (1 : R))))
  map_zero' := by simp
  map_add' y₁ y₂ := by
    simp [Finset.sum_add_distrib]

private theorem oppCharToTupleHom_comp_matAddHom {R : Type u} [Ring R] {m n : ℕ}
    (a : Fin m → Fin n → R) {X : Type u} [AddCommGroup X] [Module R X]
    (Φ : X →ₗ[R] OppChar R (matOppQuotient a)) (x : Fin n → X) :
    oppCharToTupleHom a Φ (matAddHom a X x) = 0 := by
  change ∑ j : Fin m,
    (Φ (∑ i : Fin n, a j i • x i)).hom
      (Submodule.Quotient.mk (Pi.single j (MulOpposite.op (1 : R)))) = 0
  have hterm : ∀ j : Fin m,
      (Φ (∑ i : Fin n, a j i • x i)).hom
        (Submodule.Quotient.mk (Pi.single j (MulOpposite.op (1 : R)))) =
      ∑ i : Fin n, (Φ (x i)).hom
        (Submodule.Quotient.mk (Pi.single j (MulOpposite.op (a j i)))) := fun j ↦ by
    rw [map_sum, OppChar.sum_hom_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, OppChar.smul_hom_apply, ← Submodule.Quotient.mk_smul]
    have hsmul_single :
        MulOpposite.op (a j i) • Pi.single j (MulOpposite.op (1 : R)) =
          Pi.single j (MulOpposite.op (a j i)) := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Pi.single_eq_of_ne hkj]
    rw [hsmul_single]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← map_sum]
  change (Φ (x i)).hom
    (∑ j : Fin m, (matOppSubmodule a).mkQ (Pi.single j (MulOpposite.op (a j i)))) = 0
  rw [← map_sum, pi_eq_sum_single]
  have hw_mem : (fun j ↦ MulOpposite.op (a j i)) ∈ matOppSubmodule a :=
    Submodule.subset_span ⟨i, rfl⟩
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hw_mem, map_zero]

private def tupleHomToOppChar {R : Type u} [Ring R] {m n : ℕ} (a : Fin m → Fin n → R)
    {X : Type u} [AddCommGroup X] [Module R X]
    (c₀ : (Fin m → X) →+ AddCircle (1 : ℚ))
    (hc₀ : ∀ x : Fin n → X, c₀ (matAddHom a X x) = 0) :
    X →ₗ[R] OppChar R (matOppQuotient a) := by
  let raw : X → (Fin m → Rᵐᵒᵖ) →+ AddCircle (1 : ℚ) := fun x ↦
    { toFun := fun v ↦ c₀ (fun j ↦ (MulOpposite.unop (v j)) • x)
      map_zero' := by
        have hz : (fun _ : Fin m ↦ (0 : X)) = 0 := rfl
        simp only [Pi.zero_apply, MulOpposite.unop_zero, zero_smul]
        exact hz ▸ map_zero c₀
      map_add' := fun v₁ v₂ ↦ by
        have hadd : (fun j ↦ (MulOpposite.unop ((v₁ + v₂) j)) • x) =
            (fun j ↦ (MulOpposite.unop (v₁ j)) • x) +
            (fun j ↦ (MulOpposite.unop (v₂ j)) • x) := by
          ext j; simp [add_smul]
        rw [hadd, map_add] }
  have hraw_smul : ∀ (r : R) (x : X) (v : Fin m → Rᵐᵒᵖ),
      raw (r • x) v = raw x (MulOpposite.op r • v) := fun r x v ↦ by
    dsimp only [raw, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 1
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op]
    rw [mul_smul]
  have hraw_vanish : ∀ (v : Fin m → Rᵐᵒᵖ), v ∈ matOppSubmodule a → ∀ x : X, raw x v = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩ x
      have hsingle : (fun j ↦ a j i • x) = matAddHom a X (Pi.single i x) := by
        ext j
        change a j i • x = ∑ i' : Fin n, a j i' • (Pi.single i x : Fin n → X) i'
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'
          simp [hi']
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      dsimp only [raw, AddMonoidHom.coe_mk, ZeroHom.coe_mk, MulOpposite.unop_op]
      rw [hsingle, hc₀]
    · intro x; exact map_zero (raw x)
    · intro v₁ v₂ _ _ ih₁ ih₂ x
      rw [map_add, ih₁ x, ih₂ x, add_zero]
    · intro s v _ ih x
      let r : R := MulOpposite.unop s
      have hs : s = MulOpposite.op r := rfl
      rw [hs, ← hraw_smul r x v, ih (r • x)]
  refine
    { toFun := fun x ↦ ⟨QuotientAddGroup.lift (matOppSubmodule a).toAddSubgroup (raw x)
        fun v hv ↦ hraw_vanish v hv x⟩
      map_add' := fun x₁ x₂ ↦ OppChar.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change raw (x₁ + x₂) v = raw x₁ v + raw x₂ v
        dsimp only [raw, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hadd : (fun j ↦ (MulOpposite.unop (v j)) • (x₁ + x₂)) =
            (fun j ↦ (MulOpposite.unop (v j)) • x₁) +
            (fun j ↦ (MulOpposite.unop (v j)) • x₂) := by
          ext j; simp [smul_add]
        rw [hadd, map_add]
      map_smul' := fun r x ↦ OppChar.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change raw (r • x) v = raw x (MulOpposite.op r • v)
        exact hraw_smul r x v }

private theorem oppCharToTupleHom_tupleHomToOppChar {R : Type u} [Ring R] {m n : ℕ}
    (a : Fin m → Fin n → R) {X : Type u} [AddCommGroup X] [Module R X]
    (c₀ : (Fin m → X) →+ AddCircle (1 : ℚ))
    (hc₀ : ∀ x : Fin n → X, c₀ (matAddHom a X x) = 0) (y : Fin m → X) :
    oppCharToTupleHom a (tupleHomToOppChar a c₀ hc₀) y = c₀ y := by
  change ∑ j : Fin m,
    c₀ (fun k ↦ (MulOpposite.unop ((Pi.single j (MulOpposite.op (1 : R)) : Fin m → Rᵐᵒᵖ) k)) •
      y j) = c₀ y
  have hsingle : ∀ j : Fin m,
      (fun k ↦ (MulOpposite.unop ((Pi.single j (MulOpposite.op (1 : R)) : Fin m → Rᵐᵒᵖ) k)) •
        y j) = Pi.single j (y j) := fun j ↦ by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj]
  simp_rw [hsingle, ← map_sum, pi_eq_sum_single]

private theorem tupleHomToOppChar_oppCharToTupleHom {R : Type u} [Ring R] {m n : ℕ}
    (a : Fin m → Fin n → R) {X : Type u} [AddCommGroup X] [Module R X]
    (Φ : X →ₗ[R] OppChar R (matOppQuotient a)) :
    tupleHomToOppChar a (oppCharToTupleHom a Φ) (oppCharToTupleHom_comp_matAddHom a Φ) = Φ := by
  ext x q
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change ∑ j : Fin m,
    (Φ ((MulOpposite.unop (v j)) • x)).hom
      (Submodule.Quotient.mk (Pi.single j (MulOpposite.op (1 : R)))) =
    (Φ x).hom (Submodule.Quotient.mk v)
  have hterm : ∀ j : Fin m,
      (Φ ((MulOpposite.unop (v j)) • x)).hom
        (Submodule.Quotient.mk (Pi.single j (MulOpposite.op (1 : R)))) =
      (Φ x).hom (Submodule.Quotient.mk (Pi.single j (v j))) := fun j ↦ by
    rw [map_smul, OppChar.smul_hom_apply, MulOpposite.op_unop, ← Submodule.Quotient.mk_smul]
    have hvj : v j • Pi.single j (MulOpposite.op (1 : R)) = Pi.single j (v j) := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Pi.single_eq_of_ne hkj]
    rw [hvj]
  simp_rw [hterm, ← map_sum]
  change (Φ x).hom (∑ j : Fin m, (matOppSubmodule a).mkQ (Pi.single j (v j))) =
    (Φ x).hom ((matOppSubmodule a).mkQ v)
  rw [← map_sum, pi_eq_sum_single]

private def inducedMatCokerHom {R : Type u} [Ring R] {m n : ℕ} (a : Fin m → Fin n → R)
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (u : A →ₗ[R] B) :
    ((Fin m → A) ⧸ (matAddHom a A).range) →+ ((Fin m → B) ⧸ (matAddHom a B).range) :=
  QuotientAddGroup.map (matAddHom a A).range (matAddHom a B).range
    { toFun := fun y j ↦ u (y j)
      map_zero' := by ext j; simp
      map_add' := fun y₁ y₂ ↦ by ext j; simp }
    fun _ ⟨x, hx⟩ ↦ ⟨fun i ↦ u (x i), by
      ext j
      rw [← hx]
      change ∑ i : Fin n, a j i • u (x i) = u (∑ i : Fin n, a j i • x i)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ (u.map_smul (a j i) (x i)).symm⟩

private theorem isPureInjective_oppChar_matOppQuotient {R : Type u} [Ring R] {m n : ℕ}
    (a : Fin m → Fin n → R) :
    Module.IsPureInjective R (OppChar R (matOppQuotient a)) := by
  intro A B _ _ _ _ u hu Φ₀
  let f' : (Fin m → R) →ₗ[R] (Fin n → R) :=
    { toFun := fun v i ↦ ∑ j : Fin m, v j * a j i
      map_add' := fun v₁ v₂ ↦ by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply, Finset.mul_sum] }
  have hf'_single : ∀ (j : Fin m) (i : Fin n), f' (Pi.single j 1) i = a j i := fun j i ↦ by
    change ∑ j' : Fin m, (Pi.single j (1 : R) : Fin m → R) j' * a j' i = a j i
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hj']
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hι_inj : Function.Injective (inducedMatCokerHom a u) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    have hyB : (fun j ↦ u (y j)) ∈ (matAddHom a B).range :=
      (QuotientAddGroup.eq_zero_iff (fun j ↦ u (y j))).mp hq
    obtain ⟨b, hb⟩ := hyB
    let g' : (Fin m → R) →ₗ[R] A :=
      { toFun := fun v ↦ ∑ j : Fin m, v j • y j
        map_add' := fun v₁ v₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by simp [mul_smul, Finset.smul_sum] }
    let h' : (Fin n → R) →ₗ[R] B :=
      { toFun := fun z ↦ ∑ i : Fin n, z i • b i
        map_add' := fun z₁ z₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r z ↦ by simp [mul_smul, Finset.smul_sum] }
    have hcomm : h'.comp f' = u.comp g' := by
      apply LinearMap.ext
      intro v
      rw [← pi_ring_eq_sum_smul_single v, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul]
      congr 1
      have hg'_s : g' (Pi.single j 1) = y j := by
        change ∑ j' : Fin m, (Pi.single j (1 : R) : Fin m → R) j' • y j' = y j
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      change ∑ i : Fin n, (f' (Pi.single j 1) i) • b i = u (g' (Pi.single j 1))
      simp_rw [hf'_single j, hg'_s]
      exact congrFun hb j
    obtain ⟨h₀, hh₀⟩ := hu.2 f' g' ⟨h', hcomm⟩
    rw [QuotientAddGroup.mk'_apply]
    refine (QuotientAddGroup.eq_zero_iff y).mpr ⟨fun i ↦ h₀ (Pi.single i 1), ?_⟩
    ext j
    have hyj : y j = g' (Pi.single j 1) := by
      symm
      change ∑ j' : Fin m, (Pi.single j (1 : R) : Fin m → R) j' • y j' = y j
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [hyj, ← hh₀, LinearMap.comp_apply]
    conv_rhs => rw [← pi_ring_eq_sum_smul_single (f' (Pi.single j 1)), map_sum]
    change (∑ i : Fin n, a j i • h₀ (Pi.single i 1)) =
      ∑ i : Fin n, h₀ (f' (Pi.single j 1) i • Pi.single i 1)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hf'_single j i]
  let c₀ := oppCharToTupleHom a Φ₀
  let cBar : ((Fin m → A) ⧸ (matAddHom a A).range) →+ AddCircle (1 : ℚ) :=
    QuotientAddGroup.lift (matAddHom a A).range c₀
      (fun _ ⟨x, hx⟩ ↦ hx ▸ oppCharToTupleHom_comp_matAddHom a Φ₀ x)
  obtain ⟨dBar, hdBar⟩ :=
    (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
      (inducedMatCokerHom a u) hι_inj cBar
  let d₀ : (Fin m → B) →+ AddCircle (1 : ℚ) :=
    dBar.comp (QuotientAddGroup.mk' (matAddHom a B).range)
  have hd₀_ker : ∀ x : Fin n → B, d₀ (matAddHom a B x) = 0 := fun x ↦ by
    change dBar (QuotientAddGroup.mk' (matAddHom a B).range (matAddHom a B x)) = 0
    have hmk0 : QuotientAddGroup.mk' (matAddHom a B).range (matAddHom a B x) = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := (matAddHom a B).range) (matAddHom a B x)).mpr ⟨x, rfl⟩
    rw [hmk0, map_zero]
  let Φ₁ := tupleHomToOppChar a d₀ hd₀_ker
  refine ⟨Φ₁, ?_⟩
  have hcomp_char : oppCharToTupleHom a (Φ₁.comp u) = oppCharToTupleHom a Φ₀ := by
    apply AddMonoidHom.ext
    intro y
    have hnat : oppCharToTupleHom a (Φ₁.comp u) y = oppCharToTupleHom a Φ₁ (fun j ↦ u (y j)) :=
      rfl
    rw [hnat, oppCharToTupleHom_tupleHomToOppChar]
    change dBar (inducedMatCokerHom a u (QuotientAddGroup.mk' _ y)) =
      cBar (QuotientAddGroup.mk' _ y)
    exact congr($hdBar (QuotientAddGroup.mk' _ y))
  have hinj_char : ∀ Ψ₁ Ψ₂ : A →ₗ[R] OppChar R (matOppQuotient a),
      oppCharToTupleHom a Ψ₁ = oppCharToTupleHom a Ψ₂ → Ψ₁ = Ψ₂ := fun Ψ₁ Ψ₂ h ↦ by
    rw [← tupleHomToOppChar_oppCharToTupleHom a Ψ₁, ← tupleHomToOppChar_oppCharToTupleHom a Ψ₂]
    congr 1
  exact hinj_char _ _ hcomp_char

/-- **Lemma 3.1, second part (arbitrary associative ring)** (`\label{lem:dimension-obstruction}`,
`inverse_limits_note.tex:L248-249`): over any associative ring `R`, if every cotorsion left
`R`-module belongs to `𝓒_R` (`Cot(R) ⊆ 𝓒_R`), then every submodule `K` of a Govorov–Lazard flat left
`R`-module `F` (`Module.IsFlat R F`) again satisfies `Module.IsFlat R K`. -/
theorem submodule_isFlat_of_cotorsion_subset_classC {R : Type u} [Ring R]
    (hCot : ∀ (C : Type u) [AddCommGroup C] [Module R C],
      Module.IsCotorsion R C → IsSummandOfCountableSurjectiveInjectiveLimit R C)
    {F : Type u} [AddCommGroup F] [Module R F] (hF : Module.IsFlat R F)
    (K : Submodule R F) : Module.IsFlat R K := by
  have hextK : ∀ (C : Type u) [AddCommGroup C] [Module R C], Module.IsCotorsion R C →
      Subsingleton (Abelian.Ext.{u} (ModuleCat.of R K) (ModuleCat.of R C) 1) := by
    intro C _ _ hC
    have _ : HasInjectiveDimensionLT (ModuleCat.of R C) 2 :=
      (hasInjectiveDimensionLE_one_of_mem_classC (hCot C hC)).1
    have hF_ext : Subsingleton (Abelian.Ext.{u} (ModuleCat.of R F) (ModuleCat.of R C) 1) :=
      isCotorsion_iff_ext_one_subsingleton.mp hC (ModuleCat.of R F) hF
    let S : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (ModuleCat.ofHom K.subtype) (ModuleCat.ofHom K.mkQ) (by ext; simp)
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      (LinearMap.exact_iff.mpr (K.ker_mkQ.trans K.range_subtype.symm))
      K.injective_subtype K.mkQ_surjective
    refine ⟨fun e₁ e₂ ↦ ?_⟩
    suffices ∀ e : Abelian.Ext.{u} S.X₁ (ModuleCat.of R C) 1, e = 0 by
      rw [this e₁, this e₂]
    intro e
    have hδ0 : hS.extClass.comp e (rfl : 1 + 1 = 2) = 0 :=
      Abelian.Ext.eq_zero_of_hasInjectiveDimensionLT _ 2 le_rfl
    obtain ⟨x₂, hx₂⟩ :=
      Abelian.Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R C) e (rfl : 1 + 1 = 2) hδ0
    rw [← hx₂, hF_ext.elim x₂ 0, Abelian.Ext.comp_zero]
  let G : Type u := K →₀ R
  let π : G →ₗ[R] K := Finsupp.linearCombination R (id : K → K)
  have hπ : Function.Surjective π := fun k ↦
    ⟨Finsupp.single k 1, by dsimp only [π]; rw [Finsupp.linearCombination_single, id_eq, one_smul]⟩
  let L := LinearMap.ker π
  have hrelL : ∀ (C : Type u) [AddCommGroup C] [Module R C], Module.IsCotorsion R C →
      L.subtype.IsRelInjective C := by
    intro C _ _ hC α
    let T : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (ModuleCat.ofHom L.subtype) (ModuleCat.ofHom (Y := K) π) (by ext; simp [L])
    have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T
      (fun x ↦ by simp [T, L]) L.injective_subtype hπ
    have hproj : CategoryTheory.Projective T.X₂ :=
      ModuleCat.projective_of_free Finsupp.basisSingleOne
    have hsub := hextK C hC
    obtain ⟨y, hy⟩ :=
      (Abelian.Ext.one_subsingleton_iff_of_projective (ModuleCat.of R C) T hT hproj).mp hsub
        (Abelian.Ext.mk₀ (ModuleCat.ofHom α))
    refine ⟨(Abelian.Ext.homEquiv₀ y).hom, ?_⟩
    change ((ModuleCat.ofHom L.subtype) ≫ (Abelian.Ext.homEquiv₀ y)).hom = α
    have hy' : (Abelian.Ext.mk₀ T.f).comp y (zero_add 0) =
        Abelian.Ext.mk₀ (ModuleCat.ofHom α) := hy
    rw [← Abelian.Ext.mk₀_homEquiv₀_apply y, Abelian.Ext.mk₀_comp_mk₀] at hy'
    exact congrArg ModuleCat.Hom.hom ((Abelian.Ext.mk₀_bijective _ _).1 hy')
  rw [Module.isFlat_iff]
  intro P _ _ _ φ
  obtain ⟨n, m, f, g, hf, hgf⟩ := Module.FinitePresentation.exists_fin' R P
  let a : Fin m → Fin n → R := fun j i ↦ g (Pi.single j 1) i
  have hCotOpp : Module.IsCotorsion R (OppChar R (matOppQuotient a)) :=
    (isPureInjective_oppChar_matOppQuotient a).isCotorsion
  have hιLG_inj : Function.Injective (inducedMatCokerHom a L.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    refine CharacterModule.eq_zero_of_character_apply fun c ↦ ?_
    let c₀ : (Fin m → L) →+ AddCircle (1 : ℚ) :=
      c.comp (QuotientAddGroup.mk' (matAddHom a L).range)
    have hc₀ : ∀ x : Fin n → L, c₀ (matAddHom a L x) = 0 := fun x ↦ by
      change c (QuotientAddGroup.mk' _ (matAddHom a L x)) = 0
      have hmk0 : QuotientAddGroup.mk' (matAddHom a L).range (matAddHom a L x) = 0 :=
        (QuotientAddGroup.eq_zero_iff (N := (matAddHom a L).range) (matAddHom a L x)).mpr ⟨x, rfl⟩
      rw [hmk0, map_zero]
    let Φ₀ := tupleHomToOppChar a c₀ hc₀
    obtain ⟨Φ₁, hΦ₁⟩ := hrelL _ hCotOpp Φ₀
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    have hc_eq : c (QuotientAddGroup.mk' _ y) = oppCharToTupleHom a Φ₀ y :=
      (oppCharToTupleHom_tupleHomToOppChar a c₀ hc₀ y).symm
    rw [hc_eq, ← hΦ₁]
    have hyG : (fun j ↦ (y j : G)) ∈ (matAddHom a G).range :=
      (QuotientAddGroup.eq_zero_iff (fun j ↦ (y j : G))).mp hq
    obtain ⟨xG, hxG⟩ := hyG
    have hnat : oppCharToTupleHom a (Φ₁.comp L.subtype) y =
        oppCharToTupleHom a Φ₁ (fun j ↦ (y j : G)) := rfl
    rw [hnat, ← hxG]
    exact oppCharToTupleHom_comp_matAddHom a Φ₁ xG
  choose y hy using fun i : Fin n ↦ hπ (φ (f (Pi.single i 1)))
  let zG : Fin m → G := matAddHom a G y
  have hzL : ∀ j : Fin m, zG j ∈ L := fun j ↦ by
    rw [LinearMap.mem_ker]
    change π (∑ i : Fin n, a j i • y i) = 0
    rw [map_sum]
    have hsum : (∑ i : Fin n, π (a j i • y i)) =
        φ (f (∑ i : Fin n, a j i • Pi.single i 1)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, map_smul, hy i]
    rw [hsum]
    have hg_eq : (∑ i : Fin n, a j i • Pi.single i (1 : R)) = g (Pi.single j 1) :=
      pi_ring_eq_sum_smul_single (g (Pi.single j 1))
    rw [hg_eq, hgf.apply_apply_eq_zero, map_zero]
  let zL : Fin m → L := fun j ↦ ⟨zG j, hzL j⟩
  have hz_zero : QuotientAddGroup.mk' (matAddHom a L).range zL = 0 := by
    apply hιLG_inj
    rw [map_zero]
    exact (QuotientAddGroup.eq_zero_iff zG).mpr ⟨y, rfl⟩
  rw [QuotientAddGroup.mk'_apply] at hz_zero
  obtain ⟨l, hl⟩ := (QuotientAddGroup.eq_zero_iff zL).mp hz_zero
  let y' : Fin n → G := fun i ↦ y i - (l i).1
  have hy'_π : ∀ i : Fin n, π (y' i) = φ (f (Pi.single i 1)) := fun i ↦ by
    change π (y i - (l i).1) = _
    rw [map_sub, hy i, show π (l i).1 = 0 from (l i).2, sub_zero]
  have hy'_rel : ∀ j : Fin m, ∑ i : Fin n, a j i • y' i = 0 := fun j ↦ by
    have hlj : (∑ i : Fin n, a j i • (l i).1) = zG j := by
      have hlj' : (matAddHom a L l j).1 = (zL j).1 := congrArg Subtype.val (congrFun hl j)
      simpa [matAddHom, zL] using hlj'
    change ∑ i : Fin n, a j i • (y i - (l i).1) = 0
    simp only [smul_sub, Finset.sum_sub_distrib, hlj]
    exact sub_self (zG j)
  let ψ₀ : (Fin n → R) →ₗ[R] G :=
    { toFun := fun v ↦ ∑ i : Fin n, v i • y' i
      map_add' := fun v₁ v₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [mul_smul, Finset.smul_sum] }
  have hker_le : LinearMap.ker f ≤ LinearMap.ker ψ₀ := by
    rw [LinearMap.exact_iff.mp hgf]
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ← pi_ring_eq_sum_smul_single w, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, map_smul]
    have hgj : ψ₀ (g (Pi.single j 1)) = ∑ i : Fin n, a j i • y' i := rfl
    rw [hgj, hy'_rel j, smul_zero]
  let ψ : P →ₗ[R] G :=
    ((LinearMap.ker f).liftQ ψ₀ hker_le).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  have hπψ : π.comp ψ = φ := by
    apply LinearMap.ext
    intro p
    obtain ⟨v, rfl⟩ := hf p
    rw [← pi_ring_eq_sum_smul_single v, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, map_smul]
    congr 1
    have hquot : (f.quotKerEquivOfSurjective hf).symm (f (Pi.single i 1)) =
        Submodule.Quotient.mk (Pi.single i 1) :=
      (f.quotKerEquivOfSurjective hf).injective (by simp)
    change π (((LinearMap.ker f).liftQ ψ₀ hker_le)
      ((f.quotKerEquivOfSurjective hf).symm (f (Pi.single i 1)))) = φ (f (Pi.single i 1))
    rw [hquot, Submodule.liftQ_apply]
    have hψs : ψ₀ (Pi.single i 1) = y' i := by
      change ∑ i' : Fin n, (Pi.single i (1 : R) : Fin n → R) i' • y' i' = y' i
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi']
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hψs, hy'_π i]
  have hG_flat : Module.IsFlat R G := Module.Free.isFlat
  obtain ⟨k, qMap, hMap, hψ_fac⟩ := hG_flat ψ
  exact ⟨k, qMap, π.comp hMap, by rw [LinearMap.comp_assoc, ← hψ_fac, hπψ]⟩

/-- **Lemma 3.1, second part (submodule flatness over a commutative ring)**
(`\label{lem:dimension-obstruction}`, `inverse_limits_note.tex:L248-249`): over a commutative ring
`R`, if `Cot(R) ⊆ 𝓒_R`, then every submodule of a flat `R`-module (`Module.Flat R`) is flat. -/
theorem submodule_flat_of_cotorsion_subset_classC {R : Type u} [CommRing R]
    (hCot : ∀ (C : Type u) [AddCommGroup C] [Module R C],
      Module.IsCotorsion R C → IsSummandOfCountableSurjectiveInjectiveLimit R C)
    {F : Type u} [AddCommGroup F] [Module R F] [Module.Flat R F]
    (K : Submodule R F) : Module.Flat R K :=
  Module.isFlat_iff_flat.mp
    (submodule_isFlat_of_cotorsion_subset_classC hCot (Module.isFlat_iff_flat.mpr ‹_›) K)

/-- **Lemma 3.1, second part (weak global dimension bound)** (`\label{lem:dimension-obstruction}`,
`inverse_limits_note.tex:L248-249`): over a commutative ring `R`, if `Cot(R) ⊆ 𝓒_R`, then
`Ring.weakGlobalDimension R ≤ 1`. -/
theorem weakGlobalDimension_le_one_of_cotorsion_subset_classC {R : Type u} [CommRing R]
    (hCot : ∀ (C : Type u) [AddCommGroup C] [Module R C],
      Module.IsCotorsion R C → IsSummandOfCountableSurjectiveInjectiveLimit R C) :
    Ring.weakGlobalDimension R ≤ 1 := by
  change Ring.weakGlobalDimension R ≤ (1 : ℕ)
  rw [Ring.weakGlobalDimension_le_iff_hasFlatDimensionLE]
  intro X
  let π : (X →₀ R) →ₗ[R] X := Finsupp.linearCombination R (id : X → X)
  have hπ : Function.Surjective π := fun x ↦ ⟨Finsupp.single x 1, by simp [π]⟩
  let K := LinearMap.ker π
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom K.subtype) (ModuleCat.ofHom (Y := X) π) (by ext; simp [K])
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (fun x ↦ by simp [S, K]) K.injective_subtype hπ
  have _ : Module.Flat R S.X₂ := inferInstanceAs (Module.Flat R (X →₀ R))
  have hFlatK : Module.Flat R K := submodule_flat_of_cotorsion_subset_classC hCot K
  have hDimK : ModuleCat.HasFlatDimensionLE S.X₁ 0 :=
    (ModuleCat.hasFlatDimensionLE_zero_iff_flat S.X₁).mpr hFlatK
  exact hS.hasFlatDimensionLE_succ_of_flat_mid hDimK

end HomologicalObstruction

/-! ### 2. Lemma 3.2 (`\label{lem:orthogonality}`, `inverse_limits_note.tex:L283-286`) -/

section ProjectiveColimitOrthogonality

private def iterTowerMap {R : Type u} [Ring R] {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    (p : ∀ n, I (n + 1) →ₗ[R] I n) : ∀ {n m : ℕ}, n ≤ m → I m →ₗ[R] I n
  | _, 0, h => by
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact LinearMap.id
  | n, m + 1, h =>
    if hlt : n < m + 1 then
      (iterTowerMap p (Nat.le_of_lt_succ hlt)).comp (p m)
    else by
      have heq : n = m + 1 := le_antisymm h (Nat.not_lt.mp hlt)
      subst heq
      exact LinearMap.id

private theorem iterTowerMap_refl {R : Type u} [Ring R] {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    (p : ∀ n, I (n + 1) →ₗ[R] I n) (n : ℕ) :
    iterTowerMap p (le_refl n) = LinearMap.id := by
  cases n with
  | zero => rfl
  | succ m => simp [iterTowerMap]

private theorem iterTowerMap_step_right {R : Type u} [Ring R] {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    (p : ∀ n, I (n + 1) →ₗ[R] I n) {n m : ℕ} (h : n ≤ m) :
    iterTowerMap p (Nat.le_succ_of_le h) = (iterTowerMap p h).comp (p m) := by
  have hlt : n < m + 1 := Nat.lt_succ_of_le h
  simp [iterTowerMap, hlt]

private theorem p_comp_iterTowerMap {R : Type u} [Ring R] {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    (p : ∀ n, I (n + 1) →ₗ[R] I n) {n m : ℕ} (h : n + 1 ≤ m) :
    (p n).comp (iterTowerMap p h) = iterTowerMap p (Nat.le_of_succ_le h) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le h with heq | hlt
    · cases heq
      rw [iterTowerMap_refl, iterTowerMap_step_right p le_rfl, iterTowerMap_refl,
        LinearMap.comp_id, LinearMap.id_comp]
    · have hm : n + 1 ≤ m := Nat.le_of_lt_succ hlt
      rw [iterTowerMap_step_right p hm, iterTowerMap_step_right p (Nat.le_of_succ_le hm),
        ← LinearMap.comp_assoc, ih hm]

private theorem iterTowerMap_comp {R : Type u} [Ring R] {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    (p : ∀ n, I (n + 1) →ₗ[R] I n) {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    (iterTowerMap p huv).comp (iterTowerMap p hvw) = iterTowerMap p (huv.trans hvw) := by
  induction w with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hvw
    obtain rfl := Nat.eq_zero_of_le_zero huv
    rfl
  | succ w ih =>
    rcases eq_or_lt_of_le hvw with rfl | hlt
    · rw [iterTowerMap_refl, LinearMap.comp_id]
    · have hvw' : v ≤ w := Nat.le_of_lt_succ hlt
      rw [iterTowerMap_step_right p hvw', iterTowerMap_step_right p (huv.trans hvw'),
        ← LinearMap.comp_assoc, ih hvw']

/-- **Lemma 3.2 (directed-union form)** (`\label{lem:orthogonality}`,
`inverse_limits_note.tex:L283-286`): over any associative ring `R`, if `P` is the union
`⨆ i : ℕ, P_sub i = ⊤` of an increasing sequence of projective left `R`-submodules `P_sub i ≤ P`,
then `Ext¹_R(P, L)` is a subsingleton for every `L ∈ 𝓛_R`. -/
theorem ext_one_subsingleton_of_countable_projective_iSup {R P L : Type u} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup L] [Module R L]
    (P_sub : ℕ → Submodule R P) (hMono : Monotone P_sub) (hTop : ⨆ i : ℕ, P_sub i = ⊤)
    (hProj : ∀ i : ℕ, Module.Projective R (P_sub i))
    (hL : IsCountableSurjectiveInjectiveLimit R L) :
    Subsingleton (Abelian.Ext.{u} (ModuleCat.of R P) (ModuleCat.of R L) 1) := by
  obtain ⟨I, _, _, hInj, p, hp, ⟨eL⟩⟩ :=
    isCountableSurjectiveInjectiveLimit_iff_exists_tower.mp hL
  let F : Type u := P →₀ R
  let q : F →ₗ[R] P := Finsupp.linearCombination R (id : P → P)
  have hq : Function.Surjective q := fun y ↦
    ⟨Finsupp.single y 1, by dsimp only [q]; rw [Finsupp.linearCombination_single, id_eq, one_smul]⟩
  let K : Submodule R F := LinearMap.ker q
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom K.subtype) (ModuleCat.ofHom (Y := P) q) (by ext; simp [K])
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (fun x ↦ by simp [S, K]) K.injective_subtype hq
  have hprojF : CategoryTheory.Projective S.X₂ :=
    ModuleCat.projective_of_free Finsupp.basisSingleOne
  rw [Abelian.Ext.one_subsingleton_iff_of_projective (ModuleCat.of R L) S hS hprojF]
  intro x₁
  let g : K →ₗ[R] towerLimitSubmodule p := eL.toLinearMap.comp (Abelian.Ext.homEquiv₀ x₁).hom
  let gCoord : ∀ n : ℕ, K →ₗ[R] I n := fun n ↦ (towerLimitProj p n).comp g
  have hg_compat : ∀ n : ℕ, (p n).comp (gCoord (n + 1)) = gCoord n := fun n ↦ by
    ext k; exact (g k).2 n
  let X_sub : ℕ → Submodule R F := fun n ↦ (P_sub n).comap q
  have hX_mono : Monotone X_sub := fun _ _ h ↦ Submodule.comap_mono (hMono h)
  have hK_le : ∀ n : ℕ, K ≤ X_sub n := fun n x hx ↦ by
    change q x ∈ P_sub n
    rw [LinearMap.mem_ker.mp hx]
    exact (P_sub n).zero_mem
  let incK : ∀ n : ℕ, K →ₗ[R] X_sub n := fun n ↦ Submodule.inclusion (hK_le n)
  let incStep : ∀ n : ℕ, X_sub n →ₗ[R] X_sub (n + 1) :=
    fun n ↦ Submodule.inclusion (hX_mono (Nat.le_succ n))
  let qRest : ∀ n : ℕ, X_sub n →ₗ[R] P_sub n := fun n ↦
    (q.comp (X_sub n).subtype).codRestrict (P_sub n) fun z ↦ z.2
  have hqRest_surj : ∀ n : ℕ, Function.Surjective (qRest n) := fun n y ↦ by
    obtain ⟨x, hx⟩ := hq y.1
    exact ⟨⟨x, by change q x ∈ P_sub n; rw [hx]; exact y.2⟩, Subtype.ext hx⟩
  choose σ hσ using fun n ↦ by
    have _ : Module.Projective R (P_sub n) := hProj n
    exact Module.projective_lifting_property (qRest n) LinearMap.id (hqRest_surj n)
  let kProj : ∀ n : ℕ, X_sub n →ₗ[R] K := fun n ↦
    ((X_sub n).subtype - (X_sub n).subtype.comp ((σ n).comp (qRest n))).codRestrict K fun z ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub]
      have hσz : qRest n (σ n (qRest n z)) = qRest n z := LinearMap.congr_fun (hσ n) (qRest n z)
      have hqz : q ((σ n (qRest n z)).1) = q z.1 := congrArg Subtype.val hσz
      change q z.1 - q ((σ n (qRest n z)).1) = 0
      rw [hqz, sub_self]
  have hk_inc : ∀ n : ℕ, (kProj n).comp (incK n) = LinearMap.id := fun n ↦ by
    apply LinearMap.ext
    intro k
    apply Subtype.ext
    have hqk0 : qRest n (incK n k) = 0 := Subtype.ext k.2
    change k.1 - (σ n (qRest n (incK n k))).1 = k.1
    rw [hqk0, map_zero, Submodule.coe_zero, sub_zero]
  have hdecomp : ∀ n : ℕ, (incK n).comp (kProj n) + (σ n).comp (qRest n) = LinearMap.id := by
    intro n
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change (z.1 - (σ n (qRest n z)).1) + (σ n (qRest n z)).1 = z.1
    exact sub_add_cancel z.1 _
  have _ : Module.Injective R (I 0) := hInj 0
  obtain ⟨a₀, ha₀⟩ := Module.Injective.out
    (incK 0) (Submodule.inclusion_injective (hK_le 0)) (gCoord 0)
  have hstep : ∀ (n : ℕ) (an : { a : X_sub n →ₗ[R] I n // a.comp (incK n) = gCoord n }),
      ∃ an1 : { a : X_sub (n + 1) →ₗ[R] I (n + 1) // a.comp (incK (n + 1)) = gCoord (n + 1) },
        (p n).comp (an1.1.comp (incStep n)) = an.1 := by
    intro n ⟨an, han⟩
    have _ : Module.Projective R (P_sub n) := hProj n
    obtain ⟨tn, htn⟩ := Module.projective_lifting_property (p n) (an.comp (σ n)) (hp n)
    let bn : X_sub n →ₗ[R] I (n + 1) := (gCoord (n + 1)).comp (kProj n) + tn.comp (qRest n)
    have hbn_K : bn.comp (incK n) = gCoord (n + 1) := by
      apply LinearMap.ext
      intro k
      have hqk0 : qRest n (incK n k) = 0 := Subtype.ext k.2
      have hkk : kProj n (incK n k) = k := LinearMap.congr_fun (hk_inc n) k
      change gCoord (n + 1) (kProj n (incK n k)) + tn (qRest n (incK n k)) = gCoord (n + 1) k
      rw [hkk, hqk0, map_zero, add_zero]
    have hpbn : (p n).comp bn = an := by
      calc
        (p n).comp ((gCoord (n + 1)).comp (kProj n) + tn.comp (qRest n))
            = ((p n).comp (gCoord (n + 1))).comp (kProj n) + ((p n).comp tn).comp (qRest n) := by
              ext z; simp
        _ = (gCoord n).comp (kProj n) + (an.comp (σ n)).comp (qRest n) := by
              rw [hg_compat n, htn]
        _ = an.comp ((incK n).comp (kProj n) + (σ n).comp (qRest n)) := by
              rw [← han]; ext z; simp [LinearMap.comp_apply]
        _ = an := by rw [hdecomp n, LinearMap.comp_id]
    have _ : Module.Injective R (I (n + 1)) := hInj (n + 1)
    obtain ⟨an1, han1⟩ := Module.Injective.out (incStep n) (Submodule.inclusion_injective _) bn
    have han1_comp : an1.comp (incStep n) = bn := LinearMap.ext han1
    have han1_K : an1.comp (incK (n + 1)) = gCoord (n + 1) := by
      have hinc_eq : (incStep n).comp (incK n) = incK (n + 1) := rfl
      rw [← hinc_eq, ← LinearMap.comp_assoc, han1_comp, hbn_K]
    exact ⟨⟨an1, han1_K⟩, by rw [han1_comp, hpbn]⟩
  choose nxt hnxt using hstep
  let seqState : ∀ n : ℕ, { a : X_sub n →ₗ[R] I n // a.comp (incK n) = gCoord n } :=
    Nat.rec ⟨a₀, LinearMap.ext ha₀⟩ nxt
  let aMap : ∀ n : ℕ, X_sub n →ₗ[R] I n := fun n ↦ (seqState n).1
  have ha_K : ∀ n : ℕ, (aMap n).comp (incK n) = gCoord n := fun n ↦ (seqState n).2
  have ha_step : ∀ n : ℕ, (p n).comp ((aMap (n + 1)).comp (incStep n)) = aMap n :=
    fun n ↦ hnxt n (seqState n)
  have ha_iter : ∀ {k m : ℕ} (h : k ≤ m) (x : F) (hx : x ∈ X_sub k),
      iterTowerMap p h (aMap m ⟨x, hX_mono h hx⟩) = aMap k ⟨x, hx⟩ := by
    intro k m h x hx
    induction m with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero h
      rfl
    | succ m ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · rw [iterTowerMap_refl, LinearMap.id_apply]
      · have hkm : k ≤ m := Nat.le_of_lt_succ hlt
        rw [iterTowerMap_step_right p hkm, LinearMap.comp_apply]
        have hstep_x : p m (aMap (m + 1) ⟨x, hX_mono h hx⟩) = aMap m ⟨x, hX_mono hkm hx⟩ :=
          LinearMap.congr_fun (ha_step m) ⟨x, hX_mono hkm hx⟩
        rw [hstep_x, ih hkm]
  let sMap : ∀ i : ℕ, X_sub i →ₗ[R] towerLimitSubmodule p := fun i ↦
    (LinearMap.pi fun n : ℕ ↦
      (iterTowerMap p (le_max_right i n)).comp
        ((aMap (max i n)).comp (Submodule.inclusion (hX_mono (le_max_left i n))))).codRestrict
      (towerLimitSubmodule p) fun z n ↦ by
        change p n (iterTowerMap p (le_max_right i (n + 1))
          (aMap (max i (n + 1)) ⟨z.1, hX_mono (le_max_left i (n + 1)) z.2⟩)) =
          iterTowerMap p (le_max_right i n)
            (aMap (max i n) ⟨z.1, hX_mono (le_max_left i n) z.2⟩)
        have hle : max i n ≤ max i (n + 1) := max_le_max_left i (Nat.le_succ n)
        rw [← ha_iter hle z.1 (hX_mono (le_max_left i n) z.2)]
        have hcomp_rhs := LinearMap.congr_fun
          (iterTowerMap_comp p (le_max_right i n) hle)
          (aMap (max i (n + 1)) ⟨z.1, hX_mono (le_max_left i (n + 1)) z.2⟩)
        change iterTowerMap p (le_max_right i n)
          (iterTowerMap p hle (aMap (max i (n + 1)) _)) = _ at hcomp_rhs
        rw [hcomp_rhs]
        exact LinearMap.congr_fun (p_comp_iterTowerMap p (le_max_right i (n + 1)))
          (aMap (max i (n + 1)) ⟨z.1, hX_mono (le_max_left i (n + 1)) z.2⟩)
  have hs_indep : ∀ (i j : ℕ) (x : F) (hi : x ∈ X_sub i) (hj : x ∈ X_sub j),
      sMap i ⟨x, hi⟩ = sMap j ⟨x, hj⟩ := by
    intro i j x hi hj
    apply Subtype.ext
    funext n
    change iterTowerMap p (le_max_right i n) (aMap (max i n) ⟨x, _⟩) =
      iterTowerMap p (le_max_right j n) (aMap (max j n) ⟨x, _⟩)
    let M := max (max i j) n
    have hiM : max i n ≤ M := max_le_max_right n (le_max_left i j)
    have hjM : max j n ≤ M := max_le_max_right n (le_max_right i j)
    have hxM : x ∈ X_sub M :=
      hX_mono ((le_max_left i j).trans (le_max_left (max i j) n)) hi
    rw [← ha_iter hiM x (hX_mono (le_max_left i n) hi),
      ← ha_iter hjM x (hX_mono (le_max_left j n) hj)]
    have hci := LinearMap.congr_fun (iterTowerMap_comp p (le_max_right i n) hiM) (aMap M ⟨x, hxM⟩)
    have hcj := LinearMap.congr_fun (iterTowerMap_comp p (le_max_right j n) hjM) (aMap M ⟨x, hxM⟩)
    exact hci.trans hcj.symm
  have hcov : ∀ x : F, ∃ i : ℕ, x ∈ X_sub i := fun x ↦ by
    have hqx : q x ∈ ⨆ i : ℕ, P_sub i := hTop.symm ▸ Submodule.mem_top
    exact (Submodule.mem_iSup_of_directed P_sub hMono.directed_le).mp hqx
  choose idx hidx using hcov
  let hLiftLim : F →ₗ[R] towerLimitSubmodule p :=
    { toFun := fun x ↦ sMap (idx x) ⟨x, hidx x⟩
      map_add' := fun x y ↦ by
        let M := max (idx x) (idx y)
        have hxM : x ∈ X_sub M := hX_mono (le_max_left _ _) (hidx x)
        have hyM : y ∈ X_sub M := hX_mono (le_max_right _ _) (hidx y)
        rw [hs_indep (idx (x + y)) M (x + y) (hidx (x + y)) (add_mem hxM hyM),
          hs_indep (idx x) M x (hidx x) hxM, hs_indep (idx y) M y (hidx y) hyM]
        exact (sMap M).map_add ⟨x, hxM⟩ ⟨y, hyM⟩
      map_smul' := fun r x ↦ by
        have hrx : r • x ∈ X_sub (idx x) := Submodule.smul_mem _ r (hidx x)
        rw [hs_indep (idx (r • x)) (idx x) (r • x) (hidx (r • x)) hrx]
        exact (sMap (idx x)).map_smul r ⟨x, hidx x⟩ }
  have hhLift_K : hLiftLim.comp K.subtype = g := by
    apply LinearMap.ext
    intro k
    change sMap (idx k.1) ⟨k.1, hidx k.1⟩ = g k
    rw [hs_indep (idx k.1) 0 k.1 (hidx k.1) (hK_le 0 k.2)]
    apply Subtype.ext
    funext n
    change iterTowerMap p (le_max_right 0 n) (aMap (max 0 n) ⟨k.1, _⟩) = (g k).1 n
    have hm0 : max 0 n ≤ n := max_le (Nat.zero_le n) le_rfl
    rw [← ha_iter hm0 k.1 (hX_mono (le_max_left 0 n) (hK_le 0 k.2))]
    have hc0 := LinearMap.congr_fun (iterTowerMap_comp p (le_max_right 0 n) hm0)
      (aMap n ⟨k.1, hK_le n k.2⟩)
    change iterTowerMap p (le_max_right 0 n) (iterTowerMap p hm0 (aMap n _)) =
      iterTowerMap p (le_refl n) (aMap n _) at hc0
    rw [hc0, iterTowerMap_refl, LinearMap.id_apply]
    exact LinearMap.congr_fun (ha_K n) k
  let hLift : F →ₗ[R] L := eL.symm.toLinearMap.comp hLiftLim
  refine ⟨Abelian.Ext.mk₀ (ModuleCat.ofHom hLift), ?_⟩
  change (Abelian.Ext.mk₀ S.f).comp (Abelian.Ext.mk₀ (ModuleCat.ofHom hLift)) (zero_add 0) = x₁
  have hcomp_hom : S.f ≫ ModuleCat.ofHom hLift = Abelian.Ext.homEquiv₀ x₁ := by
    apply ModuleCat.hom_ext
    change (eL.symm.toLinearMap.comp hLiftLim).comp K.subtype = (Abelian.Ext.homEquiv₀ x₁).hom
    rw [LinearMap.comp_assoc, hhLift_K]
    ext k
    exact eL.symm_apply_apply _
  rw [Abelian.Ext.mk₀_comp_mk₀, hcomp_hom, Abelian.Ext.mk₀_homEquiv₀_apply]

/-- **Lemma 3.2 (direct-summand corollary for `𝓒_R`)** (`\label{lem:orthogonality}`,
`inverse_limits_note.tex:L283-286` and `L509-510`): under the hypotheses of Lemma 3.2,
`Ext¹_R(P, C)` is a subsingleton for every `C ∈ 𝓒_R`. -/
theorem ext_one_subsingleton_of_countable_projective_iSup_mem_classC {R P C : Type u} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup C] [Module R C]
    (P_sub : ℕ → Submodule R P) (hMono : Monotone P_sub) (hTop : ⨆ i : ℕ, P_sub i = ⊤)
    (hProj : ∀ i : ℕ, Module.Projective R (P_sub i))
    (hC : IsSummandOfCountableSurjectiveInjectiveLimit R C) :
    Subsingleton (Abelian.Ext.{u} (ModuleCat.of R P) (ModuleCat.of R C) 1) := by
  rcases (isSummandOfCountableSurjectiveInjectiveLimit_iff R C).mp hC with
    ⟨L, _, _, hL, i, r, hri⟩
  have hsubL := ext_one_subsingleton_of_countable_projective_iSup P_sub hMono hTop hProj hL
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  suffices ∀ e : Abelian.Ext.{u} (ModuleCat.of R P) (ModuleCat.of R C) 1, e = 0 by
    rw [this e₁, this e₂]
  intro e
  have hid : ModuleCat.ofHom i ≫ ModuleCat.ofHom r = 𝟙 (ModuleCat.of R C) :=
    ModuleCat.hom_ext hri
  rw [← e.comp_mk₀_id, ← hid, ← Abelian.Ext.mk₀_comp_mk₀,
    ← Abelian.Ext.comp_assoc_of_second_deg_zero,
    hsubL.elim (e.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom i)) (add_zero 1)) 0,
    Abelian.Ext.zero_comp]

/-- **Lemma 3.2 (categorical filtered-colimit form)** (`\label{lem:orthogonality}`,
`inverse_limits_note.tex:L283-286`): over any associative ring `R`, for any diagram
`G : ℕ ⥤ ModuleCat.{u} R` of projective objects with monomorphic transition maps and any left
`R`-module `L ∈ 𝓛_R`, `Ext¹_R(colimit G, L)` is a subsingleton. -/
theorem ext_one_subsingleton_of_countable_mono_colimit_projective {R L : Type u} [Ring R]
    [AddCommGroup L] [Module R L] (G : ℕ ⥤ ModuleCat.{u} R)
    (hProj : ∀ i : ℕ, CategoryTheory.Projective (G.obj i))
    (hMonoStep : ∀ i : ℕ, Mono (G.map (homOfLE (Nat.le_succ i))))
    (hL : IsCountableSurjectiveInjectiveLimit R L) :
    Subsingleton (Abelian.Ext.{u} (colimit G) (ModuleCat.of R L) 1) := by
  have hMonoAll : ∀ {i j : ℕ} (h : i ≤ j), Mono (G.map (homOfLE h)) := by
    intro i j h
    induction j with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero h
      have hh : homOfLE h = 𝟙 0 := Subsingleton.elim _ _
      rw [hh, G.map_id]
      infer_instance
    | succ j ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · have hh : homOfLE h = 𝟙 (j + 1) := Subsingleton.elim _ _
        rw [hh, G.map_id]
        infer_instance
      · have hij : i ≤ j := Nat.le_of_lt_succ hlt
        have hcomp : homOfLE h = homOfLE hij ≫ homOfLE (Nat.le_succ j) := rfl
        rw [hcomp, G.map_comp]
        have _ := ih hij
        have _ := hMonoStep j
        exact mono_comp _ _
  let cMod := ModuleCat.FilteredColimits.colimitCocone.{0, u} G
  let hcMod := ModuleCat.FilteredColimits.colimitCoconeIsColimit.{0, u} G
  have hι_inj : ∀ i : ℕ, Function.Injective (cMod.ι.app i).hom := fun i x y hxy ↦ by
    have hxy' : (G ⋙ forget (ModuleCat.{u} R)).ιColimitType i x =
        (G ⋙ forget (ModuleCat.{u} R)).ιColimitType i y := hxy
    have hrel : Types.FilteredColimit.Rel.{0, u} (G ⋙ forget (ModuleCat.{u} R)) ⟨i, x⟩ ⟨i, y⟩ :=
      (Types.FilteredColimit.rel_eq_eqvGen_colimitTypeRel
        (G ⋙ forget (ModuleCat.{u} R))).symm ▸
        (((G ⋙ forget (ModuleCat.{u} R)).ιColimitType_eq_iff x y).mp hxy')
    obtain ⟨k, f, g, hfg⟩ := hrel
    have hf : f = homOfLE (leOfHom f) := rfl
    have hg : g = homOfLE (leOfHom f) := Subsingleton.elim _ _
    have hfg' : (G.map (homOfLE (leOfHom f))).hom x = (G.map (homOfLE (leOfHom f))).hom y := by
      rw [← hf]
      exact hfg.trans (congrArg (fun m ↦ (G.map m).hom y) hg)
    exact ((ModuleCat.mono_iff_injective _).mp (hMonoAll (leOfHom f))) hfg'
  let P_sub : ℕ → Submodule R (cMod.pt : Type u) := fun i ↦ LinearMap.range (cMod.ι.app i).hom
  have hP_mono : Monotone P_sub := by
    rintro i j hij z ⟨x, hx⟩
    refine ⟨(G.map (homOfLE hij)).hom x, ?_⟩
    rw [← hx]
    change (G.map (homOfLE hij) ≫ cMod.ι.app j).hom x = (cMod.ι.app i).hom x
    rw [cMod.w]
  have hP_top : ⨆ i : ℕ, P_sub i = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨i, y, hy⟩ := ModuleCat.FilteredColimits.M.mk_surjective.{0, u} G x
    exact Submodule.mem_iSup_of_mem i ⟨y, hy⟩
  have hP_proj : ∀ i : ℕ, Module.Projective R (P_sub i) := fun i ↦ by
    have _ : CategoryTheory.Projective (G.obj i) := hProj i
    have _ : Module.Projective R (G.obj i) := ModuleCat.projective_of_module_projective (G.obj i)
    exact Module.Projective.of_equiv (LinearEquiv.ofInjective (cMod.ι.app i).hom (hι_inj i))
  have hsubM : Subsingleton (Abelian.Ext.{u} cMod.pt (ModuleCat.of R L) 1) :=
    ext_one_subsingleton_of_countable_projective_iSup P_sub hP_mono hP_top hP_proj hL
  have _ : Subsingleton (((Abelian.extFunctor 1).obj (op cMod.pt)).obj (ModuleCat.of R L)) :=
    hsubM
  let isoColim : colimit G ≅ cMod.pt := colimit.isoColimitCocone ⟨cMod, hcMod⟩
  exact (((Abelian.extFunctor 1).mapIso isoColim.symm.op).app
    (ModuleCat.of R L)).addCommGroupIsoToAddEquiv.subsingleton

end ProjectiveColimitOrthogonality

end Papers.arxiv_2609_36089
