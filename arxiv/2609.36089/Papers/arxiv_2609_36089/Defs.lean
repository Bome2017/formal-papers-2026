module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chencheng Zhang, "A note on inverse limits
   of injective modules", arXiv:2609.36089, https://arxiv.org/abs/2609.36089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_36089/README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.GroupTheory.Divisible
public import PaperLib.RingTheory.Flat.PureInjective
public import TauCeti.CategoryTheory.Preadditive.TowerDifference

import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Projection

/-!
# Inverse Limits of Injective Modules: Core Classes, Copresentations, and Tower Sequences

Following Chencheng Zhang, *A note on inverse limits of injective modules* (`arXiv:2609.36089`),
this module develops the module classes, injective-divisible copresentations, and countable tower
exact sequences comparing countable surjective inverse limits of injective left `R`-modules with
cotorsion left `R`-modules over an associative unital ring `R`:

1. **`Ext¹` characterizations and closure of flat and cotorsion modules**: `Ext¹`-orthogonality
   criteria for `Module.IsCotorsion R C` plus invariance and product/retract closure.
2. **Classes `𝓛_R` and `𝓒_R`**: `IsCountableSurjectiveInjectiveLimit`, compatible-thread
   submodules `towerLimitSubmodule`, surjective projections `towerLimitProj`, limit cone
   `towerLimitConeIsLimit`, and direct summands `IsSummandOfCountableSurjectiveInjectiveLimit`
   with `IsCompl` and binary-product criteria.
3. **Coinduced modules and copresentations (Lemma 2.1)**: injectivity of coextended divisible
   abelian groups, divisibility of `ℤ`-injective groups, and canonical copresentations
   `0 → M → E → Hom_ℤ(R, D)`.
4. **Product–difference short exact sequence**: epimorphicity of `F.towerDifference` and short
   exactness of `0 → lim F → ∏_n F(n) → ∏_n F(n) → 0` for epimorphic towers in `ModuleCat.{u} R`.

## Main declarations

- `Papers.arxiv_2609_36089.isFlat_congr`,
  `Papers.arxiv_2609_36089.isCotorsion_of_retract`,
  `Papers.arxiv_2609_36089.isCotorsion_congr`,
  `Papers.arxiv_2609_36089.isCotorsion_prod`,
  `Papers.arxiv_2609_36089.isCotorsion_pi`,
  `Papers.arxiv_2609_36089.isCotorsion_iff_ext_one_subsingleton`,
  `Papers.arxiv_2609_36089.isCotorsion_iff_flat_ext_one_subsingleton`.
- `Papers.arxiv_2609_36089.IsCountableSurjectiveInjectiveLimit`,
  `Papers.arxiv_2609_36089.towerLimitSubmodule`,
  `Papers.arxiv_2609_36089.towerLimitProj`,
  `Papers.arxiv_2609_36089.surjective_towerLimitProj`,
  `Papers.arxiv_2609_36089.towerLimitCone`,
  `Papers.arxiv_2609_36089.towerLimitConeIsLimit`,
  `Papers.arxiv_2609_36089.isCountableSurjectiveInjectiveLimit_iff_exists_tower`,
  `Papers.arxiv_2609_36089.IsCountableSurjectiveInjectiveLimit.congr`,
  `Papers.arxiv_2609_36089.IsCountableSurjectiveInjectiveLimit.of_injective`,
  `Papers.arxiv_2609_36089.IsCountableSurjectiveInjectiveLimit.prod`,
  `Papers.arxiv_2609_36089.IsSummandOfCountableSurjectiveInjectiveLimit`,
  `Papers.arxiv_2609_36089.IsSummandOfCountableSurjectiveInjectiveLimit.of_retract`,
  `Papers.arxiv_2609_36089.IsSummandOfCountableSurjectiveInjectiveLimit.congr`,
  `Papers.arxiv_2609_36089.isSummandOfCountableSurjectiveInjectiveLimit_iff_exists_prod_left`,
  `Papers.arxiv_2609_36089.isSummandOfCountableSurjectiveInjectiveLimit_iff_exists_isCompl`.
- `Papers.arxiv_2609_36089.injective_coextendScalars_int_of_divisible`,
  `Papers.arxiv_2609_36089.module_injective_coextendScalars_int_of_divisible`,
  `Papers.arxiv_2609_36089.divisibleByIntOfInjective`,
  `Papers.arxiv_2609_36089.exists_injective_addMonoidHom_divisible`,
  `Papers.arxiv_2609_36089.exists_injective_copresentation`,
  `Papers.arxiv_2609_36089.epi_towerDifference_of_epi`,
  `Papers.arxiv_2609_36089.shortExact_towerDifference_of_epi`.
-/

public section

namespace Papers.arxiv_2609_36089

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/-! ### 1. `Ext¹` characterizations and closure properties of flat and cotorsion modules -/

section FlatAndCotorsionClosure

variable {R M N C D : Type u} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- Govorov–Lazard left-module flatness is preserved along `R`-linear equivalences. -/
theorem isFlat_of_linearEquiv (hM : Module.IsFlat R M) (e : M ≃ₗ[R] N) :
    Module.IsFlat R N := by
  rw [Module.isFlat_iff] at hM ⊢
  intro P _ _ _ f
  obtain ⟨k, g, h, hfg⟩ := hM (e.symm.toLinearMap.comp f)
  refine ⟨k, g, e.toLinearMap.comp h, ?_⟩
  ext p
  simpa using congrArg e (LinearMap.congr_fun hfg p)

/-- Two `R`-linearly equivalent left `R`-modules satisfy `Module.IsFlat R` simultaneously. -/
theorem isFlat_congr (e : M ≃ₗ[R] N) : Module.IsFlat R M ↔ Module.IsFlat R N :=
  ⟨fun h ↦ isFlat_of_linearEquiv h e, fun h ↦ isFlat_of_linearEquiv h e.symm⟩

/-- Any retract of a cotorsion left `R`-module along an `R`-linear section-retraction pair
`r.comp i = LinearMap.id` is cotorsion. -/
theorem isCotorsion_of_retract (hD : Module.IsCotorsion R D)
    {i : C →ₗ[R] D} {r : D →ₗ[R] C} (hri : r.comp i = LinearMap.id) :
    Module.IsCotorsion R C := by
  rw [Module.isCotorsion_iff] at hD ⊢
  intro A B _ _ _ _ u hu hflat
  rw [LinearMap.isRelInjective_iff]
  intro g
  obtain ⟨h, hh⟩ := (LinearMap.isRelInjective_iff _ _).mp (hD u hu hflat) (i.comp g)
  exact ⟨r.comp h, by
    rw [LinearMap.comp_assoc, hh, ← LinearMap.comp_assoc, hri, LinearMap.id_comp]⟩

/-- Cotorsion of left `R`-modules is preserved along `R`-linear equivalences. -/
theorem isCotorsion_of_linearEquiv (hC : Module.IsCotorsion R C) (e : C ≃ₗ[R] D) :
    Module.IsCotorsion R D :=
  isCotorsion_of_retract hC (i := e.symm.toLinearMap) (r := e.toLinearMap) (by ext; simp)

/-- Two `R`-linearly equivalent left `R`-modules satisfy `Module.IsCotorsion R` simultaneously. -/
theorem isCotorsion_congr (e : C ≃ₗ[R] D) :
    Module.IsCotorsion R C ↔ Module.IsCotorsion R D :=
  ⟨fun h ↦ isCotorsion_of_linearEquiv h e, fun h ↦ isCotorsion_of_linearEquiv h e.symm⟩

/-- The binary product `C × D` of two cotorsion left `R`-modules is cotorsion. -/
theorem isCotorsion_prod (hC : Module.IsCotorsion R C) (hD : Module.IsCotorsion R D) :
    Module.IsCotorsion R (C × D) := by
  rw [Module.isCotorsion_iff] at hC hD ⊢
  intro A B _ _ _ _ u hu hflat
  rw [LinearMap.isRelInjective_iff]
  intro g
  obtain ⟨h₁, hh₁⟩ :=
    (LinearMap.isRelInjective_iff _ _).mp (hC u hu hflat) ((LinearMap.fst R C D).comp g)
  obtain ⟨h₂, hh₂⟩ :=
    (LinearMap.isRelInjective_iff _ _).mp (hD u hu hflat) ((LinearMap.snd R C D).comp g)
  refine ⟨h₁.prod h₂, ?_⟩
  ext a
  · exact LinearMap.congr_fun hh₁ a
  · exact LinearMap.congr_fun hh₂ a

/-- Any `Type u`-indexed product `∀ j : ι, K j` of cotorsion left `R`-modules is cotorsion. -/
theorem isCotorsion_pi {ι : Type u} {K : ι → Type u}
    [∀ j, AddCommGroup (K j)] [∀ j, Module R (K j)]
    (hK : ∀ j, Module.IsCotorsion R (K j)) :
    Module.IsCotorsion R (∀ j, K j) := by
  rw [Module.isCotorsion_iff]
  intro A B _ _ _ _ u hu hflat
  rw [LinearMap.isRelInjective_iff]
  intro g
  choose h hh using fun j ↦
    (LinearMap.isRelInjective_iff _ _).mp
      ((Module.isCotorsion_iff (R := R) (C := K j)).mp (hK j) u hu hflat)
      ((LinearMap.proj j).comp g)
  refine ⟨LinearMap.pi h, ?_⟩
  ext a j
  exact LinearMap.congr_fun (hh j) a

/-- Over an arbitrary associative ring `R`, a left `R`-module `C` is Enochs cotorsion
(`Section 1`, `inverse_limits_note.tex:L82-85`) if and only if `Ext¹_R(F, C)` is a subsingleton
for every Govorov–Lazard flat object `F : ModuleCat.{u} R`. -/
theorem isCotorsion_iff_ext_one_subsingleton :
    Module.IsCotorsion R C ↔
      ∀ (F : ModuleCat.{u} R), Module.IsFlat R F →
        Subsingleton (Abelian.Ext.{u} F (ModuleCat.of R C) 1) := by
  constructor
  · intro hC F hF
    let p : (F →₀ R) →ₗ[R] F := Finsupp.linearCombination R (id : F → F)
    have hp : Function.Surjective p := fun x ↦ ⟨Finsupp.single x 1, by simp [p]⟩
    let S : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker p).subtype) (ModuleCat.ofHom (Y := F) p)
        (by ext; simp)
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      (fun x ↦ by simp [S]) (LinearMap.ker p).injective_subtype hp
    have hproj : CategoryTheory.Projective S.X₂ :=
      ModuleCat.projective_of_free Finsupp.basisSingleOne
    rw [Abelian.Ext.one_subsingleton_iff_of_projective (ModuleCat.of R C) S hS hproj]
    intro x₁
    have hquot : Module.IsFlat R ((F →₀ R) ⧸ LinearMap.range (LinearMap.ker p).subtype) := by
      rw [Submodule.range_subtype]
      exact isFlat_of_linearEquiv hF (p.quotKerEquivOfSurjective hp).symm
    obtain ⟨h, hh⟩ := (LinearMap.isRelInjective_iff _ _).mp
      ((Module.isCotorsion_iff (R := R) (C := C)).mp hC (LinearMap.ker p).subtype
        (LinearMap.ker p).injective_subtype hquot) (Abelian.Ext.homEquiv₀ x₁).hom
    refine ⟨Abelian.Ext.mk₀ (ModuleCat.ofHom h), ?_⟩
    change (Abelian.Ext.mk₀ S.f).comp (Abelian.Ext.mk₀ (ModuleCat.ofHom h)) (zero_add 0) = x₁
    rw [Abelian.Ext.mk₀_comp_mk₀, show S.f ≫ ModuleCat.ofHom h = Abelian.Ext.homEquiv₀ x₁ from
      ModuleCat.hom_ext hh, Abelian.Ext.mk₀_homEquiv₀_apply]
  · intro hext
    rw [Module.isCotorsion_iff]
    intro A B _ _ _ _ i hi hflat
    rw [LinearMap.isRelInjective_iff]
    intro g
    let S : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (ModuleCat.ofHom i) (ModuleCat.ofHom (LinearMap.range i).mkQ)
        (by ext a; simp)
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      (LinearMap.exact_iff.mpr (LinearMap.range i).ker_mkQ) hi (LinearMap.range i).mkQ_surjective
    have hsub : Subsingleton (Abelian.Ext.{u} S.X₃ (ModuleCat.of R C) 1) := hext S.X₃ hflat
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R C)
      (Abelian.Ext.mk₀ (ModuleCat.ofHom g)) (add_zero 1) (Subsingleton.elim _ _)
    refine ⟨(Abelian.Ext.homEquiv₀ x₂).hom, ?_⟩
    rw [← Abelian.Ext.mk₀_homEquiv₀_apply x₂, Abelian.Ext.mk₀_comp_mk₀] at hx₂
    exact congrArg ModuleCat.Hom.hom ((Abelian.Ext.mk₀_bijective _ _).1 hx₂)

end FlatAndCotorsionClosure

section CommFlatExtBridge

variable {R C : Type u} [CommRing R] [AddCommGroup C] [Module R C]

/-- Over a commutative ring `R`, a module `C` is Enochs cotorsion
(`Section 1`, `inverse_limits_note.tex:L82-85`) if and only if `Ext¹_R(F, C)` is a subsingleton
for every `F : ModuleCat.{u} R` satisfying `Module.Flat R F`. -/
theorem isCotorsion_iff_flat_ext_one_subsingleton :
    Module.IsCotorsion R C ↔
      ∀ (F : ModuleCat.{u} R), Module.Flat R F →
        Subsingleton (Abelian.Ext.{u} F (ModuleCat.of R C) 1) := by
  simp only [isCotorsion_iff_ext_one_subsingleton, Module.isFlat_iff_flat]

end CommFlatExtBridge

/-! ### 2. Countable surjective inverse limits of injectives (`𝓛_R`) and summands (`𝓒_R`) -/

section CountableSurjectiveInjectiveLimits

/-- A left `R`-module `M` belongs to the class `𝓛_R` (`Section 1`,
`inverse_limits_note.tex:L75-78`) of countable surjective inverse limits of injective modules if
there is a tower `F : ℕᵒᵖ ⥤ ModuleCat.{u} R` of injective objects with epimorphic step transitions
whose limit is isomorphic to `ModuleCat.of R M`. -/
def IsCountableSurjectiveInjectiveLimit (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∃ F : ℕᵒᵖ ⥤ ModuleCat.{u} R,
    (∀ n : ℕ, CategoryTheory.Injective (F.obj (Opposite.op n))) ∧
    (∀ n : ℕ, CategoryTheory.Epi (F.map (CategoryTheory.homOfLE (Nat.le_succ n)).op)) ∧
    Nonempty (ModuleCat.of R M ≅ CategoryTheory.Limits.limit F)

/-- Definitional expansion of `IsCountableSurjectiveInjectiveLimit`. -/
theorem isCountableSurjectiveInjectiveLimit_def (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] :
    IsCountableSurjectiveInjectiveLimit R M =
      (∃ F : ℕᵒᵖ ⥤ ModuleCat.{u} R,
        (∀ n : ℕ, CategoryTheory.Injective (F.obj (Opposite.op n))) ∧
        (∀ n : ℕ, CategoryTheory.Epi (F.map (CategoryTheory.homOfLE (Nat.le_succ n)).op)) ∧
        Nonempty (ModuleCat.of R M ≅ CategoryTheory.Limits.limit F)) := by
  rfl

/-- Logical equivalence characterization of `IsCountableSurjectiveInjectiveLimit`. -/
@[grind =]
theorem isCountableSurjectiveInjectiveLimit_iff (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] :
    IsCountableSurjectiveInjectiveLimit R M ↔
      ∃ F : ℕᵒᵖ ⥤ ModuleCat.{u} R,
        (∀ n : ℕ, CategoryTheory.Injective (F.obj (Opposite.op n))) ∧
        (∀ n : ℕ, CategoryTheory.Epi (F.map (CategoryTheory.homOfLE (Nat.le_succ n)).op)) ∧
        Nonempty (ModuleCat.of R M ≅ CategoryTheory.Limits.limit F) :=
  Iff.rfl

variable {R : Type u} [Ring R]

/-- The compatible-thread submodule `{x : ∀ n, I n | ∀ n, p n (x (n + 1)) = x n}` of an inverse
sequence of `R`-linear maps `p n : I (n + 1) →ₗ[R] I n`. -/
@[expose]
def towerLimitSubmodule {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    (p : ∀ n, I (n + 1) →ₗ[R] I n) : Submodule R (∀ n, I n) where
  carrier := {x | ∀ n, p n (x (n + 1)) = x n}
  add_mem' hx hy n := by simp [hx n, hy n]
  zero_mem' n := by simp
  smul_mem' r x hx n := by simp [hx n]

/-- Carrier-set expansion of `towerLimitSubmodule`. -/
theorem towerLimitSubmodule_def {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)] (p : ∀ n, I (n + 1) →ₗ[R] I n) :
    (towerLimitSubmodule p : Set (∀ n, I n)) = {x | ∀ n, p n (x (n + 1)) = x n} := by
  rfl

/-- Membership characterization for `towerLimitSubmodule`. -/
@[simp, grind =]
theorem mem_towerLimitSubmodule_iff {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    (p : ∀ n, I (n + 1) →ₗ[R] I n) (x : ∀ n, I n) :
    x ∈ towerLimitSubmodule p ↔ ∀ n, p n (x (n + 1)) = x n := by
  rfl

/-- The `n`-th coordinate projection `towerLimitSubmodule p →ₗ[R] I n` out of the
compatible-thread submodule. -/
@[expose]
def towerLimitProj {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    (p : ∀ n, I (n + 1) →ₗ[R] I n) (n : ℕ) : towerLimitSubmodule p →ₗ[R] I n :=
  (LinearMap.proj n).comp (towerLimitSubmodule p).subtype

/-- Definitional expansion of `towerLimitProj`. -/
theorem towerLimitProj_def {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    (p : ∀ n, I (n + 1) →ₗ[R] I n) (n : ℕ) :
    towerLimitProj p n =
      (LinearMap.proj n).comp (towerLimitSubmodule p).subtype := by
  rfl

/-- Evaluation of `towerLimitProj` at a compatible thread. -/
@[simp, grind =]
theorem towerLimitProj_apply {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    (p : ∀ n, I (n + 1) →ₗ[R] I n) (n : ℕ) (x : towerLimitSubmodule p) :
    towerLimitProj p n x = (x : ∀ k, I k) n := by
  rfl

/-- Compatibility of `towerLimitProj` with the step transition `p n`. -/
@[simp]
theorem comp_towerLimitProj_succ {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    (p : ∀ n, I (n + 1) →ₗ[R] I n) (n : ℕ) :
    (p n).comp (towerLimitProj p (n + 1)) = towerLimitProj p n :=
  LinearMap.ext fun x ↦ x.2 n

private lemma exists_tower_section :
    ∀ (n : ℕ) {I : ℕ → Type u} [∀ k, AddCommGroup (I k)] [∀ k, Module R (I k)]
      (p : ∀ k, I (k + 1) →ₗ[R] I k), (∀ k, Function.Surjective (p k)) →
      ∀ y : I n, ∃ x : ∀ k, I k, x n = y ∧ ∀ k, p k (x (k + 1)) = x k
  | 0, I, _, _, p, hp, y =>
    let x : ∀ k, I k := Nat.rec y (fun k xk ↦ (hp k xk).choose)
    ⟨x, rfl, fun k ↦ (hp k (x k)).choose_spec⟩
  | n + 1, I, _, _, p, hp, y => by
    obtain ⟨x', hx'n, hx'⟩ := exists_tower_section n (I := fun k ↦ I (k + 1))
      (fun k ↦ p (k + 1)) (fun k ↦ hp (k + 1)) y
    refine ⟨fun k ↦ Nat.casesOn k (p 0 (x' 0)) x', hx'n, fun k ↦ ?_⟩
    cases k with
    | zero => rfl
    | succ k => exact hx' k

/-- Every coordinate projection `towerLimitProj p n` from the compatible-thread submodule of a
surjective inverse sequence is surjective. -/
theorem surjective_towerLimitProj {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)]
    {p : ∀ n, I (n + 1) →ₗ[R] I n} (hp : ∀ n, Function.Surjective (p n)) (n : ℕ) :
    Function.Surjective (towerLimitProj p n) := fun y ↦ by
  obtain ⟨x, hxn, hx⟩ := exists_tower_section n p hp y
  exact ⟨⟨x, hx⟩, hxn⟩

/-- The explicit cone over `Functor.ofOpSequence (fun n ↦ ModuleCat.ofHom (p n))` with vertex
`ModuleCat.of R (towerLimitSubmodule p)` and projections `towerLimitProj`. -/
@[expose]
def towerLimitCone {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)] (p : ∀ n, I (n + 1) →ₗ[R] I n) :
    Cone (Functor.ofOpSequence (X := fun n ↦ ModuleCat.of R (I n))
      (fun n ↦ ModuleCat.ofHom (p n))) where
  pt := ModuleCat.of R (towerLimitSubmodule p)
  π := NatTrans.ofOpSequence (fun n ↦ ModuleCat.ofHom (towerLimitProj p n)) fun n ↦ by
    ext x
    simp only [Functor.const_obj_obj, Functor.const_obj_map,
      Functor.ofOpSequence_map_homOfLE_succ]
    exact (x.2 n).symm

/-- Vertex object of `towerLimitCone`. -/
@[simp]
theorem towerLimitCone_pt {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)] (p : ∀ n, I (n + 1) →ₗ[R] I n) :
    (towerLimitCone p).pt = ModuleCat.of R (towerLimitSubmodule p) := by
  rfl

/-- Evaluation of the `n`-th leg of `towerLimitCone`. -/
@[simp]
theorem towerLimitCone_π_app {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)] (p : ∀ n, I (n + 1) →ₗ[R] I n) (j : ℕᵒᵖ) :
    (towerLimitCone p).π.app j = ModuleCat.ofHom (towerLimitProj p j.unop) := by
  rfl

/-- The explicit thread cone `towerLimitCone p` is a limit cone in `ModuleCat.{u} R`. -/
def towerLimitConeIsLimit {I : ℕ → Type u}
    [∀ n, AddCommGroup (I n)] [∀ n, Module R (I n)] (p : ∀ n, I (n + 1) →ₗ[R] I n) :
    IsLimit (towerLimitCone p) where
  lift s := ModuleCat.ofHom <|
    (LinearMap.pi fun n ↦ (s.π.app (op n)).hom).codRestrict (towerLimitSubmodule p)
      fun y n ↦ by
        have hw := s.w (homOfLE (Nat.le_add_right n 1)).op
        rw [Functor.ofOpSequence_map_homOfLE_succ] at hw
        exact congr(($hw).hom y)
  fac _ _ := by ext; rfl
  uniq s m hm := by
    ext y
    exact Subtype.ext (funext fun n ↦ congr(($(hm (op n))).hom y))

/-- Concrete module-theoretic characterization of `IsCountableSurjectiveInjectiveLimit`
(`Section 1`, `inverse_limits_note.tex:L75-78`): `M` belongs to `𝓛_R` if and only if `M` is
`R`-linearly isomorphic to the compatible-thread submodule `towerLimitSubmodule p` of a sequence
of surjective `R`-linear maps between injective left `R`-modules. -/
theorem isCountableSurjectiveInjectiveLimit_iff_exists_tower
    {M : Type u} [AddCommGroup M] [Module R M] :
    IsCountableSurjectiveInjectiveLimit R M ↔
      ∃ (I : ℕ → Type u) (_ : ∀ n, AddCommGroup (I n)) (_ : ∀ n, Module R (I n))
        (_ : ∀ n, Module.Injective R (I n)) (p : ∀ n, I (n + 1) →ₗ[R] I n),
        (∀ n, Function.Surjective (p n)) ∧
        Nonempty (M ≃ₗ[R] towerLimitSubmodule p) := by
  constructor
  · rintro ⟨F, hInj, hEpi, ⟨isoM⟩⟩
    let I : ℕ → Type u := fun n ↦ F.obj (op n)
    have hInjMod : ∀ n, Module.Injective R (I n) := fun n ↦
      @Module.injective_module_of_injective_object R (I n) _ _ _ (hInj n)
    let p : ∀ n, I (n + 1) →ₗ[R] I n := fun n ↦ (F.map (homOfLE (Nat.le_succ n)).op).hom
    have hp : ∀ n, Function.Surjective (p n) := fun n ↦
      (ModuleCat.epi_iff_surjective _).mp (hEpi n)
    let D : ℕᵒᵖ ⥤ ModuleCat.{u} R :=
      Functor.ofOpSequence (X := fun n ↦ ModuleCat.of R (I n)) (fun n ↦ ModuleCat.ofHom (p n))
    let eDF : D ≅ F :=
      { hom := NatTrans.ofOpSequence (fun n ↦ 𝟙 (F.obj (op n))) fun n ↦ by
          ext x; simp [D, p, Functor.ofOpSequence_map_homOfLE_succ]; rfl
        inv := NatTrans.ofOpSequence (fun n ↦ 𝟙 (F.obj (op n))) fun n ↦ by
          ext x; simp [D, p, Functor.ofOpSequence_map_homOfLE_succ]; rfl
        hom_inv_id := by ext ⟨n⟩ x; rfl
        inv_hom_id := by ext ⟨n⟩ x; rfl }
    let isoLim : limit F ≅ ModuleCat.of R (towerLimitSubmodule p) :=
      HasLimit.isoOfNatIso eDF.symm ≪≫
        limit.isoLimitCone ⟨towerLimitCone p, towerLimitConeIsLimit p⟩
    exact ⟨I, inferInstance, inferInstance, hInjMod, p, hp, ⟨(isoM ≪≫ isoLim).toLinearEquiv⟩⟩
  · rintro ⟨I, _, _, hInj, p, hp, ⟨eM⟩⟩
    let D : ℕᵒᵖ ⥤ ModuleCat.{u} R :=
      Functor.ofOpSequence (X := fun n ↦ ModuleCat.of R (I n)) (fun n ↦ ModuleCat.ofHom (p n))
    refine ⟨D, fun n ↦ @Module.injective_object_of_injective_module R (I n) _ _ _ (hInj n),
      fun n ↦ ?_, ⟨eM.toModuleIso ≪≫
        (limit.isoLimitCone ⟨towerLimitCone p, towerLimitConeIsLimit p⟩).symm⟩⟩
    change Epi (D.map (homOfLE (Nat.le_add_right n 1)).op)
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact (ModuleCat.epi_iff_surjective _).mpr (hp n)

/-- `IsCountableSurjectiveInjectiveLimit R` is preserved along `R`-linear equivalences. -/
theorem IsCountableSurjectiveInjectiveLimit.of_linearEquiv
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsCountableSurjectiveInjectiveLimit R M) (e : M ≃ₗ[R] N) :
    IsCountableSurjectiveInjectiveLimit R N := by
  rcases hM with ⟨F, hInj, hEpi, ⟨isoM⟩⟩
  exact ⟨F, hInj, hEpi, ⟨e.symm.toModuleIso ≪≫ isoM⟩⟩

/-- Two `R`-linearly equivalent left `R`-modules belong to `𝓛_R` simultaneously. -/
theorem IsCountableSurjectiveInjectiveLimit.congr
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    IsCountableSurjectiveInjectiveLimit R M ↔
      IsCountableSurjectiveInjectiveLimit R N :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

/-- Every injective left `R`-module belongs to `𝓛_R` via the constant identity tower. -/
theorem IsCountableSurjectiveInjectiveLimit.of_injective
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Injective R M] :
    IsCountableSurjectiveInjectiveLimit R M := by
  rw [isCountableSurjectiveInjectiveLimit_iff_exists_tower]
  let p : ∀ _ : ℕ, M →ₗ[R] M := fun _ ↦ LinearMap.id
  refine ⟨fun _ ↦ M, inferInstance, inferInstance, fun _ ↦ inferInstance, p,
    fun _ ↦ Function.surjective_id, ⟨?_⟩⟩
  refine LinearEquiv.ofLinearMap
    ((LinearMap.pi fun _ : ℕ ↦ (LinearMap.id : M →ₗ[R] M)).codRestrict
      (towerLimitSubmodule (I := fun _ ↦ M) p) fun _ _ ↦ rfl)
    (towerLimitProj (I := fun _ ↦ M) p 0) ?_ (by ext; rfl)
  ext x n
  change (x : ∀ _ : ℕ, M) 0 = (x : ∀ _ : ℕ, M) n
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (x.2 n).symm

/-- Binary product of injective left `R`-modules is injective. -/
theorem module_injective_prod {A B : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [Module.Injective R A] [Module.Injective R B] :
    Module.Injective R (A × B) where
  out X Y _ _ _ _ f hf g := by
    obtain ⟨h₁, hh₁⟩ := Module.Injective.out f hf ((LinearMap.fst R A B).comp g)
    obtain ⟨h₂, hh₂⟩ := Module.Injective.out f hf ((LinearMap.snd R A B).comp g)
    exact ⟨h₁.prod h₂, fun x ↦ Prod.ext (hh₁ x) (hh₂ x)⟩

/-- The binary product `M × N` of two modules in `𝓛_R` belongs to `𝓛_R`. -/
theorem IsCountableSurjectiveInjectiveLimit.prod
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsCountableSurjectiveInjectiveLimit R M)
    (hN : IsCountableSurjectiveInjectiveLimit R N) :
    IsCountableSurjectiveInjectiveLimit R (M × N) := by
  rw [isCountableSurjectiveInjectiveLimit_iff_exists_tower] at hM hN ⊢
  obtain ⟨I₁, _, _, hInj₁, p₁, hp₁, ⟨e₁⟩⟩ := hM
  obtain ⟨I₂, _, _, hInj₂, p₂, hp₂, ⟨e₂⟩⟩ := hN
  let p : ∀ n, (I₁ (n + 1) × I₂ (n + 1)) →ₗ[R] (I₁ n × I₂ n) :=
    fun n ↦ LinearMap.prodMap (p₁ n) (p₂ n)
  have hInj : ∀ n, Module.Injective R (I₁ n × I₂ n) := fun n ↦
    @module_injective_prod R _ (I₁ n) (I₂ n) _ _ _ _ (hInj₁ n) (hInj₂ n)
  let eProd : (towerLimitSubmodule p₁ × towerLimitSubmodule p₂) ≃ₗ[R]
      towerLimitSubmodule p :=
    { toFun := fun xy ↦ ⟨fun n ↦ ((xy.1 : ∀ k, I₁ k) n, (xy.2 : ∀ k, I₂ k) n),
        fun n ↦ Prod.ext (xy.1.2 n) (xy.2.2 n)⟩
      invFun := fun z ↦
        (⟨fun n ↦ ((z : ∀ k, I₁ k × I₂ k) n).1, fun n ↦ congrArg Prod.fst (z.2 n)⟩,
         ⟨fun n ↦ ((z : ∀ k, I₁ k × I₂ k) n).2, fun n ↦ congrArg Prod.snd (z.2 n)⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact ⟨fun n ↦ I₁ n × I₂ n, inferInstance, inferInstance, hInj, p,
    fun n ↦ (hp₁ n).prodMap (hp₂ n), ⟨(e₁.prodCongr e₂).trans eProd⟩⟩

end CountableSurjectiveInjectiveLimits

section SummandsOfCountableSurjectiveInjectiveLimits

/-- A left `R`-module `C` belongs to the class `𝓒_R` (`Section 1`,
`inverse_limits_note.tex:L79-80`) if it is a direct summand (retract) of a module `L` belonging to
`𝓛_R`. -/
def IsSummandOfCountableSurjectiveInjectiveLimit (R : Type u) [Ring R]
    (C : Type u) [AddCommGroup C] [Module R C] : Prop :=
  ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L),
    IsCountableSurjectiveInjectiveLimit R L ∧
    ∃ (i : C →ₗ[R] L) (r : L →ₗ[R] C), r.comp i = LinearMap.id

/-- Definitional expansion of `IsSummandOfCountableSurjectiveInjectiveLimit`. -/
theorem isSummandOfCountableSurjectiveInjectiveLimit_def (R : Type u) [Ring R]
    (C : Type u) [AddCommGroup C] [Module R C] :
    IsSummandOfCountableSurjectiveInjectiveLimit R C =
      (∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L),
        IsCountableSurjectiveInjectiveLimit R L ∧
        ∃ (i : C →ₗ[R] L) (r : L →ₗ[R] C), r.comp i = LinearMap.id) := by
  rfl

/-- Logical equivalence characterization of `IsSummandOfCountableSurjectiveInjectiveLimit`. -/
@[grind =]
theorem isSummandOfCountableSurjectiveInjectiveLimit_iff (R : Type u) [Ring R]
    (C : Type u) [AddCommGroup C] [Module R C] :
    IsSummandOfCountableSurjectiveInjectiveLimit R C ↔
      ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L),
        IsCountableSurjectiveInjectiveLimit R L ∧
        ∃ (i : C →ₗ[R] L) (r : L →ₗ[R] C), r.comp i = LinearMap.id := by
  rfl

variable {R : Type u} [Ring R]

/-- The class `𝓒_R` is closed under `R`-linear retracts. -/
theorem IsSummandOfCountableSurjectiveInjectiveLimit.of_retract
    {C D : Type u} [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (hD : IsSummandOfCountableSurjectiveInjectiveLimit R D)
    {i : C →ₗ[R] D} {r : D →ₗ[R] C} (hri : r.comp i = LinearMap.id) :
    IsSummandOfCountableSurjectiveInjectiveLimit R C := by
  obtain ⟨L, _, _, hL, i', r', hr'i'⟩ := hD
  refine ⟨L, inferInstance, inferInstance, hL, i'.comp i, r.comp r', ?_⟩
  ext c
  simpa using congrArg r (LinearMap.congr_fun hr'i' (i c)) |>.trans (LinearMap.congr_fun hri c)

/-- `IsSummandOfCountableSurjectiveInjectiveLimit R` is preserved along `R`-linear
equivalences. -/
theorem IsSummandOfCountableSurjectiveInjectiveLimit.of_linearEquiv
    {C C' : Type u} [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
    (hC : IsSummandOfCountableSurjectiveInjectiveLimit R C) (e : C ≃ₗ[R] C') :
    IsSummandOfCountableSurjectiveInjectiveLimit R C' :=
  hC.of_retract (i := e.symm.toLinearMap) (r := e.toLinearMap) (by ext; simp)

/-- Two `R`-linearly equivalent left `R`-modules belong to `𝓒_R` simultaneously. -/
theorem IsSummandOfCountableSurjectiveInjectiveLimit.congr
    {C C' : Type u} [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
    (e : C ≃ₗ[R] C') :
    IsSummandOfCountableSurjectiveInjectiveLimit R C ↔
      IsSummandOfCountableSurjectiveInjectiveLimit R C' :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

/-- Every module in `𝓛_R` belongs to `𝓒_R`. -/
theorem IsCountableSurjectiveInjectiveLimit.isSummandOfCountableSurjectiveInjectiveLimit
    {M : Type u} [AddCommGroup M] [Module R M]
    (hM : IsCountableSurjectiveInjectiveLimit R M) :
    IsSummandOfCountableSurjectiveInjectiveLimit R M :=
  ⟨M, inferInstance, inferInstance, hM, LinearMap.id, LinearMap.id, LinearMap.comp_id _⟩

/-- A left `R`-module `C` belongs to `𝓒_R` if and only if there exists a complementary left
`R`-module `D` such that `D × C` belongs to `𝓛_R`. -/
theorem isSummandOfCountableSurjectiveInjectiveLimit_iff_exists_prod_left
    {C : Type u} [AddCommGroup C] [Module R C] :
    IsSummandOfCountableSurjectiveInjectiveLimit R C ↔
      ∃ (D : Type u) (_ : AddCommGroup D) (_ : Module R D),
        IsCountableSurjectiveInjectiveLimit R (D × C) := by
  constructor
  · rintro ⟨L, _, _, hL, i, r, hri⟩
    refine ⟨LinearMap.ker r, inferInstance, inferInstance, hL.of_linearEquiv ?_⟩
    have hmem : ∀ x : L, x - i (r x) ∈ LinearMap.ker r := fun x ↦ by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hri, LinearMap.id_apply, sub_self]
    refine LinearEquiv.ofLinearMap
      (((LinearMap.id - i.comp r).codRestrict (LinearMap.ker r) hmem).prod r)
      ((LinearMap.ker r).subtype.coprod i) ?_ (by ext x; simp [sub_add_cancel])
    refine LinearMap.ext fun p ↦ ?_
    have hk : r p.1.1 = 0 := p.1.2
    have hc : r (i p.2) = p.2 := LinearMap.congr_fun hri p.2
    exact Prod.ext (Subtype.ext (by simp [hk, hc])) (by simp [hk, hc])
  · rintro ⟨D, _, _, hDC⟩
    exact ⟨D × C, inferInstance, inferInstance, hDC,
      LinearMap.inr R D C, LinearMap.snd R D C, by ext; simp⟩

/-- A left `R`-module `C` belongs to `𝓒_R` if and only if `C` is `R`-linearly isomorphic to a
complemented submodule `P` (`IsCompl P Q`) inside some module `L` belonging to `𝓛_R`. -/
theorem isSummandOfCountableSurjectiveInjectiveLimit_iff_exists_isCompl
    {C : Type u} [AddCommGroup C] [Module R C] :
    IsSummandOfCountableSurjectiveInjectiveLimit R C ↔
      ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L),
        IsCountableSurjectiveInjectiveLimit R L ∧
        ∃ (P Q : Submodule R L), IsCompl P Q ∧ Nonempty (C ≃ₗ[R] P) := by
  rw [isSummandOfCountableSurjectiveInjectiveLimit_iff_exists_prod_left]
  constructor
  · rintro ⟨D, _, _, hDC⟩
    exact ⟨D × C, inferInstance, inferInstance, hDC,
      LinearMap.range (LinearMap.inr R D C), LinearMap.range (LinearMap.inl R D C),
      LinearMap.isCompl_range_inl_inr.symm,
      ⟨LinearEquiv.ofInjective (LinearMap.inr R D C) LinearMap.inr_injective⟩⟩
  · rintro ⟨L, _, _, hL, P, Q, hPQ, ⟨eCP⟩⟩
    exact ⟨Q, inferInstance, inferInstance,
      hL.of_linearEquiv ((Q.prodEquivOfIsCompl P hPQ.symm).symm.trans
        (LinearEquiv.prodCongr (.refl R Q) eCP.symm))⟩

end SummandsOfCountableSurjectiveInjectiveLimits

/-! ### 3. Coinduced modules `Hom_ℤ(R, A)` and canonical injective copresentations -/

section CoinducedAndCopresentation

/-- **Lemma 2.1** (`inverse_limits_note.tex:L113-115`, categorical form): for any associative ring
`R` and divisible abelian group `A`, the coinduced left `R`-module
`(ModuleCat.coextendScalars (Int.castRingHom R)).obj (ModuleCat.of ℤ A)` (`Hom_ℤ(R, A)`) is an
injective object in `ModuleCat.{u} R`. -/
theorem injective_coextendScalars_int_of_divisible
    {R A : Type u} [Ring R] [AddCommGroup A] [DivisibleBy A ℤ] :
    CategoryTheory.Injective
      ((ModuleCat.coextendScalars.{0, u, u} (Int.castRingHom R)).obj (ModuleCat.of ℤ A)) :=
  (ModuleCat.restrictCoextendScalarsAdj.{u, 0, u} (Int.castRingHom R)).map_injective
    (ModuleCat.of ℤ A)
    (Module.injective_object_of_injective_module ℤ A
      (inj := (Module.Baer.of_divisible A).injective))

/-- **Lemma 2.1** (`inverse_limits_note.tex:L113-115`, module-theoretic form): if `A` is a
divisible abelian group, then the coinduced left `R`-module `C(A) = Hom_ℤ(R, A)`
(`(ModuleCat.coextendScalars (Int.castRingHom R)).obj (ModuleCat.of ℤ A)`) satisfies
`Module.Injective R`. -/
theorem module_injective_coextendScalars_int_of_divisible
    {R A : Type u} [Ring R] [AddCommGroup A] [DivisibleBy A ℤ] :
    Module.Injective R
      ((ModuleCat.coextendScalars.{0, u, u} (Int.castRingHom R)).obj (ModuleCat.of ℤ A)) :=
  Module.injective_module_of_injective_object R _
    (inj := injective_coextendScalars_int_of_divisible)

/-- Every `ℤ`-injective abelian group `D` is `ℤ`-divisible. -/
@[instance_reducible]
noncomputable def divisibleByIntOfInjective (D : Type u) [AddCommGroup D]
    [Module.Injective ℤ D] : DivisibleBy D ℤ :=
  divisibleByOfSMulRightSurj D ℤ fun {n} hn x ↦ by
    obtain ⟨h, hh⟩ := Module.Injective.extension_property ℤ D ℤ ℤ
      (LinearMap.mulLeft ℤ n) (mul_right_injective₀ hn) (LinearMap.toSpanSingleton ℤ D x)
    exact ⟨h 1, by
      simpa [zsmul_eq_mul] using
        (h.map_smul n (1 : ℤ)).symm.trans (LinearMap.congr_fun hh 1)⟩

/-- Every abelian group `G : Type u` embeds via an injective additive homomorphism `G →+ D` into a
`ℤ`-divisible abelian group `D : Type u`. -/
theorem exists_injective_addMonoidHom_divisible (G : Type u) [AddCommGroup G] :
    ∃ (D : Type u) (_ : AddCommGroup D) (_ : DivisibleBy D ℤ) (j : G →+ D),
      Function.Injective j := by
  let p : InjectivePresentation (AddCommGrpCat.of G) :=
    (EnoughInjectives.presentation (AddCommGrpCat.of G)).some
  let D : Type u := p.J
  have hInjObj : CategoryTheory.Injective (ModuleCat.of ℤ D) :=
    (AddCommGrpCat.injective_as_module_iff D).mpr p.injective
  have hInjMod : Module.Injective ℤ D := Module.injective_module_of_injective_object ℤ D
  exact ⟨D, inferInstance, divisibleByIntOfInjective D, p.f.hom,
    (AddCommGrpCat.mono_iff_injective p.f).mp p.mono⟩

/-- Canonical injective copresentation (`\label{eq:copresentation}`,
`inverse_limits_note.tex:L122-127`) of a left `R`-module `M`: there exist an injective left
`R`-module `E`, a `ℤ`-divisible abelian group `D`, an injective `R`-linear map `ι : M →ₗ[R] E`, an
injective additive homomorphism `j : (E ⧸ LinearMap.range ι) →+ D`, and the `R`-linear map
`f : E →ₗ[R] Hom_ℤ(R, D)` given by `f e r = j (Submodule.Quotient.mk (r • e))`, whose kernel is
`LinearMap.range ι` (so `M ≃ₗ[R] LinearMap.ker f`). -/
theorem exists_injective_copresentation (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module R E) (_ : Module.Injective R E)
      (D : Type u) (_ : AddCommGroup D) (_ : DivisibleBy D ℤ)
      (ι : M →ₗ[R] E) (j : (E ⧸ LinearMap.range ι) →+ D)
      (f : E →ₗ[R] (ModuleCat.coextendScalars.{0, u, u} (Int.castRingHom R)).obj
        (ModuleCat.of ℤ D)),
      Function.Injective ι ∧
      Function.Injective j ∧
      (∀ (e : E) (r : R), f e r = j (Submodule.Quotient.mk (r • e))) ∧
      LinearMap.ker f = LinearMap.range ι ∧
      Nonempty (M ≃ₗ[R] LinearMap.ker f) := by
  let pE : InjectivePresentation (ModuleCat.of R M) :=
    (EnoughInjectives.presentation (ModuleCat.of R M)).some
  let E : Type u := pE.J
  have hInjE : Module.Injective R E :=
    @Module.injective_module_of_injective_object R E _ _ _ pE.injective
  let ι : M →ₗ[R] E := pE.f.hom
  have hι : Function.Injective ι := (ModuleCat.mono_iff_injective pE.f).mp pE.mono
  obtain ⟨D, instAG, instDiv, j, hj⟩ :=
    exists_injective_addMonoidHom_divisible (E ⧸ LinearMap.range ι)
  let qHom : E →+ D := j.comp (LinearMap.range ι).mkQ.toAddMonoidHom
  let gZ : (ModuleCat.restrictScalars.{u, 0, u} (Int.castRingHom R)).obj (ModuleCat.of R E) ⟶
      ModuleCat.of ℤ D :=
    ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u, 0, u} (Int.castRingHom R)).obj
      (ModuleCat.of R E))
      { toFun := fun e : E ↦ qHom e
        map_add' := fun (x : E) (y : E) ↦ qHom.map_add x y
        map_smul' := fun z (e : E) ↦ by
          change qHom ((z : R) • e) = z • qHom e
          rw [Int.cast_smul_eq_zsmul, qHom.map_zsmul] }
  let f : E →ₗ[R] (ModuleCat.coextendScalars.{0, u, u} (Int.castRingHom R)).obj
      (ModuleCat.of ℤ D) :=
    (((ModuleCat.restrictCoextendScalarsAdj.{u, 0, u} (Int.castRingHom R)).homEquiv
      (ModuleCat.of R E) (ModuleCat.of ℤ D)) gZ).hom
  have hf_apply : ∀ (e : E) (r : R), f e r = j (Submodule.Quotient.mk (r • e)) := fun _ _ ↦ rfl
  have hf_ker : LinearMap.ker f = LinearMap.range ι := by
    ext e; rw [LinearMap.mem_ker]; refine ⟨fun hfe ↦ ?_, fun he ↦ ?_⟩
    · have h1 : f e (1 : R) = 0 := by rw [hfe]; rfl
      rw [hf_apply, one_smul] at h1
      exact (Submodule.Quotient.mk_eq_zero _).mp (hj (h1.trans j.map_zero.symm))
    · apply ModuleCat.CoextendScalars.ext; ext (r : R)
      have hr0 : Submodule.Quotient.mk (p := LinearMap.range ι) (r • e) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem _ r he)
      exact (hf_apply e r).trans (by rw [hr0, map_zero]; rfl)
  exact ⟨E, inferInstance, inferInstance, hInjE, D, instAG, instDiv, ι, j, f, hι, hj, hf_apply,
    hf_ker, ⟨(LinearEquiv.ofInjective ι hι).trans (LinearEquiv.ofEq _ _ hf_ker.symm)⟩⟩

end CoinducedAndCopresentation

/-! ### 4. Product–difference short exact sequence for surjective countable towers -/

section TowerDifferenceExact

variable {R : Type u} [Ring R]

/-- For any tower `F : ℕᵒᵖ ⥤ ModuleCat.{u} R` whose step transitions are epimorphisms
(`inverse_limits_note.tex:L252-258`), the product–difference endomorphism `F.towerDifference` on
`∏ᶜ n, F.obj (op n)` is an epimorphism. -/
theorem epi_towerDifference_of_epi (F : ℕᵒᵖ ⥤ ModuleCat.{u} R)
    (hF : ∀ n : ℕ, Epi (F.map (homOfLE (Nat.le_succ n)).op)) :
    Epi F.towerDifference := by
  let Z : ℕ → ModuleCat.{u} R := fun n ↦ F.obj (op n)
  let e : ∏ᶜ Z ≅ ModuleCat.of R (∀ n : ℕ, Z n) := ModuleCat.piIsoPi Z
  have hs : ∀ n : ℕ, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op) :=
    fun n ↦ (ModuleCat.epi_iff_surjective _).mp (hF n)
  have hepi_conj : Epi (e.inv ≫ F.towerDifference ≫ e.hom) := by
    rw [ModuleCat.epi_iff_surjective]; intro x
    let y : ∀ n : ℕ, Z n := Nat.rec 0 (fun n yn ↦ (hs n (yn - x n)).choose)
    refine ⟨y, funext fun n ↦ ?_⟩
    have hproj : ((e.inv ≫ F.towerDifference ≫ e.hom) ≫
        ModuleCat.ofHom (LinearMap.proj n : (∀ k : ℕ, Z k) →ₗ[R] Z n)) =
          ModuleCat.ofHom (LinearMap.proj n) -
            ModuleCat.ofHom (LinearMap.proj (n + 1)) ≫ F.map (homOfLE (Nat.le_succ n)).op := by
      rw [Category.assoc, Category.assoc, ModuleCat.piIsoPi_hom_ker_subtype,
        F.towerDifference_π, Preadditive.comp_sub, ModuleCat.piIsoPi_inv_kernel_ι,
        ← Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι]
    have hy : ((e.inv ≫ F.towerDifference ≫ e.hom) y : ∀ k : ℕ, Z k) n =
        y n - F.map (homOfLE (Nat.le_succ n)).op (y (n + 1)) := congr(($hproj).hom y)
    rw [hy, (hs n (y n - x n)).choose_spec, sub_sub_cancel]
  rw [show F.towerDifference = e.hom ≫ (e.inv ≫ F.towerDifference ≫ e.hom) ≫ e.inv by simp]
  exact epi_comp e.hom _

/-- For any tower `F : ℕᵒᵖ ⥤ ModuleCat.{u} R` whose step transitions are epimorphisms
(`inverse_limits_note.tex:L252-259`), the product–difference sequence
`0 ⟶ limit F ⟶ ∏ᶜ n, F.obj (op n) ⟶ ∏ᶜ n, F.obj (op n) ⟶ 0` is short exact in
`ModuleCat.{u} R`. -/
theorem shortExact_towerDifference_of_epi (F : ℕᵒᵖ ⥤ ModuleCat.{u} R)
    (hF : ∀ n : ℕ, Epi (F.map (homOfLE (Nat.le_succ n)).op)) :
    (ShortComplex.mk (Pi.lift fun n : ℕ ↦ limit.π F (op n)) F.towerDifference
      (F.lift_π_app_towerDifference (limit.cone F))).ShortExact :=
  let hk := F.isLimitKernelForkOfIsLimit (limit.isLimit F)
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hk)
    (mono_of_isLimit_fork hk) (epi_towerDifference_of_epi F hF)

end TowerDifferenceExact

end Papers.arxiv_2609_36089
