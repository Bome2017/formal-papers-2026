module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22297.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# The Alderson--Bruen--Silverman (ABS) Model Characterization

This module formalizes the second half of Section 2 ("The ABS model") and Theorem 1.1 of Alderson
(`arXiv:2607.22297v1`), under standard Lean axioms:

1. Definition of an ABS model (`AdmitsABSModel`, `defn:ABSmodel` and `defn:admitsABS`) for a code
   $C$ of length $n$ over an alphabet of size $q^m$ with $|C| = q^{km}$.
2. Forced dimension bounds $km - m \le \dim_F V_j \le km - 1$ (`admitsABSModel_finrank_bounds`,
   `rem:dimforced`) and the equality criterion for coordinate surjectivity.
3. The ABS characterization theorem (`admitsABSModel_iff_equiv_nondegenerate`,
   `admitsABSModel_faithful_iff_equiv_faithful`, `thm:ABS_intro` and `thm:ABS`): a code admits an
   ABS model if and only if it is equivalent to a nondegenerate additive $(n, k, d)_{q^m/q}$-code,
   and all model flats have projective dimension $km - m - 1$ if and only if the code is equivalent
   to a faithful additive $(n, k, d)_{q^m/q}$-code.
4. Choice-of-map invariance (`additiveCode_coordMaps_ker_eq_equiv`): two families of coordinate maps
   with the same kernels differ by coordinatewise $F$-linear alphabet automorphisms, so the
   resulting additive codes are equivalent (`rem:choice_rho` / unnumbered remark after `thm:ABS`).

## Main declarations

* `IsABSModel`, `isABSModel_def`, `isABSModel_iff`
* `AdmitsABSModel`, `admitsABSModel_def`, `admitsABSModel_iff`, `AdmitsABSModel.ncard_eq`
* `IsABSModel.finrank_bounds`, `admitsABSModel_finrank_bounds`
* `admitsABSModel_iff_equiv_nondegenerate`, `admitsABSModel_faithful_iff_equiv_faithful`
* `additiveCode_coordMaps_ker_eq_equiv`, `exists_isABSModel_admitsABSModel_witness`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Theorem `\label{thm:ABS_intro}`, Definitions `\label{defn:ABSmodel}` and `\label{defn:admitsABS}`,
  Remark `\label{rem:dimforced}`, Theorem `\label{thm:ABS}`, and the remark following `thm:ABS`:
  `IsABSModel`, `AdmitsABSModel`, `IsABSModel.finrank_bounds`, `admitsABSModel_finrank_bounds`,
  `admitsABSModel_iff_equiv_nondegenerate`, `admitsABSModel_faithful_iff_equiv_faithful`,
  `additiveCode_coordMaps_ker_eq_equiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization

section ABSCharacterization

/-- An explicit ABS model `(φ, Λ)` for a code `C : Set (Fin n → α)` over a finite field `F` with
parameters `(k, m)` consists of `Nat.card α = Nat.card F ^ m`, a bijection
`φ : (Fin (k * m) → F) ≃ C`, and proper projective flats
`Λ : Fin n → Projectivization.Subspace F (Fin (k * m) → F)` such that distinct codewords agree at
coordinate `j` if and only if their difference direction lies in `Λ j`
(`defn:ABSmodel`, `defn:admitsABS`). -/
def IsABSModel (F : Type*) [Field F] (n k m : ℕ) {α : Type*}
    (C : Set (Fin n → α)) (φ : (Fin (k * m) → F) ≃ C)
    (Λ : Fin n → Projectivization.Subspace F (Fin (k * m) → F)) : Prop :=
  Finite F ∧ Finite α ∧ Nat.card α = Nat.card F ^ m ∧
    (∀ j : Fin n, Λ j ≠ ⊤) ∧
    ∀ (lam μ : Fin (k * m) → F) (h : lam ≠ μ) (j : Fin n),
      (φ lam : Fin n → α) j = (φ μ : Fin n → α) j ↔
        Projectivization.mk F (lam - μ) (sub_ne_zero.mpr h) ∈ Λ j

/-- Definitional unfolding of `IsABSModel`. -/
theorem isABSModel_def (F : Type*) [Field F] (n k m : ℕ) {α : Type*}
    (C : Set (Fin n → α)) (φ : (Fin (k * m) → F) ≃ C)
    (Λ : Fin n → Projectivization.Subspace F (Fin (k * m) → F)) :
    IsABSModel F n k m C φ Λ =
      (Finite F ∧ Finite α ∧ Nat.card α = Nat.card F ^ m ∧
        (∀ j : Fin n, Λ j ≠ ⊤) ∧
        ∀ (lam μ : Fin (k * m) → F) (h : lam ≠ μ) (j : Fin n),
          (φ lam : Fin n → α) j = (φ μ : Fin n → α) j ↔
            Projectivization.mk F (lam - μ) (sub_ne_zero.mpr h) ∈ Λ j) := by rfl

/-- Characterization of `IsABSModel`. -/
@[simp, grind =]
theorem isABSModel_iff {F : Type*} [Field F] {n k m : ℕ} {α : Type*}
    {C : Set (Fin n → α)} {φ : (Fin (k * m) → F) ≃ C}
    {Λ : Fin n → Projectivization.Subspace F (Fin (k * m) → F)} :
    IsABSModel F n k m C φ Λ ↔
      Finite F ∧ Finite α ∧ Nat.card α = Nat.card F ^ m ∧
        (∀ j : Fin n, Λ j ≠ ⊤) ∧
        ∀ (lam μ : Fin (k * m) → F) (h : lam ≠ μ) (j : Fin n),
          (φ lam : Fin n → α) j = (φ μ : Fin n → α) j ↔
            Projectivization.mk F (lam - μ) (sub_ne_zero.mpr h) ∈ Λ j := by rfl

/-- A code `C : Set (Fin n → α)` over a finite alphabet `α` of size `|F|^m` admits an ABS model
over a finite field `F` with parameters `(k, m)` if there exist a bijection
`φ : (Fin (k * m) → F) ≃ C` and proper projective flats
`Λ : Fin n → Projectivization.Subspace F (Fin (k * m) → F)` forming an ABS model (`defn:admitsABS`).
-/
def AdmitsABSModel (F : Type*) [Field F] (n k m : ℕ) {α : Type*}
    (C : Set (Fin n → α)) : Prop :=
  Finite F ∧ Finite α ∧ Nat.card α = Nat.card F ^ m ∧
    ∃ (φ : (Fin (k * m) → F) ≃ C)
      (Λ : Fin n → Projectivization.Subspace F (Fin (k * m) → F)),
      (∀ j : Fin n, Λ j ≠ ⊤) ∧
      ∀ (lam μ : Fin (k * m) → F) (h : lam ≠ μ) (j : Fin n),
        (φ lam : Fin n → α) j = (φ μ : Fin n → α) j ↔
          Projectivization.mk F (lam - μ) (sub_ne_zero.mpr h) ∈ Λ j

/-- Definitional unfolding of `AdmitsABSModel`. -/
theorem admitsABSModel_def (F : Type*) [Field F] (n k m : ℕ) {α : Type*}
    (C : Set (Fin n → α)) :
    AdmitsABSModel F n k m C =
      (Finite F ∧ Finite α ∧ Nat.card α = Nat.card F ^ m ∧
        ∃ (φ : (Fin (k * m) → F) ≃ C)
          (Λ : Fin n → Projectivization.Subspace F (Fin (k * m) → F)),
          (∀ j : Fin n, Λ j ≠ ⊤) ∧
          ∀ (lam μ : Fin (k * m) → F) (h : lam ≠ μ) (j : Fin n),
            (φ lam : Fin n → α) j = (φ μ : Fin n → α) j ↔
              Projectivization.mk F (lam - μ) (sub_ne_zero.mpr h) ∈ Λ j) := by rfl

/-- Characterization of `AdmitsABSModel`. -/
@[simp, grind =]
theorem admitsABSModel_iff {F : Type*} [Field F] {n k m : ℕ} {α : Type*}
    {C : Set (Fin n → α)} :
    AdmitsABSModel F n k m C ↔
      Finite F ∧ Finite α ∧ Nat.card α = Nat.card F ^ m ∧
        ∃ (φ : (Fin (k * m) → F) ≃ C)
          (Λ : Fin n → Projectivization.Subspace F (Fin (k * m) → F)),
          (∀ j : Fin n, Λ j ≠ ⊤) ∧
          ∀ (lam μ : Fin (k * m) → F) (h : lam ≠ μ) (j : Fin n),
            (φ lam : Fin n → α) j = (φ μ : Fin n → α) j ↔
              Projectivization.mk F (lam - μ) (sub_ne_zero.mpr h) ∈ Λ j := by rfl

/-- Equivalence between `AdmitsABSModel` and the existence of an explicit `IsABSModel`. -/
theorem admitsABSModel_iff_exists_isABSModel {F : Type*} [Field F] {n k m : ℕ}
    {α : Type*} {C : Set (Fin n → α)} :
    AdmitsABSModel F n k m C ↔
      ∃ (φ : (Fin (k * m) → F) ≃ C)
        (Λ : Fin n → Projectivization.Subspace F (Fin (k * m) → F)),
        IsABSModel F n k m C φ Λ := by
  rw [admitsABSModel_iff]
  exact ⟨fun ⟨hf, ha, hc, φ, Λ, hp, hag⟩ ↦ ⟨φ, Λ, hf, ha, hc, hp, hag⟩,
    fun ⟨φ, Λ, hf, ha, hc, hp, hag⟩ ↦ ⟨hf, ha, hc, φ, Λ, hp, hag⟩⟩

/-- Every code admitting an ABS model over `F` with parameters `(k, m)` has cardinality
`Nat.card F ^ (k * m)`. -/
theorem AdmitsABSModel.ncard_eq {F : Type*} [Field F] {n k m : ℕ}
    {α : Type*} {C : Set (Fin n → α)} (hC : AdmitsABSModel F n k m C) :
    C.ncard = Nat.card F ^ (k * m) := by
  rcases hC with ⟨_, _, _, φ, _, _, _⟩
  rw [← Nat.card_coe_set_eq C, ← Nat.card_congr φ, Nat.card_fun, Nat.card_fin]

/-- Dimension bounds in an explicit ABS model (`rem:dimforced`): for an alphabet `α` of size
`q^m`, each flat `Λ j` satisfies `k * m - m ≤ dim_F(Λ j) ≤ k * m - 1`, with equality
`dim_F(Λ j) = k * m - m` if and only if every symbol of `α` occurs in coordinate `j` of `C`. -/
theorem IsABSModel.finrank_bounds {F : Type*} [Field F] {n k m : ℕ}
    {α : Type*} {C : Set (Fin n → α)}
    {φ : (Fin (k * m) → F) ≃ C}
    {Λ : Fin n → Projectivization.Subspace F (Fin (k * m) → F)}
    (hmod : IsABSModel F n k m C φ Λ) (j : Fin n) :
    k * m - m ≤ Module.finrank F (Λ j).submodule ∧
      Module.finrank F (Λ j).submodule ≤ k * m - 1 ∧
      (Module.finrank F (Λ j).submodule = k * m - m ↔
        Function.Surjective fun lam : Fin (k * m) → F ↦ (φ lam : Fin n → α) j) := by
  rcases hmod with ⟨hFinF, hFinα, hcard', hprop, hagree⟩
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype α := Fintype.ofFinite α
  have hcard : Fintype.card α = Fintype.card F ^ m := by
    simpa [Nat.card_eq_fintype_card] using hcard'
  let V := (Λ j).submodule
  have hV_ne_top : V ≠ ⊤ := fun h ↦ hprop j (Projectivization.Subspace.submodule.injective (by
    dsimp only [V] at h; rw [h, Projectivization.Subspace.submodule.map_top]))
  have hquot_pos : 1 ≤ Module.finrank F ((Fin (k * m) → F) ⧸ V) := by
    have _ : Nontrivial ((Fin (k * m) → F) ⧸ V) :=
      Submodule.Quotient.nontrivial_iff.mpr hV_ne_top
    exact Module.finrank_pos
  have hsum : Module.finrank F ((Fin (k * m) → F) ⧸ V) +
      Module.finrank F (Λ j).submodule = k * m := by
    simpa [V, Module.finrank_pi] using Submodule.finrank_quotient_add_finrank V
  let fquot : ((Fin (k * m) → F) ⧸ V) → α :=
    Quotient.lift (fun lam ↦ (φ lam : Fin n → α) j) fun lam μ hrel ↦ by
      have hsub : lam - μ ∈ V := (Submodule.Quotient.eq V).mp (Quotient.sound hrel)
      by_cases hlm : lam = μ
      · subst hlm; rfl
      · exact (hagree lam μ hlm j).mpr
          ((Projectivization.Subspace.mem_submodule_iff _ (sub_ne_zero.mpr hlm)).mp hsub)
  have hfquot_inj : Function.Injective fquot := by
    intro x y hxy
    induction x using Submodule.Quotient.induction_on with | _ lam =>
    induction y using Submodule.Quotient.induction_on with | _ μ =>
    rw [Submodule.Quotient.eq]
    by_cases hlm : lam = μ
    · subst hlm; simp
    · exact (Projectivization.Subspace.mem_submodule_iff _ (sub_ne_zero.mpr hlm)).mpr
        ((hagree lam μ hlm j).mp hxy)
  have hcardQ : Fintype.card ((Fin (k * m) → F) ⧸ V) =
      Fintype.card F ^ Module.finrank F ((Fin (k * m) → F) ⧸ V) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F)]
  have hcard_le : Fintype.card ((Fin (k * m) → F) ⧸ V) ≤ Fintype.card α :=
    Fintype.card_le_of_injective fquot hfquot_inj
  rw [hcardQ, hcard, Nat.pow_le_pow_iff_right Fintype.one_lt_card] at hcard_le
  refine ⟨by omega, by omega, ?_⟩
  have hsurj_iff : Function.Surjective (fun lam : Fin (k * m) → F ↦ (φ lam : Fin n → α) j) ↔
      Function.Surjective fquot := by
    refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · obtain ⟨lam, rfl⟩ := h y
      exact ⟨Submodule.Quotient.mk lam, rfl⟩
    · obtain ⟨q, rfl⟩ := h y
      induction q using Submodule.Quotient.induction_on with | _ lam =>
      exact ⟨lam, rfl⟩
  have hbij_iff : Function.Surjective fquot ↔ Function.Bijective fquot :=
    ⟨fun h ↦ ⟨hfquot_inj, h⟩, fun h ↦ h.2⟩
  rw [hsurj_iff, hbij_iff, Fintype.bijective_iff_injective_and_card]
  simp only [hfquot_inj, true_and, hcardQ, hcard, Nat.pow_right_inj Fintype.one_lt_card]
  have hkm_pos : 1 ≤ k * m := by omega
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hkm_pos
  have hm_ge : m ≤ k * m := Nat.le_mul_of_pos_left m hk_pos
  omega

/-- Dimension bounds for `AdmitsABSModel` (`rem:dimforced`): if `C` admits an ABS model over `F`
with parameters `(k, m)`, then it has an explicit ABS model `(φ, Λ)` whose flats satisfy
`k * m - m ≤ dim_F(Λ j) ≤ k * m - 1`, with equality if and only if coordinate `j` is surjective.
-/
theorem admitsABSModel_finrank_bounds {F : Type*} [Field F] {n k m : ℕ}
    {α : Type*} {C : Set (Fin n → α)} (hC : AdmitsABSModel F n k m C) :
    ∃ (φ : (Fin (k * m) → F) ≃ C)
      (Λ : Fin n → Projectivization.Subspace F (Fin (k * m) → F)),
      IsABSModel F n k m C φ Λ ∧
      ∀ j : Fin n,
        k * m - m ≤ Module.finrank F (Λ j).submodule ∧
          Module.finrank F (Λ j).submodule ≤ k * m - 1 ∧
          (Module.finrank F (Λ j).submodule = k * m - m ↔
            Function.Surjective fun lam : Fin (k * m) → F ↦ (φ lam : Fin n → α) j) := by
  obtain ⟨φ, Λ, hmod⟩ := admitsABSModel_iff_exists_isABSModel.mp hC
  exact ⟨φ, Λ, hmod, fun j ↦ hmod.finrank_bounds j⟩

private noncomputable def extendInjectionOfCardEq {β γ : Type*} [Fintype β] [Fintype γ]
    (hcard : Fintype.card β = Fintype.card γ)
    {s : Set β} (f : s → γ) (hf : Function.Injective f) :
    β ≃ γ := by
  classical
  have hscard : Fintype.card s = Fintype.card (Set.range f) :=
    Fintype.card_of_bijective (f := fun x : s ↦ (⟨f x, ⟨x, rfl⟩⟩ : Set.range f))
      ⟨fun x y h ↦ hf (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  have hcompl : Fintype.card (sᶜ : Set β) = Fintype.card ((Set.range f)ᶜ : Set γ) := by
    have h1 := Fintype.card_compl_set s
    have h2 := Fintype.card_compl_set (Set.range f)
    omega
  let eCompl : (sᶜ : Set β) ≃ ((Set.range f)ᶜ : Set γ) := Fintype.equivOfCardEq hcompl
  exact
    { toFun := fun x ↦ if hx : x ∈ s then f ⟨x, hx⟩ else (eCompl ⟨x, hx⟩).1
      invFun := fun y ↦
        if hy : y ∈ Set.range f then (Classical.choose (Set.mem_range.mp hy)).1
        else (eCompl.symm ⟨y, hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ s
        · have hy : f ⟨x, hx⟩ ∈ Set.range f := ⟨⟨x, hx⟩, rfl⟩
          simp only [hx, ↓reduceDIte, hy]
          exact congrArg Subtype.val (hf (Classical.choose_spec (Set.mem_range.mp hy)))
        · have hy : (eCompl ⟨x, hx⟩).1 ∉ Set.range f := (eCompl ⟨x, hx⟩).2
          simp [hx, hy]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ Set.range f
        · have hex : ∃ x : s, f x = y := Set.mem_range.mp hy
          have hx : (Classical.choose hex).1 ∈ s := (Classical.choose hex).2
          simp only [hy, ↓reduceDIte, hx]
          change f ⟨(Classical.choose (Set.mem_range.mp hy)).1, hx⟩ = y
          simpa using Classical.choose_spec hex
        · have hx : (eCompl.symm ⟨y, hy⟩).1 ∉ s := (eCompl.symm ⟨y, hy⟩).2
          simp [hy, hx] }

private theorem extendInjectionOfCardEq_apply_mem {β γ : Type*} [Fintype β] [Fintype γ]
    (hcard : Fintype.card β = Fintype.card γ)
    {s : Set β} (f : s → γ) (hf : Function.Injective f) {x : β} (hx : x ∈ s) :
    extendInjectionOfCardEq hcard f hf x = f ⟨x, hx⟩ := by
  simp [extendInjectionOfCardEq, hx]

/-- Characterization of nondegenerate additive codes via ABS models (`thm:ABS_intro` and
`thm:ABS` Part 1): an $(n, k, d)_{q^m}$-code `C` admits an ABS model over `F` if and only if `C`
is equivalent to a nondegenerate additive $(n, k, d)_{q^m/q}$-code over `E / F`. -/
theorem admitsABSModel_iff_equiv_nondegenerate {F E : Type*} [Field F]
    [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    {n k d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} (hC : IsGeneralCode (Fintype.card E) n k d C) :
    AdmitsABSModel F n k (Module.finrank F E) C ↔
      ∃ C' : Submodule F (Fin n → E),
        IsAdditiveCode F E n k d C' ∧ IsNondegenerateCode C' ∧
          AreCodesEquivalent C (C' : Set (Fin n → E)) := by
  have hFinF : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  set m := Module.finrank F E
  obtain ⟨_, _, hk, _⟩ := hC.bounds
  have hC' := isGeneralCode_iff.mp hC
  have hcardE_pow : Fintype.card E = Fintype.card F ^ m := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F) (V := E)]
  constructor
  · rintro ⟨hFinF', hFinα, hcardα, φ, Λ, hprop, hagree⟩
    have hmod : IsABSModel F n k m C φ Λ := ⟨hFinF', hFinα, hcardα, hprop, hagree⟩
    let V : Fin n → Submodule F (Fin (k * m) → F) := fun j ↦ (Λ j).submodule
    have hbounds : ∀ j, Module.finrank F ((Fin (k * m) → F) ⧸ V j) ≤ m := by
      intro j
      have hb := hmod.finrank_bounds j
      have hsum : Module.finrank F ((Fin (k * m) → F) ⧸ V j) +
          Module.finrank F (Λ j).submodule = k * m := by
        simpa [V, Module.finrank_pi] using Submodule.finrank_quotient_add_finrank (V j)
      omega
    let bE := Module.finBasis F E
    let ρ : Fin n → (Fin (k * m) → F) →ₗ[F] E := fun j ↦
      let bQ := Module.finBasis F ((Fin (k * m) → F) ⧸ V j)
      let ιQ : ((Fin (k * m) → F) ⧸ V j) →ₗ[F] E :=
        bQ.constr F fun i ↦ bE ⟨i.1, Nat.lt_of_lt_of_le i.2 (hbounds j)⟩
      ιQ.comp (V j).mkQ
    have hkerρ : ∀ j, LinearMap.ker (ρ j) = (Λ j).submodule := by
      intro j
      ext v
      simp only [ρ, LinearMap.mem_ker, LinearMap.comp_apply]
      let bQ := Module.finBasis F ((Fin (k * m) → F) ⧸ V j)
      let ιQ : ((Fin (k * m) → F) ⧸ V j) →ₗ[F] E :=
        bQ.constr F fun i ↦ bE ⟨i.1, Nat.lt_of_lt_of_le i.2 (hbounds j)⟩
      have hιQ_inj : Function.Injective ιQ := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        rw [LinearMap.mem_ker] at hq
        have hrepr := (bQ.sum_equivFun q).symm
        rw [hrepr, map_sum] at hq
        simp only [ιQ, map_smul, Module.Basis.constr_basis] at hq
        have hli := Fintype.linearIndependent_iff.mp
          (bE.linearIndependent.comp (fun i : Fin (Module.finrank F ((Fin (k * m) → F) ⧸ V j)) ↦
            ⟨i.1, Nat.lt_of_lt_of_le i.2 (hbounds j)⟩) fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
        rw [hrepr]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hli _ hq i, zero_smul]
      rw [← map_zero ιQ, hιQ_inj.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let enc : (Fin (k * m) → F) →ₗ[F] (Fin n → E) := LinearMap.pi ρ
    have henc_agree : ∀ (lam μ : Fin (k * m) → F) (j : Fin n),
        enc lam j = enc μ j ↔ (φ lam : Fin n → α) j = (φ μ : Fin n → α) j := by
      intro lam μ j
      by_cases hlm : lam = μ
      · subst hlm; simp
      · rw [hagree lam μ hlm j,
          ← Projectivization.Subspace.mem_submodule_iff _ (sub_ne_zero.mpr hlm), ← hkerρ j,
          LinearMap.mem_ker, map_sub, sub_eq_zero]
        rfl
    have henc_inj : Function.Injective enc := by
      intro lam μ hlm
      apply φ.injective
      ext j
      exact (henc_agree lam μ j).mp (congrFun hlm j)
    let C' : Submodule F (Fin n → E) := LinearMap.range enc
    let ε' : (Fin (k * m) → F) ≃ₗ[F] C' := LinearEquiv.ofInjective enc henc_inj
    have hdimC' : Module.finrank F C' = k * m := by
      rw [← ε'.finrank_eq, Module.finrank_pi]
      simp
    have hnondeg : IsNondegenerateCode C' := by
      rw [isNondegenerateCode_iff_nullFlat_ne_top ε']
      intro j
      have hnull_eq : nullFlat ε' j = Λ j := by
        apply Projectivization.Subspace.submodule.injective
        rw [submodule_nullFlat, ← hkerρ j]
        ext v
        rw [LinearMap.mem_ker, LinearMap.mem_ker, coordMap_apply]
        rfl
      rw [hnull_eq]
      exact hprop j
    have hequiv : AreCodesEquivalent C (C' : Set (Fin n → E)) := by
      have hcardEα : Fintype.card E = Fintype.card α := hC'.1.symm
      let partMap (j : Fin n) : (LinearMap.range (ρ j) : Set E) → α :=
        fun y ↦ (φ (Classical.choose y.2) : Fin n → α) j
      have hpart_inj (j : Fin n) : Function.Injective (partMap j) := by
        intro y1 y2 hy
        apply Subtype.ext
        rw [← Classical.choose_spec y1.2, ← Classical.choose_spec y2.2]
        exact (henc_agree _ _ j).mpr hy
      let g : Fin n → E ≃ α := fun j ↦
        extendInjectionOfCardEq hcardEα (partMap j) (hpart_inj j)
      have hg_apply : ∀ (j : Fin n) (lam : Fin (k * m) → F),
          g j (ρ j lam) = (φ lam : Fin n → α) j := by
        intro j lam
        have hy : ρ j lam ∈ (LinearMap.range (ρ j) : Set E) := ⟨lam, rfl⟩
        rw [show g j (ρ j lam) =
            extendInjectionOfCardEq hcardEα (partMap j) (hpart_inj j) (ρ j lam) from rfl,
          extendInjectionOfCardEq_apply_mem hcardEα (partMap j) (hpart_inj j) hy]
        exact (henc_agree (Classical.choose hy) lam j).mp (Classical.choose_spec hy)
      rw [areCodesEquivalent_iff]
      refine ⟨⟨(Fintype.equivOfCardEq hcardEα).symm⟩, Equiv.refl (Fin n), fun j ↦ (g j).symm, ?_⟩
      ext w
      simp only [Set.mem_image, Equiv.refl_apply, SetLike.mem_coe, LinearMap.mem_range, C']
      constructor
      · rintro ⟨x, hxC, rfl⟩
        refine ⟨φ.symm ⟨x, hxC⟩, ?_⟩
        ext j
        apply (g j).injective
        simpa [enc] using hg_apply j (φ.symm ⟨x, hxC⟩)
      · rintro ⟨lam, rfl⟩
        refine ⟨(φ lam : Fin n → α), (φ lam).2, ?_⟩
        ext j
        apply (g j).injective
        simpa [enc] using (hg_apply j lam).symm
    have hdistC' : Set.hammingMinDist (C' : Set (Fin n → E)) = d :=
      hequiv.hammingMinDist_eq.symm.trans hC'.2.2.2.2
    exact ⟨C', by
      rw [isAdditiveCode_iff]
      exact ⟨inferInstance, Finite.of_fintype E, hk, hC'.2.1, hdimC', hdistC'⟩, hnondeg, hequiv⟩
  · rintro ⟨C', hC', hnondeg, hequiv⟩
    rw [areCodesEquivalent_iff] at hequiv
    obtain ⟨_, π, f, hmap⟩ := hequiv
    let ε : (Fin (k * m) → F) ≃ₗ[F] C' := hC'.encodingEquiv
    let φ : (Fin (k * m) → F) ≃ C :=
      { toFun := fun lam ↦
          ⟨fun j ↦ (f (π.symm j)).symm ((ε lam : Fin n → E) (π.symm j)), by
            have hmem : (ε lam : Fin n → E) ∈ (C' : Set (Fin n → E)) := (ε lam).2
            rw [← hmap] at hmem
            obtain ⟨w, hwC, hw⟩ := hmem
            convert hwC using 1
            ext j
            have h1 := congrFun hw (π.symm j)
            simp only [Equiv.apply_symm_apply] at h1
            rw [← h1, Equiv.symm_apply_apply]⟩
        invFun := fun w ↦
          ε.symm ⟨fun i ↦ f i (w.1 (π i)), by
            change (fun i ↦ f i (w.1 (π i))) ∈ (C' : Set (Fin n → E))
            rw [← hmap]
            exact ⟨w.1, w.2, rfl⟩⟩
        left_inv := fun lam ↦ by
          apply ε.injective
          apply Subtype.ext
          ext i
          simp
        right_inv := fun w ↦ by
          apply Subtype.ext
          ext j
          simp }
    rw [admitsABSModel_iff]
    refine ⟨hFinF, inferInstance,
      by simpa [Nat.card_eq_fintype_card] using (isGeneralCode_iff.mp hC).1.trans hcardE_pow,
      φ, fun j ↦ dualSystem ε (π.symm j),
      fun j ↦ by
        simp only [dualSystem_apply]
        exact ((isNondegenerateCode_iff_nullFlat_ne_top ε).mp hnondeg) (π.symm j), ?_⟩
    intro lam μ h j
    simp only [dualSystem_apply]
    rw [← agree_coord_iff_mem_nullFlat ε h (π.symm j)]
    exact (f (π.symm j)).symm.injective.eq_iff

/-- Characterization of faithful additive codes via ABS models (`thm:ABS` Part 2): all flats in
an ABS model over `F` for `C` have projective dimension `k * m - m - 1` (vector dimension
`k * m - m`) if and only if `C` is equivalent to a faithful additive $(n, k, d)_{q^m/q}$-code. -/
theorem admitsABSModel_faithful_iff_equiv_faithful {F E : Type*} [Field F]
    [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    {n k d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} (hC : IsGeneralCode (Fintype.card E) n k d C) :
    (∃ (φ : (Fin (k * Module.finrank F E) → F) ≃ C)
      (Λ : Fin n → Projectivization.Subspace F (Fin (k * Module.finrank F E) → F)),
      IsABSModel F n k (Module.finrank F E) C φ Λ ∧
      ∀ j : Fin n,
        Module.finrank F (Λ j).submodule = k * Module.finrank F E - Module.finrank F E) ↔
      ∃ C' : Submodule F (Fin n → E),
        IsAdditiveCode F E n k d C' ∧ IsFaithfulCode C' ∧
          AreCodesEquivalent C (C' : Set (Fin n → E)) := by
  have hFinF : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  set m := Module.finrank F E
  have hC_unfold := isGeneralCode_iff.mp hC
  have hcardE_pow : Fintype.card E = Fintype.card F ^ m := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F) (V := E)]
  constructor
  · rintro ⟨φ, Λ, hmod, hdimΛ⟩
    have hadm : AdmitsABSModel F n k m C :=
      admitsABSModel_iff_exists_isABSModel.mpr ⟨φ, Λ, hmod⟩
    obtain ⟨C', hC', _, hequiv⟩ := (admitsABSModel_iff_equiv_nondegenerate hC).mp hadm
    refine ⟨C', hC', ?_, hequiv⟩
    have heq' := hequiv
    rw [areCodesEquivalent_iff] at heq'
    obtain ⟨_, π, f, hmap⟩ := heq'
    rw [isFaithfulCode_iff]
    intro i e
    have hsurj_φ : Function.Surjective (fun lam : Fin (k * m) → F ↦ (φ lam : Fin n → α) (π i)) :=
      ((hmod.finrank_bounds (π i)).2.2).mp (hdimΛ (π i))
    obtain ⟨lam, hlam⟩ := hsurj_φ ((f i).symm e)
    have hmem : (fun r ↦ f r ((φ lam : Fin n → α) (π r))) ∈ (C' : Set (Fin n → E)) := by
      rw [← hmap]
      exact ⟨(φ lam : Fin n → α), (φ lam).2, rfl⟩
    exact ⟨⟨_, hmem⟩, by simp [hlam]⟩
  · rintro ⟨C', hC', hfaith, hequiv⟩
    have hnondeg := hfaith.isNondegenerateCode
    rw [areCodesEquivalent_iff] at hequiv
    obtain ⟨_, π, f, hmap⟩ := hequiv
    let ε : (Fin (k * m) → F) ≃ₗ[F] C' := hC'.encodingEquiv
    let φ : (Fin (k * m) → F) ≃ C :=
      { toFun := fun lam ↦
          ⟨fun j ↦ (f (π.symm j)).symm ((ε lam : Fin n → E) (π.symm j)), by
            have hmem : (ε lam : Fin n → E) ∈ (C' : Set (Fin n → E)) := (ε lam).2
            rw [← hmap] at hmem
            obtain ⟨w, hwC, hw⟩ := hmem
            convert hwC using 1
            ext j
            have h1 := congrFun hw (π.symm j)
            simp only [Equiv.apply_symm_apply] at h1
            rw [← h1, Equiv.symm_apply_apply]⟩
        invFun := fun w ↦
          ε.symm ⟨fun i ↦ f i (w.1 (π i)), by
            change (fun i ↦ f i (w.1 (π i))) ∈ (C' : Set (Fin n → E))
            rw [← hmap]
            exact ⟨w.1, w.2, rfl⟩⟩
        left_inv := fun lam ↦ by
          apply ε.injective; apply Subtype.ext; ext i; simp
        right_inv := fun w ↦ by
          apply Subtype.ext; ext j; simp }
    refine ⟨φ, fun j ↦ dualSystem ε (π.symm j), ⟨hFinF, inferInstance, ?_, ?_, ?_⟩, ?_⟩
    · simpa [Nat.card_eq_fintype_card] using hC_unfold.1.trans hcardE_pow
    · intro j
      simp only [dualSystem_apply]
      exact ((isNondegenerateCode_iff_nullFlat_ne_top ε).mp hnondeg) (π.symm j)
    · intro lam μ h j
      simp only [dualSystem_apply]
      rw [← agree_coord_iff_mem_nullFlat ε h (π.symm j)]
      exact (f (π.symm j)).symm.injective.eq_iff
    · intro j
      exact (congrArg (fun S : Projectivization.Subspace F (Fin (k * m) → F) ↦
        Module.finrank F S.submodule) (dualSystem_apply ε (π.symm j))).trans
        (((isFaithfulCode_iff_finrank_nullFlat ε).mp hfaith) (π.symm j)).2

private theorem exists_linearEquiv_of_ker_eq {F V E : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (f g : V →ₗ[F] E) (hker : LinearMap.ker f = LinearMap.ker g) :
    ∃ e : E ≃ₗ[F] E, ∀ v : V, e (f v) = g v := by
  let eQ : LinearMap.range f ≃ₗ[F] LinearMap.range g :=
    (LinearMap.quotKerEquivRange f).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivRange g))
  have heQ : ∀ v : V, eQ ⟨f v, ⟨v, rfl⟩⟩ = ⟨g v, ⟨v, rfl⟩⟩ := fun v ↦ by
    dsimp only [eQ, LinearEquiv.trans_apply]
    rw [LinearMap.quotKerEquivRange_symm_apply_image f v ⟨v, rfl⟩, Submodule.mkQ_apply,
      Submodule.quotEquivOfEq_mk]
    apply Subtype.ext
    exact LinearMap.quotKerEquivRange_apply_mk g v
  obtain ⟨RfC, hRf⟩ := Submodule.exists_isCompl (LinearMap.range f)
  obtain ⟨RgC, hRg⟩ := Submodule.exists_isCompl (LinearMap.range g)
  have hdim_range : Module.finrank F (LinearMap.range f) = Module.finrank F (LinearMap.range g) :=
    eQ.finrank_eq
  have hdim_c : Module.finrank F RfC = Module.finrank F RgC := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hRf
    have h2 := Submodule.finrank_add_eq_of_isCompl hRg
    omega
  let eC : RfC ≃ₗ[F] RgC :=
    (Module.finBasis F RfC).equiv (Module.finBasis F RgC) (finCongr hdim_c)
  let e : E ≃ₗ[F] E :=
    (Submodule.prodEquivOfIsCompl _ _ hRf).symm.trans
      ((eQ.prodCongr eC).trans (Submodule.prodEquivOfIsCompl _ _ hRg))
  refine ⟨e, fun v ↦ ?_⟩
  have hfv : f v ∈ LinearMap.range f := ⟨v, rfl⟩
  have hpre : (Submodule.prodEquivOfIsCompl _ _ hRf).symm (f v) = (⟨f v, hfv⟩, 0) := by
    apply (Submodule.prodEquivOfIsCompl _ _ hRf).injective
    rw [LinearEquiv.apply_symm_apply]
    have hcoe := congrArg (fun φ : (LinearMap.range f × RfC) →ₗ[F] E ↦ φ (⟨f v, hfv⟩, 0))
      (Submodule.coe_prodEquivOfIsCompl (LinearMap.range f) RfC hRf)
    simp at hcoe ⊢
  have happ : e (f v) = (eQ ⟨f v, hfv⟩).1 := by
    dsimp only [e]
    rw [LinearEquiv.trans_apply, hpre, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      map_zero]
    have hcoe := congrArg (fun φ : (LinearMap.range g × RgC) →ₗ[F] E ↦ φ (eQ ⟨f v, hfv⟩, 0))
      (Submodule.coe_prodEquivOfIsCompl (LinearMap.range g) RgC hRg)
    simp at hcoe ⊢
  rw [happ]
  exact congrArg Subtype.val (heQ v)

/-- Choice-of-map invariance (remark after `thm:ABS`): two families `ρ, ρ'` of coordinate linear
maps sharing the same kernels differ by coordinatewise $F$-linear alphabet automorphisms, so the
resulting additive codes are equivalent. -/
theorem additiveCode_coordMaps_ker_eq_equiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {n r : ℕ}
    (ρ ρ' : Fin n → (Fin r → F) →ₗ[F] E)
    (hker : ∀ j : Fin n, LinearMap.ker (ρ j) = LinearMap.ker (ρ' j)) :
    (∃ e : Fin n → E ≃ₗ[F] E, ∀ (j : Fin n) (lam : Fin r → F), e j (ρ j lam) = ρ' j lam) ∧
      AreCodesEquivalent
        (LinearMap.range (LinearMap.pi ρ) : Set (Fin n → E))
        (LinearMap.range (LinearMap.pi ρ') : Set (Fin n → E)) := by
  let e : Fin n → E ≃ₗ[F] E := fun j ↦
    Classical.choose (exists_linearEquiv_of_ker_eq (ρ j) (ρ' j) (hker j))
  have he : ∀ (j : Fin n) (lam : Fin r → F), e j (ρ j lam) = ρ' j lam :=
    fun j lam ↦ Classical.choose_spec (exists_linearEquiv_of_ker_eq (ρ j) (ρ' j) (hker j)) lam
  refine ⟨⟨e, he⟩, ?_⟩
  rw [areCodesEquivalent_iff]
  refine ⟨⟨Equiv.refl E⟩, Equiv.refl (Fin n), fun j ↦ (e j).toEquiv, ?_⟩
  ext w
  simp only [Set.mem_image, Equiv.refl_apply, SetLike.mem_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨lam, rfl⟩, rfl⟩
    exact ⟨lam, funext fun j ↦ (he j lam).symm⟩
  · rintro ⟨lam, rfl⟩
    exact ⟨LinearMap.pi ρ lam, ⟨lam, rfl⟩, funext fun j ↦ he j lam⟩

/-- Concrete non-vacuity witness for `IsABSModel` and `AdmitsABSModel`: the `4`-codeword binary
repetition code of length `2` over `Fin 2 → F` (`|F| = 2`, `n = 2, k = 1, m = 2`). -/
theorem exists_isABSModel_admitsABSModel_witness :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (C : Set (Fin 2 → (Fin 2 → F)))
      (φ : (Fin (1 * 2) → F) ≃ C)
      (Λ : Fin 2 → Projectivization.Subspace F (Fin (1 * 2) → F)),
      Fintype.card F = 2 ∧
      IsGeneralCode 4 2 1 2 C ∧
      IsABSModel F 2 1 2 C φ Λ ∧
      AdmitsABSModel F 2 1 2 C := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let enc : (Fin (1 * 2) → ZMod 2) → (Fin 2 → (Fin 2 → ZMod 2)) := fun lam _ ↦ lam
  have henc_inj : Function.Injective enc := fun x y h ↦ congrFun h 0
  let C : Set (Fin 2 → (Fin 2 → ZMod 2)) := Set.range enc
  let φ : (Fin (1 * 2) → ZMod 2) ≃ C :=
    { toFun := fun lam ↦ ⟨enc lam, ⟨lam, rfl⟩⟩
      invFun := fun c ↦ Classical.choose c.2
      left_inv := fun lam ↦ henc_inj (Classical.choose_spec (⟨lam, rfl⟩ : enc lam ∈ C))
      right_inv := fun c ↦ Subtype.ext (Classical.choose_spec c.2) }
  let Λ : Fin 2 → Projectivization.Subspace (ZMod 2) (Fin (1 * 2) → ZMod 2) := fun _ ↦ ⊥
  have hbot_ne_top : (⊥ : Projectivization.Subspace (ZMod 2) (Fin (1 * 2) → ZMod 2)) ≠ ⊤ := by
    intro h
    have hsub := congrArg Projectivization.Subspace.submodule h
    rw [Projectivization.Subspace.submodule.map_bot,
      Projectivization.Subspace.submodule.map_top] at hsub
    have hmem : (fun _ : Fin (1 * 2) ↦ (1 : ZMod 2)) ∈
        (⊥ : Submodule (ZMod 2) (Fin (1 * 2) → ZMod 2)) := by
      rw [hsub]; trivial
    rw [Submodule.mem_bot] at hmem
    exact one_ne_zero (α := ZMod 2) (congrFun hmem ⟨0, by decide⟩)
  have hmod : IsABSModel (ZMod 2) 2 1 2 C φ Λ := by
    refine ⟨inferInstance, inferInstance, by simp, fun _ ↦ hbot_ne_top, ?_⟩
    intro lam μ h j
    constructor
    · intro heq
      exfalso
      exact h (by simpa [φ, enc] using heq)
    · intro hmem
      exfalso
      have hsub := (Projectivization.Subspace.mem_submodule_iff (Λ j) (sub_ne_zero.mpr h)).mpr hmem
      dsimp only [Λ] at hsub
      rw [Projectivization.Subspace.submodule.map_bot, Submodule.mem_bot] at hsub
      exact sub_ne_zero.mpr h hsub
  have hadm : AdmitsABSModel (ZMod 2) 2 1 2 C :=
    admitsABSModel_iff_exists_isABSModel.mpr ⟨φ, Λ, hmod⟩
  have hne01 : (0 : Fin (1 * 2) → ZMod 2) ≠ (fun _ ↦ 1) :=
    fun h01 ↦ zero_ne_one (α := ZMod 2) (congrFun h01 ⟨0, by decide⟩)
  have hnt : C.Nontrivial :=
    ⟨enc 0, ⟨0, rfl⟩, enc (fun _ ↦ 1), ⟨fun _ ↦ 1, rfl⟩, fun h ↦ hne01 (henc_inj h)⟩
  have hcard : C.ncard = 4 ^ 1 := by
    dsimp only [C]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ henc_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hdist : Set.hammingMinDist C = 2 := by
    refine le_antisymm ?_ ?_
    · have hle := Set.hammingMinDist_le (C := C)
        (x := enc 0) ⟨0, rfl⟩ (y := enc (fun _ ↦ 1)) ⟨fun _ ↦ 1, rfl⟩
        (fun h ↦ hne01 (henc_inj h))
      have hd : hammingDist (enc 0) (enc (fun _ ↦ (1 : ZMod 2))) = 2 := by
        simp [enc, hammingDist, hne01]
      omega
    · rw [Set.le_hammingMinDist_iff hnt]
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      have hxy' : x ≠ y := fun h ↦ hxy (by subst h; rfl)
      have hd : hammingDist (enc x) (enc y) = 2 := by
        unfold hammingDist
        simp [enc, hxy']
      omega
  exact ⟨ZMod 2, inferInstance, inferInstance, inferInstance, C, φ, Λ, ZMod.card 2,
    isGeneralCode_iff.mpr ⟨by simp [ZMod.card], by omega, hcard, hnt, hdist⟩,
    hmod, hadm⟩

end ABSCharacterization

end Papers.arxiv_2607_22297
