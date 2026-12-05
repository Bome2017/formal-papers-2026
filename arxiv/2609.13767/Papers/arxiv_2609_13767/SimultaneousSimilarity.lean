module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Plakosh, O. O. Pypka, "Dedekind
   Poisson Algebras over Arbitrary Fields", arXiv:2609.13767, https://arxiv.org/abs/2609.13767.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13767.Classification

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection

/-!
# Simultaneous Similarity, Intrinsic Nil Ideals, and Type (I) Isomorphisms (Section 7)

First part of Section 7 of *Dedekind Poisson Algebras over Arbitrary
Fields* (`arXiv:2609.13767`) by A. I. Plakosh and O. O. Pypka.

## Main declarations

- `Papers.arxiv_2609_13767.SimultaneouslySimilar`: simultaneous similarity of pairs of bilinear
  forms `(\beta, \omega)` on `V` and `(\beta', \omega')` on `V'`, with reflexivity, symmetry, and
  transitivity.
- `Papers.arxiv_2609_13767.nonUnitalAlgEquiv_map_nilIdealSubmodule`,
  `Papers.arxiv_2609_13767.nonUnitalAlgEquiv_map_nilAnnihilatorSubmodule`: invariance of the
  nilpotent ideal and its annihilator under non-unital `F`-algebra isomorphisms.
- `Papers.arxiv_2609_13767.nilIdealSubmodule_eq_of_isTypeI`,
  `Papers.arxiv_2609_13767.exists_nonzero_idempotent_iff_of_isTypeI`: intrinsic characterization
  of the nilpotent ideal and idempotent presence in canonical Type (I) algebras.
- `Papers.arxiv_2609_13767.nilIdealSubmodule_eq_of_isTypeII`,
  `Papers.arxiv_2609_13767.nilSquare_map_eq_span_of_isTypeII`,
  `Papers.arxiv_2609_13767.nilAnnihilatorSubmodule_eq_of_isTypeII`,
  `Papers.arxiv_2609_13767.exists_nonzero_idempotent_iff_of_isTypeII`: intrinsic
  characterizations of $N$, $N^2 = F c$, $\mathrm{Ann}(N) = Z \oplus F c$, and idempotent presence
  in canonical Type (II) algebras.
- `Papers.arxiv_2609_13767.thm_isomorphism_typeI`,
  `Papers.arxiv_2609_13767.thm_isomorphism_typeI_sameUniverse`,
  `Papers.arxiv_2609_13767.thm_isomorphism_typeI_finrank`,
  `Papers.arxiv_2609_13767.thm_isomorphism_typeI_concrete`: isomorphism theorem for Type (I)
  Dedekind Poisson algebras over arbitrary fields and arbitrary dimensions.

## Source correspondence

From `dedekind_poisson_algebras.tex`:
- Simultaneous similarity: `Papers.arxiv_2609_13767.SimultaneouslySimilar`.
- Theorem `\label{thm:isomorphism}` (Type (I)):
  `Papers.arxiv_2609_13767.thm_isomorphism_typeI`,
  `Papers.arxiv_2609_13767.thm_isomorphism_typeI_sameUniverse`,
  `Papers.arxiv_2609_13767.thm_isomorphism_typeI_finrank`,
  `Papers.arxiv_2609_13767.thm_isomorphism_typeI_concrete`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v₁ v₂ w₁ w₂
open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2609_13767

section SimultaneousSimilarity

/-- Two pairs of bilinear forms `(β, ω)` on `V` and `(β', ω')` on `V'` are *simultaneously
similar* if there exist an `F`-linear equivalence `φ : V ≃ₗ[F] V'` and a unit `lam : Fˣ`
such that `β' (φ u) (φ v) = (lam : F) * β u v` and `ω' (φ u) (φ v) = (lam : F) * ω u v`
for all `u, v : V`. -/
def SimultaneouslySimilar {F V V' : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    (β ω : LinearMap.BilinForm F V) (β' ω' : LinearMap.BilinForm F V') : Prop :=
  ∃ (φ : V ≃ₗ[F] V') (lam : Fˣ),
    (∀ u v : V, β' (φ u) (φ v) = (lam : F) * β u v) ∧
    (∀ u v : V, ω' (φ u) (φ v) = (lam : F) * ω u v)

/-- Definitional unfolding of `Papers.arxiv_2609_13767.SimultaneouslySimilar`. -/
theorem simultaneouslySimilar_def {F V V' : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    (β ω : LinearMap.BilinForm F V) (β' ω' : LinearMap.BilinForm F V') :
    SimultaneouslySimilar β ω β' ω' =
      (∃ (φ : V ≃ₗ[F] V') (lam : Fˣ),
        (∀ u v : V, β' (φ u) (φ v) = (lam : F) * β u v) ∧
        (∀ u v : V, ω' (φ u) (φ v) = (lam : F) * ω u v)) := rfl

/-- Characterization of `Papers.arxiv_2609_13767.SimultaneouslySimilar`. -/
@[simp, grind =]
theorem simultaneouslySimilar_iff {F V V' : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    {β ω : LinearMap.BilinForm F V} {β' ω' : LinearMap.BilinForm F V'} :
    SimultaneouslySimilar β ω β' ω' ↔
      ∃ (φ : V ≃ₗ[F] V') (lam : Fˣ),
        (∀ u v : V, β' (φ u) (φ v) = (lam : F) * β u v) ∧
        (∀ u v : V, ω' (φ u) (φ v) = (lam : F) * ω u v) := Iff.rfl

/-- `SimultaneouslySimilar` is reflexive. -/
theorem SimultaneouslySimilar.refl {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (β ω : LinearMap.BilinForm F V) : SimultaneouslySimilar β ω β ω :=
  ⟨LinearEquiv.refl F V, 1, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- `SimultaneouslySimilar` is symmetric. -/
theorem SimultaneouslySimilar.symm {F V V' : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    {β ω : LinearMap.BilinForm F V} {β' ω' : LinearMap.BilinForm F V'}
    (h : SimultaneouslySimilar β ω β' ω') : SimultaneouslySimilar β' ω' β ω := by
  rcases h with ⟨φ, lam, hβ, hω⟩
  refine ⟨φ.symm, lam⁻¹, fun u' v' ↦ ?_, fun u' v' ↦ ?_⟩
  · have hu := hβ (φ.symm u') (φ.symm v')
    simp only [LinearEquiv.apply_symm_apply] at hu
    rw [hu, Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ lam.ne_zero, one_mul]
  · have hu := hω (φ.symm u') (φ.symm v')
    simp only [LinearEquiv.apply_symm_apply] at hu
    rw [hu, Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ lam.ne_zero, one_mul]

/-- `SimultaneouslySimilar` is transitive. -/
theorem SimultaneouslySimilar.trans {F V V' V'' : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    [AddCommGroup V''] [Module F V'']
    {β ω : LinearMap.BilinForm F V} {β' ω' : LinearMap.BilinForm F V'}
    {β'' ω'' : LinearMap.BilinForm F V''}
    (h₁ : SimultaneouslySimilar β ω β' ω') (h₂ : SimultaneouslySimilar β' ω' β'' ω'') :
    SimultaneouslySimilar β ω β'' ω'' := by
  rcases h₁ with ⟨φ₁, lam₁, hβ₁, hω₁⟩
  rcases h₂ with ⟨φ₂, lam₂, hβ₂, hω₂⟩
  refine ⟨φ₁.trans φ₂, lam₂ * lam₁, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · simp only [LinearEquiv.trans_apply, hβ₂ (φ₁ u) (φ₁ v), hβ₁ u v, Units.val_mul, mul_assoc]
  · simp only [LinearEquiv.trans_apply, hω₂ (φ₁ u) (φ₁ v), hω₁ u v, Units.val_mul, mul_assoc]

end SimultaneousSimilarity

section EquivInvariance

private theorem map_principalPow_eq {F A B : Type*} [Field F]
    [NonUnitalCommRing A] [Module F A] [NonUnitalCommRing B] [Module F B]
    (e : A ≃ₙₐ[F] B) (x : A) {k : ℕ} (hk : 1 ≤ k) :
    e (NonAssocAlgebra.principalPow x k) = NonAssocAlgebra.principalPow (e x) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [NonAssocAlgebra.principalPow_succ x hm1,
      NonAssocAlgebra.principalPow_succ (e x) hm1, map_mul, ih]

private theorem mul_principalPow_idempotent' {F A : Type*} [Field F] [NonUnitalCommRing A]
    [Module F A] [IsScalarTower F A A] {e u : A} {α : F} (heu : e * u = α • e)
    {k : ℕ} (hk : 1 ≤ k) :
    e * NonAssocAlgebra.principalPow u k = (α ^ k) • e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simpa using heu
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [NonAssocAlgebra.principalPow_succ u hm1, ← mul_assoc, ih,
      smul_mul_assoc, heu, smul_smul, ← pow_succ]

private theorem principalPow_of_idempotent {A : Type*} [Mul A] {e : A} (he : e * e = e)
    {k : ℕ} (hk : 1 ≤ k) : NonAssocAlgebra.principalPow e k = e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [NonAssocAlgebra.principalPow_succ e (Nat.succ_le_succ (Nat.zero_le m)), ih, he]

/-- A non-unital `F`-algebra isomorphism `e : P₁ ≃ₙₐ[F] P₂` sends `nilIdealSubmodule F P₁` onto
`nilIdealSubmodule F P₂`. -/
theorem nonUnitalAlgEquiv_map_nilIdealSubmodule {F P₁ P₂ : Type*} [Field F]
    [NonUnitalCommRing P₁] [Module F P₁] [IsScalarTower F P₁ P₁] [SMulCommClass F P₁ P₁]
    [NonUnitalCommRing P₂] [Module F P₂] [IsScalarTower F P₂ P₂] [SMulCommClass F P₂ P₂]
    (e : P₁ ≃ₙₐ[F] P₂) :
    (nilIdealSubmodule F P₁).map
        ({ toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
           map_add' := map_add e, map_smul' := fun r x ↦ map_smul e r x } :
          P₁ ≃ₗ[F] P₂).toLinearMap =
      nilIdealSubmodule F P₂ := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_nilIdealSubmodule_iff.mp hx with ⟨k, hk, hxk⟩
    refine mem_nilIdealSubmodule_iff.mpr ⟨k, hk, ?_⟩
    change NonAssocAlgebra.principalPow (e x) k = 0
    rw [← map_principalPow_eq e x hk, hxk, map_zero]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rcases mem_nilIdealSubmodule_iff.mp hy with ⟨k, hk, hyk⟩
    refine mem_nilIdealSubmodule_iff.mpr ⟨k, hk, ?_⟩
    rw [← map_principalPow_eq e.symm y hk, hyk, map_zero]

/-- A non-unital `F`-algebra isomorphism `e : P₁ ≃ₙₐ[F] P₂` sends `nilAnnihilatorSubmodule F P₁`
onto `nilAnnihilatorSubmodule F P₂`. -/
theorem nonUnitalAlgEquiv_map_nilAnnihilatorSubmodule {F P₁ P₂ : Type*} [Field F]
    [NonUnitalCommRing P₁] [Module F P₁] [IsScalarTower F P₁ P₁] [SMulCommClass F P₁ P₁]
    [NonUnitalCommRing P₂] [Module F P₂] [IsScalarTower F P₂ P₂] [SMulCommClass F P₂ P₂]
    (e : P₁ ≃ₙₐ[F] P₂) :
    (nilAnnihilatorSubmodule F P₁).map
        ({ toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
           map_add' := map_add e, map_smul' := fun r x ↦ map_smul e r x } :
          P₁ ≃ₗ[F] P₂).toLinearMap =
      nilAnnihilatorSubmodule F P₂ := by
  have hNmap := nonUnitalAlgEquiv_map_nilIdealSubmodule e
  have hmem : ∀ x : P₁, x ∈ nilIdealSubmodule F P₁ ↔ e x ∈ nilIdealSubmodule F P₂ := fun x ↦ by
    rw [← hNmap, Submodule.mem_map]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨u, hu, heq⟩ ↦ e.injective heq ▸ hu⟩
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_nilAnnihilatorSubmodule_iff.mp hx with ⟨hxN, hmul⟩
    refine mem_nilAnnihilatorSubmodule_iff.mpr ⟨(hmem x).mp hxN, fun z hz ↦ ?_⟩
    have hz₁ : e.symm z ∈ nilIdealSubmodule F P₁ := by
      rw [hmem, e.apply_symm_apply]
      exact hz
    calc
      e x * z = e x * e (e.symm z) := by simp
      _ = e (x * e.symm z) := (map_mul e _ _).symm
      _ = 0 := by rw [hmul _ hz₁, map_zero]
  · intro hy
    rcases mem_nilAnnihilatorSubmodule_iff.mp hy with ⟨hyN, hmul⟩
    refine ⟨e.symm y, mem_nilAnnihilatorSubmodule_iff.mpr ⟨?_, fun z hz ↦ ?_⟩,
      e.apply_symm_apply y⟩
    · rw [hmem, e.apply_symm_apply]
      exact hyN
    · have hz₂ : e z ∈ nilIdealSubmodule F P₂ := (hmem z).mp hz
      apply e.injective
      calc
        e (e.symm y * z) = e (e.symm y) * e z := map_mul e _ _
        _ = y * e z := by rw [e.apply_symm_apply]
        _ = 0 := hmul _ hz₂
        _ = e 0 := (map_zero e).symm

end EquivInvariance

section IntrinsicIdeals

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [IsScalarTower F P P] [SMulCommClass F P P]

/-- In any canonical Type (I) algebra `(P, B)`, `nilIdealSubmodule F P` coincides with `Z`. -/
theorem nilIdealSubmodule_eq_of_isTypeI {E Z : Submodule F P} (hcomp : IsCompl E Z)
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      ∀ z ∈ Z, e * z = 0)
    (hZmul : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ * z₂ = 0) :
    nilIdealSubmodule F P = Z := by
  apply le_antisymm
  · intro u hu
    have hu_sup : u ∈ E ⊔ Z := hcomp.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hu_sup with ⟨ep, hep, z, hz, rfl⟩
    rcases hE with rfl | ⟨e, he0, hee, rfl, heZ⟩
    · rwa [(Submodule.mem_bot F).mp hep, zero_add]
    · rcases Submodule.mem_span_singleton.mp hep with ⟨α, rfl⟩
      have heu : e * (α • e + z) = α • e := by
        rw [mul_add, mul_smul_comm, hee, heZ z hz, add_zero]
      rcases mem_nilIdealSubmodule_iff.mp hu with ⟨k, hk, huk⟩
      have hpow := mul_principalPow_idempotent' (F := F) heu hk
      rw [huk, mul_zero] at hpow
      have hα : α = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hpow.symm).resolve_right he0)
      rw [hα, zero_smul, zero_add]
      exact hz
  · intro z hz
    exact mem_nilIdealSubmodule_iff.mpr ⟨2, by omega, hZmul z hz z hz⟩

omit [IsScalarTower F P P] [SMulCommClass F P P] in
/-- In any canonical Type (I) algebra, a nonzero idempotent exists if and only if `E ≠ ⊥`. -/
theorem exists_nonzero_idempotent_iff_of_isTypeI {E Z : Submodule F P} (hcomp : IsCompl E Z)
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      ∀ z ∈ Z, e * z = 0)
    (hZmul : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ * z₂ = 0) :
    (∃ e : P, e ≠ 0 ∧ e * e = e) ↔ E ≠ ⊥ := by
  constructor
  · rintro ⟨e', he'0, he'e'⟩ hbot
    have hZ_top : Z = ⊤ := by
      have h := hcomp.codisjoint.eq_top
      rwa [hbot, bot_sup_eq] at h
    have hz : e' ∈ Z := hZ_top ▸ Submodule.mem_top
    exact he'0 (he'e'.symm.trans (hZmul e' hz e' hz))
  · intro hne
    rcases hE with rfl | ⟨e, he0, hee, _⟩
    · exact absurd rfl hne
    · exact ⟨e, he0, hee⟩

/-- In any canonical Type (II) algebra, `nilIdealSubmodule F P = V ⊔ (Z ⊔ span F {c})`. -/
theorem nilIdealSubmodule_eq_of_isTypeII {B : P →ₗ[F] P →ₗ[F] P}
    {E Z V : Submodule F P} {c : P} {β ω : LinearMap.BilinForm F V}
    (hcomp : IsCompl E (V ⊔ (Z ⊔ Submodule.span F {c})))
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e * x = 0) ∧ (∀ p : P, B e p = 0 ∧ B p e = 0))
    (hVops : ∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c)
    (hZops : ∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0)
    (hcops : ∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0) :
    nilIdealSubmodule F P = V ⊔ (Z ⊔ Submodule.span F {c}) := by
  apply le_antisymm
  · intro u hu
    have hu_sup : u ∈ E ⊔ (V ⊔ (Z ⊔ Submodule.span F {c})) :=
      hcomp.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hu_sup with ⟨ep, hep, n, hn, rfl⟩
    rcases hE with rfl | ⟨e, he0, hee, rfl, heN, _⟩
    · rwa [(Submodule.mem_bot F).mp hep, zero_add]
    · rcases Submodule.mem_span_singleton.mp hep with ⟨α, rfl⟩
      have heu : e * (α • e + n) = α • e := by
        rw [mul_add, mul_smul_comm, hee, heN n hn, add_zero]
      rcases mem_nilIdealSubmodule_iff.mp hu with ⟨k, hk, huk⟩
      have hpow := mul_principalPow_idempotent' (F := F) heu hk
      rw [huk, mul_zero] at hpow
      have hα : α = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hpow.symm).resolve_right he0)
      rw [hα, zero_smul, zero_add]
      exact hn
  · refine sup_le (fun v hv ↦ ?_) (sup_le (fun z hz ↦ ?_) ?_)
    · have hv3 : NonAssocAlgebra.principalPow v 3 = 0 := by
        change (v * v) * v = 0
        have hvv := (hVops ⟨v, hv⟩ ⟨v, hv⟩).1
        change v * v = β ⟨v, hv⟩ ⟨v, hv⟩ • c at hvv
        rw [hvv, smul_mul_assoc, (hcops v).1, smul_zero]
      exact mem_nilIdealSubmodule_iff.mpr ⟨3, by omega, hv3⟩
    · exact mem_nilIdealSubmodule_iff.mpr ⟨2, by omega, (hZops z hz z).1⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact mem_nilIdealSubmodule_iff.mpr ⟨2, by omega, (hcops c).1⟩

/-- In any canonical Type (II) algebra, the image of `N^2` inside `P` equals `F c`. -/
theorem nilSquare_map_eq_span_of_isTypeII {B : P →ₗ[F] P →ₗ[F] P}
    {E Z V : Submodule F P} {c : P} {β ω : LinearMap.BilinForm F V}
    (hcomp : IsCompl E (V ⊔ (Z ⊔ Submodule.span F {c})))
    [Nontrivial V]
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e * x = 0) ∧ (∀ p : P, B e p = 0 ∧ B p e = 0))
    (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0)
    (hVops : ∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c)
    (hZops : ∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0)
    (hcops : ∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0) :
    (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P)).map
        (SMulMemClass.subtype (nilSubalgebra F P)) = Submodule.span F {c} := by
  have hN := nilIdealSubmodule_eq_of_isTypeII hcomp hE hVops hZops hcops
  have hmul_c : ∀ x ∈ nilIdealSubmodule F P, ∀ y ∈ nilIdealSubmodule F P,
      x * y ∈ Submodule.span F ({c} : Set P) := by
    intro x hx y hy
    rw [hN] at hx hy
    rcases Submodule.mem_sup.mp hx with ⟨vx, hvx, zcx, hzcx, rfl⟩
    rcases Submodule.mem_sup.mp hzcx with ⟨zx, hzx, cx, hcx, rfl⟩
    rcases Submodule.mem_span_singleton.mp hcx with ⟨γ₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨vy, hvy, zcy, hzcy, rfl⟩
    rcases Submodule.mem_sup.mp hzcy with ⟨zy, hzy, cy, hcy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hcy with ⟨γ₂, rfl⟩
    have hZ_r : ∀ p : P, ∀ z ∈ Z, p * z = 0 := fun p z hz ↦ mul_comm z p ▸ (hZops z hz p).1
    have hc_r : ∀ p : P, p * c = 0 := fun p ↦ mul_comm c p ▸ (hcops p).1
    have hprod : (vx + (zx + γ₁ • c)) * (vy + (zy + γ₂ • c)) =
        β ⟨vx, hvx⟩ ⟨vy, hvy⟩ • c := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (hZops zx hzx _).1,
        (hcops _).1, hZ_r _ zy hzy, hc_r, smul_zero, add_zero]
      exact (hVops ⟨vx, hvx⟩ ⟨vy, hvy⟩).1
    rw [hprod]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c))
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, NonAssocAlgebra.squareSubmodule_def,
      NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _
    exact hmul_c x.1 x.2 y.1 y.2
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_map]
    obtain ⟨v, hv0⟩ := exists_ne (0 : V)
    have hvN : (v : P) ∈ nilIdealSubmodule F P := by
      rw [hN]
      exact Submodule.mem_sup_left v.2
    have hvv : (v : P) * (v : P) = β v v • c := (hVops v v).1
    have hβvv : β v v ≠ 0 := hβ_aniso v hv0
    refine ⟨(β v v)⁻¹ • ((⟨(v : P), hvN⟩ : nilSubalgebra F P) * ⟨(v : P), hvN⟩),
      Submodule.smul_mem _ _ (NonAssocAlgebra.mul_mem_squareSubmodule _ _), ?_⟩
    change (β v v)⁻¹ • ((v : P) * (v : P)) = c
    rw [hvv, smul_smul, inv_mul_cancel₀ hβvv, one_smul]

/-- In any canonical Type (II) algebra, `nilAnnihilatorSubmodule F P = Z ⊔ span F {c}`. -/
theorem nilAnnihilatorSubmodule_eq_of_isTypeII {B : P →ₗ[F] P →ₗ[F] P}
    {E Z V : Submodule F P} {c : P} {β ω : LinearMap.BilinForm F V}
    (hc0 : c ≠ 0)
    (hcomp : IsCompl E (V ⊔ (Z ⊔ Submodule.span F {c})))
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e * x = 0) ∧ (∀ p : P, B e p = 0 ∧ B p e = 0))
    (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0)
    (hVops : ∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c)
    (hZops : ∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0)
    (hcops : ∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0) :
    nilAnnihilatorSubmodule F P = Z ⊔ Submodule.span F {c} := by
  have hN := nilIdealSubmodule_eq_of_isTypeII hcomp hE hVops hZops hcops
  apply le_antisymm
  · intro x hx
    rcases mem_nilAnnihilatorSubmodule_iff.mp hx with ⟨hxN, hxmul⟩
    have hxN' : x ∈ V ⊔ (Z ⊔ Submodule.span F {c}) := hN ▸ hxN
    rcases Submodule.mem_sup.mp hxN' with ⟨vp, hvp, y, hy, rfl⟩
    let v : V := ⟨vp, hvp⟩
    have hvN : (v : P) ∈ nilIdealSubmodule F P := by
      rw [hN]
      exact Submodule.mem_sup_left v.2
    have hxv : ((v : P) + y) * (v : P) = 0 := hxmul (v : P) hvN
    have hyv : y * (v : P) = 0 := by
      rcases Submodule.mem_sup.mp hy with ⟨z, hz, cp, hcp, rfl⟩
      rcases Submodule.mem_span_singleton.mp hcp with ⟨γ, rfl⟩
      rw [add_mul, (hZops z hz _).1, smul_mul_assoc, (hcops _).1, smul_zero, add_zero]
    rw [add_mul, hyv, add_zero, (hVops v v).1] at hxv
    have hv0 : v = 0 := by
      by_contra hne
      exact hc0 ((smul_eq_zero.mp hxv).resolve_left (hβ_aniso v hne))
    have hvp0 : vp = 0 := congrArg Subtype.val hv0
    rwa [hvp0, zero_add]
  · refine sup_le (fun z hz ↦ ?_) ?_
    · exact mem_nilAnnihilatorSubmodule_iff.mpr
        ⟨hN ▸ Submodule.mem_sup_right (Submodule.mem_sup_left hz),
         fun y _ ↦ (hZops z hz y).1⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact mem_nilAnnihilatorSubmodule_iff.mpr
        ⟨hN ▸ Submodule.mem_sup_right (Submodule.mem_sup_right
            (Submodule.subset_span (Set.mem_singleton c))),
         fun y _ ↦ (hcops y).1⟩

/-- In any canonical Type (II) algebra, a nonzero idempotent exists if and only if `E ≠ ⊥`. -/
theorem exists_nonzero_idempotent_iff_of_isTypeII {B : P →ₗ[F] P →ₗ[F] P}
    {E Z V : Submodule F P} {c : P} {β ω : LinearMap.BilinForm F V}
    (hcomp : IsCompl E (V ⊔ (Z ⊔ Submodule.span F {c})))
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e * x = 0) ∧ (∀ p : P, B e p = 0 ∧ B p e = 0))
    (hVops : ∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c)
    (hZops : ∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0)
    (hcops : ∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0) :
    (∃ e : P, e ≠ 0 ∧ e * e = e) ↔ E ≠ ⊥ := by
  have hN := nilIdealSubmodule_eq_of_isTypeII hcomp hE hVops hZops hcops
  constructor
  · rintro ⟨e', he'0, he'e'⟩ hbot
    have hN_top : nilIdealSubmodule F P = ⊤ := by
      have h := hcomp.codisjoint.eq_top
      rwa [hbot, bot_sup_eq, ← hN] at h
    have heN : e' ∈ nilIdealSubmodule F P := hN_top ▸ Submodule.mem_top
    rcases mem_nilIdealSubmodule_iff.mp heN with ⟨k, hk, hek⟩
    exact he'0 ((principalPow_of_idempotent he'e' hk).symm.trans hek)
  · intro hne
    rcases hE with rfl | ⟨e, he0, hee, _⟩
    · exact absurd rfl hne
    · exact ⟨e, he0, hee⟩

end IntrinsicIdeals

section TypeIIsomorphism

variable {F : Type*} {P₁ : Type v₁} {P₂ : Type v₂} [Field F]
  [NonUnitalCommRing P₁] [Module F P₁] [IsScalarTower F P₁ P₁] [SMulCommClass F P₁ P₁]
  [NonUnitalCommRing P₂] [Module F P₂] [IsScalarTower F P₂ P₂] [SMulCommClass F P₂ P₂]

/-- **Isomorphism theorem for canonical Type (I) algebras**: two Type (I) Dedekind Poisson algebras
`P₁ = E₁ ⊕ Z₁` and `P₂ = E₂ ⊕ Z₂` over `F` are Poisson isomorphic if and only if they
simultaneously have or lack the nonzero idempotent summand and `Z₁` and `Z₂` have equal
`F`-dimension. -/
theorem thm_isomorphism_typeI
    {B₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁} {E₁ Z₁ : Submodule F P₁}
    (hcomp₁ : IsCompl E₁ Z₁)
    (hE₁ : E₁ = ⊥ ∨ ∃ e : P₁, e ≠ 0 ∧ e * e = e ∧ E₁ = Submodule.span F {e} ∧
      ∀ z ∈ Z₁, e * z = 0)
    (hZmul₁ : ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₁, z₁ * z₂ = 0) (hB₁ : ∀ x y : P₁, B₁ x y = 0)
    {B₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {E₂ Z₂ : Submodule F P₂}
    (hcomp₂ : IsCompl E₂ Z₂)
    (hE₂ : E₂ = ⊥ ∨ ∃ e : P₂, e ≠ 0 ∧ e * e = e ∧ E₂ = Submodule.span F {e} ∧
      ∀ z ∈ Z₂, e * z = 0)
    (hZmul₂ : ∀ z₁ ∈ Z₂, ∀ z₂ ∈ Z₂, z₁ * z₂ = 0) (hB₂ : ∀ x y : P₂, B₂ x y = 0) :
    (∃ e : P₁ ≃ₙₐ[F] P₂, LinearMap.IsNonUnitalPoissonAlgHom B₁ B₂ e.toNonUnitalAlgHom) ↔
      (E₁ = ⊥ ↔ E₂ = ⊥) ∧
        Cardinal.lift.{v₂} (Module.rank F Z₁) = Cardinal.lift.{v₁} (Module.rank F Z₂) := by
  have hN₁ := nilIdealSubmodule_eq_of_isTypeI hcomp₁ hE₁ hZmul₁
  have hN₂ := nilIdealSubmodule_eq_of_isTypeI hcomp₂ hE₂ hZmul₂
  have hid₁ := exists_nonzero_idempotent_iff_of_isTypeI hcomp₁ hE₁ hZmul₁
  have hid₂ := exists_nonzero_idempotent_iff_of_isTypeI hcomp₂ hE₂ hZmul₂
  constructor
  · rintro ⟨f, _⟩
    have hEiff : E₁ = ⊥ ↔ E₂ = ⊥ := by
      have hid_equiv : (∃ e : P₁, e ≠ 0 ∧ e * e = e) ↔ ∃ e : P₂, e ≠ 0 ∧ e * e = e := by
        constructor
        · rintro ⟨e, he0, hee⟩
          exact ⟨f e, fun h ↦ he0 (f.injective (h.trans (map_zero f).symm)),
            by rw [← map_mul, hee]⟩
        · rintro ⟨e, he0, hee⟩
          exact ⟨f.symm e, fun h ↦ he0 (f.symm.injective (h.trans (map_zero f.symm).symm)),
            by rw [← map_mul, hee]⟩
      rw [← not_iff_not]
      exact hid₁.symm.trans (hid_equiv.trans hid₂)
    let fLin : P₁ ≃ₗ[F] P₂ :=
      { toFun := f, invFun := f.symm, left_inv := f.left_inv, right_inv := f.right_inv,
        map_add' := map_add f, map_smul' := fun r x ↦ map_smul f r x }
    have hNmap : Z₁.map fLin.toLinearMap = Z₂ := by
      rw [← hN₁, ← hN₂]
      exact nonUnitalAlgEquiv_map_nilIdealSubmodule f
    let θ : Z₁ ≃ₗ[F] Z₂ :=
      (Z₁.equivMapOfInjective fLin.toLinearMap fLin.injective).trans (LinearEquiv.ofEq _ _ hNmap)
    exact ⟨hEiff, Module.nonempty_linearEquiv_iff_lift_rank_eq.mp ⟨θ⟩⟩
  · rintro ⟨hEiff, hrank⟩
    obtain ⟨θ⟩ := Module.nonempty_linearEquiv_iff_lift_rank_eq.mpr hrank
    have hmul_pres : ∀ (φE : E₁ ≃ₗ[F] E₂),
        (∀ u v w : E₁, (w : P₁) = (u : P₁) * (v : P₁) →
          (φE w : P₂) = (φE u : P₂) * (φE v : P₂)) →
        ∃ e : P₁ ≃ₙₐ[F] P₂, LinearMap.IsNonUnitalPoissonAlgHom B₁ B₂ e.toNonUnitalAlgHom := by
      intro φE hφE_idem
      let fLin : P₁ ≃ₗ[F] P₂ :=
        (E₁.prodEquivOfIsCompl Z₁ hcomp₁).symm ≪≫ₗ
          (φE.prodCongr θ) ≪≫ₗ E₂.prodEquivOfIsCompl Z₂ hcomp₂
      have hf_apply : ∀ (ep : E₁) (zp : Z₁),
          fLin ((ep : P₁) + (zp : P₁)) = (φE ep : P₂) + (θ zp : P₂) := by
        intro ep zp
        have hin : (E₁.prodEquivOfIsCompl Z₁ hcomp₁).symm ((ep : P₁) + (zp : P₁)) = (ep, zp) :=
          (E₁.prodEquivOfIsCompl Z₁ hcomp₁).symm_apply_eq.mpr rfl
        simp only [fLin, LinearEquiv.trans_apply, hin, LinearEquiv.prodCongr_apply,
          Submodule.coe_prodEquivOfIsCompl']
      have hEZ₁ : ∀ (ep : E₁) (zp : Z₁), (ep : P₁) * (zp : P₁) = 0 := fun ep zp ↦ by
        rcases hE₁ with rfl | ⟨e₁, _, _, rfl, heZ₁⟩
        · rw [(Submodule.mem_bot F).mp ep.2, zero_mul]
        · rcases Submodule.mem_span_singleton.mp ep.2 with ⟨α, hα⟩
          rw [← hα, smul_mul_assoc, heZ₁ zp.1 zp.2, smul_zero]
      have hEZ₂ : ∀ (ep : E₂) (zp : Z₂), (ep : P₂) * (zp : P₂) = 0 := fun ep zp ↦ by
        rcases hE₂ with rfl | ⟨e₂, _, _, rfl, heZ₂⟩
        · rw [(Submodule.mem_bot F).mp ep.2, zero_mul]
        · rcases Submodule.mem_span_singleton.mp ep.2 with ⟨α, hα⟩
          rw [← hα, smul_mul_assoc, heZ₂ zp.1 zp.2, smul_zero]
      let fAlg : P₁ ≃ₙₐ[F] P₂ :=
        { toFun := fLin
          invFun := fLin.symm
          left_inv := fLin.left_inv
          right_inv := fLin.right_inv
          map_add' := map_add fLin
          map_smul' := map_smul fLin
          map_mul' := fun x y ↦ by
            obtain ⟨ep₁, zp₁, rfl⟩ : ∃ (ep₁ : E₁) (zp₁ : Z₁), x = (ep₁ : P₁) + (zp₁ : P₁) := by
              obtain ⟨⟨ep₁, zp₁⟩, h⟩ := (E₁.prodEquivOfIsCompl Z₁ hcomp₁).surjective x
              exact ⟨ep₁, zp₁, h.symm⟩
            obtain ⟨ep₂, zp₂, rfl⟩ : ∃ (ep₂ : E₁) (zp₂ : Z₁), y = (ep₂ : P₁) + (zp₂ : P₁) := by
              obtain ⟨⟨ep₂, zp₂⟩, h⟩ := (E₁.prodEquivOfIsCompl Z₁ hcomp₁).surjective y
              exact ⟨ep₂, zp₂, h.symm⟩
            obtain ⟨ep₁₂, hep₁₂⟩ : ∃ ep₁₂ : E₁, (ep₁₂ : P₁) = (ep₁ : P₁) * (ep₂ : P₁) := by
              rcases hE₁ with rfl | ⟨e₁, _, hee₁, rfl, _⟩
              · exact ⟨0, by rw [(Submodule.mem_bot F).mp ep₁.2, zero_mul]; rfl⟩
              · rcases Submodule.mem_span_singleton.mp ep₁.2 with ⟨α, hα⟩
                rcases Submodule.mem_span_singleton.mp ep₂.2 with ⟨γ, hγ⟩
                refine ⟨⟨(α * γ) • e₁, Submodule.smul_mem _ _
                  (Submodule.subset_span (Set.mem_singleton e₁))⟩, ?_⟩
                rw [← hα, ← hγ, smul_mul_assoc, mul_smul_comm, hee₁, smul_smul]
            have hmul₁ : ((ep₁ : P₁) + (zp₁ : P₁)) * ((ep₂ : P₁) + (zp₂ : P₁)) =
                (ep₁₂ : P₁) + ((0 : Z₁) : P₁) := by
              calc
                ((ep₁ : P₁) + (zp₁ : P₁)) * ((ep₂ : P₁) + (zp₂ : P₁)) =
                    (ep₁ : P₁) * (ep₂ : P₁) + (ep₁ : P₁) * (zp₂ : P₁) +
                      ((zp₁ : P₁) * (ep₂ : P₁) + (zp₁ : P₁) * (zp₂ : P₁)) := by
                  rw [add_mul, mul_add, mul_add, add_assoc]
                _ = (ep₁₂ : P₁) + 0 + (0 + 0) := by
                  rw [← hep₁₂, hEZ₁ ep₁ zp₂, mul_comm (zp₁ : P₁) (ep₂ : P₁),
                    hEZ₁ ep₂ zp₁, hZmul₁ zp₁.1 zp₁.2 zp₂.1 zp₂.2]
                _ = (ep₁₂ : P₁) + ((0 : Z₁) : P₁) := by simp
            rw [hmul₁, hf_apply ep₁₂ 0, map_zero, Submodule.coe_zero, add_zero,
              hf_apply ep₁ zp₁, hf_apply ep₂ zp₂]
            calc
              (φE ep₁₂ : P₂) = (φE ep₁ : P₂) * (φE ep₂ : P₂) := hφE_idem ep₁ ep₂ ep₁₂ hep₁₂
              _ = ((φE ep₁ : P₂) + (θ zp₁ : P₂)) * ((φE ep₂ : P₂) + (θ zp₂ : P₂)) := by
                rw [add_mul, mul_add, mul_add, hEZ₂ (φE ep₁) (θ zp₂),
                  mul_comm (θ zp₁ : P₂) (φE ep₂ : P₂), hEZ₂ (φE ep₂) (θ zp₁),
                  hZmul₂ (θ zp₁).1 (θ zp₁).2 (θ zp₂).1 (θ zp₂).2, add_zero, add_zero, add_zero] }
      refine ⟨fAlg, fun x y ↦ ?_⟩
      change fLin (B₁ x y) = B₂ (fLin x) (fLin y)
      rw [hB₁, hB₂, map_zero]
    rcases hE₁ with rfl | ⟨e₁, he₁0, hee₁, rfl, _⟩
    · have hbot₂ : E₂ = ⊥ := hEiff.mp rfl
      subst hbot₂
      exact hmul_pres
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_add' := fun _ _ ↦ Subsingleton.elim _ _
          map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
        (fun _ _ _ _ ↦ by simp [Subsingleton.elim _ (0 : (⊥ : Submodule F P₂))])
    · rcases hE₂ with hbot₂ | ⟨e₂, he₂0, hee₂, rfl, _⟩
      · exfalso
        have hbot₁ : Submodule.span F ({e₁} : Set P₁) = ⊥ := hEiff.mpr hbot₂
        have he₁_mem : e₁ ∈ (⊥ : Submodule F P₁) :=
          hbot₁ ▸ Submodule.subset_span (Set.mem_singleton e₁)
        exact he₁0 ((Submodule.mem_bot F).mp he₁_mem)
      · let e₁Equiv := LinearEquiv.toSpanNonzeroSingleton F P₁ e₁ he₁0
        let e₂Equiv := LinearEquiv.toSpanNonzeroSingleton F P₂ e₂ he₂0
        let φE : Submodule.span F ({e₁} : Set P₁) ≃ₗ[F] Submodule.span F ({e₂} : Set P₂) :=
          e₁Equiv.symm ≪≫ₗ e₂Equiv
        refine hmul_pres φE fun u v w hw ↦ ?_
        obtain ⟨α, rfl⟩ := e₁Equiv.surjective u
        obtain ⟨γ, rfl⟩ := e₁Equiv.surjective v
        have hw' : (w : P₁) = (α * γ) • e₁ := by
          rw [hw, LinearEquiv.toSpanNonzeroSingleton_apply,
            LinearEquiv.toSpanNonzeroSingleton_apply, smul_mul_assoc, mul_smul_comm, hee₁,
            smul_smul]
        have hweq : w = e₁Equiv (α * γ) := Subtype.ext hw'
        subst hweq
        have hφ_apply : ∀ t : F, φE (e₁Equiv t) = e₂Equiv t := fun t ↦ by
          dsimp only [φE]
          rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        rw [hφ_apply (α * γ), hφ_apply α, hφ_apply γ,
          LinearEquiv.toSpanNonzeroSingleton_apply, LinearEquiv.toSpanNonzeroSingleton_apply,
          LinearEquiv.toSpanNonzeroSingleton_apply, smul_mul_assoc, mul_smul_comm, hee₂, smul_smul]

/-- Finite-dimensional specialization of `thm_isomorphism_typeI` using `Module.finrank`. -/
theorem thm_isomorphism_typeI_finrank
    {B₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁} {E₁ Z₁ : Submodule F P₁} [Module.Finite F Z₁]
    (hcomp₁ : IsCompl E₁ Z₁)
    (hE₁ : E₁ = ⊥ ∨ ∃ e : P₁, e ≠ 0 ∧ e * e = e ∧ E₁ = Submodule.span F {e} ∧
      ∀ z ∈ Z₁, e * z = 0)
    (hZmul₁ : ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₁, z₁ * z₂ = 0) (hB₁ : ∀ x y : P₁, B₁ x y = 0)
    {B₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {E₂ Z₂ : Submodule F P₂} [Module.Finite F Z₂]
    (hcomp₂ : IsCompl E₂ Z₂)
    (hE₂ : E₂ = ⊥ ∨ ∃ e : P₂, e ≠ 0 ∧ e * e = e ∧ E₂ = Submodule.span F {e} ∧
      ∀ z ∈ Z₂, e * z = 0)
    (hZmul₂ : ∀ z₁ ∈ Z₂, ∀ z₂ ∈ Z₂, z₁ * z₂ = 0) (hB₂ : ∀ x y : P₂, B₂ x y = 0) :
    (∃ e : P₁ ≃ₙₐ[F] P₂, LinearMap.IsNonUnitalPoissonAlgHom B₁ B₂ e.toNonUnitalAlgHom) ↔
      (E₁ = ⊥ ↔ E₂ = ⊥) ∧ Module.finrank F Z₁ = Module.finrank F Z₂ := by
  rw [thm_isomorphism_typeI hcomp₁ hE₁ hZmul₁ hB₁ hcomp₂ hE₂ hZmul₂ hB₂,
    ← Module.nonempty_linearEquiv_iff_lift_rank_eq,
    FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq]

end TypeIIsomorphism

section TypeISameUniverse

/-- Same-universe specialization of `thm_isomorphism_typeI` using unlifted `Module.rank`. -/
theorem thm_isomorphism_typeI_sameUniverse {F : Type*} {P₁ P₂ : Type u} [Field F]
    [NonUnitalCommRing P₁] [Module F P₁] [IsScalarTower F P₁ P₁] [SMulCommClass F P₁ P₁]
    [NonUnitalCommRing P₂] [Module F P₂] [IsScalarTower F P₂ P₂] [SMulCommClass F P₂ P₂]
    {B₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁} {E₁ Z₁ : Submodule F P₁}
    (hcomp₁ : IsCompl E₁ Z₁)
    (hE₁ : E₁ = ⊥ ∨ ∃ e : P₁, e ≠ 0 ∧ e * e = e ∧ E₁ = Submodule.span F {e} ∧
      ∀ z ∈ Z₁, e * z = 0)
    (hZmul₁ : ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₁, z₁ * z₂ = 0) (hB₁ : ∀ x y : P₁, B₁ x y = 0)
    {B₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {E₂ Z₂ : Submodule F P₂}
    (hcomp₂ : IsCompl E₂ Z₂)
    (hE₂ : E₂ = ⊥ ∨ ∃ e : P₂, e ≠ 0 ∧ e * e = e ∧ E₂ = Submodule.span F {e} ∧
      ∀ z ∈ Z₂, e * z = 0)
    (hZmul₂ : ∀ z₁ ∈ Z₂, ∀ z₂ ∈ Z₂, z₁ * z₂ = 0) (hB₂ : ∀ x y : P₂, B₂ x y = 0) :
    (∃ e : P₁ ≃ₙₐ[F] P₂, LinearMap.IsNonUnitalPoissonAlgHom B₁ B₂ e.toNonUnitalAlgHom) ↔
      (E₁ = ⊥ ↔ E₂ = ⊥) ∧ Module.rank F Z₁ = Module.rank F Z₂ := by
  simpa using thm_isomorphism_typeI hcomp₁ hE₁ hZmul₁ hB₁ hcomp₂ hE₂ hZmul₂ hB₂

end TypeISameUniverse

section ConcreteTypeI

private lemma typeIPoisson_nilIdealSubmodule_eq (F : Type*) [Field F] (hasIdem : Bool)
    (Z : Type*) [AddCommGroup Z] [Module F Z] :
    nilIdealSubmodule F (TypeIPoisson F hasIdem Z) =
      { carrier := {x | x.idem = 0}
        add_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq, TypeIPoisson.add_idem] at *; simp [ha, hb]
        zero_mem' := rfl
        smul_mem' := fun r {x} hx ↦ by
          simp only [Set.mem_ofPred_eq, TypeIPoisson.smul_idem] at *; simp [hx] } := by
  ext x
  simp only [mem_nilIdealSubmodule_iff, NonAssocAlgebra.isNilpotentElem_iff,
    Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, hxk⟩
    funext i
    cases hasIdem
    · exact Fin.elim0 i
    · have hpow : ∀ n ≥ 1, (NonAssocAlgebra.principalPow x n).idem i = (x.idem i) ^ n := by
        intro n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        clear hn
        induction m with
        | zero => simp
        | succ m ih =>
          rw [NonAssocAlgebra.principalPow_succ x (Nat.succ_le_succ (Nat.zero_le m)),
            TypeIPoisson.mul_idem, Pi.mul_apply, ih, ← pow_succ]
      have hxik : (x.idem i) ^ k = 0 := by
        rw [← hpow k hk, hxk, TypeIPoisson.zero_idem, Pi.zero_apply]
      exact eq_zero_of_pow_eq_zero hxik
  · intro hx0
    refine ⟨2, by omega, ?_⟩
    exact TypeIPoisson.ext (by simp [hx0]) rfl

/-- Isomorphism theorem on the concrete `TypeIPoisson` carrier: `TypeIPoisson F hasIdem₁ Z₁`
and `TypeIPoisson F hasIdem₂ Z₂` are Poisson isomorphic iff `hasIdem₁ = hasIdem₂` and
`Z₁` and `Z₂` have equal `F`-dimension. -/
theorem thm_isomorphism_typeI_concrete (F : Type*) [Field F]
    (hasIdem₁ hasIdem₂ : Bool) (Z₁ : Type w₁) (Z₂ : Type w₂)
    [AddCommGroup Z₁] [Module F Z₁] [AddCommGroup Z₂] [Module F Z₂] :
    (∃ e : TypeIPoisson F hasIdem₁ Z₁ ≃ₙₐ[F] TypeIPoisson F hasIdem₂ Z₂,
      LinearMap.IsNonUnitalPoissonAlgHom (0 : _ →ₗ[F] _ →ₗ[F] _) (0 : _ →ₗ[F] _ →ₗ[F] _)
        e.toNonUnitalAlgHom) ↔
      hasIdem₁ = hasIdem₂ ∧
        Cardinal.lift.{w₂} (Module.rank F Z₁) = Cardinal.lift.{w₁} (Module.rank F Z₂) := by
  constructor
  · rintro ⟨f, _⟩
    have hId_eq : hasIdem₁ = hasIdem₂ := by
      cases hasIdem₁ <;> cases hasIdem₂
      · rfl
      · exfalso
        let e₂ : TypeIPoisson F true Z₂ := ⟨fun _ ↦ 1, 0⟩
        have he₂0 : e₂ ≠ 0 := fun h ↦
          one_ne_zero (congrFun (congrArg TypeIPoisson.idem h) ⟨0, by simp⟩)
        have he₂2 : e₂ * e₂ = e₂ := TypeIPoisson.ext (funext fun _ ↦ mul_one 1) rfl
        have hpre0 : f.symm e₂ ≠ 0 := fun h ↦
          he₂0 (f.symm.injective (h.trans (map_zero f.symm).symm))
        have hpre2 : f.symm e₂ * f.symm e₂ = f.symm e₂ := by rw [← map_mul, he₂2]
        have hsq : f.symm e₂ * f.symm e₂ = 0 :=
          TypeIPoisson.ext (funext fun i ↦ Fin.elim0 i) rfl
        exact hpre0 (hpre2.symm.trans hsq)
      · exfalso
        let e₁ : TypeIPoisson F true Z₁ := ⟨fun _ ↦ 1, 0⟩
        have he₁0 : e₁ ≠ 0 := fun h ↦
          one_ne_zero (congrFun (congrArg TypeIPoisson.idem h) ⟨0, by simp⟩)
        have he₁2 : e₁ * e₁ = e₁ := TypeIPoisson.ext (funext fun _ ↦ mul_one 1) rfl
        have hpre0 : f e₁ ≠ 0 := fun h ↦ he₁0 (f.injective (h.trans (map_zero f).symm))
        have hpre2 : f e₁ * f e₁ = f e₁ := by rw [← map_mul, he₁2]
        have hsq : f e₁ * f e₁ = 0 :=
          TypeIPoisson.ext (funext fun i ↦ Fin.elim0 i) rfl
        exact hpre0 (hpre2.symm.trans hsq)
      · rfl
    have hnil₁ := typeIPoisson_nilIdealSubmodule_eq F hasIdem₁ Z₁
    have hnil₂ := typeIPoisson_nilIdealSubmodule_eq F hasIdem₂ Z₂
    let eZ₁ : Z₁ ≃ₗ[F] nilIdealSubmodule F (TypeIPoisson F hasIdem₁ Z₁) :=
      { toFun := fun z ↦ ⟨⟨0, z⟩, by rw [hnil₁]; rfl⟩
        invFun := fun x ↦ x.1.zeroPart
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          rw [hnil₁] at hx
          exact Subtype.ext (TypeIPoisson.ext hx.symm rfl)
        map_add' := fun _ _ ↦ Subtype.ext (TypeIPoisson.ext (add_zero 0).symm rfl)
        map_smul' := fun r _ ↦ Subtype.ext (TypeIPoisson.ext (smul_zero r).symm rfl) }
    let eZ₂ : nilIdealSubmodule F (TypeIPoisson F hasIdem₂ Z₂) ≃ₗ[F] Z₂ :=
      { toFun := fun x ↦ x.1.zeroPart
        invFun := fun z ↦ ⟨⟨0, z⟩, by rw [hnil₂]; rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rw [hnil₂] at hx
          exact Subtype.ext (TypeIPoisson.ext hx.symm rfl)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let fLin : TypeIPoisson F hasIdem₁ Z₁ ≃ₗ[F] TypeIPoisson F hasIdem₂ Z₂ :=
      { toFun := f, invFun := f.symm, left_inv := f.left_inv, right_inv := f.right_inv,
        map_add' := map_add f, map_smul' := fun r x ↦ map_smul f r x }
    let eN : nilIdealSubmodule F (TypeIPoisson F hasIdem₁ Z₁) ≃ₗ[F]
        nilIdealSubmodule F (TypeIPoisson F hasIdem₂ Z₂) :=
      ((nilIdealSubmodule F _).equivMapOfInjective fLin.toLinearMap fLin.injective).trans
        (LinearEquiv.ofEq _ _ (nonUnitalAlgEquiv_map_nilIdealSubmodule f))
    exact ⟨hId_eq, Module.nonempty_linearEquiv_iff_lift_rank_eq.mp ⟨(eZ₁.trans eN).trans eZ₂⟩⟩
  · rintro ⟨rfl, hrank⟩
    obtain ⟨θ⟩ := Module.nonempty_linearEquiv_iff_lift_rank_eq.mpr hrank
    let fAlg : TypeIPoisson F hasIdem₁ Z₁ ≃ₙₐ[F] TypeIPoisson F hasIdem₁ Z₂ :=
      { toFun := fun x ↦ ⟨x.idem, θ x.zeroPart⟩
        invFun := fun y ↦ ⟨y.idem, θ.symm y.zeroPart⟩
        left_inv := fun x ↦ TypeIPoisson.ext rfl (θ.symm_apply_apply _)
        right_inv := fun y ↦ TypeIPoisson.ext rfl (θ.apply_symm_apply _)
        map_add' := fun x y ↦ TypeIPoisson.ext rfl (map_add θ _ _)
        map_smul' := fun r x ↦ TypeIPoisson.ext rfl (map_smul θ r _)
        map_mul' := fun x y ↦ TypeIPoisson.ext rfl (map_zero θ) }
    exact ⟨fAlg, fun _ _ ↦ map_zero fAlg⟩

end ConcreteTypeI

end Papers.arxiv_2609_13767

end
