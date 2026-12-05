module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet-Hoang Tran, "A divisorial domain with
   non-Pr\"ufer normalization", arXiv:2611.11357 (v1), https://arxiv.org/abs/2611.11357.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.Module.Injective.Envelope.Basic

import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.RingTheory.MatlisDuality.Endomorphism

/-!
# Double Annihilator Property for Square-Zero Extensions of Complete Local Rings

This file proves quotient completeness for adically complete Noetherian local rings and
formalizes Lemma `lem:ann` of Viet-Hoang Tran, *A divisorial domain with non-Prüfer
normalization* (`arXiv:2611.11357v1`).

Specifically, if `B` is a commutative ring, `J` is a square-zero ideal of `B`, and `A = B ⧸ J`
is a complete Noetherian local ring whose injective hull of its residue field is `J`, then `B` is
a local self-injective ring (`B` is an injective hull of its own residue field) and every ideal
`L` of `B` satisfies the double-annihilator identity `L.annihilator.annihilator = L`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11357

open IsLocalRing

universe u

section QuotientCompleteness

/-- A proper quotient of a local ring is local. -/
theorem isLocalRing_quotient {S : Type*} [CommRing S] [IsLocalRing S]
    {I : Ideal S} (hI : I ≠ ⊤) : IsLocalRing (S ⧸ I) :=
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- The quotient of an `m`-adically precomplete local ring by a proper ideal is precomplete
with respect to its maximal ideal. -/
theorem isPrecomplete_quotient {S : Type*} [CommRing S] [IsLocalRing S]
    [IsPrecomplete (maximalIdeal S) S] (I : Ideal S) [IsLocalRing (S ⧸ I)] :
    IsPrecomplete (maximalIdeal (S ⧸ I)) (S ⧸ I) := by
  let π : S →+* S ⧸ I := Ideal.Quotient.mk I
  have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsLocalHom π := IsLocalHom.of_surjective π hπ_surj
  have hm_map : (maximalIdeal S).map π = maximalIdeal (S ⧸ I) := by
    rw [← IsLocalRing.maximalIdeal_comap π]
    exact Ideal.map_comap_of_surjective π hπ_surj _
  refine ⟨fun f hf ↦ ?_⟩
  have hf_step : ∀ n : ℕ, ∃ d : S,
      d ∈ maximalIdeal S ^ n ∧ π d = f (n + 1) - f n := by
    intro n
    have hmem : f (n + 1) - f n ∈ (maximalIdeal (S ⧸ I)) ^ n := by
      have hmn := hf (Nat.le_succ n)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hmn
      simpa [neg_sub] using (maximalIdeal (S ⧸ I) ^ n).neg_mem hmn
    rw [← hm_map, ← Ideal.map_pow] at hmem
    exact (Ideal.mem_map_iff_of_surjective π hπ_surj).mp hmem
  choose d hd_mem hd_eq using hf_step
  obtain ⟨g0, hg0⟩ := hπ_surj (f 0)
  let g : ℕ → S := Nat.rec g0 (fun n gn ↦ gn + d n)
  have hg_proj : ∀ n : ℕ, π (g n) = f n := by
    intro n
    induction n with
    | zero => exact hg0
    | succ n ih =>
      change π (g n + d n) = f (n + 1)
      rw [map_add, ih, hd_eq n, add_sub_cancel]
  have hg_cauchy : ∀ {m n : ℕ}, m ≤ n →
      g m ≡ g n [SMOD (maximalIdeal S ^ m • ⊤ : Submodule S S)] := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : g m ≡ g (m + k) [SMOD (maximalIdeal S ^ m • ⊤ : Submodule S S)] :=
        ih (Nat.le_add_right m k)
      have h2 : g (m + k) ≡ g (m + k + 1) [SMOD (maximalIdeal S ^ m • ⊤ : Submodule S S)] := by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        have hsub : g (m + k) - g (m + k + 1) = -d (m + k) := by
          change g (m + k) - (g (m + k) + d (m + k)) = -d (m + k)
          ring
        rw [hsub]
        exact (maximalIdeal S ^ m).neg_mem
          (Ideal.pow_le_pow_right (Nat.le_add_right m k) (hd_mem (m + k)))
      exact h1.trans h2
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal S) S)
    hg_cauchy
  refine ⟨π L, fun n ↦ ?_⟩
  have hLn := hL n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hLn ⊢
  rw [← hg_proj n, ← map_sub, ← hm_map, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem π hLn

/-- A proper quotient of an adically complete local ring that is Noetherian is adically
complete with respect to its maximal ideal. -/
theorem isAdicComplete_quotient {S : Type*} [CommRing S] [IsLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] (I : Ideal S)
    [IsLocalRing (S ⧸ I)] [IsNoetherianRing (S ⧸ I)] :
    IsAdicComplete (maximalIdeal (S ⧸ I)) (S ⧸ I) where
  toIsHausdorff := IsHausdorff.of_isLocalRing (maximalIdeal (S ⧸ I)) (S ⧸ I)
    (maximalIdeal.isMaximal _).ne_top
  toIsPrecomplete := isPrecomplete_quotient I

end QuotientCompleteness

section SquareZeroLocal

/-- If `J ^ 2 = ⊥` in a commutative ring `B`, then `J` kills `J` as a `B`-module. -/
theorem isTorsionBySet_of_sq_eq_bot {B : Type*} [CommRing B] {J : Ideal B}
    (hJ2 : J ^ 2 = ⊥) : Module.IsTorsionBySet B J J := by
  intro x j
  apply Subtype.ext
  have hmem : (j : B) * (x : B) ∈ J ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul j.2 x.2
  rw [hJ2, Ideal.mem_bot] at hmem
  exact hmem

/-- The natural `(B ⧸ J)`-module structure on a square-zero ideal `J` of `B`. -/
@[instance_reducible]
def quotientModuleOfSquareZero {B : Type*} [CommRing B] {J : Ideal B}
    (hJ2 : J ^ 2 = ⊥) : Module (B ⧸ J) J :=
  (isTorsionBySet_of_sq_eq_bot hJ2).module

/-- The natural `(B ⧸ J)`-module structure on a square-zero ideal `J` satisfies
`IsScalarTower B (B ⧸ J) J`. -/
theorem isScalarTower_quotientModuleOfSquareZero {B : Type*} [CommRing B] {J : Ideal B}
    (hJ2 : J ^ 2 = ⊥) :
    let : Module (B ⧸ J) J := quotientModuleOfSquareZero hJ2
    IsScalarTower B (B ⧸ J) J :=
  (isTorsionBySet_of_sq_eq_bot hJ2).isScalarTower

/-- Scalar multiplication by `Ideal.Quotient.mk J b` in `quotientModuleOfSquareZero` acts by
multiplication by `b` inside `B`. -/
theorem quotientModuleOfSquareZero_smul_mk {B : Type*} [CommRing B] {J : Ideal B}
    (hJ2 : J ^ 2 = ⊥) (b : B) (x : J) :
    let : Module (B ⧸ J) J := quotientModuleOfSquareZero hJ2
    (Ideal.Quotient.mk J b) • x = ⟨b * x.1, Ideal.mul_mem_left J b x.2⟩ := by
  exact (isTorsionBySet_of_sq_eq_bot hJ2).mk_smul b x

/-- If `J ^ 2 = ⊥` in `B` and `B ⧸ J` is local, then `B →+* B ⧸ J` is a local ring
homomorphism. -/
theorem isLocalHom_quotientMk_of_squareZero {B : Type*} [CommRing B] {J : Ideal B}
    (hJ2 : J ^ 2 = ⊥) : IsLocalHom (Ideal.Quotient.mk J) := by
  refine ⟨fun b hb ↦ ?_⟩
  obtain ⟨c', hc⟩ := hb.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  have hc' : Ideal.Quotient.mk J (b * c - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hc, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem] at hc'
  have hsq : (b * c - 1) ^ 2 = 0 := by
    have hmem : (b * c - 1) ^ 2 ∈ J ^ 2 := Ideal.pow_mem_pow hc' 2
    rwa [hJ2, Ideal.mem_bot] at hmem
  have hinv : b * (c * (2 - b * c)) = 1 := by
    calc b * (c * (2 - b * c)) = 1 - (b * c - 1) ^ 2 := by ring
      _ = 1 := by rw [hsq, sub_zero]
  exact IsUnit.of_mul_eq_one (c * (2 - b * c)) hinv

/-- If `J ^ 2 = ⊥` in `B` and `B ⧸ J` is a local ring, then `B` is a local ring. -/
theorem isLocalRing_of_squareZero {B : Type*} [CommRing B] {J : Ideal B}
    (hJ2 : J ^ 2 = ⊥) [IsLocalRing (B ⧸ J)] : IsLocalRing B := by
  have hJ_top : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  have h1 : (1 : B) ∉ J := mt (Ideal.eq_top_iff_one J).mpr hJ_top
  have : Nontrivial B := ⟨⟨1, 0, fun h ↦ h1 (h ▸ J.zero_mem)⟩⟩
  have : IsLocalHom (Ideal.Quotient.mk J) := isLocalHom_quotientMk_of_squareZero hJ2
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun {a b} hab ↦ ?_
  have hab' : IsUnit (Ideal.Quotient.mk J a + Ideal.Quotient.mk J b) := by
    rw [← map_add]
    exact hab.map (Ideal.Quotient.mk J)
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hab').imp
    (fun h ↦ IsLocalHom.map_nonunit (f := Ideal.Quotient.mk J) a h)
    (fun h ↦ IsLocalHom.map_nonunit (f := Ideal.Quotient.mk J) b h)

/-- The maximal ideal of a square-zero extension `B` of a local ring `B ⧸ J` is the preimage
of the maximal ideal of `B ⧸ J`. -/
theorem maximalIdeal_of_squareZero {B : Type*} [CommRing B] {J : Ideal B}
    (hJ2 : J ^ 2 = ⊥) [IsLocalRing (B ⧸ J)] [IsLocalRing B] :
    maximalIdeal B = (maximalIdeal (B ⧸ J)).comap (Ideal.Quotient.mk J) := by
  have : IsLocalHom (Ideal.Quotient.mk J) := isLocalHom_quotientMk_of_squareZero hJ2
  exact (IsLocalRing.maximalIdeal_comap (Ideal.Quotient.mk J)).symm

/-- Any ideal `J` admitting an `IsScalarTower B (B ⧸ J) J` module structure satisfies
`J ^ 2 = ⊥`. -/
theorem sq_eq_bot_of_isScalarTower {B : Type*} [CommRing B] {J : Ideal B}
    [Module (B ⧸ J) J] [IsScalarTower B (B ⧸ J) J] : J ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two, Ideal.mul_le]
  intro a ha b hb
  have hz : a • (⟨b, hb⟩ : J) = 0 := by
    rw [← algebraMap_smul (B ⧸ J) a (⟨b, hb⟩ : J), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
  have h : a * b = ((a • (⟨b, hb⟩ : J) : J) : B) := rfl
  rw [h, hz, ZeroMemClass.coe_zero, Ideal.mem_bot]

end SquareZeroLocal

section DoubleAnnihilator

private theorem injective_torsionBySet {B : Type u} [CommRing B] {J : Ideal B}
    {W : Type u} [AddCommGroup W] [Module B W] [Module.Injective B W] :
    let WJ := Submodule.torsionBySet B W (J : Set B)
    have hWJ : Module.IsTorsionBySet B WJ J := fun x j ↦ Subtype.ext <| by
      simpa using (Submodule.mem_torsionBySet_iff _ _).mp x.2 j
    let : Module (B ⧸ J) WJ := hWJ.module
    Module.Injective (B ⧸ J) WJ := by
  intro WJ hWJ
  let : Module (B ⧸ J) WJ := hWJ.module
  have : IsScalarTower B (B ⧸ J) WJ := hWJ.isScalarTower
  refine ⟨fun {X Y} _ _ _ _ g hg h ↦ ?_⟩
  let : Module B X := Module.compHom X (Ideal.Quotient.mk J)
  let : Module B Y := Module.compHom Y (Ideal.Quotient.mk J)
  have : IsScalarTower B (B ⧸ J) X :=
    ⟨fun b r x ↦ by
      change (Ideal.Quotient.mk J b * r) • x = (Ideal.Quotient.mk J b) • (r • x)
      rw [mul_smul]⟩
  have : IsScalarTower B (B ⧸ J) Y :=
    ⟨fun b r y ↦ by
      change (Ideal.Quotient.mk J b * r) • y = (Ideal.Quotient.mk J b) • (r • y)
      rw [mul_smul]⟩
  let gB : X →ₗ[B] Y := g.restrictScalars B
  have hgB : Function.Injective gB := hg
  let hB : X →ₗ[B] W := WJ.subtype ∘ₗ (h.restrictScalars B : X →ₗ[B] WJ)
  obtain ⟨k, hk⟩ := Module.Injective.extension_property B W X Y gB hgB hB
  have hk_mem : ∀ y : Y, k y ∈ WJ := by
    intro y
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨j, hj⟩
    have hj_zero : (j • y : Y) = 0 := by
      change (Ideal.Quotient.mk J j) • y = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_smul]
    calc j • k y = k (j • y) := (map_smul k j y).symm
      _ = k 0 := by rw [hj_zero]
      _ = 0 := map_zero k
  let k' : Y →ₗ[B ⧸ J] WJ :=
    { toFun := fun y ↦ ⟨k y, hk_mem y⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (k.map_add y₁ y₂)
      map_smul' := fun r y ↦ Subtype.ext <| by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
        change k ((Ideal.Quotient.mk J b) • y) =
          ((Ideal.Quotient.mk J b • ⟨k y, hk_mem y⟩ : WJ) : W)
        have h1 : (Ideal.Quotient.mk J b) • y = b • y := rfl
        rw [h1, map_smul, hWJ.mk_smul]
        rfl }
  refine ⟨k', fun x ↦ Subtype.ext (LinearMap.congr_fun hk x)⟩

private def residueFieldEquivQuotient {B : Type*} [CommRing B] {J : Ideal B}
    [IsLocalRing (B ⧸ J)] [IsLocalRing B] (_hloc : IsLocalHom (Ideal.Quotient.mk J)) :
    ResidueField B ≃ₗ[B] ResidueField (B ⧸ J) :=
  let π : B →+* B ⧸ J := Ideal.Quotient.mk J
  let f : ResidueField B →+* ResidueField (B ⧸ J) := ResidueField.map π
  have hf_bij : Function.Bijective f := by
    refine ⟨f.injective, fun y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨residue B b, ResidueField.map_residue π b⟩
  let e : ResidueField B ≃+* ResidueField (B ⧸ J) := RingEquiv.ofBijective f hf_bij
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun b x ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply, map_mul]
      congr 1 }

/-- Lemma `lem:ann`, first claim: if `J` is a square-zero ideal of `B` such that `A = B ⧸ J` is
complete Noetherian local and `J` is an injective hull of the residue field of `A`, then `B` is
an injective hull of its own residue field (in particular, `B` is self-injective). -/
theorem isInjectiveEnvelope_self_of_squareZero {B : Type u} [CommRing B] {J : Ideal B}
    [Module (B ⧸ J) J] [IsScalarTower B (B ⧸ J) J]
    [IsNoetherianRing (B ⧸ J)] [IsLocalRing (B ⧸ J)]
    [IsAdicComplete (maximalIdeal (B ⧸ J)) (B ⧸ J)]
    (hιJ : ∃ ιJ : ResidueField (B ⧸ J) →ₗ[B ⧸ J] J, TauCeti.IsInjectiveEnvelope ιJ) :
    have := isLocalRing_of_squareZero (sq_eq_bot_of_isScalarTower (B := B) (J := J))
    ∃ ιB : ResidueField B →ₗ[B] B, TauCeti.IsInjectiveEnvelope ιB := by
  have hJ2 : J ^ 2 = ⊥ := sq_eq_bot_of_isScalarTower (B := B) (J := J)
  have : IsLocalRing B := isLocalRing_of_squareZero hJ2
  have hloc : IsLocalHom (Ideal.Quotient.mk J) := isLocalHom_quotientMk_of_squareZero hJ2
  obtain ⟨ιJ, hιJ⟩ := hιJ
  obtain ⟨W, _, _, ιW, hιW⟩ :=
    TauCeti.exists_isInjectiveEnvelope (R := B) (M := ResidueField B)
  have : Module.Injective B W := hιW.moduleInjective
  let WJ := Submodule.torsionBySet B W (J : Set B)
  have hWJ : Module.IsTorsionBySet B WJ J := fun x j ↦ Subtype.ext <| by
    simpa using (Submodule.mem_torsionBySet_iff _ _).mp x.2 j
  let : Module (B ⧸ J) WJ := hWJ.module
  have : IsScalarTower B (B ⧸ J) WJ := hWJ.isScalarTower
  have : Module.Injective (B ⧸ J) WJ := injective_torsionBySet (B := B) (J := J) (W := W)
  let eκ : ResidueField B ≃ₗ[B] ResidueField (B ⧸ J) := residueFieldEquivQuotient hloc
  have hιW_mem : ∀ z : ResidueField (B ⧸ J), ιW (eκ.symm z) ∈ WJ := by
    intro z
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨j, hj⟩
    change (j : B) • ιW (eκ.symm z) = 0
    rw [← map_smul, ← map_smul, ← algebraMap_smul (B ⧸ J) j z,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_smul,
      map_zero, map_zero]
  let ιWJ : ResidueField (B ⧸ J) →ₗ[B ⧸ J] WJ :=
    { toFun := fun z ↦ ⟨ιW (eκ.symm z), hιW_mem z⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (by simp only [map_add]; rfl)
      map_smul' := fun r z ↦ Subtype.ext <| by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
        change ιW (eκ.symm ((Ideal.Quotient.mk J b) • z)) =
          ((Ideal.Quotient.mk J b • ⟨ιW (eκ.symm z), hιW_mem z⟩ : WJ) : W)
        have hbz : (Ideal.Quotient.mk J b) • z = b • z := by
          rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
        rw [hbz, map_smul, map_smul, hWJ.mk_smul]
        rfl }
  have hιWJ_inj : Function.Injective ιWJ := by
    intro z₁ z₂ hz
    exact eκ.symm.injective (hιW.injective (congrArg Subtype.val hz))
  have hιWJ_ess : TauCeti.IsEssential (LinearMap.range ιWJ) := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro x hx
    have hxW : (x : W) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    obtain ⟨b, hb_mem, hb_ne⟩ :=
      (TauCeti.isEssential_iff_forall_exists_smul.mp hιW.isEssential_range) (x : W) hxW
    obtain ⟨u, hu⟩ := hb_mem
    refine ⟨Ideal.Quotient.mk J b, ⟨eκ u, Subtype.ext ?_⟩, ?_⟩
    · change ιW (eκ.symm (eκ u)) = ((Ideal.Quotient.mk J b • x : WJ) : W)
      rw [LinearEquiv.symm_apply_apply, hWJ.mk_smul]
      exact hu
    · intro h0
      apply hb_ne
      have := congrArg Subtype.val h0
      rw [hWJ.mk_smul] at this
      exact this
  have hιWJ : TauCeti.IsInjectiveEnvelope ιWJ :=
    ⟨inferInstance, hιWJ_inj, hιWJ_ess⟩
  obtain ⟨θ, _⟩ := TauCeti.IsInjectiveEnvelope.exists_linearEquiv hιJ hιWJ
  let θB : J ≃ₗ[B] WJ := θ.restrictScalars B
  obtain ⟨f, hf⟩ := Module.Injective.extension_property B W J B J.subtype
    Subtype.coe_injective (WJ.subtype ∘ₗ θB.toLinearMap)
  have hf_sub : ∀ j : J, f j.1 = (θ j : W) := fun j ↦ LinearMap.congr_fun hf j
  have hA_faithful : ∀ a : B ⧸ J, (∀ j : J, a • j = 0) → a = 0 := by
    intro a ha
    have hend : hιJ.adicCompletionEquivEnd
        (AdicCompletion.of (maximalIdeal (B ⧸ J)) (B ⧸ J) a) = 0 := by
      refine LinearMap.ext fun j ↦ ?_
      rw [hιJ.adicCompletionEquivEnd_of]
      exact ha j
    have hof : AdicCompletion.of (maximalIdeal (B ⧸ J)) (B ⧸ J) a = 0 :=
      hιJ.adicCompletionEquivEnd.injective (hend.trans (map_zero _).symm)
    have hof_inj :=
      (AdicCompletion.of_bijective (maximalIdeal (B ⧸ J)) (B ⧸ J)).injective
    exact hof_inj (hof.trans (map_zero _).symm)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have hbJ : b ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      refine hA_faithful (Ideal.Quotient.mk J b) fun j ↦ θ.injective <| Subtype.ext ?_
      change (θ ((Ideal.Quotient.mk J b) • j) : W) = (θ 0 : W)
      rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
      have hbj : (b • j : J).1 = j.1 * b := mul_comm b j.1
      rw [← hf_sub (b • j), hbj, ← smul_eq_mul, map_smul, hb, smul_zero, map_zero,
        ZeroMemClass.coe_zero]
    have hθ0 : θ ⟨b, hbJ⟩ = θ 0 := by
      apply Subtype.ext
      rw [← hf_sub ⟨b, hbJ⟩, hb, map_zero, ZeroMemClass.coe_zero]
    exact congrArg Subtype.val (θ.injective hθ0)
  have hf_surj : Function.Surjective f := by
    intro w
    have hw_mem : ∀ j : J, j.1 • w ∈ WJ := by
      intro j
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨k, hk⟩
      have hkj : k * j.1 = 0 := by
        have hmem : k * j.1 ∈ J ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hk j.2
        rwa [hJ2, Ideal.mem_bot] at hmem
      rw [smul_smul, hkj, zero_smul]
    let ψ : J →ₗ[B ⧸ J] WJ :=
      { toFun := fun j ↦ ⟨j.1 • w, hw_mem j⟩
        map_add' := fun j₁ j₂ ↦ Subtype.ext (add_smul j₁.1 j₂.1 w)
        map_smul' := fun r j ↦ Subtype.ext <| by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
          change (((Ideal.Quotient.mk J b) • j : J) : B) • w =
            ((Ideal.Quotient.mk J b • ⟨j.1 • w, hw_mem j⟩ : WJ) : W)
          have hbj : (Ideal.Quotient.mk J b) • j = b • j := by
            rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
          rw [hbj, hWJ.mk_smul]
          change (b * j.1) • w = b • (j.1 • w)
          rw [mul_smul] }
    let φ : Module.End (B ⧸ J) J := θ.symm.toLinearMap ∘ₗ ψ
    obtain ⟨a, ha⟩ := hιJ.exists_eq_smul_id φ
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hdiff : w - f b ∈ WJ := by
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨j, hj⟩
      have h1 : j • f b = j • w := by
        calc j • f b = f (j * b) := (map_smul f j b).symm
          _ = f (b * j) := by rw [mul_comm]
          _ = f (((Ideal.Quotient.mk J b • ⟨j, hj⟩ : J) : B)) := by
            rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]; rfl
          _ = (θ ((Ideal.Quotient.mk J b) • ⟨j, hj⟩) : W) := hf_sub _
          _ = (θ (φ ⟨j, hj⟩) : W) := by rw [ha]; rfl
          _ = (ψ ⟨j, hj⟩ : W) := congrArg Subtype.val (θ.apply_symm_apply _)
          _ = j • w := rfl
      rw [smul_sub, h1, sub_self]
    let j₁ : J := θ.symm ⟨w - f b, hdiff⟩
    refine ⟨b + j₁.1, ?_⟩
    rw [map_add, hf_sub j₁]
    change f b + (θ (θ.symm ⟨w - f b, hdiff⟩) : W) = w
    rw [θ.apply_symm_apply]
    exact add_sub_cancel (f b) w
  let e : B ≃ₗ[B] W := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨e.symm.toLinearMap ∘ₗ ιW, ?_⟩
  have hBB : Module.Injective B B :=
    Module.Injective.of_leftInverse hιW.moduleInjective e.toLinearMap e.symm.toLinearMap
      e.left_inv
  have hinj : Function.Injective (e.symm.toLinearMap ∘ₗ ιW) :=
    e.symm.injective.comp hιW.injective
  have hess : TauCeti.IsEssential (LinearMap.range (e.symm.toLinearMap ∘ₗ ιW)) := by
    rw [LinearMap.range_comp, TauCeti.isEssential_map_equiv_iff e.symm]
    exact hιW.isEssential_range
  exact ⟨hBB, hinj, hess⟩

/-- Convenience version of `isInjectiveEnvelope_self_of_squareZero` using the canonical
`quotientModuleOfSquareZero` instance from `hJ2 : J ^ 2 = ⊥`. -/
theorem isInjectiveEnvelope_self_of_squareZero_of_sq_eq_bot {B : Type u} [CommRing B]
    {J : Ideal B} (hJ2 : J ^ 2 = ⊥) [IsNoetherianRing (B ⧸ J)] [IsLocalRing (B ⧸ J)]
    [IsAdicComplete (maximalIdeal (B ⧸ J)) (B ⧸ J)]
    (hιJ : let : Module (B ⧸ J) J := quotientModuleOfSquareZero hJ2
      ∃ ιJ : ResidueField (B ⧸ J) →ₗ[B ⧸ J] J, TauCeti.IsInjectiveEnvelope ιJ) :
    have := isLocalRing_of_squareZero hJ2
    ∃ ιB : ResidueField B →ₗ[B] B, TauCeti.IsInjectiveEnvelope ιB := by
  let : Module (B ⧸ J) J := quotientModuleOfSquareZero hJ2
  have := isScalarTower_quotientModuleOfSquareZero hJ2
  exact isInjectiveEnvelope_self_of_squareZero hιJ

/-- Every ideal of a local ring `B` that is an injective hull of its residue field satisfies
the double-annihilator identity `L.annihilator.annihilator = L`. -/
theorem annihilator_annihilator_eq_of_isInjectiveEnvelope_self {B : Type u} [CommRing B]
    [IsLocalRing B]
    (hιB : ∃ ιB : ResidueField B →ₗ[B] B, TauCeti.IsInjectiveEnvelope ιB)
    (L : Ideal B) : L.annihilator.annihilator = L := by
  obtain ⟨ιB, hιB⟩ := hιB
  have : Module.Injective B B := hιB.moduleInjective
  refine le_antisymm (fun b hb ↦ by_contra fun hbL ↦ ?_) (fun b hb ↦ ?_)
  · let q : B ⧸ L := Ideal.Quotient.mk L b
    have hq : q ≠ 0 := fun h0 ↦ hbL (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    let σ : B →ₗ[B] (B ⧸ L) := LinearMap.toSpanSingleton B (B ⧸ L) q
    have hker_top : LinearMap.ker σ ≠ ⊤ := by
      intro htop
      apply hq
      have h1 : (1 : B) ∈ LinearMap.ker σ := htop ▸ Submodule.mem_top
      simpa [σ] using h1
    have hker_le : LinearMap.ker σ ≤ maximalIdeal B :=
      IsLocalRing.le_maximalIdeal hker_top
    let res : B →ₗ[B] ResidueField B := Algebra.linearMap B (ResidueField B)
    have hres_ker : LinearMap.ker σ ≤ LinearMap.ker res := by
      intro x hx
      rw [LinearMap.mem_ker]
      change algebraMap B (ResidueField B) x = 0
      rw [ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]
      exact hker_le hx
    let ψ : LinearMap.range σ →ₗ[B] ResidueField B :=
      (LinearMap.ker σ).liftQ res hres_ker ∘ₗ σ.quotKerEquivRange.symm.toLinearMap
    let q_mem : q ∈ LinearMap.range σ := ⟨1, by simp [σ]⟩
    have hψ_q : ψ ⟨q, q_mem⟩ = 1 := by
      have h1 : σ.quotKerEquivRange (Submodule.Quotient.mk 1) = ⟨q, q_mem⟩ :=
        Subtype.ext (by rw [LinearMap.quotKerEquivRange_apply_mk]; simp [σ])
      change (LinearMap.ker σ).liftQ res hres_ker (σ.quotKerEquivRange.symm ⟨q, q_mem⟩) = 1
      rw [← h1, LinearEquiv.symm_apply_apply]
      change algebraMap B (ResidueField B) 1 = 1
      exact map_one _
    obtain ⟨h, hh⟩ := Module.Injective.extension_property B B (LinearMap.range σ) (B ⧸ L)
      (LinearMap.range σ).subtype Subtype.coe_injective (ιB ∘ₗ ψ)
    let a : B := h 1
    have haL : a ∈ L.annihilator := by
      rw [Submodule.mem_annihilator]
      intro l hl
      change a * l = 0
      rw [mul_comm, ← smul_eq_mul]
      change l • h 1 = 0
      rw [← map_smul]
      have hl1 : l • (1 : B ⧸ L) = 0 := by
        rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem.mpr hl]
      rw [hl1, map_zero]
    have hab_ne : a * b ≠ 0 := by
      rw [mul_comm, ← smul_eq_mul]
      change b • h 1 ≠ 0
      rw [← map_smul]
      have hb1 : b • (1 : B ⧸ L) = q := by
        rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
      rw [hb1]
      have hhq : h q = ιB (ψ ⟨q, q_mem⟩) :=
        LinearMap.congr_fun hh ⟨q, q_mem⟩
      rw [hhq, hψ_q]
      intro h0
      exact one_ne_zero (hιB.injective (h0.trans (map_zero ιB).symm))
    have hba : a * b = 0 := by
      rw [mul_comm, ← smul_eq_mul]
      exact Submodule.mem_annihilator.mp hb a haL
    exact hab_ne hba
  · rw [Submodule.mem_annihilator]
    intro a ha
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
    exact Submodule.mem_annihilator.mp ha b hb

/-- Lemma `lem:ann`, second claim: under the square-zero local hypotheses, every ideal `L` of `B`
satisfies `L.annihilator.annihilator = L`. -/
theorem annihilator_annihilator_eq_of_squareZero {B : Type u} [CommRing B] {J : Ideal B}
    [Module (B ⧸ J) J] [IsScalarTower B (B ⧸ J) J]
    [IsNoetherianRing (B ⧸ J)] [IsLocalRing (B ⧸ J)]
    [IsAdicComplete (maximalIdeal (B ⧸ J)) (B ⧸ J)]
    (hιJ : ∃ ιJ : ResidueField (B ⧸ J) →ₗ[B ⧸ J] J, TauCeti.IsInjectiveEnvelope ιJ)
    (L : Ideal B) : L.annihilator.annihilator = L := by
  have hJ2 : J ^ 2 = ⊥ := sq_eq_bot_of_isScalarTower (B := B) (J := J)
  have := isLocalRing_of_squareZero hJ2
  exact annihilator_annihilator_eq_of_isInjectiveEnvelope_self
    (isInjectiveEnvelope_self_of_squareZero hιJ) L

/-- Convenience version of `annihilator_annihilator_eq_of_squareZero` using
`quotientModuleOfSquareZero` from `hJ2 : J ^ 2 = ⊥`. -/
theorem annihilator_annihilator_eq_of_squareZero_of_sq_eq_bot {B : Type u} [CommRing B]
    {J : Ideal B} (hJ2 : J ^ 2 = ⊥) [IsNoetherianRing (B ⧸ J)] [IsLocalRing (B ⧸ J)]
    [IsAdicComplete (maximalIdeal (B ⧸ J)) (B ⧸ J)]
    (hιJ : let : Module (B ⧸ J) J := quotientModuleOfSquareZero hJ2
      ∃ ιJ : ResidueField (B ⧸ J) →ₗ[B ⧸ J] J, TauCeti.IsInjectiveEnvelope ιJ)
    (L : Ideal B) : L.annihilator.annihilator = L := by
  let : Module (B ⧸ J) J := quotientModuleOfSquareZero hJ2
  have := isScalarTower_quotientModuleOfSquareZero hJ2
  exact annihilator_annihilator_eq_of_squareZero hιJ L

/-- Link between ideal colon `(⊥ : Ideal B).colon (L : Set B)` and `L.annihilator`. -/
theorem bot_colon_eq_annihilator {B : Type*} [CommRing B] (L : Ideal B) :
    (⊥ : Ideal B).colon (L : Set B) = L.annihilator := by
  ext r
  simp [Submodule.mem_annihilator, smul_eq_mul]

/-- Double-annihilator identity expressed via `Ideal.colon`. -/
theorem colon_colon_eq_of_squareZero {B : Type u} [CommRing B] {J : Ideal B}
    [Module (B ⧸ J) J] [IsScalarTower B (B ⧸ J) J]
    [IsNoetherianRing (B ⧸ J)] [IsLocalRing (B ⧸ J)]
    [IsAdicComplete (maximalIdeal (B ⧸ J)) (B ⧸ J)]
    (hιJ : ∃ ιJ : ResidueField (B ⧸ J) →ₗ[B ⧸ J] J, TauCeti.IsInjectiveEnvelope ιJ)
    (L : Ideal B) :
    (⊥ : Ideal B).colon (((⊥ : Ideal B).colon (L : Set B)) : Set B) = L := by
  rw [bot_colon_eq_annihilator, bot_colon_eq_annihilator]
  exact annihilator_annihilator_eq_of_squareZero hιJ L

end DoubleAnnihilator

end Papers.arxiv_2611_11357
