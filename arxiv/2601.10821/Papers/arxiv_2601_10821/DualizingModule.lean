module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Universality results for
   random matrices over finite local rings", arXiv:2601.10821 (v2),
   https://arxiv.org/abs/2601.10821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10821.FourierModules
public import PaperLib.RingTheory.Gorenstein.CanonicalModule
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Nakayama

/-!
# Dualizing Modules, Submodules $\omega_I$, and Classification of Fourier Modules over $R$

Formalizes the dualizing module $\omega$ (`Module.IsCanonicalModule R ω`,
`TauCeti.MatlisDual`), submodules $\omega_I$ with
Properties (A)–(F), classification of finite Fourier modules over $R$, $R^\times$-orbits
$\mathrm{Hom}_R(M, \omega) / R^\times$, `counterexample_iso_range_not_unit_smul`, and
$\dim_{\mathbb{R}} V(\omega_I, 0) = |(R / I)^\times|$.

## Source correspondence

- `fouriermodulesoverr.tex` (`thm:mainfouriercharacterization`)
- `propertiesofomegai.tex` (Properties (A)–(F), `lem:chieqclass`,
  `counterexample_iso_range_not_unit_smul`, and $\dim V(\omega_I, 0) = |(R/I)^\times|$)

## Formalization notes

- `propertiesofomegai.tex` (lines 34–38, 53–57): $\mathrm{im}(\chi) \cong \mathrm{im}(\chi')$
  does not imply $\chi' = r \chi$ ($r \in R^\times$); the intended relation is
  $\ker(\chi) = \ker(\chi')$. Counterexample: `counterexample_iso_range_not_unit_smul`.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2601_10821

section CardinalityAndLength

private lemma equiv_quotient_prod_submodule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Nonempty (M ≃ (M ⧸ N) × N) := by
  let s : M ⧸ N → M := Function.surjInv (Submodule.mkQ_surjective N)
  have hs : ∀ q : M ⧸ N, N.mkQ (s q) = q := Function.surjInv_eq (Submodule.mkQ_surjective N)
  refine ⟨{
    toFun := fun x ↦ (N.mkQ x, ⟨x - s (N.mkQ x), by
      rw [← Submodule.Quotient.mk_eq_zero N, ← Submodule.mkQ_apply, map_sub, hs, sub_self]⟩)
    invFun := fun p ↦ s p.1 + p.2.1
    left_inv := fun x ↦ by simp
    right_inv := fun ⟨q, ⟨n, hn⟩⟩ ↦ by
      have hq : N.mkQ (s q + n) = q := by
        rw [map_add, hs, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hn, add_zero]
      exact Prod.ext hq (Subtype.ext (by simp [hq])) }⟩

private lemma finite_and_natCard_eq_pow_length_of_isFiniteLength {R M : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] [AddCommGroup M] [Module R M] (hM : IsFiniteLength R M) :
    Finite M ∧
      Nat.card M = Nat.card (IsLocalRing.ResidueField R) ^ (Module.length R M).toNat := by
  induction hM with
  | @of_subsingleton N _ _ _ =>
    have _ : Unique N := uniqueOfSubsingleton 0
    exact ⟨inferInstance, by rw [Nat.card_unique, Module.length_eq_zero, ENat.toNat_zero, pow_zero]⟩
  | @of_simple_quotient M _ _ N _ _ ih =>
    rcases ih with ⟨_, hcardN⟩
    obtain ⟨e⟩ := IsLocalRing.nonempty_linearEquiv_quotient_maximalIdeal_of_isSimpleModule R (M ⧸ N)
    have _ : Finite (IsLocalRing.ResidueField R) :=
      Finite.of_surjective _ IsLocalRing.residue_surjective
    have _ : Finite (M ⧸ N) := Finite.of_equiv (IsLocalRing.ResidueField R) e.symm.toEquiv
    obtain ⟨eM⟩ := equiv_quotient_prod_submodule N
    have hlen : Module.length R M = Module.length R N + 1 := by
      rw [← Submodule.length_add_length_quotient N, Module.length_eq_one R (M ⧸ N)]
    have hN_ne : Module.length R N ≠ ⊤ := Module.length_ne_top_iff.mpr
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
    have htoNat : (Module.length R M).toNat = (Module.length R N).toNat + 1 := by
      rw [hlen, ENat.toNat_add hN_ne (by simp), ENat.toNat_one]
    have hk_eq : Nat.card (R ⧸ IsLocalRing.maximalIdeal R) =
        Nat.card (IsLocalRing.ResidueField R) := rfl
    refine ⟨Finite.of_equiv ((M ⧸ N) × N) eM.symm, ?_⟩
    rw [Nat.card_congr eM, Nat.card_prod, Nat.card_congr e.toEquiv, hk_eq, hcardN, htoNat,
      pow_succ']

variable {R ω M : Type*} [CommRing R] [IsLocalRing R] [Finite R]
  [AddCommGroup ω] [Module R ω] [AddCommGroup M] [Module R M]

/-- Cardinality-length identity $|M| = |k|^{\ell_R(M)}$ over a finite local ring $R$. -/
theorem natCard_eq_pow_length [Finite M] :
    Nat.card M = Nat.card (IsLocalRing.ResidueField R) ^ (Module.length R M).toNat :=
  (finite_and_natCard_eq_pow_length_of_isFiniteLength
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)).2

/-- Every canonical module over a finite local commutative ring `R` is finite. -/
theorem finite_of_isCanonicalModule (hω : Module.IsCanonicalModule R ω) : Finite ω :=
  (finite_and_natCard_eq_pow_length_of_isFiniteLength hω.isFiniteLength).1

/-- Matlis duality preserves cardinality on finite modules over a finite local ring `R`. -/
theorem natCard_matlisDual_eq (hω : Module.IsCanonicalModule R ω) [Finite M] :
    Nat.card (TauCeti.MatlisDual R ω M) = Nat.card M := by
  have _ : Finite ω := finite_of_isCanonicalModule hω
  have _ : Finite (M →ₗ[R] ω) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Finite (TauCeti.MatlisDual R ω M) :=
    Finite.of_equiv (M →ₗ[R] ω) (TauCeti.MatlisDual.equivLinearMap R ω M).symm.toEquiv
  have _ : Module.Finite R M := Module.Finite.of_finite
  rw [natCard_eq_pow_length (R := R) (M := TauCeti.MatlisDual R ω M),
    natCard_eq_pow_length (R := R) (M := M), hω.length_matlisDual_eq]

/-- Over a finite local ring `R` with canonical module `ω`, `|Hom_R(M, ω)| = |M|`. -/
theorem natCard_linearMap_dualizing_eq (hω : Module.IsCanonicalModule R ω) [Finite M] :
    Nat.card (M →ₗ[R] ω) = Nat.card M := by
  rw [← Nat.card_congr (TauCeti.MatlisDual.equivLinearMap R ω M).toEquiv]
  exact natCard_matlisDual_eq hω

end CardinalityAndLength

section DualizingSubmodules

/-- The dualizing submodule $\omega_I = \omega[I] \cong \mathrm{Hom}_R(R / I, \omega)$. -/
abbrev dualizingSubmodule (R ω : Type*) [CommRing R] [AddCommGroup ω] [Module R ω]
    (I : Ideal R) : Submodule R ω := Submodule.torsionBySet R ω I
lemma dualizingSubmodule_def (R ω : Type*) [CommRing R] [AddCommGroup ω] [Module R ω]
    (I : Ideal R) : dualizingSubmodule R ω I = Submodule.torsionBySet R ω I := rfl
@[grind =] lemma mem_dualizingSubmodule_iff {R ω : Type*} [CommRing R] [AddCommGroup ω]
    [Module R ω] {I : Ideal R} {x : ω} :
    x ∈ dualizingSubmodule R ω I ↔ ∀ a ∈ I, a • x = 0 := by
  rw [dualizingSubmodule_def, ← Ideal.socle_eq_torsionBySet, Ideal.mem_socle_iff]

/-- Canonical $R$-linear equivalence $\mathrm{Hom}_R(R / I, \omega) \simeq_R \omega_I$. -/
noncomputable def dualizingSubmoduleEquiv (R ω : Type*) [CommRing R] [AddCommGroup ω] [Module R ω]
    (I : Ideal R) : (R ⧸ I →ₗ[R] ω) ≃ₗ[R] dualizingSubmodule R ω I :=
  (TauCeti.MatlisDual.equivLinearMap R ω (R ⧸ I)).symm.trans
    ((TauCeti.MatlisDual.quotientLinearEquivTorsionBySet ω I).restrictScalars R)
@[simp, grind =] lemma coe_dualizingSubmoduleEquiv_apply {R ω : Type*} [CommRing R]
    [AddCommGroup ω] [Module R ω] (I : Ideal R) (f : R ⧸ I →ₗ[R] ω) :
    (dualizingSubmoduleEquiv R ω I f : ω) = f 1 := by simp [dualizingSubmoduleEquiv]
@[simp, grind =] lemma dualizingSubmoduleEquiv_symm_apply_mk {R ω : Type*} [CommRing R]
    [AddCommGroup ω] [Module R ω] (I : Ideal R) (u : dualizingSubmodule R ω I) (r : R) :
    (dualizingSubmoduleEquiv R ω I).symm u (Ideal.Quotient.mk I r) = r • (u : ω) := by
  simp [dualizingSubmoduleEquiv]

section Properties

variable {R ω : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup ω] [Module R ω]

/-- Property (B) (`propertiesofomegai.tex`): the annihilator of $\omega_I$ in $R$ is $I$. -/
theorem annihilator_dualizingSubmodule [IsArtinianRing R]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R) :
    (dualizingSubmodule R ω I).annihilator = I := hω.annihilator_torsionBySet_eq I

/-- Every submodule $N \le \omega$ equals $\omega_{\mathrm{ann}(N)}$. -/
theorem dualizingSubmodule_annihilator_eq [IsArtinianRing R]
    (hω : Module.IsCanonicalModule R ω) (N : Submodule R ω) :
    dualizingSubmodule R ω N.annihilator = N := hω.torsionBySet_annihilator_eq N

/-- Property (A) (`propertiesofomegai.tex`): $I \mapsto \omega_I$ is an inclusion-reversing
bijection between ideals of $R$ and submodules of $\omega$. -/
noncomputable def dualizingSubmoduleOrderIso [IsArtinianRing R]
    (hω : Module.IsCanonicalModule R ω) : Ideal R ≃o (Submodule R ω)ᵒᵈ where
  toFun I := OrderDual.toDual (dualizingSubmodule R ω I)
  invFun N := (OrderDual.ofDual N).annihilator
  left_inv I := annihilator_dualizingSubmodule hω I
  right_inv N := by
    change OrderDual.toDual (dualizingSubmodule R ω (OrderDual.ofDual N).annihilator) = N
    rw [dualizingSubmodule_annihilator_eq hω]; exact OrderDual.toDual_ofDual N
  map_rel_iff' {I J} := by
    change dualizingSubmodule R ω J ≤ dualizingSubmodule R ω I ↔ I ≤ J
    refine ⟨fun hle r hr ↦ ?_, fun hle x hx ↦ ?_⟩
    · rw [← annihilator_dualizingSubmodule hω J, Submodule.mem_annihilator]
      rw [← annihilator_dualizingSubmodule hω I, Submodule.mem_annihilator] at hr
      exact fun x hx ↦ hr x (hle hx)
    · rw [mem_dualizingSubmodule_iff] at hx ⊢; exact fun a ha ↦ hx a (hle ha)

@[simp, grind =] lemma dualizingSubmoduleOrderIso_apply [IsArtinianRing R]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R) :
    dualizingSubmoduleOrderIso hω I = OrderDual.toDual (dualizingSubmodule R ω I) := rfl
@[simp, grind =] lemma dualizingSubmoduleOrderIso_symm_apply [IsArtinianRing R]
    (hω : Module.IsCanonicalModule R ω) (N : (Submodule R ω)ᵒᵈ) :
    (dualizingSubmoduleOrderIso hω).symm N = (OrderDual.ofDual N).annihilator := rfl

/-- Property (C) (`propertiesofomegai.tex`): $|\omega_I| = |R / I|$. -/
theorem natCard_dualizingSubmodule [Finite R]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R) :
    Nat.card (dualizingSubmodule R ω I) = Nat.card (R ⧸ I) := by
  have _ : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  rw [← Nat.card_congr (dualizingSubmoduleEquiv R ω I).toEquiv]
  exact natCard_linearMap_dualizing_eq hω

/-- Over a local ring $R$, the quotient map $R^\times \to (R / I)^\times$ is surjective. -/
lemma exists_unit_mk_eq (I : Ideal R) (v : (R ⧸ I)ˣ) :
    ∃ u : Rˣ, Units.map (Ideal.Quotient.mk I).toMonoidHom u = v := by
  by_cases hI : I = ⊤
  · subst hI
    have _ : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact ⟨1, Units.ext (Subsingleton.elim _ _)⟩
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective v.1
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (v⁻¹ : (R ⧸ I)ˣ).1
    have hrs : Ideal.Quotient.mk I (r * s) = 1 := by rw [map_mul, hr, hs, Units.mul_inv]
    have hmemM : 1 - r * s ∈ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hI <| by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hrs, sub_self]
    have hr_notM : r ∉ IsLocalRing.maximalIdeal R := fun hrM ↦ by
      have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        simpa only [sub_add_cancel] using Ideal.add_mem _ hmemM (Ideal.mul_mem_right s _ hrM)
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact ⟨(IsLocalRing.notMem_maximalIdeal.mp hr_notM).unit, Units.ext (by simpa using hr)⟩

/-- Property (D) (`propertiesofomegai.tex`): $R / I \simeq \mathrm{End}_R(\omega_I)$. -/
noncomputable def quotientRingEquivEndDualizingSubmodule [IsArtinianRing R]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R) :
    (R ⧸ I) ≃+* Module.End R (dualizingSubmodule R ω I) := by
  let φ : R →+* Module.End R (dualizingSubmodule R ω I) :=
    algebraMap R (Module.End R (dualizingSubmodule R ω I))
  have hle : I ≤ RingHom.ker φ := fun r hr ↦ by
    rw [RingHom.mem_ker]; ext u; exact (mem_dualizingSubmodule_iff.mp u.2) r hr
  let ψ : (R ⧸ I) →+* Module.End R (dualizingSubmodule R ω I) := Ideal.Quotient.lift I φ hle
  refine RingEquiv.ofBijective ψ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, ← annihilator_dualizingSubmodule hω I,
      Submodule.mem_annihilator]
    intro u hu; exact congrArg Subtype.val (by rw [hq]; rfl : ψ (Ideal.Quotient.mk I r) ⟨u, hu⟩ = 0)
  · intro g
    obtain ⟨G, hG⟩ := hω.baer.extension_property (dualizingSubmodule R ω I).subtype
      (Submodule.subtype_injective _) ((dualizingSubmodule R ω I).subtype ∘ₗ g)
    obtain ⟨r, hr⟩ := hω.lsmul_bijective.2 G
    refine ⟨Ideal.Quotient.mk I r, ?_⟩
    ext u; exact (DFunLike.congr_fun hr u.1).trans (DFunLike.congr_fun hG u)

@[simp, grind =] lemma quotientRingEquivEndDualizingSubmodule_apply_mk [IsArtinianRing R]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R) (r : R) (u : dualizingSubmodule R ω I) :
    quotientRingEquivEndDualizingSubmodule hω I (Ideal.Quotient.mk I r) u = r • u := rfl

/-- Every $R$-linear endomorphism of $\omega_I$ is scalar multiplication by some $r \in R$. -/
theorem exists_smul_eq_of_linearMap_dualizingSubmodule [IsArtinianRing R]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R)
    (g : dualizingSubmodule R ω I →ₗ[R] dualizingSubmodule R ω I) :
    ∃ r : R, ∀ u : dualizingSubmodule R ω I, g u = r • u := by
  obtain ⟨q, hq⟩ := (quotientRingEquivEndDualizingSubmodule hω I).surjective g
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨r, fun u ↦ by rw [← hq, quotientRingEquivEndDualizingSubmodule_apply_mk]⟩

/-- Every $R$-linear automorphism of $\omega_I$ is scalar multiplication by a $u \in R^\times$. -/
theorem exists_unit_smul_eq_of_linearEquiv_dualizingSubmodule [IsArtinianRing R]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R)
    (g : dualizingSubmodule R ω I ≃ₗ[R] dualizingSubmodule R ω I) :
    ∃ u : Rˣ, ∀ x : dualizingSubmodule R ω I, g x = (u : R) • x := by
  let e := quotientRingEquivEndDualizingSubmodule hω I
  let gUnit : (Module.End R (dualizingSubmodule R ω I))ˣ :=
    ⟨g.toLinearMap, g.symm.toLinearMap, by ext x; simp, by ext x; simp⟩
  let v : (R ⧸ I)ˣ := Units.map e.symm.toRingHom.toMonoidHom gUnit
  obtain ⟨u, hu⟩ := exists_unit_mk_eq I v
  refine ⟨u, fun x ↦ ?_⟩
  have hmk : Ideal.Quotient.mk I (u : R) = v.1 := congrArg Units.val hu
  have hev : e v.1 = g.toLinearMap := e.apply_symm_apply g.toLinearMap
  have hgx : e (Ideal.Quotient.mk I (u : R)) x = g x := by rw [hmk, hev]; rfl
  exact hgx.symm.trans (quotientRingEquivEndDualizingSubmodule_apply_mk hω I (u : R) x)

/-- For any proper ideal $I \ne \top$ of a local ring $R$, $R / I$ is local. -/
lemma isLocalRing_quotient_of_ne_top {I : Ideal R} (hI : I ≠ ⊤) : IsLocalRing (R ⧸ I) :=
  have _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- Property (E) (`propertiesofomegai.tex`): $\omega_I$ is a canonical module over $R / I$. -/
theorem isCanonicalModule_dualizingSubmodule [IsArtinianRing R]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R) [IsLocalRing (R ⧸ I)] :
    Module.IsCanonicalModule (R ⧸ I) (dualizingSubmodule R ω I) := hω.torsionBySet_of_quotient I

/-- Property (F) (`propertiesofomegai.tex`): $\omega_I \simeq_R \omega_J \implies I = J$. -/
theorem dualizingSubmodule_eq_of_linearEquiv [IsArtinianRing R]
    (hω : Module.IsCanonicalModule R ω) {I J : Ideal R}
    (he : Nonempty (dualizingSubmodule R ω I ≃ₗ[R] dualizingSubmodule R ω J)) : I = J := by
  obtain ⟨e⟩ := he
  rw [← annihilator_dualizingSubmodule hω I, ← annihilator_dualizingSubmodule hω J]
  ext r; simp only [Submodule.mem_annihilator]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa [map_smul, map_zero] using congrArg (fun z ↦ (e z : ω))
      (Subtype.ext (h _ (e.symm ⟨x, hx⟩).2) : r • e.symm ⟨x, hx⟩ = 0)
  · simpa [map_smul, map_zero] using congrArg (fun z ↦ (e.symm z : ω))
      (Subtype.ext (h _ (e ⟨x, hx⟩).2) : r • e ⟨x, hx⟩ = 0)

end Properties

end DualizingSubmodules

section FourierModuleClassification

/-- Every canonical module $\omega$ over a finite local ring $R$ is a Fourier module. -/
theorem isFourierModule_of_isCanonicalModule {R ω : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup ω] [Module R ω] (hω : Module.IsCanonicalModule R ω) : IsFourierModule R ω := by
  have _ : Finite ω := finite_of_isCanonicalModule hω
  have _ : IsArtinian R ω := hω.isArtinian
  have hsimple := hω.isSimpleModule_socle
  refine isFourierModule_of_unique_minimal_submodule
    ⟨(IsLocalRing.maximalIdeal R).socle ω, ?_, fun N hN ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := hω.nontrivial_socle
    intro hbot
    exact hxy (Subtype.ext ((by simpa [hbot] using x.2 : x.1 = 0).trans
      (by simpa [hbot] using y.2 : y.1 = 0).symm))
  · have hatom : IsAtom ((IsLocalRing.maximalIdeal R).socle ω) :=
      isSimpleModule_iff_isAtom.mp hsimple
    exact ((hatom.le_iff.mp inf_le_right).resolve_left
      (Submodule.inf_socle_maximalIdeal_ne_bot hN)) ▸ inf_le_left

/-- Every dualizing submodule $\omega_I$ is a Fourier module over $R$. -/
theorem isFourierModule_dualizingSubmodule {R ω : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup ω] [Module R ω] (hω : Module.IsCanonicalModule R ω) (I : Ideal R) :
    IsFourierModule R (dualizingSubmodule R ω I) :=
  (isFourierModule_of_isCanonicalModule hω).submodule (dualizingSubmodule R ω I)

private noncomputable def quotIdealLinearMapEquivTorsion {R M ω : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup ω] [Module R ω] (I : Ideal R) :
    ((M ⧸ (I • (⊤ : Submodule R M))) →ₗ[R] ω) ≃ₗ[R] Submodule.torsionBySet R (M →ₗ[R] ω) I where
  toFun f := ⟨f ∘ₗ (I • (⊤ : Submodule R M)).mkQ, by
    rw [← Ideal.socle_eq_torsionBySet, Ideal.mem_socle_iff]
    intro a ha; ext m
    have hq0 : (I • (⊤ : Submodule R M)).mkQ (a • m) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha Submodule.mem_top)
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.zero_apply, ← map_smul, ← map_smul,
      hq0, map_zero]⟩
  map_add' _ _ := Subtype.ext (by ext m; simp)
  map_smul' _ _ := Subtype.ext (by ext m; simp)
  invFun g := (I • (⊤ : Submodule R M)).liftQ g.1 (fun m hm ↦ by
    rw [LinearMap.mem_ker]
    refine Submodule.smul_induction_on hm (fun a ha x _ ↦ ?_) (fun x y hx hy ↦ ?_)
    · have h0 : a • g.1 = 0 := (Submodule.mem_torsionBySet_iff _ _).mp g.2 ⟨a, ha⟩
      simpa [LinearMap.smul_apply, map_smul] using (by rw [h0]; rfl : (a • g.1) x = 0)
    · rw [map_add, hx, hy, add_zero])
  left_inv _ := by ext m; rfl
  right_inv _ := Subtype.ext (by ext m; rfl)

@[instance_reducible]
private def moduleResidueFieldOfAnn {R V : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup V]
    [Module R V] (hV : ∀ a ∈ IsLocalRing.maximalIdeal R, ∀ v : V, a • v = 0) :
    Module (IsLocalRing.ResidueField R) V where
  smul c v := Quotient.liftOn' c (fun r ↦ r • v) fun r₁ r₂ h ↦ by
    have h0 := hV (r₁ - r₂) (by simpa [Submodule.quotientRel_def] using h) v
    rw [sub_smul, sub_eq_zero] at h0; exact h0
  one_smul := one_smul R
  mul_smul c₁ c₂ v := by
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂; exact mul_smul r₁ r₂ v
  smul_zero c := by obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c; exact smul_zero r
  smul_add c v₁ v₂ := by obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c; exact smul_add r v₁ v₂
  add_smul c₁ c₂ v := by
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂; exact add_smul r₁ r₂ v
  zero_smul := zero_smul R

private lemma length_eq_finrank_residueField {R V : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup V] [Module R V] [Module (IsLocalRing.ResidueField R) V]
    [IsScalarTower R (IsLocalRing.ResidueField R) V] [Finite V] :
    Module.length R V = Module.finrank (IsLocalRing.ResidueField R) V := by
  let σ : R →+* IsLocalRing.ResidueField R := IsLocalRing.residue R
  have : RingHomSurjective σ := ⟨IsLocalRing.residue_surjective⟩
  let f : V →ₛₗ[σ] V :=
    { toFun := id, map_add' := fun _ _ ↦ rfl
      map_smul' := fun r v ↦ by
        change r • v = IsLocalRing.residue R r • v
        rw [← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul] }
  rw [LinearMap.length_eq_of_bijective f Function.bijective_id, Module.length_eq_finrank]

/-- **Classification of Fourier modules over $R$ (`thm:mainfouriercharacterization`)**:
a finite $R$-module $M$ over a finite local ring $R$ with canonical module $\omega$ is a Fourier
module if and only if $M \simeq_R \omega_I$ for some ideal $I$ of $R$. -/
theorem isFourierModule_iff_exists_linearEquiv_dualizingSubmodule {R ω M : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] [AddCommGroup ω] [Module R ω] (hω : Module.IsCanonicalModule R ω)
    [AddCommGroup M] [Module R M] [Finite M] :
    IsFourierModule R M ↔ ∃ I : Ideal R, Nonempty (M ≃ₗ[R] dualizingSubmodule R ω I) := by
  refine ⟨fun hM ↦ ?_, fun ⟨I, ⟨e⟩⟩ ↦
    (isFourierModule_congr e).mpr (isFourierModule_dualizingSubmodule hω I)⟩
  let k := IsLocalRing.ResidueField R
  have _ : Finite k := Finite.of_surjective _ IsLocalRing.residue_surjective
  have _ : Finite ω := finite_of_isCanonicalModule hω
  have _ : Module.Finite R M := Module.Finite.of_finite
  let D := TauCeti.MatlisDual R ω M
  have _ : Module.Finite R D := hω.finite_matlisDual
  have _ : Finite (M →ₗ[R] ω) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Finite D :=
    Finite.of_equiv (M →ₗ[R] ω) (TauCeti.MatlisDual.equivLinearMap R ω M).symm.toEquiv
  let S := (IsLocalRing.maximalIdeal R).socle M
  let _ : Module k S := moduleResidueFieldOfAnn fun a ha x ↦
    Subtype.ext (Ideal.mem_socle_iff.mp x.2 a ha)
  let _ : IsScalarTower R k S := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hS_finrank : Module.finrank k S ≤ 1 :=
    (isFourierModule_iff_finrank_residueField_le_one R S).mp (hM.submodule S)
  let Q := D ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R D))
  have _ : Finite Q := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have _ : Module.Finite R Q := Module.Finite.of_finite
  let e1 : TauCeti.MatlisDual R ω Q ≃ₗ[R] (IsLocalRing.maximalIdeal R).socle (D →ₗ[R] ω) :=
    (TauCeti.MatlisDual.equivLinearMap R ω Q).trans
      ((quotIdealLinearMapEquivTorsion (IsLocalRing.maximalIdeal R)).trans
        (LinearEquiv.ofEq _ _ (Ideal.socle_eq_torsionBySet _ _).symm))
  let e2 : (IsLocalRing.maximalIdeal R).socle (D →ₗ[R] ω) ≃ₗ[R]
      (IsLocalRing.maximalIdeal R).socle (TauCeti.MatlisDual R ω D) :=
    (IsLocalRing.maximalIdeal R).socleEquiv (TauCeti.MatlisDual.equivLinearMap R ω D).symm
  let e3 : (IsLocalRing.maximalIdeal R).socle (TauCeti.MatlisDual R ω D) ≃ₗ[R] S :=
    (IsLocalRing.maximalIdeal R).socleEquiv (hω.evalEquiv M).symm
  have hQ_len : Module.length R Q = Module.length R S := by
    rw [← hω.length_matlisDual_eq (M := Q), (e1.trans (e2.trans e3)).length_eq]
  let _ : Module k Q := moduleResidueFieldOfAnn fun a ha q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha Submodule.mem_top)
  let _ : IsScalarTower R k Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hQ_finrank : Module.finrank k Q ≤ 1 := by
    have h1 := length_eq_finrank_residueField (R := R) (V := Q)
    rw [hQ_len, length_eq_finrank_residueField (R := R) (V := S)] at h1
    exact (Nat.cast_inj (R := ℕ∞)).mp h1 ▸ hS_finrank
  have hQ_cyclic : ∃ x : D, (⊤ : Submodule R D) ≤ Submodule.span R {x} ⊔
      (IsLocalRing.maximalIdeal R • (⊤ : Submodule R D)) := by
    by_cases h0 : Module.finrank k Q = 0
    · refine ⟨0, fun y _ ↦ Submodule.mem_sup_right ?_⟩
      have _ : Subsingleton Q := Module.finrank_zero_iff.mp h0
      exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)
    · have h1 : Module.finrank k Q = 1 := by omega
      let b := Module.finBasisOfFinrankEq k Q h1
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (b 0)
      refine ⟨x, fun y _ ↦ ?_⟩
      let q : Q := (IsLocalRing.maximalIdeal R • (⊤ : Submodule R D)).mkQ y
      obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (b.repr q 0)
      have hq_eq : q = b.repr q 0 • b 0 := by simpa using (b.sum_repr q).symm
      have hdiff : y - r • x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R D) := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul]
        change q - r • Submodule.Quotient.mk x = 0
        rw [hx, hq_eq, ← hr, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul, sub_self]
      rw [show y = r • x + (y - r • x) by abel]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ r (Submodule.subset_span rfl)) hdiff
  obtain ⟨x, hx_sup⟩ := hQ_cyclic
  have hjac : IsLocalRing.maximalIdeal R ≤ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hspan_top : (⊤ : Submodule R D) ≤ Submodule.span R {x} :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hjac hx_sup
  let φ : R →ₗ[R] D := LinearMap.toSpanSingleton R D x
  have hφ_surj : Function.Surjective φ := fun y ↦ Submodule.mem_span_singleton.mp
    (hspan_top Submodule.mem_top)
  let I : Ideal R := LinearMap.ker φ
  let eDual : TauCeti.MatlisDual R ω D ≃ₗ[R] TauCeti.MatlisDual R ω (R ⧸ I) :=
    (TauCeti.MatlisDual.congr (R := R) (E := ω)
      (φ.quotKerEquivOfSurjective hφ_surj)).restrictScalars R
  exact ⟨I, ⟨(hω.evalEquiv M).trans (eDual.trans
    ((TauCeti.MatlisDual.quotientLinearEquivTorsionBySet ω I).restrictScalars R))⟩⟩

/-- **Classification of Fourier modules over $R$ (`thm:mainfouriercharacterization`)**:
a finite $R$-module $M$ is Fourier iff it admits an injective $R$-linear map into $\omega$. -/
theorem isFourierModule_iff_exists_injective_dualizing {R ω M : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] [AddCommGroup ω] [Module R ω] (hω : Module.IsCanonicalModule R ω)
    [AddCommGroup M] [Module R M] [Finite M] :
    IsFourierModule R M ↔ ∃ f : M →ₗ[R] ω, Function.Injective f := by
  rw [isFourierModule_iff_exists_linearEquiv_dualizingSubmodule hω]
  refine ⟨fun ⟨I, ⟨e⟩⟩ ↦ ⟨(dualizingSubmodule R ω I).subtype ∘ₗ e.toLinearMap,
    (Submodule.subtype_injective _).comp e.injective⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  exact (isFourierModule_iff_exists_linearEquiv_dualizingSubmodule hω).mp
    ((isFourierModule_of_isCanonicalModule hω).of_injective f hf)

end FourierModuleClassification

section UnitOrbitsAndEquivalence

/-- The `Rˣ`-scaling equivalence relation on `M →ₗ[R] ω`: `χ ~ χ'` iff `χ' = u • χ`. -/
def homUnitOrbitSetoid (R M ω : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup ω] [Module R ω] : Setoid (M →ₗ[R] ω) where
  r χ χ' := ∃ u : Rˣ, χ' = (u : R) • χ
  iseqv :=
    { refl := fun χ ↦ ⟨1, by simp⟩
      symm := fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [hu, smul_smul]; simp⟩
      trans := fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ ↦ ⟨u₂ * u₁, by rw [h₂, h₁, smul_smul]; rfl⟩ }
@[simp, grind =] lemma homUnitOrbitSetoid_iff {R M ω : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup ω] [Module R ω] (χ χ' : M →ₗ[R] ω) :
    (homUnitOrbitSetoid R M ω).r χ χ' ↔ ∃ u : Rˣ, χ' = (u : R) • χ := by rfl

/-- **Lemma `lem:chieqclass` (`propertiesofomegai.tex`)**:
$\ker(\chi) = \ker(\chi') \iff \exists u \in R^\times,\, \chi' = u \cdot \chi$. -/
theorem ker_eq_ker_iff_exists_unit_smul {R M ω : Type*} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [AddCommGroup M] [Module R M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) (χ χ' : M →ₗ[R] ω) :
    LinearMap.ker χ = LinearMap.ker χ' ↔ ∃ u : Rˣ, χ' = (u : R) • χ := by
  refine ⟨fun hker ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · let eR : LinearMap.range χ ≃ₗ[R] LinearMap.range χ' :=
      χ.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans χ'.quotKerEquivRange)
    let I := (LinearMap.range χ).annihilator; let J := (LinearMap.range χ').annihilator
    have hI := dualizingSubmodule_annihilator_eq hω (LinearMap.range χ)
    have hJ := dualizingSubmodule_annihilator_eq hω (LinearMap.range χ')
    have hIJ : I = J := dualizingSubmodule_eq_of_linearEquiv hω
      ⟨(LinearEquiv.ofEq _ _ hI).trans (eR.trans (LinearEquiv.ofEq _ _ hJ.symm))⟩
    have hrange : LinearMap.range χ = LinearMap.range χ' :=
      hI.symm.trans ((congrArg (dualizingSubmodule R ω) hIJ).trans hJ)
    let σ : dualizingSubmodule R ω I ≃ₗ[R] dualizingSubmodule R ω I :=
      (LinearEquiv.ofEq _ _ hI).trans (eR.trans (LinearEquiv.ofEq _ _ (hrange.symm.trans hI.symm)))
    obtain ⟨u, hu⟩ := exists_unit_smul_eq_of_linearEquiv_dualizingSubmodule hω I σ
    refine ⟨u, LinearMap.ext fun x ↦ ?_⟩
    have hx_mem : χ x ∈ dualizingSubmodule R ω I := hI.symm ▸ LinearMap.mem_range_self χ x
    have hσx : (σ ⟨χ x, hx_mem⟩ : ω) = χ' x := by
      change (eR ⟨χ x, LinearMap.mem_range_self χ x⟩ : ω) = χ' x
      have hq : χ.quotKerEquivRange.symm ⟨χ x, LinearMap.mem_range_self χ x⟩ =
          (LinearMap.ker χ).mkQ x := χ.quotKerEquivRange.injective (by simp)
      simp [eR, hq]
    have hux := congrArg Subtype.val (hu ⟨χ x, hx_mem⟩); rw [hσx] at hux
    simpa [LinearMap.smul_apply] using hux
  · subst hu; ext x; simp only [LinearMap.mem_ker, LinearMap.smul_apply]
    refine ⟨fun h ↦ by rw [h, smul_zero], fun h ↦ ?_⟩
    simpa [Units.smul_def, smul_smul] using congrArg ((u⁻¹ : Rˣ) • ·) h

/-- The quotient $\mathrm{Hom}_R(M, \omega) / R^\times$ of $R^\times$-orbits. -/
def homUnitOrbit (R M ω : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup ω] [Module R ω] : Type _ := Quotient (homUnitOrbitSetoid R M ω)

namespace homUnitOrbit

lemma def_eq (R M ω : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup ω] [Module R ω] :
    homUnitOrbit R M ω = Quotient (homUnitOrbitSetoid R M ω) := rfl
section
variable {R M ω : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup ω] [Module R ω]
/-- Quotient projection $\chi \mapsto [\chi]$ into $\mathrm{Hom}_R(M, \omega) / R^\times$. -/
def mk (χ : M →ₗ[R] ω) : homUnitOrbit R M ω := Quotient.mk (homUnitOrbitSetoid R M ω) χ
lemma mk_surjective : Function.Surjective (mk (R := R) (M := M) (ω := ω)) :=
  Quotient.mk_surjective
@[simp, grind =] lemma mk_eq_mk_iff (χ χ' : M →ₗ[R] ω) :
    mk χ = mk χ' ↔ ∃ u : Rˣ, χ' = (u : R) • χ := Quotient.eq (r := homUnitOrbitSetoid R M ω)
lemma mk_unit_smul (u : Rˣ) (χ : M →ₗ[R] ω) : mk ((u : R) • χ) = mk χ :=
  (mk_eq_mk_iff _ _).mpr ⟨u⁻¹, by rw [smul_smul]; simp⟩
/-- Induction principle on `homUnitOrbit R M ω`. -/
lemma ind {motive : homUnitOrbit R M ω → Prop}
    (h : ∀ χ : M →ₗ[R] ω, motive (mk χ)) (q : homUnitOrbit R M ω) : motive q := Quotient.ind h q
instance instFinite [Finite M] [Finite ω] : Finite (homUnitOrbit R M ω) :=
  have _ : Finite (M →ₗ[R] ω) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Finite.of_surjective mk mk_surjective

/-- The well-defined kernel $\ker(\chi) \le M$ of an $R^\times$-orbit $[\chi]$. -/
def ker (q : homUnitOrbit R M ω) : Submodule R M :=
  Quotient.liftOn q LinearMap.ker fun χ χ' ⟨u, hu⟩ ↦ by
    subst hu; ext x; simp only [LinearMap.mem_ker, LinearMap.smul_apply]
    refine ⟨fun h ↦ by rw [h, smul_zero], fun h ↦ ?_⟩
    simpa [Units.smul_def, smul_smul] using congrArg ((u⁻¹ : Rˣ) • ·) h
@[simp, grind =] lemma ker_mk (χ : M →ₗ[R] ω) : (mk χ).ker = LinearMap.ker χ := rfl

/-- The well-defined image $\mathrm{im}(\chi) \le \omega$ of an $R^\times$-orbit $[\chi]$. -/
def range (q : homUnitOrbit R M ω) : Submodule R ω :=
  Quotient.liftOn q LinearMap.range fun χ χ' ⟨u, hu⟩ ↦ by
    subst hu; ext y; simp only [LinearMap.mem_range, LinearMap.smul_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨((u⁻¹ : Rˣ) : R) • x, by rw [map_smul, hx, smul_smul]; simp⟩,
      fun ⟨x, hx⟩ ↦ ⟨(u : R) • x, by rw [map_smul, hx]⟩⟩
@[simp, grind =] lemma range_mk (χ : M →ₗ[R] ω) : (mk χ).range = LinearMap.range χ := rfl

/-- The annihilator ideal $I = \mathrm{ann}(\mathrm{im}(\chi))$ of an $R^\times$-orbit $[\chi]$. -/
def annIdeal (q : homUnitOrbit R M ω) : Ideal R := q.range.annihilator
lemma annIdeal_def (q : homUnitOrbit R M ω) : q.annIdeal = q.range.annihilator := rfl
@[simp, grind =] lemma annIdeal_mk (χ : M →ₗ[R] ω) :
    (mk χ).annIdeal = (LinearMap.range χ).annihilator := rfl

/-- For a canonical module $\omega$, `q.range = dualizingSubmodule R ω q.annIdeal`. -/
lemma range_eq_dualizingSubmodule_annIdeal [IsLocalRing R] [IsArtinianRing R]
    (hω : Module.IsCanonicalModule R ω) (q : homUnitOrbit R M ω) :
    q.range = dualizingSubmodule R ω q.annIdeal :=
  (dualizingSubmodule_annihilator_eq hω q.range).symm
/-- For every orbit `q`, the quotient `M ⧸ q.ker` is $R$-linearly isomorphic to `q.range`. -/
lemma nonempty_quotKerEquivRange (q : homUnitOrbit R M ω) :
    Nonempty ((M ⧸ q.ker) ≃ₗ[R] q.range) := by
  induction q using homUnitOrbit.ind with | h χ => exact ⟨χ.quotKerEquivRange⟩

/-- The kernel map `homUnitOrbit.ker` is injective when $\omega$ is a canonical module. -/
theorem ker_injective [IsLocalRing R] [IsArtinianRing R] (hω : Module.IsCanonicalModule R ω) :
    Function.Injective (ker (R := R) (M := M) (ω := ω)) := by
  intro q₁ q₂ h
  induction q₁ using homUnitOrbit.ind with | h χ₁ =>
  induction q₂ using homUnitOrbit.ind with | h χ₂ =>
  rw [ker_mk, ker_mk, ker_eq_ker_iff_exists_unit_smul hω] at h
  exact (mk_eq_mk_iff χ₁ χ₂).mpr h

/-- Every submodule $N \le M$ with $M / N$ a Fourier module is the kernel of some orbit
`q : homUnitOrbit R M ω`. -/
theorem exists_ker_eq_of_isFourierModule [IsLocalRing R] [Finite R] [Finite M]
    (hω : Module.IsCanonicalModule R ω) {N : Submodule R M} (hN : IsFourierModule R (M ⧸ N)) :
    ∃ q : homUnitOrbit R M ω, q.ker = N := by
  have _ : Finite (M ⧸ N) := Finite.of_surjective _ (Submodule.mkQ_surjective N)
  obtain ⟨ι, hι⟩ := (isFourierModule_iff_exists_injective_dualizing hω).mp hN
  refine ⟨mk (ι ∘ₗ N.mkQ), ?_⟩
  rw [ker_mk, LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr hι, Submodule.comap_bot,
    Submodule.ker_mkQ]
end
end homUnitOrbit

/-- Remark (`propertiesofomegai.tex`, lines 85–91):
the fiber of $\mathrm{Hom}_R(M, \omega)$ over an orbit $q$ with $\mathrm{im}(q) = \omega_I$ has
cardinality $|(R / I)^\times|$. -/
theorem natCard_homUnitOrbit_fiber {R M ω : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) (q : homUnitOrbit R M ω) :
    Nat.card {χ : M →ₗ[R] ω // homUnitOrbit.mk χ = q} = Nat.card (R ⧸ q.annIdeal)ˣ := by
  induction q using homUnitOrbit.ind with
  | h χ₀ =>
    rw [homUnitOrbit.annIdeal_mk]; let I := (LinearMap.range χ₀).annihilator
    change Nat.card {χ : M →ₗ[R] ω // homUnitOrbit.mk χ = homUnitOrbit.mk χ₀} =
      Nat.card (R ⧸ I)ˣ
    have _ : Finite ω := finite_of_isCanonicalModule hω
    have _ : Finite (M →ₗ[R] ω) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let toFun : (R ⧸ I)ˣ → {χ : M →ₗ[R] ω // homUnitOrbit.mk χ = homUnitOrbit.mk χ₀} :=
      fun v ↦ ⟨((exists_unit_mk_eq I v).choose : R) • χ₀, homUnitOrbit.mk_unit_smul _ χ₀⟩
    have hbij : Function.Bijective toFun := by
      refine ⟨fun v₁ v₂ h ↦ ?_, fun ⟨χ, hχ⟩ ↦ ?_⟩
      · have hval : ((exists_unit_mk_eq I v₁).choose : R) • χ₀ =
            ((exists_unit_mk_eq I v₂).choose : R) • χ₀ := congrArg Subtype.val h
        have hdiff : ((exists_unit_mk_eq I v₁).choose : R) -
            ((exists_unit_mk_eq I v₂).choose : R) ∈ I := by
          rw [Submodule.mem_annihilator]; rintro y ⟨x, rfl⟩
          rw [sub_smul, sub_eq_zero]; simpa [LinearMap.smul_apply] using DFunLike.congr_fun hval x
        have hqeq : Ideal.Quotient.mk I ((exists_unit_mk_eq I v₁).choose : R) =
            Ideal.Quotient.mk I ((exists_unit_mk_eq I v₂).choose : R) := by
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hdiff
        exact Units.ext ((congrArg Units.val (exists_unit_mk_eq I v₁).choose_spec).symm.trans
          (hqeq.trans (congrArg Units.val (exists_unit_mk_eq I v₂).choose_spec)))
      · obtain ⟨u, hu⟩ := (homUnitOrbit.mk_eq_mk_iff χ₀ χ).mp hχ.symm
        let v : (R ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom u
        refine ⟨v, Subtype.ext ?_⟩
        have hdiff : ((exists_unit_mk_eq I v).choose : R) - (u : R) ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
          exact sub_eq_zero.mpr (congrArg Units.val (exists_unit_mk_eq I v).choose_spec)
        change ((exists_unit_mk_eq I v).choose : R) • χ₀ = χ; rw [hu]; ext x
        have h0 := Submodule.mem_annihilator.mp hdiff (χ₀ x) (LinearMap.mem_range_self χ₀ x)
        rw [sub_smul, sub_eq_zero] at h0; simpa [LinearMap.smul_apply] using h0
    exact (Nat.card_congr (Equiv.ofBijective toFun hbij)).symm

/-- **Source discrepancy counterexample (`propertiesofomegai.tex`, lines 34–38 and 53–57)**:
over $R = \mathbb{Z}/2\mathbb{Z}$, $\omega = \mathbb{Z}/2\mathbb{Z}$, and
$M = (\mathbb{Z}/2\mathbb{Z})^2$, the two coordinate projections $\chi_0, \chi_1$ have equal
(hence isomorphic) images, yet $\chi_1$ is not a unit scalar multiple of $\chi_0$. -/
theorem counterexample_iso_range_not_unit_smul :
    Module.IsCanonicalModule (ZMod 2) (ZMod 2) ∧
    ∃ χ₀ χ₁ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      LinearMap.range χ₀ = LinearMap.range χ₁ ∧
      Nonempty (LinearMap.range χ₀ ≃ₗ[ZMod 2] LinearMap.range χ₁) ∧
      ¬ ∃ u : (ZMod 2)ˣ, χ₁ = (u : ZMod 2) • χ₀ := by
  have h0 : LinearMap.range (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) 0) = ⊤ :=
    LinearMap.range_eq_top.mpr fun y ↦ ⟨![y, 0], rfl⟩
  have h1 : LinearMap.range (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) 1) = ⊤ :=
    LinearMap.range_eq_top.mpr fun y ↦ ⟨![0, y], rfl⟩
  refine ⟨Module.isCanonicalModule_self_of_field (ZMod 2), LinearMap.proj 0, LinearMap.proj 1,
    h0.trans h1.symm, ⟨LinearEquiv.ofEq _ _ (h0.trans h1.symm)⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  have hval := DFunLike.congr_fun hu ![0, 1]
  simp only [LinearMap.proj_apply, LinearMap.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_zero] at hval; exact one_ne_zero hval

end UnitOrbitsAndEquivalence

section DimensionOfDualizingFourier

private lemma finrank_fourierComponentSubspace_bot_congr {R L₁ L₂ : Type*} [Ring R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂] (e : L₁ ≃ₗ[R] L₂) :
    Module.finrank ℝ (fourierComponentSubspace R (⊥ : Submodule R L₁)) =
      Module.finrank ℝ (fourierComponentSubspace R (⊥ : Submodule R L₂)) := by
  let ψ : (L₁ → ℝ) ≃ₗ[ℝ] (L₂ → ℝ) :=
    { toFun := fun ν y ↦ ν (e.symm y), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun μ x ↦ μ (e x)
      left_inv := fun _ ↦ funext fun x ↦ by simp
      right_inv := fun _ ↦ funext fun y ↦ by simp }
  have hmap : ∀ ν : L₁ → ℝ,
      ν ∈ fourierComponentSubspace R (⊥ : Submodule R L₁) ↔
        ψ ν ∈ fourierComponentSubspace R (⊥ : Submodule R L₂) := fun ν ↦ by
    rw [mem_fourierComponentSubspace_bot_iff, mem_fourierComponentSubspace_bot_iff]
    refine ⟨fun h N₂ hN₂ ↦ ?_, fun h N₁ hN₁ ↦ ?_⟩
    · let N₁ : Submodule R L₁ := N₂.comap e.toLinearMap
      have hN₁ : N₁ ≠ ⊥ := fun hbot ↦ hN₂ <| (Submodule.eq_bot_iff _).mpr fun y hy ↦ by
        have hy' : e.symm y ∈ N₁ := by simpa [N₁] using hy
        rw [hbot, Submodule.mem_bot] at hy'; simpa using congrArg e hy'
      ext y; have hy := congrFun (h N₁ hN₁) (e.symm y)
      rw [cosetAvgProj_apply, Pi.zero_apply] at hy ⊢
      let en : N₂ ≃ N₁ := ⟨fun n₂ ↦ ⟨e.symm n₂.1, by simp [N₁]⟩, fun n₁ ↦ ⟨e n₁.1, n₁.2⟩,
        fun _ ↦ Subtype.ext (e.apply_symm_apply _), fun _ ↦ Subtype.ext (e.symm_apply_apply _)⟩
      have htsum : (∑' n₂ : N₂, ψ ν (y + n₂.1)) = ∑' n₁ : N₁, ν (e.symm y + n₁.1) := by
        rw [← en.tsum_eq]; exact tsum_congr fun n₂ ↦ by simp [ψ, en, map_add]
      rw [Nat.card_congr en, htsum, hy]
    · let N₂ : Submodule R L₂ := N₁.map e.toLinearMap
      have hN₂ : N₂ ≠ ⊥ := fun hbot ↦ hN₁ <| (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
        have hx' : e x ∈ N₂ := Submodule.mem_map_of_mem hx
        rw [hbot, Submodule.mem_bot] at hx'; exact e.injective (by simpa using hx')
      ext x; have hx := congrFun (h N₂ hN₂) (e x); rw [cosetAvgProj_apply, Pi.zero_apply] at hx ⊢
      let en : N₁ ≃ N₂ := ⟨fun n₁ ↦ ⟨e n₁.1, Submodule.mem_map_of_mem n₁.2⟩,
        fun n₂ ↦ ⟨e.symm n₂.1, by
          obtain ⟨z, hz, hze⟩ := Submodule.mem_map.mp n₂.2; simpa [← hze] using hz⟩,
        fun _ ↦ Subtype.ext (e.symm_apply_apply _), fun _ ↦ Subtype.ext (e.apply_symm_apply _)⟩
      have htsum : (∑' n₁ : N₁, ν (x + n₁.1)) = ∑' n₂ : N₂, ψ ν (e x + n₂.1) := by
        rw [← en.tsum_eq]; exact tsum_congr fun n₁ ↦ by simp [ψ, en, map_add]
      rw [Nat.card_congr en, htsum, hx]
  exact ({ toFun := fun ν ↦ ⟨ψ ν.1, (hmap ν.1).mp ν.2⟩, map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl
           invFun := fun μ ↦ ⟨ψ.symm μ.1, (hmap (ψ.symm μ.1)).mpr (by simp [μ.2])⟩
           left_inv := fun ν ↦ Subtype.ext (ψ.symm_apply_apply ν.1)
           right_inv := fun μ ↦ Subtype.ext (ψ.apply_symm_apply μ.1) } :
    fourierComponentSubspace R (⊥ : Submodule R L₁) ≃ₗ[ℝ]
      fourierComponentSubspace R (⊥ : Submodule R L₂)).finrank_eq

private lemma finrank_fourierComponentSubspace_bot_dualizingSubmodule_aux {R ω : Type*}
    [CommRing R] [IsLocalRing R] [Finite R] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) :
    ∀ (n : ℕ) (I : Ideal R), Nat.card (dualizingSubmodule R ω I) = n →
      Module.finrank ℝ (fourierComponentSubspace R (⊥ : Submodule R (dualizingSubmodule R ω I))) =
        Nat.card (R ⧸ I)ˣ := by
  classical
  have _ : Finite ω := finite_of_isCanonicalModule hω
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I hcardI; let L := dualizingSubmodule R ω I
    have _ : Finite L := inferInstance; cases nonempty_fintype L
    let _ : DecidableEq {N : Submodule R L // IsFourierModule R (L ⧸ N)} :=
      Classical.typeDecidableEq _
    have _ : Finite {N : Submodule R L // IsFourierModule R (L ⧸ N)} :=
      Finite.of_injective (fun N ↦ (N.1 : Set L)) (SetLike.coe_injective.comp Subtype.val_injective)
    cases nonempty_fintype {N : Submodule R L // IsFourierModule R (L ⧸ N)}
    cases nonempty_fintype (homUnitOrbit R L ω)
    have _ : Finite (L →ₗ[R] ω) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    cases nonempty_fintype (L →ₗ[R] ω)
    let eOrb : homUnitOrbit R L ω ≃ {N : Submodule R L // IsFourierModule R (L ⧸ N)} :=
      Equiv.ofBijective (fun q ↦ ⟨q.ker, by
        obtain ⟨e⟩ := q.nonempty_quotKerEquivRange
        exact (isFourierModule_congr e).mpr ((isFourierModule_of_isCanonicalModule hω).submodule
          q.range)⟩)
        ⟨fun _ _ h ↦ homUnitOrbit.ker_injective hω (congrArg Subtype.val h),
         fun ⟨_, hN⟩ ↦
          let ⟨q, hq⟩ := homUnitOrbit.exists_ker_eq_of_isFourierModule hω hN; ⟨q, Subtype.ext hq⟩⟩
    let eDir : DirectSum {N : Submodule R L // IsFourierModule R (L ⧸ N)}
        (fun N ↦ fourierComponentSubspace R N.1) ≃ₗ[ℝ] (L → ℝ) :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap
        (fun N : {N : Submodule R L // IsFourierModule R (L ⧸ N)} ↦ fourierComponentSubspace R N.1))
        (isInternal_fourierComponentSubspace_isFourierModule (R := R) (M := L))
    let eFun := DirectSum.linearEquivFunOnFintype ℝ
      {N : Submodule R L // IsFourierModule R (L ⧸ N)} (fun N ↦ fourierComponentSubspace R N.1)
    have hdim_sum : Nat.card L =
        ∑ q : homUnitOrbit R L ω, Module.finrank ℝ (fourierComponentSubspace R q.ker) := by
      rw [← show Module.finrank ℝ (L → ℝ) = Nat.card L from
            (Module.finrank_fintype_fun_eq_card ℝ).trans Nat.card_eq_fintype_card.symm,
        ← eDir.finrank_eq, eFun.finrank_eq, Module.finrank_pi_fintype]
      exact (Fintype.sum_equiv eOrb (fun q ↦ Module.finrank ℝ (fourierComponentSubspace R q.ker))
        (fun N ↦ Module.finrank ℝ (fourierComponentSubspace R N.1)) fun _ ↦ rfl).symm
    have hhom_sum : Nat.card L = ∑ q : homUnitOrbit R L ω, Nat.card (R ⧸ q.annIdeal)ˣ := by
      rw [← natCard_linearMap_dualizing_eq hω (M := L), Nat.card_eq_fintype_card,
        ← Fintype.card_congr (Equiv.sigmaFiberEquiv (homUnitOrbit.mk (R := R) (M := L) (ω := ω))),
        Fintype.card_sigma]
      exact Finset.sum_congr rfl fun q _ ↦
        (Nat.card_eq_fintype_card.symm).trans (natCard_homUnitOrbit_fiber hω q)
    let q₀ : homUnitOrbit R L ω := homUnitOrbit.mk L.subtype
    have hq₀_ker : q₀.ker = ⊥ := by rw [homUnitOrbit.ker_mk, Submodule.ker_subtype]
    have hq₀_ann : q₀.annIdeal = I := by
      rw [homUnitOrbit.annIdeal_mk, Submodule.range_subtype, annihilator_dualizingSubmodule hω]
    have hne_eq : ∀ q : homUnitOrbit R L ω, q ≠ q₀ →
        Module.finrank ℝ (fourierComponentSubspace R q.ker) = Nat.card (R ⧸ q.annIdeal)ˣ := by
      intro q hq
      have hker_ne : q.ker ≠ ⊥ := fun hbot ↦
        hq (homUnitOrbit.ker_injective hω (hbot.trans hq₀_ker.symm))
      obtain ⟨eQ⟩ := q.nonempty_quotKerEquivRange
      let eD : (L ⧸ q.ker) ≃ₗ[R] dualizingSubmodule R ω q.annIdeal :=
        eQ.trans (LinearEquiv.ofEq _ _ (q.range_eq_dualizingSubmodule_annIdeal hω))
      have hcard_lt : Nat.card (dualizingSubmodule R ω q.annIdeal) < n := by
        rw [← hcardI, ← Nat.card_congr eD.toEquiv]
        obtain ⟨eProd⟩ := equiv_quotient_prod_submodule q.ker
        rw [Nat.card_congr eProd, Nat.card_prod]
        have _ : Finite (L ⧸ q.ker) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
        obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff q.ker).mp hker_ne
        have _ : Nontrivial q.ker := ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
        exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
      rw [(fourierComponentQuotEquiv R q.ker).finrank_eq,
        finrank_fourierComponentSubspace_bot_congr eD]
      exact ih _ hcard_lt q.annIdeal rfl
    have hsplit1 := (Finset.add_sum_erase Finset.univ
      (fun q : homUnitOrbit R L ω ↦ Module.finrank ℝ (fourierComponentSubspace R q.ker))
      (Finset.mem_univ q₀)).symm
    have hsplit2 := (Finset.add_sum_erase Finset.univ
      (fun q : homUnitOrbit R L ω ↦ Nat.card (R ⧸ q.annIdeal)ˣ) (Finset.mem_univ q₀)).symm
    have htail :
        ∑ q ∈ Finset.univ.erase q₀, Module.finrank ℝ (fourierComponentSubspace R q.ker) =
          ∑ q ∈ Finset.univ.erase q₀, Nat.card (R ⧸ q.annIdeal)ˣ :=
      Finset.sum_congr rfl fun q hq ↦ hne_eq q (Finset.ne_of_mem_erase hq)
    rw [hsplit1, hq₀_ker] at hdim_sum; rw [hsplit2, hq₀_ann] at hhom_sum
    have hsum_eq := hdim_sum.symm.trans hhom_sum; rw [htail] at hsum_eq
    exact add_right_cancel hsum_eq

/-- Dimension formula (`propertiesofomegai.tex`, lines 108–162):
$\dim_{\mathbb{R}} V(\omega_I, 0) = |(R / I)^\times|$ for every ideal $I$ of a finite local
commutative ring $R$ with canonical module $\omega$. -/
theorem finrank_fourierComponentSubspace_bot_dualizingSubmodule {R ω : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] [AddCommGroup ω] [Module R ω] (hω : Module.IsCanonicalModule R ω)
    (I : Ideal R) :
    Module.finrank ℝ (fourierComponentSubspace R (⊥ : Submodule R (dualizingSubmodule R ω I))) =
      Nat.card (R ⧸ I)ˣ :=
  finrank_fourierComponentSubspace_bot_dualizingSubmodule_aux hω _ I rfl

end DimensionOfDualizingFourier

end Papers.arxiv_2601_10821
