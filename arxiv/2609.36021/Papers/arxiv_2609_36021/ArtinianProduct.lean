module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh S. Kadu, Vishnu Tanpure, "Zero
   divisors of Gorenstein Rings", arXiv:2609.36021, https://arxiv.org/abs/2609.36021v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.GorensteinSocle
public import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
public import PaperLib.RingTheory.Artinian.QuasiFrobenius
public import PaperLib.RingTheory.Gorenstein.CanonicalModuleExistence
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Artinian Product Decomposition, Local Socles, and Gorenstein Preliminaries

This module formalizes the local and product-level commutative-algebraic preliminaries for zero
divisors and Gorenstein characterizations of commutative Artinian rings in Lean with standard
axioms:

1. **Local Artinian zero divisors, socle vector space, and finiteness**: the maximal-ideal socle
   `localSocle R = (0 :_R 𝔪_R)`, equality `Ring.zeroDivisors R = 𝔪_R` for Artinian local rings,
   characterizations of reducedness and field structure, nonemptiness of `localSocle R` and
   `Ring.nonZeroZeroDivisors R` when `¬ IsReduced R`, the `ResidueField R`-vector space structure on
   `localSocle R` with `Module.length R (localSocle R) = Module.finrank (ResidueField R) _`, local
   Gorenstein equivalences with double annihilation and essentiality of nonzero ideals, and
   finiteness of `R` when `ResidueField R` is finite.
2. **Artinian structure theorem and Artinian Gorenstein rings**: the canonical `R`-algebra
   isomorphism `artinianEquivPiLocalization R : R ≃ₐ[R] ∀ 𝔪 : MaximalSpectrum R,
   Localization.AtPrime 𝔪.asIdeal`, global Gorenstein Artinian rings `IsArtinianGorenstein R`,
   equivalence with `IsQuasiFrobeniusRing R`, stability under products and ring equivalences, and
   coordinatewise principal annihilator and associate formulas in finite products.
3. **Split-product presentation**: the product carrier `SplitArtinianProd Rloc Kfld` separating
   non-reduced Artinian local factors from field factors, existence of a split-product ring
   equivalence for every commutative Artinian ring, non-field criteria, unit and non-unit coordinate
   supports, zero-divisor and nilradical characterizations, and coordinate singletons and field
   idempotents.

## Main declarations

- `Papers.arxiv_2609_36021.localSocle`,
  `Papers.arxiv_2609_36021.zeroDivisors_eq_maximalIdeal`,
  `Papers.arxiv_2609_36021.instModuleResidueFieldLocalSocle`,
  `Papers.arxiv_2609_36021.length_eq_finrank_localSocle`,
  `Papers.arxiv_2609_36021.isGorensteinArtin_iff_finrank_localSocle_eq_one`,
  `Papers.arxiv_2609_36021.isGorensteinArtin_iff_forall_annihilator_annihilator`,
  `Papers.arxiv_2609_36021.isGorensteinArtin_iff_forall_inf_ne_bot`,
  `Papers.arxiv_2609_36021.finite_of_finite_residueField`: local Artinian zero divisors, socle
  dimension, Gorenstein characterizations, and finiteness from a finite residue field.
- `Papers.arxiv_2609_36021.artinianEquivPiLocalization`,
  `Papers.arxiv_2609_36021.IsArtinianGorenstein`,
  `Papers.arxiv_2609_36021.isArtinianGorenstein_iff_isQuasiFrobeniusRing`,
  `Papers.arxiv_2609_36021.mem_annihilator_span_singleton_pi_iff`,
  `Papers.arxiv_2609_36021.annihilator_span_singleton_pi_eq_iff`,
  `Papers.arxiv_2609_36021.ideal_pi_finite_of_forall_finite`,
  `Papers.arxiv_2609_36021.associated_pi_iff`: Artinian localization product decomposition,
  Artinian Gorenstein rings, and coordinatewise annihilators and associates.
- `Papers.arxiv_2609_36021.SplitArtinianProd`,
  `Papers.arxiv_2609_36021.splitArtinianProdEquivPiSum`,
  `Papers.arxiv_2609_36021.exists_splitArtinianProd_ringEquiv`,
  `Papers.arxiv_2609_36021.nontrivial_and_not_isField_splitArtinianProd_iff`,
  `Papers.arxiv_2609_36021.coordAt`, `Papers.arxiv_2609_36021.nonUnitSupport`,
  `Papers.arxiv_2609_36021.unitSupport`, `Papers.arxiv_2609_36021.locSingle`,
  `Papers.arxiv_2609_36021.fldSingle`, `Papers.arxiv_2609_36021.fldIdem`: split-product
  decomposition, coordinate supports, and idempotent/singleton embeddings.

## Source correspondence

- Section 2, Preliminaries 2.6–2.8: `localSocle`, `zeroDivisors_eq_maximalIdeal`,
  `nonZeroZeroDivisors_eq_maximalIdeal_diff_zero`, `maximalIdeal_eq_bot_iff_isReduced`,
  `isField_iff_isReduced`, `localSocle_ne_bot`, `annihilator_span_singleton_eq_maximalIdeal_iff`,
  `instModuleResidueFieldLocalSocle`, `length_eq_finrank_localSocle`,
  `isGorensteinArtin_iff_finrank_localSocle_eq_one`,
  `isGorensteinArtin_iff_forall_annihilator_annihilator`,
  `isGorensteinArtin_iff_forall_inf_ne_bot`, `IsArtinianGorenstein`,
  `isArtinianGorenstein_of_field`, `isArtinianGorenstein_prod_iff`, `isArtinianGorenstein_pi_iff`.
- Section 2, Preliminaries 2.10: `artinianEquivPiLocalization`,
  `isArtinianGorenstein_iff_isQuasiFrobeniusRing`, `mem_annihilator_span_singleton_pi_iff`,
  `annihilator_span_singleton_pi_eq_iff`, `associated_pi_iff`.
- Section 4, Notation 4.4: `SplitArtinianProd`,
  `splitArtinianProdEquivPiSum`, `exists_splitArtinianProd_ringEquiv`,
  `nontrivial_and_not_isField_splitArtinianProd_iff`, `coordAt`, `nonUnitSupport`, `unitSupport`,
  `mem_zeroDivisors_splitArtinianProd_iff`, `mem_nilradical_splitArtinianProd_iff`,
  `mem_nilradical_splitArtinianProd_iff_unitSupport_eq_empty`, `locSingle`, `fldSingle`, `fldIdem`.
- Section 6, Claims 1–2 (supporting finiteness lemmas): `finite_of_finite_residueField`,
  `ideal_pi_finite_of_forall_finite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_36021

universe u

section LocalArtinian

/-! ### Local Artinian zero divisors, socle vector space, and finiteness -/

section CommSemiring

variable (R : Type*) [CommSemiring R] [IsLocalRing R]

/-- The socle `(0 :_R 𝔪_R) = {x ∈ R | ∀ m ∈ 𝔪_R, m * x = 0}` of a commutative local ring `R`. -/
def localSocle : Ideal R :=
  (IsLocalRing.maximalIdeal R).socle R

/-- Definitional unfolding of `localSocle`. -/
theorem localSocle_def : localSocle R = (IsLocalRing.maximalIdeal R).socle R :=
  rfl

variable {R}

/-- Membership in `localSocle R` means left annihilation by every element of the maximal ideal. -/
@[simp, grind =]
theorem mem_localSocle_iff {x : R} :
    x ∈ localSocle R ↔ ∀ m ∈ IsLocalRing.maximalIdeal R, m * x = 0 :=
  Ideal.mem_socle_iff

/-- Commuted membership characterization for `localSocle R`. -/
theorem mem_localSocle_iff_mul_right {x : R} :
    x ∈ localSocle R ↔ ∀ m ∈ IsLocalRing.maximalIdeal R, x * m = 0 := by
  simp_rw [mem_localSocle_iff, mul_comm]

/-- `localSocle R` coincides with the ideal annihilator of `IsLocalRing.maximalIdeal R`. -/
theorem localSocle_eq_annihilator_maximalIdeal :
    localSocle R = (IsLocalRing.maximalIdeal R).annihilator :=
  Ideal.socle_self_eq_annihilator (IsLocalRing.maximalIdeal R)

end CommSemiring

section CommRingLocal

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Every element of `localSocle R` is annihilated by `IsLocalRing.maximalIdeal R`. -/
theorem isTorsionBySet_localSocle :
    Module.IsTorsionBySet R (localSocle R) (IsLocalRing.maximalIdeal R) :=
  fun ⟨_, hx⟩ ⟨m, hm⟩ ↦ Subtype.ext (mem_localSocle_iff.mp hx m hm)

/-- Canonical `(R ⧸ IsLocalRing.maximalIdeal R)`-module structure on `localSocle R`. -/
noncomputable instance instModuleQuotientMaximalIdealLocalSocle :
    Module (R ⧸ IsLocalRing.maximalIdeal R) (localSocle R) :=
  isTorsionBySet_localSocle.module

/-- Canonical `IsLocalRing.ResidueField R`-vector space structure on `localSocle R`. -/
noncomputable instance instModuleResidueFieldLocalSocle :
    Module (IsLocalRing.ResidueField R) (localSocle R) :=
  inferInstanceAs (Module (R ⧸ IsLocalRing.maximalIdeal R) (localSocle R))

/-- Scalar action of `Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r` on `localSocle R` multiplies
by `r` in `R`. -/
@[simp, grind =]
theorem residueField_smul_mk (r : R) (x : localSocle R) :
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r • x : localSocle R).1 = r * x.1 :=
  rfl

/-- Scalar action of `IsLocalRing.residue R r` on `localSocle R` agrees with `r • x`. -/
@[simp, grind =]
theorem residue_smul_localSocle (r : R) (x : localSocle R) :
    IsLocalRing.residue R r • x = r • x :=
  rfl

/-- Scalar tower `R → IsLocalRing.ResidueField R → localSocle R`. -/
instance instIsScalarTowerResidueFieldLocalSocle :
    IsScalarTower R (IsLocalRing.ResidueField R) (localSocle R) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Order isomorphism between `IsLocalRing.ResidueField R`-subspaces and `R`-submodules of
`localSocle R`. -/
private noncomputable def submoduleLocalSocleOrderIso :
    Submodule (IsLocalRing.ResidueField R) (localSocle R) ≃o Submodule R (localSocle R) where
  toFun W := W.restrictScalars R
  invFun N :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun c _ hx ↦ by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        rw [residue_smul_localSocle]
        exact N.smul_mem r hx }
  left_inv _ := Submodule.ext fun _ ↦ Iff.rfl
  right_inv _ := Submodule.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

/-- Over a commutative local ring `R`, the annihilator of `(x)` equals `𝔪_R` if and only if `x` is a
nonzero element of `localSocle R`. -/
theorem annihilator_span_singleton_eq_maximalIdeal_iff {x : R} :
    (Ideal.span {x}).annihilator = IsLocalRing.maximalIdeal R ↔ x ∈ localSocle R ∧ x ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx_soc, hx_ne⟩ ↦ ?_⟩
  · refine ⟨mem_localSocle_iff.mpr fun m hm ↦ ?_, fun hx0 ↦ ?_⟩
    · have hm' : m ∈ (Ideal.span {x}).annihilator := h ▸ hm
      simpa [Submodule.mem_annihilator_span_singleton, smul_eq_mul] using hm'
    · subst hx0
      rw [Ideal.span_singleton_zero, Submodule.annihilator_bot] at h
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top h.symm
  · refine le_antisymm (fun r hr ↦ ?_) fun m hm ↦ ?_
    · rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hr
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact hx_ne (hu.mul_right_eq_zero.mp hr)
    · rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
      exact mem_localSocle_iff.mp hx_soc m hm

end CommRingLocal

section ArtinianLocal

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsArtinianRing R]

/-- Over a commutative Artinian local ring `(R, 𝔪_R)`, the set of zero divisors coincides with the
maximal ideal `𝔪_R`. -/
theorem zeroDivisors_eq_maximalIdeal :
    Ring.zeroDivisors R = (IsLocalRing.maximalIdeal R : Set R) := by
  ext x
  rw [Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors,
    ← IsArtinianRing.isUnit_iff_mem_nonZeroDivisors, SetLike.mem_coe,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-- Over a commutative Artinian local ring `(R, 𝔪_R)`, the set of nonzero zero divisors equals
`𝔪_R \ {0}`. -/
theorem nonZeroZeroDivisors_eq_maximalIdeal_diff_zero :
    Ring.nonZeroZeroDivisors R = (IsLocalRing.maximalIdeal R : Set R) \ {0} := by
  rw [Ring.nonZeroZeroDivisors_eq_diff_zero, zeroDivisors_eq_maximalIdeal]

/-- Over a commutative Artinian local ring `R`, the maximal ideal is `⊥` if and only if `R` is
reduced. -/
theorem maximalIdeal_eq_bot_iff_isReduced :
    IsLocalRing.maximalIdeal R = ⊥ ↔ IsReduced R := by
  rw [IsLocalRing.maximalIdeal_eq_nilradical, nilradical_eq_bot_iff]

/-- Over a commutative Artinian local ring `R`, the maximal ideal is nonzero if and only if `R` is
not reduced. -/
theorem maximalIdeal_ne_bot_iff_not_isReduced :
    IsLocalRing.maximalIdeal R ≠ ⊥ ↔ ¬ IsReduced R :=
  maximalIdeal_eq_bot_iff_isReduced.not

/-- A commutative Artinian local ring is a field if and only if it is reduced. -/
theorem isField_iff_isReduced : IsField R ↔ IsReduced R := by
  refine ⟨fun hF ↦ ?_, fun _ ↦ IsArtinianRing.isField_of_isReduced_of_isLocalRing R⟩
  let _ : Field R := hF.toField
  exact maximalIdeal_eq_bot_iff_isReduced.mp IsLocalRing.maximalIdeal_eq_bot

/-- A commutative Artinian local ring is not a field if and only if it is not reduced. -/
theorem not_isField_iff_not_isReduced : ¬ IsField R ↔ ¬ IsReduced R :=
  isField_iff_isReduced.not

/-- Over a non-reduced commutative Artinian local ring `R`, `localSocle R` is contained in the
maximal ideal. -/
theorem localSocle_le_maximalIdeal (hNR : ¬ IsReduced R) :
    localSocle R ≤ IsLocalRing.maximalIdeal R := by
  obtain ⟨m, hm_mem, hm_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (maximalIdeal_ne_bot_iff_not_isReduced.mpr hNR)
  intro x hx
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact hm_ne (hu.mul_left_eq_zero.mp (mem_localSocle_iff.mp hx m hm_mem))

/-- Over any commutative Artinian local ring `R`, `localSocle R` is nonzero. -/
theorem localSocle_ne_bot : localSocle R ≠ ⊥ := by
  rw [localSocle_def, ne_eq, Ideal.socle_maximalIdeal_eq_bot_iff_of_isArtinianRing,
    not_subsingleton_iff_nontrivial]
  infer_instance

/-- Every commutative Artinian local ring contains a nonzero socle element. -/
theorem exists_mem_localSocle_ne_zero : ∃ s ∈ localSocle R, s ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot localSocle_ne_bot

/-- Over a non-reduced commutative Artinian local ring `R`, the set of nonzero zero divisors is
nonempty. -/
theorem nonempty_nonZeroZeroDivisors_of_not_isReduced (hNR : ¬ IsReduced R) :
    (Ring.nonZeroZeroDivisors R).Nonempty := by
  obtain ⟨s, hs_soc, hs_ne⟩ := exists_mem_localSocle_ne_zero (R := R)
  refine ⟨s, ?_⟩
  rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]
  exact ⟨localSocle_le_maximalIdeal hNR hs_soc, hs_ne⟩

/-- Over a commutative Artinian local ring `R`, `localSocle R` is finite-dimensional over
`IsLocalRing.ResidueField R`. -/
instance instFiniteResidueFieldLocalSocle :
    Module.Finite (IsLocalRing.ResidueField R) (localSocle R) :=
  have : Module.Finite R (localSocle R) := Module.Finite.of_fg (IsNoetherian.noetherian _)
  Module.Finite.of_restrictScalars_finite R (IsLocalRing.ResidueField R) (localSocle R)

/-- Over a commutative Artinian local ring `R`, the `R`-module length of `localSocle R` equals its
vector-space dimension over `IsLocalRing.ResidueField R`. -/
theorem length_eq_finrank_localSocle :
    Module.length R (localSocle R) =
      (Module.finrank (IsLocalRing.ResidueField R) (localSocle R) : ℕ∞) := by
  rw [← Module.length_eq_finrank (IsLocalRing.ResidueField R) (localSocle R)]
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length,
    Order.krullDim_eq_of_orderIso submoduleLocalSocleOrderIso.symm]

/-- Over a commutative Artinian local ring `R`, `IsLocalRing.IsGorensteinArtin R` holds if and only
if `localSocle R` has dimension `1` over `IsLocalRing.ResidueField R`. -/
theorem isGorensteinArtin_iff_finrank_localSocle_eq_one :
    IsLocalRing.IsGorensteinArtin R ↔
      Module.finrank (IsLocalRing.ResidueField R) (localSocle R) = 1 := by
  rw [IsLocalRing.isGorensteinArtin_iff, ← localSocle_def, length_eq_finrank_localSocle,
    Nat.cast_eq_one]

/-- Over a commutative Artinian local ring `R`, `R` is Gorenstein if and only if every ideal equals
its double annihilator `I.annihilator.annihilator = I`. -/
theorem isGorensteinArtin_iff_forall_annihilator_annihilator :
    IsLocalRing.IsGorensteinArtin R ↔ ∀ I : Ideal R, I.annihilator.annihilator = I := by
  rw [IsLocalRing.isGorensteinArtin_iff_isQuasiFrobeniusRing,
    isQuasiFrobeniusRing_iff_isArtinianRing_and_annihilator_annihilator]
  exact ⟨And.right, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Over a commutative Artinian local ring `R`, `R` is Gorenstein if and only if the intersection of
any two nonzero ideals is nonzero. -/
theorem isGorensteinArtin_iff_forall_inf_ne_bot :
    IsLocalRing.IsGorensteinArtin R ↔
      ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥ := by
  refine ⟨fun hG I J hI hJ hIJ ↦ ?_, fun hinf ↦ ?_⟩
  · have hSimple : IsSimpleModule R (localSocle R) :=
      (IsLocalRing.isGorensteinArtin_iff_isSimpleModule_socle R).mp hG
    have hle : ∀ {K : Ideal R}, K ≠ ⊥ → localSocle R ≤ K := fun {K} hK ↦ by
      have hne : K ⊓ localSocle R ≠ ⊥ := by
        rw [localSocle_def, ne_eq, Submodule.inf_socle_maximalIdeal_eq_bot_iff_of_isArtinianRing]
        exact hK
      let N : Submodule R (localSocle R) := Submodule.comap (localSocle R).subtype K
      have hNne : N ≠ ⊥ := by
        intro hN
        apply hne
        rw [eq_bot_iff]
        intro x ⟨hxK, hxS⟩
        have hxN : (⟨x, hxS⟩ : localSocle R) ∈ N := Submodule.mem_comap.mpr hxK
        rw [hN, Submodule.mem_bot] at hxN
        exact congrArg Subtype.val hxN
      have hNtop : N = ⊤ := (hSimple.eq_bot_or_eq_top N).resolve_left hNne
      intro x hxS
      have hxN : (⟨x, hxS⟩ : localSocle R) ∈ N := hNtop ▸ Submodule.mem_top
      exact Submodule.mem_comap.mp hxN
    exact localSocle_ne_bot (eq_bot_iff.mpr (hIJ ▸ le_inf (hle hI) (hle hJ)))
  · rw [isGorensteinArtin_iff_finrank_localSocle_eq_one]
    have hpos : 0 < Module.finrank (IsLocalRing.ResidueField R) (localSocle R) := by
      have h1 : (1 : ℕ∞) ≤ Module.length R (localSocle R) :=
        Ideal.one_le_length_socle_maximalIdeal
      rw [length_eq_finrank_localSocle, Nat.one_le_cast] at h1
      exact h1
    by_contra hne1
    have hgt1 : 1 < Module.finrank (IsLocalRing.ResidueField R) (localSocle R) := by omega
    obtain ⟨s, hs_soc, hs_ne⟩ := exists_mem_localSocle_ne_zero (R := R)
    let u : localSocle R := ⟨s, hs_soc⟩
    have hu_ne : u ≠ 0 := fun h ↦ hs_ne (congrArg Subtype.val h)
    obtain ⟨v, huv⟩ :=
      exists_linearIndependent_pair_of_one_lt_finrank
        (R := IsLocalRing.ResidueField R) (M := localSocle R) hgt1 hu_ne
    have hv_ne : v ≠ 0 := huv.ne_zero (1 : Fin 2)
    let U : Submodule (IsLocalRing.ResidueField R) (localSocle R) :=
      Submodule.span (IsLocalRing.ResidueField R) {u}
    let V : Submodule (IsLocalRing.ResidueField R) (localSocle R) :=
      Submodule.span (IsLocalRing.ResidueField R) {v}
    let IU : Ideal R := Submodule.map (localSocle R).subtype (U.restrictScalars R)
    let IV : Ideal R := Submodule.map (localSocle R).subtype (V.restrictScalars R)
    have hIU : IU ≠ ⊥ := by
      intro hbot
      have hmem : u.1 ∈ IU :=
        Submodule.mem_map_of_mem (f := (localSocle R).subtype)
          (p := U.restrictScalars R) (Submodule.mem_span_singleton_self u)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hu_ne (Subtype.ext hmem)
    have hIV : IV ≠ ⊥ := by
      intro hbot
      have hmem : v.1 ∈ IV :=
        Submodule.mem_map_of_mem (f := (localSocle R).subtype)
          (p := V.restrictScalars R) (Submodule.mem_span_singleton_self v)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv_ne (Subtype.ext hmem)
    refine hinf IU IV hIU hIV ?_
    rw [eq_bot_iff]
    intro x ⟨hxU, hxV⟩
    obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hxU
    obtain ⟨v', hv', huv'⟩ := Submodule.mem_map.mp hxV
    have heq : v' = u' := Subtype.ext huv'
    subst heq
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu'
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv'
    have hrel : a • u + (-b) • v = 0 := by
      rw [neg_smul, hb, add_neg_cancel]
    have ha0 : a = 0 := ((LinearIndependent.pair_iff.mp huv a (-b)) hrel).1
    simp [ha0]

/-- A commutative Artinian local ring with finite residue field is finite. -/
theorem finite_of_finite_residueField [Finite (IsLocalRing.ResidueField R)] : Finite R := by
  have hfin : ∀ J : Ideal R, Finite J := fun J ↦ by
    induction J using WellFoundedLT.induction with
    | ind J ih =>
      by_cases hJ : J = ⊥
      · subst hJ
        infer_instance
      · have hnotmin : ¬ IsMin J := fun hmin ↦ hJ (eq_bot_iff.mpr (hmin bot_le))
        obtain ⟨I, hIJ⟩ := exists_covBy_of_wellFoundedGT hnotmin
        let K : Submodule R J := Submodule.comap J.subtype I
        have : IsSimpleModule R (J ⧸ K) := (covBy_iff_quot_is_simple hIJ.le).mp hIJ
        obtain ⟨eQ⟩ :=
          IsLocalRing.nonempty_linearEquiv_quotient_maximalIdeal_of_isSimpleModule R (J ⧸ K)
        have hFinR : Finite (R ⧸ IsLocalRing.maximalIdeal R) :=
          ‹Finite (IsLocalRing.ResidueField R)›
        have hFinQ : Finite (J ⧸ K) := Finite.of_equiv _ eQ.symm.toEquiv
        have eI : K ≃ₗ[R] I :=
          (Submodule.equivMapOfInjective J.subtype Subtype.val_injective K).trans
            (LinearEquiv.ofEq _ _
              (by simp [K, Submodule.map_comap_subtype, inf_eq_right.mpr hIJ.le]))
        have : Finite I := ih I hIJ.lt
        have hFinK : Finite K := Finite.of_equiv _ eI.symm.toEquiv
        have hFinQ' : Finite (J ⧸ K.toAddSubgroup) := hFinQ
        have hFinK' : Finite K.toAddSubgroup := hFinK
        exact Finite.of_addSubgroup_quotient K.toAddSubgroup
  have : Finite (⊤ : Ideal R) := hfin ⊤
  exact Finite.of_equiv (⊤ : Ideal R) (Equiv.Set.univ R)

end ArtinianLocal

end LocalArtinian

section ArtinianStructureAndGorenstein

/-! ### Artinian localization product decomposition and Artinian Gorenstein rings -/

/-- When `nilradical R ^ n = ⊥` in an Artinian ring `R`, the kernel of localization at `𝔪.asIdeal`
equals `𝔪.asIdeal ^ n`. -/
theorem ker_localizationAtPrime_eq_pow {R : Type u} [CommRing R] [IsArtinianRing R]
    {n : ℕ} (hn : nilradical R ^ n = ⊥) (𝔪 : MaximalSpectrum R) :
    RingHom.ker (algebraMap R (Localization.AtPrime 𝔪.asIdeal)) = 𝔪.asIdeal ^ n := by
  let _ : 𝔪.asIdeal.IsMaximal := 𝔪.isMaximal
  refine le_antisymm (fun r hr ↦ ?_) fun r hr ↦ ?_
  · rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff 𝔪.asIdeal.primeCompl] at hr
    obtain ⟨⟨s, hs⟩, hsr⟩ := hr
    have hsr' : s * r = 0 := hsr
    have hu : IsUnit (Ideal.Quotient.mk (𝔪.asIdeal ^ n) s) :=
      Ideal.isUnit_quotientMk_pow_of_not_mem hs
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine hu.mul_right_eq_zero.mp ?_
    rw [← map_mul, hsr', map_zero]
  · classical
    let e := IsArtinianRing.quotNilradicalPowEquivPi R n
    let v : ∀ 𝔫 : MaximalSpectrum R, R ⧸ 𝔫.asIdeal ^ n :=
      fun 𝔫 ↦ if 𝔫 = 𝔪 then 1 else 0
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (e.symm v)
    have hco : ∀ 𝔫 : MaximalSpectrum R,
        Ideal.Quotient.mk (𝔫.asIdeal ^ n) s = v 𝔫 := fun 𝔫 ↦ by
      have h1 := congrFun (e.apply_symm_apply v) 𝔫
      rw [← hs] at h1
      exact h1
    have hs_not_mem : s ∉ 𝔪.asIdeal := by
      intro hsm
      by_cases hn0 : n = 0
      · subst hn0
        rw [pow_zero, Ideal.one_eq_top] at hn
        have h10 : (1 : R) = 0 := by
          have hmem : (1 : R) ∈ (⊥ : Ideal R) := hn ▸ Submodule.mem_top
          rwa [Ideal.mem_bot] at hmem
        exact 𝔪.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr (h10 ▸ 𝔪.asIdeal.zero_mem))
      · have h1s : 1 - s ∈ 𝔪.asIdeal ^ n := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hco 𝔪]
          simp [v]
        have h1m : (1 : R) ∈ 𝔪.asIdeal := by
          have hsub : 1 - s ∈ 𝔪.asIdeal := Ideal.pow_le_self hn0 h1s
          simpa using 𝔪.asIdeal.add_mem hsub hsm
        exact 𝔪.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1m)
    have hsr : s * r = 0 := by
      rw [← Ideal.mem_bot, ← hn, IsArtinianRing.nilradical_pow_eq_iInf, Ideal.mem_iInf]
      intro 𝔫
      by_cases h𝔫 : 𝔫 = 𝔪
      · subst h𝔫
        exact Ideal.mul_mem_left _ s hr
      · have hs𝔫 : s ∈ 𝔫.asIdeal ^ n := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, hco 𝔫]
          simp [v, h𝔫]
        exact Ideal.mul_mem_right r _ hs𝔫
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff 𝔪.asIdeal.primeCompl]
    exact ⟨⟨s, hs_not_mem⟩, hsr⟩

/-- When `nilradical R ^ n = ⊥`, `R ⧸ 𝔪.asIdeal ^ n` is `R`-algebra isomorphic to
`Localization.AtPrime 𝔪.asIdeal`. -/
noncomputable def quotPowEquivLocalizationAtPrime {R : Type u} [CommRing R]
    [IsArtinianRing R] {n : ℕ} (hn : nilradical R ^ n = ⊥) (𝔪 : MaximalSpectrum R) :
    (R ⧸ 𝔪.asIdeal ^ n) ≃ₐ[R] Localization.AtPrime 𝔪.asIdeal :=
  (Ideal.quotientEquivAlgOfEq R (ker_localizationAtPrime_eq_pow hn 𝔪).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R (Localization.AtPrime 𝔪.asIdeal))
      (IsArtinianRing.localization_surjective 𝔪.asIdeal.primeCompl
        (Localization.AtPrime 𝔪.asIdeal)))

/-- Definitional unfolding of `quotPowEquivLocalizationAtPrime`. -/
theorem quotPowEquivLocalizationAtPrime_def {R : Type u} [CommRing R] [IsArtinianRing R]
    {n : ℕ} (hn : nilradical R ^ n = ⊥) (𝔪 : MaximalSpectrum R) :
    quotPowEquivLocalizationAtPrime hn 𝔪 =
      (Ideal.quotientEquivAlgOfEq R (ker_localizationAtPrime_eq_pow hn 𝔪).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective
          (f := Algebra.ofId R (Localization.AtPrime 𝔪.asIdeal))
          (IsArtinianRing.localization_surjective 𝔪.asIdeal.primeCompl
            (Localization.AtPrime 𝔪.asIdeal))) :=
  rfl

/-- Evaluation of `quotPowEquivLocalizationAtPrime` on a residue class `Ideal.Quotient.mk _ r`. -/
@[simp, grind =]
theorem quotPowEquivLocalizationAtPrime_mk {R : Type u} [CommRing R] [IsArtinianRing R]
    {n : ℕ} (hn : nilradical R ^ n = ⊥) (𝔪 : MaximalSpectrum R) (r : R) :
    quotPowEquivLocalizationAtPrime hn 𝔪 (Ideal.Quotient.mk (𝔪.asIdeal ^ n) r) =
      algebraMap R (Localization.AtPrime 𝔪.asIdeal) r :=
  rfl

/-- **Artinian structure theorem (localization product form)**: every commutative Artinian ring `R`
is canonically isomorphic as an `R`-algebra to the finite product of its localizations at all
maximal ideals. -/
noncomputable def artinianEquivPiLocalization (R : Type u) [CommRing R] [IsArtinianRing R] :
    R ≃ₐ[R] ∀ 𝔪 : MaximalSpectrum R, Localization.AtPrime 𝔪.asIdeal :=
  let n := Classical.choose (IsArtinianRing.isNilpotent_nilradical R)
  have hn : nilradical R ^ n = ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Classical.choose_spec (IsArtinianRing.isNilpotent_nilradical R)
  ((AlgEquiv.quotientBot R R).symm.trans (Ideal.quotientEquivAlgOfEq R hn.symm)).trans <|
    (IsArtinianRing.quotNilradicalPowEquivPi R n).trans
      (AlgEquiv.piCongrRight fun 𝔪 ↦ quotPowEquivLocalizationAtPrime hn 𝔪)

/-- Definitional unfolding of `artinianEquivPiLocalization`. -/
theorem artinianEquivPiLocalization_def (R : Type u) [CommRing R] [IsArtinianRing R] :
    artinianEquivPiLocalization R =
      (let n := Classical.choose (IsArtinianRing.isNilpotent_nilradical R)
       have hn : nilradical R ^ n = ⊥ := by
         rw [← Ideal.zero_eq_bot]
         exact Classical.choose_spec (IsArtinianRing.isNilpotent_nilradical R)
       ((AlgEquiv.quotientBot R R).symm.trans (Ideal.quotientEquivAlgOfEq R hn.symm)).trans <|
         (IsArtinianRing.quotNilradicalPowEquivPi R n).trans
           (AlgEquiv.piCongrRight fun 𝔪 ↦ quotPowEquivLocalizationAtPrime hn 𝔪)) :=
  rfl

/-- Coordinatewise evaluation of `artinianEquivPiLocalization` is the canonical localization map. -/
@[simp, grind =]
theorem artinianEquivPiLocalization_apply {R : Type u} [CommRing R] [IsArtinianRing R]
    (r : R) (𝔪 : MaximalSpectrum R) :
    artinianEquivPiLocalization R r 𝔪 = algebraMap R (Localization.AtPrime 𝔪.asIdeal) r :=
  rfl

/-- A commutative ring `R` is *Artinian Gorenstein* if `R` is Artinian and its localization at
every maximal ideal is a Gorenstein Artinian local ring. -/
def IsArtinianGorenstein (R : Type*) [CommRing R] : Prop :=
  IsArtinianRing R ∧
    ∀ 𝔪 : MaximalSpectrum R, IsLocalRing.IsGorensteinArtin (Localization.AtPrime 𝔪.asIdeal)

/-- Definitional unfolding of `IsArtinianGorenstein`. -/
theorem isArtinianGorenstein_def (R : Type*) [CommRing R] :
    IsArtinianGorenstein R =
      (IsArtinianRing R ∧
        ∀ 𝔪 : MaximalSpectrum R, IsLocalRing.IsGorensteinArtin (Localization.AtPrime 𝔪.asIdeal)) :=
  rfl

/-- Unfolding characterization of `IsArtinianGorenstein`. -/
@[simp, grind =]
theorem isArtinianGorenstein_iff {R : Type*} [CommRing R] :
    IsArtinianGorenstein R ↔
      IsArtinianRing R ∧
        ∀ 𝔪 : MaximalSpectrum R, IsLocalRing.IsGorensteinArtin (Localization.AtPrime 𝔪.asIdeal) :=
  Iff.rfl

/-- Over a commutative Artinian ring `R`, `IsArtinianGorenstein R` holds iff all maximal
localizations are Gorenstein Artinian local rings. -/
theorem isArtinianGorenstein_iff_forall {R : Type*} [CommRing R] [IsArtinianRing R] :
    IsArtinianGorenstein R ↔
      ∀ 𝔪 : MaximalSpectrum R, IsLocalRing.IsGorensteinArtin (Localization.AtPrime 𝔪.asIdeal) :=
  ⟨And.right, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Every Artinian Gorenstein ring is Artinian. -/
theorem IsArtinianGorenstein.isArtinianRing {R : Type*} [CommRing R]
    (h : IsArtinianGorenstein R) : IsArtinianRing R :=
  h.1

/-- A commutative ring is Artinian Gorenstein if and only if it is quasi-Frobenius. -/
theorem isArtinianGorenstein_iff_isQuasiFrobeniusRing {R : Type u} [CommRing R] :
    IsArtinianGorenstein R ↔ IsQuasiFrobeniusRing R := by
  refine ⟨fun ⟨_, hloc⟩ ↦ ?_, fun hQF ↦ ?_⟩
  · rw [(artinianEquivPiLocalization R).toRingEquiv.isQuasiFrobeniusRing_iff,
      isQuasiFrobeniusRing_pi_iff]
    exact fun 𝔪 ↦ IsLocalRing.isGorensteinArtin_iff_isQuasiFrobeniusRing.mp (hloc 𝔪)
  · have : IsArtinianRing R := hQF.isArtinianRing
    refine ⟨inferInstance, fun 𝔪 ↦ IsLocalRing.isGorensteinArtin_iff_isQuasiFrobeniusRing.mpr ?_⟩
    exact (isQuasiFrobeniusRing_pi_iff.mp
      ((artinianEquivPiLocalization R).toRingEquiv.isQuasiFrobeniusRing hQF)) 𝔪

/-- Over a commutative Artinian local ring `R`, `IsArtinianGorenstein R` agrees with
`IsLocalRing.IsGorensteinArtin R`. -/
theorem isArtinianGorenstein_local_iff {R : Type u} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] : IsArtinianGorenstein R ↔ IsLocalRing.IsGorensteinArtin R :=
  isArtinianGorenstein_iff_isQuasiFrobeniusRing.trans
    IsLocalRing.isGorensteinArtin_iff_isQuasiFrobeniusRing.symm

/-- Every field `K` is an Artinian Gorenstein ring. -/
theorem isArtinianGorenstein_of_field (K : Type*) [Field K] : IsArtinianGorenstein K :=
  isArtinianGorenstein_iff_isQuasiFrobeniusRing.mpr inferInstance

/-- Every subsingleton commutative ring is vacuously Artinian Gorenstein. -/
theorem isArtinianGorenstein_of_subsingleton {R : Type*} [CommRing R] [Subsingleton R] :
    IsArtinianGorenstein R :=
  ⟨inferInstance, fun 𝔪 ↦ False.elim (𝔪.isMaximal.ne_top (Subsingleton.elim _ _))⟩

/-- Binary product characterization of `IsArtinianGorenstein`. -/
theorem isArtinianGorenstein_prod_iff {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] :
    IsArtinianGorenstein (R₁ × R₂) ↔ IsArtinianGorenstein R₁ ∧ IsArtinianGorenstein R₂ := by
  rw [isArtinianGorenstein_iff_isQuasiFrobeniusRing, isQuasiFrobeniusRing_prod_iff,
    ← isArtinianGorenstein_iff_isQuasiFrobeniusRing,
    ← isArtinianGorenstein_iff_isQuasiFrobeniusRing]

/-- Finite product characterization of `IsArtinianGorenstein`. -/
theorem isArtinianGorenstein_pi_iff {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] :
    IsArtinianGorenstein (∀ i, A i) ↔ ∀ i, IsArtinianGorenstein (A i) := by
  rw [isArtinianGorenstein_iff_isQuasiFrobeniusRing, isQuasiFrobeniusRing_pi_iff]
  exact forall_congr' fun _ ↦ isArtinianGorenstein_iff_isQuasiFrobeniusRing.symm

/-- A commutative Artinian ring is Gorenstein if and only if all its maximal localizations are
Iwanaga–Gorenstein. -/
theorem isArtinianGorenstein_iff_forall_isIwanagaGorenstein {R : Type u} [CommRing R]
    [IsArtinianRing R] :
    IsArtinianGorenstein R ↔
      ∀ 𝔪 : MaximalSpectrum R, TauCeti.IsIwanagaGorenstein (Localization.AtPrime 𝔪.asIdeal) := by
  rw [isArtinianGorenstein_iff_forall]
  exact forall_congr' fun 𝔪 ↦
    IsLocalRing.isGorensteinArtin_iff_isIwanagaGorenstein (Localization.AtPrime 𝔪.asIdeal)

/-- Ring equivalences preserve `IsArtinianGorenstein`. -/
theorem RingEquiv.isArtinianGorenstein_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsArtinianGorenstein R ↔ IsArtinianGorenstein S := by
  rw [isArtinianGorenstein_iff_isQuasiFrobeniusRing, e.isQuasiFrobeniusRing_iff,
    ← isArtinianGorenstein_iff_isQuasiFrobeniusRing]

/-- Unqualified alias of `RingEquiv.isArtinianGorenstein_iff` inside `Papers.arxiv_2609_36021`. -/
theorem isArtinianGorenstein_iff_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsArtinianGorenstein R ↔ IsArtinianGorenstein S :=
  RingEquiv.isArtinianGorenstein_iff e

/-! ### Coordinatewise annihilators and associates in products -/

/-- In an indexed product of commutative rings, membership in the annihilator of `(x)` is
coordinatewise. -/
theorem mem_annihilator_span_singleton_pi_iff {ι : Type*} {T : ι → Type*} [∀ t, CommRing (T t)]
    {x y : ∀ t, T t} :
    y ∈ (Ideal.span {x}).annihilator ↔ ∀ t, y t ∈ (Ideal.span {x t}).annihilator := by
  simp_rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, funext_iff, Pi.mul_apply,
    Pi.zero_apply]

/-- Equality of principal-ideal annihilators in an indexed product of commutative rings holds
if and only if it holds in every coordinate. -/
theorem annihilator_span_singleton_pi_eq_iff {ι : Type*} {T : ι → Type*} [∀ t, CommRing (T t)]
    {x y : ∀ t, T t} :
    (Ideal.span {x}).annihilator = (Ideal.span {y}).annihilator ↔
      ∀ t, (Ideal.span {x t}).annihilator = (Ideal.span {y t}).annihilator := by
  classical
  refine ⟨fun h t ↦ ?_, fun h ↦ ?_⟩
  · ext r
    have hsingle := SetLike.ext_iff.mp h (Pi.single t r)
    rw [mem_annihilator_span_singleton_pi_iff, mem_annihilator_span_singleton_pi_iff] at hsingle
    simp only [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hsingle ⊢
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · have h1 : ∀ s, Pi.single t r s * x s = 0 := fun s ↦ by
        by_cases hs : s = t
        · subst hs; simpa using hr
        · simp [Pi.single_eq_of_ne hs]
      simpa using hsingle.mp h1 t
    · have h1 : ∀ s, Pi.single t r s * y s = 0 := fun s ↦ by
        by_cases hs : s = t
        · subst hs; simpa using hr
        · simp [Pi.single_eq_of_ne hs]
      simpa using hsingle.mpr h1 t
  · ext z
    rw [mem_annihilator_span_singleton_pi_iff, mem_annihilator_span_singleton_pi_iff]
    exact forall_congr' fun t ↦ SetLike.ext_iff.mp (h t) (z t)

/-- If `ι` is finite and each factor `T t` has finitely many ideals, then `∀ t, T t` has only
finitely many principal annihilator ideals. -/
theorem ideal_pi_finite_of_forall_finite {ι : Type*} [Finite ι] {T : ι → Type*}
    [∀ t, CommRing (T t)] (hT : ∀ t, Finite (Ideal (T t))) :
    Finite {I : Ideal (∀ t, T t) | ∃ x : ∀ t, T t, I = (Ideal.span {x}).annihilator} := by
  let _ := hT
  let f : {I : Ideal (∀ t, T t) | ∃ x : ∀ t, T t, I = (Ideal.span {x}).annihilator} →
      ∀ t, Ideal (T t) :=
    fun I t ↦ (Ideal.span {(Classical.choose I.2) t}).annihilator
  have hf : Function.Injective f := by
    intro I₁ I₂ h
    apply Subtype.ext
    rw [Classical.choose_spec I₁.2, Classical.choose_spec I₂.2,
      annihilator_span_singleton_pi_eq_iff]
    exact fun t ↦ congrFun h t
  exact Finite.of_injective f hf

/-- In any indexed product of commutative monoids, two elements are associated if and only if they
are coordinatewise associated. -/
theorem associated_pi_iff {ι : Type*} {M : ι → Type*} [∀ t, CommMonoid (M t)] {x y : ∀ t, M t} :
    Associated x y ↔ ∀ t, Associated (x t) (y t) := by
  refine ⟨fun ⟨u, hu⟩ t ↦ ⟨MulEquiv.piUnits u t, ?_⟩, fun h ↦ ?_⟩
  · have h1 := congrFun hu t
    simpa [Pi.mul_apply] using h1
  · choose u hu using h
    refine ⟨MulEquiv.piUnits.symm u, funext fun t ↦ ?_⟩
    simpa [Pi.mul_apply] using hu t

end ArtinianStructureAndGorenstein

section SplitProductPresentation

/-! ### Split-product presentation for Artinian rings -/

/-- Split-product carrier `(∏_{i < k} R_i) × (∏_{j < m} K_j)` separating `k` non-reduced local
Artinian factors from `m` field factors. -/
abbrev SplitArtinianProd {k m : ℕ} (Rloc : Fin k → Type u) (Kfld : Fin m → Type u) : Type u :=
  (∀ i : Fin k, Rloc i) × (∀ j : Fin m, Kfld j)

/-- Pointwise `CommRing` instance on `Sum.elim A B t`. -/
scoped instance instCommRingSumElim {α β : Type*} {A : α → Type u} {B : β → Type u}
    [∀ a, CommRing (A a)] [∀ b, CommRing (B b)] :
    ∀ t : α ⊕ β, CommRing (Sum.elim A B t)
  | Sum.inl a => inferInstanceAs (CommRing (A a))
  | Sum.inr b => inferInstanceAs (CommRing (B b))

/-- Canonical ring equivalence identifying `SplitArtinianProd Rloc Kfld` with the single indexed
product `∀ t : Fin k ⊕ Fin m, Sum.elim Rloc Kfld t`. -/
def splitArtinianProdEquivPiSum {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ j, CommRing (Kfld j)] :
    SplitArtinianProd Rloc Kfld ≃+* ∀ t : Fin k ⊕ Fin m, Sum.elim Rloc Kfld t where
  toFun x t := match t with
    | Sum.inl i => x.1 i
    | Sum.inr j => x.2 j
  invFun f := (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j))
  left_inv _ := rfl
  right_inv f := funext fun t ↦ by cases t <;> rfl
  map_mul' _ _ := funext fun t ↦ by cases t <;> rfl
  map_add' _ _ := funext fun t ↦ by cases t <;> rfl

/-- Definitional unfolding of `splitArtinianProdEquivPiSum` on coordinates. -/
theorem splitArtinianProdEquivPiSum_def {k m : ℕ} {Rloc : Fin k → Type u}
    {Kfld : Fin m → Type u} [∀ i, CommRing (Rloc i)] [∀ j, CommRing (Kfld j)]
    (x : SplitArtinianProd Rloc Kfld) (t : Fin k ⊕ Fin m) :
    splitArtinianProdEquivPiSum x t =
      (match t with | Sum.inl i => x.1 i | Sum.inr j => x.2 j) :=
  rfl

/-- Forward evaluation of `splitArtinianProdEquivPiSum` on left indices. -/
@[simp, grind =]
theorem splitArtinianProdEquivPiSum_apply_inl {k m : ℕ} {Rloc : Fin k → Type u}
    {Kfld : Fin m → Type u} [∀ i, CommRing (Rloc i)] [∀ j, CommRing (Kfld j)]
    (x : SplitArtinianProd Rloc Kfld) (i : Fin k) :
    splitArtinianProdEquivPiSum x (Sum.inl i) = x.1 i :=
  rfl

/-- Forward evaluation of `splitArtinianProdEquivPiSum` on right indices. -/
@[simp, grind =]
theorem splitArtinianProdEquivPiSum_apply_inr {k m : ℕ} {Rloc : Fin k → Type u}
    {Kfld : Fin m → Type u} [∀ i, CommRing (Rloc i)] [∀ j, CommRing (Kfld j)]
    (x : SplitArtinianProd Rloc Kfld) (j : Fin m) :
    splitArtinianProdEquivPiSum x (Sum.inr j) = x.2 j :=
  rfl

/-- Pointwise forward evaluation of `splitArtinianProdEquivPiSum`. -/
theorem splitArtinianProdEquivPiSum_apply {k m : ℕ} {Rloc : Fin k → Type u}
    {Kfld : Fin m → Type u} [∀ i, CommRing (Rloc i)] [∀ j, CommRing (Kfld j)]
    (x : SplitArtinianProd Rloc Kfld) (t : Fin k ⊕ Fin m) :
    splitArtinianProdEquivPiSum x t =
      (match t with | Sum.inl i => x.1 i | Sum.inr j => x.2 j) :=
  rfl

/-- Inverse evaluation of `splitArtinianProdEquivPiSum` on the left factor. -/
@[simp, grind =]
theorem fst_splitArtinianProdEquivPiSum_symm_apply {k m : ℕ} {Rloc : Fin k → Type u}
    {Kfld : Fin m → Type u} [∀ i, CommRing (Rloc i)] [∀ j, CommRing (Kfld j)]
    (f : ∀ t : Fin k ⊕ Fin m, Sum.elim Rloc Kfld t) (i : Fin k) :
    (splitArtinianProdEquivPiSum.symm f).1 i = f (Sum.inl i) :=
  rfl

/-- Inverse evaluation of `splitArtinianProdEquivPiSum` on the right factor. -/
@[simp, grind =]
theorem snd_splitArtinianProdEquivPiSum_symm_apply {k m : ℕ} {Rloc : Fin k → Type u}
    {Kfld : Fin m → Type u} [∀ i, CommRing (Rloc i)] [∀ j, CommRing (Kfld j)]
    (f : ∀ t : Fin k ⊕ Fin m, Sum.elim Rloc Kfld t) (j : Fin m) :
    (splitArtinianProdEquivPiSum.symm f).2 j = f (Sum.inr j) :=
  rfl

/-- Full inverse evaluation of `splitArtinianProdEquivPiSum`. -/
theorem splitArtinianProdEquivPiSum_symm_apply {k m : ℕ} {Rloc : Fin k → Type u}
    {Kfld : Fin m → Type u} [∀ i, CommRing (Rloc i)] [∀ j, CommRing (Kfld j)]
    (f : ∀ t : Fin k ⊕ Fin m, Sum.elim Rloc Kfld t) :
    (splitArtinianProdEquivPiSum.symm f : SplitArtinianProd Rloc Kfld) =
      (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j)) :=
  rfl

/-- **Split-product decomposition of commutative Artinian rings**: every commutative Artinian ring
`R` is ring-isomorphic to `SplitArtinianProd Rloc Kfld` for some finite family
`Rloc : Fin k → Type u` of non-reduced Artinian local rings and some finite family
`Kfld : Fin m → Type u` of fields. -/
theorem exists_splitArtinianProd_ringEquiv (R : Type u) [CommRing R] [IsArtinianRing R] :
    ∃ (k m : ℕ) (Rloc : Fin k → Type u) (Kfld : Fin m → Type u)
      (_ : ∀ i, CommRing (Rloc i)) (_ : ∀ i, IsLocalRing (Rloc i))
      (_ : ∀ i, IsArtinianRing (Rloc i)) (_ : ∀ j, Field (Kfld j)),
      (∀ i, ¬ IsReduced (Rloc i)) ∧ Nonempty (R ≃+* SplitArtinianProd Rloc Kfld) := by
  classical
  let P : MaximalSpectrum R → Prop := fun 𝔪 ↦ ¬ IsReduced (Localization.AtPrime 𝔪.asIdeal)
  let _ : Fintype {𝔪 : MaximalSpectrum R // P 𝔪} := Fintype.ofFinite _
  let _ : Fintype {𝔪 : MaximalSpectrum R // ¬ P 𝔪} := Fintype.ofFinite _
  let k := Fintype.card {𝔪 : MaximalSpectrum R // P 𝔪}
  let m := Fintype.card {𝔪 : MaximalSpectrum R // ¬ P 𝔪}
  let eL : {𝔪 : MaximalSpectrum R // P 𝔪} ≃ Fin k := Fintype.equivFin _
  let eR : {𝔪 : MaximalSpectrum R // ¬ P 𝔪} ≃ Fin m := Fintype.equivFin _
  let Rloc : Fin k → Type u := fun i ↦ Localization.AtPrime (eL.symm i).1.asIdeal
  let Kfld : Fin m → Type u := fun j ↦ Localization.AtPrime (eR.symm j).1.asIdeal
  let instCR : ∀ i, CommRing (Rloc i) := fun _ ↦ inferInstance
  let instLoc : ∀ i, IsLocalRing (Rloc i) := fun _ ↦ inferInstance
  let instArt : ∀ i, IsArtinianRing (Rloc i) := fun _ ↦ inferInstance
  let instFld : ∀ j, Field (Kfld j) := fun j ↦
    have _ : IsReduced (Localization.AtPrime (eR.symm j).1.asIdeal) :=
      not_not.mp (eR.symm j).2
    (IsArtinianRing.isField_of_isReduced_of_isLocalRing
      (Localization.AtPrime (eR.symm j).1.asIdeal)).toField
  have hNR : ∀ i, ¬ IsReduced (Rloc i) := fun i ↦ (eL.symm i).2
  let eSplit : (∀ 𝔪 : MaximalSpectrum R, Localization.AtPrime 𝔪.asIdeal) ≃+*
      ((∀ a : {𝔪 // P 𝔪}, Localization.AtPrime a.1.asIdeal) ×
        (∀ b : {𝔪 // ¬ P 𝔪}, Localization.AtPrime b.1.asIdeal)) :=
    { toFun := fun f ↦ (fun a ↦ f a.1, fun b ↦ f b.1)
      invFun := fun p 𝔪 ↦ if h : P 𝔪 then p.1 ⟨𝔪, h⟩ else p.2 ⟨𝔪, h⟩
      left_inv := fun f ↦ funext fun 𝔪 ↦ by by_cases h : P 𝔪 <;> simp [h]
      right_inv := fun p ↦ Prod.ext
        (funext fun a ↦ by simp [a.2])
        (funext fun b ↦ by simp [b.2])
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eLeft : (∀ a : {𝔪 // P 𝔪}, Localization.AtPrime a.1.asIdeal) ≃+* ∀ i : Fin k, Rloc i :=
    (RingEquiv.piCongrLeft (fun a : {𝔪 // P 𝔪} ↦ Localization.AtPrime a.1.asIdeal) eL.symm).symm
  let eRight : (∀ b : {𝔪 // ¬ P 𝔪}, Localization.AtPrime b.1.asIdeal) ≃+* ∀ j : Fin m, Kfld j :=
    (RingEquiv.piCongrLeft (fun b : {𝔪 // ¬ P 𝔪} ↦ Localization.AtPrime b.1.asIdeal) eR.symm).symm
  let eTotal : R ≃+* SplitArtinianProd Rloc Kfld :=
    (artinianEquivPiLocalization R).toRingEquiv.trans <|
      eSplit.trans (RingEquiv.prodCongr eLeft eRight)
  exact ⟨k, m, Rloc, Kfld, instCR, instLoc, instArt, instFld, hNR, ⟨eTotal⟩⟩

section SplitArtinianBasic

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)]

/-- Coordinate evaluation `x_t` on `SplitArtinianProd Rloc Kfld` over `Fin k ⊕ Fin m`. -/
def coordAt (x : SplitArtinianProd Rloc Kfld) (t : Fin k ⊕ Fin m) : Sum.elim Rloc Kfld t :=
  splitArtinianProdEquivPiSum x t

/-- Definitional unfolding of `coordAt`. -/
theorem coordAt_def (x : SplitArtinianProd Rloc Kfld) (t : Fin k ⊕ Fin m) :
    coordAt x t = splitArtinianProdEquivPiSum x t :=
  rfl

/-- Evaluation of `coordAt` on a local index `Sum.inl i`. -/
@[simp, grind =]
theorem coordAt_inl (x : SplitArtinianProd Rloc Kfld) (i : Fin k) :
    coordAt x (Sum.inl i) = x.1 i :=
  rfl

/-- Evaluation of `coordAt` on a field index `Sum.inr j`. -/
@[simp, grind =]
theorem coordAt_inr (x : SplitArtinianProd Rloc Kfld) (j : Fin m) :
    coordAt x (Sum.inr j) = x.2 j :=
  rfl

/-- `coordAt` preserves zero. -/
@[simp]
theorem coordAt_zero (t : Fin k ⊕ Fin m) :
    coordAt (0 : SplitArtinianProd Rloc Kfld) t = 0 := by
  cases t <;> rfl

/-- `coordAt` preserves one. -/
@[simp]
theorem coordAt_one (t : Fin k ⊕ Fin m) :
    coordAt (1 : SplitArtinianProd Rloc Kfld) t = 1 := by
  cases t <;> rfl

/-- `coordAt` preserves addition. -/
@[simp]
theorem coordAt_add (x y : SplitArtinianProd Rloc Kfld) (t : Fin k ⊕ Fin m) :
    coordAt (x + y) t = coordAt x t + coordAt y t := by
  cases t <;> rfl

/-- `coordAt` preserves multiplication. -/
@[simp]
theorem coordAt_mul (x y : SplitArtinianProd Rloc Kfld) (t : Fin k ⊕ Fin m) :
    coordAt (x * y) t = coordAt x t * coordAt y t := by
  cases t <;> rfl

/-- Extensionality of elements in `SplitArtinianProd Rloc Kfld` via `coordAt`. -/
theorem ext_coordAt {x y : SplitArtinianProd Rloc Kfld}
    (h : ∀ t : Fin k ⊕ Fin m, coordAt x t = coordAt y t) : x = y :=
  Prod.ext (funext fun i ↦ h (Sum.inl i)) (funext fun j ↦ h (Sum.inr j))

/-- The non-unit coordinate support `\mathcal{N}(x) = {t | ¬ IsUnit (coordAt x t)}`. -/
def nonUnitSupport (x : SplitArtinianProd Rloc Kfld) : Set (Fin k ⊕ Fin m) :=
  {t | ¬ IsUnit (coordAt x t)}

/-- Definitional unfolding of `nonUnitSupport`. -/
theorem nonUnitSupport_def (x : SplitArtinianProd Rloc Kfld) :
    nonUnitSupport x = {t | ¬ IsUnit (coordAt x t)} :=
  rfl

/-- Membership characterization for `nonUnitSupport`. -/
@[simp, grind =]
theorem mem_nonUnitSupport_iff {x : SplitArtinianProd Rloc Kfld} {t : Fin k ⊕ Fin m} :
    t ∈ nonUnitSupport x ↔ ¬ IsUnit (coordAt x t) :=
  Iff.rfl

/-- On a field coordinate `Sum.inr j`, `Sum.inr j ∈ nonUnitSupport x` iff `x.2 j = 0`. -/
theorem inr_mem_nonUnitSupport_iff {x : SplitArtinianProd Rloc Kfld} {j : Fin m} :
    Sum.inr j ∈ nonUnitSupport x ↔ x.2 j = 0 := by
  rw [mem_nonUnitSupport_iff]
  change ¬ IsUnit (x.2 j) ↔ x.2 j = 0
  rw [isUnit_iff_ne_zero, not_not]

/-- The unit coordinate support `\mathcal{U}(x) = {t | IsUnit (coordAt x t)}`. -/
def unitSupport (x : SplitArtinianProd Rloc Kfld) : Set (Fin k ⊕ Fin m) :=
  {t | IsUnit (coordAt x t)}

/-- Definitional unfolding of `unitSupport`. -/
theorem unitSupport_def (x : SplitArtinianProd Rloc Kfld) :
    unitSupport x = {t | IsUnit (coordAt x t)} :=
  rfl

/-- Membership characterization for `unitSupport`. -/
@[simp, grind =]
theorem mem_unitSupport_iff {x : SplitArtinianProd Rloc Kfld} {t : Fin k ⊕ Fin m} :
    t ∈ unitSupport x ↔ IsUnit (coordAt x t) :=
  Iff.rfl

/-- `unitSupport x` is the complement of `nonUnitSupport x`. -/
theorem unitSupport_eq_compl_nonUnitSupport (x : SplitArtinianProd Rloc Kfld) :
    unitSupport x = (nonUnitSupport x)ᶜ := by
  ext t
  simp [mem_unitSupport_iff, mem_nonUnitSupport_iff]

/-- `nonUnitSupport x` is the complement of `unitSupport x`. -/
theorem nonUnitSupport_eq_compl_unitSupport (x : SplitArtinianProd Rloc Kfld) :
    nonUnitSupport x = (unitSupport x)ᶜ := by
  ext t
  simp [mem_unitSupport_iff, mem_nonUnitSupport_iff]

/-- An element of `SplitArtinianProd Rloc Kfld` is a unit iff every coordinate is a unit. -/
theorem isUnit_splitArtinianProd_iff {x : SplitArtinianProd Rloc Kfld} :
    IsUnit x ↔ ∀ t : Fin k ⊕ Fin m, IsUnit (coordAt x t) := by
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · have hmap : IsUnit (splitArtinianProdEquivPiSum x) := hx.map splitArtinianProdEquivPiSum
    rwa [Pi.isUnit_iff] at hmap
  · have hpi : IsUnit (splitArtinianProdEquivPiSum x) := Pi.isUnit_iff.mpr h
    simpa using hpi.map splitArtinianProdEquivPiSum.symm

/-- Singleton embedding `a e_i` of `a : Rloc i` into `SplitArtinianProd Rloc Kfld`. -/
noncomputable def locSingle (i : Fin k) (a : Rloc i) : SplitArtinianProd Rloc Kfld :=
  (Pi.single i a, 0)

/-- Definitional unfolding of `locSingle`. -/
theorem locSingle_def (i : Fin k) (a : Rloc i) :
    locSingle (Kfld := Kfld) i a = (Pi.single i a, 0) :=
  rfl

/-- First projection of `locSingle i a`. -/
@[simp, grind =]
theorem fst_locSingle (i : Fin k) (a : Rloc i) :
    (locSingle (Kfld := Kfld) i a).1 = Pi.single i a :=
  rfl

/-- Second projection of `locSingle i a`. -/
@[simp, grind =]
theorem snd_locSingle (i : Fin k) (a : Rloc i) :
    (locSingle (Kfld := Kfld) i a).2 = 0 :=
  rfl

/-- Diagonal local evaluation of `locSingle`. -/
theorem coordAt_locSingle_same (i : Fin k) (a : Rloc i) :
    coordAt (locSingle (Kfld := Kfld) i a) (Sum.inl i) = a := by
  change (Pi.single i a : ∀ i', Rloc i') i = a
  exact Pi.single_eq_same i a

/-- Off-diagonal local evaluation of `locSingle`. -/
theorem coordAt_locSingle_inl_of_ne {i i' : Fin k} (h : i' ≠ i) (a : Rloc i) :
    coordAt (locSingle (Kfld := Kfld) i a) (Sum.inl i') = 0 := by
  change (Pi.single i a : ∀ i'', Rloc i'') i' = 0
  exact Pi.single_eq_of_ne h a

/-- Field-coordinate evaluation of `locSingle`. -/
theorem coordAt_locSingle_inr (i : Fin k) (a : Rloc i) (j : Fin m) :
    coordAt (locSingle (Kfld := Kfld) i a) (Sum.inr j) = 0 :=
  rfl

/-- `locSingle i 0` is `0`. -/
@[simp]
theorem locSingle_zero (i : Fin k) :
    locSingle (Rloc := Rloc) (Kfld := Kfld) i 0 = 0 := by
  simp [locSingle_def]

/-- `locSingle i` preserves addition. -/
theorem locSingle_add (i : Fin k) (a b : Rloc i) :
    locSingle (Kfld := Kfld) i (a + b) = locSingle i a + locSingle i b := by
  simp [locSingle_def, Pi.single_add]

/-- Multiplication of `x` with `locSingle i a` selects coordinate `i`. -/
@[simp]
theorem mul_locSingle (x : SplitArtinianProd Rloc Kfld) (i : Fin k) (a : Rloc i) :
    x * locSingle i a = locSingle i (x.1 i * a) := by
  apply Prod.ext
  · ext i'
    by_cases h : i' = i
    · subst h; simp [locSingle_def]
    · simp [locSingle_def, Pi.single_eq_of_ne h]
  · simp [locSingle_def]

/-- Left multiplication by `locSingle i a` selects coordinate `i`. -/
@[simp]
theorem locSingle_mul (i : Fin k) (a : Rloc i) (x : SplitArtinianProd Rloc Kfld) :
    locSingle i a * x = locSingle i (a * x.1 i) := by
  rw [mul_comm, mul_locSingle, mul_comm]

/-- Product of `locSingle` at the same index. -/
theorem locSingle_mul_locSingle_same (i : Fin k) (a b : Rloc i) :
    locSingle (Kfld := Kfld) i a * locSingle i b = locSingle i (a * b) := by
  simp

/-- Product of `locSingle` at distinct indices is zero. -/
theorem locSingle_mul_locSingle_of_ne {i i' : Fin k} (h : i ≠ i') (a : Rloc i) (b : Rloc i') :
    locSingle (Kfld := Kfld) i a * locSingle i' b = 0 := by
  simp [Pi.single_eq_of_ne h.symm]

/-- `locSingle i` is injective. -/
theorem locSingle_injective (i : Fin k) :
    Function.Injective (locSingle (Rloc := Rloc) (Kfld := Kfld) i) := by
  intro a b h
  have h1 := congrArg (fun z ↦ z.1 i) h
  simpa using h1

/-- `locSingle i a = 0` iff `a = 0`. -/
@[simp]
theorem locSingle_eq_zero_iff {i : Fin k} {a : Rloc i} :
    locSingle (Kfld := Kfld) i a = 0 ↔ a = 0 :=
  ⟨fun h ↦ locSingle_injective i (h.trans (locSingle_zero i).symm), fun h ↦ by simp [h]⟩

/-- Singleton embedding `c ε_j` of `c : Kfld j` into `SplitArtinianProd Rloc Kfld`. -/
noncomputable def fldSingle (j : Fin m) (c : Kfld j) : SplitArtinianProd Rloc Kfld :=
  (0, Pi.single j c)

/-- Definitional unfolding of `fldSingle`. -/
theorem fldSingle_def (j : Fin m) (c : Kfld j) :
    fldSingle (Rloc := Rloc) j c = (0, Pi.single j c) :=
  rfl

/-- First projection of `fldSingle j c`. -/
@[simp, grind =]
theorem fst_fldSingle (j : Fin m) (c : Kfld j) :
    (fldSingle (Rloc := Rloc) j c).1 = 0 :=
  rfl

/-- Second projection of `fldSingle j c`. -/
@[simp, grind =]
theorem snd_fldSingle (j : Fin m) (c : Kfld j) :
    (fldSingle (Rloc := Rloc) j c).2 = Pi.single j c :=
  rfl

/-- Local-coordinate evaluation of `fldSingle`. -/
theorem coordAt_fldSingle_inl (j : Fin m) (c : Kfld j) (i : Fin k) :
    coordAt (fldSingle (Rloc := Rloc) j c) (Sum.inl i) = 0 :=
  rfl

/-- Diagonal field evaluation of `fldSingle`. -/
theorem coordAt_fldSingle_same (j : Fin m) (c : Kfld j) :
    coordAt (fldSingle (Rloc := Rloc) j c) (Sum.inr j) = c := by
  change (Pi.single j c : ∀ j', Kfld j') j = c
  exact Pi.single_eq_same j c

/-- Off-diagonal field evaluation of `fldSingle`. -/
theorem coordAt_fldSingle_inr_of_ne {j j' : Fin m} (h : j' ≠ j) (c : Kfld j) :
    coordAt (fldSingle (Rloc := Rloc) j c) (Sum.inr j') = 0 := by
  change (Pi.single j c : ∀ j'', Kfld j'') j' = 0
  exact Pi.single_eq_of_ne h c

/-- `fldSingle j 0` is `0`. -/
@[simp]
theorem fldSingle_zero (j : Fin m) :
    fldSingle (Rloc := Rloc) (Kfld := Kfld) j 0 = 0 := by
  simp [fldSingle_def]

/-- `fldSingle j` preserves addition. -/
theorem fldSingle_add (j : Fin m) (c d : Kfld j) :
    fldSingle (Rloc := Rloc) j (c + d) = fldSingle j c + fldSingle j d := by
  simp [fldSingle_def, Pi.single_add]

/-- Multiplication of `x` with `fldSingle j c` selects field coordinate `j`. -/
@[simp]
theorem mul_fldSingle (x : SplitArtinianProd Rloc Kfld) (j : Fin m) (c : Kfld j) :
    x * fldSingle j c = fldSingle j (x.2 j * c) := by
  apply Prod.ext
  · simp [fldSingle_def]
  · ext j'
    by_cases h : j' = j
    · subst h; simp [fldSingle_def]
    · simp [fldSingle_def, Pi.single_eq_of_ne h]

/-- Left multiplication by `fldSingle j c` selects field coordinate `j`. -/
@[simp]
theorem fldSingle_mul (j : Fin m) (c : Kfld j) (x : SplitArtinianProd Rloc Kfld) :
    fldSingle j c * x = fldSingle j (c * x.2 j) := by
  rw [mul_comm, mul_fldSingle, mul_comm]

/-- Product of `fldSingle` at the same index. -/
theorem fldSingle_mul_fldSingle_same (j : Fin m) (c d : Kfld j) :
    fldSingle (Rloc := Rloc) j c * fldSingle j d = fldSingle j (c * d) := by
  simp

/-- Product of `fldSingle` at distinct indices is zero. -/
theorem fldSingle_mul_fldSingle_of_ne {j j' : Fin m} (h : j ≠ j') (c : Kfld j) (d : Kfld j') :
    fldSingle (Rloc := Rloc) j c * fldSingle j' d = 0 := by
  simp [Pi.single_eq_of_ne h.symm]

/-- Any `locSingle` and `fldSingle` are orthogonal. -/
theorem locSingle_mul_fldSingle (i : Fin k) (a : Rloc i) (j : Fin m) (c : Kfld j) :
    locSingle (Kfld := Kfld) i a * fldSingle (Rloc := Rloc) j c = 0 := by
  simp

/-- Any `fldSingle` and `locSingle` are orthogonal. -/
theorem fldSingle_mul_locSingle (j : Fin m) (c : Kfld j) (i : Fin k) (a : Rloc i) :
    fldSingle (Rloc := Rloc) j c * locSingle (Kfld := Kfld) i a = 0 := by
  simp

/-- `fldSingle j` is injective. -/
theorem fldSingle_injective (j : Fin m) :
    Function.Injective (fldSingle (Rloc := Rloc) (Kfld := Kfld) j) := by
  intro c d h
  have h1 := congrArg (fun z ↦ z.2 j) h
  simpa using h1

/-- `fldSingle j c = 0` iff `c = 0`. -/
@[simp]
theorem fldSingle_eq_zero_iff {j : Fin m} {c : Kfld j} :
    fldSingle (Rloc := Rloc) j c = 0 ↔ c = 0 :=
  ⟨fun h ↦ fldSingle_injective j (h.trans (fldSingle_zero j).symm), fun h ↦ by simp [h]⟩

/-- The `j`-th field idempotent `ε_j = fldSingle j 1` in `SplitArtinianProd Rloc Kfld`. -/
noncomputable def fldIdem (j : Fin m) : SplitArtinianProd Rloc Kfld :=
  fldSingle j 1

/-- Definitional unfolding of `fldIdem`. -/
theorem fldIdem_def (j : Fin m) :
    fldIdem (Rloc := Rloc) (Kfld := Kfld) j = fldSingle j 1 :=
  rfl

/-- First projection of `fldIdem j`. -/
@[simp, grind =]
theorem fst_fldIdem (j : Fin m) :
    (fldIdem (Rloc := Rloc) (Kfld := Kfld) j).1 = 0 :=
  rfl

/-- Second projection of `fldIdem j`. -/
@[simp, grind =]
theorem snd_fldIdem (j : Fin m) :
    (fldIdem (Rloc := Rloc) (Kfld := Kfld) j).2 = Pi.single j 1 :=
  rfl

/-- Local-coordinate evaluation of `fldIdem j`. -/
theorem coordAt_fldIdem_inl (j : Fin m) (i : Fin k) :
    coordAt (fldIdem (Rloc := Rloc) (Kfld := Kfld) j) (Sum.inl i) = 0 :=
  rfl

/-- Diagonal field evaluation of `fldIdem j`. -/
theorem coordAt_fldIdem_same (j : Fin m) :
    coordAt (fldIdem (Rloc := Rloc) (Kfld := Kfld) j) (Sum.inr j) = 1 :=
  coordAt_fldSingle_same j 1

/-- Off-diagonal field evaluation of `fldIdem j`. -/
theorem coordAt_fldIdem_inr_of_ne {j j' : Fin m} (h : j' ≠ j) :
    coordAt (fldIdem (Rloc := Rloc) (Kfld := Kfld) j) (Sum.inr j') = 0 :=
  coordAt_fldSingle_inr_of_ne h 1

/-- `fldIdem j` is idempotent. -/
theorem fldIdem_mul_self (j : Fin m) :
    fldIdem (Rloc := Rloc) (Kfld := Kfld) j * fldIdem j = fldIdem j := by
  simp [fldIdem_def]

/-- Distinct field idempotents are orthogonal. -/
theorem fldIdem_mul_of_ne {j j' : Fin m} (h : j ≠ j') :
    fldIdem (Rloc := Rloc) (Kfld := Kfld) j * fldIdem j' = 0 := by
  rw [fldIdem_def, fldIdem_def, fldSingle_mul_fldSingle_of_ne h]

/-- `fldIdem j` is nonzero. -/
@[simp]
theorem fldIdem_ne_zero (j : Fin m) :
    fldIdem (Rloc := Rloc) (Kfld := Kfld) j ≠ 0 := by
  rw [fldIdem_def, ne_eq, fldSingle_eq_zero_iff]
  exact one_ne_zero

/-- `fldIdem` is injective on `Fin m`. -/
theorem fldIdem_injective :
    Function.Injective (fldIdem (Rloc := Rloc) (Kfld := Kfld)) := by
  intro j j' h
  by_contra hne
  have hmul : fldIdem (Rloc := Rloc) (Kfld := Kfld) j * fldIdem j' = 0 := fldIdem_mul_of_ne hne
  rw [← h, fldIdem_mul_self] at hmul
  exact fldIdem_ne_zero j hmul

/-- Right multiplication of `x` by `fldIdem j` gives `fldSingle j (x.2 j)`. -/
@[simp]
theorem mul_fldIdem (x : SplitArtinianProd Rloc Kfld) (j : Fin m) :
    x * fldIdem j = fldSingle j (x.2 j) := by
  simp [fldIdem_def]

/-- Left multiplication of `x` by `fldIdem j` gives `fldSingle j (x.2 j)`. -/
@[simp]
theorem fldIdem_mul (j : Fin m) (x : SplitArtinianProd Rloc Kfld) :
    fldIdem j * x = fldSingle j (x.2 j) := by
  simp [fldIdem_def]

/-- Equality of principal-ideal annihilators in `SplitArtinianProd Rloc Kfld` holds if and only if
it holds in every coordinate `t : Fin k ⊕ Fin m`. -/
theorem annihilator_span_singleton_splitArtinianProd_eq_iff
    {x y : SplitArtinianProd Rloc Kfld} :
    (Ideal.span {x}).annihilator = (Ideal.span {y}).annihilator ↔
      ∀ t : Fin k ⊕ Fin m,
        (Ideal.span {coordAt x t}).annihilator = (Ideal.span {coordAt y t}).annihilator := by
  let e := splitArtinianProdEquivPiSum (Rloc := Rloc) (Kfld := Kfld)
  have heq : (Ideal.span {x}).annihilator = (Ideal.span {y}).annihilator ↔
      (Ideal.span {e x}).annihilator = (Ideal.span {e y}).annihilator := by
    simp only [SetLike.ext_iff, Submodule.mem_annihilator_span_singleton, smul_eq_mul]
    refine ⟨fun h g ↦ ?_, fun h z ↦ ?_⟩
    · have hg := h (e.symm g)
      have hl : g * e x = 0 ↔ e.symm g * x = 0 := by
        rw [← e.symm.map_eq_zero_iff, map_mul, e.symm_apply_apply]
      have hr : g * e y = 0 ↔ e.symm g * y = 0 := by
        rw [← e.symm.map_eq_zero_iff, map_mul, e.symm_apply_apply]
      exact hl.trans (hg.trans hr.symm)
    · have hz := h (e z)
      have hl : z * x = 0 ↔ e z * e x = 0 := by
        rw [← map_mul, e.map_eq_zero_iff]
      have hr : z * y = 0 ↔ e z * e y = 0 := by
        rw [← map_mul, e.map_eq_zero_iff]
      exact hl.trans (hz.trans hr.symm)
  exact heq.trans annihilator_span_singleton_pi_eq_iff

/-- Two elements of `SplitArtinianProd Rloc Kfld` are associated if and only if they are
coordinatewise associated. -/
theorem associated_splitArtinianProd_iff {x y : SplitArtinianProd Rloc Kfld} :
    Associated x y ↔ ∀ t : Fin k ⊕ Fin m, Associated (coordAt x t) (coordAt y t) := by
  let e := splitArtinianProdEquivPiSum (Rloc := Rloc) (Kfld := Kfld)
  have heq : Associated x y ↔ Associated (e x) (e y) := by
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨Units.map e.toMonoidHom u, ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    · simpa [map_mul] using congrArg e hu
    · refine ⟨Units.map e.symm.toMonoidHom u, ?_⟩
      simpa [map_mul] using congrArg e.symm hu
  exact heq.trans associated_pi_iff

end SplitArtinianBasic

section SplitArtinianZeroDivisors

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ i, IsArtinianRing (Rloc i)] [∀ j, Field (Kfld j)]

/-- An element `x` of `SplitArtinianProd Rloc Kfld` is a zero divisor if and only if
`nonUnitSupport x` is nonempty. -/
theorem mem_zeroDivisors_splitArtinianProd_iff {x : SplitArtinianProd Rloc Kfld} :
    x ∈ Ring.zeroDivisors (SplitArtinianProd Rloc Kfld) ↔ (nonUnitSupport x).Nonempty := by
  rw [Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors,
    ← IsArtinianRing.isUnit_iff_mem_nonZeroDivisors, isUnit_splitArtinianProd_iff]
  push Not
  rfl

end SplitArtinianZeroDivisors

section SplitArtinianLocal

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)]

/-- On a local coordinate `Sum.inl i`, `Sum.inl i ∈ nonUnitSupport x` iff `x.1 i ∈ maximalIdeal`. -/
theorem inl_mem_nonUnitSupport_iff {x : SplitArtinianProd Rloc Kfld} {i : Fin k} :
    Sum.inl i ∈ nonUnitSupport x ↔ x.1 i ∈ IsLocalRing.maximalIdeal (Rloc i) := by
  rw [mem_nonUnitSupport_iff]
  change ¬ IsUnit (x.1 i) ↔ x.1 i ∈ IsLocalRing.maximalIdeal (Rloc i)
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

variable [∀ i, IsArtinianRing (Rloc i)]

/-- An element `x` of `SplitArtinianProd Rloc Kfld` lies in the nilradical if and only if every
local coordinate lies in its maximal ideal and the field component is `0`. -/
theorem mem_nilradical_splitArtinianProd_iff {x : SplitArtinianProd Rloc Kfld} :
    x ∈ nilradical (SplitArtinianProd Rloc Kfld) ↔
      (∀ i : Fin k, x.1 i ∈ IsLocalRing.maximalIdeal (Rloc i)) ∧ x.2 = 0 := by
  rw [mem_nilradical]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨fun i ↦ ?_, funext fun j ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [IsLocalRing.mem_maximalIdeal_iff_isNilpotent]
    exact ⟨n, by simpa using congrFun (congrArg Prod.fst hn) i⟩
  · have hj : (x.2 j) ^ n = 0 := by simpa using congrFun (congrArg Prod.snd hn) j
    exact pow_eq_zero_iff'.mp hj |>.1
  · have hnil : ∀ i : Fin k, ∃ n : ℕ, (x.1 i) ^ n = 0 := fun i ↦
      IsLocalRing.mem_maximalIdeal_iff_isNilpotent.mp (h1 i)
    choose fn hfn using hnil
    refine ⟨∑ i : Fin k, fn i + 1, Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)⟩
    · have hle : fn i ≤ ∑ i' : Fin k, fn i' + 1 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (Nat.le_succ _)
      simpa using pow_eq_zero_of_le hle (hfn i)
    · have hpos : ∑ i' : Fin k, fn i' + 1 ≠ 0 := Nat.succ_ne_zero _
      simp [h2, zero_pow hpos]

/-- An element `x` of `SplitArtinianProd Rloc Kfld` lies in the nilradical if and only if
`unitSupport x = ∅`. -/
theorem mem_nilradical_splitArtinianProd_iff_unitSupport_eq_empty
    {x : SplitArtinianProd Rloc Kfld} :
    x ∈ nilradical (SplitArtinianProd Rloc Kfld) ↔ unitSupport x = ∅ := by
  rw [mem_nilradical_splitArtinianProd_iff, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun ⟨h1, h2⟩ t ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, funext fun j ↦ ?_⟩⟩
  · cases t with
    | inl i =>
      rw [mem_unitSupport_iff]
      change ¬ IsUnit (x.1 i)
      exact (IsLocalRing.mem_maximalIdeal _).mp (h1 i)
    | inr j =>
      rw [mem_unitSupport_iff]
      change ¬ IsUnit (x.2 j)
      rw [h2, Pi.zero_apply]
      exact not_isUnit_zero
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact h (Sum.inl i)
  · by_contra hj
    exact h (Sum.inr j) ((isUnit_iff_ne_zero (a := x.2 j)).mpr hj)

/-- Under `∀ i, ¬ IsReduced (Rloc i)`, `SplitArtinianProd Rloc Kfld` is nontrivial and not a field
if and only if `1 ≤ k ∨ 2 ≤ m`. -/
theorem nontrivial_and_not_isField_splitArtinianProd_iff (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    (Nontrivial (SplitArtinianProd Rloc Kfld) ∧
      ¬ IsField (SplitArtinianProd Rloc Kfld)) ↔ (1 ≤ k ∨ 2 ≤ m) := by
  refine ⟨fun ⟨hNt, hNF⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hbad
    push Not at hbad
    obtain ⟨hk0, hm1⟩ := hbad
    have hk : k = 0 := by omega
    subst hk
    interval_cases m
    · exact not_nontrivial (SplitArtinianProd Rloc Kfld) hNt
    · let e1 : SplitArtinianProd Rloc Kfld ≃+* Kfld 0 :=
        (RingEquiv.zeroRingProd (∀ j : Fin 1, Kfld j) (∀ i : Fin 0, Rloc i)).symm.trans
          (RingEquiv.piUnique Kfld)
      exact hNF (e1.toMulEquiv.isField (Field.toIsField (Kfld 0)))
  · rcases h with hk1 | hm2
    · let i₀ : Fin k := ⟨0, hk1⟩
      have hNt : Nontrivial (SplitArtinianProd Rloc Kfld) :=
        ⟨⟨0, locSingle i₀ 1, fun h0 ↦ one_ne_zero (locSingle_eq_zero_iff.mp h0.symm)⟩⟩
      refine ⟨hNt, fun hF ↦ ?_⟩
      let _ : Field (SplitArtinianProd Rloc Kfld) := hF.toField
      obtain ⟨s, hs_ne⟩ := nonempty_nonZeroZeroDivisors_of_not_isReduced (hNR i₀)
      rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero] at hs_ne
      have hnu : ¬ IsUnit (locSingle (Kfld := Kfld) i₀ s) := by
        rw [isUnit_splitArtinianProd_iff]
        intro hall
        have hi := hall (Sum.inl i₀)
        rw [coordAt_locSingle_same] at hi
        exact (IsLocalRing.mem_maximalIdeal _).mp hs_ne.1 hi
      have hne0 : locSingle (Kfld := Kfld) i₀ s ≠ 0 :=
        mt locSingle_eq_zero_iff.mp hs_ne.2
      exact hnu (isUnit_iff_ne_zero.mpr hne0)
    · let j₀ : Fin m := ⟨0, by omega⟩
      let j₁ : Fin m := ⟨1, hm2⟩
      have hj01 : j₀ ≠ j₁ := fun h01 ↦ by
        have hv : (0 : ℕ) = 1 := congrArg Fin.val h01
        omega
      have hNt : Nontrivial (SplitArtinianProd Rloc Kfld) :=
        ⟨⟨0, fldIdem j₀, (fldIdem_ne_zero j₀).symm⟩⟩
      refine ⟨hNt, fun hF ↦ ?_⟩
      let _ : Field (SplitArtinianProd Rloc Kfld) := hF.toField
      have hmul : fldIdem (Rloc := Rloc) (Kfld := Kfld) j₀ * fldIdem j₁ = 0 :=
        fldIdem_mul_of_ne hj01
      rcases mul_eq_zero.mp hmul with h0 | h1
      · exact fldIdem_ne_zero j₀ h0
      · exact fldIdem_ne_zero j₁ h1

/-- `SplitArtinianProd Rloc Kfld` is Artinian Gorenstein if and only if each local factor `Rloc i`
is Gorenstein Artinian (every field factor `Kfld j` being automatically Gorenstein). -/
theorem isArtinianGorenstein_splitArtinianProd_iff :
    IsArtinianGorenstein (SplitArtinianProd Rloc Kfld) ↔
      ∀ i : Fin k, IsLocalRing.IsGorensteinArtin (Rloc i) := by
  rw [isArtinianGorenstein_prod_iff, isArtinianGorenstein_pi_iff, isArtinianGorenstein_pi_iff]
  refine ⟨fun ⟨hL, _⟩ i ↦ isArtinianGorenstein_local_iff.mp (hL i), fun hL ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · exact isArtinianGorenstein_local_iff.mpr (hL i)
  · exact fun j ↦ isArtinianGorenstein_of_field (Kfld j)

end SplitArtinianLocal

end SplitProductPresentation

end Papers.arxiv_2609_36021
