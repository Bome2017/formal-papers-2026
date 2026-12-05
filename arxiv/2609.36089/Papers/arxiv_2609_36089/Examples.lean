module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chencheng Zhang, "A note on inverse limits
   of injective modules", arXiv:2609.36089, https://arxiv.org/abs/2609.36089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_36089/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Papers.arxiv_2609_36089.CotorsionCriterion
public import Papers.arxiv_2609_36089.SplitPresentations

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Specializations and Concrete Witnesses: DVRs, `ℤ/pℤ`, Product Rings, and Uncountable Spectra

Following Section 1 (`inverse_limits_note.tex:L99-107`) and Section 3.2–3.3 of Chencheng Zhang,
*A note on inverse limits of injective modules* (`arXiv:2609.36089`), this module formalizes the
paper's explicit specializations and concrete witnesses demonstrating sharpness of every
hypothesis:

1. **Discrete valuation rings (`dvr_classC_eq_cotorsion`, `dvr_cotorsion_stabilization`)**
   (`inverse_limits_note.tex:L101`): for every discrete valuation ring `R`,
   `#(PrimeSpectrum R) ≤ ℵ₀` and `𝓒_R = Cot(R)`.
2. **`ℤ/pℤ ∈ 𝓒_ℤ \ 𝓛_ℤ` (`zmod_prime_mem_classC_and_not_mem_classL`)**
   (`inverse_limits_note.tex:L105-106`): for every prime `p`, `ZMod p` belongs to `𝓒_ℤ` (being
   `ℤ`-cotorsion) while `ZMod p ∉ 𝓛_ℤ` because every surjective image of `ZMod p` is annihilated by
   `p` whereas every `ℤ`-injective module is divisible, showing why Theorem C concerns the
   direct-summand closure `𝓒_R` rather than `𝓛_ℤ`.
3. **Non-domain hereditary Noetherian witness `ℤ × ℤ` (`int_prod_int_classC_eq_cotorsion`)**:
   concrete non-domain commutative Noetherian ring satisfying Theorem C (`¬ IsDomain (ℤ × ℤ)`,
   `TauCeti.globalDimension.{0} (ℤ × ℤ) ≤ 1`, `#(PrimeSpectrum (ℤ × ℤ)) ≤ ℵ₀`, and
   `𝓒_{ℤ × ℤ} = Cot(ℤ × ℤ)`).
4. **Uncountable-spectrum Dedekind polynomial ring (`UncountableField`,
   `uncountable_polynomial_strict_cotorsion`)**: concrete Dedekind domain `K₀[X]` over
   `K₀ = FractionRing (MvPolynomial (Set ℕ) ℚ)` satisfying `TauCeti.globalDimension.{0} K₀[X] ≤ 1`
   and `¬ #(PrimeSpectrum K₀[X]) ≤ ℵ₀`, hence `Cot(K₀[X]) ⊂ 𝓒_{K₀[X]}` strictly by Proposition 3.6
   and Theorem C.

## Main declarations

- `Papers.arxiv_2609_36089.dvr_card_primeSpectrum_le_aleph0`
- `Papers.arxiv_2609_36089.dvr_classC_eq_cotorsion`
- `Papers.arxiv_2609_36089.dvr_cotorsion_stabilization`
- `Papers.arxiv_2609_36089.isCotorsion_int_zmod_prime`
- `Papers.arxiv_2609_36089.zmod_prime_mem_classC_and_not_mem_classL`
- `Papers.arxiv_2609_36089.int_prod_int_classC_eq_cotorsion`
- `Papers.arxiv_2609_36089.UncountableField`
- `Papers.arxiv_2609_36089.uncountable_polynomial_strict_cotorsion`
-/

public section

noncomputable section

namespace Papers.arxiv_2609_36089

open CategoryTheory Polynomial
open scoped Cardinal

universe u

/-! ### Discrete Valuation Rings (`inverse_limits_note.tex:L101`) -/

section DiscreteValuationRings

/-- Every discrete valuation ring `R` has at most two prime ideals (`⊥` and the unique maximal
ideal), hence `#(PrimeSpectrum R) ≤ ℵ₀` (`inverse_limits_note.tex:L101`). -/
theorem dvr_card_primeSpectrum_le_aleph0 (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    #(PrimeSpectrum R) ≤ ℵ₀ := by
  rw [Cardinal.mk_le_aleph0_iff]
  let S : Set (Ideal R) := {⊥, IsLocalRing.maximalIdeal R}
  have hS_cnt : S.Countable :=
    (Set.countable_singleton ⊥).union (Set.countable_singleton _)
  have himg : Set.range PrimeSpectrum.asIdeal ⊆ S := by
    rintro _ ⟨p, rfl⟩
    by_cases hp0 : p.asIdeal = ⊥
    · exact Or.inl hp0
    · have hpMax : p.asIdeal.IsMaximal := p.isPrime.isMaximal hp0
      exact Or.inr (Set.mem_singleton_iff.mpr (IsLocalRing.eq_maximalIdeal hpMax))
  have _ : Countable (Set.range PrimeSpectrum.asIdeal) := (hS_cnt.mono himg).to_subtype
  exact Function.Injective.countable (f := Set.rangeFactorization PrimeSpectrum.asIdeal)
    fun _ _ h ↦ PrimeSpectrum.ext (congrArg Subtype.val h)

/-- **DVR Specialization of Proposition 3.7 and Theorem C** (`inverse_limits_note.tex:L101`):
for every discrete valuation ring `R`, `𝓒_R = Cot(R)`. -/
theorem dvr_classC_eq_cotorsion (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    ∀ (M : Type u) [AddCommGroup M] [Module R M],
      IsSummandOfCountableSurjectiveInjectiveLimit R M ↔ Module.IsCotorsion R M :=
  dedekind_classC_eq_cotorsion_iff_card_primeSpectrum_le_aleph0.mpr
    (dvr_card_primeSpectrum_le_aleph0 R)

/-- Every cotorsion module `C` over a discrete valuation ring `R` stabilizes into `𝓛_R` via an
injective module `D` with `D × C ∈ 𝓛_R` (`inverse_limits_note.tex:L96-101`). -/
theorem dvr_cotorsion_stabilization (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (C : Type u) [AddCommGroup C] [Module R C]
    (hC : Module.IsCotorsion R C) :
    ∃ (D : Type u) (_ : AddCommGroup D) (_ : Module R D),
      Module.Injective R D ∧ IsCountableSurjectiveInjectiveLimit R (D × C) :=
  exists_injective_prod_mem_classL_of_isCotorsion hC

end DiscreteValuationRings

/-! ### Strict Separation `ℤ/pℤ ∈ 𝓒_ℤ \ 𝓛_ℤ` (`inverse_limits_note.tex:L105-106`) -/

section ZModPrimeSeparation

private theorem ext_mk₀_nsmul {R : Type u} [Ring R] {X Y : ModuleCat.{u} R} (f : X ⟶ Y) :
    ∀ k : ℕ, Abelian.Ext.mk₀ (k • f) = k • Abelian.Ext.mk₀ f
  | 0 => by rw [zero_smul, zero_smul, Abelian.Ext.mk₀_zero]
  | k + 1 => by
      rw [succ_nsmul, succ_nsmul, Abelian.Ext.mk₀_add, ext_mk₀_nsmul f k]

private theorem ext_nsmul_comp {R : Type u} [Ring R] {X Y Z : ModuleCat.{u} R} {a b c : ℕ}
    (x : Abelian.Ext.{u} X Y a) (y : Abelian.Ext.{u} Y Z b) (h : a + b = c) :
    ∀ k : ℕ, (k • x).comp y h = k • (x.comp y h)
  | 0 => by rw [zero_smul, zero_smul, Abelian.Ext.zero_comp]
  | k + 1 => by
      rw [succ_nsmul, succ_nsmul, Abelian.Ext.add_comp, ext_nsmul_comp x y h k]

private theorem ext_comp_nsmul {R : Type u} [Ring R] {X Y Z : ModuleCat.{u} R} {a b c : ℕ}
    (x : Abelian.Ext.{u} X Y a) (y : Abelian.Ext.{u} Y Z b) (h : a + b = c) :
    ∀ k : ℕ, x.comp (k • y) h = k • (x.comp y h)
  | 0 => by rw [zero_smul, zero_smul, Abelian.Ext.comp_zero]
  | k + 1 => by
      rw [succ_nsmul, succ_nsmul, Abelian.Ext.comp_add, ext_comp_nsmul x y h k]

/-- For every prime `p`, `ZMod p` is a cotorsion `ℤ`-module (`inverse_limits_note.tex:L106`). -/
theorem isCotorsion_int_zmod_prime (p : ℕ) [hp : Fact p.Prime] :
    Module.IsCotorsion ℤ (ZMod p) := by
  rw [isCotorsion_iff_ext_one_fractionRing_subsingleton (R := ℤ) (K := ℚ)]
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  suffices ∀ e : Abelian.Ext.{0} (ModuleCat.of ℤ ℚ) (ModuleCat.of ℤ (ZMod p)) 1, e = 0 by
    rw [this e₁, this e₂]
  intro e
  have hp_ne0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let invP : ℚ →ₗ[ℤ] ℚ :=
    { toFun := fun q ↦ q / (p : ℚ)
      map_add' := fun q₁ q₂ ↦ add_div q₁ q₂ (p : ℚ)
      map_smul' := fun n q ↦ by
        change ((n : ℚ) * q) / (p : ℚ) = (n : ℚ) * (q / (p : ℚ))
        ring }
  have hp_invP : p • ModuleCat.ofHom invP = 𝟙 (ModuleCat.of ℤ ℚ) := by
    apply ModuleCat.hom_ext
    ext q
    change p • (q / (p : ℚ)) = q
    rw [nsmul_eq_mul, mul_div_cancel₀ q hp_ne0]
  have hp_zmod : p • (𝟙 (ModuleCat.of ℤ (ZMod p))) = 0 := by
    apply ModuleCat.hom_ext
    ext z
    change p • z = 0
    rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul]
  calc
    e = (Abelian.Ext.mk₀ (𝟙 (ModuleCat.of ℤ ℚ))).comp e (zero_add 1) := e.mk₀_id_comp.symm
    _ = (Abelian.Ext.mk₀ (p • ModuleCat.ofHom invP)).comp e (zero_add 1) := by rw [hp_invP]
    _ = (p • Abelian.Ext.mk₀ (ModuleCat.ofHom invP)).comp e (zero_add 1) := by
          rw [ext_mk₀_nsmul]
    _ = p • ((Abelian.Ext.mk₀ (ModuleCat.ofHom invP)).comp e (zero_add 1)) :=
          ext_nsmul_comp _ e (zero_add 1) p
    _ = p • (((Abelian.Ext.mk₀ (ModuleCat.ofHom invP)).comp e (zero_add 1)).comp
          (Abelian.Ext.mk₀ (𝟙 (ModuleCat.of ℤ (ZMod p)))) (add_zero 1)) := by
          rw [Abelian.Ext.comp_mk₀_id]
    _ = ((Abelian.Ext.mk₀ (ModuleCat.ofHom invP)).comp e (zero_add 1)).comp
          (p • Abelian.Ext.mk₀ (𝟙 (ModuleCat.of ℤ (ZMod p)))) (add_zero 1) :=
          (ext_comp_nsmul _ _ (add_zero 1) p).symm
    _ = ((Abelian.Ext.mk₀ (ModuleCat.ofHom invP)).comp e (zero_add 1)).comp
          (Abelian.Ext.mk₀ (p • 𝟙 (ModuleCat.of ℤ (ZMod p)))) (add_zero 1) := by
          rw [ext_mk₀_nsmul]
    _ = ((Abelian.Ext.mk₀ (ModuleCat.ofHom invP)).comp e (zero_add 1)).comp
          (Abelian.Ext.mk₀ 0) (add_zero 1) := by rw [hp_zmod]
    _ = 0 := by rw [Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

/-- **Sharpness of Direct-Summand Closure (`ℤ/pℤ ∈ 𝓒_ℤ \ 𝓛_ℤ`)**
(`inverse_limits_note.tex:L105-106`): for every prime `p`, the finite cyclic group `ZMod p` belongs
to `𝓒_ℤ` (`IsSummandOfCountableSurjectiveInjectiveLimit ℤ (ZMod p)`) but does not belong to `𝓛_ℤ`
(`¬ IsCountableSurjectiveInjectiveLimit ℤ (ZMod p)`). -/
theorem zmod_prime_mem_classC_and_not_mem_classL (p : ℕ) [hp : Fact p.Prime] :
    IsSummandOfCountableSurjectiveInjectiveLimit ℤ (ZMod p) ∧
      ¬ IsCountableSurjectiveInjectiveLimit ℤ (ZMod p) := by
  have hSpecInt : #(PrimeSpectrum ℤ) ≤ ℵ₀ := by
    rw [card_primeSpectrum_le_aleph0_iff_countable_span_fractionRing (R := ℤ) (K := ℚ)]
    refine ⟨Set.univ, Set.countable_univ, ?_⟩
    rw [Submodule.span_univ]
  have hMemC : IsSummandOfCountableSurjectiveInjectiveLimit ℤ (ZMod p) :=
    (dedekind_classC_eq_cotorsion_iff_card_primeSpectrum_le_aleph0.mpr hSpecInt (ZMod p)).mpr
      (isCotorsion_int_zmod_prime p)
  refine ⟨hMemC, fun hMemL ↦ ?_⟩
  obtain ⟨I, _, instMod, hInj, transP, hSurj, ⟨eZ⟩⟩ :=
    isCountableSurjectiveInjectiveLimit_iff_exists_tower.mp hMemL
  have _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.out.ne_one
  have h1_ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have he1_ne0 : eZ 1 ≠ 0 := fun h0 ↦ h1_ne0 (eZ.injective (h0.trans (map_zero eZ).symm))
  have hex_coord : ∃ n : ℕ, (eZ 1).1 n ≠ 0 := by
    by_contra! hall0
    exact he1_ne0 (Subtype.ext (funext hall0))
  obtain ⟨n, hn_ne0⟩ := hex_coord
  have _ : Module.Injective ℤ (I n) := hInj n
  have hp_int_ne0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨liftP, hliftP⟩ := Module.Injective.out (LinearMap.mulLeft ℤ (p : ℤ))
    (mul_right_injective₀ hp_int_ne0) (LinearMap.toSpanSingleton ℤ (I n) ((eZ 1).1 n))
  let q : I n := liftP 1
  have hdiv_eq : p • q = (eZ 1).1 n := by
    have h1 := hliftP 1
    rw [LinearMap.mulLeft_apply, LinearMap.toSpanSingleton_apply, mul_one,
      (instMod n).one_smul] at h1
    have hsmul : liftP (p • (1 : ℤ)) = p • q := map_nsmul liftP p 1
    rw [nsmul_eq_mul, mul_one] at hsmul
    exact hsmul.symm.trans h1
  obtain ⟨t, ht⟩ := surjective_towerLimitProj hSurj n q
  let x : ZMod p := eZ.symm t
  have hpx0 : p • x = 0 := by
    rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul]
  have hq_zero : p • q = 0 := by
    have htx : t = eZ x := (eZ.apply_symm_apply t).symm
    rw [← ht, htx, ← map_nsmul, ← map_nsmul, hpx0, map_zero, map_zero]
  exact hn_ne0 (hdiv_eq.symm.trans hq_zero)

end ZModPrimeSeparation

/-! ### Non-Domain Commutative Noetherian Witness `ℤ × ℤ` (`inverse_limits_note.tex:L87-97`) -/

section NonDomainWitness

/-- Concrete non-domain witness for **Theorem C**: `ℤ × ℤ` is a nontrivial commutative Noetherian
ring that is not an integral domain, has `TauCeti.globalDimension.{0} (ℤ × ℤ) ≤ 1` and
`#(PrimeSpectrum (ℤ × ℤ)) ≤ ℵ₀`, and satisfies `𝓒_{ℤ × ℤ} = Cot(ℤ × ℤ)`. -/
theorem int_prod_int_classC_eq_cotorsion :
    ¬ IsDomain (ℤ × ℤ) ∧
      TauCeti.globalDimension.{0} (ℤ × ℤ) ≤ 1 ∧
      #(PrimeSpectrum (ℤ × ℤ)) ≤ ℵ₀ ∧
      (∀ (M : Type 0) [AddCommGroup M] [Module (ℤ × ℤ) M],
        IsSummandOfCountableSurjectiveInjectiveLimit (ℤ × ℤ) M ↔
          Module.IsCotorsion (ℤ × ℤ) M) := by
  have hNotDom : ¬ IsDomain (ℤ × ℤ) := fun hDom ↦ by
    have _ := hDom
    have hmul : ((1 : ℤ), (0 : ℤ)) * (0, 1) = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
    rcases mul_eq_zero.mp hmul with h10 | h01
    · exact one_ne_zero (congrArg Prod.fst h10)
    · exact one_ne_zero (congrArg Prod.snd h01)
  have _ : IsNoetherianRing (ℤ × ℤ) :=
    prod_isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  have hgldim : TauCeti.globalDimension.{0} (ℤ × ℤ) ≤ 1 := by
    rw [globalDimension_le_one_iff_forall_projective_ideal, prod_forall_projective_ideal_iff]
    exact ⟨IsDedekindDomain.forall_projective_ideal, IsDedekindDomain.forall_projective_ideal⟩
  have hSpecZ : #(PrimeSpectrum ℤ) ≤ ℵ₀ := by
    rw [card_primeSpectrum_le_aleph0_iff_countable_span_fractionRing (R := ℤ) (K := ℚ)]
    exact ⟨Set.univ, Set.countable_univ, Submodule.span_univ⟩
  have hSpecProd : #(PrimeSpectrum (ℤ × ℤ)) ≤ ℵ₀ :=
    prod_card_primeSpectrum_le_aleph0_iff.mpr ⟨hSpecZ, hSpecZ⟩
  exact ⟨hNotDom, hgldim, hSpecProd, theorem_c.mpr ⟨hgldim, hSpecProd⟩⟩

end NonDomainWitness

/-! ### Uncountable-Spectrum Dedekind Polynomial Witness (`inverse_limits_note.tex:L424-428`) -/

section UncountableSpectrumWitness

/-- Purely algebraic uncountable field `FractionRing (MvPolynomial (Set ℕ) ℚ)` in `Type 0`. -/
abbrev UncountableField : Type 0 :=
  FractionRing (MvPolynomial (Set ℕ) ℚ)

/-- Concrete Dedekind domain `K₀[X]` (`K₀ = UncountableField`) with `gldim K₀[X] ≤ 1` and
uncountable prime spectrum, witnessing Proposition 3.6 and the necessity of
`#(PrimeSpectrum R) ≤ ℵ₀` in Proposition 3.7 and Theorem C. -/
theorem uncountable_polynomial_strict_cotorsion :
    IsDedekindDomain (Polynomial UncountableField) ∧
      TauCeti.globalDimension.{0} (Polynomial UncountableField) ≤ 1 ∧
      ¬ #(PrimeSpectrum (Polynomial UncountableField)) ≤ ℵ₀ ∧
      ∃ (M : Type 0) (_ : AddCommGroup M) (_ : Module (Polynomial UncountableField) M),
        IsCountableSurjectiveInjectiveLimit (Polynomial UncountableField) M ∧
        IsSummandOfCountableSurjectiveInjectiveLimit (Polynomial UncountableField) M ∧
        ¬ Module.IsCotorsion (Polynomial UncountableField) M := by
  let P0 := MvPolynomial (Set ℕ) ℚ
  let K0 := UncountableField
  have hinj_set : Function.Injective
      (fun S : Set ℕ ↦ (⟨RingHom.ker (Polynomial.evalRingHom
        (algebraMap P0 K0 (MvPolynomial.X S))),
        RingHom.ker_isPrime _⟩ : PrimeSpectrum (Polynomial K0))) := by
    intro S₁ S₂ h
    have hker : RingHom.ker (Polynomial.evalRingHom (algebraMap P0 K0 (MvPolynomial.X S₁))) =
        RingHom.ker (Polynomial.evalRingHom (algebraMap P0 K0 (MvPolynomial.X S₂))) :=
      congrArg PrimeSpectrum.asIdeal h
    let c₁ : K0 := algebraMap P0 K0 (MvPolynomial.X S₁)
    let c₂ : K0 := algebraMap P0 K0 (MvPolynomial.X S₂)
    have hmem₁ : Polynomial.X - Polynomial.C c₁ ∈
        RingHom.ker (Polynomial.evalRingHom c₁) := by
      change Polynomial.eval c₁ (Polynomial.X - Polynomial.C c₁) = 0
      simp
    have hmem₂ : Polynomial.X - Polynomial.C c₁ ∈
        RingHom.ker (Polynomial.evalRingHom c₂) := hker ▸ hmem₁
    have heval₂ : c₂ - c₁ = 0 := by
      simpa using (hmem₂ : Polynomial.eval c₂ (Polynomial.X - Polynomial.C c₁) = 0)
    have hc : c₁ = c₂ := (sub_eq_zero.mp heval₂).symm
    exact MvPolynomial.X_injective (IsFractionRing.injective P0 K0 hc)
  have hUncnt : ¬ #(PrimeSpectrum (Polynomial K0)) ≤ ℵ₀ := fun hle ↦ by
    have hle_set : #(Set ℕ) ≤ #(PrimeSpectrum (Polynomial K0)) :=
      Cardinal.mk_le_of_injective hinj_set
    have hlt : ℵ₀ < #(Set ℕ) := by
      rw [Cardinal.mk_set_nat]
      exact Cardinal.aleph0_lt_continuum
    exact not_lt_of_ge (hle_set.trans hle) hlt
  let F0 := FractionRing (Polynomial K0)
  obtain ⟨hBL, hBC, hBnotCot⟩ :=
    exists_mem_classC_and_not_isCotorsion_of_uncountable_primeSpectrum
      (R := Polynomial K0) (K := F0) hUncnt
  exact ⟨inferInstance, IsDedekindDomain.globalDimension_le_one, hUncnt,
    eventualIntegerSubmodule (Polynomial K0) F0, inferInstance, inferInstance,
    hBL, hBC, hBnotCot⟩

end UncountableSpectrumWitness

end Papers.arxiv_2609_36089

end
