module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet-Hoang Tran, Thieu N. Vo,
   and Tan M. Nguyen, "A one-dimensional coherent domain with non-Prüfer integral
   closure", arXiv:2609.21013 (v1), https://arxiv.org/abs/2609.21013v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.RingTheory.MultiplicativeIdeal.FiniteConductor
public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer
public import TauCeti.RingTheory.Coherent.Basic
public import Mathlib.RingTheory.KrullDimension.Basic

import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Papers.arxiv_2609_21013.PruferOverrings

/-!
# Finite-Conductor and Coherent Normal Criteria in Krull Dimension One

This module formalizes the finite-conductor and coherence criteria for one-dimensional integrally
closed domains, the Guerrieri–Loper non-finitely-generated principal-intersection obstruction, and
the resulting contrapositives when the integral closure of a one-dimensional coherent domain is
not Prüfer (all declarations live inside `Papers.arxiv_2609_21013` and are proved under standard
Lean axioms):

1. **Finite-conductor domains (`Ring.IsFiniteConductorDomain`)**:
   using the canonical `Ring.IsFiniteConductorDomain` class from
   `PaperLib.RingTheory.MultiplicativeIdeal.FiniteConductor`, every field (`IsField F`) is a
   finite-conductor domain (`isFiniteConductorDomain_of_isField`), and every prime localization
   `Localization.AtPrime P` of a finite-conductor domain is finite-conductor
   (`isFiniteConductorDomain_localization_atPrime`).
2. **One-dimensional normal criteria and Guerrieri–Loper obstruction**:
   every one-dimensional local integrally closed finite-conductor domain is a valuation domain
   (`valuationRing_of_isLocalRing_isIntegrallyClosed_isFiniteConductorDomain`). Consequently, any
   integrally closed domain of Krull dimension at most one whose prime localizations are
   finite-conductor — and in particular any coherent integrally closed domain of Krull dimension
   at most one (Papick 1979, Corollary 11) — is a Prüfer domain
   (`isPruferDomain_of_forall_prime_isFiniteConductorDomain_of_isIntegrallyClosed`,
   `isPruferDomain_of_isCoherentRing_of_isIntegrallyClosed`). In the converse direction
   (Guerrieri–Loper 2021, Remark 2.2), in a one-dimensional integrally closed local domain $S$
   that is not a valuation/Prüfer domain, the intersection $(a) \cap (b)$ of any two
   incomparable principal ideals is not finitely generated, and such incomparable pairs exist
   (`not_fg_inf_span_singleton_of_not_valuationRing`,
   `not_fg_inf_span_singleton_of_not_isPruferDomain`,
   `exists_incomparable_not_fg_inf_span_singleton_of_not_isPruferDomain`).
3. **Module-finite overrings and contrapositives for non-Prüfer integral closure**:
   any module-finite overring of a coherent domain is coherent
   (`isCoherentRing_of_module_finite_overring`), so a one-dimensional coherent domain whose
   integral closure $B = \mathrm{integralClosure}(R, K)$ is module-finite over $R$ has Prüfer
   integral closure (`isPruferDomain_integralClosure_of_module_finite`). When $B$ is not Prüfer,
   $R$ cannot be integrally closed (`not_isIntegrallyClosed_of_not_isPruferDomain_integralClosure`),
   $B$ cannot be module-finite over $R$
   (`not_module_finite_integralClosure_of_not_isPruferDomain`), $B$ cannot be coherent
   (`not_isCoherentRing_integralClosure_of_not_isPruferDomain`), $B$ cannot be finite-conductor
   (`not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain`), and $B$ has a maximal
   (hence prime) ideal $\mathfrak{n}$ at which $B_{\mathfrak{n}}$ is not finite-conductor
   (`exists_isMaximal_not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain`,
   `exists_isPrime_not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain`).
4. **Concrete non-vacuity check**:
   the ring of integers $\mathbb{Z}$ satisfies `Ring.IsFiniteConductorDomain ℤ ∧ IsPruferDomain ℤ`
   (`isFiniteConductorDomain_and_isPruferDomain_int`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2609_21013`.

- `isFiniteConductorDomain_of_isField`, `isFiniteConductorDomain_localization_atPrime`
- `valuationRing_of_isLocalRing_isIntegrallyClosed_isFiniteConductorDomain`,
  `isPruferDomain_of_forall_prime_isFiniteConductorDomain_of_isIntegrallyClosed`,
  `isPruferDomain_of_isCoherentRing_of_isIntegrallyClosed`
- `not_fg_inf_span_singleton_of_not_valuationRing`,
  `not_fg_inf_span_singleton_of_not_isPruferDomain`,
  `exists_incomparable_not_fg_inf_span_singleton_of_not_isPruferDomain`
- `isCoherentRing_of_module_finite_overring`,
  `isPruferDomain_integralClosure_of_module_finite`,
  `not_isIntegrallyClosed_of_not_isPruferDomain_integralClosure`,
  `not_module_finite_integralClosure_of_not_isPruferDomain`,
  `not_isCoherentRing_integralClosure_of_not_isPruferDomain`,
  `exists_isMaximal_not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain`,
  `exists_isPrime_not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain`,
  `not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain`
- `isFiniteConductorDomain_and_isPruferDomain_int`

## Source correspondence

- `main.tex` (lines 91–92):
  `isPruferDomain_of_isCoherentRing_of_isIntegrallyClosed`.
- `main.tex` (lines 122–125):
  `not_fg_inf_span_singleton_of_not_valuationRing`,
  `not_fg_inf_span_singleton_of_not_isPruferDomain`,
  `exists_incomparable_not_fg_inf_span_singleton_of_not_isPruferDomain`.
- `literature.tex` (lines 15–41):
  `isFiniteConductorDomain_localization_atPrime`,
  `isPruferDomain_of_forall_prime_isFiniteConductorDomain_of_isIntegrallyClosed`,
  `isCoherentRing_of_module_finite_overring`.
- `literature.tex` (lines 78–89):
  `isPruferDomain_of_isCoherentRing_of_isIntegrallyClosed`,
  `isPruferDomain_of_forall_prime_isFiniteConductorDomain_of_isIntegrallyClosed`,
  `isPruferDomain_integralClosure_of_module_finite`.
- `literature.tex` (lines 135–140):
  `not_isIntegrallyClosed_of_not_isPruferDomain_integralClosure`,
  `not_module_finite_integralClosure_of_not_isPruferDomain`,
  `not_isCoherentRing_integralClosure_of_not_isPruferDomain`,
  `exists_isMaximal_not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain`,
  `exists_isPrime_not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain`,
  `not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain`,
  `not_fg_inf_span_singleton_of_not_isPruferDomain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21013

open scoped nonZeroDivisors

/-! ### Finite-conductor domains and prime localizations -/

section FiniteConductor

/-- Every field (`IsField F`) is a finite-conductor domain. -/
theorem isFiniteConductorDomain_of_isField {F : Type*} [CommRing F] [IsDomain F] (hF : IsField F) :
    Ring.IsFiniteConductorDomain F := by
  rw [Ring.isFiniteConductorDomain_iff_ideal_inf_fg]
  intro a b
  by_cases ha : a = 0
  · subst ha
    rw [Ideal.span_singleton_eq_bot.mpr rfl, bot_inf_eq]
    exact Submodule.fg_bot
  · by_cases hb : b = 0
    · subst hb
      rw [Ideal.span_singleton_eq_bot.mpr rfl, inf_bot_eq]
      exact Submodule.fg_bot
    · obtain ⟨ua, hua⟩ := hF.mul_inv_cancel ha
      obtain ⟨ub, hub⟩ := hF.mul_inv_cancel hb
      have htop_a : Ideal.span {a} = ⊤ :=
        (Ideal.eq_top_iff_one _).mpr (hua ▸ Ideal.mul_mem_right ua _ (Ideal.subset_span rfl))
      have htop_b : Ideal.span {b} = ⊤ :=
        (Ideal.eq_top_iff_one _).mpr (hub ▸ Ideal.mul_mem_right ub _ (Ideal.subset_span rfl))
      rw [htop_a, htop_b, top_inf_eq]
      exact ⟨{1}, by simp⟩

/-- Every prime localization `Localization.AtPrime P` of a finite-conductor integral domain is a
finite-conductor domain. -/
theorem isFiniteConductorDomain_localization_atPrime {D : Type*} [CommRing D] [IsDomain D]
    [Ring.IsFiniteConductorDomain D] (P : Ideal D) [P.IsPrime] :
    Ring.IsFiniteConductorDomain (Localization.AtPrime P) :=
  Localization.isFiniteConductorDomain_of_le_nonZeroDivisors P.primeCompl_le_nonZeroDivisors

end FiniteConductor

/-! ### One-dimensional normal criteria and Guerrieri–Loper obstruction -/

section OneDimNormalCriteria

private theorem ideal_span_pair_zero_left {S : Type*} [CommRing S] (b : S) :
    Ideal.span ({(0 : S), b} : Set S) = Ideal.span {b} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro x (rfl | hx)
    · exact Ideal.zero_mem _
    · exact Ideal.subset_span hx
  · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp))

private theorem ideal_span_pair_zero_right {S : Type*} [CommRing S] (a : S) :
    Ideal.span ({a, (0 : S)} : Set S) = Ideal.span {a} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro x (rfl | hx)
    · exact Ideal.subset_span rfl
    · rw [Set.mem_singleton_iff.mp hx]
      exact Ideal.zero_mem _
  · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp))

private theorem isUnit_coeIdeal_span_singleton {S K : Type*} [CommRing S] [Field K]
    [Algebra S K] [IsFractionRing S K] {c : S} (hc : c ≠ 0) :
    IsUnit (Ideal.span {c} : FractionalIdeal S⁰ K) := by
  have hcK : algebraMap S K c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr hc
  rw [FractionalIdeal.coeIdeal_span_singleton]
  refine IsUnit.of_mul_eq_one (FractionalIdeal.spanSingleton S⁰ (algebraMap S K c)⁻¹) ?_
  rw [← map_mul, mul_inv_cancel₀ hcK, map_one]

private theorem one_div_span_pair_fg {S K : Type*} [CommRing S] [IsDomain S] [Field K]
    [Algebra S K] [IsFractionRing S K] {a b : S}
    (hfg : (Ideal.span {a} ⊓ Ideal.span {b} : Ideal S).FG) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((1 / (Ideal.span ({a, b} : Set S) : FractionalIdeal S⁰ K) : FractionalIdeal S⁰ K) :
      Submodule S K).FG := by
  let I : Ideal S := Ideal.span ({a, b} : Set S)
  let IFr : FractionalIdeal S⁰ K := (I : FractionalIdeal S⁰ K)
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have haI : a ∈ I := Ideal.subset_span (Set.mem_insert a _)
    rw [hbot, Ideal.mem_bot] at haI
    exact ha haI
  have hIFr_ne : IFr ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hI_ne
  have haK : algebraMap S K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr ha
  let M : Ideal S := Submodule.comap (LinearMap.mulLeft S b) (Ideal.span {a})
  let ψ : M →ₗ[S] ↥(Ideal.span {a} ⊓ Ideal.span {b} : Ideal S) :=
    { toFun := fun c ↦ ⟨b * c.1, c.2, Ideal.mem_span_singleton.mpr ⟨c.1, rfl⟩⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext (mul_add b c₁.1 c₂.1)
      map_smul' := fun r c ↦ Subtype.ext (by simp [mul_left_comm]) }
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨fun c₁ c₂ h ↦ Subtype.ext (mul_left_cancel₀ hb (congrArg Subtype.val h)), ?_⟩
    rintro ⟨z, hza, hzb⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hzb
    exact ⟨⟨c, hza⟩, Subtype.ext rfl⟩
  let e : M ≃ₗ[S] ↥(Ideal.span {a} ⊓ Ideal.span {b} : Ideal S) :=
    LinearEquiv.ofBijective ψ hψ_bij
  have hM_fin : Module.Finite S M := by
    have : Module.Finite S ↥(Ideal.span {a} ⊓ Ideal.span {b} : Ideal S) :=
      Module.Finite.iff_fg.mpr hfg
    exact Module.Finite.equiv e.symm
  let Φ : M →ₗ[S] K :=
    { toFun := fun c ↦ algebraMap S K c.1 / algebraMap S K a
      map_add' := fun c₁ c₂ ↦ by simp [map_add, add_div]
      map_smul' := fun r c ↦ by simp [Algebra.smul_def, mul_div_assoc] }
  have hrange : LinearMap.range Φ =
      ((1 / IFr : FractionalIdeal S⁰ K) : Submodule S K) := by
    ext t
    rw [LinearMap.mem_range, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.mem_div_iff_of_ne_zero hIFr_ne]
    constructor
    · rintro ⟨⟨c, hc⟩, rfl⟩ z hz
      obtain ⟨r, hrI, rfl⟩ := (FractionalIdeal.mem_coeIdeal S⁰).mp hz
      have hrc : r ∈ Ideal.span ({a, b} : Set S) := hrI
      rw [Ideal.mem_span_pair] at hrc
      obtain ⟨u, v, rfl⟩ := hrc
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hc
      have heq : (algebraMap S K c / algebraMap S K a) * algebraMap S K (u * a + v * b) =
          algebraMap S K (u * c + v * d) := by
        have hd_mul : b * c = a * d := hd
        calc (algebraMap S K c / algebraMap S K a) * algebraMap S K (u * a + v * b)
            = algebraMap S K u * (algebraMap S K c * algebraMap S K a / algebraMap S K a) +
                algebraMap S K v * (algebraMap S K (b * c) / algebraMap S K a) := by
              simp only [map_add, map_mul]
              ring
          _ = algebraMap S K u * algebraMap S K c +
                algebraMap S K v * (algebraMap S K (a * d) / algebraMap S K a) := by
              rw [mul_div_cancel_right₀ _ haK, hd_mul]
          _ = algebraMap S K (u * c + v * d) := by
              rw [map_mul, mul_div_cancel_left₀ _ haK]
              simp only [map_add, map_mul]
      change (algebraMap S K c / algebraMap S K a) * algebraMap S K (u * a + v * b) ∈
        (1 : FractionalIdeal S⁰ K)
      rw [heq]
      exact FractionalIdeal.coe_mem_one S⁰ (u * c + v * d)
    · intro ht
      have hta := ht (algebraMap S K a) (FractionalIdeal.mem_coeIdeal_of_mem S⁰
        (Ideal.subset_span (by simp)))
      have htb := ht (algebraMap S K b) (FractionalIdeal.mem_coeIdeal_of_mem S⁰
        (Ideal.subset_span (by simp)))
      obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff S⁰).mp hta
      obtain ⟨d, hd⟩ := (FractionalIdeal.mem_one_iff S⁰).mp htb
      have hbcK : algebraMap S K (b * c) = algebraMap S K (a * d) := by
        rw [map_mul, map_mul, hc, hd]
        ring
      have hcM : c ∈ M := Ideal.mem_span_singleton.mpr ⟨d, IsFractionRing.injective S K hbcK⟩
      refine ⟨⟨c, hcM⟩, ?_⟩
      change algebraMap S K c / algebraMap S K a = t
      rw [hc, mul_div_cancel_right₀ _ haK]
  rw [← hrange]
  exact Submodule.fg_range Φ

private theorem isUnit_coeIdeal_span_pair_of_fg_inf {S : Type*} [CommRing S] [IsDomain S]
    [IsLocalRing S] [IsIntegrallyClosed S] [Ring.KrullDimLE 1 S] {a b : S}
    (hfg : (Ideal.span {a} ⊓ Ideal.span {b} : Ideal S).FG) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (Ideal.span ({a, b} : Set S) : FractionalIdeal S⁰ (FractionRing S)) := by
  classical
  by_cases hfield : IsField S
  · obtain ⟨ua, hua⟩ := hfield.mul_inv_cancel ha
    have htop : Ideal.span ({a, b} : Set S) = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr
        (hua ▸ Ideal.mul_mem_right ua _ (Ideal.subset_span (Set.mem_insert a _)))
    rw [htop, FractionalIdeal.coeIdeal_top]
    exact isUnit_one
  have hM_ne : IsLocalRing.maximalIdeal S ≠ ⊥ :=
    mt IsLocalRing.isField_iff_maximalIdeal_eq.mpr hfield
  obtain ⟨y, hyM, hy0⟩ := (Submodule.ne_bot_iff _).mp hM_ne
  have hrad : (Ideal.span {y}).radical = IsLocalRing.maximalIdeal S := by
    rw [Ideal.radical_eq_sInf]
    refine le_antisymm
      (sInf_le ⟨(Ideal.span_singleton_le_iff_mem _).mpr hyM,
        (IsLocalRing.maximalIdeal.isMaximal S).isPrime⟩)
      (le_sInf fun p ⟨hyp, hp⟩ ↦ ?_)
    have hpne : p ≠ ⊥ := fun hbot ↦ hy0 (by simpa [hbot] using hyp (Ideal.subset_span rfl))
    exact (IsLocalRing.eq_maximalIdeal (hp.isMaximal_of_ne_bot hpne)).ge
  let K := FractionRing S
  let I : Ideal S := Ideal.span ({a, b} : Set S)
  let IFr : FractionalIdeal S⁰ K := (I : FractionalIdeal S⁰ K)
  let IInv : FractionalIdeal S⁰ K := 1 / IFr
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have haI : a ∈ I := Ideal.subset_span (Set.mem_insert a _)
    rw [hbot, Ideal.mem_bot] at haI
    exact ha haI
  have hIFr_ne : IFr ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hI_ne
  have hIInv_fg : (IInv : Submodule S K).FG := one_div_span_pair_fg hfg ha hb
  have h1_mem_IInv : (1 : K) ∈ IInv := by
    rw [FractionalIdeal.mem_div_iff_of_ne_zero hIFr_ne]
    intro z hz
    rw [one_mul]
    exact FractionalIdeal.coeIdeal_le_one hz
  have hIInv_ne : (IInv : Submodule S K) ≠ ⊥ := by
    intro hbot
    have h1 : (1 : K) ∈ (IInv : Submodule S K) := h1_mem_IInv
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  let J : Ideal S :=
    Submodule.comap (Algebra.linearMap S K) ((IFr : Submodule S K) * (IInv : Submodule S K))
  have hprod_le : (IFr : Submodule S K) * (IInv : Submodule S K) ≤
      LinearMap.range (Algebra.linearMap S K) := by
    intro x hx
    have hx' : x ∈ ((IFr * IInv : FractionalIdeal S⁰ K) : Submodule S K) := by
      rwa [FractionalIdeal.coeToSubmodule_mul]
    have hx1 : x ∈ (1 : FractionalIdeal S⁰ K) := FractionalIdeal.mul_one_div_le_one hx'
    obtain ⟨s, hs⟩ := (FractionalIdeal.mem_one_iff S⁰).mp hx1
    exact ⟨s, hs⟩
  have hmap_J : Submodule.map (Algebra.linearMap S K) J =
      (IFr : Submodule S K) * (IInv : Submodule S K) :=
    Submodule.map_comap_eq_self hprod_le
  have hJ_fg : J.FG := by
    have hIFr_fg : (IFr : Submodule S K).FG :=
      (FractionalIdeal.coeIdeal_fg S⁰ (IsFractionRing.injective S K) I).mpr ⟨{a, b}, by simp [I]⟩
    have hprod_fg : ((IFr : Submodule S K) * (IInv : Submodule S K)).FG :=
      Submodule.FG.mul hIFr_fg hIInv_fg
    rw [← hmap_J] at hprod_fg
    exact Submodule.fg_of_fg_map_injective (Algebra.linearMap S K)
      (IsFractionRing.injective S K) hprod_fg
  have hJ_top : J = ⊤ := by
    by_contra hJ_ne_top
    have hJ_le_rad : J ≤ (Ideal.span {y}).radical :=
      hrad ▸ IsLocalRing.le_maximalIdeal hJ_ne_top
    have hEx : ∃ k : ℕ, J ^ k ≤ Ideal.span {y} :=
      Ideal.exists_pow_le_of_le_radical_of_fg hJ_le_rad hJ_fg
    let N := Nat.find hEx
    have hN : J ^ N ≤ Ideal.span {y} := Nat.find_spec hEx
    have hN_ne : N ≠ 0 := by
      intro hN0
      have htop_le : (⊤ : Ideal S) ≤ Ideal.span {y} := by
        simpa [N, hN0] using hN
      exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top
        (top_le_iff.mp (htop_le.trans ((Ideal.span_singleton_le_iff_mem _).mpr hyM)))
    have hm_not : ¬ J ^ (N - 1) ≤ Ideal.span {y} :=
      Nat.find_min hEx (Nat.sub_lt (Nat.pos_of_ne_zero hN_ne) Nat.one_pos)
    obtain ⟨w, hwJm, hwy⟩ := IsConcreteLE.not_le_iff_exists.mp hm_not
    have hwJ_mul : ∀ j ∈ J, w * j ∈ Ideal.span {y} := by
      intro j hj
      apply hN
      rw [show N = N - 1 + 1 from (Nat.sub_add_cancel (Nat.pos_of_ne_zero hN_ne)).symm, pow_succ]
      exact Ideal.mul_mem_mul hwJm hj
    let x : K := algebraMap S K w / algebraMap S K y
    have hyK : algebraMap S K y ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr hy0
    have hx_not_int : ¬ ∃ s : S, algebraMap S K s = x := by
      rintro ⟨s, hs⟩
      have hmulK : algebraMap S K (y * s) = algebraMap S K w := by
        rw [map_mul, hs]
        exact mul_div_cancel₀ _ hyK
      have hmulS : y * s = w := IsFractionRing.injective S K hmulK
      exact hwy (Ideal.mem_span_singleton.mpr ⟨s, hmulS.symm⟩)
    have hx_smul : ∀ t ∈ (IInv : Submodule S K), x • t ∈ (IInv : Submodule S K) := by
      intro t ht
      rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_div_iff_of_ne_zero hIFr_ne]
      intro z hz
      have hzt : z * t ∈ Submodule.map (Algebra.linearMap S K) J := by
        rw [hmap_J]
        exact Submodule.mul_mem_mul hz ht
      obtain ⟨j, hjJ, hj_eq⟩ := Submodule.mem_map.mp hzt
      have h_eq : (x • t) * z = algebraMap S K (w * j) / algebraMap S K y := by
        have hj_eq' : algebraMap S K j = z * t := hj_eq
        change (x * t) * z = algebraMap S K (w * j) / algebraMap S K y
        rw [mul_assoc, mul_comm t z, ← hj_eq', map_mul]
        dsimp only [x]
        ring
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hwJ_mul j hjJ)
      rw [h_eq, hu, map_mul, mul_div_cancel_left₀ _ hyK]
      exact FractionalIdeal.coe_mem_one S⁰ u
    have hx_int : IsIntegral S x :=
      isIntegral_of_smul_mem_submodule (IInv : Submodule S K) hIInv_ne hIInv_fg x hx_smul
    exact hx_not_int ((isIntegrallyClosed_iff K).mp ‹_› hx_int)
  have h1_prod : (1 : K) ∈ ((IFr * IInv : FractionalIdeal S⁰ K) : Submodule S K) := by
    rw [FractionalIdeal.coeToSubmodule_mul, ← hmap_J, hJ_top]
    exact ⟨1, Submodule.mem_top, map_one (algebraMap S K)⟩
  have hmul_eq : IFr * IInv = 1 :=
    le_antisymm FractionalIdeal.mul_one_div_le_one (FractionalIdeal.one_le.mpr h1_prod)
  exact IsUnit.of_mul_eq_one IInv hmul_eq

private theorem dvd_or_dvd_of_isUnit_coeIdeal_span_pair {S : Type*} [CommRing S]
    [IsLocalRing S] {a b : S}
    (hu : IsUnit (Ideal.span ({a, b} : Set S) : FractionalIdeal S⁰ (FractionRing S))) :
    a ∣ b ∨ b ∣ a := by
  let K := FractionRing S
  let I : Ideal S := Ideal.span ({a, b} : Set S)
  let IFr : FractionalIdeal S⁰ K := (I : FractionalIdeal S⁰ K)
  obtain ⟨v, hv⟩ := hu
  let JFr : FractionalIdeal S⁰ K := (v⁻¹ : (FractionalIdeal S⁰ K)ˣ)
  have hmul : IFr * JFr = 1 := by
    change (I : FractionalIdeal S⁰ K) * (v⁻¹ : (FractionalIdeal S⁰ K)ˣ) = 1
    rw [← hv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h1 : (1 : K) ∈ (IFr : Submodule S K) * (JFr : Submodule S K) := by
    rw [← FractionalIdeal.coeToSubmodule_mul, hmul, FractionalIdeal.mem_coeToSubmodule]
    simpa only [map_one] using FractionalIdeal.coe_mem_one (P := K) S⁰ 1
  have hdecomp : ∀ z ∈ (IFr : Submodule S K) * (JFr : Submodule S K),
      ∃ y₁ y₂ : K, y₁ ∈ JFr ∧ y₂ ∈ JFr ∧
        algebraMap S K a * y₁ + algebraMap S K b * y₂ = z := by
    intro z hz
    rw [Submodule.mul_eq_span_mul_set] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨x, hx, y, hy, rfl⟩
      obtain ⟨r, hrI, rfl⟩ := (FractionalIdeal.mem_coeIdeal S⁰).mp hx
      have hrc : r ∈ Ideal.span ({a, b} : Set S) := hrI
      rw [Ideal.mem_span_pair] at hrc
      obtain ⟨u, w', rfl⟩ := hrc
      refine ⟨u • y, w' • y, Submodule.smul_mem _ u hy, Submodule.smul_mem _ w' hy, ?_⟩
      simp only [map_add, map_mul, Algebra.smul_def]
      ring
    | zero =>
      exact ⟨0, 0, Submodule.zero_mem _, Submodule.zero_mem _, by simp⟩
    | add z₁ z₂ _ _ ih₁ ih₂ =>
      obtain ⟨y₁, y₂, hy₁, hy₂, hz₁⟩ := ih₁
      obtain ⟨w₁, w₂, hw₁, hw₂, hz₂⟩ := ih₂
      refine ⟨y₁ + w₁, y₂ + w₂, Submodule.add_mem _ hy₁ hw₁, Submodule.add_mem _ hy₂ hw₂, ?_⟩
      rw [← hz₁, ← hz₂]
      ring
    | smul c z _ ih =>
      obtain ⟨y₁, y₂, hy₁, hy₂, hz⟩ := ih
      refine ⟨c • y₁, c • y₂, Submodule.smul_mem _ c hy₁, Submodule.smul_mem _ c hy₂, ?_⟩
      rw [← hz, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      ring
  obtain ⟨y₁, y₂, hy₁, hy₂, hsum⟩ := hdecomp 1 h1
  have haI : algebraMap S K a ∈ IFr :=
    FractionalIdeal.mem_coeIdeal_of_mem S⁰ (Ideal.subset_span (by simp))
  have hbI : algebraMap S K b ∈ IFr :=
    FractionalIdeal.mem_coeIdeal_of_mem S⁰ (Ideal.subset_span (by simp))
  have ha1 : algebraMap S K a * y₁ ∈ (1 : FractionalIdeal S⁰ K) :=
    hmul ▸ FractionalIdeal.mul_mem_mul haI hy₁
  have hb1 : algebraMap S K b * y₂ ∈ (1 : FractionalIdeal S⁰ K) :=
    hmul ▸ FractionalIdeal.mul_mem_mul hbI hy₂
  obtain ⟨s₁, hs₁⟩ := (FractionalIdeal.mem_one_iff S⁰).mp ha1
  obtain ⟨s₂, hs₂⟩ := (FractionalIdeal.mem_one_iff S⁰).mp hb1
  have hs12K : algebraMap S K (s₁ + s₂) = algebraMap S K 1 := by
    rw [map_add, hs₁, hs₂, hsum, map_one]
  have hs12 : s₁ + s₂ = 1 := IsFractionRing.injective S K hs12K
  have hu12 : IsUnit s₁ ∨ IsUnit s₂ := by
    by_cases hu1 : IsUnit s₁
    · exact Or.inl hu1
    · refine Or.inr ?_
      by_contra hu2
      have hm1 : s₁ ∈ IsLocalRing.maximalIdeal S :=
        (IsLocalRing.mem_maximalIdeal _).mpr hu1
      have hm2 : s₂ ∈ IsLocalRing.maximalIdeal S :=
        (IsLocalRing.mem_maximalIdeal _).mpr hu2
      have hm12 : (1 : S) ∈ IsLocalRing.maximalIdeal S :=
        hs12 ▸ Ideal.add_mem _ hm1 hm2
      exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hm12 isUnit_one)
  rcases hu12 with hu1 | hu2
  · obtain ⟨u₁, hu₁⟩ := hu1
    have hby1 : algebraMap S K b * y₁ ∈ (1 : FractionalIdeal S⁰ K) :=
      hmul ▸ FractionalIdeal.mul_mem_mul hbI hy₁
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff S⁰).mp hby1
    have hmulK : algebraMap S K (b * s₁) = algebraMap S K (a * c) := by
      rw [map_mul, map_mul, hs₁, hc]
      ring
    have hmulS : b * s₁ = a * c := IsFractionRing.injective S K hmulK
    refine Or.inl ⟨c * (u₁⁻¹ : Sˣ), ?_⟩
    calc b = b * (s₁ * (u₁⁻¹ : Sˣ)) := by rw [← hu₁, Units.mul_inv, mul_one]
      _ = (b * s₁) * (u₁⁻¹ : Sˣ) := by rw [mul_assoc]
      _ = a * (c * (u₁⁻¹ : Sˣ)) := by rw [hmulS, mul_assoc]
  · obtain ⟨u₂, hu₂⟩ := hu2
    have hay2 : algebraMap S K a * y₂ ∈ (1 : FractionalIdeal S⁰ K) :=
      hmul ▸ FractionalIdeal.mul_mem_mul haI hy₂
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff S⁰).mp hay2
    have hmulK : algebraMap S K (a * s₂) = algebraMap S K (b * c) := by
      rw [map_mul, map_mul, hs₂, hc]
      ring
    have hmulS : a * s₂ = b * c := IsFractionRing.injective S K hmulK
    refine Or.inr ⟨c * (u₂⁻¹ : Sˣ), ?_⟩
    calc a = a * (s₂ * (u₂⁻¹ : Sˣ)) := by rw [← hu₂, Units.mul_inv, mul_one]
      _ = (a * s₂) * (u₂⁻¹ : Sˣ) := by rw [mul_assoc]
      _ = b * (c * (u₂⁻¹ : Sˣ)) := by rw [hmulS, mul_assoc]

/-- **Guerrieri–Loper obstruction (2021, Remark 2.2; `main.tex:122-125`)**: in a one-dimensional
integrally closed local domain $S$, the intersection $(a) \cap (b)$ of any two incomparable
elements $a, b \in S$ ($a \nmid b$ and $b \nmid a$) is not finitely generated. -/
theorem not_fg_inf_span_singleton_of_not_valuationRing {S : Type*} [CommRing S] [IsDomain S]
    [IsLocalRing S] [IsIntegrallyClosed S] [Ring.KrullDimLE 1 S] {a b : S}
    (hab : ¬ (a ∣ b)) (hba : ¬ (b ∣ a)) :
    ¬ (Ideal.span {a} ⊓ Ideal.span {b} : Ideal S).FG := by
  intro hfg
  have ha : a ≠ 0 := fun ha0 ↦ hba ⟨0, by rw [ha0, mul_zero]⟩
  have hb : b ≠ 0 := fun hb0 ↦ hab ⟨0, by rw [hb0, mul_zero]⟩
  have hu : IsUnit (Ideal.span ({a, b} : Set S) : FractionalIdeal S⁰ (FractionRing S)) :=
    isUnit_coeIdeal_span_pair_of_fg_inf hfg ha hb
  exact (dvd_or_dvd_of_isUnit_coeIdeal_span_pair hu).elim hab hba

/-- **Guerrieri–Loper obstruction (2021, Remark 2.2; `main.tex:122-125`,
`literature.tex:138-140`)**: in a one-dimensional integrally closed local domain $S$ that is not a
Prüfer domain, the intersection $(a) \cap (b)$ of any two incomparable principal ideals is not
finitely generated. -/
theorem not_fg_inf_span_singleton_of_not_isPruferDomain {S : Type*} [CommRing S] [IsDomain S]
    [IsLocalRing S] [IsIntegrallyClosed S] [Ring.KrullDimLE 1 S]
    (hnot : ¬ IsPruferDomain S) {a b : S} (hab : ¬ (a ∣ b)) (hba : ¬ (b ∣ a)) :
    ¬ (Ideal.span {a} ⊓ Ideal.span {b} : Ideal S).FG := by
  by_cases hp : IsPruferDomain S
  · exact absurd hp hnot
  · exact not_fg_inf_span_singleton_of_not_valuationRing hab hba

/-- Every one-dimensional integrally closed local domain $S$ that is not a Prüfer domain admits
two incomparable elements $a, b \in S$ whose principal-ideal intersection $(a) \cap (b)$ is not
finitely generated (Guerrieri–Loper 2021, Remark 2.2). -/
theorem exists_incomparable_not_fg_inf_span_singleton_of_not_isPruferDomain
    {S : Type*} [CommRing S] [IsDomain S] [IsLocalRing S] [IsIntegrallyClosed S]
    [Ring.KrullDimLE 1 S] (hnot : ¬ IsPruferDomain S) :
    ∃ a b : S, ¬ (a ∣ b) ∧ ¬ (b ∣ a) ∧ ¬ (Ideal.span {a} ⊓ Ideal.span {b} : Ideal S).FG := by
  have hnotVal : ¬ ValuationRing S := fun hval ↦
    hnot ((valuationRing_iff_isPruferDomain_and_isLocalRing).mp hval).1
  have hex : ∃ a b : S, ¬ (a ∣ b) ∧ ¬ (b ∣ a) := by
    by_contra hall
    push Not at hall
    have : PreValuationRing S := ⟨fun a b ↦ by
      by_cases hab : a ∣ b
      · obtain ⟨c, hc⟩ := hab
        exact ⟨c, Or.inl hc.symm⟩
      · obtain ⟨c, hc⟩ := hall a b hab
        exact ⟨c, Or.inr hc.symm⟩⟩
    exact hnotVal ⟨⟩
  obtain ⟨a, b, hab, hba⟩ := hex
  exact ⟨a, b, hab, hba, not_fg_inf_span_singleton_of_not_isPruferDomain hnot hab hba⟩

/-- Every one-dimensional local integrally closed finite-conductor domain is a valuation domain. -/
theorem valuationRing_of_isLocalRing_isIntegrallyClosed_isFiniteConductorDomain
    (S : Type*) [CommRing S] [IsDomain S] [IsLocalRing S] [IsIntegrallyClosed S]
    [Ring.KrullDimLE 1 S] [Ring.IsFiniteConductorDomain S] :
    ValuationRing S := by
  refine (valuationRing_iff_isPruferDomain_and_isLocalRing).mpr ⟨?_, inferInstance⟩
  refine (isPruferDomain_iff_span_pair_isUnit (FractionRing S)).mpr fun a b hab ↦ ?_
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr rfl)
    rw [ideal_span_pair_zero_left]
    exact isUnit_coeIdeal_span_singleton hb
  by_cases hb : b = 0
  · subst hb
    rw [ideal_span_pair_zero_right]
    exact isUnit_coeIdeal_span_singleton ha
  exact isUnit_coeIdeal_span_pair_of_fg_inf
    ((Ring.isFiniteConductorDomain_iff_ideal_inf_fg.mp ‹_›) a b) ha hb

private theorem isPruferDomain_of_forall_isMaximal_isFiniteConductorDomain_of_isIntegrallyClosed
    {D : Type*} [CommRing D] [IsDomain D] [IsIntegrallyClosed D] (hdim : ringKrullDim D ≤ 1)
    (hfc : ∀ (M : Ideal D) [M.IsPrime], M.IsMaximal →
      Ring.IsFiniteConductorDomain (Localization.AtPrime M)) :
    IsPruferDomain D := by
  rw [isPruferDomain_iff_forall_prime_valuationRing]
  intro P hP
  have : IsIntegrallyClosed (Localization.AtPrime P) :=
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime P)
      P.primeCompl P.primeCompl_le_nonZeroDivisors
  have hdimP : ringKrullDim (Localization.AtPrime P) ≤ 1 := by
    have hle : ringKrullDim (Localization.AtPrime P) ≤ ringKrullDim D :=
      Order.krullDim_le_of_strictMono
        (fun q ↦ (IsLocalization.AtPrime.primeSpectrumOrderIso
          (Localization.AtPrime P) P q : PrimeSpectrum D))
        (fun _ _ hlt ↦ (IsLocalization.AtPrime.primeSpectrumOrderIso
          (Localization.AtPrime P) P).strictMono hlt)
    exact hle.trans hdim
  have : Ring.KrullDimLE 1 (Localization.AtPrime P) := Ring.krullDimLE_iff.mpr hdimP
  have : Ring.KrullDimLE 1 D := Ring.krullDimLE_iff.mpr hdim
  have hfcP : Ring.IsFiniteConductorDomain (Localization.AtPrime P) := by
    by_cases hP0 : P = ⊥
    · have hfield : IsField (Localization.AtPrime P) := by
        refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {z} hz ↦ ?_⟩
        obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
        dsimp only at hzs
        have ha : a ∉ P := by
          intro haP
          rw [hP0, Ideal.mem_bot] at haP
          rw [haP, map_zero] at hzs
          exact hz ((IsLocalization.map_units (Localization.AtPrime P) s).mul_left_eq_zero.mp hzs)
        let a' : P.primeCompl := ⟨a, ha⟩
        refine ⟨IsLocalization.mk' (Localization.AtPrime P) s.1 a', ?_⟩
        apply (IsLocalization.map_units (Localization.AtPrime P) s).mul_left_injective
        dsimp only
        rw [one_mul]
        calc z * IsLocalization.mk' (Localization.AtPrime P) s.1 a' * algebraMap D _ s.1
            = (z * algebraMap D _ s.1) *
                IsLocalization.mk' (Localization.AtPrime P) s.1 a' := by ring
          _ = algebraMap D _ a' * IsLocalization.mk' (Localization.AtPrime P) s.1 a' := by
              rw [hzs]
          _ = algebraMap D _ s.1 :=
              IsLocalization.mk'_spec' (Localization.AtPrime P) s.1 a'
      exact isFiniteConductorDomain_of_isField hfield
    · exact hfc P (hP.isMaximal_of_ne_bot hP0)
  exact valuationRing_of_isLocalRing_isIntegrallyClosed_isFiniteConductorDomain
    (Localization.AtPrime P)

/-- **One-dimensional normal locally finite-conductor criterion**: an integrally closed domain $D$
of Krull dimension at most one whose localizations at all prime ideals are finite-conductor is a
Prüfer domain. -/
theorem isPruferDomain_of_forall_prime_isFiniteConductorDomain_of_isIntegrallyClosed
    {D : Type*} [CommRing D] [IsDomain D] [IsIntegrallyClosed D] (hdim : ringKrullDim D ≤ 1)
    (hfc : ∀ (P : Ideal D) [P.IsPrime], Ring.IsFiniteConductorDomain (Localization.AtPrime P)) :
    IsPruferDomain D :=
  isPruferDomain_of_forall_isMaximal_isFiniteConductorDomain_of_isIntegrallyClosed hdim
    fun P _ _ ↦ hfc P

/-- **Papick's criterion (1979, Corollary 11)**: every coherent integrally closed domain $D$ of
Krull dimension at most one is a Prüfer domain. -/
theorem isPruferDomain_of_isCoherentRing_of_isIntegrallyClosed
    {D : Type*} [CommRing D] [IsDomain D] [TauCeti.IsCoherentRing D] [IsIntegrallyClosed D]
    (hdim : ringKrullDim D ≤ 1) :
    IsPruferDomain D :=
  isPruferDomain_of_forall_prime_isFiniteConductorDomain_of_isIntegrallyClosed hdim
    fun P _ ↦ isFiniteConductorDomain_localization_atPrime P

end OneDimNormalCriteria

/-! ### Module-finite overrings and contrapositives for non-Prüfer integral closure -/

section NonPruferContrapositives

/-- Any module-finite overring $B \subseteq K$ of a coherent domain $R$ (inside a fraction field
$K$ of $R$) is a coherent ring. -/
theorem isCoherentRing_of_module_finite_overring {R K : Type*} [CommRing R] [IsDomain R]
    [TauCeti.IsCoherentRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Subalgebra R K) [Module.Finite R B] :
    TauCeti.IsCoherentRing B := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := B)
  obtain ⟨⟨d, hd⟩, hds⟩ := IsLocalization.exist_integer_multiples R⁰ s (fun b : B ↦ (b : K))
  have hm_range : ∀ b : B, d • (b : K) ∈ LinearMap.range (Algebra.linearMap R K) := by
    intro b
    have hb : b ∈ Submodule.span R (s : Set B) := hs.symm ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr⟩ := hds x hx
      exact ⟨r, hr⟩
    | zero =>
      rw [ZeroMemClass.coe_zero, smul_zero]
      exact Submodule.zero_mem _
    | add x y _ _ ihx ihy =>
      rw [AddMemClass.coe_add, smul_add]
      exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx =>
      rw [SetLike.val_smul, smul_comm]
      exact Submodule.smul_mem _ c ihx
  let m : B →ₗ[R] K :=
    { toFun := fun b ↦ d • (b : K)
      map_add' := fun x y ↦ by rw [AddMemClass.coe_add, smul_add]
      map_smul' := fun r x ↦ by rw [RingHom.id_apply, SetLike.val_smul, smul_comm] }
  have hm_inj : Function.Injective m := by
    intro x y hxy
    have hdK : algebraMap R K d ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    have hxy' : algebraMap R K d * (x : K) = algebraMap R K d * (y : K) := by
      simpa [m, Algebra.smul_def] using hxy
    exact Subtype.ext (mul_left_cancel₀ hdK hxy')
  have hm_le : LinearMap.range m ≤ LinearMap.range (Algebra.linearMap R K) := by
    rintro _ ⟨b, rfl⟩
    exact hm_range b
  let J : Ideal R := Submodule.comap (Algebra.linearMap R K) (LinearMap.range m)
  have hmap_J : Submodule.map (Algebra.linearMap R K) J = LinearMap.range m :=
    Submodule.map_comap_eq_self hm_le
  let e : B ≃ₗ[R] J :=
    (LinearEquiv.ofInjective m hm_inj).trans
      ((LinearEquiv.ofEq _ _ hmap_J.symm).trans
        (Submodule.equivMapOfInjective (Algebra.linearMap R K)
          (IsFractionRing.injective R K) J).symm)
  have hJ_fg : J.FG := by
    have : Module.Finite R J := Module.Finite.equiv e
    exact Module.Finite.iff_fg.mp inferInstance
  have : Module.IsCoherent R R := TauCeti.isCoherentRing_iff.mp ‹_›
  have : Module.IsCoherent R J := Module.IsCoherent.of_fg_submodule hJ_fg
  have : Module.IsCoherent R B := Module.IsCoherent.of_equiv e.symm
  rw [TauCeti.isCoherentRing_iff, Module.isCoherent_iff_forall_fg_ker]
  refine ⟨inferInstance, fun r f ↦ ?_⟩
  have hkerR : (LinearMap.ker (f.restrictScalars R)).FG := by
    have : Module.Finite R (LinearMap.ker (f.restrictScalars R)) := inferInstance
    exact Module.Finite.iff_fg.mp inferInstance
  have hker_eq : (LinearMap.ker f).restrictScalars R = LinearMap.ker (f.restrictScalars R) := by
    ext v
    rfl
  exact Submodule.FG.of_restrictScalars R (hker_eq.symm ▸ hkerR)

/-- **Module-finite integral closure criterion (`literature.tex:86`)**: if $R$ is a
one-dimensional coherent domain with fraction field $K$ whose integral closure
$B = \mathrm{integralClosure}(R, K)$ is module-finite over $R$, then $B$ is a Prüfer domain. -/
theorem isPruferDomain_integralClosure_of_module_finite
    {R K : Type*} [CommRing R] [IsDomain R] [TauCeti.IsCoherentRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (hdim : ringKrullDim R ≤ 1)
    [Module.Finite R (integralClosure R K)] :
    IsPruferDomain (integralClosure R K) := by
  let B := integralClosure R K
  have : TauCeti.IsCoherentRing B := isCoherentRing_of_module_finite_overring B
  have : IsIntegrallyClosed B := IsIntegrallyClosed.of_isIntegrallyClosedIn B K
  have hdimB : ringKrullDim B ≤ 1 := (ringKrullDim_integralClosure_eq R K).le.trans hdim
  exact isPruferDomain_of_isCoherentRing_of_isIntegrallyClosed hdimB

/-- If $R$ is a one-dimensional coherent domain whose integral closure in a fraction field $K$ is
not Prüfer, then $R$ cannot be integrally closed. -/
theorem not_isIntegrallyClosed_of_not_isPruferDomain_integralClosure
    {R K : Type*} [CommRing R] [IsDomain R] [TauCeti.IsCoherentRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (hdim : ringKrullDim R = 1)
    (hnot : ¬ IsPruferDomain (integralClosure R K)) :
    ¬ IsIntegrallyClosed R := by
  intro hic
  have hR : IsPruferDomain R := isPruferDomain_of_isCoherentRing_of_isIntegrallyClosed hdim.le
  have hbi : Function.Bijective (Algebra.ofId R (⊥ : Subalgebra R K)) := by
    refine ⟨fun x y hxy ↦ IsFractionRing.injective R K (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hx
    exact ⟨r, rfl⟩
  let eBot : R ≃+* (⊥ : Subalgebra R K) :=
    RingEquiv.ofBijective (Algebra.ofId R (⊥ : Subalgebra R K)).toRingHom hbi
  have hbot : IsPruferDomain (⊥ : Subalgebra R K) :=
    (RingEquiv.isPruferDomain_iff eBot).mp hR
  rw [← IsIntegrallyClosed.integralClosure_eq_bot R K] at hbot
  exact hnot hbot

/-- If $R$ is a one-dimensional coherent domain whose integral closure $B$ in a fraction field $K$
is not Prüfer, then $B$ cannot be module-finite over $R$. -/
theorem not_module_finite_integralClosure_of_not_isPruferDomain
    {R K : Type*} [CommRing R] [IsDomain R] [TauCeti.IsCoherentRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (hdim : ringKrullDim R = 1)
    (hnot : ¬ IsPruferDomain (integralClosure R K)) :
    ¬ Module.Finite R (integralClosure R K) :=
  fun _ ↦ hnot (isPruferDomain_integralClosure_of_module_finite hdim.le)

/-- If $R$ is a one-dimensional domain whose integral closure $B$ in a fraction field $K$ is not
Prüfer, then $B$ cannot be a coherent ring. -/
theorem not_isCoherentRing_integralClosure_of_not_isPruferDomain
    {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hdim : ringKrullDim R = 1) (hnot : ¬ IsPruferDomain (integralClosure R K)) :
    ¬ TauCeti.IsCoherentRing (integralClosure R K) := by
  intro hcoh
  let B := integralClosure R K
  have : IsIntegrallyClosed B := IsIntegrallyClosed.of_isIntegrallyClosedIn B K
  have hdimB : ringKrullDim B ≤ 1 := ((ringKrullDim_integralClosure_eq R K).trans hdim).le
  exact hnot (isPruferDomain_of_isCoherentRing_of_isIntegrallyClosed hdimB)

/-- If $R$ is a one-dimensional domain whose integral closure $B$ in a fraction field $K$ is not
Prüfer, then there exists a maximal ideal $\mathfrak{n} \in \mathrm{Max}(B)$ such that the
localization $B_{\mathfrak{n}}$ is not finite-conductor. -/
theorem exists_isMaximal_not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain
    {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hdim : ringKrullDim R = 1) (hnot : ¬ IsPruferDomain (integralClosure R K)) :
    ∃ n : MaximalSpectrum (integralClosure R K),
      ¬ Ring.IsFiniteConductorDomain (Localization.AtPrime n.asIdeal) := by
  classical
  let B := integralClosure R K
  by_contra hall
  push Not at hall
  have : IsIntegrallyClosed B := IsIntegrallyClosed.of_isIntegrallyClosedIn B K
  have hdimB : ringKrullDim B ≤ 1 := ((ringKrullDim_integralClosure_eq R K).trans hdim).le
  refine hnot (isPruferDomain_of_forall_isMaximal_isFiniteConductorDomain_of_isIntegrallyClosed
    hdimB fun M _ hMmax ↦ ?_)
  exact hall ⟨M, hMmax⟩

/-- If $R$ is a one-dimensional domain whose integral closure $B$ in a fraction field $K$ is not
Prüfer, then there exists a prime ideal $\mathfrak{n} \in \mathrm{Spec}(B)$ (which is maximal)
such that $B_{\mathfrak{n}}$ is not finite-conductor. -/
theorem exists_isPrime_not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain
    {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hdim : ringKrullDim R = 1) (hnot : ¬ IsPruferDomain (integralClosure R K)) :
    ∃ n : PrimeSpectrum (integralClosure R K),
      n.asIdeal.IsMaximal ∧ ¬ Ring.IsFiniteConductorDomain (Localization.AtPrime n.asIdeal) := by
  obtain ⟨n, hn⟩ :=
    exists_isMaximal_not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain hdim hnot
  exact ⟨⟨n.asIdeal, n.isMaximal.isPrime⟩, n.isMaximal, hn⟩

/-- If $R$ is a one-dimensional domain whose integral closure $B$ in a fraction field $K$ is not
Prüfer, then $B$ itself is not finite-conductor. -/
theorem not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain
    {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hdim : ringKrullDim R = 1) (hnot : ¬ IsPruferDomain (integralClosure R K)) :
    ¬ Ring.IsFiniteConductorDomain (integralClosure R K) := by
  intro hfc
  obtain ⟨n, hn⟩ :=
    exists_isMaximal_not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain hdim hnot
  exact hn (isFiniteConductorDomain_localization_atPrime n.asIdeal)

end NonPruferContrapositives

/-! ### Concrete non-vacuity witness on $\mathbb{Z}$ -/

section IntWitness

/-- Non-vacuity witness: the ring of integers $\mathbb{Z}$ is both a finite-conductor domain and
a Prüfer domain. -/
theorem isFiniteConductorDomain_and_isPruferDomain_int :
    Ring.IsFiniteConductorDomain ℤ ∧ IsPruferDomain ℤ :=
  ⟨inferInstance, inferInstance⟩

end IntWitness

end Papers.arxiv_2609_21013
