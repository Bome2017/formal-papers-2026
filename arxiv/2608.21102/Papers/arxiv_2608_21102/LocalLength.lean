/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, "A
   Mayer-Vietoris calculus for regular denominators", arXiv:2608.21102,
   https://arxiv.org/abs/2608.21102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21102.MayerVietoris
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.RingTheory.Length

/-!
# Alternating Length Formula in Local Noetherian Rings

This module formalizes the local finite-length Mayer–Vietoris alternating sum identity from
Section 3 (`sec:noeth`, Proposition 3.12 `propformula`) of Caviglia and Goswami, *A Mayer-Vietoris
calculus for regular denominators* (`arXiv:2608.21102`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21102.isPrimary_and_radical_eq_maximalIdeal_iff`: equivalence between being
  `m`-primary and having radical equal to `IsLocalRing.maximalIdeal A` in a local ring.
* `Papers.arxiv_2608_21102.isFiniteLength_regDenomCoker_of_le`,
  `Papers.arxiv_2608_21102.isFiniteLength_regDenomKer_of_le`: finite length of `C_a^K` and
  `K_a^K` when `K ⊔ Ideal.span {a}` contains an ideal with maximal radical.
* `Papers.arxiv_2608_21102.length_mayerVietoris_add_eq`,
  `Papers.arxiv_2608_21102.length_mayerVietoris_toNat_add_eq`,
  `Papers.arxiv_2608_21102.length_mayerVietoris_alternating_sum`,
  `Papers.arxiv_2608_21102.length_mayerVietoris_alternating_sum_of_isPrimary`: additive and
  alternating-sum length identities along the six-term Mayer–Vietoris exact sequence.

## Source correspondence

* Section 3, Proposition 3.12 (`propformula`): `isPrimary_and_radical_eq_maximalIdeal_iff`,
  `isFiniteLength_regDenomCoker_of_le`, `isFiniteLength_regDenomKer_of_le`,
  `length_mayerVietoris_add_eq`, `length_mayerVietoris_toNat_add_eq`,
  `length_mayerVietoris_alternating_sum`, `length_mayerVietoris_alternating_sum_of_isPrimary`.
-/

namespace Papers.arxiv_2608_21102

section FiniteLengthAndAlternatingSum

public section

variable {A : Type*} [CommRing A]

private lemma isPrimary_of_radical_eq_maximalIdeal [IsLocalRing A] {Q : Ideal A}
    (hQ : Q.radical = IsLocalRing.maximalIdeal A) : Q.IsPrimary :=
  Ideal.isPrimary_of_isMaximal_radical (hQ ▸ IsLocalRing.maximalIdeal.isMaximal A)

/-- In a local ring `(A, m)`, an ideal `Q` is `m`-primary (`Q.IsPrimary ∧ Q.radical = m`) if and
only if `Q.radical = m`. -/
theorem isPrimary_and_radical_eq_maximalIdeal_iff [IsLocalRing A] {Q : Ideal A} :
    (Q.IsPrimary ∧ Q.radical = IsLocalRing.maximalIdeal A) ↔
      Q.radical = IsLocalRing.maximalIdeal A :=
  ⟨And.right, fun h ↦ ⟨isPrimary_of_radical_eq_maximalIdeal h, h⟩⟩

/-- Finite length of `C_a^K` when `K ⊔ Ideal.span {a}` contains an ideal `Q` whose radical is
maximal. -/
theorem isFiniteLength_regDenomCoker_of_le [IsNoetherianRing A] {Q K : Ideal A} {a : A}
    (hQ : Q.radical.IsMaximal) (hQK : Q ≤ K ⊔ Ideal.span {a}) :
    IsFiniteLength A (regDenomCoker K a) := by
  have hfinQ : IsFiniteLength A (A ⧸ Q) := Ideal.isFiniteLength_quotient_of_isMaximal_radical Q hQ
  have hfinQuot : IsFiniteLength A (A ⧸ (K ⊔ Ideal.span {a})) :=
    hfinQ.of_surjective (f := Submodule.factor hQK) (Submodule.factor_surjective hQK)
  exact (regDenomCokerEquivQuot K a).symm.isFiniteLength hfinQuot

/-- Finite length of `K_a^K` when `K ⊔ Ideal.span {a}` contains an ideal `Q` whose radical is
maximal. -/
theorem isFiniteLength_regDenomKer_of_le [IsNoetherianRing A] {Q K : Ideal A} {a : A}
    (hQ : Q.radical.IsMaximal) (hQK : Q ≤ K ⊔ Ideal.span {a}) :
    IsFiniteLength A (regDenomKer K a) := by
  let M := regDenomKer K a
  have _ : IsNoetherian A (A ⧸ K) := isNoetherian_of_tower A inferInstance
  have hQann : Q ≤ Module.annihilator A M := by
    intro y hy
    rw [Module.mem_annihilator]
    rintro ⟨x, hx⟩
    have hy' := hQK hy
    rw [Submodule.mem_sup] at hy'
    rcases hy' with ⟨k, hk, s, hs, rfl⟩
    rw [Ideal.mem_span_singleton] at hs
    rcases hs with ⟨r, rfl⟩
    ext
    change (k + a * r) • x = 0
    rw [add_smul, mul_smul, smul_comm a r x, (mem_regDenomKer_iff K a x).mp hx, smul_zero,
      add_zero]
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      change Submodule.Quotient.mk (k * z) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (K.mul_mem_right z hk)
  have hfinQ : IsFiniteLength A (A ⧸ Q) := Ideal.isFiniteLength_quotient_of_isMaximal_radical Q hQ
  have hfinAnn : IsFiniteLength A (A ⧸ Module.annihilator A M) :=
    hfinQ.of_surjective (f := Submodule.factor hQann) (Submodule.factor_surjective hQann)
  let _ := Module.quotientAnnihilator (R := A) (M := M)
  have _ : IsArtinian A (A ⧸ Module.annihilator A M) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinAnn).2
  have _ : IsArtinianRing (A ⧸ Module.annihilator A M) := isArtinian_of_tower A inferInstance
  have _ : Module.Finite (A ⧸ Module.annihilator A M) M :=
    Module.Finite.of_restrictScalars_finite A _ M
  have _ : IsArtinian A M :=
    isArtinian_of_surjective_algebraMap (R := A ⧸ Module.annihilator A M)
      Ideal.Quotient.mk_surjective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

private theorem length_mayerVietoris_sixTerm_eq {M₀ M₁ M₂ M₃ M₄ M₅ : Type*}
    [AddCommGroup M₀] [Module A M₀] [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃]
    [AddCommGroup M₄] [Module A M₄] [AddCommGroup M₅] [Module A M₅]
    (f₀ : M₀ →ₗ[A] M₁) (f₁ : M₁ →ₗ[A] M₂) (f₂ : M₂ →ₗ[A] M₃)
    (f₃ : M₃ →ₗ[A] M₄) (f₄ : M₄ →ₗ[A] M₅)
    (h0 : Function.Injective f₀)
    (h01 : Function.Exact f₀ f₁)
    (h12 : Function.Exact f₁ f₂)
    (h23 : Function.Exact f₂ f₃)
    (h34 : Function.Exact f₃ f₄)
    (h4 : Function.Surjective f₄) :
    Module.length A M₀ + Module.length A M₂ + Module.length A M₄ =
      Module.length A M₁ + Module.length A M₃ + Module.length A M₅ := by
  have hex01 : Function.Exact f₀ f₁.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, (LinearMap.exact_iff.mp h01).symm]
  have hex12 : Function.Exact (LinearMap.range f₁).subtype f₂.rangeRestrict := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict,
      (LinearMap.exact_iff.mp h12).symm]
  have hex23 : Function.Exact (LinearMap.range f₂).subtype f₃.rangeRestrict := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict,
      (LinearMap.exact_iff.mp h23).symm]
  have hex34 : Function.Exact (LinearMap.range f₃).subtype f₄ := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, (LinearMap.exact_iff.mp h34).symm]
  have e1 := Module.length_eq_add_of_exact f₀ f₁.rangeRestrict h0 f₁.surjective_rangeRestrict hex01
  have e2 := Module.length_eq_add_of_exact (LinearMap.range f₁).subtype f₂.rangeRestrict
    (Submodule.subtype_injective _) f₂.surjective_rangeRestrict hex12
  have e3 := Module.length_eq_add_of_exact (LinearMap.range f₂).subtype f₃.rangeRestrict
    (Submodule.subtype_injective _) f₃.surjective_rangeRestrict hex23
  have e4 := Module.length_eq_add_of_exact (LinearMap.range f₃).subtype f₄
    (Submodule.subtype_injective _) h4 hex34
  calc
    Module.length A M₀ + Module.length A M₂ + Module.length A M₄
        = Module.length A M₀ + (Module.length A (LinearMap.range f₁) +
            Module.length A (LinearMap.range f₂)) +
            (Module.length A (LinearMap.range f₃) + Module.length A M₅) := by
          rw [e2, e4]
    _ = (Module.length A M₀ + Module.length A (LinearMap.range f₁)) +
          (Module.length A (LinearMap.range f₂) + Module.length A (LinearMap.range f₃)) +
          Module.length A M₅ := by
          ac_rfl
    _ = Module.length A M₁ + Module.length A M₃ + Module.length A M₅ := by
          rw [← e1, ← e3]

/-- Sum of `Module.length` along the even and odd positions of the six-term Mayer–Vietoris exact
sequence in `ℕ∞`. -/
theorem length_mayerVietoris_add_eq (I J : Ideal A) (a : A) :
    Module.length A (regDenomKer (I ⊓ J) a) + Module.length A (regDenomKer (I ⊔ J) a) +
        Module.length A (regDenomCoker I a) + Module.length A (regDenomCoker J a) =
      Module.length A (regDenomKer I a) + Module.length A (regDenomKer J a) +
        Module.length A (regDenomCoker (I ⊓ J) a) + Module.length A (regDenomCoker (I ⊔ J) a) := by
  obtain ⟨h0, h01, h12, h23, h34, h4⟩ := mayerVietoris_exactSequence I J a
  have h6 := length_mayerVietoris_sixTerm_eq (mvEta I J a) (mvAlpha I J a) (mvDelta I J a)
    (mvBeta I J a) (mvGamma I J a) h0 h01 h12 h23 h34 h4
  rw [Module.length_prod, Module.length_prod] at h6
  simpa [add_assoc] using h6

/-- In a Noetherian local ring `(A, m)`, if `(I ⊓ J) ⊔ Ideal.span {a}` has radical equal to
`IsLocalRing.maximalIdeal A`, all eight Mayer–Vietoris modules have finite length and satisfy the
natural-number length sum equality. -/
theorem length_mayerVietoris_toNat_add_eq [IsLocalRing A] [IsNoetherianRing A]
    (I J : Ideal A) (a : A)
    (hrad : (I ⊓ J ⊔ Ideal.span {a}).radical = IsLocalRing.maximalIdeal A) :
    (Module.length A (regDenomKer (I ⊓ J) a)).toNat +
        (Module.length A (regDenomKer (I ⊔ J) a)).toNat +
        (Module.length A (regDenomCoker I a)).toNat +
        (Module.length A (regDenomCoker J a)).toNat =
      (Module.length A (regDenomKer I a)).toNat +
        (Module.length A (regDenomKer J a)).toNat +
        (Module.length A (regDenomCoker (I ⊓ J) a)).toNat +
        (Module.length A (regDenomCoker (I ⊔ J) a)).toNat := by
  have hmax : (I ⊓ J ⊔ Ideal.span {a}).radical.IsMaximal :=
    hrad ▸ IsLocalRing.maximalIdeal.isMaximal A
  have hk_inf : Module.length A (regDenomKer (I ⊓ J) a) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (isFiniteLength_regDenomKer_of_le hmax le_rfl)
  have hk_I : Module.length A (regDenomKer I a) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_regDenomKer_of_le hmax (sup_le_sup_right inf_le_left _))
  have hk_J : Module.length A (regDenomKer J a) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_regDenomKer_of_le hmax (sup_le_sup_right inf_le_right _))
  have hk_sup : Module.length A (regDenomKer (I ⊔ J) a) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_regDenomKer_of_le hmax
        (sup_le_sup_right (inf_le_left.trans le_sup_left) _))
  have hc_inf : Module.length A (regDenomCoker (I ⊓ J) a) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (isFiniteLength_regDenomCoker_of_le hmax le_rfl)
  have hc_I : Module.length A (regDenomCoker I a) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_regDenomCoker_of_le hmax (sup_le_sup_right inf_le_left _))
  have hc_J : Module.length A (regDenomCoker J a) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_regDenomCoker_of_le hmax (sup_le_sup_right inf_le_right _))
  have hc_sup : Module.length A (regDenomCoker (I ⊔ J) a) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_regDenomCoker_of_le hmax
        (sup_le_sup_right (inf_le_left.trans le_sup_left) _))
  have heq := length_mayerVietoris_add_eq I J a
  rw [← ENat.natCast_toNat hk_inf, ← ENat.natCast_toNat hk_sup, ← ENat.natCast_toNat hc_I,
    ← ENat.natCast_toNat hc_J, ← ENat.natCast_toNat hk_I, ← ENat.natCast_toNat hk_J,
    ← ENat.natCast_toNat hc_inf, ← ENat.natCast_toNat hc_sup] at heq
  exact_mod_cast heq

/-- In a Noetherian local ring `(A, m)`, if `(I ⊓ J) ⊔ Ideal.span {a}` has radical equal to
`IsLocalRing.maximalIdeal A`, the alternating sums of the four kernel lengths and four cokernel
lengths agree:
`ℓ(K_a^{I ⊓ J}) - ℓ(K_a^I) - ℓ(K_a^J) + ℓ(K_a^{I ⊔ J}) =`
`ℓ(C_a^{I ⊓ J}) - ℓ(C_a^I) - ℓ(C_a^J) + ℓ(C_a^{I ⊔ J})`. -/
theorem length_mayerVietoris_alternating_sum [IsLocalRing A] [IsNoetherianRing A]
    (I J : Ideal A) (a : A)
    (hrad : (I ⊓ J ⊔ Ideal.span {a}).radical = IsLocalRing.maximalIdeal A) :
    ((Module.length A (regDenomKer (I ⊓ J) a)).toNat : ℤ) -
        ((Module.length A (regDenomKer I a)).toNat : ℤ) -
        ((Module.length A (regDenomKer J a)).toNat : ℤ) +
        ((Module.length A (regDenomKer (I ⊔ J) a)).toNat : ℤ) =
      ((Module.length A (regDenomCoker (I ⊓ J) a)).toNat : ℤ) -
        ((Module.length A (regDenomCoker I a)).toNat : ℤ) -
        ((Module.length A (regDenomCoker J a)).toNat : ℤ) +
        ((Module.length A (regDenomCoker (I ⊔ J) a)).toNat : ℤ) := by
  have hnat :
      (((Module.length A (regDenomKer (I ⊓ J) a)).toNat +
          (Module.length A (regDenomKer (I ⊔ J) a)).toNat +
          (Module.length A (regDenomCoker I a)).toNat +
          (Module.length A (regDenomCoker J a)).toNat : ℕ) : ℤ) =
        (((Module.length A (regDenomKer I a)).toNat +
          (Module.length A (regDenomKer J a)).toNat +
          (Module.length A (regDenomCoker (I ⊓ J) a)).toNat +
          (Module.length A (regDenomCoker (I ⊔ J) a)).toNat : ℕ) : ℤ) :=
    congrArg (Nat.cast (R := ℤ)) (length_mayerVietoris_toNat_add_eq I J a hrad)
  push_cast at hnat
  omega

/-- Explicit `m`-primary formulation of `length_mayerVietoris_alternating_sum` when
`(I ⊓ J) ⊔ Ideal.span {a}` satisfies `IsPrimary` with radical `IsLocalRing.maximalIdeal A`. -/
theorem length_mayerVietoris_alternating_sum_of_isPrimary [IsLocalRing A] [IsNoetherianRing A]
    (I J : Ideal A) (a : A)
    (hprim : (I ⊓ J ⊔ Ideal.span {a}).IsPrimary ∧
      (I ⊓ J ⊔ Ideal.span {a}).radical = IsLocalRing.maximalIdeal A) :
    ((Module.length A (regDenomKer (I ⊓ J) a)).toNat : ℤ) -
        ((Module.length A (regDenomKer I a)).toNat : ℤ) -
        ((Module.length A (regDenomKer J a)).toNat : ℤ) +
        ((Module.length A (regDenomKer (I ⊔ J) a)).toNat : ℤ) =
      ((Module.length A (regDenomCoker (I ⊓ J) a)).toNat : ℤ) -
        ((Module.length A (regDenomCoker I a)).toNat : ℤ) -
        ((Module.length A (regDenomCoker J a)).toNat : ℤ) +
        ((Module.length A (regDenomCoker (I ⊔ J) a)).toNat : ℤ) :=
  length_mayerVietoris_alternating_sum I J a hprim.2

end

end FiniteLengthAndAlternatingSum

end Papers.arxiv_2608_21102
