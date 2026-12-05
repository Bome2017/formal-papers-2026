module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Hoang Bien, Peter Vassilev Danchev,
   Mojtaba Ramezan-Nassab, "Generalized $t$-Fine and Quasi $t$-Fine Rings", arXiv:2609.19882,
   https://arxiv.org/abs/2609.19882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2609_19882.Defs
public import TauCeti.Algebra.OreExtension.SkewPolynomial

import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Factor Rings, Nil Extensions, and Unit-Restricted Generalized $t$-Fine Rings

Passage of the generalized fine and generalized $t$-fine properties across surjective ring
homomorphisms, quotients by two-sided ideals, nil-ideal extensions, trivial square-zero extensions,
truncated skew polynomial rings, and Jacobson-radical quotients, together with characterizations of
generalized $t$-fine UU and WJU rings from Mai Hoang Bien, Peter Vassilev Danchev, and Mojtaba
Ramezan-Nassab, *Generalized $t$-Fine and Quasi $t$-Fine Rings* (`arXiv:2609.19882`), proved in
standard Lean axioms.

## Main declarations

* Factor rings and nil extensions: `IsGeneralizedTFineRing.of_surjective`,
  `IsGeneralizedFineRing.of_surjective`, `isGeneralizedTFineRing_quotient_of_ne_top`,
  `isGeneralizedFineRing_quotient_of_ne_top`, `le_jacobson_of_forall_isNilpotent`,
  `isNilpotent_of_quotient_mk`, `isGeneralizedTFineRing_of_surjective_of_ker_nil`,
  `isGeneralizedFineRing_of_surjective_of_ker_nil`,
  `isGeneralizedTFineRing_of_quotient_of_forall_isNilpotent`, and
  `isGeneralizedFineRing_of_quotient_of_forall_isNilpotent`.
* Trivial and truncated skew polynomial extensions: `isGeneralizedTFineRing_trivSqZeroExt_iff`,
  `isGeneralizedFineRing_trivSqZeroExt_iff`,
  `isGeneralizedTFineRing_quotient_skewPolynomial_X_pow_iff`,
  `isGeneralizedFineRing_quotient_skewPolynomial_X_pow_iff`,
  `isGeneralizedTFineRing_extensions_tfae`, and
  `isGeneralizedTFineRing_oreExtension_quotient_X_pow_iff`.
* Jacobson-radical quotients and sharpness:
  `isTFineRing_quotient_jacobson_of_isGeneralizedTFineRing`,
  `isGeneralizedTFineRing_of_isTFineRing_quotient_jacobson`,
  `not_isGeneralizedTFineRing_powerSeries_of_field`,
  `not_isGeneralizedTFineRing_polynomial_of_field`, and
  `isTFineRing_quotient_jacobson_powerSeries_and_not_isGeneralizedTFineRing`.
* UU, WUU, JU, and WJU rings: `IsUURing`, `IsWUURing`, `IsJURing`, `IsWJURing`,
  `nonempty_ringEquiv_zmod_two_of_isFineRing_of_isUURing`,
  `isGeneralizedFineRing_and_isJURing_iff_nonempty_ringEquiv_zmod_two`,
  `nonempty_quotient_jacobson_ringEquiv_zmod_two_of_isGeneralizedTFineRing_of_isUURing`,
  `isGeneralizedTFineRing_and_isUURing_of_quotient_jacobson_ringEquiv_zmod_two`,
  `nonempty_quotient_jacobson_ringEquiv_zmod_two_or_three_of_isGeneralizedTFineRing_of_isWJURing`,
  and `isGeneralizedTFineRing_and_isWJURing_of_quotient_jacobson_ringEquiv_zmod_two_or_three`.

## Source correspondence

In `Generalized_t-Fine_Rings__final.tex`: Subsection 2.1
(`\label{sec2}`, lines 384–432 and lines 441–458; the polynomial-identity corollary on lines
435–437 is treated in `Papers/arxiv_2609_19882/MatrixEndo.lean`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19882

universe u

/-! ### Factor rings and nil-ideal extensions -/

section FactorRings
variable {R S : Type*} [Ring R] [Ring S]

private lemma notMem_jacobson_of_surjective (f : R →+* S) (hf : Function.Surjective f) {a : R}
    (hfa : f a ∉ Ring.jacobson S) : a ∉ Ring.jacobson R := fun ha ↦ hfa <|
  TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    simpa [map_add, map_mul] using
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp ha x).map f
/-- Surjective ring homomorphisms onto nontrivial rings preserve `IsGeneralizedTFineRing`. -/
theorem IsGeneralizedTFineRing.of_surjective [Nontrivial S] [IsGeneralizedTFineRing R]
    (f : R →+* S) (hf : Function.Surjective f) : IsGeneralizedTFineRing S := by
  refine isGeneralizedTFineRing_iff.mpr ⟨inferInstance, fun b hb ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hf b
  exact (((isGeneralizedTFineRing_iff (R := R)).mp inferInstance).2 a
    (notMem_jacobson_of_surjective f hf hb)).map f
/-- Surjective ring homomorphisms onto nontrivial rings preserve `IsGeneralizedFineRing`. -/
theorem IsGeneralizedFineRing.of_surjective [Nontrivial S] [IsGeneralizedFineRing R]
    (f : R →+* S) (hf : Function.Surjective f) : IsGeneralizedFineRing S := by
  refine isGeneralizedFineRing_iff.mpr ⟨inferInstance, fun b hb ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hf b
  exact (((isGeneralizedFineRing_iff (R := R)).mp inferInstance).2 a
    (notMem_jacobson_of_surjective f hf hb)).map f
/-- Quotients of generalized $t$-fine rings by proper two-sided ideals are generalized $t$-fine. -/
theorem isGeneralizedTFineRing_quotient_of_ne_top [IsGeneralizedTFineRing R] (I : Ideal R)
    [I.IsTwoSided] (hI : I ≠ ⊤) : IsGeneralizedTFineRing (R ⧸ I) := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  exact IsGeneralizedTFineRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
/-- Quotients of generalized fine rings by proper two-sided ideals are generalized fine. -/
theorem isGeneralizedFineRing_quotient_of_ne_top [IsGeneralizedFineRing R] (I : Ideal R)
    [I.IsTwoSided] (hI : I ≠ ⊤) : IsGeneralizedFineRing (R ⧸ I) := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  exact IsGeneralizedFineRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
/-- Every left nil-ideal of an associative unital ring $R$ is contained in $\mathrm{J}(R)$. -/
theorem le_jacobson_of_forall_isNilpotent {I : Ideal R} (hI : ∀ x ∈ I, IsNilpotent x) :
    I ≤ Ring.jacobson R := fun x hx ↦
  TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ hI (y * x) (I.mul_mem_left y hx)
private lemma isNilpotent_of_map_of_ker_nil (f : R →+* S)
    (hker : ∀ x ∈ RingHom.ker f, IsNilpotent x) {q : R} (hq : IsNilpotent (f q)) :
    IsNilpotent q := by
  obtain ⟨k, hqk⟩ := hq
  obtain ⟨m, hqkm⟩ := hker (q ^ k) (by rw [RingHom.mem_ker, map_pow, hqk])
  exact ⟨k * m, by rwa [pow_mul]⟩
/-- Modulo a nil two-sided ideal $I$, nilpotence of a residue class lifts to nilpotence in $R$. -/
theorem isNilpotent_of_quotient_mk {I : Ideal R} [I.IsTwoSided] (hI : ∀ x ∈ I, IsNilpotent x)
    {q : R} (hq : IsNilpotent (Ideal.Quotient.mk I q)) : IsNilpotent q :=
  isNilpotent_of_map_of_ker_nil (Ideal.Quotient.mk I) (by rwa [Ideal.mk_ker]) hq
private lemma notMem_jacobson_map_of_surjective_of_ker_le (f : R →+* S) (hf : Function.Surjective f)
    (hle : RingHom.ker f ≤ Ring.jacobson R) {a : R} (ha : a ∉ Ring.jacobson R) :
    f a ∉ Ring.jacobson S := by
  have : IsLocalHom f := Ring.isLocalHom_of_surjective_of_ker_le_jacobson hf hle
  refine fun hfa ↦ ha (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ ?_)
  exact (isUnit_map_iff f (1 + y * a)).mp
    (by simpa [map_add, map_mul] using
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hfa (f y))
private lemma ringChar_pos_of_ringHom_of_ker_nil (f : R →+* S)
    (hker : ∀ x ∈ RingHom.ker f, IsNilpotent x) (hcharS : 0 < ringChar S) : 0 < ringChar R := by
  let N : ℕ := ringChar S
  obtain ⟨m, hm⟩ := hker (N : R) (by rw [RingHom.mem_ker, map_natCast, ringChar.Nat.cast_ringChar])
  exact Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (pow_pos hcharS m).ne'
    ((ringChar.spec R (N ^ m)).mp (by rw [Nat.cast_pow, hm])))
/-- If $f : R \to S$ is a surjective ring homomorphism with nil kernel and $S$ is generalized
$t$-fine, then $R$ is generalized $t$-fine. -/
theorem isGeneralizedTFineRing_of_surjective_of_ker_nil [IsGeneralizedTFineRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hker : ∀ x ∈ RingHom.ker f, IsNilpotent x) :
    IsGeneralizedTFineRing R := by
  have : Nontrivial S := IsGeneralizedTFineRing.nontrivial S
  have : Nontrivial R := f.domain_nontrivial
  have hkerJ : RingHom.ker f ≤ Ring.jacobson R := le_jacobson_of_forall_isNilpotent hker
  have : IsLocalHom f := Ring.isLocalHom_of_surjective_of_ker_le_jacobson hf hkerJ
  have hcharR : 0 < ringChar R :=
    ringChar_pos_of_ringHom_of_ker_nil f hker ringChar_pos_of_isGeneralizedTFineRing
  refine isGeneralizedTFineRing_iff.mpr ⟨inferInstance, fun a ha ↦ ?_⟩
  obtain ⟨ubar, hubar, qbar, hqbar, huqbar⟩ := isTFineElement_iff.mp <|
    ((isGeneralizedTFineRing_iff (R := S)).mp inferInstance).2 (f a)
      (notMem_jacobson_map_of_surjective_of_ker_le f hf hkerJ ha)
  obtain ⟨u₀, hu₀⟩ := hf (ubar : S)
  obtain ⟨u, rfl⟩ : IsUnit u₀ := (isUnit_map_iff f u₀).mp (hu₀ ▸ ubar.isUnit)
  have hq_nil : IsNilpotent (a - (u : R)) := isNilpotent_of_map_of_ker_nil f hker <| by
    rw [map_sub, hu₀, ← huqbar, add_sub_cancel_left]; exact hqbar
  obtain ⟨t, ht_pos, hubart⟩ := isOfFinOrder_iff_pow_eq_one.mp hubar
  have hc_ker : (u : R) ^ t - 1 ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_one, hu₀, ← Units.val_pow_eq_pow_val, hubart,
      Units.val_one, sub_self]
  obtain ⟨w, hw_fin, hw_eq⟩ := isOfFinOrder_unit_one_add_of_ringChar_pos hcharR (hker _ hc_ker)
  have hut_eq : u ^ t = w := Units.ext (by rw [Units.val_pow_eq_pow_val, hw_eq, add_sub_cancel])
  obtain ⟨k, hk_pos, hwk⟩ := isOfFinOrder_iff_pow_eq_one.mp (hut_eq ▸ hw_fin)
  exact isTFineElement_iff.mpr
    ⟨u, isOfFinOrder_iff_pow_eq_one.mpr ⟨t * k, mul_pos ht_pos hk_pos, by rwa [pow_mul]⟩,
      a - (u : R), hq_nil, add_sub_cancel (u : R) a⟩
/-- If $f : R \to S$ is a surjective ring homomorphism with nil kernel and $S$ is generalized fine,
then $R$ is generalized fine. -/
theorem isGeneralizedFineRing_of_surjective_of_ker_nil [IsGeneralizedFineRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hker : ∀ x ∈ RingHom.ker f, IsNilpotent x) :
    IsGeneralizedFineRing R := by
  have : Nontrivial R := f.domain_nontrivial
  have hkerJ : RingHom.ker f ≤ Ring.jacobson R := le_jacobson_of_forall_isNilpotent hker
  have : IsLocalHom f := Ring.isLocalHom_of_surjective_of_ker_le_jacobson hf hkerJ
  refine isGeneralizedFineRing_iff.mpr ⟨inferInstance, fun a ha ↦ ?_⟩
  obtain ⟨ubar, qbar, hqbar, huqbar⟩ := isFineElement_iff.mp <|
    ((isGeneralizedFineRing_iff (R := S)).mp inferInstance).2 (f a)
      (notMem_jacobson_map_of_surjective_of_ker_le f hf hkerJ ha)
  obtain ⟨u₀, hu₀⟩ := hf (ubar : S)
  obtain ⟨u, rfl⟩ : IsUnit u₀ := (isUnit_map_iff f u₀).mp (hu₀ ▸ ubar.isUnit)
  have hq_nil : IsNilpotent (a - (u : R)) := isNilpotent_of_map_of_ker_nil f hker <| by
    rw [map_sub, hu₀, ← huqbar, add_sub_cancel_left]; exact hqbar
  exact isFineElement_iff.mpr ⟨u, a - (u : R), hq_nil, add_sub_cancel (u : R) a⟩
/-- If $I$ is a nil two-sided ideal of $R$ and $R / I$ is generalized $t$-fine, so is $R$. -/
theorem isGeneralizedTFineRing_of_quotient_of_forall_isNilpotent (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) [IsGeneralizedTFineRing (R ⧸ I)] : IsGeneralizedTFineRing R :=
  isGeneralizedTFineRing_of_surjective_of_ker_nil (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
/-- If $I$ is a nil two-sided ideal of $R$ and $R / I$ is generalized fine, so is $R$. -/
theorem isGeneralizedFineRing_of_quotient_of_forall_isNilpotent (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) [IsGeneralizedFineRing (R ⧸ I)] : IsGeneralizedFineRing R :=
  isGeneralizedFineRing_of_surjective_of_ker_nil (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

end FactorRings

/-! ### Trivial square-zero extensions and truncated skew polynomial rings -/

section TrivialExtensions
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]

variable (R M) in
private def trivSqZeroInlRingHom : R →+* TrivSqZeroExt R M :=
  { toFun := TrivSqZeroExt.inl, map_one' := TrivSqZeroExt.inl_one M,
    map_mul' := TrivSqZeroExt.inl_mul M, map_zero' := TrivSqZeroExt.inl_zero M,
    map_add' := TrivSqZeroExt.inl_add M }
variable (R M) in
private def trivSqZeroFstRingHom : TrivSqZeroExt R M →+* R :=
  { toFun := TrivSqZeroExt.fst, map_one' := TrivSqZeroExt.fst_one,
    map_mul' := TrivSqZeroExt.fst_mul, map_zero' := TrivSqZeroExt.fst_zero,
    map_add' := TrivSqZeroExt.fst_add }
private lemma trivSqZeroFstRingHom_surjective :
    Function.Surjective (trivSqZeroFstRingHom R M) :=
  fun r ↦ ⟨TrivSqZeroExt.inl r, TrivSqZeroExt.fst_inl M r⟩

variable [SMulCommClass R Rᵐᵒᵖ M]
private lemma isNilpotent_of_mem_ker_trivSqZeroFstRingHom {x : TrivSqZeroExt R M}
    (hx : x ∈ RingHom.ker (trivSqZeroFstRingHom R M)) : IsNilpotent x := by
  have hfst : x.fst = 0 := hx
  have hx_eq := (TrivSqZeroExt.inl_fst_add_inr_snd_eq x).symm
  rw [hfst, TrivSqZeroExt.inl_zero, zero_add] at hx_eq
  exact ⟨2, by rw [hx_eq, sq, TrivSqZeroExt.inr_mul_inr]⟩
/-- For any associative unital ring $R$ and $(R, R)$-bimodule $M$, $T(R, M)$ (`TrivSqZeroExt R M`)
is generalized $t$-fine if and only if $R$ is generalized $t$-fine. -/
theorem isGeneralizedTFineRing_trivSqZeroExt_iff :
    IsGeneralizedTFineRing (TrivSqZeroExt R M) ↔ IsGeneralizedTFineRing R := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : IsGeneralizedTFineRing (TrivSqZeroExt R M) := h
    have : Nontrivial (TrivSqZeroExt R M) := IsGeneralizedTFineRing.nontrivial _
    have : Nontrivial R := (trivSqZeroInlRingHom R M).domain_nontrivial
    exact IsGeneralizedTFineRing.of_surjective (trivSqZeroFstRingHom R M)
      trivSqZeroFstRingHom_surjective
  · have : IsGeneralizedTFineRing R := h
    exact isGeneralizedTFineRing_of_surjective_of_ker_nil (trivSqZeroFstRingHom R M)
      trivSqZeroFstRingHom_surjective fun _ ↦ isNilpotent_of_mem_ker_trivSqZeroFstRingHom
/-- For any associative unital ring $R$ and $(R, R)$-bimodule $M$, $T(R, M)$ (`TrivSqZeroExt R M`)
is generalized fine if and only if $R$ is generalized fine. -/
theorem isGeneralizedFineRing_trivSqZeroExt_iff :
    IsGeneralizedFineRing (TrivSqZeroExt R M) ↔ IsGeneralizedFineRing R := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : IsGeneralizedFineRing (TrivSqZeroExt R M) := h
    have : Nontrivial R := (trivSqZeroInlRingHom R M).domain_nontrivial
    exact IsGeneralizedFineRing.of_surjective (trivSqZeroFstRingHom R M)
      trivSqZeroFstRingHom_surjective
  · have : IsGeneralizedFineRing R := h
    exact isGeneralizedFineRing_of_surjective_of_ker_nil (trivSqZeroFstRingHom R M)
      trivSqZeroFstRingHom_surjective fun _ ↦ isNilpotent_of_mem_ker_trivSqZeroFstRingHom

end TrivialExtensions

section SkewExtensions
variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

private lemma skewMonomial_mul_coeff_zero (k : ℕ) (r : R) (q : SkewPolynomial R) :
    (SkewPolynomial.monomial k r * q).coeff 0 = if k = 0 then r * q.coeff 0 else 0 := by
  induction q using SkewPolynomial.induction with
  | h0 => simp [mul_zero]
  | ha m s q' _ _ ih =>
    rw [mul_add, SkewPolynomial.coeff_add, SkewPolynomial.monomial_mul_monomial,
      SkewPolynomial.coeff_monomial, ih, SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial]
    split_ifs <;> first | omega | simp_all
private lemma skewCoeff_mul_zero (p q : SkewPolynomial R) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  induction p using SkewPolynomial.induction with
  | h0 => simp
  | ha k r p' _ _ ih =>
    rw [add_mul, SkewPolynomial.coeff_add, skewMonomial_mul_coeff_zero, ih,
      SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial]
    split_ifs <;> simp [add_mul]
variable (R) in
private noncomputable def skewConstantCoeff : SkewPolynomial R →+* R :=
  { toFun := fun p ↦ p.coeff 0, map_one' := SkewPolynomial.coeff_one_zero,
    map_mul' := skewCoeff_mul_zero, map_zero' := SkewPolynomial.coeff_zero 0,
    map_add' := fun p q ↦ SkewPolynomial.coeff_add p q 0 }
private lemma exists_eq_mul_X_of_coeff_zero {p : SkewPolynomial R} :
    p.coeff 0 = 0 → ∃ g : SkewPolynomial R, p = g * SkewPolynomial.X := by
  induction p using SkewPolynomial.induction with
  | h0 => exact fun _ ↦ ⟨0, (zero_mul _).symm⟩
  | ha k r q hmem hr0 ih =>
    intro hp0; rcases k with _ | k
    · have hq0 : q.coeff 0 = 0 := SkewPolynomial.notMem_support_iff.mp hmem
      rw [SkewPolynomial.coeff_add, SkewPolynomial.monomial_zero_left, SkewPolynomial.coeff_C_zero,
        hq0, add_zero] at hp0
      exact False.elim (hr0 hp0)
    · rw [SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial_succ, zero_add] at hp0
      obtain ⟨g, rfl⟩ := ih hp0
      exact ⟨SkewPolynomial.monomial k r + g, by rw [add_mul, SkewPolynomial.monomial_mul_X]⟩
private lemma exists_pow_eq_mul_X_pow_of_coeff_zero {p : SkewPolynomial R} (hp : p.coeff 0 = 0) :
    ∀ m : ℕ, ∃ g : SkewPolynomial R, p ^ m = g * SkewPolynomial.X ^ m
  | 0 => ⟨1, by simp⟩
  | m + 1 => by
    obtain ⟨g, hg⟩ := exists_pow_eq_mul_X_pow_of_coeff_zero hp m
    obtain ⟨q, hq⟩ := exists_eq_mul_X_of_coeff_zero hp
    refine ⟨g * q.sum fun a b ↦ SkewPolynomial.monomial a (SkewPolynomial.φ^[m] b), ?_⟩
    calc p ^ (m + 1)
        = g * (SkewPolynomial.X ^ m * q) * SkewPolynomial.X := by
            rw [pow_succ, hg, hq]; simp only [mul_assoc]
      _ = (g * q.sum fun a b ↦ SkewPolynomial.monomial a (SkewPolynomial.φ^[m] b)) *
            SkewPolynomial.X ^ (m + 1) := by
          rw [SkewPolynomial.X_pow_mul, pow_succ]; simp only [mul_assoc]
private lemma span_X_pow_le_ker_skewConstantCoeff {n : ℕ} (hn : 1 ≤ n) :
    (TwoSidedIdeal.span ({SkewPolynomial.X ^ n} : Set (SkewPolynomial R))).asIdeal ≤
      RingHom.ker (skewConstantCoeff R) := by
  have hts : TwoSidedIdeal.span ({SkewPolynomial.X ^ n} : Set (SkewPolynomial R)) ≤
      (RingHom.ker (skewConstantCoeff R)).toTwoSided := by
    rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_toTwoSided,
      RingHom.mem_ker]
    change (SkewPolynomial.X ^ n : SkewPolynomial R).coeff 0 = 0
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [SkewPolynomial.X_pow_eq_monomial, SkewPolynomial.coeff_monomial_succ]
  exact fun _ hp ↦ Ideal.mem_toTwoSided.mp (hts (TwoSidedIdeal.mem_asIdeal.mp hp))
variable (R) in
private noncomputable def truncatedSkewConstantCoeff {n : ℕ} (hn : 1 ≤ n) :
    (SkewPolynomial R ⧸
        (TwoSidedIdeal.span ({SkewPolynomial.X ^ n} : Set (SkewPolynomial R))).asIdeal) →+* R :=
  Ideal.Quotient.lift _ (skewConstantCoeff R) (span_X_pow_le_ker_skewConstantCoeff hn)
private lemma truncatedSkewConstantCoeff_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (truncatedSkewConstantCoeff R hn) := fun r ↦
  ⟨Ideal.Quotient.mk _ (SkewPolynomial.CRingHom r), SkewPolynomial.coeff_C_zero⟩
private lemma isNilpotent_of_mem_ker_truncatedSkewConstantCoeff {n : ℕ} (hn : 1 ≤ n)
    {z : SkewPolynomial R ⧸
      (TwoSidedIdeal.span ({SkewPolynomial.X ^ n} : Set (SkewPolynomial R))).asIdeal}
    (hz : z ∈ RingHom.ker (truncatedSkewConstantCoeff R hn)) : IsNilpotent z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨g, hg⟩ := exists_pow_eq_mul_X_pow_of_coeff_zero (p := p) hz n
  exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, hg]; exact
    TwoSidedIdeal.mul_mem_left _ g (SkewPolynomial.X ^ n) (TwoSidedIdeal.subset_span rfl)⟩
/-- For any ring $R$ with a skew-polynomial twist and integer $n \ge 1$, the truncated skew
polynomial ring $R[x; \sigma] / \langle x^n \rangle$ is generalized $t$-fine iff $R$ is. -/
theorem isGeneralizedTFineRing_quotient_skewPolynomial_X_pow_iff {n : ℕ} (hn : 1 ≤ n) :
    IsGeneralizedTFineRing
        (SkewPolynomial R ⧸
          (TwoSidedIdeal.span ({SkewPolynomial.X ^ n} : Set (SkewPolynomial R))).asIdeal) ↔
      IsGeneralizedTFineRing R := by
  let I := (TwoSidedIdeal.span ({SkewPolynomial.X ^ n} : Set (SkewPolynomial R))).asIdeal
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : IsGeneralizedTFineRing (SkewPolynomial R ⧸ I) := h
    have : Nontrivial (SkewPolynomial R ⧸ I) := IsGeneralizedTFineRing.nontrivial _
    have : Nontrivial R :=
      ((Ideal.Quotient.mk I).comp (SkewPolynomial.CRingHom (R := R))).domain_nontrivial
    exact IsGeneralizedTFineRing.of_surjective (truncatedSkewConstantCoeff R hn)
      (truncatedSkewConstantCoeff_surjective hn)
  · have : IsGeneralizedTFineRing R := h
    exact isGeneralizedTFineRing_of_surjective_of_ker_nil (truncatedSkewConstantCoeff R hn)
      (truncatedSkewConstantCoeff_surjective hn) fun _ ↦
        isNilpotent_of_mem_ker_truncatedSkewConstantCoeff hn
/-- For any ring $R$ with a skew-polynomial twist and integer $n \ge 1$, the truncated skew
polynomial ring $R[x; \sigma] / \langle x^n \rangle$ is generalized fine iff $R$ is. -/
theorem isGeneralizedFineRing_quotient_skewPolynomial_X_pow_iff {n : ℕ} (hn : 1 ≤ n) :
    IsGeneralizedFineRing
        (SkewPolynomial R ⧸
          (TwoSidedIdeal.span ({SkewPolynomial.X ^ n} : Set (SkewPolynomial R))).asIdeal) ↔
      IsGeneralizedFineRing R := by
  let I := (TwoSidedIdeal.span ({SkewPolynomial.X ^ n} : Set (SkewPolynomial R))).asIdeal
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : IsGeneralizedFineRing (SkewPolynomial R ⧸ I) := h
    have : Nontrivial R :=
      ((Ideal.Quotient.mk I).comp (SkewPolynomial.CRingHom (R := R))).domain_nontrivial
    exact IsGeneralizedFineRing.of_surjective (truncatedSkewConstantCoeff R hn)
      (truncatedSkewConstantCoeff_surjective hn)
  · have : IsGeneralizedFineRing R := h
    exact isGeneralizedFineRing_of_surjective_of_ker_nil (truncatedSkewConstantCoeff R hn)
      (truncatedSkewConstantCoeff_surjective hn) fun _ ↦
        isNilpotent_of_mem_ker_truncatedSkewConstantCoeff hn

end SkewExtensions

/-- Equivalence between generalized $t$-fineness of $R$, generalized $t$-fineness of all trivial
extensions $T(R, M)$ over $(R, R)$-bimodules $M$, and generalized $t$-fineness of all truncated
skew polynomial rings $R[x; \sigma] / \langle x^n \rangle$ for $n \ge 1$. -/
theorem isGeneralizedTFineRing_extensions_tfae (R : Type u) [Ring R]
    [MulSemiringAction (Multiplicative ℕ) R] :
    [IsGeneralizedTFineRing R,
     ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M],
       IsGeneralizedTFineRing (TrivSqZeroExt R M),
     ∀ n : ℕ, 1 ≤ n → IsGeneralizedTFineRing
       (SkewPolynomial R ⧸
         (TwoSidedIdeal.span ({SkewPolynomial.X ^ n} : Set (SkewPolynomial R))).asIdeal)].TFAE := by
  tfae_have 1 → 2 := fun h M _ _ _ _ ↦ isGeneralizedTFineRing_trivSqZeroExt_iff.mpr h
  tfae_have 2 → 1 := fun h ↦ by
    have : SMulCommClass R Rᵐᵒᵖ R := ⟨fun a b c ↦ (mul_assoc a c b.unop).symm⟩
    exact isGeneralizedTFineRing_trivSqZeroExt_iff.mp (h R)
  tfae_have 1 → 3 := fun h _ hn ↦
    (isGeneralizedTFineRing_quotient_skewPolynomial_X_pow_iff hn).mpr h
  tfae_have 3 → 1 := fun h ↦
    (isGeneralizedTFineRing_quotient_skewPolynomial_X_pow_iff (le_rfl : 1 ≤ 1)).mp (h 1 le_rfl)
  tfae_finish

section OreExtensionForm
private lemma span_asIdeal_le_comap_of_map {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (a : A)
    (b : B) (hab : f a = b) :
    (TwoSidedIdeal.span ({a} : Set A)).asIdeal ≤
      Ideal.comap f (TwoSidedIdeal.span ({b} : Set B)).asIdeal := by
  have hts : TwoSidedIdeal.span ({a} : Set A) ≤ (TwoSidedIdeal.span ({b} : Set B)).comap f := by
    rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, TwoSidedIdeal.mem_comap]
    simpa [hab] using TwoSidedIdeal.subset_span (s := ({b} : Set B)) rfl
  exact fun _ hx ↦ TwoSidedIdeal.mem_asIdeal.mpr
    ((TwoSidedIdeal.mem_comap f).mp (hts (TwoSidedIdeal.mem_asIdeal.mp hx)))
private noncomputable def quotientRingEquivOfGenerator {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+* B) (a : A) (b : B) (hab : e a = b) :
    (A ⧸ (TwoSidedIdeal.span ({a} : Set A)).asIdeal) ≃+*
      (B ⧸ (TwoSidedIdeal.span ({b} : Set B)).asIdeal) :=
  { Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (e : A →+* B)) fun _ hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (span_asIdeal_le_comap_of_map (e : A →+* B) a b hab hx) with
    invFun := Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (e.symm : B →+* A)) fun _ hy ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (span_asIdeal_le_comap_of_map (e.symm : B →+* A) b a (by simp [← hab]) hy)
    left_inv := fun z ↦ by obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z; simp
    right_inv := fun z ↦ by obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z; simp }
private lemma oreExtension_quotient_aux {R : Type*} [Ring R]
    [MulSemiringAction (Multiplicative ℕ) R] (σ : R →+* R)
    (hσ : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = σ.toIntAlgHom a) {n : ℕ}
    (hn : 1 ≤ n) :
    IsGeneralizedTFineRing
        (TauCeti.OreExtension σ.toIntAlgHom 0 ⧸
          (TwoSidedIdeal.span
            ({(TauCeti.OreExtension.X : TauCeti.OreExtension σ.toIntAlgHom 0) ^ n} :
              Set (TauCeti.OreExtension σ.toIntAlgHom 0))).asIdeal) ↔
      IsGeneralizedTFineRing R := by
  have heX : TauCeti.OreExtension.skewPolynomialEquiv (σ := σ.toIntAlgHom) hσ
      (TauCeti.OreExtension.X ^ n) = SkewPolynomial.X ^ n := by
    rw [map_pow, TauCeti.OreExtension.skewPolynomialEquiv_X]
  exact (RingEquiv.isGeneralizedTFineRing_iff (quotientRingEquivOfGenerator _ _ _ heX)).trans
    (isGeneralizedTFineRing_quotient_skewPolynomial_X_pow_iff hn)
/-- Explicit-endomorphism form for truncated skew polynomial rings
$R[x; \sigma] / \langle x^n \rangle$ modeled via `TauCeti.OreExtension σ.toIntAlgHom 0`. -/
theorem isGeneralizedTFineRing_oreExtension_quotient_X_pow_iff {R : Type*} [Ring R] (σ : R →+* R)
    {n : ℕ} (hn : 1 ≤ n) :
    IsGeneralizedTFineRing
        (TauCeti.OreExtension σ.toIntAlgHom 0 ⧸
          (TwoSidedIdeal.span
            ({(TauCeti.OreExtension.X : TauCeti.OreExtension σ.toIntAlgHom 0) ^ n} :
              Set (TauCeti.OreExtension σ.toIntAlgHom 0))).asIdeal) ↔
      IsGeneralizedTFineRing R :=
  @oreExtension_quotient_aux R _ σ.powersMulSemiringAction σ
    (fun a ↦ RingHom.powersMulSemiringAction_smul σ 1 a) n hn
end OreExtensionForm

/-! ### Jacobson-radical quotients and power-series/polynomial sharpness -/

section JacobsonQuotients
variable {R : Type*} [Ring R]

/-- A ring $R$ is fine if and only if $R$ is generalized fine and $\mathrm{J}(R) = 0$. -/
theorem isFineRing_iff_isGeneralizedFineRing_and_jacobson_eq_bot :
    IsFineRing R ↔ IsGeneralizedFineRing R ∧ Ring.jacobson R = ⊥ := by
  refine ⟨fun h ↦ ?_, fun ⟨hG, hJ⟩ ↦ ⟨?_⟩⟩
  · have : IsFineRing R := h; exact ⟨inferInstance, jacobson_eq_bot_of_isSimpleRing⟩
  · exact (show {x : R | x ≠ 0} = {x : R | x ∉ Ring.jacobson R} by ext x; simp [hJ]).trans
      hG.setOf_notMem_jacobson_eq
/-- If $R$ is a generalized $t$-fine ring, then $R / \mathrm{J}(R)$ is a $t$-fine ring. -/
theorem isTFineRing_quotient_jacobson_of_isGeneralizedTFineRing [IsGeneralizedTFineRing R] :
    IsTFineRing (R ⧸ Ring.jacobson R) := by
  have : Nontrivial R := IsGeneralizedTFineRing.nontrivial R
  exact isTFineRing_iff_isGeneralizedTFineRing_and_jacobson_eq_bot.mpr
    ⟨isGeneralizedTFineRing_quotient_of_ne_top (Ring.jacobson R) (Ring.jacobson_lt_top R).ne,
     Ring.jacobson_quotient_jacobson R⟩
/-- If $\mathrm{J}(R)$ is nil and $R / \mathrm{J}(R)$ is $t$-fine, then $R$ is generalized
$t$-fine. -/
theorem isGeneralizedTFineRing_of_isTFineRing_quotient_jacobson
    (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x) [IsTFineRing (R ⧸ Ring.jacobson R)] :
    IsGeneralizedTFineRing R :=
  isGeneralizedTFineRing_of_quotient_of_forall_isNilpotent (Ring.jacobson R) hJ
/-- Whenever $\mathrm{J}(R)$ is nil, $R$ is generalized $t$-fine iff $R / \mathrm{J}(R)$ is
$t$-fine. -/
theorem isGeneralizedTFineRing_iff_isTFineRing_quotient_jacobson_of_forall_isNilpotent
    (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x) :
    IsGeneralizedTFineRing R ↔ IsTFineRing (R ⧸ Ring.jacobson R) :=
  ⟨fun _ ↦ isTFineRing_quotient_jacobson_of_isGeneralizedTFineRing,
   fun _ ↦ isGeneralizedTFineRing_of_isTFineRing_quotient_jacobson hJ⟩
/-- If $R$ is a generalized fine ring, then $R / \mathrm{J}(R)$ is a fine ring. -/
theorem isFineRing_quotient_jacobson_of_isGeneralizedFineRing [IsGeneralizedFineRing R] :
    IsFineRing (R ⧸ Ring.jacobson R) :=
  isFineRing_iff_isGeneralizedFineRing_and_jacobson_eq_bot.mpr
    ⟨isGeneralizedFineRing_quotient_of_ne_top (Ring.jacobson R) (Ring.jacobson_lt_top R).ne,
     Ring.jacobson_quotient_jacobson R⟩
/-- If $\mathrm{J}(R)$ is nil and $R / \mathrm{J}(R)$ is fine, then $R$ is generalized fine. -/
theorem isGeneralizedFineRing_of_isFineRing_quotient_jacobson
    (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x) [IsFineRing (R ⧸ Ring.jacobson R)] :
    IsGeneralizedFineRing R :=
  isGeneralizedFineRing_of_quotient_of_forall_isNilpotent (Ring.jacobson R) hJ

end JacobsonQuotients

section PowerSeriesPolynomialSharpness
variable (F : Type*) [Field F]

/-- Over any field $F$, $F\llbracket X \rrbracket$ (`PowerSeries F`) is not generalized $t$-fine. -/
theorem not_isGeneralizedTFineRing_powerSeries_of_field :
    ¬ IsGeneralizedTFineRing (PowerSeries F) := fun hGTF ↦ by
  have htor := (isGeneralizedTFineRing_iff_isLocalRing_and_isMulTorsion_units_of_isNRRing.mp hGTF).2
  obtain ⟨u, hu_eq⟩ : IsUnit (1 + PowerSeries.X : PowerSeries F) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, PowerSeries.constantCoeff_X,
      add_zero]; exact isUnit_one
  obtain ⟨m, hm_pos, hum⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor u)
  have hcoe_eq : (((Polynomial.X + Polynomial.C (1 : F)) ^ m : Polynomial F) : PowerSeries F) =
      ((1 : Polynomial F) : PowerSeries F) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, map_one,
      add_comm, Polynomial.coe_one, ← hu_eq, ← Units.val_pow_eq_pow_val, hum, Units.val_one]
  have hdeg := congrArg Polynomial.natDegree (Polynomial.coe_inj.mp hcoe_eq)
  rw [(Polynomial.monic_X_add_C (1 : F)).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one,
    Polynomial.natDegree_one] at hdeg
  exact hm_pos.ne' hdeg
/-- Over any field $F$, $F[X]$ (`Polynomial F`) is not generalized $t$-fine. -/
theorem not_isGeneralizedTFineRing_polynomial_of_field :
    ¬ IsGeneralizedTFineRing (Polynomial F) := fun hGTF ↦ by
  have : IsLocalRing (Polynomial F) :=
    (isGeneralizedTFineRing_iff_isLocalRing_and_isMulTorsion_units_of_isNRRing.mp hGTF).1
  have hX_nu : ¬ IsUnit (Polynomial.X : Polynomial F) := fun hu ↦
    one_ne_zero (Polynomial.natDegree_X (R := F) ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
  have h1X_nu : ¬ IsUnit (1 - Polynomial.X : Polynomial F) := fun hu ↦
    one_ne_zero (Polynomial.natDegree_X_sub_C (1 : F) ▸ Polynomial.natDegree_eq_zero_of_isUnit
      (by simpa [map_one, neg_sub] using hu.neg))
  have h1J : (1 : Polynomial F) ∈ Ring.jacobson (Polynomial F) :=
    add_sub_cancel (Polynomial.X : Polynomial F) 1 ▸ (Ring.jacobson (Polynomial F)).add_mem
      (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hX_nu)
      (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr h1X_nu)
  exact (Ring.jacobson_lt_top (Polynomial F)).ne
    ((Ideal.eq_top_iff_one (Ring.jacobson (Polynomial F))).mpr h1J)
private lemma jacobson_powerSeries_eq_ker_constantCoeff :
    Ring.jacobson (PowerSeries F) = RingHom.ker (PowerSeries.constantCoeff (R := F)) := by
  ext f; rw [RingHom.mem_ker]; refine ⟨fun hfJ ↦ ?_, fun hf0 ↦ ?_⟩
  · by_contra hc0
    obtain ⟨u, rfl⟩ :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 (PowerSeries.constantCoeff f) hc0)
    exact notMem_jacobson_of_isFineElement
      (isFineElement_iff.mpr ⟨u, 0, IsNilpotent.zero, add_zero _⟩) hfJ
  · exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun g ↦ by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul, hf0, mul_zero, add_zero]
      exact isUnit_one
/-- Over any field $F$, the quotient of $F\llbracket X \rrbracket$ by its Jacobson radical is
isomorphic to $F$. -/
noncomputable def quotientJacobsonPowerSeriesRingEquiv :
    (PowerSeries F ⧸ Ring.jacobson (PowerSeries F)) ≃+* F :=
  (Ideal.quotEquivOfEq (jacobson_powerSeries_eq_ker_constantCoeff F)).trans
    (RingHom.quotientKerEquivOfSurjective fun a ↦
      ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩)
/-- Over any finite field $F$, $F\llbracket X \rrbracket / \mathrm{J}(F\llbracket X \rrbracket)$ is
$t$-fine whereas $F\llbracket X \rrbracket$ is not generalized $t$-fine, showing nilness of
$\mathrm{J}(R)$ is essential when lifting $t$-fineness modulo $\mathrm{J}(R)$. -/
theorem isTFineRing_quotient_jacobson_powerSeries_and_not_isGeneralizedTFineRing [Finite F] :
    IsTFineRing (PowerSeries F ⧸ Ring.jacobson (PowerSeries F)) ∧
      ¬ IsGeneralizedTFineRing (PowerSeries F) :=
  ⟨(RingEquiv.isTFineRing_iff (quotientJacobsonPowerSeriesRingEquiv F).symm).mp
      (isLocallyFiniteField_iff_isTFineRing.mp inferInstance),
   not_isGeneralizedTFineRing_powerSeries_of_field F⟩

end PowerSeriesPolynomialSharpness

/-! ### UU, WUU, JU, and WJU rings and generalized $t$-fine classifications -/

/-- A ring $R$ is a *UU ring* if $\mathcal{U}(R) = 1 + \mathrm{Nil}(R)$. -/
class IsUURing (R : Type*) [Ring R] : Prop where
  /-- Exact set equality $\mathcal{U}(R) = 1 + \mathrm{Nil}(R)$. -/
  setOf_isUnit_eq : {x : R | IsUnit x} = unipotentSet R
/-- A ring $R$ is a *WUU ring* if $\mathcal{U}(R) = \pm 1 + \mathrm{Nil}(R)$. -/
class IsWUURing (R : Type*) [Ring R] : Prop where
  /-- Exact set equality $\mathcal{U}(R) = \pm 1 + \mathrm{Nil}(R)$. -/
  setOf_isUnit_eq :
    {x : R | IsUnit x} = {x : R | ∃ q : R, IsNilpotent q ∧ (1 + q = x ∨ -1 + q = x)}
/-- A ring $R$ is a *JU ring* if $\mathcal{U}(R) = 1 + \mathrm{J}(R)$. -/
class IsJURing (R : Type*) [Ring R] : Prop where
  /-- Exact set equality $\mathcal{U}(R) = 1 + \mathrm{J}(R)$. -/
  setOf_isUnit_eq : {x : R | IsUnit x} = {x : R | ∃ j ∈ Ring.jacobson R, 1 + j = x}
/-- A ring $R$ is a *WJU ring* if $\mathcal{U}(R) = \pm 1 + \mathrm{J}(R)$. -/
class IsWJURing (R : Type*) [Ring R] : Prop where
  /-- Exact set equality $\mathcal{U}(R) = \pm 1 + \mathrm{J}(R)$. -/
  setOf_isUnit_eq :
    {x : R | IsUnit x} = {x : R | ∃ j ∈ Ring.jacobson R, 1 + j = x ∨ -1 + j = x}

section UnitRestrictedAPI
variable {R S : Type*} [Ring R] [Ring S]

/-- Elementwise unit characterization of `IsUURing R`. -/
theorem isUURing_iff : IsUURing R ↔ ∀ u : Rˣ, IsNilpotent ((u : R) - 1) := by
  refine ⟨fun ⟨h⟩ u ↦ ?_, fun h ↦ ⟨Set.ext fun x ↦ ⟨?_, unipotentSet_subset_isUnit⟩⟩⟩
  · have hu : (u : R) ∈ {x : R | IsUnit x} := u.isUnit
    rwa [h, mem_unipotentSet_iff_isNilpotent_sub_one] at hu
  · rintro ⟨u, rfl⟩; exact mem_unipotentSet_iff_isNilpotent_sub_one.mpr (h u)
/-- Elementwise unit characterization of `IsWUURing R`. -/
theorem isWUURing_iff :
    IsWUURing R ↔ ∀ u : Rˣ, IsNilpotent ((u : R) - 1) ∨ IsNilpotent ((u : R) + 1) := by
  refine ⟨fun ⟨h⟩ u ↦ ?_, fun h ↦ ⟨Set.ext fun x ↦ ⟨?_, ?_⟩⟩⟩
  · have hu : (u : R) ∈ {x : R | IsUnit x} := u.isUnit
    rw [h] at hu; rcases hu with ⟨q, hq, hqx | hqx⟩
    · exact Or.inl (by simpa [← hqx] using hq)
    · exact Or.inr (by rw [← hqx, show -1 + q + 1 = q by abel]; exact hq)
  · rintro ⟨u, rfl⟩
    exact (h u).elim (fun hm ↦ ⟨(u : R) - 1, hm, Or.inl (add_sub_cancel 1 _)⟩)
      fun hp ↦ ⟨(u : R) + 1, hp, Or.inr (by abel)⟩
  · rintro ⟨q, hq, rfl | rfl⟩
    · exact hq.isUnit_one_add
    · simpa [show -(1 + -q) = -1 + q by abel] using hq.neg.isUnit_one_add.neg
/-- Elementwise unit characterization of `IsJURing R`. -/
theorem isJURing_iff : IsJURing R ↔ ∀ u : Rˣ, (u : R) - 1 ∈ Ring.jacobson R := by
  refine ⟨fun ⟨h⟩ u ↦ ?_, fun h ↦ ⟨Set.ext fun x ↦ ⟨?_, ?_⟩⟩⟩
  · have hu : (u : R) ∈ {x : R | IsUnit x} := u.isUnit
    rw [h] at hu; obtain ⟨j, hj, hjx⟩ := hu; simpa [← hjx] using hj
  · rintro ⟨u, rfl⟩; exact ⟨(u : R) - 1, h u, add_sub_cancel 1 _⟩
  · rintro ⟨j, hj, rfl⟩; simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj 1
/-- Elementwise unit characterization of `IsWJURing R`. -/
theorem isWJURing_iff :
    IsWJURing R ↔ ∀ u : Rˣ, (u : R) - 1 ∈ Ring.jacobson R ∨ (u : R) + 1 ∈ Ring.jacobson R := by
  refine ⟨fun ⟨h⟩ u ↦ ?_, fun h ↦ ⟨Set.ext fun x ↦ ⟨?_, ?_⟩⟩⟩
  · have hu : (u : R) ∈ {x : R | IsUnit x} := u.isUnit
    rw [h] at hu; rcases hu with ⟨j, hj, hjx | hjx⟩
    · exact Or.inl (by simpa [← hjx] using hj)
    · exact Or.inr (by rw [← hjx, show -1 + j + 1 = j by abel]; exact hj)
  · rintro ⟨u, rfl⟩
    exact (h u).elim (fun hm ↦ ⟨(u : R) - 1, hm, Or.inl (add_sub_cancel 1 _)⟩)
      fun hp ↦ ⟨(u : R) + 1, hp, Or.inr (by abel)⟩
  · rintro ⟨j, hj, rfl | rfl⟩
    · simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj 1
    · have hu : IsUnit (1 + (-j)) := by
        simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
          ((Ring.jacobson R).neg_mem hj) 1
      simpa [show -(1 + -j) = -1 + j by abel] using hu.neg
/-- Every UU ring is a WUU ring. -/
instance IsUURing.toIsWUURing [IsUURing R] : IsWUURing R :=
  isWUURing_iff.mpr fun u ↦ Or.inl (isUURing_iff.mp inferInstance u)
/-- Every JU ring is a WJU ring. -/
instance IsJURing.toIsWJURing [IsJURing R] : IsWJURing R :=
  isWJURing_iff.mpr fun u ↦ Or.inl (isJURing_iff.mp inferInstance u)
/-- In any UU ring $R$, every element of $\mathrm{J}(R)$ is nilpotent. -/
theorem isNilpotent_mem_jacobson_of_isUURing [IsUURing R] {x : R} (hx : x ∈ Ring.jacobson R) :
    IsNilpotent x := by
  obtain ⟨u, hu⟩ : IsUnit (1 + x) := by
    simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx 1
  exact (show (u : R) - 1 = x by rw [hu, add_sub_cancel_left]) ▸ isUURing_iff.mp inferInstance u
/-- Ring equivalences preserve and reflect `IsUURing`. -/
theorem RingEquiv.isUURing_iff (e : R ≃+* S) : IsUURing R ↔ IsUURing S := by
  rw [Papers.arxiv_2609_19882.isUURing_iff, Papers.arxiv_2609_19882.isUURing_iff]
  exact ⟨fun h v ↦ by simpa [map_sub] using (h (Units.map e.symm.toMonoidHom v)).map (e : R →+* S),
    fun h u ↦ by simpa [map_sub] using (h (Units.map e.toMonoidHom u)).map (e.symm : S →+* R)⟩
/-- Ring equivalences preserve and reflect `IsWUURing`. -/
theorem RingEquiv.isWUURing_iff (e : R ≃+* S) : IsWUURing R ↔ IsWUURing S := by
  rw [Papers.arxiv_2609_19882.isWUURing_iff, Papers.arxiv_2609_19882.isWUURing_iff]
  exact ⟨fun h v ↦ (h (Units.map e.symm.toMonoidHom v)).imp
      (fun hm ↦ by simpa [map_sub] using hm.map (e : R →+* S))
      fun hp ↦ by simpa [map_add] using hp.map (e : R →+* S),
    fun h u ↦ (h (Units.map e.toMonoidHom u)).imp
      (fun hm ↦ by simpa [map_sub] using hm.map (e.symm : S →+* R))
      fun hp ↦ by simpa [map_add] using hp.map (e.symm : S →+* R)⟩
private lemma mem_jacobson_ringEquiv_iff (e : R ≃+* S) {x : R} :
    e x ∈ Ring.jacobson S ↔ x ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  refine ⟨fun h y ↦ ?_, fun h z ↦ ?_⟩
  · have hu : IsUnit (e (1 + y * x)) := by simpa [map_add, map_mul] using h (e y)
    simpa using hu.map (e.symm : S →+* R)
  · simpa using (h (e.symm z)).map (e : R →+* S)
/-- Ring equivalences preserve and reflect `IsJURing`. -/
theorem RingEquiv.isJURing_iff (e : R ≃+* S) : IsJURing R ↔ IsJURing S := by
  rw [Papers.arxiv_2609_19882.isJURing_iff, Papers.arxiv_2609_19882.isJURing_iff]
  exact ⟨fun h v ↦ by
      simpa [map_sub] using (mem_jacobson_ringEquiv_iff e).mpr (h (Units.map e.symm.toMonoidHom v)),
    fun h u ↦
      (mem_jacobson_ringEquiv_iff e).mp (by simpa [map_sub] using h (Units.map e.toMonoidHom u))⟩
/-- Ring equivalences preserve and reflect `IsWJURing`. -/
theorem RingEquiv.isWJURing_iff (e : R ≃+* S) : IsWJURing R ↔ IsWJURing S := by
  rw [Papers.arxiv_2609_19882.isWJURing_iff, Papers.arxiv_2609_19882.isWJURing_iff]
  exact ⟨fun h v ↦ (h (Units.map e.symm.toMonoidHom v)).imp
      (fun hm ↦ by simpa [map_sub] using (mem_jacobson_ringEquiv_iff e).mpr hm)
      fun hp ↦ by simpa [map_add] using (mem_jacobson_ringEquiv_iff e).mpr hp,
    fun h u ↦ (h (Units.map e.toMonoidHom u)).imp
      (fun hm ↦ (mem_jacobson_ringEquiv_iff e).mp (by simpa [map_sub] using hm))
      fun hp ↦ (mem_jacobson_ringEquiv_iff e).mp (by simpa [map_add] using hp)⟩

end UnitRestrictedAPI

section UnitRestrictedTheorems

private lemma units_zmod_two_val : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1 := by decide
private lemma units_zmod_three_val : ∀ u : (ZMod 3)ˣ, (u : ZMod 3) = 1 ∨ (u : ZMod 3) = -1 := by
  decide
private lemma units_zmod_four_sub_one_sq : ∀ u : (ZMod 4)ˣ, ((u : ZMod 4) - 1) ^ 2 = 0 := by decide
/-- The finite field $\mathbb{F}_2$ (`ZMod 2`) is a UU ring. -/
instance instIsUURingZModTwo : IsUURing (ZMod 2) :=
  isUURing_iff.mpr fun u ↦ by rw [units_zmod_two_val u, sub_self]; exact IsNilpotent.zero
/-- The finite field $\mathbb{F}_2$ (`ZMod 2`) is a JU ring. -/
instance instIsJURingZModTwo : IsJURing (ZMod 2) :=
  isJURing_iff.mpr fun u ↦ by rw [units_zmod_two_val u, sub_self]; exact (Ring.jacobson _).zero_mem
/-- The finite field $\mathbb{F}_3$ (`ZMod 3`) is a WUU ring. -/
instance instIsWUURingZModThree : IsWUURing (ZMod 3) :=
  isWUURing_iff.mpr fun u ↦ (units_zmod_three_val u).imp
    (fun h1 ↦ by rw [h1, sub_self]; exact IsNilpotent.zero)
    fun hm1 ↦ by rw [hm1, neg_add_cancel]; exact IsNilpotent.zero
/-- The finite field $\mathbb{F}_3$ (`ZMod 3`) is a WJU ring. -/
instance instIsWJURingZModThree : IsWJURing (ZMod 3) :=
  isWJURing_iff.mpr fun u ↦ (units_zmod_three_val u).imp
    (fun h1 ↦ by rw [h1, sub_self]; exact (Ring.jacobson _).zero_mem)
    fun hm1 ↦ by rw [hm1, neg_add_cancel]; exact (Ring.jacobson _).zero_mem
/-- The ring $\mathbb{Z}/4\mathbb{Z}$ (`ZMod 4`) is a non-semisimple UU ring. -/
instance instIsUURingZModFour : IsUURing (ZMod 4) :=
  isUURing_iff.mpr fun u ↦ ⟨2, units_zmod_four_sub_one_sq u⟩
/-- The ring $\mathbb{Z}/4\mathbb{Z}$ (`ZMod 4`) is a non-semisimple JU ring. -/
instance instIsJURingZModFour : IsJURing (ZMod 4) :=
  isJURing_iff.mpr fun u ↦ TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
    (Commute.all y _).isNilpotent_mul_left (isUURing_iff.mp inferInstance u)

private lemma central_eq_zero_or_isUnit_of_isSimpleRing {S : Type*} [Ring S] [IsSimpleRing S]
    {c : S} (hc : ∀ x : S, Commute c x) : c = 0 ∨ IsUnit c := by
  refine or_iff_not_imp_left.mpr fun hc0 ↦ ?_
  let J : Ideal S := Ideal.span {c}
  have : J.IsTwoSided := ⟨fun {z} b hz ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact Submodule.mem_span_singleton.mpr ⟨r * b, by
      change (r * b) * c = (r * c) * b; rw [mul_assoc, (hc b).symm.eq, ← mul_assoc]⟩⟩
  have hne : J.toTwoSided ≠ ⊥ := fun hbot ↦ hc0 <| by
    have hmem : c ∈ J.toTwoSided := Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton_self c)
    rwa [hbot, TwoSidedIdeal.mem_bot] at hmem
  have htop : J.toTwoSided = ⊤ := (eq_bot_or_eq_top J.toTwoSided).resolve_left hne
  obtain ⟨r, hr⟩ :=
    Submodule.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp (htop ▸ TwoSidedIdeal.mem_top S))
  change r * c = 1 at hr; exact ⟨⟨c, r, (hc r).eq.trans hr, hr⟩, rfl⟩
private lemma exists_sq_eq_zero_of_isNilpotent {S : Type*} [Ring S] [Nontrivial S] :
    ∀ {n : ℕ} {q : S}, q ≠ 0 → q ^ n = 0 → ∃ a : S, a ≠ 0 ∧ a * a = 0
  | 0, q, _, hq0 => False.elim (one_ne_zero (pow_zero q ▸ hq0))
  | 1, q, hq, hq1 => False.elim (hq (pow_one q ▸ hq1))
  | n + 2, q, hq, hqn => by
    by_cases hpow : q ^ (n + 1) = 0
    · exact exists_sq_eq_zero_of_isNilpotent hq hpow
    · exact ⟨q ^ (n + 1), hpow, by
        rw [← pow_add, show (n + 1) + (n + 1) = (n + 2) + n by omega, pow_add, hqn, zero_mul]⟩
/-- **Călugăreanu–Lam fine UU theorem**: every fine UU ring is isomorphic to $\mathbb{F}_2$
(`ZMod 2`). -/
theorem nonempty_ringEquiv_zmod_two_of_isFineRing_of_isUURing {S : Type*} [Ring S] [IsFineRing S]
    [IsUURing S] : Nonempty (S ≃+* ZMod 2) := by
  have : Nontrivial S := IsFineRing.nontrivial S
  have h2_nil : IsNilpotent (2 : S) := by
    have hneg2 : IsNilpotent (((-1 : Sˣ) : S) - 1) := isUURing_iff.mp inferInstance (-1)
    exact (show -(((-1 : Sˣ) : S) - 1) = (2 : S) by
      rw [Units.val_neg, Units.val_one, neg_sub, sub_neg_eq_add, one_add_one_eq_two]) ▸ hneg2.neg
  have h2 : (2 : S) = 0 :=
    (central_eq_zero_or_isUnit_of_isSimpleRing (c := (2 : S)) fun x ↦ Nat.cast_commute 2 x).elim id
      fun hu2 ↦ by obtain ⟨n, h2n⟩ := h2_nil; exact False.elim (not_isUnit_zero (h2n ▸ hu2.pow n))
  have hadd_self : ∀ x : S, x + x = 0 := fun x ↦ by rw [← two_mul, h2, zero_mul]
  have hnil_zero : ∀ q : S, IsNilpotent q → q = 0 := fun q ⟨n, hqn⟩ ↦ by
    by_contra hq0
    obtain ⟨a, ha0, ha2⟩ := exists_sq_eq_zero_of_isNilpotent hq0 hqn
    obtain ⟨u, b, hb, hub⟩ :=
      isFineElement_iff.mp (((isFineRing_iff (R := S)).mp inferInstance).2 a ha0)
    have hb_eq : b = (u : S) + a := by rw [← hub, ← add_assoc, hadd_self (u : S), zero_add]
    have hu1a : IsUnit (1 + a) := IsNilpotent.isUnit_one_add ⟨2, by rwa [sq]⟩
    obtain ⟨w, hw_eq⟩ : IsUnit ((1 + a) * (1 + b)) := hu1a.mul hb.isUnit_one_add
    have h1a_sq : (1 + a) * (1 + a) = 1 := by
      rw [mul_add, mul_one, add_mul, one_mul, ha2, add_zero, add_assoc, hadd_self a, add_zero]
    have hw_sub : (w : S) - 1 = (1 + a) * (u : S) := by
      rw [hw_eq, hb_eq, show (1 : S) + ((u : S) + a) = (1 + a) + (u : S) by abel, mul_add, h1a_sq,
        add_sub_cancel_left]
    obtain ⟨m, hwm⟩ := isUURing_iff.mp inferInstance w
    exact not_isUnit_zero ((hw_sub ▸ hwm) ▸ (hu1a.mul u.isUnit).pow m)
  have hunit_one : ∀ u : Sˣ, (u : S) = 1 := fun u ↦
    sub_eq_zero.mp (hnil_zero _ (isUURing_iff.mp inferInstance u))
  have : CharP S 2 := ⟨fun n ↦ by
    rw [← Nat.div_add_mod n 2, Nat.cast_add, Nat.cast_mul, Nat.cast_two, h2, zero_mul, zero_add]
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm, Nat.dvd_iff_mod_eq_zero]⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : ZMod 2 →+* S := ZMod.castHom dvd_rfl S
  refine ⟨(RingEquiv.ofBijective φ ⟨φ.injective, fun x ↦ ?_⟩).symm⟩
  by_cases hx0 : x = 0
  · exact ⟨0, hx0 ▸ map_zero φ⟩
  · obtain ⟨u, q, hq, rfl⟩ :=
      isFineElement_iff.mp (((isFineRing_iff (R := S)).mp inferInstance).2 x hx0)
    exact ⟨1, by rw [map_one, hunit_one u, hnil_zero q hq, add_zero]⟩

/-- **Zhou's generalized fine JU theorem**: a ring $R$ is both generalized fine and JU if and only
if $R / \mathrm{J}(R) \cong \mathbb{F}_2$ (`ZMod 2`). -/
theorem isGeneralizedFineRing_and_isJURing_iff_nonempty_ringEquiv_zmod_two {R : Type*} [Ring R] :
    (IsGeneralizedFineRing R ∧ IsJURing R) ↔ Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) := by
  refine ⟨fun ⟨hGF, hJU⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have : IsGeneralizedFineRing R := hGF
    have : IsFineRing (R ⧸ Ring.jacobson R) := isFineRing_quotient_jacobson_of_isGeneralizedFineRing
    have : IsUURing (R ⧸ Ring.jacobson R) := isUURing_iff.mpr fun v ↦ by
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (v : R ⧸ Ring.jacobson R)
      obtain ⟨u, rfl⟩ : IsUnit x := Ring.isUnit_quotient_jacobson_iff.mp (hx ▸ v.isUnit)
      have hv1 : (v : R ⧸ Ring.jacobson R) - 1 = 0 := by
        rw [← hx, ← map_one (Ideal.Quotient.mk (Ring.jacobson R)), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
        exact isJURing_iff.mp hJU u
      exact hv1 ▸ IsNilpotent.zero
    exact nonempty_ringEquiv_zmod_two_of_isFineRing_of_isUURing
  · let π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
    have : Nontrivial (R ⧸ Ring.jacobson R) :=
      (e : (R ⧸ Ring.jacobson R) →+* ZMod 2).domain_nontrivial
    have : Nontrivial R := π.domain_nontrivial
    refine ⟨isGeneralizedFineRing_iff.mpr ⟨inferInstance, fun x hx ↦ ?_⟩,
      isJURing_iff.mpr fun u ↦ ?_⟩
    · have hex0 : e (π x) ≠ 0 := fun h0 ↦
        hx (Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h0.trans (map_zero e).symm)))
      obtain ⟨u, rfl⟩ := Ring.isUnit_quotient_jacobson_iff.mp
        ((isUnit_map_iff (e : (R ⧸ Ring.jacobson R) →+* ZMod 2) (π x)).mp (IsUnit.mk0 _ hex0))
      exact isFineElement_iff.mpr ⟨u, 0, IsNilpotent.zero, add_zero _⟩
    · let v : (ZMod 2)ˣ := Units.map (e.toRingHom.comp π).toMonoidHom u
      have hv1 : e (π ((u : R) - 1)) = 0 := by
        rw [map_sub, map_sub, map_one, map_one]; exact sub_eq_zero.mpr (units_zmod_two_val v)
      exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (hv1.trans (map_zero e).symm))
/-- Sharp characterization of generalized fine UU rings: $R$ is both generalized fine and UU if and
only if $R / \mathrm{J}(R) \cong \mathbb{F}_2$ and $\mathrm{J}(R)$ is nil. -/
theorem isGeneralizedFineRing_and_isUURing_iff {R : Type*} [Ring R] :
    (IsGeneralizedFineRing R ∧ IsUURing R) ↔
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
  refine ⟨fun ⟨hGF, hUU⟩ ↦ ?_, fun ⟨he, hJ⟩ ↦ ?_⟩
  · have : IsGeneralizedFineRing R := hGF; have : IsUURing R := hUU
    have : IsFineRing (R ⧸ Ring.jacobson R) := isFineRing_quotient_jacobson_of_isGeneralizedFineRing
    have : IsUURing (R ⧸ Ring.jacobson R) := isUURing_iff.mpr fun v ↦ by
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (v : R ⧸ Ring.jacobson R)
      obtain ⟨u, rfl⟩ : IsUnit x := Ring.isUnit_quotient_jacobson_iff.mp (hx ▸ v.isUnit)
      simpa [hx] using (isUURing_iff.mp hUU u).map (Ideal.Quotient.mk (Ring.jacobson R))
    exact ⟨nonempty_ringEquiv_zmod_two_of_isFineRing_of_isUURing,
      fun _ hx ↦ isNilpotent_mem_jacobson_of_isUURing hx⟩
  · obtain ⟨hGF, hJU⟩ := isGeneralizedFineRing_and_isJURing_iff_nonempty_ringEquiv_zmod_two.mpr he
    exact ⟨hGF, isUURing_iff.mpr fun u ↦ hJ _ (isJURing_iff.mp hJU u)⟩
/-- $\mathbb{F}_2\llbracket X \rrbracket$ (`PowerSeries (ZMod 2)`) is both generalized fine and JU,
yet not UU, separating `IsJURing` from `IsUURing` when $\mathrm{J}(R)$ is not nil. -/
theorem isGeneralizedFineRing_and_isJURing_and_not_isUURing_powerSeries_zmod_two :
    IsGeneralizedFineRing (PowerSeries (ZMod 2)) ∧
      IsJURing (PowerSeries (ZMod 2)) ∧ ¬ IsUURing (PowerSeries (ZMod 2)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hGF, hJU⟩ := isGeneralizedFineRing_and_isJURing_iff_nonempty_ringEquiv_zmod_two.mpr
    ⟨quotientJacobsonPowerSeriesRingEquiv (ZMod 2)⟩
  refine ⟨hGF, hJU, fun hUU ↦ ?_⟩
  have : IsUURing (PowerSeries (ZMod 2)) := hUU
  have hX_J : (PowerSeries.X : PowerSeries (ZMod 2)) ∈ Ring.jacobson (PowerSeries (ZMod 2)) := by
    rw [jacobson_powerSeries_eq_ker_constantCoeff, RingHom.mem_ker]
    exact PowerSeries.constantCoeff_X
  exact PowerSeries.X_ne_zero (isNilpotent_mem_jacobson_of_isUURing hX_J).eq_zero

/-- If $R$ is both generalized $t$-fine and UU, then $R / \mathrm{J}(R) \cong \mathbb{F}_2$
(`ZMod 2`). -/
theorem nonempty_quotient_jacobson_ringEquiv_zmod_two_of_isGeneralizedTFineRing_of_isUURing
    {R : Type*} [Ring R] [IsGeneralizedTFineRing R] [IsUURing R] :
    Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) :=
  (isGeneralizedFineRing_and_isUURing_iff.mp ⟨inferInstance, inferInstance⟩).1
/-- If $\mathrm{J}(R)$ is nil and $R / \mathrm{J}(R) \cong \mathbb{F}_2$ (`ZMod 2`), then $R$ is
both generalized $t$-fine and UU. -/
theorem isGeneralizedTFineRing_and_isUURing_of_quotient_jacobson_ringEquiv_zmod_two {R : Type*}
    [Ring R] (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    (he : Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)) :
    IsGeneralizedTFineRing R ∧ IsUURing R := by
  obtain ⟨e⟩ := he
  have : IsTFineRing (R ⧸ Ring.jacobson R) :=
    (RingEquiv.isTFineRing_iff e.symm).mp isTFineRing_zmod_two
  exact ⟨isGeneralizedTFineRing_of_isTFineRing_quotient_jacobson hJ,
    (isGeneralizedFineRing_and_isUURing_iff.mpr ⟨⟨e⟩, hJ⟩).2⟩
/-- If $R$ is both generalized $t$-fine and WJU, then either
$R / \mathrm{J}(R) \cong \mathbb{F}_2$ (`ZMod 2`) or $R / \mathrm{J}(R) \cong \mathbb{F}_3$
(`ZMod 3`). -/
theorem
    nonempty_quotient_jacobson_ringEquiv_zmod_two_or_three_of_isGeneralizedTFineRing_of_isWJURing
    {R : Type*} [Ring R] [IsGeneralizedTFineRing R] [IsWJURing R] :
    Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) ∨
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3) := by
  let S := R ⧸ Ring.jacobson R; let π : R →+* S := Ideal.Quotient.mk (Ring.jacobson R)
  have : IsTFineRing S := isTFineRing_quotient_jacobson_of_isGeneralizedTFineRing
  have : IsFineRing S := inferInstance; have : Nontrivial S := IsFineRing.nontrivial S
  have hunitS : ∀ v : Sˣ, (v : S) = 1 ∨ (v : S) = -1 := fun v ↦ by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (v : S)
    obtain ⟨u, rfl⟩ : IsUnit x := Ring.isUnit_quotient_jacobson_iff.mp (hx ▸ v.isUnit)
    rcases isWJURing_iff.mp inferInstance u with hm | hp
    · refine Or.inl (sub_eq_zero.mp ?_)
      rw [← hx, ← map_one π, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hm
    · refine Or.inr (eq_neg_of_add_eq_zero_left ?_)
      rw [← hx, ← map_one π, ← map_add, Ideal.Quotient.eq_zero_iff_mem]; exact hp
  by_cases h2 : (2 : S) = 0
  · have hm1 : (-1 : S) = 1 := eq_of_sub_eq_zero <| by
      rw [neg_sub_left, one_add_one_eq_two, h2, neg_zero]
    have : IsUURing S := isUURing_iff.mpr fun v ↦ by
      rw [(hunitS v).elim id fun h ↦ h.trans hm1, sub_self]; exact IsNilpotent.zero
    exact Or.inl nonempty_ringEquiv_zmod_two_of_isFineRing_of_isUURing
  · obtain ⟨u2, hu2⟩ : IsUnit (2 : S) :=
      (central_eq_zero_or_isUnit_of_isSimpleRing (fun x ↦ Nat.cast_commute 2 x)).resolve_left h2
    have h2_eq_m1 : (2 : S) = -1 := (hunitS u2).elim
      (fun h1 ↦ False.elim <| one_ne_zero <| add_left_cancel <|
        (one_add_one_eq_two (R := S)).trans (hu2 ▸ h1) |>.trans (add_zero (1 : S)).symm)
      fun hm1 ↦ hu2 ▸ hm1
    have h3 : ((3 : ℕ) : S) = 0 := by
      rw [show ((3 : ℕ) : S) = (2 : S) + 1 by norm_num, h2_eq_m1, neg_add_cancel]
    have hnil_zero : ∀ q : S, IsNilpotent q → q = 0 := fun q hq ↦ by
      obtain ⟨vq, hvq⟩ := hq.isUnit_one_add
      rcases hunitS vq with h1 | hm1
      · rw [hvq] at h1; exact add_left_cancel (h1.trans (add_zero (1 : S)).symm)
      · rw [hvq, ← h2_eq_m1, ← one_add_one_eq_two] at hm1
        obtain ⟨n, hqn⟩ := (add_left_cancel hm1 : q = 1) ▸ hq
        exact False.elim (one_ne_zero ((one_pow n : (1 : S) ^ n = 1) ▸ hqn))
    have : CharP S 3 := ⟨fun n ↦ by
      have hcast : (n : S) = ((n % 3 : ℕ) : S) := by
        conv_lhs => rw [← Nat.div_add_mod n 3]
        rw [Nat.cast_add, Nat.cast_mul, h3, zero_mul, zero_add]
      rw [hcast, Nat.dvd_iff_mod_eq_zero]
      have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
      rcases hmod : n % 3 with _ | _ | _ | k
      · simp
      · simp
      · simpa using h2
      · omega⟩
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let φ : ZMod 3 →+* S := ZMod.castHom dvd_rfl S
    refine Or.inr ⟨(RingEquiv.ofBijective φ ⟨φ.injective, fun x ↦ ?_⟩).symm⟩
    by_cases hx0 : x = 0
    · exact ⟨0, hx0 ▸ map_zero φ⟩
    · obtain ⟨v, q, hq, rfl⟩ :=
        isFineElement_iff.mp (((isFineRing_iff (R := S)).mp inferInstance).2 x hx0)
      rw [hnil_zero q hq, add_zero]
      exact (hunitS v).elim (fun hv1 ↦ ⟨1, by rw [map_one, hv1]⟩)
        fun hvm1 ↦ ⟨2, by rw [map_ofNat, h2_eq_m1, hvm1]⟩
/-- If $\mathrm{J}(R)$ is nil and either $R / \mathrm{J}(R) \cong \mathbb{F}_2$ (`ZMod 2`) or
$R / \mathrm{J}(R) \cong \mathbb{F}_3$ (`ZMod 3`), then $R$ is both generalized $t$-fine and
WJU. -/
theorem isGeneralizedTFineRing_and_isWJURing_of_quotient_jacobson_ringEquiv_zmod_two_or_three
    {R : Type*} [Ring R] (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    (he : Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) ∨
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3)) :
    IsGeneralizedTFineRing R ∧ IsWJURing R := by
  rcases he with he2 | he3
  · obtain ⟨hGTF, _⟩ :=
      isGeneralizedTFineRing_and_isUURing_of_quotient_jacobson_ringEquiv_zmod_two hJ he2
    obtain ⟨_, hJU⟩ := isGeneralizedFineRing_and_isJURing_iff_nonempty_ringEquiv_zmod_two.mpr he2
    have : IsJURing R := hJU; exact ⟨hGTF, inferInstance⟩
  · obtain ⟨e⟩ := he3
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hTF3 : IsTFineRing (ZMod 3) := isLocallyFiniteField_iff_isTFineRing.mp inferInstance
    have : IsTFineRing (R ⧸ Ring.jacobson R) := (RingEquiv.isTFineRing_iff e.symm).mp hTF3
    refine ⟨isGeneralizedTFineRing_of_isTFineRing_quotient_jacobson hJ,
      isWJURing_iff.mpr fun u ↦ ?_⟩
    let π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
    let v : (ZMod 3)ˣ := Units.map (e.toRingHom.comp π).toMonoidHom u
    rcases units_zmod_three_val v with hv1 | hvm1
    · have h0 : e (π ((u : R) - 1)) = 0 := by
        rw [map_sub, map_sub, map_one, map_one]; exact sub_eq_zero.mpr hv1
      exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h0.trans (map_zero e).symm)))
    · have h0 : e (π ((u : R) + 1)) = 0 := by
        rw [map_add, map_add, map_one, map_one]; exact add_eq_zero_iff_eq_neg.mpr hvm1
      exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h0.trans (map_zero e).symm)))

end UnitRestrictedTheorems

end Papers.arxiv_2609_19882
