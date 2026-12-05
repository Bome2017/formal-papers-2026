module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pubali Sengupta, Amartya Goswami, Pronay
   Biswas, Sujit Kumar Sardar, "On the Subtractive Ideal Structure of Commutative Semirings",
   arXiv:2601.02120 (v2), https://arxiv.org/abs/2601.02120. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Subtractive
public import PaperLib.Algebra.Semiring.BourneQuotient
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Preliminaries on Subtractive Ideals, `k`-Closure, `k`-Radical, and `k`-Congruences

This module formalizes Section 2 (`Preliminaries`) of Sengupta, Goswami, Biswas,
and Sardar, *On the Subtractive Ideal Structure of Commutative Semirings* (`arXiv:2601.02120`
(v2)), building on the canonical `Ideal.IsSubtractive`, `Ideal.subtractiveClosure`, and
`Ideal.bourneCon` / `Ideal.BourneQuotient` carriers from
`PaperLib.Algebra.Semiring.BourneQuotient`, and `Submodule.IsStrong` from
`PaperLib.Algebra.Semimodule.Subtractive`.

## Main declarations

* `Papers.arxiv_2601_02120.not_isStrong_span_two_nat`: witness showing `2ℕ` is subtractive but
  not `Submodule.IsStrong` (`PaperLib.Algebra.Semimodule.Subtractive`).
* `Papers.arxiv_2601_02120.exists_subtractiveClosure_inf_ne`,
  `Papers.arxiv_2601_02120.exists_subtractiveClosure_inf_ne_remark26`: strict inclusion
  witnesses `C_k(I ⊓ J) < C_k(I) ⊓ C_k(J)` for Remark 2.6.
* `Papers.arxiv_2601_02120.kContract`, `Papers.arxiv_2601_02120.kExtend`,
  `Papers.arxiv_2601_02120.IsKContracted`, `Papers.arxiv_2601_02120.IsKExtended`:
  `k`-contraction `J^c = φ⁻¹(J)` and `k`-extension `I^e = C_k(⟨φ(I)⟩)` along a semiring
  homomorphism.
* `Papers.arxiv_2601_02120.IsKStronglyIrreducible`, `Papers.arxiv_2601_02120.IsKIrreducible`,
  `Papers.arxiv_2601_02120.IsKPrime`, `Papers.arxiv_2601_02120.IsKSemiprime`,
  `Papers.arxiv_2601_02120.IsKPrimary`, `Papers.arxiv_2601_02120.IsKMaximal`: distinguished
  subclasses of subtractive ideals, together with the exchange equivalences connecting them to
  `Ideal.IsPrime`, `Ideal.IsRadical`, and `Ideal.IsPrimary`, and Zorn existence lemmas.
* `Papers.arxiv_2601_02120.SpecK`, `Papers.arxiv_2601_02120.kRadical`: the `k`-prime spectrum
  `Spec_k(S)` and `k`-radical `R_k(I)`, with multiplicative/infimum identities and equality with
  `I.subtractiveClosure.radical`.
* `Papers.arxiv_2601_02120.IsKCongruence`, `Papers.arxiv_2601_02120.IsKIrreducibleCongruence`,
  `Papers.arxiv_2601_02120.subtractiveIdealOrderIsoKCongruence`: `k`-congruences and Han's
  order isomorphism with subtractive ideals.
* `Papers.arxiv_2601_02120.isSubtractive_iff_le_mem`: order-theoretic characterization of
  subtractive ideals in additively idempotent commutative semirings.

## Source correspondence

* `paper.tex:105-119` (Definition 2.1): `span_singleton_isPrime_iff_prime` (connecting nonzero
  prime principal ideals to Mathlib's `Prime`, alongside `Irreducible`, `IsCancelMulZero`, and
  `UniqueFactorizationMonoid`).
* `paper.tex:123-136` (Definitions 2.2 & 2.4, and
  Remark 2.3 `paper.tex:127-131`): `Ideal.IsSubtractive`, `Submodule.IsStrong`,
  `Submodule.IsStrong.isSubtractive`, `not_isStrong_span_two_nat`, `Ideal.subtractiveClosure`.
* `paper.tex:141-157` (Lemma 2.5):
  `subtractiveClosure_isLeast`, `subtractiveClosure_idem_eq`, `subtractiveClosure_iInf_le`,
  `subtractiveClosure_iInf_eq_of_isSubtractive` (`v2` states `C_k(⋂_λ I_λ) ⊆ ⋂_λ C_k(I_λ)` with
  equality when each `I_λ` is a `k`-ideal).
* `paper.tex:159-202` (Remark 2.6): `exists_subtractiveClosure_inf_ne` and
  `exists_subtractiveClosure_inf_ne_remark26` (illustrating strict inclusion
  `C_k(I ⊓ J) < C_k(I) ⊓ C_k(J)` on 4-element commutative semirings; the latter formalizes the
  exact semiring `{0 < a < b < 1}` from `paper.tex:165-196`).
* `paper.tex:205-215` (Definition 2.7 & Remark 2.8): `kContract`, `kExtend`, `IsKContracted`,
  `IsKExtended`.
* `paper.tex:219-238` (Definition 2.9 & Remark 2.10): `IsKStronglyIrreducible`, `IsKIrreducible`,
  `IsKPrime`, `IsKSemiprime`, `IsKPrimary`, and `ℕ` separation witnesses
  `isKStronglyIrreducible_span_four_nat`, `isKPrimary_and_not_isKPrime_span_four_nat`,
  `isKSemiprime_and_not_isKStronglyIrreducible_span_six_nat`.
* `paper.tex:240-253` (Definition 2.11 & Lemma 2.12): `SpecK`, `kRadical`,
  `instIsSubtractiveKRadical`, `le_kRadical`, `kRadical_mul_eq_kRadical_inf`, `kRadical_inf`.
* `paper.tex:284-293` (Definition 2.13 `\label{Def: k-congruence}`, Han's theorem `paper.tex:289`,
  and Definition 2.14): `IsKCongruence`, `subtractiveIdealOrderIsoKCongruence`,
  `IsKIrreducibleCongruence`.
* `paper.tex:298-300` (Proposition 2.15): `isSubtractive_iff_le_mem`.
* `paper.tex:350, 367, 372-378` (Section 3 prerequisites): `IsKMaximal`, `exists_le_isKMaximal`,
  and `isKPrime_of_maximal_disjoint`.
-/

public section

namespace Papers.arxiv_2601_02120

/-! ### Section 2.1: Elements, Strong Ideals, and `k`-Closure Properties -/

section ElementsAndStrongIdeals

variable {S : Type*} [CommSemiring S]

/-- Definition 2.1(2) (`paper.tex:109`): for a nonzero element `p` of a commutative semiring `S`,
the principal ideal `Ideal.span {p}` is prime iff `p` is a prime element (`Prime p`). -/
theorem span_singleton_isPrime_iff_prime {p : S} (hp : p ≠ 0) :
    (Ideal.span ({p} : Set S)).IsPrime ↔ Prime p := by
  rw [Ideal.isPrime_iff, Prime]
  refine ⟨fun ⟨hne, hmul⟩ ↦ ⟨hp, fun hu ↦ hne ?_, fun a b hab ↦ ?_⟩,
    fun ⟨_, hnu, hmul⟩ ↦ ⟨fun htop ↦ hnu ?_, fun {a b} hab ↦ ?_⟩⟩
  · exact Ideal.span_singleton_eq_top.mpr hu
  · simp only [Ideal.mem_span_singleton] at hmul
    exact hmul hab
  · exact Ideal.span_singleton_eq_top.mp htop
  · simp only [Ideal.mem_span_singleton] at hab ⊢
    exact hmul a b hab

/-- In `ℕ`, the subtractive ideal `2ℕ` is not strong (`Submodule.IsStrong`,
`PaperLib.Algebra.Semimodule.Subtractive`) since `1 + 1 ∈ 2ℕ` while `1 ∉ 2ℕ`
(`paper.tex:131`). -/
theorem not_isStrong_span_two_nat :
    ¬ (Ideal.span ({2} : Set ℕ)).IsStrong :=
  Submodule.not_isStrong_span_two_nat

/-- Lemma 2.5(1) (`paper.tex:145`):
`I.subtractiveClosure` is the least subtractive ideal containing `I`. -/
theorem subtractiveClosure_isLeast (I : Ideal S) :
    IsLeast {K : Ideal S | K.IsSubtractive ∧ I ≤ K} I.subtractiveClosure :=
  ⟨⟨inferInstance, Ideal.le_subtractiveClosure⟩,
    fun _ ⟨hK, hIK⟩ ↦ Ideal.subtractiveClosure_minimal hIK hK⟩

/-- Lemma 2.5(2) (`paper.tex:147`): idempotence `C_k(C_k(I)) = C_k(I)` of `k`-closure. -/
theorem subtractiveClosure_idem_eq (I : Ideal S) :
    I.subtractiveClosure.subtractiveClosure = I.subtractiveClosure :=
  Ideal.subtractiveClosure_idem

/-- Lemma 2.5(3) (`paper.tex:149-154`): `C_k(⨅ i, I i) ≤ ⨅ i, C_k(I i)`. -/
theorem subtractiveClosure_iInf_le {ι : Sort*} (I : ι → Ideal S) :
    (⨅ i, I i).subtractiveClosure ≤ ⨅ i, (I i).subtractiveClosure :=
  le_iInf fun i ↦ Ideal.subtractiveClosure_mono (iInf_le I i)

/-- Lemma 2.5(3) (`paper.tex:155`): when every `I i` is subtractive,
`C_k(⨅ i, I i) = ⨅ i, C_k(I i)`. -/
theorem subtractiveClosure_iInf_eq_of_isSubtractive {ι : Sort*} (I : ι → Ideal S)
    [∀ i, (I i).IsSubtractive] :
    (⨅ i, I i).subtractiveClosure = ⨅ i, (I i).subtractiveClosure := by
  rw [Ideal.subtractiveClosure_eq_self]
  exact iInf_congr fun i ↦ (Ideal.subtractiveClosure_eq_self (I := I i)).symm

end ElementsAndStrongIdeals

/-! ### Strict Inclusion Witnesses for Remark 2.6 (`paper.tex:159-196`) -/

section Remark26StrictInclusion

/-- Carrier for the 4-element commutative additively idempotent semiring `{0, 1, 2, 3}` ordered by
`0 < 3 < 2 < 1` under `+` and satisfying `2 * 2 = 2 * 3 = 3 * 3 = 0`. -/
private structure Cex4 where
  val : Fin 4
  deriving DecidableEq

private def cex4Add (a b : Cex4) : Cex4 :=
  ⟨if a.val = 0 then b.val
   else if b.val = 0 then a.val
   else if a.val = 1 ∨ b.val = 1 then 1
   else if a.val = 2 ∨ b.val = 2 then 2
   else 3⟩

private def cex4Mul (a b : Cex4) : Cex4 :=
  ⟨if a.val = 0 ∨ b.val = 0 then 0
   else if a.val = 1 then b.val
   else if b.val = 1 then a.val
   else 0⟩

private instance instZeroCex4 : Zero Cex4 := ⟨⟨0⟩⟩
private instance instOneCex4 : One Cex4 := ⟨⟨1⟩⟩
private instance instAddCex4 : Add Cex4 := ⟨cex4Add⟩
private instance instMulCex4 : Mul Cex4 := ⟨cex4Mul⟩

private instance instCommSemiringCex4 : CommSemiring Cex4 where
  add := (· + ·)
  add_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
  zero := 0
  zero_add := by rintro ⟨a⟩; revert a; decide
  add_zero := by rintro ⟨a⟩; revert a; decide
  nsmul := nsmulRec
  add_comm := by rintro ⟨a⟩ ⟨b⟩; revert a b; decide
  mul := (· * ·)
  left_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
  right_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
  zero_mul := by rintro ⟨a⟩; revert a; decide
  mul_zero := by rintro ⟨a⟩; revert a; decide
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
  one := 1
  one_mul := by rintro ⟨a⟩; revert a; decide
  mul_one := by rintro ⟨a⟩; revert a; decide
  npow := npowRec
  mul_comm := by rintro ⟨a⟩ ⟨b⟩; revert a b; decide

private def cex4I₁ : Ideal Cex4 where
  carrier := {x | x = ⟨0⟩ ∨ x = ⟨3⟩}
  add_mem' := by
    rintro ⟨a⟩ ⟨b⟩ ha hb
    change (⟨a⟩ : Cex4) + ⟨b⟩ = ⟨0⟩ ∨ (⟨a⟩ : Cex4) + ⟨b⟩ = ⟨3⟩
    change (⟨a⟩ : Cex4) = ⟨0⟩ ∨ (⟨a⟩ : Cex4) = ⟨3⟩ at ha
    change (⟨b⟩ : Cex4) = ⟨0⟩ ∨ (⟨b⟩ : Cex4) = ⟨3⟩ at hb
    revert a b ha hb; decide
  zero_mem' := Or.inl rfl
  smul_mem' := by
    rintro ⟨c⟩ ⟨x⟩ hx
    change (⟨c⟩ : Cex4) * ⟨x⟩ = ⟨0⟩ ∨ (⟨c⟩ : Cex4) * ⟨x⟩ = ⟨3⟩
    change (⟨x⟩ : Cex4) = ⟨0⟩ ∨ (⟨x⟩ : Cex4) = ⟨3⟩ at hx
    revert c x hx; decide

private def cex4I₂ : Ideal Cex4 where
  carrier := {x | x = ⟨0⟩ ∨ x = ⟨2⟩}
  add_mem' := by
    rintro ⟨a⟩ ⟨b⟩ ha hb
    change (⟨a⟩ : Cex4) + ⟨b⟩ = ⟨0⟩ ∨ (⟨a⟩ : Cex4) + ⟨b⟩ = ⟨2⟩
    change (⟨a⟩ : Cex4) = ⟨0⟩ ∨ (⟨a⟩ : Cex4) = ⟨2⟩ at ha
    change (⟨b⟩ : Cex4) = ⟨0⟩ ∨ (⟨b⟩ : Cex4) = ⟨2⟩ at hb
    revert a b ha hb; decide
  zero_mem' := Or.inl rfl
  smul_mem' := by
    rintro ⟨c⟩ ⟨x⟩ hx
    change (⟨c⟩ : Cex4) * ⟨x⟩ = ⟨0⟩ ∨ (⟨c⟩ : Cex4) * ⟨x⟩ = ⟨2⟩
    change (⟨x⟩ : Cex4) = ⟨0⟩ ∨ (⟨x⟩ : Cex4) = ⟨2⟩ at hx
    revert c x hx; decide

/-- Witness to the strict inclusion in Remark 2.6 (`\label{C_k fails}`, `paper.tex:159-196`):
there exist a finite commutative semiring `S` and ideals `I₁, I₂ : Ideal S` such that
`(I₁ ⊓ I₂).subtractiveClosure ≠ I₁.subtractiveClosure ⊓ I₂.subtractiveClosure`. -/
theorem exists_subtractiveClosure_inf_ne :
    ∃ (S : Type) (_ : CommSemiring S) (I₁ I₂ : Ideal S),
      (I₁ ⊓ I₂).subtractiveClosure ≠ I₁.subtractiveClosure ⊓ I₂.subtractiveClosure := by
  refine ⟨Cex4, instCommSemiringCex4, cex4I₁, cex4I₂, fun hEq ↦ ?_⟩
  have h3_right : (⟨3⟩ : Cex4) ∈ cex4I₁.subtractiveClosure ⊓ cex4I₂.subtractiveClosure := by
    rw [Submodule.mem_inf]
    refine ⟨Ideal.le_subtractiveClosure (Or.inr rfl), ?_⟩
    rw [Ideal.mem_subtractiveClosure_iff]
    exact ⟨⟨2⟩, Or.inr rfl, Or.inr (by decide)⟩
  rw [← hEq, Ideal.mem_subtractiveClosure_iff] at h3_right
  obtain ⟨⟨y⟩, hy, h3y⟩ := h3_right
  rw [Submodule.mem_inf] at hy h3y
  have hy1 : (⟨y⟩ : Cex4) = ⟨0⟩ ∨ (⟨y⟩ : Cex4) = ⟨3⟩ := hy.1
  have hy2 : (⟨y⟩ : Cex4) = ⟨0⟩ ∨ (⟨y⟩ : Cex4) = ⟨2⟩ := hy.2
  have hsum2 : (⟨3⟩ : Cex4) + ⟨y⟩ = ⟨0⟩ ∨ (⟨3⟩ : Cex4) + ⟨y⟩ = ⟨2⟩ := h3y.2
  clear hEq hy h3y
  revert y hy1 hy2 hsum2
  decide

/-- Carrier for the 4-element commutative additively idempotent semiring `{0, a, b, 1}` ordered
by `0 < a < b < 1` (`0 < 1 < 2 < 3` in `Fin 4`) from Remark 2.6 (`paper.tex:165-196`). -/
private structure Remark26S where
  val : Fin 4
  deriving DecidableEq

private def remark26Add (x y : Remark26S) : Remark26S :=
  ⟨if x.val ≤ y.val then y.val else x.val⟩

private def remark26Mul (x y : Remark26S) : Remark26S :=
  ⟨if x.val = 0 ∨ y.val = 0 then 0
   else if x.val = 3 then y.val
   else if y.val = 3 then x.val
   else if x.val = 2 ∧ y.val = 2 then 2
   else 0⟩

private instance instZeroRemark26S : Zero Remark26S := ⟨⟨0⟩⟩
private instance instOneRemark26S : One Remark26S := ⟨⟨3⟩⟩
private instance instAddRemark26S : Add Remark26S := ⟨remark26Add⟩
private instance instMulRemark26S : Mul Remark26S := ⟨remark26Mul⟩

private instance instCommSemiringRemark26S : CommSemiring Remark26S where
  add := (· + ·)
  add_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; revert x y z; decide
  zero := 0
  zero_add := by rintro ⟨x⟩; revert x; decide
  add_zero := by rintro ⟨x⟩; revert x; decide
  nsmul := nsmulRec
  add_comm := by rintro ⟨x⟩ ⟨y⟩; revert x y; decide
  mul := (· * ·)
  left_distrib := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; revert x y z; decide
  right_distrib := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; revert x y z; decide
  zero_mul := by rintro ⟨x⟩; revert x; decide
  mul_zero := by rintro ⟨x⟩; revert x; decide
  mul_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; revert x y z; decide
  one := 1
  one_mul := by rintro ⟨x⟩; revert x; decide
  mul_one := by rintro ⟨x⟩; revert x; decide
  npow := npowRec
  mul_comm := by rintro ⟨x⟩ ⟨y⟩; revert x y; decide

private def remark26a : Remark26S := ⟨1⟩
private def remark26b : Remark26S := ⟨2⟩
private def remark26I : Ideal Remark26S := Ideal.span ({remark26b} : Set Remark26S)
private def remark26J : Ideal Remark26S := Ideal.span ({remark26a} : Set Remark26S)

private theorem remark26_mem_I_iff (x : Remark26S) :
    x ∈ remark26I ↔ x = ⟨0⟩ ∨ x = ⟨2⟩ := by
  rcases x with ⟨x⟩
  rw [remark26I, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨c⟩, hc⟩
    change (⟨x⟩ : Remark26S) = remark26b * ⟨c⟩ at hc
    revert x c hc
    decide
  · rintro (hx | hx)
    · rw [hx]; exact ⟨0, by decide⟩
    · rw [hx]; exact ⟨1, by decide⟩

private theorem remark26_mem_J_iff (x : Remark26S) :
    x ∈ remark26J ↔ x = ⟨0⟩ ∨ x = ⟨1⟩ := by
  rcases x with ⟨x⟩
  rw [remark26J, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨c⟩, hc⟩
    change (⟨x⟩ : Remark26S) = remark26a * ⟨c⟩ at hc
    revert x c hc
    decide
  · rintro (hx | hx)
    · rw [hx]; exact ⟨0, by decide⟩
    · rw [hx]; exact ⟨1, by decide⟩

/-- Exact 4-element semiring witness `{0 < a < b < 1}` from Remark 2.6 (`\label{C_k fails}`,
`paper.tex:165-196`): for principal ideals `I = Ideal.span {b}` (`{0, b}`) and
`J = Ideal.span {a}` (`{0, a}`), `I` is not subtractive, `J` is subtractive,
`(I ⊓ J).subtractiveClosure = ⊥`, `I.subtractiveClosure ⊓ J.subtractiveClosure = J`, and
`(I ⊓ J).subtractiveClosure < I.subtractiveClosure ⊓ J.subtractiveClosure`. -/
theorem exists_subtractiveClosure_inf_ne_remark26 :
    ∃ (S : Type) (_ : CommSemiring S) (a b : S),
      let I : Ideal S := Ideal.span ({b} : Set S)
      let J : Ideal S := Ideal.span ({a} : Set S)
      ¬ I.IsSubtractive ∧ J.IsSubtractive ∧
        (I ⊓ J).subtractiveClosure = ⊥ ∧
        I.subtractiveClosure ⊓ J.subtractiveClosure = J ∧
        (I ⊓ J).subtractiveClosure < I.subtractiveClosure ⊓ J.subtractiveClosure := by
  have hI_not : ¬ remark26I.IsSubtractive := by
    intro hI
    have hab : remark26a + remark26b ∈ remark26I :=
      (remark26_mem_I_iff (remark26a + remark26b)).mpr (Or.inr (by decide))
    have hb : remark26b ∈ remark26I := by
      rw [remark26I]
      exact Ideal.subset_span rfl
    have ha : remark26a ∈ remark26I := hI.mem_of_add_mem hab hb
    rw [remark26_mem_I_iff] at ha
    revert ha; decide
  have hJ_sub : remark26J.IsSubtractive := by
    refine ⟨fun {x y} hxy hy ↦ ?_⟩
    rw [remark26_mem_J_iff] at hxy hy ⊢
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    revert x y hxy hy; decide
  have hIJ_bot : remark26I ⊓ remark26J = ⊥ := by
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    rw [Submodule.mem_inf, remark26_mem_I_iff, remark26_mem_J_iff] at hx
    rw [Submodule.mem_bot]
    rcases x with ⟨x⟩
    rcases hx with ⟨hxI, hxJ⟩
    revert x hxI hxJ; decide
  have hIJ_cl : (remark26I ⊓ remark26J).subtractiveClosure = ⊥ := by
    rw [hIJ_bot, Ideal.subtractiveClosure_eq_self]
  have hJ_cl : remark26J.subtractiveClosure = remark26J :=
    Ideal.subtractiveClosure_eq_self_iff.mpr hJ_sub
  have ha_clI : remark26a ∈ remark26I.subtractiveClosure := by
    rw [Ideal.mem_subtractiveClosure_iff]
    refine ⟨remark26b, by rw [remark26I]; exact Ideal.subset_span rfl, ?_⟩
    exact (remark26_mem_I_iff (remark26a + remark26b)).mpr (Or.inr (by decide))
  have hJ_le_clI : remark26J ≤ remark26I.subtractiveClosure := by
    rw [remark26J, Ideal.span_singleton_le_iff_mem]
    exact ha_clI
  have h_inf_cl : remark26I.subtractiveClosure ⊓ remark26J.subtractiveClosure = remark26J := by
    rw [hJ_cl]
    exact le_antisymm inf_le_right (le_inf hJ_le_clI le_rfl)
  have hJ_ne_bot : remark26J ≠ ⊥ := by
    intro hbot
    have haJ : remark26a ∈ (⊥ : Ideal Remark26S) := by
      rw [← hbot, remark26J]
      exact Ideal.subset_span rfl
    rw [Submodule.mem_bot] at haJ
    revert haJ; decide
  have h_lt :
      (remark26I ⊓ remark26J).subtractiveClosure <
        remark26I.subtractiveClosure ⊓ remark26J.subtractiveClosure := by
    rw [hIJ_cl, h_inf_cl]
    exact lt_of_le_of_ne bot_le hJ_ne_bot.symm
  refine ⟨Remark26S, instCommSemiringRemark26S, remark26a, remark26b, ?_⟩
  dsimp only
  exact ⟨hI_not, hJ_sub, hIJ_cl, h_inf_cl, h_lt⟩

end Remark26StrictInclusion

/-! ### Section 2.2: `k`-Contraction and `k`-Extension -/

section ContractionExtension

variable {S S' : Type*} [CommSemiring S] [CommSemiring S']

/-- Definition 2.7(1) (`paper.tex:208`): the `k`-contraction `J^c = φ⁻¹(J)` of an ideal `J` along
a semiring homomorphism `φ : S →+* S'`. -/
def kContract (φ : S →+* S') (J : Ideal S') : Ideal S :=
  J.comap φ

theorem kContract_def (φ : S →+* S') (J : Ideal S') :
    kContract φ J = J.comap φ :=
  (rfl)

@[simp, grind =]
theorem mem_kContract_iff {φ : S →+* S'} {J : Ideal S'} {x : S} :
    x ∈ kContract φ J ↔ φ x ∈ J :=
  Iff.rfl

/-- The `k`-contraction of a subtractive ideal is subtractive (`paper.tex:208`). -/
instance instIsSubtractiveKContract (φ : S →+* S') (J : Ideal S') [J.IsSubtractive] :
    (kContract φ J).IsSubtractive :=
  inferInstanceAs (J.comap φ).IsSubtractive

@[simp]
theorem kContract_top (φ : S →+* S') : kContract φ ⊤ = ⊤ :=
  Ideal.comap_top

@[simp]
theorem kContract_inf (φ : S →+* S') (J₁ J₂ : Ideal S') :
    kContract φ (J₁ ⊓ J₂) = kContract φ J₁ ⊓ kContract φ J₂ :=
  (rfl)

@[gcongr, mono]
theorem kContract_mono {φ : S →+* S'} {J₁ J₂ : Ideal S'} (h : J₁ ≤ J₂) :
    kContract φ J₁ ≤ kContract φ J₂ :=
  Ideal.comap_mono h

theorem kContract_ne_top_iff {φ : S →+* S'} {J : Ideal S'} :
    kContract φ J ≠ ⊤ ↔ J ≠ ⊤ := by
  simp [Ideal.eq_top_iff_one]

/-- Definition 2.7(2) (`paper.tex:209`): the `k`-extension `I^e = C_k(⟨φ(I)⟩)` of an ideal `I`
along a semiring homomorphism `φ : S →+* S'`. -/
def kExtend (φ : S →+* S') (I : Ideal S) : Ideal S' :=
  (I.map φ).subtractiveClosure

theorem kExtend_def (φ : S →+* S') (I : Ideal S) :
    kExtend φ I = (I.map φ).subtractiveClosure :=
  (rfl)

/-- The `k`-extension of any ideal is subtractive. -/
instance instIsSubtractiveKExtend (φ : S →+* S') (I : Ideal S) :
    (kExtend φ I).IsSubtractive :=
  inferInstanceAs (I.map φ).subtractiveClosure.IsSubtractive

@[gcongr, mono]
theorem kExtend_mono {φ : S →+* S'} {I₁ I₂ : Ideal S} (h : I₁ ≤ I₂) :
    kExtend φ I₁ ≤ kExtend φ I₂ :=
  Ideal.subtractiveClosure_mono (Ideal.map_mono h)

/-- Galois adjunction between `kExtend φ` and `kContract φ` on subtractive target ideals. -/
theorem kExtend_le_iff {φ : S →+* S'} {I : Ideal S} {J : Ideal S'} [J.IsSubtractive] :
    kExtend φ I ≤ J ↔ I ≤ kContract φ J := by
  rw [kExtend_def, Ideal.subtractiveClosure_le_iff, Ideal.map_le_iff_le_comap, kContract_def]

theorem le_kContract_kExtend (φ : S →+* S') (I : Ideal S) :
    I ≤ kContract φ (kExtend φ I) :=
  (kExtend_le_iff (J := kExtend φ I)).mp le_rfl

theorem kExtend_kContract_le (φ : S →+* S') (J : Ideal S') [J.IsSubtractive] :
    kExtend φ (kContract φ J) ≤ J :=
  kExtend_le_iff.mpr le_rfl

@[simp]
theorem kContract_kExtend_kContract (φ : S →+* S') (J : Ideal S') [J.IsSubtractive] :
    kContract φ (kExtend φ (kContract φ J)) = kContract φ J :=
  le_antisymm (kContract_mono (kExtend_kContract_le φ J)) (le_kContract_kExtend φ (kContract φ J))

@[simp]
theorem kExtend_kContract_kExtend (φ : S →+* S') (I : Ideal S) :
    kExtend φ (kContract φ (kExtend φ I)) = kExtend φ I :=
  le_antisymm (kExtend_kContract_le φ (kExtend φ I)) (kExtend_mono (le_kContract_kExtend φ I))

/-- Remark 2.8 (`paper.tex:214`): an ideal `A` of `S` is `k`-contracted along `φ` if `A = J^c`
for some subtractive ideal `J` of `S'`. -/
def IsKContracted (φ : S →+* S') (A : Ideal S) : Prop :=
  ∃ J : Ideal S', J.IsSubtractive ∧ kContract φ J = A

theorem isKContracted_def (φ : S →+* S') (A : Ideal S) :
    IsKContracted φ A = ∃ J : Ideal S', J.IsSubtractive ∧ kContract φ J = A :=
  (rfl)

@[simp, grind =]
theorem isKContracted_iff {φ : S →+* S'} {A : Ideal S} :
    IsKContracted φ A ↔ ∃ J : Ideal S', J.IsSubtractive ∧ kContract φ J = A :=
  Iff.rfl

/-- Remark 2.8 (`paper.tex:214-215`): an ideal `B` of `S'` is `k`-extended along `φ` if `B = I^e`
for some subtractive ideal `I` of `S`. -/
def IsKExtended (φ : S →+* S') (B : Ideal S') : Prop :=
  ∃ I : Ideal S, I.IsSubtractive ∧ kExtend φ I = B

theorem isKExtended_def (φ : S →+* S') (B : Ideal S') :
    IsKExtended φ B = ∃ I : Ideal S, I.IsSubtractive ∧ kExtend φ I = B :=
  (rfl)

@[simp, grind =]
theorem isKExtended_iff {φ : S →+* S'} {B : Ideal S'} :
    IsKExtended φ B ↔ ∃ I : Ideal S, I.IsSubtractive ∧ kExtend φ I = B :=
  Iff.rfl

end ContractionExtension

/-! ### Section 2.3: Subclasses of `k`-Ideals, Exchange Principle, and Zorn Existence -/

section SubclassesOfKIdeals

variable {S : Type*} [CommSemiring S]

/-- Definition 2.9(1) (`paper.tex:222`): a proper subtractive ideal `I` of `S` is `k`-strongly
irreducible if `A ⊓ B ≤ I` implies `A ≤ I` or `B ≤ I` for all subtractive ideals `A, B` of `S`. -/
def IsKStronglyIrreducible (I : Ideal S) : Prop :=
  I.IsSubtractive ∧ I ≠ ⊤ ∧
    ∀ ⦃A B : Ideal S⦄, A.IsSubtractive → B.IsSubtractive → A ⊓ B ≤ I → A ≤ I ∨ B ≤ I

theorem isKStronglyIrreducible_def (I : Ideal S) :
    IsKStronglyIrreducible I = (I.IsSubtractive ∧ I ≠ ⊤ ∧
      ∀ ⦃A B : Ideal S⦄, A.IsSubtractive → B.IsSubtractive → A ⊓ B ≤ I → A ≤ I ∨ B ≤ I) :=
  (rfl)

@[simp, grind =]
theorem isKStronglyIrreducible_iff {I : Ideal S} :
    IsKStronglyIrreducible I ↔ I.IsSubtractive ∧ I ≠ ⊤ ∧
      ∀ ⦃A B : Ideal S⦄, A.IsSubtractive → B.IsSubtractive → A ⊓ B ≤ I → A ≤ I ∨ B ≤ I :=
  Iff.rfl

/-- Definition 2.9(1) (`paper.tex:222-223`): a proper subtractive ideal `I` of `S` is
`k`-irreducible if `A ⊓ B = I` implies `A = I` or `B = I` for all subtractive ideals
`A, B` of `S`. -/
def IsKIrreducible (I : Ideal S) : Prop :=
  I.IsSubtractive ∧ I ≠ ⊤ ∧
    ∀ ⦃A B : Ideal S⦄, A.IsSubtractive → B.IsSubtractive → A ⊓ B = I → A = I ∨ B = I

theorem isKIrreducible_def (I : Ideal S) :
    IsKIrreducible I = (I.IsSubtractive ∧ I ≠ ⊤ ∧
      ∀ ⦃A B : Ideal S⦄, A.IsSubtractive → B.IsSubtractive → A ⊓ B = I → A = I ∨ B = I) :=
  (rfl)

@[simp, grind =]
theorem isKIrreducible_iff {I : Ideal S} :
    IsKIrreducible I ↔ I.IsSubtractive ∧ I ≠ ⊤ ∧
      ∀ ⦃A B : Ideal S⦄, A.IsSubtractive → B.IsSubtractive → A ⊓ B = I → A = I ∨ B = I :=
  Iff.rfl

/-- Remark 2.10(2) (`paper.tex:235`): every `k`-strongly irreducible ideal is `k`-irreducible. -/
theorem IsKStronglyIrreducible.isKIrreducible {I : Ideal S} (hI : IsKStronglyIrreducible I) :
    IsKIrreducible I := by
  refine ⟨hI.1, hI.2.1, fun A B hA hB hAB ↦ ?_⟩
  rcases hI.2.2 hA hB hAB.le with hAI | hBI
  · exact Or.inl (le_antisymm hAI (hAB ▸ inf_le_left))
  · exact Or.inr (le_antisymm hBI (hAB ▸ inf_le_right))

/-- Definition 2.9(2) (`paper.tex:224`): a proper subtractive ideal `I` of `S` is `k`-prime if
`A * B ≤ I` implies `A ≤ I` or `B ≤ I` for all subtractive ideals `A, B` of `S`. -/
def IsKPrime (I : Ideal S) : Prop :=
  I.IsSubtractive ∧ I ≠ ⊤ ∧
    ∀ ⦃A B : Ideal S⦄, A.IsSubtractive → B.IsSubtractive → A * B ≤ I → A ≤ I ∨ B ≤ I

theorem isKPrime_def (I : Ideal S) :
    IsKPrime I = (I.IsSubtractive ∧ I ≠ ⊤ ∧
      ∀ ⦃A B : Ideal S⦄, A.IsSubtractive → B.IsSubtractive → A * B ≤ I → A ≤ I ∨ B ≤ I) :=
  (rfl)

/-- Helper: multiplication of subtractive closures is contained in the subtractive closure of the
product (`C_k(I) * C_k(J) ≤ C_k(I * J)`). -/
theorem subtractiveClosure_mul_subtractiveClosure_le (I J : Ideal S) :
    I.subtractiveClosure * J.subtractiveClosure ≤ (I * J).subtractiveClosure := by
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨u, hu, hxu⟩ := Ideal.mem_subtractiveClosure_iff.mp hx
  obtain ⟨v, hv, hyv⟩ := Ideal.mem_subtractiveClosure_iff.mp hy
  have h1 : (x + u) * (y + v) ∈ I * J := Submodule.mul_mem_mul hxu hyv
  have hxv : x * v ∈ (I * J).subtractiveClosure := by
    rw [Ideal.mem_subtractiveClosure_iff]
    refine ⟨u * v, Submodule.mul_mem_mul hu hv, ?_⟩
    rw [← add_mul]
    exact Submodule.mul_mem_mul hxu hv
  have huy : u * y ∈ (I * J).subtractiveClosure := by
    rw [Ideal.mem_subtractiveClosure_iff]
    refine ⟨u * v, Submodule.mul_mem_mul hu hv, ?_⟩
    rw [← mul_add]
    exact Submodule.mul_mem_mul hu hyv
  have huv : u * v ∈ (I * J).subtractiveClosure :=
    Ideal.le_subtractiveClosure (Submodule.mul_mem_mul hu hv)
  have hsum : x * y + (x * v + u * y + u * v) ∈ (I * J).subtractiveClosure := by
    have hexp : x * y + (x * v + u * y + u * v) = (x + u) * (y + v) := by ring
    rw [hexp]
    exact Ideal.le_subtractiveClosure h1
  exact Ideal.mem_of_add_mem_right hsum
    (Submodule.add_mem _ (Submodule.add_mem _ hxv huy) huv)

/-- Exchange principle for `k`-prime ideals (`paper.tex:82-86`): an ideal `I` is `k`-prime if and
only if `I` is subtractive and prime (`I.IsPrime`). -/
@[simp, grind =]
theorem isKPrime_iff {I : Ideal S} :
    IsKPrime I ↔ I.IsSubtractive ∧ I.IsPrime := by
  constructor
  · rintro ⟨hsub, hne, hmul⟩
    refine ⟨hsub, hne, fun {a b} hab ↦ ?_⟩
    let A := (Ideal.span ({a} : Set S)).subtractiveClosure
    let B := (Ideal.span ({b} : Set S)).subtractiveClosure
    have hAB : A * B ≤ I := by
      refine (subtractiveClosure_mul_subtractiveClosure_le _ _).trans ?_
      rw [Ideal.subtractiveClosure_le_iff, Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_le_iff_mem]
      exact hab
    rcases hmul inferInstance inferInstance hAB with hA | hB
    · exact Or.inl (hA (Ideal.le_subtractiveClosure (Ideal.subset_span rfl)))
    · exact Or.inr (hB (Ideal.le_subtractiveClosure (Ideal.subset_span rfl)))
  · rintro ⟨hsub, hprime⟩
    exact ⟨hsub, hprime.ne_top, fun A B _ _ hAB ↦ hprime.mul_le.mp hAB⟩

/-- Definition 2.9(3) (`paper.tex:226`): a subtractive ideal `I` of `S` is `k`-semiprime if
`A ^ 2 ≤ I` implies `A ≤ I` for every subtractive ideal `A` of `S`. -/
def IsKSemiprime (I : Ideal S) : Prop :=
  I.IsSubtractive ∧ ∀ ⦃A : Ideal S⦄, A.IsSubtractive → A ^ 2 ≤ I → A ≤ I

theorem isKSemiprime_def (I : Ideal S) :
    IsKSemiprime I = (I.IsSubtractive ∧ ∀ ⦃A : Ideal S⦄, A.IsSubtractive → A ^ 2 ≤ I → A ≤ I) :=
  (rfl)

/-- Exchange principle for `k`-semiprime ideals (`paper.tex:82-86`): `I` is `k`-semiprime iff `I`
is subtractive and radical (`I.IsRadical`). -/
@[simp, grind =]
theorem isKSemiprime_iff {I : Ideal S} :
    IsKSemiprime I ↔ I.IsSubtractive ∧ I.IsRadical := by
  constructor
  · rintro ⟨hsub, hsq⟩
    have hsq_elem : ∀ x : S, x ^ 2 ∈ I → x ∈ I := fun x hx ↦ by
      let A := (Ideal.span ({x} : Set S)).subtractiveClosure
      have hA2 : A ^ 2 ≤ I := by
        rw [sq]
        refine (subtractiveClosure_mul_subtractiveClosure_le _ _).trans ?_
        rw [Ideal.subtractiveClosure_le_iff, Ideal.span_singleton_mul_span_singleton, ← sq,
          Ideal.span_singleton_le_iff_mem]
        exact hx
      exact hsq inferInstance hA2 (Ideal.le_subtractiveClosure (Ideal.subset_span rfl))
    have hpow2 : ∀ (k : ℕ) (x : S), x ^ (2 ^ k) ∈ I → x ∈ I := by
      intro k
      induction k with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx
        rw [pow_succ, pow_mul] at hx
        exact ih x (hsq_elem (x ^ 2 ^ k) hx)
    refine ⟨hsub, fun {x} hx ↦ ?_⟩
    obtain ⟨n, hxn⟩ := hx
    have hle : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    apply hpow2 n x
    rw [hd, pow_add]
    exact I.mul_mem_right (x ^ d) hxn
  · rintro ⟨hsub, hrad⟩
    refine ⟨hsub, fun A _ hA2 x hx ↦ hrad ⟨2, hA2 ?_⟩⟩
    simp only [sq]
    exact Submodule.mul_mem_mul hx hx

/-- Definition 2.9(4) (`paper.tex:228`): a proper subtractive ideal `I` of `S` is `k`-primary if
`a * b ∈ I` and `a ∉ I` imply `b ^ n ∈ I` for some `n : ℕ`. -/
def IsKPrimary (I : Ideal S) : Prop :=
  I.IsSubtractive ∧ I ≠ ⊤ ∧ ∀ ⦃a b : S⦄, a * b ∈ I → a ∉ I → ∃ n : ℕ, b ^ n ∈ I

theorem isKPrimary_def (I : Ideal S) :
    IsKPrimary I =
      (I.IsSubtractive ∧ I ≠ ⊤ ∧ ∀ ⦃a b : S⦄, a * b ∈ I → a ∉ I → ∃ n : ℕ, b ^ n ∈ I) :=
  (rfl)

/-- Exchange equivalence for `k`-primary ideals: `I` is `k`-primary iff `I` is subtractive and
primary (`I.IsPrimary`). -/
@[simp, grind =]
theorem isKPrimary_iff {I : Ideal S} :
    IsKPrimary I ↔ I.IsSubtractive ∧ I.IsPrimary := by
  rw [IsKPrimary, Ideal.isPrimary_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h a b hab ↦ ?_, fun h a b hab ha ↦ ?_⟩
  · by_cases ha : a ∈ I
    · exact Or.inl ha
    · exact Or.inr (Ideal.mem_radical_iff.mpr (h hab ha))
  · exact Ideal.mem_radical_iff.mp ((h hab).resolve_left ha)

/-- Remark 2.10(1) (`paper.tex:234`): every `k`-prime ideal is `k`-strongly irreducible. -/
theorem IsKPrime.isKStronglyIrreducible {I : Ideal S} (hI : IsKPrime I) :
    IsKStronglyIrreducible I := by
  rw [isKPrime_iff] at hI
  exact ⟨hI.1, hI.2.ne_top, fun A B _ _ hAB ↦ hI.2.mul_le.mp (Ideal.mul_le_inf.trans hAB)⟩

/-- Remark 2.10(1) (`paper.tex:234`): every `k`-prime ideal is `k`-semiprime. -/
theorem IsKPrime.isKSemiprime {I : Ideal S} (hI : IsKPrime I) :
    IsKSemiprime I := by
  rw [isKPrime_iff] at hI
  exact isKSemiprime_iff.mpr ⟨hI.1, hI.2.isRadical⟩

/-- Remark 2.10(1) (`paper.tex:234`): every `k`-prime ideal is `k`-primary. -/
theorem IsKPrime.isKPrimary {I : Ideal S} (hI : IsKPrime I) :
    IsKPrimary I := by
  rw [isKPrime_iff] at hI
  exact isKPrimary_iff.mpr ⟨hI.1, hI.2.isPrimary⟩

/-- A proper subtractive ideal `M` of `S` is `k`-maximal if there is no subtractive ideal strictly
between `M` and `⊤` (`paper.tex:121, 350`). -/
def IsKMaximal (M : Ideal S) : Prop :=
  M.IsSubtractive ∧ M ≠ ⊤ ∧ ∀ ⦃J : Ideal S⦄, J.IsSubtractive → M ≤ J → J = M ∨ J = ⊤

theorem isKMaximal_def (M : Ideal S) :
    IsKMaximal M =
      (M.IsSubtractive ∧ M ≠ ⊤ ∧ ∀ ⦃J : Ideal S⦄, J.IsSubtractive → M ≤ J → J = M ∨ J = ⊤) :=
  (rfl)

@[simp, grind =]
theorem isKMaximal_iff {M : Ideal S} :
    IsKMaximal M ↔
      M.IsSubtractive ∧ M ≠ ⊤ ∧ ∀ ⦃J : Ideal S⦄, J.IsSubtractive → M ≤ J → J = M ∨ J = ⊤ :=
  Iff.rfl

/-- Directed unions (`sSup` of nonempty chains) of subtractive ideals are subtractive. -/
private theorem isSubtractive_sSup_chain {C : Set (Ideal S)} (hC : ∀ J ∈ C, J.IsSubtractive)
    (hchain : IsChain (· ≤ ·) C) (hne : C.Nonempty) :
    (sSup C).IsSubtractive where
  mem_of_add_mem {x y} hxy hy := by
    have hdir : DirectedOn (· ≤ ·) C := hchain.directedOn
    rw [Submodule.mem_sSup_of_directed hne hdir] at hxy hy ⊢
    obtain ⟨J₁, hJ₁C, hxy₁⟩ := hxy
    obtain ⟨J₂, hJ₂C, hy₂⟩ := hy
    obtain ⟨J, hJC, h₁, h₂⟩ := hdir J₁ hJ₁C J₂ hJ₂C
    have := hC J hJC
    exact ⟨J, hJC, Ideal.mem_of_add_mem_right (h₁ hxy₁) (h₂ hy₂)⟩

/-- Zorn existence for subtractive ideals disjoint from a submonoid `T`: every subtractive ideal
`I` disjoint from `T` is contained in a maximal element of
`{J : Ideal S | J.IsSubtractive ∧ Disjoint (J : Set S) (T : Set S)}`. -/
theorem exists_maximal_isSubtractive_disjoint {I : Ideal S} [I.IsSubtractive] {T : Submonoid S}
    (hIT : Disjoint (I : Set S) (T : Set S)) :
    ∃ M : Ideal S, I ≤ M ∧
      Maximal (fun J : Ideal S ↦ J.IsSubtractive ∧ Disjoint (J : Set S) (T : Set S)) M := by
  refine zorn_le_nonempty₀ {J : Ideal S | J.IsSubtractive ∧ Disjoint (J : Set S) (T : Set S)}
    (fun C hC hchain J₀ hJ₀ ↦ ?_) I ⟨inferInstance, hIT⟩
  refine ⟨sSup C, ⟨isSubtractive_sSup_chain (fun J hJ ↦ (hC hJ).1) hchain ⟨J₀, hJ₀⟩, ?_⟩,
    fun _ hJ ↦ le_sSup hJ⟩
  rw [Set.disjoint_left]
  intro x hx hxT
  rw [SetLike.mem_coe, Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hchain.directedOn] at hx
  obtain ⟨J, hJC, hxJ⟩ := hx
  exact Set.disjoint_left.mp (hC hJC).2 hxJ hxT

/-- Every proper subtractive ideal of a commutative semiring is contained in a `k`-maximal ideal
(`paper.tex:367`). -/
theorem exists_le_isKMaximal {I : Ideal S} [I.IsSubtractive] (hI : I ≠ ⊤) :
    ∃ M : Ideal S, I ≤ M ∧ IsKMaximal M := by
  have hdisj : Disjoint (I : Set S) ((⊥ : Submonoid S) : Set S) := by
    rw [Submonoid.coe_bot, Set.disjoint_singleton_right, SetLike.mem_coe, ← Ideal.eq_top_iff_one]
    exact hI
  obtain ⟨M, hIM, hmax⟩ := exists_maximal_isSubtractive_disjoint hdisj
  refine ⟨M, hIM, hmax.prop.1, ?_, fun J hJ hMJ ↦ ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    intro h1
    exact Set.disjoint_left.mp hmax.prop.2 h1 (Submonoid.one_mem ⊥)
  · by_cases hJtop : J = ⊤
    · exact Or.inr hJtop
    · left
      have hJdisj : Disjoint (J : Set S) ((⊥ : Submonoid S) : Set S) := by
        rw [Submonoid.coe_bot, Set.disjoint_singleton_right, SetLike.mem_coe,
          ← Ideal.eq_top_iff_one]
        exact hJtop
      exact le_antisymm (hmax.2 ⟨hJ, hJdisj⟩ hMJ) hMJ

/-- Subtractive Krull lemma (`paper.tex:372-378`): any subtractive ideal
maximal among subtractive ideals disjoint from a submonoid `T` is `k`-prime. -/
theorem isKPrime_of_maximal_disjoint {T : Submonoid S} {I : Ideal S}
    (hI : Maximal (fun J : Ideal S ↦ J.IsSubtractive ∧ Disjoint (J : Set S) (T : Set S)) I) :
    IsKPrime I := by
  have hsub : I.IsSubtractive := hI.prop.1
  rw [isKPrime_iff]
  refine ⟨hsub, ?_, fun {a b} hab ↦ ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    intro h1
    exact Set.disjoint_left.mp hI.prop.2 h1 T.one_mem
  · by_contra! hnot
    obtain ⟨ha, hb⟩ := hnot
    let Ia := (I ⊔ Ideal.span ({a} : Set S)).subtractiveClosure
    let Ib := (I ⊔ Ideal.span ({b} : Set S)).subtractiveClosure
    have hIa_gt : ¬ Ia ≤ I := fun hle ↦
      ha (hle (Ideal.le_subtractiveClosure (le_sup_right (a := I) (Ideal.subset_span rfl))))
    have hIb_gt : ¬ Ib ≤ I := fun hle ↦
      hb (hle (Ideal.le_subtractiveClosure (le_sup_right (a := I) (Ideal.subset_span rfl))))
    have hIa_not_disj : ¬ Disjoint (Ia : Set S) (T : Set S) := fun hd ↦
      hIa_gt (hI.2 ⟨inferInstance, hd⟩
        (le_sup_left.trans Ideal.le_subtractiveClosure))
    have hIb_not_disj : ¬ Disjoint (Ib : Set S) (T : Set S) := fun hd ↦
      hIb_gt (hI.2 ⟨inferInstance, hd⟩
        (le_sup_left.trans Ideal.le_subtractiveClosure))
    rw [Set.not_disjoint_iff] at hIa_not_disj hIb_not_disj
    obtain ⟨s₁, hs₁Ia, hs₁T⟩ := hIa_not_disj
    obtain ⟨s₂, hs₂Ib, hs₂T⟩ := hIb_not_disj
    have hs₁b : s₁ * b ∈ I := by
      obtain ⟨y₁, hy₁, hsum₁⟩ := Ideal.mem_subtractiveClosure_iff.mp hs₁Ia
      rw [Submodule.mem_sup] at hy₁ hsum₁
      obtain ⟨i₁, hi₁, r₁, hr₁, rfl⟩ := hy₁
      obtain ⟨i₂, hi₂, r₂, hr₂, heq₁⟩ := hsum₁
      rw [Ideal.mem_span_singleton] at hr₁ hr₂
      obtain ⟨x₁, rfl⟩ := hr₁
      obtain ⟨x₂, rfl⟩ := hr₂
      have hmul₁ : s₁ * b + (i₁ * b + x₁ * (a * b)) ∈ I := by
        have hcalc : s₁ * b + (i₁ * b + x₁ * (a * b)) = (s₁ + (i₁ + a * x₁)) * b := by ring
        rw [hcalc, ← heq₁]
        have hcalc2 : (i₂ + a * x₂) * b = i₂ * b + x₂ * (a * b) := by ring
        rw [hcalc2]
        exact I.add_mem (I.mul_mem_right b hi₂) (I.mul_mem_left x₂ hab)
      exact Ideal.mem_of_add_mem_right hmul₁
        (I.add_mem (I.mul_mem_right b hi₁) (I.mul_mem_left x₁ hab))
    have hs₂a : s₂ * a ∈ I := by
      obtain ⟨y₂, hy₂, hsum₂⟩ := Ideal.mem_subtractiveClosure_iff.mp hs₂Ib
      rw [Submodule.mem_sup] at hy₂ hsum₂
      obtain ⟨j₁, hj₁, t₁, ht₁, rfl⟩ := hy₂
      obtain ⟨j₂, hj₂, t₂, ht₂, heq₂⟩ := hsum₂
      rw [Ideal.mem_span_singleton] at ht₁ ht₂
      obtain ⟨y₁, rfl⟩ := ht₁
      obtain ⟨y₂, rfl⟩ := ht₂
      have hmul₂ : s₂ * a + (j₁ * a + y₁ * (a * b)) ∈ I := by
        have hcalc : s₂ * a + (j₁ * a + y₁ * (a * b)) = (s₂ + (j₁ + b * y₁)) * a := by ring
        rw [hcalc, ← heq₂]
        have hcalc2 : (j₂ + b * y₂) * a = j₂ * a + y₂ * (a * b) := by ring
        rw [hcalc2]
        exact I.add_mem (I.mul_mem_right a hj₂) (I.mul_mem_left y₂ hab)
      exact Ideal.mem_of_add_mem_right hmul₂
        (I.add_mem (I.mul_mem_right a hj₁) (I.mul_mem_left y₁ hab))
    obtain ⟨u₁, hu₁, hsum₁⟩ := Ideal.mem_subtractiveClosure_iff.mp hs₁Ia
    obtain ⟨u₂, hu₂, hsum₂⟩ := Ideal.mem_subtractiveClosure_iff.mp hs₂Ib
    rw [Submodule.mem_sup] at hu₁ hsum₁ hu₂ hsum₂
    obtain ⟨i₁, hi₁, _, hr₁, rfl⟩ := hu₁
    obtain ⟨i₂, hi₂, _, hr₂, heq₁⟩ := hsum₁
    obtain ⟨j₁, hj₁, _, ht₁, rfl⟩ := hu₂
    obtain ⟨j₂, hj₂, _, ht₂, heq₂⟩ := hsum₂
    rw [Ideal.mem_span_singleton] at hr₁ hr₂ ht₁ ht₂
    obtain ⟨x₁, rfl⟩ := hr₁; obtain ⟨x₂, rfl⟩ := hr₂
    obtain ⟨y₁, rfl⟩ := ht₁; obtain ⟨y₂, rfl⟩ := ht₂
    have hprod : (s₁ + (i₁ + a * x₁)) * (s₂ + (j₁ + b * y₁)) =
        (i₂ + a * x₂) * (j₂ + b * y₂) := by rw [← heq₁, ← heq₂]
    have hmem_rhs : (i₂ + a * x₂) * (j₂ + b * y₂) ∈ I := by
      have hexp : (i₂ + a * x₂) * (j₂ + b * y₂) =
          i₂ * (j₂ + b * y₂) + j₂ * (a * x₂) + x₂ * y₂ * (a * b) := by ring
      rw [hexp]
      exact Submodule.add_mem I
        (Submodule.add_mem I (I.mul_mem_right _ hi₂) (I.mul_mem_right _ hj₂))
        (I.mul_mem_left _ hab)
    have hmem_rest : s₁ * j₁ + y₁ * (s₁ * b) + i₁ * (s₂ + j₁ + b * y₁) +
        x₁ * (s₂ * a) + j₁ * (a * x₁) + x₁ * y₁ * (a * b) ∈ I := by
      exact Submodule.add_mem I (Submodule.add_mem I (Submodule.add_mem I
        (Submodule.add_mem I (Submodule.add_mem I (I.mul_mem_left s₁ hj₁)
          (I.mul_mem_left y₁ hs₁b)) (I.mul_mem_right _ hi₁))
        (I.mul_mem_left x₁ hs₂a)) (I.mul_mem_right _ hj₁)) (I.mul_mem_left _ hab)
    have hmem_tot : s₁ * s₂ + (s₁ * j₁ + y₁ * (s₁ * b) + i₁ * (s₂ + j₁ + b * y₁) +
        x₁ * (s₂ * a) + j₁ * (a * x₁) + x₁ * y₁ * (a * b)) ∈ I := by
      have hexp : s₁ * s₂ + (s₁ * j₁ + y₁ * (s₁ * b) + i₁ * (s₂ + j₁ + b * y₁) +
          x₁ * (s₂ * a) + j₁ * (a * x₁) + x₁ * y₁ * (a * b)) =
          (s₁ + (i₁ + a * x₁)) * (s₂ + (j₁ + b * y₁)) := by ring
      rw [hexp, hprod]
      exact hmem_rhs
    have hs₁s₂I : s₁ * s₂ ∈ I := Ideal.mem_of_add_mem_right hmem_tot hmem_rest
    exact Set.disjoint_left.mp hI.prop.2 hs₁s₂I (T.mul_mem hs₁T hs₂T)

end SubclassesOfKIdeals

/-! ### Separation Witnesses in `ℕ` (`paper.tex:232-238`, Remark 2.10) -/

section NatSeparationWitnesses

/-- Every subtractive ideal of `ℕ` is principal (`Ideal.span {n}` for some `n : ℕ`). -/
theorem eq_span_singleton_of_isSubtractive_nat (I : Ideal ℕ) [I.IsSubtractive] :
    ∃ n : ℕ, I = Ideal.span ({n} : Set ℕ) := by
  classical
  by_cases hbot : I = ⊥
  · exact ⟨0, by simp [hbot]⟩
  · have hex : ∃ k : ℕ, k ∈ I ∧ 0 < k := by
      by_contra! hall
      apply hbot
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx ↦ Nat.eq_zero_of_le_zero (hall x hx), fun h0 ↦ h0 ▸ I.zero_mem⟩
    let d := Nat.find hex
    have hd_mem : d ∈ I := (Nat.find_spec hex).1
    have hd_pos : 0 < d := (Nat.find_spec hex).2
    refine ⟨d, le_antisymm ?_ (by rw [Ideal.span_singleton_le_iff_mem]; exact hd_mem)⟩
    intro x hx
    rw [Ideal.mem_span_singleton]
    have hmod_mem : x % d ∈ I := by
      have hdiv : x % d + d * (x / d) = x := Nat.mod_add_div x d
      exact Ideal.mem_of_add_mem_right (hdiv.symm ▸ hx) (I.mul_mem_right (x / d) hd_mem)
    by_cases hrem : x % d = 0
    · exact Nat.dvd_of_mod_eq_zero hrem
    · exfalso
      exact Nat.find_min hex (Nat.mod_lt x hd_pos) ⟨hmod_mem, Nat.pos_of_ne_zero hrem⟩

private theorem not_four_dvd_mul_of_odd {a b : ℕ} (ha : a % 2 = 1) (hb : ¬ 4 ∣ b) :
    ¬ 4 ∣ a * b := by
  intro h4
  have hmod : ((a % 4) * (b % 4)) % 4 = 0 := by
    rw [← Nat.mul_mod, Nat.mod_eq_zero_of_dvd h4]
  have hb0 : b % 4 ≠ 0 := fun h ↦ hb (Nat.dvd_of_mod_eq_zero h)
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha4 with ha1 | ha3 <;> rcases hb4 with hb1 | hb2 | hb3 <;>
    simp_all

/-- Remark 2.10(1) (`paper.tex:234`): `4ℕ` is `k`-strongly irreducible in `ℕ`. -/
theorem isKStronglyIrreducible_span_four_nat :
    IsKStronglyIrreducible (Ideal.span ({4} : Set ℕ)) := by
  refine ⟨inferInstance, ?_, fun A B hA hB hAB ↦ ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]; omega
  · obtain ⟨a, rfl⟩ := @eq_span_singleton_of_isSubtractive_nat A hA
    obtain ⟨b, rfl⟩ := @eq_span_singleton_of_isSubtractive_nat B hB
    simp only [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    by_contra! hnot
    obtain ⟨hna, hnb⟩ := hnot
    by_cases ha2 : a % 2 = 1
    · have hmem : a * b ∈ Ideal.span ({a} : Set ℕ) ⊓ Ideal.span ({b} : Set ℕ) := by
        rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
        exact ⟨dvd_mul_right a b, dvd_mul_left b a⟩
      exact not_four_dvd_mul_of_odd ha2 hnb (Ideal.mem_span_singleton.mp (hAB hmem))
    · by_cases hb2 : b % 2 = 1
      · have hmem : b * a ∈ Ideal.span ({a} : Set ℕ) ⊓ Ideal.span ({b} : Set ℕ) := by
          rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
          exact ⟨dvd_mul_left a b, dvd_mul_right b a⟩
        exact not_four_dvd_mul_of_odd hb2 hna (Ideal.mem_span_singleton.mp (hAB hmem))
      · set qa := a / 4
        set qb := b / 4
        have ha_eq : a = 4 * qa + 2 := by omega
        have hb_eq : b = 4 * qb + 2 := by omega
        let x := a * (2 * qb + 1)
        have hx_eq : x = b * (2 * qa + 1) := by
          dsimp [x]; rw [ha_eq, hb_eq]; ring
        have hmem : x ∈ Ideal.span ({a} : Set ℕ) ⊓ Ideal.span ({b} : Set ℕ) := by
          rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
          exact ⟨⟨2 * qb + 1, rfl⟩, ⟨2 * qa + 1, hx_eq⟩⟩
        have hx4 : 4 ∣ x := Ideal.mem_span_singleton.mp (hAB hmem)
        have hx_exp : x = 4 * (2 * qa * qb + qa + qb) + 2 := by
          dsimp [x]; rw [ha_eq]; ring
        omega

/-- Remark 2.10(1) (`paper.tex:234`): `4ℕ` is `k`-primary but not `k`-prime in `ℕ`. -/
theorem isKPrimary_and_not_isKPrime_span_four_nat :
    IsKPrimary (Ideal.span ({4} : Set ℕ)) ∧ ¬ IsKPrime (Ideal.span ({4} : Set ℕ)) := by
  refine ⟨⟨inferInstance, ?_, fun a b hab ha ↦ ⟨2, ?_⟩⟩, fun hp ↦ ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]; omega
  · rw [Ideal.mem_span_singleton] at hab ha ⊢
    by_cases hb2 : b % 2 = 0
    · set k := b / 2
      have hb_eq : b = 2 * k := by omega
      exact ⟨k ^ 2, by rw [hb_eq]; ring⟩
    · exfalso
      have hb_odd : b % 2 = 1 := by omega
      exact not_four_dvd_mul_of_odd hb_odd ha (mul_comm a b ▸ hab)
  · rw [isKPrime_iff] at hp
    have h22 : (2 : ℕ) * 2 ∈ Ideal.span ({4} : Set ℕ) := Ideal.subset_span rfl
    rcases hp.2.mem_or_mem h22 with h2 | h2 <;>
      · rw [Ideal.mem_span_singleton] at h2; omega

private theorem mod_pow_eq_zero_of_prime_small {p : ℕ} (hp : p = 2 ∨ p = 3) :
    ∀ {n x : ℕ}, (x ^ n) % p = 0 → x % p = 0
  | 0, x, h => by simp at h; omega
  | n + 1, x, h => by
    rw [pow_succ, Nat.mul_mod] at h
    rcases hp with rfl | rfl
    · have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hxn : (x ^ n) % 2 = 0 ∨ (x ^ n) % 2 = 1 := by omega
      rcases hx with hx0 | hx1
      · exact hx0
      · rcases hxn with hxn0 | hxn1
        · exact mod_pow_eq_zero_of_prime_small (Or.inl rfl) hxn0
        · simp_all
    · have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      have hxn : (x ^ n) % 3 = 0 ∨ (x ^ n) % 3 = 1 ∨ (x ^ n) % 3 = 2 := by omega
      rcases hx with hx0 | hx1 | hx2
      · exact hx0
      · rcases hxn with hxn0 | hxn1 | hxn2
        · exact mod_pow_eq_zero_of_prime_small (Or.inr rfl) hxn0
        · simp_all
        · simp_all
      · rcases hxn with hxn0 | hxn1 | hxn2
        · exact mod_pow_eq_zero_of_prime_small (Or.inr rfl) hxn0
        · simp_all
        · simp_all

/-- Remark 2.10(1) (`paper.tex:234`): `6ℕ` is `k`-semiprime in `ℕ`, yet neither `k`-prime nor
`k`-strongly irreducible. -/
theorem isKSemiprime_and_not_isKStronglyIrreducible_span_six_nat :
    IsKSemiprime (Ideal.span ({6} : Set ℕ)) ∧
      ¬ IsKPrime (Ideal.span ({6} : Set ℕ)) ∧
      ¬ IsKStronglyIrreducible (Ideal.span ({6} : Set ℕ)) := by
  have hnot_si : ¬ IsKStronglyIrreducible (Ideal.span ({6} : Set ℕ)) := fun hsi ↦ by
    have hle : Ideal.span ({2} : Set ℕ) ⊓ Ideal.span ({3} : Set ℕ) ≤
        Ideal.span ({6} : Set ℕ) := fun x hx ↦ by
      rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hx
      rw [Ideal.mem_span_singleton]
      omega
    rcases hsi.2.2 inferInstance inferInstance hle with h2 | h3
    · have := Ideal.mem_span_singleton.mp (h2 (Ideal.subset_span rfl)); omega
    · have := Ideal.mem_span_singleton.mp (h3 (Ideal.subset_span rfl)); omega
  refine ⟨isKSemiprime_iff.mpr ⟨inferInstance, fun {x} ⟨n, hxn⟩ ↦ ?_⟩,
    fun hp ↦ hnot_si hp.isKStronglyIrreducible, hnot_si⟩
  rw [Ideal.mem_span_singleton] at hxn ⊢
  have h2 : x % 2 = 0 :=
    mod_pow_eq_zero_of_prime_small (Or.inl rfl) (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨3, rfl⟩ hxn))
  have h3 : x % 3 = 0 :=
    mod_pow_eq_zero_of_prime_small (Or.inr rfl) (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨2, rfl⟩ hxn))
  omega

end NatSeparationWitnesses

/-! ### Section 2.4: `Spec_k(S)` and the `k`-Radical `R_k(I)` -/

section KSpectrumAndRadical

variable {S : Type*} [CommSemiring S]

variable (S) in
/-- The `k`-prime spectrum `Spec_k(S)` (`paper.tex:240`), the set of all `k`-prime ideals of `S`. -/
def SpecK : Set (Ideal S) :=
  {P : Ideal S | IsKPrime P}

variable (S) in
theorem specK_def :
    SpecK S = {P : Ideal S | IsKPrime P} :=
  (rfl)

@[simp, grind =]
theorem mem_specK_iff {P : Ideal S} :
    P ∈ SpecK S ↔ IsKPrime P :=
  Iff.rfl

/-- Definition 2.11 (`paper.tex:242-244`): the `k`-radical `R_k(I)` of an ideal `I` of `S`,
defined as the intersection of all `k`-prime ideals containing `I`. -/
def kRadical (I : Ideal S) : Ideal S :=
  sInf {P : Ideal S | IsKPrime P ∧ I ≤ P}

theorem kRadical_def (I : Ideal S) :
    kRadical I = sInf {P : Ideal S | IsKPrime P ∧ I ≤ P} :=
  (rfl)

@[simp, grind =]
theorem mem_kRadical_iff {I : Ideal S} {x : S} :
    x ∈ kRadical I ↔ ∀ ⦃P : Ideal S⦄, IsKPrime P → I ≤ P → x ∈ P :=
  Submodule.mem_sInf.trans ⟨fun h _ hP hIP ↦ h _ ⟨hP, hIP⟩, fun h _ ⟨hP, hIP⟩ ↦ h hP hIP⟩

/-- Lemma 2.12(1) (`paper.tex:250`): `kRadical I` is a subtractive ideal. -/
instance instIsSubtractiveKRadical (I : Ideal S) :
    (kRadical I).IsSubtractive :=
  Ideal.isSubtractive_sInf fun _ ⟨hP, _⟩ ↦ hP.1

/-- Lemma 2.12(1) (`paper.tex:250`): `kRadical I` contains `I`. -/
theorem le_kRadical (I : Ideal S) : I ≤ kRadical I :=
  fun _ hx ↦ mem_kRadical_iff.mpr fun _ _ hIP ↦ hIP hx

@[gcongr, mono]
theorem kRadical_mono {I J : Ideal S} (h : I ≤ J) :
    kRadical I ≤ kRadical J :=
  fun _ hx ↦ mem_kRadical_iff.mpr fun _ hP hJP ↦ mem_kRadical_iff.mp hx hP (h.trans hJP)

@[simp]
theorem kRadical_subtractiveClosure (I : Ideal S) :
    kRadical I.subtractiveClosure = kRadical I := by
  refine le_antisymm ?_ (kRadical_mono Ideal.le_subtractiveClosure)
  intro x hx
  rw [mem_kRadical_iff] at hx ⊢
  intro P hP hIP
  have := hP.1
  exact hx hP (Ideal.subtractiveClosure_le_iff.mpr hIP)

/-- Lemma 2.12(2) (`paper.tex:251`): `R_k(I * J) = R_k(I ⊓ J)`. -/
theorem kRadical_mul_eq_kRadical_inf (I J : Ideal S) :
    kRadical (I * J) = kRadical (I ⊓ J) := by
  refine le_antisymm (kRadical_mono Ideal.mul_le_inf) ?_
  intro x hx
  rw [mem_kRadical_iff] at hx ⊢
  intro P hP hIJP
  have hp := (isKPrime_iff.mp hP).2
  rcases hp.mul_le.mp hIJP with hIP | hJP
  · exact hx hP (inf_le_left.trans hIP)
  · exact hx hP (inf_le_right.trans hJP)

/-- Lemma 2.12(2) (`paper.tex:251`): `R_k(I ⊓ J) = R_k(I) ⊓ R_k(J)`. -/
theorem kRadical_inf (I J : Ideal S) :
    kRadical (I ⊓ J) = kRadical I ⊓ kRadical J := by
  refine le_antisymm (le_inf (kRadical_mono inf_le_left) (kRadical_mono inf_le_right)) ?_
  intro x hx
  rw [Submodule.mem_inf, mem_kRadical_iff, mem_kRadical_iff] at hx
  rw [mem_kRadical_iff]
  intro P hP hIJP
  have hp := (isKPrime_iff.mp hP).2
  rcases hp.mul_le.mp (Ideal.mul_le_inf.trans hIJP) with hIP | hJP
  · exact hx.1 hP hIP
  · exact hx.2 hP hJP

/-- Combined Lemma 2.12(2) (`paper.tex:251`): `R_k(I * J) = R_k(I) ⊓ R_k(J)`. -/
theorem kRadical_mul (I J : Ideal S) :
    kRadical (I * J) = kRadical I ⊓ kRadical J :=
  (kRadical_mul_eq_kRadical_inf I J).trans (kRadical_inf I J)

/-- By Krull's subtractive existence theorem, `kRadical I` equals the nilradical of
`I.subtractiveClosure`. -/
theorem kRadical_eq_subtractiveClosure_radical (I : Ideal S) :
    kRadical I = I.subtractiveClosure.radical := by
  rw [← kRadical_subtractiveClosure]
  ext x
  rw [mem_kRadical_iff, Ideal.mem_radical_iff]
  constructor
  · intro hx
    by_contra hpow
    push Not at hpow
    have hdisj : Disjoint (I.subtractiveClosure : Set S) ((Submonoid.powers x) : Set S) := by
      rw [Set.disjoint_left]
      rintro y hy ⟨n, rfl⟩
      exact hpow n hy
    obtain ⟨P, hIP, hmax⟩ := exists_maximal_isSubtractive_disjoint hdisj
    have hP : IsKPrime P := isKPrime_of_maximal_disjoint hmax
    exact Set.disjoint_left.mp hmax.prop.2 (hx hP hIP) (Submonoid.mem_powers x)
  · rintro ⟨n, hxn⟩ P hP hIP
    exact (isKPrime_iff.mp hP).2.mem_of_pow_mem n (hIP hxn)

/-- For a subtractive ideal `I`, `kRadical I` coincides with `I.radical`. -/
theorem kRadical_eq_radical (I : Ideal S) [I.IsSubtractive] :
    kRadical I = I.radical := by
  rw [kRadical_eq_subtractiveClosure_radical, Ideal.subtractiveClosure_eq_self]

/-- A subtractive ideal `I` is `k`-semiprime if and only if `kRadical I = I`. -/
theorem isKSemiprime_iff_kRadical_eq_self {I : Ideal S} [I.IsSubtractive] :
    IsKSemiprime I ↔ kRadical I = I := by
  rw [isKSemiprime_iff, kRadical_eq_radical]
  exact ⟨fun h ↦ h.2.radical, fun h ↦ ⟨inferInstance, h ▸ Ideal.radical_isRadical I⟩⟩

theorem IsKPrime.kRadical_eq {I : Ideal S} (hI : IsKPrime I) :
    kRadical I = I := by
  have := hI.1
  exact isKSemiprime_iff_kRadical_eq_self.mp hI.isKSemiprime

end KSpectrumAndRadical

/-! ### Section 2.5: `k`-Congruences and Additively Idempotent Order Characterization -/

section CongruencesAndOrder

variable {S : Type*} [CommSemiring S]

/-- Definition 2.13 (`paper.tex:284-287`): a ring congruence `ρ` on
`S` is a `k`-congruence if `ρ = I.bourneCon` (`K_I`) for some ideal `I` of `S`. -/
def IsKCongruence (ρ : RingCon S) : Prop :=
  ∃ I : Ideal S, ρ = I.bourneCon

theorem isKCongruence_def (ρ : RingCon S) :
    IsKCongruence ρ = ∃ I : Ideal S, ρ = I.bourneCon :=
  (rfl)

@[simp, grind =]
theorem isKCongruence_iff {ρ : RingCon S} :
    IsKCongruence ρ ↔ ∃ I : Ideal S, ρ = I.bourneCon :=
  Iff.rfl

theorem isKCongruence_bourneCon (I : Ideal S) :
    IsKCongruence I.bourneCon :=
  ⟨I, rfl⟩

/-- The zero congruence class `{x : S | ρ x 0}` of any ring congruence `ρ` on `S`, bundled as a
subtractive ideal (equal to `RingHom.ker ρ.mk'`). -/
def zeroClassIdeal (ρ : RingCon S) : Ideal S :=
  RingHom.ker ρ.mk'

theorem zeroClassIdeal_def (ρ : RingCon S) :
    zeroClassIdeal ρ = RingHom.ker ρ.mk' :=
  (rfl)

instance instIsSubtractiveZeroClassIdeal (ρ : RingCon S) :
    (zeroClassIdeal ρ).IsSubtractive :=
  inferInstanceAs (RingHom.ker ρ.mk').IsSubtractive

@[simp, grind =]
theorem mem_zeroClassIdeal_iff {ρ : RingCon S} {x : S} :
    x ∈ zeroClassIdeal ρ ↔ ρ x 0 := by
  rw [zeroClassIdeal_def, RingHom.mem_ker, ← map_zero ρ.mk']
  exact RingCon.eq (c := ρ)

@[simp]
theorem zeroClassIdeal_bourneCon (I : Ideal S) :
    zeroClassIdeal I.bourneCon = I.subtractiveClosure := by
  ext x
  rw [mem_zeroClassIdeal_iff, Ideal.bourneCon_rel_iff, Ideal.mem_subtractiveClosure_iff]
  refine ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, hxu⟩ ↦ ⟨u, hu, x + u, hxu, ?_⟩⟩
  · rw [zero_add] at h; exact h.symm ▸ hv
  · rw [zero_add]

theorem bourneCon_le_iff_of_isSubtractive {I J : Ideal S} [I.IsSubtractive] [J.IsSubtractive] :
    I.bourneCon ≤ J.bourneCon ↔ I ≤ J := by
  refine ⟨fun h x hx ↦ ?_, Ideal.bourneCon_mono⟩
  have hx0 : I.bourneCon x 0 := by
    rw [← mem_zeroClassIdeal_iff, zeroClassIdeal_bourneCon, Ideal.subtractiveClosure_eq_self]
    exact hx
  have hxJ : J.bourneCon x 0 := h hx0
  rwa [← mem_zeroClassIdeal_iff, zeroClassIdeal_bourneCon, Ideal.subtractiveClosure_eq_self] at hxJ

variable (S) in
/-- Han's correspondence (`paper.tex:289`, `\cite[Theorem 3.8]{Han21}`): order isomorphism between
subtractive ideals of `S` and `k`-congruences on `S`. -/
def subtractiveIdealOrderIsoKCongruence :
    {I : Ideal S // I.IsSubtractive} ≃o {ρ : RingCon S // IsKCongruence ρ} where
  toFun I := ⟨I.1.bourneCon, ⟨I.1, rfl⟩⟩
  invFun ρ := ⟨zeroClassIdeal ρ.1, inferInstance⟩
  left_inv I := by
    ext x
    have := I.2
    simp
  right_inv ρ := by
    rcases ρ with ⟨ρ, I, rfl⟩
    ext a b
    simp [zeroClassIdeal_bourneCon]
  map_rel_iff' {I J} := by
    have := I.2; have := J.2
    exact bourneCon_le_iff_of_isSubtractive

/-- Definition 2.14 (`paper.tex:291-293`): a proper `k`-congruence `θ` is irreducible if
`ρ₁ ⊓ ρ₂ = θ` implies `ρ₁ = θ` or `ρ₂ = θ` for all `k`-congruences `ρ₁, ρ₂` on `S`. -/
def IsKIrreducibleCongruence (θ : RingCon S) : Prop :=
  IsKCongruence θ ∧ θ ≠ ⊤ ∧
    ∀ ⦃ρ₁ ρ₂ : RingCon S⦄, IsKCongruence ρ₁ → IsKCongruence ρ₂ → ρ₁ ⊓ ρ₂ = θ →
      ρ₁ = θ ∨ ρ₂ = θ

theorem isKIrreducibleCongruence_def (θ : RingCon S) :
    IsKIrreducibleCongruence θ = (IsKCongruence θ ∧ θ ≠ ⊤ ∧
      ∀ ⦃ρ₁ ρ₂ : RingCon S⦄, IsKCongruence ρ₁ → IsKCongruence ρ₂ → ρ₁ ⊓ ρ₂ = θ →
        ρ₁ = θ ∨ ρ₂ = θ) :=
  (rfl)

@[simp, grind =]
theorem isKIrreducibleCongruence_iff {θ : RingCon S} :
    IsKIrreducibleCongruence θ ↔ IsKCongruence θ ∧ θ ≠ ⊤ ∧
      ∀ ⦃ρ₁ ρ₂ : RingCon S⦄, IsKCongruence ρ₁ → IsKCongruence ρ₂ → ρ₁ ⊓ ρ₂ = θ →
        ρ₁ = θ ∨ ρ₂ = θ :=
  Iff.rfl

/-- Proposition 2.15 (`paper.tex:298-300`): in an additively idempotent commutative semiring `S`
(equipped with the natural order `y ≤ x ↔ y + x = x`), an ideal `I` is subtractive if and only if
`I` is downward closed (`x ∈ I → y ≤ x → y ∈ I`). -/
theorem isSubtractive_iff_le_mem {S : Type*} [IdemCommSemiring S] {I : Ideal S} :
    I.IsSubtractive ↔ ∀ ⦃x y : S⦄, x ∈ I → y ≤ x → y ∈ I := by
  rw [Ideal.isSubtractive_iff]
  constructor
  · intro h x y hx hyx
    have hadd : y + x = x := add_eq_right_iff_le.mpr hyx
    exact h (hadd.symm ▸ hx) hx
  · intro h x y hxy hy
    have hle : x ≤ x + y := by
      rw [← add_eq_right_iff_le, ← add_assoc, add_idem]
    exact h hxy hle

end CongruencesAndOrder

end Papers.arxiv_2601_02120
