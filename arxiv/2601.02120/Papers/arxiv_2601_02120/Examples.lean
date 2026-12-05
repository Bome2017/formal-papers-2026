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

public import PaperLib.RingTheory.Ideal.ZIdeal
public import PaperLib.Topology.ContinuousMap.FSpace
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Init
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Separation.CompletelyRegular
public import Papers.arxiv_2601_02120.BasicResults
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Bezout
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Examples, Separation Witnesses, and Additional Refutations

This module formalizes the remaining motivating examples, separation witnesses, and remarks
from Sections 1–3 (`paper.tex:77-79, 232-238, 309-312, 329-336`) of Sengupta, Goswami, Biswas,
and Sardar, *On the Subtractive Ideal Structure of Commutative Semirings* (`arXiv:2601.02120v2`),
over standard Lean axioms.

## Main declarations

* `natTailModCon`, `zeroClassIdeal_natTailModCon`, `exists_ringCon_nat_zeroClass_bot_ne_bot`:
  Section 1 (`paper.tex:77-79`) non-trivial congruence `k = D ∪ Δ` on `ℕ` whose zeroth class is
  `{0}`.
* `isKPrimary_and_not_isKPrime_span_prime_sq_nat`,
  `isKStronglyIrreducible_span_prime_sq_nat`: Remark 2.10(1) (`paper.tex:234`) arbitrary-prime
  witness `p ^ 2 * ℕ`.
* `mvPolyIdealXY`, `isKPrime_mvPolyIdealXY`, `remark29_mvPoly_refutation`,
  `exists_isKIrreducible_not_isKStronglyIrreducible`: Remark 2.10(2) (`paper.tex:235`) refutation
  of the `ℕ[x, y]` example together with a genuine separation witness.
* `nnratPolyNonConstIdeal`, `isMaximal_nnratPolyNonConstIdeal`,
  `eq_nnratPolyNonConstIdeal_of_isMaximal`, `isStronglyIrreducible_nnratPolyNonConstIdeal`,
  `not_isSubtractive_nnratPolyNonConstIdeal`: Remark 2.10 (`paper.tex:237`) unique maximal ideal
  `(ℚ_+[X] \ ℚ_+) ∪ {0}` of `ℚ_+[X]` that is prime, radical, and strongly irreducible
  (`Ideal.IsStronglyIrreducible`), yet not subtractive.
* `qPlusSqrt2`, `isKSimpleSemiring_qPlusSqrt2`, `exists_ne_zero_not_isUnit_qPlusSqrt2`:
  Example 3.1(1) (`paper.tex:309-312`) proving `ℚ_+[√2]` is `k`-ideal simple and not a semifield.
* `isFSpace_of_discreteTopology`, `isCancelAdd_continuousMap_nnreal`,
  `isLeftSubtractive_continuousMap_nnreal`, `MeasurableNNRealFun`,
  `isCancelAdd_measurableNNRealFun`, `isLeftSubtractive_measurableNNRealFun`,
  `real_t35Space_isCancelAdd_not_isLeftSubtractive`,
  `not_forall_t35Space_not_isLeftSubtractive`: Example 3.3(3)–(4) and Remark 3.4
  (`paper.tex:329-336`).

## Source correspondence

* `paper.tex:77-79` (Section 1): `natTailModCon`, `natTailModCon_zero_iff`,
  `zeroClassIdeal_natTailModCon`, `natTailModCon_ne_bot`,
  `exists_ringCon_nat_zeroClass_bot_ne_bot`.
* `paper.tex:234` (Remark 2.10(1)): `isKPrimary_and_not_isKPrime_span_prime_sq_nat`,
  `isKStronglyIrreducible_span_prime_sq_nat`.
* `paper.tex:235` (Remark 2.10(2)): `mvPolyIdealXY`, `mvPolyIdealXY_eq_ker`,
  `isKPrime_mvPolyIdealXY`, `remark29_mvPoly_refutation`,
  `exists_isKIrreducible_not_isKStronglyIrreducible`.
* `paper.tex:237` (Remark 2.10 final sentence): `isKStronglyIrreducible_of_isStronglyIrreducible`,
  `nnratPolyNonConstIdeal`, `zero_notMem_nnratPoly_diff_const`,
  `coe_nnratPolyNonConstIdeal_eq`, `isMaximal_nnratPolyNonConstIdeal`,
  `eq_nnratPolyNonConstIdeal_of_isMaximal`, `isPrime_nnratPolyNonConstIdeal`,
  `isRadical_nnratPolyNonConstIdeal`, `isStronglyIrreducible_nnratPolyNonConstIdeal`,
  `not_isSubtractive_nnratPolyNonConstIdeal`.
* `paper.tex:309-312` (Example 3.1(1)): `qPlusSqrt2`, `isKSimpleSemiring_qPlusSqrt2`,
  `exists_ne_zero_not_isUnit_qPlusSqrt2`.
* `paper.tex:329-336` (Example 3.3(3)–(4) and Remark 3.4): `TopologicalSpace.IsFSpace`,
  `isFSpace_of_discreteTopology`, `isCancelAdd_continuousMap_nnreal`,
  `isLeftSubtractive_continuousMap_nnreal`, `MeasurableNNRealFun`,
  `isCancelAdd_measurableNNRealFun`, `isLeftSubtractive_measurableNNRealFun`,
  `real_t35Space_isCancelAdd_not_isLeftSubtractive`,
  `t35Space_fin_two_and_isLeftSubtractive`, `not_forall_t35Space_not_isLeftSubtractive`.

## Formalization notes

* Remark 2.10(2) (`paper.tex:235`, Remark 2.9(2) in `v1`) asserts that in `ℕ[x, y]`, `⟨x, y⟩` is
  `k`-irreducible yet `⟨x, y^2⟩ ⊈ ⟨x, y⟩` and `⟨x^2, y⟩ ⊈ ⟨x, y⟩`. In fact both inclusions hold
  and `⟨x, y⟩` is `k`-prime (hence `k`-strongly irreducible), formalized in
  `remark29_mvPoly_refutation`; a genuine separation witness is supplied by
  `exists_isKIrreducible_not_isKStronglyIrreducible`.
* Remark 2.10 (`paper.tex:237`) writes `ℚ_+[X] \ ℚ_+`, which omits `0` (`0 ∈ ℚ_+`); adjoining
  `0` yields the unique maximal ideal `nnratPolyNonConstIdeal`.
* Remark 3.4 (`paper.tex:334-336`) asserts `C^+(X)` fails to be a `k`-semiring *"for any
  Tychonoff space `X`"*; this holds for `X = ℝ`
  (`real_t35Space_isCancelAdd_not_isLeftSubtractive`), but fails for Tychonoff `F`-spaces such
  as `Fin 2` (`not_forall_t35Space_not_isLeftSubtractive`).
-/

public section

namespace Papers.arxiv_2601_02120

open scoped Papers.arxiv_2601_02120

/-! ### Section 1: Non-Subtractive Congruence on `ℕ` with Trivial Zeroth Class -/

section NatCongruenceExample

/-- Section 1 (`paper.tex:77-79`): the congruence `k = D ∪ Δ` on `ℕ`, where `(x, y) ∈ D` iff
`a ∣ |x - y|` and `x > b` and `y > b`. -/
def natTailModCon (a b : ℕ) : RingCon ℕ where
  r x y := x = y ∨ (a ∣ Int.natAbs ((x : ℤ) - y) ∧ b < x ∧ b < y)
  iseqv :=
    { refl _ := Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨hdvd, hx, hy⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, hy, hx⟩
          rwa [← Int.natAbs_neg, neg_sub]
      trans := by
        rintro x y z (rfl | ⟨hxy, hx, hy⟩) (rfl | ⟨hyz, hy', hz⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hyz, hy', hz⟩
        · exact Or.inr ⟨hxy, hx, hy⟩
        · refine Or.inr ⟨?_, hx, hz⟩
          rw [← Int.natCast_dvd] at hxy hyz ⊢
          have hadd : (x : ℤ) - z = ((x : ℤ) - y) + ((y : ℤ) - z) := by ring
          rw [hadd]
          exact dvd_add hxy hyz }
  add' := by
    rintro x₁ y₁ x₂ y₂ (rfl | ⟨h₁, hx₁, hy₁⟩) (rfl | ⟨h₂, hx₂, hy₂⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, lt_of_lt_of_le hx₂ (Nat.le_add_left _ _),
        lt_of_lt_of_le hy₂ (Nat.le_add_left _ _)⟩
      simpa only [Nat.cast_add, add_sub_add_left_eq_sub] using h₂
    · refine Or.inr ⟨?_, lt_of_lt_of_le hx₁ (Nat.le_add_right _ _),
        lt_of_lt_of_le hy₁ (Nat.le_add_right _ _)⟩
      simpa only [Nat.cast_add, add_sub_add_right_eq_sub] using h₁
    · refine Or.inr ⟨?_, lt_of_lt_of_le hx₁ (Nat.le_add_right _ _),
        lt_of_lt_of_le hy₁ (Nat.le_add_right _ _)⟩
      rw [← Int.natCast_dvd] at h₁ h₂ ⊢
      have hsub : ((x₁ + x₂ : ℕ) : ℤ) - (y₁ + y₂ : ℕ) =
          ((x₁ : ℤ) - y₁) + ((x₂ : ℤ) - y₂) := by
        push_cast; ring
      rw [hsub]
      exact dvd_add h₁ h₂
  mul' := by
    rintro x₁ y₁ x₂ y₂ (rfl | ⟨h₁, hx₁, hy₁⟩) (rfl | ⟨h₂, hx₂, hy₂⟩)
    · exact Or.inl rfl
    · by_cases hx0 : x₁ = 0
      · subst hx0; exact Or.inl (by simp)
      · have hxpos : 1 ≤ x₁ := Nat.pos_of_ne_zero hx0
        refine Or.inr ⟨?_, lt_of_lt_of_le hx₂ (Nat.le_mul_of_pos_left x₂ hxpos),
          lt_of_lt_of_le hy₂ (Nat.le_mul_of_pos_left y₂ hxpos)⟩
        rw [← Int.natCast_dvd] at h₂ ⊢
        have hsub : ((x₁ * x₂ : ℕ) : ℤ) - (x₁ * y₂ : ℕ) = (x₁ : ℤ) * ((x₂ : ℤ) - y₂) := by
          push_cast; ring
        rw [hsub]
        exact dvd_mul_of_dvd_right h₂ _
    · by_cases hy0 : x₂ = 0
      · subst hy0; exact Or.inl (by simp)
      · have hypos : 1 ≤ x₂ := Nat.pos_of_ne_zero hy0
        refine Or.inr ⟨?_, lt_of_lt_of_le hx₁ (Nat.le_mul_of_pos_right x₁ hypos),
          lt_of_lt_of_le hy₁ (Nat.le_mul_of_pos_right y₁ hypos)⟩
        rw [← Int.natCast_dvd] at h₁ ⊢
        have hsub : ((x₁ * x₂ : ℕ) : ℤ) - (y₁ * x₂ : ℕ) = ((x₁ : ℤ) - y₁) * (x₂ : ℤ) := by
          push_cast; ring
        rw [hsub]
        exact dvd_mul_of_dvd_left h₁ _
    · have hx₂_pos : 1 ≤ x₂ := lt_of_le_of_lt (Nat.zero_le b) hx₂
      have hy₂_pos : 1 ≤ y₂ := lt_of_le_of_lt (Nat.zero_le b) hy₂
      refine Or.inr ⟨?_, lt_of_lt_of_le hx₁ (Nat.le_mul_of_pos_right x₁ hx₂_pos),
        lt_of_lt_of_le hy₁ (Nat.le_mul_of_pos_right y₁ hy₂_pos)⟩
      rw [← Int.natCast_dvd] at h₁ h₂ ⊢
      have hsub : ((x₁ * x₂ : ℕ) : ℤ) - (y₁ * y₂ : ℕ) =
          (x₁ : ℤ) * ((x₂ : ℤ) - y₂) + ((x₁ : ℤ) - y₁) * (y₂ : ℤ) := by
        push_cast; ring
      rw [hsub]
      exact dvd_add (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_left h₁ _)

theorem natTailModCon_def (a b : ℕ) :
    ⇑(natTailModCon a b) =
      fun x y : ℕ ↦ x = y ∨ (a ∣ Int.natAbs ((x : ℤ) - y) ∧ b < x ∧ b < y) :=
  (rfl)

@[simp, grind =]
theorem natTailModCon_rel_iff {a b x y : ℕ} :
    natTailModCon a b x y ↔ x = y ∨ (a ∣ Int.natAbs ((x : ℤ) - y) ∧ b < x ∧ b < y) :=
  Iff.rfl

/-- The zeroth congruence class `[0]_k` of `natTailModCon a b` is `{0}`. -/
theorem natTailModCon_zero_iff (a b x : ℕ) :
    natTailModCon a b x 0 ↔ x = 0 := by
  rw [natTailModCon_rel_iff]
  exact ⟨fun h ↦ h.elim id fun ⟨_, _, h0⟩ ↦ False.elim (Nat.not_lt_zero b h0), Or.inl⟩

/-- The zero-class ideal of `natTailModCon a b` is `⊥`. -/
@[simp]
theorem zeroClassIdeal_natTailModCon (a b : ℕ) :
    zeroClassIdeal (natTailModCon a b) = ⊥ := by
  ext x
  rw [mem_zeroClassIdeal_iff, natTailModCon_zero_iff, Submodule.mem_bot]

/-- Whenever `1 < a`, `natTailModCon a b` relates `b + 1` and `b + 1 + a`, hence is nontrivial
and not a `k`-congruence despite having zeroth class `{0}` (in particular for `a, b ∈ ℕ \ {0, 1}`
as in `paper.tex:77-79`). -/
theorem exists_ringCon_nat_zeroClass_bot_ne_bot (a b : ℕ) (ha : 1 < a) :
    zeroClassIdeal (natTailModCon a b) = ⊥ ∧
      natTailModCon a b (b + 1) (b + 1 + a) ∧
      b + 1 ≠ b + 1 + a ∧
      ¬ IsKCongruence (natTailModCon a b) := by
  refine ⟨zeroClassIdeal_natTailModCon a b, Or.inr ⟨?_, by omega, by omega⟩, by omega, ?_⟩
  · have hsub : ((b + 1 : ℕ) : ℤ) - (b + 1 + a : ℕ) = -(a : ℤ) := by push_cast; ring
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
  · intro hk
    rw [isKCongruence_iff] at hk
    obtain ⟨I, hI⟩ := hk
    have hsub : I.subtractiveClosure = ⊥ := by
      rw [← zeroClassIdeal_bourneCon, ← hI, zeroClassIdeal_natTailModCon]
    have hbot : natTailModCon a b = ⊥ := by
      rw [hI, ← Ideal.subtractiveClosure_bourneCon, Ideal.bourneCon_congr hsub,
        Ideal.bourneCon_bot]
    have hrel : natTailModCon a b (b + 1) (b + 1 + a) :=
      Or.inr ⟨by
        have hsub2 : ((b + 1 : ℕ) : ℤ) - (b + 1 + a : ℕ) = -(a : ℤ) := by push_cast; ring
        rw [hsub2, Int.natAbs_neg, Int.natAbs_natCast], by omega, by omega⟩
    rw [hbot] at hrel
    change b + 1 = b + 1 + a at hrel
    omega

end NatCongruenceExample

/-! ### Remark 2.10: Arbitrary Prime `p^2 ℕ`, `ℕ[x, y]`, and `ℚ_+[X]` -/

section Remark210

/-- Remark 2.10(1) (`paper.tex:234`): for every prime `p : ℕ`, the ideal `p ^ 2 * ℕ` is
`k`-primary and not `k`-prime. -/
theorem isKPrimary_and_not_isKPrime_span_prime_sq_nat (p : ℕ) (hp : Nat.Prime p) :
    IsKPrimary (Ideal.span ({p ^ 2} : Set ℕ)) ∧ ¬ IsKPrime (Ideal.span ({p ^ 2} : Set ℕ)) := by
  have hp2 : 1 < p ^ 2 := by
    have := hp.one_lt
    nlinarith
  refine ⟨(isKPrimary_def _).mpr ⟨inferInstance, ?_, fun a b hab ha ↦ ?_⟩, fun hkp ↦ ?_⟩
  · rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    exact fun h1 ↦ Nat.not_lt_of_le (Nat.le_of_dvd Nat.one_pos h1) hp2
  · rw [Ideal.mem_span_singleton] at hab ha
    by_cases hpa : p ∣ a
    · obtain ⟨a', rfl⟩ := hpa
      have hp_dvd : p ∣ a' * b := by
        rw [sq, mul_assoc] at hab
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos hab
      rcases hp.dvd_or_dvd hp_dvd with ha' | hb
      · exfalso
        apply ha
        obtain ⟨k, rfl⟩ := ha'
        exact ⟨k, by ring⟩
      · refine ⟨2, Ideal.mem_span_singleton.mpr ?_⟩
        obtain ⟨k, rfl⟩ := hb
        exact ⟨k ^ 2, by ring⟩
    · have hp_dvd : p ∣ b :=
        (hp.dvd_or_dvd (dvd_trans (dvd_pow_self p (by decide)) hab)).resolve_left hpa
      refine ⟨2, Ideal.mem_span_singleton.mpr ?_⟩
      obtain ⟨k, rfl⟩ := hp_dvd
      exact ⟨k ^ 2, by ring⟩
  · have hpp : p * p ∈ Ideal.span ({p ^ 2} : Set ℕ) :=
      Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
    rcases (isKPrime_iff.mp hkp).2.mem_or_mem hpp with h | h <;>
      · rw [Ideal.mem_span_singleton] at h
        exact Nat.not_lt_of_le (Nat.le_of_dvd hp.pos h)
          (by nlinarith [hp.one_lt])

/-- Remark 2.10(1) (`paper.tex:234`): for every prime `p : ℕ`, `p ^ 2 * ℕ` is also `k`-strongly
irreducible. -/
theorem isKStronglyIrreducible_span_prime_sq_nat (p : ℕ) (hp : Nat.Prime p) :
    IsKStronglyIrreducible (Ideal.span ({p ^ 2} : Set ℕ)) := by
  have hp2 : 1 < p ^ 2 := by
    have := hp.one_lt
    nlinarith
  rw [isKStronglyIrreducible_iff]
  refine ⟨inferInstance, ?_, fun A B _ _ hAB ↦ ?_⟩
  · rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    exact fun h1 ↦ Nat.not_lt_of_le (Nat.le_of_dvd Nat.one_pos h1) hp2
  · by_contra! hnot
    obtain ⟨a, haA, haI⟩ := Set.not_subset.mp hnot.1
    obtain ⟨b, hbB, hbI⟩ := Set.not_subset.mp hnot.2
    have hlcmA : Nat.lcm a b ∈ A := by
      obtain ⟨k, hk⟩ := Nat.dvd_lcm_left a b
      rw [hk, mul_comm]
      exact A.mul_mem_left k haA
    have hlcmB : Nat.lcm a b ∈ B := by
      obtain ⟨k, hk⟩ := Nat.dvd_lcm_right a b
      rw [hk, mul_comm]
      exact B.mul_mem_left k hbB
    have hdvd : p ^ 2 ∣ Nat.lcm a b := Ideal.mem_span_singleton.mp (hAB ⟨hlcmA, hlcmB⟩)
    simp only [SetLike.mem_coe, Ideal.mem_span_singleton] at haI hbI
    have ha0 : a ≠ 0 := fun h0 ↦ haI (h0 ▸ dvd_zero _)
    have hb0 : b ≠ 0 := fun h0 ↦ hbI (h0 ▸ dvd_zero _)
    have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
    rw [hp.pow_dvd_iff_le_factorization hlcm0, Nat.factorization_lcm ha0 hb0,
      Finsupp.sup_apply] at hdvd
    rcases le_max_iff.mp hdvd with ha' | hb'
    · exact haI ((hp.pow_dvd_iff_le_factorization ha0).mpr ha')
    · exact hbI ((hp.pow_dvd_iff_le_factorization hb0).mpr hb')

/-- The ideal `⟨x, y⟩` in `ℕ[x, y]` (`MvPolynomial (Fin 2) ℕ`). -/
noncomputable def mvPolyIdealXY : Ideal (MvPolynomial (Fin 2) ℕ) :=
  Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℕ))

theorem mvPolyIdealXY_def :
    mvPolyIdealXY =
      Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℕ)) :=
  (rfl)

/-- In `ℕ[x, y]`, `⟨x, y⟩` equals the kernel of `MvPolynomial.constantCoeff`. -/
theorem mvPolyIdealXY_eq_ker :
    mvPolyIdealXY =
      RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 2) (R := ℕ)) := by
  refine le_antisymm ?_ ?_
  · rw [mvPolyIdealXY_def, Ideal.span_le]
    rintro p (rfl | rfl) <;> simp [RingHom.mem_ker]
  · intro p hp
    rw [RingHom.mem_ker, MvPolynomial.constantCoeff_eq] at hp
    rw [MvPolynomial.as_sum p]
    refine Submodule.sum_mem mvPolyIdealXY fun m hm ↦ ?_
    have hm0 : m ≠ 0 := fun h0 ↦
      (MvPolynomial.mem_support_iff.mp hm) (h0 ▸ hp)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
    have hpos : 1 ≤ m i := Nat.pos_of_ne_zero hi
    have hadd : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hj
      · subst hj; omega
      · omega
    have hmul : MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.X i *
          MvPolynomial.monomial (m - Finsupp.single i 1) (p.coeff m) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hadd]
    rw [hmul]
    refine mvPolyIdealXY.mul_mem_right _ (Ideal.subset_span ?_)
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- `⟨x, y⟩` is `k`-prime in `ℕ[x, y]`. -/
theorem isKPrime_mvPolyIdealXY : IsKPrime mvPolyIdealXY := by
  rw [mvPolyIdealXY_eq_ker, isKPrime_iff]
  exact ⟨inferInstance, RingHom.ker_isPrime _⟩

/-- Refutation of Remark 2.10(2) (`paper.tex:235`): in `ℕ[x, y]`, both `⟨x, y^2⟩ ≤ ⟨x, y⟩` and
`⟨x^2, y⟩ ≤ ⟨x, y⟩` hold, and `⟨x, y⟩` is `k`-prime (hence `k`-strongly irreducible and
`k`-irreducible). -/
theorem remark29_mvPoly_refutation :
    Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℕ)) ≤
        mvPolyIdealXY ∧
      Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℕ)) ≤
        mvPolyIdealXY ∧
      IsKStronglyIrreducible mvPolyIdealXY ∧
      IsKIrreducible mvPolyIdealXY := by
  have hx : MvPolynomial.X (0 : Fin 2) ∈ mvPolyIdealXY :=
    Ideal.subset_span (Or.inl rfl)
  have hy : MvPolynomial.X (1 : Fin 2) ∈ mvPolyIdealXY :=
    Ideal.subset_span (Or.inr rfl)
  have hsi := isKPrime_mvPolyIdealXY.isKStronglyIrreducible
  refine ⟨Ideal.span_le.mpr ?_, Ideal.span_le.mpr ?_, hsi, hsi.isKIrreducible⟩
  · rintro p (rfl | rfl)
    · exact hx
    · rw [sq]
      exact mvPolyIdealXY.mul_mem_left (MvPolynomial.X (1 : Fin 2)) hy
  · rintro p (rfl | rfl)
    · rw [sq]
      exact mvPolyIdealXY.mul_mem_left (MvPolynomial.X (0 : Fin 2)) hx
    · exact hy

/-- Genuine separation witness for Remark 2.10(2) (`paper.tex:235`): there exist a commutative
semiring `S` and an ideal `I : Ideal S` that is `k`-irreducible yet not `k`-strongly irreducible.
-/
theorem exists_isKIrreducible_not_isKStronglyIrreducible :
    ∃ (S : Type) (_ : CommSemiring S) (I : Ideal S),
      IsKIrreducible I ∧ ¬ IsKStronglyIrreducible I := by
  obtain ⟨S, _, I, _, hirr, hnsi⟩ :=
    exists_isArithmeticSemiring_isKIrreducible_not_isKStronglyIrreducible
  exact ⟨S, inferInstance, I, hirr, hnsi⟩

/-- Any subtractive strongly irreducible ideal (in the canonical sense
`Ideal.IsStronglyIrreducible`) is `k`-strongly irreducible. -/
theorem isKStronglyIrreducible_of_isStronglyIrreducible {S : Type*}
    [CommSemiring S] {I : Ideal S} [I.IsSubtractive] (hI : I.IsStronglyIrreducible) :
    IsKStronglyIrreducible I :=
  isKStronglyIrreducible_iff.mpr ⟨inferInstance, hI.ne_top, fun _ _ _ _ hAB ↦ hI.inf_le hAB⟩

/-- The unique maximal ideal `(ℚ_+[X] \ ℚ_+) ∪ {0}` of `Polynomial ℚ≥0` (`paper.tex:237`),
consisting of `0` together with all polynomials of positive degree. -/
def nnratPolyNonConstIdeal : Ideal (Polynomial ℚ≥0) where
  carrier := {f : Polynomial ℚ≥0 | f = 0 ∨ 0 < f.natDegree}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro f g hf hg
    rcases hf with rfl | hf
    · simpa using hg
    · rcases hg with rfl | hg
      · simpa using Or.inr hf
      · right
        obtain ⟨k, hk_pos, hk_ne⟩ : ∃ k : ℕ, 0 < k ∧ f.coeff k ≠ 0 := by
          refine ⟨f.natDegree, hf, ?_⟩
          exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hf)
        have hsum_ne : (f + g).coeff k ≠ 0 := by
          rw [Polynomial.coeff_add]
          intro h0
          exact hk_ne (add_eq_zero.mp h0).1
        exact lt_of_lt_of_le hk_pos (Polynomial.le_natDegree_of_ne_zero hsum_ne)
  smul_mem' := by
    intro c f hf
    rcases hf with rfl | hf
    · simp
    · by_cases hc0 : c = 0
      · subst hc0; simp
      · right
        have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
        change 0 < (c * f).natDegree
        rw [Polynomial.natDegree_mul hc0 hf0]
        exact lt_of_lt_of_le hf (Nat.le_add_left _ _)

theorem nnratPolyNonConstIdeal_def :
    (nnratPolyNonConstIdeal : Set (Polynomial ℚ≥0)) =
      {f : Polynomial ℚ≥0 | f = 0 ∨ 0 < f.natDegree} :=
  (rfl)

@[simp, grind =]
theorem mem_nnratPolyNonConstIdeal_iff {f : Polynomial ℚ≥0} :
    f ∈ nnratPolyNonConstIdeal ↔ f = 0 ∨ 0 < f.natDegree :=
  Iff.rfl

/-- Literally `ℚ_+[X] \ ℚ_+` omits `0` (`0 ∈ ℚ_+`), so `0` must be adjoined to form an ideal. -/
theorem zero_notMem_nnratPoly_diff_const :
    (0 : Polynomial ℚ≥0) ∉ (Set.univ \ Set.range (Polynomial.C : ℚ≥0 →+* Polynomial ℚ≥0)) :=
  fun h ↦ h.2 ⟨0, map_zero _⟩

/-- As a set, `nnratPolyNonConstIdeal` is `(ℚ_+[X] \ ℚ_+) ∪ {0}`. -/
theorem coe_nnratPolyNonConstIdeal_eq :
    (nnratPolyNonConstIdeal : Set (Polynomial ℚ≥0)) =
      (Set.univ \ Set.range (Polynomial.C : ℚ≥0 →+* Polynomial ℚ≥0)) ∪ {0} := by
  ext f
  simp only [SetLike.mem_coe, mem_nnratPolyNonConstIdeal_iff, Set.mem_union, Set.mem_sdiff,
    Set.mem_univ, Set.mem_range, Set.mem_singleton_iff, true_and, not_exists]
  constructor
  · rintro (rfl | hdeg)
    · exact Or.inr rfl
    · refine Or.inl fun q hq ↦ ?_
      rw [← hq, Polynomial.natDegree_C] at hdeg
      omega
  · rintro (hnc | rfl)
    · right
      by_contra! hle
      obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
      exact hnc q hq
    · exact Or.inl rfl

/-- Every polynomial outside `nnratPolyNonConstIdeal` is a nonzero constant, hence a unit. -/
theorem isUnit_of_notMem_nnratPolyNonConstIdeal {f : Polynomial ℚ≥0}
    (hf : f ∉ nnratPolyNonConstIdeal) : IsUnit f := by
  rw [mem_nnratPolyNonConstIdeal_iff, not_or, not_lt, Nat.le_zero] at hf
  obtain ⟨q, rfl⟩ := Polynomial.natDegree_eq_zero.mp hf.2
  have hq0 : q ≠ 0 := fun h0 ↦ hf.1 (by simp [h0])
  exact IsUnit.map Polynomial.C (Ne.isUnit hq0)

/-- `nnratPolyNonConstIdeal` is a maximal ideal of `ℚ_+[X]`. -/
theorem isMaximal_nnratPolyNonConstIdeal : nnratPolyNonConstIdeal.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ ?_, fun J f _ hfJ hf ↦ ?_⟩
  · rcases mem_nnratPolyNonConstIdeal_iff.mp h1 with h | h
    · exact one_ne_zero h
    · simp at h
  · exact (Ideal.eq_top_iff_one J).mp
      (Ideal.eq_top_of_isUnit_mem J hf (isUnit_of_notMem_nnratPolyNonConstIdeal hfJ))

/-- `nnratPolyNonConstIdeal` is the unique maximal ideal of `ℚ_+[X]`. -/
theorem eq_nnratPolyNonConstIdeal_of_isMaximal {M : Ideal (Polynomial ℚ≥0)} (hM : M.IsMaximal) :
    M = nnratPolyNonConstIdeal := by
  have hsub : M ≤ nnratPolyNonConstIdeal := fun f hf ↦ by
    by_contra hf_not
    exact hM.ne_top
      (Ideal.eq_top_of_isUnit_mem M hf (isUnit_of_notMem_nnratPolyNonConstIdeal hf_not))
  exact hM.eq_of_le isMaximal_nnratPolyNonConstIdeal.ne_top hsub

theorem isPrime_nnratPolyNonConstIdeal : nnratPolyNonConstIdeal.IsPrime :=
  isMaximal_nnratPolyNonConstIdeal.isPrime

theorem isRadical_nnratPolyNonConstIdeal : nnratPolyNonConstIdeal.IsRadical :=
  isPrime_nnratPolyNonConstIdeal.isRadical

theorem isStronglyIrreducible_nnratPolyNonConstIdeal :
    nnratPolyNonConstIdeal.IsStronglyIrreducible :=
  isPrime_nnratPolyNonConstIdeal.isStronglyIrreducible

/-- Remark 2.10 (`paper.tex:237`): `nnratPolyNonConstIdeal` is not subtractive (`1 + X` and `X`
belong to it, whereas `1` does not). -/
theorem not_isSubtractive_nnratPolyNonConstIdeal :
    ¬ nnratPolyNonConstIdeal.IsSubtractive := by
  intro hsub
  have hX : (Polynomial.X : Polynomial ℚ≥0) ∈ nnratPolyNonConstIdeal :=
    Or.inr (by simp)
  have h1X : (1 + Polynomial.X : Polynomial ℚ≥0) ∈ nnratPolyNonConstIdeal := by
    right
    rw [add_comm]
    simp
  have h1 : (1 : Polynomial ℚ≥0) ∈ nnratPolyNonConstIdeal :=
    hsub.mem_of_add_mem h1X hX
  rcases mem_nnratPolyNonConstIdeal_iff.mp h1 with h | h
  · exact one_ne_zero h
  · simp at h

end Remark210

/-! ### Example 3.1(1): `ℚ_+[√2]` is `k`-Ideal Simple and Not a Semifield -/

section QPlusSqrt2

/-- Example 3.1(1) (`paper.tex:309`): the subsemiring `ℚ_+[√2] ⊆ ℝ` of numbers `a + b * √2`
with `a, b ∈ ℚ≥0`. -/
def qPlusSqrt2 : Subsemiring ℝ where
  carrier := {x : ℝ | ∃ a b : ℚ≥0, x = (a : ℝ) + (b : ℝ) * √2}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    push_cast; ring
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ + 2 * (b₁ * b₂), a₁ * b₂ + b₁ * a₂, ?_⟩
    have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    push_cast
    calc ((a₁ : ℝ) + (b₁ : ℝ) * √2) * ((a₂ : ℝ) + (b₂ : ℝ) * √2)
        = (a₁ : ℝ) * a₂ + ((b₁ : ℝ) * b₂) * (√2 * √2) +
            ((a₁ : ℝ) * b₂ + (b₁ : ℝ) * a₂) * √2 := by ring
      _ = (a₁ : ℝ) * a₂ + 2 * ((b₁ : ℝ) * b₂) + ((a₁ : ℝ) * b₂ + (b₁ : ℝ) * a₂) * √2 := by
          rw [hsq]; ring

theorem qPlusSqrt2_def :
    (qPlusSqrt2 : Set ℝ) = {x : ℝ | ∃ a b : ℚ≥0, x = (a : ℝ) + (b : ℝ) * √2} :=
  (rfl)

@[simp, grind =]
theorem mem_qPlusSqrt2_iff {x : ℝ} :
    x ∈ qPlusSqrt2 ↔ ∃ a b : ℚ≥0, x = (a : ℝ) + (b : ℝ) * √2 :=
  Iff.rfl

private theorem qPlusSqrt2_norm_ne_zero {a b : ℚ≥0} (hb : b ≠ 0) :
    a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  have hr : (a : ℝ) ^ 2 = 2 * (b : ℝ) ^ 2 := by exact_mod_cast h
  have hsqrt : √2 = (a : ℝ) / (b : ℝ) := by
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hdiv : ((a : ℝ) / (b : ℝ)) ^ 2 = 2 := by
      rw [div_pow, hr]; field_simp
    have hnonneg : 0 ≤ (a : ℝ) / (b : ℝ) :=
      div_nonneg (NNRat.cast_nonneg a) (NNRat.cast_nonneg b)
    calc √2 = √(((a : ℝ) / (b : ℝ)) ^ 2) := by rw [hdiv]
      _ = (a : ℝ) / (b : ℝ) := Real.sqrt_sq hnonneg
  have hirr : Irrational √2 := irrational_sqrt_two
  rw [hsqrt] at hirr
  exact hirr ⟨(a : ℚ) / (b : ℚ), by push_cast; rfl⟩

private theorem add_sqrt2_unique {a₁ b₁ a₂ b₂ : ℚ≥0}
    (h : (a₁ : ℝ) + (b₁ : ℝ) * √2 = (a₂ : ℝ) + (b₂ : ℝ) * √2) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  by_cases hb : (b₁ : ℚ) = b₂
  · have hb' : b₁ = b₂ := by exact_mod_cast hb
    subst hb'
    have ha : (a₁ : ℝ) = a₂ := add_right_cancel h
    exact ⟨by exact_mod_cast ha, rfl⟩
  · exfalso
    have hdiv : √2 = (((((a₂ : ℚ) - (a₁ : ℚ)) / ((b₁ : ℚ) - (b₂ : ℚ)) : ℚ) : ℝ)) := by
      have hb_real : (((b₁ : ℚ) - (b₂ : ℚ) : ℚ) : ℝ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr hb
      rw [Rat.cast_div]
      apply eq_div_of_mul_eq hb_real
      push_cast
      linarith
    exact irrational_sqrt_two ⟨(((a₂ : ℚ) - (a₁ : ℚ)) / ((b₁ : ℚ) - (b₂ : ℚ))), hdiv.symm⟩

/-- Example 3.1(1) (`paper.tex:309-312`): `ℚ_+[√2]` satisfies the Sen–Adhikari criterion and
is `k`-ideal simple. -/
theorem isKSimpleSemiring_qPlusSqrt2 : IsKSimpleSemiring qPlusSqrt2 := by
  refine isKSimpleSemiring_of_add_mul_eq fun u hu ↦ ?_
  obtain ⟨a, b, hua⟩ := mem_qPlusSqrt2_iff.mp u.2
  have hsq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := fun ha0 ↦ hu (Subtype.ext (by simp [hua, ha0]))
    refine ⟨0, ⟨(a⁻¹ : ℚ≥0), a⁻¹, 0, by simp⟩, Subtype.ext ?_⟩
    have ha_real : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    simp only [Subsemiring.coe_one, Subsemiring.coe_mul, zero_mul, add_zero]
    rw [hua]
    push_cast
    simp [inv_mul_cancel₀ ha_real]
  · by_cases ha : a = 0
    · subst ha
      refine ⟨0, ⟨((2 * b)⁻¹ : ℚ≥0) * √2, 0, (2 * b)⁻¹, by simp⟩, Subtype.ext ?_⟩
      have hb_real : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      simp only [Subsemiring.coe_one, Subsemiring.coe_mul, zero_mul, add_zero]
      rw [hua]
      push_cast
      calc (1 : ℝ)
          = (2 * (b : ℝ))⁻¹ * (2 * (b : ℝ)) := (inv_mul_cancel₀ (by positivity)).symm
        _ = (2 * (b : ℝ))⁻¹ * (b : ℝ) * (√2 * √2) := by rw [hsq2]; ring
        _ = (2 * (b : ℝ))⁻¹ * √2 * (0 + (b : ℝ) * √2) := by ring
    · have hne := qPlusSqrt2_norm_ne_zero (a := a) hb
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let d : ℚ≥0 := 2 * b ^ 2 - a ^ 2
        have hd_pos : 0 < d := tsub_pos_of_lt hlt
        have hd_eq : (d : ℝ) + (a : ℝ) ^ 2 = 2 * (b : ℝ) ^ 2 := by
          exact_mod_cast tsub_add_cancel_of_le hlt.le
        let x : qPlusSqrt2 := ⟨a / d, a / d, 0, by simp⟩
        let y : qPlusSqrt2 := ⟨(b / d : ℚ≥0) * √2, 0, b / d, by simp⟩
        refine ⟨x, y, Subtype.ext ?_⟩
        have hd_real : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        simp only [Subsemiring.coe_add, Subsemiring.coe_one, Subsemiring.coe_mul, x, y]
        rw [hua]
        push_cast
        calc (1 : ℝ) + (a : ℝ) / (d : ℝ) * ((a : ℝ) + (b : ℝ) * √2)
            = ((d : ℝ) + (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) * √2) / (d : ℝ) := by
                field_simp; ring
          _ = (2 * (b : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) * √2) / (d : ℝ) := by rw [hd_eq]
          _ = ((b : ℝ) ^ 2 * (√2 * √2) + (a : ℝ) * (b : ℝ) * √2) / (d : ℝ) := by rw [hsq2]; ring
          _ = (b : ℝ) / (d : ℝ) * √2 * ((a : ℝ) + (b : ℝ) * √2) := by field_simp; ring
      · let d : ℚ≥0 := a ^ 2 - 2 * b ^ 2
        have hd_pos : 0 < d := tsub_pos_of_lt hgt
        have hd_eq : (d : ℝ) + 2 * (b : ℝ) ^ 2 = (a : ℝ) ^ 2 := by
          exact_mod_cast tsub_add_cancel_of_le hgt.le
        let x : qPlusSqrt2 := ⟨(b / d : ℚ≥0) * √2, 0, b / d, by simp⟩
        let y : qPlusSqrt2 := ⟨a / d, a / d, 0, by simp⟩
        refine ⟨x, y, Subtype.ext ?_⟩
        have hd_real : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        simp only [Subsemiring.coe_add, Subsemiring.coe_one, Subsemiring.coe_mul, x, y]
        rw [hua]
        push_cast
        calc (1 : ℝ) + (b : ℝ) / (d : ℝ) * √2 * ((a : ℝ) + (b : ℝ) * √2)
            = ((d : ℝ) + (b : ℝ) ^ 2 * (√2 * √2) + (a : ℝ) * (b : ℝ) * √2) / (d : ℝ) := by
                field_simp; ring
          _ = ((d : ℝ) + 2 * (b : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) * √2) / (d : ℝ) := by
                rw [hsq2]; ring
          _ = ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) * √2) / (d : ℝ) := by rw [hd_eq]
          _ = (a : ℝ) / (d : ℝ) * ((a : ℝ) + (b : ℝ) * √2) := by field_simp

/-- `ℚ_+[√2]` is not a semifield: `1 + √2 ≠ 0` has no multiplicative inverse in `ℚ_+[√2]`. -/
theorem exists_ne_zero_not_isUnit_qPlusSqrt2 :
    ∃ x : qPlusSqrt2, x ≠ 0 ∧ ¬ IsUnit x := by
  let x : qPlusSqrt2 := ⟨1 + √2, 1, 1, by simp⟩
  refine ⟨x, fun h0 ↦ ?_, fun ⟨⟨u, v, huv, _⟩, hu⟩ ↦ ?_⟩
  · have hx0 : (1 : ℝ) + √2 = 0 := congrArg Subtype.val h0
    have hs : 0 ≤ √2 := Real.sqrt_nonneg 2
    linarith
  · obtain ⟨a, b, hveq⟩ := mem_qPlusSqrt2_iff.mp v.2
    have hux : (u : ℝ) = 1 + √2 := congrArg (fun z : qPlusSqrt2 ↦ (z : ℝ)) hu
    have hmul : ((1 : ℝ) + √2) * ((a : ℝ) + (b : ℝ) * √2) = 1 := by
      have h := congrArg (fun z : qPlusSqrt2 ↦ (z : ℝ)) huv
      simp only [Subsemiring.coe_mul, Subsemiring.coe_one] at h
      rw [hux, hveq] at h
      exact h
    have hsq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have hnorm : ((a : ℝ) + 2 * (b : ℝ)) + ((a : ℝ) + (b : ℝ)) * √2 = (1 : ℝ) + 0 * √2 := by
      calc ((a : ℝ) + 2 * (b : ℝ)) + ((a : ℝ) + (b : ℝ)) * √2
          = (a : ℝ) + (b : ℝ) * (√2 * √2) + ((a : ℝ) + (b : ℝ)) * √2 := by
              rw [hsq2]; ring
        _ = ((1 : ℝ) + √2) * ((a : ℝ) + (b : ℝ) * √2) := by ring
        _ = (1 : ℝ) + 0 * √2 := by rw [hmul]; ring
    have hnorm' : ((a + 2 * b : ℚ≥0) : ℝ) + ((a + b : ℚ≥0) : ℝ) * √2 =
        ((1 : ℚ≥0) : ℝ) + ((0 : ℚ≥0) : ℝ) * √2 := by
      push_cast; exact hnorm
    have hab := (add_sqrt2_unique hnorm').2
    have ha0 : a = 0 := (add_eq_zero.mp hab).1
    have hb0 : b = 0 := (add_eq_zero.mp hab).2
    have h1 : a + 2 * b = 1 := (add_sqrt2_unique hnorm').1
    simp [ha0, hb0] at h1

end QPlusSqrt2

/-! ### Example 3.3(3)–(4) and Remark 3.4: Continuous and Measurable Function Semirings -/

section FunctionSemirings

open scoped NNReal

/-- Every discrete topological space is an `F`-space (`TopologicalSpace.IsFSpace`). -/
theorem isFSpace_of_discreteTopology (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    TopologicalSpace.IsFSpace X := by
  classical
  rw [TopologicalSpace.isFSpace_iff, IsBezout.iff_span_pair_isPrincipal]
  intro f g
  let d : C(X, ℝ) := ⟨fun x ↦ |f x| + |g x|, continuous_of_discreteTopology⟩
  let u : C(X, ℝ) := ⟨fun x ↦ if d x = 0 then 0 else f x / d x, continuous_of_discreteTopology⟩
  let v : C(X, ℝ) := ⟨fun x ↦ if d x = 0 then 0 else g x / d x, continuous_of_discreteTopology⟩
  let a : C(X, ℝ) := ⟨fun x ↦ if 0 ≤ f x then 1 else -1, continuous_of_discreteTopology⟩
  let b : C(X, ℝ) := ⟨fun x ↦ if 0 ≤ g x then 1 else -1, continuous_of_discreteTopology⟩
  have hdu : f = d * u := by
    ext x
    simp only [ContinuousMap.mul_apply, d, u, ContinuousMap.coe_mk]
    split_ifs with hd
    · have hf0 : f x = 0 :=
        abs_eq_zero.mp ((add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp hd).1
      rw [hd, zero_mul, hf0]
    · rw [mul_div_cancel₀ _ hd]
  have hdv : g = d * v := by
    ext x
    simp only [ContinuousMap.mul_apply, d, v, ContinuousMap.coe_mk]
    split_ifs with hd
    · have hg0 : g x = 0 :=
        abs_eq_zero.mp ((add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp hd).2
      rw [hd, zero_mul, hg0]
    · rw [mul_div_cancel₀ _ hd]
  have hdab : a * f + b * g = d := by
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, a, b, d, ContinuousMap.coe_mk]
    have haf : (if 0 ≤ f x then (1 : ℝ) else -1) * f x = |f x| := by
      split_ifs with hf
      · rw [one_mul, abs_of_nonneg hf]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hf)]
    have hbg : (if 0 ≤ g x then (1 : ℝ) else -1) * g x = |g x| := by
      split_ifs with hg
      · rw [one_mul, abs_of_nonneg hg]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hg)]
    rw [haf, hbg]
  refine ⟨⟨d, le_antisymm ?_ ?_⟩⟩
  · refine Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨?_, ?_⟩)
    · exact Ideal.mem_span_singleton.mpr ⟨u, hdu⟩
    · exact Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr ⟨v, hdv⟩)
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_pair.mpr ⟨a, b, hdab⟩))

/-- Pointwise addition on `C(X, ℝ≥0)` is additively cancellative (`paper.tex:335`). -/
theorem isCancelAdd_continuousMap_nnreal (X : Type*) [TopologicalSpace X] :
    IsCancelAdd C(X, ℝ≥0) where
  add_left_cancel _ _ _ h := ContinuousMap.ext fun x ↦
    add_left_cancel (congrArg (fun f : C(X, ℝ≥0) ↦ f x) h)
  add_right_cancel _ _ _ h := ContinuousMap.ext fun x ↦
    add_right_cancel (congrArg (fun f : C(X, ℝ≥0) ↦ f x) h)

/-- Example 3.3(3) (`paper.tex:329`): for any `F`-space `X`, `C(X, ℝ≥0)` is left subtractive
(a `k`-semiring). -/
theorem isLeftSubtractive_continuousMap_nnreal {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.IsFSpace X] : Semiring.IsLeftSubtractive C(X, ℝ≥0) where
  isSubtractive I := by
    rw [Ideal.isSubtractive_iff]
    intro f g hfg _
    let fR : C(X, ℝ) := ⟨fun x ↦ (f x : ℝ), NNReal.continuous_coe.comp f.continuous⟩
    let gR : C(X, ℝ) := ⟨fun x ↦ (g x : ℝ), NNReal.continuous_coe.comp g.continuous⟩
    obtain ⟨d, hd⟩ := IsBezout.span_pair_isPrincipal fR gR
    change Ideal.span {fR, gR} = Ideal.span {d} at hd
    have hf_mem : fR ∈ Ideal.span {d} := hd ▸ Ideal.subset_span (Set.mem_insert _ _)
    have hg_mem : gR ∈ Ideal.span {d} := hd ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hd_mem : d ∈ Ideal.span {fR, gR} := hd.symm ▸ Ideal.subset_span rfl
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hf_mem
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hg_mem
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hd_mem
    let D : C(X, ℝ) :=
      ⟨fun x ↦ max (|u x| + |v x|) (1 / (|a x| + |b x| + 1)),
        (u.continuous.abs.add v.continuous.abs).max
          (continuous_const.div ((a.continuous.abs.add b.continuous.abs).add continuous_const)
            fun _ ↦ by positivity)⟩
    have hD_pos : ∀ x : X, 0 < D x := fun x ↦
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    let Q : C(X, ℝ≥0) :=
      ⟨fun x ↦ ⟨|u x| / D x, div_nonneg (abs_nonneg _) (hD_pos x).le⟩,
        (u.continuous.abs.div D.continuous fun x ↦ (hD_pos x).ne').subtype_mk _⟩
    have hmul : Q * (f + g) = f := by
      ext1 x
      apply Subtype.ext
      change (Q x : ℝ) * ((f x : ℝ) + (g x : ℝ)) = (f x : ℝ)
      have hQ_val : (Q x : ℝ) = |u x| / D x := rfl
      rw [hQ_val]
      by_cases hfg0 : (f x : ℝ) + (g x : ℝ) = 0
      · have hf0 : (f x : ℝ) = 0 :=
          le_antisymm (by linarith [NNReal.coe_nonneg (g x)]) (NNReal.coe_nonneg (f x))
        rw [hfg0, mul_zero, hf0]
      · have hfu : fR x = d x * u x := DFunLike.congr_fun hu x
        have hgv : gR x = d x * v x := DFunLike.congr_fun hv x
        have hdab : a x * fR x + b x * gR x = d x := DFunLike.congr_fun hab x
        have hsum : d x * (u x + v x) = (f x : ℝ) + (g x : ℝ) := by
          change d x * (u x + v x) = fR x + gR x
          rw [mul_add, ← hfu, ← hgv]
        have hdx_ne : d x ≠ 0 := fun hd0 ↦ hfg0 (by rw [← hsum, hd0, zero_mul])
        have h_one : a x * u x + b x * v x = 1 := by
          apply mul_left_cancel₀ hdx_ne
          calc d x * (a x * u x + b x * v x)
              = a x * (d x * u x) + b x * (d x * v x) := by ring
            _ = a x * fR x + b x * gR x := by rw [← hfu, ← hgv]
            _ = d x := hdab
            _ = d x * 1 := (mul_one _).symm
        have hle_uv : 1 / (|a x| + |b x| + 1) ≤ |u x| + |v x| := by
          have hab_pos : 0 < |a x| + |b x| + 1 := by positivity
          rw [div_le_iff₀ hab_pos]
          have h1 : (1 : ℝ) ≤ |a x| * |u x| + |b x| * |v x| := by
            calc (1 : ℝ) = |a x * u x + b x * v x| := by rw [h_one, abs_one]
              _ ≤ |a x * u x| + |b x * v x| := abs_add_le _ _
              _ = |a x| * |u x| + |b x| * |v x| := by rw [abs_mul, abs_mul]
          have h2 : |a x| * |u x| + |b x| * |v x| ≤ (|u x| + |v x|) * (|a x| + |b x| + 1) := by
            nlinarith [abs_nonneg (a x), abs_nonneg (b x), abs_nonneg (u x), abs_nonneg (v x)]
          exact h1.trans h2
        have hDx : D x = |u x| + |v x| := max_eq_left hle_uv
        have hud : |u x| * |d x| = (f x : ℝ) := by
          calc |u x| * |d x| = |d x * u x| := by rw [← abs_mul, mul_comm]
            _ = |fR x| := by rw [← hfu]
            _ = (f x : ℝ) := abs_of_nonneg (NNReal.coe_nonneg (f x))
        have hvd : |v x| * |d x| = (g x : ℝ) := by
          calc |v x| * |d x| = |d x * v x| := by rw [← abs_mul, mul_comm]
            _ = |gR x| := by rw [← hgv]
            _ = (g x : ℝ) := abs_of_nonneg (NNReal.coe_nonneg (g x))
        have huvd : (|u x| + |v x|) * |d x| = (f x : ℝ) + (g x : ℝ) := by
          rw [add_mul, hud, hvd]
        have huv_ne : |u x| + |v x| ≠ 0 := fun h0 ↦ hfg0 (by rw [← huvd, h0, zero_mul])
        rw [hDx]
        calc (|u x| / (|u x| + |v x|)) * ((f x : ℝ) + (g x : ℝ))
            = (|u x| / (|u x| + |v x|)) * ((|u x| + |v x|) * |d x|) := by rw [huvd]
          _ = |u x| * |d x| := by rw [← mul_assoc, div_mul_cancel₀ _ huv_ne]
          _ = (f x : ℝ) := hud
    exact hmul ▸ I.mul_mem_left Q hfg

/-- Example 3.3(4) (`paper.tex:330`): the subsemiring of measurable functions `X → ℝ≥0` over a
measurable space `X`. -/
def MeasurableNNRealFun (X : Type*) [MeasurableSpace X] : Subsemiring (X → ℝ≥0) where
  carrier := {f : X → ℝ≥0 | Measurable f}
  zero_mem' := measurable_const
  one_mem' := measurable_const
  add_mem' hf hg := hf.add hg
  mul_mem' hf hg := hf.mul hg

theorem measurableNNRealFun_def (X : Type*) [MeasurableSpace X] :
    (MeasurableNNRealFun X : Set (X → ℝ≥0)) = {f : X → ℝ≥0 | Measurable f} :=
  (rfl)

@[simp, grind =]
theorem mem_measurableNNRealFun_iff {X : Type*} [MeasurableSpace X] {f : X → ℝ≥0} :
    f ∈ MeasurableNNRealFun X ↔ Measurable f :=
  Iff.rfl

/-- Pointwise addition on `MeasurableNNRealFun X` is additively cancellative (`paper.tex:335`). -/
theorem isCancelAdd_measurableNNRealFun (X : Type*) [MeasurableSpace X] :
    IsCancelAdd (MeasurableNNRealFun X) where
  add_left_cancel _ _ _ h := Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  add_right_cancel _ _ _ h := Subtype.ext (add_right_cancel (congrArg Subtype.val h))

/-- Example 3.3(4) (`paper.tex:330`): for any measurable space `X`, `MeasurableNNRealFun X` is
left subtractive (a `k`-semiring). -/
theorem isLeftSubtractive_measurableNNRealFun (X : Type*) [MeasurableSpace X] :
    Semiring.IsLeftSubtractive (MeasurableNNRealFun X) where
  isSubtractive I := by
    rw [Ideal.isSubtractive_iff]
    intro f g hfg _
    let q : MeasurableNNRealFun X :=
      ⟨fun x ↦ f.1 x / (f.1 x + g.1 x), f.2.div (f.2.add g.2)⟩
    have hmul : q * (f + g) = f := by
      refine Subtype.ext (funext fun x ↦ ?_)
      change (f.1 x / (f.1 x + g.1 x)) * (f.1 x + g.1 x) = f.1 x
      by_cases hx : f.1 x + g.1 x = 0
      · have hf0 : f.1 x = 0 := (add_eq_zero.mp hx).1
        rw [hx, mul_zero, hf0]
      · exact div_mul_cancel₀ _ hx
    exact hmul ▸ I.mul_mem_left q hfg

/-- Remark 3.4 (`paper.tex:334-336`): `ℝ` is a Tychonoff space, `C(ℝ, ℝ≥0)` is additively
cancellative, yet not every ideal of `C(ℝ, ℝ≥0)` is subtractive (`⟨u + v, v⟩` for `u(x) = max x 0`,
`v(x) = max (-x) 0` contains `u + v` and `v` but not `u`). -/
theorem real_t35Space_isCancelAdd_not_isLeftSubtractive :
    T35Space ℝ ∧ IsCancelAdd C(ℝ, ℝ≥0) ∧ ¬ Semiring.IsLeftSubtractive C(ℝ, ℝ≥0) := by
  refine ⟨inferInstance, isCancelAdd_continuousMap_nnreal ℝ, fun hK ↦ ?_⟩
  let _ : Semiring.IsLeftSubtractive C(ℝ, ℝ≥0) := hK
  let u : C(ℝ, ℝ≥0) := ⟨fun x ↦ Real.toNNReal x, continuous_real_toNNReal⟩
  let v : C(ℝ, ℝ≥0) := ⟨fun x ↦ Real.toNNReal (-x), continuous_real_toNNReal.comp continuous_neg⟩
  let I : Ideal C(ℝ, ℝ≥0) := Ideal.span ({u + v, v} : Set C(ℝ, ℝ≥0))
  have huv : u + v ∈ I := Ideal.subset_span (Or.inl rfl)
  have hv : v ∈ I := Ideal.subset_span (Or.inr rfl)
  have hu : u ∈ I := Ideal.mem_of_add_mem_right huv hv
  dsimp only [I] at hu
  rw [Submodule.mem_span_pair] at hu
  obtain ⟨a, b, hab⟩ := hu
  have ha_neg : ∀ x : ℝ, x < 0 → a x = 0 := fun x hx ↦ by
    have hev := congrArg (fun f : C(ℝ, ℝ≥0) ↦ f x) hab
    have hu0 : u x = 0 := Real.toNNReal_of_nonpos hx.le
    have hvpos : 0 < v x := Real.toNNReal_pos.mpr (neg_pos.mpr hx)
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, smul_eq_mul, hu0] at hev
    have hmul0 : (a x + b x) * v x = 0 := by
      calc (a x + b x) * v x = a x * (0 + v x) + b x * v x := by ring
        _ = 0 := hev
    exact (add_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hvpos.ne')).1
  have ha_pos : ∀ x : ℝ, 0 < x → a x = 1 := fun x hx ↦ by
    have hev := congrArg (fun f : C(ℝ, ℝ≥0) ↦ f x) hab
    have hv0 : v x = 0 := Real.toNNReal_of_nonpos (neg_nonpos.mpr hx.le)
    have hupos : 0 < u x := Real.toNNReal_pos.mpr hx
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, smul_eq_mul, hv0, add_zero,
      mul_zero] at hev
    have hmul : a x * u x = 1 * u x := by simpa only [one_mul] using hev
    exact mul_right_cancel₀ hupos.ne' hmul
  have ht0 : Filter.Tendsto a (nhdsWithin (0 : ℝ) (Set.Iio 0)) (nhds (0 : ℝ≥0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (ha_neg x hx).symm
  have ht1 : Filter.Tendsto a (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 : ℝ≥0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (ha_pos x hx).symm
  have ha0_eq : a 0 = 0 :=
    tendsto_nhds_unique (a.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht0
  have ha0_one : a 0 = 1 :=
    tendsto_nhds_unique (a.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht1
  exact zero_ne_one (ha0_eq.symm.trans ha0_one)

/-- `Fin 2` is a nontrivial Tychonoff `F`-space for which `C(Fin 2, ℝ≥0)` is a cancellative
left subtractive semiring (`k`-semiring). -/
theorem t35Space_fin_two_and_isLeftSubtractive :
    T35Space (Fin 2) ∧ TopologicalSpace.IsFSpace (Fin 2) ∧ IsCancelAdd C(Fin 2, ℝ≥0) ∧
      Semiring.IsLeftSubtractive C(Fin 2, ℝ≥0) :=
  let hF : TopologicalSpace.IsFSpace (Fin 2) := isFSpace_of_discreteTopology (Fin 2)
  ⟨inferInstance, hF, isCancelAdd_continuousMap_nnreal (Fin 2),
    isLeftSubtractive_continuousMap_nnreal⟩

/-- Refutation of the universal Tychonoff quantifier in Remark 3.4 (`paper.tex:335`): it is false
that `C(X, ℝ≥0)` fails to be left subtractive (`k`-semiring) for every Tychonoff space `X`. -/
theorem not_forall_t35Space_not_isLeftSubtractive :
    ¬ (∀ (X : Type) [TopologicalSpace X],
      T35Space X → ¬ Semiring.IsLeftSubtractive C(X, ℝ≥0)) := fun h ↦
  h (Fin 2) t35Space_fin_two_and_isLeftSubtractive.1
    t35Space_fin_two_and_isLeftSubtractive.2.2.2

end FunctionSemirings

end Papers.arxiv_2601_02120
