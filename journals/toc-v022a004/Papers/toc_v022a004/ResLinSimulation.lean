module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev ®, "A Lower Bound for
   Polynomial Calculus with Extension Rule", toc-v022a004, DOI:
   https://doi.org/10.4086/toc.2026.v022a004. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.toc_v022a004.CramerNormalization
public import Papers.toc_v022a004.Defs
public import Papers.toc_v022a004.RationalReduction

import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Simulation of `Res-Lin` in `ΣΠΣ-PC_ℚ^√` and Lower Bounds for `Res-Lin`

This module formalizes Section 4.1 (Theorem 4.7, Corollary 4.8, Theorem 4.9) and Corollary 1.2
of Yaroslav Alekseev, *"A Lower Bound for Polynomial Calculus with Extension Rule"*, Theory of
Computing, Vol. 22, Article 4 (2026), `doi:10.4086/toc.2026.v022a004`.

## Main results

* `Papers.toc_v022a004.exists_pc_mul_varList`: multiplying a derived polynomial by a list of
  variables in `PC` / `PC√` with exact size accounting.
* `Papers.toc_v022a004.theorem_4_7_resLin_rat_to_pcSqrt` and
  `Papers.toc_v022a004.theorem_4_7_resLin_int_to_pcSqrt`: polynomial-size simulation of
  `Res-Lin_ℚ` and `Res-Lin_ℤ` derivations in `PC_ℚ^√` with affine extension axioms (Theorem 4.7).
* `Papers.toc_v022a004.corollary_4_8_resLin_rat_refutation_to_sigmaPiSigmaPCSqrt` and
  `Papers.toc_v022a004.corollary_4_8_resLin_int_refutation_to_sigmaPiSigmaPCSqrt`:
  polynomial-size simulation of `Res-Lin` refutations in `ΣΠΣ-PC_ℚ^√` (Corollary 4.8).
* `Papers.toc_v022a004.corollary_1_2_resLin_rat_bvp_lower_bound` and
  `Papers.toc_v022a004.theorem_4_9_resLin_int_bvp_lower_bound`: `2^Ω(n)` size lower bounds for
  `Res-Lin_ℚ` and `Res-Lin_ℤ` refutations of `BVP_n` (Corollary 1.2 and Theorem 4.9).
-/

public section

namespace Papers.toc_v022a004

open MvPolynomial

/-! ### Bit-size bounds for arithmetic and polynomial operations -/

theorem ratSize_add_le (a b : ℚ) : ratSize (a + b) ≤ 2 * (ratSize a + ratSize b) + 5 := by
  let P : ℤ := a.num * (b.den : ℤ) + b.num * (a.den : ℤ)
  let Q : ℤ := (a.den : ℤ) * (b.den : ℤ)
  have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
  have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_pos.ne'
  have hQne : Q ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr a.den_pos.ne')
    (Int.natCast_ne_zero.mpr b.den_pos.ne')
  have heq : a + b = (P : ℚ) / (Q : ℚ) := by
    simp only [P, Q, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    field_simp [had, hbd]
  obtain ⟨hP, hQ⟩ := rat_num_den_le_of_eq_div hQne heq
  have hPabs : P.natAbs ≤ 2 ^ (ratSize a + ratSize b + 1) := by
    have h1 : a.num.natAbs * b.den ≤ 2 ^ (ratSize a + ratSize b) := by
      rw [pow_add]
      exact Nat.mul_le_mul (num_natAbs_le_two_pow_ratSize a) (den_le_two_pow_ratSize b)
    have h2 : b.num.natAbs * a.den ≤ 2 ^ (ratSize a + ratSize b) := by
      rw [pow_add, mul_comm (2 ^ ratSize a)]
      exact Nat.mul_le_mul (num_natAbs_le_two_pow_ratSize b) (den_le_two_pow_ratSize a)
    calc P.natAbs
        ≤ (a.num * (b.den : ℤ)).natAbs + (b.num * (a.den : ℤ)).natAbs := Int.natAbs_add_le _ _
      _ = a.num.natAbs * b.den + b.num.natAbs * a.den := by simp [Int.natAbs_mul]
      _ ≤ 2 ^ (ratSize a + ratSize b) + 2 ^ (ratSize a + ratSize b) := Nat.add_le_add h1 h2
      _ = 2 ^ (ratSize a + ratSize b + 1) := by rw [pow_succ]; ring
  have hQabs : Q.natAbs ≤ 2 ^ (ratSize a + ratSize b + 1) := by
    calc Q.natAbs = a.den * b.den := by simp [Q, Int.natAbs_mul]
      _ ≤ 2 ^ ratSize a * 2 ^ ratSize b :=
          Nat.mul_le_mul (den_le_two_pow_ratSize a) (den_le_two_pow_ratSize b)
      _ = 2 ^ (ratSize a + ratSize b) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (ratSize a + ratSize b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsz := ratSize_le_of_le_two_pow (hP.trans hPabs) (hQ.trans hQabs)
  omega

theorem ratSize_sub_le (a b : ℚ) : ratSize (a - b) ≤ 2 * (ratSize a + ratSize b) + 5 := by
  rw [sub_eq_add_neg]
  simpa [ratSize_neg] using ratSize_add_le a (-b)

theorem ratSize_mul_le (a b : ℚ) : ratSize (a * b) ≤ 2 * (ratSize a + ratSize b) + 3 := by
  let P : ℤ := a.num * b.num
  let Q : ℤ := (a.den : ℤ) * (b.den : ℤ)
  have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
  have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_pos.ne'
  have hQne : Q ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr a.den_pos.ne')
    (Int.natCast_ne_zero.mpr b.den_pos.ne')
  have heq : a * b = (P : ℚ) / (Q : ℚ) := by
    simp only [P, Q, Int.cast_mul, Int.cast_natCast]
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    field_simp [had, hbd]
  obtain ⟨hP, hQ⟩ := rat_num_den_le_of_eq_div hQne heq
  have hPabs : P.natAbs ≤ 2 ^ (ratSize a + ratSize b) := by
    calc P.natAbs = a.num.natAbs * b.num.natAbs := by simp [P, Int.natAbs_mul]
      _ ≤ 2 ^ ratSize a * 2 ^ ratSize b :=
          Nat.mul_le_mul (num_natAbs_le_two_pow_ratSize a) (num_natAbs_le_two_pow_ratSize b)
      _ = 2 ^ (ratSize a + ratSize b) := (pow_add _ _ _).symm
  have hQabs : Q.natAbs ≤ 2 ^ (ratSize a + ratSize b) := by
    calc Q.natAbs = a.den * b.den := by simp [Q, Int.natAbs_mul]
      _ ≤ 2 ^ ratSize a * 2 ^ ratSize b :=
          Nat.mul_le_mul (den_le_two_pow_ratSize a) (den_le_two_pow_ratSize b)
      _ = 2 ^ (ratSize a + ratSize b) := (pow_add _ _ _).symm
  exact ratSize_le_of_le_two_pow (hP.trans hPabs) (hQ.trans hQabs)

@[simp] theorem ratPolySize_one {V : Type*} : ratPolySize (1 : MvPolynomial V ℚ) = 3 := by
  have h : (1 : MvPolynomial V ℚ) = C (1 : ℚ) := by simp
  rw [h, ratPolySize_C one_ne_zero]
  decide

@[simp] theorem ratPolySize_X {V : Type*} (v : V) :
    ratPolySize (X v : MvPolynomial V ℚ) = 3 := by
  have h : (X v : MvPolynomial V ℚ) = X v * 1 := by simp
  rw [h, ratPolySize_mul_X, ratPolySize_one]

@[simp] theorem ratPolySize_neg {V : Type*} (p : MvPolynomial V ℚ) :
    ratPolySize (-p) = ratPolySize p := by
  by_cases hp : p = 0
  · simp [hp]
  · have hneg : -p ≠ 0 := neg_ne_zero.mpr hp
    rw [ratPolySize_eq_sum hneg, ratPolySize_eq_sum hp, MvPolynomial.support_neg]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [ratSize_neg]

theorem card_support_le_ratPolySize {V : Type*} (p : MvPolynomial V ℚ) :
    p.support.card ≤ ratPolySize p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [ratPolySize_eq_sum hp]
    calc p.support.card = ∑ _m ∈ p.support, 1 := by simp
      _ ≤ ∑ m ∈ p.support, ratSize (p.coeff m) :=
          Finset.sum_le_sum fun m _ => one_le_ratSize _

theorem ratPolySize_C_mul_le {V : Type*} (a : ℚ) (p : MvPolynomial V ℚ) :
    ratPolySize (C a * p) ≤ (2 * ratSize a + 5) * ratPolySize p := by
  by_cases hap : C a * p = 0
  · rw [hap, ratPolySize_zero]
    have h1 := one_le_ratPolySize p
    have h2 := one_le_ratSize a
    nlinarith
  · have hp : p ≠ 0 := fun h => hap (by simp [h])
    rw [ratPolySize_eq_sum hap]
    have hsub : (C a * p).support ⊆ p.support := by
      intro m hm
      rw [mem_support_iff, coeff_C_mul] at hm
      exact mem_support_iff.mpr fun h0 => hm (by simp [h0])
    have h1 : ∑ m ∈ (C a * p).support, ratSize ((C a * p).coeff m) =
        ∑ m ∈ (C a * p).support, ratSize (a * p.coeff m) :=
      Finset.sum_congr rfl fun m _ => congrArg ratSize (coeff_C_mul m a p)
    have h2 : ∑ m ∈ (C a * p).support, ratSize (a * p.coeff m) ≤
        ∑ m ∈ p.support, ratSize (a * p.coeff m) :=
      Finset.sum_le_sum_of_subset (f := fun m => ratSize (a * p.coeff m)) hsub
    have h3 : ∑ m ∈ p.support, ratSize (a * p.coeff m) ≤
        ∑ m ∈ p.support, (2 * (ratSize a + ratSize (p.coeff m)) + 3) :=
      Finset.sum_le_sum fun m _ => ratSize_mul_le a (p.coeff m)
    have h4 : ∑ m ∈ p.support, (2 * (ratSize a + ratSize (p.coeff m)) + 3) =
        (2 * ratSize a + 3) * p.support.card + 2 * ∑ m ∈ p.support, ratSize (p.coeff m) := by
      have hsplit : ∀ m, 2 * (ratSize a + ratSize (p.coeff m)) + 3 =
          (2 * ratSize a + 3) + 2 * ratSize (p.coeff m) := fun m => by ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm p.support.card,
        ← Finset.mul_sum]
    have h5 : (2 * ratSize a + 3) * p.support.card ≤ (2 * ratSize a + 3) * ratPolySize p :=
      Nat.mul_le_mul_left _ (card_support_le_ratPolySize p)
    have h6 : ∑ m ∈ p.support, ratSize (p.coeff m) = ratPolySize p := (ratPolySize_eq_sum hp).symm
    have h7 : (2 * ratSize a + 3) * ratPolySize p + 2 * ratPolySize p =
        (2 * ratSize a + 5) * ratPolySize p := by ring
    omega

theorem ratPolySize_add_le {V : Type*} (p q : MvPolynomial V ℚ) :
    ratPolySize (p + q) ≤ 7 * (ratPolySize p + ratPolySize q) := by
  classical
  by_cases hpq : p + q = 0
  · rw [hpq, ratPolySize_zero]
    have := one_le_ratPolySize p
    omega
  · rw [ratPolySize_eq_sum hpq]
    have hsub : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    have hterm : ∀ m ∈ p.support ∪ q.support,
        ratSize ((p + q).coeff m) ≤
          (if m ∈ p.support then 7 * ratSize (p.coeff m) else 0) +
          (if m ∈ q.support then 7 * ratSize (q.coeff m) else 0) := by
      intro m hm
      have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by simp
      rw [hadd]
      by_cases hmp : m ∈ p.support <;> by_cases hmq : m ∈ q.support
      · simp only [hmp, hmq, ↓reduceIte]
        have h := ratSize_add_le (p.coeff m) (q.coeff m)
        have h1 := one_le_ratSize (p.coeff m)
        omega
      · have hq0 : q.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hmq
        simp only [hmp, hmq, ↓reduceIte, hq0, add_zero]
        omega
      · have hp0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hmp
        simp only [hmp, hmq, ↓reduceIte, hp0, zero_add]
        omega
      · exfalso; rcases Finset.mem_union.mp hm with h | h <;> contradiction
    calc ∑ m ∈ (p + q).support, ratSize ((p + q).coeff m)
        ≤ ∑ m ∈ p.support ∪ q.support, ratSize ((p + q).coeff m) := Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ m ∈ p.support ∪ q.support,
            ((if m ∈ p.support then 7 * ratSize (p.coeff m) else 0) +
             (if m ∈ q.support then 7 * ratSize (q.coeff m) else 0)) :=
          Finset.sum_le_sum hterm
      _ = (∑ m ∈ p.support, 7 * ratSize (p.coeff m)) +
          (∑ m ∈ q.support, 7 * ratSize (q.coeff m)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
          congr 1
          · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_union]; tauto
          · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      _ = 7 * (∑ m ∈ p.support, ratSize (p.coeff m)) +
          7 * (∑ m ∈ q.support, ratSize (q.coeff m)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 7 * ratPolySize p + 7 * ratPolySize q := by
          have hp_le : ∑ m ∈ p.support, ratSize (p.coeff m) ≤ ratPolySize p := by
            by_cases hp : p = 0
            · simp [hp]
            · rw [ratPolySize_eq_sum hp]
          have hq_le : ∑ m ∈ q.support, ratSize (q.coeff m) ≤ ratPolySize q := by
            by_cases hq : q = 0
            · simp [hq]
            · rw [ratPolySize_eq_sum hq]
          omega
      _ = 7 * (ratPolySize p + ratPolySize q) := by ring

theorem ratPolySize_sub_le {V : Type*} (p q : MvPolynomial V ℚ) :
    ratPolySize (p - q) ≤ 7 * (ratPolySize p + ratPolySize q) := by
  rw [sub_eq_add_neg]
  simpa [ratPolySize_neg] using ratPolySize_add_le p (-q)

theorem ratPolySize_rename {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (p : MvPolynomial V ℚ) : ratPolySize (rename f p) = ratPolySize p := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  · have hfp : rename f p ≠ 0 := fun h => hp (MvPolynomial.rename_injective f hf (by simpa using h))
    have hsupp : (rename f p).support = p.support.image (Finsupp.mapDomain f) := by
      ext s
      simp only [mem_support_iff, Finset.mem_image]
      constructor
      · intro hs
        have hex : ∃ m ∈ p.support, Finsupp.mapDomain f m = s := by
          by_contra hno
          push Not at hno
          apply hs
          conv_lhs => rw [MvPolynomial.as_sum p]
          rw [map_sum, coeff_sum]
          refine Finset.sum_eq_zero fun m hm => ?_
          rw [rename_monomial, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h (hno m hm))]
        obtain ⟨m, hm, rfl⟩ := hex
        exact ⟨m, mem_support_iff.mp hm, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        rw [coeff_rename_mapDomain f hf]
        exact hm
    rw [ratPolySize_eq_sum hfp, ratPolySize_eq_sum hp, hsupp,
      Finset.sum_image (fun a _ b _ hab => Finsupp.mapDomain_injective hf hab)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_rename_mapDomain f hf]

theorem ratPolySize_clauseProd {n m : ℕ} (idx : LinearEq n ℚ → Fin m) (D : LinearDisj n ℚ) :
    ratPolySize (clauseProd idx D) = 3 := by
  induction D with
  | nil => simp
  | cons L D ih => rw [clauseProd_cons, ratPolySize_mul_X, ih]

theorem ratPolySize_linearEq_toPoly_le {n : ℕ} (L : LinearEq n ℚ) :
    ratPolySize L.toPoly ≤ L.ratSize := by
  classical
  by_cases hL : L.toPoly = 0
  · rw [hL, ratPolySize_zero]
    have := L.n_add_one_le_ratSize
    omega
  · rw [ratPolySize_eq_sum hL, LinearEq.ratSize_eq]
    let S : Finset (Fin n →₀ ℕ) := insert 0 (Finset.univ.image fun i : Fin n => Finsupp.single i 1)
    have hsub : L.toPoly.support ⊆ S := by
      intro m hm
      rw [mem_support_iff, LinearEq.toPoly_eq, coeff_sub, coeff_sum] at hm
      by_cases hm0 : m = 0
      · subst hm0; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
        have hc0 : (C L.rhs : MvPolynomial (Fin n) ℚ).coeff m = 0 := by
          rw [coeff_C, ite_eq_right_iff.mpr (fun h => absurd h.symm hm0)]
        rw [hc0, sub_zero] at hm
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        refine ⟨i, Finset.mem_univ i, ?_⟩
        rw [coeff_C_mul, coeff_X] at hi
        by_contra hne
        simp [hne] at hi
    have h0_not : (0 : Fin n →₀ ℕ) ∉ Finset.univ.image (fun i : Fin n => Finsupp.single i 1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have := congrArg (fun f : Fin n →₀ ℕ => f i) hi
      simp at this
    have hinj : ∀ a ∈ (Finset.univ : Finset (Fin n)), ∀ b ∈ (Finset.univ : Finset (Fin n)),
        Finsupp.single a (1 : ℕ) = Finsupp.single b 1 → a = b := by
      intro a _ b _ hab
      by_contra hne
      have := congrArg (fun f : Fin n →₀ ℕ => f a) hab
      simp [hne] at this
    calc ∑ m ∈ L.toPoly.support, ratSize (L.toPoly.coeff m)
        ≤ ∑ m ∈ S, ratSize (L.toPoly.coeff m) := Finset.sum_le_sum_of_subset hsub
      _ = ratSize (L.toPoly.coeff 0) +
          ∑ i : Fin n, ratSize (L.toPoly.coeff (Finsupp.single i 1)) := by
          rw [Finset.sum_insert h0_not, Finset.sum_image hinj]
      _ = ratSize L.rhs + ∑ i : Fin n, ratSize (L.coeffs i) := by
          congr 1
          · have h0 : L.toPoly.coeff 0 = -L.rhs := by
              rw [LinearEq.toPoly_eq, coeff_sub, coeff_sum]
              have hsum0 : ∑ i : Fin n, (C (L.coeffs i) * X i).coeff (0 : Fin n →₀ ℕ) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                rw [coeff_C_mul, coeff_X]
                have hne : Finsupp.single i (1 : ℕ) ≠ 0 := by
                  intro h; have := congrArg (fun f : Fin n →₀ ℕ => f i) h; simp at this
                simp [hne]
              rw [hsum0, zero_sub, coeff_C]; simp
            rw [h0, ratSize_neg]
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hi : L.toPoly.coeff (Finsupp.single i 1) = L.coeffs i := by
              rw [LinearEq.toPoly_eq, coeff_sub, coeff_sum]
              have hc0 : (C L.rhs : MvPolynomial (Fin n) ℚ).coeff (Finsupp.single i 1) = 0 := by
                rw [coeff_C]
                have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
                  intro h; have := congrArg (fun f : Fin n →₀ ℕ => f i) h; simp at this
                simp [hne]
              rw [hc0, sub_zero, Finset.sum_eq_single i]
              · rw [coeff_C_mul, coeff_X]; simp
              · intro j _ hji
                rw [coeff_C_mul, coeff_X]
                have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := fun h =>
                  hji (hinj j (Finset.mem_univ _) i (Finset.mem_univ _) h)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hi]

/-! ### PC / PC√ derivation combinators with explicit size bounds -/

/-- Continue a derivation `h₁` with a derivation `h₂` whose axioms already appear in `ls₁`,
adding at most `ratProofSize ls₂` to the total size. -/
theorem IsPCDerivation.comp {V : Type*} {w : Bool} {Γ Δ ls₁ ls₂ : List (MvPolynomial V ℚ)}
    (h₁ : IsPCDerivation w Γ ls₁) (h₂ : IsPCDerivation w Δ ls₂) (hΔ : Δ ⊆ ls₁) :
    IsPCDerivation w Γ (ls₂ ++ ls₁) := by
  induction h₂ with
  | nil => exact h₁
  | @mem ms p _ hp ih =>
    have hmem : p ∈ ms ++ ls₁ := List.mem_append_right ms (hΔ hp)
    simpa using ih.linear 1 0 hmem hmem
  | linear a b _ hp hq ih =>
    exact ih.linear a b (List.mem_append_left _ hp) (List.mem_append_left _ hq)
  | mulVar v _ hp ih => exact ih.mulVar v (List.mem_append_left _ hp)
  | sqrt _ hp hsq hw ih => exact ih.sqrt (List.mem_append_left _ hp) hsq hw

/-- Multiply a derived polynomial `p ∈ ls` by a list of variables `vs`, extending `ls` by
`vs.length` lines of identical bit size `ratPolySize p`. -/
theorem exists_pc_mul_varList {V : Type*} {w : Bool} {Γ ls : List (MvPolynomial V ℚ)}
    (h : IsPCDerivation w Γ ls) {p : MvPolynomial V ℚ} (hp : p ∈ ls) (vs : List V) :
    ∃ ls', IsPCDerivation w Γ ls' ∧ ls ⊆ ls' ∧ (vs.map X).prod * p ∈ ls' ∧
      ratProofSize ls' ≤ ratProofSize ls + vs.length * ratPolySize p := by
  induction vs with
  | nil =>
    exact ⟨ls, h, List.Subset.refl _, by simpa using hp, by simp⟩
  | cons v vs ih =>
    obtain ⟨ls₁, h₁, hsub, hmem, hsz⟩ := ih
    let q := X v * ((vs.map X).prod * p)
    have hq_eq : q = ((v :: vs).map X).prod * p := by simp [q, mul_assoc]
    have hq_sz : ratPolySize q = ratPolySize p := by
      have hprod_sz : ∀ (us : List V), ratPolySize ((us.map X).prod * p) = ratPolySize p := by
        intro us
        induction us with
        | nil => simp
        | cons u us ihu =>
          rw [List.map_cons, List.prod_cons, mul_assoc, ratPolySize_mul_X, ihu]
      change ratPolySize (X v * ((vs.map X).prod * p)) = ratPolySize p
      rw [ratPolySize_mul_X]
      exact hprod_sz vs
    refine ⟨q :: ls₁, h₁.mulVar v hmem, fun x hx => List.mem_cons_of_mem _ (hsub hx),
      hq_eq ▸ List.mem_cons_self, ?_⟩
    rw [ratProofSize_cons, hq_sz, List.length_cons, Nat.succ_mul]
    omega

/-- Multiply a derived polynomial `p ∈ ls` by `clauseProd idx D`, adding `D.length * ratPolySize p`
to the total bit size. -/
theorem exists_pc_mul_clauseProd {n m : ℕ} {w : Bool}
    {Γ ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (h : IsPCDerivation w Γ ls) {p : MvPolynomial (Fin n ⊕ Fin m) ℚ} (hp : p ∈ ls)
    (idx : LinearEq n ℚ → Fin m) (D : LinearDisj n ℚ) :
    ∃ ls', IsPCDerivation w Γ ls' ∧ ls ⊆ ls' ∧ clauseProd idx D * p ∈ ls' ∧
      ratProofSize ls' ≤ ratProofSize ls + D.length * ratPolySize p := by
  let vs : List (Fin n ⊕ Fin m) := D.map (fun L => Sum.inr (idx L))
  have hvs : (vs.map X).prod = clauseProd idx D := by
    dsimp only [vs]
    induction D with
    | nil => simp
    | cons L D ih => simp only [List.map_cons, List.prod_cons, clauseProd_cons, ih]
  obtain ⟨ls', h', hsub, hmem, hsz⟩ := exists_pc_mul_varList h hp vs
  refine ⟨ls', h', hsub, hvs ▸ hmem, ?_⟩
  simpa [vs] using hsz

/-! ### Reusable `Res-Lin` step simulations in `PC_ℚ` / `PC_ℚ^√` -/

/-- Simulate a Boolean axiom `(x_i = 0) ∨ (x_i = 1)` in `PC_ℚ` (works for both `w = false` and
`w = true`), adding at most `800` to the proof bit size. -/
theorem sim_resLin_boolAxiom {n m : ℕ} {w : Bool}
    {Γ ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (h : IsPCDerivation w Γ ls) (idx : LinearEq n ℚ → Fin m) (i : Fin n)
    (hbool : rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (Cslib.Logic.PL.Algebraic.boolAxiom i) ∈ Γ)
    (hy0 : X (Sum.inr (idx (LinearEq.varEq i 0))) - rename Sum.inl (LinearEq.varEq i 0).toPoly ∈ Γ)
    (hy1 : X (Sum.inr (idx (LinearEq.varEq i 1))) -
      rename Sum.inl (LinearEq.varEq i 1).toPoly ∈ Γ) :
    ∃ ls', IsPCDerivation w Γ ls' ∧ ls ⊆ ls' ∧
      clauseProd idx (resLinBoolAxiom i) ∈ ls' ∧
      ratProofSize ls' ≤ ratProofSize ls + 800 := by
  let y₀ : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (Sum.inr (idx (LinearEq.varEq i 0)))
  let y₁ : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (Sum.inr (idx (LinearEq.varEq i 1)))
  let xi : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (Sum.inl i)
  have hax0_eq : X (Sum.inr (idx (LinearEq.varEq i 0))) -
      rename Sum.inl (LinearEq.varEq i 0).toPoly = y₀ - xi := by
    simp [y₀, xi, LinearEq.toPoly_varEq]
  have hax1_eq : X (Sum.inr (idx (LinearEq.varEq i 1))) -
      rename Sum.inl (LinearEq.varEq i 1).toPoly = y₁ - xi + 1 := by
    simp only [y₁, xi, LinearEq.toPoly_varEq, map_sub, rename_X, map_one]; ring
  have hbool_eq : rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
      (Cslib.Logic.PL.Algebraic.boolAxiom i) = xi ^ 2 - xi := by
    simp [xi, Cslib.Logic.PL.Algebraic.boolAxiom]
  have hy0' : y₀ - xi ∈ Γ := hax0_eq ▸ hy0
  have hy1' : y₁ - xi + 1 ∈ Γ := hax1_eq ▸ hy1
  have hbool' : xi ^ 2 - xi ∈ Γ := hbool_eq ▸ hbool
  let l1 := (xi ^ 2 - xi) :: ls
  have h1 : IsPCDerivation w Γ l1 := h.mem hbool'
  let l2 := (y₁ - xi + 1) :: l1
  have h2 : IsPCDerivation w Γ l2 := h1.mem hy1'
  let l3 := (xi * (y₁ - xi + 1)) :: l2
  have h3 : IsPCDerivation w Γ l3 := h2.mulVar (Sum.inl i) List.mem_cons_self
  have hc1_eq : C (1 : ℚ) * (xi * (y₁ - xi + 1)) + C (1 : ℚ) * (xi ^ 2 - xi) = xi * y₁ := by
    simp only [map_one, one_mul]; ring
  let l4 := (xi * y₁) :: l3
  have h4 : IsPCDerivation w Γ l4 := by
    dsimp only [l4]; rw [← hc1_eq]
    exact h3.linear 1 1 List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let l5 := (y₀ - xi) :: l4
  have h5 : IsPCDerivation w Γ l5 := h4.mem hy0'
  let l6 := (y₁ * (y₀ - xi)) :: l5
  have h6 : IsPCDerivation w Γ l6 :=
    h5.mulVar (Sum.inr (idx (LinearEq.varEq i 1))) List.mem_cons_self
  have hc2_eq : C (1 : ℚ) * (y₁ * (y₀ - xi)) + C (1 : ℚ) * (xi * y₁) = y₀ * y₁ := by
    simp only [map_one, one_mul]; ring
  let l7 := (y₀ * y₁) :: l6
  have h7 : IsPCDerivation w Γ l7 := by
    dsimp only [l7]; rw [← hc2_eq]
    exact h6.linear 1 1 List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have htarget : clauseProd idx (resLinBoolAxiom i) = y₀ * y₁ := by
    rw [resLinBoolAxiom_eq, clauseProd_cons, clauseProd_cons, clauseProd_nil, mul_one]
  refine ⟨l7, h7, ?_, htarget ▸ List.mem_cons_self, ?_⟩
  · intro x hx
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hx))))))
  · have hsz_b : ratPolySize (xi ^ 2 - xi) ≤ 42 := by
      have hsq : ratPolySize (xi ^ 2) = 3 := by
        rw [sq]; simp only [xi, ratPolySize_mul_X, ratPolySize_X]
      calc ratPolySize (xi ^ 2 - xi) ≤ 7 * (ratPolySize (xi ^ 2) + ratPolySize xi) :=
            ratPolySize_sub_le _ _
        _ = 42 := by simp [hsq, xi]
    have hsz_e0 : ratPolySize (y₀ - xi) ≤ 42 := by
      calc ratPolySize (y₀ - xi) ≤ 7 * (ratPolySize y₀ + ratPolySize xi) := ratPolySize_sub_le _ _
        _ = 42 := by simp [y₀, xi]
    have hsz_e1 : ratPolySize (y₁ - xi + 1) ≤ 315 := by
      have hsub : ratPolySize (y₁ - xi) ≤ 42 := by
        calc ratPolySize (y₁ - xi) ≤ 7 * (ratPolySize y₁ + ratPolySize xi) := ratPolySize_sub_le _ _
          _ = 42 := by simp [y₁, xi]
      have hadd := ratPolySize_add_le (y₁ - xi) 1
      rw [ratPolySize_one] at hadd
      omega
    have hsz_m1 : ratPolySize (xi * (y₁ - xi + 1)) ≤ 315 := by
      simpa [xi, ratPolySize_mul_X] using hsz_e1
    have hsz_m2 : ratPolySize (y₁ * (y₀ - xi)) ≤ 42 := by
      simpa [y₁, ratPolySize_mul_X] using hsz_e0
    have hsz_c1 : ratPolySize (xi * y₁) = 3 := by
      simp [xi, y₁, ratPolySize_mul_X]
    have hsz_c2 : ratPolySize (y₀ * y₁) = 3 := by
      simp [y₀, y₁, ratPolySize_mul_X]
    simp only [l7, l6, l5, l4, l3, l2, l1, ratProofSize_cons]
    omega

/-- Simulate `Res-Lin` simplification (`(0 = k) :: A ⊢ A`, `k ≠ 0`) in `PC_ℚ` (works for both
`w = false` and `w = true`). -/
theorem sim_resLin_simplification {n m : ℕ} {w : Bool}
    {Γ ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (h : IsPCDerivation w Γ ls) (idx : LinearEq n ℚ → Fin m)
    {L : LinearEq n ℚ} {A : LinearDisj n ℚ}
    (hLA : clauseProd idx (L :: A) ∈ ls) (hzero : L.coeffs = 0) (hrhs : L.rhs ≠ 0)
    (hyL : X (Sum.inr (idx L)) - rename Sum.inl L.toPoly ∈ Γ) :
    ∃ ls', IsPCDerivation w Γ ls' ∧ ls ⊆ ls' ∧ clauseProd idx A ∈ ls' ∧
      ratProofSize ls' ≤ ratProofSize ls + 20 * (A.length + 2) * (L.ratSize + 3) := by
  let yL : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (Sum.inr (idx L))
  have hLpoly : L.toPoly = -C L.rhs := by
    rw [LinearEq.toPoly_eq, hzero]
    simp
  have hax_eq : X (Sum.inr (idx L)) - rename Sum.inl L.toPoly = yL + C L.rhs := by
    rw [hLpoly, map_neg, rename_C, sub_neg_eq_add]
  have hyL' : yL + C L.rhs ∈ Γ := hax_eq ▸ hyL
  let l1 := (yL + C L.rhs) :: ls
  have h1 : IsPCDerivation w Γ l1 := h.mem hyL'
  obtain ⟨l2, h2, hsub2, hmul2, hsz2⟩ := exists_pc_mul_clauseProd h1 List.mem_cons_self idx A
  have hLA2 : clauseProd idx (L :: A) ∈ l2 := hsub2 (List.mem_cons_of_mem _ hLA)
  have hcomb1_eq :
      C (1 : ℚ) * (clauseProd idx A * (yL + C L.rhs)) + C (-1 : ℚ) * clauseProd idx (L :: A) =
        C L.rhs * clauseProd idx A := by
    rw [clauseProd_cons]
    simp only [map_one, one_mul, map_neg, neg_mul]
    ring
  let l3 := (C L.rhs * clauseProd idx A) :: l2
  have h3 : IsPCDerivation w Γ l3 := by
    dsimp only [l3]; rw [← hcomb1_eq]
    exact h2.linear 1 (-1) hmul2 hLA2
  have hcomb2_eq :
      C L.rhs⁻¹ * (C L.rhs * clauseProd idx A) + C (0 : ℚ) * (C L.rhs * clauseProd idx A) =
        clauseProd idx A := by
    rw [map_zero, zero_mul, add_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hrhs, map_one,
      one_mul]
  let l4 := clauseProd idx A :: l3
  have h4 : IsPCDerivation w Γ l4 := by
    dsimp only [l4]; rw [← hcomb2_eq]
    exact h3.linear L.rhs⁻¹ 0 List.mem_cons_self List.mem_cons_self
  refine ⟨l4, h4, fun x hx =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub2 (List.mem_cons_of_mem _ hx))),
    List.mem_cons_self, ?_⟩
  have hrhs_le : ratSize L.rhs ≤ L.ratSize := by rw [LinearEq.ratSize_eq]; omega
  have hsz_ax : ratPolySize (yL + C L.rhs) ≤ 7 * (L.ratSize + 3) := by
    have h1' := ratPolySize_add_le yL (C L.rhs)
    have h2' := ratPolySize_C_le (V := Fin n ⊕ Fin m) L.rhs
    have hy : ratPolySize yL = 3 := ratPolySize_X _
    omega
  have hsz_cA : ratPolySize (C L.rhs * clauseProd idx A) ≤ 6 * L.ratSize + 15 := by
    have h1' := ratPolySize_C_mul_le L.rhs (clauseProd idx A)
    rw [ratPolySize_clauseProd] at h1'
    omega
  simp only [l4, l3, ratProofSize_cons, ratPolySize_clauseProd]
  simp only [l1, ratProofSize_cons] at hsz2
  have hmul_le : A.length * ratPolySize (yL + C L.rhs) ≤ A.length * (7 * (L.ratSize + 3)) :=
    Nat.mul_le_mul_left _ hsz_ax
  nlinarith

/-- Simulate `Res-Lin` resolution (`L₁ :: A`, `L₂ :: B ⊢ (α L₁ + β L₂) :: (A ++ B)`) in `PC_ℚ`
(works for both `w = false` and `w = true`), using `2 × 2` Cramer normalization so arbitrary
scalars `α, β` incur only polynomial size in `L₁.ratSize + L₂.ratSize + L₃.ratSize`. -/
theorem sim_resLin_resolution {n m : ℕ} {w : Bool}
    {Γ ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (h : IsPCDerivation w Γ ls) (idx : LinearEq n ℚ → Fin m)
    {L₁ L₂ : LinearEq n ℚ} {A B : LinearDisj n ℚ} {α β : ℚ}
    (h1 : clauseProd idx (L₁ :: A) ∈ ls) (h2 : clauseProd idx (L₂ :: B) ∈ ls)
    (hy1 : X (Sum.inr (idx L₁)) - rename Sum.inl L₁.toPoly ∈ Γ)
    (hy2 : X (Sum.inr (idx L₂)) - rename Sum.inl L₂.toPoly ∈ Γ)
    (hy3 : X (Sum.inr (idx (LinearEq.linComb α β L₁ L₂))) -
      rename Sum.inl (LinearEq.linComb α β L₁ L₂).toPoly ∈ Γ) :
    ∃ ls', IsPCDerivation w Γ ls' ∧ ls ⊆ ls' ∧
      clauseProd idx (LinearEq.linComb α β L₁ L₂ :: (A ++ B)) ∈ ls' ∧
      ratProofSize ls' ≤ ratProofSize ls +
        8000 * (A.length + B.length + 1) *
          (L₁.ratSize + L₂.ratSize + (LinearEq.linComb α β L₁ L₂).ratSize + 1) ^ 2 := by
  let L₃ := LinearEq.linComb α β L₁ L₂
  obtain ⟨α', β', hL₃_eq, hα', hβ'⟩ := exists_bounded_linearEq_comb (L₃ := L₃) rfl
  let S := L₁.ratSize + L₂.ratSize + L₃.ratSize
  let y₁ : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (Sum.inr (idx L₁))
  let y₂ : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (Sum.inr (idx L₂))
  let y₃ : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (Sum.inr (idx L₃))
  let ax₁ := y₁ - rename Sum.inl L₁.toPoly
  let ax₂ := y₂ - rename Sum.inl L₂.toPoly
  let ax₃ := y₃ - rename Sum.inl L₃.toPoly
  -- 1. Load extension axioms `ax₃, ax₁, ax₂`.
  let d1 := ax₃ :: ls
  have hd1 : IsPCDerivation w Γ d1 := h.mem hy3
  let d2 := ax₁ :: d1
  have hd2 : IsPCDerivation w Γ d2 := hd1.mem hy1
  let d3 := ax₂ :: d2
  have hd3 : IsPCDerivation w Γ d3 := hd2.mem hy2
  -- 2. Derive `E₁ = ax₃ - α' * ax₁` and `E₂ = E₁ - β' * ax₂ = y₃ - α' y₁ - β' y₂`.
  let E₁ := C (1 : ℚ) * ax₃ + C (-α') * ax₁
  let d4 := E₁ :: d3
  have hd4 : IsPCDerivation w Γ d4 :=
    hd3.linear 1 (-α') (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ List.mem_cons_self)
  let E₂ := y₃ - C α' * y₁ - C β' * y₂
  have hE₂_eq : C (1 : ℚ) * E₁ + C (-β') * ax₂ = E₂ := by
    have hpoly : rename (Sum.inl : Fin n → Fin n ⊕ Fin m) L₃.toPoly =
        C α' * rename Sum.inl L₁.toPoly + C β' * rename Sum.inl L₂.toPoly := by
      rw [hL₃_eq, LinearEq.toPoly_linComb, map_add, map_mul, map_mul, rename_C, rename_C]
    simp only [E₁, E₂, ax₁, ax₂, ax₃, map_one, one_mul, map_neg, neg_mul, hpoly]
    ring
  let d5 := E₂ :: d4
  have hd5 : IsPCDerivation w Γ d5 := by
    dsimp only [d5]; rw [← hE₂_eq]
    exact hd4.linear 1 (-β') List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  -- 3. Multiply `E₂` by `clauseProd idx (A ++ B)`.
  obtain ⟨d6, hd6, hsub6, hE₂AB, hsz6⟩ :=
    exists_pc_mul_clauseProd hd5 List.mem_cons_self idx (A ++ B)
  have hmem_in_d5 : ∀ q ∈ ls, q ∈ d5 := fun q hq =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))))
  -- 4. Multiply `clauseProd idx (L₁ :: A)` by `B` and `clauseProd idx (L₂ :: B)` by `A`.
  obtain ⟨d7, hd7, hsub7, h1B, hsz7⟩ :=
    exists_pc_mul_clauseProd hd6 (hsub6 (hmem_in_d5 _ h1)) idx B
  obtain ⟨d8, hd8, hsub8, h2A, hsz8⟩ :=
    exists_pc_mul_clauseProd hd7 (hsub7 (hsub6 (hmem_in_d5 _ h2))) idx A
  -- 5. Combine `α' * (y₁ P_A P_B) + β' * (y₂ P_A P_B)` and add to `E₂ * P_A P_B`.
  let Pcomb := C α' * (clauseProd idx B * clauseProd idx (L₁ :: A)) +
    C β' * (clauseProd idx A * clauseProd idx (L₂ :: B))
  let d9 := Pcomb :: d8
  have hd9 : IsPCDerivation w Γ d9 := hd8.linear α' β' (hsub8 h1B) h2A
  have hfinal_eq : C (1 : ℚ) * (clauseProd idx (A ++ B) * E₂) + C (1 : ℚ) * Pcomb =
      clauseProd idx (L₃ :: (A ++ B)) := by
    simp only [E₂, Pcomb, y₁, y₂, y₃, clauseProd_cons, clauseProd_append, map_one, one_mul]
    ring
  let d10 := clauseProd idx (L₃ :: (A ++ B)) :: d9
  have hd10 : IsPCDerivation w Γ d10 := by
    dsimp only [d10]; rw [← hfinal_eq]
    exact hd9.linear 1 1 (List.mem_cons_of_mem _ (hsub8 (hsub7 hE₂AB))) List.mem_cons_self
  refine ⟨d10, hd10, fun q hq =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub8 (hsub7 (hsub6 (hmem_in_d5 q hq))))),
    List.mem_cons_self, ?_⟩
  -- Size accounting
  have hax_bound : ∀ (L : LinearEq n ℚ) (hL : L.ratSize ≤ S),
      ratPolySize (X (Sum.inr (idx L)) - rename Sum.inl L.toPoly) ≤ 7 * (S + 3) := by
    intro L hL
    have h1' := ratPolySize_sub_le (X (Sum.inr (idx L))) (rename Sum.inl L.toPoly)
    rw [ratPolySize_X, ratPolySize_rename Sum.inl_injective] at h1'
    have h2' := ratPolySize_linearEq_toPoly_le L
    omega
  have hsz_ax1 : ratPolySize ax₁ ≤ 7 * (S + 3) := hax_bound L₁ (by omega)
  have hsz_ax2 : ratPolySize ax₂ ≤ 7 * (S + 3) := hax_bound L₂ (by omega)
  have hsz_ax3 : ratPolySize ax₃ ≤ 7 * (S + 3) := hax_bound L₃ (by omega)
  have hsz_E₁ : ratPolySize E₁ ≤ 7 * (7 * (S + 3) + (4 * S + 15) * (7 * (S + 3))) := by
    dsimp only [E₁]
    have h1' := ratPolySize_add_le (C (1 : ℚ) * ax₃) (C (-α') * ax₁)
    have h2' : ratPolySize (C (1 : ℚ) * ax₃) ≤ 7 * (S + 3) := by simpa using hsz_ax3
    have h3' := ratPolySize_C_mul_le (-α') ax₁
    rw [ratSize_neg] at h3'
    have h4' : (2 * ratSize α' + 5) * ratPolySize ax₁ ≤ (4 * S + 15) * (7 * (S + 3)) :=
      Nat.mul_le_mul (by omega) hsz_ax1
    omega
  have hsz_E₂ : ratPolySize E₂ ≤ 7 * (7 * (3 + (4 * S + 15) * 3) + (4 * S + 15) * 3) := by
    dsimp only [E₂]
    have h1' := ratPolySize_sub_le (y₃ - C α' * y₁) (C β' * y₂)
    have h2' := ratPolySize_sub_le y₃ (C α' * y₁)
    have h3' := ratPolySize_C_mul_le α' y₁
    have h4' := ratPolySize_C_mul_le β' y₂
    have hy1 : ratPolySize y₁ = 3 := ratPolySize_X _
    have hy2 : ratPolySize y₂ = 3 := ratPolySize_X _
    have hy3 : ratPolySize y₃ = 3 := ratPolySize_X _
    rw [hy3] at h2'; rw [hy1] at h3'; rw [hy2] at h4'
    have h3'' : (2 * ratSize α' + 5) * 3 ≤ (4 * S + 15) * 3 := by omega
    have h4'' : (2 * ratSize β' + 5) * 3 ≤ (4 * S + 15) * 3 := by omega
    omega
  have hsz_Pcomb : ratPolySize Pcomb ≤ 7 * ((4 * S + 15) * 3 + (4 * S + 15) * 3) := by
    dsimp only [Pcomb]
    have h1' := ratPolySize_add_le (C α' * (clauseProd idx B * clauseProd idx (L₁ :: A)))
      (C β' * (clauseProd idx A * clauseProd idx (L₂ :: B)))
    have h2' := ratPolySize_C_mul_le α' (clauseProd idx B * clauseProd idx (L₁ :: A))
    have h3' := ratPolySize_C_mul_le β' (clauseProd idx A * clauseProd idx (L₂ :: B))
    have hcp1 : ratPolySize (clauseProd idx B * clauseProd idx (L₁ :: A)) = 3 := by
      rw [← clauseProd_append, ratPolySize_clauseProd]
    have hcp2 : ratPolySize (clauseProd idx A * clauseProd idx (L₂ :: B)) = 3 := by
      rw [← clauseProd_append, ratPolySize_clauseProd]
    rw [hcp1] at h2'; rw [hcp2] at h3'
    have h2'' : (2 * ratSize α' + 5) * 3 ≤ (4 * S + 15) * 3 := by omega
    have h3'' : (2 * ratSize β' + 5) * 3 ≤ (4 * S + 15) * 3 := by omega
    omega
  have hsz_E₂_simple : ratPolySize E₂ ≤ 3000 * (S + 1) := by omega
  have hmul6 : (A ++ B).length * ratPolySize E₂ ≤ (A.length + B.length) * (3000 * (S + 1)) := by
    rw [List.length_append]; exact Nat.mul_le_mul_left _ hsz_E₂_simple
  change ratProofSize d10 ≤ ratProofSize ls + 8000 * (A.length + B.length + 1) * (S + 1) ^ 2
  simp only [d10, d9, ratProofSize_cons, ratPolySize_clauseProd]
  simp only [d5, d4, d3, d2, d1, ratProofSize_cons] at hsz6
  rw [ratPolySize_clauseProd] at hsz7 hsz8
  have hE1_sq : ratPolySize E₁ ≤ 3000 * (S + 1) ^ 2 := by nlinarith
  have hS_sq : S + 1 ≤ (S + 1) ^ 2 := by nlinarith
  have hprod_bound : (A.length + B.length) * (3000 * (S + 1)) + 3 * (A.length + B.length) ≤
      8000 * (A.length + B.length) * (S + 1) ^ 2 := by
    calc (A.length + B.length) * (3000 * (S + 1)) + 3 * (A.length + B.length)
        = (A.length + B.length) * (3000 * (S + 1) + 3) := by ring
      _ ≤ (A.length + B.length) * (8000 * (S + 1) ^ 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 8000 * (A.length + B.length) * (S + 1) ^ 2 := by ring
  have hsplit : 8000 * (A.length + B.length + 1) * (S + 1) ^ 2 =
      8000 * (A.length + B.length) * (S + 1) ^ 2 + 8000 * (S + 1) ^ 2 := by ring
  omega

/-- Simulate `Res-Lin` idempotency (`L :: L :: A ⊢ L :: A`) in `PC_ℚ^√` (`w = true`). -/
theorem sim_resLin_idempotency_sqrt {n m : ℕ}
    {Γ ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (h : IsPCDerivation true Γ ls) (idx : LinearEq n ℚ → Fin m)
    {L : LinearEq n ℚ} {A : LinearDisj n ℚ}
    (hLLA : clauseProd idx (L :: L :: A) ∈ ls) :
    ∃ ls', IsPCDerivation true Γ ls' ∧ ls ⊆ ls' ∧ clauseProd idx (L :: A) ∈ ls' ∧
      ratProofSize ls' ≤ ratProofSize ls + 3 * A.length + 3 := by
  obtain ⟨l1, h1, hsub1, hmem1, hsz1⟩ := exists_pc_mul_clauseProd h hLLA idx A
  have hsq : (clauseProd idx (L :: A)) ^ 2 = clauseProd idx A * clauseProd idx (L :: L :: A) := by
    simp only [clauseProd_cons, sq]; ring
  refine ⟨clauseProd idx (L :: A) :: l1, h1.sqrt hmem1 hsq rfl,
    fun x hx => List.mem_cons_of_mem _ (hsub1 hx), List.mem_cons_self, ?_⟩
  rw [ratProofSize_cons, ratPolySize_clauseProd]
  rw [ratPolySize_clauseProd] at hsz1
  omega

/-! ### Collecting affine forms and Theorem 4.7 -/

/-- Build an index map `LinearEq n ℚ → Fin forms.length` that faithfully inverts `forms[·]` on
every member of `forms`. -/
noncomputable def indexInForms {n : ℕ} (forms : List (LinearEq n ℚ)) (hne : 0 < forms.length) :
    LinearEq n ℚ → Fin forms.length := by
  classical
  exact fun L =>
    if h : L ∈ forms then ⟨forms.idxOf L, List.idxOf_lt_length_of_mem h⟩ else ⟨0, hne⟩

theorem getElem_indexInForms {n : ℕ} {forms : List (LinearEq n ℚ)} (hne : 0 < forms.length)
    {L : LinearEq n ℚ} (hL : L ∈ forms) :
    forms[indexInForms forms hne L] = L := by
  classical
  simp [indexInForms, hL, List.getElem_idxOf]

private theorem cubic_mono {a b : ℕ} (h : a ≤ b) :
    a * (a + 1) ^ 2 ≤ b * (b + 1) ^ 2 :=
  Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) 2)

private theorem cubic_add_step {a d : ℕ} :
    a * (a + 1) ^ 2 + d * (d + a + 1) ^ 2 ≤ (d + a) * (d + a + 1) ^ 2 := by
  have h1 : a * (a + 1) ^ 2 ≤ a * (d + a + 1) ^ 2 :=
    Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) 2)
  have h2 : a * (d + a + 1) ^ 2 + d * (d + a + 1) ^ 2 = (d + a) * (d + a + 1) ^ 2 := by ring
  omega

/-- **Theorem 4.7 (over `ℚ`).** Any `Res-Lin_ℚ` derivation `π` from initial disjunctions `K` can be
simulated in `PC_ℚ^√` from `K` (translated), the Boolean axioms, and the affine extension axioms
for all affine forms occurring in `π`, with total bit size `O((Size(π) + 1)^3)`. -/
theorem theorem_4_7_resLin_rat_to_pcSqrt {n : ℕ} {K π : List (LinearDisj n ℚ)}
    (hπ : IsResLinProof K π)
    (forms : List (LinearEq n ℚ)) (hne : 0 < forms.length)
    (hforms : ∀ D ∈ π, ∀ L ∈ D, L ∈ forms) :
    let idx := indexInForms forms hne
    let ext : Fin forms.length → AffineForm n ℚ := fun j => forms[j].toAffineForm
    let Γ_pc : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) :=
      K.map (clauseProd idx) ++
        liftOrig (Cslib.Logic.PL.Algebraic.boolAxioms (Fin n) ℚ) ++
        extAxioms (sigmaPiSigmaExt ext)
    ∃ ls : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ),
      IsPCDerivation true Γ_pc ls ∧
      (∀ D ∈ π, clauseProd idx D ∈ ls) ∧
      ratProofSize ls ≤ 200000 * (resLinRatSize π + 1) ^ 3 := by
  intro idx ext Γ_pc
  have hax_form : ∀ L ∈ forms,
      X (Sum.inr (idx L)) - rename Sum.inl L.toPoly ∈ Γ_pc := by
    intro L hL
    have heq : extAxiom (sigmaPiSigmaExt ext) (idx L) =
        X (Sum.inr (idx L)) - rename Sum.inl L.toPoly := by
      rw [extAxiom_sigmaPiSigmaExt]
      simp only [ext, idx, getElem_indexInForms hne hL, LinearEq.toAffineForm_toPoly]
    rw [← heq]
    exact List.mem_append_right _ (extAxiom_mem_extAxioms _ (idx L))
  have hbool_ax : ∀ i : Fin n,
      rename (Sum.inl : Fin n → Fin n ⊕ Fin forms.length)
        (Cslib.Logic.PL.Algebraic.boolAxiom i) ∈ Γ_pc := fun i =>
    List.mem_append_left _ (List.mem_append_right _
      (rename_inl_mem_liftOrig (Cslib.Logic.PL.Algebraic.boolAxiom_mem_boolAxioms i)))
  -- Strengthened induction invariant handling repeated empty disjunctions `[]` with `0` cost.
  suffices hstrong :
      ∃ ls : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ),
        IsPCDerivation true Γ_pc ls ∧
        (∀ D ∈ π, clauseProd idx D ∈ ls) ∧
        ratProofSize ls ≤
          80000 * (resLinRatSize π * (resLinRatSize π + 1) ^ 2) +
            (if (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls then
              200 * (resLinRatSize π + 1) else 0) by
    obtain ⟨ls, hderiv, hall, hsz⟩ := hstrong
    refine ⟨ls, hderiv, hall, ?_⟩
    have h1 : resLinRatSize π * (resLinRatSize π + 1) ^ 2 ≤ (resLinRatSize π + 1) ^ 3 := by
      have : (resLinRatSize π + 1) ^ 3 = (resLinRatSize π + 1) * (resLinRatSize π + 1) ^ 2 := by
        ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h2 : resLinRatSize π + 1 ≤ (resLinRatSize π + 1) ^ 3 := by
      have : 1 ≤ (resLinRatSize π + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    split_ifs at hsz <;> omega
  induction hπ with
  | nil =>
    exact ⟨[], .nil, by simp, by simp⟩
  | @mem π₀ D _ hD ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L ∈ E, L ∈ forms := fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    by_cases halready : clauseProd idx D ∈ ls
    · refine ⟨ls, hderiv, ?_, ?_⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hE
        · exact halready
        · exact hall E hE
      · have hle : resLinRatSize π₀ ≤ resLinRatSize (D :: π₀) := by
          simp only [resLinRatSize_cons]; omega
        have hcm := cubic_mono hle
        split_ifs at hsz ⊢ <;> omega
    · have hmemΓ : clauseProd idx D ∈ Γ_pc :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hD))
      refine ⟨clauseProd idx D :: ls, hderiv.mem hmemΓ, ?_, ?_⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hE
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hall E hE)
      · rw [ratProofSize_cons, ratPolySize_clauseProd, resLinRatSize_cons]
        cases D with
        | nil =>
          have hnot1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∉ ls := by
            simpa using halready
          have hin1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈
              clauseProd idx [] :: ls := by simp
          simp only [hnot1, ↓reduceIte, hin1, LinearDisj.ratSize_nil, zero_add] at hsz ⊢
          omega
        | cons L D' =>
          have hd1 : 1 ≤ LinearDisj.ratSize (L :: D') := by
            simp only [LinearDisj.ratSize_cons]; have := L.n_add_one_le_ratSize; omega
          have hstep := cubic_add_step (a := resLinRatSize π₀) (d := LinearDisj.ratSize (L :: D'))
          have hsq1 : 1 ≤ (LinearDisj.ratSize (L :: D') + resLinRatSize π₀ + 1) ^ 2 :=
            Nat.one_le_pow _ _ (by omega)
          have hprod1 : 1 ≤ LinearDisj.ratSize (L :: D') *
              (LinearDisj.ratSize (L :: D') + resLinRatSize π₀ + 1) ^ 2 :=
            Nat.mul_pos (by omega) hsq1
          by_cases h1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls
          · have h1' : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈
                clauseProd idx (L :: D') :: ls := List.mem_cons_of_mem _ h1
            simp only [h1, h1', ↓reduceIte] at hsz ⊢
            omega
          · simp only [h1, ↓reduceIte] at hsz
            split_ifs <;> omega
  | @boolAxiom π₀ _ i ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L ∈ E, L ∈ forms := fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    have hL0 : LinearEq.varEq i 0 ∈ forms :=
      hforms _ List.mem_cons_self _ (by rw [resLinBoolAxiom_eq]; exact List.mem_cons_self)
    have hL1 : LinearEq.varEq i 1 ∈ forms :=
      hforms _ List.mem_cons_self _
        (by rw [resLinBoolAxiom_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨ls', hderiv', hsub', hmem', hsz'⟩ :=
      sim_resLin_boolAxiom hderiv idx i (hbool_ax i) (hax_form _ hL0) (hax_form _ hL1)
    refine ⟨ls', hderiv', ?_, ?_⟩
    · intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · exact hmem'
      · exact hsub' (hall E hE)
    · have hd1 : 1 ≤ LinearDisj.ratSize (resLinBoolAxiom (R := ℚ) i) := by
        rw [resLinBoolAxiom_eq, LinearDisj.ratSize_cons]
        have := (LinearEq.varEq (R := ℚ) i 0).n_add_one_le_ratSize
        omega
      rw [resLinRatSize_cons]
      have hstep := cubic_add_step (a := resLinRatSize π₀)
        (d := LinearDisj.ratSize (resLinBoolAxiom (R := ℚ) i))
      have hsq1 : 1 ≤ (LinearDisj.ratSize (resLinBoolAxiom (R := ℚ) i) +
          resLinRatSize π₀ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hprod1 : 1 ≤ LinearDisj.ratSize (resLinBoolAxiom (R := ℚ) i) *
          (LinearDisj.ratSize (resLinBoolAxiom (R := ℚ) i) + resLinRatSize π₀ + 1) ^ 2 :=
        Nat.mul_pos (by omega) hsq1
      by_cases h1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls
      · have h1' : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls' := hsub' h1
        simp only [h1, h1', ↓reduceIte] at hsz ⊢
        omega
      · simp only [h1, ↓reduceIte] at hsz
        split_ifs <;> omega
  | @perm π₀ D D' _ hD hp ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L ∈ E, L ∈ forms := fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    refine ⟨ls, hderiv, ?_, ?_⟩
    · intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · rw [← clauseProd_perm idx hp]; exact hall D hD
      · exact hall E hE
    · have hle : resLinRatSize π₀ ≤ resLinRatSize (D' :: π₀) := by
        simp only [resLinRatSize_cons]; omega
      have hcm := cubic_mono hle
      split_ifs at hsz ⊢ <;> omega
  | @resolution π₀ A B L₁ L₂ α β _ h1 h2 ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L ∈ E, L ∈ forms := fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    let L₃ := LinearEq.linComb α β L₁ L₂
    have hL₁f : L₁ ∈ forms := hforms _ (List.mem_cons_of_mem _ h1) L₁ List.mem_cons_self
    have hL₂f : L₂ ∈ forms := hforms _ (List.mem_cons_of_mem _ h2) L₂ List.mem_cons_self
    have hL₃f : L₃ ∈ forms := hforms _ List.mem_cons_self L₃ List.mem_cons_self
    obtain ⟨ls', hderiv', hsub', hmem', hsz'⟩ :=
      sim_resLin_resolution hderiv idx (hall _ h1) (hall _ h2)
        (hax_form _ hL₁f) (hax_form _ hL₂f) (hax_form _ hL₃f)
    refine ⟨ls', hderiv', ?_, ?_⟩
    · intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · exact hmem'
      · exact hsub' (hall E hE)
    · let d := LinearDisj.ratSize (L₃ :: (A ++ B))
      have hd1 : 1 ≤ d := by
        simp only [d, LinearDisj.ratSize_cons]; have := L₃.n_add_one_le_ratSize; omega
      have hAB_len : A.length + B.length ≤ d := by
        have hlen := LinearDisj.length_le_ratSize (L₃ :: (A ++ B))
        simp only [List.length_cons, List.length_append] at hlen
        omega
      have hL₁_le : L₁.ratSize ≤ resLinRatSize π₀ :=
        (LinearEq.ratSize_le_disj List.mem_cons_self).trans (LinearDisj.ratSize_le_resLin h1)
      have hL₂_le : L₂.ratSize ≤ resLinRatSize π₀ :=
        (LinearEq.ratSize_le_disj List.mem_cons_self).trans (LinearDisj.ratSize_le_resLin h2)
      have hL₃_le : L₃.ratSize ≤ d := by simp only [d, LinearDisj.ratSize_cons]; omega
      let T := d + resLinRatSize π₀
      have hsum_le : L₁.ratSize + L₂.ratSize + L₃.ratSize + 1 ≤ 2 * (T + 1) := by omega
      have hstep_le :
          8000 * (A.length + B.length + 1) * (L₁.ratSize + L₂.ratSize + L₃.ratSize + 1) ^ 2 ≤
            80000 * (d * (T + 1) ^ 2) := by
        have h1' : A.length + B.length + 1 ≤ 2 * d := by omega
        have h2' : (L₁.ratSize + L₂.ratSize + L₃.ratSize + 1) ^ 2 ≤ (2 * (T + 1)) ^ 2 :=
          Nat.pow_le_pow_left hsum_le 2
        calc 8000 * (A.length + B.length + 1) * (L₁.ratSize + L₂.ratSize + L₃.ratSize + 1) ^ 2
            ≤ 8000 * (2 * d) * (2 * (T + 1)) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 8000 h1') h2'
          _ = 64000 * (d * (T + 1) ^ 2) := by ring
          _ ≤ 80000 * (d * (T + 1) ^ 2) := Nat.mul_le_mul_right _ (by decide)
      rw [resLinRatSize_cons]
      change ratProofSize ls' ≤
        80000 * (T * (T + 1) ^ 2) +
          if (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls' then 200 * (T + 1) else 0
      have hstep := cubic_add_step (a := resLinRatSize π₀) (d := d)
      change resLinRatSize π₀ * (resLinRatSize π₀ + 1) ^ 2 + d * (T + 1) ^ 2 ≤
        T * (T + 1) ^ 2 at hstep
      change ratProofSize ls' ≤ ratProofSize ls +
        8000 * (A.length + B.length + 1) * (L₁.ratSize + L₂.ratSize + L₃.ratSize + 1) ^ 2 at hsz'
      by_cases h1in : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls
      · have h1in' : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls' := hsub' h1in
        simp only [h1in, h1in', ↓reduceIte] at hsz ⊢
        omega
      · simp only [h1in, ↓reduceIte] at hsz
        split_ifs <;> omega
  | @weakening π₀ A L _ hA ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L ∈ E, L ∈ forms := fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    let ls' := clauseProd idx (L :: A) :: ls
    have hderiv' : IsPCDerivation true Γ_pc ls' := by
      dsimp only [ls']; rw [clauseProd_cons]
      exact hderiv.mulVar (Sum.inr (idx L)) (hall A hA)
    refine ⟨ls', hderiv', ?_, ?_⟩
    · intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hall E hE)
    · have hd1 : 1 ≤ LinearDisj.ratSize (L :: A) := by
        simp only [LinearDisj.ratSize_cons]; have := L.n_add_one_le_ratSize; omega
      simp only [ls', ratProofSize_cons, ratPolySize_clauseProd, resLinRatSize_cons]
      have hstep := cubic_add_step (a := resLinRatSize π₀) (d := LinearDisj.ratSize (L :: A))
      have hsq1 : 1 ≤ (LinearDisj.ratSize (L :: A) + resLinRatSize π₀ + 1) ^ 2 :=
        Nat.one_le_pow _ _ (by omega)
      have hprod1 : 1 ≤ LinearDisj.ratSize (L :: A) *
          (LinearDisj.ratSize (L :: A) + resLinRatSize π₀ + 1) ^ 2 :=
        Nat.mul_pos (by omega) hsq1
      by_cases h1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls
      · have h1' : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈
            clauseProd idx (L :: A) :: ls := List.mem_cons_of_mem _ h1
        simp only [h1, h1', ↓reduceIte] at hsz ⊢
        omega
      · simp only [h1, ↓reduceIte] at hsz
        split_ifs <;> omega
  | @simplification π₀ A L _ hLA hzero hrhs ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L' ∈ E, L' ∈ forms :=
      fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    by_cases halready : clauseProd idx A ∈ ls
    · refine ⟨ls, hderiv, ?_, ?_⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hE
        · exact halready
        · exact hall E hE
      · have hle : resLinRatSize π₀ ≤ resLinRatSize (A :: π₀) := by
          simp only [resLinRatSize_cons]; omega
        have hcm := cubic_mono hle
        split_ifs at hsz ⊢ <;> omega
    · have hLf : L ∈ forms := hforms _ (List.mem_cons_of_mem _ hLA) L List.mem_cons_self
      obtain ⟨ls', hderiv', hsub', hmem', hsz'⟩ :=
        sim_resLin_simplification hderiv idx (hall _ hLA) hzero hrhs (hax_form L hLf)
      refine ⟨ls', hderiv', ?_, ?_⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hE
        · exact hmem'
        · exact hsub' (hall E hE)
      · have hL_le : L.ratSize ≤ resLinRatSize π₀ :=
          (LinearEq.ratSize_le_disj List.mem_cons_self).trans (LinearDisj.ratSize_le_resLin hLA)
        cases A with
        | nil =>
          have hnot1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∉ ls := by
            simpa using halready
          have hin1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls' := by
            simpa using hmem'
          simp only [hnot1, ↓reduceIte, hin1, resLinRatSize_cons, LinearDisj.ratSize_nil,
            zero_add, List.length_nil] at hsz hsz' ⊢
          omega
        | cons L' A' =>
          have hd1 : 1 ≤ LinearDisj.ratSize (L' :: A') := by
            simp only [LinearDisj.ratSize_cons]; have := L'.n_add_one_le_ratSize; omega
          have hAlen : (L' :: A').length ≤ LinearDisj.ratSize (L' :: A') :=
            LinearDisj.length_le_ratSize _
          rw [resLinRatSize_cons]
          let d := LinearDisj.ratSize (L' :: A')
          let T := d + resLinRatSize π₀
          change ratProofSize ls' ≤
            80000 * (T * (T + 1) ^ 2) +
              if (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls' then 200 * (T + 1) else 0
          have hstep := cubic_add_step (a := resLinRatSize π₀) (d := d)
          change resLinRatSize π₀ * (resLinRatSize π₀ + 1) ^ 2 + d * (T + 1) ^ 2 ≤
            T * (T + 1) ^ 2 at hstep
          have hcost : 20 * ((L' :: A').length + 2) * (L.ratSize + 3) ≤
              80000 * (d * (T + 1) ^ 2) := by
            have h1' : (L' :: A').length + 2 ≤ 3 * d := by omega
            have h2' : L.ratSize + 3 ≤ 3 * (T + 1) := by omega
            have hsq : T + 1 ≤ (T + 1) ^ 2 := by nlinarith
            calc 20 * ((L' :: A').length + 2) * (L.ratSize + 3)
                ≤ 20 * (3 * d) * (3 * (T + 1) ^ 2) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 20 h1') (by omega)
              _ = 180 * (d * (T + 1) ^ 2) := by ring
              _ ≤ 80000 * (d * (T + 1) ^ 2) := Nat.mul_le_mul_right _ (by decide)
          by_cases h1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls
          · have h1' : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls' := hsub' h1
            simp only [h1, h1', ↓reduceIte] at hsz ⊢
            omega
          · simp only [h1, ↓reduceIte] at hsz
            split_ifs <;> omega
  | @idempotency π₀ A L _ hLLA ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L' ∈ E, L' ∈ forms :=
      fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    obtain ⟨ls', hderiv', hsub', hmem', hsz'⟩ :=
      sim_resLin_idempotency_sqrt hderiv idx (hall _ hLLA)
    refine ⟨ls', hderiv', ?_, ?_⟩
    · intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · exact hmem'
      · exact hsub' (hall E hE)
    · have hd1 : 1 ≤ LinearDisj.ratSize (L :: A) := by
        simp only [LinearDisj.ratSize_cons]; have := L.n_add_one_le_ratSize; omega
      have hAlen : A.length ≤ LinearDisj.ratSize (L :: A) := by
        have := LinearDisj.length_le_ratSize (L :: A)
        simp only [List.length_cons] at this; omega
      rw [resLinRatSize_cons]
      let d := LinearDisj.ratSize (L :: A)
      let T := d + resLinRatSize π₀
      change ratProofSize ls' ≤
        80000 * (T * (T + 1) ^ 2) +
          if (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls' then 200 * (T + 1) else 0
      have hstep := cubic_add_step (a := resLinRatSize π₀) (d := d)
      change resLinRatSize π₀ * (resLinRatSize π₀ + 1) ^ 2 + d * (T + 1) ^ 2 ≤
        T * (T + 1) ^ 2 at hstep
      have hcost : 3 * A.length + 3 ≤ 80000 * (d * (T + 1) ^ 2) := by
        have hsq : 1 ≤ (T + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hmul : d ≤ d * (T + 1) ^ 2 := Nat.le_mul_of_pos_right d hsq
        omega
      by_cases h1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls
      · have h1' : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls' := hsub' h1
        simp only [h1, h1', ↓reduceIte] at hsz ⊢
        omega
      · simp only [h1, ↓reduceIte] at hsz
        split_ifs <;> omega

/-- **Theorem 4.7 (over `ℤ`).** Polynomial-size simulation of `Res-Lin_ℤ` derivations in
`PC_ℚ^√`. -/
theorem theorem_4_7_resLin_int_to_pcSqrt {n : ℕ} {K π : List (LinearDisj n ℤ)}
    (hπ : IsResLinProof K π)
    (forms : List (LinearEq n ℚ)) (hne : 0 < forms.length)
    (hforms : ∀ D ∈ π, ∀ L ∈ D, L.toRat ∈ forms) :
    let idx := indexInForms forms hne
    let ext : Fin forms.length → AffineForm n ℚ := fun j => forms[j].toAffineForm
    let Γ_pc : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) :=
      (K.map LinearDisj.toRat).map (clauseProd idx) ++
        liftOrig (Cslib.Logic.PL.Algebraic.boolAxioms (Fin n) ℚ) ++
        extAxioms (sigmaPiSigmaExt ext)
    ∃ ls : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ),
      IsPCDerivation true Γ_pc ls ∧
      (∀ D ∈ π, clauseProd idx D.toRat ∈ ls) ∧
      ratProofSize ls ≤ 200000 * (2 * resLinIntBinSize π + 1) ^ 3 := by
  have hforms' : ∀ D ∈ π.map LinearDisj.toRat, ∀ L ∈ D, L ∈ forms := by
    intro D hD L hL
    rcases List.mem_map.mp hD with ⟨D₀, hD₀, rfl⟩
    rw [LinearDisj.toRat_eq_map] at hL
    rcases List.mem_map.mp hL with ⟨L₀, hL₀, rfl⟩
    exact hforms D₀ hD₀ L₀ hL₀
  obtain ⟨ls, hderiv, hall, hsz⟩ := theorem_4_7_resLin_rat_to_pcSqrt hπ.toRat forms hne hforms'
  refine ⟨ls, hderiv, fun D hD => hall D.toRat (List.mem_map_of_mem hD), ?_⟩
  have hle := resLinRatSize_map_toRat_le π
  exact hsz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))

/-! ### Corollary 4.8: `ΣΠΣ-PC_ℚ^√` simulation of `Res-Lin` refutations -/

/-- Collect all linear equations appearing in a `Res-Lin` proof together with an extra seed list. -/
def allFormsOfProof {n : ℕ} (seed : List (LinearEq n ℚ)) (π : List (LinearDisj n ℚ)) :
    List (LinearEq n ℚ) :=
  seed ++ π.flatten

/-- **Corollary 4.8 (over `ℚ`).** Any `Res-Lin_ℚ` refutation `π` of `K` yields a `ΣΠΣ-PC_ℚ^√`
refutation of the translated clauses and Boolean axioms of polynomial size
`O((Size(π) + 1)^3)`. -/
theorem corollary_4_8_resLin_rat_refutation_to_sigmaPiSigmaPCSqrt {n : ℕ}
    {K π : List (LinearDisj n ℚ)} (href : IsResLinRefutation K π)
    (seed : List (LinearEq n ℚ)) (hseed : 0 < seed.length) :
    let forms := allFormsOfProof seed π
    have hne : 0 < forms.length := by simp [forms, allFormsOfProof]; omega
    let idx := indexInForms forms hne
    let ext : Fin forms.length → AffineForm n ℚ := fun j => forms[j].toAffineForm
    let Γ_pc : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) :=
      K.map (clauseProd idx) ++
        liftOrig (Cslib.Logic.PL.Algebraic.boolAxioms (Fin n) ℚ) ++
        extAxioms (sigmaPiSigmaExt ext)
    ∃ ls : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ),
      IsPCRefutation true Γ_pc ls ∧
      ratProofSize ls ≤ 200000 * (resLinRatSize π + 1) ^ 3 + 3 := by
  intro forms hne idx ext Γ_pc
  rcases isResLinRefutation_iff.mp href with ⟨hπ, hhead⟩
  have hnil_mem : ([] : LinearDisj n ℚ) ∈ π := List.mem_of_head? hhead
  have hforms : ∀ D ∈ π, ∀ L ∈ D, L ∈ forms := fun D hD L hL =>
    List.mem_append_right _ (List.mem_flatten.mpr ⟨D, hD, hL⟩)
  obtain ⟨ls, hderiv, hall, hsz⟩ := theorem_4_7_resLin_rat_to_pcSqrt hπ forms hne hforms
  have h1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls := by
    simpa using hall [] hnil_mem
  let ls' := (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) :: ls
  have hderiv' : IsPCDerivation true Γ_pc ls' := by
    have heq : C (1 : ℚ) * (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) +
        C (0 : ℚ) * (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) = 1 := by simp
    dsimp only [ls']
    exact heq ▸ hderiv.linear 1 0 h1 h1
  refine ⟨ls', isPCRefutation_iff.mpr ⟨hderiv', 1, one_ne_zero, by simp [ls']⟩, ?_⟩
  simp only [ls', ratProofSize_cons, ratPolySize_one]
  omega

/-- **Corollary 4.8 (over `ℤ`).** Any `Res-Lin_ℤ` refutation `π` of `K` yields a `ΣΠΣ-PC_ℚ^√`
refutation of polynomial size `O((Size(π) + 1)^3)`. -/
theorem corollary_4_8_resLin_int_refutation_to_sigmaPiSigmaPCSqrt {n : ℕ}
    {K π : List (LinearDisj n ℤ)} (href : IsResLinRefutation K π)
    (seed : List (LinearEq n ℚ)) (hseed : 0 < seed.length) :
    let forms := allFormsOfProof seed (π.map LinearDisj.toRat)
    have hne : 0 < forms.length := by simp [forms, allFormsOfProof]; omega
    let idx := indexInForms forms hne
    let ext : Fin forms.length → AffineForm n ℚ := fun j => forms[j].toAffineForm
    let Γ_pc : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) :=
      (K.map LinearDisj.toRat).map (clauseProd idx) ++
        liftOrig (Cslib.Logic.PL.Algebraic.boolAxioms (Fin n) ℚ) ++
        extAxioms (sigmaPiSigmaExt ext)
    ∃ ls : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ),
      IsPCRefutation true Γ_pc ls ∧
      ratProofSize ls ≤ 200000 * (2 * resLinIntBinSize π + 1) ^ 3 + 3 := by
  rcases isResLinRefutation_iff.mp href with ⟨hπ, hhead⟩
  have hrat_ref : IsResLinRefutation (K.map LinearDisj.toRat) (π.map LinearDisj.toRat) := by
    refine isResLinRefutation_iff.mpr ⟨hπ.toRat, ?_⟩
    cases π with
    | nil => simp at hhead
    | cons D π₀ =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp
  obtain ⟨ls, href_pc, hsz⟩ :=
    corollary_4_8_resLin_rat_refutation_to_sigmaPiSigmaPCSqrt hrat_ref seed hseed
  refine ⟨ls, href_pc, ?_⟩
  have hle := resLinRatSize_map_toRat_le π
  have hpow := Nat.pow_le_pow_left (show resLinRatSize (π.map LinearDisj.toRat) + 1 ≤
    2 * resLinIntBinSize π + 1 by omega) 3
  omega

/-! ### Corollary 1.2 & Theorem 4.9: `2^Ω(n)` lower bound for `Res-Lin` on `BVP_n` -/

/-- Any `Res-Lin_ℚ` refutation of `BVP_n` must actually use the initial axiom `[bvpLinearEq n ℚ]`,
hence its bit size is at least `(bvpLinearEq n ℚ).ratSize ≥ n + 1`. -/
theorem bvpLinearEq_mem_resLin_refutation {n : ℕ} {π : List (LinearDisj n ℚ)}
    (href : IsResLinRefutation (bvpResLin n ℚ) π) :
    [bvpLinearEq n ℚ] ∈ π := by
  rcases isResLinRefutation_iff.mp href with ⟨hπ, hhead⟩
  by_contra hnot
  have h_empty : IsResLinProof ([] : List (LinearDisj n ℚ)) π := by
    clear href hhead
    induction hπ with
    | nil => exact .nil
    | mem _ hD ih =>
      rw [bvpResLin_eq] at hD
      rcases List.mem_singleton.mp hD with rfl
      exact absurd List.mem_cons_self hnot
    | boolAxiom _ i ih =>
      exact (ih fun h => hnot (List.mem_cons_of_mem _ h)).boolAxiom i
    | perm _ hD hp ih =>
      exact (ih fun h => hnot (List.mem_cons_of_mem _ h)).perm hD hp
    | resolution α β _ h1 h2 ih =>
      exact (ih fun h => hnot (List.mem_cons_of_mem _ h)).resolution α β h1 h2
    | weakening L _ hA ih =>
      exact (ih fun h => hnot (List.mem_cons_of_mem _ h)).weakening L hA
    | simplification _ hLA hzero hrhs ih =>
      exact (ih fun h => hnot (List.mem_cons_of_mem _ h)).simplification hLA hzero hrhs
    | idempotency _ hLLA ih =>
      exact (ih fun h => hnot (List.mem_cons_of_mem _ h)).idempotency hLLA
  have hsat := h_empty.satisfies (x := fun _ => (0 : ℚ)) (fun _ => Or.inl rfl) (by simp)
    [] (List.mem_of_head? hhead)
  exact LinearDisj.not_satisfies_nil _ hsat

private theorem isPCDerivation_comp_or {V : Type*} {w : Bool}
    {Γ Δ pre ls : List (MvPolynomial V ℚ)}
    (hpre : IsPCDerivation w Γ pre) (hderiv : IsPCDerivation w Δ ls)
    (hsub : ∀ q ∈ Δ, q ∈ pre ∨ q ∈ Γ) :
    IsPCDerivation w Γ (ls ++ pre) := by
  induction hderiv with
  | nil => exact hpre
  | @mem ms q _ hq ih =>
    rcases hsub q hq with hqpre | hqΓ
    · have hmem' : q ∈ ms ++ pre := List.mem_append_right ms hqpre
      simpa using ih.linear 1 0 hmem' hmem'
    · exact ih.mem hqΓ
  | linear a b _ hp1 hp2 ih =>
    exact ih.linear a b (List.mem_append_left _ hp1) (List.mem_append_left _ hp2)
  | mulVar v _ hp1 ih =>
    exact ih.mulVar v (List.mem_append_left _ hp1)
  | sqrt _ hp1 hsq hw ih =>
    exact ih.sqrt (List.mem_append_left _ hp1) hsq hw

/-- **Corollary 1.2.** Any `Res-Lin_ℚ` refutation of `BVP_n` requires bit size `2^Ω(n)`
(specifically `Ω(2^(n/6))`). -/
theorem corollary_1_2_resLin_rat_bvp_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (π : List (LinearDisj n ℚ)),
      IsResLinRefutation (bvpResLin n ℚ) π →
      c * (2 : ℝ) ^ ((n : ℝ) / 6) ≤ (resLinRatSize π : ℝ) := by
  obtain ⟨c₀, hc₀, hpc⟩ := theorem_3_5_extPCSqrt_rat_lower_bound
  let Kconst : ℝ := 200100
  refine ⟨((c₀ / Kconst) ^ ((1 : ℝ) / 3)) / 2, by positivity, fun n π href => ?_⟩
  have hbvp_mem : [bvpLinearEq n ℚ] ∈ π := bvpLinearEq_mem_resLin_refutation href
  have hbvp_le : (bvpLinearEq n ℚ).ratSize ≤ resLinRatSize π := by
    have h1 := LinearDisj.ratSize_le_resLin hbvp_mem
    simpa using h1
  have hS1 : 1 ≤ resLinRatSize π := by
    have := (bvpLinearEq n ℚ).n_add_one_le_ratSize
    omega
  let seed : List (LinearEq n ℚ) := [bvpLinearEq n ℚ]
  have hseed : 0 < seed.length := by simp [seed]
  obtain ⟨ls, href_pc, hsz⟩ :=
    corollary_4_8_resLin_rat_refutation_to_sigmaPiSigmaPCSqrt href seed hseed
  let forms := allFormsOfProof seed π
  have hne : 0 < forms.length := by simp [forms, allFormsOfProof, seed]
  let idx := indexInForms forms hne
  let ext : Fin forms.length → AffineForm n ℚ := fun j => forms[j].toAffineForm
  let Γ_bvp : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) :=
    liftOrig (bvpSystem n ℚ) ++ extAxioms (sigmaPiSigmaExt ext)
  -- Derive `clauseProd idx [bvpLinearEq n ℚ] = X (inr (idx bvpLinearEq))` from `Γ_bvp` in 3 lines.
  let j₀ := idx (bvpLinearEq n ℚ)
  have hj₀ : forms[j₀] = bvpLinearEq n ℚ :=
    getElem_indexInForms hne (List.mem_append_left _ List.mem_cons_self)
  have hax_bvp : rename (Sum.inl : Fin n → Fin n ⊕ Fin forms.length) (bvpPoly n ℚ) ∈ Γ_bvp :=
    List.mem_append_left _ (rename_inl_mem_liftOrig (mem_bvpSystem_iff.mpr (Or.inl rfl)))
  have hax_ext : X (Sum.inr j₀) - rename Sum.inl (bvpPoly n ℚ) ∈ Γ_bvp := by
    have heq : extAxiom (sigmaPiSigmaExt ext) j₀ =
        X (Sum.inr j₀) - rename Sum.inl (bvpPoly n ℚ) := by
      rw [extAxiom_sigmaPiSigmaExt]
      simp only [ext, hj₀, LinearEq.toAffineForm_toPoly, bvpLinearEq_toPoly]
    rw [← heq]
    exact List.mem_append_right _ (extAxiom_mem_extAxioms _ j₀)
  let p₁ : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ := rename Sum.inl (bvpPoly n ℚ)
  let p₂ : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ := X (Sum.inr j₀) - p₁
  let p₃ : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ := X (Sum.inr j₀)
  have hp₃_eq : C (1 : ℚ) * p₂ + C (1 : ℚ) * p₁ = p₃ := by
    simp only [p₁, p₂, p₃, map_one, one_mul]; ring
  let pre : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) := [p₃, p₂, p₁]
  have hpre : IsPCDerivation true Γ_bvp pre := by
    have h1 : IsPCDerivation true Γ_bvp [p₁] := IsPCDerivation.nil.mem hax_bvp
    have h2 : IsPCDerivation true Γ_bvp [p₂, p₁] := h1.mem hax_ext
    dsimp only [pre]; rw [← hp₃_eq]
    exact h2.linear 1 1 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  -- Convert `href_pc` (from `Γ_pc`) to a refutation from `Γ_bvp`.
  rcases isPCRefutation_iff.mp href_pc with ⟨hderiv_pc, M, hM, hhead_pc⟩
  have hΔ_sub : ∀ q ∈ (bvpResLin n ℚ).map (clauseProd idx) ++
      liftOrig (Cslib.Logic.PL.Algebraic.boolAxioms (Fin n) ℚ) ++
      extAxioms (sigmaPiSigmaExt ext),
      q ∈ pre ∨ q ∈ Γ_bvp := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · left
        rw [bvpResLin_eq] at hq
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq
        subst hq
        have hcp : clauseProd idx [bvpLinearEq n ℚ] = p₃ := by simp [p₃, j₀]
        rw [hcp]
        exact List.mem_cons_self
      · right
        rcases mem_liftOrig.mp hq with ⟨g, hg, rfl⟩
        rcases Cslib.Logic.PL.Algebraic.mem_boolAxioms.mp hg with ⟨i, rfl⟩
        exact List.mem_append_left _
          (rename_inl_mem_liftOrig (mem_bvpSystem_iff.mpr (Or.inr ⟨i, rfl⟩)))
    · right
      exact List.mem_append_right _ hq
  have hcomp : IsPCDerivation true Γ_bvp (ls ++ pre) :=
    isPCDerivation_comp_or hpre hderiv_pc hΔ_sub
  have hhead_comp : (ls ++ pre).head? = some (C M) := by
    cases ls with
    | nil => simp at hhead_pc
    | cons x xs => simpa using hhead_pc
  have href_bvp : IsExtPCRefutation true (bvpSystem n ℚ) (sigmaPiSigmaExt ext) (ls ++ pre) :=
    isExtPCRefutation_iff.mpr ⟨isExtPCDerivation_iff.mpr hcomp, M, hM, hhead_comp⟩
  have hlb := hpc n forms.length (sigmaPiSigmaExt ext) (ls ++ pre) href_bvp
  have hpre_sz : ratProofSize pre ≤ 8 * resLinRatSize π + 30 := by
    have hp1_sz : ratPolySize p₁ ≤ resLinRatSize π := by
      have h1' : ratPolySize p₁ = ratPolySize (bvpLinearEq n ℚ).toPoly := by
        dsimp only [p₁]; rw [← bvpLinearEq_toPoly]; exact ratPolySize_rename Sum.inl_injective _
      rw [h1']
      exact (ratPolySize_linearEq_toPoly_le (bvpLinearEq n ℚ)).trans hbvp_le
    have hp2_sz : ratPolySize p₂ ≤ 7 * (3 + resLinRatSize π) := by
      dsimp only [p₂]
      have := ratPolySize_sub_le (X (Sum.inr j₀)) p₁
      rw [ratPolySize_X] at this; omega
    have hp3_sz : ratPolySize p₃ = 3 := ratPolySize_X _
    simp only [pre, ratProofSize_cons, ratProofSize_nil, hp3_sz]
    omega
  have htot_sz : ratProofSize (ls ++ pre) ≤ 200100 * (resLinRatSize π + 1) ^ 3 := by
    rw [ratProofSize_append]
    have hpow1 : resLinRatSize π + 1 ≤ (resLinRatSize π + 1) ^ 3 := by
      have : 1 ≤ (resLinRatSize π + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    omega
  have hcomb : c₀ * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ Kconst * ((resLinRatSize π + 1 : ℕ) : ℝ) ^ 3 := by
    have htot_real :
        (ratProofSize (ls ++ pre) : ℝ) ≤ Kconst * ((resLinRatSize π + 1 : ℕ) : ℝ) ^ 3 := by
      change (ratProofSize (ls ++ pre) : ℝ) ≤
        ((200100 : ℕ) : ℝ) * ((resLinRatSize π + 1 : ℕ) : ℝ) ^ 3
      exact_mod_cast htot_sz
    exact hlb.trans htot_real
  have hdiv : (c₀ / Kconst) * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ ((resLinRatSize π + 1 : ℕ) : ℝ) ^ 3 := by
    have hCpos : (0 : ℝ) < Kconst := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hCpos]
    linarith
  have hcube : (((c₀ / Kconst) ^ ((1 : ℝ) / 3)) * (2 : ℝ) ^ ((n : ℝ) / 6)) ^ 3 ≤
      ((resLinRatSize π + 1 : ℕ) : ℝ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((c₀ / Kconst) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 6)) 3, ← Real.rpow_mul (by norm_num)]
    have he1 : ((1 : ℝ) / 3) * (3 : ℕ) = 1 := by norm_num
    have he2 : ((n : ℝ) / 6) * (3 : ℕ) = (n : ℝ) / 2 := by norm_num; ring
    rw [he1, he2, Real.rpow_one]
    exact hdiv
  have hle_plus1 : ((c₀ / Kconst) ^ ((1 : ℝ) / 3)) * (2 : ℝ) ^ ((n : ℝ) / 6) ≤
      (resLinRatSize π : ℝ) + 1 := by
    have hpow_mono := pow_le_pow_iff_left₀
      (a := ((c₀ / Kconst) ^ ((1 : ℝ) / 3)) * (2 : ℝ) ^ ((n : ℝ) / 6))
      (b := ((resLinRatSize π + 1 : ℕ) : ℝ)) (by positivity) (by positivity) (by decide : 3 ≠ 0)
    have h1 := hpow_mono.mp hcube
    push_cast at h1
    exact h1
  have hS_real : (1 : ℝ) ≤ (resLinRatSize π : ℝ) := by exact_mod_cast hS1
  linarith

/-- **Theorem 4.9.** Any `Res-Lin_ℤ` refutation of `BVP_n` requires binary bit size `2^Ω(n)`
(specifically `Ω(2^(n/6))`). -/
theorem theorem_4_9_resLin_int_bvp_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (π : List (LinearDisj n ℤ)),
      IsResLinRefutation (bvpResLin n ℤ) π →
      c * (2 : ℝ) ^ ((n : ℝ) / 6) ≤ (resLinIntBinSize π : ℝ) := by
  obtain ⟨c, hc, hrat⟩ := corollary_1_2_resLin_rat_bvp_lower_bound
  refine ⟨c / 2, by positivity, fun n π href => ?_⟩
  rcases isResLinRefutation_iff.mp href with ⟨hπ, hhead⟩
  have hmap_bvp : (bvpResLin n ℤ).map LinearDisj.toRat = bvpResLin n ℚ := by
    rw [bvpResLin_eq, bvpResLin_eq]
    simp [bvpLinearEq_toRat]
  have href_rat : IsResLinRefutation (bvpResLin n ℚ) (π.map LinearDisj.toRat) := by
    refine isResLinRefutation_iff.mpr ⟨hmap_bvp ▸ hπ.toRat, ?_⟩
    cases π with
    | nil => simp at hhead
    | cons D π₀ =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead; simp
  have h1 := hrat n (π.map LinearDisj.toRat) href_rat
  have h2 : (resLinRatSize (π.map LinearDisj.toRat) : ℝ) ≤ 2 * (resLinIntBinSize π : ℝ) := by
    exact_mod_cast resLinRatSize_map_toRat_le π
  linarith

end Papers.toc_v022a004
