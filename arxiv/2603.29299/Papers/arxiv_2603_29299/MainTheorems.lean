module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "An answer regarding
   automorphisms of finite abelian groups", arXiv:2603.29299, https://arxiv.org/abs/2603.29299,
   DOI: https://doi.org/10.1142/s0219498828500077. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29299.PGroupClassification
public import Papers.arxiv_2603_29299.PowersOfTwo
public import Mathlib.Algebra.Squarefree.Basic

import PaperLib.GroupTheory.FiniteAbelian.AutomorphismBound
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# Main Theorems: Squarefree Denominators, Odd Primes, and Kourovka Question #21.97

Formalization of the main theorems of Ryan McCulloch's *"An answer regarding automorphisms of
finite abelian groups"* (`arXiv:2603.29299`), together with explicit multi-regime non-vacuity
witnesses.

## Main declarations

- **Theorem 1 (squarefree denominator)**: `mulAut_div_card_den_squarefree`,
  `addAut_div_card_den_squarefree`, `theorem_one`, `theorem_one_nat`, `theorem_one_add`.
- **Theorem 3 (no odd prime ratio)**: `theorem_three`, `theorem_three_ne_two`,
  `theorem_three_add`.
- **Question (Kourovka #21.97, negative answer)**: `not_exists_aut_div_card_eq_one_div_four`,
  `negative_answer_question`, `negative_answer_question_add`.
- **Non-vacuity witnesses**: `nonvacuity_multi_prime_ratio`, `nonvacuity_pgroup_regimes_three`.

## Source correspondence

`An_Answer.tex` (`arXiv:2603.29299`):
- Section 1 (`Question`, lines 106--111): negative answer for finite abelian groups.
- Section 1 (`\label{Intro thm 1}`, lines 115--117; Section 2, line 172): `theorem_one`,
  `theorem_one_nat`, `theorem_one_add`, `mulAut_div_card_den_squarefree`.
- Section 1 (`\label{Intro thm 3}`, lines 123--125; Section 2, lines 176--182):
  `theorem_three`, `theorem_three_ne_two`, `theorem_three_add`.

## Formalization Notes

None (in Section 2, line 181, the single odd-prime factor case $n = 1$, $p_1 > 2$ is skipped in
prose and proved directly here from the $p$-group denominator characterization).
-/

public section

namespace Papers.arxiv_2603_29299

/-! ### 1. Primary-component rational decomposition and Theorem 1 -/

section TheoremOne

private noncomputable def primaryRatio (G : Type*) [CommGroup G] (q : ℕ) : ℚ :=
  (Nat.card (MulAut (CommGroup.primaryComponent G q)) : ℚ) /
    Nat.card (CommGroup.primaryComponent G q)

private lemma primaryRatio_def (G : Type*) [CommGroup G] (q : ℕ) :
    primaryRatio G q =
      (Nat.card (MulAut (CommGroup.primaryComponent G q)) : ℚ) /
        Nat.card (CommGroup.primaryComponent G q) :=
  (rfl)

private lemma rat_num_of_nat_div_coprime {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / b).num = (a : ℤ) := by
  have hb_int : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  have hcop_int : Nat.Coprime (a : ℤ).natAbs (b : ℤ).natAbs := by simpa using hcop
  simpa using Rat.num_div_eq_of_coprime hb_int hcop_int

private lemma rat_den_dvd_of_eq_div {r : ℚ} {a : ℤ} {b : ℕ} (hb : 0 < b)
    (h : r = (a : ℚ) / b) : r.den ∣ b := by
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hq : (r.num : ℚ) * b = a * r.den := by
    have hr := r.num_div_den
    rw [← hr, div_eq_div_iff hden_ne hb_ne] at h
    exact h
  have hℤ : r.num * (b : ℤ) = a * (r.den : ℤ) := by exact_mod_cast hq
  have hℕ : r.num.natAbs * b = a.natAbs * r.den := by
    have := congrArg Int.natAbs hℤ
    simpa [Int.natAbs_mul] using this
  have hdvd : r.den ∣ r.num.natAbs * b := ⟨a.natAbs, by rw [hℕ, mul_comm]⟩
  exact r.reduced.symm.dvd_of_dvd_mul_left hdvd

private lemma primaryComponent_ratio_decomposition (G : Type*) [CommGroup G] [Finite G] :
    let P := (Nat.card G).primeFactors
    let A := ∏ q ∈ P, (primaryRatio G q).num.natAbs
    let B := ∏ q ∈ P, (primaryRatio G q).den
    (Nat.card (MulAut G) : ℚ) / Nat.card G = (A : ℚ) / B ∧
      0 < B ∧ B ∣ ∏ q ∈ P, q ∧ Squarefree B ∧
      ∀ q ∈ P,
        q.Prime ∧ ((primaryRatio G q).den = 1 ∨ (primaryRatio G q).den = q) ∧
          0 < (primaryRatio G q).num.natAbs ∧
          q - 1 ∣ (primaryRatio G q).num.natAbs ∧
          ((primaryRatio G q).den = 1 → (q - 1) ^ 2 ∣ (primaryRatio G q).num.natAbs) ∧
          ((primaryRatio G q).den = q →
            primaryRatio G q = ((q : ℚ) - 1) / q ∨
              primaryRatio G q = ((q : ℚ) - 1) ^ 2 * (q + 1) / q) := by
  intro P A B
  have hq_all : ∀ q ∈ P,
      q.Prime ∧ ((primaryRatio G q).den = 1 ∨ (primaryRatio G q).den = q) ∧
        0 < (primaryRatio G q).num.natAbs ∧
        q - 1 ∣ (primaryRatio G q).num.natAbs ∧
        ((primaryRatio G q).den = 1 → (q - 1) ^ 2 ∣ (primaryRatio G q).num.natAbs) ∧
        ((primaryRatio G q).den = q →
          primaryRatio G q = ((q : ℚ) - 1) / q ∨
            primaryRatio G q = ((q : ℚ) - 1) ^ 2 * (q + 1) / q) := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hnt : Nontrivial (CommGroup.primaryComponent G q) :=
      nontrivial_primaryComponent_of_mem_primeFactors hq
    have hGp : IsPGroup q (CommGroup.primaryComponent G q) :=
      CommGroup.primaryComponent.isPGroup
    obtain ⟨hden, hnum_pos, hq1, hden1, hdenq⟩ := mulAut_div_card_num_den_of_isPGroup hqp hGp
    exact ⟨hqp, hden, Int.natAbs_pos.mpr hnum_pos.ne', hq1, hden1, hdenq⟩
  have hratio : (Nat.card (MulAut G) : ℚ) / Nat.card G = (A : ℚ) / B := by
    rw [mulAut_div_card_eq_prod_primaryComponent]
    have hprod_eq : ∏ q ∈ P, primaryRatio G q =
        ∏ q ∈ P, (((primaryRatio G q).num.natAbs : ℚ) / ((primaryRatio G q).den : ℚ)) := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqp : q.Prime := (hq_all q hq).1
      have hnt : Nontrivial (CommGroup.primaryComponent G q) :=
        nontrivial_primaryComponent_of_mem_primeFactors hq
      have hGp : IsPGroup q (CommGroup.primaryComponent G q) :=
        CommGroup.primaryComponent.isPGroup
      have hnum_pos : 0 < (primaryRatio G q).num :=
        (mulAut_div_card_num_den_of_isPGroup hqp hGp).2.1
      have hnat : ((primaryRatio G q).num.natAbs : ℤ) = (primaryRatio G q).num :=
        Int.natAbs_of_nonneg hnum_pos.le
      conv_lhs => rw [← (primaryRatio G q).num_div_den, ← hnat, Int.cast_natCast]
    change ∏ q ∈ P, primaryRatio G q = (A : ℚ) / B
    rw [hprod_eq, Finset.prod_div_distrib]
    push_cast [A, B]
    rfl
  have hB_pos : 0 < B := Finset.prod_pos fun q _ ↦ (primaryRatio G q).pos
  have hB_dvd : B ∣ ∏ q ∈ P, q := by
    refine Finset.prod_dvd_prod_of_dvd (fun q ↦ (primaryRatio G q).den) id fun q hq ↦ ?_
    rcases (hq_all q hq).2.1 with h1 | hq'
    · rw [h1]; exact one_dvd q
    · rw [hq']; exact dvd_refl q
  have hB_sq : Squarefree B :=
    (Nat.squarefree_prod_primeFactors (Nat.card G)).squarefree_of_dvd hB_dvd
  exact ⟨hratio, hB_pos, hB_dvd, hB_sq, hq_all⟩

/-- The reduced denominator of $|\mathrm{MulAut}(G)|/|G|$ is squarefree for every finite abelian
group $G$. -/
theorem mulAut_div_card_den_squarefree (G : Type*) [CommGroup G] [Finite G] :
    Squarefree (((Nat.card (MulAut G) : ℚ) / Nat.card G).den) := by
  obtain ⟨hratio, hB_pos, _, hB_sq, _⟩ := primaryComponent_ratio_decomposition G
  exact hB_sq.squarefree_of_dvd (rat_den_dvd_of_eq_div hB_pos hratio)

/-- The reduced denominator of $|\mathrm{AddAut}(A)|/|A|$ is squarefree for every finite abelian
group $A$. -/
theorem addAut_div_card_den_squarefree (A : Type*) [AddCommGroup A] [Finite A] :
    Squarefree (((Nat.card (AddAut A) : ℚ) / Nat.card A).den) := by
  have h := mulAut_div_card_den_squarefree (Multiplicative A)
  rwa [mulAut_div_card_eq_addAut_div_card] at h

/-- If $a / b = |\mathrm{Aut}(G)|/|G|$ for a finite abelian group $G$ and coprime integers $a$ and
$b$, then $b$ is squarefree. -/
theorem theorem_one {G : Type*} [CommGroup G] [Finite G] {a b : ℤ}
    (hcop : IsCoprime a b)
    (hr : (a : ℚ) / b = (Nat.card (MulAut G) : ℚ) / Nat.card G) :
    Squarefree b := by
  let R : ℚ := (Nat.card (MulAut G) : ℚ) / Nat.card G
  have hR_pos : 0 < R := by
    have h1 : (0 : ℚ) < Nat.card (MulAut G) := Nat.cast_pos.mpr Nat.card_pos
    have h2 : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
    exact div_pos h1 h2
  have hb_ne : b ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, div_zero] at hr
    exact hR_pos.ne hr
  have hsq_den : Squarefree R.den := mulAut_div_card_den_squarefree G
  have hcop_nat : Nat.Coprime a.natAbs b.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have hden_eq : R.den = b.natAbs := by
    by_cases hb_pos : 0 < b
    · have hrat : R = ((a : ℚ) / (b : ℚ)) := hr.symm
      have hden := Rat.den_div_eq_of_coprime hb_pos hcop_nat
      have hden' : (R.den : ℤ) = b := by
        calc (R.den : ℤ) = ((a / b : ℚ).den : ℤ) := by exact_mod_cast congrArg Rat.den hrat
          _ = b := hden
      have hb_nonneg : 0 ≤ b := hb_pos.le
      exact Int.ofNat.inj (by simpa [Int.natAbs_of_nonneg hb_nonneg] using hden')
    · have hb_neg : 0 < -b := by omega
      have hcop_neg : Nat.Coprime (-a).natAbs (-b).natAbs := by simpa using hcop_nat
      have hrat : R = (((-a : ℤ) : ℚ) / ((-b : ℤ) : ℚ)) := by
        dsimp [R]
        rw [← hr]
        exact (neg_div_neg_eq _ _).symm
      have hden := Rat.den_div_eq_of_coprime hb_neg hcop_neg
      have hden' : (R.den : ℤ) = -b := by
        calc (R.den : ℤ) = (((-a : ℤ) / (-b : ℤ) : ℚ).den : ℤ) := by
              exact_mod_cast congrArg Rat.den hrat
          _ = -b := hden
      have hb_nonpos : b ≤ 0 := le_of_not_gt hb_pos
      exact Int.ofNat.inj (by simpa [Int.ofNat_natAbs_of_nonpos hb_nonpos] using hden')
  rw [← Int.squarefree_natAbs, ← hden_eq]
  exact hsq_den

/-- Natural-number formulation of squarefreeness of the denominator: if
$a / b = |\mathrm{Aut}(G)|/|G|$ for coprime natural numbers $a$ and $b$, then $b$ is squarefree. -/
theorem theorem_one_nat {G : Type*} [CommGroup G] [Finite G] {a b : ℕ}
    (hcop : Nat.Coprime a b)
    (hr : (a : ℚ) / b = (Nat.card (MulAut G) : ℚ) / Nat.card G) :
    Squarefree b := by
  have hcop_int : IsCoprime (a : ℤ) (b : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
  have hr' : ((a : ℤ) : ℚ) / ((b : ℤ) : ℚ) = (Nat.card (MulAut G) : ℚ) / Nat.card G := by
    simpa only [Int.cast_natCast] using hr
  have hsq_int : Squarefree (b : ℤ) := theorem_one hcop_int hr'
  simpa [Int.squarefree_natAbs] using hsq_int

/-- Additive formulation of squarefreeness of the denominator: if $a / b = |\mathrm{AddAut}(A)|/|A|$
for coprime integers $a$ and $b$, then $b$ is squarefree. -/
theorem theorem_one_add {A : Type*} [AddCommGroup A] [Finite A] {a b : ℤ}
    (hcop : IsCoprime a b)
    (hr : (a : ℚ) / b = (Nat.card (AddAut A) : ℚ) / Nat.card A) :
    Squarefree b := by
  have hr' : (a : ℚ) / b =
      (Nat.card (MulAut (Multiplicative A)) : ℚ) / Nat.card (Multiplicative A) := by
    rwa [mulAut_div_card_eq_addAut_div_card]
  exact theorem_one hcop hr'

end TheoremOne

/-! ### 2. Impossibility of odd prime ratios -/

section TheoremThree

private lemma two_dvd_sub_one_of_prime_ne_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    2 ∣ q - 1 := by
  have hodd : Odd q := hq.odd_of_ne_two hq2
  rcases hodd with ⟨k, rfl⟩
  exact ⟨k, by omega⟩

private lemma coprime_sub_one_prime' {q : ℕ} (hq : q.Prime) : Nat.Coprime (q - 1) q :=
  (hq.coprime_iff_not_dvd.mpr fun h ↦ by
    have := hq.one_lt
    exact absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) h) (by omega)).symm

private lemma coprime_sq_sub_one_mul_add_one_prime {q : ℕ} (hq : q.Prime) :
    Nat.Coprime ((q - 1) ^ 2 * (q + 1)) q := by
  have h1 := coprime_sub_one_prime' hq
  have h2 : Nat.Coprime (q + 1) q :=
    (hq.coprime_iff_not_dvd.mpr fun h ↦ hq.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp h)).symm
  exact (h1.pow_left 2).mul_left h2

/-- No odd prime $p$ ($p \neq 2$) can equal $|\mathrm{MulAut}(G)|/|G|$ for any finite abelian group
$G$. -/
theorem theorem_three_ne_two {G : Type*} [CommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (Nat.card (MulAut G) : ℚ) / Nat.card G ≠ p := by
  intro hr
  set P := (Nat.card G).primeFactors
  set A := ∏ q ∈ P, (primaryRatio G q).num.natAbs
  set B := ∏ q ∈ P, (primaryRatio G q).den
  obtain ⟨hratio, hB_pos, _, hB_sq, hq_all⟩ := primaryComponent_ratio_decomposition G
  have hA_eq : A = p * B := by
    have hq : (A : ℚ) / (B : ℚ) = (p : ℚ) := by rw [← hratio, hr]
    have hB_ne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
    have hq' : (A : ℚ) = (p : ℚ) * (B : ℚ) := (div_eq_iff hB_ne).mp hq
    exact_mod_cast hq'
  have h4_ndvd_A : ¬ 4 ∣ A := by
    intro h4A
    rw [hA_eq] at h4A
    have h2ndvd_p : ¬ 2 ∣ p := by
      intro h2p
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    have hcop4p : Nat.Coprime 4 p :=
      by simpa using (Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd_p).pow_left 2
    have h4B : 4 ∣ B := hcop4p.dvd_of_dvd_mul_left h4A
    have h22 : 2 * 2 ∣ B := by simpa only [show (2 * 2 : ℕ) = 4 by decide] using h4B
    have hunit : IsUnit (2 : ℕ) := hB_sq 2 h22
    rw [Nat.isUnit_iff] at hunit
    omega
  have hodd_factor : ∀ q ∈ P, q ≠ 2 →
      (primaryRatio G q).den = q ∧ (primaryRatio G q).num.natAbs = q - 1 ∧
        primaryRatio G q = ((q : ℚ) - 1) / q := by
    intro q hq hq2
    obtain ⟨hqp, hden_cases, _, _, hden1, hdenq⟩ := hq_all q hq
    have h2q1 : 2 ∣ q - 1 := two_dvd_sub_one_of_prime_ne_two hqp hq2
    have ha_dvd_A : (primaryRatio G q).num.natAbs ∣ A := Finset.dvd_prod_of_mem _ hq
    have hbq : (primaryRatio G q).den = q := by
      rcases hden_cases with h1 | hq'
      · exfalso
        have h4q1 : 4 ∣ (q - 1) ^ 2 := by
          obtain ⟨t, ht⟩ := h2q1
          exact ⟨t ^ 2, by rw [ht]; ring⟩
        exact h4_ndvd_A (dvd_trans h4q1 (dvd_trans (hden1 h1) ha_dvd_A))
      · exact hq'
    have hrq : primaryRatio G q = ((q : ℚ) - 1) / q := by
      rcases hdenq hbq with hr1 | hr2
      · exact hr1
      · exfalso
        have hqp_ge1 : 1 ≤ q := hqp.one_lt.le
        have hr2' : primaryRatio G q = (((q - 1) ^ 2 * (q + 1) : ℕ) : ℚ) / (q : ℕ) := by
          rw [hr2]; push_cast [Nat.cast_sub hqp_ge1]; rfl
        have hnum : (primaryRatio G q).num = (((q - 1) ^ 2 * (q + 1) : ℕ) : ℤ) := by
          rw [hr2']
          exact rat_num_of_nat_div_coprime hqp.pos (coprime_sq_sub_one_mul_add_one_prime hqp)
        have haq : (primaryRatio G q).num.natAbs = (q - 1) ^ 2 * (q + 1) := by
          rw [hnum]
          exact Int.natAbs_natCast _
        have h4q1 : 4 ∣ (q - 1) ^ 2 := by
          obtain ⟨t, ht⟩ := h2q1
          exact ⟨t ^ 2, by rw [ht]; ring⟩
        exact h4_ndvd_A (dvd_trans h4q1 (dvd_trans (dvd_mul_right _ _) (haq ▸ ha_dvd_A)))
    have hnum1 : (primaryRatio G q).num = ((q - 1 : ℕ) : ℤ) := by
      have hrq' : primaryRatio G q = ((q - 1 : ℕ) : ℚ) / (q : ℕ) := by
        rw [hrq]; push_cast [Nat.cast_sub hqp.one_lt.le]; rfl
      rw [hrq']
      exact rat_num_of_nat_div_coprime hqp.pos (coprime_sub_one_prime' hqp)
    exact ⟨hbq, by rw [hnum1]; exact Int.natAbs_natCast _, hrq⟩
  set P_odd := P.filter (· ≠ 2)
  have hP_odd_card : P_odd.card ≤ 1 := by
    by_contra! hgt
    obtain ⟨q₁, hq1, q₂, hq2, hne⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_filter] at hq1 hq2
    have h2_1 : 2 ∣ (primaryRatio G q₁).num.natAbs :=
      dvd_trans (two_dvd_sub_one_of_prime_ne_two (hq_all q₁ hq1.1).1 hq1.2)
        (hq_all q₁ hq1.1).2.2.2.1
    have h2_2 : 2 ∣ (primaryRatio G q₂).num.natAbs :=
      dvd_trans (two_dvd_sub_one_of_prime_ne_two (hq_all q₂ hq2.1).1 hq2.2)
        (hq_all q₂ hq2.1).2.2.2.1
    have hprod_dvd : (primaryRatio G q₁).num.natAbs * (primaryRatio G q₂).num.natAbs ∣ A := by
      dsimp only [A]
      rw [← Finset.mul_prod_erase P (fun q ↦ (primaryRatio G q).num.natAbs) hq1.1,
        ← Finset.mul_prod_erase (P.erase q₁) (fun q ↦ (primaryRatio G q).num.natAbs)
          (Finset.mem_erase.mpr ⟨hne.symm, hq2.1⟩), ← mul_assoc]
      exact dvd_mul_right _ _
    have h4_prod : 4 ∣ (primaryRatio G q₁).num.natAbs * (primaryRatio G q₂).num.natAbs := by
      simpa [show (4 : ℕ) = 2 * 2 by decide] using mul_dvd_mul h2_1 h2_2
    exact h4_ndvd_A (dvd_trans h4_prod hprod_dvd)
  have hP_odd_cases : P_odd = ∅ ∨ ∃ q, P_odd = {q} := by
    have hle : P_odd.card = 0 ∨ P_odd.card = 1 := by omega
    rcases hle with h0 | h1
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · exact Or.inr (Finset.card_eq_one.mp h1)
  by_cases h2P : 2 ∈ P
  · rcases hP_odd_cases with h_empty | ⟨q, h_single⟩
    · have hP_eq : P = {2} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hx2
          have : x ∈ P_odd := Finset.mem_filter.mpr ⟨hx, hx2⟩
          rw [h_empty] at this
          simp at this
        · rintro rfl; exact h2P
      have hG2_nt : Nontrivial (CommGroup.primaryComponent G 2) :=
        nontrivial_primaryComponent_of_mem_primeFactors h2P
      have hG2_p : IsPGroup 2 (CommGroup.primaryComponent G 2) :=
        CommGroup.primaryComponent.isPGroup
      have hr2_eq : primaryRatio G 2 = p := by
        rw [← hr, mulAut_div_card_eq_prod_primaryComponent]
        change primaryRatio G 2 = ∏ x ∈ P, primaryRatio G x
        rw [hP_eq, Finset.prod_singleton]
      rcases pgroup_aut_div_card_cases Nat.prime_two hG2_p with
        ⟨_, hval⟩ | ⟨_, hval⟩ | ⟨_, hval⟩ | ⟨_, hval⟩ | ⟨m, _, hdvd, hval⟩
      · have hq : (p : ℚ) = 1 / 2 := by rw [← hr2_eq, primaryRatio_def, hval]; norm_num
        have hp_ge3 : (3 : ℚ) ≤ p := by
          have : 3 ≤ p := by have := hp.two_le; omega
          exact_mod_cast this
        linarith
      · have hq : (p : ℚ) = 3 / 2 := by rw [← hr2_eq, primaryRatio_def, hval]; norm_num
        have : 2 * p = 3 := by exact_mod_cast (by linarith : (2 : ℚ) * p = 3)
        omega
      · have hq : (p : ℚ) = 1 := by rw [← hr2_eq, primaryRatio_def, hval]; norm_num
        have : p = 1 := by exact_mod_cast hq
        exact hp.ne_one this
      · have hq : (p : ℚ) = 21 := by rw [← hr2_eq, primaryRatio_def, hval]; norm_num
        have : p = 21 := by exact_mod_cast hq
        subst this
        exact absurd hp (by decide)
      · have hq : (p : ℚ) = m := by rw [← hr2_eq, primaryRatio_def, hval]
        have hm : p = m := by exact_mod_cast hq
        rw [← hm] at hdvd
        have h2p : 2 ∣ p := dvd_trans (by decide : 2 ∣ 2 * (2 - 1) ^ 2) hdvd
        exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    · have hq_mem : q ∈ P_odd := by rw [h_single]; exact Finset.mem_singleton_self q
      rw [Finset.mem_filter] at hq_mem
      have hqP : q ∈ P := hq_mem.1
      have hq2 : q ≠ 2 := hq_mem.2
      have hP_eq : P = {2, q} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hx2 : x = 2
          · exact Or.inl hx2
          · have : x ∈ P_odd := Finset.mem_filter.mpr ⟨hx, hx2⟩
            rw [h_single, Finset.mem_singleton] at this
            exact Or.inr this
        · rintro (rfl | rfl)
          · exact h2P
          · exact hqP
      obtain ⟨hqp, _, _, _, _, _⟩ := hq_all q hqP
      obtain ⟨hbq, haq, hrq⟩ := hodd_factor q hqP hq2
      have hA_prod : A = (primaryRatio G 2).num.natAbs * (q - 1) := by
        dsimp [A]
        rw [hP_eq, Finset.prod_pair hq2.symm, haq]
      have hB_prod : B = (primaryRatio G 2).den * q := by
        dsimp [B]
        rw [hP_eq, Finset.prod_pair hq2.symm, hbq]
      have heq_nat : (primaryRatio G 2).num.natAbs * (q - 1) =
          p * ((primaryRatio G 2).den * q) := by
        rw [← hA_prod, ← hB_prod, hA_eq]
      have h2_q1 : 2 ∣ q - 1 := two_dvd_sub_one_of_prime_ne_two hqp hq2
      have h2_rhs : 2 ∣ p * ((primaryRatio G 2).den * q) :=
        dvd_trans (dvd_mul_of_dvd_right h2_q1 _) heq_nat.dvd
      have h2_ndvd_p : ¬ 2 ∣ p := fun h2p ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
      have h2_ndvd_q : ¬ 2 ∣ q := fun h2q ↦
        hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h2q).symm
      have h2_dvd_b2q : 2 ∣ (primaryRatio G 2).den * q :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_p).dvd_of_dvd_mul_left h2_rhs
      have h2_dvd_b2 : 2 ∣ (primaryRatio G 2).den :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_q).dvd_of_dvd_mul_right h2_dvd_b2q
      obtain ⟨_, hb2_cases, _, _, _, hb2_eq⟩ := hq_all 2 h2P
      have hb2 : (primaryRatio G 2).den = 2 := by
        rcases hb2_cases with h1 | h2
        · exfalso; rw [h1] at h2_dvd_b2; omega
        · exact h2
      have ha2_cases : (primaryRatio G 2).num.natAbs = 1 ∨ (primaryRatio G 2).num.natAbs = 3 := by
        rcases hb2_eq hb2 with hr1 | hr3
        · left
          have hr1' : primaryRatio G 2 = ((1 : ℕ) : ℚ) / (2 : ℕ) := by rw [hr1]; norm_num
          have hnum : (primaryRatio G 2).num = 1 := by
            rw [hr1']
            exact rat_num_of_nat_div_coprime (by decide) (by decide)
          rw [hnum]; decide
        · right
          have hr3' : primaryRatio G 2 = ((3 : ℕ) : ℚ) / (2 : ℕ) := by rw [hr3]; norm_num
          have hnum : (primaryRatio G 2).num = 3 := by
            rw [hr3']
            exact rat_num_of_nat_div_coprime (by decide) (by decide)
          rw [hnum]; decide
      rw [hb2] at heq_nat
      rcases ha2_cases with ha1 | ha3
      · rw [ha1, one_mul] at heq_nat
        have hlt : q - 1 < 2 * q := by omega
        have hle : 2 * q ≤ p * (2 * q) := Nat.le_mul_of_pos_left _ hp.pos
        omega
      · rw [ha3] at heq_nat
        have hqdvd : q ∣ 3 * (q - 1) := by
          refine ⟨2 * p, ?_⟩
          linarith
        have hq_dvd_3 : q ∣ 3 := (coprime_sub_one_prime' hqp).symm.dvd_of_dvd_mul_right hqdvd
        have hq_le : q ≤ 3 := Nat.le_of_dvd (by decide) hq_dvd_3
        have hq_ge : 3 ≤ q := by have := hqp.two_le; omega
        have hq3 : q = 3 := by omega
        subst hq3
        have hp1 : p = 1 := by omega
        exact hp.ne_one hp1
  · rcases hP_odd_cases with h_empty | ⟨q, h_single⟩
    · have hP_eq : P = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hx2 : x ≠ 2 := fun h ↦ h2P (h ▸ hx)
        have : x ∈ P_odd := Finset.mem_filter.mpr ⟨hx, hx2⟩
        rw [h_empty] at this
        simp at this
      have hA1 : A = 1 := by dsimp [A]; rw [hP_eq, Finset.prod_empty]
      have hB1 : B = 1 := by dsimp [B]; rw [hP_eq, Finset.prod_empty]
      rw [hA1, hB1, mul_one] at hA_eq
      exact hp.ne_one hA_eq.symm
    · have hq_mem : q ∈ P_odd := by rw [h_single]; exact Finset.mem_singleton_self q
      rw [Finset.mem_filter] at hq_mem
      have hqP : q ∈ P := hq_mem.1
      have hq2 : q ≠ 2 := hq_mem.2
      have hP_eq : P = {q} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hx2 : x ≠ 2 := fun h ↦ h2P (h ▸ hx)
          have : x ∈ P_odd := Finset.mem_filter.mpr ⟨hx, hx2⟩
          rw [h_single, Finset.mem_singleton] at this
          exact this
        · rintro rfl; exact hqP
      obtain ⟨hqp, _, _, _, _, _⟩ := hq_all q hqP
      obtain ⟨hbq, haq, _⟩ := hodd_factor q hqP hq2
      have hA_single : A = q - 1 := by dsimp [A]; rw [hP_eq, Finset.prod_singleton, haq]
      have hB_single : B = q := by dsimp [B]; rw [hP_eq, Finset.prod_singleton, hbq]
      rw [hA_single, hB_single] at hA_eq
      have hle : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
      have hq_pos : 0 < q := hqp.pos
      omega

/-- No odd prime $p$ can equal $|\mathrm{MulAut}(G)|/|G|$ for any finite abelian group $G$. -/
theorem theorem_three {G : Type*} [CommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) :
    (Nat.card (MulAut G) : ℚ) / Nat.card G ≠ p :=
  theorem_three_ne_two hp fun h2 ↦ (by decide : ¬ Odd 2) (h2 ▸ hodd)

/-- Additive form: no odd prime $p$ can equal $|\mathrm{AddAut}(A)|/|A|$ for any finite abelian
group $A$. -/
theorem theorem_three_add {A : Type*} [AddCommGroup A] [Finite A] {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) :
    (Nat.card (AddAut A) : ℚ) / Nat.card A ≠ p := by
  have h := theorem_three (G := Multiplicative A) hp hodd
  rwa [mulAut_div_card_eq_addAut_div_card] at h

end TheoremThree

/-! ### 3. Negative answer to Question / Kourovka #21.97 (`An_Answer.tex`, lines 106--111) -/

section QuestionAnswer

/-- Explicit counterexample via squarefree denominators: no finite abelian group $G$ has
$|\mathrm{Aut}(G)|/|G| = 1/4$. -/
theorem not_exists_aut_div_card_eq_one_div_four.{u} :
    ¬ ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G),
      (Nat.card (MulAut G) : ℚ) / Nat.card G = 1 / 4 := by
  rintro ⟨G, _, _, hr⟩
  have hsq : Squarefree (4 : ℤ) :=
    theorem_one (a := 1) (b := 4) isCoprime_one_left (by simpa using hr.symm)
  exact absurd (hsq 2 (by decide)) (by decide)

/-- Negative answer to Question (Kourovka #21.97) for finite abelian groups: not every positive
rational number equals $|\mathrm{Aut}(G)|/|G|$ for some finite abelian group $G$. -/
theorem negative_answer_question.{u} :
    ¬ ∀ r : ℚ, 0 < r →
      ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G),
        (Nat.card (MulAut G) : ℚ) / Nat.card G = r := by
  intro h
  obtain ⟨G, _, _, hr⟩ := h 3 (by norm_num)
  exact theorem_three (by decide : Nat.Prime 3) (by decide : Odd 3) (by simpa using hr)

/-- Additive negative answer to Question (Kourovka #21.97) for finite abelian groups. -/
theorem negative_answer_question_add.{u} :
    ¬ ∀ r : ℚ, 0 < r →
      ∃ (A : Type u) (_ : AddCommGroup A) (_ : Finite A),
        (Nat.card (AddAut A) : ℚ) / Nat.card A = r := by
  intro h
  obtain ⟨A, _, _, hr⟩ := h 3 (by norm_num)
  exact theorem_three_add (by decide : Nat.Prime 3) (by decide : Odd 3) (by simpa using hr)

end QuestionAnswer

/-! ### 4. Multi-regime non-vacuity and sharpness witnesses -/

section NonVacuity

private def additiveMultiplicativeAddEquiv (A : Type*) [Add A] :
    Additive (Multiplicative A) ≃+ A where
  toFun x := x.toMul.toAdd
  invFun a := Additive.ofMul (Multiplicative.ofAdd a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma card_addAut_zmod_three_prod_five :
    Nat.card (AddAut (ZMod 3 × ZMod 5)) = 8 := by
  have hcop : Nat.Coprime (Nat.card (ZMod 3)) (Nat.card (ZMod 5)) := by
    simp_rw [Nat.card_zmod]; decide
  rw [AddAut.card_prod_of_coprime hcop, IsAddCyclic.card_addAut (ZMod 3),
    IsAddCyclic.card_addAut (ZMod 5)]
  simp_rw [Nat.card_zmod]
  decide

/-- Concrete multi-prime finite abelian group witness for squarefree denominator:
$G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z} \times
\mathbb{Z}/5\mathbb{Z})$ satisfies $|\mathrm{Aut}(G)|/|G| = 4/15$ with $\mathrm{Squarefree}\,15$,
and small powers of $2$ ($1, 2, 4, 8$) are realized via `theorem_two`. -/
theorem nonvacuity_multi_prime_ratio :
    (Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 3 × ZMod 5))) : ℚ) /
        Nat.card (Multiplicative (ZMod 2 × ZMod 3 × ZMod 5)) = 4 / 15 ∧
      Squarefree (15 : ℤ) ∧
      (∀ k < 4, ∃ (G : Type) (_ : CommGroup G) (_ : Finite G),
        (Nat.card (MulAut G) : ℚ) / Nat.card G = (2 : ℚ) ^ k) := by
  have hratio :
      (Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 3 × ZMod 5))) : ℚ) /
        Nat.card (Multiplicative (ZMod 2 × ZMod 3 × ZMod 5)) = 4 / 15 := by
    rw [mulAut_div_card_eq_addAut_div_card,
      addAut_div_card_congr (additiveMultiplicativeAddEquiv (ZMod 2 × ZMod 3 × ZMod 5))]
    have hcop : Nat.Coprime (Nat.card (ZMod 2)) (Nat.card (ZMod 3 × ZMod 5)) := by
      rw [Nat.card_prod]
      simp_rw [Nat.card_zmod]
      decide
    rw [addAut_div_card_prod_of_coprime hcop, IsAddCyclic.card_addAut (ZMod 2),
      card_addAut_zmod_three_prod_five, Nat.card_prod]
    simp_rw [Nat.card_zmod]
    norm_num
  have h415 : ((4 : ℤ) : ℚ) / (15 : ℤ) =
      (Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 3 × ZMod 5))) : ℚ) /
        Nat.card (Multiplicative (ZMod 2 × ZMod 3 × ZMod 5)) := by
    rw [hratio]
    norm_num
  have hsq : Squarefree (15 : ℤ) :=
    theorem_one (a := 4) (b := 15) (by decide : IsCoprime (4 : ℤ) 15) h415
  exact ⟨hratio, hsq, fun k _ ↦ theorem_two k⟩

private lemma not_isCyclic_fin4_zmod3 : ¬ IsCyclic (Multiplicative (Fin 4 → ZMod 3)) := by
  intro hc
  rw [isCyclic_iff_exists_orderOf_eq_natCard] at hc
  obtain ⟨g, hg⟩ := hc
  have hcard : Nat.card (Multiplicative (Fin 4 → ZMod 3)) = 81 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    decide
  have hpow3 : g ^ 3 = 1 := by
    change Multiplicative.ofAdd (3 • g.toAdd) = 1
    have hzero : (3 • g.toAdd) = 0 := by
      ext i
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      rw [show (3 : ZMod 3) = 0 by decide, zero_mul, Pi.zero_apply]
    rw [hzero]
    rfl
  have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one hpow3
  rw [hg, hcard] at hdvd
  omega

private lemma not_iso_zmod_prod_pow_fin4_zmod3 (i : ℕ) (hi : 1 < i) :
    ¬ Nonempty (Multiplicative (Fin 4 → ZMod 3) ≃* Multiplicative (ZMod 3 × ZMod (3 ^ i))) := by
  rintro ⟨e⟩
  have hcard1 : Nat.card (Multiplicative (Fin 4 → ZMod 3)) = 81 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    decide
  have hne0 : NeZero (3 ^ i) := ⟨pow_ne_zero i (by decide)⟩
  have hcard2 : Nat.card (Multiplicative (ZMod 3 × ZMod (3 ^ i))) = 3 * 3 ^ i := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod]
    simp_rw [Nat.card_zmod]
  have hcards : 81 = 3 * 3 ^ i := by
    rw [← hcard1, ← hcard2]
    exact Nat.card_congr e.toEquiv
  have hi3 : i = 3 := by
    have hpow : 3 ^ i = 3 ^ 3 := by omega
    exact (Nat.pow_right_injective (by decide : 1 < 3)) hpow
  subst hi3
  let y : Multiplicative (ZMod 3 × ZMod (3 ^ 3)) := Multiplicative.ofAdd (0, 1)
  have hy3 : y ^ 3 ≠ 1 := by
    intro h
    have hadd : (3 • (0, (1 : ZMod (3 ^ 3)))) = (0, 0) := by
      simpa [y] using congrArg Multiplicative.toAdd h
    have h2 : (3 : ZMod 27) = 0 := by
      simpa [nsmul_eq_mul] using congrArg Prod.snd hadd
    exact absurd h2 (by decide)
  let x := e.symm y
  have hx3 : x ^ 3 = 1 := by
    change Multiplicative.ofAdd (3 • x.toAdd) = 1
    have hzero : (3 • x.toAdd) = 0 := by
      ext j
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      rw [show (3 : ZMod 3) = 0 by decide, zero_mul, Pi.zero_apply]
    rw [hzero]
    rfl
  have : y ^ 3 = 1 := by
    calc y ^ 3 = (e x) ^ 3 := by simp [x]
      _ = e (x ^ 3) := (map_pow e x 3).symm
      _ = e 1 := by rw [hx3]
      _ = 1 := map_one e
  exact hy3 this

/-- Intended-domain non-vacuity across all five $p$-group classification regimes (illustrated at
$p = 3$ on $\mathbb{Z}/3\mathbb{Z}$, $(\mathbb{Z}/3\mathbb{Z})^2$,
$\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z}$, $(\mathbb{Z}/3\mathbb{Z})^3$, and
$(\mathbb{Z}/3\mathbb{Z})^4$). -/
theorem nonvacuity_pgroup_regimes_three :
    ((Nat.card (MulAut (Multiplicative (ZMod 3))) : ℚ) /
        Nat.card (Multiplicative (ZMod 3)) = 2 / 3) ∧
      ((Nat.card (MulAut (Multiplicative (ZMod 3 × ZMod 3))) : ℚ) /
        Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 16 / 3) ∧
      ((Nat.card (MulAut (Multiplicative (ZMod 3 × ZMod 9))) : ℚ) /
        Nat.card (Multiplicative (ZMod 3 × ZMod 9)) = 4) ∧
      ((Nat.card (MulAut (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3))) : ℚ) /
        Nat.card (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) = 416) ∧
      (∃ q : ℕ, 0 < q ∧ 3 * (3 - 1) ^ 2 ∣ q ∧
        (Nat.card (MulAut (Multiplicative (Fin 4 → ZMod 3))) : ℚ) /
          Nat.card (Multiplicative (Fin 4 → ZMod 3)) = q) := by
  have hp : Nat.Prime 3 := by decide
  have h1 : (Nat.card (MulAut (Multiplicative (ZMod 3))) : ℚ) /
      Nat.card (Multiplicative (ZMod 3)) = 2 / 3 := by
    have hP : IsPGroup 3 (Multiplicative (ZMod 3)) := IsPGroup.iff_card.mpr ⟨1, by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one]⟩
    have hcyc : IsCyclic (Multiplicative (ZMod 3)) :=
      (isAddCyclic_additive_iff).mp (inferInstance : IsAddCyclic (ZMod 3))
    rw [mulAut_div_card_of_isCyclic hp hP]
    norm_num
  have h2 : (Nat.card (MulAut (Multiplicative (ZMod 3 × ZMod 3))) : ℚ) /
      Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 16 / 3 := by
    rw [mulAut_div_card_of_mulEquiv_zmod_prod_zmod hp ⟨MulEquiv.refl _⟩]
    norm_num
  have h3 : (Nat.card (MulAut (Multiplicative (ZMod 3 × ZMod 9))) : ℚ) /
      Nat.card (Multiplicative (ZMod 3 × ZMod 9)) = 4 := by
    have heq : (9 : ℕ) = 3 ^ 2 := by norm_num
    let e : Multiplicative (ZMod 3 × ZMod 9) ≃* Multiplicative (ZMod 3 × ZMod (3 ^ 2)) :=
      AddEquiv.toMultiplicative
        (AddEquiv.prodCongr (AddEquiv.refl _) (ZMod.ringEquivCongr heq).toAddEquiv)
    rw [mulAut_div_card_of_mulEquiv_zmod_prod_zmod_pow hp (by decide : 1 < 2) ⟨e⟩]
    norm_num
  have h4 : (Nat.card (MulAut (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3))) : ℚ) /
      Nat.card (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) = 416 := by
    rw [mulAut_div_card_of_mulEquiv_zmod_cube hp ⟨MulEquiv.refl _⟩]
    norm_num
  have h5 : ∃ q : ℕ, 0 < q ∧ 3 * (3 - 1) ^ 2 ∣ q ∧
      (Nat.card (MulAut (Multiplicative (Fin 4 → ZMod 3))) : ℚ) /
        Nat.card (Multiplicative (Fin 4 → ZMod 3)) = q := by
    have hP : IsPGroup 3 (Multiplicative (Fin 4 → ZMod 3)) := IsPGroup.iff_card.mpr ⟨4, by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]⟩
    have hcard : Nat.card (Multiplicative (Fin 4 → ZMod 3)) = 81 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      decide
    have hnot2 : ¬ Nonempty
        (Multiplicative (Fin 4 → ZMod 3) ≃* Multiplicative (ZMod 3 × ZMod 3)) := by
      rintro ⟨e⟩
      have := Nat.card_congr e.toEquiv
      rw [hcard, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod] at this
      omega
    have hnot4 : ¬ Nonempty
        (Multiplicative (Fin 4 → ZMod 3) ≃* Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) := by
      rintro ⟨e⟩
      have := Nat.card_congr e.toEquiv
      rw [hcard, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod,
        Nat.card_zmod] at this
      omega
    exact prop_class_other hp hP not_isCyclic_fin4_zmod3 hnot2 not_iso_zmod_prod_pow_fin4_zmod3
      hnot4
  exact ⟨h1, h2, h3, h4, h5⟩

end NonVacuity

end Papers.arxiv_2603_29299
