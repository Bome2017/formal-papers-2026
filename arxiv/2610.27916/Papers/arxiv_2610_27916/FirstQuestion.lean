module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mircea Cimpoeas, Mehrdad Nasernejad, Ayesha
   Asloob Qureshi, "On the Fluctuations of Associated Primes and Depths of Powers of Monomial
   Ideals", arXiv:2610.27916, https://arxiv.org/abs/2610.27916. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27916.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Construction for the First Question (Section 2)

This module formalizes the Section 2 family of trivariate monomial ideals `I(p, q)` and
`I_{α, β} ⊂ K[x, y, z]` answering Question 1.3 of *On the Fluctuations
of Associated Primes and Depths of Powers of Monomial Ideals* (`arXiv:2610.27916`), together with
the associated-prime classification (Lemmas 2.3–2.4 and Theorem 2.5) and depth-fluctuation
corollary (Corollary 2.7).

## Main declarations

- `Papers.arxiv_2610_27916.idealPQ` (`\eqref{eq:Ipq}`),
  `Papers.arxiv_2610_27916.firstRangeParam`,
  `Papers.arxiv_2610_27916.firstQuestionIdeal`
- `Papers.arxiv_2610_27916.firstQuestionStart`,
  `Papers.arxiv_2610_27916.firstQuestionEnd`,
  `Papers.arxiv_2610_27916.IsFirstQuestionAttainable`,
  `Papers.arxiv_2610_27916.firstQuestionBlockVal` (`\eqref{eq:Fh}`),
  `Papers.arxiv_2610_27916.firstQuestionMinZ`
- `Papers.arxiv_2610_27916.minimalMonomialExponents_idealPQ_pow`,
  `Papers.arxiv_2610_27916.not_mem_associatedPrimes_idealPQ_pow_iff` (`\eqref{eq:Ctcriterion}`)
- `Papers.arxiv_2610_27916.mem_associatedPrimes_firstRangeOne_pow`
- `Papers.arxiv_2610_27916.mem_associatedPrimes_firstRangeTwo_pow`
- `Papers.arxiv_2610_27916.minimalPrimes_firstQuestionIdeal`,
  `Papers.arxiv_2610_27916.associatedPrimes_firstQuestionIdeal_pow`,
  `Papers.arxiv_2610_27916.exists_monomialIdeal_question_one`
- `Papers.arxiv_2610_27916.depth_firstQuestionIdeal_pow`,
  `Papers.arxiv_2610_27916.hasAssFluctuation_firstQuestionIdeal`,
  `Papers.arxiv_2610_27916.hasDepthFluctuation_firstQuestionIdeal`

## Source correspondence

Cites `MANUSCRIPT-CNQ.tex` (`arXiv:2610.27916`):

- Section 1 (, lines 163–173): `exists_monomialIdeal_question_one`.
- Section 2 (`\eqref{eq:Ipq}`, `\eqref{eq:Ctcriterion}`, `\eqref{eq:Fh}`, lines 279–367):
  `idealPQ`, `firstQuestionBlockVal`, `firstQuestionMinZ`,
  `minimalMonomialExponents_idealPQ_pow`, `not_mem_associatedPrimes_idealPQ_pow_iff`.
- Section 2 (, lines 371–490):
  `mem_associatedPrimes_firstRangeOne_pow`.
- Section 2 (, lines 494–631):
  `mem_associatedPrimes_firstRangeTwo_pow`.
- Section 2 (, , lines 638–687):
  `firstRangeParam`, `firstQuestionIdeal`, `minimalPrimes_firstQuestionIdeal`,
  `associatedPrimes_firstQuestionIdeal_pow`.
- Section 2 (, lines 711–746): `depth_firstQuestionIdeal_pow`,
  `hasAssFluctuation_firstQuestionIdeal`, `hasDepthFluctuation_firstQuestionIdeal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27916

open MvPolynomial

/-! ### 1. Construction `I(p, q)`, Parameters, and Block Value Functions -/

section Defs

/-- The five-generator trivariate monomial ideal
`I(p, q) = (x^(β+3), x^(β+2) y, x^(β+1) y^2 z^q, x y^(β+2) z^(β p), y^(β+3) z^((β+1) p))`
(`\eqref{eq:Ipq}`). -/
noncomputable def idealPQ (K : Type*) [CommSemiring K] (β p q : ℕ) :
    Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span
    {trivarMon K (β + 3) 0 0, trivarMon K (β + 2) 1 0, trivarMon K (β + 1) 2 q,
      trivarMon K 1 (β + 2) (β * p), trivarMon K 0 (β + 3) ((β + 1) * p)}

lemma idealPQ_def (K : Type*) [CommSemiring K] (β p q : ℕ) :
    idealPQ K β p q =
      Ideal.span
        {trivarMon K (β + 3) 0 0, trivarMon K (β + 2) 1 0, trivarMon K (β + 1) 2 q,
          trivarMon K 1 (β + 2) (β * p), trivarMon K 0 (β + 3) ((β + 1) * p)} := by
  rfl

/-- Parameter pair `(p, q)` selecting the first-range or second-range construction for
`1 ≤ α < β`: `(α, β)` when `2 * α ≤ β + 1`, and `(β + 1 - α, 2 * (β + 1 - α) - 1)` otherwise. -/
def firstRangeParam (α β : ℕ) : ℕ × ℕ :=
  if 2 * α ≤ β + 1 then (α, β) else (β + 1 - α, 2 * (β + 1 - α) - 1)

lemma firstRangeParam_def (α β : ℕ) :
    firstRangeParam α β =
      if 2 * α ≤ β + 1 then (α, β) else (β + 1 - α, 2 * (β + 1 - α) - 1) := by
  rfl

/-- The monomial ideal `I_{α, β} ⊂ K[x, y, z]` answering the first question for `1 ≤ α < β`. -/
noncomputable def firstQuestionIdeal (K : Type*) [CommSemiring K] (α β : ℕ) :
    Ideal (MvPolynomial (Fin 3) K) :=
  idealPQ K β (firstRangeParam α β).1 (firstRangeParam α β).2

lemma firstQuestionIdeal_def (K : Type*) [CommSemiring K] (α β : ℕ) :
    firstQuestionIdeal K α β =
      idealPQ K β (firstRangeParam α β).1 (firstRangeParam α β).2 := by
  rfl

/-- Left endpoint `S_h = h * (β + 2)` of the `h`-th attainable `y`-exponent interval. -/
def firstQuestionStart (β h : ℕ) : ℕ := h * (β + 2)

lemma firstQuestionStart_def (β h : ℕ) : firstQuestionStart β h = h * (β + 2) := by rfl

/-- Right endpoint `E_h = h * (β + 1) + 2 * t` of the `h`-th attainable `y`-exponent interval. -/
def firstQuestionEnd (β t h : ℕ) : ℕ := h * (β + 1) + 2 * t

lemma firstQuestionEnd_def (β t h : ℕ) : firstQuestionEnd β t h = h * (β + 1) + 2 * t := by rfl

/-- Predicate that `k` is an attainable `y`-exponent among products of `t` generators of `I(p, q)`,
i.e., `S_h ≤ k ≤ E_h` for some `0 ≤ h ≤ t`. -/
def IsFirstQuestionAttainable (β t k : ℕ) : Prop :=
  ∃ h ≤ t, firstQuestionStart β h ≤ k ∧ k ≤ firstQuestionEnd β t h

lemma isFirstQuestionAttainable_def (β t k : ℕ) :
    IsFirstQuestionAttainable β t k =
      (∃ h ≤ t, firstQuestionStart β h ≤ k ∧ k ≤ firstQuestionEnd β t h) := by
  rfl

@[simp]
lemma isFirstQuestionAttainable_iff (β t k : ℕ) :
    IsFirstQuestionAttainable β t k ↔
      ∃ h ≤ t, firstQuestionStart β h ≤ k ∧ k ≤ firstQuestionEnd β t h := by
  rfl

/-- Minimal `z`-exponent `F_h(k)` (`\eqref{eq:Fh}`) among products of `t` generators of `I(p, q)`
with `y`-exponent `k = S_h + u` and exactly `h` factors from `{g₄, g₅}`. -/
def firstQuestionBlockVal (β p q t h k : ℕ) : ℕ :=
  let u := k - firstQuestionStart β h
  if u ≤ t - h then h * β * p
  else if u ≤ t then h * β * p + p * (u - (t - h))
  else h * β * p + h * p + q * (u - t)

lemma firstQuestionBlockVal_def (β p q t h k : ℕ) :
    firstQuestionBlockVal β p q t h k =
      let u := k - firstQuestionStart β h
      if u ≤ t - h then h * β * p
      else if u ≤ t then h * β * p + p * (u - (t - h))
      else h * β * p + h * p + q * (u - t) := by
  rfl

/-- Minimal `z`-exponent `C_t(k) = min {F_h(k) | 0 ≤ h ≤ t, S_h ≤ k ≤ E_h}` among products of `t`
generators of `I(p, q)` having `y`-exponent `k`. -/
noncomputable def firstQuestionMinZ (β p q t k : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ h ≤ t, firstQuestionStart β h ≤ k ∧ k ≤ firstQuestionEnd β t h ∧
    v = firstQuestionBlockVal β p q t h k}

lemma firstQuestionMinZ_def (β p q t k : ℕ) :
    firstQuestionMinZ β p q t k =
      sInf {v : ℕ | ∃ h ≤ t, firstQuestionStart β h ≤ k ∧ k ≤ firstQuestionEnd β t h ∧
        v = firstQuestionBlockVal β p q t h k} := by
  rfl

end Defs

/-! ### 2. Monomial Structure, Non-Principality, and Minimal Primes -/

section BasicProperties

lemma isMonomialIdeal_idealPQ (K : Type*) [CommSemiring K] (β p q : ℕ) :
    IsMonomialIdeal (idealPQ K β p q) := by
  rw [idealPQ_def]
  let E : Set (Fin 3 →₀ ℕ) :=
    {trivarExp (β + 3) 0 0, trivarExp (β + 2) 1 0, trivarExp (β + 1) 2 q,
      trivarExp 1 (β + 2) (β * p), trivarExp 0 (β + 3) ((β + 1) * p)}
  have hset :
      ({trivarMon K (β + 3) 0 0, trivarMon K (β + 2) 1 0, trivarMon K (β + 1) 2 q,
        trivarMon K 1 (β + 2) (β * p), trivarMon K 0 (β + 3) ((β + 1) * p)} :
        Set (MvPolynomial (Fin 3) K)) =
        (fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) '' E := by
    ext f; simp [E, trivarMon_def]
  rw [hset]
  exact isMonomialIdeal_span_monomial_image E

lemma isMonomialIdeal_firstQuestionIdeal (K : Type*) [CommSemiring K] (α β : ℕ) :
    IsMonomialIdeal (firstQuestionIdeal K α β) := by
  rw [firstQuestionIdeal_def]
  exact isMonomialIdeal_idealPQ K β (firstRangeParam α β).1 (firstRangeParam α β).2

private lemma trivarMon_mem_coordVarIdeal_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {S : Set (Fin 3)} {a b c : ℕ} :
    trivarMon K a b c ∈ coordVarIdeal K S ↔
      (0 ∈ S ∧ a ≠ 0) ∨ (1 ∈ S ∧ b ≠ 0) ∨ (2 ∈ S ∧ c ≠ 0) := by
  classical
  rw [trivarMon_def, mem_coordVarIdeal_iff, support_monomial,
    ite_eq_right_iff.mpr (fun h ↦ (one_ne_zero h).elim)]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨i, hiS, hi0⟩
    fin_cases i
    · left; exact ⟨hiS, by simpa using hi0⟩
    · right; left; exact ⟨hiS, by simpa using hi0⟩
    · right; right; exact ⟨hiS, by simpa using hi0⟩
  · rintro (⟨h0, ha⟩ | ⟨h1, hb⟩ | ⟨h2, hc⟩)
    · exact ⟨0, h0, by simpa using ha⟩
    · exact ⟨1, h1, by simpa using hb⟩
    · exact ⟨2, h2, by simpa using hc⟩

private lemma idealPQ_le_coordVarIdeal_01 {K : Type*} [CommSemiring K] [Nontrivial K]
    (β p q : ℕ) :
    idealPQ K β p q ≤ coordVarIdeal K ({0, 1} : Set (Fin 3)) := by
  rw [idealPQ_def, Ideal.span_le]
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    rw [SetLike.mem_coe, trivarMon_mem_coordVarIdeal_iff]
  · left; exact ⟨by simp, by omega⟩
  · left; exact ⟨by simp, by omega⟩
  · left; exact ⟨by simp, by omega⟩
  · left; exact ⟨by simp, by omega⟩
  · right; left; exact ⟨by simp, by omega⟩

private lemma idealPQ_le_coordVarIdeal_02 {K : Type*} [CommSemiring K] [Nontrivial K]
    {β p q : ℕ} (hp : 1 ≤ p) :
    idealPQ K β p q ≤ coordVarIdeal K ({0, 2} : Set (Fin 3)) := by
  rw [idealPQ_def, Ideal.span_le]
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    rw [SetLike.mem_coe, trivarMon_mem_coordVarIdeal_iff]
  · left; exact ⟨by simp, by omega⟩
  · left; exact ⟨by simp, by omega⟩
  · left; exact ⟨by simp, by omega⟩
  · left; exact ⟨by simp, by omega⟩
  · right; right; exact ⟨by simp, Nat.mul_ne_zero (by omega) (by omega)⟩

private lemma le_of_monomial_mem_span_singleton {K : Type*} [CommSemiring K] [Nontrivial K]
    {α δ : Fin 3 →₀ ℕ} (hmem : monomial α (1 : K) ∈ Ideal.span {monomial δ (1 : K)}) :
    δ ≤ α := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  by_contra hle
  have h1 : (1 : K) = (monomial α (1 : K)).coeff α := by simp
  have h0 : (monomial δ (1 : K) * r).coeff α = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1x : δ = x.1
    · exfalso; apply hle; rw [← hx, h1x]; exact le_self_add
    · simp [coeff_monomial, h1x]
  rw [hr, h0] at h1
  exact one_ne_zero h1

lemma not_isPrincipal_idealPQ {K : Type*} [Field K] (β p q : ℕ) :
    ¬ (idealPQ K β p q).IsPrincipal := by
  intro hpr
  have hg1 : trivarMon K (β + 3) 0 0 ∈ idealPQ K β p q := by
    rw [idealPQ_def]; exact Ideal.subset_span (by simp)
  have hg5 : trivarMon K 0 (β + 3) ((β + 1) * p) ∈ idealPQ K β p q := by
    rw [idealPQ_def]; exact Ideal.subset_span (by simp)
  have hne : idealPQ K β p q ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.mem_bot, trivarMon_def] at hg1
    exact one_ne_zero (monomial_eq_zero.mp hg1)
  obtain ⟨δ, hδ⟩ :=
    (isMonomialIdeal_idealPQ K β p q).eq_span_singleton_monomial_of_isPrincipal hpr hne
  have hδ1 : δ ≤ trivarExp (β + 3) 0 0 := by
    rw [hδ, trivarMon_def] at hg1
    exact le_of_monomial_mem_span_singleton hg1
  have hδ5 : δ ≤ trivarExp 0 (β + 3) ((β + 1) * p) := by
    rw [hδ, trivarMon_def] at hg5
    exact le_of_monomial_mem_span_singleton hg5
  have hδ0 : δ = 0 := by
    ext i; fin_cases i
    · exact Nat.eq_zero_of_le_zero (by simpa using hδ5 0)
    · exact Nat.eq_zero_of_le_zero (by simpa using hδ1 1)
    · exact Nat.eq_zero_of_le_zero (by simpa using hδ1 2)
  have h1mem : (1 : MvPolynomial (Fin 3) K) ∈ coordVarIdeal K ({0, 1} : Set (Fin 3)) := by
    apply idealPQ_le_coordVarIdeal_01 β p q
    have hm : monomial (0 : Fin 3 →₀ ℕ) (1 : K) = 1 := by simp [monomial_zero']
    rw [hδ, hδ0, ← hm]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [mem_coordVarIdeal_iff] at h1mem
  obtain ⟨_, _, hi⟩ := h1mem 0 (by rw [mem_support_iff, coeff_one]; simp)
  exact hi rfl

lemma not_isPrincipal_firstQuestionIdeal {K : Type*} [Field K] (α β : ℕ) :
    ¬ (firstQuestionIdeal K α β).IsPrincipal := by
  rw [firstQuestionIdeal_def]
  exact not_isPrincipal_idealPQ β (firstRangeParam α β).1 (firstRangeParam α β).2

private lemma X_mem_coordVarIdeal_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {S : Set (Fin 3)} {i : Fin 3} :
    (X i : MvPolynomial (Fin 3) K) ∈ coordVarIdeal K S ↔ i ∈ S := by
  classical
  rw [mem_coordVarIdeal_iff, support_X]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨j, hjS, hne⟩
    have hji : i = j := by by_contra hne'; exact hne (Finsupp.single_eq_of_ne (Ne.symm hne'))
    exact hji ▸ hjS
  · exact fun hiS ↦ ⟨i, hiS, by simp⟩

private lemma prime_contains_01_or_02_of_idealPQ_le {K : Type*} [CommRing K] {β p q : ℕ}
    {Q : Ideal (MvPolynomial (Fin 3) K)} (hQ : Q.IsPrime) (hle : idealPQ K β p q ≤ Q) :
    coordVarIdeal K ({0, 1} : Set (Fin 3)) ≤ Q ∨
      coordVarIdeal K ({0, 2} : Set (Fin 3)) ≤ Q := by
  have hg1 : trivarMon K (β + 3) 0 0 ∈ Q :=
    hle (by rw [idealPQ_def]; exact Ideal.subset_span (by simp))
  have hg5 : trivarMon K 0 (β + 3) ((β + 1) * p) ∈ Q :=
    hle (by rw [idealPQ_def]; exact Ideal.subset_span (by simp))
  rw [trivarMon_eq_X_pow_mul] at hg1 hg5
  simp only [pow_zero, mul_one, one_mul] at hg1 hg5
  have hx : (X (0 : Fin 3) : MvPolynomial (Fin 3) K) ∈ Q := hQ.mem_of_pow_mem (β + 3) hg1
  rcases hQ.mem_or_mem hg5 with hy_pow | hz_pow
  · left
    have hy : (X (1 : Fin 3) : MvPolynomial (Fin 3) K) ∈ Q := hQ.mem_of_pow_mem (β + 3) hy_pow
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rcases (by simpa using hi : i = 0 ∨ i = 1) with rfl | rfl <;> assumption
  · right
    have hz : (X (2 : Fin 3) : MvPolynomial (Fin 3) K) ∈ Q :=
      hQ.mem_of_pow_mem ((β + 1) * p) hz_pow
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rcases (by simpa using hi : i = 0 ∨ i = 2) with rfl | rfl <;> assumption

/-- The minimal primes of `I(p, q)` for `p ≥ 1` are precisely `(x, y)` and `(x, z)`. -/
theorem minimalPrimes_idealPQ {K : Type*} [Field K] {β p q : ℕ} (hp : 1 ≤ p) :
    (idealPQ K β p q).minimalPrimes =
      {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))} := by
  let P1 : Ideal (MvPolynomial (Fin 3) K) := coordVarIdeal K ({0, 1} : Set (Fin 3))
  let P2 : Ideal (MvPolynomial (Fin 3) K) := coordVarIdeal K ({0, 2} : Set (Fin 3))
  have hP1p : P1.IsPrime := isPrime_coordVarIdeal K _
  have hP2p : P2.IsPrime := isPrime_coordVarIdeal K _
  have hI1 : idealPQ K β p q ≤ P1 := idealPQ_le_coordVarIdeal_01 β p q
  have hI2 : idealPQ K β p q ≤ P2 := idealPQ_le_coordVarIdeal_02 hp
  have h12 : ¬ P1 ≤ P2 := fun hle ↦ by
    have h2 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
      X_mem_coordVarIdeal_iff.mp (hle (X_mem_coordVarIdeal_iff.mpr (by simp)))
    simp at h2
  have h21 : ¬ P2 ≤ P1 := fun hle ↦ by
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
      X_mem_coordVarIdeal_iff.mp (hle (X_mem_coordVarIdeal_iff.mpr (by simp)))
    simp at h2
  ext Q
  simp only [Ideal.minimalPrimes, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hQp, hIQ⟩, hmin⟩
    rcases prime_contains_01_or_02_of_idealPQ_le hQp hIQ with h1Q | h2Q
    · exact Or.inl (le_antisymm (hmin ⟨hP1p, hI1⟩ h1Q) h1Q)
    · exact Or.inr (le_antisymm (hmin ⟨hP2p, hI2⟩ h2Q) h2Q)
  · rintro (rfl | rfl)
    · refine ⟨⟨hP1p, hI1⟩, fun R ⟨hRp, hIR⟩ hRP1 ↦ ?_⟩
      rcases prime_contains_01_or_02_of_idealPQ_le hRp hIR with h1R | h2R
      · exact h1R
      · exact (h21 (h2R.trans hRP1)).elim
    · refine ⟨⟨hP2p, hI2⟩, fun R ⟨hRp, hIR⟩ hRP2 ↦ ?_⟩
      rcases prime_contains_01_or_02_of_idealPQ_le hRp hIR with h1R | h2R
      · exact (h12 (h1R.trans hRP2)).elim
      · exact h2R

end BasicProperties

/-! ### 3. Block-Value Formula `F_h`, Minimal `z`-Exponents `C_t`, and Descent Criterion -/

section CoreCriterion

private lemma firstQuestionBlockVal_mono {β p q t h : ℕ} (hh : h ≤ t) :
    Monotone (firstQuestionBlockVal β p q t h) := by
  intro k₁ k₂ hk
  simp only [firstQuestionBlockVal_def]
  set u₁ := k₁ - firstQuestionStart β h
  set u₂ := k₂ - firstQuestionStart β h
  have hu : u₁ ≤ u₂ := Nat.sub_le_sub_right hk _
  split_ifs with h1 h2 h3 h4 h5
  · exact le_rfl
  · exact Nat.le_add_right _ _
  · exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left p (Nat.sub_le_sub_right hu _)) _
  · have hle : p * (u₁ - (t - h)) ≤ h * p := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left p (show u₁ - (t - h) ≤ h by omega)
    exact le_trans (Nat.add_le_add_left hle _) (Nat.le_add_right _ _)
  · omega
  · omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.sub_le_sub_right hu _)) _

private lemma firstQuestionBlockVal_start (β p q t h : ℕ) :
    firstQuestionBlockVal β p q t h (firstQuestionStart β h) = h * β * p := by
  simp [firstQuestionBlockVal_def]

private lemma firstQuestionBlockVal_end {β p q t h : ℕ} (hh : h ≤ t) :
    firstQuestionBlockVal β p q t h (firstQuestionEnd β t h) =
      h * β * p + h * p + q * (t - h) := by
  rw [firstQuestionBlockVal_def, firstQuestionStart_def, firstQuestionEnd_def]
  have hu : h * (β + 1) + 2 * t - h * (β + 2) = 2 * t - h := by
    have : h * (β + 2) = h * (β + 1) + h := by ring
    omega
  dsimp only
  rw [hu]
  split_ifs with h1 h2
  · have ht0 : t = 0 := by omega
    have hh0 : h = 0 := by omega
    simp [ht0, hh0]
  · have hht : h = t := by omega
    subst hht
    rw [show 2 * h - h = h by omega, Nat.sub_self, Nat.sub_zero, mul_zero, add_zero]
    ring
  · rw [show 2 * t - h - t = t - h by omega]

private lemma firstQuestionMinZ_le {β p q t h k : ℕ} (hh : h ≤ t)
    (hS : firstQuestionStart β h ≤ k) (hE : k ≤ firstQuestionEnd β t h) :
    firstQuestionMinZ β p q t k ≤ firstQuestionBlockVal β p q t h k := by
  rw [firstQuestionMinZ_def]; exact Nat.sInf_le ⟨h, hh, hS, hE, rfl⟩

private lemma exists_eq_firstQuestionMinZ {β p q t k : ℕ}
    (hk : IsFirstQuestionAttainable β t k) :
    ∃ h ≤ t, firstQuestionStart β h ≤ k ∧ k ≤ firstQuestionEnd β t h ∧
      firstQuestionMinZ β p q t k = firstQuestionBlockVal β p q t h k := by
  obtain ⟨h₀, hh₀, hS₀, hE₀⟩ := hk
  have hne : {v : ℕ | ∃ h ≤ t, firstQuestionStart β h ≤ k ∧ k ≤ firstQuestionEnd β t h ∧
      v = firstQuestionBlockVal β p q t h k}.Nonempty :=
    ⟨firstQuestionBlockVal β p q t h₀ k, h₀, hh₀, hS₀, hE₀, rfl⟩
  rw [firstQuestionMinZ_def]
  exact Nat.sInf_mem hne

private lemma firstQuestionMinZ_zero (β p q t : ℕ) : firstQuestionMinZ β p q t 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hle := firstQuestionMinZ_le (β := β) (p := p) (q := q) (t := t) (h := 0) (k := 0)
    (Nat.zero_le t) (by simp [firstQuestionStart_def]) (by simp [firstQuestionEnd_def])
  simpa [firstQuestionBlockVal_def, firstQuestionStart_def] using hle

private lemma firstQuestionMinZ_eq_of_unique {β p q t h k : ℕ} (hh : h ≤ t)
    (hS : firstQuestionStart β h ≤ k) (hE : k ≤ firstQuestionEnd β t h)
    (huniq : ∀ j ≤ t, firstQuestionStart β j ≤ k → k ≤ firstQuestionEnd β t j → j = h) :
    firstQuestionMinZ β p q t k = firstQuestionBlockVal β p q t h k := by
  obtain ⟨j, hj, hjS, hjE, hEq⟩ := exists_eq_firstQuestionMinZ (β := β) (p := p) (q := q)
    ⟨h, hh, hS, hE⟩
  rw [hEq, huniq j hj hjS hjE]

private lemma trivarMon_prod_mem_idealPQ_pow {K : Type*} [CommSemiring K] {β p q a b c d e t : ℕ}
    (hsum : a + b + c + d + e = t) :
    trivarMon K
      (a * (β + 3) + b * (β + 2) + c * (β + 1) + d)
      (b + 2 * c + d * (β + 2) + e * (β + 3))
      (c * q + d * (β * p) + e * ((β + 1) * p)) ∈ idealPQ K β p q ^ t := by
  have hg1 : trivarMon K (β + 3) 0 0 ∈ idealPQ K β p q := by
    rw [idealPQ_def]; exact Ideal.subset_span (by simp)
  have hg2 : trivarMon K (β + 2) 1 0 ∈ idealPQ K β p q := by
    rw [idealPQ_def]; exact Ideal.subset_span (by simp)
  have hg3 : trivarMon K (β + 1) 2 q ∈ idealPQ K β p q := by
    rw [idealPQ_def]; exact Ideal.subset_span (by simp)
  have hg4 : trivarMon K 1 (β + 2) (β * p) ∈ idealPQ K β p q := by
    rw [idealPQ_def]; exact Ideal.subset_span (by simp)
  have hg5 : trivarMon K 0 (β + 3) ((β + 1) * p) ∈ idealPQ K β p q := by
    rw [idealPQ_def]; exact Ideal.subset_span (by simp)
  have hmem :
      trivarMon K (β + 3) 0 0 ^ a * trivarMon K (β + 2) 1 0 ^ b *
        trivarMon K (β + 1) 2 q ^ c * trivarMon K 1 (β + 2) (β * p) ^ d *
        trivarMon K 0 (β + 3) ((β + 1) * p) ^ e ∈ idealPQ K β p q ^ t := by
    rw [← hsum, pow_add, pow_add, pow_add, pow_add]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul
      (Ideal.mul_mem_mul (Ideal.pow_mem_pow hg1 a) (Ideal.pow_mem_pow hg2 b))
      (Ideal.pow_mem_pow hg3 c)) (Ideal.pow_mem_pow hg4 d)) (Ideal.pow_mem_pow hg5 e)
  simp only [trivarMon_pow, trivarMon_mul] at hmem
  convert hmem using 2 <;> ring

private lemma trivarMon_blockVal_mem_idealPQ_pow {K : Type*} [CommSemiring K] {β p q t h k : ℕ}
    (hh : h ≤ t) (hS : firstQuestionStart β h ≤ k) (hE : k ≤ firstQuestionEnd β t h) :
    trivarMon K (t * (β + 3) - k) k (firstQuestionBlockVal β p q t h k) ∈
      idealPQ K β p q ^ t := by
  rw [firstQuestionStart_def] at hS
  rw [firstQuestionEnd_def] at hE
  rw [firstQuestionBlockVal_def, firstQuestionStart_def]
  set u := k - h * (β + 2)
  have hku : k = h * (β + 2) + u := by omega
  have huE : u ≤ 2 * t - h := by
    have : h * (β + 2) = h * (β + 1) + h := by ring
    omega
  dsimp only
  split_ifs with h1 h2
  · have hmem := trivarMon_prod_mem_idealPQ_pow (K := K) (β := β) (p := p) (q := q)
      (a := t - h - u) (b := u) (c := 0) (d := h) (e := 0) (t := t) (by omega)
    convert hmem using 2
    · have : ((t - h - u) * (β + 3) + u * (β + 2) + 0 * (β + 1) + h) + k = t * (β + 3) := by
        have ht_eq : (t - h - u) + u + h = t := by omega
        nlinarith
      omega
    · nlinarith
    · ring
  · set e := u - (t - h)
    have hd : (h - e) + e = h := by omega
    have hmem := trivarMon_prod_mem_idealPQ_pow (K := K) (β := β) (p := p) (q := q)
      (a := 0) (b := t - h) (c := 0) (d := h - e) (e := e) (t := t) (by omega)
    convert hmem using 2
    · have : (0 * (β + 3) + (t - h) * (β + 2) + 0 * (β + 1) + (h - e)) + k = t * (β + 3) := by
        have hth : (t - h) + h = t := by omega
        have heu : e + (t - h) = u := by omega
        nlinarith
      omega
    · have heu : e + (t - h) = u := by omega
      nlinarith
    · calc h * β * p + p * e = ((h - e) + e) * β * p + p * e := by rw [hd]
        _ = 0 * q + (h - e) * (β * p) + e * ((β + 1) * p) := by ring
  · set c := u - t
    have hmem := trivarMon_prod_mem_idealPQ_pow (K := K) (β := β) (p := p) (q := q)
      (a := 0) (b := t - h - c) (c := c) (d := 0) (e := h) (t := t) (by omega)
    convert hmem using 2
    · have : (0 * (β + 3) + (t - h - c) * (β + 2) + c * (β + 1) + 0) + k = t * (β + 3) := by
        have hb : (t - h - c) + c + h = t := by omega
        have hcu : c + t = u := by omega
        nlinarith
      omega
    · have hb : (t - h - c) + c + h = t := by omega
      have hcu : c + t = u := by omega
      nlinarith
    · ring

private lemma idealPQ_pow_le_span_products {K : Type*} [CommSemiring K] (β p q n : ℕ) :
    idealPQ K β p q ^ n ≤
      Ideal.span {f : MvPolynomial (Fin 3) K |
        ∃ a b c d e : ℕ, a + b + c + d + e = n ∧
          f = trivarMon K
            (a * (β + 3) + b * (β + 2) + c * (β + 1) + d)
            (b + 2 * c + d * (β + 2) + e * (β + 3))
            (c * q + d * (β * p) + e * ((β + 1) * p))} := by
  let T : ℕ → Ideal (MvPolynomial (Fin 3) K) := fun m ↦
    Ideal.span {f : MvPolynomial (Fin 3) K |
      ∃ a b c d e : ℕ, a + b + c + d + e = m ∧
        f = trivarMon K
          (a * (β + 3) + b * (β + 2) + c * (β + 1) + d)
          (b + 2 * c + d * (β + 2) + e * (β + 3))
          (c * q + d * (β * p) + e * ((β + 1) * p))}
  change idealPQ K β p q ^ n ≤ T n
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, 0, 0, 0, 0, rfl, by simp [trivarMon_eq_X_pow_mul]⟩
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro x hx y hy
    rw [idealPQ_def] at hy
    refine Submodule.span_induction (p := fun x _ ↦ x * y ∈ T (n + 1)) ?_ ?_ ?_ ?_ (ih hx)
    · rintro f ⟨a, b, c, d, e, hsum, rfl⟩
      refine Submodule.span_induction (p := fun y _ ↦ _ * y ∈ T (n + 1)) ?_ ?_ ?_ ?_ hy
      · intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        apply Ideal.subset_span
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact ⟨a + 1, b, c, d, e, by omega, by rw [trivarMon_mul]; congr 1; ring⟩
        · exact ⟨a, b + 1, c, d, e, by omega, by rw [trivarMon_mul]; congr 1 <;> ring⟩
        · exact ⟨a, b, c + 1, d, e, by omega, by rw [trivarMon_mul]; congr 1 <;> ring⟩
        · exact ⟨a, b, c, d + 1, e, by omega, by rw [trivarMon_mul]; congr 1 <;> ring⟩
        · exact ⟨a, b, c, d, e + 1, by omega, by rw [trivarMon_mul]; congr 1 <;> ring⟩
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
      · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

private lemma blockVal_le_prod_zExp {β p q a b c d e t : ℕ} (hpq : p ≤ q)
    (hsum : a + b + c + d + e = t) :
    firstQuestionBlockVal β p q t (d + e) (b + 2 * c + d * (β + 2) + e * (β + 3)) ≤
      c * q + d * (β * p) + e * ((β + 1) * p) := by
  rw [firstQuestionBlockVal_def, firstQuestionStart_def]
  have hu : b + 2 * c + d * (β + 2) + e * (β + 3) - (d + e) * (β + 2) = b + 2 * c + e := by
    have : (d + e) * (β + 2) = d * (β + 2) + e * (β + 2) := by ring
    have : e * (β + 3) = e * (β + 2) + e := by ring
    omega
  dsimp only
  rw [hu]
  split_ifs with h1 h2
  · nlinarith
  · have hmul : p * (b + 2 * c + e - (t - (d + e))) ≤ p * (c + e) :=
      Nat.mul_le_mul_left p (by omega)
    have hpc : p * c ≤ q * c := Nat.mul_le_mul_right c hpq
    nlinarith
  · have hsub : b + 2 * c + e - t = c - (a + d) := by omega
    have hdp : d * p ≤ d * q := Nat.mul_le_mul_left d hpq
    have hqeq : d * q + q * (c - (a + d)) = q * (c - a) := by
      have : d + (c - (a + d)) = c - a := by omega
      nlinarith
    have hqle : q * (c - a) ≤ q * c := Nat.mul_le_mul_left q (Nat.sub_le c a)
    rw [hsub]
    nlinarith

private lemma idealPQ_pow_eq_span_minZ {K : Type*} [CommSemiring K] {β p q t : ℕ} (hpq : p ≤ q) :
    idealPQ K β p q ^ t =
      Ideal.span {f : MvPolynomial (Fin 3) K |
        ∃ k, IsFirstQuestionAttainable β t k ∧
          f = trivarMon K (t * (β + 3) - k) k (firstQuestionMinZ β p q t k)} := by
  apply le_antisymm
  · refine (idealPQ_pow_le_span_products β p q t).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨a, b, c, d, e, hsum, rfl⟩
    let x := a * (β + 3) + b * (β + 2) + c * (β + 1) + d
    let k := b + 2 * c + d * (β + 2) + e * (β + 3)
    let z := c * q + d * (β * p) + e * ((β + 1) * p)
    have hde : d + e ≤ t := by omega
    have hS : firstQuestionStart β (d + e) ≤ k := by
      rw [firstQuestionStart_def]; dsimp only [k]; nlinarith
    have hE : k ≤ firstQuestionEnd β t (d + e) := by
      rw [firstQuestionEnd_def]; dsimp only [k]; nlinarith
    have hxk : x + k = t * (β + 3) := by dsimp only [x, k]; nlinarith
    have hz_le : firstQuestionMinZ β p q t k ≤ z :=
      (firstQuestionMinZ_le hde hS hE).trans (blockVal_le_prod_zExp hpq hsum)
    have hmem_gen :
        trivarMon K (t * (β + 3) - k) k (firstQuestionMinZ β p q t k) ∈
          Ideal.span {f : MvPolynomial (Fin 3) K |
            ∃ k', IsFirstQuestionAttainable β t k' ∧
              f = trivarMon K (t * (β + 3) - k') k' (firstQuestionMinZ β p q t k')} :=
      Ideal.subset_span ⟨k, ⟨d + e, hde, hS, hE⟩, rfl⟩
    change trivarMon K x k z ∈ _
    rw [trivarMon_def] at hmem_gen ⊢
    refine monomial_one_mem_of_le ?_ hmem_gen
    rw [trivarExp_le_iff]
    exact ⟨by omega, le_rfl, hz_le⟩
  · rw [Ideal.span_le]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨h, hh, hS, hE, hEq⟩ := exists_eq_firstQuestionMinZ (β := β) (p := p) (q := q) hk
    rw [hEq]
    exact trivarMon_blockVal_mem_idealPQ_pow hh hS hE

/-- Minimal monomial generators of `I(p, q) ^ t`:
`G(I(p, q)^t) = { x^(t(β+3)-k) y^k z^(C_t(k)) : k is attainable }`. -/
theorem minimalMonomialExponents_idealPQ_pow {K : Type*} [Field K] {β p q t : ℕ}
    (hpq : p ≤ q) :
    minimalMonomialExponents (idealPQ K β p q ^ t) =
      {α : Fin 3 →₀ ℕ | ∃ k, IsFirstQuestionAttainable β t k ∧
        α = trivarExp (t * (β + 3) - k) k (firstQuestionMinZ β p q t k)} := by
  symm
  rw [((isMonomialIdeal_idealPQ K β p q).pow t).eq_minimalMonomialExponents_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ hne hle
    have hle1 : k₁ ≤ t * (β + 3) := by
      obtain ⟨h, hh, _, hE⟩ := hk₁; rw [firstQuestionEnd_def] at hE; nlinarith
    have hle2 : k₂ ≤ t * (β + 3) := by
      obtain ⟨h, hh, _, hE⟩ := hk₂; rw [firstQuestionEnd_def] at hE; nlinarith
    have h0 := (trivarExp_le_iff.mp hle).1
    have h1 := (trivarExp_le_iff.mp hle).2.1
    have hk_eq : k₁ = k₂ := by omega
    subst hk_eq
    exact hne rfl
  · rw [idealPQ_pow_eq_span_minZ hpq]
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_image, trivarMon_def]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨_, ⟨k, hk, rfl⟩, h.symm⟩,
      fun ⟨_, ⟨k, hk, rfl⟩, h⟩ ↦ ⟨k, hk, h.symm⟩⟩

/-- **Core criterion (`\eqref{eq:Ctcriterion}`)**: for `p ≤ q` and `t ≥ 1`,
`𝔪 ∉ Ass(R ⧸ I(p, q)^t)` if and only if `C_t(k)` is nondecreasing on the attainable
`y`-exponents `k`. -/
theorem not_mem_associatedPrimes_idealPQ_pow_iff {K : Type*} [Field K] {β p q t : ℕ}
    (hpq : p ≤ q) (ht : 1 ≤ t) :
    idealOfVars (Fin 3) K ∉
        associatedPrimes (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ idealPQ K β p q ^ t) ↔
      ∀ k₁ k₂, IsFirstQuestionAttainable β t k₁ → IsFirstQuestionAttainable β t k₂ →
        k₁ ≤ k₂ → firstQuestionMinZ β p q t k₁ ≤ firstQuestionMinZ β p q t k₂ := by
  classical
  let D := t * (β + 3)
  let S : Finset ℕ :=
    (Finset.range (D + 1)).filter
      (fun k ↦ ∃ h ∈ Finset.range (t + 1),
        firstQuestionStart β h ≤ k ∧ k ≤ firstQuestionEnd β t h)
  have hmemS : ∀ k, k ∈ S ↔ IsFirstQuestionAttainable β t k := by
    intro k
    simp only [S, Finset.mem_filter, Finset.mem_range, isFirstQuestionAttainable_iff,
      Nat.lt_succ_iff]
    refine ⟨fun ⟨_, h, hh, hS, hE⟩ ↦ ⟨h, hh, hS, hE⟩, fun ⟨h, hh, hS, hE⟩ ↦ ⟨?_, h, hh, hS, hE⟩⟩
    rw [firstQuestionEnd_def] at hE
    dsimp only [D]
    nlinarith
  have h0S : 0 ∈ S := (hmemS 0).mpr
    ⟨0, Nat.zero_le t, by simp [firstQuestionStart_def], by simp [firstQuestionEnd_def]⟩
  have hDS : D ∈ S := (hmemS D).mpr
    ⟨t, le_rfl, by rw [firstQuestionStart_def]; dsimp only [D]; nlinarith,
      by rw [firstQuestionEnd_def]; dsimp only [D]; nlinarith⟩
  have hScard : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0S⟩
  set s := S.card - 1
  have hcard : S.card = s + 1 := by omega
  let kEmb : Fin (s + 1) ↪o ℕ := S.orderEmbOfFin hcard
  let kEnum : Fin (s + 1) → ℕ := fun j ↦ kEmb j
  let cEnum : Fin (s + 1) → ℕ := fun j ↦ firstQuestionMinZ β p q t (kEnum j)
  have hk_range : Set.range kEnum = (S : Set ℕ) := by simp [kEnum, kEmb]
  have hk_mono : StrictMono kEnum := kEmb.strictMono
  have hk0 : kEnum 0 = 0 := by
    obtain ⟨j, hj⟩ : 0 ∈ Set.range kEnum := by rw [hk_range]; exact h0S
    have hle : kEnum 0 ≤ kEnum j := hk_mono.monotone (Fin.zero_le j)
    omega
  have hks : kEnum ⟨s, Nat.lt_succ_self s⟩ = D := by
    obtain ⟨j, hj⟩ : D ∈ Set.range kEnum := by rw [hk_range]; exact hDS
    have hle1 : D ≤ kEnum ⟨s, Nat.lt_succ_self s⟩ := by
      rw [← hj]; exact hk_mono.monotone (Fin.le_last j)
    have hmem_last : kEnum ⟨s, Nat.lt_succ_self s⟩ ∈ S := by
      rw [← Finset.mem_coe, ← hk_range]; exact ⟨⟨s, Nat.lt_succ_self s⟩, rfl⟩
    have hle2 : kEnum ⟨s, Nat.lt_succ_self s⟩ ≤ D := by
      obtain ⟨h, hh, _, hE⟩ := (hmemS _).mp hmem_last
      rw [firstQuestionEnd_def] at hE
      dsimp only [D]
      nlinarith
    omega
  have hc0 : cEnum 0 = 0 := by dsimp [cEnum]; rw [hk0, firstQuestionMinZ_zero]
  have hideal : idealPQ K β p q ^ t = descentIdeal K D kEnum cEnum := by
    rw [idealPQ_pow_eq_span_minZ hpq, descentIdeal_def]
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨j, rfl⟩ : k ∈ Set.range kEnum := by rw [hk_range]; exact (hmemS k).mpr hk
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      have hjS : kEnum j ∈ S := by rw [← Finset.mem_coe, ← hk_range]; exact ⟨j, rfl⟩
      exact ⟨kEnum j, (hmemS _).mp hjS, rfl⟩
  have hDpos : 1 ≤ D := by dsimp only [D]; nlinarith
  rw [hideal, descentCriterion hDpos hk0 hk_mono hks hc0]
  constructor
  · intro hmono k₁ k₂ hk₁ hk₂ hle
    obtain ⟨j₁, rfl⟩ : k₁ ∈ Set.range kEnum := by rw [hk_range]; exact (hmemS k₁).mpr hk₁
    obtain ⟨j₂, rfl⟩ : k₂ ∈ Set.range kEnum := by rw [hk_range]; exact (hmemS k₂).mpr hk₂
    exact hmono (hk_mono.le_iff_le.mp hle)
  · intro hmono j₁ j₂ hj
    have hj1 : IsFirstQuestionAttainable β t (kEnum j₁) :=
      (hmemS _).mp (by rw [← Finset.mem_coe, ← hk_range]; exact ⟨j₁, rfl⟩)
    have hj2 : IsFirstQuestionAttainable β t (kEnum j₂) :=
      (hmemS _).mp (by rw [← Finset.mem_coe, ← hk_range]; exact ⟨j₂, rfl⟩)
    exact hmono (kEnum j₁) (kEnum j₂) hj1 hj2 (hk_mono.monotone hj)

/-- Sufficient step condition for monotonicity of `C_t` on attainable `y`-exponents: for every
`h < t`, `F_h(min (S_{h+1} - 1) E_h) ≤ F_{h+1}(S_{h+1})`. -/
private lemma firstQuestionMinZ_mono_of_step {β p q t : ℕ}
    (hstep : ∀ h, h < t →
      firstQuestionBlockVal β p q t h
          (min (h * (β + 2) + β + 1) (firstQuestionEnd β t h)) ≤
        firstQuestionBlockVal β p q t (h + 1) (firstQuestionStart β (h + 1))) :
    ∀ k₁ k₂, IsFirstQuestionAttainable β t k₁ → IsFirstQuestionAttainable β t k₂ →
      k₁ ≤ k₂ → firstQuestionMinZ β p q t k₁ ≤ firstQuestionMinZ β p q t k₂ := by
  intro k₁ k₂
  induction k₂ using Nat.strong_induction_on generalizing k₁ with
  | ind k₂ ih =>
    intro hk₁ hk₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · obtain ⟨r, hr, hS, hE, hEq⟩ := exists_eq_firstQuestionMinZ (β := β) (p := p) (q := q) hk₂
      by_cases hgt : firstQuestionStart β r < k₂
      · have hk2_prev : IsFirstQuestionAttainable β t (k₂ - 1) :=
          ⟨r, hr, by omega, by omega⟩
        have hih := ih (k₂ - 1) (by omega) k₁ hk₁ hk2_prev (by omega)
        have h1 := firstQuestionMinZ_le (β := β) (p := p) (q := q) (k := k₂ - 1)
          hr (by omega) (by omega)
        have h2 := firstQuestionBlockVal_mono (β := β) (p := p) (q := q) hr (Nat.sub_le k₂ 1)
        exact hih.trans (h1.trans (h2.trans hEq.ge))
      · have hk2_eq : k₂ = firstQuestionStart β r := by omega
        obtain ⟨h, rfl⟩ : ∃ h, r = h + 1 := by
          refine ⟨r - 1, ?_⟩
          by_contra h0
          have hr0 : r = 0 := by omega
          subst hr0
          rw [firstQuestionStart_def] at hk2_eq
          omega
        have hk2_val : k₂ = h * (β + 2) + β + 2 := by
          rw [hk2_eq, firstQuestionStart_def]; ring
        set m := min (h * (β + 2) + β + 1) (firstQuestionEnd β t h)
        have hSm : firstQuestionStart β h ≤ m := by
          rw [le_min_iff, firstQuestionStart_def, firstQuestionEnd_def]
          exact ⟨by omega, by nlinarith⟩
        have hm_att : IsFirstQuestionAttainable β t m := ⟨h, by omega, hSm, min_le_right _ _⟩
        have hk1_le_m : k₁ ≤ m := by
          rw [le_min_iff]
          refine ⟨by omega, ?_⟩
          obtain ⟨j, hj, hjS, hjE⟩ := hk₁
          have hj_le : j ≤ h := by
            by_contra hge
            have hleS : firstQuestionStart β (h + 1) ≤ firstQuestionStart β j := by
              rw [firstQuestionStart_def, firstQuestionStart_def]
              exact Nat.mul_le_mul_right (β + 2) (by omega)
            omega
          have hleE : firstQuestionEnd β t j ≤ firstQuestionEnd β t h := by
            rw [firstQuestionEnd_def, firstQuestionEnd_def]; nlinarith
          exact hjE.trans hleE
        have hm_lt : m < k₂ := by
          have : m ≤ h * (β + 2) + β + 1 := min_le_left _ _
          omega
        have hih := ih m hm_lt k₁ hk₁ hm_att hk1_le_m
        have hmin_m := firstQuestionMinZ_le (β := β) (p := p) (q := q)
          (show h ≤ t by omega) hSm (min_le_right _ _)
        rw [hEq, hk2_eq]
        exact hih.trans (hmin_m.trans (hstep h (by omega)))

/-- High-power regime (`t ≥ β + 1`): `C_t` is always monotone on attainable `y`-exponents. -/
private lemma firstQuestionMinZ_mono_of_beta_lt {β p q t : ℕ} (ht : β + 1 ≤ t) :
    ∀ k₁ k₂, IsFirstQuestionAttainable β t k₁ → IsFirstQuestionAttainable β t k₂ →
      k₁ ≤ k₂ → firstQuestionMinZ β p q t k₁ ≤ firstQuestionMinZ β p q t k₂ := by
  refine firstQuestionMinZ_mono_of_step fun h hht ↦ ?_
  have hleE : h * (β + 2) + β + 1 ≤ firstQuestionEnd β t h := by
    rw [firstQuestionEnd_def]; nlinarith
  rw [min_eq_left hleE, firstQuestionBlockVal_start, firstQuestionBlockVal_def,
    firstQuestionStart_def]
  have hu : h * (β + 2) + β + 1 - h * (β + 2) = β + 1 := by omega
  dsimp only
  rw [hu]
  split_ifs with h1
  · exact Nat.mul_le_mul_right p (Nat.mul_le_mul_right β (Nat.le_succ h))
  · have hmul : p * (β + 1 - (t - h)) ≤ β * p := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left p (show β + 1 - (t - h) ≤ β by omega)
    have hh_eq : (h + 1) * β * p = h * β * p + β * p := by ring
    omega

/-- Decrease witness at a strict gap `E_h < S_{h+1}`: if `F_{h+1}(S_{h+1}) < F_h(E_h)`, then
`C_t` fails to be monotone on attainable `y`-exponents. -/
private lemma not_firstQuestionMinZ_mono_of_gap {β p q t h : ℕ} (hht : h < t)
    (hgap : firstQuestionEnd β t h < firstQuestionStart β (h + 1))
    (hdec : firstQuestionBlockVal β p q t (h + 1) (firstQuestionStart β (h + 1)) <
      firstQuestionBlockVal β p q t h (firstQuestionEnd β t h)) :
    ¬ ∀ k₁ k₂, IsFirstQuestionAttainable β t k₁ → IsFirstQuestionAttainable β t k₂ →
        k₁ ≤ k₂ → firstQuestionMinZ β p q t k₁ ≤ firstQuestionMinZ β p q t k₂ := by
  intro hmono
  have hS_le_E : ∀ j ≤ t, firstQuestionStart β j ≤ firstQuestionEnd β t j := fun j hj ↦ by
    rw [firstQuestionStart_def, firstQuestionEnd_def]; nlinarith
  have hE_att : IsFirstQuestionAttainable β t (firstQuestionEnd β t h) :=
    ⟨h, hht.le, hS_le_E h hht.le, le_rfl⟩
  have hS_att : IsFirstQuestionAttainable β t (firstQuestionStart β (h + 1)) :=
    ⟨h + 1, hht, le_rfl, hS_le_E (h + 1) hht⟩
  have hCE : firstQuestionMinZ β p q t (firstQuestionEnd β t h) =
      firstQuestionBlockVal β p q t h (firstQuestionEnd β t h) := by
    refine firstQuestionMinZ_eq_of_unique hht.le (hS_le_E h hht.le) le_rfl fun j hj hjS hjE ↦ ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : firstQuestionEnd β t j < firstQuestionEnd β t h := by
        rw [firstQuestionEnd_def, firstQuestionEnd_def]; nlinarith
      omega
    · have : firstQuestionStart β (h + 1) ≤ firstQuestionStart β j := by
        rw [firstQuestionStart_def, firstQuestionStart_def]
        exact Nat.mul_le_mul_right (β + 2) (by omega)
      omega
  have hCS : firstQuestionMinZ β p q t (firstQuestionStart β (h + 1)) =
      firstQuestionBlockVal β p q t (h + 1) (firstQuestionStart β (h + 1)) := by
    refine firstQuestionMinZ_eq_of_unique hht le_rfl (hS_le_E (h + 1) hht) fun j hj hjS hjE ↦ ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : firstQuestionEnd β t j ≤ firstQuestionEnd β t h := by
        rw [firstQuestionEnd_def, firstQuestionEnd_def]; nlinarith
      omega
    · have : firstQuestionStart β (h + 1) < firstQuestionStart β j := by
        rw [firstQuestionStart_def, firstQuestionStart_def]; nlinarith
      omega
  have hle := hmono _ _ hE_att hS_att hgap.le
  rw [hCE, hCS] at hle
  omega

end CoreCriterion

/-! ### 4. Lemmas 2.3 and 2.4 (First and Second Parameter Ranges) -/

section RangeLemmas

/-- **First parameter range**: for `1 ≤ α < β` with
`2 * α ≤ β + 1`, `I_{α, β} = I(α, β)` satisfies `𝔪 ∈ Ass(R ⧸ I_{α, β}^t) ↔ α + 1 ≤ t ≤ β` for
every `t ≥ 1`. -/
theorem mem_associatedPrimes_firstRangeOne_pow {K : Type*} [Field K] {α β t : ℕ}
    (hα : 1 ≤ α) (hαβ : α < β) (h2α : 2 * α ≤ β + 1) (ht : 1 ≤ t) :
    idealOfVars (Fin 3) K ∈
        associatedPrimes (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ idealPQ K β α β ^ t) ↔
      α + 1 ≤ t ∧ t ≤ β := by
  have hcrit := not_mem_associatedPrimes_idealPQ_pow_iff (K := K) (β := β) (p := α) (q := β)
    (t := t) hαβ.le ht
  rw [← not_iff_not, hcrit]
  constructor
  · rintro hmono ⟨ht1, ht2⟩
    by_cases h2t : 2 * t ≤ β + 1
    · refine not_firstQuestionMinZ_mono_of_gap (β := β) (p := α) (q := β) (t := t) (h := 0)
        (by omega) ?_ ?_ hmono
      · rw [firstQuestionEnd_def, firstQuestionStart_def]; omega
      · rw [firstQuestionBlockVal_start, firstQuestionBlockVal_end (Nat.zero_le t)]
        simp only [zero_mul, zero_add, Nat.sub_zero, one_mul]
        nlinarith
    · set h := 2 * t - β - 1
      refine not_firstQuestionMinZ_mono_of_gap (β := β) (p := α) (q := β) (t := t) (h := h)
        (by omega) ?_ ?_ hmono
      · rw [firstQuestionEnd_def, firstQuestionStart_def]
        have : h + β + 1 = 2 * t := by omega
        nlinarith
      · rw [firstQuestionBlockVal_start, firstQuestionBlockVal_end (by omega)]
        rw [show (h + 1) * β * α = h * β * α + β * α by ring]
        zify [show h ≤ t by omega]
        have h2αz : 2 * (α : ℤ) ≤ (β : ℤ) + 1 := by exact_mod_cast h2α
        have h2tz : (β : ℤ) + 1 < 2 * (t : ℤ) := by omega
        have htβz : (t : ℤ) ≤ (β : ℤ) := by exact_mod_cast ht2
        have hhz : (h : ℤ) = 2 * (t : ℤ) - (β : ℤ) - 1 := by omega
        nlinarith
  · intro hnot
    rcases (by omega : t ≤ α ∨ β + 1 ≤ t) with htα | htβ
    · refine firstQuestionMinZ_mono_of_step fun h hht ↦ ?_
      have hdisj : firstQuestionEnd β t h ≤ h * (β + 2) + β + 1 := by
        rw [firstQuestionEnd_def]; nlinarith
      rw [min_eq_right hdisj, firstQuestionBlockVal_start, firstQuestionBlockVal_end hht.le]
      rw [show (h + 1) * β * α = h * β * α + β * α by ring]
      zify [show h ≤ t by omega]
      have htαz : (t : ℤ) ≤ (α : ℤ) := by exact_mod_cast htα
      have hαβz : (α : ℤ) < (β : ℤ) := by exact_mod_cast hαβ
      nlinarith
    · exact firstQuestionMinZ_mono_of_beta_lt htβ

/-- **Second parameter range**: for `α < β` with `2 * α > β + 1`
(which automatically forces `3 ≤ α`) and `γ = β - α + 1`, `I_{α, β} = I(γ, 2 γ - 1)` satisfies
`𝔪 ∈ Ass(R ⧸ I_{α, β}^t) ↔ α + 1 ≤ t ≤ β` for every `t ≥ 1`. -/
theorem mem_associatedPrimes_firstRangeTwo_pow {K : Type*} [Field K] {α β t : ℕ}
    (hαβ : α < β) (h2α : β + 1 < 2 * α) (ht : 1 ≤ t) :
    idealOfVars (Fin 3) K ∈
        associatedPrimes (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸
            idealPQ K β (β - α + 1) (2 * (β - α + 1) - 1) ^ t) ↔
      α + 1 ≤ t ∧ t ≤ β := by
  set γ := β - α + 1
  have hγ2 : 2 ≤ γ := by omega
  have h2γβ : 2 * γ ≤ β := by omega
  have hcrit := not_mem_associatedPrimes_idealPQ_pow_iff (K := K) (β := β) (p := γ)
    (q := 2 * γ - 1) (t := t) (by omega) ht
  rw [← not_iff_not, hcrit]
  constructor
  · rintro hmono ⟨ht1, ht2⟩
    set h := 2 * t - β - 1
    refine not_firstQuestionMinZ_mono_of_gap (β := β) (p := γ) (q := 2 * γ - 1) (t := t)
      (h := h) (by omega) ?_ ?_ hmono
    · rw [firstQuestionEnd_def, firstQuestionStart_def]
      have : h + β + 1 = 2 * t := by omega
      nlinarith
    · rw [firstQuestionBlockVal_start, firstQuestionBlockVal_end (by omega)]
      rw [show (h + 1) * β * γ = h * β * γ + β * γ by ring]
      zify [show h ≤ t by omega, show 1 ≤ 2 * γ by omega]
      have hhz : (h : ℤ) = 2 * (t : ℤ) - (β : ℤ) - 1 := by omega
      have hγz : (γ : ℤ) = (β : ℤ) - (α : ℤ) + 1 := by omega
      have ht1z : (α : ℤ) + 1 ≤ (t : ℤ) := by exact_mod_cast ht1
      nlinarith
  · intro hnot
    rcases (by omega : t ≤ α ∨ β + 1 ≤ t) with htα | htβ
    · by_cases h2t : 2 * t ≤ β + 1
      · refine firstQuestionMinZ_mono_of_step fun h hht ↦ ?_
        have hdisj : firstQuestionEnd β t h ≤ h * (β + 2) + β + 1 := by
          rw [firstQuestionEnd_def]; nlinarith
        rw [min_eq_right hdisj, firstQuestionBlockVal_start, firstQuestionBlockVal_end hht.le]
        rw [show (h + 1) * β * γ = h * β * γ + β * γ by ring]
        zify [show h ≤ t by omega, show 1 ≤ 2 * γ by omega]
        have h2tz : 2 * (t : ℤ) ≤ (β : ℤ) + 1 := by exact_mod_cast h2t
        have h2γz : 2 * (γ : ℤ) ≤ (β : ℤ) := by exact_mod_cast h2γβ
        have hγ2z : 2 ≤ (γ : ℤ) := by exact_mod_cast hγ2
        nlinarith
      · set H := 2 * t - β
        refine firstQuestionMinZ_mono_of_step fun h hht ↦ ?_
        by_cases hhH : h + 1 ≤ H
        · have hleE : h * (β + 2) + β + 1 ≤ firstQuestionEnd β t h := by
            rw [firstQuestionEnd_def]
            have : h + β + 1 ≤ 2 * t := by omega
            nlinarith
          rw [min_eq_left hleE, firstQuestionBlockVal_start, firstQuestionBlockVal_def,
            firstQuestionStart_def]
          have hu : h * (β + 2) + β + 1 - h * (β + 2) = β + 1 := by omega
          dsimp only
          rw [hu, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          rw [show (h + 1) * β * γ = h * β * γ + β * γ by ring]
          zify [show t ≤ β + 1 by omega, show 1 ≤ 2 * γ by omega]
          have hγz : (γ : ℤ) = (β : ℤ) - (α : ℤ) + 1 := by omega
          have hhHz : (h : ℤ) + 1 ≤ 2 * (t : ℤ) - (β : ℤ) := by omega
          have htαz : (t : ℤ) ≤ (α : ℤ) := by exact_mod_cast htα
          have hγ2z : 2 ≤ (γ : ℤ) := by exact_mod_cast hγ2
          nlinarith
        · have hdisj : firstQuestionEnd β t h ≤ h * (β + 2) + β + 1 := by
            rw [firstQuestionEnd_def]
            have : 2 * t ≤ h + β := by omega
            nlinarith
          rw [min_eq_right hdisj, firstQuestionBlockVal_start, firstQuestionBlockVal_end hht.le]
          rw [show (h + 1) * β * γ = h * β * γ + β * γ by ring]
          zify [show h ≤ t by omega, show 1 ≤ 2 * γ by omega]
          have hhHz : 2 * (t : ℤ) - (β : ℤ) ≤ (h : ℤ) := by omega
          have htβz : (t : ℤ) < (β : ℤ) := by omega
          have hγ2z : 2 ≤ (γ : ℤ) := by exact_mod_cast hγ2
          nlinarith
    · exact firstQuestionMinZ_mono_of_beta_lt htβ

end RangeLemmas

/-! ### 5. Theorem 2.5, Question 1.3, and Corollary 2.7 -/

section MainResults

private lemma firstQuestionIdeal_of_le (K : Type*) [CommSemiring K] {α β : ℕ}
    (h : 2 * α ≤ β + 1) :
    firstQuestionIdeal K α β = idealPQ K β α β := by
  rw [firstQuestionIdeal_def, firstRangeParam_def, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]

private lemma firstQuestionIdeal_of_gt (K : Type*) [CommSemiring K] {α β : ℕ}
    (hαβ : α < β) (h : β + 1 < 2 * α) :
    firstQuestionIdeal K α β = idealPQ K β (β - α + 1) (2 * (β - α + 1) - 1) := by
  rw [firstQuestionIdeal_def, firstRangeParam_def, ite_eq_right_iff.mpr (by omega)]
  have hsub : β + 1 - α = β - α + 1 := by omega
  simp [hsub]

/-- Membership of the homogeneous maximal ideal `𝔪 = (x, y, z)` in `Ass(R ⧸ I_{α, β}^t)`. -/
theorem mem_associatedPrimes_firstQuestionIdeal_pow {K : Type*} [Field K] {α β t : ℕ}
    (hα : 1 ≤ α) (hαβ : α < β) (ht : 1 ≤ t) :
    idealOfVars (Fin 3) K ∈
        associatedPrimes (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ firstQuestionIdeal K α β ^ t) ↔
      α + 1 ≤ t ∧ t ≤ β := by
  by_cases h2α : 2 * α ≤ β + 1
  · rw [firstQuestionIdeal_of_le K h2α]
    exact mem_associatedPrimes_firstRangeOne_pow hα hαβ h2α ht
  · rw [firstQuestionIdeal_of_gt K hαβ (by omega)]
    exact mem_associatedPrimes_firstRangeTwo_pow hαβ (by omega) ht

/-- **Minimal primes of `I_{α, β}`**: for `1 ≤ α < β`,
`Min(I_{α, β}) = {(x, y), (x, z)}`. -/
theorem minimalPrimes_firstQuestionIdeal {K : Type*} [Field K] {α β : ℕ}
    (hα : 1 ≤ α) (hαβ : α < β) :
    (firstQuestionIdeal K α β).minimalPrimes =
      {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))} := by
  by_cases h2α : 2 * α ≤ β + 1
  · rw [firstQuestionIdeal_of_le K h2α]; exact minimalPrimes_idealPQ hα
  · rw [firstQuestionIdeal_of_gt K hαβ (by omega)]; exact minimalPrimes_idealPQ (by omega)

private lemma minimalPrimes_pow_eq {R : Type*} [CommRing R] {I : Ideal R} {t : ℕ} (ht : 1 ≤ t) :
    (I ^ t).minimalPrimes = I.minimalPrimes := by
  have hpred : (fun Q : Ideal R ↦ Q.IsPrime ∧ I ^ t ≤ Q) =
      (fun Q : Ideal R ↦ Q.IsPrime ∧ I ≤ Q) := by
    funext Q
    apply propext
    refine ⟨fun ⟨hQp, hle⟩ ↦ ⟨hQp, fun a ha ↦ hQp.mem_of_pow_mem t (hle (Ideal.pow_mem_pow ha t))⟩,
      fun ⟨hQp, hle⟩ ↦ ⟨hQp, (Ideal.pow_le_self (by omega)).trans hle⟩⟩
  change {Q | Minimal (fun Q : Ideal R ↦ Q.IsPrime ∧ I ^ t ≤ Q) Q} =
    {Q | Minimal (fun Q : Ideal R ↦ Q.IsPrime ∧ I ≤ Q) Q}
  rw [hpred]

private lemma coordVarIdeal_eq_of_pair_le {K : Type*} [Field K] {S : Finset (Fin 3)}
    {i : Fin 3} (hi : i = 1 ∨ i = 2)
    (hle : coordVarIdeal K ({0, i} : Set (Fin 3)) ≤ coordVarIdeal K (S : Set (Fin 3))) :
    coordVarIdeal K (S : Set (Fin 3)) = coordVarIdeal K ({0, i} : Set (Fin 3)) ∨
      coordVarIdeal K (S : Set (Fin 3)) = idealOfVars (Fin 3) K := by
  have h0S : (0 : Fin 3) ∈ S :=
    Finset.mem_coe.mp (X_mem_coordVarIdeal_iff.mp (hle (X_mem_coordVarIdeal_iff.mpr (by simp))))
  have hiS : i ∈ S :=
    Finset.mem_coe.mp (X_mem_coordVarIdeal_iff.mp (hle (X_mem_coordVarIdeal_iff.mpr (by simp))))
  rcases hi with rfl | rfl
  · by_cases h2S : (2 : Fin 3) ∈ S
    · right
      have hSu : (S : Set (Fin 3)) = Set.univ := by ext j; fin_cases j <;> simp [h0S, hiS, h2S]
      rw [hSu, coordVarIdeal_univ]
    · left
      have hS01 : (S : Set (Fin 3)) = {0, 1} := by ext j; fin_cases j <;> simp [h0S, hiS, h2S]
      rw [hS01]
  · by_cases h1S : (1 : Fin 3) ∈ S
    · right
      have hSu : (S : Set (Fin 3)) = Set.univ := by ext j; fin_cases j <;> simp [h0S, h1S, hiS]
      rw [hSu, coordVarIdeal_univ]
    · left
      have hS02 : (S : Set (Fin 3)) = {0, 2} := by ext j; fin_cases j <;> simp [h0S, h1S, hiS]
      rw [hS02]

/-- **Associated primes of powers of `I_{α, β}`**: for `1 ≤ α < β` and every `t ≥ 1`, `Ass(R ⧸
I_{α, β}^t)` equals
`{(x, y), (x, z), 𝔪}` if `α + 1 ≤ t ≤ β`, and `{(x, y), (x, z)}` otherwise. -/
theorem associatedPrimes_firstQuestionIdeal_pow {K : Type*} [Field K] {α β t : ℕ}
    (hα : 1 ≤ α) (hαβ : α < β) (ht : 1 ≤ t) :
    associatedPrimes (MvPolynomial (Fin 3) K)
        (MvPolynomial (Fin 3) K ⧸ firstQuestionIdeal K α β ^ t) =
      if α + 1 ≤ t ∧ t ≤ β then
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3)),
          idealOfVars (Fin 3) K}
      else
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))} := by
  let R := MvPolynomial (Fin 3) K
  let I := firstQuestionIdeal K α β
  let P1 : Ideal R := coordVarIdeal K ({0, 1} : Set (Fin 3))
  let P2 : Ideal R := coordVarIdeal K ({0, 2} : Set (Fin 3))
  let 𝔪 : Ideal R := idealOfVars (Fin 3) K
  have hminIt : (I ^ t).minimalPrimes = {P1, P2} :=
    (minimalPrimes_pow_eq ht).trans (minimalPrimes_firstQuestionIdeal hα hαβ)
  have hmin_sub : (I ^ t).minimalPrimes ⊆ associatedPrimes R (R ⧸ I ^ t) := fun Q hQ ↦
    Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes _ _
      (by simpa only [Ideal.annihilator_quotient] using hQ)
  have hP1_ass : P1 ∈ associatedPrimes R (R ⧸ I ^ t) := hmin_sub (by rw [hminIt]; simp)
  have hP2_ass : P2 ∈ associatedPrimes R (R ⧸ I ^ t) := hmin_sub (by rw [hminIt]; simp)
  have hIt_ne_top : I ^ t ≠ ⊤ := fun htop ↦ by
    have hI_le_P1 : I ≤ P1 := by
      dsimp only [I]; rw [firstQuestionIdeal_def]; exact idealPQ_le_coordVarIdeal_01 _ _ _
    exact (isPrime_coordVarIdeal K _).ne_top
      (top_unique (htop ▸ (Ideal.pow_le_self (by omega)).trans hI_le_P1))
  have hass_sub : associatedPrimes R (R ⧸ I ^ t) ⊆ {P1, P2, 𝔪} := by
    intro Q hQ
    have hQp : Q.IsPrime := hQ.1
    have hItQ : I ^ t ≤ Q := fun r hr ↦ hQ.annihilator_le <| Submodule.mem_annihilator.mpr
      fun x _ ↦ by
        induction x using Quotient.inductionOn' with
        | h y =>
          change Ideal.Quotient.mk (I ^ t) (r * y) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right y (I ^ t) hr
    have hIQ : I ≤ Q := fun a ha ↦ hQp.mem_of_pow_mem t (hItQ (Ideal.pow_mem_pow ha t))
    obtain ⟨S, hSQ⟩ := ((isMonomialIdeal_firstQuestionIdeal K α β).pow t
      |>.associatedPrimes_quotient_subset_range_coordVarIdeal hIt_ne_top) hQ
    dsimp only at hSQ
    have h12 : P1 ≤ Q ∨ P2 ≤ Q := by
      dsimp only [I] at hIQ; rw [firstQuestionIdeal_def] at hIQ
      exact prime_contains_01_or_02_of_idealPQ_le hQp hIQ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h12 with h1Q | h2Q
    · rcases coordVarIdeal_eq_of_pair_le (Or.inl rfl) (hSQ.symm ▸ h1Q) with h | h
      · exact Or.inl (hSQ.symm.trans h)
      · exact Or.inr (Or.inr (hSQ.symm.trans h))
    · rcases coordVarIdeal_eq_of_pair_le (Or.inr rfl) (hSQ.symm ▸ h2Q) with h | h
      · exact Or.inr (Or.inl (hSQ.symm.trans h))
      · exact Or.inr (Or.inr (hSQ.symm.trans h))
  have h𝔪_iff : 𝔪 ∈ associatedPrimes R (R ⧸ I ^ t) ↔ α + 1 ≤ t ∧ t ≤ β :=
    mem_associatedPrimes_firstQuestionIdeal_pow hα hαβ ht
  split_ifs with hrange
  · ext Q
    refine ⟨fun hQ ↦ hass_sub hQ, fun hQ ↦ ?_⟩
    rcases (by simpa using hQ : Q = P1 ∨ Q = P2 ∨ Q = 𝔪) with rfl | rfl | rfl
    · exact hP1_ass
    · exact hP2_ass
    · exact h𝔪_iff.mpr hrange
  · ext Q
    constructor
    · intro hQ
      rcases (by simpa using hass_sub hQ : Q = P1 ∨ Q = P2 ∨ Q = 𝔪) with rfl | rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
      · exact (hrange (h𝔪_iff.mp hQ)).elim
    · intro hQ
      rcases (by simpa using hQ : Q = P1 ∨ Q = P2) with rfl | rfl
      · exact hP1_ass
      · exact hP2_ass

/-- Three-branch associated-prime characterization:
`Ass(R ⧸ I_{α, β}^t)` equals `{(x, y), (x, z)}` for `1 ≤ t ≤ α`,
`{(x, y), (x, z), 𝔪}` for `α + 1 ≤ t ≤ β`, and `{(x, y), (x, z)}` for `t ≥ β + 1`. -/
theorem associatedPrimes_firstQuestionIdeal_pow_cases {K : Type*} [Field K] {α β : ℕ}
    (hα : 1 ≤ α) (hαβ : α < β) :
    (∀ t, 1 ≤ t → t ≤ α →
      associatedPrimes (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ firstQuestionIdeal K α β ^ t) =
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))}) ∧
    (∀ t, α + 1 ≤ t → t ≤ β →
      associatedPrimes (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ firstQuestionIdeal K α β ^ t) =
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3)),
          idealOfVars (Fin 3) K}) ∧
    (∀ t, β + 1 ≤ t →
      associatedPrimes (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ firstQuestionIdeal K α β ^ t) =
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))}) := by
  refine ⟨fun t ht htα ↦ ?_, fun t ht1 ht2 ↦ ?_, fun t htβ ↦ ?_⟩
  · rw [associatedPrimes_firstQuestionIdeal_pow hα hαβ ht, ite_eq_right_iff.mpr (by omega)]
  · rw [associatedPrimes_firstQuestionIdeal_pow hα hαβ (by omega),
      ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨ht1, ht2⟩).elim)]
  · rw [associatedPrimes_firstQuestionIdeal_pow hα hαβ (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Existence of a trivariate monomial ideal with prescribed middle-range appearance of `𝔪`: for
any `1 ≤ α < β`, there exists a monomial ideal `I ⊂ K[x, y, z]`
such that `Ass(R ⧸ I^t) = Min(I)` for `1 ≤ t ≤ α` and `t ≥ β + 1`, and
`Ass(R ⧸ I^t) = Min(I) ∪ {𝔪}` for `α + 1 ≤ t ≤ β`. -/
theorem exists_monomialIdeal_question_one {K : Type*} [Field K] {α β : ℕ}
    (hα : 1 ≤ α) (hαβ : α < β) :
    ∃ I : Ideal (MvPolynomial (Fin 3) K), IsMonomialIdeal I ∧
      (∀ t, 1 ≤ t → t ≤ α →
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t) =
          I.minimalPrimes) ∧
      (∀ t, α + 1 ≤ t → t ≤ β →
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t) =
          insert (idealOfVars (Fin 3) K) I.minimalPrimes) ∧
      (∀ t, β + 1 ≤ t →
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t) =
          I.minimalPrimes) := by
  refine ⟨firstQuestionIdeal K α β, isMonomialIdeal_firstQuestionIdeal K α β, ?_⟩
  have hcases := associatedPrimes_firstQuestionIdeal_pow_cases (K := K) hα hαβ
  have hmin := minimalPrimes_firstQuestionIdeal (K := K) hα hαβ
  refine ⟨fun t ht htα ↦ (hcases.1 t ht htα).trans hmin.symm, fun t ht1 ht2 ↦ ?_,
    fun t htβ ↦ (hcases.2.2 t htβ).trans hmin.symm⟩
  rw [hcases.2.1 t ht1 ht2, hmin]
  ext Q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- **Depth of powers of `I_{α, β}`**: for `1 ≤ α < β` and every
`t ≥ 1`, `depth_𝔪(R ⧸ I_{α, β}^t)` equals `0` if `α + 1 ≤ t ≤ β`, and `1` otherwise. -/
theorem depth_firstQuestionIdeal_pow {K : Type*} [Field K] {α β t : ℕ}
    (hα : 1 ≤ α) (hαβ : α < β) (ht : 1 ≤ t) :
    Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ firstQuestionIdeal K α β ^ t)) =
      if α + 1 ≤ t ∧ t ≤ β then 0 else 1 := by
  have hdich := depth_pow_dichotomy (isMonomialIdeal_firstQuestionIdeal K α β)
    (not_isPrincipal_firstQuestionIdeal α β) ht
  have hmem := mem_associatedPrimes_firstQuestionIdeal_pow (K := K) hα hαβ ht
  split_ifs with hrange
  · exact hdich.1 (hmem.mpr hrange)
  · exact hdich.2 (fun h ↦ hrange (hmem.mp h))

/-- Three-branch depth characterization: `depth_𝔪(R ⧸ I_{α, β}^t)` is
`1` for `1 ≤ t ≤ α`, `0` for `α + 1 ≤ t ≤ β`, and `1` for `t ≥ β + 1`. -/
theorem depth_firstQuestionIdeal_pow_cases {K : Type*} [Field K] {α β : ℕ}
    (hα : 1 ≤ α) (hαβ : α < β) :
    (∀ t, 1 ≤ t → t ≤ α →
      Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ firstQuestionIdeal K α β ^ t)) = 1) ∧
    (∀ t, α + 1 ≤ t → t ≤ β →
      Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ firstQuestionIdeal K α β ^ t)) = 0) ∧
    (∀ t, β + 1 ≤ t →
      Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ firstQuestionIdeal K α β ^ t)) = 1) := by
  refine ⟨fun t ht htα ↦ ?_, fun t ht1 ht2 ↦ ?_, fun t htβ ↦ ?_⟩
  · rw [depth_firstQuestionIdeal_pow hα hαβ ht, ite_eq_right_iff.mpr (by omega)]
  · rw [depth_firstQuestionIdeal_pow hα hαβ (by omega),
      ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨ht1, ht2⟩).elim)]
  · rw [depth_firstQuestionIdeal_pow hα hαβ (by omega), ite_eq_right_iff.mpr (by omega)]

/-- For `1 ≤ α < β`, `I_{α, β}` exhibits fluctuation in associated primes of powers. -/
theorem hasAssFluctuation_firstQuestionIdeal {K : Type*} [Field K] {α β : ℕ}
    (hα : 1 ≤ α) (hαβ : α < β) :
    HasAssFluctuation (firstQuestionIdeal K α β) := by
  rw [hasAssFluctuation_iff]
  refine ⟨idealOfVars (Fin 3) K, ?_, (isMaximal_idealOfVars (Fin 3) K).isPrime,
    α, α + 1, β + 1, hα, by omega, by omega, Or.inr ⟨?_, ?_, ?_⟩⟩
  · rw [← coordVarIdeal_univ]; exact isMonomialIdeal_coordVarIdeal K Set.univ
  · rw [mem_associatedPrimes_firstQuestionIdeal_pow hα hαβ hα]; omega
  · rw [mem_associatedPrimes_firstQuestionIdeal_pow hα hαβ (by omega)]; omega
  · rw [mem_associatedPrimes_firstQuestionIdeal_pow hα hαβ (by omega)]; omega

/-- For `1 ≤ α < β`, `I_{α, β}` exhibits fluctuation in depths of powers. -/
theorem hasDepthFluctuation_firstQuestionIdeal {K : Type*} [Field K] {α β : ℕ}
    (hα : 1 ≤ α) (hαβ : α < β) :
    HasDepthFluctuation (firstQuestionIdeal K α β) := by
  rw [hasDepthFluctuation_iff]
  have hc := depth_firstQuestionIdeal_pow_cases (K := K) hα hαβ
  refine ⟨α, α + 1, β + 1, hα, by omega, by omega, Or.inl ⟨?_, ?_⟩⟩
  · rw [hc.2.1 (α + 1) le_rfl (by omega), hc.1 α hα le_rfl]; exact zero_lt_one
  · rw [hc.2.1 (α + 1) le_rfl (by omega), hc.2.2 (β + 1) le_rfl]; exact zero_lt_one

end MainResults

end Papers.arxiv_2610_27916
