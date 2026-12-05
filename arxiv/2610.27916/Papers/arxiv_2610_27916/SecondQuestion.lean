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

import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Construction for the Second Question: Fluctuation of Associated Primes and Depths

This module formalizes Section 3 of *On the Fluctuations of Associated Primes and Depths of
Powers of Monomial Ideals* (`arXiv:2610.27916`), constructing a family of trivariate monomial
ideals `I = J + L ⊂ K[x, y, z]` parameterized by integers `1 ≤ a < b` for which the homogeneous
maximal ideal `𝔪 = (x, y, z)` appears in `Ass(R ⧸ I ^ t)` for `1 ≤ t ≤ a`, disappears for
`a + 1 ≤ t ≤ b`, and reappears for `t ≥ b + 1`.

## Main declarations

- `Papers.arxiv_2610_27916.secondQuestionJ`,
  `Papers.arxiv_2610_27916.secondQuestionL`,
  `Papers.arxiv_2610_27916.secondQuestionI`
- `Papers.arxiv_2610_27916.isMonomialIdeal_secondQuestionJ`,
  `Papers.arxiv_2610_27916.isMonomialIdeal_secondQuestionL`,
  `Papers.arxiv_2610_27916.isMonomialIdeal_secondQuestionI`,
  `Papers.arxiv_2610_27916.not_isPrincipal_secondQuestionI`
- `Papers.arxiv_2610_27916.secondQuestionI_pow_eq_J_pow`
- `Papers.arxiv_2610_27916.minimalPrimes_secondQuestionJ`,
  `Papers.arxiv_2610_27916.associatedPrimes_secondQuestionJ_pow`
- `Papers.arxiv_2610_27916.minimalPrimes_secondQuestionI`,
  `Papers.arxiv_2610_27916.associatedPrimes_secondQuestionI_pow`,
  `Papers.arxiv_2610_27916.associatedPrimes_secondQuestionI_pow_cases`,
  `Papers.arxiv_2610_27916.exists_monomialIdeal_secondQuestion`
- `Papers.arxiv_2610_27916.depth_secondQuestionI_pow`,
  `Papers.arxiv_2610_27916.hasAssFluctuation_secondQuestionI`,
  `Papers.arxiv_2610_27916.hasDepthFluctuation_secondQuestionI`

## Source correspondence

Cites `MANUSCRIPT-CNQ.tex` (`arXiv:2610.27916`):

- Section 3 (, line 767): `secondQuestionJ`, `secondQuestionL`,
  `secondQuestionI`.
- Section 3 (, lines 778–845): `secondQuestionI_pow_eq_J_pow`.
- Section 3 (, lines 850–905): `minimalPrimes_secondQuestionJ`,
  `associatedPrimes_secondQuestionJ_pow`.
- Section 3 (, lines 765–772, 912–943) and Section 1 (,
  lines 176–186): `minimalPrimes_secondQuestionI`, `associatedPrimes_secondQuestionI_pow`,
  `associatedPrimes_secondQuestionI_pow_cases`, `exists_monomialIdeal_secondQuestion`.
- Section 3 (, lines 949–960): `depth_secondQuestionI_pow`,
  `hasAssFluctuation_secondQuestionI`, `hasDepthFluctuation_secondQuestionI`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27916

open MvPolynomial

/-! ### 1. Ideals `J`, `L`, and `I` -/

section Defs

variable (K : Type*) [CommSemiring K]

/-- The four-generator trivariate monomial ideal
`J = (x ^ (b + 3), x ^ (b + 2) * y * z, x * y ^ (b + 2) * z ^ b, y ^ (b + 3) * z ^ (b + 1))`
from . -/
noncomputable def secondQuestionJ (b : ℕ) : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span
    {trivarMon K (b + 3) 0 0, trivarMon K (b + 2) 1 1,
      trivarMon K 1 (b + 2) b, trivarMon K 0 (b + 3) (b + 1)}

lemma secondQuestionJ_def (b : ℕ) :
    secondQuestionJ K b =
      Ideal.span
        {trivarMon K (b + 3) 0 0, trivarMon K (b + 2) 1 1,
          trivarMon K 1 (b + 2) b, trivarMon K 0 (b + 3) (b + 1)} := by
  rfl

/-- The trivariate monomial ideal `L = (z ^ ((a + 1) * (b + 1))) * (x, y) ^ (2 * b - a + 3)`
from . -/
noncomputable def secondQuestionL (a b : ℕ) : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span {trivarMon K 0 0 ((a + 1) * (b + 1))} *
    coordVarIdeal K ({0, 1} : Set (Fin 3)) ^ (2 * b - a + 3)

lemma secondQuestionL_def (a b : ℕ) :
    secondQuestionL K a b =
      Ideal.span {trivarMon K 0 0 ((a + 1) * (b + 1))} *
        coordVarIdeal K ({0, 1} : Set (Fin 3)) ^ (2 * b - a + 3) := by
  rfl

/-- The trivariate monomial ideal `I = J + L` from . -/
noncomputable def secondQuestionI (a b : ℕ) : Ideal (MvPolynomial (Fin 3) K) :=
  secondQuestionJ K b ⊔ secondQuestionL K a b

lemma secondQuestionI_def (a b : ℕ) :
    secondQuestionI K a b = secondQuestionJ K b ⊔ secondQuestionL K a b := by
  rfl

end Defs

/-! ### 2. Private Algebraic Helpers -/

section Helpers

private lemma support_monomial_one {σ R : Type*} [CommSemiring R] [Nontrivial R] (α : σ →₀ ℕ) :
    (monomial α (1 : R)).support = {α} := by
  classical
  rw [support_monomial]
  simp

private lemma X_mem_coordVarIdeal_iff {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {S : Set σ} {i : σ} :
    (X i : MvPolynomial σ R) ∈ coordVarIdeal R S ↔ i ∈ S := by
  rw [mem_coordVarIdeal_iff, X, support_monomial_one]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨j, hjS, hne⟩
    by_cases hji : j = i
    · exact hji ▸ hjS
    · exact absurd (Finsupp.single_eq_of_ne hji) hne
  · intro hiS
    exact ⟨i, hiS, by simp⟩

private lemma ideal_pow_mono {R : Type*} [CommSemiring R] {I J : Ideal R} (h : I ≤ J) (n : ℕ) :
    I ^ n ≤ J ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h

private lemma ideal_span_pair_pow {R : Type*} [CommSemiring R] (u v : R) (n : ℕ) :
    Ideal.span ({u, v} : Set R) ^ n =
      Ideal.span (Set.range fun i : Fin (n + 1) ↦ u ^ (n - i.1) * v ^ i.1) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, ← Ideal.span_singleton_one]
    congr 1; ext x
    simp only [Set.mem_singleton_iff, Set.mem_range]
    exact ⟨fun hx ↦ ⟨0, by simp [hx]⟩, fun ⟨i, hi⟩ ↦ by simpa [Fin.eq_zero i] using hi.symm⟩
  | succ n ih =>
    rw [pow_succ, ih, Ideal.span_mul_span]
    congr 1; ext x
    simp only [Set.mem_mul, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, w, rfl | rfl, rfl⟩
      · refine ⟨⟨i.1, by omega⟩, ?_⟩
        rw [show n + 1 - i.1 = (n - i.1) + 1 by omega, pow_succ]; ring
      · refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
        rw [show n + 1 - (i.1 + 1) = n - i.1 by omega, pow_succ]; ring
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 = 0
      · refine ⟨u ^ n * v ^ 0, ⟨⟨0, by omega⟩, by simp⟩, u, Or.inl rfl, ?_⟩
        rw [hi]; simp [pow_succ]
      · obtain ⟨k, hk⟩ : ∃ k, i.1 = k + 1 := ⟨i.1 - 1, by omega⟩
        refine ⟨u ^ (n - k) * v ^ k, ⟨⟨k, by omega⟩, rfl⟩, v, Or.inr rfl, ?_⟩
        rw [hk, show n + 1 - (k + 1) = n - k by omega, pow_succ]; ring

private lemma sup_pow_eq_iSup {R : Type*} [CommSemiring R] (I J : Ideal R) (t : ℕ) :
    (I ⊔ J) ^ t = ⨆ s : Fin (t + 1), I ^ s.1 * J ^ (t - s.1) := by
  induction t with
  | zero =>
    rw [pow_zero]
    refine le_antisymm ?_ (iSup_le fun s ↦ by simp [Fin.eq_zero s])
    have h0 : I ^ (0 : Fin 1).1 * J ^ (0 - (0 : Fin 1).1) = 1 := by simp
    exact h0 ▸ le_iSup (fun s : Fin 1 ↦ I ^ s.1 * J ^ (0 - s.1)) 0
  | succ t ih =>
    rw [pow_succ, ih]
    refine le_antisymm ?_ ?_
    · rw [Submodule.mul_sup, Ideal.iSup_mul, Ideal.iSup_mul]
      refine sup_le (iSup_le fun s ↦ ?_) (iSup_le fun s ↦ ?_)
      · have hmul : I ^ s.1 * J ^ (t - s.1) * I = I ^ (s.1 + 1) * J ^ (t + 1 - (s.1 + 1)) := by
          rw [mul_right_comm, ← pow_succ, Nat.add_sub_add_right]
        rw [hmul]
        exact le_iSup (fun r : Fin (t + 2) ↦ I ^ r.1 * J ^ (t + 1 - r.1)) ⟨s.1 + 1, by omega⟩
      · have hmul : I ^ s.1 * J ^ (t - s.1) * J = I ^ s.1 * J ^ (t + 1 - s.1) := by
          rw [mul_assoc, ← pow_succ, show t + 1 - s.1 = (t - s.1) + 1 by omega]
        rw [hmul]
        exact le_iSup (fun r : Fin (t + 2) ↦ I ^ r.1 * J ^ (t + 1 - r.1)) ⟨s.1, by omega⟩
    · refine iSup_le fun r ↦ ?_
      by_cases hr : r.1 = 0
      · have heq : I ^ r.1 * J ^ (t + 1 - r.1) = (I ^ 0 * J ^ t) * J := by
          rw [hr, Nat.sub_zero, pow_succ, mul_assoc]
        rw [heq]
        exact Ideal.mul_mono
          (le_iSup (fun s : Fin (t + 1) ↦ I ^ s.1 * J ^ (t - s.1)) ⟨0, by omega⟩) le_sup_right
      · obtain ⟨k, hk⟩ : ∃ k, r.1 = k + 1 := ⟨r.1 - 1, by omega⟩
        have heq : I ^ r.1 * J ^ (t + 1 - r.1) = (I ^ k * J ^ (t - k)) * I := by
          rw [hk, Nat.add_sub_add_right, mul_right_comm, ← pow_succ]
        rw [heq]
        exact Ideal.mul_mono
          (le_iSup (fun s : Fin (t + 1) ↦ I ^ s.1 * J ^ (t - s.1)) ⟨k, by omega⟩) le_sup_left

private lemma factorA_mul_factorB (K : Type*) [CommSemiring K] (b : ℕ) :
    Ideal.span ({trivarMon K 1 0 0, trivarMon K 0 1 1} : Set (MvPolynomial (Fin 3) K)) *
        Ideal.span ({trivarMon K (b + 2) 0 0, trivarMon K 0 (b + 2) b} :
          Set (MvPolynomial (Fin 3) K)) =
      secondQuestionJ K b := by
  rw [secondQuestionJ_def, Ideal.span_mul_span]
  congr 1; ext f
  simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩
    · left; rw [trivarMon_mul]; congr 1; omega
    · right; right; left; rw [trivarMon_mul]; simp
    · right; left; rw [trivarMon_mul]; congr 1; omega
    · right; right; right; rw [trivarMon_mul]; congr 1 <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, _, Or.inl rfl, by rw [trivarMon_mul]; congr 1; omega⟩
    · exact ⟨_, Or.inr rfl, _, Or.inl rfl, by rw [trivarMon_mul]; congr 1; omega⟩
    · exact ⟨_, Or.inl rfl, _, Or.inr rfl, by rw [trivarMon_mul]; simp⟩
    · exact ⟨_, Or.inr rfl, _, Or.inr rfl, by rw [trivarMon_mul]; congr 1 <;> omega⟩

private lemma coordVarIdeal_zero_one_eq_span (K : Type*) [CommSemiring K] :
    coordVarIdeal K ({0, 1} : Set (Fin 3)) =
      Ideal.span ({trivarMon K 1 0 0, trivarMon K 0 1 0} : Set (MvPolynomial (Fin 3) K)) := by
  rw [coordVarIdeal_def]
  congr 1; ext f
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl | rfl, rfl⟩
    · left; rw [trivarMon_eq_X_pow_mul]; simp
    · right; rw [trivarMon_eq_X_pow_mul]; simp
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl, by rw [trivarMon_eq_X_pow_mul]; simp⟩
    · exact ⟨1, Or.inr rfl, by rw [trivarMon_eq_X_pow_mul]; simp⟩

private lemma secondQuestionJ_pow_eq_span (K : Type*) [CommSemiring K] (b t : ℕ) :
    secondQuestionJ K b ^ t =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
        Set.range (fun p : Fin (t + 1) × Fin (t + 1) ↦
          trivarExp (t * (b + 3) - (p.1.1 * (b + 2) + p.2.1))
            (p.1.1 * (b + 2) + p.2.1) (p.1.1 * b + p.2.1))) := by
  have hprod : ∀ ℓ j : Fin (t + 1),
      (trivarMon K 1 0 0 ^ (t - j.1) * trivarMon K 0 1 1 ^ j.1) *
          (trivarMon K (b + 2) 0 0 ^ (t - ℓ.1) * trivarMon K 0 (b + 2) b ^ ℓ.1) =
        monomial (trivarExp (t * (b + 3) - (ℓ.1 * (b + 2) + j.1))
          (ℓ.1 * (b + 2) + j.1) (ℓ.1 * b + j.1)) (1 : K) := by
    intro ℓ j
    rw [trivarMon_pow, trivarMon_pow, trivarMon_mul, trivarMon_pow, trivarMon_pow, trivarMon_mul,
      trivarMon_mul, trivarMon_def]
    congr 2
    apply trivarExp_eq_iff.mpr
    have hle : ℓ.1 * (b + 2) + j.1 ≤ t * (b + 3) := by nlinarith [ℓ.2, j.2]
    refine ⟨?_, by ring, by ring⟩
    zify [hle, show j.1 ≤ t by omega, show ℓ.1 ≤ t by omega]
    ring
  rw [← factorA_mul_factorB K b, mul_pow, ideal_span_pair_pow, ideal_span_pair_pow,
    Ideal.span_mul_span]
  congr 1; ext f
  simp only [Set.mem_mul, Set.mem_range, Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, _, ⟨ℓ, rfl⟩, rfl⟩
    exact ⟨_, ⟨ℓ, j, rfl⟩, (hprod ℓ j).symm⟩
  · rintro ⟨_, ⟨ℓ, j, rfl⟩, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, _, ⟨ℓ, rfl⟩, hprod ℓ j⟩

private lemma trivarMon_mem_secondQuestionJ_pow_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {b t e₀ e₁ e₂ : ℕ} :
    trivarMon K e₀ e₁ e₂ ∈ secondQuestionJ K b ^ t ↔
      ∃ ℓ j : Fin (t + 1),
        t * (b + 3) - (ℓ.1 * (b + 2) + j.1) ≤ e₀ ∧
        ℓ.1 * (b + 2) + j.1 ≤ e₁ ∧
        ℓ.1 * b + j.1 ≤ e₂ := by
  rw [secondQuestionJ_pow_eq_span, trivarMon_def, mem_ideal_span_monomial_image,
    support_monomial_one]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨_, ⟨ℓ, j, rfl⟩, hle⟩
    exact ⟨ℓ, j, trivarExp_le_iff.mp hle⟩
  · rintro ⟨ℓ, j, h0, h1, h2⟩
    exact ⟨_, ⟨ℓ, j, rfl⟩, trivarExp_le_iff.mpr ⟨h0, h1, h2⟩⟩

private lemma trivarMon_mem_of_le {K : Type*} [CommSemiring K] {I : Ideal (MvPolynomial (Fin 3) K)}
    {a₀ a₁ a₂ b₀ b₁ b₂ : ℕ} (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (hmem : trivarMon K a₀ a₁ a₂ ∈ I) : trivarMon K b₀ b₁ b₂ ∈ I := by
  rw [trivarMon_def] at hmem ⊢
  exact monomial_one_mem_of_le (trivarExp_le_iff.mpr ⟨h0, h1, h2⟩) hmem

private lemma trivarMon_mem_coordVarIdeal_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {S : Set (Fin 3)} {e₀ e₁ e₂ : ℕ} :
    trivarMon K e₀ e₁ e₂ ∈ coordVarIdeal K S ↔
      ((0 : Fin 3) ∈ S ∧ e₀ ≠ 0) ∨ ((1 : Fin 3) ∈ S ∧ e₁ ≠ 0) ∨ ((2 : Fin 3) ∈ S ∧ e₂ ≠ 0) := by
  rw [trivarMon_def, mem_coordVarIdeal_iff, support_monomial_one]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨i, hiS, hne⟩
    fin_cases i
    · left; exact ⟨hiS, by simpa using hne⟩
    · right; left; exact ⟨hiS, by simpa using hne⟩
    · right; right; exact ⟨hiS, by simpa using hne⟩
  · rintro (⟨hS, hne⟩ | ⟨hS, hne⟩ | ⟨hS, hne⟩)
    · exact ⟨0, hS, by simpa using hne⟩
    · exact ⟨1, hS, by simpa using hne⟩
    · exact ⟨2, hS, by simpa using hne⟩

private lemma monomial_mem_iSup_fin_iff {σ R : Type*} [CommSemiring R] [Nontrivial R] {n : ℕ}
    {U : Fin n → Ideal (MvPolynomial σ R)} (hU : ∀ s, IsMonomialIdeal (U s)) {α : σ →₀ ℕ} :
    monomial α (1 : R) ∈ ⨆ s : Fin n, U s ↔ ∃ s : Fin n, monomial α (1 : R) ∈ U s := by
  induction n with
  | zero =>
    simp only [iSup_of_empty, Ideal.mem_bot, monomial_eq_zero, one_ne_zero, false_iff, not_exists]
    exact fun s ↦ Fin.elim0 s
  | succ n ih =>
    have hsplit : (⨆ s : Fin (n + 1), U s) = U 0 ⊔ ⨆ s : Fin n, U s.succ := by
      refine le_antisymm (iSup_le fun s ↦ ?_) (sup_le (le_iSup U 0) (iSup_le fun s ↦ le_iSup U _))
      exact Fin.cases le_sup_left (fun r ↦ le_sup_of_le_right (le_iSup (fun k ↦ U k.succ) r)) s
    rw [hsplit, (hU 0).monomial_mem_sup_iff (isMonomialIdeal_iSup fun s : Fin n ↦ hU s.succ),
      ih (fun s ↦ hU s.succ)]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun ⟨s, hs⟩ ↦ ⟨s.succ, hs⟩),
      fun ⟨s, hs⟩ ↦ Fin.cases (fun h ↦ Or.inl h) (fun r h ↦ Or.inr ⟨r, h⟩) s hs⟩

private lemma minimalPrimes_pow_eq {R : Type*} [CommSemiring R] (I : Ideal R) {t : ℕ}
    (ht : 1 ≤ t) : (I ^ t).minimalPrimes = I.minimalPrimes := by
  have hle_iff : ∀ {P : Ideal R}, P.IsPrime → (I ^ t ≤ P ↔ I ≤ P) := fun hP ↦
    ⟨fun h x hx ↦ hP.mem_of_pow_mem t (h (Ideal.pow_mem_pow hx t)),
      fun h ↦ (Ideal.pow_le_self (by omega)).trans h⟩
  ext P
  constructor
  · rintro ⟨⟨hP, hle⟩, hmin⟩
    exact ⟨⟨hP, (hle_iff hP).mp hle⟩, fun Q hQ hQP ↦ hmin ⟨hQ.1, (hle_iff hQ.1).mpr hQ.2⟩ hQP⟩
  · rintro ⟨⟨hP, hle⟩, hmin⟩
    exact ⟨⟨hP, (hle_iff hP).mpr hle⟩, fun Q hQ hQP ↦ hmin ⟨hQ.1, (hle_iff hQ.1).mp hQ.2⟩ hQP⟩

private lemma minimalPrimes_eq_of_le_of_le_minimalPrimes {R : Type*} [CommSemiring R]
    {J I : Ideal R} (hJI : J ≤ I) (hI_min : ∀ Q ∈ J.minimalPrimes, I ≤ Q) :
    I.minimalPrimes = J.minimalPrimes := by
  ext P
  constructor
  · intro hP
    have : P.IsPrime := hP.1.1
    obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le (hJI.trans hP.1.2)
    have hPQ : P ≤ Q := hP.2 ⟨hQmin.1.1, hI_min Q hQmin⟩ hQP
    exact (le_antisymm hPQ hQP).symm ▸ hQmin
  · intro hP
    exact ⟨⟨hP.1.1, hI_min P hP⟩, fun Q hQ hQP ↦ hP.2 ⟨hQ.1, hJI.trans hQ.2⟩ hQP⟩

end Helpers

/-! ### 3. Monomial Ideal Properties and Non-Principality -/

section MonomialProperties

/-- `secondQuestionJ K b` is a monomial ideal. -/
theorem isMonomialIdeal_secondQuestionJ {K : Type*} [CommSemiring K] (b : ℕ) :
    IsMonomialIdeal (secondQuestionJ K b) := by
  rw [secondQuestionJ_def]
  have hset :
      ({trivarMon K (b + 3) 0 0, trivarMon K (b + 2) 1 1,
          trivarMon K 1 (b + 2) b, trivarMon K 0 (b + 3) (b + 1)} :
        Set (MvPolynomial (Fin 3) K)) =
        (fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
          {trivarExp (b + 3) 0 0, trivarExp (b + 2) 1 1,
            trivarExp 1 (b + 2) b, trivarExp 0 (b + 3) (b + 1)} := by
    ext f; simp [trivarMon_def]
  rw [hset]
  exact isMonomialIdeal_span_monomial_image _

/-- `secondQuestionL K a b` is a monomial ideal. -/
theorem isMonomialIdeal_secondQuestionL {K : Type*} [CommSemiring K] (a b : ℕ) :
    IsMonomialIdeal (secondQuestionL K a b) := by
  rw [secondQuestionL_def]
  refine IsMonomialIdeal.mul ?_ ((isMonomialIdeal_coordVarIdeal K _).pow _)
  have hset : ({trivarMon K 0 0 ((a + 1) * (b + 1))} : Set (MvPolynomial (Fin 3) K)) =
      (fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) '' {trivarExp 0 0 ((a + 1) * (b + 1))} := by
    ext f; simp [trivarMon_def]
  rw [hset]
  exact isMonomialIdeal_span_monomial_image _

/-- `secondQuestionI K a b` is a monomial ideal. -/
theorem isMonomialIdeal_secondQuestionI {K : Type*} [CommSemiring K] (a b : ℕ) :
    IsMonomialIdeal (secondQuestionI K a b) := by
  rw [secondQuestionI_def]
  exact (isMonomialIdeal_secondQuestionJ b).sup (isMonomialIdeal_secondQuestionL a b)

private lemma secondQuestionJ_le_coordVarIdeal_iff {K : Type*} [Field K] {b : ℕ}
    {S : Set (Fin 3)} :
    secondQuestionJ K b ≤ coordVarIdeal K S ↔
      ({0, 1} : Set (Fin 3)) ⊆ S ∨ ({0, 2} : Set (Fin 3)) ⊆ S := by
  rw [secondQuestionJ_def, Ideal.span_le]
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    trivarMon_mem_coordVarIdeal_iff]
  constructor
  · rintro ⟨h1, _, _, h4⟩
    have h0S : (0 : Fin 3) ∈ S := by
      rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd rfl h
      · exact absurd rfl h
    rcases h4 with ⟨_, h⟩ | ⟨h1S, _⟩ | ⟨h2S, _⟩
    · exact absurd rfl h
    · exact Or.inl ⟨h0S, h1S⟩
    · exact Or.inr ⟨h0S, h2S⟩
  · rintro (⟨h0S, h1S⟩ | ⟨h0S, h2S⟩)
    · exact ⟨Or.inl ⟨h0S, by omega⟩, Or.inl ⟨h0S, by omega⟩, Or.inl ⟨h0S, by omega⟩,
        Or.inr (Or.inl ⟨h1S, by omega⟩)⟩
    · exact ⟨Or.inl ⟨h0S, by omega⟩, Or.inl ⟨h0S, by omega⟩, Or.inl ⟨h0S, by omega⟩,
        Or.inr (Or.inr ⟨h2S, by omega⟩)⟩

private lemma secondQuestionL_le_coordVarIdeal_xy {K : Type*} [CommSemiring K] (a b : ℕ) :
    secondQuestionL K a b ≤ coordVarIdeal K ({0, 1} : Set (Fin 3)) := by
  rw [secondQuestionL_def]
  exact Ideal.mul_le_right.trans (Ideal.pow_le_self (by omega))

private lemma secondQuestionL_le_coordVarIdeal_xz {K : Type*} [Field K] (a b : ℕ) :
    secondQuestionL K a b ≤ coordVarIdeal K ({0, 2} : Set (Fin 3)) := by
  rw [secondQuestionL_def]
  refine Ideal.mul_le_left.trans (Ideal.span_le.mpr ?_)
  rw [Set.singleton_subset_iff, SetLike.mem_coe, trivarMon_mem_coordVarIdeal_iff]
  exact Or.inr (Or.inr ⟨Set.mem_insert_of_mem _ rfl, by positivity⟩)

/-- `secondQuestionI K a b` is never a principal ideal over a field `K`. -/
theorem not_isPrincipal_secondQuestionI {K : Type*} [Field K] (a b : ℕ) :
    ¬ (secondQuestionI K a b).IsPrincipal := by
  intro hpr
  have hI_le_xy : secondQuestionI K a b ≤ coordVarIdeal K ({0, 1} : Set (Fin 3)) := by
    rw [secondQuestionI_def]
    exact sup_le (secondQuestionJ_le_coordVarIdeal_iff.mpr (Or.inl Set.Subset.rfl))
      (secondQuestionL_le_coordVarIdeal_xy a b)
  have hJ_le_I : secondQuestionJ K b ≤ secondQuestionI K a b := by
    rw [secondQuestionI_def]; exact le_sup_left
  have hx_mem : trivarMon K (b + 3) 0 0 ∈ secondQuestionI K a b :=
    hJ_le_I (by rw [secondQuestionJ_def]; exact Ideal.subset_span (Set.mem_insert _ _))
  have hyz_mem : trivarMon K 0 (b + 3) (b + 1) ∈ secondQuestionI K a b :=
    hJ_le_I (by
      rw [secondQuestionJ_def]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  have hne_bot : secondQuestionI K a b ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot, trivarMon_def] at hx_mem
    exact one_ne_zero (monomial_eq_zero.mp hx_mem)
  obtain ⟨δ, hδ⟩ :=
    (isMonomialIdeal_secondQuestionI (K := K) a b).eq_span_singleton_monomial_of_isPrincipal
      hpr hne_bot
  have hle_of : ∀ α : Fin 3 →₀ ℕ, monomial α (1 : K) ∈ secondQuestionI K a b → δ ≤ α := by
    intro α hα
    rw [hδ, ← Set.image_singleton (f := fun γ : Fin 3 →₀ ℕ ↦ monomial γ (1 : K)),
      mem_ideal_span_monomial_image, support_monomial_one] at hα
    obtain ⟨γ, hγ, hγ_le⟩ := hα α (Finset.mem_singleton_self α)
    exact Set.mem_singleton_iff.mp hγ ▸ hγ_le
  have hδ1 : δ ≤ trivarExp (b + 3) 0 0 := hle_of _ (by simpa [trivarMon_def] using hx_mem)
  have hδ2 : δ ≤ trivarExp 0 (b + 3) (b + 1) := hle_of _ (by simpa [trivarMon_def] using hyz_mem)
  have hδ0 : δ = 0 := by
    ext i; fin_cases i
    · exact Nat.eq_zero_of_le_zero (by simpa using hδ2 0)
    · exact Nat.eq_zero_of_le_zero (by simpa using hδ1 1)
    · exact Nat.eq_zero_of_le_zero (by simpa using hδ1 2)
  have hone : (1 : MvPolynomial (Fin 3) K) ∈ secondQuestionI K a b := by
    rw [hδ, hδ0]; exact Ideal.subset_span (Set.mem_singleton _)
  exact (isPrime_coordVarIdeal K ({0, 1} : Set (Fin 3))).ne_top
    ((Ideal.eq_top_iff_one _).mpr (hI_le_xy hone))

end MonomialProperties

/-! ### 4. Power Stabilization `I ^ t = J ^ t` -/

section PowerStabilization

private lemma secondQuestionU_le_succ {K : Type*} [CommSemiring K] {a b t s : ℕ}
    (hab : a ≤ b) (ht : a + 1 ≤ t) (hs : s < t) :
    secondQuestionJ K b ^ s * secondQuestionL K a b ^ (t - s) ≤
      secondQuestionJ K b ^ (s + 1) * secondQuestionL K a b ^ (t - (s + 1)) := by
  let M : ℕ := (a + 1) * (b + 1)
  let P : ℕ := 2 * b - a + 3
  let A : ℕ := P * (t - s)
  let A' : ℕ := P * (t - (s + 1))
  have hP : b + 3 ≤ P := by omega
  have hPa : P + a = 2 * b + 3 := by omega
  have hts : t - s = (t - (s + 1)) + 1 := by omega
  have hAA' : A = A' + P := by dsimp [A, A']; rw [hts, mul_add, mul_one]
  have hM : b + 1 ≤ M := Nat.le_mul_of_pos_left (b + 1) (by omega)
  have hAs : 2 * b + 3 ≤ A + s := by
    have h1 : P * (t - s) = P + P * (t - s - 1) := by
      conv_lhs => rw [show t - s = 1 + (t - s - 1) by omega, mul_add, mul_one]
    have h2 : t - s - 1 ≤ P * (t - s - 1) := Nat.le_mul_of_pos_left _ (by omega)
    dsimp [A]; omega
  have hU_mem : ∀ (c' d' j' : ℕ), c' ≤ s + 1 → d' ≤ s + 1 → j' ≤ A' →
      trivarMon K (c' * (b + 2) + d' + (A' - j'))
        ((s + 1 - c') * (b + 2) + (s + 1 - d') + j')
        ((t - (s + 1)) * M + (s + 1 - c') * b + (s + 1 - d')) ∈
        secondQuestionJ K b ^ (s + 1) * secondQuestionL K a b ^ (t - (s + 1)) := by
    intro c' d' j' hc' hd' hj'
    rw [← factorA_mul_factorB K b, mul_pow, secondQuestionL_def, mul_pow,
      Ideal.span_singleton_pow, trivarMon_pow, ← pow_mul, coordVarIdeal_zero_one_eq_span,
      ideal_span_pair_pow, ideal_span_pair_pow, ideal_span_pair_pow]
    have hA_mem : trivarMon K d' (s + 1 - d') (s + 1 - d') ∈
        Ideal.span (Set.range fun i : Fin (s + 2) ↦
          trivarMon K 1 0 0 ^ (s + 1 - i.1) * trivarMon K 0 1 1 ^ i.1) := by
      refine Ideal.subset_span ⟨⟨s + 1 - d', by omega⟩, ?_⟩
      dsimp only
      rw [trivarMon_pow, trivarMon_pow, trivarMon_mul]
      congr 1 <;> omega
    have hB_mem : trivarMon K (c' * (b + 2)) ((s + 1 - c') * (b + 2)) ((s + 1 - c') * b) ∈
        Ideal.span (Set.range fun i : Fin (s + 2) ↦
          trivarMon K (b + 2) 0 0 ^ (s + 1 - i.1) * trivarMon K 0 (b + 2) b ^ i.1) := by
      refine Ideal.subset_span ⟨⟨s + 1 - c', by omega⟩, ?_⟩
      dsimp only
      rw [trivarMon_pow, trivarMon_pow, trivarMon_mul]
      congr 1
      · rw [show s + 1 - (s + 1 - c') = c' by omega, mul_zero, add_zero]
      · simp
      · simp
    have hz_mem : trivarMon K 0 0 ((t - (s + 1)) * M) ∈
        Ideal.span ({trivarMon K 0 0 ((t - (s + 1)) * M)} : Set (MvPolynomial (Fin 3) K)) :=
      Ideal.subset_span (Set.mem_singleton _)
    have hxy_mem : trivarMon K (A' - j') j' 0 ∈
        Ideal.span (Set.range fun i : Fin (P * (t - (s + 1)) + 1) ↦
          trivarMon K 1 0 0 ^ (P * (t - (s + 1)) - i.1) * trivarMon K 0 1 0 ^ i.1) := by
      refine Ideal.subset_span ⟨⟨j', by dsimp [A'] at hj'; omega⟩, ?_⟩
      dsimp only
      rw [trivarMon_pow, trivarMon_pow, trivarMon_mul]
      congr 1 <;> simp [A']
    have hprod := Ideal.mul_mem_mul (Ideal.mul_mem_mul hA_mem hB_mem)
      (Ideal.mul_mem_mul hz_mem hxy_mem)
    have heq :
        trivarMon K d' (s + 1 - d') (s + 1 - d') *
            trivarMon K (c' * (b + 2)) ((s + 1 - c') * (b + 2)) ((s + 1 - c') * b) *
            (trivarMon K 0 0 ((t - (s + 1)) * M) * trivarMon K (A' - j') j' 0) =
          trivarMon K (c' * (b + 2) + d' + (A' - j'))
            ((s + 1 - c') * (b + 2) + (s + 1 - d') + j')
            ((t - (s + 1)) * M + (s + 1 - c') * b + (s + 1 - d')) := by
      simp only [trivarMon_mul]
      congr 1 <;> ring
    simpa only [mul_zero, heq] using hprod
  conv_lhs =>
    rw [← factorA_mul_factorB K b, mul_pow, secondQuestionL_def, mul_pow,
      Ideal.span_singleton_pow, trivarMon_pow, ← pow_mul, coordVarIdeal_zero_one_eq_span,
      ideal_span_pair_pow, ideal_span_pair_pow, ideal_span_pair_pow,
      Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_mul_span]
  rw [Ideal.span_le]
  rintro _ ⟨_, ⟨_, ⟨dIdx, rfl⟩, _, ⟨cIdx, rfl⟩, rfl⟩,
    _, ⟨_, rfl, _, ⟨jIdx, rfl⟩, rfl⟩, rfl⟩
  dsimp only [SetLike.mem_coe]
  let c : ℕ := s - cIdx.1
  let d : ℕ := s - dIdx.1
  let j : ℕ := jIdx.1
  have hc : c ≤ s := Nat.sub_le s cIdx.1
  have hd : d ≤ s := Nat.sub_le s dIdx.1
  have hj : j ≤ A := by dsimp [j, A, P]; omega
  have hsc : s - c = cIdx.1 := by dsimp [c]; omega
  have hsd : s - d = dIdx.1 := by dsimp [d]; omega
  have hu_eq :
      trivarMon K 1 0 0 ^ (s - dIdx.1) * trivarMon K 0 1 1 ^ dIdx.1 *
          (trivarMon K (b + 2) 0 0 ^ (s - cIdx.1) * trivarMon K 0 (b + 2) b ^ cIdx.1) *
          (trivarMon K ((t - s) * 0) ((t - s) * 0) ((t - s) * M) *
            (trivarMon K 1 0 0 ^ (P * (t - s) - jIdx.1) * trivarMon K 0 1 0 ^ jIdx.1)) =
        trivarMon K (c * (b + 2) + d + (A - j))
          ((s - c) * (b + 2) + (s - d) + j)
          ((t - s) * M + (s - c) * b + (s - d)) := by
    simp only [trivarMon_pow, trivarMon_mul]
    congr 1
    · dsimp [c, d, j, A]; ring
    · rw [hsc, hsd]; dsimp [j]; ring
    · rw [hsc, hsd]; ring
  rw [hu_eq]
  have hfinish : ∀ (c' d' hx hy : ℕ), c' ≤ s + 1 → d' ≤ s + 1 → A' ≤ hx + hy →
      c' * (b + 2) + d' + hx ≤ c * (b + 2) + d + (A - j) →
      (s + 1 - c') * (b + 2) + (s + 1 - d') + hy ≤ (s - c) * (b + 2) + (s - d) + j →
      (t - (s + 1)) * M + (s + 1 - c') * b + (s + 1 - d') ≤
        (t - s) * M + (s - c) * b + (s - d) →
      trivarMon K (c * (b + 2) + d + (A - j))
        ((s - c) * (b + 2) + (s - d) + j)
        ((t - s) * M + (s - c) * b + (s - d)) ∈
        secondQuestionJ K b ^ (s + 1) * secondQuestionL K a b ^ (t - (s + 1)) := by
    intro c' d' hx hy hc' hd' hdeg hxle hyle hzle
    let j' : ℕ := min hy A'
    have hj'A : j' ≤ A' := min_le_right hy A'
    have hj'y : j' ≤ hy := min_le_left hy A'
    have hAx : A' - j' ≤ hx := by
      dsimp [j']
      rcases le_total hy A' with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    exact trivarMon_mem_of_le (by omega) (by omega) hzle (hU_mem c' d' j' hc' hd' hj'A)
  by_cases hcase : b + 2 ≤ j + (s - d)
  · let e : ℕ := min (j + (s - d) - (b + 2)) (s + 1 - d)
    have he1 : e ≤ j + (s - d) - (b + 2) := min_le_left _ _
    have he2 : e ≤ s + 1 - d := min_le_right _ _
    let d' : ℕ := s + 1 - e
    have hd'_le : d' ≤ (A - j) + d := by
      dsimp [d', e]
      rcases le_total (j + (s - d) - (b + 2)) (s + 1 - d) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    refine hfinish c d' ((A - j) + d - d') (j + (s - d) - (b + 2) - e)
      (by omega) (Nat.sub_le _ _) (by dsimp [d']; omega) (by omega) ?_ ?_
    · rw [show s + 1 - c = (s - c) + 1 by omega, show s + 1 - d' = e by dsimp [d']; omega,
        add_mul, one_mul]
      omega
    · rw [show s + 1 - c = (s - c) + 1 by omega, show s + 1 - d' = e by dsimp [d']; omega,
        hts, add_mul, one_mul, add_mul, one_mul]
      omega
  · have hcase2 : b + 2 ≤ (A - j) + d := by omega
    let e : ℕ := min (s + 1) (j + (s - d))
    have he1 : e ≤ s + 1 := min_le_left _ _
    have he2 : e ≤ j + (s - d) := min_le_right _ _
    let d' : ℕ := s + 1 - e
    have hd'_le : d' ≤ (A - j) + d - (b + 2) := by
      dsimp [d', e]
      rcases le_total (s + 1) (j + (s - d)) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    refine hfinish (c + 1) d' ((A - j) + d - (b + 2) - d') (j + (s - d) - e)
      (by omega) (Nat.sub_le _ _) (by dsimp [d']; omega) (by rw [add_mul, one_mul]; omega) ?_ ?_
    · rw [show s + 1 - (c + 1) = s - c by omega, show s + 1 - d' = e by dsimp [d']; omega]
      omega
    · rw [show s + 1 - (c + 1) = s - c by omega, show s + 1 - d' = e by dsimp [d']; omega,
        hts, add_mul, one_mul]
      omega

/-- **Power stabilization**: for `a ≤ b` and `t ≥ a + 1`,
`secondQuestionI K a b ^ t = secondQuestionJ K b ^ t`. -/
theorem secondQuestionI_pow_eq_J_pow {K : Type*} [CommSemiring K] {a b t : ℕ}
    (hab : a ≤ b) (ht : a + 1 ≤ t) :
    secondQuestionI K a b ^ t = secondQuestionJ K b ^ t := by
  rw [secondQuestionI_def]
  refine le_antisymm ?_ (ideal_pow_mono le_sup_left t)
  rw [sup_pow_eq_iSup]
  refine iSup_le fun s ↦ ?_
  have hstep : ∀ k : ℕ, s.1 + k ≤ t →
      secondQuestionJ K b ^ s.1 * secondQuestionL K a b ^ (t - s.1) ≤
        secondQuestionJ K b ^ (s.1 + k) * secondQuestionL K a b ^ (t - (s.1 + k)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      simpa only [add_assoc] using secondQuestionU_le_succ (K := K) hab ht (by omega : s.1 + k < t)
  have hadd : s.1 + (t - s.1) = t := by omega
  simpa only [hadd, Nat.sub_self, pow_zero, mul_one] using hstep (t - s.1) (by omega)

end PowerStabilization

/-! ### 5. Minimal and Associated Primes of Powers of `J` -/

section PrimesJ

private lemma trivar_associatedPrimes_subset_and_superset {K : Type*} [Field K]
    {I : Ideal (MvPolynomial (Fin 3) K)} (hI : IsMonomialIdeal I)
    (hmin : I.minimalPrimes =
      {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))}) :
    {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))} ⊆
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I) ∧
      associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I) ⊆
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3)),
          idealOfVars (Fin 3) K} := by
  have hxy_min : coordVarIdeal K ({0, 1} : Set (Fin 3)) ∈ I.minimalPrimes := by
    rw [hmin]; exact Set.mem_insert _ _
  have hne_top : I ≠ ⊤ := fun htop ↦
    (isPrime_coordVarIdeal K ({0, 1} : Set (Fin 3))).ne_top (top_le_iff.mp (htop ▸ hxy_min.1.2))
  refine ⟨?_, ?_⟩
  · rw [← hmin]
    intro P hP
    have hP_ann : P ∈ (Module.annihilator (MvPolynomial (Fin 3) K)
        (MvPolynomial (Fin 3) K ⧸ I)).minimalPrimes := by
      simpa only [Ideal.annihilator_quotient] using hP
    exact Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes _ _ hP_ann
  · intro P hP
    obtain ⟨S, rfl⟩ := hI.associatedPrimes_quotient_subset_range_coordVarIdeal hne_top hP
    dsimp only at hP ⊢
    obtain ⟨α, _, hcol⟩ := hI.exists_monomial_colon_eq_coordVarIdeal hP
    have hIP : I ≤ coordVarIdeal K (S : Set (Fin 3)) := by
      rw [← hcol]
      exact fun r hr ↦ Submodule.mem_colon_singleton.mpr (by simpa using Ideal.mul_mem_right _ _ hr)
    have : (coordVarIdeal K (S : Set (Fin 3))).IsPrime := isPrime_coordVarIdeal K _
    obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le hIP
    rw [hmin] at hQmin
    have hsub_of : ∀ {T : Set (Fin 3)}, coordVarIdeal K T ≤ coordVarIdeal K (S : Set (Fin 3)) →
        T ⊆ (S : Set (Fin 3)) := fun hTS i hiT ↦
      X_mem_coordVarIdeal_iff.mp (hTS (X_mem_coordVarIdeal_iff.mpr hiT))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hQmin with rfl | rfl
    · have h01 := hsub_of hQP
      by_cases h2 : (2 : Fin 3) ∈ (S : Set (Fin 3))
      · right; right
        have huniv : (S : Set (Fin 3)) = Set.univ := by
          ext i; fin_cases i
          · exact ⟨fun _ ↦ trivial, fun _ ↦ h01 (Set.mem_insert _ _)⟩
          · exact ⟨fun _ ↦ trivial, fun _ ↦ h01 (Set.mem_insert_of_mem _ rfl)⟩
          · exact ⟨fun _ ↦ trivial, fun _ ↦ h2⟩
        rw [huniv, coordVarIdeal_univ]
      · left; congr 1; ext i; fin_cases i
        · exact ⟨fun _ ↦ Set.mem_insert _ _, fun _ ↦ h01 (Set.mem_insert _ _)⟩
        · exact ⟨fun _ ↦ Set.mem_insert_of_mem _ rfl,
            fun _ ↦ h01 (Set.mem_insert_of_mem _ rfl)⟩
        · exact ⟨fun h ↦ absurd h h2, by simp⟩
    · have h02 := hsub_of hQP
      by_cases h1 : (1 : Fin 3) ∈ (S : Set (Fin 3))
      · right; right
        have huniv : (S : Set (Fin 3)) = Set.univ := by
          ext i; fin_cases i
          · exact ⟨fun _ ↦ trivial, fun _ ↦ h02 (Set.mem_insert _ _)⟩
          · exact ⟨fun _ ↦ trivial, fun _ ↦ h1⟩
          · exact ⟨fun _ ↦ trivial, fun _ ↦ h02 (Set.mem_insert_of_mem _ rfl)⟩
        rw [huniv, coordVarIdeal_univ]
      · right; left; congr 1; ext i; fin_cases i
        · exact ⟨fun _ ↦ Set.mem_insert _ _, fun _ ↦ h02 (Set.mem_insert _ _)⟩
        · exact ⟨fun h ↦ absurd h h1, by simp⟩
        · exact ⟨fun _ ↦ Set.mem_insert_of_mem _ rfl,
            fun _ ↦ h02 (Set.mem_insert_of_mem _ rfl)⟩

private lemma trivar_associatedPrimes_eq_of_notMem {K : Type*} [Field K]
    {I : Ideal (MvPolynomial (Fin 3) K)} (hI : IsMonomialIdeal I)
    (hmin : I.minimalPrimes =
      {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))})
    (hnot : idealOfVars (Fin 3) K ∉
      associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I)) :
    associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I) =
      {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))} := by
  obtain ⟨hsup, hsub⟩ := trivar_associatedPrimes_subset_and_superset hI hmin
  refine Set.Subset.antisymm (fun P hP ↦ ?_) hsup
  rcases hsub hP with rfl | rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · exact absurd hP hnot

private lemma trivar_associatedPrimes_eq_of_mem {K : Type*} [Field K]
    {I : Ideal (MvPolynomial (Fin 3) K)} (hI : IsMonomialIdeal I)
    (hmin : I.minimalPrimes =
      {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))})
    (hmem : idealOfVars (Fin 3) K ∈
      associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I)) :
    associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I) =
      {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3)),
        idealOfVars (Fin 3) K} := by
  obtain ⟨hsup, hsub⟩ := trivar_associatedPrimes_subset_and_superset hI hmin
  refine Set.Subset.antisymm hsub ?_
  rintro P (rfl | rfl | rfl)
  · exact hsup (Set.mem_insert _ _)
  · exact hsup (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · exact hmem

private lemma idealOfVars_ne_coordVarIdeal_xy (K : Type*) [Field K] :
    idealOfVars (Fin 3) K ≠ coordVarIdeal K ({0, 1} : Set (Fin 3)) := by
  intro heq
  have hmem : (X (2 : Fin 3) : MvPolynomial (Fin 3) K) ∈ coordVarIdeal K ({0, 1} : Set (Fin 3)) :=
    heq ▸ Ideal.subset_span ⟨2, rfl⟩
  rw [X_mem_coordVarIdeal_iff] at hmem
  simp at hmem

private lemma idealOfVars_ne_coordVarIdeal_xz (K : Type*) [Field K] :
    idealOfVars (Fin 3) K ≠ coordVarIdeal K ({0, 2} : Set (Fin 3)) := by
  intro heq
  have hmem : (X (1 : Fin 3) : MvPolynomial (Fin 3) K) ∈ coordVarIdeal K ({0, 2} : Set (Fin 3)) :=
    heq ▸ Ideal.subset_span ⟨1, rfl⟩
  rw [X_mem_coordVarIdeal_iff] at hmem
  simp at hmem

/-- **Minimal primes of `J`**:
`Min(secondQuestionJ K b) = {(x, y), (x, z)}`. -/
theorem minimalPrimes_secondQuestionJ {K : Type*} [Field K] (b : ℕ) :
    (secondQuestionJ K b).minimalPrimes =
      {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))} := by
  have hJ_xy : secondQuestionJ K b ≤ coordVarIdeal K ({0, 1} : Set (Fin 3)) :=
    secondQuestionJ_le_coordVarIdeal_iff.mpr (Or.inl Set.Subset.rfl)
  have hJ_xz : secondQuestionJ K b ≤ coordVarIdeal K ({0, 2} : Set (Fin 3)) :=
    secondQuestionJ_le_coordVarIdeal_iff.mpr (Or.inr Set.Subset.rfl)
  have hne_top : secondQuestionJ K b ≠ ⊤ := fun htop ↦
    (isPrime_coordVarIdeal K ({0, 1} : Set (Fin 3))).ne_top (top_le_iff.mp (htop ▸ hJ_xy))
  have hsub : (secondQuestionJ K b).minimalPrimes ⊆
      {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))} := by
    intro P hP
    obtain ⟨S, rfl⟩ :=
      (isMonomialIdeal_secondQuestionJ (K := K) b).minimalPrimes_subset_range_coordVarIdeal
        hne_top hP
    rcases secondQuestionJ_le_coordVarIdeal_iff.mp hP.1.2 with h01 | h02
    · left
      exact le_antisymm
        (hP.2 ⟨isPrime_coordVarIdeal K _, hJ_xy⟩ (coordVarIdeal_mono K h01))
        (coordVarIdeal_mono K h01)
    · right
      exact le_antisymm
        (hP.2 ⟨isPrime_coordVarIdeal K _, hJ_xz⟩ (coordVarIdeal_mono K h02))
        (coordVarIdeal_mono K h02)
  refine Set.Subset.antisymm hsub ?_
  rintro P (rfl | rfl)
  · refine ⟨⟨isPrime_coordVarIdeal K _, hJ_xy⟩, fun Q hQ hQle ↦ ?_⟩
    have : Q.IsPrime := hQ.1
    obtain ⟨R, hRmin, hRQ⟩ := Ideal.exists_minimalPrimes_le hQ.2
    rcases hsub hRmin with rfl | rfl
    · exact hRQ
    · exfalso
      have hX2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) K) ∈
          coordVarIdeal K ({0, 1} : Set (Fin 3)) :=
        hQle (hRQ (X_mem_coordVarIdeal_iff.mpr (Set.mem_insert_of_mem _ rfl)))
      rw [X_mem_coordVarIdeal_iff] at hX2
      simp at hX2
  · refine ⟨⟨isPrime_coordVarIdeal K _, hJ_xz⟩, fun Q hQ hQle ↦ ?_⟩
    have : Q.IsPrime := hQ.1
    obtain ⟨R, hRmin, hRQ⟩ := Ideal.exists_minimalPrimes_le hQ.2
    rcases hsub hRmin with rfl | rfl
    · exfalso
      have hX1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) K) ∈
          coordVarIdeal K ({0, 2} : Set (Fin 3)) :=
        hQle (hRQ (X_mem_coordVarIdeal_iff.mpr (Set.mem_insert_of_mem _ rfl)))
      rw [X_mem_coordVarIdeal_iff] at hX1
      simp at hX1
    · exact hRQ

private lemma idealOfVars_notMem_associatedPrimes_secondQuestionJ_pow {K : Type*} [Field K]
    {b t : ℕ} (ht : 1 ≤ t) (htb : t ≤ b) :
    idealOfVars (Fin 3) K ∉
      associatedPrimes (MvPolynomial (Fin 3) K)
        (MvPolynomial (Fin 3) K ⧸ secondQuestionJ K b ^ t) := by
  let D : ℕ := t * (b + 3)
  let s : ℕ := t * t + 2 * t
  have hs1 : s + 1 = (t + 1) * (t + 1) := by dsimp [s]; ring
  let k : Fin (s + 1) → ℕ := fun r ↦ (r.1 / (t + 1)) * (b + 2) + r.1 % (t + 1)
  let c : Fin (s + 1) → ℕ := fun r ↦ (r.1 / (t + 1)) * b + r.1 % (t + 1)
  have hD : 1 ≤ D := by dsimp [D]; nlinarith
  have hk0 : k 0 = 0 := by simp [k]
  have hc0 : c 0 = 0 := by simp [c]
  have hs_eq : s = t + (t + 1) * t := by dsimp [s]; ring
  have hdiv_s : s / (t + 1) = t := by
    rw [hs_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hmod_s : s % (t + 1) = t := by
    rw [hs_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hks : k ⟨s, Nat.lt_succ_self s⟩ = D := by
    dsimp [k, D]; rw [hdiv_s, hmod_s]; ring
  have hk_mono : StrictMono k := by
    intro r₁ r₂ hlt
    have hq1 : r₁.1 = (r₁.1 / (t + 1)) * (t + 1) + r₁.1 % (t + 1) := by
      have := Nat.div_add_mod r₁.1 (t + 1); linarith
    have hq2 : r₂.1 = (r₂.1 / (t + 1)) * (t + 1) + r₂.1 % (t + 1) := by
      have := Nat.div_add_mod r₂.1 (t + 1); linarith
    have hm1 : r₁.1 % (t + 1) ≤ t := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    dsimp [k]
    rcases eq_or_lt_of_le (Nat.div_le_div_right (c := t + 1) (le_of_lt hlt)) with heq | hdiv_lt
    · rw [heq] at hq1 ⊢; have : r₁.1 < r₂.1 := hlt; omega
    · have hsucc : r₁.1 / (t + 1) + 1 ≤ r₂.1 / (t + 1) := hdiv_lt
      have hmul : (r₁.1 / (t + 1) + 1) * (b + 2) ≤ (r₂.1 / (t + 1)) * (b + 2) :=
        Nat.mul_le_mul_right _ hsucc
      rw [add_mul, one_mul] at hmul; omega
  have hc_mono : Monotone c := by
    intro r₁ r₂ hle
    have hq1 : r₁.1 = (r₁.1 / (t + 1)) * (t + 1) + r₁.1 % (t + 1) := by
      have := Nat.div_add_mod r₁.1 (t + 1); linarith
    have hq2 : r₂.1 = (r₂.1 / (t + 1)) * (t + 1) + r₂.1 % (t + 1) := by
      have := Nat.div_add_mod r₂.1 (t + 1); linarith
    have hm1 : r₁.1 % (t + 1) ≤ t := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    dsimp [c]
    rcases eq_or_lt_of_le (Nat.div_le_div_right (c := t + 1) hle) with heq | hdiv_lt
    · rw [heq] at hq1 ⊢; have : r₁.1 ≤ r₂.1 := hle; omega
    · have hsucc : r₁.1 / (t + 1) + 1 ≤ r₂.1 / (t + 1) := hdiv_lt
      have hmul : (r₁.1 / (t + 1) + 1) * b ≤ (r₂.1 / (t + 1)) * b := Nat.mul_le_mul_right _ hsucc
      rw [add_mul, one_mul] at hmul; omega
  have heq_ideal : secondQuestionJ K b ^ t = descentIdeal K D k c := by
    rw [secondQuestionJ_pow_eq_span, descentIdeal_def]
    congr 1; ext f
    simp only [Set.mem_image, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨_, ⟨ℓ, j, rfl⟩, rfl⟩
      have hr_lt : ℓ.1 * (t + 1) + j.1 < s + 1 := by rw [hs1]; nlinarith [ℓ.2, j.2]
      refine ⟨⟨ℓ.1 * (t + 1) + j.1, hr_lt⟩, ?_⟩
      have hdiv : (ℓ.1 * (t + 1) + j.1) / (t + 1) = ℓ.1 := by
        rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt j.2, zero_add]
      have hmod : (ℓ.1 * (t + 1) + j.1) % (t + 1) = j.1 := by
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
      simp [trivarMon_def, k, c, D, hdiv, hmod]
    · rintro ⟨r, rfl⟩
      have hdiv_lt : r.1 / (t + 1) < t + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← hs1]; exact r.2
      exact ⟨_, ⟨⟨r.1 / (t + 1), hdiv_lt⟩, ⟨r.1 % (t + 1), Nat.mod_lt _ (by omega)⟩, rfl⟩,
        by simp [trivarMon_def, k, c, D]⟩
  rw [heq_ideal]
  exact (descentCriterion hD hk0 hk_mono hks hc0).mpr hc_mono

private lemma idealOfVars_mem_associatedPrimes_secondQuestionJ_pow {K : Type*} [Field K]
    {b t : ℕ} (hbt : b + 1 ≤ t) :
    idealOfVars (Fin 3) K ∈
      associatedPrimes (MvPolynomial (Fin 3) K)
        (MvPolynomial (Fin 3) K ⧸ secondQuestionJ K b ^ t) := by
  rw [((isMonomialIdeal_secondQuestionJ (K := K) b).pow t).idealOfVars_mem_associatedPrimes_iff]
  let D : ℕ := t * (b + 3)
  have hD_ge : b + 1 ≤ D := by dsimp [D]; nlinarith
  refine ⟨trivarExp (D - (b + 1)) (b + 1) b, ?_, ?_⟩
  · intro hmem
    have hmem' : trivarMon K (D - (b + 1)) (b + 1) b ∈ secondQuestionJ K b ^ t := by
      simpa [trivarMon_def] using hmem
    obtain ⟨ℓ, j, h0, h1, h2⟩ := trivarMon_mem_secondQuestionJ_pow_iff.mp hmem'
    have hℓ0 : ℓ.1 = 0 := by
      by_contra hne
      have : 1 ≤ ℓ.1 := by omega
      nlinarith
    rw [hℓ0, zero_mul, zero_add] at h0 h1 h2
    dsimp [D] at h0 hD_ge; omega
  · intro i
    fin_cases i
    · dsimp only
      have hexp : trivarExp (D - (b + 1)) (b + 1) b + Finsupp.single 0 1 =
          trivarExp (D - b) (b + 1) b := by
        ext r; fin_cases r <;> simp; omega
      rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hexp, ← trivarMon_def,
        trivarMon_mem_secondQuestionJ_pow_iff]
      exact ⟨⟨0, by omega⟩, ⟨b, by omega⟩, by simp [D], by simp, by simp⟩
    · dsimp only
      have hexp : trivarExp (D - (b + 1)) (b + 1) b + Finsupp.single 1 1 =
          trivarExp (D - (b + 1)) (b + 2) b := by
        ext r; fin_cases r <;> simp
      rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hexp, ← trivarMon_def,
        trivarMon_mem_secondQuestionJ_pow_iff]
      exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, by simp [D]; omega, by simp, by simp⟩
    · dsimp only
      have hexp : trivarExp (D - (b + 1)) (b + 1) b + Finsupp.single 2 1 =
          trivarExp (D - (b + 1)) (b + 1) (b + 1) := by
        ext r; fin_cases r <;> simp
      rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hexp, ← trivarMon_def,
        trivarMon_mem_secondQuestionJ_pow_iff]
      exact ⟨⟨0, by omega⟩, ⟨b + 1, by omega⟩, by simp [D], by simp, by simp⟩

/-- **Associated primes of powers of `J`**: for every `t ≥ 1`,
`Ass(R ⧸ J ^ t)` equals `{(x, y), (x, z)}` when `t ≤ b` and `{(x, y), (x, z), 𝔪}` when
`t ≥ b + 1`. -/
theorem associatedPrimes_secondQuestionJ_pow {K : Type*} [Field K] {b t : ℕ} (ht : 1 ≤ t) :
    associatedPrimes (MvPolynomial (Fin 3) K)
        (MvPolynomial (Fin 3) K ⧸ secondQuestionJ K b ^ t) =
      if t ≤ b then
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))}
      else
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3)),
          idealOfVars (Fin 3) K} := by
  have hmin : (secondQuestionJ K b ^ t).minimalPrimes =
      {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))} := by
    rw [minimalPrimes_pow_eq _ ht, minimalPrimes_secondQuestionJ]
  split_ifs with htb
  · exact trivar_associatedPrimes_eq_of_notMem ((isMonomialIdeal_secondQuestionJ b).pow t) hmin
      (idealOfVars_notMem_associatedPrimes_secondQuestionJ_pow ht htb)
  · exact trivar_associatedPrimes_eq_of_mem ((isMonomialIdeal_secondQuestionJ b).pow t) hmin
      (idealOfVars_mem_associatedPrimes_secondQuestionJ_pow (by omega))

end PrimesJ

/-! ### 6. Main Theorem and Depth Corollary -/

section MainResults

/-- **Minimal primes of `I`**:
`Min(secondQuestionI K a b) = {(x, y), (x, z)}`. -/
theorem minimalPrimes_secondQuestionI {K : Type*} [Field K] (a b : ℕ) :
    (secondQuestionI K a b).minimalPrimes =
      {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))} := by
  rw [← minimalPrimes_secondQuestionJ (K := K) b]
  refine minimalPrimes_eq_of_le_of_le_minimalPrimes (by rw [secondQuestionI_def]; exact le_sup_left)
    fun Q hQ ↦ ?_
  rw [minimalPrimes_secondQuestionJ] at hQ
  rcases hQ with rfl | rfl
  · rw [secondQuestionI_def]
    exact sup_le (secondQuestionJ_le_coordVarIdeal_iff.mpr (Or.inl Set.Subset.rfl))
      (secondQuestionL_le_coordVarIdeal_xy a b)
  · rw [secondQuestionI_def]
    exact sup_le (secondQuestionJ_le_coordVarIdeal_iff.mpr (Or.inr Set.Subset.rfl))
      (secondQuestionL_le_coordVarIdeal_xz a b)

private lemma idealOfVars_mem_associatedPrimes_secondQuestionI_pow_of_le {K : Type*} [Field K]
    {a b t : ℕ} (hab : a ≤ b) (ht : 1 ≤ t) (hta : t ≤ a) :
    idealOfVars (Fin 3) K ∈
      associatedPrimes (MvPolynomial (Fin 3) K)
        (MvPolynomial (Fin 3) K ⧸ secondQuestionI K a b ^ t) := by
  rw [((isMonomialIdeal_secondQuestionI (K := K) a b).pow t).idealOfVars_mem_associatedPrimes_iff]
  let D : ℕ := t * (b + 3)
  let M : ℕ := (a + 1) * (b + 1)
  have hD_ge : t + 1 ≤ D := by dsimp [D]; nlinarith
  have hM_ge : b + 2 ≤ M := by dsimp [M]; nlinarith
  refine ⟨trivarExp (D - t - 1) (b + 1) (M - 1), ?_, ?_⟩
  · intro hmem
    rw [secondQuestionI_def, sup_pow_eq_iSup,
      monomial_mem_iSup_fin_iff (fun s ↦
        ((isMonomialIdeal_secondQuestionJ b).pow s.1).mul
          ((isMonomialIdeal_secondQuestionL a b).pow (t - s.1)))] at hmem
    obtain ⟨s, hs⟩ := hmem
    by_cases hst : s.1 = t
    · rw [hst, Nat.sub_self, pow_zero, mul_one] at hs
      have hs' : trivarMon K (D - t - 1) (b + 1) (M - 1) ∈ secondQuestionJ K b ^ t := by
        simpa [trivarMon_def] using hs
      obtain ⟨ℓ, j, h0, h1, _⟩ := trivarMon_mem_secondQuestionJ_pow_iff.mp hs'
      have hℓ0 : ℓ.1 = 0 := by
        by_contra hne
        have : 1 ≤ ℓ.1 := by omega
        nlinarith
      rw [hℓ0, zero_mul, zero_add] at h0
      have hj_le : j.1 ≤ t := by omega
      dsimp [D] at h0 hD_ge; omega
    · have hU_le : secondQuestionJ K b ^ s.1 * secondQuestionL K a b ^ (t - s.1) ≤
          Ideal.span ({trivarMon K 0 0 M} : Set (MvPolynomial (Fin 3) K)) := by
        refine Ideal.mul_le_right.trans ((Ideal.pow_le_self (by omega)).trans ?_)
        rw [secondQuestionL_def]
        exact Ideal.mul_le_left
      have hspan := hU_le hs
      rw [trivarMon_def, ← Set.image_singleton (f := fun γ : Fin 3 →₀ ℕ ↦ monomial γ (1 : K)),
        mem_ideal_span_monomial_image, support_monomial_one] at hspan
      obtain ⟨γ, hγ, hγ_le⟩ := hspan _ (Finset.mem_singleton_self _)
      rw [Set.mem_singleton_iff.mp hγ] at hγ_le
      have h2 := (trivarExp_le_iff.mp hγ_le).2.2
      omega
  · intro i
    have hJ_le_I : secondQuestionJ K b ^ t ≤ secondQuestionI K a b ^ t := by
      rw [secondQuestionI_def]; exact ideal_pow_mono le_sup_left t
    fin_cases i
    · dsimp only
      have hexp : trivarExp (D - t - 1) (b + 1) (M - 1) + Finsupp.single 0 1 =
          trivarExp (D - t) (b + 1) (M - 1) := by
        ext r; fin_cases r <;> simp; omega
      rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hexp, ← trivarMon_def]
      refine hJ_le_I (trivarMon_mem_secondQuestionJ_pow_iff.mpr ?_)
      exact ⟨⟨0, by omega⟩, ⟨t, by omega⟩, by simp [D], by simp; omega, by simp; omega⟩
    · dsimp only
      have hexp : trivarExp (D - t - 1) (b + 1) (M - 1) + Finsupp.single 1 1 =
          trivarExp (D - t - 1) (b + 2) (M - 1) := by
        ext r; fin_cases r <;> simp
      rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hexp, ← trivarMon_def]
      refine hJ_le_I (trivarMon_mem_secondQuestionJ_pow_iff.mpr ?_)
      exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, by simp [D]; omega, by simp, by simp; omega⟩
    · dsimp only
      have hexp : trivarExp (D - t - 1) (b + 1) (M - 1) + Finsupp.single 2 1 =
          trivarExp (D - t - 1) (b + 1) M := by
        ext r; fin_cases r <;> simp; omega
      rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hexp, ← trivarMon_def]
      have hJL_le : secondQuestionJ K b ^ (t - 1) * secondQuestionL K a b ≤
          secondQuestionI K a b ^ t := by
        rw [secondQuestionI_def]
        conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
        exact Ideal.mul_mono (ideal_pow_mono le_sup_left _) le_sup_right
      have hJ_mem : trivarMon K ((t - 1) * (b + 3)) 0 0 ∈ secondQuestionJ K b ^ (t - 1) := by
        rw [trivarMon_mem_secondQuestionJ_pow_iff]
        exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, by simp, by simp, by simp⟩
      have hL_mem : trivarMon K (b + 2 - a) (b + 1) M ∈ secondQuestionL K a b := by
        rw [secondQuestionL_def, coordVarIdeal_zero_one_eq_span, ideal_span_pair_pow]
        have hz : trivarMon K 0 0 M ∈
            Ideal.span ({trivarMon K 0 0 M} : Set (MvPolynomial (Fin 3) K)) :=
          Ideal.subset_span (Set.mem_singleton _)
        have hxy : trivarMon K (b + 2 - a) (b + 1) 0 ∈
            Ideal.span (Set.range fun r : Fin (2 * b - a + 3 + 1) ↦
              trivarMon K 1 0 0 ^ (2 * b - a + 3 - r.1) * trivarMon K 0 1 0 ^ r.1) := by
          refine Ideal.subset_span ⟨⟨b + 1, by omega⟩, ?_⟩
          dsimp only
          rw [trivarMon_pow, trivarMon_pow, trivarMon_mul]
          congr 1 <;> omega
        have hmul := Ideal.mul_mem_mul hz hxy
        rwa [trivarMon_mul, zero_add, zero_add, add_zero] at hmul
      have hprod := hJL_le (Ideal.mul_mem_mul hJ_mem hL_mem)
      rw [trivarMon_mul, zero_add, zero_add] at hprod
      refine trivarMon_mem_of_le ?_ le_rfl le_rfl hprod
      have hx_eq : (t - 1) * (b + 3) + (b + 2 - a) + (a - t) + (t + 1) = D := by
        dsimp [D]
        zify [ht, hta, show a ≤ b + 2 by omega]
        ring
      omega

/-- **Associated primes of powers of `I`**: for `a ≤ b` and every `t ≥ 1`,
`Ass(R ⧸ I ^ t)` equals `{(x, y), (x, z)}` when `a + 1 ≤ t ≤ b` and `{(x, y), (x, z), 𝔪}`
otherwise. -/
theorem associatedPrimes_secondQuestionI_pow {K : Type*} [Field K] {a b t : ℕ}
    (hab : a ≤ b) (ht : 1 ≤ t) :
    associatedPrimes (MvPolynomial (Fin 3) K)
        (MvPolynomial (Fin 3) K ⧸ secondQuestionI K a b ^ t) =
      if a + 1 ≤ t ∧ t ≤ b then
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))}
      else
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3)),
          idealOfVars (Fin 3) K} := by
  by_cases hta : a + 1 ≤ t
  · rw [secondQuestionI_pow_eq_J_pow hab hta, associatedPrimes_secondQuestionJ_pow ht]
    simp only [hta, true_and]
  · have hmin : (secondQuestionI K a b ^ t).minimalPrimes =
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))} := by
      rw [minimalPrimes_pow_eq _ ht, minimalPrimes_secondQuestionI]
    have hneg : ¬ (a + 1 ≤ t ∧ t ≤ b) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneg)]
    exact trivar_associatedPrimes_eq_of_mem ((isMonomialIdeal_secondQuestionI a b).pow t) hmin
      (idealOfVars_mem_associatedPrimes_secondQuestionI_pow_of_le hab ht (by omega))

/-- Three-branch characterization of `Ass(R ⧸ I ^ t)` from . -/
theorem associatedPrimes_secondQuestionI_pow_cases {K : Type*} [Field K] {a b : ℕ}
    (hab : a ≤ b) :
    (∀ t : ℕ, 1 ≤ t → t ≤ a →
      associatedPrimes (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ secondQuestionI K a b ^ t) =
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3)),
          idealOfVars (Fin 3) K}) ∧
    (∀ t : ℕ, a + 1 ≤ t → t ≤ b →
      associatedPrimes (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ secondQuestionI K a b ^ t) =
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3))}) ∧
    (∀ t : ℕ, b + 1 ≤ t →
      associatedPrimes (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ secondQuestionI K a b ^ t) =
        {coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3)),
          idealOfVars (Fin 3) K}) := by
  refine ⟨fun t ht hta ↦ ?_, fun t ha1 htb ↦ ?_, fun t hb1 ↦ ?_⟩
  · rw [associatedPrimes_secondQuestionI_pow hab ht]; simp [show ¬ (a + 1 ≤ t) by omega]
  · rw [associatedPrimes_secondQuestionI_pow hab (by omega)]; simp [ha1, htb]
  · rw [associatedPrimes_secondQuestionI_pow hab (by omega)]; simp [show ¬ (t ≤ b) by omega]

/-- **Depth of powers of `I`**: for `a ≤ b` and every `t ≥ 1`,
`depth_𝔪(R ⧸ I ^ t)` equals `1` when `a + 1 ≤ t ≤ b` and `0` otherwise. -/
theorem depth_secondQuestionI_pow {K : Type*} [Field K] {a b t : ℕ}
    (hab : a ≤ b) (ht : 1 ≤ t) :
    Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ secondQuestionI K a b ^ t)) =
      if a + 1 ≤ t ∧ t ≤ b then 1 else 0 := by
  have hdich := depth_pow_dichotomy (isMonomialIdeal_secondQuestionI (K := K) a b)
    (not_isPrincipal_secondQuestionI a b) ht
  have hass := associatedPrimes_secondQuestionI_pow (K := K) hab ht
  split_ifs with hrange
  · refine hdich.2 ?_
    simp only [hrange, and_self, ↓reduceIte] at hass
    rw [hass]
    rintro (h1 | h2)
    · exact idealOfVars_ne_coordVarIdeal_xy K h1
    · exact idealOfVars_ne_coordVarIdeal_xz K h2
  · refine hdich.1 ?_
    simp only [hrange, ↓reduceIte] at hass
    rw [hass]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- For `1 ≤ a < b`, `secondQuestionI K a b` exhibits fluctuation in associated primes of powers. -/
theorem hasAssFluctuation_secondQuestionI {K : Type*} [Field K] {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) :
    HasAssFluctuation (secondQuestionI K a b) := by
  rw [hasAssFluctuation_iff]
  have hcases := associatedPrimes_secondQuestionI_pow_cases (K := K) hab.le
  refine ⟨idealOfVars (Fin 3) K,
    coordVarIdeal_univ K ▸ isMonomialIdeal_coordVarIdeal K Set.univ,
    (isMaximal_idealOfVars (Fin 3) K).isPrime,
    a, b, b + 1, ha, hab, Nat.lt_succ_self b, Or.inl ⟨?_, ?_, ?_⟩⟩
  · rw [hcases.1 a ha le_rfl]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rw [hcases.2.1 b (by omega) le_rfl]
    rintro (h1 | h2)
    · exact idealOfVars_ne_coordVarIdeal_xy K h1
    · exact idealOfVars_ne_coordVarIdeal_xz K h2
  · rw [hcases.2.2 (b + 1) le_rfl]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- For `1 ≤ a < b`, `secondQuestionI K a b` exhibits fluctuation in depths of powers. -/
theorem hasDepthFluctuation_secondQuestionI {K : Type*} [Field K] {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) :
    HasDepthFluctuation (secondQuestionI K a b) := by
  rw [hasDepthFluctuation_iff]
  refine ⟨a, b, b + 1, ha, hab, Nat.lt_succ_self b, Or.inr ⟨?_, ?_⟩⟩
  · rw [depth_secondQuestionI_pow hab.le ha, depth_secondQuestionI_pow hab.le (by omega)]
    simp [show ¬ (a + 1 ≤ a) by omega, show a + 1 ≤ b by omega]
  · rw [depth_secondQuestionI_pow hab.le (by omega), depth_secondQuestionI_pow hab.le (by omega)]
    simp [show ¬ (b + 1 ≤ b) by omega, show a + 1 ≤ b by omega]

/-- **Affirmative answer to **:
for any `1 ≤ a < b`, there exists a trivariate monomial ideal `I ⊂ K[x, y, z]` whose associated
primes follow the prescribed three-regime pattern and which exhibits both associated-prime and
depth fluctuations. -/
theorem exists_monomialIdeal_secondQuestion {K : Type*} [Field K] {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) :
    ∃ I : Ideal (MvPolynomial (Fin 3) K), IsMonomialIdeal I ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ a →
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t) =
          insert (idealOfVars (Fin 3) K) I.minimalPrimes) ∧
      (∀ t : ℕ, a + 1 ≤ t → t ≤ b →
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t) =
          I.minimalPrimes) ∧
      (∀ t : ℕ, b + 1 ≤ t →
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t) =
          insert (idealOfVars (Fin 3) K) I.minimalPrimes) ∧
      HasAssFluctuation I ∧ HasDepthFluctuation I := by
  have hcases := associatedPrimes_secondQuestionI_pow_cases (K := K) hab.le
  have hmin := minimalPrimes_secondQuestionI (K := K) a b
  have hins :
      ({coordVarIdeal K ({0, 1} : Set (Fin 3)), coordVarIdeal K ({0, 2} : Set (Fin 3)),
          idealOfVars (Fin 3) K} : Set (Ideal (MvPolynomial (Fin 3) K))) =
        insert (idealOfVars (Fin 3) K) (secondQuestionI K a b).minimalPrimes := by
    rw [hmin]; ext P; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact ⟨secondQuestionI K a b, isMonomialIdeal_secondQuestionI a b,
    fun t ht hta ↦ (hcases.1 t ht hta).trans hins,
    fun t ha1 htb ↦ (hcases.2.1 t ha1 htb).trans hmin.symm,
    fun t hb1 ↦ (hcases.2.2 t hb1).trans hins,
    hasAssFluctuation_secondQuestionI ha hab,
    hasDepthFluctuation_secondQuestionI ha hab⟩

end MainResults

end Papers.arxiv_2610_27916
