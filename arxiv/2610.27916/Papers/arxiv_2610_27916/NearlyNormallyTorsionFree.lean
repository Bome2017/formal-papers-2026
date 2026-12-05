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

public import Papers.arxiv_2610_27916.CuboidCone

import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Nearly Normally Torsion-Free Property and Failure of Persistence for `I(Q₁₀)`

This module completes the formalization of Section 4 of *On the Fluctuations of Associated Primes
and Depths of Powers of Monomial Ideals* (`arXiv:2610.27916`), establishing under standard Lean
axioms (without external computer algebra) the exact set of associated primes of every power
`I(Q₁₀) ^ k`:

- `u * I ≤ I ^ 3` and `u ^ 2 ∈ I ^ 4`, whence `u * I ^ r ≤ I ^ (r + 2)` and `I ^ (k) = I ^ k`
  for all `k ≥ 3`.
- `(I ^ 2 : u) = 𝔪` and `Ass(R ⧸ I ^ 2) = Min(I) ∪ {𝔪}`, via the exact sequence
  `0 → R ⧸ 𝔪 → R ⧸ I ^ 2 → R ⧸ I ^ (2) → 0`.
- `Ass(R ⧸ I ^ k) = Min(I)` for `k = 1` or `k ≥ 3`, and `Min(I) ∪ {𝔪}` for `k = 2`.
- `I(Q₁₀)` is nearly normally torsion-free, fails the persistence property,
  and exhibits fluctuation in associated primes of powers, providing a negative answer to
  Question 1.6.

## Main declarations

- `Papers.arxiv_2610_27916.cuboidU_mul_cuboidQ10_le_pow_three`
- `Papers.arxiv_2610_27916.cuboidU_sq_mem_cuboidQ10_pow_four`
- `Papers.arxiv_2610_27916.cuboidU_mul_cuboidQ10_pow_le`
- `Papers.arxiv_2610_27916.minimalSymbolicPow_cuboidQ10_eq_pow`
- `Papers.arxiv_2610_27916.colon_cuboidU_cuboidQ10_sq`
- `Papers.arxiv_2610_27916.associatedPrimes_cuboidQ10_sq`
- `Papers.arxiv_2610_27916.associatedPrimes_cuboidQ10_pow`
- `Papers.arxiv_2610_27916.associatedPrimes_cuboidQ10_pow_cases`
- `Papers.arxiv_2610_27916.cuboidQ10_isNearlyNormallyTorsionFree`
- `Papers.arxiv_2610_27916.cuboidQ10_not_hasPersistenceProperty`
- `Papers.arxiv_2610_27916.cuboidQ10_not_hasStrongPersistenceProperty`
- `Papers.arxiv_2610_27916.cuboidQ10_hasAssFluctuation`
- `Papers.arxiv_2610_27916.exists_squarefreeMonomialIdeal_nntf_not_persistence`

## Source correspondence

Cites `MANUSCRIPT-CNQ.tex` (`arXiv:2610.27916`):
- Section 1 (, lines 207–215):
  `exists_squarefreeMonomialIdeal_nntf_not_persistence`.
- Section 4 (, lines 1092–1097):
  `cuboidU_mul_cuboidQ10_le_pow_three`, `cuboidU_sq_mem_cuboidQ10_pow_four`.
- Section 4 (, lines 1100–1135):
  `cuboidU_mul_cuboidQ10_pow_le`, `minimalSymbolicPow_cuboidQ10_eq_pow`.
- Section 4 (, lines 1006–1018, 1098–1146):
  `associatedPrimes_cuboidQ10_sq`, `associatedPrimes_cuboidQ10_pow`,
  `associatedPrimes_cuboidQ10_pow_cases`, `cuboidQ10_isNearlyNormallyTorsionFree`,
  `cuboidQ10_not_hasPersistenceProperty`, `cuboidQ10_not_hasStrongPersistenceProperty`,
  `cuboidQ10_hasAssFluctuation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27916

open MvPolynomial

/-! ### 1. Monomial Identities `u * I ≤ I ^ 3`, `u ^ 2 ∈ I ^ 4`, and `I ^ (k) = I ^ k` (`k ≥ 3`) -/

section PowerEquality

private def q10Bit (i : Fin 16) (j : Fin 10) : ℕ :=
  if j ∈ cuboidGenSupport i then 1 else 0

private def uGenTriple (i : Fin 16) : Fin 16 × Fin 16 × Fin 16 :=
  match i.1 with
  | 0 => (1, 6, 9)   | 1 => (0, 2, 14)  | 2 => (0, 3, 15)  | 3 => (1, 4, 11)
  | 4 => (2, 5, 14)  | 5 => (3, 6, 10)  | 6 => (0, 5, 14)  | 7 => (0, 5, 12)
  | 8 => (0, 11, 14) | 9 => (0, 11, 15) | 10 => (5, 9, 12) | 11 => (3, 8, 10)
  | 12 => (0, 14, 15) | 13 => (1, 11, 14) | 14 => (4, 8, 12) | _ => (2, 10, 14)

private lemma uGenTriple_le :
    ∀ i : Fin 16, ∀ j : Fin 10,
      q10Bit (uGenTriple i).1 j + q10Bit (uGenTriple i).2.1 j + q10Bit (uGenTriple i).2.2 j ≤
        1 + q10Bit i j := by
  simp only [q10Bit, cuboidGenSupport_def]
  decide

private lemma uSq_exp_eq :
    ∀ j : Fin 10,
      q10Bit 0 j + q10Bit 3 j + q10Bit 10 j + q10Bit 14 j = 2 := by
  simp only [q10Bit, cuboidGenSupport_def]
  decide

private lemma monomial_cuboidGenExp_triple_mem {K : Type*} [CommSemiring K]
    (a b c : Fin 16) :
    monomial (cuboidGenExp a + cuboidGenExp b + cuboidGenExp c) (1 : K) ∈ cuboidQ10 K ^ 3 := by
  have hmul :
      monomial (cuboidGenExp a + cuboidGenExp b + cuboidGenExp c) (1 : K) =
        monomial (cuboidGenExp a) 1 * monomial (cuboidGenExp b) 1 *
          monomial (cuboidGenExp c) 1 := by
    simp only [monomial_mul_monomial, mul_one]
  rw [hmul, show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one]
  exact Ideal.mul_mem_mul
    (Ideal.mul_mem_mul (monomial_cuboidGenExp_mem_cuboidQ10 K a)
      (monomial_cuboidGenExp_mem_cuboidQ10 K b))
    (monomial_cuboidGenExp_mem_cuboidQ10 K c)

/-- **`u * I ≤ I ^ 3`** (, line 1096):
`Ideal.span {cuboidU K} * cuboidQ10 K ≤ cuboidQ10 K ^ 3`. -/
theorem cuboidU_mul_cuboidQ10_le_pow_three (K : Type*) [CommSemiring K] :
    Ideal.span {cuboidU K} * cuboidQ10 K ≤ cuboidQ10 K ^ 3 := by
  rw [Ideal.mul_le]
  intro x hx y hy
  refine Submodule.span_induction (p := fun y _ ↦ x * y ∈ cuboidQ10 K ^ 3) ?_ ?_ ?_ ?_
    (by rwa [cuboidQ10_eq_span_monomial] at hy)
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine Submodule.span_induction
      (p := fun x _ ↦ x * monomial (cuboidGenExp i) (1 : K) ∈ cuboidQ10 K ^ 3)
      ?_ ?_ ?_ ?_ hx
    · rintro _ rfl
      rw [cuboidU_def, monomial_mul_monomial, mul_one]
      have hle :
          cuboidGenExp (uGenTriple i).1 + cuboidGenExp (uGenTriple i).2.1 +
              cuboidGenExp (uGenTriple i).2.2 ≤
            cuboidUExp + cuboidGenExp i := fun j ↦ by
        simp only [Finsupp.add_apply, cuboidGenExp_apply, cuboidUExp_apply]
        exact uGenTriple_le i j
      exact monomial_one_mem_of_le hle
        (monomial_cuboidGenExp_triple_mem (uGenTriple i).1 (uGenTriple i).2.1
          (uGenTriple i).2.2)
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha

/-- **`u ^ 2 ∈ I ^ 4`** (, lines 1094–1096):
`cuboidU K ^ 2 = g₁ * g₄ * g₁₁ * g₁₅ ∈ cuboidQ10 K ^ 4`. -/
theorem cuboidU_sq_mem_cuboidQ10_pow_four (K : Type*) [CommSemiring K] :
    cuboidU K ^ 2 ∈ cuboidQ10 K ^ 4 := by
  have hexp :
      2 • cuboidUExp =
        cuboidGenExp 0 + cuboidGenExp 3 + cuboidGenExp 10 + cuboidGenExp 14 := by
    ext j
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, cuboidUExp_apply,
      cuboidGenExp_apply]
    exact (uSq_exp_eq j).symm
  have hprod :
      cuboidU K ^ 2 =
        monomial (cuboidGenExp 0) 1 * monomial (cuboidGenExp 3) 1 *
          monomial (cuboidGenExp 10) 1 * monomial (cuboidGenExp 14) 1 := by
    rw [cuboidU_pow, hexp, monomial_mul_monomial, monomial_mul_monomial,
      monomial_mul_monomial, mul_one, mul_one, mul_one]
  rw [hprod, show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_add, pow_add, pow_add, pow_one]
  exact Ideal.mul_mem_mul
    (Ideal.mul_mem_mul
      (Ideal.mul_mem_mul (monomial_cuboidGenExp_mem_cuboidQ10 K 0)
        (monomial_cuboidGenExp_mem_cuboidQ10 K 3))
      (monomial_cuboidGenExp_mem_cuboidQ10 K 10))
    (monomial_cuboidGenExp_mem_cuboidQ10 K 14)

/-- **`u * I ^ r ≤ I ^ (r + 2)`** (, line 1106): for every `r ≥ 1`,
`Ideal.span {cuboidU K} * cuboidQ10 K ^ r ≤ cuboidQ10 K ^ (r + 2)`. -/
theorem cuboidU_mul_cuboidQ10_pow_le (K : Type*) [CommSemiring K] {r : ℕ} (hr : 1 ≤ r) :
    Ideal.span {cuboidU K} * cuboidQ10 K ^ r ≤ cuboidQ10 K ^ (r + 2) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  calc Ideal.span {cuboidU K} * cuboidQ10 K ^ (r' + 1)
      = Ideal.span {cuboidU K} * (cuboidQ10 K * cuboidQ10 K ^ r') := by
        rw [pow_succ']
    _ = (Ideal.span {cuboidU K} * cuboidQ10 K) * cuboidQ10 K ^ r' := by
        rw [mul_assoc]
    _ ≤ cuboidQ10 K ^ 3 * cuboidQ10 K ^ r' :=
        Ideal.mul_mono_left (cuboidU_mul_cuboidQ10_le_pow_three K)
    _ = cuboidQ10 K ^ (r' + 1 + 2) := by
        rw [← pow_add, add_comm 3 r']

private lemma cuboidU_pow_mul_cuboidQ10_pow_le {K : Type*} [CommSemiring K] (j : ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    Ideal.span {cuboidU K ^ j} * cuboidQ10 K ^ r ≤ cuboidQ10 K ^ (r + 2 * j) := by
  induction j generalizing r with
  | zero =>
    rw [pow_zero, mul_zero, add_zero, Ideal.span_singleton_one, Ideal.top_mul]
  | succ j ih =>
    have hsplit :
        Ideal.span {cuboidU K ^ (j + 1)} =
          Ideal.span {cuboidU K ^ j} * Ideal.span {cuboidU K} := by
      rw [pow_succ, Ideal.span_singleton_mul_span_singleton]
    calc Ideal.span {cuboidU K ^ (j + 1)} * cuboidQ10 K ^ r
        = Ideal.span {cuboidU K ^ j} * (Ideal.span {cuboidU K} * cuboidQ10 K ^ r) := by
          rw [hsplit, mul_assoc]
      _ ≤ Ideal.span {cuboidU K ^ j} * cuboidQ10 K ^ (r + 2) :=
          Ideal.mul_mono_right (cuboidU_mul_cuboidQ10_pow_le K hr)
      _ ≤ cuboidQ10 K ^ (r + 2 + 2 * j) := ih (by omega)
      _ = cuboidQ10 K ^ (r + 2 * (j + 1)) := by congr 1; omega

/-- **Equality of symbolic and ordinary powers for `k ≥ 3`** (Section 4, lines 1100–1135):
for every `k ≥ 3`, `(cuboidQ10 K).minimalSymbolicPow k = cuboidQ10 K ^ k`. -/
theorem minimalSymbolicPow_cuboidQ10_eq_pow (K : Type*)
    [CommRing K] [IsDomain K] [IsNoetherianRing K] {k : ℕ} (hk : 3 ≤ k) :
    (cuboidQ10 K).minimalSymbolicPow k = cuboidQ10 K ^ k := by
  refine le_antisymm ?_ (Ideal.pow_le_minimalSymbolicPow (cuboidQ10 K) k)
  rw [minimalSymbolicPow_cuboidQ10 K k]
  refine iSup₂_le fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  by_cases hkj : 1 ≤ k - 2 * j
  · refine (cuboidU_pow_mul_cuboidQ10_pow_le j hkj).trans ?_
    have hadd : k - 2 * j + 2 * j = k := by omega
    rw [hadd]
  · have hkj0 : k - 2 * j = 0 := by omega
    have hj2 : 2 ≤ j := by omega
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    rw [hkj0, pow_zero, Ideal.one_eq_top, Ideal.mul_top]
    have hsplit :
        Ideal.span {cuboidU K ^ (j' + 2)} =
          Ideal.span {cuboidU K ^ j'} * Ideal.span {cuboidU K ^ 2} := by
      rw [pow_add, Ideal.span_singleton_mul_span_singleton]
    have hsq : Ideal.span {cuboidU K ^ 2} ≤ cuboidQ10 K ^ 4 :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (cuboidU_sq_mem_cuboidQ10_pow_four K))
    calc Ideal.span {cuboidU K ^ (j' + 2)}
        ≤ Ideal.span {cuboidU K ^ j'} * cuboidQ10 K ^ 4 := by
          rw [hsplit]; exact Ideal.mul_mono_right hsq
      _ ≤ cuboidQ10 K ^ (4 + 2 * j') := cuboidU_pow_mul_cuboidQ10_pow_le j' (by decide)
      _ = cuboidQ10 K ^ k := by congr 1; omega

end PowerEquality

/-! ### 2. Associated Primes of `I(Q₁₀) ^ k` -/

section AssociatedPrimes

private def uVarPair (t : Fin 10) : Fin 16 × Fin 16 :=
  match t.1 with
  | 0 => (2, 14) | 1 => (6, 9)  | 2 => (3, 10) | 3 => (0, 14) | 4 => (4, 8)
  | 5 => (0, 15) | 6 => (5, 12) | 7 => (1, 11) | 8 => (0, 4)  | _ => (8, 15)

private lemma uVarPair_le :
    ∀ t : Fin 10, ∀ j : Fin 10,
      q10Bit (uVarPair t).1 j + q10Bit (uVarPair t).2 j ≤
        (if j = t then 1 else 0) + 1 := by
  simp only [q10Bit, cuboidGenSupport_def]
  decide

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

/-- `u = abcdefghzw ∉ I(Q₁₀) ^ 2` (equivalently, no two generators of `I(Q₁₀)` are disjoint). -/
theorem cuboidU_notMem_cuboidQ10_sq (K : Type*) [CommSemiring K] [Nontrivial K] :
    cuboidU K ∉ cuboidQ10 K ^ 2 := by
  intro hmem
  have hsq :
      cuboidQ10 K ^ 2 =
        Ideal.span ((fun α : Fin 10 →₀ ℕ ↦ monomial α (1 : K)) ''
          Set.image2 (· + ·) (Set.range cuboidGenExp) (Set.range cuboidGenExp)) := by
    rw [pow_two, cuboidQ10_eq_span_monomial, span_monomial_image_mul_span_monomial_image]
  rw [hsq, cuboidU_def, mem_ideal_span_monomial_image] at hmem
  have hsupp : (monomial cuboidUExp (1 : K)).support = {cuboidUExp} := by
    classical rw [support_monomial, ite_eq_right one_ne_zero]
  obtain ⟨γ, ⟨_, ⟨i₁, rfl⟩, _, ⟨i₂, rfl⟩, rfl⟩, hle⟩ :=
    hmem cuboidUExp (hsupp ▸ Finset.mem_singleton_self _)
  apply cuboidGenSupport_not_disjoint i₁ i₂
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  have hj := hle j
  simp only [Finsupp.add_apply, cuboidGenExp_apply, cuboidUExp_apply, hj1, hj2, ↓reduceIte] at hj
  omega

/-- Every variable multiplies `u` into `I(Q₁₀) ^ 2`. -/
theorem X_mul_cuboidU_mem_cuboidQ10_sq (K : Type*) [CommSemiring K] (t : Fin 10) :
    (X t : MvPolynomial (Fin 10) K) * cuboidU K ∈ cuboidQ10 K ^ 2 := by
  rw [X, cuboidU_def, monomial_mul_monomial, one_mul]
  have hle :
      cuboidGenExp (uVarPair t).1 + cuboidGenExp (uVarPair t).2 ≤
        Finsupp.single t 1 + cuboidUExp := fun j ↦ by
    simp only [Finsupp.add_apply, cuboidGenExp_apply, Finsupp.single_apply, cuboidUExp_apply]
    simpa [q10Bit, eq_comm] using uVarPair_le t j
  refine monomial_one_mem_of_le hle ?_
  rw [← mul_one (1 : K), ← monomial_mul_monomial, pow_two]
  exact Ideal.mul_mem_mul (monomial_cuboidGenExp_mem_cuboidQ10 K _)
    (monomial_cuboidGenExp_mem_cuboidQ10 K _)

/-- Exact colon ideal `(I(Q₁₀) ^ 2 : u) = 𝔪` over a field `K`. -/
theorem colon_cuboidU_cuboidQ10_sq (K : Type*) [Field K] :
    (cuboidQ10 K ^ 2).colon ({cuboidU K} : Set (MvPolynomial (Fin 10) K)) =
      idealOfVars (Fin 10) K := by
  have hle : idealOfVars (Fin 10) K ≤ (cuboidQ10 K ^ 2).colon {cuboidU K} := by
    rw [← coordVarIdeal_univ, coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨t, _, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
    exact X_mul_cuboidU_mem_cuboidQ10_sq K t
  have hne_top : (cuboidQ10 K ^ 2).colon ({cuboidU K} : Set (MvPolynomial (Fin 10) K)) ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin 10) K) ∈ (cuboidQ10 K ^ 2).colon {cuboidU K} :=
      htop ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1
    exact cuboidU_notMem_cuboidQ10_sq K h1
  exact ((isMaximal_idealOfVars (Fin 10) K).eq_of_le hne_top hle).symm

private lemma minimalSymbolicPow_cuboidQ10_two (K : Type*)
    [CommRing K] [IsDomain K] [IsNoetherianRing K] :
    (cuboidQ10 K).minimalSymbolicPow 2 = cuboidQ10 K ^ 2 ⊔ Ideal.span {cuboidU K} := by
  rw [minimalSymbolicPow_cuboidQ10 K 2]
  have hr : (Finset.range (2 / 2 + 1) : Finset ℕ) = {0, 1} := by decide
  rw [hr, Finset.iSup_insert, Finset.iSup_singleton]
  simp [pow_zero, pow_one, Ideal.span_singleton_one, Ideal.one_eq_top, Ideal.top_mul,
    Ideal.mul_top]

/-- **`Ass(R ⧸ I(Q₁₀) ^ 2) = Min(I(Q₁₀)) ∪ {𝔪}`** (Section 4, lines 1098–1100):
over any field `K`, the embedded associated prime `𝔪` appears in `Ass(R ⧸ I(Q₁₀) ^ 2)`. -/
theorem associatedPrimes_cuboidQ10_sq (K : Type*) [Field K] :
    associatedPrimes (MvPolynomial (Fin 10) K)
        (MvPolynomial (Fin 10) K ⧸ cuboidQ10 K ^ 2) =
      insert (idealOfVars (Fin 10) K) (cuboidQ10 K).minimalPrimes := by
  let R := MvPolynomial (Fin 10) K
  let 𝔪 : Ideal R := idealOfVars (Fin 10) K
  let I₂ : Ideal R := cuboidQ10 K ^ 2
  let J : Ideal R := (cuboidQ10 K).minimalSymbolicPow 2
  have hcolon : I₂.colon {cuboidU K} = 𝔪 := colon_cuboidU_cuboidQ10_sq K
  have h𝔪_mem : 𝔪 ∈ associatedPrimes R (R ⧸ I₂) := by
    rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
      Submodule.isAssociatedPrime_iff]
    exact ⟨(isMaximal_idealOfVars (Fin 10) K).isPrime, cuboidU K, hcolon.symm⟩
  have hmin_sub : (cuboidQ10 K).minimalPrimes ⊆ associatedPrimes R (R ⧸ I₂) := by
    intro P hP
    have hP_pow : P ∈ I₂.minimalPrimes := by rwa [minimalPrimes_pow_eq (by decide : 1 ≤ 2)]
    have hP_ann : P ∈ (Module.annihilator R (R ⧸ I₂)).minimalPrimes := by
      simpa only [Ideal.annihilator_quotient] using hP_pow
    exact Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes _ _ hP_ann
  have hsub : associatedPrimes R (R ⧸ I₂) ⊆ insert 𝔪 (cuboidQ10 K).minimalPrimes := by
    let φ : (R ⧸ 𝔪) →ₗ[R] (R ⧸ I₂) :=
      𝔪.liftQ (I₂.mkQ.comp (LinearMap.mulRight R (cuboidU K))) fun r hr ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          LinearMap.mulRight_apply, Submodule.Quotient.mk_eq_zero]
        rw [← hcolon, Submodule.mem_colon_singleton, smul_eq_mul] at hr
        exact hr
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [LinearMap.mem_ker] at hq
      change I₂.mkQ (r * cuboidU K) = 0 at hq
      have hru : r * cuboidU K ∈ I₂ := (Submodule.Quotient.mk_eq_zero I₂).mp hq
      have hr : r ∈ 𝔪 := by
        rw [← hcolon, Submodule.mem_colon_singleton, smul_eq_mul]
        exact hru
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hr
    let π : (R ⧸ I₂) →ₗ[R] (R ⧸ J) :=
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_minimalSymbolicPow (cuboidQ10 K) 2)).toLinearMap
    have hφπ : Function.Exact φ π := by
      rw [LinearMap.exact_iff]
      ext q
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      change Ideal.Quotient.mk J y = 0 ↔ ∃ x : R ⧸ 𝔪, φ x = Ideal.Quotient.mk I₂ y
      rw [Ideal.Quotient.eq_zero_iff_mem, show J = I₂ ⊔ Ideal.span {cuboidU K} from
        minimalSymbolicPow_cuboidQ10_two K]
      constructor
      · intro hy
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb
        refine ⟨Ideal.Quotient.mk 𝔪 r, ?_⟩
        change Ideal.Quotient.mk I₂ (r * cuboidU K) = Ideal.Quotient.mk I₂ y
        rw [Ideal.Quotient.eq]
        have hdiff : r * cuboidU K - y = -a := by rw [← hab]; ring
        rw [hdiff]
        exact I₂.neg_mem ha
      · rintro ⟨x, hx⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk I₂ (r * cuboidU K) = Ideal.Quotient.mk I₂ y at hx
        have hsub_mem : y - r * cuboidU K ∈ I₂ := (Ideal.Quotient.eq.mp hx.symm)
        have hsum : (y - r * cuboidU K) + r * cuboidU K = y := by ring
        rw [← hsum]
        exact Ideal.add_mem _ (Ideal.mem_sup_left hsub_mem)
          (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩))
    have hunion := associatedPrimes.subset_union_of_exact hφ_inj hφπ
    have hass_𝔪 : associatedPrimes R (R ⧸ 𝔪) = {𝔪} := by
      have hprim := (isMaximal_idealOfVars (Fin 10) K).isPrime.isPrimary
      rw [associatedPrimes.eq_singleton_of_isPrimary hprim,
        (isMaximal_idealOfVars (Fin 10) K).isPrime.radical]
    have hass_J : associatedPrimes R (R ⧸ J) = (cuboidQ10 K).minimalPrimes :=
      Ideal.associatedPrimes_quotient_minimalSymbolicPow (by decide)
    rw [hass_𝔪, hass_J] at hunion
    exact hunion.trans (by intro P hP; simpa [Set.mem_insert_iff] using hP)
  refine Set.Subset.antisymm hsub ?_
  rintro P hP
  rcases Set.mem_insert_iff.mp hP with rfl | hPmin
  · exact h𝔪_mem
  · exact hmin_sub hPmin

/-- **Associated primes of powers of `I(Q₁₀)`** (, lines 1006–1018):
for every `k ≥ 1`, `Ass_R(R ⧸ I(Q₁₀) ^ k)` equals `Min(I(Q₁₀)) ∪ {𝔪}` when `k = 2`, and
`Min(I(Q₁₀))` when `k = 1` or `k ≥ 3`. -/
theorem associatedPrimes_cuboidQ10_pow (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) :
    associatedPrimes (MvPolynomial (Fin 10) K)
        (MvPolynomial (Fin 10) K ⧸ cuboidQ10 K ^ k) =
      if k = 2 then insert (idealOfVars (Fin 10) K) (cuboidQ10 K).minimalPrimes
      else (cuboidQ10 K).minimalPrimes := by
  by_cases hk2 : k = 2
  · subst hk2
    simpa only [↓reduceIte] using associatedPrimes_cuboidQ10_sq K
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk2)]
    by_cases hk1 : k = 1
    · subst hk1
      rw [pow_one]
      exact (isSquarefreeMonomialIdeal_cuboidQ10 K).associatedPrimes_quotient_eq_minimalPrimes
    · have hk3 : 3 ≤ k := by omega
      rw [← minimalSymbolicPow_cuboidQ10_eq_pow K hk3]
      exact Ideal.associatedPrimes_quotient_minimalSymbolicPow (by omega)

/-- Three-branch form of :
`Ass(R ⧸ I) = Min(I)`, `Ass(R ⧸ I ^ 2) = Min(I) ∪ {𝔪}`, and `Ass(R ⧸ I ^ k) = Min(I)` for
`k ≥ 3`. -/
theorem associatedPrimes_cuboidQ10_pow_cases (K : Type*) [Field K] :
    associatedPrimes (MvPolynomial (Fin 10) K) (MvPolynomial (Fin 10) K ⧸ cuboidQ10 K) =
        (cuboidQ10 K).minimalPrimes ∧
      associatedPrimes (MvPolynomial (Fin 10) K) (MvPolynomial (Fin 10) K ⧸ cuboidQ10 K ^ 2) =
        insert (idealOfVars (Fin 10) K) (cuboidQ10 K).minimalPrimes ∧
      ∀ k : ℕ, 3 ≤ k →
        associatedPrimes (MvPolynomial (Fin 10) K)
            (MvPolynomial (Fin 10) K ⧸ cuboidQ10 K ^ k) =
          (cuboidQ10 K).minimalPrimes := by
  refine ⟨?_, ?_, fun k hk ↦ ?_⟩
  · have h := associatedPrimes_cuboidQ10_pow K (k := 1) le_rfl
    rwa [pow_one, ite_eq_right_iff.mpr (fun h ↦ by cases h)] at h
  · exact associatedPrimes_cuboidQ10_sq K
  · rw [associatedPrimes_cuboidQ10_pow K (by omega), ite_eq_right_iff.mpr (by omega)]

end AssociatedPrimes

/-! ### 3. Nearly Normally Torsion-Free Property, Failure of Persistence, and Question 1.6 -/

section Consequences

private lemma idealOfVars_notMem_minimalPrimes_cuboidQ10 (K : Type*) [Field K] :
    idealOfVars (Fin 10) K ∉ (cuboidQ10 K).minimalPrimes := by
  rw [minimalPrimes_cuboidQ10 K]
  rintro ⟨r, hr⟩
  have hex : ∀ s : Fin 21, ∃ j : Fin 10, j ∉ cuboidMinSupport s := by
    simp only [cuboidMinSupport_def]
    decide
  obtain ⟨j, hj⟩ := hex r
  have hXj_mem : (X j : MvPolynomial (Fin 10) K) ∈ idealOfVars (Fin 10) K :=
    Ideal.subset_span ⟨j, rfl⟩
  rw [← hr] at hXj_mem
  classical
  rw [mem_coordVarIdeal_iff] at hXj_mem
  obtain ⟨i, hiS, hine⟩ := hXj_mem (Finsupp.single j 1) (by
    rw [X, support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _)
  have hij : i = j := by
    by_contra hne
    exact hine (Finsupp.single_eq_of_ne hne)
  exact hj (hij ▸ Finset.mem_coe.mp hiS)

/-- `I(Q₁₀)` is nearly normally torsion-free, with `m = 1` and
`P = 𝔪`. -/
theorem cuboidQ10_isNearlyNormallyTorsionFree (K : Type*) [Field K] :
    IsNearlyNormallyTorsionFree (cuboidQ10 K) := by
  rw [isNearlyNormallyTorsionFree_iff]
  refine ⟨idealOfVars (Fin 10) K,
    coordVarIdeal_univ K ▸ isMonomialIdeal_coordVarIdeal K Set.univ,
    (isMaximal_idealOfVars (Fin 10) K).isPrime, 1, le_rfl, ?_, ?_⟩
  · intro t ht1 ht2
    have ht : t = 1 := by omega
    subst ht
    rw [pow_one]
    exact (associatedPrimes_cuboidQ10_pow_cases K).1
  · intro t ht
    by_cases ht2 : t = 2
    · subst ht2
      rw [(associatedPrimes_cuboidQ10_pow_cases K).2.1]
    · rw [(associatedPrimes_cuboidQ10_pow_cases K).2.2 t (by omega)]
      exact Set.subset_insert _ _

/-- `I(Q₁₀)` does not satisfy the persistence property:
`𝔪 ∈ Ass(R ⧸ I(Q₁₀) ^ 2)` while `𝔪 ∉ Ass(R ⧸ I(Q₁₀) ^ 3)`. -/
theorem cuboidQ10_not_hasPersistenceProperty (K : Type*) [Field K] :
    ¬ HasPersistenceProperty (cuboidQ10 K) := by
  intro hpers
  rw [hasPersistenceProperty_iff] at hpers
  have hsub := hpers 2 (by decide)
  have hm2 :
      idealOfVars (Fin 10) K ∈
        associatedPrimes (MvPolynomial (Fin 10) K) (MvPolynomial (Fin 10) K ⧸ cuboidQ10 K ^ 2) := by
    rw [(associatedPrimes_cuboidQ10_pow_cases K).2.1]
    exact Set.mem_insert _ _
  have hm3 :
      idealOfVars (Fin 10) K ∈
        associatedPrimes (MvPolynomial (Fin 10) K) (MvPolynomial (Fin 10) K ⧸ cuboidQ10 K ^ 3) :=
    hsub hm2
  rw [(associatedPrimes_cuboidQ10_pow_cases K).2.2 3 le_rfl] at hm3
  exact idealOfVars_notMem_minimalPrimes_cuboidQ10 K hm3

/-- `I(Q₁₀)` does not satisfy the strong persistence property (, line 215),
as strong persistence implies persistence in Noetherian polynomial rings. -/
theorem cuboidQ10_not_hasStrongPersistenceProperty (K : Type*) [Field K] :
    ¬ HasStrongPersistenceProperty (cuboidQ10 K) :=
  fun hsp ↦ cuboidQ10_not_hasPersistenceProperty K hsp.hasPersistenceProperty

/-- `I(Q₁₀)` exhibits fluctuation in associated primes of powers at `(1, 2, 3)`. -/
theorem cuboidQ10_hasAssFluctuation (K : Type*) [Field K] :
    HasAssFluctuation (cuboidQ10 K) := by
  rw [hasAssFluctuation_iff]
  have hcases := associatedPrimes_cuboidQ10_pow_cases K
  have hnot := idealOfVars_notMem_minimalPrimes_cuboidQ10 K
  refine ⟨idealOfVars (Fin 10) K,
    coordVarIdeal_univ K ▸ isMonomialIdeal_coordVarIdeal K Set.univ,
    (isMaximal_idealOfVars (Fin 10) K).isPrime,
    1, 2, 3, le_rfl, by decide, by decide, Or.inr ⟨?_, ?_, ?_⟩⟩
  · rw [pow_one, hcases.1]; exact hnot
  · rw [hcases.2.1]; exact Set.mem_insert _ _
  · rw [hcases.2.2 3 le_rfl]; exact hnot

/-- **Negative answer to Question 1.6**: over any field `K`, there
exists a squarefree monomial ideal (`I(Q₁₀)`) that is nearly normally torsion-free yet fails both
the persistence property and the strong persistence property (and exhibits fluctuation in associated
primes of powers). -/
theorem exists_squarefreeMonomialIdeal_nntf_not_persistence (K : Type*) [Field K] :
    ∃ I : Ideal (MvPolynomial (Fin 10) K),
      IsSquarefreeMonomialIdeal I ∧ IsNearlyNormallyTorsionFree I ∧
        ¬ HasPersistenceProperty I ∧ ¬ HasStrongPersistenceProperty I ∧ HasAssFluctuation I :=
  ⟨cuboidQ10 K, isSquarefreeMonomialIdeal_cuboidQ10 K,
    cuboidQ10_isNearlyNormallyTorsionFree K, cuboidQ10_not_hasPersistenceProperty K,
    cuboidQ10_not_hasStrongPersistenceProperty K, cuboidQ10_hasAssFluctuation K⟩

end Consequences

end Papers.arxiv_2610_27916
