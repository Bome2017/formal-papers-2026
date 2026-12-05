module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of
   Finite Rank-Capped Enots-Wolley Sequences", arXiv:2609.14265,
   https://arxiv.org/abs/2609.14265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2609_14265.DefectiveSupport

/-!
# Near-Height Proper Replacement and Numerical Envelope

Target-outside prime factorization, near-height proper replacement for full tail terms, the running
proper maximum, the numerical envelope on full tail terms, the full-population count bound, and
arbitrarily large global proper-value records after a tail cutoff for
`EnotsWolley.enotsWolleyCapped`.

## Main declarations

- Target-outside prime factorization:
  `EnotsWolley.targetPrimePart`, `EnotsWolley.targetPrimePart_def`,
  `EnotsWolley.targetPrimePart_empty`, `EnotsWolley.targetPrimePart_zero`,
  `EnotsWolley.targetPrimePart_one`, `EnotsWolley.targetPrimePart_pos`,
  `EnotsWolley.outsidePrimePart`, `EnotsWolley.outsidePrimePart_def`,
  `EnotsWolley.outsidePrimePart_zero`, `EnotsWolley.outsidePrimePart_one`,
  `EnotsWolley.outsidePrimePart_pos`, `EnotsWolley.targetPrimePart_mul_outsidePrimePart`,
  `EnotsWolley.primeFactors_targetPrimePart`, `EnotsWolley.primeFactors_outsidePrimePart`,
  `EnotsWolley.coprime_outsidePrimePart_prod`, `EnotsWolley.one_lt_outsidePrimePart`.
- Proper replacement and prime-power sandwich:
  `EnotsWolley.properReplacementExp`, `EnotsWolley.properReplacementExp_def`,
  `EnotsWolley.properReplacementExp_empty`, `EnotsWolley.properReplacementExp_of_nonempty`,
  `EnotsWolley.properReplacement`, `EnotsWolley.properReplacement_def`,
  `EnotsWolley.properReplacement_empty`, `EnotsWolley.properReplacement_of_nonempty`,
  `EnotsWolley.p_pow_sandwich`, `EnotsWolley.primeFactors_properReplacement`,
  `EnotsWolley.properReplacement_mem_allowedRankSet`,
  `EnotsWolley.properReplacement_isProper`.
- Near-height proper replacement for full tail terms:
  `EnotsWolley.properReplacement_lt_index_and_sandwich`,
  `EnotsWolley.properReplacement_real_sandwich`.
- Running proper maximum, numerical envelope, and full population:
  `EnotsWolley.runningProperMax`, `EnotsWolley.runningProperMax_def`,
  `EnotsWolley.le_runningProperMax_of_isProperTerm`, `EnotsWolley.runningProperMax_mono`,
  `EnotsWolley.runningProperMax_eq_of_isProper_record`,
  `EnotsWolley.fullTerm_lt_min_mul_runningProperMax`,
  `EnotsWolley.fullPopulation`, `EnotsWolley.fullPopulation_def`,
  `EnotsWolley.mem_fullPopulation_filter_iff`, `EnotsWolley.fullPopulation_le_one`,
  `EnotsWolley.fullPopulation_mono`, `EnotsWolley.fullTailCount_le_fullPopulation`.
- Unbounded proper terms and proper records after a tail cutoff:
  `EnotsWolley.unbounded_properTerms`, `EnotsWolley.exists_proper_record_gt`.

## Source correspondence

- `03-proper-envelope.tex` (`\label{sec:envelope}`, `lines 1–134`):
  target-outside factorization (`\eqref{eq:target-outside-factorization}`), prime-power sandwich
  (`\eqref{eq:p-power-sandwich}`), proper replacement (`\eqref{eq:proper-replacement}`), near-height
  proper replacement (`\label{lem:near-height}`, `\eqref{eq:near-height}`), running proper maximum
  (`\eqref{eq:proper-height}`), common numerical envelope (`\eqref{eq:full-envelope}`), full
  population and count bound (`\eqref{eq:full-population}`, `\eqref{eq:full-count-envelope}`), and
  arbitrarily large global proper-value records after the cutoff (`lines 129–133`).

## Formalization Notes

None.
-/

@[expose] public section

namespace EnotsWolley

/-! ### Private arithmetic helpers -/

private lemma primeFactors_prod_prime_pow {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ q ∈ S, q.Prime) (he : ∀ q ∈ S, e q ≠ 0) :
    (∏ q ∈ S, q ^ e q).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Nat.primeFactors_mul]
    · rw [Nat.primeFactors_prime_pow (he a (Finset.mem_insert_self a s))
        (hS a (Finset.mem_insert_self a s)),
        ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq))
          (fun q hq ↦ he q (Finset.mem_insert_of_mem hq))]
      simp
    · exact pow_ne_zero _ (hS a (Finset.mem_insert_self a s)).ne_zero
    · exact (Finset.prod_pos fun q hq ↦ pow_pos (hS q (Finset.mem_insert_of_mem hq)).pos _).ne'

private lemma isFullTerm_pred_of_isNonfreeTerm {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hTne : T.Nonempty) {n₀ n : ℕ} (hcut : IsTailCutoff K T n₀) (hn : n₀ < n)
    (hfull : IsFullTerm K T n) (hnonfree : IsNonfreeTerm K T (n - 1)) :
    IsFullTerm K T (n - 1) := by
  have hn₀_free : IsFreeTerm K T n₀ := isFreeTerm_iff.mpr (isTailCutoff_iff.mp hcut).2.2
  have hn1_gt : n₀ < n - 1 := by
    have hne : n - 1 ≠ n₀ := fun heq ↦
      (isNonfreeTerm_iff_not_isFreeTerm.mp (heq ▸ hnonfree)) hn₀_free
    omega
  rcases isFreeTerm_or_isFullTerm_or_isProperTerm (K := K) (T := T) (n := n - 1) with
    hfree | hfull1 | hprop
  · exact absurd hfree (isNonfreeTerm_iff_not_isFreeTerm.mp hnonfree)
  · exact hfull1
  · obtain ⟨_, hep, _⟩ := isProperTerm_episode hK hcut hn1_gt hprop
    have hn_free : IsFreeTerm K T n := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using (isTargetEpisode_iff.mp hep).2.2.2.2
    exact absurd hn_free (hfull.not_isFreeTerm hTne)

/-! ### Target-outside prime factorization -/

/-- The `T`-primary factor `∏ t ∈ T, t ^ v.factorization t` of `v` (`c_T(v)`). -/
noncomputable def targetPrimePart (T : Finset ℕ) (v : ℕ) : ℕ :=
  ∏ t ∈ T, t ^ (v.factorization t)

/-- Definitional expansion of `targetPrimePart`. -/
theorem targetPrimePart_def (T : Finset ℕ) (v : ℕ) :
    targetPrimePart T v = ∏ t ∈ T, t ^ (v.factorization t) :=
  rfl

/-- Target prime part over the empty support is `1`. -/
@[simp, grind =]
theorem targetPrimePart_empty (v : ℕ) : targetPrimePart ∅ v = 1 := by
  simp [targetPrimePart]

/-- Target prime part of `0` is `1`. -/
@[simp, grind =]
theorem targetPrimePart_zero (T : Finset ℕ) : targetPrimePart T 0 = 1 := by
  simp [targetPrimePart]

/-- Target prime part of `1` is `1`. -/
@[simp, grind =]
theorem targetPrimePart_one (T : Finset ℕ) : targetPrimePart T 1 = 1 := by
  simp [targetPrimePart]

/-- The outside-`T` factor `∏ q ∈ v.primeFactors \ T, q ^ v.factorization q` of `v` (`z(v)`). -/
noncomputable def outsidePrimePart (T : Finset ℕ) (v : ℕ) : ℕ :=
  ∏ q ∈ v.primeFactors \ T, q ^ (v.factorization q)

/-- Definitional expansion of `outsidePrimePart`. -/
theorem outsidePrimePart_def (T : Finset ℕ) (v : ℕ) :
    outsidePrimePart T v = ∏ q ∈ v.primeFactors \ T, q ^ (v.factorization q) :=
  rfl

/-- Outside prime part of `0` is `1`. -/
@[simp, grind =]
theorem outsidePrimePart_zero (T : Finset ℕ) : outsidePrimePart T 0 = 1 := by
  simp [outsidePrimePart]

/-- Outside prime part of `1` is `1`. -/
@[simp, grind =]
theorem outsidePrimePart_one (T : Finset ℕ) : outsidePrimePart T 1 = 1 := by
  simp [outsidePrimePart]

/-- For a set `T` of primes, `targetPrimePart T v` is positive. -/
theorem targetPrimePart_pos {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) (v : ℕ) :
    0 < targetPrimePart T v :=
  Finset.prod_pos fun t ht ↦ pow_pos (hT t ht).pos _

/-- For every `T` and `v`, `outsidePrimePart T v` is positive. -/
theorem outsidePrimePart_pos (T : Finset ℕ) (v : ℕ) : 0 < outsidePrimePart T v :=
  Finset.prod_pos fun _ hq ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos _

/-- Target-outside factorization: if `v ≠ 0` and `T ⊆ v.primeFactors`, then
`targetPrimePart T v * outsidePrimePart T v = v`. -/
theorem targetPrimePart_mul_outsidePrimePart {T : Finset ℕ} {v : ℕ} (hv : v ≠ 0)
    (hT : T ⊆ v.primeFactors) :
    targetPrimePart T v * outsidePrimePart T v = v := by
  have hdisj : Disjoint T (v.primeFactors \ T) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1
  rw [targetPrimePart_def, outsidePrimePart_def, ← Finset.prod_union hdisj,
    Finset.union_sdiff_of_subset hT, ← Nat.support_factorization v]
  exact Nat.prod_factorization_pow_eq_self hv

/-- If `T` consists of primes contained in `v.primeFactors` and `v ≠ 0`, then the prime-factor
support of `targetPrimePart T v` is `T`. -/
theorem primeFactors_targetPrimePart {T : Finset ℕ} {v : ℕ} (hTp : ∀ t ∈ T, t.Prime)
    (hT : T ⊆ v.primeFactors) (hv : v ≠ 0) :
    (targetPrimePart T v).primeFactors = T := by
  rw [targetPrimePart_def]
  refine primeFactors_prod_prime_pow hTp fun t ht ↦ ?_
  have h1 : 1 ≤ v.factorization t :=
    (hTp t ht).dvd_iff_one_le_factorization hv |>.mp (Nat.dvd_of_mem_primeFactors (hT ht))
  omega

/-- For `v ≠ 0`, the prime-factor support of `outsidePrimePart T v` is `v.primeFactors \ T`. -/
theorem primeFactors_outsidePrimePart {T : Finset ℕ} {v : ℕ} (hv : v ≠ 0) :
    (outsidePrimePart T v).primeFactors = v.primeFactors \ T := by
  rw [outsidePrimePart_def]
  refine primeFactors_prod_prime_pow
    (fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1) fun q hq ↦ ?_
  have hq_mem : q ∈ v.primeFactors := (Finset.mem_sdiff.mp hq).1
  have h1 : 1 ≤ v.factorization q :=
    (Nat.prime_of_mem_primeFactors hq_mem).dvd_iff_one_le_factorization hv |>.mp
      (Nat.dvd_of_mem_primeFactors hq_mem)
  omega

/-- For a set `T` of primes and `v ≠ 0`, `outsidePrimePart T v` is coprime to `∏ t ∈ T, t`. -/
theorem coprime_outsidePrimePart_prod {T : Finset ℕ} (hTp : ∀ t ∈ T, t.Prime) {v : ℕ}
    (hv : v ≠ 0) :
    Nat.Coprime (outsidePrimePart T v) (∏ t ∈ T, t) := by
  have hprod_pos : 0 < ∏ t ∈ T, t := Finset.prod_pos fun t ht ↦ (hTp t ht).pos
  rw [coprime_iff_disjoint_primeFactors (outsidePrimePart_pos T v) hprod_pos,
    primeFactors_outsidePrimePart hv, Nat.primeFactors_prod hTp]
  exact Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 h2

/-- If `v ≠ 0`, `T ⊆ v.primeFactors`, and `v.primeFactors ≠ T`, then `1 < outsidePrimePart T v`. -/
theorem one_lt_outsidePrimePart {T : Finset ℕ} {v : ℕ} (hv : v ≠ 0)
    (hT : T ⊆ v.primeFactors) (hne : v.primeFactors ≠ T) :
    1 < outsidePrimePart T v := by
  have hsdiff : (v.primeFactors \ T).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub ↦ hne (Finset.Subset.antisymm hsub hT)
  have hz_pos : 0 < outsidePrimePart T v := outsidePrimePart_pos T v
  by_contra! hle
  have hz_eq : outsidePrimePart T v = 1 := by omega
  have hsupp := primeFactors_outsidePrimePart (T := T) hv
  rw [hz_eq, Nat.primeFactors_one] at hsupp
  exact hsdiff.ne_empty hsupp.symm

/-! ### Proper replacement and prime-power sandwich -/

/-- Exponent `j` in the proper replacement `p ^ j * z(v)`, defined as
`Nat.log (T.min' h) (targetPrimePart T v - 1)` when `T` is nonempty and `0` otherwise. -/
noncomputable def properReplacementExp (T : Finset ℕ) (v : ℕ) : ℕ := by
  classical
  exact if h : T.Nonempty then Nat.log (T.min' h) (targetPrimePart T v - 1) else 0

/-- Definitional expansion of `properReplacementExp`. -/
theorem properReplacementExp_def (T : Finset ℕ) (v : ℕ) :
    properReplacementExp T v =
      by
        classical
        exact if h : T.Nonempty then Nat.log (T.min' h) (targetPrimePart T v - 1) else 0 :=
  rfl

/-- Proper replacement exponent over the empty set is `0`. -/
@[simp, grind =]
theorem properReplacementExp_empty (v : ℕ) : properReplacementExp ∅ v = 0 := by
  classical simp [properReplacementExp]

/-- Evaluation of `properReplacementExp` on a nonempty support `T`. -/
@[simp, grind =]
theorem properReplacementExp_of_nonempty {T : Finset ℕ} (hT : T.Nonempty) (v : ℕ) :
    properReplacementExp T v = Nat.log (T.min' hT) (targetPrimePart T v - 1) := by
  classical simp [properReplacementExp, hT]

/-- Proper replacement `w(v) = p ^ j * z(v)` where `p = T.min' h` and
`j = properReplacementExp T v` when `T` is nonempty, and `0` otherwise. -/
noncomputable def properReplacement (T : Finset ℕ) (v : ℕ) : ℕ := by
  classical
  exact if h : T.Nonempty then (T.min' h) ^ (properReplacementExp T v) * outsidePrimePart T v else 0

/-- Definitional expansion of `properReplacement`. -/
theorem properReplacement_def (T : Finset ℕ) (v : ℕ) :
    properReplacement T v =
      by
        classical
        exact if h : T.Nonempty then
          (T.min' h) ^ (properReplacementExp T v) * outsidePrimePart T v
        else 0 :=
  rfl

/-- Proper replacement over the empty set is `0`. -/
@[simp, grind =]
theorem properReplacement_empty (v : ℕ) : properReplacement ∅ v = 0 := by
  classical simp [properReplacement]

/-- Evaluation of `properReplacement` on a nonempty support `T`. -/
@[simp, grind =]
theorem properReplacement_of_nonempty {T : Finset ℕ} (hT : T.Nonempty) (v : ℕ) :
    properReplacement T v = (T.min' hT) ^ (properReplacementExp T v) * outsidePrimePart T v := by
  classical simp [properReplacement, hT]

/-- Prime-power sandwich: if `T` is a set of primes with `2 ≤ T.card` and `T ⊆ v.primeFactors`
for `v ≠ 0`, then for `p = min T` and `j = properReplacementExp T v`, we have `1 ≤ j` and
`p ^ j < targetPrimePart T v < p ^ (j + 1)`. -/
theorem p_pow_sandwich {T : Finset ℕ} {v : ℕ} (hTp : ∀ t ∈ T, t.Prime)
    (hcard : 2 ≤ T.card) (hT : T ⊆ v.primeFactors) (hv : v ≠ 0) :
    1 ≤ properReplacementExp T v ∧
      (T.min' (Finset.card_pos.mp (by omega))) ^ (properReplacementExp T v) <
        targetPrimePart T v ∧
      targetPrimePart T v <
        (T.min' (Finset.card_pos.mp (by omega))) ^ (properReplacementExp T v + 1) := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let p : ℕ := T.min' hTne
  have hp_mem : p ∈ T := Finset.min'_mem T hTne
  have hp_prime : p.Prime := hTp p hp_mem
  have hp_gt1 : 1 < p := hp_prime.one_lt
  have herase : (T.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp_mem]
    omega
  obtain ⟨q, hq⟩ := herase
  rw [Finset.mem_erase] at hq
  rcases hq with ⟨hqp, hqT⟩
  have hq_prime : q.Prime := hTp q hqT
  have hsupp := primeFactors_targetPrimePart hTp hT hv
  have hpq_dvd : p * q ∣ targetPrimePart T v := by
    have hp_dvd : p ∣ targetPrimePart T v :=
      Nat.dvd_of_mem_primeFactors (by rw [hsupp]; exact hp_mem)
    have hq_dvd : q ∣ targetPrimePart T v :=
      Nat.dvd_of_mem_primeFactors (by rw [hsupp]; exact hqT)
    exact ((Nat.coprime_primes hp_prime hq_prime).mpr hqp.symm).mul_dvd_of_dvd_of_dvd
      hp_dvd hq_dvd
  have hmul_le : p * q ≤ targetPrimePart T v :=
    Nat.le_of_dvd (targetPrimePart_pos hTp v) hpq_dvd
  have hp_lt_c : p < targetPrimePart T v := by
    have hq2 : 2 ≤ q := hq_prime.two_le
    nlinarith [hp_prime.two_le]
  have hj_eq : properReplacementExp T v = Nat.log p (targetPrimePart T v - 1) :=
    properReplacementExp_of_nonempty hTne v
  have hj1 : 1 ≤ properReplacementExp T v := by
    rw [hj_eq]
    exact Nat.le_log_of_pow_le hp_gt1 (by simpa using Nat.le_pred_of_lt hp_lt_c)
  have hc_sub_ne : targetPrimePart T v - 1 ≠ 0 := by omega
  have hlow : p ^ properReplacementExp T v < targetPrimePart T v := by
    have hle := Nat.pow_log_le_self p hc_sub_ne
    rw [← hj_eq] at hle
    omega
  have hle_high : targetPrimePart T v ≤ p ^ (properReplacementExp T v + 1) := by
    have hlt := Nat.lt_pow_succ_log_self hp_gt1 (targetPrimePart T v - 1)
    rw [← hj_eq, Nat.succ_eq_add_one] at hlt
    omega
  have hne_high : targetPrimePart T v ≠ p ^ (properReplacementExp T v + 1) := by
    intro heq
    have hsupp1 : (targetPrimePart T v).primeFactors = T :=
      primeFactors_targetPrimePart hTp hT hv
    have hsupp2 : (p ^ (properReplacementExp T v + 1)).primeFactors = {p} :=
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp_prime
    have hT_eq : T = {p} := hsupp1.symm.trans (heq ▸ hsupp2)
    have hcard1 : T.card = 1 := by simp [hT_eq]
    omega
  exact ⟨hj1, hlow, lt_of_le_of_ne hle_high hne_high⟩

/-- Prime-factor support of `properReplacement T v` is `insert (min T) (v.primeFactors \ T)`. -/
theorem primeFactors_properReplacement {T : Finset ℕ} {v : ℕ} (hTp : ∀ t ∈ T, t.Prime)
    (hcard : 2 ≤ T.card) (hT : T ⊆ v.primeFactors) (hv : v ≠ 0)
    (hne : v.primeFactors ≠ T) :
    (properReplacement T v).primeFactors =
      insert (T.min' (Finset.card_pos.mp (by omega))) (v.primeFactors \ T) := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let p : ℕ := T.min' hTne
  have hp_prime : p.Prime := hTp p (Finset.min'_mem T hTne)
  obtain ⟨hj1, _⟩ := p_pow_sandwich hTp hcard hT hv
  have hz1 : 1 < outsidePrimePart T v := one_lt_outsidePrimePart hv hT hne
  rw [properReplacement_of_nonempty hTne v,
    Nat.primeFactors_mul (pow_ne_zero _ hp_prime.ne_zero) (by omega),
    Nat.primeFactors_prime_pow (by omega) hp_prime,
    primeFactors_outsidePrimePart hv, Finset.singleton_union]

/-- Under `IsAllowedSupport K T`, `2 ≤ T.card`, `T ⊆ v.primeFactors`, `v.primeFactors.card ≤ K`,
`v ≠ 0`, and `v.primeFactors ≠ T`, `properReplacement T v` lies in `allowedRankSet K`. -/
theorem properReplacement_mem_allowedRankSet {K : ℕ} {T : Finset ℕ} {v : ℕ}
    (hT_supp : IsAllowedSupport K T) (hcard : 2 ≤ T.card) (hT : T ⊆ v.primeFactors)
    (hv_card : v.primeFactors.card ≤ K) (hv : v ≠ 0) (hne : v.primeFactors ≠ T) :
    properReplacement T v ∈ allowedRankSet K := by
  have hTp : ∀ t ∈ T, t.Prime := (isAllowedSupport_iff.mp hT_supp).1
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let p : ℕ := T.min' hTne
  have hp_mem : p ∈ T := Finset.min'_mem T hTne
  have hp_prime : p.Prime := hTp p hp_mem
  have hw_pos : 1 ≤ properReplacement T v := by
    rw [properReplacement_of_nonempty hTne v]
    exact Nat.mul_pos (pow_pos hp_prime.pos _) (outsidePrimePart_pos T v)
  have hw_supp := primeFactors_properReplacement hTp hcard hT hv hne
  have hp_not_sdiff : p ∉ v.primeFactors \ T := fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hp_mem
  have hsdiff_ne : (v.primeFactors \ T).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub ↦ hne (Finset.Subset.antisymm hsub hT)
  have hcard_eq : (properReplacement T v).primeFactors.card = (v.primeFactors \ T).card + 1 := by
    rw [hw_supp, Finset.card_insert_of_notMem hp_not_sdiff]
  have hsdiff_card : (v.primeFactors \ T).card = v.primeFactors.card - T.card :=
    Finset.card_sdiff_of_subset hT
  have hT_le_v : T.card ≤ v.primeFactors.card := Finset.card_le_card hT
  refine mem_allowedRankSet.mpr ⟨hw_pos, ?_, ?_⟩
  · rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hcard_eq]
    have hpos : 0 < (v.primeFactors \ T).card := Finset.card_pos.mpr hsdiff_ne
    omega
  · rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hcard_eq, hsdiff_card]
    omega

/-- Under `∀ t ∈ T, t.Prime`, `2 ≤ T.card`, `T ⊆ v.primeFactors`, `v ≠ 0`, and
`v.primeFactors ≠ T`, `properReplacement T v` meets `T` without containing all of `T`. -/
theorem properReplacement_isProper {T : Finset ℕ} {v : ℕ} (hTp : ∀ t ∈ T, t.Prime)
    (hcard : 2 ≤ T.card) (hT : T ⊆ v.primeFactors) (hv : v ≠ 0)
    (hne : v.primeFactors ≠ T) :
    ((properReplacement T v).primeFactors ∩ T).Nonempty ∧
      ¬ T ⊆ (properReplacement T v).primeFactors := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let p : ℕ := T.min' hTne
  have hp_mem : p ∈ T := Finset.min'_mem T hTne
  have hw_supp := primeFactors_properReplacement hTp hcard hT hv hne
  refine ⟨⟨p, Finset.mem_inter.mpr ⟨hw_supp ▸ Finset.mem_insert_self p _, hp_mem⟩⟩, ?_⟩
  intro hsub
  have hT_sub_sing : T ⊆ {p} := by
    intro t ht
    have ht_w : t ∈ insert p (v.primeFactors \ T) := hw_supp ▸ hsub ht
    rcases Finset.mem_insert.mp ht_w with rfl | ht_sdiff
    · exact Finset.mem_singleton_self p
    · exact absurd ht (Finset.mem_sdiff.mp ht_sdiff).2
  have hcard_le : T.card ≤ 1 := by
    simpa using Finset.card_le_card hT_sub_sing
  omega

/-! ### Near-height proper replacement -/

/-- Near-height proper replacement: for every `T`-full tail term `v = enotsWolleyCapped K n` with
`n > n₀`, its proper replacement `w = properReplacement T v` was selected at an earlier index
`i < n` as a `T`-proper term, and satisfies `w < v < (min T) * w`. -/
theorem properReplacement_lt_index_and_sandwich {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : IsAllowedSupport K T) {n₀ n : ℕ} (hcut : IsTailCutoff K T n₀) (hn : n₀ < n)
    (hfull : IsFullTerm K T n) :
    (∃ i < n, enotsWolleyCapped K i = properReplacement T (enotsWolleyCapped K n) ∧
      IsProperTerm K T i) ∧
      properReplacement T (enotsWolleyCapped K n) < enotsWolleyCapped K n ∧
      enotsWolleyCapped K n <
        T.min' (Finset.card_pos.mp (by have := (isAllowedSupport_iff.mp hT).2.1; omega)) *
          properReplacement T (enotsWolleyCapped K n) := by
  rcases isAllowedSupport_iff.mp hT with ⟨hTp, hcard, _⟩
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let p : ℕ := T.min' hTne
  have hp_mem : p ∈ T := Finset.min'_mem T hTne
  have hn₀2 : 2 ≤ n₀ := (isTailCutoff_iff.mp hcut).1
  have hn2 : 2 ≤ n := by omega
  let v : ℕ := enotsWolleyCapped K n
  let w : ℕ := properReplacement T v
  have hv_pos : 0 < v := enotsWolleyCapped_pos hK n
  have hv_ne : v ≠ 0 := hv_pos.ne'
  have hv_card : v.primeFactors.card ≤ K := primeFactors_enotsWolleyCapped_card_le hK n
  have hT_sub : T ⊆ v.primeFactors := isFullTerm_iff.mp hfull
  have hv_neT : v.primeFactors ≠ T :=
    (isFullReturnCutoff_iff.mp (isTailCutoff_iff.mp hcut).2.1).1 n hn
  obtain ⟨_, hpow_lt, hc_lt_pow⟩ := p_pow_sandwich hTp hcard hT_sub hv_ne
  have hz_pos : 0 < outsidePrimePart T v := outsidePrimePart_pos T v
  have hfac : targetPrimePart T v * outsidePrimePart T v = v :=
    targetPrimePart_mul_outsidePrimePart hv_ne hT_sub
  have hw_eq : w = p ^ properReplacementExp T v * outsidePrimePart T v :=
    properReplacement_of_nonempty hTne v
  have hw_lt_v : w < v := by
    calc w = p ^ properReplacementExp T v * outsidePrimePart T v := hw_eq
      _ < targetPrimePart T v * outsidePrimePart T v :=
        Nat.mul_lt_mul_of_pos_right hpow_lt hz_pos
      _ = v := hfac
  have hv_lt_pw : v < p * w := by
    calc v = targetPrimePart T v * outsidePrimePart T v := hfac.symm
      _ < p ^ (properReplacementExp T v + 1) * outsidePrimePart T v :=
        Nat.mul_lt_mul_of_pos_right hc_lt_pow hz_pos
      _ = p * (p ^ properReplacementExp T v * outsidePrimePart T v) := by
        rw [pow_succ', mul_assoc]
      _ = p * w := by rw [hw_eq]
  have hw_supp : w.primeFactors = insert p (v.primeFactors \ T) :=
    primeFactors_properReplacement hTp hcard hT_sub hv_ne hv_neT
  have hw_sub_v : w.primeFactors ⊆ v.primeFactors := by
    rw [hw_supp]
    exact Finset.insert_subset_iff.mpr ⟨hT_sub hp_mem, Finset.sdiff_subset⟩
  have hw_rank : w ∈ allowedRankSet K :=
    properReplacement_mem_allowedRankSet hT hcard hT_sub hv_card hv_ne hv_neT
  have hv_adm :=
    isLocallyAdmissibleSupport_iff.mp
      (isLocallyAdmissibleAt_iff.mp (isLocallyAdmissibleAt_enotsWolleyCapped hK hn2))
  have hw_adm : IsLocallyAdmissibleAt K n w.primeFactors := by
    refine isLocallyAdmissibleAt_iff.mpr (isLocallyAdmissibleSupport_iff.mpr
      ⟨isAllowedSupport_primeFactors_of_mem_allowedRankSet hw_rank, ?_,
        Finset.disjoint_of_subset_left hw_sub_v hv_adm.2.2.1, ?_⟩)
    · by_cases hfree : IsFreeTerm K T (n - 1)
      · obtain ⟨r, hr⟩ := hv_adm.2.1
        rw [Finset.mem_inter] at hr
        have hr_not_T : r ∉ T := Finset.disjoint_left.mp (isFreeTerm_iff.mp hfree) hr.2
        refine ⟨r, Finset.mem_inter.mpr ⟨?_, hr.2⟩⟩
        rw [hw_supp]
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hr.1, hr_not_T⟩)
      · have hnonfree : IsNonfreeTerm K T (n - 1) :=
          isNonfreeTerm_iff_not_isFreeTerm.mpr hfree
        have hfull1 : IsFullTerm K T (n - 1) :=
          isFullTerm_pred_of_isNonfreeTerm hK hTne hcut hn hfull hnonfree
        refine ⟨p, Finset.mem_inter.mpr ⟨?_, (isFullTerm_iff.mp hfull1) hp_mem⟩⟩
        rw [hw_supp]
        exact Finset.mem_insert_self p _
    · by_cases hfree : IsFreeTerm K T (n - 1)
      · have hp_not_prev : p ∉ (enotsWolleyCapped K (n - 1)).primeFactors :=
          Finset.disjoint_right.mp (isFreeTerm_iff.mp hfree) hp_mem
        refine ⟨p, Finset.mem_sdiff.mpr ⟨?_, hp_not_prev⟩⟩
        rw [hw_supp]
        exact Finset.mem_insert_self p _
      · have hnonfree : IsNonfreeTerm K T (n - 1) :=
          isNonfreeTerm_iff_not_isFreeTerm.mpr hfree
        have hfull1 : IsFullTerm K T (n - 1) :=
          isFullTerm_pred_of_isNonfreeTerm hK hTne hcut hn hfull hnonfree
        obtain ⟨q, hq⟩ := hv_adm.2.2.2
        rw [Finset.mem_sdiff] at hq
        have hq_not_T : q ∉ T := fun hqT ↦ hq.2 ((isFullTerm_iff.mp hfull1) hqT)
        refine ⟨q, Finset.mem_sdiff.mpr ⟨?_, hq.2⟩⟩
        rw [hw_supp]
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hq.1, hq_not_T⟩)
  obtain ⟨i, hin, hi_eq⟩ := exists_lt_eq_of_lt_enotsWolleyCapped hK hn2 hw_lt_v hw_rank hw_adm
  have hi_prop : IsProperTerm K T i := by
    rw [isProperTerm_iff, hi_eq]
    exact properReplacement_isProper hTp hcard hT_sub hv_ne hv_neT
  exact ⟨⟨i, hin, hi_eq, hi_prop⟩, hw_lt_v, hv_lt_pw⟩

/-- Real-cast near-height sandwich for `properReplacement`: for every `T`-full tail term
`v = enotsWolleyCapped K n` with `n > n₀`, its replacement `w = properReplacement T v` satisfies
`(v : ℝ) / (min T : ℝ) < (w : ℝ) < (v : ℝ)`. -/
theorem properReplacement_real_sandwich {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : IsAllowedSupport K T) {n₀ n : ℕ} (hcut : IsTailCutoff K T n₀) (hn : n₀ < n)
    (hfull : IsFullTerm K T n) :
    (enotsWolleyCapped K n : ℝ) /
        (T.min' (Finset.card_pos.mp (by have := (isAllowedSupport_iff.mp hT).2.1; omega)) : ℝ) <
      (properReplacement T (enotsWolleyCapped K n) : ℝ) ∧
      (properReplacement T (enotsWolleyCapped K n) : ℝ) < (enotsWolleyCapped K n : ℝ) := by
  obtain ⟨_, hw_lt, hv_lt⟩ := properReplacement_lt_index_and_sandwich hK hT hcut hn hfull
  have hTne : T.Nonempty := Finset.card_pos.mp (by have := (isAllowedSupport_iff.mp hT).2.1; omega)
  have hp_pos :
      (0 : ℝ) < (T.min' hTne : ℝ) := by
    exact_mod_cast ((isAllowedSupport_iff.mp hT).1 _ (Finset.min'_mem T hTne)).pos
  refine ⟨(div_lt_iff₀ hp_pos).mpr ?_, by exact_mod_cast hw_lt⟩
  rw [mul_comm]
  exact_mod_cast hv_lt

/-! ### Running proper maximum, numerical envelope, and full population -/

/-- Running maximum `H(N)` of `enotsWolleyCapped K n` over all `T`-proper indices `n ≤ N`. -/
noncomputable def runningProperMax (K : ℕ) (T : Finset ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (fun n ↦ IsProperTerm K T n)).sup (enotsWolleyCapped K)

/-- Definitional expansion of `runningProperMax`. -/
theorem runningProperMax_def (K : ℕ) (T : Finset ℕ) (N : ℕ) :
    runningProperMax K T N =
      by
        classical
        exact ((Finset.range (N + 1)).filter (fun n ↦ IsProperTerm K T n)).sup
          (enotsWolleyCapped K) :=
  rfl

/-- Any `T`-proper term at index `n ≤ N` is bounded above by `runningProperMax K T N`. -/
theorem le_runningProperMax_of_isProperTerm {K N n : ℕ} {T : Finset ℕ} (hn : n ≤ N)
    (hprop : IsProperTerm K T n) :
    enotsWolleyCapped K n ≤ runningProperMax K T N := by
  classical
  rw [runningProperMax_def]
  exact Finset.le_sup (f := enotsWolleyCapped K)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprop⟩)

/-- Monotonicity of `runningProperMax K T` in the index horizon `N`. -/
theorem runningProperMax_mono {K M N : ℕ} {T : Finset ℕ} (hMN : M ≤ N) :
    runningProperMax K T M ≤ runningProperMax K T N := by
  classical
  rw [runningProperMax_def, runningProperMax_def]
  refine Finset.sup_mono ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨by omega, hi.2⟩

/-- At a `T`-proper record index `N`, `runningProperMax K T N` equals `enotsWolleyCapped K N`. -/
theorem runningProperMax_eq_of_isProper_record {K N : ℕ} {T : Finset ℕ}
    (hprop : IsProperTerm K T N)
    (hrec : ∀ i < N, IsProperTerm K T i → enotsWolleyCapped K i < enotsWolleyCapped K N) :
    runningProperMax K T N = enotsWolleyCapped K N := by
  classical
  refine le_antisymm ?_ (le_runningProperMax_of_isProperTerm le_rfl hprop)
  rw [runningProperMax_def]
  refine Finset.sup_le fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi.1) with hlt | rfl
  · exact (hrec i hlt hi.2).le
  · exact le_rfl

/-- Common numerical envelope: every `T`-full term `enotsWolleyCapped K n` with `n₀ < n ≤ N`
satisfies `enotsWolleyCapped K n < (min T) * runningProperMax K T N`. -/
theorem fullTerm_lt_min_mul_runningProperMax {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : IsAllowedSupport K T) {n₀ n N : ℕ} (hcut : IsTailCutoff K T n₀) (hn : n₀ < n)
    (hnN : n ≤ N) (hfull : IsFullTerm K T n) :
    enotsWolleyCapped K n <
      T.min' (Finset.card_pos.mp (by have := (isAllowedSupport_iff.mp hT).2.1; omega)) *
        runningProperMax K T N := by
  obtain ⟨⟨i, hin, hi_eq, hi_prop⟩, _, hv_lt⟩ :=
    properReplacement_lt_index_and_sandwich hK hT hcut hn hfull
  have hTne : T.Nonempty := Finset.card_pos.mp (by have := (isAllowedSupport_iff.mp hT).2.1; omega)
  have hi_le : enotsWolleyCapped K i ≤ runningProperMax K T N :=
    le_runningProperMax_of_isProperTerm (by omega) hi_prop
  calc enotsWolleyCapped K n
      < T.min' hTne * properReplacement T (enotsWolleyCapped K n) := hv_lt
    _ = T.min' hTne * enotsWolleyCapped K i := by rw [hi_eq]
    _ ≤ T.min' hTne * runningProperMax K T N := Nat.mul_le_mul_left _ hi_le

/-- Number of positive integers `m < X` whose prime support contains `T` and has cardinality at
most `K` (`\mathcal{M}_{K,T}(X)`). -/
noncomputable def fullPopulation (K : ℕ) (T : Finset ℕ) (X : ℝ) : ℕ :=
  ((Finset.Ico 1 ⌈X⌉₊).filter
    (fun m ↦ T ⊆ m.primeFactors ∧ ArithmeticFunction.cardDistinctFactors m ≤ K)).card

/-- Definitional expansion of `fullPopulation`. -/
theorem fullPopulation_def (K : ℕ) (T : Finset ℕ) (X : ℝ) :
    fullPopulation K T X =
      ((Finset.Ico 1 ⌈X⌉₊).filter
        (fun m ↦ T ⊆ m.primeFactors ∧ ArithmeticFunction.cardDistinctFactors m ≤ K)).card :=
  rfl

/-- Membership characterization for the finite set defining `fullPopulation K T X`. -/
theorem mem_fullPopulation_filter_iff {K : ℕ} {T : Finset ℕ} {X : ℝ} {m : ℕ} :
    m ∈ (Finset.Ico 1 ⌈X⌉₊).filter
        (fun m ↦ T ⊆ m.primeFactors ∧ ArithmeticFunction.cardDistinctFactors m ≤ K) ↔
      1 ≤ m ∧ (m : ℝ) < X ∧ T ⊆ m.primeFactors ∧
        ArithmeticFunction.cardDistinctFactors m ≤ K := by
  simp [Finset.mem_filter, Finset.mem_Ico, Nat.lt_ceil, and_assoc]

/-- When `X ≤ 1`, `fullPopulation K T X = 0`. -/
@[simp, grind =]
theorem fullPopulation_le_one {K : ℕ} {T : Finset ℕ} {X : ℝ} (hX : X ≤ 1) :
    fullPopulation K T X = 0 := by
  rw [fullPopulation_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
  have hm_lt : (m : ℝ) < X := Nat.lt_ceil.mp (Finset.mem_Ico.mp hm).2
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  linarith

/-- Monotonicity of `fullPopulation K T` in the threshold `X`. -/
theorem fullPopulation_mono {K : ℕ} {T : Finset ℕ} {X Y : ℝ} (hXY : X ≤ Y) :
    fullPopulation K T X ≤ fullPopulation K T Y := by
  rw [fullPopulation_def, fullPopulation_def]
  refine Finset.card_le_card fun m hm ↦ ?_
  rw [mem_fullPopulation_filter_iff] at hm ⊢
  exact ⟨hm.1, lt_of_lt_of_le hm.2.1 hXY, hm.2.2⟩

/-- Full count envelope: for `K ≥ 2`, an allowed support `T`, and a tail cutoff `n₀`, the number
of `T`-full terms in `(n₀, N]` is at most
`fullPopulation K T ((min T : ℝ) * runningProperMax K T N)`. -/
theorem fullTailCount_le_fullPopulation {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : IsAllowedSupport K T) {n₀ N : ℕ} (hcut : IsTailCutoff K T n₀) :
    fullTailCount K T n₀ N ≤
      fullPopulation K T
        ((T.min' (Finset.card_pos.mp (by have := (isAllowedSupport_iff.mp hT).2.1; omega)) : ℝ) *
          (runningProperMax K T N : ℝ)) := by
  classical
  rw [fullTailCount_def, fullPopulation_def]
  refine Finset.card_le_card_of_injOn (enotsWolleyCapped K) ?_
    (injective_enotsWolleyCapped hK).injOn
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn
  obtain ⟨⟨hn₀, hnN⟩, hfull⟩ := hn
  rw [Finset.mem_coe, mem_fullPopulation_filter_iff]
  refine ⟨enotsWolleyCapped_pos hK n, ?_, isFullTerm_iff.mp hfull, ?_⟩
  · exact_mod_cast fullTerm_lt_min_mul_runningProperMax hK hT hcut hn₀ hnN hfull
  · rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    exact primeFactors_enotsWolleyCapped_card_le hK n

/-! ### Unbounded proper terms and proper records after a tail cutoff -/

/-- For `K ≥ 2`, an allowed support `T`, and a tail cutoff `n₀`, the values of `T`-proper terms
occurring after `n₀` are unbounded. -/
theorem unbounded_properTerms {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ} (hT : IsAllowedSupport K T)
    {n₀ : ℕ} (hcut : IsTailCutoff K T n₀) :
    ∀ B : ℕ, ∃ n, n₀ < n ∧ IsProperTerm K T n ∧ B < enotsWolleyCapped K n := by
  intro B
  have hTne : T.Nonempty := Finset.card_pos.mp (by have := (isAllowedSupport_iff.mp hT).2.1; omega)
  let p : ℕ := T.min' hTne
  let M₀ : ℕ := (Finset.range (n₀ + 1)).sup (enotsWolleyCapped K)
  let B' : ℕ := max B M₀
  let S_full : Set ℕ := {m : ℕ | n₀ < m ∧ IsFullTerm K T m}
  have hex_full : ∃ m ∈ S_full, p * B' < enotsWolleyCapped K m := by
    by_contra! hle
    have himg_inf : (enotsWolleyCapped K '' S_full).Infinite :=
      (infinite_fullTerms_tail hK hT hcut).image (injective_enotsWolleyCapped hK).injOn
    have himg_sub : enotsWolleyCapped K '' S_full ⊆ Set.Iic (p * B') := by
      rintro _ ⟨m, hm, rfl⟩
      exact hle m hm
    exact himg_inf ((Set.finite_Iic (p * B')).subset himg_sub)
  obtain ⟨m, ⟨hm_gt, hm_full⟩, hm_large⟩ := hex_full
  obtain ⟨⟨i, _, hi_eq, hi_prop⟩, _, hm_lt⟩ :=
    properReplacement_lt_index_and_sandwich hK hT hcut hm_gt hm_full
  have hi_gt_B' : B' < enotsWolleyCapped K i := by
    have hpB'_lt : p * B' < p * enotsWolleyCapped K i := by
      calc p * B' < enotsWolleyCapped K m := hm_large
        _ < p * properReplacement T (enotsWolleyCapped K m) := hm_lt
        _ = p * enotsWolleyCapped K i := by rw [hi_eq]
    exact Nat.lt_of_mul_lt_mul_left hpB'_lt
  have hi_gt_n₀ : n₀ < i := by
    by_contra! hi_le
    have hi_le_M₀ : enotsWolleyCapped K i ≤ M₀ :=
      Finset.le_sup (f := enotsWolleyCapped K) (Finset.mem_range.mpr (by omega))
    omega
  exact ⟨i, hi_gt_n₀, hi_prop, by omega⟩

/-- For `K ≥ 2`, an allowed support `T`, and a tail cutoff `n₀`, there exist arbitrarily large
global proper-value records at indices `n > n₀`. -/
theorem exists_proper_record_gt {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ} (hT : IsAllowedSupport K T)
    {n₀ : ℕ} (hcut : IsTailCutoff K T n₀) :
    ∀ B : ℕ, ∃ n, n₀ < n ∧ IsProperTerm K T n ∧ B < enotsWolleyCapped K n ∧
      ∀ i < n, IsProperTerm K T i → enotsWolleyCapped K i < enotsWolleyCapped K n := by
  classical
  intro B
  let M₀ : ℕ := (Finset.range (n₀ + 1)).sup (enotsWolleyCapped K)
  let X : ℕ := max B M₀
  have hex : ∃ m, IsProperTerm K T m ∧ X < enotsWolleyCapped K m := by
    obtain ⟨m, _, hm_prop, hm_gt⟩ := unbounded_properTerms hK hT hcut X
    exact ⟨m, hm_prop, hm_gt⟩
  let n : ℕ := Nat.find hex
  obtain ⟨hn_prop, hn_gt⟩ := Nat.find_spec hex
  change IsProperTerm K T n at hn_prop
  change X < enotsWolleyCapped K n at hn_gt
  have hn_gt_n₀ : n₀ < n := by
    by_contra! hn_le
    have hn_le_M₀ : enotsWolleyCapped K n ≤ M₀ :=
      Finset.le_sup (f := enotsWolleyCapped K) (Finset.mem_range.mpr (by omega))
    have hM₀_le_X : M₀ ≤ X := le_max_right B M₀
    omega
  have hB_lt : B < enotsWolleyCapped K n := lt_of_le_of_lt (le_max_left B M₀) hn_gt
  refine ⟨n, hn_gt_n₀, hn_prop, hB_lt, fun i hi hi_prop ↦ ?_⟩
  have hnot : ¬ (IsProperTerm K T i ∧ X < enotsWolleyCapped K i) := Nat.find_min hex hi
  have hi_le_X : enotsWolleyCapped K i ≤ X := by
    by_contra! hgt
    exact hnot ⟨hi_prop, hgt⟩
  exact lt_of_le_of_lt hi_le_X hn_gt

end EnotsWolley
