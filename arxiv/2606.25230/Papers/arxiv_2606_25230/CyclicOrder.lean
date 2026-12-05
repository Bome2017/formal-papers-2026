module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Classifying Groups of
   Certain Orders", arXiv:2606.25230 (v1), https://arxiv.org/abs/2606.25230. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25230.Basic
public import Papers.arxiv_2606_25230.SemidirectProduct
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Classification of Cyclic Group Orders (`gcd(n, φ(n)) = 1`)

This module formalizes Sections 3–5 of `groups.tex`
(`arXiv:2606.25230v1`), establishing the necessary and sufficient condition
`Nat.Coprime n (Nat.totient n)` for a positive integer `n` to admit a unique group of order `n`
up to isomorphism (`Group.numGroups n = 1`), proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25230.coprime_totient_iff_squarefree_and_not_dvd_sub_one`: arithmetic
  equivalence `Nat.Coprime n (Nat.totient n) ↔ Squarefree n ∧ ∀ p, q ∈ n.primeFactors, p ≠ q →
  ¬ (p ∣ q - 1)` (Lemma 2).
- `Papers.arxiv_2606_25230.coprime_totient_of_numGroups_eq_one`: necessity
  `Group.numGroups n = 1 → Nat.Coprime n (Nat.totient n)` (Proposition 6).
- `Papers.arxiv_2606_25230.isSolvable_of_squarefree_card`: solvability of every group of
  squarefree order (Proposition 7).
- `Papers.arxiv_2606_25230.erratum_sylow_divisor_lt_counterexample`,
  `Papers.arxiv_2606_25230.sylow_unique_of_greatest_prime_dvd_squarefree`: arithmetic
  counterexample to the intermediate Sylow divisor bound in Proposition 7 together with a
  rigorous proof that the Sylow subgroup for the largest prime factor is nonetheless unique.
- `Papers.arxiv_2606_25230.exists_normal_subgroup_prime_index_of_squarefree_card`: existence of a
  normal subgroup of prime index in any nontrivial group of squarefree order (Proposition 8).
- `Papers.arxiv_2606_25230.forall_mulEquiv_zmod_iff_coprime_totient`,
  `Papers.arxiv_2606_25230.numGroups_eq_one_iff_coprime_totient`: full classification
  `Group.numGroups n = 1 ↔ Nat.Coprime n (Nat.totient n)` (Theorem 3.1).
- `Papers.arxiv_2606_25230.oeisA003277Prefix`,
  `Papers.arxiv_2606_25230.numGroups_eq_one_oeis_A003277`: verification of `Group.numGroups n = 1`
  across all 61 listed initial terms of OEIS A003277.

## Source correspondence

- `groups.tex` Section 3 (`\section{The Main Theorem}`,
  lines 387–415): Lemma 2, Proposition 6, and statement of Theorem 3.1.
- `groups.tex` Section 4 (`\section{Groups of Squarefree Order}`,
  lines 417–471): Proposition 7 and Proposition 8.
- `groups.tex` Section 5 (`\section{Proof of Theorem 3.1.}`,
  lines 473–507): inductive proof of Theorem 3.1 and OEIS A003277 table.

## Formalization notes

- Section 4, proof of Proposition 7 (`groups.tex`, lines 436–437) deduces `n_{p_k} < p_k` solely
  from `n_{p_k} ∣ p_1 ⋯ p_{k-1}` and every prime divisor of `n_{p_k}` being strictly less than
  `p_k`. For `n = 30 = 2 * 3 * 5` and `p_k = 5`, the divisor `d = 6 ∣ 2 * 3` has all prime
  factors `< 5` and satisfies `6 ≡ 1 [MOD 5]`, yet `¬ (6 < 5)`
  (`erratum_sylow_divisor_lt_counterexample`). Both the uniqueness of the Sylow `p_max`-subgroup
  (`sylow_unique_of_greatest_prime_dvd_squarefree`) and the solvability conclusion of
  Proposition 7 (`isSolvable_of_squarefree_card`) remain true.
-/

public section

universe u

namespace Papers.arxiv_2606_25230

/-! ### Section 3: Totient Coprimality Criterion (`Lemma 2` and `Proposition 6`) -/

/-- A squarefree natural number equals the product of its prime factors. -/
private lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    ∏ q ∈ n.primeFactors, q = n := by
  have hn : n ≠ 0 := hsq.ne_zero
  calc
    ∏ q ∈ n.primeFactors, q = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [Nat.mem_primeFactors] at hq
      have hpos : 1 ≤ n.factorization q := hq.1.factorization_pos_of_dvd hn hq.2.1
      have hle : n.factorization q ≤ 1 := by
        by_contra hgt
        have h2 : q ^ 2 ∣ n := (hq.1.pow_dvd_iff_le_factorization hn).mpr (by omega)
        rw [sq] at h2
        exact hq.1.ne_one (Nat.isUnit_iff.mp (hsq q h2))
      have heq1 : n.factorization q = 1 := by omega
      rw [heq1, pow_one]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/-- For a squarefree natural number `n`, Euler's totient `Nat.totient n` equals the product of
`q - 1` over all prime factors `q` of `n`. -/
theorem totient_eq_prod_primeFactors_sub_one_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    Nat.totient n = ∏ q ∈ n.primeFactors, (q - 1) := by
  have hn : n ≠ 0 := hsq.ne_zero
  have hmul : Nat.totient n * ∏ q ∈ n.primeFactors, q = n * ∏ q ∈ n.primeFactors, (q - 1) :=
    Nat.totient_mul_prod_primeFactors n
  rw [prod_primeFactors_eq_of_squarefree hsq, mul_comm (Nat.totient n) n] at hmul
  exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hn) hmul

/-- If a prime square `p ^ 2` divides `n`, then `n` and `Nat.totient n` are not coprime. -/
private lemma not_coprime_totient_of_prime_sq_dvd {n p : ℕ} (hp : p.Prime) (hdvd : p ^ 2 ∣ n) :
    ¬ Nat.Coprime n (Nat.totient n) := by
  intro hcop
  have hp_dvd_n : p ∣ n := dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hdvd
  have htot_dvd : Nat.totient (p ^ 2) ∣ Nat.totient n := Nat.totient_dvd_of_dvd hdvd
  have htot_sq : Nat.totient (p ^ 2) = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by norm_num : 0 < 2)]
    ring
  have hp_dvd_tot : p ∣ Nat.totient n := by
    rw [htot_sq] at htot_dvd
    exact dvd_trans (dvd_mul_right p (p - 1)) htot_dvd
  have hp_dvd_one : p ∣ 1 := Nat.dvd_gcd hp_dvd_n hp_dvd_tot |> fun h ↦ hcop.gcd_eq_one ▸ h
  exact hp.not_dvd_one hp_dvd_one

/-- If primes `p` and `q` divide `n` and `p ∣ q - 1`, then `n` and `Nat.totient n` are not
coprime. -/
private lemma not_coprime_totient_of_prime_dvd_sub_one {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_dvd : p ∣ n) (hq_dvd : q ∣ n) (hdvd : p ∣ q - 1) :
    ¬ Nat.Coprime n (Nat.totient n) := by
  intro hcop
  have htot_q : Nat.totient q = q - 1 := Nat.totient_prime hq
  have hp_dvd_tot : p ∣ Nat.totient n := by
    have h1 : p ∣ Nat.totient q := htot_q ▸ hdvd
    exact dvd_trans h1 (Nat.totient_dvd_of_dvd hq_dvd)
  have hp_dvd_one : p ∣ 1 := Nat.dvd_gcd hp_dvd hp_dvd_tot |> fun h ↦ hcop.gcd_eq_one ▸ h
  exact hp.not_dvd_one hp_dvd_one

/-- If a prime `p` divides a finite product of natural numbers, it divides at least one factor. -/
private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- **Lemma 2** (`groups.tex`, lines 391–400): for a natural number `n`,
`Nat.Coprime n (Nat.totient n)` holds if and only if `n` is squarefree and no prime factor `p` of
`n` divides `q - 1` for another prime factor `q` of `n`. -/
theorem coprime_totient_iff_squarefree_and_not_dvd_sub_one (n : ℕ) :
    Nat.Coprime n (Nat.totient n) ↔
      Squarefree n ∧ ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → ¬ (p ∣ q - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · constructor
    · intro hcop
      refine ⟨?_, ?_⟩
      · rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hpp
        rw [← sq] at hpp
        exact not_coprime_totient_of_prime_sq_dvd hp hpp hcop
      · intro p hp_mem q hq_mem _ hdvd
        rw [Nat.mem_primeFactors] at hp_mem hq_mem
        exact not_coprime_totient_of_prime_dvd_sub_one hp_mem.1 hq_mem.1 hp_mem.2.1 hq_mem.2.1
          hdvd hcop
    · rintro ⟨hsq, hndvd⟩
      refine Nat.coprime_of_dvd fun p hp hp_n hp_tot ↦ ?_
      rw [totient_eq_prod_primeFactors_sub_one_of_squarefree hsq] at hp_tot
      obtain ⟨q, hq_mem, hp_q1⟩ := prime_dvd_finset_prod hp n.primeFactors (fun q ↦ q - 1) hp_tot
      have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_n, hn⟩
      have hpq : p ≠ q := by
        rintro rfl
        have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
        have hle : p ≤ p - 1 := Nat.le_of_dvd hp1_pos hp_q1
        omega
      exact hndvd p hp_mem q hq_mem hpq hp_q1

/-- **Proposition 6** (`groups.tex`, lines 404–406): if there is a unique group of order `n` up
to isomorphism, then `Nat.Coprime n (Nat.totient n)`. -/
theorem coprime_totient_of_numGroups_eq_one {n : ℕ} (h : Group.numGroups n = 1) :
    Nat.Coprime n (Nat.totient n) := by
  have hsq : Squarefree n := squarefree_of_numGroups_eq_one h
  have hn : n ≠ 0 := hsq.ne_zero
  rw [coprime_totient_iff_squarefree_and_not_dvd_sub_one n]
  refine ⟨hsq, fun p hp_mem q hq_mem _ hdvd ↦ ?_⟩
  rw [Nat.mem_primeFactors] at hp_mem hq_mem
  have hgt := one_lt_numGroups_of_squarefree_dvd_sub_one hsq hp_mem.1 hq_mem.1
    hp_mem.2.1 hq_mem.2.1 hdvd
  omega

/-! ### Section 4: Groups of Squarefree Order (`Propositions 7–8` and `Erratum 3`) -/

/-- **Proposition 7** (`groups.tex`, lines 421–423): every group of squarefree order is
solvable. -/
theorem isSolvable_of_squarefree_card {G : Type*} [Group G] (hsq : Squarefree (Nat.card G)) :
    Group.IsSolvable G := by
  have : Finite G := Nat.finite_of_card_ne_zero hsq.ne_zero
  have : IsZGroup G := IsZGroup.of_squarefree hsq
  infer_instance

/-- Every finite commutative group `A` whose order is divisible by a prime `p` possesses a
subgroup of index `p`. -/
private lemma exists_subgroup_index_of_prime_dvd_card {p : ℕ} (hp : p.Prime) :
    ∀ (m : ℕ) (A : Type*) [CommGroup A] [Finite A],
      Nat.card A = m → p ∣ m → ∃ K : Subgroup A, K.index = p := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A _ _ hcard hdvd
    by_cases hmp : m = p
    · subst hmp
      refine ⟨⊥, ?_⟩
      rw [Subgroup.index_bot, hcard]
    · obtain ⟨k, rfl⟩ := hdvd
      have hk_ne_zero : k ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hcard
        exact Nat.card_pos.ne' hcard
      have hk_ne_one : k ≠ 1 := by
        rintro rfl
        rw [mul_one] at hmp
        exact hmp rfl
      have hk_gt_one : 1 < k := by omega
      let r := k.minFac
      have hr : r.Prime := Nat.minFac_prime hk_ne_one
      have hr_dvd_k : r ∣ k := Nat.minFac_dvd k
      have hr_dvd_A : r ∣ Nat.card A := by
        rw [hcard]
        exact dvd_mul_of_dvd_right hr_dvd_k p
      have : Fact r.Prime := ⟨hr⟩
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' r hr_dvd_A
      let R : Subgroup A := Subgroup.zpowers y
      have hR_card : Nat.card R = r := by
        rw [Nat.card_zpowers, hy]
      have hquot_mul : Nat.card (A ⧸ R) * r = p * k := by
        have h := Subgroup.card_eq_card_quotient_mul_card_subgroup R
        rw [hcard, hR_card] at h
        exact h.symm
      have hquot_eq : Nat.card (A ⧸ R) = p * (k / r) := by
        have h1 : p * (k / r) * r = p * k := by
          rw [mul_assoc, Nat.div_mul_cancel hr_dvd_k]
        exact Nat.mul_right_cancel hr.pos (hquot_mul.trans h1.symm)
      have hlt : Nat.card (A ⧸ R) < p * k := by
        have hpos : 0 < Nat.card (A ⧸ R) := Nat.card_pos
        have hr1 : 1 < r := hr.one_lt
        rw [← hquot_mul]
        nlinarith
      obtain ⟨Kbar, hKbar_idx⟩ :=
        ih (Nat.card (A ⧸ R)) hlt (A ⧸ R) rfl ⟨k / r, hquot_eq⟩
      refine ⟨Kbar.comap (QuotientGroup.mk' R), ?_⟩
      rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective R)]
      exact hKbar_idx

/-- **Proposition 8** (`groups.tex`, lines 461–469): every nontrivial group `G` of squarefree
order has a normal subgroup of prime index. -/
theorem exists_normal_subgroup_prime_index_of_squarefree_card {G : Type*} [Group G]
    (hsq : Squarefree (Nat.card G)) (hnt : 1 < Nat.card G) :
    ∃ H : Subgroup G, H.Normal ∧ H.index.Prime := by
  have : Finite G := Nat.finite_of_card_ne_zero hsq.ne_zero
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hnt
  have : Group.IsSolvable G := isSolvable_of_squarefree_card hsq
  have hcomm_ne : commutator G ≠ ⊤ :=
    (Group.IsSolvable.commutator_lt_top_of_nontrivial (G := G)).ne
  have hab_nt : Nontrivial (Group.Abelianization G) :=
    QuotientGroup.nontrivial_iff.mpr hcomm_ne
  have hab_gt : 1 < Nat.card (Group.Abelianization G) :=
    Finite.one_lt_card_iff_nontrivial.mpr hab_nt
  let p := (Nat.card (Group.Abelianization G)).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ Nat.card (Group.Abelianization G) := Nat.minFac_dvd _
  obtain ⟨K, hK_idx⟩ :=
    exists_subgroup_index_of_prime_dvd_card hp (Nat.card (Group.Abelianization G))
      (Group.Abelianization G)
      rfl hp_dvd
  have hsurj : Function.Surjective (Group.Abelianization.of (G := G)) :=
    QuotientGroup.mk_surjective
  refine ⟨K.comap (Group.Abelianization.of (G := G)), inferInstance, ?_⟩
  rw [Subgroup.index_comap_of_surjective _ hsurj, hK_idx]
  exact hp

/-- **Erratum 3** (`groups.tex`, lines 436–437): the intermediate step in Proposition 7 asserting
that a divisor `d` of `p_1 ⋯ p_{k-1}` whose prime factors are all strictly smaller than `p_k`
must satisfy `d < p_k` is false; at `n = 30 = 2 * 3 * 5` and `p_k = 5`, `d = 6 ∣ 2 * 3` has
all prime divisors `< 5` and satisfies `6 ≡ 1 [MOD 5]`, yet `¬ (6 < 5)`. -/
theorem erratum_sylow_divisor_lt_counterexample :
    6 ∣ 2 * 3 ∧ (∀ q : ℕ, q.Prime → q ∣ 6 → q < 5) ∧ 6 ≡ 1 [MOD 5] ∧ ¬ (6 < 5) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro q hq hdvd
  have hle : q ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases q <;>
    first | exact absurd hdvd (by decide) | exact absurd hq (by decide) | decide

/-- In a group of squarefree order divisible by a prime `p`, every Sylow `p`-subgroup has
cardinality `p`. -/
private lemma card_sylow_eq_prime_of_squarefree {G : Type*} [Group G]
    (hsq : Squarefree (Nat.card G)) {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Nat.card G)
    (P : Sylow p G) : Nat.card (P : Subgroup G) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero hsq.ne_zero
  have hpos : 1 ≤ (Nat.card G).factorization p :=
    hp.factorization_pos_of_dvd hsq.ne_zero hp_dvd
  have hle : (Nat.card G).factorization p ≤ 1 := by
    by_contra hgt
    have h2 : p ^ 2 ∣ Nat.card G :=
      (hp.pow_dvd_iff_le_factorization hsq.ne_zero).mpr (by omega)
    rw [sq] at h2
    exact hp.ne_one (Nat.isUnit_iff.mp (hsq p h2))
  have heq1 : (Nat.card G).factorization p = 1 := by omega
  change Nat.card P = p
  rw [Sylow.card_eq_multiplicity, heq1, pow_one]

/-- If `N` is a normal subgroup of prime order `p` in a finite group `G` with
`¬ p ^ 2 ∣ Nat.card G`, then `G` has a unique Sylow `p`-subgroup. -/
private lemma subsingleton_sylow_of_normal_prime_card {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {p : ℕ} (hp : p.Prime) (hN_card : Nat.card N = p)
    (hnp2 : ¬ p ^ 2 ∣ Nat.card G) : Subsingleton (Sylow p G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hN_pgroup : IsPGroup p N :=
    IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, hN_card]⟩
  obtain ⟨P₀, hN_le⟩ := hN_pgroup.exists_le_sylow
  have hP₀_card : Nat.card (P₀ : Subgroup G) = p := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P₀.isPGroup
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [pow_zero] at hk
      have hle := Subgroup.card_le_of_le hN_le
      rw [hN_card, hk] at hle
      have := hp.one_lt
      omega
    · have hle : k ≤ 1 := by
        by_contra hgt
        have h2 : p ^ 2 ∣ Nat.card G := by
          have hP_dvd : Nat.card (P₀ : Subgroup G) ∣ Nat.card G :=
            Subgroup.card_subgroup_dvd_card (P₀ : Subgroup G)
          rw [hk] at hP_dvd
          exact dvd_trans (pow_dvd_pow p (by omega : 2 ≤ k)) hP_dvd
        exact hnp2 h2
      have hk1 : k = 1 := by omega
      rw [hk, hk1, pow_one]
  have hN_eq_P₀ : N = (P₀ : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge hN_le (by rw [hN_card, hP₀_card])
  have hP₀_normal : (P₀ : Subgroup G).Normal := hN_eq_P₀ ▸ inferInstance
  have : Unique (Sylow p G) := Sylow.unique_of_normal P₀ hP₀_normal
  infer_instance

/-- A group of order `r * p` with primes `r < p` has a subsingleton Sylow `p`-subgroup type. -/
private lemma subsingleton_sylow_of_prime_mul_prime_of_lt {M : Type*} [Group M]
    {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hlt : r < p) (hcard : Nat.card M = r * p) :
    Subsingleton (Sylow p M) := by
  have : Fact p.Prime := ⟨hp⟩
  have hr_pos : 0 < r := hr.pos
  have hp_pos : 0 < p := hp.pos
  have hfin : Finite M := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hfinSylow : Finite (Sylow p M) := Finite.of_injective _ SetLike.coe_injective
  have hmod : Nat.card (Sylow p M) ≡ 1 [MOD p] := card_sylow_modEq_one p M
  have hdvd : Nat.card (Sylow p M) ∣ r := by
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p M))
    have h1 : Nat.card (Sylow p M) ∣ (P : Subgroup M).index := Sylow.card_dvd_index P
    have hmul : Nat.card (P : Subgroup M) * (P : Subgroup M).index = Nat.card M :=
      Subgroup.card_mul_index (P : Subgroup M)
    have hsqM : Squarefree (Nat.card M) := by
      rw [hcard]
      exact (Nat.squarefree_mul ((Nat.coprime_primes hr hp).mpr hlt.ne)).mpr
        ⟨hr.squarefree, hp.squarefree⟩
    have hP_card : Nat.card (P : Subgroup M) = p :=
      card_sylow_eq_prime_of_squarefree hsqM hp ⟨r, by rw [mul_comm, hcard]⟩ P
    rw [hP_card, hcard, mul_comm r p] at hmul
    have hidx : (P : Subgroup M).index = r := Nat.mul_left_cancel hp.pos hmul
    rwa [hidx] at h1
  have hle : Nat.card (Sylow p M) ≤ r := Nat.le_of_dvd hr.pos hdvd
  have hpos : 0 < Nat.card (Sylow p M) := Nat.card_pos
  have hcard_one : Nat.card (Sylow p M) = 1 := by
    have hlt_p : Nat.card (Sylow p M) < p := lt_of_le_of_lt hle hlt
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt_p, Nat.mod_eq_of_lt hp.one_lt] at hmod
    exact hmod
  exact Finite.card_le_one_iff_subsingleton.mp (by omega)

/-- Helper lemma: if `p` is the greatest prime factor of a squarefree integer `n > 1`, then
`Sylow p G` is subsingleton for every group `G` of order `n`. -/
private lemma subsingleton_sylow_of_greatest_prime_aux :
    ∀ (n : ℕ) (G : Type*) [Group G], Squarefree n → ∀ (hnt : 1 < n),
      Nat.card G = n →
      Subsingleton (Sylow (n.primeFactors.max'
        ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n,
          by omega⟩⟩) G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ hsq hnt hcard
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
    let p := n.primeFactors.max'
      ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n,
        by omega⟩⟩
    have hp_mem : p ∈ n.primeFactors := Finset.max'_mem _ _
    have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_dvd_n : p ∣ n := (Nat.mem_primeFactors.mp hp_mem).2.1
    have hp_max : ∀ q ∈ n.primeFactors, q ≤ p := fun q hq ↦ Finset.le_max' _ q hq
    have : Fact p.Prime := ⟨hp⟩
    have hsqG : Squarefree (Nat.card G) := hcard ▸ hsq
    by_cases hnp : n = p
    · have hcard_p : Nat.card G = p := hcard.trans hnp
      refine ⟨fun P Q ↦ ?_⟩
      have hP : (P : Subgroup G) = ⊤ :=
        Subgroup.eq_top_of_card_eq (P : Subgroup G)
          ((card_sylow_eq_prime_of_squarefree hsqG hp (hcard_p ▸ dvd_refl p) P).trans hcard_p.symm)
      have hQ : (Q : Subgroup G) = ⊤ :=
        Subgroup.eq_top_of_card_eq (Q : Subgroup G)
          ((card_sylow_eq_prime_of_squarefree hsqG hp (hcard_p ▸ dvd_refl p) Q).trans hcard_p.symm)
      exact Sylow.ext (hP.trans hQ.symm)
    · obtain ⟨K, hK_norm, hK_idx_prime⟩ :=
        exists_normal_subgroup_prime_index_of_squarefree_card hsqG (hcard ▸ hnt)
      let q := K.index
      have hq_mul : Nat.card K * q = n := by
        rw [← hcard]
        exact Subgroup.card_mul_index K
      have hq_dvd_n : q ∣ n := ⟨Nat.card K, by rw [mul_comm, hq_mul]⟩
      have hq_le_p : q ≤ p :=
        hp_max q (Nat.mem_primeFactors.mpr ⟨hK_idx_prime, hq_dvd_n, by omega⟩)
      by_cases hqp : q < p
      · have hp_dvd_K : p ∣ Nat.card K := by
          have hp_dvd_mul : p ∣ Nat.card K * q := hq_mul.symm ▸ hp_dvd_n
          rcases hp.dvd_mul.mp hp_dvd_mul with h1 | h2
          · exact h1
          · have hle := Nat.le_of_dvd hK_idx_prime.pos h2
            omega
        have hK_dvd_n : Nat.card K ∣ n := ⟨q, hq_mul.symm⟩
        have hsqK : Squarefree (Nat.card K) := hsq.squarefree_of_dvd hK_dvd_n
        have hK_gt : 1 < Nat.card K :=
          lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hp_dvd_K)
        have hK_lt : Nat.card K < n := by
          have hK_pos : 0 < Nat.card K := Nat.card_pos
          have hq1 : 1 < q := hK_idx_prime.one_lt
          rw [← hq_mul]
          nlinarith
        have hp_eq_K : (Nat.card K).primeFactors.max'
            ⟨(Nat.card K).minFac, Nat.mem_primeFactors.mpr
              ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩⟩ = p := by
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun r hr ↦ ?_
            have hr_mem : r ∈ n.primeFactors := by
              rw [Nat.mem_primeFactors] at hr ⊢
              exact ⟨hr.1, dvd_trans hr.2.1 hK_dvd_n, by omega⟩
            exact hp_max r hr_mem
          · exact Finset.le_max' _ p
              (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_K, Nat.card_pos.ne'⟩)
        have hsubK := ih (Nat.card K) hK_lt K hsqK hK_gt rfl
        rw [hp_eq_K] at hsubK
        obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p K))
        let N : Subgroup G := (P₀ : Subgroup K).map K.subtype
        have hN_card : Nat.card N = p := by
          rw [Nat.card_congr
            (Subgroup.equivMapOfInjective (P₀ : Subgroup K) K.subtype
              K.subtype_injective).symm.toEquiv]
          exact card_sylow_eq_prime_of_squarefree hsqK hp hp_dvd_K P₀
        have hN_norm : N.Normal := by
          refine ⟨fun x hx g ↦ ?_⟩
          rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
          let φ : K ≃* K :=
            { toFun := fun z ↦ ⟨g * (z : G) * g⁻¹, hK_norm.conj_mem z z.2 g⟩
              invFun := fun z ↦ ⟨g⁻¹ * (z : G) * g, by
                simpa [mul_assoc] using hK_norm.conj_mem z z.2 g⁻¹⟩
              left_inv := fun z ↦ Subtype.ext (by group)
              right_inv := fun z ↦ Subtype.ext (by group)
              map_mul' := fun z₁ z₂ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
          have hmap_le : (P₀ : Subgroup K).map φ.toMonoidHom ≤ (P₀ : Subgroup K) := by
            obtain ⟨Q₀, hQ₀⟩ := (P₀.isPGroup.map φ.toMonoidHom).exists_le_sylow
            have hQ₀_eq : Q₀ = P₀ := @Subsingleton.elim _ hsubK Q₀ P₀
            rwa [hQ₀_eq] at hQ₀
          have hy' : φ y ∈ (P₀ : Subgroup K) := hmap_le ⟨y, hy, rfl⟩
          exact Subgroup.mem_map.mpr ⟨φ y, hy', rfl⟩
        have hnp2 : ¬ p ^ 2 ∣ Nat.card G := by
          rw [hcard, sq]
          exact fun h2 ↦ hp.ne_one (Nat.isUnit_iff.mp (hsq p h2))
        exact subsingleton_sylow_of_normal_prime_card N hp hN_card hnp2
      · have hqp_eq : q = p := by omega
        have hK_mul_p : Nat.card K * p = n := hqp_eq ▸ hq_mul
        have hK_gt : 1 < Nat.card K := by
          have hK_pos : 0 < Nat.card K := Nat.card_pos
          by_contra hle
          have hK1 : Nat.card K = 1 := by omega
          rw [hK1, one_mul] at hK_mul_p
          exact hnp hK_mul_p.symm
        have hK_dvd_n : Nat.card K ∣ n := ⟨p, hK_mul_p.symm⟩
        have hsqK : Squarefree (Nat.card K) := hsq.squarefree_of_dvd hK_dvd_n
        have hK_lt : Nat.card K < n := by
          have hK_pos : 0 < Nat.card K := Nat.card_pos
          have hp1 : 1 < p := hp.one_lt
          rw [← hK_mul_p]
          nlinarith
        let r := (Nat.card K).primeFactors.max'
          ⟨(Nat.card K).minFac, Nat.mem_primeFactors.mpr
            ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩⟩
        have hr_mem : r ∈ (Nat.card K).primeFactors := Finset.max'_mem _ _
        have hr : r.Prime := (Nat.mem_primeFactors.mp hr_mem).1
        have hr_dvd_K : r ∣ Nat.card K := (Nat.mem_primeFactors.mp hr_mem).2.1
        have hr_dvd_n : r ∣ n := dvd_trans hr_dvd_K hK_dvd_n
        have hr_ne_p : r ≠ p := by
          intro hrp
          have hp2 : p * p ∣ n := by
            rw [← hK_mul_p]
            exact mul_dvd_mul_right (hrp ▸ hr_dvd_K) p
          exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
        have hr_lt_p : r < p :=
          lt_of_le_of_ne (hp_max r (Nat.mem_primeFactors.mpr ⟨hr, hr_dvd_n, by omega⟩)) hr_ne_p
        have : Fact r.Prime := ⟨hr⟩
        have hsubK := ih (Nat.card K) hK_lt K hsqK hK_gt rfl
        obtain ⟨R₀⟩ := (inferInstance : Nonempty (Sylow r K))
        let R : Subgroup G := (R₀ : Subgroup K).map K.subtype
        have hR_card : Nat.card R = r := by
          rw [Nat.card_congr
            (Subgroup.equivMapOfInjective (R₀ : Subgroup K) K.subtype
              K.subtype_injective).symm.toEquiv]
          exact card_sylow_eq_prime_of_squarefree hsqK hr hr_dvd_K R₀
        have hR_norm : R.Normal := by
          refine ⟨fun x hx g ↦ ?_⟩
          rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
          let φ : K ≃* K :=
            { toFun := fun z ↦ ⟨g * (z : G) * g⁻¹, hK_norm.conj_mem z z.2 g⟩
              invFun := fun z ↦ ⟨g⁻¹ * (z : G) * g, by
                simpa [mul_assoc] using hK_norm.conj_mem z z.2 g⁻¹⟩
              left_inv := fun z ↦ Subtype.ext (by group)
              right_inv := fun z ↦ Subtype.ext (by group)
              map_mul' := fun z₁ z₂ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
          have hmap_le : (R₀ : Subgroup K).map φ.toMonoidHom ≤ (R₀ : Subgroup K) := by
            obtain ⟨Q₀, hQ₀⟩ := (R₀.isPGroup.map φ.toMonoidHom).exists_le_sylow
            have hQ₀_eq : Q₀ = R₀ := @Subsingleton.elim _ hsubK Q₀ R₀
            rwa [hQ₀_eq] at hQ₀
          have hy' : φ y ∈ (R₀ : Subgroup K) := hmap_le ⟨y, hy, rfl⟩
          exact Subgroup.mem_map.mpr ⟨φ y, hy', rfl⟩
        have hquot_mul : Nat.card (G ⧸ R) * r = n := by
          have h := Subgroup.card_eq_card_quotient_mul_card_subgroup R
          rw [hcard, hR_card] at h
          exact h.symm
        have hquot_dvd : Nat.card (G ⧸ R) ∣ n := ⟨r, hquot_mul.symm⟩
        have hsqQ : Squarefree (Nat.card (G ⧸ R)) := hsq.squarefree_of_dvd hquot_dvd
        have hp_dvd_Q : p ∣ Nat.card (G ⧸ R) := by
          have hp_mul : p ∣ Nat.card (G ⧸ R) * r := hquot_mul.symm ▸ hp_dvd_n
          rcases hp.dvd_mul.mp hp_mul with h1 | h2
          · exact h1
          · have hle := Nat.le_of_dvd hr.pos h2
            omega
        have hQ_gt : 1 < Nat.card (G ⧸ R) :=
          lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hp_dvd_Q)
        have hQ_lt : Nat.card (G ⧸ R) < n := by
          have hQ_pos : 0 < Nat.card (G ⧸ R) := Nat.card_pos
          have hr1 : 1 < r := hr.one_lt
          rw [← hquot_mul]
          nlinarith
        have hp_eq_Q : (Nat.card (G ⧸ R)).primeFactors.max'
            ⟨(Nat.card (G ⧸ R)).minFac, Nat.mem_primeFactors.mpr
              ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩⟩ = p := by
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun s hs ↦ ?_
            have hs_mem : s ∈ n.primeFactors := by
              rw [Nat.mem_primeFactors] at hs ⊢
              exact ⟨hs.1, dvd_trans hs.2.1 hquot_dvd, by omega⟩
            exact hp_max s hs_mem
          · exact Finset.le_max' _ p
              (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_Q, Nat.card_pos.ne'⟩)
        have hsubQ := ih (Nat.card (G ⧸ R)) hQ_lt (G ⧸ R) hsqQ hQ_gt rfl
        rw [hp_eq_Q] at hsubQ
        obtain ⟨Pbar⟩ := (inferInstance : Nonempty (Sylow p (G ⧸ R)))
        let π := QuotientGroup.mk' R
        let M : Subgroup G := (Pbar : Subgroup (G ⧸ R)).comap π
        have hPbar_card : Nat.card (Pbar : Subgroup (G ⧸ R)) = p :=
          card_sylow_eq_prime_of_squarefree hsqQ hp hp_dvd_Q Pbar
        have hM_card : Nat.card M = r * p := by
          have hidx_eq : M.index = (Pbar : Subgroup (G ⧸ R)).index :=
            Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective R)
          have hmul1 : Nat.card M * M.index = n := by
            rw [← hcard]
            exact Subgroup.card_mul_index M
          have hmul2 : Nat.card (Pbar : Subgroup (G ⧸ R)) * (Pbar : Subgroup (G ⧸ R)).index =
              Nat.card (G ⧸ R) :=
            Subgroup.card_mul_index (Pbar : Subgroup (G ⧸ R))
          rw [hPbar_card, ← hidx_eq] at hmul2
          have hmul3 : Nat.card M * (p * M.index) = (r * p) * (p * M.index) := by
            calc
              Nat.card M * (p * M.index) = (Nat.card M * M.index) * p := by ring
              _ = n * p := by rw [hmul1]
              _ = (Nat.card (G ⧸ R) * r) * p := by rw [← hquot_mul]
              _ = ((p * M.index) * r) * p := by rw [hmul2]
              _ = (r * p) * (p * M.index) := by ring
          exact Nat.mul_right_cancel (mul_pos hp.pos Subgroup.index_pos) hmul3
        have hle_M : ∀ P : Sylow p G, (P : Subgroup G) ≤ M := by
          intro P
          have hP_map_pgroup : IsPGroup p ((P : Subgroup G).map π) :=
            P.isPGroup.map π
          obtain ⟨Qbar, hle_Qbar⟩ := hP_map_pgroup.exists_le_sylow
          have hQbar_eq : Qbar = Pbar := @Subsingleton.elim _ hsubQ Qbar Pbar
          intro x hx
          change π x ∈ (Pbar : Subgroup (G ⧸ R))
          rw [← hQbar_eq]
          exact hle_Qbar (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)
        have hsubM : Subsingleton (Sylow p M) :=
          subsingleton_sylow_of_prime_mul_prime_of_lt hr hp hr_lt_p hM_card
        have hsqM : Squarefree (Nat.card M) := by
          rw [hM_card]
          exact (Nat.squarefree_mul ((Nat.coprime_primes hr hp).mpr hr_lt_p.ne)).mpr
            ⟨hr.squarefree, hp.squarefree⟩
        have hp_dvd_M : p ∣ Nat.card M := ⟨r, by rw [mul_comm, hM_card]⟩
        have hcard_sub_eq : ∀ P : Sylow p G,
            Nat.card ((P : Subgroup G).subgroupOf M) = p := by
          intro P
          let eP : ((P : Subgroup G).subgroupOf M) ≃* (P : Subgroup G) :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              invFun := fun x ↦ ⟨⟨x.1, hle_M P x.2⟩, x.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl }
          rw [Nat.card_congr eP.toEquiv]
          exact card_sylow_eq_prime_of_squarefree hsqG hp (hcard ▸ hp_dvd_n) P
        refine ⟨fun P Q ↦ ?_⟩
        have hP_sub_pgroup : IsPGroup p ((P : Subgroup G).subgroupOf M) :=
          IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, hcard_sub_eq P]⟩
        have hQ_sub_pgroup : IsPGroup p ((Q : Subgroup G).subgroupOf M) :=
          IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, hcard_sub_eq Q]⟩
        obtain ⟨PM, hPM⟩ := hP_sub_pgroup.exists_le_sylow
        obtain ⟨QM, hQM⟩ := hQ_sub_pgroup.exists_le_sylow
        have hPM_eq_QM : PM = QM := @Subsingleton.elim _ hsubM PM QM
        have hPM_card : Nat.card (PM : Subgroup M) = p :=
          card_sylow_eq_prime_of_squarefree hsqM hp hp_dvd_M PM
        have hP_sub_eq : (P : Subgroup G).subgroupOf M = (PM : Subgroup M) :=
          Subgroup.eq_of_le_of_card_ge hPM (by rw [hcard_sub_eq P, hPM_card])
        have hQ_sub_eq : (Q : Subgroup G).subgroupOf M = (PM : Subgroup M) :=
          Subgroup.eq_of_le_of_card_ge (hPM_eq_QM ▸ hQM) (by rw [hcard_sub_eq Q, hPM_card])
        have hsub_eq : (P : Subgroup G).subgroupOf M = (Q : Subgroup G).subgroupOf M :=
          hP_sub_eq.trans hQ_sub_eq.symm
        ext x
        constructor
        · intro hx
          have hxM : (⟨x, hle_M P hx⟩ : M) ∈ (P : Subgroup G).subgroupOf M := hx
          rw [hsub_eq] at hxM
          exact hxM
        · intro hx
          have hxM : (⟨x, hle_M Q hx⟩ : M) ∈ (Q : Subgroup G).subgroupOf M := hx
          rw [← hsub_eq] at hxM
          exact hxM

/-- For any nontrivial group `G` of squarefree order, the Sylow subgroup corresponding to the
largest prime dividing `Nat.card G` is unique (and hence normal in `G`). -/
@[instance_reducible]
noncomputable def sylow_unique_of_greatest_prime_dvd_squarefree {G : Type*} [Group G]
    (hsq : Squarefree (Nat.card G)) (hnt : 1 < Nat.card G) :
    let p := (Nat.card G).primeFactors.max'
      ⟨(Nat.card G).minFac, Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩⟩
    Unique (Sylow p G) := by
  intro p
  have : Finite G := Nat.finite_of_card_ne_zero hsq.ne_zero
  have hp_mem : p ∈ (Nat.card G).primeFactors := Finset.max'_mem _ _
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have : Fact p.Prime := ⟨hp⟩
  have hsub := subsingleton_sylow_of_greatest_prime_aux (Nat.card G) G hsq hnt rfl
  exact ⟨⟨Classical.arbitrary _⟩, fun P ↦ @Subsingleton.elim _ hsub P _⟩

/-! ### Section 5: Proof of Theorem 3.1 and OEIS A003277 -/

/-- The property `Nat.Coprime n (Nat.totient n)` is inherited by divisors of `n`. -/
private lemma coprime_totient_of_dvd {m n : ℕ} (hcop : Nat.Coprime n (Nat.totient n))
    (hdvd : m ∣ n) : Nat.Coprime m (Nat.totient m) :=
  (hcop.coprime_dvd_left hdvd).coprime_dvd_right (Nat.totient_dvd_of_dvd hdvd)

/-- Inductive proof of sufficiency in Theorem 3.1 (`groups.tex`, lines 476–485): if `0 < n` and
`Nat.Coprime n (Nat.totient n)`, then every group of order `n` is isomorphic to
`Multiplicative (ZMod n)`. -/
private theorem forall_mulEquiv_zmod_of_coprime_totient :
    ∀ (n : ℕ), 0 < n → Nat.Coprime n (Nat.totient n) →
      ∀ (G : Type u) [Group G], Nat.card G = n → Nonempty (G ≃* Multiplicative (ZMod n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hcop G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; omega)
    have hn_ne : n ≠ 0 := hn.ne'
    have : NeZero n := ⟨hn_ne⟩
    by_cases hn1 : n = 1
    · subst hn1
      have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have : IsCyclic G := isCyclic_of_subsingleton
      have e : G ≃* Multiplicative (ZMod 1) :=
        mulEquivOfCyclicCardEq (by simp)
      exact ⟨e⟩
    · have hn_gt : 1 < n := by omega
      have hsq : Squarefree n :=
        (coprime_totient_iff_squarefree_and_not_dvd_sub_one n).mp hcop |>.1
      obtain ⟨H, hH_norm, hp⟩ :=
        exists_normal_subgroup_prime_index_of_squarefree_card (hG ▸ hsq) (hG ▸ hn_gt)
      let p := H.index
      let m := Nat.card H
      have hmp : m * p = n := by
        rw [← hG]
        exact Subgroup.card_mul_index H
      have hm_pos : 0 < m := Nat.card_pos
      have hm_lt : m < n := by
        have hp1 : 1 < p := hp.one_lt
        rw [← hmp]
        nlinarith
      have hm_dvd_n : m ∣ n := ⟨p, hmp.symm⟩
      have hp_dvd_n : p ∣ n := ⟨m, by rw [mul_comm, hmp]⟩
      have hcop_m : Nat.Coprime m (Nat.totient m) := coprime_totient_of_dvd hcop hm_dvd_n
      obtain ⟨eH⟩ := ih m hm_lt hm_pos hcop_m H rfl
      have : NeZero m := ⟨hm_pos.ne'⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p (hG.symm ▸ hp_dvd_n)
      let K : Subgroup G := Subgroup.zpowers x
      have hK_card : Nat.card K = p := by
        rw [Nat.card_zpowers, hx]
      have hcop_mp : Nat.Coprime m p := by
        have hsq_mp : Squarefree (m * p) := hmp ▸ hsq
        exact Nat.coprime_of_squarefree_mul hsq_mp
      have hinf : H ⊓ K = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro y ⟨hyH, hyK⟩
        have ho1 : orderOf y ∣ m := by
          rw [← Subgroup.orderOf_mk y hyH]
          exact orderOf_dvd_natCard (⟨y, hyH⟩ : H)
        have ho2 : orderOf y ∣ p := by
          rw [← Subgroup.orderOf_mk y hyK, ← hK_card]
          exact orderOf_dvd_natCard (⟨y, hyK⟩ : K)
        have ho_one : orderOf y ∣ 1 := by
          rw [← hcop_mp.gcd_eq_one]
          exact Nat.dvd_gcd ho1 ho2
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho_one)
      have hcard_mul : Nat.card G = Nat.card H * Nat.card K := by
        rw [hG, ← hmp, hK_card]
      obtain ⟨ψ, ⟨eG⟩⟩ := nonempty_semidirectProduct_of_normal_inf_eq_bot H K hinf hcard_mul
      have hcop_p_tot_m : Nat.Coprime p (Nat.totient m) :=
        (hcop.coprime_dvd_left hp_dvd_n).coprime_dvd_right (Nat.totient_dvd_of_dvd hm_dvd_n)
      have hψ : ψ = 1 := by
        refine MonoidHom.ext fun k ↦ ?_
        have hdvd_p : orderOf (ψ k) ∣ p := by
          have h1 : orderOf (ψ k) ∣ orderOf k := orderOf_map_dvd ψ k
          have h2 : orderOf k ∣ p := hK_card ▸ orderOf_dvd_natCard k
          exact dvd_trans h1 h2
        have hdvd_tot : orderOf (ψ k) ∣ Nat.totient m := by
          have h1 : orderOf (ψ k) ∣ Nat.card (MulAut H) := orderOf_dvd_natCard (ψ k)
          have hcard_aut : Nat.card (MulAut H) = Nat.totient m := by
            rw [Nat.card_congr (MulAut.congr eH).toEquiv, card_mulAut_zmod m]
          rwa [hcard_aut] at h1
        have hdvd_one : orderOf (ψ k) ∣ 1 := by
          rw [← hcop_p_tot_m.gcd_eq_one]
          exact Nat.dvd_gcd hdvd_p hdvd_tot
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd_one)
      obtain ⟨eprod⟩ := nonempty_mulEquiv_prod_of_eq_one hψ
      have hcycH : IsCyclic H := (MulEquiv.isCyclic eH).mpr inferInstance
      have hcycK : IsCyclic K := inferInstance
      have hcycProd : IsCyclic (H × K) :=
        Group.isCyclic_prod_iff.mpr ⟨hcycH, hcycK, by simpa [m, hK_card] using hcop_mp⟩
      have ecyc : (H × K) ≃* Multiplicative (ZMod n) :=
        mulEquivOfCyclicCardEq (by
          rw [Nat.card_prod, hK_card, hmp, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
      exact ⟨(eG.trans eprod).trans ecyc⟩

/-- **Theorem 3.1** (`groups.tex`, lines 410–412, group-isomorphism form): for a positive
integer `n`, every group of order `n` is isomorphic to `Multiplicative (ZMod n)` if and only if
`Nat.Coprime n (Nat.totient n)`. -/
theorem forall_mulEquiv_zmod_iff_coprime_totient {n : ℕ} (hn : 0 < n) :
    (∀ (G : Type u) [Group G], Nat.card G = n →
      Nonempty (G ≃* Multiplicative (ZMod n))) ↔
      Nat.Coprime n (Nat.totient n) := by
  constructor
  · intro hfor
    have hnum : Group.numGroups n = 1 :=
      (Group.numGroups_eq_one_iff_forall_mulEquiv_zmod.{u} hn).mpr hfor
    exact coprime_totient_of_numGroups_eq_one hnum
  · intro hcop
    exact forall_mulEquiv_zmod_of_coprime_totient n hn hcop

/-- **Theorem 3.1** (`groups.tex`, lines 410–412, enumeration form): for a positive integer `n`,
there is a unique group of order `n` up to isomorphism (`Group.numGroups n = 1`) if and only if
`Nat.Coprime n (Nat.totient n)`. -/
theorem numGroups_eq_one_iff_coprime_totient {n : ℕ} (hn : 0 < n) :
    Group.numGroups n = 1 ↔ Nat.Coprime n (Nat.totient n) := by
  rw [Group.numGroups_eq_one_iff_forall_mulEquiv_zmod.{0} hn]
  exact forall_mulEquiv_zmod_iff_coprime_totient.{0} hn

/-- Equivalent prime-factorization form of Theorem 3.1 combining Lemma 2 and Theorem 3.1: for
`0 < n`, `Group.numGroups n = 1` if and only if `n` is squarefree and `¬ (p ∣ q - 1)` for all
distinct prime factors `p, q` of `n`. -/
theorem numGroups_eq_one_iff_squarefree_and_not_dvd_sub_one {n : ℕ} (hn : 0 < n) :
    Group.numGroups n = 1 ↔
      Squarefree n ∧ ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → ¬ (p ∣ q - 1) :=
  (numGroups_eq_one_iff_coprime_totient hn).trans
    (coprime_totient_iff_squarefree_and_not_dvd_sub_one n)

/-- The initial 61 terms of OEIS sequence A003277 (`groups.tex`, line 496), consisting of the
positive integers `n` for which `Group.numGroups n = 1`. -/
def oeisA003277Prefix : List ℕ :=
  [1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23, 29, 31, 33, 35, 37, 41, 43, 47, 51, 53, 59, 61, 65, 67,
   69, 71, 73, 77, 79, 83, 85, 87, 89, 91, 95, 97, 101, 103, 107, 109, 113, 115, 119, 123, 127,
   131, 133, 137, 139, 141, 143, 145, 149, 151, 157, 159, 161, 163, 167, 173]

/-- Fast totient coprimality witness for a prime `p`. -/
private lemma coprime_totient_of_prime {p : ℕ} (hp : p.Prime) :
    Nat.Coprime p (Nat.totient p) := by
  rw [Nat.totient_prime hp]
  exact (Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)

/-- Fast totient coprimality witness for a product `p * q` of two coprime primes. -/
private lemma coprime_totient_of_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcpq : Nat.Coprime p q) (hcop : Nat.Coprime (p * q) ((p - 1) * (q - 1))) :
    Nat.Coprime (p * q) (Nat.totient (p * q)) := by
  rw [Nat.totient_mul hcpq, Nat.totient_prime hp, Nat.totient_prime hq]
  exact hcop

/-- Boolean predicate checking positivity and totient coprimality across a list of naturals. -/
private def checkAllCoprimeTotient (l : List ℕ) : Bool :=
  l.all fun n ↦ decide (0 < n ∧ Nat.Coprime n (Nat.totient n))

private lemma checkAllCoprimeTotient_slice1 :
    checkAllCoprimeTotient [1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23, 29, 31, 33, 35] = true := by
  decide

private lemma checkAllCoprimeTotient_slice2 :
    checkAllCoprimeTotient [37, 41, 43, 47, 51, 53, 59, 61, 65, 67, 69, 71, 73, 77, 79] = true := by
  decide

private lemma checkAllCoprimeTotient_slice3 :
    checkAllCoprimeTotient
      [83, 85, 87, 89, 91, 95, 97, 101, 103, 107, 109, 113, 115, 119, 123] = true := by
  simp only [checkAllCoprimeTotient, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 5) (q := 17)
      (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 3) (q := 29)
      (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 7) (q := 13)
      (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 5) (q := 19)
      (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 5) (q := 23)
      (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 7) (q := 17)
      (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 3) (q := 41)
      (by decide) (by decide) (by decide) (by decide)⟩⟩

private lemma checkAllCoprimeTotient_slice4 :
    checkAllCoprimeTotient
      [127, 131, 133, 137, 139, 141, 143, 145, 149, 151, 157, 159, 161, 163, 167, 173] = true := by
  simp only [checkAllCoprimeTotient, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 7) (q := 19)
      (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 3) (q := 47)
      (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 11) (q := 13)
      (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 5) (q := 29)
      (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 3) (q := 53)
      (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime_mul (p := 7) (q := 23)
      (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨by decide, coprime_totient_of_prime (by norm_num)⟩,
    ⟨by decide, coprime_totient_of_prime (by norm_num)⟩,
    ⟨by decide, coprime_totient_of_prime (by norm_num)⟩⟩

private lemma mem_oeisA003277Prefix_imp {n : ℕ} (hn : n ∈ oeisA003277Prefix) :
    n ∈ [1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23, 29, 31, 33, 35] ∨
    n ∈ [37, 41, 43, 47, 51, 53, 59, 61, 65, 67, 69, 71, 73, 77, 79] ∨
    n ∈ [83, 85, 87, 89, 91, 95, 97, 101, 103, 107, 109, 113, 115, 119, 123] ∨
    n ∈ [127, 131, 133, 137, 139, 141, 143, 145, 149, 151, 157, 159, 161, 163, 167, 173] := by
  simp only [oeisA003277Prefix, List.mem_cons, List.not_mem_nil, or_false] at hn
  repeat (rcases hn with rfl | hn; · decide)

/-- Every entry in the 61-term OEIS A003277 table from Section 5 of `groups.tex` has a unique
group of that order up to isomorphism. -/
theorem numGroups_eq_one_oeis_A003277 :
    ∀ n ∈ oeisA003277Prefix, Group.numGroups n = 1 := by
  intro n hn
  have hdec : decide (0 < n ∧ Nat.Coprime n (Nat.totient n)) = true := by
    rcases mem_oeisA003277Prefix_imp hn with h1 | h2 | h3 | h4
    · exact List.all_eq_true.mp checkAllCoprimeTotient_slice1 n h1
    · exact List.all_eq_true.mp checkAllCoprimeTotient_slice2 n h2
    · exact List.all_eq_true.mp checkAllCoprimeTotient_slice3 n h3
    · exact List.all_eq_true.mp checkAllCoprimeTotient_slice4 n h4
  have hall : 0 < n ∧ Nat.Coprime n (Nat.totient n) := of_decide_eq_true hdec
  exact (numGroups_eq_one_iff_coprime_totient hall.1).mpr hall.2

end Papers.arxiv_2606_25230

end
