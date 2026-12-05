module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GevreyBump.FourierDecay
public import Papers.arxiv_2604_15042.Parameters

/-!
# Chinese Remainder Theorem Expansion and Prime-Power Cancellation for the Sieve Weights

This module develops the Chinese Remainder Theorem (CRT) expansion of the Maynard-type sieve sums
`Papers.arxiv_2604_15042.sieveSum`, together with interval congruence counting and prime-power CRT
cancellation for both medium/large primes $p > w$ and tiny primes $p \le w$ with $p^4 \mid k_\ast$,
matching `arXiv:2604.15042v3`.

## Main declarations

- `Papers.arxiv_2604_15042.abs_card_filter_mod_sub_div_le`: congruence-class count in
  $\mathbb{N} \cap [x, 2x]$ matches $x / q$ up to error at most $2$.
- `Papers.arxiv_2604_15042.abs_card_filter_Icc_affine_dvd_sub_div_le`: affine congruence count
  $m \mid a r + b$ on $[L, U]$ when $\gcd(a, m) = 1$, matching $(U - L) / m$ up to error at most
  $2$.
- `Papers.arxiv_2604_15042.IsAdmissibleTuple`, `Papers.arxiv_2604_15042.isAdmissibleTuple_def`,
  `Papers.arxiv_2604_15042.isAdmissibleTuple_iff_finite`,
  `Papers.arxiv_2604_15042.instDecidableIsAdmissibleTuple`,
  `Papers.arxiv_2604_15042.isAdmissibleTuple_witnesses`:
  admissibility predicate for divisor tuples $(d, d') \in \mathbb{N}^K \times \mathbb{N}^K$, its
  finite characterization, computable decidability instance, and non-vacuity witnesses.
- `Papers.arxiv_2604_15042.tupleLcm`, `Papers.arxiv_2604_15042.tupleLcm_def`,
  `Papers.arxiv_2604_15042.tupleLcm_one`, `Papers.arxiv_2604_15042.tupleLcm_pos`: combined
  modulus $\mathrm{lcm}(d_\ast, \prod_{i=1}^K \mathrm{lcm}(d_i, d'_i))$.
- `Papers.arxiv_2604_15042.boundedTuples`, `Papers.arxiv_2604_15042.boundedTuples_def`,
  `Papers.arxiv_2604_15042.mem_boundedTuples_iff`, `Papers.arxiv_2604_15042.card_boundedTuples`,
  `Papers.arxiv_2604_15042.sieveMainTerm`, `Papers.arxiv_2604_15042.sieveMainTerm_def`:
  finite domain of bounded divisor tuples and the main CRT sum over admissible tuples.
- `Papers.arxiv_2604_15042.crt_characterization_inadmissible`,
  `Papers.arxiv_2604_15042.crt_characterization_admissible`,
  `Papers.arxiv_2604_15042.eventually_sieveSum_crt_approx`:
  exact CRT characterization of the simultaneous shift divisibilities and the uniform asymptotic
  approximation $|P_{k_\ast}(d_\ast) - (x / W) \cdot M_{k_\ast}(d_\ast)| \le 2 x^{3/100}$.
- `Papers.arxiv_2604_15042.eventually_sieveSum_primePow_cancel`:
  CRT cancellation for products of prime powers $p_i^{a_i}$ over primes $w < p_i$ with $a_i \ge 2$,
  up to error $4 x^{3/100}$.
- `Papers.arxiv_2604_15042.eventually_sieveSum_tiny_primePow_cancel`:
  CRT cancellation for tiny primes $p \le w$ satisfying $p^4 \mid k_\ast$, comparing
  $P_{k_\ast}((\prod_{p \mid d} p^4) d)$ against $P_{k_\ast}(1) / d$ up to error $4 x^{3/100}$.

## Source correspondence

- `main__1_.tex` (v3), Subsection 6.2 (proof of Lemma
  `\label{lem:sieve-integral}`): `Papers.arxiv_2604_15042.IsAdmissibleTuple`,
  `Papers.arxiv_2604_15042.tupleLcm`, `Papers.arxiv_2604_15042.boundedTuples`,
  `Papers.arxiv_2604_15042.sieveMainTerm`,
  `Papers.arxiv_2604_15042.crt_characterization_inadmissible`,
  `Papers.arxiv_2604_15042.crt_characterization_admissible`,
  `Papers.arxiv_2604_15042.eventually_sieveSum_crt_approx`.
- `main__1_.tex` (v3), Subsection 6.5 (proof of Lemma
  `\label{lem:mainpropD}`, equation `\eqref{eqn:axiomdsum}`):
  `Papers.arxiv_2604_15042.eventually_sieveSum_primePow_cancel`.
- `main__1_.tex` (v3), Subsection 6.6 (proof of Lemma
  `\label{lem:mainpropE}`): `Papers.arxiv_2604_15042.eventually_sieveSum_tiny_primePow_cancel`.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators

namespace Papers.arxiv_2604_15042

open Gevrey

/-! ### 1. Interval Congruence Counting -/

section IntervalCounting

private lemma card_filter_range_mod {M q r : ℕ} (hq : 0 < q) (hr : r < q) :
    ((Finset.range M).filter (fun n ↦ n % q = r)).card =
      M / q + if r < M % q then 1 else 0 := by
  have hdiv : q * (M / q) + M % q = M := Nat.div_add_mod M q
  rw [← Finset.card_range (M / q + if r < M % q then 1 else 0)]
  symm
  refine Finset.card_bij (fun k _ ↦ q * k + r) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
    by_cases hlt : k < M / q
    · have hmul : q * (k + 1) ≤ q * (M / q) := Nat.mul_le_mul_left q hlt
      rw [mul_add, mul_one] at hmul
      omega
    · split_ifs at hk with hrm
      · have hkeq : k = M / q := by omega
        subst hkeq; omega
      · omega
  · intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hq (by omega)
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨n / q, ?_, by rw [← hn.2]; exact Nat.div_add_mod n q⟩
    rw [Finset.mem_range]
    have hndiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
    have hle : n / q ≤ M / q := Nat.div_le_div_right hn.1.le
    split_ifs with hrm
    · omega
    · by_contra hnot
      have heq : n / q = M / q := by omega
      rw [heq, hn.2] at hndiv
      omega

private lemma add_mod_eq_iff {L j q r : ℕ} (hq : 0 < q) (hr : r < q) :
    (L + j) % q = r ↔ j % q = (r + q - L % q) % q := by
  have hLq : L % q < q := Nat.mod_lt L hq
  have hjq : j % q < q := Nat.mod_lt j hq
  rw [Nat.add_mod]
  constructor
  · intro h
    by_cases hlt : L % q + j % q < q
    · rw [Nat.mod_eq_of_lt hlt] at h
      rw [show r + q - L % q = j % q + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjq]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      rw [show r + q - L % q = j % q by omega, Nat.mod_eq_of_lt hjq]
  · intro hj
    rw [hj, Nat.add_mod_mod, Nat.add_sub_cancel' (by omega), Nat.add_mod_right,
      Nat.mod_eq_of_lt hr]

private lemma card_filter_Icc_mod_bounds {L U q b : ℕ} (hLU : L ≤ U) (hq : 0 < q) :
    (U - L + 1) / q ≤ ((Finset.Icc L U).filter (fun n ↦ n % q = b % q)).card ∧
      ((Finset.Icc L U).filter (fun n ↦ n % q = b % q)).card ≤ (U - L + 1) / q + 1 := by
  let r : ℕ := b % q
  have hr : r < q := Nat.mod_lt b hq
  let r' : ℕ := (r + q - L % q) % q
  have hbij :
      ((Finset.Icc L U).filter (fun n ↦ n % q = r)).card =
        ((Finset.range (U - L + 1)).filter (fun j ↦ j % q = r')).card := by
    symm
    refine Finset.card_bij (fun j _ ↦ L + j) ?_ (fun _ _ _ _ h ↦ by omega) ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, (add_mod_eq_iff hq hr).mpr hj.2⟩
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      refine ⟨n - L, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega,
        (add_mod_eq_iff hq hr).mp (by rw [show L + (n - L) = n by omega]; exact hn.2)⟩
  rw [hbij, card_filter_range_mod hq (Nat.mod_lt _ hq)]
  split_ifs <;> omega

private lemma abs_sub_div_le_two_of_floor_bounds {M c q : ℕ} {y : ℝ} (hq : 0 < q)
    (hlo : M / q ≤ c) (hhi : c ≤ M / q + 1) (hy_lo : y - 1 ≤ (M : ℝ)) (hy_hi : (M : ℝ) ≤ y + 1) :
    |(c : ℝ) - y / (q : ℝ)| ≤ 2 := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdiv_eq : (q : ℝ) * ((M / q : ℕ) : ℝ) + ((M % q : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast Nat.div_add_mod M q
  have hmod_le : ((M % q : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
    have hle : ((M % q : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.mod_lt M hq
    linarith
  have hmod_nonneg : (0 : ℝ) ≤ ((M % q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hloR : ((M / q : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hlo
  have hhiR : (c : ℝ) ≤ ((M / q : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hdiv_le : y / (q : ℝ) ≤ ((M / q : ℕ) : ℝ) + 1 :=
      (div_le_iff₀ hqR).mpr (by linarith)
    linarith
  · have hk_le : ((M / q : ℕ) : ℝ) ≤ (y + 1) / (q : ℝ) :=
      (le_div_iff₀' hqR).mpr (by linarith)
    have h1q : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 hqR.le
    rw [add_div] at hk_le
    linarith

/-- The number of integers `n ∈ [x, 2x]` in a residue class `n ≡ b (mod q)` matches `x / q` up to
error at most `2`. -/
theorem abs_card_filter_mod_sub_div_le {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q) (b : ℕ) :
    |(((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦ n % q = b % q)).card : ℝ) -
      x / (q : ℝ)| ≤ 2 := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hL_ge : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hL_lt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hU_le : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hU_gt : 2 * x - 1 < (⌊2 * x⌋₊ : ℝ) := Nat.sub_one_lt_floor (2 * x)
  by_cases hLU : ⌈x⌉₊ ≤ ⌊2 * x⌋₊
  · obtain ⟨hlo, hhi⟩ := card_filter_Icc_mod_bounds (b := b) hLU hq
    have hM_cast : ((⌊2 * x⌋₊ - ⌈x⌉₊ + 1 : ℕ) : ℝ) = (⌊2 * x⌋₊ : ℝ) - (⌈x⌉₊ : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hLU, Nat.cast_one]
    exact abs_sub_div_le_two_of_floor_bounds hq hlo hhi (by linarith) (by linarith)
  · rw [Finset.Icc_eq_empty hLU, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_sub,
      abs_neg, abs_of_nonneg (div_nonneg hx hqR.le)]
    have hUL : (⌊2 * x⌋₊ : ℝ) + 1 ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast (by omega : ⌊2 * x⌋₊ + 1 ≤ ⌈x⌉₊)
    exact (div_le_self hx hq1).trans (by linarith)

private lemma nat_mod_eq_iff_int_dvd {a b m : ℕ} :
    a % m = b % m ↔ (m : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
  constructor
  · intro h
    have h1 : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)] := Int.natCast_modEq_iff.mpr h
    exact Int.ModEq.dvd h1.symm
  · intro h
    have h1 : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)] := (Int.modEq_iff_dvd.mpr h).symm
    exact Int.natCast_modEq_iff.mp h1

private lemma exists_nat_modEq_int {m : ℕ} (hm : 0 < m) (r : ℤ) :
    ∃ a : ℕ, a < m ∧ (m : ℤ) ∣ (a : ℤ) - r := by
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  let z : ℤ := r % (m : ℤ)
  have hz_nn : 0 ≤ z := Int.emod_nonneg r hm0
  have hz_lt : z < (m : ℤ) := Int.emod_lt_of_pos r hm_pos
  refine ⟨z.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hz_nn]
  exact Int.ModEq.dvd (Int.emod_emod r (m : ℤ)).symm

private lemma exists_mod_of_affine_dvd {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) (b : ℤ) :
    ∃ r₀ : ℕ, r₀ < m ∧ ∀ r : ℕ, (m : ℤ) ∣ (a : ℤ) * (r : ℤ) + b ↔ r % m = r₀ := by
  let u : ℤ := Nat.gcdA a m
  have hbez : (a : ℤ) * u + (m : ℤ) * Nat.gcdB a m = 1 := by
    have h := Nat.gcd_eq_gcd_ab a m
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  obtain ⟨r₀, hr₀_lt, hr₀_sub⟩ := exists_nat_modEq_int hm (-u * b)
  have hr₀_dvd : (m : ℤ) ∣ (r₀ : ℤ) + u * b := by
    simpa only [sub_neg_eq_add, neg_mul] using hr₀_sub
  refine ⟨r₀, hr₀_lt, fun r ↦ ?_⟩
  have hmod_iff : r % m = r₀ ↔ (m : ℤ) ∣ (r : ℤ) - (r₀ : ℤ) := by
    conv_lhs => rw [← Nat.mod_eq_of_lt hr₀_lt]
    exact nat_mod_eq_iff_int_dvd
  rw [hmod_iff]
  constructor
  · intro hdvd
    have hsum : u * ((a : ℤ) * (r : ℤ) + b) + (m : ℤ) * (Nat.gcdB a m * (r : ℤ)) -
        ((r₀ : ℤ) + u * b) = (r : ℤ) - (r₀ : ℤ) := by
      have hlin : ((a : ℤ) * u + (m : ℤ) * Nat.gcdB a m) * (r : ℤ) = (r : ℤ) := by
        rw [hbez, one_mul]
      linarith
    rw [← hsum]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hdvd u) (dvd_mul_right _ _)) hr₀_dvd
  · intro hdvd
    have hcomb : (a : ℤ) * ((r : ℤ) - (r₀ : ℤ)) + (a : ℤ) * ((r₀ : ℤ) + u * b) +
        (m : ℤ) * (Nat.gcdB a m * b) = (a : ℤ) * (r : ℤ) + b := by
      have hb : ((a : ℤ) * u + (m : ℤ) * Nat.gcdB a m) * b = b := by rw [hbez, one_mul]
      linarith
    rw [← hcomb]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hdvd (a : ℤ))
      (dvd_mul_of_dvd_right hr₀_dvd (a : ℤ))) (dvd_mul_right _ _)

/-- Affine congruence count on a natural interval `[L, U]`: when `0 < m` and `Nat.Coprime a m`,
the number of `r ∈ [L, U]` with `m ∣ a * r + b` matches `(U - L) / m` up to error at most `2`. -/
theorem abs_card_filter_Icc_affine_dvd_sub_div_le {a m L U : ℕ} (hLU : L ≤ U) (hm : 0 < m)
    (hcop : Nat.Coprime a m) (b : ℤ) :
    |(((Finset.Icc L U).filter (fun r : ℕ ↦ (m : ℤ) ∣ (a : ℤ) * (r : ℤ) + b)).card : ℝ) -
      ((U - L : ℕ) : ℝ) / (m : ℝ)| ≤ 2 := by
  obtain ⟨r₀, hr₀_lt, hr₀_iff⟩ := exists_mod_of_affine_dvd hm hcop b
  have hfilt :
      (Finset.Icc L U).filter (fun r : ℕ ↦ (m : ℤ) ∣ (a : ℤ) * (r : ℤ) + b) =
        (Finset.Icc L U).filter (fun r : ℕ ↦ r % m = r₀ % m) := by
    ext r
    simp only [Finset.mem_filter, Nat.mod_eq_of_lt hr₀_lt]
    exact ⟨fun ⟨hr, h⟩ ↦ ⟨hr, (hr₀_iff r).mp h⟩, fun ⟨hr, h⟩ ↦ ⟨hr, (hr₀_iff r).mpr h⟩⟩
  rw [hfilt]
  obtain ⟨hlo, hhi⟩ := card_filter_Icc_mod_bounds (b := r₀) hLU hm
  have hM_cast : ((U - L + 1 : ℕ) : ℝ) = ((U - L : ℕ) : ℝ) + 1 := by push_cast; rfl
  exact abs_sub_div_le_two_of_floor_bounds hm hlo hhi (by linarith) (by linarith)

end IntervalCounting

/-! ### 2. Admissible Divisor Tuples and Main CRT Term -/

section AdmissibleTuples

private lemma squarefree_nat_iff_Icc (n : ℕ) :
    Squarefree n ↔ 1 ≤ n ∧ ∀ x ∈ Finset.Icc 2 n, ¬ x * x ∣ n := by
  constructor
  · intro hsf
    refine ⟨Nat.pos_of_ne_zero hsf.ne_zero, fun x hx hxx ↦ ?_⟩
    have h1 : x = 1 := Nat.isUnit_iff.mp (hsf x hxx)
    have h2 : 2 ≤ x := (Finset.mem_Icc.mp hx).1
    omega
  · rintro ⟨hn1, h⟩ x hxx
    by_cases hx0 : x = 0
    · rw [hx0, zero_mul, zero_dvd_iff] at hxx; omega
    · by_cases hx1 : x = 1
      · exact hx1 ▸ isUnit_one
      · exfalso
        have hle : x ≤ n := (Nat.le_mul_self x).trans (Nat.le_of_dvd (by omega) hxx)
        exact h x (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hxx

/-- Admissibility condition for a pair of divisor tuples `d, d' : Fin K → ℕ` relative to primorial
`P_w`, target shift `kStar`, and target divisor `dStar`. -/
def IsAdmissibleTuple (K P_w kStar dStar : ℕ) (d d' : Fin K → ℕ) : Prop :=
  (∀ i : Fin K, 1 ≤ d i ∧ 1 ≤ d' i ∧ Squarefree (d i) ∧ Squarefree (d' i) ∧
    Nat.Coprime (d i) P_w ∧ Nat.Coprime (d' i) P_w) ∧
  Pairwise (fun i j : Fin K ↦ Nat.Coprime (Nat.lcm (d i) (d' i)) (Nat.lcm (d j) (d' j))) ∧
  (∀ p : ℕ, p.Prime → p ∣ dStar → ∀ i : Fin K, p ∣ Nat.lcm (d i) (d' i) →
    p ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)))

/-- Defining equation for `IsAdmissibleTuple`. -/
lemma isAdmissibleTuple_def (K P_w kStar dStar : ℕ) (d d' : Fin K → ℕ) :
    IsAdmissibleTuple K P_w kStar dStar d d' =
      ((∀ i : Fin K, 1 ≤ d i ∧ 1 ≤ d' i ∧ Squarefree (d i) ∧ Squarefree (d' i) ∧
          Nat.Coprime (d i) P_w ∧ Nat.Coprime (d' i) P_w) ∧
        Pairwise (fun i j : Fin K ↦ Nat.Coprime (Nat.lcm (d i) (d' i)) (Nat.lcm (d j) (d' j))) ∧
        (∀ p : ℕ, p.Prime → p ∣ dStar → ∀ i : Fin K, p ∣ Nat.lcm (d i) (d' i) →
          p ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)))) := rfl

/-- Finite characterization of `IsAdmissibleTuple` via bounded intervals, used to build a
computable `Decidable` instance. -/
theorem isAdmissibleTuple_iff_finite (K P_w kStar dStar : ℕ) (d d' : Fin K → ℕ) :
    IsAdmissibleTuple K P_w kStar dStar d d' ↔
      (∀ i : Fin K, 1 ≤ d i ∧ 1 ≤ d' i ∧
        (∀ x ∈ Finset.Icc 2 (d i), ¬ x * x ∣ d i) ∧
        (∀ x ∈ Finset.Icc 2 (d' i), ¬ x * x ∣ d' i) ∧
        Nat.Coprime (d i) P_w ∧ Nat.Coprime (d' i) P_w) ∧
      (∀ i j : Fin K, i ≠ j → Nat.Coprime (Nat.lcm (d i) (d' i)) (Nat.lcm (d j) (d' j))) ∧
      (∀ i : Fin K, ∀ p ∈ Finset.Icc 2 (Nat.lcm (d i) (d' i)),
        p.Prime → p ∣ dStar → p ∣ Nat.lcm (d i) (d' i) →
        p ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ))) := by
  rw [isAdmissibleTuple_def]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i ↦ ?_, h2, fun i p _ hp hpd hplcm ↦ h3 p hp hpd i hplcm⟩
    rcases h1 i with ⟨ha, hb, hc, hd, he, hf⟩
    exact ⟨ha, hb, ((squarefree_nat_iff_Icc _).mp hc).2,
      ((squarefree_nat_iff_Icc _).mp hd).2, he, hf⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i ↦ ?_, h2, fun p hp hpd i hplcm ↦ ?_⟩
    · rcases h1 i with ⟨ha, hb, hc, hd, he, hf⟩
      exact ⟨ha, hb, (squarefree_nat_iff_Icc _).mpr ⟨ha, hc⟩,
        (squarefree_nat_iff_Icc _).mpr ⟨hb, hd⟩, he, hf⟩
    · have hlcm_pos : 0 < Nat.lcm (d i) (d' i) :=
        Nat.lcm_pos (by have := (h1 i).1; omega) (by have := (h1 i).2.1; omega)
      exact h3 i p (Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_of_dvd hlcm_pos hplcm⟩) hp hpd hplcm

/-- Computable decidability instance for `IsAdmissibleTuple`. -/
instance instDecidableIsAdmissibleTuple (K P_w kStar dStar : ℕ) (d d' : Fin K → ℕ) :
    Decidable (IsAdmissibleTuple K P_w kStar dStar d d') :=
  decidable_of_iff' _ (isAdmissibleTuple_iff_finite K P_w kStar dStar d d')

/-- Non-vacuity and non-tautology witnesses for `IsAdmissibleTuple` on the nontrivial index type
`Fin 2`. -/
theorem isAdmissibleTuple_witnesses :
    IsAdmissibleTuple 2 6 10 7 (fun i : Fin 2 ↦ if i.1 = 0 then 1 else 5) (fun _ ↦ 1) ∧
    ¬ IsAdmissibleTuple 2 6 10 7 (fun i : Fin 2 ↦ if i.1 = 0 then 7 else 1) (fun _ ↦ 1) := by
  decide

/-- Combined modulus `lcm(dStar, ∏ i, lcm(d i, d' i))` associated to a pair of divisor tuples. -/
def tupleLcm (dStar : ℕ) {K : ℕ} (d d' : Fin K → ℕ) : ℕ :=
  Nat.lcm dStar (∏ i : Fin K, Nat.lcm (d i) (d' i))

/-- Defining equation for `tupleLcm`. -/
lemma tupleLcm_def (dStar : ℕ) {K : ℕ} (d d' : Fin K → ℕ) :
    tupleLcm dStar d d' = Nat.lcm dStar (∏ i : Fin K, Nat.lcm (d i) (d' i)) := rfl

@[simp, grind =]
lemma tupleLcm_one {K : ℕ} (d d' : Fin K → ℕ) :
    tupleLcm 1 d d' = ∏ i : Fin K, Nat.lcm (d i) (d' i) := by
  rw [tupleLcm_def, Nat.lcm_one_left]

/-- Positivity of `tupleLcm dStar d d'` whenever `0 < dStar` and all tuple entries are positive. -/
theorem tupleLcm_pos {dStar K : ℕ} {d d' : Fin K → ℕ} (hdStar : 0 < dStar)
    (hd : ∀ i : Fin K, 1 ≤ d i ∧ 1 ≤ d' i) : 0 < tupleLcm dStar d d' := by
  rw [tupleLcm_def]
  exact Nat.lcm_pos hdStar (Finset.prod_pos fun i _ ↦
    Nat.lcm_pos (by have := (hd i).1; omega) (by have := (hd i).2; omega))

/-- Finite set of bounded `K(x)`-tuples with `1 ≤ d_i ≤ ⌊R_{i+1}(x, A)⌋₊` for each
`i : Fin K(x)`. -/
noncomputable def boundedTuples (x A : ℝ) : Finset (Fin (KParam x) → ℕ) :=
  Fintype.piFinset (fun i : Fin (KParam x) ↦ Finset.Icc 1 ⌊RParam x A (i.1 + 1)⌋₊)

/-- Defining equation for `boundedTuples`. -/
lemma boundedTuples_def (x A : ℝ) :
    boundedTuples x A =
      Fintype.piFinset (fun i : Fin (KParam x) ↦ Finset.Icc 1 ⌊RParam x A (i.1 + 1)⌋₊) := rfl

@[simp, grind =]
lemma mem_boundedTuples_iff {x A : ℝ} {d : Fin (KParam x) → ℕ} :
    d ∈ boundedTuples x A ↔ ∀ i : Fin (KParam x), 1 ≤ d i ∧ d i ≤ ⌊RParam x A (i.1 + 1)⌋₊ := by
  rw [boundedTuples_def, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

/-- Exact cardinality of `boundedTuples x A`. -/
theorem card_boundedTuples (x A : ℝ) :
    (boundedTuples x A).card = ∏ i : Fin (KParam x), ⌊RParam x A (i.1 + 1)⌋₊ := by
  rw [boundedTuples_def, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Main CRT sum over admissible bounded divisor tuples `(d, d')`. -/
noncomputable def sieveMainTerm (η : ℝ → ℝ) (x A : ℝ) (kStar dStar : ℕ) : ℝ :=
  ∑ d ∈ boundedTuples x A, ∑ d' ∈ boundedTuples x A,
    if IsAdmissibleTuple (KParam x) (primorialW x) kStar dStar d d' then
      (∏ i : Fin (KParam x),
        (ArithmeticFunction.moebius (d i) : ℝ) * (ArithmeticFunction.moebius (d' i) : ℝ) *
          η (Real.log (d i) / Real.log (RParam x A (i.1 + 1))) *
          η (Real.log (d' i) / Real.log (RParam x A (i.1 + 1)))) /
        (tupleLcm dStar d d' : ℝ)
    else 0

/-- Defining equation for `sieveMainTerm`. -/
lemma sieveMainTerm_def (η : ℝ → ℝ) (x A : ℝ) (kStar dStar : ℕ) :
    sieveMainTerm η x A kStar dStar =
      ∑ d ∈ boundedTuples x A, ∑ d' ∈ boundedTuples x A,
        if IsAdmissibleTuple (KParam x) (primorialW x) kStar dStar d d' then
          (∏ i : Fin (KParam x),
            (ArithmeticFunction.moebius (d i) : ℝ) * (ArithmeticFunction.moebius (d' i) : ℝ) *
              η (Real.log (d i) / Real.log (RParam x A (i.1 + 1))) *
              η (Real.log (d' i) / Real.log (RParam x A (i.1 + 1)))) /
            (tupleLcm dStar d d' : ℝ)
        else 0 := rfl

end AdmissibleTuples

/-! ### 3. CRT Characterization and Sieve Sum Expansion -/

section CRTExpansion

private def signedOffset (σ : Bool) (k : ℕ) : ℤ :=
  if σ then (k : ℤ) else -(k : ℤ)

private lemma dvd_signedShift_int_iff {σ : Bool} {m n k : ℕ} (hkn : σ = false → k ≤ n) :
    m ∣ signedShift σ n k ↔ (m : ℤ) ∣ (n : ℤ) + signedOffset σ k := by
  rw [← Int.natCast_dvd_natCast]
  cases σ
  · simp only [signedShift_false, signedOffset, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_sub (hkn rfl), sub_eq_add_neg]
  · simp only [signedShift_true, signedOffset, ↓reduceIte, Nat.cast_add]

private lemma int_dvd_sub_congr {m a b c : ℤ} (h : m ∣ b - c) : m ∣ a - b ↔ m ∣ a - c := by
  constructor
  · intro hab
    simpa only [sub_add_sub_cancel] using dvd_add hab h
  · intro hac
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hac h

private lemma nat_isCoprime_int {a b : ℕ} (h : Nat.Coprime a b) : IsCoprime (a : ℤ) (b : ℤ) :=
  Int.isCoprime_iff_gcd_eq_one.mpr (by simpa only [Int.gcd_natCast_natCast] using h.gcd_eq_one)

private lemma crt_pair {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcop : Nat.Coprime m₁ m₂)
    (r₁ r₂ : ℤ) :
    ∃ b : ℕ, (m₁ : ℤ) ∣ (b : ℤ) - r₁ ∧ (m₂ : ℤ) ∣ (b : ℤ) - r₂ ∧
      ∀ n : ℤ, ((m₁ : ℤ) ∣ n - r₁ ∧ (m₂ : ℤ) ∣ n - r₂) ↔
        ((m₁ * m₂ : ℕ) : ℤ) ∣ n - (b : ℤ) := by
  obtain ⟨a₁, _, ha₁⟩ := exists_nat_modEq_int hm₁ r₁
  obtain ⟨a₂, _, ha₂⟩ := exists_nat_modEq_int hm₂ r₂
  let b := (Nat.chineseRemainder hcop a₁ a₂).1
  have hb₁ : (m₁ : ℤ) ∣ (b : ℤ) - r₁ := by
    have h1 : (m₁ : ℤ) ∣ (b : ℤ) - (a₁ : ℤ) :=
      nat_mod_eq_iff_int_dvd.mp (Nat.chineseRemainder hcop a₁ a₂).2.1
    simpa only [sub_add_sub_cancel] using dvd_add h1 ha₁
  have hb₂ : (m₂ : ℤ) ∣ (b : ℤ) - r₂ := by
    have h2 : (m₂ : ℤ) ∣ (b : ℤ) - (a₂ : ℤ) :=
      nat_mod_eq_iff_int_dvd.mp (Nat.chineseRemainder hcop a₁ a₂).2.2
    simpa only [sub_add_sub_cancel] using dvd_add h2 ha₂
  refine ⟨b, hb₁, hb₂, fun n ↦ ?_⟩
  rw [← int_dvd_sub_congr hb₁, ← int_dvd_sub_congr hb₂, Nat.cast_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ (nat_isCoprime_int hcop).mul_dvd h1 h2,
    fun h ↦ ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩⟩

private lemma exists_crt_finset {α : Type*} (s : Finset α) (m : α → ℕ) (r : α → ℤ)
    (hm_pos : ∀ i ∈ s, 0 < m i)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ b : ℕ, ∀ n : ℤ,
      (∀ i ∈ s, (m i : ℤ) ∣ n - r i) ↔ ((∏ i ∈ s, m i : ℕ) : ℤ) ∣ n - (b : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ ↦ by simp⟩
  | insert a s has ih =>
    obtain ⟨b', hb'⟩ := ih (fun i hi ↦ hm_pos i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦
        hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have hcop : Nat.Coprime (m a) (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hpair a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun heq ↦ has (heq ▸ hi))
    obtain ⟨b, _, _, hb_iff⟩ := crt_pair (hm_pos a (Finset.mem_insert_self a s))
      (Finset.prod_pos fun i hi ↦ hm_pos i (Finset.mem_insert_of_mem hi)) hcop (r a) (b' : ℤ)
    refine ⟨b, fun n ↦ ?_⟩
    rw [Finset.prod_insert has, Finset.forall_mem_insert, hb' n, hb_iff n]

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  intro x hxx
  by_contra hnu
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_dvd_iff] at hxx
    exact (Nat.lcm_pos (Nat.pos_of_ne_zero ha.ne_zero)
      (Nat.pos_of_ne_zero hb.ne_zero)).ne' hxx
  have hx1 : x ≠ 1 := fun h1 ↦ hnu (h1 ▸ isUnit_one)
  let p : ℕ := x.minFac
  have hp : p.Prime := Nat.minFac_prime hx1
  have hpp : p * p ∣ Nat.lcm a b := (mul_dvd_mul (Nat.minFac_dvd x) (Nat.minFac_dvd x)).trans hxx
  by_cases hpa : p ∣ a
  · by_cases hpb : p ∣ b
    · rcases hpa with ⟨a', rfl⟩
      rcases hpb with ⟨b', rfl⟩
      rw [Nat.lcm_mul_left] at hpp
      have hp_lcm : p ∣ Nat.lcm a' b' := (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
      have hp_mul : p ∣ a' * b' := hp_lcm.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      rcases hp.prime.dvd_mul.mp hp_mul with h1 | h2
      · exact hp.ne_one (Nat.isUnit_iff.mp (ha p (mul_dvd_mul_left p h1)))
      · exact hp.ne_one (Nat.isUnit_iff.mp (hb p (mul_dvd_mul_left p h2)))
    · have hcop : Nat.Coprime (p * p) b := (hp.coprime_iff_not_dvd.mpr hpb).mul_left
        (hp.coprime_iff_not_dvd.mpr hpb)
      have hpa2 : p * p ∣ a := hcop.dvd_of_dvd_mul_right
        (hpp.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))
      exact hp.ne_one (Nat.isUnit_iff.mp (ha p hpa2))
  · have hcop : Nat.Coprime (p * p) a := (hp.coprime_iff_not_dvd.mpr hpa).mul_left
      (hp.coprime_iff_not_dvd.mpr hpa)
    have hpb2 : p * p ∣ b := hcop.dvd_of_dvd_mul_left
      (hpp.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))
    exact hp.ne_one (Nat.isUnit_iff.mp (hb p hpb2))

private lemma squarefree_finset_prod {α : Type*} (s : Finset α) (f : α → ℕ)
    (hsf : ∀ i ∈ s, Squarefree (f i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) :
    Squarefree (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hpair a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun heq ↦ has (heq ▸ hi))
    exact (Nat.squarefree_mul hcop).mpr ⟨hsf a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hsf i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦
          hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)⟩

private lemma int_dvd_of_prime_dvd_squarefree {g : ℕ} {z : ℤ} (hsf : Squarefree g)
    (h : ∀ p : ℕ, p.Prime → p ∣ g → (p : ℤ) ∣ z) : (g : ℤ) ∣ z := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases hg1 : g = 1
    · rw [hg1, Nat.cast_one]; exact one_dvd z
    · have hg0 : g ≠ 0 := hsf.ne_zero
      let p : ℕ := g.minFac
      have hp : p.Prime := Nat.minFac_prime hg1
      have hpg : p ∣ g := Nat.minFac_dvd g
      let g' : ℕ := g / p
      have hmul : p * g' = g := Nat.mul_div_cancel' hpg
      have hlt : g' < g := Nat.div_lt_self (Nat.pos_of_ne_zero hg0) hp.one_lt
      have hsf' : Squarefree g' := hsf.squarefree_of_dvd ⟨p, by linarith⟩
      have hcop : Nat.Coprime p g' := hp.coprime_iff_not_dvd.mpr fun hpg' ↦
        hp.ne_one (Nat.isUnit_iff.mp (hsf p (hmul ▸ mul_dvd_mul_left p hpg')))
      have hzg' : (g' : ℤ) ∣ z := ih g' hlt hsf' fun q hq hqg' ↦
        h q hq (hqg'.trans ⟨p, by linarith⟩)
      rw [← hmul, Nat.cast_mul]
      exact (nat_isCoprime_int hcop).mul_dvd (h p hp hpg) hzg'

private lemma nat_finset_prod_dvd_of_coprime {α : Type*} (s : Finset α) (f : α → ℕ) (n : ℕ)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hpair a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun heq ↦ has (heq ▸ hi))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun i hi j hj hij ↦
            hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
          (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi)))

/-- Inadmissible divisor tuples yield no solutions `n ∈ [x, 2x]` to the simultaneous CRT
divisibility conditions whenever `K(x) < w(x)` and all shifts stay below `⌈x⌉₊`. -/
theorem crt_characterization_inadmissible {x : ℝ} {σ : Bool} {kStar dStar : ℕ}
    {d d' : Fin (KParam x) → ℕ}
    (hKw : (KParam x : ℝ) < wParam x) (hw0 : 0 ≤ wParam x)
    (hKceil : KParam x < ⌈x⌉₊) (hkceil : σ = false → kStar < ⌈x⌉₊)
    (hd_one : ∀ i : Fin (KParam x), 1 ≤ d i ∧ 1 ≤ d' i)
    (hd_sf : ∀ i : Fin (KParam x), Squarefree (d i) ∧ Squarefree (d' i))
    (hd_cop : ∀ i : Fin (KParam x),
      Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x))
    (hinadm : ¬ IsAdmissibleTuple (KParam x) (primorialW x) kStar dStar d d')
    {n : ℕ} (hn : n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) :
    ¬ (modulusW x ∣ n ∧ dStar ∣ signedShift σ n kStar ∧
      ∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1)) := by
  rintro ⟨_, hdStar_dvd, hlcm_dvd⟩
  have hn_ge : ⌈x⌉₊ ≤ n := (Finset.mem_Icc.mp hn).1
  apply hinadm
  rw [isAdmissibleTuple_def]
  refine ⟨fun i ↦ ⟨(hd_one i).1, (hd_one i).2, (hd_sf i).1, (hd_sf i).2,
    (hd_cop i).1, (hd_cop i).2⟩, ?_, ?_⟩
  · intro i j hij
    by_contra hncop
    let p : ℕ := (Nat.gcd (Nat.lcm (d i) (d' i)) (Nat.lcm (d j) (d' j))).minFac
    have hp_prime : p.Prime := Nat.minFac_prime hncop
    have hpi : p ∣ Nat.lcm (d i) (d' i) := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hpj : p ∣ Nat.lcm (d j) (d' j) := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hp_cop : Nat.Coprime p (primorialW x) :=
      (Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        ((hd_cop i).1.mul_left (hd_cop i).2)).coprime_dvd_left hpi
    have hKp : KParam x < p := by
      exact_mod_cast hKw.trans ((prime_coprime_primorialW_iff hw0 hp_prime).mp hp_cop)
    have hdvd_diff : p ∣ Int.natAbs (((i.1 + 1 : ℕ) : ℤ) - ((j.1 + 1 : ℕ) : ℤ)) :=
      dvd_natAbs_sub_of_dvd_signedShift (hpi.trans (hlcm_dvd i)) (hpj.trans (hlcm_dvd j))
        (fun _ ↦ by have := i.2; omega) (fun _ ↦ by have := j.2; omega)
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have hi := i.2
    have hj := j.2
    exact (Nat.le_of_dvd (by omega) hdvd_diff).not_gt (by omega)
  · intro p _ hpd i hplcm
    have h := dvd_natAbs_sub_of_dvd_signedShift (hpd.trans hdStar_dvd) (hplcm.trans (hlcm_dvd i))
      (fun hσ ↦ (hkceil hσ).trans_le hn_ge) (fun _ ↦ by have := i.2; omega)
    simpa only [Nat.cast_add, Nat.cast_one] using h

/-- Admissible divisor tuples restrict `n ∈ [x, 2x]` to a single residue class modulo
`modulusW x * tupleLcm dStar d d'`, represented by a multiple `b` of `modulusW x`. -/
theorem crt_characterization_admissible {x : ℝ} {σ : Bool} {kStar dStar : ℕ}
    {d d' : Fin (KParam x) → ℕ}
    (hKceil : KParam x < ⌈x⌉₊) (hkceil : σ = false → kStar < ⌈x⌉₊)
    (hdStar_pos : 1 ≤ dStar) (hdStar_sf : Squarefree dStar)
    (hdStar_cop : Nat.Coprime dStar (primorialW x))
    (hadm : IsAdmissibleTuple (KParam x) (primorialW x) kStar dStar d d') :
    ∃ b : ℕ, modulusW x ∣ b ∧
      ∀ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        (modulusW x ∣ n ∧ dStar ∣ signedShift σ n kStar ∧
          ∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1)) ↔
        n % (modulusW x * tupleLcm dStar d d') = b % (modulusW x * tupleLcm dStar d d') := by
  rw [isAdmissibleTuple_def] at hadm
  rcases hadm with ⟨h1, hpair, hdStar_compat⟩
  let m : Fin (KParam x) → ℕ := fun i ↦ Nat.lcm (d i) (d' i)
  let Q : ℕ := ∏ i : Fin (KParam x), m i
  have hm_pos : ∀ i : Fin (KParam x), 0 < m i := fun i ↦
    Nat.lcm_pos (by have := (h1 i).1; omega) (by have := (h1 i).2.1; omega)
  have hm_cop : ∀ i : Fin (KParam x), Nat.Coprime (m i) (primorialW x) := fun i ↦
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      ((h1 i).2.2.2.2.1.mul_left (h1 i).2.2.2.2.2)
  have hQ_pos : 0 < Q := Finset.prod_pos fun i _ ↦ hm_pos i
  have hQ_cop : Nat.Coprime Q (primorialW x) := Nat.Coprime.prod_left fun i _ ↦ hm_cop i
  obtain ⟨bQ, hbQ⟩ := exists_crt_finset (Finset.univ : Finset (Fin (KParam x))) m
    (fun i ↦ -signedOffset σ (i.1 + 1)) (fun i _ ↦ hm_pos i) (fun i _ j _ hij ↦ hpair hij)
  let g : ℕ := Nat.gcd dStar Q
  let dStar' : ℕ := dStar / g
  have hg_dvd_dStar : g ∣ dStar := Nat.gcd_dvd_left dStar Q
  have hg_dvd_Q : g ∣ Q := Nat.gcd_dvd_right dStar Q
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_dStar (by omega)
  have hg_mul : g * dStar' = dStar := Nat.mul_div_cancel' hg_dvd_dStar
  have hdStar'_dvd : dStar' ∣ dStar := ⟨g, by rw [mul_comm]; exact hg_mul.symm⟩
  have hdStar'_cop_Q : Nat.Coprime dStar' Q := by
    by_contra hncop
    let p : ℕ := (Nat.gcd dStar' Q).minFac
    have hp : p.Prime := Nat.minFac_prime hncop
    have hpd' : p ∣ dStar' := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hpg : p ∣ g := Nat.dvd_gcd (hpd'.trans hdStar'_dvd)
      ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _))
    exact hp.ne_one (Nat.isUnit_iff.mp (hdStar_sf p (hg_mul ▸ mul_dvd_mul hpg hpd')))
  have hg_cop_dStar' : Nat.Coprime g dStar' := (hdStar'_cop_Q.coprime_dvd_right hg_dvd_Q).symm
  have hL_eq : tupleLcm dStar d d' = Q * dStar' := by
    rw [tupleLcm_def]
    exact Nat.eq_of_mul_eq_mul_left hg_pos <| by
      rw [Nat.gcd_mul_lcm, ← hg_mul]; ring
  have hg_dvd_bQ : (g : ℤ) ∣ (bQ : ℤ) + signedOffset σ kStar := by
    refine int_dvd_of_prime_dvd_squarefree (hdStar_sf.squarefree_of_dvd hg_dvd_dStar)
      fun p hp hpg ↦ ?_
    obtain ⟨i, _, hpmi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp (hpg.trans hg_dvd_Q)
    have hdiff_int : (p : ℤ) ∣ (kStar : ℤ) - ((i : ℕ) + 1 : ℤ) :=
      Int.natCast_dvd.mpr (hdStar_compat p hp (hpg.trans hg_dvd_dStar) i hpmi)
    have hdiff_off : (p : ℤ) ∣ signedOffset σ kStar - signedOffset σ (i.1 + 1) := by
      cases σ
      · simpa only [signedOffset, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one,
          sub_neg_eq_add, show -(kStar : ℤ) + ((i : ℕ) + 1 : ℤ) =
            -((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)) by ring] using hdiff_int.neg_right
      · simpa only [signedOffset, ↓reduceIte, Nat.cast_add, Nat.cast_one] using hdiff_int
    have hbQ_i : (m i : ℤ) ∣ (bQ : ℤ) + signedOffset σ (i.1 + 1) := by
      have hall := (hbQ (bQ : ℤ)).mpr (by simp) i (Finset.mem_univ i)
      simpa only [sub_neg_eq_add] using hall
    have heq : (bQ : ℤ) + signedOffset σ kStar =
        ((bQ : ℤ) + signedOffset σ (i.1 + 1)) +
          (signedOffset σ kStar - signedOffset σ (i.1 + 1)) := by ring
    rw [heq]
    exact dvd_add ((Int.natCast_dvd_natCast.mpr hpmi).trans hbQ_i) hdiff_off
  have hdStar'_pos : 0 < dStar' := Nat.pos_of_dvd_of_pos hdStar'_dvd (by omega)
  obtain ⟨bL, _, _, hbL_iff⟩ := crt_pair hQ_pos hdStar'_pos hdStar'_cop_Q.symm
    (bQ : ℤ) (-signedOffset σ kStar)
  have hL_cop_W : Nat.Coprime (modulusW x) (tupleLcm dStar d d') := by
    rw [modulusW_eq_primorialW_pow, hL_eq]
    exact (hQ_cop.mul_left (hdStar_cop.coprime_dvd_left hdStar'_dvd)).symm.pow_left 4
  obtain ⟨b, hb_W_int, _, hb_iff⟩ := crt_pair (modulusW_pos x) (hL_eq ▸ mul_pos hQ_pos hdStar'_pos)
    hL_cop_W 0 (bL : ℤ)
  have hb_W : modulusW x ∣ b := Int.natCast_dvd_natCast.mp (by simpa only [sub_zero] using hb_W_int)
  refine ⟨b, hb_W, fun n hn ↦ ?_⟩
  have hn_ge : ⌈x⌉₊ ≤ n := (Finset.mem_Icc.mp hn).1
  rw [nat_mod_eq_iff_int_dvd, ← hb_iff (n : ℤ), sub_zero, Int.natCast_dvd_natCast, hL_eq,
    ← hbL_iff (n : ℤ), sub_neg_eq_add,
    dvd_signedShift_int_iff (fun hσ ↦ (hkceil hσ).le.trans hn_ge)]
  have hall_i :
      (∀ i : Fin (KParam x), m i ∣ signedShift σ n (i.1 + 1)) ↔ (Q : ℤ) ∣ (n : ℤ) - (bQ : ℤ) := by
    rw [← hbQ (n : ℤ)]
    exact ⟨fun h i _ ↦ by
      simpa only [sub_neg_eq_add] using
        (dvd_signedShift_int_iff (fun _ ↦ by have := i.2; omega)).mp (h i),
      fun h i ↦ (dvd_signedShift_int_iff (fun _ ↦ by have := i.2; omega)).mpr
        (by simpa only [sub_neg_eq_add] using h i (Finset.mem_univ i))⟩
  rw [hall_i]
  constructor
  · rintro ⟨hWn, hdSn, hQn⟩
    exact ⟨hWn, hQn, (Int.natCast_dvd_natCast.mpr hdStar'_dvd).trans hdSn⟩
  · rintro ⟨hWn, hQn, hd'n⟩
    have hgn : (g : ℤ) ∣ (n : ℤ) + signedOffset σ kStar := by
      have hsub : (g : ℤ) ∣ (n : ℤ) - (bQ : ℤ) := (Int.natCast_dvd_natCast.mpr hg_dvd_Q).trans hQn
      have heq : (n : ℤ) + signedOffset σ kStar =
          ((n : ℤ) - (bQ : ℤ)) + ((bQ : ℤ) + signedOffset σ kStar) := by ring
      rw [heq]
      exact dvd_add hsub hg_dvd_bQ
    have hdSn : (dStar : ℤ) ∣ (n : ℤ) + signedOffset σ kStar := by
      rw [← hg_mul, Nat.cast_mul]
      exact (nat_isCoprime_int hg_cop_dStar').mul_dvd hgn hd'n
    exact ⟨hWn, hdSn, hQn⟩

private noncomputable def tupleWeight (η : ℝ → ℝ) (x A : ℝ) (d d' : Fin (KParam x) → ℕ) : ℝ :=
  ∏ i : Fin (KParam x),
    (ArithmeticFunction.moebius (d i) : ℝ) * (ArithmeticFunction.moebius (d' i) : ℝ) *
      η (Real.log (d i) / Real.log (RParam x A (i.1 + 1))) *
      η (Real.log (d' i) / Real.log (RParam x A (i.1 + 1)))

private lemma prod_Icc_one_eq_prod_fin {K : ℕ} (f : ℕ → ℝ) :
    ∏ k ∈ Finset.Icc 1 K, f k = ∏ i : Fin K, f (i.1 + 1) := by
  symm
  refine Finset.prod_bij (fun i _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
    (fun _ _ _ _ hij ↦ Fin.ext (by omega))
    (fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma sieveSum_eq_sum_boundedTuples (η : ℝ → ℝ) (σ : Bool) {x : ℝ} (hx : 0 ≤ x) (A : ℝ)
    (kStar dStar : ℕ) :
    sieveSum η σ x A kStar dStar =
      ∑ d ∈ boundedTuples x A, ∑ d' ∈ boundedTuples x A,
        if ∀ i : Fin (KParam x),
            Squarefree (d i) ∧ Squarefree (d' i) ∧
            Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x) then
          tupleWeight η x A d d' *
            (((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
              modulusW x ∣ n ∧ dStar ∣ signedShift σ n kStar ∧
              ∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1))).card : ℝ)
        else 0 := by
  classical
  let coeff : Fin (KParam x) → ℕ → ℝ := fun i u ↦
    (ArithmeticFunction.moebius u : ℝ) * η (Real.log u / Real.log (RParam x A (i.1 + 1)))
  have hfactor : ∀ (i : Fin (KParam x)) (m : ℕ),
      sieveFactor η x A (i.1 + 1) m =
        ∑ u ∈ Finset.Icc 1 ⌊RParam x A (i.1 + 1)⌋₊,
          if Squarefree u ∧ Nat.Coprime u (primorialW x) ∧ u ∣ m then coeff i u else 0 := by
    intro i m
    rw [sieveFactor_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hsf : Squarefree u
    · by_cases hc : Nat.Coprime u (primorialW x) ∧ u ∣ m <;> simp [hsf, hc, coeff]
    · simp [hsf, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
  have hterm : ∀ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
      (if dStar ∣ signedShift σ n kStar then sieveWeight η σ x A n else 0) =
        ∑ d ∈ boundedTuples x A, ∑ d' ∈ boundedTuples x A,
          if (∀ i : Fin (KParam x),
                Squarefree (d i) ∧ Squarefree (d' i) ∧
                Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x)) ∧
              modulusW x ∣ n ∧ dStar ∣ signedShift σ n kStar ∧
              (∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1)) then
            tupleWeight η x A d d'
          else 0 := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hnlo, hnhi⟩
    have hxn : x ≤ (n : ℝ) := Nat.ceil_le.mp hnlo
    have hn2x : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith)).mp hnhi
    rw [sieveWeight_def]
    by_cases hcond : modulusW x ∣ n ∧ dStar ∣ signedShift σ n kStar
    · rw [ite_eq_left hcond.2, ite_eq_left ⟨hxn, hn2x, hcond.1⟩, prod_Icc_one_eq_prod_fin]
      have hsq :
          (∏ i : Fin (KParam x), (sieveFactor η x A (i.1 + 1) (signedShift σ n (i.1 + 1))) ^ 2) =
            (∏ i : Fin (KParam x), sieveFactor η x A (i.1 + 1) (signedShift σ n (i.1 + 1))) *
              (∏ i : Fin (KParam x), sieveFactor η x A (i.1 + 1) (signedShift σ n (i.1 + 1))) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ sq _
      rw [hsq]
      simp_rw [hfactor]
      rw [Finset.prod_univ_sum, ← boundedTuples_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      by_cases hvalid :
          (∀ i : Fin (KParam x),
            Squarefree (d i) ∧ Squarefree (d' i) ∧
            Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x)) ∧
          (∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1))
      · rw [ite_eq_left ⟨hvalid.1, hcond.1, hcond.2, hvalid.2⟩]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hlcm := Nat.lcm_dvd_iff.mp (hvalid.2 i)
        rw [ite_eq_left ⟨(hvalid.1 i).1, (hvalid.1 i).2.2.1, hlcm.1⟩,
          ite_eq_left ⟨(hvalid.1 i).2.1, (hvalid.1 i).2.2.2, hlcm.2⟩]
        dsimp only [coeff]; ring
      · rw [ite_eq_right (fun h ↦ hvalid ⟨h.1, h.2.2.2⟩)]
        have hex : ∃ i : Fin (KParam x),
            ¬ ((Squarefree (d i) ∧ Nat.Coprime (d i) (primorialW x) ∧
                  d i ∣ signedShift σ n (i.1 + 1)) ∧
               (Squarefree (d' i) ∧ Nat.Coprime (d' i) (primorialW x) ∧
                  d' i ∣ signedShift σ n (i.1 + 1))) := by
          by_contra hall
          push Not at hall
          exact hvalid ⟨fun i ↦ ⟨(hall i).1.1, (hall i).2.1, (hall i).1.2.1, (hall i).2.2.1⟩,
            fun i ↦ Nat.lcm_dvd (hall i).1.2.2 (hall i).2.2.2⟩
        rcases hex with ⟨i, hi⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        by_cases h1 : Squarefree (d i) ∧ Nat.Coprime (d i) (primorialW x) ∧
            d i ∣ signedShift σ n (i.1 + 1)
        · rw [ite_eq_right (fun h2 ↦ hi ⟨h1, h2⟩), mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    · have hlhs : (if dStar ∣ signedShift σ n kStar then
          if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧ modulusW x ∣ n then
            ∏ k ∈ Finset.Icc 1 (KParam x), (sieveFactor η x A k (signedShift σ n k)) ^ 2
          else 0 else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h2.2.2, h1⟩ hcond
        · rfl
        · rfl
      rw [hlhs]
      exact (Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun d' _ ↦
        ite_eq_right fun h ↦ hcond ⟨h.2.1, h.2.2.1⟩).symm
  rw [sieveSum_def, Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ ↦ ?_
  by_cases hbasic : ∀ i : Fin (KParam x),
      Squarefree (d i) ∧ Squarefree (d' i) ∧
      Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x)
  · rw [ite_eq_left hbasic, mul_comm (tupleWeight _ _ _ _ _), ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ if_congr (and_iff_right hbasic) rfl rfl
  · rw [ite_eq_right hbasic]
    exact Finset.sum_eq_zero fun n _ ↦ ite_eq_right fun h ↦ hbasic h.1

private lemma abs_tupleWeight_gevreyAutoconvBumpTilted_le_one {x A : ℝ}
    (hR2 : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ RParam x A k)
    {d d' : Fin (KParam x) → ℕ} (hd : d ∈ boundedTuples x A) (hd' : d' ∈ boundedTuples x A) :
    |tupleWeight gevreyAutoconvBumpTilted x A d d'| ≤ 1 := by
  dsimp only [tupleWeight]
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have hmu_le : ∀ m : ℕ, |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := fun m ↦ by
    have hzm : |ArithmeticFunction.moebius m| ≤ 1 := by
      by_cases hsf : Squarefree m
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
    exact_mod_cast hzm
  have heta_le : ∀ {m : ℕ}, 1 ≤ m →
      |gevreyAutoconvBumpTilted (Real.log m / Real.log (RParam x A (i.1 + 1)))| ≤ 1 := by
    intro m hm1
    have hRge : (2 : ℝ) ≤ RParam x A (i.1 + 1) := hR2 (i.1 + 1) (by omega)
    have hu : 0 ≤ Real.log (m : ℝ) / Real.log (RParam x A (i.1 + 1)) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hm1)) (Real.log_pos (by linarith)).le
    rw [abs_of_nonneg (gevreyAutoconvBumpTilted_nonneg _), gevreyAutoconvBumpTilted_def]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) (gevreyAutoconvBump_le_one _)
      (gevreyAutoconvBump_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [abs_mul, abs_mul, abs_mul]
  exact (mul_le_mul (mul_le_mul (mul_le_mul (hmu_le (d i)) (hmu_le (d' i)) (abs_nonneg _)
    zero_le_one) (heta_le (mem_boundedTuples_iff.mp hd i).1) (abs_nonneg _) (by positivity))
    (heta_le (mem_boundedTuples_iff.mp hd' i).1) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma eventually_crt_setup {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      2 ≤ x ∧ (KParam x : ℝ) < wParam x ∧ 2 ≤ wParam x ∧
      (∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ RParam x A k) ∧
      KParam x < ⌈x⌉₊ ∧ KPlusParam x < (⌈x⌉₊ : ℝ) ∧
      ((boundedTuples x A).card : ℝ) ^ 2 ≤ x ^ (3 / 100 : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_KParam_lt_wParam,
    eventually_two_le_wParam, eventually_wParam_le_RParam hA, eventually_prod_RParam_sq_le hA]
    with x hx2 hKw hw2 hwR hprod
  have hx1 : 1 < x := by linarith
  have hR2 : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ RParam x A k := fun k hk ↦ hw2.trans (hwR k hk)
  have hw_lt_x : wParam x < x := by
    rw [wParam_def]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
  have hKceil : KParam x < ⌈x⌉₊ := by
    exact_mod_cast (hKw.trans hw_lt_x).trans_le (Nat.le_ceil x)
  have hKPlus_lt : KPlusParam x < (⌈x⌉₊ : ℝ) := by
    rw [KPlusParam_def]
    have hpow := Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num : (1 / 100 : ℝ) < 1)
    rw [Real.rpow_one] at hpow
    exact hpow.trans_le (Nat.le_ceil x)
  have hcard_sq : ((boundedTuples x A).card : ℝ) ^ 2 ≤ x ^ (3 / 100 : ℝ) := by
    rw [card_boundedTuples, Nat.cast_prod, ← Finset.prod_pow]
    have hle : (∏ i : Fin (KParam x), ((⌊RParam x A (i.1 + 1)⌋₊ : ℝ) ^ 2)) ≤
        ∏ i : Fin (KParam x), (RParam x A (i.1 + 1)) ^ 2 :=
      Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (RParam_pos hx1 _).le) 2
    rw [← prod_Icc_one_eq_prod_fin (fun k ↦ RParam x A k ^ 2)] at hle
    exact hle.trans hprod
  exact ⟨hx2, hKw, hw2, hR2, hKceil, hKPlus_lt, hcard_sq⟩

/-- Main CRT approximation for `sieveSum` with `gevreyAutoconvBumpTilted`: uniformly for `0 ≤ A`,
`1 ≤ kStar ≤ KPlusParam x`, and squarefree `dStar ≥ 1` coprime to `primorialW x`,
`|P_{kStar}(dStar) - (x / W) * sieveMainTerm| ≤ 2 * x ^ (3 / 100)`. -/
theorem eventually_sieveSum_crt_approx {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ (σ : Bool) (kStar : ℕ), 1 ≤ kStar →
      (kStar : ℝ) ≤ KPlusParam x → ∀ dStar : ℕ, 1 ≤ dStar → Squarefree dStar →
      Nat.Coprime dStar (primorialW x) →
      |sieveSum gevreyAutoconvBumpTilted σ x A kStar dStar -
        (x / (modulusW x : ℝ)) * sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar| ≤
        2 * x ^ (3 / 100 : ℝ) := by
  filter_upwards [eventually_crt_setup hA] with x ⟨hx2, hKw, hw2, hR2, hKceil, hKPlus, hcard_sq⟩
  have hx0 : 0 ≤ x := by linarith
  have hw0 : 0 ≤ wParam x := by linarith
  intro σ kStar _ hkPlus dStar hdStar_pos hdStar_sf hdStar_cop
  have hkceil : kStar < ⌈x⌉₊ := by exact_mod_cast hkPlus.trans_lt hKPlus
  rw [sieveSum_eq_sum_boundedTuples gevreyAutoconvBumpTilted σ hx0 A kStar dStar,
    sieveMainTerm_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hbound :
      |∑ d ∈ boundedTuples x A,
        ((∑ d' ∈ boundedTuples x A,
          if ∀ i : Fin (KParam x),
              Squarefree (d i) ∧ Squarefree (d' i) ∧
              Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x) then
            tupleWeight gevreyAutoconvBumpTilted x A d d' *
              (((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
                modulusW x ∣ n ∧ dStar ∣ signedShift σ n kStar ∧
                ∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1))).card : ℝ)
          else 0) -
        (x / (modulusW x : ℝ)) * ∑ d' ∈ boundedTuples x A,
          if IsAdmissibleTuple (KParam x) (primorialW x) kStar dStar d d' then
            tupleWeight gevreyAutoconvBumpTilted x A d d' / (tupleLcm dStar d d' : ℝ)
          else 0)| ≤
        ∑ _d ∈ boundedTuples x A, ∑ _d' ∈ boundedTuples x A, (2 : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d' hd' ↦ ?_)
    by_cases hadm : IsAdmissibleTuple (KParam x) (primorialW x) kStar dStar d d'
    · have hbasic : ∀ i : Fin (KParam x),
          Squarefree (d i) ∧ Squarefree (d' i) ∧
          Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x) := fun i ↦ by
        rcases ((isAdmissibleTuple_def _ _ _ _ _ _).mp hadm).1 i with ⟨_, _, s1, s2, c1, c2⟩
        exact ⟨s1, s2, c1, c2⟩
      rw [ite_eq_left hbasic, ite_eq_left hadm]
      obtain ⟨b, _, hb_iff⟩ := crt_characterization_admissible (σ := σ) hKceil (fun _ ↦ hkceil)
        hdStar_pos hdStar_sf hdStar_cop hadm
      have hfilt :
          (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
            modulusW x ∣ n ∧ dStar ∣ signedShift σ n kStar ∧
            ∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1)) =
          (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
            n % (modulusW x * tupleLcm dStar d d') = b % (modulusW x * tupleLcm dStar d d')) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hn, h⟩ ↦ ⟨hn, (hb_iff n hn).mp h⟩, fun ⟨hn, h⟩ ↦ ⟨hn, (hb_iff n hn).mpr h⟩⟩
      rw [hfilt, show (x / (modulusW x : ℝ)) *
          (tupleWeight gevreyAutoconvBumpTilted x A d d' / (tupleLcm dStar d d' : ℝ)) =
          tupleWeight gevreyAutoconvBumpTilted x A d d' *
            (x / ((modulusW x * tupleLcm dStar d d' : ℕ) : ℝ)) by rw [Nat.cast_mul]; ring,
        ← mul_sub, abs_mul]
      have hq_pos : 0 < modulusW x * tupleLcm dStar d d' :=
        mul_pos (modulusW_pos x) (tupleLcm_pos (by omega) fun i ↦
          ⟨(mem_boundedTuples_iff.mp hd i).1, (mem_boundedTuples_iff.mp hd' i).1⟩)
      exact (mul_le_mul (abs_tupleWeight_gevreyAutoconvBumpTilted_le_one hR2 hd hd')
        (abs_card_filter_mod_sub_div_le hx0 hq_pos b) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 2)
    · rw [ite_eq_right hadm, mul_zero, sub_zero]
      by_cases hbasic : ∀ i : Fin (KParam x),
          Squarefree (d i) ∧ Squarefree (d' i) ∧
          Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x)
      · rw [ite_eq_left hbasic]
        have hempty :
            (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
              modulusW x ∣ n ∧ dStar ∣ signedShift σ n kStar ∧
              ∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1)) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun n hn ↦
            crt_characterization_inadmissible hKw hw0 hKceil (fun _ ↦ hkceil)
              (fun i ↦ ⟨(mem_boundedTuples_iff.mp hd i).1, (mem_boundedTuples_iff.mp hd' i).1⟩)
              (fun i ↦ ⟨(hbasic i).1, (hbasic i).2.1⟩)
              (fun i ↦ ⟨(hbasic i).2.2.1, (hbasic i).2.2.2⟩) hadm hn
        rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, abs_zero]; norm_num
      · rw [ite_eq_right hbasic, abs_zero]; norm_num
  have heval :
      (∑ _d ∈ boundedTuples x A, ∑ _d' ∈ boundedTuples x A, (2 : ℝ)) =
        2 * ((boundedTuples x A).card : ℝ) ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  exact hbound.trans (heval.le.trans (by linarith))

end CRTExpansion

/-! ### 4. CRT Lifting and Prime-Power Cancellation -/

section PrimePowerCancellation

private lemma crt_lift_filter_card {x : ℝ} (hx : 0 ≤ x) {σ : Bool} {kStar q g M' b : ℕ}
    (hkceil : σ = false → kStar < ⌈x⌉₊)
    (hg_pos : 0 < g) (hg_dvd_q : g ∣ q) (hq_pos : 0 < q) (hM'_pos : 0 < M')
    (hcop : Nat.Coprime (q / g) M')
    (hcons : (g : ℤ) ∣ ((b % q : ℕ) : ℤ) + signedOffset σ kStar) :
    |(((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
        n % q = b % q ∧ (g * M') ∣ signedShift σ n kStar)).card : ℝ) -
      x / ((q * M' : ℕ) : ℝ)| ≤ 2 := by
  let b₀ : ℕ := b % q
  have hb₀_lt : b₀ < q := Nat.mod_lt b hq_pos
  rcases hcons with ⟨c, hc⟩
  obtain ⟨r₀, hr₀_lt, hr₀_iff⟩ := exists_mod_of_affine_dvd hM'_pos hcop c
  let b₁ : ℕ := q * r₀ + b₀
  have hb₁_lt : b₁ < q * M' := by
    have hmul : q * (r₀ + 1) ≤ q * M' := Nat.mul_le_mul_left q hr₀_lt
    rw [mul_add, mul_one] at hmul; omega
  have hq_eq : g * (q / g) = q := Nat.mul_div_cancel' hg_dvd_q
  have hgZ_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hqZ : (q : ℤ) = (g : ℤ) * ((q / g : ℕ) : ℤ) := by exact_mod_cast hq_eq.symm
  have hfilt :
      (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
        n % q = b % q ∧ (g * M') ∣ signedShift σ n kStar) =
      (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
        n % (q * M') = b₁ % (q * M')) := by
    ext n
    simp only [Finset.mem_filter, Nat.mod_eq_of_lt hb₁_lt]
    refine ⟨fun ⟨hn, hmod, hdvd⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, hmod⟩ ↦ ⟨hn, ?_, ?_⟩⟩
    · have hn_ge : ⌈x⌉₊ ≤ n := (Finset.mem_Icc.mp hn).1
      rw [dvd_signedShift_int_iff (fun hσ ↦ (hkceil hσ).le.trans hn_ge), Nat.cast_mul] at hdvd
      have hn_div : q * (n / q) + b₀ = n := by
        dsimp only [b₀]; rw [← hmod]; exact Nat.div_add_mod n q
      have hnZ : (n : ℤ) = (q : ℤ) * ((n / q : ℕ) : ℤ) + (b₀ : ℤ) := by exact_mod_cast hn_div.symm
      have heq : (n : ℤ) + signedOffset σ kStar =
          (g : ℤ) * (((q / g : ℕ) : ℤ) * ((n / q : ℕ) : ℤ) + c) := by
        rw [hnZ, add_assoc, hc, hqZ]; ring
      have hr_mod : (n / q) % M' = r₀ :=
        (hr₀_iff (n / q)).mp ((mul_dvd_mul_iff_left hgZ_ne).mp (heq ▸ hdvd))
      have hdecomp : (q * M') * ((n / q) / M') + b₁ = n := by
        have h1 : M' * ((n / q) / M') + r₀ = n / q := by
          rw [← hr_mod]; exact Nat.div_add_mod (n / q) M'
        dsimp only [b₁]
        calc (q * M') * ((n / q) / M') + (q * r₀ + b₀)
            = q * (M' * ((n / q) / M') + r₀) + b₀ := by ring
          _ = n := by rw [h1, hn_div]
      rw [← hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hb₁_lt]
    · have hdecomp : (q * M') * (n / (q * M')) + b₁ = n := by
        rw [← hmod]; exact Nat.div_add_mod n (q * M')
      have hq_decomp : q * (M' * (n / (q * M')) + r₀) + b₀ = n := by
        dsimp only [b₁] at hdecomp; linarith
      rw [← hq_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hb₀_lt]
    · have hn_ge : ⌈x⌉₊ ≤ n := (Finset.mem_Icc.mp hn).1
      rw [dvd_signedShift_int_iff (fun hσ ↦ (hkceil hσ).le.trans hn_ge), Nat.cast_mul]
      have hdecomp : (q * M') * (n / (q * M')) + b₁ = n := by
        rw [← hmod]; exact Nat.div_add_mod n (q * M')
      let r : ℕ := M' * (n / (q * M')) + r₀
      have hM'_dvd : (M' : ℤ) ∣ ((q / g : ℕ) : ℤ) * (r : ℤ) + c :=
        (hr₀_iff r).mpr (by dsimp only [r]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt])
      have hnZ : (n : ℤ) = (q : ℤ) * (r : ℤ) + (b₀ : ℤ) := by
        have : q * r + b₀ = n := by dsimp only [r, b₁] at hdecomp ⊢; linarith
        exact_mod_cast this.symm
      have heq : (n : ℤ) + signedOffset σ kStar = (g : ℤ) * (((q / g : ℕ) : ℤ) * (r : ℤ) + c) := by
        rw [hnZ, add_assoc, hc, hqZ]; ring
      rw [heq]
      exact mul_dvd_mul_left (g : ℤ) hM'_dvd
  rw [hfilt]
  exact abs_card_filter_mod_sub_div_le hx (mul_pos hq_pos hM'_pos) b₁

private lemma crt_lift_inconsistent_empty {x : ℝ} {σ : Bool} {kStar q g M' b : ℕ}
    (hkceil : σ = false → kStar < ⌈x⌉₊) (hg_dvd_q : g ∣ q)
    (hincons : ¬ (g : ℤ) ∣ ((b % q : ℕ) : ℤ) + signedOffset σ kStar) :
    (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
      n % q = b % q ∧ (g * M') ∣ signedShift σ n kStar) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  rintro n hn ⟨hmod, hdvd⟩
  have hn_ge : ⌈x⌉₊ ≤ n := (Finset.mem_Icc.mp hn).1
  rw [dvd_signedShift_int_iff (fun hσ ↦ (hkceil hσ).le.trans hn_ge), Nat.cast_mul] at hdvd
  have hn_div : q * (n / q) + b % q = n := by rw [← hmod]; exact Nat.div_add_mod n q
  have hnZ : (n : ℤ) = (q : ℤ) * ((n / q : ℕ) : ℤ) + ((b % q : ℕ) : ℤ) := by
    exact_mod_cast hn_div.symm
  apply hincons
  rw [show ((b % q : ℕ) : ℤ) + signedOffset σ kStar =
      ((n : ℤ) + signedOffset σ kStar) - (q : ℤ) * ((n / q : ℕ) : ℤ) by linarith]
  exact dvd_sub ((dvd_mul_right _ _).trans hdvd)
    ((Int.natCast_dvd_natCast.mpr hg_dvd_q).trans (dvd_mul_right (q : ℤ) _))

private lemma abs_sub_div_le_four {a b c d : ℝ} (hd : 1 ≤ d)
    (ha : |a - c / d| ≤ 2) (hb : |b - c| ≤ 2) : |a - b / d| ≤ 4 := by
  have hd_pos : 0 < d := by linarith
  have hb' : |b / d - c / d| ≤ 2 := by
    rw [← sub_div, abs_div, abs_of_pos hd_pos]
    exact (div_le_self (abs_nonneg _) hd).trans hb
  calc |a - b / d| = |(a - c / d) - (b / d - c / d)| := by ring_nf
    _ ≤ |a - c / d| + |b / d - c / d| := abs_sub _ _
    _ ≤ 2 + 2 := add_le_add ha hb'
    _ = 4 := by norm_num

private lemma sieveSum_ratio_diff_bound {x A : ℝ} (hx0 : 0 ≤ x)
    (hR2 : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ RParam x A k)
    (hcard_sq : ((boundedTuples x A).card : ℝ) ^ 2 ≤ x ^ (3 / 100 : ℝ))
    (σ : Bool) (kStar M R D : ℕ)
    (hpair_bound : ∀ d ∈ boundedTuples x A, ∀ d' ∈ boundedTuples x A,
      (∀ i : Fin (KParam x),
        Squarefree (d i) ∧ Squarefree (d' i) ∧
        Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x)) →
      |(((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
          modulusW x ∣ n ∧ M ∣ signedShift σ n kStar ∧
          ∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1))).card : ℝ) -
        (((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
          modulusW x ∣ n ∧ R ∣ signedShift σ n kStar ∧
          ∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1))).card : ℝ) /
          (D : ℝ)| ≤ 4) :
    |sieveSum gevreyAutoconvBumpTilted σ x A kStar M -
      sieveSum gevreyAutoconvBumpTilted σ x A kStar R / (D : ℝ)| ≤ 4 * x ^ (3 / 100 : ℝ) := by
  rw [sieveSum_eq_sum_boundedTuples gevreyAutoconvBumpTilted σ hx0 A kStar M,
    sieveSum_eq_sum_boundedTuples gevreyAutoconvBumpTilted σ hx0 A kStar R,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  have hbound :
      |∑ d ∈ boundedTuples x A,
        ((∑ d' ∈ boundedTuples x A,
          if ∀ i : Fin (KParam x),
              Squarefree (d i) ∧ Squarefree (d' i) ∧
              Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x) then
            tupleWeight gevreyAutoconvBumpTilted x A d d' *
              (((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
                modulusW x ∣ n ∧ M ∣ signedShift σ n kStar ∧
                ∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1))).card : ℝ)
          else 0) -
        (∑ d' ∈ boundedTuples x A,
          if ∀ i : Fin (KParam x),
              Squarefree (d i) ∧ Squarefree (d' i) ∧
              Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x) then
            tupleWeight gevreyAutoconvBumpTilted x A d d' *
              (((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
                modulusW x ∣ n ∧ R ∣ signedShift σ n kStar ∧
                ∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1))).card : ℝ)
          else 0) / (D : ℝ))| ≤
        ∑ _d ∈ boundedTuples x A, ∑ _d' ∈ boundedTuples x A, (4 : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d' hd' ↦ ?_)
    by_cases hbasic : ∀ i : Fin (KParam x),
        Squarefree (d i) ∧ Squarefree (d' i) ∧
        Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x)
    · rw [ite_eq_left hbasic, ite_eq_left hbasic, mul_div_assoc, ← mul_sub, abs_mul]
      exact (mul_le_mul (abs_tupleWeight_gevreyAutoconvBumpTilted_le_one hR2 hd hd')
        (hpair_bound d hd d' hd' hbasic) (abs_nonneg _) zero_le_one).trans_eq (one_mul 4)
    · rw [ite_eq_right hbasic, ite_eq_right hbasic, zero_div, sub_self, abs_zero]
      norm_num
  have heval :
      (∑ _d ∈ boundedTuples x A, ∑ _d' ∈ boundedTuples x A, (4 : ℝ)) =
        4 * ((boundedTuples x A).card : ℝ) ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  exact hbound.trans (heval.le.trans (by linarith))

private lemma filter_Icc_nonpairwise_empty {x A : ℝ} {σ : Bool} {kStar T : ℕ}
    {d d' : Fin (KParam x) → ℕ}
    (hKw : (KParam x : ℝ) < wParam x) (hw0 : 0 ≤ wParam x)
    (hKceil : KParam x < ⌈x⌉₊) (hkceil : σ = false → kStar < ⌈x⌉₊)
    (hd : d ∈ boundedTuples x A) (hd' : d' ∈ boundedTuples x A)
    (hbasic : ∀ i : Fin (KParam x),
      Squarefree (d i) ∧ Squarefree (d' i) ∧
      Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x))
    (hnpair : ¬ Pairwise (fun i j : Fin (KParam x) ↦
      Nat.Coprime (Nat.lcm (d i) (d' i)) (Nat.lcm (d j) (d' j)))) :
    (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
      modulusW x ∣ n ∧ T ∣ signedShift σ n kStar ∧
      ∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1)) = ∅ := by
  have hinadm : ¬ IsAdmissibleTuple (KParam x) (primorialW x) kStar 1 d d' := by
    rw [isAdmissibleTuple_def]; exact fun h ↦ hnpair h.2.1
  rw [Finset.filter_eq_empty_iff]
  rintro n hn ⟨hW, _, hall⟩
  exact crt_characterization_inadmissible hKw hw0 hKceil hkceil
    (fun i ↦ ⟨(mem_boundedTuples_iff.mp hd i).1, (mem_boundedTuples_iff.mp hd' i).1⟩)
    (fun i ↦ ⟨(hbasic i).1, (hbasic i).2.1⟩)
    (fun i ↦ ⟨(hbasic i).2.2.1, (hbasic i).2.2.2⟩) hinadm hn ⟨hW, one_dvd _, hall⟩

private lemma exists_crt_base {x A : ℝ} {σ : Bool} {kStar : ℕ} {d d' : Fin (KParam x) → ℕ}
    (hKceil : KParam x < ⌈x⌉₊) (hkceil : σ = false → kStar < ⌈x⌉₊)
    (hd : d ∈ boundedTuples x A) (hd' : d' ∈ boundedTuples x A)
    (hbasic : ∀ i : Fin (KParam x),
      Squarefree (d i) ∧ Squarefree (d' i) ∧
      Nat.Coprime (d i) (primorialW x) ∧ Nat.Coprime (d' i) (primorialW x))
    (hpair : Pairwise (fun i j : Fin (KParam x) ↦
      Nat.Coprime (Nat.lcm (d i) (d' i)) (Nat.lcm (d j) (d' j)))) :
    ∃ b : ℕ, modulusW x ∣ b ∧
      ∀ T : ℕ,
        (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
          modulusW x ∣ n ∧ T ∣ signedShift σ n kStar ∧
          ∀ i : Fin (KParam x), Nat.lcm (d i) (d' i) ∣ signedShift σ n (i.1 + 1)) =
        (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦
          n % (modulusW x * ∏ i : Fin (KParam x), Nat.lcm (d i) (d' i)) =
            b % (modulusW x * ∏ i : Fin (KParam x), Nat.lcm (d i) (d' i)) ∧
          T ∣ signedShift σ n kStar) := by
  have hadm1 : IsAdmissibleTuple (KParam x) (primorialW x) kStar 1 d d' := by
    rw [isAdmissibleTuple_def]
    refine ⟨fun i ↦ ⟨(mem_boundedTuples_iff.mp hd i).1, (mem_boundedTuples_iff.mp hd' i).1,
      (hbasic i).1, (hbasic i).2.1, (hbasic i).2.2.1, (hbasic i).2.2.2⟩, hpair, ?_⟩
    exact fun p hp hpd ↦ absurd (Nat.eq_one_of_dvd_one hpd) hp.ne_one
  obtain ⟨b, hb_W, hb_iff⟩ := crt_characterization_admissible (σ := σ) hKceil hkceil
    le_rfl squarefree_one (Nat.coprime_one_left _) hadm1
  rw [tupleLcm_one] at hb_iff
  refine ⟨b, hb_W, fun T ↦ ?_⟩
  ext n
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hn, hW, hT, hall⟩ ↦ ⟨hn, (hb_iff n hn).mp ⟨hW, one_dvd _, hall⟩, hT⟩,
    fun ⟨hn, hmod, hT⟩ ↦ let h := (hb_iff n hn).mpr hmod; ⟨hn, h.1, hT, h.2.2⟩⟩

/-- CRT cancellation for `lem:mainpropD` over medium and large primes `w(x) < p` with exponents
`a p ≥ 2` and `0 ≤ A`: dividing out `∏ p^{a p - 1}` matches the squarefree prime product up to
error `4 * x ^ (3 / 100)`. -/
theorem eventually_sieveSum_primePow_cancel {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ (σ : Bool) (kStar : ℕ), 1 ≤ kStar →
      (kStar : ℝ) ≤ KPlusParam x → ∀ (P : Finset ℕ) (a : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ wParam x < (p : ℝ) ∧ 2 ≤ a p) →
      |sieveSum gevreyAutoconvBumpTilted σ x A kStar (∏ p ∈ P, p ^ a p) -
        sieveSum gevreyAutoconvBumpTilted σ x A kStar (∏ p ∈ P, p) /
          ((∏ p ∈ P, p ^ (a p - 1) : ℕ) : ℝ)| ≤ 4 * x ^ (3 / 100 : ℝ) := by
  classical
  filter_upwards [eventually_crt_setup hA] with x ⟨hx2, hKw, hw2, hR2, hKceil, hKPlus, hcard_sq⟩
  have hx0 : 0 ≤ x := by linarith
  have hw0 : 0 ≤ wParam x := by linarith
  intro σ kStar _ hkPlus P a hP
  have hkceil : kStar < ⌈x⌉₊ := by exact_mod_cast hkPlus.trans_lt hKPlus
  let M : ℕ := ∏ p ∈ P, p ^ a p
  let R : ℕ := ∏ p ∈ P, p
  let D : ℕ := ∏ p ∈ P, p ^ (a p - 1)
  have hD_pos : 0 < D := Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).1.pos _
  have hM_eq : M = D * R := by
    dsimp only [M, D, R]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have ha2 : 2 ≤ a p := (hP p hp).2.2
    rw [← pow_succ, show a p - 1 + 1 = a p by omega]
  refine sieveSum_ratio_diff_bound hx0 hR2 hcard_sq σ kStar M R D fun d hd d' hd' hbasic ↦ ?_
  by_cases hpair :
      Pairwise (fun i j : Fin (KParam x) ↦
        Nat.Coprime (Nat.lcm (d i) (d' i)) (Nat.lcm (d j) (d' j)))
  · obtain ⟨b, _, hrew⟩ := exists_crt_base hKceil (fun _ ↦ hkceil) hd hd' hbasic hpair
    let q₀ : ℕ := ∏ i : Fin (KParam x), Nat.lcm (d i) (d' i)
    let q : ℕ := modulusW x * q₀
    have hq₀_pos : 0 < q₀ := Finset.prod_pos fun i _ ↦
      Nat.lcm_pos (by have := (mem_boundedTuples_iff.mp hd i).1; omega)
        (by have := (mem_boundedTuples_iff.mp hd' i).1; omega)
    have hq_pos : 0 < q := mul_pos (modulusW_pos x) hq₀_pos
    have hq₀_sf : Squarefree q₀ :=
      squarefree_finset_prod Finset.univ (fun i ↦ Nat.lcm (d i) (d' i))
        (fun i _ ↦ squarefree_lcm (hbasic i).1 (hbasic i).2.1) (fun i _ j _ hij ↦ hpair hij)
    let I : Finset ℕ := P.filter (fun p ↦ p ∣ q₀)
    let g : ℕ := ∏ p ∈ I, p
    let R' : ℕ := ∏ p ∈ P \ I, p
    let M' : ℕ := D * R'
    have hg_pos : 0 < g := Finset.prod_pos fun p hp ↦ (hP p (Finset.mem_filter.mp hp).1).1.pos
    have hR'_pos : 0 < R' := Finset.prod_pos fun p hp ↦ (hP p (Finset.mem_sdiff.mp hp).1).1.pos
    have hR_eq : R = g * R' := by
      dsimp only [R, g, R']; rw [mul_comm, Finset.prod_sdiff (Finset.filter_subset _ P)]
    have hM_fac : M = g * M' := by rw [hM_eq, hR_eq]; dsimp only [M']; ring
    have hg_dvd_q₀ : g ∣ q₀ := nat_finset_prod_dvd_of_coprime I id q₀
      (fun p hp r hr hpr ↦ (Nat.coprime_primes (hP p (Finset.mem_filter.mp hp).1).1
        (hP r (Finset.mem_filter.mp hr).1).1).mpr hpr)
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
    have hg_dvd_q : g ∣ q := hg_dvd_q₀.trans (dvd_mul_left q₀ (modulusW x))
    have hq_div_eq : q / g = modulusW x * (q₀ / g) := Nat.mul_div_assoc (modulusW x) hg_dvd_q₀
    have hcop_P : ∀ p ∈ P, Nat.Coprime (q / g) p := fun p hp ↦ by
      have hp_prime : p.Prime := (hP p hp).1
      refine (hp_prime.coprime_iff_not_dvd.mpr fun hpdvd ↦ ?_).symm
      rw [hq_div_eq] at hpdvd
      rcases hp_prime.prime.dvd_mul.mp hpdvd with hpW | hpq'
      · rw [modulusW_eq_primorialW_pow] at hpW
        exact (hp_prime.coprime_iff_not_dvd.mp
          ((prime_coprime_primorialW_iff hw0 hp_prime).mpr (hP p hp).2.1))
          (hp_prime.dvd_of_dvd_pow hpW)
      · have hpq₀ : p ∣ q₀ := hpq'.trans (Nat.div_dvd_of_dvd hg_dvd_q₀)
        have hpg : p ∣ g := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpq₀⟩)
        exact hp_prime.ne_one (Nat.isUnit_iff.mp (hq₀_sf p
          (Nat.mul_div_cancel' hg_dvd_q₀ ▸ mul_dvd_mul hpg hpq')))
    have hcop_R' : Nat.Coprime (q / g) R' :=
      Nat.Coprime.prod_right fun p hp ↦ hcop_P p (Finset.mem_sdiff.mp hp).1
    have hcop_M' : Nat.Coprime (q / g) M' :=
      (Nat.Coprime.prod_right fun p hp ↦ (hcop_P p hp).pow_right _).mul_right hcop_R'
    rw [hrew M, hrew R, hM_fac, hR_eq]
    by_cases hcons : (g : ℤ) ∣ ((b % q : ℕ) : ℤ) + signedOffset σ kStar
    · have hM_cnt := crt_lift_filter_card hx0 (fun _ ↦ hkceil) hg_pos hg_dvd_q hq_pos
        (mul_pos hD_pos hR'_pos) hcop_M' hcons
      have hR_cnt := crt_lift_filter_card hx0 (fun _ ↦ hkceil) hg_pos hg_dvd_q hq_pos
        hR'_pos hcop_R' hcons
      have hdiv_eq : (x / ((q * R' : ℕ) : ℝ)) / (D : ℝ) = x / ((q * M' : ℕ) : ℝ) := by
        dsimp only [M']; push_cast; ring
      exact abs_sub_div_le_four (by exact_mod_cast hD_pos) (hdiv_eq.symm ▸ hM_cnt) hR_cnt
    · rw [crt_lift_inconsistent_empty (fun _ ↦ hkceil) hg_dvd_q hcons,
        crt_lift_inconsistent_empty (fun _ ↦ hkceil) hg_dvd_q hcons,
        Finset.card_empty, Nat.cast_zero, zero_div, sub_self, abs_zero]
      norm_num
  · rw [filter_Icc_nonpairwise_empty hKw hw0 hKceil (fun _ ↦ hkceil) hd hd' hbasic hpair,
      filter_Icc_nonpairwise_empty hKw hw0 hKceil (fun _ ↦ hkceil) hd hd' hbasic hpair,
      Finset.card_empty, Nat.cast_zero, zero_div, sub_self, abs_zero]
    norm_num

/-- Tiny-prime CRT cancellation for `lem:mainpropE`: for `0 ≤ A` and `d ≥ 1` whose prime factors
satisfy `p ≤ w(x)` and `p ^ 4 ∣ kStar`, `P_{kStar}((∏_{p ∣ d} p^4) * d)` matches `P_{kStar}(1) / d`
up to error `4 * x ^ (3 / 100)`. -/
theorem eventually_sieveSum_tiny_primePow_cancel {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ (σ : Bool) (kStar : ℕ), 1 ≤ kStar →
      (kStar : ℝ) ≤ KPlusParam x → ∀ d : ℕ, 1 ≤ d →
      (∀ p ∈ d.primeFactors, (p : ℝ) ≤ wParam x ∧ p ^ 4 ∣ kStar) →
      |sieveSum gevreyAutoconvBumpTilted σ x A kStar ((∏ p ∈ d.primeFactors, p ^ 4) * d) -
        sieveSum gevreyAutoconvBumpTilted σ x A kStar 1 / (d : ℝ)| ≤ 4 * x ^ (3 / 100 : ℝ) := by
  classical
  filter_upwards [eventually_crt_setup hA] with x ⟨hx2, hKw, hw2, hR2, hKceil, hKPlus, hcard_sq⟩
  have hx0 : 0 ≤ x := by linarith
  have hw0 : 0 ≤ wParam x := by linarith
  intro σ kStar _ hkPlus d hd1 hd_pf
  have hkceil : kStar < ⌈x⌉₊ := by exact_mod_cast hkPlus.trans_lt hKPlus
  let Wd : ℕ := ∏ p ∈ d.primeFactors, p ^ 4
  let Sw : Finset ℕ := (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime
  have hsub : d.primeFactors ⊆ Sw := fun p hp ↦
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hp_prime.one_le, (Nat.le_floor_iff hw0).mpr (hd_pf p hp).1⟩, hp_prime⟩
  have hWd_pos : 0 < Wd := Finset.prod_pos fun p hp ↦ pow_pos (Nat.mem_primeFactors.mp hp).1.pos 4
  have hW_split : modulusW x = Wd * ∏ p ∈ Sw \ d.primeFactors, p ^ 4 := by
    rw [modulusW_def]; dsimp only [Wd, Sw]; rw [mul_comm, Finset.prod_sdiff hsub]
  have hWd_dvd_W : Wd ∣ modulusW x := ⟨_, hW_split⟩
  have hWd_dvd_kStar : Wd ∣ kStar := nat_finset_prod_dvd_of_coprime d.primeFactors (fun p ↦ p ^ 4)
    kStar (fun p hp q hq hpq ↦ ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).mpr hpq).pow 4 4) (fun p hp ↦ (hd_pf p hp).2)
  refine sieveSum_ratio_diff_bound hx0 hR2 hcard_sq σ kStar (Wd * d) 1 d
    fun dd hdd dd' hdd' hbasic ↦ ?_
  by_cases hpair :
      Pairwise (fun i j : Fin (KParam x) ↦
        Nat.Coprime (Nat.lcm (dd i) (dd' i)) (Nat.lcm (dd j) (dd' j)))
  · obtain ⟨b, hb_W, hrew⟩ := exists_crt_base hKceil (fun _ ↦ hkceil) hdd hdd' hbasic hpair
    let q₀ : ℕ := ∏ i : Fin (KParam x), Nat.lcm (dd i) (dd' i)
    let q : ℕ := modulusW x * q₀
    have hq₀_pos : 0 < q₀ := Finset.prod_pos fun i _ ↦
      Nat.lcm_pos (by have := (mem_boundedTuples_iff.mp hdd i).1; omega)
        (by have := (mem_boundedTuples_iff.mp hdd' i).1; omega)
    have hq_pos : 0 < q := mul_pos (modulusW_pos x) hq₀_pos
    have hq₀_cop_P : Nat.Coprime q₀ (primorialW x) :=
      Nat.Coprime.prod_left fun i _ ↦
        Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          ((hbasic i).2.2.1.mul_left (hbasic i).2.2.2)
    have hWd_dvd_q : Wd ∣ q := hWd_dvd_W.trans (dvd_mul_right (modulusW x) q₀)
    have hq_div : q / Wd = (∏ p ∈ Sw \ d.primeFactors, p ^ 4) * q₀ := by
      have heq : q = Wd * ((∏ p ∈ Sw \ d.primeFactors, p ^ 4) * q₀) := by
        dsimp only [q]; rw [hW_split, mul_assoc]
      rw [heq, Nat.mul_div_cancel_left _ hWd_pos]
    have hcop_d : Nat.Coprime (q / Wd) d := by
      by_contra hncop
      let p : ℕ := (Nat.gcd (q / Wd) d).minFac
      have hp_prime : p.Prime := Nat.minFac_prime hncop
      have hp_q' : p ∣ q / Wd := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hp_d : p ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_d, by omega⟩
      rw [hq_div] at hp_q'
      rcases hp_prime.prime.dvd_mul.mp hp_q' with hp_rest | hp_q₀
      · obtain ⟨r, hr, hpr4⟩ := (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hp_rest
        have hr_prime : r.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2
        have hpeqr : p = r := (Nat.prime_dvd_prime_iff_eq hp_prime hr_prime).mp
          (hp_prime.dvd_of_dvd_pow hpr4)
        exact (Finset.mem_sdiff.mp hr).2 (hpeqr ▸ hp_mem)
      · have hp_P : p ∣ primorialW x :=
          (prime_dvd_primorialW_iff hw0 hp_prime).mpr (hd_pf p hp_mem).1
        exact hp_prime.ne_one (Nat.eq_one_of_dvd_one
          (hq₀_cop_P.gcd_eq_one ▸ Nat.dvd_gcd hp_q₀ hp_P))
    have hcons : (Wd : ℤ) ∣ ((b % q : ℕ) : ℤ) + signedOffset σ kStar := by
      have hWd_b0 : (Wd : ℤ) ∣ ((b % q : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hWd_dvd_W.trans
          ((Nat.dvd_mod_iff (dvd_mul_right (modulusW x) q₀)).mpr hb_W))
      have hWd_off : (Wd : ℤ) ∣ signedOffset σ kStar := by
        cases σ
        · exact (Int.natCast_dvd_natCast.mpr hWd_dvd_kStar).neg_right
        · exact Int.natCast_dvd_natCast.mpr hWd_dvd_kStar
      exact dvd_add hWd_b0 hWd_off
    rw [hrew (Wd * d), hrew 1]
    have hfilt1 :
        (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦ n % q = b % q ∧ 1 ∣ signedShift σ n kStar) =
          (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n ↦ n % q = b % q) := by
      ext n; simp
    rw [hfilt1]
    have hM_cnt := crt_lift_filter_card hx0 (fun _ ↦ hkceil) hWd_pos hWd_dvd_q hq_pos
      (by omega : 0 < d) hcop_d hcons
    have h1_cnt := abs_card_filter_mod_sub_div_le hx0 hq_pos b
    have hdiv_eq : (x / (q : ℝ)) / (d : ℝ) = x / ((q * d : ℕ) : ℝ) := by push_cast; ring
    exact abs_sub_div_le_four (by exact_mod_cast hd1) (hdiv_eq.symm ▸ hM_cnt) h1_cnt
  · rw [filter_Icc_nonpairwise_empty hKw hw0 hKceil (fun _ ↦ hkceil) hdd hdd' hbasic hpair,
      filter_Icc_nonpairwise_empty hKw hw0 hKceil (fun _ ↦ hkceil) hdd hdd' hbasic hpair,
      Finset.card_empty, Nat.cast_zero, zero_div, sub_self, abs_zero]
    norm_num

end PrimePowerCancellation

end Papers.arxiv_2604_15042
