module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, Xiangneng Zeng, "Inverse
   Zero-Sum Problems of Erdős--Ginzburg--Ziv constant: Property C and Property D conjectures",
   arXiv:2610.25271, https://arxiv.org/abs/2610.25271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25271.Construction
public import Papers.arxiv_2610_25271.PowerOfTwo

/-!
# Main Even-Exponent Classifications for Property C and Property D

This module completes the proofs of the main quantitative lower bounds and even-exponent
classifications of Property D and Property C over $C_n^r$ (`Fin r → ZMod n`) for `r ≥ 4` and even
`n ≥ 2`, refuting both the general Property D conjecture and the general Property C conjecture,
formalized under standard Lean axioms for `arXiv:2610.25271` (*Inverse Zero-Sum Problems of
Erdős--Ginzburg--Ziv constant: Property C and Property D conjectures*, by Guoqing Wang and
Xiangneng Zeng).

For any even exponent $n = 2^a m$ with $a \ge 1$ and odd $m \ge 3$ and any rank $r \ge 4$, lifting
the rank-4 eighteen-point CRT sequence `constructionSeq` along $\{0, 1\}^{r - 4}$ produces a
sequence $S_r$ (`rankLiftedConstructionSeq`) over $C_n^r$ of length
$2^r(n - 1) + 2^{r - 3}(m - 1)$ with no $n$-term zero-sum subsequence and containing an element of
multiplicity $n - 1$. This establishes the strict improvements
$$\mathsf{s}(C_n^r) \ge 2^r(n - 1) + 2^{r - 3}(m - 1) + 1, \qquad
  \eta(C_n^r) \ge (2^r - 1)(n - 1) + 2^{r - 3}(m - 1) + 1$$
over Harborth's classical cube lower bounds. Combining these improvements with the even-exponent
parity obstructions and the positive power-of-two evaluations shows that, for all $r \ge 4$ and
even $n \ge 2$, both `HasPropertyD (Fin r → ZMod n)` and `HasPropertyC (Fin r → ZMod n)` hold if
and only if $n$ is a power of two.

## Main declarations

* `Papers.arxiv_2610_25271.rankLiftedConstructionSeq`,
  `Papers.arxiv_2610_25271.card_rankLiftedConstructionSeq`,
  `Papers.arxiv_2610_25271.not_hasZeroSumSubseq_rankLiftedConstructionSeq`,
  `Papers.arxiv_2610_25271.exists_mem_seqMult_rankLiftedConstructionSeq_eq_pred`: the rank-lifted
  counterexample sequence $S_r$ over `Fin r → ZMod n` (`r ≥ 4`), its exact length
  $2^r(n - 1) + 2^{r - 3}(m - 1)$, absence of $n$-term zero-sum subsequences, and existence of an
  element of multiplicity $n - 1$.
* `Papers.arxiv_2610_25271.egzConstant_ge_of_eq_two_pow_mul_odd`,
  `Papers.arxiv_2610_25271.hasPropertyD_iff_exists_eq_two_pow`,
  `Papers.arxiv_2610_25271.hasPropertyD_iff_exists_one_le_eq_two_pow`,
  `Papers.arxiv_2610_25271.egzConstant_eq_two_pow_mul_pred_add_one_iff`: quantitative lower bound
  for $\mathsf{s}(C_n^r)$ when $n = 2^a m$ ($a \ge 1$, $m \ge 3$ odd) and complete even-exponent
  classifications of `HasPropertyD` and equality in Harborth's bound for $r \ge 4$.
* `Papers.arxiv_2610_25271.etaConstant_ge_of_eq_two_pow_mul_odd`,
  `Papers.arxiv_2610_25271.hasPropertyC_iff_exists_eq_two_pow`,
  `Papers.arxiv_2610_25271.hasPropertyC_iff_exists_one_le_eq_two_pow`,
  `Papers.arxiv_2610_25271.etaConstant_eq_two_pow_pred_mul_pred_add_one_iff`,
  `Papers.arxiv_2610_25271.hasPropertyD_iff_hasPropertyC`: quantitative lower bound for
  $\eta(C_n^r)$ via translation and zero-deletion, and complete even-exponent classifications of
  `HasPropertyC` and equality in Harborth's short zero-sum bound for $r \ge 4$.
* `Papers.arxiv_2610_25271.not_propertyDConjecture`,
  `Papers.arxiv_2610_25271.not_propertyCConjecture`: disproof of the general Property D and
  Property C conjectures.
* `Papers.arxiv_2610_25271.egzConstant_fin_four_zmod_six_ge`,
  `Papers.arxiv_2610_25271.etaConstant_fin_four_zmod_six_ge`,
  `Papers.arxiv_2610_25271.not_hasPropertyD_fin_four_zmod_six`,
  `Papers.arxiv_2610_25271.not_hasPropertyC_fin_four_zmod_six`,
  `Papers.arxiv_2610_25271.egzConstant_fin_four_zmod_four`,
  `Papers.arxiv_2610_25271.etaConstant_fin_four_zmod_four`,
  `Papers.arxiv_2610_25271.hasPropertyD_fin_four_zmod_four`,
  `Papers.arxiv_2610_25271.hasPropertyC_fin_four_zmod_four`: concrete intended-domain witnesses
  on $C_6^4$ ($n = 6 = 2^1 \cdot 3$) and $C_4^4$ ($n = 4 = 2^2$).

## Source correspondence

* Abstract & Section 1 (lines 58--64, 154--158, 198--205): `not_propertyDConjecture`,
  `not_propertyCConjecture`, `egzConstant_eq_two_pow_mul_pred_add_one_iff`,
  `etaConstant_eq_two_pow_pred_mul_pred_add_one_iff`, and concrete benchmarks on $C_6^4$ and
  $C_4^4$.
* Theorem 1.1 (, lines 208--214 & 473--483): `rankLiftedConstructionSeq`,
  `card_rankLiftedConstructionSeq`, `not_hasZeroSumSubseq_rankLiftedConstructionSeq`,
  `egzConstant_ge_of_eq_two_pow_mul_odd`, `not_hasPropertyD_of_eq_two_pow_mul_odd`,
  `hasPropertyD_iff_exists_one_le_eq_two_pow`, `hasPropertyD_iff_exists_eq_two_pow`.
* Corollary 3.6 (, lines 216--222 & 487--523):
  `exists_mem_seqMult_rankLiftedConstructionSeq_eq_pred`,
  `etaConstant_ge_of_eq_two_pow_mul_odd`, `not_hasPropertyC_of_eq_two_pow_mul_odd`,
  `hasPropertyC_iff_exists_one_le_eq_two_pow`, `hasPropertyC_iff_exists_eq_two_pow`,
  `hasPropertyD_iff_hasPropertyC`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25271

/-! ### Rank-lifted extremal counterexample sequence $S_r$ -/

private lemma coprime_two_pow_of_odd (a : ℕ) {m : ℕ} (hodd : Odd m) :
    Nat.Coprime (2 ^ a) m := by
  have hcop2 : Nat.Coprime 2 m := by
    rcases hodd with ⟨d, rfl⟩
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    simp
  exact hcop2.pow_left a

/-- For `r ≥ 4`, the rank-lifted eighteen-point sequence $S_r$ over `Fin r → ZMod n`, obtained by
lifting `constructionSeq k m n` from rank `4` to rank `r` along `{0, 1} ^ (r - 4)`. -/
def rankLiftedConstructionSeq {r : ℕ} (hr : 4 ≤ r) (k m n : ℕ) :
    Multiset (Fin r → ZMod n) :=
  rankLiftSeq hr (constructionSeq k m n)

/-- Definitional expansion of `rankLiftedConstructionSeq`. -/
theorem rankLiftedConstructionSeq_def {r : ℕ} (hr : 4 ≤ r) (k m n : ℕ) :
    rankLiftedConstructionSeq hr k m n = rankLiftSeq hr (constructionSeq k m n) := by rfl

/-- For `r ≥ 4`, the sequence `rankLiftedConstructionSeq hr k m n` has length
`2 ^ r * (n - 1) + 2 ^ (r - 3) * (m - 1)`. -/
@[simp]
theorem card_rankLiftedConstructionSeq {r : ℕ} (hr : 4 ≤ r) (k m n : ℕ) :
    (rankLiftedConstructionSeq hr k m n).card =
      2 ^ r * (n - 1) + 2 ^ (r - 3) * (m - 1) := by
  rw [rankLiftedConstructionSeq_def, card_rankLiftSeq, card_constructionSeq]
  have hr4 : 2 ^ (r - 4) * 16 = 2 ^ r := by
    have h16 : (16 : ℕ) = 2 ^ 4 := by decide
    have hadd : r - 4 + 4 = r := by omega
    rw [h16, ← pow_add, hadd]
  have hr3 : 2 ^ (r - 4) * 2 = 2 ^ (r - 3) := by
    have hadd : r - 4 + 1 = r - 3 := by omega
    rw [← pow_succ, hadd]
  calc
    2 ^ (r - 4) * (16 * (n - 1) + 2 * (m - 1)) =
        (2 ^ (r - 4) * 16) * (n - 1) + (2 ^ (r - 4) * 2) * (m - 1) := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
    _ = 2 ^ r * (n - 1) + 2 ^ (r - 3) * (m - 1) := by rw [hr4, hr3]

/-- For `r ≥ 4`, `a ≥ 1`, `k = 2 ^ a`, odd `m ≥ 3`, and `n = k * m`, the rank-lifted sequence
`rankLiftedConstructionSeq hr k m n` over `Fin r → ZMod n` has no $n$-term zero-sum subsequence. -/
theorem not_hasZeroSumSubseq_rankLiftedConstructionSeq {r a k m n : ℕ} (hr : 4 ≤ r)
    (ha : 1 ≤ a) (hk : k = 2 ^ a) (hm : 3 ≤ m) (hodd : Odd m) (hn : n = k * m) :
    ¬ HasZeroSumSubseq n (rankLiftedConstructionSeq hr k m n) := by
  rw [rankLiftedConstructionSeq_def]
  exact not_hasZeroSumSubseq_rankLiftSeq hr
    (not_hasZeroSumSubseq_constructionSeq ha hk hm hodd hn)

/-- For `r ≥ 4`, `a ≥ 1`, `k = 2 ^ a`, odd `m ≥ 3`, and `n = k * m`, the rank-lifted sequence
`rankLiftedConstructionSeq hr k m n` contains an element of multiplicity `n - 1`. -/
theorem exists_mem_seqMult_rankLiftedConstructionSeq_eq_pred {r a k m n : ℕ} (hr : 4 ≤ r)
    (ha : 1 ≤ a) (hk : k = 2 ^ a) (hm : 3 ≤ m) (hodd : Odd m) (hn : n = k * m) :
    ∃ y ∈ rankLiftedConstructionSeq hr k m n,
      seqMult y (rankLiftedConstructionSeq hr k m n) = n - 1 := by
  have hk2 : 2 ≤ k := by
    rw [hk]
    exact Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) ha
  have hn2 : 2 ≤ n := by
    have h6 : 6 ≤ n := hn ▸ Nat.mul_le_mul hk2 hm
    omega
  have hcop : Nat.Coprime k m := hk ▸ coprime_two_pow_of_odd a hodd
  rcases exists_mem_seqMult_constructionSeq_eq_pred hk2 hm hcop hn with ⟨x, hx, hxmult⟩
  rw [rankLiftedConstructionSeq_def]
  rcases exists_mem_seqMult_rankLiftSeq hn2 hr (constructionSeq k m n) x hx with ⟨y, hy, hymult⟩
  exact ⟨y, hy, hymult.trans hxmult⟩

/-! ### Even-exponent classification for Property D and lower bound for $\mathsf{s}(C_n^r)$ -/

private lemma exists_eq_two_pow_mul_odd {n : ℕ} (hn : n ≠ 0) :
    ∃ a m : ℕ, Odd m ∧ n = 2 ^ a * m := by
  revert hn
  refine Nat.strongRecOn n fun n ih hn ↦ ?_
  by_cases hdvd : 2 ∣ n
  · rcases hdvd with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by omega
    have hqlt : q < n := by omega
    rcases ih q hqlt hq0 with ⟨a, m, hodd, hqm⟩
    refine ⟨a + 1, m, hodd, ?_⟩
    rw [hq, hqm, pow_succ', Nat.mul_assoc]
  · exact ⟨0, n, ⟨n / 2, by omega⟩, by simp⟩

private lemma eq_two_pow_or_eq_two_pow_mul_odd_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (∃ a ≥ 1, n = 2 ^ a) ∨ ∃ a m : ℕ, 1 ≤ a ∧ 3 ≤ m ∧ Odd m ∧ n = 2 ^ a * m := by
  rcases exists_eq_two_pow_mul_odd (n := n) (by omega) with ⟨a, m, hodd, hnm⟩
  have ha : 1 ≤ a := by
    by_contra ha0
    have ha_eq : a = 0 := by omega
    rw [ha_eq, pow_zero, one_mul] at hnm
    rcases heven with ⟨u, hu⟩
    rcases hodd with ⟨v, hv⟩
    omega
  rcases hodd with ⟨d, hd⟩
  by_cases hd0 : d = 0
  · left
    exact ⟨a, ha, by rw [hnm, hd, hd0]; simp⟩
  · right
    exact ⟨a, m, ha, by omega, ⟨d, hd⟩, hnm⟩

private lemma two_le_two_pow_mul_pred (d : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    2 ≤ 2 ^ d * (m - 1) := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have h2 : 2 ≤ m - 1 := by omega
  simpa using Nat.mul_le_mul h1 h2

/-- Quantitative lower bound for $\mathsf{s}(C_n^r)$ at non-power-of-two even exponents: for every
`r ≥ 4`, `a ≥ 1`, odd `m ≥ 3`, and `n = 2 ^ a * m`,
`2 ^ r * (n - 1) + 2 ^ (r - 3) * (m - 1) + 1 ≤ egzConstant (Fin r → ZMod n)`. -/
theorem egzConstant_ge_of_eq_two_pow_mul_odd {r n a m : ℕ} (hr : 4 ≤ r) (ha : 1 ≤ a)
    (hm : 3 ≤ m) (hodd : Odd m) (hn : n = 2 ^ a * m) :
    2 ^ r * (n - 1) + 2 ^ (r - 3) * (m - 1) + 1 ≤ egzConstant (Fin r → ZMod n) := by
  have hk2 : 2 ≤ 2 ^ a := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) ha
  have hn1 : 1 ≤ n := by
    have h6 : 6 ≤ n := hn ▸ Nat.mul_le_mul hk2 hm
    omega
  have hlt : 2 ^ r * (n - 1) + 2 ^ (r - 3) * (m - 1) < egzConstant (Fin r → ZMod n) := by
    rw [lt_egzConstant_pi_zmod_iff hn1 (by omega)]
    exact ⟨rankLiftedConstructionSeq hr (2 ^ a) m n,
      card_rankLiftedConstructionSeq hr (2 ^ a) m n,
      not_hasZeroSumSubseq_rankLiftedConstructionSeq hr ha rfl hm hodd hn⟩
  omega

/-- For every `r ≥ 4`, `a ≥ 1`, odd `m ≥ 3`, and `n = 2 ^ a * m`, the group `Fin r → ZMod n` fails
`HasPropertyD`. -/
theorem not_hasPropertyD_of_eq_two_pow_mul_odd {r n a m : ℕ} (hr : 4 ≤ r) (ha : 1 ≤ a)
    (hm : 3 ≤ m) (hodd : Odd m) (hn : n = 2 ^ a * m) :
    ¬ HasPropertyD (Fin r → ZMod n) := by
  have hk2 : 2 ≤ 2 ^ a := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) ha
  have hn2 : 2 ≤ n := by
    have h6 : 6 ≤ n := hn ▸ Nat.mul_le_mul hk2 hm
    omega
  have heven : Even n := by
    rw [hn, even_iff_two_dvd]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m
  intro hD
  have heq := egzConstant_eq_of_hasPropertyD hn2 heven (by omega) hD
  have hge := egzConstant_ge_of_eq_two_pow_mul_odd hr ha hm hodd hn
  have hpos := two_le_two_pow_mul_pred (r - 3) hm
  omega

/-- For every `r ≥ 4` and even `n ≥ 2`, `Fin r → ZMod n` satisfies `HasPropertyD` if and only if
`n = 2 ^ a` for some `a ≥ 1`. -/
theorem hasPropertyD_iff_exists_one_le_eq_two_pow {r n : ℕ} (hr : 4 ≤ r) (hn : 2 ≤ n)
    (heven : Even n) :
    HasPropertyD (Fin r → ZMod n) ↔ ∃ a ≥ 1, n = 2 ^ a := by
  refine ⟨fun hD ↦ ?_, fun ⟨a, ha, hna⟩ ↦ hasPropertyD_of_eq_two_pow (by omega) ha hna⟩
  rcases eq_two_pow_or_eq_two_pow_mul_odd_of_even hn heven with hpow | ⟨a, m, ha, hm, hodd, hnm⟩
  · exact hpow
  · exact False.elim (not_hasPropertyD_of_eq_two_pow_mul_odd hr ha hm hodd hnm hD)

/-- Complete even-exponent classification of Property D in rank at least four: for every `r ≥ 4`
and even `n ≥ 2`, `Fin r → ZMod n` satisfies `HasPropertyD` if and only if `n` is a power of
two. -/
theorem hasPropertyD_iff_exists_eq_two_pow {r n : ℕ} (hr : 4 ≤ r) (hn : 2 ≤ n)
    (heven : Even n) :
    HasPropertyD (Fin r → ZMod n) ↔ ∃ a : ℕ, n = 2 ^ a := by
  rw [hasPropertyD_iff_exists_one_le_eq_two_pow hr hn heven]
  refine ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_, ha⟩⟩
  by_contra hlt
  have ha0 : a = 0 := by omega
  rw [ha0, pow_zero] at ha
  omega

/-- For every `r ≥ 4` and even `n ≥ 2`, Harborth's lower bound
`egzConstant (Fin r → ZMod n) = 2 ^ r * (n - 1) + 1` is attained if and only if `n` is a power of
two. -/
theorem egzConstant_eq_two_pow_mul_pred_add_one_iff {r n : ℕ} (hr : 4 ≤ r) (hn : 2 ≤ n)
    (heven : Even n) :
    egzConstant (Fin r → ZMod n) = 2 ^ r * (n - 1) + 1 ↔ ∃ a : ℕ, n = 2 ^ a := by
  refine ⟨fun heq ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · rcases eq_two_pow_or_eq_two_pow_mul_odd_of_even hn heven with
      ⟨a, _, hna⟩ | ⟨a, m, ha, hm, hodd, hnm⟩
    · exact ⟨a, hna⟩
    · have hge := egzConstant_ge_of_eq_two_pow_mul_odd hr ha hm hodd hnm
      have hpos := two_le_two_pow_mul_pred (r - 3) hm
      omega
  · have ha1 : 1 ≤ a := by
      by_contra hlt
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero] at ha
      omega
    exact egzConstant_of_eq_two_pow (by omega) ha1 ha

/-! ### Even-exponent classification for Property C and lower bound for $\eta(C_n^r)$ -/

/-- Quantitative lower bound for $\eta(C_n^r)$ at non-power-of-two even exponents: for every
`r ≥ 4`, `a ≥ 1`, odd `m ≥ 3`, and `n = 2 ^ a * m`,
`(2 ^ r - 1) * (n - 1) + 2 ^ (r - 3) * (m - 1) + 1 ≤ etaConstant (Fin r → ZMod n)`. -/
theorem etaConstant_ge_of_eq_two_pow_mul_odd {r n a m : ℕ} (hr : 4 ≤ r) (ha : 1 ≤ a)
    (hm : 3 ≤ m) (hodd : Odd m) (hn : n = 2 ^ a * m) :
    (2 ^ r - 1) * (n - 1) + 2 ^ (r - 3) * (m - 1) + 1 ≤ etaConstant (Fin r → ZMod n) := by
  have hk2 : 2 ≤ 2 ^ a := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) ha
  have hn6 : 6 ≤ n := hn ▸ Nat.mul_le_mul hk2 hm
  have : NeZero n := ⟨by omega⟩
  have hexp : AddMonoid.exponent (Fin r → ZMod n) = n := exponent_pi_zmod (by omega) (by omega)
  let S := rankLiftedConstructionSeq hr (2 ^ a) m n
  have hSnot : (0 : Fin r → ZMod n) ∉ subseqSumSet (AddMonoid.exponent (Fin r → ZMod n)) S := by
    rw [zero_mem_subseqSumSet_iff, hexp]
    exact not_hasZeroSumSubseq_rankLiftedConstructionSeq hr ha rfl hm hodd hn
  rcases exists_mem_seqMult_rankLiftedConstructionSeq_eq_pred hr ha rfl hm hodd hn with
    ⟨g, -, hgmult⟩
  have hgexp : seqMult g S = AddMonoid.exponent (Fin r → ZMod n) - 1 := by
    rw [hexp]
    exact hgmult
  have hdel :=
    (not_hasShortZeroSumSubseq_erase_zero_translate (G := Fin r → ZMod n)
      (by omega) hSnot hgexp).2
  have hcard : S.card = (2 ^ r - 1) * (n - 1) + (n - 1) + 2 ^ (r - 3) * (m - 1) := by
    have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hsplit : 2 ^ r * (n - 1) = (2 ^ r - 1) * (n - 1) + (n - 1) := by
      calc
        2 ^ r * (n - 1) = (2 ^ r - 1 + 1) * (n - 1) := by rw [Nat.sub_add_cancel h2r]
        _ = (2 ^ r - 1) * (n - 1) + (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
    change (rankLiftedConstructionSeq hr (2 ^ a) m n).card = _
    rw [card_rankLiftedConstructionSeq hr (2 ^ a) m n, hsplit]
  rw [hexp, hcard] at hdel
  omega

/-- For every `r ≥ 4`, `a ≥ 1`, odd `m ≥ 3`, and `n = 2 ^ a * m`, the group `Fin r → ZMod n` fails
`HasPropertyC`. -/
theorem not_hasPropertyC_of_eq_two_pow_mul_odd {r n a m : ℕ} (hr : 4 ≤ r) (ha : 1 ≤ a)
    (hm : 3 ≤ m) (hodd : Odd m) (hn : n = 2 ^ a * m) :
    ¬ HasPropertyC (Fin r → ZMod n) := by
  have hk2 : 2 ≤ 2 ^ a := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) ha
  have hn2 : 2 ≤ n := by
    have h6 : 6 ≤ n := hn ▸ Nat.mul_le_mul hk2 hm
    omega
  have heven : Even n := by
    rw [hn, even_iff_two_dvd]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m
  intro hC
  have heq := etaConstant_eq_of_hasPropertyC hn2 heven (by omega) hC
  have hge := etaConstant_ge_of_eq_two_pow_mul_odd hr ha hm hodd hn
  have hpos := two_le_two_pow_mul_pred (r - 3) hm
  omega

/-- For every `r ≥ 4` and even `n ≥ 2`, `Fin r → ZMod n` satisfies `HasPropertyC` if and only if
`n = 2 ^ a` for some `a ≥ 1`. -/
theorem hasPropertyC_iff_exists_one_le_eq_two_pow {r n : ℕ} (hr : 4 ≤ r) (hn : 2 ≤ n)
    (heven : Even n) :
    HasPropertyC (Fin r → ZMod n) ↔ ∃ a ≥ 1, n = 2 ^ a := by
  refine ⟨fun hC ↦ ?_, fun ⟨a, ha, hna⟩ ↦ hasPropertyC_of_eq_two_pow (by omega) ha hna⟩
  rcases eq_two_pow_or_eq_two_pow_mul_odd_of_even hn heven with hpow | ⟨a, m, ha, hm, hodd, hnm⟩
  · exact hpow
  · exact False.elim (not_hasPropertyC_of_eq_two_pow_mul_odd hr ha hm hodd hnm hC)

/-- Complete even-exponent classification of Property C in rank at least four: for every `r ≥ 4`
and even `n ≥ 2`, `Fin r → ZMod n` satisfies `HasPropertyC` if and only if `n` is a power of
two. -/
theorem hasPropertyC_iff_exists_eq_two_pow {r n : ℕ} (hr : 4 ≤ r) (hn : 2 ≤ n)
    (heven : Even n) :
    HasPropertyC (Fin r → ZMod n) ↔ ∃ a : ℕ, n = 2 ^ a := by
  rw [hasPropertyC_iff_exists_one_le_eq_two_pow hr hn heven]
  refine ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_, ha⟩⟩
  by_contra hlt
  have ha0 : a = 0 := by omega
  rw [ha0, pow_zero] at ha
  omega

/-- For every `r ≥ 4` and even `n ≥ 2`, Harborth's short zero-sum lower bound
`etaConstant (Fin r → ZMod n) = (2 ^ r - 1) * (n - 1) + 1` is attained if and only if `n` is a
power of two. -/
theorem etaConstant_eq_two_pow_pred_mul_pred_add_one_iff {r n : ℕ} (hr : 4 ≤ r) (hn : 2 ≤ n)
    (heven : Even n) :
    etaConstant (Fin r → ZMod n) = (2 ^ r - 1) * (n - 1) + 1 ↔ ∃ a : ℕ, n = 2 ^ a := by
  refine ⟨fun heq ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · rcases eq_two_pow_or_eq_two_pow_mul_odd_of_even hn heven with
      ⟨a, _, hna⟩ | ⟨a, m, ha, hm, hodd, hnm⟩
    · exact ⟨a, hna⟩
    · have hge := etaConstant_ge_of_eq_two_pow_mul_odd hr ha hm hodd hnm
      have hpos := two_le_two_pow_mul_pred (r - 3) hm
      omega
  · have ha1 : 1 ≤ a := by
      by_contra hlt
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero] at ha
      omega
    exact etaConstant_of_eq_two_pow (by omega) ha1 ha

/-- For every `r ≥ 4` and even `n ≥ 2`, `HasPropertyD (Fin r → ZMod n)` and
`HasPropertyC (Fin r → ZMod n)` are equivalent. -/
theorem hasPropertyD_iff_hasPropertyC {r n : ℕ} (hr : 4 ≤ r) (hn : 2 ≤ n) (heven : Even n) :
    HasPropertyD (Fin r → ZMod n) ↔ HasPropertyC (Fin r → ZMod n) := by
  rw [hasPropertyD_iff_exists_eq_two_pow hr hn heven,
    hasPropertyC_iff_exists_eq_two_pow hr hn heven]

/-! ### Concrete intended-domain benchmarks and refutation of the general conjectures -/

/-- Over $C_6^4$ (`Fin 4 → ZMod 6`, $n = 6 = 2^1 \cdot 3$), the Erdős--Ginzburg--Ziv constant
satisfies `85 ≤ egzConstant (Fin 4 → ZMod 6)`, strictly exceeding Harborth's bound `81`. -/
theorem egzConstant_fin_four_zmod_six_ge : 85 ≤ egzConstant (Fin 4 → ZMod 6) :=
  egzConstant_ge_of_eq_two_pow_mul_odd (r := 4) (n := 6) (a := 1) (m := 3)
    (by decide) (by decide) (by decide) ⟨1, rfl⟩ rfl

/-- Over $C_6^4$ (`Fin 4 → ZMod 6`, $n = 6 = 2^1 \cdot 3$), the short zero-sum constant satisfies
`80 ≤ etaConstant (Fin 4 → ZMod 6)`, strictly exceeding Harborth's bound `76`. -/
theorem etaConstant_fin_four_zmod_six_ge : 80 ≤ etaConstant (Fin 4 → ZMod 6) :=
  etaConstant_ge_of_eq_two_pow_mul_odd (r := 4) (n := 6) (a := 1) (m := 3)
    (by decide) (by decide) (by decide) ⟨1, rfl⟩ rfl

/-- The rank-4 group $C_6^4$ (`Fin 4 → ZMod 6`) does not satisfy `HasPropertyD`. -/
theorem not_hasPropertyD_fin_four_zmod_six : ¬ HasPropertyD (Fin 4 → ZMod 6) :=
  not_hasPropertyD_of_eq_two_pow_mul_odd (r := 4) (n := 6) (a := 1) (m := 3)
    (by decide) (by decide) (by decide) ⟨1, rfl⟩ rfl

/-- The rank-4 group $C_6^4$ (`Fin 4 → ZMod 6`) does not satisfy `HasPropertyC`. -/
theorem not_hasPropertyC_fin_four_zmod_six : ¬ HasPropertyC (Fin 4 → ZMod 6) :=
  not_hasPropertyC_of_eq_two_pow_mul_odd (r := 4) (n := 6) (a := 1) (m := 3)
    (by decide) (by decide) (by decide) ⟨1, rfl⟩ rfl

/-- Refutation of the general Property D conjecture (Gao and Geroldinger, 2006), witnessed by
$C_6^4$ (`Fin 4 → ZMod 6`). -/
theorem not_propertyDConjecture : ¬ PropertyDConjecture := by
  rw [propertyDConjecture_iff]
  intro h
  exact not_hasPropertyD_fin_four_zmod_six (h (by decide) (by decide))

/-- Refutation of the general Property C conjecture (Gao, Hou, Schmid, and Thangadurai, 2007),
witnessed by $C_6^4$ (`Fin 4 → ZMod 6`). -/
theorem not_propertyCConjecture : ¬ PropertyCConjecture := by
  rw [propertyCConjecture_iff]
  intro h
  exact not_hasPropertyC_fin_four_zmod_six (h (by decide) (by decide))

/-- Over the composite power-of-two benchmark $C_4^4$ (`Fin 4 → ZMod 4`, $n = 4 = 2^2$), the
Erdős--Ginzburg--Ziv constant equals `49`. -/
theorem egzConstant_fin_four_zmod_four : egzConstant (Fin 4 → ZMod 4) = 49 :=
  egzConstant_of_eq_two_pow (r := 4) (a := 2) (n := 4) (by decide) (by decide) rfl

/-- Over the composite power-of-two benchmark $C_4^4$ (`Fin 4 → ZMod 4`, $n = 4 = 2^2$), the
short zero-sum constant equals `46`. -/
theorem etaConstant_fin_four_zmod_four : etaConstant (Fin 4 → ZMod 4) = 46 :=
  etaConstant_of_eq_two_pow (r := 4) (a := 2) (n := 4) (by decide) (by decide) rfl

/-- The composite power-of-two rank-4 group $C_4^4$ (`Fin 4 → ZMod 4`) satisfies `HasPropertyD`. -/
theorem hasPropertyD_fin_four_zmod_four : HasPropertyD (Fin 4 → ZMod 4) :=
  hasPropertyD_of_eq_two_pow (r := 4) (a := 2) (n := 4) (by decide) (by decide) rfl

/-- The composite power-of-two rank-4 group $C_4^4$ (`Fin 4 → ZMod 4`) satisfies `HasPropertyC`. -/
theorem hasPropertyC_fin_four_zmod_four : HasPropertyC (Fin 4 → ZMod 4) :=
  hasPropertyC_of_eq_two_pow (r := 4) (a := 2) (n := 4) (by decide) (by decide) rfl

end Papers.arxiv_2610_25271
