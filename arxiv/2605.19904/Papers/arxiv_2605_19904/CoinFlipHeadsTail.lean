module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Huang, "Moments for generalizations of
   a coin flip game", arXiv:2605.19904, https://arxiv.org/abs/2605.19904. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19904.CoinFlipHeads

/-!
# Coin-Flip Game Ended by a Run of Heads Followed by a Tails

Formalization of Section 3.2 (the game ended by $S = \mathrm{H}^k \mathrm{T}$) of *Moments for
generalizations of a coin flip game* by Jia Huang (`arXiv:2605.19904`,
`CoinMoment.tex`, lines 419–497):

* **Recursive moment formulas**: $E(Y^0) = 1$ for $0 \le p \le 1$, and for
  $n \ge 1$ and $0 < p < 1$, both the geometric-renewal recurrence with `zpow`-guarded tail series
  and the extended Eulerian recurrence via `CoinMoment.eulerianNum` and `CoinMoment.extEulerian`.
* **Closed forms for moments $1$–$5$**: explicit rational formulas in $p$,
  $p^k$, and $k$ for $E(Y), E(Y^2), E(Y^3), E(Y^4), E(Y^5)$.
* **Fair-coin ordered Bell recurrence & OEIS A162509**: recurrence in `Nat.orderedBell n` at
  $p = 1/2$ and exact OEIS A162509 table $(1, 4, 20, 124, 932, 8284, 85220, 997084)$ for
  $S = \mathrm{H}\mathrm{T}$.
* **Partial sums of order-$k$ Fibonacci numbers & word bijections**: `CoinMoment.orderFibPartialSum`
  ($\overline{F}_i^k$), two-term recurrence with non-underflow guard, partial-sum identity
  $\overline{F}_i^k = \sum_{m=0}^i F_m^k$ ($k \ge 1$, with $k = 0$ sharpness), special cases
  $k = 1, 2, 3, 4$, $1^k 0$-removal bijection
  `CoinMoment.firstEndsReplicateAppendFalseEquivAvoiding`, exact counts of `firstEndsOfLength` and
  `avoidingOfLength`, and the series $E(Y^n) = \sum_{i=1}^\infty i^n \overline{F}_{i-2}^k / 2^i$.
* **Swap-equivalence classes**: `CoinMoment.swapStep` and `CoinMoment.swapSetoid` ($\sim_a$),
  unique $1^k 0$-avoiding representatives via Church–Rosser confluence, cardinality formula, and the
  length-$5$ counterexample for $a = \mathrm{H}\mathrm{T}\mathrm{H}$.

## Main declarations

* `CoinMoment.summable_one_sub_mul_pow_div_zpow`, `CoinMoment.hasSum_one_sub_mul_pow_div_zpow`,
  `CoinMoment.integral_pow_zero_wordWaitTime_replicate_true_append_false`,
  `CoinMoment.integral_pow_wordWaitTime_replicate_true_append_false_rec`,
  `CoinMoment.integral_pow_wordWaitTime_replicate_true_append_false_eulerian`.
* `CoinMoment.integral_wordWaitTime_replicate_true_append_false_eq`,
  `CoinMoment.integral_sq_wordWaitTime_replicate_true_append_false`,
  `CoinMoment.integral_cube_wordWaitTime_replicate_true_append_false`,
  `CoinMoment.integral_pow_four_wordWaitTime_replicate_true_append_false`,
  `CoinMoment.integral_pow_five_wordWaitTime_replicate_true_append_false`.
* `CoinMoment.integral_fairCoin_pow_wordWaitTime_replicate_true_append_false`,
  `CoinMoment.fairCoin_wordWaitTime_one_append_false_table`.
* `CoinMoment.orderFibPartialSum`, `CoinMoment.orderFibPartialSum_def`,
  `CoinMoment.orderFibPartialSum_of_lt`, `CoinMoment.orderFibPartialSum_sub_one`,
  `CoinMoment.orderFibPartialSum_of_le`, `CoinMoment.orderFibPartialSum_add_eq_two_mul`,
  `CoinMoment.orderFibPartialSum_le_two_mul`, `CoinMoment.orderFibPartialSum_eq_two_mul_sub`,
  `CoinMoment.orderFibPartialSum_eq_sum_orderFib`, `CoinMoment.orderFibPartialSum_zero_zero_ne_sum`,
  `CoinMoment.orderFibPartialSum_one_of_nonneg`, `CoinMoment.orderFibPartialSum_two_eq_fib_sub_one`,
  `CoinMoment.orderFibPartialSum_three_table`, `CoinMoment.orderFibPartialSum_four_table`.
* `CoinMoment.wordAvoids_replicate_true_append_false_replicate`,
  `CoinMoment.firstEndsReplicateAppendFalseEquivAvoiding`,
  `CoinMoment.card_firstEndsOfLength_replicate_true_append_false`,
  `CoinMoment.card_firstEndsOfLength_replicate_true_append_false_add_two`,
  `CoinMoment.card_avoidingOfLength_replicate_true_append_false`,
  `CoinMoment.hasSum_fairCoin_wordWaitTime_replicate_true_append_false`,
  `CoinMoment.tsum_fairCoin_wordWaitTime_replicate_true_append_false`.
* `CoinMoment.swapStep`, `CoinMoment.swapSetoid`, `CoinMoment.existsUnique_avoiding_of_swapSetoid`,
  `CoinMoment.avoidingReplicateAppendFalseEquivQuotient`, `CoinMoment.natCard_quotient_swapSetoid`,
  `CoinMoment.card_quotient_swapSetoid`, `CoinMoment.counterexample_swapSetoid_avoiding`,
  `CoinMoment.not_injective_quotient_mk_avoiding_counterexample`.

## Source correspondence

* `CoinMoment.tex` (Section 3.2, lines 419–497):
  * `\label{thm:HkT}` (lines 423–448): base case, `zpow` tail series, and both recurrences.
  * `\label{cor:HkT}` (lines 452–463): moments $E(Y)$ through $E(Y^5)$.
  * Unlabelled corollary (lines 474–480): fair-coin `Nat.orderedBell` recurrence.
  * Remark (lines 482–496): A162509 table, `orderFibPartialSum` API/bijections/series, and Bates
    et al. swap-equivalence characterization + counterexample.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace CoinMoment

section HeadsTailRecurrence

private lemma wordProb_replicate_true_append_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    wordProb (coinMeasure p hp0 hp1) (List.replicate r true ++ [false]) = p ^ r * (1 - p) := by
  rw [wordProb_append, wordProb_replicate, wordProb_cons, wordProb_nil,
    coinMeasure_real_true, coinMeasure_real_false, mul_one]

private lemma wordProb_replicate_true_append_false_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) :
    0 < wordProb (coinMeasure p hp0.le hp1.le) (List.replicate k true ++ [false]) := by
  rw [wordProb_replicate_true_append_false]; exact mul_pos (pow_pos hp0 k) (sub_pos.mpr hp1)

private lemma wordFirstEnds_replicate_true_append_false_of_le {k r : ℕ} (hkr : k ≤ r) :
    WordFirstEnds (List.replicate k true ++ [false]) (List.replicate r true ++ [false]) := by
  refine (wordFirstEnds_iff_dropLast_avoids (by simp)).mpr ⟨?_, ?_⟩
  · refine ⟨List.replicate (r - k) true, ?_⟩
    rw [← List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel hkr]
  · rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
    intro ⟨l, t, hlt⟩; have hmem : false ∈ List.replicate r true := by rw [← hlt]; simp
    simp at hmem

private lemma no_nonempty_prefix_headsTail_suffix_of_lt {k r : ℕ} (hr : r < k) :
    ∀ R : List Bool, R ≠ [] → R <+: (List.replicate k true ++ [false]) →
      ¬ R <:+ (List.replicate r true ++ [false]) := by
  intro R hRne hpref hsuff
  have hlen : R.length ≤ r + 1 := by
    simpa [List.length_append, List.length_replicate] using hsuff.length_le
  have hR_pref_k : R <+: List.replicate k true := by
    obtain ⟨t, ht⟩ := hpref; have htake := congrArg (List.take R.length) ht
    rw [List.take_left, List.take_append_of_le_length (by simp; omega)] at htake
    exact htake ▸ List.take_prefix R.length (List.replicate k true)
  have htrue : R.getLast hRne = true :=
    (List.mem_replicate.mp (hR_pref_k.subset (List.getLast_mem hRne))).2
  have hfalse : R.getLast hRne = false := by
    rcases hsuff with ⟨l, hl⟩
    have hlast := congrArg (fun x : List Bool ↦ x.getLast?) hl
    rw [List.getLast?_append_of_ne_nil _ hRne, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_eq_some_getLast hRne] at hlast
    simpa only [List.getLast?_singleton, Option.some.injEq] using hlast
  exact Bool.noConfusion (htrue.symm.trans hfalse)

private lemma infPrefix_disjoint_headsTail {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint
      {ω : ℕ → Bool | List.infPrefix ω (r₁ + 1) = List.replicate r₁ true ++ [false]}
      {ω : ℕ → Bool | List.infPrefix ω (r₂ + 1) = List.replicate r₂ true ++ [false]} := by
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [Set.disjoint_left]; intro ω h1 h2
  have hfalse : ω r₁ = false := by
    simpa [List.getElem?_append_right] using congrArg (fun l : List Bool ↦ l[r₁]?) h1
  have htrue : ω r₁ = true := by
    have h := congrArg (fun l : List Bool ↦ l[r₁]?) h2
    rw [List.getElem?_infPrefix, ite_eq_left (by omega : r₁ < r₂ + 1),
      List.getElem?_append_left (by simp [hlt]),
      List.getElem?_eq_getElem (by simp [hlt])] at h
    simpa only [List.getElem_replicate, Option.some.injEq] using h
  exact Bool.noConfusion (htrue.symm.trans hfalse)

private lemma ae_mem_iUnion_firstTail {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∀ᵐ ω ∂(iidMeasure (coinMeasure p hp0 hp1.le)),
      ω ∈ ⋃ r : ℕ,
        {ω : ℕ → Bool | List.infPrefix ω (r + 1) = List.replicate r true ++ [false]} := by
  classical
  have hfalse_pos : 0 < wordProb (coinMeasure p hp0 hp1.le) [false] := by
    rw [wordProb_cons, wordProb_nil, mul_one, coinMeasure_real_false]; linarith
  filter_upwards [ae_exists_hasWordAt (coinMeasure p hp0 hp1.le) hfalse_pos] with ω ⟨d, hd⟩
  have hex : ∃ j : ℕ, ω j = false := by
    obtain ⟨j, _, hj⟩ := List.mem_infPrefix.mp (hd.subset List.mem_cons_self); exact ⟨j, hj⟩
  let r := Nat.find hex
  refine Set.mem_iUnion.mpr ⟨r, List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
  rw [List.length_infPrefix] at hj; rw [List.getElem_infPrefix]
  by_cases hjr : j < r
  · have hωj : ω j = true := by
      have hnf := Nat.find_min hex hjr; cases h : ω j <;> simp_all
    rw [hωj, List.getElem_append_left (by simp [hjr])]; simp
  · have hj_eq : j = r := by omega
    subst hj_eq; rw [List.getElem_append_right (by simp)]
    simp only [List.length_replicate, tsub_self, List.getElem_cons_zero]; exact Nat.find_spec hex

private lemma setIntegral_headsTail_renewal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k n r : ℕ}
    (hr : r < k) :
    ∫ ω in {ω : ℕ → Bool | List.infPrefix ω (r + 1) = List.replicate r true ++ [false]},
        (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      p ^ r * (1 - p) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - j) *
            ∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ j
              ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) := by
  let μ₀ := coinMeasure p hp0.le hp1.le; let μ := iidMeasure μ₀
  let S := List.replicate k true ++ [false]; let u := List.replicate r true ++ [false]
  have hS_pos : 0 < wordProb μ₀ S := wordProb_replicate_true_append_false_pos hp0 hp1 k
  have hren := setIntegral_pow_wordWaitTime_of_prefix_renewal μ₀ hS_pos
    (WordAvoids.of_length_lt (by simp [S, hr]))
    (no_nonempty_prefix_headsTail_suffix_of_lt hr) n
  have hint_eq : ∫ ω, (((r + 1 : ℕ) : ℝ) + (wordWaitTime S ω : ℝ)) ^ n ∂μ =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - j) *
        ∫ ω, (wordWaitTime S ω : ℝ) ^ j ∂μ := by
    have hexp : (fun ω ↦ (((r + 1 : ℕ) : ℝ) + (wordWaitTime S ω : ℝ)) ^ n) = fun ω ↦
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - j) * (wordWaitTime S ω : ℝ) ^ j := by
      ext ω; rw [add_comm (((r + 1 : ℕ) : ℝ)) (wordWaitTime S ω : ℝ), add_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, integral_finsetSum _ fun j _ ↦ (integrable_pow_wordWaitTime μ₀ hS_pos j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  calc ∫ ω in {ω : ℕ → Bool | List.infPrefix ω (r + 1) = u}, (wordWaitTime S ω : ℝ) ^ n ∂μ
      = wordProb μ₀ u * ∫ ω, (((r + 1 : ℕ) : ℝ) + (wordWaitTime S ω : ℝ)) ^ n ∂μ := by
        simpa [u, μ, show u.length = r + 1 by simp [u]] using hren
    _ = _ := by rw [wordProb_replicate_true_append_false, hint_eq]

private lemma zpow_tail_term_eq {p : ℝ} (hp : p ≠ 0) (k n i : ℕ) :
    ((i + 1 : ℕ) : ℝ) ^ n * p ^ (i + 1) * ((1 - p) / p ^ (k + 1)) =
      (1 - p) * ((i + 1 : ℕ) : ℝ) ^ n / p ^ ((k : ℤ) - ((i + 1 : ℕ) : ℤ) + 1) := by
  have hsub : (k : ℤ) - ((i + 1 : ℕ) : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) := by
    push_cast; omega
  rw [hsub, zpow_sub₀ hp, zpow_natCast, zpow_natCast, div_div_eq_mul_div]
  field_simp [pow_ne_zero (k + 1) hp, pow_ne_zero (i + 1) hp]

/-- Summability of the tail series $\sum_{i=1}^\infty (1 - p) i^n / p^{k - i + 1}$ (using integer
`zpow` so negative exponents for $i > k + 1$ are not truncated) when $0 < p < 1$. -/
theorem summable_one_sub_mul_pow_div_zpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k n : ℕ) :
    Summable (fun i : ℕ ↦
      (1 - p) * ((i + 1 : ℕ) : ℝ) ^ n / p ^ ((k : ℤ) - ((i + 1 : ℕ) : ℤ) + 1)) := by
  have hc := (hasSum_pow_mul_carlitz (n := n) (x := p) (abs_lt.mpr ⟨by linarith, hp1⟩)).summable
  refine (((summable_nat_add_iff 1).mpr hc).mul_right ((1 - p) / p ^ (k + 1))).congr fun i ↦ ?_
  simpa [Nat.add_comm i 1] using zpow_tail_term_eq hp0.ne' k n i

/-- Identification of the `zpow` tail series via Carlitz's identity when $1 \le n$ and
$0 < p < 1$: $\sum_{i=1}^\infty \frac{(1 - p) i^n}{p^{k - i + 1}} =
\sum_{i=0}^n \frac{e_{n,i} p^i}{(1 - p)^n p^{k + 1}}$. -/
theorem hasSum_one_sub_mul_pow_div_zpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    HasSum
      (fun i : ℕ ↦
        (1 - p) * ((i + 1 : ℕ) : ℝ) ^ n / p ^ ((k : ℤ) - ((i + 1 : ℕ) : ℤ) + 1))
      (∑ i ∈ Finset.range (n + 1),
        (eulerianNum n i : ℝ) * p ^ i / ((1 - p) ^ n * p ^ (k + 1))) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr
    (hasSum_pow_mul_carlitz (n := n) (x := p) (abs_lt.mpr ⟨by linarith, hp1⟩))
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega : n ≠ 0), zero_mul,
    sub_zero] at hshift
  have hmul := hshift.mul_right ((1 - p) / p ^ (k + 1))
  have hfun : (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ n * p ^ (i + 1) * ((1 - p) / p ^ (k + 1))) =
      fun i : ℕ ↦ (1 - p) * ((i + 1 : ℕ) : ℝ) ^ n / p ^ ((k : ℤ) - ((i + 1 : ℕ) : ℤ) + 1) :=
    funext fun i ↦ zpow_tail_term_eq hp0.ne' k n i
  have hrhs : (∑ i ∈ Finset.range (n + 1), (eulerianNum n i : ℝ) * p ^ i) / (1 - p) ^ (n + 1) *
        ((1 - p) / p ^ (k + 1)) =
      ∑ i ∈ Finset.range (n + 1),
        (eulerianNum n i : ℝ) * p ^ i / ((1 - p) ^ n * p ^ (k + 1)) := by
    rw [← Finset.sum_div, div_mul_div_comm, pow_succ (1 - p) n]
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
    field_simp [h1p, pow_ne_zero (k + 1) hp0.ne', pow_ne_zero n h1p]
  rw [hfun, hrhs] at hmul; exact hmul

private lemma sum_Icc_one_sub_mul_pow_div_eq_eulerian {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) {m N : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∑ i ∈ Finset.Icc 1 k, (1 - p) * (i : ℝ) ^ m / p ^ (k - i + 1) =
      ∑ i ∈ Finset.range (N + 1),
        ((eulerianNum m i : ℝ) * p ^ i - extEulerian (k : ℝ) m i * p ^ (k + i + 1)) /
          ((1 - p) ^ m * p ^ (k + 1)) := by
  have hp_ne0 : p ≠ 0 := hp0.ne'; have h1p_ne0 : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hIcc_eq :
      ∑ i ∈ Finset.Icc 1 k, (1 - p) * (i : ℝ) ^ m / p ^ (k - i + 1) =
        ((1 - p) / p ^ (k + 1)) * ∑ d ∈ Finset.range (k + 1), (d : ℝ) ^ m * p ^ d := by
    rw [Finset.sum_range_succ' (f := fun d : ℕ ↦ (d : ℝ) ^ m * p ^ d) k, Nat.cast_zero,
      zero_pow (by omega), zero_mul, add_zero, Finset.mul_sum]
    have hIcc_range :
        ∑ i ∈ Finset.Icc 1 k, (1 - p) * (i : ℝ) ^ m / p ^ (k - i + 1) =
          ∑ r ∈ Finset.range k, (1 - p) * ((r + 1 : ℕ) : ℝ) ^ m / p ^ (k - (r + 1) + 1) :=
      Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩,
          Nat.add_sub_cancel r 1⟩)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1])
    rw [hIcc_range]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
    have hpow : p ^ (k - (r + 1) + 1) * p ^ (r + 1) = p ^ (k + 1) := by
      rw [← pow_add, show k - (r + 1) + 1 + (r + 1) = k + 1 by omega]
    field_simp [hp_ne0]; rw [← hpow]
  rw [hIcc_eq, sum_range_pow_mul_eq hp1.ne m k, Finset.mul_sum]
  have hsplit :
      ∑ i ∈ Finset.range (N + 1),
          ((eulerianNum m i : ℝ) * p ^ i - extEulerian (k : ℝ) m i * p ^ (k + i + 1)) /
            ((1 - p) ^ m * p ^ (k + 1)) =
        ∑ i ∈ Finset.range (m + 1),
          ((eulerianNum m i : ℝ) * p ^ i - extEulerian (k : ℝ) m i * p ^ (k + i + 1)) /
            ((1 - p) ^ m * p ^ (k + 1)) := by
    symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
    have hlt : m < i := by simp only [Finset.mem_range, not_lt] at hi; omega
    rw [eulerianNum_eq_zero_of_lt hlt, extEulerian_eq_zero_of_lt (k : ℝ) hlt]; simp
  rw [hsplit]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ (1 - p) m]
  field_simp [pow_ne_zero (k + 1) hp_ne0, pow_ne_zero m h1p_ne0, h1p_ne0]

/-- Base moment $E(Y^0) = 1$ for `S = List.replicate k true ++ [false]`. -/
theorem integral_pow_zero_wordWaitTime_replicate_true_append_false (k : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ 0
      ∂(iidMeasure (coinMeasure p hp0 hp1)) = 1 := by simp

/-- Recursive moment formula (`\label{thm:HkT}`, first identity) for
`S = List.replicate k true ++ [false]` when `0 < p < 1` and `1 ≤ n`. -/
theorem integral_pow_wordWaitTime_replicate_true_append_false_rec {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {k n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      ∑ j ∈ Finset.Ico 1 n,
          (n.choose j : ℝ) *
            (∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ j
              ∂(iidMeasure (coinMeasure p hp0.le hp1.le))) *
            ∑ i ∈ Finset.Icc 1 k, (1 - p) * (i : ℝ) ^ (n - j) / p ^ (k - i + 1) +
        ∑' i : ℕ,
          (1 - p) * ((i + 1 : ℕ) : ℝ) ^ n / p ^ ((k : ℤ) - ((i + 1 : ℕ) : ℤ) + 1) := by
  have hgeom : ∑ r ∈ Finset.range k, p ^ r * (1 - p) = 1 - p ^ k := by
    clear hn; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  let μ₀ := coinMeasure p hp0.le hp1.le; let μ := iidMeasure μ₀
  let S := List.replicate k true ++ [false]
  let A : ℕ → Set (ℕ → Bool) :=
    fun r ↦ {ω | List.infPrefix ω (r + 1) = List.replicate r true ++ [false]}
  have hS_pos : 0 < wordProb μ₀ S := wordProb_replicate_true_append_false_pos hp0 hp1 k
  let E : ℕ → ℝ := fun j ↦ ∫ ω, (wordWaitTime S ω : ℝ) ^ j ∂μ
  let f : ℕ → ℝ := fun r ↦ ∫ ω in A r, (wordWaitTime S ω : ℝ) ^ n ∂μ
  let g : ℕ → ℝ := fun r ↦ p ^ r * (1 - p) * ((r + 1 : ℕ) : ℝ) ^ n
  have hf_sum : HasSum f (E n) := by
    have hU_ae : (⋃ r : ℕ, A r : Set (ℕ → Bool)) =ᵐ[μ] Set.univ := by
      rw [ae_eq_univ]; filter_upwards [ae_mem_iUnion_firstTail hp0.le hp1] with ω hmem; exact hmem
    have hU : ∫ ω in ⋃ r : ℕ, A r, (wordWaitTime S ω : ℝ) ^ n ∂μ = E n := by
      rw [setIntegral_congr_set hU_ae, setIntegral_univ]
    rw [← hU]
    exact hasSum_integral_iUnion (fun r ↦ measurableSet_infPrefix (r + 1) _)
      (fun _ _ hne ↦ infPrefix_disjoint_headsTail hne)
      (integrable_pow_wordWaitTime μ₀ hS_pos n).integrableOn
  have hg_sum : Summable g := by
    have hc := (hasSum_pow_mul_carlitz (n := n) (x := p) (abs_lt.mpr ⟨by linarith, hp1⟩)).summable
    refine (((summable_nat_add_iff 1).mpr hc).mul_right ((1 - p) / p)).congr fun r ↦ ?_
    dsimp only [g]; rw [pow_succ]; field_simp [hp0.ne']
  have hf_ge : ∀ r : ℕ, k ≤ r → f r = g r := fun r hkr ↦ by
    dsimp only [f, g]
    simpa [A, μ, μ₀, wordProb_replicate_true_append_false] using
      setIntegral_pow_wordWaitTime_of_wordFirstEnds μ₀
        (wordFirstEnds_replicate_true_append_false_of_le hkr) n
  have hf_lt : ∀ r ∈ Finset.range k,
      f r = g r +
        (p ^ r * (1 - p) *
          ∑ j ∈ Finset.Ico 1 n, (n.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - j) * E j) +
        p ^ r * (1 - p) * E n := fun r hr ↦ by
    rw [show f r = p ^ r * (1 - p) *
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - j) * E j from
      setIntegral_headsTail_renewal hp0 hp1 (Finset.mem_range.mp hr), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), Finset.sum_Ico_succ_top hn]
    have hE0 : E 0 = 1 := by simp [E]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, hE0, mul_one,
      Nat.choose_self, Nat.sub_self, pow_zero]
    dsimp only [g]; ring
  have hfg : E n = (∑ r ∈ Finset.range k, (f r - g r)) + ∑' r : ℕ, g r := by
    have h1 := hf_sum.summable.sum_add_tsum_nat_add k
    have h2 := hg_sum.sum_add_tsum_nat_add k
    have htail : ∑' m : ℕ, f (m + k) = ∑' m : ℕ, g (m + k) :=
      tsum_congr fun m ↦ hf_ge (m + k) (Nat.le_add_left k m)
    rw [hf_sum.tsum_eq] at h1; rw [Finset.sum_sub_distrib]; linarith
  have hdiff : ∑ r ∈ Finset.range k, (f r - g r) =
      (∑ j ∈ Finset.Ico 1 n, (n.choose j : ℝ) * E j *
        ∑ r ∈ Finset.range k, p ^ r * (1 - p) * ((r + 1 : ℕ) : ℝ) ^ (n - j)) +
        (1 - p ^ k) * E n := by
    have h1 : ∑ r ∈ Finset.range k, (f r - g r) = ∑ r ∈ Finset.range k,
        ((p ^ r * (1 - p) *
          ∑ j ∈ Finset.Ico 1 n, (n.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - j) * E j) +
          p ^ r * (1 - p) * E n) := Finset.sum_congr rfl fun r hr ↦ by rw [hf_lt r hr]; ring
    rw [h1, Finset.sum_add_distrib]; congr 1
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    · simp only [← Finset.sum_mul, hgeom]
  have hmul : p ^ k * E n = (∑ j ∈ Finset.Ico 1 n, (n.choose j : ℝ) * E j *
      ∑ r ∈ Finset.range k, p ^ r * (1 - p) * ((r + 1 : ℕ) : ℝ) ^ (n - j)) + ∑' r : ℕ, g r := by
    rw [hdiff] at hfg; linarith
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
  have hdiv := congrArg (· / p ^ k) hmul
  rw [mul_div_cancel_left₀ _ hpk_ne, add_div] at hdiv; change E n = _; rw [hdiv]; congr 1
  · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_div_assoc]; congr 1; rw [Finset.sum_div]
    refine Finset.sum_bij (fun r _ ↦ r + 1)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
        by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun r hr ↦ ?_)
    have hrk : r + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
    have hpow : p ^ r * p ^ (k - (r + 1) + 1) = p ^ k := by
      rw [← pow_add, show r + (k - (r + 1) + 1) = k by omega]
    field_simp [hp0.ne', hpk_ne]; rw [← hpow]
  · rw [← tsum_div_const]; refine tsum_congr fun i ↦ ?_; dsimp only [g]
    have hsub : (k : ℤ) - ((i + 1 : ℕ) : ℤ) + 1 = (k : ℤ) - (i : ℤ) := by push_cast; omega
    rw [hsub, zpow_sub₀ hp0.ne', zpow_natCast, zpow_natCast]
    field_simp [hpk_ne, pow_ne_zero i hp0.ne']

/-- Recursive moment formula (`\label{thm:HkT}`, second identity via Eulerian and extended
Eulerian numbers) for `S = List.replicate k true ++ [false]` when `0 < p < 1` and `1 ≤ n`. -/
theorem integral_pow_wordWaitTime_replicate_true_append_false_eulerian {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {k n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      ∑ j ∈ Finset.Ico 1 n,
          (n.choose j : ℝ) *
            (∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ j
              ∂(iidMeasure (coinMeasure p hp0.le hp1.le))) *
            ∑ i ∈ Finset.range (n + 1),
              ((eulerianNum (n - j) i : ℝ) * p ^ i -
                extEulerian (k : ℝ) (n - j) i * p ^ (k + i + 1)) /
                ((1 - p) ^ (n - j) * p ^ (k + 1)) +
        ∑ i ∈ Finset.range (n + 1),
          (eulerianNum n i : ℝ) * p ^ i / ((1 - p) ^ n * p ^ (k + 1)) := by
  rw [integral_pow_wordWaitTime_replicate_true_append_false_rec hp0 hp1 hn,
    (hasSum_one_sub_mul_pow_div_zpow hp0 hp1 k hn).tsum_eq]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn := Finset.mem_Ico.mp hj
  rw [sum_Icc_one_sub_mul_pow_div_eq_eulerian hp0 hp1 k (m := n - j) (N := n)
    (by omega) (by omega)]

end HeadsTailRecurrence

section ClosedFormsOneToFive

private lemma ht_sum_eulerian_factor (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m N : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∑ i ∈ Finset.range (N + 1),
        ((eulerianNum m i : ℝ) * p ^ i - extEulerian (k : ℝ) m i * p ^ (k + i + 1)) /
          ((1 - p) ^ m * p ^ (k + 1)) =
      (∑ i ∈ Finset.range (m + 1),
        ((eulerianNum m i : ℝ) * p ^ i - extEulerian (k : ℝ) m i * p ^ (k + 1) * p ^ i)) /
        ((1 - p) ^ m * p ^ (k + 1)) := by
  rw [← sum_Icc_one_sub_mul_pow_div_eq_eulerian hp0 hp1 k hm1 hmN,
    sum_Icc_one_sub_mul_pow_div_eq_eulerian hp0 hp1 k hm1 le_rfl, ← Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show k + i + 1 = (k + 1) + i by omega, pow_add, mul_assoc]

private lemma ht_inner_one (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range (N + 1),
        ((eulerianNum 1 i : ℝ) * p ^ i - extEulerian (k : ℝ) 1 i * p ^ (k + i + 1)) /
          ((1 - p) * p ^ (k + 1)) =
      (p - ((1 + (k : ℝ)) - (k : ℝ) * p) * p ^ (k + 1)) / ((1 - p) * p ^ (k + 1)) := by
  have h := ht_sum_eulerian_factor k hp0 hp1 le_rfl hN; simp only [pow_one] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    extEulerian_right_zero, extEulerian_diag]
  simp; ring

private lemma ht_inner_two (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N : ℕ} (hN : 2 ≤ N) :
    ∑ i ∈ Finset.range (N + 1),
        ((eulerianNum 2 i : ℝ) * p ^ i - extEulerian (k : ℝ) 2 i * p ^ (k + i + 1)) /
          ((1 - p) ^ 2 * p ^ (k + 1)) =
      (p + p ^ 2 - ((1 + (k : ℝ)) ^ 2 + (1 - 2 * (k : ℝ) - 2 * (k : ℝ) ^ 2) * p +
          (k : ℝ) ^ 2 * p ^ 2) * p ^ (k + 1)) / ((1 - p) ^ 2 * p ^ (k + 1)) := by
  have he1 : extEulerian (k : ℝ) 2 1 = 1 - 2 * (k : ℝ) - 2 * (k : ℝ) ^ 2 := by
    rw [extEulerian_eq_sum_choose]; norm_num [Finset.sum_range_succ]; ring
  rw [ht_sum_eulerian_factor k hp0 hp1 (by omega) hN, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    extEulerian_right_zero, he1, extEulerian_diag]
  simp; ring

private lemma ht_inner_three (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N : ℕ} (hN : 3 ≤ N) :
    ∑ i ∈ Finset.range (N + 1),
        ((eulerianNum 3 i : ℝ) * p ^ i - extEulerian (k : ℝ) 3 i * p ^ (k + i + 1)) /
          ((1 - p) ^ 3 * p ^ (k + 1)) =
      (p + 4 * p ^ 2 + p ^ 3 - ((1 + (k : ℝ)) ^ 3 +
          (4 - 6 * (k : ℝ) ^ 2 - 3 * (k : ℝ) ^ 3) * p +
          (1 - 3 * (k : ℝ) + 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) ^ 3) * p ^ 2 -
          (k : ℝ) ^ 3 * p ^ 3) * p ^ (k + 1)) / ((1 - p) ^ 3 * p ^ (k + 1)) := by
  have he1 : extEulerian (k : ℝ) 3 1 = 4 - 6 * (k : ℝ) ^ 2 - 3 * (k : ℝ) ^ 3 := by
    rw [extEulerian_eq_sum_choose]; norm_num [Finset.sum_range_succ]; ring
  have he2 : extEulerian (k : ℝ) 3 2 = 1 - 3 * (k : ℝ) + 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) ^ 3 := by
    rw [extEulerian_eq_sum_choose]
    norm_num [Finset.sum_range_succ, show Nat.choose 4 2 = 6 by decide]; ring
  rw [ht_sum_eulerian_factor k hp0 hp1 (by omega) hN, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    extEulerian_right_zero, he1, he2, extEulerian_diag]
  norm_num [show eulerianNum 3 0 = 0 by decide, show eulerianNum 3 1 = 1 by decide,
    show eulerianNum 3 2 = 4 by decide, show eulerianNum 3 3 = 1 by decide]; ring

private lemma ht_inner_four (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N : ℕ} (hN : 4 ≤ N) :
    ∑ i ∈ Finset.range (N + 1),
        ((eulerianNum 4 i : ℝ) * p ^ i - extEulerian (k : ℝ) 4 i * p ^ (k + i + 1)) /
          ((1 - p) ^ 4 * p ^ (k + 1)) =
      (p + 11 * p ^ 2 + 11 * p ^ 3 + p ^ 4 - ((1 + (k : ℝ)) ^ 4 +
          (11 + 12 * (k : ℝ) - 6 * (k : ℝ) ^ 2 - 12 * (k : ℝ) ^ 3 - 4 * (k : ℝ) ^ 4) * p +
          (11 - 12 * (k : ℝ) - 6 * (k : ℝ) ^ 2 + 12 * (k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 4) * p ^ 2 +
          (1 - 4 * (k : ℝ) + 6 * (k : ℝ) ^ 2 - 4 * (k : ℝ) ^ 3 - 4 * (k : ℝ) ^ 4) * p ^ 3 +
          (k : ℝ) ^ 4 * p ^ 4) * p ^ (k + 1)) / ((1 - p) ^ 4 * p ^ (k + 1)) := by
  have he1 : extEulerian (k : ℝ) 4 1 =
      11 + 12 * (k : ℝ) - 6 * (k : ℝ) ^ 2 - 12 * (k : ℝ) ^ 3 - 4 * (k : ℝ) ^ 4 := by
    rw [extEulerian_eq_sum_choose]; norm_num [Finset.sum_range_succ]; ring
  have he2 : extEulerian (k : ℝ) 4 2 =
      11 - 12 * (k : ℝ) - 6 * (k : ℝ) ^ 2 + 12 * (k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 4 := by
    rw [extEulerian_eq_sum_choose]
    norm_num [Finset.sum_range_succ, show Nat.choose 5 2 = 10 by decide]; ring
  have he3 : extEulerian (k : ℝ) 4 3 =
      1 - 4 * (k : ℝ) + 6 * (k : ℝ) ^ 2 - 4 * (k : ℝ) ^ 3 - 4 * (k : ℝ) ^ 4 := by
    rw [extEulerian_eq_sum_choose]
    norm_num [Finset.sum_range_succ, show Nat.choose 5 2 = 10 by decide,
      show Nat.choose 5 3 = 10 by decide]; ring
  rw [ht_sum_eulerian_factor k hp0 hp1 (by omega) hN, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, extEulerian_right_zero, he1, he2, he3, extEulerian_diag]
  norm_num [show eulerianNum 4 0 = 0 by decide, show eulerianNum 4 1 = 1 by decide,
    show eulerianNum 4 2 = 11 by decide, show eulerianNum 4 3 = 11 by decide,
    show eulerianNum 4 4 = 1 by decide]; ring

/-- First moment: $E(Y) = \frac{1}{(1 - p) p^k}$ for
`S = List.replicate k true ++ [false]` and `0 < p < 1`. -/
theorem integral_wordWaitTime_replicate_true_append_false_eq (k : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ)
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      1 / ((1 - p) * p ^ k) := by
  have h1 := integral_pow_wordWaitTime_replicate_true_append_false_eulerian hp0 hp1 (k := k)
    (n := 1) le_rfl
  simp only [pow_one, Finset.Ico_self, Finset.sum_empty, zero_add, Finset.sum_range_succ,
    Finset.sum_range_zero, eulerianNum_succ_zero, Nat.cast_zero, zero_mul, zero_div,
    eulerianNum_succ_succ, eulerianNum_zero_succ, mul_zero, Nat.sub_zero, eulerianNum_zero_zero,
    Nat.cast_one, one_mul] at h1
  rw [h1, pow_succ p k]; field_simp [hp0.ne', pow_ne_zero k hp0.ne', sub_ne_zero.mpr hp1.ne']

/-- Second moment:
$E(Y^2) = \frac{2}{(1 - p)^2 p^{2k}} - \frac{2k + 1}{(1 - p) p^k}$. -/
theorem integral_sq_wordWaitTime_replicate_true_append_false (k : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ 2
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      2 / ((1 - p) ^ 2 * p ^ (2 * k)) - (2 * (k : ℝ) + 1) / ((1 - p) * p ^ k) := by
  have h2 := integral_pow_wordWaitTime_replicate_true_append_false_eulerian hp0 hp1 (k := k)
    (n := 2) (by omega)
  rw [show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide, Finset.sum_singleton,
    show 2 - 1 = 1 by rfl, Nat.choose_one_right, Nat.cast_two] at h2
  simp only [pow_one] at h2
  rw [integral_wordWaitTime_replicate_true_append_false_eq k hp0 hp1,
    ht_inner_one k hp0 hp1 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [show eulerianNum 2 0 = 0 by decide, show eulerianNum 2 1 = 1 by decide,
    show eulerianNum 2 2 = 1 by decide] at h2
  rw [h2, pow_succ p k, show 2 * k = k + k by omega, pow_add]
  field_simp [hp0.ne', pow_ne_zero k hp0.ne', sub_ne_zero.mpr hp1.ne']; ring

/-- Third moment: explicit rational formula for $E(Y^3)$ when
`S = List.replicate k true ++ [false]` and `0 < p < 1`. -/
theorem integral_cube_wordWaitTime_replicate_true_append_false (k : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ 3
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      6 / ((1 - p) ^ 3 * p ^ (3 * k)) - (12 * (k : ℝ) + 6) / ((1 - p) ^ 2 * p ^ (2 * k)) +
        (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) / ((1 - p) * p ^ k) := by
  have h3 := integral_pow_wordWaitTime_replicate_true_append_false_eulerian hp0 hp1 (k := k)
    (n := 3) (by omega)
  rw [show (Finset.Ico 1 3 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide),
    show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.choose_one_right,
    show Nat.choose 3 2 = 3 by decide] at h3
  simp only [pow_one] at h3
  rw [integral_wordWaitTime_replicate_true_append_false_eq k hp0 hp1,
    integral_sq_wordWaitTime_replicate_true_append_false k hp0 hp1,
    ht_inner_two k hp0 hp1 (by omega), ht_inner_one k hp0 hp1 (by omega),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at h3
  norm_num [show eulerianNum 3 0 = 0 by decide, show eulerianNum 3 1 = 1 by decide,
    show eulerianNum 3 2 = 4 by decide, show eulerianNum 3 3 = 1 by decide] at h3
  rw [h3, pow_succ p k, show 2 * k = k + k by omega, show 3 * k = k + k + k by omega,
    pow_add, pow_add]
  field_simp [hp0.ne', pow_ne_zero k hp0.ne', sub_ne_zero.mpr hp1.ne']; ring

/-- Fourth moment: explicit rational formula for $E(Y^4)$ when
`S = List.replicate k true ++ [false]` and `0 < p < 1`. -/
theorem integral_pow_four_wordWaitTime_replicate_true_append_false (k : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ 4
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      24 / ((1 - p) ^ 4 * p ^ (4 * k)) - (72 * (k : ℝ) + 36) / ((1 - p) ^ 3 * p ^ (3 * k)) +
        (48 * (k : ℝ) ^ 2 + 48 * (k : ℝ) + 14) / ((1 - p) ^ 2 * p ^ (2 * k)) -
        (4 * (k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 1) / ((1 - p) * p ^ k) := by
  have h4 := integral_pow_wordWaitTime_replicate_true_append_false_eulerian hp0 hp1 (k := k)
    (n := 4) (by omega)
  rw [show (Finset.Ico 1 4 : Finset ℕ) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl,
    show 4 - 3 = 1 by rfl, Nat.choose_one_right, show Nat.choose 4 2 = 6 by decide,
    show Nat.choose 4 3 = 4 by decide] at h4
  simp only [pow_one] at h4
  rw [integral_wordWaitTime_replicate_true_append_false_eq k hp0 hp1,
    integral_sq_wordWaitTime_replicate_true_append_false k hp0 hp1,
    integral_cube_wordWaitTime_replicate_true_append_false k hp0 hp1,
    ht_inner_three k hp0 hp1 (by omega), ht_inner_two k hp0 hp1 (by omega),
    ht_inner_one k hp0 hp1 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h4
  norm_num [show eulerianNum 4 0 = 0 by decide, show eulerianNum 4 1 = 1 by decide,
    show eulerianNum 4 2 = 11 by decide, show eulerianNum 4 3 = 11 by decide,
    show eulerianNum 4 4 = 1 by decide] at h4
  rw [h4, pow_succ p k, show 2 * k = k + k by omega, show 3 * k = k + k + k by omega,
    show 4 * k = k + k + k + k by omega, pow_add, pow_add, pow_add]
  field_simp [hp0.ne', pow_ne_zero k hp0.ne', sub_ne_zero.mpr hp1.ne']; ring

/-- Fifth moment: explicit rational formula for $E(Y^5)$ when
`S = List.replicate k true ++ [false]` and `0 < p < 1`. -/
theorem integral_pow_five_wordWaitTime_replicate_true_append_false (k : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ 5
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      120 / ((1 - p) ^ 5 * p ^ (5 * k)) -
        240 * (2 * (k : ℝ) + 1) / ((1 - p) ^ 4 * p ^ (4 * k)) +
        30 * (18 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 5) / ((1 - p) ^ 3 * p ^ (3 * k)) -
        10 * (16 * (k : ℝ) ^ 3 + 24 * (k : ℝ) ^ 2 + 14 * (k : ℝ) + 3) /
          ((1 - p) ^ 2 * p ^ (2 * k)) +
        (((k : ℝ) + 1) ^ 5 - (k : ℝ) ^ 5) / ((1 - p) * p ^ k) := by
  have h5 := integral_pow_wordWaitTime_replicate_true_append_false_eulerian hp0 hp1 (k := k)
    (n := 5) (by omega)
  rw [show (Finset.Ico 1 5 : Finset ℕ) = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), show 5 - 1 = 4 by rfl,
    show 5 - 2 = 3 by rfl, show 5 - 3 = 2 by rfl, show 5 - 4 = 1 by rfl, Nat.choose_one_right,
    show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide,
    show Nat.choose 5 4 = 5 by decide] at h5
  simp only [pow_one] at h5
  rw [integral_wordWaitTime_replicate_true_append_false_eq k hp0 hp1,
    integral_sq_wordWaitTime_replicate_true_append_false k hp0 hp1,
    integral_cube_wordWaitTime_replicate_true_append_false k hp0 hp1,
    integral_pow_four_wordWaitTime_replicate_true_append_false k hp0 hp1,
    ht_inner_four k hp0 hp1 (by omega), ht_inner_three k hp0 hp1 (by omega),
    ht_inner_two k hp0 hp1 (by omega), ht_inner_one k hp0 hp1 (by omega),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h5
  norm_num [show eulerianNum 5 0 = 0 by decide, show eulerianNum 5 1 = 1 by decide,
    show eulerianNum 5 2 = 26 by decide, show eulerianNum 5 3 = 66 by decide,
    show eulerianNum 5 4 = 26 by decide, show eulerianNum 5 5 = 1 by decide] at h5
  rw [h5, pow_succ p k, show 2 * k = k + k by omega, show 3 * k = k + k + k by omega,
    show 4 * k = k + k + k + k by omega, show 5 * k = k + k + k + k + k by omega,
    pow_add, pow_add, pow_add, pow_add]
  field_simp [hp0.ne', pow_ne_zero k hp0.ne', sub_ne_zero.mpr hp1.ne']; ring

end ClosedFormsOneToFive

section FairCoinAndOrderFibPartialSum

/-- Fair-coin (`p = 1/2`) recursive formula for `S = List.replicate k true ++ [false]` and
`1 ≤ n` in terms of `Nat.orderedBell n`. -/
theorem integral_fairCoin_pow_wordWaitTime_replicate_true_append_false (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))) =
      2 ^ (k + 1) * (Nat.orderedBell n : ℝ) +
        ∑ j ∈ Finset.Ico 1 n,
          (n.choose j : ℝ) *
            (∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ j
              ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num)))) *
            ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ (n - j) * 2 ^ (k - i) := by
  rw [integral_pow_wordWaitTime_replicate_true_append_false_rec
    (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (k := k) hn]
  have htail :
      (∑' i : ℕ,
          (1 - (1 / 2 : ℝ)) * ((i + 1 : ℕ) : ℝ) ^ n /
            (1 / 2 : ℝ) ^ ((k : ℤ) - ((i + 1 : ℕ) : ℤ) + 1)) =
        2 ^ (k + 1) * (Nat.orderedBell n : ℝ) := by
    rw [(hasSum_one_sub_mul_pow_div_zpow (by norm_num) (by norm_num) k hn).tsum_eq,
      orderedBell_eq_sum_eulerianNum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (2 : ℝ) ^ i * (2 : ℝ) ^ (n - i) = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hin]
    rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, one_div, inv_pow, inv_pow, inv_pow,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp; rw [← hpow]; ring
  rw [htail, add_comm]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : 1 ≤ i ∧ i ≤ k := Finset.mem_Icc.mp hi
  rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, one_div, inv_pow,
    show k - i + 1 = (k - i) + 1 by omega, pow_succ]
  field_simp

/-- Fair-coin OEIS A162509 table (`p = 1/2`, `S = HT`, `n = 0..7`):
`(1, 4, 20, 124, 932, 8284, 85220, 997084)`. -/
theorem fairCoin_wordWaitTime_one_append_false_table :
    let E : ℕ → ℝ := fun n ↦
      ∫ ω, (wordWaitTime [true, false] ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num)))
    E 0 = 1 ∧ E 1 = 4 ∧ E 2 = 20 ∧ E 3 = 124 ∧ E 4 = 932 ∧ E 5 = 8284 ∧
      E 6 = 85220 ∧ E 7 = 997084 := by
  intro E
  have step (n : ℕ) (hn : 1 ≤ n) :
      E n = 4 * (Nat.orderedBell n : ℝ) + ∑ j ∈ Finset.Ico 1 n, (n.choose j : ℝ) * E j := by
    have hs := integral_fairCoin_pow_wordWaitTime_replicate_true_append_false 1 hn
    norm_num [List.replicate_succ] at hs; simpa [E, one_div] using hs
  have h0 : E 0 = 1 :=
    integral_pow_zero_wordWaitTime_replicate_true_append_false 1 (by norm_num) (by norm_num)
  have h1 : E 1 = 4 := by rw [step 1 (by omega)]; norm_num [Nat.orderedBell_one]
  have h2 : E 2 = 20 := by
    rw [step 2 (by omega), show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide]
    norm_num [Nat.orderedBell_two, h1]
  have h3 : E 3 = 124 := by
    rw [step 3 (by omega), show (Finset.Ico 1 3 : Finset ℕ) = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    norm_num [Nat.orderedBell_three, h1, h2, show Nat.choose 3 2 = 3 by decide]
  have h4 : E 4 = 932 := by
    rw [step 4 (by omega), show (Finset.Ico 1 4 : Finset ℕ) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [Nat.orderedBell_four, h1, h2, h3, show Nat.choose 4 2 = 6 by decide,
      show Nat.choose 4 3 = 4 by decide]
  have h5 : E 5 = 8284 := by
    rw [step 5 (by omega), show (Finset.Ico 1 5 : Finset ℕ) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [orderedBell_five_to_seven.1, h1, h2, h3, h4, show Nat.choose 5 2 = 10 by decide,
      show Nat.choose 5 3 = 10 by decide, show Nat.choose 5 4 = 5 by decide]
  have h6 : E 6 = 85220 := by
    rw [step 6 (by omega), show (Finset.Ico 1 6 : Finset ℕ) = {1, 2, 3, 4, 5} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    norm_num [orderedBell_five_to_seven.2.1, h1, h2, h3, h4, h5, show Nat.choose 6 2 = 15 by decide,
      show Nat.choose 6 3 = 20 by decide, show Nat.choose 6 4 = 15 by decide,
      show Nat.choose 6 5 = 6 by decide]
  have h7 : E 7 = 997084 := by
    rw [step 7 (by omega), show (Finset.Ico 1 7 : Finset ℕ) = {1, 2, 3, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [orderedBell_five_to_seven.2.2, h1, h2, h3, h4, h5, h6,
      show Nat.choose 7 2 = 21 by decide, show Nat.choose 7 3 = 35 by decide,
      show Nat.choose 7 4 = 35 by decide, show Nat.choose 7 5 = 21 by decide,
      show Nat.choose 7 6 = 7 by decide]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- Partial sums of order-$k$ Fibonacci numbers $\overline{F}_i^k$:
$\overline{F}_i^k = 0$ for $i < k - 1$, $\overline{F}_{k-1}^k = 1$, and
$\overline{F}_i^k = \sum_{j=1}^k \overline{F}_{i-j}^k + 1$ for $i \ge k$. -/
def orderFibPartialSum (k : ℕ) : ℤ → ℕ
  | Int.ofNat n =>
    if n + 1 < k then 0
    else if n + 1 = k then 1
    else (∑ j ∈ Finset.Icc 1 k,
      if 1 ≤ j ∧ j ≤ n then orderFibPartialSum k (Int.ofNat (n - j)) else 0) + 1
  | Int.negSucc 0 => if k = 0 then 1 else 0
  | Int.negSucc (_ + 1) => 0
termination_by i => match i with | Int.ofNat n => n | Int.negSucc _ => 0
decreasing_by omega

/-- Definitional characterization of `CoinMoment.orderFibPartialSum`. -/
theorem orderFibPartialSum_def (k : ℕ) (i : ℤ) :
    orderFibPartialSum k i =
      if i < (k : ℤ) - 1 then 0
      else if i = (k : ℤ) - 1 then 1
      else (∑ j ∈ Finset.Icc 1 k, orderFibPartialSum k (i - j)) + 1 := by
  cases i with
  | ofNat n =>
    rw [orderFibPartialSum, Int.ofNat_eq_natCast]
    have h1 : ((n : ℤ) < (k : ℤ) - 1) ↔ n + 1 < k := by omega
    have h2 : ((n : ℤ) = (k : ℤ) - 1) ↔ n + 1 = k := by omega
    simp only [h1, h2]
    split_ifs with hlt heq
    · rfl
    · rfl
    · congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjI : 1 ≤ j ∧ j ≤ k := Finset.mem_Icc.mp hj
      rw [ite_eq_left ⟨hjI.1, hjI.2.trans (by omega)⟩,
        show (n : ℤ) - (j : ℤ) = Int.ofNat (n - j) by rw [Int.ofNat_eq_natCast]; omega]
  | negSucc m =>
    cases m with
    | zero =>
      rw [orderFibPartialSum]
      by_cases hk : k = 0
      · subst hk; simp [show (Int.negSucc 0 : ℤ) = (0 : ℤ) - 1 by decide]
      · rw [ite_eq_left (by omega : Int.negSucc 0 < (k : ℤ) - 1)]; simp [hk]
    | succ m => rw [orderFibPartialSum, ite_eq_left (by omega : Int.negSucc (m + 1) < (k : ℤ) - 1)]

/-- Vanishing below the base index: $\overline{F}_i^k = 0$ for $i < k - 1$. -/
@[simp] theorem orderFibPartialSum_of_lt {k : ℕ} {i : ℤ} (h : i < (k : ℤ) - 1) :
    orderFibPartialSum k i = 0 := by rw [orderFibPartialSum_def, ite_eq_left h]

/-- Base value $\overline{F}_{k-1}^k = 1$. -/
@[simp] theorem orderFibPartialSum_sub_one (k : ℕ) :
    orderFibPartialSum k ((k : ℤ) - 1) = 1 := by
  rw [orderFibPartialSum_def, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

/-- Linear recurrence $\overline{F}_i^k = \sum_{j=1}^k \overline{F}_{i-j}^k + 1$ for $i \ge k$. -/
@[simp] theorem orderFibPartialSum_of_le {k : ℕ} {i : ℤ} (h : (k : ℤ) ≤ i) :
    orderFibPartialSum k i = (∑ j ∈ Finset.Icc 1 k, orderFibPartialSum k (i - j)) + 1 := by
  rw [orderFibPartialSum_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Two-term sum identity $\overline{F}_i^k + \overline{F}_{i-k-1}^k = 2 \overline{F}_{i-1}^k$
for $k \le i$. -/
theorem orderFibPartialSum_add_eq_two_mul {k : ℕ} {i : ℤ} (h : (k : ℤ) ≤ i) :
    orderFibPartialSum k i + orderFibPartialSum k (i - k - 1) =
      2 * orderFibPartialSum k (i - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [orderFibPartialSum_of_le h, Finset.Icc_eq_empty (by decide), Finset.sum_empty, zero_add]
    simp only [Nat.cast_zero, sub_zero]
    rcases eq_or_lt_of_le h with rfl | hi_pos
    · have h1 : orderFibPartialSum 0 (-1) = 1 := by simpa using orderFibPartialSum_sub_one 0
      simp only [Nat.cast_zero]; rw [show (0 : ℤ) - 1 = -1 by rfl, h1]
    · rw [orderFibPartialSum_of_le (by omega : ((0 : ℕ) : ℤ) ≤ i - 1),
        Finset.Icc_eq_empty (by decide), Finset.sum_empty, zero_add]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Nat.succ_eq_add_one] at h ⊢
    rcases eq_or_lt_of_le h with rfl | hi_gt
    · rw [orderFibPartialSum_of_le le_rfl, ← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ k' + 1),
        Finset.sum_eq_zero fun j hj ↦ orderFibPartialSum_of_lt (by
          have := Finset.mem_Ioc.mp hj; omega), add_zero,
        show ((k' + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = ((k' + 1 : ℕ) : ℤ) - 1 by omega,
        orderFibPartialSum_sub_one, orderFibPartialSum_of_lt (by omega)]
    · have hL : ∑ j ∈ Finset.Icc 1 (k' + 1), orderFibPartialSum (k' + 1) (i - j) =
          orderFibPartialSum (k' + 1) (i - 1) +
            ∑ j ∈ Finset.Icc 1 k', orderFibPartialSum (k' + 1) (i - 1 - j) := by
        rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ k' + 1),
          show i - ((1 : ℕ) : ℤ) = i - 1 by omega]
        congr 1; rw [show Finset.Ioc 1 (k' + 1) = Finset.Icc 2 (k' + 1) from rfl]
        refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hr; omega),
            Nat.add_sub_cancel r 1⟩)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj; congr 1; omega)
      have hR : ∑ j ∈ Finset.Icc 1 (k' + 1), orderFibPartialSum (k' + 1) (i - 1 - j) =
          (∑ j ∈ Finset.Icc 1 k', orderFibPartialSum (k' + 1) (i - 1 - j)) +
            orderFibPartialSum (k' + 1) (i - ((k' + 1 : ℕ) : ℤ) - 1) := by
        rw [Finset.sum_Icc_succ_top (by omega)]; congr 2; push_cast; omega
      have hi1_eq := orderFibPartialSum_of_le (by omega : ((k' + 1 : ℕ) : ℤ) ≤ i - 1)
      rw [hR] at hi1_eq; rw [orderFibPartialSum_of_le h, hL]; omega

/-- Non-underflow guard for the two-term recurrence:
$\overline{F}_{i-k-1}^k \le 2 \overline{F}_{i-1}^k$ when $k \le i$. -/
theorem orderFibPartialSum_le_two_mul {k : ℕ} {i : ℤ} (h : (k : ℤ) ≤ i) :
    orderFibPartialSum k (i - k - 1) ≤ 2 * orderFibPartialSum k (i - 1) := by
  have hadd := orderFibPartialSum_add_eq_two_mul h; omega

/-- Two-term recurrence $\overline{F}_i^k = 2 \overline{F}_{i-1}^k - \overline{F}_{i-k-1}^k$
for $k \le i$. -/
theorem orderFibPartialSum_eq_two_mul_sub {k : ℕ} {i : ℤ} (h : (k : ℤ) ≤ i) :
    orderFibPartialSum k i =
      2 * orderFibPartialSum k (i - 1) - orderFibPartialSum k (i - k - 1) := by
  have hadd := orderFibPartialSum_add_eq_two_mul h; omega

/-- For $k \ge 1$ and $i \in \mathbb{N}$, $\overline{F}_i^k$ equals the partial sum
$\sum_{m=0}^i F_m^k$ of order-$k$ Fibonacci numbers. -/
theorem orderFibPartialSum_eq_sum_orderFib {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    orderFibPartialSum k i = ∑ m ∈ Finset.range (i + 1), orderFib k m := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hlt : i + 1 < k
    · rw [orderFibPartialSum_of_lt (by omega)]
      symm; exact Finset.sum_eq_zero fun m hm ↦ orderFib_of_lt (by
        have := Finset.mem_range.mp hm; omega)
    · by_cases heq : i + 1 = k
      · rw [show (i : ℤ) = (k : ℤ) - 1 by omega, orderFibPartialSum_sub_one,
          Finset.sum_range_succ,
          Finset.sum_eq_zero fun m hm ↦ orderFib_of_lt (by have := Finset.mem_range.mp hm; omega),
          zero_add, show (i : ℤ) = (k : ℤ) - 1 by omega, orderFib_sub_one]
      · have hik : k ≤ i := by omega
        rw [orderFibPartialSum_of_le (by omega : (k : ℤ) ≤ (i : ℤ))]
        have hsplit : ∑ m ∈ Finset.range (i + 1), orderFib k (m : ℤ) =
            (∑ m ∈ Finset.range k, orderFib k (m : ℤ)) +
              ∑ m ∈ Finset.Ico k (i + 1), orderFib k (m : ℤ) :=
          (Finset.sum_range_add_sum_Ico _ (by omega : k ≤ i + 1)).symm
        have hk_sum : ∑ m ∈ Finset.range k, orderFib k (m : ℤ) = 1 := by
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
          rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hm ↦ orderFib_of_lt (by
            have := Finset.mem_range.mp hm; omega), zero_add,
            show (k' : ℤ) = ((k' + 1 : ℕ) : ℤ) - 1 by omega, orderFib_sub_one]
        have hswap : ∑ m ∈ Finset.Ico k (i + 1), orderFib k (m : ℤ) =
            ∑ j ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Ico k (i + 1), orderFib k ((m : ℤ) - j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m hm ↦
            orderFib_of_le (by have := (Finset.mem_Ico.mp hm).1; omega)
        rw [hsplit, hk_sum, hswap, add_comm]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjI : 1 ≤ j ∧ j ≤ k := Finset.mem_Icc.mp hj
        rw [show (i : ℤ) - (j : ℤ) = ((i - j : ℕ) : ℤ) by omega, ih (i - j) (by omega)]
        have hshift : ∑ m ∈ Finset.Ico k (i + 1), orderFib k ((m : ℤ) - j) =
            ∑ r ∈ Finset.Ico (k - j) (i - j + 1), orderFib k (r : ℤ) :=
          Finset.sum_bij (fun m _ ↦ m - j)
            (fun m hm ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hm; omega))
            (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
            (fun r hr ↦ ⟨r + j, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hr; omega),
              Nat.add_sub_cancel r j⟩)
            (fun m hm ↦ by rw [Finset.mem_Ico] at hm; congr 1; omega)
        rw [hshift, ← Finset.sum_range_add_sum_Ico (fun r ↦ orderFib k (r : ℤ))
          (by omega : k - j ≤ i - j + 1),
          Finset.sum_eq_zero fun r hr ↦ orderFib_of_lt (by
            have := Finset.mem_range.mp hr; omega), zero_add]

/-- Sharpness at $k = 0$: $\overline{F}_0^0 = 1 \ne 0 = \sum_{m=0}^0 F_m^0$. -/
theorem orderFibPartialSum_zero_zero_ne_sum :
    orderFibPartialSum 0 0 ≠ ∑ m ∈ Finset.range 1, orderFib 0 m := by
  rw [orderFibPartialSum_of_le (le_refl 0), Finset.sum_range_one, Nat.cast_zero,
    orderFib_of_le (le_refl 0)]
  simp

/-- Special case $k = 1$: $\overline{F}_i^1 = i + 1$ for all $i \in \mathbb{N}$. -/
@[simp] theorem orderFibPartialSum_one_of_nonneg (i : ℕ) : orderFibPartialSum 1 i = i + 1 := by
  induction i with
  | zero => simpa using orderFibPartialSum_sub_one 1
  | succ i ih =>
    rw [orderFibPartialSum_of_le (by omega : (1 : ℤ) ≤ ((i + 1 : ℕ) : ℤ)), Finset.Icc_self,
      Finset.sum_singleton, show ((i + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (i : ℤ) by omega, ih]

/-- Special case $k = 2$: $\overline{F}_i^2 = F_{i+2} - 1$ for all $i \in \mathbb{N}$
(OEIS A000071). -/
theorem orderFibPartialSum_two_eq_fib_sub_one (i : ℕ) :
    orderFibPartialSum 2 i = Nat.fib (i + 2) - 1 := by
  induction i using Nat.twoStepInduction with
  | zero => simp [Nat.fib_two]
  | one =>
    have h1 : orderFibPartialSum 2 1 = 1 := by simpa using orderFibPartialSum_sub_one 2
    rw [Nat.cast_one, h1]; decide
  | more i ih0 ih1 =>
    rw [orderFibPartialSum_of_le (by omega : (2 : ℤ) ≤ ((i + 2 : ℕ) : ℤ)),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      show ((i + 2 : ℕ) : ℤ) - (2 : ℕ) = (i : ℤ) by omega,
      show ((i + 2 : ℕ) : ℤ) - (1 : ℕ) = ((i + 1 : ℕ) : ℤ) by omega, ih0, ih1]
    have hfib0 : 1 ≤ Nat.fib (i + 2) := Nat.fib_pos.mpr (by omega)
    have hfib1 : 1 ≤ Nat.fib (i + 3) := Nat.fib_pos.mpr (by omega)
    have hfib2 := Nat.fib_add_two (n := i + 2)
    rw [show i + 2 + 1 = i + 3 by omega] at hfib2
    rw [show i + 1 + 2 = i + 3 by omega, hfib2]; omega

/-- Spot checks for $k = 3$ (OEIS A008937): $\overline{F}_i^3$ for $i = 0, \dots, 9$. -/
theorem orderFibPartialSum_three_table :
    orderFibPartialSum 3 0 = 0 ∧ orderFibPartialSum 3 1 = 0 ∧ orderFibPartialSum 3 2 = 1 ∧
    orderFibPartialSum 3 3 = 2 ∧ orderFibPartialSum 3 4 = 4 ∧ orderFibPartialSum 3 5 = 8 ∧
    orderFibPartialSum 3 6 = 15 ∧ orderFibPartialSum 3 7 = 28 ∧ orderFibPartialSum 3 8 = 52 ∧
    orderFibPartialSum 3 9 = 96 := by
  have step (i : ℤ) (hi : 3 ≤ i) :
      orderFibPartialSum 3 i = orderFibPartialSum 3 (i - 1) + orderFibPartialSum 3 (i - 2) +
        orderFibPartialSum 3 (i - 3) + 1 := by
    rw [orderFibPartialSum_of_le hi, show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num; ring
  have h0 : orderFibPartialSum 3 0 = 0 := orderFibPartialSum_of_lt (by omega)
  have h1 : orderFibPartialSum 3 1 = 0 := orderFibPartialSum_of_lt (by omega)
  have h2 : orderFibPartialSum 3 2 = 1 := by simpa using orderFibPartialSum_sub_one 3
  have h3 : orderFibPartialSum 3 3 = 2 := by rw [step 3 (by omega)]; norm_num only; rw [h0, h1, h2]
  have h4 : orderFibPartialSum 3 4 = 4 := by rw [step 4 (by omega)]; norm_num only; rw [h1, h2, h3]
  have h5 : orderFibPartialSum 3 5 = 8 := by rw [step 5 (by omega)]; norm_num only; rw [h2, h3, h4]
  have h6 : orderFibPartialSum 3 6 = 15 := by rw [step 6 (by omega)]; norm_num only; rw [h3, h4, h5]
  have h7 : orderFibPartialSum 3 7 = 28 := by rw [step 7 (by omega)]; norm_num only; rw [h4, h5, h6]
  have h8 : orderFibPartialSum 3 8 = 52 := by rw [step 8 (by omega)]; norm_num only; rw [h5, h6, h7]
  have h9 : orderFibPartialSum 3 9 = 96 := by rw [step 9 (by omega)]; norm_num only; rw [h6, h7, h8]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Spot checks for $k = 4$ (OEIS A107066): $\overline{F}_i^4$ for $i = 0, \dots, 10$. -/
theorem orderFibPartialSum_four_table :
    orderFibPartialSum 4 0 = 0 ∧ orderFibPartialSum 4 1 = 0 ∧ orderFibPartialSum 4 2 = 0 ∧
    orderFibPartialSum 4 3 = 1 ∧ orderFibPartialSum 4 4 = 2 ∧ orderFibPartialSum 4 5 = 4 ∧
    orderFibPartialSum 4 6 = 8 ∧ orderFibPartialSum 4 7 = 16 ∧ orderFibPartialSum 4 8 = 31 ∧
    orderFibPartialSum 4 9 = 60 ∧ orderFibPartialSum 4 10 = 116 := by
  have step (i : ℤ) (hi : 4 ≤ i) :
      orderFibPartialSum 4 i = orderFibPartialSum 4 (i - 1) + orderFibPartialSum 4 (i - 2) +
        orderFibPartialSum 4 (i - 3) + orderFibPartialSum 4 (i - 4) + 1 := by
    rw [orderFibPartialSum_of_le hi, show (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num; ring
  have h0 : orderFibPartialSum 4 0 = 0 := orderFibPartialSum_of_lt (by omega)
  have h1 : orderFibPartialSum 4 1 = 0 := orderFibPartialSum_of_lt (by omega)
  have h2 : orderFibPartialSum 4 2 = 0 := orderFibPartialSum_of_lt (by omega)
  have h3 : orderFibPartialSum 4 3 = 1 := by simpa using orderFibPartialSum_sub_one 4
  have h4 : orderFibPartialSum 4 4 = 2 := by
    rw [step 4 (by omega)]; norm_num only; rw [h0, h1, h2, h3]
  have h5 : orderFibPartialSum 4 5 = 4 := by
    rw [step 5 (by omega)]; norm_num only; rw [h1, h2, h3, h4]
  have h6 : orderFibPartialSum 4 6 = 8 := by
    rw [step 6 (by omega)]; norm_num only; rw [h2, h3, h4, h5]
  have h7 : orderFibPartialSum 4 7 = 16 := by
    rw [step 7 (by omega)]; norm_num only; rw [h3, h4, h5, h6]
  have h8 : orderFibPartialSum 4 8 = 31 := by
    rw [step 8 (by omega)]; norm_num only; rw [h4, h5, h6, h7]
  have h9 : orderFibPartialSum 4 9 = 60 := by
    rw [step 9 (by omega)]; norm_num only; rw [h5, h6, h7, h8]
  have h10 : orderFibPartialSum 4 10 = 116 := by
    rw [step 10 (by omega)]; norm_num only; rw [h6, h7, h8, h9]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Appending $k$ heads (`true`) to a word `u` avoiding `H^k T` preserves avoidance of `H^k T`. -/
theorem wordAvoids_replicate_true_append_false_replicate {k : ℕ} {u : List Bool}
    (hav : WordAvoids (List.replicate k true ++ [false]) u) :
    WordAvoids (List.replicate k true ++ [false]) (u ++ List.replicate k true) := by
  intro ⟨l, r, hlr⟩
  have hlen := congrArg List.length hlr
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hlen
  by_cases hlu : l.length + k + 1 ≤ u.length
  · have htake := congrArg (List.take u.length) hlr
    rw [List.take_append_of_le_length le_rfl, List.take_length, List.take_append,
      List.take_of_length_le (by
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        omega)] at htake
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at htake
    exact hav ⟨l, r.take (u.length - (l.length + k + 1)), htake⟩
  · have hu_le : u.length ≤ l.length + k := by omega
    have hget := congrArg (fun x : List Bool ↦ x[l.length + k]?) hlr
    have hL :
        (l ++ (List.replicate k true ++ [false]) ++ r)[l.length + k]? = some false := by
      rw [List.append_assoc l, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left (by simp),
        List.getElem?_append_right (by simp), List.length_replicate, tsub_self]
      rfl
    have hR : (u ++ List.replicate k true)[l.length + k]? = some true := by
      rw [List.getElem?_append_right hu_le]
      have hlt : l.length + k - u.length < k := by omega
      rw [List.getElem?_eq_getElem (by simpa using hlt)]; simp
    rw [hL, hR] at hget; cases hget

/-- Explicit $1^k 0$-removal bijection between length-`d + k + 1` binary strings first ending in
$\mathrm{H}^k\mathrm{T}$ and length-`d` binary strings avoiding $\mathrm{H}^k\mathrm{T}$. -/
def firstEndsReplicateAppendFalseEquivAvoiding (k d : ℕ) :
    {w // w ∈ firstEndsOfLength Bool (List.replicate k true ++ [false]) (d + k + 1)} ≃
      {u // u ∈ avoidingOfLength Bool (List.replicate k true ++ [false]) d} where
  toFun w :=
    let hw := mem_firstEndsOfLength_iff.mp w.2
    have hdl := ((wordFirstEnds_iff_dropLast_avoids (by simp)).mp hw.2).2
    ⟨w.1.take d, mem_avoidingOfLength_iff.mpr ⟨by simp [hw.1]; omega, by
      rw [List.dropLast_eq_take] at hdl
      exact hdl.of_prefix (List.take_prefix_take_left (l := w.1) (by rw [hw.1]; omega))⟩⟩
  invFun u :=
    let hu := mem_avoidingOfLength_iff.mp u.2
    let S := List.replicate k true ++ [false]
    have hlen : (u.1 ++ S).length = d + k + 1 := by
      simp only [S, List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        hu.1]; omega
    have hdl : (u.1 ++ S).dropLast = u.1 ++ List.replicate k true := by
      rw [List.dropLast_append_of_ne_nil (by simp [S]), List.dropLast_append_of_ne_nil (by simp),
        List.dropLast_singleton, List.append_nil]
    ⟨u.1 ++ S, mem_firstEndsOfLength_iff.mpr ⟨hlen,
      (wordFirstEnds_iff_dropLast_avoids (by simp)).mpr
        ⟨⟨u.1, rfl⟩, hdl ▸ wordAvoids_replicate_true_append_false_replicate hu.2⟩⟩⟩
  left_inv w := by
    apply Subtype.ext; have hw := mem_firstEndsOfLength_iff.mp w.2
    have hd_len : w.1.length - (List.replicate k true ++ [false]).length = d := by simp [hw.1]
    have hdrop : w.1.drop (w.1.length - (List.replicate k true ++ [false]).length) =
        List.replicate k true ++ [false] := (List.suffix_iff_eq_drop.mp hw.2.1).symm
    rw [hd_len] at hdrop; dsimp; conv_rhs => rw [← List.take_append_drop d w.1, hdrop]
  right_inv u := by
    apply Subtype.ext; have hu := mem_avoidingOfLength_iff.mp u.2; dsimp
    rw [List.take_append_of_le_length (le_of_eq hu.1.symm), List.take_of_length_le hu.1.le]

/-- Forward evaluation of `CoinMoment.firstEndsReplicateAppendFalseEquivAvoiding`:
removes the trailing $1^k 0$ by taking the first `d` letters. -/
@[simp] theorem firstEndsReplicateAppendFalseEquivAvoiding_apply (k d : ℕ)
    (w : {w // w ∈ firstEndsOfLength Bool (List.replicate k true ++ [false]) (d + k + 1)}) :
    (firstEndsReplicateAppendFalseEquivAvoiding k d w).1 = w.1.take d := rfl

/-- Inverse evaluation of `CoinMoment.firstEndsReplicateAppendFalseEquivAvoiding`:
appends the trailing $1^k 0$ to a length-`d` avoiding word. -/
@[simp] theorem firstEndsReplicateAppendFalseEquivAvoiding_symm_apply (k d : ℕ)
    (u : {u // u ∈ avoidingOfLength Bool (List.replicate k true ++ [false]) d}) :
    ((firstEndsReplicateAppendFalseEquivAvoiding k d).symm u).1 =
      u.1 ++ (List.replicate k true ++ [false]) := rfl

/-- Exact count of length-`d` binary strings avoiding $\mathrm{H}^k\mathrm{T}$:
`|avoidingOfLength Bool (H^k T) d| = \overline{F}_{d + k - 1}^k`. -/
theorem card_avoidingOfLength_replicate_true_append_false (k d : ℕ) :
    (avoidingOfLength Bool (List.replicate k true ++ [false]) d).card =
      orderFibPartialSum k ((d : ℤ) + k - 1) := by
  let S := List.replicate k true ++ [false]
  have hS_ne : S ≠ [] := by simp [S]
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero =>
      rw [avoidingOfLength_zero hS_ne, Finset.card_singleton, Nat.cast_zero, zero_add,
        orderFibPartialSum_sub_one]
    | succ d =>
      have hrel := card_firstEnds_add_card_avoiding (α := Bool) hS_ne d
      rw [Fintype.card_bool] at hrel
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hzero (m : ℕ) : orderFibPartialSum 0 ((m : ℤ) + (0 : ℕ) - 1) = 1 := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simpa using orderFibPartialSum_sub_one 0
          · rw [orderFibPartialSum_of_le (by omega : ((0 : ℕ) : ℤ) ≤ (m : ℤ) + (0 : ℕ) - 1),
              Finset.Icc_eq_empty (by decide), Finset.sum_empty, zero_add]
        have heq : (firstEndsOfLength Bool S (d + 1)).card = (avoidingOfLength Bool S d).card := by
          simpa [S] using Fintype.card_congr (firstEndsReplicateAppendFalseEquivAvoiding 0 d)
        have ihd := ih d (Nat.lt_succ_self d)
        dsimp only [S] at hrel heq; rw [hzero d] at ihd; rw [heq, ihd] at hrel
        rw [hzero (d + 1)]; omega
      · have hzd : (firstEndsOfLength Bool S (d + 1)).card =
            orderFibPartialSum k ((d : ℤ) - 1) := by
          by_cases hdk : d < k
          · rw [firstEndsOfLength_of_lt (by simp [S]; omega), Finset.card_empty,
              orderFibPartialSum_of_lt (by omega)]
          · by_cases heq : d = k
            · conv_lhs => rw [show d + 1 = S.length by simp [S, heq]]
              rw [firstEndsOfLength_self hS_ne, Finset.card_singleton,
                show (d : ℤ) - 1 = (k : ℤ) - 1 by omega, orderFibPartialSum_sub_one]
            · let r := d - k
              have hdr : d + 1 = r + k + 1 := by omega
              rw [hdr, ← Fintype.card_coe (firstEndsOfLength Bool S (r + k + 1)),
                Fintype.card_congr (firstEndsReplicateAppendFalseEquivAvoiding k r),
                Fintype.card_coe, ih r (by omega), show (r : ℤ) + k - 1 = (d : ℤ) - 1 by omega]
        have hstep := orderFibPartialSum_add_eq_two_mul (k := k) (i := (d : ℤ) + k) (by omega)
        have hsub1 : (d : ℤ) + (k : ℤ) - (k : ℤ) - 1 = (d : ℤ) - 1 := by omega
        have hsub2 : ((d + 1 : ℕ) : ℤ) + (k : ℤ) - 1 = (d : ℤ) + (k : ℤ) := by omega
        rw [hsub1, add_comm] at hstep; rw [ih d (Nat.lt_succ_self d), hzd] at hrel
        rw [hsub2]; exact Nat.add_left_cancel (hrel.trans hstep.symm)

/-- Exact count of length-`d` binary strings first ending in $\mathrm{H}^k\mathrm{T}$:
`|firstEndsOfLength Bool (H^k T) d| = \overline{F}_{d - 2}^k`. -/
theorem card_firstEndsOfLength_replicate_true_append_false (k d : ℕ) :
    (firstEndsOfLength Bool (List.replicate k true ++ [false]) d).card =
      orderFibPartialSum k ((d : ℤ) - 2) := by
  let S := List.replicate k true ++ [false]
  by_cases hd : d < k + 1
  · rw [firstEndsOfLength_of_lt (by simp; omega), Finset.card_empty,
      orderFibPartialSum_of_lt (by omega)]
  · let r := d - k - 1
    have hdr : d = r + k + 1 := by omega
    rw [hdr, ← Fintype.card_coe (firstEndsOfLength Bool S (r + k + 1)),
      Fintype.card_congr (firstEndsReplicateAppendFalseEquivAvoiding k r), Fintype.card_coe,
      card_avoidingOfLength_replicate_true_append_false]
    congr 1; omega

/-- Shifted count of binary strings of length `i + 2` first ending in $\mathrm{H}^k\mathrm{T}$:
`Z_{i+2}(H^k T) = \overline{F}_i^k` for all `i ∈ ℕ`. -/
theorem card_firstEndsOfLength_replicate_true_append_false_add_two (k i : ℕ) :
    (firstEndsOfLength Bool (List.replicate k true ++ [false]) (i + 2)).card =
      orderFibPartialSum k i := by
  simpa using card_firstEndsOfLength_replicate_true_append_false k (i + 2)

/-- Fair-coin series in terms of `CoinMoment.orderFibPartialSum`:
$E(Y^n) = \sum_{i=1}^\infty i^n \overline{F}_{i-2}^k / 2^i$ for $S = \mathrm{H}^k\mathrm{T}$. -/
theorem hasSum_fairCoin_wordWaitTime_replicate_true_append_false (k n : ℕ) :
    HasSum
      (fun i : ℕ ↦
        ((i + 1 : ℕ) : ℝ) ^ n * (orderFibPartialSum k ((i : ℤ) - 1) : ℝ) / 2 ^ (i + 1))
      (∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num)))) := by
  have hsum := hasSum_fairCoin_wordWaitTime_moment (List.replicate k true ++ [false]) n
  have h0 :
      (0 : ℝ) ^ n * ((firstEndsOfLength Bool (List.replicate k true ++ [false]) 0).card : ℝ) /
          2 ^ 0 = 0 := by
    rw [firstEndsOfLength_zero (by simp), Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.sum_range_one, Nat.cast_zero, h0, sub_zero] at hshift
  refine hshift.congr_fun fun i ↦ ?_
  rw [card_firstEndsOfLength_replicate_true_append_false]; congr 2; push_cast; ring_nf

/-- `tsum` form of `CoinMoment.hasSum_fairCoin_wordWaitTime_replicate_true_append_false`. -/
theorem tsum_fairCoin_wordWaitTime_replicate_true_append_false (k n : ℕ) :
    ∫ ω, (wordWaitTime (List.replicate k true ++ [false]) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))) =
      ∑' i : ℕ,
        ((i + 1 : ℕ) : ℝ) ^ n * (orderFibPartialSum k ((i : ℤ) - 1) : ℝ) / 2 ^ (i + 1) :=
  (hasSum_fairCoin_wordWaitTime_replicate_true_append_false k n).tsum_eq.symm

end FairCoinAndOrderFibPartialSum

section BatesSwapEquivalence

/-- Single swap step on binary words of length `d`: replacing one occurrence of `a` with its
bitwise complement `a.map Bool.not`. -/
def swapStep (a : List Bool) (d : ℕ) (w₁ w₂ : {w : List Bool // w.length = d}) : Prop :=
  ∃ u v : List Bool, w₁.1 = u ++ a ++ v ∧ w₂.1 = u ++ a.map Bool.not ++ v

/-- Characterization of `CoinMoment.swapStep`. -/
@[simp, grind =] theorem swapStep_iff (a : List Bool) (d : ℕ)
    (w₁ w₂ : {w : List Bool // w.length = d}) :
    swapStep a d w₁ w₂ ↔ ∃ u v : List Bool, w₁.1 = u ++ a ++ v ∧ w₂.1 = u ++ a.map Bool.not ++ v :=
  Iff.rfl

/-- The equivalence relation $\sim_a$ on binary words of length `d` generated by
`CoinMoment.swapStep` (swapping $0$ and $1$ in any occurrence of `a`). -/
def swapSetoid (a : List Bool) (d : ℕ) : Setoid {w : List Bool // w.length = d} :=
  Relation.EqvGen.setoid (swapStep a d)

/-- Characterization of the relation of `CoinMoment.swapSetoid`. -/
theorem swapSetoid_r_iff (a : List Bool) (d : ℕ)
    (w₁ w₂ : {w : List Bool // w.length = d}) :
    (swapSetoid a d).r w₁ w₂ ↔ Relation.EqvGen (swapStep a d) w₁ w₂ :=
  Iff.rfl

private def binVal : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) * 2 ^ l.length + binVal l

private lemma binVal_append (u v : List Bool) :
    binVal (u ++ v) = binVal u * 2 ^ v.length + binVal v := by
  induction u with
  | nil => simp [binVal]
  | cons b u ih => simp only [List.cons_append, binVal, List.length_append, ih, pow_add]; ring

private lemma binVal_replicate_false_append_true (k : ℕ) :
    binVal (List.replicate k false ++ [true]) = 1 := by
  induction k with
  | zero => simp [binVal]
  | succ k ih => simpa [List.replicate_succ, binVal] using ih

private lemma binVal_lt_replicate_true_append_false {k : ℕ} (hk : 1 ≤ k) :
    binVal ((List.replicate k true ++ [false]).map Bool.not) <
      binVal (List.replicate k true ++ [false]) := by
  have hL : (List.replicate k true ++ [false]).map Bool.not = List.replicate k false ++ [true] := by
    simp [List.map_append, List.map_replicate]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [hL, binVal_replicate_false_append_true, List.replicate_succ, List.cons_append, binVal]
  simp only [↓reduceIte, one_mul, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, zero_add]
  have h2 : 2 ≤ 2 ^ (k' + 1) := Nat.le_self_pow (by omega) 2
  omega

private def swapMeasure (k : ℕ) (w : List Bool) : ℕ :=
  if k = 0 then w.count false else binVal w

private lemma swapMeasure_lt_of_swapStep (k d : ℕ) {w₁ w₂ : {w : List Bool // w.length = d}}
    (h : swapStep (List.replicate k true ++ [false]) d w₁ w₂) :
    swapMeasure k w₂.1 < swapMeasure k w₁.1 := by
  rcases h with ⟨u, v, hw₁, hw₂⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [swapMeasure, ↓reduceIte, List.replicate_zero, List.nil_append, List.map_cons,
      Bool.not_false, List.map_nil] at hw₁ hw₂ ⊢
    rw [hw₁, hw₂]; simp [List.count_append]
  · simp only [swapMeasure, Nat.ne_of_gt hk, ↓reduceIte]
    rw [hw₁, hw₂, binVal_append, binVal_append, binVal_append, binVal_append]
    simp only [List.length_map]
    have hlt := binVal_lt_replicate_true_append_false hk
    have hpow : 0 < 2 ^ v.length := pow_pos (by omega) _
    nlinarith

private lemma swapStep_diamond_le (k d : ℕ) {w w₁ w₂ : {w : List Bool // w.length = d}}
    {u₁ v₁ u₂ v₂ : List Bool} (hle : u₁.length ≤ u₂.length)
    (hw1 : w.1 = u₁ ++ (List.replicate k true ++ [false]) ++ v₁)
    (h1' : w₁.1 = u₁ ++ (List.replicate k true ++ [false]).map Bool.not ++ v₁)
    (hw2 : w.1 = u₂ ++ (List.replicate k true ++ [false]) ++ v₂)
    (h2' : w₂.1 = u₂ ++ (List.replicate k true ++ [false]).map Bool.not ++ v₂) :
    ∃ z, Relation.ReflGen (swapStep (List.replicate k true ++ [false]) d) w₁ z ∧
      Relation.ReflGen (swapStep (List.replicate k true ++ [false]) d) w₂ z := by
  let a := List.replicate k true ++ [false]
  change w.1 = u₁ ++ a ++ v₁ at hw1; change w₁.1 = u₁ ++ a.map Bool.not ++ v₁ at h1'
  change w.1 = u₂ ++ a ++ v₂ at hw2; change w₂.1 = u₂ ++ a.map Bool.not ++ v₂ at h2'
  rcases eq_or_lt_of_le hle with hlen_eq | hlen_lt
  · have hu : u₁ = u₂ := by
      have h1_take := congrArg (List.take u₁.length) hw1
      have h2_take := congrArg (List.take u₂.length) hw2
      rw [List.append_assoc, List.take_left] at h1_take h2_take
      rw [← h1_take, hlen_eq, h2_take]
    subst hu; have hv : v₁ = v₂ := List.append_cancel_left (hw1.symm.trans hw2)
    subst hv; have hw_eq : w₁ = w₂ := Subtype.ext (h1'.trans h2'.symm)
    subst hw_eq; exact ⟨w₁, .refl, .refl⟩
  · have hdisj : u₁.length + a.length ≤ u₂.length := by
      by_contra hlt
      have hlt' : u₂.length < u₁.length + (k + 1) := by simpa [a] using not_le.mp hlt
      have hidx := congrArg (fun l : List Bool ↦ l[u₁.length + k]?) (hw1.symm.trans hw2)
      have hL : (u₁ ++ a ++ v₁)[u₁.length + k]? = some false := by
        rw [List.append_assoc u₁, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]; simp [a]
      have hR : (u₂ ++ a ++ v₂)[u₁.length + k]? = some true := by
        rw [List.append_assoc u₂, List.getElem?_append_right (by omega : u₂.length ≤ u₁.length + k)]
        have hlt_rep : u₁.length + k - u₂.length < k := by omega
        rw [List.getElem?_append_left (by simp [a]; omega),
          List.getElem?_append_left (by simpa using hlt_rep),
          List.getElem?_eq_getElem (by simpa using hlt_rep)]; simp
      rw [hL, hR] at hidx; cases hidx
    let mid := u₂.drop (u₁.length + a.length)
    have hu2_eq : u₂ = u₁ ++ a ++ mid := by
      have h1 : (u₁ ++ a ++ v₁).take (u₁.length + a.length) = u₁ ++ a := by
        rw [← List.length_append]; exact List.take_left
      have h2 : (u₂ ++ a ++ v₂).take (u₁.length + a.length) = u₂.take (u₁.length + a.length) := by
        rw [List.append_assoc u₂]; exact List.take_append_of_le_length hdisj
      have h3 := congrArg (List.take (u₁.length + a.length)) (hw1.symm.trans hw2)
      rw [h1, h2] at h3
      exact ((congrArg (· ++ mid) h3).trans (List.take_append_drop (u₁.length + a.length) u₂)).symm
    have hv1_eq : v₁ = mid ++ a ++ v₂ := by
      have h12 := hw1.symm.trans hw2
      rw [hu2_eq, List.append_assoc (u₁ ++ a) mid, List.append_assoc (u₁ ++ a)] at h12
      simpa [List.append_assoc] using List.append_cancel_left h12
    have hlen_z : (u₁ ++ a.map Bool.not ++ mid ++ a.map Bool.not ++ v₂).length = d := by
      have hlen1 : w₁.1.length = d := w₁.2; rw [h1', hv1_eq] at hlen1
      simpa [List.length_append, List.length_map] using hlen1
    let z : {w : List Bool // w.length = d} :=
      ⟨u₁ ++ a.map Bool.not ++ mid ++ a.map Bool.not ++ v₂, hlen_z⟩
    refine ⟨z, .single ⟨u₁ ++ a.map Bool.not ++ mid, v₂, ?_, rfl⟩,
      .single ⟨u₁, mid ++ a.map Bool.not ++ v₂, ?_, ?_⟩⟩
    · rw [h1', hv1_eq]; simp only [a, List.append_assoc]
    · rw [h2', hu2_eq]; simp only [a, List.append_assoc]
    · simp only [z, a, List.append_assoc]

private lemma swapStep_diamond_replicate_true_append_false (k d : ℕ) :
    ∀ w w₁ w₂ : {w : List Bool // w.length = d},
      swapStep (List.replicate k true ++ [false]) d w w₁ →
      swapStep (List.replicate k true ++ [false]) d w w₂ →
      ∃ z, Relation.ReflGen (swapStep (List.replicate k true ++ [false]) d) w₁ z ∧
        Relation.ReflTransGen (swapStep (List.replicate k true ++ [false]) d) w₂ z := by
  intro w w₁ w₂ ⟨u₁, v₁, hw1, h1'⟩ ⟨u₂, v₂, hw2, h2'⟩
  rcases le_total u₁.length u₂.length with hle | hle
  · obtain ⟨z, hz1, hz2⟩ := swapStep_diamond_le k d hle hw1 h1' hw2 h2'
    exact ⟨z, hz1, hz2.to_reflTransGen⟩
  · obtain ⟨z, hz2, hz1⟩ := swapStep_diamond_le k d hle hw2 h2' hw1 h1'
    exact ⟨z, hz1, hz2.to_reflTransGen⟩

private lemma exists_avoiding_reflTransGen (k d : ℕ) (w : {w : List Bool // w.length = d}) :
    ∃ u : {u // u ∈ avoidingOfLength Bool (List.replicate k true ++ [false]) d},
      Relation.ReflTransGen (swapStep (List.replicate k true ++ [false]) d)
        w ⟨u.1, (mem_avoidingOfLength_iff.mp u.2).1⟩ := by
  let a := List.replicate k true ++ [false]
  suffices h : ∀ m : ℕ, ∀ w : {w : List Bool // w.length = d}, swapMeasure k w.1 = m →
      ∃ u : {u // u ∈ avoidingOfLength Bool a d},
        Relation.ReflTransGen (swapStep a d) w ⟨u.1, (mem_avoidingOfLength_iff.mp u.2).1⟩ from
    h (swapMeasure k w.1) w rfl
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w hm; by_cases hav : WordAvoids a w.1
    · exact ⟨⟨w.1, mem_avoidingOfLength_iff.mpr ⟨w.2, hav⟩⟩, .refl⟩
    · rw [wordAvoids_iff, not_not] at hav; obtain ⟨u, v, huv⟩ := hav
      have hlen' : (u ++ a.map Bool.not ++ v).length = d := by
        have hlen := w.2; rw [← huv] at hlen; simpa [List.length_append, List.length_map] using hlen
      let w' : {w : List Bool // w.length = d} := ⟨u ++ a.map Bool.not ++ v, hlen'⟩
      have hstep : swapStep a d w w' := ⟨u, v, huv.symm, rfl⟩
      obtain ⟨z, hz⟩ := ih (swapMeasure k w'.1) (hm ▸ swapMeasure_lt_of_swapStep k d hstep) w' rfl
      exact ⟨z, .head hstep hz⟩

private lemma reflTransGen_eq_of_avoids (a : List Bool) (d : ℕ)
    {w z : {w : List Bool // w.length = d}}
    (hrz : Relation.ReflTransGen (swapStep a d) w z) (hav : WordAvoids a w.1) : w = z := by
  rcases Relation.ReflTransGen.cases_head hrz with rfl | ⟨_, ⟨p, q, hpq, _⟩, _⟩
  · rfl
  · exact absurd ⟨p, q, hpq.symm⟩ hav

private lemma eqvGen_le_join {α : Type*} {r : α → α → Prop}
    (heqv : Equivalence (Relation.Join (Relation.ReflTransGen r)))
    {x y : α} (hxy : Relation.EqvGen r x y) : Relation.Join (Relation.ReflTransGen r) x y := by
  induction hxy with
  | rel _ _ h => exact ⟨_, .single h, .refl⟩
  | refl _ => exact ⟨_, .refl, .refl⟩
  | symm _ _ _ ih => exact heqv.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact heqv.trans ih1 ih2

private lemma eq_of_avoids_of_swapSetoid (k d : ℕ)
    {u₁ u₂ : {u // u ∈ avoidingOfLength Bool (List.replicate k true ++ [false]) d}}
    (hr : (swapSetoid (List.replicate k true ++ [false]) d).r
      ⟨u₁.1, (mem_avoidingOfLength_iff.mp u₁.2).1⟩
      ⟨u₂.1, (mem_avoidingOfLength_iff.mp u₂.2).1⟩) :
    u₁ = u₂ := by
  let a := List.replicate k true ++ [false]
  have heqv : Equivalence (Relation.Join (Relation.ReflTransGen (swapStep a d))) :=
    Relation.equivalence_join_reflTransGen (swapStep_diamond_replicate_true_append_false k d)
  obtain ⟨z, hz1, hz2⟩ := eqvGen_le_join heqv ((swapSetoid_r_iff a d _ _).mp hr)
  have h1 := reflTransGen_eq_of_avoids a d hz1 (mem_avoidingOfLength_iff.mp u₁.2).2
  have h2 := reflTransGen_eq_of_avoids a d hz2 (mem_avoidingOfLength_iff.mp u₂.2).2
  exact Subtype.ext (congrArg (fun x : {w : List Bool // w.length = d} ↦ x.1) (h1.trans h2.symm))

/-- Every binary word `w` of length `d` is $\sim_a$-equivalent for $a = 1^k 0$ to a unique
$a$-avoiding binary word of length `d`. -/
theorem existsUnique_avoiding_of_swapSetoid (k d : ℕ) (w : {w : List Bool // w.length = d}) :
    ∃! u : {u // u ∈ avoidingOfLength Bool (List.replicate k true ++ [false]) d},
      (swapSetoid (List.replicate k true ++ [false]) d).r w
        ⟨u.1, (mem_avoidingOfLength_iff.mp u.2).1⟩ := by
  obtain ⟨u, hu⟩ := exists_avoiding_reflTransGen k d w
  have heqv : (swapSetoid (List.replicate k true ++ [false]) d).r w
      ⟨u.1, (mem_avoidingOfLength_iff.mp u.2).1⟩ :=
    (swapSetoid_r_iff _ d _ _).mpr (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hu)
  exact ⟨u, heqv, fun v hv ↦ eq_of_avoids_of_swapSetoid k d
    ((swapSetoid _ d).trans ((swapSetoid _ d).symm hv) heqv)⟩

/-- For $a = \mathrm{H}^k \mathrm{T}$, every equivalence class of `CoinMoment.swapSetoid a d`
contains a unique $a$-avoiding binary string of length `d`. -/
noncomputable def avoidingReplicateAppendFalseEquivQuotient (k d : ℕ) :
    {u // u ∈ avoidingOfLength Bool (List.replicate k true ++ [false]) d} ≃
      Quotient (swapSetoid (List.replicate k true ++ [false]) d) where
  toFun u := Quotient.mk _ ⟨u.1, (mem_avoidingOfLength_iff.mp u.2).1⟩
  invFun := Quotient.lift
    (fun w ↦ Classical.choose (existsUnique_avoiding_of_swapSetoid k d w).exists)
    (fun w₁ w₂ hr ↦ (existsUnique_avoiding_of_swapSetoid k d w₁).unique
      (Classical.choose_spec (existsUnique_avoiding_of_swapSetoid k d w₁).exists)
      ((swapSetoid _ d).trans hr
        (Classical.choose_spec (existsUnique_avoiding_of_swapSetoid k d w₂).exists)))
  left_inv u := (existsUnique_avoiding_of_swapSetoid k d
    ⟨u.1, (mem_avoidingOfLength_iff.mp u.2).1⟩).unique
    (Classical.choose_spec (existsUnique_avoiding_of_swapSetoid k d
      ⟨u.1, (mem_avoidingOfLength_iff.mp u.2).1⟩).exists)
    ((swapSetoid _ d).refl ⟨u.1, (mem_avoidingOfLength_iff.mp u.2).1⟩)
  right_inv q := Quotient.inductionOn q fun w ↦ Quotient.sound ((swapSetoid _ d).symm
    (Classical.choose_spec (existsUnique_avoiding_of_swapSetoid k d w).exists))

/-- Exact `Nat.card` of $\sim_a$-equivalence classes on length-`d` binary strings for
$a = 1^k 0$: equals $\overline{F}_{d + k - 1}^k$. -/
theorem natCard_quotient_swapSetoid (k d : ℕ) :
    Nat.card (Quotient (swapSetoid (List.replicate k true ++ [false]) d)) =
      orderFibPartialSum k ((d : ℤ) + k - 1) := by
  rw [← Nat.card_congr (avoidingReplicateAppendFalseEquivQuotient k d), Nat.card_eq_fintype_card,
    Fintype.card_coe, card_avoidingOfLength_replicate_true_append_false]

/-- `Fintype.card` form of `CoinMoment.natCard_quotient_swapSetoid`. -/
theorem card_quotient_swapSetoid (k d : ℕ)
    [Fintype (Quotient (swapSetoid (List.replicate k true ++ [false]) d))] :
    Fintype.card (Quotient (swapSetoid (List.replicate k true ++ [false]) d)) =
      orderFibPartialSum k ((d : ℤ) + k - 1) := by
  rw [Fintype.card_eq_nat_card, natCard_quotient_swapSetoid]

/-- Counterexample for general keywords $a$: for `a = [true, false, true]` and `d = 5`, the
distinct words `[false, true, false, false, true]` and `[true, false, false, true, false]` both
avoid `a` yet lie in the same equivalence class of `CoinMoment.swapSetoid a 5`. -/
theorem counterexample_swapSetoid_avoiding :
    let a : List Bool := [true, false, true]
    let w₁ : {w : List Bool // w.length = 5} := ⟨[false, true, false, false, true], rfl⟩
    let w₂ : {w : List Bool // w.length = 5} := ⟨[true, false, false, true, false], rfl⟩
    w₁ ≠ w₂ ∧
      w₁.1 ∈ avoidingOfLength Bool a 5 ∧
      w₂.1 ∈ avoidingOfLength Bool a 5 ∧
      Quotient.mk (swapSetoid a 5) w₁ = Quotient.mk (swapSetoid a 5) w₂ := by
  intro a w₁ w₂
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [mem_avoidingOfLength_iff, wordAvoids_iff]; refine ⟨rfl, by decide⟩
  · rw [mem_avoidingOfLength_iff, wordAvoids_iff]; refine ⟨rfl, by decide⟩
  · let mid : {w : List Bool // w.length = 5} := ⟨[true, false, true, false, true], rfl⟩
    have h1 : swapStep a 5 mid w₁ := ⟨[], [false, true], rfl, rfl⟩
    have h2 : swapStep a 5 mid w₂ := ⟨[true, false], [], rfl, rfl⟩
    exact Quotient.sound (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h1)) (Relation.EqvGen.rel _ _ h2))

/-- For `a = [true, false, true]` and `d = 5`, the canonical map from `a`-avoiding words of
length `5` into `Quotient (CoinMoment.swapSetoid a 5)` is not injective. -/
theorem not_injective_quotient_mk_avoiding_counterexample :
    ¬ Function.Injective (fun u : {u // u ∈ avoidingOfLength Bool [true, false, true] 5} ↦
      Quotient.mk (swapSetoid [true, false, true] 5)
        ⟨u.1, (mem_avoidingOfLength_iff.mp u.2).1⟩) := by
  obtain ⟨hne, hw1, hw2, heq⟩ := counterexample_swapSetoid_avoiding
  intro hinj; apply hne
  have h := hinj (a₁ := ⟨[false, true, false, false, true], hw1⟩)
    (a₂ := ⟨[true, false, false, true, false], hw2⟩) heq
  exact Subtype.ext (congrArg (fun x ↦ x.1) h)

end BatesSwapEquivalence

end CoinMoment
