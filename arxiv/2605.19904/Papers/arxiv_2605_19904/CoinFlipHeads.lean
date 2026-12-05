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

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2605_19904.EulerianSums
public import Papers.arxiv_2605_19904.StoppingGame

/-!
# Coin-Flip Game Ended by a Run of Heads

This module formalizes Section 3 (introductory moment identities) and Section 3.1 (the game ended
by a run of $k$ heads $S = \mathrm{H}^k$) of *Moments for generalizations of a coin flip game* by
Jia Huang (`arXiv:2605.19904`, `CoinMoment.tex`, lines 279–415):

* **Introductory coin-flip moment series**: for any finite word $S$ of positive probability under
  `CoinMoment.coinMeasure p`, the $n$-th moment of `CoinMoment.wordWaitTime S` equals the
  convergent infinite series $\sum_{R \in Z(S)} |R|^n P(R)$ over `WordFirstEnds S R` and the
  length-grouped series over `firstEndsOfLength Bool S d`, specializing at $p = 1/2$ to
  $\sum_{d \ge 0} d^n Z_d(S) / 2^d$.
* **Recursive moment formulas for $S = \mathrm{H}^k$**: $E(Y^0) = 1$ and, for $n \ge 1$ and
  $0 < p < 1$, both the direct geometric-renewal recurrence and the extended Eulerian recurrence
  via `CoinMoment.eulerianNum` and `CoinMoment.extEulerian`.
* **Closed forms for moments $1$ through $4$**: explicit rational expressions in $p$, $p^k$, and
  $k$ for $E(Y), E(Y^2), E(Y^3), E(Y^4)$, along with their $p = 1/2$ polynomial evaluations.
* **Order-$k$ Fibonacci series and OEIS evaluations**: definition of `CoinMoment.orderFib`,
  identification of `orderFib 2` with `Nat.fib`, enumeration of `firstEndsOfLength Bool (H^k) i`
  as `orderFib k (i - 1)`, the fair-coin series $E(Y^n) = \sum_{i=1}^\infty i^n F_{i-1}^k / 2^i$,
  integrality when $p = 1/m$ ($m \ge 1$), and exact OEIS moment tables for $(p, k) \in
  \{(1/2, 1), (1/2, 2), (1/3, 1), (1/3, 2), (1/4, 1), (1/5, 1)\}$.

## Main declarations

* `CoinMoment.hasSum_firstEnds_wordProb`, `CoinMoment.hasSum_coin_firstEnds_wordProb`,
  `CoinMoment.tsum_coin_firstEnds_wordProb`,
  `CoinMoment.moment_coin_wordWaitTime_eq_tsum_firstEnds`,
  `CoinMoment.hasSum_coin_wordWaitTime_moment`, `CoinMoment.tsum_coin_wordWaitTime_moment`,
  `CoinMoment.hasSum_fairCoin_wordWaitTime_moment`, `CoinMoment.tsum_fairCoin_wordWaitTime_moment`,
  `CoinMoment.moment_fairCoin_wordWaitTime_eq_tsum`.
* `CoinMoment.integral_pow_zero_wordWaitTime_replicate_true`,
  `CoinMoment.integral_pow_wordWaitTime_replicate_true_rec`,
  `CoinMoment.integral_pow_wordWaitTime_replicate_true_eulerian`.
* `CoinMoment.integral_wordWaitTime_replicate_true_eq_sum_inv_pow`,
  `CoinMoment.integral_wordWaitTime_replicate_true_eq`,
  `CoinMoment.integral_sq_wordWaitTime_replicate_true`,
  `CoinMoment.integral_cube_wordWaitTime_replicate_true`,
  `CoinMoment.integral_pow_four_wordWaitTime_replicate_true`.
* `CoinMoment.integral_fairCoin_wordWaitTime_replicate_true` through
  `CoinMoment.integral_fairCoin_pow_four_wordWaitTime_replicate_true`.
* `CoinMoment.orderFib`, `CoinMoment.orderFib_def`, `CoinMoment.orderFib_of_lt`,
  `CoinMoment.orderFib_sub_one`, `CoinMoment.orderFib_of_le`, `CoinMoment.orderFib_one_of_nonneg`,
  `CoinMoment.orderFib_two_eq_fib`, `CoinMoment.card_firstEndsOfLength_replicate_true`,
  `CoinMoment.hasSum_fairCoin_wordWaitTime_replicate_true`,
  `CoinMoment.tsum_fairCoin_wordWaitTime_replicate_true`.
* `CoinMoment.fairCoin_wordWaitTime_one_table`, `CoinMoment.fairCoin_wordWaitTime_two_table`,
  `CoinMoment.exists_natCast_integral_pow_wordWaitTime_replicate_true`,
  `CoinMoment.one_third_wordWaitTime_one_table`, `CoinMoment.one_third_wordWaitTime_two_table`,
  `CoinMoment.one_fourth_wordWaitTime_one_table`, `CoinMoment.one_fifth_wordWaitTime_one_table`.

## Source correspondence

* `CoinMoment.tex` (Section `\label{sec:coin}`, lines 279–415):
  * Lines 284–292 and `\label{eq:E}`: `CoinMoment.hasSum_coin_firstEnds_wordProb`,
    `CoinMoment.hasSum_coin_wordWaitTime_moment`, `CoinMoment.hasSum_fairCoin_wordWaitTime_moment`.
  * `\label{thm:Hk}` (lines 301–308): `CoinMoment.integral_pow_zero_wordWaitTime_replicate_true`,
    `CoinMoment.integral_pow_wordWaitTime_replicate_true_rec`,
    `CoinMoment.integral_pow_wordWaitTime_replicate_true_eulerian`.
  * `\label{cor:Hk}` (lines 328–351):
    `CoinMoment.integral_wordWaitTime_replicate_true_eq_sum_inv_pow`,
    `CoinMoment.integral_wordWaitTime_replicate_true_eq`,
    `CoinMoment.integral_sq_wordWaitTime_replicate_true`,
    `CoinMoment.integral_cube_wordWaitTime_replicate_true`,
    `CoinMoment.integral_pow_four_wordWaitTime_replicate_true`.
  * Remark (i) and `\label{eq:H1}` (lines 377–399): fair-coin closed forms,
    `CoinMoment.orderFib`, `CoinMoment.orderFib_two_eq_fib`,
    `CoinMoment.card_firstEndsOfLength_replicate_true`,
    `CoinMoment.hasSum_fairCoin_wordWaitTime_replicate_true`, and fair-coin OEIS tables.
  * Remark (ii) (lines 401–414):
    `CoinMoment.exists_natCast_integral_pow_wordWaitTime_replicate_true` and biased OEIS tables.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace CoinMoment

section IntroMomentSeries

private lemma integral_pow_wordWaitTime_eq_moment {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) (S : List α) (n : ℕ) :
    ∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure μ₀) =
      ProbabilityTheory.moment (fun ω ↦ (wordWaitTime S ω : ℝ)) n (iidMeasure μ₀) := rfl

private def firstEndsEquivSigma {α : Type*} [Fintype α] (S : List α) :
    {R : List α // WordFirstEnds S R} ≃ Σ d : ℕ, {R : List α // R ∈ firstEndsOfLength α S d} where
  toFun R := ⟨R.1.length, ⟨R.1, mem_firstEndsOfLength_iff.mpr ⟨rfl, R.2⟩⟩⟩
  invFun p := ⟨p.2.1, (mem_firstEndsOfLength_iff.mp p.2.2).2⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨d, ⟨w, hw⟩⟩
    have hlen : w.length = d := (mem_firstEndsOfLength_iff.mp hw).1
    subst hlen; rfl

/-- General series representation of the $n$-th stopping-time moment over all finite words $R$
with `WordFirstEnds S R`. -/
theorem hasSum_firstEnds_wordProb {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) (n : ℕ) :
    HasSum (fun R : {R : List α // WordFirstEnds S R} ↦ (R.1.length : ℝ) ^ n * wordProb μ₀ R.1)
      (∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure μ₀)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let e := firstEndsEquivSigma S
  let f : (Σ d : ℕ, {R : List α // R ∈ firstEndsOfLength α S d}) → ℝ :=
    fun p ↦ (p.2.1.length : ℝ) ^ n * wordProb μ₀ p.2.1
  let g : ℕ → ℝ := fun d ↦ (d : ℝ) ^ n * ∑ w ∈ firstEndsOfLength α S d, wordProb μ₀ w
  have hf_fiber (d : ℕ) :
      HasSum (fun w : {R // R ∈ firstEndsOfLength α S d} ↦ f ⟨d, w⟩) (g d) := by
    have hsum : ∑ w : {R // R ∈ firstEndsOfLength α S d}, f ⟨d, w⟩ = g d := by
      rw [Finset.sum_coe_sort (firstEndsOfLength α S d)
        (fun w ↦ (w.length : ℝ) ^ n * wordProb μ₀ w)]
      dsimp only [g]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w hw ↦ by rw [(mem_firstEndsOfLength_iff.mp hw).1]
    rw [← hsum]; exact hasSum_fintype _
  have hg : HasSum g (∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure μ₀)) := by
    rw [integral_pow_wordWaitTime_eq_moment]; exact hasSum_moment_wordWaitTime μ₀ hS n
  have hf_summable : Summable f := by
    have hf_nonneg : ∀ p, 0 ≤ f p := fun p ↦
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (wordProb_nonneg μ₀ p.2.1)
    rw [summable_sigma_of_nonneg hf_nonneg]
    exact ⟨fun d ↦ (hf_fiber d).summable, by simpa only [(hf_fiber _).tsum_eq] using hg.summable⟩
  have hf_hasSum : HasSum f (∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure μ₀)) :=
    HasSum.sigma_of_hasSum hg hf_fiber hf_summable
  exact (e.hasSum_iff).mpr (by simpa [f, e, firstEndsEquivSigma] using hf_hasSum)

/-- Series representation of the $n$-th moment of `wordWaitTime S` over `{R // WordFirstEnds S R}`
under the biased coin measure `coinMeasure p`. -/
theorem hasSum_coin_firstEnds_wordProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : List Bool} (hS : 0 < wordProb (coinMeasure p hp0 hp1) S) (n : ℕ) :
    HasSum
      (fun R : {R : List Bool // WordFirstEnds S R} ↦
        (R.1.length : ℝ) ^ n * wordProb (coinMeasure p hp0 hp1) R.1)
      (∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure (coinMeasure p hp0 hp1))) :=
  hasSum_firstEnds_wordProb (coinMeasure p hp0 hp1) hS n

/-- `tsum` form of `CoinMoment.hasSum_coin_firstEnds_wordProb`. -/
theorem tsum_coin_firstEnds_wordProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : List Bool} (hS : 0 < wordProb (coinMeasure p hp0 hp1) S) (n : ℕ) :
    ∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure (coinMeasure p hp0 hp1)) =
      ∑' R : {R : List Bool // WordFirstEnds S R},
        (R.1.length : ℝ) ^ n * wordProb (coinMeasure p hp0 hp1) R.1 :=
  (hasSum_coin_firstEnds_wordProb hp0 hp1 hS n).tsum_eq.symm

/-- `ProbabilityTheory.moment` form of `CoinMoment.tsum_coin_firstEnds_wordProb`. -/
theorem moment_coin_wordWaitTime_eq_tsum_firstEnds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : List Bool} (hS : 0 < wordProb (coinMeasure p hp0 hp1) S) (n : ℕ) :
    ProbabilityTheory.moment (fun ω ↦ (wordWaitTime S ω : ℝ)) n
        (iidMeasure (coinMeasure p hp0 hp1)) =
      ∑' R : {R : List Bool // WordFirstEnds S R},
        (R.1.length : ℝ) ^ n * wordProb (coinMeasure p hp0 hp1) R.1 := by
  rw [← integral_pow_wordWaitTime_eq_moment]; exact tsum_coin_firstEnds_wordProb hp0 hp1 hS n

/-- Length-grouped `HasSum` moment formula under `coinMeasure p`. -/
theorem hasSum_coin_wordWaitTime_moment {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : List Bool} (hS : 0 < wordProb (coinMeasure p hp0 hp1) S) (n : ℕ) :
    HasSum
      (fun d : ℕ ↦
        (d : ℝ) ^ n * ∑ w ∈ firstEndsOfLength Bool S d, wordProb (coinMeasure p hp0 hp1) w)
      (∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure (coinMeasure p hp0 hp1))) := by
  rw [integral_pow_wordWaitTime_eq_moment]; exact hasSum_moment_wordWaitTime _ hS n

/-- Length-grouped `tsum` moment formula under `coinMeasure p`. -/
theorem tsum_coin_wordWaitTime_moment {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : List Bool} (hS : 0 < wordProb (coinMeasure p hp0 hp1) S) (n : ℕ) :
    ∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure (coinMeasure p hp0 hp1)) =
      ∑' d : ℕ,
        (d : ℝ) ^ n * ∑ w ∈ firstEndsOfLength Bool S d, wordProb (coinMeasure p hp0 hp1) w :=
  (hasSum_coin_wordWaitTime_moment hp0 hp1 hS n).tsum_eq.symm

/-- Every word `w : List Bool` has probability `1 / 2 ^ w.length` under a fair coin. -/
theorem wordProb_fairCoin (w : List Bool) :
    wordProb (coinMeasure (1 / 2) (by norm_num) (by norm_num)) w = 1 / 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [wordProb_cons, ih, List.length_cons, pow_succ']
    cases b <;> simp [coinMeasure_real_true, coinMeasure_real_false] <;> ring

/-- Fair-coin (`p = 1/2`) infinite-series moment formula:
$E(Y^n) = \sum_{d \ge 0} d^n Z_d(S) / 2^d$. -/
theorem hasSum_fairCoin_wordWaitTime_moment (S : List Bool) (n : ℕ) :
    HasSum (fun d : ℕ ↦ (d : ℝ) ^ n * ((firstEndsOfLength Bool S d).card : ℝ) / 2 ^ d)
      (∫ ω, (wordWaitTime S ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num)))) := by
  have hS : 0 < wordProb (coinMeasure (1 / 2) (by norm_num) (by norm_num)) S := by
    rw [wordProb_fairCoin]; positivity
  refine (hasSum_coin_wordWaitTime_moment (by norm_num) (by norm_num) hS n).congr_fun fun d ↦ ?_
  have hcongr :
      ∑ w ∈ firstEndsOfLength Bool S d,
          wordProb (coinMeasure (1 / 2) (by norm_num) (by norm_num)) w =
        ∑ _ ∈ firstEndsOfLength Bool S d, (1 / 2 ^ d : ℝ) :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [wordProb_fairCoin, (mem_firstEndsOfLength_iff.mp hw).1]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]; ring

/-- `tsum` form of `CoinMoment.hasSum_fairCoin_wordWaitTime_moment`. -/
theorem tsum_fairCoin_wordWaitTime_moment (S : List Bool) (n : ℕ) :
    ∫ ω, (wordWaitTime S ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))) =
      ∑' d : ℕ, (d : ℝ) ^ n * ((firstEndsOfLength Bool S d).card : ℝ) / 2 ^ d :=
  (hasSum_fairCoin_wordWaitTime_moment S n).tsum_eq.symm

/-- `ProbabilityTheory.moment` form of `CoinMoment.tsum_fairCoin_wordWaitTime_moment`. -/
theorem moment_fairCoin_wordWaitTime_eq_tsum (S : List Bool) (n : ℕ) :
    ProbabilityTheory.moment (fun ω ↦ (wordWaitTime S ω : ℝ)) n
        (iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))) =
      ∑' d : ℕ, (d : ℝ) ^ n * ((firstEndsOfLength Bool S d).card : ℝ) / 2 ^ d := by
  rw [← integral_pow_wordWaitTime_eq_moment]; exact tsum_fairCoin_wordWaitTime_moment S n

end IntroMomentSeries

section RunOfHeadsRecurrence

private lemma wordProb_replicate_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    wordProb (coinMeasure p hp0 hp1) (List.replicate k true) = p ^ k := by
  rw [wordProb_replicate, coinMeasure_real_true]

private lemma wordProb_replicate_true_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    0 < wordProb (coinMeasure p hp0.le hp1) (List.replicate k true) := by
  rw [wordProb_replicate_true]; exact pow_pos hp0 k

private lemma wordProb_replicate_true_append_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    wordProb (coinMeasure p hp0 hp1) (List.replicate r true ++ [false]) = p ^ r * (1 - p) := by
  rw [wordProb_append, wordProb_replicate_true, wordProb_cons, wordProb_nil,
    coinMeasure_real_false, mul_one]

private lemma wordAvoids_replicate_true_append_false {k r : ℕ} (hr : r < k) :
    WordAvoids (List.replicate k true) (List.replicate r true ++ [false]) := by
  intro ⟨l, t, hlt⟩
  have hlen := congrArg List.length hlt
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hlen
  have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hl0; subst ht0
  simp only [List.nil_append, List.append_nil] at hlt
  have hmem : false ∈ List.replicate k true := by rw [hlt]; simp
  simp at hmem

private lemma no_nonempty_prefix_replicate_true_suffix_append_false (k r : ℕ) :
    ∀ R : List Bool, R ≠ [] → R <+: List.replicate k true →
      ¬ R <:+ (List.replicate r true ++ [false]) := by
  intro R hRne hpref hsuff
  have htrue : R.getLast hRne = true :=
    (List.mem_replicate.mp (hpref.subset (List.getLast_mem hRne))).2
  have hfalse : R.getLast hRne = false := by
    rcases hsuff with ⟨l, hl⟩
    have hlast := congrArg (fun x : List Bool ↦ x.getLast?) hl
    rw [List.getLast?_append_of_ne_nil _ hRne, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_eq_some_getLast hRne] at hlast
    simpa only [List.getLast?_singleton, Option.some.injEq] using hlast
  exact Bool.noConfusion (htrue.symm.trans hfalse)

private lemma infPrefix_partition_heads {k : ℕ} (_hk : 1 ≤ k) :
    {ω : ℕ → Bool | List.infPrefix ω k = List.replicate k true}ᶜ =
      ⋃ r ∈ Finset.range k,
        {ω : ℕ → Bool | List.infPrefix ω (r + 1) = List.replicate r true ++ [false]} := by
  classical
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · intro hne
    have hex : ∃ j : ℕ, j < k ∧ ω j = false := by
      by_contra hnot; push Not at hnot; apply hne
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      rw [List.length_infPrefix] at hj; have hjf := hnot j hj
      cases hωj : ω j <;> simp_all
    let r := Nat.find hex; have hr := Nat.find_spec hex
    refine ⟨r, hr.1, List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
    rw [List.length_infPrefix] at hj; rw [List.getElem_infPrefix]
    by_cases hjr : j < r
    · have hjt : ω j ≠ false := fun hf ↦ Nat.find_min hex hjr ⟨lt_trans hjr hr.1, hf⟩
      have hωj : ω j = true := by cases h : ω j <;> simp_all
      rw [hωj, List.getElem_append_left (by simp [hjr])]; simp
    · have hj_eq : j = r := by omega
      subst hj_eq; rw [List.getElem_append_right (by simp)]
      simp only [List.length_replicate, tsub_self, List.getElem_cons_zero]
      exact hr.2
  · rintro ⟨r, hrk, hpref⟩ heq
    have h1 : (List.infPrefix ω k)[r]? = some true := by
      rw [heq, List.getElem?_eq_getElem (by simp [hrk])]; simp
    have h2 : (List.infPrefix ω (r + 1))[r]? = some false := by
      rw [hpref, List.getElem?_append_right (by simp)]; simp
    rw [List.getElem?_infPrefix, ite_eq_left hrk] at h1
    rw [List.getElem?_infPrefix, ite_eq_left (Nat.lt_succ_self r)] at h2
    have h := h1.symm.trans h2; cases h

private lemma infPrefix_disjoint_heads {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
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
    simp only [List.getElem_replicate, Option.some.injEq] at h
    exact h
  exact Bool.noConfusion (htrue.symm.trans hfalse)

private lemma setIntegral_heads_renewal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k n r : ℕ}
    (hr : r < k) :
    ∫ ω in {ω : ℕ → Bool | List.infPrefix ω (r + 1) = List.replicate r true ++ [false]},
        (wordWaitTime (List.replicate k true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      p ^ r * (1 - p) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - j) *
            ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ j
              ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) := by
  let μ₀ := coinMeasure p hp0.le hp1.le; let μ := iidMeasure μ₀
  let S := List.replicate k true; let u := List.replicate r true ++ [false]
  have hS_pos : 0 < wordProb μ₀ S := wordProb_replicate_true_pos hp0 hp1.le k
  have hlen : u.length = r + 1 := by simp [u]
  have hren := setIntegral_pow_wordWaitTime_of_prefix_renewal μ₀ hS_pos
    (wordAvoids_replicate_true_append_false hr)
    (no_nonempty_prefix_replicate_true_suffix_append_false k r) n
  have hexp :
      (fun ω ↦ (((r + 1 : ℕ) : ℝ) + (wordWaitTime S ω : ℝ)) ^ n) =
        fun ω ↦ ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - j) * (wordWaitTime S ω : ℝ) ^ j := by
    ext ω; rw [add_comm (((r + 1 : ℕ) : ℝ)) (wordWaitTime S ω : ℝ), add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_eq :
      ∫ ω, (((r + 1 : ℕ) : ℝ) + (wordWaitTime S ω : ℝ)) ^ n ∂μ =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - j) *
            ∫ ω, (wordWaitTime S ω : ℝ) ^ j ∂μ := by
    rw [hexp, integral_finsetSum _ fun j _ ↦ (integrable_pow_wordWaitTime μ₀ hS_pos j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  calc
    ∫ ω in {ω : ℕ → Bool | List.infPrefix ω (r + 1) = u}, (wordWaitTime S ω : ℝ) ^ n ∂μ
        = wordProb μ₀ u * ∫ ω, (((r + 1 : ℕ) : ℝ) + (wordWaitTime S ω : ℝ)) ^ n ∂μ := by
          simpa [u, μ, hlen] using hren
    _ = _ := by rw [wordProb_replicate_true_append_false, hint_eq]

/-- Base moment $E(Y^0) = 1$ for `S = List.replicate k true`. -/
theorem integral_pow_zero_wordWaitTime_replicate_true (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ 0
      ∂(iidMeasure (coinMeasure p hp0 hp1)) = 1 := by simp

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
  have hp_pow : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp_ne0
  have h1p_pow : (1 - p) ^ m ≠ 0 := pow_ne_zero _ h1p_ne0
  rw [pow_succ (1 - p) m]; field_simp [hp_pow, h1p_pow, h1p_ne0]

/-- Recursive moment formula (`\label{thm:Hk}`, first identity) for `S = List.replicate k true`
when `0 < p < 1` and `1 ≤ n`. -/
theorem integral_pow_wordWaitTime_replicate_true_rec {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      (k : ℝ) ^ n +
        ∑ j ∈ Finset.range n,
          (n.choose j : ℝ) *
            (∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ j
              ∂(iidMeasure (coinMeasure p hp0.le hp1.le))) *
            ∑ i ∈ Finset.Icc 1 k, (1 - p) * (i : ℝ) ^ (n - j) / p ^ (k - i + 1) := by
  have hgeom : ∑ r ∈ Finset.range k, p ^ r * (1 - p) = 1 - p ^ k := by
    clear hn; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  let μ₀ := coinMeasure p hp0.le hp1.le; let μ := iidMeasure μ₀; let S := List.replicate k true
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [wordWaitTime_nil, zero_pow (by omega : n ≠ 0)]
  · have hS_pos : 0 < wordProb μ₀ S := wordProb_replicate_true_pos hp0 hp1.le k
    let B : Set (ℕ → Bool) := {ω | List.infPrefix ω k = S}
    let A : ℕ → Set (ℕ → Bool) :=
      fun r ↦ {ω | List.infPrefix ω (r + 1) = List.replicate r true ++ [false]}
    have hint_n : Integrable (fun ω ↦ (wordWaitTime S ω : ℝ) ^ n) μ :=
      integrable_pow_wordWaitTime μ₀ hS_pos n
    have hsplit :
        ∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂μ =
          (∑ r ∈ Finset.range k, ∫ ω in A r, (wordWaitTime S ω : ℝ) ^ n ∂μ) +
            ∫ ω in B, (wordWaitTime S ω : ℝ) ^ n ∂μ := by
      rw [← integral_add_compl (measurableSet_infPrefix k S) hint_n, infPrefix_partition_heads hk,
        integral_biUnion_finset (Finset.range k) (fun r _ ↦ measurableSet_infPrefix (r + 1) _)
          (fun _ _ _ _ hne ↦ infPrefix_disjoint_heads hne) (fun _ _ ↦ hint_n.integrableOn)]
      ring
    have hB_int : ∫ ω in B, (wordWaitTime S ω : ℝ) ^ n ∂μ = p ^ k * (k : ℝ) ^ n := by
      simpa [B, S, μ₀, μ, wordProb_replicate_true] using
        setIntegral_pow_wordWaitTime_prefix_self μ₀ S n
    have hsum_A :
        ∑ r ∈ Finset.range k, ∫ ω in A r, (wordWaitTime S ω : ℝ) ^ n ∂μ =
          (1 - p ^ k) * ∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂μ +
            ∑ j ∈ Finset.range n, (n.choose j : ℝ) * (∫ ω, (wordWaitTime S ω : ℝ) ^ j ∂μ) *
              ∑ r ∈ Finset.range k, p ^ r * (1 - p) * ((r + 1 : ℕ) : ℝ) ^ (n - j) := by
      calc
        ∑ r ∈ Finset.range k, ∫ ω in A r, (wordWaitTime S ω : ℝ) ^ n ∂μ
            = ∑ r ∈ Finset.range k, ∑ j ∈ Finset.range (n + 1),
                p ^ r * (1 - p) * ((n.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - j) *
                  ∫ ω, (wordWaitTime S ω : ℝ) ^ j ∂μ) :=
              Finset.sum_congr rfl fun r hr ↦ by
                rw [setIntegral_heads_renewal hp0 hp1 (Finset.mem_range.mp hr), Finset.mul_sum]
        _ = ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.range k,
              p ^ r * (1 - p) * ((n.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - j) *
                ∫ ω, (wordWaitTime S ω : ℝ) ^ j ∂μ) := Finset.sum_comm
        _ = (∑ j ∈ Finset.range n, ∑ r ∈ Finset.range k,
              p ^ r * (1 - p) * ((n.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - j) *
                ∫ ω, (wordWaitTime S ω : ℝ) ^ j ∂μ)) +
            ∑ r ∈ Finset.range k, p ^ r * (1 - p) *
              ((n.choose n : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (n - n) *
                ∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂μ) := Finset.sum_range_succ _ n
        _ = _ := by
          rw [add_comm]; congr 1
          · simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
              ← Finset.sum_mul, hgeom]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hmul :
        p ^ k * ∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂μ = p ^ k * (k : ℝ) ^ n +
          ∑ j ∈ Finset.range n, (n.choose j : ℝ) * (∫ ω, (wordWaitTime S ω : ℝ) ^ j ∂μ) *
            ∑ r ∈ Finset.range k, p ^ r * (1 - p) * ((r + 1 : ℕ) : ℝ) ^ (n - j) := by
      have htot := hsplit
      conv_rhs at htot => rw [hsum_A, hB_int]
      linarith
    have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
    have hdiv := congrArg (· / p ^ k) hmul
    rw [mul_div_cancel_left₀ _ hpk_ne, add_div, mul_div_cancel_left₀ _ hpk_ne] at hdiv
    rw [hdiv]; congr 1; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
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

/-- Recursive moment formula (`\label{thm:Hk}`, second identity via Eulerian and extended
Eulerian numbers) for `S = List.replicate k true` when `0 < p < 1` and `1 ≤ n`. -/
theorem integral_pow_wordWaitTime_replicate_true_eulerian {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      (k : ℝ) ^ n +
        ∑ j ∈ Finset.range n,
          (n.choose j : ℝ) *
            (∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ j
              ∂(iidMeasure (coinMeasure p hp0.le hp1.le))) *
            ∑ i ∈ Finset.range (n + 1),
              ((eulerianNum (n - j) i : ℝ) * p ^ i -
                extEulerian (k : ℝ) (n - j) i * p ^ (k + i + 1)) /
                ((1 - p) ^ (n - j) * p ^ (k + 1)) := by
  rw [integral_pow_wordWaitTime_replicate_true_rec hp0 hp1 hn]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  rw [sum_Icc_one_sub_mul_pow_div_eq_eulerian hp0 hp1 k (m := n - j) (N := n)
    (by omega) (by omega)]

end RunOfHeadsRecurrence

section ClosedFormsOneToFour

private lemma heads_sum_eulerian_factor (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 k, (1 - p) * (i : ℝ) ^ m / p ^ (k - i + 1) =
      (∑ i ∈ Finset.range (m + 1),
        ((eulerianNum m i : ℝ) * p ^ i - extEulerian (k : ℝ) m i * p ^ (k + 1) * p ^ i)) /
        ((1 - p) ^ m * p ^ (k + 1)) := by
  rw [sum_Icc_one_sub_mul_pow_div_eq_eulerian hp0 hp1 k hm le_rfl, ← Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show k + i + 1 = (k + 1) + i by omega, pow_add, mul_assoc]

private lemma extEulerian_eval_one (k : ℝ) :
    extEulerian k 1 0 = 1 + k ∧ extEulerian k 1 1 = -k := by
  rw [extEulerian_right_zero, extEulerian_diag]; norm_num

private lemma extEulerian_eval_two (k : ℝ) :
    extEulerian k 2 0 = (1 + k) ^ 2 ∧ extEulerian k 2 1 = 1 - 2 * k - 2 * k ^ 2 ∧
      extEulerian k 2 2 = k ^ 2 := by
  refine ⟨by rw [extEulerian_right_zero], ?_, by rw [extEulerian_diag]; norm_num⟩
  rw [extEulerian_eq_sum_choose]; norm_num [Finset.sum_range_succ]; ring

private lemma extEulerian_eval_three (k : ℝ) :
    extEulerian k 3 0 = (1 + k) ^ 3 ∧ extEulerian k 3 1 = 4 - 6 * k ^ 2 - 3 * k ^ 3 ∧
      extEulerian k 3 2 = 1 - 3 * k + 3 * k ^ 2 + 3 * k ^ 3 ∧ extEulerian k 3 3 = -k ^ 3 := by
  refine ⟨by rw [extEulerian_right_zero], ?_, ?_, by rw [extEulerian_diag]; norm_num⟩ <;>
    · rw [extEulerian_eq_sum_choose]
      norm_num [Finset.sum_range_succ, show Nat.choose 4 2 = 6 by decide]; ring

private lemma extEulerian_eval_four (k : ℝ) :
    extEulerian k 4 0 = (1 + k) ^ 4 ∧
      extEulerian k 4 1 = 11 + 12 * k - 6 * k ^ 2 - 12 * k ^ 3 - 4 * k ^ 4 ∧
      extEulerian k 4 2 = 11 - 12 * k - 6 * k ^ 2 + 12 * k ^ 3 + 6 * k ^ 4 ∧
      extEulerian k 4 3 = 1 - 4 * k + 6 * k ^ 2 - 4 * k ^ 3 - 4 * k ^ 4 ∧
      extEulerian k 4 4 = k ^ 4 := by
  refine ⟨by rw [extEulerian_right_zero], ?_, ?_, ?_, by rw [extEulerian_diag]; norm_num⟩ <;>
    · rw [extEulerian_eq_sum_choose]
      norm_num [Finset.sum_range_succ, show Nat.choose 5 2 = 10 by decide,
        show Nat.choose 5 3 = 10 by decide]; ring

private lemma heads_eulerian_sum_one (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ i ∈ Finset.Icc 1 k, (1 - p) * (i : ℝ) ^ 1 / p ^ (k - i + 1) =
      (p - ((1 + (k : ℝ)) - (k : ℝ) * p) * p ^ (k + 1)) / ((1 - p) * p ^ (k + 1)) := by
  rw [heads_sum_eulerian_factor k hp0 hp1 le_rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, (extEulerian_eval_one k).1, (extEulerian_eval_one k).2]
  simp; ring

private lemma heads_eulerian_sum_two (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ i ∈ Finset.Icc 1 k, (1 - p) * (i : ℝ) ^ 2 / p ^ (k - i + 1) =
      (p + p ^ 2 - ((1 + (k : ℝ)) ^ 2 + (1 - 2 * (k : ℝ) - 2 * (k : ℝ) ^ 2) * p +
          (k : ℝ) ^ 2 * p ^ 2) * p ^ (k + 1)) / ((1 - p) ^ 2 * p ^ (k + 1)) := by
  have h2 := extEulerian_eval_two (k : ℝ)
  rw [heads_sum_eulerian_factor k hp0 hp1 (by omega), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, h2.1, h2.2.1, h2.2.2]
  simp; ring

private lemma heads_eulerian_sum_three (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ i ∈ Finset.Icc 1 k, (1 - p) * (i : ℝ) ^ 3 / p ^ (k - i + 1) =
      (p + 4 * p ^ 2 + p ^ 3 - ((1 + (k : ℝ)) ^ 3 +
          (4 - 6 * (k : ℝ) ^ 2 - 3 * (k : ℝ) ^ 3) * p +
          (1 - 3 * (k : ℝ) + 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) ^ 3) * p ^ 2 -
          (k : ℝ) ^ 3 * p ^ 3) * p ^ (k + 1)) / ((1 - p) ^ 3 * p ^ (k + 1)) := by
  have h3 := extEulerian_eval_three (k : ℝ)
  rw [heads_sum_eulerian_factor k hp0 hp1 (by omega), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]
  simp; ring

private lemma heads_eulerian_sum_four (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ i ∈ Finset.Icc 1 k, (1 - p) * (i : ℝ) ^ 4 / p ^ (k - i + 1) =
      (p + 11 * p ^ 2 + 11 * p ^ 3 + p ^ 4 - ((1 + (k : ℝ)) ^ 4 +
          (11 + 12 * (k : ℝ) - 6 * (k : ℝ) ^ 2 - 12 * (k : ℝ) ^ 3 - 4 * (k : ℝ) ^ 4) * p +
          (11 - 12 * (k : ℝ) - 6 * (k : ℝ) ^ 2 + 12 * (k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 4) * p ^ 2 +
          (1 - 4 * (k : ℝ) + 6 * (k : ℝ) ^ 2 - 4 * (k : ℝ) ^ 3 - 4 * (k : ℝ) ^ 4) * p ^ 3 +
          (k : ℝ) ^ 4 * p ^ 4) * p ^ (k + 1)) / ((1 - p) ^ 4 * p ^ (k + 1)) := by
  have h4 := extEulerian_eval_four (k : ℝ)
  rw [heads_sum_eulerian_factor k hp0 hp1 (by omega), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2]
  simp; ring

/-- First moment: $E(Y) = \frac{1 - p^k}{(1 - p) p^k}$ for $S = \mathrm{H}^k$
and $0 < p < 1$. -/
theorem integral_wordWaitTime_replicate_true_eq (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ)
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      (1 - p ^ k) / ((1 - p) * p ^ k) := by
  have h1 := integral_pow_wordWaitTime_replicate_true_rec hp0 hp1 (k := k) (n := 1) le_rfl
  simp only [pow_one, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero, pow_zero, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one] at h1
  have hsum1 := heads_eulerian_sum_one k hp0 hp1
  simp only [pow_one] at hsum1
  rw [h1, hsum1, pow_succ]
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
  field_simp [hp0.ne', hpk_ne, sub_ne_zero.mpr hp1.ne']; ring

/-- First moment geometric-series form:
$E(Y) = \sum_{i=1}^k p^{-i}$ for $S = \mathrm{H}^k$ and $0 < p < 1$. -/
theorem integral_wordWaitTime_replicate_true_eq_sum_inv_pow (k : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ)
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      ∑ i ∈ Finset.Icc 1 k, p⁻¹ ^ i := by
  rw [integral_wordWaitTime_replicate_true_eq k hp0 hp1]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← ih, pow_succ, inv_pow]
    have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
    field_simp [hp0.ne', hpk_ne, sub_ne_zero.mpr hp1.ne']; ring

/-- Second moment:
$E(Y^2) = \frac{2(1 - p^k)}{(1 - p)^2 p^{2k}} - \frac{2k + 1 - p^k}{(1 - p) p^k}$. -/
theorem integral_sq_wordWaitTime_replicate_true (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ 2
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      2 * (1 - p ^ k) / ((1 - p) ^ 2 * p ^ (2 * k)) -
        (2 * (k : ℝ) + 1 - p ^ k) / ((1 - p) * p ^ k) := by
  have h2 := integral_pow_wordWaitTime_replicate_true_rec hp0 hp1 (k := k) (n := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat, one_mul, pow_zero, pow_one,
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one] at h2
  norm_num only [show (2 - 0 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl] at h2
  rw [h2, integral_wordWaitTime_replicate_true_eq k hp0 hp1, heads_eulerian_sum_two k hp0 hp1,
    heads_eulerian_sum_one k hp0 hp1, pow_succ, show 2 * k = k + k by omega, pow_add]
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
  field_simp [hp0.ne', hpk_ne, sub_ne_zero.mpr hp1.ne']; ring

/-- Third moment: explicit rational formula for $E(Y^3)$ when
$S = \mathrm{H}^k$ and $0 < p < 1$. -/
theorem integral_cube_wordWaitTime_replicate_true (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ 3
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      6 * (1 - p ^ k) / ((1 - p) ^ 3 * p ^ (3 * k)) -
        (12 * (k : ℝ) + 6 - (6 * (k : ℝ) + 6) * p ^ k) / ((1 - p) ^ 2 * p ^ (2 * k)) +
        (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1 - p ^ k) / ((1 - p) * p ^ k) := by
  have h3 := integral_pow_wordWaitTime_replicate_true_rec hp0 hp1 (k := k) (n := 3) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at h3
  norm_num only [Nat.choose_zero_right, Nat.choose_one_right, show Nat.choose 3 2 = 3 by decide,
    pow_zero, pow_one, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul] at h3
  have hsum1 := heads_eulerian_sum_one k hp0 hp1
  simp only [pow_one] at hsum1
  change _ = (k : ℝ) ^ 3 + _ at h3
  rw [h3, integral_wordWaitTime_replicate_true_eq k hp0 hp1,
    integral_sq_wordWaitTime_replicate_true k hp0 hp1, heads_eulerian_sum_three k hp0 hp1,
    heads_eulerian_sum_two k hp0 hp1, hsum1, pow_succ p k,
    show 2 * k = k + k by omega, show 3 * k = k + k + k by omega, pow_add, pow_add]
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
  field_simp [hp0.ne', hpk_ne, sub_ne_zero.mpr hp1.ne']; ring

/-- Fourth moment: explicit rational formula for $E(Y^4)$ when
$S = \mathrm{H}^k$ and $0 < p < 1$. -/
theorem integral_pow_four_wordWaitTime_replicate_true (k : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ 4
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      24 * (1 - p ^ k) / ((1 - p) ^ 4 * p ^ (4 * k)) -
        (72 * (k : ℝ) + 36 - (48 * (k : ℝ) + 36) * p ^ k) / ((1 - p) ^ 3 * p ^ (3 * k)) +
        (48 * (k : ℝ) ^ 2 + 48 * (k : ℝ) + 14 - (12 * (k : ℝ) ^ 2 + 24 * (k : ℝ) + 14) * p ^ k) /
          ((1 - p) ^ 2 * p ^ (2 * k)) -
        (4 * (k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 1 - p ^ k) / ((1 - p) * p ^ k) := by
  have h4 := integral_pow_wordWaitTime_replicate_true_rec hp0 hp1 (k := k) (n := 4) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h4
  norm_num only [Nat.choose_zero_right, Nat.choose_one_right, show Nat.choose 4 2 = 6 by decide,
    show Nat.choose 4 3 = 4 by decide, pow_zero, pow_one, integral_const, smul_eq_mul,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at h4
  have hsum1 := heads_eulerian_sum_one k hp0 hp1
  simp only [pow_one] at hsum1
  rw [h4, integral_wordWaitTime_replicate_true_eq k hp0 hp1,
    integral_sq_wordWaitTime_replicate_true k hp0 hp1,
    integral_cube_wordWaitTime_replicate_true k hp0 hp1, heads_eulerian_sum_four k hp0 hp1,
    heads_eulerian_sum_three k hp0 hp1, heads_eulerian_sum_two k hp0 hp1,
    hsum1, pow_succ p k, show 2 * k = k + k by omega,
    show 3 * k = k + k + k by omega, show 4 * k = k + k + k + k by omega,
    pow_add, pow_add, pow_add]
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
  field_simp [hp0.ne', hpk_ne, sub_ne_zero.mpr hp1.ne']; ring

end ClosedFormsOneToFour

section FairCoinAndOrderFib

/-- Fair-coin first moment: $E(Y) = 2^{k+1} - 2$ for $S = \mathrm{H}^k$. -/
theorem integral_fairCoin_wordWaitTime_replicate_true (k : ℕ) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ)
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))) =
      2 ^ (k + 1) - 2 := by
  rw [integral_wordWaitTime_replicate_true_eq k (by norm_num) (by norm_num), one_div, inv_pow,
    pow_succ]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [h2k]; ring

/-- Fair-coin first moment sum form: $E(Y) = \sum_{i=1}^k 2^i$ for $S = \mathrm{H}^k$. -/
theorem integral_fairCoin_wordWaitTime_replicate_true_eq_sum (k : ℕ) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ)
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))) =
      ∑ i ∈ Finset.Icc 1 k, (2 : ℝ) ^ i := by
  rw [integral_wordWaitTime_replicate_true_eq_sum_inv_pow k (by norm_num) (by norm_num)]
  norm_num

/-- Fair-coin second moment: $E(Y^2) = 2^{2k+3} - (2k + 5) 2^{k+1} + 2$. -/
theorem integral_fairCoin_sq_wordWaitTime_replicate_true (k : ℕ) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ 2
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))) =
      2 ^ (2 * k + 3) - (2 * (k : ℝ) + 5) * 2 ^ (k + 1) + 2 := by
  rw [integral_sq_wordWaitTime_replicate_true k (by norm_num) (by norm_num), one_div, inv_pow,
    inv_pow, pow_add (2 : ℝ) (2 * k) 3, pow_add (2 : ℝ) k 1, show 2 * k = k + k by omega,
    pow_add (2 : ℝ) k k]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [h2k]; ring

/-- Fair-coin third moment:
$E(Y^3) = 3 \cdot 2^{3k+4} - 3(2k + 3) 2^{2k+3} + (3k^2 + 15k + 13) 2^{k+1} - 2$. -/
theorem integral_fairCoin_cube_wordWaitTime_replicate_true (k : ℕ) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ 3
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))) =
      3 * 2 ^ (3 * k + 4) - 3 * (2 * (k : ℝ) + 3) * 2 ^ (2 * k + 3) +
        (3 * (k : ℝ) ^ 2 + 15 * (k : ℝ) + 13) * 2 ^ (k + 1) - 2 := by
  rw [integral_cube_wordWaitTime_replicate_true k (by norm_num) (by norm_num), one_div, inv_pow,
    inv_pow, inv_pow, pow_add (2 : ℝ) (3 * k) 4, pow_add (2 : ℝ) (2 * k) 3,
    pow_add (2 : ℝ) k 1, show 3 * k = k + k + k by omega, show 2 * k = k + k by omega,
    pow_add (2 : ℝ) (k + k) k, pow_add (2 : ℝ) k k]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [h2k]; ring

/-- Fair-coin fourth moment:
$E(Y^4) = 3 \cdot 2^{4k+7} - 3(6k + 7) 2^{3k+5} + (24k^2 + 72k + 43) 2^{2k+3}
  - (4k^3 + 30k^2 + 52k + 29) 2^{k+1} + 2$. -/
theorem integral_fairCoin_pow_four_wordWaitTime_replicate_true (k : ℕ) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ 4
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))) =
      3 * 2 ^ (4 * k + 7) - 3 * (6 * (k : ℝ) + 7) * 2 ^ (3 * k + 5) +
        (24 * (k : ℝ) ^ 2 + 72 * (k : ℝ) + 43) * 2 ^ (2 * k + 3) -
        (4 * (k : ℝ) ^ 3 + 30 * (k : ℝ) ^ 2 + 52 * (k : ℝ) + 29) * 2 ^ (k + 1) + 2 := by
  rw [integral_pow_four_wordWaitTime_replicate_true k (by norm_num) (by norm_num), one_div,
    inv_pow, inv_pow, inv_pow, inv_pow, pow_add (2 : ℝ) (4 * k) 7, pow_add (2 : ℝ) (3 * k) 5,
    pow_add (2 : ℝ) (2 * k) 3, pow_add (2 : ℝ) k 1, show 4 * k = k + k + k + k by omega,
    show 3 * k = k + k + k by omega, show 2 * k = k + k by omega,
    pow_add (2 : ℝ) (k + k + k) k, pow_add (2 : ℝ) (k + k) k, pow_add (2 : ℝ) k k]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [h2k]; ring

/-- Fibonacci number of order $k$: $F_i^k = 0$ for $i < k - 1$, $F_{k-1}^k = 1$, and
$F_i^k = \sum_{j=1}^k F_{i-j}^k$ for $i \ge k$. -/
def orderFib (k : ℕ) : ℤ → ℕ
  | Int.ofNat n =>
    if n + 1 < k then 0
    else if n + 1 = k then 1
    else ∑ j ∈ Finset.Icc 1 k, if 1 ≤ j ∧ j ≤ n then orderFib k (Int.ofNat (n - j)) else 0
  | Int.negSucc 0 => if k = 0 then 1 else 0
  | Int.negSucc (_ + 1) => 0
termination_by i => match i with | Int.ofNat n => n | Int.negSucc _ => 0
decreasing_by omega

/-- Definitional characterization of `CoinMoment.orderFib`. -/
theorem orderFib_def (k : ℕ) (i : ℤ) :
    orderFib k i =
      if i < (k : ℤ) - 1 then 0
      else if i = (k : ℤ) - 1 then 1
      else ∑ j ∈ Finset.Icc 1 k, orderFib k (i - j) := by
  cases i with
  | ofNat n =>
    rw [orderFib, Int.ofNat_eq_natCast]
    have h1 : ((n : ℤ) < (k : ℤ) - 1) ↔ n + 1 < k := by omega
    have h2 : ((n : ℤ) = (k : ℤ) - 1) ↔ n + 1 = k := by omega
    simp only [h1, h2]
    split_ifs with hlt heq
    · rfl
    · rfl
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjI : 1 ≤ j ∧ j ≤ k := Finset.mem_Icc.mp hj
      have hjn : j ≤ n := hjI.2.trans (by omega)
      rw [ite_eq_left ⟨hjI.1, hjn⟩, show (n : ℤ) - (j : ℤ) = Int.ofNat (n - j) by
        rw [Int.ofNat_eq_natCast]; omega]
  | negSucc m =>
    cases m with
    | zero =>
      rw [orderFib]
      by_cases hk : k = 0
      · subst hk; simp [show (Int.negSucc 0 : ℤ) = (0 : ℤ) - 1 by decide]
      · have hlt : Int.negSucc 0 < (k : ℤ) - 1 := by omega
        rw [ite_eq_left hlt]; simp [hk]
    | succ m =>
      have hlt : Int.negSucc (m + 1) < (k : ℤ) - 1 := by omega
      rw [orderFib, ite_eq_left hlt]

/-- Vanishing below the base index: $F_i^k = 0$ for $i < k - 1$. -/
@[simp] theorem orderFib_of_lt {k : ℕ} {i : ℤ} (h : i < (k : ℤ) - 1) : orderFib k i = 0 := by
  rw [orderFib_def, ite_eq_left h]

/-- Base value $F_{k-1}^k = 1$. -/
@[simp] theorem orderFib_sub_one (k : ℕ) : orderFib k ((k : ℤ) - 1) = 1 := by
  rw [orderFib_def, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

/-- Linear recurrence $F_i^k = \sum_{j=1}^k F_{i-j}^k$ for $i \ge k$. -/
@[simp] theorem orderFib_of_le {k : ℕ} {i : ℤ} (h : (k : ℤ) ≤ i) :
    orderFib k i = ∑ j ∈ Finset.Icc 1 k, orderFib k (i - j) := by
  rw [orderFib_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For $k = 1$ and $i \in \mathbb{N}$, $F_i^1 = 1$. -/
@[simp] theorem orderFib_one_of_nonneg (i : ℕ) : orderFib 1 i = 1 := by
  induction i with
  | zero => simpa using orderFib_sub_one 1
  | succ i ih =>
    rw [orderFib_of_le (by omega : (1 : ℤ) ≤ ((i + 1 : ℕ) : ℤ)), Finset.Icc_self,
      Finset.sum_singleton]
    simpa [Nat.cast_add, Nat.cast_one] using ih

/-- At order $k = 2$, `CoinMoment.orderFib 2` coincides with `Nat.fib` on $\mathbb{N}$. -/
theorem orderFib_two_eq_fib : ∀ i : ℕ, orderFib 2 i = Nat.fib i := by
  intro i; induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using orderFib_sub_one 2
  | more i ih0 ih1 =>
    rw [orderFib_of_le (by omega : (2 : ℤ) ≤ ((i + 2 : ℕ) : ℤ)),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      show ((i + 2 : ℕ) : ℤ) - (2 : ℕ) = (i : ℤ) by omega,
      show ((i + 2 : ℕ) : ℤ) - (1 : ℕ) = ((i + 1 : ℕ) : ℤ) by omega,
      ih0, ih1, add_comm, Nat.fib_add_two]

private lemma orderFib_two_step {k : ℕ} (hk : 1 ≤ k) {m : ℤ} (hm : (k : ℤ) ≤ m) :
    orderFib k (m + 1) + orderFib k (m - k) = 2 * orderFib k m := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [Nat.succ_eq_add_one] at hm ⊢
  have hm_eq := orderFib_of_le hm
  rw [orderFib_of_le (by omega : ((k' + 1 : ℕ) : ℤ) ≤ m + 1)]
  have hL :
      ∑ j ∈ Finset.Icc 1 (k' + 1), orderFib (k' + 1) (m + 1 - j) =
        orderFib (k' + 1) m + ∑ j ∈ Finset.Icc 1 k', orderFib (k' + 1) (m - j) := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ k' + 1),
      show m + 1 - ((1 : ℕ) : ℤ) = m by omega]
    congr 1; rw [show Finset.Ioc 1 (k' + 1) = Finset.Icc 2 (k' + 1) from rfl]
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hr; omega),
        Nat.add_sub_cancel r 1⟩)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; congr 1; omega)
  have hR :
      ∑ j ∈ Finset.Icc 1 (k' + 1), orderFib (k' + 1) (m - j) =
        (∑ j ∈ Finset.Icc 1 k', orderFib (k' + 1) (m - j)) +
          orderFib (k' + 1) (m - ((k' + 1 : ℕ) : ℤ)) :=
    Finset.sum_Icc_succ_top (by omega) _
  rw [hL, hm_eq, hR]; omega

private lemma wordAvoids_replicate_append_false_replicate {k : ℕ} (hk : 1 ≤ k) {u : List Bool}
    (hav : WordAvoids (List.replicate k true) u) :
    WordAvoids (List.replicate k true) (u ++ false :: List.replicate (k - 1) true) := by
  intro ⟨l, r, hlr⟩
  have hlen := congrArg List.length hlr
  simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
  by_cases hlu : l.length + k ≤ u.length
  · have htake := congrArg (List.take u.length) hlr
    rw [List.take_append_of_le_length le_rfl, List.take_length,
      List.take_append, List.take_of_length_le (show (l ++ List.replicate k true).length ≤ u.length
        by simp [hlu])] at htake
    simp only [List.length_append, List.length_replicate] at htake
    exact hav ⟨l, r.take (u.length - (l.length + k)), htake⟩
  · by_cases hlt : u.length < l.length
    · omega
    · have hle : l.length ≤ u.length := not_lt.mp hlt
      have hk_in : u.length - l.length < k := by omega
      have hget := congrArg (fun x : List Bool ↦ x[u.length]?) hlr
      have hL : (l ++ List.replicate k true ++ r)[u.length]? = some true := by
        rw [List.append_assoc, List.getElem?_append_right hle]
        have hlt_rep : u.length - l.length < (List.replicate k true).length := by simpa using hk_in
        rw [List.getElem?_append_left hlt_rep, List.getElem?_eq_getElem hlt_rep]; simp
      have hR : (u ++ false :: List.replicate (k - 1) true)[u.length]? = some false := by
        rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      rw [hL, hR] at hget; cases hget

private def avoidingReplicateEquivFirstEnds {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    {u // u ∈ avoidingOfLength Bool (List.replicate k true) d} ≃
      {w // w ∈ firstEndsOfLength Bool (List.replicate k true) (d + k + 1)} where
  toFun u :=
    let hu := mem_avoidingOfLength_iff.mp u.2
    let w := u.1 ++ false :: List.replicate k true
    have hS_ne : List.replicate k true ≠ [] := by simp [Nat.ne_of_gt hk]
    have hlen : w.length = d + k + 1 := by
      simp only [w, List.length_append, List.length_cons, List.length_replicate, hu.1]; omega
    have hdl : w.dropLast = u.1 ++ false :: List.replicate (k - 1) true := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rw [List.dropLast_eq_take, hlen, show d + (m + 1) + 1 - 1 = (u.1 ++ false ::
        List.replicate m true).length by simp [hu.1],
        show w = (u.1 ++ false :: List.replicate m true) ++ [true] by
          simp [w, List.replicate_succ'], List.take_left]
      simp
    ⟨w, mem_firstEndsOfLength_iff.mpr ⟨hlen,
      (wordFirstEnds_iff_dropLast_avoids hS_ne).mpr ⟨⟨u.1 ++ [false], by simp [w]⟩,
        hdl ▸ wordAvoids_replicate_append_false_replicate hk hu.2⟩⟩⟩
  invFun w :=
    let hw := mem_firstEndsOfLength_iff.mp w.2
    ⟨w.1.take d, mem_avoidingOfLength_iff.mpr ⟨by simp [hw.1]; omega, by
      have hS_ne : List.replicate k true ≠ [] := by simp [Nat.ne_of_gt hk]
      have hdl := ((wordFirstEnds_iff_dropLast_avoids hS_ne).mp hw.2).2
      rw [List.dropLast_eq_take] at hdl
      exact hdl.of_prefix (List.take_prefix_take_left (l := w.1) (by rw [hw.1]; omega))⟩⟩
  left_inv u := by
    apply Subtype.ext; have hu := mem_avoidingOfLength_iff.mp u.2; dsimp
    rw [List.take_append_of_le_length (le_of_eq hu.1.symm), List.take_of_length_le hu.1.le]
  right_inv w := by
    apply Subtype.ext; have hw := mem_firstEndsOfLength_iff.mp w.2
    have hS_ne : List.replicate k true ≠ [] := by simp [Nat.ne_of_gt hk]
    have hdl := ((wordFirstEnds_iff_dropLast_avoids hS_ne).mp hw.2).2
    have hdrop : w.1.drop (d + 1) = List.replicate k true := by
      have heq : w.1.length - (List.replicate k true).length = d + 1 := by
        rw [hw.1, List.length_replicate]; omega
      rw [← heq]; exact (List.suffix_iff_eq_drop.mp hw.2.1).symm
    have hd_lt : d < w.1.length := by omega
    have hwd : w.1[d] = false := by
      by_contra hnot
      have htrue : w.1[d] = true := by cases h : w.1[d] <;> simp_all
      have hdl_eq : w.1.dropLast = w.1.take d ++ List.replicate k true := by
        have hw_split : w.1 = w.1.take d ++ true :: List.replicate k true := by
          conv_lhs => rw [← List.take_append_drop d w.1, List.drop_eq_getElem_cons hd_lt,
            htrue, hdrop]
        have hrep_split : true :: List.replicate k true = List.replicate k true ++ [true] := by
          rw [← List.replicate_succ, List.replicate_succ']
        have ht_len : (w.1.take d ++ List.replicate k true).length = w.1.length - 1 := by
          simp [List.length_take, hw.1]; omega
        rw [List.dropLast_eq_take, ← ht_len]
        conv_lhs => enter [2]; rw [hw_split, hrep_split, ← List.append_assoc]
        exact List.take_left
      exact hdl (hdl_eq ▸ by simpa using List.infix_append (w.1.take d) (List.replicate k true) [])
    dsimp
    conv_rhs => rw [← List.take_append_drop d w.1, List.drop_eq_getElem_cons hd_lt, hwd, hdrop]

private lemma card_avoidingOfLength_replicate_true {k : ℕ} (hk : 1 ≤ k) :
    ∀ d : ℕ, (avoidingOfLength Bool (List.replicate k true) d).card = orderFib k ((d : ℤ) + k) := by
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero =>
      have hS_ne : List.replicate k true ≠ [] := by simp [Nat.ne_of_gt hk]
      rw [avoidingOfLength_zero hS_ne, Finset.card_singleton, Nat.cast_zero, zero_add,
        orderFib_of_le le_rfl, ← Finset.add_sum_Ioc_eq_sum_Icc hk]
      have hsub : ∑ j ∈ Finset.Ioc 1 k, orderFib k ((k : ℤ) - j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ orderFib_of_lt (by have := Finset.mem_Ioc.mp hj; omega)
      rw [hsub, add_zero, show (k : ℤ) - ((1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega, orderFib_sub_one]
    | succ d =>
      have hS_ne : List.replicate k true ≠ [] := by simp [Nat.ne_of_gt hk]
      have hrel := card_firstEnds_add_card_avoiding (α := Bool) hS_ne d
      rw [Fintype.card_bool] at hrel
      have hzd : (firstEndsOfLength Bool (List.replicate k true) (d + 1)).card =
          orderFib k (d : ℤ) := by
        by_cases hdk : d + 1 < k
        · rw [firstEndsOfLength_of_lt (by simpa using hdk), Finset.card_empty,
            orderFib_of_lt (by omega)]
        · by_cases heq : d + 1 = k
          · conv_lhs => rw [show d + 1 = (List.replicate k true).length by simp [heq]]
            rw [firstEndsOfLength_self hS_ne, Finset.card_singleton,
              show (d : ℤ) = (k : ℤ) - 1 by omega, orderFib_sub_one]
          · let r := d - k
            have hdr : d + 1 = r + k + 1 := by omega
            rw [hdr, ← Fintype.card_coe (firstEndsOfLength Bool (List.replicate k true) _),
              ← Fintype.card_congr (avoidingReplicateEquivFirstEnds hk r), Fintype.card_coe,
              ih r (by omega), show (r : ℤ) + k = (d : ℤ) by omega]
      have hstep := orderFib_two_step hk (by omega : (k : ℤ) ≤ (d : ℤ) + k)
      rw [ih d (Nat.lt_succ_self d), hzd] at hrel
      rw [show (d : ℤ) + k - k = (d : ℤ) by omega,
        show (d : ℤ) + k + 1 = ((d + 1 : ℕ) : ℤ) + k by omega] at hstep
      omega

/-- Exact count of length-$i$ binary strings in which $\mathrm{H}^k$ occurs for the first time at
the end: `Z_i(H^k) = F_{i-1}^k` for $k \ge 1$ and $i \in \mathbb{N}$. -/
theorem card_firstEndsOfLength_replicate_true {k i : ℕ} (hk : 1 ≤ k) :
    (firstEndsOfLength Bool (List.replicate k true) i).card = orderFib k ((i : ℤ) - 1) := by
  by_cases hik : i < k
  · rw [firstEndsOfLength_of_lt (by simpa using hik), Finset.card_empty,
      orderFib_of_lt (by omega)]
  · by_cases heq : i = k
    · have hS_ne : List.replicate k true ≠ [] := by simp [Nat.ne_of_gt hk]
      conv_lhs => rw [show i = (List.replicate k true).length by simp [heq]]
      rw [firstEndsOfLength_self hS_ne, Finset.card_singleton,
        show (i : ℤ) - 1 = (k : ℤ) - 1 by omega, orderFib_sub_one]
    · let d := i - k - 1
      have hid : i = d + k + 1 := by omega
      rw [hid, ← Fintype.card_coe (firstEndsOfLength Bool (List.replicate k true) _),
        ← Fintype.card_congr (avoidingReplicateEquivFirstEnds hk d), Fintype.card_coe,
        card_avoidingOfLength_replicate_true hk d]
      congr 1; omega

/-- Fair-coin order-$k$ Fibonacci series:
$E(Y^n) = \sum_{i=0}^\infty (i + 1)^n F_i^k / 2^{i+1}$ for $S = \mathrm{H}^k$ ($k \ge 1$). -/
theorem hasSum_fairCoin_wordWaitTime_replicate_true {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    HasSum (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ n * (orderFib k i : ℝ) / 2 ^ (i + 1))
      (∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num)))) := by
  have hsum := hasSum_fairCoin_wordWaitTime_moment (List.replicate k true) n
  have hS_ne : List.replicate k true ≠ [] := by simp [Nat.ne_of_gt hk]
  have h0 :
      (0 : ℝ) ^ n * ((firstEndsOfLength Bool (List.replicate k true) 0).card : ℝ) / 2 ^ 0 = 0 := by
    rw [firstEndsOfLength_zero hS_ne, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.sum_range_one, Nat.cast_zero, h0, sub_zero] at hshift
  refine hshift.congr_fun fun i ↦ ?_
  rw [card_firstEndsOfLength_replicate_true hk]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- `tsum` form of `CoinMoment.hasSum_fairCoin_wordWaitTime_replicate_true`. -/
theorem tsum_fairCoin_wordWaitTime_replicate_true {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))) =
      ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ n * (orderFib k i : ℝ) / 2 ^ (i + 1) :=
  (hasSum_fairCoin_wordWaitTime_replicate_true hk n).tsum_eq.symm

/-- Fair-coin $k = 1$ series ($S = \mathrm{H}$):
$E(Y^n) = \sum_{i=0}^\infty (i + 1)^n / 2^{i+1}$. -/
theorem hasSum_fairCoin_wordWaitTime_one (n : ℕ) :
    HasSum (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ n / 2 ^ (i + 1))
      (∫ ω, (wordWaitTime (List.replicate 1 true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num)))) := by
  simpa using hasSum_fairCoin_wordWaitTime_replicate_true (k := 1) le_rfl n

/-- Fair-coin $k = 2$ Fibonacci series ($S = \mathrm{HH}$):
$E(Y^n) = \sum_{i=0}^\infty (i + 1)^n F_i / 2^{i+1}$. -/
theorem hasSum_fairCoin_wordWaitTime_two (n : ℕ) :
    HasSum (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ n * (Nat.fib i : ℝ) / 2 ^ (i + 1))
      (∫ ω, (wordWaitTime (List.replicate 2 true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num)))) := by
  simpa [orderFib_two_eq_fib] using
    hasSum_fairCoin_wordWaitTime_replicate_true (k := 2) (by omega) n

end FairCoinAndOrderFib

section IntegralityAndOEISTables

private lemma integral_wordWaitTime_replicate_true_step_one {m : ℕ} (hm : 2 ≤ m)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (wordWaitTime (List.replicate 1 true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure ((1 : ℝ) / m) (by positivity) (by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ m)))) =
      1 + ((m : ℝ) - 1) *
        ∑ j ∈ Finset.range n, (n.choose j : ℝ) *
          ∫ ω, (wordWaitTime (List.replicate 1 true) ω : ℝ) ^ j
            ∂(iidMeasure (coinMeasure ((1 : ℝ) / m) (by positivity) (by
              rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ m)))) := by
  have hp0 : (0 : ℝ) < (1 : ℝ) / m := by positivity
  have hp1 : (1 : ℝ) / m < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < m)
  rw [integral_pow_wordWaitTime_replicate_true_rec hp0 hp1 hn]
  simp only [Nat.cast_one, one_pow, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
    zero_add, pow_one]
  have hinner : (1 - (1 : ℝ) / m) * 1 / ((1 : ℝ) / m) = (m : ℝ) - 1 := by
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne]
  simp_rw [hinner]
  rw [← Finset.sum_mul, mul_comm _ ((m : ℝ) - 1)]

private lemma integral_wordWaitTime_replicate_true_step_two {m : ℕ} (hm : 2 ≤ m)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (wordWaitTime (List.replicate 2 true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure ((1 : ℝ) / m) (by positivity) (by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ m)))) =
      2 ^ n +
        ∑ j ∈ Finset.range n,
          (n.choose j : ℝ) *
            (∫ ω, (wordWaitTime (List.replicate 2 true) ω : ℝ) ^ j
              ∂(iidMeasure (coinMeasure ((1 : ℝ) / m) (by positivity) (by
                rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ m))))) *
            (((m : ℝ) - 1) * (m : ℝ) + ((m : ℝ) - 1) * 2 ^ (n - j)) := by
  have hp0 : (0 : ℝ) < (1 : ℝ) / m := by positivity
  have hp1 : (1 : ℝ) / m < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < m)
  rw [integral_pow_wordWaitTime_replicate_true_rec hp0 hp1 hn]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.cast_one, one_pow, mul_one, show 2 - 1 + 1 = 2 by rfl,
    show 2 - 2 + 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
  field_simp [hm_ne]

private lemma oeis_k1_table_of_step {E : ℕ → ℝ} {c a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ}
    (h0 : E 0 = 1)
    (step : ∀ n ≥ 1, E n = 1 + c * ∑ j ∈ Finset.range n, (n.choose j : ℝ) * E j)
    (ha₁ : 1 + c * 1 = a₁)
    (ha₂ : 1 + c * (1 + 2 * a₁) = a₂)
    (ha₃ : 1 + c * (1 + 3 * a₁ + 3 * a₂) = a₃)
    (ha₄ : 1 + c * (1 + 4 * a₁ + 6 * a₂ + 4 * a₃) = a₄)
    (ha₅ : 1 + c * (1 + 5 * a₁ + 10 * a₂ + 10 * a₃ + 5 * a₄) = a₅)
    (ha₆ : 1 + c * (1 + 6 * a₁ + 15 * a₂ + 20 * a₃ + 15 * a₄ + 6 * a₅) = a₆)
    (ha₇ : 1 + c * (1 + 7 * a₁ + 21 * a₂ + 35 * a₃ + 35 * a₄ + 21 * a₅ + 7 * a₆) = a₇) :
    E 0 = 1 ∧ E 1 = a₁ ∧ E 2 = a₂ ∧ E 3 = a₃ ∧ E 4 = a₄ ∧ E 5 = a₅ ∧ E 6 = a₆ ∧ E 7 = a₇ := by
  have h1 : E 1 = a₁ := by rw [step 1 (by omega)]; simpa [Finset.sum_range_succ, h0] using ha₁
  have h2 : E 2 = a₂ := by
    rw [step 2 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, show Nat.choose 2 1 = 2 by decide]; linarith
  have h3 : E 3 = a₃ := by
    rw [step 3 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, show Nat.choose 3 1 = 3 by decide,
      show Nat.choose 3 2 = 3 by decide]; linarith
  have h4 : E 4 = a₄ := by
    rw [step 4 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, show Nat.choose 4 1 = 4 by decide,
      show Nat.choose 4 2 = 6 by decide, show Nat.choose 4 3 = 4 by decide]; linarith
  have h5 : E 5 = a₅ := by
    rw [step 5 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, show Nat.choose 5 1 = 5 by decide,
      show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide,
      show Nat.choose 5 4 = 5 by decide]; linarith
  have h6 : E 6 = a₆ := by
    rw [step 6 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, show Nat.choose 6 1 = 6 by decide,
      show Nat.choose 6 2 = 15 by decide, show Nat.choose 6 3 = 20 by decide,
      show Nat.choose 6 4 = 15 by decide, show Nat.choose 6 5 = 6 by decide]; linarith
  have h7 : E 7 = a₇ := by
    rw [step 7 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, show Nat.choose 7 1 = 7 by decide,
      show Nat.choose 7 2 = 21 by decide, show Nat.choose 7 3 = 35 by decide,
      show Nat.choose 7 4 = 35 by decide, show Nat.choose 7 5 = 21 by decide,
      show Nat.choose 7 6 = 7 by decide]; linarith
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private lemma oeis_k2_table_of_step5 {E : ℕ → ℝ} {c₁ c₂ a₁ a₂ a₃ a₄ a₅ : ℝ}
    (h0 : E 0 = 1)
    (step : ∀ n ≥ 1,
      E n = 2 ^ n + ∑ j ∈ Finset.range n, (n.choose j : ℝ) * E j * (c₁ + c₂ * 2 ^ (n - j)))
    (ha₁ : 2 + (c₁ + c₂ * 2) = a₁)
    (ha₂ : 4 + ((c₁ + c₂ * 4) + 2 * a₁ * (c₁ + c₂ * 2)) = a₂)
    (ha₃ : 8 + ((c₁ + c₂ * 8) + 3 * a₁ * (c₁ + c₂ * 4) + 3 * a₂ * (c₁ + c₂ * 2)) = a₃)
    (ha₄ : 16 + ((c₁ + c₂ * 16) + 4 * a₁ * (c₁ + c₂ * 8) + 6 * a₂ * (c₁ + c₂ * 4) +
      4 * a₃ * (c₁ + c₂ * 2)) = a₄)
    (ha₅ : 32 + ((c₁ + c₂ * 32) + 5 * a₁ * (c₁ + c₂ * 16) + 10 * a₂ * (c₁ + c₂ * 8) +
      10 * a₃ * (c₁ + c₂ * 4) + 5 * a₄ * (c₁ + c₂ * 2)) = a₅) :
    E 0 = 1 ∧ E 1 = a₁ ∧ E 2 = a₂ ∧ E 3 = a₃ ∧ E 4 = a₄ ∧ E 5 = a₅ := by
  have h1 : E 1 = a₁ := by
    rw [step 1 (by omega)]; norm_num [Finset.sum_range_succ, h0]; linarith
  have h2 : E 2 = a₂ := by
    rw [step 2 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, show Nat.choose 2 1 = 2 by decide]; linarith
  have h3 : E 3 = a₃ := by
    rw [step 3 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, show Nat.choose 3 1 = 3 by decide,
      show Nat.choose 3 2 = 3 by decide]; linarith
  have h4 : E 4 = a₄ := by
    rw [step 4 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, show Nat.choose 4 1 = 4 by decide,
      show Nat.choose 4 2 = 6 by decide, show Nat.choose 4 3 = 4 by decide]; linarith
  have h5 : E 5 = a₅ := by
    rw [step 5 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, show Nat.choose 5 1 = 5 by decide,
      show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide,
      show Nat.choose 5 4 = 5 by decide]; linarith
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- Fair-coin OEIS A000629 table (`p = 1/2`, `k = 1`, `n = 0..7`):
`(1, 2, 6, 26, 150, 1082, 9366, 94586)`. -/
theorem fairCoin_wordWaitTime_one_table :
    let E : ℕ → ℝ := fun n ↦
      ∫ ω, (wordWaitTime (List.replicate 1 true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num)))
    E 0 = 1 ∧ E 1 = 2 ∧ E 2 = 6 ∧ E 3 = 26 ∧ E 4 = 150 ∧ E 5 = 1082 ∧ E 6 = 9366 ∧
      E 7 = 94586 := by
  intro E
  have h0 : E 0 = 1 := integral_pow_zero_wordWaitTime_replicate_true 1 (by norm_num) (by norm_num)
  have step (n : ℕ) (hn : 1 ≤ n) :
      E n = 1 + (1 : ℝ) * ∑ j ∈ Finset.range n, (n.choose j : ℝ) * E j := by
    have hs := integral_wordWaitTime_replicate_true_step_one (m := 2) le_rfl hn
    norm_num at hs; simpa [E, one_div] using hs
  exact oeis_k1_table_of_step h0 step (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Fair-coin OEIS A302922 table (`p = 1/2`, `k = 2`, `n = 0..5`):
`(1, 6, 58, 822, 15514, 366006)`. -/
theorem fairCoin_wordWaitTime_two_table :
    let E : ℕ → ℝ := fun n ↦
      ∫ ω, (wordWaitTime (List.replicate 2 true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num)))
    E 0 = 1 ∧ E 1 = 6 ∧ E 2 = 58 ∧ E 3 = 822 ∧ E 4 = 15514 ∧ E 5 = 366006 := by
  intro E
  have h0 : E 0 = 1 := integral_pow_zero_wordWaitTime_replicate_true 2 (by norm_num) (by norm_num)
  have step (n : ℕ) (hn : 1 ≤ n) :
      E n = 2 ^ n + ∑ j ∈ Finset.range n, (n.choose j : ℝ) * E j * (2 + 1 * 2 ^ (n - j)) := by
    have hs := integral_wordWaitTime_replicate_true_step_two (m := 2) le_rfl hn
    norm_num at hs; simpa [E, one_div] using hs
  exact oeis_k2_table_of_step5 h0 step (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Integrality of all moments when $S = \mathrm{H}^k$ and $p = 1/m$ for a positive integer
$m \ge 1$ (Remark (ii)). -/
theorem exists_natCast_integral_pow_wordWaitTime_replicate_true {m : ℕ} (hm : 1 ≤ m)
    {p : ℝ} (hp : p = (1 : ℝ) / m) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k n : ℕ) :
    ∃ z : ℕ,
      ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure p hp0 hp1)) = (z : ℝ) := by
  subst hp; rcases eq_or_lt_of_le hm with rfl | hm_gt
  · let μ₀ := coinMeasure ((1 : ℝ) / (1 : ℕ)) hp0 hp1; let μ := iidMeasure μ₀
    let S := List.replicate k true; let B : Set (ℕ → Bool) := {ω | List.infPrefix ω k = S}
    have hprob : wordProb μ₀ S = 1 := by rw [wordProb_replicate_true]; simp
    have hB_real : μ.real B = 1 := by
      simpa [B, S, μ, List.length_replicate] using (iidMeasure_infPrefix_eq μ₀ rfl).trans hprob
    have hB_one : μ B = 1 := by rw [← ofReal_measureReal (s := B), hB_real, ENNReal.ofReal_one]
    have hBc_zero : μ Bᶜ = 0 := by
      rw [measure_compl (measurableSet_infPrefix k S) (measure_ne_top μ B), measure_univ, hB_one,
        tsub_self]
    refine ⟨k ^ n, ?_⟩
    rw [integral_eq_setIntegral (by rw [ae_iff]; exact hBc_zero)]
    simpa [B, S, μ, μ₀, hprob] using setIntegral_pow_wordWaitTime_prefix_self μ₀ S n
  · have hp0' : (0 : ℝ) < (1 : ℝ) / m := by positivity
    have hp1' : (1 : ℝ) / m < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hm_gt
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => exact ⟨1, by simp⟩
      | succ n =>
        have hrec := integral_pow_wordWaitTime_replicate_true_rec hp0' hp1'
          (k := k) (n := n + 1) (by omega)
        choose z hz using fun j (hj : j < n + 1) ↦ ih j hj
        have hterm (j : ℕ) (_hj : j ∈ Finset.range (n + 1)) :
            ∑ i ∈ Finset.Icc 1 k,
                (1 - (1 : ℝ) / m) * (i : ℝ) ^ (n + 1 - j) /
                  ((1 : ℝ) / m) ^ (k - i + 1) =
              ((∑ i ∈ Finset.Icc 1 k, (m - 1) * i ^ (n + 1 - j) * m ^ (k - i) : ℕ) : ℝ) := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : 1 ≤ i ∧ i ≤ k := Finset.mem_Icc.mp hi
          have hm_ne : (m : ℝ) ≠ 0 := by positivity
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hm,
            Nat.cast_one, show k - i + 1 = (k - i) + 1 by omega, one_div, inv_pow, div_inv_eq_mul,
            pow_succ]
          field_simp [hm_ne]
        let z' : ℕ → ℕ := fun j ↦ if h : j < n + 1 then z j h else 0
        refine ⟨k ^ (n + 1) + ∑ j ∈ Finset.range (n + 1),
          (n + 1).choose j * z' j *
            ∑ i ∈ Finset.Icc 1 k, (m - 1) * i ^ (n + 1 - j) * m ^ (k - i), ?_⟩
        rw [hrec, Nat.cast_add, Nat.cast_pow, Nat.cast_sum]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n + 1 := Finset.mem_range.mp hj
        have hzj : z' j = z j hjn := dite_eq_left_of_eq_true (eq_true hjn)
        rw [Nat.cast_mul, Nat.cast_mul, hzj, hz j hjn, ← hterm j hj]

/-- Biased-coin OEIS A201339 table (`p = 1/3`, `k = 1`, `n = 0..7`):
`(1, 3, 15, 111, 1095, 13503, 199815, 3449631)`. -/
theorem one_third_wordWaitTime_one_table :
    let E : ℕ → ℝ := fun n ↦
      ∫ ω, (wordWaitTime (List.replicate 1 true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 3) (by norm_num) (by norm_num)))
    E 0 = 1 ∧ E 1 = 3 ∧ E 2 = 15 ∧ E 3 = 111 ∧ E 4 = 1095 ∧ E 5 = 13503 ∧ E 6 = 199815 ∧
      E 7 = 3449631 := by
  intro E
  have h0 : E 0 = 1 := integral_pow_zero_wordWaitTime_replicate_true 1 (by norm_num) (by norm_num)
  have step (n : ℕ) (hn : 1 ≤ n) :
      E n = 1 + (2 : ℝ) * ∑ j ∈ Finset.range n, (n.choose j : ℝ) * E j := by
    have hs := integral_wordWaitTime_replicate_true_step_one (m := 3) (by omega) hn
    norm_num at hs; simpa [E, one_div] using hs
  exact oeis_k1_table_of_step h0 step (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Biased-coin OEIS A352971 table (`p = 1/3`, `k = 2`, `n = 0..7`):
`(1, 12, 258, 8274, 353742, 18904602, 1212354798, 90706565514)`. -/
theorem one_third_wordWaitTime_two_table :
    let E : ℕ → ℝ := fun n ↦
      ∫ ω, (wordWaitTime (List.replicate 2 true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 3) (by norm_num) (by norm_num)))
    E 0 = 1 ∧ E 1 = 12 ∧ E 2 = 258 ∧ E 3 = 8274 ∧ E 4 = 353742 ∧ E 5 = 18904602 ∧
      E 6 = 1212354798 ∧ E 7 = 90706565514 := by
  intro E
  have h0 : E 0 = 1 := integral_pow_zero_wordWaitTime_replicate_true 2 (by norm_num) (by norm_num)
  have step (n : ℕ) (hn : 1 ≤ n) :
      E n = 2 ^ n + ∑ j ∈ Finset.range n, (n.choose j : ℝ) * E j * (6 + 2 * 2 ^ (n - j)) := by
    have hs := integral_wordWaitTime_replicate_true_step_two (m := 3) (by omega) hn
    norm_num at hs; simpa [E, one_div] using hs
  have h05 : E 0 = 1 ∧ E 1 = 12 ∧ E 2 = 258 ∧ E 3 = 8274 ∧ E 4 = 353742 ∧ E 5 = 18904602 :=
    oeis_k2_table_of_step5 h0 step (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  rcases h05 with ⟨_, h1, h2, h3, h4, h5⟩
  have h6 : E 6 = 1212354798 := by
    rw [step 6 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, show Nat.choose 6 2 = 15 by decide,
      show Nat.choose 6 3 = 20 by decide, show Nat.choose 6 4 = 15 by decide]
  have h7 : E 7 = 90706565514 := by
    rw [step 7 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, show Nat.choose 7 2 = 21 by decide,
      show Nat.choose 7 3 = 35 by decide, show Nat.choose 7 4 = 35 by decide,
      show Nat.choose 7 5 = 21 by decide]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- Biased-coin OEIS A201354 table (`p = 1/4`, `k = 1`, `n = 0..7`):
`(1, 4, 28, 292, 4060, 70564, 1471708, 35810212)`. -/
theorem one_fourth_wordWaitTime_one_table :
    let E : ℕ → ℝ := fun n ↦
      ∫ ω, (wordWaitTime (List.replicate 1 true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 4) (by norm_num) (by norm_num)))
    E 0 = 1 ∧ E 1 = 4 ∧ E 2 = 28 ∧ E 3 = 292 ∧ E 4 = 4060 ∧ E 5 = 70564 ∧ E 6 = 1471708 ∧
      E 7 = 35810212 := by
  intro E
  have h0 : E 0 = 1 := integral_pow_zero_wordWaitTime_replicate_true 1 (by norm_num) (by norm_num)
  have step (n : ℕ) (hn : 1 ≤ n) :
      E n = 1 + (3 : ℝ) * ∑ j ∈ Finset.range n, (n.choose j : ℝ) * E j := by
    have hs := integral_wordWaitTime_replicate_true_step_one (m := 4) (by omega) hn
    norm_num at hs; simpa [E, one_div] using hs
  exact oeis_k1_table_of_step h0 step (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Biased-coin OEIS A201365 table (`p = 1/5`, `k = 1`, `n = 0..7`):
`(1, 5, 45, 605, 10845, 243005, 6534045, 204972605)`. -/
theorem one_fifth_wordWaitTime_one_table :
    let E : ℕ → ℝ := fun n ↦
      ∫ ω, (wordWaitTime (List.replicate 1 true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure (1 / 5) (by norm_num) (by norm_num)))
    E 0 = 1 ∧ E 1 = 5 ∧ E 2 = 45 ∧ E 3 = 605 ∧ E 4 = 10845 ∧ E 5 = 243005 ∧ E 6 = 6534045 ∧
      E 7 = 204972605 := by
  intro E
  have h0 : E 0 = 1 := integral_pow_zero_wordWaitTime_replicate_true 1 (by norm_num) (by norm_num)
  have step (n : ℕ) (hn : 1 ≤ n) :
      E n = 1 + (4 : ℝ) * ∑ j ∈ Finset.range n, (n.choose j : ℝ) * E j := by
    have hs := integral_wordWaitTime_replicate_true_step_one (m := 5) (by omega) hn
    norm_num at hs; simpa [E, one_div] using hs
  exact oeis_k1_table_of_step h0 step (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end IntegralityAndOEISTables

end CoinMoment
