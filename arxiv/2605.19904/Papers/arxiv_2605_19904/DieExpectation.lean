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

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2605_19904.StoppingGame
import TauCeti.RingTheory.PowerSeries.EvalAt

/-!
# Expected Waiting Time for Rolling a Die

This module formalizes Subsection 4.1 (and the ABRACADABRA application from Section 1) of
*Moments for generalizations of a coin flip game* by Jia Huang (`arXiv:2605.19904`,
`CoinMoment.tex`, lines 97–98 and 500–624):

* **Formal power series generating functions & `\label{eq:Z}`**: generalized letter-weight
  monomials `wordProd`, generating functions `avoidingGF` and `firstEndsGF` in `PowerSeries K`,
  the Goulden–Jackson avoidance generating function, the overlap shifting relation, the
  cleared-denominator and shifted `PowerSeries K` identities, the verbatim `LaurentSeries K`
  identity `\label{eq:Z}`, and specialization to formal commuting variables in
  `FractionRing (MvPolynomial (Fin m) ℚ)`.
* **Analytic generating function `\label{eq:h}` and Theorem `\label{thm:die}`**: the rational
  denominator `dieDenominator` and PGF expression `diePgfRat`, the neighborhood agreement
  `exists_gt_one_pgf_wordWaitTime_eq_diePgfRat` on `(0, R₀)` for some `R₀ > 1`, and the first-moment
  theorem `E(S) = ∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹` (together with `ProbabilityTheory.moment`
  and `HasSum` over `WordFirstEnds S`).
* **Corollaries and examples**: the unbiased die formula `∑ R ∈ wordOverlaps S, m ^ R.length`,
  the non-self-overlapping formula `(wordProb ... S)⁻¹`, the 2025 MATHCounts Target #8 problem
  (`HTT` with `p = 2/3` giving `27/2`), the `ABRACADABRA` problem (`26^11 + 26^4 + 26`), reversal
  invariance `E(S.reverse) = E(S)`, the extrema corollary `\label{cor:extrema}` (i)–(ii), and the
  3-face biased counterexample (`E(1^{k-1} 2) = E(1^{k-1} 3) = 2^{k+1}` vs `E(1^k) = 2^{k+1} - 2`).

## Main declarations

* `CoinMoment.wordProd`, `CoinMoment.avoidingGF`, `CoinMoment.firstEndsGF`,
  `CoinMoment.firstEndsShiftGF`, `CoinMoment.overlapShiftPoly`, `CoinMoment.overlapClusterPoly`.
* `CoinMoment.gouldenJackson_avoidingGF_mul_eq_one`, `CoinMoment.eqZ_mul_firstEndsGF`,
  `CoinMoment.eqZ_mul_firstEndsShiftGF`, `CoinMoment.laurent_avoidingGF_eq`,
  `CoinMoment.laurent_firstEndsGF_eq`, `CoinMoment.formalDieWeights`,
  `CoinMoment.laurent_firstEndsGF_formalDieWeights_eq`.
* `CoinMoment.dieDenominator`, `CoinMoment.diePgfRat`,
  `CoinMoment.exists_gt_one_pgf_wordWaitTime_eq_diePgfRat`.
* `CoinMoment.integral_wordWaitTime_eq_sum_wordOverlaps`,
  `CoinMoment.integral_wordWaitTime_dieMeasure_eq`, `CoinMoment.integral_wordWaitTime_unbiasedDie`,
  `CoinMoment.integral_wordWaitTime_dieMeasure_of_const`.
* `CoinMoment.integral_wordWaitTime_coinMeasure_htt`, `CoinMoment.abracadabraWord`,
  `CoinMoment.integral_wordWaitTime_abracadabra`,
  `CoinMoment.integral_wordWaitTime_dieMeasure_reverse`.
* `CoinMoment.isGreatest_integral_wordWaitTime_of_length`,
  `CoinMoment.isLeast_integral_wordWaitTime_unbiased_of_length`,
  `CoinMoment.integral_wordWaitTime_biased_single_run_lt`.

## Source correspondence

* `CoinMoment.tex`:
  * Lines 97–98: `CoinMoment.abracadabraWord`, `CoinMoment.wordOverlaps_abracadabraWord`,
    `CoinMoment.integral_wordWaitTime_abracadabra`.
  * Lines 518–563: `CoinMoment.wordProd`, `CoinMoment.avoidingGF`,
    `CoinMoment.firstEndsGF`, `CoinMoment.gouldenJackson_avoidingGF_mul_eq_one`,
    `CoinMoment.laurent_avoidingGF_eq`, `CoinMoment.eqZ_mul_firstEndsGF`,
    `CoinMoment.laurent_firstEndsGF_eq`, `CoinMoment.formalDieWeights`.
  * Lines 566–568: `CoinMoment.dieDenominator`, `CoinMoment.diePgfRat`,
    `CoinMoment.exists_gt_one_pgf_wordWaitTime_eq_diePgfRat`.
  * Theorem `\label{thm:die}` (lines 534–585): `CoinMoment.integral_wordWaitTime_dieMeasure_eq`,
    `CoinMoment.moment_one_wordWaitTime_dieMeasure_eq`,
    `CoinMoment.hasSum_wordFirstEnds_dieMeasure`.
  * Unbiased corollary (lines 590–592): `CoinMoment.integral_wordWaitTime_unbiasedDie`,
    `CoinMoment.integral_wordWaitTime_dieMeasure_of_const`.
  * Non-self-overlapping remark & MATHCounts (lines 594–599):
    `CoinMoment.integral_wordWaitTime_dieMeasure_of_wordOverlaps_eq_singleton`,
    `CoinMoment.integral_wordWaitTime_coinMeasure_htt`.
  * Reversal invariance (lines 605–607): `CoinMoment.integral_wordWaitTime_dieMeasure_reverse`.
  * Corollary `\label{cor:extrema}` (lines 611–619):
    `CoinMoment.integral_wordWaitTime_le_sum_inv_pow`,
    `CoinMoment.integral_wordWaitTime_replicate_eq`,
    `CoinMoment.integral_wordWaitTime_replicate_eq_div`,
    `CoinMoment.isGreatest_integral_wordWaitTime_of_length`,
    `CoinMoment.isGreatest_integral_wordWaitTime_of_length_eq_div`,
    `CoinMoment.pow_card_le_integral_wordWaitTime_unbiased`,
    `CoinMoment.integral_wordWaitTime_unbiased_eq_pow_iff`,
    `CoinMoment.wordOverlaps_two_runs`,
    `CoinMoment.isLeast_integral_wordWaitTime_unbiased_of_length`.
  * Biased counterexample remark (lines 621–624):
    `CoinMoment.integral_wordWaitTime_biased_two_runs`,
    `CoinMoment.integral_wordWaitTime_biased_single_run`,
    `CoinMoment.integral_wordWaitTime_biased_single_run_lt`.

## Formalization Notes

None (in line 520 of `CoinMoment.tex`, the word monomial $x_{w_1} \cdots x_{w_m}$ prints the
alphabet size $m$ rather than word length $\ell$ as the final index; `CoinMoment.wordProd`
multiplies over all $\ell$ letters of the word).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace CoinMoment

section FormalGeneratingFunctions

/-- Multiplicative weight `w(u₁) ⋯ w(u_ℓ)` of a finite word `u` under letter weights
`w : α → R`. -/
def wordProd {α R : Type*} [Monoid R] (w : α → R) (u : List α) : R :=
  (u.map w).prod

/-- Definitional unfolding of `wordProd`. -/
theorem wordProd_def {α R : Type*} [Monoid R] (w : α → R) (u : List α) :
    wordProd w u = (u.map w).prod := rfl

@[simp] theorem wordProd_nil {α R : Type*} [Monoid R] (w : α → R) :
    wordProd w [] = 1 := by simp [wordProd_def]

@[simp] theorem wordProd_cons {α R : Type*} [Monoid R] (w : α → R) (a : α) (u : List α) :
    wordProd w (a :: u) = w a * wordProd w u := by simp [wordProd_def]

@[simp] theorem wordProd_append {α R : Type*} [Monoid R] (w : α → R) (u v : List α) :
    wordProd w (u ++ v) = wordProd w u * wordProd w v := by simp [wordProd_def]

@[simp] theorem wordProd_replicate {α R : Type*} [Monoid R] (w : α → R) (n : ℕ) (a : α) :
    wordProd w (List.replicate n a) = w a ^ n := by simp [wordProd_def]

@[simp] theorem wordProd_reverse {α R : Type*} [CommMonoid R] (w : α → R) (u : List α) :
    wordProd w u.reverse = wordProd w u := by simp [wordProd_def]

/-- A word whose letters all have nonzero weight has nonzero `wordProd` in a domain-like monoid. -/
theorem wordProd_ne_zero_of_forall {α R : Type*} [MonoidWithZero R] [NoZeroDivisors R]
    [Nontrivial R] {w : α → R} {u : List α} (hw : ∀ a ∈ u, w a ≠ 0) :
    wordProd w u ≠ 0 :=
  wordProd_def w u ▸ List.prod_ne_zero (by simpa using fun a ha ↦ hw a ha)

/-- For real letter weights `w : α → ℝ`, `wordProd w u` agrees with `wordWeight w u`. -/
theorem wordProd_eq_wordWeight {α : Type*} (w : α → ℝ) (u : List α) :
    wordProd w u = wordWeight w u := by
  rw [wordProd_def, wordWeight_def]

/-- Under a single-step measure `μ₀`, `wordProd (fun a ↦ μ₀.real {a}) u` equals `wordProb μ₀ u`. -/
theorem wordProd_eq_wordProb {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (u : List α) :
    wordProd (fun a ↦ μ₀.real {a}) u = wordProb μ₀ u := by
  rw [wordProb_def, wordProd_eq_wordWeight]

/-- One-step weight conservation in any commutative semiring `R`. -/
theorem sum_firstEnds_add_sum_avoiding_wordProd {α R : Type*} [Fintype α] [CommSemiring R]
    {S : List α} (hS : S ≠ []) (w : α → R) (d : ℕ) :
    ∑ z ∈ firstEndsOfLength α S (d + 1), wordProd w z +
        ∑ u ∈ avoidingOfLength α S (d + 1), wordProd w u =
      (∑ a : α, w a) * ∑ u ∈ avoidingOfLength α S d, wordProd w u := by
  classical
  let e := firstEndsSumAvoidingEquiv hS d
  rw [show (∑ z ∈ firstEndsOfLength α S (d + 1), wordProd w z) +
    (∑ u ∈ avoidingOfLength α S (d + 1), wordProd w u) =
    ∑ x : ↥(firstEndsOfLength α S (d + 1)) ⊕ ↥(avoidingOfLength α S (d + 1)),
      Sum.elim (fun z ↦ wordProd w z.1) (fun u ↦ wordProd w u.1) x by
    rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_coe_sort],
    Fintype.sum_equiv e _ (fun p : ↥(avoidingOfLength α S d) × α ↦ wordProd w p.1.1 * w p.2)
    (fun x ↦ by
      have hval := val_firstEndsSumAvoidingEquiv_symm hS d (e x)
      dsimp only [e] at hval ⊢; rw [Equiv.symm_apply_apply] at hval
      rcases x with z | u <;> simp only [Sum.elim_inl, Sum.elim_inr] at hval ⊢ <;>
        · rw [hval, wordProd_append, wordProd_cons, wordProd_nil, mul_one])]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_coe_sort, mul_comm]

/-- Goulden–Jackson overlap identity over an arbitrary field `K` whenever every overlap of `S`
has nonzero `wordProd`. -/
theorem sum_avoidingOfLength_eq_sum_firstEndsOfLength_wordProd {α K : Type*} [Fintype α]
    [Field K] {S : List α} (w : α → K) (hw : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0) (d : ℕ) :
    ∑ u ∈ avoidingOfLength α S d, wordProd w u =
      ∑ R ∈ wordOverlaps S,
        (∑ z ∈ firstEndsOfLength α S (d + R.length), wordProd w z) / wordProd w R := by
  classical
  let e := avoidingWordEquivFirstEnds S d
  rw [← Finset.sum_coe_sort (avoidingOfLength α S d)]
  simp_rw [fun u : {u // u ∈ avoidingOfLength α S d} ↦ show wordProd w u.1 =
    wordProd w (e u).2.1 / wordProd w (e u).1.1 by
    rw [avoidingWordEquivFirstEnds_snd_val S d u, wordProd_append,
      mul_div_cancel_right₀ _ (hw (e u).1.1 (e u).1.2)]]
  rw [Fintype.sum_equiv e _ (fun p : Σ R : {R // R ∈ wordOverlaps S},
      {z // z ∈ firstEndsOfLength α S (d + R.1.length)} ↦ wordProd w p.2.1 / wordProd w p.1.1)
    (fun _ ↦ rfl), Fintype.sum_sigma]
  simp_rw [← Finset.sum_div, Finset.sum_coe_sort]
  exact Finset.sum_coe_sort (wordOverlaps S) fun R ↦
    (∑ z ∈ firstEndsOfLength α S (d + R.length), wordProd w z) / wordProd w R

/-- Formal generating function `∑_{u ∈ X(S)} w(u) X^{|u|}` of words avoiding `S`. -/
noncomputable def avoidingGF {α K : Type*} [Fintype α] [CommSemiring K]
    (w : α → K) (S : List α) : PowerSeries K :=
  PowerSeries.mk fun d ↦ ∑ u ∈ avoidingOfLength α S d, wordProd w u

/-- Definitional unfolding of `avoidingGF`. -/
theorem avoidingGF_def {α K : Type*} [Fintype α] [CommSemiring K]
    (w : α → K) (S : List α) :
    avoidingGF w S = PowerSeries.mk fun d ↦ ∑ u ∈ avoidingOfLength α S d, wordProd w u := rfl

@[simp] theorem coeff_avoidingGF {α K : Type*} [Fintype α] [CommSemiring K]
    (w : α → K) (S : List α) (d : ℕ) :
    PowerSeries.coeff d (avoidingGF w S) = ∑ u ∈ avoidingOfLength α S d, wordProd w u := by
  rw [avoidingGF_def, PowerSeries.coeff_mk]

/-- Formal generating function `∑_{z ∈ Z(S)} w(z) X^{|z|}` of words first ending in `S`. -/
noncomputable def firstEndsGF {α K : Type*} [Fintype α] [CommSemiring K]
    (w : α → K) (S : List α) : PowerSeries K :=
  PowerSeries.mk fun d ↦ ∑ z ∈ firstEndsOfLength α S d, wordProd w z

/-- Definitional unfolding of `firstEndsGF`. -/
theorem firstEndsGF_def {α K : Type*} [Fintype α] [CommSemiring K]
    (w : α → K) (S : List α) :
    firstEndsGF w S = PowerSeries.mk fun d ↦ ∑ z ∈ firstEndsOfLength α S d, wordProd w z := rfl

@[simp] theorem coeff_firstEndsGF {α K : Type*} [Fintype α] [CommSemiring K]
    (w : α → K) (S : List α) (d : ℕ) :
    PowerSeries.coeff d (firstEndsGF w S) = ∑ z ∈ firstEndsOfLength α S d, wordProd w z := by
  rw [firstEndsGF_def, PowerSeries.coeff_mk]

/-- Shifted generating function `∑_{d} (∑_{z ∈ Z_{d+|S|}(S)} w(z)) X^d` obtained by dividing
`firstEndsGF w S` by `X ^ S.length`. -/
noncomputable def firstEndsShiftGF {α K : Type*} [Fintype α] [CommSemiring K]
    (w : α → K) (S : List α) : PowerSeries K :=
  PowerSeries.mk fun d ↦ ∑ z ∈ firstEndsOfLength α S (d + S.length), wordProd w z

/-- Definitional unfolding of `firstEndsShiftGF`. -/
theorem firstEndsShiftGF_def {α K : Type*} [Fintype α] [CommSemiring K]
    (w : α → K) (S : List α) :
    firstEndsShiftGF w S =
      PowerSeries.mk fun d ↦ ∑ z ∈ firstEndsOfLength α S (d + S.length), wordProd w z := rfl

@[simp] theorem coeff_firstEndsShiftGF {α K : Type*} [Fintype α] [CommSemiring K]
    (w : α → K) (S : List α) (d : ℕ) :
    PowerSeries.coeff d (firstEndsShiftGF w S) =
      ∑ z ∈ firstEndsOfLength α S (d + S.length), wordProd w z := by
  rw [firstEndsShiftGF_def, PowerSeries.coeff_mk]

/-- Coefficients of `firstEndsGF w S` vanish below `S.length`. -/
theorem coeff_firstEndsGF_of_lt {α K : Type*} [Fintype α] [CommSemiring K]
    (w : α → K) {S : List α} {d : ℕ} (hd : d < S.length) :
    PowerSeries.coeff d (firstEndsGF w S) = 0 := by
  rw [coeff_firstEndsGF, firstEndsOfLength_of_lt hd, Finset.sum_empty]

/-- Factoring `X ^ S.length` out of `firstEndsGF w S` yields `firstEndsShiftGF w S`. -/
theorem X_pow_mul_firstEndsShiftGF {α K : Type*} [Fintype α] [CommSemiring K]
    (w : α → K) (S : List α) :
    PowerSeries.X ^ S.length * firstEndsShiftGF w S = firstEndsGF w S := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_firstEndsShiftGF, coeff_firstEndsGF, Nat.sub_add_cancel h]
  · rw [coeff_firstEndsGF_of_lt w (not_le.mp h)]

@[simp] theorem avoidingGF_nil {α K : Type*} [Fintype α] [CommSemiring K] (w : α → K) :
    avoidingGF w ([] : List α) = 0 := by
  ext d; simp

@[simp] theorem firstEndsGF_nil {α K : Type*} [Fintype α] [CommSemiring K] (w : α → K) :
    firstEndsGF w ([] : List α) = 1 := by
  ext d
  cases d with
  | zero => simp
  | succ d => simp [firstEndsOfLength_nil_of_pos α (Nat.succ_pos d)]

/-- For nonempty `S`, the constant coefficient of `avoidingGF w S` is `1`. -/
theorem constantCoeff_avoidingGF_of_ne_nil {α K : Type*} [Fintype α] [CommSemiring K]
    (w : α → K) {S : List α} (hS : S ≠ []) :
    PowerSeries.constantCoeff (avoidingGF w S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_avoidingGF, avoidingOfLength_zero hS]
  simp

/-- Overlap polynomial `∑_{R ∈ \mathrm{ov}(S)} w(R)⁻¹ X^{|S| - |R|}` clearing negative powers of
`X` in `\label{eq:Z}`. -/
noncomputable def overlapShiftPoly {α K : Type*} [Field K] (w : α → K) (S : List α) :
    PowerSeries K :=
  ∑ R ∈ wordOverlaps S, PowerSeries.C (wordProd w R)⁻¹ * PowerSeries.X ^ (S.length - R.length)

/-- Definitional unfolding of `overlapShiftPoly`. -/
theorem overlapShiftPoly_def {α K : Type*} [Field K] (w : α → K) (S : List α) :
    overlapShiftPoly w S =
      ∑ R ∈ wordOverlaps S,
        PowerSeries.C (wordProd w R)⁻¹ * PowerSeries.X ^ (S.length - R.length) := rfl

/-- Cluster overlap polynomial `∑_{R ∈ \mathrm{ov}(S)} (w(S) / w(R)) X^{|S| - |R|}` appearing in
the Goulden–Jackson denominator for `avoidingGF`. -/
noncomputable def overlapClusterPoly {α K : Type*} [Field K] (w : α → K) (S : List α) :
    PowerSeries K :=
  ∑ R ∈ wordOverlaps S,
    PowerSeries.C (wordProd w S / wordProd w R) * PowerSeries.X ^ (S.length - R.length)

/-- Definitional unfolding of `overlapClusterPoly`. -/
theorem overlapClusterPoly_def {α K : Type*} [Field K] (w : α → K) (S : List α) :
    overlapClusterPoly w S =
      ∑ R ∈ wordOverlaps S,
        PowerSeries.C (wordProd w S / wordProd w R) * PowerSeries.X ^ (S.length - R.length) := rfl

/-- Relation `overlapClusterPoly w S = C (wordProd w S) * overlapShiftPoly w S`. -/
theorem overlapClusterPoly_eq_C_mul_overlapShiftPoly {α K : Type*} [Field K]
    (w : α → K) (S : List α) :
    overlapClusterPoly w S = PowerSeries.C (wordProd w S) * overlapShiftPoly w S := by
  rw [overlapClusterPoly_def, overlapShiftPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [← mul_assoc, ← map_mul, div_eq_mul_inv]

/-- For nonempty `S` with nonzero `w(S)`, `constantCoeff (overlapClusterPoly w S) = 1`. -/
theorem constantCoeff_overlapClusterPoly {α K : Type*} [Field K] (w : α → K) {S : List α}
    (hS : S ≠ []) (hwS : wordProd w S ≠ 0) :
    PowerSeries.constantCoeff (overlapClusterPoly w S) = 1 := by
  rw [overlapClusterPoly_def, map_sum, Finset.sum_eq_single S]
  · simp [hwS]
  · intro R hR hne
    have hR' := mem_wordOverlaps_iff.mp hR
    have hlt : R.length < S.length := by
      refine lt_of_le_of_ne hR'.2.1.length_le fun hlen ↦ ?_
      have htake : S.take R.length = R := (List.prefix_iff_eq_take.mp hR'.2.1).symm
      rw [hlen, List.take_length] at htake
      exact hne htake.symm
    have hsub : S.length - R.length ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simp [map_mul, map_pow, zero_pow hsub]
  · intro hnot; exact absurd (self_mem_wordOverlaps hS) hnot

/-- For nonempty `S` with nonzero `w(S)`, `constantCoeff (overlapShiftPoly w S)` is `(w(S))⁻¹`. -/
theorem constantCoeff_overlapShiftPoly {α K : Type*} [Field K] (w : α → K) {S : List α}
    (hS : S ≠ []) (hwS : wordProd w S ≠ 0) :
    PowerSeries.constantCoeff (overlapShiftPoly w S) = (wordProd w S)⁻¹ := by
  have h := constantCoeff_overlapClusterPoly w hS hwS
  rw [overlapClusterPoly_eq_C_mul_overlapShiftPoly, map_mul, PowerSeries.constantCoeff_C] at h
  exact eq_inv_of_mul_eq_one_right h

/-- Formal power-series recurrence `(1 - C (∑ a, w a) * X) * avoidingGF w S + firstEndsGF w S = 1`
for nonempty `S`. -/
theorem one_sub_sum_mul_X_mul_avoidingGF_add_firstEndsGF {α K : Type*} [Fintype α] [CommRing K]
    (w : α → K) {S : List α} (hS : S ≠ []) :
    (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) * avoidingGF w S + firstEndsGF w S = 1 := by
  ext n
  cases n with
  | zero =>
    simp only [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero,
      constantCoeff_avoidingGF_of_ne_nil w hS, PowerSeries.constantCoeff_one]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_firstEndsGF_of_lt w (List.length_pos_of_ne_nil hS)]
    ring
  | succ d =>
    have hstep := sum_firstEnds_add_sum_avoiding_wordProd hS w d
    simp only [map_add, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_avoidingGF, coeff_firstEndsGF, PowerSeries.coeff_one,
      Nat.add_one_ne_zero, ↓reduceIte]
    linear_combination hstep

/-- Cleared-denominator overlap identity `X ^ S.length * avoidingGF w S =
overlapShiftPoly w S * firstEndsGF w S`. -/
theorem X_pow_mul_avoidingGF_eq_overlapShiftPoly_mul_firstEndsGF {α K : Type*} [Fintype α]
    [Field K] (w : α → K) {S : List α} (hw : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0) :
    PowerSeries.X ^ S.length * avoidingGF w S = overlapShiftPoly w S * firstEndsGF w S := by
  ext n
  rw [overlapShiftPoly_def, Finset.sum_mul, map_sum, PowerSeries.coeff_X_pow_mul']
  by_cases hn : S.length ≤ n
  · simp only [hn, ↓reduceIte, coeff_avoidingGF,
      sum_avoidingOfLength_eq_sum_firstEndsOfLength_wordProd w hw (n - S.length)]
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hle : R.length ≤ S.length := (mem_wordOverlaps_iff.mp hR).2.1.length_le
    have hle_n : S.length - R.length ≤ n := le_trans (Nat.sub_le _ _) hn
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [hle_n, ↓reduceIte, coeff_firstEndsGF, div_eq_inv_mul]
    have hidx : n - (S.length - R.length) = n - S.length + R.length := by
      have hSR := Nat.sub_add_cancel hle
      omega
    rw [hidx]
  · simp only [hn, ↓reduceIte]
    refine (Finset.sum_eq_zero fun R hR ↦ ?_).symm
    have hle : R.length ≤ S.length := (mem_wordOverlaps_iff.mp hR).2.1.length_le
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle_n
    · have hlt : n - (S.length - R.length) < S.length := by
        have hSR := Nat.sub_add_cancel hle
        omega
      rw [coeff_firstEndsGF_of_lt w hlt, mul_zero]
    · exact mul_zero _

/-- Shifted overlap identity `avoidingGF w S = overlapShiftPoly w S * firstEndsShiftGF w S`. -/
theorem avoidingGF_eq_overlapShiftPoly_mul_firstEndsShiftGF {α K : Type*} [Fintype α] [Field K]
    (w : α → K) {S : List α} (hw : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0) :
    avoidingGF w S = overlapShiftPoly w S * firstEndsShiftGF w S := by
  apply PowerSeries.X_pow_mul_injective (k := S.length)
  dsimp only
  rw [X_pow_mul_avoidingGF_eq_overlapShiftPoly_mul_firstEndsGF w hw, ← X_pow_mul_firstEndsShiftGF]
  ring

/-- Goulden–Jackson avoidance generating function identity (left-multiplication form) in
`PowerSeries K`. -/
theorem gouldenJackson_avoidingGF_mul_eq_one {α K : Type*} [Fintype α] [Field K]
    (w : α → K) {S : List α} (hS : S ≠ []) (hw : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0) :
    (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X +
        PowerSeries.C (wordProd w S) * PowerSeries.X ^ S.length * (overlapClusterPoly w S)⁻¹) *
      avoidingGF w S = 1 := by
  have hwS : wordProd w S ≠ 0 := hw S (self_mem_wordOverlaps hS)
  have hconst : PowerSeries.constantCoeff (overlapClusterPoly w S) ≠ 0 := by
    rw [constantCoeff_overlapClusterPoly w hS hwS]; exact one_ne_zero
  have h1 := one_sub_sum_mul_X_mul_avoidingGF_add_firstEndsGF w hS
  have h2 := X_pow_mul_avoidingGF_eq_overlapShiftPoly_mul_firstEndsGF w hw
  calc
    (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X +
        PowerSeries.C (wordProd w S) * PowerSeries.X ^ S.length * (overlapClusterPoly w S)⁻¹) *
      avoidingGF w S
      = (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) * avoidingGF w S +
          (overlapClusterPoly w S)⁻¹ *
            (PowerSeries.C (wordProd w S) * (PowerSeries.X ^ S.length * avoidingGF w S)) := by
          ring
    _ = (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) * avoidingGF w S +
          ((overlapClusterPoly w S)⁻¹ * overlapClusterPoly w S) * firstEndsGF w S := by
          rw [h2, ← mul_assoc (PowerSeries.C (wordProd w S)),
            ← overlapClusterPoly_eq_C_mul_overlapShiftPoly]
          ring
    _ = (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) * avoidingGF w S + firstEndsGF w S := by
          rw [PowerSeries.inv_mul_cancel _ hconst, one_mul]
    _ = 1 := h1

/-- Goulden–Jackson avoidance generating function as a multiplicative inverse in `PowerSeries K`. -/
theorem gouldenJackson_avoidingGF_eq_inv {α K : Type*} [Fintype α] [Field K]
    (w : α → K) {S : List α} (hS : S ≠ []) (hw : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0) :
    avoidingGF w S =
      (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X + PowerSeries.C (wordProd w S) *
        PowerSeries.X ^ S.length * (overlapClusterPoly w S)⁻¹)⁻¹ := by
  have hne : PowerSeries.constantCoeff (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X +
      PowerSeries.C (wordProd w S) * PowerSeries.X ^ S.length *
        (overlapClusterPoly w S)⁻¹) ≠ 0 := by
    have hlen : S.length ≠ 0 := (List.length_pos_of_ne_nil hS).ne'
    simp [map_add, map_sub, map_mul, map_pow, zero_pow hlen]
  rw [PowerSeries.eq_inv_iff_mul_eq_one hne, mul_comm]
  exact gouldenJackson_avoidingGF_mul_eq_one w hS hw

/-- Cleared-denominator formal power-series identity `\label{eq:Z}` for `firstEndsGF w S`. -/
theorem eqZ_mul_firstEndsGF {α K : Type*} [Fintype α] [Field K]
    (w : α → K) {S : List α} (hS : S ≠ []) (hw : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0) :
    (PowerSeries.X ^ S.length +
        (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) * overlapShiftPoly w S) *
      firstEndsGF w S = PowerSeries.X ^ S.length := by
  have h1 := one_sub_sum_mul_X_mul_avoidingGF_add_firstEndsGF w hS
  have h2 := X_pow_mul_avoidingGF_eq_overlapShiftPoly_mul_firstEndsGF w hw
  calc
    (PowerSeries.X ^ S.length +
        (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) * overlapShiftPoly w S) *
      firstEndsGF w S
      = PowerSeries.X ^ S.length * firstEndsGF w S +
          (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) *
            (overlapShiftPoly w S * firstEndsGF w S) := by ring
    _ = PowerSeries.X ^ S.length *
          ((1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) * avoidingGF w S +
            firstEndsGF w S) := by rw [← h2]; ring
    _ = PowerSeries.X ^ S.length := by rw [h1, mul_one]

/-- Shifted `\label{eq:Z}` identity in `PowerSeries K` with right-hand side `1`. -/
theorem eqZ_mul_firstEndsShiftGF {α K : Type*} [Fintype α] [Field K]
    (w : α → K) {S : List α} (hS : S ≠ []) (hw : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0) :
    (PowerSeries.X ^ S.length +
        (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) * overlapShiftPoly w S) *
      firstEndsShiftGF w S = 1 := by
  apply PowerSeries.X_pow_mul_injective (k := S.length)
  dsimp only
  rw [← mul_assoc, mul_comm (PowerSeries.X ^ S.length) _, mul_assoc, X_pow_mul_firstEndsShiftGF,
    eqZ_mul_firstEndsGF w hS hw, mul_one]

/-- Closed-form expression for `firstEndsGF w S` in `PowerSeries K` for nonempty `S`. -/
theorem firstEndsGF_eq_X_pow_mul_inv {α K : Type*} [Fintype α] [Field K]
    (w : α → K) {S : List α} (hS : S ≠ []) (hw : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0) :
    firstEndsGF w S = PowerSeries.X ^ S.length *
      (PowerSeries.X ^ S.length +
        (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) * overlapShiftPoly w S)⁻¹ := by
  have hwS : wordProd w S ≠ 0 := hw S (self_mem_wordOverlaps hS)
  have hlen : S.length ≠ 0 := (List.length_pos_of_ne_nil hS).ne'
  have hconst : PowerSeries.constantCoeff (PowerSeries.X ^ S.length +
      (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) * overlapShiftPoly w S) ≠ 0 := by
    simp [map_add, map_sub, map_mul, map_pow, zero_pow hlen,
      constantCoeff_overlapShiftPoly w hS hwS, hwS]
  have hshift : firstEndsShiftGF w S = (PowerSeries.X ^ S.length +
      (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) * overlapShiftPoly w S)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hconst, mul_comm]
    exact eqZ_mul_firstEndsShiftGF w hS hw
  rw [← hshift, X_pow_mul_firstEndsShiftGF]

private lemma laurent_of_X_pow_mul_eq {α K : Type*} [Field K] (w : α → K) (S : List α)
    {f g : PowerSeries K}
    (hfg : PowerSeries.X ^ S.length * f = overlapShiftPoly w S * g) :
    ((f : PowerSeries K) : LaurentSeries K) = ((g : PowerSeries K) : LaurentSeries K) *
      ∑ R ∈ wordOverlaps S,
        ((HahnSeries.single (1 : ℤ) (1 : K)) ^ R.length * HahnSeries.C (wordProd w R))⁻¹ := by
  have hx_ne : HahnSeries.single (S.length : ℤ) (1 : K) ≠ 0 := by simp
  apply mul_left_cancel₀ hx_ne
  have h2 : HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ S.length * f) =
      HahnSeries.ofPowerSeries ℤ K (overlapShiftPoly w S * g) := congrArg _ hfg
  have hx_pow : HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ S.length) =
      HahnSeries.single (S.length : ℤ) (1 : K) := by
    rw [map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
  rw [map_mul, hx_pow, map_mul] at h2
  have hov_coe : HahnSeries.ofPowerSeries ℤ K (overlapShiftPoly w S) =
      ∑ R ∈ wordOverlaps S,
        HahnSeries.single ((S.length - R.length : ℕ) : ℤ) (wordProd w R)⁻¹ := by
    rw [overlapShiftPoly_def, map_sum]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [map_mul, map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X,
      HahnSeries.C_apply, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
      HahnSeries.single_mul_single, zero_add, mul_one]
  change HahnSeries.single (S.length : ℤ) 1 * HahnSeries.ofPowerSeries ℤ K f =
    HahnSeries.single (S.length : ℤ) 1 * (HahnSeries.ofPowerSeries ℤ K g * ∑ R ∈ wordOverlaps S,
      ((HahnSeries.single (1 : ℤ) 1) ^ R.length * HahnSeries.C (wordProd w R))⁻¹)
  rw [h2, hov_coe, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hle : R.length ≤ S.length := (mem_wordOverlaps_iff.mp hR).2.1.length_le
  have hrhs : HahnSeries.single (S.length : ℤ) (1 : K) *
      ((HahnSeries.single (1 : ℤ) 1) ^ R.length * HahnSeries.C (wordProd w R))⁻¹ =
      HahnSeries.single ((S.length - R.length : ℕ) : ℤ) (wordProd w R)⁻¹ := by
    rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow, HahnSeries.C_apply,
      HahnSeries.single_mul_single, add_zero, one_mul, HahnSeries.inv_single,
      HahnSeries.single_mul_single, one_mul, Int.ofNat_sub hle, sub_eq_add_neg]
  rw [← mul_assoc, mul_comm (HahnSeries.single (S.length : ℤ) 1) (HahnSeries.ofPowerSeries ℤ K g),
    mul_assoc, hrhs, mul_comm]

/-- Overlap relation (lines 551–552) in `LaurentSeries K` with explicit negative powers of `X`. -/
theorem laurent_avoidingGF_eq_firstEndsGF_mul {α K : Type*} [Fintype α] [Field K]
    (w : α → K) {S : List α} (hw : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0) :
    ((avoidingGF w S : PowerSeries K) : LaurentSeries K) =
      ((firstEndsGF w S : PowerSeries K) : LaurentSeries K) *
        ∑ R ∈ wordOverlaps S,
          ((HahnSeries.single (1 : ℤ) (1 : K)) ^ R.length * HahnSeries.C (wordProd w R))⁻¹ :=
  laurent_of_X_pow_mul_eq w S (X_pow_mul_avoidingGF_eq_overlapShiftPoly_mul_firstEndsGF w hw)

/-- Equation `\label{eq:Z}` (lines 560–563) in `LaurentSeries K`. -/
theorem laurent_firstEndsGF_eq {α K : Type*} [Fintype α] [Field K]
    (w : α → K) {S : List α} (hw : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0) :
    ((firstEndsGF w S : PowerSeries K) : LaurentSeries K) =
      (1 + (1 - HahnSeries.C (∑ a : α, w a) * HahnSeries.single (1 : ℤ) (1 : K)) *
        ∑ R ∈ wordOverlaps S,
          ((HahnSeries.single (1 : ℤ) (1 : K)) ^ R.length * HahnSeries.C (wordProd w R))⁻¹)⁻¹ := by
  by_cases hS : S = []
  · subst hS; simp [PowerSeries.coe_one]
  have h1 := congrArg (HahnSeries.ofPowerSeries ℤ K)
    (one_sub_sum_mul_X_mul_avoidingGF_add_firstEndsGF w hS)
  simp only [map_add, map_sub, map_one, map_mul, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X] at h1
  have hmul :
      (1 + (1 - HahnSeries.C (∑ a : α, w a) * HahnSeries.single (1 : ℤ) (1 : K)) *
        ∑ R ∈ wordOverlaps S,
          ((HahnSeries.single (1 : ℤ) (1 : K)) ^ R.length * HahnSeries.C (wordProd w R))⁻¹) *
        ((firstEndsGF w S : PowerSeries K) : LaurentSeries K) = 1 := by
    rw [add_mul, one_mul, mul_assoc, mul_comm (∑ R ∈ wordOverlaps S, _) _,
      ← laurent_avoidingGF_eq_firstEndsGF_mul w hw, add_comm]
    exact h1
  exact eq_inv_of_mul_eq_one_right hmul

/-- Line 552 avoidance generating function in `LaurentSeries K` for nonempty `S`. -/
theorem laurent_avoidingGF_eq_inv_sum {α K : Type*} [Fintype α] [Field K]
    (w : α → K) {S : List α} (hS : S ≠ [])
    (hw : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0) :
    ((avoidingGF w S : PowerSeries K) : LaurentSeries K) =
      (1 - HahnSeries.C (∑ a : α, w a) * HahnSeries.single (1 : ℤ) (1 : K) +
        (∑ R ∈ wordOverlaps S,
          ((HahnSeries.single (1 : ℤ) (1 : K)) ^ R.length *
            HahnSeries.C (wordProd w R))⁻¹)⁻¹)⁻¹ := by
  let B : LaurentSeries K := ∑ R ∈ wordOverlaps S,
    ((HahnSeries.single (1 : ℤ) (1 : K)) ^ R.length * HahnSeries.C (wordProd w R))⁻¹
  have hB_ne : B ≠ 0 := by
    intro hB0
    have hav0 : ((avoidingGF w S : PowerSeries K) : LaurentSeries K) = 0 := by
      rw [laurent_avoidingGF_eq_firstEndsGF_mul w hw]
      change _ * B = 0
      rw [hB0, mul_zero]
    have hav0' : avoidingGF w S = 0 :=
      HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by simpa using hav0)
    have hconst := constantCoeff_avoidingGF_of_ne_nil w hS
    rw [hav0', map_zero] at hconst
    exact zero_ne_one hconst
  have h1 := congrArg (HahnSeries.ofPowerSeries ℤ K)
    (one_sub_sum_mul_X_mul_avoidingGF_add_firstEndsGF w hS)
  simp only [map_add, map_sub, map_one, map_mul, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X] at h1
  have hmul :
      (1 - HahnSeries.C (∑ a : α, w a) * HahnSeries.single (1 : ℤ) (1 : K) + B⁻¹) *
        ((avoidingGF w S : PowerSeries K) : LaurentSeries K) = 1 := by
    rw [add_mul, mul_comm B⁻¹ _, laurent_avoidingGF_eq_firstEndsGF_mul w hw]
    change _ + ((firstEndsGF w S : PowerSeries K) : LaurentSeries K) * B * B⁻¹ = 1
    rw [mul_assoc, mul_inv_cancel₀ hB_ne, mul_one, ← laurent_avoidingGF_eq_firstEndsGF_mul w hw]
    exact h1
  exact eq_inv_of_mul_eq_one_right hmul

/-- Verbatim Goulden–Jackson avoidance generating function (line 543) in `LaurentSeries K` for
nonempty `S`. -/
theorem laurent_avoidingGF_eq {α K : Type*} [Fintype α] [Field K]
    (w : α → K) {S : List α} (hS : S ≠ [])
    (hw : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0) :
    ((avoidingGF w S : PowerSeries K) : LaurentSeries K) =
      (1 - HahnSeries.C (∑ a : α, w a) * HahnSeries.single (1 : ℤ) (1 : K) +
        (HahnSeries.C (wordProd w S) * (HahnSeries.single (1 : ℤ) (1 : K)) ^ S.length) /
          ∑ R ∈ wordOverlaps S,
            (HahnSeries.C (wordProd w S) * (HahnSeries.single (1 : ℤ) (1 : K)) ^ S.length) /
              (HahnSeries.C (wordProd w R) *
                (HahnSeries.single (1 : ℤ) (1 : K)) ^ R.length))⁻¹ := by
  have hxS : HahnSeries.C (wordProd w S) * (HahnSeries.single (1 : ℤ) (1 : K)) ^ S.length ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero _ (by simp))
    simpa [HahnSeries.C_apply] using hw S (self_mem_wordOverlaps hS)
  have hdiv :
      (HahnSeries.C (wordProd w S) * (HahnSeries.single (1 : ℤ) (1 : K)) ^ S.length) /
        ∑ R ∈ wordOverlaps S,
          (HahnSeries.C (wordProd w S) * (HahnSeries.single (1 : ℤ) (1 : K)) ^ S.length) /
            (HahnSeries.C (wordProd w R) * (HahnSeries.single (1 : ℤ) (1 : K)) ^ R.length) =
      (∑ R ∈ wordOverlaps S,
        ((HahnSeries.single (1 : ℤ) (1 : K)) ^ R.length * HahnSeries.C (wordProd w R))⁻¹)⁻¹ := by
    let a : LaurentSeries K :=
      HahnSeries.C (wordProd w S) * (HahnSeries.single (1 : ℤ) (1 : K)) ^ S.length
    have hsum : (∑ R ∈ wordOverlaps S,
        a / (HahnSeries.C (wordProd w R) * (HahnSeries.single (1 : ℤ) (1 : K)) ^ R.length)) =
        a * ∑ R ∈ wordOverlaps S,
          ((HahnSeries.single (1 : ℤ) (1 : K)) ^ R.length * HahnSeries.C (wordProd w R))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      rw [div_eq_mul_inv, mul_comm (HahnSeries.C (wordProd w R)) _]
    rw [show HahnSeries.C (wordProd w S) * (HahnSeries.single (1 : ℤ) (1 : K)) ^ S.length = a
        from rfl, hsum, div_mul_cancel_left₀ hxS]
  rw [hdiv]
  exact laurent_avoidingGF_eq_inv_sum w hS hw

/-- Formal commuting variable weights `x_i` in `FractionRing (MvPolynomial (Fin m) ℚ)`. -/
noncomputable def formalDieWeights (m : ℕ) (i : Fin m) :
    FractionRing (MvPolynomial (Fin m) ℚ) :=
  algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) (MvPolynomial.X i)

/-- Definitional unfolding of `formalDieWeights`. -/
theorem formalDieWeights_def (m : ℕ) (i : Fin m) :
    formalDieWeights m i =
      algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ))
        (MvPolynomial.X i) := rfl

/-- Every word has nonzero `wordProd` under `formalDieWeights m`. -/
theorem wordProd_formalDieWeights_ne_zero (m : ℕ) (R : List (Fin m)) :
    wordProd (formalDieWeights m) R ≠ 0 := by
  refine wordProd_ne_zero_of_forall fun i _ ↦ ?_
  rw [formalDieWeights_def, Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  exact MvPolynomial.X_ne_zero i

/-- Specialization of the Goulden–Jackson avoidance generating function to `formalDieWeights m`. -/
theorem avoidingGF_formalDieWeights_eq {m : ℕ} {S : List (Fin m)} (hS : S ≠ []) :
    avoidingGF (formalDieWeights m) S =
      (1 - PowerSeries.C (∑ i : Fin m, formalDieWeights m i) * PowerSeries.X +
        PowerSeries.C (wordProd (formalDieWeights m) S) * PowerSeries.X ^ S.length *
          (overlapClusterPoly (formalDieWeights m) S)⁻¹)⁻¹ :=
  gouldenJackson_avoidingGF_eq_inv (formalDieWeights m) hS fun R _ ↦
    wordProd_formalDieWeights_ne_zero m R

/-- Specialization of `\label{eq:Z}` in `LaurentSeries` to `formalDieWeights m`. -/
theorem laurent_firstEndsGF_formalDieWeights_eq {m : ℕ} (S : List (Fin m)) :
    ((firstEndsGF (formalDieWeights m) S : PowerSeries _) : LaurentSeries _) =
      (1 + (1 - HahnSeries.C (∑ i : Fin m, formalDieWeights m i) *
          HahnSeries.single (1 : ℤ) (1 : FractionRing (MvPolynomial (Fin m) ℚ))) *
        ∑ R ∈ wordOverlaps S,
          ((HahnSeries.single (1 : ℤ) 1) ^ R.length *
            HahnSeries.C (wordProd (formalDieWeights m) R))⁻¹)⁻¹ :=
  laurent_firstEndsGF_eq (formalDieWeights m) fun R _ ↦
    wordProd_formalDieWeights_ne_zero m R

end FormalGeneratingFunctions

section AnalyticPgfAndExpectedValue

/-- Denominator `u(x) = 1 + ∑_{R ∈ \mathrm{ov}(S)} (1 - x) / (x^{|R|} P(R))` in `\label{eq:h}`. -/
noncomputable def dieDenominator {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (S : List α)
    (x : ℝ) : ℝ :=
  1 + ∑ R ∈ wordOverlaps S, (1 - x) / (x ^ R.length * wordProb μ₀ R)

/-- Definitional unfolding of `dieDenominator`. -/
theorem dieDenominator_def {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (S : List α)
    (x : ℝ) :
    dieDenominator μ₀ S x =
      1 + ∑ R ∈ wordOverlaps S, (1 - x) / (x ^ R.length * wordProb μ₀ R) := rfl

@[simp] theorem dieDenominator_one {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (S : List α) :
    dieDenominator μ₀ S 1 = 1 := by
  simp [dieDenominator_def]

@[simp] theorem dieDenominator_nil {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (x : ℝ) :
    dieDenominator μ₀ [] x = 1 := by
  simp [dieDenominator_def]

/-- The rational function `h(x) = u(x)⁻¹` in `\label{eq:h}` representing the PGF of
`wordWaitTime S` near `x = 1`. -/
noncomputable def diePgfRat {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (S : List α)
    (x : ℝ) : ℝ :=
  (dieDenominator μ₀ S x)⁻¹

/-- Definitional unfolding of `diePgfRat`. -/
theorem diePgfRat_def {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (S : List α) (x : ℝ) :
    diePgfRat μ₀ S x = (dieDenominator μ₀ S x)⁻¹ := rfl

@[simp] theorem diePgfRat_one {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (S : List α) :
    diePgfRat μ₀ S 1 = 1 := by
  simp [diePgfRat_def]

@[simp] theorem diePgfRat_nil {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (x : ℝ) :
    diePgfRat μ₀ [] x = 1 := by
  simp [diePgfRat_def]

private lemma sum_measureReal_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀] :
    ∑ a : α, μ₀.real {a} = 1 := by
  classical
  rw [← measureReal_biUnion_finset (s := Finset.univ) (f := fun a : α ↦ ({a} : Set α))
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ measurableSet_singleton a)]
  have hU : (⋃ b ∈ (Finset.univ : Finset α), ({b} : Set α)) = Set.univ := by ext; simp
  rw [hU]; simp

/-- Analytic identity `\label{eq:h}`: whenever `0 < wordProb μ₀ S`, there exists `R₀ > 1` such that
on `(0, R₀)`, `dieDenominator μ₀ S x ≠ 0` and
`TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) x = diePgfRat μ₀ S x`. -/
theorem exists_gt_one_pgf_wordWaitTime_eq_diePgfRat {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀] {S : List α}
    (hS : 0 < wordProb μ₀ S) :
    ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ x ∈ Set.Ioo 0 R₀,
      dieDenominator μ₀ S x ≠ 0 ∧
        TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) x = diePgfRat μ₀ S x := by
  let _ : Fintype α := Fintype.ofFinite α
  by_cases hSne : S = []
  · subst hSne
    refine ⟨2, one_lt_two, fun x _ ↦ ⟨by simp, ?_⟩⟩
    rw [TauCeti.Probability.pgf_def]
    simp
  obtain ⟨R₀, hR₀, hsum⟩ := exists_gt_one_hasSum_pgf_wordWaitTime μ₀ hS
  refine ⟨R₀, hR₀, fun x hx ↦ ?_⟩
  let w : α → ℝ := fun a ↦ μ₀.real {a}
  have hw_pos : ∀ R ∈ wordOverlaps S, wordProd w R ≠ 0 := fun R hR ↦ by
    rw [wordProd_eq_wordProb]
    exact (wordProb_prefix_pos_of_pos (mem_wordOverlaps_iff.mp hR).2.1 hS).ne'
  have hw_sum : ∑ a : α, w a = 1 := sum_measureReal_singleton_eq_one μ₀
  let P : Polynomial ℝ :=
    Polynomial.X ^ S.length + (1 - Polynomial.X) *
      ∑ R ∈ wordOverlaps S, Polynomial.C (wordProb μ₀ R)⁻¹ * Polynomial.X ^ (S.length - R.length)
  have hP_coe : (P : PowerSeries ℝ) = PowerSeries.X ^ S.length +
      (1 - PowerSeries.C (∑ a : α, w a) * PowerSeries.X) * overlapShiftPoly w S := by
    rw [hw_sum, map_one, one_mul, ← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [P, map_add, map_pow, map_mul, map_sub, map_one, map_sum,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C,
      overlapShiftPoly_def]
    rfl
  have hpow_eq : (P : PowerSeries ℝ) * firstEndsGF w S =
      ((Polynomial.X ^ S.length : Polynomial ℝ) : PowerSeries ℝ) := by
    rw [hP_coe, eqZ_mul_firstEndsGF w hSne hw_pos, Polynomial.coe_pow, Polynomial.coe_X]
  have hfx := hsum x (by rw [abs_of_pos hx.1]; exact hx.2)
  have hfx' : HasSum (fun d : ℕ ↦ PowerSeries.coeff d (firstEndsGF w S) * x ^ d)
      (TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) x) := by
    simp only [coeff_firstEndsGF]
    simpa only [w, wordProd_eq_wordProb] using hfx
  have hf_summ : Summable fun d : ℕ ↦ ‖PowerSeries.coeff d (firstEndsGF w S) • x ^ d‖ := by
    refine hfx'.summable.congr fun d ↦ ?_
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg]
    refine mul_nonneg (Finset.sum_nonneg fun z _ ↦ ?_) (pow_nonneg hx.1.le d)
    rw [wordProd_eq_wordProb]; exact wordProb_nonneg μ₀ z
  have hP_summ : Summable fun d : ℕ ↦ ‖PowerSeries.coeff d (P : PowerSeries ℝ) • x ^ d‖ := by
    refine summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun d hd ↦ ?_
    rw [Finset.mem_range, not_lt] at hd
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hd, zero_smul, norm_zero]
  have heval_mul := PowerSeries.evalAt_mul_of_summable_norm hP_summ hf_summ
  rw [hpow_eq, PowerSeries.evalAt_coe, PowerSeries.evalAt_coe] at heval_mul
  simp only [map_pow, Polynomial.aeval_X] at heval_mul
  have hf_eval : (firstEndsGF w S).evalAt x =
      TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) x := by
    rw [PowerSeries.evalAt_def]
    simpa only [smul_eq_mul] using hfx'.tsum_eq
  rw [hf_eval] at heval_mul
  have hx_pow_ne : x ^ S.length ≠ 0 := pow_ne_zero S.length hx.1.ne'
  have hP_div : Polynomial.aeval x P / x ^ S.length = dieDenominator μ₀ S x := by
    have hP_eval : Polynomial.aeval x P = x ^ S.length + (1 - x) *
        ∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹ * x ^ (S.length - R.length) := by
      simp [P, map_add, map_mul, map_sub, map_pow, map_sum, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hP_eval, add_div, div_self hx_pow_ne, dieDenominator_def, Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hle : R.length ≤ S.length := (mem_wordOverlaps_iff.mp hR).2.1.length_le
    have hpow_div : x ^ (S.length - R.length) / x ^ S.length = (x ^ R.length)⁻¹ := by
      nth_rw 2 [← Nat.sub_add_cancel hle]
      rw [pow_add, div_mul_eq_div_div, div_self (pow_ne_zero _ hx.1.ne'), one_div]
    rw [mul_div_assoc, mul_div_assoc, hpow_div]
    ring
  have hprod_one : dieDenominator μ₀ S x *
      TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) x = 1 := by
    rw [← hP_div, div_mul_eq_mul_div, ← heval_mul, div_self hx_pow_ne]
  have hden_ne : dieDenominator μ₀ S x ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod_one; exact zero_ne_one hprod_one
  exact ⟨hden_ne, eq_inv_of_mul_eq_one_right hprod_one⟩

private lemma hasDerivAt_diePgfRat_one {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    HasDerivAt (diePgfRat μ₀ S) (∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) 1 := by
  have hR_deriv : ∀ R ∈ wordOverlaps S,
      HasDerivAt (fun x : ℝ ↦ (1 - x) / (x ^ R.length * wordProb μ₀ R))
        (-(wordProb μ₀ R)⁻¹) 1 := by
    intro R hR
    have hR_pos : 0 < wordProb μ₀ R :=
      wordProb_prefix_pos_of_pos (mem_wordOverlaps_iff.mp hR).2.1 hS
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ R.length * wordProb μ₀ R)
        (R.length * 1 ^ (R.length - 1) * wordProb μ₀ R) 1 :=
      (hasDerivAt_pow R.length 1).mul_const (wordProb μ₀ R)
    have h2' : HasDerivAt (fun x : ℝ ↦ (x ^ R.length * wordProb μ₀ R)⁻¹)
        (-(R.length * 1 ^ (R.length - 1) * wordProb μ₀ R) /
          (1 ^ R.length * wordProb μ₀ R) ^ 2) 1 :=
      h2.fun_inv (by simp [hR_pos.ne'])
    simpa [div_eq_mul_inv] using h1.fun_mul h2'
  have hsum_deriv : HasDerivAt
      (fun x : ℝ ↦ ∑ R ∈ wordOverlaps S, (1 - x) / (x ^ R.length * wordProb μ₀ R))
      (∑ R ∈ wordOverlaps S, -(wordProb μ₀ R)⁻¹) 1 :=
    HasDerivAt.fun_sum hR_deriv
  have hden_deriv : HasDerivAt (dieDenominator μ₀ S)
      (-∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) 1 := by
    rw [show dieDenominator μ₀ S =
        fun x ↦ 1 + ∑ R ∈ wordOverlaps S, (1 - x) / (x ^ R.length * wordProb μ₀ R) from
      funext fun x ↦ dieDenominator_def μ₀ S x, ← Finset.sum_neg_distrib]
    exact hsum_deriv.const_add 1
  have hinv_deriv : HasDerivAt (fun x ↦ (dieDenominator μ₀ S x)⁻¹)
      (-(-∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) / (dieDenominator μ₀ S 1) ^ 2) 1 :=
    hden_deriv.fun_inv (by simp)
  rw [show diePgfRat μ₀ S = fun x ↦ (dieDenominator μ₀ S x)⁻¹ from
      funext fun x ↦ diePgfRat_def μ₀ S x]
  simpa using hinv_deriv

/-- General first-moment theorem: for any finite discrete probability space
`(α, μ₀)` and word `S` with `0 < wordProb μ₀ S`, the expected stopping time is
`∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹`. -/
theorem integral_wordWaitTime_eq_sum_wordOverlaps {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    ∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure μ₀) =
      ∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹ := by
  obtain ⟨t₀, ht₀, hint⟩ := exists_pos_integrable_exp_mul_wordWaitTime μ₀ hS
  have hY : Measurable (wordWaitTime S) := measurable_wordWaitTime S
  have hint_map : Integrable (fun k : ℕ ↦ Real.exp (t₀ * (k : ℝ)))
      ((iidMeasure μ₀).map (wordWaitTime S)) :=
    (integrable_map_measure (Measurable.exp (measurable_const.mul
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)))).aestronglyMeasurable
      hY.aemeasurable).mpr hint
  have hid := TauCeti.Probability.iteratedDeriv_pgf_one ht₀ hint_map 1
  rw [iteratedDeriv_one] at hid
  have hint_eq : ∫ k : ℕ, (k.descFactorial 1 : ℝ) ∂((iidMeasure μ₀).map (wordWaitTime S)) =
      ∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure μ₀) := by
    simp_rw [Nat.descFactorial_one]
    exact integral_map hY.aemeasurable
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable
  have hpgf_eq : TauCeti.Probability.pgf id ((iidMeasure μ₀).map (wordWaitTime S)) =
      TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) := by
    funext t; exact TauCeti.Probability.pgf_map hY.aemeasurable t
  rw [hint_eq, hpgf_eq] at hid
  obtain ⟨R₀, hR₀, heq⟩ := exists_gt_one_pgf_wordWaitTime_eq_diePgfRat μ₀ hS
  have hev : TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) =ᶠ[𝓝 1]
      diePgfRat μ₀ S :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds zero_lt_one hR₀) fun x hx ↦ (heq x hx).2
  rw [← hid, hev.deriv_eq, (hasDerivAt_diePgfRat_one μ₀ hS).deriv]

/-- First-moment formulation of `integral_wordWaitTime_eq_sum_wordOverlaps` via
`ProbabilityTheory.moment`. -/
theorem moment_one_wordWaitTime_eq_sum_wordOverlaps {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    ProbabilityTheory.moment (fun ω ↦ (wordWaitTime S ω : ℝ)) 1 (iidMeasure μ₀) =
      ∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹ := by
  rw [ProbabilityTheory.moment_def]
  simpa using integral_wordWaitTime_eq_sum_wordOverlaps μ₀ hS

/-- Infinite-series formulation `E(S) = ∑_{w ∈ Z(S)} |w| P(w) = ∑_{R ∈ \mathrm{ov}(S)} P(R)⁻¹`. -/
theorem hasSum_wordFirstEnds_mul_wordProb {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    HasSum (fun w : {w : List α // WordFirstEnds S w} ↦ (w.1.length : ℝ) * wordProb μ₀ w.1)
      (∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hmom := hasSum_moment_wordWaitTime μ₀ hS 1
  rw [moment_one_wordWaitTime_eq_sum_wordOverlaps μ₀ hS] at hmom
  have hmom' : HasSum (fun d : ℕ ↦ ∑ w ∈ firstEndsOfLength α S d,
      (w.length : ℝ) * wordProb μ₀ w) (∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) := by
    refine hmom.congr_fun fun d ↦ ?_
    rw [pow_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [(mem_firstEndsOfLength_iff.mp hw).1]
  let e : {w : List α // WordFirstEnds S w} ≃
      Σ d : ℕ, {w : List α // w ∈ firstEndsOfLength α S d} :=
    { toFun := fun w ↦ ⟨w.1.length, ⟨w.1, mem_firstEndsOfLength_iff.mpr ⟨rfl, w.2⟩⟩⟩
      invFun := fun p ↦ ⟨p.2.1, (mem_firstEndsOfLength_iff.mp p.2.2).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨d, ⟨w, hw⟩⟩ ↦ by
        have hlen := (mem_firstEndsOfLength_iff.mp hw).1
        subst hlen; rfl }
  let f : (Σ d : ℕ, {w : List α // w ∈ firstEndsOfLength α S d}) → ℝ :=
    fun p ↦ (p.2.1.length : ℝ) * wordProb μ₀ p.2.1
  have hf_sum (d : ℕ) :
      (∑ w : {w : List α // w ∈ firstEndsOfLength α S d}, f ⟨d, w⟩) =
        ∑ w ∈ firstEndsOfLength α S d, (w.length : ℝ) * wordProb μ₀ w :=
    Finset.sum_coe_sort (firstEndsOfLength α S d) (fun w ↦ (w.length : ℝ) * wordProb μ₀ w)
  have hf_tsum (d : ℕ) :
      (∑' w : {w : List α // w ∈ firstEndsOfLength α S d}, f ⟨d, w⟩) =
        ∑ w ∈ firstEndsOfLength α S d, (w.length : ℝ) * wordProb μ₀ w := by
    rw [tsum_fintype, hf_sum d]
  have hf_outer_summ : Summable fun d : ℕ ↦
      ∑' w : {w : List α // w ∈ firstEndsOfLength α S d}, f ⟨d, w⟩ := by
    rw [show (fun d : ℕ ↦ ∑' w : {w : List α // w ∈ firstEndsOfLength α S d}, f ⟨d, w⟩) =
        fun d : ℕ ↦ ∑ w ∈ firstEndsOfLength α S d, (w.length : ℝ) * wordProb μ₀ w from
      funext hf_tsum]
    exact hmom'.summable
  have hf_summ : Summable f :=
    (summable_sigma_of_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (wordProb_nonneg μ₀ _)).mpr ⟨fun d ↦ (hasSum_fintype _).summable, hf_outer_summ⟩
  have hmom_sigma : HasSum (fun d : ℕ ↦ ∑ w : {w : List α // w ∈ firstEndsOfLength α S d}, f ⟨d, w⟩)
      (∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) := by
    rw [show (fun d : ℕ ↦ ∑ w : {w : List α // w ∈ firstEndsOfLength α S d}, f ⟨d, w⟩) =
        fun d : ℕ ↦ ∑ w ∈ firstEndsOfLength α S d, (w.length : ℝ) * wordProb μ₀ w from
      funext hf_sum]
    exact hmom'
  exact (Equiv.hasSum_iff (f := f) e).mpr
    (HasSum.sigma_of_hasSum hmom_sigma (fun d ↦ hasSum_fintype _) hf_summ)

/-- **Theorem `\label{thm:die}`** (expectation form): for a die with face probabilities `p`
positive on `S`, `E(S) = ∑ R ∈ wordOverlaps S, (wordProb (dieMeasure p hp0 hp1) R)⁻¹`. -/
theorem integral_wordWaitTime_dieMeasure_eq {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {S : List (Fin m)} (hS : ∀ a ∈ S, 0 < p a) :
    ∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure (dieMeasure p hp0 hp1)) =
      ∑ R ∈ wordOverlaps S, (wordProb (dieMeasure p hp0 hp1) R)⁻¹ :=
  integral_wordWaitTime_eq_sum_wordOverlaps (dieMeasure p hp0 hp1)
    ((wordProb_pos_iff _ S).mpr fun a ha ↦ by simp [hS a ha])

/-- **Theorem `\label{thm:die}`** (`ProbabilityTheory.moment` form). -/
theorem moment_one_wordWaitTime_dieMeasure_eq {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {S : List (Fin m)} (hS : ∀ a ∈ S, 0 < p a) :
    ProbabilityTheory.moment (fun ω ↦ (wordWaitTime S ω : ℝ)) 1
        (iidMeasure (dieMeasure p hp0 hp1)) =
      ∑ R ∈ wordOverlaps S, (wordProb (dieMeasure p hp0 hp1) R)⁻¹ :=
  moment_one_wordWaitTime_eq_sum_wordOverlaps (dieMeasure p hp0 hp1)
    ((wordProb_pos_iff _ S).mpr fun a ha ↦ by simp [hS a ha])

/-- **Theorem `\label{thm:die}`** (`HasSum` over `Z(S)` form). -/
theorem hasSum_wordFirstEnds_dieMeasure {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {S : List (Fin m)} (hS : ∀ a ∈ S, 0 < p a) :
    HasSum (fun w : {w : List (Fin m) // WordFirstEnds S w} ↦
        (w.1.length : ℝ) * wordProb (dieMeasure p hp0 hp1) w.1)
      (∑ R ∈ wordOverlaps S, (wordProb (dieMeasure p hp0 hp1) R)⁻¹) :=
  hasSum_wordFirstEnds_mul_wordProb (dieMeasure p hp0 hp1)
    ((wordProb_pos_iff _ S).mpr fun a ha ↦ by simp [hS a ha])

end AnalyticPgfAndExpectedValue

section CorollariesAndExamples

private lemma wordProb_unbiasedDie {m : ℕ} (hm : 0 < m) (R : List (Fin m)) :
    wordProb (dieMeasure (fun _ : Fin m ↦ (1 : ℝ) / m) (fun _ ↦ by positivity)
      (by
        have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        simp [Finset.card_univ, hm'])) R = ((1 : ℝ) / m) ^ R.length := by
  induction R with
  | nil => simp
  | cons a R ih =>
    rw [wordProb_cons, dieMeasure_real_singleton, ih, List.length_cons, pow_succ']

/-- **Unbiased die corollary** (lines 590–592): for an unbiased `m`-faced die (`[NeZero m]`),
`E(S) = ∑ R ∈ wordOverlaps S, (m : ℝ) ^ R.length`. -/
theorem integral_wordWaitTime_unbiasedDie {m : ℕ} [NeZero m] (S : List (Fin m)) :
    ∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure (dieMeasure (fun _ : Fin m ↦ (1 : ℝ) / m)
        (fun _ ↦ by positivity) (by
          have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
          simp [Finset.card_univ, hm']))) =
      ∑ R ∈ wordOverlaps S, (m : ℝ) ^ R.length := by
  have hm_pos : ∀ a ∈ S, (0 : ℝ) < (1 : ℝ) / m := fun _ _ ↦
    one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  rw [integral_wordWaitTime_dieMeasure_eq _ _ _ hm_pos]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [wordProb_unbiasedDie (NeZero.pos m) R, one_div, inv_pow, inv_inv]

/-- **Non-self-overlapping remark** (lines 594–595): if `wordOverlaps S = {S}` and
`0 < wordProb μ₀ S`, then `E(S) = (wordProb μ₀ S)⁻¹`. -/
theorem integral_wordWaitTime_of_wordOverlaps_eq_singleton {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) (hov : wordOverlaps S = {S}) :
    ∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure μ₀) = (wordProb μ₀ S)⁻¹ := by
  rw [integral_wordWaitTime_eq_sum_wordOverlaps μ₀ hS, hov, Finset.sum_singleton]

/-- Non-self-overlapping remark specialized to `dieMeasure`. -/
theorem integral_wordWaitTime_dieMeasure_of_wordOverlaps_eq_singleton {m : ℕ} (p : Fin m → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {S : List (Fin m)}
    (hS : ∀ a ∈ S, 0 < p a) (hov : wordOverlaps S = {S}) :
    ∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure (dieMeasure p hp0 hp1)) =
      (wordProb (dieMeasure p hp0 hp1) S)⁻¹ :=
  integral_wordWaitTime_of_wordOverlaps_eq_singleton (dieMeasure p hp0 hp1)
    ((wordProb_pos_iff _ S).mpr fun a ha ↦ by simp [hS a ha]) hov

/-- `HTT` (`[true, false, false]`) is non-self-overlapping. -/
theorem wordOverlaps_htt :
    wordOverlaps ([true, false, false] : List Bool) = {[true, false, false]} := by
  rw [wordOverlaps_def]; decide

/-- Under a coin with heads probability `2 / 3`, `HTT` has word probability `2 / 27`. -/
theorem wordProb_coinMeasure_htt :
    wordProb (coinMeasure (2 / 3) (by norm_num) (by norm_num)) [true, false, false] = 2 / 27 := by
  simp only [wordProb_cons, wordProb_nil, coinMeasure_real_true, coinMeasure_real_false]
  norm_num

/-- **MATHCounts 2025 State Competition Target Round #8** (lines 596–597): with heads probability
`2 / 3`, the expected number of flips to obtain `HTT` (`[true, false, false]`) is `27 / 2`. -/
theorem integral_wordWaitTime_coinMeasure_htt :
    ∫ ω, (wordWaitTime ([true, false, false] : List Bool) ω : ℝ)
      ∂(iidMeasure (coinMeasure (2 / 3) (by norm_num) (by norm_num))) = 27 / 2 := by
  have hS : 0 < wordProb (coinMeasure (2 / 3) (by norm_num) (by norm_num))
      [true, false, false] := by
    rw [wordProb_coinMeasure_htt]; norm_num
  rw [integral_wordWaitTime_of_wordOverlaps_eq_singleton _ hS wordOverlaps_htt,
    wordProb_coinMeasure_htt]
  norm_num

/-- The 11-letter word `ABRACADABRA` encoded on `Fin 26` (`A = 0, B = 1, C = 2, D = 3, R = 17`). -/
def abracadabraWord : List (Fin 26) :=
  [0, 1, 17, 0, 2, 0, 3, 0, 1, 17, 0]

/-- Definitional unfolding of `abracadabraWord`. -/
theorem abracadabraWord_def :
    abracadabraWord = [0, 1, 17, 0, 2, 0, 3, 0, 1, 17, 0] := rfl

/-- The overlaps of `ABRACADABRA` are `{A, ABRA, ABRACADABRA}`. -/
theorem wordOverlaps_abracadabraWord :
    wordOverlaps abracadabraWord = {[0], [0, 1, 17, 0], abracadabraWord} := by
  rw [abracadabraWord_def, wordOverlaps_def]; decide

/-- **ABRACADABRA monkey-typing problem** (lines 97–98): on an unbiased `26`-letter die, the
expected number of turns to produce `ABRACADABRA` is `26^11 + 26^4 + 26`. -/
theorem integral_wordWaitTime_abracadabra :
    ∫ ω, (wordWaitTime abracadabraWord ω : ℝ) ∂(iidMeasure (dieMeasure
        (fun _ : Fin 26 ↦ (1 : ℝ) / 26) (fun _ ↦ by positivity)
        (by simp [Finset.card_univ]))) =
      26 ^ 11 + 26 ^ 4 + 26 := by
  have hub := integral_wordWaitTime_unbiasedDie abracadabraWord
  norm_num at hub
  rw [hub, wordOverlaps_abracadabraWord]
  have h1 : ([0] : List (Fin 26)) ∉
      ({[0, 1, 17, 0], abracadabraWord} : Finset (List (Fin 26))) := by decide
  have h2 : ([0, 1, 17, 0] : List (Fin 26)) ∉ ({abracadabraWord} : Finset (List (Fin 26))) := by
    decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  have hlen1 : ([0] : List (Fin 26)).length = 1 := rfl
  have hlen2 : ([0, 1, 17, 0] : List (Fin 26)).length = 4 := rfl
  have hlen3 : abracadabraWord.length = 11 := rfl
  rw [hlen1, hlen2, hlen3]
  ring

/-- **Reversal invariance** (lines 605–607, general measure): reversing `S` preserves `E(S)`. -/
theorem integral_wordWaitTime_reverse {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    ∫ ω, (wordWaitTime S.reverse ω : ℝ) ∂(iidMeasure μ₀) =
      ∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure μ₀) := by
  classical
  have hS_rev : 0 < wordProb μ₀ S.reverse := by simpa [wordProb_reverse] using hS
  rw [integral_wordWaitTime_eq_sum_wordOverlaps μ₀ hS_rev,
    integral_wordWaitTime_eq_sum_wordOverlaps μ₀ hS, wordOverlaps_reverse,
    Finset.sum_image (fun R₁ _ R₂ _ h ↦ List.reverse_injective h)]
  simp only [wordProb_reverse]

/-- **Reversal invariance** (lines 605–607, `dieMeasure` form). -/
theorem integral_wordWaitTime_dieMeasure_reverse {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {S : List (Fin m)} (hS : ∀ a ∈ S, 0 < p a) :
    ∫ ω, (wordWaitTime S.reverse ω : ℝ) ∂(iidMeasure (dieMeasure p hp0 hp1)) =
      ∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure (dieMeasure p hp0 hp1)) :=
  integral_wordWaitTime_reverse (dieMeasure p hp0 hp1)
    ((wordProb_pos_iff _ S).mpr fun a ha ↦ by simp [hS a ha])

private lemma pow_le_wordProb_of_min {m : ℕ} {p : Fin m → ℝ} (hp_pos : ∀ j, 0 < p j)
    (hp1 : ∑ j, p j = 1) {i : Fin m} (hp_min : ∀ j, p i ≤ p j) (R : List (Fin m)) :
    p i ^ R.length ≤ wordProb (dieMeasure p (fun j ↦ (hp_pos j).le) hp1) R := by
  induction R with
  | nil => simp
  | cons a R ih =>
    simp only [List.length_cons, pow_succ', wordProb_cons, dieMeasure_real_singleton]
    exact mul_le_mul (hp_min a) ih (pow_nonneg (hp_pos i).le _) (hp_pos a).le

private lemma wordOverlaps_replicate {α : Type*} [DecidableEq α] (k : ℕ) (i : α) :
    wordOverlaps (List.replicate k i) =
      (Finset.Icc 1 k).image (fun r ↦ List.replicate r i) := by
  ext R
  simp only [mem_wordOverlaps_iff, isOverlap_iff, Finset.mem_image]
  constructor
  · rintro ⟨hRne, hpref, _⟩
    refine ⟨R.length, Finset.mem_Icc.mpr ⟨List.length_pos_of_ne_nil hRne, ?_⟩, ?_⟩
    · simpa using hpref.length_le
    · have htake := (List.prefix_iff_eq_take.mp hpref).symm
      rw [List.take_replicate, Nat.min_eq_left (by simpa using hpref.length_le)] at htake
      exact htake
  · rintro ⟨r, hr, rfl⟩
    rw [Finset.mem_Icc] at hr
    refine ⟨List.ne_nil_of_length_pos (by simp; omega), ?_, ?_⟩
    · rw [List.prefix_iff_eq_take, List.take_replicate, List.length_replicate,
        Nat.min_eq_left hr.2]
    · rw [List.suffix_iff_eq_drop, List.drop_replicate, List.length_replicate]
      congr 1; simp only [List.length_replicate] at *; omega

/-- **Extrema corollary `\label{cor:extrema}` (i), upper bound**: if `p i` is the minimum face
probability (all positive), every word `S` of length `k` satisfies
`E(S) ≤ ∑ r ∈ Finset.Icc 1 k, (p i)⁻¹ ^ r`. -/
theorem integral_wordWaitTime_le_sum_inv_pow {m : ℕ} {p : Fin m → ℝ}
    (hp_pos : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1) {i : Fin m} (hp_min : ∀ j, p i ≤ p j)
    {k : ℕ} {S : List (Fin m)} (hSk : S.length = k) :
    ∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure (dieMeasure p (fun j ↦ (hp_pos j).le) hp1)) ≤
      ∑ r ∈ Finset.Icc 1 k, (p i)⁻¹ ^ r := by
  rw [integral_wordWaitTime_dieMeasure_eq _ _ _ fun a _ ↦ hp_pos a]
  let μ := dieMeasure p (fun j ↦ (hp_pos j).le) hp1
  have hle_term : ∀ R ∈ wordOverlaps S, (wordProb μ R)⁻¹ ≤ (p i)⁻¹ ^ R.length := fun R _ ↦ by
    rw [inv_pow]
    exact inv_anti₀ (pow_pos (hp_pos i) R.length) (pow_le_wordProb_of_min hp_pos hp1 hp_min R)
  refine (Finset.sum_le_sum hle_term).trans ?_
  rw [← Finset.sum_image (f := fun r : ℕ ↦ (p i)⁻¹ ^ r) (g := List.length)
    (fun R₁ hR₁ R₂ hR₂ hlen ↦ by
      have h1 := (List.prefix_iff_eq_take.mp (mem_wordOverlaps_iff.mp hR₁).2.1).symm
      have h2 := (List.prefix_iff_eq_take.mp (mem_wordOverlaps_iff.mp hR₂).2.1).symm
      rw [← h1, ← h2, hlen])]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun r _ _ ↦ pow_nonneg (inv_pos.mpr (hp_pos i)).le r)
  intro r hr
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hr
  have hR' := mem_wordOverlaps_iff.mp hR
  exact Finset.mem_Icc.mpr ⟨List.length_pos_of_ne_nil hR'.1, hSk ▸ hR'.2.1.length_le⟩

/-- **Extrema corollary `\label{cor:extrema}` (i), attainment**: the word `List.replicate k i`
attains the upper bound `∑ r ∈ Finset.Icc 1 k, (p i)⁻¹ ^ r`. -/
theorem integral_wordWaitTime_replicate_eq {m : ℕ} {p : Fin m → ℝ}
    (hp_pos : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1) (i : Fin m) (k : ℕ) :
    ∫ ω, (wordWaitTime (List.replicate k i) ω : ℝ)
      ∂(iidMeasure (dieMeasure p (fun j ↦ (hp_pos j).le) hp1)) =
      ∑ r ∈ Finset.Icc 1 k, (p i)⁻¹ ^ r := by
  rw [integral_wordWaitTime_dieMeasure_eq _ _ _ fun a _ ↦ hp_pos a,
    wordOverlaps_replicate k i, Finset.sum_image]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [wordProb_replicate, inv_pow]
  · intro r₁ _ r₂ _ h
    simpa using congrArg List.length h

private lemma sum_Icc_one_inv_pow {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, q⁻¹ ^ r = (1 - q ^ k) / ((1 - q) * q ^ k) := by
  have hrange : ∑ r ∈ Finset.Icc 1 k, q⁻¹ ^ r = q⁻¹ * ∑ j ∈ Finset.range k, q⁻¹ ^ j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Finset.sum_range_succ, mul_add, pow_succ']
  rw [hrange, geom_sum_eq (inv_ne_one.mpr hq1), inv_pow]
  have hqk : q ^ k ≠ 0 := pow_ne_zero k hq0
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hq1_inv : q⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hq1)
  field_simp

/-- **Extrema corollary `\label{cor:extrema}` (i), closed form**: when `p i < 1`, the expected
waiting time for `List.replicate k i` equals `(1 - p i ^ k) / ((1 - p i) * p i ^ k)`. -/
theorem integral_wordWaitTime_replicate_eq_div {m : ℕ} {p : Fin m → ℝ}
    (hp_pos : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1) {i : Fin m} (hpi : p i < 1) (k : ℕ) :
    ∫ ω, (wordWaitTime (List.replicate k i) ω : ℝ)
      ∂(iidMeasure (dieMeasure p (fun j ↦ (hp_pos j).le) hp1)) =
      (1 - p i ^ k) / ((1 - p i) * p i ^ k) := by
  rw [integral_wordWaitTime_replicate_eq hp_pos hp1 i k,
    sum_Icc_one_inv_pow (hp_pos i).ne' hpi.ne k]

/-- **Extrema corollary `\label{cor:extrema}` (i), `IsGreatest` form**. -/
theorem isGreatest_integral_wordWaitTime_of_length {m : ℕ} {p : Fin m → ℝ}
    (hp_pos : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1) {i : Fin m} (hp_min : ∀ j, p i ≤ p j)
    (k : ℕ) :
    IsGreatest
      {x : ℝ | ∃ S : List (Fin m), S.length = k ∧
        x = ∫ ω, (wordWaitTime S ω : ℝ)
          ∂(iidMeasure (dieMeasure p (fun j ↦ (hp_pos j).le) hp1))}
      (∑ r ∈ Finset.Icc 1 k, (p i)⁻¹ ^ r) :=
  ⟨⟨List.replicate k i, List.length_replicate,
      (integral_wordWaitTime_replicate_eq hp_pos hp1 i k).symm⟩,
    fun _ ⟨_, hSk, hx⟩ ↦ hx ▸ integral_wordWaitTime_le_sum_inv_pow hp_pos hp1 hp_min hSk⟩

/-- **Extrema corollary `\label{cor:extrema}` (i), closed-form `IsGreatest`**. -/
theorem isGreatest_integral_wordWaitTime_of_length_eq_div {m : ℕ} {p : Fin m → ℝ}
    (hp_pos : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1) {i : Fin m} (hp_min : ∀ j, p i ≤ p j)
    (hpi : p i < 1) (k : ℕ) :
    IsGreatest
      {x : ℝ | ∃ S : List (Fin m), S.length = k ∧
        x = ∫ ω, (wordWaitTime S ω : ℝ)
          ∂(iidMeasure (dieMeasure p (fun j ↦ (hp_pos j).le) hp1))}
      ((1 - p i ^ k) / ((1 - p i) * p i ^ k)) := by
  rw [← sum_Icc_one_inv_pow (hp_pos i).ne' hpi.ne k]
  exact isGreatest_integral_wordWaitTime_of_length hp_pos hp1 hp_min k

/-- If face probabilities `p : Fin m → ℝ` are pairwise equal and sum to `1`, then `m ≠ 0` and
every face has probability `1 / m`. -/
theorem eq_one_div_of_const {m : ℕ} {p : Fin m → ℝ} (hp1 : ∑ i, p i = 1)
    (hp_const : ∀ i j, p i = p j) : m ≠ 0 ∧ ∀ i, p i = (1 : ℝ) / m := by
  by_cases hm : m = 0
  · subst hm; simp at hp1
  refine ⟨hm, fun i ↦ ?_⟩
  have hsum : ∑ j : Fin m, p j = (m : ℝ) * p i := by
    rw [Finset.sum_congr rfl (fun j _ ↦ hp_const j i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hp1] at hsum
  have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  exact eq_one_div_of_mul_eq_one_right hsum.symm

/-- Unbiased die formula stated directly for pairwise equal probabilities `p₁ = ⋯ = pₘ`. -/
theorem integral_wordWaitTime_dieMeasure_of_const {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hp_const : ∀ i j, p i = p j) (S : List (Fin m)) :
    ∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure (dieMeasure p hp0 hp1)) =
      ∑ R ∈ wordOverlaps S, (m : ℝ) ^ R.length := by
  obtain ⟨hm, hpeq⟩ := eq_one_div_of_const hp1 hp_const
  have : NeZero m := ⟨hm⟩
  have hp_fun : p = fun _ : Fin m ↦ (1 : ℝ) / m := funext hpeq
  subst hp_fun
  exact integral_wordWaitTime_unbiasedDie S

/-- **Extrema corollary `\label{cor:extrema}` (ii), lower bound**: on an unbiased `m`-faced die
(`1 < m`), every word `S` of length `k ≥ 1` has `E(S) ≥ m ^ k`. -/
theorem pow_card_le_integral_wordWaitTime_unbiased {m : ℕ} (hm : 1 < m) {k : ℕ} (hk : 1 ≤ k)
    {S : List (Fin m)} (hSk : S.length = k) :
    (m : ℝ) ^ k ≤ ∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure (dieMeasure
      (fun _ : Fin m ↦ (1 : ℝ) / m) (fun _ ↦ by positivity) (by
        have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [Finset.card_univ, hm']))) := by
  have hne : NeZero m := ⟨by omega⟩
  have hSne : S ≠ [] := List.ne_nil_of_length_pos (hSk ▸ hk)
  rw [integral_wordWaitTime_unbiasedDie S, ← hSk]
  exact Finset.single_le_sum (f := fun R : List (Fin m) ↦ (m : ℝ) ^ R.length)
    (fun R _ ↦ pow_nonneg (Nat.cast_nonneg m) R.length) (self_mem_wordOverlaps hSne)

/-- **Extrema corollary `\label{cor:extrema}` (ii), equality characterization**: on an unbiased
`m`-faced die (`1 < m`), a word `S` of length `k ≥ 1` attains `E(S) = m ^ k` if and only if
`wordOverlaps S = {S}`. -/
theorem integral_wordWaitTime_unbiased_eq_pow_iff {m : ℕ} (hm : 1 < m) {k : ℕ} (hk : 1 ≤ k)
    {S : List (Fin m)} (hSk : S.length = k) :
    (∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure (dieMeasure (fun _ : Fin m ↦ (1 : ℝ) / m)
        (fun _ ↦ by positivity) (by
          have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp [Finset.card_univ, hm'])))) =
      (m : ℝ) ^ k ↔ wordOverlaps S = {S} := by
  have hne : NeZero m := ⟨by omega⟩
  have hSne : S ≠ [] := List.ne_nil_of_length_pos (hSk ▸ hk)
  rw [integral_wordWaitTime_unbiasedDie S]
  constructor
  · intro heq
    rw [← hSk, ← Finset.add_sum_erase _ _ (self_mem_wordOverlaps hSne)] at heq
    have hzero : ∑ R ∈ (wordOverlaps S).erase S, (m : ℝ) ^ R.length = 0 := by linarith
    have herase : (wordOverlaps S).erase S = ∅ := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun R _ ↦ pow_nonneg (Nat.cast_nonneg m) R.length)]
        at hzero
      refine Finset.eq_empty_iff_forall_notMem.mpr fun R hR ↦ ?_
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      exact (pow_pos hm_pos R.length).ne' (hzero R hR)
    have hins := Finset.insert_erase (self_mem_wordOverlaps hSne)
    rw [herase, Finset.insert_empty] at hins
    exact hins.symm
  · intro hov
    rw [hov, Finset.sum_singleton, hSk]

/-- A word `[a]` of length `1` is non-self-overlapping. -/
theorem wordOverlaps_singleton {α : Type*} (a : α) : wordOverlaps [a] = {[a]} := by
  classical
  ext R
  simp only [mem_wordOverlaps_iff, isOverlap_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hRne, hpref, _⟩
    have hlen : R.length = 1 := by
      have h1 := List.length_pos_of_ne_nil hRne
      have h2 : R.length ≤ 1 := by simpa using hpref.length_le
      omega
    have htake : [a].take R.length = R := (List.prefix_iff_eq_take.mp hpref).symm
    rw [hlen] at htake
    exact htake.symm
  · rintro rfl; exact ⟨by simp, List.prefix_rfl, List.suffix_rfl⟩

/-- Any word consisting of two nonempty runs of distinct letters (`List.replicate r a ++
List.replicate s b` with `a ≠ b`, `1 ≤ r`, `1 ≤ s`) is non-self-overlapping. -/
theorem wordOverlaps_two_runs {α : Type*} {a b : α} (hab : a ≠ b) {r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) :
    wordOverlaps (List.replicate r a ++ List.replicate s b) =
      {List.replicate r a ++ List.replicate s b} := by
  classical
  let S := List.replicate r a ++ List.replicate s b
  have hS_len : S.length = r + s := by simp [S]
  have hSne : S ≠ [] := List.ne_nil_of_length_pos (by omega)
  ext R
  simp only [mem_wordOverlaps_iff, isOverlap_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hRne, hpref, hsuff⟩
    have hR_pos : 0 < R.length := List.length_pos_of_ne_nil hRne
    have hR_le : R.length ≤ S.length := hpref.length_le
    by_contra hne
    have htake : S.take R.length = R := (List.prefix_iff_eq_take.mp hpref).symm
    have hR_lt : R.length < r + s := lt_of_le_of_ne (hS_len ▸ hR_le) fun hlen ↦ by
      rw [hlen, ← hS_len, List.take_length] at htake
      exact hne htake.symm
    have hdrop : S.drop (S.length - R.length) = R := (List.suffix_iff_eq_drop.mp hsuff).symm
    by_cases hRs : R.length ≤ s
    · have h0_pref : R[0]'hR_pos = a := by
        calc R[0]'hR_pos = (S.take R.length)[0]'(by rw [htake]; exact hR_pos) := by
              simp [htake]
          _ = S[0]'(by omega) := List.getElem_take
          _ = a := by
            dsimp [S]
            rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have h0_suff : R[0]'hR_pos = b := by
        calc R[0]'hR_pos = (S.drop (S.length - R.length))[0]'(by rw [hdrop]; exact hR_pos) := by
              simp [hdrop]
          _ = S[S.length - R.length + 0]'(by omega) := List.getElem_drop
          _ = b := by
            dsimp [S]
            rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      exact hab (h0_pref.symm.trans h0_suff)
    · have hRs' : s < R.length := not_le.mp hRs
      let t := R.length - s
      have ht_R : t < R.length := by omega
      have ht_r : t < r := by omega
      have ht_pref : R[t]'ht_R = a := by
        calc R[t]'ht_R = (S.take R.length)[t]'(by rw [htake]; exact ht_R) := by
              simp [htake]
          _ = S[t]'(by omega) := List.getElem_take
          _ = a := by
            dsimp [S]
            rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have ht_suff : R[t]'ht_R = b := by
        calc R[t]'ht_R = (S.drop (S.length - R.length))[t]'(by rw [hdrop]; exact ht_R) := by
              simp [hdrop]
          _ = S[S.length - R.length + t]'(by omega) := List.getElem_drop
          _ = b := by
            dsimp [S]
            rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      exact hab (ht_pref.symm.trans ht_suff)
  · rintro rfl; exact ⟨hSne, List.prefix_rfl, List.suffix_rfl⟩

/-- Existence of a non-self-overlapping word of length `k ≥ 1` over `Fin m` for `1 < m`. -/
theorem exists_wordOverlaps_eq_singleton_of_pos {m : ℕ} (hm : 1 < m) {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : List (Fin m), S.length = k ∧ wordOverlaps S = {S} := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, hm⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact ⟨[a], rfl, wordOverlaps_singleton a⟩
  · exact ⟨List.replicate 1 a ++ List.replicate (k - 1) b, by simp; omega,
      wordOverlaps_two_runs hab le_rfl (by omega)⟩

/-- Attainment of the unbiased minimum `m ^ k` by any two-maximal-run word `a^r b^s`. -/
theorem integral_wordWaitTime_unbiased_two_runs {m : ℕ} (hm : 1 < m) {a b : Fin m}
    (hab : a ≠ b) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∫ ω, (wordWaitTime (List.replicate r a ++ List.replicate s b) ω : ℝ)
      ∂(iidMeasure (dieMeasure (fun _ : Fin m ↦ (1 : ℝ) / m) (fun _ ↦ by positivity) (by
        have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [Finset.card_univ, hm']))) = (m : ℝ) ^ (r + s) := by
  have hlen : (List.replicate r a ++ List.replicate s b).length = r + s := by simp
  exact (integral_wordWaitTime_unbiased_eq_pow_iff hm (by omega) hlen).mpr
    (wordOverlaps_two_runs hab hr hs)

/-- **Extrema corollary `\label{cor:extrema}` (ii), `IsLeast` form**: for `1 < m` and `1 ≤ k`,
the minimum expected waiting time over words of length `k` for an unbiased `m`-faced die is
`(m : ℝ) ^ k`. -/
theorem isLeast_integral_wordWaitTime_unbiased_of_length {m : ℕ} (hm : 1 < m) {k : ℕ}
    (hk : 1 ≤ k) :
    IsLeast
      {x : ℝ | ∃ S : List (Fin m), S.length = k ∧
        x = ∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure (dieMeasure
          (fun _ : Fin m ↦ (1 : ℝ) / m) (fun _ ↦ by positivity) (by
            have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            simp [Finset.card_univ, hm'])))}
      ((m : ℝ) ^ k) := by
  obtain ⟨S, hSk, hov⟩ := exists_wordOverlaps_eq_singleton_of_pos hm hk
  refine ⟨⟨S, hSk, ?_⟩, fun _ ⟨_, hTk, hx⟩ ↦ ?_⟩
  · exact ((integral_wordWaitTime_unbiased_eq_pow_iff hm hk hSk).mpr hov).symm
  · exact hx ▸ pow_card_le_integral_wordWaitTime_unbiased hm hk hTk

/-- **Biased counterexample remark** (lines 621–624), two-run words: for `m = 3`,
`p = ![1/2, 1/4, 1/4]`, and `k ≥ 2`, both `1^{k-1} 2` and `1^{k-1} 3` (0-indexed as
`0^{k-1} 1` and `0^{k-1} 2`) have expected waiting time `2 ^ (k + 1)`. -/
theorem integral_wordWaitTime_biased_two_runs {k : ℕ} (hk : 2 ≤ k) :
    let μ := dieMeasure (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ)
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
    ∫ ω, (wordWaitTime (List.replicate (k - 1) (0 : Fin 3) ++ [1]) ω : ℝ) ∂(iidMeasure μ) =
        (2 : ℝ) ^ (k + 1) ∧
      ∫ ω, (wordWaitTime (List.replicate (k - 1) (0 : Fin 3) ++ [2]) ω : ℝ) ∂(iidMeasure μ) =
        (2 : ℝ) ^ (k + 1) := by
  intro μ
  have hp_pos : ∀ a : Fin 3, 0 < (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) a := by
    intro a; fin_cases a <;> norm_num
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hov1 : wordOverlaps (List.replicate (k - 1) (0 : Fin 3) ++ [1]) =
      {List.replicate (k - 1) (0 : Fin 3) ++ [1]} := by
    simpa only [List.replicate_one] using
      wordOverlaps_two_runs h01 (by omega : 1 ≤ k - 1) (le_rfl : 1 ≤ 1)
  have hov2 : wordOverlaps (List.replicate (k - 1) (0 : Fin 3) ++ [2]) =
      {List.replicate (k - 1) (0 : Fin 3) ++ [2]} := by
    simpa only [List.replicate_one] using
      wordOverlaps_two_runs h02 (by omega : 1 ≤ k - 1) (le_rfl : 1 ≤ 1)
  have he1 : ∫ ω, (wordWaitTime (List.replicate (k - 1) (0 : Fin 3) ++ [1]) ω : ℝ)
      ∂(iidMeasure μ) = (2 : ℝ) ^ (k + 1) := by
    rw [integral_wordWaitTime_dieMeasure_of_wordOverlaps_eq_singleton _ _ _
      (fun a _ ↦ hp_pos a) hov1]
    simp only [wordProb_append, wordProb_replicate, wordProb_cons, wordProb_nil, mul_one,
      dieMeasure_real_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hk_eq : k + 1 = (k - 1) + 2 := by omega
    rw [mul_inv, ← inv_pow, hk_eq, pow_add]
    norm_num
  have he2 : ∫ ω, (wordWaitTime (List.replicate (k - 1) (0 : Fin 3) ++ [2]) ω : ℝ)
      ∂(iidMeasure μ) = (2 : ℝ) ^ (k + 1) := by
    rw [integral_wordWaitTime_dieMeasure_of_wordOverlaps_eq_singleton _ _ _
      (fun a _ ↦ hp_pos a) hov2]
    simp only [wordProb_append, wordProb_replicate, wordProb_cons, wordProb_nil, mul_one,
      dieMeasure_real_singleton, Matrix.cons_val_zero, Matrix.cons_val_two]
    have hk_eq : k + 1 = (k - 1) + 2 := by omega
    rw [mul_inv, ← inv_pow, hk_eq, pow_add]
    norm_num
  exact ⟨he1, he2⟩

/-- **Biased counterexample remark** (lines 621–624), single-run word: for `m = 3` and
`p = ![1/2, 1/4, 1/4]`, the run `1^k` (0-indexed as `0^k`) has expected waiting time
`2 ^ (k + 1) - 2`. -/
theorem integral_wordWaitTime_biased_single_run (k : ℕ) :
    ∫ ω, (wordWaitTime (List.replicate k (0 : Fin 3)) ω : ℝ)
      ∂(iidMeasure (dieMeasure (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ)
        (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num))) =
      (2 : ℝ) ^ (k + 1) - 2 := by
  have hp_pos : ∀ a : Fin 3, 0 < (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) a := by
    intro a; fin_cases a <;> norm_num
  rw [integral_wordWaitTime_replicate_eq_div hp_pos
    (by simp [Fin.sum_univ_three]; norm_num) (i := 0) (by simp; norm_num) k]
  simp only [Matrix.cons_val_zero, one_div, inv_pow]
  field_simp
  ring

/-- **Biased counterexample remark** (lines 621–624), strict inequality: for `k ≥ 2`, the
single-run word `1^k` has strictly smaller expected waiting time than the non-self-overlapping
words `1^{k-1} 2` and `1^{k-1} 3`. -/
theorem integral_wordWaitTime_biased_single_run_lt {k : ℕ} (hk : 2 ≤ k) :
    let μ := dieMeasure (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ)
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
    ∫ ω, (wordWaitTime (List.replicate k (0 : Fin 3)) ω : ℝ) ∂(iidMeasure μ) <
        ∫ ω, (wordWaitTime (List.replicate (k - 1) (0 : Fin 3) ++ [1]) ω : ℝ) ∂(iidMeasure μ) ∧
      ∫ ω, (wordWaitTime (List.replicate k (0 : Fin 3)) ω : ℝ) ∂(iidMeasure μ) <
        ∫ ω, (wordWaitTime (List.replicate (k - 1) (0 : Fin 3) ++ [2]) ω : ℝ) ∂(iidMeasure μ) := by
  intro μ
  have h1 := integral_wordWaitTime_biased_single_run k
  obtain ⟨h2, h3⟩ := integral_wordWaitTime_biased_two_runs hk
  change ∫ ω, (wordWaitTime (List.replicate k (0 : Fin 3)) ω : ℝ) ∂(iidMeasure μ) =
    (2 : ℝ) ^ (k + 1) - 2 at h1
  rw [h1, h2, h3]
  constructor <;> linarith

end CorollariesAndExamples

end CoinMoment
