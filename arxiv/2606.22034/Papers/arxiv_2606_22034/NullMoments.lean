module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Auditing
   Combinatorial Randomness from Finite Transcripts", arXiv:2606.22034 (v1),
   https://arxiv.org/abs/2606.22034v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22034.MarginalNonIdentifiability
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

/-!
# Null Moments, Exact Binomial and Hypergeometric Laws, and Serial Overlap Variance

This module formalizes Lemma 2 of Faruk Alpay and Levent Sarioglu, *"Auditing Combinatorial
Randomness from Finite Transcripts"* (`arXiv:2606.22034v1`), on canonical `PMF` draw laws,
`Measure.pi` transcripts, Mathlib's `ProbabilityTheory.binomial` and `ProbabilityTheory.variance`,
and TauCeti's `TauCeti.Probability.hypergeometricMeasure`, together with the exact null mean and
variance of the empirical consecutive serial overlap average, under standard Lean axioms.

## Main declarations

* `pairInclusionProb`, `pairMarginal_uniformDrawLaw`, `pairTranscriptCountNat`,
  `pairTranscriptCount`, `transcriptProb_card_filter_eq`,
  `transcriptProb_pairTranscriptCountNat_uniformDrawLaw`,
  `map_pairTranscriptCountNat_uniformDrawLaw`, `integral_pairTranscriptCount_uniformDrawLaw`,
  `variance_pairTranscriptCount_uniformDrawLaw`: Lemma 2, Part 1 (pair inclusion probability
  $p_2 = k(k - 1) / (m(m - 1))$, exact `ProbabilityTheory.binomial` pushforward law, mean $n p_2$,
  and `ProbabilityTheory.variance` $n p_2 (1 - p_2)$).
* `drawOverlapNat`, `drawOverlap`, `card_filter_drawOverlapNat_eq`,
  `prob_drawOverlapNat_uniformDrawLaw`, `map_drawOverlapNat_uniformDrawLaw`,
  `map_transcript_drawOverlapNat_uniformDrawLaw`, `serialOverlapMean`, `serialOverlapVar`,
  `integral_drawOverlap_uniformDrawLaw`, `variance_drawOverlap_uniformDrawLaw`,
  `integral_transcript_drawOverlap_uniformDrawLaw`,
  `variance_transcript_drawOverlap_uniformDrawLaw`: Lemma 2, Part 2 (exact
  `TauCeti.Probability.hypergeometricMeasure` pushforward laws, mean $k^2 / m$, and variance
  $k (k / m) (1 - k / m) (m - k) / (m - 1)$).
* `serialOverlapMeanTranscript`, `integral_serialOverlapMeanTranscript_uniformDrawLaw`,
  `variance_serialOverlapMeanTranscript_uniformDrawLaw`: exact null mean $k^2 / m$ and variance
  $\sigma_{\mathrm{ov}}^2 / (n + 1)$ of the empirical consecutive-overlap average.

## Source correspondence

* `main.tex` (`arXiv:2606.22034v1`): Section 3, Lemma 2
  (lines 280–300); Section 4, *Statistics* (line 326).
* Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2606_22034

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

private lemma memLp_two_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ) :
    MemLp f 2 μ := by
  let _ := Fintype.ofFinite α
  exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
    (∑ a : α, ‖f a‖) (Filter.Eventually.of_forall fun a ↦
      Finset.single_le_sum (fun b _ ↦ norm_nonneg (f b)) (Finset.mem_univ a))

private lemma nat_mul_sub_one_nonneg (n : ℕ) : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ k => push_cast; nlinarith

/-! ### 1. Lemma 2, Part 1: Pair inclusion probability and Binomial law of pair counts -/

/-- Per-draw inclusion probability $p_2 = \frac{k(k-1)}{m(m-1)}$ of an unordered pair $\{i, j\}$
($i \ne j$) under the exact uniform draw law $U$ on $\Omega_{m,k}$. -/
noncomputable def pairInclusionProb (m k : ℕ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1))

theorem pairInclusionProb_def (m k : ℕ) :
    pairInclusionProb m k = ((k : ℝ) * ((k : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) := by rfl

theorem pairInclusionProb_nonneg (m k : ℕ) : 0 ≤ pairInclusionProb m k :=
  div_nonneg (nat_mul_sub_one_nonneg k) (nat_mul_sub_one_nonneg m)

theorem pairInclusionProb_le_one {m k : ℕ} (hkm : k ≤ m) : pairInclusionProb m k ≤ 1 := by
  rw [pairInclusionProb_def]
  by_cases hm2 : 2 ≤ m
  · have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hm_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    rw [div_le_one hm_pos]
    cases k with
    | zero => simpa using hm_pos.le
    | succ k' =>
      have hk1 : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      exact mul_le_mul (Nat.cast_le.mpr hkm) (by linarith [Nat.cast_le (α := ℝ).mpr hkm])
        hk1 (Nat.cast_nonneg m)
  · have hden : (m : ℝ) * ((m : ℝ) - 1) = 0 := by
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> norm_num
    rw [hden, div_zero]; norm_num

theorem pairInclusionProb_mem_Icc {m k : ℕ} (hkm : k ≤ m) :
    pairInclusionProb m k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pairInclusionProb_nonneg m k, pairInclusionProb_le_one hkm⟩

private lemma choose_mul_pair_eq {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) :
    m * (m - 1) * Nat.choose (m - 2) (k - 2) = k * (k - 1) * Nat.choose m k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have h1 : (m' + 1) * Nat.choose m' k' = (k' + 1) * Nat.choose (m' + 1) (k' + 1) := by
    have := Nat.add_one_mul_choose_eq m' k'; linarith
  have h2 : (m' + 2) * Nat.choose (m' + 1) (k' + 1) = (k' + 2) * Nat.choose (m' + 2) (k' + 2) := by
    have := Nat.add_one_mul_choose_eq (m' + 1) (k' + 1); linarith
  simp only [Nat.add_sub_cancel, show m' + 2 - 1 = m' + 1 by omega,
    show k' + 2 - 1 = k' + 1 by omega]
  calc (m' + 2) * (m' + 1) * Nat.choose m' k'
      = (m' + 2) * ((m' + 1) * Nat.choose m' k') := by ring
    _ = (k' + 1) * ((m' + 2) * Nat.choose (m' + 1) (k' + 1)) := by rw [h1]; ring
    _ = (k' + 2) * (k' + 1) * Nat.choose (m' + 2) (k' + 2) := by rw [h2]; ring

/-- Per-draw pair inclusion probability under the uniform draw law $U$: for distinct labels
$i \ne j$ in $\mathrm{Fin}\, m$ and $k \le m$,
$\Pr_U(i \in X \wedge j \in X) = \frac{k(k-1)}{m(m-1)}$. -/
@[simp, grind =]
theorem pairMarginal_uniformDrawLaw {m k : ℕ} (hkm : k ≤ m) {i j : Fin m} (hij : i ≠ j) :
    pairMarginal (uniformDrawLaw m k hkm) i j = pairInclusionProb m k := by
  have hm2 : 2 ≤ m := by
    have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    omega
  rw [pairMarginal_eq_sum_ite, ← Finset.sum_filter, pairInclusionProb_def]
  simp only [uniformDrawLaw_apply_toReal, Finset.sum_const, nsmul_eq_mul]
  by_cases hk : 2 ≤ k
  · rw [card_pairDraws hk hij]
    have hchoose_ne : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hden_ne : (m : ℝ) * ((m : ℝ) - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    have hnat : ((m * (m - 1) * Nat.choose (m - 2) (k - 2) : ℕ) : ℝ) =
        ((k * (k - 1) * Nat.choose m k : ℕ) : ℝ) := by
      exact_mod_cast choose_mul_pair_eq hk hkm
    push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ k)] at hnat
    rw [← div_eq_mul_inv, div_eq_div_iff hchoose_ne hden_ne]; linarith
  · have hfilt : (Finset.univ.filter (fun S : DrawSpace m k ↦ i ∈ S.1 ∧ j ∈ S.1)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S _ ⟨hi, hj⟩
      have hsub : ({i, j} : Finset (Fin m)) ⊆ S.1 := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hi
        · rwa [Finset.mem_singleton.mp hx]
      have h2 : 2 ≤ S.1.card := by simpa [Finset.card_pair hij] using Finset.card_le_card hsub
      omega
    have hk0 : (k : ℝ) * ((k : ℝ) - 1) = 0 := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> norm_num
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_mul, hk0, zero_div]

/-- Natural-number co-occurrence count $C_{i,j}(\omega) = \#\{t : i \in \omega_t \wedge
j \in \omega_t\}$ across an $n$-draw transcript $\omega \in \Omega_{m,k}^n$. -/
def pairTranscriptCountNat {m k n : ℕ} (i j : Fin m) (ω : Transcript m k n) : ℕ :=
  (Finset.univ.filter (fun t : Fin n ↦ i ∈ (ω t).1 ∧ j ∈ (ω t).1)).card

theorem pairTranscriptCountNat_def {m k n : ℕ} (i j : Fin m) (ω : Transcript m k n) :
    pairTranscriptCountNat i j ω =
      (Finset.univ.filter (fun t : Fin n ↦ i ∈ (ω t).1 ∧ j ∈ (ω t).1)).card := by rfl

/-- Real-valued co-occurrence count $C_{i,j}(\omega) = \sum_{t=0}^{n-1} x_i(\omega_t) x_j(\omega_t)$
across an $n$-draw transcript $\omega \in \Omega_{m,k}^n$. -/
def pairTranscriptCount {m k n : ℕ} (i j : Fin m) (ω : Transcript m k n) : ℝ :=
  ∑ t : Fin n, incidenceVec (ω t) i * incidenceVec (ω t) j

theorem pairTranscriptCount_def {m k n : ℕ} (i j : Fin m) (ω : Transcript m k n) :
    pairTranscriptCount i j ω =
      ∑ t : Fin n, incidenceVec (ω t) i * incidenceVec (ω t) j := by rfl

/-- `pairTranscriptCount` is the real coercion of `pairTranscriptCountNat`. -/
theorem pairTranscriptCount_eq_cast {m k n : ℕ} (i j : Fin m) (ω : Transcript m k n) :
    pairTranscriptCount i j ω = (pairTranscriptCountNat i j ω : ℝ) := by
  rw [pairTranscriptCount_def, pairTranscriptCountNat_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [incidenceVec_def, incidenceVec_def]
    by_cases hi : i ∈ (ω t).1 <;> by_cases hj : j ∈ (ω t).1 <;> simp [hi, hj]

/-- Exact Binomial point probability of the transcript count of any draw predicate $f$ under
`transcriptMeasure P n`. -/
theorem transcriptProb_card_filter_eq {m k n : ℕ} (P : PMF (DrawSpace m k))
    (f : DrawSpace m k → Prop) [DecidablePred f] (r : ℕ) :
    (transcriptMeasure P n).real
        {ω : Transcript m k n | (Finset.univ.filter (fun t : Fin n ↦ f (ω t))).card = r} =
      (Nat.choose n r : ℝ) * (P.toMeasure.real {S | f S}) ^ r *
        (1 - P.toMeasure.real {S | f S}) ^ (n - r) := by
  classical
  let p := P.toMeasure.real {S | f S}
  have hp_eq : p = ∑ S : DrawSpace m k, if f S then (P S).toReal else 0 := by
    rw [show p = P.toMeasure.real {S | f S} from rfl, pmf_toMeasure_real_eq_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ ↦ by by_cases h : f S <;> simp [h]
  have h1p_eq : 1 - p = ∑ S : DrawSpace m k, if f S then 0 else (P S).toReal := by
    rw [hp_eq, ← sum_pmf_toReal P, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
  have hfiber : ∀ A : Finset (Fin n),
      (∑ ω : Transcript m k n, if Finset.univ.filter (fun t ↦ f (ω t)) = A then
          ∏ i : Fin n, (P (ω i)).toReal else 0) = p ^ A.card * (1 - p) ^ (n - A.card) := fun A ↦ by
    let w : Fin n → DrawSpace m k → ℝ := fun t S ↦
      if t ∈ A then (if f S then (P S).toReal else 0) else (if f S then 0 else (P S).toReal)
    have hprod_w : ∀ ω : Transcript m k n,
        (if Finset.univ.filter (fun t ↦ f (ω t)) = A then
          ∏ i : Fin n, (P (ω i)).toReal else 0) = ∏ t : Fin n, w t (ω t) := fun ω ↦ by
      by_cases hA : Finset.univ.filter (fun t ↦ f (ω t)) = A
      · simp only [hA, ↓reduceIte]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have ht : t ∈ A ↔ f (ω t) := by rw [← hA]; simp
        by_cases hft : f (ω t)
        · simp [w, ht.mpr hft, hft]
        · have htA : t ∉ A := fun h ↦ hft (ht.mp h)
          simp [w, htA, hft]
      · simp only [hA, ↓reduceIte]
        have hex : ∃ t : Fin n, w t (ω t) = 0 := by
          by_contra hno; push Not at hno; apply hA; ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hwt := hno t
          by_cases htA : t ∈ A <;> by_cases hft : f (ω t) <;> simp [w, htA, hft] at hwt ⊢
        rcases hex with ⟨t₀, ht₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ t₀) ht₀).symm
    simp_rw [hprod_w]; rw [← Fintype.prod_sum]
    have hsum_w : ∀ t : Fin n, (∑ S : DrawSpace m k, w t S) = if t ∈ A then p else 1 - p :=
      fun t ↦ by
        by_cases htA : t ∈ A
        · simp only [w, htA, ↓reduceIte, hp_eq]
        · simp only [w, htA, ↓reduceIte, h1p_eq]
    simp_rw [hsum_w]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    have hcompl : (Finset.univ.filter (fun x : Fin n ↦ x ∉ A)).card = n - A.card := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := (· ∈ A))
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hadd
      omega
    rw [hcompl]
  rw [transcriptMeasure_real_eq_sum, Finset.sum_filter]
  trans (∑ ω : Transcript m k n, ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      if Finset.univ.filter (fun t ↦ f (ω t)) = A then ∏ i : Fin n, (P (ω i)).toReal else 0)
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hcard : (Finset.univ.filter (fun t : Fin n ↦ f (ω t))).card = r
    · simp only [Set.mem_ofPred_eq, hcard, ↓reduceIte]
      have hB : Finset.univ.filter (fun t : Fin n ↦ f (ω t)) ∈
          (Finset.univ : Finset (Fin n)).powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      rw [Finset.sum_eq_single (Finset.univ.filter (fun t : Fin n ↦ f (ω t)))
        (fun A _ hAB ↦ by simp [Ne.symm hAB]) (fun h ↦ absurd hB h)]; simp
    · simp only [Set.mem_ofPred_eq, hcard, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun A hA ↦ by
        have hAcard := (Finset.mem_powersetCard.mp hA).2
        split_ifs with h
        · exact absurd (h ▸ hAcard) hcard
        · rfl
  rw [Finset.sum_comm]
  have hsum_A : (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      ∑ ω : Transcript m k n, if Finset.univ.filter (fun t ↦ f (ω t)) = A then
          ∏ i : Fin n, (P (ω i)).toReal else 0) =
      ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, p ^ r * (1 - p) ^ (n - r) :=
    Finset.sum_congr rfl fun A hA ↦ by rw [hfiber A, (Finset.mem_powersetCard.mp hA).2]
  rw [hsum_A, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

/-- Pointwise Binomial probability mass function for `pairTranscriptCountNat i j` under
`transcriptMeasure (uniformDrawLaw m k hkm) n`. -/
theorem transcriptProb_pairTranscriptCountNat_uniformDrawLaw {m k n : ℕ} (hkm : k ≤ m)
    {i j : Fin m} (hij : i ≠ j) (r : ℕ) :
    (transcriptMeasure (uniformDrawLaw m k hkm) n).real
        {ω : Transcript m k n | pairTranscriptCountNat i j ω = r} =
      (Nat.choose n r : ℝ) * (pairInclusionProb m k) ^ r *
        (1 - pairInclusionProb m k) ^ (n - r) := by
  have hprob : (uniformDrawLaw m k hkm).toMeasure.real {S : DrawSpace m k | i ∈ S.1 ∧ j ∈ S.1} =
      pairInclusionProb m k := by
    classical
    rw [← pairMarginal_uniformDrawLaw hkm hij, pairMarginal_eq_sum_ite, pmf_toMeasure_real_eq_sum,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ ↦ by by_cases h : i ∈ S.1 ∧ j ∈ S.1 <;> simp [h]
  simpa [pairTranscriptCountNat_def, hprob] using
    transcriptProb_card_filter_eq (uniformDrawLaw m k hkm) (n := n)
      (fun S : DrawSpace m k ↦ i ∈ S.1 ∧ j ∈ S.1) r

/-- Exact canonical Binomial pushforward law for `pairTranscriptCountNat i j` ($i \ne j$) under
`transcriptMeasure (uniformDrawLaw m k hkm) n`. -/
theorem map_pairTranscriptCountNat_uniformDrawLaw {m k n : ℕ} (hkm : k ≤ m)
    {i j : Fin m} (hij : i ≠ j) :
    (transcriptMeasure (uniformDrawLaw m k hkm) n).map (pairTranscriptCountNat i j) =
      ProbabilityTheory.binomial n ⟨pairInclusionProb m k, pairInclusionProb_mem_Icc hkm⟩ := by
  refine Measure.ext_of_singleton fun r ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton r),
    ProbabilityTheory.binomial_singleton, ← ofReal_measureReal (measure_ne_top _ _)]
  exact congrArg ENNReal.ofReal
    (transcriptProb_pairTranscriptCountNat_uniformDrawLaw hkm hij r)

/-- Exact expectation $\mathbb{E}_{U^n}[C_{i,j}] = n p_2$ for $i \ne j$. -/
theorem integral_pairTranscriptCount_uniformDrawLaw {m k n : ℕ} (hkm : k ≤ m)
    {i j : Fin m} (hij : i ≠ j) :
    ∫ ω, pairTranscriptCount i j ω ∂(transcriptMeasure (uniformDrawLaw m k hkm) n) =
      (n : ℝ) * pairInclusionProb m k := by
  simp_rw [pairTranscriptCount_def]
  rw [integral_transcriptMeasure_sum]
  have hterm : ∀ t : Fin n,
      (∫ ω, incidenceVec (ω t) i * incidenceVec (ω t) j
          ∂(transcriptMeasure (uniformDrawLaw m k hkm) n)) = pairInclusionProb m k := fun t ↦ by
    rw [integral_transcriptMeasure_eval (uniformDrawLaw m k hkm) t
      (fun S ↦ incidenceVec S i * incidenceVec S j), ← pairMarginal_def,
      pairMarginal_uniformDrawLaw hkm hij]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact variance $\mathrm{Var}_{U^n}(C_{i,j}) = n p_2 (1 - p_2)$ for $i \ne j$. -/
theorem variance_pairTranscriptCount_uniformDrawLaw {m k n : ℕ} (hkm : k ≤ m)
    {i j : Fin m} (hij : i ≠ j) :
    variance (pairTranscriptCount (n := n) i j)
        (transcriptMeasure (uniformDrawLaw m k hkm) n) =
      (n : ℝ) * pairInclusionProb m k * (1 - pairInclusionProb m k) := by
  let g : DrawSpace m k → ℝ := fun S ↦ incidenceVec S i * incidenceVec S j
  have hfun : pairTranscriptCount (n := n) i j =
      ∑ t : Fin n, fun ω : Transcript m k n ↦ g (ω t) := by
    ext ω; simp [pairTranscriptCount_def, g]
  have hg2 : g ^ 2 = g := by
    ext S; dsimp [g]
    calc (incidenceVec S i * incidenceVec S j) ^ 2
        = (incidenceVec S i * incidenceVec S i) * (incidenceVec S j * incidenceVec S j) := by ring
      _ = incidenceVec S i * incidenceVec S j := by simp
  have hmean : ∫ S, g S ∂(uniformDrawLaw m k hkm).toMeasure = pairInclusionProb m k := by
    rw [← pairMarginal_def, pairMarginal_uniformDrawLaw hkm hij]
  have hvar1 : variance g (uniformDrawLaw m k hkm).toMeasure =
      pairInclusionProb m k * (1 - pairInclusionProb m k) := by
    rw [variance_eq_sub (memLp_two_of_finite g), hg2, hmean]; ring
  rw [hfun, transcriptMeasure_def,
    ProbabilityTheory.variance_sum_pi (fun _ : Fin n ↦ memLp_two_of_finite g)]
  simp only [hvar1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ### 2. Lemma 2, Part 2: Hypergeometric law and moments of consecutive serial overlap -/

/-- Natural-number overlap $|S \cap T|$ between two draws $S, T \in \Omega_{m,k}$. -/
def drawOverlapNat {m k : ℕ} (S T : DrawSpace m k) : ℕ :=
  (S.1 ∩ T.1).card

theorem drawOverlapNat_def {m k : ℕ} (S T : DrawSpace m k) :
    drawOverlapNat S T = (S.1 ∩ T.1).card := by rfl

/-- Real-valued overlap $|S \cap T|$ between two draws $S, T \in \Omega_{m,k}$. -/
def drawOverlap {m k : ℕ} (S T : DrawSpace m k) : ℝ :=
  ((S.1 ∩ T.1).card : ℝ)

theorem drawOverlap_def {m k : ℕ} (S T : DrawSpace m k) :
    drawOverlap S T = ((S.1 ∩ T.1).card : ℝ) := by rfl

theorem drawOverlap_eq_cast {m k : ℕ} (S T : DrawSpace m k) :
    drawOverlap S T = (drawOverlapNat S T : ℝ) := by rfl

theorem drawOverlap_comm {m k : ℕ} (S T : DrawSpace m k) :
    drawOverlap S T = drawOverlap T S := by
  simp only [drawOverlap_def, Finset.inter_comm]

theorem drawOverlap_eq_sum_mem_incidenceVec {m k : ℕ} (S T : DrawSpace m k) :
    drawOverlap S T = ∑ i ∈ T.1, incidenceVec S i := by
  simp only [drawOverlap_def, incidenceVec_def, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_comm]

theorem drawOverlap_eq_sum_mul_incidenceVec {m k : ℕ} (S T : DrawSpace m k) :
    drawOverlap S T = ∑ i : Fin m, incidenceVec S i * incidenceVec T i := by
  rw [drawOverlap_eq_sum_mem_incidenceVec, ← Finset.sum_subset (Finset.subset_univ T.1)]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [incidenceVec_def, hi]
  · exact fun i _ hi ↦ by simp [incidenceVec_def, hi]

/-- Exact count $\#\{S \in \Omega_{m,k} : |S \cap S_0| = r\} = \binom{k}{r}\binom{m-k}{k-r}$. -/
theorem card_filter_drawOverlapNat_eq {m k : ℕ} (S₀ : DrawSpace m k) (r : ℕ) :
    (Finset.univ.filter (fun S : DrawSpace m k ↦ drawOverlapNat S S₀ = r)).card =
      Nat.choose k r * Nat.choose (m - k) (k - r) := by
  by_cases hrk : r ≤ k
  · let P := (S₀.1.powersetCard r) ×ˢ ((Finset.univ \ S₀.1).powersetCard (k - r))
    have hPcard : P.card = Nat.choose k r * Nat.choose (m - k) (k - r) := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, S₀.2,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, S₀.2]
    rw [← hPcard]
    refine Finset.card_bij (fun S _ ↦ (S.1 ∩ S₀.1, S.1 \ S₀.1)) ?_ ?_ ?_
    · intro S hS
      have hS' : (S.1 ∩ S₀.1).card = r := (Finset.mem_filter.mp hS).2
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hS'⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _)
          (Finset.Subset.refl _), ?_⟩⟩
      dsimp only
      have hadd := Finset.card_sdiff_add_card_inter S.1 S₀.1
      rw [S.2, hS'] at hadd; omega
    · intro S₁ _ S₂ _ hpair
      rw [Prod.mk.injEq] at hpair; ext x
      by_cases hx : x ∈ S₀.1
      · simpa [hx] using congrArg (x ∈ ·) hpair.1
      · simpa [hx] using congrArg (x ∈ ·) hpair.2
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
      rcases hAB with ⟨⟨hAS₀, hAcard⟩, ⟨hBcompl, hBcard⟩⟩
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
        (Finset.mem_sdiff.mp (hBcompl hxB)).2 (hAS₀ hxA)
      have hcardAB : (A ∪ B).card = k := by
        rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]; omega
      have hinter : (A ∪ B) ∩ S₀.1 = A := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim id fun hxB ↦
          absurd hxS (Finset.mem_sdiff.mp (hBcompl hxB)).2, fun hx ↦ ⟨Or.inl hx, hAS₀ hx⟩⟩
      have hsdiff : (A ∪ B) \ S₀.1 = B := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim (fun hxA ↦ absurd (hAS₀ hxA) hxS) id,
          fun hxB ↦ ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBcompl hxB)).2⟩⟩
      refine ⟨⟨A ∪ B, hcardAB⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [drawOverlapNat_def, hinter, hAcard]⟩, by simp [hinter, hsdiff]⟩
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hrk), zero_mul, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro S _
    have hle : (S.1 ∩ S₀.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq S.2
    rw [drawOverlapNat_def]; omega

/-- Pointwise hypergeometric probability mass function for `drawOverlapNat S S₀` under $U$. -/
theorem prob_drawOverlapNat_uniformDrawLaw {m k : ℕ} (hkm : k ≤ m) (S₀ : DrawSpace m k) (r : ℕ) :
    (uniformDrawLaw m k hkm).toMeasure.real {S : DrawSpace m k | drawOverlapNat S S₀ = r} =
      ((Nat.choose k r * Nat.choose (m - k) (k - r) : ℕ) : ℝ) / (Nat.choose m k : ℝ) := by
  classical
  rw [pmf_toMeasure_real_eq_sum, Finset.sum_filter, ← card_filter_drawOverlapNat_eq S₀ r,
    Finset.card_filter, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun S _ ↦ by by_cases h : drawOverlapNat S S₀ = r <;> simp [h]

/-- Exact canonical hypergeometric pushforward law for overlap with a fixed draw $S_0$. -/
theorem map_drawOverlapNat_uniformDrawLaw {m k : ℕ} (hkm : k ≤ m) (S₀ : DrawSpace m k) :
    (uniformDrawLaw m k hkm).toMeasure.map (fun S ↦ drawOverlapNat S S₀) =
      TauCeti.Probability.hypergeometricMeasure m k k := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure m k k) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hkm hkm
  refine Measure.ext_of_singleton fun r ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton r),
    ← ofReal_measureReal (measure_ne_top _ _),
    ← ofReal_measureReal (measure_ne_top (TauCeti.Probability.hypergeometricMeasure m k k) {r})]
  congr 1
  rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hkm r]
  change (uniformDrawLaw m k hkm).toMeasure.real {S : DrawSpace m k | drawOverlapNat S S₀ = r} = _
  rw [prob_drawOverlapNat_uniformDrawLaw hkm S₀ r]
  by_cases hrk : r ≤ k
  · simp [hrk]
  · simp [hrk, Nat.choose_eq_zero_of_lt (not_le.mp hrk)]

/-- Exact canonical hypergeometric pushforward law for overlap of distinct draws $t_1 \ne t_2$
in a transcript $\omega \sim U^n$. -/
theorem map_transcript_drawOverlapNat_uniformDrawLaw {m k n : ℕ} (hkm : k ≤ m)
    {t₁ t₂ : Fin n} (hne : t₁ ≠ t₂) :
    (transcriptMeasure (uniformDrawLaw m k hkm) n).map
        (fun ω : Transcript m k n ↦ drawOverlapNat (ω t₂) (ω t₁)) =
      TauCeti.Probability.hypergeometricMeasure m k k := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure m k k) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hkm hkm
  let U := uniformDrawLaw m k hkm
  refine Measure.ext_of_singleton fun r ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton r),
    ← ofReal_measureReal (measure_ne_top _ _),
    ← ofReal_measureReal (measure_ne_top (TauCeti.Probability.hypergeometricMeasure m k k) {r})]
  congr 1
  let E : Set (Transcript m k n) := {ω | drawOverlapNat (ω t₂) (ω t₁) = r}
  change (transcriptMeasure U n).real E = _
  have hE : (transcriptMeasure U n).real E =
      ∫ ω, (if drawOverlapNat (ω t₂) (ω t₁) = r then (1 : ℝ) else 0) ∂(transcriptMeasure U n) := by
    rw [← mul_one ((transcriptMeasure U n).real E), ← smul_eq_mul, ← setIntegral_const,
      ← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet E)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      by_cases h : drawOverlapNat (ω t₂) (ω t₁) = r <;> simp [E, h])
  rw [hE, integral_transcriptMeasure_pair_eval_of_ne U hne
    (fun S₁ S₂ ↦ if drawOverlapNat S₂ S₁ = r then (1 : ℝ) else 0)]
  have hinner : ∀ S₁ : DrawSpace m k,
      (∫ S₂, (if drawOverlapNat S₂ S₁ = r then (1 : ℝ) else 0) ∂U.toMeasure) =
        (TauCeti.Probability.hypergeometricMeasure m k k).real {r} := fun S₁ ↦ by
    have hset : (∫ S₂, (if drawOverlapNat S₂ S₁ = r then (1 : ℝ) else 0) ∂U.toMeasure) =
        U.toMeasure.real {S₂ : DrawSpace m k | drawOverlapNat S₂ S₁ = r} := by
      rw [← mul_one (U.toMeasure.real _), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun S₂ ↦ by
        by_cases h : drawOverlapNat S₂ S₁ = r <;> simp [h])
    rw [hset, ← map_drawOverlapNat_uniformDrawLaw hkm S₁, Measure.real, Measure.real,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton r)]
    rfl
  simp_rw [hinner]; simp

/-- Null expectation $\frac{k^2}{m}$ of the consecutive serial overlap $|X_t \cap X_{t-1}|$. -/
noncomputable def serialOverlapMean (m k : ℕ) : ℝ :=
  (k : ℝ) ^ 2 / (m : ℝ)

theorem serialOverlapMean_def (m k : ℕ) :
    serialOverlapMean m k = (k : ℝ) ^ 2 / (m : ℝ) := by rfl

/-- Null variance $k \frac{k}{m}(1 - \frac{k}{m})\frac{m - k}{m - 1}$ of the consecutive serial
overlap $|X_t \cap X_{t-1}|$. -/
noncomputable def serialOverlapVar (m k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / (m : ℝ)) * (((m : ℝ) - (k : ℝ)) / ((m : ℝ) - 1))

theorem serialOverlapVar_def (m k : ℕ) :
    serialOverlapVar m k =
      (k : ℝ) * ((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / (m : ℝ)) *
        (((m : ℝ) - (k : ℝ)) / ((m : ℝ) - 1)) := by rfl

private lemma integral_cast_of_map_hypergeometric {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ : Measure α} {X : α → ℕ} {m k : ℕ}
    (hm : 0 < m) (hkm : k ≤ m)
    (hmap : μ.map X = TauCeti.Probability.hypergeometricMeasure m k k) :
    ∫ a, (X a : ℝ) ∂μ = serialOverlapMean m k := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcast : μ.map (fun a ↦ (X a : ℝ)) =
      (TauCeti.Probability.hypergeometricMeasure m k k).map (Nat.cast : ℕ → ℝ) := by
    rw [← hmap, Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  have hint := integral_map (μ := μ) (φ := fun a ↦ (X a : ℝ)) (f := id)
    Measurable.of_discrete.aemeasurable aestronglyMeasurable_id
  dsimp only [id] at hint
  rw [hcast, TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hkm hkm] at hint
  rw [← hint, serialOverlapMean_def]
  field_simp [hm_ne]

private lemma variance_cast_of_map_hypergeometric {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ : Measure α} {X : α → ℕ} {m k : ℕ}
    (hm2 : 2 ≤ m) (hkm : k ≤ m)
    (hmap : μ.map X = TauCeti.Probability.hypergeometricMeasure m k k) :
    variance (fun a ↦ (X a : ℝ)) μ = serialOverlapVar m k := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
  have hcast : μ.map (fun a ↦ (X a : ℝ)) =
      (TauCeti.Probability.hypergeometricMeasure m k k).map (Nat.cast : ℕ → ℝ) := by
    rw [← hmap, Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  have hvar := TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure hkm hkm
  rw [← hcast, ProbabilityTheory.variance_id_map Measurable.of_discrete.aemeasurable] at hvar
  trans (((k : ℝ) ^ 2 * ((m : ℝ) - (k : ℝ)) ^ 2) / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)))
  · rw [hvar]; field_simp [hm0, hm1]
  · rw [serialOverlapVar_def]; field_simp [hm0, hm1]

/-- Exact expectation of `drawOverlap S S₀` under `uniformDrawLaw m k hkm` ($0 < m$, $k \le m$). -/
theorem integral_drawOverlap_uniformDrawLaw {m k : ℕ} (hm : 0 < m) (hkm : k ≤ m)
    (S₀ : DrawSpace m k) :
    ∫ S, drawOverlap S S₀ ∂(uniformDrawLaw m k hkm).toMeasure = serialOverlapMean m k :=
  integral_cast_of_map_hypergeometric hm hkm (map_drawOverlapNat_uniformDrawLaw hkm S₀)

/-- Exact variance of `drawOverlap S S₀` under `uniformDrawLaw m k hkm` ($2 \le m$, $k \le m$). -/
theorem variance_drawOverlap_uniformDrawLaw {m k : ℕ} (hm2 : 2 ≤ m) (hkm : k ≤ m)
    (S₀ : DrawSpace m k) :
    variance (fun S ↦ drawOverlap S S₀) (uniformDrawLaw m k hkm).toMeasure =
      serialOverlapVar m k :=
  variance_cast_of_map_hypergeometric hm2 hkm (map_drawOverlapNat_uniformDrawLaw hkm S₀)

/-- Exact expectation of `drawOverlap (ω t₂) (ω t₁)` ($t_1 \ne t_2$) under $U^n$
($0 < m$, $k \le m$). -/
theorem integral_transcript_drawOverlap_uniformDrawLaw {m k n : ℕ} (hm : 0 < m) (hkm : k ≤ m)
    {t₁ t₂ : Fin n} (hne : t₁ ≠ t₂) :
    ∫ ω, drawOverlap (ω t₂) (ω t₁) ∂(transcriptMeasure (uniformDrawLaw m k hkm) n) =
      serialOverlapMean m k :=
  integral_cast_of_map_hypergeometric hm hkm (map_transcript_drawOverlapNat_uniformDrawLaw hkm hne)

/-- Exact variance of `drawOverlap (ω t₂) (ω t₁)` ($t_1 \ne t_2$) under $U^n$
($2 \le m$, $k \le m$). -/
theorem variance_transcript_drawOverlap_uniformDrawLaw {m k n : ℕ} (hm2 : 2 ≤ m) (hkm : k ≤ m)
    {t₁ t₂ : Fin n} (hne : t₁ ≠ t₂) :
    variance (fun ω : Transcript m k n ↦ drawOverlap (ω t₂) (ω t₁))
        (transcriptMeasure (uniformDrawLaw m k hkm) n) =
      serialOverlapVar m k :=
  variance_cast_of_map_hypergeometric hm2 hkm (map_transcript_drawOverlapNat_uniformDrawLaw hkm hne)

/-! ### 3. Consecutive serial overlap transcript average: exact null mean and variance -/

/-- Empirical mean of consecutive serial overlaps
$\frac{1}{n + 1} \sum_{t=0}^n |\omega_{t+1} \cap \omega_t|$ across an $(n + 2)$-draw transcript. -/
noncomputable def serialOverlapMeanTranscript {m k n : ℕ} (ω : Transcript m k (n + 2)) : ℝ :=
  ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (n + 1), drawOverlap (ω t.succ) (ω t.castSucc)

theorem serialOverlapMeanTranscript_def {m k n : ℕ} (ω : Transcript m k (n + 2)) :
    serialOverlapMeanTranscript ω =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (n + 1), drawOverlap (ω t.succ) (ω t.castSucc) := by rfl

/-- Under $U^{n+2}$ ($0 < m$, $k \le m$), `serialOverlapMeanTranscript` has expectation
`serialOverlapMean m k = k^2 / m`. -/
theorem integral_serialOverlapMeanTranscript_uniformDrawLaw {m k n : ℕ}
    (hm : 0 < m) (hkm : k ≤ m) :
    ∫ ω, serialOverlapMeanTranscript ω ∂(transcriptMeasure (uniformDrawLaw m k hkm) (n + 2)) =
      serialOverlapMean m k := by
  simp_rw [serialOverlapMeanTranscript_def]
  rw [integral_const_mul, integral_transcriptMeasure_sum]
  have hterm : ∀ t : Fin (n + 1),
      (∫ ω, drawOverlap (ω t.succ) (ω t.castSucc)
          ∂(transcriptMeasure (uniformDrawLaw m k hkm) (n + 2))) =
        serialOverlapMean m k := fun _ ↦
    integral_transcript_drawOverlap_uniformDrawLaw hm hkm Fin.castSucc_lt_succ.ne
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn1, one_mul]

private lemma integral_transcriptMeasure_mul4_eval_of_ne {m k n : ℕ} (P : PMF (DrawSpace m k))
    {t₁ t₂ t₃ t₄ : Fin n}
    (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₁₄ : t₁ ≠ t₄)
    (h₂₃ : t₂ ≠ t₃) (h₂₄ : t₂ ≠ t₄) (h₃₄ : t₃ ≠ t₄)
    (g₁ g₂ g₃ g₄ : DrawSpace m k → ℝ) :
    ∫ ω, g₁ (ω t₁) * g₂ (ω t₂) * g₃ (ω t₃) * g₄ (ω t₄) ∂(transcriptMeasure P n) =
      (∫ S, g₁ S ∂P.toMeasure) * (∫ S, g₂ S ∂P.toMeasure) *
        (∫ S, g₃ S ∂P.toMeasure) * (∫ S, g₄ S ∂P.toMeasure) := by
  let f : Fin n → DrawSpace m k → ℝ := fun t S ↦
    if t = t₁ then g₁ S else if t = t₂ then g₂ S else if t = t₃ then g₃ S
    else if t = t₄ then g₄ S else 1
  have ht₂ : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨h₁₂.symm, Finset.mem_univ t₂⟩
  have ht₃ : t₃ ∈ (Finset.univ.erase t₁).erase t₂ :=
    Finset.mem_erase.mpr ⟨h₂₃.symm, Finset.mem_erase.mpr ⟨h₁₃.symm, Finset.mem_univ t₃⟩⟩
  have ht₄ : t₄ ∈ ((Finset.univ.erase t₁).erase t₂).erase t₃ :=
    Finset.mem_erase.mpr ⟨h₃₄.symm, Finset.mem_erase.mpr ⟨h₂₄.symm,
      Finset.mem_erase.mpr ⟨h₁₄.symm, Finset.mem_univ t₄⟩⟩⟩
  have hpeel : ∀ (φ : Fin n → ℝ),
      (∀ t, t ≠ t₁ → t ≠ t₂ → t ≠ t₃ → t ≠ t₄ → φ t = 1) →
      ∏ t : Fin n, φ t = φ t₁ * φ t₂ * φ t₃ * φ t₄ := fun φ hφ ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁),
      ← Finset.mul_prod_erase _ _ ht₂, ← Finset.mul_prod_erase _ _ ht₃,
      ← Finset.mul_prod_erase _ _ ht₄]
    have hrest : ∏ t ∈ (((Finset.univ.erase t₁).erase t₂).erase t₃).erase t₄, φ t = 1 :=
      Finset.prod_eq_one fun t ht ↦ hφ t
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp ht).2).2).2).1
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
        (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        (Finset.mem_erase.mp ht).1
    rw [hrest, mul_one]; ring
  have hprod_eval : ∀ ω : Transcript m k n,
      g₁ (ω t₁) * g₂ (ω t₂) * g₃ (ω t₃) * g₄ (ω t₄) = ∏ t : Fin n, f t (ω t) := fun ω ↦ by
    rw [hpeel (fun t ↦ f t (ω t)) (fun t h1 h2 h3 h4 ↦ by simp [f, h1, h2, h3, h4])]
    simp [f, h₁₂.symm, h₁₃.symm, h₁₄.symm, h₂₃.symm, h₂₄.symm, h₃₄.symm]
  simp_rw [hprod_eval, integral_transcriptMeasure_prod]
  rw [hpeel (fun t ↦ ∫ S, f t S ∂P.toMeasure) (fun t h1 h2 h3 h4 ↦ by simp [f, h1, h2, h3, h4])]
  simp [f, h₁₂.symm, h₁₃.symm, h₁₄.symm, h₂₃.symm, h₂₄.symm, h₃₄.symm]

private lemma integral_drawOverlap_mul_of_four_ne {m k n : ℕ} (hm : 0 < m) (hkm : k ≤ m)
    {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∫ ω, drawOverlap (ω a) (ω b) * drawOverlap (ω c) (ω d)
        ∂(transcriptMeasure (uniformDrawLaw m k hkm) n) =
      (serialOverlapMean m k) ^ 2 := by
  have hexp : ∀ ω : Transcript m k n,
      drawOverlap (ω a) (ω b) * drawOverlap (ω c) (ω d) =
        ∑ i : Fin m, ∑ j : Fin m,
          incidenceVec (ω a) i * incidenceVec (ω b) i *
            incidenceVec (ω c) j * incidenceVec (ω d) j := fun ω ↦ by
    simp_rw [drawOverlap_eq_sum_mul_incidenceVec, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [integral_transcriptMeasure_sum]
  have hterm : ∀ i j : Fin m,
      (∫ ω, incidenceVec (ω a) i * incidenceVec (ω b) i *
          incidenceVec (ω c) j * incidenceVec (ω d) j
          ∂(transcriptMeasure (uniformDrawLaw m k hkm) n)) =
        ((k : ℝ) / (m : ℝ)) ^ 4 := fun i j ↦ by
    have h4 := integral_transcriptMeasure_mul4_eval_of_ne (uniformDrawLaw m k hkm)
      hab hac had hbc hbd hcd
      (fun S ↦ incidenceVec S i) (fun S ↦ incidenceVec S i)
      (fun S ↦ incidenceVec S j) (fun S ↦ incidenceVec S j)
    rw [h4, ← singleMarginal_def, ← singleMarginal_def,
      singleMarginal_uniformDrawLaw hkm, singleMarginal_uniformDrawLaw hkm]
    ring
  simp_rw [integral_transcriptMeasure_sum, hterm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, serialOverlapMean_def]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm_ne]

private lemma integral_drawOverlap_mul_of_three_ne {m k n : ℕ} (hkm : k ≤ m)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∫ ω, drawOverlap (ω a) (ω b) * drawOverlap (ω b) (ω c)
        ∂(transcriptMeasure (uniformDrawLaw m k hkm) n) =
      (serialOverlapMean m k) ^ 2 := by
  let U := uniformDrawLaw m k hkm
  have hexp : ∀ ω : Transcript m k n,
      drawOverlap (ω a) (ω b) * drawOverlap (ω b) (ω c) =
        ∑ i : Fin m, ∑ j : Fin m,
          incidenceVec (ω a) i * (incidenceVec (ω b) i * incidenceVec (ω b) j) *
            incidenceVec (ω c) j := fun ω ↦ by
    simp_rw [drawOverlap_eq_sum_mul_incidenceVec, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [integral_transcriptMeasure_sum]
  have hterm : ∀ i j : Fin m,
      (∫ ω, incidenceVec (ω a) i * (incidenceVec (ω b) i * incidenceVec (ω b) j) *
          incidenceVec (ω c) j ∂(transcriptMeasure (uniformDrawLaw m k hkm) n)) =
        ((k : ℝ) / (m : ℝ)) ^ 2 * pairMarginal U i j := fun i j ↦ by
    have h3 := integral_transcriptMeasure_mul_mul_eval_of_ne (uniformDrawLaw m k hkm) hab hac hbc
      (fun S ↦ incidenceVec S i) (fun S ↦ incidenceVec S i * incidenceVec S j)
      (fun S ↦ incidenceVec S j)
    rw [h3, ← singleMarginal_def, ← singleMarginal_def, ← pairMarginal_def,
      singleMarginal_uniformDrawLaw hkm, singleMarginal_uniformDrawLaw hkm]
    ring
  simp_rw [integral_transcriptMeasure_sum, hterm, ← Finset.mul_sum]
  have hsum_pair : ∑ i : Fin m, ∑ j : Fin m, pairMarginal U i j = (k : ℝ) ^ 2 := by
    simp only [pairMarginal_def, integral_pmf_toMeasure]
    have h1 : ∀ i : Fin m,
        (∑ j : Fin m, ∑ S : DrawSpace m k, (U S).toReal * (incidenceVec S i * incidenceVec S j)) =
        ∑ S : DrawSpace m k, (U S).toReal * (incidenceVec S i * (k : ℝ)) := fun i ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S _ ↦ by
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_incidenceVec]
    simp_rw [h1]; rw [Finset.sum_comm]
    have h2 : ∀ S : DrawSpace m k,
        (∑ i : Fin m, (U S).toReal * (incidenceVec S i * (k : ℝ))) =
          (U S).toReal * ((k : ℝ) * (k : ℝ)) := fun S ↦ by
      rw [← Finset.mul_sum, ← Finset.sum_mul, sum_incidenceVec]
    simp_rw [h2, ← Finset.sum_mul, sum_pmf_toReal, one_mul, sq]
  rw [hsum_pair, serialOverlapMean_def]; ring

private lemma covariance_consecutive_drawOverlap_eq_zero {m k n : ℕ} (hm : 0 < m) (hkm : k ≤ m)
    {t₁ t₂ : Fin (n + 1)} (hne : t₁ ≠ t₂) :
    cov[fun ω : Transcript m k (n + 2) ↦ drawOverlap (ω t₁.succ) (ω t₁.castSucc),
        fun ω : Transcript m k (n + 2) ↦ drawOverlap (ω t₂.succ) (ω t₂.castSucc);
        transcriptMeasure (uniformDrawLaw m k hkm) (n + 2)] = 0 := by
  let μ := transcriptMeasure (uniformDrawLaw m k hkm) (n + 2)
  let O : Fin (n + 1) → Transcript m k (n + 2) → ℝ :=
    fun t ω ↦ drawOverlap (ω t.succ) (ω t.castSucc)
  rw [ProbabilityTheory.covariance_eq_sub (memLp_two_of_finite (O t₁))
      (memLp_two_of_finite (O t₂))]
  have hmean₁ : ∫ ω, O t₁ ω ∂μ = serialOverlapMean m k :=
    integral_transcript_drawOverlap_uniformDrawLaw hm hkm Fin.castSucc_lt_succ.ne
  have hmean₂ : ∫ ω, O t₂ ω ∂μ = serialOverlapMean m k :=
    integral_transcript_drawOverlap_uniformDrawLaw hm hkm Fin.castSucc_lt_succ.ne
  have hprod : ∫ ω, O t₁ ω * O t₂ ω ∂μ = (serialOverlapMean m k) ^ 2 := by
    have hval : t₁.val ≠ t₂.val := fun h ↦ hne (Fin.ext h)
    by_cases h12 : t₁.val + 1 = t₂.val
    · have hlink : t₁.succ = t₂.castSucc := Fin.ext h12
      have hrewrite : (fun ω : Transcript m k (n + 2) ↦ O t₁ ω * O t₂ ω) =
          fun ω ↦ drawOverlap (ω t₁.castSucc) (ω t₁.succ) *
            drawOverlap (ω t₁.succ) (ω t₂.succ) := by
        ext ω; simp [O, hlink, drawOverlap_comm]
      rw [hrewrite]
      exact integral_drawOverlap_mul_of_three_ne hkm Fin.castSucc_lt_succ.ne
        (Fin.ne_of_lt (by change t₁.val < t₂.val + 1; omega))
        (Fin.ne_of_lt (by change t₁.val + 1 < t₂.val + 1; omega))
    · by_cases h21 : t₂.val + 1 = t₁.val
      · have hlink : t₂.succ = t₁.castSucc := Fin.ext h21
        have hrewrite : (fun ω : Transcript m k (n + 2) ↦ O t₁ ω * O t₂ ω) =
            fun ω ↦ drawOverlap (ω t₂.castSucc) (ω t₂.succ) *
              drawOverlap (ω t₂.succ) (ω t₁.succ) := by
          ext ω; simp [O, hlink, drawOverlap_comm, mul_comm]
        rw [hrewrite]
        exact integral_drawOverlap_mul_of_three_ne hkm Fin.castSucc_lt_succ.ne
          (Fin.ne_of_lt (by change t₂.val < t₁.val + 1; omega))
          (Fin.ne_of_lt (by change t₂.val + 1 < t₁.val + 1; omega))
      · exact integral_drawOverlap_mul_of_four_ne hm hkm
          (Fin.ne_of_gt Fin.castSucc_lt_succ)
          (fun h ↦ hval (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun h ↦ h12 (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun h ↦ h21 (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun h ↦ hval (by have := congrArg Fin.val h; dsimp at this; omega))
          (Fin.ne_of_gt Fin.castSucc_lt_succ)
  change (∫ ω, O t₁ ω * O t₂ ω ∂μ) - (∫ ω, O t₁ ω ∂μ) * (∫ ω, O t₂ ω ∂μ) = 0
  rw [hprod, hmean₁, hmean₂]; ring

/-- Exact variance of `serialOverlapMeanTranscript` under $U^{n+2}$ ($2 \le m$, $k \le m$):
$\mathrm{Var}_{U^{n+2}}\!\left(\frac{1}{n+1}\sum_{t=0}^n |\omega_{t+1} \cap \omega_t|\right)
= \frac{\sigma_{\mathrm{ov}}^2}{n + 1}$. -/
theorem variance_serialOverlapMeanTranscript_uniformDrawLaw {m k n : ℕ}
    (hm2 : 2 ≤ m) (hkm : k ≤ m) :
    variance (serialOverlapMeanTranscript (n := n))
        (transcriptMeasure (uniformDrawLaw m k hkm) (n + 2)) =
      serialOverlapVar m k / ((n + 1 : ℕ) : ℝ) := by
  let μ := transcriptMeasure (uniformDrawLaw m k hkm) (n + 2)
  let O : Fin (n + 1) → Transcript m k (n + 2) → ℝ :=
    fun t ω ↦ drawOverlap (ω t.succ) (ω t.castSucc)
  have hdef : serialOverlapMeanTranscript (m := m) (k := k) (n := n) =
      fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (n + 1), O t ω :=
    funext fun ω ↦ serialOverlapMeanTranscript_def ω
  rw [hdef, ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.variance_fun_sum (fun t ↦ memLp_two_of_finite (O t))]
  have hsum : ∑ t₁ : Fin (n + 1), ∑ t₂ : Fin (n + 1), cov[O t₁, O t₂; μ] =
      ((n + 1 : ℕ) : ℝ) * serialOverlapVar m k := by
    have hinner : ∀ t₁ : Fin (n + 1),
        ∑ t₂ : Fin (n + 1), cov[O t₁, O t₂; μ] = serialOverlapVar m k := fun t₁ ↦ by
      rw [Finset.sum_eq_single t₁]
      · rw [ProbabilityTheory.covariance_self Measurable.of_discrete.aemeasurable]
        exact variance_transcript_drawOverlap_uniformDrawLaw hm2 hkm Fin.castSucc_lt_succ.ne
      · intro t₂ _ hne
        exact covariance_consecutive_drawOverlap_eq_zero (by omega) hkm hne.symm
      · intro h; exact absurd (Finset.mem_univ t₁) h
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn1]

end Papers.arxiv_2606_22034
