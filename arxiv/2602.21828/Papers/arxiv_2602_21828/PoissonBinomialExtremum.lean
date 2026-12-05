module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Avital, Aryeh Kontorovich, George
   Salafatinos, "TV over Bernoulli products: the small parameter regime", arXiv:2602.21828 (v1),
   https://arxiv.org/abs/2602.21828v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21828.TinyRegime

/-!
# Poisson–Binomial Extremum and Slice Bound Coefficients in the Small Regime

This module formalizes the extremal Poisson–binomial probability bound in the small-odds domain and
the closed-form and summation identities for the recursive slice bound coefficients $B_k(n)$, in
Lean with standard axioms.

For a finite collection of independent Bernoulli parameters $r_i \in [0, 1)$ satisfying
$\sum_i \frac{r_i}{1 - r_i} \le 1$, we express the Poisson–binomial singleton mass
`TauCeti.Probability.poissonBinomialMeasure` in terms of elementary symmetric sums of odds,
establish unimodal decay $f_{m+1} \le f_m$ and coordinatewise monotonicity for $m \ge 1$, deduce the
binomial extremum
\[
  \mathbb{P}\!\left[\sum_{i=1}^N X_i = m\right] \le \binom{N}{m} \lambda^m (1 - \lambda)^{N - m}
\]
whenever $r_i \le \lambda \le \frac{1}{N + 1}$, and analyze the numerical sequence $B_k(n)$ defined
by $B_1(n) = 1$ and the recurrence
\[
  B_k(n) = \frac{n - k + 1}{k(2n - 1)} B_{k-1}(n)
    + \binom{n - 1}{k - 1}\left(\frac{1}{2n - 1}\right)^{k - 1}\frac{2}{k},
\]
proving its closed form for $2 \le k \le n$ and the summation identity
$\sum_{k=2}^n B_k(n) = \frac{n - 1}{n}$ ($n \ge 2$).

## Main declarations

* `Papers.arxiv_2602_21828.esymmSum`: elementary symmetric sum of degree $m$ over a finite index
  type, with nonnegativity and the upper bound $(m + 1) e_{m+1}(a) \le (\sum_i a_i) e_m(a)$.
* `Papers.arxiv_2602_21828.poissonBinomialMeasure_real_singleton_succ_le`,
  `Papers.arxiv_2602_21828.poissonBinomialMeasure_real_singleton_succ_eq_leaveOneOut`,
  `Papers.arxiv_2602_21828.poissonBinomialMeasure_real_singleton_mono_update`,
  `Papers.arxiv_2602_21828.poissonBinomialMeasure_real_singleton_mono_of_le`,
  `Papers.arxiv_2602_21828.poissonBinomialMeasure_real_singleton_le_binomial`:
  odds-sum decay, leave-one-out affine decomposition, coordinatewise monotonicity, and binomial
  extremal bound on `TauCeti.Probability.poissonBinomialMeasure`.
* `Papers.arxiv_2602_21828.prob_sum_bernoulli_eq_mono_update`,
  `Papers.arxiv_2602_21828.prob_sum_bernoulli_eq_mono_of_le`,
  `Papers.arxiv_2602_21828.prob_sum_bernoulli_eq_le_of_le`:
  independent Bernoulli sum (`ProbabilityTheory.iIndepFun` / `HasLaw`) formulations.
* `Papers.arxiv_2602_21828.sliceBoundCoeff`: recursive bound sequence $B_k(n)$.
* `Papers.arxiv_2602_21828.sliceBoundCoeff_eq_closed_form`: closed-form formula for $B_k(n)$
  ($2 \le k \le n$).
* `Papers.arxiv_2602_21828.sum_sliceBoundCoeff`: exact summation identity
  $\sum_{k=2}^n B_k(n) = (n - 1) / n$ ($n \ge 2$).

## Source correspondence

In `arxiv.tex`:
* `\label{lem:pb_extremum}`: `esymmSum`, `succ_mul_esymmSum_le`,
  `poissonBinomialMeasure_real_singleton_eq_prod_mul_esymmSum`,
  `poissonBinomialMeasure_real_singleton_succ_le`,
  `poissonBinomialMeasure_real_singleton_succ_eq_leaveOneOut`,
  `poissonBinomialMeasure_real_singleton_mono_update`,
  `poissonBinomialMeasure_real_singleton_mono_of_le`,
  `poissonBinomialMeasure_real_singleton_le_binomial`,
  `prob_sum_bernoulli_eq_mono_update`, `prob_sum_bernoulli_eq_mono_of_le`,
  `prob_sum_bernoulli_eq_le_of_le`.
* `\eqref{eq:Bk_recurrence}`: `sliceBoundCoeff`, `sliceBoundCoeff_zero`, `sliceBoundCoeff_one`,
  `sliceBoundCoeff_succ_succ`, `sliceBoundCoeff_of_two_le`, `sliceBoundCoeff_two`,
  `sliceBoundCoeff_nonneg`.
* `\label{lem:closed_form_Bk}`: `sliceBoundCoeff_eq_closed_form`.
* `\label{thm:sum_Bk}`: `sum_sliceBoundCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21828

open MeasureTheory ProbabilityTheory unitInterval TauCeti.Probability
open scoped BigOperators

/-! ### Elementary symmetric sums and odds factorization -/

/-- Elementary symmetric sum $e_m(a) = \sum_{|S| = m} \prod_{i \in S} a_i$ of degree $m$ over a
finite index type $\iota$. -/
noncomputable def esymmSum {ι : Type*} [Fintype ι] (a : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard m, ∏ i ∈ S, a i

/-- Definitional expansion of `esymmSum`. -/
theorem esymmSum_def {ι : Type*} [Fintype ι] (a : ι → ℝ) (m : ℕ) :
    esymmSum a m = ∑ S ∈ (Finset.univ : Finset ι).powersetCard m, ∏ i ∈ S, a i := by rfl

/-- The degree-$0$ elementary symmetric sum equals $1$. -/
@[simp]
theorem esymmSum_zero {ι : Type*} [Fintype ι] (a : ι → ℝ) : esymmSum a 0 = 1 := by
  simp [esymmSum_def]

/-- The degree-$1$ elementary symmetric sum equals the sum of all coordinates. -/
theorem esymmSum_one {ι : Type*} [Fintype ι] (a : ι → ℝ) : esymmSum a 1 = ∑ i : ι, a i := by
  simp [esymmSum_def, Finset.powersetCard_one]

/-- Nonnegativity of `esymmSum` for nonnegative coordinate weights. -/
theorem esymmSum_nonneg {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (m : ℕ) :
    0 ≤ esymmSum a m :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ ha i

/-- Exact degree-shift identity $(m + 1) e_{m+1}(a) = \sum_i a_i \sum_{T \subseteq \iota
\setminus \{i\},\,|T| = m} \prod_{k \in T} a_k$. -/
theorem succ_mul_esymmSum_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * esymmSum a (m + 1) =
      ∑ i : ι, a i * ∑ T ∈ (Finset.univ.erase i).powersetCard m, ∏ k ∈ T, a k := by
  rw [esymmSum_def, Finset.mul_sum]
  have hlhs :
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard (m + 1), ((m : ℝ) + 1) * ∏ k ∈ S, a k =
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard (m + 1),
          ∑ i ∈ S, a i * ∏ k ∈ S.erase i, a k := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcard : S.card = m + 1 := (Finset.mem_powersetCard.mp hS).2
    calc ((m : ℝ) + 1) * ∏ k ∈ S, a k
        = (S.card : ℝ) * ∏ k ∈ S, a k := by rw [hcard]; push_cast; rfl
      _ = ∑ _i ∈ S, ∏ k ∈ S, a k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ S, a i * ∏ k ∈ S.erase i, a k :=
        Finset.sum_congr rfl fun i hi ↦ (Finset.mul_prod_erase S a hi).symm
  rw [hlhs]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1.erase p.2⟩) (fun q ↦ ⟨insert q.1 q.2, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro ⟨S, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
    rcases hp with ⟨⟨_, hcard⟩, hi⟩
    refine ⟨Finset.mem_univ i, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem hi, hcard, Nat.add_sub_cancel]
  · intro ⟨i, T⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq ⊢
    rcases hq with ⟨_, hTsub, hTcard⟩
    have hiT : i ∉ T := fun hi ↦ (Finset.mem_erase.mp (hTsub hi)).1 rfl
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i T⟩
    rw [Finset.card_insert_of_notMem hiT, hTcard]
  · intro ⟨S, i⟩ hp
    simp only [Finset.mem_sigma] at hp
    exact Sigma.ext (Finset.insert_erase hp.2) HEq.rfl
  · intro ⟨i, T⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
    have hiT : i ∉ T := fun hi ↦ (Finset.mem_erase.mp (hq.2.1 hi)).1 rfl
    exact Sigma.ext rfl (heq_of_eq (Finset.erase_insert hiT))
  · intro ⟨S, i⟩ _
    rfl

/-- Elementary symmetric inequality $(m + 1) e_{m+1}(a) \le (\sum_i a_i) e_m(a)$ for nonnegative
coordinates $a_i \ge 0$. -/
theorem succ_mul_esymmSum_le {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (m : ℕ) :
    ((m : ℝ) + 1) * esymmSum a (m + 1) ≤ (∑ i : ι, a i) * esymmSum a m := by
  classical
  rw [succ_mul_esymmSum_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (ha i)
  rw [esymmSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powersetCard_mono (Finset.erase_subset i Finset.univ))
    fun T _ _ ↦ Finset.prod_nonneg fun k _ ↦ ha k

/-- Odds factorization of a single Poisson–binomial subset weight when all $r_i < 1$. -/
theorem coe_poissonBinomialWeight_eq_prod_one_sub_mul_prod_odds {ι : Type*} [Fintype ι]
    {r : ι → unitInterval} (hr : ∀ i, (r i : ℝ) < 1) (S : Finset ι) :
    (poissonBinomialWeight r S : ℝ) =
      (∏ i : ι, (1 - (r i : ℝ))) * ∏ i ∈ S, ((r i : ℝ) / (1 - (r i : ℝ))) := by
  classical
  rw [poissonBinomialWeight_def]
  simp only [NNReal.coe_mul, NNReal.coe_prod, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  have hne : ∏ i ∈ S, (1 - (r i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hr i).ne'
  rw [← Finset.prod_mul_prod_compl S (fun i ↦ 1 - (r i : ℝ)), Finset.prod_div_distrib]
  field_simp [hne]

/-- Representation of the Poisson–binomial singleton mass $\mathbb{P}[X = m]$ in terms of
elementary symmetric sums of odds when all $r_i < 1$. -/
theorem poissonBinomialMeasure_real_singleton_eq_prod_mul_esymmSum {ι : Type*} [Fintype ι]
    {r : ι → unitInterval} (hr : ∀ i, (r i : ℝ) < 1) (m : ℕ) :
    (poissonBinomialMeasure r).real {m} =
      (∏ i : ι, (1 - (r i : ℝ))) * esymmSum (fun i ↦ (r i : ℝ) / (1 - (r i : ℝ))) m := by
  rw [poissonBinomialMeasure_real_singleton, esymmSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  exact coe_poissonBinomialWeight_eq_prod_one_sub_mul_prod_odds hr S

/-! ### Unimodal decay and coordinatewise monotonicity (Lemma 4.4) -/

/-- Under the small-odds condition $\sum_i \frac{r_i}{1 - r_i} \le 1$, the Poisson–binomial point
masses are nonincreasing: $\mathbb{P}[X = m + 1] \le \mathbb{P}[X = m]$ for every $m$. -/
theorem poissonBinomialMeasure_real_singleton_succ_le {ι : Type*} [Fintype ι]
    {r : ι → unitInterval} (hr : ∀ i, (r i : ℝ) < 1)
    (hodds : ∑ i : ι, (r i : ℝ) / (1 - (r i : ℝ)) ≤ 1) (m : ℕ) :
    (poissonBinomialMeasure r).real {m + 1} ≤ (poissonBinomialMeasure r).real {m} := by
  let P0 : ℝ := ∏ i : ι, (1 - (r i : ℝ))
  let a : ι → ℝ := fun i ↦ (r i : ℝ) / (1 - (r i : ℝ))
  have hP0 : 0 ≤ P0 := Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (r i).2.2
  have ha : ∀ i, 0 ≤ a i := fun i ↦ div_nonneg (r i).2.1 (sub_nonneg.mpr (r i).2.2)
  have hm_nonneg : 0 ≤ esymmSum a (m + 1) := esymmSum_nonneg ha (m + 1)
  have hm1 : 1 ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hstep : esymmSum a (m + 1) ≤ esymmSum a m := by
    calc esymmSum a (m + 1)
        = 1 * esymmSum a (m + 1) := (one_mul _).symm
      _ ≤ ((m : ℝ) + 1) * esymmSum a (m + 1) := mul_le_mul_of_nonneg_right hm1 hm_nonneg
      _ ≤ (∑ i : ι, a i) * esymmSum a m := succ_mul_esymmSum_le ha m
      _ ≤ 1 * esymmSum a m := mul_le_mul_of_nonneg_right hodds (esymmSum_nonneg ha m)
      _ = esymmSum a m := one_mul _
  rw [poissonBinomialMeasure_real_singleton_eq_prod_mul_esymmSum hr (m + 1),
    poissonBinomialMeasure_real_singleton_eq_prod_mul_esymmSum hr m]
  exact mul_le_mul_of_nonneg_left hstep hP0

/-- Under $\sum_i \frac{r_i}{1 - r_i} \le 1$, $\mathbb{P}[X = m] \le \mathbb{P}[X = m - 1]$ for
every $m \ge 1$. -/
theorem poissonBinomialMeasure_real_singleton_le_sub_one {ι : Type*} [Fintype ι]
    {r : ι → unitInterval} (hr : ∀ i, (r i : ℝ) < 1)
    (hodds : ∑ i : ι, (r i : ℝ) / (1 - (r i : ℝ)) ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    (poissonBinomialMeasure r).real {m} ≤ (poissonBinomialMeasure r).real {m - 1} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simpa using poissonBinomialMeasure_real_singleton_succ_le hr hodds k

private lemma prod_compl_insert_eq_leaveOneOut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → unitInterval) (j : ι) (T : Finset {i : ι // i ≠ j}) :
    (∏ i ∈ (insert j (T.map ⟨Subtype.val, Subtype.coe_injective⟩))ᶜ, (σ (r i) : ℝ)) =
      ∏ i ∈ Tᶜ, (σ (r i.1) : ℝ) := by
  symm
  refine Finset.prod_bij (fun (i : {i : ι // i ≠ j}) _ ↦ i.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    rw [Finset.mem_compl] at hi ⊢
    intro hmem
    rcases Finset.mem_insert.mp hmem with hij | hmap
    · exact i.2 hij
    · rcases Finset.mem_map.mp hmap with ⟨k, hk, hki⟩
      exact hi (Subtype.coe_injective hki ▸ hk)
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro x hx
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk, not_or] at hx
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    simp only [Finset.mem_compl]
    intro hmem
    exact hx.2 ⟨⟨x, hx.1⟩, hmem, rfl⟩

private lemma prod_compl_notMem_eq_leaveOneOut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → unitInterval) (j : ι) (T : Finset {i : ι // i ≠ j}) :
    (∏ i ∈ (T.map ⟨Subtype.val, Subtype.coe_injective⟩)ᶜ, (σ (r i) : ℝ)) =
      (1 - (r j : ℝ)) * ∏ i ∈ Tᶜ, (σ (r i.1) : ℝ) := by
  let U : Finset ι := T.map ⟨Subtype.val, Subtype.coe_injective⟩
  have hjU : j ∉ U := by
    simp only [U, Finset.mem_map, Function.Embedding.coeFn_mk]
    rintro ⟨i, _, hij⟩
    exact i.2 hij
  have hjUc : j ∈ Uᶜ := Finset.mem_compl.mpr hjU
  rw [← Finset.mul_prod_erase Uᶜ (fun i ↦ (σ (r i) : ℝ)) hjUc, unitInterval.coe_symm_eq]
  congr 1
  have herase : Uᶜ.erase j = (insert j U)ᶜ := by
    ext x
    simp [Finset.mem_erase, Finset.mem_compl]
  rw [herase]
  exact prod_compl_insert_eq_leaveOneOut r j T

/-- Single-coordinate affine decomposition of the Poisson–binomial singleton mass:
$\mathbb{P}[X = m + 1] = (1 - r_j) \mathbb{P}[X^{(-j)} = m + 1] + r_j \mathbb{P}[X^{(-j)} = m]$. -/
theorem poissonBinomialMeasure_real_singleton_succ_eq_leaveOneOut {ι : Type*} [Fintype ι]
    [DecidableEq ι] (r : ι → unitInterval) (j : ι) (m : ℕ) :
    (poissonBinomialMeasure r).real {m + 1} =
      (1 - (r j : ℝ)) *
          (poissonBinomialMeasure (fun i : {i : ι // i ≠ j} ↦ r i.1)).real {m + 1} +
        (r j : ℝ) *
          (poissonBinomialMeasure (fun i : {i : ι // i ≠ j} ↦ r i.1)).real {m} := by
  let rDel : {i : ι // i ≠ j} → unitInterval := fun i ↦ r i.1
  let emb : {i : ι // i ≠ j} ↪ ι := ⟨Subtype.val, Subtype.coe_injective⟩
  rw [poissonBinomialMeasure_real_singleton, poissonBinomialMeasure_real_singleton,
    poissonBinomialMeasure_real_singleton]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset ι).powersetCard (m + 1))
    (fun S ↦ j ∉ S)]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun T _ ↦ T.map emb) ?_ ?_ ?_ ?_
    · intro T hT
      have hcard : T.card = m + 1 := (Finset.mem_powersetCard.mp hT).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_map, hcard]
      · simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        rintro ⟨i, _, hij⟩
        exact i.2 hij
    · intro T₁ _ T₂ _ h
      exact Finset.map_injective emb h
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSc, hjS⟩
      have hsub : S ⊆ Finset.univ.map emb := by
        intro x hx
        simp only [Finset.mem_map, Finset.mem_univ, emb, Function.Embedding.coeFn_mk, true_and]
        exact ⟨⟨x, fun h ↦ hjS (h ▸ hx)⟩, rfl⟩
      obtain ⟨T, -, hTmap⟩ := Finset.subset_map_iff.mp hsub
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hTmap.symm⟩
      have hcardS : S.card = m + 1 := (Finset.mem_powersetCard.mp hSc).2
      rw [hTmap, Finset.card_map] at hcardS
      exact hcardS
    · intro T _
      rw [poissonBinomialWeight_def, poissonBinomialWeight_def]
      simp only [NNReal.coe_mul, NNReal.coe_prod, unitInterval.coe_toNNReal]
      rw [Finset.prod_map, prod_compl_notMem_eq_leaveOneOut r j T]
      simp only [emb, Function.Embedding.coeFn_mk]
      ring
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun T _ ↦ insert j (T.map emb)) ?_ ?_ ?_ ?_
    · intro T hT
      have hcard : T.card = m := (Finset.mem_powersetCard.mp hT).2
      have hjT : j ∉ T.map emb := by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        rintro ⟨i, _, hij⟩
        exact i.2 hij
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hjT, Finset.card_map, hcard]
      · simp [Finset.mem_insert]
    · intro T₁ _ T₂ _ h
      have hj1 : j ∉ T₁.map emb := by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        rintro ⟨i, _, hij⟩
        exact i.2 hij
      have hj2 : j ∉ T₂.map emb := by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        rintro ⟨i, _, hij⟩
        exact i.2 hij
      have hmap : T₁.map emb = T₂.map emb := by
        have := congrArg (fun s ↦ s.erase j) h
        simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
      exact Finset.map_injective emb hmap
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSc, hnjS⟩
      have hjS : j ∈ S := not_not.mp hnjS
      have hsub : S.erase j ⊆ Finset.univ.map emb := by
        intro x hx
        simp only [Finset.mem_map, Finset.mem_univ, emb, Function.Embedding.coeFn_mk, true_and]
        exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, rfl⟩
      obtain ⟨T, -, hTmap⟩ := Finset.subset_map_iff.mp hsub
      have hcardS : S.card = m + 1 := (Finset.mem_powersetCard.mp hSc).2
      have hcardT : T.card = m := by
        have := Finset.card_erase_of_mem hjS
        rw [hcardS, hTmap, Finset.card_map] at this
        omega
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardT⟩, ?_⟩
      rw [← hTmap, Finset.insert_erase hjS]
    · intro T _
      have hjT : j ∉ T.map emb := by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        rintro ⟨i, _, hij⟩
        exact i.2 hij
      rw [poissonBinomialWeight_def, poissonBinomialWeight_def]
      simp only [NNReal.coe_mul, NNReal.coe_prod, unitInterval.coe_toNNReal]
      rw [Finset.prod_insert hjT, Finset.prod_map, prod_compl_insert_eq_leaveOneOut r j T]
      simp only [emb, Function.Embedding.coeFn_mk]
      ring

/-- Exact finite-difference identity under bumping coordinate $j$ from $r_j$ to $s$:
$f_{m+1}(r[j \mapsto s]) - f_{m+1}(r) = (s - r_j) \cdot (\mathbb{P}[X^{(-j)} = m] -
\mathbb{P}[X^{(-j)} = m + 1])$. -/
theorem poissonBinomialMeasure_real_singleton_update_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → unitInterval) (j : ι) (s : unitInterval) (m : ℕ) :
    (poissonBinomialMeasure (Function.update r j s)).real {m + 1} -
        (poissonBinomialMeasure r).real {m + 1} =
      ((s : ℝ) - (r j : ℝ)) *
        ((poissonBinomialMeasure (fun i : {i : ι // i ≠ j} ↦ r i.1)).real {m} -
          (poissonBinomialMeasure (fun i : {i : ι // i ≠ j} ↦ r i.1)).real {m + 1}) := by
  let rDel : {i : ι // i ≠ j} → unitInterval := fun i ↦ r i.1
  have hup :
      (fun i : {i : ι // i ≠ j} ↦ Function.update r j s i.1) = rDel := by
    ext i
    exact congrArg Subtype.val (Function.update_of_ne i.2 s r)
  rw [poissonBinomialMeasure_real_singleton_succ_eq_leaveOneOut (Function.update r j s) j m,
    poissonBinomialMeasure_real_singleton_succ_eq_leaveOneOut r j m, Function.update_self, hup]
  ring

/-- Single-coordinate monotonicity of $\mathbb{P}[X = m]$ ($m \ge 1$) when the remaining
coordinates satisfy $\sum_{i \ne j} \frac{r_i}{1 - r_i} \le 1$. -/
theorem poissonBinomialMeasure_real_singleton_mono_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → unitInterval} (j : ι) {s : unitInterval} (hrs : r j ≤ s)
    (hr1 : ∀ i, i ≠ j → (r i : ℝ) < 1)
    (hodds : ∑ i ∈ Finset.univ.erase j, (r i : ℝ) / (1 - (r i : ℝ)) ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (poissonBinomialMeasure r).real {m} ≤
      (poissonBinomialMeasure (Function.update r j s)).real {m} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  let rDel : {i : ι // i ≠ j} → unitInterval := fun i ↦ r i.1
  have hrDel1 : ∀ i : {i : ι // i ≠ j}, (rDel i : ℝ) < 1 := fun i ↦ hr1 i.1 i.2
  have hoddsDel : ∑ i : {i : ι // i ≠ j}, (rDel i : ℝ) / (1 - (rDel i : ℝ)) ≤ 1 := by
    have hsum :
        (∑ i : {i : ι // i ≠ j}, (rDel i : ℝ) / (1 - (rDel i : ℝ))) =
          ∑ i ∈ Finset.univ.erase j, (r i : ℝ) / (1 - (r i : ℝ)) := by
      refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro i _
        exact Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩
      · intro a _ b _ hab
        exact Subtype.ext hab
      · intro x hx
        exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩
    rw [hsum]
    exact hodds
  have hdecay := poissonBinomialMeasure_real_singleton_succ_le hrDel1 hoddsDel k
  have hdiff := poissonBinomialMeasure_real_singleton_update_sub r j s k
  have hs_le : 0 ≤ (s : ℝ) - (r j : ℝ) := sub_nonneg.mpr hrs
  have hnonneg :
      0 ≤ (poissonBinomialMeasure (Function.update r j s)).real {k + 1} -
        (poissonBinomialMeasure r).real {k + 1} := by
    rw [hdiff]
    exact mul_nonneg hs_le (sub_nonneg.mpr hdecay)
  linarith

private lemma odds_mono {u v : unitInterval} (huv : u ≤ v) (hv1 : (v : ℝ) < 1) :
    (u : ℝ) / (1 - (u : ℝ)) ≤ (v : ℝ) / (1 - (v : ℝ)) := by
  have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt huv hv1
  have h1u : 0 < 1 - (u : ℝ) := sub_pos.mpr hu1
  have h1v : 0 < 1 - (v : ℝ) := sub_pos.mpr hv1
  rw [div_le_div_iff₀ h1u h1v]
  have huv' : (u : ℝ) ≤ (v : ℝ) := huv
  nlinarith

/-- Coordinatewise monotonicity of the Poisson–binomial singleton mass $\mathbb{P}[X = m]$
($m \ge 1$) in the small-odds domain $\sum_i \frac{r'_i}{1 - r'_i} \le 1$. -/
theorem poissonBinomialMeasure_real_singleton_mono_of_le {ι : Type*} [Fintype ι]
    {r r' : ι → unitInterval} (hrr' : ∀ i, r i ≤ r' i)
    (hr'1 : ∀ i, (r' i : ℝ) < 1)
    (hodds : ∑ i : ι, (r' i : ℝ) / (1 - (r' i : ℝ)) ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (poissonBinomialMeasure r).real {m} ≤ (poissonBinomialMeasure r').real {m} := by
  classical
  let patch : Finset ι → ι → unitInterval := fun S i ↦ if i ∈ S then r' i else r i
  have hpatch : ∀ S : Finset ι,
      (poissonBinomialMeasure r).real {m} ≤ (poissonBinomialMeasure (patch S)).real {m} := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hemp : patch ∅ = r := by
        ext i
        simp [patch]
      rw [hemp]
    | insert j S hjS ih =>
      have hupd : patch (insert j S) = Function.update (patch S) j (r' j) := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp [patch]
        · simp [patch, hij]
      have hle_j : patch S j ≤ r' j := by
        simp [patch, hjS, hrr' j]
      have hr1_S : ∀ i, i ≠ j → (patch S i : ℝ) < 1 := by
        intro i _
        by_cases hi : i ∈ S
        · simp [patch, hi, hr'1 i]
        · simp only [patch, hi, ↓reduceIte]
          exact lt_of_le_of_lt (hrr' i) (hr'1 i)
      have hodds_S :
          ∑ i ∈ Finset.univ.erase j, (patch S i : ℝ) / (1 - (patch S i : ℝ)) ≤ 1 := by
        calc ∑ i ∈ Finset.univ.erase j, (patch S i : ℝ) / (1 - (patch S i : ℝ))
            ≤ ∑ i ∈ Finset.univ.erase j, (r' i : ℝ) / (1 - (r' i : ℝ)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              refine odds_mono ?_ (hr'1 i)
              by_cases hi : i ∈ S <;> simp [patch, hi, hrr' i]
          _ ≤ ∑ i : ι, (r' i : ℝ) / (1 - (r' i : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
              fun i _ _ ↦ div_nonneg (r' i).2.1 (sub_nonneg.mpr (r' i).2.2)
          _ ≤ 1 := hodds
      have hstep := poissonBinomialMeasure_real_singleton_mono_update j hle_j hr1_S hodds_S hm
      rw [← hupd] at hstep
      exact ih.trans hstep
  have huniv : patch Finset.univ = r' := by
    ext i
    simp [patch]
  simpa [huniv] using hpatch Finset.univ

/-- General finite-index binomial extremal bound for Poisson–binomial singleton masses when
$0 \le r_i \le \lambda \le \frac{1}{|ι| + 1}$ ($|ι| \ge 1$, $m \ge 1$). -/
theorem poissonBinomialMeasure_real_singleton_le_binomial_of_card_pos {ι : Type*} [Fintype ι]
    (hcard : 1 ≤ Fintype.card ι) {r : ι → unitInterval} {lam : ℝ}
    (hlam : lam ≤ 1 / ((Fintype.card ι : ℝ) + 1)) (hr : ∀ i : ι, (r i : ℝ) ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    (poissonBinomialMeasure r).real {m} ≤
      ((Fintype.card ι).choose m : ℝ) * lam ^ m * (1 - lam) ^ (Fintype.card ι - m) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp hcard
  obtain ⟨i0⟩ := hne
  have hlam0 : 0 ≤ lam := (r i0).2.1.trans (hr i0)
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr hcard
  have hlam_lt : lam < 1 := lt_of_le_of_lt hlam (by
    rw [div_lt_one (by linarith)]
    linarith)
  let lamI : unitInterval := ⟨lam, hlam0, hlam_lt.le⟩
  have hodds : ∑ _i : ι, (lamI : ℝ) / (1 - (lamI : ℝ)) ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (Fintype.card ι : ℝ) * (lam / (1 - lam)) ≤ 1
    have h1 : 0 < 1 - lam := sub_pos.mpr hlam_lt
    rw [mul_div_assoc', div_le_one h1]
    have hNlam : (Fintype.card ι : ℝ) * lam ≤ (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) :=
      calc (Fintype.card ι : ℝ) * lam
          ≤ (Fintype.card ι : ℝ) * (1 / ((Fintype.card ι : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hlam (Nat.cast_nonneg _)
        _ = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) := mul_one_div _ _
    have hsub : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤ 1 - lam := by
      have hden : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by linarith
      have h1_sub :
          1 - 1 / ((Fintype.card ι : ℝ) + 1) = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) :=
        by
          field_simp [hden.ne']
          ring
      linarith
    exact hNlam.trans hsub
  have hmono := poissonBinomialMeasure_real_singleton_mono_of_le
    (r := r) (r' := fun _ ↦ lamI) (fun i ↦ hr i) (fun _ ↦ hlam_lt) hodds hm
  rw [poissonBinomialMeasure_const, binomial_real_singleton] at hmono
  exact hmono

/-- Binomial extremal bound for Poisson–binomial singleton masses on $\mathrm{Fin}\,N$:
if $N \ge 1$, $r_i \le \lambda \le \frac{1}{N + 1}$ for all $i$, and $m \ge 1$, then
$\mathbb{P}[X = m] \le \binom{N}{m} \lambda^m (1 - \lambda)^{N - m}$. -/
theorem poissonBinomialMeasure_real_singleton_le_binomial {N : ℕ} (hN : 1 ≤ N)
    {r : Fin N → unitInterval} {lam : ℝ} (hlam : lam ≤ 1 / ((N : ℝ) + 1))
    (hr : ∀ i : Fin N, (r i : ℝ) ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    (poissonBinomialMeasure r).real {m} ≤
      (N.choose m : ℝ) * lam ^ m * (1 - lam) ^ (N - m) := by
  simpa only [Fintype.card_fin] using
    poissonBinomialMeasure_real_singleton_le_binomial_of_card_pos (ι := Fin N)
      (by simpa using hN) (by simpa using hlam) hr hm

/-! ### Independent Bernoulli sum formulations (Lemma 4.4) -/

/-- Exact bridge from a sum of independent Bernoulli variables to `poissonBinomialMeasure`. -/
theorem prob_sum_bernoulli_eq_poissonBinomialMeasure {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℕ} {r : ι → unitInterval}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, r i) P) (m : ℕ) :
    P.real {ω | ∑ i : ι, X i ω = m} = (poissonBinomialMeasure r).real {m} := by
  have hlaw : HasLaw (fun ω ↦ ∑ i : ι, X i ω) (poissonBinomialMeasure r) P :=
    hindep.hasLaw_sum_poissonBinomialMeasure hX
  simp only [measureReal_def]
  rw [← hlaw.map_eq,
    Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton m)]
  rfl

/-- Single-coordinate monotonicity for sums of independent Bernoulli variables. -/
theorem prob_sum_bernoulli_eq_mono_update {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {X : ι → Ω → ℕ} {Y : ι → Ω' → ℕ} {r : ι → unitInterval} (j : ι) {s : unitInterval}
    (hXindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, r i) P)
    (hYindep : iIndepFun Y Q) (hY : ∀ i, HasLaw (Y i) Ber((1 : ℕ), 0, Function.update r j s i) Q)
    (hrs : r j ≤ s) (hr1 : ∀ i, i ≠ j → (r i : ℝ) < 1)
    (hodds : ∑ i ∈ Finset.univ.erase j, (r i : ℝ) / (1 - (r i : ℝ)) ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    P.real {ω | ∑ i : ι, X i ω = m} ≤ Q.real {ω' | ∑ i : ι, Y i ω' = m} := by
  rw [prob_sum_bernoulli_eq_poissonBinomialMeasure hXindep hX m,
    prob_sum_bernoulli_eq_poissonBinomialMeasure hYindep hY m]
  exact poissonBinomialMeasure_real_singleton_mono_update j hrs hr1 hodds hm

/-- Pairwise coordinatewise monotonicity for sums of independent Bernoulli variables in the
small-odds domain. -/
theorem prob_sum_bernoulli_eq_mono_of_le {ι Ω Ω' : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {X : ι → Ω → ℕ} {Y : ι → Ω' → ℕ} {r r' : ι → unitInterval}
    (hXindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, r i) P)
    (hYindep : iIndepFun Y Q) (hY : ∀ i, HasLaw (Y i) Ber((1 : ℕ), 0, r' i) Q)
    (hrr' : ∀ i, r i ≤ r' i) (hr'1 : ∀ i, (r' i : ℝ) < 1)
    (hodds : ∑ i : ι, (r' i : ℝ) / (1 - (r' i : ℝ)) ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    P.real {ω | ∑ i : ι, X i ω = m} ≤ Q.real {ω' | ∑ i : ι, Y i ω' = m} := by
  rw [prob_sum_bernoulli_eq_poissonBinomialMeasure hXindep hX m,
    prob_sum_bernoulli_eq_poissonBinomialMeasure hYindep hY m]
  exact poissonBinomialMeasure_real_singleton_mono_of_le hrr' hr'1 hodds hm

/-- Binomial extremal bound for sums of independent Bernoulli variables over a nonempty finite
index type when $r_i \le \lambda \le \frac{1}{|ι| + 1}$. -/
theorem prob_sum_bernoulli_eq_le_of_le_of_card_pos {ι Ω : Type*} [Fintype ι]
    (hcard : 1 ≤ Fintype.card ι) [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℕ}
    {r : ι → unitInterval} (hXindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, r i) P) {lam : ℝ}
    (hlam : lam ≤ 1 / ((Fintype.card ι : ℝ) + 1)) (hr : ∀ i : ι, (r i : ℝ) ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    P.real {ω | ∑ i : ι, X i ω = m} ≤
      ((Fintype.card ι).choose m : ℝ) * lam ^ m * (1 - lam) ^ (Fintype.card ι - m) := by
  rw [prob_sum_bernoulli_eq_poissonBinomialMeasure hXindep hX m]
  exact poissonBinomialMeasure_real_singleton_le_binomial_of_card_pos hcard hlam hr hm

/-- Binomial extremal bound for sums of $N \ge 1$ independent Bernoulli variables:
$\mathbb{P}[\sum_{i=1}^N X_i = m] \le \binom{N}{m} \lambda^m (1 - \lambda)^{N - m}$ whenever
$r_i \le \lambda \le \frac{1}{N + 1}$ and $m \ge 1$. -/
theorem prob_sum_bernoulli_eq_le_of_le {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin N → Ω → ℕ} {r : Fin N → unitInterval}
    (hXindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, r i) P)
    {lam : ℝ} (hlam : lam ≤ 1 / ((N : ℝ) + 1)) (hr : ∀ i : Fin N, (r i : ℝ) ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    P.real {ω | ∑ i : Fin N, X i ω = m} ≤
      (N.choose m : ℝ) * lam ^ m * (1 - lam) ^ (N - m) := by
  rw [prob_sum_bernoulli_eq_poissonBinomialMeasure hXindep hX m]
  exact poissonBinomialMeasure_real_singleton_le_binomial hN hlam hr hm

/-! ### Recursive slice bound coefficients $B_k(n)$ -/

/-- Recursive slice bound coefficients $B_k(n)$ for the small-parameter regime:
$B_0(n) = 0$, $B_1(n) = 1$, and for $k \ge 2$,
$B_k(n) = \frac{n - k + 1}{k(2n - 1)} B_{k-1}(n) +
\binom{n - 1}{k - 1}\left(\frac{1}{2n - 1}\right)^{k - 1}\frac{2}{k}$. -/
noncomputable def sliceBoundCoeff (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 =>
    (((n : ℝ) - ((k + 2 : ℕ) : ℝ) + 1) / (((k + 2 : ℕ) : ℝ) * (2 * (n : ℝ) - 1))) *
        sliceBoundCoeff n (k + 1) +
      ((n - 1).choose (k + 1) : ℝ) *
        (1 / (2 * (n : ℝ) - 1)) ^ (k + 1) * (2 / ((k + 2 : ℕ) : ℝ))

/-- Value of `sliceBoundCoeff` at index $0$: $B_0(n) = 0$. -/
@[simp]
theorem sliceBoundCoeff_zero (n : ℕ) : sliceBoundCoeff n 0 = 0 := by rfl

/-- Base value of `sliceBoundCoeff` at index $1$: $B_1(n) = 1$. -/
@[simp]
theorem sliceBoundCoeff_one (n : ℕ) : sliceBoundCoeff n 1 = 1 := by rfl

/-- Step recurrence for `sliceBoundCoeff n (k + 2)`. -/
theorem sliceBoundCoeff_succ_succ (n k : ℕ) :
    sliceBoundCoeff n (k + 2) =
      (((n : ℝ) - ((k + 2 : ℕ) : ℝ) + 1) / (((k + 2 : ℕ) : ℝ) * (2 * (n : ℝ) - 1))) *
          sliceBoundCoeff n (k + 1) +
        ((n - 1).choose (k + 1) : ℝ) *
          (1 / (2 * (n : ℝ) - 1)) ^ (k + 1) * (2 / ((k + 2 : ℕ) : ℝ)) := by rfl

/-- General recurrence for `sliceBoundCoeff n k` whenever $k \ge 2$. -/
theorem sliceBoundCoeff_of_two_le (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    sliceBoundCoeff n k =
      (((n : ℝ) - (k : ℝ) + 1) / ((k : ℝ) * (2 * (n : ℝ) - 1))) *
          sliceBoundCoeff n (k - 1) +
        ((n - 1).choose (k - 1) : ℝ) *
          (1 / (2 * (n : ℝ) - 1)) ^ (k - 1) * (2 / (k : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.add_sub_cancel] using sliceBoundCoeff_succ_succ n m

/-- Explicit value $B_2(n) = \frac{3(n - 1)}{2(2n - 1)}$ for $n \ge 2$. -/
theorem sliceBoundCoeff_two {n : ℕ} (hn : 2 ≤ n) :
    sliceBoundCoeff n 2 = 3 * ((n : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1)) := by
  rw [sliceBoundCoeff_succ_succ, sliceBoundCoeff_one]
  have hn1 : 1 ≤ n := by omega
  have hchoose : ((n - 1).choose 1 : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.choose_one_right, Nat.cast_sub hn1, Nat.cast_one]
  have hden : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  rw [hchoose]
  push_cast
  field_simp [hden]
  ring

/-- Nonnegativity $0 \le B_k(n)$ for all $n, k \in \mathbb{N}$. -/
theorem sliceBoundCoeff_nonneg (n k : ℕ) : 0 ≤ sliceBoundCoeff n k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [sliceBoundCoeff_succ_succ]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hch : (0 - 1).choose (k + 1) = 0 := by
          simp [Nat.choose_eq_zero_of_lt]
        have hih := ih (k + 1) (by omega)
        have hcoeff :
            0 ≤ ((0 : ℝ) - ((k + 2 : ℕ) : ℝ) + 1) / (((k + 2 : ℕ) : ℝ) * (2 * (0 : ℝ) - 1)) := by
          have hkpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
          have hnum : ((0 : ℝ) - ((k + 2 : ℕ) : ℝ) + 1) = -((k : ℝ) + 1) := by
            push_cast
            ring
          rw [hnum]
          have hden : ((k + 2 : ℕ) : ℝ) * (2 * (0 : ℝ) - 1) = -((k + 2 : ℕ) : ℝ) := by ring
          rw [hden, neg_div_neg_eq]
          positivity
        have h1 : 0 ≤ (((0 : ℝ) - ((k + 2 : ℕ) : ℝ) + 1) /
            (((k + 2 : ℕ) : ℝ) * (2 * (0 : ℝ) - 1))) * sliceBoundCoeff 0 (k + 1) :=
          mul_nonneg hcoeff hih
        rw [hch]
        simpa only [Nat.cast_zero, zero_mul, add_zero] using h1
      · have hden_pos : 0 < 2 * (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
          linarith
        have hterm2 :
            0 ≤ ((n - 1).choose (k + 1) : ℝ) *
              (1 / (2 * (n : ℝ) - 1)) ^ (k + 1) * (2 / ((k + 2 : ℕ) : ℝ)) := by
          positivity
        by_cases hkn : k + 2 ≤ n
        · have hnum : 0 ≤ (n : ℝ) - ((k + 2 : ℕ) : ℝ) + 1 := by
            have : ((k + 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
            linarith
          have hterm1 :
              0 ≤ (((n : ℝ) - ((k + 2 : ℕ) : ℝ) + 1) /
                  (((k + 2 : ℕ) : ℝ) * (2 * (n : ℝ) - 1))) * sliceBoundCoeff n (k + 1) :=
            mul_nonneg (div_nonneg hnum (by positivity)) (ih (k + 1) (by omega))
          exact add_nonneg hterm1 hterm2
        · have hn_le : n ≤ k + 1 := by omega
          have hch : (n - 1).choose (k + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          by_cases heq : k + 2 = n + 1
          · have hzero : (n : ℝ) - ((k + 2 : ℕ) : ℝ) + 1 = 0 := by
              rw [heq]
              push_cast
              ring
            rw [hzero, hch]
            simp
          · have hgt : n + 1 < k + 2 := by omega
            have hprev : sliceBoundCoeff n (k + 1) = 0 := by
              -- For indices above $n$, `sliceBoundCoeff` vanishes identically.
              clear hterm2
              obtain ⟨m, hm⟩ : ∃ m, k + 1 = n + 1 + m := ⟨k + 1 - (n + 1), by omega⟩
              rw [hm]
              clear hm
              induction m with
              | zero =>
                have hrec := sliceBoundCoeff_of_two_le n (k := n + 1) (by omega)
                have hz : (n : ℝ) - ((n + 1 : ℕ) : ℝ) + 1 = 0 := by push_cast; ring
                have hc : (n - 1).choose (n + 1 - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
                rw [hrec, hz, hc]
                simp
              | succ m ihm =>
                have hrec := sliceBoundCoeff_of_two_le n (k := n + 1 + (m + 1)) (by omega)
                have hc : (n - 1).choose (n + 1 + (m + 1) - 1) = 0 :=
                  Nat.choose_eq_zero_of_lt (by omega)
                have hprev' : sliceBoundCoeff n (n + 1 + (m + 1) - 1) = 0 := ihm
                rw [hrec, hprev', hc]
                simp
            rw [hprev, hch]
            simp

/-! ### Closed form (Lemma 4.7) and summation identity (Theorem 4.8) -/

/-- Closed form for the slice bound coefficients $B_k(n)$ when $2 \le k \le n$:
$B_k(n) = \frac{2k - 1}{k(k - 1)} \binom{n - 2}{k - 2} \frac{n - 1}{(2n - 1)^{k - 1}}$. -/
theorem sliceBoundCoeff_eq_closed_form {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    sliceBoundCoeff n k =
      (2 * (k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)) *
        ((n - 2).choose (k - 2) : ℝ) *
        (((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ (k - 1)) := by
  induction k, hk2 using Nat.le_induction with
  | base =>
    have hn : 2 ≤ n := hkn
    rw [sliceBoundCoeff_two hn]
    have hden : 2 * (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Nat.cast_ofNat]
    field_simp [hden]
    ring
  | succ k hk2 ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have ihk := ih hkn'
    rw [sliceBoundCoeff_of_two_le n (by omega : 2 ≤ k + 1), Nat.add_sub_cancel, ihk]
    have hn2 : 2 ≤ n := hk2.trans hkn'
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
      linarith
    have hk_succ_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
      linarith
    have hbin1_nat : (n - 1) * (n - 2).choose (k - 1) = (n - 1).choose k * k := by
      have h := Nat.add_one_mul_choose_eq (n - 2) (k - 1)
      have hn1 : n - 2 + 1 = n - 1 := by omega
      have hk1 : k - 1 + 1 = k := by omega
      rw [hn1, hk1] at h
      exact h
    have hbin1 :
        ((n - 1).choose k : ℝ) =
          (((n : ℝ) - 1) / (k : ℝ)) * ((n - 2).choose (k - 1) : ℝ) := by
      have hcast : ((n : ℝ) - 1) * ((n - 2).choose (k - 1) : ℝ) =
          ((n - 1).choose k : ℝ) * (k : ℝ) := by
        have h := congrArg (Nat.cast (R := ℝ)) hbin1_nat
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h
        exact h
      field_simp [hk_pos.ne']
      linarith
    have hbin2_nat : (n - 2).choose (k - 1) * (k - 1) = (n - 2).choose (k - 2) * (n - k) := by
      have h := Nat.choose_succ_right_eq (n - 2) (k - 2)
      have hk1 : k - 2 + 1 = k - 1 := by omega
      have hnk : n - 2 - (k - 2) = n - k := by omega
      rw [hk1, hnk] at h
      exact h
    have hbin2 :
        ((n - 2).choose (k - 2) : ℝ) * ((n : ℝ) - (k : ℝ)) =
          ((n - 2).choose (k - 1) : ℝ) * ((k : ℝ) - 1) := by
      have h := congrArg (Nat.cast (R := ℝ)) hbin2_nat
      push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hkn'] at h
      exact h.symm
    have hpow : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 1) ^ (k - 1) = (2 * (n : ℝ) - 1) ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hpow_ne : (2 * (n : ℝ) - 1) ^ k ≠ 0 := pow_ne_zero _ h2n1_pos.ne'
    have hcast_k1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    have hcast_k1_sub : ((k : ℝ) + 1 - 1) = (k : ℝ) := by ring
    have hcast_k2_sub : k + 1 - 2 = k - 1 := by omega
    rw [hbin1, hcast_k1, hcast_k1_sub, hcast_k2_sub]
    have hlhs1 :
        ((n : ℝ) - ((k : ℝ) + 1) + 1) / (((k : ℝ) + 1) * (2 * (n : ℝ) - 1)) *
            ((2 * (k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)) * ((n - 2).choose (k - 2) : ℝ) *
              (((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ (k - 1))) =
          (((n : ℝ) - 1) / (((k : ℝ) + 1) * (2 * (n : ℝ) - 1) ^ k)) *
            (((n : ℝ) - (k : ℝ)) * (2 * (k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)) *
              ((n - 2).choose (k - 2) : ℝ)) := by
      rw [← hpow]
      field_simp [hk_pos.ne', hk1_pos.ne', hk_succ_pos.ne', h2n1_pos.ne',
        pow_ne_zero (k - 1) h2n1_pos.ne']
      ring
    have hlhs2 :
        ((n : ℝ) - 1) / (k : ℝ) * ((n - 2).choose (k - 1) : ℝ) *
            (1 / (2 * (n : ℝ) - 1)) ^ k * (2 / ((k : ℝ) + 1)) =
          (((n : ℝ) - 1) / (((k : ℝ) + 1) * (2 * (n : ℝ) - 1) ^ k)) *
            (2 / (k : ℝ) * ((n - 2).choose (k - 1) : ℝ)) := by
      rw [one_div, inv_pow]
      field_simp [hk_pos.ne', hk_succ_pos.ne', hpow_ne]
    have hrhs :
        (2 * ((k : ℝ) + 1) - 1) / (((k : ℝ) + 1) * (k : ℝ)) * ((n - 2).choose (k - 1) : ℝ) *
            (((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ k) =
          (((n : ℝ) - 1) / (((k : ℝ) + 1) * (2 * (n : ℝ) - 1) ^ k)) *
            ((2 * (k : ℝ) + 1) / (k : ℝ) * ((n - 2).choose (k - 1) : ℝ)) := by
      field_simp [hk_pos.ne', hk_succ_pos.ne', hpow_ne]
      ring
    rw [hlhs1, hlhs2, hrhs, ← mul_add]
    congr 1
    field_simp [hk_pos.ne', hk1_pos.ne']
    linear_combination (2 * (k : ℝ) - 1) * hbin2

private lemma choose_sub_two_div_succ_mul {n j : ℕ} (hn : 2 ≤ n) :
    ((n - 2).choose j : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      (n.choose (j + 2) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have h1 : (n - 1) * (n - 2).choose j = (n - 1).choose (j + 1) * (j + 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 2) j
    have hn1 : n - 2 + 1 = n - 1 := by omega
    rw [hn1] at h
    exact h
  have h2 : n * (n - 1).choose (j + 1) = n.choose (j + 2) * (j + 2) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (j + 1)
    have hn0 : n - 1 + 1 = n := by omega
    rw [hn0] at h
    exact h
  have hnat : n * (n - 1) * (n - 2).choose j = n.choose (j + 2) * ((j + 1) * (j + 2)) := by
    calc n * (n - 1) * (n - 2).choose j
        = n * ((n - 1) * (n - 2).choose j) := mul_assoc _ _ _
      _ = n * ((n - 1).choose (j + 1) * (j + 1)) := by rw [h1]
      _ = (n * (n - 1).choose (j + 1)) * (j + 1) := (mul_assoc _ _ _).symm
      _ = (n.choose (j + 2) * (j + 2)) * (j + 1) := by rw [h2]
      _ = n.choose (j + 2) * ((j + 1) * (j + 2)) := by ring
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn0, hn1, hj1, hj2]
  linarith

private lemma sum_nat_mul_choose_mul_pow {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (n.choose k : ℝ) * t ^ k =
      (n : ℝ) * t * (1 + t) ^ (n - 1) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hchoose (j : ℕ) : ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) =
      (n : ℝ) * ((n - 1).choose j : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) j
    have hn0 : n - 1 + 1 = n := by omega
    rw [hn0] at h
    have hcast := congrArg (Nat.cast (R := ℝ)) h
    push_cast at hcast
    push_cast
    linarith
  calc ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) * t ^ (j + 1)
      = ∑ j ∈ Finset.range n, (n : ℝ) * t * (((n - 1).choose j : ℝ) * t ^ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hchoose j, pow_succ']
        ring
    _ = (n : ℝ) * t * ∑ j ∈ Finset.range n, ((n - 1).choose j : ℝ) * t ^ j := by
        rw [Finset.mul_sum]
    _ = (n : ℝ) * t * (1 + t) ^ (n - 1) := by
        have hbin := add_pow t 1 (n - 1)
        have hn1 : n - 1 + 1 = n := by omega
        rw [hn1] at hbin
        rw [add_comm 1 t, hbin]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [one_pow, mul_one]
        ring

/-- Summation identity $\sum_{k=2}^n B_k(n) = \frac{n - 1}{n}$ for every $n \ge 2$. -/
theorem sum_sliceBoundCoeff {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, sliceBoundCoeff n k = ((n : ℝ) - 1) / (n : ℝ) := by
  let t : ℝ := 1 / (2 * (n : ℝ) - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have ht_pos : 0 < t := by positivity
  have hIcc : Finset.Icc 2 n = Finset.Ico 2 (n + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hrange_eq : n + 1 - 2 = n - 1 := by omega
  have hstep1 :
      ∑ k ∈ Finset.Icc 2 n, sliceBoundCoeff n k =
        (1 / ((n : ℝ) * t)) *
          ∑ j ∈ Finset.range (n - 1),
            (n.choose (j + 2) : ℝ) * (2 * ((j + 2 : ℕ) : ℝ) - 1) * t ^ (j + 2) := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range, hrange_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n - 1 := Finset.mem_range.mp hj
    have hk2 : 2 ≤ 2 + j := by omega
    have hkn : 2 + j ≤ n := by omega
    rw [sliceBoundCoeff_eq_closed_form hk2 hkn]
    have hadd : 2 + j = j + 2 := add_comm 2 j
    have hsub : 2 + j - 2 = j := by omega
    have hsub1 : 2 + j - 1 = j + 1 := by omega
    rw [hsub, hsub1, hadd]
    have hj_cast : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; rfl
    have hj1_cast : ((j : ℝ) + 2) - 1 = (j : ℝ) + 1 := by ring
    have hbin := choose_sub_two_div_succ_mul (j := j) hn
    have hterm :
        (2 * ((j + 2 : ℕ) : ℝ) - 1) / (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) *
            ((n - 2).choose j : ℝ) * (((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ (j + 1)) =
          (2 * ((j + 2 : ℕ) : ℝ) - 1) * ((n : ℝ) - 1) * t ^ (j + 1) *
            (((n - 2).choose j : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
      rw [hj_cast, hj1_cast]
      simp only [t, one_div, inv_pow]
      ring
    rw [hterm, hbin]
    have hpow2 : t ^ (j + 2) = t * t ^ (j + 1) := pow_succ' t (j + 1)
    rw [hpow2]
    field_simp [hn_pos.ne', hn1_pos.ne', ht_pos.ne']
  have hsum0 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * t ^ k = (1 + t) ^ n := by
    have hbin := add_pow t 1 n
    rw [add_comm 1 t, hbin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [one_pow, mul_one]
    ring
  have hsum1 :
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (n.choose k : ℝ) * t ^ k =
        (n : ℝ) * t * (1 + t) ^ (n - 1) :=
    sum_nat_mul_choose_mul_pow (by omega) t
  have hfull :
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - 1) * t ^ k =
        2 * (n : ℝ) * t * (1 + t) ^ (n - 1) - (1 + t) ^ n := by
    calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - 1) * t ^ k
        = ∑ k ∈ Finset.range (n + 1),
            (2 * ((k : ℝ) * (n.choose k : ℝ) * t ^ k) - (n.choose k : ℝ) * t ^ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 2 * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (n.choose k : ℝ) * t ^ k) -
            ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * t ^ k := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * (n : ℝ) * t * (1 + t) ^ (n - 1) - (1 + t) ^ n := by
          rw [hsum1, hsum0]
          ring
  have hsplit :
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - 1) * t ^ k =
        -1 + (n : ℝ) * t +
          ∑ j ∈ Finset.range (n - 1),
            (n.choose (j + 2) : ℝ) * (2 * ((j + 2 : ℕ) : ℝ) - 1) * t ^ (j + 2) := by
    have hn_eq : n + 1 = (n - 1) + 2 := by omega
    rw [hn_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    have hc1 : n.choose (0 + 1) = n := Nat.choose_one_right n
    simp only [Nat.choose_zero_right, hc1, Nat.cast_zero, Nat.cast_one, pow_zero, mul_zero,
      zero_sub, mul_neg, mul_one, Nat.add_assoc]
    have hidx :
        ∑ x ∈ Finset.range (n - 1),
            (n.choose (x + 1 + 1) : ℝ) * (2 * ((x + 1 + 1 : ℕ) : ℝ) - 1) * t ^ (x + 1 + 1) =
          ∑ j ∈ Finset.range (n - 1),
            (n.choose (j + 2) : ℝ) * (2 * ((j + 2 : ℕ) : ℝ) - 1) * t ^ (j + 2) := rfl
    rw [hidx]
    ring
  have htail :
      ∑ j ∈ Finset.range (n - 1),
          (n.choose (j + 2) : ℝ) * (2 * ((j + 2 : ℕ) : ℝ) - 1) * t ^ (j + 2) =
        2 * (n : ℝ) * t * (1 + t) ^ (n - 1) - (1 + t) ^ n + 1 - (n : ℝ) * t := by
    linarith [hfull, hsplit]
  rw [hstep1, htail]
  have h1t : 1 + t = (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) := by
    simp only [t]
    field_simp [h2n1_pos.ne']
    ring
  have hpow_n : (1 + t) ^ n = (1 + t) * (1 + t) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hcancel : 2 * (n : ℝ) * t * (1 + t) ^ (n - 1) - (1 + t) * (1 + t) ^ (n - 1) = 0 := by
    have hfac : 2 * (n : ℝ) * t - (1 + t) = 0 := by
      rw [h1t]
      simp only [t]
      field_simp [h2n1_pos.ne']
      ring
    calc 2 * (n : ℝ) * t * (1 + t) ^ (n - 1) - (1 + t) * (1 + t) ^ (n - 1)
        = (2 * (n : ℝ) * t - (1 + t)) * (1 + t) ^ (n - 1) := by ring
      _ = 0 := by rw [hfac, zero_mul]
  rw [hpow_n]
  have hgoal_eq :
      2 * (n : ℝ) * t * (1 + t) ^ (n - 1) - (1 + t) * (1 + t) ^ (n - 1) + 1 - (n : ℝ) * t =
        1 - (n : ℝ) * t := by
    linarith [hcancel]
  rw [hgoal_eq]
  have hnt : (n : ℝ) * t ≠ 0 := mul_ne_zero hn_pos.ne' ht_pos.ne'
  calc 1 / ((n : ℝ) * t) * (1 - (n : ℝ) * t)
      = 1 / ((n : ℝ) * t) - 1 := by field_simp [hnt]
    _ = (2 * (n : ℝ) - 1) / (n : ℝ) - 1 := by
        simp only [t]
        rw [one_div, one_div, mul_inv, inv_inv, div_eq_inv_mul]
    _ = ((n : ℝ) - 1) / (n : ℝ) := by
        field_simp [hn_pos.ne']
        ring

/-! ### Non-vacuity witness in the small-odds regime -/

/-- Concrete $N = 3$ non-degenerate witness with distinct strictly positive probabilities in the
small-odds domain $\sum_i \frac{r_i}{1 - r_i} \le 1$, illustrating the strict binomial extremum at
$m = 2$. -/
theorem exists_pb_extremum_nontrivial_witness :
    ∃ r : Fin 3 → unitInterval,
      Function.Injective r ∧
      (∀ i : Fin 3, 0 < (r i : ℝ)) ∧
      (∀ i : Fin 3, (r i : ℝ) ≤ (1 / 6 : ℝ)) ∧
      (∑ i : Fin 3, (r i : ℝ) / (1 - (r i : ℝ)) ≤ 1) ∧
      (poissonBinomialMeasure r).real {2} <
        (Nat.choose 3 2 : ℝ) * (1 / 4 : ℝ) ^ 2 * (1 - (1 / 4 : ℝ)) ^ (3 - 2) := by
  let r : Fin 3 → unitInterval :=
    ![⟨1 / 6, by norm_num⟩, ⟨1 / 8, by norm_num⟩, ⟨1 / 12, by norm_num⟩]
  have hr_inj : Function.Injective r := by
    intro i j hij
    have hval : (r i : ℝ) = (r j : ℝ) := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp_all [r]
  have hr_pos : ∀ i : Fin 3, 0 < (r i : ℝ) := by
    intro i
    fin_cases i <;> norm_num [r]
  have hr_le : ∀ i : Fin 3, (r i : ℝ) ≤ (1 / 6 : ℝ) := by
    intro i
    fin_cases i <;> norm_num [r]
  have hodds : ∑ i : Fin 3, (r i : ℝ) / (1 - (r i : ℝ)) ≤ 1 := by
    rw [Fin.sum_univ_three]
    norm_num [r]
  refine ⟨r, hr_inj, hr_pos, hr_le, hodds, ?_⟩
  have h1 : (poissonBinomialMeasure r).real {2} ≤
      (Nat.choose 3 2 : ℝ) * (1 / 6 : ℝ) ^ 2 * (1 - (1 / 6 : ℝ)) ^ (3 - 2) :=
    poissonBinomialMeasure_real_singleton_le_binomial (by decide) (by norm_num) hr_le (by decide)
  norm_num at h1 ⊢
  linarith

end Papers.arxiv_2602_21828
