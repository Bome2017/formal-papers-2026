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

public import Papers.arxiv_2602_21828.LowSliceBounds
public import Papers.arxiv_2602_21828.PoissonBinomialExtremum

/-!
# Higher-Slice Recursion and Singleton-Slice Characterization in the Small Regime

This module completes the proof of the small-parameter characterization of total variation distance
between $n$-fold inhomogeneous Bernoulli product measures in the regime
$p_i, q_i \le \lambda_n := \frac{1}{2n}$ ($n \ge 2$), proved in Lean with standard axioms.

Combining the low-slice and $\ell_1$ control bounds from `LowSliceBounds` with the Poisson–binomial
extremum and coefficient summation identities from `PoissonBinomialExtremum`, we establish:
1. the recursive slice inequality for $\Delta_k(p, q)$ ($2 \le k \le n$),
2. the universal domination $\Delta_k(p, q) \le B_k(n)\,\Delta_1(p, q)$ for every $2 \le k \le n$,
3. the tail-slice bound $\sum_{k=2}^n \Delta_k(p, q) \le \frac{n - 1}{n}\,\Delta_1(p, q)$, and
4. the sharp two-sided singleton-slice characterization
\[
  \frac{1}{2}\,\Delta_1(p, q)
  \le \mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q))
  \le \left(2 - \frac{1}{n}\right)\Delta_1(p, q)
\]
for all $p, q \in [0, \frac{1}{2n}]^n$ with $n \ge 2$.

## Main declarations

* `Papers.arxiv_2602_21828.eq_and_sliceDiscrepancy_eq_zero_of_sliceDiscrepancy_one_eq_zero`,
  `Papers.arxiv_2602_21828.sliceDiscrepancy_le_of_small`,
  `Papers.arxiv_2602_21828.sliceDiscrepancy_div_sliceDiscrepancy_one_le_of_small`:
  vanishing clause and recursive bound for $\Delta_k(p, q)$ and
  $\Delta_k(p, q) / \Delta_1(p, q)$ ($2 \le k \le n$).
* `Papers.arxiv_2602_21828.sliceDiscrepancy_le_sliceBoundCoeff_mul_of_small`:
  universal slice domination $\Delta_k(p, q) \le B_k(n)\,\Delta_1(p, q)$ for $2 \le k \le n$.
* `Papers.arxiv_2602_21828.sum_sliceDiscrepancy_two_le_of_small`:
  higher-slice sum bound $\sum_{k=2}^n \Delta_k(p, q) \le \frac{n - 1}{n}\,\Delta_1(p, q)$.
* `Papers.arxiv_2602_21828.sum_sliceDiscrepancy_le_of_small`:
  total slice sum bound $\sum_{k=0}^n \Delta_k(p, q) \le (4 - 2 / n)\,\Delta_1(p, q)$.
* `Papers.arxiv_2602_21828.probTvDist_bernoulliProdMeasure_small_bounds`,
  `Papers.arxiv_2602_21828.probTvDist_bernoulliProdMeasure_small_bounds_sum`:
  two-sided singleton-slice characterization of $\mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q))$ on
  $[0, \frac{1}{2n}]^n$ ($n \ge 2$).
* `Papers.arxiv_2602_21828.exists_small_regime_nontrivial_witness`:
  concrete $n = 3$ intended-domain witness with distinct coordinates strictly in
  $(1 / n^2, 1 / (2n)]$.

## Source correspondence

In `arxiv.tex`:
* Lemma 4.5:
  `eq_and_sliceDiscrepancy_eq_zero_of_sliceDiscrepancy_one_eq_zero`,
  `sliceDiscrepancy_le_of_small`, `sliceDiscrepancy_div_sliceDiscrepancy_one_le_of_small`.
* Corollary 4.6:
  `sliceDiscrepancy_le_sliceBoundCoeff_mul_of_small`.
* Theorem 4.9:
  `sum_sliceDiscrepancy_two_le_of_small`.
* Display following Theorem 4.9 and Theorem 1.2:
  `sum_sliceDiscrepancy_le_of_small`,
  `probTvDist_bernoulliProdMeasure_small_bounds`,
  `probTvDist_bernoulliProdMeasure_small_bounds_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21828

open MeasureTheory ProbabilityTheory unitInterval TauCeti.Probability
open scoped BigOperators

/-! ### Double-counting and leave-one-out Poisson–binomial helpers -/

private lemma sum_powersetCard_sum_erase {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (f : Finset (Fin n) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ S, f (S.erase i) =
      ((n : ℝ) - (k : ℝ) + 1) *
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1), f T := by
  rw [Finset.sum_sigma']
  have hbij :
      ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard k |>.sigma (fun S ↦ S), f (p.1.erase p.2) =
        ∑ q ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1) |>.sigma
          (fun T ↦ Finset.univ \ T), f q.1 := by
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1.erase p.2, p.2⟩) (fun q ↦ ⟨insert q.2 q.1, q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨S, i⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at hp ⊢
      rcases hp with ⟨⟨_, hcard⟩, hi⟩
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.notMem_erase i S⟩
      rw [Finset.card_erase_of_mem hi, hcard]
    · intro ⟨T, i⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at hq ⊢
      rcases hq with ⟨⟨_, hcard⟩, hiT⟩
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i T⟩
      rw [Finset.card_insert_of_notMem hiT, hcard, Nat.sub_add_cancel hk1]
    · intro ⟨S, i⟩ hp
      simp only [Finset.mem_sigma] at hp
      exact Sigma.ext (Finset.insert_erase hp.2) HEq.rfl
    · intro ⟨T, i⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and] at hq
      exact Sigma.ext (Finset.erase_insert hq.2) HEq.rfl
    · intro ⟨S, i⟩ _
      rfl
  rw [hbij, Finset.sum_sigma]
  have hterm :
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        ∑ _i ∈ Finset.univ \ T, f T) =
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
          ((n : ℝ) - (k : ℝ) + 1) * f T := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTcard : T.card = k - 1 := (Finset.mem_powersetCard.mp hT).2
    have hcompl_card : (Finset.univ \ T).card = n - (k - 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
        hTcard]
    rw [Finset.sum_const, hcompl_card, nsmul_eq_mul]
    congr 1
    rw [Nat.cast_sub (by omega : k - 1 ≤ n), Nat.cast_sub hk1, Nat.cast_one]
    ring
  rw [hterm, ← Finset.mul_sum]

private lemma sum_powersetCard_sum_reindex {n k : ℕ} (hk1 : 1 ≤ k)
    (g : Fin n → Finset (Fin n) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ S, g i (S.erase i) =
      ∑ i : Fin n, ∑ T ∈ (Finset.univ.erase i).powersetCard (k - 1), g i T := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1.erase p.2⟩) (fun q ↦ ⟨insert q.1 q.2, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro ⟨S, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
    rcases hp with ⟨⟨_, hcard⟩, hi⟩
    refine ⟨Finset.mem_univ i, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem hi, hcard]
  · intro ⟨i, T⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq ⊢
    rcases hq with ⟨_, hTsub, hTcard⟩
    have hiT : i ∉ T := fun hi ↦ (Finset.mem_erase.mp (hTsub hi)).1 rfl
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i T⟩
    rw [Finset.card_insert_of_notMem hiT, hTcard, Nat.sub_add_cancel hk1]
  · intro ⟨S, i⟩ hp
    simp only [Finset.mem_sigma] at hp
    exact Sigma.ext (Finset.insert_erase hp.2) HEq.rfl
  · intro ⟨i, T⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
    have hiT : i ∉ T := fun hi ↦ (Finset.mem_erase.mp (hq.2.1 hi)).1 rfl
    exact Sigma.ext rfl (heq_of_eq (Finset.erase_insert hiT))
  · intro ⟨S, i⟩ _
    rfl

private lemma sum_powersetCard_erase_atomMass_div_eq_pb {n : ℕ} {q : Fin n → unitInterval}
    {i : Fin n} (hqi : (q i : ℝ) < 1) (m : ℕ) :
    ∑ T ∈ (Finset.univ.erase i).powersetCard m, atomMass q T / (1 - (q i : ℝ)) =
      (poissonBinomialMeasure (fun l : {l : Fin n // l ≠ i} ↦ q l.1)).real {m} := by
  let emb : {l : Fin n // l ≠ i} ↪ Fin n := ⟨Subtype.val, Subtype.coe_injective⟩
  rw [poissonBinomialMeasure_real_singleton]
  symm
  refine Finset.sum_bij (fun U _ ↦ U.map emb) ?_ ?_ ?_ ?_
  · intro U hU
    have hcard : U.card = m := (Finset.mem_powersetCard.mp hU).2
    refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_map, hcard]⟩
    intro x hx
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hx
    rcases hx with ⟨l, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩
  · intro U₁ _ U₂ _ h
    exact Finset.map_injective emb h
  · intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    have hsub : T ⊆ Finset.univ.map emb := by
      intro x hx
      have hxi : x ≠ i := (Finset.mem_erase.mp (hTsub hx)).1
      simp only [Finset.mem_map, Finset.mem_univ, emb, Function.Embedding.coeFn_mk, true_and]
      exact ⟨⟨x, hxi⟩, rfl⟩
    obtain ⟨U, -, hUmap⟩ := Finset.subset_map_iff.mp hsub
    refine ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hUmap.symm⟩
    rw [hUmap, Finset.card_map] at hTcard
    exact hTcard
  · intro U _
    have hiU : i ∉ U.map emb := by
      simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      rintro ⟨l, _, hl⟩
      exact l.2 hl
    rw [atomMass_div_one_sub_of_notMem hiU hqi, poissonBinomialWeight_def]
    simp only [NNReal.coe_mul, NNReal.coe_prod, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    congr 1
    · rw [Finset.prod_map]
      rfl
    · refine Finset.prod_bij (fun (l : {l : Fin n // l ≠ i}) _ ↦ l.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro l hl
        rw [Finset.mem_compl] at hl
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩, ?_⟩
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        rintro ⟨l', hl', heq⟩
        exact hl (Subtype.coe_injective heq ▸ hl')
      · intro a _ b _ hab
        exact Subtype.ext hab
      · intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxer, hxmap⟩
        have hxi : x ≠ i := (Finset.mem_erase.mp hxer).1
        refine ⟨⟨x, hxi⟩, ?_, rfl⟩
        rw [Finset.mem_compl]
        intro hmem
        exact hxmap (Finset.mem_map.mpr ⟨⟨x, hxi⟩, hmem, rfl⟩)

private lemma sum_powersetCard_erase_atomMass_div_le {n : ℕ} (hn : 2 ≤ n)
    {q : Fin n → unitInterval} (hq : ∀ l : Fin n, (q l : ℝ) ≤ smallThreshold n)
    (i : Fin n) {k : ℕ} (hk2 : 2 ≤ k) :
    ∑ T ∈ (Finset.univ.erase i).powersetCard (k - 1), atomMass q T / (1 - (q i : ℝ)) ≤
      ((n - 1).choose (k - 1) : ℝ) *
        smallThreshold n ^ (k - 1) * (1 - smallThreshold n) ^ (n - k) := by
  have hn1 : 1 ≤ n := by omega
  have hqi : (q i : ℝ) < 1 := (hq i).trans_lt (smallThreshold_lt_one hn1)
  rw [sum_powersetCard_erase_atomMass_div_eq_pb hqi (k - 1)]
  let ι := {l : Fin n // l ≠ i}
  have hcard : Fintype.card ι = n - 1 := by
    simp [ι]
  have hcard1 : 1 ≤ Fintype.card ι := by omega
  have hlam : smallThreshold n ≤ 1 / ((Fintype.card ι : ℝ) + 1) := by
    rw [hcard, Nat.cast_sub hn1, Nat.cast_one, smallThreshold_def]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsub_add : (n : ℝ) - 1 + 1 = (n : ℝ) := by ring
    rw [hsub_add]
    exact div_le_div_of_nonneg_left (by norm_num) hn_pos (by linarith)
  have hle := poissonBinomialMeasure_real_singleton_le_binomial_of_card_pos hcard1 hlam
    (fun l : ι ↦ hq l.1) (by omega : 1 ≤ k - 1)
  have hsub_eq : n - 1 - (k - 1) = n - k := by omega
  rw [hcard, hsub_eq] at hle
  exact hle

/-! ### Lemma 4.5: Recursive bound for $\Delta_k$ -/

private lemma abs_atomDiscrepancy_le_of_mem {n : ℕ} {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) < 1) (hq : ∀ i : Fin n, (q i : ℝ) < 1)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    |atomDiscrepancy p q S| ≤
      ((p i : ℝ) / (1 - (p i : ℝ))) * |atomDiscrepancy p q (S.erase i)| +
        (|(p i : ℝ) - (q i : ℝ)| / (1 - (p i : ℝ))) *
          (atomMass q (S.erase i) / (1 - (q i : ℝ))) := by
  have h1p : 1 - (p i : ℝ) ≠ 0 := sub_ne_zero.mpr (hp i).ne'
  have h1q : 1 - (q i : ℝ) ≠ 0 := sub_ne_zero.mpr (hq i).ne'
  have hsplit :
      atomDiscrepancy p q S =
        ((p i : ℝ) / (1 - (p i : ℝ))) * atomDiscrepancy p q (S.erase i) +
          (((p i : ℝ) - (q i : ℝ)) / (1 - (p i : ℝ))) *
            (atomMass q (S.erase i) / (1 - (q i : ℝ))) := by
    rw [atomDiscrepancy_def, atomDiscrepancy_def,
      atomMass_eq_odds_mul_erase hi (hp i), atomMass_eq_odds_mul_erase hi (hq i)]
    field_simp [h1p, h1q]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (div_nonneg (p i).2.1 (sub_nonneg.mpr (p i).2.2))]
  · rw [abs_mul, abs_div, abs_of_nonneg (sub_nonneg.mpr (p i).2.2),
      abs_of_nonneg (div_nonneg (atomMass_nonneg q _) (sub_nonneg.mpr (q i).2.2))]

/-- **Lemma 4.5**, vanishing clause: for $n \ge 2$ and
$p, q \in [0, \lambda_n]^n$, if $\Delta_1(p, q) = 0$ then $p = q$ and hence
$\Delta_k(p, q) = 0$ for all $k \in \mathbb{N}$. -/
theorem eq_and_sliceDiscrepancy_eq_zero_of_sliceDiscrepancy_one_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n)
    (h0 : sliceDiscrepancy p q 1 = 0) :
    p = q ∧ ∀ k : ℕ, sliceDiscrepancy p q k = 0 := by
  have hpq : p = q := eq_of_sliceDiscrepancy_one_eq_zero hn hp hq h0
  exact ⟨hpq, fun k ↦ hpq ▸ sliceDiscrepancy_self p k⟩

/-- **Lemma 4.5**, un-divided form: for $n \ge 2$, $2 \le k \le n$, and
$p, q \in [0, \lambda_n]^n$,
\[
  \Delta_k(p, q)
  \le \frac{\beta_n (n - k + 1)}{k} \Delta_{k-1}(p, q)
    + \binom{n - 1}{k - 1} \lambda_n^{k - 1} (1 - \lambda_n)^{n - k - 1}
      \frac{K(n)}{k} \Delta_1(p, q),
\]
with integer exponent $n - k - 1$ handling the boundary $k = n$ cleanly. -/
theorem sliceDiscrepancy_le_of_small {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n) :
    sliceDiscrepancy p q k ≤
      (smallOddsBound n * ((n : ℝ) - (k : ℝ) + 1) / (k : ℝ)) * sliceDiscrepancy p q (k - 1) +
        (((n - 1).choose (k - 1) : ℝ) *
          smallThreshold n ^ (k - 1) *
          (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) *
          (l1ControlFactor n / (k : ℝ))) * sliceDiscrepancy p q 1 := by
  have hn1 : 1 ≤ n := by omega
  have hp_lt (i : Fin n) : (p i : ℝ) < 1 := (hp i).trans_lt (smallThreshold_lt_one hn1)
  have hq_lt (i : Fin n) : (q i : ℝ) < 1 := (hq i).trans_lt (smallThreshold_lt_one hn1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1lam_pos : 0 < 1 - smallThreshold n := one_sub_smallThreshold_pos hn1
  have hpt :
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (k : ℝ) * |atomDiscrepancy p q S| ≤
          ∑ i ∈ S,
            (((p i : ℝ) / (1 - (p i : ℝ))) * |atomDiscrepancy p q (S.erase i)| +
              (|(p i : ℝ) - (q i : ℝ)| / (1 - (p i : ℝ))) *
                (atomMass q (S.erase i) / (1 - (q i : ℝ)))) := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    calc (k : ℝ) * |atomDiscrepancy p q S|
        = (S.card : ℝ) * |atomDiscrepancy p q S| := by rw [hcard]
      _ = ∑ _i ∈ S, |atomDiscrepancy p q S| := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦ abs_atomDiscrepancy_le_of_mem hp_lt hq_lt hi
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, ← sliceDiscrepancy_def] at hsum
  simp_rw [Finset.sum_add_distrib] at hsum
  have hterm1 :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ i ∈ S, ((p i : ℝ) / (1 - (p i : ℝ))) * |atomDiscrepancy p q (S.erase i)|) ≤
        smallOddsBound n * ((n : ℝ) - (k : ℝ) + 1) * sliceDiscrepancy p q (k - 1) := by
    calc (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ i ∈ S, ((p i : ℝ) / (1 - (p i : ℝ))) * |atomDiscrepancy p q (S.erase i)|)
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ i ∈ S, smallOddsBound n * |atomDiscrepancy p q (S.erase i)| := by
          refine Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (div_one_sub_le_smallOddsBound hn1 (hp i)) (abs_nonneg _)
      _ = smallOddsBound n *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ∑ i ∈ S, |atomDiscrepancy p q (S.erase i)| := by
          simp_rw [← Finset.mul_sum]
      _ = smallOddsBound n * ((n : ℝ) - (k : ℝ) + 1) * sliceDiscrepancy p q (k - 1) := by
          rw [sum_powersetCard_sum_erase (by omega) hkn (fun T ↦ |atomDiscrepancy p q T|),
            ← sliceDiscrepancy_def, mul_assoc]
  have hterm2 :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ i ∈ S,
          (|(p i : ℝ) - (q i : ℝ)| / (1 - (p i : ℝ))) *
            (atomMass q (S.erase i) / (1 - (q i : ℝ)))) ≤
        ((n - 1).choose (k - 1) : ℝ) *
          smallThreshold n ^ (k - 1) *
          (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) *
          l1ControlFactor n * sliceDiscrepancy p q 1 := by
    rw [sum_powersetCard_sum_reindex (by omega)
      (fun i T ↦ (|(p i : ℝ) - (q i : ℝ)| / (1 - (p i : ℝ))) *
        (atomMass q T / (1 - (q i : ℝ))))]
    simp_rw [← Finset.mul_sum]
    have hi_bound (i : Fin n) :
        (|(p i : ℝ) - (q i : ℝ)| / (1 - (p i : ℝ))) *
            (∑ T ∈ (Finset.univ.erase i).powersetCard (k - 1), atomMass q T / (1 - (q i : ℝ))) ≤
          ((n - 1).choose (k - 1) : ℝ) *
            smallThreshold n ^ (k - 1) *
            (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) *
            |(p i : ℝ) - (q i : ℝ)| := by
      have h1pi_pos : 0 < 1 - (p i : ℝ) := sub_pos.mpr (hp_lt i)
      have hdiv_le :
          |(p i : ℝ) - (q i : ℝ)| / (1 - (p i : ℝ)) ≤
            |(p i : ℝ) - (q i : ℝ)| / (1 - smallThreshold n) :=
        div_le_div_of_nonneg_left (abs_nonneg _) h1lam_pos (sub_le_sub_left (hp i) 1)
      have hpb := sum_powersetCard_erase_atomMass_div_le hn hq i hk2
      have hsum_nonneg :
          0 ≤ ∑ T ∈ (Finset.univ.erase i).powersetCard (k - 1), atomMass q T / (1 - (q i : ℝ)) :=
        Finset.sum_nonneg fun T _ ↦
          div_nonneg (atomMass_nonneg q T) (sub_nonneg.mpr (q i).2.2)
      have hdiv_nonneg : 0 ≤ |(p i : ℝ) - (q i : ℝ)| / (1 - smallThreshold n) :=
        div_nonneg (abs_nonneg _) h1lam_pos.le
      have hpow_eq :
          (1 - smallThreshold n) ^ (n - k) / (1 - smallThreshold n) =
            (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) := by
        calc (1 - smallThreshold n) ^ (n - k) / (1 - smallThreshold n)
            = (1 - smallThreshold n) ^ ((n - k : ℕ) : ℤ) /
                (1 - smallThreshold n) ^ (1 : ℤ) := by
              rw [zpow_natCast, zpow_one]
          _ = (1 - smallThreshold n) ^ (((n - k : ℕ) : ℤ) - 1) :=
              (zpow_sub₀ h1lam_pos.ne' _ _).symm
          _ = (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) := by
              rw [Nat.cast_sub hkn]
      calc (|(p i : ℝ) - (q i : ℝ)| / (1 - (p i : ℝ))) *
              (∑ T ∈ (Finset.univ.erase i).powersetCard (k - 1),
                atomMass q T / (1 - (q i : ℝ)))
          ≤ (|(p i : ℝ) - (q i : ℝ)| / (1 - smallThreshold n)) *
              (((n - 1).choose (k - 1) : ℝ) *
                smallThreshold n ^ (k - 1) * (1 - smallThreshold n) ^ (n - k)) :=
            mul_le_mul hdiv_le hpb hsum_nonneg hdiv_nonneg
        _ = ((n - 1).choose (k - 1) : ℝ) *
              smallThreshold n ^ (k - 1) *
              ((1 - smallThreshold n) ^ (n - k) / (1 - smallThreshold n)) *
              |(p i : ℝ) - (q i : ℝ)| := by ring
        _ = ((n - 1).choose (k - 1) : ℝ) *
              smallThreshold n ^ (k - 1) *
              (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) *
              |(p i : ℝ) - (q i : ℝ)| := by rw [hpow_eq]
    have hconst_nonneg :
        0 ≤ ((n - 1).choose (k - 1) : ℝ) *
          smallThreshold n ^ (k - 1) *
          (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) := by
      have h1 : 0 ≤ ((n - 1).choose (k - 1) : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ smallThreshold n ^ (k - 1) := pow_nonneg (smallThreshold_pos hn1).le _
      have h3 : 0 ≤ (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) :=
        zpow_nonneg h1lam_pos.le _
      positivity
    calc (∑ i : Fin n,
          (|(p i : ℝ) - (q i : ℝ)| / (1 - (p i : ℝ))) *
            ∑ T ∈ (Finset.univ.erase i).powersetCard (k - 1), atomMass q T / (1 - (q i : ℝ)))
        ≤ ∑ i : Fin n,
            ((n - 1).choose (k - 1) : ℝ) *
              smallThreshold n ^ (k - 1) *
              (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) *
              |(p i : ℝ) - (q i : ℝ)| := Finset.sum_le_sum fun i _ ↦ hi_bound i
      _ = ((n - 1).choose (k - 1) : ℝ) *
            smallThreshold n ^ (k - 1) *
            (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) *
            ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| := by rw [← Finset.mul_sum]
      _ ≤ ((n - 1).choose (k - 1) : ℝ) *
            smallThreshold n ^ (k - 1) *
            (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) *
            (l1ControlFactor n * sliceDiscrepancy p q 1) :=
          mul_le_mul_of_nonneg_left
            (sum_abs_le_l1ControlFactor_mul_sliceDiscrepancy_one hn hp hq) hconst_nonneg
      _ = ((n - 1).choose (k - 1) : ℝ) *
            smallThreshold n ^ (k - 1) *
            (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) *
            l1ControlFactor n * sliceDiscrepancy p q 1 := by ring
  have hcomb :
      (k : ℝ) * sliceDiscrepancy p q k ≤
        smallOddsBound n * ((n : ℝ) - (k : ℝ) + 1) * sliceDiscrepancy p q (k - 1) +
          ((n - 1).choose (k - 1) : ℝ) *
            smallThreshold n ^ (k - 1) *
            (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) *
            l1ControlFactor n * sliceDiscrepancy p q 1 :=
    hsum.trans (add_le_add hterm1 hterm2)
  have hdiv := div_le_div_of_nonneg_right hcomb hk_pos.le
  rw [mul_div_cancel_left₀ _ hk_pos.ne', add_div] at hdiv
  exact hdiv.trans_eq (by ring)

/-- **Lemma 4.5**, ratio form: for $n \ge 2$, $2 \le k \le n$, and
$p, q \in [0, \lambda_n]^n$ with $\Delta_1(p, q) > 0$,
\[
  \frac{\Delta_k(p, q)}{\Delta_1(p, q)}
  \le \frac{\beta_n (n - k + 1)}{k} \cdot \frac{\Delta_{k-1}(p, q)}{\Delta_1(p, q)}
    + \binom{n - 1}{k - 1} \lambda_n^{k - 1} (1 - \lambda_n)^{n - k - 1} \cdot \frac{K(n)}{k}.
\] -/
theorem sliceDiscrepancy_div_sliceDiscrepancy_one_le_of_small {n : ℕ} (hn : 2 ≤ n)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n)
    (hΔ1 : 0 < sliceDiscrepancy p q 1) :
    sliceDiscrepancy p q k / sliceDiscrepancy p q 1 ≤
      (smallOddsBound n * ((n : ℝ) - (k : ℝ) + 1) / (k : ℝ)) *
          (sliceDiscrepancy p q (k - 1) / sliceDiscrepancy p q 1) +
        ((n - 1).choose (k - 1) : ℝ) *
          smallThreshold n ^ (k - 1) *
          (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) *
          (l1ControlFactor n / (k : ℝ)) := by
  have hdiv := div_le_div_of_nonneg_right (sliceDiscrepancy_le_of_small hn hk2 hkn hp hq) hΔ1.le
  rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hΔ1.ne'] at hdiv
  exact hdiv

/-! ### Corollary 4.6: Universal slice bounds $\Delta_k \le B_k(n) \Delta_1$ -/

private lemma recursive_coeffs_eq {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) :
    smallOddsBound n * ((n : ℝ) - (k : ℝ) + 1) / (k : ℝ) =
      ((n : ℝ) - (k : ℝ) + 1) / ((k : ℝ) * (2 * (n : ℝ) - 1)) ∧
    ((n - 1).choose (k - 1) : ℝ) *
        smallThreshold n ^ (k - 1) *
        (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) *
        (l1ControlFactor n / (k : ℝ)) =
      ((n - 1).choose (k - 1) : ℝ) *
        (1 / (2 * (n : ℝ) - 1)) ^ (k - 1) * (2 / (k : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1lam_pos : 0 < 1 - smallThreshold n := one_sub_smallThreshold_pos hn1
  refine ⟨?_, ?_⟩
  · rw [smallOddsBound_def]
    field_simp [h2n1_pos.ne', hk_pos.ne']
  · have hlam_div :
        smallThreshold n ^ (k - 1) / (1 - smallThreshold n) ^ (k - 1) =
          (1 / (2 * (n : ℝ) - 1)) ^ (k - 1) := by
      rw [← div_pow, ← smallOddsBound_eq_div hn1, smallOddsBound_def]
    have hpow_z :
        (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) /
            (1 - smallThreshold n) ^ ((n - 1 : ℕ) : ℤ) =
          (1 - smallThreshold n) ^ (-(k : ℤ)) := by
      rw [← zpow_sub₀ h1lam_pos.ne']
      congr 1
      push_cast [Nat.cast_sub hn1]
      ring
    have hz_neg :
        (1 - smallThreshold n) ^ (-(k : ℤ)) =
          ((1 - smallThreshold n) ^ (k - 1))⁻¹ * (1 - smallThreshold n)⁻¹ := by
      rw [zpow_neg, zpow_natCast, ← mul_inv, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have h1lam_inv : (1 - smallThreshold n)⁻¹ * ((2 * (n : ℝ) - 1) / (n : ℝ)) = 2 := by
      rw [one_sub_smallThreshold_eq hn1, inv_div]
      field_simp [hn_pos.ne', h2n1_pos.ne']
    rw [l1ControlFactor_def]
    calc ((n - 1).choose (k - 1) : ℝ) *
            smallThreshold n ^ (k - 1) *
            (1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) *
            ((2 * (n : ℝ) - 1) / ((n : ℝ) * (1 - smallThreshold n) ^ (n - 1)) / (k : ℝ))
        = ((n - 1).choose (k - 1) : ℝ) * smallThreshold n ^ (k - 1) *
            ((1 - smallThreshold n) ^ ((n : ℤ) - (k : ℤ) - 1) /
              (1 - smallThreshold n) ^ ((n - 1 : ℕ) : ℤ)) *
            (((2 * (n : ℝ) - 1) / (n : ℝ)) / (k : ℝ)) := by
          rw [zpow_natCast]
          ring
      _ = ((n - 1).choose (k - 1) : ℝ) *
            (smallThreshold n ^ (k - 1) / (1 - smallThreshold n) ^ (k - 1)) *
            ((1 - smallThreshold n)⁻¹ * ((2 * (n : ℝ) - 1) / (n : ℝ))) / (k : ℝ) := by
          rw [hpow_z, hz_neg]
          ring
      _ = ((n - 1).choose (k - 1) : ℝ) *
            (1 / (2 * (n : ℝ) - 1)) ^ (k - 1) * (2 / (k : ℝ)) := by
          rw [hlam_div, h1lam_inv]
          ring

/-- **Corollary 4.6**: for every $n \ge 2$, every $k \in \{2, \dots,
n\}$, and every $p, q \in [0, \lambda_n]^n$,
\[
  \Delta_k(p, q) \le B_k(n)\,\Delta_1(p, q).
\] -/
theorem sliceDiscrepancy_le_sliceBoundCoeff_mul_of_small {n : ℕ} (hn : 2 ≤ n)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n) :
    sliceDiscrepancy p q k ≤ sliceBoundCoeff n k * sliceDiscrepancy p q 1 := by
  induction k, hk2 using Nat.le_induction with
  | base =>
    rw [sliceBoundCoeff_two hn]
    exact sliceDiscrepancy_two_le_of_small hn hp hq
  | succ k hk2 ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have ihk := ih hkn'
    have hrec := sliceDiscrepancy_le_of_small hn (by omega : 2 ≤ k + 1) hkn hp hq
    obtain ⟨hc1, hc2⟩ := recursive_coeffs_eq hn (by omega : 2 ≤ k + 1)
    rw [hc1, hc2, Nat.add_sub_cancel] at hrec
    rw [sliceBoundCoeff_of_two_le n (by omega : 2 ≤ k + 1), Nat.add_sub_cancel]
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hnum_nonneg : 0 ≤ (n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
      linarith
    have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * (2 * (n : ℝ) - 1) := by positivity
    have hmul :
        (((n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) * (2 * (n : ℝ) - 1))) *
            sliceDiscrepancy p q k ≤
          (((n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) * (2 * (n : ℝ) - 1))) *
            (sliceBoundCoeff n k * sliceDiscrepancy p q 1) :=
      mul_le_mul_of_nonneg_left ihk (div_nonneg hnum_nonneg hden_pos.le)
    calc sliceDiscrepancy p q (k + 1)
        ≤ (((n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) * (2 * (n : ℝ) - 1))) *
              sliceDiscrepancy p q k +
            ((n - 1).choose k : ℝ) *
              (1 / (2 * (n : ℝ) - 1)) ^ k * (2 / ((k + 1 : ℕ) : ℝ)) * sliceDiscrepancy p q 1 :=
          hrec
      _ ≤ (((n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) * (2 * (n : ℝ) - 1))) *
              (sliceBoundCoeff n k * sliceDiscrepancy p q 1) +
            ((n - 1).choose k : ℝ) *
              (1 / (2 * (n : ℝ) - 1)) ^ k * (2 / ((k + 1 : ℕ) : ℝ)) * sliceDiscrepancy p q 1 :=
          add_le_add hmul le_rfl
      _ = ((((n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) * (2 * (n : ℝ) - 1))) *
              sliceBoundCoeff n k +
            ((n - 1).choose k : ℝ) *
              (1 / (2 * (n : ℝ) - 1)) ^ k * (2 / ((k + 1 : ℕ) : ℝ))) * sliceDiscrepancy p q 1 := by
          ring

/-! ### Theorem 4.9 and Theorem 1.2: Small-regime total variation bounds -/

/-- **Theorem 4.9**: for every $n \ge 2$ and every $p, q \in [0, \lambda_n]^n$,
\[
  \sum_{k = 2}^n \Delta_k(p, q) \le \frac{n - 1}{n}\,\Delta_1(p, q).
\] -/
theorem sum_sliceDiscrepancy_two_le_of_small {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n) :
    ∑ k ∈ Finset.Icc 2 n, sliceDiscrepancy p q k ≤
      (((n : ℝ) - 1) / (n : ℝ)) * sliceDiscrepancy p q 1 := by
  calc ∑ k ∈ Finset.Icc 2 n, sliceDiscrepancy p q k
      ≤ ∑ k ∈ Finset.Icc 2 n, sliceBoundCoeff n k * sliceDiscrepancy p q 1 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn⟩
        exact sliceDiscrepancy_le_sliceBoundCoeff_mul_of_small hn hk2 hkn hp hq
    _ = (∑ k ∈ Finset.Icc 2 n, sliceBoundCoeff n k) * sliceDiscrepancy p q 1 := by
        rw [← Finset.sum_mul]
    _ = (((n : ℝ) - 1) / (n : ℝ)) * sliceDiscrepancy p q 1 := by
        rw [sum_sliceBoundCoeff hn]

/-- Combined Hamming-slice bound in the small regime ($n \ge 2$, $p, q \in [0, \lambda_n]^n$):
$\sum_{k = 0}^n \Delta_k(p, q) \le \left(4 - \frac{2}{n}\right)\Delta_1(p, q)$. -/
theorem sum_sliceDiscrepancy_le_of_small {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n) :
    ∑ k ∈ Finset.range (n + 1), sliceDiscrepancy p q k ≤
      (4 - 2 / (n : ℝ)) * sliceDiscrepancy p q 1 := by
  have hsplit :
      ∑ k ∈ Finset.range (n + 1), sliceDiscrepancy p q k =
        sliceDiscrepancy p q 0 + sliceDiscrepancy p q 1 +
          ∑ k ∈ Finset.Icc 2 n, sliceDiscrepancy p q k := by
    have hn_eq : n + 1 = (n - 1) + 2 := by omega
    rw [hn_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    have hIcc : Finset.Icc 2 n = Finset.Ico 2 (n + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hrange_eq : n + 1 - 2 = n - 1 := by omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range, hrange_eq]
    have hidx :
        ∑ x ∈ Finset.range (n - 1), sliceDiscrepancy p q (x + 1 + 1) =
          ∑ x ∈ Finset.range (n - 1), sliceDiscrepancy p q (2 + x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      omega
    rw [hidx]
    ring
  have h0 := sliceDiscrepancy_zero_le_div_mul_of_small hn hp hq
  have h2 := sum_sliceDiscrepancy_two_le_of_small hn hp hq
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff :
      ((2 * (n : ℝ) - 1) / (n : ℝ)) * sliceDiscrepancy p q 1 + sliceDiscrepancy p q 1 +
          (((n : ℝ) - 1) / (n : ℝ)) * sliceDiscrepancy p q 1 =
        (4 - 2 / (n : ℝ)) * sliceDiscrepancy p q 1 := by
    field_simp [hn_ne]
    ring
  rw [hsplit]
  linarith

/-- **Theorem 1.2**, in terms of `sliceDiscrepancy p q 1`: for every
$n \ge 2$ and every $p, q \in [0, \frac{1}{2n}]^n$,
\[
  \frac{1}{2}\,\Delta_1(p, q)
  \le \mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q))
  \le \left(2 - \frac{1}{n}\right)\Delta_1(p, q).
\] -/
theorem probTvDist_bernoulliProdMeasure_small_bounds {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ 1 / (2 * (n : ℝ)))
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ 1 / (2 * (n : ℝ))) :
    (1 / 2 : ℝ) * sliceDiscrepancy p q 1 ≤
        probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ∧
      probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≤
        (2 - 1 / (n : ℝ)) * sliceDiscrepancy p q 1 := by
  refine ⟨half_sliceDiscrepancy_le_probTvDist_bernoulliProdMeasure p q 1, ?_⟩
  rw [probTvDist_bernoulliProdMeasure_eq_half_sum_sliceDiscrepancy]
  have hp' : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n :=
    fun i ↦ (hp i).trans_eq (smallThreshold_def n).symm
  have hq' : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n :=
    fun i ↦ (hq i).trans_eq (smallThreshold_def n).symm
  have hsum := sum_sliceDiscrepancy_le_of_small hn hp' hq'
  have hhalf : (1 / 2 : ℝ) * ((4 - 2 / (n : ℝ)) * sliceDiscrepancy p q 1) =
      (2 - 1 / (n : ℝ)) * sliceDiscrepancy p q 1 := by ring
  linarith

/-- **Theorem 1.2**, with explicit singleton-slice expansion
$\Delta_1(p, q) = \sum_{i = 1}^n |p_i \prod_{j \ne i}(1 - p_j) - q_i \prod_{j \ne i}(1 - q_j)|$.
-/
theorem probTvDist_bernoulliProdMeasure_small_bounds_sum {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ 1 / (2 * (n : ℝ)))
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ 1 / (2 * (n : ℝ))) :
    let delta1 :=
      ∑ i : Fin n,
        |(p i : ℝ) * (∏ j ∈ Finset.univ.erase i, (1 - (p j : ℝ))) -
          (q i : ℝ) * ∏ j ∈ Finset.univ.erase i, (1 - (q j : ℝ))|
    (1 / 2 : ℝ) * delta1 ≤ probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ∧
      probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≤
        (2 - 1 / (n : ℝ)) * delta1 := by
  dsimp only
  rw [← sliceDiscrepancy_one_eq_sum]
  exact probTvDist_bernoulliProdMeasure_small_bounds hn hp hq

/-! ### Non-vacuity witness strictly outside the tiny regime -/

/-- Concrete $n = 3$ witness $p, q : \mathrm{Fin}\,3 \to [0, 1]$ with distinct coordinates strictly
in the small-but-not-tiny annulus $(1 / 3^2, 1 / (2 \cdot 3)] = (1 / 9, 1 / 6]$, satisfying the
hypotheses of Theorem 1.2 with $p \ne q$ and $0 < \Delta_1(p, q)$. -/
theorem exists_small_regime_nontrivial_witness :
    ∃ p q : Fin 3 → unitInterval,
      Function.Injective p ∧
      (∀ i : Fin 3, 1 / (3 : ℝ) ^ 2 < (p i : ℝ)) ∧
      (∀ i : Fin 3, 1 / (3 : ℝ) ^ 2 < (q i : ℝ)) ∧
      (∀ i : Fin 3, (p i : ℝ) ≤ 1 / (2 * (3 : ℝ))) ∧
      (∀ i : Fin 3, (q i : ℝ) ≤ 1 / (2 * (3 : ℝ))) ∧
      p ≠ q ∧
      0 < sliceDiscrepancy p q 1 ∧
      0 < probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) := by
  let p : Fin 3 → unitInterval :=
    ![⟨1 / 6, by norm_num⟩, ⟨1 / 7, by norm_num⟩, ⟨1 / 8, by norm_num⟩]
  let q : Fin 3 → unitInterval :=
    ![⟨1 / 7, by norm_num⟩, ⟨1 / 8, by norm_num⟩, ⟨2 / 17, by norm_num⟩]
  have hp_inj : Function.Injective p := by
    intro i j hij
    have hval : (p i : ℝ) = (p j : ℝ) := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hp_gt : ∀ i : Fin 3, 1 / (3 : ℝ) ^ 2 < (p i : ℝ) := by
    intro i; fin_cases i <;> norm_num [p]
  have hq_gt : ∀ i : Fin 3, 1 / (3 : ℝ) ^ 2 < (q i : ℝ) := by
    intro i; fin_cases i <;> norm_num [q]
  have hp_small : ∀ i : Fin 3, (p i : ℝ) ≤ 1 / (2 * (3 : ℝ)) := by
    intro i; fin_cases i <;> norm_num [p]
  have hq_small : ∀ i : Fin 3, (q i : ℝ) ≤ 1 / (2 * (3 : ℝ)) := by
    intro i; fin_cases i <;> norm_num [q]
  have hpq_ne : p ≠ q := by
    intro heq
    have h0 : (p 0 : ℝ) = (q 0 : ℝ) := congrArg (fun f : Fin 3 → unitInterval ↦ (f 0 : ℝ)) heq
    norm_num [p, q] at h0
  have hΔ1_pos : 0 < sliceDiscrepancy p q 1 := by
    by_contra hle
    push Not at hle
    have hzero : sliceDiscrepancy p q 1 = 0 := le_antisymm hle (sliceDiscrepancy_nonneg p q 1)
    have hp_th : ∀ i : Fin 3, (p i : ℝ) ≤ smallThreshold 3 :=
      fun i ↦ (hp_small i).trans_eq (smallThreshold_def 3).symm
    have hq_th : ∀ i : Fin 3, (q i : ℝ) ≤ smallThreshold 3 :=
      fun i ↦ (hq_small i).trans_eq (smallThreshold_def 3).symm
    exact hpq_ne (eq_of_sliceDiscrepancy_one_eq_zero (by decide) hp_th hq_th hzero)
  have htv_pos : 0 < probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) := by
    have hlb := (probTvDist_bernoulliProdMeasure_small_bounds (by decide) hp_small hq_small).1
    linarith
  exact ⟨p, q, hp_inj, hp_gt, hq_gt, hp_small, hq_small, hpq_ne, hΔ1_pos, htv_pos⟩

end Papers.arxiv_2602_21828
