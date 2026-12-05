module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Parity of parts and
   excludant statistics in partitions", arXiv:2603.13915v1, https://arxiv.org/abs/2603.13915.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13915.GenFunOddHelpers

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bivariate Generating Functions and Divisibility of Even Parts Modulo 4

Formalizes Theorem `\label{thm_meex-4e}` from Section 3 of `arXiv:2603.13915v1`, equating
$p_{od,e}(n, j)$ (partitions in $\mathcal{P}_{od}(n)$ with $j$ even parts exceeding their
minimal even excludant) to $p_{4,e}(n, j)$ (partitions whose even parts are multiples of $4$ with
$j$ even parts), together with the counterexample `pOdEAll_ne_pFourE` for the literal prose
reading omitting the word "even".

## Main declarations

- `hasSum_pOdE_series`, `pOdE_qSeries_eq_inv_prod`, `hasSum_pFourE`, `pOdE_eq_pFourE`: bivariate
  generating functions, Heine limit, and $p_{od,e}(n, j) = p_{4,e}(n, j)$ (`\label{thm_meex-4e}`).
- `pOdEAll_ne_pFourE`: counterexample at $(n, j) = (3, 1)$ when odd parts above $\mathrm{meex}$ are
  counted.

## Source correspondence

Corresponds to `\label{thm_meex-4e}` and Section 3 (`\label{sec3}`) of
`MexNew6.tex` (`arXiv:2603.13915v1`).
-/

public section

open Filter Finset Complex
open scoped Topology

namespace Papers.arxiv_2603_13915

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

private lemma norm_pow4_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 4‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-! ### 5. Bivariate Generating Functions and Theorem `\label{thm_meex-4e}` -/

private lemma card_filter_lt_le_of_partition {n : ℕ} (p : n.Partition) (P : ℕ → Prop)
    [DecidablePred P] : (p.parts.filter P).card ≤ n := by
  have h1 := Multiset.card_le_card (Multiset.filter_le P p.parts)
  have h2 : p.parts.card ≤ p.parts.sum := by
    simpa using Multiset.card_nsmul_le_sum fun x hx ↦ p.parts_pos hx
  rw [p.parts_sum] at h2; omega

private lemma card_filter_multiset_eq_sum_toFinset (m : Multiset ℕ) (P : ℕ → Prop)
    [DecidablePred P] : (m.filter P).card = ∑ i ∈ m.toFinset.filter P, m.count i := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hsub : s.toFinset.filter P ⊆ (a ::ₘ s).toFinset.filter P := fun x hx ↦ by
      rw [Finset.mem_filter, Multiset.mem_toFinset] at hx ⊢
      exact ⟨Multiset.mem_cons_of_mem hx.1, hx.2⟩
    have hsum_s : (∑ i ∈ (a ::ₘ s).toFinset.filter P, s.count i) =
        ∑ i ∈ s.toFinset.filter P, s.count i := (Finset.sum_subset hsub fun x hx hnx ↦ by
      rw [Finset.mem_filter, Multiset.mem_toFinset] at hx hnx
      exact Multiset.count_eq_zero_of_notMem fun hxs ↦ hnx ⟨hxs, hx.2⟩).symm
    have hcount : ∀ i : ℕ, (a ::ₘ s).count i = s.count i + if i = a then 1 else 0 := fun i ↦ by
      by_cases hia : i = a
      · subst hia; simp
      · rw [Multiset.count_cons_of_ne hia, ite_eq_right hia, add_zero]
    simp_rw [hcount, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
      Multiset.mem_toFinset, Multiset.mem_cons_self, true_and]
    rw [hsum_s, ← ih]; by_cases hP : P a <;> simp [hP]

private lemma slice_hasSum_pOdE (m : ℕ) {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ ≤ 1) :
    HasSum (fun r : ℕ ↦
        (∑ p ∈ (oddDistinct r).filter (fun p ↦ 2 * (m + 1) ∉ p.parts),
          w ^ ((p.parts.filter fun x ↦ Even x ∧ 2 * (m + 1) < x).card)) * q ^ r)
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 2) *
        (TauCeti.qPochhammer (w * q ^ 4) (q ^ 2) m / TauCeti.qPochhammer (q ^ 2) (q ^ 2) m)) := by
  let wt : ℕ → ℕ → ℂ := fun i c ↦
    if Odd i then (if c = 1 then 1 else 0)
    else if i = 2 * (m + 1) then 0 else if 2 * (m + 1) < i then w ^ c else 1
  have hmain := hasSum_partition_parity_weight_eq_tprod wt zero_le_one hq (by simpa using hq)
    fun i _ c _ ↦ by simp only [wt, one_pow]; split_ifs <;> simp [pow_le_one₀ (norm_nonneg w) hw]
  have hcoeff : ∀ r : ℕ, (∑ p : r.Partition, p.parts.toFinsupp.prod wt) =
        ∑ p ∈ (oddDistinct r).filter (fun p ↦ 2 * (m + 1) ∉ p.parts),
          w ^ ((p.parts.filter fun x ↦ Even x ∧ 2 * (m + 1) < x).card) := fun r ↦ by
    rw [Finset.sum_filter, oddDistinct_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : (∀ i ∈ p.parts, Odd i → p.parts.count i ≤ 1) ∧ 2 * (m + 1) ∉ p.parts
    · rw [ite_eq_left hp.1, ite_eq_left hp.2, Finsupp.prod, Multiset.toFinsupp_support]
      have hgt_prod : (∏ i ∈ p.parts.toFinset, wt i (p.parts.toFinsupp i)) =
          ∏ i ∈ p.parts.toFinset.filter (fun i ↦ Even i ∧ 2 * (m + 1) < i),
            w ^ (p.parts.count i) := by
        rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Multiset.mem_toFinset] at hi; simp only [wt, Multiset.toFinsupp_apply]
        by_cases hodd : Odd i
        · have hc1 := le_antisymm (hp.1 i hi hodd) (Multiset.count_pos.mpr hi)
          simp [hodd, hc1, Nat.not_even_iff_odd.mpr hodd]
        · have hev := Nat.not_odd_iff_even.mp hodd
          have hne2m : i ≠ 2 * (m + 1) := fun h ↦ hp.2 (h ▸ hi)
          by_cases hgt : 2 * (m + 1) < i <;> simp [hodd, hev, hne2m, hgt]
      rw [hgt_prod, Finset.prod_pow_eq_pow_sum, card_filter_multiset_eq_sum_toFinset]
    · simp only [Finsupp.prod, Multiset.toFinsupp_support]
      by_cases h1 : ∀ i ∈ p.parts, Odd i → p.parts.count i ≤ 1
      · have hmem2m : 2 * (m + 1) ∈ p.parts := by by_contra h2; exact hp ⟨h1, h2⟩
        rw [ite_eq_left h1, ite_eq_right (fun h2 ↦ hp ⟨h1, h2⟩)]
        refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hmem2m) ?_
        have hne_odd : ¬ Odd (2 * (m + 1)) := Nat.not_odd_iff_even.mpr ⟨m + 1, by ring⟩
        simp [wt, hne_odd]
      · rw [ite_eq_right h1]; push Not at h1; obtain ⟨i, hi, hodd, _⟩ := h1
        refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hi) ?_
        simp only [wt, Multiset.toFinsupp_apply, ite_eq_left hodd,
          ite_eq_right (by omega : p.parts.count i ≠ 1)]
  have hq2 := norm_sq_lt_one hq
  have hodd_prod : (∏' k : ℕ, (1 + ∑' c : ℕ, wt (2 * k + 1) (c + 1) *
        q ^ ((2 * k + 1) * (c + 1)))) = TauCeti.qPochhammerInf (-q) (q ^ 2) := by
    have hterm : ∀ k : ℕ, (1 + ∑' c : ℕ, wt (2 * k + 1) (c + 1) * q ^ ((2 * k + 1) * (c + 1))) =
        1 + q * (q ^ 2) ^ k := fun k ↦ by
      have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩; congr 1; rw [tsum_eq_single 0]
      · simp only [wt, ite_eq_left hodd, zero_add, ite_true, one_mul, mul_one]
        rw [← pow_mul, ← pow_succ']
      · intro c hc; simp [wt, hodd, hc]
    simp_rw [hterm]; exact (qPochhammerInf_neg_eq_tprod hq2).symm
  let f : ℕ → ℂ := fun k ↦ 1 + ∑' c : ℕ, wt (2 * k + 2) (c + 1) * q ^ ((2 * k + 2) * (c + 1))
  have hf_val : ∀ k : ℕ, f k =
      if k < m then (1 - q ^ 2 * (q ^ 2) ^ k)⁻¹
      else if k = m then 1
      else (1 - (w * q ^ 4 * (q ^ 2) ^ m) * (q ^ 2) ^ (k - (m + 1)))⁻¹ := fun k ↦ by
    dsimp only [f]
    have hnotodd : ¬ Odd (2 * k + 2) := Nat.not_odd_iff_even.mpr ⟨k + 1, by ring⟩
    split_ifs with hlt heq
    · have hts : (∑' c : ℕ, wt (2 * k + 2) (c + 1) * q ^ ((2 * k + 2) * (c + 1))) =
          ∑' c : ℕ, q ^ ((2 * k + 2) * (c + 1)) :=
        tsum_congr fun c ↦ by simp [wt, hnotodd, show 2 * k + 2 ≠ 2 * (m + 1) by omega,
          show ¬ (2 * (m + 1) < 2 * k + 2) by omega]
      rw [hts, one_add_tsum_pow_succ_eq_inv hq (m := 2 * k + 2) (by omega)]
      congr 2; rw [← pow_mul, ← pow_add]; congr 1; ring
    · rw [show (fun c : ℕ ↦ wt (2 * k + 2) (c + 1) * q ^ ((2 * k + 2) * (c + 1))) = fun _ ↦ 0 from
        funext fun c ↦ by simp [wt, show 2 * k + 2 = 2 * (m + 1) by omega], tsum_zero, add_zero]
    · have hts : (∑' c : ℕ, wt (2 * k + 2) (c + 1) * q ^ ((2 * k + 2) * (c + 1))) =
          ∑' c : ℕ, (w * q ^ (2 * k + 2)) * (w * q ^ (2 * k + 2)) ^ c := tsum_congr fun c ↦ by
        simp only [wt, ite_eq_right hnotodd, ite_eq_right (show 2 * k + 2 ≠ 2 * (m + 1) by omega),
          ite_eq_left (show 2 * (m + 1) < 2 * k + 2 by omega)]
        rw [← pow_succ', mul_pow, pow_mul]
      rw [hts, one_add_tsum_mul_pow_eq_inv (norm_mul_pow_lt_one hq hw (a := 2 * k + 2) (by omega))]
      congr 2; rw [show 2 * k + 2 = 4 + 2 * m + 2 * (k - (m + 1)) by omega,
        pow_add, pow_add, pow_mul, pow_mul]; ring
  have heven_prod : (∏' k : ℕ, f k) =
      TauCeti.qPochhammer (w * q ^ 4) (q ^ 2) m /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 2)) := by
    have hshift_f : (fun j : ℕ ↦ f (j + (m + 1))) =
        fun j : ℕ ↦ (1 - (w * q ^ 4 * (q ^ 2) ^ m) * (q ^ 2) ^ j)⁻¹ := by
      ext j; rw [hf_val (j + (m + 1)), ite_eq_right (by omega : ¬ (j + (m + 1) < m)),
        ite_eq_right (by omega : j + (m + 1) ≠ m), Nat.add_sub_cancel]
    have hwq4_lt : ‖w * q ^ 4‖ < 1 := norm_mul_pow_lt_one hq hw (a := 4) (by omega)
    have hwq_m_lt : ‖w * q ^ 4 * (q ^ 2) ^ m‖ < 1 := by
      rw [norm_mul, norm_pow]; exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq2.le)
        (norm_nonneg _)).trans_lt (by linarith)
    have hne_c := mul_pow_ne_one_of_norm_lt_one hwq_m_lt hq2
    have hmult_tail : Multipliable fun j : ℕ ↦ f (j + (m + 1)) := by
      rw [hshift_f]; exact multipliable_inv_one_sub_mul_pow hq2 hne_c
    have hfin_prod : (∏ i ∈ Finset.range (m + 1), f i) =
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m)⁻¹ := by
      rw [Finset.prod_range_succ, hf_val m]
      simp only [lt_irrefl, ↓reduceIte, mul_one, TauCeti.qPochhammer_def, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun k hk ↦ by rw [hf_val k, ite_eq_left (Finset.mem_range.mp hk)]
    rw [← hmult_tail.prod_mul_tprod_nat_mul', hfin_prod, hshift_f,
      (inv_qPochhammerInf_eq_tprod hq2 hne_c).symm]
    have hwq4_inf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hwq4_lt
    have hqq_ne := qPochhammer_ne_zero_of_norm_lt_one hq2 hq2 m
    rw [qPochhammerInf_shift_div hq2 hwq4_inf_ne m]; field_simp [hwq4_inf_ne, hqq_ne]
  rw [hodd_prod, show (∏' k : ℕ, (1 + ∑' c : ℕ, wt (2 * k + 2) (c + 1) *
    q ^ ((2 * k + 2) * (c + 1)))) = ∏' k : ℕ, f k from rfl, heven_prod] at hmain
  rw [show TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 2) *
      (TauCeti.qPochhammer (w * q ^ 4) (q ^ 2) m / TauCeti.qPochhammer (q ^ 2) (q ^ 2) m) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) * (TauCeti.qPochhammer (w * q ^ 4) (q ^ 2) m /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 2))) by
    ring]
  exact hmain.congr_fun fun r ↦ by rw [hcoeff r]

private lemma pOdE_poly_eq_sum_slice (n : ℕ) (w : ℂ) :
    (∑ j ∈ Finset.range (n + 1), (pOdE n j : ℂ) * w ^ j) =
      ∑ m ∈ Finset.range (n + 1),
        if m * (m + 1) ≤ n then
          ∑ p ∈ (oddDistinct (n - m * (m + 1))).filter (fun p ↦ 2 * (m + 1) ∉ p.parts),
            w ^ ((p.parts.filter fun x ↦ Even x ∧ 2 * (m + 1) < x).card)
        else 0 := by
  have hfib : (∑ j ∈ Finset.range (n + 1), (pOdE n j : ℂ) * w ^ j) =
      ∑ p ∈ oddDistinct n, w ^ ((p.parts.filter fun x ↦ Even x ∧ meex p < x).card) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : n.Partition ↦ (p.parts.filter fun x ↦ Even x ∧ meex p < x).card)
      (f := fun p : n.Partition ↦ w ^ ((p.parts.filter fun x ↦ Even x ∧ meex p < x).card))
      fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_filter_lt_le_of_partition p _))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul, pOdE_def]
  rw [hfib, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
    (g := fun p : n.Partition ↦ meex p / 2 - 1)
    (f := fun p : n.Partition ↦ w ^ ((p.parts.filter fun x ↦ Even x ∧ meex p < x).card))
    (fun p _ ↦ Finset.mem_range.mpr (by
      rcases even_meex p with ⟨r, hr⟩; have hr_pos : 0 < r := by have := two_le_meex p; omega
      suffices hr_le : r ≤ n + 1 by omega
      by_contra hgt; have := Nat.Partition.le_of_mem_parts
        (mem_of_pos_even_lt_meex (p := p) (k := n) (by omega)); omega))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfilt : (oddDistinct n).filter (fun p ↦ meex p / 2 - 1 = m) =
      (oddDistinct n).filter (fun p ↦ meex p = 2 * (m + 1)) := by
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, hm⟩ ↦ by
        rcases even_meex p with ⟨r, hr⟩; have := two_le_meex p; exact ⟨hp, by omega⟩,
      fun ⟨hp, hm⟩ ↦ ⟨hp, by omega⟩⟩
  rw [hfilt]
  let S := (Finset.range m).image (fun j ↦ 2 * (j + 1))
  have hSpos : ∀ x ∈ S, 0 < x := fun _ hx ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; omega
  have hSeven : ∀ x ∈ S, Even x := fun _ hx ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨j + 1, by ring⟩
  have hnotS : 2 * (m + 1) ∉ S := fun him ↦ by
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp him; have := Finset.mem_range.mp hj; omega
  rw [sum_oddDistinct_slice hSpos (sum_image_pos_even_range m) (fun p ↦ meex p = 2 * (m + 1))
    (fun _ q ↦ 2 * (m + 1) ∉ q.parts)
    (fun p ↦ w ^ ((p.parts.filter fun x ↦ Even x ∧ meex p < x).card))
    (fun p hm x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact (meex_eq_iff.mp hm).2 j (Finset.mem_range.mp hj))
    (fun h q ↦ by
      rw [oddDistinct_addFinsetParts_iff_of_even hSpos hSeven _ h q]
      refine ⟨fun ⟨hq, hnot2⟩ ↦ ⟨hq, meex_eq_iff.mpr ⟨?_, fun j hj ↦ ?_⟩⟩,
        fun ⟨hq, hm⟩ ↦ ⟨hq, fun hm2 ↦ (meex_eq_iff.mp hm).1 (Multiset.mem_add.mpr (Or.inl hm2))⟩⟩
      · rw [← Multiset.count_eq_zero, addFinsetParts_count,
          ite_eq_right hnotS, add_zero, Multiset.count_eq_zero]; exact hnot2
      · exact Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))))]
  split_ifs with h
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hmeex_q : meex (addFinsetParts hSpos (sum_image_pos_even_range m) h q) = 2 * (m + 1) := by
      rw [meex_eq_iff]; refine ⟨?_, fun j hj ↦ Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))))⟩
      rw [← Multiset.count_eq_zero, addFinsetParts_count,
        ite_eq_right hnotS, add_zero, Multiset.count_eq_zero]; exact (Finset.mem_filter.mp hq).2
    have hS_filt : (S.val.filter fun x ↦ Even x ∧ 2 * (m + 1) < x) = 0 := by
      rw [Multiset.filter_eq_nil]; intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
      have := Finset.mem_range.mp hj; omega
    rw [hmeex_q, show (addFinsetParts hSpos (sum_image_pos_even_range m) h q).parts =
      q.parts + S.val from rfl, Multiset.filter_add, hS_filt, add_zero]
  · rfl

/-- Bivariate $q$-series generating function of $p_{od,e}(n, j)$ (`\label{thm_meex-4e}`, first
identity in `MexNew6.tex`, line 1021): for $\lVert q \rVert < 1$ and $\lVert w \rVert \le 1$,
$\sum_{n=0}^{\infty} \left(\sum_{j=0}^{n} p_{od,e}(n, j) w^j\right) q^n =
\frac{(-q; q^2)_\infty}{(w q^4; q^2)_\infty}
\sum_{m=0}^{\infty} \frac{q^{m(m+1)} (w q^4; q^2)_m}{(q^2; q^2)_m}$. -/
theorem hasSum_pOdE_series {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), (pOdE n j : ℂ) * w ^ j) * q ^ n)
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 2) *
        ∑' m : ℕ, q ^ (m * (m + 1)) * TauCeti.qPochhammer (w * q ^ 4) (q ^ 2) m /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) m) := by
  have hq2 := norm_sq_lt_one hq
  let c₀ : ℕ → ℕ → ℂ := fun m r ↦
    ∑ p ∈ (oddDistinct r).filter (fun p ↦ 2 * (m + 1) ∉ p.parts),
      w ^ ((p.parts.filter fun x ↦ Even x ∧ 2 * (m + 1) < x).card)
  let M : ℕ → ℕ := fun m ↦ m * (m + 1)
  let G : ℕ → ℂ := fun m ↦
    TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 2) *
      (TauCeti.qPochhammer (w * q ^ 4) (q ^ 2) m / TauCeti.qPochhammer (q ^ 2) (q ^ 2) m)
  let H : ℕ → ℂ := fun n ↦ ∑ j ∈ Finset.range (n + 1), (pOdE n j : ℂ) * w ^ j
  have hM : ∀ m : ℕ, m ≤ M m := fun m ↦ by dsimp only [M]; nlinarith
  have hsumm : Summable fun m : ℕ ↦
      q ^ (m * (m + 1)) * TauCeti.qPochhammer (w * q ^ 4) (q ^ 2) m /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) m :=
    summable_div_qPochhammer_of_norm_le hq2
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
      (norm_nonneg q) hq (hB := Real.exp_nonneg _) fun m ↦ by
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul (QCalculus.norm_qPochhammer_le_exp (w * q ^ 4) hq2 m)
          (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith))
          (by positivity) (Real.exp_nonneg _)
  exact hasSum_tsum_shift_of_summable_bound (c₀ := c₀) (M := M) (G := G) (H := H) hq
    (fun _ ↦ Nat.cast_nonneg _) (summable_pOd_norm hq) hM
    (fun m r ↦ show ‖c₀ m r‖ ≤ (pOd r : ℝ) by
      dsimp only [c₀]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg w) hw)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le, pOd_def]
      exact Finset.card_le_card (Finset.filter_subset _ _))
    (fun m ↦ slice_hasSum_pOdE m hq hw)
    (fun n ↦ by dsimp only [H]; rw [pOdE_poly_eq_sum_slice n w]; exact hasSum_ite_le_range hM)
    (by
      have hterm : ∀ m : ℕ, q ^ M m * G m =
          (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 2)) *
            (q ^ (m * (m + 1)) * TauCeti.qPochhammer (w * q ^ 4) (q ^ 2) m /
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) m) := fun m ↦ by dsimp only [M, G]; ring
      simp_rw [hterm]; exact hsumm.hasSum.mul_left _)

/-- **Heine limit transformation (`MexNew6.tex`, lines 1021–1030)**: for $\lVert q \rVert < 1$ and
$\lVert w \rVert \le 1$,
$\frac{(-q; q^2)_\infty}{(w q^4; q^2)_\infty}
\sum_{m=0}^{\infty} \frac{q^{m(m+1)} (w q^4; q^2)_m}{(q^2; q^2)_m} =
\frac{1}{(q; q^2)_\infty (w q^4; q^4)_\infty}$. -/
theorem pOdE_qSeries_eq_inv_prod {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ ≤ 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 2) *
        (∑' m : ℕ, q ^ (m * (m + 1)) * TauCeti.qPochhammer (w * q ^ 4) (q ^ 2) m /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) m) =
      1 / (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 4)) := by
  by_cases hq0 : q = 0
  · subst hq0; simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, TauCeti.qPochhammerInf_zero_right, sub_zero, div_one, one_mul]
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; have : 0 < m * (m + 1) := by have := Nat.pos_of_ne_zero hm; nlinarith
      simp [zero_pow this.ne']
  have hq2 := norm_sq_lt_one hq; have hq4 := norm_pow4_lt_one hq
  have heuler_neg : TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) =
      1 / TauCeti.qPochhammerInf q (q ^ 2) := by
    have hsplit := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
    rw [show (-q) * q = -q ^ 2 by ring] at hsplit; rw [← hsplit]
    exact eq_div_of_mul_eq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq)
      (euler_qPochhammerInf_identity hq)
  by_cases hw0 : w = 0
  · subst hw0
    simp only [zero_mul, TauCeti.qPochhammerInf_zero_left, div_one,
      TauCeti.qPochhammer_zero_left, mul_one]
    have htsum0 : (∑' m : ℕ, q ^ (m * (m + 1)) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) m) =
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
      refine (tsum_congr fun m ↦ ?_).trans (QCalculus.tsum_euler_qPochhammerInf hq2 (-q ^ 2))
      congr 1
      have hexp : 2 * m.choose 2 + 2 * m = m * (m + 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
        rcases m with _ | m <;> [simp; (rw [Nat.add_sub_cancel]; ring)]
      calc q ^ (m * (m + 1)) = ((-1 : ℂ) * (-1 : ℂ)) ^ m * q ^ (2 * m.choose 2 + 2 * m) := by
            norm_num [hexp]
        _ = (-1 : ℂ) ^ m * (q ^ 2) ^ m.choose 2 * (-q ^ 2) ^ m := by
            rw [mul_pow, pow_add, ← pow_mul, neg_eq_neg_one_mul (q ^ 2), mul_pow, ← pow_mul]; ring
    rw [htsum0, heuler_neg]
  · set Q : ℂ := q ^ 2; set b : ℂ := w * q ^ 4; have hQ_lt : ‖Q‖ < 1 := hq2
    have hb_lt : ‖b‖ < 1 := norm_mul_pow_lt_one hq hw (a := 4) (by omega)
    let A : ℕ → ℂ := fun N ↦ ((1 / 2 : ℝ) : ℂ) ^ (N + 1)
    have hA_le : ∀ N : ℕ, ‖A N‖ ≤ 1 / 2 := fun N ↦ by
      dsimp only [A]; rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have hA_ne : ∀ N : ℕ, A N ≠ 0 := fun N ↦ pow_ne_zero _ (by norm_num)
    have hA_tendsto : Tendsto A atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖((1 / 2 : ℝ) : ℂ)‖ < 1)).comp
        (tendsto_add_atTop_nat 1)
    have hheine : ∀ N : ℕ, QCalculus.phi21 (-Q / A N) b 0 Q (A N) =
        (TauCeti.qPochhammerInf b Q * TauCeti.qPochhammerInf (-Q) Q) /
          TauCeti.qPochhammerInf (A N) Q * QCalculus.phi21 0 (A N) (-Q) Q b := fun N ↦ by
      have h1 : (-Q / A N) * A N = -Q := div_mul_cancel₀ _ (hA_ne N)
      have htr := heine_transform (-Q / A N) (b := b) (c := 0) (q := Q) (z := A N)
        hQ_lt ((hA_le N).trans_lt (by norm_num)) hb_lt (mul_ne_zero hw0 (pow_ne_zero 4 hq0))
        (fun _ ↦ by simp) (fun k heq ↦ by
          rw [h1] at heq; exact mul_pow_ne_one_of_norm_lt_one (by simpa using hQ_lt) hQ_lt k heq)
      rwa [h1, zero_div b, TauCeti.qPochhammerInf_zero_left, one_mul] at htr
    obtain ⟨CQ, _, hCQ⟩ := exists_norm_inv_qPochhammer_le (a := Q) hQ_lt
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ_lt hQ_lt)
    obtain ⟨CnQ, _, hCnQ⟩ := exists_norm_inv_qPochhammer_le (a := -Q) hQ_lt
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ_lt (by simpa using hQ_lt))
    have hnum_prod : ∀ N m : ℕ, TauCeti.qPochhammer (-Q / A N) Q m * (A N) ^ m =
        ∏ j ∈ Finset.range m, (A N + Q ^ (j + 1)) := fun N m ↦ by
      induction m with | zero => simp | succ m ih =>
        rw [TauCeti.qPochhammer_succ, pow_succ, ← mul_assoc, mul_right_comm _ (1 - _), ih,
          Finset.prod_range_succ, mul_assoc]
        congr 1
        rw [sub_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ (hA_ne N), pow_succ']; ring
    have hprod_q : ∀ m : ℕ,
        (∏ j ∈ Finset.range m, ((0 : ℂ) + Q ^ (j + 1))) = q ^ (m * (m + 1)) := by
      intro m; simp only [zero_add]; induction m with | zero => simp | succ m ih =>
        rw [Finset.prod_range_succ, ih]; dsimp only [Q]; rw [← pow_mul, ← pow_add]; congr 1; ring
    have hlim_lhs : Tendsto (fun N : ℕ ↦ QCalculus.phi21 (-Q / A N) b 0 Q (A N)) atTop
        (𝓝 (∑' m : ℕ, q ^ (m * (m + 1)) * TauCeti.qPochhammer b Q m /
          TauCeti.qPochhammer Q Q m)) := by
      simp_rw [QCalculus.phi21_eq_tsum, TauCeti.qPochhammer_zero_left, mul_one]
      let K : ℝ := Real.exp (2 * ‖Q‖ / (1 - ‖Q‖)) * Real.exp (‖b‖ / (1 - ‖Q‖)) * CQ
      refine tendsto_tsum_of_dominated_convergence
        ((summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left K)
        (fun m ↦ ?_) (Eventually.of_forall fun N m ↦ ?_)
      · rw [show (fun N : ℕ ↦
            TauCeti.qPochhammer (-Q / A N) Q m * TauCeti.qPochhammer b Q m /
              TauCeti.qPochhammer Q Q m * (A N) ^ m) =
            fun N : ℕ ↦ (∏ j ∈ Finset.range m, (A N + Q ^ (j + 1))) *
              (TauCeti.qPochhammer b Q m / TauCeti.qPochhammer Q Q m) by
          ext N; rw [div_mul_eq_mul_div, mul_right_comm _ (TauCeti.qPochhammer b Q m),
            hnum_prod N m, mul_div_assoc]]
        have hlim_p := tendsto_finsetProd (f := fun j N ↦ A N + Q ^ (j + 1))
          (a := fun j ↦ (0 : ℂ) + Q ^ (j + 1)) (Finset.range m)
          fun _ _ ↦ hA_tendsto.add tendsto_const_nhds
        rw [hprod_q m] at hlim_p; simpa [div_eq_mul_inv, mul_assoc] using hlim_p.mul_const _
      · rw [div_mul_eq_mul_div, mul_right_comm _ (TauCeti.qPochhammer b Q m), hnum_prod N m,
          div_eq_mul_inv, norm_mul, norm_mul]
        have hp_le : ‖∏ j ∈ Finset.range m, (A N + Q ^ (j + 1))‖ ≤
            (1 / 2 : ℝ) ^ m * Real.exp (2 * ‖Q‖ / (1 - ‖Q‖)) := by
          rw [norm_prod]
          have hprod_le : (∏ j ∈ Finset.range m, ‖A N + Q ^ (j + 1)‖) ≤
              ∏ j ∈ Finset.range m, ((1 / 2 : ℝ) * Real.exp (2 * ‖Q‖ * ‖Q‖ ^ j)) := by
            induction m with | zero => simp | succ k ih =>
              rw [Finset.prod_range_succ, Finset.prod_range_succ]
              refine mul_le_mul ih ?_ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
              have h1 : ‖A N + Q ^ (k + 1)‖ ≤ (1 / 2 : ℝ) * (2 * ‖Q‖ * ‖Q‖ ^ k + 1) := by
                have := (norm_add_le (A N) (Q ^ (k + 1))).trans
                  (add_le_add (hA_le N) (by rw [norm_pow])); rw [pow_succ' ‖Q‖] at this; linarith
              exact h1.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num))
          refine hprod_le.trans ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum]
          gcongr; refine (Summable.sum_le_tsum (Finset.range m) (fun _ _ ↦ by positivity)
            ((summable_geometric_of_lt_one (norm_nonneg Q) hQ_lt).mul_left _)).trans_eq ?_
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg Q) hQ_lt]; ring
        exact (mul_le_mul (mul_le_mul hp_le (QCalculus.norm_qPochhammer_le_exp b hQ_lt m)
          (norm_nonneg _) (by positivity)) (hCQ m) (norm_nonneg _) (by positivity)).trans_eq
          (by dsimp only [K]; ring)
    have hlim_phi_rhs : Tendsto (fun N : ℕ ↦ QCalculus.phi21 0 (A N) (-Q) Q b) atTop
        (𝓝 (∑' m : ℕ, b ^ m / (TauCeti.qPochhammer Q Q m * TauCeti.qPochhammer (-Q) Q m))) := by
      simp_rw [QCalculus.phi21_eq_tsum, TauCeti.qPochhammer_zero_left, one_mul]
      let K : ℝ := Real.exp ((1 / 2 : ℝ) / (1 - ‖Q‖)) * CQ * CnQ
      refine tendsto_tsum_of_dominated_convergence
        ((summable_geometric_of_lt_one (norm_nonneg b) hb_lt).mul_left K)
        (fun m ↦ ?_) (Eventually.of_forall fun N m ↦ ?_)
      · have hlim_p : Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (A N) Q m) atTop (𝓝 1) := by
          have h1 := tendsto_finsetProd (Finset.range m) fun k _ ↦ by
            simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (hA_tendsto.mul_const (Q ^ k))
          rw [Finset.prod_const_one] at h1; simpa only [TauCeti.qPochhammer_def] using h1
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using (hlim_p.mul_const
          ((TauCeti.qPochhammer Q Q m)⁻¹ * (TauCeti.qPochhammer (-Q) Q m)⁻¹)).const_mul (b ^ m)
      · rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
        have hp_le := (QCalculus.norm_qPochhammer_le_exp (A N) hQ_lt m).trans
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hA_le N) (sub_pos.mpr hQ_lt).le))
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul hp_le (mul_le_mul (hCQ m) (hCnQ m) (norm_nonneg _) (by positivity))
            (by positivity) (Real.exp_nonneg _)) (pow_nonneg (norm_nonneg b) m)).trans_eq
          (by dsimp only [K]; ring)
    have hphi_eq : (∑' m : ℕ, q ^ (m * (m + 1)) * TauCeti.qPochhammer b Q m /
          TauCeti.qPochhammer Q Q m) =
        (TauCeti.qPochhammerInf b Q * TauCeti.qPochhammerInf (-Q) Q) *
          ∑' m : ℕ, b ^ m / (TauCeti.qPochhammer Q Q m * TauCeti.qPochhammer (-Q) Q m) := by
      have hrhs : Tendsto (fun N : ℕ ↦
          (TauCeti.qPochhammerInf b Q * TauCeti.qPochhammerInf (-Q) Q) /
            TauCeti.qPochhammerInf (A N) Q * QCalculus.phi21 0 (A N) (-Q) Q b) atTop
          (𝓝 ((TauCeti.qPochhammerInf b Q * TauCeti.qPochhammerInf (-Q) Q) *
            ∑' m : ℕ, b ^ m / (TauCeti.qPochhammer Q Q m * TauCeti.qPochhammer (-Q) Q m))) := by
        have hd := Tendsto.div
          (tendsto_const_nhds (x := TauCeti.qPochhammerInf b Q * TauCeti.qPochhammerInf (-Q) Q))
          (TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hQ_lt hA_tendsto) one_ne_zero
        rw [div_one] at hd; exact hd.mul hlim_phi_rhs
      simp_rw [hheine] at hlim_lhs; exact tendsto_nhds_unique hlim_lhs hrhs
    have hcauchy : (∑' m : ℕ, b ^ m / (TauCeti.qPochhammer Q Q m * TauCeti.qPochhammer (-Q) Q m)) =
        1 / TauCeti.qPochhammerInf b (q ^ 4) := by
      have hc := cauchy_qBinomial 0 hq4 hb_lt
      simp only [TauCeti.qPochhammer_zero_left, zero_mul, TauCeti.qPochhammerInf_zero_left,
        one_div_mul_eq_div] at hc
      refine (tsum_congr fun m ↦ ?_).trans hc
      rw [← QCalculus.qPochhammer_sq_sq Q Q m, show Q ^ 2 = q ^ 4 by dsimp only [Q]; ring]
    rw [hphi_eq, hcauchy]
    have hb_inf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ_lt hb_lt; dsimp only [Q, b]
    rw [div_eq_mul_inv, mul_assoc (TauCeti.qPochhammerInf (-q) (q ^ 2)),
      ← mul_assoc (TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 2))⁻¹,
      ← mul_assoc (TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 2))⁻¹,
      inv_mul_cancel₀ hb_inf_ne, one_mul, ← mul_assoc, heuler_neg]; ring

/-- Bivariate $q$-series generating function of $p_{4,e}(n, j)$ (`\label{thm_meex-4e}`):
for $\lVert q \rVert < 1$ and $\lVert w \rVert \le 1$,
$\sum_{n=0}^{\infty} \left(\sum_{j=0}^{n} p_{4,e}(n, j) w^j\right) q^n =
\frac{1}{(q; q^2)_\infty (w q^4; q^4)_\infty}$. -/
theorem hasSum_pFourE {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), (pFourE n j : ℂ) * w ^ j) * q ^ n)
      (1 / (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 4))) := by
  let wt : ℕ → ℕ → ℂ := fun i c ↦ if Even i then (if 4 ∣ i then w ^ c else 0) else 1
  have hmain := hasSum_partition_parity_weight_eq_tprod wt zero_le_one hq (by simpa using hq)
    fun i _ c _ ↦ by simp only [wt, one_pow]; split_ifs <;> simp [pow_le_one₀ (norm_nonneg w) hw]
  have hcoeff : ∀ n : ℕ, (∑ p : n.Partition, p.parts.toFinsupp.prod wt) =
        ∑ j ∈ Finset.range (n + 1), (pFourE n j : ℂ) * w ^ j := fun n ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : n.Partition ↦ (p.parts.filter Even).card)
      (f := fun p : n.Partition ↦ p.parts.toFinsupp.prod wt)
      fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_filter_lt_le_of_partition p _))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pFourE_def, Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : (∀ x ∈ p.parts, Even x → 4 ∣ x) ∧ (p.parts.filter Even).card = j
    · rw [ite_eq_left hp, Finsupp.prod, Multiset.toFinsupp_support]
      have hev_prod : (∏ i ∈ p.parts.toFinset, wt i (p.parts.toFinsupp i)) =
          ∏ i ∈ p.parts.toFinset.filter Even, w ^ (p.parts.count i) := by
        rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Multiset.mem_toFinset] at hi; simp only [wt, Multiset.toFinsupp_apply]
        split_ifs with hev hdiv <;> [rfl; exact absurd (hp.1 i hi hev) hdiv; rfl]
      rw [hev_prod, Finset.prod_pow_eq_pow_sum, ← card_filter_multiset_eq_sum_toFinset, hp.2]; simp
    · simp only [hp, ↓reduceIte, Nat.cast_zero, zero_mul]
      by_cases hcard : (p.parts.filter Even).card = j
      · rw [ite_eq_left hcard, Finsupp.prod, Multiset.toFinsupp_support]
        have hnot4 : ¬ (∀ x ∈ p.parts, Even x → 4 ∣ x) := fun h ↦ hp ⟨h, hcard⟩
        push Not at hnot4; obtain ⟨i, hi, hev, hndiv⟩ := hnot4
        refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hi) ?_; simp [wt, hev, hndiv]
      · rw [ite_eq_right hcard]
  have hq2 := norm_sq_lt_one hq; have hq4 := norm_pow4_lt_one hq
  have hodd_prod : (∏' k : ℕ, (1 + ∑' c : ℕ, wt (2 * k + 1) (c + 1) *
        q ^ ((2 * k + 1) * (c + 1)))) = (TauCeti.qPochhammerInf q (q ^ 2))⁻¹ := by
    have hterm : ∀ k : ℕ, (1 + ∑' c : ℕ, wt (2 * k + 1) (c + 1) * q ^ ((2 * k + 1) * (c + 1))) =
        (1 - q * (q ^ 2) ^ k)⁻¹ := fun k ↦ by
      have hneven : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      have heq1 : (∑' c : ℕ, wt (2 * k + 1) (c + 1) * q ^ ((2 * k + 1) * (c + 1))) =
          ∑' c : ℕ, q ^ ((2 * k + 1) * (c + 1)) := tsum_congr fun c ↦ by simp [wt, hneven]
      rw [heq1, one_add_tsum_pow_succ_eq_inv hq (m := 2 * k + 1) (by omega)]
      congr 2; rw [← pow_mul, ← pow_succ']
    simp_rw [hterm]
    exact (inv_qPochhammerInf_eq_tprod hq2 (mul_pow_ne_one_of_norm_lt_one hq hq2)).symm
  let g : ℕ → ℂ := fun k ↦ 1 + ∑' c : ℕ, wt (2 * k + 2) (c + 1) * q ^ ((2 * k + 2) * (c + 1))
  have hg_even : ∀ j : ℕ, g (2 * j) = 1 := fun j ↦ by
    dsimp only [g]
    have h0 : (fun c : ℕ ↦ wt (2 * (2 * j) + 2) (c + 1) * q ^ ((2 * (2 * j) + 2) * (c + 1))) =
        fun _ ↦ 0 := funext fun c ↦ by
      have hev : Even (2 * (2 * j) + 2) := ⟨2 * j + 1, by ring⟩
      have hndiv : ¬ (4 ∣ 2 * (2 * j) + 2) := by omega
      simp [wt, hev, hndiv]
    rw [h0, tsum_zero, add_zero]
  have hg_odd : ∀ j : ℕ, g (2 * j + 1) = (1 - (w * q ^ 4) * (q ^ 4) ^ j)⁻¹ := fun j ↦ by
    dsimp only [g]
    have hts : (∑' c : ℕ, wt (2 * (2 * j + 1) + 2) (c + 1) *
          q ^ ((2 * (2 * j + 1) + 2) * (c + 1))) =
        ∑' c : ℕ, (w * q ^ (4 * (j + 1))) * (w * q ^ (4 * (j + 1))) ^ c := tsum_congr fun c ↦ by
      have hev : Even (2 * (2 * j + 1) + 2) := ⟨2 * j + 2, by ring⟩
      have hdiv : 4 ∣ 2 * (2 * j + 1) + 2 := ⟨j + 1, by ring⟩
      simp only [wt, ite_eq_left hev, ite_eq_left hdiv]
      rw [← pow_succ', mul_pow, pow_mul]; congr 2; ring
    rw [hts, one_add_tsum_mul_pow_eq_inv (norm_mul_pow_lt_one hq hw (a := 4 * (j + 1)) (by omega))]
    congr 2; rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
  have heven_prod : (∏' k : ℕ, g k) = (TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 4))⁻¹ := by
    have hne_c := mul_pow_ne_one_of_norm_lt_one (norm_mul_pow_lt_one hq hw (a := 4) (by omega)) hq4
    rw [← tprod_even_mul_odd (by simp_rw [hg_even]; exact multipliable_one)
      (by simp_rw [hg_odd]; exact multipliable_inv_one_sub_mul_pow hq4 hne_c)]
    simp_rw [hg_even, hg_odd, tprod_one, one_mul]
    exact (inv_qPochhammerInf_eq_tprod hq4 hne_c).symm
  rw [hodd_prod, show (∏' k : ℕ, (1 + ∑' c : ℕ, wt (2 * k + 2) (c + 1) *
    q ^ ((2 * k + 2) * (c + 1)))) = ∏' k : ℕ, g k from rfl, heven_prod] at hmain
  rw [show 1 / (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 4)) =
      (TauCeti.qPochhammerInf q (q ^ 2))⁻¹ * (TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 4))⁻¹ by ring]
  exact hmain.congr_fun fun n ↦ by rw [hcoeff n]

/-- **Theorem `\label{thm_meex-4e}`**: for all $n, j \in \mathbb{N}$,
$p_{od,e}(n, j) = p_{4,e}(n, j)$. -/
theorem pOdE_eq_pFourE (n j : ℕ) : pOdE n j = pFourE n j := by
  have hpoly : ∀ w : ℂ, ‖w‖ < 1 → (∑ k ∈ Finset.range (n + 1), (pOdE n k : ℂ) * w ^ k) =
      ∑ k ∈ Finset.range (n + 1), (pFourE n k : ℂ) * w ^ k := fun w hw ↦
    congrFun (powerSeries_coeff_eq_of_hasSum_eq (r := 1) zero_lt_one fun q hq ↦
      ⟨1 / (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (w * q ^ 4) (q ^ 4)),
        pOdE_qSeries_eq_inv_prod hq hw.le ▸ hasSum_pOdE_series hq hw.le, hasSum_pFourE hq hw.le⟩) n
  by_cases hjn : j ≤ n
  · let f : ℕ → ℂ := fun k ↦ if k ≤ n then (pOdE n k : ℂ) else 0
    let g : ℕ → ℂ := fun k ↦ if k ≤ n then (pFourE n k : ℂ) else 0
    have hcoeff_w := powerSeries_coeff_eq_of_hasSum_eq (r := 1) zero_lt_one fun w hw ↦ by
      have hf_eq : (∑ k ∈ Finset.range (n + 1), f k * w ^ k) =
          ∑ k ∈ Finset.range (n + 1), (pOdE n k : ℂ) * w ^ k :=
        Finset.sum_congr rfl fun k hk ↦ by simp [f, Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
      have hg_eq : (∑ k ∈ Finset.range (n + 1), g k * w ^ k) =
          ∑ k ∈ Finset.range (n + 1), (pFourE n k : ℂ) * w ^ k :=
        Finset.sum_congr rfl fun k hk ↦ by simp [g, Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
      have heq_sum : (∑ k ∈ Finset.range (n + 1), f k * w ^ k) =
          ∑ k ∈ Finset.range (n + 1), g k * w ^ k := by rw [hf_eq, hg_eq, hpoly w hw]
      refine ⟨∑ k ∈ Finset.range (n + 1), f k * w ^ k,
        hasSum_finset_range_of_eq_zero (f := fun k ↦ f k * w ^ k) fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk; simp [f, Nat.not_le.mpr hk], ?_⟩
      rw [heq_sum]; exact hasSum_finset_range_of_eq_zero (f := fun k ↦ g k * w ^ k) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; simp [g, Nat.not_le.mpr hk]
    have hcj := congrFun hcoeff_w j; dsimp only [f, g] at hcj
    rw [ite_eq_left hjn, ite_eq_left hjn] at hcj; exact Nat.cast_injective hcj
  · have h1 : pOdE n j = 0 := by
      rw [pOdE_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ _; have := card_filter_lt_le_of_partition p (fun x ↦ Even x ∧ meex p < x); omega
    have h2 : pFourE n j = 0 := by
      rw [pFourE_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ _; have := card_filter_lt_le_of_partition p Even; omega
    rw [h1, h2]

/-- Disproof of the literal prose wording of Theorem `\label{thm_meex-4e}` (`MexNew6.tex`,
line 266) when all parts strictly greater than `meex` (rather than only even parts) are counted:
at `(n, j) = (3, 1)`, the partition `(3)` gives `pOdEAll 3 1 ≠ 0` whereas `pFourE 3 1 = 0`. -/
theorem pOdEAll_ne_pFourE : pOdEAll 3 1 ≠ pFourE 3 1 := by
  have h4 : pFourE 3 1 = 0 := by
    rw [pFourE_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ hcond
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp
      (by omega : 0 < (p.parts.filter Even).card)
    rw [Multiset.mem_filter] at hx
    have := p.parts_pos hx.1; have := Nat.Partition.le_of_mem_parts hx.1
    obtain ⟨k, rfl⟩ := hcond.1 x hx.1 hx.2; omega
  have hod : pOdEAll 3 1 ≠ 0 := by
    rw [pOdEAll_def, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; push Not
    let p₃ : Nat.Partition 3 :=
      { parts := {3}, parts_pos := fun {x} hx ↦ by simp at hx; omega, parts_sum := by simp }
    refine ⟨p₃, ?_, ?_⟩
    · rw [mem_oddDistinct]; intro i hi _
      simp only [p₃, Multiset.mem_singleton] at hi; subst hi; simp [p₃]
    · have hmeex : meex p₃ = 2 := by rw [meex_eq_iff (k := 0)]; simp [p₃]
      rw [hmeex, show (p₃.parts.filter fun x ↦ 2 < x) = {3} by decide, Multiset.card_singleton]
  rw [h4]; exact hod

end Papers.arxiv_2603_13915
