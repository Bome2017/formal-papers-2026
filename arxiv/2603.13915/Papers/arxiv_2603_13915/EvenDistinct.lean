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

public import Papers.arxiv_2603_13915.Prelims

import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Excludant Generating Functions for Partitions into Distinct Even Parts

Formalizes Section 5 (`\label{sec5}`) of `arXiv:2603.13915v1` (Theorems `\label{evthm1}` and
`\label{evthm2}`), covering minimal excludants (`mex`, `moex`, `meex`) on partitions without
repeated even parts ($\mathcal{P}_{ed}(n)$).

## Main declarations

- `hasSum_aOddEd`, `hasSum_aEvenEd`, `aEvenEd_stated_zero_index_false`: generating functions for
  $a^o_{ed}(n)$ and $a^e_{ed}(n)$ (`\label{evthm1}`), plus disproof of the literal `n = 0` index.
- `hasSum_sigmaEdMoex_product`, `hasSum_sigmaEdMoex`, `sigmaEdMoex_stated_simplification_false`:
  generating functions for $\sigma_{ed}\mathrm{moex}(n)$ (`\label{evthm2}`), plus disproof of the
  mis-simplified product formula.
- `hasSum_sigmaEdMeex`: generating function for $\sigma_{ed}\mathrm{meex}(n)$ (`\label{evthm2}`).

## Source correspondence

Equations `\label{evneq1}`--`\label{eveqn2}`, Theorems `\label{evthm1}` and `\label{evthm2}`,
and Section 5 (`\label{sec5}`) of `MexNew6.tex`.
-/

public section

open Filter Finset Complex
open scoped Topology

namespace Papers.arxiv_2603_13915

/-! ### 1. Analytic and $q$-Pochhammer Helpers -/

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

private lemma mul_pow_ne_one {a Q : ℂ} (ha : ‖a‖ < 1) (hQ : ‖Q‖ < 1) (j : ℕ) :
    a * Q ^ j ≠ 1 := fun heq ↦ by
  have hn : ‖a‖ * ‖Q‖ ^ j = 1 := by simpa [norm_mul, norm_pow] using congrArg norm heq
  have hp : ‖Q‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hQ.le
  nlinarith [norm_nonneg a]

private lemma qPochhammer_real_antitone {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : Antitone (TauCeti.qPochhammer a r) :=
  antitone_nat_of_succ_le fun m ↦ by
    rw [TauCeti.qPochhammer_succ]
    exact mul_le_of_le_one_right (TauCeti.qPochhammer_pos ha1 hr0 hr1.le m).le
      (by linarith [mul_nonneg ha0 (pow_nonneg hr0 m)])

private lemma eventually_linear_mul_pow_le {q : ℂ} {r : ℝ} (hr0 : 0 < r) (hqr : ‖q‖ < r)
    (A B : ℝ) : ∀ᶠ k : ℕ in atTop, (A * (k : ℝ) + B) * ‖q‖ ^ k ≤ r ^ k := by
  have hratio : ‖q‖ / r < 1 := (div_lt_one hr0).mpr hqr
  have hpoly : Tendsto (fun k : ℕ ↦ (A * (k : ℝ) + B) * (‖q‖ / r) ^ k) atTop (𝓝 0) := by
    have hc := ((tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (by positivity)
      hratio).const_mul A).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio).const_mul B)
    simp only [mul_zero, add_zero, pow_one] at hc; exact hc.congr fun _ ↦ by ring
  filter_upwards [hpoly.eventually (Iic_mem_nhds zero_lt_one)] with k hk
  have hdiv : r ^ k * (‖q‖ / r) ^ k = ‖q‖ ^ k := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero k hr0.ne')]
  have hmul : (A * (k : ℝ) + B) * ‖q‖ ^ k = r ^ k * ((A * (k : ℝ) + B) * (‖q‖ / r) ^ k) := by
    rw [← hdiv]; ring
  rw [hmul]; exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (mul_one _)

private lemma summable_linear_mul_pow_norm {q : ℂ} (hq : ‖q‖ < 1) (A B : ℝ)
    {e : ℕ → ℕ} (he : ∀ k : ℕ, k ≤ e k) :
    Summable fun k : ℕ ↦ ‖((A * (k : ℝ) + B : ℝ) : ℂ) * q ^ e k‖ := by
  obtain ⟨r, hr0, hqr, hr1⟩ : ∃ r : ℝ, 0 < r ∧ ‖q‖ < r ∧ r < 1 :=
    ⟨(‖q‖ + 1) / 2, by positivity, by linarith, by linarith⟩
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hr0.le hr1) ?_
  filter_upwards [eventually_linear_mul_pow_le hr0 hqr |A| |B|] with k hk
  rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have habs : |A * (k : ℝ) + B| ≤ |A| * (k : ℝ) + |B| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg (k.cast_nonneg : (0 : ℝ) ≤ k)])
  exact (mul_le_mul habs (pow_le_pow_of_le_one (norm_nonneg q) hq.le (he k))
    (by positivity) (by positivity)).trans hk

private lemma summable_linear_pow_div_poch {q : ℂ} (hq : ‖q‖ < 1) (A B : ℝ)
    {e : ℕ → ℕ} (he : ∀ k : ℕ, k ≤ e k) :
    Summable fun k : ℕ ↦ ((A * (k : ℝ) + B : ℝ) : ℂ) * q ^ e k /
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k := by
  have hr0 : (0 : ℝ) ≤ ‖q‖ ^ 2 := by positivity
  have hr1 : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
  have hrn : ‖‖q‖ ^ 2‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hlim := TauCeti.tendsto_qPochhammer hrn (‖q‖ ^ 2)
  have hcpos : 0 < TauCeti.qPochhammerInf (‖q‖ ^ 2) (‖q‖ ^ 2) :=
    lt_of_le_of_ne (ge_of_tendsto' hlim fun k ↦ (TauCeti.qPochhammer_pos hr1 hr0 hr1.le k).le)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hrn hrn).symm
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_linear_mul_pow_norm hq A B he).div_const
      (TauCeti.qPochhammerInf (‖q‖ ^ 2) (‖q‖ ^ 2)))
  rw [norm_div]
  refine div_le_div₀ (norm_nonneg _) le_rfl hcpos
    (((qPochhammer_real_antitone hr0 hr1 hr0 hr1).le_of_tendsto hlim k).trans ?_)
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
  refine Finset.prod_le_prod₀ (fun j _ ↦ by
    have := (mul_le_of_le_one_right hr0 (pow_le_one₀ hr0 hr1.le (n := j))).trans hr1.le; linarith)
    fun j _ ↦ ?_
  have htri := norm_sub_norm_le (1 : ℂ) (-(q ^ 2 * (q ^ 2) ^ j))
  rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, norm_pow, norm_pow, norm_pow] at htri
  simpa only [neg_mul, sub_neg_eq_add] using htri

private lemma summable_pow_div_poch {q : ℂ} (hq : ‖q‖ < 1) {e : ℕ → ℕ}
    (he : ∀ k : ℕ, k ≤ e k) :
    Summable fun k : ℕ ↦ q ^ e k / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k :=
  (summable_linear_pow_div_poch hq 0 1 he).congr fun _ ↦ by simp

private lemma hasSum_of_fixed_k_family {a : ℕ → ℕ → ℕ} {H : ℕ → ℕ} {G : ℕ → ℂ} {q : ℂ}
    (hq : ‖q‖ < 1) (ha_zero : ∀ n k : ℕ, n < k → a n k = 0)
    (hsum_k : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), a n k) = H n)
    (hbound : ∀ n : ℕ, H n ≤ (2 * n + 2) * pEd n)
    (hrow : ∀ k : ℕ, HasSum (fun n : ℕ ↦ (a n k : ℂ) * q ^ n) (G k)) :
    HasSum (fun n : ℕ ↦ (H n : ℂ) * q ^ n) (∑' k : ℕ, G k) := by
  obtain ⟨r, hr0, hqr, hr1⟩ : ∃ r : ℝ, 0 < r ∧ ‖q‖ < r ∧ r < 1 :=
    ⟨(‖q‖ + 1) / 2, by positivity, by linarith, by linarith⟩
  have hpEd_r : Summable fun n : ℕ ↦ (pEd n : ℝ) * r ^ n :=
    (Complex.reCLM.summable (hasSum_pEd (q := (r : ℂ)) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1)).summable).congr fun _ ↦ by
        simp only [Complex.reCLM_apply]; norm_cast
  have hH_norm : Summable fun n : ℕ ↦ (H n : ℝ) * ‖q‖ ^ n := by
    refine Summable.of_norm_bounded_eventually_nat hpEd_r ?_
    filter_upwards [eventually_linear_mul_pow_le hr0 hqr 2 2] with n hn
    rw [Real.norm_of_nonneg (by positivity)]
    have hHn : (H n : ℝ) ≤ (2 * (n : ℝ) + 2) * (pEd n : ℝ) := by exact_mod_cast hbound n
    exact (show (H n : ℝ) * ‖q‖ ^ n ≤ (pEd n : ℝ) * ((2 * (n : ℝ) + 2) * ‖q‖ ^ n) by
      nlinarith [pow_nonneg (norm_nonneg q) n]).trans
        (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
  have hcol : ∀ (R : Type) [Semiring R] [TopologicalSpace R] [ContinuousAdd R] (x : R) (n : ℕ),
      HasSum (fun k : ℕ ↦ (a n k : R) * x ^ n) ((H n : R) * x ^ n) := fun R _ _ _ x n ↦ by
    have hfin := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (f := fun k : ℕ ↦ (a n k : R) * x ^ n) (s := Finset.range (n + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; simp [ha_zero n k (by omega)]
    rwa [← Finset.sum_mul, ← Nat.cast_sum, hsum_k n] at hfin
  have hprod : Summable fun p : ℕ × ℕ ↦ (a p.1 p.2 : ℂ) * q ^ p.1 :=
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun n ↦ (hcol ℝ ‖q‖ n).summable.congr fun _ ↦ by simp,
       hH_norm.congr fun n ↦ (((hcol ℝ ‖q‖ n).congr_fun fun _ ↦ by simp).tsum_eq).symm⟩).of_norm
  have hG_has := ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod).hasSum.prod_fiberwise hrow
  have hH_has := hprod.hasSum.prod_fiberwise (hcol ℂ q)
  convert hH_has using 1
  rw [hG_has.tsum_eq]
  exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦ (a p.1 p.2 : ℂ) * q ^ p.1)

/-! ### 2. Fixed-Excludant Generating Functions on $\mathcal{P}_{ed}(n)$ -/

private def templateSet (ko me : ℕ) : Finset ℕ :=
  ((Finset.range ko).image fun j ↦ 2 * j + 1) ∪ ((Finset.range me).image fun j ↦ 2 * (j + 1))

private lemma mem_templateSet {ko me x : ℕ} :
    x ∈ templateSet ko me ↔
      (x % 2 = 1 ∧ x < 2 * ko + 1) ∨ (x % 2 = 0 ∧ 0 < x ∧ x ≤ 2 * me) := by
  simp only [templateSet, Finset.mem_union, Finset.mem_image, Finset.mem_range]; refine ⟨?_, ?_⟩
  · rintro (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) <;> [left; right] <;> omega
  · rintro (⟨_, _⟩ | ⟨_, _, _⟩)
    · exact Or.inl ⟨x / 2, by omega, by omega⟩
    · exact Or.inr ⟨x / 2 - 1, by omega, by omega⟩

private lemma sum_templateSet (ko me : ℕ) :
    ∑ x ∈ templateSet ko me, x = ko ^ 2 + me * (me + 1) := by
  rw [templateSet, Finset.sum_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩; rcases hx₂ with ⟨_, _, h⟩; omega),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  have h1 : ∀ m, ∑ j ∈ Finset.range m, (2 * j + 1) = m ^ 2 := fun m ↦ by
    induction m with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have h2 : ∀ m, ∑ j ∈ Finset.range m, 2 * (j + 1) = m * (m + 1) := fun m ↦ by
    induction m with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h1, h2]

private def templatePred (ko ke : ℕ) (excl : Bool) (i c : ℕ) : Bool :=
  if i % 2 = 0 then decide (2 * ke < i ∧ c = 1) else (!excl) || decide (i ≠ 2 * ko + 1)

private lemma templatePred_even {ko ke i c : ℕ} {excl : Bool} (h : i % 2 = 0) :
    (templatePred ko ke excl i c = true) ↔ 2 * ke < i ∧ c = 1 := by simp [templatePred, h]

private lemma templatePred_odd {ko ke i c : ℕ} {excl : Bool} (h : i % 2 ≠ 0) :
    (templatePred ko ke excl i c = true) ↔ (excl = true → i ≠ 2 * ko + 1) := by
  cases excl <;> simp [templatePred, h]

private noncomputable def edTemplate (ko me ke : ℕ) (excl : Bool) (n : ℕ) : Finset n.Partition :=
  (evenDistinct n).filter fun p ↦
    (∀ j < ko, 2 * j + 1 ∈ p.parts) ∧ (∀ j < me, 2 * (j + 1) ∈ p.parts) ∧
    (excl = true → 2 * ko + 1 ∉ p.parts) ∧ (∀ j < ke, me ≤ j → 2 * (j + 1) ∉ p.parts)

private lemma card_edTemplate_eq (ko me ke : ℕ) (hmeke : me ≤ ke) (excl : Bool) (n : ℕ) :
    ((edTemplate ko me ke excl n).card : ℂ) = if ko ^ 2 + me * (me + 1) ≤ n then
      (((Finset.univ : Finset (n - (ko ^ 2 + me * (me + 1))).Partition).filter fun p ↦
        ∀ i ∈ p.parts, templatePred ko ke excl i (p.parts.count i) = true).card : ℂ) else 0 := by
  set M := ko ^ 2 + me * (me + 1); set S := templateSet ko me
  have hval_sum : S.val.sum = M := by
    rw [show M = ∑ x ∈ S, x from (sum_templateSet ko me).symm, ← Multiset.map_id S.val]; rfl
  have hS_pos : ∀ x ∈ S, 0 < x := fun x hx ↦ by rcases mem_templateSet.mp hx with h | h <;> omega
  have hS_le : ∀ {p : n.Partition}, p ∈ edTemplate ko me ke excl n → S.val ≤ p.parts :=
    fun {p} hp ↦ Multiset.le_iff_count.mpr fun x ↦ by
      have hf := (Finset.mem_filter.mp hp).2
      rw [Multiset.count_eq_of_nodup S.nodup]; split_ifs with hx
      · apply Multiset.count_pos.mpr
        rcases mem_templateSet.mp hx with ⟨_, _⟩ | ⟨_, _, _⟩
        · simpa [show 2 * (x / 2) + 1 = x by omega] using hf.1 (x / 2) (by omega)
        · simpa [show 2 * (x / 2 - 1 + 1) = x by omega] using hf.2.1 (x / 2 - 1) (by omega)
      · exact Nat.zero_le _
  by_cases hMn : M ≤ n
  · rw [ite_eq_left hMn]; congr 1
    let emb : (n - M).Partition ↪ n.Partition :=
      ⟨fun q ↦ ⟨q.parts + S.val,
        fun hx ↦ (Multiset.mem_add.mp hx).elim (q.parts_pos ·) (hS_pos _ ·),
        by rw [Multiset.sum_add, q.parts_sum, hval_sum]; exact Nat.sub_add_cancel hMn⟩,
       fun _ _ h ↦ Nat.Partition.ext (add_right_cancel (congrArg Nat.Partition.parts h))⟩
    have himg : ((Finset.univ : Finset (n - M).Partition).filter fun r ↦
        ∀ i ∈ r.parts, templatePred ko ke excl i (r.parts.count i) = true).map emb =
        edTemplate ko me ke excl n := by
      ext p; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun hp ↦ ?_⟩
      · rintro ⟨r, hrP, rfl⟩
        have hpp : (emb r).parts = r.parts + S.val := rfl
        refine Finset.mem_filter.mpr ⟨mem_evenDistinct.mpr fun i _ hev ↦ ?_,
          ⟨fun j hj ↦ Multiset.mem_add.mpr
            (Or.inr (mem_templateSet.mpr (Or.inl ⟨by omega, by omega⟩))),
           fun j hj ↦ Multiset.mem_add.mpr
            (Or.inr (mem_templateSet.mpr (Or.inr ⟨by omega, by omega, by omega⟩))),
           fun hx hm ↦ ?_, fun j hjk hmj hm ↦ ?_⟩⟩
        · have hi0 : i % 2 = 0 := Nat.even_iff.mp hev
          rw [hpp, Multiset.count_add, Multiset.count_eq_of_nodup S.nodup]
          change r.parts.count i + (if i ∈ S then 1 else 0) ≤ 1; split_ifs with hiS
          · have hir : i ∉ r.parts := fun h ↦ by
              have := (templatePred_even hi0).mp (hrP i h); have := mem_templateSet.mp hiS; omega
            rw [Multiset.count_eq_zero_of_notMem hir]
          · rw [add_zero]; by_cases hir : i ∈ r.parts
            · exact ((templatePred_even hi0).mp (hrP i hir)).2.le
            · rw [Multiset.count_eq_zero_of_notMem hir]; exact Nat.zero_le 1
        · rcases Multiset.mem_add.mp (hpp ▸ hm) with h | h
          · exact (templatePred_odd (by omega)).mp (hrP _ h) hx rfl
          · have := mem_templateSet.mp h; omega
        · rcases Multiset.mem_add.mp (hpp ▸ hm) with h | h
          · have := (templatePred_even (by omega)).mp (hrP _ h); omega
          · have := mem_templateSet.mp h; omega
      · have hadd : (p.parts - S.val) + S.val = p.parts := tsub_add_cancel_of_le (hS_le hp)
        let r : (n - M).Partition := ⟨p.parts - S.val,
          fun hx ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx),
          by have hs := congrArg Multiset.sum hadd
             rw [Multiset.sum_add, hval_sum, p.parts_sum] at hs; omega⟩
        refine ⟨r, fun i hi ↦ ?_, Nat.Partition.ext hadd⟩
        obtain ⟨hed, _, _, hexo, hexe⟩ := Finset.mem_filter.mp hp; rw [mem_evenDistinct] at hed
        have hip : i ∈ p.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) hi
        change templatePred ko ke excl i ((p.parts - S.val).count i) = true
        by_cases hi0 : i % 2 = 0
        · have hiS : i ∉ S := fun hS ↦ by
            have := hed i hip (Nat.even_iff.mpr hi0); have hpos := Multiset.count_pos.mpr hi
            change 0 < (p.parts - S.val).count i at hpos
            rw [Multiset.count_sub, Multiset.count_eq_of_nodup S.nodup] at hpos
            change 0 < p.parts.count i - (if i ∈ S then 1 else 0) at hpos
            rw [ite_eq_left hS] at hpos; omega
          rw [Multiset.count_sub, Multiset.count_eq_of_nodup S.nodup]
          change templatePred ko ke excl i (p.parts.count i - (if i ∈ S then 1 else 0)) = true
          rw [ite_eq_right hiS, Nat.sub_zero, templatePred_even hi0]
          have hpos := p.parts_pos hip; have hc1 := hed i hip (Nat.even_iff.mpr hi0)
          have hcp := Multiset.count_pos.mpr hip
          have hnot_me : ¬ (i ≤ 2 * me) := fun hle ↦
            hiS (mem_templateSet.mpr (Or.inr ⟨hi0, hpos, hle⟩))
          refine ⟨?_, by omega⟩; by_contra hle
          exact hexe (i / 2 - 1) (by omega) (by omega)
            (by simpa [show 2 * (i / 2 - 1 + 1) = i by omega] using hip)
        · rw [templatePred_odd hi0]; intro hx heq; exact hexo hx (heq ▸ hip)
    rw [← himg, Finset.card_map]
  · rw [ite_eq_right hMn, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp; have hs := congrArg Multiset.sum (tsub_add_cancel_of_le (hS_le hp))
    rw [Multiset.sum_add, hval_sum, p.parts_sum] at hs; exact hMn (by omega)

private lemma hasSum_edTemplate {q : ℂ} (hq : ‖q‖ < 1)
    (ko me ke : ℕ) (hmeke : me ≤ ke) (excl : Bool) :
    HasSum (fun n : ℕ ↦ ((edTemplate ko me ke excl n).card : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) *
        (q ^ (ko ^ 2 + me * (me + 1)) * (if excl = true then 1 - q ^ (2 * ko + 1) else 1) /
          TauCeti.qPochhammer (-q ^ 2) (q ^ 2) ke)) := by
  have hq2 := norm_sq_lt_one hq; set M := ko ^ 2 + me * (me + 1)
  let w : ℕ → ℕ → ℂ := fun i c ↦ if templatePred ko ke excl i c = true then 1 else 0
  have hmain := hasSum_partition_parity_weight_eq_tprod w zero_le_one hq (by simpa using hq)
    fun _ _ _ _ ↦ by simp only [w, one_pow]; split_ifs <;> simp
  have hcoeff : ∀ m : ℕ, (∑ p : m.Partition, p.parts.toFinsupp.prod w) =
      (((Finset.univ : Finset m.Partition).filter fun p ↦
        ∀ i ∈ p.parts, templatePred ko ke excl i (p.parts.count i) = true).card : ℂ) := fun m ↦ by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp only [Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : ∀ i ∈ p.parts, templatePred ko ke excl i (p.parts.count i) = true
    · rw [ite_eq_left hp, Finsupp.prod]; refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Multiset.toFinsupp_support, Multiset.mem_toFinset] at hi; simp [w, hp i hi]
    · rw [ite_eq_right hp, Finsupp.prod]; push Not at hp; obtain ⟨i, hi, hnot⟩ := hp
      exact Finset.prod_eq_zero (by rwa [Multiset.toFinsupp_support, Multiset.mem_toFinset])
        (by simp [w, hnot])
  have hodd : (∏' j : ℕ, (1 + ∑' c : ℕ, w (2 * j + 1) (c + 1) * q ^ ((2 * j + 1) * (c + 1)))) =
      (if excl = true then 1 - q ^ (2 * ko + 1) else 1) / TauCeti.qPochhammerInf q (q ^ 2) := by
    have hg : ∀ j : ℕ, (excl = true → j ≠ ko) →
        1 + ∑' c : ℕ, w (2 * j + 1) (c + 1) * q ^ ((2 * j + 1) * (c + 1)) =
          (1 - q ^ (2 * j + 1))⁻¹ := fun j hj ↦ by
      have htp : ∀ c, templatePred ko ke excl (2 * j + 1) c = true := fun c ↦
        (templatePred_odd (by omega)).mpr fun hx ↦ by have := hj hx; omega
      simp_rw [w, htp, ite_true, one_mul]; exact one_add_tsum_pow_succ_eq_inv hq (by omega)
    cases excl with
    | false =>
      rw [ite_eq_right Bool.false_ne_true, one_div,
        inv_qPochhammerInf_eq_tprod hq2 (mul_pow_ne_one hq hq2)]
      exact tprod_congr fun j ↦ by rw [hg j (by simp), ← pow_mul, ← pow_succ']
    | true =>
      rw [ite_eq_left rfl]
      have hm0 := (multipliable_one_sub_mul_pow (a := q) hq2).hasProd
      rw [← qPochhammerInf_eq_tprod hq2] at hm0
      have hval := ((hm0.inv₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq)).mul
        (hasProd_ite_eq ko (1 - q * (q ^ 2) ^ ko))).tprod_eq
      rw [div_eq_inv_mul, show q ^ (2 * ko + 1) = q * (q ^ 2) ^ ko by rw [← pow_mul, ← pow_succ'],
        ← hval]
      refine tprod_congr fun j ↦ ?_
      by_cases hjk : j = ko
      · subst hjk; rw [ite_eq_left rfl,
          inv_mul_cancel₀ (sub_ne_zero.mpr (mul_pow_ne_one hq hq2 j).symm)]
        have hwf : ∀ c, w (2 * j + 1) c = 0 := fun c ↦ ite_eq_right fun h ↦
          (templatePred_odd (by omega)).mp h rfl rfl
        simp [hwf]
      · rw [ite_eq_right hjk, mul_one, hg j (fun _ ↦ hjk), ← pow_mul, ← pow_succ']
  have heven : (∏' j : ℕ, (1 + ∑' c : ℕ, w (2 * j + 2) (c + 1) * q ^ ((2 * j + 2) * (c + 1)))) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) ke := by
    have hshift : (∏' j : ℕ, if ke ≤ j then (1 : ℂ) + q ^ (2 * j + 2) else 1) =
        ∏' m : ℕ, (1 + q ^ (2 * (m + ke) + 2)) := by
      symm; refine (tprod_congr fun _ ↦ by simp).trans <| (add_left_injective ke).tprod_eq
        (f := fun j ↦ if ke ≤ j then (1 : ℂ) + q ^ (2 * j + 2) else 1) fun j hj ↦ ?_
      by_contra hnot
      have hle : ke ≤ j := by by_contra hlt; simp [Function.mem_mulSupport, hlt] at hj
      exact hnot ⟨j - ke, by dsimp only; omega⟩
    have htail : (∏' m : ℕ, (1 + q ^ (2 * (m + ke) + 2))) =
        TauCeti.qPochhammerInf (-q ^ 2 * (q ^ 2) ^ ke) (q ^ 2) := by
      rw [show -q ^ 2 * (q ^ 2) ^ ke = -(q ^ 2 * (q ^ 2) ^ ke) by ring,
        qPochhammerInf_neg_eq_tprod hq2]
      exact tprod_congr fun m ↦ by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 2; ring
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-q ^ 2) ke,
      mul_div_cancel_left₀ _ (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦
        mul_pow_ne_one (by simpa using hq2) hq2 j), ← htail, ← hshift]
    refine tprod_congr fun j ↦ ?_
    by_cases hkj : ke ≤ j
    · rw [ite_eq_left hkj]; congr 1; rw [tsum_eq_single 0]
      · have ht : templatePred ko ke excl (2 * j + 2) 1 = true :=
          (templatePred_even (by omega)).mpr ⟨by omega, rfl⟩
        simp [w, ht]
      · intro c hc; have hf : templatePred ko ke excl (2 * j + 2) (c + 1) ≠ true := fun h ↦ by
          have := ((templatePred_even (by omega)).mp h).2; omega
        simp [w, hf]
    · rw [ite_eq_right hkj]
      have hf : ∀ c, templatePred ko ke excl (2 * j + 2) (c + 1) ≠ true := fun c h ↦ by
        have := ((templatePred_even (by omega)).mp h).1; omega
      simp [w, hf]
  have hbase := (hmain.congr_fun fun m ↦ by rw [hcoeff m]).mul_left (q ^ M)
  let F : ℕ → ℂ := fun n ↦ ((edTemplate ko me ke excl n).card : ℂ) * q ^ n
  have hpre : ∑ i ∈ Finset.range M, F i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    dsimp only [F]; rw [card_edTemplate_eq ko me ke hmeke excl i,
      ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hi)), zero_mul]
  have hsh := (hasSum_nat_add_iff M (f := F)).mp (hbase.congr_fun fun m ↦ by
    dsimp only [F]
    rw [card_edTemplate_eq ko me ke hmeke excl (m + M), ite_eq_left (Nat.le_add_left M m)]
    have hc : ((Finset.univ : Finset (m + M - M).Partition).filter fun p ↦
        ∀ i ∈ p.parts, templatePred ko ke excl i (p.parts.count i) = true).card =
        ((Finset.univ : Finset m.Partition).filter fun p ↦
          ∀ i ∈ p.parts, templatePred ko ke excl i (p.parts.count i) = true).card := by
      rw [Nat.add_sub_cancel]
    rw [hc, pow_add]; ring)
  rw [hpre, add_zero, hodd, heven] at hsh; convert hsh using 1; ring

private noncomputable def edMexCard (n m : ℕ) : ℕ :=
  ((evenDistinct n).filter fun p ↦ p.mex = m).card

private noncomputable def edMoexCard (n m : ℕ) : ℕ :=
  ((evenDistinct n).filter fun p ↦ moex p = m).card

private noncomputable def edMeexCard (n m : ℕ) : ℕ :=
  ((evenDistinct n).filter fun p ↦ meex p = m).card

private lemma mex_le_succ {n : ℕ} (p : n.Partition) : p.mex ≤ n + 1 := by
  by_contra hgt
  have := Nat.Partition.le_of_mem_parts
    (((mex_eq_iff_mem (p := p) (m := p.mex)).mp rfl).2.2 (n + 1) (by omega) (by omega))
  omega

private lemma moex_le_two_mul_add_one {n : ℕ} (p : n.Partition) : moex p ≤ 2 * n + 1 := by
  rw [moex_def]
  have : Nat.find (exists_odd_notMem p) ≤ n :=
    Nat.find_min' (exists_odd_notMem p) fun h ↦ by have := Nat.Partition.le_of_mem_parts h; omega
  omega

private lemma meex_le_two_mul_add_two {n : ℕ} (p : n.Partition) : meex p ≤ 2 * n + 2 := by
  rw [meex_def]
  have : Nat.find (exists_pos_even_notMem p) ≤ n :=
    Nat.find_min' (exists_pos_even_notMem p) fun h ↦ by
      have := Nat.Partition.le_of_mem_parts h; omega
  omega

private lemma sum_partition_by_nat {n : ℕ} (S : Finset n.Partition) (g : n.Partition → ℕ)
    (val : ℕ → ℕ) (hg : ∀ p ∈ S, g p < n + 1) :
    (∑ k ∈ Finset.range (n + 1), val k * (S.filter fun p ↦ g p = k).card) =
      ∑ p ∈ S, val (g p) := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1)) (g := g)
    fun p hp ↦ Finset.mem_range.mpr (hg p hp)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun p hp ↦ congrArg val (Finset.mem_filter.mp hp).2, Finset.sum_const,
    smul_eq_mul, mul_comm]

/-! ### 3. Theorem `\label{evthm1}`: Generating Functions for $a^o_{ed}(n)$ and $a^e_{ed}(n)$ -/

/-- **Theorem `\label{evthm1}` (first identity)**: for `‖q‖ < 1`,
$\sum_{n=0}^{\infty} a^o_{ed}(n) q^n = \frac{(-q^2; q^2)_\infty}{(q; q^2)_\infty}
\left(\sum_{k=0}^{\infty} \frac{q^{2k^2 + k}}{(-q^2; q^2)_k} -
\sum_{k=0}^{\infty} \frac{q^{(2k+1)(k+1)}}{(-q^2; q^2)_k}\right)$. -/
theorem hasSum_aOddEd {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (aOddEd n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) *
        ((∑' k : ℕ, q ^ (2 * k ^ 2 + k) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k) -
          (∑' k : ℕ, q ^ ((2 * k + 1) * (k + 1)) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k))) := by
  have hrow : ∀ k : ℕ, HasSum (fun n : ℕ ↦ (edMexCard n (2 * k + 1) : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) *
        (q ^ (2 * k ^ 2 + k) * (1 - q ^ (2 * k + 1)) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k)) :=
    fun k ↦ by
      have h := hasSum_edTemplate hq k k k le_rfl true
      rw [show k ^ 2 + k * (k + 1) = 2 * k ^ 2 + k by ring, ite_eq_left rfl] at h
      refine h.congr_fun fun n ↦ ?_; congr 2; rw [edMexCard]; congr 1; ext p
      simp only [edTemplate, Finset.mem_filter, and_congr_right_iff]; intro _; rw [mex_eq_iff_mem]
      refine ⟨fun ⟨_, hnot, hall⟩ ↦ ⟨fun j hj ↦ hall _ (by omega) (by omega),
          fun j hj ↦ hall _ (by omega) (by omega), fun _ ↦ hnot, fun _ h1 h2 ↦ by omega⟩,
        fun ⟨ho, he, hno, _⟩ ↦ ⟨by omega, hno trivial, fun t ht0 htlt ↦ ?_⟩⟩
      rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simpa [show 2 * (m - 1 + 1) = m + m by omega] using he (m - 1) (by omega)
      · exact ho m (by omega)
  have hres := hasSum_of_fixed_k_family (a := fun n k ↦ edMexCard n (2 * k + 1)) (H := aOddEd) hq
    (fun n k _ ↦ by
      rw [edMexCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hm; have := mex_le_succ p; omega)
    (fun n ↦ by
      have h := sum_partition_by_nat ((evenDistinct n).filter fun p ↦ Odd p.mex)
        (fun p ↦ (p.mex - 1) / 2) (fun _ ↦ 1) (fun p _ ↦ by have := mex_le_succ p; omega)
      simp only [one_mul, Finset.sum_const, smul_eq_mul, mul_one] at h
      rw [aOddEd_def, ← h]; refine Finset.sum_congr rfl fun k _ ↦ congrArg Finset.card ?_
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp, hm⟩ ↦ ⟨⟨hp, ⟨k, hm⟩⟩, by omega⟩, fun ⟨⟨hp, ⟨m, hm⟩⟩, hk⟩ ↦ ⟨hp, by omega⟩⟩)
    (fun n ↦ by rw [aOddEd_def, pEd_def]
                exact (Finset.card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ (by omega)))
    hrow
  have h1 := summable_pow_div_poch hq (e := fun k ↦ 2 * k ^ 2 + k) fun k ↦ by nlinarith
  have h2 := summable_pow_div_poch hq (e := fun k ↦ (2 * k + 1) * (k + 1)) fun k ↦ by nlinarith
  convert hres using 1; rw [tsum_mul_left, ← h1.tsum_sub h2]; congr 1
  refine tsum_congr fun k ↦ ?_
  rw [mul_sub, mul_one, ← pow_add,
    show 2 * k ^ 2 + k + (2 * k + 1) = (2 * k + 1) * (k + 1) by ring, sub_div]

/-- **Theorem `\label{evthm1}` (second identity, repaired lower limit `k ≥ 1`)**: for `‖q‖ < 1`,
$\sum_{n=0}^{\infty} a^e_{ed}(n) q^n = \frac{(-q^2; q^2)_\infty}{(q; q^2)_\infty}
\sum_{k=1}^{\infty} \frac{q^{2k^2 - k}}{(-q^2; q^2)_k}$. -/
theorem hasSum_aEvenEd {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (aEvenEd n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) *
        ∑' k : ℕ, q ^ (2 * (k + 1) ^ 2 - (k + 1)) /
          TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (k + 1)) := by
  have hrow : ∀ k : ℕ, HasSum (fun n : ℕ ↦ (edMexCard n (2 * (k + 1)) : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) *
        (q ^ (2 * (k + 1) ^ 2 - (k + 1)) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (k + 1))) :=
    fun k ↦ by
      have h := hasSum_edTemplate hq (k + 1) k (k + 1) (Nat.le_succ k) false
      have hsum : (k + 1) ^ 2 + k * (k + 1) = 2 * (k + 1) ^ 2 - (k + 1) := by
        have : 2 * (k + 1) ^ 2 = ((k + 1) ^ 2 + k * (k + 1)) + (k + 1) := by ring
        omega
      rw [hsum, ite_eq_right Bool.false_ne_true, mul_one] at h
      refine h.congr_fun fun n ↦ ?_; congr 2; rw [edMexCard]; congr 1; ext p
      simp only [edTemplate, Finset.mem_filter, and_congr_right_iff]; intro _; rw [mex_eq_iff_mem]
      refine ⟨fun ⟨_, hnot, hall⟩ ↦ ⟨fun j hj ↦ hall _ (by omega) (by omega),
          fun j hj ↦ hall _ (by omega) (by omega), fun hf ↦ absurd hf Bool.false_ne_true,
          fun j h1 h2 ↦ (show j = k by omega) ▸ hnot⟩,
        fun ⟨ho, he, _, hne⟩ ↦ ⟨by omega, hne k (Nat.lt_succ_self k) le_rfl, fun t ht0 htlt ↦ ?_⟩⟩
      rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simpa [show 2 * (m - 1 + 1) = m + m by omega] using he (m - 1) (by omega)
      · exact ho m (by omega)
  have hres := hasSum_of_fixed_k_family (a := fun n k ↦ edMexCard n (2 * (k + 1))) (H := aEvenEd) hq
    (fun n k _ ↦ by
      rw [edMexCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hm; have := mex_le_succ p; omega)
    (fun n ↦ by
      have h := sum_partition_by_nat ((evenDistinct n).filter fun p ↦ Even p.mex)
        (fun p ↦ p.mex / 2 - 1) (fun _ ↦ 1) (fun p _ ↦ by have := mex_le_succ p; omega)
      simp only [one_mul, Finset.sum_const, smul_eq_mul, mul_one] at h
      rw [aEvenEd_def, ← h]; refine Finset.sum_congr rfl fun k _ ↦ congrArg Finset.card ?_
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp, hm⟩ ↦ ⟨⟨hp, ⟨k + 1, by omega⟩⟩, by omega⟩, fun ⟨⟨hp, ⟨m, hm⟩⟩, hk⟩ ↦ by
        have := ((mex_eq_iff_mem (p := p) (m := p.mex)).mp rfl).1; exact ⟨hp, by omega⟩⟩)
    (fun n ↦ by rw [aEvenEd_def, pEd_def]
                exact (Finset.card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ (by omega)))
    hrow
  simpa only [tsum_mul_left] using hres

/-- Disproof of the literal `n = 0` lower limit in the second identity of Theorem `\label{evthm1}`
(`MexNew6.tex`, lines 441 and 1128): at `q = 0`, the left-hand side equals `aEvenEd 0 = 0`, whereas
the `k = 0` term of the stated right-hand side contributes `1`. -/
theorem aEvenEd_stated_zero_index_false :
    ∃ q : ℂ, ‖q‖ < 1 ∧
      (∑' n : ℕ, (aEvenEd n : ℂ) * q ^ n) ≠
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) *
          ∑' k : ℕ, q ^ (2 * k ^ 2 - k) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k := by
  refine ⟨0, by norm_num, ?_⟩
  have h0 : aEvenEd 0 = 0 := by
    rw [aEvenEd_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ hev
    have hm : p.mex = 1 := mex_eq_iff_mem.mpr ⟨by omega,
      fun h ↦ by have := p.parts_pos h; have := Nat.Partition.le_of_mem_parts h; omega,
      fun _ _ _ ↦ by omega⟩
    exact Nat.not_even_one (hm ▸ hev)
  have hlhs : (∑' n : ℕ, (aEvenEd n : ℂ) * (0 : ℂ) ^ n) = 0 := by
    rw [tsum_eq_single 0]
    · rw [h0, Nat.cast_zero, zero_mul]
    · intro n hn; rw [zero_pow hn, mul_zero]
  have hrhs : (∑' k : ℕ, (0 : ℂ) ^ (2 * k ^ 2 - k) /
      TauCeti.qPochhammer (-(0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) k) = 1 := by
    rw [tsum_eq_single 0]
    · rw [TauCeti.qPochhammer_zero, show 2 * 0 ^ 2 - 0 = 0 from rfl, pow_zero, div_one]
    · intro k hk
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk; have hlt : k < 2 * k ^ 2 := by nlinarith
      rw [zero_pow (by omega : 2 * k ^ 2 - k ≠ 0), zero_div]
  rw [hlhs, hrhs, zero_pow two_ne_zero, neg_zero, TauCeti.qPochhammerInf_zero_left, div_one,
    mul_one]
  exact zero_ne_one

/-! ### 4. Theorem `\label{evthm2}`: Generating Functions for $\sigma_{ed}\mathrm{moex}(n)$ and
$\sigma_{ed}\mathrm{meex}(n)$ -/

private lemma tsum_odd_mul_sq_sub {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) * (q ^ (k ^ 2) * (1 - q ^ (2 * k + 1)))) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 := by
  have hsq : Summable fun k : ℕ ↦ q ^ (k ^ 2) :=
    (summable_linear_mul_pow_norm hq 0 1 (e := fun k ↦ k ^ 2)
      fun k ↦ by nlinarith).of_norm.congr fun _ ↦ by simp
  have h1 : Summable fun k : ℕ ↦ (2 * (k : ℂ) + 1) * q ^ (k ^ 2) :=
    (summable_linear_mul_pow_norm hq 2 1 (e := fun k ↦ k ^ 2)
      fun k ↦ by nlinarith).of_norm.congr fun _ ↦ by push_cast; ring
  have h2 : Summable fun k : ℕ ↦ (2 * (k : ℂ) + 1) * q ^ ((k + 1) ^ 2) :=
    (((summable_nat_add_iff 1).mpr h1).sub
      (((summable_nat_add_iff 1).mpr hsq).mul_left 2)).congr fun _ ↦ by push_cast; ring
  have hrew : (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) * (q ^ (k ^ 2) * (1 - q ^ (2 * k + 1)))) =
      (∑' k : ℕ, (2 * (k : ℂ) + 1) * q ^ (k ^ 2)) -
        (∑' k : ℕ, (2 * (k : ℂ) + 1) * q ^ ((k + 1) ^ 2)) := by
    rw [← h1.tsum_sub h2]; refine tsum_congr fun k ↦ ?_
    push_cast; rw [mul_sub, mul_one, ← pow_add, show k ^ 2 + (2 * k + 1) = (k + 1) ^ 2 by ring]
    ring
  rw [hrew, h1.tsum_eq_zero_add, add_sub_assoc, ← ((summable_nat_add_iff 1).mpr h1).tsum_sub h2,
    show (∑' k : ℕ, ((2 * ((k + 1 : ℕ) : ℂ) + 1) * q ^ ((k + 1) ^ 2) -
      (2 * (k : ℂ) + 1) * q ^ ((k + 1) ^ 2))) = 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) by
      rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by push_cast; ring]
  simp only [Nat.cast_zero, mul_zero, zero_add, zero_pow two_ne_zero, pow_zero, mul_one]
  have hz : Summable fun m : ℤ ↦ q ^ (m.natAbs ^ 2) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨hsq.congr fun _ ↦ by simp, hsq.congr fun _ ↦ by simp⟩
  have hz_eq : (1 : ℂ) + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) = ∑' m : ℤ, q ^ (m.natAbs ^ 2) := by
    rw [tsum_of_nat_of_neg_add_one (f := fun m : ℤ ↦ q ^ (m.natAbs ^ 2))
      (hz.comp_injective Int.ofNat_injective) (hz.comp_injective fun _ _ h ↦ by omega),
      show (∑' k : ℕ, q ^ ((k : ℤ).natAbs ^ 2)) = 1 + ∑' k : ℕ, q ^ ((k + 1) ^ 2) by
        simpa [pow_zero] using hsq.tsum_eq_zero_add,
      show (∑' k : ℕ, q ^ ((-(k + 1 : ℤ)).natAbs ^ 2)) = ∑' k : ℕ, q ^ ((k + 1) ^ 2) from
        tsum_congr fun k ↦ by rw [show (-(k + 1 : ℤ)).natAbs = k + 1 by
          rw [Int.natAbs_neg]; exact_mod_cast Int.natAbs_natCast (k + 1)]]
    ring
  rw [hz_eq]
  by_cases hq0 : q = 0
  · subst hq0; rw [zero_pow two_ne_zero, neg_zero, TauCeti.qPochhammerInf_zero_left, one_pow,
      mul_one, tsum_eq_single (0 : ℤ)]
    · rfl
    · intro m hm; exact zero_pow (by positivity : 0 < m.natAbs ^ 2).ne'
  · have hjtp :=
      QCalculus.tsum_jacobi_triple_product_pos (q := q ^ 2) (z := q) (norm_sq_lt_one hq) hq0
    have hlhs : (∑' m : ℤ, (q ^ 2) ^ (m * (m - 1) / 2) * q ^ m) = ∑' m : ℤ, q ^ (m.natAbs ^ 2) :=
      tsum_congr fun m ↦ by
        rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]
        have hmul := Int.mul_ediv_cancel' (Int.even_mul_pred_self m).two_dvd
        have habs : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
        have hexp : ((2 : ℕ) : ℤ) * (m * (m - 1) / 2) + m = (m.natAbs ^ 2 : ℕ) := by
          change 2 * (m * (m - 1) / 2) + m = _; linarith [show m * (m - 1) + m = m ^ 2 by ring]
        rw [hexp, zpow_natCast]
    rw [hlhs, show -(q ^ 2) / q = -q by field_simp [hq0]] at hjtp; rw [hjtp]; ring

/-- **Theorem `\label{evthm2}` (first identity, unsimplified product from proof line 1137)**:
for `‖q‖ < 1`,
$\sum_{n=0}^{\infty} \sigma_{ed}\mathrm{moex}(n) q^n =
\frac{(-q^2; q^2)_\infty (q^2; q^2)_\infty (-q; q^2)_\infty^2}{(q; q^2)_\infty}$. -/
theorem hasSum_sigmaEdMoex_product {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (sigmaEdMoex n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q (q ^ 2)) := by
  let a : ℕ → ℕ → ℕ := fun n k ↦ (2 * k + 1) * edMoexCard n (2 * k + 1)
  have hrow : ∀ k : ℕ, HasSum (fun n : ℕ ↦ (edMoexCard n (2 * k + 1) : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) *
        (q ^ (k ^ 2) * (1 - q ^ (2 * k + 1)))) := fun k ↦ by
    have h := hasSum_edTemplate hq k 0 0 le_rfl true
    rw [zero_mul, add_zero, ite_eq_left rfl, TauCeti.qPochhammer_zero, div_one] at h
    refine h.congr_fun fun n ↦ ?_; congr 2; rw [edMoexCard]; congr 1; ext p
    simp only [edTemplate, Finset.mem_filter, and_congr_right_iff]; intro _; rw [moex_eq_iff]
    exact ⟨fun ⟨hnot, hall⟩ ↦ ⟨hall, by simp, fun _ ↦ hnot, by simp⟩,
      fun ⟨ho, _, hno, _⟩ ↦ ⟨hno trivial, ho⟩⟩
  have hres := hasSum_of_fixed_k_family (a := a) (H := sigmaEdMoex) hq
    (fun n k _ ↦ by
      have hempty : ((evenDistinct n).filter fun p ↦ moex p = 2 * k + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p _ hm; have := moex_le_two_mul_add_one p; omega
      simp [a, edMoexCard, hempty])
    (fun n ↦ by
      rw [sigmaEdMoex_def, Finset.sum_congr rfl fun p _ ↦
          show moex p = 2 * ((moex p - 1) / 2) + 1 by obtain ⟨k, hk⟩ := odd_moex p; omega,
        ← sum_partition_by_nat _ (fun p ↦ (moex p - 1) / 2) (fun k ↦ 2 * k + 1)
          (fun p _ ↦ by have := moex_le_two_mul_add_one p; omega)]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg ((2 * k + 1) * Finset.card ·) ?_
      ext p; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      obtain ⟨m, hm⟩ := odd_moex p; omega)
    (fun n ↦ by
      rw [sigmaEdMoex_def, pEd_def]
      exact (Finset.sum_le_sum fun p _ ↦
        (moex_le_two_mul_add_one p).trans (Nat.le_succ (2 * n + 1))).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))
    (fun k ↦ ((hrow k).mul_left ((2 * k + 1 : ℕ) : ℂ)).congr_fun fun n ↦ by
      simp only [a, Nat.cast_mul]; ring)
  set C := TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)
  convert hres using 1
  rw [tsum_congr fun k ↦ show ((2 * k + 1 : ℕ) : ℂ) * (C * (q ^ (k ^ 2) * (1 - q ^ (2 * k + 1)))) =
      C * (((2 * k + 1 : ℕ) : ℂ) * (q ^ (k ^ 2) * (1 - q ^ (2 * k + 1)))) by ring,
    tsum_mul_left, tsum_odd_mul_sq_sub hq]; dsimp only [C]; ring

/-- **Theorem `\label{evthm2}` (first identity, repaired simplified form of line 453)**:
for `‖q‖ < 1`,
$\sum_{n=0}^{\infty} \sigma_{ed}\mathrm{moex}(n) q^n =
\frac{(q^2; q^2)_\infty^5}{(q^4; q^4)_\infty (q; q)_\infty^3}$. -/
theorem hasSum_sigmaEdMoex {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (sigmaEdMoex n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 /
        (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * TauCeti.qPochhammerInf q q ^ 3)) := by
  have hbase := hasSum_sigmaEdMoex_product hq; have hq2 := norm_sq_lt_one hq
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hne1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hne_odd := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hne_n2 : TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa only [norm_neg] using hq2)
  have hne4 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hneg := qPochhammerInf_neg_odd_div_even_eq hq
  have hsq_even : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
  have h1 : TauCeti.qPochhammerInf (-q) (q ^ 2) *
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by
    field_simp [hne1, hne2, hne4] at hneg; linear_combination hneg
  convert hbase using 1; symm; field_simp [hne1, hne_odd, hne4]
  calc TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * TauCeti.qPochhammerInf q q ^ 3
      = TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
        (TauCeti.qPochhammerInf (-q) (q ^ 2) *
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))) ^ 2 *
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) := by field_simp [hne4]
    _ = TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 4 *
        (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) /
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)) := by
          rw [h1, qPochhammerInf_odd_mul_even hq, hsq_even]; ring
    _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 4 * TauCeti.qPochhammerInf q (q ^ 2) := by
          field_simp [hne2, hne_n2]

/-- Disproof of the mis-simplified product stated in Theorem `\label{evthm2}` (`MexNew6.tex`,
line 453): at `q = 1 / 2`, equating the true generating function from `hasSum_sigmaEdMoex` to
`(q^2; q^2)_∞^2 (q; q)_∞^3 / (q^4; q^4)_∞` forces `(q; q^2)_∞^6 (q^2; q^2)_∞^3 = 1`, contradicting
`‖(1/2; 1/4)_∞‖ ≤ 1/2` and `‖(1/4; 1/4)_∞‖ ≤ 3/4`. -/
theorem sigmaEdMoex_stated_simplification_false :
    ∃ q : ℂ, ‖q‖ < 1 ∧
      (∑' n : ℕ, (sigmaEdMoex n : ℂ) * q ^ n) ≠
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf q q ^ 3 /
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) := by
  let q : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hq : ‖q‖ < 1 := by rw [Complex.norm_real]; norm_num
  have hq2 := norm_sq_lt_one hq
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  refine ⟨q, hq, fun heq ↦ ?_⟩; rw [(hasSum_sigmaEdMoex hq).tsum_eq] at heq
  have hne1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hne4 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have heq1 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 = TauCeti.qPochhammerInf q q ^ 6 := by
    field_simp [hne1, hne2, hne4] at heq; exact heq
  rw [qPochhammerInf_odd_mul_even hq] at heq1
  have hone : TauCeti.qPochhammerInf q (q ^ 2) ^ 6 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 =
      1 := by apply mul_left_cancel₀ (pow_ne_zero 3 hne2); linear_combination -heq1
  have hub : ∀ a r : ℝ, 0 ≤ a → a < 1 → 0 ≤ r → r < 1 →
      ‖TauCeti.qPochhammerInf (a : ℂ) (r : ℂ)‖ ≤ 1 - a := fun a r ha0 ha1 hr0 hr1 ↦ by
    have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
    have hrc : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr0]
    have hlim := TauCeti.tendsto_qPochhammer hrn a
    have hcast : TauCeti.qPochhammerInf (a : ℂ) (r : ℂ) = ((TauCeti.qPochhammerInf a r : ℝ) : ℂ) :=
      tendsto_nhds_unique ((TauCeti.tendsto_qPochhammer hrc (a : ℂ)).congr fun k ↦ by
        simpa [Complex.ofRealHom_eq_coe] using
          (TauCeti.map_qPochhammer Complex.ofRealHom a r k).symm)
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (ge_of_tendsto' hlim fun k ↦
      (TauCeti.qPochhammer_pos ha1 hr0 hr1.le k).le)]
    simpa [TauCeti.qPochhammer_one] using
      (qPochhammer_real_antitone ha0 ha1 hr0 hr1).le_of_tendsto hlim 1
  have hq2eq : q ^ 2 = ((1 / 4 : ℝ) : ℂ) := by dsimp only [q]; push_cast; norm_num
  have h1 : ‖TauCeti.qPochhammerInf q (q ^ 2)‖ ≤ 1 / 2 := by
    rw [hq2eq]; linarith [hub (1/2) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h2 : ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)‖ ≤ 3 / 4 := by
    rw [hq2eq]; linarith [hub (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hn := congrArg norm hone; rw [norm_one, norm_mul, norm_pow, norm_pow] at hn
  have hle : ‖TauCeti.qPochhammerInf q (q ^ 2)‖ ^ 6 * ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)‖ ^ 3 ≤
      (1 / 2 : ℝ) ^ 6 * (3 / 4 : ℝ) ^ 3 :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 6)
      (pow_le_pow_left₀ (norm_nonneg _) h2 3) (by positivity) (by positivity)
  norm_num at hle; linarith

/-- **Theorem `\label{evthm2}` (second identity)**: for `‖q‖ < 1`,
$\sum_{n=0}^{\infty} \sigma_{ed}\mathrm{meex}(n) q^n =
2 \frac{(-q^2; q^2)_\infty}{(q; q^2)_\infty} \sigma(q^2)$. -/
theorem hasSum_sigmaEdMeex {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (sigmaEdMeex n : ℂ) * q ^ n)
      (2 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) *
        ramanujanSigma (q ^ 2)) := by
  let a : ℕ → ℕ → ℕ := fun n k ↦ (2 * (k + 1)) * edMeexCard n (2 * (k + 1))
  have hrow : ∀ k : ℕ, HasSum (fun n : ℕ ↦ (edMeexCard n (2 * (k + 1)) : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) *
        (q ^ (k * (k + 1)) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (k + 1))) := fun k ↦ by
    have h := hasSum_edTemplate hq 0 k (k + 1) (Nat.le_succ k) false
    rw [zero_pow two_ne_zero, zero_add, ite_eq_right Bool.false_ne_true, mul_one] at h
    refine h.congr_fun fun n ↦ ?_; congr 2; rw [edMeexCard]; congr 1; ext p
    simp only [edTemplate, Finset.mem_filter, and_congr_right_iff]; intro _; rw [meex_eq_iff]
    exact ⟨fun ⟨hnot, hall⟩ ↦ ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), hall,
        fun hf ↦ absurd hf Bool.false_ne_true, fun j h1 h2 ↦ (show j = k by omega) ▸ hnot⟩,
      fun ⟨_, he, _, hne⟩ ↦ ⟨hne k (Nat.lt_succ_self k) le_rfl, he⟩⟩
  have hres := hasSum_of_fixed_k_family (a := a) (H := sigmaEdMeex) hq
    (fun n k _ ↦ by
      have hempty : ((evenDistinct n).filter fun p ↦ meex p = 2 * (k + 1)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p _ hm; have := meex_le_two_mul_add_two p; omega
      simp [a, edMeexCard, hempty])
    (fun n ↦ by
      rw [sigmaEdMeex_def, Finset.sum_congr rfl fun p _ ↦
          show meex p = 2 * (meex p / 2 - 1 + 1) by
            obtain ⟨m, _⟩ := even_meex p; have := two_le_meex p; omega,
        ← sum_partition_by_nat _ (fun p ↦ meex p / 2 - 1) (fun k ↦ 2 * (k + 1))
          (fun p _ ↦ by have := meex_le_two_mul_add_two p; omega)]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg ((2 * (k + 1)) * Finset.card ·) ?_
      ext p; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      obtain ⟨m, _⟩ := even_meex p; have := two_le_meex p; omega)
    (fun n ↦ by
      rw [sigmaEdMeex_def, pEd_def]
      exact (Finset.sum_le_sum fun p _ ↦ meex_le_two_mul_add_two p).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))
    (fun k ↦ ((hrow k).mul_left ((2 * (k + 1) : ℕ) : ℂ)).congr_fun fun n ↦ by
      simp only [a, Nat.cast_mul]; ring)
  set P : ℕ → ℂ := TauCeti.qPochhammer (-q ^ 2) (q ^ 2)
  have hq2 := norm_sq_lt_one hq; have hnq2 : ‖-q ^ 2‖ < 1 := by simpa only [norm_neg] using hq2
  have hA : Summable fun k : ℕ ↦ ((2 * (k + 1) : ℕ) : ℂ) * q ^ (k * (k + 1)) / P k :=
    (summable_linear_pow_div_poch hq 2 2 (e := fun k ↦ k * (k + 1))
      fun k ↦ Nat.le_mul_of_pos_right k (by omega)).congr fun _ ↦ by congr 2; push_cast; ring
  have hsig : Summable fun k : ℕ ↦ q ^ (k * (k + 1)) / P k :=
    summable_pow_div_poch hq fun k ↦ Nat.le_mul_of_pos_right k (by omega)
  have hB : Summable fun k : ℕ ↦ ((2 * (k + 1) : ℕ) : ℂ) * q ^ ((k + 1) * (k + 2)) / P (k + 1) :=
    (((summable_nat_add_iff 1).mpr hA).sub (((summable_nat_add_iff 1).mpr hsig).mul_left 2)).congr
      fun k ↦ by
        rw [← mul_div_assoc, ← sub_div, ← sub_mul,
          show ((2 * (k + 1 + 1) : ℕ) : ℂ) - 2 = ((2 * (k + 1) : ℕ) : ℂ) by push_cast; ring]
  have htelesc : (∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℂ) * (q ^ (k * (k + 1)) / P (k + 1))) =
      2 * ramanujanSigma (q ^ 2) := by
    have hsplit : ∀ k : ℕ, ((2 * (k + 1) : ℕ) : ℂ) * (q ^ (k * (k + 1)) / P (k + 1)) =
        ((2 * (k + 1) : ℕ) : ℂ) * q ^ (k * (k + 1)) / P k -
        ((2 * (k + 1) : ℕ) : ℂ) * q ^ ((k + 1) * (k + 2)) / P (k + 1) := fun k ↦ by
      have hpoch : P (k + 1) = P k * (1 + q ^ (2 * (k + 1))) := by
        rw [show P (k + 1) = TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (k + 1) from rfl,
          TauCeti.qPochhammer_succ]; congr 1
        rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add]; congr 2; ring
      have hne_k : P k ≠ 0 :=
        TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ mul_pow_ne_one hnq2 hq2 j
      have hne_fac : 1 + q ^ (2 * (k + 1)) ≠ 0 := by
        have := sub_ne_zero.mpr (mul_pow_ne_one hnq2 hq2 k).symm
        simpa only [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add,
          show 2 + 2 * k = 2 * (k + 1) by ring] using this
      rw [show q ^ ((k + 1) * (k + 2)) = q ^ (k * (k + 1)) * q ^ (2 * (k + 1)) by
        rw [← pow_add]; congr 1; ring, hpoch]
      field_simp [hne_k, hne_fac]; ring
    simp_rw [hsplit]
    rw [hA.tsum_sub hB, hA.tsum_eq_zero_add, add_sub_assoc,
      ← ((summable_nat_add_iff 1).mpr hA).tsum_sub hB,
      show (∑' k : ℕ, (((2 * (k + 1 + 1) : ℕ) : ℂ) * q ^ ((k + 1) * (k + 1 + 1)) / P (k + 1) -
        ((2 * (k + 1) : ℕ) : ℂ) * q ^ ((k + 1) * (k + 2)) / P (k + 1))) =
        2 * ∑' k : ℕ, q ^ ((k + 1) * (k + 2)) / P (k + 1) by
        rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
        rw [← sub_div, ← sub_mul,
          show ((2 * (k + 1 + 1) : ℕ) : ℂ) - ((2 * (k + 1) : ℕ) : ℂ) = 2 by push_cast; ring,
          mul_div_assoc]]
    have hsig_eq : ramanujanSigma (q ^ 2) = 1 + ∑' k : ℕ, q ^ ((k + 1) * (k + 2)) / P (k + 1) := by
      have hcongr : ramanujanSigma (q ^ 2) = ∑' k : ℕ, q ^ (k * (k + 1)) / P k := by
        rw [ramanujanSigma_def]; refine tsum_congr fun k ↦ ?_
        congr 1; rw [← pow_mul, Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd]
      rw [hcongr, hsig.tsum_eq_zero_add]; simp [P, pow_zero, TauCeti.qPochhammer_zero]
    rw [hsig_eq]
    simp only [P, zero_add, mul_one, pow_zero, TauCeti.qPochhammer_zero, div_one, Nat.cast_ofNat]
    ring
  set C := TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)
  convert hres using 1
  rw [tsum_congr fun k ↦ show ((2 * (k + 1) : ℕ) : ℂ) * (C * (q ^ (k * (k + 1)) / P (k + 1))) =
      C * (((2 * (k + 1) : ℕ) : ℂ) * (q ^ (k * (k + 1)) / P (k + 1))) by ring,
    tsum_mul_left, htelesc]; dsimp only [C]; ring

end Papers.arxiv_2603_13915
