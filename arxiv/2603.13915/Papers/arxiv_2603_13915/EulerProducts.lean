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

public import PaperLib.Analysis.QCalculus.QGauss
public import Papers.arxiv_2603_13915.Defs

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Infinite $q$-Pochhammer Products and Analytic Partition Generating Functions

Provides infinite-product identities for `TauCeti.qPochhammerInf` (including equation `\label{A1}`)
and a general analytic Euler-product bridge connecting weighted integer-partition power series
on the open unit disk `‖q‖ < 1` to infinite products.

## Main declarations

- `qPochhammerInf_eq_tprod`, `qPochhammerInf_neg_eq_tprod`, `euler_qPochhammerInf_identity`,
  `qPochhammerInf_odd_mul_even`, `qPochhammerInf_neg_odd_div_even_eq`,
  `inv_qPochhammerInf_eq_tprod`: infinite $q$-Pochhammer product identities.
- `hasSum_partition_weight_eq_tprod`, `hasSum_partition_parity_weight_eq_tprod`: master analytic
  Euler-product theorems for weighted partitions on `‖q‖ < 1`.
- `hasSum_pOdFrom`, `hasSum_pOd`, `hasSum_pEd`: analytic generating functions for $p_{od}(n, 2m)$,
  $p_{od}(n)$, and $p_{ed}(n)$.

## Source correspondence

Corresponds to the partition generating-function identities and equation `\label{A1}` of
`MexNew6.tex` (`arXiv:2603.13915v1`).
-/

public section

open Filter Finset Complex
open scoped Topology

namespace Papers.arxiv_2603_13915

/-! ### 1. Infinite $q$-Pochhammer Product Identities -/

/-- Multipliability of `k ↦ 1 - a * q ^ k` for `‖q‖ < 1`. -/
theorem multipliable_one_sub_mul_pow {a q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun k : ℕ ↦ 1 - a * q ^ k := by
  have hsum : Summable fun k : ℕ ↦ ‖-(a * q ^ k)‖ := by
    simpa only [norm_neg, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hsum

/-- Infinite product representation `(a; q)_∞ = ∏' k, (1 - a * q ^ k)` for `‖q‖ < 1`. -/
theorem qPochhammerInf_eq_tprod {a q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q = ∏' k : ℕ, (1 - a * q ^ k) := by
  have hm := multipliable_one_sub_mul_pow (a := a) hq
  have h1 : Tendsto (fun n ↦ ∏ k ∈ Finset.range n, (1 - a * q ^ k)) atTop
      (𝓝 (∏' k : ℕ, (1 - a * q ^ k))) := hm.hasProd.tendsto_prod_nat
  have h2 : Tendsto (fun n ↦ ∏ k ∈ Finset.range n, (1 - a * q ^ k)) atTop
      (𝓝 (TauCeti.qPochhammerInf a q)) :=
    (TauCeti.tendsto_qPochhammer hq a).congr fun n ↦ TauCeti.qPochhammer_def a q n
  exact tendsto_nhds_unique h2 h1

/-- Infinite product representation `(-a; q)_∞ = ∏' k, (1 + a * q ^ k)` for `‖q‖ < 1`. -/
theorem qPochhammerInf_neg_eq_tprod {a q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-a) q = ∏' k : ℕ, (1 + a * q ^ k) := by
  rw [qPochhammerInf_eq_tprod hq]
  congr 1; ext k; ring

/-- Infinite product representation `(q; q)_∞ = ∏' k, (1 - q ^ (k + 1))` for `‖q‖ < 1`. -/
theorem qPochhammerInf_self_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' k : ℕ, (1 - q ^ (k + 1)) := by
  rw [qPochhammerInf_eq_tprod hq]
  congr 1; ext k; rw [pow_succ']

/-- Infinite product representation `(-q; q)_∞ = ∏' k, (1 + q ^ (k + 1))` for `‖q‖ < 1`. -/
theorem qPochhammerInf_neg_self_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q = ∏' k : ℕ, (1 + q ^ (k + 1)) := by
  rw [qPochhammerInf_neg_eq_tprod hq]
  congr 1; ext k; rw [pow_succ']

/-- Infinite product representation `(q; q^2)_∞ = ∏' k, (1 - q ^ (2 * k + 1))` for `‖q‖ < 1`. -/
theorem qPochhammerInf_odd_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) = ∏' k : ℕ, (1 - q ^ (2 * k + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  rw [qPochhammerInf_eq_tprod hq2]
  congr 1; ext k; rw [← pow_mul, ← pow_succ']

/-- Infinite product representation `(-q; q^2)_∞ = ∏' k, (1 + q ^ (2 * k + 1))` for `‖q‖ < 1`. -/
theorem qPochhammerInf_neg_odd_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) = ∏' k : ℕ, (1 + q ^ (2 * k + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  rw [qPochhammerInf_neg_eq_tprod hq2]
  congr 1; ext k; rw [← pow_mul, ← pow_succ']

/-- Euler's identity `(-q; q)_∞ * (q; q^2)_∞ = 1` for `‖q‖ < 1`. -/
theorem euler_qPochhammerInf_identity {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2) = 1 := by
  rw [qPochhammerInf_neg_self_eq_tprod hq, qPochhammerInf_odd_eq_tprod hq]
  exact TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq

/-- Splitting `(q; q)_∞ = (q; q^2)_∞ * (q^2; q^2)_∞` for `‖q‖ < 1`. -/
theorem qPochhammerInf_odd_mul_even {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  rw [qPochhammerInf_self_eq_tprod hq, qPochhammerInf_odd_eq_tprod hq,
    qPochhammerInf_self_eq_tprod hq2]
  exact TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq

/-- Equation `\label{A1}`:
$\frac{(-q; q^2)_\infty}{(q^2; q^2)_\infty} =
\frac{(q^2; q^2)_\infty}{(q; q)_\infty (q^4; q^4)_\infty}$ for `‖q‖ < 1`. -/
theorem qPochhammerInf_neg_odd_div_even_eq {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hne1 : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hne4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hsplit1 := qPochhammerInf_odd_mul_even hq
  have hsplit2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring] using qPochhammerInf_odd_mul_even hq2
  have hsq_odd : TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring] using
      QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
  field_simp [hne1, hne2, hne4]
  rw [hsplit1, hsplit2, hsq_odd]
  ring

/-- Inverse of an infinite $q$-Pochhammer product as an infinite product of inverses. -/
theorem inv_qPochhammerInf_eq_tprod {a q : ℂ} (hq : ‖q‖ < 1) (ha : ∀ k : ℕ, a * q ^ k ≠ 1) :
    (TauCeti.qPochhammerInf a q)⁻¹ = ∏' k : ℕ, (1 - a * q ^ k)⁻¹ := by
  have hm := multipliable_one_sub_mul_pow (a := a) hq
  have hne : ∀ k : ℕ, 1 - a * q ^ k ≠ 0 := fun k ↦ sub_ne_zero.mpr (ha k).symm
  have hinv_m : Multipliable fun k : ℕ ↦ (1 - a * q ^ k)⁻¹ := by
    have hlim : Tendsto (fun k : ℕ ↦ 1 - a * q ^ k) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ a * q ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul a
      simpa using tendsto_const_nhds.sub h0
    have hnorm : Summable fun k : ℕ ↦ ‖(1 - a * q ^ k)⁻¹ - 1‖ := by
      have hsum0 : Summable fun k : ℕ ↦ 2 * ‖a‖ * ‖q‖ ^ k := by
        simpa [mul_assoc] using
          (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 * ‖a‖)
      refine Summable.of_norm_bounded_eventually_nat (g := fun k ↦ 2 * ‖a‖ * ‖q‖ ^ k) hsum0 ?_
      filter_upwards
        [hlim.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
      rw [dist_eq_norm] at hk
      have hge : (1 : ℝ) / 2 ≤ ‖1 - a * q ^ k‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (1 - a * q ^ k)
        rw [norm_one, sub_sub_cancel] at htri
        have htri' : ‖(1 - a * q ^ k) - 1‖ = ‖a * q ^ k‖ := by simp
        rw [htri'] at hk
        linarith
      have heq : (1 - a * q ^ k)⁻¹ - 1 = (a * q ^ k) / (1 - a * q ^ k) := by
        field_simp [hne k]; ring
      rw [norm_norm, heq, norm_div, norm_mul, norm_pow]
      calc ‖a‖ * ‖q‖ ^ k / ‖1 - a * q ^ k‖
          ≤ ‖a‖ * ‖q‖ ^ k / (1 / 2) := by gcongr
        _ = 2 * ‖a‖ * ‖q‖ ^ k := by ring
    have hrew : (fun k : ℕ ↦ (1 - a * q ^ k)⁻¹) = fun k ↦ 1 + ((1 - a * q ^ k)⁻¹ - 1) := by
      ext k; ring
    rw [hrew]
    exact multipliable_one_add_of_summable hnorm
  have hprod : (∏' k : ℕ, (1 - a * q ^ k)) * (∏' k : ℕ, (1 - a * q ^ k)⁻¹) = 1 := by
    rw [← hm.tprod_mul hinv_m]
    simp [mul_inv_cancel₀ (hne _)]
  rw [qPochhammerInf_eq_tprod hq]
  exact inv_eq_of_mul_eq_one_right hprod

/-! ### 2. Analytic Partition Generating-Function Bridge -/

private noncomputable def finFunToPartition {N : ℕ} (f : Fin N → ℕ) : Σ n : ℕ, n.Partition :=
  let m : Multiset ℕ := ∑ i : Fin N, Multiset.replicate (f i) (i.1 + 1)
  ⟨m.sum, ⟨m, by
    intro x hx
    rw [Multiset.mem_sum] at hx
    rcases hx with ⟨i, _, hi⟩
    rw [Multiset.mem_replicate] at hi
    omega, rfl⟩⟩

private lemma finFunToPartition_parts {N : ℕ} (f : Fin N → ℕ) :
    (finFunToPartition f).2.parts = ∑ i : Fin N, Multiset.replicate (f i) (i.1 + 1) := rfl

private lemma finFunToPartition_count {N : ℕ} (f : Fin N → ℕ) (x : ℕ) :
    (finFunToPartition f).2.parts.count x =
      if h : 1 ≤ x ∧ x ≤ N then f ⟨x - 1, by omega⟩ else 0 := by
  rw [finFunToPartition_parts, Multiset.count_sum']
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨x - 1, by omega⟩]
    · simp [Nat.sub_add_cancel h.1]
    · intro j _ hne
      rw [Multiset.count_replicate, ite_eq_right]
      intro heq; apply hne; apply Fin.ext; simp only; omega
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Multiset.count_replicate, ite_eq_right]
    intro heq; exact h ⟨by omega, by omega⟩

private lemma finFunToPartition_sum {N : ℕ} (f : Fin N → ℕ) :
    (finFunToPartition f).1 = ∑ i : Fin N, (i.1 + 1) * f i := by
  change (∑ i : Fin N, Multiset.replicate (f i) (i.1 + 1)).sum = _
  rw [Multiset.sum_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

private lemma sigma_partition_ext {p q : Σ n : ℕ, n.Partition}
    (h : p.2.parts = q.2.parts) : p = q := by
  rcases p with ⟨n, pn⟩
  rcases q with ⟨m, pm⟩
  dsimp only at h
  have hnm : n = m := by rw [← pn.parts_sum, ← pm.parts_sum, h]
  subst hnm
  congr 1
  exact Nat.Partition.ext h

private lemma finFunToPartition_injective (N : ℕ) :
    Function.Injective (finFunToPartition (N := N)) := by
  intro f g h
  funext i
  have hparts : (finFunToPartition f).2.parts = (finFunToPartition g).2.parts :=
    congrArg (fun p : Σ n : ℕ, n.Partition ↦ p.2.parts) h
  have hc := congrArg (Multiset.count (i.1 + 1)) hparts
  rw [finFunToPartition_count, finFunToPartition_count] at hc
  have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ N := ⟨by omega, i.2⟩
  simpa [hi] using hc

private lemma finFunToPartition_mem_range_iff {N : ℕ} (p : Σ n : ℕ, n.Partition) :
    p ∈ Set.range (finFunToPartition (N := N)) ↔ ∀ x ∈ p.2.parts, x ≤ N := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    have hc : 0 < (finFunToPartition f).2.parts.count x := Multiset.count_pos.mpr hx
    rw [finFunToPartition_count] at hc
    split_ifs at hc with h
    · exact h.2
    · omega
  · intro hle
    refine ⟨fun i ↦ p.2.parts.count (i.1 + 1), sigma_partition_ext ?_⟩
    ext x
    rw [finFunToPartition_count]
    split_ifs with h
    · simp [Nat.sub_add_cancel h.1]
    · symm; rw [Multiset.count_eq_zero]
      intro hx; exact h ⟨p.2.parts_pos hx, hle x hx⟩

private lemma finFunToPartition_prod_weight {N : ℕ} (w : ℕ → ℕ → ℂ) (q : ℂ) (f : Fin N → ℕ) :
    (finFunToPartition f).2.parts.toFinsupp.prod w * q ^ (finFunToPartition f).1 =
      ∏ i : Fin N, if f i = 0 then 1 else w (i.1 + 1) (f i) * q ^ ((i.1 + 1) * f i) := by
  have hqpow : q ^ (finFunToPartition f).1 = ∏ i : Fin N, q ^ ((i.1 + 1) * f i) := by
    rw [finFunToPartition_sum, ← Finset.prod_pow_eq_pow_sum]
  have hprod : (finFunToPartition f).2.parts.toFinsupp.prod w =
      ∏ i : Fin N, if f i = 0 then 1 else w (i.1 + 1) (f i) := by
    rw [Finsupp.prod]
    let e : Fin N ↪ ℕ := ⟨fun i ↦ i.1 + 1, fun a b h ↦ Fin.ext (by dsimp only at h; omega)⟩
    have he : ∀ i : Fin N, e i = i.1 + 1 := fun _ ↦ rfl
    have hsupp : (finFunToPartition f).2.parts.toFinsupp.support =
        (Finset.univ.filter fun i : Fin N ↦ f i ≠ 0).map e := by
      ext x
      rw [Multiset.toFinsupp_support, Multiset.mem_toFinset, ← Multiset.count_pos,
        finFunToPartition_count, Finset.mem_map]
      constructor
      · intro hc
        split_ifs at hc with h
        · refine ⟨⟨x - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
          rw [he]; simp [Nat.sub_add_cancel h.1]
        · omega
      · rintro ⟨i, hi, rfl⟩
        have hne : f i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hbound : 1 ≤ e i ∧ e i ≤ N := ⟨by rw [he]; omega, by rw [he]; exact i.2⟩
        rw [dite_eq_left hbound]
        have hfin : (⟨e i - 1, by omega⟩ : Fin N) = i :=
          Fin.ext (by change e i - 1 = i.1; rw [he]; simp)
        rw [hfin]
        exact Nat.pos_of_ne_zero hne
    rw [hsupp, Finset.prod_map, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [he, Multiset.toFinsupp_apply]
    have hc : (finFunToPartition f).2.parts.count (i.1 + 1) = f i := by
      rw [finFunToPartition_count]
      have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ N := ⟨by omega, i.2⟩
      simp [hi]
    rw [hc]
    split_ifs <;> simp_all
  rw [hprod, hqpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs with h0
  · simp [h0]
  · rfl

private lemma prod_tsum_fin {N : ℕ} (h : Fin N → ℕ → ℂ)
    (hsum : ∀ i : Fin N, Summable fun c : ℕ ↦ ‖h i c‖) :
    (Summable fun f : Fin N → ℕ ↦ ‖∏ i : Fin N, h i (f i)‖) ∧
      (∏ i : Fin N, ∑' c : ℕ, h i c) = ∑' f : Fin N → ℕ, ∏ i : Fin N, h i (f i) := by
  induction N with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    simp
  | succ N ih =>
    have hprev := ih (fun i ↦ h i.castSucc) (fun i ↦ hsum i.castSucc)
    let e : (Fin (N + 1) → ℕ) ≃ (Fin N → ℕ) × ℕ :=
      { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last N))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ by
          funext i
          cases i using Fin.lastCases <;> simp
        right_inv := fun p ↦ by
          ext i <;> simp }
    have hsplit : ∀ f : Fin (N + 1) → ℕ,
        (∏ i : Fin (N + 1), h i (f i)) =
          (∏ i : Fin N, h i.castSucc ((e f).1 i)) * h (Fin.last N) (e f).2 := fun f ↦
      Fin.prod_univ_castSucc (fun i ↦ h i (f i))
    have hmul_norm : Summable fun p : (Fin N → ℕ) × ℕ ↦
        ‖(∏ i : Fin N, h i.castSucc (p.1 i)) * h (Fin.last N) p.2‖ := by
      simpa only [norm_mul] using
        Summable.mul_of_nonneg hprev.1 (hsum (Fin.last N))
          (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine ⟨?_, ?_⟩
    · refine (e.summable_iff.mpr hmul_norm).congr fun f ↦ ?_
      change ‖(∏ i : Fin N, h i.castSucc ((e f).1 i)) * h (Fin.last N) (e f).2‖ = _
      rw [← hsplit f]
    · rw [Fin.prod_univ_castSucc, hprev.2,
        tsum_mul_tsum_of_summable_norm hprev.1 (hsum (Fin.last N))]
      rw [← e.tsum_eq]
      exact tsum_congr fun f ↦ (hsplit f).symm

private lemma norm_tsum_weight_le (w : ℕ → ℕ → ℂ) {q : ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hq : ‖q‖ < 1) (hrq : r * ‖q‖ < 1)
    (hw : ∀ i ≥ 1, ∀ c ≥ 1, ‖w i c‖ ≤ r ^ c) (i : ℕ) :
    (Summable fun c : ℕ ↦ ‖w (i + 1) (c + 1) * q ^ ((i + 1) * (c + 1))‖) ∧
      (∑' c : ℕ, ‖w (i + 1) (c + 1) * q ^ ((i + 1) * (c + 1))‖) ≤
        (r / (1 - r * ‖q‖)) * ‖q‖ ^ (i + 1) := by
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hpow : ‖q‖ ^ (i + 1) ≤ ‖q‖ := by
    calc ‖q‖ ^ (i + 1) = ‖q‖ ^ i * ‖q‖ := pow_succ ‖q‖ i
      _ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq.le) hq0
      _ = ‖q‖ := one_mul _
  have hri : r * ‖q‖ ^ (i + 1) < 1 := by nlinarith
  have hgeom : Summable fun c : ℕ ↦ (r * ‖q‖ ^ (i + 1)) * (r * ‖q‖ ^ (i + 1)) ^ c :=
    (summable_geometric_of_lt_one (by positivity) hri).mul_left _
  have hle_term : ∀ c : ℕ, ‖w (i + 1) (c + 1) * q ^ ((i + 1) * (c + 1))‖ ≤
      (r * ‖q‖ ^ (i + 1)) * (r * ‖q‖ ^ (i + 1)) ^ c := fun c ↦ by
    rw [norm_mul, norm_pow, ← pow_succ', mul_pow, pow_mul]
    exact mul_le_mul_of_nonneg_right (hw (i + 1) (by omega) (c + 1) (by omega)) (by positivity)
  have hsn : Summable fun c : ℕ ↦ ‖w (i + 1) (c + 1) * q ^ ((i + 1) * (c + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term hgeom
  refine ⟨hsn, ?_⟩
  have hle : (∑' c : ℕ, ‖w (i + 1) (c + 1) * q ^ ((i + 1) * (c + 1))‖) ≤
      r * ‖q‖ ^ (i + 1) * (1 - r * ‖q‖ ^ (i + 1))⁻¹ := by
    calc (∑' c : ℕ, ‖w (i + 1) (c + 1) * q ^ ((i + 1) * (c + 1))‖)
        ≤ ∑' c : ℕ, (r * ‖q‖ ^ (i + 1)) * (r * ‖q‖ ^ (i + 1)) ^ c :=
          hsn.tsum_le_tsum hle_term hgeom
      _ = r * ‖q‖ ^ (i + 1) * (1 - r * ‖q‖ ^ (i + 1))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hri]
  have hdenom : 1 - r * ‖q‖ ≤ 1 - r * ‖q‖ ^ (i + 1) := by nlinarith
  have hpos : 0 < 1 - r * ‖q‖ := by linarith
  calc (∑' c : ℕ, ‖w (i + 1) (c + 1) * q ^ ((i + 1) * (c + 1))‖)
      ≤ r * ‖q‖ ^ (i + 1) * (1 - r * ‖q‖ ^ (i + 1))⁻¹ := hle
    _ ≤ r * ‖q‖ ^ (i + 1) * (1 - r * ‖q‖)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hpos hdenom) (by positivity)
    _ = (r / (1 - r * ‖q‖)) * ‖q‖ ^ (i + 1) := by ring

/-- Master analytic Euler-product generating function for weighted integer partitions on `‖q‖ < 1`.
Given any part-multiplicity weight `w : ℕ → ℕ → ℂ` with `‖w i c‖ ≤ r ^ c` for `i ≥ 1, c ≥ 1`
and `r * ‖q‖ < 1`, the power series of weighted partitions equals the Euler infinite product. -/
theorem hasSum_partition_weight_eq_tprod (w : ℕ → ℕ → ℂ) {q : ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hq : ‖q‖ < 1) (hrq : r * ‖q‖ < 1)
    (hw : ∀ i ≥ 1, ∀ c ≥ 1, ‖w i c‖ ≤ r ^ c) :
    HasSum (fun n : ℕ ↦ (∑ p : n.Partition, p.parts.toFinsupp.prod w) * q ^ n)
      (∏' i : ℕ, (1 + ∑' c : ℕ, w (i + 1) (c + 1) * q ^ ((i + 1) * (c + 1)))) := by
  let h : ℕ → ℕ → ℂ := fun i c ↦ if c = 0 then 1 else w (i + 1) c * q ^ ((i + 1) * c)
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hfactor_sum : ∀ i : ℕ, Summable fun c : ℕ ↦ ‖h i c‖ := by
    intro i
    rw [← summable_nat_add_iff 1]
    exact (norm_tsum_weight_le w hr0 hq hrq hw i).1.congr fun c ↦ by simp [h]
  have hfactor_tsum : ∀ i : ℕ,
      (∑' c : ℕ, h i c) = 1 + ∑' c : ℕ, w (i + 1) (c + 1) * q ^ ((i + 1) * (c + 1)) := by
    intro i
    rw [(hfactor_sum i).of_norm.tsum_eq_zero_add]
    simp [h]
  let g : ℕ → ℂ := fun i ↦ ∑' c : ℕ, w (i + 1) (c + 1) * q ^ ((i + 1) * (c + 1))
  have hg_sum : Summable fun i : ℕ ↦ ‖g i‖ := by
    have hdom : Summable fun i : ℕ ↦ (r / (1 - r * ‖q‖)) * ‖q‖ ^ (i + 1) :=
      ((summable_geometric_of_lt_one hq0 hq).mul_left
        (r / (1 - r * ‖q‖) * ‖q‖)).congr fun i ↦ by rw [pow_succ']; ring
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hdom
    have hwi := norm_tsum_weight_le w hr0 hq hrq hw i
    exact (norm_tsum_le_tsum_norm hwi.1).trans hwi.2
  have hm_prod : Multipliable fun i : ℕ ↦ 1 + g i := multipliable_one_add_of_summable hg_sum
  let term : (Σ n : ℕ, n.Partition) → ℂ := fun p ↦ p.2.parts.toFinsupp.prod w * q ^ p.1
  have hnorm_bound : ∀ N : ℕ,
      (∑' f : Fin N → ℕ, ‖term (finFunToPartition f)‖) ≤
        Real.exp ((r / (1 - r * ‖q‖)) * ‖q‖ / (1 - ‖q‖)) := by
    intro N
    have hpt_real : (∏ i : Fin N, ∑' c : ℕ, ‖h i.1 c‖) =
        ∑' f : Fin N → ℕ, ∏ i : Fin N, ‖h i.1 (f i)‖ := by
      have hnorm_c : ∀ i : Fin N, Summable fun c : ℕ ↦ ‖((‖h i.1 c‖ : ℝ) : ℂ)‖ := fun i ↦ by
        simpa using hfactor_sum i.1
      have hres := (prod_tsum_fin (fun i : Fin N ↦ fun c : ℕ ↦ ((‖h i.1 c‖ : ℝ) : ℂ)) hnorm_c).2
      have h1 : (∏ i : Fin N, ∑' c : ℕ, ((‖h i.1 c‖ : ℝ) : ℂ)) =
          ((∏ i : Fin N, ∑' c : ℕ, ‖h i.1 c‖ : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        exact Finset.prod_congr rfl fun i _ ↦ (Complex.ofReal_tsum _).symm
      have h2 : (∑' f : Fin N → ℕ, ∏ i : Fin N, ((‖h i.1 (f i)‖ : ℝ) : ℂ)) =
          ((∑' f : Fin N → ℕ, ∏ i : Fin N, ‖h i.1 (f i)‖ : ℝ) : ℂ) := by
        simp_rw [← Complex.ofReal_prod]
        exact (Complex.ofReal_tsum _).symm
      exact Complex.ofReal_injective (h1.symm.trans (hres.trans h2))
    have heq_f : ∀ f : Fin N → ℕ, ‖term (finFunToPartition f)‖ = ∏ i : Fin N, ‖h i.1 (f i)‖ := by
      intro f
      simp only [term, finFunToPartition_prod_weight, h, norm_prod]
    simp_rw [heq_f, ← hpt_real]
    have hstep : ∀ i : Fin N, (∑' c : ℕ, ‖h i.1 c‖) ≤
        Real.exp ((r / (1 - r * ‖q‖)) * ‖q‖ ^ (i.1 + 1)) := by
      intro i
      rw [(hfactor_sum i.1).tsum_eq_zero_add]
      have h0 : ‖h i.1 0‖ = 1 := by simp [h]
      rw [h0]
      have htail : (∑' c : ℕ, ‖h i.1 (c + 1)‖) ≤ (r / (1 - r * ‖q‖)) * ‖q‖ ^ (i.1 + 1) := by
        simpa [h] using (norm_tsum_weight_le w hr0 hq hrq hw i.1).2
      calc 1 + ∑' c : ℕ, ‖h i.1 (c + 1)‖
          ≤ 1 + (r / (1 - r * ‖q‖)) * ‖q‖ ^ (i.1 + 1) := by linarith
        _ ≤ Real.exp ((r / (1 - r * ‖q‖)) * ‖q‖ ^ (i.1 + 1)) := by
            linarith [Real.add_one_le_exp ((r / (1 - r * ‖q‖)) * ‖q‖ ^ (i.1 + 1))]
    calc (∏ i : Fin N, ∑' c : ℕ, ‖h i.1 c‖)
        ≤ ∏ i : Fin N, Real.exp ((r / (1 - r * ‖q‖)) * ‖q‖ ^ (i.1 + 1)) := by
          gcongr with i _
          exact hstep i
      _ = Real.exp (∑ i : Fin N, (r / (1 - r * ‖q‖)) * ‖q‖ ^ (i.1 + 1)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp ((r / (1 - r * ‖q‖)) * ‖q‖ / (1 - ‖q‖)) := by
          apply Real.exp_le_exp.mpr
          have hsum_le : (∑ i : Fin N, (r / (1 - r * ‖q‖)) * ‖q‖ ^ (i.1 + 1)) ≤
              ∑' i : ℕ, (r / (1 - r * ‖q‖)) * ‖q‖ ^ (i + 1) := by
            rw [Fin.sum_univ_eq_sum_range (fun i ↦ (r / (1 - r * ‖q‖)) * ‖q‖ ^ (i + 1))]
            refine Summable.sum_le_tsum (Finset.range N) (fun i _ ↦ ?_) ?_
            · have : 0 < 1 - r * ‖q‖ := by linarith
              positivity
            · exact ((summable_geometric_of_lt_one hq0 hq).mul_left
                (r / (1 - r * ‖q‖) * ‖q‖)).congr fun i ↦ by rw [pow_succ']; ring
          refine hsum_le.trans_eq ?_
          have hrw : (fun i : ℕ ↦ (r / (1 - r * ‖q‖)) * ‖q‖ ^ (i + 1)) =
              fun i : ℕ ↦ (r / (1 - r * ‖q‖) * ‖q‖) * ‖q‖ ^ i := by
            ext i; rw [pow_succ']; ring
          rw [hrw, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq]
          ring
  have hterm_norm : Summable fun p : Σ n : ℕ, n.Partition ↦ ‖term p‖ := by
    refine summable_of_sum_le (c := Real.exp ((r / (1 - r * ‖q‖)) * ‖q‖ / (1 - ‖q‖)))
      (fun _ ↦ norm_nonneg _) (fun S ↦ ?_)
    let N : ℕ := S.sup fun p ↦ largestPart p.2
    have hsub : ∀ p ∈ S, p ∈ Set.range (finFunToPartition (N := N)) := by
      intro p hp
      rw [finFunToPartition_mem_range_iff]
      intro x hx
      exact (le_largestPart hx).trans
        (Finset.le_sup (f := fun q : Σ n : ℕ, n.Partition ↦ largestPart q.2) hp)
    let T : Finset (Fin N → ℕ) := S.preimage (finFunToPartition (N := N))
      (fun a _ b _ hab ↦ finFunToPartition_injective N hab)
    have himg : T.image (finFunToPartition (N := N)) = S := by
      ext p
      rw [Finset.mem_image]
      constructor
      · rintro ⟨f, hf, rfl⟩; exact Finset.mem_preimage.mp hf
      · intro hp
        obtain ⟨f, rfl⟩ := hsub p hp
        exact ⟨f, Finset.mem_preimage.mpr hp, rfl⟩
    have hpt := prod_tsum_fin (fun i : Fin N ↦ h i.1) (fun i ↦ hfactor_sum i.1)
    have hsum_f : Summable fun f : Fin N → ℕ ↦ ‖term (finFunToPartition f)‖ := by
      refine hpt.1.congr fun f ↦ ?_
      simp only [term, finFunToPartition_prod_weight, h, norm_prod]
    calc (∑ p ∈ S, ‖term p‖)
        = ∑ f ∈ T, ‖term (finFunToPartition f)‖ := by
          rw [← himg, Finset.sum_image (fun a _ b _ hab ↦ finFunToPartition_injective N hab)]
      _ ≤ ∑' f : Fin N → ℕ, ‖term (finFunToPartition f)‖ :=
          hsum_f.sum_le_tsum T (fun _ _ ↦ norm_nonneg _)
      _ ≤ Real.exp ((r / (1 - r * ‖q‖)) * ‖q‖ / (1 - ‖q‖)) := hnorm_bound N
  have hterm_sum : Summable term := hterm_norm.of_norm
  have hN_eq : ∀ N : ℕ,
      (∏ i ∈ Finset.range N, (1 + g i)) =
        ∑' p : Σ n : ℕ, n.Partition,
          if ∀ x ∈ p.2.parts, x ≤ N then term p else 0 := by
    intro N
    have hpt := prod_tsum_fin (fun i : Fin N ↦ h i.1) (fun i ↦ hfactor_sum i.1)
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ 1 + g i)]
    have h1 : (∏ i : Fin N, (1 + g i)) = ∑' f : Fin N → ℕ, term (finFunToPartition f) := by
      trans (∏ i : Fin N, ∑' c : ℕ, h i.1 c)
      · exact Finset.prod_congr rfl fun i _ ↦ (hfactor_tsum i.1).symm
      · rw [hpt.2]
        exact tsum_congr fun f ↦ by simp [term, finFunToPartition_prod_weight, h]
    rw [h1, ← (finFunToPartition_injective N).tsum_eq (f := fun p ↦
      if ∀ x ∈ p.2.parts, x ≤ N then term p else 0)]
    · refine tsum_congr fun f ↦ ?_
      rw [ite_eq_left ((finFunToPartition_mem_range_iff _).mp ⟨f, rfl⟩)]
    · intro p hp
      rw [finFunToPartition_mem_range_iff]
      by_contra hnot
      simp [Function.mem_support, hnot] at hp
  have htend1 : Tendsto (fun N ↦ ∏ i ∈ Finset.range N, (1 + g i)) atTop
      (𝓝 (∏' i : ℕ, (1 + g i))) :=
    hm_prod.hasProd.tendsto_prod_nat
  have htend2 : Tendsto (fun N ↦ ∏ i ∈ Finset.range N, (1 + g i)) atTop (𝓝 (∑' p, term p)) := by
    simp_rw [hN_eq]
    refine tendsto_tsum_of_dominated_convergence hterm_norm (fun p ↦ ?_) (Eventually.of_forall
      fun N p ↦ ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (largestPart p.2)] with N hN
      rw [ite_eq_left fun x hx ↦ (le_largestPart hx).trans hN]
    · split_ifs <;> simp [norm_nonneg]
  have heq_tprod : (∑' p, term p) = ∏' i : ℕ, (1 + g i) := tendsto_nhds_unique htend2 htend1
  have hhas : HasSum (fun n : ℕ ↦ ∑ p : n.Partition, term ⟨n, p⟩) (∑' p, term p) := by
    have hsigma : HasSum (fun n : ℕ ↦ ∑' p : n.Partition, term ⟨n, p⟩) (∑' p, term p) :=
      hterm_sum.hasSum.sigma (fun n ↦ (hterm_sum.comp_injective
        (fun a b hab ↦ by cases hab; rfl)).hasSum)
    simpa only [tsum_fintype] using hsigma
  rw [heq_tprod] at hhas
  refine hhas.congr_fun fun n ↦ ?_
  simp only [term, Finset.sum_mul]

/-- Parity-split form of `hasSum_partition_weight_eq_tprod`: factors the Euler infinite product into
odd parts `2k + 1` and even parts `2(k + 1)`. -/
theorem hasSum_partition_parity_weight_eq_tprod (w : ℕ → ℕ → ℂ) {q : ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hq : ‖q‖ < 1) (hrq : r * ‖q‖ < 1)
    (hw : ∀ i ≥ 1, ∀ c ≥ 1, ‖w i c‖ ≤ r ^ c) :
    HasSum (fun n : ℕ ↦ (∑ p : n.Partition, p.parts.toFinsupp.prod w) * q ^ n)
      ((∏' k : ℕ, (1 + ∑' c : ℕ, w (2 * k + 1) (c + 1) * q ^ ((2 * k + 1) * (c + 1)))) *
        (∏' k : ℕ, (1 + ∑' c : ℕ, w (2 * k + 2) (c + 1) * q ^ ((2 * k + 2) * (c + 1))))) := by
  have hmain := hasSum_partition_weight_eq_tprod w hr0 hq hrq hw
  let G : ℕ → ℂ := fun i ↦ 1 + ∑' c : ℕ, w (i + 1) (c + 1) * q ^ ((i + 1) * (c + 1))
  have hsum_all : Summable fun i : ℕ ↦ ‖∑' c : ℕ, w (i + 1) (c + 1) * q ^ ((i + 1) * (c + 1))‖ := by
    have hdom : Summable fun i : ℕ ↦ (r / (1 - r * ‖q‖)) * ‖q‖ ^ (i + 1) :=
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
        (r / (1 - r * ‖q‖) * ‖q‖)).congr fun i ↦ by rw [pow_succ']; ring
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hdom
    have hwi := norm_tsum_weight_le w hr0 hq hrq hw i
    exact (norm_tsum_le_tsum_norm hwi.1).trans hwi.2
  have hm_even : Multipliable fun k : ℕ ↦ G (2 * k) :=
    multipliable_one_add_of_summable (hsum_all.comp_injective fun a b h ↦ by omega)
  have hm_odd : Multipliable fun k : ℕ ↦ G (2 * k + 1) :=
    multipliable_one_add_of_summable (hsum_all.comp_injective fun a b h ↦ by omega)
  have hsplit := tprod_even_mul_odd hm_even hm_odd
  simpa only [G] using hsplit.symm ▸ hmain

/-- Helper: `1 + ∑' c, (q^m)^(c+1) = (1 - q^m)⁻¹` for `‖q‖ < 1` and `m ≥ 1`. -/
theorem one_add_tsum_pow_succ_eq_inv {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    1 + ∑' c : ℕ, q ^ (m * (c + 1)) = (1 - q ^ m)⁻¹ := by
  have hqm : ‖q ^ m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hrew : (fun c : ℕ ↦ q ^ (m * (c + 1))) = fun c : ℕ ↦ q ^ m * (q ^ m) ^ c := by
    ext c; rw [mul_add, mul_one, pow_add, pow_mul, mul_comm]
  rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hqm]
  have hne : 1 - q ^ m ≠ 0 := sub_ne_zero.mpr (fun h ↦ by
    have := congrArg norm h; rw [norm_one] at this; linarith)
  field_simp [hne]; ring

/-- Analytic generating function of $p_{od}(n, 2m)$ (distinct odd parts $> 2m$, arbitrary even
parts) on `‖q‖ < 1`. -/
theorem hasSum_pOdFrom (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (pOdFrom n (2 * m) : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ (2 * m + 1)) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  let w : ℕ → ℕ → ℂ := fun i c ↦
    if Odd i then (if 2 * m < i ∧ c = 1 then 1 else 0) else 1
  have hw : ∀ i ≥ 1, ∀ c ≥ 1, ‖w i c‖ ≤ (1 : ℝ) ^ c := by
    intro i _ c _
    simp only [w, one_pow]
    split_ifs <;> simp
  have hmain := hasSum_partition_parity_weight_eq_tprod w zero_le_one hq (by simpa using hq) hw
  have hcoeff : ∀ n : ℕ,
      (∑ p : n.Partition, p.parts.toFinsupp.prod w) = (pOdFrom n (2 * m) : ℂ) := by
    intro n
    rw [pOdFrom_def, oddDistinctFrom_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    have hsplit_sum : ∑ p ∈ oddDistinct n,
        (if ∀ i ∈ p.parts, Odd i → 2 * m < i then (1 : ℂ) else 0) =
        ∑ p : n.Partition,
          if p ∈ oddDistinctFrom n (2 * m) then (1 : ℂ) else 0 := by
      rw [oddDistinct_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [mem_oddDistinctFrom, mem_oddDistinct]
      split_ifs <;> tauto
    simp only [Nat.cast_one]
    rw [hsplit_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ oddDistinctFrom n (2 * m)
    · rw [ite_eq_left hp]
      rw [mem_oddDistinctFrom, mem_oddDistinct] at hp
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Multiset.toFinsupp_support, Multiset.mem_toFinset] at hi
      simp only [w, Multiset.toFinsupp_apply]
      split_ifs with hodd hcond
      · rfl
      · exfalso
        have hc1 : p.parts.count i ≤ 1 := hp.1 i hi hodd
        have hcpos : 1 ≤ p.parts.count i := Multiset.count_pos.mpr hi
        exact hcond ⟨hp.2 i hi hodd, by omega⟩
      · rfl
    · rw [ite_eq_right hp, Finsupp.prod]
      rw [mem_oddDistinctFrom, mem_oddDistinct] at hp
      push Not at hp
      have hex : ∃ i ∈ p.parts, Odd i ∧ (p.parts.count i ≠ 1 ∨ ¬ (2 * m < i)) := by
        by_cases h1 : ∀ i ∈ p.parts, Odd i → p.parts.count i ≤ 1
        · obtain ⟨i, hi, hodd, hle⟩ := hp h1
          exact ⟨i, hi, hodd, Or.inr (by omega)⟩
        · push Not at h1
          obtain ⟨i, hi, hodd, hgt⟩ := h1
          exact ⟨i, hi, hodd, Or.inl (by omega)⟩
      obtain ⟨i, hi, hodd, hbad⟩ := hex
      have hsupp : i ∈ p.parts.toFinsupp.support := by
        rw [Multiset.toFinsupp_support, Multiset.mem_toFinset]; exact hi
      refine Finset.prod_eq_zero hsupp ?_
      simp only [w, Multiset.toFinsupp_apply, ite_eq_left hodd]
      rw [ite_eq_right]
      rintro ⟨hgt, hc1⟩
      rcases hbad with hne | hng
      · exact hne hc1
      · exact hng hgt
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hodd_prod : (∏' k : ℕ, (1 + ∑' c : ℕ, w (2 * k + 1) (c + 1) *
        q ^ ((2 * k + 1) * (c + 1)))) =
      TauCeti.qPochhammerInf (-q ^ (2 * m + 1)) (q ^ 2) := by
    have hterm : ∀ k : ℕ,
        (1 + ∑' c : ℕ, w (2 * k + 1) (c + 1) * q ^ ((2 * k + 1) * (c + 1))) =
          if m ≤ k then 1 + q ^ (2 * k + 1) else 1 := by
      intro k
      have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      by_cases hmk : m ≤ k
      · rw [ite_eq_left hmk]
        congr 1
        rw [tsum_eq_single 0]
        · simp [w, hodd, show 2 * m < 2 * k + 1 by omega]
        · intro c hc; simp [w, hodd, hc]
      · rw [ite_eq_right hmk]
        have h0 : (∑' c : ℕ, w (2 * k + 1) (c + 1) * q ^ ((2 * k + 1) * (c + 1))) = 0 := by
          simp [w, hodd, show ¬ (2 * m < 2 * k + 1) by omega]
        rw [h0, add_zero]
    simp_rw [hterm]
    have hshift : (∏' k : ℕ, (if m ≤ k then (1 : ℂ) + q ^ (2 * k + 1) else 1)) =
        ∏' j : ℕ, (1 + q ^ (2 * (j + m) + 1)) := by
      symm
      trans (∏' j : ℕ, if m ≤ j + m then (1 : ℂ) + q ^ (2 * (j + m) + 1) else 1)
      · exact tprod_congr fun j ↦ by simp
      · refine (add_left_injective m).tprod_eq
          (f := fun k ↦ if m ≤ k then (1 : ℂ) + q ^ (2 * k + 1) else 1) ?_
        intro k hk
        by_contra hnot
        have hle : m ≤ k := by
          by_contra hlt
          simp [Function.mem_mulSupport, hlt] at hk
        exact hnot ⟨k - m, by dsimp only; omega⟩
    rw [hshift, qPochhammerInf_neg_eq_tprod hq2]
    congr 1; ext j
    rw [← pow_mul, ← pow_add]
    congr 2; ring
  have heven_prod : (∏' k : ℕ, (1 + ∑' c : ℕ, w (2 * k + 2) (c + 1) *
        q ^ ((2 * k + 2) * (c + 1)))) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ := by
    have hterm : ∀ k : ℕ,
        (1 + ∑' c : ℕ, w (2 * k + 2) (c + 1) * q ^ ((2 * k + 2) * (c + 1))) =
          (1 - q ^ 2 * (q ^ 2) ^ k)⁻¹ := by
      intro k
      have hnotodd : ¬ Odd (2 * k + 2) := Nat.not_odd_iff_even.mpr ⟨k + 1, by ring⟩
      have heq1 : (∑' c : ℕ, w (2 * k + 2) (c + 1) * q ^ ((2 * k + 2) * (c + 1))) =
          ∑' c : ℕ, q ^ ((2 * k + 2) * (c + 1)) := by
        refine tsum_congr fun c ↦ by simp [w, hnotodd]
      rw [heq1, one_add_tsum_pow_succ_eq_inv hq (by omega)]
      congr 2; rw [← pow_mul, ← pow_add]; congr 1; ring
    simp_rw [hterm]
    rw [inv_qPochhammerInf_eq_tprod hq2]
    intro k heq
    have hn : ‖q ^ 2‖ * ‖q ^ 2‖ ^ k = 1 := by
      have := congrArg norm heq
      simpa only [norm_one, norm_mul, norm_pow] using this
    have hlt : ‖q ^ 2‖ * ‖q ^ 2‖ ^ k < 1 := by
      calc ‖q ^ 2‖ * ‖q ^ 2‖ ^ k ≤ ‖q ^ 2‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq2.le) (norm_nonneg _)
        _ < 1 := by linarith
    linarith
  rw [hodd_prod, heven_prod, ← div_eq_mul_inv] at hmain
  exact hmain.congr_fun fun n ↦ by rw [hcoeff n]

/-- Analytic generating function of $p_{od}(n)$ on `‖q‖ < 1`. -/
theorem hasSum_pOd {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (pOd n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  simpa only [pOdFrom_zero, mul_zero, zero_add, pow_one] using hasSum_pOdFrom 0 hq

/-- Analytic generating function of $p_{ed}(n)$ on `‖q‖ < 1`. -/
theorem hasSum_pEd {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (pEd n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) := by
  let w : ℕ → ℕ → ℂ := fun i c ↦ if Even i then (if c = 1 then 1 else 0) else 1
  have hw : ∀ i ≥ 1, ∀ c ≥ 1, ‖w i c‖ ≤ (1 : ℝ) ^ c := by
    intro i _ c _; simp only [w, one_pow]; split_ifs <;> simp
  have hmain := hasSum_partition_parity_weight_eq_tprod w zero_le_one hq (by simpa using hq) hw
  have hcoeff : ∀ n : ℕ,
      (∑ p : n.Partition, p.parts.toFinsupp.prod w) = (pEd n : ℂ) := by
    intro n
    rw [pEd_def, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one, evenDistinct_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : ∀ i ∈ p.parts, Even i → p.parts.count i ≤ 1
    · rw [ite_eq_left hp, Finsupp.prod]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Multiset.toFinsupp_support, Multiset.mem_toFinset] at hi
      simp only [w, Multiset.toFinsupp_apply]
      split_ifs with heven hc1
      · rfl
      · exfalso
        have := hp i hi heven
        have := Multiset.count_pos.mpr hi
        omega
      · rfl
    · rw [ite_eq_right hp, Finsupp.prod]
      push Not at hp
      obtain ⟨i, hi, heven, hgt⟩ := hp
      have hsupp : i ∈ p.parts.toFinsupp.support := by
        rw [Multiset.toFinsupp_support, Multiset.mem_toFinset]; exact hi
      refine Finset.prod_eq_zero hsupp ?_
      simp only [w, Multiset.toFinsupp_apply, ite_eq_left heven,
        ite_eq_right (by omega : p.parts.count i ≠ 1)]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hodd_prod : (∏' k : ℕ, (1 + ∑' c : ℕ, w (2 * k + 1) (c + 1) *
        q ^ ((2 * k + 1) * (c + 1)))) =
      (TauCeti.qPochhammerInf q (q ^ 2))⁻¹ := by
    have hterm : ∀ k : ℕ,
        (1 + ∑' c : ℕ, w (2 * k + 1) (c + 1) * q ^ ((2 * k + 1) * (c + 1))) =
          (1 - q * (q ^ 2) ^ k)⁻¹ := by
      intro k
      have hneven : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      have heq1 : (∑' c : ℕ, w (2 * k + 1) (c + 1) * q ^ ((2 * k + 1) * (c + 1))) =
          ∑' c : ℕ, q ^ ((2 * k + 1) * (c + 1)) := by
        refine tsum_congr fun c ↦ by simp [w, hneven]
      rw [heq1, one_add_tsum_pow_succ_eq_inv hq (by omega)]
      congr 2; rw [← pow_mul, ← pow_succ']
    simp_rw [hterm]
    rw [inv_qPochhammerInf_eq_tprod hq2]
    intro k heq
    have hn : ‖q‖ * ‖q ^ 2‖ ^ k = 1 := by
      have := congrArg norm heq
      simpa only [norm_one, norm_mul, norm_pow] using this
    have hlt : ‖q‖ * ‖q ^ 2‖ ^ k < 1 := by
      calc ‖q‖ * ‖q ^ 2‖ ^ k ≤ ‖q‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq2.le) (norm_nonneg _)
        _ < 1 := by linarith
    linarith
  have heven_prod : (∏' k : ℕ, (1 + ∑' c : ℕ, w (2 * k + 2) (c + 1) *
        q ^ ((2 * k + 2) * (c + 1)))) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    have hterm : ∀ k : ℕ,
        (1 + ∑' c : ℕ, w (2 * k + 2) (c + 1) * q ^ ((2 * k + 2) * (c + 1))) =
          1 + q ^ 2 * (q ^ 2) ^ k := by
      intro k
      have heven : Even (2 * k + 2) := ⟨k + 1, by ring⟩
      congr 1
      rw [tsum_eq_single 0]
      · simp only [w, ite_eq_left heven, zero_add, ite_true, one_mul, mul_one]
        rw [← pow_mul, ← pow_add]; congr 1; ring
      · intro c hc; simp [w, heven, hc]
    simp_rw [hterm]
    exact (qPochhammerInf_neg_eq_tprod hq2).symm
  rw [hodd_prod, heven_prod, mul_comm, ← div_eq_mul_inv] at hmain
  exact hmain.congr_fun fun n ↦ by rw [hcoeff n]

end Papers.arxiv_2603_13915
