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

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Generating Functions for Excludant Statistics on Odd-Distinct Partitions

Formalizes the analytic $q$-series generating functions and partition identities for minimal
excludant statistics over partitions without repeated odd parts ($\mathcal{P}_{od}(n)$) from
Sections 2 and 3 of `arXiv:2603.13915v1`.

## Main declarations

- `hasSum_aOddOd`, `hasSum_aEvenOd_diff`, `hasSum_aEvenOd`: generating functions for $a^o_{od}(n)$
  and $a^e_{od}(n)$ (`\label{thm_aod}`).
- `hasSum_sigmaOdMoex`, `hasSum_sigmaOdMeex`, `hasSum_sigmaOdMeex_eq_two_mul_tsum_pEd`:
  generating functions for $\sigma_{od}\mathrm{moex}(n)$ and $\sigma_{od}\mathrm{meex}(n)$
  (`\label{thm_sigma}`).
- `sigmaOdMeex_eq_two_mul_pEd`: $\sigma_{od}\mathrm{meex}(n) = 2 p_{ed}(n)$ (`\label{rem2}`).

## Source correspondence

Corresponds to `\label{thm_aod}`, `\label{thm_sigma}`, and `\label{rem2}` of
`MexNew6.tex` (`arXiv:2603.13915v1`).
-/

public section

open Filter Finset Complex
open scoped Topology

namespace Papers.arxiv_2603_13915

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]


/-! ### 3. Generating Functions for $a^o_{od}(n)$ and $a^e_{od}(n)$ (`\label{thm_aod}`) -/

private lemma card_oddDistinct_mex_odd (n k : ℕ) :
    ((oddDistinct n).filter fun p ↦ p.mex = 2 * k + 1).card =
      if 2 * k ^ 2 + k ≤ n then pOdFrom (n - (2 * k ^ 2 + k)) (2 * (k + 1)) else 0 := by
  let S := Finset.Icc 1 (2 * k)
  have hSpos : ∀ x ∈ S, 0 < x := fun _ hx ↦ (Finset.mem_Icc.mp hx).1
  rw [card_oddDistinct_slice hSpos (sum_Icc_two_mul k) (fun p ↦ p.mex = 2 * k + 1)
    (fun _ q ↦ ∀ i ∈ q.parts, Odd i → 2 * (k + 1) < i)
    (fun p hm x hx ↦ (mex_eq_iff_mem.mp hm).2.2 x (Finset.mem_Icc.mp hx).1
      (by have := (Finset.mem_Icc.mp hx).2; omega))
    (fun h q ↦ by
      constructor
      · rintro ⟨hq, hgt⟩
        have hS_odd : ∀ i : ℕ, Odd i → i ∈ S → i ∉ q.parts := fun i hi hiS him ↦ by
          have := hgt i him hi; have := (Finset.mem_Icc.mp hiS).2; omega
        refine ⟨(oddDistinct_addFinsetParts_iff_of_odd_sub hSpos _ h q hS_odd).mpr hq,
          mex_eq_iff_mem.mpr ⟨by omega, ?_, fun t ht0 htlt ↦ ?_⟩⟩
        · rw [← Multiset.count_eq_zero, addFinsetParts_count,
            ite_eq_right (by simp [S]), add_zero, Multiset.count_eq_zero]
          intro hm; have := hgt (2 * k + 1) hm ⟨k, rfl⟩; omega
        · rw [← Multiset.count_pos, addFinsetParts_count,
            ite_eq_left (Finset.mem_Icc.mpr ⟨ht0, by omega⟩)]
          omega
      · rintro ⟨hp, hmex⟩
        rw [mex_eq_iff_mem] at hmex
        have hgt : ∀ i ∈ q.parts, Odd i → 2 * (k + 1) < i := fun i hi hodd ↦ by
          by_contra hle; rcases hodd with ⟨j, rfl⟩
          rcases eq_or_lt_of_le (show 2 * j + 1 ≤ 2 * k + 1 by omega) with heq | hlt
          · exact hmex.2.1 (heq ▸ Multiset.mem_add.mpr (Or.inl hi))
          · exact notMem_parts_of_addFinsetParts_oddDistinct hSpos _ h hp ⟨j, rfl⟩
              (Finset.mem_Icc.mpr ⟨q.parts_pos hi, by omega⟩) hi
        have hS_odd : ∀ i : ℕ, Odd i → i ∈ S → i ∉ q.parts := fun i hi hiS him ↦ by
          have := hgt i him hi; have := (Finset.mem_Icc.mp hiS).2; omega
        exact ⟨(oddDistinct_addFinsetParts_iff_of_odd_sub hSpos _ h q hS_odd).mp hp, hgt⟩)]
  split_ifs <;> simp [pOdFrom_def, oddDistinctFrom_def]

private lemma aOddOd_eq_sum (n : ℕ) :
    aOddOd n = ∑ k ∈ Finset.range (n + 1),
      if 2 * k ^ 2 + k ≤ n then pOdFrom (n - (2 * k ^ 2 + k)) (2 * (k + 1)) else 0 := by
  rw [aOddOd_def, card_partition_by_nat _ (fun p ↦ (p.mex - 1) / 2) (fun p _ ↦ ?_)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : ((oddDistinct n).filter (fun p ↦ Odd p.mex)).filter
        (fun p ↦ (p.mex - 1) / 2 = k) =
        (oddDistinct n).filter (fun p ↦ p.mex = 2 * k + 1) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨h, ⟨m, _⟩⟩, _⟩ ↦ ⟨h, by omega⟩, fun ⟨h, _⟩ ↦ ⟨⟨h, ⟨k, by omega⟩⟩, by omega⟩⟩
    rw [hfilt, card_oddDistinct_mex_odd]
  · have hmex := (mex_eq_iff_mem (p := p)).mp rfl; by_contra hge
    have := Nat.Partition.le_of_mem_parts (hmex.2.2 (n + 1) (by omega) (by omega)); omega

/-- **Theorem `\label{thm_aod}` (equation `\label{thm_aod1}`)**: generating function of
$a^o_{od}(n)$ on $\lVert q \rVert < 1$,
$\sum_{n=0}^{\infty} a^o_{od}(n) q^n =
\frac{(-q; q^2)_\infty}{(q^2; q^2)_\infty} \sum_{k=0}^{\infty} \frac{q^{2k^2+k}}{(-q; q^2)_{k+1}}$.
-/
theorem hasSum_aOddOd {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (aOddOd n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        ∑' k : ℕ, q ^ (2 * k ^ 2 + k) / TauCeti.qPochhammer (-q) (q ^ 2) (k + 1)) := by
  let c₀ : ℕ → ℕ → ℂ := fun k m ↦ (pOdFrom m (2 * (k + 1)) : ℂ)
  let M : ℕ → ℕ := fun k ↦ 2 * k ^ 2 + k
  let G : ℕ → ℂ := fun k ↦
    TauCeti.qPochhammerInf (-q ^ (2 * (k + 1) + 1)) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
  have hM : ∀ k : ℕ, k ≤ M k := fun k ↦ by dsimp only [M]; omega
  have hsumm : Summable fun k : ℕ ↦
      q ^ (2 * k ^ 2 + k) / TauCeti.qPochhammer (-q) (q ^ 2) (k + 1) :=
    summable_div_qPochhammer_of_norm_le (norm_sq_lt_one hq) (qPochhammerInf_neg_ne_zero hq)
      (norm_nonneg q) hq zero_le_one fun k ↦ by
        rw [one_mul, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  exact hasSum_tsum_shift_of_summable_bound (c₀ := c₀) (M := M) (G := G)
    (H := fun n ↦ (aOddOd n : ℂ)) hq (fun _ ↦ Nat.cast_nonneg _) (summable_pOd_norm hq) hM
    (fun k m ↦ show ‖c₀ k m‖ ≤ (pOd m : ℝ) by
      dsimp only [c₀]; rw [Complex.norm_natCast, Nat.cast_le]; exact pOdFrom_le_pOd _ _)
    (fun k ↦ hasSum_pOdFrom (k + 1) hq)
    (hasSum_of_eq_range_sum (c₀ := c₀) (M := M) hM fun n ↦ by
      rw [aOddOd_eq_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [c₀, M]; split_ifs <;> simp)
    (by
      dsimp only [M, G]; simp_rw [pow_mul_qPochhammerInf_neg_shift hq]
      exact hsumm.hasSum.mul_left _)

private lemma card_oddDistinctFrom_notMem_even (m r : ℕ) (hr : 1 ≤ r) :
    ((oddDistinctFrom m (2 * r)).filter fun q ↦ 2 * r ∉ q.parts).card +
      (if 2 * r ≤ m then pOdFrom (m - 2 * r) (2 * r) else 0) = pOdFrom m (2 * r) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := oddDistinctFrom m (2 * r)) (p := fun q ↦ 2 * r ∉ q.parts)
  simp only [not_not] at hsplit; conv_rhs => rw [pOdFrom_def, ← hsplit]
  congr 1; let S : Finset ℕ := {2 * r}
  have hSpos : ∀ x ∈ S, 0 < x := fun _ hx ↦ by have := Finset.mem_singleton.mp hx; omega
  have hSeven : ∀ x ∈ S, Even x := fun _ hx ↦ by
    rw [Finset.mem_singleton.mp hx]; exact ⟨r, by ring⟩
  rw [oddDistinctFrom_def, Finset.filter_filter,
    card_oddDistinct_slice hSpos (Finset.sum_singleton _ _)
      (fun p ↦ (∀ i ∈ p.parts, Odd i → 2 * r < i) ∧ 2 * r ∈ p.parts)
      (fun _ q ↦ ∀ i ∈ q.parts, Odd i → 2 * r < i)
      (fun p hp x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hp.2)
      (fun h q ↦ by
        rw [oddDistinct_addFinsetParts_iff_of_even hSpos hSeven _ h q]
        refine ⟨fun ⟨hq, hgt⟩ ↦ ⟨hq, fun i hi hodd ↦ ?_, ?_⟩,
          fun ⟨hq, hgt, _⟩ ↦ ⟨hq, fun i hi hodd ↦ hgt i (Multiset.mem_add.mpr (Or.inl hi)) hodd⟩⟩
        · rcases Multiset.mem_add.mp hi with hiq | hiS
          · exact hgt i hiq hodd
          · have := Finset.mem_singleton.mp (Finset.mem_val.mp hiS)
            rcases hodd with ⟨j, rfl⟩; omega
        · exact Multiset.mem_add.mpr (Or.inr (Finset.mem_singleton_self _)))]
  split_ifs <;> simp [pOdFrom_def, oddDistinctFrom_def]

private lemma card_oddDistinct_mex_even_succ (n k : ℕ) :
    ((oddDistinct n).filter fun p ↦ p.mex = 2 * (k + 1)).card =
      if 2 * (k + 1) ^ 2 - (k + 1) ≤ n then
        ((oddDistinctFrom (n - (2 * (k + 1) ^ 2 - (k + 1))) (2 * (k + 1))).filter
          fun q ↦ 2 * (k + 1) ∉ q.parts).card
      else 0 := by
  let S := Finset.Icc 1 (2 * k + 1)
  have hSpos : ∀ x ∈ S, 0 < x := fun _ hx ↦ (Finset.mem_Icc.mp hx).1
  have hSsum : ∑ x ∈ S, x = 2 * (k + 1) ^ 2 - (k + 1) := by
    simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using
      sum_Icc_two_mul_sub_one (k := k + 1) (by omega)
  rw [card_oddDistinct_slice hSpos hSsum (fun p ↦ p.mex = 2 * (k + 1))
    (fun _ q ↦ (∀ i ∈ q.parts, Odd i → 2 * (k + 1) < i) ∧ 2 * (k + 1) ∉ q.parts)
    (fun p hm x hx ↦ (mex_eq_iff_mem.mp hm).2.2 x (Finset.mem_Icc.mp hx).1
      (by have := (Finset.mem_Icc.mp hx).2; omega))
    (fun h q ↦ by
      have hk_le : k ≤ 2 * (k + 1) ^ 2 - (k + 1) := by
        have : k + (k + 1) ≤ 2 * (k + 1) ^ 2 := by nlinarith
        omega
      constructor
      · rintro ⟨hq, hgt, hnot2⟩
        have hS_odd : ∀ i : ℕ, Odd i → i ∈ S → i ∉ q.parts := fun i hi hiS him ↦ by
          have := hgt i him hi; have := (Finset.mem_Icc.mp hiS).2; omega
        refine ⟨(oddDistinct_addFinsetParts_iff_of_odd_sub hSpos hSsum h q hS_odd).mpr hq,
          mex_eq_iff_mem.mpr ⟨by omega, ?_, fun t ht0 htlt ↦ ?_⟩⟩
        · rw [← Multiset.count_eq_zero, addFinsetParts_count,
            ite_eq_right (by simp [S]; omega), add_zero, Multiset.count_eq_zero]; exact hnot2
        · rw [← Multiset.count_pos, addFinsetParts_count,
            ite_eq_left (Finset.mem_Icc.mpr ⟨ht0, by omega⟩)]; omega
      · rintro ⟨hp, hmex⟩
        rw [mex_eq_iff_mem] at hmex
        have hgt : ∀ i ∈ q.parts, Odd i → 2 * (k + 1) < i := fun i hi hodd ↦ by
          by_contra hle'; rcases hodd with ⟨j, rfl⟩
          exact notMem_parts_of_addFinsetParts_oddDistinct hSpos hSsum h hp ⟨j, rfl⟩
            (Finset.mem_Icc.mpr ⟨q.parts_pos hi, by omega⟩) hi
        have hS_odd : ∀ i : ℕ, Odd i → i ∈ S → i ∉ q.parts := fun i hi hiS him ↦ by
          have := hgt i him hi; have := (Finset.mem_Icc.mp hiS).2; omega
        exact ⟨(oddDistinct_addFinsetParts_iff_of_odd_sub hSpos hSsum h q hS_odd).mp hp, hgt,
          fun hm2 ↦ hmex.2.1 (Multiset.mem_add.mpr (Or.inl hm2))⟩)]
  split_ifs <;> simp [oddDistinctFrom_def, Finset.filter_filter]

private lemma aEvenOd_eq_sum (n : ℕ) :
    aEvenOd n = ∑ k ∈ Finset.range (n + 1),
      if 2 * (k + 1) ^ 2 - (k + 1) ≤ n then
        ((oddDistinctFrom (n - (2 * (k + 1) ^ 2 - (k + 1))) (2 * (k + 1))).filter
          fun q ↦ 2 * (k + 1) ∉ q.parts).card
      else 0 := by
  rw [aEvenOd_def, card_partition_by_nat _ (fun p ↦ p.mex / 2 - 1) (fun p _ ↦ ?_)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : ((oddDistinct n).filter (fun p ↦ Even p.mex)).filter
        (fun p ↦ p.mex / 2 - 1 = k) =
        (oddDistinct n).filter (fun p ↦ p.mex = 2 * (k + 1)) := by
      ext p; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hp', ⟨r, hr⟩⟩, hk⟩; have := (mex_eq_iff_mem (p := p)).mp rfl; exact ⟨hp', by omega⟩
      · rintro ⟨hp', hm⟩; exact ⟨⟨hp', ⟨k + 1, by omega⟩⟩, by omega⟩
    rw [hfilt, card_oddDistinct_mex_even_succ]
  · have hmex := (mex_eq_iff_mem (p := p)).mp rfl; by_contra hge
    have := Nat.Partition.le_of_mem_parts (hmex.2.2 (n + 1) (by omega) (by omega)); omega

/-- **Theorem `\label{thm_aod}` (equation `\label{thm_aod2}`, unsplit difference form)**:
for $\lVert q \rVert < 1$,
$\sum_{n=0}^{\infty} a^e_{od}(n) q^n =
\frac{(-q; q^2)_\infty}{(q^2; q^2)_\infty}
\sum_{k=0}^{\infty} \frac{q^{2k^2-k}(1 - q^{2k})}{(-q; q^2)_k}$. -/
theorem hasSum_aEvenOd_diff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (aEvenOd n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        ∑' k : ℕ, q ^ (2 * k ^ 2 - k) * (1 - q ^ (2 * k)) /
          TauCeti.qPochhammer (-q) (q ^ 2) k) := by
  let c₀ : ℕ → ℕ → ℂ := fun k m ↦
    (((oddDistinctFrom m (2 * (k + 1))).filter fun p ↦ 2 * (k + 1) ∉ p.parts).card : ℂ)
  let M : ℕ → ℕ := fun k ↦ 2 * (k + 1) ^ 2 - (k + 1)
  let G : ℕ → ℂ := fun k ↦ (1 - q ^ (2 * (k + 1))) *
    (TauCeti.qPochhammerInf (-q ^ (2 * (k + 1) + 1)) (q ^ 2) /
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))
  have hM_le : ∀ k : ℕ, k ≤ M k := fun k ↦ by
    dsimp only [M]; have hsq : k + (k + 1) ≤ 2 * (k + 1) ^ 2 := by nlinarith
    omega
  have hrow : ∀ k : ℕ, HasSum (fun m : ℕ ↦ c₀ k m * q ^ m) (G k) := fun k ↦ by
    have h1 := hasSum_pOdFrom (k + 1) hq
    have h2 := hasSum_shift_ite_le (f := fun m ↦ (pOdFrom m (2 * (k + 1)) : ℂ)) (2 * (k + 1)) h1
    rw [show G k =
        TauCeti.qPochhammerInf (-q ^ (2 * (k + 1) + 1)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) -
        q ^ (2 * (k + 1)) *
          (TauCeti.qPochhammerInf (-q ^ (2 * (k + 1) + 1)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) by dsimp only [G]; ring]
    refine (h1.sub h2).congr_fun fun m ↦ ?_
    rw [← sub_mul]; congr 1; refine eq_sub_of_add_eq ?_
    dsimp only [c₀]; exact_mod_cast card_oddDistinctFrom_notMem_even m (k + 1) (by omega)
  have hterm_eq : ∀ k : ℕ, q ^ M k * G k =
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        (q ^ (2 * (k + 1) ^ 2 - (k + 1)) * (1 - q ^ (2 * (k + 1))) /
          TauCeti.qPochhammer (-q) (q ^ 2) (k + 1)) := fun k ↦ by
    dsimp only [M, G]; rw [qPochhammerInf_neg_shift_div hq (k + 1)]; ring
  have hsumm : Summable fun k : ℕ ↦
      q ^ (2 * k ^ 2 - k) * (1 - q ^ (2 * k)) / TauCeti.qPochhammer (-q) (q ^ 2) k :=
    summable_div_qPochhammer_of_norm_le (norm_sq_lt_one hq) (qPochhammerInf_neg_ne_zero hq)
      (norm_nonneg q) hq (by norm_num : (0 : ℝ) ≤ 2) fun k ↦ by
        rw [norm_mul, norm_pow]
        have h1 : ‖1 - q ^ (2 * k)‖ ≤ 2 := (norm_sub_le 1 _).trans (by
          rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * k)])
        have hkle : k ≤ 2 * k ^ 2 - k := by
          rcases k with _ | k; · simp
          · have : k + 1 + (k + 1) ≤ 2 * (k + 1) ^ 2 := by nlinarith
            omega
        exact (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hkle)
          h1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have htsum_shift : (∑' k : ℕ, q ^ M k * G k) =
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' k : ℕ, q ^ (2 * k ^ 2 - k) * (1 - q ^ (2 * k)) /
          TauCeti.qPochhammer (-q) (q ^ 2) k := by
    simp_rw [hterm_eq]; rw [tsum_mul_left]; congr 1; rw [hsumm.tsum_eq_zero_add]; simp
  have hsG : Summable fun k : ℕ ↦ q ^ M k * G k := by
    simp_rw [hterm_eq]; exact (hsumm.comp_injective (add_left_injective 1)).mul_left _
  exact hasSum_tsum_shift_of_summable_bound (c₀ := c₀) (M := M) (G := G)
    (H := fun n ↦ (aEvenOd n : ℂ)) hq (fun _ ↦ Nat.cast_nonneg _) (summable_pOd_norm hq) hM_le
    (fun k m ↦ show ‖c₀ k m‖ ≤ (pOd m : ℝ) by
      dsimp only [c₀]; rw [Complex.norm_natCast, Nat.cast_le, pOd_def]
      refine Finset.card_le_card fun p hp ↦ ?_
      rw [Finset.mem_filter, mem_oddDistinctFrom] at hp; exact hp.1.1)
    hrow
    (hasSum_of_eq_range_sum (c₀ := c₀) (M := M) hM_le fun n ↦ by
      rw [aEvenOd_eq_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [c₀, M]; split_ifs <;> simp)
    (htsum_shift ▸ hsG.hasSum)

/-- **Theorem `\label{thm_aod}` (equation `\label{thm_aod2}`)**: generating function of
$a^e_{od}(n)$ on $\lVert q \rVert < 1$,
$\sum_{n=0}^{\infty} a^e_{od}(n) q^n =
\frac{(-q; q^2)_\infty}{(q^2; q^2)_\infty}
\left(v_2(q) - \sum_{k=0}^{\infty} \frac{q^{2k^2+k}}{(-q; q^2)_k}\right)$. -/
theorem hasSum_aEvenOd {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (aEvenOd n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        (andrewsV2 q - ∑' k : ℕ, q ^ (2 * k ^ 2 + k) / TauCeti.qPochhammer (-q) (q ^ 2) k)) := by
  have hs1 : Summable fun k : ℕ ↦ q ^ (2 * k ^ 2 - k) / TauCeti.qPochhammer (-q) (q ^ 2) k :=
    summable_div_qPochhammer_of_norm_le (norm_sq_lt_one hq) (qPochhammerInf_neg_ne_zero hq)
      (norm_nonneg q) hq zero_le_one fun k ↦ by
        rw [one_mul, norm_pow]
        have hkle : k ≤ 2 * k ^ 2 - k := by
          rcases k with _ | k; · simp
          · have : k + 1 + (k + 1) ≤ 2 * (k + 1) ^ 2 := by nlinarith
            omega
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hkle
  have hs2 : Summable fun k : ℕ ↦ q ^ (2 * k ^ 2 + k) / TauCeti.qPochhammer (-q) (q ^ 2) k :=
    summable_div_qPochhammer_of_norm_le (norm_sq_lt_one hq) (qPochhammerInf_neg_ne_zero hq)
      (norm_nonneg q) hq zero_le_one fun k ↦ by
        rw [one_mul, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have hmain := hasSum_aEvenOd_diff hq; rw [andrewsV2_def]
  have hsplit : (∑' k : ℕ, q ^ (2 * k ^ 2 - k) * (1 - q ^ (2 * k)) /
        TauCeti.qPochhammer (-q) (q ^ 2) k) =
      (∑' k : ℕ, q ^ (2 * k ^ 2 - k) / TauCeti.qPochhammer (-q) (q ^ 2) k) -
        ∑' k : ℕ, q ^ (2 * k ^ 2 + k) / TauCeti.qPochhammer (-q) (q ^ 2) k := by
    rw [← hs1.tsum_sub hs2]; refine tsum_congr fun k ↦ ?_
    have h2k : 2 * k ≤ 2 * k ^ 2 := by nlinarith
    rw [mul_sub, mul_one, ← pow_add, sub_div]; congr 3; omega
  rwa [hsplit] at hmain

/-! ### 4. Generating Functions for $\sigma_{od}\mathrm{moex}(n)$ and $\sigma_{od}\mathrm{meex}(n)$
(`\label{thm_sigma}`, `\label{rem2}`) -/

private lemma card_oddDistinct_two_mul_lt_moex (n k : ℕ) :
    ((oddDistinct n).filter fun p ↦ 2 * k < moex p).card =
      if k ^ 2 ≤ n then pOdFrom (n - k ^ 2) (2 * k) else 0 := by
  let S := (Finset.range k).image (fun j ↦ 2 * j + 1)
  have hSpos : ∀ x ∈ S, 0 < x := fun _ hx ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; omega
  rw [card_oddDistinct_slice hSpos (sum_image_odd_range k) (fun p ↦ 2 * k < moex p)
    (fun _ q ↦ ∀ i ∈ q.parts, Odd i → 2 * k < i)
    (fun p hm x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact (two_mul_lt_moex_iff.mp hm) j (Finset.mem_range.mp hj))
    (fun h q ↦ by
      constructor
      · rintro ⟨hq, hgt⟩
        have hS_odd : ∀ i : ℕ, Odd i → i ∈ S → i ∉ q.parts := fun i hi hiS him ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hiS
          have := hgt _ him hi; have := Finset.mem_range.mp hj; omega
        refine ⟨(oddDistinct_addFinsetParts_iff_of_odd_sub hSpos _ h q hS_odd).mpr hq,
          two_mul_lt_moex_iff.mpr fun j hj ↦ Multiset.mem_add.mpr (Or.inr
            (Finset.mem_val.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))))⟩
      · rintro ⟨hp, hm⟩
        have hgt : ∀ i ∈ q.parts, Odd i → 2 * k < i := fun i hi hodd ↦ by
          by_contra hle; rcases hodd with ⟨j, rfl⟩
          exact notMem_parts_of_addFinsetParts_oddDistinct hSpos _ h hp ⟨j, rfl⟩
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) hi
        have hS_odd : ∀ i : ℕ, Odd i → i ∈ S → i ∉ q.parts := fun i hi hiS him ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hiS
          have := hgt _ him hi; have := Finset.mem_range.mp hj; omega
        exact ⟨(oddDistinct_addFinsetParts_iff_of_odd_sub hSpos _ h q hS_odd).mp hp, hgt⟩)]
  split_ifs <;> simp [pOdFrom_def, oddDistinctFrom_def]

private lemma sigmaOdMoex_eq_sum (n : ℕ) :
    sigmaOdMoex n = pOd n + 2 * ∑ k ∈ Finset.range (n + 1),
      if (k + 1) ^ 2 ≤ n then pOdFrom (n - (k + 1) ^ 2) (2 * (k + 1)) else 0 := by
  rw [sigmaOdMoex_def, pOd_def]
  have hmoex_id : ∀ p : n.Partition,
      moex p = 1 + 2 * ((Finset.range (n + 1)).filter fun k ↦ 2 * k + 1 < moex p).card := fun p ↦ by
    rcases odd_moex p with ⟨m, hm⟩
    have hmn : m ≤ n := by
      by_contra hgt
      have := Nat.Partition.le_of_mem_parts (mem_of_odd_lt_moex (p := p) (k := n) (by omega)); omega
    have hfilt : (Finset.range (n + 1)).filter (fun k ↦ 2 * k + 1 < moex p) =
        Finset.range m := by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, Finset.card_range]; omega
  calc ∑ p ∈ oddDistinct n, moex p
      = ∑ p ∈ oddDistinct n,
          (1 + 2 * ((Finset.range (n + 1)).filter fun k ↦ 2 * k + 1 < moex p).card) :=
        Finset.sum_congr rfl fun p _ ↦ hmoex_id p
    _ = (oddDistinct n).card + 2 * ∑ k ∈ Finset.range (n + 1),
          ((oddDistinct n).filter fun p ↦ 2 * k + 1 < moex p).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum]
        congr 2; simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ = (oddDistinct n).card + 2 * ∑ k ∈ Finset.range (n + 1),
          if (k + 1) ^ 2 ≤ n then pOdFrom (n - (k + 1) ^ 2) (2 * (k + 1)) else 0 := by
        congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hiff : ∀ p : n.Partition, 2 * k + 1 < moex p ↔ 2 * (k + 1) < moex p := fun p ↦ by
          rcases odd_moex p with ⟨m, hm⟩; omega
        simp_rw [hiff]; exact card_oddDistinct_two_mul_lt_moex n (k + 1)

/-- **Theorem `\label{thm_sigma}` (equation `\label{thm_sigma1}`)**: generating function of
$\sigma_{od}\mathrm{moex}(n)$ on $\lVert q \rVert < 1$,
$\sum_{n=0}^{\infty} \sigma_{od}\mathrm{moex}(n) q^n =
\frac{(-q; q^2)_\infty}{(q^2; q^2)_\infty} (1 + \sigma^*(-q))$. -/
theorem hasSum_sigmaOdMoex {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (sigmaOdMoex n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        (1 + cohenSigmaStar (-q))) := by
  let c₀ : ℕ → ℕ → ℂ := fun k m ↦ (pOdFrom m (2 * (k + 1)) : ℂ)
  let M : ℕ → ℕ := fun k ↦ (k + 1) ^ 2
  let G : ℕ → ℂ := fun k ↦
    TauCeti.qPochhammerInf (-q ^ (2 * (k + 1) + 1)) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
  let H : ℕ → ℂ := fun n ↦ ((∑ k ∈ Finset.range (n + 1),
      if (k + 1) ^ 2 ≤ n then pOdFrom (n - (k + 1) ^ 2) (2 * (k + 1)) else 0 : ℕ) : ℂ)
  have hM : ∀ k : ℕ, k ≤ M k := fun k ↦ by dsimp only [M]; nlinarith
  have hsumm : Summable fun k : ℕ ↦
      q ^ ((k + 1) ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (k + 1) :=
    summable_div_qPochhammer_of_norm_le (norm_sq_lt_one hq) (qPochhammerInf_neg_ne_zero hq)
      (norm_nonneg q) hq zero_le_one fun k ↦ by
        rw [one_mul, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  have htail := hasSum_tsum_shift_of_summable_bound (c₀ := c₀) (M := M) (G := G) (H := H) hq
    (fun _ ↦ Nat.cast_nonneg _) (summable_pOd_norm hq) hM
    (fun k m ↦ show ‖c₀ k m‖ ≤ (pOd m : ℝ) by
      dsimp only [c₀]; rw [Complex.norm_natCast, Nat.cast_le]; exact pOdFrom_le_pOd _ _)
    (fun k ↦ hasSum_pOdFrom (k + 1) hq)
    (hasSum_of_eq_range_sum (c₀ := c₀) (M := M) hM fun n ↦ by
      dsimp only [H, c₀, M]; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp)
    (by
      dsimp only [M, G]; simp_rw [pow_mul_qPochhammerInf_neg_shift hq]
      exact hsumm.hasSum.mul_left _)
  have heqS : TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) +
      2 * (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        ∑' k : ℕ, q ^ ((k + 1) ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (k + 1)) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        (1 + cohenSigmaStar (-q)) := by rw [cohenSigmaStar_neg]; ring
  rw [← heqS]
  refine ((hasSum_pOd hq).add (htail.mul_left 2)).congr_fun fun n ↦ ?_
  dsimp only [H]; rw [sigmaOdMoex_eq_sum]; push_cast; ring

private lemma card_oddDistinct_two_mul_lt_meex (n k : ℕ) :
    ((oddDistinct n).filter fun p ↦ 2 * k < meex p).card =
      if k * (k + 1) ≤ n then pOd (n - k * (k + 1)) else 0 := by
  let S := (Finset.range k).image (fun j ↦ 2 * (j + 1))
  have hSpos : ∀ x ∈ S, 0 < x := fun _ hx ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; omega
  have hSeven : ∀ x ∈ S, Even x := fun _ hx ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨j + 1, by ring⟩
  rw [card_oddDistinct_slice hSpos (sum_image_pos_even_range k) (fun p ↦ 2 * k < meex p)
    (fun _ _ ↦ True)
    (fun p hm x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact (two_mul_lt_meex_iff.mp hm) j (Finset.mem_range.mp hj))
    (fun h q ↦ by
      rw [oddDistinct_addFinsetParts_iff_of_even hSpos hSeven _ h q]
      refine ⟨fun ⟨hq, _⟩ ↦ ⟨hq, two_mul_lt_meex_iff.mpr fun j hj ↦ Multiset.mem_add.mpr (Or.inr
        (Finset.mem_val.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))))⟩,
        fun ⟨hq, _⟩ ↦ ⟨hq, trivial⟩⟩)]
  split_ifs <;> simp [pOd_def]

private lemma sigmaOdMeex_eq_sum (n : ℕ) :
    sigmaOdMeex n = 2 * ∑ k ∈ Finset.range (n + 1),
      if k * (k + 1) ≤ n then pOd (n - k * (k + 1)) else 0 := by
  rw [sigmaOdMeex_def]
  have hmeex_id : ∀ p : n.Partition,
      meex p = 2 * ((Finset.range (n + 1)).filter fun k ↦ 2 * k < meex p).card := fun p ↦ by
    rcases even_meex p with ⟨m, hm⟩; have hm_pos : 0 < m := by have := two_le_meex p; omega
    have hmn : m ≤ n + 1 := by
      by_contra hgt; have := Nat.Partition.le_of_mem_parts
        (mem_of_pos_even_lt_meex (p := p) (k := n) (by omega)); omega
    have hfilt : (Finset.range (n + 1)).filter (fun k ↦ 2 * k < meex p) =
        Finset.range m := by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, Finset.card_range]; omega
  calc ∑ p ∈ oddDistinct n, meex p
      = ∑ p ∈ oddDistinct n,
          2 * ((Finset.range (n + 1)).filter fun k ↦ 2 * k < meex p).card :=
        Finset.sum_congr rfl fun p _ ↦ hmeex_id p
    _ = 2 * ∑ k ∈ Finset.range (n + 1),
          ((oddDistinct n).filter fun p ↦ 2 * k < meex p).card := by
        rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ = 2 * ∑ k ∈ Finset.range (n + 1),
          if k * (k + 1) ≤ n then pOd (n - k * (k + 1)) else 0 := by
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ card_oddDistinct_two_mul_lt_meex n k

/-- **Theorem `\label{thm_sigma}` (equation `\label{thm_sigma2}`, product form)**:
for $\lVert q \rVert < 1$,
$\sum_{n=0}^{\infty} \sigma_{od}\mathrm{meex}(n) q^n =
2 \frac{(-q^2; q^2)_\infty}{(q; q^2)_\infty}$. -/
theorem hasSum_sigmaOdMeex {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (sigmaOdMeex n : ℂ) * q ^ n)
      (2 * (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2))) := by
  have hq2 := norm_sq_lt_one hq
  let c₀ : ℕ → ℕ → ℂ := fun _ m ↦ (pOd m : ℂ)
  let M : ℕ → ℕ := fun k ↦ k * (k + 1)
  let P : ℂ := TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
  let H : ℕ → ℂ := fun n ↦
    ((∑ k ∈ Finset.range (n + 1), if k * (k + 1) ≤ n then pOd (n - k * (k + 1)) else 0 : ℕ) : ℂ)
  have hM : ∀ k : ℕ, k ≤ M k := fun k ↦ by dsimp only [M]; nlinarith
  have hgauss : (∑' k : ℕ, q ^ (k * (k + 1))) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) := by
    have hrew : (fun k : ℕ ↦ q ^ (k * (k + 1))) = fun k : ℕ ↦ (q ^ 2) ^ (k * (k + 1) / 2) := by
      ext k; rw [← pow_mul]; congr 1
      exact (Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd).symm
    rw [hrew, gauss_triangular_identity hq2]; congr 2 <;> ring
  have hsumm : Summable fun k : ℕ ↦ q ^ M k * P :=
    ((summable_geometric_of_norm_lt_one hq).comp_injective
      (fun _ _ h ↦ by dsimp only [M] at h; nlinarith)).mul_right P
  have heqG : (∑' k : ℕ, q ^ M k * P) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
    rw [tsum_mul_right, mul_comm, hgauss]
    have hpow4 : (q ^ 2) ^ 2 = q ^ 4 := by ring
    have hsq4 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
    have hsq2 := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
    rw [hpow4] at hsq4 hsq2; dsimp only [P]; rw [hsq4, hsq2]
    field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq,
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2, qPochhammerInf_neg_ne_zero hq]
  have hinner := hasSum_tsum_shift_of_summable_bound (c₀ := c₀) (M := M) (G := fun _ ↦ P) (H := H)
    hq (fun _ ↦ Nat.cast_nonneg _) (summable_pOd_norm hq) hM
    (fun _ m ↦ show ‖c₀ 0 m‖ ≤ (pOd m : ℝ) by dsimp only [c₀]; rw [Complex.norm_natCast])
    (fun _ ↦ hasSum_pOd hq)
    (hasSum_of_eq_range_sum (c₀ := c₀) (M := M) hM fun n ↦ by
      dsimp only [H, c₀, M]; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp)
    (heqG ▸ hsumm.hasSum)
  refine (hinner.mul_left 2).congr_fun fun n ↦ ?_
  dsimp only [H]; rw [sigmaOdMeex_eq_sum]; push_cast; ring

/-- **Theorem `\label{thm_sigma}` (equation `\label{thm_sigma2}`, series form)**:
for $\lVert q \rVert < 1$,
$\sum_{n=0}^{\infty} \sigma_{od}\mathrm{meex}(n) q^n = 2 \sum_{n=0}^{\infty} p_{ed}(n) q^n$. -/
theorem hasSum_sigmaOdMeex_eq_two_mul_tsum_pEd {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (sigmaOdMeex n : ℂ) * q ^ n) (2 * ∑' n : ℕ, (pEd n : ℂ) * q ^ n) := by
  simpa only [(hasSum_pEd hq).tsum_eq] using hasSum_sigmaOdMeex hq

/-- **Theorem `\label{rem2}`**: for every $n \in \mathbb{N}$,
$\sigma_{od}\mathrm{meex}(n) = 2 p_{ed}(n)$. -/
theorem sigmaOdMeex_eq_two_mul_pEd (n : ℕ) : sigmaOdMeex n = 2 * pEd n := by
  have heq : (fun m : ℕ ↦ (sigmaOdMeex m : ℂ)) = fun m : ℕ ↦ ((2 * pEd m : ℕ) : ℂ) := by
    refine powerSeries_coeff_eq_of_hasSum_eq (r := 1) zero_lt_one fun q hq ↦ ?_
    refine ⟨2 * (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)),
      hasSum_sigmaOdMeex hq, ?_⟩
    refine ((hasSum_pEd hq).mul_left 2).congr_fun fun m ↦ ?_; push_cast; ring
  exact Nat.cast_injective (congrFun heq n)


end Papers.arxiv_2603_13915
