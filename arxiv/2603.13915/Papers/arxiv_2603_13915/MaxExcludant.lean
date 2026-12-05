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

public import Papers.arxiv_2603_13915.MaxExcludantHelpers

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Maximal Excludant Parity Generating Functions (Section 4, Theorem `\label{thm_abarod}`)

Formalizes the first half of Section 4 (`\label{sec4}`) of `arXiv:2603.13915v1`: the exact
generating functions of $\overline{a}^o_{od}(n)$ and $\overline{a}^e_{od}(n)$, the valid
Cauchy $q$-binomial transformation steps in `\eqref{eqn2}` and `\eqref{thm_abarod2}`, and
rigorous counterexamples disproving the stated closed forms in Theorem `\label{thm_abarod}`.

## Main declarations

- `hasSum_aBarOddOd`: exact generating function of $\overline{a}^o_{od}(n)$ on $\|q\| < 1$.
- `hasSum_aBarEvenOd`: exact generating function of $\overline{a}^e_{od}(n)$ on $\|q\| < 1$.
- `eqn2_cauchy_identity`: exact Cauchy $q$-binomial step in `\eqref{eqn2}`.
- `abarod2_cauchy_identity`: exact Cauchy $q$-binomial step in `\eqref{thm_abarod2}`.
- `aBarOddOd_thm_abarod1_false`: disproof of `\eqref{thm_abarod1}` (disagrees at $q^6$).
- `aBarEvenOd_thm_abarod2_false`: disproof of `\eqref{thm_abarod2}` (disagrees at $q^2$).

## Source correspondence

Corresponds to Theorem `\label{thm_abarod}` (`\eqref{thm_abarod1}`, `\eqref{thm_abarod2}`) and
Section 4 (`MexNew6.tex`, lines 349–395 and 1035–1079) of `arXiv:2603.13915v1`. All results are
proved under standard Lean axioms.
-/

public section

open Filter Finset Complex Multiset
open scoped Topology

namespace Papers.arxiv_2603_13915

/-! ### 1. Exact Generating Functions of $\overline{a}^o_{od}(n)$ and $\overline{a}^e_{od}(n)$ -/

/-- Exact generating function of $\overline{a}^o_{od}(n)$ on $\|q\| < 1$ (repaired form of
`\eqref{thm_abarod1}` in Theorem `\label{thm_abarod}`). -/
theorem hasSum_aBarOddOd {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (aBarOddOd n : ℂ) * q ^ n)
      (∑' k : ℕ, TauCeti.qPochhammer (-q) (q ^ 2) k *
        ∑' r : ℕ, q ^ ((2 * r + 1) * (2 * (k + 1) + r)) * (1 + q ^ (2 * (k + 1) + 2 * r + 1)) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k + 1 + r)) := by
  let B : ℕ → ℕ → Multiset ℕ := fun k r ↦ consecMultiset (2 * (k + 1)) (2 * r + 1)
  have hBsum : ∀ k r : ℕ, (B k r).sum = (2 * r + 1) * (2 * (k + 1) + r) := fun k r ↦ by
    have h := sum_consecMultiset (2 * (k + 1)) (2 * r + 1)
    have h2 : 2 * (2 * (k + 1)) + (2 * r + 1) - 1 = 2 * (2 * (k + 1) + r) := by omega
    rw [h2] at h
    exact Nat.eq_of_mul_eq_mul_left two_pos (by
      change 2 * (consecMultiset _ _).sum = _; rw [h]; ring)
  let Oset : ℕ → ℕ → Finset ℕ := fun k r ↦ insert (k + r + 1) (Finset.range k)
  let Eset : ℕ → ℕ → Finset ℕ := fun k r ↦ Finset.range (k + 1 + r)
  let P : ℕ × ℕ → ∀ n : ℕ, n.Partition → Prop := fun kr _ p ↦
    p ∈ oddDistinct _ ∧ p.parts ≠ 0 ∧ maxEx p = 2 * kr.1 + 1 ∧
      (largestPart p = 2 * (kr.1 + 1) + 2 * kr.2 ∨
       largestPart p = 2 * (kr.1 + 1) + 2 * kr.2 + 1)
  let c : ℕ × ℕ → ℕ → ℕ := fun kr n ↦ (Finset.univ.filter (P kr n)).card
  let F : ℕ × ℕ → ℂ := fun kr ↦
    TauCeti.qPochhammer (-q) (q ^ 2) kr.1 *
      (q ^ ((2 * kr.2 + 1) * (2 * (kr.1 + 1) + kr.2)) *
        (1 + q ^ (2 * (kr.1 + 1) + 2 * kr.2 + 1)) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (kr.1 + 1 + kr.2))
  have hpiece_card : ∀ k r n : ℕ,
      c (k, r) n =
        if (B k r).sum ≤ n then
          (oddEvenFilter (fun j ↦ decide (j ∈ Oset k r))
            (fun j ↦ decide (j ∈ Eset k r)) (n - (B k r).sum)).card
        else 0 := fun k r n ↦ by
    change (Finset.univ.filter (P (k, r) n)).card = _
    refine card_filter_sub_multiset (B k r) (fun j ↦ decide (j ∈ Oset k r))
      (fun j ↦ decide (j ∈ Eset k r)) (P (k, r) n)
      (fun x hx ↦ by have := mem_consecMultiset.mp hx; omega) ?_ ?_ ?_
    · intro p hp
      rw [Multiset.le_iff_count]
      intro x; rw [count_consecMultiset]
      split_ifs with hx
      · have hmax := (maxEx_eq_iff hp.2.1).mp hp.2.2.1
        have hmem : x ∈ p.parts := by
          rcases lt_or_eq_of_le (show x ≤ largestPart p by have := hp.2.2.2; omega) with hlt | heq
          · exact hmax.2.2 x (by omega) hlt
          · exact heq ▸ largestPart_mem hp.2.1
        exact Multiset.count_pos.mpr hmem
      · exact Nat.zero_le _
    · intro p hp
      have hmax := (maxEx_eq_iff hp.2.1).mp hp.2.2.1
      rw [mem_oddEvenFilter]
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hj_orig := Multiset.mem_of_le (Multiset.sub_le_self _ _) hj
        have hc1 := (mem_oddDistinct.mp hp.1) _ hj_orig ⟨j, rfl⟩
        refine ⟨?_, by rw [Multiset.count_sub]; omega⟩
        have hnotB : 2 * j + 1 ∉ B k r := fun hB ↦ by
          have hBc : (B k r).count (2 * j + 1) = 1 := by
            rw [count_consecMultiset,
              ite_eq_left_iff.mpr fun hc ↦ (hc (mem_consecMultiset.mp hB)).elim]
          have hpos := Multiset.count_pos.mpr hj
          rw [Multiset.count_sub, hBc] at hpos; omega
        have hlt_lp := le_largestPart hj_orig
        have hne_max : 2 * j + 1 ≠ 2 * k + 1 := fun heq ↦ hmax.2.1 (heq ▸ hj_orig)
        have hnot_rng := mt mem_consecMultiset.mpr hnotB
        simp only [decide_eq_true_eq, Oset, Finset.mem_insert, Finset.mem_range]
        have := hp.2.2.2; omega
      · have hj_orig := Multiset.mem_of_le (Multiset.sub_le_self _ _) hj
        have hlt_lp := le_largestPart hj_orig
        simp only [decide_eq_true_eq, Eset, Finset.mem_range]
        have := hp.2.2.2; omega
    · intro hle p' hp'
      rw [mem_oddEvenFilter] at hp'
      let p : n.Partition :=
        { parts := p'.parts + B k r
          parts_pos := fun hx ↦ by
            rcases Multiset.mem_add.mp hx with h1 | h2
            · exact p'.parts_pos h1
            · have := mem_consecMultiset.mp h2; omega
          parts_sum := by rw [Multiset.sum_add, p'.parts_sum]; omega }
      have hp_ne : p.parts ≠ 0 := fun h0 ↦ by
        have : 2 * (k + 1) ∈ p.parts :=
          Multiset.mem_add.mpr (Or.inr (mem_consecMultiset.mpr ⟨le_refl _, by omega⟩))
        simp [h0] at this
      have hodd_dist : p ∈ oddDistinct n := by
        rw [mem_oddDistinct]
        intro i _ ⟨j, hj⟩; subst hj
        rw [show p.parts = p'.parts + B k r from rfl, Multiset.count_add, count_consecMultiset]
        split_ifs with hB
        · have hnot : 2 * j + 1 ∉ p'.parts := fun hmem ↦ by
            have hO := (hp'.1 j hmem).1
            simp only [decide_eq_true_eq, Oset, Finset.mem_insert, Finset.mem_range] at hO; omega
          rw [Multiset.count_eq_zero_of_notMem hnot]
        · by_cases hmem : 2 * j + 1 ∈ p'.parts
          · have := (hp'.1 j hmem).2; omega
          · rw [Multiset.count_eq_zero_of_notMem hmem]; omega
      have hnot_max : 2 * k + 1 ∉ p.parts := fun hmem ↦ by
        rcases Multiset.mem_add.mp hmem with h1 | h2
        · have hO := (hp'.1 k h1).1
          simp only [decide_eq_true_eq, Oset, Finset.mem_insert, Finset.mem_range] at hO; omega
        · have := mem_consecMultiset.mp h2; omega
      have hlp_ge : 2 * (k + 1) + 2 * r ≤ largestPart p :=
        le_largestPart (Multiset.mem_add.mpr (Or.inr (mem_consecMultiset.mpr (by omega))))
      have hlp_le : largestPart p ≤ 2 * (k + 1) + 2 * r + 1 := by
        rw [largestPart_le_iff]
        intro x hx
        rcases Multiset.mem_add.mp hx with h1 | h2
        · have hxpos := p'.parts_pos h1
          rcases Nat.even_or_odd x with ⟨j, hj⟩ | ⟨j, hj⟩
          · have hE := hp'.2 (j - 1) (by convert h1 using 1; omega)
            simp only [decide_eq_true_eq, Eset, Finset.mem_range] at hE; omega
          · have hO := (hp'.1 j (hj ▸ h1)).1
            simp only [decide_eq_true_eq, Oset, Finset.mem_insert, Finset.mem_range] at hO; omega
        · have := mem_consecMultiset.mp h2; omega
      have hmax_eq : maxEx p = 2 * k + 1 := by
        rw [maxEx_eq_iff hp_ne]
        exact ⟨by omega, hnot_max, fun t hgt hlt ↦
          Multiset.mem_add.mpr (Or.inr (mem_consecMultiset.mpr ⟨by omega, by omega⟩))⟩
      change P (k, r) n p
      exact ⟨hodd_dist, hp_ne, hmax_eq, by omega⟩
  have hF_piece : ∀ kr : ℕ × ℕ, HasSum (fun n : ℕ ↦ (c kr n : ℂ) * q ^ n) (F kr) := by
    rintro ⟨k, r⟩
    have hshift := hasSum_shift_pow (B k r).sum
      (hasSum_oddEvenFilter (fun j ↦ decide (j ∈ Oset k r))
        (fun j ↦ decide (j ∈ Eset k r)) hq)
    have hprod_eq :
        q ^ (B k r).sum *
          ((∏' j : ℕ, if decide (j ∈ Oset k r) then 1 + q ^ (2 * j + 1) else 1) *
           (∏' j : ℕ, if decide (j ∈ Eset k r) then (1 - q ^ (2 * j + 2))⁻¹ else 1)) =
        F (k, r) := by
      rw [tprod_ite_mem_finset (Oset k r), tprod_ite_mem_finset (Eset k r)]
      have hnot : k + r + 1 ∉ Finset.range k := by simp; omega
      simp only [Oset, Eset, Finset.prod_insert hnot]
      rw [← qPochhammer_neg_odd, ← inv_qPochhammer_even, hBsum]
      simp only [F, show 2 * (k + r + 1) + 1 = 2 * (k + 1) + 2 * r + 1 by ring, div_eq_mul_inv]
      ring
    have hshift' : HasSum (fun n : ℕ ↦
        (if (B k r).sum ≤ n then
          ((oddEvenFilter (fun j ↦ decide (j ∈ Oset k r))
            (fun j ↦ decide (j ∈ Eset k r)) (n - (B k r).sum)).card : ℂ) else 0) * q ^ n)
        (F (k, r)) := by
      simpa only [hprod_eq] using hshift
    exact hshift'.congr_fun fun n ↦ by rw [hpiece_card k r n]; split_ifs <;> simp
  have hdecomp : ∀ n : ℕ, HasSum (fun kr : ℕ × ℕ ↦ (c kr n : ℝ)) (aBarOddOd n : ℝ) := by
    intro n
    let S : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
    have hsum_eq : (∑ kr ∈ S, (c kr n : ℝ)) = (aBarOddOd n : ℝ) := by
      norm_cast
      rw [aBarOddOd_def]
      have hdisj : (S : Set (ℕ × ℕ)).PairwiseDisjoint fun kr ↦ Finset.univ.filter (P kr n) := by
        intro ⟨k1, r1⟩ _ ⟨k2, r2⟩ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [P, Finset.mem_filter] at hp1 hp2
        have hk : k1 = k2 := by omega
        subst hk; exact hne (Prod.ext rfl (by omega))
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, P, S,
        Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨⟨k, r⟩, _, hp, hne, hmax, _⟩; exact ⟨hp, hne, ⟨k, hmax⟩⟩
      · rintro ⟨hp, hne, ⟨k, hmax⟩⟩
        have hmax_iff := (maxEx_eq_iff hne).mp hmax
        have hlp_le : largestPart p ≤ n :=
          largestPart_le_iff.mpr fun _ hx ↦ Nat.Partition.le_of_mem_parts hx
        exact ⟨(k, (largestPart p - 2 * (k + 1)) / 2), ⟨by omega, by omega⟩, hp, hne, hmax,
          by omega⟩
    rw [← hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun ⟨k, r⟩ hkr ↦ ?_
    have hgt : n < (B k r).sum := by
      rw [hBsum]
      simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hkr
      rcases hkr with hk | hr <;> nlinarith
    rw [hpiece_card k r n, ite_eq_right_iff.mpr fun h ↦ by omega, Nat.cast_zero]
  have hsum_a : Summable fun n : ℕ ↦ (aBarOddOd n : ℝ) * ‖q‖ ^ n :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      gcongr; rw [aBarOddOd_def, pOd_def]; exact Finset.card_filter_le _ _)
      (maxEx_summable_pOd_norm hq)
  obtain ⟨hmain, hF_sum⟩ := hasSum_of_partition_decomp hsum_a hdecomp hF_piece
  have htsum_eq : (∑' kr : ℕ × ℕ, F kr) =
      ∑' k : ℕ, TauCeti.qPochhammer (-q) (q ^ 2) k *
        ∑' r : ℕ, q ^ ((2 * r + 1) * (2 * (k + 1) + r)) * (1 + q ^ (2 * (k + 1) + 2 * r + 1)) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k + 1 + r) := by
    rw [hF_sum.tsum_prod]
    exact tsum_congr fun k ↦ by simp only [F, tsum_mul_left]
  rwa [htsum_eq] at hmain

/-- Exact generating function of $\overline{a}^e_{od}(n)$ on $\|q\| < 1$ (repaired form of
`\eqref{thm_abarod2}` in Theorem `\label{thm_abarod}`). -/
theorem hasSum_aBarEvenOd {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (aBarEvenOd n : ℂ) * q ^ n)
      ((∑' r : ℕ,
          (q ^ ((2 * r + 1) * (r + 1)) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) r +
           q ^ ((r + 1) * (2 * r + 3)) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) (r + 1))) +
       ∑' k : ℕ,
         TauCeti.qPochhammer (-q) (q ^ 2) (k + 1) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
           ∑' r : ℕ,
             (q ^ ((2 * r + 1) * (2 * (k + 1) + r + 1)) /
                 TauCeti.qPochhammer (q ^ (2 * (k + 1) + 2)) (q ^ 2) r +
              q ^ ((r + 1) * (4 * (k + 1) + 2 * r + 3)) /
                TauCeti.qPochhammer (q ^ (2 * (k + 1) + 2)) (q ^ 2) (r + 1))) := by
  let B : ℕ → ℕ → Bool → Multiset ℕ := fun k r b ↦
    consecMultiset (2 * k + 1) (2 * r + if b then 2 else 1)
  have hBsum : ∀ k r : ℕ, ∀ b : Bool,
      (B k r b).sum =
        if b then (r + 1) * (4 * k + 2 * r + 3) else (2 * r + 1) * (2 * k + r + 1) := fun k r b ↦ by
    cases b
    · simp only [B, Bool.false_eq_true, ↓reduceIte]
      have h := sum_consecMultiset (2 * k + 1) (2 * r + 1)
      have h2 : 2 * (2 * k + 1) + (2 * r + 1) - 1 = 2 * (2 * k + r + 1) := by omega
      rw [h2] at h
      exact Nat.eq_of_mul_eq_mul_left two_pos (by rw [h]; ring)
    · simp only [B, ↓reduceIte]
      have h := sum_consecMultiset (2 * k + 1) (2 * r + 2)
      have h2 : 2 * (2 * k + 1) + (2 * r + 2) - 1 = 4 * k + 2 * r + 3 := by omega
      rw [h2] at h
      exact Nat.eq_of_mul_eq_mul_left two_pos (by rw [h]; ring)
  let Oset : ℕ → Finset ℕ := fun k ↦ Finset.range k
  let Eset : ℕ → ℕ → Bool → Finset ℕ := fun k r b ↦
    Finset.range (k - 1) ∪ Finset.Ico k (k + if b then r + 1 else r)
  let P : (ℕ × ℕ) × Bool → ∀ n : ℕ, n.Partition → Prop := fun krb _ p ↦
    p ∈ oddDistinct _ ∧ p.parts ≠ 0 ∧ maxEx p = 2 * krb.1.1 ∧
      largestPart p = 2 * krb.1.1 + 2 * krb.1.2 + if krb.2 then 2 else 1
  let c : (ℕ × ℕ) × Bool → ℕ → ℕ := fun krb n ↦ (Finset.univ.filter (P krb n)).card
  let F : (ℕ × ℕ) × Bool → ℂ := fun krb ↦
    TauCeti.qPochhammer (-q) (q ^ 2) krb.1.1 /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (krb.1.1 - 1) *
      if krb.2 then
        q ^ ((krb.1.2 + 1) * (4 * krb.1.1 + 2 * krb.1.2 + 3)) /
          TauCeti.qPochhammer (q ^ (2 * krb.1.1 + 2)) (q ^ 2) (krb.1.2 + 1)
      else
        q ^ ((2 * krb.1.2 + 1) * (2 * krb.1.1 + krb.1.2 + 1)) /
          TauCeti.qPochhammer (q ^ (2 * krb.1.1 + 2)) (q ^ 2) krb.1.2
  have hpiece_card : ∀ k r : ℕ, ∀ b : Bool, ∀ n : ℕ,
      c ((k, r), b) n =
        if (B k r b).sum ≤ n then
          (oddEvenFilter (fun j ↦ decide (j ∈ Oset k))
            (fun j ↦ decide (j ∈ Eset k r b)) (n - (B k r b).sum)).card
        else 0 := fun k r b n ↦ by
    let L : ℕ := 2 * k + 2 * r + if b then 2 else 1
    have hB_mem : ∀ x, x ∈ B k r b ↔ 2 * k + 1 ≤ x ∧ x ≤ L := fun x ↦ by
      cases b <;> simp only [B, L, Bool.false_eq_true, ↓reduceIte, mem_consecMultiset] <;> omega
    have hB_count : ∀ x, (B k r b).count x =
        if 2 * k + 1 ≤ x ∧ x ≤ L then 1 else 0 := fun x ↦ by
      cases b <;> simp only [B, L, Bool.false_eq_true, ↓reduceIte, count_consecMultiset] <;>
        congr 1 <;> apply propext <;> omega
    change (Finset.univ.filter (P ((k, r), b) n)).card = _
    refine card_filter_sub_multiset (B k r b) (fun j ↦ decide (j ∈ Oset k))
      (fun j ↦ decide (j ∈ Eset k r b)) (P ((k, r), b) n)
      (fun x hx ↦ by have := (hB_mem x).mp hx; omega) ?_ ?_ ?_
    · intro p hp
      dsimp only [P] at hp
      rw [Multiset.le_iff_count]
      intro x; rw [hB_count]
      split_ifs with hx
      · have hmax := (maxEx_eq_iff hp.2.1).mp hp.2.2.1
        have hlp : largestPart p = L := hp.2.2.2
        have hmem : x ∈ p.parts := by
          rcases lt_or_eq_of_le (show x ≤ largestPart p by omega) with hlt | heq
          · exact hmax.2.2 x (by omega) hlt
          · exact heq ▸ largestPart_mem hp.2.1
        exact Multiset.count_pos.mpr hmem
      · exact Nat.zero_le _
    · intro p hp
      dsimp only [P] at hp
      have hmax := (maxEx_eq_iff hp.2.1).mp hp.2.2.1
      have hlp : largestPart p = L := hp.2.2.2
      rw [mem_oddEvenFilter]
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hj_orig := Multiset.mem_of_le (Multiset.sub_le_self _ _) hj
        have hc1 := (mem_oddDistinct.mp hp.1) _ hj_orig ⟨j, rfl⟩
        refine ⟨?_, by rw [Multiset.count_sub]; omega⟩
        have hnotB : 2 * j + 1 ∉ B k r b := fun hB ↦ by
          have hBc : (B k r b).count (2 * j + 1) = 1 := by
            rw [hB_count, ite_eq_left_iff.mpr fun hc ↦ (hc ((hB_mem _).mp hB)).elim]
          have hpos := Multiset.count_pos.mpr hj
          rw [Multiset.count_sub, hBc] at hpos; omega
        have hlt_lp := le_largestPart hj_orig
        have hnot_rng := mt (hB_mem (2 * j + 1)).mpr hnotB
        simp only [decide_eq_true_eq, Oset, Finset.mem_range]; omega
      · have hj_orig := Multiset.mem_of_le (Multiset.sub_le_self _ _) hj
        have hlt_lp := le_largestPart hj_orig
        have hne_max : 2 * (j + 1) ≠ 2 * k := fun heq ↦ hmax.2.1 (heq ▸ hj_orig)
        simp only [decide_eq_true_eq, Eset, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] at hlp ⊢ <;> omega
    · intro hle p' hp'
      rw [mem_oddEvenFilter] at hp'
      let p : n.Partition :=
        { parts := p'.parts + B k r b
          parts_pos := fun hx ↦ by
            rcases Multiset.mem_add.mp hx with h1 | h2
            · exact p'.parts_pos h1
            · have := (hB_mem _).mp h2; omega
          parts_sum := by rw [Multiset.sum_add, p'.parts_sum]; omega }
      have hp_ne : p.parts ≠ 0 := fun h0 ↦ by
        have : 2 * k + 1 ∈ p.parts :=
          Multiset.mem_add.mpr (Or.inr ((hB_mem _).mpr ⟨le_refl _, by
            cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega⟩))
        simp [h0] at this
      have hodd_dist : p ∈ oddDistinct n := by
        rw [mem_oddDistinct]
        intro i _ ⟨j, hj⟩; subst hj
        rw [show p.parts = p'.parts + B k r b from rfl, Multiset.count_add, hB_count]
        split_ifs with hB
        · have hnot : 2 * j + 1 ∉ p'.parts := fun hmem ↦ by
            have hO := (hp'.1 j hmem).1
            simp only [decide_eq_true_eq, Oset, Finset.mem_range] at hO; omega
          rw [Multiset.count_eq_zero_of_notMem hnot]
        · by_cases hmem : 2 * j + 1 ∈ p'.parts
          · have := (hp'.1 j hmem).2; omega
          · rw [Multiset.count_eq_zero_of_notMem hmem]; omega
      have hnot_max : 2 * k ∉ p.parts := fun hmem ↦ by
        rcases Multiset.mem_add.mp hmem with h1 | h2
        · cases k with
          | zero => have := p'.parts_pos h1; omega
          | succ k' =>
            have hE := hp'.2 k' (by convert h1 using 1)
            simp only [decide_eq_true_eq, Eset, Finset.mem_union, Finset.mem_range,
              Finset.mem_Ico] at hE; omega
        · have := (hB_mem _).mp h2; omega
      have hlp_eq : largestPart p = L := by
        apply le_antisymm
        · rw [largestPart_le_iff]
          intro x hx
          rcases Multiset.mem_add.mp hx with h1 | h2
          · have hxpos := p'.parts_pos h1
            rcases Nat.even_or_odd x with ⟨j, hj⟩ | ⟨j, hj⟩
            · have hE := hp'.2 (j - 1) (by convert h1 using 1; omega)
              simp only [decide_eq_true_eq, Eset, Finset.mem_union, Finset.mem_range,
                Finset.mem_Ico] at hE
              cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] at hE ⊢ <;> omega
            · have hO := (hp'.1 j (hj ▸ h1)).1
              simp only [decide_eq_true_eq, Oset, Finset.mem_range] at hO
              cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega
          · exact ((hB_mem x).mp h2).2
        · refine le_largestPart (Multiset.mem_add.mpr (Or.inr ((hB_mem _).mpr ?_)))
          cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega
      have hmax_eq : maxEx p = 2 * k := by
        rw [maxEx_eq_iff hp_ne, hlp_eq]
        exact ⟨by cases b <;> simp only [L, Bool.false_eq_true, ↓reduceIte] <;> omega, hnot_max,
          fun t hgt hlt ↦ Multiset.mem_add.mpr (Or.inr ((hB_mem t).mpr ⟨by omega, by omega⟩))⟩
      change P ((k, r), b) n p
      exact ⟨hodd_dist, hp_ne, hmax_eq, hlp_eq⟩
  have hF_piece : ∀ krb : (ℕ × ℕ) × Bool, HasSum (fun n : ℕ ↦ (c krb n : ℂ) * q ^ n) (F krb) := by
    rintro ⟨⟨k, r⟩, b⟩
    have hshift := hasSum_shift_pow (B k r b).sum
      (hasSum_oddEvenFilter (fun j ↦ decide (j ∈ Oset k))
        (fun j ↦ decide (j ∈ Eset k r b)) hq)
    have hdisj : Disjoint (Finset.range (k - 1)) (Finset.Ico k (k + if b then r + 1 else r)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    have hprod_eq :
        q ^ (B k r b).sum *
          ((∏' j : ℕ, if decide (j ∈ Oset k) then 1 + q ^ (2 * j + 1) else 1) *
           (∏' j : ℕ, if decide (j ∈ Eset k r b) then (1 - q ^ (2 * j + 2))⁻¹ else 1)) =
        F ((k, r), b) := by
      rw [tprod_ite_mem_finset (Oset k), tprod_ite_mem_finset (Eset k r b)]
      simp only [Oset, Eset, Finset.prod_union hdisj, hBsum]
      rw [← qPochhammer_neg_odd, ← inv_qPochhammer_even, ← inv_qPochhammer_even_shift]
      cases b <;> simp only [F, Bool.false_eq_true, ↓reduceIte, div_eq_mul_inv] <;> ring
    have hshift' : HasSum (fun n : ℕ ↦
        (if (B k r b).sum ≤ n then
          ((oddEvenFilter (fun j ↦ decide (j ∈ Oset k))
            (fun j ↦ decide (j ∈ Eset k r b)) (n - (B k r b).sum)).card : ℂ) else 0) * q ^ n)
        (F ((k, r), b)) := by
      simpa only [hprod_eq] using hshift
    exact hshift'.congr_fun fun n ↦ by rw [hpiece_card k r b n]; split_ifs <;> simp
  have hdecomp : ∀ n : ℕ, HasSum (fun krb : (ℕ × ℕ) × Bool ↦ (c krb n : ℝ)) (aBarEvenOd n : ℝ) := by
    intro n
    let S : Finset ((ℕ × ℕ) × Bool) :=
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.univ
    have hsum_eq : (∑ krb ∈ S, (c krb n : ℝ)) = (aBarEvenOd n : ℝ) := by
      norm_cast
      rw [aBarEvenOd_def]
      have hdisj : (S : Set ((ℕ × ℕ) × Bool)).PairwiseDisjoint
          fun krb ↦ Finset.univ.filter (P krb n) := by
        intro ⟨⟨k1, r1⟩, b1⟩ _ ⟨⟨k2, r2⟩, b2⟩ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [P, Finset.mem_filter] at hp1 hp2
        have hk : k1 = k2 := by omega
        subst hk
        cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp1 hp2
        · exact hne (by simp [show r1 = r2 by omega])
        · omega
        · omega
        · exact hne (by simp [show r1 = r2 by omega])
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, P, S,
        Finset.mem_product, Finset.mem_range, and_true]
      constructor
      · rintro ⟨⟨⟨k, r⟩, b⟩, _, hp, hne, hmax, _⟩
        dsimp only at hmax
        exact ⟨hp, hne, ⟨k, by omega⟩⟩
      · rintro ⟨hp, hne, ⟨k, hmax⟩⟩
        have hmax_eq : maxEx p = 2 * k := by omega
        have hmax_iff := (maxEx_eq_iff hne).mp hmax_eq
        have hlp_le : largestPart p ≤ n :=
          largestPart_le_iff.mpr fun _ hx ↦ Nat.Partition.le_of_mem_parts hx
        let d : ℕ := largestPart p - (2 * k + 1)
        let b : Bool := decide (d % 2 = 1)
        refine ⟨((k, d / 2), b), ⟨by dsimp only; omega, by dsimp only; omega⟩,
          hp, hne, hmax_eq, ?_⟩
        dsimp only
        cases hb : b <;> simp only [b, decide_eq_true_eq, decide_eq_false_iff_not] at hb <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [← hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun ⟨⟨k, r⟩, b⟩ hkrb ↦ ?_
    have hgt : n < (B k r b).sum := by
      rw [hBsum]
      simp only [S, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true,
        not_and_or, not_lt] at hkrb
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (rcases hkrb with hk | hr <;> nlinarith)
    rw [hpiece_card k r b n, ite_eq_right_iff.mpr fun h ↦ by omega, Nat.cast_zero]
  have hsum_a : Summable fun n : ℕ ↦ (aBarEvenOd n : ℝ) * ‖q‖ ^ n :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      gcongr; rw [aBarEvenOd_def, pOd_def]; exact Finset.card_filter_le _ _)
      (maxEx_summable_pOd_norm hq)
  obtain ⟨hmain, hF_sum⟩ := hasSum_of_partition_decomp hsum_a hdecomp hF_piece
  have hF_true : Summable fun kr : ℕ × ℕ ↦ F (kr, true) :=
    hF_sum.comp_injective fun a b h ↦ by cases h; rfl
  have hF_false : Summable fun kr : ℕ × ℕ ↦ F (kr, false) :=
    hF_sum.comp_injective fun a b h ↦ by cases h; rfl
  have hF_pair : Summable fun kr : ℕ × ℕ ↦ ∑' b : Bool, F (kr, b) :=
    (hF_true.add hF_false).congr fun kr ↦ by rw [tsum_fintype, Fintype.sum_bool]
  have htsum_eq : (∑' krb : (ℕ × ℕ) × Bool, F krb) =
      (∑' r : ℕ,
          (q ^ ((2 * r + 1) * (r + 1)) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) r +
           q ^ ((r + 1) * (2 * r + 3)) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) (r + 1))) +
       ∑' k : ℕ,
         TauCeti.qPochhammer (-q) (q ^ 2) (k + 1) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
           ∑' r : ℕ,
             (q ^ ((2 * r + 1) * (2 * (k + 1) + r + 1)) /
                 TauCeti.qPochhammer (q ^ (2 * (k + 1) + 2)) (q ^ 2) r +
              q ^ ((r + 1) * (4 * (k + 1) + 2 * r + 3)) /
                TauCeti.qPochhammer (q ^ (2 * (k + 1) + 2)) (q ^ 2) (r + 1)) := by
    have houter : Summable fun k : ℕ ↦ ∑' r : ℕ, ∑' b : Bool, F ((k, r), b) :=
      (hF_pair.hasSum.prod_fiberwise fun k ↦ (hF_pair.prod_factor k).hasSum).summable
    have hstep : ∀ k : ℕ, (∑' r : ℕ, ∑' b : Bool, F ((k, r), b)) =
        TauCeti.qPochhammer (-q) (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) *
          ∑' r : ℕ,
            (q ^ ((2 * r + 1) * (2 * k + r + 1)) /
                TauCeti.qPochhammer (q ^ (2 * k + 2)) (q ^ 2) r +
             q ^ ((r + 1) * (4 * k + 2 * r + 3)) /
               TauCeti.qPochhammer (q ^ (2 * k + 2)) (q ^ 2) (r + 1)) := fun k ↦ by
      rw [← tsum_mul_left]
      refine tsum_congr fun r ↦ ?_
      rw [tsum_fintype, Fintype.sum_bool]
      simp only [F, ↓reduceIte, Bool.false_eq_true]; ring
    rw [hF_sum.tsum_prod, hF_pair.tsum_prod, houter.tsum_eq_zero_add]
    simp_rw [hstep]
    simp only [Nat.zero_sub, Nat.add_sub_cancel, TauCeti.qPochhammer_zero, div_one, one_mul,
      mul_zero, zero_add]
  rwa [htsum_eq] at hmain

/-! ### 2. Cauchy $q$-Binomial Transformation Steps of Section 4 -/

private lemma qPochhammerInf_shift_ratio {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ) :
    TauCeti.qPochhammerInf (-q * q ^ (2 * (j + 1))) (q ^ 2) /
      TauCeti.qPochhammerInf (q ^ (2 * (j + 1))) (q ^ 2) =
    TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j / TauCeti.qPochhammer (-q) (q ^ 2) (j + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hqj : ‖q ^ (2 * (j + 1))‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hfac1 : TauCeti.qPochhammerInf (-q) (q ^ 2) =
      TauCeti.qPochhammer (-q) (q ^ 2) (j + 1) *
        TauCeti.qPochhammerInf (-q * q ^ (2 * (j + 1))) (q ^ 2) := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-q) (j + 1)
    rwa [← pow_mul] at h
  have hfac2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
        TauCeti.qPochhammerInf (q ^ (2 * (j + 1))) (q ^ 2) := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) j
    rwa [show q ^ 2 * (q ^ 2) ^ j = q ^ (2 * (j + 1)) by
      rw [← pow_mul, ← pow_add]; congr 1; ring] at h
  have hne1 :=
    maxEx_qPochhammer_ne_zero (by rw [norm_neg]; exact hq : ‖-q‖ < 1) hq2 (j + 1)
  have hne2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hqj
  have hne3 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hne4 := maxEx_qPochhammer_ne_zero hq2 hq2 j
  rw [hfac1, hfac2]; field_simp [hne1, hne2, hne3, hne4]

/-- Exact Cauchy $q$-binomial identity in `\eqref{eqn2}` (`MexNew6.tex`, lines 1041–1042). -/
theorem eqn2_cauchy_identity {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, TauCeti.qPochhammer (-q) (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
      ∑' m : ℕ, TauCeti.qPochhammer (-q) q m * q ^ (2 * (k + 1) * (m + 1))) =
    TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      ∑' m : ℕ, q ^ (2 * (m + 1)) * TauCeti.qPochhammer (-q) q m *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) m / TauCeti.qPochhammer (-q) (q ^ 2) (m + 1) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  obtain ⟨C1, hC1, hbd1⟩ := exists_norm_qPochhammer_le (-q) hq2
  obtain ⟨c2, hc2, hbd2⟩ := exists_norm_qPochhammer_ge hq2 hq2
  obtain ⟨C3, hC3, hbd3⟩ := exists_norm_qPochhammer_le (-q) hq
  let term : ℕ → ℕ → ℂ := fun k m ↦
    TauCeti.qPochhammer (-q) (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
      (TauCeti.qPochhammer (-q) q m * q ^ (2 * (k + 1) * (m + 1)))
  have hterm_sum : Summable (Function.uncurry term) := by
    refine Summable.of_norm ?_
    have hg := summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨k, m⟩ ↦ ?_)
      ((hg.mul_of_nonneg hg (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
        (C1 / c2 * C3 * ‖q ^ 2‖))
    simp only [Function.uncurry, term, norm_mul, norm_div, norm_pow]
    have hpow_le : ‖q‖ ^ (2 * (k + 1) * (m + 1)) ≤ ‖q ^ 2‖ * (‖q ^ 2‖ ^ k * ‖q ^ 2‖ ^ m) := by
      rw [norm_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    calc ‖TauCeti.qPochhammer (-q) (q ^ 2) k‖ / ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) k‖ *
          (‖TauCeti.qPochhammer (-q) q m‖ * ‖q‖ ^ (2 * (k + 1) * (m + 1)))
        ≤ (C1 / c2) * (C3 * (‖q ^ 2‖ * (‖q ^ 2‖ ^ k * ‖q ^ 2‖ ^ m))) := by
          gcongr
          · exact hbd1 k
          · exact hbd2 k
          · exact hbd3 m
      _ = C1 / c2 * C3 * ‖q ^ 2‖ * (‖q ^ 2‖ ^ k * ‖q ^ 2‖ ^ m) := by ring
      _ = C1 / c2 * C3 * ‖q‖ ^ 2 * ((‖q‖ ^ 2) ^ k * (‖q‖ ^ 2) ^ m) := by rw [norm_pow]
  have hLHS : (∑' k : ℕ, TauCeti.qPochhammer (-q) (q ^ 2) k /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
        ∑' m : ℕ, TauCeti.qPochhammer (-q) q m * q ^ (2 * (k + 1) * (m + 1))) =
      ∑' k : ℕ, ∑' m : ℕ, term k m :=
    tsum_congr fun k ↦ by simp only [term, tsum_mul_left]
  rw [hLHS, ← hterm_sum.tsum_comm, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hqm : ‖q ^ (2 * (m + 1))‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hinner : (∑' k : ℕ, term k m) =
      q ^ (2 * (m + 1)) * TauCeti.qPochhammer (-q) q m *
        (TauCeti.qPochhammerInf (-q * q ^ (2 * (m + 1))) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * (m + 1))) (q ^ 2)) := by
    rw [← cauchy_qBinomial (-q) hq2 hqm, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [term]
    rw [show q ^ (2 * (k + 1) * (m + 1)) = q ^ (2 * (m + 1)) * (q ^ (2 * (m + 1))) ^ k by
      rw [← pow_mul, ← pow_add]; congr 1; ring]
    ring
  rw [hinner, qPochhammerInf_shift_ratio hq m]; ring

/-- Exact Cauchy $q$-binomial identity in `\eqref{thm_abarod2}` (`MexNew6.tex`, lines 1072–1076). -/
theorem abarod2_cauchy_identity {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, TauCeti.qPochhammer (-q) (q ^ 2) (k + 1) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
      ∑' m : ℕ, TauCeti.qPochhammer (-q) q m * q ^ ((2 * (k + 1) + 1) * (m + 1))) =
    TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      ∑' m : ℕ, TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammer (q ^ 2) (q ^ 2) m /
        TauCeti.qPochhammer (-q) (q ^ 2) (m + 1) * q ^ (3 * (m + 1)) +
    TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      ∑' m : ℕ, TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) /
        TauCeti.qPochhammer (-q) (q ^ 2) (m + 2) * q ^ (3 * (m + 1) + 1) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  obtain ⟨C1, hC1, hbd1⟩ := exists_norm_qPochhammer_le (-q) hq2
  obtain ⟨c2, hc2, hbd2⟩ := exists_norm_qPochhammer_ge hq2 hq2
  obtain ⟨C3, hC3, hbd3⟩ := exists_norm_qPochhammer_le (-q) hq
  let term : ℕ → ℕ → ℂ := fun k m ↦
    TauCeti.qPochhammer (-q) (q ^ 2) (k + 1) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
      (TauCeti.qPochhammer (-q) q m * q ^ ((2 * (k + 1) + 1) * (m + 1)))
  have hterm_sum : Summable (Function.uncurry term) := by
    refine Summable.of_norm ?_
    have hg := summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨k, m⟩ ↦ ?_)
      ((hg.mul_of_nonneg hg (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
        (C1 / c2 * C3 * ‖q ^ 2‖))
    simp only [Function.uncurry, term, norm_mul, norm_div, norm_pow]
    have hpow_le : ‖q‖ ^ ((2 * (k + 1) + 1) * (m + 1)) ≤ ‖q ^ 2‖ * (‖q ^ 2‖ ^ k * ‖q ^ 2‖ ^ m) := by
      rw [norm_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    calc ‖TauCeti.qPochhammer (-q) (q ^ 2) (k + 1)‖ / ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) k‖ *
          (‖TauCeti.qPochhammer (-q) q m‖ * ‖q‖ ^ ((2 * (k + 1) + 1) * (m + 1)))
        ≤ (C1 / c2) * (C3 * (‖q ^ 2‖ * (‖q ^ 2‖ ^ k * ‖q ^ 2‖ ^ m))) := by
          gcongr
          · exact hbd1 (k + 1)
          · exact hbd2 k
          · exact hbd3 m
      _ = C1 / c2 * C3 * ‖q ^ 2‖ * (‖q ^ 2‖ ^ k * ‖q ^ 2‖ ^ m) := by ring
      _ = C1 / c2 * C3 * ‖q‖ ^ 2 * ((‖q‖ ^ 2) ^ k * (‖q‖ ^ 2) ^ m) := by rw [norm_pow]
  have hLHS : (∑' k : ℕ, TauCeti.qPochhammer (-q) (q ^ 2) (k + 1) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
        ∑' m : ℕ, TauCeti.qPochhammer (-q) q m * q ^ ((2 * (k + 1) + 1) * (m + 1))) =
      ∑' k : ℕ, ∑' m : ℕ, term k m :=
    tsum_congr fun k ↦ by simp only [term, tsum_mul_left]
  rw [hLHS, ← hterm_sum.tsum_comm]
  let A : ℕ → ℂ := fun m ↦
    TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammer (q ^ 2) (q ^ 2) m /
      TauCeti.qPochhammer (-q) (q ^ 2) (m + 1) * q ^ (3 * (m + 1))
  let B : ℕ → ℂ := fun m ↦
    TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) /
      TauCeti.qPochhammer (-q) (q ^ 2) (m + 2) * q ^ (3 * (m + 1) + 1)
  have hrow : ∀ m : ℕ, (∑' k : ℕ, term k m) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * (A m + B m) := by
    intro m
    have hqm1 : ‖q ^ (2 * (m + 1))‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hqm2 : ‖q ^ (2 * (m + 2))‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hsum_k : ∀ t : ℂ, ‖t‖ < 1 → Summable fun k : ℕ ↦
        TauCeti.qPochhammer (-q) (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * t ^ k :=
      fun t ht ↦ Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_mul, norm_div, norm_pow]
        gcongr
        · exact hbd1 k
        · exact hbd2 k)
        ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left (C1 / c2)))
    have hsplit : ∀ k : ℕ, term k m =
        (TauCeti.qPochhammer (-q) q m * q ^ (3 * (m + 1))) *
          (TauCeti.qPochhammer (-q) (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            (q ^ (2 * (m + 1))) ^ k) +
        (TauCeti.qPochhammer (-q) q m * q ^ (3 * (m + 1) + 1)) *
          (TauCeti.qPochhammer (-q) (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            (q ^ (2 * (m + 2))) ^ k) := fun k ↦ by
      simp only [term, TauCeti.qPochhammer_succ]
      rw [show 1 - -q * (q ^ 2) ^ k = 1 + q ^ (2 * k + 1) by
        rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']]
      have hp1 : q ^ ((2 * (k + 1) + 1) * (m + 1)) =
          q ^ (3 * (m + 1)) * (q ^ (2 * (m + 1))) ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp2 : q ^ (2 * k + 1) * q ^ ((2 * (k + 1) + 1) * (m + 1)) =
          q ^ (3 * (m + 1) + 1) * (q ^ (2 * (m + 2))) ^ k := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      rw [mul_add, mul_one, add_div, add_mul]
      congr 1
      · rw [hp1]; ring
      · rw [div_mul_eq_mul_div, mul_assoc, ← mul_assoc (q ^ (2 * k + 1)),
            mul_comm (q ^ (2 * k + 1)), mul_assoc, hp2]; ring
    simp_rw [hsplit]
    rw [Summable.tsum_add ((hsum_k _ hqm1).mul_left _) ((hsum_k _ hqm2).mul_left _),
      tsum_mul_left, tsum_mul_left, cauchy_qBinomial (-q) hq2 hqm1, cauchy_qBinomial (-q) hq2 hqm2,
      qPochhammerInf_shift_ratio hq m, qPochhammerInf_shift_ratio hq (m + 1)]
    simp only [A, B]; ring
  obtain ⟨C4, hC4, hbd4⟩ := exists_norm_qPochhammer_le (q ^ 2) hq2
  obtain ⟨c5, hc5, hbd5⟩ := exists_norm_qPochhammer_ge (by simpa using hq : ‖-q‖ < 1) hq2
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hAsum : Summable A := Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ by
      simp only [A, norm_mul, norm_div, norm_pow]
      rw [show ‖q‖ ^ (3 * (m + 1)) = ‖q‖ ^ 3 * (‖q‖ ^ 3) ^ m by
        rw [← pow_mul, ← pow_add]; congr 1; ring]
      calc _ ≤ (C3 * C4 / c5) * (‖q‖ ^ 3 * (‖q‖ ^ 3) ^ m) := by
            gcongr
            · exact hbd3 m
            · exact hbd4 m
            · exact hbd5 (m + 1)
        _ = C3 * C4 / c5 * ‖q‖ ^ 3 * (‖q‖ ^ 3) ^ m := by ring)
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ 3)) hq3).mul_left (C3 * C4 / c5 * ‖q‖ ^ 3)))
  have hBsum : Summable B := Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ by
      simp only [B, norm_mul, norm_div, norm_pow]
      rw [show ‖q‖ ^ (3 * (m + 1) + 1) = ‖q‖ ^ 4 * (‖q‖ ^ 3) ^ m by
        rw [← pow_mul, ← pow_add]; congr 1; ring]
      calc _ ≤ (C3 * C4 / c5) * (‖q‖ ^ 4 * (‖q‖ ^ 3) ^ m) := by
            gcongr
            · exact hbd3 m
            · exact hbd4 (m + 1)
            · exact hbd5 (m + 2)
        _ = C3 * C4 / c5 * ‖q‖ ^ 4 * (‖q‖ ^ 3) ^ m := by ring)
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ 3)) hq3).mul_left (C3 * C4 / c5 * ‖q‖ ^ 4)))
  rw [tsum_congr hrow, tsum_mul_left, Summable.tsum_add hAsum hBsum, mul_add]

/-! ### 3. Small-Value Evaluations and Disproofs of Theorem `\label{thm_abarod}` -/

private lemma listFoldrMax_eq_sup (l : List ℕ) :
    l.foldr max 0 = l.toFinset.sup id := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.toFinset_cons, Finset.sup_insert, ih]

private def listMaxEx (l : List ℕ) : ℕ :=
  ((List.range (l.foldr max 0)).filter fun k ↦ !(l.elem k)).foldr max 0

private lemma listMaxEx_eq (l : List ℕ) :
    ((Finset.range ((l : Multiset ℕ).toFinset.sup id)).filter
      fun k ↦ k ∉ (l : Multiset ℕ)).sup id = listMaxEx l := by
  have h1 : (l : Multiset ℕ).toFinset.sup id = l.foldr max 0 := by
    rw [listFoldrMax_eq_sup]
    rfl
  rw [listMaxEx, listFoldrMax_eq_sup, h1]
  refine congrArg (fun s : Finset ℕ ↦ s.sup id) ?_
  ext x; simp

private lemma aBarOddOd_eq_enum (n : ℕ) :
    aBarOddOd n =
      ((enumOdMax (2 * n + 1) n n).map fun (l : List ℕ) ↦
        if !l.isEmpty && decide (listMaxEx l % 2 = 1) then 1 else 0).sum := by
  rw [aBarOddOd_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [maxEx_def, largestPart_def]
  rw [sum_oddDistinct_eq_enumOdMax n fun m ↦
    if m ≠ 0 ∧ Odd (((Finset.range (m.toFinset.sup id)).filter fun k ↦ k ∉ m).sup id)
    then 1 else 0]
  congr 1; apply List.map_congr_left; intro l _
  simp only [listMaxEx_eq, Nat.odd_iff]
  by_cases h2 : listMaxEx l % 2 = 1 <;> cases l <;> simp [h2]

private lemma aBarEvenOd_eq_enum (n : ℕ) :
    aBarEvenOd n =
      ((enumOdMax (2 * n + 1) n n).map fun (l : List ℕ) ↦
        if !l.isEmpty && decide (listMaxEx l % 2 = 0) then 1 else 0).sum := by
  rw [aBarEvenOd_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [maxEx_def, largestPart_def]
  rw [sum_oddDistinct_eq_enumOdMax n fun m ↦
    if m ≠ 0 ∧ Even (((Finset.range (m.toFinset.sup id)).filter fun k ↦ k ∉ m).sup id)
    then 1 else 0]
  congr 1; apply List.map_congr_left; intro l _
  simp only [listMaxEx_eq, Nat.even_iff]
  by_cases h2 : listMaxEx l % 2 = 0 <;> cases l <;> simp [h2]

private lemma aBarOddOd_small :
    aBarOddOd 0 = 0 ∧ aBarOddOd 1 = 0 ∧ aBarOddOd 2 = 1 ∧ aBarOddOd 3 = 0 ∧
    aBarOddOd 4 = 2 ∧ aBarOddOd 5 = 2 ∧ aBarOddOd 6 = 3 := by
  simp only [aBarOddOd_eq_enum]
  decide

private lemma aBarEvenOd_small :
    aBarEvenOd 0 = 0 ∧ aBarEvenOd 1 = 1 ∧ aBarEvenOd 2 = 0 := by
  simp only [aBarEvenOd_eq_enum]
  decide

/-- **Disproof of `\eqref{thm_abarod1}` in Theorem `\label{thm_abarod}`**:
the mock-theta right-hand side has $q^6$-coefficient $4$, whereas $\overline{a}^o_{od}(6) = 3$. -/
theorem aBarOddOd_thm_abarod1_false :
    ¬ ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n : ℕ ↦ (aBarOddOd n : ℂ) * q ^ n)
        (q / TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) * (ramanujanNu (-q) - 1 / (1 - q)) +
         q ^ 2 * TauCeti.qPochhammerInf (-q) (q ^ 2) /
           ((1 + q) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 2)) *
           ∑' m : ℕ, q ^ (3 * m) / (1 + q ^ (2 * m + 1))) := by
  intro h
  have hlim_lhs := tendsto_sub_sum_range_div_pow 6 h
  have hsmall := aBarOddOd_small
  have hpoly : ∀ q : ℂ,
      (∑ n ∈ Finset.range 6, (aBarOddOd n : ℂ) * q ^ n) =
        q ^ 2 + 2 * q ^ 4 + 2 * q ^ 5 := fun q ↦ by
    simp [Finset.sum_range_succ, hsmall.1, hsmall.2.1, hsmall.2.2.1, hsmall.2.2.2.1,
      hsmall.2.2.2.2.1, hsmall.2.2.2.2.2.1]
  simp_rw [hpoly, hsmall.2.2.2.2.2.2] at hlim_lhs
  let G : ℂ → ℂ := fun q ↦
    q / TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) * (ramanujanNu (-q) - 1 / (1 - q)) +
    q ^ 2 * TauCeti.qPochhammerInf (-q) (q ^ 2) /
      ((1 + q) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 2)) *
      ∑' m : ℕ, q ^ (3 * m) / (1 + q ^ (2 * m + 1))
  let P0 : ℂ → ℂ := fun q ↦ (1 + q ^ 3) / ((1 - q ^ 2) * (1 - q ^ 4))
  let S0 : ℂ → ℂ := fun q ↦ 1 + (1 + q) * q ^ 2 / (1 + q ^ 3) + q ^ 4
  let P : ℂ → ℂ := fun q ↦
    TauCeti.qPochhammerInf (-q ^ 3) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
  let termS : ℂ → ℕ → ℂ := fun q m ↦
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * q ^ (2 * m) /
      (TauCeti.qPochhammer q (q ^ 2) m * TauCeti.qPochhammer (-q ^ 3) (q ^ 2) m)
  let S : ℂ → ℂ := fun q ↦ ∑' m : ℕ, termS q m
  have hG_eq : ∀ q : ℂ, ‖q‖ < 1 → G q = q ^ 2 * P q * S q := fun q hq ↦ by
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
    have h1q : 1 + q ≠ 0 := fun heq ↦ by
      have : q = -1 := by linear_combination heq
      simp [this] at hq
    have hshift : TauCeti.qPochhammerInf (-q) (q ^ 2) =
        (1 + q) * TauCeti.qPochhammerInf (-q ^ 3) (q ^ 2) := by
      have h1 := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-q)
      rwa [sub_neg_eq_add, show -q * q ^ 2 = -q ^ 3 by ring] at h1
    rw [show G q = _ from (section4_mock_theta_identity hq).symm, hshift]
    simp only [P, S, termS]; field_simp [h1q]
  have hev_small : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ ≤ 1 / 4 ∧ q ≠ 0 :=
    ((eventually_norm_lt_nhdsWithin (by norm_num : (0 : ℝ) < 1 / 4)).and self_mem_nhdsWithin).mono
      fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩
  have hP0_lim : Tendsto P0 (𝓝[≠] 0) (𝓝 1) := by
    have hcont : ContinuousAt P0 0 := by
      change ContinuousAt (fun q : ℂ ↦ (1 + q ^ 3) / ((1 - q ^ 2) * (1 - q ^ 4))) 0
      fun_prop (disch := norm_num)
    simpa [P0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hP_diff : Tendsto (fun q : ℂ ↦ (P q - P0 q) / q ^ 4) (𝓝[≠] 0) (𝓝 0) := by
    have hfac_t : Tendsto (fun q : ℂ ↦
        (TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2) *
          (TauCeti.qPochhammerInf (q ^ 6) (q ^ 2))⁻¹ - 1) / q ^ 4) (𝓝[≠] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let K : ℝ := 4 * (1 + 6 * Real.exp 1) + 6 * Real.exp 1
      have hK : 0 < K := by positivity
      filter_upwards [hev_small,
        eventually_norm_lt_nhdsWithin (by positivity : (0 : ℝ) < ε / K)] with q ⟨hq14, hq0⟩ hqe
      rw [dist_zero_right, norm_div, norm_pow]
      have hq2_le : ‖q ^ 2‖ ≤ 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg q]
      have hq5_le : ‖-q ^ 5‖ ≤ 1 / 2 := by
        rw [norm_neg, norm_pow]
        calc ‖q‖ ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (norm_nonneg q) hq14 5
          _ ≤ 1 / 2 := by norm_num
      have hq6_le : ‖q ^ 6‖ ≤ 1 / 2 := by
        rw [norm_pow]
        calc ‖q‖ ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := pow_le_pow_left₀ (norm_nonneg q) hq14 6
          _ ≤ 1 / 2 := by norm_num
      have hb1 := norm_qPochhammerInf_sub_one_le hq5_le hq2_le
      have hb2 := norm_inv_qPochhammerInf_sub_one_le hq6_le hq2_le
      have hA_le : ‖TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2)‖ ≤ 1 + 6 * Real.exp 1 := by
        have := norm_sub_norm_le (TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2)) 1
        rw [norm_one] at this; nlinarith [Real.exp_pos 1]
      rw [show TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2) *
            (TauCeti.qPochhammerInf (q ^ 6) (q ^ 2))⁻¹ - 1 =
          TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2) *
            ((TauCeti.qPochhammerInf (q ^ 6) (q ^ 2))⁻¹ - 1) +
          (TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2) - 1) by ring]
      have hq6_le5 : ‖q‖ ^ 6 ≤ ‖q‖ ^ 5 := by
        rw [pow_succ]; nlinarith [pow_nonneg (norm_nonneg q) 5]
      have hnum : ‖TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2) *
            ((TauCeti.qPochhammerInf (q ^ 6) (q ^ 2))⁻¹ - 1) +
          (TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2) - 1)‖ ≤ K * ‖q‖ ^ 5 := by
        calc _ ≤ ‖TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2)‖ *
              ‖(TauCeti.qPochhammerInf (q ^ 6) (q ^ 2))⁻¹ - 1‖ +
              ‖TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2) - 1‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul])
          _ ≤ (1 + 6 * Real.exp 1) * (4 * ‖q ^ 6‖) + 6 * Real.exp 1 * ‖-q ^ 5‖ := by gcongr
          _ = 4 * (1 + 6 * Real.exp 1) * ‖q‖ ^ 6 + 6 * Real.exp 1 * ‖q‖ ^ 5 := by
              rw [norm_neg, norm_pow, norm_pow]; ring
          _ ≤ 4 * (1 + 6 * Real.exp 1) * ‖q‖ ^ 5 + 6 * Real.exp 1 * ‖q‖ ^ 5 := by gcongr
          _ = K * ‖q‖ ^ 5 := by ring
      have hq4_pos : 0 < ‖q‖ ^ 4 := pow_pos (norm_pos_iff.mpr hq0) 4
      calc _ ≤ K * ‖q‖ ^ 5 / ‖q‖ ^ 4 := div_le_div_of_nonneg_right hnum hq4_pos.le
        _ = K * ‖q‖ := by rw [pow_succ]; field_simp [hq4_pos.ne']
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hqe hK
        _ = ε := mul_div_cancel₀ ε hK.ne'
    have hmul : Tendsto (fun q : ℂ ↦
        P0 q * ((TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2) *
          (TauCeti.qPochhammerInf (q ^ 6) (q ^ 2))⁻¹ - 1) / q ^ 4)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hP0_lim.mul hfac_t
    refine hmul.congr' ?_
    filter_upwards [hev_small] with q ⟨hq14, _⟩
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
    have hnum_fac : TauCeti.qPochhammerInf (-q ^ 3) (q ^ 2) =
        (1 + q ^ 3) * TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2) := by
      have h1 := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-q ^ 3)
      rwa [sub_neg_eq_add, show -q ^ 3 * q ^ 2 = -q ^ 5 by ring] at h1
    have hden_fac : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
        (1 - q ^ 2) * (1 - q ^ 4) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 2) := by
      have h1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) 2
      rwa [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one, pow_one,
        show q ^ 2 * q ^ 2 = q ^ 4 by ring, show q ^ 2 * (q ^ 2) ^ 2 = q ^ 6 by ring] at h1
    have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := q ^ 6) hq2
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) (by linarith) (by norm_num))
    have hne1 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      have := congrArg norm heq; rw [norm_one, norm_pow] at this; nlinarith [norm_nonneg q]
    have hne2 : 1 - q ^ 4 ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      have := congrArg norm heq; rw [norm_one, norm_pow] at this
      have : ‖q‖ ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg q) hq14 4
      linarith
    simp only [P, P0]; rw [hnum_fac, hden_fac]; field_simp [hne, hne1, hne2]
  have hS_diff : Tendsto (fun q : ℂ ↦ (S q - S0 q) / q ^ 4) (𝓝[≠] 0) (𝓝 0) := by
    have ht2 : Tendsto (fun q : ℂ ↦
        (1 - q ^ 2) * (1 - q ^ 4) /
          ((1 - q) * (1 - q ^ 3) * (1 + q ^ 3) * (1 + q ^ 5)) - 1) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun q : ℂ ↦
          (1 - q ^ 2) * (1 - q ^ 4) /
            ((1 - q) * (1 - q ^ 3) * (1 + q ^ 3) * (1 + q ^ 5)) - 1) 0 := by
        fun_prop (disch := norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have ht3 : Tendsto (fun q : ℂ ↦ (∑' m : ℕ, termS q (m + 3)) / q ^ 4) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_tsum_div_pow_zero (C := 4 * Real.exp (1 / 2)) (by positivity) 4
        fun q hq14 m ↦ ?_
      have hq2_le : ‖q ^ 2‖ ≤ 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg q]
      have hq3_le : ‖-q ^ 3‖ ≤ 1 / 4 := by
        rw [norm_neg, norm_pow]
        calc ‖q‖ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg q) hq14 3
          _ ≤ 1 / 4 := by norm_num
      simp only [termS, norm_div, norm_mul, norm_pow]
      have hpow : ‖q‖ ^ (2 * (m + 3)) ≤ ‖q‖ ^ 5 * (1 / 2 : ℝ) ^ m := by
        rw [show 2 * (m + 3) = 5 + 1 + 2 * m by ring, pow_add, pow_add, pow_one, pow_mul]
        calc ‖q‖ ^ 5 * ‖q‖ * (‖q‖ ^ 2) ^ m
            ≤ ‖q‖ ^ 5 * 1 * (1 / 2 : ℝ) ^ m := by
              gcongr
              · linarith
              · nlinarith [norm_nonneg q]
          _ = ‖q‖ ^ 5 * (1 / 2 : ℝ) ^ m := by ring
      calc _ ≤ Real.exp (1 / 2) * (‖q‖ ^ 5 * (1 / 2 : ℝ) ^ m) / ((1 / 2) * (1 / 2)) := by
            gcongr
            · exact norm_qPochhammer_le_exp hq2_le (by linarith) (m + 3)
            · exact norm_qPochhammer_ge_half hq14 (by linarith) (m + 3)
            · exact norm_qPochhammer_ge_half hq3_le (by linarith) (m + 3)
        _ = 4 * Real.exp (1 / 2) * ‖q‖ ^ 5 * (1 / 2 : ℝ) ^ m := by ring
    have hadd : Tendsto (fun q : ℂ ↦
        ((1 - q ^ 2) * (1 - q ^ 4) /
          ((1 - q) * (1 - q ^ 3) * (1 + q ^ 3) * (1 + q ^ 5)) - 1) +
        (∑' m : ℕ, termS q (m + 3)) / q ^ 4) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ht2.add ht3
    refine hadd.congr' ?_
    filter_upwards [hev_small] with q ⟨hq14, hq0⟩
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
    have hq3 : ‖-q ^ 3‖ < 1 := by
      rw [norm_neg, norm_pow]
      calc ‖q‖ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg q) hq14 3
        _ < 1 := by norm_num
    have hsum_all : Summable (termS q) := by
      obtain ⟨C1, _, h1⟩ := exists_norm_qPochhammer_le (q ^ 2) hq2
      obtain ⟨c2, hc2, h2⟩ := exists_norm_qPochhammer_ge (by linarith : ‖q‖ < 1) hq2
      obtain ⟨c3, hc3, h3⟩ := exists_norm_qPochhammer_ge hq3 hq2
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left (C1 / (c2 * c3))))
      simp only [termS, norm_div, norm_mul, norm_pow]
      calc _ ≤ C1 * ‖q‖ ^ (2 * m) / (c2 * c3) := by
            gcongr
            · exact h1 m
            · exact h2 m
            · exact h3 m
        _ = C1 / (c2 * c3) * (‖q‖ ^ 2) ^ m := by rw [← pow_mul]; ring
    have hsplit : S q = termS q 0 + termS q 1 + termS q 2 + ∑' m : ℕ, termS q (m + 3) := by
      have hsp := hsum_all.sum_add_tsum_nat_add 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsp
      exact hsp.symm
    have ht0 : termS q 0 = 1 := by simp [termS]
    have ht1 : termS q 1 = (1 + q) * q ^ 2 / (1 + q ^ 3) := by
      simp only [termS, TauCeti.qPochhammer_one, mul_one, sub_neg_eq_add]
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
        have := congrArg norm heq; rw [norm_one] at this; linarith
      have h1q3 : 1 + q ^ 3 ≠ 0 := fun heq ↦ by
        have : ‖q ^ 3‖ = 1 := by
          have : q ^ 3 = -1 := by linear_combination heq
          rw [this, norm_neg, norm_one]
        rw [norm_pow] at this
        have : ‖q‖ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg q) hq14 3
        linarith
      field_simp [h1q, h1q3]; ring
    have ht2_eq : termS q 2 =
        (1 - q ^ 2) * (1 - q ^ 4) /
          ((1 - q) * (1 - q ^ 3) * (1 + q ^ 3) * (1 + q ^ 5)) * q ^ 4 := by
      simp only [termS, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero, one_mul, pow_zero,
        pow_one, mul_one]
      rw [show 1 - q ^ 2 * q ^ 2 = 1 - q ^ 4 by ring,
          show 1 - q * q ^ 2 = 1 - q ^ 3 by ring,
          show 1 - -q ^ 3 = 1 + q ^ 3 by ring,
          show 1 - -q ^ 3 * q ^ 2 = 1 + q ^ 5 by ring]
      ring
    rw [hsplit, ht0, ht1, ht2_eq]
    simp only [S0]
    have hq4 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
    field_simp [hq4]; ring
  have hS0_lim : Tendsto S0 (𝓝[≠] 0) (𝓝 1) := by
    have hcont : ContinuousAt S0 0 := by
      change ContinuousAt (fun q : ℂ ↦ 1 + (1 + q) * q ^ 2 / (1 + q ^ 3) + q ^ 4) 0
      fun_prop (disch := norm_num)
    simpa [S0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hS_lim : Tendsto S (𝓝[≠] 0) (𝓝 1) := by
    have h0 := (hS_diff.mul ((continuous_pow 4).tendsto 0 |>.mono_left nhdsWithin_le_nhds)).add
      hS0_lim
    norm_num at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq0
    have hq4 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
    rw [div_mul_cancel₀ _ hq4]; ring
  have hrat : Tendsto (fun q : ℂ ↦
      (P0 q * S0 q - (1 + 2 * q ^ 2 + 2 * q ^ 3)) / q ^ 4) (𝓝[≠] 0) (𝓝 4) := by
    let R : ℂ → ℂ := fun q ↦
      (4 + 2 * q + q ^ 2 + 7 * q ^ 3 - q ^ 5 + 3 * q ^ 6 - 2 * q ^ 7 - 2 * q ^ 8) /
        ((1 - q ^ 2) * (1 - q ^ 4) * (1 + q ^ 3))
    have hR : Tendsto R (𝓝[≠] 0) (𝓝 4) := by
      have hcont : ContinuousAt R 0 := by
        change ContinuousAt (fun q : ℂ ↦
          (4 + 2 * q + q ^ 2 + 7 * q ^ 3 - q ^ 5 + 3 * q ^ 6 - 2 * q ^ 7 - 2 * q ^ 8) /
            ((1 - q ^ 2) * (1 - q ^ 4) * (1 + q ^ 3))) 0
        fun_prop (disch := norm_num)
      simpa [R] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hR.congr' ?_
    filter_upwards [hev_small] with q ⟨hq14, hq0⟩
    have hq4 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
    have hd1 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      have := congrArg norm heq; rw [norm_one, norm_pow] at this; nlinarith [norm_nonneg q]
    have hd2 : 1 - q ^ 4 ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      have := congrArg norm heq; rw [norm_one, norm_pow] at this
      have : ‖q‖ ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg q) hq14 4
      linarith
    have hd3 : 1 + q ^ 3 ≠ 0 := fun heq ↦ by
      have : q ^ 3 = -1 := by linear_combination heq
      have := congrArg norm this; rw [norm_pow, norm_neg, norm_one] at this
      have : ‖q‖ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg q) hq14 3
      linarith
    simp only [R, P0, S0]; field_simp [hq4, hd1, hd2, hd3]; ring
  have hlim_rhs : Tendsto (fun q : ℂ ↦ (G q - (q ^ 2 + 2 * q ^ 4 + 2 * q ^ 5)) / q ^ 6)
      (𝓝[≠] 0) (𝓝 4) := by
    have hcomb := ((hP_diff.mul hS_lim).add (hP0_lim.mul hS_diff)).add hrat
    norm_num at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hev_small] with q ⟨hq14, hq0⟩
    rw [hG_eq q (by linarith)]
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hq4 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
    have hq6 : q ^ 6 ≠ 0 := pow_ne_zero 6 hq0
    field_simp [hq2, hq4, hq6]; ring
  have heq : ((3 : ℕ) : ℂ) = 4 := tendsto_nhds_unique hlim_lhs hlim_rhs
  norm_num at heq

/-- **Disproof of `\eqref{thm_abarod2}` in Theorem `\label{thm_abarod}`**:
the right-hand side has $q^2$-coefficient $1$, whereas $\overline{a}^e_{od}(2) = 0$. -/
theorem aBarEvenOd_thm_abarod2_false :
    ¬ ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n : ℕ ↦ (aBarEvenOd n : ℂ) * q ^ n)
        ((∑' m : ℕ, TauCeti.qPochhammer (-q) q m * q ^ (m + 1)) +
         TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
           ∑' m : ℕ, TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammer (q ^ 2) (q ^ 2) m /
             TauCeti.qPochhammer (-q) (q ^ 2) (m + 1) * q ^ (3 * (m + 1)) +
         TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
           ∑' m : ℕ, TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) /
             TauCeti.qPochhammer (-q) (q ^ 2) (m + 2) * q ^ (3 * (m + 1) + 1)) := by
  intro h
  have hlim_lhs := tendsto_sub_sum_range_div_pow 2 h
  have hsmall := aBarEvenOd_small
  have hpoly : ∀ q : ℂ, (∑ n ∈ Finset.range 2, (aBarEvenOd n : ℂ) * q ^ n) = q := fun q ↦ by
    simp [Finset.sum_range_succ, hsmall.1, hsmall.2.1]
  simp_rw [hpoly, hsmall.2.2] at hlim_lhs
  have hev_small : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ ≤ 1 / 4 ∧ q ≠ 0 :=
    ((eventually_norm_lt_nhdsWithin (by norm_num : (0 : ℝ) < 1 / 4)).and self_mem_nhdsWithin).mono
      fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩
  have h1 : Tendsto (fun q : ℂ ↦
      ((∑' m : ℕ, TauCeti.qPochhammer (-q) q m * q ^ (m + 1)) - q) / q ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have htail : Tendsto (fun q : ℂ ↦
        (∑' m : ℕ, TauCeti.qPochhammer (-q) q (m + 2) * q ^ (m + 3)) / q ^ 2) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_tsum_div_pow_zero (C := Real.exp (1 / 2)) (by positivity) 2 fun q hq14 m ↦ by
        rw [norm_mul, norm_pow, show m + 3 = 3 + m by omega, pow_add]
        calc _ ≤ Real.exp (1 / 2) * (‖q‖ ^ 3 * (1 / 2 : ℝ) ^ m) := by
              gcongr
              · exact norm_qPochhammer_le_exp (by rw [norm_neg]; exact hq14) (by linarith) (m + 2)
              · linarith
          _ = Real.exp (1 / 2) * ‖q‖ ^ 3 * (1 / 2 : ℝ) ^ m := by ring
    have hcomb : Tendsto (fun q : ℂ ↦
        (1 + q) + (∑' m : ℕ, TauCeti.qPochhammer (-q) q (m + 2) * q ^ (m + 3)) / q ^ 2)
        (𝓝[≠] 0) (𝓝 ((1 + 0) + 0)) :=
      ((tendsto_const_nhds (x := (1 : ℂ))).add
        ((continuous_id.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)).add htail
    norm_num at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hev_small] with q ⟨hq14, hq0⟩
    have hsum : Summable fun m : ℕ ↦ TauCeti.qPochhammer (-q) q m * q ^ (m + 1) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
        rw [norm_mul, norm_pow, pow_succ']
        calc _ ≤ Real.exp (1 / 2) * (‖q‖ * (1 / 2 : ℝ) ^ m) := by
              gcongr
              · exact norm_qPochhammer_le_exp (by rw [norm_neg]; exact hq14) (by linarith) m
              · linarith
          _ = Real.exp (1 / 2) * ‖q‖ * (1 / 2 : ℝ) ^ m := by ring)
        ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _))
    have hsp := hsum.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsp
    simp only [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, one_mul,
      sub_neg_eq_add, show (1 + 1 : ℕ) = 2 by rfl] at hsp
    rw [← hsp]
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hrew : (∑' m : ℕ, TauCeti.qPochhammer (-q) q (m + 2) * q ^ (m + 2 + 1)) =
        ∑' m : ℕ, TauCeti.qPochhammer (-q) q (m + 2) * q ^ (m + 3) := rfl
    rw [hrew]; field_simp [hq2]; ring
  have hpre : Tendsto (fun q : ℂ ↦
      TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))
      (𝓝[≠] 0) (𝓝 1) := by
    have hnum : Tendsto (fun q : ℂ ↦ TauCeti.qPochhammerInf (-q) (q ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hev_small,
        eventually_norm_lt_nhdsWithin (by positivity : (0 : ℝ) < ε / (6 * Real.exp 1 + 1))]
        with q ⟨hq14, _⟩ hqe
      rw [dist_eq_norm]
      have hb := norm_qPochhammerInf_sub_one_le (x := -q) (r := q ^ 2)
        (by rw [norm_neg]; linarith) (by rw [norm_pow]; nlinarith [norm_nonneg q])
      rw [norm_neg] at hb
      have hpos : 0 < 6 * Real.exp 1 + 1 := by positivity
      calc ‖TauCeti.qPochhammerInf (-q) (q ^ 2) - 1‖ ≤ 6 * Real.exp 1 * ‖q‖ := hb
        _ ≤ (6 * Real.exp 1 + 1) * ‖q‖ := by nlinarith [norm_nonneg q]
        _ < (6 * Real.exp 1 + 1) * (ε / (6 * Real.exp 1 + 1)) := mul_lt_mul_of_pos_left hqe hpos
        _ = ε := mul_div_cancel₀ ε hpos.ne'
    have hden : Tendsto (fun q : ℂ ↦ TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hev_small,
        eventually_norm_lt_nhdsWithin (by positivity : (0 : ℝ) < ε / (6 * Real.exp 1 + 1))]
        with q ⟨hq14, _⟩ hqe
      rw [dist_eq_norm]
      have hq2 : ‖q ^ 2‖ ≤ 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg q]
      have hb := norm_qPochhammerInf_sub_one_le (x := q ^ 2) (r := q ^ 2) (by linarith) hq2
      rw [norm_pow] at hb
      have hpos : 0 < 6 * Real.exp 1 + 1 := by positivity
      have hsq_le : ‖q‖ ^ 2 ≤ ‖q‖ := by nlinarith [norm_nonneg q]
      calc ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) - 1‖ ≤ 6 * Real.exp 1 * ‖q‖ ^ 2 := hb
        _ ≤ 6 * Real.exp 1 * ‖q‖ := by gcongr
        _ ≤ (6 * Real.exp 1 + 1) * ‖q‖ := by nlinarith [norm_nonneg q]
        _ < (6 * Real.exp 1 + 1) * (ε / (6 * Real.exp 1 + 1)) := mul_lt_mul_of_pos_left hqe hpos
        _ = ε := mul_div_cancel₀ ε hpos.ne'
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  have h2 : Tendsto (fun q : ℂ ↦
      (∑' m : ℕ, TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammer (q ^ 2) (q ^ 2) m /
        TauCeti.qPochhammer (-q) (q ^ 2) (m + 1) * q ^ (3 * (m + 1))) / q ^ 2)
      (𝓝[≠] 0) (𝓝 0) :=
    tendsto_tsum_div_pow_zero (C := 2 * Real.exp (1 / 2) * Real.exp (1 / 2)) (by positivity) 2
      fun q hq14 m ↦ by
        have hq2_le : ‖q ^ 2‖ ≤ 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg q]
        rw [norm_mul, norm_div, norm_mul, norm_pow]
        have hpow : ‖q‖ ^ (3 * (m + 1)) ≤ ‖q‖ ^ 3 * (1 / 2 : ℝ) ^ m := by
          rw [show 3 * (m + 1) = 3 + 3 * m by ring, pow_add, pow_mul]
          gcongr
          calc ‖q‖ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg q) hq14 3
            _ ≤ 1 / 2 := by norm_num
        calc _ ≤ Real.exp (1 / 2) * Real.exp (1 / 2) / (1 / 2) *
              (‖q‖ ^ 3 * (1 / 2 : ℝ) ^ m) := by
              gcongr
              · exact norm_qPochhammer_le_exp (by rw [norm_neg]; exact hq14) (by linarith) m
              · exact norm_qPochhammer_le_exp hq2_le (by linarith) m
              · exact norm_qPochhammer_ge_half (by rw [norm_neg]; exact hq14) (by linarith) (m + 1)
          _ = 2 * Real.exp (1 / 2) * Real.exp (1 / 2) * ‖q‖ ^ 3 * (1 / 2 : ℝ) ^ m := by ring
  have h3 : Tendsto (fun q : ℂ ↦
      (∑' m : ℕ, TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) /
        TauCeti.qPochhammer (-q) (q ^ 2) (m + 2) * q ^ (3 * (m + 1) + 1)) / q ^ 2)
      (𝓝[≠] 0) (𝓝 0) :=
    tendsto_tsum_div_pow_zero (C := 2 * Real.exp (1 / 2) * Real.exp (1 / 2)) (by positivity) 2
      fun q hq14 m ↦ by
        have hq2_le : ‖q ^ 2‖ ≤ 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg q]
        rw [norm_mul, norm_div, norm_mul, norm_pow]
        have hpow : ‖q‖ ^ (3 * (m + 1) + 1) ≤ ‖q‖ ^ 3 * (1 / 2 : ℝ) ^ m := by
          rw [show 3 * (m + 1) + 1 = 3 + 1 + 3 * m by ring, pow_add, pow_add, pow_one, pow_mul]
          calc ‖q‖ ^ 3 * ‖q‖ * (‖q‖ ^ 3) ^ m
              ≤ ‖q‖ ^ 3 * 1 * (1 / 2 : ℝ) ^ m := by
                gcongr
                · linarith
                · calc ‖q‖ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg q) hq14 3
                    _ ≤ 1 / 2 := by norm_num
            _ = ‖q‖ ^ 3 * (1 / 2 : ℝ) ^ m := by ring
        calc _ ≤ Real.exp (1 / 2) * Real.exp (1 / 2) / (1 / 2) *
              (‖q‖ ^ 3 * (1 / 2 : ℝ) ^ m) := by
              gcongr
              · exact norm_qPochhammer_le_exp (by rw [norm_neg]; exact hq14) (by linarith) m
              · exact norm_qPochhammer_le_exp hq2_le (by linarith) (m + 1)
              · exact norm_qPochhammer_ge_half (by rw [norm_neg]; exact hq14) (by linarith) (m + 2)
          _ = 2 * Real.exp (1 / 2) * Real.exp (1 / 2) * ‖q‖ ^ 3 * (1 / 2 : ℝ) ^ m := by ring
  have hlim_rhs : Tendsto (fun q : ℂ ↦
      ((∑' m : ℕ, TauCeti.qPochhammer (-q) q m * q ^ (m + 1)) +
        TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          ∑' m : ℕ, TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammer (q ^ 2) (q ^ 2) m /
            TauCeti.qPochhammer (-q) (q ^ 2) (m + 1) * q ^ (3 * (m + 1)) +
        TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          ∑' m : ℕ, TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) /
            TauCeti.qPochhammer (-q) (q ^ 2) (m + 2) * q ^ (3 * (m + 1) + 1) - q) / q ^ 2)
      (𝓝[≠] 0) (𝓝 1) := by
    have hcomb := (h1.add (hpre.mul h2)).add (hpre.mul h3)
    norm_num at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq0
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    field_simp [hq2]; ring
  have heq : ((0 : ℕ) : ℂ) = 1 := tendsto_nhds_unique hlim_lhs hlim_rhs
  norm_num at heq

end Papers.arxiv_2603_13915
