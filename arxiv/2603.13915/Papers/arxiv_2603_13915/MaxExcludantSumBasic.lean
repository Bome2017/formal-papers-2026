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
# Combinatorial Generating Functions for Maximal Odd and Even Excludant Sums (Section 4)

Formalizes the combinatorial decomposition half of Theorem `\label{thm_sigmabar}` in Section 4
(`\label{sec4}`) of `arXiv:2603.13915v1`: the exact generating function `\eqref{thm_sigmabar1}` of
`sigmaOdMoaxOdd`, the disproof of `\eqref{thm_sigmabar1}` for the literal `\label{def7}` statistic
`sigmaOdMoax`, and the intermediate generating function `\eqref{sigmamaexbasic}` of
`sigmaOdMeaxEven`.

## Main declarations

- `hasSum_sigmaOdMoaxOdd`: exact generating function of `sigmaOdMoaxOdd` (`\eqref{thm_sigmabar1}`).
- `sigmaOdMoax_thm_sigmabar1_false`: disproof of `\eqref{thm_sigmabar1}` for literal `sigmaOdMoax`.
- `hasSum_sigmaOdMeaxEven_basic`: intermediate generating function `\eqref{sigmamaexbasic}`.

## Source correspondence

- `MexNew6.tex`, Theorem `\label{thm_sigmabar}` (lines 396–429),
  and Section 4 proof (lines 1084–1093).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2603_13915

/-! ### 1. Generating Function of `sigmaOdMoaxOdd` and Disproof for `sigmaOdMoax` -/

private def oddTailBlock (k m : ℕ) : Multiset ℕ :=
  (Finset.range (m + 1)).val.map fun j ↦ 2 * (k + 1 + j) + 1

private lemma mem_oddTailBlock {k m x : ℕ} :
    x ∈ oddTailBlock k m ↔ Odd x ∧ 2 * k + 3 ≤ x ∧ x ≤ 2 * k + 2 * m + 3 := by
  simp only [oddTailBlock, Multiset.mem_map, Finset.mem_val, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨k + 1 + j, by ring⟩, by omega, by omega⟩
  · rintro ⟨⟨t, rfl⟩, h1, h2⟩
    exact ⟨t - (k + 1), by omega, by omega⟩

private lemma count_oddTailBlock (k m x : ℕ) :
    (oddTailBlock k m).count x =
      if Odd x ∧ 2 * k + 3 ≤ x ∧ x ≤ 2 * k + 2 * m + 3 then 1 else 0 := by
  have hnd : (oddTailBlock k m).Nodup :=
    Multiset.Nodup.map (fun _ _ h ↦ by omega) (Finset.range (m + 1)).nodup
  rw [Multiset.nodup_iff_count_le_one] at hnd
  split_ifs with h
  · have hpos := Multiset.count_pos.mpr (mem_oddTailBlock.mpr h)
    have hle := hnd x
    omega
  · exact Multiset.count_eq_zero.mpr (mt mem_oddTailBlock.mp h)

private lemma sum_oddTailBlock (k m : ℕ) :
    (oddTailBlock k m).sum = (m + 1) * ((m + 1) + 2 * (k + 1)) := by
  change ∑ j ∈ Finset.range (m + 1), (2 * (k + 1 + j) + 1) = _
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma largestOddPart_le_iff {n M : ℕ} {p : n.Partition} :
    largestOddPart p ≤ M ↔ ∀ x ∈ p.parts, Odd x → x ≤ M := by
  rw [largestOddPart_def, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Multiset.mem_toFinset, id_eq, and_imp]

private lemma le_largestOddPart {n x : ℕ} {p : n.Partition} (hx : x ∈ p.parts) (ho : Odd x) :
    x ≤ largestOddPart p := by
  rw [largestOddPart_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hx, ho⟩)

private lemma largestOddPart_mem_and_odd {n : ℕ} {p : n.Partition} (hpos : 0 < largestOddPart p) :
    largestOddPart p ∈ p.parts ∧ Odd (largestOddPart p) := by
  let S := p.parts.toFinset.filter Odd
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : largestOddPart p = 0 := by rw [largestOddPart_def]; simp [S, hempty]
    omega
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup S hne id
  have heq : largestOddPart p = a := by rw [largestOddPart_def]; exact hsup
  rw [heq]
  have hm := Finset.mem_filter.mp ha
  exact ⟨Multiset.mem_toFinset.mp hm.1, hm.2⟩

private lemma odd_moaxOdd_of_pos {n : ℕ} {p : n.Partition} (hpos : 0 < moaxOdd p) :
    Odd (moaxOdd p) := by
  let S := (Finset.range (largestOddPart p)).filter fun k ↦ Odd k ∧ k ∉ p.parts
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : moaxOdd p = 0 := by rw [moaxOdd_def]; simp [S, hempty]
    omega
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup S hne id
  have heq : moaxOdd p = a := by rw [moaxOdd_def]; exact hsup
  rw [heq]
  exact (Finset.mem_filter.mp ha).2.1

/-- Exact generating function of `sigmaOdMoaxOdd` on $\|q\| < 1$ (`\eqref{thm_sigmabar1}` in
Theorem `\label{thm_sigmabar}`). -/
theorem hasSum_sigmaOdMoaxOdd {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (sigmaOdMoaxOdd n : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ *
        ∑' k : ℕ, ((2 * (k + 1) - 1 : ℕ) : ℂ) * TauCeti.qPochhammer (-q) (q ^ 2) k *
          ∑' m : ℕ, q ^ ((m + 1) * ((m + 1) + 2 * (k + 1)))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  let P : ℕ × ℕ → ∀ n : ℕ, n.Partition → Prop := fun km _ p ↦
    p ∈ oddDistinct _ ∧ moaxOdd p = 2 * (km.1 + 1) - 1 ∧
      largestOddPart p = 2 * km.1 + 2 * km.2 + 3
  let c : ℕ × ℕ → ℕ → ℕ := fun km n ↦
    (2 * (km.1 + 1) - 1) * (Finset.univ.filter (P km n)).card
  let F : ℕ × ℕ → ℂ := fun km ↦
    (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ *
      (((2 * (km.1 + 1) - 1 : ℕ) : ℂ) * TauCeti.qPochhammer (-q) (q ^ 2) km.1 *
        q ^ ((km.2 + 1) * ((km.2 + 1) + 2 * (km.1 + 1))))
  have hpiece_card : ∀ k m n : ℕ,
      (Finset.univ.filter (P (k, m) n)).card =
        if (oddTailBlock k m).sum ≤ n then
          (oddEvenFilter (fun j ↦ decide (j < k)) (fun _ ↦ true)
            (n - (oddTailBlock k m).sum)).card
        else 0 := fun k m n ↦ by
    refine card_filter_sub_multiset (oddTailBlock k m) (fun j ↦ decide (j < k)) (fun _ ↦ true)
      (P (k, m) n) (fun x hx ↦ by have := mem_oddTailBlock.mp hx; omega) ?_ ?_ ?_
    · intro p hp
      dsimp only [P] at hp
      rw [Multiset.le_iff_count]
      intro x; rw [count_oddTailBlock]
      split_ifs with hx
      · have hmo := (moaxOdd_eq_iff (by omega : 1 ≤ k + 1)).mp hp.2.1
        have hlp_mem := largestOddPart_mem_and_odd (by omega : 0 < largestOddPart p)
        have hmem : x ∈ p.parts := by
          rcases lt_or_eq_of_le (show x ≤ largestOddPart p by omega) with hlt | heq
          · exact hmo.2.2 x hx.1 (by omega) hlt
          · exact heq ▸ hlp_mem.1
        exact Multiset.count_pos.mpr hmem
      · exact Nat.zero_le _
    · intro p hp
      dsimp only [P] at hp
      have hmo := (moaxOdd_eq_iff (by omega : 1 ≤ k + 1)).mp hp.2.1
      rw [mem_oddEvenFilter]
      refine ⟨fun j hj ↦ ?_, fun _ _ ↦ rfl⟩
      have hj_orig := Multiset.mem_of_le (Multiset.sub_le_self _ _) hj
      have hc1 := (mem_oddDistinct.mp hp.1) _ hj_orig ⟨j, rfl⟩
      refine ⟨?_, by rw [Multiset.count_sub]; omega⟩
      have hnotB : 2 * j + 1 ∉ oddTailBlock k m := fun hB ↦ by
        have hBc : (oddTailBlock k m).count (2 * j + 1) = 1 := by
          rw [count_oddTailBlock, ite_eq_left_iff.mpr fun hc ↦ (hc (mem_oddTailBlock.mp hB)).elim]
        have hpos := Multiset.count_pos.mpr hj
        rw [Multiset.count_sub, hBc] at hpos; omega
      have hle_lp := le_largestOddPart hj_orig ⟨j, rfl⟩
      have hne_mo : 2 * j + 1 ≠ 2 * (k + 1) - 1 := fun heq ↦ hmo.2.1 (heq ▸ hj_orig)
      have hnot_rng := mt mem_oddTailBlock.mpr hnotB
      simp only [decide_eq_true_eq]
      by_contra hge
      exact hnot_rng ⟨⟨j, rfl⟩, by omega, by omega⟩
    · intro hle p' hp'
      rw [mem_oddEvenFilter] at hp'
      let p : n.Partition :=
        { parts := p'.parts + oddTailBlock k m
          parts_pos := fun hx ↦ by
            rcases Multiset.mem_add.mp hx with h1 | h2
            · exact p'.parts_pos h1
            · have := mem_oddTailBlock.mp h2; omega
          parts_sum := by rw [Multiset.sum_add, p'.parts_sum]; omega }
      have hodd_dist : p ∈ oddDistinct n := by
        rw [mem_oddDistinct]
        intro i _ ⟨j, hj⟩; subst hj
        rw [show p.parts = p'.parts + oddTailBlock k m from rfl, Multiset.count_add,
          count_oddTailBlock]
        split_ifs with hB
        · have hnot : 2 * j + 1 ∉ p'.parts := fun hmem ↦ by
            have hO := (hp'.1 j hmem).1
            simp only [decide_eq_true_eq] at hO; omega
          rw [Multiset.count_eq_zero_of_notMem hnot]
        · by_cases hmem : 2 * j + 1 ∈ p'.parts
          · have := (hp'.1 j hmem).2; omega
          · rw [Multiset.count_eq_zero_of_notMem hmem]; omega
      have hlp_eq : largestOddPart p = 2 * k + 2 * m + 3 := by
        apply le_antisymm
        · rw [largestOddPart_le_iff]
          intro x hx ho
          rcases Multiset.mem_add.mp hx with h1 | h2
          · rcases ho with ⟨j, rfl⟩
            have hO := (hp'.1 j h1).1
            simp only [decide_eq_true_eq] at hO; omega
          · exact (mem_oddTailBlock.mp h2).2.2
        · exact le_largestOddPart
            (Multiset.mem_add.mpr (Or.inr (mem_oddTailBlock.mpr ⟨⟨k + m + 1, by ring⟩,
              by omega, by omega⟩))) ⟨k + m + 1, by ring⟩
      have hnot_mo : 2 * (k + 1) - 1 ∉ p.parts := fun hmem ↦ by
        rcases Multiset.mem_add.mp hmem with h1 | h2
        · have hO := (hp'.1 k (by convert h1 using 1; omega)).1
          simp only [decide_eq_true_eq] at hO; omega
        · have := mem_oddTailBlock.mp h2; omega
      have hmo_eq : moaxOdd p = 2 * (k + 1) - 1 := by
        rw [moaxOdd_eq_iff (by omega : 1 ≤ k + 1), hlp_eq]
        exact ⟨by omega, hnot_mo, fun t ⟨u, hu⟩ hgt hlt ↦
          Multiset.mem_add.mpr (Or.inr (mem_oddTailBlock.mpr ⟨⟨u, hu⟩, by omega, by omega⟩))⟩
      change P (k, m) n p
      exact ⟨hodd_dist, hmo_eq, hlp_eq⟩
  have hF_piece : ∀ km : ℕ × ℕ, HasSum (fun n : ℕ ↦ (c km n : ℂ) * q ^ n) (F km) := by
    rintro ⟨k, m⟩
    have hshift := hasSum_shift_pow (oddTailBlock k m).sum
      (hasSum_oddEvenFilter (fun j ↦ decide (j < k)) (fun _ ↦ true) hq)
    have hinv_prod : (∏' j : ℕ, (1 - q ^ (2 * j + 2))⁻¹) =
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ := by
      rw [inv_qPochhammerInf_eq_tprod hq2 fun j heq ↦ by
        have h1 : ‖q ^ 2 * (q ^ 2) ^ j‖ < 1 := by
          rw [norm_mul, norm_pow (q ^ 2)]
          have := pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le (n := j)
          nlinarith [norm_nonneg (q ^ 2)]
        rw [heq, norm_one] at h1; exact lt_irrefl 1 h1]
      refine tprod_congr fun j ↦ ?_
      rw [show q ^ 2 * (q ^ 2) ^ j = q ^ (2 * j + 2) by
        rw [← pow_mul, ← pow_add]; congr 1; ring]
    have hprod_eq :
        ((2 * (k + 1) - 1 : ℕ) : ℂ) *
          (q ^ (oddTailBlock k m).sum *
            ((∏' j : ℕ, if decide (j < k) then 1 + q ^ (2 * j + 1) else 1) *
             (∏' j : ℕ, if true then (1 - q ^ (2 * j + 2))⁻¹ else 1))) = F (k, m) := by
      have hO : (∏' j : ℕ, if decide (j < k) then 1 + q ^ (2 * j + 1) else 1) =
          TauCeti.qPochhammer (-q) (q ^ 2) k := by
        have h := tprod_ite_mem_finset (Finset.range k) (fun j ↦ 1 + q ^ (2 * j + 1))
        simp only [Finset.mem_range] at h
        rw [h, ← qPochhammer_neg_odd]
      simp only [↓reduceIte, hO, hinv_prod, sum_oddTailBlock, F]
      ring
    have hmul := hshift.mul_left ((2 * (k + 1) - 1 : ℕ) : ℂ)
    rw [hprod_eq] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    simp only [c, hpiece_card k m n]
    split_ifs <;> push_cast <;> ring
  have hdecomp : ∀ n : ℕ, HasSum (fun km : ℕ × ℕ ↦ (c km n : ℝ)) (sigmaOdMoaxOdd n : ℝ) := by
    intro n
    let S : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
    have hsum_eq : (∑ km ∈ S, (c km n : ℝ)) = (sigmaOdMoaxOdd n : ℝ) := by
      norm_cast
      rw [sigmaOdMoaxOdd_def]
      have hdisj : (S : Set (ℕ × ℕ)).PairwiseDisjoint fun km ↦ Finset.univ.filter (P km n) := by
        intro ⟨k1, m1⟩ _ ⟨k2, m2⟩ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [P, Finset.mem_filter] at hp1 hp2
        have hk : k1 = k2 := by omega
        subst hk; exact hne (Prod.ext rfl (by omega))
      have hpiece_sum : ∀ km ∈ S, c km n = ∑ p ∈ Finset.univ.filter (P km n), moaxOdd p := by
        intro ⟨k, m⟩ _
        have hconst : ∑ p ∈ Finset.univ.filter (P (k, m) n), moaxOdd p =
            ∑ _p ∈ Finset.univ.filter (P (k, m) n), (2 * (k + 1) - 1) :=
          Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.2.1
        rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hpiece_sum, ← Finset.sum_biUnion hdisj]
      have hbi : S.biUnion (fun km ↦ Finset.univ.filter (P km n)) =
          (oddDistinct n).filter fun p ↦ moaxOdd p ≠ 0 := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, P, S,
          Finset.mem_product, Finset.mem_range]
        constructor
        · rintro ⟨⟨k, m⟩, _, hp, hmo, _⟩
          exact ⟨hp, by omega⟩
        · rintro ⟨hp, hne⟩
          obtain ⟨k, hk⟩ := odd_moaxOdd_of_pos (Nat.pos_of_ne_zero hne)
          have hmo_eq : moaxOdd p = 2 * (k + 1) - 1 := by omega
          have hmo_iff := (moaxOdd_eq_iff (by omega : 1 ≤ k + 1)).mp hmo_eq
          obtain ⟨hlp_mem, ⟨j, hj⟩⟩ := largestOddPart_mem_and_odd (by omega : 0 < largestOddPart p)
          have hlp_le : largestOddPart p ≤ n := Nat.Partition.le_of_mem_parts hlp_mem
          refine ⟨(k, j - (k + 1)), ⟨by omega, by omega⟩, hp, hmo_eq, by omega⟩
      rw [hbi, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs with h <;> omega
    rw [← hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun ⟨k, m⟩ hkm ↦ ?_
    have hgt : n < (oddTailBlock k m).sum := by
      rw [sum_oddTailBlock]
      simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hkm
      rcases hkm with hk | hm <;> nlinarith
    dsimp only [c]
    rw [hpiece_card k m n, ite_eq_right_iff.mpr fun h ↦ by omega]
    simp
  have hsum_a : Summable fun n : ℕ ↦ (sigmaOdMoaxOdd n : ℝ) * ‖q‖ ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_mul_pOd_norm hq)
    gcongr
    norm_cast
    rw [sigmaOdMoaxOdd_def, pOd_def]
    calc ∑ p ∈ oddDistinct n, moaxOdd p
        ≤ ∑ _p ∈ oddDistinct n, n := Finset.sum_le_sum fun p _ ↦ by
          by_cases h0 : moaxOdd p = 0
          · omega
          · obtain ⟨k, hk⟩ := odd_moaxOdd_of_pos (Nat.pos_of_ne_zero h0)
            have hlt := ((moaxOdd_eq_iff (by omega : 1 ≤ k + 1)).mp (by omega : moaxOdd p = _)).1
            have hmem := (largestOddPart_mem_and_odd (p := p) (by omega)).1
            have := Nat.Partition.le_of_mem_parts hmem
            omega
      _ = (oddDistinct n).card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ = n * (oddDistinct n).card := mul_comm _ _
  obtain ⟨hmain, hF_sum⟩ := hasSum_of_partition_decomp hsum_a hdecomp hF_piece
  have htsum_eq : (∑' km : ℕ × ℕ, F km) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ *
        ∑' k : ℕ, ((2 * (k + 1) - 1 : ℕ) : ℂ) * TauCeti.qPochhammer (-q) (q ^ 2) k *
          ∑' m : ℕ, q ^ ((m + 1) * ((m + 1) + 2 * (k + 1))) := by
    rw [hF_sum.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [F, tsum_mul_left]
  rwa [htsum_eq] at hmain

private lemma listFoldrMax_eq_sup_sum (l : List ℕ) :
    l.foldr max 0 = l.toFinset.sup id := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.toFinset_cons, Finset.sup_insert, ih]

private def listMoax (l : List ℕ) : ℕ :=
  ((List.range (l.foldr max 0)).filter fun k ↦ k % 2 = 1 && !(l.elem k)).foldr max 0

private def listMoaxOdd (l : List ℕ) : ℕ :=
  ((List.range ((l.filter fun x ↦ x % 2 = 1).foldr max 0)).filter
    fun k ↦ k % 2 = 1 && !(l.elem k)).foldr max 0

/-- Computable list version of `meax` used to evaluate small-`n` counterexamples. -/
@[expose] def listMeax (l : List ℕ) : ℕ :=
  ((List.range (l.foldr max 0)).filter fun k ↦ k % 2 = 0 && !(l.elem k)).foldr max 0

private lemma listMoax_eq (l : List ℕ) :
    ((Finset.range ((l : Multiset ℕ).toFinset.sup id)).filter
      fun k ↦ Odd k ∧ k ∉ (l : Multiset ℕ)).sup id = listMoax l := by
  have h1 : (l : Multiset ℕ).toFinset.sup id = l.foldr max 0 := by
    rw [listFoldrMax_eq_sup_sum]; rfl
  rw [listMoax, listFoldrMax_eq_sup_sum, h1]
  refine congrArg (fun s : Finset ℕ ↦ s.sup id) ?_
  ext x; simp [Nat.odd_iff]

private lemma listMoaxOdd_eq (l : List ℕ) :
    ((Finset.range (((l : Multiset ℕ).toFinset.filter Odd).sup id)).filter
      fun k ↦ Odd k ∧ k ∉ (l : Multiset ℕ)).sup id = listMoaxOdd l := by
  have h1 : ((l : Multiset ℕ).toFinset.filter Odd).sup id =
      (l.filter fun x ↦ x % 2 = 1).foldr max 0 := by
    rw [listFoldrMax_eq_sup_sum]
    refine congrArg (fun s : Finset ℕ ↦ s.sup id) ?_
    ext x; simp [Nat.odd_iff]
  rw [listMoaxOdd, listFoldrMax_eq_sup_sum, h1]
  refine congrArg (fun s : Finset ℕ ↦ s.sup id) ?_
  ext x; simp [Nat.odd_iff]

private lemma listMeax_eq (l : List ℕ) :
    ((Finset.range ((l : Multiset ℕ).toFinset.sup id)).filter
      fun k ↦ Even k ∧ k ∉ (l : Multiset ℕ)).sup id = listMeax l := by
  have h1 : (l : Multiset ℕ).toFinset.sup id = l.foldr max 0 := by
    rw [listFoldrMax_eq_sup_sum]; rfl
  rw [listMeax, listFoldrMax_eq_sup_sum, h1]
  refine congrArg (fun s : Finset ℕ ↦ s.sup id) ?_
  ext x; simp [Nat.even_iff]

private lemma sigmaOdMoax_eq_enum (n : ℕ) :
    sigmaOdMoax n = ((enumOdMax (2 * n + 1) n n).map listMoax).sum := by
  rw [sigmaOdMoax_def]
  simp_rw [moax_def, largestPart_def]
  rw [sum_oddDistinct_eq_enumOdMax n fun m ↦
    ((Finset.range (m.toFinset.sup id)).filter fun k ↦ Odd k ∧ k ∉ m).sup id]
  congr 1; apply List.map_congr_left; intro l _
  exact listMoax_eq l

private lemma sigmaOdMoaxOdd_eq_enum (n : ℕ) :
    sigmaOdMoaxOdd n = ((enumOdMax (2 * n + 1) n n).map listMoaxOdd).sum := by
  rw [sigmaOdMoaxOdd_def]
  simp_rw [moaxOdd_def, largestOddPart_def]
  rw [sum_oddDistinct_eq_enumOdMax n fun m ↦
    ((Finset.range ((m.toFinset.filter Odd).sup id)).filter fun k ↦ Odd k ∧ k ∉ m).sup id]
  congr 1; apply List.map_congr_left; intro l _
  exact listMoaxOdd_eq l

/-- Evaluates `sigmaOdMeax n` via the computable list enumerator `enumOdMax`. -/
lemma sigmaOdMeax_eq_enum (n : ℕ) :
    sigmaOdMeax n = ((enumOdMax (2 * n + 1) n n).map listMeax).sum := by
  rw [sigmaOdMeax_def]
  simp_rw [meax_def, largestPart_def]
  rw [sum_oddDistinct_eq_enumOdMax n fun m ↦
    ((Finset.range (m.toFinset.sup id)).filter fun k ↦ Even k ∧ k ∉ m).sup id]
  congr 1; apply List.map_congr_left; intro l _
  exact listMeax_eq l

/-- **Disproof of `\eqref{thm_sigmabar1}` for literal `\label{def7}` `sigmaOdMoax`**:
$\sigma_{od}\mathrm{moax}(2) = 1$ (from $(2)$), whereas the right-hand side has $q^2$-coefficient
$\sigma_{od}\mathrm{moax}_{od}(2) = 0$. -/
theorem sigmaOdMoax_thm_sigmabar1_false :
    ¬ ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n : ℕ ↦ (sigmaOdMoax n : ℂ) * q ^ n)
        ((TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ *
          ∑' k : ℕ, ((2 * (k + 1) - 1 : ℕ) : ℂ) * TauCeti.qPochhammer (-q) (q ^ 2) k *
            ∑' m : ℕ, q ^ ((m + 1) * ((m + 1) + 2 * (k + 1)))) := by
  intro h
  have h2 := powerSeries_coeff_eq_unitDisk h (fun _ hq ↦ hasSum_sigmaOdMoaxOdd hq) 2
  have hnat : sigmaOdMoax 2 = sigmaOdMoaxOdd 2 := Nat.cast_injective h2
  have hval : sigmaOdMoax 2 = 1 ∧ sigmaOdMoaxOdd 2 = 0 := by
    simp only [sigmaOdMoax_eq_enum, sigmaOdMoaxOdd_eq_enum]
    decide
  omega

/-! ### 2. Generating Function `\eqref{sigmamaexbasic}` of `sigmaOdMeaxEven` -/

private def evenTailBlock (k m : ℕ) (S : Finset (Fin m)) : Multiset ℕ :=
  (Finset.univ : Finset (Fin (m + 1))).val.map fun j ↦
    2 * (k + 2) + 2 * (S.filter fun i ↦ j.1 ≤ i.1).card

private lemma card_evenTailBlock (k m : ℕ) (S : Finset (Fin m)) :
    (evenTailBlock k m S).card = m + 1 := by
  simp [evenTailBlock]

private lemma card_fin_le (m a : ℕ) (ha : a ≤ m) :
    (Finset.univ.filter fun j : Fin (m + 1) ↦ j.1 ≤ a).card = a + 1 := by
  trans (Finset.range (a + 1)).card
  · exact Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun b hb ↦ ⟨⟨b, by have := Finset.mem_range.mp hb; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; have := Finset.mem_range.mp hb; omega⟩, rfl⟩)
  · exact Finset.card_range (a + 1)

private lemma sum_evenTailBlock (k m : ℕ) (S : Finset (Fin m)) :
    (evenTailBlock k m S).sum = (2 * (k + 1) + 2) * (m + 1) + 2 * ∑ i ∈ S, (i.1 + 1) := by
  change (∑ j : Fin (m + 1), (2 * (k + 2) + 2 * (S.filter fun i ↦ j.1 ≤ i.1).card)) = _
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum]
  have hswap : (∑ j : Fin (m + 1), (S.filter fun i ↦ j.1 ≤ i.1).card) =
      ∑ i ∈ S, (i.1 + 1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.card_filter]
    exact card_fin_le m i.1 (by omega)
  rw [hswap]; ring

private lemma evenTailBlock_mem_props {k m : ℕ} {S : Finset (Fin m)} {x : ℕ}
    (hx : x ∈ evenTailBlock k m S) :
    Even x ∧ 2 * (k + 2) ≤ x ∧ x ≤ 2 * (k + 2) + 2 * S.card := by
  simp only [evenTailBlock, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨j, rfl⟩
  have hle : (S.filter fun i ↦ j.1 ≤ i.1).card ≤ S.card := Finset.card_filter_le _ _
  exact ⟨⟨k + 2 + (S.filter fun i ↦ j.1 ≤ i.1).card, by ring⟩, by omega, by omega⟩

private lemma evenTailBlock_consecutive {k m : ℕ} (S : Finset (Fin m)) {d : ℕ}
    (hd : d ≤ S.card) : 2 * (k + 2) + 2 * d ∈ evenTailBlock k m S := by
  let c : ℕ → ℕ := fun j ↦ (S.filter fun i ↦ j ≤ i.1).card
  have hc0 : c 0 = S.card := by simp [c, Finset.filter_true_of_mem]
  have hcm : c m = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; exact not_le.mpr i.2
  have hstep : ∀ j < m, c j ≤ c (j + 1) + 1 := fun j hj ↦ by
    have hsub : S.filter (fun i ↦ j ≤ i.1) ⊆
        insert ⟨j, hj⟩ (S.filter (fun i ↦ j + 1 ≤ i.1)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_insert] at hi ⊢
      by_cases hij : i.1 = j
      · exact Or.inl (Fin.ext hij)
      · exact Or.inr ⟨hi.1, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hex : ∀ r ≤ m, c r ≤ d → ∃ j ≤ r, c j = d := by
    intro r
    induction r with
    | zero => intro _ hle; exact ⟨0, le_refl 0, by omega⟩
    | succ r ih =>
      intro hr hle
      by_cases hcr : c r ≤ d
      · obtain ⟨j, hj, hcj⟩ := ih (by omega) hcr
        exact ⟨j, by omega, hcj⟩
      · have := hstep r (by omega)
        exact ⟨r + 1, le_refl _, by omega⟩
  obtain ⟨j, hj, hcj⟩ := hex m (le_refl m) (by omega)
  simp only [evenTailBlock, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  exact ⟨⟨j, by omega⟩, by dsimp only; simp only [c] at hcj; omega⟩

private lemma card_filter_ge_evenTailBlock_mem {k m : ℕ} {S : Finset (Fin m)} {i : Fin m} :
    i ∈ S ↔ ∃ d ≥ 1,
      ((evenTailBlock k m S).filter (fun x ↦ 2 * (k + 2 + d) ≤ x)).card = i.1 + 1 := by
  have hcard_eq : ∀ d : ℕ,
      ((evenTailBlock k m S).filter (fun x ↦ 2 * (k + 2 + d) ≤ x)).card =
        (Finset.univ.filter fun j : Fin (m + 1) ↦
          d ≤ (S.filter fun i' ↦ j.1 ≤ i'.1).card).card := by
    intro d
    rw [evenTailBlock, Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter fun j : Fin (m + 1) ↦
      2 * (k + 2 + d) ≤ 2 * (k + 2) + 2 * (S.filter fun i' ↦ j.1 ≤ i'.1).card).card = _
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  constructor
  · intro hiS
    let d := (S.filter fun i' ↦ i.1 ≤ i'.1).card
    have hd1 : 1 ≤ d := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, le_refl _⟩⟩
    refine ⟨d, hd1, ?_⟩
    rw [hcard_eq]
    have hset : (Finset.univ.filter fun j : Fin (m + 1) ↦
        d ≤ (S.filter fun i' ↦ j.1 ≤ i'.1).card) =
        Finset.univ.filter fun j : Fin (m + 1) ↦ j.1 ≤ i.1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hge
        by_contra hgt; push Not at hgt
        have hss : S.filter (fun i' ↦ j.1 ≤ i'.1) ⊂ S.filter (fun i' ↦ i.1 ≤ i'.1) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i, Finset.mem_filter.mpr ⟨hiS, le_refl _⟩, fun hm ↦ by
              have := (Finset.mem_filter.mp hm).2; omega⟩
          · intro i' hi'; simp only [Finset.mem_filter] at hi' ⊢; exact ⟨hi'.1, by omega⟩
        have := Finset.card_lt_card hss; omega
      · intro hle
        exact Finset.card_le_card fun i' hi' ↦ by
          simp only [Finset.mem_filter] at hi' ⊢; exact ⟨hi'.1, by omega⟩
    rw [hset]
    exact card_fin_le m i.1 (by omega)
  · rintro ⟨d, _, hcard⟩
    rw [hcard_eq] at hcard
    let A := Finset.univ.filter fun j : Fin (m + 1) ↦ d ≤ (S.filter fun i' ↦ j.1 ≤ i'.1).card
    change A.card = i.1 + 1 at hcard
    have hdown : ∀ j1 j2 : Fin (m + 1), j1.1 ≤ j2.1 → j2 ∈ A → j1 ∈ A := fun j1 j2 hle hj2 ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj2 ⊢
      exact hj2.trans (Finset.card_le_card fun i' hi' ↦ by
        simp only [Finset.mem_filter] at hi' ⊢; exact ⟨hi'.1, by omega⟩)
    have hA_eq : A = Finset.univ.filter fun j : Fin (m + 1) ↦ j.1 ≤ i.1 := by
      have hBcard := card_fin_le m i.1 (by omega)
      by_cases hmem : i.succ ∈ A
      · have hsub : (Finset.univ.filter fun j : Fin (m + 1) ↦ j.1 ≤ i.1 + 1) ⊆ A :=
          fun j hj ↦ hdown j i.succ (Finset.mem_filter.mp hj).2 hmem
        have hCcard := card_fin_le m (i.1 + 1) (by omega)
        have hle := Finset.card_le_card hsub
        rw [hCcard] at hle; omega
      · refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) (by rw [hBcard]; omega)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hgt; push Not at hgt
        exact hmem (hdown i.succ j (by simp; omega) hj)
    have h1 : i.castSucc ∈ A := by rw [hA_eq]; simp
    have h2 : i.succ ∉ A := by rw [hA_eq]; simp
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ,
      not_le] at h1 h2
    by_contra hnot
    have heq : S.filter (fun i' ↦ i.1 ≤ i'.1) = S.filter (fun i' ↦ i.1 + 1 ≤ i'.1) := by
      ext i'; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hS, hle⟩ ↦ ⟨hS, by
        by_contra hlt
        have hii : i = i' := Fin.ext (by omega)
        exact hnot (hii ▸ hS)⟩,
        fun ⟨hS, hle⟩ ↦ ⟨hS, by omega⟩⟩
    rw [heq] at h1; omega

private lemma evenTailBlock_injective (k : ℕ) {m1 m2 : ℕ}
    {S1 : Finset (Fin m1)} {S2 : Finset (Fin m2)}
    (h : evenTailBlock k m1 S1 = evenTailBlock k m2 S2) :
    (⟨m1, S1⟩ : Σ m : ℕ, Finset (Fin m)) = ⟨m2, S2⟩ := by
  have hm : m1 = m2 := by
    have hc := congrArg Multiset.card h
    simp only [card_evenTailBlock] at hc; omega
  subst hm
  congr 1; ext i
  rw [card_filter_ge_evenTailBlock_mem (k := k), card_filter_ge_evenTailBlock_mem (k := k), h]

private lemma multiset_eq_of_card_filter_ge {M1 M2 : Multiset ℕ}
    (h : ∀ a : ℕ, (M1.filter (fun x ↦ a ≤ x)).card = (M2.filter (fun x ↦ a ≤ x)).card) :
    M1 = M2 := by
  rw [Multiset.ext]
  intro a
  have hsplit : ∀ M : Multiset ℕ,
      (M.filter (fun x ↦ a ≤ x)).card =
        M.count a + (M.filter (fun x ↦ a + 1 ≤ x)).card := fun M ↦ by
    have hpart : M.filter (fun x ↦ a ≤ x) =
        M.filter (fun x ↦ a = x) + M.filter (fun x ↦ a + 1 ≤ x) := by
      rw [Multiset.ext]; intro x
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      split_ifs <;> omega
    rw [hpart, Multiset.card_add, Multiset.filter_eq, Multiset.card_replicate]
  have h1 := hsplit M1; have h2 := hsplit M2
  have ha := h a; have ha1 := h (a + 1); omega

private lemma exists_evenTailBlock_of_tail {k : ℕ} {T : Multiset ℕ}
    (hne : T ≠ 0) (heven : ∀ x ∈ T, Even x ∧ 2 * (k + 2) ≤ x)
    (hconsec : ∀ t, Even t → 2 * (k + 2) ≤ t → (∃ y ∈ T, t ≤ y) → t ∈ T) :
    ∃ (m : ℕ) (S : Finset (Fin m)), m = T.card - 1 ∧ T = evenTailBlock k m S := by
  classical
  let m := T.card - 1
  have hTpos : 0 < T.card := Multiset.card_pos.mpr hne
  let cnt : ℕ → ℕ := fun d ↦ (T.filter fun x ↦ 2 * (k + 2 + d) ≤ x).card
  let L : ℕ := T.toFinset.sup id
  have hL_mem : L ∈ T := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup T.toFinset ⟨x, Multiset.mem_toFinset.mpr hx⟩ id
    rw [show L = a from hsup]; exact Multiset.mem_toFinset.mp ha
  have hL_prop := heven L hL_mem
  obtain ⟨r, hr⟩ : ∃ r, L = 2 * (k + 2 + r) := by
    rcases hL_prop.1 with ⟨t, ht⟩; exact ⟨t - (k + 2), by omega⟩
  have hcnt0 : cnt 0 = T.card := by
    have hfl : T.filter (fun x ↦ 2 * (k + 2 + 0) ≤ x) = T :=
      Multiset.filter_eq_self.mpr fun x hx ↦ by have := (heven x hx).2; omega
    simp [cnt, hfl]
  have hcnt_gt : ∀ d > r, cnt d = 0 := fun d hd ↦ by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro x hx
    have hle : x ≤ L := Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hx)
    omega
  have hcnt_pos : ∀ d ≤ r, 0 < cnt d := fun d hd ↦
    Multiset.card_pos_iff_exists_mem.mpr ⟨L, Multiset.mem_filter.mpr ⟨hL_mem, by omega⟩⟩
  have hcnt_strict : ∀ d ≤ r, cnt (d + 1) < cnt d := fun d hd ↦ by
    have hmem : 2 * (k + 2 + d) ∈ T :=
      hconsec _ ⟨k + 2 + d, by ring⟩ (by omega) ⟨L, hL_mem, by omega⟩
    have hadd : (T.filter fun x ↦ 2 * (k + 2 + d) ≤ x).count (2 * (k + 2 + d)) ≥ 1 := by
      rw [Multiset.count_filter, ite_eq_left_iff.mpr fun h ↦ (h (le_refl _)).elim]
      exact Multiset.count_pos.mpr hmem
    have hle : T.filter (fun x ↦ 2 * (k + 2 + (d + 1)) ≤ x) ≤
        T.filter (fun x ↦ 2 * (k + 2 + d) ≤ x) := by
      rw [Multiset.le_iff_count]; intro x
      rw [Multiset.count_filter, Multiset.count_filter]; split_ifs <;> omega
    have hlt : T.filter (fun x ↦ 2 * (k + 2 + (d + 1)) ≤ x) <
        T.filter (fun x ↦ 2 * (k + 2 + d) ≤ x) := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hc := congrArg (Multiset.count (2 * (k + 2 + d))) heq
      rw [Multiset.count_filter, ite_eq_right_iff.mpr fun h ↦ by omega] at hc
      omega
    exact Multiset.card_lt_card hlt
  have hcnt_anti : ∀ d1 d2, d1 < d2 → d2 ≤ r → cnt d2 < cnt d1 := by
    intro d1 d2 hlt
    induction hlt with
    | refl => intro h2; exact hcnt_strict d1 (by omega)
    | @step b h1b ih => intro h2; exact (hcnt_strict b (by omega)).trans (ih (by omega))
  let S : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ ∃ d ≥ 1, cnt d = i.1 + 1
  refine ⟨m, S, rfl, ?_⟩
  apply multiset_eq_of_card_filter_ge
  intro a
  by_cases ha0 : a ≤ 2 * (k + 2)
  · have h1 : T.filter (fun x ↦ a ≤ x) = T :=
      Multiset.filter_eq_self.mpr fun x hx ↦ (heven x hx).2.trans' ha0
    have h2 : (evenTailBlock k m S).filter (fun x ↦ a ≤ x) = evenTailBlock k m S :=
      Multiset.filter_eq_self.mpr fun x hx ↦ (evenTailBlock_mem_props hx).2.1.trans' ha0
    rw [h1, h2, card_evenTailBlock]; omega
  · let d : ℕ := (a - 2 * (k + 2) + 1) / 2
    have hd1 : 1 ≤ d := by omega
    have hiff_even : ∀ x, Even x → (a ≤ x ↔ 2 * (k + 2 + d) ≤ x) := fun x ⟨t, ht⟩ ↦ by omega
    have hT_eq : T.filter (fun x ↦ a ≤ x) = T.filter (fun x ↦ 2 * (k + 2 + d) ≤ x) :=
      Multiset.filter_congr fun x hx ↦ hiff_even x (heven x hx).1
    have hE_eq : (evenTailBlock k m S).filter (fun x ↦ a ≤ x) =
        (evenTailBlock k m S).filter (fun x ↦ 2 * (k + 2 + d) ≤ x) :=
      Multiset.filter_congr fun x hx ↦ hiff_even x (evenTailBlock_mem_props hx).1
    rw [hT_eq, hE_eq]
    change cnt d = _
    rw [evenTailBlock, Multiset.filter_map, Multiset.card_map]
    change cnt d = (Finset.univ.filter fun j : Fin (m + 1) ↦
      2 * (k + 2 + d) ≤ 2 * (k + 2) + 2 * (S.filter fun i ↦ j.1 ≤ i.1).card).card
    have hcard_S : ∀ j : Fin (m + 1),
        (S.filter fun i ↦ j.1 ≤ i.1).card =
          ((Finset.Icc 1 r).filter fun t ↦ j.1 < cnt t).card := fun j ↦ by
      symm
      refine Finset.card_bij
        (fun t ht ↦ (⟨cnt t - 1, by
          have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
          have hlt := hcnt_anti 0 t (by omega) h1.2
          have hpos := hcnt_pos t h1.2
          omega⟩ : Fin m))
        (fun t ht ↦ ?_) (fun t1 ht1 t2 ht2 heq ↦ ?_) (fun i hi ↦ ?_)
      · have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
        have h2 : j.1 < cnt t := (Finset.mem_filter.mp ht).2
        have hpos := hcnt_pos t h1.2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨t, h1.1, by omega⟩, by omega⟩
      · have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ht1).1
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp ht2).1
        have hp1 := hcnt_pos t1 h1.2; have hp2 := hcnt_pos t2 h2.2
        have hceq : cnt t1 = cnt t2 := by
          have := congrArg Fin.val heq; simp only at this; omega
        rcases lt_trichotomy t1 t2 with hlt | heq' | hgt
        · have := hcnt_anti t1 t2 hlt h2.2; omega
        · exact heq'
        · have := hcnt_anti t2 t1 hgt h1.2; omega
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨⟨t, ht1, hct⟩, hjle⟩
        have htr : t ≤ r := by by_contra hgt; have := hcnt_gt t (by omega); omega
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htr⟩, by omega⟩,
          Fin.ext (by simp only; omega)⟩
    have hiff_d : ∀ j : Fin (m + 1),
        (2 * (k + 2 + d) ≤ 2 * (k + 2) + 2 * (S.filter fun i ↦ j.1 ≤ i.1).card) ↔
          j.1 < cnt d := fun j ↦ by
      rw [hcard_S j]
      constructor
      · intro hge
        by_contra hnot; push Not at hnot
        have hsub : ((Finset.Icc 1 r).filter fun t ↦ j.1 < cnt t) ⊆ Finset.Ico 1 d := by
          intro t ht
          have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
          have h2 : j.1 < cnt t := (Finset.mem_filter.mp ht).2
          rw [Finset.mem_Ico]
          refine ⟨h1.1, ?_⟩
          by_contra hdt; push Not at hdt
          rcases eq_or_lt_of_le hdt with rfl | hlt
          · omega
          · have := hcnt_anti d t hlt h1.2; omega
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Ico] at hle; omega
      · intro hlt
        have hdr : d ≤ r := by by_contra hgt; have := hcnt_gt d (by omega); omega
        have hsub : Finset.Icc 1 d ⊆ (Finset.Icc 1 r).filter fun t ↦ j.1 < cnt t := by
          intro t ht
          have h1 := Finset.mem_Icc.mp ht
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1.1, by omega⟩, ?_⟩
          rcases eq_or_lt_of_le h1.2 with rfl | htd
          · exact hlt
          · have := hcnt_anti t d htd hdr; omega
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hle; omega
    have hcnt_le : cnt d ≤ m + 1 := by
      have : cnt d ≤ T.card := Multiset.card_le_card (Multiset.filter_le _ _)
      omega
    rw [Finset.filter_congr fun j _ ↦ hiff_d j]
    symm
    trans (Finset.range (cnt d)).card
    · exact Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun b hb ↦ ⟨⟨b, by have := Finset.mem_range.mp hb; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hb⟩, rfl⟩)
    · exact Finset.card_range (cnt d)

private lemma largestEvenPart_le_iff {n M : ℕ} {p : n.Partition} :
    largestEvenPart p ≤ M ↔ ∀ x ∈ p.parts, Even x → x ≤ M := by
  rw [largestEvenPart_def, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Multiset.mem_toFinset, id_eq, and_imp]

private lemma le_largestEvenPart {n x : ℕ} {p : n.Partition} (hx : x ∈ p.parts) (he : Even x) :
    x ≤ largestEvenPart p := by
  rw [largestEvenPart_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hx, he⟩)

private lemma largestEvenPart_mem_and_even {n : ℕ} {p : n.Partition}
    (hpos : 0 < largestEvenPart p) :
    largestEvenPart p ∈ p.parts ∧ Even (largestEvenPart p) := by
  let S := p.parts.toFinset.filter Even
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : largestEvenPart p = 0 := by rw [largestEvenPart_def]; simp [S, hempty]
    omega
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup S hne id
  have heq : largestEvenPart p = a := by rw [largestEvenPart_def]; exact hsup
  rw [heq]
  have hm := Finset.mem_filter.mp ha
  exact ⟨Multiset.mem_toFinset.mp hm.1, hm.2⟩

private lemma even_meaxEven_of_pos {n : ℕ} {p : n.Partition} (hpos : 0 < meaxEven p) :
    Even (meaxEven p) := by
  let S := (Finset.range (largestEvenPart p)).filter fun k ↦ Even k ∧ k ∉ p.parts
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : meaxEven p = 0 := by rw [meaxEven_def]; simp [S, hempty]
    omega
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup S hne id
  have heq : meaxEven p = a := by rw [meaxEven_def]; exact hsup
  rw [heq]
  exact (Finset.mem_filter.mp ha).2.1

/-- Intermediate generating function `\eqref{sigmamaexbasic}` for `sigmaOdMeaxEven` on
$\|q\| < 1$. -/
theorem hasSum_sigmaOdMeaxEven_basic {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (sigmaOdMeaxEven n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q) (q ^ 2) *
        ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℂ) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
          ∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m *
            q ^ ((2 * (k + 1) + 2) * (m + 1))) := by
  let Idx := Σ km : ℕ × ℕ, Finset (Fin km.2)
  let P : Idx → ∀ n : ℕ, n.Partition → Prop := fun idx _ p ↦
    p ∈ oddDistinct _ ∧ meaxEven p = 2 * (idx.1.1 + 1) ∧
      p.parts.filter (fun x ↦ Even x ∧ 2 * (idx.1.1 + 1) < x) =
        evenTailBlock idx.1.1 idx.1.2 idx.2
  let c : Idx → ℕ → ℕ := fun idx n ↦
    2 * (idx.1.1 + 1) * (Finset.univ.filter (P idx n)).card
  let F : Idx → ℂ := fun idx ↦
    TauCeti.qPochhammerInf (-q) (q ^ 2) *
      (((2 * (idx.1.1 + 1) : ℕ) : ℂ) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) idx.1.1 *
        q ^ (evenTailBlock idx.1.1 idx.1.2 idx.2).sum)
  have hpiece_card : ∀ (k m : ℕ) (S : Finset (Fin m)) (n : ℕ),
      (Finset.univ.filter (P ⟨(k, m), S⟩ n)).card =
        if (evenTailBlock k m S).sum ≤ n then
          (oddEvenFilter (fun _ ↦ true) (fun j ↦ decide (j < k))
            (n - (evenTailBlock k m S).sum)).card
        else 0 := fun k m S n ↦ by
    refine card_filter_sub_multiset (evenTailBlock k m S) (fun _ ↦ true)
      (fun j ↦ decide (j < k)) (P ⟨(k, m), S⟩ n)
      (fun x hx ↦ by have := evenTailBlock_mem_props hx; omega) ?_ ?_ ?_
    · intro p hp
      dsimp only [P] at hp
      rw [← hp.2.2]
      exact Multiset.filter_le _ _
    · intro p hp
      dsimp only [P] at hp
      have hme := (meaxEven_eq_iff (by omega : 1 ≤ k + 1)).mp hp.2.1
      rw [mem_oddEvenFilter]
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hj_orig := Multiset.mem_of_le (Multiset.sub_le_self _ _) hj
        have hc1 := (mem_oddDistinct.mp hp.1) _ hj_orig ⟨j, rfl⟩
        exact ⟨rfl, by rw [Multiset.count_sub]; omega⟩
      · have hj_orig := Multiset.mem_of_le (Multiset.sub_le_self _ _) hj
        have hpos := Multiset.count_pos.mpr hj
        rw [Multiset.count_sub, ← hp.2.2, Multiset.count_filter] at hpos
        have hnotgt : ¬ (2 * (k + 1) < 2 * (j + 1)) := fun hgt ↦ by
          have hev : Even (2 * (j + 1)) ∧ 2 * (k + 1) < 2 * (j + 1) := ⟨⟨j + 1, by ring⟩, hgt⟩
          rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim] at hpos; omega
        have hne : 2 * (j + 1) ≠ 2 * (k + 1) := fun heq ↦ hme.2.1 (heq ▸ hj_orig)
        simp only [decide_eq_true_eq]; omega
    · intro hle p' hp'
      rw [mem_oddEvenFilter] at hp'
      let p : n.Partition :=
        { parts := p'.parts + evenTailBlock k m S
          parts_pos := fun hx ↦ by
            rcases Multiset.mem_add.mp hx with h1 | h2
            · exact p'.parts_pos h1
            · have := evenTailBlock_mem_props h2; omega
          parts_sum := by rw [Multiset.sum_add, p'.parts_sum]; omega }
      have hodd_dist : p ∈ oddDistinct n := by
        rw [mem_oddDistinct]
        intro i _ ⟨j, hj⟩; subst hj
        rw [show p.parts = p'.parts + evenTailBlock k m S from rfl, Multiset.count_add]
        have hnotB : 2 * j + 1 ∉ evenTailBlock k m S := fun hB ↦ by
          rcases (evenTailBlock_mem_props hB).1 with ⟨t, ht⟩; omega
        rw [Multiset.count_eq_zero_of_notMem hnotB, add_zero]
        by_cases hmem : 2 * j + 1 ∈ p'.parts
        · exact (hp'.1 j hmem).2
        · rw [Multiset.count_eq_zero_of_notMem hmem]; omega
      have hfilt : p.parts.filter (fun x ↦ Even x ∧ 2 * (k + 1) < x) = evenTailBlock k m S := by
        rw [show p.parts = p'.parts + evenTailBlock k m S from rfl, Multiset.filter_add]
        have h1 : p'.parts.filter (fun x ↦ Even x ∧ 2 * (k + 1) < x) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro x hx ⟨⟨j, hj⟩, hgt⟩
          have hpos := p'.parts_pos hx
          have hE := hp'.2 (j - 1) (by convert hx using 1; omega)
          simp only [decide_eq_true_eq] at hE; omega
        have h2 : (evenTailBlock k m S).filter (fun x ↦ Even x ∧ 2 * (k + 1) < x) =
            evenTailBlock k m S :=
          Multiset.filter_eq_self.mpr fun x hx ↦
            ⟨(evenTailBlock_mem_props hx).1, by have := (evenTailBlock_mem_props hx).2.1; omega⟩
        rw [h1, zero_add, h2]
      have hlp_eq : largestEvenPart p = 2 * (k + 2) + 2 * S.card := by
        apply le_antisymm
        · rw [largestEvenPart_le_iff]
          intro x hx he
          rcases Multiset.mem_add.mp hx with h1 | h2
          · rcases he with ⟨j, hj⟩
            have hpos := p'.parts_pos h1
            have hE := hp'.2 (j - 1) (by convert h1 using 1; omega)
            simp only [decide_eq_true_eq] at hE; omega
          · exact (evenTailBlock_mem_props h2).2.2
        · exact le_largestEvenPart
            (Multiset.mem_add.mpr (Or.inr (evenTailBlock_consecutive S (le_refl _))))
            ⟨k + 2 + S.card, by ring⟩
      have hnot_me : 2 * (k + 1) ∉ p.parts := fun hmem ↦ by
        rcases Multiset.mem_add.mp hmem with h1 | h2
        · have hE := hp'.2 k (by convert h1 using 1)
          simp only [decide_eq_true_eq] at hE; omega
        · have := evenTailBlock_mem_props h2; omega
      have hme_eq : meaxEven p = 2 * (k + 1) := by
        rw [meaxEven_eq_iff (by omega : 1 ≤ k + 1), hlp_eq]
        refine ⟨by omega, hnot_me, fun t ⟨j, hj⟩ hgt hlt ↦ ?_⟩
        refine Multiset.mem_add.mpr (Or.inr ?_)
        have := evenTailBlock_consecutive (k := k) S (d := j - (k + 2)) (by omega)
        convert this using 1; omega
      change P ⟨(k, m), S⟩ n p
      exact ⟨hodd_dist, hme_eq, hfilt⟩
  have hF_piece : ∀ idx : Idx, HasSum (fun n : ℕ ↦ (c idx n : ℂ) * q ^ n) (F idx) := by
    rintro ⟨⟨k, m⟩, S⟩
    have hshift := hasSum_shift_pow (evenTailBlock k m S).sum
      (hasSum_oddEvenFilter (fun _ ↦ true) (fun j ↦ decide (j < k)) hq)
    have hprod_eq :
        ((2 * (k + 1) : ℕ) : ℂ) *
          (q ^ (evenTailBlock k m S).sum *
            ((∏' j : ℕ, if true then 1 + q ^ (2 * j + 1) else 1) *
             (∏' j : ℕ, if decide (j < k) then (1 - q ^ (2 * j + 2))⁻¹ else 1))) =
        F ⟨(k, m), S⟩ := by
      have hE : (∏' j : ℕ, if decide (j < k) then (1 - q ^ (2 * j + 2))⁻¹ else 1) =
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k)⁻¹ := by
        have h := tprod_ite_mem_finset (Finset.range k) (fun j ↦ (1 - q ^ (2 * j + 2))⁻¹)
        simp only [Finset.mem_range] at h
        rw [h, ← inv_qPochhammer_even]
      simp only [↓reduceIte, hE, ← qPochhammerInf_neg_odd_eq_tprod hq, F, div_eq_mul_inv]
      ring
    have hmul := hshift.mul_left ((2 * (k + 1) : ℕ) : ℂ)
    rw [hprod_eq] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    simp only [c, hpiece_card k m S n]
    split_ifs <;> push_cast <;> ring
  have hdecomp : ∀ n : ℕ, HasSum (fun idx : Idx ↦ (c idx n : ℝ)) (sigmaOdMeaxEven n : ℝ) := by
    intro n
    let FinIdx : Finset Idx :=
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).sigma fun km ↦ Finset.univ
    have hmem_FinIdx : ∀ (k m : ℕ) (S : Finset (Fin m)),
        (⟨(k, m), S⟩ : Idx) ∈ FinIdx ↔ k < n + 1 ∧ m < n + 1 := fun k m S ↦ by
      change (⟨(k, m), S⟩ : Σ km : ℕ × ℕ, Finset (Fin km.2)) ∈
        Finset.sigma (Finset.range (n + 1) ×ˢ Finset.range (n + 1)) (fun _ ↦ Finset.univ) ↔ _
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      simp
    have hsum_eq : (∑ idx ∈ FinIdx, (c idx n : ℝ)) = (sigmaOdMeaxEven n : ℝ) := by
      norm_cast
      rw [sigmaOdMeaxEven_def]
      have hdisj : (FinIdx : Set Idx).PairwiseDisjoint fun idx ↦ Finset.univ.filter (P idx n) := by
        intro ⟨⟨k1, m1⟩, S1⟩ _ ⟨⟨k2, m2⟩, S2⟩ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hk : k1 = k2 := by omega
        subst hk
        have hblk : evenTailBlock k1 m1 S1 = evenTailBlock k1 m2 S2 := by
          rw [← hp1.2.2, hp2.2.2]
        have hms := evenTailBlock_injective k1 hblk
        cases hms
        exact hne rfl
      have hpiece_sum : ∀ idx ∈ FinIdx,
          c idx n = ∑ p ∈ Finset.univ.filter (P idx n), meaxEven p := by
        intro ⟨⟨k, m⟩, S⟩ _
        have hconst : ∑ p ∈ Finset.univ.filter (P ⟨(k, m), S⟩ n), meaxEven p =
            ∑ _p ∈ Finset.univ.filter (P ⟨(k, m), S⟩ n), (2 * (k + 1)) :=
          Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.2.1
        rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hpiece_sum, ← Finset.sum_biUnion hdisj]
      have hbi : FinIdx.biUnion (fun idx ↦ Finset.univ.filter (P idx n)) =
          (oddDistinct n).filter fun p ↦ meaxEven p ≠ 0 := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, P]
        constructor
        · rintro ⟨⟨⟨k, m⟩, S⟩, _, hp, hme, _⟩
          exact ⟨hp, by omega⟩
        · rintro ⟨hp, hne⟩
          obtain ⟨t, ht⟩ := even_meaxEven_of_pos (Nat.pos_of_ne_zero hne)
          let k := t - 1
          have hme_eq : meaxEven p = 2 * (k + 1) := by omega
          have hme_iff := (meaxEven_eq_iff (by omega : 1 ≤ k + 1)).mp hme_eq
          obtain ⟨hlp_mem, hlp_ev⟩ :=
            largestEvenPart_mem_and_even (by omega : 0 < largestEvenPart p)
          let T := p.parts.filter fun x ↦ Even x ∧ 2 * (k + 1) < x
          have hT_ne : T ≠ 0 := fun h0 ↦ by
            have hm : largestEvenPart p ∈ T :=
              Multiset.mem_filter.mpr ⟨hlp_mem, hlp_ev, hme_iff.1⟩
            simp [h0] at hm
          have hT_ev : ∀ x ∈ T, Even x ∧ 2 * (k + 2) ≤ x := fun x hx ↦ by
            have hf := (Multiset.mem_filter.mp hx).2
            rcases hf.1 with ⟨u, hu⟩; exact ⟨⟨u, hu⟩, by omega⟩
          have hT_consec : ∀ x, Even x → 2 * (k + 2) ≤ x → (∃ y ∈ T, x ≤ y) → x ∈ T := by
            rintro x hx hge ⟨y, hy, hxy⟩
            have hy_mem := (Multiset.mem_filter.mp hy).1
            have hy_ev := (Multiset.mem_filter.mp hy).2.1
            have hy_le := le_largestEvenPart hy_mem hy_ev
            have hx_mem : x ∈ p.parts := by
              rcases lt_or_eq_of_le (hxy.trans hy_le) with hlt | rfl
              · exact hme_iff.2.2 x hx (by omega) hlt
              · exact hlp_mem
            exact Multiset.mem_filter.mpr ⟨hx_mem, hx, by omega⟩
          obtain ⟨m, S, hm_eq, hT_eq⟩ := exists_evenTailBlock_of_tail hT_ne hT_ev hT_consec
          have hk_le : k ≤ n := by
            have := Nat.Partition.le_of_mem_parts hlp_mem; omega
          have hm_le : m ≤ n := by
            have hcard_le : T.card ≤ p.parts.sum := by
              calc T.card ≤ p.parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
                _ ≤ p.parts.sum := by
                  have hle1 : ∀ x ∈ p.parts, 1 ≤ x := fun x hx ↦ p.parts_pos hx
                  calc p.parts.card = (p.parts.map fun _ ↦ 1).sum := by simp
                    _ ≤ (p.parts.map id).sum := Multiset.sum_map_le_sum_map _ _ hle1
                    _ = p.parts.sum := by simp
            rw [p.parts_sum] at hcard_le; omega
          exact ⟨⟨(k, m), S⟩, (hmem_FinIdx k m S).mpr ⟨by omega, by omega⟩, hp, hme_eq, hT_eq⟩
      rw [hbi, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs with h <;> omega
    rw [← hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun ⟨⟨k, m⟩, S⟩ hidx ↦ ?_
    have hgt : n < (evenTailBlock k m S).sum := by
      rw [sum_evenTailBlock]
      rw [hmem_FinIdx, not_and_or, not_lt, not_lt] at hidx
      rcases hidx with hk | hm <;> nlinarith [Nat.zero_le (∑ i ∈ S, (i.1 + 1))]
    dsimp only [c]
    rw [hpiece_card k m S n, ite_eq_right_iff.mpr fun h ↦ by omega]
    simp
  have hsum_a : Summable fun n : ℕ ↦ (sigmaOdMeaxEven n : ℝ) * ‖q‖ ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_mul_pOd_norm hq)
    gcongr
    norm_cast
    rw [sigmaOdMeaxEven_def, pOd_def]
    calc ∑ p ∈ oddDistinct n, meaxEven p
        ≤ ∑ _p ∈ oddDistinct n, n := Finset.sum_le_sum fun p _ ↦ by
          by_cases h0 : meaxEven p = 0
          · omega
          · obtain ⟨t, ht⟩ := even_meaxEven_of_pos (Nat.pos_of_ne_zero h0)
            have hlt := ((meaxEven_eq_iff (by omega : 1 ≤ t)).mp (by omega : meaxEven p = _)).1
            have hmem := (largestEvenPart_mem_and_even (p := p) (by omega)).1
            have := Nat.Partition.le_of_mem_parts hmem
            omega
      _ = (oddDistinct n).card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ = n * (oddDistinct n).card := mul_comm _ _
  obtain ⟨hmain, hF_sum⟩ := hasSum_of_partition_decomp hsum_a hdecomp hF_piece
  have hS_sum : ∀ k m : ℕ, (∑ S : Finset (Fin m), q ^ (evenTailBlock k m S).sum) =
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ ((2 * (k + 1) + 2) * (m + 1)) := fun k m ↦ by
    have h1 : (∑ S : Finset (Fin m), q ^ (evenTailBlock k m S).sum) =
        (∑ S : Finset (Fin m), ∏ i ∈ S, (q ^ 2) ^ (i.1 + 1)) *
          q ^ ((2 * (k + 1) + 2) * (m + 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [sum_evenTailBlock, pow_add, mul_comm (q ^ _), Finset.prod_pow_eq_pow_sum, ← pow_mul]
    rw [h1]; congr 1
    have h2 : (∑ S : Finset (Fin m), ∏ i ∈ S, (q ^ 2) ^ (i.1 + 1)) =
        ∏ i : Fin m, (1 + (q ^ 2) ^ (i.1 + 1)) := by
      symm; rw [Finset.prod_one_add, Finset.powerset_univ]
    rw [h2, Fin.prod_univ_eq_prod_range (fun i ↦ 1 + (q ^ 2) ^ (i + 1)) m, TauCeti.qPochhammer_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [neg_mul, sub_neg_eq_add, pow_succ']
  have hG_sum : Summable fun km : ℕ × ℕ ↦ ∑' S : Finset (Fin km.2), F ⟨km, S⟩ :=
    hF_sum.sigma
  have htsum_eq : (∑' idx : Idx, F idx) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) *
        ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℂ) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
          ∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m *
            q ^ ((2 * (k + 1) + 2) * (m + 1)) := by
    rw [hF_sum.tsum_sigma' (fun _ ↦ hasSum_fintype _ |>.summable), hG_sum.tsum_prod,
      ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [tsum_fintype]
    simp only [F, ← Finset.mul_sum, hS_sum]
  rwa [htsum_eq] at hmain

end Papers.arxiv_2603_13915
